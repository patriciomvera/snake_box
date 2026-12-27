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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 15637995657) (lf 1076488969238724782)) (node (lf 84122371432581) (lf 12684992653) (lf 62128917192721) (lf 3178761)) (node (lf 10256777027746147745798) (lf 33538661834789) (lf 6510321755) (lf 3342667)) (node (lf 14966513807) (lf 864795044787683500) (lf 60480052543526) (lf 1597603))) (node (node (node (lf 873787397950718084) (lf 131956697071716) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030841380) (lf 12175328519692063703106) (lf 9445818464107210014928)) (node (lf 918828891648401540) (lf 12819226791) (lf 15101206673) (lf 3293473)) (node (lf 1761431) (lf 12752191654) (lf 6376054863) (lf 3342701)) (node (lf 1843361) (lf 35738221944865) (lf 132506789404841) (lf 105564391079976))) (node (node (lf 13221666949) (lf 8560118009301034123400) (lf 7315628109) (lf 17249018041)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 1761367) (lf 3309867)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 436900847076114464) (lf 117657408552976)) (node (lf 303139) (lf 565315) (lf 909419) (lf 125356405981236))) (node (node (lf 13356032135) (lf 1925307) (lf 14027448519) (lf 141303956119745)) (node (lf 1677893637) (lf 106114751766673) (lf 14564384921) (lf 3309887)) (node (lf 14832607373) (lf 1548349) (lf 1876069) (lf 123155503644696)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 1080994218401956012) (lf 14362001475)))) (node (node (node (node (lf 286727) (lf 15772336214) (lf 286727) (lf 286727)) (lf 11745435815) (lf 15638143113) (lf 62129789829200)) (node (lf 10268778629) (lf 1433647) (lf 16174948559) (lf 3227925)) (node (lf 118207768879251) (lf 32988906012708) (lf 6510321741) (lf 3293521)) (node (lf 999903581619568790) (lf 1432179870104240174) (lf 128108608413863) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 1695939) (lf 9445818464106941382832)) (node (lf 11745222791) (lf 16040583343) (lf 712787) (lf 3227941)) (node (lf 13745439023113) (lf 12953526453) (lf 123710025162959) (lf 3342703)) (node (lf 12953329809) (lf 35738154827808) (lf 136905372803301) (lf 123156577386536))) (node (node (lf 1543577607) (lf 876589) (lf 15906480325) (lf 884828)) (node (lf 3422724115) (lf 62125695639569) (lf 47834259308566) (lf 3162419)) (node (lf 155035032051730) (lf 136902151184537) (lf 141302345490649) (lf 9664552976)) (node (lf 1351843) (lf 1614019) (lf 1941613) (lf 131953475846196))) (node (node (lf 22541666164743) (lf 4094042157) (lf 16040714439) (lf 141303889002688)) (node (lf 10268876947) (lf 132504104607913) (lf 136904298930329) (lf 3227973)) (node (lf 990895282853200012) (lf 35738221977645) (lf 59930162274341) (lf 15771828248)) (node (lf 99517145063557) (lf 15503843527) (lf 62129856897103) (lf 15301640259)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 15503581351) (lf 1044953874094915720) (lf 62129655382064)) (node (lf 11342585993) (lf 4228243495) (lf 132505178595473) (lf 3211543)) (node (lf 10268893319) (lf 12685090997) (lf 123160135155916) (lf 3318163)) (node (lf 35736342700049) (lf 1581247) (lf 127558852591782) (lf 15436374118))) (node (node (node (lf 4630814725) (lf 16643981419) (lf 4630814725) (lf 4630814725)) (lf 101716705222821) (lf 1925339) (lf 679987)) (node (lf 97316511015053) (lf 26941189333009) (lf 5839151123) (lf 3211559)) (node (lf 13745371906056) (lf 12953526441) (lf 14967038159) (lf 83572547584016)) (node (lf 12953329817) (lf 141300197695665) (lf 15638241449) (lf 15771959336))) (node (node (lf 4764917767) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 7248511036)) (node (lf 10403094675) (lf 106114751783081) (lf 999917878962077846) (lf 3326259)) (node (lf 1794203) (lf 4228358203) (lf 9445746397716005191888) (lf 10200834072)) (node (lf 55528357437477) (lf 6778560517) (lf 7584194637) (lf 117660629778496))) (node (node (lf 9739988966106397196292) (lf 7315365933) (lf 16040714383) (lf 3195139)) (node (lf 12147957909) (lf 8855301943827497320616) (lf 6376087635) (lf 3227975)) (node (lf 12819112087) (lf 11658630518499585720364) (lf 59380406452260) (lf 11275624488)) (node (lf 125906229502117) (lf 15503777927) (lf 7449927759) (lf 876611)))) (node (node (node (node (lf 1335431) (lf 136354475212896) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 630851) (lf 141303419347121)) (node (lf 13758505101) (lf 11879702695) (lf 132506252353741) (lf 3326231)) (node (lf 14429642899) (lf 12819308695) (lf 53332690001999) (lf 3309923)) (node (lf 1297089473536073744) (lf 1581121) (lf 15638257893) (lf 16107044899))) (node (node (lf 13221568645) (lf 6789194545579406164104) (lf 6241787981) (lf 1876149)) (node (lf 6493974569610265067656) (lf 62125695688721) (lf 6174687252) (lf 3326247)) (node (lf 101715094446217) (lf 16711622825) (lf 53332690051105) (lf 98965710602256)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 16712016041) (lf 12080144436))) (node (node (lf 13355786375) (lf 1925293) (lf 7449747535) (lf 770110)) (node (lf 29138736029715) (lf 132503030849681) (lf 15101272279) (lf 3309885)) (node (lf 10403094669) (lf 279256166205636634) (lf 9445746397715736690848) (lf 105563317338136)) (node (lf 55528894341157) (lf 15369543813) (lf 110016382146554406048989228) (lf 12885778496))) (node (node (lf 9731907719) (lf 15906250925) (lf 53331750412305) (lf 3293443)) (node (lf 1237015) (lf 3557187603) (lf 14967070875) (lf 3195211)) (node (lf 12819062927) (lf 106115557138605) (lf 61029808365607) (lf 12886237248)) (node (lf 8412526037914533249156) (lf 14564253893) (lf 132507192058031) (lf 16107044931))))) (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 14564237449) (lf 1974385)) (node (lf 92918464454789) (lf 15906349229) (lf 12396644407632502292496) (lf 3227913)) (node (lf 1252047976952643590) (lf 33538661834773) (lf 761947) (lf 3178833)) (node (lf 14966841487) (lf 1564735) (lf 56631426072614) (lf 14362001443))) (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (lf 22542538801160) (lf 1695949) (lf 9445818464107210014896)) (node (lf 9731956871) (lf 11745419407) (lf 16174948497) (lf 3326241)) (node (lf 14429642887) (lf 12752191638) (lf 12913153249393756520526) (lf 3211631)) (node (lf 10805780625) (lf 35738289143856) (lf 16712016103) (lf 11274838056))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 14832771277) (lf 16711884985)) (node (lf 1204243) (lf 62126769446957) (lf 52232641372183) (lf 3326251)) (node (lf 7969822186296669536392) (lf 101716973658265) (lf 53332622835744) (lf 123154966773776)) (node (lf 319523) (lf 581699) (lf 876643) (lf 126455917625396))) (node (node (lf 7305658333200028598407) (lf 1053944579064430754) (lf 14966989007) (lf 141303419248833)) (node (lf 3556974613) (lf 132504104607917) (lf 136903762043033) (lf 3326271)) (node (lf 846764701211852940) (lf 35738222026805) (lf 59930162520133) (lf 125354526933016)) (node (lf 99517413531813) (lf 12027664488512300269574) (lf 1067481769849749676) (lf 14362894422)))) (node (node (node (node (lf 548871) (lf 131955757547606) (lf 548871) (lf 548871)) (lf 11342766215) (lf 1044953874766020804) (lf 62129789829168)) (node (lf 11342520453) (lf 3288719399) (lf 14027448465) (lf 3277077)) (node (lf 10268893319) (lf 32988906012692) (lf 761933) (lf 3211615)) (node (lf 999903581619568782) (lf 12953575611) (lf 131407143297191) (lf 15301640227))) (node (node (node (lf 2483134469) (lf 136354877866086) (lf 2483134469) (lf 2483134469)) (lf 101716705222823) (lf 1794255) (lf 9445818463007429755056)) (node (lf 927837190414786694) (lf 16040452239) (lf 745555) (lf 3260709)) (node (lf 18143619768329) (lf 12416622761) (lf 15101321431) (lf 3252619)) (node (lf 15100813457) (lf 141300197728441) (lf 16175145189) (lf 125355600674856))) (node (node (lf 2617319431) (lf 483375) (lf 15906611405) (lf 884796)) (node (lf 3422740499) (lf 62126769446929) (lf 51682885550102) (lf 3227955)) (node (lf 155037179535378) (lf 136901614182553) (lf 141302345490593) (lf 15771762704)) (node (lf 1368227) (lf 1630403) (lf 7584194661) (lf 136351522422836))) (node (node (lf 13745036271621) (lf 7315267629) (lf 13893165199) (lf 141303352131776)) (node (lf 99516071190675) (lf 132503030800529) (lf 16711884953) (lf 3293509)) (node (lf 990895282450497676) (lf 4362575925) (lf 59380406698052) (lf 131951596797976)) (node (lf 125906229469349) (lf 13893165191) (lf 62129856897071) (lf 15302418532)))) (node (node (node (node (lf 1335429) (lf 15033262176) (lf 1335429) (lf 1335429)) (lf 15503515783) (lf 1044953874766020744) (lf 141303419363561)) (node (lf 11342651529) (lf 7449468967) (lf 15101206733) (lf 3227927)) (node (lf 118207768879239) (lf 101716973625493) (lf 1826911) (lf 3342687)) (node (lf 53328528744465) (lf 12953575599) (lf 1071984270166769830) (lf 1925155))) (node (node (node (lf 9463472261) (lf 16644923512) (lf 9463472261) (lf 9463472261)) (lf 101716168319113) (lf 1053962173398220994) (lf 6577340466)) (node (lf 97316511015049) (lf 62125695688745) (lf 6241804357) (lf 3227943)) (node (lf 17593863946248) (lf 12953526425) (lf 1008928926708973774) (lf 9663963152)) (node (lf 15100813465) (lf 141300197630113) (lf 16712081641) (lf 131952670539816))) (node (node (lf 4765048839) (lf 1433773) (lf 1695823) (lf 7449862207)) (node (lf 10403111059) (lf 132503030849705) (lf 122060287959190) (lf 3178813)) (node (lf 14698111123) (lf 4094124083) (lf 8302034753247350751392) (lf 10939990040)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 7584194605) (lf 123158187999296))) (node (node (lf 9740061023700435124228) (lf 11879686309) (lf 8781650092566125265038) (lf 3227907)) (node (lf 99516071190661) (lf 8855234388183685070992) (lf 423388948615282714) (lf 3293511)) (node (lf 14966841505) (lf 106115557187765) (lf 1062977070777794724) (lf 12080021539)) (node (lf 125905692565637) (lf 127008023109831) (lf 7449927727) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 745549) (lf 141303419314353)) (node (lf 11610988677) (lf 12819243183) (lf 123709085556881) (lf 3293467)) (node (lf 14429642899) (lf 12416508055) (lf 6510338135) (lf 3178861)) (node (lf 1319065) (lf 35738356260913) (lf 128108608659625) (lf 16107462768))) (node (node (lf 10000375941) (lf 8560118009301034123428) (lf 7315529805) (lf 2039929)) (node (lf 7674566190327676371080) (lf 35737416605737) (lf 5503483924) (lf 3162411)) (node (lf 119309428007049) (lf 16711622809) (lf 53332689952801) (lf 105562780467216)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 9150666052579048063144) (lf 13087703092))) (node (node (lf 11208351879) (lf 1433763) (lf 6375989319) (lf 7382745150)) (node (lf 1677893651) (lf 106114751766697) (lf 136904298930391) (lf 3326269)) (node (lf 12684845197) (lf 12819341499) (lf 9445746396616225063072) (lf 10201096216)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 132507057823949) (lf 15772155968))) (node (node (lf 92919001325703) (lf 12684992677) (lf 62127843434513) (lf 3318163)) (node (lf 47830433718291) (lf 3959840787) (lf 122060556427418) (lf 3244363)) (node (lf 14966546575) (lf 12953559221) (lf 56631493189671) (lf 548899)) (node (lf 8412526040113556504708) (lf 15638077639) (lf 132507191861423) (lf 16107724912))))) (node (node (node (node (node (lf 548869) (lf 126458199326806) (lf 548869) (lf 548869)) (lf 10846892702916925472774) (lf 15638143185) (lf 62129856946257)) (node (lf 9731907717) (lf 15906218125) (lf 12396716465226540220432) (lf 3326217)) (node (lf 10268893331) (lf 29140480991253) (lf 6510321741) (lf 3211601)) (node (lf 855771900466610318) (lf 4362592315) (lf 60480052314150) (lf 14362632278))) (node (node (node (lf 1409359877) (lf 15435915366) (lf 1409359877) (lf 1409359877)) (lf 26391030841352) (lf 1679555) (lf 8892402629997261095088)) (node (lf 11745239183) (lf 16040452263) (lf 132506252353681) (lf 3178789)) (node (lf 1253401) (lf 12349390998) (lf 123710025195735) (lf 3285391)) (node (lf 12953329817) (lf 35738289143840) (lf 136904835915945) (lf 13087604776))) (node (node (lf 7231862348606289805445) (lf 385069) (lf 15906513101) (lf 1153058409375531192)) (node (lf 1543675923) (lf 35737416572945) (lf 51682885648454) (lf 3178801)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 53332488618016) (lf 125353990062096)) (node (lf 417827) (lf 680003) (lf 1941739) (lf 12080472116))) (node (node (lf 1122313) (lf 1417261) (lf 16040730831) (lf 141303889133792)) (node (lf 3556941829) (lf 132503030833297) (lf 16711950553) (lf 3350935)) (node (lf 990879889287708812) (lf 4362575931) (lf 59930162520101) (lf 126454038577176)) (node (lf 95119098552453) (lf 12027736546106338197510) (lf 1957999) (lf 15033172035)))) (node (node (node (node (lf 548883) (lf 136353804124246) (lf 548883) (lf 548883)) (lf 15503532199) (lf 972891882010476680) (lf 508967238280806448)) (node (lf 92919001391241) (lf 4228259887) (lf 132506252353743) (lf 3293461)) (node (lf 1253527) (lf 29140413874196) (lf 15101305051) (lf 3244383)) (node (lf 999903581619536014) (lf 12953575611) (lf 130857454854342) (lf 15302156388))) (node (node (node (lf 2483200005) (lf 16107044971) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 1925327) (lf 811091)) (node (lf 1187857) (lf 1450033) (lf 679955) (lf 3309861)) (node (lf 18143619751945) (lf 12416622745) (lf 15101321423) (lf 3187075)) (node (lf 15101075617) (lf 141300197728433) (lf 132506789388457) (lf 126455112319016))) (node (node (lf 4764803079) (lf 876591) (lf 14832738445) (lf 753724)) (node (lf 5570224147) (lf 91882494582086001678942224) (lf 122609976533143) (lf 3277107)) (node (lf 1269907) (lf 9150449853405299277976) (lf 141302345474265) (lf 131951059927056)) (node (lf 1351717) (lf 1613893) (lf 62129722662989) (lf 12885450816))) (node (node (lf 22541666164741) (lf 4094009381) (lf 16040845519) (lf 3162371)) (node (lf 12147925139) (lf 132504104607889) (lf 1117015867454570648) (lf 3342661)) (node (lf 990895282853150860) (lf 4362575917) (lf 59380406698020) (lf 136349643374616)) (node (lf 125905424130181) (lf 15503909063) (lf 7584211023) (lf 15435874371)))) (node (node (node (node (lf 1597573) (lf 15772418144) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1044953874766004360) (lf 141303419363537)) (node (lf 9731940485) (lf 4228243471) (lf 16174948557) (lf 3277079)) (node (lf 14429659287) (lf 846777897163456660) (lf 53332690034775) (lf 3162467)) (node (lf 53330676293657) (lf 1564859) (lf 130857387475110) (lf 1335403))) (node (node (node (lf 10000343173) (lf 136355548954736) (lf 10000343173) (lf 10000343173)) (lf 101716705222793) (lf 1679437) (lf 2040037)) (node (lf 114910844559501) (lf 35737416622097) (lf 6241689621) (lf 3260711)) (node (lf 17593863929864) (lf 16711688377) (lf 1843297) (lf 10939924496)) (node (lf 12953329809) (lf 7121298999747529801888) (lf 136905372803241) (lf 136350717116456))) (node (node (lf 10134560903) (lf 1417379) (lf 5436465223) (lf 901214)) (node (lf 84672462880915) (lf 106114751783057) (lf 118761685827734) (lf 3244349)) (node (lf 12550627475) (lf 4094124059) (lf 9445746397716005191840) (lf 92369177608216)) (node (lf 55528894308389) (lf 15369609413) (lf 7315693645) (lf 125357211287616))) (node (node (lf 84122371432583) (lf 12685025453) (lf 1712209) (lf 3252619)) (node (lf 12147925125) (lf 8855301943827497320592) (lf 14967087323) (lf 3342663)) (node (lf 10403111055) (lf 12953559227) (lf 1892455) (lf 12080930868)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 110620845065368920025317422) (lf 1597547)))) (node (node (node (node (lf 1335443) (lf 15301697636) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 745551) (lf 132506789224625)) (node (lf 13758472325) (lf 11879702671) (lf 132505178579089) (lf 3326235)) (node (lf 1237127) (lf 12819161239) (lf 6510338127) (lf 3195245)) (node (lf 1319057) (lf 35738356260897) (lf 136905372803303) (lf 16644333688))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 6241755205) (lf 17249018089)) (node (lf 7674638256168252850316) (lf 26941055115281) (lf 50583038361620) (lf 3195179)) (node (lf 6789122479188201341064) (lf 106115288703145) (lf 53332622934096) (lf 9664225296)) (node (lf 123708011454609) (lf 9445602263833815416992) (lf 1925227) (lf 117659824472116))) (node (node (lf 11208417415) (lf 1532079) (lf 7449731143) (lf 141303956250849)) (node (lf 3556941843) (lf 97318390276241) (lf 123709622509721) (lf 3211583)) (node (lf 14832328845) (lf 12819325083) (lf 6913040483) (lf 13087473688)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 132507057823917) (lf 131954281152576))) (node (node (lf 10268778631) (lf 11611185293) (lf 62128917192781) (lf 3326211)) (node (lf 47830433718279) (lf 11289668610479358230546) (lf 1810525) (lf 3260747)) (node (lf 14966841499) (lf 12953559213) (lf 61029808136231) (lf 1597475)) (node (lf 1368103) (lf 15638143175) (lf 1080995317913796814) (lf 16643981379))))) (node (node (node (node (node (lf 155655) (lf 14362173526) (lf 155655) (lf 155655)) (lf 10847144907794593103878) (lf 14564335753) (lf 62129856946225)) (node (lf 92919001325701) (lf 8707709976289488437388) (lf 15101206735) (lf 3178773)) (node (lf 10268893331) (lf 33538661720085) (lf 794717) (lf 3244369)) (node (lf 999887088542466190) (lf 4362592303) (lf 131407277777063) (lf 15033172003))) (node (node (node (lf 2483101701) (lf 15772467302) (lf 2483101701) (lf 2483101701)) (lf 26391030824968) (lf 1925325) (lf 9445818464107209818288)) (node (lf 13892722831) (lf 12819226767) (lf 8855446076609906966672) (lf 3195173)) (node (lf 18143619768341) (lf 12752044182) (lf 15101321435) (lf 3309935)) (node (lf 15100813465) (lf 35738289045536) (lf 15638257833) (lf 117659019165736))) (node (node (lf 1105927) (lf 483373) (lf 14832738501) (lf 7315628093)) (node (lf 1812111379) (lf 62126769446953) (lf 51682885648406) (lf 3326257)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 141302345490653) (lf 126453501706256)) (node (lf 811043) (lf 811075) (lf 1958123) (lf 15772057652))) (node (node (lf 22541129293831) (lf 3288703013) (lf 14966972615) (lf 141303889133760)) (node (lf 10182836929063844724740) (lf 106114751733905) (lf 15101272217) (lf 3178821)) (node (lf 990895282853200020) (lf 4094124085) (lf 55531981545509) (lf 10201423896)) (node (lf 125905692598437) (lf 14430101703) (lf 7584211047) (lf 15033983072)))) (node (node (node (node (lf 9518817198302440767492) (lf 125359358771296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 1044949476048404616) (lf 62129789599792)) (node (lf 10268844169) (lf 7449485359) (lf 123709085573265) (lf 3326229)) (node (lf 14429659287) (lf 32988905898004) (lf 15101305037) (lf 3293535)) (node (lf 1318945) (lf 12953575599) (lf 130857454854310) (lf 15435874339))) (node (node (node (lf 4630683653) (lf 16108052592) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 1794243) (lf 811059)) (node (lf 2951695233922430500872) (lf 35737416622121) (lf 6107619411) (lf 3326245)) (node (lf 17593863946260) (lf 16711622837) (lf 14967070935) (lf 3219847)) (node (lf 10805780625) (lf 106115288670369) (lf 16712016101) (lf 11275165736))) (node (node (lf 2617434119) (lf 876603) (lf 15906480269) (lf 7248511036)) (node (lf 10134659219) (lf 91882494649641645491191824) (lf 122060287959238) (lf 3309875)) (node (lf 1532059) (lf 1531963) (lf 141302345474257) (lf 136349106503696)) (node (lf 29140078370853) (lf 6778626117) (lf 62129722662957) (lf 13087801408))) (node (node (lf 22541666230281) (lf 7315234853) (lf 14966972559) (lf 3187075)) (node (lf 10268876933) (lf 7084346957107568115856) (lf 6376104027) (lf 3211591)) (node (lf 14966595739) (lf 4094074925) (lf 55531914428452) (lf 11274616867)) (node (lf 99517413499013) (lf 14430036103) (lf 7584210991) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 647245) (lf 141303419363505)) (node (lf 11611021453) (lf 7449600047) (lf 14027432081) (lf 3293463)) (node (lf 1237139) (lf 12819308711) (lf 6510338139) (lf 3228003)) (node (lf 53330676293649) (lf 1564847) (lf 132506789404901) (lf 1925283))) (node (node (lf 11074084997) (lf 128105521225897) (lf 5436448837) (lf 2039989)) (node (lf 97317584773257) (lf 62126769446959) (lf 6174687300) (lf 3309863)) (node (lf 101715094462601) (lf 12416524441) (lf 53332690051153) (lf 92368640737296)) (node (lf 15100813457) (lf 9445602264933595545760) (lf 16175145129) (lf 105565196386356))) (node (node (lf 11208302727) (lf 1532077) (lf 6376005711) (lf 901182)) (node (lf 1220629) (lf 132504104607919) (lf 122060220711062) (lf 3277117)) (node (lf 14698111123) (lf 4228341811) (lf 9445746397716005126304) (lf 98966247473176)) (node (lf 55528088969221) (lf 13758931077) (lf 7315693613) (lf 126456722931776))) (node (node (lf 92918464454791) (lf 11879686285) (lf 62128917192783) (lf 3260675)) (node (lf 810731505810817156) (lf 3959857203) (lf 14832853147) (lf 3162443)) (node (lf 12819062935) (lf 12685107381) (lf 61029808365639) (lf 12885426211)) (node (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 132507192058063) (lf 1925315)))) (node (node (node (node (lf 1597587) (lf 15772450916) (lf 1597587) (lf 1597587)) (lf 216195324652584968) (lf 876623) (lf 141303419117745)) (node (lf 13758734477) (lf 16040468655) (lf 16175079633) (lf 3244321)) (node (lf 14429642887) (lf 104465954029718) (lf 6376087639) (lf 3309933)) (node (lf 1581217) (lf 35738356162593) (lf 16175145191) (lf 98967321215016))) (node (node (lf 11074183301) (lf 8560118005452542083208) (lf 7315497029) (lf 17249018073)) (node (lf 7674638256168252850312) (lf 62125695672361) (lf 6174572564) (lf 3244331)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 53332622934048) (lf 13087408144)) (node (lf 1335331) (lf 1597507) (lf 893035) (lf 123157382692916))) (node (node (lf 13355901063) (lf 1925295) (lf 7449862223) (lf 141303956250817)) (node (lf 29138736029701) (lf 132503030833321) (lf 16711885015) (lf 3244351)) (node (lf 14832607381) (lf 104466222637210) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 132507057627309) (lf 136352327729216))) (node (node (lf 11342520455) (lf 15906218149) (lf 53331750395921) (lf 3350935)) (node (lf 1252013892092182534) (lf 1482805) (lf 6510321755) (lf 3293515)) (node (lf 12819030159) (lf 12685058221) (lf 60480052543558) (lf 1335363)) (node (lf 25841275035655) (lf 14564253833) (lf 1080995317913600174) (lf 16644595832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20de1ef85190989 0x3d40f7837f0629 0x3d40f483149073 0x20f625484c69077) (w 0x20fe13d827d02c5 0xf6a420c5a7081d 0x38c18548438c72 0x211e284853e908b)) (q (w 0x10ca424c5e70cad 0x131a425c52d0a4e 0x12a425c484d8c62 0x5340768162909f) (w 0x414085802090a3 0x14a41f384d090a7 0x1ad639286b490ab 0x215e3ef834b0f41))) (q (q (w 0x1e8242cc1a70289 0x98a42dc343067e 0x51242ec38d0726 0x15742bf485f834a) (w 0x13ac273881890c3 0x1db4272876090c7 0x6b43ef486590c6 0xd2442b48679032)) (q (w 0x21ae39786f890d3 0x215c43483450f69 0x21a61a2885e90af 0x21b627384e11001) (w 0x69c3d488690fa5 0x16e43224869828a 0xccc19b87a090df 0x1d54198875890e3)))) (q (q (q (w 0x8342c8487390e2 0x21de1f6859090eb 0x1db243cc3ed09a9 0x215c3aa8759068e) (w 0x21ee29584d290af 0x1f4a43ec4a90975 0x207c131487f89ce 0x7ae0e481e303d6)) (q (w 0x3fa440c3ef09a1 0x66c0c248838d22 0x221e2d98644910b 0x4f22a0c51b0a81) (w 0x66c09e488981e2 0x223616d82629117 0x1a5a447c19b030d 0xd143cf467b8cf6))) (q (q (w 0x1bfa34bc85b0f6e 0x94421086c10e22 0x2246105832490b7 0xc52449c3ef0041) (w 0x19fc361489583c6 0xfbc26a46c384a2 0xe44105831e912f 0x226e317856e9133)) (q (w 0x1a4a44ec19b027d 0x179c32d489f8e56 0xcb419b879e9143 0x1a4c395870c9147) (w 0x1a6633f86988d27 0x82386c27304c5 0x20323ffc79d0ffe 0x164a452c4e109d6))))) (q (q (q (q (w 0x82418f48a7841a 0x1efc0dd87b69153 0x224e1e588929157 0x22b60e481cb047d) (w 0x82457c52b09a1 0x18c425d48b181d2 0x1b0636082509167 0x22d62d3820f0481)) (q (w 0x188245bc4690c01 0x83419248b98892 0x54e0a984fa9177 0x214a45ec2df0485) (w 0x214e08787850fc6 0x188a45fc1cb0649 0x23062db824304fe 0x22c2461c1d5061d))) (q (q (w 0x23c09f48b181de 0xcec1978756918b 0x23260778146918f 0x1c8a465c51b0989) (w 0x17d4466c42110d6 0x23463958672919f 0x90a469c00f0d7e 0x23562f0827904fe)) (q (w 0x1bea46bc1d50441 0x2346210800f11a2 0x151246cc72b0df5 0x7542b748db832e) (w 0x19f633f867c91bb 0x19fe25b862d0ad5 0x1d7c46fc4a91195 0x522470c3dd07da)))) (q (q (q (w 0x238e25c80c7818e 0xee2472c1d50ae1 0x9e431048e786c2 0x23a631085e30c52) (w 0x192a475c36b0751 0xab447548ed8ba6 0xeec1be885c91d7 0x23c60cf88ef877a)) (q (w 0x98c42e8375076d 0x23d607c813291e7 0x3a47bc4810a85 0x1912339c6750ce6) (w 0x18c425c4675866a 0x12e247dc50711f3 0x18d440148fd8a0e 0x23ec18681d511ff))) (q (q (w 0x23ee283884f07da 0x88a47cc8f90619 0x38c47d490183fa 0xfb43d348fb91c2) (w 0x141c071884f11f6 0x178a470c8e1041a 0x23ee3118629088a 0x1ef2481c14f0311)) (q (w 0xf7431b83ed11be 0x1bc09948e191c2 0x241e1b5864c920b 0x4ba484c5c90c49) (w 0x10fc324490b81f2 0x243e2e587b2921b 0x23e2469c8d304a1 0x241c3cf491181c6)))))) (q (q (q (q (q (w 0x1afc12849138f42 0x1bee37d84208d7f 0x98a1b9c37304c5 0x1f6c1bbc37f06ee) (w 0x245e16388d6922b 0x3a48cc0e30619 0x622336c66f0cda 0xe441da466f829a)) (q (w 0x2476071884e9237 0x3e4265491f8a0e 0x248e2e586489243 0x24960e081c51231) (w 0xe22493c3cd096d 0x1be439789298dba 0x544219492b8842 0x24be28d853e925b))) (q (q (w 0x1a92498c3350fa1 0x190419149338e5a 0x24de06f8134926b 0x242249cc0970179) (w 0xb9405e4909855a 0x24f628d87a69277 0x231a49fc14d01a9 0x26c1314941824a)) (q (w 0x251627586449287 0x22c6458819b0281 0x22c2068c0d1030d 0x4341e586410c7e) (w 0x18fe47080610396 0x19062e9836f0c95 0x21ae210886b0e15 0x51a458c2a30155)))) (q (q (q (w 0x13ac1a589478126 0x252e07c84c89293 0xdca4a6c2c50751 0xdf4131437386f2) (w 0xcec4a2494f86ea 0x162631f88e10b12 0x6340c4846b1259 0x154a31fc3cb1096)) (q (w 0x434191484b8a56 0x18bc2b648e18676 0x1114311492d861a 0x29405f49518c52) (w 0x25562f3865492a7 0x1034208849f0b75 0x24cc35d495789b2 0x133a499c25103c2))) (q (q (w 0x46c26a49598a4a 0x25762f3858492b7 0xc924afc55d0b01 0xc524b0c05f00c2) (w 0x11a42ff4963839a 0x17c42f9885a92cb 0x25a627e855092cf 0x5124b5c2a10429)) (q (w 0x25844b5496d80ae 0x45426a83250646 0x25be2f3895e92d7 0x15fa4b8c5e70b01) (w 0xb5c47949738bce 0x182a479c8ef05c6 0xf3c25e49758bce 0x25de2d9882e897b))))) (q (q (q (q (w 0xedc1de82e310b9 0x25ee295855892f3 0x25ac4bec115117d 0x1234294855892d7) (w 0x2606287855a92ff 0x260e292850d0aa9 0x192a4c2c0891191 0x3e419249878b96)) (q (w 0x51401a81409313 0x26362ce86449317 0xeea4c7c0f10629 0xb8442e49918532) (w 0xc824c9c3b7077a 0x53c1af49958422 0xd401b8314932f 0x1c3614d870c9333))) (q (q (w 0x15c24cdc0590b21 0x19f4007496392c6 0x267616b83728cfb 0x26461c789910641) (w 0xc924cfc0570649 0xe3c1b949a18426 0x6324d1c3bd0776 0x28c05f49a5814a)) (q (w 0xc8c1508324934f 0x26ae1f884129353 0x26b616382c50e99 0xe5c18f82a30319) (w 0x26c614c831e935f 0x160a4d9c4a50181 0x9cc17849b58aba 0x1cc4164876a936f)))) (q (q (q (w 0x26ee05384729373 0x26f624f859f0825 0x26fe02b805b0171 0x27060d6885d0775) (w 0xeea4e1c3cd0089 0xc7a4d8c38f1362 0x139444349c58722 0x26f61f889bc910f)) (q (w 0xf4c21088d90dd1 0x271e2e585d111b3 0x26764d1899d12f1 0xde61bc82e30779) (w 0x268e01e827d03ed 0x268a458c05b1161 0x171c30049a38392 0x17f62e385fc8c03))) (q (q (w 0xf6a1fbc3cb07ed 0xf2442143db8792 0x215626c88549087 0x17fa10ac1cb0429) (w 0x17142f045ff8b8e 0x178e2e285e28bc3 0x7d20fbc1c903ed 0x7240fc41f58392)) (q (w 0x7ee0e481fa83f3 0x1c3245bc5c7116d 0x171c4b2470d8392 0x221e32e888692cb) (w 0x8122ecc5bf0bb1 0x70c10342058386 0xbf60e282fc840f 0xf8a1e9c3c107a5))))))) (q (q (q (q (q (q (w 0xf0c1f243e38786 0x7760e081dc87cb 0x157a2fac5c10be9 0x7040ef455f8b86) (w 0x7860e081e083bf 0x22d244cc11d1131 0x1de448a48b580fe 0x272626f8896922b)) (q (w 0x2352460c2df1181 0x68431f48d58b8a 0x272e0d489928c7f 0x271a25ec50b0979) (w 0x17044b349c78b7e 0x19e633c800e92cf 0x3a338c671001d 0x1aec128400f8cee))) (q (q (w 0x94635e82508cef 0xbf235dc6cb05f9 0x1b3c17e46bd8d9a 0x1b2636482fc8d97) (w 0x108217ec6d105f9 0x1be421046cd8dee 0x1b4637e84208d9f 0x108237bc6ff0841)) (q (w 0x1c5c2af44218e02 0x1bf638c855e8df3 0x19da2afc7150abd 0x1cb436446778e5a) (w 0x1b3639686cc8d93 0x1a9a2afc72d0abd 0x1cbc38e46a78e5e 0x19c639786708dff)))) (q (q (q (w 0x1b3a128c72f04a1 0x1cac34146cf8e5e 0x1a2639586888d07 0x1aca354c72b0d51) (w 0x1cac37446b38e56 0x1bc639586f08dd3 0x1be235dc72b0d75 0x1c9435546f98e56)) (q (w 0x3e392800e8d57 0x1a32368c7250da1 0x1c4434d468d8e22 0x1a8638886a08d37) (w 0x1bca375c7110dd5 0x1c4438446f38e22 0x1c26388870e8e03 0x1bda33cc7110cf1))) (q (q (w 0x1b9437146f78e22 0x1abe37286ae8dc7 0x1ae234ec6e50d39 0x1b9434246b98dca) (w 0x1a3e372868e8d0b 0x1a8a36dc6e50db5 0x1b9436346a38dca 0xbf637282fc8d8f)) (q (w 0x82372c7f70041 0xf2401044298852 0x1c3e3be80208793 0x82388c7f50041) (w 0xf2c01043bf877e 0x109621280208797 0x82217c42f0041 0x1fac01047158f4a))))) (q (q (q (q (w 0x1c663e780208e2f 0x8238ec7fb0041 0x1fbc01047258fc6 0x1cb63ae80208e57) (w 0x82397c7e70041 0x1cfc010475d8f76 0x7e00f84328043 0x10ca39fc7810865)) (q (w 0x6c2194015802a 0x10ce3cb873e8037 0x1c3a372c7970dc9 0x1e54388470f837e) (w 0xefe3bf83be8e23 0x1bf239fc3311131 0x71c2af46fd838e 0x1be60e386f88abf))) (q (q (w 0x1c5a38ac7710e29 0x1de438c47178f1a 0x1c763cd871c8e33 0x1caa392c7850e49) (w 0x1d4c396472b8f22 0x1cbe3c4872e8e5b 0x823aec7750eb9 0xf044e340218e6a)) (q (w 0x1df60ea892c8e6b 0x1e0608881070e31 0x1e960ea889b0611 0x234a3ddc07d1379) (w 0x74c3e7c2f905ee 0x1ffa3f1c30f0616 0x20cc00a801b003e 0x127c1ec84148fcf)))) (q (q (q (w 0x41c3ff47eb8b56 0x9cc0fd47ef8222 0x83c2d388b5047e 0x127c2db841283f7) (w 0x9ac21f885a841f 0x1fd62b6856f0b7e 0x1fde3e485e70f85 0x1c523fdc2cb074d)) (q (w 0x41c3ae4899820e 0x8342c7489b8222 0xb240378226925b 0x48c4df8324937b) (w 0x271e2f28656937f 0x5b24e6c2c70751 0x23424e7c3151346 0x15124e8c4ad0956))) (q (q (w 0x7342b749d388fa 0x12dc06b862d062a 0x22cc18549d5897e 0x80410188d293af) (w 0x276e0fe822093b3 0x277617082d504c5 0x98a4efc3830769 0xfb42ca49e1812e)) (q (w 0x279628b865893c7 0x279e23b847d0841 0x182a471c8e309e5 0x8824f4c5bf0b82) (w 0x3524f5c1c30382 0x3b40a689ed8232 0x27c604a871713df 0x27ce081800f0d29)))))) (q (q (q (q (q (w 0x89407080db009e 0x27d64f581350266 0x10824fbc3290769 0xe4419149f98bda) (w 0xca44fec12113f7 0x28062b1863293ff 0x12da501c18f1235 0x145c29f4a0589fe)) (q (w 0x81c1104a0789fe 0x159c3194a098ace 0x28362f2860e9417 0x25ca4e9c50513a5) (w 0x7c38c4a0f8aba 0x302508c0150036 0x269a509c095010a 0x13f425c49a780f2))) (q (q (w 0x285e1948322942b 0x1f524fbc39113ed 0xca45014a1993fe 0x12ce25986329407) (w 0x7040e3856d0f15 0x220608f88809437 0x15aa50ec5070c91 0xf1c3f48a1f8b96)) (q (w 0x141c2a24a218782 0x28962df864a9447 0x1f54513c5cb1439 0x28ae16389ff1453) (w 0xa1a516c6d306e1 0x3d40b681ef0896 0x1c5c4f88263002a 0x29c0528151029e)))) (q (q (q (w 0x1e340c681890146 0x19624f8c9ef103e 0x6545144a2f86a2 0x1c5c06b89c29463) (w 0x28c25c84b7136e 0x6344e880b1053a 0x194036806913e2 0x27d44f78121033a)) (q (w 0x14fc2898603042e 0x27ac23b84810e8a 0xea41b0854508fa 0x289c3ea83a70706) (w 0x27a451085071462 0xee214eca2b13fe 0xd4432b447d8706 0x270e37b86c1136f))) (q (q (w 0x134208fc11f112d 0x289c40148978a62 0x269c3ff429d853a 0xa3c32b49f19426) (w 0xf0425b49f5851a 0xa3c32d4a2b878a 0x170432b428d851a 0x4cc02782229463)) (q (w 0x19dc3624a3380d2 0x1b3438146c5859e 0x15b251ac4850e07 0x1aec35f4a378b86) (w 0x108251dc3571473 0x175416786c78d8e 0x19244fa82690b7e 0xb3e32685170a3a))))) (q (q (q (q (w 0x1b1451ec3530c65 0xf143bd87f1078e 0x193416789f504d2 0x28fe2df8648859f) (w 0xb3e0ca8193059d 0x151422b8a3f1469 0x290632485d50a2e 0x270c2b285830be9)) (q (w 0x24519804f00a2 0x4d409980db0206 0x9a44fa8a4100de 0x1c9c36886950c9a) (w 0x175428b8a2b0dee 0x28fc2a284570c92 0x9a43284009853a 0x19fa520c5d71387))) (q (q (w 0x1212521c5d5079e 0xd9432647018e02 0xa741678008948b 0x1b144ff8776859f) (w 0x193432c828d06a2 0xb3c29f81950326 0xa3614e8a3f1482 0x257a167c0510b05)) (q (w 0x4d2520c28f0516 0x15b2523c06d01c2 0xf3c4e84a498aba 0x292e51584b9097e) (w 0x116c526c45f0afd 0xb3e02782ce949f 0x29460eb802f0add 0xc9a529c55d0ad5)))) (q (q (q (w 0x170432a4a558242 0x29661c2865894af 0xca452dc37b0629 0x297e220856a94bb) (w 0xb3a530c3ed0b19 0x128c2074a638aba 0x150c22c865494cb 0x16fc51b4a678a3a)) (q (w 0x175c134864a946f 0x29ae1c283a494d3 0xf22536c5650c65 0x157431940438086) (w 0xa36283828c94df 0x29c606d80cd0971 0x19e435481e11465 0x28ce52286c10d7e))) (q (q (w 0x1e2c40e82ff14e2 0x29c60ca8a470fd2 0x29c409780db1465 0x1fa43c5881d05fe) (w 0x65452382bb055e 0x7c00d87169467 0x9ac4e14a71802a 0x141c5198a189387)) (q (w 0x1b4113428d851a 0xe1c1d34a1983ae 0x35c0e68a5a9467 0x29ce1c1865894b7) (w 0x2842021c1c90085 0x19cc3834a118fb6 0x1bc525848501b6 0x19fa53aca2b00d2)))))))) (q (q (q (q (q (q (q (w 0x192221bc4370876 0x274453bc4b70ad2 0x4cc1138225009e 0x28ac5238a3f14ea) (w 0x14fc53ac43708ae 0xa3414e89eb0a8a 0x35c52e4a798a0e 0xb943134a5d839a)) (q (w 0x1804131866914f7 0x81c52a8575072e 0xdc40fe834f0496 0x15a436a86b10442) (w 0x19cc33885c904e2 0x114c25686490c9a 0x4b452584b9097e 0x1ddc3e682ff00d2))) (q (q (w 0x28643ed87790fb2 0x16fc2e1856a8dab 0x98c2f28a7a94fb 0xe0c1ca83970cae) (w 0x8942e481fd14aa 0x1de436a86690c92 0x1f7429a84a30fb6 0xa340c981950e76)) (q (w 0x1b5653c829d0a0e 0x29e605384910179 0xc9a36ac9ff0da9 0x89407c8a7b83fa) (w 0xf2a53fc3830266 0x9b44994a81803e 0xc9c03681fd0442 0xd441c3812114fe)))) (q (q (q (w 0x6541d483a70706 0x207414682ff0faa 0x1922146c6d50f16 0x1c7c2ec49338876) (w 0x24cc1388a7f8dee 0x141c2a2864d0c92 0x1fa440e8a67140e 0x2a1639485f49507)) (q (w 0x1c5a543c6f10df5 0xbb42518a13134e 0x63c0c9874513de 0x1b54410828d1506) (w 0xdb4469428d853a 0x234e1b28a6a8dab 0x29ae15782bb0d81 0x2a0e2fc82110b1d))) (q (q (w 0x7c00a801b0e49 0x2453a4a899012 0x1e0c283853f0a8a 0x261468803053a) (w 0x280a53ac1b5017d 0x64c3a082ed06f6 0x2440581950fa2 0x27c2004c29d051a)) (q (w 0x12ac25b428d833a 0x24060e68900853b 0x1f9a4f8c3ed0825 0x2f2501c489092a) (w 0x145c37b4a8b812a 0x145c37d4a8d8a3a 0xfa42c94a8f8a3a 0x12ac5024a918bee))))) (q (q (q (q (w 0x2a4e10c856e940b 0xc8454ac1fd0449 0x2a66283853e952f 0x98a23fc47f0a89) (w 0x19fa171c2e305ae 0x2a0233fc5070b96 0x2f2540c3e707de 0x6c38e4a9b85b2)) (q (w 0x105254ec82f003e 0x2a7e042849707ae 0x2a8620980390815 0x22551c3db0815) (w 0x86430540098c6e 0x1032552c56d12be 0x29405e4aa787b6 0xe5c4ca4aa985b2))) (q (q (w 0x2aae2e58974932b 0x2a962ae85e71549 0xb32556c4650bfd 0x29041d342cd8d8e) (w 0x293e52785428d8f 0x1c7a557c05307c5 0x2ac62ec83d30dd6 0x293c22c84550afd)) (q (w 0x2ace16083a8949f 0x77255ac2090641 0x14d43344ab784de 0xf4407084be9573) (w 0x2af61b5864a9577 0x2afe33b871b0bb1 0x2b062d9865f0c89 0x14b4561c4870ab1)))) (q (q (q (w 0x2b1e23383f6958b 0x1c52564c5cb0c15 0x5040a280eb00fa 0x22407981469597) (w 0x2b3e0a68714959b 0x21ee26e810f10f5 0x18aa4cdc0571335 0x24f43d44ad18bb6)) (q (w 0x2b5608a84d295a7 0x26c56bc0ef02d9 0x2b6e08a84d495b3 0x51256ec4810a89) (w 0x1540a34adf8216 0x11d42074ae18282 0x19b437383d295c7 0x7de0fb831495cb))) (q (q (w 0x2b9e07480ef0e29 0x2ba62c685890b1d 0x2bae07780810279 0x2bb608b811d0e29) (w 0x852577c0ed0e29 0x27744784af180ba 0x38c25c437586ea 0x2bd62f6865495e7)) (q (w 0xed21bac3751395 0x24f24e5c1a913ba 0x127c315493d93fe 0xc7c02d818c95ef) (w 0x2bbe07a8aee95f3 0x270e1b689c30751 0x136457dc49f0ab1 0x13bc27884b895fb)))))) (q (q (q (q (q (w 0x21f409484c895ff 0x2c061e083c50786 0x1f9433181b91339 0xca43f9877f0a0e) (w 0x2c0e1e083c5096e 0xf041e280e30975 0x2c1458187b8960b 0xedc1ae870c9607)) (q (w 0x2c0c3fc470d877a 0x2c1e1b589869607 0x2322584c6610aa9 0x141c51548c9810e) (w 0xf1c1e286329617 0x127c26c8550961b 0xf1c1e0856a961f 0x2c4e047873c9623))) (q (q (w 0x2c561e283c31195 0x304053849d0029 0x1cf404080950172 0x1fcc16382c50ff2) (w 0x154a58bc19b055a 0x132258cc529090e 0xefa58dc3c50786 0x4fa58ec01f002a)) (q (w 0xf0446e4b1f8112 0x6940a04b21878e 0x2c9604981429647 0xc52593c4c90fc1) (w 0x2a84551470d8e1a 0x2ca635481de9547 0x3bc0b68033027d 0x134c23384d48067)))) (q (q (q (w 0x2cae0d188c488cf 0x2cb60d1808d0279 0xe9a591c3491645 0x2c843d14b2f858a) (w 0x2cce0dc85569663 0x25ca59ac07d0289 0x23da4b9c3c70786 0x21741da48f78326)) (q (w 0x2ce658a87e0966f 0x2cee29584d91101 0x154a59ec0d70975 0x13f45154b3f8926) (w 0x2d0e24f85569683 0x2c763f9801b1639 0x17825a2c59f0c41 0x14b42a945e1850a))) (q (q (w 0x2d26032813e968f 0x2d2e29285291639 0x144c29584c50fc1 0x23b25a6c3c50786) (w 0x78411348ed86da 0x2d460d08552969f 0x143c2a84b538a1e 0x13ee28684fa96ab)) (q (w 0x3025abc2c70c1d 0x15ca5acc49d0132 0x1f42144b5b839a 0x2d7e1f8858c96bb) (w 0x2c744ad8b5d0821 0x2d763f9877f1502 0x13e41df80e901a9 0x4545ae84d3023e))))) (q (q (q (q (w 0xc8c0b9814489f3 0x2d7608a817389a6 0x8545b0c383064d 0x7d40cb82530ff6) (w 0xccc19683370f9a 0x1cf43f2857316ba 0x11141f783ed0ff2 0x104424a84970926)) (q (w 0x111627c8115082a 0x13e61c18a95064d 0x2a561628197074e 0x1f3454a887b0fc9) (w 0x1cf443c896b0666 0x194049808f0f46 0x134a222c115088a 0x1fea54ac4931696))) (q (q (w 0x125439e87f9032e 0x14bc2694b4b953e 0x2c745b08b4a96bb 0x1f342c181fd16ba) (w 0x1fb41e383c30666 0x118454a87e507da 0x45404484150822 0x1184077814288c3)) (q (w 0x111608a84450112 0xefa230c29f0c01 0x4dc044807d127e 0x127c20a41378272) (w 0x35c07c889c952b 0xf141e184bb0992 0x11143f081370782 0x1f942228b38826f)))) (q (q (q (w 0xf141e1894a913b 0x1f8409b88591297 0x502222c89d088a 0x22741e081a7167a) (w 0x2cf209bc137078a 0xefa44ec3c1078a 0x4dc02a81070112 0x83411f4137888a)) (q (w 0x2c760888b34888b 0x1fb259cc1b30281 0x16642d587f912e6 0x4545934137826e) (w 0xf141e18b2781f2 0x2d2e0d987e4967b 0x144c5b1c4750aad 0x2d9e27087e096cb))) (q (q (w 0x1f925b4c137162a 0x4de09b8b6909ce 0xcb419b8b310f71 0x2cc60498b3096d3) (w 0x1fa25b5c0930829 0x2d2a598c1371662 0x2cc40a24b4b9616 0x2c843d183371696)) (q (w 0x454590c1370fd2 0x1f844a58b209663 0x2c2c3f284e71662 0xddc59e89a89297) (w 0x22742b781cd062a 0xf1c1e087f30efe 0x1ee419681370fd2 0x1040a141379296))))))) (q (q (q (q (q (q (w 0x16456d40398072 0xe0c15683a2913b 0x504201813c9297 0x35c593819b026e) (w 0xf041e283c30976 0x2c860498144826f 0x6cc09e4b2789ce 0x2d2e5b481369663)) (q (w 0x1afc11086b3040d 0xe144b9830511da 0xb1c1d18b0d070e 0x1e8c00587f10ef6) (w 0xf141e084bb066e 0x1f3419687b906d6 0xc9a5b4c1370666 0xefa5b6c383167a))) (q (q (w 0x7f402d8221162e 0x6340a8814d16da 0x1f341c18b4d0312 0x6cc19b87a30666) (w 0x12ec5868305167a 0xcb43dc83c10fca 0x2afa58bc3c5026e 0x2c5c1d182af0576)) (q (w 0x1dec58682f70c96 0xcdc3d184190fe2 0xcb43dc836b1696 0x2da409b83330f9a) (w 0x65c589813e8833 0x35c19987cd031e 0x1f8408a83c10976 0x4dc1e283c31196)))) (q (q (q (w 0x66c5a44b0d8832 0x2c341d48307044e 0xcdc3d183330f9a 0x1ee41e084bb01ae) (w 0x232c3f08115065a 0x10641e283c3026e 0x9f613e81f4961b 0x232c3f084e11619)) (q (w 0x2c3620c83c50786 0x10641e188cb16cd 0x1cf40d788c5078a 0x1f8408a8b0d058a) (w 0x106425d80d71196 0x1f341e083c50786 0x4dc19b87a30666 0x4dc582875a826f))) (q (q (w 0xe941a98a388833 0x343f8877b1476 0xaec5b083a68ef7 0x91c35e86b5040a) (w 0x7f4006800b0ef6 0x49c25d400b8526 0x15fc2c186330016 0xf1c1e083c50786)) (q (w 0x132407c81370eb6 0x10643f083c50786 0x5b404b873c8017 0xe9c5a0837f058a) (w 0x21f40d080d7024e 0x1e8c58a82630fca 0xcac1c18397072a 0x1fcc3bf8325064e))))) (q (q (q (q (w 0x1f8409b875b0782 0x3607c84190f72 0x5340a78943077d 0x2d041bb816702da) (w 0x13b443e81a101ae 0x4dc1e087f30efe 0x84410987e10c76 0x1fb420c87b9001a)) (q (w 0xf141e184c90016 0x18e43dc400b8fc2 0x13643f2400d960a 0x1d6a005c00b1616) (w 0x2c0a006c137001a 0x1f3409b875b1442 0x8fa005c00d0016 0xdac1d2400d8116))) (q (q (w 0x2a8422483da8423 0xa7c2ff477b8816 0x2236168888c8fdb 0xfda4a1c4a90991) (w 0x102c20a846900b2 0x1104277842088d3 0x160c14982049473 0xce44374b058afe)) (q (w 0x26ee24589ba961b 0x2c4e06e80e50cf9 0x1cb258bc5070c99 0x1da400a801b003e) (w 0x34606780d0967b 0x2d2624384930035 0x2a725a5c35b04c5 0xc7a54ec82f002a)))) (q (q (q (w 0x22c41998b4d821a 0xfc01a823896cf 0x1f3e3e7830a96d3 0x4f25b6c36f0c99) (w 0x166c43a4b6f811e 0x29b41378abe96e3 0x2afe326864b0882 0xdbc184826f0ca1)) (q (w 0x2dce22a83e48ca3 0x1c3a5bac51b1079 0x3d43874b77823a 0x1dde1c8877696f3) (w 0x23825bdc5cb0ad9 0x25c43c74b7d8706 0x70c2d585990f32 0x12a43c14971838e))) (q (q (w 0x1e642db859f12d6 0x25c43c58a1b0b96 0x7140e38633065a 0x2e0627e864c96ff) (w 0x18cc25484e10f05 0x2dfe0e381c516fe 0x1e1c03283cd12ad 0x160c004822307ba)) (q (w 0x16dc2cf876f0f1e 0x286c2b785cb0f32 0x12a43c189710f16 0x7040e281c30c66) (w 0x18dc5bf8751038e 0x1e6609188908f1f 0xc524abc1210649 0x3b45bc497186ee)))))) (q (q (q (q (q (w 0x286e19583250416 0x2ddc0f48035047d 0x33c195878f063a 0xc8402e8b7896ef) (w 0xcac50d80cf16ee 0x71425486329437 0x7a411d4b77838e 0xc8408d829b0e1e)) (q (w 0x1e643c782091352 0x7a44b84b798656 0x6fc08d870f16ff 0x2de419587990f26) (w 0x2e0e50d8b770f06 0x286c3c981bf16fd 0x2ddc3c1832b16f2 0x98c0f1897096ff))) (q (q (w 0x2dfc38780d506ba 0x1e645bc8b830646 0x1e4c0df8b770f06 0x1dda0dfca1b0656) (w 0x4f40d78733058a 0x1944f5832301e2 0x1dbc0e081c30446 0xd76086832d037e)) (q (w 0x1052387c1b50769 0x1e1c1e684a109b2 0x18e43c580090ade 0x1bc3998b770f06) (w 0x88c032835d0ea2 0x1e3c0e381c10386 0x4d20dfc1bf0ede 0x16e44a241c780de)))) (q (q (q (w 0x1cce23885fe86bb 0x25523bbc51312a9 0x146c32a47878a36 0x1e3e2ec864a8f17) (w 0x2cda3c9c507109d 0x88c3b74799834a 0x25c60c9853e8edf 0x90a4f5c1270995)) (q (w 0x24943b94a1b83ca 0x139c4a34925837e 0x2cde049813c928f 0x1dcc0e081c50619) (w 0x146c29e41bf837e 0x1dce26f8644838b 0x1dba5bcc10910f1 0x4fc0a08065066e))) (q (q (w 0x7040df80d70386 0x1e0c270810d0336 0x138443c41bf96ee 0x70e1f68b708383) (w 0x2c923a8c9250ea1 0x6fc3a8476f866e 0x4de09b875a837f 0x1be237ec3c70df9)) (q (w 0xf1c2af46f9878e 0x178622785e08abf 0x1eea3a8c4e116f1 0x2c0409b475b89ce) (w 0x1eee26c8b188f07 0x290a43cc5bf1471 0x2c0c09b49258a16 0x2676194899c9473))))) (q (q (q (q (w 0x2cba0fdc01103f5 0x1fc0fd4a438322 0x10de21c843683f7 0x1d3a580c50b1265) (w 0x1ffa581c7b50122 0x108258cc7b500fe 0x2372592c4ff0a0a 0x76c18648dd8aba)) (q (w 0x80c034822296ef 0x2b960df8ae496f3 0x12c432a867d13f1 0x29c24fcc1bf095e) (w 0x6e42ad4a71903e 0x1ec105823e96ff 0x3ec1ef88d09707 0x23460df883d098a))) (q (q (w 0x2b942108503096d 0x12da5c2c1bf0cfa 0x1b525c3c50b121a 0x12e425b864d005e) (w 0x1a1c07346d5837e 0x2cda5c4c1bf0cda 0x99c0f043438686 0x42c082872e9717)) (q (w 0x5400f8020971b 0x14f25c7c74b0036 0xcc418f4b918a0e 0x38c3be4b938722) (w 0x1df425a88e4972b 0x2aca472c5cb0c92 0xa045a54ab38322 0x223c0b28167054e)))) (q (q (q (w 0xfb44ac42818312 0x4403c8aa6854f 0x2a9e28f8654911f 0xf925a5c1ab030d) (w 0x28542a94b978dea 0x147c290885a942b 0xbdc4224b99837e 0x126c2478014908b)) (q (w 0x259e0df89669737 0x27623f1c1bf0fc5 0x6fc3fa49d9837e 0x19b60df866c8feb) (w 0x19c2007c1bf001d 0x6fc4e84671837e 0x19f60df867c93a3 0x19e2339c1bf0ce5))) (q (q (w 0x6fc3604679837e 0x1b0e0df86c28d83 0x19da35fc1bf0d7d 0x6fc1284677837e) (w 0x292e0df8a4a84a3 0x216a4f9c1bf13e5 0x6fc51d485b837e 0x29ae0df8a6a9477)) (q (w 0x1f3a362c1bf0d89 0x6fc55f47cf837e 0x6fe0df8b12957f 0x2c4e07480ef0ffd) (w 0x1b025cec59914c1 0xb0442d4b9f8cf2 0x166c2c742c1946a 0x7543d34ba1841a))))))))) (q (q (q (q (q (q (q (q (w 0x9cc3124ba39006 0x19b4340427384fe 0x77c33c86ac84ff 0x1afc35982048d03) (w 0x5400d872e974b 0x10825d3c815003e 0x46c2694ba98cfa 0x5ac0b7816c9757)) (q (w 0x5be0ea830c82d7 0x22d4120808b0e59 0xdc11d48b58b4e 0xcb44d44bad8482) (w 0xc2c0168680975f 0x7cc2b946818612 0x195422b860883e7 0x19c44414bb18bda))) (q (q (w 0x9c13387ce9107 0x4bc09a830f01fa 0x1f3e27088c484cf 0x1bea462c0c51711) (w 0x17d25d9c5190a2a 0xce41914bb5851e 0x2ee62728814976f 0x16525ddc5a30c89)) (q (w 0x2840b14bbd841a 0x504372808f01a6 0x1da44c28ae1028e 0x109c12c80d701c6) (w 0x171c24f8620977f 0x146c32c4bc18b8a 0x1d2c176882e9787 0x7542b9881e978b)))) (q (q (q (w 0x7f41fc8221039a 0x17142e3858f0b1a 0x2d7e2e38b5e87f3 0xf925e3c0f10ed1) (w 0x5025e4c6fb0de2 0x33c0a34bcb81d2 0x4443724bcd828a 0x25dc4194bcf820e)) (q (w 0x2f4e0ea88f897a3 0x15125e2c06f1789 0x38c0984bd58326 0x43c27084d297af) (w 0x64c544876917b3 0x14f42a285130a36 0x2f0423a8ba70a0e 0x109c2e385ab0c42))) (q (q (w 0x2f6e2e28431085a 0x12fa5eec1fd0641 0x7341838573079a 0x141c3268bdd0442) (w 0x198c30d83b1174e 0x2e3c31c87c717b6 0x10b421382ad05da 0x1ec41c885c50862)) (q (w 0x1c1457f86ce97b7 0x18b45c2848301ba 0x19542e88457009a 0x25d430785850b02) (w 0x16f433285350bce 0x8940e9882f0fe6 0x18d45ee87c70442 0x1ec41c882ad0c72))))) (q (q (q (q (w 0x207c5ed82f3015a 0x2b61d8825f04b2 0x120a5efc11d0dc9 0x148421d87038e06) (w 0x19543078aa70a36 0x1fcc2de85e712ea 0xd840d483b697c3 0x2e025f1c5070c9a)) (q (w 0x2f9e1db8be586c2 0x179c3078b650ca9 0x2f8c40a81bd17ce 0x12dc01788d896cb) (w 0x16f4254884f154e 0x2a225f1c5e70fe6 0x155c27e8be309b2 0x11d428984570ab2))) (q (q (w 0x25d430786550ba2 0x10c421684270bce 0x1a41f14be3905e 0xccc1128585167a) (w 0x2a3c42d86f10402 0x174c1a884770a2e 0x1e2c30786550ba2 0x179c42489750c9a)) (q (w 0x16f4218842d084e 0x2f8c5d385070fe6 0x109c1568b65075e 0xbcc1c88431085a) (w 0x2f6c417825f04b2 0x2b605687b1103e 0x8521d7c5d310b5 0x15d412f831f113a)))) (q (q (q (w 0x1384087839110be 0x7545ee822090bf 0x217c59e80090f8e 0x1ec42b08391055a) (w 0x109c21684311512 0xf74507485f815a 0x128441785bb0826 0x194037874b05da)) (q (w 0x2b42b087b10aea 0x5125b2c63b09b2 0x1da426e81bb022a 0x205454b806516ca) (w 0x1ec41c882ad10be 0x109c21684311512 0x2a5e19487c690bf 0xab45b2822703aa))) (q (q (w 0x2b8a5b2c0ad0f62 0x179c507860f07ba 0x1d2c176882f0b76 0xf34113806500de) (w 0x243e381d511ba 0x15d41568b65174e 0x10c454487b10ac2 0x2b431d8427085a)) (q (w 0xccc3b44a0f90be 0xc7a42fc85f141e 0x75411081fd0242 0x1ec40568391055a) (w 0x109c21684311512 0x283e42f8833066a 0x1f1a571c96f105d 0x217c4198637141e)))))) (q (q (q (q (q (w 0x89c2e58bc490bf 0x1ec405682ad1492 0x285c5788320941f 0x15d41c8825f15e3) (w 0xbb45f0882e96cb 0x1ec4156806f0e96 0x4343b4485f90be 0x7f418f885f178b)) (q (w 0xe441568221044e 0x1f1c3d880ad03aa 0x283c59e485f96ca 0x10b421381d50666) (w 0x2b442f87b10862 0xcc4056c85f152e 0x283e240860e90bf 0x2f9c2ab4a97974e))) (q (q (w 0x11d42408815035a 0x179c4aa860f0a26 0x2e3c174882f10be 0x109c218842d05ce) (w 0x2d961568391015a 0x105428d804110a5 0x25242758655028a 0x2e9c25385b90126)) (q (w 0x109c218842d0cc2 0x1b92253c82f0bce 0x51420a805f0082 0x251c2738413179a) (w 0x11d440f85b10126 0x19944ba860f0b96 0xab441785e7094e 0x217c05682e905ce)))) (q (q (q (w 0x2a5a02fcb650766 0x10c421684270cc2 0xc418743b38bce 0x213c43e864711b2) (w 0x2bfc367870b0a46 0x207c31c87c701c6 0x183c2e585d108f6 0x199429a895512ea)) (q (w 0x179c3f985bd0766 0x2d9402f8b3d105e 0x2b417382e9171e 0x10c42168427055a) (w 0x2b62d1867480bf 0x156428984a90989 0xf7417984a1037a 0x2f042c7858d041a))) (q (q (w 0x2984404825f04b2 0xece02f88270b8e 0x20242c683dd11bd 0x17c41385c714c2) (w 0x10b421883b3174e 0x3e450b43b3884e 0x1ec41fc89430f8e 0x2984404858f041a)) (q (w 0x171c1c882ad07ba 0xecc2c6805f104e 0xece2e3805f104e 0x2e5a1fcc06f0449) (w 0x13f4324447b8cfa 0x209c2e389e2894f 0xd844c3467580be 0xc9c1ee892090bf))))) (q (q (q (q (w 0x3e441e49218b2a 0x235c3e38a1713c7 0x1ec4538892103fa 0x109c15685a70b32) (w 0x209c28d8431085a 0x24862e3839100be 0x29c400488d70f8d 0x7f411787b10b32)) (q (w 0xab44908a890cea 0x209c218842d084e 0x217c1db467580be 0x29c446b87c70652) (w 0x167c2cc81bd105e 0x1ec4112806f0e96 0x109c15681fd045e 0x17c4138431085a))) (q (q (w 0x217e33a88150722 0x3f44fc85cd094d 0x286428984cb098a 0x202453885590ab6) (w 0xfb42cc83fd07f6 0x16f4218842d084e 0xbcc0de83dd0fe6 0x97c12c82ad105e)) (q (w 0x217c2ca8675102a 0x1ec42e3805f104e 0x2cf402f88270b3e 0xecc213842d0862) (w 0x17c41383b30b4e 0xe441d883208767 0x3d437244a78766 0x1f1c18a8a17019e)))) (q (q (q (w 0x7342cc8a7111ae 0x8bc10987b10442 0xeb415684a703fa 0xe4402f88270762) (w 0x109c21684310766 0x140c2838702894f 0xc8a33ac7f30b7a 0x20244a1885f81f2)) (q (w 0x171c2c683dd14c2 0x129c1c883b30762 0x24b21d9c05f104e 0x250c40444a78b8e) (w 0xccc19180f9022a 0xe442e3858d07ba 0x24861d9805f104e 0xeca4fcc599103d))) (q (q (w 0x235c4fc4a618666 0xe445308b4c93f3 0x2f3c1914a618766 0x29840fe89f8952f) (w 0x17c41382ad0f62 0x209c49085a71242 0x43450b405f80be 0x17c3e383b30722)) (q (w 0x3ac07986e480bf 0x3ac08281408767 0x25b2075cacd0796 0x169c178492180ba) (w 0x17c12f82590b3e 0x1974252862092db 0x249c54a49f9902a 0x6342a980b309fa))))))) (q (q (q (q (q (q (w 0x6dc25484c50a26 0xbbc17884a507ba 0x249e12f825900be 0x249c530c3ed1011) (w 0x171c2c7831b062e 0xe9c09384b8924f 0x154c19184fd0706 0x3ac28980f90ed2)) (q (w 0x1e5c25484c50992 0x17c3ed83dd055a 0x144c42f84ca81d7 0x19341c184fd0aa6) (w 0x3ac3e3836b0746 0x249c1f688090356 0x12943ed82ad16be 0x96402f82ef05e2))) (q (q (w 0x1632075c3dd04be 0xc410f485f8b8e 0x19f4070806d0976 0x3f4290851f0842) (w 0x250c5c384c501f6 0x16f427387690952 0x7f453083dd0fe6 0x171c42f80eb0b1e)) (q (w 0x2022075c7b1055a 0x20541f683dd11be 0xf2a075c85f01d6 0x6bc09f80ef01d2) (w 0x217e44184c8843f 0x129a075c96d01d5 0x2ef2075c0eb12da 0x43442c49278b8e)))) (q (q (q (w 0x2d324b6c09309ce 0xab45f04a61866e 0x20ba5a6c0eb104e 0xab423a861f0c22) (w 0x1d2c23a88da96bf 0x17142e382eb0c42 0x1f6a46dc05f0fb6 0x134a5b2c05f06d6)) (q (w 0xe0c52a4b8f89b2 0xab45b283a3177b 0x20ba5b2c05f0fb6 0x6443a582eb169a) (w 0x29843b4836b0752 0xe0c02f87db055a 0x2d361b583a294c3 0x17c3ed82ad14c2))) (q (q (w 0x1f6a530cb651012 0xc824a5c05f1296 0x29843e3894b0656 0x2d9631c881e9297) (w 0xc9441d811717bd 0x252c1b087c70656 0x9c42b6494b94c2 0x5f40b34a6184da)) (q (w 0x5a401d816682fb 0x2f6e0478412979f 0x20545eec507120d 0x2f865ee87c697bf) (w 0x2f825f3c4a30c41 0x27e402f87db0c6e 0xbc417785c50b8e 0x97c02f82591296))))) (q (q (q (q (w 0xdac0e9830893f3 0xcb416788830f8e 0x18c431684b1063e 0x196426584c50706) (w 0x1f6c07588270fe6 0x502258c76900be 0x1f1c5f0c0f1065a 0x154c27e864d06d6)) (q (w 0xbc425284b10a26 0x1da43ed87b10346 0x97c12c805f05de 0x2fa633e86f48963) (w 0x134a5f5c52b1755 0x13642958bed8242 0x28ea5f8c81517df 0x36c32383a3070e))) (q (q (w 0x21f41378633096e 0x15742b5856f0952 0x139c40f88dd0ed2 0x103c20983cd07b2) (w 0x10b4008808507ee 0x1f6c07588270b7a 0x2fce40482ad00be 0x5345a580b102c9)) (q (w 0x15342a4887d01ae 0x210c3e340b18356 0xf34213887d01c6 0x104c04787691697) (w 0x61a058c3cd0162 0x102c0598549029a 0x1b9408b80b1081e 0x20240d5842d07ee)))) (q (q (q (w 0x216a058cbf301d6 0x17cc5fac36506da 0x195c1d185210a3e 0xe0c2548b870cb2) (w 0x1fcc2de8549031a 0x1f6c0758827055a 0x14845c24bf780be 0x12c426280fb01c2)) (q (w 0x2e1c4a1887d0ac2 0x16f421383db0952 0x2fdc54a83cd0fe6 0x1e4051806307ba) (w 0x2fcc0588047023a 0x18845f888090356 0x17142e38815094a 0x97c12c82f105de))) (q (q (w 0x2c602f894b0f62 0xbbc25186690c41 0x171412f825905e2 0x27e44a585350b8e) (w 0x2f6a058c05f0162 0x9fc03844b189c2 0x252e0ca83a684ff 0x27e607481051659)) (q (w 0x1922596c6a90d7d 0x180c4bb4bdb8a06 0x17c12f825905e2 0x2fc605885b90162) (w 0x1da25f9c12109ad 0x13642708815032a 0x17c3ed82ad074e 0x1354200821e97ef)))))) (q (q (q (q (q (w 0x20540ca8769023e 0x1e5c0908bf712f6 0xbc430e861b05de 0x63c058825f04b2) (w 0x17c3ed82ad074e 0x8dc4ab4401977a 0x2ea200c0b10802 0x1d2c4cc84a1012a)) (q (w 0x6540c88361102a 0x1da437283a70746 0x5fc086811d022e 0xc94190838302e2) (w 0x5c602f87db055a 0x12e41e780db1751 0x6ac2ab84fd096e 0x8c2d58815103e))) (q (q (w 0xf7c289851b0a3e 0x132426386e507c2 0x16f407c811d022e 0x2e1c4b3417f8fe6) (w 0xdb41b286570a3e 0xc9c1c183a30cb2 0xab43f984a902fe 0x186c17780eb104e)) (q (w 0x96411b82f10c3a 0x5c4196876904be 0x1f6c05884011012 0x8dc1a6417180be) (w 0x8de1c18b4c82ff 0x1f1c156817f0642 0x17c3ed8bf102e2 0xab411b40b18162)))) (q (q (q (w 0x17c3ed81710f8e 0x2c6058810d064e 0x8520b8c0dd1105 0x8520bfc057045a) (w 0xf7410782ef111e 0x109c12c8561136a 0x5fc0fe882700be 0x127c12f80eb0162)) (q (w 0xe042a58bbe845b 0x2d945d584bb0f8e 0xfdc372862d0456 0xf740308583042a) (w 0x2f0454a8413079a 0x8b440f85ab0fd6 0x10b41308259093e 0x2c40bf81fd00be))) (q (q (w 0x186075882704be 0x8b611782290ae5 0x144c3338969096d 0x11d41168955079a) (w 0x1604307881f0c5a 0x20bc17885e712be 0x171412f825900c2 0x18ec05881fd055a)) (q (w 0x18602f80eb104e 0xe0c0718bc50645 0xf341b583a313ae 0x207c5b2822d0f8e) (w 0x17c3ed82ad0b8a 0x1f6a116c0b10456 0xc8a11bc05f11d6 0x1f1c18a80d71216))))) (q (q (q (q (w 0xe9c11b83610706 0x8a411582ad0752 0x18427387690322 0x179c41782eb0e96) (w 0x2c40fe822d12be 0x3ac413805f0fb6 0x8de07d883c845b 0x16f43608b990cf2)) (q (w 0xe141d144018fe6 0x17cc492840106ca 0x11c413895f03a2 0x13644048221004e) (w 0xab40fe87b1044a 0x85402f87db00c2 0x3ac058825f045a 0x16ac5a585728803))) (q (q (w 0x13644048401103e 0x96417880610b8a 0x3ac12f82150022 0x7f43d88221039a) (w 0x17c11682ad0162 0x8b42738768845b 0x1f6a030c81500c2 0x184283805f120e)) (q (w 0x100631c87c7045b 0x2d7c417850711b5 0x11d403082ad0c22 0x17ae2f5885a8a97) (w 0x1141a1805d0dc9 0x1da405a89f901e2 0x63c0cb81950e96 0xf74114840f0456)))) (q (q (q (w 0x17c3ed8061136a 0x7f44138401103e 0x3ac058817f045e 0x11d451183cd04be) (w 0x5fc2b783cd081e 0x26d41ee855d04be 0x209c200881f00c2 0x8b43e381fd01d6)) (q (w 0x103a05ac0b1045e 0x5fc1e685690a96 0x207c4da83dd04be 0x7f407588270802) (w 0x27522a5c0b1045e 0x207c030854b0a0e 0x8b43e380b50802 0x2c5a05ac0b10456))) (q (q (w 0x2d603080b506c2 0x6543b4832d1111 0x5fc02f87db031e 0x5fe12f80eb0162) (w 0x1b0c59286530a7d 0xea41d3829706a2 0x88402e81d102fe 0x1f1c05a87b1042a)) (q (w 0x1fcc2de825f045a 0x26d44af845d055a 0x207c02f87db00c2 0x7f407588270802) (w 0x18dc419405d8162 0x6545e3406180ba 0x1f6c2728bde816b 0x1f1c02e883300be)))))))) (q (q (q (q (q (q (q (w 0x174419864500c2 0x5fe058822f0456 0x8ae40a865d15c5 0x8b602e86351065) (w 0x8b440f8bdd0455 0x1f6c03087c702fe 0x7f4075882700be 0x18602e88330162)) (q (w 0xbc4301805d17a1 0x17c030825f04b2 0x17142e38be68163 0x97c02f82f105de) (w 0x2c6058825900c2 0x1f6c058865d17bd 0x184178805d1066 0x17e12f805f04b2))) (q (q (w 0x20cc02f86370f8d 0x38c461405d80ba 0x188c583882e80bf 0x1f6c2e285c700ba) (w 0x18631b87c7066a 0x184058c635103d 0x18d4513881e80c3 0x174311882f01d7)) (q (w 0x19145dc85c70b8a 0x3ac40a406180c2 0x18432f882f0cc2 0x3ac5ee87da81d7) (w 0x1f1a0bfc6370f8e 0x3ac3ed8637160e 0x5fc40a865d105e 0xc3a030c0b100c2)))) (q (q (q (w 0x168c03040b1839a 0x5fe4bb806081d7 0x2922115c3831091 0x172c2dc87b103aa) (w 0x1f1c075882702fe 0x207a075c0610c6e 0x18603080eb0b5e 0x2dea075c35110b5)) (q (w 0x20220bfc55d03aa 0x3e4289851b09a2 0x1bc0c981330a86 0x101425187b10e96) (w 0x11d431185b707f6 0x1742e285c70c4e 0x127c417822d902a 0x1742e285c70c4e))) (q (q (w 0x14f2117c769105e 0x16f454786fb0a02 0x64c51142f18fe6 0x189423a84a30e96) (w 0xfee2e285c700ba 0x2052200c32915e1 0x20bc3ed866307f6 0x152e066863287f7)) (q (w 0x16be06180a30dc9 0xc2230dc9d10971 0x17c432a461d85ee 0x27d436248338a3a) (w 0x1b449b8a190326 0x246417b82f90ce6 0x22260ea87f30b7a 0x1bec242850112e1))))) (q (q (q (q (w 0x222438382f1151e 0x29245bc85d50bae 0x20cc3f985bd03aa 0x19641c1840085e3) (w 0xbc43e380090a36 0x167c40f87b1104e 0x20541fd85ab0b6e 0x97c3ed822f0cc6)) (q (w 0x2ae2117c82f0ed2 0x1ab40ee42f18732 0x1216281829c87f7 0x88a444c6770e35) (w 0x19e4535488f8afa 0x74415d822691b7 0x298c2618b0491d7 0x127c334490b8aba))) (q (q (w 0x17142e385b70c4a 0x24de030839900ba 0x1a405f85af0cf9 0x1743f9806500da) (w 0xbc603082f08b5f 0x19e44ec8a6b0449 0x31452887f30b7a 0x4cc09a88eb14c6)) (q (w 0x38c18749578aba 0x17e1b5805e92d3 0x2cec0908215064d 0x1b924b8c25f0706) (w 0x2eac44081b71426 0x13644b886590a26 0x255c037874b00ba 0x1da441387b111a6)))) (q (q (q (w 0x25de28184b892e3 0x16f442688d10252 0x4ba4eac4a90fe6 0x1bdc36580fb01b6) (w 0x18cc4ea851f0a42 0x202449284a900be 0x255c036806912e2 0x1ec43f985bd11a6)) (q (w 0x255e3b488270aba 0x1b9402f89ef0f8d 0x63c02e8a131676 0x28ea4b8c1910e96) (w 0x196441e838701f6 0x36c09849f98b7a 0xf442b74a3b81f6 0xf844da4a5183ae))) (q (q (w 0x148437d4ab98406 0x27e4339851f15c7 0x1fcc2de88eb1476 0x108202fc05f124a) (w 0x275457f88eb8a42 0x2ae402f812d0b5e 0x2494254863314a2 0x1d2c50989711012)) (q (w 0x16f44ab818f0322 0x20543d8805d0fe6 0x207c3b488270aba 0x127c31285ab0b3e) (w 0x171c49b82f1102a 0x8bc417805d0b8a 0x189c24f822c80bf 0x17c02e85c50b8e)))))) (q (q (q (q (q (w 0x275a02fc769105e 0x10dc308422d81c6 0x1364425422f8b9a 0x216c277865885e3) (w 0xd941ce85ef086e 0x182c3088bb10c92 0x1fcc2de85cb130e 0x140c21045af91da)) (q (w 0x1b0c326864b0882 0xe1c1ce85ed0b9b 0x16f452c86590caa 0x212e02f88ed0fe6) (w 0x2e6449bcb9d1011 0x17bc32983a306ca 0x171c308860f0ba2 0x23b416387f30b7a))) (q (q (w 0x181432b495780be 0x13f43268649073a 0x255c4b8c4750aae 0x207c0c7884b0a26) (w 0x212e02f82c70b5e 0x16bc4258be3104d 0x1ec41638603031e 0x140c42d45af80be)) (q (w 0x2ec432484371097 0x1fcc2de85cb0c22 0xe1c3e38b6500be 0xea41d388d306d6) (w 0xb1c33388ed0b5e 0x1ec440a86030732 0x27da2d7c06100be 0x1f1c0c7895780ba)))) (q (q (q (w 0x1f6c4c3836111ca 0x27563d8805f0b5e 0xd4436086a10331 0x27e635181988d43) (w 0x26dc42d4af18842 0x2d361bd89f69697 0x216c4228b5f8f8e 0x1743f985bd0a06)) (q (w 0x1da45bdc64d16f3 0x2ea602f85ed0bde 0x12e427980db0291 0x1b0442d869b0956) (w 0x17445d483510c8e 0x1fcc2de86110ba6 0x17b42f78659031e 0x52602f87690caa))) (q (q (w 0x9b4113806f0ce9 0x1fcc2de850310b6 0x2ee61a886758872 0x52430286490c96) (w 0x196432a85ef0bda 0x1ec402f85af0fb6 0xd9c42241498ed2 0x1f1c0718aff10b6)) (q (w 0x17442f785ed0c72 0x16f4308860f0ba6 0x2ef602f87690fe6 0x2de40cc829107f1) (w 0x174c30286a30cae 0x1fcc326864b10f2 0x1f6c5808457031e 0x2d3a1fcc05f0ed2))))) (q (q (q (q (w 0x1a94017812d01c6 0x216c33b829d15fe 0x186a5a7c7f30b7a 0x8940368069025a) (w 0x174c3238b4f0522 0x16f432983510c16 0x186e02f87690fe6 0x1c2c31984a90a45)) (q (w 0x1bdc36783530dfa 0x181432484ef0cea 0xfe430d86570bde 0x115c3f985bd1602) (w 0x1da402f881f177a 0x27543d885af0292 0x115c30d83f88293 0x255430788490ba2))) (q (q (w 0x16bc0a485e712ea 0x5264ea87b100be 0x192c281850b01d5 0x19542f686070c92) (w 0x3ae3f985bd0cb2 0x193432589f910f1 0x1a821fcc0eb0fe6 0x13bc578461b8b7a)) (q (w 0x186c32b86070c92 0xb243f985bd07f2 0x17c15982bf01d6 0x171c29089368d43) (w 0x17442858648926f 0x3ac49b86a112eb 0x17c15f82b3103e 0x186c1fc46a1904e)))) (q (q (q (w 0x17c15f82b30592 0x24644ff87c687f3 0x15fc2c2862f0432 0xfe4290845b1012) (w 0x1f6c4aa88490bce 0x24a21fcc05f0ed2 0xfe4350461b84a2 0x1ec40a489d50b5e)) (q (w 0x19540dc8ba88293 0x12ac34d88e287f3 0x191c1a8885b0d82 0x1fcc2de85d307f2) (w 0x19542f685ef0cb2 0x2ee430843f980be 0x17c3b486490c96 0x1a842e883f88d43))) (q (q (w 0x196432a85ef0bda 0x6e45af43f980be 0x1934277885b108a 0x205402e87f30b7a) (w 0x1b4c07183708d43 0x16f442d867715fe 0x255c3e346d38fe6 0x20540dc86d306ce)) (q (w 0x17bc35083610fb6 0x17c308860f0ba6 0x20543ed83f90ed2 0x89403784828d43) (w 0x1c140dc8b790522 0x16f432684ef0d9e 0x181432b85d30fe6 0x1c163b4805f102a))))))) (q (q (q (q (q (q (w 0x2e143e380d90971 0x1a40d689f713a2 0xd443698291044a 0x195c38283610c8e) (w 0x16f42e585d30c0a 0x20543ed805d0fe6 0x1f1a382c76900be 0x6e4471c36713ee)) (q (w 0x182c1b085ef0cea 0x1a8438286490c96 0x1da402f8a4700ba 0x19d640a87db07f2) (w 0x1a8622b85ed0c1d 0xfe435089750ce9 0x16bc02f88150fb6 0x1b4a1fcc1490f62))) (q (q (w 0x19d63ed8b7b06a2 0x285425b80db15c9 0x1364316820309fa 0x15fc2c284a105e2) (w 0x116c49b8809104e 0x207c32b86750a42 0x1fcc2e586070ba2 0x144c164874b037a)) (q (w 0x1f6c15f82b301d6 0x1b4a33ac05f0ed2 0x192c285836111c6 0x3ac33a8bb10c92) (w 0xacc3b4805d148e 0xb243a581bd057e 0x3ae40a87db00be 0xfe20dec4a10aa5)))) (q (q (q (w 0x1ec42d7814901d6 0x151436189e681d7 0x9c42838385070e 0x6541d483a7140e) (w 0x17c3b487f30b7a 0x14f430286548293 0x6a423e43f980be 0x1204302874b0cae)) (q (w 0x1740a487db177a 0x207c30185350cca 0x141c1fc864d06c2 0x526030805f0b96) (w 0x52415986071695 0x19341fc85170a3a 0x174c3f985bd0a0e 0x3ac50e805f0ba2))) (q (q (w 0x13bc32440eb8f62 0x3ec07e867c8293 0xfe603686728353 0x216c23ec3670c95) (w 0x19d6284885a8b5f 0x209c253c5a7094d 0x238e19889fa8e0b 0x216a494c32b0645)) (q (w 0x2554413493784d2 0x129e02f80eb094e 0xb0e1b682c30745 0xeea108c1950421) (w 0x249c41349578662 0x250c33e83dd07c2 0x1fcc09380db01c2 0x155a493c0eb0ed2))))) (q (q (q (q (w 0x249c42784fd0942 0x148428f8b870842 0xe640c8874b0cce 0x144c30187f30b7a) (w 0x18402f8769094e 0x249e0c788090952 0x1744938b4d0fb5 0x172c5b24975831e)) (q (w 0x275602f84a70292 0x15c24bac9751029 0x108425a86af03ba 0x16f429088ed0c92) (w 0x129c07582170fe6 0x17c2e5876901c2 0x18e440f892513aa 0x6e44fb45718f8e))) (q (q (w 0x1742b887db06f6 0x19cc57145718f8e 0x142c07d80fd0052 0x21f4427812f026a) (w 0x16f44ea89750ae2 0x202440a84a70fe6 0x129a2b8c7c70ed2 0x249c40a487d8a3e)) (q (w 0xc42e981de924f 0xd8418789870c96 0x10843578391076a 0x1743f985bd0a42) (w 0xcc402f84a7042e 0x1744071822d01d6 0xe441da83610c96 0x174198887d12eb)))) (q (q (q (w 0x17c3b4880901d6 0x249c3ed818f0ae2 0x192421c860890fb 0x38c13349278ba2) (w 0x16f41b583a9056e 0x17c3b488090fe6 0x25d2133c87d0ae2 0x1f6c198851f035a)) (q (w 0x129c075805d04ce 0x17c3b48809102a 0x8ac41342678ae2 0xcac09088bb1252) (w 0x99c2b8c0eb00be 0x13f426c855490fb 0xe641b586670c9a 0x205425385130c06))) (q (q (w 0x17c43e87c704ce 0x484191497580c2 0x275607583310706 0x261c1b783670da5) (w 0x209c5d0881f124a 0x195c42485ef0bda 0x3ac3b485c713aa 0x17c43e87c7094e)) (q (w 0x99c0c789750fb6 0x20540d0897484cf 0x3ac19883228da7 0x1c16424870492eb) (w 0x3e407589750706 0x1f6c13380e3025e 0x1f1c3b4805f0da6 0x15c4404426790fa)))))) (q (q (q (w 0x15c613384a70a36 0x1b4e1c383850d81 0x1f6c198819f0775 0x19044938a8d0da6) (w 0x1fcc2de86530cca 0x129c075860300ba 0xe0c29a806100be 0x99e2b887c704ce)) (q (w 0x3aa253c39112ad 0x17e02f82670e0a 0x139c58e83b30281 0x69c086805f065a) (w 0xcb419140eb80be 0xece02f8267821a 0x2e1a2b8ca631285 0x139c0a047058952))) (q (q (w 0x21f6273805e8ed3 0x17a4abc0e900bd 0x21f440a497581de 0x279e050816c93ab) (w 0x1d2a27cc4f90745 0x19427c82c51656 0xdac3728957027e 0x3ac3e381a7021a)) (w 0x27cc7b100be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,8412530502476195242009),(5,14563614787),(6,8560118005452542083205),(7,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,66498889919009148279898245),(28,7969880750134456926341),(33,108312969494662),(46,1925297),(47,1925272),(48,2040043),(86,1153058409308422337),(88,90713736257556),(90,8670784948096169680929),(99,155035032051733),(104,999887088206897294),(117,15772426421),(143,14497276039),(155,548888),(164,7248535643),(169,122060556427411),(181,1004423675800354956),(183,454892702778335252),(184,19949231486612231445069828),(185,7969961814927749595272),(190,8228238753808459759764),(191,508963389520125993),(212,15089828501747556081668),(222,8302034753247350358161),(223,1842008535035191302),(224,127008022667414),(225,127008962699433),(226,53332488675408),(227,184665178586120209),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599370608644),(245,6863004042621361627236),(249,8707908163811694452869),(250,810742502202318980),(251,564557484216872358152156381316),(252,1026919682362613892),(253,8523422683936004055175),(258,1324083581899038726),(259,1324114368627269638),(263,8892344072204706979976),(264,436884902144024601),(266,1035923583082487942),(271,534850247008244319655849689222),(277,12818718823),(278,37387422310425),(279,62129185595440),(283,51682885181459),(296,1769972931565568044),(307,12752167065),(313,8892402627796626940069),(318,810740302977540228),(319,19948161548430509430849540),(320,4746633559128831132590811559149716),(326,9150521906049252991096),(334,6174761028),(339,1040455223679320279),(352,152464114477142015958780054190553332850734),(353,62126769553453),(358,152464114477134587713712420648475194359824),(359,56631425687559),(369,8892384591956164354210),(376,1013430876867526816),(382,1842004136921817106),(417,6678482550991082406036),(430,1153058406153920665),(441,8633945525140149616802),(442,9445786914167316562065),(443,1053946228801650850),(444,77380144655275690485457056),(471,2292182188181057955849465059819566),(473,15772139701),(479,80273342496835),(484,887298196832829572),(485,896305396087570564),(489,1459221259950268420),(493,125358017388676),(497,1468220762757849094),(498,1468229558850871302),(507,1035945575865442438),(508,119988322751631005075972102),(509,14905203422929881440260),(512,8486371573100229017768),(524,548917),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(535,986377388634980484),(537,119860593524899),(539,6778658893),(546,8560329682881567031432),(560,131407076245681),(563,118761685901462),(564,72241878047170970334658756),(573,30830486412040401280090116),(574,7248240693),(575,436899746557460497),(578,745540),(595,1153027619291472032),(600,8560257638483614703761),(601,53882311450674),(606,55530840760340),(636,71032693910062520794644545),(637,123709958086810),(672,436899747228942368),(677,53879425392659),(687,213861857525859),(696,463926292795408391),(708,1121523314164293729),(727,2190762707686417882119095995187244),(742,32039412209133736467742764),(748,13429734148748914294828),(752,16108069005),(753,130307430383788),(757,18777597050402363529304283675741339692),(762,13503521126143398363182),(766,131957436235982),(767,131957436039342),(768,131407076245678),(781,3910998008641085620268),(782,32989308690468),(799,8634089648575770771606),(800,7583735853),(808,50581092057133),(822,1751936540138848260),(823,999903581619536019),(824,1769950938648330244),(825,1787965337157812228),(826,2150175606465544500002193808932908),(827,1751958533056086060),(828,1823994134176776196),(829,3318039),(830,1842008532686258180),(831,62129185759300),(832,2028404386586195586886435954900998),(833,3252489),(834,3350793),(836,3252501),(838,3318037),(839,3350805),(841,2875671),(843,833250047998459944),(844,3350807),(845,3318043),(846,3350811),(848,62128782958640),(849,3350817),(851,3219749),(852,3252517),(853,3285285),(855,3350821),(857,3252519),(858,3285287),(860,3350823),(861,1787960941393371154),(862,1801471740275482642),(863,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(866,277330607695589446404865884176),(867,3800484178484821090336),(868,1751932144374407186),(869,1819486138784964626),(870,14352044320389790793794),(871,14499618272979467206722),(872,14794766178158820032578),(873,1819512527936544812),(874,2150163223739720139992482520907782),(877,3350845),(881,3350847),(882,129202415255684),(884,3252549),(885,3318085),(888,3252551),(889,3318087),(891,14942340130748496445506),(892,218259904036963),(893,14610298737421724516418),(894,222108194734179),(895,3219821),(896,14942367147398458343440),(897,262472305868950137102397882384),(898,712781),(900,3318111),(902,5192876272810820787438569567510676),(903,7121298999747529801873),(904,80273342496875),(906,756685010740740136),(907,1026900988382969956),(908,864771401797632064),(910,1080944183911415920),(914,963850593599782998),(917,1035908187637710950),(918,684627416702812184),(919,1008886589873487968),(921,131957435777167),(922,4169455102501000355844),(927,12953395335),(936,127008022667411),(941,1085494518890045575),(942,810728206269186100),(948,8301863583471933505684),(951,972870438513459348),(953,1153058409375523000),(955,14966202471),(957,8744801651410700206278),(958,486444288650321940),(960,864775251229179968),(961,5839020041),(963,62129319977047),(965,7382769751),(967,13429734143799501226028),(969,6510272532),(972,579414275993158905325264584857),(978,454900949786730537),(989,1013430876867518624),(999,7932820611758193541265),(1009,2150098844208105591415721020260358),(1011,1117012568181407864),(1013,8892362091552226476165),(1014,131957436039345),(1015,1116976830361927800),(1018,2048766033420227578026672261546020),(1019,1080990366486618164),(1021,508942496181780497),(1023,1116972980930379896),(1049,6913007695),(1051,463924093772251215),(1052,101167217877125),(1053,846777897163497605),(1054,6308945942),(1055,779213455983067284),(1056,8523332619641111781512),(1057,112163407962244),(1058,32989308690457),(1059,53332622811168),(1060,7584145470),(1061,262471398731841043765072871468),(1062,51682885394454),(1063,6174728212),(1064,846776246486589580),(1065,84122774044758),(1066,123709488226454),(1067,833231906056503320),(1068,8302007711854148894856),(1069,262470492037476332793191841836),(1070,1053948428495978658),(1071,215426352397799688820620312580),(1072,60480052568134),(1073,119307280253024),(1074,119305065463832),(1075,1116981226327769152),(1076,534845713204365852970920181800),(1077,12950091770787864870978),(1078,119307280056406),(1079,1153058408301527209),(1080,101715093749800),(1081,101709120864280),(1082,127558852591785),(1083,127558852731046),(1084,15053034108739421585474),(1085,15101255833),(1086,15772426457),(1087,977386682524106816),(1088,122060287959175),(1089,2435078316766309433348),(1090,855768601864618126),(1091,136905372737720),(1092,1643872141999194156),(1093,828746454143238280),(1094,8633945523490613698722),(1095,4095641094160554164232),(1096,101166412382343),(1097,968383332164452484),(1098,6936804533563641110676),(1099,972895730905170070),(1100,6198795142531518595112),(1101,810732055700734004),(1102,972895727280791687),(1103,3252503),(1104,62129319952446),(1105,101715093651496),(1106,119307280253014),(1107,1071984270166769833),(1108,855785096015585430),(1109,6641553030194527731764),(1110,1044936279962443912),(1111,1013428677844189334),(1112,113260906021007),(1113,4563820564),(1114,571983915231563073497886507032),(1115,131407076188334),(1116,77380144857964063808397509),(1117,127005942423702),(1118,72846340749789059542712456),(1119,12349366422),(1120,77380144857937673180225672),(1121,454896551270359060),(1122,19949194593124084025966596),(1123,136901613223960),(1124,7969822195093433688197),(1125,53332153090118),(1126,13540387581146570522690),(1127,2271904730338006202848682145497134),(1128,144296839291692997547825043323624452308996),(1129,4362559520),(1130,72544293978515964895240328),(1131,454892702644117542),(1132,262473514794756239832709087236),(1133,2150098845719447346883892655210500),(1134,463926291520200745),(1135,6510272582),(1136,16711663769),(1137,12953395350),(1138,62129185398825),(1139,9445602264932790042685),(1140,633898146676450631113330262220),(1141,123314344738327250707513410),(1142,7583834157),(1143,77379886400858658216100000),(1144,9445786914167316676770),(1145,77380144839928223211208864),(1146,83015275585544),(1147,508960090515251217),(1148,50581091942420),(1149,633898146676450631113330000044),(1150,6510231572),(1151,136903559774294),(1152,91820294217736),(1153,999903583431557270),(1154,184665178586136593),(1155,6174548021),(1156,8892402627796626415665),(1157,88859848225870223514075159),(1158,6174646341),(1159,1080956276861345832),(1160,50581091942425),(1161,864790095776677928),(1162,864795044452089920),(1163,4169419059958408093734),(1164,29140413874201),(1165,869298094524989600),(1166,50583373783065),(1167,53332152852505),(1168,7969822193993922060423),(1169,7584129116),(1170,827469),(1171,7584202829),(1172,104465752727702),(1173,2150158270771006118245127244169262),(1174,130857454854313),(1175,53332488675360),(1176,1121513967375269952),(1177,6174679117),(1178,141303955832982),(1179,2150158270771006118243477641109550),(1180,7674638263316085088398),(1181,72845455256526777146785932),(1182,7121258456349928054824),(1183,10067542163),(1184,136901614051380),(1185,5839044630),(1186,1153058409375269017),(1187,8301863588420205617300),(1188,1121489226686472340),(1189,436884902143983641),(1190,292766963879641105),(1191,1053948428361777314),(1192,9445818464106941358256),(1193,7674638264415596716168),(1194,7584145502),(1195,15771803795),(1196,1013430327178879174),(1197,118761685827731),(1198,62129319755814),(1199,60480052568102),(1200,13356171399),(1201,56826302738939599989284932),(1202,131957435981998),(1203,33551491928950896100589612),(1204,32988905898009),(1205,8486475169635755163801),(1206,123707407540377),(1207,62129320009766),(1208,633893310382543030434692341793),(1209,7584145475),(1210,15771803781),(1211,6107578388),(1212,633898146528692006746722680992),(1213,9445746394417134698656),(1214,118209849352345),(1215,77380144799408473029337248),(1216,9445746394416664912032),(1217,9445746396066469306528),(1218,972878685320454277),(1219,7584129084),(1220,12349390871),(1221,7969822190145161576581),(1222,9445854494553160745144),(1223,846777897163456665),(1224,1153027619828392096),(1225,633896029395852146902847193233),(1226,15503655087),(1227,12752224443),(1228,846777897163235461),(1229,127558852092039),(1230,77380144839928223009882272),(1231,101165137207431),(1232,127005942268039),(1233,125355601207437),(1234,8191210148874247389329),(1235,936845490254913671),(1236,12349464726),(1237,8560329700476370092167),(1238,1080943079768596521),(1239,999900284091367574),(1240,9445602261634188050582),(1241,72846082459336082153635976),(1242,56631627399206),(1243,7382474811),(1244,8855121781692070961176),(1245,1071978770998018193),(1246,508929300297359377),(1247,64986551998826948334813319),(1248,633896030576466285619334971554),(1249,50581897322528),(1250,106115221471382),(1251,1957950),(1252,136903627292807),(1253,579414276066963901516975718545),(1254,508942496047636512),(1255,564567155771016743521914978452),(1256,32039596730626465721270276),(1257,62128917159968),(1258,15772360800),(1259,37387422310420),(1260,2150190453584585897409895756611588),(1261,91812442480676),(1262,8633945523490613641361),(1263,7121289990348714803263),(1264,8633913991695145509005),(1265,10134208599),(1266,6510305342),(1267,544755279439118145865087320196),(1268,7584178224),(1269,3468379737510098706453),(1270,118207835963539),(1271,14429888659),(1272,8560329700476840444040),(1273,3173137230899041058820),(1274,401455),(1275,869298094323663008),(1277,12953518230),(1278,14429987000),(1279,14429986997),(1280,490947890224078898),(1281,1117025213370474616),(1282,6510305348),(1283,6510305312),(1284,5963280993770635033587318106955782),(1285,454908646972080165),(1286,131399223476272),(1287,508967237542346769),(1288,981897982156210240),(1289,936845490254913669),(1290,68010268680583497577545748),(1291,106115624247446),(1292,454889953395154949),(1293,70124486732196270763475077),(1294,884833),(1295,62129185767492),(1296,15301746755),(1297,6510215200),(1298,876604),(1299,7584129121),(1300,1026926275740835904),(1301,753731),(1302,14314961665113761153068),(1303,6308732987),(1304,876606),(1305,35737349513248),(1306,277330608654923736974124138512),(1307,7181475876),(1308,12952928323),(1309,47830433685512),(1310,53881573187643),(1311,876636),(1312,56631627227183),(1313,292768063391211537),(1314,6174548027),(1315,22542136057861),(1316,59380540940324),(1317,32040260876464610472935428),(1318,463924644064911430),(1319,463924644199129120),(1320,55531914207237),(1321,59380540940356),(1322,14429962406),(1323,876638),(1324,6308765755),(1325,869295895299268629),(1326,106115019087893),(1327,454917444675936324),(1328,55531914371117),(1329,56631627014151),(1330,8892375587506359509128),(1331,6510207008),(1332,6778396717),(1333,14905446628855839596585),(1334,490947890223923237),(1335,56631627497522),(1336,1026940575633997924),(1337,1564766),(1338,7674714826158011170952),(1339,55531511889957),(1340,8892262985418631422092),(1341,12751912999),(1342,7181475908),(1343,2271899778577775274351287710793772),(1344,70730204196258027511496836),(1345,132506722295983),(1346,15053047628335000698926),(1347,12064648055249806393410),(1348,981902380337037398),(1349,7674638256168252850309),(1350,14942340134597927993410),(1351,14610298741271156064322),(1352,1085495069048955046),(1353,3726683693039495749671),(1354,8892375602351109079176),(1355,1058450378385989764),(1356,6510329888),(1357,72845455265533976401526924),(1358,1080983771162443888),(1359,1044953874564259973),(1360,1044953874766020741),(1361,8560316189677488537798),(1362,508966138433806377),(1363,7382720599),(1364,8892267488468502978700),(1365,62129320009776),(1366,131957436063918),(1367,1468220762757849127),(1368,33853944789819434383802372),(1369,292766964148019217),(1370,104465954103465),(1371,10773389459995748507652),(1372,463926292795170823),(1373,55531511422981),(1374,7248289845),(1375,277330608359681245205735260197),(1376,1121528812863496376),(1377,9445746397715736682656),(1378,1153045214162182304),(1379,1035950524204638342),(1380,62129789771824),(1381,4381456091033309995744568806506536),(1382,7969822201690503454853),(1383,756689958543065128),(1384,77380144830940816776732848),(1385,1008923975550230568),(1386,122060287959193),(1387,8117414157133347389573),(1388,8117414164280642838661),(1389,118761685827737),(1390,508960090381090833),(1391,7969822190145161461895),(1392,7969822190145161560199),(1394,30225949706249592599789572),(1395,756688860038086696),(1396,1121527164670107745),(1397,6789122479188201316485),(1398,92369111253032),(1399,815243901531111464),(1400,2150173129678328833665704248221712),(1401,50583038238745),(1402,7584071759),(1403,9445818463007429894320),(1404,8191210153822049714311),(1405,9445818456959444779168),(1406,9445818456959444770976),(1407,6376087572),(1408,663629),(1409,1116968032187777040),(1410,10847149439983603220486),(1411,62129185497141),(1412,75263934305763913476087968),(1413,794691),(1414,140754200232105),(1415,9445818456959444811991),(1416,7248584771),(1417,1116976830227726456),(1418,6510272579),(1419,794684),(1420,9150242661430939549736),(1421,5839020054),(1422,972878685320454279),(1423,7969714099905612644485),(1424,7969822195093433688214),(1425,9187451432340009697428),(1426,15053020599040051101762),(1427,8301863588420205617302),(1428,14647165178680061501444),(1429,972861642219094161),(1430,1319612968828518444),(1431,292768063391268881),(1432,8301863579623441465480),(1433,9445746397716005126337),(1434,7969822190145161576583),(1435,6789163015433339715732),(1436,8302007711854148894868),(1437,15101255815),(1438,981897982155882520),(1439,8302034753247350726816),(1440,1810499),(1441,9445818456959444811936),(1442,9445818464107210006736),(1443,8302025743848535875744),(1444,1053966022494265479),(1446,106115020226720),(1448,1013431976714764496),(1449,1013431976446263501),(1450,9445746397715736690893),(1451,508967236401635369),(1452,8892253978219376681096),(1453,1062977070777794597),(1454,120411020517526),(1456,11141300287),(1457,9445746397716004733009),(1459,7600927857560291246223),(1460,6789194545579406041221),(1461,8560262142083107987609),(1462,6174449709),(1463,6789122479188201341073),(1464,127008962560169),(1465,1468229559052197894),(1466,6510272534),(1467,454892702778163205),(1470,16711360575),(1471,9445746396616225063105),(1472,1810492),(1473,8560118005452407775367),(1474,2150183030780791477478642004574212),(1475,671821),(1476,19949194593122984313012228),(1477,10773348927599706152964),(1478,1008890439305035872),(1479,123709958054038),(1480,6510329936),(1481,106114214838422),(1482,486444288650321945),(1483,1837524728295251974),(1484,262472003526792244406432153644),(1485,8634089656273022886021),(1486,130857387729111),(1487,262463237744553761983627837444),(1488,130857387729065),(1489,8412679160296561352741),(1490,32038674249289998237229062),(1491,1008926177124515936),(1493,122060287959187),(1494,8560118009301034123397),(1495,99517547618454),(1496,7584186447),(1497,119687567288493311217205314),(1498,13503521126143398363185),(1499,136901949726870),(1501,1153058409308422328),(1505,6510272574),(1508,262474119257666047147430658054),(1509,7969822190145161576595),(1510,7969822190145161552008),(1511,990895282853200005),(1513,454914143456403476),(1514,436899746758729745),(1515,29138736037896),(1516,14899929241),(1517,884827),(1518,6510092341),(1520,972877036053012630),(1522,1810621),(1524,1472713363241877508),(1525,123709555400851),(1526,14899937495),(1527,1843415),(1529,14899929286),(1530,262470492037476332793661726766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f418781cf0fc5 0x1d44f349f98fe6 0xe1c4fc80d7027e 0x17c21382590746) (w 0x4fa213c04709fa 0x1f8c3a580d700ea 0x109c15d89f5058a 0x1fcc2de84f9008e)) (q (w 0x69c086836b0c9a 0x1ec443e80eb0f8e 0x21f4019805f066e 0x4341b5864d09fa) (w 0x17c07587c7034e 0x109c4fa89f88067 0x50427c80d7008e 0x19343d889d51316))) (q (q (w 0x17c0868033034e 0x9841c087c706d6 0x20543ed80eb04b2 0x13e64ab86e4884f) (w 0x5144c5814100f6 0x69c019842713aa 0xe043ed805f021a 0x2054075825904c2)) (q (w 0x50449084f88067 0x43402f831f1316 0xccc0dd839110fa 0xce40a803300be) (w 0xcc28d8a730765 0x150c0cb874a81d7 0x189c01984750946 0x986078834284b3)))) (q (q (q (w 0x19d21d9cbc30065 0x193428086410bda 0xecc1c3836b0f16 0x3ac3e387f30b7a) (w 0x3ae019851b14b2 0x3ac417866904b1 0x14d402e85c50b8e 0xe6403080330a36)) (q (w 0x9660cd805e81d7 0x6345b38aeb152d 0x10b41998391021a 0x14cc1d9c05f034a) (w 0x1304218842d0a6a 0x3ae07587db0066 0x1602213c50908fd 0x1b92218c291052e))) (q (q (w 0x1d2c02b808113de 0x63c0cb80b5027a 0xe9405ac03300be 0xcb419183250706) (w 0x3ac404805f022a 0x245c5ce881e88ff 0xc9c4aa81fd104e 0x202402f81150b8e)) (q (w 0x11fc3e3838301d6 0x14ce53d822089f3 0x1ec433ac3370645 0x202402f811509f2) (w 0x13e6417838301d6 0x17142e386690c45 0xcc29a806100ba 0x13e40ea881f0b56))))) (q (q (q (q (w 0x1f6c3d8847f0f8e 0x150c423870080c3 0xe7c1628a6b14ce 0x16f452c80610a66) (w 0x3ac404805f022a 0xcc27c86030706 0x45433a87b10fb6 0xe0c075880900be)) (q (w 0xccc19140618cb2 0x3ac404805f022a 0x18632c838300c2 0xcb419280b51531) (w 0x2d6019805f022a 0x63c0cb87cf0e95 0x1f1a019c03300be 0x2d60758809016a))) (q (q (w 0x17c23fc4e1023d 0x17c4ba80e90dca 0x2d41b5806089f3 0x13e440440b58fb6) (w 0x13843b744f981d6 0x3ac40484f900be 0xccc0cf891a89f3 0x1841b0805f00ba)) (q (w 0x1384590405d816a 0x2ac0778b2a80c3 0x97c27088810dca 0x3ac404805f085a) (w 0x6340a6805d0a26 0x144c1c182590312 0x2cbc3a540b580ba 0x224077821f0066)))) (q (q (q (w 0x2eac44084d10dca 0x202402f879709c2 0x2d402e851301d6 0xeca019c7db0f62) (w 0x13e402e80330a26 0x17c0758809021e 0xf9422e860e8067 0x3f433886ef16e6)) (q (w 0x12a441e84c501f6 0x199c5b1861080bb 0xb1c02e85130b96 0x3b4577872f0e5a) (w 0x12e41e084fd01ea 0x12a406b84bb07a2 0x1a407e813080bf 0x3ae0298224816b))) (q (q (w 0x17a12cc3e5009a 0x1cba02fc63b0aea 0x17c07a80ed0342 0x6a412c84c880bf) (w 0x97e36784210dde 0x1c5a1d9caff0d42 0x17c216c0f501da 0xd942f78b9880bf)) (q (w 0x10f41e086590cae 0x27a425484b90976 0x1fea27cc2c70746 0x84c2ca45338322) (w 0x1d3202fc05f07e2 0x18c1c18a430146 0x1c741f88213064e 0x1ecc3b580f501da)))))) (q (q (q (q (q (w 0xf0c02e405f80be 0x962031c4a9098a 0x4a433e84c90dea 0xf742ca45bd80d2) (w 0xe0c1d381270992 0x171611281fd064e 0x1a842e287830b79 0x12a450c80db00c6)) (q (w 0x23122e3c2c70aea 0x20f4262862380a2 0x2e6233ac1370952 0x183c30584370b9e) (w 0x27a41c283870ca6 0x96406289428b9f 0x1bec34786f101ce 0x1a8428f81370842))) (q (q (w 0x89a329c9e90cea 0x75e329802503ae 0xbfc16385c7045e 0x24fc38a45c78aea) (w 0x11c2508a130ca7 0x14cc0d0867d0e6e 0x1e8c28f85cf0842 0x18c350822f0f5e)) (q (w 0xe541af422f8f52 0xd7e1bb8263029a 0x1dc405180a50e2a 0x284c05f80970066) (w 0x1cdc25081b70182 0x8bc380c2cb0dcb 0x1d543d480e101b6 0x16f22e3c5750b8e)))) (q (q (q (w 0x36c2e280630d42 0x1eac3b182c701c2 0x15d425485c70fd2 0xf041d980628b8f) (w 0x12a425c84bb087a 0x17bc50443b393d2 0x1ae40658aa70c66 0x1bbc37a86710d9e)) (q (w 0x2bd402883c104b2 0x10f441e84c513d2 0x12a425d83d10972 0x173c16184f88e97) (w 0x12a425d83c1058e 0x1322161c2c70e96 0x2bfc35084f99792 0x8bc031800701f6))) (q (q (w 0xf4425c843d0782 0x1c043d784a90976 0x18e16187550f52 0xecc0368031044d) (w 0x18c3d58763058e 0x15d425485c70976 0x20f422d84c880c7 0x171409485bd045f)) (q (w 0x36c07085750952 0x2941af871c8587 0x25c019879b0146 0x6dc0608a13017e) (w 0xb0c1afc9ad0942 0x117432a42c38ff2 0x6a437a82590b7b 0x1fe42ba883d098a))))) (q (q (q (q (w 0x148412f45c58952 0x1fe42ba85c515fe 0x12e425d843d105a 0x12ec1e8835f0952) (w 0x1ecc410876b0586 0x17c2548063102e 0x14c5f48b7280bf 0x49c1128b1b0992)) (q (w 0x12a409680e101b6 0x18c0eb876280c7 0x10ec16383a705fe 0x18c32384b880c7) (w 0xb1c1d1860f0c16 0x1b92031c5750952 0x18c3aa87a90a66 0x18e2f283270706))) (q (q (w 0xe5425089e10181 0x1e6c0c781910e9a 0x1ccc05f412d8066 0xe9c4d684a1036e) (w 0xc9c1548383025a 0x18c40b87b30ed6 0x167c2cc805f0b0e 0xd4413686c080c7)) (q (w 0x89411386790522 0x4a407e83a70752 0xf84264412d824e 0xa720ebc1a90cfa) (w 0x1bb421083d309de 0x8940248942853b 0xe8a161c20307c2 0xd7e365835706a6)))) (q (q (q (w 0x12a4299c6790c66 0xb0c06d80e10b0f 0x191c1d445c58aba 0x28ac58d8b11024e) (w 0x297c25b45c58b8a 0x1af431945c7879e 0x117c4af45cf849e 0x15bc37d88d10432)) (q (w 0x1b0452284b50a06 0x157415782bb0952 0x36c07086730cf2 0x384254800f0b9e) (w 0x26d235ec55d01b6 0x1af41e183c11526 0x12a42ae8ab90b8e 0x49c11746e585fe))) (q (q (w 0x140c1ab86fb074a 0x1b0452283650c66 0x38425486790ce6 0x86c4af422f81b6) (w 0x2932380c5c1146e 0x2922399c8d107be 0x80410d885b0bae 0x8840e889668e97)) (q (w 0x28dc3a5476f92be 0x18cc17d876f0436 0x20f4264845b0aba 0x140c2c380fb1476) (w 0x1d2e55c855d0952 0x12e421e83c105fe 0x1dbe25484bb07a2 0x1e0e29085bd0989))))))) (q (q (q (q (q (q (w 0x12a43cbc50304be 0xf842b847b1904a 0x1f1e0c880728ae3 0x28ec210812f0d0a) (w 0x23442c3852101f6 0xf0417f85030ae2 0x12ec1e884b9087a 0x161e2ae87af0952)) (q (w 0x19cc2e787330df5 0x18ca399c4a9001e 0x87422d87f505f6 0x3ec51d883d0992) (w 0x157455c85030e66 0xf4425c843d0782 0x1f6e15784a90976 0x12ec21e83c10f61))) (q (q (w 0xf443b784a90972 0x236a3b7c4a90976 0x20f407d80fd14b2 0x3523d8c8250a26) (w 0x1cac00f815701da 0x30405180950132 0x10241fe89bb017e 0xfda06ac0330c26)) (q (w 0x103c05f846b0146 0x1084290865882af 0x4c409a81a9073e 0x140c06a815700ca) (w 0x6ac3d88b430aa6 0x1d1c4128811093e 0xb1c16287db1052 0xbfc260876f055a)))) (q (q (q (w 0x10f41e083cd09fa 0x12a425d83d10972 0x103c24f84ec81ab 0x159c29943fd8822) (w 0x28ec098822701fa 0x13b61e883c10952 0x159c36082910441 0xd441b686330b86)) (q (w 0x19e41d383a906be 0xf7426480fb0256 0x13b4032806907fa 0x494260863b0b3e) (w 0x12ec1e883c1079a 0x116c2de435f8952 0x14ce29084c489db 0xd7c1d9882d0f2d))) (q (q (w 0x12e421e83c105fe 0x15d425484bb07a2 0x88c2b4864a8c27 0xe8433886b1040e) (w 0x28ec098813501fa 0x1dbe15783d10782 0xe942b183570c65 0x19e436083650c96)) (q (w 0xf7426480fb0256 0x1a410e83fd146e 0x18ec2cf876f00ca 0xf041e681250982) (w 0x15d425484bb07a2 0x2592095c2af0576 0x17c20780bf0556 0x1dba02fc39900c6))))) (q (q (q (q (w 0x12840d5805f00ca 0xb1c09589ad102e 0x3542ba8613055a 0x12ec1e68561024a) (w 0x2dcc26240638952 0xd7c41240d58a86 0x10f41e0874b04be 0x12a425d83d10972)) (q (w 0x2a1a095c45b15fe 0x1f6c10e83e5146e 0x12e421e83c10256 0x116c57f84a90976) (w 0xecc416412b80d2 0x10f41e0874b04be 0x12a425d83d10972 0x97e095845b15fe))) (q (q (w 0xb1c3ed882d1791 0x116c034812b04be 0x20f4264813115fe 0xbfc3c9806301f2) (w 0x12ec25c843d0782 0xd7e2c380638952 0x4c40d487830841 0x6a447543b38f5e)) (q (w 0xf7426484c50b0f 0x140c1d9806507fa 0x494260863b0b3e 0x12ec21e83c1079a) (w 0x1eb43d784a90972 0x4c402683e48767 0x1bec0d486f10992 0x17457f86a10842)))) (q (q (q (w 0xf041af83b30f66 0x12ec1e884b9087a 0x17603187af0952 0x4bc1ef81910599) (w 0x15c439980fb0992 0x1574520850314d2 0xf0417f86030766 0x12ec1e884b9087a)) (q (w 0x17403187af0952 0xe7c27788a0859b 0x19451d81350e66 0x15742b885bb02ae) (w 0x1584260863b0aea 0x12e421e83c1079a 0x12ec25082ad07a2 0xb2c39b81ab0952))) (q (q (w 0xe844c341578f66 0x2bb402f8065026a 0x6ac0ab87ad1426 0x1ecc16587370942) (w 0x1ea402e82ad059a 0xf342b082ff024a 0x17603184a90976 0x10845d9883701a9)) (q (w 0x3f40d486730dea 0x65427f812f01f6 0xf4403187af00ba 0x12e425d83c1087a) (w 0xbfc2e2805d8952 0x3aa02fc05d0dca 0x6a433e84c900d2 0x132422d825880c7)))))) (q (q (q (q (q (w 0x4b206ac4a9107a 0x19c43588207049a 0x35409480fd044a 0x38425480630dea) (w 0x2c2a940d581b6 0x127c28981a101d7 0x28ac3f284c509fa 0x55e06a84a90786)) (q (w 0xf9420f8a590d7d 0x195a12cc4a9098a 0x1b4c29082cd976a 0xece2e185ce86bf) (w 0x1bd4394825906be 0x19f43398679001e 0x36c07082ff0952 0x96615782bb0c06))) (q (q (w 0x1b3a166c7290599 0xd64391862f0b8e 0x1b0c0a586570bea 0x28c40a5c2cd0d3a) (w 0x116c1cf83a10a3e 0x1a441e84c90266 0x36c254825901fa 0x55c15782bb0c06)) (q (w 0xb361b2864a84b3 0x8bc35f82230aca 0x3c35883b3040e 0x4a407e86730ce2) (w 0xaec06d80e10952 0x140c522422f855e 0x19321acc6fb0d7e 0x144c075441f8a06)))) (q (q (q (w 0x131427e849f036e 0xf0c51587e50e7a 0x12a40ab82c504b2 0x4b452c8a6a81d7) (w 0x19e400783b302af 0x20f426280fd0786 0x96606d80e10952 0x4b21afc2c706bd)) (q (w 0x3f4117800f0766 0x249406d80e10952 0xe8420f814a845f 0x19cc0348133073e) (w 0xaec157882d06b2 0x132422d80d5058e 0x3842548925045e 0x17c075825901b6))) (q (q (w 0x1fe206ac2ff00ba 0x3541e083c7143e 0x17e02e805f01d6 0x2ae42e285c70d79) (w 0x3562548b150aba 0x14fc22a84ff0df5 0x12a42a184c5108e 0x2c9421b854481d7)) (q (w 0xecc07585191766 0x3f40d48673001e 0x11ea0a5c1950952 0x1324099851900d2) (w 0x654254814b107a 0xbfc02f80d51616 0x17e02e80db01c2 0x242c52c86cb0c65))))) (q (q (q (q (w 0x3f433886790d62 0x356254855d0f46 0xf7c12cc51f0841 0x171c06a883d0992) (w 0x1e8c254855d03ae 0x16f45cb40d58f5e 0x9621acc4a9098a 0xd6429087af0f46)) (q (w 0x1e8c07e81a9124a 0x17407080db01aa 0x1c0a12cc05f05fe 0xd662e586110292) (w 0x1b4c20fc5d70c95 0x16342f28657073a 0x1ecc2cf851f0dee 0xd663d787a306b2))) (q (q (w 0xab45098aed0ca5 0x64439b84a106b2 0x11c0268133031e 0xf7422d892508f6) (w 0x1eb412c883d0992 0xbfc25487a901aa 0x1e8c06d80e101ae 0x12da06ac05f00ba)) (q (w 0x19f45928421079e 0x132402685190a2a 0x6540a58133107a 0x17c3d187af01aa) (w 0x12a402e80e101b6 0x116c23d405d85fe 0x103a02fc0db01c2 0xd5c32c40d58b76)))) (q (q (q (w 0x3ec17f86330d96 0x19e4254855d107a 0x3f407d855d14a2 0xd5c365414b907a) (w 0xd661c88a1684b3 0xf4427fc5bd08f5 0x3ec25484c50976 0x14560a5883d01fa)) (q (w 0x88c113828b040d 0x14342878a108acb 0x145407084fe8b8b 0x131407d80fd0296) (w 0x3520a5c4a9107a 0x35625085570cc6 0x116c29c870115e1 0x28ec264812f00de))) (q (q (w 0x12e457f873301f6 0x2ae40a5805d05fe 0x12a42ae85c714a2 0x36c28f873289ff) (w 0x2ae452885c709fe 0x52c17f84a90aba 0x4bc0d48b2489ff 0x12a425c85390a32)) (q (w 0x19f403481308a2b 0x1c1f245198352 0x6a428c86ef0992 0x14842e3c4210d9e) (w 0x10f457f87d90c27 0x1a7625484b90976 0x1b9619083830cad 0x3d407687110426)))))))) (q (q (q (q (q (q (q (w 0x734194837b062a 0x184c2e08a37104a 0x2bfc21e83d10d3a 0x184e25484b90976) (w 0x132434ec0530445 0x1592380c0fd00d2 0x19c426486b10252 0x384254870100be)) (q (w 0x1b24516405f81b6 0x159c327863306a6 0x1b2627784b70ad2 0x9641a88a6d0c95) (w 0xb2436085f50cae 0x4cc0e8819913ea 0x6a40318723043a 0x108436786f70d46))) (q (q (w 0x24943ec80e10e67 0x36c02f81d10d92 0x148425482ff0c26 0x52c27f805d0a36) (w 0x147c29087328d93 0x38425484b514fa 0x12a453b805f01b6 0x17a399c92500be)) (q (w 0x13fc364861314ba 0x15ba02fc05d0296 0x1f3419484bb14b6 0x12a402f83c1078e) (w 0x3e41ac405f80ba 0x17c02e87a1107a 0xe445768af88297 0x6e44e780f515de)))) (q (q (q (w 0x1e84194856106f6 0x12e427e851300ba 0x12ec1e885150f52 0x1e8c0a587af0952) (w 0x243c32443c780be 0x58c27e870d0cc6 0xc544d181b9139e 0x2b4c019856106f6)) (q (w 0xca40a583c701ae 0x17c02e87a10982 0x17e07d8ae480bb 0x13140a5c3c301fa) (w 0x7f42c843c7887a 0xa401882230b32 0x13141ee87d7078e 0x195227fc7d50952))) (q (q (w 0xc411185158afa 0x3ec27f8ae50052 0x13141e1883d01fa 0x12a425c84bb087a) (w 0x15f41cf865a89ff 0xc45238223044e 0xe7e1e18ae50052 0x140c366871b0f1d)) (q (w 0xe7e21e839e8c27 0xb1c15d86ff0f1d 0x159411383a10d62 0xf1c0148031148e) (w 0x12ec21e84ff073e 0x3ec25484c50972 0x1f521cfc83d01fa 0x2e1c5c244ff8c72))))) (q (q (q (q (w 0x89412282068d93 0x1c362b28b8b03c2 0x3ec07e867902ad 0x3c1d984ff02af) (w 0x17417f839f01c2 0xf0c41e80fd01f6 0x27121cfc4a9098a 0x1ae42b2473d8652)) (q (w 0x1d2e2be845d0842 0x1dbe11181fd0e79 0x12ec1e380290062 0x12a441e80f90972) (w 0x1c341ef86c88f2f 0x3c35886ad0766 0x38409486710cf2 0x3f41e1839f0f2e))) (q (q (w 0x12a441e84c501f6 0x2b921cfc05d05fe 0x1e5e07d86c98782 0xd4c32b85790c65) (w 0x184c5cc857986a2 0x1a8c0cc82c9057a 0x12a43ec85210842 0x184a3d8c28b0a72)) (q (w 0xaec51287db8a42 0xf043d883a1058e 0xa401882270446 0x2d421e8797148e) (w 0x12e402e84bb15fe 0x1b3a3d8c39f0952 0x1ac435a83b30a42 0x3ec1e087b10aca)))) (q (q (q (w 0x10f43cb80290062 0xe7c57f80b50972 0x12a425d82ff00ba 0x216c2bc86128f63) (w 0x15940cc82c9057a 0x12a421086b90d46 0x89c111828b0a72 0xc43b787b08af3)) (q (w 0x17407c87970052 0x12e425d843d016a 0x182441646a38952 0x103c24185ab0c13) (w 0x1d2437484a10e0e 0x16fc2e0881d1026 0x1bc29c88d907a6 0xf7422d806500da))) (q (q (w 0x1a8c2648131025e 0x2bfc1e683c1087a 0x17425484b90976 0xd943c74483873e) (w 0x19f4290829c8a73 0x36c254800f0766 0x142c17f80fd01c2 0xa7602e8483073e)) (q (w 0x12dc48680fd0f2d 0x38402e84a9053a 0x127c333429d8906 0x18ec00585550aa6) (w 0x18e43f4400b8342 0x1c0214ec05d053a 0x1abc031867d1716 0x1c1e28584208d47)))))) (q (q (q (q (q (w 0x1aac00781e10e01 0x1a8c38382490766 0x116c27784a905fe 0x36c2548b1b0992) (w 0x24341e941e181c2 0xbfc58d86a30dda 0x36c0f084a9096e 0x2e2c11241e181c2)) (q (w 0xa740f046ed8446 0x78602e839f0906 0x1eaa14ec43d15c9 0x1760f0805d0c72) (w 0x23620f0c02915c9 0x1324098845b0052 0x120e0a78184873f 0x10f441e8aff073d))) (q (q (w 0x1c1e25484b90976 0x7543b7c647061d 0x16f421047b1972a 0x140c3d887c50b7b) (w 0x146425c84bb087a 0x3ec25484c50786 0x2af43ec4519907a 0xf1a3fac5bf0fe7)) (q (w 0x12e425d883d0a32 0x29cc18f43c78952 0xa4018822303fa 0x3e425484bb078e) (w 0xb1c3e44519907a 0x1f140ab87b68ff7 0xd3428c80e301c2 0x12a426283c3107a)))) (q (q (q (w 0x55e31d812500ba 0x1f141e185030b79 0xd4414b83888a33 0x146432686550cb2) (w 0x20561cc89251013 0x205437685150e19 0x1ab41e380e30252 0x19c433c86b10dba)) (q (w 0x20f407e80fb0352 0x4a625484c50786 0x1ae432a857d0ac9 0x88c25484c50a32) (w 0x295c22e885a878f 0xdbc28ac3c30caa 0xf1c48c830f05ee 0x88c113828b0a06))) (q (q (w 0x12e425d843d0062 0x55c09480e100da 0x12a441e84c501fa 0x1e5c1cf412980ba) (w 0x55e1e080b50f8a 0x7842e182f90c65 0x161a0f0c1310e0e 0x4ac3fd43c78f8a)) (q (w 0xf1c264813104be 0xf0457f87b10f6e 0x12a425c84bb087a 0x17a095c05d0252) (w 0x55c0f083c1016a 0x10f41e08aff016a 0x17e25484b90976 0x171c39c857501a9))))) (q (q (q (q (w 0xf7422d806500de 0x6e41e384c90262 0x4ac3d887c50f7e 0xf0421e805f0ac2) (w 0x12ec57f84fd079a 0x18ec02e84a90972 0xd7a02fc1290a26 0x75c03187230576)) (q (w 0x18e21086cf0dee 0x3f411786bd0259 0x35649280db01c6 0x1c04095c6790d95) (w 0x29142b185690c66 0x12a42778149096e 0x354264845b00c6 0x1ee406d84a9124a))) (q (q (w 0x23aa031c0e30f8a 0x1f143dc81a90a3e 0x10840eb873281ab 0x354264845b0a3e) (w 0x36c2548063124a 0x18e07187c50f72 0x147c29087050841 0x1f1403186a301ab)) (q (w 0x17c07180db0f72 0x17e094805d0952 0xaec16383a10fb5 0x15e2031c7c50f6e) (w 0x1f1403183990a42 0x291c57f8001000a 0xf4425c843d0252 0x38425d8031044e)))) (q (q (q (w 0x17c036805d0952 0x4b63ec8b9880c7 0x117c358857f0ac9 0x89c145885b04a2) (w 0xe4419341578446 0xe84134812d03c3 0x18c48c830f05ee 0x88c11381fd0516)) (q (w 0x4c421e803101f2 0x1b452384b90976 0x4a402f800501c2 0x49c07540058952) (w 0x1e4c07086730f8a 0x13141e180fb01fa 0x23f202fc83d0952 0x146c254805f01c6))) (q (q (w 0xc3a002c05d000a 0x52a02fc36903b2 0xe7432c4063887a 0x1e7c071897681d7) (w 0x16f402e84a9000a 0x131425c843d0f5e 0x38c25d83d10352 0x17441e84a90f3e)) (q (w 0x1452094c0050f46 0x4b632a8659052e 0xc3c17b850306de 0x18c01889190297) (w 0x10f441e84c50252 0x1e7c07184b90976 0x18e002805d0952 0x4c4097804d0f8d))))))) (q (q (q (q (q (q (w 0x4a634281a90992 0x1ebc3d183d111d6 0x12a425c84bb087a 0x38c3d0806315fe) (w 0x766002805d0f3e 0x6a4018836b061d 0x76438385210842 0x10f43d787a30f42)) (q (w 0x2bfc25484b90976 0x143cf80e300c6 0xbe453741d980ba 0x4c4026867d07ca) (w 0x1bec0d486f10992 0x12e421e85210842 0x38c25d83d115fe 0x1ebc3d1822f8952))) (q (q (w 0x18c002805d0f3e 0x1c5402d832684bf 0x1e8c0d48023029a 0x6240c688eb01f2) (w 0x1c1c07c81ad0722 0x144c57f81d904be 0x1ebc3d187a900c6 0x38c25c84bb087a)) (q (w 0x17425480050f3e 0x1743cf80e30f26 0x1b8c1c4405d800a 0x76614b892a80c7) (w 0xf9212fc36d083d 0x19f437880cb14de 0x195422e84210df6 0x17409b850300a2)))) (q (q (q (w 0x20f426284b9087a 0x9a625484bb07a2 0xd7e2cf849f0815 0xe8643f81b317c1) (w 0xcfc078837b139d 0x32c00785ce867f 0xf4413485c30c66 0x14425d805d026e)) (q (w 0x9a641e84a9098a 0xa4018888f1791 0x140c32a845d11b2 0x1314028843d026e) (w 0x12e425d883d0952 0xcb419243c78952 0xf9607c87b703fa 0x140c42d83650c25))) (q (q (w 0x1bfc29c82508a2b 0xf7c2b286b10a33 0xa2c15d82c70a2a 0xa401882270446) (w 0x9a41e34539887a 0x216a134ca5700ba 0xcfa1e3c3df0402 0x84c2c8433f8362)) (q (w 0xe3c0e582628af3 0xcc19183250716 0xb41f282228afb 0x4dc462883d004a) (w 0x20f425484c500a2 0xf9602e82690eb2 0x161e012802d044d 0x161c535867b01fd))))) (q (q (q (q (w 0x29644628051018a 0x17409b83e514ae 0x12a4262805104d2 0x170c31943e5907a) (w 0x140c3a586548b7b 0x14409b87670a16 0x18e419f45c78446 0x171c309c4fd0b9f)) (q (w 0x9a433a8025005a 0x20f425484c505fe 0x171e17f83e500ba 0x188a158c2b10d7d) (w 0x20f425b84c5005e 0x174311c1370952 0x171e2e382ff04d2 0xda60e78369061d))) (q (q (w 0x4dc0b8c0e502e1 0x1a8e13582268ce3 0x131402881371105 0x236235ec83d0952) (w 0x1b8e1ef85e7154e 0x196a37fc391076d 0xccc3b4465b8bde 0xf940dd80d70e03)) (q (w 0x17413487570f7e 0xf9641e80f90b8e 0xc2c28183670259 0x74c0e786bd05f2) (w 0x12e425d843d098a 0x52c186412d8952 0x12ec21e84c5025a 0x4dc0b884a90972)))) (q (q (q (w 0x20f425484c500a2 0x1bda096c05d07ca 0x196432a825908ba 0x20dc2b2414b94ae) (w 0x1a4434a86cf0d6a 0xf1c359856484b3 0x3fa1f2c2230d7e 0x12dc502850504b2)) (q (w 0x19d4012802f005a 0x13140288a57026e 0x9a441e80c50952 0x1e4a12cc12d00ba) (w 0x1314028813702e2 0x17412c883d0952 0x1bdc37e412d825a 0x1b9c1ef855e82e3))) (q (q (w 0x10f431983d311b2 0x9a6199814084b3 0xafe15f82b30d7d 0x141628585030df5) (w 0x88a158c2bd0561 0x1afc158828b04fe 0x187213fc1370ce6 0x9fc11042b186ce)) (q (w 0x12ea13fc13713b2 0x2bea14ec4b9053a 0x13434e42bd89ce 0x171e04f816c8abf) (w 0x132402780490445 0xf413e455f8abe 0x9f60e58320807b 0xf4443c82f90cf9)))))) (q (q (q (q (q (w 0x12e425d877d061a 0x116c42f461d83aa 0x18741e882f90ceb 0x4dc25484bb061a) (w 0xbdc13f461d83aa 0x108435085d88d3b 0x19b433e82af0e36 0xc3c0e983690fc6)) (q (w 0x19da35ec30b05f2 0x1764112871b055e 0x13245ab8049009e 0x236422d845708be) (w 0x74c17b864b0d7a 0xda4187830b144a 0xbe4572436986d6 0x259c2c246bd826e))) (q (q (w 0x1bec42d86f90402 0xd9c12c86330a42 0x16f4186830b039e 0x2bfc25c850b0d7a) (w 0x80625481370976 0x289435ec52111b1 0x1c362af81370602 0x16141e986eb0df9)) (q (w 0x18cc264845f009e 0x1c342de825911b2 0x2bfc25c850b0402 0x80625481370976) (w 0x6ec32b833313bd 0x17043b388130fb2 0x9641f2815684b3 0xd841b782ad0516)))) (q (q (q (w 0x88c113862f05ee 0x74c014830d061e 0x142c1b482010002 0x12e425d8aff0a0e) (w 0x2b920abc4a9026e 0xc0c25a864f087e 0x39425483050abe 0x1412100c13701ba)) (q (w 0x12a42af86730cea 0x96609b80dd01ca 0xc0c10084b7144a 0x8060ab84a9060a) (w 0x16f409b81bf01a9 0xa2e0ab84a90402 0xa2c2af83070c99 0x4b40ab84a9096a))) (q (q (w 0x3fc264428b80ba 0x108434a836988b6 0x4dc25481bf001e 0x2572007c0dd01ca) (w 0x1be42ec820307c2 0x1bdc38f86330c96 0x12a42de81370a0a 0x3c290850b09de)) (q (w 0x142c12c81cf060e 0x16f414584b709de 0x4b402e81570402 0x175c34e41578952) (w 0x11ec2ae8a490c66 0x3c441841d0992 0x157c30e80e501ba 0x55c0ea8925146e))))) (q (q (q (q (w 0x4b402e81370952 0x1d845a1876a82af 0x80628d812c837f 0xf4c101c6eb0d59) (w 0x1324024804f0dda 0x446c800108b6 0xbc09b88d884b3 0xf9631c881c8517)) (q (w 0x1edc455810d0e01 0x98a20ec7bf0eae 0xcc42e42638066 0x193e01988f08c3b) (w 0xdda33ac03311f5 0xcc1b943778066 0x1a56019894e86e7 0x23a231fc0330c7d))) (q (q (w 0xcc477469d8066 0x1c3601989788e03 0x2702399c0331339 0xcc00a474b8066) (w 0x1da60198992802b 0x6a3cbc03313b9 0xcc00f401b8066 0xb8e01982e2803f)) (q (w 0x2a023d8c03311e5 0xcc4e547c78066 0xdd601983748fb7 0x2d223fdc0331119) (w 0xcc5cd48158066 0xa060198280903f 0x802019c0330f31 0x3144414201842e)))) (q (q (q (w 0xf943e24799826e 0x13c02486ec87cb 0x1b34355845b0992 0x39c1f286870d16) (w 0x13e09b80070002 0x1e64264845b1791 0x19ec1b44799826e 0x159435886b70d9e)) (q (w 0x1e640018025005a 0x2e2a1b4c04f026e 0x1a2c2af82c30d56 0x55c25480e71712) (w 0xb0e10b8005026e 0x1a2e0d281ad0ec1 0x1d643e9810d0741 0x1ade31c87628743))) (q (q (w 0x13f420e83a10b9e 0x1484382828b096e 0x55c00284a90a3e 0x80406b8217025a) (w 0x80610b815707ca 0x85c0ab84ff0f6d 0x107600a875c8743 0x1ada27fc11d063d)) (q (w 0x2b5a2e7c2170c26 0x98c3ae83b504ee 0x53c0a6805b0d2a 0x6240c681cb0546) (w 0xccc0868391063e 0x13f434585cf0eae 0x144c0ab8005109e 0x4b428d83a10402))))))))) (q (q (q (q (q (q (q (q (w 0xb1c3084201842e 0x3fc28c869084ef 0x23b455f82208743 0xe1436982c506da) (w 0x1bb432b8071070e 0x1324319857b0aee 0x13c16188c50192 0x1c141b485210dee)) (q (w 0x1abc25481570a3e 0x1409b80d50d0a 0x13e10b8201025a 0xabc15d82c70a29) (w 0xa2c25b804f0b0e 0x147c00281370952 0x804382812d0a42 0x85c0ab83e5042e))) (q (q (w 0xaec16383a0809f 0x14e411384c9055e 0x96400180310052 0x2bfc25c850b0976) (w 0x4b40ab8201009e 0x12a410b8005026e 0x12ec00281370d7a 0x12e4285812d15fe)) (q (w 0xf9410b84a9009e 0x1322027c21702ae 0x2802100c2250092 0xdc212cc64905fa) (w 0x2904110428b94c2 0x3245c442c3878e 0x15a42b1855f0c66 0x18ca1b4c1370292)))) (q (q (q (w 0x1a3c2b180e70192 0x12dc1e880d50c92 0x4dc0ab812d0952 0x213c0278217000a) (w 0xa4c14886568743 0xf964fa8221078f 0x1324319855d1791 0x145600380c50192)) (q (w 0xb4528855d0ac9 0x960738001004a 0x35435c868f0a2a 0x13bc09b84a90a42) (w 0x55c027850b025a 0x14561d08217000a 0x18cc17d82c30d81 0xb0e2ae856d0bae))) (q (q (w 0xb0a28cc6771459 0xa2c264864b0ad2 0x157431982fb0196 0x2ed44db86c08517) (w 0x1c411082c914d2 0x159c1f28565040e 0x32c50086330c96 0x1c1458bc90992)) (q (w 0x1c609b86f70e4e 0x18cc325835305f9 0x19f42af85670ad2 0x1ae434286db00e2) (w 0x12ec1e8852101aa 0xe84277850b0a2a 0x4dc0ab812d0952 0x1c60278217000a))))) (q (q (q (q (w 0xdec18a81cd146d 0x1f143ec833301e2 0x55c00280710ece 0x802038c04f042e) (w 0x19dc535845b03fe 0x2e24343868d0d9a 0x1922073c13701ce 0xda407380c91402)) (q (w 0x291432683d106da 0x14254884f096e 0x13c4928157025a 0x29b42b540e7842e) (w 0x920ffc55d0586 0x2f22012c6890d66 0x80600386f70586 0x32c5008bf50c95))) (q (q (w 0x8061f282010992 0xbec065896709f1 0x159c36986330cae 0x1bdc254820103a2) (w 0x13bc02789250a42 0x85c0028137025a 0x7fc5e44201800e 0x12ec06280c90992)) (q (w 0x1bdc25480070402 0x13bc02789250a42 0x4b4002813701ce 0x1aea003c21700e2) (w 0x15a4319864b06ca 0xf44339855f0ace 0x1bec00380250976 0x12a407384ef0a42)))) (q (q (q (w 0x1409b8157025a 0x85c038804f124a 0x7341b0898e800f 0x1f1451b8a25065a) (w 0x55c00280070ece 0x1caa002c04f042e 0x1e00a801f0036 0x96002805d0ea9)) (q (w 0x36c1e781d70841 0x2aec25c84b71456 0x67c3ee404f8952 0x39e17484a680e3) (w 0x198c17483790e95 0x24c2db8a94825b 0x7fe00d841c82af 0x18e43c64201803e))) (q (q (w 0x79c2ee8572840f 0x1fec1da428b8b5a 0x1c5217ec61d0587 0x1fea1b4c015003e) (w 0xde61de83b70716 0x1d5c3e180db03ad 0x15a40ef43a18952 0xcb4195802487cb)) (q (w 0x129e4838756883b 0x1efa27cc1b3128d 0x83a28ac76101c6 0x55a107c4e70126) (w 0x15742b7415789ce 0x1dac07187c88a73 0x1f0407187628abf 0x15ee2db8af68acb)))))) (q (q (q (q (q (w 0x164c23a82ad1419 0x8342d38841175a 0x4340cd8b368b0f 0x17761a187a88b9f) (w 0x4fc40a80890e29 0x902309c4e70aa6 0x1cba33bc2eb0b6e 0x98a342c0e901de)) (q (w 0x98a343c2d305be 0x1a940ef4689829e 0x192c336856904de 0x3ec116830f0062) (w 0x1a3600280e301fa 0x15f2347c4e70379 0x98a359c31503c6 0x2c1235bc397072a))) (q (q (w 0x53c16146bd8aba 0x107419887b68587 0x144338884e8db7 0x19c641e84a9098a) (w 0x1bb625486230971 0x1bb2130c19b04c1 0x18e440746718ce2 0x53414046ed8f7e)) (q (w 0x3b407a872c8e4f 0x205627388588f33 0xa72413c0310539 0xbe4018864b0ad2) (w 0x12a4185830f0976 0xda600d8368905f 0x188e28d85070c45 0x2b8444c483780ba)))) (q (q (q (w 0x21062738141159a 0x35c41b87a90376 0x20de002879f004a 0xc540b681f10141) (w 0x124c078837b067e 0x12e427e8a150d1e 0x6ec2738acd0952 0x3e456541f1804a)) (q (w 0x2b340f88513107a 0x1e4c3d481bb09ce 0x143cf8025106e 0x1401287a10d2e) (w 0x6a422a842083e3 0x3842a18a07108e 0x49e1e1851b024e 0x232c28d883d0c46))) (q (q (w 0x258a19fc7930952 0x261c4918361096a 0x4b43b1876b0b96 0x1d843a9868b0c72) (w 0x28f41b8412d81ae 0x19341e985d70ac6 0x21d222ac4b70c92 0x188e39585438b4e)) (q (w 0xc540f1857d01a6 0x1a2e1bd883b02ce 0x1a2a347c20d0641 0x19cc023845509fa) (w 0x1bec36c86e703ae 0xf7437b86cd01aa 0x148428f84a90786 0x38406d80d70e0a))))) (q (q (q (q (w 0xcfc0f8812d033e 0x1a2e0d480d488ab 0x1a2c51c86391441 0x4b407084550992) (w 0x4b619f81f10952 0x45c48a883b0e31 0x1f5c02388bb132a 0x36c07081d70cfa)) (q (w 0x4b43e6875901aa 0x27da096c1f10952 0x7241bd814f0ff6 0x7c41bd831502ce) (w 0x67c25484b909fa 0x2aac347872a88ab 0x1c5c15682e90e3a 0x18e439f839113ee))) (q (q (w 0x7c41bd80ed01ea 0xab4555468f833e 0x4b434784548db3 0xbf60a782fc88ab) (w 0x98c38c811d1351 0x59c0f1814f029a 0x1a3e3bc83151076 0x2e643eb82fb03ad)) (q (w 0xa244ca8a010bae 0x1a3c1b089150c96 0x12a431c87d507a2 0xc9217dc4fd0782) (w 0x1c64347c20b023a 0x68417d80ed01ea 0x35422a87d30eb2 0x4b425d84b90782)))) (q (q (q (w 0x1c1419f81f10952 0xbee17e8166825b 0x1a2c26483dd0a85 0x12a407083a18742) (w 0x1d5c3dc80d503e2 0xb6c17d4455825a 0x166c3e14543876a 0x8c5d687c10dc6)) (q (w 0x1f24264875d0b96 0x2e4c33180f9022e 0x192c16882090e96 0x1ee41b0869506fa) (w 0x1d721bec73f0eea 0x5a40c4803b019e 0xed42a182db05fa 0x13f439f839106fa))) (q (q (w 0x6b422a84bb0972 0x4b43ba87bf0f6e 0x144c19f81f10952 0x4b60f886db0e0a) (w 0xed422682e70141 0xbf430e82fb02c6 0xcfe10584fe85f7 0x280431985770df9)) (q (w 0x1954517864b06ae 0x11741e081d886af 0xd5c25484c50caa 0x19541e0845d0dee) (w 0x142c28184bb098a 0x7662548659109e 0x20f41c180f91251 0xdf609681f10cb2))))))) (q (q (q (q (q (q (w 0x19cc26286df1011 0x20f407e81a90e0a 0x36c07087b90952 0x4b41be81d90eae) (w 0x251c5c685dc825b 0x694002831503d2 0x7c4078851b06f6 0xdf6002812d0d2e)) (q (w 0x1f4a226c1050e4d 0xdf4078851b09f2 0x4b4002869703e2 0x1434b894686fb) (w 0x4b445581f10f7e 0x21a222ac37d0a36 0x1d7403d810b09ce 0x1efc22a80ef01d2))) (q (q (w 0x1a5c0f8851b06fa 0x9821bec12d000a 0x4b40f8883d01f2 0x6c43db426186fa) (w 0x1a5c4f18b3688ab 0x4b41be8455000a 0x762096c26103e2 0x4b61be812d01ae)) (q (w 0x940ecc1a71081 0x7c6002851b0f52 0x7c2130c4e71639 0x14451802501e2) (w 0x141c33841f1804a 0x228c0ec405d80ba 0x7c402e87a901e2 0x2ad202ec005004a)))) (q (q (q (w 0x20ec41c83770d6e 0x45c08e872e83b3 0x12d41e8812883e3 0x7721bec0050952) (w 0x15ac2b780e10bae 0x13c2ae837d0976 0x7640f888bb1022 0x1425480d50d5e)) (q (w 0x1f94290851f025a 0x174376841d0f12 0x13e28d87610a36 0x115606d80e10cf9) (w 0x213c2eec37d073d 0x13241e180d50a3e 0x962338c7050952 0x38425a88d9148a))) (q (q (w 0x148428f867101b6 0x12a426483c301aa 0x1b2a12cc12d0e0a 0x19242b186330192) (w 0xbc25a88d9148a 0x76439646718dee 0x4c0ec46978ea6 0x36c07081d70c46)) (q (w 0xf741e184a90d2e 0x12ec12c86968c47 0xf0c06a805d0c46 0x47408b84a90992) (w 0xb455b46cb883a 0x1d942ae856f0ad6 0x26bc1bb402d8ec6 0x1e440a681a102ce))))) (q (q (q (q (w 0x115402383e10c46 0x19c425b84fd005a 0x147c28980050952 0x1abc382804f0a42) (w 0x18e409683c301aa 0x188e02e841d1176 0x19f406188910d2d 0x1d8c3b283d107c2)) (q (w 0x96445d86390786 0x35402e86230976 0x1b2c25484c90786 0x17742104259883a) (w 0x147c25d884f087a 0x12a426483c30a42 0x19c4357802c8bbb 0x14254813701aa))) (q (q (w 0x4b438285210a3e 0x1a2c5a0800a805b 0x4b41cc802d01c2 0x22ec31c804f0a26) (w 0x17420e825901f2 0x1d9453186bc8017 0x53c0f5402d8ec6 0x26bc1bb8167062a)) (q (w 0x1a2c1e882070342 0xf0406a86b9005a 0x2c42784bb09fa 0x13c28980050952) (w 0x3e445d86390986 0x2e02e841d04b2 0xb63cc841d0d1d 0x82c33b86670aad)))) (q (q (q (w 0x1d1421680910942 0x64431c83d1101e 0x10740148135031e 0x18ec01685dd0352) (w 0x13f428d85130732 0x147c427843d0842 0x35c25d83c10a42 0xf843b2402d8952)) (q (w 0x4b4016800a809f 0x17bc32b400b80ba 0x1c142548670805b 0x66c086834283d7) (w 0x205202ec00b00ba 0x3c402e42078126 0x141436a400b8016 0x196407f8387113e))) (q (q (w 0x131402883c314b2 0x6a202ec83d0952 0x174281842101c2 0x12dc26283c30e0a) (w 0x20f425484bb018a 0x12a4262865508ba 0x3fe096800b00bb 0x31606284b50da9)) (q (w 0x15dc31980cb0295 0x31442785031792 0x1954382838708ba 0x1441e18a590cb2) (w 0x4b441e84a9098a 0x2e00580ff018b 0x13e207fc1950269 0xe8406a414b9146)))))) (q (q (q (q (q (w 0x1d5c07087b90952 0x12a425d80d70296 0x146c3df80050f3e 0x25945d0414b8016) (w 0x228c4b6425996e2 0x146c3df80050f3e 0x26431f43438016 0xa2c17586b70182)) (q (w 0x128420785570cce 0x16c40c887390122 0xa40d087c1026a 0x4a407c84fd06fa) (w 0x3540f585dd109e 0x1ee41cc863b0952 0x146c3df85130eea 0x52c1a18757079a))) (q (q (w 0x143cf851f0a42 0x174005c00b025a 0x2e00580c5025a 0x38c28a81a1037d) (w 0x35c445405d85fe 0x12a4049810d0976 0x10c22240c5866e 0xf8404583fd0eca)) (q (w 0x45c264872d07ba 0x16dc02384c101f2 0xf8445d87648253 0x18bc1378308825b) (w 0x52e2b882cf0bb2 0x4b426488bb0eca 0x18ec254876b0252 0x195c30383a2825b)))) (q (q (q (w 0xdac32586410da6 0x10c30b823c837f 0x22c3b283fd0b26 0x132439683dd07c2) (w 0x130407c831b022e 0x195a0f5c5b7008e 0x15942f285d70da6 0x1d941068b710b26)) (q (w 0xe8a167c3dd07c2 0x2d84184c657176a 0x52c1b58765041a 0x16dc0f582cf0992) (w 0x6fc3b5805d025a 0x18ec254836b0c96 0x1b3c391851b0a26 0x147c29086f70e3e))) (q (q (w 0x2c17f80e30832 0x132445a804e80bb 0x82445480f9022e 0xe442a1869505a2) (w 0x68402e88730eb2 0x35c071800f0ea6 0x14254850b0976 0x13f4062851f0016)) (q (w 0xbfc28a84ba801f 0x13c00784b6809f 0x146c00584a9018a 0xa040a88612801f) (w 0x12dc06b84fd089a 0x1ea408681a70976 0x12a40078771004a 0x3e28d8513000a))))) (q (q (q (q (w 0x1e44027c6630f61 0x98a02ec8bb0fae 0x622062c6b71206 0xe44096c6950586) (w 0x7ae34a82c28297 0x69c19b810d164d 0xb0e4fa83a28503 0xa2c0a686b70311)) (q (w 0x1f4c1b5882e859f 0x35c34280470e7e 0xf04005819b166e 0xa040868337001e) (w 0xba432742818a36 0x26bc09643438cc6 0x20bc094876a825b 0x18ec2ee836b037e))) (q (q (w 0x148438286f70016 0x4a625480f90a3e 0xed21bec22f0015 0x161c1b087650db2) (w 0xd0c045876b130e 0x1d4c3ac872d0722 0xe7c396434386fa 0x4a41a183d30046)) (q (w 0x47408b84c907ba 0x1b9c1e684a901f2 0x147c29087050d9a 0xf92094c4b50782) (w 0x192c187826f0062 0x52c3ac434386d6 0x182a0a5c9af0ea6 0x174414837d8bde)))) (q (q (q (w 0x2e6445d8b0513ea 0xdbc1b386470c5e 0xc4261868d1232 0x8bc1e987070002) (w 0x1ae428981290296 0x148438286cd0dce 0x1abc25a83430a3e 0x3c14083c101aa)) (q (w 0x1760d080050016 0x8bc38380f90259 0x1d843c48391033e 0x12d41a1805d0fa6) (w 0xa0428d8513000a 0xf0406a86af0016 0x1cd43b5405d801e 0x1d6407281a1009e))) (q (q (w 0x192425387530ec2 0xbfc02e8af3109e 0x3c290851f0a36 0x176254800b0502) (w 0x964193828b0d6d 0xa2458287d7041a 0xd9c48c8b990c5e 0x1a3407e803106de)) (q (w 0x1f5407c84c30d16 0x21cc3bc822f0e0e 0xf3400580050686 0x1c1406a86b90d5e) (w 0x174198800f0782 0x12d425387588253 0x174198812901c6 0xa04007800b05fe)))))))) (q (q (q (q (q (w 0x1c5456c826280bb 0x62402d814f029a 0xe4434a831f031a 0xd0c43887a1135e) (w 0x4343b884fd096a 0x18cc2b188d88253 0x192425c830301ca 0x35435781290c9a)) (q (w 0x144c00584a90e0a 0x3c1e085210a3e 0x146c3d48025034e 0x1412007c00500ba) (w 0x12dc06e80e50ce6 0xd0c1c440258976 0x1bdc35486dd06ae 0x12d428185050d9e))) (q (q (w 0x117401282970e0a 0x106426280510caa 0x3945cf40258952 0x12e45b68a2f01ba) (w 0x14414b80250c9a 0x106441e84c50caa 0x2c00284a90cb2 0x72c5c9400b801e)) (q (w 0xc2c13681de801f 0x45c45d8824804b 0x8c10287110b02 0x93c1d9812b0d6a) (w 0x1fc42e185c1049a 0x764388405d8f5e 0x2092094c7950186 0xf741f0881d16e2)))) (q (q (q (w 0x3f40ee84c9146e 0xecc02e86ab0002 0x1d9c09487af0492 0xe0c409833f12da) (w 0x18cc32a86570a36 0x1ebc2e185c10952 0x2c3e2841d000a 0x8342c0882480bb)) (q (w 0x4a62e185c103fa 0x1ebc09485c10dc9 0x1fca094c00b000a 0x143d781290662) (w 0x1600585bf00ba 0xde438082d10d29 0x1760868b388017 0x4a63ba86370f39))) (q (q (w 0x4ae08e81170ffd 0x78c096c6b70645 0x4ac4d78377062a 0x8e20a5c1d90c6e) (w 0x26c0b182750116 0xc8435b8177107e 0x77608e81170eba 0x8164b788870f91)) (q (w 0x221c117c7f712bd 0x1f0c124c6350f82 0x4a40ee81fd041a 0x77600287cb0342) (w 0xc943e181fd0491 0x1f2c124c1dd1176 0x4a428981a10296 0x163a127c00501ae))))) (w 0x26d92ca 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,991319),(3,1035947774888738918),(4,8412530502476195242009),(5,9445602261633785413792),(6,8560118005452542083205),(7,106114214813846),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,722987208043732520057752944644),(22,7583809583),(25,58337607600936672474448025),(28,7969880750134456926341),(30,98967322140813),(33,108312969494662),(39,8892344059559383679136),(46,1013428675763445908),(47,454899300049461268),(48,7932928706946014584982),(49,1842007436194955310),(56,131952200777792),(86,1153058409308422337),(88,90713736257556),(90,391835709247488007),(98,8191138089631076319382),(99,155035032051733),(104,999887088206897294),(106,1837526928459489346),(115,1153054008711389344),(117,51681409081377),(127,436884899660726280),(143,14497276039),(147,32040113279990174704656405),(148,10939727924),(149,136349576364152),(150,101166613807254),(155,548888),(164,7248535643),(165,549700994708893667088311419000),(169,122060556427411),(171,1085491218409136281),(181,1004423675800354956),(183,454892702778335252),(184,262474119626695511910847709250),(185,7969961814927749595272),(190,8228238753808459759764),(191,508963389520125993),(212,15089828501747556081668),(222,8302034753247350358161),(223,1819516378978721845),(224,127008022667414),(225,127008962699433),(226,53332488675408),(227,184665178586120209),(235,1012666085185398941849200246788),(236,828761848581210245),(238,557128634907712454542167302196),(239,10773348923201055662084),(240,12953370774),(245,477902285929774019376743448731),(248,123155436830816),(249,8707908163811694452869),(250,810742502202318980),(251,564557484216872358152156381316),(252,1026919682362613892),(253,8523422683936004055175),(255,8043708269822869651508),(256,981897982156111924),(257,2662693),(258,616562148430685223480510021670),(259,1013411082570768534),(263,1085491218543354009),(264,436884902144024601),(266,1035923583082487942),(271,534850247008244319655849689222),(277,12818718823),(278,37387422310425),(279,72544035489856221430054950),(283,51682885181459),(292,616562148430685259767548141620),(295,68008866516302585859047445),(296,1769972931565568044),(300,1080990919531282601),(303,6778527789),(304,1013411081966788743),(305,102266259734690),(307,12752167065),(308,7969862722541807911060),(310,8855482117501083828390),(313,8892402627796626940069),(315,508966136890007593),(318,12752191651),(319,17614360175953655691944139750933315588),(325,1085493417432424617),(326,9150521906049252991096),(334,30226171053642389464858628),(339,1040455223679320279),(344,3959857188),(350,9445818456959444320409),(351,14610330271413866733609),(352,152464114477142015958780054190553332850734),(353,35738289143855),(358,7248289851),(359,4888627758120660149823412905361555),(369,1085473625552068770),(376,1013430876867526816),(381,3914970574576477838236887897243780),(382,477901681466855204862901354651),(388,110620845024821127733035068),(428,12953493654),(430,1153058406153920665),(431,8892371098751481725124),(436,981897982156013608),(441,869298644079460514),(442,1153027619828285585),(443,103915996954786),(446,62129655119919),(471,2292182188181057955849465059819566),(479,80273342496835),(483,385063),(484,887298196832829572),(485,896305396087570564),(489,1459221259950268420),(493,125358017388676),(497,1468220762757849094),(507,1035945575865442438),(508,119988322751631005075972102),(509,14905203422929881440260),(510,614091105826433527144036630664),(512,8486371573100229017768),(524,548917),(527,6778486829),(528,15053020595190753755202),(530,923326993851793540),(531,53331481591825),(532,932334193106534532),(535,986377388634980484),(536,56631426015279),(537,119860593524899),(539,6778658893),(546,8560329682881567031432),(554,1842008533156143110),(560,131407076245681),(563,118761685901462),(564,72241878047170970334658756),(573,30830486412040401280090116),(574,7248240693),(575,14429659271),(577,855786744276238478),(578,745540),(600,8560257638483614703761),(601,53882311450674),(606,55530840760340),(630,647239),(637,123709958086810),(639,104465954029703),(642,1783483732796751938),(650,1008905282778824725),(652,32038895677780574549164076),(665,47834259382342),(668,56631627382820),(672,436899747228942368),(673,4462608015089444886276357976490132),(677,53879425392659),(687,1080962876816883733),(690,1026919681288339477),(700,127558852591751),(701,9445818463006959730857),(702,106115221520534),(708,1121523314164293729),(727,2190762707686417882119095995187244),(734,7181320242),(738,1013431426019229760),(739,8117490733721517818004),(742,32039412209133736467742764),(743,101166412406932),(748,13429734148748914294828),(752,16108069005),(753,130307430383788),(757,18777597050402363529304283675741339692),(762,13503521126143398363182),(766,131957436235982),(767,131957436039342),(768,131407076245678),(772,1080924390957080656),(781,3910998008641085620268),(782,106115691282594),(799,1013422079700615318),(800,7583735853),(807,1153027619828400290),(808,50581092057133),(809,6198781630083369041960),(813,62128715710511),(822,1751936540138848260),(823,999903581619536019),(825,1787965337157812228),(826,77380144857964065150337196),(827,8892159398779313856648),(828,1823994134176776196),(829,3318039),(830,1842008532686258180),(831,62129185759300),(832,2028404386586195586886435954900998),(833,3252489),(834,1008890439170834528),(835,1085469776657326242),(836,95669055668379),(841,2875671),(842,106115557081250),(844,3350807),(845,3318043),(846,77380144857964065150599372),(848,62128782958640),(849,490917101146767368),(851,3219749),(857,58337607600939421052092564),(859,12819202210),(861,1787960941393371154),(863,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(866,277330607695589446404865884176),(867,3800484178484821090336),(868,3689691126247949647876),(870,14352044320389790793794),(871,14499618272979467206722),(872,14794766178158820032578),(873,1819512527936544812),(884,3252549),(885,3318085),(886,123152013983796),(888,3252551),(889,3318087),(891,14942340130748496445506),(892,218259904036963),(893,14610298737421724516418),(895,1153027620096901280),(896,9445602261634255175840),(897,262472305868950137102397882384),(900,3318111),(902,77380144655277889709949088),(903,7121298999747529801873),(904,80273342496875),(906,756685010740740136),(907,1026900988382969956),(908,864771401797632064),(910,1080944183911415920),(914,963850593599782998),(917,1035908187637710950),(918,684627416702812184),(919,1008886589873487968),(921,9445818439364506828960),(922,4169455102501000355844),(926,106115020144790),(927,12953395335),(936,127008022667411),(941,1085494518890045575),(942,810728206269186100),(948,77378373745326614956474513),(951,490943490231140372),(953,1153058409375523000),(955,14966202471),(957,8744801651410700206278),(958,486444288650321940),(960,864775251229179968),(961,5839142991),(963,62129319977047),(965,7382769751),(967,13429734143799501226028),(969,6510272532),(971,869296994543485073),(972,815235105438089240),(978,454900949786730537),(989,1013430876867518624),(995,8043748802220791185540),(999,7932820611758193541265),(1005,58337681405932864185581713),(1009,2150098844208105591415721020260358),(1011,1117012568181407864),(1013,8892362091552226476165),(1014,131957436039345),(1015,1116976830361927800),(1018,12885778485),(1019,1080990366486618164),(1021,869296994543542434),(1023,1116972980930379896),(1039,1013429776952729733),(1043,247612793382326094967538335750),(1049,6913007695),(1052,101167217877125),(1053,846777897163497605),(1054,6308945942),(1055,779213455983067284),(1057,112163407962244),(1058,32989308690457),(1060,7584145470),(1061,262471398731841043765072871468),(1062,51682885394454),(1064,846776246486589580),(1065,84122774044758),(1066,123709488226454),(1067,833231906056503320),(1069,262470492037476332793191841836),(1072,60480052568134),(1073,119307280253024),(1074,119305065463832),(1075,1116981226327769152),(1077,12950091770787864870978),(1078,119307280056406),(1079,1153058408301527209),(1082,127558852591785),(1083,127558852731046),(1085,15101255833),(1088,122060287959175),(1090,855768601864618126),(1091,136905372737720),(1092,1643872141999194156),(1096,101166412382343),(1097,968383332164452484),(1098,6936804533563641110676),(1099,972895730905170070),(1101,810732055700734004),(1102,972895727280791687),(1103,3252503),(1106,119307280253014),(1107,1071984270166769833),(1108,855785096015585430),(1110,1044936279962443912),(1111,1013428677844189334),(1112,113260906021007),(1113,4563820564),(1115,131407076188334),(1116,77380144857964063808397509),(1117,127005942423702),(1118,72846340749789059542712456),(1119,12349366422),(1120,77380144857937673180225672),(1121,454896551270359060),(1123,136901613223960),(1124,7969822195093433688197),(1126,13540387581146570522690),(1127,2271904730338006202848682145497134),(1128,144296839291692997547825043323624452308996),(1129,4362559520),(1130,72544293978515964895240328),(1131,454892702644117542),(1132,262473514794756239832709087236),(1134,463926291520200745),(1135,6510272582),(1136,16711663769),(1137,12953395350),(1138,62129185398825),(1139,9445602264932790042685),(1141,123314344738327250707513410),(1142,7583834157),(1146,83015275585544),(1147,508960090515251217),(1148,50581091942420),(1150,6510231572),(1151,136903559774294),(1152,91820294217736),(1154,184665178586136593),(1155,6174548021),(1156,8892402627796626415665),(1158,6174646341),(1160,50581091942425),(1161,864790095776677928),(1164,29140413874201),(1166,50583373783065),(1167,53332152852505),(1169,7584129116),(1170,827469),(1171,7584202829),(1174,130857454854313),(1175,53332488675360),(1176,1121513967375269952),(1177,6174679117),(1178,141303955832982),(1179,2150158270771006118243477641109550),(1180,7674638263316085088398),(1181,72845455256526777146785932),(1182,7121258456349928054824),(1183,10067542163),(1184,136901614051380),(1186,1153058409375269017),(1187,8301863588420205617300),(1188,1121489226686472340),(1189,436884902143983641),(1190,292766963879641105),(1192,9445818464106941358256),(1193,7674638264415596716168),(1194,7584145502),(1196,1013430327178879174),(1197,118761685827731),(1199,60480052568102),(1200,13356171399),(1202,131957435981998),(1203,33551491928950896100589612),(1204,32988905898009),(1205,8486475169635755163801),(1207,62129320009766),(1208,633893310382543030434692341793),(1209,7584145475),(1213,9445746394417134698656),(1214,118209849352345),(1215,77380144799408473029337248),(1216,9445746394416664912032),(1217,9445746396066469306528),(1218,972878685320454277),(1219,7584129084),(1220,12349390871),(1221,7969822190145161576581),(1222,9445854494553160745144),(1224,1153027619828392096),(1226,15503655087),(1227,12752224443),(1228,846777897163235461),(1229,127558852092039),(1231,101165137207431),(1232,127005942268039),(1234,8191210148874247389329),(1235,936845490254913671),(1236,12349464726),(1237,8560329700476370092167),(1239,999900284091367574),(1240,9445602261634188050582),(1241,72846082459336082153635976),(1242,56631627399206),(1244,8855121781692070961176),(1245,1071978770998018193),(1246,508929300297359377),(1247,64986551998826948334813319),(1249,50581897322528),(1250,106115221471382),(1251,1957950),(1252,136903627292807),(1254,508942496047636512),(1256,32039596730626465721270276),(1257,62128917159968),(1259,37387422310420),(1260,2150190453584585897409895756611588),(1261,91812442480676),(1265,10134208599),(1266,6510305342),(1269,3468379737510098706453),(1270,118207835963539),(1271,14429888659),(1272,8560329700476840444040),(1273,3173137230899041058820),(1274,401455),(1275,869298094323663008),(1277,12953518230),(1278,14429987000),(1279,14429986997),(1281,1117025213370474616),(1283,6510305312),(1285,454908646972080165),(1287,508967237542346769),(1288,981897982156210240),(1289,936845490254913669),(1293,70124486732196270763475077),(1294,884833),(1296,15301746755),(1297,6510215200),(1298,876604),(1299,7584129121),(1300,1026926275740835904),(1303,6308732987),(1305,35737349513248),(1306,277330608654923736974124138512),(1311,876636),(1313,292768063391211537),(1314,6174548027),(1315,22542136057861),(1316,59380540940324),(1317,32040260876464610472935428),(1319,463924644199129120),(1321,59380540940356),(1322,14429962406),(1323,876638),(1324,6308765755),(1329,56631627014151),(1330,8892375587506359509128),(1331,6510207008),(1332,6778396717),(1333,14905446628855839596585),(1336,1026940575633997924),(1338,7674714826158011170952),(1340,8892262985418631422092),(1341,12751912999),(1343,2271899778577775274351287710793772),(1345,132506722295983),(1346,15053047628335000698926),(1348,981902380337037398),(1349,7674638256168252850309),(1350,14942340134597927993410),(1351,14610298741271156064322),(1352,1085495069048955046),(1354,8892375602351109079176),(1356,6510329888),(1357,72845455265533976401526924),(1358,1080983771162443888),(1359,1044953874564259973),(1360,1044953874766020741),(1361,8560316189677488537798),(1362,508966138433806377),(1363,7382720599),(1364,8892267488468502978700),(1365,62129320009776),(1366,131957436063918),(1367,1468220762757849127),(1368,33853944789819434383802372),(1369,292766964148019217),(1373,55531511422981),(1374,7248289845),(1376,1121528812863496376),(1377,9445746397715736682656),(1378,1153045214162182304),(1379,1035950524204638342),(1380,62129789771824),(1383,756689958543065128),(1384,77380144830940816776732848),(1386,122060287959193),(1389,118761685827737),(1390,508960090381090833),(1391,7969822190145161461895),(1392,7969822190145161560199),(1395,756688860038086696),(1396,1121527164670107745),(1397,6789122479188201316485),(1401,50583038238745),(1402,7584071759),(1403,9445818463007429894320),(1405,9445818456959444779168),(1406,9445818456959444770976),(1407,6376087572),(1408,663629),(1409,1116968032187777040),(1410,10847149439983603220486),(1411,62129185497141),(1412,75263934305763913476087968),(1414,140754200232105),(1415,9445818456959444811991),(1416,7248584771),(1417,1116976830227726456),(1418,6510272579),(1419,794684),(1420,9150242661430939549736),(1422,972878685320454279),(1423,7969714099905612644485),(1424,7969822195093433688214),(1425,9187451432340009697428),(1427,8301863588420205617302),(1428,14647165178680061501444),(1429,972861642219094161),(1430,1319612968828518444),(1432,8301863579623441465480),(1433,9445746397716005126337),(1434,7969822190145161576583),(1435,6789163015433339715732),(1437,15101255815),(1438,981897982155882520),(1439,8302034753247350726816),(1441,9445818456959444811936),(1442,9445818464107210006736),(1443,8302025743848535875744),(1446,106115020226720),(1448,1013431976714764496),(1449,1013431976446263501),(1450,9445746397715736690893),(1452,8892253978219376681096),(1453,1062977070777794597),(1454,120411020517526),(1460,6789194545579406041221),(1461,8560262142083107987609),(1462,6174449709),(1463,6789122479188201341073),(1466,6510272534),(1467,454892702778163205),(1470,16711360575),(1471,9445746396616225063105),(1472,1810492),(1473,8560118005452407775367),(1479,123709958054038),(1480,6510329936),(1481,106114214838422),(1482,486444288650321945),(1486,130857387729111),(1488,130857387729065),(1489,8412679160296561352741),(1490,32038674249289998237229062),(1491,1008926177124515936),(1493,122060287959187),(1494,8560118009301034123397),(1495,99517547618454),(1496,7584186447),(1499,136901949726870),(1501,1153058409308422328),(1505,6510272574),(1508,262474119257666047147430658054),(1509,7969822190145161576595),(1510,7969822190145161552008),(1511,990895282853200005),(1513,454914143456403476),(1514,436899746758729745),(1515,29138736037896),(1516,14899929241),(1517,884827),(1518,6510092341),(1522,1810621),(1525,123709555400851),(1526,14899937495),(1527,1843415),(1529,14899929286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0640c86370f7d 0x93e28d8005049e 0x502181c4e510dd 0x11219fc1b309d2) (w 0x6840a543438bc2 0xc8c1bb817c86af 0x149c3f3850f1352 0x7641ab812b0a5a)) (q (w 0x1db20bec1290342 0x2a640c78195166e 0x5f440c81d90256 0x1412780d70252) (w 0x35c12441d98c6e 0x92600281d90f96 0x63c0ca89490ead 0x13121abc0d71532))) (q (q (w 0x49e254883d024e 0x93c12483570f7d 0x76600281d90f96 0x92624983d70819) (w 0x18dc06b88670295 0x15f20a5c5130a36 0xdec18a81e313c6 0x18dc0a580d70fbe)) (q (w 0x1984005414b8252 0x146c3df824f833e 0xde60d8894886af 0xa5c1cfc2710a31) (w 0x93c09387be8743 0x35c1ab83790eae 0x4a40a587cb0f6e 0x24ba093c00503b2)))) (q (q (q (w 0x52e0ca81298a0e 0x173c3b6817d1032 0x4ac192417d800a 0x3b407a87ff0416) (w 0x5f631b800502fa 0x141bd883b0255 0x3b444887fe83b3 0xdec41d81d90d66)) (q (w 0x5f431b80050fbe 0x7662dc823a82fb 0xd6c1c0827b04ea 0x9ee00287cb063a) (w 0x8141abcb750f7d 0xc840fe820d0f86 0x1f2c31a87c104f6 0x5f407c8399000a))) (q (q (w 0x7760ee8356840b 0x772006c5b90019 0x320eec17d01f2 0x33c08680f7007e) (w 0x5f400287cb03ba 0x1f244cb8686801b 0x1dd431a87c112de 0x90c00287cb0f86)) (q (w 0x1d7401a803f0b72 0x7f4105820d063a 0x8140ee80cf001a 0x36002817d0f96) (w 0x8bc3e1403f864a 0x8162758b2083bb 0x52c54c8757031e 0x77444387bf0a36))))) (q (q (q (q (w 0x143e586350f82 0xfc106800d03fa 0x23f43df400d82fa 0x1edc3ba84a9049e) (w 0x49c0be87cb001a 0xcac3e5400d800a 0x36002800d0672 0xbea01fc0910ced)) (q (w 0x49e1bd883b112a 0x1ffa0a5c50d0fcd 0x6240c6814d0152 0x5f6076893e8153) (w 0x1f9a0eec4a50ab5 0x1974322422f8a5a 0x41438b424f8b6a 0x3c41bb831484f7))) (q (q (w 0xc764fa837c85f7 0xeba1abc3df0995 0x143c00f43818ba2 0x116438143af8a1a) (w 0x16121d9c6110c16 0xf7c29943e587c2 0x10b60dc800a883b 0x15ca0a5c50f0295)) (q (w 0x7fa226c5db07aa 0x15ba0ffc50d075e 0x12a431984bb060a 0x2c6222ec55d060b) (w 0xf7406183fd0116 0x85c26084c903ae 0x2af2061c76d0ffa 0x23aa1fec30f0ad2)))) (q (q (q (w 0xf341e8883d0186 0x241c25e850308ba 0x1ff4254876d01c6 0x1fba061c00d000a) (w 0x55c10381470082 0x30c4318093034e 0x2342061c535000a 0xc14006420791d6)) (q (w 0x140c10343058aba 0x1db448380fd0352 0xf341e883cf02ae 0x3425480c3060a) (w 0xf2a061c0050ffa 0x55c0a38bcd0082 0x218c04981a7041e 0xff44eb41578a6a))) (q (q (w 0x55c103c76d01c6 0x20ac0fd836b0f3a 0x208c00682ff0186 0x55e2db80c3800a) (w 0x81a107c3870585 0x341b58005066e 0x144118157040f 0x23243f7814482af)) (q (w 0x14d443180930366 0xe640ab86668587 0x2b84082871c82af 0x2b7a182c4e9067e) (w 0xc14074871d00f6 0xc16274819b1192 0xc121e7c2b706f9 0xc16006836b130e)))))) (q (q (q (q (q (w 0xdac4eb8569061d 0xbfc2af864b001a 0xff6006836b0cba 0xc141fe8b070019) (w 0x9b2182c3390cba 0x8341fec875132a 0xd5e2908356894f 0x9ea182c30502ad)) (q (w 0x6cc464833f15c2 0xbfc06b856509d2 0x104422983f689f3 0x1c5c011808b11b2) (w 0xf343f48117023a 0x206c115893513ae 0x13042dc84e5094e 0x140c285865d1042))) (q (q (w 0x3427c836b120e 0x1466115893489f3 0x55c182833909f1 0x90c30c857282af) (w 0x16b404581ed07b2 0x13e60c8874e860b 0x14ce15682eb0752 0xa2c0f384031179)) (q (w 0x16b42a489af018a 0x22ec1fb45638342 0xf5454a840b00fe 0x154c293852d0fce) (w 0x127c182812b0ac6 0x16b448384fd0342 0xe6400684c10cce 0xc16002879d02ae)))) (q (q (q (w 0x16c40f683d90ae5 0x22c0f6823c8ac7 0x1db418d812b0a66 0x1ffa2b7c5b1066e) (w 0xc5e10583170cde 0x15c616982df0189 0x8f420182cf1631 0x15c42d88217062e)) (q (w 0x82406242cf8f3a 0x22c1ec823d0516 0x1e742b885b1059e 0xb3e0a687fe847b) (w 0x79c35b80a90189 0x1e742a4823d03da 0x8cc54a40a98342 0x14b43f383d5089a))) (q (q (w 0x15bc05485530a4e 0xe64333849f0342 0x124c3f340a98b62 0x241c27e80a8847b) (w 0x141b58157060a 0xd0c2b140a9801a 0x275a182c1ed07b2 0x1adc5db43178062)) (q (w 0x130e261857e8687 0x2a6054863502ad 0x55e05483990cd1 0x2194049819b0289) (w 0xdac58b834b024a 0x4340ab800d000a 0x187c05882428adf 0xf3426483dd081e))))) (q (q (q (q (w 0x16d40f889d70116 0xdac1cc84a90cd6 0x55c19c800d0152 0x259c4af40b181f2) (w 0xc8c0fe86b704ca 0x157431982f7064a 0x1e243f288bb1022 0x12a405884c98672)) (q (w 0x55c48385030a16 0x1454407800d0152 0x15bc00680a905fe 0x2a45ee800c8153) (w 0x2c60cd82048153 0x2a2102c9610795 0x1c62054c1570c6a 0x1a541da415781d2))) (q (q (w 0xd0e1a188a905b6 0x150e2a1817702cd 0x183a0abc1570281 0xd84325456f855a) (w 0x192427e85430ae3 0x1e7418288230b96 0xc16095808b106a 0xb6c1d682fd02d1)) (q (w 0xed410486948aef 0x11ac206458796d2 0x153c2a6814b0316 0xeb42bb82fd0a8e) (w 0x10401d858705b6 0xe44095808b060a 0x1f7c43386630f3a 0xfda020c0a9000a)))) (q (q (q (w 0xf3420a8411090e 0x1f5425387d708ba 0x45c38c86350116 0x13942dc84c1023a) (w 0xc16285884a85fb 0x104330865d05f9 0x1f7a020c0a9001a 0x10419c80050662)) (q (w 0x8245d640418152 0x15da17ec3ad0d2a 0xbf42a183b50076 0x1e24324819f09fa) (w 0x203a17ec1f10722 0xbf42e485cb0ac6 0x197c40b85b903e2 0x10440c87d3068e))) (q (q (w 0x22c2020c0a9000a 0x6240c282e70a5a 0x22a434a81eb076a 0xcc40dc83911726) (w 0xeb62b384ba85fb 0x143ce82fd0fbd 0x1176115831e85fb 0x197433085190fb9)) (q (w 0x198419c88bb0fae 0xd0a17ec0a905fa 0x67c1a1c3470722 0xbf440c87890fa6) (w 0x10605480050082 0x2dd217ec2e71425 0x12e2235c04101f2 0x6c42548b3701ae))))))) (q (q (q (q (q (q (w 0x85c42b876d0a0e 0x1405487df0082 0x104006891f08d6 0x129e44485d888d7) (w 0x1d645ba80f90161 0x2bcc10b800510ae 0x141c235800d0952 0xd0a054c0410152)) (q (w 0x43432f879b034a 0x1cc2058c65f0ed6 0x63c23a848105fa 0x1cb428d853f1722) (w 0x141c39f810d022e 0x12e406b837885fb 0x141c23580a90952 0x25543b243438082))) (q (q (w 0xbf428d83431176 0x11ac05483470162 0x64c56e40a98082 0x10448f80a88163) (w 0x3bc3f74041801a 0xcdc16188188153 0x2f74002876d000a 0xb0e00680050fbe)) (q (w 0x13e217ec2cb0751 0x4ac09785331516 0x30a0c0c0f90302 0x30e2db8561040e) (w 0x1adc1188229063d 0x11342ed828b15ee 0x604061882307aa 0x2d0c293852d0fce)))) (q (q (q (w 0x6843ce85b7093e 0xdac071890709fa 0x2af2061c005001a 0x208c2b181818b92) (w 0x14006812b160e 0x9641cb8326840f 0xf943394229841a 0xd5c193850503fa)) (q (w 0x8a441585e70456 0xc3c185831705f2 0x241c071836b0ffa 0x144118835001a) (w 0x18bc26189548463 0x8a441585e70616 0x34071836b0462 0x2c1c0028823106a))) (q (q (w 0x140618835040e 0xb0c0208819001a 0x1f7c5ee80050fbe 0x193a061c005001a) (w 0xe6410b88570f3a 0x8a600282e9040f 0x6ec59380a9128d 0xe6410b88571032)) (q (w 0x12045c840a98eda 0x146c10382e70e9e 0x10411488350152 0x10b2054c0c3000a) (w 0x104002879d0662 0x1e4c40c40c38186 0x3405480e30186 0xce418140a9800a))))) (q (q (q (q (w 0x2bea061c0a90082 0x2f74432420789ca 0x104006800510de 0x1d62114c0a90672) (w 0x2a419c822906ba 0x35442642298082 0x3e40f8802303ae 0x241c17c85030992)) (q (w 0x38c25484bd0c66 0x15740068bdd0fca 0x79435b40d58152 0x1e2419c88bb03e2) (w 0x21d419083ff088a 0x21bc06a8811041a 0x2a419c80410b72 0x2f74407800d17ba))) (q (q (w 0x3560548635001a 0x12a40ebc8fd0fa5 0x3411480e301aa 0xd2c1ae40c38186) (w 0x14432886e81ab 0x2a406183470082 0x8c62f2878a8453 0x16e406a876515d2)) (q (w 0x19d420388c08517 0x158417482310c52 0xd1c114886f0b72 0xb0e05480410186) (w 0x35416187870ed5 0x2a402082290516 0x7240e5823a8453 0x21d41ff82408517)))) (q (q (q (w 0x67c00542c3841a 0x10418183470f12 0x2e05480c3068e 0x12a411480e311fa) (w 0x247c00540c3801a 0x18d406a87628017 0x2c06180a90082 0x29c05f400b801a)) (q (w 0x2a659681de8083 0x30e36086d30cb5 0xc3a114c9551055 0x22ea1a1c9d7104e) (w 0xab411343578672 0x26143c08156844f 0x64c4824157963a 0x71e0c981c686bb))) (q (q (w 0xb8a1bcc2f91231 0x69437f43e5932e 0x101e03e87fe87ff 0x10b645687fb0481) (w 0x6960d2810d1361 0xa72136c26d0b21 0x9f214ec41905f2 0xb644a944458722)) (q (w 0x12f6293801488d7 0x259a203c089080d 0x130e32c8655070a 0x156a264c6b70319) (w 0x4340a244f98342 0x1bc0c881348a33 0x150e17c830a8a67 0x4ca2a3ca470cf1)))))) (q (q (q (q (q (w 0x1adc470454f80d2 0x15de2f485ea8acf 0xa9a2c3c39d0a7d 0xcac45d42a789b2) (w 0x11362d5844c8b87 0x81a2e7c3371705 0xf144e842078cba 0x11ee1e1847a878b)) (q (w 0x2362027c1b9009d 0xf0c5e443c18782 0x49e19e81268787 0xe02161c5a70585) (w 0x17042bb43818b7e 0x7ae0cf81ea8aef 0x2b12093c19f024d 0x17ec31445dd834e))) (q (q (w 0x1a140a045e18912 0x17ae0cd810d163a 0x11ea117c527045d 0x31223dc5ed0bce) (w 0x52309c6b7134a 0xc3230bc493090e 0x20409f461983a6 0x187e0d085568103)) (q (w 0x2d1a247c48f0aad 0x6440974623890e 0x19ae15482588cb7 0xe92337c0fb025d) (w 0x1b4c1d346718da6 0x22fc096467594d6 0x5d440f80ba8cef 0x29c0c6417582a2)))) (q (q (q (w 0xa6c13146878a5a 0x1a361e588748d17 0x5d2335c66b1741 0x13ca0bac0950342) (w 0xc2a347c51f095e 0x17942ca469785ee 0x1aa6265865507ba 0xc8217ec19105f9)) (q (w 0x3f42a746ab8722 0x1abe0a9801e8a9f 0x12be28f84af098d 0x1ace16382cb0e6d) (w 0x1ad619b81071175 0x2a1235cc0a30175 0x85418f46bd8d86 0xae01581de8d97))) (q (q (w 0xabe1c382af074d 0xc3a36ac2d904c5 0xccc0d246d981ae 0x1b6e08689c4834b) (w 0x67450989a70e29 0x17a41ef88608dbf 0x195414b85f487bf 0x131c02883c28bd3)) (q (w 0x179c55343c3898a 0x16fc2e08608898b 0x37c06c867c898f 0x10624580408beb) (w 0x10b6216838b0641 0x18261c385f30cad 0x102a371c1ad0f41 0xc9a02cc41500b2))))) (q (q (q (q (w 0xf8426546e5823a 0x6dc0de43e181fa 0x132e10986e4837b 0x28fa0e0c1150381) (w 0x138c26a46e58a0e 0x1bf609088548dcf 0x2cca37fc5f70b19 0x48426847038cc6)) (q (w 0x1c1e26c8bec8e0b 0x1c8e403852b100e 0x1b9639186e51025 0x484391c33513f5) (w 0x1cfe2d1858c8e4f 0x108c24a860104e5 0x454193427384a6 0x39e33180e68e97))) (q (q (w 0xd0a3d8c3311151 0x22fa1a1c63105f2 0xec05047f18242 0x2b0a01dc16902ce) (w 0xd7a050c4d90a52 0x2a7400383c90f8e 0x136400d801f002a 0x48c08d83c8800f)) (q (w 0x128c17280c08fe7 0x22408280209013 0x51c0a08ae1011e 0x2056199804e828f) (w 0x12e402480290789 0x207e0978135097e 0x4cc025804d0b05 0xadc51a404b94c6)))) (q (q (q (w 0x143e842b5856a 0x7960f28238856f 0x6e4412c695076d 0x20be0c8894c904f) (w 0x39a41bc5130ca9 0x6042b940e7835a 0x6061b5830f039a 0x8fc2e780870d19)) (q (w 0x173e35a8337041a 0x1e141f681cb0b21 0x20ee28684328d1b 0x1652420c5b31289) (w 0x43445f48478396 0x212e3a9879d0676 0x25f2426c32d12f9 0x143c41d484f866e))) (q (q (w 0xe0c08683269077 0x2166435852290af 0x215e32b81cb10ad 0x215a42ec11509a1) (w 0xfb442348578bca 0x217e0028784908f 0x215e42b8791108e 0x1dc2431c0051095)) (q (w 0x21a618781d5109e 0x1c943a9884d0ee9 0x6400e801310c6 0x160c1ee84b0909b) (w 0x18bc3c682190b56 0x35c1858869061e 0x8438e87cf0946 0xe8c0c782c5058e)))))))) (q (q (q (q (q (q (q (w 0xe0c08a836b074a 0x213c38a81cb0e96 0x1c6400e80190026 0x74009872510ae) (w 0x143c59f42198032 0x116e22d885a8963 0x212c43182191099 0x12b425c42198ea6)) (q (w 0x21023a5c0dd0b07 0x1b6a3e7c3490cbe 0x8643a981cb0666 0x1d4e54686d28db7) (w 0x212e1c181cb14a9 0x15fa426c33312f9 0x22427c581155e 0xcac3b84857800a))) (q (q (w 0xd8418a80050012 0x35c0e48775130e 0x4c3ff85610db6 0x1b6c0718019003a) (w 0x21a6280864890c7 0x1e3407186390ee9 0x1a82431c6db10c6 0x1ba438a853d057e)) (q (w 0xf041e985b108ee 0x12ac1e680310ae6 0x72447c84b9097e 0x172432683670f2a) (w 0x1d7428386490ba2 0x4c431878d0c72 0x1dd223bc019003a 0x158438a877d10ae)))) (q (q (q (w 0x218c23b85cb0db6 0x6400e80130ffe 0xcac22e872a88ef 0x64009801d0b86) (w 0xe0c108445d8396 0x3e422e83270eba 0x1b6c0e58195025e 0x6400e801310c6)) (q (w 0xcc411c421188ee 0x72c0e4802105ce 0x11dc00c801d0026 0x8e603282110ef2) (w 0x4ba007c0f9001d 0x1de400782390326 0x218c36d84770422 0x218c36d800f0262))) (q (q (w 0x3e108877908ee 0x8fc145809105e9 0x96c0e581c904aa 0x3c19a84448423) (w 0x8fe31b87748473 0xce4108428b86d6 0xa2c4e687710b72 0x74301800f0e32)) (q (w 0x1c640ca80190026 0x64009801d0472 0xd1c181400f8db6 0x5fc38a42118cc2) (w 0x19142d1872b0422 0x1e242728661066a 0x64009801d001e 0x4c00e8717047e))))) (q (q (q (q (w 0x6b44bd417f8032 0x5fe31a817e8473 0x96c0e5860304d9 0x7643b8423f8b46) (w 0xcbc55582ad058e 0x5fc38c81cb0392 0x4c00e823f0e56 0x2c1c38c41d98032)) (q (w 0x64009801d02fe 0x4c00e81d90eba 0x18d43c6417f8032 0x17fc423417f82fe) (w 0x19220ecc6fd04b6 0x12c4219423f8b92 0x1e42145c1a10c46 0x1c2c291895503b2))) (q (q (w 0x19242818bb10d9e 0x13043ca877f0c06 0x4c38b89250b96 0x3c3c48019003a) (w 0x5fc3ff885f0c72 0x3e00c801d0026 0x5fc0ecc0050ffd 0xbd600c801d0026)) (q (w 0x72c0f0c12103c1 0x4c17a87250607 0x1caa22ec019003a 0x212c1a6866b1092) (w 0x1e3409088bf064e 0x4940e5836b130e 0x180c17a87250e32 0x117410c800f0eba)))) (q (q (q (w 0x6400e801302fe 0x5fe0908612801f 0xbd600783cb17e5 0x117626e810f115d) (w 0x2e9c0ca84e11679 0x48426b84d50a56 0x109421483cb085e 0x144c5f94477801e)) (q (w 0x19ae00783cb0b87 0x135c2958a99174d 0xf2c217866b0242 0x11dc00784250852) (w 0x3c1e584d488ef 0x19e2374c4e1021e 0x17fa06dc0db01c2 0x1dfe2c8858d054a))) (q (q (w 0xbdc15f806907f1 0x5bc46b822305f2 0x27fc3ae43f983aa 0x109421784771422) (w 0xfe23c8c00f0852 0xefc388879101c6 0x166438b86e90e5a 0x3c1e584290efe)) (q (w 0x83438a81fd0c06 0x10142048a7487f3 0x102409084d48813 0x1c540ea89bd0042) (w 0x109421784771422 0xaac3f686e90e5a 0x1c5c1fc85950bfe 0xf2c214877f0b32)))))) (q (q (q (q (q (w 0x22a2155c603001e 0x284415583310242 0xe0c212842f08ee 0xf2c1fc85950bfe) (w 0xaae301800f0852 0xaac3ae83290641 0x10a423b8a1107f2 0xe0c0078425085e)) (q (w 0x1bec378884e8557 0x1cac3bb82f487f3 0x19ac32c42ab8556 0x18d40ec42ab8556) (w 0x109421482ab1512 0x1c5a17ac00f085e 0x1df217ac2f511ca 0x1454444098b96))) (q (q (w 0x1c54388800a88ef 0x10bc1558a8905ea 0xbd60078429084a 0xaac544863703b1) (w 0x3c21784250852 0x2bd20ecc2f50eba 0x3c459842ab8d42 0x1ec043872485eb)) (q (w 0x157421886c680f7 0x19ae03c86b8810f 0x1b1e2d183e91545 0x1bfa043c08710b5) (w 0xb5434a46e987e6 0x9c413583a88dff 0x33c06981628f23 0x1e5629284d281a7)))) (q (q (q (w 0xcf619e82e90475 0x23521afc3ed06bd 0xf642b184150926 0x141c58085448ac7) (w 0x42608484d48fdb 0x1f1e3e383e70029 0x1dfc21184650d8d 0x110c100473f8e7e)) (q (w 0x1962423c4f508c6 0x15c41de484b96fa 0xef62e58aab055a 0x126624c848d03fd) (w 0x262a2b8c0ef163d 0x43427489410366 0x218e33083bc90af 0xcfc0748b1d0eb9))) (q (q (w 0x49446384e90366 0xc1242bc8571136 0x14ac3de486b8bda 0x21c6074833e90df) (w 0x21ce3788a8f12a9 0xfe64e98a4f07f1 0xfb42d186fd0efd 0x21e6550875c90eb)) (q (w 0x18fa43ac60310e9 0xe0c09084d10962 0x1f0c26d88490342 0x21fe19a888690fb) (w 0x6b458486430779 0x2554289892309fa 0x18d43e086610f92 0x2a9243fc87f0f86))))) (q (q (q (q (w 0x2e042ab48838b96 0x222e2f286549113 0x1f2a446c6950771 0x197c4c6488f866a) (w 0x22562898bec9123 0x1f2a44cc7270f95 0x162439f489b8e46 0xdd44aa863d0f86)) (q (w 0xd7439c86350642 0x226c07c810d0eae 0x1f2c44787750722 0x22643de851b0c06) (w 0xd7456087c886bb 0x213a1aec88f0f96 0x289c3e0437590e6 0x191231ec7cb0c6a))) (q (q (w 0x18f43e4865f0b6a 0x1f2c447835d0f3e 0x1c3416b869486bb 0x137c5e187bc8c7b) (w 0xc8a386c35d0f96 0x146c386838313c6 0x1f2c44784df0f7a 0x1394056435d86ba)) (q (w 0x1efc43f80ad8cc2 0x1da21aec7cb06ba 0x2eea37fc7010dfe 0x343cf470d89ca) (w 0x1c36330870c8ed3 0x14f2439c49515a1 0x1c7c3668a8d08f2 0x1ef223cc5d90e36)))) (q (q (q (w 0x138442e471f800a 0x21fe0c9875710bb 0x223e090819f0311 0x226624382a70401) (w 0xfb426784050efd 0x2264288842b108e 0x101622180050f7a 0x6542a244998932)) (q (w 0x21fc2a2489b8f6e 0x11d425183ed0e72 0x1efc202884709fa 0x7143de44058932) (w 0x13f423a8405038b 0x2f62202c4990f7e 0xe0c4474499908e 0x122c10084f71092))) (q (q (w 0x11d444d80b10e72 0x1d5c221884709fa 0x10143e187c90932 0x1efc24381fe880b) (w 0x1efa0ffc443080a 0x128c24f873917aa 0x11d424c875703fe 0x8020ffc71f09fa)) (q (w 0x1efc2868443090e 0x7fc26f87ca880b 0x1ef224cc84717da 0x11d40ca84990a82) (w 0xd743db840509fa 0x138c56a449983fe 0x11d424c8757038a 0x1f2c202884709fa))))))) (q (q (q (q (q (q (w 0x16dc5b541c583fe 0x14bc298820083ff 0xbe01783c0880b 0x164224cc10f1655) (w 0x17fc1f68599054a 0x136445744f78bfa 0xfe650383f88a83 0xf5c04ec09d08a1)) (q (w 0x98c1ca8a548b23 0x8543ba82d905ca 0x165c37442d985b2 0x17a62f486588b2f) (w 0x5fa2fec0750d71 0xe8432a417f833a 0x196432683510c92 0x15640e285548743))) (q (q (w 0x1ba60ca83a0838b 0x1e3a423c11b0649 0x27b2123c247145e 0x1ba429f415582aa) (w 0x216c1b683888dd3 0x196432a8297145e 0x802370c6f70dc2 0x2f23c7c5250a52)) (q (w 0x29a4043487f8146 0xd6c13a868a810f 0x125e24b866a84eb 0x6743cb838d0905) (w 0xc9c45881848907 0xfc42bc468b829e 0x1c760ec871c87e3 0x1e6a1fac3f50af1)))) (q (q (q (w 0x3d4022400f801e 0x15e607a871c808b 0x15e23cdc1231341 0x1c7c3e5457981da) (w 0xf601e84508e3f 0x13ce255850309e5 0x181c22f84ef119d 0xe8c32c8657051e)) (q (w 0x193455e8441144a 0x167c208428f86d6 0xe8e1e583c90e3a 0xe7a303c4950829) (w 0x1104466439f86a2 0x13bc326864b0612 0x195c32c845f0c9a 0x196414b86548613))) (q (q (w 0x1f2e0a7818a8883 0xffa1c7c38f0f61 0x139c2ee43ff8666 0x6ae0d586868bbb) (w 0x21ca343c1150dcd 0x13641af46e78b56 0x1ec61c8888e86bf 0xe7a439c4931131)) (q (w 0x170435e439f8b7e 0x184e0ce86128d7b 0x1b1a003c433000d 0x93415a46c78846) (w 0xad60458562849b 0x1b82126c24d0581 0xb436042c194ae 0x176c01e844c8ac7))))) (q (q (q (q (w 0x198c0dd82bc807b 0x12e451f802e857b 0x295c1e1402f896e 0x139c0cd85528dc3) (w 0x1434293861e911f 0x22661b68ab28c3f 0x11ca44dc8b90d39 0x5438e4473891a)) (q (w 0x22860a8814d091b 0x5c62de81710c65 0x1ca4210851f0bd1 0xa9c1ea80068b7b) (w 0x180c2ba835f0b2e 0xd7e1e58ada800f 0x11420eec65d03b9 0x1af204fc09f0bbe))) (q (q (w 0x259c14b860508b2 0x165e32c86550a7a 0x125a2f4c59910ed 0x25c0b444978132) (w 0xe4e1c9861d0d2a 0x181603680e10261 0x2162394c4a51535 0x115c32a48a395fe)) (q (w 0xa5c2c2445988b2 0x111c55148a98522 0x3e439148ab8816 0x22b62928bec8e47) (w 0x1f1a45ac3cd11b9 0x54427d48b98962 0x1266270849889f7 0x5a40c384f50a21)))) (q (q (q (w 0x22f60458a1a9177 0xfda0f6c1ed0485 0x138459a42438b3e 0xfac20948c18226) (w 0x10b6106842c87d7 0xe2c30e87fb03c9 0x153c06d867483cb 0x6543dc87c51386)) (q (w 0x1ef452284a90972 0xa1422785e28717 0x146c28083a0850b 0x113e28d84408743) (w 0x2ec4491837d0609 0x1ee43e288ed059a 0xe2a1bec2c70b96 0x654511438b8a0e))) (q (q (w 0x6e443982f08a9f 0x1c7c27e85070f7e 0x172c324835d0c76 0xdf61be87b70f86) (w 0xdf233ac4c10e3d 0xe2c3df437d9106 0xd743db84df09ca 0x1f1400647fb8c76)) (q (w 0xdf431a87c09107 0x712462c8830f3e 0x8d42bd41c58342 0x1b5617286d4846b) (w 0x802463c1a11301 0x68430f88c7158a 0x220c3cf87fb093e 0x1d5c46287c90cba)))))) (q (q (q (q (q (w 0x1e3c0e2420190ae 0x8043de84db0cba 0x112c11a8a94838b 0x8044374235888e) (w 0x8043de84db16aa 0x71624f81c50cba 0x8043de852b10f9 0x24b23c7c1c50f92)) (q (w 0x21d43c747fb8b4a 0x8043de81c50f92 0x8060ca8a98838b 0x1e3e0e285070f7d) (w 0x1a1c42bc2010ead 0xd743db81c50f7e 0x1efa437c5130c76 0xd743db81c510ae))) (q (q (w 0x1efa42bc5130c76 0x714289878f0a7e 0xfbc047821e8f1f 0x1e3c0cb8739043f) (w 0x18ec1ae87b70eea 0x21bc26681c50f7e 0x14423c7cbed10ae 0x1eda288c4230856)) (q (w 0x1e3c31d835d0716 0x1ef242bc1c50f7e 0x215c3cf878f001a 0x12a425b400d8f8a) (w 0x212c3ab44b78a0e 0x7143df851b001a 0x2f6a006c78f0f7a 0x176639084210bb2)))) (q (q (q (w 0x13ac3ab838b0ed1 0x7143df835d0f6e 0x3426f87bd0c76 0x1e44325400d8f8a) (w 0xd7604b893a838b 0x21621c5c00d0ce9 0x248c5ed86550a0e 0x17942e589271762)) (q (w 0x70c2d388a70f82 0x1ef43dc87c507da 0x229a0e1c38b0f92 0x135a33ac5a107da) (w 0x179409083ed106e 0xe2c3de81c30cea 0x17a62f487c08387 0x162c2e1c5c30ca9))) (q (q (w 0x2fca2c5c5e50bd2 0x162c3de45e988da 0x1ef43e08b9d0716 0x256c43c458b8716) (w 0x1ba233ac4d910e6 0x84c33a87bf0a0e 0x144c32a85e50b26 0x1f243e2859f17e6)) (q (w 0x162c3de83ed06fa 0x70e1c581c30f3e 0x1c7c0e181c10ead 0x29ec2c241c3801a) (w 0x180c3fb87c3021a 0x1ddc3e142138386 0x217438f437d8386 0x84a1bec37d001a))))) (q (q (q (q (w 0xdf41ee88490706 0x1c7a109c1c30f86 0x1c7c270800d15aa 0x3bc040437d801a) (w 0x1d7410f81088103 0x2060cd87750102 0xb62084c1971531 0x1b2a10fc1c305d6)) (q (w 0x3040c1813b011a 0x17f4040821f017a 0x1ce424e80991552 0x10143df819b0212) (w 0x1c7c1be85130a56 0x1f24086800d0386 0x29fc32440818426 0x281c41987ed1386))) (q (q (w 0x1c7a046c1950a0e 0x4263df800d171e 0x42209dc4d909a1 0x1c7c09087bf0a56) (w 0x20cc0434109801a 0x281c046892511a6 0x1f144a58087832a 0x1f0c08486030f72)) (q (w 0x23604087570386 0x1f0c3dc87c5010d 0x1d5c08486030386 0xdb43a940878102) (w 0x1f1404383a91532 0x1d5c08481950f72 0x6543f6808d0102 0x20604087570212)))) (q (q (q (w 0x134c54684d90f7d 0x144c47689270da6 0x4843fb89551092 0x1f1404087c90e3e) (w 0x340e187c30f72 0x21e3fb878a8103 0x23628489330a79 0x84e040819f0f6d)) (q (w 0x23432683a10581 0x2043dc87c508b2 0x87e283851b0a7a 0x192432685f3073d) (w 0x70c3e186550cb2 0x1d7216cc0810a0e 0xbb425180a31426 0xdf60c98739029a))) (q (q (w 0xd4c319804b0789 0x157455d884f12ce 0x28d454784790de2 0x1474324864d04e2) (w 0x288c58085070a2e 0x6345ec875706fa 0x48416c85130312 0x1f143e4821f0f7a)) (q (w 0xe440e187c30f72 0x87e10980810f6e 0x179c017862d07f1 0x274c22b85171246) (w 0x1ee43e285071446 0x255410f81c30f86 0x180c0e187c3010e 0x21c3de42d9843e))))))))) (q (q (q (q (q (q (q (q (w 0x87c30181c30242 0xee429d856e86a7 0x14d433289550bce 0x84c04087b70722) (w 0x1f0c006821f0c06 0x1dd405286950386 0x64c39c80810f6e 0x1ddc0c6400d85b2)) (q (w 0x70c3e18353001a 0x84c04087b70722 0x138444a400d843e 0x1d5c04389550f7a) (w 0x1f0c10f8603001a 0x22c0f6400d8386 0x3600681088103 0x2432043c4d91171))) (q (q (w 0x56c5544109887a 0x56e052819d0316 0x1ada0e1c10b04f5 0x47438b41ed8f1a) (w 0x149c2968a708427 0x14c42978a70843f 0xdec09381f684f7 0x1e3406b85650652)) (q (w 0x87c3c9880e824f 0x49c04c827b1006 0x49e04b8095024a 0x144c09382010fa9) (w 0x49e04c821f101e 0x200c0fbc0051045 0x9ec04b878d0ace 0x49e09387630132)))) (q (q (q (w 0x1c5c0a98161132d 0x2940518a7104c6 0x26404b878d014e 0x84a0a9c127012a) (w 0x54c0c5818d029a 0x1adc0938095033a 0x1f52093c78d012e 0xebc4078bdd0722)) (q (w 0x29fa0a9c0ed001a 0x195c22f885b005a 0x54c35741618cb2 0x11420a9c183014e) (w 0x30413182830806 0x5a42a9827506b6 0x7e2109c3af0936 0x112c06082870122))) (q (q (w 0xe4c34a87970886 0x2f743ea861d071a 0x34093819d0f1a 0x54c109880f03f3) (w 0x49c0ce878d01da 0x60c05280a7029a 0x58c5f2816482a7 0x534093819d02a6)) (q (w 0x110c2318a7082a7 0x59413a84f5017a 0x22ea109c78d02c6 0x6740c38127043e) (w 0x2f414d81f88507 0xa0c2878443101e 0x49c0c3821302be 0x126c10f415f833a))))) (q (q (q (q (w 0x2f403280ff101e 0xe4c13a87d50172 0x3b43b1815f02d2 0x61c10980d701d2) (w 0x49c0ce878d02a6 0x1b8207fc117029a 0x8542ba84a90f06 0x140c19383230672)) (q (w 0x10d400289071046 0x203c295821f1006 0x2941bb800d17ba 0x45c0c481850a26) (w 0x53400b819d0f1a 0x110c538415381fe 0x33c231816509ea 0xb540c58185017a))) (q (q (w 0x54c3ea8695014a 0x534093819d0f1a 0x116429e40bd81fe 0x1994324860314fe) (w 0xdbc25c84ab066a 0x20741da83b90c9a 0x29c421a85130fd2 0x33e4078bdd0faa)) (q (w 0xdbc3f485970c91 0xd3c25c84ab0c9a 0x2f743ea80cf0f2e 0x29c41d78435101e) (w 0x3406b8513014e 0x6240c284fd09ea 0x34c0b4885102c6 0x1e340a680ff017a)))) (q (q (q (w 0x125a05ec127033a 0x2f438b80cf833a 0x39406e847a81a7 0x200c3c588df11fa) (w 0x34c10f827b101e 0x11e05e8717008e 0xb940a781ed0309 0x70c03a80b90daa)) (q (w 0x28c093819d0f1a 0x12e2069c0bd0e2e 0xbfc28380d30aca 0x203c24b821e81a7) (w 0x674023882101a6 0x9ea023c0bd0e2e 0x2f438b819d092e 0x11e02384a91006))) (q (q (w 0x1c7205ec37b0019 0x1f3c134898b01d2 0x13ac1a481b1163a 0x41c4c2871c81a7) (w 0x6c458e87cf01a6 0x32069c4eb0692 0x1bc5eb40dd8c6e 0xcd437f874d0e46)) (q (w 0x34c3b5800f01ba 0x3fe10887b30cc2 0x49e2838abb1495 0x202c28d87231079) (w 0x3fc40b833513fa 0x54e1b7896681ff 0x197c31e865f0e01 0x3fc19a844502bf)))))) (q (q (q (q (q (w 0x149c27d40ff833e 0x7b621f8ab08387 0x262c38e875112d5 0x45427088c100c2) (w 0x7e6002880a80c3 0x3c33289b11049 0x1c61cc80710722 0x202c109c0051069)) (q (w 0x7b2038c0710242 0x23e425f816f03a6 0x141c31886510c92 0x343d9855f11fa) (w 0x1c419483330662 0x612038c0ff102e 0x320b7c18908de 0x2f6c0a942758652))) (q (q (w 0x172432a864b08fa 0x12c428785910a26 0x124c21a87f90372 0x18e40a9c00d09b2) (w 0x1664550427b9052 0x1364249827b07da 0xa0e37e8a9c84f7 0x9ee26c827b115a)) (q (w 0x26d40fe873d02a5 0x124c1eb840b07ba 0x1bf40908795153a 0x136410b88290b76) (w 0x15020a9c27b1042 0x54c13dc3ed0242 0x48c08d871c82a7 0xb6626c8bea8537)))) (q (q (q (w 0x54c16c811f0e39 0x54e109880b09b2 0x238c08e81170e39 0x79419042d98f66) (w 0x3c1ee89b503fa 0xa0a0f2c08b0662 0x136404589590492 0xad62d882b48507)) (q (w 0x208441481e50505 0x79619884d9056a 0xa0e19885a70859 0x22c14181e503f1) (w 0x20d40a987b305b2 0x18a2038c0ff00e2 0x143c00a408b8c02 0x6e44c1897f0ab6))) (q (q (w 0x222c31341538cc6 0x127c26c815283cb 0x1e9c3be880282a7 0xf42e4800501c6) (w 0x127c198850f0b22 0x13c17f815307ae 0x143af403d8026 0x2a54121824883f3)) (q (w 0x108c00884e70112 0xca4027401187ae 0x4c0fc803d001a 0x12f201ec1530022) (w 0x90e0d68559158a 0x90a124cba31221 0x178a121c49f0cc6 0x16dc2bd88bd0102))))) (q (q (q (q (w 0xa0e331833105d2 0x158425581090781 0x13f412484b9097e 0x54229852d0e06) (w 0x198c37280e30c3e 0x1ccc00680050046 0x139c0fc8283035a 0x4c0a9803d0486)) (q (w 0xf6038849f0cc6 0x16ac2e483cd16b5 0x92432484bf11f2 0x2a24296870309fa) (w 0x1ccc006800501c6 0x198c30f81ad01ce 0x7e2073c85f093e 0x39e42f80e7102a))) (q (q (w 0x15602b8055063d 0x102a073c0e700e1 0x48c08d87f30796 0x7c1e4840a82a7) (w 0x54c3ca87c70036 0x10ca0a9c4d90dfa 0x136411c42438f2a 0x256c3ca87c68473)) (q (w 0x39a08dc4d90236 0x1c424f86630472 0x13640dc898081cf 0x1a32124c49f0cc6) (w 0x45c21242838b3e 0x79215ac85f023a 0x192c44485c90a26 0x127c33183b906c2)))) (q (q (q (w 0xbb434582e283cb 0x217c1c881ad03ca 0x39c12482b50846 0x29fa01ec071007a) (w 0x12e425f81090956 0x193447c827103aa 0x9bc18740e78c92 0x10020f2c36f0c96)) (q (w 0x67c5a6424985ae 0xb5e00682e9056b 0x9261c882490569 0x3216cc6390019) (w 0xf9415a42498492 0x265413e83730722 0x1c416b83910492 0x32124c00d0652))) (q (q (w 0x135a13ec10d06b2 0x271c31342b58f8e 0x113c30d865885af 0x36434043298a36) (w 0xc6c26a40d98616 0xd3e1b58b808693 0x83419c85a507f9 0xd6624d855a86a7)) (q (w 0xd6e19d83350eb1 0x3721b9c36d0d85 0x1e04438437b960e 0x6cc1bec9850e32) (w 0xdec2d1870d07e2 0xe2c38687588717 0xdee1bd835b06f6 0x26844c5887103b1))))))) (q (q (q (q (q (q (w 0x76408381b30676 0xcec0d98985163a 0x139431a837b0ec6 0x11c54f821e86f7) (w 0x6dc2d184a10aa6 0xdac17e8745069e 0x1f52023cb0709ca 0x1e8210fc047015a)) (q (w 0x172c0238b95015a 0xdec31a8353043e 0x1b6402e404781ba 0x139441081d50676) (w 0x3405687dd06d6 0x87c2af830e843f 0x1f741b5882103aa 0x18dc3d9800d015a))) (q (q (w 0x11e1a98635008e 0x2f74038c0710fb9 0x11c31b800d102e 0x137c1f6873e815b) (w 0x2f743d0421f8b46 0x87e31a821e85fb 0x1cfa004c0090019 0xf7448f876309d6)) (q (w 0x289c2d1880311be 0x37431a80ad043e 0x7640838b22843f 0xfc40d889850d0a) (w 0x2c1c3e984eb0b46 0xdee4078637001a 0x172c1bd85150ef9 0x1ea44078637001a)))) (q (q (q (w 0x11c31a8353015a 0x2c1c3e94353843e 0xd4c1978335001a 0x11c056821f101e) (w 0xcec2f540478c6a 0x2b61b5882f0ec2 0x1d0c1b5882f10ca 0xe210fc63b0946)) (q (w 0x68c5e64039821a 0x23c3c480390746 0xfc43a1808f082a 0x1d84432833b015a) (w 0x11c10f859d0c76 0x203c0ea836b12d2 0x3fc3e940398c6a 0xe602386030072))) (q (q (w 0xbfc3b085150cb5 0x1fec30a81fe811f 0x1ad406a84eb0086 0x7ec3a1808f0b9e) (w 0x83417f859d007e 0x18d41ab80f90672 0xe43d48789008e 0x224417482c2807f)) (q (w 0x1ea419c803f0fa6 0xe606e80470072 0xfe287850d0029 0xe2047c4fd09f1) (w 0x241a056c047110e 0x23e24f800d011e 0x1b1c04785c509f1 0x19742728635093e))))) (q (q (q (q (w 0xcd401c8637008e 0x1e4c3e84039815a 0x1d7a047cbdd01c6 0x3fc04780ad8f16) (w 0x179431b800d0c06 0x11c2ce803915d2 0x11c2ce864509d6 0x23c19d80ac81ab)) (q (w 0x18dc00680d5066a 0x167401c8ae90bca 0x16743b940ad808e 0xd2206ac0ad008e) (w 0x190c43b80390b12 0x2b4023859d01aa 0x3560718134815b 0x2ba2047c4c1011d))) (q (q (w 0x47c38c8aa10c2a 0x167426f83ed12b6 0x11c056865f0072 0x2ba411887d0823f) (w 0x197c01c859d023e 0x345ee8047015a 0x16ba01cc0390c6e 0x43c44b40478c82)) (q (w 0x47e4cd89aa815b 0xf2a078c0f10019 0x2a820d1c03f075e 0x6c24641fb8c2e) (w 0x143c1d7850d03ff 0x7fe00f81fe843f 0x2162118c1b706b1 0x5445d342c388be)))) (q (q (q (w 0xd4e1bb800c8693 0x7fa1abc5ed0701 0x67c0af43598926 0x14ac005880a82bf) (w 0x14ac4014377905a 0x18d44c3881a86f7 0xddc289803912aa 0xe2c1b580dc8717)) (q (w 0x8444aa87d68717 0xddc28980390716 0x184421c857686ef 0x1974586438b8c16) (w 0xdde2728377071b 0xa7c12985e315ed 0x127c551869d116e 0x94c11a855084a7))) (q (q (w 0xe432e824f093e 0x7fa11ac4e50b72 0x6840e184b10c46 0x8d41b5864d09fa) (w 0x8d61bb84e50c6a 0x2182127c3010965 0x2c3e884cf07ba 0x1f742f386350faa)) (q (w 0x139401c87d70fb2 0xddc11a838d0422 0x248a005c0dd09ca 0x143c1184211860a) (w 0x7ce13c81f28463 0x1cda11ac6d51515 0xd040064279894a 0xd0630180fe8603)))))) (q (q (q (q (q (w 0x2b141a0821f0aa9 0xdde33081ad09ca 0x149c1b48493118d 0x6b42728ac506ee) (w 0x18d43d543778cc2 0xd043d985071246 0x1e9a1bbc3770f52 0xe4e3da838d800a)) (q (w 0x127c11c439f86ee 0xe7e1cf82398cc6 0xe8e1cf87ed0f51 0xe8c40f80e30491) (w 0x98a1d1c6030f5e 0x24e42fd80d102aa 0xbb405389bb0dbe 0x1ea43b881930e6e))) (q (q (w 0x3461f38489073e 0x2b61f384e10159 0xddc3da80050f4e 0x91c0ed82b082ab) (w 0xf841c4867d0492 0x108446786dd0e36 0x1ebc3d186cf0d9a 0x23432c82370732)) (q (w 0x76e227878b0a36 0x2db432683550651 0x76c1d085010d1e 0xe8a0edc3990f5e) (w 0x1e9c298819f01a2 0x1d54301845303b6 0x3461cf87a902aa 0x3441cf85070f51)))) (q (q (q (w 0x13cc06388fc81a3 0x1b0442d869b0956 0x2c5c0468a2f04e2 0x1ebc3d185070c92) (w 0x17cc2f8839f0f52 0x259c1b38248818f 0x9c428b86030f46 0x5562838649162e)) (q (w 0x10d41b481510f61 0x31c068851302aa 0x12fa063c39f0f52 0x17942c640d18ad2) (w 0x1eb40aac3ed0b3e 0x24441b840c7818e 0x29fc36885690dae 0x12fa0edc2710212))) (q (q (w 0x6220edc1db01c6 0x43c2b88881159e 0x9240ed875509c2 0x147428b83510706) (w 0x195458b86570a26 0x31c0cf85070c92 0x180c1cc87af0f46 0x1ed41c6839f0f52)) (q (w 0x22544aa40c786ee 0x1dc414d82b483b7 0x24f4071800c848f 0x1cdc0c988f7026a) (w 0x31c3d98065010a 0xf6433f87aa8537 0x1d5414d840f079a 0x91c3d48aa109c2))))) (q (q (q (q (w 0x10ac37e846d08ca 0x1ecc3bf858d0846 0x2462123c3ed018e 0x38c317862d075a) (w 0x141c493802e8537 0x7160e286d2805f 0xad627280050f69 0xbf606e837705f9)) (q (w 0x1eb431a8aab0f55 0x17bc4fa860e8653 0xbdc4c380d886ab 0x3206cc64106ce) (w 0x7bc006436986fe 0x78e0f1800c83df 0x321b8c8390019 0xc54006432f865e))) (q (q (w 0x3de17f80f6862b 0x321bfc8430019 0x3b400640f581ea 0x3ce079800c81db) (w 0x32189c3130019 0x7a400643118622 0xcae195800c83d3 0xd32196c32d0019)) (q (w 0xbfc0fa434d85fe 0xe2617f891283eb 0x321cfc9990019 0x27bc00643a193fe) (w 0xeb64fb800c8747 0x14521d7cbaf0019 0x1e6400642ff85fe 0x5f60be800c878b)))) (q (q (q (w 0x3217dc2fb0019 0xbd4006426784ce 0xcf619e800c85eb 0x32022c0450019) (w 0x22cc5bb400d8af2 0x18c448c43d187a2 0xf5e01480270976 0x214c39280e904d1)) (q (w 0x6ee0dd898504c2 0x514074807d0e49 0x11a1eec9850282 0x172c5d88bdb063a) (w 0xc74027880a863b 0x1f843c28807124a 0xc76492831c87cb 0xb0e32b82c30cb1))) (q (q (w 0xc5e0728317061d 0x195457f82ab0a45 0xed436082ad052e 0x201c29a838306a2) (w 0x205440583330372 0x158a1fcc3610f0a 0x1c4c18b83f906ce 0x205434c867b1016)) (q (w 0x1e14403875f0202 0x40607280010006 0x2bfc29186930205 0xfe632c865708be) (w 0x2a2407b850f0b8d 0x314229814d02a2 0x144c57f85230312 0x1c4c14482970caa)))))))) (q (q (q (q (q (q (q (w 0x40c348869904a2 0xd841b383f90706 0x1e144038535062e 0xc01180f90372) (w 0x40409280e50002 0x2641ea84508047 0x40642c82c081ef 0x140c28583c1045a)) (q (w 0x12e4255873487f3 0x38c1fc8649097e 0x114404c874087f3 0x2ec41ea82c90b92) (w 0xb2620488030556 0x1e9c198838f03d5 0x54454484930592 0x195c28983830312))) (q (q (w 0x114c2f6821f0caa 0x38c07c81b90f0a 0xfe20f5c03d0c06 0x201c29a833107ca) (w 0x7ac01e80230fc2 0x1e9c20483f88593 0x201c29a81eb0592 0xf407180230fc2)) (q (w 0x1945eb875e8047 0x16c4040824110a6 0x8241f280f91006 0x1f8a040c2d1071e) (w 0x38c0118bd700d2 0xa241b087e1100e 0x6ea0f5c7850d2a 0xb2629a81bb90da)))) (q (q (q (w 0x38c0f581cf061d 0x2043d382c90ebe 0xb263c2869506c2 0x1d7c3d3864103d5) (w 0x7ae16483330662 0x73c034802317ad 0x1f84185830f0686 0x191c1d942c981c6)) (q (w 0x1b221a1c5030a16 0x12e425f84ad0212 0x8741bc8672871f 0x1bc1c78343057e) (w 0x8c5eb860500d2 0x1024164836706de 0x38c3f088070a6a 0xed415682aa8047))) (q (q (w 0x249c57f838310b2 0x20142f389551092 0x2041f2880304b2 0x38c01187a70662) (w 0x6e43f088070a6a 0x6ea011c1eb0c06 0x8c3af80818666 0x45c39240238a6a)) (q (w 0xb6440141bb823a 0x182c2f6810083d7 0x1f8440383ad055a 0x2f6c49285350372) (w 0x192c01185cb017a 0xf401181eb0b96 0x40606f86188047 0x24da0f5c3991261))))) (q (q (q (q (w 0x182c0a4835113ea 0x195432b864b1762 0x2044004149924e 0x87624383588103) (w 0x27c212cc0850175 0x8f42ad42bf89b2 0x28426c814b1306 0x8f61b283728143)) (q (w 0x1cb2164c32d0645 0x15ea1a1c21906be 0x521acc66305d2 0x1fac01b844d0f2a) (w 0x13dc5ce437389b2 0x13542a484d686f3 0x73e0e786a2871f 0x1f42708113027d))) (q (q (w 0xece533885a875b 0x20021f2c8590985 0xf721fcc5070046 0xcec0cd88a5021a) (w 0x2dc31443dd901a 0x23416043fd8ab2 0x226430987368803 0xe32202c77104ca)) (q (w 0x7141d2442b8982 0x18e03185bc838b 0x140413588d30765 0x65410783a90a12) (w 0x9ae1b5864d157a 0x25521d9c52b0f51 0x14c5d2442d8a42 0x10e631a87b480a7)))) (q (q (q (w 0x1e9a1b1c3630d2d 0x110e3da800510f6 0x2c5c28385870cb1 0x18d422187a9088b) (w 0x9e431044438eaa 0x2af418285c91132 0x1ea432e80dd0712 0x16a417e85e50be2)) (q (w 0x19643da8655070a 0x1ebc3d3842b0882 0x1eca13cc3990f46 0xe3a215c52b161e) (w 0x1b0c2ec84350c7e 0x10ac20287a30f5e 0xe141c383830a56 0x8043d4438f8242))) (q (q (w 0x196432a85f1071e 0x1ecc22182790ac2 0x31c3d0420192aa 0x8064aa87b30402) (w 0x9e604a80f502d9 0x1ed41c6888b1739 0xf5408d438f8072 0x7ec08f840b0e2a)) (q (w 0xa9c26c8007043a 0x1e1f685990ee2 0x46e100838f0f59 0x141c123838905b1) (w 0x7ee2cc80070f52 0x806071876f1221 0x1d603a81130279 0x1ea4289849f16a1)))))) (q (q (q (q (q (w 0x22843d841138a0e 0x6843d082478962 0x114c35082cb1676 0x144c26c81bd0e6e) (w 0x44c42c87b30236 0x142c27787a909b2 0x46c3d187af0a0e 0x2bcc3aa41138982)) (q (w 0x1e8431683a117b2 0x22521c4c3870862 0x1b0454687a909b2 0x249c42483510712) (w 0x144c3d187af0bce 0xd46324864d04e2 0x1d5406b84990e6d 0x1fb42a784bf032e))) (q (q (w 0x10fc21d870b0a46 0x129c12884170836 0x1e8452284c10f5e 0x1e8430487b3018e) (w 0x9c41a887b3018e 0x1584089864d0c92 0x44e0fd87ad0236 0xe3208dc6e305e1)) (q (w 0xca2089c4390226 0x6f43d987370596 0x1e8401c84e5040e 0xdac16c41fb86ee) (w 0x44c27e864d040f 0x145c316802e84e3 0x179c4aa883306ea 0x13dc2e88b9d0f5a)))) (q (q (q (w 0x1ebc3d385110c92 0x44c27e85610f46 0x1e8406387b30a6a 0xddc3da800504e2) (w 0x10e2017c2710f42 0x143c0a94271800a 0x16ac24f86fd007e 0xbc3d481130ee2)) (q (w 0x1e9a089c2710f4e 0xbc3d482710e0e 0x1ecc2f386550a26 0x9c43d380070f5a) (w 0x1e089802f0f52 0x15c423f8ae70ca5 0xbe0cd84e1021e 0x2a34369824d1295))) (q (q (w 0x151449289c3148a 0x65429f851d140e 0x1c3d587a30f5e 0x1d5406387a10c06) (w 0x1c12017c507005e 0x684178850d010e 0x127c26c87710a56 0x1eaa017c02f0f52)) (q (w 0xbc3d98007144e 0x1eac27e8922810f 0x87408d40c7800e 0x5242f387ad054e) (w 0x1ebc1cc80c70b96 0x1ecc00387ab0f46 0x44e04387a9005e 0x46e37b85ed0291))))) (q (q (q (q (w 0x172c3d187af0186 0x30e3d980070f56 0x1acc06182ab10b1 0xb3428583b3037a) (w 0x1ebc49188ed17b6 0x1ea426c84c10f46 0x172c08987a1010e 0xbc3d980070f56)) (q (w 0xbe01787b3018e 0xb341e78bb10421 0x30e2e5808791da 0xfea063c0e507a1) (w 0x12fa089c0e101b6 0x16cc12941538c8e 0x231c00380390cba 0x1ed432e82b5093e))) (q (q (w 0x84601787a7000a 0x68432484fd03f5 0x172c00287b50a26 0x1c3d582110f66) (w 0x1eb44aa802f0f4e 0x1e9c00287b50072 0x1e10887b3005e 0x1c3d482fd0725)) (q (w 0x14b42474007805e 0x7ee1a28006805f 0x1ffa108c03d1019 0x1de003808300ee) (w 0x20e15682c70172 0x143af81550cad 0x12e205cc3830ed6 0x13c431986bb0192)))) (q (q (q (w 0xdac1b286bf12ce 0x19342f985d50bae 0x157432c86570c92 0x1d9c09b80b90eca) (w 0x2e61c887590706 0x142c28180050585 0x1d9c09b80b90a0e 0x4841b940b98706)) (q (w 0x1bf45d588810e5a 0x1d7c32c851309b2 0x3263b58763000a 0x3243b08207162d) (w 0x1d641c180b90ec6 0x30c3b140b98722 0x195c2f3828f05b2 0xe0c3b381370172))) (q (q (w 0x283a05cc3910eb2 0x3263b587311372 0x66c0b788b11109 0x81e46188fe82ab) (w 0x71411e89f51465 0x109c50386f70842 0x8e438e41c5832e 0x9c608a83ae849b)) (q (w 0xd7a147c4eb0bd5 0x14bc5d342b5909a 0x28c16742cb8a62 0x1af2166c18d0312) (w 0xe440242cf88be 0x1d04002874e85fb 0xc9448082fa8653 0x1c032832d075e))))))) (q (q (q (q (w 0xbd41cc81250432 0x1ea1a2c32d021a 0x137417a8345000a 0x3c449f832d00ba) (w 0xdc4096405d821a 0x24fc02e899f0ffe 0xcb4086833f05ea 0x3c41cc81250432)) (q (w 0xdc1d782fa80bb 0xcb40c780f3027a 0x4341cc81250432 0x267c49f872e80f7) (w 0x63c19680f1027a 0x17603d810d00ba 0x82096c32d16dd 0x4f4096899f127e))) (q (q (w 0x63c02e819701e2 0x17603d810d065a 0x1c9203dc0050375 0x5d40b1412d800a) (w 0x202a0b1c095073e 0xd841a989871552 0x200c35b832302c6 0x3d416c8371012a)) (q (w 0x15c35c41758f0a 0x25c0be872500af 0x6ec19183250d6e 0x1284002878502ea) (w 0x64431d818f0652 0x4ea0bac05d03f2 0xc8c35b8371040a 0x48429583a3117e)))) (w 0x6543a1413b82ea 0x65c3b041758e62 0x1978322 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,991319),(3,1376296),(4,8412152194057900466201),(5,16711950505),(6,131951395651636),(7,1966243),(8,8892344071105664983173),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,1013427576855535702),(18,722987208043732520057752944644),(21,10773348923201055662093),(22,7583809583),(23,9445746396615620690065),(25,58337607600936672474448025),(28,2040039),(29,66498447197157976790220944),(30,123708011126896),(31,123709890871429),(32,932341890627543176),(33,108312969494662),(34,7231862344207974834228),(35,2292179712300979385088915261530158),(37,3800484196624749502471),(39,1085491218207932578),(41,32039153918680209994088487),(42,104465953792135),(43,7674597723771606499463),(44,1044953874766004359),(46,84117002027041),(47,454899300049461268),(48,1080982120418246809),(49,152464114720545786483071523840669717577774),(56,16107044928),(58,64986551926765506207555719),(59,9150242665829321605160),(61,117657878691961),(64,963876433397809238),(65,41209313416391296599083807866649845809),(67,4169450607699009486913),(69,633898146455071674634689970350),(70,6510329933),(71,864744460607987737),(78,8707854109071898083461),(79,8892321549808993599661),(80,9445849982156366151800),(84,262473513614020486333089488900),(86,14430101657),(88,508960090381033489),(90,391835709247488007),(92,105013561991192),(94,12953559092),(97,508965038787674177),(98,8191138089631076319382),(99,6778429445),(100,72541157635654984176836632),(103,13758505095),(104,490947890894905364),(105,16711688345),(106,29139205824520),(108,34154589640072521603817478),(109,1823994134646661126),(110,2039860),(115,277330608728697195871466758164),(117,51681409081377),(118,10000425012),(120,10268876852),(121,84122639835188),(122,10000310324),(123,8707894648065815584913),(127,16711688304),(128,238718270792998917),(132,630853),(137,163423802844818829280133947398),(141,122407908686588902210371650),(143,1044962121640181895),(147,32040260898982608945446918),(148,6510272544),(149,136349576364152),(150,963850593599783033),(155,548888),(157,8301863562025550381089),(163,7969822190145161560080),(164,508967238281019458),(165,1117016417478754424),(169,59927947616276),(170,7010514933820064710800),(171,7969858232136789860416),(173,72845971923003323599675537),(175,1121528811319918754),(176,2211045120312826823437385816555564),(177,4564007681892888488872940028338228),(181,1004423675800354956),(183,932349587209011350),(184,252569994480491213132006965298),(185,7969961814927749595272),(186,8264825971334438985744),(190,10067533876),(191,999917326320287889),(192,8560320682272401825812),(203,1008889883777048593),(209,8302030241950000758918),(210,140750441799833),(212,15089828501747556081668),(213,1013423728363749521),(221,117657878691926),(222,1013431976714764433),(223,1819516378978721845),(224,15503909017),(225,1843419),(226,3911146635675663081489),(227,436871705521192977),(231,490921499461754888),(235,1008911875150708756),(236,80273342496881),(237,118761685131367),(238,75264524615085071063580817),(239,10773348923201055662084),(240,14429986982),(241,95119098552372),(242,3557138452),(244,92919806599220),(245,1121513967912951894),(246,4132561619850535206916),(247,95118829854772),(248,123155436830816),(249,8560320682279919001733),(250,774711505958502453),(251,136354743484503),(252,117657945710616),(253,106115288473640),(255,131956026753228),(256,59926940778521),(257,2662693),(259,75263527864816770673352724),(263,4362567727),(264,9150598488136793063510),(265,136355548889175),(266,1035923583082487942),(268,12886237208),(270,131956496613585),(271,131956496638158),(275,97309530816520),(276,1117019159479066718),(277,12818718823),(278,37387422310425),(279,1117016417612955768),(280,1153045214162165905),(282,596749969941091719748711989381),(283,51682885181459),(284,132506252402881),(286,1842030526073380910),(287,1941596),(289,68010047315149916877381782),(291,4868335444997432273309989172674694),(292,12952928308),(294,8302003213201853956228),(295,3615980711149662806053),(296,1769972931565568044),(297,633898146455071685631081644236),(300,7674566190327676371077),(303,6778527789),(304,1013411081966788743),(305,102266259734690),(307,12751937588),(308,7969862722541807911060),(309,3911146629078526107673),(310,1080991469421314214),(312,118209245290548),(313,8892375605099149762725),(314,12953526324),(315,508966136890007593),(316,8117414157132810461236),(317,15503990999),(318,12953264180),(319,17614360175953655691944139750933315588),(320,123153356161076),(321,132506654629974),(322,15906668685),(325,8302034753247485034659),(326,9150521906049252991096),(327,1121519464866848864),(333,55531981414425),(334,30226170995112636873490436),(339,127008694296791),(341,7583948848),(343,35737282355232),(344,3959857188),(346,65289927228420521062350980),(347,117660630065216),(350,1085491220154163353),(351,8560329705424642769032),(352,3468393252709913346109),(353,32040076400021075927777342),(356,104463873523764),(357,1008928926507565152),(358,614085361879020634692274651256),(359,33854018585813373099032620),(363,9445818463005818880062),(364,1876020),(369,1085473625552068770),(376,1013430876867526816),(382,136903559790678),(383,1008889885857587221),(384,136902151184436),(385,14429986979),(386,32039965665502441817620524),(388,33853834118356693554806844),(392,12685090868),(393,101715899752500),(394,846777896022474804),(395,4026966021),(398,508965038787674165),(404,136353804320784),(405,12416524340),(406,12416393268),(407,16711622708),(414,72846340790319256964464692),(416,16712081601),(417,65289927223913072338960408),(420,1008919579920130144),(422,9150449853404493840437),(423,14831591477),(425,103915527094324),(426,7583957039),(427,34156250072239479542202414),(428,1085497267669442729),(429,136901613322264),(430,8892267487368991350926),(433,35738087759892),(436,12684992564),(440,101166680678452),(444,1080990919531618510),(445,1026944425064693846),(446,5050877129616022994351152713220160),(447,112163407560756),(448,34156176199688194714189870),(453,2292179711394395754880083071205420),(464,14429986868),(465,14429610036),(470,968361891083747463),(478,77378373727299019018657893),(479,80273342496835),(480,32040223973969267557703684),(481,262474119405294048980687765580),(482,684629065969598488),(483,385063),(484,887298196832829572),(485,896305396087570564),(489,1459221259950268420),(491,238704525488234501),(493,125358017388676),(494,117658012811350),(495,508963389520404559),(496,463922444504342535),(497,1468220762757849094),(498,17614360270051002984954755287509114924),(501,8560262142083845914759),(504,15571148935),(506,127558852731015),(507,1035945575865442438),(508,963876431250301014),(510,42540184515161372684907407608437153929),(511,140750441906329),(512,3579091738147884122173),(515,1116976830026424440),(516,508962286787174420),(524,548917),(526,56630687973455),(527,6778486829),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,62129319895119),(535,986377388634980484),(536,56631426015279),(537,119860593524899),(539,6778658893),(544,770095),(546,6510329921),(550,132506520756388),(551,6510272559),(554,1842008533156143110),(556,663631),(557,2150170653798176453410861072367660),(558,123709488152729),(560,131407076245681),(563,118761685901462),(564,72241878047170970334658756),(565,8892267488468502978696),(569,72846562295392469364818062),(571,981902380337037433),(577,7121240438656440869006),(578,745540),(587,112710680453255),(595,277331515939669825596911108140),(599,6107619350),(600,1013431976446238880),(603,6510272580),(609,31133308248328310979305516),(610,62129319927895),(611,16107003984),(612,8191129076934129139854),(613,15503704199),(630,647239),(635,1080995317578129614),(639,104465954029703),(642,1783483732796751938),(652,972878685320454280),(665,292756517445337105),(668,56631627382820),(673,32988905766931),(675,122406174390864112185917446),(677,53879425392659),(696,972865490711134341),(702,106115221520534),(705,6174179347),(737,14430027886),(738,1013431426019229760),(742,32039412209133736467742764),(750,140752589545625),(752,9445818460806728515759),(756,131406069620934),(762,15089733919008555704326),(767,131957436039342),(768,131407076245678),(771,8892375597402568556680),(772,6912745519),(777,999893686149103761),(781,3910998008641085620268),(782,106115691282594),(783,140752589643984),(799,1013422079700615318),(800,7583735853),(807,1153027619828400290),(821,936836693155217543),(822,1751936540138848260),(823,391830761445163027),(824,14905446628855973773344),(825,1787965337157812228),(827,12349440150),(828,1823994134176776196),(833,3252489),(835,136903627686041),(836,95669055668379),(837,7600914345112611504272),(842,106115557081250),(843,32989308690452),(844,3350807),(846,77380144857964065150599372),(848,62128782958640),(851,3219749),(852,1040422779696635926),(853,12953518246),(855,999920077381402771),(859,12819202210),(860,7674566190327542120583),(863,1783483730447679532),(864,1819512527466643500),(866,277330607695589446404865884176),(873,1819512527936544812),(874,1085469776657268881),(877,1335320),(882,876630),(883,1153054011127603376),(884,3911146644473500827673),(885,3318085),(886,123152013983796),(888,3252551),(889,3318087),(891,14942340130748496445506),(892,218259904036963),(893,14610298737421724516418),(894,15101255887),(900,3318111),(903,7121298999747529801873),(904,80273342496875),(907,1026900988382969956),(908,864771401797632064),(910,131951194325124),(914,963850593599782998),(915,16711868609),(916,72846082454832482526281868),(917,1035908187637710950),(918,684627416702812184),(919,1008886589873487968),(933,6174449683),(941,1085494518890045575),(955,14966202471),(957,8744801651410700206278),(958,486444288650321940),(963,62129319977047),(965,7382769751),(970,1013430327178879126),(971,869296994543485073),(973,127008022921351),(978,454900949786730537),(984,122060220670106),(989,1013430876867518624),(995,981902929958592674),(997,999903583431557262),(1005,58337681405932864185581713),(1011,1117012568181407864),(1015,1116976830361927800),(1016,14429913251),(1018,12885778485),(1023,1116972980930379896),(1028,8892109854234201129096),(1043,77379554359468630516023458),(1049,6913007695),(1053,123709890871459),(1055,779213455983067284),(1056,1153058409979248793),(1058,32989308690457),(1059,118209849376915),(1060,7584145470),(1066,123709488226454),(1068,262472306053458114634320543810),(1069,262470492037476332793191841836),(1071,14362632313),(1072,60480052568134),(1073,616562148762744662542678548581),(1074,119305065463832),(1075,1116981226327769152),(1076,7248552027),(1077,279808000481118862766346977324),(1078,119307280056406),(1080,9187491959788853706899),(1087,7674638256168252833927),(1088,122060287959175),(1091,136905372737720),(1094,77378373754329416970027168),(1095,1013431976714698905),(1097,968383332164452484),(1100,35737148006417),(1101,77380144857964065150599365),(1102,972895727280791687),(1103,3252503),(1104,1080977173958058118),(1105,262472306053440095837630251028),(1106,119307280253014),(1108,56629546967087),(1109,8560316192426804510918),(1111,1013428677844189334),(1112,113260906021007),(1114,887265758219247657),(1115,131407076188334),(1119,12349366422),(1121,454896551270359060),(1123,1153045214162190541),(1127,2271904730338006202848682145497134),(1129,4362559520),(1131,454892702644117542),(1134,463926291520200745),(1139,9445602264932790042685),(1146,83015275585544),(1150,6510231572),(1155,6174548021),(1156,8892402627796626415665),(1160,50581091942425),(1164,29140413874201),(1166,50583373783065),(1167,53332152852505),(1169,7584129116),(1170,827469),(1171,7584202829),(1178,141303955832982),(1183,10067542163),(1192,9445818464106941358256),(1194,7584145502),(1197,118761685827731),(1199,60480052568102),(1202,131957435981998),(1203,33551491928950896100589612),(1207,62129320009766),(1208,633893310382543030434692341793),(1209,7584145475),(1217,9445746396066469306528),(1218,972878685320454277),(1219,7584129084),(1220,12349390871),(1221,7969822190145161576581),(1224,1153027619828392096),(1226,15503655087),(1227,12752224443),(1232,127005942268039),(1241,72846082459336082153635976),(1242,56631627399206),(1247,64986551998826948334813319),(1252,136903627292807),(1259,37387422310420),(1260,2150190453584585897409895756611588),(1261,91812442480676),(1265,10134208599),(1266,6510305342),(1269,3468379737510098706453),(1273,3173137230899041058820),(1274,401455),(1278,14429987000),(1281,1117025213370474616),(1283,6510305312),(1285,454908646972080165),(1289,936845490254913669),(1294,884833),(1296,15301746755),(1297,6510215200),(1300,1026926275740835904),(1306,277330608654923736974124138512),(1313,292768063391211537),(1315,22542136057861),(1316,59380540940324),(1319,463924644199129120),(1321,59380540940356),(1322,14429962406),(1324,6308765755),(1330,8892375587506359509128),(1331,6510207008),(1340,8892262985418631422092),(1341,12751912999),(1343,2271899778577775274351287710793772),(1345,132506722295983),(1349,7674638256168252850309),(1351,14610298741271156064322),(1352,1085495069048955046),(1356,6510329888),(1359,1044953874564259973),(1360,1044953874766020741),(1364,8892267488468502978700),(1366,131957436063918),(1374,7248289845),(1378,1153045214162182304),(1379,1035950524204638342),(1380,62129789771824),(1389,118761685827737),(1397,6789122479188201316485),(1403,9445818463007429894320),(1406,9445818456959444770976),(1407,6376087572),(1409,1116968032187777040),(1410,10847149439983603220486),(1411,62129185497141),(1415,9445818456959444811991),(1416,7248584771),(1417,1116976830227726456),(1418,6510272579),(1419,794684),(1422,972878685320454279),(1428,14647165178680061501444),(1437,15101255815),(1438,981897982155882520),(1441,9445818456959444811936),(1442,9445818464107210006736),(1448,1013431976714764496),(1449,1013431976446263501),(1452,8892253978219376681096),(1454,120411020517526),(1462,6174449709),(1471,9445746396616225063105),(1482,486444288650321945),(1486,130857387729111),(1491,1008926177124515936),(1493,122060287959187),(1496,7584186447),(1509,7969822190145161576595),(1510,7969822190145161552008),(1511,990895282853200005),(1513,454914143456403476),(1518,6510092341),(1527,1843415),(1529,14899929286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20441728849102d 0x654397879b137e 0x1adc1b880970172 0xe8c45f83230706) (w 0x65c0ba818f0242 0x2002102c05d0276 0x7e40ca82f5800a 0x4ee09d805d040a)) (q (w 0x654102c0dd0ed9 0xa0602e813b0502 0xbee05284a11515 0xbec09588870e39) (w 0xc8408b811d0532 0x3d40b142fb872e 0x58c06e812a82c7 0x221c3ce416386a6))) (q (q (w 0xa0417d8163001e 0x8120b1c13b031e 0x1d3217dc13b00ba 0xc840fe896f110e) (w 0xb641b887450d6e 0xe401087470026 0x6443a7811d022e 0xa0409d816305f6)) (q (w 0x64406e874e82c7 0x4ec02e82050276 0x8bc04c86b8840b 0xd7435b861300aa) (w 0xbee252879d0146 0x1adc1b8817d0ffd 0x1e7417d832302fb 0xc8c3ce817c85f7)))) (q (q (q (w 0x208c0418ac882fb 0xc8c35b82d9012e 0x2684051882b0bce 0xbec41a817d002e) (w 0x58c10280dd0f3a 0x5e0c7813b0502 0x5b4287863f17e5 0x1cb41a980c50136)) (q (w 0x63402d82a3078a 0x48419383a30a56 0xa1c05980448107 0x5b40f7844b088e) (w 0x25c1e2872d167a 0x16c053815106d2 0xe8c0c6818902fe 0x2c5a022c121064e))) (q (q (w 0x5d4022851301d6 0x2e404181970ec2 0x1db40fc8219031e 0xe6402e8017065e) (w 0x184c1b48278808b 0x15c3ff4083859a 0x264554835304f2 0x6ac0a58083045e)) (q (w 0x5a202bc4a5064e 0xd7453c81790296 0x1adc1a9809705ca 0x15a041c4a5072e) (w 0x15e04182790256 0x2943948099045d 0x296252835302b6 0x29c09587cb0469))))) (q (q (q (q (w 0x143c0a5822f0356 0x3b40b340b3894a 0x2cc02b80eb829a 0x15e3a78083014a) (w 0x4b403d80a30309 0x21fa03dc0eb04f2 0x6a041c12d02b2 0x4b4052c11d0356)) (q (w 0x1b54041816d0132 0x129403d8151029e 0x5a203dc0eb04f2 0x25c172816d0106) (w 0x9e4075807b0d6e 0xc640c3407b894a 0x8d41e540838316 0x1adc0a6814f014a))) (q (q (w 0x29c239835d0106 0x19642f2851308ee 0x143c326839d0cae 0xc4403d84fd0a1a) (w 0x1140c88057094a 0x2fbc0c78017065e 0x64400b832f0652 0x1e7202bcbef008a)) (q (w 0xcbc5f7805710be 0x2142144057802e 0x5340ae80bb0cd6 0x14b4053802f0106) (w 0x964212402f8942 0x340b2814d02f6 0x7fc2ab8099092e 0x128430f802f043e)))) (q (q (q (w 0x15c333800f031e 0x361cc8017065e 0xca2017c52b0651 0x87c017855509b2) (w 0x1ee16c8744805f 0xe64333818f005d 0x1140c8800d00ae 0x25c2017c017065e)) (q (w 0x172c03d4083831e 0xbc296808304ee 0x15c333800d0e9a 0xcac003832f0732) (w 0x360228191002e 0x205c16c80c3101d 0x65400688130fca 0x2d14408402f808a))) (q (q (w 0x17342e485f10946 0x17941c3839d0c96 0x19a412f86550cb2 0x1740c881750732) (w 0x296401788130fca 0x65400b832f001a 0x65400686ed008a 0x12741a44057808a)) (q (w 0xa1c16b8313107e 0x1934324839d0b92 0xb9404b8a7906d2 0x12741ae407b831e) (w 0x1cbc0a880a30036 0x1ec27e827902d2 0xda404b82e514f2 0x19a43c483a302fe)))))) (q (q (q (q (q (w 0xbc02b85130732 0x63c02e819102ea 0x65400b832f001a 0x3440c82f5008a) (w 0x1140ca8017065e 0x5e57f8522801b 0xfcc26b831b0b29 0x1172017c5290bee)) (q (w 0x14a421940458796 0x13b44da40578a4a 0x4cc22a821b0842 0x24941df8711025e) (w 0x1b6c395855d0096 0x176260871d0506 0x3e419383830585 0x2374492800d00ba))) (q (q (w 0x72c1df87110a72 0x1cac00384850a6a 0x130438e82830ef2 0x90a02ec3cd0792) (w 0xf5409084d910aa 0x1761e4805d0e2e 0xf944b384ed10c1 0x14ac2a9818f11a6)) (q (w 0x14e42b5826f090a 0xefc38883590ef2 0x127c26c8535079a 0x111c21a87170aba) (w 0xa0c39583db0892 0x1ee1e484c10e3a 0x1c02e88dd0491 0x1cac1e681d900f6)))) (q (q (q (w 0xf24260871d0506 0x22dc267405d8e2e 0x13f432485c90c42 0x241c1bf407b8aa2) (w 0x20c27e8b508107 0x15c03d86630ef2 0x127c02e83d50b56 0x96c38e828309b2)) (q (w 0x1e7202ec4c10792 0x17439280050c6a 0x2dc209407b8792 0x18ac1fb855b05de) (w 0x111c22480ff0016 0x127c27285b30846 0xe432e807b07b6 0x17439280050f3a))) (q (q (w 0x96c12a81d90e3a 0x2374004400b8792 0x12c089812680bb 0xcf43bc8195149e) (w 0x1c137855d0396 0x38c28384be80f7 0x17400385b700f6 0x1b6c395853914a6)) (q (w 0xefc388871d0506 0x1c5c1e48043079a 0x12da021c00b0e5e 0x10c005872f079a) (w 0x12fc07186da8087 0x1cbc1e6850705b2 0x2e1e480430016 0x1a021c1250db5))))) (q (q (q (q (w 0xa0c007405d8b6e 0x1ee24f821c801f 0xb2a041c1210375 0x65c0ba40a58a56) (w 0x2de0d78aea8167 0x68a05dc117127d 0x4c11a40c39076 0x49e2df84a68227)) (q (w 0x29fa09dc5c1119d 0x17bc1ab41598b7e 0x58e1ca868a82bb 0xf5a0b2c4a507f9) (w 0x157402540e181c2 0x5a61a580068097 0x1a0bac5b5000d 0xb74003417985b6))) (q (q (w 0x5f616f800682f7 0x1a0c2c1e3000d 0xb9c003418785a2 0x65e17480068317) (w 0x1a0d1c5b9000d 0x166c00341ab8b5a 0x72e2d880068377 0x1a0f1c5a1000d)) (q (w 0xce400341ef8b4e 0x8161a3800683ff 0x1a10cc331000d 0xb4c003421b85d6) (w 0x2460488006843b 0x1a049c093000d 0x7a4003407f80fe 0x8d619b800683d3)))) (q (q (q (w 0x1a121c32b000d 0x83400342098412 0x79e0f38006841b 0x1a119c233000d) (w 0x8ec003420b8416 0x1e12080068477 0x7d210ac2170429 0x85c17941f5842e)) (q (w 0x85e10b834c8483 0x192a0b0c5bf02c1 0x1c720e7c36f039e 0x17942e142558b56) (w 0x9541e5858d04b3 0x244418380e684b7 0x2c5c419872d0dd2 0x144c05284e10a0e))) (q (q (w 0x1c440418bf309aa 0x10941e581d9077e 0x1ec205426f8982 0x9bc395427789b2) (w 0x7ec019425b84b6 0x193448883610e5a 0x1c740cb81cd03ce 0xcc11f85728067)) (q (w 0xb642838bdd0e32 0x2fca019c2550016 0xf2c12d8033014a 0x65c0034033884a) (w 0x13840498410814b 0x1cb447a84d6839b 0xf2c38e805d039a 0x19454c85130016))))))) (q (q (q (q (q (q (w 0x2e9c2a28475081e 0x1094214842f04ee 0x2c1e5871d00ba 0x1740488a6483cf) (w 0x64c28381e683f7 0x73439681fb0042 0x2c02e8277174e 0x10bc21283cb0e3a)) (q (w 0x13841a141938852 0x9f409280050e4a 0x1c940218044839b 0x138415a4043800a) (w 0x10c3978bdd0e32 0x10e0e680050e4a 0x11602184eb0ffd 0x736021833b0ffd))) (q (q (w 0x141c06989070e31 0x734322865d0e5e 0x10c3ff871d008a 0x16cc02187ff01ba) (w 0x10e38e80430ffe 0x1cb40ea82011491 0xc0c38c40458086 0xe6410b87f0839b)) (q (w 0x1c5c0198635039a 0x1df2022c043008a 0x73607181d50402 0xca0f3c0430e5a) (w 0x1cac0f38717001e 0x2c3a007c4c1008a 0x13f40c087190cc6 0x1924283872f00ae)))) (q (q (q (w 0x10c39680e30b92 0xcc0e485730bb6 0x1c7400781ab0016 0x15a40a9822c801f) (w 0x192a019c0e30402 0x15b42b58649049e 0x10c396829b0066 0x1912007c00f0e2e)) (q (w 0x82434a403383fe 0x65c10c83ba808b 0x64444c867080af 0x6060f2861a82a7) (w 0x221a0d5c1d901fd 0x2f7439781c983fe 0x6ae38e81ab0e32 0x592096c00f0259))) (q (q (w 0x1054234840b158e 0x8432e849f09ca 0x1c645ee85330e5e 0xe40d580ff0b66) (w 0x3c071812d0ffe 0x1cb4005871d03b2 0x3743ff400f8086 0x14ac145412d801e)) (q (w 0x1e5442a83cb0186 0x4cc07c88af09b2 0x30e021872d09b2 0x84295883b0379) (w 0xf2c1f3805d00de 0x127c26c840d082a 0x10c396800b0e3a 0x32005c0c300ca))))) (q (q (q (q (w 0x93438c800b001e 0x64c04188be8017 0xb6400440218982 0x3c26080210187) (w 0x10c396800b0e5e 0x8406182428043 0x2c39784c1001e 0x4b2005c0430e5a)) (q (w 0x3e0058725000a 0x25410d81b71365 0x4c4013830c8043 0x211c005402781be) (w 0x292005c0370466 0x18c414e40378432 0x12ec21e83d28087 0x36c2c18678814b))) (q (q (w 0x14dc1aa885a8187 0x1f5a0b2c5090a3a 0x64e01c876501a6 0x5f60be821d04c5) (w 0x50c58983ef15b5 0x8d404984e1022a 0x514088800e8357 0x15400741b7979a)) (q (w 0x26243544055836e 0x3a400741b7841a 0x4540a28141113a 0x3a0a2c98b0283) (w 0x13dc232811f1542 0x47e1f68b9d0b32 0x13602680510261 0x1460858105001d)))) (q (q (q (w 0x7d2082c17d0c49 0x16ac303410b84e6 0x7a418a417d87aa 0xa8410a40f381e6) (w 0x1adc0c1835c83b3 0x79e19d828e8307 0x41e08881070259 0x4460f380051031)) (q (w 0xacc564829311ad 0x79e1b38696825b 0x116a0fac20b0649 0x195c43086550862) (w 0xf820fdc55d12ce 0x19c362421d8a36 0x8b60dc888c80cf 0x7c00d8015001d))) (q (q (w 0x82c0918324802b 0x444400401b8486 0x48e0538014803f 0x80e1e9820303bd) (w 0x8ce0f381271579 0x6cc04982350a31 0x62c387423f89ce 0x9340228006849b)) (q (w 0x1e10c818b0122 0x156a022c01f0ec1 0x5ec060418b80f6 0x2c5a0bdc19d012e) (w 0x262c02a424f86ce 0x95608a82c880ab 0x34628380d11439 0x1934325850b024d)))))) (q (q (q (q (q (w 0x96e1b3864c824f 0x19343d284b5061d 0x3a137c36b03aa 0x6400741198232) (w 0x2fa009c01d0026 0x86c0ce8b590246 0x760a781548033 0x29c1ae85310991)) (q (w 0x4c0ce81210922 0x17c01883c0817f 0x1d3a091c9d7061e 0x665018b030032) (w 0x12542ef88b70209 0x541cb83950d6e 0x13542338b5d0646 0x5d401c81ff0242))) (q (q (w 0x3a082c01309be 0x3a0aac3ad0ae2 0x43c1d685710176 0xcec0a242738336) (w 0x5160cd811509c6 0x4845ae807b0aa5 0x2eac0c18a5484ef 0x33c5548215001e)) (q (w 0x67400a8099153e 0x2d7400984a3017e 0x1d0c2d980390242 0x137c3b082ff0a66) (w 0x26408288168133 0x18d44074099902e 0x5142838099160e 0x14ac26d82768133)))) (q (q (q (w 0x26427e80bf8342 0x5d432e80328133 0x127c178403389b6 0x206427e81a1028b) (w 0x2820c1c0990a0e 0xe640c186670342 0x26604c85071032 0x19120c1c5070fa5)) (q (w 0x2640c14205840a 0x9de15c860e8307 0x27f20c1c7270305 0x141c40c42818432) (w 0x1eec12341838306 0x6e427e84d91676 0x14ac0c180990fbe 0x17bc43542478306))) (q (q (w 0x5b41d583228507 0xec42be4035806a 0x155c01a80c105c2 0x2dfa04ac0950372) (w 0x198c27e84d9093e 0x60c04c87df048e 0x26627e8183017e 0x2fe0ea822712a1)) (q (w 0x60e57b84cd0ef5 0xee00986890075 0x89e1b3836f0d7d 0xa0440c8bdd0fbd) (w 0xa1e5e98822848f 0x17fc0f08b9d0429 0x120c16a80a70146 0x6d409083910772))))) (q (q (q (q (w 0x2c5c1b082870026 0x38c0e3874f0cca 0x91c3ef88190132 0x2f7440c40a38eda) (w 0x4040f640a38146 0x12e425f86490c62 0x1db404c810181c6 0x2c5c1b78bd30c06)) (q (w 0x206405182470132 0x52051c76d01c6 0x6d626c88550f2a 0x18720f0c01304c5) (w 0x4c32742478026 0xa1e009835284c7 0x1e5a145c0130d29 0x4c171428f8026))) (q (q (w 0xa7600987c68527 0x1ada150c0130fb5 0x4c02742b58026 0x31600980c4809f) (w 0x5fa164c0130c25 0x4c0af417f8026 0xb2e009889282bf 0x209a003c013000d)) (q (w 0x4c11642cd8026 0x12c442a88a08027 0x14ac3d881211102 0x1f7c05181b909b2) (w 0x198c0dc80a0845b 0x28605187df045a 0x284051c099120d 0x42a116c10f0143)))) (q (q (q (w 0x16ac0be844d0112 0x42e12383b68113 0x15c407482cb09a9 0x13840cd810f027e) (w 0x6ae0d580a082fb 0x1f409c80bb0ffd 0x15c4030817d00fb 0x284270822d0336)) (q (w 0xb2c45a840c80c3 0x1f4411813f01d2 0x280c3f381410112 0x66c0568b5d0ae2) (w 0x6ac050811509c2 0x2840e0882b00c2 0x67c0bc810a80c3 0x248c3ea407d84c6))) (q (q (w 0x2b621f885a8143 0x1c431a87271451 0x260c10f818a8217 0x203c33086fd0372) (w 0x218a09cc4df1246 0x4e405041418372 0x26408580710c6a 0xb22050c0a300c2)) (q (w 0x41405040a385ca 0x1584080410580c2 0x42e3018b1706de 0x38c0858bd30fa9) (w 0x180c07f8099020a 0xc9a082c0610142 0xa94154829f0306 0x2c3c03780bf0c02)))))))) (q (q (q (q (q (q (q (w 0xcc118850f0e76 0x19743ea82530dfa 0x4143e9849f0c6a 0x3fc26f85b30072) (w 0x241c03080a10c06 0x241c3ac40338132 0x264019860301fe 0xb2a019c0610142)) (q (w 0x1a1c0a180e901de 0x5a404984e3022a 0x24d40ec83248133 0x45419d88411392) (w 0x28401980990072 0x10f42b5403380c2 0x203428d822880c3 0x8640db40998066))) (q (q (w 0x264019880d0a36 0xae41c54099906a 0x142c023824b048a 0xf5404e40a18a06) (w 0x31401d812b0926 0xa2414583b502f2 0x174c31982f710b6 0x12a427e80a10b92)) (q (w 0x1d3c28982190372 0x142c2818391000e 0x1ff44188033101a 0x191c185403b8396) (w 0x1d3c01d862f0142 0x38c0e58391000e 0x20644aa87fd1062 0xcc406842d0fbe)))) (q (q (q (w 0x1d3c115824c8077 0xa2414580a10432 0x18441887fd008e 0xf7c26285cb0aba) (w 0xcc406803b1046 0x148432a403b8fbe 0x83435540618bda 0x26401d882b0432)) (q (w 0xee3b688350fbe 0x92c12282b30715 0x74c3394099808e 0x191c185830f05f2) (w 0x1bec07180b50132 0x10b404cc50b0a06 0xcc40688310ffa 0x103a04ec8351056))) (q (q (w 0x25401a88b107d2 0x1ec1ec809b0aae 0x6240a681510ffe 0xfc40dc818d018a) (w 0x78201ac3910b32 0xf645e781f3029e 0xd418d812b076a 0x6e42cc828b04da)) (q (w 0xbdc31940358722 0xd414480470702 0x12a427e88350a26 0x141c40c8033101a) (w 0x20c428186fb0df2 0x15842ba850b0ffa 0x12a42ba88310786 0x140c2858033101a))))) (q (q (q (q (w 0x20d4019880d00c2 0x208c2e58b94806b 0x1f7c01d809d006a 0x1b4a01ac8350eda) (w 0x38c1b588490246 0xbdc0b0403b8dee 0x174c37c86d30c66 0x1bdc01d8abd0b96)) (q (w 0x12a428585030a0a 0xcc40688310ffa 0x18441a80350eda 0xd6019880d106a) (w 0xcc406891d0ed9 0x110430d4035806a 0x163a023c51f0cb2 0x58a030c20d0376))) (q (q (w 0xbb4149814f02de 0x203204ac19f0722 0x2763b68033123e 0x16ac37385e10fcd) (w 0x4c1b088c31046 0x4c2009c6630772 0x1d3c037809501f2 0x127c30f801305da)) (q (w 0x38c1c8866300ae 0x2064433876d006a 0x82009c7df013a 0x15e08b812b00ee) (w 0x12ea037c5270591 0x35409781a90052 0x142c21084a901c6 0x27c3574029920e)))) (q (q (q (w 0x202453c828d0806 0xb2403bc09705ca 0x241c27e855301f2 0x68401481910e9e) (w 0x146c40c849f0a26 0x203401a851f0a42 0x1db43fe88310066 0x4ac0c440958026)) (q (w 0x5ec0108151056a 0xa40c8874f0032 0x25409880650a3e 0x144c0d080e30a42) (w 0x203428d8819093e 0x1db40098033006a 0x19ca010c7fd1062 0x84034806d0a86))) (q (q (w 0x241c28280950262 0x20c43fe852101c6 0xcc1b5876d101a 0x19e40a940218026) (w 0x1ba035c36b00d6 0x1d3c24f801902f6 0x1afc13286768033 0x6410b806d0ce6)) (q (w 0x3f409a806500d6 0x1ff4097866f01f2 0x203401a83991062 0xe1c04e88190066) (w 0xdac3b683a5070a 0x15c00c406b8026 0x154a00cc74f1606 0x13f424f82c900ee)))))) (q (q (q (q (q (w 0x6443a781a1120e 0x27440c803500d6 0x3da02bc0130eda 0x230c411406f8bb6) (w 0x15c117806f00ef 0x127c1b5890709fa 0x1ac0c880190e9e 0xd404e88190eda)) (q (w 0xcc40689e30026 0x4e3b680e30042 0x98c03e81870515 0x69414540198cca) (w 0x74149402187fe 0x43418f83b505da 0x8200ec1b10722 0x4c3ef85350cca))) (q (q (w 0xd84199801c806b 0x4c3ef8b17006a 0x8fc009403597ba 0x15202bc0351032) (w 0xccc134839101d2 0x124c1174055821a 0x177410f85550ab6 0x6cc27380550cce)) (q (w 0x15601a88190026 0xaf4447834f0fbd 0x4c01a8819093e 0x1d6c044807680d7) (w 0xdac02b80d71626 0x8bc46386630fbe 0x206424f84e700d6 0x15e0098055006a)))) (q (q (q (w 0x4fc037c0bb080d 0x8bc00887ef00ae 0x6cc273803300d6 0x4c02a80351032) (w 0x1d8c06987d48023 0xd60d182048027 0xd202ac3dd0ebd 0x96a01ac4e50cc2)) (q (w 0x122c1f540578a02 0x852035c0cf002a 0x64a03bc321023a 0x1f602a851b12aa) (w 0x2042044cbdd1001 0x2c43a0409597ba 0x68c2838391000e 0x19da04ec0110066))) (q (q (w 0xa8412b825d00ee 0x2c5c3a083610722 0x38c0f5809d038e 0xe401988010fa2) (w 0x27648f80778022 0x18d440785cb0141 0x1d0c40987e50a42 0xe44088391000e)) (q (w 0xe440889550346 0x12a409282ff0972 0x10b404c84b8800f 0xbfc00380998952) (w 0x20443f288130fa6 0xe40928077013a 0xcc03e40078022 0xcc00380450022))))) (q (q (q (q (w 0xcc28d8088800f 0xe404a8955000e 0xea03bc011000e 0x241c281850b085a) (w 0x25403b87e51026 0x4401c80330112 0x18d440d403b800e 0x1e1c03bc039160e)) (q (w 0x11402a80070022 0x1c4003c03b0066 0x1e003881717ba 0x6f4209806b158d) (w 0x28427e873b0122 0x1f643e6842d0c92 0x1ec31a87d50b96 0xe43eb81a30386))) (q (q (w 0x139401a80330fa2 0x200a01ac0070022 0x7ac3308635077a 0xcc40287d10372) (w 0xee00380110072 0xe431a84091035 0x26441c882cc80d7 0x1f60dc8661066a)) (q (w 0x1f343ec80e30131 0xd4071806b00fa 0xd601d80070022 0xee1ad81410325) (w 0x1d640d9826106f9 0xd6c31a80130076 0x1c00884e5006a 0x1ec3bb85528027)))) (q (q (q (w 0x139403b81a10386 0x1c008890709fa 0x142c26140138026 0x17c1b5864d0a06) (w 0x70c03d85530a26 0x1fe427286351042 0x193427e80391052 0x1c41b581a101c6)) (q (w 0xd600380130022 0x2614007810710e1 0x6cc274833b163a 0x4400980350ed6) (w 0x7ac0af4007800e 0x4400380330fa2 0x4c0e480888027 0xd60198011000e))) (q (q (w 0xd4009836b040d 0x4e008803301c6 0xd60088341000d 0xd4009808f0fa5) (w 0x2b142e2855a8077 0x1c0d084e5093e 0xd601d80350022 0xd432e865f03ad)) (q (w 0x1c00884a901c6 0x107401440358026 0xe404a87e51026 0x140c0088bdd0952) (w 0x221c0098035120e 0xa6008800703fe 0x86c23580410115 0xe405984a30122))))))) (q (q (q (q (q (q (w 0x494443818f02ea 0xa4008800703fe 0x2f7401a403b806a 0x5ec0f886768083) (w 0x86c25180911426 0xa40c781950166 0xec32e8035024a 0xa600881ff000e)) (q (w 0x77201dc8c704a5 0x1d1c02fc4e50342 0x1c0088039012a 0xdac32684fd0a66) (w 0x1ae01480e3006a 0x1de1b581d3061d 0x142c25483c10975 0x38c1b5864d0a06))) (q (q (w 0x12a420e88c300ee 0x1ac01480e306d6 0x1d22009c013006a 0x13f4009881300be) (w 0x1c00885330c9a 0xdac07180410052 0x18d40084013806a 0x1d62014c0130ec6)) (q (w 0x180c07f803597ba 0x1060098011000e 0x219432e849f0075 0xa42b08041008a) (w 0xcc00980390b66 0x55a014c011000e 0x4a40c784eb06b6 0x1c088860301fe)))) (q (q (q (w 0x4c014803300aa 0xa40888bdd0022 0x4e019801300aa 0x4c32e833b1081) (w 0x1e00380110052 0x46205805907ed 0x1b0428485010235 0x4e1b389230b96)) (q (w 0xa62f6851d0ca9 0xc3a019c27b0fad 0x160201dc8450152 0x186a020c57f00a6) (w 0x79c42481e51152 0x11c07e80d8808b 0x195a023c641095e 0x14e30d8659059e))) (q (q (w 0xdc11d83f50015 0x8340f181970432 0xde1b7841e8017 0x16640282810fad) (w 0x17e4fa83c70449 0x1ae2e0878b1025 0x196438485f1002d 0x5e30d86c10cae)) (q (w 0x1de4fa83c711ad 0x4d2013c103004d 0x9da03ec12f0092 0xc08140898902) (w 0x4d403e80728117 0x1ce547853b0d06 0x7bc153807b057d 0x1860308803101e))))) (q (q (q (q (w 0x2042013c003004d 0x1f4a03dc7d70472 0x47a005c27b0016 0xad452a408f92b6) (w 0x11c4298818c812b 0x246204ccb9d06f2 0x960718043004a 0x1bac06180cd0149)) (q (w 0x9435286ad0cda 0x17c41f1402581c6 0x1b043798041160a 0x92020c2510d62) (w 0x4bc09a80e10092 0x2d4c0da402581c6 0x27629580438242 0x27940ae81650c91))) (q (q (w 0x22a050c6570cb2 0x1cc03e812f113e 0x1954044853b151e 0x186c2f78355124e) (w 0x1b940f281e70142 0xf0401481ec80e7 0x12fc06881090062 0x141c50e82010956)) (q (w 0x38c0f286e511fa 0x1f60f381808063 0x1bec4c38b290561 0xa402382c10c36) (w 0x37c0468b150c82 0x113c28d865900fa 0x299a023c53500d6 0x22628d84ed13d6)))) (q (q (q (w 0x22409d805700c5 0x1964046807d008e 0x1ac28d844f0f16 0xc629a8031162a) (w 0xe643fa841904d5 0x1ca018c031008f 0x4240ac405792e6 0x80406884bf0956)) (q (w 0x15c47e8507143a 0x106441980e303ca 0x1932023c0470062 0x19cc21082270a02) (w 0x23403e80df0bea 0x146c13582370cb2 0x2c54419806b089e 0xc40238535043a))) (q (q (w 0x27cc17c854a8063 0x12401280e10536 0x11e20c812f026a 0x1834057802b0401) (w 0xa5457f852308b2 0x17bc01681990caa 0x944389869f13ea 0x1a4434c889f0d4e)) (q (w 0x31c07081310206 0x79c0f280030002 0xf3428584be8003 0x2ab4229840f1146) (w 0x1f414489650bfe 0x1842f286570caa 0x632001c1ef0832 0x144c22982890156)))))) (q (q (q (q (q (w 0x195442c838300fa 0x140c141850b0cae 0x1fc04881e703ca 0x16420c831d0006) (w 0x1744101402b8c06 0xac3248911097e 0xc032813101f2 0x180c02c8001063a)) (q (w 0x63c01881e50832 0x1ec4024001808e 0x200410887d08007 0x1c4001800b0057) (w 0x1c018863b0002 0x9c0ef400181c6 0x1bd418686a70d32 0x10c41f1862f0dde))) (q (q (w 0x11403e84ed009a 0x5242e5884903ca 0x1f4a001c9730bce 0x1bf42e2400b8502) (w 0x136457e85530cc6 0x940c7800b093e 0x1954148851312be 0x106400b85f30cae)) (q (w 0x18ec01581e503ce 0x38c0018071000e 0x1a000c0310002 0x60008003800a) (w 0x13f41788475098d 0x16fc40382390c92 0x204c00287d9035a 0x601880070002)))) (q (q (q (w 0xc3c2b4820f0075 0x7943728abd13ae 0xc000836b062e 0xb1c155400181c6) (w 0x83c0ea8233060a 0x7943728363061e 0x38c20c89070a16 0xfb4047400b86d6)) (q (w 0x8e01187d0804b 0x9e24f84d90139 0x249c45182b30d41 0x10642f38955002e) (w 0x5e37281e703ca 0x40058bef0045 0x1140b8402b800e 0x4bc1f182f9019a))) (q (q (w 0x2a3c29d86f10ce6 0x1a432a89270a2e 0x17c2f7835500da 0x79437280a10c36) (w 0xb6014840903ce 0x19044c3812d0025 0x12541ea809e8027 0x3142298151002a)) (q (w 0x195428988590f62 0xb0c30d8289052e 0x40427e85030a16 0x2c09086e500e2) (w 0x67c07181e703ca 0x2644084031839a 0x203c0188603002e 0x1f4c0cf8391039a))))) (q (q (q (q (w 0x200409080e30016 0x2794056400b8832 0x186c41988dd1492 0x1dc01b82b100a6) (w 0x794080401783aa 0x2e72018c0e30a0e 0xc201bc3ed04b2 0x1b9420c826b002e)) (q (w 0xc4071802c8063 0x1064372800b04d6 0x8ca000c02b0002 0xc000400b83ca) (w 0x134455081188003 0x2d4c0a2850d053a 0x13642958b3b0342 0x2fbc3af402b893e))) (q (q (w 0xa0401a402d8002 0x401687610ebe 0xaa016c007000a 0xb413787630b56) (w 0x1dac01e87590002 0xc72015c0070002 0xc60008767026e 0x1d8c01281db0ec9)) (q (w 0xac00086030062 0x7e4000876109b2 0x5a012c001000e 0x943b3813717ba) (w 0x5e01680010ec6 0x88411189f500cd 0xc1c072827f13b2 0x1d9c09b883301ce)))) (q (q (q (w 0x2db458b824f17ba 0x9401685070e96 0xdc3b2402b8002 0x43af80170056) (w 0xde200bc007000a 0x180c1f68b9d0bd2 0xa3c473402b802e 0x6fc12b8b170eb2)) (q (w 0x249c37b819d02fe 0x179c28985170192 0x2e4015876512aa 0x14d4301863b0cca) (w 0x4dc00987630052 0x9401680170ece 0x43af8001000e 0x8fc000c007000a))) (q (q (w 0xc1b58b171002 0x8400e86648027 0x431d864d06c2 0x1f4400bc00707f2) (w 0x411a80130046 0x2b6a001c003000e 0x4e07480ef0596 0x8d4270809302e5)) (q (w 0xc000801d822a 0x8613980008007 0x4e01080130001 0x4a010c38314f5) (w 0x5a009c00109c2 0x7c5ee87d10666 0x4fa00bc0010026 0x73c06b806510da))))))))) (q (q (q (q (q (q (w 0x9bc0d981270016 0x83c1618385021a 0xdac32685030a16 0x201c0018125026e) (w 0x429a80810fa2 0xe02005c013002e 0xe1400582c70556 0x140c285820f0586)) (q (w 0x1f441b5864b0c9a 0x4dc00b85350102 0x201c0018001024a 0x600380050026) (w 0x17dc00a400385b2 0x1d7c13e87d0800f 0x214007400b8002 0x405e401380f2))) (q (q (w 0x7e0008368802f 0xc02012c00106e1 0x413a40298002 0xb600083148057) (w 0xa1a018c00101b9 0x41d040358002 0xee00083a2806f 0x99a004c0010011)) (q (w 0x4124403d8002 0x11e00080ec808b 0xcba024c0010659 0x4078404d8002) (w 0x15e00080f480a7 0x7a202cc00104f1 0x4075405f8002 0x36000800c80c3)))) (q (q (q (w 0x612031c0010485 0x413840658002 0x1ae00080f280cf 0x95200dc0010035) (w 0x2f2c00740018002 0x14658e898500a2 0x195c1b2836d059d 0x3a036c3090cb2)) (q (w 0xbf4406405780ae 0x25c00980c080e3 0x1ae035800e8027 0x552039c4e100a1) (w 0x1384087803b00a6 0x2e419140778336 0x1aa03cc0630242 0x19c029893f006a))) (q (q (w 0x6c0318079022a 0xc03b876280cf 0x108411e864c80d7 0x141c2a2806b086e) (w 0xabc09b84450a3a 0x19e033800d140e 0xc8c00780250569 0x6c03181210076)) (q (w 0x19c035c0090037 0x1d82033c0030dca 0x24fc007401d803a 0x14c0d780b700ea) (w 0xb143a181150092 0x41c1801d074e 0x252000c00d0ec2 0x99415d81d113b6))))) (q (q (q (q (w 0x32c50584ba803b 0x36c339812f095a 0x1d6112822100d2 0x192c2e484a30c4d) (w 0xb141cd88170e86 0x7f403a82ad058e 0x19a41c185e5064e 0x1b0435f86590caa)) (q (w 0x203c52c8121003a 0x341578a470fca 0x5fa03cc0030002 0x1d0c251819d0026) (w 0xab416382c5102e 0x8403a40138076 0x1b0435f8013074e 0x144c090801d11a6))) (q (q (w 0x1f9440786e500f2 0x3400d82af148e 0x600180670002 0x1243ac819b00e5) (w 0x43e9806b0eb2 0x101c0a140018006 0x124029893f114a 0x2064035876d022a)) (q (w 0x28d2000c0030002 0x248c5118a67038a 0x345038507124a 0x1f8440188071002) (w 0x600180010fa2 0x2009c04700ad 0x180c00c401d806e 0x2c0048219008a)))) (q (q (q (w 0x7400088010732 0x4a2000c0310006 0x130415b4009801a 0x243ef40198012) (w 0x13fa004c0010032 0x2200cc0630416 0x1bc09e40098062 0x14c024819b021a)) (q (w 0x114004401d8eda 0x261c43484008013 0x172c28d8a211762 0xc0fb40218006) (w 0xc400480010042 0x600280008013 0x2400080311031 0x127c1bd80428003))) (q (q (w 0xc401800109b2 0x13a004c0031042 0x1400440218056 0x402688868013) (w 0xc41080091046 0x69c43680508013 0x10e11a80010a6a 0xb144368053028d)) (q (w 0x40d38535074e 0x1141c1803c808b 0x10e021800d0092 0x6e021801b0ebd) (w 0x26c0b6802f007d 0xd410a8013001e 0x53c151805b03c2 0x62452a818d0646)))))) (q (q (q (q (q (w 0x48429581a10076 0x1d7c3b5801b0172 0x1db200dc0010086 0x6c02a80770062) (w 0x6c03b800a8037 0x1dac11c800a805f 0xbc000801b0eb2 0x6e01380008017)) (q (w 0x12c0fd85030185 0x12c0204027924a 0x97c469855d0c12 0x5dc01f8bce805f) (w 0xc9419080350106 0x201410689951522 0x201c00081a1005e 0xbe031805d001a))) (q (q (w 0xa14325836102d5 0x19542f286210b92 0x40d08b430a26 0x1c34e403b8006) (w 0x430f803b0a1e 0x2a0c0f040078006 0x5b4007814f0136 0x3e009806102ce)) (q (w 0x192c1d485f91211 0x5201dc361006a 0x143428788ab07d2 0x1c01d800f0a9a) (w 0x167c1c184cb0026 0x291c013880500da 0x424f87e10342 0x2c01782af0d82)))) (q (q (q (w 0x24469880704be 0x1f44001801b001a 0x1e00080210036 0x40038bef1015) (w 0x4aa005c005000f 0x4c016832300be 0x824190400f8032 0x4a007c00f006a)) (q (w 0x94016812b03ea 0x3c15a8065003e 0x4e0058063001f 0xa3200ac00b0039) (w 0x164030812b0146 0xd41cb815a8033 0x1f2c089812a8037 0x29c1ae82b50592))) (q (q (w 0x144c00d80190296 0x684521874f0cb2 0x424f80210fbe 0x3f407d85468033) (w 0x4bc03480da8037 0x1b4c00dc01b0266 0x64004800704be 0x5401087df001a)) (q (w 0x4c00588310ffa 0x118457b40098002 0x108c00884491136 0x139424f85b304a6) (w 0x197401c80070982 0x2600180010012 0xc40048213000d 0x265f78000800f))))) (q (q (q (w 0x172c40387e1010d 0xc0048803000e 0x2401b87d48013 0xcc000400b8006) (w 0x2c440a485e7006e 0x1c004800b0b96 0x8c000400b8dca 0x200a008c00b0012)) (q (w 0xa403880070282 0x243e88011101a 0x26001800b0002 0x18c0078005800a) (w 0xb1c00683a68017 0x1db2007c0070016 0xe0c369803d0036 0x20c4006825f001e))) (q (q (w 0x2400588230ffa 0x902001c003000a 0xa8414c812b004a 0xed44cb83210646) (w 0x219c0158391002e 0x14d400580030fbe 0x1400386030002 0x62)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u106 := (R u42 Z2117 42)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,(R u100 Z1854 100),(R Z2858 u127 127)⟩,⟨Z178,(R u85 Z1110 85),Z2031,Z3351⟩,⟨(R Z536 u27 27),Z1293,(R u62 Z2332 62),Z3670⟩,⟨(R u79 Z768 79),(R Z1548 u126 126),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4144,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2906⟩,⟨(R Z296 u69 69),(R u85 Z1166 85),(R u100 Z2055 100),Z3473⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u63 Z2399 63),Z3817⟩,⟨(R u79 (R u78 Z807 78) 79),Z1620,Z2680,Z4019⟩⟩,⟨⟨(R u65 Z70 65),Z1040,(R u37 Z1913 37),(R u122 Z3091 122)⟩,⟨Z405,Z1196,Z2170,Z3524⟩,⟨Z614,Z1433,(R (R Z2459 u64 64) u176 176),Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1073 85),(R u101 Z1985 101),Z3309⟩,⟨(R u42 Z474 42),Z1222,(R u100 Z2258 100),Z3611⟩,⟨(R u78 Z717 78),Z1500,Z2541,Z3931⟩,⟨Z908,Z1785,(R Z2803 u126 126),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4128,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z967 91),(R u100 Z1864 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u100 Z182 100),Z1129,(R u100 Z2043 100),Z3415⟩,⟨Z542,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2343 62),Z3694⟩,⟨(R u79 Z773 79),(R (R Z1574 u15 15) u27 27),Z2630,Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u101 Z1894 101),Z2910⟩,⟨(R u79 Z343 79),(R u85 Z1170 85),(R u57 (R u42 Z2067 42) 57),Z3491⟩,⟨Z567,(R u91 Z1421 91),Z2413,Z3825⟩,⟨(R u79 Z811 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2684,Z4025⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1048 21),(R u101 Z1937 101),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1201,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3553⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1439,Z2467,Z3912⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2753,Z4046⟩⟩,⟨⟨Z149,(R u21 Z1078 21),(R u101 Z1996 101),(R (R Z3313 u126 126) u127 127)⟩,⟨(R u78 Z486 78),Z1226,Z2268,Z3635⟩,⟨(R u78 Z721 78),Z1511,Z2560,Z3935⟩,⟨Z923,(R u100 Z1797 100),Z2812,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z980 91),(R u100 Z1868 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u100 Z186 100),(R u21 Z1140 21),Z2047,Z3424⟩,⟨(R u91 Z546 91),(R u122 Z1327 122),(R (R Z2376 u106 106) u126 126),Z3756⟩,⟨Z794,(R u91 (R u79 Z1585 79) 91),(R (R Z2644 u113 113) u123 123),Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1026,(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨Z382,Z1188,(R u57 Z2080 57),Z3500⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1425 91),(R u79 Z2426 79),Z3895⟩,⟨(R u78 Z815 78),Z1650,(R u100 Z2689 100),Z4029⟩⟩,⟨⟨(R u1 Z103 1),(R u21 (R Z1059 u5 5) 21),Z1957,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1213,(R Z2218 u105 105),Z3561⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1449 21),Z2482,Z3920⟩,⟨Z896,(R u42 Z1732 42),(R u62 Z2767 62),Z4069⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1085 21),(R u101 Z2000 101),Z3319⟩,⟨(R u78 Z497 78),Z1230,(R u37 Z2287 37),Z3645⟩,⟨(R u79 Z756 79),(R Z1521 u14 14),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3982⟩,⟨Z927,(R u100 Z1801 100),(R u63 Z2823 63),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u37 Z1874 37),Z2900⟩,⟨(R u78 Z288 78),(R u85 Z1156 85),Z2051,Z3430⟩,⟨(R u79 Z551 79),(R u91 Z1373 91),Z2387,Z3773⟩,⟨(R (R Z801 u14 14) u15 15),Z1606,(R u100 Z2676 100),Z4009⟩⟩,⟨⟨(R u65 Z65 65),Z1036,(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z400,Z1192,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3506⟩,⟨Z605,(R u91 Z1429 91),Z2439,Z3901⟩,⟨(R u78 Z819 78),Z1656,(R u100 Z2693 100),Z4036⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1064 85),(R u37 Z1961 37),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z462,Z1218,(R u100 Z2254 100),Z3603⟩,⟨(R u78 Z702 78),(R (R Z1470 u61 61) u157 157),Z2486,Z3925⟩,⟨Z901,(R u100 Z1754 100),Z2776,Z4073⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1106 85),Z2020,Z3325⟩,⟨Z512,(R u57 Z1245 57),(R u101 Z2317 101),Z3663⟩,⟨(R u79 Z764 79),Z1537,Z2607,Z3988⟩,⟨Z933,(R u100 Z1846 100),Z2839,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u100 Z1859 100),Z2859⟩,⟨Z179,(R u85 Z1111 85),(R Z2033 u36 36),Z3353⟩,⟨(R (R Z538 u15 15) u27 27),Z1294,(R u62 (R u42 Z2335 42) 62),Z3689⟩,⟨(R u79 Z770 79),Z1553,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3997⟩⟩,⟨⟨⟨Z35,Z4145,Z35,Z35⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2907⟩,⟨(R u79 Z331 79),(R u85 Z1167 85),(R u100 Z2056 100),Z3475⟩,⟨(R u91 Z558 91),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2404 u15 15),Z3820⟩,⟨(R u79 Z808 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2681 100),Z4020⟩⟩,⟨⟨(R u65 Z71 65),Z1041,(R u101 Z1933 101),(R u122 Z3094 122)⟩,⟨Z406,Z1197,Z2188,Z3525⟩,⟨Z615,Z1434,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z4043⟩⟩,⟨⟨Z139,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z3310⟩,⟨(R u42 Z475 42),Z1223,Z2259,Z3612⟩,⟨(R u78 Z718 78),Z1501,Z2547,Z3932⟩,⟨Z920,(R Z1787 u36 36),(R Z2804 u126 126),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4129,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z970 91),(R u100 Z1865 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u100 Z183 100),(R u21 Z1130 21),(R u100 Z2044 100),Z3417⟩,⟨(R u79 Z543 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 (R u42 Z2346 42) 62),Z3752⟩,⟨(R u79 Z774 79),(R u91 Z1580 91),Z2639,Z4001⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4151,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1020,(R u101 Z1895 101),Z2911⟩,⟨(R Z349 u69 69),(R u85 Z1171 85),(R u57 (R u42 Z2070 42) 57),Z3493⟩,⟨Z570,(R u91 Z1422 91),(R u79 Z2415 79),Z3854⟩,⟨(R u79 Z812 79),Z1645,(R u100 Z2685 100),Z4026⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1050 21),(R u101 Z1939 101),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1202,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3557⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1440,Z2471,Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),(R u62 Z2764 62),Z4047⟩⟩,⟨⟨Z152,(R u21 Z1080 21),(R u101 Z1997 101),(R (R Z3314 u126 126) u127 127)⟩,⟨Z488,Z1227,(R u100 Z2269 100),Z3639⟩,⟨(R u78 Z722 78),(R u62 Z1513 62),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3936⟩,⟨Z924,(R u100 Z1798 100),Z2813,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z982 91),(R u100 Z1869 100),Z2890⟩,⟨(R u100 Z187 100),(R u21 Z1142 21),(R u100 Z2048 100),Z3425⟩,⟨Z547,Z1328,Z2382,Z3757⟩,⟨Z795,(R u79 Z1587 79),(R Z2645 u123 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4157,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z385,Z1189,(R u42 Z2122 42),Z3501⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 Z1426 91),(R Z2429 u127 127),Z3898⟩,⟨(R u78 Z816 78),Z1652,(R u100 Z2690 100),Z4030⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1060 85),Z1958,(R u63 Z3231 63)⟩,⟨(R u65 Z443 65),Z1215,(R (R Z2219 u105 105) u123 123),Z3598⟩,⟨(R u78 Z651 78),(R u21 Z1452 21),Z2483,Z3921⟩,⟨Z897,(R Z1735 u36 36),(R u62 Z2768 62),Z4070⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1103 85),Z2009,Z3321⟩,⟨Z499,Z1231,(R (R Z2299 u61 61) u173 173),Z3649⟩,⟨(R u79 Z760 79),Z1527,(R Z2590 u113 113),Z3983⟩,⟨Z928,Z1808,(R u63 Z2824 63),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R u37 Z1875 37),Z2903⟩,⟨(R u78 Z290 78),(R u85 Z1157 85),Z2052,Z3447⟩,⟨(R u91 Z554 91),(R u91 Z1375 91),(R u63 Z2388 63),Z3810⟩,⟨(R u79 (R u78 Z804 78) 79),Z1608,Z2677,Z4010⟩⟩,⟨⟨(R u65 Z66 65),Z1037,(R u37 Z1908 37),Z3052⟩,⟨Z401,Z1193,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3517⟩,⟨Z611,(R u91 Z1430 91),Z2444,Z3903⟩,⟨Z822,Z1657,Z2695,Z4037⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1065 85),(R u37 Z1969 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u42 Z463 42),Z1219,Z2255,Z3604⟩,⟨(R u78 Z705 78),(R u85 Z1475 85),Z2487,Z3926⟩,⟨Z903,(R Z1763 u106 106),Z2791,Z4074⟩⟩,⟨⟨Z175,(R u85 Z1107 85),Z2021,Z3326⟩,⟨Z516,(R u57 Z1254 57),(R (R Z2325 u105 105) u125 125),Z3665⟩,⟨(R u79 Z765 79),(R u78 Z1538 78),Z2610,Z3989⟩,⟨Z934,(R u100 Z1850 100),Z2842,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z957 u27 27),(R u100 Z1861 100),Z2862⟩,⟨(R u100 Z180 100),(R u85 Z1112 85),(R Z2034 u36 36),Z3359⟩,⟨(R u79 Z539 79),Z1296,(R u42 Z2340 42),Z3690⟩,⟨(R u79 Z771 79),(R u63 Z1557 63),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3998⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2908⟩,⟨(R u79 Z334 79),(R u85 Z1168 85),Z2057,Z3488⟩,⟨Z565,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2409,Z3823⟩,⟨(R u79 Z809 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2682,Z4021⟩⟩,⟨⟨Z87,(R u21 Z1044 21),(R u101 Z1934 101),(R Z3103 u123 123)⟩,⟨(R u1 Z408 1),Z1199,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545⟩,⟨Z616,Z1437,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z4044⟩⟩,⟨⟨Z141,Z1076,(R u101 Z1987 101),(R (R Z3311 u126 126) u127 127)⟩,⟨(R u42 Z479 42),Z1224,(R u100 Z2266 100),Z3613⟩,⟨(R u78 Z719 78),(R u62 Z1504 62),Z2548,Z3933⟩,⟨Z921,(R Z1788 u36 36),Z2806,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z971 91),(R u100 Z1866 100),(R (R Z2883 u64 64) u184 184)⟩,⟨Z184,(R u21 Z1131 21),Z2045,Z3418⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3753⟩,⟨(R u79 Z775 79),(R u79 Z1582 79),(R (R Z2641 u113 113) u123 123),Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4154,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨Z353,Z1182,(R u57 (R u42 Z2074 42) 57),Z3495⟩,⟨Z576,(R u91 Z1423 91),(R u79 Z2417 79),Z3866⟩,⟨(R u79 Z813 79),Z1647,Z2686,Z4027⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1052 21),(R u101 Z1940 101),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u1 Z421 1),Z1205,Z2214,Z3559⟩,⟨(R u79 (R u78 Z645 78) 79),Z1446,Z2473,Z3914⟩,⟨Z883,Z1712,Z2765,Z4065⟩⟩,⟨⟨Z155,(R u21 Z1081 21),(R u101 Z1998 101),Z3317⟩,⟨(R u78 Z491 78),Z1228,(R Z2272 u106 106),Z3641⟩,⟨(R u78 Z723 78),(R u62 Z1515 62),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3937⟩,⟨Z925,(R u100 Z1799 100),(R u63 Z2814 63),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u100 Z1870 100),Z2893⟩,⟨(R u78 Z284 78),(R u21 Z1143 21),(R u100 Z2049 100),Z3427⟩,⟨(R u91 Z548 91),(R Z1335 u89 89),Z2383,Z3765⟩,⟨Z796,(R u91 (R u79 Z1591 79) 91),(R (R Z2646 u113 113) u123 123),Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4162,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,Z1905,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z395,Z1190,(R u42 Z2135 42),Z3503⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u91 Z1427 91),Z2435,Z3899⟩,⟨(R u78 Z817 78),Z1653,Z2691,Z4031⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1061 85),(R u37 Z1959 37),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z455 u89 89) u105 105),Z1216,(R (R Z2220 u105 105) u123 123),Z3601⟩,⟨(R u79 Z656 79),(R u21 Z1455 21),Z2484,Z3922⟩,⟨Z898,(R u100 Z1750 100),(R u62 Z2770 62),Z4071⟩⟩,⟨⟨Z172,(R u85 Z1104 85),Z2011,Z3322⟩,⟨(R u78 Z502 78),Z1232,(R u101 Z2304 101),Z3651⟩,⟨(R u79 Z761 79),(R u78 Z1529 78),Z2594,Z3984⟩,⟨Z930,Z1811,Z2829,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R u37 Z1879 37),Z2904⟩,⟨(R u78 Z291 78),(R u85 Z1158 85),Z2053,Z3449⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1384 91),(R u63 Z2390 63),Z3811⟩,⟨(R u79 (R u78 Z805 78) 79),Z1609,Z2678,Z4012⟩⟩,⟨⟨(R u65 Z67 65),Z1038,(R u37 Z1910 37),(R u122 Z3089 122)⟩,⟨Z403,Z1194,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3519⟩,⟨Z612,Z1431,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3904⟩,⟨Z823,Z1658,Z2700,Z4040⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1066 85),(R u37 Z1970 37),Z3307⟩,⟨(R u42 Z469 42),Z1220,Z2256,Z3608⟩,⟨(R u78 Z706 78),(R u85 Z1487 85),(R u57 Z2490 57),Z3927⟩,⟨Z904,Z1765,Z2792,Z4075⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1108 85),Z2025,Z3327⟩,⟨Z521,(R Z1256 u27 27),Z2329,Z3666⟩,⟨(R u79 Z766 79),(R u78 Z1540 78),Z2613,Z3990⟩,⟨Z936,(R u100 Z1852 100),(R Z2853 u127 127),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z962 u27 27),(R u100 Z1862 100),Z2863⟩,⟨Z181,Z1128,(R u100 Z2042 100),Z3412⟩,⟨(R u91 Z541 91),Z1305,(R u62 (R u42 Z2341 42) 62),Z3691⟩,⟨(R u79 Z772 79),(R u63 Z1562 63),Z2627,Z3999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2909⟩,⟨(R u79 Z335 79),(R u85 Z1169 85),Z2061,Z3489⟩,⟨Z566,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u79 Z2412 79),Z3824⟩,⟨(R u79 Z810 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u100 Z2683 100),Z4024⟩⟩,⟨⟨Z88,(R u21 Z1046 21),(R u101 Z1936 101),(R u62 Z3178 62)⟩,⟨(R u1 Z411 1),Z1200,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3551⟩,⟨Z617,Z1438,Z2464,Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z4045⟩⟩,⟨⟨Z147,(R u21 Z1077 21),(R u101 Z1995 101),(R (R Z3312 u126 126) u127 127)⟩,⟨(R Z480 u14 14),Z1225,(R u100 Z2267 100),Z3632⟩,⟨(R u78 Z720 78),(R u62 Z1507 62),Z2551,Z3934⟩,⟨Z922,(R u100 Z1796 100),(R u63 Z2811 63),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4133,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u100 Z1867 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u100 Z185 100),(R u21 Z1133 21),Z2046,Z3420⟩,⟨(R u79 Z545 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3755⟩,⟨Z777,(R u91 Z1584 91),(R (R Z2642 u113 113) u123 123),Z4003⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨(R Z376 u136 136),Z1187,(R u57 Z2076 57),Z3496⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 Z1424 91),(R u79 Z2421 79),Z3868⟩,⟨(R u78 Z814 78),Z1649,(R u100 Z2687 100),Z4028⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1057 21),(R u101 Z1941 101),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u65 Z434 65),Z1206,(R (R Z2217 u105 105) u123 123),Z3560⟩,⟨(R u79 (R u78 Z647 78) 79),Z1447,Z2475,Z3915⟩,⟨Z894,(R u42 Z1729 42),Z2766,Z4066⟩⟩,⟨⟨Z158,(R u21 Z1083 21),(R u101 Z1999 101),Z3318⟩,⟨(R u78 Z496 78),Z1229,(R u37 Z2278 37),Z3644⟩,⟨(R u79 Z754 79),(R u62 Z1518 62),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3981⟩,⟨Z926,(R u100 Z1800 100),(R u63 Z2815 63),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u37 Z1873 37),Z2894⟩,⟨(R u78 Z287 78),(R u21 Z1144 21),(R u100 Z2050 100),Z3428⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1372 91),(R u63 Z2385 63),Z3769⟩,⟨Z797,(R u91 (R u79 Z1596 79) 91),Z2674,Z4008⟩⟩,⟨⟨(R u65 Z64 65),Z1033,(R u37 Z1906 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z396,Z1191,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3505⟩,⟨Z599,(R u91 Z1428 91),Z2437,Z3900⟩,⟨(R u78 Z818 78),Z1655,(R u100 Z2692 100),Z4035⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),(R u37 Z1960 37),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z459,Z1217,(R (R Z2222 u105 105) u123 123),Z3602⟩,⟨(R u79 Z657 79),(R u21 Z1458 21),Z2485,Z3923⟩,⟨Z899,(R u100 Z1751 100),(R u62 Z2771 62),Z4072⟩⟩,⟨⟨Z173,(R u85 Z1105 85),Z2019,Z3323⟩,⟨(R Z509 u106 106),(R u57 Z1242 57),(R u101 Z2311 101),Z3661⟩,⟨(R u79 Z762 79),(R u78 Z1532 78),Z2606,Z3987⟩,⟨Z932,Z1817,Z2838,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1880 37),Z2905⟩,⟨(R u78 Z293 78),(R u85 Z1159 85),(R u100 Z2054 100),Z3471⟩,⟨(R u79 Z556 79),(R u91 (R Z1388 u89 89) 91),(R u63 Z2394 63),Z3816⟩,⟨(R u79 (R u78 Z806 78) 79),Z1614,(R u100 Z2679 100),Z4017⟩⟩,⟨⟨(R u65 Z69 65),Z1039,(R u37 Z1911 37),(R u122 Z3090 122)⟩,⟨Z404,Z1195,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3521⟩,⟨Z613,Z1432,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩,⟨Z830,Z1659,(R u37 (R u21 Z2710 21) 37),Z4041⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1068 85),(R u37 Z1972 37),Z3308⟩,⟨Z473,Z1221,(R u100 Z2257 100),Z3609⟩,⟨(R u78 Z716 78),(R (R Z1496 u89 89) u125 125),Z2511,Z3930⟩,⟨Z906,Z1782,Z2795,Z4076⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1109 85),Z2026,Z3328⟩,⟨(R (R Z533 u15 15) u27 27),Z1288,(R u42 Z2330 42),Z3668⟩,⟨(R u79 Z767 79),(R u78 Z1543 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩,⟨Z942,(R u100 Z1853 100),(R Z2856 u127 127),Z4098⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
