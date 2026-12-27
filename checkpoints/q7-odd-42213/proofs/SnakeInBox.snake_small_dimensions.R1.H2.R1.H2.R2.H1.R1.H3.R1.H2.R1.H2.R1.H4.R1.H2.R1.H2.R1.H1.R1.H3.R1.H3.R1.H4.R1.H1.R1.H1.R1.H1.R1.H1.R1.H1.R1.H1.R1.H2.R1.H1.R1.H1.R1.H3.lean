import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2507254 : Store4 := (node (node (node (node (node (lf 57349) (lf 565315) (lf 1071983720075411622) (lf 3490135)) (node (lf 26939175837705) (lf 1044949476249731208) (lf 140203773255855) (lf 9664004112)) (node (lf 1351843) (lf 132506252353737) (lf 141304224768237) (lf 17046683678)) (node (lf 35737416622097) (lf 69825364451415) (lf 3359007) (lf 14362001475))) (node (node (lf 2483134469) (lf 125907840344261) (lf 1007723) (lf 3424613)) (node (lf 29139004497941) (lf 7315628109) (lf 141303419363565) (lf 286744)) (node (lf 1026915284114751620) (lf 14094467220) (lf 140204578693311) (lf 1335403)) (node (lf 1466419) (lf 1144037465621479638) (lf 3244331) (lf 117661166649416))) (node (node (lf 1543626759) (lf 47834057990151) (lf 110016824868412175078228012) (lf 3309935)) (node (lf 10256777031044682629126) (lf 7449862223) (lf 811091) (lf 17046683672)) (node (lf 876591) (lf 118211594469526) (lf 1157564759124345056) (lf 876584)) (node (lf 104465551376534) (lf 140752589553824) (lf 3440961) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 44535120453701) (lf 62129856897071) (lf 3416479)) (node (lf 1279072873654468628) (lf 62127843418185) (lf 8389615675) (lf 139648446742556)) (node (lf 7315234829) (lf 68725987057741) (lf 3178761) (lf 16912449588)) (node (lf 1564735) (lf 1062975421309026468) (lf 3457353) (lf 131956831289446)))) (node (node (node (lf 1335429) (lf 1614019) (lf 16175145191) (lf 3342685)) (node (lf 1543675923) (lf 1695949) (lf 9372022478413690945710) (lf 13087408144)) (node (lf 1351717) (lf 1728595) (lf 140754468831420) (lf 1335348)) (node (lf 35737416605713) (lf 52232641437727) (lf 3211559) (lf 15301640259))) (node (node (lf 4630814725) (lf 125907571875973) (lf 2056427) (lf 3359079)) (node (lf 10537312403) (lf 15906480325) (lf 132507057856689) (lf 524312)) (node (lf 56627600613383) (lf 52232641470487) (lf 1153061708313116862) (lf 16912769148)) (node (lf 1466515) (lf 53332690051153) (lf 3178801) (lf 13422649416))) (node (node (lf 10134560903) (lf 118211393167559) (lf 139104396091597) (lf 3441009)) (node (lf 1261021641035644936) (lf 14966989007) (lf 2056419) (lf 10469408796)) (node (lf 1532077) (lf 6241869907) (lf 3227907) (lf 17046683688)) (node (lf 12819341499) (lf 8634112179769926238370) (lf 3547567) (lf 15772418144))) (node (node (lf 40133852274697) (lf 1477220814650114056) (lf 69826438291503) (lf 3539325)) (node (lf 103914654638229) (lf 62127843385361) (lf 16980599003) (lf 524318)) (node (lf 15906218149) (lf 12839366271999406604316) (lf 3211543) (lf 13422362688)) (node (lf 69823350956079) (lf 1612349146651181126) (lf 3195211) (lf 16108052592)))) (node (node (node (lf 1597575) (lf 1613893) (lf 132506789388489) (lf 3408225)) (node (lf 12013707411) (lf 1053962173398220994) (lf 62129856716849) (lf 126453501706256)) (node (lf 29139809902597) (lf 1794259) (lf 1720444884832075838) (lf 1597603)) (node (lf 62125695639569) (lf 123710025195735) (lf 3375401) (lf 1925187))) (node (node (lf 13221601413) (lf 8412634141899923931268) (lf 62129722662957) (lf 3506535)) (node (lf 17044108140563) (lf 1695823) (lf 9445818464107210014928) (lf 14362001432)) (node (lf 15503515783) (lf 1540278906820018198) (lf 141304359002337) (lf 524328)) (node (lf 1387137825643986964) (lf 193520556818512) (lf 3473717) (lf 139651399532616))) (node (node (lf 11208417415) (lf 118210990497927) (lf 139104127590573) (lf 3539313)) (node (lf 153933305774088) (lf 13893165199) (lf 1859763) (lf 117658213859356)) (node (lf 1925295) (lf 6376087579) (lf 3326211) (lf 13422362676)) (node (lf 12550824091) (lf 1603340847750594596) (lf 3342661) (lf 126459138850916))) (node (node (lf 79791760605864921497911300) (lf 110514274869385) (lf 140203907735783) (lf 3441023)) (node (lf 10551960982613777399830) (lf 114912858284177) (lf 16846119099) (lf 14362001438)) (node (lf 4228259887) (lf 69825498701915) (lf 3424537) (lf 15435874368)) (node (lf 17114325167) (lf 131407277777095) (lf 3342667) (lf 17047576702)))) (node (node (node (lf 1089541) (lf 11953832472922519257092) (lf 1925227) (lf 3514795)) (node (lf 15944596496403) (lf 7315529805) (lf 13577312605488510795824) (lf 138548129792016)) (node (lf 55528894275589) (lf 14698569875) (lf 141304358985951) (lf 15033720928)) (node (lf 132503030849681) (lf 140202833862863) (lf 3506473) (lf 16912449603))) (node (node (lf 1105927) (lf 56630687899719) (lf 68726792429613) (lf 3342701)) (node (lf 47830433718279) (lf 5436465167) (lf 9445818464106941382832) (lf 876568)) (node (lf 1333091880732508196) (lf 122609976631447) (lf 17249050865) (lf 14362001448)) (node (lf 1466535) (lf 140752589668560) (lf 3277119) (lf 14362173526))) (node (node (lf 13745036271623) (lf 7896134315035445444742) (lf 9298240007368015970476) (lf 3187075)) (node (lf 102265051635858) (lf 53331750412361) (lf 2097384) (lf 10469859356)) (node (lf 3288703013) (lf 1126021967331868826) (lf 3482023) (lf 15435874356)) (node (lf 139100905906333) (lf 128108474179749) (lf 3342663) (lf 138553766936676))) (node (node (lf 109960357789828) (lf 1044949476249747652) (lf 140203907735727) (lf 9663873040)) (node (lf 303139) (lf 132505178579145) (lf 208915598884972) (lf 876574)) (node (lf 16040583343) (lf 53332690001951) (lf 3277083) (lf 16912449600)) (node (lf 175926223028272) (lf 1071984270166999238) (lf 3359063) (lf 175926223028272))))) (node (node (node (node (lf 155655) (lf 581699) (lf 132506789404901) (lf 3539287)) (node (lf 7674566190327676371080) (lf 647235) (lf 9372026984762366017742) (lf 9664102416)) (node (lf 1368227) (lf 123709085524113) (lf 140754468946156) (lf 327715)) (node (lf 62126769446959) (lf 52232909938719) (lf 3522847) (lf 14362894422))) (node (node (lf 4630618117) (lf 112713432342661) (lf 1941739) (lf 3457381)) (node (lf 29138736029701) (lf 7315496973) (lf 141303419363537) (lf 1335320)) (node (lf 125355399856260) (lf 14094467220) (lf 1153061709118554334) (lf 1925283)) (node (lf 3959857203) (lf 1144037465621479630) (lf 3260715) (lf 123158724870216))) (node (node (lf 2617434119) (lf 56630687883271) (lf 139104396091621) (lf 3342703)) (node (lf 14429642899) (lf 7449731087) (lf 811059) (lf 10469228572)) (node (lf 10994736881380318609442) (lf 122060220711062) (lf 3162371) (lf 1925160)) (node (lf 1531963) (lf 1859683) (lf 3473729) (lf 125359358771296))) (node (node (lf 40133852209157) (lf 44535120437257) (lf 69826572574799) (lf 3441021)) (node (lf 1279072873654419468) (lf 62128917192781) (lf 8523833435) (lf 1335326)) (node (lf 12685025453) (lf 53332555702301) (lf 3178765) (lf 17046683700)) (node (lf 35738356244511) (lf 1062977070777794724) (lf 3490121) (lf 138553901154406)))) (node (node (node (lf 1597573) (lf 1630403) (lf 132506789404873) (lf 3211615)) (node (lf 1812127763) (lf 1794253) (lf 1974385) (lf 109960827043856)) (node (lf 29140078370853) (lf 6107619411) (lf 2089087) (lf 524323)) (node (lf 62126769446957) (lf 69825364418591) (lf 3227943) (lf 15302418532))) (node (node (lf 10000343173) (lf 15369609413) (lf 1941613) (lf 3408231)) (node (lf 10537312389) (lf 13758931085) (lf 141303419347153) (lf 548888)) (node (lf 10846892702916925472774) (lf 52232641372183) (lf 1148555359906676926) (lf 17046683683)) (node (lf 29140480991253) (lf 1585320401457348688) (lf 3375413) (lf 15772221512))) (node (node (lf 11208302727) (lf 127007486189767) (lf 139104396091565) (lf 3457393)) (node (lf 153933305790484) (lf 16040730831) (lf 2056403) (lf 10469507100)) (node (lf 1925293) (lf 8255152219) (lf 3252619) (lf 524340)) (node (lf 12685107379) (lf 1876069) (lf 3178821) (lf 131956428636256))) (node (node (lf 40134926016521) (lf 1477224663142154248) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 846763051944411276) (lf 101553901283135817486237712) (lf 16980598971) (lf 548894)) (node (lf 15906349229) (lf 12839492372788972978204) (lf 3277079) (lf 14362001472)) (node (lf 69823350956063) (lf 1612349146651181094) (lf 3244363) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 55530505183301) (lf 15638241481) (lf 3440993)) (node (lf 14161191059) (lf 1679437) (lf 62129722499121) (lf 9664552976)) (node (lf 55528894308389) (lf 1728659) (lf 1720444884831944766) (lf 13422362659)) (node (lf 62126769446929) (lf 140202833862875) (lf 3408169) (lf 1597547))) (node (node (lf 11074183301) (lf 1630279) (lf 68727060930637) (lf 3539303)) (node (lf 47830433718291) (lf 5436465223) (lf 9445818464107210014896) (lf 15033171992)) (node (lf 26940786663461) (lf 1540282755446259734) (lf 17249067249) (lf 548904)) (node (lf 1387137825643986964) (lf 193520556802128) (lf 3506485) (lf 123159664394326))) (node (node (lf 13355901063) (lf 127007083520135) (lf 130307497500845) (lf 3359091)) (node (lf 10404369013426366930962) (lf 16040845519) (lf 1728691) (lf 123155772080156)) (node (lf 1532067) (lf 14967070931) (lf 3350935) (lf 14362001460)) (node (lf 16845856923) (lf 1603336999258325028) (lf 3211591) (lf 15301697636))) (node (node (lf 110510650499207) (lf 128107132035271) (lf 132507192058063) (lf 3473791)) (node (lf 10551960982613777399822) (lf 132506252353743) (lf 9372081034554964132026) (lf 15033171998)) (node (lf 7449468967) (lf 53332690034719) (lf 3473689) (lf 876608)) (node (lf 139650796044462) (lf 128108608413863) (lf 3359055) (lf 138554572243056)))) (node (node (node (lf 872488965) (lf 11953940559313576148996) (lf 893035) (lf 3539297)) (node (lf 29138736029715) (lf 5436448781) (lf 1657386792661942320) (lf 139647641436176)) (node (lf 88253503491431971867082756) (lf 14161584277) (lf 141304358887647) (lf 15301640227)) (node (lf 132503030833297) (lf 140202699612375) (lf 3522857) (lf 16913031292))) (node (node (lf 1543577607) (lf 47833655336967) (lf 68726792233005) (lf 3211631)) (node (lf 47830836371475) (lf 6375989319) (lf 1007715) (lf 1925144)) (node (lf 1333088032240467976) (lf 118211661586583) (lf 17249050849) (lf 15033172008)) (node (lf 1564839) (lf 123709957996704) (lf 3350935) (lf 15772336214))) (node (node (lf 22541666164743) (lf 8486430125394151096454) (lf 1957999) (lf 3219847)) (node (lf 119859250946194) (lf 62127843434569) (lf 2056315) (lf 15771861020)) (node (lf 3288702989) (lf 68725987057755) (lf 3514795) (lf 876596)) (node (lf 103916332482716) (lf 1062977070778040516) (lf 3375433) (lf 139653278580836))) (node (node (lf 9887797121270329483268) (lf 936859236700815496) (lf 140203773452495) (lf 9663922192)) (node (lf 319523) (lf 114912724066449) (lf 208915598884956) (lf 1925150)) (node (lf 1450033) (lf 69825498701903) (lf 3391773) (lf 17046683712)) (node (lf 175926223028272) (lf 1071984270166999206) (lf 3408215) (lf 175926223028272))))) (node (node (node (node (lf 9518817198302440767492) (lf 680003) (lf 15638257893) (lf 3178845)) (node (lf 7674638247921714299016) (lf 745551) (lf 8855513644349823500462) (lf 9664200720)) (node (lf 1466531) (lf 132505178546321) (lf 1153060609606910140) (lf 1335336)) (node (lf 35737416605737) (lf 69825364451359) (lf 3227941) (lf 15033172035))) (node (node (lf 2483200005) (lf 15369576645) (lf 1958123) (lf 3506533)) (node (lf 29139004465157) (lf 14027432133) (lf 141303419347177) (lf 327704)) (node (lf 1368103) (lf 1605780) (lf 1153061709118554302) (lf 16107044899)) (node (lf 3557187603) (lf 1144037465621446862) (lf 3309867) (lf 125357748158536))) (node (node (lf 4764917767) (lf 98530627489893313900199942) (lf 132507057823949) (lf 3375473)) (node (lf 14429642887) (lf 100949364644900102929432590) (lf 679987) (lf 10469269532)) (node (lf 1433773) (lf 1794139) (lf 3187075) (lf 16107044904)) (node (lf 4228341787) (lf 6913040483) (lf 3506497) (lf 126458870415456))) (node (node (lf 40134925950981) (lf 1477224663142154308) (lf 69826572574767) (lf 3473789)) (node (lf 88521223397525) (lf 62128917192777) (lf 8523833403) (lf 327710)) (node (lf 12684992677) (lf 68725987057693) (lf 3326221) (lf 548928)) (node (lf 69823350956091) (lf 1892455) (lf 3539273) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 1728707) (lf 15638257865) (lf 3318163)) (node (lf 10134659219) (lf 1794255) (lf 62129856946257) (lf 117657408552976)) (node (lf 24741763391493) (lf 5839151123) (lf 69826438225983) (lf 1335360)) (node (lf 35737416572945) (lf 69825364353055) (lf 3309863) (lf 15435874371))) (node (node (lf 11074084997) (lf 13758931077) (lf 68727060930661) (lf 3424615)) (node (lf 85771907383428) (lf 15906480269) (lf 141303419314353) (lf 1597464)) (node (lf 10847144907794593103878) (lf 1540282755446358086) (lf 17249067261) (lf 17046986878)) (node (lf 169328347856932) (lf 193520556818524) (lf 3391797) (lf 131954818023496))) (node (node (lf 13355786375) (lf 113812943986823) (lf 132507057627309) (lf 3482023)) (node (lf 1261021641035644936) (lf 14966972615) (lf 2056371) (lf 10469531676)) (node (lf 1433763) (lf 6241869851) (lf 3260675) (lf 548916)) (node (lf 12685107355) (lf 59930162274341) (lf 3227973) (lf 138553498501216))) (node (node (lf 40134926082057) (lf 1477224663142137864) (lf 110621361578709332567638062) (lf 3383707)) (node (lf 52231030431767) (lf 123709085573321) (lf 17114816731) (lf 1597470)) (node (lf 8707709976289488437388) (lf 1826911) (lf 3375385) (lf 15033172032)) (node (lf 11732696719070832476190) (lf 1612345298024710182) (lf 3260747) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 42336097181701) (lf 16175145161) (lf 3473761)) (node (lf 7748434236364146507923) (lf 5436448837) (lf 1657386792662171728) (lf 15771762704)) (node (lf 55528088969221) (lf 14698602707) (lf 1720444884026638398) (lf 13423108168)) (node (lf 91882494582086001678942224) (lf 123710025162959) (lf 3424553) (lf 16107044931))) (node (node (lf 13221666949) (lf 47834058006599) (lf 68727060930605) (lf 3178861)) (node (lf 17044108140551) (lf 6376005711) (lf 8892402629997261095088) (lf 15301640216)) (node (lf 22542605918217) (lf 12617996332616565440534) (lf 17249067233) (lf 1597480)) (node (lf 169328347742228) (lf 123710025113761) (lf 3522869) (lf 125358687682646))) (node (node (lf 13356032135) (lf 127008023109831) (lf 139104127393965) (lf 3252619)) (node (lf 10404369013426501148690) (lf 14966972559) (lf 137454121795762) (lf 125354795368476)) (node (lf 1053944579064430754) (lf 16846151899) (lf 3416479) (lf 15033172020)) (node (lf 9224227824150620029082) (lf 1603340847750348836) (lf 3227975) (lf 15772450916))) (node (node (lf 110510650499205) (lf 128106595147913) (lf 132507192058031) (lf 3506559)) (node (lf 123705863938193) (lf 123709085573265) (lf 2072701) (lf 15301640222)) (node (lf 7449600047) (lf 53332690001999) (lf 3490073) (lf 1925184)) (node (lf 175926223028272) (lf 127008828350631) (lf 3178833) (lf 139654083887216)))) (node (node (node (lf 1409359877) (lf 11953940561512599404548) (lf 909419) (lf 3375461)) (node (lf 29139004465171) (lf 6241755205) (lf 1657386792527724592) (lf 10469212184)) (node (lf 88255274378863047984037892) (lf 1720516) (lf 141304358887615) (lf 15302156388)) (node (lf 97318457409680) (lf 140202699579599) (lf 3162411) (lf 17046683715))) (node (node (lf 2617319431) (lf 56629748359175) (lf 110016382146554406048989228) (lf 3244399)) (node (lf 47830836371463) (lf 7449731143) (lf 1007699) (lf 16107044888)) (node (lf 1333091880732508168) (lf 122060220809414) (lf 141304224686305) (lf 15301640232)) (node (lf 1564823) (lf 140752589668512) (lf 3375425) (lf 131955757547606))) (node (node (lf 40133852209159) (lf 8486466157489704943750) (lf 69826572574823) (lf 3375485)) (node (lf 1286173) (lf 62128917192783) (lf 8523849851) (lf 131951865233436)) (node (lf 7315267629) (lf 53332555816989) (lf 3547567) (lf 1925172)) (node (lf 138551150198940) (lf 1062977070778040484) (lf 3408201) (lf 15435915366))) (node (node (lf 918820095555379332) (lf 1044945627757707400) (lf 140203773452463) (lf 9663963152)) (node (lf 417827) (lf 132506252353741) (lf 1711436586065690716) (lf 16107044894)) (node (lf 35737416622121) (lf 53332689936415) (lf 3490077) (lf 13422362691)) (node (lf 21475369008) (lf 1044962122311188646) (lf 3424599) (lf 21475369008))))) (node (node (node (node (lf 1106053) (lf 811075) (lf 128108608659657) (lf 3277149)) (node (lf 7674638256168252850312) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 9664225296)) (node (lf 1859747) (lf 132506252353681) (lf 140754468946108) (lf 426019)) (node (lf 62125695672361) (lf 69825364418639) (lf 3309861) (lf 15033983072))) (node (node (lf 4630683653) (lf 13490495621) (lf 1925347) (lf 3539301)) (node (lf 10182836931262867980292) (lf 15906513101) (lf 132507057856721) (lf 426008)) (node (lf 56628003282983) (lf 1761367) (lf 1153061709118423230) (lf 16107462768)) (node (lf 1532083) (lf 1843297) (lf 3326251) (lf 126457259802696))) (node (node (lf 4765048839) (lf 98531217785703672605851654) (lf 132507057823917) (lf 3408241)) (node (lf 13745439023113) (lf 14027448519) (lf 1666398938913718322) (lf 10469310492)) (node (lf 1417379) (lf 6376104027) (lf 3195139) (lf 16912449576)) (node (lf 11585104751532957909018) (lf 15504023779) (lf 3522881) (lf 15033262176))) (node (node (lf 22541666230281) (lf 12101424440460528091144) (lf 69826438291535) (lf 3506557)) (node (lf 88521223348365) (lf 53331750363153) (lf 17114833147) (lf 426014)) (node (lf 11611185293) (lf 68725718491165) (lf 3277077) (lf 1597504)) (node (lf 35738356146207) (lf 61029808136231) (lf 3162443) (lf 16107044971)))) (node (node (node (lf 1335431) (lf 1859779) (lf 16175145189) (lf 3375457)) (node (lf 10403094675) (lf 1794243) (lf 62129856946225) (lf 125353990062096)) (node (lf 55528357437477) (lf 1761491) (lf 1720444884832075870) (lf 1335363)) (node (lf 62126769446953) (lf 105785658228184424664121374) (lf 3326247) (lf 15436636262))) (node (node (lf 13221568645) (lf 15369543813) (lf 62129722662989) (lf 3457383)) (node (lf 1237015) (lf 1062963875027648652) (lf 141303419117745) (lf 13422362648)) (node (lf 15503581351) (lf 1540282755446358038) (lf 141304359002353) (lf 426024)) (node (lf 169328347856916) (lf 1585320401457348688) (lf 3424565) (lf 138551887888456))) (node (node (lf 13355835527) (lf 127008023060679) (lf 139104127590605) (lf 3506545)) (node (lf 153933305790472) (lf 16040714439) (lf 1859795) (lf 109961632350236)) (node (lf 1532079) (lf 6376087635) (lf 3293443) (lf 1597492)) (node (lf 16845889723) (lf 1603340847750594628) (lf 3293509) (lf 139653010145376))) (node (node (lf 79790579942186610048679940) (lf 114912455614661) (lf 110621361574202983892762670) (lf 3408255)) (node (lf 10551960965571011592206) (lf 132505178595529) (lf 17114816699) (lf 13422362654)) (node (lf 3288719399) (lf 53332690034775) (lf 3408153) (lf 15301640256)) (node (lf 17114325179) (lf 128108608643271) (lf 3293515) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 55530236715013) (lf 1080992019110461640) (lf 3490145)) (node (lf 1220629) (lf 6241787981) (lf 1657386792662171696) (lf 131951059927056)) (node (lf 55528894341157) (lf 14430134419) (lf 141304358985967) (lf 14362632278)) (node (lf 91882494649641645491191824) (lf 140202833862871) (lf 3457321) (lf 16107724912))) (node (node (lf 13221798021) (lf 56630151028807) (lf 68726792429645) (lf 3309933)) (node (lf 47830836387863) (lf 7449747535) (lf 9445818464107209818288) (lf 15435874328)) (node (lf 10920688686960707141640) (lf 122609976631495) (lf 141304358904033) (lf 13422362664)) (node (lf 1564851) (lf 141302345490593) (lf 3391803) (lf 126458199326806))) (node (node (lf 1122313) (lf 127008023044231) (lf 8855504637150434525356) (lf 3449251)) (node (lf 120407060603027) (lf 1712209) (lf 2105577) (lf 126454307012636)) (node (lf 1417261) (lf 14698569883) (lf 3449251) (lf 15301640244)) (node (lf 139100906021021) (lf 130307766132933) (lf 3293511) (lf 131956697071716))) (node (node (lf 79174032212100) (lf 128107132035269) (lf 140203907735759) (lf 3539327)) (node (lf 10805805200) (lf 123709085556937) (lf 1711436586065690716) (lf 15435874334)) (node (lf 16040452263) (lf 69825498701911) (lf 3522841) (lf 16107044928)) (node (lf 21475369022) (lf 131407143297191) (lf 3342673) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 13758963909) (lf 876643) (lf 3391845)) (node (lf 15944596496389) (lf 7315497029) (lf 132507192107241) (lf 245784)) (node (lf 94569074278532) (lf 1720468) (lf 141304358756543) (lf 15436374118)) (node (lf 131953275027628) (lf 1008928926708973774) (lf 3195179) (lf 17047249022))) (node (node (lf 4764803079) (lf 56630687948871) (lf 110016824881924623630434348) (lf 3285391)) (node (lf 10256524826167014998022) (lf 5302181903) (lf 1007667) (lf 16912449560)) (node (lf 1333091880732491784) (lf 122060220809366) (lf 17248952545) (lf 15435874344)) (node (lf 1368215) (lf 1153045214564843680) (lf 3408193) (lf 138552827412566))) (node (node (lf 40134925950983) (lf 1646665) (lf 62129856897103) (lf 3391869)) (node (lf 51129237069845) (lf 53331750395977) (lf 8389615707) (lf 138548935098396)) (node (lf 7315234853) (lf 68725718605853) (lf 3383707) (lf 16107044916)) (node (lf 138551150084252) (lf 1044961022799544484) (lf 3424585) (lf 15772467302))) (node (node (lf 113261375774854) (lf 1044949476249747592) (lf 131407143362735) (lf 10939924496)) (node (lf 811043) (lf 123709085556881) (lf 208915598770268) (lf 16912449566)) (node (lf 62125695688745) (lf 69825498701855) (lf 3522845) (lf 13423370312)) (node (lf 1597507) (lf 1071984270166769830) (lf 3473751) (lf 1597507))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb23fcc2390659 0xe7a3fdc23f06ea 0x134c1a981c10672 0x15c432b86128673) (w 0x144a3ffc3ad0ffb 0x12f4289480189ba 0x2016330861e9007 0x17e419948078c8e)) (q (w 0x33c404c56d0abe 0xcca406c3791017 0xe7419e480f86f2 0x204e33685f89023) (w 0x198432f48158bb6 0x13dc40cc611102f 0x10dc1b0881b875a 0x16c0308004903b))) (q (q (w 0x208626883fa903f 0x148a411c45d0a21 0xd411848258996 0x140c18e831f0886) (w 0x362413c31109d2 0x15b2072c0e5011e 0xcba414c32f1026 0x2a400b482b898a)) (q (w 0x20b618e831f006a 0x20be28184cb063d 0x19aa418c4e70a05 0x20d632e88338cda) (w 0x191a41bc2270641 0x125427b8839902e 0x20f605081ae9077 0x2dc407483f898a)))) (q (q (q (w 0x21062968830901f 0x1db2421c7610ec6 0xfa2422c7790a76 0x19842bd4847878a) (w 0x19842df457b8c22 0x212e29687789093 0x196c2f4484d8ef6 0x21462738506909f)) (q (w 0x19ac429c66d0c1d 0x194c26348558762 0x14b426c44c78abe 0x215e32b85ae8ca7) (w 0x2166317864d0bfd 0x1ad242dc4c107a5 0x17e242ec6af0826 0x217e196885390a6))) (q (q (w 0x1714430c6190c2d 0x7e4432c3b110c7 0x21a642485ac90cf 0x21ae33a8861075d) (w 0x143a436c24f0681 0x21c6196886f897a 0xc72439c6610c21 0x139c2824875843e)) (q (w 0x21e633685bc90ef 0x197243dc53110a1 0x15a405f487d8cda 0x15a610f8324817f) (w 0x191243fc3010781 0x220e31488818cda 0x15f2442c4430a11 0x8943ab48878ab6))))) (q (q (q (q (w 0x222e30783b09113 0xa1c2d2860d0bdd 0xb0c438488d8286 0x94400b42bf857e) (w 0x50c2a985a68587 0x21c6187831e8b4f 0xf4a447c8030659 0x19842d648918986)) (q (w 0x225622485089127 0xc9244bc6190b65 0x55244cc21f0152 0x21e4335489b83de) (w 0x7f244ec1fb10f3 0x82c161489f90d2 0x228633686288587 0x138c28948a38c3a))) (q (q (w 0x16962d28142914b 0x126c440c8810cd5 0x22a64408510914f 0x35e18c80d706b1) (w 0xcba18cc8791045 0x1bb400b48ab9006 0xd9407146ed8dc6 0x95412587a0915b)) (q (w 0xc3c0df833e915f 0x215e42b86629163 0x2841b284fb035e 0x22d632b86629167) (w 0x6d445bc85709f5 0x135408984db1173 0x22ee1b281b90e6e 0x44c0c7889f0369)))) (q (q (q (w 0x1da43d68737117b 0x1e9445d87af0a72 0x13541aa82910456 0xd400b80910ea2) (w 0x1b3c18f831d012e 0xc3c26c88b1105a 0x40c10587ab04b2 0x22c61fa83f300aa)) (q (w 0x22ee26e836509f5 0x14cc29c87c10f7e 0x1ef445e876a917f 0x16bc2ab8663117e) (w 0x22fe39c8113036a 0x47c460c0330649 0x8941ed83df02d2 0x1d4c05088bf0f6a))) (q (q (w 0xc9245fc4d90206 0xa4400b821f0156 0x230e41683110626 0x6ba462c8bf0da2) (w 0x15c14048c790d2 0xc3c19f48c985ae 0x12d422286b49197 0x6d40bd82d70226)) (q (w 0x18442d781fd075e 0x198c2aa85570b7e 0x25c2a082910cbe 0x14641aa84db09f6) (w 0x13541b2836d063e 0x6fc0dc869d067e 0xc3c35d86bf105a 0x23363538103074e)))))) (q (q (q (q (q (w 0xc7445e822b0d69 0x23462de81f6919f 0x7dc424c8490cbd 0x16b4330859291a7) (w 0x63c0d6813911ab 0x195c2e048d78226 0x236e0fe88d98b2a 0x64c04b88c703f9)) (q (w 0x237611283de918f 0x237e08481130d6a 0x1ad2470c3110521 0x25c01988dd117a) (w 0x87c29c86bd064a 0x239627884d491c7 0x19e419288c70d79 0x87c14082fb05f2))) (q (q (w 0xd9445b81ac918f 0x1ad446b86bc916f 0xb436088dd0a66 0x237c45b88c709ba) (w 0x1b0245bc8e30d7e 0xcb41b683770a56 0x13ec32e855f0bf2 0x1afc1b288b7097e)) (q (w 0x6ec35486a511c6 0x132c26c81250d4e 0x49445b84c5063a 0x136435286a9043e) (w 0xc4c18e48b78d4e 0x82c10f88b7002e 0x22de02a81030466 0x16bc19684c5035d)))) (q (q (q (w 0x198c2af85570bf2 0x25c1bb84fb0cba 0x1afc18f86c106ca 0xc4426d84e909da) (w 0x237e0dc84d4918f 0x22dc1488311118e 0x1ac4461869d0d4e 0x8cc105824f0496)) (q (w 0xfdc1f980550206 0x1afa45bc6bb07ea 0x63c1b286bd0a72 0x16f430781fd075a) (w 0xddc19685f90abe 0x1aa4352852b0d82 0x8cc46f83090376 0x16b40da48c789b2))) (q (q (w 0xf74471c5550212 0xd41d882310c22 0x25c18e837705ca 0xc7c28086c10d7a) (w 0x1364357852d0a72 0xde434f48e78996 0x6bc262832d11d3 0x157c2ab85f90b5e)) (q (w 0x13ec04b865d0cc6 0x239c35f8365063e 0xb3446384cb09b6 0x8cc105832704b2) (w 0x23400b45af80aa 0xc7418f833f006a 0x239e1878355118f 0x954187829111be))))) (q (q (q (q (w 0x40c10585af0d62 0x1aec1fa83f700aa 0x16be35383f3116e 0x233429c88cf0d79) (w 0x136418f80970d52 0x964352830f0512 0x15410585af0512 0xfcc45b83f507ee)) (q (w 0x132c41645af8d4e 0x1a7402a81030416 0x213c31d48cd8b5e 0x7a4427c46b050e) (w 0x2004287836106b6 0x155c32e867109f6 0xcb42fc85fd0abe 0x15041bb84dd0916))) (q (q (w 0xac4166852b0d82 0xc2418786b104b2 0x82c0dd81b909aa 0x1ae402a83a70466) (w 0x20b22abc6bf0d56 0x40c1058259061e 0x84413248cf80aa 0x157c19285db11d7)) (q (w 0x1af42fc80ab05ca 0x14e41bb832d002e 0x155c36083090626 0x6e4354852b09aa) (w 0xf94119820b0376 0xfd41fb80550206 0x23341f984d90d5e 0x233c12a86b1059a)))) (q (q (q (w 0x155e45b85af0d3a 0x19c42d7c6570bf9 0x7ea45bc32d0bfb 0x195c2ef48cd83d6) (w 0x9ac477c61311db 0x148a479c3b111e3 0x1ac33c48f589ce 0x23e632a854891ef)) (q (w 0x116247dc0050b42 0x23f61ed83df02d2 0x17aa47fc6570b29 0x7a423548f991f2) (w 0x240626e88010a1e 0x240e2aa865f09f5 0xecc482c81909f5 0x23e647c8286920f))) (q (q (w 0xcb2484c4bb07a1 0x7640aa490b86ee 0x44c1e941d783ae 0x15462a98550921b) (w 0x18022a9c1a709a9 0x44c09c46018c32 0x244627484d4921f 0x16b2489c4dd09f5)) (q (w 0x20641d9487390e6 0x245e43181f6922b 0x217c1d64919875a 0x246e43481f690bf) (w 0xb941d9491d835e 0x241648283ac923f 0x203c490c8530759 0x24961f984d89247))))))) (q (q (q (q (q (q (w 0x13e2493c4ef02a9 0x24ae0fe89299092 0x2032496c43509f1 0x24be374880d816e) (w 0x1b4406493180da 0x24d639786e71267 0x16642f1c6190bc5 0xb9409e826b126f)) (q (w 0x15742bb4939831e 0x24aa49dc0d10aef 0x1249ec18f085a 0x152e2a585498a92) (w 0x34249fc56f01a1 0x1b449c47ff8ffe 0x250e03380ce9283 0x9a2472c31511c9))) (q (q (w 0x169c321494580da 0xb5c21584b4928f 0x166e2ae859a9293 0x1b44a5c2e504d5) (w 0x15762ae85b4929b 0xeca47dc8fb0285 0x16840a1494f91de 0x254625d83ce8b43)) (q (w 0x13fa4a9c5eb050d 0x1b43a249559092 0x63c39b495785ca 0x192a4acc9570f5a) (w 0x256e30a864b8c9a 0x252a4aec36d0a55 0x9924a7c2e5129e 0x14b43ed495f91de)))) (q (q (q (w 0x14cc3f949618fb2 0x14e43fa49638a5a 0x3424b2c9630fee 0x19842b7496780ae) (w 0x20142ee49698b5a 0x25b60c7890e92d7 0x15cc2f0c64d0bc1 0xec24b8c0d112df)) (q (w 0x1a4340497391de 0x25c44a5497580da 0x1ff41d9497780da 0x11441ee497981a2) (w 0x25f625f851292f7 0x150e2a285430009 0x165a2a2c5bf03f9 0x26062b9897f8c9a))) (q (q (w 0x42408983df0fb1 0x261605783329307 0x249a491c3791245 0x136c4ae49278852) (w 0x197c30b84fb075a 0x16fc2e285550ab6 0xf7c3b7455b83fa 0x15c24aec1090226)) (q (w 0x261e2e085718cae 0x25c06549898196 0x2484485498b815e 0x139c292492186ee) (w 0x1f044078700931b 0x264625f850e931f 0x251a4c9c16b03b5 0x144c0ba846b03ca))))) (q (q (q (q (w 0x203437e49478a1e 0x7ec0f586ee932b 0x265e1258737031e 0x266606889690361) (w 0x28c4cdc06301a1 0xb944b9894a933b 0xdfc1bb86f092e7 0x268604b831e933f)) (q (w 0x40c105830f118d 0x231e1b6899f00aa 0x250445788c50f41 0x1dac3dd87bd0e72) (w 0x49408182330416 0x23161fa83f300aa 0x1e824cfc1bf1196 0x1dac3de87391282))) (q (q (w 0x17e440786e49347 0x16f44cb49a58abe 0x1eb40368994932f 0x203c37749958e8a) (w 0x265c4d3c55f0bf2 0x1b1a4cbc2331282 0x242c41f8309105a 0x157c2aa85f90b5a)) (q (w 0xb941d8860f0c22 0x8cc4cb872f0e6e 0x265e105832704b2 0x1cc43b4806d12e5) (w 0x265e1198995132e 0x25c603689711289 0x1d14172895f0761 0x25c18e821112e2)))) (q (q (q (w 0xb3419b88b1063e 0x8cc4cb899f1346 0x14e402a81250206 0x257e2ab8925118e) (w 0x135427488750521 0xec416b828092e3 0x157c192860f0056 0xa4400b85f9043e)) (q (w 0xc2418883131216 0x8cc105874312e2 0x34446483b0932f 0x183c2b68325012e) (w 0x238647089709193 0x1dd43ae896d0fd1 0x87c11288e10faa 0x232629c85911192))) (q (q (w 0xc2426a842912e1 0x23242af85f91216 0x93c12588c5132e 0x8cc10581b912be) (w 0xfcc02a81250206 0x2494463853907ea 0x16b40d748c58aae 0xcc46e48c78aaa)) (q (w 0x22f400b832512c2 0x23840508313043e 0x230c0dc86e112e2 0x1d244a087b10496) (w 0x21344b287630fe2 0x40c119820b118a 0xfd41f98055024a 0x249429684f50aae)))))) (q (q (q (q (q (w 0x232611783de918b 0x33a470c4c50661 0x257e0fe8941930e 0x24aa4b0c06d019d) (w 0x28c0684971831e 0x13e40bd8948932f 0x183c32e81fd0762 0x44c09d49498b7a)) (q (w 0x268e41686ca933f 0x40c10588c304b1 0x10ac27c48c380aa 0x26ae25f84fa9353) (w 0x16b432f89ad835e 0x26c630889af8aaa 0x14ac0d081e11239 0x26ce18884ed09aa))) (q (q (w 0x233e461824f119d 0x225e2ba8897035d 0x26d619988530761 0x1bba4b7c96f019d) (w 0x131449049b7816e 0x22ce26e83651166 0x8cc12589310ed1 0x248c37449318e62)) (q (w 0x24c446786cb06ca 0x1dd42ab82330ed6 0x15bc26d89029247 0x2841b280d109aa) (w 0x1da44d1806d0372 0x1cc4491824f061e 0xfd402a81030416 0x248e46287790aae)))) (q (q (q (w 0x1bfa498c22f0649 0x92c3d7806d101a 0x1efc3a385570466 0x20fc48549a3918a) (w 0x157c2aa85f90b5a 0x242a4dcc56d0ade 0x15642fc862310b6 0x6d42d585b10abe)) (q (w 0x84411287d90226 0x19c34c83050502 0x25944dc80d100ae 0x237242dc0a10fe6) (w 0x7f43ec85bf11c6 0x28442d818f117a 0x268c46782590dbe 0x154119820b0f7e))) (q (q (w 0x155c49183f507e6 0x216e46287470fda 0x267c4c1822b0fb1 0x15642d68597036a) (w 0x15bc2b982910aaa 0x28426a80d111ce 0x233c03686df0372 0x93c12a830f0f5e)) (q (w 0x82c3f6874710b6 0xfcc02a81250206 0x15662ab88c507ea 0x1b540688981133d) (w 0xc74363822b00da 0xa4404b890506ca 0x136c47388cf063e 0xcfc26a836d0852))))) (q (q (q (q (w 0xc3c45881bf0372 0x40c105824f04aa 0x155c1fa8055024a 0x132c43a485b8ab2) (w 0x239e30883b091c7 0x143c2d682b70aaa 0x44c33581b5128e 0x8944a486d50abe)) (q (w 0x122c1bb8157012e 0x1b840aa831f063a 0xa4427684f10a82 0x1b1436c86c711c6) (w 0x82c46182590da2 0x10a402a8103074e 0x1b0a2aac4db0996 0x1b3c363806d101a))) (q (q (w 0x8cc105882d0da2 0x92c26580550206 0x248c2ac885b0aaa 0xfdc2ab88c5025e) (w 0x14aa2aac3e507e6 0x1b161d385410376 0x1bc40f5837f1001 0x242c18488de905b)) (q (w 0x17e4335898f105a 0x1ec2416c3f50466 0x1c043a487c11266 0x12d421584f909ba) (w 0x16f432e81fd02f6 0xfcc119882d0abe 0x157e12582c707ee 0x42408983df0fb5)))) (q (q (q (w 0x12fc26e81ad0e92 0x5ec25a842b09f2 0x16ac2de865d03fa 0x19b42fc898e905b) (w 0x1b43d048c3905a 0x238e05088b301a2 0x6bc499c0970645 0x242c4c1c4c50612)) (q (w 0x16d633485c90b6a 0x8cc47185550abd 0x15bc2ab824b04aa 0x10ac27c865f0cc2) (w 0x15041f9817b096a 0xfdc16383a7118a 0x16d439c855909ba 0x5ec25a842b09f2))) (q (q (w 0x20b433685f903fa 0x23142a088c309ba 0x155c1638255074e 0x8cc1f983f507ee) (w 0x10e44a3455f8ab2 0x1c0c39c873d06ee 0x267a2dac41b09ba 0x242c3d087b500da)) (q (w 0x10ac1ed85b51306 0x16b432f859509f2 0x16fc2e086610cae 0x19ac46184dd0abe) (w 0x20b4245866d0bf2 0x8cc1f281250a82 0xe9c1fb83f507e6 0x95416382b1118a)))))))) (q (q (q (q (q (q (q (w 0x157e2ac85570496 0x1b142cac4cb0639 0x23141fb855f0a66 0x2564068455f859a) (w 0x14cc29585550142 0x155c12582cd07ee 0x1ce41bb87488b6b 0x22bc1bb87b0905b)) (q (w 0x20b44a288af8496 0xecc1d681e10b6a 0x177430881f703fa 0x95411985bf0ade) (w 0x16d62af82110aae 0xf743a4890d0fb5 0x6b436281090a66 0x136c25d84dd0856))) (q (q (w 0x197c27d84ff097e 0x16d433085ad0c3e 0x23141fb83f507e6 0x157c1088559059a) (w 0xc4c0d484d48b5b 0x251449b899e8b6b 0x2e42a4461f80da 0x17ac40586550166)) (q (w 0x1f4c3da828706ee 0x187c3ed871b0f12 0x19ac480454980da 0x252432d866d0c76) (w 0x17ae14384dd0bd2 0x1df43d487b1115e 0x122c12582b107ca 0x1d2441685ea8c3f)))) (q (q (q (w 0x187c2a487330e82 0x16d400b822f0032 0x1554362848b0a66 0x16b41b2836106b6) (w 0x4942ac855f0422 0x82c11983e50206 0xfdc1fa83f300aa 0x95416682b1118a)) (q (w 0x24d43a845498aae 0x155c11985490ea6 0x1d2a2a4c24b04aa 0x152649285491246) (w 0xeb404b893b0c35 0xcfc036836d063e 0x96418781bf0e5e 0x1b241b280550416))) (q (q (w 0x216c3b0875d119e 0x155c10582591162 0xfcc2a484d9118a 0x63c2ad455f80aa) (w 0xddc3b185330ebe 0x10ac26e84fc8b5b 0xc1429984b50ec6 0x6340c786830ebe)) (q (w 0x171433381fd02f6 0x16b41d686170c32 0x1d2c46786c906ca 0xfdc3a9875d0e5e) (w 0x6ec127854909b2 0x26b225ac3f30abe 0x207a27ec6670b66 0x1fbc395879d11f2))))) (q (q (q (q (w 0x87c14889b3105a 0xb5c1b683750502 0x15c05983510536 0x38407183b3075a) (w 0x15f430b80d10196 0x22cc27e86190aea 0x8cc0508365117e 0x93c1fb83f50416)) (q (w 0x157c2a489230aae 0x1b721a8c4b507e6 0x237417c86d5117a 0x25c01580330502) (w 0xc441138291064a 0x1b1c2da84d5002e 0x40c46783510aaa 0x248c0dc83f50416))) (q (q (w 0x157c02a854909b2 0x1fa21a8c4b507e6 0x1fc4299855b031e 0x2ac36d45499242) (w 0x89c2a48365064a 0x16d426a80170612 0xd4421487bb0e86 0x8cc08184b51246)) (q (w 0x13641fb83f50416 0x6ec0dc824f00aa 0x1d821a8c3f30abe 0x231426c83510ab2) (w 0x19b42c8435187e6 0x12e629c84b8896b 0x6b22a4c313063d 0x10b427b45559236)))) (q (q (q (w 0x74c0e884d48aaf 0x74e42983aa83a3 0x7be27781ef0a55 0x7f2277c19303f1) (w 0x19343324559831a 0x25b425f859709f2 0x1bf22adc42d11ae 0x5240ef455f85ca)) (q (w 0x220424b41dd83ba 0x17040fe41df8a1e 0x1b446d813c8afb 0x1dec3a4818f0f62) (w 0x47a2d6c1250fea 0xf6c1ef802d08a6 0x17ae17b82210502 0x16b42f5822511f9))) (q (q (w 0x4943a4855b0fb6 0x1fc41fa83f30206 0x1fdc3bd853f0fea 0x24941a887cf0a76) (w 0xf7c15483dc8b5b 0x16b62d686c08bd7 0x1d8a30bc2110649 0x166c09c45ad8b5a)) (q (w 0x19342b980ce8c3f 0x1b409e85978b2e 0x14cc3e5876d031e 0x494359824b0f46) (w 0x24942d6853506a2 0x1b1605b86f28cbf 0x1acc12a87b30cbe 0xd4449285ad0a6a)))))) (q (q (q (q (q (w 0xf6c11082588cbf 0x13b41488453067e 0x7bc29581550996 0xfcc02a820b0206) (w 0x14d43e483f707ea 0x197c1a889250b5a 0x1b143d941ef825e 0x24942d685350d66)) (q (w 0xcdc46f43f386a2 0xfd40f7851907e6 0x1d542ad87c3015e 0x1f2c3b6852d0f9a) (w 0x16b429a81250a66 0x7be0dd8351124a 0x1f2405088cf0da5 0x26240fe433786a2))) (q (q (w 0x1f2c0c7833707e7 0x14d4359876d0a66 0x197c1a889250b5a 0x16b429a875503de) (w 0xc820f7c351124a 0x7bc39d4337861e 0xd4449285ad0a6a 0xfd6336861c83df)) (q (w 0xfde1c581eb0a25 0x6c428cc4c307a1 0x4f44c080d08a57 0x1b409e455b80da) (w 0x197e45484968b5b 0xcc436dc4c107d1 0x207e22e850e8e57 0x143a335c3f50cd5)))) (q (q (q (w 0x195c338485b914e 0x10141e383fc914f 0x13e445a86209153 0xc541c8833c915f) (w 0x30c18b83409163 0x22d618783409167 0x22fe03680670d15 0x18a2461c21107c1)) (q (w 0x2dc374487d90fa 0x21f643e83e8918b 0x9a2467c2cf090d 0x11a444648d792d6) (w 0x13041f648df88ce 0x125c44183e891c7 0x23f640a826891f3 0x1922480c3c707f5))) (q (q (w 0x191424d491b8cae 0x249640384969247 0xf0249ac4bb07d1 0x195c310493b85ee) (w 0x1eac20a87e88c43 0x256630c86249293 0x216a453c8a70c59 0x1934317485b89ba)) (q (w 0x260e17983be8c5f 0x26261798395077d 0x18a24c7c3910779 0x10b427c44b5896a) (w 0x188e32686228c53 0x1eb22efc91b0bbd 0x17e2326c7bd0472 0x1341fe43f587ea))))) (q (q (q (q (w 0x216e22e885a8bf3 0x1248dc21104d9 0xe5c1a145518aa2 0x7ce0e481f29347) (w 0x145244dc1f11135 0x11740fcc1f910f2 0x126c2ef826a935b 0xfaa4d9c2e908ba)) (q (w 0xe5c19f49b9878a 0x26f60c789ac9377 0x1a5a4dfc45d092d 0x171a4e0c18f031a) (w 0xf141f645c78b92 0x25642ba49c38472 0x18b632b862c92b3 0x1dda32bc3c707f1))) (q (q (w 0x160a4e2c6850322 0xf5c28145838b92 0x272626e8510938f 0x249a4e5c4dd07ed) (w 0x2736294852708f2 0x22724e7c5c703f5 0x13ca44ec9cb03d6 0x109424444f38852)) (q (w 0x120e21284828913 0x121212ec20b04b9 0x82c12d4485884a 0xf2610783c884b7) (w 0x8c212cc20b04b1 0x109424342318412 0x115e2118456890f 0x48222cc42308b1)))) (q (q (q (w 0x40408f41218202 0x48e0808122823f 0x1102467c425119d 0x106c21f44418836) (w 0x10f620d843c887f 0x4b2095c0fb0255 0x80410d412d81f6 0x876100821c8437)) (q (w 0x91a122c2030489 0x3e408d42478406 0x11b620e846c8237 0x11ba10cc2010431) (w 0x1074235446f883a 0x47607c811c88d7 0xafa147c28f104d 0xd9448242bf870e))) (q (q (w 0x237e20e88de904f 0x122a7c54f0009 0x153400245478a8e 0x15362ce8142800b) (w 0x50a2cec59f0285 0x16dc0e341438b46 0x167e2f38286838f 0xa1a2d1c5e9050d)) (q (w 0x17bc14345b78bda 0xa1e2f882868bcf 0x1602162c5f30589 0x19b416245818cda) (w 0x71e33081c6858b 0x15fa2bac6190ae9 0x19642a6457f8b92 0x167e32c859e8a9b))))))) (q (q (q (q (q (q (w 0x16722a3c65b0a8d 0x196c2d1459d8cb6 0x161632a85848b47 0x17322c5c6550b15) (w 0x19542ea45c98caa 0x1631f80048b9b 0x16da0a1c63f0285 0x18342e745b78c7e)) (q (w 0x175630685d68b9f 0x179a2a7c60d0a9d 0x16ec2c745d78c1a 0x15962dd85648b1f) (w 0x5a106c20d002d 0x1e4c00b42098412 0x7fe0ff80168b77 0x5a105c20b002d))) (q (q (w 0x1cd400b420f841e 0x17a63c580168bcf 0x5a2f6c77f002d 0x1e6c00b45ef8ece) (w 0x17ce3cf80168be3 0x5a306c797002d 0x1e3c00b46198f06 0x195635680168c7f)) (q (w 0x5a32cc787002d 0x1a2400b465b8e9e 0x5600a8290802f 0xa42330c7110521) (w 0x44148400b8016 0xa4639186608023 0x16ea1e4c1070791 0x1c3c0ff45bb8e42)))) (q (q (q (w 0x83e083820e83ff 0x17a22f3c7050bcd 0x1c542f645e98e3a 0x17be38685ee8bdb) (w 0x17ca2f8c7290be1 0x1c9c30645f38e5a 0x186638b86188c1b 0x195231fc71f0c7d)) (q (w 0x1c6432c46558d46 0x196e384865a8cb3 0xa3a00bc67f002d 0x44c295428f8516) (w 0x198608983d48a57 0x19b608988910359 0x23ea33fc2270419 0x19b2344c1a50346))) (q (q (w 0xf42336c893100a 0x12ec2df86ad900a 0x44c216893d03fa 0x1c8e28c81ac8e23) (w 0x19a4331855d0c42 0x1cd6089842d09f2 0x1d3e1c983990021 0x115c3b3c16b0a0d)) (q (w 0xc9415484cb0eff 0x22323c1c82f063e 0xf4c20d815d053e 0x8e43ac478787a2) (w 0x8ec2a5478b8ea2 0x1e3e1978333061a 0x1e4e3af845d0eb1 0xee23bfc77f0a05))))) (q (q (q (q (w 0x1dfa3cbc39905e6 0x139c3cdc31d0552 0x188c1e8479f9062 0x6b425d88918b62) (w 0x24f621681130e6a 0x1c424e8c89f0359 0x12fc49e4711831e 0x2bc1a047358e6a)) (q (w 0x4542e58218927b 0xb741e883cf0b3e 0x12ec26f836105ca 0x192c31484ff093a) (w 0x16fc2e18805102e 0x274e0c7842d03fa 0x23ea4eac2e504d9 0x149a47dc1270252))) (q (q (w 0x116c24b49d789ce 0x276e092813893b3 0xa1a452c3711149 0x12524eec2dd05c6) (w 0x132c1a049df885e 0x278e04f80d093c3 0x148a4f2c3730759 0xec24f3c45b06da)) (q (w 0x7f24f4c49b0a1a 0x107424b49eb831e 0x3e409c49ed8836 0x19444f449ef81f6) (w 0x142b549e98c36 0x18dc22040c18182 0xdc41d6456b8bae 0x159e002856693e3)))) (q (q (q (w 0x9ea4f8c35d13e1 0x92440849f3849a 0x27de04c854e93eb 0x27e61e2845d07d1) (w 0x2c00880150bdd 0x106c20e849493f7 0x27fe21683ce93fb 0x106c21084f90fd5)) (q (w 0x280e26e86289403 0x13ea502c42109ed 0x15342d44a0789c2 0x167c2fa4197832e) (w 0x93c19e45f585d6 0x8642a885d09413 0x23d2505c201004e 0x8044a24a0d8a5e))) (q (q (w 0x107c1e84a0f8406 0x281620d8a049423 0xfb2053c567014d 0xb041f44567808a) (w 0x10c2b34a138576 0x285614a82188acf 0x4ea50bc3c5079d 0xb644a94a1980da)) (q (w 0xa7415083d49437 0x181c04c836a943b 0x287e4a985b70a96 0x2886210841d0a1d) (w 0x288e0f284e50a25 0x159a512c2a1079d 0x84419b4a27878a 0x28ae0f181f69453)))))) (q (q (q (q (q (w 0x9aa516c42b0a05 0xadc2874a2f80da 0x2842518c37b0762 0x10e427c4a118836) (w 0x28d60f281f69467 0x9aa4a8c95109f1 0x2240534a3785b2 0x28ee01b82089473)) (q (w 0x28f621c89091465 0x4fa51fc15d09fd 0x21b2520c11500c2 0x260409f4a43861e) (w 0x25c514498181a2 0x28ee0808a3a9453 0x11aa4fdc77513f5 0x15942fb4a458c7a))) (q (q (w 0xa6e14d807b05d6 0x2142175c4e50a21 0x5410545658a5e 0x291e0f586f48bef) (w 0x18de2eb86370879 0x254a524c64308d5 0x1ff406745cd8b9a 0x5f40c285a49497)) (q (w 0x11d409783fa949b 0x2c0088618949f 0x212528c7bb002a 0x23bc1364a5380fe) (w 0x171c51a48ef8762 0x16f4419851294ab 0x29662e381fc94af 0x16e40f64a5b8c36)))) (q (q (q (w 0x16e652d83ac83db 0x297612880c50681 0xeca52fc5c703ed 0x295c0fb48f191e2) (w 0x29862e081f694af 0x2982511ca231119 0x261c0684a618ae2 0x15cc2f0826c94c7)) (q (w 0x299e10b826894cb 0x143a504c30f1411 0x234c4894a6988b6 0x25664ac80d091a7) (w 0x2412535c21104d1 0x29be1bf8a6d89ba 0x8c2290c52109a9 0x24a40fb4a718016))) (q (q (w 0xdec1b885d69253 0x29d6187831c94e7 0x24f253bc09710e1 0x14cc26c493d8466) (w 0x1784119894494f3 0x21de296887694f7 0x1fc253ec3650759 0x29fe21284290a46)) (q (w 0x344540c7fd0761 0x92412885f69507 0x54008860c8bef 0x256c1d74a858fd2) (w 0x25564aa81fc950f 0x21240fe4a89886a 0x2a36039827e9517 0x82c08289110521))))) (q (q (q (q (w 0xc1413f4a8f841e 0x109c1e44a9180e6 0x9fc01782788793 0x2a5643a877e9527) (w 0x7ea54bc1790909 0x125a18cc4dd0632 0x192c1e889b90266 0x94406283429533)) (q (w 0x2a7618b820c9537 0x20c254fc4dd0a1d 0x7ac0fc4aa18892 0x121a552c37f1547) (w 0xaec1d84aa78596 0xf3a554c2d904ca 0x8c2555c213086e 0x284c1d84aad8552))) (q (q (w 0x2abe23683e89427 0x2ac615b82b307d1 0x18ec2364a139426 0x804132877c9567) (w 0xdf41d84ab58406 0x2ae61cd833c956f 0x142c1fc81ef07f5 0x2aee167825a83df)) (q (w 0x73c2794abd87e2 0x2afe1bc86e4839f 0x20ea090c2250241 0x77a41dc45d09ba) (w 0x9720efc45d09ba 0x137432f4ac1859a 0x14f4281465f885a 0x2b1622185029587)))) (q (q (q (w 0x2542563c64b0935 0x8e44d94951885a 0x2b26026825a9367 0xcba025c04b0bf1) (w 0x214c19745f9897a 0x13744134acb875a 0x2b3e25e8904959b 0xd0419f82cd04b5)) (q (w 0xfa2569c31715a3 0x145256ac45f046e 0x7ac1bf8ad788ba 0x126c4ad83b295b3) (w 0x241425e8aca95b7 0x486113812095bb 0x1fe248ac91509fd 0xd441fd48e391c6))) (q (q (w 0xde41d84adf87f2 0x10141e383da95c3 0xc92572c42b15c7 0x4c445441218242) (w 0x10141e38ade95cf 0x2cc05c855095d3 0x2bae4a982870f1e 0x118c11a82bf0589)) (q (w 0xfa215fc8331026 0xf144ff42c590b2 0x46c2c2895290b3 0x161612782788237) (w 0xc724ffc2110639 0x1a44d94aed844a 0x204c450872a9367 0x2bbe2ed826a8e57))))))))) (q (q (q (q (q (q (q (q (w 0xf42578c0c51169 0xc2c5654af3878a 0x2bde1ad836f15eb 0x10cc48f881909fd) (w 0x28fc0fe4af986c2 0x2bee1e384d4947f 0x2bf618e8035063d 0xee257fc0a10195)) (q (w 0x89c1924b018602 0x92c1fc4b038156 0x81c100890c960b 0x2c260b4811e960f) (w 0xc82585c2250649 0x187c3134b0d844a 0x2c3e2ae86268c3f 0x2c4619f82cd0681))) (q (q (w 0x6ba589c41514f1 0xe8a263c4c70b56 0x275a58ac341059a 0x103426c4b178a5a) (w 0x2c6e2c9813e9633 0x2c762d8862307a5 0xcfa58fc805160d 0x17841344b21873a)) (q (w 0x2c9645383e89647 0x189a593c40909b1 0x101426c4b298b8e 0x2cb629a84d89657) (w 0xcfa597c30f0679 0x115a598c33d00a6 0xc3c59844578552 0x2cd629f84d89667)))) (q (q (q (w 0xd0259bc44307b9 0x1b4479405180a2 0xf3c40384949673 0x2cf622e879c9677) (w 0x2cfe16b836d0771 0x20bc19283d709b1 0x110c22482309683 0x148c54b85269687)) (q (w 0x2d1e1878874968b 0xc7a5a4c3ed0f19 0x11dc294435786ae 0x2d362658b309697) (w 0x2d3e1c984ed06b1 0x140a5a8cb310415 0xa9c5a9c31d0996 0xc545984b55854a))) (q (q (w 0x18c42f18ab496af 0x23b42e04b5987d2 0x2d760c7849a96b7 0xb943fc88151569) (w 0x99255ac2050efa 0x11745ac4b5f91da 0x14525acc2070406 0xde41d64b6190aa)) (q (w 0x2d9612d833c96c7 0x7025b3c22514e9 0xc5419f4b6983c2 0xf7c58483da96d7) (w 0x140a5b6c4cf1613 0x2dbe27384430a5e 0xe8a5b8c5311061 0xde41964b738516))))) (q (q (q (q (w 0x148a5bac2050406 0x162c0964b77872e 0xcfc12b8a9c96f3 0xd1c1434a9d8686) (w 0xdc08f4b7b8542 0xf741ed816516fb 0x110c44285030992 0x5cc09548858a72)) (q (w 0x425bfc3e907da 0x26325c0c2ed05ee 0x7240aa4b839136 0x2e16283850302d6) (w 0x2a163f4800b1509 0x2ae2344c689035d 0xacc1234ab9862a 0x2e2621683d0970f))) (q (q (w 0x3f607c80fd0359 0x2032530ca610195 0x212406c06d0472 0x2862043c08701ce) (w 0xa0250cc0f901f6 0x4bc4804b8b860a 0x2e3621583d09203 0x1c6a437c86f065d)) (q (w 0xa04108822507a6 0x2c3207fc0ff01f2 0x133c46e471b861e 0x2e46238898c971f) (w 0x143a356c6ad0b25 0x1c1a5c9c4dd06ee 0x3fa5cac89301fa 0x19f43928305082a)))) (q (q (q (w 0x6340c7871300ae 0x3ec4f78a190276 0x16c4311859301f2 0x1c0c5ca870701fa) (w 0xc7a07cc6a10e16 0x11c40f740fb8612 0x3fe265832281fb 0xf0233ec0970c2d)) (q (w 0x7ac0fb46a18592 0x1c1e14b836a8e07 0x28c415984bd1215 0x3f620480fc8e17) (w 0x24ca389c9a10361 0x112c28447258422 0x27be453881e9267 0x1e5a50cc52f1721))) (q (q (w 0x283c35545378a6e 0x283e1878b208f2f 0x2b4a590c41b16f5 0x14c43cf4ad3801a) (w 0x15ae20d856a8f3f 0x2a2251ec1591479 0xe1c15f4a898316 0xe8414683a4857f)) (q (w 0xe9629688508743 0xafa442c40f1109 0xf1448642bf85b6 0x3e404f89f696f7) (w 0x22fc47b86ae93ef 0x254c2e48218917f 0x2e4608c81b091ef 0x2e56094805b0275)))))) (q (q (q (q (q (w 0xf025cbc2a90a11 0x2cc1984b998606 0x2e7611c8b9b861a 0x245258ecb1d0361) (w 0xfa25cfc2e5085a 0x2e8e1e28ba18472 0x282a5d2c4e709a9 0x3e406880cf0112)) (q (w 0x2ea6059832e974f 0xe3e2d1860b071d 0xf3a305c2390661 0x2eae2608213085e) (w 0x2eb61bf83790f81 0x2eb437883770e01 0x2ebe4298332975b 0x23d2350c6a10779))) (q (q (w 0x5cc24d4bb18a5a 0x20142954bb382de 0x2ed642a881e8a57 0xf4414f84311119) (w 0x22c25dbc0f907a6 0xe042874bb9849e 0xe0c1974bbb89c6 0x17641234bbd816e)) (q (w 0xe041c3888c848f 0x133c19145d981f2 0x2f0605b80ce977f 0x2f0e1d882970759) (w 0x251a5e2c53909b1 0x3e446f494781f2 0x23ee07c88fa91bf 0x150a3c3c0f90f0d)))) (q (q (q (w 0x3e4002454381f2 0x151e07c8546800b 0x152a2a8c0f90aa1 0x3e42a7454b81f2) (w 0x169607c85a48a9f 0x16822d3c0f90b4d 0x3e42a645a181f2 0x167607c859c8a9b)) (q (w 0x1e3a0a1c0f90285 0x3e4060478f81f2 0x288e07c8a228183 0x2932446c0f91119) (w 0x3e40cb4a4d81f2 0x282e07c8a0a832f 0x29a50fc0f9143d 0x3e451c40a781f2))) (q (q (w 0x2bae07c8aea9473 0x223207cc0f90d11 0x2a42f3468985b2 0xdfc4be891c978f) (w 0x16dc3034bc983d6 0x1542303c7070b6f 0x27407880f30082 0x181438380a501be)) (q (w 0x2f0c15b82870b3e 0x160420e83ad0762 0x1062e288610b7a 0x18f206fc23d07d9) (w 0xaf411d846b0a96 0x2232078c7f91216 0x1e02079c5f50312 0x1044098b7510e2))))) (q (q (q (q (w 0x2f2404b81f70b7a 0x7ac28a8801114a 0x6fc1ff404186fe 0xade521824f0313) (w 0x16063da81130e71 0x19da15bc40d056d 0x1060f5804114be 0x158206dc0db01d5)) (q (w 0x161a038c0710a86 0x4aa075c11d0a9e 0x126a08ec5a10b16 0xddc28a412b85ca) (w 0x2c00886588b0f 0xa1a383c7c9002a 0x130c1f54a5f8aa2 0xc5c061833e96eb))) (q (q (w 0x2f2e08981b09793 0xf3a5e6c4cd0a05 0x18141b448d791ae 0xd361a686058b3e) (w 0x6b40d7802501d5 0x13740d7876281d7 0x2fa5e7c4fb097e 0x53c0ed40bf8a8e)) (q (w 0xdbc4a9414f828a 0xac13d4bd186ea 0x10025e9c227064a 0x44c09f4bd5824a) (w 0x2f6626e882297af 0xf7232fc45d0cbd 0x4244614bdb8826 0x2ccc1878b649187)))) (q (q (q (w 0x2f7e21a888c97bb 0x99230fc61f07a1 0xc3c26a4be18472 0x246a5f1c4270852) (w 0xe2c37d491b80da 0x91e2a8824697cb 0x26160e082331309 0xf6a5f3c42d092d)) (q (w 0x2fa61ee8b7d96fa 0x2fae21384230296 0x1f2429f83070961 0x109c211842515be) (w 0x2fb60f586fa8963 0xd601a808f0415 0x52c0cf84b10339 0x52c0cf840902a2))) (q (q (w 0xc3c57e44b182a2 0x204c419888e97df 0x10942148b76911f 0x20cc40187f896ef) (w 0x21a40fa4bf19026 0x68c0d288fa90d3 0x6b4520813917e7 0x170421c889311fe)) (q (w 0x44c0fe892b0b7e 0x2fac3f687d509ba 0x5ec3c884190a72 0x1d0c25887df0eea) (w 0x1d740a8814b033e 0x6b209cc6bb09b2 0x8e447144198222 0x4e453c87f08f23))))))) (q (q (q (q (q (q (w 0x4e60a8814b033e 0x23fc09f81130eb9 0x1b43ea817b0b82 0x7843ba817b03f6) (w 0x10a420785250d76 0x52c0cf8139084a 0x67c245894902a2 0x238e09c81510296)) (q (w 0x1d0a433c2e510cd 0x273c32848e391c6 0x5440cf49cf893a 0x4e447184ad0296) (w 0x238e05b880a895b 0x252411c86bb00da 0x1bec3a1819f0916 0x1f7c09c81510296))) (q (q (w 0x12b43f88be50962 0x2f8c0d081ac895b 0x44c09f85931126 0x1eec20787d502f6) (w 0x1d0c35d806d095a 0x52c0cf848b1292 0x4e63ae813902a2 0x1420a5c06d027d)) (q (w 0x22843c8405180aa 0x15412d41519026 0x12c6230888c895b 0x1e4648784b51371) (w 0x183c25d88a11741 0x117417283b1176a 0x10c45794be386ee 0x7942df88fb100a)))) (q (q (q (w 0x7f43c8809b0146 0x10437d49bd937a 0x14b43f8877517cb 0x136429d87c90eba) (w 0x2fde409860a97eb 0x2fe65bf854f0b19 0x2fee3ae87110e85 0x14cc3f48bf50fda)) (q (w 0x1f525fec77509b2 0x2ff65fe8beb97d6 0x1d725ffc35b11bd 0x1fc45f2c77517ca) (w 0x2fec3ba4bfd97fa 0x14fc3f48bf50fda 0x2fac26c8bfd0f92 0x2bcc09983ea97d7))) (q (q (w 0x2a62099c8050c5a 0x198c33288a10c42 0x2e8254cc3c50cba 0x2ed25fac7f90982) (w 0xddc1d54bb586fe 0x205c3144bfb85ca 0x2e825fec4dd0c56 0x10bc44648839106)) (q (w 0x298c0fe4c018862 0x108c21485029807 0x22de45b881e980b 0x19c4260862d1741) (w 0x8e422e881f116e 0xdb448b83b0916f 0x12dc16b81e114fe 0x14943ba81390846))))) (q (q (q (q (w 0x109421484d70fe2 0x238a603cbeb0fd2 0x2ddc3dd86fb0472 0xdb40368c070f92) (w 0x1f7c3a1894914fe 0x135c3f887e90812 0x3012603c6bb17d6 0x1d72602cbeb09ae)) (q (w 0x1fb4604c7d50e22 0x1dd46038743180a 0x104c43387aa9817 0xdb43a1818f1816) (w 0x1fc429281e114fe 0x10942148beb09ae 0x1eaa433c775180e 0x104c2de87df17ee))) (q (q (w 0xc243ea81f7080a 0x1d743a184d50e22 0x1eec37d80b7036e 0x1fb443387c916ee) (w 0x14940f08427180a 0x10a45f584d70fe2 0x109e3ba8c07084a 0x1aea214c1130359)) (q (w 0x1bee5f28427884e 0x1eae0fe88d9027d 0x1a540c6875d0226 0x1dd437d87c9060e) (w 0x12dc3a187d500da 0x10943f48949081e 0x2fac26b81390846 0x101460441398d76)))) (q (q (q (w 0x1d0c60287ed17d6 0x96a211c1390eea 0x2fb418c404f809e 0x1d0c0c784230fbe) (w 0x4e43ba8c050fda 0x44c5c44139884e 0x68c0d64423878a 0xdec233850e884b)) (q (w 0x1a560138a38884f 0xcb208dc4390235 0x1aee11c830b0702 0x293231ac54d0c69) (w 0x61409f46fb8a9e 0xa741d94743821e 0xeca3aec2df04da 0x1dd616f8213144a))) (q (q (w 0x153a3ddc1e505d5 0x1b413647c980c2 0x1f7e18183ba8fab 0x13da3f4c30d0a95) (w 0x6c23f6c4df068e 0xd6c4ee47f19056 0x1542433c3ad0762 0x152a4a4c0b30172)) (q (w 0x138427c4a2580c2 0x2dde26e881e94ff 0x152a5c4c9dd0761 0x7942d24be58476) (w 0x24d44114beb83d2 0x24c6055893097db 0x207c5fbc4bb07d5 0xb941d54c0588ba)))))) (q (q (q (q (q (w 0x16c05c80cc980f 0xb0415a849a9813 0x303629889d69817 0x25242a882430661) (w 0xcb415e8a9e981f 0x5bc0964c11870e 0x4fa609c13b027e 0x11c09d4c1580ce)) (q (w 0x306624a87e6982f 0x6d260dc1130369 0x2de42d04c1d822e 0x307e09883fc96f3) (w 0x9600e8025027d 0x6d2610c5891825 0x138c1434c238216 0x309e2328514984b))) (q (q (w 0x30a60c3817f0b41 0x30ae0f181e70b41 0x8e4143858f0259 0x2dbc3af458f846a) (w 0x30b63b187570ec2 0x4ea60bc03f182d 0x305c19880430076 0xa1c14f849c982f)) (q (w 0x23ec1f5429f93ba 0x30c620183da985f 0x30c2619c451023d 0x4e40aa4c31878e) (w 0x75e09c81d682ab 0x2a44dc1391135 0x4e4008400b8272 0x5609c80148023)))) (q (q (q (w 0x29c23a7c1390e9d 0x4e42fb4a718272 0x2e1609c8b848bef 0x2e025c1c1391705) (w 0x22405f41398272 0x5fc24e4b818d56 0x196a237c49508de 0x63c24e4c358016)) (q (w 0x30e600a85f0986f 0xbdc17681390016 0x54008863e9877 0x4461a4c3d8016) (w 0x192c24b4c35802a 0x2c00a85e6987f 0x2dfe2b38b7e9883 0x30e2621c4bf0359))) (q (q (w 0x13ea61cc00b0022 0x10b41ea4c459886 0x14c40eb885087ab 0x311e05b8afe90a3) (w 0x275c4c682d3073d 0x312e0b285089893 0x3102626c0b70d85 0x11942884c418022)) (q (w 0x8e447e832c989f 0x7c60f88b8491fb 0x2752628c95b0935 0x9ea629c01d004e) (w 0x141a13dc2f70446 0x20e43144c558a76 0x20e618383c08c53 0x55262bc45d1269))))) (q (q (q (q (w 0xdb447e4c5988a2 0xf74154845891fb 0x31762a58bd098b7 0x26d262fc5c70ca1) (w 0x31861ba82dd047e 0x2b2a5efc43317bd 0x29940674acb86f2 0x318e2f0826a94cb)) (q (w 0x332632c0b70df9 0x972633c0b900ba 0x97613e8281058e 0x297a634c23913f1) (w 0x7a408e4c6b8476 0x31b64b480ca823b 0x117411c872b15dd 0x18d631a843c95df))) (q (q (w 0x74e17281d30ff1 0x2b9624a821115c9 0x8e43fc84bb0589 0x152c61542c5916e) (w 0x1a40c98c0298df 0x31ce17e83c098e3 0x297a531ca6303ed 0x2faa52fc243047e)) (q (w 0x7ac56b4c758a9e 0x31de173826a95af 0x32a162c45d0589 0x75c2834c79816e) (w 0x12544ad83b098f7 0x29a65348ade98fb 0x1f4263fc6010659 0x275a640c409081e)))) (q (q (q (w 0x275e273852505a6 0x22a2641c64b0255 0x1362642c233024a 0xb7450f4c878826) (w 0x3226225889a943f 0x30ce1ed8c3307bd 0x301645088331809 0x552645c9690369)) (q (w 0x58c2594c8d8896 0x11cc58244b38896 0x323e4be81b0960b 0x75c0ec84791705) (w 0x324e43c897c9923 0x3256225849f1705 0x144c28781e511bd 0x325e092899e91bf))) (q (q (w 0x29a626484db14d1 0x2e0a64cc647092d 0x22440d64c9b88fa 0x12144c648918856) (w 0x24964928af2993b 0x316264fc3790df9 0x113c2814c5989d6 0x328e2eb8bea9943)) (q (w 0x15aa5c4c5a71711 0x16c067456b8532 0x116c5748756994b 0x32a60368a82994f) (w 0x1422153c2a70efd 0x31660eb850718b2 0x76a64ec9d71939 0x51464d4cab8392)))))))) (q (q (q (q (q (q (q (w 0x140a428c70510a2 0xb9465442a7854e 0x15ae2b58b5c995b 0x25ea601c06d1805) (w 0x1f72228c4511896 0x107420f89ed1106 0x288444089ec9107 0xafc231892292f7)) (q (w 0x844619492385b6 0x23344318ae09897 0x9449b89d490c7 0x11f44804025803a) (w 0x12c622f84b09203 0x2962657c3e716b9 0x21940fe4cb1831e 0x32d608581ac9967))) (q (q (w 0xfca48ecc931239 0x63c4bb8ca90656 0x11ec4124c9385ca 0x224c4be81ae996f) (w 0x7d42de85bf1066 0x2c162058b049973 0x2fa5dec30b1779 0x80c12340bf8d56)) (q (w 0x32462978c90848f 0x2f7a252c4a51929 0x106c6004bdf8836 0x297e1018a5e9803) (w 0x163a258c41d0961 0x28844a3458f8476 0xa7e100829e928f 0x2b2a5dbca11176d)))) (q (q (q (w 0x80c2c74acb816e 0xa7e4f6829e8b1f 0x323264ac53b1631 0x75c283850909d6) (w 0x1b0442e8b2c83af 0x1ec420987da991b 0x32f61c58ad69977 0x91a266c4cd0381)) (q (w 0x10fa65fc46308ba 0x224c647443f8c72 0x330608881b0991f 0x16fc647c833191d) (w 0x323c2c84cc38b7a 0x7da647c1130b26 0x293409b491d923a 0x2e40e0854f024a))) (q (q (w 0x7ba09bc0af018e 0x33161e3840508f6 0x2c9a663cbf71045 0x60c2d34cc98a72) (w 0x1412666c18b1997 0x11c444d844b0966 0x12ce273852f1432 0x116c0e081e10a29)) (q (w 0x2bc1fe83ff09a2 0x20cc485832f0466 0xfea268c3771026 0x40c083872d08e2) (w 0x31e405b882888e3 0x333e44981b48a0b 0x44c645cc8b01a1 0x44c6674cd180da))))) (q (q (q (q (w 0x2662669c56f199f 0x20a406549998226 0x180c44987f09053 0x31e405b8cb10ade) (w 0x1f6c0898bad0e02 0x7ea3f8c3270fea 0x31b40d84cb19986 0x251a636c1a50166)) (q (w 0x6c425f8cc39462 0x224c419861b1846 0x44c2b7856d0aee 0x224c526854499ab) (w 0x153c48e81b503ca 0x33540688c0900c2 0x31b41bb87950fce 0x308a66ac8bd0226))) (q (q (w 0x32c42a78beb113e 0x18402d837718da 0xc340598828913f 0x153c5f58cb89053) (w 0x16c030889f0216 0x227e1bb8829031e 0x15d42e288cd0de9 0x342658c7d7031e)) (q (w 0x1f4c3eb8cb1113e 0xf943f88cd50f12 0x32c60f586e48fe3 0xfc404c8090195) (w 0x14143724cd58172 0x6d408c80f899af 0x2eec4464cd9983a 0x7f416e84910316)))) (q (q (q (w 0x21842df8bc30762 0x16ac2d988931066 0x24740f281e919b2 0x1d243a0873319aa) (w 0x33563a28327105a 0x2e1c66dc3490659 0xcba2eac5d50bae 0x175c2ea83490172)) (q (w 0xd245f5891c8693 0xeb45e183b105ba 0x224c409861b183a 0x3442b7856d0aee) (w 0x1d24416874519aa 0x1fc439987410e7a 0x97c1f283270a5a 0x14ae449852a8bab))) (q (q (w 0x7e42de8cbf111d 0x1b9a3f8c37703f6 0x91c66d488f83d6 0xec44a482dd13ba) (w 0x204c47f88611482 0x16f42e085c50172 0x20a40fe83f30b72 0x14b40c7876306ee)) (q (w 0x1cbc3ad87570e9a 0x97c1f285d50ebe 0x26022eaccc909b2 0x33443d64b878226) (w 0xde437a4cbf8fae 0x22f43d282e51952 0x2fac0fb4cd5997e 0x337663c86e499b7)))))) (q (q (q (q (q (w 0x1b9266fc61b0aee 0x337e1728cdf15c2 0x338666a87370e8a 0xffc2b9845b158d) (w 0x156c11980d1024a 0x63c4bb806d05ca 0x33843af872f0ea2 0x1f2a2eaccc90baa)) (q (w 0x32543e14ac7992a 0x32662958c9899c3 0x3382671c4bf189d 0x1362563cac7117a) (w 0x33963e58ce18a76 0x2602673cce10f45 0x63c0898ce700da 0x33ae67087c299d3))) (q (q (w 0x33ac6728ac719d1 0x33a6670873a958f 0x33a45638ce10ea9 0x33522eaccc90baa) (w 0x337c39b4ac7881a 0x2b1e5638745081a 0x1cbc2068c930ea1 0x1bf2563cac70ebe)) (q (w 0x1f5c667856f18f2 0x1e9266ac8bd1927 0x324c0c78cd51806 0x2fac6714c93881a) (w 0x153c60e8cd9035e 0x16fc05988331126 0x1740fe83f30b7a 0x1cf43a0873300c6)))) (q (q (q (w 0x32c40fd4cd58e6e 0x335406885750b8a 0x7dc0598c749963 0x224c2ba85bf0196) (w 0x18c02e8cd90b66 0x8ec05c88e098eb 0x224c4098cd9035e 0x31d4068856f0ada)) (q (w 0x1ccc658818b0306 0x238639b873d0e82 0x1c0158a530d01 0xa245aa82ad033e) (w 0x53c0b580ad18e2 0x21ec428877f0626 0x1d242738b710f3e 0x14ec39b878311c2))) (q (q (w 0x324c39d8745081a 0x300c3a8416b958e 0x1d7c397840d031e 0x5ae66485d502d6) (w 0x1af20cfc4e90efd 0x1a9c35286b5117a 0x4820b5ccc902d6 0xf6c61981690066)) (q (w 0x2e22090c22511ba 0x20cc30d8c231776 0x15bc2b685771126 0x7e406881e503d2) (w 0x482156c377113e 0x328a2eac405078e 0x32a428a8bc305b2 0x15b441983771776))))) (q (q (q (q (w 0x1b406885770c36 0x70c0be888c90a3 0x1b740aa835d1806 0x2f0c16c8c5908a2) (w 0x240464f8ca9075a 0x308c42889650fea 0x15bc2bb88930c36 0x1f9c393806d01a2)) (q (w 0xf1c27a87ad0f2a 0x70e574845b080a 0x63c4bb8c850ab5 0xab60c782ac90a3) (w 0x63c42889b707e5 0x70e2ea8cc90386 0xf7c44fc23314d5 0x49408485e11152))) (q (q (w 0x3442ad89810ae6 0x63c0368405078e 0x17546738cc919ca 0x70e0b584050386) (w 0x6ba2a9c3110aa5 0x1574419850f097e 0x20b41d8861b0c1e 0x3102470c3270e92)) (q (w 0x114422781550aa6 0x2404662852d0a06 0x1d1417288e109ce 0x2b7c39b8cc908b6) (w 0x1c142028ce90242 0x70e0b583c70386 0x33243aa88510ebd 0x10140908ce10ea2)))) (q (q (q (w 0x5ac1e381c30e5e 0x2184570869e8387 0xb9422d849b0c9e 0x1acc35e8ae9031e) (w 0x48467086af1992 0xf1c0e186a5080a 0x31441d8416b82d6 0x92c10f89fa8387)) (q (w 0x277413f8281068a 0x1842a881c305ae 0x1d944c0805700b6 0x26440d843458ee6) (w 0x186c307855d1066 0x143c27285a488a3 0x14ac2fd866f0692 0xeb45e182dd0926))) (q (q (w 0x5fc0c384510762 0x1d9412f83e5068a 0x44c63683770ee6 0x323c24689e882ff) (w 0x4b4487861f0b36 0x16c030854f0b1a 0x4b623281131302 0x123c248852b11cd)) (q (w 0x116c56f83c3025a 0x10341f28c6d02fe 0x4b608983770eca 0x16d457e8253151d) (w 0x4bc274831107fa 0xb2c17d8aa713f6 0x103426c85390ca6 0xd16054854882ff))))))) (q (q (q (q (q (q (w 0x1ddc27a812d1099 0x1d2c20684d90a72 0x1dba096c16b0ede 0xd263a5876919a2) (w 0x1362096c16b025a 0xd22228c4f5108a 0x13d409688451632 0x1ff4065412d82d6)) (q (w 0xde405b83b10693 0x1da417286e908cb 0x48420284510eee 0x4b46648405078e) (w 0x5ac354816b0e62 0x8bc46088c8825b 0x114641581ae82d7 0x123e27387671061))) (q (q (w 0x242a248c70b0761 0x1a7a2a9c203040a 0x444609461f8e06 0xcc415d82468e17) (w 0xf1c20388dc848f 0x1ff605b86e68ecf 0x17e61fb838b0bf1 0x60c0a1c14303d9)) (q (w 0x224c409845083db 0x32c228c56f0ada 0x23260f5891c90a3 0x2faa470cc630ae5) (w 0x20844c248e78316 0x143c0f0845b07fe 0xddc26884bd1006 0x7f2268c8331026)))) (q (q (q (w 0x254a410c1f711ce 0xcbc3c7830b1756 0xafe4098377057e 0xf4a473c2a50461) (w 0x153c4104901803e 0x294e0d181ae930b 0x7f2535c0a90cb5 0x312a553c1b502b2)) (q (w 0xb3c12c8269000e 0x101445483fb0466 0x2b1e12f87c3078e 0x1c8a5c4c55d1795) (w 0x63409f47238226 0x30ce04b87829757 0xa4400880150411 0xc8a625c22f0456))) (q (q (w 0x2c5388015041a 0x2612628c2910022 0x316604d80a300b6 0x26c05180b91309) (w 0x9ac1098c6a930b 0x814196426d84da 0xaf45224c638406 0xaf6199886f0f1e)) (q (w 0x291602e823b1015 0x3c2635c1131825 0xc2c5dd88a503d2 0x3c61bb82d915d6) (w 0xcba610c5471841 0xa5413440fb81f6 0x321605c8ca498eb 0x200a522c0b91489))))) (q (q (q (q (w 0xaf4437832f02ea 0x17e62fc86f2857b 0xc7c1a2867f0649 0x14ec59587828cff) (w 0x204c04b85f91007 0x44c3e145f99066 0x2b1a647c405027e 0x16b409f81250226)) (q (w 0x2f5c6754ac78e76 0x323c5638ce70baa 0x170447688ff0bab 0x4b419380c7130a) (w 0x1cec0c787c70f0a 0x176c62c85d4958f 0x2b1c2fc85bd0b22 0x1f2c3b6873b031e))) (q (q (w 0xc9c40187850f8e 0x1756664812d012e 0x3ea2fcc18f12bd 0x3ee4098377012e) (w 0x1cdc4c282e510c9 0xddc39987310e8a 0x186c2e3898490cb 0xb9447783b10402)) (q (w 0x288437780c706ee 0x2b1e05b83771066 0x21843ae80f10761 0x3c61bb8a210bc6) (w 0x1664609810b19b5 0xddc51080f10b8a 0x26c2a385890a9e 0x2b1c3ca87ad0146)))) (q (q (q (w 0x2e4419881307ca 0x10143b740f1818e 0x2efc609811312ba 0x23bc30d82110b36) (w 0x151c17285890762 0x3c43b287770ed2 0x28c04b83e510ca 0xddc4198a210136)) (q (w 0x3c607d80c70172 0x2fac47f810b026d 0x26143f885c103ca 0x2e4051854f031e) (w 0x19fc36e41378136 0x1b2a3f8c0a1012e 0x154c3f881370cfe 0x6ec08181310dca))) (q (q (w 0x97c20684d10372 0x288407d80b701e2 0x28404b88131066 0x1df462c40f186ee) (w 0x82a07dc7370f52 0x87c18983110522 0xc7c1258253044e 0x4de206827f0502)) (q (w 0xb5c09b80fb0f59 0x33c1d8805712ae 0x183c2b685bd012e 0x1624635821c81f7) (w 0xa742a185470b96 0x25344ea8bfb0476 0x183c2ed859100da 0x5fc02581368b13)))))) (q (q (q (q (q (w 0x133c1138adf041a 0x103418f8325068a 0x250c34285890ed2 0x1c3436587770e62) (w 0x25c1f280fb0eca 0xddc04d80a30142 0x261207dc0f10ada 0x8320bfc7a90efa)) (q (w 0xc4c1fe804b0206 0xc940178271099e 0x12e2068137063e 0xb943b482e502fd) (w 0xec416b804b0dfa 0x16f430780fb016e 0x4b41bb809701e2 0xaf2078ccc90baa))) (q (q (w 0x200a07dc8131066 0x314c05341379992 0x26d4197823b061a 0x23b430788130e9a) (w 0xddc17283b10c26 0x1cbc01387d4814f 0x23b405380b91472 0x1d3417283b10c26)) (q (w 0xb2c61a40a786ee 0x133c188821f15be 0xc7c192840d0096 0x29c09b87550ea2) (w 0x29e04b81370eaa 0x1d6c15f8ca710dd 0x20cc40983770e9a 0x184430788050ffa)))) (q (q (q (w 0x27c1bb82e50762 0x25c09b8755014e 0x9bc60f820c814f 0x12c11384cf0626) (w 0x5fe2068325063e 0x25c38480a70ea2 0x9be1088944814f 0x9c607d856d019d)) (q (w 0x7f40fb81e51499 0xafe664875e857b 0x29e078812d014e 0x139c2478c9b18f5) (w 0xb2e648889481e3 0x287a2c4c06d0bf1 0x33c1d88bc3007e 0xde44078bbd16c6))) (q (q (w 0xcac1d8403f816e 0x29642f2861b129a 0xcae172818f0b12 0x15dc067806d0e91) (w 0xc9c5d683b10c36 0x12e22eac701016e 0x10240eb819908ea 0xb9c4b287f50d36)) (q (w 0x1ec42ea82d705ca 0x4dc3e784f502fe 0x29c370872d012e 0x1c520ebc12d0142) (w 0x1c1438687270656 0x1c64078447581e2 0x2a0406740f18da6 0xde403682e50973))))) (q (q (q (q (w 0x1b0c36386cf016e 0x11d605084750dba 0x11d420484710965 0x25c09b80a101e2) (w 0xe7a078c52d1632 0x75a1cfc2890516 0x3c609680a701e2 0x186c2bb89610e5d)) (q (w 0x2c643a882e50762 0xde405b87630a5a 0x4dc3aa80a70dce 0xafc078812d012e) (w 0xc2c19740a781e2 0x1e3a15fc38103af 0x286a05ec54b017a 0x11d65e183b113e2))) (q (q (w 0x17c19980431271 0x9c012405f8476 0x22ac52c89e8804b 0x204c419805f1702) (w 0x94172886306ee 0xb941bb888b031e 0x1acc35286a90d7a 0x4b43608097026e)) (q (w 0x1a8c0bf4025814e 0x4b404b80250d5e 0x32ca012ccc9014e 0x12ca02fc2e5031e) (w 0x1aa402f86bd0812 0x2c6435786a30d4a 0x4dc35988e90a5a 0x29c012812d012e)))) (q (q (q (w 0x63c0c98680804b 0x140c0d38992814f 0x4b626681c10a0e 0x4de10682090639) (w 0x4400580150522 0x12ce28c842882ff 0x133666787250cd9 0x1756336867d0369)) (q (w 0xc7233ec5a71491 0x23540da467f8462 0x702401c13f0fe3 0x21a421448638352) (w 0xe7e1cf877e90cb 0x21a60da81a51415 0x20fa44ac3110639 0x311c282856f1126))) (q (q (w 0xb3412c45058142 0x41c23884010816 0x2bfa238c00f0206 0x2e92228c0a108a2) (w 0x123c1e481db0396 0x13520e5c31116de 0x41408382910622 0x28640e58c489157)) (q (w 0x32440a78b850397 0x2a8445583a7064e 0x22ae273850709ce 0x112e2258163096d) (w 0xc2457983f5065d 0x135431f80b70226 0x1a8c38284710e3a 0x2400781070dc6)))))))))) (q (q (q (w 0x10ac6488013020a 0x112c0ed8b6f1062 0x139c28583270392 0x2ec4164836d13ae) (w 0x72a0e4c8ab08ee 0x263423c850718f6 0xb2422541cb89ce 0x83405683228593)) (q (w 0xa4400a800b0022 0xc72191c44f1896 0xfd62818afd155a 0x28457f89691795) (w 0x11e6262890a88e3 0x18742ae88130852 0x204c41548ab8c4e 0x311c05b856d08e2))) (q (q (w 0x235620a84d888e3 0x65a470c8e101a1 0x20343d8419782de 0x2f32474c7010d82) (w 0x22460e081a11122 0x23be4e184b5133d 0x9aa49cc0a11915 0x103c53c495792de)) (q (w 0x1dfc154832492bb 0x31024b4c4e71062 0xf04350828f05fa 0x2e34561487f90fe) (w 0x133421484cb0986 0x4b7c113100a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(18,16980435031),(26,7342691439533838475398),(31,32156849829845669214598772023220833537783253606404),(32,572010483352510495),(37,127007553298580),(39,1035941177416278159),(40,118211594215559),(47,4169401061504159588393),(56,178283314408939000453610389508),(67,62870636581021727692275848),(83,79172421034033),(94,8052963392049551181626759591378948),(95,1106912743459221716996),(96,25994340227052891329839108),(107,1126021967331434643),(109,65893393982524857099894924),(111,13208332681418627137543),(114,102265387180181),(117,6247229765881803170348101124898822),(120,1139537705156648985),(121,1248986025796747394734326425294449235749904430),(124,6247244621162274576897000062631940),(125,68623971425745345577507974570825662468),(126,140203907670242),(127,16845930644),(141,1393944955634461165888940487110925186152833028),(142,2576128482599459764183561348112390),(143,11544076420),(144,1139538264443338953),(145,15302172804),(149,13577312605487772540976),(150,9445872480909761151126),(153,8539926918379562255679575762018345),(155,89070240841860),(156,1013429776953188487),(161,38085074311363110877102110),(165,10920801280799883427865),(167,12685009052),(168,15237474527328594370598),(170,102266259734690),(181,127558718603397),(191,14631420108),(196,1071984270166769815),(203,277330607695589446404731625488),(207,9445872508401713111244),(225,4169459609949992255536),(227,15385134030717125541914),(228,633902378470253106075827626037),(229,633902378470253125325133693090),(231,1144052860663316671),(232,124258908332187),(233,279805582297442758076450619465),(235,1540282755714834454),(238,16912982172),(239,38388006967749042118574128),(246,2555863416547921549635401885777950),(247,1148548762434330850),(248,9445881522749269598370),(249,139650796069038),(252,4685968442362645954608),(255,80273342496835),(260,887298196832829572),(261,896305396087570564),(262,950348591616016516),(263,124804368744580),(268,1459208065542299652),(269,1459221259681832964),(270,1459221259950268420),(280,1026932878649892996),(290,12027664488512367419398),(291,56826565860819630663410164219372421124),(300,963883583378350214),(301,1035941177416278150),(302,70126184003803232857030790),(310,3657466509065925752195006043365936717879115780),(311,12101951361616930218009),(312,172882053656816266858301087112749765427204),(317,8301958181607116439685),(323,15053020595190753755202),(327,1153060609002791112),(328,119860593524899),(333,277323052425788736680382013444),(335,1010270297401675909507230244912),(339,9445872513900076630225),(342,1416251146015577951320248078331387962582048788),(347,130857387614409),(350,14906410433264178700329),(351,1540300897656692758),(353,7933005284632488460420),(354,38387564200847579160395849),(356,633901773564607948892409405613),(357,77380661434357069687046301),(373,1720444884026376251),(396,38388006967746290789105712),(401,9335119980317432725660),(405,34155733464316877956522009),(411,14430011540),(412,8265145763751085457574),(418,1286291),(420,194065480204308),(422,262472305979617089645590052891),(424,127006949040225),(427,14698111124),(455,2555846082366163931527589801771038),(463,633901773896658352168356274390),(464,139653010940118),(466,17114833084),(484,15436906723),(490,13134644792563807584292),(505,292760365736050708),(506,9445872513899271176392),(507,14093884496542821785631),(524,1387137825644027909),(529,107599010140683813456879657),(530,169328750534692),(531,14093884496543895789647),(532,1387164214124494889),(542,13429734148748914294828),(543,15053101672080754704428),(544,13429788191944442740780),(549,77380587593335930254500013),(552,3468379728163981434902),(555,1080994217999245484),(556,1135039063399170220),(562,3579060207449779937300),(565,13503521126143398363182),(566,13503584177088541343790),(567,7464832944337904382840132212473897),(568,250092300902379941463010287641),(570,8032705751221024315005589015511069),(572,12618144956902162350131),(577,1144046262788341966),(578,1080995317645164718),(579,1144046262788145326),(580,1144045712428351662),(583,140754603188397),(584,945892588104301574292937302095),(594,9408979020804653916322),(598,1035941177416278183),(600,279808000370424893023302664236),(601,107605761626495690282967076),(602,2941225),(604,3579091732646768853000),(611,4501446951832146821140),(614,1878116500112842793),(616,124830151204883445431672919),(631,1441214007528112145),(633,1144052860663316666),(638,1927609366165757972),(642,3468379728164115685401),(652,1603340847750209572),(656,9408857413717297979570),(661,15385071001762416369684),(667,140203907621071),(673,1751936540138848260),(674,27917819952),(675,1769950938648330244),(676,1212563),(677,1787965337157812228),(678,1751958533056086060),(679,1823994134176776196),(680,1842008532686258180),(681,1540300898059345987),(682,292768064196722724),(683,14020088513050473963612),(684,175926222856209),(685,2693440830086247030804),(686,3547445),(687,1080917242319282206),(690,140204713058492),(691,1612345298024325127),(692,13758963860),(693,4103505915361204218939943414954009582511685673),(696,3449113),(698,3514649),(699,3547417),(701,2892061),(702,28186255408),(703,3547421),(704,1026938368556441637),(705,3547423),(706,8560329699926614810820),(707,14093884489946423287870),(708,4169292959168036282390),(709,3252519),(711,262470492369517729969126883367),(714,2056388),(715,163279154626568),(717,3547433),(718,1769972931565568044),(719,14352044320389790793794),(720,1783483730447679532),(721,14499618272979467206722),(722,1819512527466643500),(723,1842030525603495980),(726,10920801280799883444249),(727,3449175),(730,16779067539),(731,12876304794493026664514),(732,436900847075991600),(733,80273342496875),(739,3547457),(740,3252549),(742,12064648055249806393410),(743,3318085),(746,15385971721687890468900),(747,14942340130748496445506),(748,2576128491667288936085707345477676),(751,3023177),(752,3481929),(753,3514697),(755,80273342496808),(756,1026900988382969956),(757,1044961022799618212),(758,900800198816596040),(759,80273342496832),(760,1134987379439861884),(761,1143994578694602878),(762,2271892346101135253292025345753104),(763,65894390187793823386845316),(764,4169256917175804018696),(766,3137879),(768,3514711),(770,262472305979671133941301526556),(771,2515281262251981717995589676318748),(773,12618036865013211799574),(774,1080944183911415920),(779,1212485),(780,963850593599782998),(783,175930383802392),(784,3449189),(785,3481957),(788,1661896990164656229),(790,3449191),(791,3481959),(794,277331515939669825596911108140),(795,2271899778577775274351287710793772),(799,1035908187637710950),(805,3481969),(806,8855401035659521876039),(809,17114833128),(810,80273342496792),(811,1071984270167023814),(812,1008886589873487968),(813,80273342496820),(815,38388006967746293205024816),(816,13134568224770857803817),(821,3137893),(822,1878056574514536489),(830,277332120402588641210264829996),(831,1026936177453236356),(836,17614238560735380151456110419145769004),(842,20856405592772658254225414),(848,140752589545632),(854,1337628469735735332),(861,12618144960200965808201),(866,1008859098927800343),(877,1612349146651058246),(886,80273342496798),(893,2150098845719447346883892655210500),(897,175930383802399),(899,1008926177124515936),(901,732949363068061302342146899973),(904,4612194980714980483113),(905,1387224137508208676),(909,125908511432852),(913,13135468948546837192745),(914,14093426709),(917,15237506057473788264470),(922,563012082606710825),(929,10920927390935567114248),(935,1148541615004549255),(942,12987985061900783788040),(947,127008962584740),(954,107607384908447333017559113),(959,9445872513900076630220),(961,1153060608935755924),(963,59152694578462176571797440854736879652),(965,1035937871297044532),(967,983027757818548728225922727940),(968,33249260523574189116170278),(969,1080990362929848372),(971,180324806451241),(973,77380587633869428358938834),(975,9408979020254294057170),(981,292760366809907208),(989,1720444884026400827),(996,122406174390860263425384454),(1002,12101424440460393652249),(1007,1013431975439237265),(1012,14647106653327127003140),(1014,1711436585126060123),(1016,163281033789460),(1020,12618036868861838114889),(1021,12618036870511105556559),(1022,47832245674007),(1023,3579091739243838603272),(1024,1720444885033271358),(1025,1955571067137730707464),(1026,3416421),(1027,3023205),(1028,3468379737509561810964),(1029,3468379737509561810952),(1030,31133418915280303409061913),(1031,12618009843414641926169),(1032,1148536116574019782),(1033,3383639),(1034,2810185),(1035,3416445),(1036,3121505),(1037,4612235516962065334364),(1038,4612235513113774637133),(1039,14093884496544566927454),(1040,14906410433264648798273),(1041,14093884496544566927422),(1042,1153061708313116883),(1043,563017030140936221),(1044,423386195406520339),(1045,1540282755446104086),(1046,1144031959606616104),(1047,140754468831380),(1048,140754603188460),(1049,3383679),(1050,3137917),(1051,115462211010693),(1052,1153054010858799249),(1053,38388006967749042118557776),(1054,1387137825643929625),(1055,1387154318519672857),(1056,17114833132),(1057,129750828810292),(1058,141295566454848),(1059,1612349146651205702),(1060,3121473),(1061,141304357945408),(1062,141295700901952),(1063,2271904730338006202848682145497134),(1064,3468379728163712974868),(1065,2892119),(1066,210562987049040),(1067,3121461),(1068,13134644792563942072388),(1069,38388006967746292735410224),(1070,128099816112152),(1071,3579091739247999860806),(1072,3514721),(1073,104464745939091),(1074,30527775301251286213984297),(1075,1010265462141191375150966882370),(1076,762594036447008851421124919302),(1077,1724931989905834064),(1078,1040449725517078678),(1079,115465033918161135642271766),(1080,1761428),(1081,2892085),(1082,14094541001),(1083,140204713017532),(1084,3137857),(1085,140204712927420),(1086,1715931938080702534),(1087,9445872508951267115048),(1088,3137905),(1089,8486011239493997764656),(1090,16980517093),(1091,3514653),(1092,110514139856948),(1093,226505905651792),(1094,262470492037476332793191841836),(1095,69823350956084),(1096,5192923313624807457272428675637284),(1097,3416373),(1098,1794244),(1099,154484940881940),(1100,112713432014995),(1101,140200551743650),(1102,4686035992508765700127),(1103,1477290092405530632),(1104,3383655),(1105,2941285),(1106,1720444883154198590),(1107,3137895),(1108,127008962560166),(1109,883927575171213480640909844521),(1110,10478313637148706897932),(1111,196271215165548),(1112,123709756727494),(1113,14430027923),(1114,14430027926),(1115,38387896287281850478157897),(1116,4612235508163019046932),(1117,1711437685778554909),(1118,4169419059958408093716),(1119,109960826789897),(1120,13154689157),(1121,1062975421307985957),(1122,47833050980375),(1123,229251731570708),(1124,4685896368824883863572),(1125,14899929238),(1126,1441221704109391903),(1127,1144046262788087982),(1128,27649384510),(1129,572025878327337022),(1130,17181843657),(1131,32644723813290777401393160),(1132,2629929),(1133,19931865136),(1134,1044961022799585444),(1135,63473212966837899587181743815665393708),(1136,2951807853050911162376),(1137,3468379737509964488712),(1138,1017933926738911410),(1139,1026935627428962436),(1140,76774168810668620822274089),(1141,1477288985042165830),(1142,3449161),(1143,255046176679795866753950859272),(1144,3579082725450735730696),(1145,3579091732649990471688),(1146,1153061709319880926),(1147,262470492037476336092465086468),(1148,34156213174254881468891184),(1149,2150190453584585897409895756611588),(1150,67401414864653013114978312),(1151,3449129),(1152,13134536697922050924549),(1153,229256563998812),(1154,563017030140936284),(1155,563017030140919888),(1156,1603349094557589540),(1157,12618144956902162448454),(1158,13134536697924198768681),(1159,10920927384338698674214),(1160,1139534965237235890),(1161,208915733127260),(1162,563009333559525456),(1163,23689961534),(1164,436900847075991614),(1165,12101951365465422241817),(1166,4685896368825488023572),(1167,1585329197751697481),(1168,4685909894469455069254),(1169,4685981949314176983088),(1170,34156213174254881670037540),(1171,1148555905367113890),(1172,563017030878896190),(1173,563017030878896176),(1174,1711436586065731629),(1175,3579060201954436390920),(1176,15369216133),(1177,1153060609002537133),(1178,1612356293946564678),(1179,2695465),(1180,238710573406298120),(1181,1153045213423935648),(1182,118211593429015),(1183,228700096462856),(1184,176473294159880),(1185,1261030437330010129),(1186,12101392913613734617113),(1187,7748194942241286616875219410231340),(1188,15089828501747556081668),(1189,12101573072442572193800),(1190,99136086609449551411879961),(1191,4169401060404648001544),(1192,14021128846213663989828),(1193,14610298737421724516418),(1194,563009333223759920),(1195,2951807853050911178760),(1196,196264503443464),(1197,3023201),(1198,17114734821),(1199,292760365736050696),(1200,1261048030589820950),(1201,141304357945456),(1202,141295700902000),(1203,153940822007828),(1204,9445881522748598812820),(1205,2924873),(1206,89464680070542517336350758),(1207,1032535089387255468221387939881),(1208,4612235519711582363689),(1209,4169401061504159629320),(1210,79169736351753),(1211,34155733401264832295149588),(1212,3579082725447514095624),(1213,572019282264440880),(1214,1720444882952634419),(1215,3481897),(1216,1771072098453726330888),(1217,9445818456959444705440),(1219,2629913),(1220,9445818456958974943392),(1221,153941762547737),(1222,1153061709319880894),(1223,1153045214363574432),(1224,1720444884026638387),(1226,72542928378963724721504281),(1227,1261037034399662085),(1228,30527332525343722908581896),(1229,1261048029516038149),(1230,1261048031395127301),(1231,10920927384338228887560),(1232,1720341),(1233,1148541614467629206),(1234,15237447501881398329369),(1235,124828970009736943552217113),(1236,208923115102330),(1237,208915598639155),(1238,38387564200847577683836976),(1239,1878069770264682516),(1240,1589839394112970772),(1241,314470925933311835585707712529),(1242,3579091736498750930966),(1243,900767759061950487),(1244,1612349146651205670),(1245,1148541614467727510),(1246,778592301447606793123874149442235301790179489211496996885),(1247,13577375657532561612848),(1248,1080943079768596521),(1249,13208332683068834390054),(1250,1080943079701487657),(1251,9445872513899606876357),(1252,1720444885033402430),(1253,14093884498192089227295),(1254,77380661380303427791585442),(1255,4169450593402942373936),(1256,292763116193054756),(1257,309519165886913842518499532841),(1258,12101573072442572177416),(1259,1153061709319626942),(1260,1657456062096048176),(1261,1333157302144147492),(1262,123314603042287727034376258),(1263,13577312605488041033805),(1264,138003139313814),(1265,1261023840260128773),(1266,1585320401323122719),(1267,1153061709117513823),(1268,130568674500334762670415920),(1269,175929444278313),(1270,202317723689008),(1271,13245334269153927553118),(1273,7674777890300112208007),(1274,1148536116574019785),(1275,14942159953224739758086),(1276,13208440776058035019846),(1277,119860593524800),(1278,202317723689040),(1279,1720389),(1280,25503432811),(1281,1711437685778686053),(1282,208915598762076),(1283,208915598639163),(1284,127008492937417),(1285,2804229396311583113222),(1286,1148557009375576286),(1287,140202162643094),(1288,195720251220004),(1289,13209454080476299665487),(1290,1459210814321369092),(1291,1603340847884836932),(1294,1603336998922854436),(1296,210015244607582),(1297,519972560299795235629690440237428496515116),(1298,119988322751631005075972102),(1299,1612345298225651719),(1300,14428971029),(1301,175926223003679),(1302,140754468946029),(1303,12101424440460527869977),(1304,14094897809210108289103),(1305,1711436586065633325),(1306,175930383802427),(1307,12101501004952929615880),(1308,19949194611138482535448580),(1309,108312969494662),(1310,14021128846212858257453),(1311,14020966716625669070893),(1312,10920927381589449711621),(1313,127008023060630),(1314,423386198627786759),(1315,1026890540740255807),(1317,194065480204296),(1318,14905446628855839596585),(1319,1085495069049110703),(1320,981902380337037398),(1321,169328750534676),(1322,238052790771771),(1323,572024229194113086),(1324,29058670640),(1325,23689961520),(1326,118211594494087),(1327,262474421489161483201370275844),(1328,292768062317445140),(1329,292768062317428744),(1330,2951807851951399550984),(1331,12101519016052702380037),(1332,115461677083684204045934686),(1333,707147064107106356),(1334,572025878663118940),(1335,572025878663102495),(1336,8412697195593711812805),(1337,122408425186410819356295234),(1338,1761476),(1339,1761301),(1340,17114734824),(1341,15680628719115703754777),(1342,1585335794821480477),(1343,208915598770235),(1345,3579091732646768836616),(1346,1080983771162443888),(1347,1661881595122647120),(1348,563012082002829357),(1349,25569009712),(1350,8560226109437932347527),(1351,626461136084909589234153734276),(1352,8892375589155761168519),(1353,1044949476249747589),(1354,77380587633869427754811593),(1355,1080995317645164735),(1356,115154353777909426801123369),(1357,122060220735623),(1358,8523395679379461947524),(1359,1720444885033402462),(1360,1153061709319905485),(1361,4685968442362645839903),(1362,4685968444011913281567),(1363,11807303351597028188180),(1364,12987985061900918005828),(1365,13134644785966536564809),(1366,1067478469435760772),(1367,7424248318089935559899494610419758),(1368,1612345298024800335),(1369,14462814868921438027822),(1370,60450460408816211336028227),(1371,1585320400517718047),(1372,140202431144134),(1373,1076486768202145926),(1374,1076488417469587590),(1375,53332690001960),(1376,1035950524204638342),(1377,1139548160853377249),(1378,1153060609606951141),(1380,1035941177416278153),(1381,3579082729299630088217),(1382,572025878663118877),(1383,563003286044246099),(1384,8486470663288422318214),(1385,1035946125218201747),(1386,13208377720165357969481),(1387,115457101755155197461012511),(1388,115457101755155197662339103),(1389,4169459609949858037808),(1390,4612122919274464075798),(1391,1071984270166999137),(1392,1585320400987488287),(1393,129757876101316),(1394,111229698831694382343258181),(1395,127008962560135),(1396,130857387728993),(1397,465523892125557326400555437718122614956036),(1398,15369650377),(1399,314470925933311839435676106760),(1400,14430027911),(1401,1603340847884836900),(1402,3579091739248268337174),(1403,563003285842878486),(1404,563012082338472009),(1405,1126026915805282482),(1406,1720453),(1408,1153054010859307209),(1409,13490167941),(1410,1085494518957596873),(1411,1603336997177827369),(1412,1044961022799544452),(1413,15369576596),(1414,125908175888532),(1415,2924853),(1416,118211594543254),(1417,17114734793),(1418,76775054691296552574140566),(1419,140204712902846),(1420,17181761737),(1421,1873523836016951304),(1422,30528992813381748808515604),(1423,1878056574447427625),(1424,15053034108739421585474),(1425,1914069978505052168),(1426,1724939137335443526),(1427,17181843687),(1428,2924865),(1429,17181761765),(1430,17114661089),(1431,14899929286),(1432,122060220809351),(1433,14899929223),(1434,16175136993),(1435,9335137996365948010660),(1436,29319919473868721944338457),(1437,34156213174253781957345348),(1438,1143976435209003075),(1439,140752588628049),(1440,140754468774036),(1441,9335137999112780685444),(1442,77380661420845722727334094),(1443,14430085321),(1444,13208904638571102101542),(1445,9445881516150320914622),(1446,138003609215111),(1447,1148541614736162970),(1448,67103316034428948330987652),(1449,140754468831428),(1450,140754468610253),(1451,122060489285767),(1452,7379269648765816537155),(1453,2695489),(1454,13577312605486631624745),(1455,1896059428487610436),(1456,4685968444013859700798),(1457,1585320401323089951),(1458,69521425950599287018160262),(1459,15369691337),(1460,97867676172351),(1461,122060489285782),(1462,1044961021792911492),(1463,140204713058533),(1464,140204713017569),(1465,1144037465621381325),(1466,1612349146650796070),(1467,14093884498193834369118),(1468,32040297616812779986280454),(1469,13134545706772720951337),(1470,8707908163813707710629),(1471,108209708004949294739423255),(1473,9445881522748464136354),(1474,9445872513896787853474),(1475,30527332516336523653840904),(1476,15975335260535250034708),(1477,8892375589155626950792),(1479,1044961021792952484),(1480,11363649242107861958661),(1481,14093884498193632993367),(1482,10920936384940078211079),(1483,1153060606586691772),(1484,1153045213155164305),(1485,1540278906014343187),(1486,12618036865012607426579),(1487,4612194980717128286281),(1488,13208364209366475923529),(1489,13208364209366677250121),(1490,1148557008368713906),(1491,84627611602420354080899078),(1492,12617996332616565071891),(1493,10920765248154238066696),(1494,139652338819167),(1495,1589822351347335190),(1496,140204713033950),(1497,1657386790648406055),(1498,38387896287281850679427103),(1499,59152937974807478921969944492704645156),(1500,1040455223679312073),(1501,1720444884026613847),(1502,1540281106178498585),(1503,15235317908),(1504,1261055726500126728),(1505,193520556818509),(1506,16980517096),(1507,707147064107106344),(1508,14899929235),(1509,11363649242107862130708),(1510,140754468831411),(1511,14020912744350855430164),(1512,119687567288493311217205314),(1513,114362699792517),(1514,1071983720075411495),(1515,10920927384338698674184),(1516,14093884498193834369086),(1517,1062975421309067428),(1518,1035949974515990728),(1519,309519165997544756919495245870),(1520,12101528030949210136644),(1521,4685981958111478079561),(1522,119989097659022580941733892),(1523,13577366650333441073200),(1524,1062977070778040492),(1525,14905541226988472623148),(1526,945894393560868001294238400574),(1527,1761413),(1528,124826276812127629019258942),(1529,2150190453584401461496005454520324),(1530,108211478923908318638039113),(1531,1612356293946564646),(1532,7261357683376656222098046144528388),(1534,1616862093603905637),(1535,21104030009139818081447655068085469228),(1536,279807395833728110513388732462),(1537,2693517395128404353044),(1538,15237582624166085640230),(1539,12987016787982040137801),(1540,10330568516986596392967),(1541,1657386791655301168),(1542,1148557008301703358),(1543,8296352310013454361379438493581316),(1544,115465033918169381509677135),(1546,10920688686960572833809),(1547,103374078441400680801665031),(1548,13577884562641187070032),(1549,1387164214124421140),(1550,1387164214124453908),(1551,1044962122311188615),(1552,6003845802397697481859374094794756),(1553,1387137825308483604),(1554,123315119627687931564097602),(1555,14093884491595489198127),(1556,14610330271413866733609),(1557,14610298723676822274079),(1558,567521730286616628),(1559,487302628465916385529092530473523625476100),(1560,1085497268072390852),(1561,1153060608935755797),(1562,119860593524788),(1563,13577312604387119996969),(1564,1135026966690889852),(1565,9298172442926567202940),(1566,1035947774888738918),(1567,1914091971422289968),(1568,119860593524776),(1569,169333045501988),(1570,14020912673430140526628),(1571,10330568523584068886553),(1573,125908712800453),(1574,702609372504858647),(1575,14093884496544566591535),(1576,8412697195593711812756),(1578,139104999973052),(1579,13208440781556264263750),(1581,623994323909329235073576566948),(1582,2150175607069896720337864199553028),(1583,3023169),(1584,4169428084752130891798),(1585,188022797295683),(1586,1080925489058750487),(1587,10330568534578782437383),(1588,108203546837467422882717769),(1589,732949363068277481723545059334),(1590,3209972179398599802899),(1591,2150098845719631791801134055735300),(1592,4169292959166962499601),(1593,1153054010859167904),(1594,12101428946259380060168),(1595,12101501001654192971784),(1596,1261055726500126740),(1598,4169459615997507649616),(1599,1932095923027591238),(1600,132506788348004),(1601,15680241429890661425200),(1602,1261055727171215367),(1603,17181745353),(1604,9408979020804653572258),(1605,238710573137821704),(1606,1013379192102387736),(1608,9408979020801432109213),(1610,139103724904649),(1611,10921224648302719737864),(1612,279807698323486957053413761044),(1614,77380661434356521609183406),(1615,1080925489730412631),(1616,1153060609606852813),(1620,29319919473868719998050324),(1621,105016045437084),(1622,34155733495842073737371668),(1623,911158024868833601791323349031),(1626,1387137825644060713),(1627,9445881510652762808527),(1628,38386863053418397889331220),(1629,1144042406913278024),(1630,115457101755155196991250463),(1631,594280135007902627596433825812),(1632,11363433067675876753413),(1633,63477776521383864667660945580599287852),(1634,140203236565199),(1635,945894393560868001294238335014),(1636,16980517095),(1637,123616834497173789994262572),(1638,15089945617330784911409),(1639,1878056573507805204),(1640,3726571094801937276948),(1641,1265567024185417748),(1643,3468379744107638235156),(1644,762603104460553606615871422470),(1646,1261055727104106516),(1648,16980443361),(1650,1139542662690242656),(1651,1139538262496116808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507254,get4 s2507254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a4c2cb0f0369 0xc9c24787191136 0x2e0c16488f49327 0x224c4b742c988ee) (w 0x27c6074882e92df 0x1c0250cc06d1781 0x85c1e94a1b816e 0x11246284a1f822a)) (q (w 0x19fa524c28f105e 0x116c5fa467f95fa 0x2b1e17683b89503 0xee257fc08d0159) (w 0x20142594b8185ee 0x44c09f85931126 0x63c359875500da 0x10ac3e587c30e76))) (q (q (w 0x44c49c44b39062 0x2fee265867e971b 0x2bca252c4a516e1 0x2dc6089842b130a) (w 0x16c4108862316f5 0x132c66c8c13863a 0x2143404c499586 0xbc01882d500d2)) (q (w 0x84455683b911ae 0xc94179842b0952 0x314639b8a49105e 0xee4184836d19ad) (w 0x129e22484a70cfe 0x2d540b18489096d 0x53c33f81db0512 0x2b0c07484cb09d6)))) (q (q (q (w 0x314404b84a70a12 0x21fc39b84a50472 0x23ea253c3c50e0a 0x6940c686870d26) (w 0x1d0c09f813b0346 0x2142ae88bf035a 0xbc01882d50c4e 0x2ab41dc8af30032)) (q (w 0xc94179842b0952 0x44c26c8a49105e 0x6d2017c96f0b26 0x2dc456184cb1826) (w 0x129c089802f012e 0x1bda018ccc909b2 0x1b44b7856f1782 0x332401887a70e7e))) (q (q (w 0x84447e83b88063 0x2924192830905e6 0xc243fc42d5863e 0x8441dc831d06da) (w 0x1784517826905ae 0x3442b685731026 0x1ad403682d5012e 0x1e9426c8c810472)) (q (w 0x2d545fd44a78e7a 0x103c67042a7854e 0x13a44e388948953 0x141c1eb85948d0f) (w 0xc8c5a943d78a12 0xa4410643239896 0x132c6508011105f 0xc8c18e83451262))))) (q (q (q (q (w 0xf5c67043239896 0x1dfc13b859490ff 0x2c6a13bc93b0782 0x333c089819100ce) (w 0x23f6262860a8eff 0xeca471c38b11c5 0x292616f89c786c6 0x2eaa58dc17d03f5)) (q (w 0xe2c3794b5380d6 0x140c04b80fe9757 0xf145094c13999e 0x2c6e0f48b1a9427) (w 0x1bf20ccc19902a9 0x12f41624c519782 0x165428342c5916e 0x1c8c2658a2c8b2b))) (q (q (w 0x271a266c805099a 0x2ec05e472385c6 0x16dc1b540bd8f1e 0x10a4434866c86d7) (w 0x68c21445b78226 0x21a603089488f1f 0x265a45bc06113c5 0x8fc42349c780c2)) (q (w 0x204c24849e388be 0x282c5e544919066 0x314e51087ee945b 0x25b45d9878f1801) (w 0x16bc485478f986e 0xec451882b30ce2 0x6140fe4a3186ee 0x31ee5b6831c98b3)))) (q (q (q (w 0x3206287817508d5 0x9a2647c5430b95 0x1fe411c830913fe 0x13045bf833293ff) (w 0x1bba649c7f90472 0xd744ee4c9b86f2 0x2eea651c3b1075a 0x109c4a94bbb88ba)) (q (w 0x324c25e830b0b16 0x288445088130ff2 0x2e8c3ee4c939066 0x107460c4ca5883a) (w 0x5cc5594c198836 0x32945d189c30b46 0x99400f821c9567 0x26c2a84ba384d6))) (q (q (w 0x4644804ca58146 0x265c2a74901932e 0x32c601286b6994f 0x2512659c00b0419) (w 0xc3405f4cd58472 0x9be11c826e817f 0x17425d5cbab0589 0x22dc067821d1292)) (q (w 0xa04026827899af 0x337e04d882899b7 0x153a533c06314cd 0x90c1994ce38146) (w 0xc345d44ce98172 0x8e45ce8bf89753 0x1f7e07a87de97f3 0x3052675c8a71741)))))) (q (q (q (q (q (w 0x30cc66741918322 0x27dc4cd854e9867 0x5ee0bd83f29337 0x1dc43b482c50eed) (w 0xb143a44ced86ee 0x1cec39f882d0e8a 0x8e44554cef864e 0xccc51380be9157)) (q (w 0x18ac33783f70ff2 0x140c60984db0bf6 0x2bcc108842b0472 0x2fe45583d3143e) (w 0x224c47f864b0f1d 0xdbc2df85c10b86 0xb9402f81fd06ea 0xddc05f478f831e))) (q (q (w 0x22ae40686e8817f 0x1db43b887310d52 0x20343734a278ed2 0x1a9c3aa87510e5e) (w 0x322443b4c138eb2 0x72e19381c90396 0x21de40988a117f1 0xec402e80630c1e)) (q (w 0x2afc5fcc23911e6 0xf140e5874505ca 0x1cf439987050d4a 0x7260e48564957f) (w 0x1aac35a878f0d79 0x8e42af88f28f1f 0x327a2afc80d00da 0x2afc3c7855f0656)))) (q (q (q (w 0x1cfc19586b68abf 0x289c0e4855f0fc2 0x7244c984b28393 0x15342d441c9944e) (w 0x45c0f281e9032a 0x10ac1e881f703fa 0x252421f41958a06 0x25c50b80cb183a)) (q (w 0x240418e831f0422 0x18740ca84cb078a 0x324c2de856d0b56 0xf145fc82df05ce) (w 0x1ccc352882d0e92 0x13d439f87410e7a 0x2fa0cac48b064e 0x1ad436083c50226))) (q (q (w 0xb9e5f888d0817f 0x23a417381e11121 0xf1411c880b015e 0x1b447781250226) (w 0x203437a8327175a 0x224c26640bf817e 0x16346358593087f 0x28c13880b90a9e)) (q (w 0x33441bb806d0136 0x1e343e887e50d6e 0x2fe2458195017e 0x6563608be30d79) (w 0x202c0f080af1121 0x23bc1bb82e7024a 0x1f5c3fa83c50226 0x654195806d0472))))) (q (q (q (q (w 0x12ce19587e084e3 0x2fc67782710d6e 0x31a425a813e817f 0x9c620b8ce5031e) (w 0x8e403688e30de5 0x1f1439d87cf0d66 0x2fe51381c9017e 0x65629685390329)) (q (w 0x2fac52688db0e85 0x28c173854f03ca 0x1fd465f83770136 0x23bc09487950fce) (w 0x33bc19587d700da 0x289c0ca85390a5a 0x14e42594195817e 0x289c0ca873f0d6e))) (q (q (w 0x9c43e74195817e 0x44c036852d0a72 0x1f143e1873b0d66 0x2fe51380bf032a) (w 0x1e8c0cac0410ddd 0x6543d841c98f62 0x16c121880a84e3 0x72c0e442438172)) (q (w 0x16fa0e4c7a30e2a 0x63c3d281fd087e 0xab64de82ac8397 0x1cdc0e481cb0f59) (w 0xab20e4ca27017e 0x1eb41bb845d031e 0x72429685390f62 0x1df439b86af0226)))) (q (q (q (w 0x1e9c3d187a50f52 0x217a05fca27017e 0x2524143830b06ba 0x2fc609409f813e) (w 0x4a40938c48817f 0x18ac04b89c316e2 0x1ae4354896f005e 0x1aac29e86a50d6a)) (q (w 0x72620b8ce0805f 0x1cc2017c0bf005e 0x72e29e873d0062 0xb544b78097127d) (w 0x72c036853d094e 0x2fc0e4802f017e 0x105c01886b6805f 0x1f4429d8ce10ee2))) (q (q (w 0x1aba017c0bf005e 0x33843b484170062 0x2fc01787a50a76 0xc647186e6805f) (w 0x1a9c252806d0ec6 0x1cbc3c58ce1082e 0x2fc01787090ea2 0x2fe0f2888c805f)) (q (w 0x296a0e4c4e5176d 0x68c2aa41cb831e 0xab60c28a4d17d6 0x275461b83cd027d) (w 0x17844bf82e5031e 0x9401742d58c96 0xb9e02086fc805f 0x1b921e6c66d0a89))))))) (q (q (q (q (q (q (w 0x129e3a4843f8082 0x232a259c0971179 0xb9460c44cd872e 0x25c43f345458fce) (w 0x106c29685330fd6 0x29dc3dc455f8842 0x191c0c784968b53 0x14ae20e841b0a56)) (q (w 0x1f9c3c7c40914f1 0x1dca295c7730a56 0x14ac3e98b2b0abe 0x16a43ad87ef0e82) (w 0x146c58c452b8fba 0x284215bca09056e 0x108420d8113115e 0x63c20a87e68a37))) (q (q (w 0xb3c4958b2d04b6 0x6f458b85290fd6 0x106c4dd833d1662 0x1d0429a83970842) (w 0x29dc5c445a98ee6 0x2e9450881a10c4e 0x1d043e983c90226 0x2964328482d8eb6)) (q (w 0xb940c789fd1123 0x104c20787a90fce 0x20b428d87ea91a3 0xc3c26c88d10fa6) (w 0x1d043ad87730abe 0x14ac3dc87ef07ca 0x20b626687c68abf 0x2cbc1f2833b0b51)))) (q (q (q (w 0x157c3e3882d072e 0xcee29587ef0f72 0xee2295c4730cad 0x16ea2afc2f30a7e) (w 0xc3c59985a995fa 0x1f4a32bc7b91792 0x19bc3f38ccf110a 0x7e453b8515031e)) (q (w 0x1dcc3a0875b03d6 0x146c3e9482d883a 0xc74625875b0e82 0x7ac49448d1861e) (w 0x20b446887ea91b7 0xdb41ca83910df2 0x195e3dc833b0cae 0x16a2416c37f0df1))) (q (q (w 0x234618788b315e2 0x221403689730fcd 0x2882474c2330e82 0x95c3ee893f964a) (w 0x2bf418e80a90412 0xd9436c830f10e2 0x106c47487eb1036 0x107c20e84210e42)) (q (w 0x19ac50b48e98466 0x82412b87dd1442 0x2bf418e80a90422 0xd9436c830f10e2) (w 0x1084390841b1036 0x107c20e893e9037 0xec44ad854492df 0x1f7466487e705ca))))) (q (q (q (q (w 0x1f4c40d87eb12de 0x8cc3d4882d11d2 0x228c508481b91a2 0x20b620e8113108e) (w 0x2e2a451c18f11f1 0x24ac0c6869300ea 0x13643f385390fd6 0x1f4c20982291146)) (q (w 0x106c3a08773105a 0x8cc20f841d0842 0x24fa03ac24f0fba 0x1d42dd8bc906da) (w 0x8cc12782510fba 0x16a203ac41f083a 0xc3c03a88b314ba 0x195c3e3875b1036))) (q (q (w 0x1d63dc833b0d72 0x1fca19dc37d075d 0x30ba2d4c7cd0a7e 0xa8c03d46578962) (w 0xa8e1b28b9e80f7 0x39224ccc5f0931 0xc4418f8359039a 0xef4274850709d2)) (q (w 0x41408384d481cb 0x1a4e1c880e4839b 0xc7a451c2490679 0x23461878bef015a) (w 0x1b44cf816f027d 0x2f245a848e98226 0x2fbc1918395165e 0x201450b493f861e)))) (q (q (q (w 0xfbe1f783c892b7 0x832451c3951145 0x228c54d8bc91526 0x8361ca82ed0492) (w 0x1452451c06d1495 0x8221bdc37b08c6 0x32a231c0c50186 0x1eaa00ec0cf003a)) (q (w 0xe5c60647ab830a 0x19bc099867092df 0xf145bb845d03be 0x312c18e4133885a) (w 0x6040c185f483bf 0x169c31c84408303 0x17d617189de8883 0xc624b8c40507bd))) (q (q (w 0x279c1994973831e 0x2aca4c9c8130e56 0x2284555860b069e 0x15b415a88051026) (w 0x202c06789570ade 0xd3e11c83c507ca 0x42425f89a907c5 0x182a4d4c1b5035e)) (q (w 0x15b44498813107e 0x26f605080cb0ade 0x277e081810707f9 0x30d24f3c717049e) (w 0x2c9a4fec39d0736 0x103c5844a098a7e 0x139c18781cc9423 0x296e2968c9c944f)))))) (q (q (q (q (q (w 0x2a6e11c82e51369 0x124e21684931745 0x1b8a555c2a10c09 0x8dc1324abf83d6) (w 0xc5414842659562 0x40422183e08523 0x215c45d43e1820e 0x2c26163825a90af)) (q (w 0x1c74592c41311b9 0x41c08085ea96a3 0x7ea2f5c3dd08b2 0x2d6e0c7894d16b6) (w 0x2a3a5b8ca7317d5 0x4c20082550522 0x41c081800f0012 0x289e51386188523))) (q (q (w 0x2a3e351832b0e09 0x1864465898b10e1 0x7dc2e08571151e 0x245c17283b106da) (w 0x3c00980090d46 0xb542e181fc9317 0x179a547c06d031e 0x4c0e080af0b12)) (q (w 0x40c0078009020a 0x1c344c581e10d46 0x4040a385ea820b 0xa342794589820e) (w 0xc3c0a98bdd039a 0x262e22e8aa48bd7 0x1c8438785cd0489 0x2e262e882188b9b)))) (q (q (q (w 0x1c122c4c4130b11 0x14645c84b8b80c2 0x146608c8893100a 0x14642b78b8b132d) (w 0x41c0808b510146 0x2c925a8c1050e2a 0x1c22592c1070202 0x4045ed4b5196a2)) (q (w 0x63c4c04b8b820e 0x179c030870d1723 0x28c5c585e90232 0x4c5a8842b0cb6) (w 0x41438a800f0012 0x103401289e68233 0x1c3c4e9870496a3 0x17a439485ef0e42))) (q (q (w 0x122c08287150b12 0x274e00780090026 0x1c525c5c18f0e09 0x31e25a8c10516a2) (w 0x204c390870f007e 0x21842e085710b7a 0x4c3768a270b8a 0xfe27a800f0012)) (q (w 0xfac17180470b99 0x12ec2c3849b07d2 0x22941bd882308ba 0x464082803f0e5a) (w 0x22844e98b510c7e 0x170c32585bd1066 0x4c2f78b8b03f6 0x1cb201fc00f0012))))) (q (q (q (q (w 0xfc0f08a5b157e 0x122c2f789d316a2 0x53400780090026 0xe44279403f8d46) (w 0xc3c0e681530bd6 0x41659688ce808f 0x46620288a907f6 0x122c1fd810507f9)) (q (w 0x1c640a681070206 0x1c443844105807e 0x2400985ef039b 0x3a41e0437b801e) (w 0xa9c0568587972e 0x14ec148887114ea 0x103455e837b0e52 0x4642f481050bce))) (q (q (w 0x41c0a6803f0e32 0x24009848b0206 0xe545974105801e 0x268a148c14d090e) (w 0x1004148896f037a 0x1ca2148c103020e 0x179c082829106f6 0x40c24581190bd2)) (q (w 0xfc38c814d020e 0x41600780090026 0x14d446784d713bd 0xfc38c814d0916) (w 0x1b45e086e28523 0x2c6432885ed0aee 0x1a8c2f3818f17ce 0xa4422d81050e2e)))) (q (q (q (w 0xfc38c81190bd2 0x122c0818107029a 0x3c00480130bde 0x1ca464a802e8523) (w 0x40c24581190522 0xfc38c814d020e 0x1ca208cc1050e2e 0x17a401785e7039a)) (q (w 0x4641fd8405081a 0x41c08181050e2e 0x3c00480130bde 0x13743148496820b) (w 0x1c12083c42d08ba 0x2400985ef0e22 0x4c394865b001e 0x257a08cc00f0012))) (q (q (w 0x21c43768717016e 0x179c03685ef031e 0x2400985890bda 0x1c7424586a3001e) (w 0x4445f9414d8232 0x308c0d781b50b5a 0x16fc2e0889311fe 0x53404b865b03fa)) (q (w 0x18fc35187210e1e 0x63c2c485ed020a 0x46438e848b0bce 0x3c00480130bde) (w 0x76c07486a08233 0xf5c3438b410646 0x97c29d8ce1082e 0x4140a981470916)))))))) (q (q (q (q (q (q (q (w 0x41601f87190232 0x3d42c98191002d 0x196c0568c330226 0x179c2f487830d46) (w 0x9dc009800f0012 0x1c54592848b19c2 0x1c6408c853b020a 0x64c0fe4017807e)) (q (w 0x41621984f6807f 0xf3a08cc017026d 0x5dc243414784c2 0x28920a6c3fd07f2) (w 0x6940d18c2900b6 0x44c5e5890f0276 0x7361cb833c82a7 0xa4649681171885))) (q (q (w 0xca6260832917f1 0x2cc21bdc3951661 0x12f419843d78722 0x33c34a80d08663) (w 0x13de29880e48803 0x462298c09b0a8d 0x542a3ca850016 0xe4c2c4c2f70272)) (q (w 0x14d41de86a10782 0x17ae42489ea8b9b 0x26ac214462989fe 0x311234ac893102e) (w 0x31b2376c893102e 0x1e0a387c09b0226 0x17443b47159682 0x165c09f471d80c6)))) (q (q (q (w 0xdd411a880a8e43 0x208e1b083b28f07 0x1b425c487785be 0x14ae12a852a8973) (w 0x200a452c05704fd 0x243e3bd87f5031e 0x243a4afc4d9081e 0xcc091895f0a7e)) (q (w 0x243e3a48109012e 0x4fc4bf85c313d5 0x14fc3bd87f5031e 0xf64091495f80da) (w 0x257c26c8325006e 0x1d24084806d121e 0x2c2c01b812287b3 0x2db4576490f864a))) (q (q (w 0x48c4afc413044a 0x1ec4487c90f0066 0x25921ecc6c107b2 0x2e443bd496f93d6) (w 0xcac3bd49ab812e 0x1b043a483d90f9e 0x1f044d5887087b3 0x1d24084806d07b2)) (q (w 0xdc46043d98d82 0x24e406d86e09183 0x1b0418983110636 0xc7c04b8c8a81b7) (w 0x103c63d80db0637 0x1ec403683d90fea 0x243c0a4816502ce 0x4244608123023e))))) (q (q (q (q (w 0x184206dc6c10e92 0x63c0fa41658dda 0xf661e28b1c82cf 0x23061ba82d91369) (w 0xc3c01b80330641 0x36e06d87629357 0x274e1fc82d30679 0xb4e16782d30685)) (q (w 0x10e02e8043019d 0xd0e0368597133d 0x8722cbc0a10369 0x44c1ec49df852a) (w 0x1fc03c808487b3 0x53c07b8163001a 0x13ac07481db11a2 0xc7c28185090782))) (q (q (w 0xa941448bef155a 0xc3c53a867f0556 0x1fe1c88b6a80f3 0x26a2042c3c712e1) (w 0x10545e240f7902e 0x76e0ac81b482c7 0x148c0de83f11345 0x14a21f8c3970a4e)) (q (w 0x73455e867f837a 0xfc42658b4d1376 0xfc61cb85351632 0x14a455e82730771) (w 0x2d344dd81cd037a 0x9ce1cb85350996 0x9cc29381bd1195 0x9ce59683970a6a)))) (q (q (q (w 0x1d4a4b8c37714d9 0x2a4d1c24f004a 0xc92124c5f70492 0xbd461a45f78456) (w 0x7ac46949a985fe 0x289629a8cb69377 0x77a513cbfd13f1 0x14b458b89d70736)) (q (w 0x2d6a52dc30f0ec2 0x6f43aa83410466 0x78439786a704e6 0x1d7c3a88a5b0e96) (w 0x1364187840f0826 0xd0252dc7610a5a 0x6dc0de84d507de 0x1d8429684d909ce))) (q (q (w 0xfd20dbca5b061e 0x275c1cd8c35168e 0xc3c52d81b7162e 0x6de3b0852d09ce) (w 0x123c18e849f08ad 0x194c296850b1086 0x9dc19c43ef8ec2 0x12140bb814f01d2)) (q (w 0x139c2838b17081a 0x210c24f896907de 0x275c329898d0a16 0x1d4c01787610a5a) (w 0x226a13bc761036e 0x14b43848277091e 0x321c3a842778ec2 0x1d5437380b71536)))))) (q (q (q (q (q (w 0x275c1b68c350726 0x30b4227889b162e 0x1d643538843091e 0x1d4c13b83cb1656) (w 0x14b42858709036e 0x116c0c441b78ec2 0x49c6004189954a 0x192c4dc82eb092e)) (q (w 0xe141c688a11066 0x7ec0fc85bd0b86 0x290a13bc18f03d6 0x268c3a987550312) (w 0x1d840128c95081a 0x6263a881b70ec6 0x1d543ab853b190d 0x1d643c98ad904ee))) (q (q (w 0x7ec2de88330312 0x1d7c0c786e703d6 0x1d8c3b0874d02c6 0x1d2c3978751036e) (w 0x63c55286e68313 0x1d7a175c75f0f26 0x6dc3b18be3110a 0x62412f8761005e)) (q (w 0xce401287588673 0x8cc4ab43398ec2 0xc3c465833d015e 0x12e449e88f2870b) (w 0xb941c2c38506da 0xc3c0c4806d0ebe 0xe3619c87530e5e 0x1a9a1f7c0070159)))) (q (q (q (w 0x10c200438d871a 0x1a9c03687d50b5a 0x1cbc0c782e50e9a 0x23b4328859b0aee) (w 0x33241c644578c92 0x221417544858ec2 0x1d2c24287610e5e 0x15ca175c1b70ec6)) (q (w 0x118c06889e114f6 0x2bf41fa80970422 0x1b41878871063a 0x624397825f0e12) (w 0x1d4c1c6853905d6 0xbae35387610672 0xce617982fd1869 0x97c01780790ea5))) (q (q (w 0xbac3aa853b0312 0x1e21c6c3cb0ec2 0x64c4d940798a76 0xee44d486830e96) (w 0x1d7c162836d01ca 0x6dc3b187530952 0x1a9c3b0853b0312 0xe343ab82eb0eaa)) (q (w 0x6dc349893e836f 0x14ec384838d0eae 0x6de17587550ec2 0x1e21c6c0f50781) (w 0x1d6401287531656 0xbac3aa853b036e 0x6263b0818904be 0xef41e083911351))))) (q (q (q (q (w 0x137449541b781ea 0x105c1f8876305d7 0x1d2c245825f031e 0x1cbc0c48757085a) (w 0x223c18c43f589b2 0x63c1398763090b 0xfd459587590e5e 0xcf21fac74b0312)) (q (w 0xc541eb83b91612 0x127c19c83b8893f 0x16f4419880106da 0x97c0c481eb03f6) (w 0x1cba19ccb270dce 0x6dc3418339031a 0xfd43af82730ec6 0x2bfc56941b78e96))) (q (q (w 0x2bf450480ad0673 0x1d7c0db830f10e2 0x29920dbc25f07ea 0x63c24243f585d2) (w 0x121639787590312 0x132c5a68abd0399 0x2cb2421c397093f 0x6dc3a8493f881e)) (q (w 0x18840a3884692d3 0xf1432e86631142 0x268e12b8af0828f 0x45608a86ad1481) (w 0x1272356c40f09b1 0xd5426a4187830e 0x26a60468091067e 0x26ce1e3830f063e)))) (q (q (q (w 0x312c4dcc4451861 0xd261a483b293af 0x296e55c8b5704b5 0x2996031805d0a95) (w 0x1b464284010fa9 0x29b62238c308803 0x2f7253dc7fb1119 0x1b9a552c28d0722)) (q (w 0x20cc5f64abf95c2 0xff2569c45d1142 0x93c1e3840702ee 0x2dca0bbc483090e) (w 0xe7450643fd8512 0x13d40c4440788ee 0x100e201852a88ef 0x2a82241cc810a25))) (q (q (w 0x95c1a0452b8a5e 0x1fe43f48952941b 0x1d423f4c37708ce 0x191a550c30f14ba) (w 0xdcc446495b92b6 0xeb41ad88de86e7 0x20cc4bf861b0e86 0x20742b685730aee)) (q (w 0x26840684ad989ba 0xff61fe823095c3 0x82a535c0ab14d5 0x2cbc59988cb011a) (w 0x19dc2e387029613 0x1b9c0f58513162f 0x2bf44388b0906da 0x62426e830f0e12))))))) (q (q (q (q (q (q (w 0xdfc1d645138e96 0xfbe00683ee963b 0xd618e803506b1 0xcda1acc4ed1689) (w 0x29ac1924b45845e 0x2a863a88aa1043e 0x11dc36483650ec1 0xe5c3aa89fd1542)) (q (w 0x46a550c5130ec6 0xf4c4a28a671552 0x20142f0861b142e 0xf142b785730aee) (w 0x344036872e8237 0x8cc3ac811b012e 0x118c5788757141a 0xc7453582110456))) (q (q (w 0x1d6c3a68afd10e2 0x1a9c4fe82930e12 0x1b241ad8aa1061e 0x1d8c1cb875506ca) (w 0x23d208dc1890a26 0x139c2938b8502f2 0x2bf4584887082f3 0x1c2408d8945861e)) (q (w 0x1c2616c8ab68237 0x6da4fec52f02f1 0x135c33f41b78a6a 0x23ac19b44d7957a) (w 0x15dc47680cb012e 0x247c172861b0c26 0x1d8c3538a790ebe 0x135c057811b0a26)))) (q (q (q (w 0x232c11981b70eaa 0x144c3b18b2f1666 0x256c24b44d78ea2 0x118c521467f88ba) (w 0x229c4fc48eb844e 0x28c29848a795ae 0x12461bb84908a63 0x2c441a082751591)) (q (w 0x4f422d8bd484eb 0x1b424adc18f16ba 0x1d4c550c6b10142 0x2ace1f28ab2956f) (w 0x2dfa10cc01f0431 0x204c199832d0982 0x2d46374ac99142 0x2d42a54b518162))) (q (q (w 0x78c2a64b578162 0x3d45cc454d83ce 0x2dce1298c1e96b7 0x307a306c1190c19) (w 0x5c393425784ae 0x1c9e18a8910802f 0x121a488c8d90295 0x1eb25bfc4f3051a)) (q (w 0x2e163de87451432 0x27124a0c9411199 0x271645f813d1382 0x114c5c5cc4b07b5) (w 0x134e269831c9733 0x70444d845315c5 0x4c400b8c4b09a6 0x114e30680530022))))) (q (q (q (q (w 0x1dc0158bbf15bd 0x9e413e83050946 0x89453640778816 0x29b6449842889a7) (w 0x13fc0b882991119 0x28fc50381fd03ee 0x22dc642854a8533 0xec41ad86889747)) (q (w 0x2a7a344cbc3075a 0x5a0bac80102ea 0x58403d43e187c2 0x5861c984f680f7) (w 0x21fa27bc53b1681 0xc541eb487f8a76 0x2d0629d871487af 0xb22512c3991449))) (q (q (w 0x106c22042c98a5e 0x274e12a89d28883 0x230233ec41d0cf9 0x26c63648c1846a) (w 0x2f663180bc976f 0x60214bc2970c0d 0x1a41fa41418282 0x606036871c80d3)) (q (w 0x3ca1fac8930b6d 0x81419440f38282 0x8161008cd68283 0x13e214cca050531) (w 0x8844dc43298836 0x181e44d89cc8b6f 0x190c14383810905 0xd1c27d471d984a)))) (q (q (q (w 0x2c5c4e5434789be 0x273629f88389373 0x2cc22abc4dd0aad 0x14f42844a05872e) (w 0x2efe2078b34962f 0x23225e4ca650b41 0x1bdc18f8771012e 0xdb40b083530fca)) (q (w 0x1d6435083bd187a 0x3a443f41618a76 0xbb417982a71682 0x5841da80e5187a) (w 0x1cfa0b0c53b16aa 0x1f941fb866f199e 0x21fc43d84db0fa2 0x1d6404b80e918aa))) (q (q (w 0x5841e086f70ee2 0xba0b0c7b70a76 0x2d0427b82a782c6 0x161a0b0c7b702c2) (w 0x21c41ca8c3d16aa 0x1a4c38f8a75128a 0x4120b0c1610a76 0x8542eb4105853a)) (q (w 0xcbc07d86410616 0x20cc40982010906 0x85606281c081f7 0x9a2179c8a3123d) (w 0x2cd21a9c26b13be 0xe5c59743b5882a 0x2cb45998abc87ef 0xfdc29a83970a46)))))) (q (q (q (q (q (w 0x120c61d83b88907 0x120e14583970a6a 0x13de1cb85351701 0x2cb427b83f104b5) (w 0xa241fb8483169a 0x92419e43f7872e 0x14a426584ed1086 0x14d459681bd0a4e)) (q (w 0x1ca41cb88cb072e 0x2b4c2de43f787ee 0x13de23183408907 0x12c18f83111875) (w 0x1efc5e086fe8a47 0x2f5c2cc857510e2 0x1afc036818f0ec2 0x25c3d787470fb2))) (q (q (w 0x24344b58cd48b0f 0x21c419287bf0422 0x28243f18761078a 0x1ebc35f87470fe6) (w 0x1de42c380970fb2 0x1b45c387608b0f 0x1ebc3a387d90d7e 0x1d1c0c785878b0e)) (q (w 0x3d441c46418ef2 0x6345c686990dbe 0x1fcc2d485870ec2 0x1d1c3d7806d0c82) (w 0xe9c3bc87d90d7e 0x190664783528b0f 0x1f8c11c8b9d0252 0x25043fb85351656)))) (q (q (q (w 0x204c4bf85e10b5a 0x1c842b685730222 0x1e6437f80b71782 0x1ebc1e586bf00da) (w 0x1d1c2c38779031e 0xe4461c471f8ec2 0xc744a2822b072a 0x1c7c3df830f0e52)) (q (w 0x16a4356471f8b0e 0xe9c2c3871f0fe6 0x1fcc2d488d48b0f 0x1bfa2d4c587074e) (w 0x31e437f471f816e 0x16c12348398d7e 0x13140d2882b17e6 0x30740a98a41027e))) (q (q (w 0x224c409897f1796 0x20e42b7856d0ae6 0x63c12f87990fd6 0x1de408986bf0b52) (w 0x1afc38f87470b0e 0x10ac4df41538f7e 0x4243b383e30fc6 0x170c449864b036a)) (q (w 0x8940c789eb0b7e 0x1fdc3bc85a90e8e 0x1f642c38413165a 0x9dc37f415382a6) (w 0x54e0a98188848f 0x1bfc0f584831199 0x1fdc3a3818f0466 0x9e2241c5a907ee))))) (q (q (q (q (w 0x22c461d8c390442 0x1ca4209820d0906 0x91c3ec42218b0e 0x1fdc3cc845d0442) (w 0x54c3a385a907ee 0x2a4c27b82788443 0x8340a68c3b099e 0x1ca4206824f1772)) (q (w 0xfdc2d4848b0b0e 0x1f8c1108778841b 0x2d6a0a9c153041a 0x23340c8869912de) (w 0x2dec31385c70b36 0x63c3ec82110226 0x1b7c3bc8b0b064a 0x1afc37f87610142))) (q (q (w 0x1d1c0a980970b0e 0x148c2c3420d8b52 0x1f8a0a9c153012e 0x2bb20a9c153041a) (w 0x186c248420d8622 0x1542110c56d0aee 0x2f8c3d742478222 0xc4457d43f78fc6)) (q (w 0x55461c81a709e2 0xf1c3948a4f160a 0x328a241c5b709a6 0x54c3e644d397a2) (w 0x13de03687fe89e3 0x2c4c3af818f0b71 0xc7c04b84f70ea2 0x46c3b188cb06da)))) (q (q (q (w 0x148e057830f0a26 0x161e065886901a1 0x25522d4cb130ea1 0x208a34cc1850872) (w 0xdd41b7828713ba 0x2684065476790ce 0x208e28987628fff 0x20e628985a90ec5)) (q (w 0x9aa0bac37702e9 0x18f42d18a6518ea 0x1b9a236c46d0c76 0x63c2d1c753113a) (w 0x14fc3b1875f0a26 0x11dc3b084d9165a 0xfea23bc72f0e96 0x1d0a289c40d13b6))) (q (q (w 0x116c289875104c6 0xf445f3849d0786 0x1884325875907aa 0x198c33281070b36) (w 0x10b4496810f0cd2 0x46c2d1410789ba 0x98e3b18189031e 0x8445f38807079d)) (q (w 0xf0c1ff831d08b6 0x94c5b98131099e 0x2c0c20683450cb6 0x6241b286c9085a) (w 0x193c4308abe879f 0xf3c3a882e5093a 0x1d4c0c78189085a 0x2dc2fc43cf8236))))))))) (q (q (q (q (q (q (q (q (w 0x1d4403686e707ab 0x1d5429a86a71632 0x46c3a98263079e 0x94c54642638eb2) (w 0x10b41318628879f 0x10342c242638312 0x161c2e882188a27 0x16166428a0b174e)) (q (w 0x18a2131c2630e95 0x28522d1c6c906ca 0x188653f85a50b9e 0x18f60fe85bf102e) (w 0x1996230812707d5 0x18f4373c8910939 0x63c0c4842d0eb6 0x18f613183c50cca))) (q (q (w 0xf443b0cb2913d5 0x63c08a863d021e 0x98c1e286a70e96 0x175a31ec189085a) (w 0x2fac3f682bb020a 0x1e4c32f81331532 0x1d6c26e810713f2 0xf94216848b0e9a)) (q (w 0x4160c7818904c6 0x2f9c08784610c41 0x205c3228af3186e 0x10b431588a1100a) (w 0x63c08a863d031e 0x98c21683c50d4e 0x41e3a5875b0312 0x10b40838761142d)))) (q (q (q (w 0x41e3a5818904c6 0x168c61b80dd08ad 0x624216874b05ca 0x2ff4082410f820e) (w 0x98c0c4842d0cfe 0x2cb43b14105831e 0x97c20b874b020a 0x98c1f2848b020e)) (q (w 0x41608787550796 0xd3a083cb350ebd 0x8d451b410f8ffa 0x104c0828756822b) (w 0x8b419242638ebe 0x1d642028476845b 0x4140c783190eae 0xaee0c4874b0e5e))) (q (q (w 0xa417082051471 0x321451780cf01a2 0x15c466a806d0296 0x1e2c3a888ed11fe) (w 0x2cac64385c10eb2 0x4140c7875703f6 0xaec3b185350e5e 0x212102c74b0e9a)) (q (w 0x49408488a9113e 0x23b447f813d0296 0x814353413d80da 0x814447874a840b) (w 0x115e17489568577 0x1ff44054461816e 0x9bc19045a386da 0x300c2e0809711da))))) (q (q (q (q (w 0x168c29384cb03fa 0x321c3a8878b00da 0x1d6415d87630a6a 0x1d2c0c7820503c2) (w 0x1cbc08287570d4e 0x2cb4447876284df 0x4143ab826f080a 0x816102874b0e5e)) (q (w 0x1d7a0ccc19b0331 0x41a0cdc2051412 0x1b40184107840a 0x66c3c5872f0d4e) (w 0x103c3ab810f04be 0x1d340cd8759020e 0x1b4102875f0312 0x11da018c72f0d4e))) (q (q (w 0x1d7c0188751082a 0x14fc4b44031840a 0x41e1da80310ea6 0x1d440db84850ec5) (w 0x4143ab8c871656 0xc43a9874b0e5e 0x208a083c1070ebe 0xc43a981070a6a)) (q (w 0x148c18787fe8063 0x186c2bb872f0d4e 0xdb40188755075a 0x1d5a083c74b0236) (w 0x1cbc3af810516ce 0x98a08dc25f1072 0x41c26b419b882a 0x29e43b141078236)))) (q (q (q (w 0x29e44a7875e8237 0x41c3a989210ec6 0x6de03680310eaa 0x7f404c899b1499) (w 0x23b420080d1140e 0x184c2e38577102e 0x9841d9861b0c22 0x6243a6875b0476)) (q (w 0x1b43a580310eaa 0xddc08d875e840b 0xc8404b84f712ee 0x41c3a981b70612) (w 0x84410280310eaa 0x2f4208dc1070ea6 0x28e404f80b31746 0x1d6c64280d112c2))) (q (q (w 0x1b401887550e9a 0x2e7447d89c2813f 0x205c40988a1140e 0x85c04f856f0ada) (w 0x10243ab87590d32 0xb64172875f081e 0x46c10288f105be 0x1d2c3a9874d0eb6)) (q (w 0xc43aa8189020e 0x10243ac409f80da 0x25dc1d4875f13fe 0x17842b6881304d6) (w 0x1d4c03680d10ae6 0x46e0188755020e 0x984204895b0ebd 0x97c08d82330f16)))))) (q (q (q (q (q (w 0x192c4bf831d099e 0xc9404b80d10ae6 0x1d4c0368211013e 0x3ea08dc74b020e) (w 0x1d8c30584dd06ee 0x1d7c1438a791292 0x1d5c0828217022a 0x204c2f0811b16da)) (q (w 0x2ac068856d0ae6 0xc943648309012e 0xd6c1b08365063a 0x1d343ad806d013e) (w 0x62408382110ea6 0x23da04fc0310eaa 0x16141108ad900c2 0x29e43b183771052))) (q (q (w 0x1d643ab81050ebe 0x1d343ad8b7316da 0x133c1b0835b0ea6 0xc945358097063a) (w 0xd943648b030422 0x1d540c481070e96 0x3ee04f87510062 0xb1c17d88951869)) (q (w 0x19c140827d0d06 0x2e3a08dc19b00ae 0x1d5c0dbc31d121e 0x86a102c19b020a) (w 0x9c4a4881d0ba2 0x321406880cf174e 0xddc1d6861b0aee 0x1d7c53c876309ba)))) (q (q (q (w 0x66c07d811b040a 0x6243a6809f0ea2 0x41c3a980310eaa 0x1792013c72f0422) (w 0x1cbc0c787d514b2 0x1d5417280270e96 0x81204fc75f0062 0x1d443af81051112)) (q (w 0x288a04fc72f013e 0x20cc58d8a331822 0x183c2e388171026 0x3ee26e861b0c22) (w 0x288c4468a550ced 0x6145458a32820b 0x200443c8b1a8337 0x28c42eb8beb020a))) (q (q (w 0x1d6c4b8835b01f6 0x66c1bb881d0e9a 0x1d2c018875509ba 0x21e40ba42058312) (w 0x2184248421b9636 0x2b8211dc5bd0b8a 0x28d42d0854b00c2 0x4141108c850476)) (q (w 0xc24185830d0436 0xddc40e819b040a 0x1d4c3a6875b09ba 0x1d54083874b0e5e) (w 0x43a082c1890062 0x1e3c2d4875900da 0x122c3a681050ec6 0x41c3978753013e))))) (q (q (q (q (w 0x4343d541058312 0x23cc16f888d0fd2 0x242c185837719d2 0x43e11281b6821b) (w 0x1d343ad810d0ea2 0x20040f288130436 0x116c5748759084e 0x13743a98377153e)) (q (w 0x103c53c87631066 0x1cbc04f81050eae 0x1d540c481070e96 0x43c3c5410d8062) (w 0x2a7c22d8ae9021a 0x29e43b183771066 0x27c0828757081e 0x1d4c01887550312))) (q (q (w 0x11cc574410d820e 0x1d440088cd50eb2 0x894115865b0622 0xc9400c8345063e) (w 0x29f404b8a390d92 0x183c64280cf01a2 0x1d34086856d0bb6 0x29e43b18377004e)) (q (w 0x27c0828757081e 0xc43aa81890e5e 0x46a013c1070ea6 0x9c0368751044a) (w 0x1a9c39781050eae 0xde45d78b62804f 0x184425e89028063 0x2d7409e8648813f)))) (q (q (q (w 0x63c1728ae908b6 0xb6411a88f2820b 0xdbc185885e820f 0x46e0c0860e821b) (w 0x29140c0c3a912ad 0x6264a4855114ca 0xec20dbc3650765 0x3b40a1420585b2)) (q (w 0x28fc0fe81f702e2 0x7452f4235940e 0xde440780b71752 0x98605b8332803b) (w 0x11020c3c435030d 0x213a131c17102ba 0xa341ac426b86b6 0x13e168804e84df))) (q (q (w 0xaee2718371128d 0x2942163c3991305 0x42168c3930732 0x12e21acc3d706f6) (w 0x313c31b43d786f2 0x200428882c1111a 0x10064eb89fa8583 0x207a220ca0d0c19)) (q (w 0x2a4306447798ae 0x2ac41b44858156 0x23740198a1089af 0xce20a8225161a) (w 0xb0a271c8570b2d 0x35e276839b01ae 0x9e2291c39b16d5 0x25c38d424d849a))))))) (q (q (q (q (q (q (w 0x2bc4581860c8b0b 0x30c30645a39166 0x1fc12445a9818a 0x2c02061c0c31166) (w 0x102c4f346218722 0x18f61b08bfe8817 0x10141e38c5b0109 0x12640fe465b823e)) (q (w 0x16bc23c81ac8933 0x2e4c33b86710aba 0xb9457289d488f3 0x10141e38adf08b6) (w 0x1eec58d85a68cbf 0x20cc2e2871d1846 0x15d411082df1126 0x344654856f0ada))) (q (q (w 0x120a33fc37700da 0x95c3df4483880a 0xd1404b8a3b0cfe 0x1b7c5c58311063e) (w 0x116c1f2806d1272 0x1fac3cc84730916 0x1ebc08480fd0fee 0x12841ed83dd0906)) (q (w 0x10141e38adf1656 0x120e35f8747004e 0x1a7a341c0410de1 0x1cbe36086c98082) (w 0xacc31b474b804e 0x218450084f90762 0x80c1ad8361102e 0x11e44b8866f0cea)))) (q (q (q (w 0xace26e8b9306ee 0x1e84188806d0635 0x42439c82251716 0xd54279431b87ba) (w 0xc5c57d833f06ab 0x95c2318a3b0352 0x1d2c06d82b30636 0x42401b814902ae)) (q (w 0xf6c1ee8be90202 0x11cc2418b2b0942 0x9c1e5848b01fa 0x10141e38adf08b6) (w 0x1ef4082873881b7 0x2dcc12b81018f42 0x5aa084c405078e 0x1834159c405078e))) (q (q (w 0x145c2da81090637 0x150420283c715be 0x4261d380db1656 0x27ac08289a70b79) (w 0x6bc04d80ea820b 0x3ac4d285aa81d7 0x26541e581050e66 0x14c11981c10342)) (q (w 0xe40988b7315ce 0x196c2da81570c1a 0x147401381090566 0x10141e38adf0a2e) (w 0xe9c06d8b2b0a82 0x3ae19587ae80a7 0x4161e385b50635 0x15041e38adf0a2e))))) (q (q (q (q (w 0x101406d83a71656 0x19241088b5e8213 0x114c172812b112a 0x2dcc57386af0466) (w 0x63c084800d000e 0x331402986bd0d4a 0x116c1d38b2b0a82 0x36c20283c715be)) (q (w 0x14e22c8be8800f 0x183206dc1650759 0x2fa428085b502d6 0xc3c4e98487028a) (w 0xf1c20284d904ae 0x9408086b08213 0x194c0844101800e 0xf1c56f81210202))) (q (q (w 0x1c6648007080a 0x6a418b8afa800f 0x10141e382571476 0x15dc46289608203) (w 0x28ea084cb930cee 0x4243b582571366 0x2cac25083db07ba 0x332420086a90ef2)) (q (w 0x1dec239845b0ed2 0xf1c56f873101fa 0xd02084c007080a 0xc440194121837e) (w 0x11cc08485b713f6 0x1c20283c715be 0x41428b85408067 0x10141e38b731632)))) (q (q (q (w 0x2b9c119892e8213 0x1b45958517020a 0x9408487690e62 0xe9c20283c715be) (w 0x13b45cc89fa8257 0x192c32f4165924e 0x6a6338867311da 0x6a45c9812b0ef5)) (q (w 0x4243b4873100da 0xf1c56f845b074e 0x943bc8777080a 0x177c4a6412b8d52) (w 0x1da411982e5092a 0x2fa40bb814d0856 0xf1c0a2847d08fe 0x5de398877708b6))) (q (q (w 0x5dc24381650209 0x95c354830f13a6 0xf1c56f812b0ed6 0xcc00b8007080a) (w 0xce29d8692800f 0x2140b489ab023d 0x8bc2d4412b95c6 0x1fc2a041658256)) (q (w 0x2cac0dc8c4b0e4e 0x7bc1fd81650256 0xf1c20283f904aa 0x278428b88ce80ff) (w 0xf745f48101028a 0x5de5958405078e 0xdb40d4caa30de5 0x1c1c2918b6b0f9e)))))) (q (q (q (q (q (w 0x1cec3e5876d031e 0x5340a288ce845f 0x8bc29d8b2d00a6 0x2cac16981770552) (w 0x4ac0b2807f08b6 0x1fe0038405078e 0x24ac2df84bf118d 0x5360c789eb0257)) (q (w 0x233c5bf8ae70209 0x14c0a2c1450292 0x2cac20283c70a76 0x1ecc012854082cb) (w 0x596154816482ef 0x14ec0b2814517d1 0x101459583c702ee 0x59625f84f8828b))) (q (q (w 0x4243d1813d0af9 0x1f2c3b686b3031e 0x51432985350e76 0x47a084cb2b080a) (w 0x21457181690566 0x9429d87b2810b 0x5242798104823f 0x964144828d00a6)) (q (w 0x2141128405078e 0xfec1fc81ef0262 0x2cac08f80850212 0x1c03f8405078e) (w 0x1fe4dc86f280a7 0x40423183551539 0x111c1ed83dd006e 0xf1c07e84050292)))) (q (q (q (w 0x69c4728706806f 0xdc5f48155088a 0xf1c2028a4f0806 0xde50487191992) (w 0x1f3c01b807f0f65 0x33242788a090eda 0x1c1e3805301fa 0x26c5f28188800f)) (q (w 0x205c53f40378146 0x17744ea40538ade 0x18c10b80a30a32 0x216539882080ff) (w 0x46207ecc6719b1 0x2e8a080cb03068a 0xbfc1e041059752 0x1aa438886a48213))) (q (q (w 0x47e00386b5004e 0x1d2209ec165035d 0x251437283970e06 0x51466e8738828b) (w 0x5c33485c70aee 0x31e439c41498e22 0x16cc1f886e50aea 0x12fc3a481af165a)) (q (w 0x10b40a484f91406 0x3d434041498e22 0x2dc15283c100d2 0x2c643728a710e6e) (w 0x8441888535144a 0x137446d86e480d3 0x1ce403481658e92 0x25c438831f064a))))) (q (q (q (q (w 0x1a621687110292 0x2bc43da89b90de9 0x40459682530fb6 0x28343da4149881a) (w 0x15c406480af016e 0x25c37a89eb0b82 0xd1457e831f0232 0x5a60a487a500da)) (q (w 0x25c476891b0649 0xfc63882e90b82 0x1ed41ea86f482ef 0x1e940368169061e) (w 0x7ac65c41498292 0x1a40a4873c82d3 0x47c39a876f00d3 0x1c0348731000e))) (q (q (w 0x3f2034c027023e 0x51439c41498306 0x15740fe818301fa 0x1ccc3a085c70aee) (w 0x15d462340fd8142 0xc3c2d986e50e72 0x84425f831d035e 0x189c334895109f2)) (q (w 0x3f6050842d01fa 0x1cdc2068b2d02c9 0x1b1c216873101fa 0x291c16040fd8e7a) (w 0x6bc5e781a306be 0x10cc4198893102e 0x5342de85bf086a 0x1f6c0c784dd03fa)))) (q (q (q (w 0x1e942068b2d0ede 0x28439a87890fa6 0x1c443654145804e 0x9c0a2814d8daa) (w 0x5960c78c02828b 0x1cd43b741898142 0x3f40a2814d0312 0x1a408f8017000e)) (q (w 0x325403c4069804e 0x63c2c9814a81fb 0x1ac42c087a1199e 0x3f439c876b0f6a) (w 0x2d040178097004e 0x1c0348153192a 0x9407e87bc805f 0x3f64758a7480d3))) (q (q (w 0x1ef408fc9b90df9 0x103459687f501fa 0x175207ec777002e 0x1bf20a2c1131126) (w 0x69e2df81898e06 0x2cb41f88b850df9 0x7bc0d387f483df 0x3f435e87770ade)) (q (w 0x9c0a2806902a6 0x1c01787450fae 0x20740b7858e805f 0x6140be868880d3) (w 0x3f61bc8a2b03fa 0x254c14380370b0d 0xec45e1835b05b2 0x1d744cb8c5d075a)))))))) (q (q (q (q (q (q (w 0x16a42204037990a 0x69e1a28afd02df 0x1b40548b8d0db9 0x5bc43687ad063e) (w 0x1f5c1878bef0b52 0x1774308803683df 0x2edc03681450ade 0x15bc62840378226)) (q (w 0x8be2678b72842f 0x25c1a2831f0c1a 0x1b7410b8893036a 0x85e3a28113171a) (w 0x7dc0c28c2b0df9 0x152c0a285bf03fa 0x2edc10b806100b6 0x1ddc01b87ad0226))) (q (q (w 0x85e3ca87e70e8a 0x92c17d88951509 0x19c13e82810d2e 0xdc3d6840d00ae) (w 0x1b72125c7950fce 0x89c1258b8d1606 0xdc3d6840d042e 0x1f2c3a287e70f2a)) (q (w 0x130c3c342178fe6 0xd6c08a88e90296 0x23b447f84250852 0x170444988050d2a) (w 0x92e03681130b7e 0x7bc3de80f1042d 0x1f5c3a280270d7a 0x1ed20f7c02f000e)))) (q (q (q (w 0x85e38887a50656 0x3ae10b80eb0f7d 0x943d08a8f0f69 0x1de2075c02701d6) (w 0x1dac07882178e6a 0x7bc07582558ede 0x1afa075c007004e 0x1aa43588711004a)) (q (w 0x1c07582598d6a 0x9b2075c02703de 0xa440f6426d822a 0x7dc5e084251406) (w 0x15dc2ae881703fa 0x9b42f285dd0b8e 0x10b403f82e5176e 0x7b213ecb9f06b6))) (q (q (w 0x7dc5e08a0314fe 0x171c2bb881703fa 0x7b621685e50bba 0x69404d88970191) (w 0x45c0f6826d0166 0x10b403f82e504fa 0x1d9a0f6cb9f06b6 0x186c53f849d1996)) (q (w 0x15cc2bb88170c96 0x23044a9426d8ade 0x31e04d80c714ca 0x171c2ae814903f9) (w 0x32c4a487670c36 0x307203fc42d00fe 0x1fc2b7826d1126 0x2be41ad81ed018e))))) (q (q (q (q (w 0x3c43a3842d173e 0x1cc439b873905ca 0x1d04399873d0d4a 0x9c0f7800701d6) (w 0x15dc63c814280ff 0x13e449586690306 0x307425f81a31252 0x402075c42d035e)) (q (w 0x1ccc12f80710072 0x1544430876680e3 0x1c401f80590b8a 0x28c04d80a10d8e) (w 0x333202cc7330e82 0x19a43b381fd14fe 0x224c2ae88610b7e 0x14c06740718b66))) (q (q (w 0x50a029c9490b4e 0x15dc40b8bc114fe 0x14c3b3861b0c22 0x7f40fb81830316) (w 0x33c4a4876680a7 0x17042e2857110c2 0x3ac051805900a6 0x2c642a0850b00e2)) (q (w 0x1ce40788747085a 0x1ccc39e86a50e62 0x7bc01780070e82 0x1c82029c07f004e) (w 0x1664a4855100b6 0x12e1d882d70095 0x10bc50e880708dd 0xdd44ee82870766)))) (q (q (q (w 0x190c1f2804b06de 0x150428580590396 0x63c07887eb1632 0x44c04d80a3012e) (w 0xc7a02cc0270e22 0x16455b8101045e 0x1d9a02cc097081a 0x15c44308c850aa2)) (q (w 0x1f644f585c10b8a 0x1643e987b501e2 0x166013809b0146 0x1e0438880f10f31) (w 0x1f6202dc0270f12 0x1c601380f1117a 0x15c443085870ecd 0x1f4c4f585c10b8a))) (q (q (w 0x16c01380710e22 0x1c445e87b480e3 0xbc003805b00b2 0x14c03f802703de) (w 0x9c0f7800704aa 0x1c029825900a6 0x27aa029c02703de 0x21c402940598b7e)) (q (w 0xc3c0d3405b812e 0x1aa402d88bc80e3 0x7bc00386a50d6a 0x170c0fd405b804e) (w 0x1b452c82d513d2 0x1bd203fc18f05ca 0x9c45e87db0082 0x1b3a075c1ef000e)))))) (q (q (q (q (q (w 0x1b5437088eb00fe 0x3ac04b80a1066e 0x9c0f78017000e 0x9c253805b00a6) (w 0x1da203fc05300e2 0x232c521836d195a 0x3c657e85a881d7 0x1cc436580a101d6)) (q (w 0xc3c01381ef00fe 0x1c602d805300e2 0x2bf418e8aad1061 0xc3c038852d1632) (w 0x1b1a038c053000e 0x23ac05487370546 0x21c457e831d02de 0x1cf43a3830f002e))) (q (q (w 0x1e9438887ae80ff 0xbcc49e894e8293 0x1dba0d3c14900da 0x69e0d381cb842e) (w 0x16a4656814901d5 0x251457e809706da 0x5c18782b710e2 0x14c02d807100fe)) (q (w 0x3ae00381ef004e 0xb940f6c06d0709 0x1b2a0a4c14903f7 0x2bf41b2816f0152) (w 0x69c0a4877910e2 0x7bc003830f1632 0x150402d8053004e 0x1fc038802f01d6)))) (q (q (q (w 0x7bc003805300e2 0x16e05b83d680a7 0x1c60d181e510c9 0x1fe3b587110f7d) (w 0x22f2075c37900bd 0x28a41e641498142 0x1ecc0c78027117a 0x9c38887cd004a)) (q (w 0x14c3e1873b0eda 0x96003802f03de 0x16fc017c7030de5 0x1f0c53c87cf028a) (w 0x14e0128409000e 0x33460480b31841 0x1cec029876c82df 0x942048b35004e))) (q (q (w 0x305c5198b7880a7 0x16bc474899f084a 0x19c42cd855d102e 0x1b408986770cde) (w 0x3ee07d8a30834f 0x79466c88730d11 0x7da0f7c91d03d2 0x153c1438beb0476)) (q (w 0x7bc051809b0aa2 0xddc52284dd103a 0x9aa0f7c97106b6 0x5d424883ad103a) (w 0x20cc26e83771726 0x28cc33388610cba 0x1d74539417583de 0xaf458d81ef8d12))))) (q (w 0x48210bc06d0f56 0x1c72090c05306a2 0x20cc43085510eea 0x16442cc80a3100a) (w 0x2edc0a589810b26 0xddc0838a450226 0x14b80da 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(3,1892581),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(14,56830176156968597781785874137180528665),(18,1966311),(19,52),(23,1441275034584481857),(24,3579082729298824781846),(25,139103322202327),(26,619037123106298518987569537158),(27,20771337619650505188021661898327269401),(31,175929444278289),(32,572010483352510495),(33,1261048030455603207),(35,76776087740493725991239843),(37,12987548269916298420318),(39,126457260597391),(40,118211594215559),(41,1892448),(44,228706002411561),(45,29319661219451688064376857),(47,4169401061504159588393),(52,1393962650317541072025037352467715206381183015),(56,38387121307833780555612201),(58,876630),(59,636374026496618337149645799521),(60,1139536065151557832),(61,1207024624592855044),(63,76170222351147474696445993),(66,6490685544094578573011241157541953),(67,62870636581021727692275848),(79,194072191664211),(83,79172421034033),(94,119998505593084561550729220),(95,21103644591356310488466182758950354988),(96,25994340227052891329839108),(97,8302003219252859125907),(99,144295842289559089481199881114190740627465),(107,631415616657173125778357067908),(109,4612122919274463797284),(111,13208332681418627137543),(114,1153060607929073883),(117,34155733464316877956522015),(120,131955825459351),(121,152464114477142015958780081212701322723377),(123,1032535088612438157988750336020),(124,6247244621162274576897000062631940),(125,778601282009792779466657232228638741574572677781392990249),(126,479170744280076426255796091080669873381407),(127,16845930644),(128,110511455780977),(130,8052963448264860111174443603304473),(131,3579091736498683846664),(132,1153045213423599761),(134,436899747497435206),(135,15571132617),(138,12101501009351378804744),(140,80273342496881),(141,874016801191287242531287539721),(142,2576128482599459764183561348112390),(143,8855009181260254470209),(144,127008023134375),(145,15302172804),(149,97020909196516916099153940),(150,9445872480909761151126),(153,38388006967746293205286953),(155,89070240841860),(156,1013429776953188487),(158,14020912673431214268436),(160,2089328375840942513902422696599575),(161,38085074311363110877102110),(162,229254952820777),(163,115154243088435036375621705),(164,34155880939179279103795225),(165,95042914159344295185021960863243936915844229375533081),(166,68914527665196939723743260),(167,12685009052),(168,15237474527328594370598),(169,16913277052),(170,102266259734690),(176,1139537164662710374),(177,16980517065),(178,4169292959168036282388),(179,1441214007528112169),(180,38386863053413449751322644),(181,127558718603397),(183,402940847483264813884282026655532842024964),(186,95044101807844200257413460938524972680302245632712729),(187,4169292959168036282385),(188,1153061709319749794),(189,797172869850382356),(191,14631420108),(192,240189083041002819740688891912),(195,13577366650331427348521),(196,1441283830677635137),(200,10920981420936351916049),(202,7379269639967643017269),(203,277330607695589446404731625488),(204,1085469776657268881),(205,4612235513111626752041),(207,9445872508401713111244),(211,4270762866974951924544072476629522787133104153),(212,67704531866862697887309872),(219,1585335794821365789),(225,4169459609949992255536),(227,15385134030717125541914),(228,484583194484865643738354659482244573675556),(229,9298185895991356858409),(230,1148541614467727558),(231,1144052860663316671),(232,124258908332187),(233,279805582297442758076450619465),(235,1540282755714834454),(237,1387137825576951828),(238,16912982172),(239,125908712833230),(246,64987510873690425371467801),(247,36998185572564990936971705281908684104896126222344),(248,9445881522749269598370),(249,139650796069038),(252,4685968442362645954608),(253,64987510945757365258231833),(255,80273342496835),(258,1585320401457242185),(260,887298196832829572),(261,896305396087570564),(262,15369724105),(263,124804368744580),(266,968378385436033159),(267,263427635438182047018797219955414936682334544864772121),(268,1459208065542299657),(269,38388006895679900658032681),(270,1459221259950268420),(272,1265581320789745743),(278,13758529669),(280,1026932878649892996),(282,7708107969098552885788930797477911),(285,1445725305884565583),(289,3800452665380647936007),(290,12027664488512367419398),(291,123615100264526885496700934),(292,8043748802220925706402),(293,53337808882163413455902989872970145817),(294,8560226112736668975239),(299,1044962122311327879),(301,1035941177416278150),(302,70126184003803232857030790),(304,12617996332615759814681),(305,37480722248663321505382449),(306,108210962383546307593183300),(311,9445881515601102094555),(312,9371846762701072638005),(313,17114603735),(314,8597218684474540343433),(315,2576145827361901163364765198000159),(317,8301958181607116439685),(323,15053020595190753755202),(327,1153060609002791112),(331,307041169708493862060008423452),(332,7708107968795103873711117114556481),(333,277323052425788736680382013444),(335,1010270297401675909507230244912),(339,139104396017751),(342,1000293939048362533337340125220),(349,7748194939218603110437524878139436),(350,14906410433264178700329),(351,1540300897656692758),(353,7933005284632488460420),(354,4685981958111276752969),(355,9445881516150522241184),(356,9408979020802640289954),(357,77380661434357069687046301),(360,9408852910117939150934),(361,131406069620886),(371,8855009174112422076469),(373,572025879401078832),(396,38388006967746290789105712),(401,1153060608197476558),(404,208915598884971),(405,34155733464316877956522009),(408,1540298698364862486),(412,69521167628598570034290820),(413,12986944727638283509791),(417,30528070408617471045214230),(418,1286291),(419,208915598663771),(420,3579082725447514112020),(422,262472305979617089645590052891),(423,171523084387472046681721807486919905558536),(424,127006949040225),(425,99143871148959455724503044),(427,14698111124),(428,1013428127752880263),(437,307041169708493860410606764060),(441,17614238573113873849913672600012554271),(445,1013428127752904839),(454,1153045213624901777),(455,2555846082366163931527589801771038),(463,633901773896658352168356274390),(464,139653010940118),(466,17114833084),(474,16175079625),(484,15436906723),(486,3726548583401675685929),(487,8560329696077853892743),(490,34155364430338617495461896),(492,31133566403653505653219348),(496,139103590449315),(503,10470203527),(505,292760365736050708),(506,126034243279441138448408582),(507,623991300413729154540505931863),(510,76775202269755489650253956),(515,1148557009375387855),(517,1085494517279514710),(524,1387137825644027909),(529,107599010140683813456879657),(530,169328750534692),(531,14093884496543895789647),(532,1387164214124494889),(542,13429734148748914294828),(543,572010483352510504),(549,77380587593335930254500013),(552,3468379728163981434902),(555,34154847944013755067801608),(560,279800745708612464091370496008),(561,968382232652865668),(562,3579060207449779937300),(565,13503521126143398363182),(566,29962188664695962821613673931158798998296909258770),(568,250092300902379941463010287641),(570,8032705751221024315005589015511069),(571,115465624213973144219402310),(572,314474552969070140199497277476),(578,131951932645510),(580,1144045712428351662),(583,140754603188397),(585,6653432572926306143524798847303729),(588,4169459615996366561328),(591,631425288949317887835567218888),(594,9408979020804385415330),(596,139104396026081),(598,1035941177416278183),(600,279808000370424893023302664236),(601,5497638696253038960681),(602,2941225),(604,29319919473868719998050326),(611,4501446951832146821140),(614,140202833797270),(616,124830151204883445431672919),(617,67798660490777699302040510613112242205),(619,115462211084421),(625,38388006895661207014055961),(631,1441214007528112145),(632,16912449632),(635,29319919527911915526496276),(638,1927609366165757972),(642,3468379728164115685401),(649,1040449725382860996),(653,563008784071827497),(656,9408857413717297979570),(657,140202431144086),(661,140204713058509),(664,14499438108649850052614),(667,140203907621071),(673,1751936540138848260),(674,1657456611449118793),(675,8855419053362740609158),(676,1212563),(677,1787965337157812228),(678,14352044306644888551455),(679,1823994134176776196),(680,1842008532686258180),(681,1540300898059345987),(682,292768064196722724),(683,14020097521898996146268),(684,175926222856209),(685,2693440830086247030804),(686,3547445),(687,132506252460239),(690,140204713058492),(691,1612345298024325127),(692,13758963860),(693,4103505915361204218939943414954009582511685673),(696,3449113),(698,3514649),(699,3547417),(701,2892061),(703,3547421),(704,1026938368556441637),(705,3547423),(706,125908511432725),(707,123622995624126564679229460),(708,8855450585157538005193),(709,3252519),(714,140754468503740),(715,1387137824704405529),(717,3547433),(718,1769972931565568044),(719,14352044320389790793794),(720,1783483730447679532),(721,1080982121559408797),(722,1819512527466643500),(723,1842030525603495980),(724,131955824976004),(726,10920801280799883444249),(727,3449175),(730,16779067539),(732,436900847075991600),(733,80273342496875),(739,3547457),(740,3252549),(742,1148549861475950752),(743,3318085),(747,14942340130748496445506),(748,2576128491667288936085707345477676),(752,3481929),(753,3514697),(755,80273342496808),(756,1026900988382969956),(757,209464548925481),(758,900800198816596040),(759,80273342496832),(760,1134987379439861884),(761,1143994578694602878),(762,13577312605488041173069),(763,15369609364),(764,4169256917175804018696),(766,3137879),(768,3514711),(770,262472305979671133941301526556),(771,9445881516150320627874),(773,12618036865013211799574),(774,131951194325124),(779,1212485),(780,963850593599782998),(783,175930383802392),(784,9445818456959243444425),(785,3481957),(788,4612194984565083217961),(790,3449191),(791,3481959),(794,277331515939669825596911108140),(795,2271899778577775274351287710793772),(798,2576175538225075449395465035399212),(799,1035908187637710950),(800,6652877960071084024494451570294788),(805,3481969),(806,8855401035659521876039),(809,17114833128),(810,80273342496792),(811,32702359271679509147837577537404581389164253167620),(812,1008886589873487968),(816,13134568224770857803817),(818,13208377720165357707305),(821,3137893),(822,1878056574514536489),(830,33854018585804027250196524),(831,95042914203951230266087134462209335562234463837691924),(833,7895778474032449986613),(835,1153060608466002139),(836,58488567378209363114513462012817031212),(842,15385147562958699012137),(844,4612140932571649646633),(848,140752589545632),(854,17181843685),(861,12618144960200965808201),(866,1008859098927800343),(868,572010483352510488),(877,1612349146651058246),(883,508966136890007600),(886,1878069770264682532),(893,2150098845719447346883892655210500),(897,175930383802399),(900,1585320400450560031),(901,732949363068061302342146899973),(903,3726634145196720463891),(904,4612194980714980483113),(905,1387224137508208676),(906,140754468864148),(909,125908511432852),(911,1134975281656963095),(912,1771072098453726347272),(913,1585329197751574557),(914,14093426709),(917,15237506057473788264470),(919,1143967636028563480),(922,563012082606710825),(929,10920927390935567114248),(935,1148541615004549255),(947,1010265462141191375150966825026),(959,34155880885129485431767057),(961,29319661214948087363190792),(968,33249260523574189116170278),(971,180324806451241),(973,77380587633869428358938834),(975,9408979020254294057170),(981,292758717542465544),(989,1720444884026400827),(996,122406174390860263425384454),(1002,12101424440460393652249),(1007,1013431975439212689),(1016,163281033789460),(1020,12618036868861838114889),(1021,12618036870511105556559),(1023,153945720954902),(1024,1720444885033271358),(1025,1955571067137730707464),(1026,3416421),(1028,3468379737509561810964),(1029,3468379737509561810952),(1030,31133418915280303409061913),(1031,12618009843414641926169),(1032,1148536116574019782),(1033,3383639),(1034,2810185),(1035,3416445),(1036,3121505),(1037,7933000741446751100953),(1038,4612235513113774637133),(1039,14093884496544566927454),(1040,14906410433264648798273),(1042,1153061708313116883),(1043,563017030140936221),(1044,423386195406520339),(1045,1540282755446104086),(1046,3948067158065498464297),(1047,65894242622850078675615876),(1049,3383679),(1050,3137917),(1053,38388006967749042118557776),(1054,1387137825643929625),(1055,1387154318519672857),(1056,17114833132),(1058,141295566454848),(1059,1612349146651205702),(1060,3121473),(1061,141304357945408),(1062,141295700901952),(1063,2271904730338006202848682145497134),(1064,3468379728163712974868),(1065,2892119),(1066,210562987049040),(1068,13134644792563942072388),(1069,38388006967746292735410224),(1070,128099816112152),(1071,3579091739247999860806),(1072,3514721),(1073,104464745939091),(1077,1724931989905834064),(1079,115465033918161135642271766),(1080,1761428),(1082,14094541001),(1083,1585335794821341257),(1084,3137857),(1085,140204712927420),(1086,1715931938080702534),(1087,139103590686908),(1088,3137905),(1089,8486011239493997764656),(1090,16980517093),(1091,3514653),(1093,226505905651792),(1094,262470492037476332793191841836),(1097,3416373),(1098,1794244),(1100,112713432014995),(1101,140200551743650),(1102,4686035992508765700127),(1104,3383655),(1106,1044949476249747465),(1107,314470925933374897526839713823),(1109,31133418915280304952647705),(1110,10478313637148706897932),(1111,196271215165548),(1113,14430027923),(1114,14430027926),(1115,1261030437598470149),(1116,4612235508163019046932),(1117,1711437685778554909),(1118,4169419059958408093716),(1119,109960826789897),(1120,436896997912944662),(1121,1062975421307985957),(1122,47833050980375),(1124,4685896368824883863572),(1125,14899929238),(1128,14429683858),(1129,572025878327337022),(1130,17181843657),(1131,32644723813290777401393160),(1132,2629929),(1135,63473212966837899587181743815665393708),(1136,2951807853050911162376),(1137,4685864846374794895368),(1139,1026935627428962436),(1140,89464237222577361268318233),(1141,1040449724913066146),(1142,3449161),(1143,255046176679795866753950859272),(1144,3579082725450735730696),(1145,3579091732649990471688),(1146,1153061709319880926),(1148,34156213174254881468891184),(1149,2150190453584585897409895756611588),(1150,12618036865012607639574),(1151,3449129),(1152,107604728577300715888910341),(1154,563017030140936284),(1155,563017030140919888),(1156,1603349094557589540),(1158,13134536697924198768681),(1160,11843138484485361008665),(1161,208915733127260),(1162,563009333559525456),(1163,23689961534),(1164,436900847075991614),(1167,1585329197751697481),(1169,4685981949314176983088),(1170,34156213174254881670037540),(1173,563017030878896176),(1176,15369216133),(1177,1153060609002537133),(1178,1612356293946564678),(1179,2695465),(1180,238710573406298120),(1181,1153045213423935648),(1183,140203907653857),(1184,38385793065683884760547336),(1185,1261030437330010129),(1186,14899929250),(1188,15089828501747556081668),(1189,12101573072442572193800),(1190,99136086609449551411879961),(1191,4169401060404648001544),(1192,14021128846213663989828),(1193,14610298737421724516418),(1195,2951807853050911178760),(1196,196264503443464),(1198,17114734821),(1199,15369576580),(1200,1261048030589820950),(1201,141304357945456),(1202,141295700902000),(1203,153940822007828),(1206,89464680070542517336350758),(1207,11807073701555901833257),(1208,572025878663102551),(1209,38388006967746290789105705),(1210,79169736351753),(1211,34155733401264832295149588),(1212,3579082725447514095624),(1213,572019282264440880),(1214,1720444882952634419),(1215,3481897),(1218,196266382622740),(1219,2629913),(1220,9445818456958974943392),(1221,38387564200849226951163935),(1222,1153061709319880894),(1223,1153045214363574432),(1224,1720444884026638387),(1225,1022615853111144877463259627542),(1227,1261037034399662085),(1228,30527332525343722908581896),(1229,1002816059322052934992117514246),(1230,1261048031395127301),(1231,10920927384338228887560),(1232,1720341),(1233,15503908999),(1236,8338914727846705537171),(1238,38387564200847577683836976),(1239,1878069770264682516),(1240,1589839394112970772),(1242,3579091736498750930966),(1243,900767759061950487),(1244,572025877991792671),(1245,572025878327336991),(1246,31133049917337438513209366),(1247,13577375657532561612848),(1248,1080943079768596521),(1250,10921553465507450265638),(1251,1261037035473543173),(1252,1720444885033402430),(1253,14093884498192089227295),(1254,132506251952273),(1255,4169450593402942373936),(1256,292763116193054756),(1260,1657456062096048176),(1262,123314603042287727034376258),(1265,13208377720165559361615),(1266,1585320401323122719),(1269,175929444278313),(1270,202317723689008),(1271,13245334269153927553118),(1272,9445872506200072134813),(1273,7674777890300112208007),(1274,1148536116574019785),(1275,14942159953224739758086),(1276,13208440776058035019846),(1277,119860593524800),(1278,1148557009375445154),(1280,25503432811),(1281,1711437685778686053),(1282,1148541614467727495),(1283,208915598639163),(1285,2804229396311583113222),(1287,140202162643094),(1288,1085493419445878916),(1289,13209454080476500992079),(1292,10330568534579856269337),(1293,1143983580423331863),(1295,13134536697924534214661),(1296,210015244607582),(1299,4686036006804967432262),(1301,175926223003679),(1302,51177326549277879107529656045695811590),(1303,12101424440460527869977),(1306,175930383802427),(1309,108312969494662),(1310,14021128846212858257453),(1314,423386198627786759),(1316,1585320400316342301),(1317,194065480204296),(1318,14905446628855839596585),(1321,169328750534676),(1323,572024229194113086),(1324,29058670640),(1325,77077507502626044510847176),(1326,118211594494087),(1327,262474421489161483201370275844),(1328,292768062317445140),(1329,292768062317428744),(1330,14647043593583743614985),(1331,12101519016052702519301),(1332,115461677083684204045934686),(1334,1878056573507878953),(1335,572025878663102495),(1338,1761476),(1339,1761301),(1340,17114734824),(1341,3813571725788089097428966604677465285943738412),(1342,1585335794821480477),(1343,208915598770235),(1344,108211479504872670568833097),(1345,3579091732646768836616),(1347,1661881595122647120),(1348,563012082002829357),(1352,8892375589155761168519),(1353,1044949476249747589),(1354,77380587633869427754811593),(1355,1080995317645164735),(1357,34155954870293305093595158),(1359,1720444885033402462),(1360,963856087936049173),(1362,1035951624051941576),(1363,11807303351597028188180),(1364,12987985061900918005828),(1365,269902968640626434001976442908),(1367,7424248318089935559899494610419758),(1368,1612345298024800335),(1369,487305287043602413890328299680920874065986),(1370,60450460408816211336028227),(1372,140202431144134),(1373,1076486768202145926),(1376,1035950524204638342),(1377,1139548160853377249),(1378,1153060609606951141),(1379,1153045214564835529),(1380,124832438024648248009474088),(1381,3579082729299630088217),(1382,572025878663118877),(1383,563003286044246099),(1384,8486470663288422318214),(1386,13208377720165357969481),(1387,115457101755155197461012511),(1389,4169459609949858037808),(1390,4612122919274464075798),(1391,1071984270166999137),(1397,465523892125557326400555437718122614956036),(1398,15369650377),(1399,314470925933311839435676106760),(1400,14430027911),(1401,1603340847884836900),(1402,3579091739248268337174),(1403,563003285842878486),(1404,563012082338472009),(1406,1720453),(1407,85772041625732),(1408,1153054010859307209),(1409,13490167941),(1410,1085494518957596873),(1411,1603336997177827369),(1412,999917325649092740),(1413,15369576596),(1414,125908175888532),(1415,2924853),(1416,118211594543254),(1417,17114734793),(1418,76775054691296552574140566),(1419,1139543212715417788),(1421,1441221704109383721),(1422,1585336894333091871),(1423,1878056574447427625),(1424,15053034108739421585474),(1425,1914069978505052168),(1426,15369576611),(1427,17181843687),(1430,17114661089),(1431,14899929286),(1432,122060220809351),(1433,14899929223),(1434,16175136993),(1435,9335137996365948010660),(1436,29319919473868721944338457),(1437,34156213174253781957345348),(1438,1143976435209003075),(1439,140752588628049),(1440,139104328884372),(1441,9335137999112780685444),(1442,125908510998661),(1443,14430085321),(1444,13208904638571102101542),(1445,9445881516150320914622),(1446,138003609215111),(1447,1148541614736162970),(1448,2150098845719631791801134525636612),(1449,10920801290145732263953),(1450,140754468610253),(1451,14647012049144898576388),(1452,7379269648765816537155),(1453,1153045213155139729),(1454,13577312605486631624745),(1456,4685968444013859700798),(1458,69521425950599287018160262),(1459,15369691337),(1460,97867676172351),(1462,1044961021792911492),(1463,140204713058533),(1464,2576128492272046993798201755557932),(1465,1044962122311213191),(1466,1612349146650796070),(1467,14093884498193834369118),(1469,13134545706772720951337),(1470,8707908163813707710629),(1473,9445881522748464136354),(1476,1837510434241421316),(1478,3726481016211514793992),(1480,34154552665510234036535304),(1481,14093884498193632993367),(1482,10920936384940078211079),(1483,1153060606586691772),(1485,1540278906014343187),(1486,12618036865012607426579),(1488,13208364209366475923529),(1489,983009019209995691254937231378),(1490,1148557008368713906),(1491,84627611602420354080899078),(1492,1540282755445891091),(1493,67704531880377345194516553),(1494,139652338819167),(1496,140204713033950),(1497,1657386790648406055),(1498,38387896287281850679427103),(1499,391842307055493139),(1501,14093884491596093415511),(1502,1540281106178498585),(1503,16175112417),(1505,193520556818509),(1506,16980517096),(1507,707147064107106344),(1508,2150116177182228783602249391816713),(1509,11363649242107862130708),(1510,140754468831411),(1512,119687567288493311217205314),(1513,114362699792517),(1515,10920927384338698674184),(1516,14093884498193834369086),(1518,1035949974515990728),(1519,309519165997544756919495245870),(1520,12101528030949210136644),(1521,4685981958111478079561),(1525,14905541226988472623148),(1527,1761413),(1528,124826276812127629019258942),(1529,2150190453584401461496005454520324),(1530,108211478923908318638039113),(1531,1612356293946564646),(1533,138004011778248),(1536,279807395833728110513388732462),(1537,2693517395128404353044),(1538,15237582624166085640230),(1539,12987016787982040137801),(1541,1657386791655301168),(1543,8296352310013454361379438493581316),(1546,10920688686960572833809),(1549,1387164214124421140),(1552,6003845802397697481859374094794756),(1553,1387137825308483604),(1555,14093884491595489198127),(1557,14610298723676822274079),(1563,13577312604387119996969),(1567,1914091971422289968),(1568,119860593524776),(1571,10330568523584068886553),(1573,125908712800453),(1574,702609372504858647),(1577,210023767433310),(1578,139104999973052),(1580,175926222889001),(1583,3023169),(1584,4169428084752130891798),(1586,1080925489058750487),(1591,2150098845719631791801134055735300),(1593,1153054010859167904),(1595,12101501001654192971784),(1596,1261055726500126740),(1598,4169459615997507649616),(1599,1932095923027591238),(1601,15680241429890661425200),(1602,1261055727171215367),(1603,17181745353),(1605,238710573137821704),(1606,1013379192102387736),(1608,9408979020801432109213),(1611,10921224648302719737864),(1612,279807698323486957053413761044),(1613,900773258164101192),(1614,77380661434356521609183406),(1615,1080925489730412631),(1616,1153060609606852813),(1617,1010265461698437987236542169117),(1618,15089733919008555704326),(1619,1002816059063739968965534875654),(1620,29319919473868719998050324),(1621,105016045437084),(1622,34155733495842073737371668),(1623,911158024868833601791323349031),(1624,139095066730520),(1625,65894242622850079749456006),(1626,1387137825644060713),(1629,1144042406913278024),(1630,115457101755155196991250463),(1632,11363433067675876753413),(1633,63477776521383864667660945580599287852),(1635,945894393560868001294238335014),(1638,15089945617330784911409),(1639,1878056573507805204),(1640,3726571094801937276948),(1641,1265567024185417748),(1642,99135717629532080812924953),(1644,762603104460553606615871422470),(1645,1044949476249731207),(1646,1261055727104106516),(1647,423386197285609491),(1648,16980443361),(1649,122406174444903459155230726),(1651,1139538262496116808),(1652,12618036868861837647879),(1653,14130701413051953504329),(1654,72544035579941407848849472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2234344837d0285 0xd6c47481f7042e 0x171430d842506c2 0x224c34a897f0bc2) (w 0x15bc2b985750aee 0x30820a1c06d0f56 0x10e036899f0086 0x8be308866f1985)) (q (w 0x223405182410a9d 0x10940da83290b4a 0xd6c1178893102e 0x24140cd821b103a) (w 0x44c1bb84dd0e1e 0x3ea120c203004e 0x10a433e84c50506 0x10741178893084a))) (q (q (w 0x90423c819b103a 0x24141ad821b0226 0x3ee1bb802709ba 0x213c15e88791725) (w 0xaf210dc21b0bae 0x8846548089194e 0x86c16c87830476 0x1e243e9836106b6)) (q (w 0x9c07d8905148a 0x86e036837709ba 0x176c2cd8c9709a1 0x224c212422f8bca) (w 0x95659380248483 0x1c8457b80690685 0x1ba4089806d016e 0x1a626e877306ee)))) (q (q (q (w 0x22cc5788afd0bdd 0x8cc034876b061e 0x14c29c87790ede 0x1c0128255004e) (w 0x17bc054831e80d3 0x24e4365425995fa 0x15b42c8816e84d7 0x1dac11784d114ce)) (q (w 0xc7c09889a3012e 0x1d9420483e504b2 0x1dbc089826b00d2 0x940368027000e) (w 0x69c5c9406980a6 0xc3c56f876b08b6 0x10241f28309099e 0x1de426e87730ede))) (q (q (w 0x95401380530a72 0x1cc40348007004a 0x17bc111851280d3 0x95c58289fb0946) (w 0x1024267831515be 0x22cc012825500a6 0x4841ff416f849e 0x29742f78a930946)) (q (w 0x102412788b302de 0x250a090c02504aa 0x2a4426886850ada 0x17ba0b7c13104a6) (w 0x1ba405b816f068a 0x1cc441386cb1606 0x1da4090876b06ee 0x1374029840900d2))))) (q (q (q (q (w 0x9412a85390ef2 0x65401340698d52 0x10a090c06900a6 0x15bc2c985dd0f2e) (w 0x170c10b416f8226 0x16644bf85e310c2 0x109458381430086 0x28c0b78893100a)) (q (w 0x1b40898c8b0136 0xf9401380410dea 0x14c0348075000e 0x69e21f80268087) (w 0x10e03480530086 0x14c02186c90d4d 0x17c2021c12100d2 0x268c57e831f0152))) (q (q (w 0x9c5c686df061e 0x1afc00387d900da 0x95429c87af0f7e 0x14e40218747004a) (w 0x19f2021c02504aa 0x41c33f89990346 0x5f40c2837700da 0x5bc108866c8243)) (q (w 0x48404b80a30642 0x2edc26783c30296 0x236415e41218226 0x19fc051854f1842) (w 0x2edc0908adf08b6 0x1b452280270226 0x1fac3d786bf0e8e 0x1c1f287d90f32)))) (q (q (q (w 0x95429c84090916 0x10c1bb8069004a 0x5d439e412180a6 0x86c39984dd0e82) (w 0x94245800707ca 0x14c021812100d2 0x14c36480688297 0x1cda0a5c14b02eb)) (q (w 0x52c3d2817501f6 0x14c245800707ca 0x4840218069004a 0x21e44004043804e) (w 0x1da0a5c1f70243 0x93c4d1840b11d6 0x9412a8053064e 0x1a4341805282eb))) (q (q (w 0x85e0218175004e 0x12c13f809712cd 0xffc2b6860f0946 0x954098825309a2) (w 0xddc02180250812 0x3362098c053042e 0x3ec58d87990fd6 0xec63c86e5004e)) (q (w 0xaf207dc0cb01a2 0x1e243e9873d0f92 0x20a4065803b01f6 0x183c025809701a2) (w 0x13442de856d0b56 0x14e4245800707ca 0x10c012840904aa 0x14c10b806906ee)))))) (q (q (q (q (q (w 0xb5c45280d081f7 0x183c02583b1012e 0x9420480530ada 0x7540b681548097) (w 0x2a404781dd00fa 0x1f41ab809480fb 0xc1425784ab002a 0x82203ec31305de)) (q (w 0x4c403b82270a92 0x3ec1a882550206 0x256021802500a6 0x2f0c15d81e501e5) (w 0x186c0ab81f703fa 0x15dc11081550b8a 0x2a0c0ee81d50aea 0x25c054808f01a2))) (q (q (w 0x1f413f8057012a 0x20cc2a98c5314d2 0x48c104804b1026 0x6e403b8227043e) (w 0x4bc1a881bb037e 0xf9409880fb0206 0x14cc29c848b000e 0x102412f806904aa)) (q (w 0x14c1bb8043004a 0x14c01386c9042e 0x25c668404380d2 0xc7c3a480270097) (w 0x1f6c0ba87b1061e 0x9542998043000e 0xd444314069804a 0x9fc2f981e1015e)))) (q (q (q (w 0xc141e781f70196 0x51434d85bf0ade 0x44c645805700ce 0x1d243bd80370f62) (w 0x9c3f7848b12ca 0x1e7403487c10812 0x14cc00387db00a6 0x1de021802504aa)) (q (w 0x133c1898b730be5 0x1ec403b8097063e 0x10243a48027006e 0x1c3ed848b12ca) (w 0x1f0402987ef0f3a 0x954299804300d2 0x8d41d64037804a 0x15bc30886690196))) (q (q (w 0x165c34a855d0b7e 0x1a608983650142 0x322c0a2808902dd 0x1ec40368143019e) (w 0x44c03486e11606 0xf9401b80190e92 0x1e7400387db00a6 0x122c4b280270fde)) (q (w 0x95429980430ef6 0x14cc02186c1004a 0x75a003c02504aa 0x8b4005401986de) (w 0xd140558118804b 0x3ac34f403790e2 0x242427c40438d5e 0x1a6296817880a7))))) (q (q (q (q (w 0xbdc17681391965 0x2e005882e80ef 0x5600a80110a8d 0x2a03ec0f50211) (w 0xd7457a400b8022 0x113c168408986de 0x14ec38b884102f2 0x2561098952811f)) (q (w 0x1272075c36d1195 0x14a07dc661052a 0x16c42ae86230cd2 0x26c5324053835a) (w 0x29940674103819e 0x1a841c980148213 0x14a2091c07d077a 0xe5c29a8527093e))) (q (q (w 0x2ddc41a8a02825f 0x4e65768a948263 0x2f62072c53b01c9 0x55e0f5870310f2) (w 0x2bb4140831300ed 0x24920b6c225041a 0x5be0c58431022e 0x5d639d8b2d0e91)) (q (w 0xc7a0dcc0f51399 0x31da01ac4e9006a 0x31020ddc68112ea 0xa2c0cf41bf8736) (w 0x1c1c9826e833f 0x75e6258a7483ab 0xe7440882cf11e9 0x18c05180cc83bb)))) (q (q (q (w 0x85e1c983bc8427 0x2f1a10dc3470531 0x14ac0df42238156 0x6fe382840713fa) (w 0x26c051815918dd 0x9c0d081af035a 0x78401c8055042a 0x56611c8ac880ab)) (q (w 0xc3c4fa88751881 0xc3c07842279572 0x3c6119848b116a 0x8b62918b111881) (w 0x8be4c48c731881 0xeb211ac3950abd 0x1540fe424f9362 0x1562e3855d03ee))) (q (q (w 0x254c0438b5702f5 0x186c5548a670376 0x8cc02780550bca 0xd1445a82750bce) (w 0x1b1c47384630422 0xd6c1b28afd14ea 0x1b9401386a5049e 0x1cdc1b6873d012e)) (q (w 0x23545ee840f063e 0x1ccc29984d9061e 0x1cc400387050e82 0x251202ac2930512) (w 0xa241d387050746 0x1563a380550516 0x7f40ed818301f1 0x18c02e85c70aba))))))) (q (q (q (q (q (q (w 0xdb41d88a830c36 0x1ccc39b8bdd05ca 0x2d1c39880070e82 0xc3c18f80970512) (w 0x1543a286a5004e 0x13ec532818080ab 0x2304199833112a6 0x8e414987410e66)) (q (w 0xa4591405d973a 0x28c4cb8c8b0ae6 0xa1c4a9894914ca 0x21e14987410e66) (w 0x21c3fd82d90281 0x1cdc5ce823900ba 0x176003873f0ad2 0x265a086c35b0219))) (q (q (w 0x254c4a4814194ca 0xdd4102417b850e 0x254c0bd81088303 0x199c2bb88610302) (w 0x1ccc5ce805d0cd2 0x8e408682930e82 0x1c39f85690e6e 0x32c06380ce80bb)) (q (w 0x5ec059808682f7 0x204c2bb860f0302 0x8e4086805d0c06 0x1d0439985690e6e) (w 0x176003873f0526 0x13140d1817114f5 0x2a9c1ad81f703fa 0x26bc40985c5035e)))) (q (q (q (w 0x15bc2b685751126 0x17404b8cdd010f 0x1c39f87410e66 0x1ce435287310526) (w 0x15602a8747004e 0x1c0c0f5837f0241 0x179a02ec7310dca 0xc3c04680c515fa)) (q (w 0xc3c02e8749045a 0x9a02ac0550e8e 0x1ce405b837910a2 0x26ba02ec6e5012e) (w 0x2362b7808706c2 0x156352805500b9 0x17617184331229 0x486146839b14b5))) (q (q (w 0x217a0bdc05510e1 0x31c4054183959e 0x21c06840c790a2 0x137c1ad8904810f) (w 0x8444a8873c8377 0x2c4c1928b0b0e8a 0x17ec39b8805102e 0xd8452f8333018e)) (q (w 0x1c39f87410e66 0x2144051809b0376 0x31c5678aca818f 0x1043a48379016e) (w 0x1b9401386a50e62 0x8e44ba8956818f 0x5ec063873883b7 0x2c5a02ac74700aa))))) (q (q (q (q (w 0x28455340c78892 0x8b60518cc0840b 0x2b1a042c5c70109 0x26bc2df424f8732) (w 0x2c3c2cb425393d6 0x754127801484ab 0x1622127c5690a6a 0x4ac01f425785da)) (q (w 0xddc602412b8326 0x1761b0805c8327 0x170440985710209 0x175c4a982bd0b7a) (w 0x4161b1835d06ee 0x32142a589f71051 0x22dc0f28beb0b42 0x8840fb8c591636))) (q (q (w 0x4161bb81050476 0x209a04cc0991051 0x205c09e4221897a 0xac105413d9126) (w 0xc4c03b827907de 0x2bb4112816d1616 0x2d1c061402b841a 0xed430640778026)) (q (w 0x1dc1878a5d17de 0xd841ad863680ef 0x137427d84f9084e 0x2fbc5a18a748187) (w 0x1db20b6c077162e 0x25c129420b80ee 0x43e209810e84d7 0x8f45ca893706a5)))) (q (q (q (w 0x8f603685cf0a9e 0x8f415e82ad1221 0x1b464580a30136 0x20cc40b80c2847b) (w 0x10f2061c5bd0b7e 0x9b627d84f90542 0x199c476886103dd 0x169c31c826d0cc6)) (q (w 0x30c58d82bd146a 0x1374036823d0216 0x7be08787a08187 0x2ec411ec36d00bd) (w 0x9d646a87a084db 0x7dc58d8c59017d 0x130c33280f8817f 0x6d40d7810b0222))) (q (q (w 0x9fe1b289ae84fb 0x2b2141c2f113e5 0xc94267831302d6 0x5ae2088225063a) (w 0x89418e893116d9 0x9320b5c16b0822 0x336a008c01105de 0x2a008c01105f2)) (q (w 0x1492005c3130622 0x1cc141424d9136 0x204c419886e80e7 0xa2e1168a5e8507) (w 0x13fc27d848d1269 0x161c6428ca4851b 0x765de801c8523 0x2e52151c2910ecd)))))) (q (q (q (q (q (w 0xa442a8857312fe 0x228436d832c8553 0xdd422f823f1026 0xeb42bd80e0855b) (w 0xddc22e82828567 0x139c28f81f08507 0xade1ad83ac83e3 0x1cc415dc041004d)) (q (w 0xb3e4358ad68583 0x2fbc11183390bcd 0x88e1878007063e 0x67a0eec1dd03ad) (w 0x89c2968249190e 0xc3c43a81630e0a 0x89c1608748844f 0x1b9411180770e76))) (q (q (w 0x229c5b3873c8447 0x89c3a2874901e2 0x1cc4003873f02c6 0x88c598836d0dca) (w 0xb945b040f1861e 0x117407881eb0e6e 0xdb4003873f0e8a 0x1cc418782231662)) (q (w 0xdec0ef42278dca 0xc3c113873b0066 0x8cc57841df8446 0x1d140ef873d114e) (w 0x1b9439880070e7e 0xc3c1118b3106da 0xe8c0628b1083bf 0xc3c1118b31074e)))) (q (q (q (w 0x3c429c828f0a16 0x3a4468422783be 0x1cec0b6822f0583 0x14e4147831f044e) (w 0x88c006830f03be 0x75c20b400d81e2 0x6fc0908653073a 0x2cc4078800d0e92)) (q (w 0x3618780070446 0x5d426681bd025d 0x5ec39d80770e92 0x1c144a240f1801a) (w 0x1b940f5814a825f 0x1d1c398812f06da 0x76a006c0f1001a 0x95c620873705ea))) (q (q (w 0x3941dc82d716aa 0x2dc003873f0a76 0x396372800d0e72 0x3c6340897508ad) (w 0x3d436389bd004d 0x1cfc39b823901e2 0x3439c80b7000e 0x14d43a440f18e8a)) (q (w 0x1cfc18183b902ae 0x4be3a38731000e 0x9bc0b6c2570771 0x29c44e87490a6a) (w 0x3943a380f1025e 0x1ce439880070e8a 0x76a053c6e5001a 0xee439b82d7060e))))) (q (q (q (q (w 0x2dc053853f1602 0x3439c80070e7e 0x1ce2053c6a50dca 0x1cc43a3800d1372) (w 0xef429d85350e92 0x1cc2053c6e5014e 0x1540348749034e 0x29e38280a70e76)) (q (w 0x3439c85050dc9 0x39636380a706da 0x1a92078c52d0741 0x24042a740e581ca) (w 0x16f42b6861d1042 0x14543dd811c825f 0x5bc09788330326 0xe7a08ec3c508ba))) (q (q (w 0x4743a484e70a5a 0x40401c86a51052 0x1ccc3a0809701ca 0x1cfc00687390e62) (w 0x122c053836d000e 0x3961d3810f0e7a 0x3407280f10e29 0x9c1d3848b014e)) (q (w 0x3a40a78c9c81cb 0x23243a4887b03e2 0x25c12b83c10dca 0x14ec5a08027033e) (w 0x1c1408780e50e76 0x29c1b68731000e 0x25c5a040e58916 0x2dc54d88090e76)))) (q (q (q (w 0x122c053836d0dca 0x1cdc003873f0472 0x1a94006873901ca 0x394442874481cb) (w 0x1ce40728745054e 0x1f44ba40e5801a 0x1cdc282834f0d8e 0x1cfc399848b082a)) (q (w 0x1cf43a3836d000e 0x310428584d9004e 0x1b9405b83990726 0x29c07280550e76) (w 0x3c6352800d0e72 0x15c119827b0159 0x1a04064833516b6 0x4f4095856f0bf6))) (q (q (w 0x21d404b83090626 0x1d1420b842d049e 0x1b9462080b701e2 0x3439c83990726) (w 0x1cf4053836d000e 0x1cec01384d90d4a 0x3943a3873100aa 0x1d244dc86e481e3)) (q (w 0x3439c873101e2 0x1ab4078c0e50e8e 0x321c5fa8736823b 0x117433885af0c5a) (w 0x1cfc08e874516ee 0xdb40068739000e 0x3c40728747014e 0x2dc404411d8e92)))))))) (q (q (q (q (q (q (q (w 0xc9411c80970d4a 0x321c3728c4b0e6e 0x3c408e83990726 0x3439c80070e7e) (w 0x15439d80a706da 0x4c43a240f181ca 0x3c429a87490a7e 0x29c1b680550e76)) (q (w 0x1c39f80e50e8e 0x43c1628736823b 0x1d243a2811d0e7a 0x1cec07885350a7e) (w 0x29c1b680e500aa 0x1c39f800d0e72 0x6b40af8496801b 0x7a461340558316))) (q (q (w 0x39616d8494814f 0x2a92078cbb317ed 0xad410d411d800e 0x4c62098b2c825f) (w 0x57e29a81d502d9 0x16542838b9717f5 0x32740a7850682db 0x15445c4417589ce)) (q (w 0xf4c1e8801f085e 0x69e4f789f882f7 0x226c240847b1939 0x153c15e41bf9706) (w 0x272c34f41db938e 0x22844198cc683bf 0x1c241b941f188ba 0x23ec06f421b8d12)))) (q (q (q (w 0x68c0d2811104fa 0x37e0d781b50986 0xe5c0de8825067d 0xb4c54b41a38a6a) (w 0x68e00381a3037a 0x32405781f30259 0xc1c1c6814f1542 0x2f5c092818d0d1a)) (q (w 0x5142b78593133e 0x1b4252802702da 0x103c20a87b50f42 0x1c5c006876b19c2) (w 0x159a096c5390d62 0x1040608b95096a 0x1c5c3c08c910f82 0x1b4400387b7078a))) (q (q (w 0x26c05187b5171a 0x10543d0806d1916 0x1ac420780270b02 0x3020f9c12d0f66) (w 0x84402088d7008a 0x142407f87c10856 0x1e040f98507074a 0x26c04b83c50a72)) (q (w 0x1e840368c8b0146 0x1ecc0138581082a 0x1ac420787b5025a 0x29b2060c0070f6e) (w 0x25840c2856f17e6 0x28c06083430e42 0x1edc3c087b91916 0x9c2c087b5000e))))) (q (q (q (q (w 0x10543d0806d081e 0x18464540c18d62 0x2e540ed40ff8146 0x4b62e385770b36) (w 0x1dac39c80c11789 0x70c04286508183 0x16e2042c18f16ba 0x5bc093888d06e2)) (q (w 0x43c3da80710f22 0xb9417182dd0f42 0x63c3c087b915b6 0x1ef422e876b001a) (w 0x7ce00387b70182 0x174c1a58245034d 0x5bc094859d111a 0x1e8408787b50f22))) (q (q (w 0x7a417282e305ba 0x63c0fc81c303ca 0x1c3db800d08ba 0x1ed20b7c7b90f02) (w 0x23b45bd87d503de 0x191c324829d100a 0x5bc1d48b5d010a 0x343c087b903e6)) (q (w 0x1ef422e876b0d62 0x21600387b70182 0x1ed40b7c4b30e29 0x3043de87a1021e) (w 0x43e296876b001a 0x116c24c842b1081 0x63c08782e504da 0x1dac06087bd001a)))) (q (q (q (w 0x21601380850f82 0x3441f38c830ae5 0x63c03689770ab6 0x26fc62f89ea83df) (w 0x1c3db808f0f82 0x1dac06087bd031e 0x23e04287b3001a 0x97c22e810f0f81)) (q (w 0x23c3da84171932 0x1ef40c780070f6e 0x14ec26c800d0ed6 0x1ecc0608b41012e) (w 0x2bfc0e0408f810a 0x16b407481e1024a 0x23fc3d086a10a22 0x2bf457683231066))) (q (q (w 0x16f42e087b508ba 0x1f0426584db09d2 0x140c5e689eb117a 0x23c21585091082) (w 0x1c3db8b41012e 0x1dac06087bd031e 0x1ecc29d800d0d62 0xaba042c027010a)) (q (w 0x1e6c281408f8856 0x43e04b80de8183 0x2f5a092c7350019 0x18420e0c1130fe2) (w 0xd412441f384fe 0xd6128830f168e 0x20ea111c365120d 0x230a113c43306c2)))))) (q (q (q (q (q (w 0xe7400a422f8786 0x96c0e640158736 0x8c4023830f0512 0x1832023c007177e) (w 0x13d402341cd977e 0x11e30680770412 0x5b443882c118e5 0x8c402387290a7a)) (q (w 0x8243068077039a 0x33540a285dc808f 0x1a8c31f8027001a 0x17b42f48211000e) (w 0x11c30c821f0456 0x26e4371416d8412 0x82438680470c32 0x916589860c808f))) (q (q (w 0x17cc02381630e51 0x5b43068231048a 0x6ea023c1cd0412 0x338c526416d868e) (w 0x1c4c1e681b5034a 0x15743868b95084a 0x2dec08986270b36 0x7fc2dd800d004e)) (q (w 0x1c31f85e90422 0x1a8c1048619061e 0x1a8c10441cd8412 0x1c3c09686268463) (w 0x17cc013811316f6 0x1c340038b130c7e 0x8440ff85bb0c1a 0x73411885e90412)))) (q (q (q (w 0x20145bd8026848b 0x1c31f8cd50bba 0x8c40e685e90422 0x73600682450bda) (w 0x1c340618a790e59 0x19640ff85bb0232 0x18fc35183cb008e 0x103c59b85f1000e)) (q (w 0x17b451d820f0c1a 0x340e68209164a 0x30e53a8047804e 0xf8430682a70c31) (w 0x4dc2f880c3008e 0x4de18082568233 0x7520e6c39705a1 0x1c5ee41d58a6a))) (q (q (w 0x8c621083288413 0x18d2012c0ab0049 0x24c4d442458836 0x95e20d863684a3) (w 0x48a083c375020d 0x25bc426412381ea 0x9be219849284db 0x3ea03cc07700f1)) (q (w 0x117413b40fb885e 0x9ee20e846c84ef 0x65a13ec35b13c9 0x4ee09f813b147a) (w 0x2fcc47d84e1098d 0x17742fd8b9b14ce 0x61411c88ef078a 0x17a403681450382))))) (q (q (q (q (w 0x2354207800d0bda 0xc7431f830909b2 0x16ec0ff80070a7e 0x46406186190c1a) (w 0xc9404b86550bde 0x10dc0294197808e 0x23bc083828717e6 0x8e4036810d0f56)) (q (w 0x44c07f8bb70552 0x15bc64281da8383 0x5142f982898b7e 0x7045db85ed1626) (w 0x3450885e90226 0x16ec0ff80070c7e 0x186410780470c1a 0x19642f786550186))) (q (q (w 0x11e0138119032e 0x297a08cc5bd04d9 0x224c30d822d1786 0xc243ff856f0aee) (w 0x2ef45d4832f1056 0x3408c881304c2 0xde405b87eb004e 0x46628584d909e2)) (q (w 0x1de408c82bb0fed 0x105400387e309e2 0x1da208cc7af0fe6 0x65e3bb877902c6) (w 0x11da0e0c467108d 0xb2a0ffc6750c62 0xa4320420f8a5e 0x2e742d6813f0252)))) (q (q (q (w 0x1b411c85af11fe 0x392014c8ed19aa 0x26dc35740e588be 0x4032870a84c3) (w 0x6c2000c58b017a 0x2ae2032c09b034a 0x85206bcb0301ae 0x341ec81a10a42)) (q (w 0x84462587c30792 0xc7c04b8027063a 0x232c50784ad04b6 0x1c09087c5116a) (w 0x118c18e41b1861e 0xc3c38c839d004a 0x9438c8944804b 0x960d880070242))) (q (q (w 0x25c64c845b0499 0x1c54215818f0f86 0x34209876d004e 0x139c296848f1082) (w 0x1f2c38c84f10ca6 0x1c443b641b19626 0x23b430b8266849b 0xc3c0ee406b80d6)) (q (w 0x16fc44980f683bb 0x894209876d13d6 0x2c4c3e5824d0f86 0x3de3d1800d0142) (w 0x343e181490ed9 0x3dc3e6852d190e 0x3de3d18b130f96 0x2cca008c8950021))))))) (q (q (q (q (q (q (w 0xa3c18780c5162a 0x2ac02340c58a72 0x2b42055c871068a 0x13445a425b861e) (w 0x91c14340498092 0x1365ef8433084a 0x2722123c2a10489 0x3e2133c1e908d2)) (q (w 0x200a001c0030136 0x23ea07cc0610222 0x16f441981f10f76 0x11740c78beb03ea) (w 0x7d62df81da83e3 0x308c2d988930aea 0x63c07c854f03e2 0x10e408b83d083e3))) (q (q (w 0x9b621c88af022f 0x12da147c37719d1 0x676244844b033a 0x2d92153c9330c0d) (w 0x6d2154c397140a 0x18ac2ae866d0e4a 0x12da157c1130c66 0x5fa15ac2fd089a)) (q (w 0xaee4c4898f18e6 0x1314185822d15d5 0xe4c0bf422d8ff2 0xb0649d83bd0732) (w 0xcf2165cccd050d 0x14a42658b4d1576 0xb6419d42d18a4e 0x62c0318b5085a7)))) (q (q (q (w 0xbb607a867a85ab 0xa9a177c44902fd 0x83c648817f0736 0x4f2107c52f080e) (w 0x1b52122ca53048a 0x732107c7d9041e 0x1f607a83bf00fa 0x2cba0e6c1e30435)) (q (w 0x5c5a38015006a 0x240078046802f 0x226412440098026 0x2458180d70586) (w 0xb940c380de801f 0x6845b4897c8027 0xdc416f80be806b 0x171c2ae8aa6817f))) (q (q (w 0x5465080c081af 0x13d43fa896509ce 0x86e0048945061e 0x2104034839b05dd) (w 0x32aa124c009080e 0x14b400a817508aa 0x1c4208069074a 0x9420bac2490012)) (q (w 0x2d1c5b3817f0792 0xfbc056825b1622 0x21c457e830f15fe 0x2982128c007061e) (w 0x5045ab41038206 0x1c244a981030162 0x17042e2857110c2 0x172413740b183ee))))) (q (q (q (q (w 0xb2c615823701ca 0x23b432581fd0316 0x186c30986150b8e 0xb9405883b103c6) (w 0xb2c5ef86e681cb 0x2c41be81e703c6 0x132072c2e501ca 0x302c0228bb30136)) (q (w 0x252c2d680d1093a 0x23b447f85710c96 0x16fc2e085c31126 0xb942fc89eb00be) (w 0x2d42022c06d031e 0xdf42bb84b9138e 0x734446861b05b2 0x13605881e303ce))) (q (q (w 0x1e22081c10b0f55 0x1343ce879512ba 0x32b4645810b0226 0x2dea0a0c04100da) (w 0x1e940c5c113130a 0x1ec4090839d1896 0x10403a81410f4e 0x8441b68007064e)) (q (w 0x44c12b813c8283 0x322c16c856f0216 0x1b46568ca901a2 0x25c0a086ef0dd6) (w 0x251453a887106da 0x341b0835b0012 0x73658980148283 0x1b840548a5d008d)))) (q (q (q (w 0x237a054c30f0082 0x13745bd819b0cd6 0x1c0437b86eb0dea 0x84410f81cd0152) (w 0x21c457e8b6706da 0x1c187894514ea 0xd841ad81410012 0x52054c00d06ca)) (q (w 0xb9442d414192ba 0x73635e86af031e 0x1ad411581410e5d 0x84404b86b70316) (w 0x1c4a28a7510e2 0x3405481418012 0x171c2bb81da8153 0x8ae0c783cc83cf))) (q (q (w 0xdb404b8ca90d6d 0xb94003894510e2 0x328400a42378012 0x2427380690a5a) (w 0x3411b87a6802b 0x1f4211bc0070fc2 0x29d45b38211079a 0x95e00387e1031e)) (q (w 0xff211bc00d046e 0x29d457e84d9081e 0x58c29c830f128a 0x1f8c11b80090492) (w 0x8de00380a9074e 0x1afc0f78a5d0f5d 0x1fcc1878871090a 0x14b400a80c08493)))))) (q (q (q (q (q (w 0x1ec200ac30f09ce 0x5436081ef14ba 0xc3c43884850436 0x1bbc0f7869e802b) (w 0xc3c52e818f1316 0x54438848505ce 0x3453b82510492 0x1f6a00ac2370152)) (q (w 0x25c207818b041e 0x29d443884d90422 0x2406e848b12ca 0x13245be8b368183) (w 0x20cc01a420f958a 0x314055421b8c3a 0x10437f424982c6 0x142c1d3824904df))) (q (q (w 0x2a411b80150182 0x83a00ac251001a 0x2a629c840f0886 0x2bc2060c1610f89) (w 0x105c34381d7059a 0x6a20b0c00709b2 0x14ec3e5818f08ba 0x1e43e141a986da)) (q (w 0xdb446486f2841f 0x2efc46486f4846f 0x1f0a153c36d046e 0x1f6a161c7cf12ba) (w 0xa9c1618bbf072e 0x3d45a98690854f 0x14fc15d897f0f4e 0x6d43e285b1076a)))) (q (q (q (w 0x25c15381130316 0x251453a88710422 0x472153c009000e 0x3215dc53f0c42) (w 0x943e742a7854e 0x62c3e1823716ce 0x1bd211bc2110f8a 0x1f6a161c6f70316)) (q (w 0xb0c0b487e50316 0x2bc402780831382 0xaac20b84d9076e 0xe5c1ac8c4b054a) (w 0x8dc03b83950722 0x25141b6830f000e 0x12404b8a750422 0x340048871090a))) (q (q (w 0x5600a8049854e 0x13e4df8881103d 0x5fa041cc2301bd 0x25ca0b4c2f505fe) (w 0x8de35e869f03d6 0x55424481990569 0x2b0c0a7819d09d6 0x5fc22482fd018e)) (q (w 0x14ec0ba8007046a 0x942019c0090066 0xb540684015802a 0x15bc0fb81fd0196) (w 0x924128414f8b7e 0x32d431e41558a16 0x20cc52980350a1e 0x9a42f285db0aba))))) (q (q (q (q (w 0x8cc00684dd00da 0x1d943bc86a90ee2 0x2bc452e876d0ed2 0x29d4108800708c6) (w 0x30c0288871012e 0xc3c57e8251068a 0x97c1fe40358012 0x541b680348187)) (q (w 0xd6004894502aa 0x2d8427282a104c5 0xb945da8c7d0386 0xf2c5b387690dd2) (w 0x1ddc3b8845d06da 0x30e28580c282ab 0x5540618a5d0ed1 0x29d44a280070eda))) (q (q (w 0x2ac004830f15fa 0x13d401a801504a2 0x224c45080de8187 0x2d9c009876881bf) (w 0x192c42c876f0e62 0x19cc2ae88050c5a 0x207c33b866f0ce2 0x21c41b68211012e)) (q (w 0x1dc426e894514ea 0x1dcc3b287790eee 0x2400380150eda 0x2562009c0350186) (w 0x1da40068b7b00da 0x312c0bf876f043e 0xe6c1ce8211012e 0x1dc44a28a7510e2)))) (q (q (q (w 0x1aa400480070ef6 0x109a009c013002a 0x4ea01ac2d910aa 0x201440b897f084a) (w 0x30e2b785731126 0x4ee1c8839503ad 0x4ec0aac0091289 0x3384003841702eb)) (q (w 0x6661d384f100ee 0xdb409d81330edd 0x1dc4139877b128a 0x23e20cec009000e) (w 0xf8c1ef842b0786 0x2a4c1408233005a 0x6740cc402d8452 0x4c00a800d0eee))) (q (q (w 0x11244f880328333 0x5fc17e83c1018e 0xce29f82350576 0x1441ec821b1219) (w 0x964108809708c6 0xc3c53a887115fa 0x1dbc1e282730ef6 0x3400480070ee2)) (q (w 0xbf41dc836d04a2 0x8d429f82bb02fe 0x540098199177e 0x7140458bc88027) (w 0x7f41a480d102e2 0x2840fb820501c2 0xeb45248b70802b 0x171430d820503ee))))))))) (q (q (q (q (q (q (q (q (w 0x15bc2ba85771126 0xeb409783b28117 0x15dc40b85c50c36 0x422063c56f0aea) (w 0x9f4058895301da 0x31c1d6887705a6 0x30e08980c28163 0x2fa070ca4b1639)) (q (w 0x241433482d90b8e 0x3b626e8913120e 0x38430d80b503cd 0xe745a540b5963a) (w 0x4be0048b828213 0xb220b8c0091921 0x2425241998012 0x7160048b08833b))) (q (q (w 0xaa0bcc00902f1 0x24034402b8012 0x2600481be80d3 0xb3a0dfc0670191) (w 0x21240b3420586fe 0x520b3c1eb1226 0x2fa00ac55d0afe 0x34416c80bf930e)) (q (w 0x3ac1d6421b89ee 0x26bc0658611015e 0x7ee18781fa81d7 0x4840eec52d03b9) (w 0x1ddc10d81ec8453 0xc3c3f3879500da 0x1c1148a770fea 0x29dc645421b83f6)))) (q (q (q (w 0x7ec10d87d70226 0x31c3bb421b80da 0x1fcc3ca806d01a2 0x86c0fd830f1342) (w 0x1aa4102869e83f7 0x1af400386b7040b 0x86c11486c08437 0x814360421b800e)) (q (w 0x1adc10d84170ca6 0x7ec35e82e5000e 0x7345b88318840b 0x20ec21a86a9031e) (w 0x1ae435586c1044e 0x1af417280070d6e 0x7360fd82050d7e 0x1c0908a0f03ad))) (q (q (w 0x1aa41358b4483af 0x7340eb86bd0b52 0x7360fd82050d7e 0x73435a87110d51) (w 0x7ec35e82050d7e 0x1bba0e6c013001a 0x1e9c3b4818f1316 0x73400687ad000e)) (q (w 0x194c0ee841683f7 0x7ec3d881dd8242 0x244a0fdc1cd000e 0x1eb43d887690bd6) (w 0x2d142d442058f5e 0x75c3b48253012e 0x75e10287af0f5a 0x75c3d287110ed1))))) (q (q (q (q (w 0x340fd87af0f5a 0x20ea0e6c013039a 0x11742168557028e 0x1dbc3bd8771028f) (w 0x8cc51386f483af 0x20cc5bb836d165e 0x7ee48981570cba 0x244c33485c70311)) (q (w 0x1bca0c4c7f50eee 0x1b4c05089af029e 0x4c3c2876d004a 0x2504379402589e2) (w 0x6a40b0414f815e 0x63c0a788cb04b6 0x1f143e587cf0eda 0x4ec0e2414f800e))) (q (q (w 0xc3c0a7831f17de 0x1db40b386f28277 0x4ec27887cb0f9e 0x59c37b413b80da) (w 0x4ea0a7c7710fca 0x340e6801302ea 0x211453b8b908277 0x1f3c3e18113028e)) (q (w 0x1b400387c50f96 0x1c440fd87da82c3 0x13c40c4814f03ae 0x105c26c816119c2) (w 0x340e680130276 0x5d4359413b800e 0x1e40a384f0829f 0x1acc360814f0d6a)))) (q (q (q (w 0x4c09d86b70d7a 0x20a03cc007039a 0x16f42df88a11126 0x7e41b681548107) (w 0x1da40c786ef03d6 0x1e9c3d687b108ba 0x1e60068079000e 0x9209dc00703b9)) (q (w 0x4ec35987cb0f8e 0xb42012c1cd00f2 0x1c1cb85350346 0x4ec01287a28277) (w 0x1dc2012c1cd00f2 0xdc1284079800e 0x4ee187877714ba 0x920a3c0770f9d))) (q (q (w 0xdc361413b8276 0x1bd40a4830f14ba 0x262c34f818f1316 0xb9c0c78b6704ae) (w 0xde09d8025001a 0x1b841878a5d0155 0x1fd45b387db0292 0x3409d80370d82)) (q (w 0x9dc3794037804a 0x1dc10787c50f0a 0x4ec01b8b67000e 0x1bd2055c025001a) (w 0x2ac278871102ce 0x94006801316ce 0x1aca055c13b006e 0x1dc3e5413b80ee)))))) (q (q (q (q (q (w 0x51c01b80250156 0x72a01bc025006e 0x2ae3bb801716ce 0x94a0a3c0170d7d) (w 0x40436f414f94ee 0x5563f987d90292 0x22b4029802300f5 0x62c45c8887097e)) (q (w 0x156408980a109fa 0x168a011c6950b7e 0x158c01186dd001e 0x1a542df81f70a9a) (w 0x1f843eb86fd0d32 0x5c52e8155029e 0xc9c03a8007061e 0x1f0a007c0ab16ce))) (q (q (w 0x8e03b87cb049a 0x14b43e5825309e1 0x2ac64381310b0a 0x8c2784053801e) (w 0x3e029800f002e 0x14b435f826b0e35 0x2ac00786bd190e 0x1ad43888146802f)) (q (w 0x2ac00786bd002e 0x94009800d006e 0x1b2c0508cd0801f 0x1de453786e8802f) (w 0x1dbc00b82490047 0x343bd800f0026 0x5e3b486a9074e 0x5c2078bc50045)))) (q (q (q (w 0x5e3bd800f0026 0x68426a81cf0429 0x84412c83d900a2 0xcc53b8251063a) (w 0x2efc1e4876f061e 0x1dc400b876d023a 0x5e006800f000e 0x8e203852b02fd)) (q (w 0x14cc08481bd141d 0xde025831e804b 0x1aa44ae876f061e 0x3c00680170ed2) (w 0x1f9407687e2802f 0x2fc068404b8f1a 0x14616c806d09ee 0x14404d80b50dfd))) (q (q (w 0x1d43cc87f700a7 0x21f203dc06d064e 0x80c10389050a1a 0x3b426e88d31226) (w 0x31c53b80ea8157 0x7b403d80ab0f3a 0x2f1418780070096 0x9c41938075081e)) (q (w 0x171c017407b801a 0xbe26e84fb0cd2 0x2f1403d87cf09e2 0x25e203dc40f177e) (w 0x1aca028c06d00a2 0x1ec3608bbf0d92 0x1b0c375808a80f7 0x654036896101c2))))) (q (q (q (q (w 0x206c124825b015e 0x3c0068007018a 0x22e00b83a70026 0x2ac0f6879900a5) (w 0x4c036881b0096 0x153a029c30f000e 0x26c5f58593172a 0x22e446986ed0146)) (q (w 0x1ebc089869909ba 0x1df43d487a70f4a 0x1ec003808b00a6 0x5c009800f001a) (w 0x1ec401b87da80a7 0x3403d830f00a6 0xde00b8013001e 0x1f440608b8d0dad))) (q (q (w 0x5c024825080a7 0x5c3978037806e 0x1afc4dd869e8093 0x1b0402486b30066) (w 0x4c0078017006e 0x19a455882988067 0x18442ae84df075e 0xabc0da88b90b7e)) (q (w 0x1ebc08983c50d2a 0x13dc3be87a70f4a 0x1f0c66887a2806f 0xc7c1b68097006e) (w 0x8c01282090552 0xc3c4ae8121001a 0xcc00b8013000e 0x5043594023801e)))) (q (q (q (w 0xc3c00680250552 0x5c0198023000e 0xd140234017801e 0x297427186cb09ae) (w 0x5ac187876f0226 0x3412f848b032e 0x82c00b800f0ef6 0x9bc3fb4023802e)) (q (w 0x2e540328ce2804b 0x2fac2cd855d1172 0x1bdc0cd86690226 0x234c48986f50dd6) (w 0x1bea019c04109ba 0x26c0fe8a2b172a 0x1a5407585bf0b26 0x1c0406389c70226))) (q (q (w 0xcc3f2879d0fb6 0xc9c0b58075004a 0x960068163000e 0x13c403b802f0f9d) (w 0x4c011802502c6 0x1aa2009c00f002e 0x4ec011c6c10d92 0x105453c80170026)) (q (w 0x2cea007c00f002e 0xdac14b82a1053a 0x20cc4c88bca8027 0x2e8c2b7856d1126) (w 0x2841b1882912a6 0x31fa009c3770026 0xe1c0d381ff097a 0x2a1c2fa4017847e))))))) (q (q (q (q (q (q (w 0xa4324402585c6 0x2142017c18f16ba 0x29144608287194a 0x16340ac860e8067) (w 0x25242a78bd11946 0x2cc470806314ca 0x2844de83630172 0xde11c832b05ca)) (q (w 0x21a020c08d0195 0x2f441438a65194a 0x12611c810d06ea 0x1d615682dd1115) (w 0xafa03bc06d07a9 0x119c143407b8bfa 0x297c40584791292 0x44c033881d0376))) (q (q (w 0x322a043c37709ba 0x28c043408b80ce 0x21e0898bb70116 0x7419784bd1039) (w 0x11c2045c379016e 0x10dc51640ab86f2 0x2dec5798ce91056 0x15b444988051026)) (q (w 0x1fe2057c1130ade 0x15b44498813107e 0x2fac5f840b58ade 0x11d430d860f01ae) (w 0x2d4068899b14ca 0x2cc05c80a106ee 0x2344cb40b5937a 0xcc4a48ca500c6)))) (q (q (q (w 0xd45228361050e 0xd626e837712e2 0xa5c1438ca509ed 0x79c301406385be) (w 0x23cc05980630d76 0x8e41bb8a451016 0x1592046c06d020e 0xea406340bf82e2)) (q (w 0x316036896112ae 0x7f4590815d0b4d 0x244c27c8267146a 0x15d440b88330b8a) (w 0x35e26e856f0ada 0x224c40988fd035d 0x336066856f0ada 0x13744898aab09f1))) (q (q (w 0x2a9c66c824681c3 0x224c4d7813d0b8a 0x3ae068856f0aea 0x11aa076c1e50df5) (w 0xda454f8cd5050a 0x20cc476821d0dda 0x17040cd810b0876 0x2fac17585bd0b7e)) (q (w 0x17443048a4d057a 0x14c4652854f0c76 0x79407580a30136 0x13745228a5703d2) (w 0x2f0c5058b7a81d7 0x180c30d8627051e 0x42604d8113025a 0xd9445d8819180d))))) (q (q (q (q (w 0xeac04f81d2823b 0x88442f409f85ca 0x44405e412186ca 0x7dc0d68cb51856) (w 0x183c2e3855d1026 0x106405e41318c36 0x16fc4a988131126 0x3f443b81810b7a)) (q (w 0x2f61bc81bb0262 0x204c47f87f90001 0x6042de85c112a6 0x61bc81bb01fa) (w 0x25b409f803d07e9 0x201447f864b01f6 0x27ac2df85c10b86 0x5a201ec113031e))) (q (q (w 0x3ee1de83c10726 0x2d3c0e885b501b1 0x164a06cc31109da 0x16207ecbd7028a) (w 0x2f8c3674059828a 0x4c636e86d70dc2 0x4ee35e8be30d5d 0x1f04368811d0f41)) (q (w 0x4ec35b411d8f7a 0x1c0405b8a9a8277 0x1f8402f800c827b 0x1f9c05a405f800e) (w 0xddc02f8be30f2a 0x1eb40f8800c80bf 0x17c3be87a90f4e 0x28422880b30172)))) (q (q (q (w 0x33b409d8377000e 0x15dc00a405f800e 0x3200ac61b0b8e 0x2eac3e240b582ca) (w 0x1f2c3d187cf0277 0x1fd404f87b08283 0x4c41b28acd0fca 0x51e003800f023a)) (q (w 0x1b443d082e50445 0x4741bb84dd0f7a 0x1fca08ec7c10f7e 0x1c1bb814707ee) (w 0x320a3c00f023a 0x1ec43bd80a103de 0x4c436087e50fea 0x1c007811d028e))) (q (q (w 0x21402f8130823b 0x4f202fc007001e 0x5448f4131975a 0x4c43d84015806e) (w 0x17c36087e50fea 0x5040078085000e 0xde003800f010a 0x17e4a784bb0235)) (q (w 0x4ea01bc0370239 0x1e8c3e787b3000e 0xde00780370f96 0x1bda08dcced0ef5) (w 0x1c65880a108ca 0x1ba208ec00f010a 0x2ce4006413186f2 0x4c611c86a90262)))))) (q (q (q (q (q (w 0x1ba09dc36d00d1 0xa7c2b084ef031e 0x26342a8854303c2 0xc3441f845b003e) (w 0x1fe45fa8be10616 0x204c45088ed0c96 0x185401d85c70aba 0x23cc30d860f0c26)) (q (w 0xec455a8a9b00ea 0x47411c81310276 0x3c296808505ca 0x31944de401f806e) (w 0x7c3f086bd0077 0x7e0078085000e 0x1b74626813b1535 0x21400386d70d3a))) (q (q (w 0x7e01b801f001e 0x1b3c64d826108a1 0x3c042801f0d5e 0xde05080b4803f) (w 0x1f2c3d186d30eda 0x6da00fc01f0d66 0x2d6172806f83e6 0xb940db805f0445)) (q (w 0x3c202fc3650472 0x192c56a8bdf0962 0x137c27084351142 0x2be430786150976) (w 0xd941d98223122a 0x1e043db87bf05ca 0x3c6003800f0f7a 0x1adc3f180a10169)))) (q (q (q (w 0x1d9402f40b5800e 0x1fac00a405f8ef2 0x17c03782e50f32 0xfaa00ac2e50142) (w 0x12c4450864b1766 0x183c30a837517be 0x12ec27084350866 0x43448a83b3013e)) (q (w 0x1aac35f83650446 0xb9405a8239002a 0x18445248048802b 0x48413f80b30172) (w 0x1f9c3ca8777137a 0x1c3f0800f0c9a 0x543f986bd0142 0x1b0a00ac01f01e2))) (q (q (w 0x4343658af901ca 0x1b5c11c86d90d9a 0x1b7400786d1000e 0x7c00a869d0dbe) (w 0x38c0108004802b 0x15742bf85790366 0x2cc05c80b701aa 0xacc30d84bf09c2)) (q (w 0x29f40dd882715ba 0x1df435780a11936 0x1b3c1b2800f0f42 0x5600f80150f5e) (w 0x1c3e286c51379 0x1acc3d187b30da6 0x3200ac015001e 0x3c04287bf04a6))))) (q (q (q (q (w 0x2143df83650ed6 0x7e00787bd1542 0x6d2010c11101fd 0x15740c980d1026a) (w 0x328c30d860f0aee 0x28442880211292 0x32c141856c8093 0x1dcc1bb804880bf)) (q (w 0x343bd87650ee2 0x134a024c0070eee 0x2e405989490a96 0x154c3ce406f8e46) (w 0x192c43089ed00de 0x16f42e185c51026 0x2840c789eb07e6 0x2e4076409f8042))) (q (q (w 0x26405ac9190b72 0x1fd41bb810508a2 0x8404f87950fce 0x207a024c049001a) (w 0x278c3328bbb0392 0x16c445088330c46 0x1aa204fc3c50b56 0x15444640d58092)) (q (w 0x79425f823f05c6 0x2eec40f84770936 0x29c35b89ad08ba 0x192c36083771442) (w 0x170c45088331126 0x63c4f585bd0b7e 0x15600686ab000e 0x35402a82e70fe9)))) (q (q (q (w 0x2ac37440498092 0x344258c870ede 0x81c5a440558092 0x4d44f6806f0406) (w 0x192c43081b501a2 0x171445088930ae2 0x16f42df85c10b86 0x2840c789eb07e6)) (q (w 0x2ac37e406f8042 0x344b18c870fae 0x34003805500de 0x217432940558092) (w 0x1af2053c25f0d7e 0x15435480a7007a 0x5412f8049001a 0x1dcc151403d803e))) (q (q (w 0x9fc2b786110eca 0x1260508777001a 0xdd414d806f0019 0x22b4040815b0036) (w 0x7f406883ad036e 0x16fc2b78611110e 0x284024827f09fa 0x6e1b2825f000e)) (q (w 0x137c32b40498d52 0x205c27d8a070976 0x1adc2de85bf1142 0x274052841b0866) (w 0x94c31489eb1512 0x1aac1b28007001a 0x5400d80490d7a 0x7c200dc03d003e)))))))) (q (q (q (q (q (w 0x17c414801f8172 0xb45b6403d86ee 0x1b542098225161a 0xb5c01e80970212) (w 0x97c1bb845d0386 0x1b2c0c786d90d9a 0xb600386d7001a 0x1b52024c0970e29)) (q (w 0x1b842968c8702de 0x1b2c36f800d005a 0x2184151402d8dba 0x27ac2e085c50ae2) (w 0x1b74365802d001a 0x5434e86d90d9a 0x6e00d800f0da2 0xfcc3e780b3003d))) (q (q (w 0x97c006818f01ee 0x1c3e287c70f0a 0x1acc3d980a10eda 0x6c3e586d3001e) (w 0x3c3b54015802a 0x15b408580de8037 0x1b40688c8b0ade 0x1dc43b98777001a)) (q (w 0x7e00387650ed2 0x1dc403688c50199 0x6c003800d0ed2 0x27aa016c6a90142) (w 0x1edc3d0800d0106 0x1c00787810f72 0x15ac4df40558142 0x17e0c7845d1776)))) (q (q (q (w 0x1ec4004c48f0011 0x1a1c19182b100be 0x1df43d38ce70f4a 0x224c3258c2302ca) (w 0x16f42df85c31066 0x14ec006814913d6 0x2841d3800709e2 0x12c45ba405580aa)) (q (w 0x308c41e8a5317e6 0x16fc450889300df 0x3e41af83670b7a 0x340c7825313d6) (w 0xdc3be87a90f4e 0xde050800700aa 0x1eb4003803b0fc1 0x5401b800f0f7a))) (q (q (w 0x1c35b4037805a 0x20cc2ec84768077 0x16f421a84331142 0x13740c789eb1256) (w 0x1564b981e903ca 0xba40358187021d 0x224c2de88a10b82 0x1ae2e1864b0b7e)) (q (w 0x2436040818ab2 0x224c3258c2300be 0x16f42df85c31066 0xf2c19182b113d6) (w 0x136404b84170d0e 0x14ec01d800d1682 0x1aac1d3800709e2 0x152004c00f0d62))))) (q (q (q (q (w 0xe641dc405f8472 0x20c04b85f702fe 0x20433c816913d6 0x1ad4360853503aa) (w 0x220c02f82390e22 0x3c358818f000e 0x24006803b0d56 0xdc01680150d5e)) (q (w 0x207a004c0370d7a 0x1dc43bd8ccf0cde 0x1e7c09c84db0ede 0x2b045e980ad0126) (w 0x4dc1dc836d07de 0x25c209800d033e 0x1c3bb8b4109b2 0xe9c278853b001e))) (q (q (w 0x207c65d402d802a 0x24c2da8ba509b6 0x1f4405688330122 0x27ac45e8bd30b7a) (w 0x4dc1dc836d1582 0x2d040cf809707de 0xf24670800f04be 0x34003853b190e)) (q (w 0xe9c2788037802a 0xb6004802d002a 0x2b041898bd30159 0x8441dc83ef063a) (w 0x1f5c0cf818b026e 0x136404b8413001a 0x14ec01687e11682 0xe9c003800f09e2)))) (w 0x16c0150012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32154429962150614593126893572002283001223584227359),(1,6247244621162274576897000398282756),(2,1805979735667294212),(3,231),(4,1080973872201113629),(5,14161658060),(6,40),(7,1761333),(8,1085495067035598983),(9,6378295565507824872181262870629153668430537858524967363485721),(10,131956428996661),(11,4685981958111746515023),(12,1540284404982276118),(13,5771886645),(14,6937277362911205783907758458003481),(15,8855337910493987938324),(16,29139809804293),(17,139644486721560),(18,34156213142726385274159181),(19,52),(20,8539149489011801589452036743962649),(21,1044961022732476572),(22,1080949680797818909),(23,153825908822542031559765264096823915913241),(24,3579082729298824781846),(25,144295842370696158860698991028647724523542),(26,1416267478904515311246132898013367328699752473),(27,76473413433089970477211701),(29,835608),(30,1416251145350903106198979186868212590688018452),(31,175929444278289),(32,170158797820741757707318536198358858645524),(33,60450460381789114067132440),(34,170159960956085299226614961939580748898329),(35,9798992004),(36,140754468864021),(37,42208100602875657554710113780989698089),(38,11419163613187714893413382348960883793238262276121),(39,38387896287284599861264432),(40,21103644608691702168149693365915688980),(41,5132019151054479178384711916658696),(42,21104030014092485154287791127778566185),(44,508962287592579113),(45,29319661219451688064376857),(46,68727060832333),(49,92797499480925784956904158197163502211151017717997574),(50,1387137824704372755),(52,17114833118),(53,436943330606093886030987771451749473525777),(55,267915539282860201732428772217825870972815345214193668),(56,38387121307833780555612201),(57,932355636938809479),(58,4169428084752600719439),(59,34155364466380609325096985),(60,835648),(61,1724948482378883094),(62,77380661308238134957449302),(63,76170222351147474696445993),(64,170159960956100149369040972676263288578065),(66,16980295766),(67,1416267478904515321151768832449202783120465937),(68,436899197472710678),(69,56830176204011226190405509533940310041),(70,11602052036813190164409318060932028972446676910105),(71,936861435589394541),(74,980480551374888635134881865794),(76,423386195674996755),(79,51344007483017621798070096920179974180),(84,139104396026028),(87,3133424858692872222477284965758115050862854162),(88,3925101313739088707826740191277312349703446546),(90,11601851317854742696739951390513534451436493094916),(94,170158797699022537053382437397976934850591),(95,140204713058461),(96,1139537160098857056),(97,46691668930476235555224748054582263816),(98,20771155063101537669424771045150367766),(99,10367633172710677823553),(102,255041944922828294100986527752),(107,5699671573178940912342783779946561),(108,1148542164894703772),(109,4612122919274463797284),(112,7707630123940456252785615486599196),(117,778601281096354249328696967415183574021809429092529020936),(118,21103644531931259114162261711701196804),(121,152464114477142015958780081212701322723377),(124,1955571067136992509957),(125,1153061707440193681),(126,454892702644117512),(128,110511455780977),(129,292763115857453064),(130,21103644608692004916113431087076843545),(131,436896997912944648),(132,95042366062777816504468863721067178478629280505077781),(134,563003285842878534),(138,12101501009351378804744),(139,13134644785966536368173),(140,76166901932702909828685849),(141,76775645018622205146882112),(143,8855009181260254470209),(145,9445881515600766017681),(146,68727060865077),(149,37783101313542317509083153),(150,589390163151688957842891360368228628111378),(151,1153061709319880876),(153,38388006967746293205286953),(155,123709689569481),(161,3133424859191332728320037192133794054908706841),(162,229254952820777),(165,572025878461554750),(166,68914527665196939723743260),(168,15237474527328594370598),(169,16913277052),(171,4686036006804967137311),(175,1148549861476122825),(177,16980517065),(181,16175112393),(182,208915598680155),(187,4169292959168036282385),(188,140754603188446),(189,59152937974807478257833098148273266694),(191,14631420108),(193,4612122919274464075846),(197,3800484180133484503060),(200,10920981420936351916049),(204,1148557009375322301),(206,1148557009375535329),(207,1153060608935755995),(216,1148541063771684960),(220,132506251927697),(221,68725987065947),(223,10330361342607443001361),(224,13208440770560342483014),(225,4169459609949992255536),(227,15385134030717125541914),(234,140203840512219),(237,435607955214782188190436114303638191620102),(239,14093884498192089227288),(250,566276384112422558160371963557437184819206),(255,15790984946377372188742),(262,15369724105),(265,10330505473188882989061),(267,1153061707440677024),(268,1459208065542299657),(277,4169419061608480940073),(278,31243031957005462884253126987209399862195376168985),(279,1062975412785160229),(280,25502392427),(283,72540235212879055341035544),(285,1445725305884565583),(286,8227756816963566313513),(288,229252134248484),(289,3800452665380647936007),(290,69292256571965528023586914565917868052),(293,53337808882163413455902989872970145817),(295,1148549861475950740),(297,37783101241484723471327252),(298,1607814206445559833),(302,70126184003803232857030790),(304,109957001838615),(306,108210962383546307593183300),(310,4612235513113841410093),(314,1153054010119995464),(317,3657493733483393859505054711977691660207464466),(321,124826276857168573766492182),(323,15053020595190753755202),(324,69122431909304874053482025743905136658),(325,3434459057412926519724668644701292419684179986),(326,940942633329939500050774892614),(328,123622995624126565484666905),(331,307041169708493862060008423452),(335,1010270297401675909507230244912),(337,479164098140114835557433659434000871399449),(347,1585335794821480539),(350,14906410433264178700329),(352,1153061707440529568),(354,4685981958111276752969),(355,9445881516150522241184),(374,1013398437380734992),(401,1153060608197476558),(405,34155733464316877956522009),(418,1286291),(419,208915598663771),(422,262472305979617089645590052891),(423,171523084387472046681721807486919905558536),(425,99143871148959455724503044),(455,2555846082366163931527589801771038),(463,633901773896658352168356274390),(466,17114833084),(474,16175079625),(484,15436906723),(505,292760365736050708),(529,107599010140683813456879657),(531,14093884496543895789647),(532,1387164214124494889),(552,3468379728163981434902),(560,279800745708612464091370496008),(583,140754603188397),(596,139104396026081),(604,29319919473868719998050326),(632,16912449632),(653,563008784071827497),(661,140204713058509),(667,140203907621071),(674,1657456611449118793),(677,1787965337157812228),(679,1823994134176776196),(680,1842008532686258180),(681,1540300898059345987),(682,292768064196722724),(686,3547445),(690,140204713058492),(696,3449113),(698,3514649),(699,3547417),(705,3547423),(717,3547433),(719,14352044320389790793794),(726,10920801280799883444249),(732,436900847075991600),(739,3547457),(740,3252549),(742,1148549861475950752),(747,14942340130748496445506),(752,3481929),(753,3514697),(762,13577312605488041173069),(768,3514711),(770,262472305979671133941301526556),(773,12618036865013211799574),(783,175930383802392),(785,3481957),(791,3481959),(805,3481969),(806,8855401035659521876039),(833,7895778474032449986613),(835,1153060608466002139),(848,140752589545632),(861,12618144960200965808201),(866,1008859098927800343),(883,508966136890007600),(897,175930383802399),(904,4612194980714980483113),(906,140754468864148),(911,1134975281656963095),(912,1771072098453726347272),(917,15237506057473788264470),(929,10920927390935567114248),(935,1148541615004549255),(959,34155880885129485431767057),(968,33249260523574189116170278),(1007,1013431975439212689),(1020,12618036868861838114889),(1026,3416421),(1029,3468379737509561810952),(1030,31133418915280303409061913),(1031,12618009843414641926169),(1033,3383639),(1034,2810185),(1035,3416445),(1038,4612235513113774637133),(1039,14093884496544566927454),(1040,14906410433264648798273),(1045,1540282755446104086),(1046,3948067158065498464297),(1049,3383679),(1054,1387137825643929625),(1056,17114833132),(1062,141295700901952),(1064,3468379728163712974868),(1065,2892119),(1072,3514721),(1087,139103590686908),(1089,8486011239493997764656),(1090,16980517093),(1097,3416373),(1098,1794244),(1104,3383655),(1109,31133418915280304952647705),(1119,109960826789897),(1120,436896997912944662),(1130,17181843657),(1136,2951807853050911162376),(1137,4685864846374794895368),(1143,255046176679795866753950859272),(1144,3579082725450735730696),(1149,2150190453584585897409895756611588),(1151,3449129),(1158,13134536697924198768681),(1163,23689961534),(1169,4685981949314176983088),(1170,34156213174254881670037540),(1176,15369216133),(1180,238710573406298120),(1183,140203907653857),(1185,1261030437330010129),(1188,15089828501747556081668),(1190,99136086609449551411879961),(1193,14610298737421724516418),(1195,2951807853050911178760),(1198,17114734821),(1199,15369576580),(1200,1261048030589820950),(1202,141295700902000),(1208,572025878663102551),(1213,572019282264440880),(1221,38387564200849226951163935),(1222,1153061709319880894),(1225,1022615853111144877463259627542),(1230,1261048031395127301),(1239,1878069770264682516),(1242,3579091736498750930966),(1244,572025877991792671),(1248,1080943079768596521),(1250,10921553465507450265638),(1255,4169450593402942373936),(1256,292763116193054756),(1260,1657456062096048176),(1262,123314603042287727034376258),(1269,175929444278313),(1276,13208440776058035019846),(1280,25503432811),(1283,208915598639163),(1289,13209454080476500992079),(1292,10330568534579856269337),(1293,1143983580423331863),(1295,13134536697924534214661),(1296,210015244607582),(1301,175926223003679),(1303,12101424440460527869977),(1314,423386198627786759),(1318,14905446628855839596585),(1323,572024229194113086),(1324,29058670640),(1327,262474421489161483201370275844),(1329,292768062317428744),(1343,208915598770235),(1344,108211479504872670568833097),(1367,7424248318089935559899494610419758),(1369,487305287043602413890328299680920874065986),(1390,4612122919274464075798),(1399,314470925933311839435676106760),(1409,13490167941),(1417,17114734793),(1421,1441221704109383721),(1423,1878056574447427625),(1434,16175136993),(1438,1143976435209003075),(1439,140752588628049),(1440,139104328884372),(1448,2150098845719631791801134525636612),(1449,10920801290145732263953),(1452,7379269648765816537155),(1453,1153045213155139729),(1463,140204713058533),(1469,13134545706772720951337),(1478,3726481016211514793992),(1486,12618036865012607426579),(1488,13208364209366475923529),(1490,1148557008368713906),(1491,84627611602420354080899078),(1492,1540282755445891091),(1499,391842307055493139),(1501,14093884491596093415511),(1503,16175112417),(1515,10920927384338698674184),(1521,4685981958111478079561),(1525,14905541226988472623148),(1529,2150190453584401461496005454520324),(1536,279807395833728110513388732462),(1537,2693517395128404353044),(1541,1657386791655301168),(1543,8296352310013454361379438493581316),(1546,10920688686960572833809),(1549,1387164214124421140),(1552,6003845802397697481859374094794756),(1553,1387137825308483604),(1557,14610298723676822274079),(1563,13577312604387119996969),(1567,1914091971422289968),(1571,10330568523584068886553),(1573,125908712800453),(1578,139104999973052),(1584,4169428084752130891798),(1586,1080925489058750487),(1593,1153054010859167904),(1602,1261055727171215367),(1603,17181745353),(1605,238710573137821704),(1606,1013379192102387736),(1613,900773258164101192),(1615,1080925489730412631),(1618,15089733919008555704326),(1623,911158024868833601791323349031),(1630,115457101755155196991250463),(1639,1878056573507805204),(1640,3726571094801937276948),(1641,1265567024185417748),(1642,99135717629532080812924953),(1647,423386197285609491),(1648,16980443361),(1651,1139538262496116808),(1652,12618036868861837647879),(1653,14130701413051953504329),(1654,72544035579941407848849472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17e08982550845 0x1dba015c4130055 0x1c3b8802b00be 0x243bb800d0d52) (w 0x1ed202fc02d002a 0x20e388800f0056 0x1c44003802b0fa1 0xfa459e8bf28057)) (q (w 0x130c0d28a5f07da 0x205c41e8c230462 0xd7c1b388a11126 0x3e412985bd0b7e) (w 0x2460c780a103fa 0xac04882370d81 0xd7c1b3806e8123 0x16fc12988a11126))) (q (q (w 0x27ac05080f90b7a 0x321c3e98789191a 0xac048850b0a6a 0x54004825f0106) (w 0xb402f8711031e 0x47c3fa402b801a 0x3242e4821880df 0x7dc37e80b71856)) (q (w 0xf4421b87e704be 0x188c2ba85bf022e 0x62c2d885b31126 0x1f5c1e281131836) (w 0x2840378535190e 0x1ef400387e10d7a 0xb402f800d0056 0x2600a800f0012)))) (q (q (q (w 0xf2c01485c113d5 0x63c3668ce1082e 0x1b5c36786dd0d96 0x3434e8037000e) (w 0x3c36883a709e2 0x2400a86dd0d96 0x248c5dd80e08057 0x1b2c03b86c2805b)) (q (w 0x15201bc69d0dba 0x4dc13c86e10466 0x104c10682250a6a 0x1b4401b86cf190e) (w 0x1b2c36c86cd001e 0x340158015029a 0x1c00486d70dba 0x5604287be8013))) (q (q (w 0xae44a807302fd 0xde172805b0ded 0x4bc40988a11501 0x1aa411c8a2f0bb6) (w 0x2134034848f06da 0x1dc43bc811b05ca 0x1c3b6876919da 0x156006800f002a)) (q (w 0x2dec0bd85f5174d 0x97c2b6861d0c8a 0x44c1e280390eca 0x12fc012828a80bf) (w 0x27e45dd881f0026 0x19402f88a11066 0x11741bb8017013e 0x44c1e287730eca))))) (q (q (q (q (w 0x961cf80688027 0x4c426877b09ce 0x1c3b8876d002a 0x257c3b78101001e) (w 0x1de400680551606 0x4e3bb86a90012 0x20845d4899d0a9d 0x183c2e385771026)) (q (w 0xddc52283b10c36 0x8f4034405585ca 0x1f743c680550fca 0x1643e84055800e) (w 0x1543d38b0312be 0x16f44f54055800e 0x204c00c40598506 0x1b9c2de829700bf))) (q (q (w 0xdb421589eb0b72 0x1df43d880691082 0xaa032c18f0f52 0x174410882190526) (w 0x18434d85510456 0x44c5db872100ce 0xcac0c7879d0fb6 0x25c1f9402b8072)) (q (w 0x257c015852d0e2a 0x1640328b030202 0xcac0c780dd18c2 0x19dc5dd402b80aa) (w 0xf46528a5913ba 0xddc22e81c30172 0x18040ff403d831e 0x25ec01e82030aa6)))) (q (q (q (w 0xf650d818f06ee 0x96273852d0049 0x984581895f007a 0x2402a832b0056) (w 0x4c006800f002a 0x191c00c829e8057 0x8ac30e88051026 0x1c84030817b0aa2)) (q (w 0x1f641e28113176e 0x404581803912be 0xcac3d78799031e 0x2400387e318c2) (w 0x257a00cc00f002a 0x1c7c00c403d9606 0x3400780150056 0x17241a940198026))) (q (q (w 0x176c4a9821317ae 0xe04170856d0b22 0xb144918aef0e56 0xae036823908ba) (w 0x10ac097864513b1 0x14b4420848f1326 0x8e401587cf09ce 0x1c3e287c70f0a)) (q (w 0x300403d8bba8057 0x5c3c88925024e 0x1f0c22e811300e2 0x1e8c0d8803d0f9e) (w 0x543c2818f0056 0x13c400780070f8a 0x5400480190d8a 0x5e009800d001e)))))) (q (q (q (q (q (w 0x1acc0c7898b0d3d 0x5c009800d0076 0xf401286c08033 0x5c00480190d5e) (w 0x2a044c64019801e 0x19140f088131142 0xdb4215849d139e 0x1b0429680691082)) (q (w 0xec00c8be305ca 0x1acc006818f002a 0x1afc009800f002e 0x116c61f4017802e) (w 0x10ac4f5812f0b86 0x63c1d2884103b2 0x42442840198a5a 0xddc3d6803d0fae))) (q (q (w 0x1f9c3ca80dd011a 0x2142012c0070fc2 0x2594034836d0092 0x243f980250fea) (w 0x1f2c009800f002a 0x5c632800d002e 0x5c35e800f002a 0x2d0404b801e8027)) (q (w 0x644342401782a6 0x1dbc0898ccf0b26 0x3400b8b5b007a 0x2d0404b853b0012) (w 0xc8a00bc01302a6 0x21fc34380e90d42 0x1dfc34d401f8a76 0x10ac00c804f0fb6)))) (q (q (q (w 0x3a462a850909b6 0x4dc1dc83c106da 0x7c20b819f16b6 0x30400b818f19c2) (w 0x25c29d8007074e 0x4c0a9800d1682 0x270460a40178012 0x333c5ad85930d2e)) (q (w 0x7c3eb84170226 0x3400b8ce10eee 0x240038b41012e 0x5e00981530a76) (w 0x1a7c65e80190d81 0x7c35a8ccf0cde 0x25c35e86a919c2 0xe9c0608b41001a))) (q (q (w 0x4c00b8153000e 0x4e004800f002a 0x1ef200bc0b70ded 0x5b200cc00f193e) (w 0x63c0228a590cd2 0x1e0400987a10ed6 0x1ed200fc00f0f72 0x3c00f807f007a)) (q (w 0x7e00984f50012 0x9600380370f4d 0x18542a286eb0545 0x178c2f085770c9e) (w 0xb9402d894d0bca 0xde64d802b8472 0x170414385710521 0x27ac03a805d0376))))) (q (q (q (q (w 0x1ea43be80370ed2 0x7c00980250056 0x18441514025801a 0xf43e8402b8ade) (w 0xde00380790e22 0xac0a2803d0edd 0x3400f80250eca 0xae3b980090026)) (q (w 0x8c4151801d0dd5 0x204c40b857110c2 0x16f42df85c10b8a 0xdc01589eb00ba) (w 0x4c004801f004a 0x10cc61b401d801a 0x302c016838f05c2 0x198c3248671068e))) (q (q (w 0x63c38880770052 0x1f1c3c280dd0eda 0x7e3d180070f8a 0x10cc2ae88130459) (w 0x30dc2f285db08be 0x192411c8a2f005e 0x96388818f0052 0x4fc66a822f1741)) (q (w 0x17fc2cd85e10c5e 0x1fe4215848d0c06 0x1b426f830b09f2 0x18043fc402b831e) (w 0x13ec14684bd0c62 0xb6c170802b0c0a 0xa43e18663004a 0x7c3b6818f0e22)))) (q (q (q (w 0x1e1406e87a30472 0x7e00387c50f8e 0x1db4388803d0f85 0x7400787b3003e) (w 0x760048013001a 0x7e1b082df11e1 0x1f843d6880d0df9 0x9600787bd000e)) (q (w 0x18ac1488a13050d 0x514014c56f0c22 0x1f5c08980db06c2 0x9400c81bb007a) (w 0x1e543f387bd0f96 0x3c006801d0fc2 0x660098009000e 0x10c358401d8d52))) (q (q (w 0x64359801d001e 0xf435a4025801a 0x9400e87110057 0x640098009001a) (w 0x1ce200cc0190d7a 0x26e437b401d801e 0xb141c586e8804b 0x1184342402d80f2)) (q (w 0x1dec29a81230dd2 0x1e40368239005a 0x24007876b0ed2 0x1bc2016c00d0032) (w 0x32bc2d6403782ae 0x170c03588ff0c96 0x1a34174803f0b82 0xdc3e085350246))))))) (q (q (q (q (q (q (w 0x1e043dc87b70f42 0x1c00c8009001e 0x34009802d031e 0x1e9c03b86f6806f) (w 0xdc006802d000e 0xb5c5ac802e8087 0x1174162836d0776 0x1dc0bb82ed0e02)) (q (w 0x48c33d402f8e22 0x1dc0bb802f0a6a 0x1160ab86ee805f 0x71c15884330699) (w 0x30ac2708a0714fe 0xc942a588fb1896 0x4440d580970136 0x271409f81bf0216))) (q (q (w 0x170440b88ff0ae2 0x1a2c45f803f0b7e 0x75409182610dde 0xe402287b10a6a) (w 0x1df43d28931008e 0xdc021802f0f52 0x374016818f0e22 0x241a283a70026)) (q (w 0x382016c00d0032 0x20433c402f902e 0x8dc36085350246 0x1aa40c788830d56) (w 0xec3578239000e 0x3c006802d0d62 0xb600480190026 0x17341b681330ef5)))) (q (q (q (w 0x64434280f50fbe 0x44c21186270b36 0xf400980790ede 0x2400c802d001a) (w 0x1c440ab86f4806f 0x87c047812a8073 0x1d3c04b80e70d1e 0xb041278b5b026e)) (q (w 0x1f6c29a81d502be 0xdc38887d10072 0x4c003800d007a 0x2400c802d0202) (w 0xdc092802a806f 0xae0048013005a 0x2dc4ab8b3f1015 0x1bc29a86fd005b))) (q (q (w 0x1ddc00686bd00da 0x64009864d0f5a 0xac3de80070fc2 0x47c3bb4037801e) (w 0x1a5c05b81be8073 0x93c09186fd012e 0x1af401c87f50a6a 0xf43eb81450ade)) (q (w 0xac3de8037001a 0x4c004800f0032 0x6c00786828013 0x9140be81fc8027) (w 0x31c44985c506c2 0x344085856f0aea 0x660368cd11916 0xd841ad804d0de1))))) (q (q (q (q (w 0x1b408187810f72 0x1f0429988d50f42 0x7400d80090026 0x245a015c00f002a) (w 0x258437880b116a2 0x26c081802b018e 0x1e8403680210032 0x4c3e0853311aa)) (q (w 0x1ee43c080090916 0x3c00a801b003a 0x16fc38186f08027 0x136420787b5028a) (w 0x1ecc29f801d0036 0x5600780090026 0x634346830700f9 0x3c004853f01fa))) (q (q (w 0x6449c86d08033 0x44c03680150f82 0x6c26c840f0f6a 0x2400987b30a7e) (w 0x14fc13a801d001e 0x3c00480130f66 0x8e408680348027 0x7f421380f2802b)) (q (w 0x180c30085c70cea 0x26c52f89b50666 0x6ec26e80410146 0x52c0f2897106c2) (w 0x5ac3ed401986ee 0x17c031401b8f62 0x23044b084b90ada 0x14200eca4508a2)))) (q (q (q (w 0x72015c0a1020a 0x1f741bb84f5002e 0x1c009800d0f1a 0x153c11d82bc802f) (w 0x2524059801d850e 0xd841ad80210066 0x291400b87e30096 0x1e34285800d06ee)) (q (w 0x1e400980070fba 0x9601287e2802f 0x14fc26c840f00a6 0x1b403c80170f8a) (w 0x340098009000e 0x1dc40b18024802f 0x2400380170f4e 0x76405440178026))) (q (q (w 0x2422185390a12 0x1b447186e8804b 0x5c00680130472 0xae015808c8067) (w 0x8042a9881519a9 0x107c6758a20806b 0x540154037883a 0x561bb8035006e)) (q (w 0x335415e82950bad 0x15cc2ba85e10b8a 0x8e40368957019e 0x298a015c3870702) (w 0x284601802101da 0x2214004403580da 0x1b411c88e30dea 0xde009800d002e)))))) (q (q (q (q (q (w 0x335435d81c10129 0x179430186330a96 0x2edc09681290146 0xdc08988ef19a2) (w 0x4c11c800d00da 0x16fa01bc033002e 0x2e40ed8035005e 0xe1c01580d70166)) (q (w 0xd2015c0150702 0x291440580eb0166 0x5411c806d0056 0x24245803709e2) (w 0x3400b8033002a 0x24343c4402b8026 0x13642ee840f100a 0x81c3c28cd50a7e))) (q (q (w 0x3400980090402 0x20b45df87d2805f 0x54017802b0f8e 0x3400482390066) (w 0x33a00ac0170026 0xae0898bb7015e 0x201443082b70051 0x21c06140298c4a)) (q (w 0x15c01580b9174e 0xf4c108801104ba 0x1c007881d0052 0x44c20a87650ee6) (w 0x5ac3b783c5001a 0x58c3bc84dd002e 0x235429f876d06ee 0x2424580150ed2)))) (q (q (q (w 0x8405a40118026 0xddc2288099020a 0x1e9401286ce8053 0x72015c00902c6) (w 0x2cc05c83611292 0x644b881bb0042 0x333c144401986ee 0xac0898109176e)) (q (w 0xa41bb8015002e 0x76009800d0022 0x6400e81190dfd 0x5c00680090916) (w 0x660088013002a 0x5ac2fd8b1f0f11 0x280200ec77d0aa6 0x28840b1866f102e))) (q (q (w 0xddc00e80190f52 0x2400a8013001a 0x16fc38186ee8033 0x339c20787a5028a) (w 0x54006800902c6 0x7d200ec0190022 0x32c1b380b3135e 0xa014cc850142)) (q (w 0x2c6c0fe81db030a 0x38433485c70aba 0x321414882870052 0x841c0838701ae) (w 0x103c59a87a28007 0xed43e1402982d6 0x153a014c0290f4a 0x4b45f5860319d2))))) (q (q (q (q (w 0x840018bb714ae 0x9b4089801309ba 0xa41e2800d0022 0x137400b8009002a) (w 0xe00c801d09e2 0x463be83b50f09 0xa4008851b0005 0x5400c801d09e2)) (q (w 0x303a001c00d0012 0x172c2e8859f0616 0x204c2f08b9d06a6 0x15b42b982df05b2) (w 0x334401080d111c2 0x4611c806d0142 0x4c00688ab00f1 0x1db449f876e802b))) (q (q (w 0x2dc1a740178ef6 0x13640ce84f10dd2 0x5c3bd876d0a66 0x1b43b2801500f2) (w 0x3400980090916 0x2c4c3bd40158006 0xc00480150ed2 0x20ac05e87e2802b)) (q (w 0x15b436b8813004a 0x2dc1bc8a1908a2 0x3400987d10dee 0x1c3ee878d002a) (w 0x164c1208a4c802f 0x321461081fd0a9e 0x1f8c0a180210496 0x2e345db86d7017e)))) (q (q (q (w 0x1f743f280170226 0x4c00480070f1a 0x54006806d0006 0x1b4062880a802f) (w 0x252400f82868033 0x1fdc08680210032 0x41c00886e1004a 0x1b400187ef0fb6)) (q (w 0x5c11c800d002a 0x1be4008401d8026 0x4c0068017101a 0x1b0c01286fe8023) (w 0x1f6405f86d4804b 0xa1a012c009004a 0x177400f88171402 0x41c4a485d106a6))) (q (q (w 0x13d408680190042 0x44012401980da 0x5c11c8019101a 0x74009800d002a) (w 0x1d0c5f984288023 0x2aba00cc59b0aba 0x642f28633022a 0x4a405185510c86)) (q (w 0x20b46688bb7024e 0x4408983c511de 0x1b400180090916 0x5c11c800d002a) (w 0x5c40686eb0026 0x2862008c00d0026 0x1f4437b81450ade 0x1c3f287c5127e)))))))) (q (q (q (q (q (w 0x3400180130012 0x2efc3e740178022 0x24fc37a40198fb6 0x2400180190de6) (w 0x5cc1f640198022 0x1784305827b0982 0x26c40988a10e56 0x15b42b983890706)) (q (w 0x2dc50c880b019a 0x34036848b0032 0xc00980170472 0xb438040198012) (w 0x3ea00ec7cf0a7e 0x3f40c6867b05da 0x1b400a86f30d86 0x7e0048533001a))) (q (q (w 0xd3c1b6817909e1 0x14cc00f80b71016 0x122c00c8b8d003a 0x4403680030012) (w 0x4c00b8239001a 0x460088017005e 0x1c3f28b130f4d 0x17ec0458700802f)) (q (w 0x58c3fb81450ade 0x343f787b10036 0x240018011002e 0xdbc0dd40198026) (w 0x3bc51580d28037 0x180c15c85c70b06 0xa1c2bc880f136a 0x32941b0800514be)))) (q (q (q (w 0x10456e80210036 0x337c36780bf0f5e 0x9841bc84510486 0x23543d4877d0dde) (w 0xc0088017001a 0x6429980150026 0xed43d840058012 0x334c62340158f9e)) (q (w 0x6e434540178142 0x1b3c0a2856f1286 0x1e8c3778261002e 0xa400a853311aa) (w 0xc008800d0026 0x23ea001c0050012 0xc3544005943e 0x4e00186c08023))) (q (q (w 0x1ada00ac0030045 0x200bc0070006 0x13141b087f910a6 0x1a7c1bc80bd0306) (w 0x245b780018d7e 0x3c35882390d56 0x2aca00cc0030d72 0x23042ff83630c5e)) (q (w 0x8e419980310112 0x54431180048037 0x16ac2d881e3030a 0x1aac214855513a2) (w 0x44c00780030d62 0x6642b24005878a 0x140d08ba50016 0xdb434f801b0176))))) (q (q (q (q (w 0x2fc29581790d3a 0x14cc28586ab0916 0x1ae400786b10012 0x6435a80070792) (w 0x1aac35c80010006 0x3c00186b10472 0x5c0068011002a 0x5458986ae8003)) (q (w 0x600180010012 0x1ad40a285bf0c3d 0x4c00484a90006 0xc35984f10d52) (w 0x51433781de800b 0x1b0426c840f0d6a 0x14fc354800f0d62 0x3400280030012))) (q (q (w 0x1600180010d66 0x244ae81450d69 0x844132400b8006 0xc24185831d1566) (w 0xdb40bf87f90526 0x122c29b83b901b2 0xc1c07a83c50a16 0x17ec3158b530cf2)) (q (w 0x1aac00585930bba 0xf2429f800f0d62 0x244ae86b50226 0x1e00180070d6e) (w 0x31cc163821702fd 0x2429f86a9000e 0x1acc00680050006 0x1aba002c0030002)))) (w 0x1acc29f800511aa 0x9c00480030002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h52 h58 h59 h64 h79 h91 h92 h106 h108 h110 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507254 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z3722⟩,⟨Z365,(R Z1870 u108 108),Z2852,(R Z3900 u84 84)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2054,Z3186,(R Z3980 u79 79)⟩,⟨Z1190,Z2394,Z3460,Z4083⟩⟩,⟨⟨(R u1 Z41 1),Z1750,(R u37 (R u21 Z2720 21) 37),Z3778⟩,⟨Z471,(R u37 Z1913 37),Z2887,(R Z3920 u76 76)⟩,⟨(R Z932 u84 84),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3253,Z4007⟩,⟨Z1235,(R Z2431 u79 79),Z3521,Z4104⟩⟩,⟨⟨(R u1 Z99 1),Z1783,Z2778,Z3824⟩,⟨(R Z538 u27 27),(R u37 Z1972 37),(R u57 Z2926 57),(R Z3939 u76 76)⟩,⟨(R u21 Z1052 21),(R (R Z2220 u108 108) u123 123),(R Z3314 u96 96),(R Z4028 u84 84)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z2487 u108 108) u110 110),Z3616,Z4132⟩⟩,⟨⟨Z155,Z1819,Z2813,Z3875⟩,⟨(R (R Z694 u16 16) u30 30),Z2023,(R u57 Z3112 57),Z3960⟩,⟨(R u21 Z1086 21),Z2343,Z3351,(R Z4048 u90 90)⟩,⟨Z1553,(R Z2592 u122 122),Z3656,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1692 65) 101),(R u124 Z2678 124),Z3749⟩,⟨(R u1 Z408 1),(R u101 Z1889 101),Z2858,Z3905⟩,⟨Z883,Z2064,(R (R Z3210 u110 110) u122 122),(R Z3984 u90 90)⟩,⟨Z1196,Z2400,Z3500,Z4087⟩⟩,⟨⟨(R u1 Z45 1),Z1754,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨(R u106 Z492 106),(R u101 Z1937 101),Z2898,(R (R Z3925 u76 76) u96 96)⟩,⟨Z946,Z2183,(R Z3262 u123 123),Z4014⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2437,Z3545,Z4108⟩⟩,⟨⟨(R u65 Z116 65),Z1796,Z2793,Z3828⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1986 101),(R u121 Z2939 121),(R Z3944 u90 90)⟩,⟨(R u85 Z1062 85),(R u37 Z2281 37),Z3321,(R Z4033 u84 84)⟩,⟨(R u85 Z1475 85),Z2537,Z3620,Z4136⟩⟩,⟨⟨Z159,(R (R Z1842 u44 44) u52 52),Z2824,Z3879⟩,⟨Z709,Z2030,(R u121 Z3137 121),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u85 Z1109 85),(R Z2351 u42 42),Z3424,(R Z4067 u96 96)⟩,⟨Z1562,(R (R Z2615 u52 52) u59 59),Z3663,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1712,Z2685,Z3759⟩,⟨(R u65 Z440 65),(R u101 (R Z1904 u69 69) 101),Z2869,Z3911⟩,⟨Z897,(R u121 (R u106 Z2096 106) 121),(R (R Z3233 u59 59) u64 64),Z3992⟩,⟨Z1201,Z2409,Z3508,Z4092⟩⟩,⟨⟨(R u65 Z68 65),Z1761,Z2766,Z3791⟩,⟨Z513,Z1958,Z2906,(R Z3930 u76 76)⟩,⟨(R u91 Z982 91),(R (R Z2194 u44 44) u59 59),Z3293,(R (R Z4019 u84 84) u96 96)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3568,Z4113⟩⟩,⟨⟨(R u65 Z128 65),Z1800,Z2797,Z3832⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1997 101),(R u121 Z2943 121),Z3951⟩,⟨(R u85 Z1068 85),(R u37 Z2291 37),Z3327,(R Z4038 u90 90)⟩,⟨(R u85 Z1490 85),(R (R Z2563 u52 52) u58 58),Z3641,Z4141⟩⟩,⟨⟨Z164,Z1848,Z2837,Z3883⟩,⟨(R Z747 u16 16),Z2044,(R u121 Z3150 121),(R Z3971 u79 79)⟩,⟨(R u21 Z1131 21),Z2385,Z3434,(R Z4072 u96 96)⟩,⟨(R u91 Z1597 91),Z2626,Z3670,Z4161⟩⟩⟩,⟨⟨⟨Z35,(R Z1734 u42 42),Z2700,Z3763⟩,⟨Z460,(R u37 Z1908 37),(R Z2883 u64 64),Z3916⟩,⟨Z903,(R u121 Z2109 121),Z3240,Z4000⟩,⟨Z1218,Z2416,Z3514,Z4099⟩⟩,⟨⟨Z88,Z1773,Z2771,Z3817⟩,⟨Z521,(R u37 Z1962 37),Z2910,(R Z3934 u76 76)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2209,(R u124 Z3301 124),(R Z4024 u84 84)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R (R Z2482 u108 108) u110 110),Z3610,Z4127⟩⟩,⟨⟨Z146,Z1813,Z2803,Z3866⟩,⟨(R (R Z665 u69 69) u79 79),Z2016,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z3955⟩,⟨(R u21 Z1077 21),(R Z2325 u110 110),Z3335,(R Z4043 u90 90)⟩,⟨Z1546,Z2583,Z3651,Z4146⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z1865 u108 108),Z2841,(R Z3895 u76 76)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2049,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3975 u79 79)⟩,⟨(R u85 Z1170 85),Z2389,Z3446,(R Z4077 u96 96)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z2641 u123 123),Z3716,(R (R (R Z1630 u16 16) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 (R u1 Z1672 1) 37),Z2674,Z3724⟩,⟨Z401,(R u37 Z1878 37),Z2853,(R Z3901 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2055,(R (R Z3205 u110 110) u122 122),(R Z3981 u84 84)⟩,⟨Z1191,Z2395,Z3467,Z4084⟩⟩,⟨⟨(R u1 Z42 1),Z1751,(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨Z473,(R u37 Z1915 37),Z2893,(R Z3921 u76 76)⟩,⟨(R (R Z933 u84 84) u90 90),(R (R (R u106 Z2168 106) u110 110) u122 122),(R Z3258 u123 123),Z4008⟩,⟨(R u57 Z1242 57),(R Z2432 u79 79),Z3522,Z4105⟩⟩,⟨⟨(R u1 Z102 1),Z1785,Z2790,Z3825⟩,⟨(R u91 Z554 91),(R u37 Z1974 37),(R u57 Z2927 57),(R Z3940 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2221 u108 108) u123 123),Z3317,(R Z4029 u84 84)⟩,⟨Z1447,Z2488,Z3617,Z4133⟩⟩,⟨⟨Z156,Z1831,Z2814,Z3876⟩,⟨(R (R Z697 u16 16) u30 30),Z2025,(R u57 Z3117 57),(R Z3962 u79 79)⟩,⟨(R u85 Z1104 85),Z2344,Z3372,(R Z4049 u90 90)⟩,⟨Z1556,(R Z2593 u122 122),Z3658,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1698 65) 101),Z2679,Z3752⟩,⟨(R u1 Z417 1),(R u101 Z1891 101),Z2859,Z3906⟩,⟨Z894,(R u57 Z2076 57),Z3211,(R Z3987 u96 96)⟩,⟨Z1197,Z2401,Z3501,Z4088⟩⟩,⟨⟨(R u65 Z63 65),(R u106 Z1755 106),Z2753,Z3786⟩,⟨(R u106 Z503 106),(R u101 Z1938 101),Z2899,(R Z3926 u76 76)⟩,⟨(R Z957 u27 27),Z2188,(R Z3263 u123 123),Z4015⟩,⟨Z1296,(R (R Z2456 u44 44) u64 64),Z3563,Z4109⟩⟩,⟨⟨(R u65 Z117 65),Z1797,Z2794,Z3829⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1987 101),(R u121 Z2940 121),(R Z3946 u96 96)⟩,⟨(R u85 Z1064 85),(R u37 Z2284 37),Z3322,(R (R Z4035 u90 90) u96 96)⟩,⟨(R u85 Z1478 85),Z2541,Z3632,Z4137⟩⟩,⟨⟨Z160,(R (R Z1843 u44 44) u52 52),Z2829,Z3880⟩,⟨(R Z722 u110 110),Z2034,(R u121 Z3138 121),(R Z3967 u79 79)⟩,⟨(R u85 Z1111 85),(R Z2354 u42 42),Z3427,(R Z4069 u96 96)⟩,⟨Z1563,(R (R Z2616 u52 52) u59 59),Z3665,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1724,(R u124 Z2687 124),Z3760⟩,⟨(R u65 Z441 65),Z1905,Z2875,Z3912⟩,⟨Z898,(R u121 (R u106 Z2100 106) 121),(R (R Z3234 u59 59) u64 64),Z3993⟩,⟨Z1202,Z2411,Z3509,Z4093⟩⟩,⟨⟨(R u65 Z69 65),Z1765,Z2767,Z3792⟩,⟨Z516,(R u37 Z1959 37),Z2907,(R Z3931 u76 76)⟩,⟨Z990,(R (R Z2195 u44 44) u59 59),(R u124 Z3295 124),(R Z4020 u84 84)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3569,Z4124⟩⟩,⟨⟨(R u65 Z129 65),Z1801,Z2798,Z3833⟩,⟨(R Z643 u5 5),(R u101 Z1998 101),(R u121 Z2944 121),Z3952⟩,⟨(R u85 Z1069 85),(R u101 Z2313 101),Z3328,(R Z4040 u90 90)⟩,⟨(R u85 Z1493 85),(R (R Z2565 u52 52) u58 58),Z3644,Z4142⟩⟩,⟨⟨Z174,Z1850,Z2838,Z3884⟩,⟨(R Z748 u16 16),Z2045,Z3155,(R Z3972 u79 79)⟩,⟨(R u21 Z1142 21),Z2386,Z3436,(R Z4073 u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z2630,Z3680,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1736 u42 42),(R u37 (R u21 Z2710 21) 37),Z3764⟩,⟨Z462,(R u37 Z1909 37),(R (R Z2884 u52 52) u64 64),Z3917⟩,⟨Z904,(R u106 Z2152 106),Z3245,Z4001⟩,⟨Z1224,Z2420,Z3515,Z4100⟩⟩,⟨⟨(R u1 Z90 1),Z1774,Z2773,Z3820⟩,⟨Z525,(R u37 Z1969 37),(R u57 Z2923 57),(R Z3935 u76 76)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2211,(R u124 Z3302 124),(R Z4025 u84 84)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R (R Z2483 u108 108) u110 110),Z3613,Z4128⟩⟩,⟨⟨Z149,Z1814,Z2806,Z3868⟩,⟨(R (R Z670 u69 69) u79 79),Z2017,Z3105,Z3956⟩,⟨(R u21 Z1079 21),Z2332,Z3337,(R Z4044 u90 90)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z2588 u122 122),Z3652,Z4147⟩⟩,⟨⟨(R Z270 u5 5),(R Z1866 u108 108),Z2849,(R Z3897 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2050,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3976 u79 79)⟩,⟨Z1182,Z2390,Z3452,(R Z4078 u96 96)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2642 u123 123),Z3718,(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1677 1) 37),(R u124 Z2675 124),Z3742⟩,⟨Z402,(R u37 Z1879 37),Z2855,(R Z3903 u96 96)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2056,(R Z3206 u122 122),(R Z3982 u84 84)⟩,⟨Z1193,Z2398,Z3491,Z4085⟩⟩,⟨⟨(R u1 Z43 1),(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101),Z3782⟩,⟨Z476,(R u101 Z1932 101),Z2896,(R (R Z3922 u76 76) u84 84)⟩,⟨Z936,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R Z3259 u123 123),Z4009⟩,⟨(R u57 Z1245 57),(R Z2433 u79 79),Z3524,Z4106⟩⟩,⟨⟨(R u1 Z103 1),Z1787,Z2791,Z3826⟩,⟨(R u91 Z558 91),Z1983,(R u57 Z2928 57),Z3941⟩,⟨(R u85 Z1060 85),Z2276,Z3318,(R Z4030 u84 84)⟩,⟨(R u21 Z1461 21),(R u57 Z2490 57),Z3618,Z4134⟩⟩,⟨⟨Z157,(R (R Z1839 u44 44) u52 52),Z2815,Z3877⟩,⟨Z698,Z2028,(R u57 Z3118 57),(R (R Z3963 u79 79) u84 84)⟩,⟨(R u85 Z1107 85),Z2345,Z3380,(R Z4065 u96 96)⟩,⟨Z1557,Z2594,Z3660,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1703 65) 101),(R u124 Z2681 124),Z3756⟩,⟨(R u65 Z434 65),(R u101 Z1895 101),Z2862,Z3908⟩,⟨Z895,(R u57 Z2080 57),Z3231,(R Z3988 u96 96)⟩,⟨Z1199,Z2402,Z3505,Z4089⟩⟩,⟨⟨(R u65 Z64 65),(R u106 Z1756 106),Z2764,Z3787⟩,⟨(R (R Z506 u76 76) u90 90),(R u101 Z1941 101),Z2903,(R Z3927 u76 76)⟩,⟨(R Z962 u27 27),(R (R Z2191 u44 44) u59 59),(R u124 Z3291 124),Z4016⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3564,Z4110⟩⟩,⟨⟨(R u65 Z118 65),Z1798,Z2795,Z3830⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1995 101),(R u121 Z2941 121),Z3947⟩,⟨(R u85 Z1065 85),(R u37 Z2285 37),Z3323,(R Z4036 u90 90)⟩,⟨(R u85 Z1481 85),Z2560,Z3635,Z4139⟩⟩,⟨⟨Z161,(R (R Z1844 u44 44) u52 52),Z2830,Z3881⟩,⟨Z743,Z2042,(R u121 Z3143 121),(R Z3968 u79 79)⟩,⟨Z1128,Z2382,Z3432,(R Z4070 u96 96)⟩,⟨(R Z1579 u27 27),(R (R Z2618 u52 52) u59 59),Z3666,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1725,(R u124 Z2690 124),Z3761⟩,⟨Z455,(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64),Z3913⟩,⟨Z899,(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64),Z3994⟩,⟨Z1205,Z2413,Z3510,Z4095⟩⟩,⟨⟨(R u65 Z70 65),Z1770,Z2768,Z3810⟩,⟨Z517,(R u37 Z1960 37),Z2908,(R Z3932 u76 76)⟩,⟨Z992,(R Z2196 u59 59),(R u124 Z3296 124),(R Z4021 u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2470,Z3570,Z4125⟩⟩,⟨⟨(R u65 Z130 65),Z1808,Z2799,Z3854⟩,⟨(R Z644 u5 5),(R u101 Z1999 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3953⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2316 101),Z3331,(R Z4041 u90 90)⟩,⟨Z1496,(R (R Z2567 u52 52) u58 58),Z3645,Z4143⟩⟩,⟨⟨Z180,Z1854,Z2839,Z3885⟩,⟨Z818,Z2046,Z3158,(R Z3973 u79 79)⟩,⟨(R u21 Z1144 21),Z2387,Z3437,(R Z4074 u96 96)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z2636,Z3689,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨Z465,(R u37 Z1910 37),(R (R Z2885 u52 52) u64 64),(R Z3918 u76 76)⟩,⟨Z906,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3246,Z4002⟩,⟨(R (R Z1229 u84 84) u96 96),Z2425,Z3517,Z4101⟩⟩,⟨⟨(R u1 Z91 1),Z1775,Z2776,Z3821⟩,⟨Z530,(R u37 Z1970 37),(R u57 Z2924 57),(R Z3936 u76 76)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2217 u108 108) u123 123),Z3304,(R Z4026 u84 84)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R (R Z2484 u108 108) u110 110),Z3614,Z4129⟩⟩,⟨⟨Z150,Z1817,Z2811,Z3873⟩,⟨Z671,Z2019,(R u57 Z3106 57),Z3957⟩,⟨(R u21 Z1080 21),Z2333,Z3339,(R Z4045 u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z2589 u122 122),Z3653,Z4148⟩⟩,⟨⟨(R Z295 u69 69),(R Z1868 u108 108),Z2850,Z3898⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,(R (R Z3182 u30 30) u64 64),(R Z3977 u79 79)⟩,⟨Z1187,Z2391,Z3456,Z4079⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z2644 u123 123),Z3719,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1678 1) 37),Z2676,Z3746⟩,⟨Z404,(R u37 (R Z1888 u5 5) 37),Z2856,Z3904⟩,⟨(R u85 (R u65 Z875 65) 85),Z2057,(R (R Z3207 u110 110) u122 122),(R Z3983 u90 90)⟩,⟨Z1195,Z2399,Z3495,Z4086⟩⟩,⟨⟨(R u1 Z44 1),(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),Z3783⟩,⟨(R Z484 u42 42),(R u101 Z1934 101),Z2897,(R (R Z3923 u76 76) u90 90)⟩,⟨Z943,Z2170,(R Z3260 u123 123),Z4010⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2435,Z3525,Z4107⟩⟩,⟨⟨(R u1 Z104 1),Z1788,Z2792,Z3827⟩,⟨Z567,(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u84 84)⟩,⟨(R u85 Z1061 85),(R u37 Z2278 37),Z3319,(R Z4032 u84 84)⟩,⟨(R Z1470 u30 30),(R u121 Z2516 121),Z3619,Z4135⟩⟩,⟨⟨Z158,(R Z1841 u52 52),Z2823,Z3878⟩,⟨Z708,Z2029,(R u121 Z3132 121),(R (R Z3964 u79 79) u90 90)⟩,⟨(R u85 Z1108 85),Z2349,Z3417,(R Z4066 u96 96)⟩,⟨Z1561,Z2613,Z3661,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1704 65) 101),(R u124 Z2684 124),Z3758⟩,⟨(R u65 Z437 65),(R u101 Z1898 101),Z2863,Z3910⟩,⟨Z896,(R u121 (R u106 Z2093 106) 121),(R (R Z3232 u59 59) u64 64),Z3991⟩,⟨Z1200,Z2406,Z3506,Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R u106 Z1758 106),Z2765,Z3789⟩,⟨Z512,(R Z1957 u110 110),Z2905,(R Z3928 u76 76)⟩,⟨(R u91 Z980 91),(R (R Z2193 u44 44) u59 59),Z3292,(R (R Z4017 u84 84) u90 90)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2459 u16 16) u64 64),Z3566,Z4112⟩⟩,⟨⟨(R u65 Z127 65),Z1799,Z2796,Z3831⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1996 101),(R u121 Z2942 121),Z3949⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3325,(R Z4037 u90 90)⟩,⟨(R u85 Z1488 85),(R (R Z2562 u52 52) u58 58),Z3639,Z4140⟩⟩,⟨⟨Z162,Z1845,Z2832,Z3882⟩,⟨(R Z746 u16 16),Z2043,(R u121 Z3144 121),(R Z3969 u79 79)⟩,⟨(R u21 Z1130 21),Z2383,Z3433,(R Z4071 u96 96)⟩,⟨(R u91 Z1592 91),Z2623,Z3668,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1728,(R Z2696 u84 84),Z3762⟩,⟨Z459,(R u37 Z1907 37),(R (R Z2881 u52 52) u64 64),Z3914⟩,⟨Z901,(R u121 Z2106 121),Z3239,Z3998⟩,⟨Z1206,Z2414,Z3512,Z4096⟩⟩,⟨⟨(R u65 Z71 65),Z1771,Z2770,Z3816⟩,⟨Z519,(R u37 Z1961 37),Z2909,(R Z3933 u76 76)⟩,⟨(R Z1010 u28 28),Z2207,Z3298,(R Z4022 u84 84)⟩,⟨(R u92 (R u91 Z1368 91) 92),Z2471,Z3591,Z4126⟩⟩,⟨⟨Z141,Z1811,Z2802,Z3861⟩,⟨Z651,Z2011,(R u124 (R u92 Z3096 92) 124),Z3954⟩,⟨Z1076,(R u101 Z2320 101),Z3333,(R Z4042 u90 90)⟩,⟨Z1536,Z2579,Z3649,Z4144⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1856,Z2840,Z3886⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2048,(R (R Z3179 u58 58) u64 64),(R Z3974 u79 79)⟩,⟨(R u85 Z1168 85),Z2388,Z3439,(R Z4075 u96 96)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2639,Z3696,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u106 Z1749 106),(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨Z470,(R u37 Z1911 37),Z2886,(R (R Z3919 u76 76) u79 79)⟩,⟨(R (R Z930 u84 84) u90 90),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3247,Z4004⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z2430 u79 79),Z3519,Z4102⟩⟩,⟨⟨(R u1 Z92 1),Z1782,Z2777,Z3823⟩,⟨(R Z533 u27 27),(R u37 Z1971 37),(R u57 Z2925 57),(R Z3938 u76 76)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2219 u108 108) u123 123),(R u124 Z3307 124),(R Z4027 u84 84)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z2486 u108 108),Z3615,Z4131⟩⟩,⟨⟨Z151,Z1818,Z2812,Z3874⟩,⟨Z678,Z2022,(R u57 Z3111 57),Z3959⟩,⟨(R u21 Z1083 21),Z2339,Z3341,(R Z4046 u90 90)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z2591 u122 122),Z3654,Z4149⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z1869 u108 108),Z2851,Z3899⟩,⟨(R u21 (R u1 Z849 1) 21),Z2052,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3979 u79 79)⟩,⟨Z1189,Z2392,Z3458,Z4080⟩,⟨Z1659,(R Z2645 u123 123),Z3721,Z1659⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
