import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2543174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644472884) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 5436465223) (lf 141304224751841)) (node (lf 756683911430455428) (lf 62125695672337) (lf 1540282755446259734) (lf 3522857)) (node (lf 99516071190661) (lf 104465886920854) (lf 53332690051153) (lf 3178845)) (node (lf 12819062927) (lf 1441187618913386528) (lf 132507191861423) (lf 16644177936))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 14966972559) (lf 3195139)) (node (lf 9731956871) (lf 106114751766673) (lf 1117015867454570648) (lf 3506485)) (node (lf 10256777044238822162438) (lf 35738222026805) (lf 1594332548849745954) (lf 3342697)) (node (lf 319523) (lf 1459208065340948484) (lf 1153054011731837104) (lf 16644243480))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 132505178595473) (lf 3522833)) (node (lf 936828446616682632) (lf 12550840499) (lf 139103322218715) (lf 3440961)) (node (lf 1253401) (lf 139101174472885) (lf 893035) (lf 3473779)) (node (lf 11342749829) (lf 1477224662940811272) (lf 17181909208) (lf 15033172003))) (node (node (node (lf 1677795335) (lf 15033417824) (lf 1677795335) (lf 1677795335)) (lf 11745419407) (lf 14564352197) (lf 3211553)) (node (lf 12013756563) (lf 103366241173668) (lf 69825498701915) (lf 3244363)) (node (lf 1532059) (lf 69823216672815) (lf 16175177901) (lf 3441023)) (node (lf 12282355879) (lf 7315529805) (lf 1711436585126035516) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 385069) (lf 5302181903) (lf 141304224555201)) (node (lf 1155085) (lf 62126769446929) (lf 999917878962176150) (lf 3260715)) (node (lf 1220741) (lf 4228341787) (lf 1585320401457348688) (lf 3342685)) (node (lf 122058542629014) (lf 1153027620231151792) (lf 62129856946225) (lf 10939990040))) (node (node (node (lf 10000343173) (lf 16644571200) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 6510223439) (lf 3260675)) (node (lf 13892722831) (lf 132504104607913) (lf 6376087579) (lf 3424567)) (node (lf 12282175639) (lf 68723839311925) (lf 1605796) (lf 3244399)) (node (lf 1368227) (lf 1630279) (lf 1007699) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 132506252353681) (lf 3277077)) (node (lf 936845489248239752) (lf 12550824083) (lf 16980353243) (lf 3547567)) (node (lf 1261025489527685140) (lf 12685058221) (lf 1941739) (lf 3187075)) (node (lf 6641602578041397330052) (lf 647245) (lf 8389615675) (lf 16107044899))) (node (node (node (lf 2751537157) (lf 2031851) (lf 2751537157) (lf 2751537157)) (lf 16040452239) (lf 120960776290500) (lf 3178789)) (node (lf 29138736029701) (lf 103366241058964) (lf 69825364451415) (lf 3457357)) (node (lf 14698373275) (lf 12953575611) (lf 16980484269) (lf 83572547584016)) (node (lf 1384489) (lf 100344827939109294114897932) (lf 141304224653501) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 15772074038) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 14027448519) (lf 141303419248833)) (node (lf 112709673787525) (lf 97318524493969) (lf 15101272279) (lf 3178801)) (node (lf 30238247673875) (lf 12685107355) (lf 141302345490649) (lf 3408225)) (node (lf 35736342700049) (lf 581699) (lf 13577312605488510992464) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 7583965261) (lf 3416479)) (node (lf 927837190414786694) (lf 8855234388183685070992) (lf 14967070875) (lf 3391803)) (node (lf 12282159251) (lf 106115557187765) (lf 1949894) (lf 3375473)) (node (lf 29139809902597) (lf 118211393151111) (lf 2056403) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 16644751446) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 6107619411) (lf 3408153)) (node (lf 5570224147) (lf 33538661720085) (lf 15101305037) (lf 3375433)) (node (lf 84122707067016) (lf 9298023808194401697964) (lf 68727060930637) (lf 3416479)) (node (lf 10846892702916925472774) (lf 1794253) (lf 16980598971) (lf 16912449571))) (node (node (node (lf 2751668233) (lf 1925246) (lf 2751668233) (lf 2751668233)) (lf 62125695688745) (lf 120960776175764) (lf 3227943)) (node (lf 99516071190675) (lf 1396149973036711958) (lf 15101321435) (lf 3408215)) (node (lf 103364428988556) (lf 12819325111) (lf 1957999) (lf 98965710602256)) (node (lf 10920940892388331929636) (lf 14027432077) (lf 1139548160517701820) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 12214845494) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14966972615) (lf 1157563658807279808)) (node (lf 13758472325) (lf 132503030849681) (lf 136903762043033) (lf 3375413)) (node (lf 47832447000599) (lf 12550824091) (lf 1153045214564942040) (lf 3514795)) (node (lf 1297071879269580816) (lf 1630403) (lf 13577312604388730732592) (lf 123155503644696))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 7583965201) (lf 3383707)) (node (lf 82209907429036952849055752) (lf 3557187603) (lf 68725987057741) (lf 3326271)) (node (lf 14429642887) (lf 139100906021045) (lf 15973531814) (lf 3482023)) (node (lf 95119098552453) (lf 7047012361) (lf 17181909208) (lf 1597475))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1728659) (lf 3522841)) (node (lf 14161191059) (lf 11363464594523139899412) (lf 2072797) (lf 3490121)) (node (lf 155035032051730) (lf 35738356211759) (lf 13429734148749316948012) (lf 3539325)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 68726792364093) (lf 98967321215016))) (node (node (node (lf 84122371432581) (lf 16913465468) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 52232641372183) (lf 3408169)) (node (lf 12147925139) (lf 105015642742935) (lf 14967070935) (lf 3539287)) (node (lf 990895282450497676) (lf 35738356260897) (lf 13503521126143666798638) (lf 117657408552976)) (node (lf 97318121824421) (lf 14832738445) (lf 1720444884832075838) (lf 117659824472116))))) (node (node (node (node (node (lf 548869) (lf 138550545711156) (lf 548869) (lf 548869)) (lf 92919873962120) (lf 7449747535) (lf 141304224751809)) (node (lf 756688309476966532) (lf 35737416572945) (lf 122610110881991) (lf 3162411)) (node (lf 10268876933) (lf 855784546461073558) (lf 53332690051105) (lf 3244381)) (node (lf 14966841499) (lf 141300197744817) (lf 16040714415) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 12885778496) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 16040714383) (lf 3219847)) (node (lf 96216999387271) (lf 132504104607917) (lf 1794139) (lf 3522869)) (node (lf 10268893331) (lf 68723839311931) (lf 15906414757) (lf 3178861)) (node (lf 417827) (lf 1679557) (lf 1085498367919390896) (lf 138548666662936))) (node (node (node (lf 1543626759) (lf 16913031292) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 132506252353741) (lf 3358995)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 15101305051) (lf 3473729)) (node (lf 18143619768341) (lf 12953559213) (lf 909419) (lf 3506547)) (node (lf 12148121765) (lf 1477237857080344584) (lf 2056315) (lf 15033720928))) (node (node (node (lf 2751537159) (lf 16107044971) (lf 2751537159) (lf 2751537159)) (lf 16040452263) (lf 14564352149) (lf 3277089)) (node (lf 7748434236364146507923) (lf 103366241173652) (lf 53332690001999) (lf 3260747)) (node (lf 1794203) (lf 11732417495893935570990) (lf 139104396091597) (lf 3473791)) (node (lf 11745419399) (lf 6241755205) (lf 141304224768237) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 483373) (lf 7449862223) (lf 141303956250849)) (node (lf 24740152582149) (lf 91880723694654925561987088) (lf 972895731106496662) (lf 3309867)) (node (lf 1482901) (lf 94905178124558541550665754) (lf 1585320401457348640) (lf 3211615)) (node (lf 122058542629006) (lf 140750441922736) (lf 62129856913457) (lf 92369177608216))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 7583965263) (lf 3293443)) (node (lf 11745222791) (lf 132503030800529) (lf 104576584825608357357961242) (lf 3473719)) (node (lf 14429659287) (lf 68723839311917) (lf 15839297700) (lf 3285391)) (node (lf 1466531) (lf 5839118407) (lf 1007667) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 1080987069898670284) (lf 3211543)) (node (lf 1204243) (lf 6863008549520194945170) (lf 15101305037) (lf 3178821)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 1958123) (lf 3219847)) (node (lf 1368103) (lf 745551) (lf 8523833435) (lf 16107462768))) (node (node (node (lf 22541666230281) (lf 16912449643) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715618958) (lf 120960776290452) (lf 3227941)) (node (lf 1243006692703223812) (lf 1499191) (lf 69825364418639) (lf 3359055)) (node (lf 12550627475) (lf 106115691372719) (lf 15906480301) (lf 9663963152)) (node (lf 26940786663461) (lf 14027432133) (lf 1153060609606910172) (lf 16644374568)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 14966989007) (lf 1157563659344281824)) (node (lf 11611021453) (lf 132503030849705) (lf 16711885015) (lf 3211569)) (node (lf 47830433718291) (lf 16845873339) (lf 141302345490641) (lf 3440993)) (node (lf 53328528744465) (lf 680003) (lf 13577312605488510992432) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 3449251)) (node (lf 44533509398537) (lf 1466419) (lf 9224371956933029675162) (lf 3178813)) (node (lf 14429642899) (lf 12953559227) (lf 1949862) (lf 3408241)) (node (lf 29140078338053) (lf 13893165191) (lf 2056371) (lf 12885426211))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 5839151123) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 1387141674136125476) (lf 16980386013) (lf 3408201)) (node (lf 118757524684948) (lf 1564735) (lf 68727060930605) (lf 3441021)) (node (lf 10846928735012479320070) (lf 1695939) (lf 16846119099) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 16644964464) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 1761367) (lf 3309863)) (node (lf 10268876947) (lf 1396146124410372118) (lf 123710025162959) (lf 3424599)) (node (lf 120956615032972) (lf 12819292335) (lf 69826572574799) (lf 100065222246416)) (node (lf 10920940888539839889416) (lf 14832738501) (lf 1153060608667254972) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 16040714439) (lf 1157561459784024256)) (node (lf 13758734477) (lf 106114751766697) (lf 16711950553) (lf 3391797)) (node (lf 47832446984211) (lf 16845856923) (lf 1153045214564942032) (lf 3539297)) (node (lf 1297089473536073744) (lf 1728707) (lf 141303419363565) (lf 10201423896))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 62128917192721) (lf 3211535)) (node (lf 114908697059469) (lf 3959873587) (lf 1567305453124927564) (lf 3350935)) (node (lf 14429905047) (lf 16980091067) (lf 15973531814) (lf 3539313)) (node (lf 11611218085) (lf 5436383241) (lf 2097401) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 14698602707) (lf 3195163)) (node (lf 10403111059) (lf 1387141674136010772) (lf 16980353229) (lf 3539273)) (node (lf 155037179535378) (lf 69823350956087) (lf 13429788191944845393964) (lf 3359103)) (node (lf 12282306727) (lf 1679437) (lf 1711436586065690716) (lf 100066832859176))) (node (node (node (lf 92918464454789) (lf 2031742) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672361) (lf 1540282755446358086) (lf 3424553)) (node (lf 10268876933) (lf 104465887019174) (lf 14967038159) (lf 3359067)) (node (lf 120958896734348) (lf 1441187619047702576) (lf 13503584176538449985582) (lf 123154966773776)) (node (lf 92919941079177) (lf 15906480269) (lf 1720444884831944766) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 12080627764) (lf 155655) (lf 155655)) (lf 96768366002312) (lf 6375989319) (lf 141304224686305)) (node (lf 756688309946753158) (lf 62126769446953) (lf 119311441649815) (lf 3195179)) (node (lf 12147957909) (lf 1531963) (lf 53332689952801) (lf 3277149)) (node (lf 104463940632718) (lf 106115624304816) (lf 1080995317913600174) (lf 9664708624))) (node (node (node (lf 4630814725) (lf 15772155968) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 8781650092566125265038) (lf 3227907)) (node (lf 113809185431687) (lf 132503030833297) (lf 6376104027) (lf 3359031)) (node (lf 100615582834835) (lf 68723570860085) (lf 1933508) (lf 3342701)) (node (lf 811043) (lf 13758931077) (lf 1153054011731607728) (lf 10201579544))) (node (node (node (lf 2617434119) (lf 1032259) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 123709085556881) (lf 3490067)) (node (lf 936845489248256140) (lf 12550856883) (lf 16980353243) (lf 3506497)) (node (lf 13745439023113) (lf 139101174472877) (lf 876643) (lf 3252619)) (node (lf 11611185285) (lf 1477237857751449608) (lf 8523849851) (lf 1925155))) (node (node (node (lf 22541666164741) (lf 16108052592) (lf 22541666164741) (lf 22541666164741)) (lf 12819226767) (lf 14832836805) (lf 3293473)) (node (lf 1220629) (lf 99517749035156) (lf 69825498701911) (lf 3293515)) (node (lf 12550627475) (lf 11732696719620923932718) (lf 139104396091565) (lf 3506559)) (node (lf 12282290311) (lf 7315497029) (lf 141304224768221) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 483375) (lf 7449731087) (lf 141303956250817)) (node (lf 9731940485) (lf 91882494582086001678942224) (lf 999917878962077846) (lf 3326251)) (node (lf 12147925125) (lf 12819341499) (lf 1585320401457250336) (lf 3318163)) (node (lf 122058542596238) (lf 140750441906352) (lf 62129856716849) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 12885934144) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 62128917192783) (lf 3326211)) (node (lf 13892706439) (lf 132504104607889) (lf 14967087323) (lf 3506487)) (node (lf 100615582834823) (lf 68723570810925) (lf 15839297700) (lf 3309935)) (node (lf 1351717) (lf 5839052807) (lf 679987) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 1080978823360118928) (lf 3277079)) (node (lf 1543675923) (lf 1482805) (lf 16980386013) (lf 3227973)) (node (lf 1261025489527685128) (lf 16980091061) (lf 2056427) (lf 3375485)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 8523833403) (lf 2031651))) (node (node (node (lf 1677860873) (lf 16913358972) (lf 1677860873) (lf 1677860873)) (lf 1450033) (lf 118761350267028) (lf 3309861)) (node (lf 1243022085866012676) (lf 34638307581975) (lf 12913288357932669026382) (lf 3457359)) (node (lf 12684845205) (lf 12953575607) (lf 139104127393965) (lf 10939924496)) (node (lf 26940786647049) (lf 14832771277) (lf 1153060609606910140) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 16644489270) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 16040730831) (lf 1157563659344281792)) (node (lf 13758505101) (lf 106114751783057) (lf 14564384921) (lf 3244337)) (node (lf 30238247673863) (lf 12819325083) (lf 141302345441489) (lf 3473761)) (node (lf 53330676293657) (lf 811075) (lf 13577312605488510795824) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 7584096337) (lf 3514795)) (node (lf 82208726765350394861289480) (lf 3691421747) (lf 1810525) (lf 3211583)) (node (lf 118209782145171) (lf 139101174472891) (lf 15973531814) (lf 3441009)) (node (lf 10773096719422698307588) (lf 14430036103) (lf 1728691) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 14362329174) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 1761491) (lf 3473689)) (node (lf 10134659219) (lf 1387141674136125460) (lf 16980353229) (lf 3424585)) (node (lf 118757524668552) (lf 35738356244535) (lf 62129722466349) (lf 3473789)) (node (lf 100617059377319) (lf 1794255) (lf 1135045110511911098) (lf 1032227))) (node (node (node (lf 92918464454791) (lf 138554572243056) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446959) (lf 52232641470535) (lf 3326247)) (node (lf 12147925139) (lf 1396149973036613654) (lf 15101321431) (lf 3473751)) (node (lf 120958896783508) (lf 864796144299327662) (lf 69826572574767) (lf 105562780467216)) (node (lf 10920940892388331929608) (lf 15906480325) (lf 69826438225983) (lf 12080144436)))) (node (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 13893165199) (lf 3162371)) (node (lf 918828891648401540) (lf 97318390276241) (lf 15101272217) (lf 3424565)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 1153045214564909264) (lf 3228003)) (node (lf 1335331) (lf 1613893) (lf 141303419363505) (lf 15771828248))) (node (node (node (lf 1543577607) (lf 2031683) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 132506252353743) (lf 3457297)) (node (lf 114910844559503) (lf 3691405331) (lf 1567320846287716428) (lf 3375425)) (node (lf 118209782145159) (lf 106115557138605) (lf 7584161833) (lf 3359091)) (node (lf 99517145063557) (lf 7046995977) (lf 17181909208) (lf 14362001443))) (node (node (node (lf 1122313) (lf 16644833376) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14430134419) (lf 3293467)) (node (lf 12013723795) (lf 103915996995749) (lf 1826911) (lf 3162443)) (node (lf 155037179789339) (lf 69823350956079) (lf 16980517101) (lf 3383707)) (node (lf 11342766215) (lf 5436448837) (lf 1711436586065690684) (lf 105564391079976))) (node (node (node (lf 92919001325701) (lf 16912466044) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605713) (lf 1540282755446358038) (lf 3457321)) (node (lf 12147957909) (lf 104465887019158) (lf 1008928926708973774) (lf 3440987)) (node (lf 10403111055) (lf 1441187619047702560) (lf 16175194319) (lf 9664552976)) (node (lf 792726454291169416) (lf 8707854109071898083468) (lf 1720444884026638398) (lf 12080472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96768365985928) (lf 7449731143) (lf 141304224686273)) (node (lf 756688309946753156) (lf 62125695639569) (lf 999917878962176198) (lf 3244331)) (node (lf 12147925125) (lf 4228358203) (lf 53332555735073) (lf 3293533)) (node (lf 122056126677134) (lf 140750441922748) (lf 1974385) (lf 10200834072))) (node (node (node (lf 9463472261) (lf 131954281152576) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 1712209) (lf 3252619)) (node (lf 11745239183) (lf 106114751733905) (lf 6241869907) (lf 3408183)) (node (lf 10268893319) (lf 35738221977645) (lf 1933476) (lf 3211631)) (node (lf 1351843) (lf 1613957) (lf 1153054011597390000) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 1597566) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 132505178579089) (lf 3178773)) (node (lf 936845489248256136) (lf 12282388627) (lf 1810651) (lf 3522881)) (node (lf 18143619751945) (lf 16980123837) (lf 1007723) (lf 3449251)) (node (lf 12148056197) (lf 1477237857751433224) (lf 8389615707) (lf 1925283))) (node (node (node (lf 1677795333) (lf 2031723) (lf 1677795333) (lf 1677795333)) (lf 16040583343) (lf 14564237461) (lf 3326241)) (node (lf 29138736029715) (lf 846776247694688404) (lf 69825498701903) (lf 3342667)) (node (lf 14698111123) (lf 106115691405495) (lf 16980484301) (lf 3539327)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 141304224653533) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 12214689846) (lf 1335431) (lf 1335431)) (lf 876591) (lf 100949364644900102929432590) (lf 141303956119745)) (node (lf 95117487743109) (lf 106114751783081) (lf 999917328870719638) (lf 3457325)) (node (lf 1237015) (lf 12685107379) (lf 1585320401323032608) (lf 3375457)) (node (lf 999903581216882830) (lf 565315) (lf 62129722499121) (lf 100065759117336))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 6510223437) (lf 3350935)) (node (lf 13892968591) (lf 8855301943827497320616) (lf 16846151899) (lf 3522871)) (node (lf 118207768879239) (lf 11658900736126696767532) (lf 16040648871) (lf 3342703)) (node (lf 29140078370853) (lf 14430101703) (lf 1666398938913718322) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 1728595) (lf 3375385)) (node (lf 1812127763) (lf 33538661834789) (lf 1843421) (lf 3342661)) (node (lf 1261025489527668744) (lf 16980091053) (lf 1941613) (lf 3391869)) (node (lf 30239321546759) (lf 1695949) (lf 16980599003) (lf 2031779))) (node (node (node (lf 2751602697) (lf 1032299) (lf 2751602697) (lf 2751602697)) (lf 35737416622121) (lf 120960373522580) (lf 3211559)) (node (lf 10268876947) (lf 1396149973036711974) (lf 123710025195735) (lf 3359063)) (node (lf 12684845197) (lf 12953575599) (lf 9298240007368015970476) (lf 92368640737296)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1153060609606779068) (lf 11275321384)))) (node (node (node (node (lf 873787397950718084) (lf 138550679928886) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 14027448463) (lf 1157563659344150720)) (node (lf 11610988677) (lf 132504104607919) (lf 136904298930391) (lf 3326257)) (node (lf 47830433718279) (lf 16845889723) (lf 1013431976714764496) (lf 3490145)) (node (lf 53330676293649) (lf 1614019) (lf 13577312605488242360368) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 876611) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 6510223377) (lf 3547567)) (node (lf 82209907429028706310520840) (lf 3959857203) (lf 68725987057755) (lf 3277119)) (node (lf 12282159239) (lf 12685107381) (lf 1622182) (lf 3457393)) (node (lf 99517413531813) (lf 963883583311200390) (lf 16778936498) (lf 548899))) (node (node (node (lf 13355901063) (lf 15033262176) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 1794259) (lf 3490073)) (node (lf 10403094675) (lf 1387137825643986964) (lf 1810637) (lf 3457353)) (node (lf 1269787) (lf 69823350956091) (lf 68726792233005) (lf 3506557)) (node (lf 11745435815) (lf 1925327) (lf 2072701) (lf 1335422))) (node (node (node (lf 92919001325703) (lf 16107159664) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 47834326425623) (lf 3375401)) (node (lf 1220755) (lf 105015642841255) (lf 15101321423) (lf 3490135)) (node (lf 120958896783500) (lf 1581121) (lf 69826438094895) (lf 13087408144)) (node (lf 10920940892388331913224) (lf 13758931085) (lf 1720444884832075870) (lf 13087703092)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 16040845519) (lf 3187075)) (node (lf 1216014783430647814) (lf 132503030833321) (lf 16711884953) (lf 3473717)) (node (lf 10256632912558071889926) (lf 1548349) (lf 1153045214430691536) (lf 3309923)) (node (lf 303139) (lf 5167947781) (lf 141303419347121) (lf 131951596797976))) (node (node (node (lf 2617319431) (lf 2031811) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 123709085573265) (lf 3490065)) (node (lf 792713258540826760) (lf 12282405043) (lf 15101305051) (lf 3408193)) (node (lf 7896026202252887867526) (lf 12953559221) (lf 197919610052648) (lf 3391859)) (node (lf 12148088997) (lf 1477237857751449668) (lf 2040024) (lf 14362632278))) (node (node (node (lf 22541666164743) (lf 138553498501216) (lf 22541666164743) (lf 22541666164743)) (lf 12819226791) (lf 14698569875) (lf 3326235)) (node (lf 14161207443) (lf 103915996881045) (lf 53332690034775) (lf 3195211)) (node (lf 1269907) (lf 69823216705591) (lf 16175177933) (lf 3408255)) (node (lf 100617059360903) (lf 6241787981) (lf 1711436586065559612) (lf 11274838056))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 1540278906820018198) (lf 3506473)) (node (lf 1253525) (lf 100617260679318) (lf 1843297) (lf 3490139)) (node (lf 12819062935) (lf 1441187619047604256) (lf 16175194287) (lf 131951059927056)) (node (lf 96768366002340) (lf 1695823) (lf 141304224751857) (lf 131953475846196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21fe08d811d000d 0x1c4a440c4d90be1 0x142c441c6530e8e 0x221e15f82fc910b) (w 0x6f608381bd05d1 0x5c2444c5c50bf5 0x17ea445c23b047a 0x1bbc240488d8b52)) (q (w 0x223e0a6864f0c72 0x1bba448c3f70139 0x225636888938eba 0x1d7435248978902) (w 0xbc444dc64f1133 0x1d3a44ec2b50292 0x2286388889f8ea2 0x73417748a38bb6))) (q (q (w 0x1a1c0da821106c2 0x189430f86270cd2 0x2c2452c0070c3a 0x15742f548a784d2) (w 0x193a455c5cf1153 0x22be23e88ad9126 0x22c62fd85ab05e1 0x18cc31a87610d5a)) (q (w 0x11f2459c6f30dee 0x3dc00b48b58b5a 0x22de234846b006a 0x22e62f585b108d5) (w 0x1d6a45dc2b505e1 0x22fe3a688bd8eba 0x176c399c89f0e65 0x180441048c18b22)))) (q (q (q (w 0x183c41548c38c06 0x882462c8c310be 0x11aa463c36906de 0x1d4435f48c9820a) (w 0x21f4301882c9197 0x233e3a586de919b 0x404f83cd0c76 0x1d7438740038006)) (q (w 0x1434469c75b11a3 0x18e439e85ae91ab 0x235e3a3869c8e7b 0x1a6246cc8cd10f5) (w 0x234437748db9132 0x237e38c871691bb 0x238e28688e18d8a 0x17da472c8cb0d35))) (q (q (w 0x23a623d88e78b52 0x17ea475c1bf0a51 0x1d7435e48ed86b6 0x196e3a5865a91df) (w 0x1af208fc64b023d 0xdfc177864b9132 0x23ce14d822091e3 0x17ca47ac75d0e61)) (q (w 0x1c3c28648f78aba 0x1a2c38686e491f3 0xb8a47dc211079a 0x3e400b48fd8586) (w 0x102420688e881f3 0x10360db82e88813 0x1a36108862f0d19 0x11ea474c45508d5))))) (q (q (q (q (w 0x76418048ff911a 0x174411041d986da 0x240e26c846a9203 0x241626384d707b1) (w 0x1a6a483c2350441 0x20fc00b49098ea2 0x754180483f8f9e 0x23be477875a9217)) (q (w 0x24360d381a90405 0xbfa487c5cb0bf5 0x173c25949118b6a 0x245626483d89227) (w 0x1d6a345c68b0421 0x77410248f591ea 0x2466446847c922f 0xe3248dc28f0409))) (q (q (w 0x192c1be491d868e 0x247e1d380168c97 0x22da46bc8d70ea5 0x235c2ef4905920a) (w 0x3e608680f89243 0x248e0d6854f0a4d 0x86c10c84af0ba9 0x22fe45f85dc895f)) (q (w 0x177c17788990e99 0x1492492c5c506b6 0x24a61f5892787de 0xd6c177492b8896) (w 0x97c12c8384925b 0xd6c32582ee925f 0x232e465874e9263 0x1d4433c493386fa)))) (q (q (q (w 0x1d1c36049358d36 0x12c427e49378cf6 0x6340c284191273 0x16dc2f2846a9277) (w 0x24fe2e985b6927b 0x6324a0c6370eb1 0x233c3934943821e 0xd74467c579079a)) (q (w 0x241622a8904928b 0x1640d48399076e 0x1d8437b88fe928f 0x1aa435686330c6a) (w 0x23fe1ad84e505de 0x149a4a4c0c70ed1 0x1d1c379494b835a 0x11ec4a7c761129b))) (q (q (w 0x23fc2d585ad11da 0x1d1c36a48ff89ca 0x17724a9c71312a3 0x1aa24a0c6af1282) (w 0xbbc354c7610e8e 0x1bc4a449558bf6 0x252636883c500ba 0x18e437789430901)) (q (w 0x75c3c5853d1292 0x10d4272825f04b2 0x2566037876892af 0x1b444a483c50542) (w 0x256e3a286249293 0x14924aec0070d0e 0xefc2b7895f873a 0x161c3ce86d11292)))))) (q (q (q (q (q (w 0x6324a4c53d086a 0x17ec087896186a6 0x1bbc3ad89638902 0x13941d489490c72) (w 0x257a4a4c7a30b8a 0x1b2c1d049658a9e 0x259e1e686dd0c3e 0x1494294823f0add)) (q (w 0x8e411f820692d3 0x5940bc496b8ade 0x31c11088910666 0x25ac29381f90376) (w 0x142425a83c100ba 0x10d40d486d10e1e 0x1e742c38969073a 0x25b62ea85b682cb))) (q (q (w 0xd4c0c780e102d6 0x1d6c24085fb021e 0x5c0b286390dde 0x25a42338461074e) (w 0x17144ab89490f16 0x6a43c886030f46 0x16ec1ea83cf0f3a 0xedc20e84110832)) (q (w 0x13941d480590732 0x161c2df84930f2e 0x25261a5822082cb 0x76c4abc8ff0f1d) (w 0x25c60e583a912df 0x1cd44b9c7470cf5 0x6b42cc81f112eb 0x7c629285290a9e)))) (q (q (q (w 0x25224bbc4b508dd 0x252617183398672 0x1e2c14281cb03e1 0x43c1a9893a83e3) (w 0x25ee240888d12f3 0x18e4377875b08f6 0x7c41ce83bf0da2 0x5944b8878b0a7a)) (q (w 0xedc20e84ff086a 0x13941d480590732 0x5962df84930f2e 0x1d6c24089791111) (w 0xefc36886390dde 0x1e5c27284ff0752 0x12ac0ab818a83e3 0x1b7c1e684b708a2))) (q (q (w 0xd742bc87270c46 0x1d8444485f706a6 0x13943c9879b0dfa 0x256c37046fd8b8a) (w 0x3444adc3cd000e 0x1204031806908a2 0x1b5437983c308f6 0x7c421786fd0c66)) (q (w 0x1e4c3cd87870752 0x15e20f8c79709ca 0x171444485f706ba 0xbdc1b8896c92e3) (w 0x1e7443f878f031a 0x21fe08787930f0e 0x7ca4b6c54f0bb9 0x189c312887f004a))))) (q (q (q (q (w 0x113c22883cd0dc2 0x19ec379847b0902 0x10bc1dd86fd0c66 0x13943c9879b0396) (w 0x254437e43bb8f46 0x7e00f839f078a 0xf9431c874d0bb5 0x25c41e6875b07c6)) (q (w 0x188c31387270dc2 0x114443f86210c4a 0x17143c9879b089e 0xf8c28449718f46) (w 0x18e4319870f0dfa 0x25f627286ef0de6 0x25f423d89710901 0xea40f883bb003e))) (q (q (w 0x7e3d1879709ca 0x1c4c319867b03dd 0x7c614181970a1a 0x25c400c8083018d) (w 0x167c0d681f10ed2 0x1494294847b0902 0xea41ce83bd12fa 0x1e7c27280590396)) (q (w 0x14220f8c78b0f46 0x139438986fd0972 0x1884311811e8777 0x34423d43bd800e) (w 0x18c03488ff077a 0x1b5437983c10902 0xea40f883bb0c66 0x13943c987870396)))) (q (q (q (w 0x1752068c78b0f46 0xb1c2db82fd062e 0x21fc00c801712ae 0xf3437086270c4a) (w 0x12042278451021e 0x1bf431986f308f6 0x1e2c00f80d1085e 0x1e740e581a90752)) (q (w 0xffc1ea87930f36 0xedc20c8411083a 0x1e5c27280590732 0x17fc3c8896f0f46) (w 0x72c0b2879f0c1a 0x16fc24987970b76 0x228c284401f8752 0x177a0b2c4b901a3))) (q (q (w 0xeee28781f19142 0xef631c86a505e5 0x5a2cfc3a712d1 0xad416946238262) (w 0x1bce3a785dc8cf7 0x1e9237ec2bf05c9 0x139423d401f803e 0x228e2a7852490ff)) (q (w 0x23c24abc07b040d 0x58c25948f186b6 0x58c26484b292df 0x25c62b385268967) (w 0x25f616485d10b6d 0x8824bfc2b505dd 0xdd219dc33b069e 0x26060c68187062a))))))) (q (q (q (q (q (q (w 0x882316c62f0c59 0xb9417183710476 0x16da317c2bf110e 0x237c2844983858a) (w 0x71429449858eca 0x26261b682fc930f 0x1ab437bc7190ded 0x4fe06d813e9317)) (q (w 0x88247ec0f511f9 0xd6c4bf498d858a 0x26460d68528931f 0x173c2db499385a6) (w 0x265e2e285de932b 0xdf24ccc4350a19 0x2676285899b91c2 0x177a4cfc399076d))) (q (q (w 0x23941be49a19266 0x143a4d1c2d511cb 0x7c428549a5886a 0x26a646e850a934f) (w 0x17724d5c4930b71 0x1afc318874f1146 0x232e46585dc9147 0x24c24d6c3290702)) (q (w 0x26be15a81950652 0x1bbc240810f1275 0x14f41e286d10c72 0x13fc1d4843500e2) (w 0x26ce4c582f29363 0x26d608c82b50902 0x26d24d8c4e51361 0x23fc41349b789ca)))) (q (q (q (w 0x154c2ee49b99026 0x26f627f893a9377 0x1b62379c6310de5 0x270633f89bf8e32) (w 0x14f421a81f5078a 0x26d43f949c3850a 0x18dc32c49c5900e 0x231a4e3c14f0cb3)) (q (w 0x27261c6838b0686 0x14324e5c10f0299 0x189400349cd8876 0x6b429646278c4e) (w 0x22140a749cf8a9e 0x27460b08188910b 0x24fa4e9c06b0299 0x1a3439749d588b6))) (q (q (w 0x27662a785a293af 0xf942ed49db884e 0x187c391855893bb 0x168a4efc3cd0dba) (w 0x263417e49e1884e 0xb824f1c1a903c2 0xc5c2db49e5857e 0x6a411089e3058a)) (q (w 0x18dc34049e783c2 0x1abe31b86ae8d03 0x6f44f4c2c3002d 0x75c11049eb85c6) (w 0x27be1a985f893db 0x27c621a853d0789 0x5840bb49f380e2 0x18de31b86a293eb))))) (q (q (q (q (w 0x8424fbc2a70709 0x71c4f4495d92ba 0x27924f4c2e905c6 0x254c28749f98386) (w 0x1a1e343821093f7 0x8824fec6e10799 0xcdc11049ff8662 0x28064f583378692)) (q (w 0x280e21a80710fd1 0x21da39bc7390e6d 0x270a502c87d0bfe 0x1d443284a0780e2) (w 0x1a040f94a098d36 0x1c429e89f10db6 0xb8a505c7dd104e 0xac0414a0d8066))) (q (q (w 0x284611d82e2941f 0x1ffc509c5ff0b75 0x285e30185ba942b 0x195450cc7390dad) (w 0x38607082ca9437 0x23b250dca1b029d 0x1d6c4968a1d8b56 0x143438786390d4a)) (q (w 0x2340bd4a1f832a 0x201c50387da9443 0x2896360837e9447 0x286e0388a1b13e1) (w 0x289e0a788830a1d 0x2292514c5690a4d 0x16ac2fd4a2b8362 0xbd444d814c945b)))) (q (q (q (w 0x187c30e80069137 0x187e30685ba8c3b 0x18642dd4a2f9056 0x19f639c867c9463) (w 0x26cc23f4a338caa 0x221a51ac119056a 0x79a51bc10f06a6 0x532500c1a91402)) (q (w 0x4fc0ba4a39822a 0x28f635a83629477 0x76c51fca070fdd 0x290e3a386529483) (w 0xb1418e4a458d82 0x272e02e89ca948f 0x26a627289a910fd 0x95c2bc835713ad))) (q (q (w 0xb5a4ebc5f70bf6 0x9ec5154a499412 0x7cc088811506be 0x19fc17982ef03ea) (w 0x1b6431c86350d4a 0x1c429e89f10da2 0x202c3fc8855056a 0x20bc3de884b0fc2)) (q (w 0x120451b888c8c6b 0x1394377875b10fe 0x26044e580c68db3 0xa2431c87790c9e) (w 0x23c40eb86a504da 0xd6c15a863512fe 0x213c0ca841d0822 0x207c1db87f91016)))))) (q (q (q (q (q (w 0x1640e583a90732 0x11aa31ac4e509ba 0xf62425c0e5096a 0x131410fc2cb043e) (w 0x24f423583f301ba 0x87c2db48f188da 0x11a42f284d5098a 0x23c406a8017006a)) (q (w 0xebc24984550912 0x87e02c81a90732 0x13742ff86030c6a 0x213c50387e089ab) (w 0x16fc24985e5903e 0xea427284d503b6 0x13562ff86030396 0x1bbc3ad897b10fd))) (q (q (w 0x10d4286870f0c72 0x65427f83a90c6b 0x1641cc83b7083a 0x8842f1898291e3) (w 0x2644514852708c2 0x17fc3018a0b035a 0x21fc456814c927b 0x16dc4f1844f021e)) (q (w 0x8842e882c506e2 0x5ea456c1e10352 0x12d43bf833b0126 0x143428580e5086e) (w 0x25ee327870f029e 0x1d6c43f85a913ad 0x88c4bd86390dde 0x218c3e48071115a)))) (q (q (q (w 0x24f40ca88f10fd2 0xedc1eb83ff0bca 0x6a41d483990926 0x17fc30180590396) (w 0x76c00f85bb09aa 0x136445b48ad83c2 0x18e4377887f089e 0x23c621a850d0e1e)) (q (w 0x2132456c8ad0b7d 0x24f6408882511fe 0x25ee4278435143d 0x22dc22a880b103e) (w 0x72c0d4839909b2 0x13542ff860300b2 0x23fc4788812916f 0xe6445b89c5032a))) (q (q (w 0x1640e581a90752 0x180c45684d50bfe 0x204a45bc01f0b76 0x13fc1d4880b0c6a) (w 0x18d447f897a8c6b 0x207a31ac3a9032a 0x23c640387f3136e 0x124c1db841d0c6a)) (q (w 0xe6426a88ad116e 0x7c02c81cb0752 0x13562dd85ff0c06 0xebc31ac493128d) (w 0xea44da8855115b 0x260245bc8710396 0x1fbc0eb833b1476 0x13641db8a07083a))))) (q (q (q (q (w 0x18e4327814901ca 0x215408c82f30d4a 0xad445b84dd043e 0x6a41d483991032) (w 0x281430180590396 0x23340ca8871100a 0x7c2dd85d709aa 0x13544668a051482)) (q (w 0x175c00f81cb0752 0xce44f5421f8b76 0x28fc19cc1a903ae 0xea44668a0510e2) (w 0x16407c85d70396 0x245226ac3990352 0x1154236846b07e6 0x22de1cc83b70926))) (q (q (w 0x97c0f089b11371 0x252248ac1cb0752 0x24540d481e7057e 0x22dc20e83af0bca) (w 0x17fc30181cb0752 0xe640d4805901f2 0x7c2dd821f09aa 0x281c432491583d2)) (q (w 0x72c1d48915104a 0x16ec2ff8603003e 0x1c3c3ae86d890cb 0x139450f850d1446) (w 0x22dc21a83af0bca 0x1f743f387e9032a 0x16407c81cb0752 0x24f236cc3990352)))) (q (q (q (w 0x76c19c85bf0926 0x3e426a88650db2 0x16ec30185ff043e 0x72c0d483a90732) (w 0x280210fc01f00b2 0x16fc24983b707ae 0x16407c81db03ae 0x5a19cc3990352)) (q (w 0x13562db8459038e 0x16b417946d98732 0xe9c29447e788fe 0xb94161801710cb) (w 0x1b6245bc39901f2 0x6a402c88b705ba 0x22de2d6847e8db3 0x1f9e35286ef0fcd))) (q (q (w 0x1b6248ac0710299 0xf5410c821f0baa 0x16410d8399076e 0xebc24989048db3) (w 0x1640d483990db2 0x3e44f4421b8436 0x1641cc821b0352 0x1b66522814c8437)) (q (w 0xc4c26a49058702 0x124c1db83d70442 0x1bf42df82e30476 0xce410d81e7057e) (w 0x1640d4839901f2 0x17141ad89a081f3 0x177449182d28437 0x1356074814e8673)))))))) (q (q (q (q (q (q (q (w 0x14342ee826d13b5 0x1af4387874d0702 0x24f624985be9247 0x251e42989b7102d) (w 0xbca4a4c059133d 0x5d24bcc2ef12f2 0x119c00b897b82be 0xc7c4b4859f08ca)) (q (w 0x18e434c874d0672 0x10742df89790d4a 0x207c3068949079e 0xad44db89af109a) (w 0x1640d484ff0732 0x87c49e89470b8a 0xce61d481cb003e 0x1f6c3b982a7018d))) (q (q (w 0xf0429e805d00da 0x25a41ce8435077e 0xea41e7841d0822 0xedc36885871022) (w 0x87c00f80590732 0x24ec20e83b692f3 0x1204444810f06a6 0xea41cc86ef0eb6)) (q (w 0x264640584e509fe 0x18644c8863912f1 0x251c02c84ff0b0e 0xea40e5801f043e) (w 0x16da4bcc93d0672 0x63c0b085d501c2 0x25241ea841d0832 0x2224227810f06a6)))) (q (q (q (w 0x1bbc3ad887f0902 0x65419489230c72 0x25e4409860d11e2 0xce4408880b09ca) (w 0xea449e89470b8a 0x7c29781cb0352 0x5a19cc0f9043e 0x24c062475b8b3e)) (q (w 0xb542d585de9023 0x23c6318869b0e9e 0x206231ac6351291 0x24f41db49238672) (w 0x25e602c89478732 0xe042ee826d13b1 0x1f9c31c86bd0e9a 0x186451a81190b52))) (q (q (w 0x25e420883af10aa 0x14bc0e584ff0752 0x6544918339043e 0x22b24bcc329003e) (w 0x149a4c8c21f10da 0x1e0c4b580c703f2 0x1044503806d0fda 0x17431a83cf083a)) (q (w 0x1f9c31c864f029a 0x161c4c888530232 0x6544bc886d140a 0x87c00f81cb0752) (w 0x256a4bcc9230672 0x143c07480610972 0x20b24adc149029a 0x143a4bcc33912f2))))) (q (q (q (q (w 0x46421a87e711a2 0xea431a83af10aa 0x2346438801f0396 0x18e4327870f12b5) (w 0x46421a84530fce 0xffc1d78855146a 0xea446884b70c6a 0x1f54437801f0396)) (q (w 0xb5a468c871108a 0xe740d683c1028e 0x176c2a789690a4e 0x18e434c86d10e9a) (w 0x10d42d485030fce 0x215451a89b50232 0x234431a83cf075e 0x1834466887110ee))) (q (q (w 0x248c15a897906ee 0x7c0e583a90672 0xdb449d4339843e 0x120446e850c8fcf) (w 0x1f9c06d875a91a3 0x6a427f836d0316 0x106420e83d7079e 0x124c02c8399076e)) (q (w 0xce410f860d0b7e 0x279c2b0852481b7 0x11ec1e0844f073a 0x18e431986ef0daa) (w 0x2094286870f0e26 0x1d6e15280c487af 0x57c1108017012e 0x6343f3c18706e2)))) (q (q (q (w 0x43c1eb84370eea 0x10742088419111e 0xea41cc83b700e2 0x78400f80590352) (w 0xce40ed87dd104a 0x139427f821f0c32 0xede06d881f105a 0x6a41cc87e71379)) (q (w 0x64c3ba882500b2 0x2343ad822087af 0x4c40c5801702c2 0x104420c83d705f2) (w 0x64c3ba8635083a 0x13fc1cc8619076e 0x87c00f80590352 0x36c412833903c2))) (q (q (w 0x36e06d8825115a 0x11642308987002d 0xdc42ea82210b6e 0xe642df89bd05ee) (w 0xbde43680590352 0xbda17cc3a708e1 0x2814272888f021e 0xf5420e8a0700e2)) (q (w 0x6540f081cb0752 0x76c3f6801f01b6 0x18d410f88530672 0x21b4456821f10da) (w 0x8542ea42f7843e 0xede2d8854d13ce 0x9b423f85a30bc9 0x17741c085ad0a9e)))))) (q (q (q (q (q (w 0x1a6c3a786c105aa 0x18e431886330dde 0x52432786510ca6 0x72c1d483b7021e) (w 0x170c194819506ee 0x24f44a4841107aa 0xce40ed80db05ee 0xf5e297801f043e)) (q (w 0x11bc1cc83a70c45 0x170c2ef85b1096a 0x16b423f87788bcb 0x6b401782d30186) (w 0x12d428780b30a52 0x4c400b83a708de 0x5341c0805d04da 0x194435f87110d3a))) (q (q (w 0x18e431886330dde 0x17943a6874f0ea6 0x6541d48399021e 0x3941db85b10652) (w 0xf5420e841107ae 0x87c02c81a91292 0x36c17b801f0672 0x1a6c4c940b3927a)) (q (w 0x16ac4c943b78c62 0x9b42d1854f0bba 0x1a6435e874d0702 0x25841be43d78652) (w 0x17941db86be8bcb 0x16a42d5847f021e 0x1d443a7852512da 0x5a1dbc3290d7e)))) (q (q (q (w 0x4c406280c7004e 0xa0c3c2826d0bca 0x1fbc42a83b70702 0x1d7437783290352) (w 0x53a013c19507ae 0x250c0a643b780e2 0x39423745e580e2 0x113c25a862385aa)) (q (w 0x139443f850b0b5a 0x1a8c3a787510e22 0x1792318c7590d92 0x7c0ca841d0832) (w 0x17743a787510ca2 0x186413685a30a9e 0x104427f821f06ee 0xbdc2e283290a5e))) (q (q (w 0x153c2ee86310fc2 0xe041a9826d0b46 0x1d74377832906fa 0x9c2e2819507ae) (w 0x13fc10f83770c32 0x104420e83af0672 0x164297801f0832 0x228c17b83a90732)) (q (w 0xea430c80270b8a 0x13fc29780590732 0x10742088419043e 0xce400f8377075e) (w 0x1fba013c2f70652 0x16da17bc7e109ca 0x247c1ebc459058e 0x6a419c80270166))))) (q (q (q (q (w 0x26a2013c0590732 0x275a059c4b708a2 0x269c38c832b0eca 0x13942e2850b0e2e) (w 0x18c60af80e28bcb 0x1164163863381ee 0x1c00c80170c6b 0xf3437087450c4a)) (q (w 0x45c05985e50972 0x1fc4447810f0226 0x1c440288ff09ca 0x1fd43fe87d9140e) (w 0x9c3fc88030f56 0xea40d481cb032a 0x87c00f80590732 0x9e1d783ff01f2))) (q (q (w 0x1ce43b086f512c5 0x27cc36a86d70e8e 0x20143ff85c509ca 0x200c3f987d90c1a) (w 0xea401380db0ff2 0x106407c821f003e 0x632013c3af083a 0x22cc1a9818b027e)) (q (w 0x46440284e50902 0x76c19c87f90fe2 0x7c02c83a9004e 0xebc20e841901f2) (w 0x271c38d401f8b76 0x16400f8946804f 0x2ce24f85be803f 0x254225401f803e)))) (q (q (q (w 0x16fa06dc0bf018e 0x1d7433b40f98932 0x1164481413f8d4a 0xce60b18174843f) (w 0xb4a24cc15f0309 0xc642db45e591ca 0xcb42ee46258636 0xc441a846398aa6)) (q (w 0x2c613080b08623 0x27fa329c2830701 0x71c172433d867a 0x1a7646d82d48d37) (w 0x2184351c49b0b7d 0x149a36bc01f0d4b 0xf0a370c52907ea 0xe7423846ef9382))) (q (q (w 0x7d4519814e8e2f 0x7d23a7c0710a7a 0x21b629e87e780e2 0x228e19e89f90441) (w 0x17b42d9823505c1 0x10e41e248ad8472 0x23fe05380c691cb 0x17dc48fc8f50b2d)) (q (w 0x250e24d85bc9247 0x27924a3c60b0b75 0x20fa4adc2bf141a 0x4d441f4961838e) (w 0x258e2e2887a826b 0x25e619983430441 0xbec1b3836b1145 0x15c02c82fe9147))))))) (q (q (q (q (q (q (w 0x264620d8584930f 0x1cd24c9c23d02f5 0x1cc42cb47478e8e 0x55401582e49343) (w 0xdac4bc49a98202 0x248a4d7c38b071a 0xa8c46349238b8a 0x14724d8c387071a)) (q (w 0x13cc28e49b789ea 0xea429d451d887a 0x1b524dec5711373 0xf1c2cc86d58e8e) (w 0x231a3a3c06f0872 0x27161c3838d0542 0x16ea4e3c0a704d5 0xa8c11049cb8c1e))) (q (q (w 0xe1c1c6836706d6 0x27661d4853693af 0x78417d49db8396 0x27a61b3822093cf) (w 0xba24f5c1610639 0x5d24ffc0290056 0x96c4834a0182c2 0x281e0278536920f)) (q (w 0x1662505c10508d9 0x288e2ed8a0d8e66 0xf1a515c39d078d 0x11545054a378872) (w 0x18b631680069417 0xf1a511c5c51445 0x79417f4a3b80de 0x21dc1438784947f)))) (q (q (q (w 0x292e053818c9483 0xbea526c0a1018d 0x97c17f4a4f84c6 0x17f2528c2bf110e) (w 0x28441724a5391de 0x1b1e36486c69423 0xdcc18082610319 0x295e12c830094ab)) (q (w 0x5ea52cc4490191 0x8d41574a5b805e 0x18be528862e855f 0x29763b482870f3d) (w 0x297e0268051017d 0x882530c05505f5 0xe2a531c345066a 0x11b252bc36b14ae))) (q (q (w 0xdb41804a65805a 0x22fe45f888894cf 0x22e2534c5c50bf1 0x108c45348b98aba) (w 0x22460188890914f 0xb2a058c0510161 0x15342ea42cb8356 0x79e0d481e68a9b)) (q (w 0x15ba2c2c54b0b09 0x69c0e4456f8a92 0x38618c80e08393 0x241a18cc4951415) (w 0x152c4c845d5834e 0x156e2a0855a920f 0x74a2acc5410ab1 0x6840e841d38342))))) (q (q (q (q (w 0xe861c783a083a3 0x15e22bdc5430af5 0x151429045798a86 0x6d60cf81b48a43) (w 0x22b20ecc13703b1 0x15244b5434b8696 0x102627584088a93 0x22923a3c2870e8d)) (q (w 0x18ac00348a5833e 0x188631080068c57 0x34a003c629000d 0x191406946298c86) (w 0x190e341821081a7 0x842322c6850421 0x1a3c11942118d12 0xc2e358830a8467))) (q (q (w 0xf32341c6dd0799 0x1b8c1e646858dbe 0x1a3e37283cc8d13 0xfa21e6c6e70799) (w 0x1bac20743e98dd2 0x103e376840e8d63 0x12aa36ec6fb0955 0x1c7429044ab8dfe)) (q (w 0x148638f85208dbf 0x16ba371c73f0b5d 0x1d042d746e58e86 0x18a63ae86288b5f) (w 0x1b72358c75d0d61 0x1d4418546dd8eba 0x1b8e3a886e28617 0x8ca31ec7390c79)))) (q (q (q (w 0x1ce41f442338e72 0x103e39c840e87d3 0x195a31fc7190c7d 0x1c6406946578e32) (w 0x12ae38c84aa81a7 0x190a320c6c90c81 0x1d2434146438e92 0x18863a586208d07)) (q (w 0x1a12322c74b0c89 0x1d1433546858e96 0x19c63a286708cd7 0x1b7a364c7450d99) (w 0x1cac00346cd8e8a 0x8463958210800f 0x1972344c72b0d11 0x1c34332465d8e1a))) (q (q (w 0x1b7e38687068ccb 0x1a3a315c70d0c55 0x1aec35c468f8e1a 0x197e35d865e8d73) (w 0x199a33ac6bb0ce9 0x1aec34b46678d76 0xf4e1e980168d2f 0x5a1cdc39b002d)) (q (w 0x1ee400b4397872e 0xe661cc80168d77 0x5a373c81d002d 0x211c00b46e99086) (w 0x1bb641d80168dd7 0x5a37dc831002d 0x20d400b46ff8f2a 0x1c363fb80168e0f)))))) (q (q (q (q (q (w 0xf6200bc777002d 0x1eec1ec4015802a 0x2e00583d88e33 0x1c62008c01107b1) (w 0x6ac07043d98f8e 0x1aee0ce86ba81c3 0x1b32290c1a50a41 0x1ed437346cd834a)) (q (w 0x1ba63e986e88dcf 0x1bb2375c7d70dd5 0x1efc37d46ed8f96 0x1bfe3c486fe8df7) (w 0x1c32383c7c30e0d 0x1db400b470d8f5a 0x1c664f18300802f 0x257238ec53d0e8d))) (q (q (w 0xb540d882b9056e 0x5441f471f85b6 0x1cae434800b0022 0x4960968125107d) (w 0xbc239cc1db0a6d 0x189a39fc7670d5e 0x11f42408453075a 0x1d0e22c83968e83)) (q (w 0x10ec0fb89750b31 0x17ca3a2c28700d6 0xa844f4474789b2 0x1d261c68387052a) (w 0x26923a5c36b0715 0x10d41e34751832a 0x1db64fd83c68ebb 0x17cc2f782391201)))) (q (q (q (w 0xa8414a82208eef 0x1ee608886268f2b 0x243a3ddc3530709 0x10cc1e647c789c2) (w 0x33c0ad442d885a 0x10ce2d8848a819f 0xe023fbc2c113d5 0x116c259481d850a)) (q (w 0x38a259c5cf09f2 0x57c161845d0266 0x1e543c0483181ea 0x193241ac7cf10d2) (w 0xbc2090c121000e 0x20ee088864d857a 0xbc2421c36d1031 0x97415748478b5a))) (q (q (w 0x22b605480c4855f 0x1922480c0a10319 0x13e43954007800e 0x54373464989f6) (w 0xbba487c00b0022 0x73c17942ef8b56 0x2c00886ea92bb 0x24c05f496b90e2)) (q (w 0x1ee24c8c0a112eb 0x3944bb47b9822a 0x1abc45e88b092ef 0x21aa458c71b0e1e) (w 0x278e2a085470bba 0xc1c1b282110d6d 0x27a6072846a86cb 0x1caa4fdc5c90bbd))))) (q (q (q (q (w 0x4e441f4a0b89ae 0x4f409a4a6b8266 0x93412785f8826b 0x29b6072814e827b) (w 0x93412582ef0279 0x29be321869085df 0x271a538c2bf05c5 0x1c07649c786e6)) (q (w 0x3b63138694800f 0x17da34ac07103e5 0x17ea539c5470a86 0x11542374a758b9a) (w 0x29e603883c494ef 0x139c28684030bed 0x29f61ab837c94f7 0x1a53fc4290789))) (q (q (w 0xdc1cb4007819a 0x28e602f8a389503 0x7da541c39d14ed 0x2a0a542c14f1466) (w 0x42c2374a8781ca 0x69c5404a8988aa 0x2096412890e9503 0x17e2394c7290af1)) (q (w 0x1104062490f8b9a 0xebc2124a8b8152 0x13ec05484410afa 0x2a3e3978578951b) (w 0x1a2a191c32314f9 0x14ca53ec26f04f2 0x1bea548c57f03c2 0x213400a800b0022)))) (q (q (q (w 0x254e4a983c6909b 0x4d42444a938a1a 0x2a560e581f2826b 0xe7432c8a6d14ed) (w 0x29b62868a930e36 0x53a54bc3710441 0x294c1bf4a45948a 0x136c264872a94a7)) (q (w 0x2a662e885f089b7 0x226445e8a1d05e1 0x195450c83c6943b 0xcfc0858a709537) (w 0x2a7e45e85fa953b 0x882550c3db0e55 0x174429b853104c6 0x2a8e2f985ef0aca))) (q (q (w 0x2232552c57d0e55 0x2340624aa786a6 0x2a422080c09553 0x24ce49989969557) (w 0x14e22f6c5d10bd9 0xe741e145398afe 0x2abe2e289a6955b 0x1a3a465c8cb06f9)) (q (w 0x27f2558c4e709c2 0x25aa559c4e709c2 0x11aa438c871002a 0x5324b5c4550926) (w 0x2ad60fa8a339466 0x2ade15182970441 0x2ae60d581a705c1 0x2aee0a788830a19))))))))) (q (q (q (q (q (q (q (q (w 0xba24a9c9530a11 0xa640624abd867e 0x1af444c82f0957f 0x28761ad8a1c9583) (w 0x14dc298826303cd 0x28965218a249587 0xd6c50e86bd06fd 0x2b1645e85f8943b)) (q (w 0x17da563c45d0735 0x17da564c50b11a6 0x2540bd4acb8b8a 0x2b3e05380c4959b) (w 0xdcc4f34ad18532 0x42c19b82e295a7 0x2b5e05080be95ab 0x161256cc13f03e5))) (q (q (w 0x29bc1464adb882a 0x2b7613e838094df 0x14ca56fc1d505f5 0x177236bc5310dae) (w 0x10d42844ae18652 0x64c21b850c95c7 0x298c55b874a95cb 0x17724ebc9d7066a)) (q (w 0x10444cf4a0d941a 0x281e0268a0695cf 0x11f2574c5a908f9 0x275a46ec50b11ba) (w 0x29c0c249d78c0e 0x54c025815495d7 0x269c2d488dc95db 0x2bc6095815295df)))) (q (q (q (w 0xba2579c45708dd 0x70c2934af58386 0x148c2374af78ac2 0xb8c2d985b50be2) (w 0x2bee2b8853095f3 0x2bf6298801f0a65 0x2bfe07d807902a1 0x2c060538259017d)) (q (w 0x1a6a527c267149d 0x1154245469b821a 0x2c160f285369607 0x298615f8a61110d) (w 0x2c1e19987951391 0x1d0408981170c59 0x1ac2584c9fd079a 0x224c2b983ab0812))) (q (q (w 0x23d42c84409917a 0x23d658389c48d63 0x2fa583c7950709 0x23a2585c02b005e) (w 0x1b451b4b0d8922 0x2c4636883c4961f 0x27e2589c4cd0be5 0x114446e43498692)) (q (w 0x17824fcc4b709be 0x12e42a889a51142 0x2c5608c847e9143 0x11aa58bc2b505a9) (w 0x52258cc469006a 0xd6c4594b1b832a 0x15c457e4b1d89ca 0x1d94590c5fd163f))))) (q (q (q (q (w 0x12744644b238dee 0x9fc19383809193 0x2c9e057818c964b 0x17ca594c23f0391) (w 0x13dc5934b2b868e 0x122420c848a964f 0x2cb624984888833 0x11b2597c69905a9)) (q (w 0x20f2598c46b07e6 0x16fc41e4b338166 0x2cde560837c966b 0xa0c1bf4b398652) (w 0x23b62e288ec9677 0x11c2372c6f70dc9 0x15c2444b3d8996 0x11542498b3f890e))) (q (q (w 0x78c20f85849683 0x123a5a1c5370a62 0x15742934b458272 0xf0c44a8b14968f) (w 0x2d26036814c912b 0x27325a5c4e511d9 0xec42474b4d8326 0x125407f89028763)) (q (w 0x231c1c24b4f88aa 0x2d4e19f817496a3 0x17b25aac45908d5 0x9142b745ed8aba) (w 0x2d66267846a96af 0xfbc23485b10bd5 0xcac4dd4b5b87d6 0xad41ad82f09377)))) (q (q (q (w 0x15ba5afc11916bb 0x116c59f4b618486 0x2d960e5853a96c7 0x2cd641e849b1669) (w 0x17da5b3c2850b2d 0x1bdc3b28b69963e 0x13941c9839108f6 0x21142e28b351066)) (q (w 0x2dae2dd86031082 0xe4c1c88b2308f5 0x2cd4419835b09ca 0x20265b5881b1012) (w 0x2112591c32905a5 0x24f441748099012 0x23542fe48099012 0x235623382e4905f))) (q (q (w 0x2cd622380950191 0x2dae2d384150b41 0x1ede41b87b714dd 0x20de082849511d1) (w 0x1222404c8091079 0x149222dc45b09f2 0x29be29488e99652 0xbfa594c60511ed)) (q (w 0x8f40e44b6d83b6 0x5ae0b5831c96df 0x14a25b8c1bf0df9 0xca41be4b7388ce) (w 0x2dde45a82f296eb 0x123424483b5158d 0x2b1e04a81728913 0x24c4492850312a9)))))) (q (q (q (q (q (w 0x1612492c35b0b8a 0xa3c479493184ba 0x15fc14985a091e7 0xf325bcc5f30676) (w 0x23ea5bdc3e7094a 0x7225bec35f06c2 0x149411d8b7f806e 0x157447b8b818a4e)) (q (w 0xcec54c4b838bfe 0x5437f4a998442 0x1e763ce800b0022 0x226408c88b505e1) (w 0xc341104b859126 0xcc01481fc970f 0x2e2e19685de9713 0x6d25c6c56b0a55))) (q (q (w 0x18ac335811d12ba 0x2462335c68b0d0e 0x2e461ad8b8f89ca 0x2e4e0cf81a31645) (w 0x1e9c33e828703dd 0x1e403e86ab0ed6 0x1ebc35d805d05e6 0x4a4091812702aa)) (q (w 0x43c0cf81a30342 0x18343e4849f02a6 0x2dc65b887a68ed7 0x256c17180d50d75) (w 0x2a5e0e18a9692b7 0x35409b81070d75 0x37c1898982972b 0x71c0f086bb0442)))) (q (q (q (w 0xdf41a98a6105f6 0x1c40a686570d8a 0x65450887c5033a 0xb8c18f86a30f82) (w 0x43c5ca86fd057e 0x1eca35dcb9516e2 0x1544ad86bb067e 0x1f140ce88a3057e)) (q (w 0x1aee35d87b3057e 0xcda37ec36b15bd 0x1aec52887c5033a 0x1f140ce8a969147) (w 0x294415f88a305c2 0x1e1a0cec6bb110e 0x6760ce86bb8166 0x1a560cf81a10d29))) (q (q (w 0x11f20cec19d0f99 0x1ac0a747c591ce 0x239e2da82e49147 0x1f342dd86010f99) (w 0x298608c82f292b7 0x1f324d9c9b308f9 0x24f43de4a978b76 0x1d9c2fe84e515bf)) (q (w 0x68c0d0892d0d5e 0x1ecc1ad895b0f82 0x6743d78a970c06 0x1f344ad87c1163e) (w 0x1aa42fc492d8faa 0x10d42cb495b86b6 0x29865308786952f 0x29825b8c5c50fa9))))) (q (q (q (q (w 0x6843b386af0166 0x1ef40ce87af0346 0x13942fb419d927a 0x1f545cac5c514c3) (w 0x1a8c3e0819d172f 0x24b43e8893d0f7a 0x1f3435187c1163e 0x1ef621b850e833b)) (q (w 0x123a29cc1d70a71 0x106c4cf492d821e 0x16f25cdc5331733 0x1ecc3e6849f0ed6) (w 0x1eac48480ff1726 0x10d44c2476b833a 0x1f043e484e516d2 0x12d4267860d0faa))) (q (q (w 0x2da22dec46b0b7a 0x16424c2c50911a6 0x1d8c57e87370ae2 0x2e764c285d916d2) (w 0x237c24081430a19 0x1d843b283a9129a 0x14f43d38b690e72 0x1f5421a84e5173a)) (q (w 0x1f042dd860d0f92 0xb4c07285bd0936 0x113c484819f05ae 0x6940ce87ab0dc6) (w 0x2e4c3d5419f8346 0x67c3d941a5833a 0x1ce20cfc909034a 0x67c3e645bd9736)))) (q (q (q (w 0x2da20cfc76b0f0e 0x1f023d5c7d509ca 0x1d9c3e687ab1396 0x1ebc08c82f30d5e) (w 0x1e1c0d287b3033e 0x24240d181a10ed6 0x113c235419f96e2 0x2bf42b88b968347)) (q (w 0x1d7c2df849b0f82 0xbea0cfc7cd033e 0x18dc16941a5858a 0x16f60ed85bc8ed7) (w 0x1f443c3c6011285 0x285c3e847ab833e 0xc7c1694b71833e 0x157423285249727))) (q (q (w 0x14f43e48b839706 0x6763d3819d0d2a 0x21fa34ac5b108dd 0x2da439c85a90752) (w 0x1eac3e087d509ca 0x67438788bd1126 0x14343d7871b0d02 0x1f240d08435143e)) (q (w 0x16ec3ea84e50bfe 0x1ecc0ca819f0fa2 0x16fc3d587c116e2 0xa4447f419d8d76) (w 0x68626c88f6833f 0x21fa35dc4130a3d 0x100653d84010b52 0x1f323d3c2c513d5))))))) (q (q (q (q (q (q (w 0x26f43e2419d833a 0x2b7a3d7c4810f57 0x15342db419d833a 0x38631280e102c6) (w 0x1f323d9c57113c1 0x2ccc3c9419d833a 0x14861ca85208f27 0x2d5a366c3950d99)) (q (w 0x115459647c187f6 0x1f361f68b5a8f93 0x22aa3e8c54116f5 0x13ac20444c5898a) (w 0x21400480868813 0x21e2158408810b 0xfce1f983f702ed 0x2dda204c07112b1))) (q (q (w 0x3b23eac8991126 0x3b60ce828d0f6e 0x11f23dbc1190295 0x1c2c27648f78226) (w 0xaf417944ed8d0a 0xca449246858236 0x1aec28c470b856a 0x249626985f08d77)) (q (w 0x256622184d10a35 0x278612582530b2d 0xdea50fc19115b9 0x2b061ad82b51582) (w 0x5d41328241170d 0x9960c4818702e6 0x17da48fc91f0bf9 0x23ea56ec5cb09d2)))) (q (q (q (w 0x2b7e0ce84e909d6 0x2cb6222843f0015 0x2cce28683df0a15 0x187238fc19d0e3d) (w 0x674310461d833a 0x18b60ce862c8c43 0x18aa313c19d0c4d 0x674345462b833a)) (q (w 0x1a360ce868c8d17 0x190a343c19d0d0d 0x6743224643833a 0x8460ce82108c8b) (w 0x4823a0c19d0e81 0x67447d4121833a 0x29f60ce8a7c91f7 0xd92003c19d000d))) (q (q (w 0x6743dc4365833a 0x2c260ce8b088f73 0x19aa5abc19d16f9 0x10a447d419d833a) (w 0x2d6e19489968cd7 0x2dc63d0849510a1 0x2dc4249849f0f2d 0x18ac33981d096e3)) (q (w 0x1c1634487048ce7 0x19b25bbc1db0a65 0x247a336c1b50c56 0x443834b7b886a) (w 0x2df642c80150016 0x29f25c3c62d0799 0x2e5e1be838106aa 0x2e76102802b03fd))))) (q (q (q (q (w 0x5ea2f5c5b30bd5 0x27b25cfc2450486 0x1c0425d49ed8352 0x843364ba18d06) (w 0xe22336c2d305aa 0x14b25d1c2430472 0x188408f41c5838a 0x14b61278578823f)) (q (w 0xc0417e81d51319 0x436086846e931b 0xbc25d2c1cb1371 0x267a5d3c2b50232) (w 0x1642984ba9809e 0x1b344fe4bab8a66 0x2d161da8b44975b 0x23ea5d7c99f0a75))) (q (q (w 0x4643ea4bb18aa6 0x2ed608c84809767 0x2c52515c0711455 0x14925dbc2f30b5a) (w 0x1b8a5dcc52716fe 0xea44f84bbb8d9a 0x2efe08d847c977b 0xe625e0c0530319)) (q (w 0x287201ac03501ae 0x35e27281950232 0xc0250ec4cf0a35 0xc9c3464bc38276) (w 0xacc1694bc58642 0x2f2603881f6978f 0xe025e5c4b502f5 0x192c5d34bcd85a2)))) (q (q (q (w 0x126c57e88588c97 0x2f0a2a5c5bf0a96 0x1394284485986da 0xe025e7c4351787) (w 0x22d439f4a45948a 0x464476873f9166 0x236c1694bd186b6 0x24de49b81f691b7)) (q (w 0xe245e9c31f05a9 0x2ed62728bb497ab 0xb4a5c3c0e7170d 0x190c3914bd7856e) (w 0xb1c09886328e47 0xf8c287463388b2 0x243a5ecc42f078e 0xf7c5d04bdb86ae))) (q (q (w 0x2f7e03883c697bb 0x2f8634381cf0c4d 0x142c28684b70859 0x44c08b862c97c7) (w 0x2f9e250846a97cb 0x2fa62e483250bb9 0x2dd25f5c5750d0d 0xfc5db4b75832a)) (q (w 0x240a020c1190082 0x19143374bb78942 0xd5c3454bed83a2 0x134c5954bef86ba) (w 0x42417c4bf18c12 0x2fce018817a85f3 0xcbe32186b3065d 0xb4a359c11d0c4d)))))) (q (q (q (q (q (w 0x18dc1bd897f03d6 0x16625fac6c70d5e 0x65c59d42318462 0x152e2a588689677) (w 0x7da34bc6970519 0x1644431486980d6 0x2fe6136838897ef 0x6125fdc35b0bf1)) (q (w 0x18241c64bfd82c2 0x840fb4bff8682 0x1cc02d4c018036 0x151439e4c038142) (w 0xc9c16d4c058a8e 0x172c1e64c07835e 0x17f42fd84071813 0x47e3c9811e9817))) (q (q (w 0x29d2606c36d070d 0x6bc4524a7586be 0x28402d48a5856a 0x173418385fa981f) (w 0x304e1d58bac9823 0x305613d82710d0d 0x47a5ebc32517ad 0x19d40e9411f819a)) (q (w 0x27a60bc3ab079a 0xbc5b7409f84aa 0x34e08d80d284ab 0x722326c11b0c99) (w 0xa142cc4b6f8ad2 0x8862a582209833 0x167a463c54b118d 0x152c38c459f8a96)))) (q (q (q (w 0x18be2a5862e8e33 0xcea4e4c54b1391 0x152c19b433b8a96 0x25a62a58968866f) (w 0x25e219ec54b0679 0x152c4d749798a96 0x26c62a589b0935f 0x27122eac54b0ba9)) (q (w 0x152c53149c58a96 0x2e2a5800a94c7 0x1dda3a4c54b0e91 0x152c3ca47778a96) (w 0x462a580108f2b 0x2a8a00ac54b0029 0x152c56a4aa38a96 0x2ade2a58ab695ab))) (q (q (w 0x2c1a4ebc54b13ad 0x152c47a4b078a96 0x23ce2a588f291eb 0x2a625bcc54b16f1) (w 0x152c5964a998a96 0x9962a58264965b 0x26325a8c54b16a1 0x152c4f6498d8a96)) (q (w 0x27b615d873c8a97 0x27b2374c1230dd1 0x9b41c249ed8b92 0x307609b83009837) (w 0x1a2a39ec6cd0e79 0x2d5c2764c1f86b2 0xa642bf89c689db 0xea423f49c783c2))))) (q (q (q (q (w 0x308e2b085269843 0x9dc0cc4c258376 0x231c479838484ef 0xe1c1b388f2984f) (w 0x23cc3a54c29871a 0x1d2e614833514c6 0xb4a614c3290bc1 0x8941bd4c2b8b56)) (q (w 0x1a2a616c2d30cda 0x177a617c321064e 0x69c1724c2b9856 0x29c05f4c318356) (w 0x30d60b082209867 0xcec0bd81750126 0xdcc1b88220986f 0x30ee0cb89cc9873))) (q (q (w 0x1bfa132c15f04c9 0x88261ec0f5020e 0x28041104c3f86ce 0x15745bc4c418676) (w 0x311612881d09887 0x309a326c6850c9a 0x309e0ba868582c2 0xe141fc82a70139)) (q (w 0x1a144638c2702e2 0x1a16304874a87f3 0x231a132c12304c9 0x1d2e1c3838d0536) (w 0x1c1a613c36b187d 0x17e261fc131026e 0x4c1324c478aea 0x1ce44838b7684cb)))) (q (q (q (w 0x312e11782d29893 0x3136302843d0a35 0x274661c89d10441 0x164a627c13d06f5) (w 0x6ac5b64c518aea 0x28f63228a3c96db 0x20fa629cab70711 0x14da62ac1370262)) (q (w 0x241c2994b9b9736 0x316608b862a98af 0x1d7262dc1951331 0xcfc4164c5d8046) (w 0x31865d4820498bf 0x241c20d8221053e 0xc04299873904ce 0x28a214fc2ff058a))) (q (q (w 0x49c41f4c638376 0x10341fc41238246 0x14ca0dec33f037a 0x130c395440d8afe) (w 0x10fc222872a98cb 0x1ef60cb87bc98cf 0x3132634c4f70e55 0x64c3c04c4d89ee)) (q (w 0x31b61ad887a98d7 0x2c424c8c0751321 0x882588c0870756 0x139443d4c6f8ad2) (w 0x149c1fa856e98e3 0x1b1c39d4c738a52 0x31de2b8853298eb 0x31e60eb829103fd)))))))) (q (q (q (q (q (q (q (w 0x882628c13d18a1 0xb8c17482c1036e 0xec31541b7866e 0xa744c84c7b8e0e) (w 0x2ec62a88bb09323 0x5263eca071735 0xdfa63fc4c309a2 0x108c4c04c7598ea)) (q (w 0x94c2fc4981883e 0x32060b1872a84a7 0x164e2cc84030b25 0xa24512ca250299) (w 0x2a6c0a64c8380da 0x2bee1d48afa9537 0x321617a89db1629 0x3192641c1911905))) (q (q (w 0x152c2064c6589a2 0xd746274c878442 0x3226030814a989f 0x1ba2645c3a908f5) (w 0x76c14f46e9824e 0x32360c88780853f 0x1b8a647c8b505a9 0x18dc6164bad975a)) (q (w 0x4dc2de4c2d8d8e 0x324e02b85bc9923 0x31224c6cc391319 0x25e41c24c9594aa) (w 0xdb44c6890b0536 0x325e0bf81749217 0xd9264cc7c102f5 0x15621b2c2f304a2)))) (q (q (q (w 0x25942c845598e46 0x23cc1c181a48e47 0x1b41448a44834b 0xdcc18143838322) (w 0x147a522cc4912cb 0x58c0b944438886 0x69c0d481fe9937 0x149c0d682d8993b)) (q (w 0x65c144837e993f 0xb5c19381b49943 0x238c6504ca385aa 0x2172650c43b032e) (w 0x20a446c860909ca 0x32040c44ca58bae 0x32a613f8380994f 0x307a655c4150e55))) (q (q (w 0xa3c3bb4c1f86aa 0xb142068220995b 0x1a12657cc390606 0x8ac19746858f9e) (w 0x2db65b6829e9963 0x324e39c8c93053d 0x2a8a659c7310b21 0x1f2a29cc5390676)) (q (w 0x32d60d38aa3968e 0x1dda452c1b11149 0x96e4e4838704b6 0x260265bc053133d) (w 0x24ec29b49818b06 0x98c1338cb984d2 0x1bc51b4cbb8b0a 0xe1c1a588c6946f))))) (q (q (q (q (w 0x260465d434b97fe 0x32ee5cc8ac297ff 0x16144cf82630a6d 0x274e0c989d2997b) (w 0x273444181931145 0x224c64548a38326 0xe2c19a8794939b 0x222a645c36d0e92)) (q (w 0x230c2dd4cbf82be 0x330645282d69187 0x2742661c5cf0bdd 0x78465c4cc5883e) (w 0x32e466285849973 0x28240a54cb99872 0x331e0558220998b 0x295a664c3ff0e55))) (q (q (w 0x2dbc2944a578252 0x15429b4b6f8a4a 0x17b62f68ab680ab 0x243648688f30409) (w 0x302665cc570a6d 0xda43fb4ccd8152 0x314e4638c528fef 0xb6a656ccad0711)) (q (w 0x43c0c74ccf9412 0x33462be8870831f 0x17cc669c5650441 0x33562f785d11522) (w 0x267a14cc29911fd 0x313429a8caf026e 0x1caa47fc33b03c2 0x5d40bd81630136)))) (q (q (q (w 0x313612c85a08137 0x882516ca2d05ad 0x98c62647a78f4e 0x2ee411a8526989b) (w 0x173c26485f099af 0x26f60e589bc8993 0x23fa66cccd115f9 0x23fe19d834f0afe)) (q (w 0x5c266dcc390319 0x170c5b44cdd848a 0x16140498ccc96d3 0x1c62666cadb0442) (w 0x18ac6174cdf9872 0x23ea671c1cd19c3 0x17446374ce58492 0x15a461c87a698df))) (q (q (w 0x1a3c5f747a78be2 0x2ffe5ff8afc99cf 0x2aea674c05f0299 0x286a675c19500e2) (w 0x31bc2f94a1b832a 0x3062637c33b0bde 0x7844b24c198a9e 0x14c40f2899e92cb)) (q (w 0x572676c5850a66 0x276c3a7415d8952 0x12a614281951436 0x10ac04385731341) (w 0x2dbe1ce8b6e9343 0x1d7213ac275185d 0x6c60089c19382 0x33be2698c6e9803)))))) (q (q (q (q (q (w 0x65c678c8e30701 0x33d60d782d299e7 0x20fa07dc0fb1441 0x9a45d74a2180e6) (w 0x34a67bc0af0156 0x30c40db40d3857a 0xaf629e8a36836f 0x304a317cc310c5d)) (q (w 0x15045d84395872a 0x9861308cf6946f 0x2c42326c0050c99 0xeb460b4b118856) (w 0x302e1c88c0a9763 0x2be247ec34d11f9 0xd3408582e909b2 0x34e22980d2869b))) (q (q (w 0x9921cac5450729 0xe445d840ef81de 0x15165398c0a84cb 0x2c123d3c33b0f4d) (w 0x1c43db4af9930e 0x2ec612e82208f6f 0x334a605c4110a61 0x304e2f785f30ba2)) (q (w 0x318c1104c178676 0x53a618c7a70ba2 0x2ffa669c19100da 0x23462a4cf7821e) (w 0x33ee2d9830299f3 0x3202634c4f118d1 0x31a40c68189015e 0xdcc67d89250ace)))) (q (q (q (w 0xc7c2698c3103aa 0xedc3f540af8f9e 0x30e452589d0876f 0x2d9c2188ade924b) (w 0xd5c1ae85f50456 0x1cdc362837f0702 0x14f432a8657150a 0x1fac1db828500e2)) (q (w 0x62a115c83d10ce 0xef43274a4b814e 0x28b64848a2c877b 0x28b2618c1b105ad) (w 0x28b633c8677117a 0x1ae03581911449 0x2372512ca7d03dd 0x27040fb48dd9796))) (q (q (w 0x21c42c186d69383 0x2f2e2ba8a528daf 0x1caa640cc690a35 0x1cdc3554cfd887e) (w 0x34062ff85c099ff 0x21fa681c583133d 0x2de2682c89313b2 0x161c65a855d09a6)) (q (w 0x4dc3754b798c0a 0x82c190866c996b 0x17dc53d89448417 0x1d9c5998a73111a) (w 0x25161c985a90e36 0x52247fc8ff19a9 0x2f2c34548af915e 0x44c4574a7b97de))))) (q (q (q (q (w 0xc9c53d48af88a6 0x11643184a7b8642 0x29ee13a8a7a8c63 0xdf25e5c11708f9) (w 0x1e1c42d4d0797de 0x311c56f4d0990e6 0x1fac3c387e29a17 0x2e0e5c18d009a1b)) (q (w 0x17f4599842919cd 0x22f42728add19d6 0x53c32c871b0c9e 0x21dc673c19500e2) (w 0x53c3288909180e 0x65441c886300e2 0x2e0c2548afd0ae2 0x14a41d48aac9073))) (q (q (w 0x6b450c8aad8a6e 0x1d3c54286550396 0x343e29e8071029e 0x6b42998a291971) (w 0x21b40fb810f0396 0x1c432886790296 0x15a44af4d118a7a 0x137423c89250786)) (q (w 0x26fc0a5810f145a 0x1c40fb867f0cae 0x30e461f871892bf 0x344e0d68a2910ca) (w 0x1dec3e1837912be 0xb6a4afc8610322 0x3444484895f1a26 0x343c29e880d0f86)))) (q (q (q (w 0x34243c38473050a 0x33aa41cc8391706 0x21ec2728ce70f66 0x20f4433855d19ae) (w 0x278425282648f67 0x1d3c3a88bd919d6 0xa1429e8a1b086a 0x1c6c60387b310e6)) (q (w 0x19644848a190e6e 0x1c40a786510caa 0x2ca2132c867032a 0x1d023d9c55d1702) (w 0xc04343822b021e 0xc841a9825110f6 0x224c362838106fe 0x195c0e581af0362))) (q (q (w 0xedc3a78a850c9e 0xa14038883d10ce 0x170c685422b8a7a 0x84c1e287a70862) (w 0x43c5168cdf08f2 0xb6c0a5832106f2 0x22f432b89bf180e 0x19e433b867f1212)) (q (w 0x14f4142807103ee 0x31042da8ad2876f 0x31541d3810908de 0x145a4afc7cf19be) (w 0x119c634872b087e 0x1324295817b0746 0x257c2b4834f0126 0x1e0443d83b7035a))))))) (q (q (q (q (q (q (w 0x1ecc439822b0322 0x219c132885d099a 0x20e440a87cf107a 0x18ac61782d48457) (w 0x45c03385ab06ba 0x5240a785f70bfa 0x1c3c32c8637117a 0xbdc28688af0e36)) (q (w 0x1f943ef84730fde 0x15c43f48435032a 0x1fac6868afd1706 0x12a43ff422b8456) (w 0x1f643c38b830ff6 0x32e2115c22b1002 0x2da408787a70426 0x11cc3d284e50f8a))) (q (q (w 0x1e6457e85710f12 0x224c45e84d90f0e 0x10d42b885970e62 0x1e7c57e82850a7a) (w 0x1e3c3c38b830f32 0x8ae11587a10f16 0x201210fc0f7043d 0x220c0a4426589ca)) (q (w 0x1326645876e876f 0xbdc3d48abb00da 0x64c26442f788e6 0x1fa43f1843505ee) (w 0x1f743018a130f0e 0x22b217bc7a90fb6 0x24c6768adb19ae 0x32f2264c2130ad2)))) (q (q (q (w 0x178c09b87a70b06 0x13642648bb91972 0x233427288a30eea 0x209c3da88070b76) (w 0x1e1c17b85d708e6 0x2e0c50b88c315fa 0x136459542f78456 0x20e650b87908fbf)) (q (w 0x169217bc22b05ee 0xe8c55248ad8afe 0x149466b85a1098a 0x2aea461c8730aba) (w 0x1fac4f0c071086a 0x230e4618c710f42 0x17bc1c485d11069 0x64c1b684d9068e))) (q (q (w 0x14ca461c7a11186 0x20fc38c81e50992 0x87c26c82f918aa 0x228c3c0836d0942) (w 0x230c3038ca510e6 0x1fac3d0847309fe 0xbdc40a822b1052 0xe2414a8776843f)) (q (w 0x230e1ce89ce8993 0x320429d84110e55 0x159c0f0825d0b9e 0x2fc463783890bde) (w 0x13343e7836d068e 0x2054414885d0c12 0x87e11582f7043e 0x17c2013c071004d))))) (q (q (q (q (w 0x8ae66f833b0aca 0x6ae0d581a905fd 0xe8217bc4010a19 0x784110440187c6) (w 0xdf413a837e939f 0x337a50dcbef04eb 0x4240bd4a2d8356 0x2cb40604aa5811a)) (q (w 0x6320bec16302fa 0x31a594c4f70152 0x2cae054818d0826 0x1ebe44988bd0f5d) (w 0x11cc645cc9116d9 0x2e3e5c7887a9973 0x32a265eccb9043d 0x1b1c3158a1b14f6))) (q (q (w 0x143455d871b00ce 0x310a53dc195086a 0x32a63d88c4389b2 0x203c4038a7b1026) (w 0x206427288090fe2 0x2512089c113022e 0x11f42868451086a 0x20644a2c71b09ca)) (q (w 0x52432786591126 0x44e40381950226 0x203c404811714f5 0x13940ca88af1026) (w 0x224c4a248af9032 0x22bc0a4864f0cb2 0x65408985ff1032 0x20543f8880d100e)))) (q (q (q (w 0x241a089c21f197a 0x16cc52248af92ca 0x2b3a522c1db0bde 0x111419d80950522) (w 0xe0c3c08c9518d2 0x23fa522ca45063e 0x1e1c26687cf08e6 0x13343e78a4491ff)) (q (w 0x23fc648878710e6 0x23fe3c3882908e6 0x2ba522c0090b79 0x67c67640af8f0e) (w 0x30e44928b290a26 0x291441f899100ea 0x144e30287cf0c6a 0x144a057cc91015d))) (q (q (w 0x21cc1c1878108e6 0x2bc64887870c0a 0x23fc3c3882908e6 0x2bc3c38814815f) (w 0x7f2057c21f0226 0x1284236802d1502 0x16d416288f31712 0x299c17d813118aa)) (q (w 0x1f3c0ed81d906da 0x76650b811388e6 0x7660ec8a170d09 0x2bc0ec8a171029) (w 0x9fc5f740af843e 0xe0e0e0886483b3 0x34142d48c770bed 0x22b2289c8bd09ca)))))) (q (q (q (q (q (w 0x181460b82ab0892 0x5f6046817c8d0b 0x7661be81d90701 0x16ac15c8c4719c1) (w 0xae616d82d706f2 0xdec2f1835313d5 0x9fc67782210676 0x149c63c82b3059e)) (q (w 0x19a40d68ca3036a 0x318c0f4861d0572 0x7641048c2e836b 0xae631581d99436) (w 0xb52167c1db0a25 0x26e423d4379856e 0x19a62fe888d0ae2 0x87c0578c8b0f1d))) (q (q (w 0x114c33940af88e6 0x22b64de87c4843f 0x25ea479cbb50faa 0x32c0da48ff81ee) (w 0x2a9410181dd107e 0xb5416b831f035a 0x1334342887310ce 0x1e1c3c087870f9e)) (q (w 0x1abc48486bd0ece 0x20245ae86a71132 0x52c02e82b505d6 0x6d605781190292) (w 0x6d4342c7871051 0x52c030806700da 0x1a120dac0af0232 0x6d4327889916ba)))) (q (q (q (w 0x332a0dac0af0232 0x80415582010522 0x23fc383868583ba 0xb5c18f81ad154a) (w 0x1dec48484d905aa 0xad45ae8b1b0d4e 0x25ee08c814b00ba 0x2a9447f86850dcd)) (q (w 0xb5416b831f035a 0xd8410f468589b2 0x224c5c287d508fa 0x87e08c82eb1012) (w 0x1b9e02b80531275 0x139410f86990d09 0x7a44bd88210eea 0x4640a5805d056a))) (q (q (w 0x52c030806700da 0x1eac5da46858232 0x2d740e5882109ca 0x226444988bd05e6) (w 0x4640da86850c9e 0x21ea0dac0af056a 0x2c6c43046858f0e 0xf8c1e047ab8232)) (q (w 0x10bc0e8850f075a 0x138c34388fb0ce2 0x8941c0497b89be 0x1d02112c32705b6) (w 0x744000804112f6 0xbac40486870ce2 0x894437897b8232 0xad408c82f3032a))))) (q (q (q (q (w 0x21845d3835906aa 0x2864362871b1373 0x196448488991126 0x194432786550cae) (w 0x6d434281e90f56 0x6d60da882d015e 0x46444988bd11e5 0x33f4064468589ca)) (q (w 0x231c2e782450ada 0x18242648b130bde 0x802122c4cd0f9e 0xcd416d854b035a) (w 0x17ea2b6c31f068a 0x34a3d5c6af0ece 0x29c339818b02ae 0x87c17984dd118e))) (q (q (w 0x92434c86a11132 0x9141a28a630ada 0x20243e78781054e 0x17415a81e905d6) (w 0x19c03681190296 0x16ec08c814b00c2 0x2f4c65640d38c12 0x242444c8ba706a6)) (q (w 0xad406986510c9e 0x18242dd84cd0f9e 0x9ac61a818a81a7 0x91622584150826) (w 0x31c65680950c0e 0x264405088c7017e 0x23fc153883f03ba 0x1e041a384d9154a)))) (q (q (q (w 0x52c0a4805d0326 0x34c42e87cf0232 0x23ce342864e8adb 0x21ec069885d0ada) (w 0x34e05781b5142e 0x2c6c32786851009 0x285c3c387f30ff6 0x2bc08c80d31002)) (q (w 0x1ab432b87b681a7 0x2d7443d41b58fd6 0x6d64148119036a 0x193c44c8b5d10c1) (w 0x15b63f187b70232 0x26e42dd84a91409 0x224c32889090bae 0x195c36286551432))) (q (q (w 0x22645ae86590e36 0x15b408c8b1b0c9e 0x34c05781b50f0e 0xbcc4ed89f28953) (w 0x193c32a88991432 0x209c15a81190f6e 0x1e1c25487dd1042 0x34c05781b51426)) (q (w 0x12a61a3825a836b 0x1f3c266856d8c12 0x11f42298cc09373 0xbac40484e506be) (w 0x26f615a82f3039e 0x22644498ba710f6 0x464328864f1212 0x26e442e87b710ce)))))))))) (q (q (q (q (w 0x6d405780d30fd6 0x13fc3db8d0c93d7 0x106c4988bd49437 0x180c5c185370a66) (w 0x194448489eb036a 0xbcc0e58ba706a6 0x464069864f1132 0x2bc50d80af056a)) (q (w 0x1eac5d34a1b81a6 0x17bc26485c306a6 0x1b43b7834709b2 0x13943d481190296) (w 0x1f8c3f7860311e6 0xf0c0048b6e8b87 0xea420d899f0a7a 0x2e0c29b8d090a66))) (q (q (w 0x139453989bc91e7 0x14dc5de8876948b 0x72c4798a451706 0x22f450c8ba705e6) (w 0x195448488991126 0x1edc03886510c9e 0x34c08c84730b86 0x27ac0da80af056a)) (q (w 0x35c40241b59436 0x28543c382850ff6 0x6d43ec88010fe6 0x250a06bc0af01a6) (w 0x276c24045c38c06 0x1fec13287d513b7 0x1edc32788930b86 0x6d440087d901ae)))) (q (q (w 0x34e057811901a6 0x6d62dd80d78f42 0x9961ad84e51641 0x2d740878bff0f31) (w 0x11cc13287670d5e 0x17fc3c8879905d6 0x35c3c3878d036a 0x35c50b80d3015e)) (w 0x57c0d30f4a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,2435204417556077133828),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(15,136902553690209),(19,1589793210597842964),(26,7342691439533838475398),(32,103374594950219900188172295),(42,13288792199),(53,19647332181198187853430801),(66,92369178460297),(67,1860056472676393039),(77,9150575965740274655380),(79,1216014784571498502),(87,1139509671972495380),(88,113260906021007),(89,2039961),(103,155037179535383),(104,37783433354953239219109968),(109,72543814246061062355009672),(112,1135022567033569435),(118,18610368442077862137924355328336510980),(119,122060555886739),(124,16711868569),(125,990895282383364229),(134,990907379897245829),(137,74961665826747375449997399),(143,1992356458997481521156),(144,25994340335139282386731012),(145,136349710737540),(146,1116993323170717828),(154,74961592143371466979074180),(158,1720444884831576111),(159,2548009),(174,155037515333659),(178,37783433354953239219011661),(181,9224227824150620029075),(190,8301732974134400450693),(199,999903581216817175),(206,3456759799952514301659015063176339587286056964),(207,936844941103079560),(208,140754468872380),(209,120960775782483),(210,77680605177708426292412578),(213,12282257558),(219,99517480640660),(222,869294245227544724),(226,129755526832261),(228,810742502202318980),(232,1324083581899038726),(233,1324087980348203014),(236,1000352270494138392211066626080),(243,819750800968704134),(248,1589839396126556220),(261,6247145585657121684028732622389254),(264,1806001728584532012),(269,38388006873149807557795872),(271,8376949631491085113812621641957380),(272,102266259734690),(274,96725429056282854917668884),(277,626473226634449869485393592470),(280,111225344837124888237309997),(281,128452353101016640017170444),(290,39881383650819292809933953101630554254),(297,14093884496541143916583),(298,98967322140813),(301,9445872497404247769250),(304,14362730639),(314,1000352269977598010409617891360),(315,87046828264671276278489112),(332,1085481871150817416),(335,963870936913952918),(343,8855513621256522236069),(348,435582533445409067223243443053400539840516),(350,1477242804748230673),(357,837769598330101906),(359,15237834856533154603095),(375,14094708658021262041135),(379,7748752081750438496607742378762272),(380,14765719685),(389,126035017979635242799349786),(392,9298023808193998979227),(396,118210654806169),(401,11806488233050628382752),(407,37480611406061045989883948),(411,103915996954786),(412,120960977436820),(413,139100905914530),(414,869298644079460514),(420,12282405037),(421,77380587521253595862704290),(422,2072757),(434,51510140682738183651674896389533696022),(444,1387141674538803220),(449,1384581),(458,445905846972022855),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(464,178125984538628),(472,8191322758109539254407),(475,1589788262325731348),(477,37783433305410893599178784),(478,1265541735216627734),(486,15053020595190753755202),(489,932334193106534532),(491,16778715283),(492,119860593524899),(500,128452353245149422426816524),(505,112713163833498),(508,58337607546889627984101508),(512,178127125389316),(516,83572547723273),(518,16174669990),(519,128452427041132916653998094),(524,972895731106570390),(534,123314603042287727034376258),(537,1130522268155822230),(545,9445818456959310561485),(557,120411020517526),(580,8191327264454925795460),(588,104463672172686),(596,1153060607593291938),(597,129661795582611912733114394),(599,138555311251631),(601,16980336855),(610,140754468872411),(612,633901772789642017670159417489),(618,10330415389651463372805),(621,139104865722574),(630,17614218290707897049534109230584750124),(649,1860077914092740695),(654,9445818456959042117839),(656,3309667),(662,1648379043718479921),(668,77380587593326033978597538),(674,123324527485173324740878398),(676,9298240007366002417800),(677,102266125492391),(678,138555311210682),(684,33853944816841031409844268),(685,1639378441399271468),(694,1139534415548391586),(695,1135039063399170220),(700,1648379043718479918),(701,1648386740299874350),(706,131957436039342),(713,13577312604388730724400),(719,138554572898437),(727,1909593318791725106),(734,117660026478726),(746,105015844151461),(754,19647332235247982129479712),(757,1153060608667254963),(758,77380587593311189900599458),(782,1751936540138848260),(783,16712081601),(784,1769950938648330244),(785,93095405623582556569378866),(786,14094393499),(787,1787965337157812228),(788,124824616366432827151122451),(789,1823994134176776196),(790,1842008532686258180),(791,100617461874836),(792,97866602414227),(793,1499283),(794,12282151059),(795,3547445),(796,14020088513050473570349),(798,3481873),(799,3514641),(800,3547409),(801,1751958533056086060),(802,1769972931565568044),(804,136354408882380),(805,215421214167891416914290016281),(806,11438305431822816051219),(809,11806208974137992675345),(811,3514649),(812,3547417),(813,3219739),(814,3318043),(815,3350811),(818,3318049),(819,3350817),(820,115465034093810866958557246),(821,2150175605558518084890695901233196),(822,6247145584145743035067464222392326),(824,3252519),(825,19948973304261589440970756),(826,3350823),(829,1387141674270367780),(830,3481897),(832,3547433),(833,14352044320389790793794),(834,15237582615368918556697),(835,1783483730447679532),(836,14794766178158820032578),(837,1819512527466643500),(838,1842030525603495980),(839,14942340130748496445506),(842,138003474841748),(843,123616797346970017514979344),(845,12148162693),(846,1400652473018236948),(849,2040033),(850,16711139424),(852,3137847),(855,3547447),(856,14130714927699797540944),(857,119989097627488584571437060),(860,3350847),(861,1153045214430691535),(867,3547457),(868,3252549),(870,3252323),(874,3023177),(875,1121516167674323070),(876,1445673074249875464),(878,124826092304153396034289690),(879,3318109),(880,1679524),(881,1878068121400131634),(882,1544801748974714930),(883,1008923977631383687),(884,1134991228871409788),(885,80273342496894),(886,1080944183911415920),(887,1337626268631859208),(889,1878069772278399036),(891,3514711),(893,963850593599782998),(894,869295345343258793),(895,684627416702812184),(898,12876304794493026664514),(899,1008886589873487968),(901,38388006895667805359087654),(902,810728206269186100),(907,120960775782469),(908,104465886970006),(910,508966136084504593),(911,51177427936563469212387987541813526534),(913,13577312605488242360389),(916,1783487032539594798),(917,136354073264332),(921,3121521),(923,3481969),(924,13289054377),(926,1860204907350081586),(927,115759333124481663594061846),(928,119998505593084561080893444),(929,950367834143244420),(930,279807093712985176152765308945),(931,140754468831420),(932,9445602263833748193425),(933,1153027620096778402),(935,34153925476212827893211156),(936,12987016787981905698841),(941,8892267487367984693388),(942,12101573076292473487368),(949,1950091627557437476),(950,31435650392705808942235656),(955,77380587498732848208527522),(963,16980582625),(969,548888),(970,869296994543485073),(974,981897982155882520),(979,9335178522162437144738),(981,1400689311288639550),(983,15237758272247530446870),(985,9335137992517052956840),(987,10330568524684251570196),(988,14647012062339038109700),(989,106115489988671),(990,1585320401322909713),(992,138554573168781),(994,115465033918161135642271766),(995,1720444883154198590),(996,136904097587350),(998,1153060607324987597),(1000,15053034108739421585474),(1002,15237433991081509568534),(1007,140754468831425),(1011,10920940892388331929625),(1019,1126006022332702901),(1028,1491011),(1032,936845491127328910),(1038,11806425149670160670752),(1042,981897982156210240),(1047,38387453493361538668937248),(1048,14429888659),(1050,1116998822943662096),(1051,120960708944025),(1052,1139547605123465240),(1053,1396149973036507155),(1055,136349240836228),(1057,106115690905654),(1059,1396161518378606614),(1061,118761349423125),(1062,981902380337037398),(1068,118210453495974),(1074,1343621),(1076,89464347790445215033270289),(1078,10920981424784978264089),(1080,119860593524862),(1087,12618144956902162448454),(1088,139105000063164),(1089,2892057),(1090,29319919527889374464344072),(1091,104465887043734),(1092,1720444885033271358),(1093,95118830026900),(1094,1720444882952806462),(1095,28412966809682178847457288),(1096,108313439240333),(1097,3383639),(1098,257517825333517032812936634376),(1099,1481735960290443286),(1100,3383607),(1101,18740379517029239962648584),(1102,18740379584583234373206036),(1103,3416445),(1104,4612194978516762591264),(1105,34155733495824480477544465),(1106,421971238626495623837783361260723659489286),(1107,131401304367238),(1108,1153060609606951132),(1109,1153060609002799323),(1110,945889557857503961738088079382),(1111,8855513625105215668374),(1112,13023973324872827199510),(1113,12655038443398636167190),(1114,1540282755446104086),(1115,1540278906014556182),(1116,9445872508950932029588),(1117,1396149973036736534),(1118,3383679),(1119,38388007008281438160666684),(1120,309521886228302930912586989648),(1121,7315431461),(1122,1157562001754161216),(1123,106115691282594),(1124,1013430876531761305),(1125,37783433354935644885319712),(1126,1157562001888608320),(1127,277332120402534598015944507438),(1128,29319919505397767626555414),(1129,3137889),(1130,977389433182896292),(1131,3121461),(1132,141295700901952),(1133,1400652473018236964),(1134,3813459478054125290511973382094870),(1135,3514721),(1136,2892097),(1137,1445708813008764960),(1138,12101573076290661130248),(1139,116010624778388),(1140,882804494286758020),(1141,13154820265),(1142,14093884498192558989367),(1143,3137857),(1144,15385147558008749203476),(1145,54503479893370098398726670225424850952),(1146,140750441693329),(1147,12617996332616565071891),(1148,1855536379099480096),(1149,262470492037476332793191841836),(1150,16980025491),(1151,14765490323),(1152,999903580948406407),(1153,139102718148756),(1154,19647258394216945212899336),(1155,131957435981998),(1156,3416373),(1157,869295344739172502),(1158,869296994006646920),(1159,1720444884026376251),(1160,116010759012502),(1161,9335052421375286984858),(1162,1261030437799796758),(1163,96768365756551),(1164,115465033918152339079282710),(1165,869290946692694152),(1166,140754468479152),(1167,314470926191642825358326612016),(1168,1391681012522254396),(1169,314474553079809160784370073648),(1170,8191178622027722571921),(1171,14027432132),(1172,1712333),(1173,131956429430990),(1174,999917328870719511),(1175,106115489980583),(1176,131957436039345),(1177,38388006873149807692054560),(1178,2531625),(1179,11843278096073809494024),(1180,1008928926440472731),(1181,8265105224756295286926),(1182,2040023),(1183,120410617634994),(1184,1400688211777126460),(1185,17181909217),(1186,1069683561786055500026479902742),(1187,16712081633),(1188,117661570228391),(1189,1933349),(1190,3449175),(1191,3137879),(1192,3449161),(1193,31435650401719606072344584),(1194,38387896201690914952200230),(1195,792726454156796037),(1196,1153054010859307213),(1197,11474446838077608960055),(1198,11437229051169969717255),(1199,1139547059932029100),(1200,1116992224464355462),(1201,16644022395),(1202,100617260753046),(1203,32039854985043497856811012),(1204,138554572898500),(1205,136903963369620),(1206,1711498158918287420),(1207,1126021967399051474),(1208,16980222116),(1209,3449129),(1210,792728651904958600),(1211,115461875015701),(1212,106115557081250),(1213,2158009666286115028078266050659114189682662458710227681305),(1214,139102315307155),(1215,1396149973036736550),(1216,1076474123281416342),(1217,137453047865527),(1218,75260318293497875513704528),(1219,109413689344135),(1220,106115154460822),(1221,2810167),(1222,824253301151514774),(1223,11437553318590417379366),(1224,95119098388615),(1225,990895283725705364),(1226,139102919475378),(1227,1711437685778513980),(1228,1585329197751713824),(1229,1589806406750928928),(1230,29319919527907518889558048),(1231,117661570228358),(1232,4685981958660562739248),(1233,19647332235247982129446932),(1234,1585329197751697440),(1235,37783433305411993916112928),(1236,972877037260972165),(1237,17181909207),(1238,37783433354935644281241632),(1239,1153027619761291426),(1240,1153054008711544994),(1241,28412966863738020437475350),(1242,28412966809694825110355993),(1243,1153045214162247888),(1244,139104865755329),(1245,14020088513050473668653),(1246,31243054532702801814395578513162217144529706991636),(1247,3514697),(1248,279805884528780543951089467400),(1249,34155733387751284634075144),(1250,1153027620096721041),(1251,132503433502865),(1252,140750441808034),(1253,16711950529),(1254,1860096053819924562),(1255,837770147548946594),(1256,8191178623127905386646),(1257,10330613552982870114321),(1258,120410953179314),(1259,1139543209829392546),(1260,1359943),(1261,1540282755446005782),(1262,14020088513049064480837),(1263,277331515939624790701357154348),(1264,34155733495824480947347476),(1265,208924121587772),(1266,103366375415972),(1267,104465887019183),(1268,120960776290325),(1270,15237573608719084118071),(1271,1720480069539807342),(1272,12101573072442370629640),(1273,12101573072442370629657),(1274,120958897053836),(1275,869299194304995473),(1276,4612122917624860639254),(1277,1711436584052031547),(1278,14610298737421724516418),(1279,103366240837765),(1280,120958897053844),(1281,8855193813449732988937),(1282,1157562001888608368),(1283,1122439),(1284,2531609),(1285,136354274689230),(1286,309521886228293921512698118192),(1287,756695457309204614),(1288,99517749108884),(1289,16980582641),(1290,1139547607002906676),(1291,16980582593),(1292,3481929),(1294,140752589668560),(1295,11806208974138261053457),(1296,9150274191577006022788),(1297,314474553079800153584981114928),(1298,8194826372417464354146006098804744),(1299,29319845686869884097691656),(1300,16979959972),(1301,12101951378660031537177),(1302,12282331286),(1303,1135044011469275200),(1304,1135044011402985664),(1305,1337586683192983560),(1306,26297162157928486959104025),(1307,309519165997544756919495245870),(1308,10330424401798990340103),(1309,12101532530699741241361),(1310,32038895686787773938122796),(1311,100617260548231),(1312,1080943083862237225),(1313,3449113),(1315,9224227824150620070042),(1316,1265540635704983572),(1317,999903582626201745),(1318,936845489248206983),(1319,131403921899695),(1320,100617462079638),(1321,38387453479834795660148768),(1322,122058073038998),(1323,1153027619761283225),(1324,8892344050210917417096),(1325,990895283188695173),(1326,8855121781692070961176),(1327,792725353370058887),(1328,14093884496544365551703),(1329,1139516821281816738),(1330,972892978166177925),(1331,106115154362518),(1332,1720444885033402430),(1333,136353871487108),(1334,4462662458455910608499607687340040),(1335,107764220493956),(1336,103366375415956),(1338,1720444882952609847),(1339,120960709066900),(1340,12101532530699875459097),(1342,14905446628855839596585),(1343,12101532540046328512520),(1344,108312969494662),(1345,120960708673605),(1346,257506036793989633953746812936),(1347,120960708026389),(1348,120960709066933),(1349,1085481321462112396),(1350,132505581248657),(1351,1837530228068040750),(1352,16174735535),(1353,31435650401713008196976648),(1354,10921224649951181832200),(1355,13577312605488242499632),(1356,9335115471767049961634),(1357,31435023095294520595759112),(1358,12953510069),(1359,1860056473280430142),(1360,136354073264205),(1361,139099228102768),(1362,120958896709765),(1363,1720480069539577939),(1364,936845489248256133),(1365,1085481319381696648),(1366,1477271948249333768),(1367,38388006895683750760775712),(1368,122408425186410819356295234),(1369,119688342092277903713206338),(1370,257506036793998641153001570312),(1371,1085473625552068770),(1372,12617949347),(1373,29319919473846178935898120),(1374,106115020128404),(1375,8892267488467496321164),(1376,38385793119740276307787798),(1377,108863866339462),(1378,1860056473280561214),(1379,990904628299333777),(1380,38387896273767753061204000),(1381,1720444885033402462),(1382,990904630581035153),(1383,936845491261546636),(1384,1085481871150817420),(1385,12282380463),(1386,99517749117090),(1387,792713258406576263),(1388,11474343210751126437896),(1389,131957436063918),(1390,1720444884026613847),(1391,2576128491667288936085707345477676),(1392,14020088513050138124341),(1393,1585329197751713884),(1394,1585320401456799761),(1395,117661771554950),(1396,1540298698834763798),(1397,855780146803818641),(1398,118757524668551),(1399,309514329740872988338164072470),(1400,118761685459092),(1401,120960977502356),(1402,103366241132692),(1403,16174719149),(1404,12282380423),(1405,909383),(1406,16712056929),(1407,84122707042437),(1408,788221753742688392),(1409,118761685827734),(1410,13289054343),(1411,7121298999747663904913),(1412,56826646987983072070380302455355416580),(1413,792724253858447493),(1414,123709823836308),(1415,12101573076290526978065),(1416,4685981958660562739208),(1418,12617964804669589348377),(1419,1387141674270367764),(1420,120960776290437),(1422,103670074941846170930438166),(1423,16711016545),(1425,11363757335096190189604),(1426,11806425149669690941472),(1427,1013423728363954326),(1428,1013423728363749521),(1429,7637807827212045525128),(1430,1013429776952729733),(1431,1855516035382657044),(1432,118761350340756),(1433,1585320401457225760),(1434,1085480221950484616),(1435,19647332235249081641074710),(1436,309504657153557798708773650454),(1437,11806353092076256960529),(1438,1013428677173084308),(1439,999917878962176135),(1440,136904097587335),(1441,131956362231943),(1442,122060220809351),(1443,16980517028),(1444,1261025489527685137),(1445,115457101809195093984813111),(1446,12987016787982039588881),(1447,16980304025),(1448,869298093988085922),(1449,990898033041555604),(1450,120960775782547),(1451,2576128490155799620174094440783916),(1452,123709555359892),(1453,14020097521897586565173),(1454,11437553318590417379350),(1455,93696436884977388666396697),(1456,1135039063399170237),(1457,999919528296767623),(1458,15973531687),(1459,111225344864159681416273961),(1460,14094443012718288707678),(1461,1153054011597381808),(1462,117660026478742),(1464,14563328024),(1465,14563967125),(1466,96718677692073663508422681),(1467,15973408937),(1468,139104395993257),(1469,314470926191642827008533577776),(1470,1008926177124515936),(1471,887308094182588581),(1472,129755057127592),(1473,1139547611097104552),(1474,15237433991081979469849),(1475,17614096554156082120614521895129235460),(1477,14020088513049064284205),(1478,112713096601764),(1479,115465034463089543258554390),(1480,945889557857517472536567668758),(1481,1387212592636117028),(1482,14093884498193632993367),(1483,1000352269719158943043713048608),(1484,131406002446470),(1485,14362656902),(1486,96768366002309),(1487,130306893258900),(1488,32040076413534073967444034),(1489,1153051809688305837),(1490,15972491303),(1491,11437373172956055117849),(1492,117661570228361),(1493,1949831),(1494,8458066894132187202632075520262194),(1495,1071974372884136070),(1496,1076462577402609826),(1497,15237433991081509568537),(1498,103367843486942513972305945),(1499,76473708684609833607037076),(1500,129754453082280),(1501,1878219305859563570),(1503,12617996332616565317651),(1504,999908531435126919),(1505,12987079838376689066064),(1506,15089914069593136472110),(1507,1387207095547764772),(1508,10920940892388331913241),(1509,12617996332616565071879),(1510,96716463884617087231197205),(1511,12987079847173117673559),(1512,38388006882169101775986713),(1515,1387177408666705956),(1516,106397573658627413568126984),(1517,1720444884026400827),(1518,32040076413534074168787010),(1519,12101532530699741241369),(1520,17613609726801645310645872814238875652),(1521,8276094665860639745236720700375072),(1522,15089828501747556081668),(1523,74961665948361610570694804),(1524,1711436585125765173),(1525,119688342123810798424244268),(1526,32038674249289998237229062),(1527,14905541226988472623148),(1528,139104060448961),(1529,990900232534524037),(1530,1072075721353374567144484126761),(1531,111230030337156604477898832),(1532,1153027620231151665),(1533,14093884496544365289527),(1534,104466155225230),(1536,279805884528780543951089344517),(1537,7305658334849832984711),(1538,227056332455986),(1539,11363487112520941248532),(1540,123315119627687931564097602),(1541,15973621967),(1542,140750441906359),(1543,7305658333200229924999),(1544,1720444882952626235),(1545,77380587593326033307549858),(1546,14610330271413866733609),(1547,9445872508950931685538),(1548,111229919670200760267186217),(1549,106115624304689),(1550,104465886920839),(1551,14905446628856175190060),(1552,1540340479806816278),(1553,16174653604),(1554,16174653609),(1555,869299743725289634),(1556,14020088505352482988085),(1557,114859316620739711664037924),(1558,71945804071843358302318007261224648710),(1559,14905446628856040955950),(1560,11363433067675876753413),(1561,792729751416569992),(1563,9335043388883439091857),(1564,105015642783906),(1565,12987016787982039916561),(1566,815235105438089240),(1567,1008906931979452512),(1568,9335043388884110295188),(1569,1153060609002381474),(1570,1324092927747874822),(1571,14093884496544566591535),(1572,131953677680809),(1573,11363685274753373192237),(1574,1153054011597119655),(1575,115464222261428487545389103),(1576,945897415875457571913424764975),(1577,77380144655277889844248738),(1578,136351724003460),(1579,131954751422630),(1580,122406949266701350246432772),(1581,12987016787982039916569),(1582,99136086640987939654402053),(1583,103915996561472),(1584,7896134314484145922214),(1585,16979959977),(1586,136354543149262),(1587,1117016417277452433),(1588,136354543165644),(1589,1116971878934913049),(1590,136343804436535),(1591,1153060607593136290),(1592,136345952182359),(1593,138554572636324),(1594,1661864000788758560),(1596,96218610172049),(1597,1002799137054100239357063610372),(1598,14362656905),(1599,123709890871443),(1600,9445849982156702089420),(1601,4169256928720676110353),(1602,846844681832323039875498713110),(1603,1085469776321781922),(1604,1261021641035644935),(1605,14362796201),(1606,1116971876787429401),(1607,846844077627690166491336065044),(1609,117660026478754),(1610,1080985968641908886),(1611,990896933999665300),(1612,9298240007367076315284),(1613,120960977109132),(1614,11812544675),(1615,11364257231906049245204),(1616,4169401061503622692881),(1618,9482766000938252165184),(1619,9150584972940603277462),(1620,9445872508948381507638),(1621,1117024113858846924),(1623,8892154896828954067094),(1624,37480611406061045989883941),(1625,15200626083974951534672),(1626,824241754735673470),(1627,117661570228367),(1628,12282306647),(1629,1076477970900910214),(1631,95118829977747),(1633,1153060607593504956),(1634,1391626030229389320),(1635,837764099563708551),(1636,136354073247823),(1637,16107552934),(1638,72544367558310182723395720),(1639,1265544484197007380),(1640,1085498916467212414),(1641,1261043631469527057),(1642,77380587593326033307623586),(1644,9187564036078011662433),(1645,8191178622027722571918),(1646,1067456477390913684),(1649,144290691023950803611259243151416832868356),(1650,433311053604868139712348897324),(1652,10330361346455935041543),(1653,29319919473864321951539220),(1655,1153060607928680610),(1656,29319919473864323226796064),(1657,29319919473864323226796049),(1658,11363464594523139973161),(1659,616566683378401475557713518615),(1660,1116993323036450957),(1661,1130507972356915350),(1663,3023159),(1664,139104932995288),(1665,1076477972041818246),(1666,15237758272247731773522),(1667,1000352270494106844473351045152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543174,get4 s2543174 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543174 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267a069c5830a75 0x15c64a40d78022 0x35a0dac7390b7a 0xe8c29b85330836) (w 0x17442e7846f0a96 0x4dc57340d78b62 0xa4c2bf8caf0b4a 0x335429c8c17069e)) (q (w 0x35a132c4d903b6 0x84c4af40d7899a 0x133440a87cf19de 0x4400a83968a73) (w 0x170e1d383a307b2 0xae24afc1e50601 0x39c074814700be 0x14e629c885c80bf))) (q (q (w 0xb3c0ca870f1331 0x139440a882910e6 0x32a43e78264859f 0x99629c8473059e) (w 0x2b4c68281a90f4d 0x240c2d885b5089e 0x13fc23984a109b2 0x76462c814c859f)) (q (w 0x3a435e864f00be 0x654167890381ce 0x20f441488730fd6 0xb3e072881510ce) (w 0x11cc26c84a11171 0x39413282cf09fe 0xf1a132c539015e 0xb3e21385150e2e)))) (q (q (q (w 0x3a408b81430571 0xe4c23d42b981ce 0x101c39443918722 0xe4e24087c50e82) (w 0x14e627885c308e1 0x6d42de83b30a22 0x39426984730e72 0x1841d6888e836b)) (q (w 0x2bc0da88148b7b 0x14da0dac2650c36 0x295429981371a06 0x4dc02d472983c2) (w 0x2141d980ad03ca 0x25c04985c3072e 0x173c0bd88ff08de 0x1e9c19d8c410b62))) (q (q (w 0x11bc1d383969173 0x29542da82c7026e 0x14e245cc8b915a6 0x39445c851109ee) (w 0x6d440a87cf09a6 0x6d605782650c36 0x9940da860510b9 0x315401888dc836b)) (q (w 0x2b4c115833b021e 0x16c42da844f0f9e 0x11cc250847108d6 0x20a40ca84d909fe) (w 0x13fc30d84e501ca 0x2bc13281b5102a 0x17bc2b480d6836b 0x10c451540d797e2))))) (q (q (q (q (w 0x113c22889fd08de 0x682115c47d0e82 0x309c26441a1868e 0xd1c0bd8b9f1122) (w 0x1f7c2f785b108de 0x20543e7834709b2 0x9960da80af01ca 0xf8c269c6cb0741)) (q (w 0x113c5db45398c3a 0x22e6449847308fa 0x14f425087171525 0x190438d48dd886a) (w 0x50c46e46418172 0x2bc0728473028a 0x44c3f5885d09b2 0x128438b48dd90e6))) (q (q (w 0x1b44038853d0eba 0x44c3f588dd1172 0x329442e887309b2 0x9943048607102a) (w 0x39423981b506ee 0x45c6744113815e 0x99608b85bc836b 0x1f1423e82571119)) (q (w 0x44c40043938726 0x173c22b896e8227 0x2e4c47f45bd89b2 0x31e403a81ad107e) (w 0xe0c6318c41033e 0x242426c87cf056a 0x13742de8c670d4e 0x464641878116ba)))) (q (q (q (w 0x246442e835b10e6 0x1d9c35686f706b6 0x2e4408c8b5d0d5e 0x1ab435786f70ece) (w 0x16f608c882916ba 0x17c0f781cf19c5 0x2b0433e86bd05a2 0x2d7414286ab1132)) (q (w 0x219c41488730fd6 0x202408c80e50b7a 0x7be07380e905d6 0x1eca2dec1191721) (w 0x1d9c2de885d16f2 0x2d7435686af0dee 0x4640f7882909b2 0x7be08980af1002))) (q (q (w 0x35a2dec1af0339 0x35e26c83470c12 0x1f5410f80491769 0x87e27281191126) (w 0x22cc3578767171d 0x1c5e2728119174e 0x20fc0a68aa518d5 0xfe339803b007e)) (q (w 0xfc4d9844f17cd 0x193c38b836111fe 0x202408c8473043e 0x217427282b505d6) (w 0xd1c23981e901ae 0xa5461b403f89b2 0xd4c4e98781070a 0x21741a381190e2e)))))) (q (q (q (q (q (w 0x193c3e784d90ada 0x15b442e84e51172 0x1f3c26c803f0fd6 0x44c0f7811901ca) (w 0x200405780e701d2 0x35e645880c807f 0x1f12089c78708e6 0x15b627281ef963e)) (q (w 0x44e45e88930226 0x139436288df1331 0x201c40688130572 0x50c5b68809101e) (w 0x285c2398113021e 0x1e1c06b41138f0e 0x201c62d881281af 0x1c3c06b84e51972))) (q (q (w 0x285c05784730226 0x35e01f8a13007e 0x1b14089cbcd03ed 0x53432a86570cfa) (w 0x1dec3948c368e2f 0x1c429e87170322 0xa1426c87c308e6 0x1374072878710b6)) (q (w 0x1f1457d84808e53 0x1ca645e88930e52 0x1f8c43681cb11e5 0x1b044a889730f67) (w 0x2bc23981450572 0xa1442b8833007e 0x17c3d9488d8fc6 0x1ca435e86770da2)))) (q (q (q (w 0x20843f18285111a 0x2034419885710b6 0xfc05784730f0e 0x35c01f8b8301ae) (w 0x1c5e142871680bf 0x15b645e88930ad9 0xe3c38d86c70571 0x139421a8a930a1a)) (q (w 0x51629e8143028a 0x6a40f084d90f4d 0x139445e851316d2 0x534501850c8573) (w 0xe3e387864f032a 0x1d745e783ad0a71 0x1b44038853d13e6 0x206c41387dd0e1e))) (q (q (w 0x139407380e9071e 0x84c516438f8572 0x1f2c3bf8c370a27 0x143425a8437086a) (w 0xe3c08781430a16 0x139407282b90e1e 0x240c0a2856c8573 0x201c40987db032a)) (q (w 0x2bc15c8809101e 0x2e0c02f80d7007e 0xfc50b80d7007e 0x35e4ec83c480bf) (w 0x17e429b85a91841 0x243c47d41458b16 0x51406b84310b1a 0x13ac274885704fe))))) (q (q (q (q (w 0x2a9447f8c7a81af 0x51642b831f185e 0x2b04325814701ad 0x30dc12481d7028a) (w 0x3a40728c830ef6 0x1f0c175880901ce 0x24643558a1909b2 0x1ab437b86af0ece)) (q (w 0x285c410835b16ba 0x28643d940d78232 0x2d7414286ab0cfa 0x22420a2c7e300e2) (w 0x5ec5cf88c70992 0x16c423783470f86 0x23141a387df0bde 0x175c23981451042))) (q (q (w 0x35c26c811901ca 0x216c057803f00be 0x2ed206bc03f0f0e 0xec5cd414593b2) (w 0x1be435782f30ce6 0x30dc12481d7028a 0x12d40ca87b50eea 0x11cc21a8bcf0a1a)) (q (w 0xbac404811901ca 0x87c3878ae5142e 0x25120a2c4e503d2 0x2d7458e81950d5e) (w 0x39c0748145104e 0x51650b82b50232 0x2d7458e86a91231 0x7da10fc4e506b6)))) (q (q (q (w 0x1abc1af88a5182a 0x8ac31386f91166 0x14f44f98b11075a 0x136433b86d100e2) (w 0x208c413856d0fba 0x202407380e901ca 0x46410f84e505d6 0x1ea4637422b828a)) (q (w 0x2bf42e1853d0b06 0x1c3c28681470eba 0x11bc1ce86850da2 0xd1c2f785b10b9e) (w 0x1394072843509b2 0xae61158603028a 0xe3e44988bd0725 0x1dfc2648b9f118d))) (q (q (w 0x1f7c1c7864f13a6 0x1f2c26c87e9068e 0x39411586030572 0xbac404811901d2) (w 0xfc06b814509ca 0x310a06bc05f015e 0x1f0c5c181458bfe 0x512115cd010936)) (q (w 0x87c5c18a170f6a 0x46401f80d70456 0x224c0f7405f80be 0x10d4286870f117a) (w 0x14f45ef40d789ca 0x1c3ec8023028b 0x35c087811716da 0x10d4286871312a2))))))) (q (q (q (q (q (q (w 0x1e27287f508e6 0x6543f986030951 0x1fec3d684d9000e 0xdbc26440078f0e) (w 0x1dc43018347186e 0x35c0ca81930fe6 0x1e1c3fd87ad09b2 0x1c3f8811901ca)) (q (w 0x17c01f80af142a 0xdf41ab8a7c800f 0xad42de403f8702 0x21ea02fc2eb1012) (w 0x14f438b40d7800e 0x1a0408941ef80e2 0x11e428641138d8e 0x44c36d871b13e6))) (q (q (w 0x10d40ca828503de 0x20b20f7c53d00e2 0x1fbc0f788cd0952 0x21842eb84731916) (w 0x8ae3eb84d90f0e 0x322c1158b8310ed 0x1c05780d708e6 0x2541a982448457)) (q (w 0x75c61780bf0c96 0x84c1248291033e 0x18ac3c28c37014e 0x1f5c02e806100da) (w 0x21840ca884510de 0xd64592897a833f 0x1c6c5d382f306aa 0x22644498a190d8a)))) (q (q (q (w 0x193c32a86570cb2 0x464437819f029a 0x6540f48877056a 0x1e1c50b882d10c2) (w 0x1b5c637419f89b2 0x17bc0bd85cf07f6 0x233441683470fbe 0x7bc26c87d70bae)) (q (w 0x3a443b819f0fde 0x35c3c3886101ce 0x8ac40c80af01ca 0x35e06b8a13000e) (w 0x1e84003c007100a 0x8ae228847c833f 0x191c075424589d2 0x2faa075c7930c3a))) (q (q (w 0x10c42cc85970aaa 0x2efa15cc9fd182a 0x1144e1439388a6 0x18e1d680630902) (w 0x3ac08f845308f9 0x14f40118c00823f 0x224c031811e8993 0x18e14284c909ca)) (q (w 0x18c3988b1f16cd 0x20e43cf853d086a 0x1e1c3cc8cb90f16 0x2bc0cf87a505d6) (w 0x33dc10f4063800e 0x1e942398a170f22 0x2be3c787870f32 0x2ba066c0cd01d5))))) (q (q (q (q (w 0x67c003878d00c6 0xd840e6897e800f 0x67c509800680c7 0x10d41428cf0800f) (w 0x3ae05080c0815f 0x47e1f584150021 0x2a3a0cfc11d12b9 0x309c38c43eb8d1a)) (q (w 0x17442b28c528993 0xb6a29cc5ef0be6 0x6322aac1f7126a 0x282458b45658a22) (w 0x224c647456d8292 0x524328864f1212 0x14e626c85388b17 0x11f416a844f13d1))) (q (q (w 0xd1c29c458d916a 0x61449c818c8a73 0x1e022dec0a71656 0x16b443f464780da) (w 0x224c4de8b848daf 0x194432789091132 0x1ca6667814e8e2f 0x15f423288ab0b85)) (q (w 0x34042ae8afd0a4a 0x139438b87b68f27 0x1b43c247178232 0x1ea608282e28f4f) (w 0x1aea3d9ca631825 0x1a745d347df893a 0x203e52487b68d3b 0x52a1ecc3d90735)))) (q (q (q (w 0x9bc1bf481b81ca 0x70c110426f86ba 0x20e60948a669067 0x1eb243fc1e505f5) (w 0x97c299488d9572 0x1c1638284bc9157 0x2f92039c07302a1 0x19426a48b580ca)) (q (w 0x22f444982f69173 0x17dc12b857885ef 0x23361608b06918b 0x28ec2cc88c303ed) (w 0x1c32461c28700de 0x46c35948dd8032 0x15042a18bf68d67 0x3a4073862c91e7))) (q (q (w 0x14e630385389207 0x32d20dec10b0379 0x210c4fb49398262 0x114c47b48438f0a) (w 0x82e15b820a91ef 0x291a434c28710d1 0x2524299436786ce 0xe9c29549458a62)) (q (w 0x9741004949838e 0x17fc30388288403 0x190e321869092bb 0x23ca348c9c7186d) (w 0x53a479c863086a 0x2fc24bdc6590226 0x15f429849998aba 0x270e2e18468937b)))))) (q (q (q (q (q (w 0x17723c9c5ff0f25 0x2f824e3c2bb146e 0x12fc28b49d3839a 0x14f454b49d989e2) (w 0x27ae0cb850c93d3 0x15f42428987133d 0x261e299853705fe 0x3a44e987b905e5)) (q (w 0x79a501c2b501ce 0x2856299853100b2 0xc0a1bac26706e9 0x159c5f8405980b2) (w 0x149c11e8bb89437 0x14ec0d489ce9457 0x53400d8148939f 0x28ee30d85f28037))) (q (q (w 0x5ae2e8833502d5 0x21922e8c32d19e9 0x42c5864a45838e 0xe641cd8486948f) (w 0x230e21c88c29493 0x156e34687250ab5 0x2b2a392ca9f0d79 0x295638788bd163e)) (q (w 0xca41bd4a67979e 0x29ee0c8865294e7 0x1a722a4c02d0a91 0x15f44cf469d856a) (w 0x6a400785370a66 0x6a466587cf01f2 0x2e6a3c4c789042e 0x149a007c1a9001e)))) (q (q (q (w 0x10bc47d4a8f834e 0x1eb41a0888c9527 0x2a7e0d386e0911b 0x120255ccc75152d) (w 0x190c1454ad38756 0x190e1af890e8517 0x243e0ca82851509 0x1462542c4cf08e1)) (q (w 0x161c66543ed87da 0x146210bc2170352 0x6441c04ae7897e 0x133c5234afb8512) (w 0x11442748bca948f 0x3a407384bb0c56 0x4ec4924b0d8dbe 0x17cc4b2833a9627))) (q (q (w 0xad459c45eb8bd6 0x14c413185848be7 0x124c2364b1b8a6e 0xe642c38b1a963b) (w 0xe32590c21707a6 0x11a21c6c3870baa 0x138c47d4b258922 0x264a59cc4b9096e)) (q (w 0x2e7c29589938476 0x2a1624e8a8496d3 0x25a25b6c5a908fd 0x11444f64b6f924e) (w 0x2c6407b86ea96f3 0x11545a0896b0926 0x39c3104b83896a 0x194e0cb8652970b))))) (q (q (q (q (w 0x2e26484889f1855 0x143412683551671 0x2ce61c0837d0a1e 0x26363eb89391319) (w 0x201248bc075122d 0x2ce45024b8f837e 0x317c482881d04f2 0xc7c43d884510de)) (q (w 0x196438d86570d8a 0x2e5a59cc119029a 0x18344fc882d0d1e 0x10a42178877140a) (w 0x195c3628b39086a 0x21540388119029a 0x16ec24d849310c2 0x21ec422886f0b7e))) (q (q (w 0x2b5259cc7ef063e 0x1f5c16e8afd149e 0x21ec3d28b391032 0x2074142893685bb) (w 0x183c43b882d0a7a 0x16ec16e8861128e 0x21ec038831f035a 0x317a16ec7ef0f4a)) (q (w 0x21ec16e86a5032a 0x2c1c41642dd8f4a 0x7dc3a883531482 0x19f438d84b505e2) (w 0x195432c846f1132 0x2a6c0a6839d0c9e 0xb0415f88190232 0x1f5c17182b30b6a)))) (q (q (q (w 0x24de43b843500e2 0x24da519ca3303ed 0x126c43088770a7a 0x223a49bc49310aa) (w 0x143a447c4e30756 0x293e2178a418972 0xb0457e857f1065 0x1f5c085893705c6)) (q (w 0x1fbc24d8861035a 0x281c50748338f4a 0x2bf45838267199a 0x42c171860d0582) (w 0x64c4168785138a 0x21843eb8833032a 0x26f2419c7a50936 0x16fc43d4937875e))) (q (q (w 0x2e3c16e8833138b 0xb7643d88050166 0xa1429e83290aa9 0x1804416887710fa) (w 0x3944a1860f0c16 0x16322aac7ef035a 0xb3c42a851709ba 0x12d440e814312d6)) (q (w 0x224c4df86c305b6 0x19fc33e89091712 0xca40fb86790cee 0x21dc43e82850a7a) (w 0x183c3058601105a 0x15544a180710936 0x1e943f781ad00e2 0x21f41948b888287)))))))) (q (q (q (q (q (q (q (w 0xbca167c4b509b2 0x18342dc455595b2 0x203e15a880e8b1b 0x1ca2419c1ef121d) (w 0x1492394c1950652 0x119c474490f847e 0x3342474c2cd0066 0x186457e894382c6)) (q (w 0x20ca507c8610bae 0x21845078a050a7a 0x20ce3d28071105a 0x1ca40f7894310ed) (w 0x20cc3a3887d15fa 0x243c23283a302f2 0x72411f823b047a 0x21540a18861059a))) (q (q (w 0x6b441688e90926 0x5e63f787a500e2 0x33623a3caab0f09 0x11bc22b85250abe) (w 0x194c3a34833874e 0x131c26b86bf0016 0x7bc43b8833059e 0x1c443087290652)) (q (w 0x1c43e41ef8f4a 0x5e4015802f03de 0x124c42a8143059a 0x1fbc0d6882d11d2) (w 0x32420b80be82f3 0x19ec504814c83df 0x33444b442cf8232 0x131c26b841795fa)))) (q (q (q (w 0x50c430846509b2 0x11bc22b84168e53 0x105c4c98b7e882f 0x157c292441790c2) (w 0x1d1e14a89788abf 0x1d143c28aa50192 0x24ac015802f0a9e 0x6b43eb8a6f0a4a)) (q (w 0x1fbc43b853d10c2 0x105c1e783a30abe 0x23a40a182cd0f4a 0x2154003872902f2) (w 0xb3443d89c50926 0x5e619485e48287 0x105e142853d1571 0x50a2f2c28514e5))) (q (q (w 0x21ea0a1c87b0166 0x10a446847298166 0xef40a6474589c6 0x22641b288ba877b) (w 0xb3c0a6832d0c9e 0x206403682b50232 0x24f43c28855034a 0x21bc3eb82a703f2)) (q (w 0x16ec41687a5035a 0xe140dd88c6834b 0x2e1a1b2c7d703f3 0x138c0a4801b0082) (w 0x2e0c42a8119059e 0x228428684b709ba 0x21144378435134a 0x195c34c88931132))))) (q (q (q (q (w 0x20ce33d86a111be 0x26340ea802b0409 0x8ec4bc88331032 0x1f5c0d28365063e) (w 0x183c43087a5035a 0x16ec416860d10ee 0x24e40538b0a834b 0x2064421890b12f2)) (q (w 0xd963c282a70fae 0x231c053897913ed 0xac01781b9017e 0x3dc65f4833854e) (w 0x16da421c9910dd6 0x6140c580dd095e 0x1d4375845902be 0x226417981cb121a))) (q (q (w 0x29c42a86990232 0xccc4bc893d0cf6 0x210c46389f7063e 0x1e141b282b51066) (w 0x180c43081a50326 0x1f5c41688d90c1e 0x1ca42dd87a5035a 0x1a9206ec87b0286)) (q (w 0x4e437541a5832a 0xcc58e43658266 0x19ca257c455006e 0x53400d80e70082) (w 0x195c020c2f30292 0x1a6435088991126 0x215432583590cf6 0x1e94422810f06ca)))) (q (q (q (w 0x4640204359856a 0x1a644498899056a 0xe0412686a10cae 0x19ec48486bf06fa) (w 0x11a2020c7a5108a 0x13e443885c309ae 0x124c22a87c909f6 0x6b41ac804110aa)) (q (w 0x3743d281a503d2 0x6ec4c688190e52 0x21ec16e81430382 0x11a427d85c28083) (w 0x11541b287c90966 0x21520d2c4d90926 0xca443e81a5000e 0x21ec06e81c10082))) (q (q (w 0xb743948143059a 0x3764638c1a8083 0x50e298841f090d 0x69620d841f0919) (w 0xb7603080450299 0x2a02ac0551585 0x110a1acc4d7098e 0xc944e943658996)) (q (w 0x5cc188817a8887 0xe1c55b86128623 0xf761ee83a0891b 0x11aa325c4f90b85) (w 0x3fc54246a5898e 0x11ac01687428e53 0x133c3948aed02aa 0x1d0e0e589108e53)))))) (q (q (q (q (q (w 0x246a3c2c4e5155d 0x18642c2801f1752 0x2eca421c41f1636 0x211608c889313b6) (w 0x1a438c3a31679 0x2a6a401c8030166 0x144c62b48a1821e 0x124c3fc4485890a)) (q (w 0x2922289c5bf1006 0x122624481390266 0x1522401c2a712ad 0x704293852907ea) (w 0x234653385128a93 0x2e6a474ca550a25 0x23fc1a183330a96 0x1dc415389171642))) (q (q (w 0x234425a88e915ca 0x24f405987f90f1a 0x7c60f885089217 0x2b8a013c0271349) (w 0x13ec325490f91d2 0x244621a85908c97 0x200248dc5bf1001 0x1cfc44449398c3e)) (q (w 0x250e0b1818a8e7f 0x27244d8829712f1 0x14f413d859892af 0x242c4198802931b) (w 0x1a14398898d0fb2 0x12e45728b570ee2 0x1e3427288d111d2 0x1ff4249849f0ff2)))) (q (q (q (w 0x1fd451b891b0f5a 0xd7c400851306c2 0x24e43ff8435100a 0x12dc270890e9007) (w 0x2ed2419c8010a26 0x1fe43c6890b8756 0x1d844a68493093e 0x144c2b984e71596)) (q (w 0x20cc401490f9002 0x246c49c87ff121e 0x46439f4803900a 0x1fe43c6883389ca) (w 0x246c2898493093e 0x200e40088051006 0x18d458481e511b9 0x11ec08783ab0602))) (q (q (w 0x18d63fe87f508fa 0x11dc14f89f30fb1 0xa7e3fc87ad021e 0x14f45ef80230295) (w 0x1ce458487d900ca 0xa7c24083a90756 0x25344a8836d0c6a 0x12dc3b387610cb2)) (q (w 0x139446888890972 0x144c3fe87f50ff2 0x10d440187f11002 0x19649c87ff100a) (w 0xa7e40084931235 0xa7c032849f0f19 0x2e62032c91b1002 0x7c1808533026e))))) (q (q (q (q (w 0x167c1e78b1a8c6b 0x175c09b81310e1a 0x1fc403283530c6a 0x144c14f89391006) (w 0xd0c58346359002 0x18d417e84c9058a 0x1e344748ae50ee2 0xa7c3fc84e5093e)) (q (w 0x1fc448d88050f5a 0x1941a988011006 0x1944e587fa80cb 0x1d1c3a440659002) (w 0x298c2f6429f935e 0x5840b845ed852e 0x1c362e1855e8c6b 0x123a1dbc3b70a1d))) (q (q (w 0x18431347478276 0x1154243474980ce 0x181c2f644878926 0x1dc604c83fc8bdb) (w 0x14222fdc8c50bf5 0x122a3ffc4e70852 0x40c532448b876a 0x1f2406a83988207)) (q (w 0xd92243c4871682 0x131c4b743658c22 0x200e36483a08f93 0x2d22462c4c71935) (w 0xf741e148d18326 0x28406243c3878a 0x1e544bc89f487bb 0xe9c53b4295852a)))) (q (q (q (w 0x2c64243896a91bb 0xec2243c4550926 0xd6c59d43b18272 0x243e5b8846a91d3) (w 0xdfa48dc2670b09 0xf9c347493986b6 0x17742ef84eb17de 0x1d6456e8acb0bf2)) (q (w 0x171434c8637117a 0x26460748b8492df 0x2ff217bc4e505ed 0x6124c9c79506d2) (w 0x58418180b18162 0x2441fe49af858a 0x117c49f4091874a 0xafc18682e288bf))) (q (q (w 0x26c406f88869363 0x35444340d981b2 0x16dc189831714e2 0xb9a06cc2bf01b2) (w 0x149c12180df81ea 0xafc0f082210386 0xbfa4d8c0d90026 0x3564d882bf01aa)) (q (w 0x2844110813112c9 0xafc00980d901aa 0x69c10b8aa28027 0x16ec41f40d58fa6) (w 0x16ec3e740d98b36 0x157c00847d38b36 0x16dc22b89658b86 0x267c02b8303062e))))))) (q (q (q (q (q (q (w 0x2bdc11082bf0a5e 0x14be2be800f1522 0xe5a4b0c1e512c1 0x25824d8c52910ca) (w 0x7944d8859b0b76 0x3c009852f0a6e 0x7944d88a810a4a 0x3c009852f0a6e)) (q (w 0xe640e389b08a5f 0x4c299853103ca 0x2c843764961801e 0x27164d881c70ddb) (w 0x79429b8057115d 0x3c00982bf138a 0x14be4b0852f12c2 0xe6429280d90a61))) (q (q (w 0x26c44e281c71502 0x1f4c29940138026 0x6a410b87cb151e 0x2c12009c01301b3) (w 0x14bc00981a9876a 0x85e10b87ca8027 0x16121ccc6d91039 0x2e32297c54d07aa)) (q (w 0x8642c246d98386 0x4b60968a3e8f97 0x1f4e054843f0185 0x1492457c5c30a49) (w 0x27a21fbc3fb07ee 0x102452e89f10daa 0xabc06144098f3e 0xabe2b8878b0812)))) (q (q (q (w 0x102648382190a99 0xd2a36ac2c50ba9 0x1ca1a0c3410c12 0x112428d4073824e) (w 0x143425b866a8697 0xbca335cb330a16 0x2b2a4b0c2f1188a 0x62a12bc88904ae)) (q (w 0xda40b5418b82c2 0xda622b87c882d7 0x156a3d9c6070f65 0xebc0a1455b8a82) (w 0xfae2a183ea8287 0x1d023a2c3ab0e89 0xa0c03543918722 0xae629e82b880d7))) (q (q (w 0xc4411dc23b02f5 0x2e7c188474184aa 0x5a41b347c98f82 0x287a0b4c5d312f2) (w 0x2c376432b8656 0x26c60b1815f06cf 0x17ea4e2cc051759 0x302439783cd09d2)) (q (w 0x171c25285de93b7 0x27d6049817693e7 0x28261b788c712f2 0x13b2507c0f716a9) (w 0x2c545d3847d080a 0x101608c88991126 0xfb627a83ed136d 0x882276c449157d))))) (q (q (q (q (w 0x22024dbc2c5184a 0x13c45734a1f8676 0x260602a8980947f 0x4fe436813f05e9) (w 0x261a17ac99f1635 0x12145d4498783b6 0x16fc39c890d0836 0x24360ed82c50a66)) (q (w 0x1bf648686fd1891 0x193c32c871b05ed 0x14f430f8874921b 0x267c02b893a9493) (w 0x241c20d826104ce 0x29964cf8ac294ab 0x26a2533c57116f5 0x55437481030b6a))) (q (q (w 0x12fc464410382a6 0x414081415388ae 0x40c24f88788207 0x4163638b3a8207) (w 0x53a0aac0711109 0x290225fc149116a 0x138c26f83cd085a 0x139412b442d97c6)) (q (w 0x22163ca8aa88dd3 0x2f4245ac3ab14fd 0x22dc17848c989ca 0x11c245bc8991126) (w 0x6b455649a9874a 0x25cc0fa8bc90396 0x23a2520c07112a2 0x1c6a474c7670d8e)))) (q (q (q (w 0x23bc3744105820a 0x237c17b4a7184de 0x2d2a17bc6bd0d8a 0x290439a48e991d2) (w 0x10d457e857116ce 0x2892520c53d050a 0x29c4191802103a6 0x19d44648195097e)) (q (w 0x324c3ec40018002 0x27f458487490002 0x143421483cd0d1e 0x1a044a688df11ee) (w 0x12dc25c86c70cb2 0x2b243b387610eca 0x1fc457e8571172a 0x20142e288c909ca))) (q (q (w 0x1fd43fe87ad0ff2 0x1fec3c681950a26 0x24f403287f30d46 0x24c3ad40018166) (w 0x14241f085da80cb 0x2cb444241d38972 0x144e2a9898c87c3 0x154e2e98c25190d)) (q (w 0xa2a3adc1151911 0xa2e2c885970452 0xc72000c0011001 0xcf4000431d8ba6) (w 0x1eb61f189dc8f1b 0x205a3ecc4b91445 0xcf457a47f1953a 0xc2a19ec36f118e)))))) (q (q (q (q (q (w 0x17362e682bb06be 0x1b443988723078d 0x236443a8685086a 0x2bf42dd861f0ae2) (w 0x21e4351885f06ee 0x1e8c3f680711492 0x40e3f888790206 0x21e4081893d10a5)) (q (w 0x1fc65b982e88207 0x1fce4bc82951865 0x25e219cc4c70671 0x25e20b7c16f15d6) (w 0x158c1fe47f586de 0x231c0c54563888e 0x20923fcc7950542 0x4c00047fb8e1a))) (q (q (w 0x2006097848a8ffb 0x42c19f88cd05c5 0x42407b86ec900b 0x22162e288be904b) (w 0x2e2a45fc7b91565 0x2c5a466c5d111ae 0x1abc42348d9864a 0x6242108184908f)) (q (w 0x13402583008843 0x28b415183848097 0x9aa4c6c36d0252 0x28020efc1df0146) (w 0xa5e14b8ab712f2 0x118c57e84090b6d 0x16fc307880d1636 0xca415988070b76)))) (q (q (q (w 0xf4407282db05ae 0x42338969079e 0x2dcc40b81ad037e 0x2c7c53087670c6e) (w 0x205c40688190b8a 0x202c30f86030c1e 0x16fa204c5bf0b76 0x119c29249dd96e6)) (q (w 0x182c4068afd0b36 0x1862305c5bb0b7e 0x16ec2df860b0936 0x127c00344098812) (w 0x16fc4ee81bf0812 0x18342c244099016 0x28060e48c7293bb 0x2b6c2c284231021))) (q (q (w 0x90c66e4a258426 0x1a121c88b0a4e 0x127c249880b069a 0x126c406488b8b7e) (w 0x292602b818c901b 0x25e2406c80d0b7d 0x28941fc8b9b04c6 0x2d343b982a7122e)) (q (w 0x2e54272876511be 0x183440c84091026 0x222c40b87b10b76 0xe0c4068afd0ae2) (w 0x124c405849f0f1e 0xacc59144098b7e 0x6fc2a985b70002 0x22bc31b8461035a))))) (q (q (q (q (w 0x166c3b385250a4e 0x206430c8b950afa 0x13fc44588170f62 0x202c4068afd0ae2) (w 0x102440385bf0926 0x253436b82d28813 0x2e543b387610c6e 0x102620485ba8aa7)) (q (w 0x177c29384b50e81 0x1864194859b0c16 0x171420484ff100e 0x15c45ca875f113e) (w 0x205c40c800115fa 0x8ea305c80d1116 0x149c5dc8a2b08ce 0x177425a854f0a4a))) (q (q (w 0x14f4488423b8bbe 0x204c11d8bcf0bb2 0x1f6c2df860b0c1a 0x1d8c39b85c50812) (w 0x1d7c44f876511be 0x206457e8571172a 0x16ec406888b102e 0x8ec249880a8477)) (q (w 0x1c8c3ae423b8b7e 0x2bf42b884350a7a 0x88416082e28c17 0x204c2bf8af7066e) (w 0x1d8c4a887370c16 0x1c440c8b950ec2 0x124c085878f1016 0x205c2df87b1093e)))) (q (q (q (w 0x203457e85711116 0x8ee11d84090fb6 0x301c5ed826f0d19 0x242445e86c513b6) (w 0x193c32b890d085e 0x6540a78ceb0ca2 0xfa204c4e500e2 0x276a01fc26f185e)) (q (w 0xbdc45e88df1666 0x18b401f86bd0d8a 0x102407480e70c56 0x124c42984e504ca) (w 0xbde0ca886b1082 0x2a0420481a910a5 0x131c2358a0f01ca 0x15c417b88af08ae))) (q (q (w 0x21ac420857d0b0e 0x166c292852710fa 0x4c0008afd0b76 0x26dc4c342f78fda) (w 0x1e8c17b85bf0813 0x35654880d50166 0x16ec2ce8c9d0811 0x79460e42f79522)) (q (w 0x5e454083530813 0x4c00082b3058e 0x2b1435e4179835a 0x4c417e835316ea) (w 0x17140bc8af9072e 0x149429380370082 0x65457e85710b36 0x5201bc0130002))))))))) (q (q (q (q (q (q (q (q (w 0xdc2dd417988be 0xdc249800e806f 0x149c2338740806f 0x177c2a784b50a4a) (w 0x2e543af889f15c2 0xddc24f87a50b8a 0x15c45b880010652 0x2bf417b80370026)) (q (w 0x1f8201bc5bf01aa 0x39c33640d59482 0x13fc518445f85aa 0xde01b83770b3b) (w 0x854109852f07ad 0x2ee2297c0131402 0x105422546d78ade 0x1ce42428c8a8ee7))) (q (q (w 0x354242c1db0b7e 0xf5c17c86ec81ab 0x84c5dc85e30bce 0x6a422a81430b0a) (w 0x4c24284931356 0x1e5c06a884e8287 0x50c0098037000e 0x8ec01b8afd0166)) (q (w 0xde11d80371426 0x2a04163845d0b6d 0xbdc2df40d58352 0x24c31282208287) (w 0x29bc233817b02ea 0x25b45c041a9954a 0x131c3ba81a9063e 0x1d9444f88df15ca)))) (q (q (q (w 0x207c5ca84e50ebe 0x115c3da85710926 0x171457e857d0ff6 0x16fc41687931056) (w 0x4c54880b30f22 0x187c01b8afd0286 0x1cdc30541a98476 0x1d843b1895105ef)) (q (w 0xbde50c82f688bb 0x1c422e8b951059 0x2bf42b884850fba 0x504003882b104e) (w 0x2cc3c845e38026 0x24f440f45e38bc6 0x6a401b823b0bc6 0x167c29783d2806f))) (q (q (w 0x277448383cf160a 0x14be2dd8603042e 0x99c29b8409133d 0x124c29781e10b06) (w 0x2bf437e84098b7e 0xbd600482f48a5f 0x25a411f81c9079e 0xda2cfc5250a52)) (q (w 0xde11d81a90a5e 0xf5410a854d07ad 0x7944cf86d70dda 0x14cc29883a3074e) (w 0x187c00984090b3e 0x6a649e85bb0c06 0x14a411f84af0391 0x21b2204c0130a4a))))) (q (q (q (q (w 0xa14038853d0dde 0x1f8c42d88210f32 0x72c1d485bf092e 0x6a407c85330a62) (w 0x10ca07cc409073a 0x2ee406a8213120e 0x2df206ac0130a4e 0x84c483443388b6)) (q (w 0x10cc30086d71636 0x16e40d280d507ea 0x102409d80f90926 0x35611d80370026) (w 0x28c207cc5ab15c1 0x6960d485bf0936 0x8ea204c6a310bd 0x126c42441a5834a))) (q (q (w 0x16fc0d280b3000e 0x8ec01b801301aa 0x794071839681ab 0x88465782c50c4a) (w 0x1d0429340e39522 0xe9c61f80e30ac2 0x1f0c233846508c2 0x126c00981a91426)) (q (w 0xc44555835881c7 0x1d643638a7b0ef6 0x954019802b15c2 0x14a4537854f0ac2) (w 0xca42e280e30a4a 0x1f8c410879910c2 0x4c00080b30936 0x4e50984090352)))) (q (q (q (w 0x16fa071c8d715c1 0xdc11d80d50026 0x2ddc0a184848027 0x2c82009c23b0026) (w 0x122a01bcaa511fe 0x1ac45ca40d58272 0x16a407182d48287 0xb52071c3290b5a)) (q (w 0xdac4f340f981f2 0xebc27d848e834b 0x8ee1b68c1c8353 0x9562be83af0a69) (w 0x2dd41b5c8ef1111 0x121650386ea8867 0x122e4308a4110ed 0x16fa06fc2c301bd))) (q (q (w 0x1e9c482449788ce 0xef2257c26d0556 0x81c0ff805d0396 0x21f430c8329095e) (w 0x65416682b5000e 0x1e9408c8861105a 0x12160168484877b 0x80c10382370a95)) (q (w 0xba416082c3090a 0x4c1de800105ca 0x1fbc2dd80b30082 0x8de24b896b10aa) (w 0x241444c81eb05e5 0x534194864f059e 0x1c40ca811910fa 0x415a87a5000e)))))) (q (q (q (q (q (w 0x25ac42a82370166 0x125c009882d10c2 0x127c473846a83d7 0x2e5c1ed868e877b) (w 0x2bf44fc831f19a2 0x16d422b8a0505ce 0xbac404846b0b82 0x195c362888f10de)) (q (w 0x4640ca8071029a 0x215402083bd0f4a 0xb9e2c3801312d6 0x24fa242c57d0b85) (w 0x121457b82210582 0x11843eb8afd0afe 0x137c11542e785ce 0x1e94173848a8457))) (q (q (w 0x125c11b81eb077a 0x1a8c416804110c2 0x149c5cf8c7283d7 0x1042df8467142e) (w 0xa3c0ff423783d6 0x187c11b41ff83ae 0x11942df41eb83d6 0x166c29341eb83d6)) (q (w 0x11542498468846f 0xef60858abc85cf 0x7ac29444858002 0x2d843f840418082) (w 0x7ae29385290746 0x2bf442285711965 0x2b4c584448b8026 0x2c1ac89a8892f)))) (q (q (q (w 0x137e1948b16895f 0x33ca297c1bf03d5 0xeb424045618512 0x171c0f8459f823a) (w 0x161c2ce45a9896e 0x1dac3b3459d8bae 0x149c2b881ad0bee 0xad42e2854f15fa)) (q (w 0x8ca2dcc4e50026 0x6640d9808b0502 0x2d5c28686670c5a 0x237c2cf8393079a) (w 0x1d5c25c8893010e 0x1774068874d0eaa 0x20242d485b9110a 0x13943cd801305d6))) (q (q (w 0x1652045c4350b8a 0x1cc40d9c38504da 0xd4c5ab80870ae6 0x8ce3cd82eb1012) (w 0x9b41c2891b15f9 0x161c1ff85730b2a 0x1652140c4350082 0x23ec333857504ee)) (q (w 0x237c2868281079a 0x22243b187650e6e 0x34425b84b90466 0x1e6c00982eb1012) (w 0x10d402085c509ca 0x17644c240d186ee 0xc7c196832501a2 0x1042e284e50116))))) (q (q (q (q (w 0x1fc2045c377086a 0x22c00080d1837e 0x8ce18f859d0b7e 0x16fc24d859d0f31) (w 0x166c2f48b6084ef 0x6fc06883a30a4e 0x1e642dd8afd11d6 0x9da140c5bf0936)) (q (w 0x1e6449e87970116 0x30b2045c5bf0936 0x87c3b380450236 0x1e441ad8b4b0e16) (w 0x22c3cf860d0082 0x400382b50f46 0x1e5c24d87990502 0x202449e85bb0b7e))) (q (q (w 0x1160f4801305d6 0x1032045c3290166 0x1e7c08581b703ae 0x22c00080b304ee) (w 0x344003408b86ee 0x1143d18797063e 0x22c059893d0b7e 0x1e7c11987a28117)) (q (w 0x183c3068a170f32 0x16ec02287910f2e 0x11604580b3127a 0x14ca045c61f0f3d) (w 0x8062a582210402 0x277a119c6a30f31 0x28c2104c8cf0412 0x127c11942778b0e)))) (q (q (q (w 0xa0615a8bf48467 0x12941f3840b0411 0x16fa104c8ed0bf2 0x82457042338466) (w 0x1d643b3899713c6 0xbac40485c50502 0xcb422142098652 0x2932140c2eb1012)) (q (w 0x297429283a30ee6 0x50c491854f04da 0x281c2b884ff09ca 0xbac2398afd1976) (w 0x14f421a85870026 0x8cc02280b30f16 0x285c3d1808b0082 0x1e5a045c0b30f22))) (q (q (w 0x22e059808b127a 0x1cc445e8b4b0081 0x1e5c009853d152e 0x1143c5808b050a) (w 0x50e1198afd0ae2 0x1e72136c4570d49 0x15f408583390e1a 0x2bf42bf8789066e)) (q (w 0xd6c10480010466 0x1e2c0a1879f0082 0x22c2eb80450026 0x8261ad82088287) (w 0x20a1c0b30285 0x24f40a1440b85c6 0x8262eb82088287 0x14f44e0805d055d))))))) (q (q (q (q (q (q (w 0x6b413483a9073a 0x161458d85251256 0xf3c2b3897107ee 0x8cc57e837709fe) (w 0x16ec2ff879f050a 0x1e2c04581430f46 0x106c4c042af808a 0x247c26e894287ef)) (q (w 0x9a414284350a7a 0xd6c1ea85851236 0x1043c585ff0f3e 0x15c400980450116) (w 0x1e8c2dd823315fa 0xfdc3ce41438286 0xbac57e82af0286 0x4c02283770466))) (q (q (w 0x271a022c0b30116 0x22f444f82f1188e 0xdec35e86bf1132 0xd6c2e282eb1012) (w 0x2e00583d88117 0x22a0a1c57d12c9 0x441b3408b850a 0x134463f84c30467)) (q (w 0x5600a8232855f 0x1144278a41103d 0x5cc046844c8467 0x32121b3c0091362) (w 0x1d9c3b086af129a 0x11408c835b17f6 0x211c3b3437b8026 0x4641ad8bfb06f6)))) (q (q (q (w 0xdee2e28013008a 0xa621ecc92d1135 0x285453280830822 0x15c452285311756) (w 0xd6c035877b06f6 0x50417587e30082 0x212408c88210002 0x216c00980450926)) (q (w 0x23521bdc5bf0936 0x23ac0df8c87061e 0xdec068caf701a2 0x126c42d87c30002) (w 0x284c204430f8b7e 0x16fc24d885b061e 0xdee1a68000861f 0xc3c2df849b04ee))) (q (q (w 0x14cc4978a1484ef 0x14dc0e58554861f 0x1c429e830f14aa 0x85c17581bd0fc6) (w 0xcfc08c847310b6 0x6b400980450c3e 0xcfc17182b3077a 0x6f600082770216)) (q (w 0xfde29b8a550a65 0x430f852f0b7d 0x6f424988488887 0x6f613b89cb0b7e) (w 0x1cec3408a9507ed 0x139c2708a370b22 0x17e43218acb06c2 0x6b422e84350a7a))))) (q (q (q (q (w 0x40c0f5884f0b8a 0x180c2b880410926 0x7a403885bb15fa 0x11400982eb1012) (w 0x187c0de84ff0b7e 0x124c3f041eb8002 0x7ae0f585bf04ef 0x7ac221ca170885)) (q (w 0x127e402876e83d7 0x8d41608bb1061d 0xcfc1de838505c6 0x187c10b801305d6) (w 0x234424f87b701ca 0x1a1439f864f06a6 0x285c020810309ca 0x464000861f042e))) (q (q (w 0x11422181bd03d6 0x1a1402041038026 0x7ae0de80450026 0x1f743f688c90081) (w 0xd340f5864f122a 0x4c08c81030002 0x2d5a0f5c1bd008a 0x2f3c28984b9096e)) (q (w 0x2c4439f870f0e62 0x202402084e50d0a 0x208c009811905d6 0x1f7429e843500e2) (w 0x1140de81eb032a 0x225c45a42358206 0x209a171c4e30756 0x40c0f58195046a)))) (q (q (q (w 0xce211ac1bd008a 0x32ec2bf8143066e 0x4c175823515fa 0xd3441587b50216) (w 0x7ac0ca800108e6 0x7ae0818045037a 0x16ec00780d10c31 0x13fc239834d0206)) (q (w 0x7ac00085bf037a 0xb04312831c81a3 0x50c19b822108ae 0x2bdc57e8cbb0afe) (w 0x4c17584930f7e 0x3440de85bf0002 0x16fc249823283d7 0x7ac13b81bd0206))) (q (q (w 0x112068c0d10b7e 0x8dc57e41eb9482 0x42dd81bd037e 0x1bb211ac0d10467) (w 0x2ea430c83b511fa 0x160c5ce8537040a 0x42c0db81d704ba 0x6f427f81b795fa)) (q (w 0x34400085bb0206 0x8cc0db40d1846a 0x6f427f80010b76 0x2bf40de41b78206) (w 0x107c02a81868467 0x246c48383150846 0x344119826706ea 0x4c1758103036e)))))) (q (q (q (q (q (w 0x61e1f9855e80ab 0x61c0bc80110015 0xb0402a85b708ae 0xc5418b830d0002) (w 0xbac2be837501a2 0x40c06880550026 0x28da005c1bd15fa 0x190c02040118ae6)) (q (w 0x63a02ac5710026 0xad44bf82f306a6 0x14942f385ba81a3 0xe0c532410388ca) (w 0x115c4ca41798012 0x2c6c1318c60830f 0x25f20c7c5851262 0x8840ee83d308b2))) (q (q (w 0x63c20d85830a6e 0x29043f08c630382 0x1efc2dd8603103e 0x21243c9884f15fa) (w 0x2c16680d70936 0x1f820dbc0450282 0x1aac0ee8a19028a 0x18944be80d1072e)) (q (w 0x160c29b82210396 0x4c20f841b0846 0x213c21a8afd0f7e 0x35c24d88490f26) (w 0x1140a0800b059a 0x11841ce8a2910ca 0x17ba068c1b70a52 0x207c1658603066a)))) (q (q (q (w 0x1f8453281eb001a 0xb3406b801305d6 0x3602281410016 0x1f2c2a58c7d0401) (w 0x21342e78187001a 0x6dc3708a2901a2 0x2bf43c9884f0206 0x35c3df849b1092)) (q (w 0x1140a0800b059a 0x15dc417400d8926 0x40e1248cca81a3 0x2d72006c00d0b7d) (w 0x2d5a0c3c5c512b6 0x166c2a441b78ae6 0x2dd20dec1c10a4e 0x17141ad8bfb11de))) (q (q (w 0x214c57e85710082 0x4c022800b001a 0x7ae49e86a31092 0xd4c0e586e70a6d) (w 0x193c44c88bb05e6 0xbac3f08cbb122a 0x2bf4022800b056a 0x4c49e86a31092)) (q (w 0x1bec23288fe8403 0x160c0ee896912f2 0x6f40c783f7079e 0x342dd85bf0c1a) (w 0x1a8c4248afd0f7e 0x6f649e81eb103e 0x213c0c6845d13dd 0x17142b889bd083e))))) (q (q (q (q (w 0x1c400688530082 0x80408780450fc2 0x6f465d8051003e 0x24f4351884915fa) (w 0x50a00fc01305d6 0x29bc028c4670672 0x25e400f85850b1a 0x1efc00582cd03c6)) (q (w 0x32ec00481eb103e 0x1a8c4248afd037a 0x7e00982eb127a 0x15fc537897900a1) (w 0x7c1fb80518b1a 0xbac0de8cbb0012 0x1efc00582cd0026 0x207c351884915fa))) (q (q (w 0x14200fc93d03d6 0x207c3df800b059a 0x6f465d800903d6 0x24f4351884915fa) (w 0x2892028c01305d6 0x29545a18a010ff2 0x32ec00480a100a2 0xbac0c98779037a)) (q (w 0x2c16680450026 0x212457e87bf001a 0x24f40f5881f0d46 0x235c58b401f803e) (w 0x183c3a540518bba 0x2c18f83291046 0xbcc16e86728287 0x1d6407386af0cb2)))) (q (q (q (w 0x1f940a189e300a2 0x20242a3820f10ae 0x46400682b505d6 0x11400f800b0026) (w 0x7ae2e38404837b 0x2264179825117d9 0x39c44e81490c9e 0x332a002c2b5000a)) (q (w 0x340048a010426 0x11cc65d800b059a 0x2600982eb003e 0x10434284e511f1) (w 0x80600f80450026 0x1a8c3f1420f886a 0x15419686448467 0x193c48488bd162e))) (q (q (w 0x19bc4c881490ca2 0x2e6c299803b12c2 0x2e9c17981cb04a2 0x2c15a82eb1012) (w 0x11400f811908e6 0x40c34342358026 0xea402a8b6d0c72 0x1a9c44f85370a66)) (q (w 0x189c35787670dee 0x534030814901ce 0x195c00d82eb1012 0x2c2c382350d5a) (w 0x11400f80130232 0x15624d8b588037 0x208415381f9040d 0x2c194831f0ef6)))))))) (q (q (q (q (q (q (w 0x15422c86ec8207 0x15610b81030706 0x19ec11181ad18e5 0x6c0ee80550cda) (w 0x1b403080e501ce 0x195c0a6814900ba 0x8d435386ad1212 0x3415a82eb1012)) (q (w 0x7c2c380130232 0x2c1078233008a 0x50c07480508037 0x15042a38857037a) (w 0x6c022800b0026 0x161c10b820f0466 0x114c0ae86288037 0x203c0d8805f0722))) (q (q (w 0x1a1c3458a030cba 0x73444982eb1012 0xad408c889905e6 0x40e351885680ab) (w 0x2de425d414991e6 0x18b43818521085a 0x154407386270c56 0x2fa42b681b10bbe)) (q (w 0x1541928bd70b92 0x1c6c2e8819f0292 0x242444f88990e6e 0x194432786550cb2) (w 0x6c038853d029a 0x46415a82eb1012 0x161c0098045003e 0xeac5d0401b8016)))) (q (q (q (w 0xe841e184510eba 0x187429086cb13da 0x177c2a880e70c56 0x17245f48b170362) (w 0x67c02a832517ae 0x227c44c8a190ba2 0x194432786551212 0x1c415a82eb1012)) (q (w 0xf941d041498a7a 0x286439b82bd0b32 0x57614384390a7a 0x2fa42ef85510975) (w 0xc940cd815d0eaa 0x1544460415d8b92 0xb8c2bd89fd0972 0x27b4228815d086a))) (q (q (w 0x1c9c38185210d96 0x189c315861d0cc2 0x67c1af83551322 0xbac4048899174e) (w 0x46429e8071056a 0x5243db80e901ce 0x1d720aec5c9041a 0x67e17184b712ce)) (q (w 0x18ac23e85210dc9 0x12ec1d6845113e6 0x177c36587010786 0x29e42c781f4837b) (w 0x6f430e83ad039e 0x2fa42ef8551033e 0x5743a686770da2 0xbac40483250b92))))) (q (q (q (q (w 0x46429e8071056a 0x5243db80e901ce 0x189c1d683c282bb 0x1b440fa8c150d92) (w 0x202402a89d30cee 0x67e29e807105d6 0x6bc2e889351791 0x67a0dec53d04f6)) (q (w 0x5743db80e901ce 0x52615a81bd0292 0x10d424585031181 0x40c00d801f008a) (w 0x5242a085470a86 0x7c02280130a7a 0x68a0a4c01b0016 0x394602849b099e))) (q (q (w 0x50c4f180510e9a 0x2c009800d056a 0x62a0a1c5470a82 0x210c512854b0846) (w 0xa9c1fb818f06a6 0x208c3be88330b76 0x6540c98afd0082 0x4c3f2814310ae)) (q (w 0x7c239800d008a 0x25344854143842e 0x1d8431c84b711f6 0x1c3c28481d306be) (w 0x20cc1b08b950e9a 0x20242e2868509ca 0x15c4020843505d6 0x161c0a4814315fa)))) (q (q (q (w 0x6c00f80130016 0x16244a0401b808a 0xca45608b5f030e 0x20820a1c5c50232) (w 0x90c1fc415d8d46 0x11644bc80e101ee 0xfdc0ee81d70dda 0xbac2dd860f0a92)) (q (w 0x11cc006800b059a 0x8cc10b8013003e 0x5740a1804081c3 0x4c0a4801b01c2) (w 0x11400f85870016 0x1440f586988037 0xbac40480e3162e 0xbcc17b86aa81c3))) (q (q (w 0x7a403880090396 0x4c08c800b056a 0x2bf400f80450b0e 0x26006801b0812) (w 0x160c0ee8979006d 0x63c1fb8783096a 0x80438781931786 0x10410f86851056)) (q (w 0x2c57e80090fda 0x161c10b80130232 0x11400f84730d46 0x3400d8409086a) (w 0x10410f8a2e8013 0x34005840910ea 0x4c022801f0232 0x262c1c8400d8012)))))) (q (q (q (q (w 0xbac40486871406 0x218a00dc0e90232 0x243db801b0c3e 0x114009801f0016) (w 0x208c00d87b681c7 0x193c34c85d101c6 0x7c009800b056a 0x2324342800d008a)) (q (w 0x20cc1b0835f09ca 0x4c022800d003e 0xb4c0d681fe8037 0x1dfc4fb831f12f2) (w 0xad441387e911a2 0x2c00480130232 0x7c239800f008a 0xe444c58960801f))) (q (q (w 0x18608c806700c2 0x72c2b883ff175d 0x26d45ca89db01c7 0x1bdc01d83ad0eca) (w 0x1a3434383910c4e 0x46423982eb1012 0x74c419836106be 0x1c3c27285c50e9a)) (q (w 0x50e07480e70d0a 0x5261968c4b0bb9 0x4640a180610295 0x19bc343864f09ca) (w 0x1d3434c81490c8a 0xd8415a85c50d0a 0x2324411883306be 0x193c34c800f0c3e)))) (w 0x20cc1a9801b0d0a 0x114009800b1192 0x3e0068009003e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,32039854985043496312889349),(2,17613447460096571324855396630156984339),(3,139100301754455),(4,2039921),(5,2039860),(6,2039932),(7,16711147617),(8,2576175538829833561149505236582446),(9,2039862),(10,131956026753228),(11,657604719426961424),(15,2039894),(19,34155733486817281692606484),(26,7342691439533838475398),(27,990895281846403185),(31,1000352270494106844472881258528),(32,2039934),(34,2039832),(37,104465886683271),(40,37783433354932895636430868),(42,8376897635892745032366347769946137),(44,7342659925882862485639),(47,421967749017621098016838501415330152333316),(49,11437553313092724973609),(50,1085481871016599694),(53,2398355975300804952081),(57,84122572824711),(66,92369178460297),(67,1860056472676393039),(69,21104030014087648528573044235503476758),(72,8707854109071897665669),(77,9150575965740274655380),(79,1216014784571498502),(87,34155733495837676966060064),(88,7600914334117092573328),(89,2039961),(102,108099036849946628),(103,155037179535383),(104,314466089897960461844319952928),(105,113812742463654),(106,118761685926023),(107,9334863232798682423321),(108,163),(109,72543814246061062355009672),(110,869298093719568433),(111,103366241058963),(112,11419185926184075777301080234253493777260662169620),(113,963843994986078247),(117,936828446482432135),(118,18610368442077862137924355328336510980),(119,122060555886739),(124,940927521757171778295085572116),(125,990895282383364229),(129,16710983776),(130,13023838200941087367185),(134,990907379897245829),(137,8782540869556344792471200375939080),(143,1076480171736342663),(144,25994340335139282386731012),(145,136349710737540),(146,1116993323170717828),(150,100617260572807),(154,74961592143371466979074180),(158,1720444884831576111),(159,279793189258058012312113192982),(162,12101573063096387575833),(164,114859316620756203868667949),(169,123709756448921),(170,29319919527894322736472084),(178,37783433354953239219011661),(180,8080543201829485658274),(181,1139516821147631763),(183,58337681410423267391578253),(188,117661570089093),(190,8301732974134400450693),(195,38388006954214600514904086),(206,3456759799952514301659015063176339587286056964),(208,140754468872385),(210,106115154460847),(212,118211594543254),(213,12282257558),(217,911182206595445775052800098384),(218,10330568516987066195975),(219,21103786620225480697436294949592555564),(226,129755526832261),(228,810742502202318980),(232,1324083581899038726),(233,114860939934234693262360653),(236,1000352270494138392211066626080),(239,71938096854073946101915783),(243,819750800968704134),(247,932341889620869256),(248,37783433305411993916276796),(260,38388006963221799769645097),(261,762591013874160361819242381318),(264,1806001728584532012),(269,38388006873149807557795872),(271,38386973832963681350492182),(272,102266259734690),(274,96725429056282854917668884),(277,1540284404982276118),(280,111225344837124888237309997),(285,106115154362503),(289,11611095188),(290,1540300897656692758),(297,14093884496541143916583),(298,132505581248678),(299,1720444885033271343),(301,9445872497404247769250),(304,14362730639),(306,423386195876323335),(310,14698610836),(311,11806488200064071442464),(314,1000352269977598010409617891360),(320,2535563662182935433296210846433284),(325,500914421684389411279827512961182669799440),(330,8117436684477937098892),(331,8892321541560777064596),(332,1085481871150817416),(335,1153027619761176721),(343,131956496638158),(348,65804250032558405567460275649184743465),(359,215419702752330945951726510088),(366,1261029338288168967),(371,136903963369668),(375,14094708658021262041135),(378,131955758317701),(380,14765719685),(389,126035017979635242799349786),(392,76170444067904166254772364),(396,118210654806169),(401,11806488233050628382752),(405,11806479192864682352657),(407,37480611406061045989883948),(411,103915996954786),(412,14698381460),(413,139100905914530),(414,869299743590989972),(416,1139534413736353954),(420,12282405037),(421,9445818456959444811921),(428,14832746629),(434,1085491219751608513),(435,72543666685635768194596997),(436,16779034843),(437,1445725307763671102),(442,1076465876877131958),(444,1387141674538803220),(445,2072628),(454,1153027620096917669),(455,1022576859976990930252071092228),(456,14648255077280829849604),(457,1540282755446136851),(458,445905846972022855),(460,279794096136858633875023380488),(461,950348591616016516),(464,178125984538628),(472,999917328870793351),(475,29319845686869884097708052),(477,37783433305410893599178784),(481,12102523335812036231172),(486,15053020595190753755202),(489,932334193106534532),(491,16778715283),(492,36890438121090861197796418195944579080),(494,936845489248239751),(496,557138911256871092047379021957),(500,128452353245149422426816524),(501,4132570614954423861292),(502,1153045214162247885),(512,178127125389316),(517,103366039601204),(518,16174669990),(519,128452427041132916653998094),(523,34156213124694392430731296),(524,972895731106570390),(528,113812205420694),(537,314474552489441271389002047513),(557,120411020517526),(559,6247145584145743035067464222449670),(578,12953354292),(579,1121518367771648162),(580,999917878961782916),(582,5111781306086673692870038737264802),(587,56826646987983072070371289755791048708),(588,104463672172686),(596,1153060607593291938),(597,129661795582611912733114394),(599,981903479848206469),(601,16980336855),(607,1012719580152844817852717539348),(610,140754468872411),(612,869295344940499094),(617,213310356627460),(618,10330415389651463372805),(621,139104865722574),(623,11363757335096324431892),(630,8892344049661161619596),(649,13577366650331427348521),(654,9445818456959042117839),(656,3309667),(662,1648379043718479921),(668,139104395731106),(674,123324527485173324740878398),(678,138555311210682),(681,2576175537922622588514282166984740),(684,33853944816841031409844268),(685,4575283464424686731308),(688,34155733495845923638968337),(689,76473450412173454421926028),(690,9482639883112631419022),(694,18135916674775919785852948),(695,1135039063399170220),(700,1648379043718479918),(706,131957436039342),(709,232759023736076107084845989908),(713,13577312604388730724400),(719,1540282755446136839),(724,4612122919274396909628),(727,1909593318791725106),(734,554661822141755223577036202120),(737,14631420101),(742,15385156547615750807578),(744,11363757328498919055401),(746,105015844151461),(754,96718677764131257546350633),(757,77380587570808034835054742),(758,1139543209829343394),(761,37781330218940160975044630),(765,115465919361883271978532942),(782,1751936540138848260),(783,16712081601),(784,1769950938648330244),(785,93095405623582556569378866),(787,1787965337157812228),(789,1823994134176776196),(790,1842008532686258180),(791,100617461874836),(792,97866602414227),(793,1499283),(794,103366643581068),(795,3547445),(796,14020088513050473570349),(798,3481873),(799,3514641),(800,106690655276233193636855816),(801,1720444884026351671),(802,1769972931565568044),(803,136349105725449),(804,136354408882380),(805,14967038149),(806,11438305431822816051219),(809,11806353092076122742801),(811,3514649),(812,3547417),(813,3219739),(815,3350811),(818,3318049),(820,115465034093810866958557246),(821,58488567378209363114481932416573603872),(824,3252519),(825,19948973304261589440970756),(826,3350823),(829,1387141674270367780),(830,3481897),(832,3547433),(833,14352044320389790793794),(835,1783483730447679532),(836,14794766178158820032578),(837,1819512527466643500),(838,1842030525603495980),(839,14942340130748496445506),(840,76473450412161357512343697),(842,138003474841748),(843,123616797346970017514979344),(845,12148162693),(846,26296424243129542303227924),(852,3137847),(855,3547447),(857,14647106643980540108804),(860,3350847),(861,1153045214430691535),(867,3547457),(868,3252549),(870,3252323),(874,860288146155643045),(876,112713096667309),(878,124826092304153396034289690),(879,3318109),(881,1878068121400131634),(884,14093884498192760496175),(886,131951194325124),(889,1878069772278399036),(891,3514711),(895,684627416702812184),(898,37480611536681379444654146),(899,1008886589873487968),(902,132505782567117),(907,2576128492271751751310281791447060),(908,104465886970006),(910,508966136084504593),(911,51177427936563469212387987541813526534),(913,13577312605488242360389),(914,1445725307562344510),(916,1013428674287050900),(917,136354073264332),(921,3121521),(923,3481969),(926,1860204907350081586),(927,38388006882169101574660118),(929,116010758881319),(930,436896997912608790),(931,999917328870719671),(932,1787965337627672585),(935,34153925476212827893211156),(936,12987016787981905698841),(941,1261038133911388167),(942,12101573076292473487368),(950,31435650392705808942235656),(952,8707854109071898083461),(955,77380587498732848208527522),(962,38388006895682650913603616),(963,16980582625),(964,1335320),(966,869298643609600052),(970,869296994543485073),(980,103366241173657),(981,1400689311288639550),(982,1711436586065436741),(983,15237758272247530446870),(985,9335137989766461898914),(987,10330568524684251570196),(988,14647012062339038109700),(989,106115489988671),(990,1585320401322909713),(992,138554573168781),(994,115465033918161135642271766),(995,1720444883154198590),(996,76171182140351089443504276),(998,1153060607324987597),(1000,15053034108739421585474),(1001,8301967175058919096456),(1002,15237433991081509568534),(1004,2576175538829722858170914072797232),(1007,1153045214430617753),(1011,10920940892388331929625),(1017,66498041373286456242569352),(1018,106115691421858),(1019,1126006022332702901),(1022,1499188),(1023,1585336894333091919),(1024,972895731106128007),(1025,218258158952452),(1028,1491011),(1032,936845491127328910),(1037,1261089810957910024),(1038,11806425149670160670752),(1042,16107348102),(1048,14429888659),(1049,38388006895679900456771609),(1050,1116998822943662096),(1051,120960708944025),(1052,106115154362521),(1053,1396149973036507155),(1055,136349240836228),(1061,118761349423125),(1068,118210453495974),(1074,1343621),(1076,89464680084040120937947153),(1080,123709555318932),(1087,104465887019143),(1088,139105000063164),(1089,2892057),(1091,104465887043734),(1092,1720444885033271358),(1094,139101174259764),(1096,108313439240333),(1097,3383639),(1098,257517825333517032812936634376),(1100,3383607),(1103,3416445),(1104,45640786973544938664566792),(1105,34155733495824480477544465),(1106,421971238626495623837783361260723659489286),(1107,131401304367238),(1108,1153060609606951132),(1109,15973474479),(1110,945889557857503961738088079382),(1111,15839477966),(1112,13023973324872827199510),(1113,12655038443398636167190),(1115,15237402456538739040278),(1116,10330415394599735599109),(1117,1396149973036736534),(1118,3383679),(1119,21103644608692608973194863281422131204),(1120,309521886228302930912586989648),(1121,111233277801785856627122193),(1122,14698053772),(1123,106115691282594),(1124,38388006895679900658098201),(1125,37783433354935644885319712),(1126,37783433282871452972195881),(1127,277332120402534598015944507438),(1128,1261061223655587857),(1129,3137889),(1132,11363757331797789548564),(1133,1400652473018236964),(1134,120960708673669),(1135,3514721),(1136,2892097),(1137,1445708813008764960),(1138,12101573076290661130248),(1139,116010624778388),(1140,314474552489409746191140593681),(1144,15385147558008749203476),(1146,140750441693329),(1147,1540282755445891091),(1149,262470492037476332793191841836),(1151,14765490323),(1152,999903580948406407),(1153,15089733919008555704326),(1154,19647258394216945212899336),(1156,3416373),(1159,990907376675242008),(1161,9335052421375286984858),(1162,1261030437799796758),(1164,115465033918152339079282710),(1165,131957436039359),(1166,140754468479152),(1167,314470926191642825358326612016),(1168,1391681012522254396),(1169,314474553079809160784370073648),(1170,8191178622027722571921),(1171,14027432132),(1172,1712333),(1176,131957436039345),(1177,38388006873149807692054560),(1179,16174997711),(1180,11806488200064608370720),(1181,8265105224756295286926),(1185,122060489080974),(1186,15973662926),(1187,16712081633),(1188,15839174789),(1189,1933349),(1190,3449175),(1191,3137879),(1192,3449161),(1193,31435650401719606072344584),(1194,38387896201690914952200230),(1195,140753663172770),(1196,1153054010859307213),(1198,141304224686144),(1199,104465886789767),(1200,93702597953374572236685318),(1201,16644022395),(1204,138554572898500),(1207,51344007512730298545539453113579569196),(1209,3449129),(1210,792728651904958600),(1211,115461875015701),(1212,106115557081250),(1213,8782540869556344792471200375971848),(1215,1396149973036736550),(1217,137453047865527),(1220,106115154460822),(1222,1085473625686335641),(1223,11437553318590417379366),(1224,14499438108649850052614),(1225,7121240438656440869006),(1227,1711437685778513980),(1228,139104395993281),(1229,1589806406750928928),(1230,29319919527907518889558048),(1231,117661570228358),(1232,4685981958660562739248),(1233,19647332235247982129446932),(1234,1585329197751697440),(1235,37783433305411993916112928),(1238,37783433354935644281241632),(1239,7600914345114155008144),(1241,28412966863738020437475350),(1242,28412966809694825110355993),(1244,139104865755329),(1245,14020088513050473668653),(1247,3514697),(1248,279805884528780543951089467400),(1249,990911779286171854),(1250,8458787380070754572410583509385266),(1252,140750441808034),(1253,16711950529),(1254,1860096053819924562),(1255,1071965575449075884),(1256,8191178623127905386646),(1257,2150098843603716459575852614696964),(1258,120410953179314),(1259,1139543209829392546),(1260,123709756735696),(1261,8276168942867422884366883184279618),(1263,277331515939624790701357154348),(1264,34155733495824480947347476),(1266,103366375415972),(1268,13577312605487772336169),(1269,12986944728737795022865),(1271,1720480069539807342),(1272,12101573072442370629640),(1274,990895283725615249),(1277,1711436584052031547),(1278,14610298737421724516418),(1279,103366240837765),(1281,540419908405385789073630399235132445892629),(1283,1122439),(1284,8117436692174518567057),(1285,136354274689230),(1286,309521886228293921512698118192),(1287,14765719699),(1288,99517749108884),(1292,3481929),(1293,139103322087617),(1294,140752589668560),(1295,1139548160517324962),(1296,9150274191577006022788),(1297,314474553079800153584981114928),(1299,29319845686869884097691656),(1300,16979959972),(1302,12282331286),(1305,257506036793989633953746829320),(1306,26297162157928486959104025),(1308,10330424401798990340103),(1309,626472622134718654160500687036),(1310,32038895686787773938122796),(1311,140752589643992),(1313,3449113),(1314,1482885),(1315,15101255861),(1316,999908531435061383),(1317,999903582626201745),(1319,1585335794821341216),(1320,100617462079638),(1321,38387453479834795660148768),(1323,1153027619761283225),(1324,8892344050210917417096),(1325,990895283188695173),(1327,792725353370058887),(1329,1139516821281816738),(1331,591773726342617124230306185264),(1332,1720444885033402430),(1333,136353871487108),(1334,4462662458455910608499607687340040),(1338,1720444882952609847),(1339,120960709066900),(1340,12101532530699875459097),(1342,14905446628855839596585),(1345,120960708673605),(1347,120960708026389),(1348,120960709066933),(1349,1085481321462112396),(1350,132505581248657),(1353,2150175605558518093897895155974188),(1356,9335115471767049961634),(1359,1679523),(1360,136354073264205),(1362,120958896709765),(1363,1720480069539577939),(1364,936845489248256133),(1365,1085481319381696648),(1368,122408425186410819356295234),(1369,119688342092277903713206338),(1370,257506036793998641153001570312),(1371,1085473625552068770),(1373,29319919473846178935898120),(1376,38385793119740276307787798),(1379,990904628299333777),(1380,38387896273767753061204000),(1381,1720444885033402462),(1382,990904630581035153),(1383,936845491261546636),(1384,1085481871150817420),(1387,792713258406576263),(1389,131957436063918),(1391,2576128491667288936085707345477676),(1392,14020088513050138124341),(1393,1585329197751713884),(1394,1585320401456799761),(1396,1540298698834763798),(1398,118757524668551),(1399,309514329740872988338164072470),(1400,118761685459092),(1401,120960977502356),(1403,16174719149),(1405,11806425149670160539665),(1407,84122707042437),(1408,788221753742688392),(1409,118761685827734),(1412,56826646987983072070380302455355416580),(1414,551314261484843848226273820464185927213077),(1415,12101573076290526978065),(1416,4685981958660562739208),(1417,8191322743263783567505),(1419,1387141674270367764),(1420,120960776290437),(1421,16107815110),(1426,1013430876867543236),(1427,1013423728363954326),(1428,1013423728363749521),(1429,7637807827212045525128),(1431,1855516035382657044),(1432,118761350340756),(1434,1085480221950484616),(1435,19647332235249081641074710),(1439,999917878962176135),(1442,122060220809351),(1443,16980517028),(1445,115457101809195093984813111),(1446,12987016787982039588881),(1447,16980304025),(1448,869298093988085922),(1449,990898033041555604),(1451,2576128490155799620174094440783916),(1453,14020097521897586565173),(1454,11437553318590417379350),(1455,93696436884977388666396697),(1456,1135039063399170237),(1457,999919528296767623),(1458,15973531687),(1460,120959433810068),(1461,1153054011597381808),(1462,1540298698364862486),(1463,138554572939460),(1464,14563328024),(1476,15385147558008749203492),(1477,14020088513049064284205),(1487,130306893258900),(1488,32040076413534073967444034),(1489,1153051809688305837),(1490,15972491303),(1491,11437373172956055117849),(1493,1949831),(1501,1878219305859563570),(1504,999908531435126919),(1505,12987079838376689066064),(1506,15089914069593136472110),(1507,1387207095547764772),(1508,10920940892388331913241),(1511,12987079847173117673559),(1512,38388006882169101775986713),(1515,1387177408666705956),(1516,106397573658627413568126984),(1518,32040076413534074168787010),(1519,12101532530699741241369),(1522,15089828501747556081668),(1524,1711436585125765173),(1526,32038674249289998237229062),(1527,14905541226988472623148),(1529,990900232534524037),(1532,1153027620231151665),(1537,7305658334849832984711),(1541,15973621967),(1542,140750441906359),(1543,7305658333200229924999),(1544,1720444882952626235),(1546,14610330271413866733609),(1548,111229919670200760267186217),(1551,14905446628856175190060),(1553,16174653604),(1555,869299743725289634),(1556,14020088505352482988085),(1558,71945804071843358302318007261224648710),(1560,11363433067675876753413),(1561,792729751416569992),(1563,9335043388883439091857),(1564,105015642783906),(1565,12987016787982039916561),(1566,815235105438089240),(1567,1008906931979452512),(1568,9335043388884110295188),(1571,14093884496544566591535),(1574,1153054011597119655),(1575,115464222261428487545389103),(1576,945897415875457571913424764975),(1578,136351724003460),(1582,99136086640987939654402053),(1586,136354543149262),(1587,1117016417277452433),(1588,136354543165644),(1590,136343804436535),(1591,1153060607593136290),(1592,136345952182359),(1600,9445849982156702089420),(1606,1116971876787429401),(1611,990896933999665300),(1612,9298240007367076315284),(1615,11364257231906049245204),(1616,4169401061503622692881),(1619,9150584972940603277462),(1621,1117024113858846924),(1623,8892154896828954067094),(1624,37480611406061045989883941),(1627,117661570228367),(1633,1153060607593504956),(1634,1391626030229389320),(1635,837764099563708551),(1636,136354073247823),(1637,16107552934),(1641,1261043631469527057),(1645,8191178622027722571918),(1650,433311053604868139712348897324),(1660,1116993323036450957),(1661,1130507972356915350),(1663,3023159),(1667,1000352270494106844473351045152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543174 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e15a85d100a9 0x233c57083e7132d 0x13a4275824f113e 0x2d7c5e881870d4e) (w 0x202441083291582 0x1562e2811905d6 0x174458b8a030d0d 0x18615a82eb1012)) (q (w 0x2c4a3861f00a9 0x40c02280090026 0x7c0068041001e 0x8244e5882680ab) (w 0x216c00680130016 0x52434b41038012 0x644484889f0e5e 0x1a9c275824f0a5a))) (q (q (w 0x2d7c5e881870be6 0x209c1948ac106b6 0x15442d81031396 0x4c08c800b056a) (w 0x3c00685c50012 0x26022801f0082 0x283a005c5c51359 0xd6c2f9400d899e)) (q (w 0xad41ad89a2801f 0x7e19f80008027 0x1aea020c3130a99 0xcfc3fb4045899e) (w 0x40e357897e80ab 0x23720a1c64b090d 0x243f5415d8212 0x19c074814a8317)))) (q (q (q (w 0x23141a1809c831f 0x20a0cfc3d10672 0x23720d1c0c71552 0x291c00041bd86b2) (w 0x42e0858000839f 0x7ae26b83a308e1 0x207ec0fd0001 0xb0c00041f9910e)) (q (w 0x171c25b89a683ff 0x836330819a8403 0x4f62ba813d0b2d 0xa8440881811411) (w 0x10c41e34181918e 0xb84000420f8f5a 0x8ce1728000842f 0x211ac3310001))) (q (q (w 0x41c000423785d2 0x3d607a8000820f 0x2078c0f10001 0xafc00041018202) (w 0x98e160800084bb 0x20dfc1bf0001 0x71c00041c38386 0x72616681c8838f)) (q (w 0x213bc2cd06a1 0x279400042a185be 0xafe3178000857b 0x2160c3370001) (w 0xc6400042c393fe 0xb7e50880008597 0x2170ca510001 0x2a2400042e39062))))) (q (q (q (q (w 0xba61a4800085cb 0x217bcb530001 0x20dc000430d8d36 0x4360868000861f) (w 0x2189cc3d0001 0xb3406b43158f52 0xc5e4a4800081af 0x1a18cca450001)) (q (w 0xb341884007859a 0xc761a080008623 0x1f22198c6d90001 0x54c00042cd859a) (w 0xcd6473800082a7 0x219bc33d0001 0x2bdc00040df81be 0x602a8000867b))) (q (q (w 0x1560fa8ba50789 0x22920fac1af05b5 0x3a4618433f86be 0x124422a89c28683) (w 0xd3624e87288693 0x3e6484889f01f1 0x224c3ea88ad0901 0x244144351917a)) (q (w 0x1e0441a897486ab 0x11240d14215842a 0x30b41938bec8347 0x19aa105c6370416) (w 0x2442843599562 0xe5e0ff86308707 0x1621dec1190ad9 0x78c206405980ae)))) (q (q (q (w 0x224c45e87c4878b 0x12fc0da890287cb 0x224c27287c4836b 0x4641b143f3917a) (w 0x276c22886b908fa 0x10dc4f543f7919e 0x101626b8acc87f3 0x102626c83471549)) (q (w 0x18dc4b787590c71 0xba461c441b8b8a 0x231c2468b5085d3 0x1aea216c2630386) (w 0x2142221c609099a 0x182426687df01ae 0x110e221849b0922 0x1f7c22187870f41))) (q (q (w 0x1caa221c609099a 0x130466144538012 0x18241a38a1b002a 0xc72221c9990886) (w 0x302a18ec443111a 0x94c4bf4415882a 0x94e1b08899117a 0x110e45c862b007d)) (q (w 0x62c03d8075107d 0x6f608481bc88bb 0xf561ea83d10899 0xc32058c4210161) (w 0x4361d2810d0b6a 0x62a023c0470241 0x81c0c541bf837e 0x4040e38236840f)))))) (q (q (q (q (q (w 0x1186004885c8203 0x3c607881ff0465 0x2cdc35f85ab0de5 0x10b418a448786fa) (w 0xdec27f82370f9e 0x1594576431590ba 0x1bb411081270156 0x69c08081c3066e)) (q (w 0x102c131838d03fe 0x2cc18a4101846e 0x102a080c1010167 0x2cc308838d04c6) (w 0x2ce00f82370202 0x2ca03bc0770315 0x212c16c40b381fa 0x3fc1a641018bbe))) (q (q (w 0x69e101818a824f 0xe041ab82790d19 0x70e1378bc506fa 0x332101c2a3048d) (w 0x1eac45d40218042 0x4c418686fe819b 0x4a415f42a3826e 0x5f40b842d981fa)) (q (w 0x1dea0bec08d0586 0x1e62161c769032a 0x297a18ac191032e 0x24c38382bd0baa) (w 0xdc408380f50582 0xafc17f82e11872 0xaf612e87c303f2 0x6543c482e903f1)))) (q (q (q (w 0xb6418a82c3057a 0xac58082fa857b 0x8cc0468c390582 0x1bfc015c2df0816) (w 0xafe12e87890626 0x1f0c61f81070055 0x4dc09882bf032a 0x97418a82c3057a)) (q (w 0xabc1b3402b85b2 0x2aa4276843f088a 0xabe0538107011a 0x96415781a30dd9) (w 0x29c098813703aa 0x68e12e837305f6 0x3152083c10702f9 0x36416081070012))) (q (q (w 0xae01582d90346 0x41e16c825d0545 0x4dc098830d002d 0x97401581070322) (w 0x7e40d582e8802f 0x2540754017802e 0x30e4492804b18d2 0x11243e780a100ca)) (q (w 0x12e004883e8057 0x35a083c6070341 0xb240b540d78282 0x5a610e816882d7) (w 0x1c320bec109095d 0x15042ac41a1879e 0x6ae2a188ce8347 0x5ba0fcc54113bd))))) (q (q (q (q (w 0x15d4008416f8fea 0x3e619480f88023 0x313a10ec371135d 0x10ec2b042598b8a) (w 0x17e0d8805e84bb 0x62a151c53d1381 0xa740c5429b8536 0x6e60dc818a853b)) (q (w 0x62a147c28f0315 0xaa40c542a7854e 0xaae155818a8553 0x62a149c2930315) (w 0x1fc0c542918522 0x1f603e818a80ff 0x62a03dc07b0315 0x7540c5407580ea))) (q (q (w 0x75e0eb818a83ab 0x62a0eec1dd0315 0x6ec0c541db83b6 0x7060e0818a8377) (w 0x62a0fdc1fb0315 0x8140c541fd83fa 0x79e0f481e68317 0x2120e4c1e90391)) (q (w 0x7a4158408583d2 0x2060f48080840b 0x12041c1e90105 0x6fc29440058222) (w 0x14a411f81c883d3 0x76c29b423f8a4a 0x2e244bb82da855f 0x12d42d586228563)))) (q (q (q (w 0x14ac2a785e10bba 0xac644f82b1035a 0xc0210dc3290435 0xcac68342bd83b6) (w 0x264410642bf8322 0x2341558a58841b 0x1240c786728587 0x52c00e82d68093)) (q (w 0x4241b3401d81d2 0x32405084450dda 0x2fe26780bf0fa6 0x23c14e807b0191) (w 0x28ec21a8c18811f 0xb261bb885d10e6 0x11541d2810908dd 0xb861e784db05b3))) (q (q (w 0x28d2174c4551649 0x2c6c33988150752 0x99c01d824910fe 0x5ec4a2804b12f2) (w 0x11bc2da844f08b2 0xf3c07280e901ce 0x132c1748851153e 0x1f0424e87a1107a)) (q (w 0x6fc0e085250ace 0x21cc29e83a30a52 0x99e24d83d10342 0x17432382a70191) (w 0xb5c35086570296 0x1c6217dc2b50232 0xabc613899f00ae 0x205413382fa80af))))))) (q (q (q (q (q (q (w 0x214454f83cf00ae 0x12743d084cb05d2 0x6b42b587c11252 0x21cc29e8529037e) (w 0x14942b383d10342 0x2db2133c49b0746 0x3940a58ae10772 0xc4444986570eb2)) (q (w 0x19ec34c86a10c6e 0x21e419487a10232 0x106c5e38058861b 0x267c2b8887b1236) (w 0xc3440a82af128a 0x21e413383550652 0x1f042b581ad037e 0x14a429e854f0ace))) (q (q (w 0xf3c0d088730a4a 0xba4428886707a2 0x127441e84cb0746 0x191c47240598936) (w 0xa541ee42678f02 0xc4e19a846e861b 0x2a18ac10b02f5 0x30c3c0887b0512)) (q (w 0xabc4cf804f00a6 0xc42061c873079e 0xddc3d083bd01ca 0x2512144c8790652) (w 0xa2440a80c31262 0x159c3e0856b10f2 0x22bc49481e90a9e 0x132c1748851079e)))) (q (q (q (w 0x126c24e83d10342 0x1d0c3f340c38746 0x24244b988150562 0x1afc360810f0232) (w 0x21e4194881d0732 0xa143d0807101ae 0xc7c08582368513 0x4645198905035a)) (q (w 0xa1414487fd102a 0x214402c80c300e2 0x1e8426583a305d2 0xf440d08873093a) (w 0x1e543dd40c38936 0xa26159826305e2 0x85c0d680dd1465 0x193c44c87cf0512))) (q (q (w 0x2b7a06ec119029a 0x14ec2b8887b0c86 0x113c23f847d0752 0x7cc237827b0396) (w 0x219c0d682a11466 0x193c45e8893107a 0x4640a686550cfa 0x28c0868082842f)) (q (w 0x14ac3e080c9018a 0x1e343ca8249042e 0x1f3c1ed80dd046a 0x30c414831d0662) (w 0x1cdc4618781088a 0x19f41e881a110e6 0x53432a8a1900b2 0x21443fe88150232))))) (q (q (q (q (w 0x1c426583a305d2 0x28e24d849d0f42 0x6c45d835f10f5 0x194432789091132) (w 0x21444338119029a 0x1d3a062c7a100e2 0x3940e5851117f2 0xc6c34a8cfb0312)) (q (w 0x1061b680410a9a 0x118c0b08ac70439 0x71206ec3cf1306 0x12c06e82210ad6) (w 0x1f3c1d181e503c2 0xc3401b40dd87ae 0xc7c3c08095088a 0x286439b82b11186))) (q (q (w 0x194432a89090cfa 0x16d423780e5029e 0xdb402080dd0606 0x1c43e78059021e) (w 0x30c41480c5102a 0x1e8405180d710f2 0xe8c1748851093a 0xf440d088730996)) (q (w 0x11d41e140418936 0x1c41a089c51612 0x27f436488931212 0x9341288ab4818b) (w 0x31415b868b188e 0x286431c82450d1e 0x195444f8893117a 0x1040a686510c9e)))) (q (q (q (w 0xf6c43d85c51622 0x21cc41e886700b2 0x21e403883d10342 0x214424e87a101ae) (w 0x126c26583a305d2 0x191c16740418146 0xe6c0bd830d063e 0xbec072846f08b2)) (q (w 0x6b40e08057102a 0x14a42b387c10ad6 0x104457892903d2 0x1f3c1e780c31052) (w 0x132c1d182e910a2 0x68424d849d0f42 0xe8444a404187a2 0x18b429b86cf0752))) (q (q (w 0x11641cd803b03ba 0x3a4073846f089e 0x2e82051c0e5028e 0x9fc2e38c290b26) (w 0x38402887370eb2 0x20a434f86370652 0xad405182fb05ae 0x20f442887cf10ce)) (q (w 0x304646405190e6 0x267c02780531052 0x14440a82af00ae 0x15ac0d681c110f2) (w 0x14a42a785670f82 0xf3c457892903d2 0x6843e783a307b6 0x42462a405187a2)))))) (q (q (q (q (q (w 0xff42b582cd145a 0x6443c08445012a 0x1041e881a11052 0x214424e87a101ae) (w 0x126c26583a305d2 0x18cc186804a80a7 0x30624d87cf0147 0x1cc422884e91399)) (q (w 0x9842cc8ba100b6 0x8845888a2303ca 0x18cc10e887b0096 0x214143843918aa) (w 0x153c2b580c10f02 0x219c1ed83cf07fa 0x684439883d0f9e 0x104028807107a2))) (q (q (w 0x35c43c84ff00b2 0xba4428849d0f42 0x14c24d84cb0746 0x14ac11e81c880b7) (w 0x104028805b07f6 0x126c02c849d0f42 0x13fc26583a305d2 0x214084803880b7)) (q (w 0xf3c17a805a8073 0xe8c17483d10342 0x1adc1b1405b8996 0x2b7c34682110a8a) (w 0x2f5c31c8267027a 0x22f44df873b0b8a 0x1a0443d8909113e 0x7dc33c86770cfe)))) (q (q (q (w 0x1e042958287035a 0x16c2138c6707de 0xf6c175805306ee 0x684439883d10ce) (w 0x104028807107a2 0x35c43c84ff00b2 0xba4428849d0f42 0x14e24d84cb0746)) (q (w 0xff411e802f0391 0x5e40e4405b8a56 0x25e414a8ace810b 0xe40848aa5059a) (w 0x126c3e7849d0996 0x171450640398f82 0x1e0443d82870872 0x11641cd831f061a))) (q (q (w 0x1f3c166846f02f6 0x1f042a7887910e6 0x242446c801a8183 0x3943db86510c9e) (w 0x15ac04280390182 0x14c40a892700b6 0x219c1e780d710f2 0x1441e881a110a2)) (q (w 0xe8c17480590082 0x12743d084ff0996 0x323441440398936 0x281c0bd801f01d6) (w 0xc4c22c81c70096 0x159c3e0810b08de 0x1e8402083d10342 0xe8c24d8039093a))))) (q (q (q (q (w 0xc26940538996 0x2c3c1248b110d06 0x88443d8245016e 0x4449863f137e) (w 0x21a441486770cfe 0x1e040c882870872 0xf6c08580950d2a 0x21cc41e87cf10ce)) (q (w 0x14403883d10342 0xcc427f80590082 0xe43fe88150232 0xba4428849d0f42) (w 0x22429581ad0936 0xe8c265805307fa 0x20a400f83148007 0x319c1f887810322))) (q (q (w 0x1e8402080390006 0x126c24e84cb07a2 0xa601480828007 0x17742a7894b0201) (w 0x113c39e40398b8a 0x106192846b0d0e 0x43c18083530cd1 0x22f444981db0f5e)) (q (w 0x14e1d382ca80a3 0x8ca02cc1c110c9 0x62a02dc1ff037e 0x21618082ff0daa) (w 0x57c0b08cc70095 0x54205bc189031a 0x76c0c540c180fe 0x31607f81508187)))) (q (q (q (w 0x68a06bc32506f1 0x1d456b40dd87ce 0x12c14e809301c3 0x69a075c633124a) (w 0x331416d4085810a 0x426154891c8203 0xfb451f851d08a5 0x6ec611410d8922)) (q (w 0x24c14e8246827b 0x6ec29341478376 0x12a0ddc569034f 0xb1c0e0c07700fa) (w 0x71e3158274838b 0xf32060c0e50181 0x89c1184211978a 0x202441d81c6842f))) (q (q (w 0x29400a41c785d6 0x2961ee80c7012a 0x294222843f0029 0x2960548452802b) (w 0x56c2e482bb0615 0xa34349865b0c8a 0x35c0d180f882b7 0x51e2b48146844f)) (q (w 0x7bc12383ef0895 0x322118c0930192 0x62a11ac093053a 0x303a0c5c29303ae) (w 0xed40ee80750272 0x91e1fa8b60847b 0x1bb2126c26313a9 0x5c1bf425183ca)))))))) (q (q (q (q (q (q (q (w 0x24c10140178bca 0x98619289fa8407 0x98e03a807b0dd9 0x1ec0b9815f0095) (w 0x2cd426b809500ea 0x25407040758556 0x99e0de84530096 0x1bb213fc1bf03f9)) (q (w 0x8f401b428982ba 0xa565a28288851b 0x394150c5c314ed 0x125407e8b308563) (w 0x181c08442bb88aa 0x2cd405280c68213 0xb1e03f82ab014b 0x2cd4052844108a5))) (q (q (w 0xaac06142cb8556 0xba60dd8a98859f 0x17aa17ac1db10b1 0x13ec66d42fb81b2) (w 0x4ec22080a900ca 0x70c1e6430b81b2 0x70e270842f0a0a 0x27a20d1c5d10345)) (q (w 0x892189c57504e2 0xb2a18ac6c70c6e 0x92c081431b80ba 0x15dc2fe8a530ece) (w 0xba2081c35b09ce 0x1e02174c0d90aba 0xc6e669814f0636 0x1e0218ec5b30be1)))) (q (q (q (w 0xb1e2138437058e 0xcae06c861b18dd 0x16842c0892908a5 0x3a407643318b4e) (w 0x14345e2899a81db 0x139c21481030e12 0x40e1ad8705097a 0xc9c190824b01d9)) (q (w 0xdf41bf831b07f2 0x454363865911be 0x25543b387650222 0x13842e587c7019a) (w 0xad42c381950946 0x228424740ed86b6 0x1cac54683af0c8e 0x32ba19ac4b30c92))) (q (q (w 0xdf45f7813b0446 0x34219bc0d910ce 0xcdc1938bc517de 0x143438d86c703b6) (w 0x139c21487090dbe 0xaac185826681a3 0x10dc53643378c66 0x20521a0c7810c8e)) (q (w 0x40c38284bd01a2 0xf62068c83d10ce 0xebc12a86470396 0x12cc324872b151a) (w 0x65443d845506b6 0x168a081cb4f0f42 0x1cac24785810822 0xa4c259813b0c92))))) (q (q (q (q (w 0x72e22a82e90aba 0x12d41ed8103102a 0x22bc1e781ca8207 0x1caa0e5c4a30aba) (w 0x72c40a41a18342 0x21ec08180d101da 0x1e840ca85d7096a 0x120c48940d1969e)) (q (w 0x12c23582a102ce 0x14dc1d783b5104a 0x34402c832b03ae 0x13fc1bb84b508aa) (w 0x4f465740d18012 0x3cc400804a81db 0x3fc235410388aa 0x11cc09ec7a116e2))) (q (q (w 0x3a445f41cb88aa 0xd6c009800f0866 0x3b2009c1950652 0x4c40a81db0276) (w 0x36441e88670396 0x12e425a887b01db 0x1caa12ac0d110f2 0x8f4025429385b2)) (q (w 0x192412e82d90f02 0xa4c025425d89ba 0x1d1c5a28369075e 0x18cc22a8cfb04ba) (w 0x69a12ec1db0276 0xd4c61c88cb0a9e 0x4c40a80d904ba 0x72c0ca887b0b8a)))) (q (q (q (w 0x21cc194883d10ce 0x12d443c84b904aa 0x50c17340d181a2 0x24068414381b2) (w 0x68649b81a081a3 0x48401d88dd0095 0x24540a780e501ce 0x20f42398a431172)) (q (w 0x9e41ac412180e2 0xc8c1c0803f04de 0x18cc09086c10e26 0x65443d8013102a) (w 0x4f441e88670652 0x12e40a1845508e6 0x1c6a009c4b501a2 0x68443941138226))) (q (q (w 0x12cc0ca80af027b 0x27842b188728287 0x25420280e508ce 0x4f629e813c84ab) (w 0x11a406a80351605 0x25412a840502ee 0x50c18f813d0682 0x12cc32482e114d6)) (q (w 0x21e426e8455032a 0x36425a80d10026 0x2f7c4bd86da806b 0xa1421a8a77073a) (w 0x1c40ca8873104a 0x122418f825481ab 0x2a3422981bd0286 0x4f406a81950682)))))) (q (q (q (q (q (w 0x36422a8b450966 0xf6c1f183348287 0x138428084e70e0a 0x4f443d80d50286) (w 0x12d401a84b3168a 0x65441e886701a2 0xd6009887908aa 0x1e840098b4f10f1)) (q (w 0x1cdc1644013806a 0x2bc286831f0e2a 0x21cc21a853d09fe 0x4e0048012806b) (w 0x8c2057c34f028d 0x57c131804b0066 0x84c61b817701c2 0x364049829d069e))) (q (q (w 0x346392837c8067 0x122206ac6050219 0x115425a84f51632 0x24009885d0922) (w 0x234025401381b2 0x5613181ef002a 0x54064809508a5 0xcc200ac26318ce)) (q (w 0xa4461940c98aba 0x43619681f481c3 0x12a2036c06d0515 0x4c41480d9096a) (w 0xec4025413d8012 0x286438d8bd88287 0x139c32a86590e0a 0x1c44f0814f09c2)))) (q (q (q (w 0x13429d41478a7a 0x231c56d8215009e 0x264c1c2836f0302 0x102401b8a6b0142) (w 0x12d40a381930f02 0x21cc2eb883d10ce 0x3640098829068e 0x192c0a182a0828f)) (q (w 0x29dc46e84b311fe 0x115425a814701ca 0x21740098829068e 0x4c09e895d0f42) (w 0xdbc1c4413d8012 0xd1c637828f0287 0x4c25a80d91052 0xec45508704828f))) (q (q (w 0x219c26e84e109ce 0x191a0bbc455107a 0x60621a8abb047a 0x98c4638b2b04cd) (w 0x36425980af054e 0x29dc3258b44815f 0x12d40bb8abb01ca 0x64c323843508aa)) (q (w 0xa2409c80af0f02 0x175c25a84b311fe 0x25744148873068e 0x2be42e8013028e) (w 0x20940258bf314ed 0x22a42e780c88273 0x3644ae87b30552 0x9601283a08193))))) (q (q (q (q (w 0x243d0813d015d 0x622057c00910f6 0x4f60af88ff0fea 0x18e456581b71111) (w 0x1c44387889f117a 0x4cc09e41478b8a 0x115414a413381b2 0x2441484dd0266)) (q (w 0x1e0209ec4b50026 0x51c5a6817791ea 0x3643d0883d10ce 0x5b60b681848313) (w 0x161449881430156 0x13ec325853b14ee 0xa245a281e5076a 0xdb43198455096a))) (q (q (w 0x205409d80131052 0x4c414813d0312 0x21cc43c84b70972 0x2442e80af0c26) (w 0x2be02c804a8157 0x53209ec0d912ad 0x1ec3f941438f72 0x6de06c8aa5011a)) (q (w 0x57c47f816f02e5 0x27d20b7c0d901ee 0x13e45a241f58686 0x1d1a10ac4550342) (w 0x25418642559782 0x29da12ec0d9088e 0x12c07b81330c96 0x20a4055815d042a)))) (q (q (q (w 0x2ae00484b50026 0xe8401280e905ad 0x24055887a81ef 0x13bc27983488157) (w 0x11ac59f88248267 0x4d20aec49108aa 0x4d624884551632 0x15633e8a1900a9)) (q (w 0x13d405584b502b9 0x184409e426f8156 0x4c414826f04f3 0x40a009c0090156) (w 0x11545b8890f1632 0x4c0a084b508e6 0x13ec15881808027 0x23fc09c8b4509ba))) (q (q (w 0x11541a388730966 0xa343c040ab89b2 0xd1c43980ab0326 0x7ba055c85d09b2) (w 0x634535808d00f6 0x1e82081c2a70152 0xbd440a40ab8156 0x1d2426a81428273)) (q (w 0x196412980050d0e 0x1c6c3878325065a 0x171421a89a50776 0x50e0b7804a800b) (w 0x6060db816f94d6 0x1641e88670009 0x140bbc19302ed 0x2ac43c80130c26))))))) (q (q (q (q (q (q (w 0x3643d0885d10e6 0x136a002c13910f6 0xaa4064855d16d6 0x12055c37712ba) (w 0x248458b40c9820e 0x135c2638452836f 0x191c21b8a2683df 0x2840c0426f8f02)) (q (w 0x40c2298943098e 0x9740c041038c92 0x131c0c0428989ae 0xa24081418188a6) (w 0x8f414481808207 0x4c1378181951a 0x8f642e80050f42 0x64c0c0c1810f01))) (q (q (w 0x143d0885d047a 0xc941968686847b 0x94c46887b90517 0x143c38d870f0cb2) (w 0xa362e284370776 0x20f443380130302 0x2a2c395418190f6 0x231c19c80930527)) (q (w 0x1e0414481030fea 0x39407481810326 0xaa442e87a1047a 0x3640648879000a) (w 0x307c13a40058272 0x1d6c08880670c56 0x6541db8315029e 0x1c6c32c86c7086a)))) (q (q (q (w 0x4540e340c98ea2 0x3a443d835b16ba 0x1d4438d86c70d5e 0x20a443980c9032a) (w 0x4c433883d10ba 0x1dda064c0050f42 0x13ec13382910676 0x136425980331626)) (q (w 0x2d6c43c403381b2 0x186c31580cb0066 0x65441e886703b2 0x1c4444f871b0d8e) (w 0x20a442e88730ea2 0xf4033887b0026 0x65413783b7029e 0x10d43a8871b0cb2))) (q (q (w 0x4c42e882910e6 0xec31980ae8067 0x18ac0ec887a807b 0xcc07480e7007a) (w 0x1c6c3638815032a 0x217441488730ea2 0x3240098867107a 0x842019c7a1000a)) (q (w 0x143c3ff824b085e 0x263c3e3837d1272 0x226445e86c50e36 0x65432786570cb2) (w 0x10bc287403d86b6 0x1ee43628ab311be 0x65459b837d133a 0x339461b406786b6))))) (q (q (q (q (w 0x1ffc3c084e1085e 0x219c3de850b0a1e 0x2fb2057c0d9107a 0x2d744c782ef022a) (w 0x1b1c35788bd1272 0xc84057871b0e1e 0x3940748067064e 0x21e426c84b30636)) (q (w 0x219c009803d0436 0x21ec15a8195107a 0xcda064c85d1052 0x139c54941038966) (w 0xd741ab831509c2 0x24cc3ac89a70776 0x21e419489970b8a 0x219c009826f0206))) (q (q (w 0xf02088c195107a 0x19644a888d1008e 0x1ef421b871b0e26 0x11cc08187810c8e) (w 0x13645418815107a 0x1e042638336808f 0xeec217843701da 0x11c43c83290b8a)) (q (w 0x44407280e901ce 0x217441481950026 0xcc43d80c9102a 0x1db2002c7a1000a) (w 0x10d40388027150e 0x60c5a240338a7a 0x3641c288c703ea 0xdc53580a11326)))) (q (q (q (w 0xcc0c987810812 0x1e84009834709b2 0x364002845510ba 0x83c4018c148067) (w 0x1a0444f89511792 0x1c44389832505a2 0x1db41dd80e90e36 0x1c44338027134a)) (q (w 0x17140bb853d086a 0x21ec01988790c26 0x217443980050026 0xce41480d90f42) (w 0x1c43a8853d0225 0xcc1428195004e 0x1e8442e800510e6 0x293c0fc40278026))) (q (q (w 0x227c38d810d0bb6 0x139c32886591212 0x1c40aa814f09c2 0x135c12e40338b8a) (w 0x6f402582550c92 0x18cc185813b06da 0x6dc40a804788aa 0x32643d85c50026)) (q (w 0xb5c46381ad0405 0xab440a82b5070a 0x176c2a7804701b2 0x17140098909113e) (w 0x3b6064831f10f6 0x18c1c283eb13dd 0x1d7c3ff8047102a 0xcb407686a70e22)))))) (q (q (q (q (q (w 0xab4064831f064a 0x171401981930f02 0x21e42c3883d10f6 0x21740028027020e) (w 0xce41480130f42 0x143c21481c310f5 0x195c32c86c50e36 0x4c0388155029e)) (q (w 0xcc0ca883d10ce 0xce002885d0f42 0x8540de84c702dd 0x1e04064ca8d0342) (w 0x20f44338013051a 0x21ec29c887901d2 0x123a076c0d91052 0x1924229818d083a))) (q (q (w 0xc7c090833909ae 0x4c28783bb0e26 0x205409d863308aa 0x10dc02387808207) (w 0x3b440a836d0206 0x14e443c85c501ca 0x11e06c882910f6 0x64c3c080c91051)) (q (w 0x2ba023c85d008e 0xc9c19086c511be 0xf40338a390886 0x65441e8867056a) (w 0x143c3ff81c2807b 0x48436087130a16 0x21ec01e88150c66 0x20f4433801309b2)))) (q (q (q (w 0x1b1c0e1403d832a 0xeec4d387590852 0x21ec19485c5132e 0x219c009803d10f2) (w 0x39c0238195107a 0x1e8401980e501d2 0x16013800510ba 0x14267813302b9)) (q (w 0xce06c8220804f 0x272201ec0d9118d 0x36419d404781b2 0x2be06c82c080cf) (w 0x298a064c0d912f1 0x3641e940ed81b2 0x44606c8ab68207 0x309a089c0d916a1))) (q (q (w 0x36461c411581b2 0x4e606c89d08243 0x249209dc0d91881 0x3643d9415581b2) (w 0x5be06c8c3682bb 0x275a0bbc0d904b5 0x364264418181b2 0x6f606c86908307)) (q (w 0x17b20e1c0d9053d 0x36450f41c781b2 0x80e06c829683f3 0x49a107c0d90fe9) (w 0x36405b412781b2 0x15e06c8056816f 0x28a075c0d901d5 0x36418640a381b2))))) (q (q (q (q (w 0x36606c83e08423 0x144148279004d 0x20544b181b6842b 0x4cc235813501ca) (w 0x115410a83290026 0x21e400284cf0922 0x16013800501aa 0x4e0318cff0625)) (q (w 0xa6c064803d070d 0x9e3098047051e 0x11e00280ff15e1 0x1ce0398aff107d) (w 0x38403386350065 0xa740dc823081ab 0x23407080d500ce 0x11c24a800480cf))) (q (q (w 0x11e2b88054800b 0x11540e584191415 0x4ac0a0849508b6 0xf4147838a81ab) (w 0x3860bb834501da 0x1062002c0090009 0xe2081c103025e 0x1d3434c826308b2)) (q (w 0x15c42c183e501b6 0x3240eb80a704d6 0x1e041538389063e 0x1cfc0a38353169a) (w 0x219c41e82b50232 0x1442884e509fe 0x1c3c5a6403990e6 0x20540e180510f02)))) (q (q (q (w 0x184c25b84b90072 0x1394250800710f2 0x214443d887309fe 0x267a01cc7a1000a) (w 0x246c2c282691492 0x4ae20a89451636 0x2242097c0050a36 0x5cc01e80c91496)) (q (w 0x69a099c24302ea 0x10942c18033173e 0x1bb439583b3015a 0x4cc0af816102c6) (w 0x31a4233812f0a2a 0x26e402c800312d2 0xe442e84b5015b 0x14644948c68825f))) (q (q (w 0x104429a41338a3e 0x24a41ea844d023e 0x193c40d411f96de 0x1374634835103d6) (w 0x464323811f0a2e 0x47e17c800d0dda 0x54278812b13b1 0x1bb40ee811f054e)) (q (w 0x26e425a82f9001a 0x14428887b10ba 0x20a401c87a1025e 0x84c2c18056801b) (w 0x560ed8ccb0a66 0x20a40068815000a 0x140038850801b 0x2840b683888073))))))))) (q (q (q (q (q (q (q (q (w 0xb143c0846b106a 0x240c18188a30b6a 0xec0f2813706da 0xbe40c4883f102a) (w 0x128430983cd141e 0x13fc27284b70972 0x2c4425a8867107a 0x214443d803910f2)) (q (w 0x1c400288730a7a 0x2fa400d40578f42 0x1b4c3688637113e 0xf8c1ef81450db6) (w 0x1b34145411f87ce 0x1abc31b86e300c2 0x1be4378836106be 0x13a425382450e7e))) (q (q (w 0xad408c811f1742 0x1c429e8b110b8a 0xdc62a890080c3 0x47e552836d18d2) (w 0x1e0444f85dd063e 0xf7c1e3871d0da6 0x12d41ed83e707c6 0x205443d85c50a7a)) (q (w 0x16bc5868520825f 0x222451e82b701ae 0x1bd43b1869f0c72 0x15c42ba80550eaa) (w 0x1c414384391246 0x15603085c50a7a 0x2ca419980d918a9 0xdb4395811f0152)))) (q (q (q (w 0x254108882481b3 0x319c06c800303d6 0x128c25a80550f02 0x4bc5d084a709d2) (w 0x184414885d102a 0x14f4038887b1622 0x219c002885110e6 0xe443c8057107a)) (q (w 0x363d0800d1052 0x2a9408f80950145 0x1563548a688073 0x5840194057974e) (w 0x2144003887880c3 0x4ac6404095800a 0x139442e8ba107b6 0x219c41e84dd094a))) (q (q (w 0xddc2eb8615096a 0x28e002885110f6 0x10d40ca88e303b1 0x2fa06cc68f1742) (w 0x98c4a180bd0176 0x5143c0835318ce 0x22f44a88afb1112 0x31a43198c810d8e)) (q (w 0x21743ac874d0ea6 0xf8c25c83df15c2 0x21cc25a83db07ce 0x2f4440a83290b8a) (w 0x1caa05dc00510a2 0x20fc09983b30006 0x18540ed80590a6e 0x205431983770bae))))) (q (q (q (q (w 0xc4205ec87b17a2 0xe9c2958b69005e 0x2fe41286ed059a 0xc041a9836b0bc9) (w 0x2f405f81e5026e 0x128c25b885d0c66 0x2f4440a80bb01b2 0x12d4433883d0146)) (q (w 0x18543d0800510a2 0x3404a83770bae 0x29e2051c87310f6 0x10c2d6845f0a7a) (w 0x10ac207848108f6 0x14428883d0756 0x227c4a689511376 0x2b2c3af87610ec6))) (q (q (w 0x28c2b984eb0836 0x3404a83290b8a 0x21cc3d08867107a 0x36002885110f6) (w 0x66a021cc690a2d 0x205400a81b51186 0x21cc41e85f5174e 0x14428887b1052)) (q (w 0x10e43918b0e8147 0x1d5439b875312a2 0x2f60cd81b48177 0x743a480490785) (w 0x4641b082f30c9a 0x2f400a8815056a 0x20f40518a690176 0x20a4439887b10a2)))) (q (q (q (w 0x1a0432c86af000a 0x1d3445e87590c6e 0x1d5439b875312a2 0xd8a051c6c90ce2) (w 0x2c240748b1701ae 0x1a2435b82571112 0x66c21c83c08177 0x3dc024874905ba)) (q (w 0xd84179864d12c2 0x205415a8119174e 0x2ec051853d002a 0x18dc32c86af1052) (w 0x254445e88930eb2 0x1b2433883cd0ea6 0x20f4344866313fa 0x21ec3a6808710ce))) (q (q (w 0x1e84002885110e6 0x177c3ab88df179e 0x3443d80950b8a 0x126002885110e6) (w 0x11e438f820d0299 0x230c53c8513075a 0x2e9c40a801500e2 0x20f462885910bea)) (q (w 0x154441485c510ce 0x214443d88730862 0x8b40ce4087800a 0x19ec1af80e901ce) (w 0xad40db8ba706c2 0x541ce881507d2 0x219c41e853d12d2 0x1d542eb800510a2)))))) (q (q (q (q (q (w 0x177c3ac86370d5e 0x15441ed887b0b8a 0xd42051c8730862 0x214400a88150232) (w 0x273c40a40bb90f6 0x133c5b4830514ea 0xe7c072862b0d16 0xea41d6871f073a)) (q (w 0x2ec53c851317be 0x1644043857111ee 0x219c41e80a318a2 0x1a0432c86af1052) (w 0x22f444987590c6e 0x1cdc3a989510e9a 0x237c5e7885d0eaa 0x21ec2e285df0eae))) (q (q (w 0x10c42a8800510a2 0x2543d0804910e6 0x1544b04049801a 0xec15a811906c2) (w 0x16400a86ed102a 0x21ec2ba800510a2 0x73409f405590e6 0x21e138811906c2)) (q (w 0x25440fb8025078d 0x165c39d87350d02 0x10e401c8780804b 0x21c40a8025084e) (w 0x23fc02a807104e2 0x15d433886c9099e 0x139456f89fd10ba 0x2144433883d09d6)))) (q (q (q (w 0x14414887310f6 0x10ac0368b10804b 0x176c5ab83610022 0x1d343988119019a) (w 0x20f400a80bb102a 0x1714439885110ce 0x156002882910f6 0x196421c84350179)) (q (w 0x9c433187671246 0x1a241e6857504ae 0x1540388b1111f6 0x2144433883d004a) (w 0x96002887310f6 0x2b7c5ab857500ad 0x156196832509d6 0xa2c1c8894f1595))) (q (q (w 0x2d5c1b0818f0ae6 0x15405d80cd0c9e 0x14f400a88150232 0x2144433883d004a) (w 0x20a443d85c510e6 0xcb4192831f000a 0x12404a800d0f42 0x2fb401d8824804b)) (q (w 0x94c17980ad0082 0x5440a82b50232 0x1714002885110ce 0x133c196832510f6) (w 0x14ec06582508083 0x1e042b88627154a 0x20541d483ad073e 0x29e45ef88c31182))))) (q (q (q (q (w 0x10429e801b0572 0xc9418f8867107a 0x1abc3a684310792 0x25443ac86370d02) (w 0x133c3aa87370ea6 0x1d5c46f8bcf10ba 0x21ec2e285510bb6 0x1e84002885110e6)) (q (w 0x20a40128095001a 0x196c0ac401b8092 0xc2408c83630d6a 0x91447b888904ae) (w 0x1d3444988bd0dba 0x214422884e90b8a 0x2eec1454025800a 0x33412283610de2))) (q (q (w 0x13a42e282b50232 0x95c51e404188a2 0x12627488bd1112 0x1e042678c670071) (w 0x217429e84a31186 0x1b443878731179e 0x205400a80490cee 0x177c5c5831f0082)) (q (w 0x1e84433802504c2 0x2542e28873001a 0x214400d887b1052 0x4ac50e4015800a) (w 0x21742eb83770c2a 0x265c3ab88df0ea2 0x21ec002832910e6 0x3194001851e8037)))) (q (q (q (w 0x13c427b8c6918ce 0x175c1bb86150036 0x1d5c46f875110ba 0x1d643638afb0f02) (w 0x21ec1948873132e 0x543d08095001a 0x1bdc00e8496801b 0x1a9c35689090cae)) (q (w 0x6e00181ea802b 0x1d141e689030b15 0x77c030401d84ca 0x2aa462a883f0842) (w 0x9622080a900ca 0xe61e7843d1901 0x106468888315c9 0xbcc4d984510029))) (q (q (w 0x74c3ad814917da 0x1d3432786990e1e 0x171415a871706a2 0x20cc1af836109ca) (w 0x17ec0718aca802b 0xec1d68765136a 0xe44313872f0dee 0x1a640a486870d1a)) (q (w 0x3a4073838f0e9a 0x20cc1b0835f002a 0xad42c385c509ca 0x219c41e881510f6) (w 0x1c43c87a1001a 0xfda00ac00510a2 0x35c0e989190dd2 0x224c45e83f30e36))))))) (q (q (q (q (q (q (w 0x193c32c8909113e 0xabc038814b0ca2 0x17142c383a90756 0x1c4061403b89ca) (w 0x1be432c814b00ba 0x1e04156803b0902 0x34433883d0082 0x1c43c87a11052)) (q (w 0x14428887b09ca 0x8ec03d804a8077 0x12615681db0186 0xf342fd894f0489) (w 0xeb44c889030e4e 0x9841f540558756 0xf0428384291716 0x940f78471073a))) (q (q (w 0x1d943748acb0ae2 0x245402a84810dee 0x1c3c0e9804900e2 0xe3c3a6864f0da2) (w 0x1e0407280e9055a 0x139431980410076 0x219c41e887b0b8a 0x21e43d0800d0b0e)) (q (w 0x13fc2508851000e 0x20a400a836d000a 0x184409e800c802b 0x20a400a885d001a) (w 0xee0648384802b 0x5f4395825d107d 0x5a4019404983de 0x58c0fa8185014e)))) (q (q (q (w 0x872024c1ef0092 0xab408881610842 0x64c55d405586da 0x15f40124057886e) (w 0x18cc1b68049004b 0x33242fd404980aa 0x22f40f5872704da 0x15c38780e51322)) (q (w 0x21ec2e284e515ca 0x161c0028851107a 0x1e043d08071001a 0x1c43c82bd0092) (w 0x43c00684ff0942 0x46440a836d022e 0x1442887a1002a 0x256465340079052))) (q (q (w 0xc1b240498c22 0x133c01c804918d2 0x1c42e800d0c22 0x46440a836d021e) (w 0x1442887a1002a 0x1f3465540039052 0x1e26285a10b4e 0x5602e82cb0c8d)) (q (w 0x7201cc45d0595 0x205408c8aef0972 0x8044288867107a 0x140018329032a) (w 0x31c4428401d8f42 0x156002885d0093 0xbe462a895f0095 0x1e1421984b506a6))))) (q (q (q (q (w 0xca40ca800510a2 0x21ec3d080030c66 0x2542508055003a 0x21ea00ec00510ba) (w 0x214440a8119001e 0xc04a87a1000a 0x1f44114868c801f 0x90413b40558702)) (q (w 0xda446283390ba6 0x1861b98b2680af 0x2fbc49987d11195 0x1cac03081390446) (w 0x18ac1e683db00ae 0x39c087811717ca 0x53c0a684d501ca 0x1e841bb8867107a))) (q (q (w 0x3c00e83290bae 0x25400185c509ba 0x1442884eb09d2 0xc8c12c805480c3) (w 0x22f436289970bba 0x19443278657113e 0x20f42e284eb00c2 0xca4002885110ce)) (q (w 0x4e202ac003012a 0x18611a829918aa 0x17432382c30892 0x1e84007887b00aa) (w 0x3e00e84dd001a 0x227c073814902b5 0x1a9c34e824f1212 0x2d7c1ad8ac1030e)))) (q (q (q (w 0x171419482b50232 0x18cc02b803880cb 0xc1bb800d01ca 0x8bc12c868c80db) (w 0x22f436280d70fa2 0x195c48488f101f2 0x52c08086510c9e 0x23c075407b8652)) (q (w 0x1ec087808782aa 0x13ac032881500da 0x2144433883d09d2 0x2542eb80050b0e) (w 0x1e0400e844909ba 0xc3d0800f0322 0xb0c030408f801a 0x23c032805d102a))) (q (q (w 0x1e04224887b09d2 0x2144433800f0322 0x342c387a1000a 0x137404a801d0006) (w 0xc4467c8154801f 0x244041406186ee 0x29405480a10e56 0x1841528811173e)) (q (w 0xddc07284cf00ae 0x1e0422484dd0bae 0x7403880550322 0x2540078209102a) (w 0x1e8400685870006 0x58c3b8872a80af 0x20c5cf8173005a 0x2a452c8c650052)))))) (q (q (q (q (q (w 0xa615288110126 0x1ec08781550056 0x1124104881500ae 0x13ac02a81910f02) (w 0x161c4288867107a 0x25400e8005001a 0x3c3d0807109ba 0x372007c87b0006)) (q (w 0x23c407c86c5044a 0x53c32886571212 0x100c04f402d8652 0x18f456580b50172) (w 0x9f435e86c3117a 0xd5c1ae868b057e 0x31a202ac5c501a2 0x1543c0806d00ea))) (q (q (w 0x1a2c11183110112 0x2644315863b099e 0xb407280e901ce 0x994068835d06ae) (w 0x342c38867107a 0x7419485d706ee 0x3c5e888150b8a 0x214400187a1012a)) (q (w 0x11741614055800a 0x117202bc13118aa 0x21c6348b350c66 0x1e0422482ab00ae) (w 0x2f4440a80550322 0x1e84002800d10a2 0x740078003012a 0xf2c2bc405590f6)))) (q (q (q (w 0x22f45c484bb1596 0x1af435f81af0aae 0x29f401f8bef0016 0x240c31587270e12) (w 0xb407480e71322 0x994068835d06ae 0x89a005c5c50652 0x22f408683e704ae)) (q (w 0x193c48488f101f2 0xa2016c3290ca2 0xac51680298892 0xb6016814a8057) (w 0xb407284cf02e5 0x234568803302c2 0x43c09b8c550052 0x6443c084490056))) (q (q (w 0x20f45e888150016 0x342c3885110ce 0x7427f87a1000a 0xc02a800f012a) (w 0x13c40aa400b90f6 0x2054165823500ae 0x254002885117a2 0x1c402e800f0006)) (q (w 0x1e8400586470892 0xe43d800d003a 0x774019816b0dd9 0x16429a8a2903ae) (w 0x48c0fd81508017 0x2e02c800b0a6a 0x3640a81db1071 0x14d407981dd0095))))) (q (q (q (q (w 0x6ca005c0590016 0x38464f854f0bd2 0x1c3c3988bcf096a 0x2c2b883f30d32) (w 0x21e421a81bb007a 0x21cc00288510006 0x1fc4538498801f 0x54401e81c100ee)) (q (w 0x16400581230376 0x32da00ec0e50006 0x3a014c93b083a 0x6ec01e8029003a) (w 0x21ec27f80590246 0xad4002800310f2 0xc414800d1052 0xe4c53a89d2801b))) (q (q (w 0x2cbc44988bd0faa 0x139415a81af0362 0x9ec1f18b56801f 0xe4403481f70eba) (w 0x91453a8bcf0572 0x286439b88df05e2 0x226444988bd0cfa 0xb6c34c869f0d42)) (q (w 0xad429e83ab001e 0x3c16d401d89ca 0x7424086f90c6e 0x78c601400f89ca) (w 0x3ec01b816f0246 0x2f3c3c084b5068e 0x1b4438787311186 0x76072853d0cee)))) (q (q (q (w 0xae41c8806918b9 0x19ec34f8a190e6e 0x9141c98a75067e 0x226444988bd05e2) (w 0xea41d583ad003a 0x139415a853d0006 0x144288879001e 0x48a015c83d10ce)) (q (w 0x230c01487810812 0x286439b801d06a6 0x1bd444988b30d02 0xc01584810df2) (w 0x13fc00784e50a7a 0x219c002885110f2 0x20a443d8873107a 0x8e40fc400d801a))) (q (q (w 0xbf41a285b3070a 0xdb4180818303c2 0xc00688150252 0x20a2006c8791052) (w 0x11940ae400f8156 0x14942d080070afe 0x344ae81c70aba 0x9a003c82910f2)) (q (w 0x1c006c4ff0bae 0x2ba42ef401d9052 0x1c44387889f1126 0x32452d402b95c6) (w 0x48c25a818b040e 0xc15480ff02a2 0x177c1c7874c805b 0x5440918019005a)))))))) (q (q (q (q (q (w 0x1442884e5107a 0x161c07f887b0b8a 0xd0c448402d8006 0x116447f846f02e6) (w 0x12d40f8403f82be 0x1fc3c08437007e 0x139407f802d0382 0x21ec2e2800510a2)) (q (w 0x1c414801d0006 0x18e43998512803b 0x26840f68552805b 0x2d5c2b983ab1622) (w 0xac2d484b9005a 0x10d427285c50e7e 0x219c41e88150a7a 0xae002885110f6))) (q (q (w 0x1566068a570191 0x175c00186130056 0x1c00e887309fe 0x74c0d1402b9052) (w 0x1d3434c870f0bba 0xfac25c88cc80af 0x8ac24084070356 0xd7c02b889307e6)) (q (w 0xad42e2873f06c2 0x126002804880af 0x444030c1e10075 0xc0403980b102c2) (w 0x2054094836d0c66 0x20f443d80ff00ae 0x214402485870006 0x1c00e802b000a)))) (q (q (q (w 0xa3c07640079052 0x22ba00ec3870716 0x160c0c681850962 0xae07685e904d2) (w 0x24c4211841f0319 0x2c00e802b070a 0x760dd803d0052 0xc27f810f10f2)) (q (w 0x7040a8402b800a 0x21e4084802a8093 0x9a015c0071052 0x1fc01f402789fe) (w 0x12d407f81510382 0x3043c0403f8006 0x237c284843705aa 0x177c3ac87570c6e))) (q (q (w 0xad443d84e50b8a 0xac01f800510a2 0x20a4003810f0006 0x34154803a80af) (w 0x20541b6830103aa 0x1c087882900ae 0x100438e400d8056 0x187429586cb0a9e)) (q (w 0x6600c802f074e 0xae2b385690139 0x1b4c1f385cd0ab5 0x22443ae871d0446) (w 0xac4408695073a 0x20f43c0806f0032 0x4c29e811d0236 0x5d40ab817b001a))))) (q (q (q (q (w 0xc428800701fe 0x1426c8829068e 0x16f40b7402f90f2 0x12d41ce895280af) (w 0x1d7a032c46b08da 0x197c44480cf0b9a 0x1b61e68b5711f6 0x2c4403685510fb1)) (q (w 0x16a429e806f050e 0x2c4203ac43509ca 0x1984036862100d2 0x14345e181990972) (w 0x14f421a811d0236 0x12e42ef407789ca 0x1dc3888147113e 0x4c2d4802d00ea))) (q (q (w 0x1d621a84e50b8a 0x1b8c396875f0bf5 0xeac23b83950d1e 0xd840d5855280ef) (w 0x2d9435989550362 0x20f41ff857d13fa 0x13942c382b510ce 0x1ee2e2800510a2)) (q (w 0x5e411f819f0b85 0x1de15a8076810f 0x22f433d8a751149 0x1d643a686af0c6e) (w 0x29d402f408f8bbe 0x23fc03940918cf6 0x43c1a380ff005e 0xc414800710f2)))) (q (w 0x22f4048402f896a 0x1c6c38786af0c6e 0x1394009802f15c6 0x1c08d800d10ce) (w 0x21cc43d800510a2 0x5f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,137451907014708),(1,16644243509),(2,1761333),(3,9150021944912191594518),(4,249),(5,626472622134727647064292007976),(6,9150021944912191594536),(7,1139547061340340264),(8,314474553079813667132507963450),(9,38387564173804538637443113),(10,9150670547919585878025),(11,792336938111085706143752126505),(12,2860149080320921236700786363342854),(13,15101173908),(14,5132063720527172447974210300723240),(15,12953559092),(16,166646381895917574),(18,614091104903988228819822723217),(19,9298276037811550036008),(20,1008923977631383702),(21,1139541007517458564),(22,37783433377461888755277865),(23,614090799609954908732670795829),(25,12483674284),(26,5132063720527024347046032489914400),(27,990895281846403185),(28,9150670547926700400680),(29,106115624206510),(30,12953575596),(31,9150454337757633749032),(32,436900842579345425),(33,9150598491436872237260),(34,140752589619407),(35,128452463979657058266193928),(36,689133216293077032),(37,9798992004),(40,15237834833441195745320),(41,118207768731700),(42,140750441865369),(43,42041379171207484282230030099467608200),(44,1089576),(45,81373725884456),(47,51509734987502575441508606129801043986),(48,869299193969508519),(49,11437553313092724973609),(50,534853571037518720299990384648),(51,626470203692387254339890094120),(53,2398355975300804952081),(54,11602063187184293906226481558859660895179262754839),(57,9150274193776230678673),(58,95044101707482678591533736210628603195972249159139351),(59,11602029744235266839547322052677117401324686057495),(61,1520415933059380661891787826850632280485263576133970239511),(62,84121834528808),(63,84122371432488),(64,648593671881523241),(65,684622468900487209),(66,824250001341349928),(67,529900603615115860016915456041),(69,21104030014087648528573044235503476758),(71,11602063208964359312324518307495731340333593804806),(77,9150575965740274655380),(82,8892312542607792283784),(87,12685000756),(89,12953264180),(91,999903582424842372),(98,10268885128),(104,38387896201692564689485856),(105,113812742463654),(106,16644759705),(109,72543814246061062355009672),(111,103365100068916),(119,122060555886739),(120,90170222338100),(122,10000425012),(125,990895282383364229),(126,10268876852),(129,65289927305011402011459716),(130,13023838200941087367185),(131,16980517057),(133,1220660),(137,106115489988780),(138,106115691372716),(144,12819292332),(145,136349710737540),(146,1116993323170717828),(147,1843353),(150,100617260572807),(157,1139531663682142356),(161,8117436669633389183108),(169,123709756219444),(170,999899734134145169),(178,37783433354953239219011661),(183,1139531663681945745),(188,117661570089093),(192,139104395731127),(193,106115154411670),(208,136355616866519),(210,106115154460847),(212,118211594543254),(213,33854018531760832929873966),(222,9335137989765790597265),(223,11073388584),(224,84122438541352),(226,824257148368265256),(228,774709854475821097),(231,15101255732),(232,1324083581899038726),(235,11745419304),(237,12282290216),(238,11208286248),(243,819750800901324841),(244,13153763368),(245,14497194132),(247,1810638),(254,792724804889280552),(255,12013690932),(257,1085488469428805780),(258,8855234388183684874281),(261,4828255626172903863421369770274529025133264902),(263,12953575613),(267,13577312602188096708653),(271,38386973832963681350492182),(277,1540284404982276118),(281,97867541938228),(283,103365100077108),(290,1540300897656692758),(291,1135039063399112893),(294,120410953179188),(299,1720444885033271343),(310,14698610836),(319,792724803009544232),(320,2535563662182935433296210846433284),(328,97318524297256),(329,74962293128647417600811148),(332,1085481871150817416),(336,990911779219030164),(337,34155733378734739530481672),(340,132504104607784),(341,132503030603816),(349,118211258556468),(355,74962293128619374752178216),(357,1085487366695616552),(359,1085468125242130472),(367,97868145918004),(369,14429610036),(370,120960709066804),(379,990898031229567028),(381,9445872506202152689814),(391,120960708714548),(392,76170444067899766597582901),(393,13577375657531822956585),(395,15838781492),(396,1089588),(398,1139540462862303411),(407,37480611406061045989883948),(412,14698381460),(414,16174653492),(421,9445818456959444811921),(424,15237582613719651115030),(442,1076465876877131958),(445,2072628),(449,1753174),(457,1540282755446136851),(459,82473305399348),(482,16174669959),(501,4132570614954423861292),(505,15237582622516415488022),(508,1585320401457127441),(514,112712559526033),(518,16174669990),(523,34156213124694392430731296),(553,14631420108),(558,1116972981668618280),(560,1835104),(578,12953354292),(579,309517653216830649460676886550),(597,129661795582611912733114394),(623,11363757335096324431892),(674,123324527485173324740878398),(695,1135039063399170220),(700,1648379043718479918),(719,1540282755446136839),(724,4612122919274396909628),(765,115465919361883271978532942),(789,1823994134176776196),(793,1499283),(795,3547445),(800,106690655276233193636855816),(802,1769972931565568044),(803,136349105725449),(805,14967038149),(809,11806353092076122742801),(818,3318049),(826,3350823),(832,3547433),(837,1819512527466643500),(838,1842030525603495980),(842,138003474841748),(852,3137847),(855,3547447),(867,3547457),(884,14093884498192760496175),(886,131951194325124),(898,37480611536681379444654146),(910,508966136084504593),(914,1445725307562344510),(917,136354073264332),(923,3481969),(927,38388006882169101574660118),(930,436896997912608790),(992,138554573168781),(1022,1499188),(1023,1585336894333091919),(1028,1491011),(1049,38388006895679900456771609),(1050,1116998822943662096),(1055,136349240836228),(1080,123709555318932),(1088,139105000063164),(1092,1720444885033271358),(1097,3383639),(1109,15973474479),(1112,13023973324872827199510),(1113,12655038443398636167190),(1115,15237402456538739040278),(1118,3383679),(1122,14698053772),(1124,38388006895679900658098201),(1129,3137889),(1133,1400652473018236964),(1135,3514721),(1136,2892097),(1140,314474552489409746191140593681),(1149,262470492037476332793191841836),(1151,14765490323),(1167,314470926191642825358326612016),(1169,314474553079809160784370073648),(1179,16174997711),(1180,11806488200064608370720),(1186,15973662926),(1192,3449161),(1193,31435650401719606072344584),(1194,38387896201690914952200230),(1220,106115154460822),(1222,1085473625686335641),(1223,11437553318590417379366),(1227,1711437685778513980),(1229,1589806406750928928),(1232,4685981958660562739248),(1272,12101573072442370629640),(1296,9150274191577006022788),(1331,591773726342617124230306185264),(1333,136353871487108),(1338,1720444882952609847),(1349,1085481321462112396),(1363,1720480069539577939),(1365,1085481319381696648),(1380,38387896273767753061204000),(1381,1720444885033402462),(1401,120960977502356),(1407,84122707042437),(1416,4685981958660562739208),(1434,1085480221950484616),(1442,122060220809351),(1443,16980517028),(1445,115457101809195093984813111),(1451,2576128490155799620174094440783916),(1457,999919528296767623),(1460,120959433810068),(1487,130306893258900),(1489,1153051809688305837),(1493,1949831),(1505,12987079838376689066064),(1511,12987079847173117673559),(1512,38388006882169101775986713),(1518,32040076413534074168787010),(1519,12101532530699741241369),(1526,32038674249289998237229062),(1542,140750441906359),(1543,7305658333200229924999),(1544,1720444882952626235),(1565,12987016787982039916561),(1574,1153054011597119655),(1587,1117016417277452433),(1590,136343804436535),(1600,9445849982156702089420),(1611,990896933999665300),(1612,9298240007367076315284),(1616,4169401061503622692881),(1624,37480611406061045989883941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543174 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd142b4831d1311 0x205426c810f0306 0x1c4148879005e 0x20f403a887a805f) (w 0x1c001814110ce 0x144288873001a 0x184c02a4075805e 0x20542eb84ff0006)) (q (w 0xbe414802f00ea 0x1340bc8143010d 0xbac087807b0a6a 0x161c27285c500ee) (w 0x214407f883d10ce 0xec2bf8003000a 0x12e425b84ff0052 0x3fc0a884b50406))) (q (q (w 0x43c43d810710f2 0x1b201dc003000a 0x88c04d81cd07fe 0xd4c01e820f12aa) (w 0x12dc25c80ff0076 0xad4433883d096a 0x41c43c85c509ca 0x14428887b0006)) (q (w 0x21ec27285c5011e 0x47408d8867107a 0x14428810710f2 0x20a40c088788077) (w 0x80c0308300807b 0x205425a80ff06da 0x3401788290076 0x1560018007021e)))) (q (q (q (w 0x1c9c11183090c89 0x15e40c184510956 0x2f0c3ff842f0356 0x237c4448acb04ae) (w 0x177c3a68757117a 0x139401e85c500aa 0x43c433883d10f6 0x20542c3800510a2)) (q (w 0x1c006802f0076 0x85c19740079052 0xbe39b835f001b 0x22c201dc6f51166) (w 0xbe2728715005e 0x20f407d80190f01 0xe7434a4019896a 0x1bc14388810546))) (q (q (w 0x5ea015c7810056 0xc7c00180ff0032 0x151200cc4b5000e 0x7cc4f8839f05da) (w 0x17c315806912a6 0x29d410b868d0d16 0x1a0445e89510e6e 0x1c3c38987150d5e)) (q (w 0x10d42728bcf0e36 0x47408d80130a7a 0x26409180b6807b 0xffc27e809b0e56) (w 0x219c41e835316ae 0xf0202ac17b10f6 0xb5c1d584290046 0x254447d80690362))))) (q (q (q (q (w 0x1d840e682810c6e 0x22244aa811b0ece 0x12dc25c80550e7e 0x1394433883d096a) (w 0xcb419285c5056a 0xc7c00180ff0672 0x14428887b09fe 0x2f0c1a8870e8047)) (q (w 0x2b2202ac4e5086e 0x1540cc874507d6 0x1cfc1b0868b0cca 0x21ec2e284e510ce) (w 0x2f0c46985fa80ab 0x18a02fc4e5086e 0x122030c6e90d52 0xc07f88ff0246))) (q (q (w 0x1c18f84b500b2 0x15c41d4800a8093 0x139400183f30902 0x2e449800510a2) (w 0x1c3c005810f0039 0x2f3c00184ff1052 0x214443d88730092 0x2e4148027000a)) (q (w 0x2f0c25a8c97007d 0x237c07f8339058e 0xe141a988890eca 0xc7c41482a90006) (w 0x3c43c84e5000e 0x14428887b0016 0xf9c38e87808017 0x11bc3828073073a)))) (q (q (q (w 0x6422783ab0246 0x167c115847d0902 0x10d4272803b0726 0x23fc07f80130a7a) (w 0x2c001883d10ce 0x2144003831f096a 0x14ea007c87b000a 0xac658830714ce)) (q (w 0x204027804d050e 0x1cc0a880190f02 0x3c087811b023a 0x12d407f88ff02f6) (w 0x1394003831f10ce 0x2c009853d0006 0x21e443d800510a2 0x2f3c01e802e801f))) (q (q (w 0x1c433883d001e 0x14f421a800510a2 0x3e005887b0026 0xf41c383531161) (w 0x175c0118613179e 0x219c41e8873001e 0x2c2728007063e 0x14428887b09fe)) (q (w 0xffc02f400f9052 0x1cc08987810136 0x17142c388ff0406 0x4e07f810710f2) (w 0xab454580930225 0x7bc1ff805f0f02 0x1a34087872f0026 0xcb4011806100aa)))))) (q (q (q (q (q (w 0x41c43c85c5064a 0x504433800f0b0e 0x1c18f88290006 0x2c002885110f6) (w 0x20418e812c801f 0x5445cf80970126 0x812009c17b0306 0x11bc1c285b5034a)) (q (w 0x3ec04b8031022a 0x3fc0bd8013024a 0xc7c4148003096a 0x3c40a800b000e) (w 0xc4c006401390f2 0x1c5445e87371822 0x219c0098bcf0e1e 0x14f421a84e5000e))) (q (q (w 0x1442888730016 0x184c606400b90f6 0xc7c414800b0bae 0x3c40a84ff000e) (w 0xc0078815131a 0x1e003831f1052 0x104c60780ef0dd9 0x75c06380db0822)) (q (w 0x29c03f80670522 0x22ac0c2400b82de 0x247c039857102be 0x29c00582850a7a) (w 0x1e0426c80ff02de 0x10d410f8ca1021e 0x21ec1ad84e50006 0x21cc002885110f2)))) (q (q (q (w 0xfe2005c4ff000e 0x263a006c1971336 0x1b6a007c2b511b6 0x1c8429f83bf0416) (w 0xea400781d10cea 0xe740fe81ad0a6a 0x97c213845708de 0x92414c82cb06ea)) (q (w 0x5bc03f80570432 0x139400687810556 0x161c1ad82b505d6 0x47408d810f0016) (w 0x21e407f84d9043e 0x214427f883d10ce 0x21ec0038377000a 0x9cc5f6400d8006))) (q (q (w 0x1b1c357837f131e 0x1e040cb83f90e36 0x23fc19c81c10596 0x3418f83270642) (w 0x474005835b09ca 0x21e407f84d9043e 0x1c002885110ce 0x2d1a006c00310f6)) (q (w 0x5bc57f82130392 0xfe2007c0ff09b2 0x340078781020a 0x1394001821f021e) (w 0x21ec003835b10a2 0x2e005800510f2 0x137c169811d0041 0x2d2c3b38637043e))))) (q (q (q (q (w 0x50415a800b0652 0x214443d80070006 0x4a4062400b800a 0x1c3c61d878100fe) (w 0x3642884e500a2 0x61425880d309f9 0xa40f080a702aa 0x65c090813b0f02)) (q (w 0x136417d8035173e 0x4a41bb861b09ca 0x3fc27f885110f6 0xa143928016801f) (w 0x440b240138b8a 0x15d4009835711f6 0x171401689230b52 0x14f414284350652))) (q (q (w 0x4400788788023 0x34142853d1342 0xc433883d10e6 0x205443d84e5000e) (w 0x3600288510016 0x76c17f81c50109 0x1f41678780801f 0x3c387812507f2)) (q (w 0x1394003800300a2 0x2144005881510f6 0x194a007c00d000a 0x303a008c3f911c2) (w 0x2a9c23d401383ca 0x22f444983a90052 0x6603c8a20802f 0x1caa00ec4d90379)))) (q (q (q (w 0x7ba010cb35004a 0x8415283111556 0x7443c888906a6 0x4c025808d118a) (w 0x3407f86330032 0x4a400b88bd0f02 0x3c008800b102a 0x1c1bb84e50006)) (q (w 0x1442884ff10f6 0xa9459a8292802f 0xc07f88c50622 0x48401480128043) (w 0x840468093107e 0x1d3443c8997096a 0x18cc00b801d0032 0x443c0800d01fe))) (q (q (w 0x214427284ff001e 0x21ec0948377000a 0x2c40a8003000e 0xfe414186408023) (w 0x2240378437032e 0x13940de817b0f02 0x34005881510f6 0x1364428831f001e)) (q (w 0x44194887901fe 0x160018005000e 0x1442e81270005 0x2d1402540038012) (w 0xce42028452800b 0x3f402d8102800f 0xc0298455092a 0x36001824c8017))))))) (q (q (q (q (q (q (w 0x11541d3864b0009 0xdec0048878800b 0x11c361400f8006 0x461ad8939082e) (w 0x2d8a009c7fd1029 0x3c4229804b095a 0x125418782bb00a6 0xc0df87a10016)) (q (w 0x11743c0400b8706 0x344087819702a2 0x13942e2835b0e7e 0x8dc078831f1052) (w 0xc0df800f01fa 0x1e82005c00b0f42 0x12140058461024e 0xe0a005c003037e))) (q (q (w 0xc1cb401781aa 0x43c00180fd00e6 0xd6c474873f0f02 0x66414800f09ca) (w 0x10f424e84cf0085 0x21c4001815308a6 0x64230849d01fa 0x1274022401d8006)) (q (w 0x3c2eb801d0c2a 0x3f4438815308a6 0xc00c8461093a 0x2e3d0800b002e) (w 0x5e001801f000d 0xc00580b30f41 0x149c12385288017 0xc0df800f0bae)))) (q (q (q (w 0x2e005887a8033 0x8ca00ec0030631 0x1212010c1ff01ea 0x6464c40238006) (w 0x6fc00785d70a4e 0x9fa00cc0030216 0xc02e86470556 0xb8c00281e8804b)) (q (w 0x8c41440278006 0x9e01388508047 0x9c00788c910f5 0x82014c85d0016) (w 0xa401140218006 0x52014c003037e 0xdf40a6831f0672 0xd6c45b86bd0c9e))) (q (q (w 0x21ec001810b0232 0x37c19c8038802b 0x14da015c0030216 0xc7c06f883f03ba) (w 0x46400a84870752 0x2f741e040158006 0x22dc3a686d10bc2 0x75c01285350752)) (q (w 0xac2cd831f015e 0x6443c084cf0696 0x137427584e9002a 0x153c43d839d0e7e) (w 0x31b429380590a52 0x6fc1758809001e 0x2c013811910ce 0x56001802909fe))))) (q (q (q (q (w 0xa400a84cf0031 0x5600181bf0046 0x59c01983c50095 0x7bc1508175001a) (w 0x7419e810b003e 0xca00cc003126e 0xecc04984250b06 0x13dc21f80a902c2)) (q (w 0x5c17b803702f6 0xc085801f099e 0x20fc2918020802f 0x15fc2068bab189a) (w 0xc640068af30066 0x24dc19e81a103de 0x42c00785d70c2e 0x360018377039e))) (q (q (w 0x3600680191051 0x10d429e80710021 0x2c43d8285032a 0x21740068873002a) (w 0x2e8a008c003039e 0x1f042b7817102fe 0x135c0d48a6b062e 0xb8c00282e503de)) (q (w 0x42c22a85d70c26 0x7c0e7800d001e 0x214400180111052 0x1341d98534800b) (w 0x1104052400d8106 0x20a40208781055a 0x21ec08c88c909ca 0x3c2be801d001a)))) (q (q (q (w 0x7ac1368453002a 0x1423984ff0942 0xc085800b0282 0xe2400088348023) (w 0x1941a9801f0b62 0x20cc30988290082 0x1c42eb88c909ca 0x13fc250810b0232)) (q (w 0x10d429e814108e6 0x2c007801110e6 0x21ec0018015000a 0x14cc14c81e68003) (w 0x364a28bab001a 0x15fc2be80af000d 0x1ac3c08449001a 0x4640a082eb06b6))) (q (q (w 0x11cc43d801d0216 0x2c002800110ba 0x114a003c003002a 0xd2c2d284b10afa) (w 0x5ec04e82ad0892 0x20a4308801f05ee 0x133c19e801d000e 0x42c000885d0036)) (q (w 0xc7c19c40078006 0x32043c0808b18ce 0x2c4430a806b09d2 0x4642eb835b17a2) (w 0xddc29e84cf0216 0x21ec001887300e2 0xbc41228b56801b 0x1b442a886af1126)))))) (q (q (w 0xe745ef871d0db6 0x88c16f8b690566 0x5c3c0809d0872 0x219c17588091622) (w 0x21cc29e811900e2 0x7c0bd87c1062e 0x6c0068829099e 0x1c000885d0216)) (w 0x2c002800f0bae 0x4c43d8003002a 0x90006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h80 h92 h100 h106 h114 h115 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2543174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4047 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1038 u116 116),(R u37 Z1959 37),Z3302⟩,⟨(R Z190 u100 100),Z1198,(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨Z499,(R (R Z1392 u92 92) u123 123),Z2437,Z3742⟩,⟨(R u79 Z764 79),(R (R Z1632 u28 28) u64 64),Z2842,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),Z3319⟩,⟨(R u79 Z331 79),Z1222,(R Z2274 u100 100),Z3569⟩,⟨(R Z538 u15 15),Z1501,(R (R Z2511 u50 50) u51 51),Z3800⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1737 u42 42) u50 50),(R Z2907 u116 116),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),Z2047,Z3399⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),Z2358,Z3616⟩,⟨Z565,Z1539,(R u37 (R u21 Z2710 21) 37),Z3839⟩,⟨(R u114 Z925 114),(R (R u36 Z1840 36) u44 44),(R (R (R Z3104 u92 92) u116 116) u122 122),Z3999⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4140 u127 127),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1167 85),(R u106 Z2145 106),Z3470⟩,⟨(R u65 Z449 65),(R (R Z1336 u92 92) u122 122),Z2385,Z3665⟩,⟨(R u79 (R u78 Z647 78) 79),Z1571,(R u114 Z2792 114),Z3883⟩,⟨(R u115 Z980 115),(R u37 Z1908 37),(R (R Z3184 u58 58) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u37 Z1971 37),Z3306⟩,⟨Z247,Z1202,(R Z2219 u123 123),Z3522⟩,⟨(R u106 (R u78 Z503 78) 106),(R u21 Z1461 21),(R (R Z2456 u44 44) u64 64),Z3749⟩,⟨(R (R u79 Z773 79) u80 80),(R Z1656 u80 80),Z2863,Z3921⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u36 Z2016 36),Z3323⟩,⟨(R u79 Z335 79),Z1226,(R u37 Z2291 37),Z3575⟩,⟨(R u79 Z544 79),Z1513,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3821⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u57 Z2924 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2057,Z3417⟩,⟨(R Z405 u80 80),(R u121 Z1280 121),(R u78 Z2365 78),Z3620⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1543 78),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨Z930,(R u37 Z1873 37),(R u57 Z3112 57),Z4009⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4157 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1171 85),(R (R u106 Z2164 106) u122 122),Z3488⟩,⟨Z473,(R (R Z1340 u92 92) u122 122),Z2394,Z3675⟩,⟨(R u78 Z654 78),(R u79 Z1582 79),(R u114 Z2797 114),Z3895⟩,⟨Z989,Z1931,Z3199,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3310⟩,⟨Z286,Z1214,(R u106 Z2250 106),Z3545⟩,⟨Z515,(R u85 Z1481 85),Z2467,Z3759⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R Z2880 u64 64),Z3925⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u36 Z2023 36),Z3331⟩,⟨(R Z349 u69 69),Z1231,(R u101 Z2317 101),Z3591⟩,⟨(R u79 Z550 79),Z1527,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3826⟩,⟨Z897,Z1809,(R u121 Z2940 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4130 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3433⟩,⟨(R u1 Z421 1),Z1305,(R u78 Z2370 78),Z3652⟩,⟨(R (R Z612 u80 80) u92 92),Z1548,Z2767,Z3875⟩,⟨(R Z959 u51 51),(R u101 Z1891 101),(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4161 u127 127),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1189,(R (R u106 Z2169 106) u122 122),Z3501⟩,⟨Z488,(R (R Z1364 u28 28) u59 59),(R u79 Z2412 79),Z3718⟩,⟨(R (R u78 Z718 78) u80 80),(R u79 Z1591 79),Z2806,Z3901⟩,⟨(R Z1011 u28 28),(R u101 Z1935 101),(R Z3209 u122 122),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4064 u127 127),Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R Z3314 u127 127)⟩,⟨(R u78 Z291 78),Z1218,Z2259,Z3563⟩,⟨Z522,(R u85 Z1490 85),(R Z2484 u80 80),Z3763⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R Z2885 u64 64),Z3931⟩⟩,⟨⟨⟨Z87,Z4095,Z87,Z87⟩,(R u85 Z1106 85),(R u36 Z2030 36),Z3341⟩,⟨Z379,(R u57 Z1245 57),Z2343,Z3612⟩,⟨(R u79 Z556 79),Z1533,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3830⟩,⟨Z921,(R u36 Z1828 36),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),Z3439⟩,⟨(R u65 Z441 65),(R Z1313 u58 58),(R u106 (R u78 Z2374 78) 106),Z3658⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1558,(R Z2776 u50 50),Z3879⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),Z3178,Z4017⟩⟩,⟨⟨⟨Z178,(R Z4165 u60 60),Z178,Z178⟩,Z1193,Z2188,Z3509⟩,⟨(R u106 Z495 106),Z1384,(R u79 Z2421 79),Z3724⟩,⟨(R u78 Z722 78),Z1609,(R Z2829 u51 51),Z3908⟩,⟨Z1016,(R u101 Z1940 101),(R (R Z3233 u59 59) u64 64),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1961 37),Z3303⟩,⟨(R Z191 u100 100),Z1199,Z2201,Z3517⟩,⟨(R u106 Z500 106),(R Z1393 u123 123),Z2439,Z3745⟩,⟨(R u79 Z766 79),Z1641,(R u115 Z2851 115),Z3916⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u101 Z2000 101),Z3320⟩,⟨Z332,Z1223,Z2276,Z3570⟩,⟨(R u79 Z539 79),Z1504,(R u114 Z2586 114),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 (R u106 Z1755 106) 114),(R Z2908 u116 116),Z3938⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4100,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1111 85),Z2051,Z3401⟩,⟨Z402,(R u121 Z1271 121),(R u78 Z2359 78),Z3617⟩,⟨Z566,(R u78 Z1540 78),(R u37 (R u21 Z2716 21) 37),Z3840⟩,⟨(R u114 Z927 114),(R (R u36 Z1842 36) u44 44),Z3105,Z4000⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4154,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1168 85),(R u106 Z2147 106),Z3472⟩,⟨Z455,(R (R Z1337 u92 92) u122 122),Z2387,Z3666⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1574 u15 15),Z2793,Z3884⟩,⟨(R u115 Z981 115),(R u37 Z1910 37),Z3186,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u37 Z1972 37),Z3307⟩,⟨Z259,Z1203,(R Z2220 u123 123),Z3524⟩,⟨(R u106 (R u78 Z504 78) 106),Z1470,(R (R Z2458 u44 44) u64 64),Z3752⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1657 u80 80) u92 92),Z2866,Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u36 Z2017 36),Z3325⟩,⟨(R u79 Z343 79),Z1227,Z2299,Z3577⟩,⟨(R u79 Z545 79),Z1515,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R Z2058 u100 100),Z3424⟩,⟨Z406,Z1282,(R u106 Z2366 106),Z3632⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨Z936,(R u37 Z1879 37),(R u57 Z3117 57),Z4010⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,Z1180,(R (R u106 Z2166 106) u122 122),Z3491⟩,⟨(R (R Z481 u14 14) u42 42),Z1341,Z2399,Z3680⟩,⟨(R u79 Z656 79),Z1584,(R u114 Z2798 114),Z3898⟩,⟨Z990,(R u101 Z1932 101),(R Z3205 u122 122),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R Z3311 u127 127)⟩,⟨(R u78 Z287 78),Z1215,(R u106 Z2252 106),Z3546⟩,⟨Z516,(R u85 Z1482 85),Z2469,Z3760⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R Z2881 u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1102,Z2025,Z3333⟩,⟨Z372,Z1235,Z2325,Z3598⟩,⟨(R u79 Z551 79),(R u78 Z1529 78),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3827⟩,⟨Z900,(R u115 Z1810 115),(R u121 Z2941 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3434⟩,⟨Z429,(R (R Z1310 u28 28) u58 58),(R u78 Z2371 78),Z3653⟩,⟨(R (R Z614 u80 80) u92 92),Z1553,Z2768,Z3876⟩,⟨(R Z962 u51 51),(R u101 Z1894 101),(R u121 Z3150 121),Z4014⟩⟩,⟨⟨⟨Z172,(R Z4162 u60 60),Z172,Z172⟩,Z1190,Z2170,Z3505⟩,⟨(R u106 Z489 106),(R (R Z1365 u28 28) u59 59),Z2413,Z3719⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1596 79),Z2814,Z3902⟩,⟨(R Z1013 u28 28),(R u101 Z1936 101),(R Z3210 u122 122),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4065,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R Z3315 u127 127)⟩,⟨(R u78 Z293 78),Z1219,(R u106 Z2261 106),Z3564⟩,⟨Z528,(R u85 Z1493 85),(R Z2485 u80 80),Z3764⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z2887,Z3934⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,(R u85 Z1107 85),Z2031,Z3384⟩,⟨Z383,(R u57 Z1248 57),(R (R Z2351 u14 14) u42 42),Z3613⟩,⟨(R u79 Z557 79),(R u78 Z1536 78),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3832⟩,⟨(R u114 Z922 114),(R u36 Z1831 36),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨Z139,Z4137,Z139,Z139⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z3443⟩,⟨(R u65 Z443 65),(R (R Z1314 u28 28) u58 58),(R u78 Z2375 78),Z3660⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1560,(R Z2778 u50 50),Z3880⟩,⟨(R u115 Z971 115),Z1905,(R (R Z3179 u58 58) u64 64),Z4018⟩⟩,⟨⟨⟨Z179,(R (R Z4166 u60 60) u127 127),Z179,Z179⟩,Z1195,(R (R Z2191 u44 44) u59 59),Z3510⟩,⟨(R u78 Z496 78),(R (R Z1389 u92 92) u123 123),(R u79 Z2426 79),Z3733⟩,⟨(R (R u78 Z723 78) u80 80),(R (R Z1628 u28 28) u64 64),(R Z2832 u51 51),Z3909⟩,⟨Z1018,(R u101 Z1941 101),(R (R Z3234 u59 59) u64 64),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4049 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1969 37),Z3304⟩,⟨(R Z192 u100 100),Z1200,Z2205,Z3519⟩,⟨(R u106 Z501 106),Z1447,Z2444,Z3746⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1653 u80 80) u92 92),(R Z2856 u127 127),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),Z2009,Z3321⟩,⟨Z333,Z1224,(R u37 Z2278 37),Z3572⟩,⟨Z541,Z1507,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1756 106),(R Z2910 u116 116),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4101 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),Z2052,Z3408⟩,⟨(R Z403 u80 80),(R u121 Z1274 121),(R u106 Z2361 106),Z3618⟩,⟨Z567,Z1541,(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R u114 Z928 114),(R (R u36 Z1843 36) u44 44),(R u57 Z3106 57),Z4006⟩⟩,⟨⟨⟨Z155,Z4155,Z155,Z155⟩,(R u85 Z1169 85),(R u106 Z2154 106),Z3473⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),Z2388,Z3668⟩,⟨(R u78 Z650 78),(R Z1577 u15 15),Z2794,Z3885⟩,⟨(R u115 Z982 115),(R u37 Z1911 37),Z3187,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u37 Z1974 37),Z3308⟩,⟨(R u78 Z284 78),Z1205,(R Z2221 u123 123),Z3525⟩,⟨(R u106 Z505 106),(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨(R (R u79 Z775 79) u80 80),(R (R Z1658 u80 80) u92 92),Z2869,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),Z2019,Z3327⟩,⟨(R u79 Z344 79),Z1228,(R u101 Z2304 101),Z3578⟩,⟨Z546,Z1518,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3824⟩,⟨Z883,(R u36 Z1774 36),(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R Z2060 u100 100),Z3427⟩,⟨(R u1 Z408 1),Z1288,(R u106 Z2367 106),Z3635⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1545 78),(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z941,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4159,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1182,(R (R u106 Z2167 106) u122 122),Z3495⟩,⟨(R (R Z484 u14 14) u42 42),Z1358,(R Z2406 u15 15),Z3684⟩,⟨(R u78 Z703 78),(R u79 Z1585 79),Z2799,Z3899⟩,⟨Z1001,(R u101 Z1933 101),(R Z3206 u122 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4062 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R Z3312 u127 127)⟩,⟨(R u78 Z288 78),Z1216,(R u106 Z2253 106),Z3547⟩,⟨Z520,(R u85 Z1487 85),Z2478,Z3761⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),(R Z2883 u64 64),Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u36 Z2028 36),Z3337⟩,⟨Z374,(R u57 Z1239 57),Z2329,Z3608⟩,⟨Z554,Z1530,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3828⟩,⟨(R Z906 u50 50),(R u115 Z1811 115),(R u121 Z2944 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4132 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R u121 (R u106 Z2093 106) 121),Z3436⟩,⟨(R u65 Z434 65),(R (R Z1311 u28 28) u58 58),(R u106 Z2372 106),Z3654⟩,⟨(R (R Z617 u80 80) u92 92),Z1554,Z2769,Z3877⟩,⟨Z967,(R u101 Z1895 101),(R Z3155 u127 127),(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z173,Z4163,Z173,Z173⟩,Z1191,Z2181,Z3506⟩,⟨(R u78 Z491 78),(R (R Z1366 u28 28) u59 59),(R u79 Z2415 79),Z3721⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1601 u127 127),Z2815,Z3903⟩,⟨(R Z1014 u28 28),(R u101 Z1937 101),Z3231,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R u101 Z1997 101),Z3317⟩,⟨(R Z296 u69 69),Z1220,(R u106 Z2262 106),Z3566⟩,⟨Z532,Z1496,(R Z2486 u80 80),Z3769⟩,⟨Z830,Z1712,Z2894,Z3935⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4097 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),Z2045,Z3395⟩,⟨Z389,(R u57 Z1251 57),(R (R Z2354 u14 14) u42 42),Z3614⟩,⟨Z558,Z1537,(R u36 Z2666 36),Z3833⟩,⟨Z923,(R u36 Z1834 36),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨Z141,(R Z4138 u60 60),Z141,Z141⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z3447⟩,⟨(R u65 Z446 65),Z1319,Z2382,Z3661⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1562,(R u114 Z2790 114),Z3881⟩,⟨(R u115 Z972 115),(R u37 Z1906 37),(R (R Z3180 u58 58) u64 64),Z4019⟩⟩,⟨⟨⟨Z181,(R Z4167 u127 127),Z181,Z181⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z3512⟩,⟨(R u78 Z497 78),(R (R Z1390 u92 92) u123 123),(R Z2429 u127 127),Z3737⟩,⟨(R u79 Z761 79),(R (R Z1629 u28 28) u64 64),(R u115 Z2838 115),Z3912⟩,⟨(R Z1036 u92 92),Z1957,(R (R Z3236 u59 59) u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1970 37),Z3305⟩,⟨(R Z193 u100 100),Z1201,(R Z2217 u123 123),Z3521⟩,⟨(R u78 Z502 78),(R u21 Z1449 21),Z2450,Z3747⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1655 u80 80) u92 92),Z2859,Z3920⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4075,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),Z2011,Z3322⟩,⟨(R u79 Z334 79),Z1225,(R u37 Z2281 37),Z3574⟩,⟨(R u79 Z543 79),Z1511,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 (R u106 Z1758 106) 114),(R Z2911 u116 116),Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4102 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,Z2053,Z3412⟩,⟨(R Z404 u80 80),(R u121 Z1277 121),(R u106 (R u78 Z2362 78) 106),Z3619⟩,⟨Z576,(R u78 Z1542 78),(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨(R u114 Z929 114),(R (R u36 Z1844 36) u44 44),(R u57 Z3111 57),Z4008⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4156 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1170 85),(R u106 Z2158 106),Z3475⟩,⟨Z462,(R Z1339 u122 122),Z2390,Z3670⟩,⟨(R u78 Z651 78),Z1580,(R u114 Z2796 114),Z3886⟩,⟨Z983,(R u37 Z1913 37),Z3198,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1052 21),Z1983,Z3309⟩,⟨Z285,Z1213,(R Z2222 u123 123),Z3531⟩,⟨Z512,(R u85 Z1478 85),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),Z2875,Z3924⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u36 Z2022 36),Z3328⟩,⟨(R u79 Z346 79),Z1230,(R u101 Z2316 101),Z3579⟩,⟨Z547,(R Z1524 u14 14),(R u115 Z2639 115),Z3825⟩,⟨Z894,(R u115 Z1808 115),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z2064,Z3432⟩,⟨(R u1 Z417 1),Z1293,(R u106 (R u78 Z2368 78) 106),Z3641⟩,⟨(R (R Z591 u28 28) u44 44),(R u78 Z1546 78),Z2753,Z3874⟩,⟨Z944,(R u101 Z1889 101),(R u121 Z3137 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4160 u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1187,(R (R u106 Z2168 106) u122 122),Z3500⟩,⟨(R u78 Z486 78),(R (R Z1363 u28 28) u59 59),Z2409,Z3716⟩,⟨(R u78 Z705 78),(R u79 Z1587 79),Z2803,Z3900⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),(R Z3207 u122 122),(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u101 Z1988 101),(R Z3313 u127 127)⟩,⟨(R u78 Z290 78),Z1217,Z2255,Z3551⟩,⟨Z521,(R u85 Z1488 85),(R Z2483 u80 80),Z3762⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R Z2884 u64 64),Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u36 Z2029 36),Z3339⟩,⟨Z376,(R u57 Z1242 57),Z2332,Z3610⟩,⟨(R u79 Z555 79),(R u78 Z1532 78),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3829⟩,⟨Z920,(R Z1813 u100 100),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2096 106) 121),Z3437⟩,⟨(R u65 Z437 65),(R (R Z1312 u28 28) u58 58),(R u106 (R u78 Z2373 78) 106),Z3656⟩,⟨Z618,Z1557,Z2773,Z3878⟩,⟨(R u115 Z969 115),(R u101 Z1896 101),Z3158,(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z175,(R Z4164 u127 127),Z175,Z175⟩,Z1192,Z2185,Z3508⟩,⟨(R u106 (R u78 Z492 78) 106),Z1378,(R u79 Z2417 79),Z3722⟩,⟨(R (R u78 Z721 78) u80 80),Z1606,Z2826,Z3905⟩,⟨(R Z1015 u28 28),(R u101 Z1938 101),(R (R Z3232 u59 59) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),(R u101 Z1998 101),Z3318⟩,⟨(R (R Z326 u5 5) u15 15),Z1221,(R u106 Z2265 106),Z3568⟩,⟨(R Z533 u15 15),Z1500,(R Z2487 u80 80),Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1725 36),Z2900,Z3936⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4098 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),Z2046,Z3397⟩,⟨(R Z400 u80 80),(R u121 Z1265 121),(R u106 Z2356 106),Z3615⟩,⟨Z562,(R u78 Z1538 78),(R (R (R Z2669 u50 50) u51 51) u60 60),Z3835⟩,⟨(R u114 Z924 114),(R (R u36 Z1839 36) u44 44),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨Z149,Z4139,Z149,Z149⟩,(R u85 Z1166 85),(R u121 Z2109 121),Z3449⟩,⟨(R u65 Z447 65),Z1331,Z2383,Z3663⟩,⟨(R u79 (R u78 Z645 78) 79),Z1566,(R u114 Z2791 114),Z3882⟩,⟨Z979,(R u37 Z1907 37),(R (R Z3181 u58 58) u64 64),Z4020⟩⟩,⟨⟨Z184,Z1197,(R (R Z2194 u44 44) u59 59),Z3514⟩,⟨(R u106 (R u78 Z498 78) 106),(R (R Z1391 u92 92) u123 123),Z2435,Z3739⟩,⟨(R u79 Z762 79),(R (R Z1631 u28 28) u64 64),(R u115 Z2839 115),Z3914⟩,⟨(R (R Z1037 u92 92) u116 116),Z1958,Z3301,Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
