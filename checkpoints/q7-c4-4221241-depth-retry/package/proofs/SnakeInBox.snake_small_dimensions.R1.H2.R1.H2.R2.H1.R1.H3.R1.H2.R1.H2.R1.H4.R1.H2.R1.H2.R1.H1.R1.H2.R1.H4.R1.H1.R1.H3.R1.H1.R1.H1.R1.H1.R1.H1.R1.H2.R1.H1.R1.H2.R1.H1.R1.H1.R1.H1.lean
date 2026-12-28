import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2754680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981379) (lf 57349) (lf 57349)) (lf 12819226791) (lf 16846135515) (lf 3547567)) (node (lf 927837190414786694) (lf 12819325083) (lf 12986944728738600452128) (lf 3162443)) (node (lf 17044376608787) (lf 565253) (lf 140203907735783) (lf 3506553)) (node (lf 99517413499013) (lf 14966972615) (lf 1121531562716496056) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 132503030849681) (lf 8389369885) (lf 3211553)) (node (lf 10403094675) (lf 103916399665309) (lf 1892455) (lf 3424599)) (node (lf 51129237069837) (lf 1035941177349128326) (lf 132507192107217) (lf 3506559)) (node (lf 162730271342600) (lf 132506252353741) (lf 2072701) (lf 139648580960286))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 33538661720085) (lf 69825498701911) (lf 3522863)) (node (lf 99516071190661) (lf 8523341883) (lf 16644907238) (lf 3309923)) (node (lf 105014032031895) (lf 1695939) (lf 2023669) (lf 136349106503696)) (node (lf 1053944579064430754) (lf 1761367) (lf 8523604031) (lf 16107044899))) (node (node (node (lf 112709673787525) (lf 139654620758136) (lf 112709673787525) (lf 112709673787525)) (lf 170427658059798) (lf 140202833862863) (lf 3178813)) (node (lf 118207768879239) (lf 12685090993) (lf 110016382146554406048989228) (lf 3211631)) (node (lf 1335331) (lf 15906611405) (lf 16980549813) (lf 16107372656)) (node (lf 15906218149) (lf 136904298930391) (lf 8389599345) (lf 131953475846196)))) (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 16846119067) (lf 3178773)) (node (lf 97316511015049) (lf 1548349) (lf 1013431976714764496) (lf 3293515)) (node (lf 87421711769747) (lf 5839118407) (lf 140203907735727) (lf 3277179)) (node (lf 385063) (lf 16040714383) (lf 8389615707) (lf 98966650126366))) (node (node (node (lf 11074084997) (lf 136354475212896) (lf 11074084997) (lf 11074084997)) (lf 1080961229026328720) (lf 139103053766813) (lf 3309861)) (node (lf 14161240211) (lf 12685058205) (lf 1612345298024710182) (lf 3178845)) (node (lf 85837127663781805736230924) (lf 1477224662940811272) (lf 132507057856721) (lf 85771570872336)) (node (lf 483373) (lf 1080987069898670284) (lf 8389501021) (lf 1597603))) (node (node (node (lf 13356032135) (lf 16107044971) (lf 13356032135) (lf 13356032135)) (lf 11363464594523139899412) (lf 52232909938719) (lf 3424565)) (node (lf 2080563219) (lf 11732696719070832476190) (lf 909419) (lf 3424613)) (node (lf 105014031999119) (lf 1925339) (lf 2007219) (lf 10604445726)) (node (lf 7315267629) (lf 188022327394326) (lf 1148555360443678942) (lf 16912449571))) (node (node (lf 95118293049477) (lf 16711622837) (lf 122610245099679) (lf 3277119)) (node (lf 101715094462601) (lf 12752224432) (lf 139104396091565) (lf 3457393)) (node (lf 811043) (lf 5436465223) (lf 17114783975) (lf 86871887822876)) (node (lf 8707709976289488437388) (lf 136354476007638) (lf 1729451534465237088) (lf 14362001475)))) (node (node (node (node (lf 1597575) (lf 126458199326806) (lf 1597575) (lf 1597575)) (lf 3288719377) (lf 8389369947) (lf 3244315)) (node (lf 936845489248256136) (lf 68723570810909) (lf 123709823844560) (lf 3375445)) (node (lf 120409073885339) (lf 6912794631) (lf 8855513644349823500462) (lf 3416479)) (node (lf 6912532487) (lf 6510223437) (lf 8255135803) (lf 123155906297886))) (node (node (node (lf 1543577607) (lf 876644) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 139103053652125) (lf 3506473)) (node (lf 1946329093) (lf 16980091037) (lf 131407143297191) (lf 3318163)) (node (lf 990895282651873428) (lf 745551) (lf 1085498367919587504) (lf 9664225296)) (node (lf 1433773) (lf 981902380672499858) (lf 1139548161054703804) (lf 15033720928))) (node (node (node (lf 139273) (lf 16912449643) (lf 139273) (lf 139273)) (lf 9002857885867424759956) (lf 69825364353055) (lf 3359031)) (node (lf 47830836371463) (lf 17114325167) (lf 1958123) (lf 3359079)) (node (lf 999903581552459918) (lf 7315529805) (lf 2056419) (lf 1245251)) (node (lf 7315365933) (lf 119311441649815) (lf 1148553160883421374) (lf 12080144436))) (node (node (lf 25840603766799) (lf 1531963) (lf 140202699514015) (lf 3227975)) (node (lf 119309428007061) (lf 565315) (lf 1135037413930401964) (lf 3424627)) (node (lf 1859747) (lf 7449731143) (lf 3080313) (lf 13087506460)) (node (lf 7449485359) (lf 1794139) (lf 3227907) (lf 819267)))) (node (node (node (node (lf 1089541) (lf 136353804124246) (lf 1089541) (lf 1089541)) (lf 7583703057) (lf 6510321693) (lf 3522845)) (node (lf 3422724115) (lf 11658900734476825231388) (lf 1603340847750594628) (lf 3490133)) (node (lf 981886983818403986) (lf 127008023109831) (lf 7584194609) (lf 3383707)) (node (lf 2617548809) (lf 101553901350691461298487312) (lf 16980598971) (lf 15771877406))) (node (node (node (lf 4765048839) (lf 16912449636) (lf 4765048839) (lf 4765048839)) (lf 12148170899) (lf 1826911) (lf 3260715)) (node (lf 86321931657363) (lf 139100905906333) (lf 9076870068535266164902) (lf 3490145)) (node (lf 52231030431767) (lf 1695949) (lf 1007715) (lf 9664495632)) (node (lf 1532079) (lf 22817767444) (lf 1139544861982818492) (lf 15436374118))) (node (node (node (lf 24740957921293) (lf 136355548954736) (lf 24740957921293) (lf 24740957921293)) (lf 3422871575) (lf 123710025195679) (lf 3506487)) (node (lf 87421443301523) (lf 1144019321196232862) (lf 68727060930661) (lf 3539303)) (node (lf 53328528793617) (lf 6241755149) (lf 1728691) (lf 1245284)) (node (lf 11879686285) (lf 9076798002144061571222) (lf 8523849825) (lf 12080414772))) (node (node (lf 96217938927759) (lf 8254906427) (lf 9371950412022486253726) (lf 3424585)) (node (lf 972878684850667668) (lf 1728707) (lf 69826438291503) (lf 3375481)) (node (lf 3557072901) (lf 14027448519) (lf 1121531563521933528) (lf 126454307012636)) (node (lf 11879702695) (lf 8255168603) (lf 3326211) (lf 1925187))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644595832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 14832853147) (lf 3383707)) (node (lf 927837191354310790) (lf 12550824091) (lf 123710025212121) (lf 3195211)) (node (lf 32437673631771) (lf 6778626117) (lf 132507192058063) (lf 3539321)) (node (lf 94569074278532) (lf 16040714439) (lf 1121530463204868280) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 14161191059) (lf 139100906021045) (lf 61029808136231) (lf 3473751)) (node (lf 51131384569883) (lf 5436399685) (lf 132507192107185) (lf 3539327)) (node (lf 162730942447624) (lf 123709085556881) (lf 8389615709) (lf 12080021539))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 1387141674136125476) (lf 53332690001951) (lf 3178801)) (node (lf 99516339626117) (lf 4228243487) (lf 16644964585) (lf 3342691)) (node (lf 122606218076311) (lf 1794255) (lf 2056437) (lf 138548129792016)) (node (lf 1417261) (lf 52232641372183) (lf 69827243532351) (lf 16107462768))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 170428463366166) (lf 123710025097375) (lf 3244349)) (node (lf 118208171532423) (lf 104466222612656) (lf 110016824881924623630434348) (lf 3244399)) (node (lf 303139) (lf 14832738445) (lf 17114800375) (lf 16644243576)) (node (lf 12684992653) (lf 123709622509721) (lf 8389599329) (lf 136351522422836)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 9224371956933029675162) (lf 3227925)) (node (lf 792713258540826760) (lf 33539064504349) (lf 123709958095064) (lf 3342667)) (node (lf 102815008792731) (lf 6912860231) (lf 140203773452495) (lf 3309947)) (node (lf 6912598055) (lf 8781650092566125265038) (lf 8389615675) (lf 10603749406))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 139103322218701) (lf 3375401)) (node (lf 1220629) (lf 16980091061) (lf 1612349146650951718) (lf 3277149)) (node (lf 103914386186389) (lf 180324605132808) (lf 132507057856689) (lf 86871082516496)) (node (lf 876589) (lf 1080978823360118928) (lf 68726792364093) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 16108052592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136010772) (lf 69825364418639) (lf 3473717)) (node (lf 47830836371475) (lf 12819325087) (lf 876643) (lf 3457381)) (node (lf 855771350710796430) (lf 1053962173398220994) (lf 2056439) (lf 1245219)) (node (lf 4094009381) (lf 1540282755446259734) (lf 1148555360443678910) (lf 16912769148))) (node (node (lf 112710479093893) (lf 136901614280857) (lf 140202699579599) (lf 3326271)) (node (lf 119309428007063) (lf 12752191664) (lf 132507057627309) (lf 3482023)) (node (lf 1351843) (lf 6376005711) (lf 17114783959) (lf 10940022812)) (node (lf 1433647) (lf 123159866687640) (lf 3162371) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 14362173526) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 6241869853) (lf 3326235)) (node (lf 936845489248239752) (lf 68723570745373) (lf 1859683) (lf 3391829)) (node (lf 837756402579759250) (lf 56630687948871) (lf 1974385) (lf 3441021)) (node (lf 6912598055) (lf 7584096337) (lf 114248139091603012690067514) (lf 10604019742))) (node (node (node (lf 4764803079) (lf 1925220) (lf 4764803079) (lf 4764803079)) (lf 483379) (lf 1135030266232520908) (lf 3522857)) (node (lf 3557007381) (lf 103915996946589) (lf 9076870068535266394310) (lf 3342687)) (node (lf 990895282651824268) (lf 876623) (lf 1085498367919390896) (lf 13087408144)) (node (lf 1532077) (lf 6241689621) (lf 1139548161054572732) (lf 819235))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 9002839869819446395028) (lf 105785658228184424664121374) (lf 3408183)) (node (lf 5838725143) (lf 17114325151) (lf 1925347) (lf 3408231)) (node (lf 999903581552427150) (lf 6241755205) (lf 2056403) (lf 1597592)) (node (lf 90673421238059478307602444) (lf 122609976533143) (lf 9408965512754617893054) (lf 13087703092))) (node (node (lf 43432789811215) (lf 4228358203) (lf 9371954918371161194702) (lf 3342663)) (node (lf 119309428007049) (lf 581699) (lf 1957999) (lf 3506547)) (node (lf 1351717) (lf 5302181903) (lf 136905641238745) (lf 117658213859356)) (node (lf 7449468967) (lf 6376104027) (lf 3252619) (lf 1597540)))) (node (node (node (node (lf 1409359877) (lf 138552827412566) (lf 1409359877) (lf 1409359877)) (lf 11216124826914795126800) (lf 68725987057693) (lf 3440927)) (node (lf 1812127763) (lf 12685107381) (lf 1603340847750594596) (lf 3539285)) (node (lf 981886983952621714) (lf 118211393151111) (lf 62129722499121) (lf 3408255)) (node (lf 3288653833) (lf 132506252353743) (lf 17114816731) (lf 131951999451166))) (node (node (node (lf 9597689991) (lf 17046683748) (lf 9597689991) (lf 9597689991)) (lf 837768498751226002) (lf 53332690034775) (lf 3309867)) (node (lf 99516071190675) (lf 9298010295745849426076) (lf 9076870067985174806694) (lf 3514795)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 1007667) (lf 126453501706256)) (node (lf 1925295) (lf 22817570836) (lf 2089087) (lf 1925155))) (node (node (node (lf 42333143965709) (lf 138554572243056) (lf 42333143965709) (lf 42333143965709)) (lf 4228177943) (lf 123710025162959) (lf 3522871)) (node (lf 118207768879251) (lf 12819341497) (lf 62129722662989) (lf 3178861)) (node (lf 53328528777233) (lf 14832771277) (lf 9224480056518695862450) (lf 15436284006)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 8523817073) (lf 126455917625396))) (node (node (lf 113810124972175) (lf 94905178124558541550665754) (lf 1843297) (lf 3457353)) (node (lf 972878684850667656) (lf 630853) (lf 110620845065368920025317422) (lf 3408249)) (node (lf 6778429477) (lf 14966989007) (lf 1121531563521933496) (lf 10469859356)) (node (lf 12819243183) (lf 6376087579) (lf 3350935) (lf 1925315))))) (node (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 14967070875) (lf 3522833)) (node (lf 1187857) (lf 16845856923) (lf 123710025212113) (lf 3244363)) (node (lf 50029859676187) (lf 6778560517) (lf 132507192058031) (lf 3187075)) (node (lf 98967120789636) (lf 13893165199) (lf 2056315) (lf 139648446742556))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 16174686381) (lf 139103322218715) (lf 3195173)) (node (lf 10403111059) (lf 139100906021021) (lf 1612349146651181126) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 4765294601) (lf 132507192074449) (lf 3342721)) (node (lf 162730942431240) (lf 132505178579089) (lf 68727732019261) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 1387141674136125460) (lf 69825498701855) (lf 3375413)) (node (lf 810733704834072708) (lf 8523341871) (lf 1925227) (lf 3375461)) (node (lf 122606218076303) (lf 1925327) (lf 2007267) (lf 139647641436176)) (node (lf 3288703013) (lf 188022797295686) (lf 69826438225983) (lf 16643981347))) (node (node (lf 112710479126669) (lf 1396149972701069334) (lf 140202833862815) (lf 3277117)) (node (lf 711652314142883974) (lf 104466222612656) (lf 110016824868412175078228012) (lf 3285391)) (node (lf 319523) (lf 15906480269) (lf 16712130791) (lf 16912679036)) (node (lf 15906349229) (lf 136903762043033) (lf 8389533793) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 1810525) (lf 3277079)) (node (lf 936828446616682632) (lf 68723570860085) (lf 123709958095056) (lf 3178833)) (node (lf 120407194837147) (lf 6912925767) (lf 140203773452463) (lf 3342715)) (node (lf 319495) (lf 1712209) (lf 8523833435) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (lf 434227) (lf 123709890863261) (lf 3408169)) (node (lf 1946329107) (lf 12684992669) (lf 131407277777095) (lf 3342685)) (node (lf 846763051944411276) (lf 180325276237832) (lf 132506789224625) (lf 10939924496)) (node (lf 483375) (lf 14698602707) (lf 14020088513050138345532) (lf 14362632278))) (node (node (node (lf 1122313) (lf 16643981419) (lf 1122313) (lf 1122313)) (lf 6936804533563976614036) (lf 52232641437727) (lf 3506485)) (node (lf 5838659603) (lf 17114325179) (lf 1007723) (lf 3506533)) (node (lf 999886538786652302) (lf 1679437) (lf 2023635) (lf 1335448)) (node (lf 3020201997) (lf 122610110881991) (lf 1148555360443547838) (lf 17046683683))) (node (node (lf 918828892453707908) (lf 16711622809) (lf 122609976598687) (lf 3350935)) (node (lf 101715094446217) (lf 12617973936) (lf 139104127393965) (lf 3359091)) (node (lf 1368227) (lf 7449747535) (lf 16577781975) (lf 98966515908636)) (node (lf 3288719399) (lf 136354006220952) (lf 3187075) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 15772336214) (lf 1597587) (lf 1597587)) (lf 3288702993) (lf 6510321741) (lf 3440925)) (node (lf 1204243) (lf 11658900734477227950108) (lf 6913040483) (lf 3424597)) (node (lf 981871590655615122) (lf 56630687883271) (lf 7584211053) (lf 3506557)) (node (lf 6912532487) (lf 6510223377) (lf 17114833147) (lf 126454441230366))) (node (node (node (lf 2617434119) (lf 16107044964) (lf 2617434119) (lf 2617434119)) (lf 417811) (lf 1008927827197264028) (lf 3162411)) (node (lf 3556941829) (lf 139100905971885) (lf 9076870068535266394278) (lf 3375457)) (node (lf 1302559) (lf 876635) (lf 1085498367650955440) (lf 117657408552976)) (node (lf 1925293) (lf 22817767492) (lf 1139548160517701820) (lf 1335396))) (node (node (node (lf 84122371432581) (lf 17046683755) (lf 84122371432581) (lf 84122371432581)) (lf 9002857884217955877012) (lf 123710025195735) (lf 3424567)) (node (lf 5838659591) (lf 140200551866527) (lf 2056427) (lf 3457383)) (node (lf 18144022470673) (lf 7315497029) (lf 2056371) (lf 14362542166)) (node (lf 11879686309) (lf 9076798002144061571270) (lf 8523849849) (lf 117659824472116))) (node (node (lf 87420906365063) (lf 4094124083) (lf 8265145767599913156766) (lf 3375433)) (node (lf 828746454143238280) (lf 811075) (lf 69826572574823) (lf 3539315)) (node (lf 3557138469) (lf 7449862223) (lf 136905641107641) (lf 123155772080156)) (node (lf 7449600047) (lf 8255152219) (lf 3260675) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 11879702673) (lf 8389369933) (lf 3490079)) (node (lf 10109040946669330530323) (lf 12685107357) (lf 1603336999258325028) (lf 3359063)) (node (lf 1286173) (lf 127008023044231) (lf 13577312605488510795824) (lf 3441023)) (node (lf 3288637449) (lf 123709085573265) (lf 17114816699) (lf 136350046027806))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 53332690034719) (lf 3326251)) (node (lf 86321931657349) (lf 1564735) (lf 136905372803303) (lf 3539297)) (node (lf 86441664369572614550798350) (lf 1794253) (lf 811059) (lf 15771762704)) (node (lf 1532067) (lf 186923151294484) (lf 8523833439) (lf 1335403))) (node (node (node (lf 86321394720901) (lf 139654083887216) (lf 86321394720901) (lf 86321394720901)) (lf 170428463464486) (lf 140202833862871) (lf 3359035)) (node (lf 87421443301511) (lf 12819341489) (lf 68726792429645) (lf 3244397)) (node (lf 1297054836638056464) (lf 15906513101) (lf 16980582645) (lf 1245291)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 8523817057) (lf 12080472116))) (node (node (lf 113810124955783) (lf 12819341499) (lf 53332690051153) (lf 3490121)) (node (lf 972878684850651272) (lf 6778626117) (lf 110621361578709332567638062) (lf 3449251)) (node (lf 6778298373) (lf 16040730831) (lf 1121531563521802424) (lf 15771861020)) (node (lf 11879702671) (lf 14967087323) (lf 3416479) (lf 16107044931))))) (node (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 14698569883) (lf 3490067)) (node (lf 82209907356971112272592904) (lf 9224227824150620029082) (lf 123709890961617) (lf 3260747)) (node (lf 10404368998033204142098) (lf 1630279) (lf 140203907735759) (lf 3219847)) (node (lf 1368103) (lf 16040845519) (lf 8523849851) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 131956428636256) (lf 10000343173) (lf 10000343173)) (lf 16174686353) (lf 123709890977949) (lf 3227941)) (node (lf 12013756563) (lf 12685058221) (lf 1612349146651181094) (lf 3539287)) (node (lf 85837127663781805736280076) (lf 180325276237892) (lf 132507192074417) (lf 10201726992)) (node (lf 385069) (lf 132506252353681) (lf 68727731888189) (lf 1335363))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 1387137825643986964) (lf 69825364451415) (lf 3391797)) (node (lf 1237015) (lf 8523341855) (lf 893035) (lf 3391845)) (node (lf 122608365592731) (lf 1794243) (lf 2007251) (lf 10470227996)) (node (lf 4094042157) (lf 188022797295638) (lf 14093884496544365527102) (lf 16644333688))) (node (node (lf 112711552868493) (lf 12416622745) (lf 140202699612375) (lf 3326269)) (node (lf 963857191810515078) (lf 12752224440) (lf 139104396091597) (lf 3342703)) (node (lf 417827) (lf 1695823) (lf 16712130775) (lf 17046896766)) (node (lf 15906218125) (lf 136904298930329) (lf 8121098337) (lf 139650057355316)))) (node (node (node (node (lf 1335431) (lf 14362116182) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 6510321755) (lf 3162395)) (node (lf 936845489248256140) (lf 68723570810925) (lf 123709958062288) (lf 3211601)) (node (lf 120407060603027) (lf 5839052807) (lf 131407143362735) (lf 3391869)) (node (lf 843815) (lf 6510223439) (lf 8523833403) (lf 117658348077086))) (node (node (node (lf 1105927) (lf 15435874404) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 139103322218653) (lf 3457321)) (node (lf 3556941843) (lf 16980091053) (lf 128108608413863) (lf 3211615)) (node (lf 990878240020267148) (lf 180325276221448) (lf 1085498367919587536) (lf 98965710602256)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 1139548161054703836) (lf 15033172003))) (node (node (node (lf 73735) (lf 16644923512) (lf 73735) (lf 73735)) (lf 9002857885867424759972) (lf 69825364418591) (lf 3522869)) (node (lf 2080563207) (lf 12819226783) (lf 1941739) (lf 3539301)) (node (lf 999903581552459926) (lf 6241787981) (lf 2023603) (lf 12080840756)) (node (lf 7315234853) (lf 122610110881943) (lf 1148555359906676926) (lf 17046986878))) (node (node (lf 17043571204103) (lf 136351858458776) (lf 140202699579551) (lf 3547567)) (node (lf 119307280490633) (lf 1597507) (lf 1080994218401956012) (lf 3391859)) (node (lf 1466531) (lf 6375989319) (lf 2039929) (lf 10469531676)) (node (lf 4228259887) (lf 136354476007576) (lf 3195139) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 131955757547606) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703085) (lf 8389402717) (lf 3490077)) (node (lf 1543675923) (lf 11658900734477227884572) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 981886983952629915) (lf 98531217821735768159698950) (lf 62129856946225) (lf 3359103)) (node (lf 95668720124038) (lf 7583965201) (lf 16980599003) (lf 10604077086))) (node (node (node (lf 4764917767) (lf 16643981412) (lf 4764917767) (lf 4764917767)) (lf 12550840499) (lf 1135028616763637916) (lf 3244331)) (node (lf 10182836931262867980292) (lf 139100905971869) (lf 9076843046387410583718) (lf 3440993)) (node (lf 52231030431771) (lf 12175328519692063703106) (lf 1085497268139327664) (lf 123154966773776)) (node (lf 1433763) (lf 186923151294484) (lf 9335178535360133824700) (lf 15435874339))) (node (node (node (lf 79174032212100) (lf 17047576702) (lf 79174032212100) (lf 79174032212100)) (lf 9002857885867424645268) (lf 140202833862875) (lf 3473719)) (node (lf 10256777031044682629126) (lf 140200551768223) (lf 1941613) (lf 3506535)) (node (lf 53328528793629) (lf 7315628109) (lf 1859795) (lf 15033630816)) (node (lf 12685025453) (lf 8191327264458147414166) (lf 8523849841) (lf 123157382692916))) (node (node (lf 96216999387271) (lf 8254890043) (lf 9371954918371161129118) (lf 3408201)) (node (lf 972861642219094152) (lf 1630403) (lf 69826438291535) (lf 3252619)) (node (lf 6778363941) (lf 6375989263) (lf 136904835801273) (lf 10469802012)) (node (lf 91277957943850287122137102) (lf 6241869851) (lf 3293443) (lf 15436636262)))) (node (node (node (node (lf 2483200005) (lf 15033204832) (lf 2483200005) (lf 2483200005)) (lf 16174686383) (lf 6241755165) (lf 3522847)) (node (lf 10134659219) (lf 16980091067) (lf 1603340847750348836) (lf 3408215)) (node (lf 51129237069845) (lf 963883583311200390) (lf 132507192107241) (lf 3473791)) (node (lf 162730942447652) (lf 132505178595473) (lf 9372081034554964132026) (lf 138549069316126))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 29140480991253) (lf 53332690001999) (lf 3457325)) (node (lf 99516339658901) (lf 4228341791) (lf 16108036326) (lf 3228003)) (node (lf 86441664369572614550765582) (lf 1925325) (lf 203417839222834) (lf 131951059927056)) (node (lf 1925307) (lf 186923151294484) (lf 8523735103) (lf 1925283))) (node (node (node (lf 95117487743109) (lf 138555109113976) (lf 95117487743109) (lf 95117487743109)) (lf 170428463464470) (lf 123710025162911) (lf 3506491)) (node (lf 118208171548823) (lf 12819308721) (lf 68726792429613) (lf 3342701)) (node (lf 1297089471455674384) (lf 14027432077) (lf 16712114357) (lf 1925272)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 8523751521) (lf 15772057652))) (node (node (lf 113811198828687) (lf 12685107355) (lf 6510338141) (lf 3539273)) (node (lf 1269787) (lf 827461) (lf 110621361574202983892762670) (lf 3473785)) (node (lf 88255274414894044026257412) (lf 14027448463) (lf 9187586568371679461560) (lf 131951865233436)) (node (lf 16040468655) (lf 14832853203) (lf 3514795) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf122c9c4cd0b25 0x152412b4865861a 0xb440e0424d849a 0x1c443634867859a) (w 0x16e42a185b48d8f 0xaa413382508b6b 0x15ac23583d48b73 0x21ae38c869c90d3)) (q (w 0x1c64328486d8cea 0x1c3e388870e90df 0x6bc162818904b9 0xc2f885f30c6e) (w 0x21ce105808090e3 0x21d62a685530b91 0x4bc099827f0235 0x118c22c834a90ef))) (q (q (w 0x21ee116825e90f3 0x15ac1ec487d81a6 0x1c5a440c0df10ff 0x37400b47178e32) (w 0x34c1e440d981b2 0xf5c2a683dc9107 0x157c2b0885e87af 0xb2c16781c087bb)) (q (w 0x221624a84a48597 0x1a42443c5950b65 0xedc444c69d0e32 0x1bf430a43b7878a) (w 0x15042c046498c92 0x1c1c34145818b06 0xaac2b088868b07 0x180c376853e9117)))) (q (q (q (w 0x2236232848a8ddb 0x1732447c2d70381 0x1bac351489185a6 0x21bc32248938daa) (w 0x225e3888692912b 0x1ae235ac6b50901 0x15742be46b98d76 0x1a5637e86949133)) (q (w 0x16c244dc45f07b1 0x153c128489d8b2a 0x2286328825c913f 0x16da451c22d048d) (w 0x20722dbc40d09ae 0x1f92452c5630ace 0x16c2453c55f0aba 0x185a454c5490aaa))) (q (q (w 0x1ac434445ff8bfe 0x185e0d783370c76 0x16ca455c5670af9 0x22be2b088ad8556) (w 0x18f2458c2d305d5 0xf6a31ec1af0bf6 0x1c4437d48b38a8e 0xb4c0a948b58c8e)) (q (w 0x22e629e849c916f 0x22ee15b85610b65 0x220245ec5990381 0x7540e0488188de) (w 0x23063888646917f 0x200e3e38803002d 0x16d2461c5470b65 0x1932462c43109ce))))) (q (q (q (q (w 0x91c463c6990d76 0x1a5a465c3bb1193 0xeec466c6cb0dd6 0x1aec34c48cf893a) (w 0x234e20b876491a3 0x1bea46ac4d70b69 0x76c0e048d7912e 0x236e22f83d691b3)) (q (w 0x1b1446ec7190da1 0x23862cb840a91bf 0x15f231dc63b035d 0x119424748e38ac6) (w 0x239e201848a91cb 0x22da45dc42f1175 0x1e3400b48b788ca 0x37c07080db0f0e))) (q (q (w 0x1fac06c878e8f1b 0xbb206cc78d0f5a 0x1bf438948e98562 0x23b6116824291d7) (w 0x191c477c7110c59 0x11ca478c19f0c8f 0x54c0a58381080a 0xf2c30086a688e7)) (q (w 0x160c37048f38cb6 0x1bf433c4583866e 0x23d62ca85c88cf3 0x1c9a32ac6fd0ca9) (w 0x1bdc2f848f780a2 0x70247cc0030c6e 0xf1247dc2a3056a 0xbfc3ac48fd8882)))) (q (q (q (w 0x1a4c388867691ff 0x240e116825c9203 0xa9615282b90381 0x17e215cc17b0939) (w 0x1a4c1da45f98bf6 0x1aec35245fb8bfa 0x67a483c659120b 0x2cc1dc490982f6)) (q (w 0x17643b2490b8832 0x15941f58578921b 0x243e1e084af08f6 0x243c486c55d1219) (w 0x157c134857a921f 0x15ec134874e9223 0x127a489c4af0aca 0x245e17f891582f6))) (q (q (w 0x246629884d70eb2 0x246448dc5df0ec1 0x97432886030d8a 0x7e40a98749058e) (w 0x8b40cb82030402 0x12c4024818702da 0x1d542bc83cd07a2 0x244c2578565121e)) (q (w 0x7e40cb43d18ece 0x1d9c48683d0921f 0x2436100819687a3 0xc7a489c5430b96) (w 0x8042e88381079a 0x159417b8579032e 0x12c4257804902da 0x5b40cb491987a2)))))) (q (q (q (q (q (w 0x246248fc049123b 0x1240b685651226 0x205a1e8c3d10962 0x7e417449138bca) (w 0x24862f287e09233 0x248e29a81db0a5d 0x172c1e685430af1 0x248c27843cd8ba2)) (q (w 0x16740e049238a5e 0x249e4838260924b 0x18c433ec6bb0cf9 0xbac15682ca9253) (w 0xbfc1da492b85da 0x1a5634a8712925b 0x17c62f985f10005 0x20ea2f9c6031141))) (q (q (w 0x5ec407460385fe 0xee444488fc8e27 0x23be47786929143 0x13c248cc2011231) (w 0x13c6298853506ba 0x1f62497c10b029d 0x1804319493185fe 0x196a499c1a30c67)) (q (w 0x1804327465b8c02 0x193e47c81ae8c03 0x97231bc637035d 0x1a1419b48f98a7a) (w 0x24d614d81c08d0b 0xa8615982a10381 0xc9a159c6eb0dd1 0x1b1c33b46e985fe)))) (q (q (q (w 0x24e6363862c926f 0x19ea0eec1dd04a1 0x29c11d467b8dd6 0x24ee2b2857a8477) (w 0x17ae2f685eb0005 0x229c2f6c17b1071 0x17f434983b8927b 0x24fe15487828bfb)) (q (w 0xf22317c6eb0c5d 0x13544924941924e 0x250e2ca85ca924b 0x1f82487c16d121d) (w 0x177c40b49458bbe 0x25261168260928f 0x183a4a5c17b0341 0xb542e9460f8e0a))) (q (q (w 0x2536136857a85ab 0x253e1e884af0aca 0x10644504951914e 0x1aec366849e92a7) (w 0x255e02a808c92ab 0x18aa4a9c0b312a5 0x256e32889598e32 0x1e7a4aec0d30f3d)) (q (w 0x250406380d308e6 0x65c10182010b96 0x124183816d030e 0x12c42b2881b045a) (w 0x15744a8854308f6 0x9b42c04203929e 0x12bc10183e508e7 0x196c132420387a2))))) (q (q (q (q (w 0xa14141855a929f 0xb562ce82d492a3 0x99613289070791 0x2172483c2a71269) (w 0x257e2ec89358bca 0xf342e88381063d 0x257a4b0c2f7079b 0xf9418f83790a6a)) (q (w 0x8044b0847305ee 0xf4448f81f90092 0x80c2b284af0962 0xf461f384728407) (w 0x24344b0495f905a 0x2436024816d12be 0x5b40cb82010799 0x12bc2b2804905ee))) (q (q (w 0x80c48687670962 0xf362b284af0962 0x1b12257c633033d 0x194632884b18e32) (w 0x2436123853d0935 0x257e16380d304c9 0x258629a835d0a61 0x258e25285390b8d)) (q (w 0xbac173821d120d 0x259e21083b892cb 0xb9c176822310cd 0x22ae1f088aa92d3) (w 0x16c42aa81d5049d 0xe5c196496b83b6 0x40c082861692db 0x159425e857a820b)))) (q (q (q (w 0x7fc0eb822892df 0xcba4b8c2eb05ce 0x157c45549739202 0x1b2647586c892eb) (w 0xf52475c45b07a9 0xeea4bbc3ad08aa 0x754126497985fe 0x256434e497b85da)) (q (w 0xaac429890692fb 0xa7415681c092ff 0x260e23285cc9303 0x6cc11b8183049d) (w 0x261e38886d2930b 0x262627b84f90c2d 0xc341dc88890791 0x3f401482529317))) (q (q (w 0x1a8c1e5498d8182 0x264610f82ea931f 0x14f435d86d70951 0x10841de46a58d4a) (w 0x31c4c549938166 0xf243528264932b 0x34c227898e84cb 0xef434a85ac8d4b)) (q (w 0x16b4364849a8d2b 0x1262364c4df02ee 0x135c2d8498f919a 0x266635183c4932f) (w 0x1f4c3ef88790f11 0xbb411282ca90f3 0x1bac36a499b85ce 0x1a4e4c386928dab))))))) (q (q (q (q (q (q (w 0x123a4c3c9310775 0x117c247499d8736 0x26860c784a8933f 0x123a364c2930d91) (w 0x122a4d1c39b08b6 0x269e22a89a5884e 0x193a368c9590da1 0x40c080806f00e2)) (q (w 0x1be0aa813b027e 0x34c197886d078d 0x25564aa86988207 0xef24acc6971325) (w 0x1bac3654993918e 0x3ec01380f89353 0x26b625e85809357 0xbaa4d7c0bf0499))) (q (q (w 0x241c16581f983f2 0x88c16549b1854e 0x8324d9c2e705da 0x26c4165821d00f2) (w 0x8364d982a7120e 0x26c62d9855504a1 0xed41dd840d0156 0x15544cb849e936b)) (q (w 0x265e12b825102e6 0x13bc4dbc1db05d9 0x26e62d885b306c2 0x1aec29e864d0491) (w 0xed436586990572 0x256421080b30dd6 0xa1a34cc17b05fe 0xa412646cb8216)))) (q (q (q (w 0x42c09849bb804e 0x235e46b83b88217 0x65a4dec2ff106d 0x214a0cbc201008a) (w 0x12c434e49bf8b62 0xbfc1e4849d0963 0x22fa4e0c495061a 0x259c3c048bf83f6)) (q (w 0x12da4e1c0ab017e 0x8dc45f49c58082 0x95e176825104ae 0x271e1dc8889078d) (w 0x12ea4e4c397065d 0xd7424849cb8ada 0x17e62fc8002939b 0x49409480590209))) (q (q (w 0x824299405982aa 0x162092c21f05d6 0x1cc03881050526 0x185430d813f0276) (w 0x144197407182aa 0x4fe186826480e7 0xeec1da811f0275 0x1c6437e86910c36)) (q (w 0xbfc1e3869d0d42 0x185624a84a6823f 0x21fa0eec1dd04a5 0x14073461b88ba) (w 0x1254254469d800e 0x1d824e7c30d0d43 0x172a4e8c7270432 0x86442d49d3924a))))) (q (q (q (q (w 0xb2c17549d58e86 0x27661cb872693af 0x122a4edc1ff1249 0xa7c0e049dd8872) (w 0x2cc4b349df855e 0x6c40dc82ba93c3 0x278e436832c8577 0x187a4b6c05112d9)) (q (w 0x25541da461f8cde 0x279625685c892ab 0x24924eec40d13b9 0x279e2e885cd0a12) (w 0x161412f82bd0b99 0x223c4f349e98a76 0x15a428082d5111f 0xa9c11282ec85ab))) (q (q (w 0x155426785b093d7 0xaac173825104ae 0x17842ed886284af 0x173c2a585d093db) (w 0x174606987948b9f 0x60a4f7c2ff1071 0x21ca0efc02b03be 0x5b40cb48738712)) (q (w 0x77e0b581de832f 0x14422cfc4d50b3d 0xbdc190451189a2 0xc7e17b831e8643) (w 0x13ba1d8c2f90761 0x5ac0c144ef899e 0x6160b581848307 0x8ea49ec55d1279)))) (q (q (q (w 0x5ac45f423b8506 0x16e605f85b8917f 0x138a272c4c709c9 0x131c27044e3898e) (w 0xc5e179831689c3 0x13fa27ec4c909f9 0x132427d44ff8992 0x125e265849689f7)) (q (w 0x25aa0bfc16302fd 0x6f44c2496b856a 0x26162648988837b 0x265a4c4c5611369) (w 0x58c43849978ac2 0x17de2fb800290e3 0xa2f7c5ef0005 0x181c04e40038bea))) (q (q (w 0x17d631a81ae813b 0x74a0d7c639035d 0x19040fb41d38c7e 0x181e32e827a83ef) (w 0xcda13dc65f04f5 0x1a0c19b46358d02 0x18fe34383368c73 0xcda320c689066d)) (q (w 0x1afc24b43378d16 0x197e36184968cbb 0x14fa24bc6c1092d 0x1bc429f46818dde) (w 0x1a1e37a853e8d07 0x164a29fc6f30a7d 0x1c342c946898e12 0x164e38585928d17)))))) (q (q (q (q (q (w 0x1a02303c7190c0d 0x1bac0e946818e22 0x1a0e37e868283a7 0x27230ec6bb0c39) (w 0x19bc30c409d8d76 0x181633786048c33 0x17d20fbc66f03ed 0x1c1431a45f58e0a)) (q (w 0x189638386248c6b 0x18e22f7c7070bdd 0x1bdc30546398e0e 0x189e37b86268c17) (w 0x1972337c6f70ce1 0x1b94001465d8dee 0x6be37281ae8007 0x17da31fc6e50c7d))) (q (q (w 0x1ac432045f78d62 0x19ae336866a8c83 0x199a309c66d0c25 0x1fec00b46678cda) (w 0xd061a080168cdb 0x5a17cc2f9002d 0xbdc00b42ef85de 0xcee19d801685ef)) (q (w 0x5a1a3c347002d 0x201c00b46718fe6 0x1aee40580168d63 0x5a35fc7ff002d) (w 0x1fdc00b46c18fd6 0x1b963a980168d87 0x5a375c7ef002d 0x1ccc00b46ef8fa6)))) (q (q (q (w 0x5e3b880168de3 0xd2a00ac0150695 0x2c1a546f38f52 0x46008834a8017) (w 0x19b21a5c7bf0de5 0x5bc11d466d8f7e 0xbbe3d382ee8477 0x125a32fc1690cbd)) (q (w 0x5a432e449782d2 0x19c63da86708cbb 0x1aea358c7cb0d61 0x1f0c35f46bb8f9e) (w 0x1b063d686c08d7f 0x1b92361c7b90d85 0x1ec437546e58e9a 0x1bbe3d286ee8dd7))) (q (q (w 0x5a378c72d0de1 0x15844b540178ed6 0x1a6614886988de7 0x90a37ac17b1219) (w 0x193a37bc17b1172 0x60a37ec231045e 0x1c1612981dd0052 0x1bde46086c70ded)) (q (w 0x2c00880151005 0x1440d24707909e 0x196c12f4709927a 0x115c23080108e17) (w 0x7241aa86168e1b 0x1c4624d849d098e 0x190238cc30d0fb5 0x1222396c44d0892))))) (q (q (q (q (w 0x75c4ed47338736 0x1dc616882ea8ea7 0x1ea60fd82070115 0x8dc3dfc02d049d) (w 0x7ec0e081bd837a 0x95c17682e70de6 0x9340ef81328fa7 0x1fbe1c9832e8fd7)) (q (w 0x1fce1b081e109dd 0x153c2d885b3049e 0x76c45e47f78a96 0x17323fdc5b50b66) (w 0x15843e947ff8b2a 0x7840c148078556 0x15541278251005a 0x942016c5b50b66))) (q (q (w 0x7020dec237037a 0x41a405c223043a 0x63c30a409b8136 0x166411b86ca820f) (w 0x172245cc2e91016 0x67a45ec4f30872 0xcda486c16502c6 0x8d412f496b881e)) (q (w 0x276e31786fe936b 0x1ffa4f8c0ab0775 0x103446a49f38ad6 0x27d6233870691ab) (w 0x27de055817304a9 0x27e623782d313e5 0x16ca0eac1d50305 0x11a438349fb86c2)))) (q (q (q (w 0x63413049fd88da 0x2c00886ba93ff 0xb4c1744a0190ae 0x281627a84a49407) (w 0x126209dc61f0275 0xbd43f8880509b2 0x6bc3344a0785e2 0x217a334c2730592)) (q (w 0xbc41da4a098bca 0x2836274889c9417 0x283e31a86db09c5 0xd4626381c906a2) (w 0x283a508c6030769 0x17d43214a0f898e 0x8424f421b8436 0x284e0e484e28c87))) (q (q (w 0x12a250ac4cb0935 0x7bc12e4a178a7a 0x5940b181a09433 0x287618185fa9437) (w 0x185250fc0370951 0x1bfa510c1f103da 0x12542b8849b1352 0x289617f85fa9447)) (q (w 0x24fa513c5710df6 0xd450f493f8556 0x218c237879e943f 0x28ae15e825c9453) (w 0x190a516c4950931 0xd5c24f464382fa 0x15542d94a2f86a6 0x15841558a3184aa)))))))) (q (q (q (q (q (q (q (w 0x284c31e86de9467 0x222c42a4a35898e 0x105419b4a3790a2 0x15845184a39881e) (w 0x28ee28085ce9463 0x127a51ec4d70b5d 0x131c50a4a3f89be 0x29062d5849e942b)) (q (w 0x20ea521c4e90305 0x7c0d04a458bba 0x540088670948f 0x19f43804a498016) (w 0xaac3e5897e9497 0x18bc37f857092ff 0x293e0b9849e949b 0x29463a2822710b9))) (q (q (w 0x294e26384cb0931 0xad62b082b51419 0xe2a52ac3611139 0x1ec1cf85030632) (w 0x894174407b88da 0x1b021c5c2d313ce 0x205400a800b0022 0x10c4214870694af)) (q (w 0x296e43389e694b3 0x274a52ec6d10345 0x274e112821f10ce 0x68252fc2ff0655) (w 0x12540c7849d1272 0x298e10f82e894c3 0x12a2532c22705d1 0x63c24a810706e2)))) (q (q (q (w 0x12cc10281c094cf 0x13a42a88599096e 0x20a534c5b50b66 0x11c0724a6b801a) (w 0x154425a4a6d87aa 0x29be25e85010b92 0x80c2e485510965 0x29be25e8a6f0a02)) (q (w 0x18aa538c65b0db1 0x5450045f38be6 0x11bc3c54a0190ae 0x29742544a739012) (w 0x17ea52ec495031e 0x29d62ca85b3081a 0x8344b28209120d 0x87c0e0420d9366))) (q (q (w 0x172442b4a77844a 0x5ac1274a7989aa 0x134453c4a7b82de 0x29f615a886694f3) (w 0xf7a53fc55504a5 0x1fcc2d84a81860e 0xaa453d4a838aaa 0x4435f4a858ed6)) (q (w 0x4b2543c84b002a 0x81448e4a89821a 0x942102c4b70966 0x82428847bf8f7e) (w 0x27ee4fd889c8413 0x98a43fca6d10fd 0xbe2536c3d7018e 0x9a42be4a8b875e))))) (q (q (q (q (w 0x172a547c55f151b 0x1e40474a918a12 0x290c12740798442 0x152c2a785b10f7e) (w 0xbf426e84988443 0x1b3446883b485fb 0xdb41b484a49487 0xbcc178832686d3)) (q (w 0x2a4e23383d486db 0x16ec25983cd0969 0xe0c19043cd8ac6 0xf4c18f44ad895a) (w 0x46a1e9c0470702 0xf942be4a95814a 0xa9c4bd4a978ace 0x158412b497b90ce))) (q (q (w 0x2a6621c83c484af 0x2a6e062800d00ad 0x2a764d580f901f6 0xef234ac5390d29) (w 0x1a5424c86cd11a2 0x15a428089d28d2b 0x2a8625685c8953f 0x116c551c0410641)) (q (w 0x226a552c3d907b6 0x15a44dc3e301be 0xe9c1d080110016 0x271601f89c4954f) (w 0x277c17285231139 0x3f2172c9430a12 0x2241754aa980aa 0x2aae0ff82288113)))) (q (q (q (w 0x2ab64f5886705cd 0x1fda557c0d3078d 0xf407e42218442 0x22f425247f781f2) (w 0x60a45ec30d10ca 0xb9a0eec25303ba 0xbfc4aa4ab185a6 0x12cc10184b492ab)) (q (w 0xb5e16b85cc9567 0x2ad643288891259 0x2ade05e805501e9 0x24aa55cca7d05c9) (w 0xbb255dc29d1016 0x2aec4d94abd9016 0x173c0ff89809577 0x2afe49582d305ce))) (q (q (w 0x233a560c5630ffd 0x19d41964ac385fe 0x2b1e4c783ba958b 0x126a564c2ff077d) (w 0xfcc1dc4acb892a 0x5940b3825c959b 0xb9c14088be959f 0x161c4024ad185da)) (q (w 0x2b5643786f895a7 0x1d4256bc48b0fd9 0x9a43e84ad984da 0x2b761f2875095b7) (w 0x2b7e20184050915 0x2a862b38aa10b01 0x2a84570c5d91011 0x2b7c3f68899100a)))))) (q (q (q (q (q (w 0x101c2048add07aa 0x2a8656c8567080a 0x1fd2571c4171415 0xe4c3fe84bd1342) (w 0xbd417882f3064e 0x15ec572c6d50cf6 0x2b9e2ae86a304da 0x34c40482d70f15)) (q (w 0x2b9c16bc3c911fa 0x16cc0f2827f0382 0x1e9c179855d0b5e 0x100c20284090ff2) (w 0xb5e17982d695cf 0x2b94574c69715c5 0x1e2a576c57b15d7 0x23f406988091122))) (q (q (w 0x2b8c348886b0792 0x10241798ae7100a 0x2a843a887e9080a 0x1d441f387ed1123) (w 0x2bbc4488ad695df 0x282a448c403080a 0xf9c2454ad78842 0x1f444a9876e95df)) (q (w 0x20142d988ad0562 0x23f434f889715c6 0x20243a88aef0fda 0x1fa444885410ac6) (w 0x101420482f31542 0x231c12248918806 0x2bc6059890b1543 0xb44579c5090b9d)))) (q (q (q (w 0x17742f388090ffa 0xac4578876e95eb 0x10242d9822d0512 0x1f42578c8050806) (w 0x100c2048af1115a 0x13a452d48ad900a 0x179c2da88090ffa 0x180412282890bba)) (q (w 0x1fe43d383bb0d36 0x2bd40e04af185e2 0xbbc03487a70ff2 0x43c08882b10266) (w 0x2bc405580b30ede 0x15042b087d1045a 0x100c2028805115a 0xe9c28840698bc6))) (q (q (w 0x173c2b4820b10e6 0x202445b82d31306 0x220c2de80c70f16 0x21ac37683c50792) (w 0xc9a087c2f505e6 0x12341c6810f0cea 0x8b424583e30fd2 0x10241a182f105e6)) (q (w 0x224440080690fda 0x1dba087c4050806 0x95c086880515ae 0xeec44180ab0f16) (w 0x19dc33a889710d6 0xe341f187e906da 0x1e9c179848d0916 0x99c201840505e2))))) (q (q (q (q (w 0x1a43f6810f0fa2 0x15c2034c8911002 0x1bec2b8410f8df2 0x1d42439c8970b7b) (w 0x12643f8406980d2 0x224617a82f109ae 0x220a456c3a70919 0x1fc0a9488385e6)) (q (w 0x15a428085c880ff 0x4ee09d86a695e3 0xf2a035c06b10ed 0xcaa09dc2f30276) (w 0xbc41798877809a 0x2bde4398a0a95eb 0x2be628384610b9d 0x2bee00a800b05dd))) (q (q (w 0x1fe41ad8afd8736 0x2c060bd87f095ff 0x2bda568cad10499 0xbcc1954af7881a) (w 0x15b41ed4b0385e2 0xbd417882b8960b 0x2c2621c848c960f 0xbcc3f483e9078a)) (q (w 0x2c2e37c886b0ade 0x2244586c2b10b69 0x2b8c20c88050ede 0xe3458583e30fda) (w 0x1b1c17882f3064e 0x225c50587010cfa 0x2bd407e48918df6 0xbd417989a095eb)))) (q (q (q (w 0x2c1e58387f09343 0x1b1c57a82670fa2 0x2bdc44887010cfa 0x1bec44b89f10df6) (w 0x2bf257ac57105e2 0x118c03f4afd8742 0x2bd657a875080ff 0x11c628384710b9d)) (q (w 0x1a9a585c2bd04bd 0x110c09d470b8e16 0x26a4583413b81a6 0x2c1e17883b50d2e) (w 0x1bb2587c4af0d9d 0x3da588c2f50b0a 0x2c4e05e8133004a 0x8ec13480c315a1))) (q (q (w 0x9a43df40c38562 0x2c1e2068b06962b 0x24ac17381fb0ff5 0x2c1c2d985990236) (w 0xac42ae87f90f4e 0x30c58a87d115b2 0x157403487f90562 0x30e57a880105de)) (q (w 0x91a583c39d091d 0xef434d86011602 0x10343b782f10166 0x18043674b01845a) (w 0x16cc58087d0962f 0xa0c13f8285162a 0x1a417780c30232 0x30e57a88010aba))))))) (q (q (q (q (q (q (w 0x2c061ec838107b5 0x1d4458ac26d05cd 0xf9c07c4b198502 0x7ec46c4b1b84da) (w 0x1fe43d382e705da 0xbcc1e448d984da 0x2c6446c8750963b 0x1f4246cc55d0b62)) (q (w 0x9ac1284b1984d6 0x1bb43228244963f 0x9444a987d09643 0x254e2ae82f315b2) (w 0x1d42591c26904a1 0x20244a987ed1636 0x2b6444c49538b2a 0x254c3f48add0a96))) (q (q (w 0x28405380a50ede 0x2c961368a9692a7 0x1a7a593c55d0ea2 0x34c22783cb0d02) (w 0x4243c58b270fd2 0x2c8c3e8822d12a6 0x23642c285951012 0x2842ae82f505e6)) (q (w 0x202c02b40a7814e 0x45c16582eb01ea 0x1e9c15882af04da 0x91208bc27f0ff2) (w 0x236617880b31326 0x2940508007022d 0x1a40618751014e 0x1bb2053caf51002)))) (q (q (q (w 0x23744d040c3845a 0xc6457187f50d22 0x45e2b3846b07be 0x2b824a9c9a10fe9) (w 0x21a45704117822e 0x2ca625287f49647 0x20242e784f30a16 0xf3c07281410bb2)) (q (w 0x29417a82f307ca 0x45c571869111ba 0x20143f68af51002 0x5042e74b2b814e) (w 0x21fe052856710fe 0x46c14282810ba5 0x159c034887f1102 0x2b840528af51002))) (q (q (w 0x2cac59183d30706 0x29c40287ed022e 0x1f4208bcaf51002 0x17321e9c681045a) (w 0x19ec1b645d38502 0xb4c08d487f8d2e 0x159c23585cd0502 0x45c57083af0aa6)) (q (w 0x1fb457a880100d2 0x45e3f480a7100a 0x1ff2570c5d91009 0xa142e94b238bca) (w 0x1fe43d3888e8ba7 0x2cae5378952911f 0x2c8e2b388051646 0x2022596c5e51009))))) (q (q (q (q (w 0x23743f48ae11646 0x20143f68ae30d22 0x2cbe13680f89647 0x2a54050875107ca) (w 0x14045944b318236 0x172c27985e50ffa 0x11dc59882850502 0x23742b382f505e6)) (q (w 0x20143f68ae30d22 0x4d45708a7288ef 0x1fa43f68b2308ee 0x29ce2af8b1e88ef) (w 0x2004034811708ed 0xdb208bc0a715ea 0x2cac3fe44778726 0x158c33d88dd08ee))) (q (q (w 0x20241e284390d2e 0x2b8c348886b11fa 0x2bd440082f3100a 0x45e08b80a70fda) (w 0x2cba570c7f915f9 0xf9c08d8a950142 0xbc443f83b4952b 0x122c43fc38d081a)) (q (w 0xf9c2e98a9511ca 0x12441c6836c91cb 0x19ec1da840d152b 0x220c34f86a3112e) (w 0x119422e878b0fd2 0x23961f382f111ca 0x2bf605080a51635 0x97c20680c71625)))) (q (q (q (w 0x1a043488653076a 0x29cc3e8822d0dda 0x46c05e828304fe 0xbd41788afd05de) (w 0x1e2c163858707ce 0xa0c57e81148507 0x2844d582ee8507 0xa0c0a18b1b04da)) (q (w 0x21fc24740a187ce 0x202405083e70916 0xdb20a1c80511ca 0x13d425286d70cfa) (w 0x123c1c68aff0ffa 0xf9c17a82f315de 0x159440487f50142 0x28640281430ac6))) (q (q (w 0x281c3e880c30d89 0xbaa061c2f50abe 0x1a40504143857a 0x45c0538af51002) (w 0x286116868080d3 0xbd4369826907a5 0x15e2053c9a10b0e 0x281a08bc565097a)) (q (w 0x14fa141c6ed0d8a 0xbbe2c382f5045a 0xf62034c0690ea1 0x122a1e9c3d5008e) (w 0x3dc13580c5085a 0x4457587ed01f6 0xf5c1d680410636 0x1400687f907a6)))))) (q (q (q (q (q (w 0x21fe1f280e10ace 0x3ec3fe8aa70921 0x4405385d7085a 0x117c22d8809022a) (w 0x38400687f908ba 0x1fb2053c40507ca 0x201443f80a715d6 0x11742eb8808814f)) (q (w 0x12f43fe8aeb0fda 0x201443f80a70fea 0xf5a053c0690ea2 0x9b444c431b8636) (w 0x29e59380a690ff 0xf6a472cadd0af1 0x15fc07d85470082 0x159c07083e504da))) (q (q (w 0x29e05380690ea2 0x2392071c0e307bd 0x16d4503457f8ace 0x12441d0835d0ffa) (w 0x10b434f827f0d8e 0x1c341e5811b022a 0xbcc21c840508ca 0x1fa4034800d0ff2)) (q (w 0x239c08d435d818e 0xd6c1be801091cb 0x122c24785cf0806 0xd742e988e50282) (w 0x29c034800d0ff2 0x1f445b41418aca 0x464245842d0022 0x15942e9800d0ff2)))) (q (q (q (w 0x342e988e511ce 0xba21aec56500d2 0x140424883a30452 0x9fc14282810b96) (w 0x45421681b30372 0x1014232870d0236 0x9fe2b2800d0ff2 0x1a413f814106b9)) (q (w 0x1ff45608b2c8283 0xb4c13fc56514de 0x26041368968850b 0x17243a887310a1a) (w 0x44c09d840902b2 0xa1415e878b0236 0x1fe43d385d304fe 0x1fa4034800d01fe))) (q (q (w 0x5043f68565014e 0xbcc572899881ff 0xf144448ae28227 0x15e4179855d100a) (w 0x1fb407f84390226 0x159405387e90282 0x46e135875081ff 0x15f42ae8ad30185)) (q (w 0x20142c382828187 0x282a09dc22d05ea 0xa242d98141881a 0x180458888d10486) (w 0xae436786c50d9a 0xbc42ae87f102f6 0x1f4409d822d05ea 0x30e2b280c30236))))) (q (q (q (q (w 0x24141da89dd0789 0xbbc3f688d10277 0x15743e888050bb2 0x1ff425e85790abe) (w 0xbcc07f88090186 0x159405387e905e2 0x3fe1f387508187 0x20142ec827f8fda)) (q (w 0x44c4a642838aba 0x159423d844107d6 0xa0e13f87e90506 0xb5c4c482a10231) (w 0x1a8c2ca8ae70ba6 0x2b9440284390d2e 0x1fb42bd8aed0226 0x157c3a883e704d6))) (q (q (w 0x3417887f90f4e 0xa0c40485650fd2 0x11dc49b82b8850b 0xbc425e87fd0fe2) (w 0x26a450342a185ea 0x2b8c3fe869705af 0x15741e688050a02 0x11f41da42ef8a8a)) (q (w 0x19f446883c5064e 0xae436286cd10d6 0xd7617a82f105e6 0x1fb415082ef1299) (w 0x1d44177c56507ce 0xa0c40482850fa2 0xa1649b8a068507 0x29c03482830185)))) (q (q (q (w 0x1a8c36a89a08187 0x1b5c44b813a8507 0xbc417989a10da6 0x1fa43fa87ed04fe) (w 0x172410485cc8277 0x4ea13fc5630413 0x223a09dc0c3014e 0x23404885d303b2)) (q (w 0x1cc43fe856300ea 0x13421c878b1012 0x23f41c683950726 0xc9c19588651106) (w 0x268436b867d120a 0x1fa403482f105e6 0x4ec06187f5014e 0x29e2a988c2811b))) (q (q (w 0x95a061c52305d1 0x225c0a0413b84ce 0x102654c848a83b3 0x174e2a5855307a5) (w 0x912441c9cd0b69 0x292c581488f845a 0x3da461c04d0ae2 0x1fa2472c2f113e2)) (q (w 0x239e06380e1163a 0x239c47281411121 0x1bec37c889710d6 0x312461c8c30ae2) (w 0x239607d80f704ce 0x1d42473c89715ad 0x23440080691186 0x236232848c80d3))))))))) (q (q (q (q (q (q (q (q (w 0x15c437d81d91121 0x4457041d98ea2 0x230e1c684909123 0x15c4380867d1529) (w 0x4457d41d983b2 0xe6c3fc8890926f 0x7624a6c35b1123 0x34c1e541d995ee)) (q (w 0x268c23187e90f16 0x24da4ccc43905e6 0x266424749378ff2 0x14ca4a6c94d126e) (w 0x38418d499983f6 0x238622a88e08637 0x24da4e6caa10775 0x173a525c45508b6))) (q (q (w 0x24da54ac37b06fa 0x236254cc46308b2 0x2b063b788d98522 0x2362569c2c704bd) (w 0x2b5a46cc805045a 0x22ac3f483c51112 0x23643e8855f04d6 0x10ac21688050ede)) (q (w 0x123c21c82f3081a 0x10ac24848898922 0x2004444875095af 0x12f44a9488983b2) (w 0x23440a0849092a7 0x1f4415c81418d9a 0xbd417887f104d2 0x15f4570c1d91002)))) (q (q (q (w 0x281a571c1d91002 0x2004571855d0282 0x28143fa414183b2 0x28162b185651012) (w 0x200417a82f30282 0x28120a0c8dd03b2 0x2b02502c2f505e6 0x281a560c40d084e)) (q (w 0x2b644714ae38aba 0x20040a086c515c6 0x2002573c80903b2 0x123a56cc1d915b2) (w 0xbcc352878b1532 0x1b5456c88ab0fd2 0x2b8c57384f5094a 0x76440082f505e6))) (q (q (w 0x2a660a086c51112 0x1f442af811b0af9 0x1fd42b287f10572 0xbc40a086c51532) (w 0x5060ec880105ea 0x11642e382c70f15 0x1c7456084890872 0x24dc40485870d06)) (q (w 0x8b427985030a02 0x15743e888051246 0x159425e85790abe 0x21f2341c2f50ff2) (w 0x1e2c16380d311e6 0xbcc22b84591012 0x11644a6471d8872 0x1a943c5848f0922))))) (q (q (q (q (w 0x22ac47187e91012 0x241415c87d10abe 0x1b4c36b86d50d8e 0x1fd457087f11342) (w 0xbcc0a087fd0d06 0x76440082f505e2 0xeb41e941419112 0x15f446c8b188d07)) (q (w 0x1a9620684270ede 0x1a940ec8aef1001 0x16840ec88010ea2 0x61c25d87f49113) (w 0x18cc46e81a31342 0x144194867f0cea 0xde43fe87310432 0x24dc448839d06fa))) (q (q (w 0xe3417882f31112 0xa1419448898282 0xe743fe873100a2 0xbc417989371122) (w 0x1d42142c5a1071a 0x15442ab840b0d4a 0xa142d080691112 0x1a960ec88010282)) (q (w 0x1dbc4d088e70da5 0x159420587f5084e 0x2004034854b0a9a 0x8b4560454d83b2) (w 0x151c2af840b0fa2 0xa142a686a50a86 0x5040ec880100d2 0x19dc44b8a0a80d3)))) (q (q (q (w 0xe7439880510652 0xbcc2068425126e 0x504245838d05e2 0x1ff2034c069100a) (w 0x1fc44a984990a2a 0x1fd42e385650af2 0x98c12f818f0a76 0x196c36386d50e42)) (q (w 0x1a9c34f86a3120a 0x157c06982c70796 0x11643e888090f16 0x1fa449b871d08ae) (w 0x1a421c8a4b06f6 0x200417a82f105e6 0x2b6a034c14103b2 0xbd417887f10572))) (q (q (w 0x1fd42b28a071132 0x19d436388dd1342 0xbcc02883290cee 0xe340ec880105e2) (w 0xe8c39883a10ffa 0x200407f814100d2 0x11dc3f6406983b2 0x29d207fc67b00d2)) (q (w 0x281c47a850d11f6 0x23f436384391012 0xdb43f486770226 0x46c2b2857d15ba) (w 0x1fe43d382f3097e 0x3fc351851305e2 0x3fe03487ed0726 0x268436b867d08ed)))))) (q (q (q (q (q (w 0x1fd2089c0690fda 0x3fc3e881130542 0x1f4207fc0690fda 0x15ec2bc811b05de) (w 0x28143a888090fea 0x21ac46e88fd1342 0xbcc1c9836d0cea 0x44e07f80690fda)) (q (w 0x3fc089857f0fd1 0x3fc2ae82d681ff 0x1fb42ae880515d2 0x219207fc0ff00d2) (w 0x238c3f488090882 0xae43e8855f164a 0x1b4c36b86c7120a 0x12f43fa87f112a6))) (q (q (w 0xbd4178826d0b02 0x3fc3fe80690fda 0x1f441ae87f08227 0x1a43f6855f0237) (w 0x50608983e50fd2 0x1fa42bd826b0235 0x44c03487ed07ca 0x11f41b6411b8282)) (q (w 0x1b5c432892d0cfa 0x1fd43f886970d46 0x46c25e8ae512a6 0x3fc3fe80690fda) (w 0x3fe08983e50fd2 0x20243fa828311f9 0x1fa407f85630aca 0x1fb4179811307ca)))) (q (q (q (w 0x194049406980d2 0x1d42089c3a501ff 0xc841ea406980d2 0x1a457a88008237) (w 0x5061d683d880d3 0x76624c840d1479 0x15ea141c23f0d01 0x1722142c4bd0aba)) (q (w 0xc7454542a188ba 0xb5e2b683d707b2 0xbbe2168065025d 0x273c18681990655) (w 0x14042b484b886bb 0xb04162861686db 0x2bc05a85f88797 0x4400a86e488ef))) (q (q (w 0x238223ec75f0016 0x46225cc425075a 0x9f40e0453b8502 0x212c0058a868a9b) (w 0x97c32d869a8aff 0x1a9637e82448ceb 0x1bf62b583ad1525 0x27fa29dc53b0299)) (q (w 0x1c7631d85f701aa 0x82e10583890a21 0x21ac13080390791 0x35438186f90cb6) (w 0x196448283c68e63 0x12a23a8c87d01a6 0x1dbe0b48165061a 0x1b1c3d984d90935))))) (q (q (q (q (w 0x1fb61f388e28f17 0x1b1c3f8c2ff0939 0x5a40b187f08feb 0x99c15587d28ffb) (w 0x5862b087bb02c2 0x1eee2b88ad504c1 0x1d2a3e9c04d1435 0x241447e416182c2)) (q (w 0x1edc186876f0dae 0x159c2b287cd0f56 0x2226134857b0ac6 0x1404448c5691285) (w 0x238615e8ace91b3 0x239e2af826b152d 0x9a42be83e50e95 0x1bb2479c5670abe))) (q (q (w 0x126a491c16902ce 0x58c26c89230d8a 0xf9c3a5492382d2 0x248c2c387cd11c6) (w 0x157c0b087c90f66 0xaf410782ea8f9b 0x196c3198acf121a 0x1edc3b786d91247)) (q (w 0x157c3e687c112de 0x1f3613488f30f56 0x194a0a1c143159d 0x24de0b481630f16) (w 0x243420b85fd0c59 0x3d40a180ab041e 0x1f343d781610f92 0x9843a580c704d2)))) (q (q (q (w 0x18b20a1c16702ca 0x50c02681a10f16 0x5a40b18165126e 0x50a0b0c1610f92) (w 0x1b6432d86330fa6 0x1f0425e87b70ede 0x50e47987ab02c2 0x1eba0b0c5631221)) (q (w 0x157c0a187cd1112 0x59620b83b88287 0x3d22fec5690b99 0x1c0c2b8476f809a) (w 0x50c2b887c48f17 0x241c43389908287 0x1bea3d5caad13d6 0x5a40a181630fea))) (q (q (w 0x160c27e41438f66 0x160e1c1831e82d3 0xba23d7c5010799 0x90c107828911c2) (w 0x1c0c3198601121a 0x59c43781630ae2 0x13ba0a1c1430f46 0x58e099836503ce)) (q (w 0x50c3e241678b6a 0x24b2087c7c5021e 0x10bc2d94143919a 0x1ede28489de8f47) (w 0x1a023e0c37b0921 0x15141e647c58b1a 0xf3625e85010af6 0x1eba3e4c8c70771))))))) (q (q (q (q (q (q (w 0x9b43a547af897a 0x1ecc3fe86cf1246 0x1ece10782ec8e97 0x16f23e6c28911a9) (w 0x83c47447d39182 0x1ff621588828feb 0x123a441c2890485 0xac44624889874e)) (q (w 0x235614482ec918b 0x156a087c74b021d 0x254411d810d0b3e 0x125e17a84968477) (w 0x197a2cfc2f50cb9 0x157444e42f585ea 0x197e2b188988cbb 0x280a1e6c5690799))) (q (q (w 0x15a4537474b844e 0x23ce2b28ab291c3 0xd42486c5630b99 0x16544fd43518a36) (w 0x24de13482569247 0x8824a6c39b154d 0x158401642218a82 0x254620e8a1c805b)) (q (w 0x22e24a9c5611571 0x25ac1da48b98562 0xe441c7804f08ee 0x25ae08783270656) (w 0xeea4c8c4950571 0x150445e42838506 0x2686369869f0a86 0x1bdc49687cd1229)))) (q (q (q (w 0x15c437d88970d8e 0x142c23085c88f9b 0x193a4fdc5430a82 0x7bc1398097143e) (w 0x9840cf82470486 0x196c31986011206 0x193e087818f045a 0x193c0cf81c70485)) (q (w 0x63c11686330c02 0x7d42f9819e8c9f 0x17ce083818f1442 0x8450f80970bed) (w 0x21bc123849d04c2 0x18b431588c10d8e 0x5ec24a8069045a 0x91a4ffc10f031e))) (q (q (w 0x8b4300864f0036 0x1624343464f80d2 0x1c441aa85171426 0x193c367849d0936) (w 0x1b6c4ff81a1033e 0x299c034863b0bea 0x8b42f98495031e 0x43c08384c902f6)) (q (w 0x283c2c586868be7 0x1644343435586aa 0x145c0e485f306aa 0x193c367849d0936) (w 0x41c2648a6700d2 0x12540c781a1033e 0x145e17a86ec86ab 0xbfc2fac9730769))))) (q (q (q (q (w 0x1a4e34989ce8e23 0x26a41aec35d0939 0x1a4434b88dd0cf6 0xf1a4b9c495125a) (w 0x11dc51c49ff90d6 0x2816087892d0776 0x281e1238b170939 0x972505c3ed0915)) (q (w 0x129a13ac27304ea 0x7c40f788f991f2 0x129618684a483e3 0x175442e4a0f892a) (w 0x207a4f6c9ed10b6 0x16542fe4a1b948a 0x28764198a488bfb 0x287e158842f02cd))) (q (q (w 0x28f607080db0d75 0x312524cad504bd 0x114a525c00d000a 0x2154537c6390d5e) (w 0xc341e448099012 0x15ac1d683de94eb 0x33411a8260950f 0x2a4e0f984fe9517)) (q (w 0x43c2f58609016d 0xf141b5832c9533 0x7140bf4aa78612 0x85c10a8398955b) (w 0x2aa60608aa88733 0x2ace06d80bb01f1 0x2ae62b889ff0df1 0x2b0622284431039)))) (q (q (q (w 0x2b043c784410f41 0x133c2f189be9583 0x178c2f3885a937f 0x1cac0ad8768959f) (w 0x55c0ac872882b7 0x54378415782b6 0x56e39e80110016 0x2a62395c7c10915)) (q (w 0xf7a3e0c0cd01aa 0x123256cc56b08ba 0x260a56dc3a1085a 0x78c2a6498385a6) (w 0x5340978131040e 0x1041eb412f829e 0x34c131454d807a 0x112c30b4add858e))) (q (q (w 0x2a570c10f088e 0x1ba571c3a3073a 0x43c082406f821e 0x1c60878070820b) (w 0x261202cc10f00b1 0x43c2f54985821e 0xe08780028bd7 0x17e22f7c10f0bdd)) (q (w 0x43c2f845f9821e 0x17de08785f68be3 0x18f231dc10f0c75 0x43c31b463d821e) (w 0x6be08781ae8c6f 0x86a30bc10f0c2d 0x43c51a421b821e 0x19a60878668946b)))))) (q (q (q (q (q (w 0x1a921e5c10f0795 0x43c23b46a5821e 0x43e087871c88ef 0x1c7605c80bd1005) (w 0x2262572c5f70c75 0x12545614ae787c2 0x158c2b288469587 0x2c00886ea95d3)) (q (w 0xcda575c825002a 0x10a423e4aed8bf2 0x26041764af58862 0xff41c3847c95ef) (w 0xd8452d894315f7 0xaac2b0889d1116 0xad43af874d14fa 0x225c05583b895fb))) (q (q (w 0x15c40b986fb04aa 0x153c2b187631446 0x29f446c875b15fa 0x222c206874d0ebe) (w 0xaac2b0889d09ae 0xff423e4afd8eb2 0x15a44a187ff0a16 0x158444e888b06c2)) (q (w 0x2bec3ff4aff8556 0x227444583611286 0x1d8257dc2ab0ac2 0x14f42534b038bce) (w 0x1be432d88dd04c2 0x129e2b8818f0e06 0x225c0cf89f70771 0x63c38186fb0c66)))) (q (q (q (w 0x1584174820f0ae2 0x222c2a7840d0556 0x1d6c57d85630ec6 0x179c3ab49f795fe) (w 0x2bfe57e8b0295f7 0x2ac588c8d70ae1 0x15842a782551627 0x23d4230847c84ab)) (q (w 0x2bfc3ab8255084a 0x7844458361081a 0x219c1558561113a 0x7863af874d13ee) (w 0x7843b1826905d9 0x1d344fb886703b6 0xaac2b0889d0ebe 0x158413489b883c3))) (q (q (w 0x2bea12ac5950556 0x68a4dcc761084a 0x274436c863311ee 0x1d6c047818f020e) (w 0x11f4285837d0712 0x13cc12a87631372 0x76c0f3875903c2 0xd8457e89f710ce)) (q (w 0x1584155888b113a 0x15c20f0c74d0ebe 0x5ec123425595aa 0x250a4dcc22d0713) (w 0x27643b047b78f6e 0x27de1f1849093b3 0x79e0f381e50265 0x2bee16b832107ad))))) (q (q (q (q (w 0x154405805f0115 0xc3c23b82f495fb 0x25c54c4aff861a 0x10fc21d86849633) (w 0x2c7e17d8aec963b 0x259c1da80b1015a 0x214a591c30f0612 0xb742af85b10bae)) (q (w 0x12f442584cf09aa 0x2baa593c5651222 0x12ec18f83e10bca 0x6d40c18005123a) (w 0x159426981bb09a2 0x2ca61a2833f0692 0x205406986750775 0xf9423e46758f32))) (q (q (w 0x2cae1a48345067e 0xb4c59582ff0ce9 0x2c9c11580ab10ae 0x212c594824f049a) (w 0x15f425e8853143a 0x13542af89110b62 0x133c1a48345067e 0x159416e82df057a)) (q (w 0xcfc1f3847c8ceb 0x214a593c349068a 0x15cc42585b10bca 0x134426a88f3097a) (w 0x20922b9c4d3099e 0x15ce16e8573164e 0x2f405c80470cd9 0x12ec3af80fd01f6)))) (q (q (q (w 0x6943be8187009a 0x26a431989591212 0xbfc0bd89150d9e 0x12f4429884b09b2) (w 0x15cc2c08899143a 0x83c2b286750fbe 0xd241a2833f09a2 0xae205cc2df09a6)) (q (w 0x18044d482470a7a 0x2cc1df869b0d2e 0x16d4206842f0efa 0xae60bd82ff099e) (w 0x1cf411385e11095 0x83c31981a500a2 0x12ea1dfc78b02f6 0x179c4254573923a))) (q (q (w 0x69233ac0b9109e 0xbfc0bd832f1252 0x56c1ca8051143a 0x2bac1078675044e) (w 0x19d61a4833f068a 0x103420b85b510a5 0x5ec419478b899e 0x2ca62ea885292b3)) (q (w 0x15042b485b110ae 0x287415c86749657 0xb741a48345067e 0x213c1df88328573) (w 0xae615c88530172 0x11f21dfc17b0349 0x104023867581f6 0x2cb61a48345067e)))))))) (q (q (q (q (q (q (q (w 0x12ec01f81970ce9 0xd1419f84d1165a 0x287201fc4d30692 0x5cc12680ab12f2) (w 0x1bec3198897033e 0x83c0c385710e06 0x1f7c1a48345067e 0x10e453c4197909e)) (q (w 0x108417f83b70baa 0x15843be8a1d10a6 0x3d42ad80ab017e 0x11c40a83ed0762) (w 0x12ec183831d0082 0x1354006803f032e 0xd241a2833f09a2 0xfe3ef884f09a6))) (q (q (w 0x209442b845d14f1 0xd1418f85e30baa 0x11e427856110a6 0x9442ad80a30cd9) (w 0x28e26984d50f7e 0x6ec26880470ae5 0x2e415c87df09a6 0xb7c16e803f0146)) (q (w 0x2cac05c82b90fbe 0x213c16e84cf09aa 0xc74071403f8172 0x11742f18aea808f) (w 0x214c1a48345067e 0x34c55c40a3909e 0x10e43cc80a3102a 0x175442b8a7905a6)))) (q (q (q (w 0x16c442980b9109e 0x133c26a82dd0a92 0x1c0a01fc03f0a9e 0x1efa051c571095e) (w 0x270205cc5410a9e 0xcfc1a48a1d02e6 0x38e060824d068a 0x37c1e785c905b1)) (q (w 0x31c05c80e314ae 0x26ec06080f501fa 0x6fc0dd84d109aa 0x2e61a48345067e) (w 0x16c2071c5e3109d 0x65e26784d50ac2 0xf941f180e315d5 0x214c1a48345067e))) (q (q (w 0x20ca071c2dd032e 0x93c05581731586 0x259a0dfc54f04a2 0x2fc3be82b990e6) (w 0x34c13243b78156 0x1e64132c30d031e 0xaf42ea885705a6 0x38c40a803f107e)) (q (w 0x213c16e819710a6 0x29e41698474879f 0x11d61a4834510ae 0xf3c1f38aeb0bb2) (w 0xd241a2833f037e 0xb740cb885305be 0x38e01f883f01c6 0x6fe1db81830499))))) (q (q (q (q (w 0x6d4071855f109e 0xb7c01f883f0172 0x38e16e819710a6 0x214c05c81b5037d) (w 0xb7401f883f032e 0x60c12741bf85be 0x6d42af857d0a9e 0xb7401f883f0172)) (q (w 0x68a05cc0e305be 0x38e0c7857113b6 0x2e605c81bf109d 0x27e07d809f01f9) (w 0x63c481895b0345 0x91a0dac20f009a 0x5ec0dfc25f112a 0x3f406380ab143a))) (q (q (w 0xcfc11681b501f6 0x20fc15e8349068a 0xb7c05c87df007e 0xf3e2ae85b0836b) (w 0x8b40c788f1048d 0x63c48144af82f6 0x15c4381865b0ab7 0x1efe41f82bd0ceb)) (q (w 0x177c42b856308e9 0xcfc1f383e515d6 0x1c4223ac349068a 0x14450e878b072a) (w 0x1efc42783e715d6 0xcfc425822702b6 0xfc16e8349068a 0xb760da80b90fbe)))) (q (q (q (w 0xb7423a87bf109d 0xfc05c87df036a 0x16d420688d6807f 0xfc23e40b9899e) (w 0xfe19f83450692 0x6d626784d5079d 0x27c07d80e10cd9 0xf3e2b185ca85bb)) (q (w 0x93c12983b712fd 0x5cc0bd87df04ce 0x1d7c0dd820f0146 0x172c2a0854f031e) (w 0x134401f83cf109e 0x68a1dbc83309aa 0x177442b466d831e 0x1f7a3dfc3b70f17))) (q (q (w 0xb7405580c1095e 0x1343af83e301fa 0x20940718833041e 0xd2452b820f0f7e) (w 0x41a071c33f068a 0x21bc46e855b0b7e 0x5ec0cf82dd8c56 0x1efe3ef84af831e)) (q (w 0x83c071875f04ce 0x38e1db88571066 0x20cc1db82dd10ad 0x21cc0c7819e90e7) (w 0x21ce419820f02f6 0x11f244acb0f0935 0xd141a48a5711ce 0x21cc3ef48d7867e)))))) (q (q (q (q (q (w 0x38e071884f11ae 0x10d42d785d910a5 0xd1419f84d515d6 0x124246bc4cf0692) (w 0x175c21b884b0a5a 0x235c173897f0556 0x16041a4833f0b72 0xfc2af857d0a9e)) (q (w 0x14b61db88570376 0x6ec429897f0369 0xcfc296847c91af 0x2baa296c349068a) (w 0x14b43af83e70bb2 0xd241a2833f11ae 0x1a02296c3b710ae 0x17c431b858f0466))) (q (q (w 0x185425484f9062a 0x5dc32d88dd1516 0x1c0c37d86f902fa 0x13140c785710146) (w 0x20cc10784950ff2 0x213c07183b710ae 0x20cc10787bf0a5a 0x11f2051c3b710ae)) (q (w 0x28c43987df04ce 0x28e1a48345067e 0x6ec429897f032d 0x65e2ef8aea81c7) (w 0x8b40d286470485 0x15a42e541bb82f6 0x13e617f8a1c876f 0xcfc1a2834908f9)))) (q (q (q (w 0xf444798aea8a5b 0x13542ae85ae8c8f 0xf9c44c47bf899e 0x177c429882510e7) (w 0x235e425826d0bae 0xf3c32384bd10ae 0x13542b8884f0aca 0xd241a2833f09a2)) (q (w 0x28c41f803f09a6 0x12f446b48f18a5a 0xcfc26885650c8e 0x191e2698349068a) (w 0xcfc50e8051077d 0x38c3ef8349068a 0x176c425822702b6 0x215c323884f0baa))) (q (q (w 0x134426a820f076e 0xfc1a48345067e 0x18cc29680a3107e 0x90a01fc8f10e06) (w 0x2472051c28912b2 0xf0c1314345808a 0x74424d452d8d42 0x15ac15046478396)) (q (w 0x214a150c4d109aa 0xbfc4c846a18f7e 0xc5406a83c88f7f 0x103420b86a091af) (w 0x23c650b825c8d43 0x93a479c65b11ba 0x3da48ec5410a9e 0x21924acc3db1546))))) (q (q (q (q (w 0x1b4430a49db90d6 0x9b43af46159212 0x17ce46f85f28da3 0x11d42ef83cf10ad) (w 0x212c26a83d1104a 0x133c268803f0a62 0x11d63af86d10b02 0xd2419f83e70869)) (q (w 0xcfe2b2857d0ebe 0x914322886f0ab5 0xfc17582bd0166 0xa2419f883f0efa) (w 0x135426785af0562 0xaac3ef822d0aba 0x1f2412241b5836a 0x12f42f2884a867f))) (q (q (w 0x6d4429834988ea 0x22f447e88568f93 0x24b4348886b11ba 0x2c9440a830d0d42) (w 0x20fc3af849509aa 0x19442ad46a18f92 0x1f2617f89910ca3 0x215c1e788bd857a)) (q (w 0xd2441f84d109aa 0x214c350855f0fbe 0x6d442985d9036a 0x2094593857c8693) (w 0xa2447646a18692 0x127c367860105da 0x212c0bd82ff09b2 0x214c23a803f097a)))) (q (q (q (w 0x1a842af87df036a 0x285e0288a6088eb 0xbfc1d3817b0e7a 0x133c268884b0a66) (w 0xfc1754a79807e 0x5ec3288aca961f 0x29e426c8b0f057a 0x157c3ef8475107e)) (q (w 0x214c1a488250d42 0x176442b4349836a 0x6d442983490ac6 0x1b5c33e832c88eb) (w 0x63c39e84a900a2 0x14cc186838d074e 0xfc26784d11096 0x11d441285d7092a))) (q (q (w 0x159c42b883f102a 0x214c1a485630aca 0xb5a0dac833036a 0x3ea1a4c0df1356) (w 0x5ec121447580a6 0x10e02183208ca3 0x90a0dac6d10369 0x10441da46a1845e)) (q (w 0xc1424e46d185fe 0x6342f8473d82fa 0xa242da484b8c6e 0x29e61dc8245081a) (w 0x134426a856b0b95 0x2c3e144824c9597 0x6d442785d501c5 0x2cae2178b0c964f))))))) (q (q (q (q (q (q (w 0x1bec300889714f1 0x213c26785710e06 0x226a53cc22d036a 0x2cc53c489b8a8e) (w 0x1f7c2678b2b0efa 0x213c4128b29164e 0x2c8c1e444cf836a 0x1be4224889710d6)) (q (w 0x13142b88ab90df6 0x10840da884f0ff2 0x22c43cc80d301c6 0x99c17682a90efa) (w 0x133c42b875f007e 0xb4c43e87988ebf 0x34c130477d857a 0x119441f8799031e))) (q (q (w 0x13543be85cf076e 0x213c12a822d09a2 0x20943af87df036a 0x20523afc4cf10ae) (w 0x133c42b875f0542 0x213c3c582a1904a 0x14419644cf836a 0x110c06989fe8ebf)) (q (w 0x38a3bec6f90542 0x213c3ef80e38bc6 0x17c23c5c2a1036a 0x28c501482581aa) (w 0x1c0c300822d007e 0x1e2c2b8877d0f32 0xfe26781b5109e 0x213c2ee8acb10ad)))) (q (q (q (w 0x213a051c2a1036a 0x38e15081b501c6 0x20cc0bd87d30485 0x1f7c11681b5109e) (w 0xc1c4b544cf81c6 0x61c41f84bb05fe 0x2e4481855b1066 0x26fc42982bd0a82)) (q (w 0x225c33e85e30146 0x1c0c37d87010cb6 0x131426884d50ae2 0x205415087f909a6) (w 0x1f7c2678289007e 0xfe0da884f01c6 0x5ec24a864f0341 0x2e605a85f08147))) (q (q (w 0x2ae41e280371631 0x1a42b886f910d6 0x6c0be81a481c7 0xa861fa86ec836b) (w 0x131631f86ab0845 0xed2267c6d1066d 0x225c4bc43038606 0x134e2b886fb09a3)) (q (w 0x18d226ac5951175 0xe40d0463f86de 0x1aae155802c8c9f 0x12da2fec2d30bf9) (w 0x26c303477d830e 0x164e2c986ec8f17 0x6823ccc2fb066d 0x1f4e0c7866d155a))))) (q (q (q (q (w 0x1f7e0d08aad0345 0x22e40ed85231555 0x158444e82e90b9e 0x1e4c41d883905a6) (w 0xfc49f87770f6a 0x20560fa82c88ff3 0x6be14b81af0cc9 0xe2e1c582ad13cd)) (q (w 0x1d92332c5e30fc9 0x1d5c3b3874709aa 0x1aac4f744d58e9e 0xaa43f5483384ce) (w 0x1f7a3f5c267017e 0x18a41fa86ed04b2 0xc24576483f85ea 0x17dc41f484f8602))) (q (q (w 0xc94180884f0bf2 0xd4c01b80cd061a 0x214e2ed87e0907f 0x1e7a42bc2ab05d9) (w 0x99c42b88631162 0x18cc034883e9173 0x1be443583c50e06 0xee41dd8ab90ae2)) (q (w 0x134c2b886fb112e 0xb9c2cc88be907f 0x20c441f48bb849e 0x9dc37644d389a6) (w 0x1d940f08766907f 0x1fac3c1493f8e9e 0x1e0c445878492d7 0x1dda4dfc93f0fd6)))) (q (q (q (w 0x135c52749e78fd6 0x2bb24ffc5b51462 0x28c60588413083e 0x692523c01b148d) (w 0x1bb2527c01b003e 0x1d6253cc4cd0996 0x26224ffc2ab13fe 0x27fe15589ff04ce)) (q (w 0x25aa555c5d50ec9 0x2ac4ff8aab0baa 0x8f426983b3081a 0x15c437d86c7112e) (w 0x103405589fe9597 0xc2451849ff8766 0x10844ff8851164f 0x21ac1e280371596))) (q (q (w 0x1be404b88970d8e 0x1a42b88ab90df6 0x13ea4ffc23d09a6 0xcc42c685c70bb6) (w 0x2ca649687589597 0x27fc2b886fb112e 0x8461088636965b 0x69242bc26710ad)) (q (w 0x5cc42b820f0ede 0xaac5968267049a 0x31c11e84d30156 0x15c438186331572) (w 0x62412d8aca8edf 0xbec18687df109e 0x1c5c381863305fe 0x17dc31485f90dce)))))) (q (q (q (q (w 0x1be443583c5006e 0x2142596cab90ae2 0x1345964b318baa 0xed455c80c701ea) (w 0x15c437d8b31112e 0x843b78aab04ce 0x1bec04b8897076a 0x2ac03485711572)) (q (w 0x1dbe4ff823d09a6 0x2b2a4ffc1c90349 0x21c442781ad0582 0x17e40ba86e7061a) (w 0x196c11680cd1146 0xdc38b87030c02 0x2ae437c886b078a 0x225c1dc83bb06a6))) (q (q (w 0xa5a555c5710df6 0x1b1c24f86f703a2 0x2bfc2c686ec9667 0x2bc17f82fb109e) (w 0x63c1b884fa966b 0x8cc2c7825d0b8e 0x2cb21b8c1ad0582 0x1be443583c5064a)) (q (w 0x1f7403480210ae2 0x1dbc2698ab9012e 0x1a45938b18965b 0x1be443583c5006e) (w 0x2ae404b87dd0ae2 0x42400786ee964f 0xba40f381310596 0x1db41078b2b0562)))) (q (q (q (w 0x2c9c00c80b1149e 0x1e2459683b5081a 0x134c3eb80ab155e 0x225c38186330ede) (w 0x15c437c886b0df6 0x5e45554b27807e 0x2aaa596c8a31557 0x1a411688a314f2)) (q (w 0x15c438186010df2 0x2cde17f87cc9557 0x8b453c80691669 0xdc62ed83709673) (w 0x21c6116817510e1 0x13bc39c82cb14c9 0x1441a687b50f26 0x96c0c78acb0846))) (q (q (w 0x69c0e381a5033e 0xa2414b85b50386 0x10341b888710486 0x29e459b8b39076a) (w 0x1b9c3318aaf045a 0x2bc23b85f10d5a 0x1a455580b3016a 0x1c0c30086330cb6)) (w 0xdc38b86fb112e 0x15c437c886b078a 0xfc59385a11572 0x14cb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(22,1139531664621764789),(31,235),(33,126457663250575),(35,74357461301979076927676551),(44,3166850113202627131669033295454382120826470417),(52,67),(53,544759511306613043529272934533),(55,389300641935207681905832873525591345864708),(56,38365811920806453636391324482660539411576364630033),(57,180325276221457),(60,8892267488468435869836),(61,8892371093253319286929),(63,8301967182757513912470),(68,855785094002106505),(70,1148541614803255455),(77,10404368998033204142103),(78,15827531609519291531283),(79,972878684850643080),(80,229256362475573),(81,1072164283802944757201960869926),(83,139102986592444),(92,14647012061239258005510),(97,1085498917742166204),(108,689133764974657566),(113,36573474423070146693341188),(127,7674768869354344947848),(129,3468379743010005704712),(130,2150128559605231334346751075393563),(131,196819964190821),(133,8117414171977157157012),(135,51509734987504993403814789031726825476),(137,8892253978219175354504),(139,1121530463808970968),(141,609136020754362200886062203014),(143,250092300902420468911854297110),(146,1085497266528518319),(151,4746633559128831128088861266329748),(157,1139510222399938708),(159,463918594536030230),(160,9076798003793396162710),(161,23958691932),(171,711654512695975969),(173,981897982155816976),(176,140204444549301),(177,8855504629451168391316),(178,186925366124564),(179,9335133486166498844820),(180,2555860942180513008015369606545454),(191,10773348927599370608644),(193,11544076420),(194,12080947332),(203,8265123243004034801777),(215,37480611392548597035008028),(218,1333121018260267013),(221,454896551270416392),(222,1098981675722277045),(223,2287634983410441830420),(233,128452353101016640017170444),(234,11879620740),(236,881489781753752351719245455428),(238,9002839869819446263940),(239,1351821),(240,140204712566936),(243,1067474069576982676),(248,13209264929288661360678),(251,130870278536229392593764366),(252,104465954103463),(257,1121523314164293729),(258,9076843046387410583686),(260,77078245480486929828659406),(261,131957436235919),(262,8633904988344181579921),(264,14610298719827592052753),(269,33853833920188962826453008),(272,1139546508028739765),(285,42208100642531451327920472706434441371),(294,846777897163456660),(298,2547833),(299,1139511872942522516),(306,56630687809567),(314,170428396429350),(317,129359563983575473029791770),(319,77078245493997728710770894),(321,126043061030288249131016229),(322,9335174032860353716408),(336,1860040528415645746),(338,9335106447525364908189),(345,3481969),(346,1148557009375109293),(348,68727597146132),(349,1135011022027219100),(357,1053947327709200543),(362,631422266450292401673656877215),(363,69823657410009289765077124),(366,1337638915230441525),(370,5172640920948995363429478349340834),(375,8301958157414907936913),(378,224307217989731),(379,896305396087570564),(380,950348591616016516),(382,1603350193599430733),(385,186923755470925),(395,12027736550504854511622),(397,8191327264457945718919),(399,117661570228358),(400,126457663250566),(411,15053020595190753755202),(413,923326993851793540),(415,414364154624098324),(416,932334193106534532),(418,11678310551),(419,986377388634980484),(420,571995401502796113850945233049),(421,119860593524899),(424,37480722203630075017445425),(426,108209781791927237704302628),(430,886472674627806017471321399364),(436,1612345298024800335),(438,9408924972660920205478),(440,945896818164078617971776872507),(452,1387164214124494868),(453,631423777865780787002555490461),(460,101553310987325458780397613),(472,119861130453138),(475,1148555359906750654),(479,1333121018596032520),(485,314468809833471633322033012780),(486,1148554810352263352),(487,1148555360645005502),(488,136904768757913),(489,9076798002144061571207),(491,999917878962077846),(494,134702322122872),(516,12618586377294266949702),(568,1148550410023714975),(569,136904768684185),(570,7969822186296669511815),(571,1842008535035191302),(574,119860593524888),(587,222108194734179),(594,1612349146651181143),(595,66527836299286),(598,131407277514886),(599,572013784303312944),(600,2924887),(604,1139534415481462938),(610,2515281263158786803703400460992540),(615,1010261835363701003315996885058),(616,27985223700),(617,544987237797232660),(618,5608377720136916172828),(624,13429734148748914294828),(625,13429788193594314162220),(626,13429788191944442740780),(631,131957301805228),(632,76171219038350535755694252),(636,119860593524805),(637,13503521126143398363182),(638,13503584177088541343790),(639,13503584176538181550126),(648,1080995317645164718),(651,15238848140609112014898),(662,886458763679836605567986024486),(669,549711270947250233615007760526),(671,235303676428338),(678,999917878961578119),(685,170431215026229),(697,74357719596934552016502918),(703,1080983771162443888),(704,136904768684216),(705,131406002446470),(713,1022660578606643191424032915506),(719,218259904036963),(730,139104060407996),(731,9335178535356911689821),(732,1098977826827378841),(734,3407993),(743,140203706269886),(744,1035914782559625239),(745,1130525566757953671),(757,1751936540138848260),(758,138546787033125),(759,1769950938648330244),(760,1787965337157812228),(761,13171439194919468965932),(762,50582904143880),(763,1823994134176776196),(764,1842008532686258180),(765,27985150020),(766,1148557008704356511),(767,3514653),(768,3547445),(769,17046683717),(770,3547409),(771,124826092160020613624643610),(773,3252501),(775,3186971),(777,3350811),(778,4058747622506614882342),(779,262470492037476332793191841836),(780,3547421),(781,9408852906269715611798),(782,3514655),(783,3547423),(786,3219749),(787,3252517),(791,3481897),(793,3547433),(794,14352044320389790793794),(795,1783483730447679532),(796,14499618272979467206722),(797,1819512527466643500),(798,1842030525603495980),(799,117571947095157761389420610),(800,14942340130748496445506),(801,1603340847749963781),(803,1603336999258267693),(804,2531613),(807,1333104524780437511),(808,1387164214594281522),(810,3449143),(813,3547447),(814,1148557009912430780),(815,1148557009912266936),(818,1135006070264832052),(819,3350845),(820,38085074311364760144543774),(821,3350847),(822,162734633517064),(823,3252551),(824,80273342496868),(826,66527366201397),(828,3449161),(829,3481929),(830,3514697),(832,229256362475570),(833,9076798003793396162695),(834,14610298737421724516418),(835,237502699683890),(836,14757962780698666025018),(837,15053110685878018850874),(841,1535784104560877606),(842,37782916814591227435909140),(844,68726255165469),(846,117658348609669),(848,1387141674538803236),(850,51177427936563469212387987540404125700),(853,139102986371253),(856,1134987379439861884),(858,15200554017583746646048),(860,3514721),(861,1143994578694602878),(863,1080944183911415920),(864,963850593599782998),(865,1035908187637710950),(867,3416421),(868,37783433323428591448727581),(869,75564874335441879278280861),(872,186925366157403),(874,3481959),(882,83572682702980),(884,180326685605958),(885,1008886589873487968),(886,227057339220018),(887,810728206269186100),(888,657604719426961424),(889,1139511872942645421),(890,13135468948546837192724),(891,1878056574514593845),(894,1148538315999994054),(898,9002839869819446263945),(899,1117012568181407864),(900,10921594022641766105105),(901,188570405322774),(902,9408893443614701092999),(903,3416445),(904,55531511873544),(905,117653515968549),(907,3383679),(908,1035926876180766772),(910,9150292209824074612856),(917,123709823844559),(918,122407650373614628820762655),(920,207263780716551),(921,8892344075504718643407),(926,195719848542213),(933,1148550408748392593),(936,423386197889818655),(937,9408970012502665863330),(943,180325276237841),(951,815221359663366231),(952,140200082014383),(958,9076843046387410583591),(965,562193327914918579519153949902667639914519),(966,968358042658701342),(972,15053020595190753697858),(977,9335178535359395365021),(980,860283745827127432),(981,9408924973757277577378),(983,1148554810352263394),(985,12617973809),(987,631425893670518145924761886882),(989,66523809234966),(991,195719982784565),(992,26296571781038489540403204),(994,1878070870179274802),(996,56631627333685),(998,1139477232956768309),(1001,89471284013947345996677124),(1007,89471284000410157895974916),(1013,120958427046041),(1014,9408961008054606168217),(1015,1477242806694608904),(1016,195719848542244),(1017,131957301944485),(1018,139100570230833),(1019,972878684850651271),(1020,67102061277488331534614556),(1021,626471412987466033258678304930),(1022,1139534415280054460),(1023,1148557009710989502),(1025,1116972980930379896),(1027,1139539360934699170),(1028,628911624662493794067850821662),(1029,1053944579265675409),(1034,11732696745459447185438),(1042,14647106643978392584196),(1049,990891434092494917),(1055,1860040526267899954),(1061,262463237744553761985037221892),(1063,2150158273491089234898790004178950),(1065,1080962875139235892),(1067,139100369059993),(1074,188023401332823),(1075,1148546560659128482),(1076,9408812373322977894598),(1077,3383639),(1078,2810185),(1079,3383607),(1080,51510160965148391581751648219505410052),(1081,9335174032859279589529),(1082,140203706269907),(1083,180329101443140),(1084,8302039248048467902494),(1085,170428463489046),(1086,1396163717401845791),(1087,1139547611432943769),(1088,9408812373322977501337),(1089,1387212592636117028),(1090,1612349146651205702),(1091,1148557009576755388),(1092,1085491220154351761),(1093,140204712886453),(1094,1148541614803320991),(1095,169328817643540),(1096,1148557009174192318),(1097,2941271),(1098,3984951637362918866980),(1099,3416405),(1100,1139547611432943800),(1101,9076901589883292999833),(1102,1148557009576886460),(1103,9113790554088039424148),(1104,4685909894469454970900),(1105,169328347742228),(1106,136905774579798),(1107,136905640345652),(1108,139104060145843),(1109,1121530462735098040),(1110,1085491220154384529),(1111,139104999932085),(1112,140200082014367),(1113,9076901584935490994326),(1114,3088693),(1115,1148541610709139598),(1116,6678514072338371149854),(1117,5132071149376702797653426826526897),(1118,105010273493045),(1119,1053947328648847525),(1120,3416373),(1121,123709823844433),(1122,139104395829405),(1123,2793781),(1124,1535756613347213332),(1125,306273915075067924),(1126,2924885),(1127,454917442997878804),(1128,3514709),(1129,138548666441821),(1130,12349472829),(1131,188023401275399),(1132,1148557009375518910),(1133,8302007728899599098006),(1134,3383655),(1135,2941285),(1136,9408961006405741690977),(1137,1148554810553467064),(1138,65287750332474188973015172),(1139,136903627546777),(1140,139100570386589),(1141,74357239914028594649227462),(1142,169328817643556),(1143,2793769),(1144,13209264929290070769702),(1145,15976740411108122673190),(1146,1148557009711120606),(1147,10201726985),(1148,13209264933140576059430),(1149,9335106447525834768546),(1150,1540300898059345990),(1151,1245253),(1152,2793801),(1153,170428463489062),(1154,3514711),(1155,1053946228801650850),(1156,1333121018596032550),(1157,186923486715933),(1158,1148555360644874430),(1159,11879637126),(1160,136905708339381),(1161,1080981566702493782),(1162,1603340847750348853),(1163,195720318328885),(1164,12617900199),(1165,131951596920929),(1166,1112492474403037348),(1167,13356089511),(1168,1080962875004821556),(1169,1148557009576632508),(1170,1148555905367113890),(1171,188569599918102),(1172,2695465),(1173,8633904985595402510493),(1174,22817841244),(1175,8191210155471250104470),(1176,12080160820),(1177,238047488950280),(1178,1144046255204180065),(1179,1139547607070425236),(1180,2924841),(1181,1121530463204991160),(1182,136905640345637),(1183,83571340443700),(1184,391851653843959830),(1185,1148557009711120574),(1186,1080962875139039284),(1187,1080981566836711510),(1188,170427859386390),(1189,1333121018595950600),(1190,8892384609550498144393),(1191,1950092726867640342),(1192,229256563826765),(1193,631425893670518145924359168162),(1194,59380406648868),(1195,7674534665130284777605),(1196,4990042280206309504228329669181588),(1197,2548009),(1198,1134993975838171159),(1199,4685864846376070070303),(1200,1085498367650930864),(1201,945894393560854486646461612094),(1202,8633932011592488337553),(1203,186925365567508),(1204,9408893423271118389393),(1205,9298149904583706509340),(1206,180327490830353),(1207,1121530463808970936),(1208,1080995314960629904),(1209,463926293131092036),(1210,1121520016703291573),(1211,9076811514592278274246),(1212,22817841172),(1213,77077654936947802003226772),(1214,2810153),(1215,103915996954748),(1216,1053946228331790493),(1217,1148555360443572383),(1218,314470321470415540720478142508),(1219,186929056743444),(1220,12544925484194662359108),(1221,463921344992690196),(1222,73752444818694071368491141),(1223,1535786853340037188),(1224,1603338098971279413),(1225,169880721063956),(1226,680100174756503572),(1227,881489779466085914585439445060),(1228,8892402629995650343087),(1229,8892384589207250944159),(1230,1085491220154351823),(1231,1013428677844271263),(1232,15348839621928413839447),(1233,1085491219751690447),(1234,1013431976647655581),(1235,1013430327178879133),(1236,3481957),(1237,972878684850667653),(1238,1121528813870317752),(1239,6936804533563037032601),(1240,76473561092628550025388180),(1241,8633923004391958503569),(1242,170428463235091),(1243,130304745865389),(1244,169331569106964),(1245,846777897163235461),(1246,16643981381),(1247,8117382613242311245852),(1248,463926292795129878),(1249,102767845067539694981455992),(1250,9076843046387410083975),(1251,423388948346355732),(1252,1477242804748034056),(1253,8781690634858913120422),(1254,306277763567206420),(1255,1612345298226176038),(1256,131951597060145),(1257,77078097884015242771832994),(1258,1135039057157390385),(1259,8633904985596073623711),(1260,131951597060177),(1261,227056064118871),(1262,123709554417757),(1263,1139539361270186146),(1264,186925365764125),(1265,188571613446152),(1266,77078245480483081605071047),(1267,990891434092298268),(1268,11438129878859730870294),(1269,132503500660909),(1270,139654890127481),(1271,16912449605),(1272,22818234436),(1273,1148557008100319422),(1274,77078171589914098054824056),(1275,1013430876867526809),(1276,140204712845471),(1277,1148552610657870031),(1278,9150589481488032718968),(1279,1333125416105574408),(1280,1144034165945630846),(1281,140200350449823),(1282,6896281739058852409698189125787654),(1283,30528992813381748808515604),(1284,1135043453593198689),(1285,9150598492536652349592),(1286,9408979022454189424813),(1287,1612349146651205719),(1288,186934023405660),(1289,13429788193594314162225),(1290,195720251220004),(1291,463926291520061457),(1292,1396143375564267558),(1293,139653010104420),(1294,119860593524836),(1295,1139542662220849300),(1296,1612345298225864751),(1297,544994935452770340),(1298,27985223772),(1299,8121000028),(1300,9298163434072474353694),(1301,170437120507942),(1302,1603340847884836932),(1303,1603336998922854436),(1304,262471398731795987425350795270),(1305,1139531664151838868),(1306,307042983687456031321362907180),(1307,990891432280555627),(1308,15053020599040051101762),(1309,1148550411634589886),(1310,9371914347487110922366),(1311,13134644785964523036708),(1312,107599010086635118155767844),(1313,23958618180),(1314,139646097719393),(1315,162730271219717),(1316,207262102994966),(1317,98966516703367),(1318,2433145),(1319,162730942308357),(1320,1144011620587798544),(1321,195720251220036),(1322,9408979022452847386812),(1323,981902380337037398),(1324,9335169515514481582200),(1325,77078097884013042943230114),(1326,463926291654377480),(1327,180326685523976),(1328,463926291520061448),(1329,132503903371439),(1330,9334624524976605872215),(1331,196819494412367),(1332,344406634034364812308690808682165185249442),(1333,927837191354343567),(1334,93699942347398218380722214),(1335,2555846082366163931527589801771038),(1336,2941239),(1337,9187325324955051303060),(1338,188023401275414),(1339,1085496165540438178),(1340,27716837426),(1341,1098981675520925859),(1342,77078356138430072796651682),(1343,9261364504478491115668),(1344,9076798001593969721415),(1345,76473561182718684783075493),(1346,1098979476296196124),(1347,9408839397120100843670),(1348,8080520668436440973452),(1349,170430141087763),(1350,1121531563521802421),(1351,136905708208309),(1352,9408965512754818957487),(1353,13503584176538181550119),(1354,140201759989950),(1355,1121530462063755417),(1356,19949194611137382822494212),(1357,6641530510000589447300),(1358,65288783471742805651669136),(1359,9408924973760431661218),(1360,1535760461839351828),(1361,126457663250569),(1362,609136020865042665328319053961),(1363,1540411398306783240),(1364,7969822201690033627269),(1366,10773348927599706152964),(1367,188022797295647),(1368,140200350515359),(1369,7969961814929628668051),(1370,463926293265350743),(1371,6789108968389319204997),(1372,66526762426390),(1373,8633904977898619773073),(1374,8633923005492946550929),(1375,77077655076559389176619165),(1376,1144031963700273247),(1377,56631627120660),(1378,226504764604424),(1379,486444291670442004),(1380,186923755470868),(1382,186923352809492),(1383,138554572218465),(1384,8633923004393233539220),(1385,1396185706828914710),(1386,3088695),(1387,1139534415280079053),(1388,9408852905719624155286),(1389,1085491220154261661),(1390,1396185709312000031),(1391,123709756735643),(1392,2576128491667288936085707345477676),(1393,8634089656273022886021),(1394,262463237744553761983627837444),(1395,9335174032859279843512),(1396,136905774579814),(1397,1008926177124515936),(1398,262470492037476332790507159556),(1399,1121520017173348505),(1400,1148555360108077278),(1401,1148550411030347951),(1402,1139532215585317016),(1403,8633904985596207841437),(1404,1148550411231813822),(1405,549710667369995814319500083332),(1406,579412159819473165674924327045),(1407,30226798337544528532512789),(1408,9076770979996205965462),(1409,131951596871777),(1410,8523368657784919343254),(1411,1013431976446255249),(1412,123709823778911),(1413,170437120507926),(1414,139104060407965),(1415,828761848245551165),(1416,8120926228),(1417,10000212060),(1418,136901949882521),(1419,2924853),(1420,19949194611138482535448580),(1421,1121520012542263444),(1422,119687567288493311217205314),(1423,262470492037444807593115566084),(1424,4501446939737518915604),(1425,6896328782291318115279825889935389),(1426,136905573982361),(1428,22818259036),(1429,139104060448925),(1430,6247296631268610153637934891704340),(1431,1121515064739938452),(1432,138546988916843),(1433,8458547220308001883752797833560092),(1434,562167573797974268195869166629159709089798),(1435,139096341913653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754680,get4 s2754680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc555c5d50fc9 0x1634342476f94ca 0x1c0c3008b2c9597 0x1d40254b278ae2) (w 0x4cc084805d0d62 0xed43a1840d0262 0x1340c3832500a2 0xa5c0e381a5033e)) (q (w 0xa242ea879f0f06 0x198c1b888710486 0x2d423b85f10dce 0x33459380ab0166) (w 0x1dbc5988aaf045a 0xf14183803714ca 0x180444b886b0e2e 0x1be4063865b0c66))) (q (q (w 0x15c455c87030df6 0x1472025c5dd00d2 0x17610981a303e6 0x108c35483090c69) (w 0x190424b437186a6 0x1bb438bc309061a 0x1dbe1a983710b4e 0xc2438b86410b25)) (q (w 0x13fc0ce851c8b27 0xd5c1a781ad065e 0xfd42f484230d16 0xc3457f86ed0b46) (w 0x1b9c35680b30612 0x6b611f83b30e4a 0x168e10b82130c6d 0x299620e84110d09)))) (q (q (q (w 0x18da108c2150421 0x16442f484e500ba 0xbec34286ed0b12 0xc24192832315fe) (w 0x1a8202ec23f02ea 0x125c1504215851a 0xeec0bd8353109e 0x8b453c88a30772)) (q (w 0x66419742a1861a 0x62431b44e59206 0x6b60bd81ac8d43 0xfd4593c2770d15) (w 0x9d42b4877c965b 0x2ccc2618863108a 0x1bb42498aff0f9a 0x144c0d68243165a))) (q (q (w 0x15bc1d98a650bd2 0x180432d86fb00d2 0xacc380867d0e06 0x8b453c83070dfe) (w 0x198c39285710df2 0x6b6059830d0612 0x6240e382770c6d 0x6840d282430dda)) (q (w 0x24b4192805d092e 0xc3415081ad076a 0x225c38186010c66 0x29e437f82b30df6) (w 0x17c42b886f9045a 0x17e439286df0bee 0x17606a80cd00d2 0x6b605a81791145))))) (q (q (q (q (w 0x1a2c1a7827909c9 0x1ab41d983f50846 0x7bc0d142758166 0x164408781891206) (w 0xed419282fb066e 0xc24116817504ea 0x71c19281a484eb 0x9dc5968297076a)) (q (w 0x2cc11682750486 0x16243cc83b4838f 0x2bfc37681c714ca 0xc24331822d14f2) (w 0x18040d6805c838f 0xb5202ec5710e06 0x20d4417879308ca 0x9d601f883b0f6a))) (q (q (w 0xed4191851d0bd1 0x6ac0e784ff1462 0x225c0bf8aad034e 0x15c437f82b30df6) (w 0x18a42fc87250dce 0x35406685f70612 0x29e451841a7861a 0x67c1928259076a)) (q (w 0x22e43ee41ab834a 0x164419b42778eba 0xed411982fb0dda 0x84c13b8a310c6e) (w 0x1c942f880d30bd2 0xc342fb84970bf2 0xc240d381ab041e 0x12c02e84d301c6)))) (q (q (q (w 0x1bec44b886b078a 0x33406a87030c66 0x1a455c85710df2 0x84c10b85e88427) (w 0x1c0c31981a70356 0x134c07186fb112e 0x17e4392804b00ba 0x2ae4066806901aa)) (q (w 0x1be443583c50612 0x162459141a78ae2 0x1f7c12c8a790dda 0x69c21083b5064a) (w 0x225c3818633092e 0x17426980e30df6 0x3342fb86290096 0xc3455c80d500d2))) (q (q (w 0x15c437c886b078a 0x24b45298a30834f 0x1a418481a705fe 0x1b1c44b80d5019a) (w 0x17426980e30df6 0x15c437c886b078a 0x20aa0d3c04b1572 0x6ae41687d71116)) (q (w 0x974109c2790dd9 0x1f5c42b882a842f 0x99c07a42778eae 0xfd651b87dc85ab) (w 0x22e43f3808d0f11 0x2c406984d504ee 0x1c0c3198a4f041e 0x69c01083b5081a)))))) (q (q (q (q (q (w 0x21ac1e2805d09a6 0x225c0258ab90df2 0x18f2046c5710df6 0x1bb4347858b0732) (w 0x10442cf83370c72 0xe341a7808d14ca 0x19f40348309065e 0x841da8a4f0e02)) (q (w 0x63c0c486fb112e 0x6c0d0825914f2 0x69c00f87030c66 0x21ac1e2805d09a6) (w 0x15c437c8ab90096 0x9de14c8606811b 0xd4436f83f70cce 0x146c0e484e3146a))) (q (q (w 0x185c309878a8533 0xa6436884cf0b56 0x7241da8309065e 0x1cf43218a2f0a72) (w 0x96c12c8a79011a 0x2c40d083b50312 0x6c010801f149e 0xf1402e84d3034e)) (q (w 0x225c363886b0cfa 0x1be438080d30c66 0x15c455c87030df6 0x213a02ec04b00d2) (w 0x1a411680cd14f2 0x1a82046c2fb006e 0x8fc2f886ed0b22 0x103c1dc809715fe)))) (q (q (q (w 0x6940ba808d066a 0x1a418083250346 0x1bec44b87030c66 0x21ac55c83c5006e) (w 0x28e2046c5710df2 0xed41dd84771062 0x1bec44b8069011a 0xf141848ab9006e)) (q (w 0x2362b886f910d6 0x8c42c9883f0489 0x29e2058c717109e 0x2c41dd41a7845a) (w 0x103c20a8a3908ee 0x164410842998612 0x8b406986ed02ba 0x17bc2f884810c42))) (q (q (w 0x2bfc19182fb109e 0xee41da8097016a 0x1a404681a70532 0x1c0435c87030c02) (w 0xdc37d88971216 0x1be44358ab9078a 0x12c02e85e30ae2 0x57645787d8811b)) (q (w 0x24fc07c82670fb1 0x15bc1f480c70156 0x2ae423d804b0782 0x178c02e808d09a6) (w 0x198c14b404b80ba 0x744118822f0be2 0x91c1258417060a 0x1a41dc83bb0dea))))) (q (q (q (q (w 0x138a046c17b1216 0x245437b81d10bce 0x11dc36f84150766 0x2ae401b808d00d2) (w 0x225c37c886b078a 0x1bec36387030c02 0xb4c46c408d8ae2 0x174046892c834f)) (q (w 0x12c2b886fb112e 0x9da046c05d0bc6 0x199c069825b0136 0x28d436d86df0c1e) (w 0x179c0e481ed1426 0x190c0d0853d0a72 0x6c00f81b50e7a 0x103c20a841901c6))) (q (q (w 0x234269804b00ba 0x1b1c38186331572 0x2362b886f90df6 0x1f6c3f081a70f11) (w 0x69e133824c81c7 0x1bec44b808d1259 0x1742f185710096 0x17618780b08097)) (q (w 0x23617d830f109d 0xcdc1e480d108ed 0x112405782fb011a 0xcc32740b1889a) (w 0xd401881a08067 0x68a019c0330792 0x3342f540d1809a 0x108c1b886a90792)))) (q (q (q (w 0x33404e41b586a6 0xdd425584968393 0xa8419b81890dda 0x17e4438810f0d12) (w 0x48c0e480030bee 0x237432d87010516 0x1cc437c8a79035a 0xd4c1168245159a)) (q (w 0x1bec44b83b90776 0x1c0c30088a302ea 0x3341e441238ae2 0x110458e85f100ba) (w 0x2b341a98123036a 0x1bec44b83b90776 0x1c0c30081ad10d6 0x8b439886f914f2))) (q (q (w 0x7d427e405d8ae2 0x125c0c7855b0956 0xcc41fc86ed15fe 0x48e373822d11ba) (w 0xbd437682790d15 0x8b446e89030956 0x90c59386ec83db 0x7b40c7819905ea)) (q (w 0xdbc1b58375065a 0x7b6359822d08a6 0xaf427985cf1075 0x125c0c7855b0956) (w 0x7b41fc86ed15fe 0x17dc23b88dd0872 0x8b453c80b1015e 0x171425541f590d6))))))) (q (q (q (q (q (q (w 0x1e62117c18f0ab6 0x29e40fa84470896 0x7d60348477045a 0x7b406981c70791) (w 0x2bc2f8847710d6 0x63c2e18516838f 0xc9a0f6c26104be 0xd3c0e381ed0786)) (q (w 0x7d41da83f30846 0x1bec44b86330cb6 0x2cc37c87010cfa 0x12c02e84770d5a) (w 0x1cc43818601035a 0x71e0348571045a 0x2c7451c82fb0769 0x11dc2f881c7087e))) (q (q (w 0x12c034805d015e 0x18040d686fb112e 0x1cc437c8a790e06 0x208202ec571045a) (w 0x15a42d98779085e 0x71e2ca85cd0a82 0x24b451783f30845 0x11dc35680b302f6)) (q (w 0x28e418141f580d2 0x17c40fa843f163a 0x5ec45180af08ee 0x6b453c873100ba) (w 0x1be40258069045a 0x1b1c44b87030c02 0x12aa02ec5710df6 0x32c0c58453130a)))) (q (q (q (w 0x185c2fc859f0d5e 0x62e19b86850c72 0xbd425581990659 0x1c0433e86f911ba) (w 0xc3c027832a83eb 0xdd42fc81f48463 0xf240c580cd06d6 0xa342d3876f0dda)) (q (w 0x91420b841d02ea 0xee41dd88a3159a 0x225c4f088dd10d6 0x1c0c30081ad0df6) (w 0x8b439886f914f2 0x63c255418b8ae2 0xdbc1b5832683eb 0x19f41d98a6504b7))) (q (q (w 0x17c437c8a790e02 0x8b4398818b015e 0x1c0c30081ad00d2 0x178409142778ae2) (w 0x6b405785f70cb6 0x11dc2ea87030c02 0x1be411687310316 0x178c22941238ae2)) (q (w 0x26043a542798d66 0x17443dc88410e76 0xfc2e685690ef2 0x29444c082e88533) (w 0x178414c87cf0f0a 0x7dc0f582bd007e 0x5d40ce8199021e 0x196c21c80690486))))) (q (q (q (q (w 0xdd41bb822d0c02 0x240c0f7819e821f 0x904147863b0312 0x1bb42c2858b021e) (w 0xcb40fa805105ea 0xdbc1b583750792 0xed4058812304f2 0x11dc2fb85d504ee)) (q (w 0x12c034818b015e 0x237443586330cb6 0x1744f087010cfa 0x18040d686fb112e) (w 0x1cc437c8a790e06 0x240a058c571045a 0x18ec0c4890903de 0x2bc146828f0bee))) (q (q (w 0x2c40bd88a30486 0x8b40d68a790e62 0x196c319860100ba 0x1a42b887030df2) (w 0x404065809c80bb 0x2c60e781a4813b 0xdac1e480310659 0xd41e4403186de)) (q (w 0x32e187804f0fbe 0x401886410c52 0x11242268aed0003 0x4060568a308063) (w 0x19f401882350139 0x1c6427981f4813b 0xb4c2b485cf0fb6 0x1bb2087c5951306)))) (q (q (q (w 0x97c38b81238b86 0x17e406682350792 0x43c3f3844b066e 0xc040da809d0f12) (w 0x1a43eb87dd0002 0x1c0c319865b0872 0x19f437c88dd10d6 0xeec1a98acd0e02)) (q (w 0x15c437d88970772 0x1314180809c8317 0x18cc227844d07ea 0x1c0437c886b0e06) (w 0xeec1a9840d159a 0x15c437d88970772 0x67606689b4813b 0x6720d6c88b1075))) (q (q (w 0x17e2091c2350246 0x6d624b81230602 0x17e4011801d0341 0x63c0da401d9516) (w 0x8e3208337003a 0x112c43580690002 0x215c13388ba836b 0x29e411582ab115e)) (q (w 0x15840d681b50eba 0x1c0c319865b0316 0x2b34380867d0df2 0xee41dd8353081a) (w 0xfc2b886fb112e 0xb9c0fe897e8317 0x22e413382d3116e 0x29bc1b783c9018e)))))) (q (q (q (q (q (w 0x214437c886b10c6 0x8a0d6c82b0f3e 0x1d9400081ad0896 0x2740c588510fca) (w 0xee41dd8acd06a6 0x1c0c319865b00d2 0x1be443586fb112e 0x8e2b887010cfa)) (q (w 0x4ea04ec01b065d 0xb9a0c5c7670f9e 0x6d601f826712f6 0x24fc155826714f6) (w 0x113c3ec818b0ac2 0x6d20f7c0230156 0x7bc41c41f78556 0x189406585ee83df))) (q (q (w 0x14f451585ce8197 0x63c0fa84a909e6 0x1d5c1f480f68483 0x9e6285857e84ef) (w 0xa663ad87b903ed 0x147213ac275103d 0x70c13a85a30162 0x8cc0c48a930c6e)) (q (w 0xbd431186ed0fbe 0xc942fc85f10bd6 0xcd41fc830f0646 0x32c35786e108a6) (w 0x1f6a058c86b00d2 0x1ffc0e385690556 0x62e0c587e6838f 0x2b40ce82bd038d)))) (q (q (q (w 0x62c01084390162 0x21ac1e18a750156 0x23d428082788163 0x10ac07182990ad2) (w 0x49a071c59502ba 0x67c0bf81cd0396 0x9dc0af80e30b46 0x9643ef804d00a2)) (q (w 0xfe41fd86ed0466 0x188c229833507e2 0x17ac31086af05ea 0x1f0406585f90be2) (w 0x904063809701aa 0x1a41e080b10792 0xecc46e886b0872 0x2c6055818b0042))) (q (q (w 0x11f2065c10f0f11 0x1094215834b03ee 0x13413b80cb1116 0xdbc1e480c7154e) (w 0xf040c580b106ce 0x2ac46e886b0872 0x38e01f88668163 0xb2a087c03f0381)) (q (w 0xfc4954127807e 0x5fe01f84f082bf 0x241a0e0c03f0549 0xfc4c041c7807e) (w 0x7de01f899a839b 0x26ca13ac03f117d 0xfc4eb4279807e 0xa8601f89de8533))))) (q (q (q (q (w 0x2592152c03f11f5 0xfc00542cb807e 0xc0e01f88068017 0x1fea182c03f12d1) (w 0xfc4054323807e 0x4601f80108663 0x1c3200ac03f0029 0xfc5344351807e)) (q (w 0xdc601f89d286a7 0x25ea1bac03f14b5 0xfc4a64377807e 0xfee01f895287ef) (w 0x832172c03f05c9 0xfc53b420d807e 0x112601f87aa8847 0x2a7a229c03f14f9))) (q (q (w 0xfc56844a9807e 0x133e01f8aba8957 0x2af2269c03f157d 0xfc57144e5807e) (w 0x4be01f812e89e3 0x2bf227ec03f15ed 0xfc3db44ff807e 0x1ef409d875c807f)) (q (w 0x125c17d86408277 0x1f6409d808d0246 0x1c0c32d86f900d2 0x2c422584470156) (w 0x1bfc159802303de 0x18cc30c87010cfa 0x15c437c87030cb6 0x10340ae45178ade)))) (q (q (q (w 0x62c0588595076a 0x1864319865b0ade 0x1be437d88970e06 0x1bfc15987010cfa) (w 0x8c05581ef0ae2 0x2c6025805d0b42 0x1f0404ec34f0139 0x1a43ee8a31098a)) (q (w 0x57606a80970b42 0x28c4262834f064d 0x25c06a815d0276 0x1be443580690792) (w 0x8c05587010cfa 0x2c4225844700ba 0x1bec44b83b50096 0x1bb20aec5a10ae2))) (q (q (w 0x27454c418b8466 0x1a41188101098a 0x111c380867d013b 0x225c1da80b10896) (w 0x2ac09d85710df6 0x12c02e85a10046 0x66c0cc81d28567 0x199c31e8295065e)) (q (w 0xb041ac8357069e 0x67426281ed0312 0xacc05680991516 0x1bfc37c80690276) (w 0x1c0433e87030cb6 0x111c02e80230156 0x225c1da80b10896 0xf0c2d085710df6)))))))) (q (q (q (q (q (q (q (w 0x6720aec04b02ba 0x5743ee809d0b82 0x225c381865b076a 0x15c4380867d0df6) (w 0x111c2d0805d0046 0x57602580b10896 0x66e055813b0f31 0x1a401080970bf2)) (q (w 0x145c1e480d50fb2 0x15c437c886b02ba 0x111c2d0805d0046 0x25e02580b10896) (w 0x2c422584470335 0x1be443588d7003a 0x25c0c7865b00d2 0x18cc025805d0046))) (q (q (w 0x5762d085710e06 0x740ae87dd0f31 0x111c02e863300d2 0x196c02580b10896) (w 0x25c0c788d70e06 0x5762b886f910d6 0x2a64080813b0fb9 0x235c0ae83b5148e)) (q (w 0x112c04b818f1516 0x12c01180ab0162 0x18cc32d806900ba 0x21ac37d88970e06) (w 0x25e2d085710df2 0x2c7a058c233042d 0x12c04b843b087e 0xf2209dc0690042)))) (q (q (q (w 0x1a409d80d5011a 0x10ec2b886f910d6 0x4ee418804b012e 0x1e243f385fd0fb5) (w 0x1c5c109859282bb 0x6741e48a7905f6 0x1a409d80cd0132 0x1be443587030cb6)) (q (w 0x10ec22085a10ae2 0x1fe209dc04b012e 0x291c05b419b8b42 0x66c0ae41d39516) (w 0x18240e9819b831e 0x106420a83f50c6a 0x17409d83b5081a 0x18cc32d843900d2))) (q (q (w 0x15c437d88970e06 0x110421f84430b42 0x4ee02580970876 0x451c819b0039) (w 0x103420c841507ea 0x17409d83b90776 0x18cc32d843900d2 0x21ac37d88970e06)) (q (w 0x15c4380867d0df2 0x110421f84430b42 0x7602580970876 0x20e204bc233107d) (w 0x1cba09dc01d0bc6 0xc3c1e4419b915a 0x15c437c886b01aa 0x1c9c1f6888883db))))) (q (q (q (q (w 0x9dc16a82138ec2 0x28ea10bc56f0782 0x1f6c3f0829585a6 0x85c159c7890fce) (w 0x1f7c02680510bc2 0x10e402e80c704b2 0x12c2b887030c66 0x16b40e789fe842f)) (q (w 0x1f7c0c4863b0526 0x8cc10b83c9064a 0xcdc31183f90dda 0x17ac2fb85d505ea) (w 0x1c3c02581ed0bf2 0x18cc37c886b0df6 0x1a402e85710e06 0x84c16a82b2839f))) (q (q (w 0x13402885e104ee 0x112c1e480c7154e 0xf0405681cf06de 0x12c21c805d0ade) (w 0x1be4435813b0156 0xecc2b887010cfa 0x178427041cf8042 0xb240d482730b5a)) (q (w 0xbd42cf866b0dba 0x175453783f90dda 0x264545819d0312 0xf241b781ed1532) (w 0x17402581cf0f82 0x1c0c32d813b00d2 0x1be443586fb0e1e 0x6a601083b30ae2)))) (q (q (q (w 0x16b440482890369 0xcd43ae87dd1662 0x131c3de84cd0666 0x7402e804b0352) (w 0x1bec387813b0156 0x25fa0d4c3b30ae2 0xb4c2e782e70a1a 0x17e42cf8122839f)) (q (w 0x112c00083370d0a 0x99c0e78863088e 0x1f943b288450f3e 0x1a402e81a910a2) (w 0x196c00e804b0872 0x1be443587030c66 0x842b887010cfa 0x7fc0e3400185f6))) (q (q (w 0x48e13381b505d6 0x173c4f485690eb6 0x7b615482e68353 0x6a43b3878504ce) (w 0xaf43ec81a98f6a 0x2b404c819d0dda 0x1a43968031092e 0x18cc32d80ab0872)) (q (w 0x84380867d0e06 0x34c025805d089e 0x15c437c886b0002 0x73a000c83105f6) (w 0x21143cf886304ce 0x107c20e84d50fca 0xfcc21c806914de 0x842ea88388043)))))) (q (q (q (q (q (w 0x4ec00e805d0096 0x1bec44b8001076a 0x419340218ae2 0xdbc380867d06d6) (w 0x862b8804b0042 0x67437682bd0351 0x62a04cc0ab0132 0xe6419740ad8b16)) (q (w 0x1f6200dc01b149e 0x18ec00d80b70132 0x1a340e98189015a 0x1cb431a860b0b3e) (w 0x7bc210841d14ca 0x84069844f089a 0x4ec21c806900ba 0x1be438186330cb6))) (q (q (w 0xed41f987010cfa 0x15c437d88970002 0x67a000c8310096 0x10e4120401b841e) (w 0x1be446e804b061a 0x15c4381865b0002 0x2660638a748043 0x843b387e705aa)) (q (w 0x188c2ea87df009a 0x2a2c46b8a470bd6 0x2ac034805d031e 0x1c0c319865b0002) (w 0x862b886f910d6 0x1f7c026809901e9 0x291c46b85eb0c46 0x196c319886b1516)))) (q (q (q (w 0x99c2b887030df2 0x843f28765031e 0x1a402e80ab0002 0x4dc0ce4001803a) (w 0x279a00ec2350392 0x225c1dc840d12ce 0x1d6400085710df6 0x26600586ee8043)) (q (w 0xe8c03a810d0212 0x31c39788b7029e 0x2a9c16983c900a2 0x29bc3c4836706de) (w 0x21ac025843900d2 0x15c4380867d0df2 0x1743f387dd0fae 0x4dc00e8030826f))) (q (q (w 0x1f743b6848d0602 0x103420e80210fae 0xee41dd8acd12ce 0x18cc44b886b0cfa) (w 0x1bec37c87010cb6 0x1742f185710e06 0x4025843900d2 0x225c23f83b8803b)) (q (w 0x7401185710df6 0x76000805d0096 0x7422080230baa 0x602e804b0002) (w 0x1d5c3eb87eb0ee9 0x77c255812c803b 0x8605f82a9049a 0x29ba011ca270001))))) (q (q (q (q (w 0xc61e58617057e 0xbfc0188177147d 0x6741e4818906de 0x196c03480cd1516) (w 0x1bec4a886c70e06 0x42b886f910d6 0x4de02583f3082e 0x127a09dc2ff0001)) (q (w 0x4ec01186c70b52 0x62e00085710df6 0x2dc1e4863f0c11 0xeec0c5801f0f82) (w 0x8c1f981370276 0x225c034805d0096 0x1be443586fb12a2 0x24b200fc0010ae2))) (q (q (w 0x1bec44b801f0842 0x2c3a00fc0010ae2 0x10844b385ad0156 0x99c0b980210ef6) (w 0x13343ae87dd142a 0x225c02e801f098e 0x15c437d870f0d8e 0x5743f2401f8002)) (q (w 0x2c440a852c8043 0x237424a8107031e 0x2de53d83028163 0x2b8209bc2ab0ac2) (w 0x8cc1318177058a 0x354398818d0066 0x2c44df80208277 0x110420c8a390cd6)))) (q (q (q (w 0x1a402e8443087e 0x8c206801f0872 0x1c0c32d86f90096 0xeea010c0010ae2) (w 0xf244f7830f0202 0x1aac0d680d3089a 0x1a44df8267083e 0x1bec44b804b07e6)) (q (w 0x24fc2b886f910d6 0x7c011840d0042 0xac40b340b180ba 0x66c05581010eda) (w 0x8c40398987089a 0x12341c680cb1262 0x1a405887e50fce 0x1bec44b804b0872))) (q (q (w 0x1c0433e86f911ba 0x103401081ab0ae2 0x2c602e801f0046 0x20cc1dd813b0201) (w 0x1d943f58783083e 0x8c206801f00d2 0x225c38186330cb6 0x15c437c886b0df6)) (q (w 0x12c058844b0002 0x8ac0b9824e8197 0x1c0c31987310066 0x25e209dc6f910d6) (w 0x74133813b0202 0x1034034805d0eae 0x15c437d88970046 0x2c422580210002))))))) (q (q (q (q (q (q (w 0x32c2b082ab0096 0x1aac1338a0a803b 0x15bc1e080cb003a 0x12c011840d0872) (w 0x13140cc8a2e803b 0x261c04e81011516 0xe344988231065e 0x17400e87d7091a)) (q (w 0x103400f843900d2 0x1c0c32d802307e6 0x19f437d86c7112e 0x8400085710e02) (w 0x602580b10896 0x1b0a00ec0150d61 0x8600580150022 0x1d743de82670605))) (q (q (w 0x4428805d0fba 0xa9c0714001803e 0x8e0088098803f 0x14ec0a9404b802a) (w 0x227a02ec0dd00fa 0x4400e407d8a82 0x5ac129401d8016 0x125424e409d82de)) (q (w 0x1d1c059874e8163 0x40627985ce8197 0x172209dc4d9093d 0x4400b415d8706) (w 0x26c20c5c00b002a 0x2c7a0ccc5610556 0xbd43e2419b8602 0x6a605580f4833b)))) (q (q (q (w 0x2b920d5c39b0919 0x6720d6c0af016a 0xc0417f819b0bf2 0x29d444989ce833b) (w 0x73e10581508393 0x74e3ec8693130d 0x1c1a0efc5050969 0xe8c38341ef884e)) (q (w 0x110c1e3420b873a 0xe9c248421381a6 0x8ae2318706842f 0x26ba120c4630355) (w 0x17c458e4259856e 0x265c466898884e7 0x248c277865c84ef 0xace521849c8527))) (q (q (w 0x52164c65b1615 0xed216ac427085a 0xb4c4864325931e 0x7660ec83b48667) (w 0x1c1a0f9c1f309f5 0x1c844b14335821a 0xf1435189050daa 0xc4e189844b09ee)) (q (w 0xd3e285856911e9 0x1c1a0f7c42d03dd 0x21721acc45708c2 0x12621b5c8270fda) (w 0x175c41343838b52 0xbfc19243999056 0x109c16a8022864b 0x1094215804a8047))))) (q (q (q (q (w 0x1a7c44b828285ab 0x125417f8a751382 0xeec11f849c8507 0xece44b86c70d02) (w 0xed21e1c0ab158d 0x15a40e743cb9472 0xfce1d08490839f 0x166c56f81cf1305)) (q (w 0x123c1ad8a950e0e 0xb4c23285cf0916 0xfd6216847c839f 0x2321fcc04d0351) (w 0x1c2c1e34415881e 0x113619a814e8877 0x926467853d0491 0x11fe212842b0e0d))) (q (q (w 0x9261dd88c70491 0x6560ca83151281 0x6ba18ac4771471 0xc3c19341af8396) (w 0x12761f3848e892f 0x225c33d84971409 0x125e17f869f0d46 0xc0417f85f905e9)) (q (w 0x762255c9cd1642 0x1a7c2c288970d8e 0x125417f8a750506 0xecc2c281d88507) (w 0x1e120ecc8970d8e 0x13cc47a43b38166 0x1b4c1e28a0f0872 0x125417f81d90d3e)))) (q (q (q (w 0x131618685630aba 0x31c33b887701e9 0x125417f828303b2 0x49c17341d9861a) (w 0x135646e83548507 0x5ec16e82470c8a 0x5e443844e1845a 0x146e49383c68a2f)) (q (w 0xaf40d1895b0ab5 0x65606a81948a3b 0x1b540fa85bf0ab5 0x23f435386a30cb6) (w 0xcc454d452d861a 0xabc14f82b10532 0x237411783c48a77 0x1d32117c86f10d6))) (q (q (w 0xc8c44c87b107ce 0xb9c2d981fb0a96 0xee4144840d05da 0x68a2c2c55d048a) (w 0x2c6c02687750fea 0x6a605980ab0352 0xb9c2c4c1fb0645 0x1d1c158842f02be)) (q (w 0x6a43a687570e92 0x191434885850166 0x257c063822f0c56 0xc34296818f1282) (w 0x2a6a0d4c22d0aba 0x174429d87a304f2 0x159407d89ab0f72 0x21cc1f38b1b0a96)))))) (q (q (q (q (q (w 0x232a296c0c70aba 0xee229dc17b05fe 0x21ac46883c713ba 0xb9a2c5c6450c9a) (w 0x1614144869b0592 0xf9c296858b048a 0x207c3ac822d047a 0x1e8a164c22d0a76)) (q (w 0x15943bc852d8562 0x16162ae88730a96 0x97c0d280c707f1 0xed434d865b0c66) (w 0xb9c107840d057a 0xac447484bd02ce 0x1dd449d817b05fe 0x15742c28821103e))) (q (q (w 0xfe605980ab045a 0xac4217896f02cd 0xfe43ab80cb0eb6 0x8f42ae82c90156) (w 0x21ac04688fc8593 0x273425586450b1a 0x10541dd43f9848a 0x21ac46888fd0772)) (q (w 0x145a20ac6450c9a 0x1a6c348865b012e 0x14fc48283c4812f 0xa5c207858f011a) (w 0x25c48583b90776 0x17e42f582f50cc2 0x105412381cb02f2 0x110406680d507f2)))) (q (q (q (w 0x91a04bc22d0a76 0x1a9c3008245035e 0xf1c20c82c1058a 0x8b404b89c70876) (w 0x2cd41e540978882 0x19ec46888fd154e 0x1914325864d10d6 0xcba0d7c477045a)) (q (w 0x163459a83370722 0x1bb433d88fd154e 0x8b4348869710d6 0x177c0f9433788ee) (w 0x1c6c2c6825d0b8e 0xed40ce819b0ca6 0xf120cec6e71472 0x674184838f13c6))) (q (q (w 0x13419b82e7057a 0x2ac220822d01ea 0x35423b80c7015e 0xbd43bb82b10eb2) (w 0x1a406a84770166 0x19f45538a04833b 0x18ac318889710d6 0xbb410781a50c5a)) (q (w 0x1340d782430512 0x5ec055822d01ea 0x15942be41af85fe 0xbd61f5875b03e7) (w 0x31c06a81af0339 0x157423d82f500d2 0x145c441419d8782 0x63432d860105ce))))) (q (q (q (q (w 0x146c15e82c10d4e 0x2bc0ce843b078e 0x16841648441012e 0x25e0d4822d00d2) (w 0x676176820f0349 0xfac2bc84bd1235 0x6a62b283c108f6 0x1cac28785770969)) (q (w 0xd94087847d1232 0x4cc2a885970b32 0x2cac21787a303ce 0x32c15881a90eae) (w 0x1d3411e855d0156 0x25c136875b0aca 0x63418789408353 0x61c1838940835f))) (q (q (w 0x1d62164c4b50966 0x8b40d482f58a76 0x1d620d4c09704da 0xc3411786c50f7e) (w 0x25e04b826d0352 0xb0434f86611665 0x6bc21d83c70bd6 0x2bc05a80b3045a)) (q (w 0x2b0a0d4c2ff02f6 0x1444e4430f82f6 0xf2e1ca8072866f 0x13521fcc4bd105d) (w 0x126c36786c50c66 0x1056116849502f6 0xb4c21c87510e91 0x16542e588f5057a)))) (q (q (q (w 0x147c28584be8937 0x2bd41f585790936 0xac444e88870f46 0x8f42ae83c10196) (w 0x221a24dc5630b2a 0x8b417a44ab8562 0xbd604b87670936 0xf1a1b8c52706e1)) (q (w 0x17c426d80c7163a 0x134027849f01ea 0x1a5c38884971352 0x2174496817b0726) (w 0x125e25e883b0c06 0x125c42381d91075 0x10a42188a0106ce 0xb9c0fd8323081a))) (q (q (w 0x1e1441682b111d2 0x2bc05a80ab0f9e 0x21cc2ae857b0166 0x50c48a41d984da) (w 0x227444384d7081a 0x14342e5414385fe 0x1dac191c2a101c6 0x165415782b10ef2)) (q (w 0x23a40ed8292892f 0x9b40a183f90eee 0x15ec24b855d113a 0x23a224bc26d0aba) (w 0x227425f87770a56 0x126e136855d0af6 0x131424d82b10eed 0x2cc0ec84970942))))))))) (q (q (q (q (q (q (q (q (w 0x49c06987a083b3 0x16c40ed82e71282 0xac4474822d031e 0x2ba43e78785061a) (w 0x2cc0ec854b0ac6 0x1bd20ecc26d0aba 0x147c13f449b89ae 0x10d41a183fd0b92)) (q (w 0x157444e8923110e 0x14f429d44c58b2a 0x180c0bd84d5919e 0xc3c41d44db9076) (w 0x50c43e87928a1f 0x1a6c15e82d30cb6 0x10341fe83b90b9a 0x15744918887086a))) (q (q (w 0x5ec12444358b2a 0x1ed4191424985fe 0x9241578595105e 0x125c08e84350512) (w 0x12fa191c26d10e6 0x227426288e90a56 0x9b4439855d0af6 0x1ed407182e4886b)) (q (w 0x15742bd8249097e 0x10d4157828904da 0x76426d83230942 0x158c2878ae885cb) (w 0x1a417a81d905ca 0xe1c3ff4097812e 0x13ba0ecc5950b96 0x24dc3a742e5936e)))) (q (q (q (w 0x25143eb42f58e9a 0x9345418a72870f 0x9b42ae83870332 0x9de17f82768333) (w 0xe1e25e83f90fb6 0x1b1c33d86d506b9 0xd7624a869f0d46 0x1f5c3ec893111fa)) (q (w 0x2741814497861a 0x15ec0cc8387092e 0x27613688730aba 0x2743f382771075) (w 0x12f43f0409d84da 0x1f5c24b85df0fb6 0xe1e15581998fce 0x15742bd8873013a))) (q (q (w 0x24c44b9409d84da 0x31c58d44c58fb2 0x1f6c20684c489df 0x9b42ae807d0b66) (w 0x1f604e85650a96 0x1f6424b84ef0391 0xaac3f387db031e 0xbd404e856500fa)) (q (w 0x9a43a6830280fb 0x2dc0cc409d8e9e 0xe1c2ae857b0aba 0x9b42ae857b10e6) (w 0x24c44b987da8333 0x88417ac7d90393 0x9b42ae85b3081a 0x8860cc85650a96))))) (q (q (q (q (w 0xaac3ed818f03a5 0x2740cc85650442 0x1f604b807d0156 0x10d41e689b70525) (w 0x9b42b1855d113a 0x172c0ff82ea813b 0xa840e9c0e30333 0x27415782ab0f4a)) (q (w 0x16542b1893f04da 0x25c2d0807d0b76 0x25e06683c680fb 0x7fe05988c91215) (w 0x1352110c5830409 0x66a149c17b05fe 0xb1c21d419b85e2 0x1b1c24d42f1889e))) (q (q (w 0x1a9c34f85b50c02 0xe1e4e383c7081a 0x20f42ef84bd1091 0xf1c35186d5094a) (w 0x10d626584c90882 0x227417381db01c5 0xc8a24bc2b111d2 0x125c3bd80b31316)) (q (w 0x1f42ae87bd04da 0x1f74155809c8647 0x1dec20c8323013b 0x15ec21a8855092e) (w 0x1f43de855d04da 0x692191c07d0eba 0x1c6c3198681047e 0xaf402685c70e46)))) (q (q (q (w 0x23a417380f5041e 0x2ac059877b0562 0x8fe26584c9099a 0x10d641882ff158d) (w 0x132c263826d047e 0x31c03e875d0882 0xbfc1e1423f8646 0x132c263883104ee)) (q (w 0x9de3ee82690556 0x10d211fc07d047e 0x9b424b877b0166 0x132c3de84c70aba) (w 0x21543ae809d00fa 0x21fa04ec07d047e 0x208c3ae823f87ce 0x129204ec07d013a))) (q (q (w 0x132426680a10da6 0x157405b43238996 0x9da05bc2ab04d2 0x2742b2883d0646) (w 0x13a4071407d80fa 0x16c429182c8813b 0x18ec32385990926 0xba42fb82430846)) (q (w 0x2d405786010d8e 0xaf416082c5031a 0x146c1c386a70d3e 0x8b422083c70876) (w 0x27444e427782f6 0x21b41e2409d91b2 0x140c25943238656 0x10a415987070926)))))) (q (q (q (q (q (w 0xc1c18483531472 0x3dc23b804d0646 0x9dc1f480c701aa 0x5ec1e0847b0882) (w 0x218446280ab05fe 0x2cc3c082b1013a 0x1f1c13387e30526 0xe040d5409d8002)) (q (w 0x16cc1a985970e0e 0x231404e8829085e 0xa4c05987810562 0x99c3f187c700d2) (w 0x30a04ec0010ec6 0x10a421d8b0d057a 0x140c43087070882 0x231415882c90a02))) (q (q (w 0xba436584228187 0xcac4808a0484ef 0x81418f830706ce 0x35407b804d138a) (w 0x11ec06183e9018e 0x2ac17f822d0782 0x1f8c14980b30f02 0x2c22061c00104ce)) (q (w 0xace16483c70a42 0x34c3ce82410669 0x2454362886b0566 0x10bc595813109ae) (w 0xac446280c31052 0xbfc05580b30f02 0x1a404e85450526 0x1d8c13387e3045a)))) (q (q (q (w 0x284c48a409d8002 0xe4431989a9034a 0x2814388869b0d2e 0x1b7c19183091472) (w 0x35407b8477009a 0x11041f481a9018e 0xbfc0bd83c108f6 0x1e72061c2930156)) (q (w 0x49c0d4c4390ea2 0x14a4174848d057a 0x10bc595852b09d2 0x6a2120c2b10f8e) (w 0x236457882bd05a6 0x20a406188610b2a 0xa4c05987810482 0x1a42d08513013a))) (q (q (w 0x43b182670fc6 0x31c164409d80fa 0x1c1c026850b01ee 0x10a421885450e22) (w 0x21840b38143081a 0xa4c1c985df0156 0x7fc3c082b107d2 0x5ec11683c108f6)) (q (w 0x442c82670fc6 0x2cc50f87808353 0x6a441482930156 0x43b182670fc6) (w 0x9062ef88588353 0x23d415e84390875 0x177c430850b03b2 0x10a421887071086))))) (q (q (q (q (w 0x5ec11681ff0f02 0x6a2159c00100fa 0x4421809d0986 0x34c178409d80fa) (w 0x404e88368353 0x177c061409d80fa 0x15a443080690b42 0x99c3f18843013a)) (q (w 0x30e03e80010ec6 0xa4c059852d0f01 0x152c2a080c31052 0x1d8c13387e3013a) (w 0x441b807d0002 0x7dc120409d80fa 0xac43e381a90f3a 0x5ec11681ff0f02))) (q (q (w 0x34c15940c380fa 0x21640ed879d161a 0x12a42b480e305a6 0x23a417380c310c2) (w 0x8b40ff87810562 0x1f400088430f8e 0x1f8a061c09d02f6 0x43e380c30606)) (q (w 0x108a061c09d00fa 0xb9c0b381310502 0x1e0415888e9085e 0x1f8c14980ab0166) (w 0x1f1c06188290606 0x27604e807d0002 0x20da061c22d0351 0x27603e8001013a)))) (q (q (q (w 0x14c20edc045096d 0x11dc33941ff89e6 0xa0628688908483 0x6f4159c42305d9) (w 0x442642c98ac2 0xd5204ec09d00fa 0x5ec32b862f0daa 0x16c02c42f1845a)) (q (w 0x1efc41b40598252 0x16e186822f0d8a 0x2682094c05114b9 0x12543df81430d8e) (w 0x27402d8861106e 0x10344b9405b80fa 0x99c41b82ff005a 0x1d8c04e805b0fc6))) (q (q (w 0x92441b402d80fa 0xaac3c087e30166 0x1f401682890562 0x8f4137402d8002) (w 0xabc071828080b7 0x2843ee407d8542 0x2861498836813b 0x25520a1c4e9021d)) (q (w 0x1a7c019422f82f6 0xf9c24840338c5a 0x9be49487ee8493 0xec2140c1750485) (w 0x6ba054c0a9080e 0x119c54340d581aa 0xc0e2b38ae6835f 0x13fa18fc0691631))))))) (q (q (q (q (q (q (w 0x117c1a443238012 0x236179808c866b 0x7c202ec00d00b9 0xb4c1c541938326) (w 0xbce0bd835483e3 0xcd21a4c2ff12e5 0xd0c02e433587c6 0xa162b2828480bb)) (q (w 0x16cc2da85990285 0xaf42ad41438382 0x237431782f28383 0xb9617285b086ab) (w 0x1a42115c4590455 0x138a1c0c69b11e6 0xa8c0de43878dbe 0x9bc0d242a38ac2))) (q (q (w 0xe2e02a80f684df 0x1f9a09fc18f027d 0x2cc3bc43b18766 0x1dda203c7db0787) (w 0x8aa21ac7d90166 0x10ee248848b0742 0x123209bc267026d 0x1b54478449b8456)) (q (w 0x129635386a30cb6 0x4b2261c67b12d9 0x5404c41098212 0x16ca04cc45706a2) (w 0x15fa1a8c5510a8a 0x1f444344c588ae 0xac45318142898f 0xb9c2c482ec8993)))) (q (q (q (w 0x13fe0fd810e89df 0x240a287c2b109dd 0x68a162c2c50312 0x194228fc21900a2) (w 0x9b43b34521845a 0x185428a88948a47 0x218228ac49502f6 0x2172293c8590bbe)) (q (w 0x149e29385dd0bce 0x14ae0d881b305b1 0xfe15780e3007d 0x63c20a85190a29) (w 0x146622b8af08a2b 0x11c2296c18f139d 0x29408c447185a6 0x34208cc15302a2))) (q (q (w 0x11841a740d1841e 0x54e055816682a3 0x28e319818f0145 0x28a1a7c21f0541) (w 0x1e9229dc17b142a 0x13d4253453f94f6 0x15de02980f489eb 0x11f22c1c0cd1049)) (q (w 0x118426245858742 0x121c2018432898b 0x24c099812d06b6 0x162e1f2865e8b13) (w 0x212a2c6c54707a9 0x17c4532458f8312 0x247c259459180d2 0x153c3654593896a))))) (q (q (q (q (w 0x113c557459f8a96 0x16ae14d84228b4f 0xa664f581f70532 0x20dc17f83831259) (w 0xb442f81a90a7a 0x169c34f86c7112e 0x2a844f043838f3a 0x119426945b18166)) (q (w 0x5e418088ca89a7 0x7e610081f88b7f 0xc82100c4250915 0xabc2da45c187a6) (w 0xb43ea45c389d2 0x17a601688188ba3 0x1622f5c2ff1459 0x17be14482a103d6))) (q (q (w 0x295a2fec02d0f59 0x15c07e4609805a 0x7e41a2460b818a 0xf542ab84ba83f3) (w 0x138441b460f8ada 0x2c4443087e31086 0x185656a89028c27 0x184a30bc56b11e9)) (q (w 0x5ec53046198156 0x1f8c27a87e08c43 0x101c1d882ff0c42 0x3f40268613086a) (w 0x7e430786170c32 0x116c247837906fa 0x36c305800b1346 0xc0c54e80c701c2)))) (q (q (q (w 0x10bc215840d07c6 0x2cc27041f9884a 0x5c3618a3d0ce2 0x5e06d80e10dde) (w 0xec61bc80110641 0x63c38182c7129d 0x842b8822d0f1a 0x11fc16a800b1402)) (q (w 0x101e06384250856 0x15c442c851f0e81 0x195c437862f0df2 0x1386116818f04c2) (w 0x211c2b882c71491 0x8b427088430f2a 0x1f8427a87da89c3 0x268c27087e70fc6))) (q (q (w 0x37c063826d080e 0x109424783b107ae 0x1442270c3e30856 0xb6c1be8547141a) (w 0x185c1ea80e305a2 0xec4270856b13e6 0x109421583e3091e 0x15c47242db83f2)) (q (w 0x4400a800b080e 0xf8c16d845b08ba 0x9b4212842f0856 0x2b4c50042db83f2) (w 0x31c3c6845d0cb6 0x15c447283d50e06 0x15c17b82f9045a 0xb5400880150016)))))) (q (q (q (q (q (w 0x10bc21583e308fe 0x15b40fc826d084a 0x8b43dd44f585b6 0x91432485ee8a23) (w 0x1d043ce80b302aa 0x8b4288884d0f02 0x95413142458512 0x1f9c3f18789058e)) (q (w 0xd1448c8069048a 0x31c06f860f030e 0x54424783d706fa 0x13d41b3845b0632) (w 0x10bc0fc826d05b6 0x10d2122c3e3081a 0xac4116888f0ca2 0x13e403942558512))) (q (q (w 0x19f412a87fd02b6 0x15c438187010c02 0x2c920adc38d0e56 0x6ec41b42558aba) (w 0xa2442c821905b7 0x1d043fe83a100a2 0x27dc12a815b0e0e 0xf8c24584550e56)) (q (w 0x12c1d0885282b7 0x11740ad87e70fc6 0x27dc245872b08aa 0x91612a83e3048a) (w 0x27dc3d2804b0746 0xf8c24584550e56 0x15fc2ed8a00868b 0x56c10b820b0746)))) (q (q (q (w 0x1cac22a845d068a 0x9541f189f70916 0x15ac2b6840682b7 0xbdc17c8afb07aa) (w 0x13c400880150696 0x10ac1f1839d090a 0x2cc588420b884a 0x116c23f818b042f)) (q (w 0x103412a83e3091e 0x62e212842f0856 0xdf430b860f09c1 0x7e40b6834b06f2) (w 0xf8c242820b048a 0x56c212842b04aa 0x62c22d82d483f3 0xf8c0ad81f9091e))) (q (q (w 0x62e22d8b0682b7 0x80209bc13702b5 0x15042c6415b88aa 0xb42ec885e83f3) (w 0x17ac25888648403 0x91613687e28417 0x8a21a2c2af024d 0xa020dcc1b30372)) (q (w 0xf9c4d64281851e 0x10d62238864880f 0x12da223c8e110c5 0x12a23fc16d02e2) (w 0x17f2242c46b08ce 0x5b44e543038606 0x29c4296416d82e2 0x12c61f1848e82e3))))) (q (q (q (q (w 0x123c245835b0695 0xda418583268697 0x2e605780b886d3 0x1be446e80a30f69) (w 0x13863de85710e06 0xb9c09580890295 0x9b407c80c501f6 0x8f400480130e9a)) (q (w 0x53c23680808113 0x2060db800f0296 0x224040812b05cd 0x9b41f280f9018a) (w 0x8f415e84e10f8e 0x3c00986c10f0e 0x156c3a6800901b2 0x4ae17887b48103))) (q (q (w 0x4ac13040818102 0x1ed2095c18f045a 0x1f2c20b814b8692 0xaf41c041b7805a) (w 0x17c453283b90112 0x3ec05580570b7e 0x1ef43d38b1b07ce 0x8b40ca802d0f96)) (q (w 0x4ac06380cd031e 0x24186874d0f0e 0x1ec2044c081001e 0x9b40408089036e) (w 0x1d3404080010f8e 0x226069812a8103 0x1f243df82bf0be5 0x1f2c338841509be)))) (q (q (q (w 0x1b042b383e51132 0x3c00480130112 0x2063a6826d0102 0x2404084e11005) (w 0xc82040c00f0026 0x43d6408986f2 0x7e42dc84368257 0x122c1ad80890dfa)) (q (w 0x3c1f1845d091e 0x1ec20b7c16f0e9a 0x1f2c3d2816f0bc6 0x1f2c2ea86bb02df) (w 0x20400086c10942 0x6de00780130012 0x1e9415585610a7d 0x239c0a587ac88db))) (q (q (w 0x157c3e58a850842 0x99c23681b70f8e 0x2063a680810f4a 0x52e53388df0f7d) (w 0x4aa0dbc0810f6a 0x19c20b7c4a102de 0x1f1c47387ad0692 0x3c004801302de)) (q (w 0x1e9423687cb082e 0x1f3a0b7c74d036e 0x1b020dbc16f0bba 0x17643e5802d04aa) (w 0x1d3400780090026 0x5bc3e781b70f8e 0x68c02886f082df 0xbac1078227031e)))))))) (q (q (q (q (q (w 0x175c2e386bf057a 0x1b6436a86330e3e 0x13dc00780090026 0xc0c3e585870102) (w 0xf5a0dbc16f0f62 0x112c22886c101b2 0x3c00480130872 0xc2c0db81f481b3)) (q (w 0xd9c19080d909ee 0x1ec41f384a1001e 0x3663a6808102de 0x157c338814b0ddd) (w 0x4c06c86bb0fda 0x1d34040800f0012 0xd2a06cc16f0f62 0x4ac1f1845d0dfa))) (q (q (w 0x200c3a6816f0f62 0xc84009800901b2 0x1284007808106ce 0x6de2ea87ca8297) (w 0x4dc0db434b805a 0x52c3e7834b0d82 0x5bc3d880d91006 0x1d3400780090026)) (q (w 0x237453387b481b3 0x200c2b880810df2 0x4c3a680d904da 0x12c2040c009001e) (w 0xb43e540d988ba 0x954372414b8bca 0x52c36085e50f96 0x2400985e70f8e)))) (q (q (q (w 0x99c236414b801e 0x9a4236416f8f4a 0xd5432541b7847a 0x1b921a5c22d0c8a) (w 0x240a587b107ce 0x6a1aac013001e 0x2d405782ed0b1e 0x91c1408289051a)) (q (w 0x18cc300822d11da 0x1bbc0bd89150d9e 0xbfc1aa857d0abe 0x1e9c04087b90aca) (w 0xc0c3e584d90f7a 0x4c338814b0f62 0x1b9200dc00f0012 0x24009801b04da))) (q (q (w 0xd6c245401b801e 0x6c2f088028607 0x1f2c0048013001e 0x6c000880286ab) (w 0x6e00780130012 0x1b041aa81370dc9 0x3c0a587b10036 0xf5200dc0130012)) (q (w 0x236a0a5c56707c2 0x200a1aac3e301be 0x175c358444b8bb6 0x117c1ed80e504aa) (w 0xbe417b814b07c2 0xbb2228c5670036 0x65a236c2e704ea 0xcec1a3834108a2))))) (q (q (q (q (w 0x1ac20cbc44b0036 0x11740a5444b8bca 0x9b42c5844a8297 0xbdc0a58aeb08fa) (w 0xcec1a3834105f2 0x112e0cb86bb0036 0xd0422e85e715d5 0x1aec00d833b068e)) (q (w 0x11462258803032e 0x1ac41f189f901c9 0xf7c2f385e115d6 0x112c401845107aa) (w 0xd1c0cb86bb0ad6 0xbe419d834105ee 0x1d4c17340e58036 0x2c6a0cbc5cf05d6))) (q (q (w 0x234407389790156 0x150c4c189150d9a 0xbfc2b1826d0fda 0x13643f6855f0dde) (w 0x1794575826d0ce2 0x1aec2f087070dca 0x295c01686b10bae 0xd1c19d834101ca)) (q (w 0x62401840e58036 0x160c1e3826104be 0x104420e841714ca 0xc2412d83c48063) (w 0x5dc29e803104b7 0x26a409d849902fa 0x1a5c32d886b0cf6 0xc617f869b0d22)))) (q (q (w 0x217a17bc45507a5 0x14e41924309805a 0x2ec06086c0864b 0x15402986c08677) (w 0x15fc00580e48683 0x104614885b0868f 0x112e016841710c5 0x2502228c18f1291)) (q (w 0x211a24cc18f061a 0x76c10244b18ab6 0x15b418c88ea83b7 0x138624a8a06840b) (w 0x1382146c28d0b1d 0x4e182f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,628943061124511706226510454916),(13,1335409),(14,1135026966690889852),(15,1148522921024987298),(16,1035947774888738918),(17,68010231742057156204273716),(22,2072663),(24,6916611194011180337905024998498370),(25,228704257343495),(31,9408979023553701060770),(33,126457663250575),(35,74357461301979076927676551),(37,981897982156111924),(44,3166850113202627106908418604445470220431294481),(45,136351858229301),(46,8191286701271551254663),(52,67),(53,544759511306613043529272934533),(55,389300641935207681905832873525591345864708),(56,38365811920806453636391324482660539411576364630033),(57,180325276221457),(60,8892267488468435869836),(61,8892371093253319286929),(62,1148557008704086178),(63,8301967182757513912470),(64,1335399),(68,126457864577158),(70,3911115115426409390098),(75,188022797295635),(76,77077323039681759478710324),(77,10404368998033204142103),(78,1878100008848154722),(79,972878684850643080),(80,136347495342100),(81,15976492714780099649589),(83,139102986592444),(84,14363025563),(86,227057540546619),(88,1603338098971279396),(91,16980582581),(92,1787965339506745350),(97,69824827269151),(101,98966516727829),(104,162739600302118),(106,5838880775),(108,1148541614467711129),(113,140200551743650),(114,80273342496881),(127,7674768869354344947848),(128,140202632265839),(129,3468379743010005704712),(130,2150128559605231334346751075393563),(131,196819964190821),(132,6936691930377139413132),(133,8117414171977157157012),(135,102266259734690),(137,8892253978219175354504),(139,1121530463808970968),(140,67103426624814251014062222),(141,609136020754362200886062203014),(143,250092300902420468911854297110),(145,77077839399883288928788628),(146,1085497266528518319),(147,105014904504479),(148,463926291654377489),(149,14362632313),(151,549711874340248885204465402004),(155,139103322169497),(157,13134644792563807584292),(159,56630687809558),(160,9076798003793396162710),(161,76473561187221733714968733),(165,9408960997608574828742),(168,1148557008704381135),(169,9335133486166498844693),(171,711654512695975969),(173,1139534415481471191),(174,9408965512753544028359),(175,828759099332354205),(176,140204444549301),(177,8855504629451168391316),(178,186925366124564),(179,9335133486166498844820),(180,2555860942180513008015369606545454),(182,1071983719337214115),(183,139099160911924),(184,170980971159639),(191,9298244511517264707756),(193,11544076420),(194,12080947332),(197,1013428677844263057),(201,1612459097813557295),(202,56630687711239),(203,9408970003156884193442),(204,9408965512751396356271),(205,3911115110478472429574),(206,1333168856143003656),(211,846776246755074196),(212,69824827244575),(213,1085491220154384591),(214,262463237744585288282276012038),(215,1148538315932745878),(218,9408686253838492180628),(219,139104932503715),(220,131953946140816),(221,454896551270416392),(222,1098981675722277045),(223,2287634983410441830420),(224,170437120942133),(227,103915996954786),(228,8486312977370832363572),(230,103915527094429),(231,77078171666480789948981368),(233,77078245480456139811684514),(234,11879620740),(236,1148557009710866622),(237,9076843046387410583703),(238,9002839869819446263940),(239,74357830281905344559308966),(240,140204712566936),(243,1067474069576982676),(246,104465954152605),(247,9150598491985956544632),(248,77078097884006441846825117),(249,1121530463137759416),(250,196819964190790),(251,1085470876638658719),(252,1103503968993730758),(255,1085497268139065455),(256,1116962534630105175),(257,1121523314164293729),(258,8523409190731657134287),(260,77078245480486929828659406),(261,486445391383609431),(262,828761848111423633),(264,1783483730447704081),(265,188022998622239),(266,1387177408666705956),(267,66526627930141),(269,33853833920188962826453008),(272,74357756494929049721421958),(277,9150598493085333971064),(279,59380406648885),(280,180325745983495),(285,42208100642531451327920472706434441371),(287,1139547611433017497),(288,1472713365590810630),(290,833264897378680884),(292,1121520017039032473),(294,846777897163456660),(298,139104932782233),(299,1139511872942522516),(300,9334881263145278742681),(301,1540411398306783300),(306,56630687809567),(311,4169401047208830468104),(313,2150175607069896720337864199553028),(314,105015844151461),(315,619042864433931441464321237149),(316,846777895888347281),(317,129359563983575473029791770),(319,77078245493997728710770894),(320,1387177408264028205),(321,846777896559460511),(322,1139547611097522360),(326,2535563663694314068745031096877060),(329,6778429460),(330,1148550411634589855),(332,1085468677414076575),(336,139100905914530),(337,139100771778741),(338,1139514621721690274),(345,1085470876773056674),(346,1148557009375109293),(348,68727597146132),(349,1135011022027219100),(354,170432825565231),(356,9335137972173671932066),(357,855785096418181265),(362,9335065932723052249140),(363,69823657410009289765077124),(365,9150125525504128057352),(366,1337638915230441525),(370,76473782561672414241456312),(375,8301958157414907936913),(376,170980971159605),(377,13209201878897367883826),(378,1035926876516442164),(379,74357239927539943622721671),(380,950348591616016516),(382,1603350193599430733),(385,1013431976446271693),(386,1148521271421845649),(388,136347764326487),(391,56631627259924),(393,572013783364001854),(394,262472608211071987804453117958),(395,12027736550504854511622),(397,8191327264457945718919),(399,1918587497101152796676),(400,126457663250566),(401,6862968002277859770501),(402,67627213693020),(408,102266460979345),(409,1148555360644874399),(410,69823768085953089964859545),(411,180327490813969),(413,7896021699202881994838),(415,414364154624098324),(416,7895895594564756512854),(418,1139515721770090655),(419,8855419053362740609158),(420,56631627579479),(421,169881459531829),(423,1139543209560907938),(424,139103456428220),(425,42041825443648048303734247538453610658),(426,1013428126947205273),(428,9408956494009484279928),(430,1544791303815618628),(436,13209345994085242626116),(437,616567892894381771112538046560),(438,9408924972660920205478),(440,9408947495606993428642),(442,9408947495606255190178),(443,9408699766287916875924),(448,1535784102480298022),(449,1116979577530286167),(451,15053101672080754704428),(452,1387164214124494868),(453,7969682573058819367045),(460,1135039062526124128),(472,1035947775090065607),(473,1144000075715223573),(475,1148555359906750654),(479,1333121018596032520),(481,1035913683047718933),(485,180326417072145),(486,1148554810352263352),(487,1148555360645005502),(488,136904768757913),(489,9076798002144061571207),(491,999917878962077846),(494,134702322122872),(505,1085491220020134093),(506,8302030248547540246680),(507,1085491219885858953),(508,1121528814003601508),(509,77078356160951918754439330),(515,9187564043226247004313),(516,12618586377294266949702),(520,68723033915421),(522,59380540940341),(529,132503634845858),(538,1540300898462031959),(541,74962293160181413769896056),(547,623997044324473766311457947745),(548,1148550408480137378),(549,1143983581094977623),(550,5030587289350263811487800436637816),(552,170431214952470),(553,9408979020801566482594),(566,103366576767141),(568,140203907473567),(569,136904768684185),(570,7969822186296669511815),(571,1842008535035191302),(574,119860593524888),(575,1108013067185733795),(578,9408843898519966613556),(587,9408979022450364006557),(588,56630687711254),(589,74961702841846459052318840),(590,1121520017173250201),(594,1544791301735039014),(595,66527836299286),(596,1148550411634221218),(597,1148557009576755357),(598,131407277514886),(599,572013784303312944),(600,11438125366457567526965),(604,1139534415481462938),(609,233653804777489),(610,9408920465212465315952),(611,9408979022453518598306),(612,76473561187221734788710557),(615,828751402549616785),(616,27985223700),(617,9408852888673972379805),(618,454900949316829204),(621,139646432878612),(624,3800484180133484576788),(625,13429788193594314162220),(626,846778996876394641),(631,9335151500565008548002),(632,1013429776952729733),(637,13503521126143398363182),(638,828759100137685149),(639,860289795288826018),(647,9335151500564739932317),(650,62129320009781),(651,6287861445940965769256792995545094),(652,9408965510005369086171),(653,423386197084389398),(654,7047120136058947551240),(656,169331569164341),(657,139654688350334),(659,139654621692001),(661,139650795937950),(662,196819494412375),(669,15976492852219053121589),(678,999917878961578119),(685,170431215026229),(697,74357719596934552016502918),(699,6789090952341408063623),(703,1080983771162443888),(704,136904768684216),(705,1787976885251268612),(706,8892344073304957108376),(708,5111704542923278284822045606903944),(711,32038969451238373051219972),(712,37782842991578435641458692),(713,9076870068535266394286),(719,9113547359708362563741),(721,1783487581959700529),(723,188025011888159),(725,1085471426193268898),(730,139104060407996),(731,9335178535356911689821),(732,1098977826827378841),(734,3407993),(735,29140413743109),(736,609136020754362200886062203079),(737,139104395952301),(743,140203706269886),(744,139102583685172),(745,1130525566757953671),(756,139104865665144),(757,195720318345317),(758,138546787033125),(762,50582904143880),(763,1823994134176776196),(764,1842008532686258180),(765,27985150020),(767,3514653),(768,3547445),(769,17046683717),(770,3547409),(771,124826092160020613624643610),(772,1139530566855147724),(778,207262103019558),(779,1148557009174118615),(781,9408852906269715611798),(782,3514655),(783,3547423),(784,463926291520200712),(787,3252517),(791,3481897),(793,3547433),(795,1783483730447679532),(797,1819512527466643500),(808,1387164214594281522),(810,3449143),(813,3547447),(815,1148557009912266936),(818,1135006070264832052),(819,3350845),(820,38085074311364760144543774),(822,162734633517064),(823,3252551),(824,80273342496868),(826,66527366201397),(828,3449161),(829,3481929),(830,3514697),(833,9076798003793396162695),(834,14610298737421724516418),(835,237502699683890),(842,37782916814591227435909140),(844,68726255165469),(846,117658348609669),(850,51177427936563469212387987540404125700),(856,1134987379439861884),(858,15200554017583746646048),(860,3514721),(861,1143994578694602878),(863,1080944183911415920),(865,1035908187637710950),(867,3416421),(868,37783433323428591448727581),(872,186925366157403),(882,83572682702980),(884,180326685605958),(885,1008886589873487968),(887,810728206269186100),(888,657604719426961424),(889,1139511872942645421),(891,1878056574514593845),(894,1148538315999994054),(898,9002839869819446263945),(899,1117012568181407864),(900,10921594022641766105105),(903,3416445),(904,55531511873544),(905,117653515968549),(908,1035926876180766772),(910,9150292209824074612856),(917,123709823844559),(921,8892344075504718643407),(926,195719848542213),(933,1148550408748392593),(936,423386197889818655),(943,180325276237841),(952,140200082014383),(980,860283745827127432),(983,1148554810352263394),(985,12617973809),(991,195719982784565),(992,26296571781038489540403204),(996,56631627333685),(1001,89471284013947345996677124),(1007,89471284000410157895974916),(1013,120958427046041),(1014,9408961008054606168217),(1015,1477242806694608904),(1016,195719848542244),(1017,131957301944485),(1019,972878684850651271),(1025,1116972980930379896),(1065,1080962875139235892),(1067,139100369059993),(1074,188023401332823),(1076,9408812373322977894598),(1077,3383639),(1079,3383607),(1082,140203706269907),(1084,8302039248048467902494),(1085,170428463489046),(1086,1396163717401845791),(1088,9408812373322977501337),(1090,1612349146651205702),(1093,140204712886453),(1094,1148541614803320991),(1095,169328817643540),(1099,3416405),(1101,9076901589883292999833),(1102,1148557009576886460),(1104,4685909894469454970900),(1105,169328347742228),(1106,136905774579798),(1107,136905640345652),(1108,139104060145843),(1109,1121530462735098040),(1110,1085491220154384529),(1111,139104999932085),(1112,140200082014367),(1113,9076901584935490994326),(1114,3088693),(1118,105010273493045),(1120,3416373),(1121,123709823844433),(1122,139104395829405),(1125,306273915075067924),(1128,3514709),(1129,138548666441821),(1130,12349472829),(1132,1148557009375518910),(1134,3383655),(1135,2941285),(1136,9408961006405741690977),(1137,1148554810553467064),(1138,65287750332474188973015172),(1139,136903627546777),(1140,139100570386589),(1142,169328817643556),(1143,2793769),(1145,15976740411108122673190),(1146,1148557009711120606),(1147,10201726985),(1148,13209264933140576059430),(1151,1245253),(1153,170428463489062),(1154,3514711),(1156,1333121018596032550),(1158,1148555360644874430),(1159,11879637126),(1160,136905708339381),(1161,1080981566702493782),(1162,1603340847750348853),(1163,195720318328885),(1164,12617900199),(1166,1112492474403037348),(1168,1080962875004821556),(1169,1148557009576632508),(1170,1148555905367113890),(1172,2695465),(1174,22817841244),(1175,8191210155471250104470),(1176,12080160820),(1177,238047488950280),(1178,1144046255204180065),(1179,1139547607070425236),(1180,2924841),(1182,136905640345637),(1183,83571340443700),(1185,1148557009711120574),(1187,1080981566836711510),(1189,1333121018595950600),(1195,7674534665130284777605),(1196,4990042280206309504228329669181588),(1198,1134993975838171159),(1200,1085498367650930864),(1203,186925365567508),(1205,9298149904583706509340),(1207,1121530463808970936),(1208,1080995314960629904),(1210,1121520016703291573),(1211,9076811514592278274246),(1212,22817841172),(1214,2810153),(1215,103915996954748),(1217,1148555360443572383),(1218,314470321470415540720478142508),(1219,186929056743444),(1221,463921344992690196),(1222,73752444818694071368491141),(1224,1603338098971279413),(1225,169880721063956),(1226,680100174756503572),(1228,8892402629995650343087),(1230,1085491220154351823),(1231,1013428677844271263),(1233,1085491219751690447),(1234,1013431976647655581),(1235,1013430327178879133),(1236,3481957),(1237,972878684850667653),(1238,1121528813870317752),(1244,169331569106964),(1245,846777897163235461),(1246,16643981381),(1249,102767845067539694981455992),(1251,423388948346355732),(1252,1477242804748034056),(1255,1612345298226176038),(1256,131951597060145),(1258,1135039057157390385),(1260,131951597060177),(1261,227056064118871),(1266,77078245480483081605071047),(1269,132503500660909),(1270,139654890127481),(1271,16912449605),(1272,22818234436),(1273,1148557008100319422),(1274,77078171589914098054824056),(1275,1013430876867526809),(1276,140204712845471),(1277,1148552610657870031),(1278,9150589481488032718968),(1280,1144034165945630846),(1281,140200350449823),(1284,1135043453593198689),(1288,186934023405660),(1291,463926291520061457),(1292,1396143375564267558),(1293,139653010104420),(1294,119860593524836),(1295,1139542662220849300),(1296,1612345298225864751),(1297,544994935452770340),(1298,27985223772),(1299,8121000028),(1300,9298163434072474353694),(1305,1139531664151838868),(1308,15053020599040051101762),(1309,1148550411634589886),(1312,107599010086635118155767844),(1314,139646097719393),(1315,162730271219717),(1317,98966516703367),(1318,2433145),(1320,1144011620587798544),(1322,9408979022452847386812),(1323,981902380337037398),(1324,9335169515514481582200),(1327,180326685523976),(1328,463926291520061448),(1330,14610384314611744227394),(1331,196819494412367),(1333,927837191354343567),(1334,93699942347398218380722214),(1337,9187325324955051303060),(1338,188023401275414),(1343,9261364504478491115668),(1344,9076798001593969721415),(1348,8080520668436440973452),(1349,170430141087763),(1350,1121531563521802421),(1351,136905708208309),(1352,9408965512754818957487),(1354,140201759989950),(1355,1121530462063755417),(1358,65288783471742805651669136),(1361,126457663250569),(1362,609136020865042665328319053961),(1364,7969822201690033627269),(1365,1135006070667681844),(1368,140200350515359),(1369,7969961814929628668051),(1370,463926293265350743),(1371,6789108968389319204997),(1376,1144031963700273247),(1378,226504764604424),(1380,186923755470868),(1381,119688342168844044039979074),(1383,138554572218465),(1387,1139534415280079053),(1388,9408852905719624155286),(1389,1085491220154261661),(1390,1396185709312000031),(1397,1008926177124515936),(1399,1121520017173348505),(1400,1148555360108077278),(1401,1148550411030347951),(1402,1139532215585317016),(1404,1148550411231813822),(1408,9076770979996205965462),(1409,131951596871777),(1410,8523368657784919343254),(1414,139104060407965),(1417,10000212060),(1418,136901949882521),(1419,2924853),(1421,1121520012542263444),(1426,136905573982361),(1428,22818259036),(1429,139104060448925),(1431,1121515064739938452),(1435,139096341913653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261a27ac4550281 0x8c43ec873d063e 0x24c43f283c90842 0x19f448285d10692) (w 0x1b4c36b88970d8e 0x1c643ec8885092a 0x14043ed83c109e6 0xf6a118c3a10a66)) (q (w 0xd6c025431f81b6 0x2a5a27cc3fd06f6 0x21e2288c5671136 0x147e24584910742) (w 0x147c20687110fb1 0x1441c683e7026a 0xbd21d3c3a70e5e 0x267c3ea826d080e))) (q (q (w 0xf9c28f840d074e 0x175c3f24135826a 0x147e2eb87e6874f 0x4d429cc5d70fc1) (w 0x14443ea802d0fca 0x1fb42a18982826b 0x9b409a87e70ac6 0xe8c1ce804a826b)) (q (w 0x1f9412a85d08a23 0xcf4216806a8a7f 0x1c05e802300d7 0x12b40fc87d48047) (w 0x1fb42a185c90692 0x143ec83e70ac6 0x162e20387db07a2 0x11742c6c3490fa9)))) (q (q (q (w 0x101c3ed87d90b16 0x255c037872e8b17 0x49432c80830c3a 0xd8c1b082630d92) (w 0x12c0c782c70eda 0x1f743e8845b0046 0x26ac0638019000a 0x125409a878907ce)) (q (w 0x161c3ec84070fb6 0x1034136858b0fce 0xff427c84390a7e 0x1be09a869c8047) (w 0x268c01185470235 0x101c0378567152e 0x9b41f389ab000a 0x12b42e4851e8047))) (q (q (w 0x151c34e800507aa 0xf442b2857d0a86 0x4d413683e71356 0x12fc29f80230fc2) (w 0x26aa2c5c02307a2 0x147a037c3e700de 0x162c27c806f01b2 0x14fc13680230fc2)) (q (w 0x1be2eb853e8047 0x122c395806b0131 0x2f403787e7111a 0x266011800707ce) (w 0x13c439780510e21 0x122c2488457071a 0x1db4210806f0fce 0x1f6401183e70132))))) (q (q (q (q (w 0x82c3ea406f8a7e 0x12a04cc43908aa 0x1f5422d84f187e6 0x1f6c04c84390416) (w 0x8c03787e1097a 0x2661f387d907a2 0x14fc3ec85a90691 0x1bc3f084bd0fb6)) (q (w 0x13c204cc09907a2 0x2643ea845b08aa 0x1bc3f0802307ce 0x4a2011c02315de) (w 0x1f6425e87db0e32 0x266288849080df 0x24c41c680510205 0x26439783e70922))) (q (q (w 0x47a04cc7d507ce 0x172a081c0d302aa 0xaf4081411f92e2 0x9144718543023e) (w 0x1f642b183e70ade 0x1ba081c76d010a 0x1be0818231041e 0xc12081c4bd0391)) (q (w 0x16b412281298512 0x24b419288d10e2a 0x1f840e4c4d90f4a 0x15bc037872f0206) (w 0x1f941e887d50fb2 0x103416a842d06c2 0x11843c4804b0132 0x1f9c232845708ba)))) (q (q (q (w 0x40c29c406f8872 0x2661e085d10fca 0x40e0c7817115b9 0x103403780990fb1) (w 0x2a9407d409987a2 0x159c1f384bd002e 0x16042dd80230a72 0x1bc136857d0a8e)) (q (w 0x12c21682d50fca 0x159c1f383fd08b6 0x1f5200bc0990faa 0x12c3ed84550206) (w 0x175c3f083a1097a 0x1cac09a84910f12 0x5c03783e707a2 0x2bbc00bc53f0fb2))) (q (q (w 0x17241be83aa80df 0x147c2b187ed0a86 0x5c3f0849d06b6 0x15bc0e4409980de) (w 0x1bc20680990fb2 0xe9c3f340998fc2 0x9b43f087e50132 0x1bbc1d782048133)) (q (w 0x159c18d8579097e 0x2642ae82d50ba2 0x5c01183e700de 0x40e06d86ee8133) (w 0x2a5c2a383d907a6 0x5c01183e70ace 0x1f6c037840d0b1a 0x9b404c87d9080e)))))) (q (q (q (q (q (w 0x8e0708102802f 0x1f942e882550e9d 0x266027831680df 0x40e1c986e90fde) (w 0x56c4d182d509e1 0xe6c1d0804a826b 0x5c600b874e8097 0x15143d741c98fae)) (q (w 0xd6c1d5420b822e 0xe9e028866c8463 0x24c283803b0105 0x7940f18533011e) (w 0xbb417580e305a2 0x66201dc2271162 0x6662a1856305a2 0xb9c16684231241))) (q (q (w 0x1d3c00b84fd0fae 0x1bc3d28199039a 0xdc449041998fc6 0x1bc3d282ed03cb) (w 0x1f8c2b1857b0ac6 0x1f8a166c7e30392 0x79417543d382e2 0x1f8c2b1857b00de)) (q (w 0x1e9416681cd05a2 0x6660cc83d30fae 0x163a0f2c1cd05d1 0x9b43a742cd8466) (w 0x6663f1819907a7 0x13f21ecc46f03e1 0x12142e444f18ee2 0x1e9401d83a50a4a)))) (q (q (q (w 0xe5402885f489fb 0x16042a184fd0e5e 0x24c43a783e5152e 0x6643b6841b0ac6) (w 0x1f8c0b887d700de 0x1bc0b887d71242 0x5c63f183d30fc6 0x1f5c49083cd05e9)) (q (w 0x10843a78017048a 0x6643b687e300de 0x10da00bc1710faa 0x1764037417186b6) (w 0x5e00b87e70fc6 0x734156850502fd 0x66626b81fe82ff 0x57c0fb821f0399))) (q (q (w 0x12d4024890e83ff 0x5c0e440498966 0x2a411d40178fc6 0x72600080168153) (w 0x1cba11dc0d90fad 0x12a411387db074e 0x29aa122c7a5041e 0x14cc472846f0a12)) (q (w 0x19c1b2802306ea 0x24c048806500c2 0x134028872f074a 0x7243ea856b0f4a) (w 0x154c2e640238672 0xafc3c4888108de 0x15ac119825d057a 0xbfc18087de80c3))))) (q (q (q (q (w 0x18dc10d86270796 0x6840c981c500c2 0x196c3ee818f0cda 0x1be446e87030c66) (w 0x5c2b887010cfa 0x17ec20b87e480c3 0xcbc1c6853309ce 0x1843ed85011262)) (q (w 0x1bec0e487d50a26 0x91401187010cfa 0x5c2b887030c66 0x1f5c1d0823a8047) (w 0x1cbc49883ca80c3 0x14042604067874a 0x24c1b285330a6e 0xf2c397803b01e6))) (q (q (w 0x8c03387d905fe 0x7243ea87a500c2 0x18cc12287010cfa 0x5c2b785710e06) (w 0x6642f540238fce 0xee3ed84c1020e 0xec28088f50cc9 0x166c02540618ade)) (q (w 0x18457887d70476 0x8c24287d90076 0x18cc36388dd048a 0x15c438186fb0df2) (w 0x1f9c2b580170ade 0x1f5a011c1c90faa 0x8c3a7403b8bc6 0x1bf434183208047)))) (q (q (q (w 0x19e00087d480c3 0x178c3f386170fc9 0x13e42e8837d0bba 0x4d442987e68327) (w 0x64c3eb84870c2e 0x64e2e8837d09f2 0x179c2ee80230fc1 0x64e0c982d50fae)) (q (w 0x1f840c985e10fc9 0x7162f087e08333 0x100457885d50fcd 0x64c3f284f90096) (w 0x64c3f2803b0332 0xffc17b80888077 0x121c025856b0dfa 0x178c2ea87d70fce))) (q (q (w 0xee01d81930fca 0x712025c87510d1 0x19c0c987e50076 0xdf41bc804a8077) (w 0xf9406f81408097 0xec00b40678ace 0x2262f387d68077 0x185a0a0c5dd0fcd)) (q (w 0xcba0c9c50708d6 0x122a04cc3270132 0xdd201dc48f0076 0xc7458241998ad6) (w 0x7261138092838b 0x8220e5c1cb093d 0x81c041421b8b36 0x1c05e806a8477))))))) (q (q (q (q (q (q (w 0x9f40eb84fe80d7 0x2c0455183da83af 0x97607286be848b 0x1d5216ac01b0f85) (w 0x10443bf42f5805a 0x7f408c436590b6 0x15da08cc1b90452 0x89c04841fd81ba)) (q (w 0x134028838d0de2 0x1c0433e8a5f064e 0xc6404182ff0ae2 0x1ed4280816d060e) (w 0x2400980810f72 0xb4400d87c3001e 0x6e071812b05a6 0x25d2095c55d0bd1))) (q (q (w 0x11a4033416d84d2 0x6de0db893680cf 0xbda0d9c1b30645 0xebc18f4229875a) (w 0x12e235804a85ef 0xbca18fc42f0a1d 0x11fc1a942f3845a 0xd4e58089588647)) (q (w 0x1621e9c0b50b7d 0x132c04e405982aa 0x17843b0409d899a 0x1462200c76507ff) (w 0xce421b441b8b36 0xe841cd8a1c885f 0x11fe50c819e88d3 0x23b2242c0c1034d)))) (q (q (q (w 0x7b2259c17b0696 0xc0c4cf41ed84d2 0x174c08d44b588be 0x46e2a9854b0672) (w 0x132e1f180011035 0x229c266c26b0af9 0x23420444f980de 0xee41dd840d0826)) (q (w 0x9b43b2440990a2 0x13f4256858089fb 0x25dc341859b0b92 0x12741ad804b003a) (w 0xf8422e85630916 0xd6c24744ad8eca 0xe8425f44fd8916 0x14162e081f889ff))) (q (q (w 0x4fc422856509f1 0x1e0c05989c68a0f 0x206c248840d085a 0x158c27c80c7095a) (w 0x118422b801d0872 0x24a4384450f87ce 0x27bc4ea874300e6 0x143c1c683a10746)) (q (w 0x115c00e826d11c6 0x1352287c3e708c2 0x26944f787830166 0x122c1be835b003a) (w 0x20e449e84f9093a 0xf9c47185430b92 0x143c136837d8ac6 0x21ac468840889ab))))) (q (q (q (q (w 0x8b412386450c9a 0x206c3c180c5012a 0x158c27c823d095a 0x2ac471893d1356) (w 0x25626a83e701f2 0x27544bc88ef077d 0x10b412483f70746 0x118422b801d012a)) (q (w 0xdf441c80ab009a 0x158c27c80f901f6 0x25613684d507ce 0x12d44cf83790039) (w 0x19e1f3835500ce 0x24f44f7822d1195 0x25f40d140c5914e 0x27221bcc18f10ca))) (q (q (w 0x15f44f787091252 0x10e41bc88450aca 0x27543a1848b00a2 0xe841d1835b10b6) (w 0x19c40d826d07ce 0x144388883886fb 0x1cac3a1840d0813 0xf9c1be801d073a)) (q (w 0x10243a1437d871a 0x2cc19f4409871a 0x9e43f28289045a 0x1f2c1368409041a) (w 0x122c20689a50f06 0x9e61f3837d08b2 0x2cc4e380c71539 0x10e4033881b0fca)))) (q (q (q (w 0x742168783081a 0x124424e845908c6 0x275219fc3e704f2 0x1f2c02683790532) (w 0x206c13c849d0872 0x13e42b2884500ce 0xde61f3833f047a 0x27c07d80dd0d61)) (q (w 0x13e42a7898d06f2 0x15bc19f823d07ba 0x3142be40dd87ce 0x21ac43288450aca) (w 0x10e405983b90d22 0x206c2168783081a 0x118c00e806704da 0x9e4248849d08b2))) (q (q (w 0x834037406787ce 0x9b406e87cb00ce 0xff4217847880cf 0x3161f3849d0922) (w 0x25443180c31035 0x264a06ec0670f3e 0x8b42488389081a 0x7441c89ef0746)) (q (w 0x3742b3818b09ea 0x3e405580bb0fca 0xf9c003800d00ae 0xc744d586b0800f) (w 0x22ac2a3824507b6 0x1e00383e70ace 0x257416380c30a0d 0x1c06ec81b0f3e)))))) (q (q (q (q (q (w 0xf9c033809510c6 0x25406e8862800f 0x69213cc3e700ce 0x195c25e862f13aa) (w 0x8b4530825f108a 0x20e44f78055058e 0x36c27c893d0d62 0xf413c85671156)) (q (w 0x218c0268007018e 0x1604033879f012a 0x2ac0df400787ce 0x8b407d80fd018e) (w 0x22ac27c893d058e 0x1e7c04a88630ace 0x37400383e700ce 0x19c04a886307ce))) (q (q (w 0x229c546400784da 0x9d4126403d80de 0x19e0f682ed037a 0x102a003c0070ec9) (w 0x217a04ac10d084e 0x6fe00380dd8002 0x7b606080bb0d61 0x9d60df85df1055)) (q (w 0xaf4169887d0f3d 0x90c144826d05ce 0x374353865b0c02 0x218c2f68765045a) (w 0xa241368ab084f3 0x1340dd431d90c6 0x9b427880f5041e 0x31c43187cb063a)))) (q (q (q (w 0xcfe05580b30f06 0x8b419f89ef1195 0x9e41e3895d1072 0x9e606e87650bda) (w 0x374328831d0ec9 0x20ac221879f045a 0xc7613c8839037e 0xcc496831512f1)) (q (w 0xc7432688c111a2 0x9e421f883902f6 0x20ac402885104ea 0x1f92019c7e5037e) (w 0xbc441c42758bda 0x9b40fb42798fca 0xc763e583158512 0x684026826d01e9))) (q (q (w 0xc74476864b0c5e 0x9cc4ed431d8156 0x91c322830105f6 0x25743b2831d1196) (w 0x214413c8261018e 0xcc42d80dd100a 0x1f941168195031e 0x65613a81bf1056)) (q (w 0x8b40ca80cd0931 0xdb443141958fca 0xf240c38441060e 0x21bc4358a8b012e) (w 0x33405782470c8a 0x12f411681bf1056 0x1104223409781ba 0x3740df882b0872))))) (q (q (q (q (w 0x103c04683c484e7 0x193443588d10772 0x214446582470c8a 0x9cc11681bf1056) (w 0x25ba046c845012e 0xc1c25b854504da 0x12f42b2886b078a 0x90a04bc27301ba)) (q (w 0x257404b8645062a 0x61c11680dd0f96 0xaf41448b14812f 0x196c300825f0486) (w 0x1d9404b83c70d4e 0x2114139822d01ba 0xc7404640978fca 0x25c28d80c712ba))) (q (q (w 0x9cc3b2822d01ba 0xcc42d8195108a 0xce3f285ed0fca 0xcc046c4bd1221) (w 0x25e06e88450aca 0x61e206841912d5 0xb2c18282d112fd 0x1443a185df10c6)) (q (w 0x20e41c981870e22 0x1f2c134803d07d6 0x8f40df882b0782 0x37442285650066) (w 0xd2201ec09710b6 0x1d940df882b030e 0xce01e88390066 0x218a01ec4cb01f1)))) (q (q (q (w 0x14c35840978892 0x36c35840dd80aa 0x25c567418781c2 0x29fa04bc7cb0bba) (w 0x2c4c07c41958a86 0x38404b882b07c6 0x20aa0dfc0331036 0x2fc1f187830832)) (q (w 0xcc40d80f501f6 0xc043e9831684e7 0x19bc039832d05fe 0x4f213ac6850c4e) (w 0x9d41b980870242 0x104c0aa88c3065a 0x10e41638783083e 0x3e42a6879f017e))) (q (q (w 0x18cc30f86050cfa 0x1c0c38083e306aa 0x1d0c2ee85711056 0x9cc02680dd0082) (w 0x201442881bf081a 0xbc0068863047a 0x99c019881b01c2 0x20e40bb87f0805f)) (q (w 0x14f411a82330b1e 0x196c363825f04c6 0x642b887030df6 0x1e7c0638187058e) (w 0x20ac1338299007a 0x201442885dd13da 0x218c019881b0f96 0x25a017c02f03da)))))))) (q (q (q (q (q (q (q (w 0x8c201ec82b04ce 0x11245548377152a 0x7b4133848b01b2 0xf8c3e580e1030e) (w 0x206c017803d08ba 0x16e40b840878066 0x11741f1848b01b2 0x13d430d85470ab2)) (q (w 0x15ac01e83e3010e 0xbe019881b005e 0xbc01ec8e710bd 0x206a017c0331036) (w 0x138201ec033007a 0x19a043c0b3045a 0x19e154855f04d2 0x5a04bc41d1259))) (q (q (w 0x4dc3a741218ade 0x1f8c04487e50ba2 0x178400b406f80de 0x151c282401780de) (w 0x8e2dd802280df 0x502044c0bd0715 0x4843f187d70046 0x5e00b87e08047)) (q (w 0xf8c01d40238046 0x1f8c00087d508ba 0x4d201dc0230242 0x8e01185d107c6) (w 0x2aaa05ec30715b1 0x1f9c09087e30046 0x86a011c74f0076 0x8c00b403b8686)))) (q (q (q (w 0x8e1c28042802f 0xd7c1d4837b00b9 0x1d402980910116 0x2441af806c8087) (w 0x75c103805d8f52 0x172036c1c7054e 0x207202ec1b1043a 0xbb41828227128e)) (q (w 0x2ec1a0806d04ce 0x2fc40680c10f5a 0x89c2eb881680eb 0x1fb4176802f103a) (w 0x1eb40368075016e 0x30405f855f04ce 0x1eb416580bb0682 0xaac173406d84ce))) (q (q (w 0xb9c2d582ea80eb 0x215c0de84228117 0x24613385610556 0x99c15587ad0591) (w 0x196c319847e8243 0x99c22441358312 0x1034496880e827b 0x5c6059888e8283)) (q (w 0x222c00b8515101d 0x15c437d88970282 0x178440d85db103a 0x245c4074141902e) (w 0x222c2da801709ae 0x204403e842502ef 0x10ac0bb41878f5a 0x1bec36381870c12))))) (q (q (q (q (w 0x204403e81510ae2 0x20740a081778f5a 0x17842ed880d1036 0x203a0a0c8170bce) (w 0x15c437d86c70f7e 0x1eb43aa8091002e 0x5de0a081770123 0x24540c3c13d002d)) (q (w 0x1eb436382ff07da 0x14cc26b85bd0ade 0x203c3d685010952 0x1d520dfc3a10922) (w 0x1eb429d8017027a 0x1bec37c86c711ba 0x204440785710e06 0x6aa09ec141037e))) (q (q (w 0x28840b441bf88c2 0x68c17e810714ce 0x1be431986c711ba 0x63c02887030df6) (w 0x204439a84950ae2 0xfc422b841b115a 0x204c09e81bf14ae 0x16ec0a085130fd2)) (q (w 0x4f640781771036 0x5a60598291111d 0x4f40bbc40d144d 0x71c00b413d901e) (w 0x13a40bb85b4837f 0xb4407182a1101e 0x18542b841778f5a 0x75e0908754838f)))) (q (q (q (w 0x5dc46c80911021 0x4f440685e31036 0x2cc3b940918282 0x2cac26b8916827b) (w 0x18043638389027a 0x203c2b887030df6 0x75c00b413d845a 0x1754406881b027a)) (q (w 0x504048881d0bba 0x4f615580168123 0x17320a0c8970779 0x7320bbc5690b36) (w 0x11ac4fa41d7859e 0x81e11a82cc83db 0x12bc10788d50965 0x1c632a80708437))) (q (q (w 0x206a10ec5d9104d 0xaac16442318066 0x9ce233803a846b 0x9da13ac30f101d) (w 0xcca13bc5490a86 0xb840bf427988de 0x169409a868682ff 0xd2c06986510cd2)) (q (w 0xbc43e484df04c2 0x5ec0c78495082a 0x116404a42a1845a 0xb263008170812b) (w 0x43c00d8925050d 0x222c3f9824c850f 0x1242126c2ab113a 0x2072155c48f07fa)))))) (q (q (q (q (q (w 0x43b942cd8002 0x108c0e6810a85c3 0xbc3b2410b843e 0x6060c0848485fb) (w 0x2042180c02d0121 0xb44064315805a 0x1260248534862f 0x20aa0adc3e102b5)) (q (w 0x115c0bb431d800e 0xcfe028826e8667 0x8141eb855703b5 0xefa0edc31908b6) (w 0x1dca1a0c8f713a2 0x105c496434b805a 0x3f21afc64d11a2 0x264c125436d809a))) (q (q (w 0x10840bd82910166 0x14042a883b68497 0xfd424843738f5e 0x10b412442ab8556) (w 0x157c0f942498742 0x24d401941f384d2 0x7cc1f3882d005a 0x159404641f3903a)) (q (w 0x7ce3b381f3011b 0x59601681650065 0xde60f984db002d 0x1a6c14081350c6d) (w 0x5ec496835f042a 0x2e441d837b845a 0xcc42a806901aa 0x7cc00b822d005a)))) (q (q (q (w 0xdf640e844b06f2 0x4d405682810c75 0x1fc436786c50c02 0x2172056c17b045a) (w 0x4d44d686cf0276 0xa0410a86370a46 0x4d60bd822d10aa 0x25c368825b0d09)) (q (w 0x1934435867b11a2 0x2e409a86450c96 0xf9c06a883b0c06 0x1d9c1bc837d105a) (w 0xcc0f98017045a 0x2154034881d005a 0x269c1248a00826b 0x4ec42e84bd03b6))) (q (q (w 0x192c1af89a9105a 0x4d41f282ff0aca 0x4ec49c894a83b7 0x26b407e885d009a) (w 0x2bc05a858f0a46 0xe2414082150156 0x92c1f2878503b6 0x1a417f817b0ece)) (q (w 0x20ec116813510aa 0x218c12a876683b7 0x4d20edc13503b6 0x1d9c0ed801711ce) (w 0x22402982f8826b 0x2c5c09d41db81ee 0x20320f9c17b0712 0x252a124c75507a2))))) (q (q (q (q (w 0xa0410a804d0b1e 0x2d4319860101fa 0x7cc36780ab015e 0x5c116817b122a) (w 0x209c17f84d911ce 0x26b4034881f1046 0x1ecc1df425b84da 0x3f4328804d0512)) (q (w 0x1b3c05586330c02 0x4ee0bd813b03e6 0x85406480b50b1d 0x240c12f83890502) (w 0x8b4034865b0c02 0x38412e42f982f6 0xc1c17b83db06f3 0x14417c867f0652))) (q (q (w 0xe8c09a873f058e 0x2bbc4fb845d071a 0x269c2bf842d00d6 0x4ec424877f0f36) (w 0xcd42b282ff0496 0x5c11689ad05aa 0x22ac2a3820502da 0x27940a5406b84da)) (q (w 0x20d20a5c56508ba 0x9b44d6806b0bae 0x150c2a3814b026a 0x9b4239825b1156) (w 0x13c05c85a280d7 0x8542c7894b1212 0x1b3c31986010502 0x7cc24f80af016a)))) (q (q (q (w 0xbfc116806909b2 0x1614155414b82f6 0x269c0a587611346 0x1d6417f824b0e8e) (w 0x1d743ab816d002e 0xf843ab406b80d6 0x1e42035c06b07ca 0x1a64061877503fe)) (q (w 0x24441e68017026a 0x9b43d88565097a 0x6f423681a683e7 0x8163ba82a9017e) (w 0xcdc2d681290e6d 0x175c33b8715026a 0x24b42fd832511a2 0x9b43d882050842))) (q (q (w 0x5c2af84d905fe 0x7cc41388230296 0x207c035880d0eae 0x8160a5801683e7) (w 0x5c11682ff0275 0x4ee2b2857d0abe 0x5c09d875d0295 0x4ee2b2857d0abe)) (q (w 0x81210ac5d70269 0x4ec13682690eba 0x441d082aa8277 0xb3c2c982210a06) (w 0x30c3a4809504ee 0x150c2a2854702fe 0x82c08b8747026a 0x1d543b0824b097a))))))) (q (q (q (q (q (q (w 0x16842b2826d0e9a 0x1034512409585fe 0x18b41448133040b 0x15c1df81bb004a) (w 0x2ac0af84cf041e 0x15fa012c04d0526 0x4d426289fb134a 0x15c05280c305de)) (q (w 0x9434e80e70f36 0x2ac58d87f701fa 0x205c3b0829306ca 0x2544d6857d05aa) (w 0x962d08565045a 0x4ec0128a8f002d 0x960f9806b0aca 0x121c23e85030091))) (q (q (w 0x2a40988427085a 0x1d240ff857502fe 0x124c3d781350186 0x2bc06585f7015a) (w 0xa4c1e980d50156 0x12f44888017045a 0x1d742d080690aca 0x1261f387550e9a)) (q (w 0x23dc4ec80310be9 0x6f405584e512f2 0x1d3403482a900ce 0x9a42af84d905fe) (w 0x1d743b0814b002e 0x16b409487268063 0x19dc09a8715066e 0xed42fd85d711a2)))) (q (q (q (w 0xc43a38421064a 0x13640a5801704d2 0x1d5417f80490ec2 0x941f3875d0e9a) (w 0x1d62012c1f300d6 0x38c1e7403187ce 0xab40e682150a1a 0x10443bb851305aa)) (q (w 0x10b41d54049845a 0x1d4421c848b093a 0x134c4fd83050f26 0xb9c15e85d7026a) (w 0x8b420887770092 0x15f42a1855f002e 0xc43ac880f04da 0x1ac2b2851305aa))) (q (q (w 0x101a018c02503e6 0xc43ac883504da 0xc5a012c1f3004a 0xd02018c23f04aa) (w 0x1cac248847d0746 0x18bc46883bd081a 0xbfc4dc864b0c9a 0x2ac50f80ca8093)) (q (w 0x5c08b87590092 0xbd40b683e102b6 0xc7401887570aba 0x98a012c565004a) (w 0xc6034825f040e 0xb5a024c55f0999 0xa3c146406786f2 0x256121806b80d2))))) (q (q (q (q (w 0x19e03380db05ad 0xa4c06a80b906f5 0x29620b822d00d2 0x2a61e58a250ced) (w 0x1cfa056c5d90049 0xa2433b83cb060a 0xbfc1af8243144a 0x9b441a817b082e)) (q (w 0x5c11685e505aa 0x2b409a85650092 0x9413683e5135a 0x3f406e89d4815b) (w 0x2cbc1b680db04de 0x216c14989ef0156 0xf9441c817b135a 0x95401e801704da))) (q (q (w 0xf601280ad0ade 0x5c39a817b067d 0x15542cc85b909ca 0x83c277843105ca) (w 0x203c3d688e90562 0x2cc14940ad902e 0x93403687348187 0x177c33b8135066e)) (q (w 0x30c00b8419144a 0x205c17f80ad0696 0x15740168285101e 0xf413680250462) (w 0xf40468912815b 0x176409a408d804a 0x205c06ec3cd0187 0x23400b880f0296)))) (q (q (q (w 0xf413680251026 0x9b406e8024807b 0x7e00f82ca811b 0x1cfc18280a5002e) (w 0xed434b867b0796 0x105c2ec82ff026a 0x9b40128849106a 0xf604682d5007a)) (q (w 0xf200fc01f0609 0xf605680250bca 0x4d410585e50ec1 0xb41f587650bb2) (w 0xf4012847b0782 0x1d842f28024811b 0x177c09a40ad807a 0x1d942ae874d098e))) (q (q (w 0xf43b080ad004a 0x13c120810281bb 0x19dc57a87ef06ce 0x8f41498a250196) (w 0x39e20682ff00d2 0x37407385df127d 0x9425080ad0eca 0x1d6401e8761011a)) (q (w 0x80c0ef40ad807a 0xac4191814306a2 0x37625e85650aba 0x12a407181e70a61) (w 0x176409a83730a02 0x2ac06580dd0eca 0x5c3a687590526 0x2b425e85651222)))))) (q (q (q (q (q (w 0x10ca06ec025007a 0x12a4470896108ce 0x39e25e847b0a02 0x1ae05780b500d5) (w 0x1d343b280e70185 0x2b40468755004a 0x14d2046c0dd007a 0x140c3938227073e)) (q (w 0x32c33b8af50796 0x1d6414982ff144a 0x5c06e840d011a 0x159405684bd1222) (w 0x5a012c03d004a 0x441a3403d94e6 0x11ac47a408d802a 0xe5439f40ad8a16))) (q (q (w 0x3760b080168187 0x39e21484310119 0x196c300809504c1 0x5740374095845a) (w 0x1174081c54303f2 0x9425f8580822f 0xb44b380328253 0x4d62b389768267)) (q (w 0x5a09dc3710251 0x9a422441438552 0x57e134801682bb 0x22ac22f89a300dd) (w 0xea037c0250ace 0x586012856308ae 0x3fa0bfc0df01f1 0x108c50140ff844e)))) (q (q (q (w 0xbac1a782e68377 0x7ce22d873283cf 0x7e628489990b95 0x18205fc0bf002d) (w 0x5a030c34308ce 0x99c00b42038472 0x82e02580d8840f 0x5a10ac26b002d)) (q (w 0x93c00b42218b72 0x8fe12980168473 0x5a120c251002d 0xa9c00b42438536) (w 0x2ee05d8016849f 0x5a060c0c1002d 0x158400b42518abe 0x8de11b801684a7))) (q (q (w 0x5a0c2c23d0309 0xf7400b425b856e 0x9a64f5801684cf 0x5a135c9bb002d) (w 0xa9400b426f8de6 0xa364e18016850b 0x5a147c23d0575 0x95c00b41bd837a)) (q (w 0xa6e382801684af 0x5a152c2b5002d 0x28cc00b42a79116 0xaae1bb80168553) (w 0x5a15ac3fb002d 0x112400b420d841a 0xaee2298016856f 0x5a165c8af002d))))) (q (q (q (q (w 0x239c00b41b7836e 0xbbe5598016859f 0x5a17bc23d1495 0x247400b41e183c2) (w 0x6d60da801685f3 0x5a182c7eb002d 0x8f406541238246 0x96612c80168197)) (q (w 0x5a05bc0b7002d 0xa6400b42a38546 0x69e0d380168533 0x5a0b6c16d002d) (w 0x8f404e41dd83ba 0xbe0178016813b 0x5a0cac195002d 0xbf400b423d890a))) (q (q (w 0x8d611a801685fb 0x5a045c08b002d 0xcec00b41218242 0x1b60368016863b) (w 0x5a03ac075002d 0x93400b41818302 0x1260248016849b 0x5a00fc01f002d)) (q (w 0x57400b43239222 0x5761f18060802f 0x21820a4c1490475 0x1fda11dc8190706) (w 0x34407a42f785ee 0xb0c31d40d185d6 0x17dc30680d7057e 0xb0428b40038006)))) (q (q (q (w 0x1c0c47986f881af 0xcd645a8520864b 0x15ac2cd84670b91 0xce01680328677) (w 0xcfe18384a314d9 0x8fe2a0854f047d 0x7d2192c18f0649 0xc9446e82bd0202)) (q (w 0xb843c041018df2 0x7e103801e85c3 0x103421083050f01 0x6340678260860b) (w 0xd06116841084c3 0xce41a184370e55 0x117418180d8868f 0x1b1c5208a248607))) (q (q (w 0x199c36f434b85fe 0x1d5214bc4e3052e 0xd140fb434f84da 0x8fc02441e783ce) (w 0x9d440841f7842a 0x3f4055831d004a 0x85600283e7069e 0x7dc38982ff14c1)) (q (w 0x1341f380251022 0x8544078029004e 0x41c0a086d2804f 0x8cc2ff827a820f) (w 0x13dc4c2810500b2 0x7ac26e83f1020e 0x6fc34a86c914ae 0x108427f87350512))))))))) (q (q (q (q (q (q (q (q (w 0x2ac036823905fe 0x60c15e8347018a 0x9a404581dd0f1e 0x88440b87730532) (w 0x206c2a785d70b0e 0x204c12880b70092 0x9c1f387e90f5a 0x94408880f092a)) (q (w 0x16ec23d8249069e 0x203c01288110436 0x6b2013c819069e 0xc3c26f82bf0586) (w 0x105417887c904c2 0x206c11689830f1e 0x238c32f80490a86 0xd3c013881d114a))) (q (q (w 0x20443f48813101e 0x9e40c83e7004a 0x90202cc9a90161 0x43a058c25b017e) (w 0xbb413781fb0372 0x1d4090813d00da 0x20641a787ad036e 0x1b4489881a80db)) (q (w 0x207203ac027101a 0x1d400b80c58bb2 0x206c013880d0f5a 0x3f2036c81900da) (w 0x1242a782510536 0x1b405982748093 0x1d640c80251022 0x8840a182370565)))) (q (q (q (w 0x1474173410584a2 0x108c39a829d00a2 0x63c3d6820f044e 0x13c4062881a820f) (w 0x41408380c591d2 0x9440887ad102e 0x20641a78027101a 0x312082c0750ee6)) (q (w 0xd3c013880d0f5a 0x31640c80750ee6 0x9440884af101d 0x316062820f1032) (w 0x206a083c12b092d 0x31440e81070bca 0xd3c013880d0f5a 0x41403a87731032))) (q (q (w 0x1d6048806d80da 0x3160ca823f023d 0x20ac082c5d51059 0x17742f18862820f) (w 0x17941844107820e 0x14c07080f48243 0x4d411483208257 0xec209ac56707c2)) (q (w 0x154c1ea84890236 0x941a181348237 0x240c01a887a826b 0x50605c83b8806b) (w 0x1b720d6c1d10395 0x145a0dbc4e30172 0x21ec01a828b0192 0xd616381711146))))) (q (q (q (q (w 0x6e62b888b51145 0x4dc0168301004d 0xabc19881188397 0xb9c175829f0562) (w 0xaf4163874903ce 0x23fc1dd41198e9a 0x1d342a3831f0196 0x15b418c83de83bb)) (q (w 0x31c0ee855b0eb6 0x116c1a1811910f6 0x225c381865b05ea 0x15bc0e5805b0df6) (w 0x1d6c179875880b7 0x72c02d876702a2 0x1be446e87030c66 0x466065897880b7))) (q (q (w 0x188202dc05b0ae1 0x62c47b875905fe 0x1d8c01283e10eb6 0x16e0e5805b05ea) (w 0x8638380250041 0x9e01680270ea9 0x54601381370ec5 0x161456b805b08f9)) (q (w 0x4dc0a883e102b6 0x223a013c05b004e 0x16d414480cb8196 0x180421584e7118a) (w 0x54601385710e06 0x150448c81df0eb5 0x16cc294810f0bd6 0x123408884d706a2)))) (q (q (q (w 0x1d6408c8b2b0562 0x115425c85970b86 0x16c3a6847d084a 0x15c437d86c7112e) (w 0x9c0a88301004e 0x12fc2bc40278396 0xf84012855d0ace 0x54646081708223)) (q (w 0x44601381110ec5 0x32e14482b10195 0x4640b180ab12f1 0x10ac08cc5b50eb2) (w 0x32c37d8897004e 0x56e2b887030c02 0x56c04684250231 0x1804013805b0196))) (q (q (w 0x15c437d88970e06 0x9e0e582f50222 0x16e3b385db0ec1 0x23dc4ec88ff065d) (w 0x9c0b687628197 0x103459441118396 0x72c2b886fb112e 0x27c415441198222)) (q (w 0x287400582ff0306 0xb2c2cb85c309ce 0x72c02d813d0b6a 0x225c0138119054e) (w 0x9e08885710df6 0x72c246839d0195 0x15c4380867d0232 0x6ac013845b0222)))))) (q (q (q (q (q (w 0xbd408c802708b6 0x16434b40278396 0xca02ccac905fe 0xd2c37b405b8bb2) (w 0x44620c87468197 0xcaa08cc0df029d 0x178441340398072 0x56e1678828829f)) (q (w 0xad412641638baa 0x81c07e417184a6 0x74c416418b8182 0x93c0df802f02c6) (w 0x9ac0ca823f027a 0x24103818b0052 0x61c0a741638182 0x1bec512881e829f))) (q (q (w 0x10841f288290ae2 0x62e01781430eea 0x604071820705cd 0x15ac0b8818b0012) (w 0x5c60608009040e 0x1b1c2fd85b7093d 0x207c17f85710df6 0x9040d3855502e6)) (q (w 0x3041038253027a 0xf944148171020e 0x17320b1c07502c6 0x28420b8c45d0556) (w 0x15c437d88970baa 0x10842ea87848317 0x1b2441b418b8316 0x6412f80310a7a)))) (q (q (q (w 0x26f41944031909a 0xe341fb8977060e 0x135c2eb8859024a 0x195c387867b0b5a) (w 0xb1c21080310ca6 0x21843ce87810b0e 0xa24026816d0316 0x5c413581bf0286)) (q (w 0x240148195047e 0x3f4017817f018e 0x58c12b83e301f2 0x1d410380090182) (w 0x28ec04086c28063 0x200c22e81870036 0xbbc12e826902da 0x1aea07cc3e3040e))) (q (q (w 0xbc40180f90baa 0x5b409b83e305de 0x4f412040f9840e 0x53c416416384a6) (w 0xbc3d8814f8baa 0x1bac05d820302c6 0x1d401880f9040e 0x6640bb803a82e3)) (q (w 0x5c40ad403b8ad6 0xc603a803101f2 0x94c09e8a55054d 0x15640b9823881f3) (w 0x3bc0e281a50a8e 0xba0adc0e1009a 0x3c173813d029e 0x53e1678829040e))))) (q (q (q (q (w 0x81c07a804d0339 0x134440f40f581c2 0x1bec0b980f50156 0x20a42b887030c66) (w 0x25e440f40f5859e 0x225c07a81a70156 0xb3c41485710df6 0x41207ac0750062)) (q (w 0x4f4127802f01c6 0xb3c414814f01ea 0x3d6018800f00ea 0xfdc24883610249) (w 0x62c43085d710b2 0xbb2082c16d037e 0x175c42c4125843e 0x6f417c88b2829f))) (q (q (w 0x494134810f0306 0x5b40028861029e 0x116c00881050082 0x2fc2a6845508ba) (w 0xbc3fb80e101f6 0x81c007813707c6 0x19b40ad88468083 0x83c02685d5149a)) (q (w 0x116c008810505da 0x2fc2a6845508ba 0xbc3fb80e101f6 0x81c007813707c6) (w 0x1d401880f50082 0x10604087b88063 0x60207ac5e30061 0xe4c0614105849e)))) (q (q (q (w 0xf2c20c87288187 0x19f437d82ff0bf6 0xc42b88a450e02 0x49405f8256824b) (w 0x3d4017816f040e 0x2ec1018162824b 0x1dc02e415b840e 0x14029804305b2)) (q (w 0x1763d4810e8087 0x9ac082823d0056 0xcc4171804304ba 0x4f4018847b0546) (w 0x5bc092823502b6 0x10e10380f5005e 0x414015805d05c5 0x8dc12e833104d6))) (q (q (w 0x2fc05882590256 0x81c09282350086 0x5bc09e825300ea 0xae07a802f02b6) (w 0x10e2ca80f905c9 0x5bc015856b056a 0x3d40178253027a 0x8d2015c075040e)) (q (w 0xbc10385270f8e 0xac43080310bb2 0x36c070880280bb 0x2a617f80a880ef) (w 0x17603a82cf00b9 0x2c62f2818710b1 0xc409e802f0f8e 0xac03a805d059e))))))) (q (q (q (q (q (q (w 0xb3c3e3818681c3 0xbc133804281eb 0xb3c42c85e5040e 0xac02e80e101ea) (w 0x804015c0750062 0x5ac0da403190c2 0xcc0154043834e 0x1d610e885c80bb)) (q (w 0x1d42eb85e51059 0x8ea02ec05d0086 0xac070c3c10002 0x60c29582e281eb) (w 0x81c07e802903aa 0x3d2092c043034e 0x174021812507ce 0x10c01e80f480bb))) (q (q (w 0x81c0ea82ec807b 0x4141414043834e 0x69c0b582070086 0x4fc423404380ba) (w 0x11b411b803c80bb 0x69c0b580430532 0xf9c024403d840e 0x43e34043840e)) (q (w 0x8ea07ac20d0093 0xf0400087c7003e 0xac10380f50056 0x25f41e340f58086) (w 0x5cc1078439034a 0x31402882eb0b9e 0x34c1688123030e 0x1e7411d8741037e)))) (q (q (q (w 0xf410380010f8e 0x3d401583c10086 0xe5c3888836820b 0x1d0414c805110b2) (w 0x41400084210f8e 0x50c10380f505c2 0x10c01e813d005e 0x1ad2021c02b0782)) (q (w 0xbaa07ac86b072a 0xa402b4105840e 0xcc43fb80fd018a 0x6fc0718105043e) (w 0x90c12782070f8e 0xf0402183e9007a 0xa601580010056 0x374012821f097d))) (q (q (w 0x17944204057837e 0x81c02b82ea818b 0xa4012804101c6 0x1cda014c03d049e) (w 0x55c3c8877502aa 0xa42eb882c80af 0xf409e802f0086 0xf409e802f0bca)) (q (w 0x2184012805c81fb 0x20b43d080d30bc6 0x9409f882080bb 0x1e4406985d51052) (w 0xbac15e805d0bb2 0xbc1038075044e 0xa4021803d027a 0x12202ec02b01fa))))) (q (q (q (q (w 0x83404087b9004a 0x126103802b00ba 0x209a018c0311051 0x49c045885d00b6) (w 0xc202ec0250082 0x81c015805d0002 0xa4021803d049e 0x4f4083403181fa)) (q (w 0x17601e80430052 0x17441485d910c1 0x10c01e813d005e 0x3d4109405d8052) (w 0x105c2ec87450f42 0x99203ac3c11582 0x20b43c88821058e 0x15c02e802500ea))) (q (q (w 0xac01480490062 0xf409e802f0286 0x401540298086 0x1e74069898a8063) (w 0x1fb417081cf0842 0xc405583c1040e 0xa405f85130066 0x1c4131403d8056)) (q (w 0xaf40c7834d01a6 0xc1421c83590f3a 0x47c170884d0e82 0x150c12882091306) (w 0x1a41a3803d0a82 0x2fc05583c1040e 0xb401980310942 0x7c01485130056)))) (q (q (q (w 0x864499403d8102 0x1d04028869b031e 0x7c01e83e7051a 0xac01980310102) (w 0x24cc34d403d8052 0x2ac10c813300a2 0xac0c780bf0f0a 0x11d2021c029007a)) (q (w 0x10840218745132a 0xf4430878507ce 0x2fc06080ab01ca 0xa401880330176) (w 0x20ea01ec02b040e 0x2fc3c284210692 0x10e01580290066 0x61c42c825106d5))) (q (q (w 0x204103803d0086 0xe0201ec03108f6 0x63c1e281f50b8a 0x4cc348886b11ba) (w 0x1e4a021c30d0efe 0x1261a4898b01a6 0x12421082650ed1 0x10c14c808b057a)) (q (w 0x81c01580b7000e 0x20401480bf0156 0xa640704043807a 0xac103804310b2) (w 0xf42dd80310102 0x17a42eb802e8087 0x10c01583c10062 0x175c0034031807a)))))) (q (q (q (q (q (w 0xf40218031016e 0x1a5c26187368063 0x20b4099801f061a 0x2fc05585e50eea) (w 0xac01980810052 0xac01985d70062 0xcc20b88a0807b 0x113c14c87908087)) (q (w 0x4cc348886b10ca 0x81c0218775104e 0x20401480bf0156 0xac01e830d0062) (w 0xdac00b882c8087 0x9440188081040e 0x30c3af4049807a 0x20400f81870e7e))) (q (q (w 0x59434b867b061a 0xac01e80290156 0x217202ec0430092 0x110c02e87a10532) (w 0x594348886b10ca 0x2ac10380430092 0xf401580810052 0x10e0008860807b)) (q (w 0x16c02180010161 0xf401580330102 0x12600088288087 0xac018803d0086) (w 0x8ec14c814e8063 0x1f1c01983c110c2 0xf60158001040e 0x21643a089bd066d)))) (q (q (q (w 0x19ec01e8187003e 0x1f1c05581330d2e 0x401480bf0f02 0x175c420401f8056) (w 0x211c2d387950532 0x10412882070fda 0x2ac099869110d6 0x1de41e08315005e)) (q (w 0xa405f801f004a 0xba014c02b0062 0xac1e083150bb2 0x9401880291042) (w 0x5c062403d803e 0xa4410803d108e 0x940208315005e 0xac1e08031003e))) (q (q (w 0x9434c882e802f 0xf9c09d401f802e 0x94020826d07a2 0x29441740298ac6) (w 0x1de427880291042 0x1041368017003e 0x243200fc025107a 0xd243c9402f832e)) (q (w 0x105c00f82d30063 0x10e1a08016807b 0x63c06880c70931 0x18cc44b81650156) (w 0x10e443286a70d3e 0x104136803d005e 0x5c116801f004a 0x1761168498807b))))) (q (q (q (q (w 0x5c01e807181a6 0x1c4018403d803e 0x1c43c84031802e 0x10340184071802e) (w 0xbc169807115de 0xbe012804104da 0x1a9c32d81c1002d 0xf4017843910ca)) (q (w 0xe9c39b4031803e 0xa43ba8071099e 0x18cc01882eb041e 0xbc21c88650d4e) (w 0x7c012804104da 0x20ea00fc03d0086 0x211c1e08ac1156a 0x1e12014c02500b6))) (q (q (w 0x217401481ff0822 0x9b420b85e500b6 0x8b400f80250082 0xa8441d4029802e) (w 0x5c42a8025108e 0x7fc1cc401f803e 0x10413687910eea 0x6a401485a1004a)) (q (w 0x5c1168411003e 0x91c06b855a8053 0x18ac460809d10de 0x2ac02681a30c5a) (w 0x31c0668b1b01f6 0x9b4034818f00ba 0x5c11680d507ce 0x9b40ff84be805f)))) (q (q (q (w 0xa41e880250082 0xe0453283b88063 0xbac05582bd0626 0x31c2c1820f1636) (w 0x63c02e830d005e 0x1a43bc877b005f 0x104400f826d004a 0x5c11683d30052)) (q (w 0x1e543cb802e807b 0x1a41e9803d0062 0x8b40d4826d004a 0x7e014801f002e) (w 0xa606d8245013d 0x20ea017c26d0251 0x1dda018c4170152 0x19e403982ff0682))) (q (q (w 0x13c402b84810d6e 0x11ec020801706e2 0x9e42c08395082e 0x238c08184390a86) (w 0xf942b3802504da 0x4a42b7801f00da 0x1b41f2826d0062 0x1ca2018c56f003e)) (q (w 0xdc417f84f1010e 0x1cfc3a285810e72 0x5c2f280310e76 0xf94012804104da) (w 0x15bc00f806d0ace 0x1de445e87768063 0x5c11384f105d6 0x4a413680250082)))))))) (q (q (q (q (q (q (w 0x7c03683e504da 0x22f441d403d8ade 0xf44238a5105d6 0x2141368025002e) (w 0xf4289802e807b 0x15bc00f806d07ca 0xf94094402f8062 0x9b42b7801f00da)) (q (w 0x1b0c0bd80588087 0xdfc0a440578ce2 0x26ac02a81b30392 0x43c0f1805700b3) (w 0x151c147827d0052 0x89c59282ed05d6 0x47405982f70086 0x5c20b8031005e))) (q (q (w 0x1684012804104da 0x7c036856707ca 0xc3c361402f8ade 0x43c0f180590ce2) (w 0xa3c13e82f70052 0xbac08e80b30a8e 0x89c01e8b2505da 0x10413680170a26)) (q (w 0x159c1f285a1004a 0xa62b7801f00da 0x6cc049837f0105 0xc602a81b10446) (w 0x13c417f824b0ee9 0x10408b8371103e 0x10c2c08567002e 0x9b40178b25004a)))) (q (q (q (w 0x15bc00f806d07ca 0x1d140bd8a16805f 0xbc423883b0c06 0x5c01280430052) (w 0x1b1446e82f28053 0x27da017c7bf05ba 0x8401ec42d0742 0x20843bc81351346)) (q (w 0x5c012824b005e 0x7c03683e50052 0x542010c2ff0ade 0x156c3bb86530522) (w 0x1e4c24882c7085a 0x1bc4d18a1d08d2 0x841fc881f026a 0x9b42c08029002e))) (q (q (w 0x15bc00f806d07ca 0x7e02180290bb2 0x1b14010c8dd0145 0x27bc41c89910d9e) (w 0x1b412a884510a2 0x9400b801f0066 0x5ec1a5401f8ade 0xd6c29940298a42)) (q (w 0x2bac27685c30083 0x15ac4a181930036 0x1ec425480251052 0xa2021c5010676) (w 0x15c438186fb0c02 0x1d5a014c0251052 0x20ac1e080290056 0x2032014c81f0086))))) (q (q (q (q (w 0x9441480290002 0xae11281e88053 0x82a021c0e305d1 0x2cdc401405587c6) (w 0x1b943388017003e 0x16600980578d62 0x24fa02ec01703c1 0x179c090406f802e)) (q (w 0x1ce2b5827280e3 0x18203ac5690159 0xe9407f40618ad6 0x20e1f183028103) (w 0x9fa042c2d11521 0x15ac0ae4087804a 0x19e16a80668117 0xa5a018c0050061))) (q (q (w 0x38c01d409383a2 0xe03480028077 0x29d204ec54b0235 0x9da04fc2ff06ba) (w 0x237c3f840a5824e 0x1bea056c495139e 0x15c17f85710196 0x15e338801702f6)) (q (w 0x1b9402b801f1005 0x2c610783be80af 0x2bc428085510ae5 0x9400f875a816f) (w 0x13c01c81a08177 0x7ca01cc6770c5a 0x4048404f87c2 0x3061448130817f)))) (q (q (q (w 0x764061c0e702cd 0xd6c2da40c58562 0x19f41b485908197 0x7c02440d191ba) (w 0xc602f80308093 0x17e1e4836f078d 0x2ac05980c30ee9 0x1f403a881f12f2)) (q (w 0x15c437d88970f62 0x176c416805d062e 0x30e41385e11056 0x208402e8515103d) (w 0x20ac2ed882d0186 0x127a02ec8270bc2 0x8142da84d705fe 0x207c37d86c702f6))) (q (q (w 0x30e3ab80170ae2 0x1c0a01fc56b007d 0xa2400b85710592 0x1d5c06182b10eea) (w 0x35e2b583d88187 0xc0bc8a470371 0x8b40c7855b0502 0x1c0c30086330cb6)) (q (w 0x33e06480cf0ae2 0x1ec441180d70f22 0x38e1e080291042 0x180407181690ee9) (w 0x196c22885710e06 0xa441085710e06 0xa400b87568053 0x1243ab40299056)))))) (q (q (q (w 0x41c014880d0093 0x7e2014c05d0186 0x248c2d7828506b6 0x176129859509ce) (w 0x166004800f00b1 0xc841f780db035d 0x24c19a40c380c2 0x9c43bc8a230ae2)) (q (w 0xac00d810f11b2 0x1ddc02c818502f6 0x23141a68595010a 0x139c2da836301f2) (w 0x16d407c840d042e 0x15ac02c803f09ce 0x119c57880c28127 0x15bc02b8093002a))) (q (q (w 0x20ba049c1930b2a 0xaf40e3818f166e 0xf0c14940c393e6 0xa06dc82f118a) (w 0x67c01b81750192 0x13cc10781f5094e 0x2374319852f0a6e 0x196c2ad818f0df2)) (q (w 0x32a01bc5710e06 0x20c43c98037007e 0x15bc26080db05e6 0x2374381863309ce) (w 0x11bc00585710df2 0x1640c980c308ce 0xb404880930032 0x6601485e70bc6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,262469282558110257122470051844),(3,138555177050236),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1253428),(12,631425893486001160090448502837),(13,140200551743609),(14,1135026966690889852),(15,2039961),(16,15976740412759605026869),(17,15436669071),(18,2040039),(19,2072801),(20,15033376864),(21,8892393596405767504012),(22,2072663),(23,69825901404213),(24,779209607222534277),(25,1015895),(26,6288309586583523405447803026251796),(28,228702982275079),(29,9408839397120100630690),(30,8892344071655420829849),(31,9408979020803177160866),(32,8892402629996522873008),(33,1148521270885056674),(35,74357461301979076927676551),(36,15033172055),(37,1148536666665394383),(39,9187564039927376830671),(42,1148541614467702937),(43,9798992004),(44,1335420),(45,8523620439),(46,77078356160951920163569716),(47,188022327468054),(48,1148544363515281623),(51,72544072572557683256926340),(52,67),(53,4612163433526550913045),(54,117658012811350),(55,8456732724),(56,136347025940567),(57,1148549861811642583),(58,1148557008704299215),(59,9150553418602596302968),(60,8892267488468435869836),(61,8892371093253319286929),(62,1148557008704086178),(63,8301967182757513912470),(64,1085480220675416200),(65,1148541614467686553),(66,1148555360443703471),(67,9408965514404019552462),(68,7969700589106730508421),(69,9408875429215923265689),(70,131956026753228),(72,14362288214),(73,42374274412028724035581327057437532272),(74,1072093856863950729423712567300),(75,186925366157389),(76,99143944944950097314693188),(77,10404368998033204142103),(78,621515421257923492424391000279),(79,56631627538454),(80,136347495342100),(81,15976492714780099649589),(82,74055598628810863773212829),(83,139102986592444),(84,55531847516177),(86,463926292795146276),(88,1333162803259154440),(91,631423777865821336993803911302),(92,1787965339506745350),(93,2039910),(94,9408852905719623761991),(95,1753209),(96,990878240020267069),(98,77078356160951369401082004),(103,309521583738562072927917039639),(104,583993165567176474463332624791384518344708),(106,5838880775),(107,9408924963310440538269),(108,1148541614467711129),(110,140204444549172),(112,139654621020247),(115,1139542661952815261),(128,1697997262150230086),(131,139654889996409),(132,6936691930377139413132),(133,72845897996400045136781460),(136,85772108308573),(137,8892253978219175354504),(140,8191322747111201783961),(147,105014904504479),(151,549711874340248885204465402004),(154,136904298946775),(155,139103322169497),(160,14648246068980654448646),(165,563012082942648373),(169,9335133486166498844693),(175,16711622708),(176,1148554810285105371),(182,136904298913844),(194,11074043957),(201,1148557009375387855),(204,9408924967162288111778),(205,3911115110478472429574),(212,69824827244575),(214,1603336997245001773),(215,1148538315932745878),(219,2515296122367639844615600843431942),(221,9408924948468644200607),(223,103915527094324),(227,66524614664230),(230,103915527094429),(235,860291443549528221),(237,4381522934052627903213456376086673),(242,855780697901908125),(246,9408956492909435781240),(247,9150598491985956544632),(248,77078097884006441846825117),(254,6789117975588439728263),(255,1085468676138983581),(264,1783483730447704081),(277,9150598493085333971064),(279,59380406648885),(280,16913186940),(282,1139543209225240628),(304,170427658002439),(320,1387177408264028205),(323,631406246116890438914400272505),(329,6778429460),(330,1148550411634589855),(338,1148557009375043636),(347,1148550408479981620),(348,68727597146132),(349,9408979020801566326836),(354,170432825565231),(358,139652339056761),(362,1966243),(363,69823657410009289765077124),(365,9150125525504128057352),(376,170980971159605),(382,16912449588),(391,56631627259924),(397,8191327264457945718919),(401,136905708339252),(402,207264854622270),(409,1148544913673773246),(413,140203706245335),(415,767589927709886157148872302654),(416,8389042205),(420,56631627579479),(425,609136020532996765649315479700),(426,1013428126947205273),(431,169882935926881),(442,9408947495606255190178),(448,1535784102480298022),(451,15053101672080754704428),(473,1144000075715223573),(481,1035913683047718933),(485,180326417072145),(489,3557179397),(505,1085491220020134093),(511,131951596904569),(512,138554572472441),(520,68723033915421),(522,59380540940341),(525,1148550411634614491),(529,132503634845858),(538,1540300898462031959),(541,74962293160181413769896056),(550,5030587289350263811487800436637816),(552,170431214952470),(568,140203907473567),(571,1842008535035191302),(588,56630687711254),(589,74961702841846459052318840),(594,1544791301735039014),(595,66527836299286),(596,1148550411634221218),(597,1148557009576755357),(600,11438125366457567526965),(602,1013428677844246687),(612,76473561187221734788710557),(613,9298172442373052661881),(632,1148519071861719197),(634,9076811514592278274198),(637,13503521126143398363182),(638,123709958062285),(653,423386197084389398),(656,169331569164341),(659,139654621692001),(662,196819494412375),(685,170431215026229),(705,1787976885251268612),(708,5111704542923278284822045606903944),(719,9113547359708362563741),(730,139104060407996),(737,139104395952301),(743,140203706269886),(764,1842008532686258180),(768,3547445),(771,124826092160020613624643610),(793,3547433),(795,1783483730447679532),(808,1387164214594281522),(813,3547447),(826,66527366201397),(829,3481929),(830,3514697),(834,14610298737421724516418),(850,51177427936563469212387987540404125700),(860,3514721),(867,3416421),(872,186925366157403),(891,1878056574514593845),(899,1117012568181407864),(910,9150292209824074612856),(921,8892344075504718643407),(933,1148550408748392593),(936,423386197889818655),(991,195719982784565),(992,26296571781038489540403204),(1025,1116972980930379896),(1082,140203706269907),(1085,170428463489046),(1090,1612349146651205702),(1099,3416405),(1108,139104060145843),(1118,105010273493045),(1122,139104395829405),(1125,306273915075067924),(1128,3514709),(1129,138548666441821),(1134,3383655),(1142,169328817643556),(1148,13209264933140576059430),(1175,8191210155471250104470),(1189,1333121018595950600),(1212,22817841172),(1230,1085491220154351823),(1233,1085491219751690447),(1234,1013431976647655581),(1235,1013430327178879133),(1261,227056064118871),(1270,139654890127481),(1271,16912449605),(1273,1148557008100319422),(1275,1013430876867526809),(1276,140204712845471),(1278,9150589481488032718968),(1281,140200350449823),(1284,1135043453593198689),(1293,139653010104420),(1298,27985223772),(1300,9298163434072474353694),(1308,15053020599040051101762),(1309,1148550411634589886),(1324,9335169515514481582200),(1344,9076798001593969721415),(1348,8080520668436440973452),(1371,6789108968389319204997),(1378,226504764604424),(1380,186923755470868),(1381,119688342168844044039979074),(1383,138554572218465),(1388,9408852905719624155286),(1389,1085491220154261661),(1400,1148555360108077278),(1401,1148550411030347951),(1404,1148550411231813822),(1409,131951596871777),(1414,139104060407965),(1435,139096341913653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x17400584670331 0x64c2b58019054a 0xb4048809300b2 0x6601485e70bc6) (w 0xfc25480410b69 0xcec005803789ce 0x179c04980190a02 0x16401680910326)) (q (w 0x4200cc0290bc6 0x64c280833b006e 0xa1c0c2802a806f 0x16d4454811506c6) (w 0xcf4273805d118a 0x15ac2ca808513f2 0xf0c564402b807e 0x31c0d78307110a))) (q (q (w 0x196c44b88dd04be 0x15c438186fb0df2 0x19d4417403f845a 0x170c2068429007e) (w 0x66427982bd0576 0x44233833b13e6 0x1400681930056 0xb40488019006e)) (q (w 0x1601485e300b2 0x3638180210df1 0x663cf8a290529 0x1bdc0d68261036d) (w 0x1b1c0bd8293093e 0x1bec41c89ef0cb6 0x741a685710e06 0x8b44028a3b08d6)))) (q (q (q (w 0x7611885010676 0x17e424f8357070d 0x2bc0c686c7144a 0xa4c0e386fb016a) (w 0x20e44f7817b0ae2 0x7415e801b0386 0x8c403788050032 0x15c400688388033)) (q (w 0x21440378019108a 0x142f185e70bba 0x2cdc50d40058052 0x1d9c0028107002e) (w 0x1601485dd000a 0x360028b030051 0x2b3c41a8b37002d 0xa42f38005001a))) (q (q (w 0x196c0c788f8800b 0x3637c88dd0e06 0x3200cc0270009 0x196c1638325067e) (w 0x643b2401d8e06 0x1cc041808c8043 0x40406380bc8053 0x64200402b894e)) (q (w 0x2fc0028029005b 0x1d92014c01913da 0x2fc00c89ed00aa 0x2fc02a83ff000a) (w 0xa4002801913da 0xec16980308053 0x19c04683ab0666 0x1541f180d90106))))) (q (q (q (q (w 0xa4016845d05aa 0x1400c89ed017e 0x5400880568053 0x154045800b8016) (w 0x2a00ac0830023 0x117457c85cd0b36 0x156c3ad402d8ad6 0x1c0c32d802d057a)) (q (w 0x1401480110ae2 0x17342a9802a8023 0x11742e784f30ad6 0x156c15e802b800a) (w 0x15c4381865b0eb6 0x2fc00280110106 0x31c43a8ad88023 0x34131830709e6))) (q (q (w 0x196c22e818f0202 0xba2006c75b0e06 0x16743dc8423037e 0xa457985cd0056) (w 0x142b8856b08ba 0xac15e800c8057 0x4400b80050ae2 0x117405f400d817e)) (q (w 0x14014800d1476 0x12ec0228ad88023 0x140443a8569016e 0xae22e8af10aa2) (w 0x2c1d084eb0a65 0x89405f802b0632 0x106c008801b05a2 0xa40068501000a)))) (q (q (q (w 0x240078056801b 0x17543b340098026 0x34008c021001f 0x132c2ea82cc8027) (w 0x6e00c800507c6 0x218c422801d0f3d 0x17541a08784803b 0x762b88019003a)) (q (w 0x3400d8119001a 0xb342ea82308043 0x100c010402b8032 0x122c27e800b134a) (w 0x14009801b1346 0x4e006802b0052 0x21143cf82c70ab5 0x33c228402190c6))) (q (q (w 0x175442a88470f42 0x15c4381865b0042 0x64002801308be 0x4e006802b0782) (w 0xd5406f80230299 0x2c4d28403003a 0x6c4d1848b09fa 0x14006802b0052)) (q (w 0x740078764803b 0x12c2007c00d0032 0x1c0c32d80210baa 0xaf4007845f0ae2) (w 0x64002802b0026 0x5c008400f801a 0x3e006800f0027 0xba414485211071)))))) (q (q (q (q (q (w 0x642b887030c02 0x1440588838803b 0x18cc00e82270e86 0xa400c85710e06) (w 0x1e0c0598034803b 0x12d44fb879f085a 0x31c27a800b0742 0x1a400e82bd10f6)) (q (w 0x196c007856d10a2 0x268c2b887030c02 0x1401484cb0056 0x3400c88630022) (w 0x269c01e800a801f 0xecc15c40199346 0xac00d80190f0a 0x1400680110052))) (q (q (w 0x34009800f0baa 0x361d0800a800b 0x3e21e81410d09 0xa02008c0b90d49) (w 0x5c3ac4013845a 0x7603185888037 0x20da010c1450259 0x4d40064023861e)) (q (w 0x12c04e8086801b 0x940b0845d0912 0x1ccc006402987c2 0xf8422e80290912) (w 0xa6017875a801b 0x242e181270991 0x9401487588057 0x1d9c25581108053)))) (q (q (q (w 0xa4469840d0aba 0x29401540298eae 0xae00485c30562 0x170c46281ed0331) (w 0xa43b1402d8012 0xd62b680468053 0x1d8201bc5d710c1 0x9c00387670bae)) (q (w 0xa42068763001a 0x4d41f9800a800f 0x1c1f0840d009e 0x232a003c0290ec6) (w 0x103417f822d02a6 0x10643c0885f0562 0x2e414883702f6 0x2a02006c1530525))) (q (q (w 0xc9c1d68029880a 0x28e41b3838f0e0e 0xe412f8477018e 0x1b1c098865b0cfa) (w 0x127c05586cf0d9a 0x1a420682ff0526 0x10643c0817b109a 0x1054421856d045a)) (q (w 0x135c430879d058e 0x2314586802d0056 0x20dc20c87810562 0x20a4206885f0016) (w 0x217a005c829082e 0x2c00381370842 0x661f180188057 0x217c426814b106d))))) (q (q (q (q (w 0x6442c81370077 0x2c0158781007b 0x5401b400b800e 0x6442c813710be) (w 0x1c00f800a802b 0x2e0048126800f 0xdd200cc0090399 0x24211402b8012)) (q (w 0xfe00482b6806f 0xb5a020c0090951 0x2409740458012 0x12e00481f0808f) (w 0x13c2027c00900f9 0x2411a40558012 0x16600481fe80af 0x76a02ec0090215))) (q (q (w 0x240eb40678012 0x1ce00481ba80df 0x35a021c0090085 0x240f2407d8012) (w 0x1e0405980a08013 0x210c01788368107 0x2162938828805f 0x217c06288bd106d)) (q (w 0x21e041856b1086 0x179404380ab0045 0x21442188591052 0x21e4fe844c8047) (w 0xb60c98a590059 0x7b401582ad0039 0xb42b582270226 0x3a00ec0f301e2)))) (q (q (q (w 0x120417d83110616 0x19ec35c83cb065a 0x194c32b8659112e 0x3e0ac839500a2) (w 0x68400981790005 0x120435e86330c02 0x114413081390192 0xe540ac800f0ab6)) (q (w 0xe116818f00a2 0x1d04113801d00a9 0x200400383c10006 0x1d8c03e879d109a) (w 0x3e041802d10be 0x19e1a983af00cd 0x44c0f6831b0e0d 0xaa045c71d01da))) (q (q (w 0x3a4018811303da 0x154045806700ee 0x1840018741044e 0x1e74016885f001e) (w 0xbc430856b00fa 0x213440080070782 0xe42180830ec6 0x3e0fe8ab71005)) (q (w 0xe41480030045 0x8e22882f1106d 0x1d8c04180150005 0x20dc073800c8007) (w 0x20c001804f00ea 0x216441480851412 0x5606f8086801b 0x20a4015c0a9106d))))))) (q (q (q (q (q (q (w 0x1c74544402f800e 0x1bc005803500c6 0x27f43838015075a 0x3c00c81088017) (w 0x19407780f300f2 0x89c0058113074a 0x1d02007c0df00f6 0x1d8c003800f0056)) (q (w 0x3404188290006 0x1c7400c8020801f 0x1940298079011e 0x2c0228113074a) (w 0x37c03d82270112 0x2c01787408017 0x340018083001e 0x2b2c2e3400b8ec6))) (q (q (w 0x1b8c04c84fb0722 0x4c40538028801f 0xe3c52c8707064e 0x19cc063800f06ce) (w 0x2e423b82c504be 0x194c33b871b0156 0xbfc51282930072 0x8b4163844502f6)) (q (w 0x23140168861106e 0x200400383c10562 0xc2b684a1109a 0x3da007c0830a26) (w 0x252c018804d00ee 0xa24035801d0086 0x23b431680ab0e82 0x289414980a906be)))) (q (q (q (w 0x10402a883702f6 0x213400385d910c2 0x217c3b180830006 0x34005879d001e) (w 0x20c3b1803d1052 0x1b3c36980a28007 0x1d6c3ac87bf144a 0xc01280070eba)) (q (w 0x2062001c003003e 0x126a003c0030066 0x1132005c3390736 0x1c440c400d95b6) (w 0x1942007c8590006 0x1c116883706be 0xc344ed8ac4802b 0x218200cc39500a2))) (q (q (w 0x76001881900b6 0xb4c039859f0095 0x8621c84430f3a 0x1043a080191085) (w 0x1d4200cca030e96 0x210c02082e9057a 0x643ce80d30046 0xa443c0800f0042)) (q (w 0xc40c801d000e 0x11a003c0150512 0x9c01d400f821a 0x5642c80071052) (w 0x3e115800f0e0d 0xba431b82890021 0x97c00982bd0582 0x624353865b0c02))))) (q (q (q (q (w 0xcc116851b078e 0x2344368809a8023 0x1944322864d0c0e 0x6a42c382c1106e) (w 0x10e400885830c22 0xcc208878115b6 0xf4c400884d01aa 0x1c41480031032)) (q (w 0x84416d4013845a 0x442c180510026 0x10443c08adb0872 0x200442680d50066) (w 0x20a4001881907a6 0xba2008c22d000e 0x4414480c1028e 0x2c02e800f15b6))) (q (q (w 0xcc11684110f02 0x1c41480031032 0xdc16f892e8023 0x135c11788368027) (w 0x66a00cc5030a66 0xe0425283b5086a 0x1fc004401d861a 0x1264066801d057a)) (q (w 0x4c00c8843031e 0x7bc241848706ce 0x16406a884d081a 0x1c41484110f02) (w 0xc40c8033045a 0x3c04087408013 0x3c4004800b0022 0x10443c0805901e6)))) (q (q (q (w 0xcc11680071052 0x2600188190ec6 0x10b40f7822b1339 0x3ac004400b8876) (w 0x218407080590016 0x10443c080150ec6 0xcc11680071052 0x32004c0031032)) (q (w 0x2e23282d308e2 0x1b4402f80970d09 0x2e404a869b0d4e 0x20dc0bd8293015e) (w 0xf4c019884d1002 0xc40c822d01aa 0x34c005879c801b 0x1e0400a800d018e))) (q (q (w 0x2064019822d0822 0x2400388290006 0x2600f875c800f 0x1d52005c01f0eb1) (w 0x644068400d80da 0x2d405686c50d9a 0x5ec3df8495015e 0x2c1a4829305fe)) (q (w 0xcc00380090176 0xe0028003001a 0x1e00180170ea9 0xfa004c00302bd) (w 0xc3e0400b8006 0x4600180dc801f 0xbf2009c00302d9 0xc02b40158006)))))) (q (q (q (w 0x7600183228033 0x6a00bc003002d 0x4c3b140038006 0x6e00287628027) (w 0x6400a401f802e 0x5c00487610bb2 0x5c3ab4015803e 0x12fc00e4015802a)) (q (w 0x542898567004a 0x7c2b7800d003e 0x34024805b001b 0x1400b8012801b) (w 0x4002c00d000e 0x400b87628003 0x225c00789788003 0x2b4369842102fa))) (q (w 0xcc296809f0692 0x1400180bb031e 0x1d9a000c0690002 0x12fa000c001002e) (w 0x4401280090016 0xb80010036 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h20 h27 h28 h32 h36 h41 h42 h44 h52 h58 h59 h64 h80 h96 h106 h114
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1166 85),(R u101 Z2310 101),Z3339⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),(R Z2457 u44 44),Z3661⟩,⟨Z619,(R u42 (R u36 Z1727 36) 42),Z2837,Z3863⟩,⟨Z926,(R u101 Z1995 101),(R Z3103 u128 128),Z3958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1218,(R u42 Z2348 42),Z3470⟩,⟨(R u65 Z437 65),Z1532,Z2594,Z3719⟩,⟨Z680,(R Z1814 u100 100),Z2888,Z3885⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2051,Z3158,Z3980⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1305,Z2388,Z3543⟩,⟨Z499,(R u27 Z1566 27),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3773⟩,⟨Z762,(R u101 Z1894 101),(R u121 Z2930 121),Z3915⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,(R u64 Z3221 64),Z4009⟩⟩,⟨⟨⟨Z286,Z4166,Z286,Z286⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2416,Z3598⟩,⟨Z547,(R u96 Z1643 96),Z2776,Z3820⟩,⟨Z830,(R u101 Z1939 101),(R u121 Z2979 121),(R Z3936 u12 12)⟩,⟨(R u85 Z1109 85),Z2255,(R u64 Z3275 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4101,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),(R u101 Z2322 101),Z3412⟩,⟨Z385,Z1500,(R Z2482 u128 128),Z3668⟩,⟨Z645,(R u36 Z1770 36),Z2841,Z3870⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z2000 101),(R u57 Z3111 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1231 u84 84),Z2365,Z3495⟩,⟨(R u65 Z450 65),(R u96 Z1538 96),(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨Z697,(R (R u36 Z1841 36) u52 52),Z2897,Z3896⟩,⟨(R u21 Z1046 21),(R Z2058 u100 100),(R u64 Z3172 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1313 u58 58),Z2395,Z3566⟩,⟨(R u27 Z524 27),(R Z1577 u32 32),(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨Z767,(R u101 Z1901 101),(R u121 Z2934 121),(R Z3919 u12 12)⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3258 u128 128),Z4013⟩⟩,⟨⟨Z290,(R u96 Z1433 96),Z2421,Z3610⟩,⟨Z599,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2794,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),(R u121 Z3036 121),Z3940⟩,⟨Z1128,(R (R Z2270 u100 100) u106 106),(R u64 (R Z3288 u32 32) 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1188 20),(R u42 Z2335 42),Z3445⟩,⟨(R Z404 u80 80),Z1519,(R (R Z2487 u80 80) u128 128),Z3707⟩,⟨Z654,(R u36 Z1775 36),Z2855,Z3875⟩,⟨(R u20 Z946 20),(R u36 Z2022 36),(R u57 Z3124 57),Z3972⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4142 u114 114),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),Z2375,Z3514⟩,⟨(R u42 Z477 42),(R u96 Z1542 96),Z2639,Z3756⟩,⟨(R Z720 u80 80),(R u37 Z1879 37),(R Z2907 u128 128),Z3904⟩,⟨(R u85 Z1060 85),(R Z2112 u106 106),(R Z3206 u128 128),Z4000⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4158,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z1337,Z2402,Z3572⟩,⟨Z530,(R u96 Z1588 96),(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨(R Z774 u80 80),(R u37 Z1908 37),(R u121 Z2939 121),(R Z3926 u12 12)⟩,⟨(R u21 Z1085 21),Z2205,(R Z3262 u128 128),Z4036⟩⟩,⟨⟨Z308,Z1447,Z2428,Z3645⟩,⟨Z607,(R u37 (R u1 Z1666 1) 37),(R Z2804 u114 114),Z3837⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3948⟩,⟨(R u21 Z1133 21),Z2276,Z3321,(R Z4087 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,(R u20 Z1201 20),(R u42 Z2342 42),Z3458⟩,⟨(R u1 Z414 1),(R Z1526 u32 32),(R (R Z2562 u52 52) u58 58),Z3713⟩,⟨(R Z669 u69 69),Z1808,(R u64 Z2874 64),Z3881⟩,⟨(R u20 Z992 20),Z2035,(R u121 Z3138 121),Z3976⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4146 u114 114),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1271 121),Z2382,Z3522⟩,⟨Z486,Z1546,Z2645,Z3762⟩,⟨Z743,(R u101 Z1889 101),(R u57 Z2923 57),(R Z3910 u114 114)⟩,⟨(R u85 Z1066 85),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R Z3210 u128 128),Z4004⟩⟩,⟨⟨⟨Z261,Z4162,Z261,Z261⟩,(R u27 Z1355 27),Z2412,Z3578⟩,⟨Z539,(R Z1605 u91 91),Z2764,Z3792⟩,⟨Z786,(R u37 Z1914 37),(R u121 Z2944 121),(R (R Z3932 u12 12) u114 114)⟩,⟨(R u85 Z1105 85),Z2219,(R u64 Z3267 64),(R Z4042 u114 114)⟩⟩,⟨⟨Z334,(R u21 Z1462 21),Z2434,Z3654⟩,⟨(R Z614 u80 80),(R u101 (R u65 Z1703 65) 101),Z2824,Z3858⟩,⟨(R u20 Z897 20),(R u101 Z1985 101),(R Z3099 u128 128),Z3954⟩,⟨(R u85 Z1156 85),(R u37 Z2290 37),Z3327,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),(R u101 Z2311 101),Z3341⟩,⟨(R Z352 u69 69),(R u85 Z1490 85),Z2462,Z3663⟩,⟨Z621,(R u42 Z1729 42),Z2838,Z3864⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1996 101),(R Z3104 u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1222 96),Z2353,Z3488⟩,⟨(R u65 Z441 65),Z1533,Z2613,Z3721⟩,⟨Z681,(R u36 Z1819 36),Z2889,Z3886⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2052,(R u64 Z3161 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1310 u28 28) u58 58),Z2389,Z3545⟩,⟨Z502,(R u27 Z1570 27),(R (R (R Z2699 u84 84) u100 100) u114 114),Z3774⟩,⟨Z763,(R u101 Z1895 101),(R u121 Z2931 121),Z3916⟩,⟨Z1076,Z2188,Z3227,Z4010⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2417,Z3601⟩,⟨Z556,(R u96 (R Z1653 u80 80) 96),Z2777,Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),(R u121 Z3026 121),(R Z3937 u12 12)⟩,⟨(R u85 Z1110 85),Z2256,(R u64 Z3276 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),Z2325,Z3415⟩,⟨(R Z400 u80 80),Z1506,(R (R Z2484 u80 80) u128 128),Z3670⟩,⟨Z647,(R u36 Z1771 36),Z2849,Z3871⟩,⟨(R u20 Z943 20),Z2009,(R u57 Z3112 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2369,Z3508⟩,⟨Z459,(R u96 Z1539 96),(R (R Z2619 u52 52) u59 59),Z3746⟩,⟨Z703,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2898,Z3897⟩,⟨(R u21 Z1048 21),(R Z2060 u100 100),Z3178,Z3997⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,(R (R Z1314 u28 28) u58 58),Z2399,Z3568⟩,⟨Z525,(R u96 Z1582 96),(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨(R Z771 u80 80),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),(R Z3920 u12 12)⟩,⟨(R u21 Z1081 21),(R (R Z2196 u41 41) u59 59),(R Z3259 u128 128),Z4014⟩⟩,⟨⟨Z291,Z1436,Z2425,Z3612⟩,⟨Z601,(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2795,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R u121 Z3037 121),Z3942⟩,⟨Z1129,(R (R Z2271 u100 100) u106 106),Z3317,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4127,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1189 20),(R u42 Z2336 42),Z3449⟩,⟨(R Z405 u80 80),Z1520,Z2488,Z3708⟩,⟨(R Z665 u69 69),Z1782,Z2859,Z3876⟩,⟨(R u27 Z954 27),(R u36 Z2028 36),Z3129,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4143 u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2376 u106 106),Z3515⟩,⟨(R u42 Z478 42),Z1543,Z2641,Z3757⟩,⟨(R Z723 u80 80),(R u37 Z1880 37),(R Z2909 u128 128),Z3905⟩,⟨(R u85 Z1062 85),(R u42 Z2135 42),(R Z3207 u128 128),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,Z1338,Z2406,Z3574⟩,⟨(R u27 Z531 27),(R u96 Z1589 96),(R u101 (R u85 Z2745 85) 101),Z3786⟩,⟨(R Z775 u80 80),(R u37 Z1910 37),(R u121 Z2940 121),(R Z3927 u12 12)⟩,⟨Z1102,Z2214,Z3263,Z4037⟩⟩,⟨⟨Z309,(R u21 Z1449 21),Z2429,Z3651⟩,⟨Z611,(R u37 (R u1 Z1672 1) 37),Z2806,Z3840⟩,⟨Z883,(R u37 Z1971 37),Z3092,Z3951⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3322,(R Z4088 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1206 u32 32),Z2345,Z3463⟩,⟨(R u1 Z417 1),(R u96 Z1527 96),(R (R Z2563 u52 52) u58 58),Z3715⟩,⟨(R Z670 u69 69),Z1809,Z2875,Z3882⟩,⟨(R u20 Z995 20),Z2045,(R u121 Z3143 121),Z3977⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4147 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1282 u91 91),Z2383,Z3524⟩,⟨Z488,Z1551,Z2646,Z3763⟩,⟨Z747,(R u101 Z1890 101),(R u57 Z2925 57),Z3911⟩,⟨(R u85 Z1068 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3211,Z4006⟩⟩,⟨⟨⟨Z262,Z4163,Z262,Z262⟩,(R u27 Z1358 27),Z2413,Z3579⟩,⟨Z542,(R u96 Z1633 96),Z2765,Z3810⟩,⟨Z792,(R u101 Z1933 101),(R u121 Z2945 121),(R Z3933 u12 12)⟩,⟨(R u85 Z1106 85),Z2220,(R u64 Z3269 64),Z4043⟩⟩,⟨⟨Z335,Z1470,Z2435,Z3656⟩,⟨(R Z616 u80 80),(R u42 (R u36 Z1723 36) 42),Z2829,Z3859⟩,⟨(R u20 Z898 20),(R u101 Z1986 101),(R Z3100 u128 128),Z3955⟩,⟨(R u85 Z1157 85),(R u37 Z2291 37),Z3328,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u101 Z2317 101),Z3399⟩,⟨Z353,(R u85 Z1493 85),Z2463,Z3665⟩,⟨Z622,(R u42 Z1732 42),Z2839,Z3866⟩,⟨(R (R Z933 u84 84) u114 114),(R u101 Z1997 101),Z3105,Z3960⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1223 96),Z2358,Z3489⟩,⟨(R u65 Z443 65),Z1536,(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨Z694,(R u36 Z1822 36),Z2891,Z3892⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2053,Z3167,Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1311 u28 28) u58 58),Z2392,Z3563⟩,⟨(R Z510 u106 106),(R u27 Z1571 27),Z2700,Z3775⟩,⟨Z765,(R u101 Z1896 101),(R u121 Z2932 121),Z3917⟩,⟨(R u21 Z1077 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3231,Z4011⟩⟩,⟨⟨Z288,(R (R u27 Z1367 27) u59 59),Z2418,Z3602⟩,⟨(R Z559 u91 91),(R (R u96 Z1654 96) u128 128),Z2778,Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R u121 Z3027 121),(R Z3938 u12 12)⟩,⟨(R u85 Z1111 85),Z2259,(R u64 Z3278 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,Z2329,Z3427⟩,⟨(R Z401 u80 80),Z1507,(R (R Z2485 u80 80) u128 128),Z3689⟩,⟨Z648,(R u36 Z1773 36),Z2850,Z3872⟩,⟨(R u27 (R u20 Z944 20) 27),Z2011,(R u57 Z3117 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2370,Z3509⟩,⟨(R u42 Z466 42),(R u96 Z1540 96),Z2626,Z3749⟩,⟨(R Z718 u80 80),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2904,Z3899⟩,⟨(R u21 Z1050 21),(R u121 Z2102 121),(R Z3183 u58 58),Z3998⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,Z1335,Z2400,Z3569⟩,⟨(R u27 Z528 27),(R u96 Z1583 96),(R u37 (R u21 Z2720 21) 37),Z3782⟩,⟨(R Z772 u80 80),Z1905,(R u121 Z2937 121),(R Z3921 u12 12)⟩,⟨(R u21 Z1082 21),Z2201,(R Z3260 u128 128),Z4015⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1439 96),Z2426,Z3613⟩,⟨Z605,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2799,Z3833⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),(R u121 Z3039 121),Z3944⟩,⟨(R u21 Z1130 21),(R (R Z2273 u100 100) u106 106),Z3318,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z1194 20),(R u42 Z2340 42),Z3454⟩,⟨Z406,(R Z1523 u32 32),(R u57 Z2490 57),Z3710⟩,⟨(R Z666 u69 69),Z1785,(R u64 Z2861 64),Z3878⟩,⟨(R u27 Z956 27),(R u36 Z2029 36),(R u121 Z3132 121),Z3974⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4144 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2377 u106 106),Z3517⟩,⟨(R u42 Z479 42),Z1544,Z2642,Z3758⟩,⟨Z724,(R u37 Z1885 37),(R Z2910 u128 128),Z3908⟩,⟨(R u85 Z1064 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R Z3208 u128 128),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z178,Z4160,Z178,Z178⟩,Z1339,Z2409,Z3575⟩,⟨(R u27 Z532 27),Z1595,(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨Z779,(R u37 Z1911 37),(R u121 Z2941 121),(R Z3930 u12 12)⟩,⟨(R u85 Z1103 85),Z2217,(R u64 Z3265 64),Z4040⟩⟩,⟨⟨Z331,(R u21 Z1452 21),Z2430,Z3652⟩,⟨(R Z612 u80 80),(R u37 (R u1 Z1678 1) 37),Z2811,Z3841⟩,⟨(R u20 Z894 20),(R u37 Z1972 37),Z3094,Z3952⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),Z3323,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1216 96),(R u42 Z2346 42),Z3465⟩,⟨(R Z429 u41 41),(R u96 Z1529 96),(R (R Z2565 u52 52) u58 58),Z3716⟩,⟨Z671,Z1811,(R Z2882 u52 52),Z3883⟩,⟨(R u20 Z1001 20),Z2046,(R u121 Z3144 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,Z2386,Z3525⟩,⟨Z496,Z1553,Z2678,Z3764⟩,⟨Z748,(R u101 Z1891 101),(R u57 Z2927 57),Z3913⟩,⟨(R u85 Z1069 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u64 Z3214 64),Z4007⟩⟩,⟨⟨⟨Z284,Z4164,Z284,Z284⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2414,Z3589⟩,⟨Z543,(R u96 Z1634 96),Z2770,Z3813⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1934 101),(R u121 Z2973 121),(R Z3934 u12 12)⟩,⟨(R u85 Z1107 85),Z2221,(R u64 Z3270 64),Z4044⟩⟩,⟨⟨Z344,(R u85 Z1475 85),Z2437,Z3658⟩,⟨(R Z617 u80 80),(R u36 Z1724 36),Z2830,Z3861⟩,⟨(R u20 Z899 20),(R u101 Z1987 101),(R Z3101 u128 128),Z3956⟩,⟨(R u85 Z1158 85),(R u101 Z2304 101),Z3331,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u101 Z2320 101),Z3408⟩,⟨Z375,Z1496,Z2472,Z3666⟩,⟨(R Z640 u5 5),Z1765,Z2840,Z3868⟩,⟨Z936,(R u101 Z1998 101),(R u57 Z3106 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4137,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1228 96),Z2359,Z3491⟩,⟨(R u65 Z449 65),(R u96 Z1537 96),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨Z695,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2892,(R Z3895 u12 12)⟩,⟨(R u21 Z1044 21),Z2057,Z3168,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1312 u28 28) u58 58),Z2394,Z3564⟩,⟨Z512,(R u27 Z1572 27),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨Z766,(R u101 Z1898 101),(R u121 Z2933 121),(R Z3918 u12 12)⟩,⟨(R u21 Z1078 21),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3237 u59 59),Z4012⟩⟩,⟨⟨Z289,(R u96 Z1432 96),Z2420,Z3604⟩,⟨(R Z564 u91 91),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2793,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,(R u121 Z3028 121),(R Z3939 u12 12)⟩,⟨(R u85 Z1112 85),Z2268,(R u64 Z3281 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4125 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u42 Z2330 42),Z3441⟩,⟨(R Z403 u80 80),Z1518,(R (R Z2486 u80 80) u128 128),Z3690⟩,⟨Z651,(R u36 Z1774 36),Z2851,Z3874⟩,⟨(R u27 (R u20 Z945 20) 27),(R u36 Z2016 36),(R u57 Z3118 57),Z3971⟩⟩,⟨⟨⟨Z88,(R Z4141 u114 114),Z88,Z88⟩,(R u57 Z1242 57),Z2371,Z3512⟩,⟨(R u42 Z469 42),(R u96 Z1541 96),Z2630,Z3752⟩,⟨(R Z719 u80 80),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2906 u128 128),Z3901⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3205 u128 128),Z3999⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z4157,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,Z1336,Z2401,Z3570⟩,⟨(R u27 Z529 27),(R u96 Z1587 96),(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨(R Z773 u80 80),(R u37 Z1907 37),(R u121 Z2938 121),(R Z3923 u12 12)⟩,⟨(R u21 Z1083 21),Z2203,(R Z3261 u128 128),Z4016⟩⟩,⟨⟨Z305,(R (R Z1444 u84 84) u91 91),Z2427,Z3620⟩,⟨Z606,Z1659,(R Z2802 u114 114),Z3835⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1969 37),Z3052,Z3947⟩,⟨(R u21 Z1131 21),(R (R Z2275 u100 100) u106 106),Z3319,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z1195 20),(R u42 Z2341 42),Z3456⟩,⟨(R u1 Z408 1),(R Z1524 u32 32),Z2511,Z3712⟩,⟨(R Z668 u69 69),Z1791,Z2863,Z3880⟩,⟨(R (R Z983 u84 84) u91 91),(R u36 Z2030 36),(R u121 Z3137 121),Z3975⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4145 u114 114),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1268 121),(R Z2380 u106 106),Z3521⟩,⟨(R Z480 u12 12),Z1545,Z2644,Z3760⟩,⟨Z740,(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128),Z3909⟩,⟨(R u85 Z1065 85),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3209,Z4003⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4161,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1340,Z2411,Z3577⟩,⟨(R Z534 u12 12),Z1599,Z2753,Z3791⟩,⟨Z781,(R u37 Z1913 37),(R u121 Z2942 121),(R Z3931 u12 12)⟩,⟨(R u85 Z1104 85),Z2218,(R u64 Z3266 64),Z4041⟩⟩,⟨⟨Z332,(R u21 Z1456 21),Z2432,Z3653⟩,⟨(R Z613 u80 80),(R u101 (R u65 Z1698 65) 101),Z2823,Z3854⟩,⟨(R u20 Z896 20),(R u37 Z1973 37),Z3098,(R Z3953 u114 114)⟩,⟨Z1154,(R u37 Z2285 37),Z3325,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4133 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1217 96),(R u42 Z2347 42),Z3467⟩,⟨(R u65 Z434 65),(R u96 Z1530 96),(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨Z678,(R Z1813 u100 100),Z2886,Z3884⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2047,Z3155,Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1296,Z2387,Z3531⟩,⟨Z497,(R u27 Z1565 27),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3769⟩,⟨Z749,(R u101 Z1892 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3914⟩,⟨(R u85 Z1073 85),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u64 Z3220 64),Z4008⟩⟩,⟨⟨⟨Z285,Z4165,Z285,Z285⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2415,Z3595⟩,⟨Z545,(R u96 Z1637 96),Z2771,Z3817⟩,⟨(R (R Z802 u12 12) u32 32),(R u101 Z1935 101),(R u121 Z2976 121),(R Z3935 u12 12)⟩,⟨(R u85 Z1108 85),Z2222,(R u64 Z3272 64),Z4045⟩⟩,⟨⟨Z346,(R u85 Z1481 85),(R u64 Z2438 64),Z3660⟩,⟨Z618,(R u42 (R u36 Z1726 36) 42),Z2832,Z3862⟩,⟨Z908,(R u101 Z1988 101),Z3102,Z3957⟩,⟨(R u85 Z1159 85),(R u101 Z2307 101),Z3337,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
