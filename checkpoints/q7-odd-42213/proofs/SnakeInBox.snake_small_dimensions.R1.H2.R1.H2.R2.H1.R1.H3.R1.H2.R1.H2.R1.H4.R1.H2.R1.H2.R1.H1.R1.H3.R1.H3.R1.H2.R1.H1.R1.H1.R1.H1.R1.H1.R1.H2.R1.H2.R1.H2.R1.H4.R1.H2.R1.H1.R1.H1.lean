import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2613237 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 46734747664404) (lf 141304224768189)) (node (lf 11745239183) (lf 4228358203) (lf 8389402717) (lf 3260715)) (node (lf 1270064576834265106) (lf 1459208065340948484) (lf 15906660517) (lf 548899)) (node (lf 15503515783) (lf 7315628109) (lf 62129856897071) (lf 15435874371))) (node (node (lf 873787397950718084) (lf 91880723694654925561987088) (lf 51682885648454) (lf 69827176415294)) (node (lf 10134659219) (lf 4094124085) (lf 1826911) (lf 3227973)) (node (lf 1318945) (lf 14430101703) (lf 495452590436827174) (lf 16912769148)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 62129856946225) (lf 126458065109076))) (node (node (lf 13221798021) (lf 32988906012692) (lf 136904298930391) (lf 141304291885304)) (node (lf 434197) (lf 138551150198956) (lf 15101321431) (lf 3318163)) (node (lf 811043) (lf 14564253833) (lf 1908967) (lf 139649252048936)) (node (lf 1417261) (lf 53331750412305) (lf 2056371) (lf 15033262176))) (node (node (lf 7305658333200028598407) (lf 12819308711) (lf 16846151899) (lf 3244301)) (node (lf 5838659591) (lf 35738221944865) (lf 53332622934048) (lf 92368640737296)) (node (lf 12148121765) (lf 1695949) (lf 1925347) (lf 14227767360)) (node (lf 12684992653) (lf 5839167571) (lf 8523833403) (lf 16912449643)))) (node (node (node (lf 548871) (lf 35737416622121) (lf 121510599237781) (lf 139104127525053)) (node (lf 927837190414786694) (lf 4228341787) (lf 8389369933) (lf 3211569)) (node (lf 6241624097) (lf 1745093) (lf 129757943185604) (lf 14228414548)) (node (lf 22542605918217) (lf 14832738501) (lf 69826438291503) (lf 1597547))) (node (node (lf 2483101701) (lf 3959857203) (lf 122610110882003) (lf 141304358887647)) (node (lf 12013723795) (lf 4362575925) (lf 69825498701911) (lf 3293511)) (node (lf 4362346513) (lf 14430036103) (lf 131407143297191) (lf 11274813480)) (node (lf 876591) (lf 14027448519) (lf 508967238281003056) (lf 136353669906516))) (node (node (lf 2617319431) (lf 103915996995733) (lf 16711885013) (lf 3162371)) (node (lf 5704687637) (lf 1432179870104240174) (lf 140202699612375) (lf 3309933)) (node (lf 1859747) (lf 1044953874766020804) (lf 15638257833) (lf 116560312827956)) (node (lf 4094009381) (lf 62128917192721) (lf 137454121795762) (lf 138553498501216))) (node (node (lf 2751537157) (lf 12013854871) (lf 1810525) (lf 3293467)) (node (lf 14429642899) (lf 35738289045536) (lf 123709890961617) (lf 116557896908816)) (node (lf 56628003282983) (lf 1794255) (lf 68727060930605) (lf 876608)) (node (lf 1433647) (lf 5839151123) (lf 16980598971) (lf 16643981424)))) (node (node (node (lf 1204357) (lf 35737416605737) (lf 972894631594852500) (lf 1139548160517701820)) (node (lf 88520417992845) (lf 16845889723) (lf 123709890928845) (lf 3277107)) (node (lf 414364153214615564) (lf 13758931077) (lf 129757942939812) (lf 15436374118)) (node (lf 468400752277372936) (lf 15906480269) (lf 140203773452463) (lf 16643981379))) (node (node (lf 4630814725) (lf 12550840499) (lf 999917878962176150) (lf 1153061709118554302)) (node (lf 7748434236364146507923) (lf 8389140541) (lf 12913153249393756520526) (lf 3244363)) (node (lf 6510092321) (lf 127008023044231) (lf 1071984270166769830) (lf 117659019165736)) (node (lf 1417379) (lf 14966972615) (lf 1007699) (lf 126458199326806))) (node (node (lf 4765048839) (lf 101716973625493) (lf 6376104027) (lf 3252619)) (node (lf 117110136283283) (lf 17114325179) (lf 14967038159) (lf 3285391)) (node (lf 10773096719422698307588) (lf 1044953874766020744) (lf 16712016041) (lf 12080472116)) (node (lf 7315234829) (lf 14027448465) (lf 140754200363192) (lf 15435956326))) (node (node (lf 11342520455) (lf 101167016493206) (lf 68725718605909) (lf 3309861)) (node (lf 14429642887) (lf 581699) (lf 8302034753247350751392) (lf 9664593936)) (node (lf 11745435815) (lf 1679437) (lf 16980484301) (lf 16912449600)) (node (lf 4228243495) (lf 14698602707) (lf 2072701) (lf 139654620758136)))) (node (node (node (lf 1335431) (lf 35737416572945) (lf 52232641470535) (lf 69827243663423)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1008927827197329612) (lf 3309887)) (node (lf 855771900466610318) (lf 56630151012359) (lf 495453140528414790) (lf 917539)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 1076488969238724782) (lf 17046683715))) (node (node (lf 10000375941) (lf 12550824083) (lf 123709622509781) (lf 141304359002361)) (node (lf 5704425491) (lf 8389107757) (lf 140202833862875) (lf 3211601)) (node (lf 1335331) (lf 13356277897) (lf 62129454243881) (lf 15771959336)) (node (lf 1532079) (lf 16040714383) (lf 679987) (lf 136353804124246))) (node (node (lf 11208351879) (lf 828761849185206420) (lf 8255168603) (lf 3350935)) (node (lf 116560313360530) (lf 17114325167) (lf 53332690051153) (lf 3187075)) (node (lf 11611218085) (lf 876623) (lf 876643) (lf 138550545711156)) (node (lf 15906250925) (lf 123709085556881) (lf 8523849851) (lf 917611))) (node (node (lf 9887797121270329483268) (lf 16711622837) (lf 68725987057749) (lf 3326247)) (node (lf 2147663892) (lf 1630403) (lf 1859683) (lf 12080021539)) (node (lf 15503532199) (lf 5436448781) (lf 1135037413930401964) (lf 14362001475)) (node (lf 12819243183) (lf 1744981) (lf 68727664771132) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 50583239688212) (lf 141304224653533)) (node (lf 13892722831) (lf 4094124083) (lf 68725718556749) (lf 3309867)) (node (lf 12550627475) (lf 14295867589) (lf 15906709701) (lf 1335363)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 69826572574799) (lf 15436636262))) (node (node (lf 1089541) (lf 91882494582086001678942224) (lf 51682885648406) (lf 69826371108926)) (node (lf 10403094675) (lf 68723570860085) (lf 53332690034775) (lf 3293509)) (node (lf 270353) (lf 15503843527) (lf 131407277777063) (lf 17046683683)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 62129856716849) (lf 14227955796))) (node (node (lf 7231862348606289805445) (lf 29140413874196) (lf 16711885015) (lf 141304291885280)) (node (lf 696341) (lf 1564735) (lf 140202833862863) (lf 3342687)) (node (lf 1351843) (lf 15637995657) (lf 15638257833) (lf 12080119860)) (node (lf 3288703013) (lf 62127843434513) (lf 1859795) (lf 15772418144))) (node (node (lf 1122313) (lf 12819308695) (lf 14698569883) (lf 3277079)) (node (lf 1252047976952643590) (lf 292768064666468384) (lf 53332622835744) (lf 98965710602256)) (node (lf 12148056197) (lf 1679555) (lf 2056427) (lf 14362001472)) (node (lf 15906349229) (lf 6107603027) (lf 114248139091603012690067514) (lf 16913358972)))) (node (node (node (lf 548883) (lf 62125695688745) (lf 121510330671253) (lf 1153060609606910172)) (node (lf 1187857) (lf 8254906427) (lf 123709890978005) (lf 3244337)) (node (lf 6241624085) (lf 14295801989) (lf 129757943185572) (lf 14362632278)) (node (lf 26940786647049) (lf 15906480325) (lf 110620845065368920025317422) (lf 1925315))) (node (node (lf 4630585349) (lf 3557187603) (lf 119311441748167) (lf 141304358887615)) (node (lf 14161207443) (lf 68723839311925) (lf 69825498701903) (lf 3342663)) (node (lf 6510092321) (lf 15503777927) (lf 1071984270166999238) (lf 11274838056)) (node (lf 876603) (lf 14966989007) (lf 508967238012370992) (lf 138552693194836))) (node (node (lf 4764803079) (lf 99517816152213) (lf 16711950553) (lf 3187075)) (node (lf 3556941829) (lf 1432213954964701230) (lf 14967070935) (lf 3342701)) (node (lf 1351717) (lf 972891882010476680) (lf 2040041) (lf 117659824472116)) (node (lf 3020201997) (lf 12396644407632502292496) (lf 2039929) (lf 139653010145376))) (node (node (lf 2751602697) (lf 12819161239) (lf 53332555817045) (lf 3178789)) (node (lf 1237127) (lf 35738154827808) (lf 141302345474257) (lf 117657408552976)) (node (lf 56627600613383) (lf 1794243) (lf 62129722466349) (lf 1925184)) (node (lf 3288719399) (lf 14430150867) (lf 17114816731) (lf 16912449648)))) (node (node (node (lf 1335429) (lf 62125695672361) (lf 990909030104334484) (lf 1153060608667254972)) (node (lf 97317584773263) (lf 12550824091) (lf 139103322218709) (lf 3309875)) (node (lf 414364153214566412) (lf 14295801989) (lf 1892455) (lf 1925155)) (node (lf 468400752277356552) (lf 8707854109071898083468) (lf 131407143362735) (lf 16644595832))) (node (node (lf 10000343173) (lf 12148170899) (lf 972895731106496662) (lf 1153061709118423230)) (node (lf 1220629) (lf 4094074925) (lf 12913288357932669026382) (lf 3293515)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 1071983720075411622) (lf 123156577386536)) (node (lf 1532077) (lf 16040714439) (lf 1007667) (lf 14362173526))) (node (node (lf 10134560903) (lf 103915996881045) (lf 6241869907) (lf 3260675)) (node (lf 117110136283269) (lf 1564847) (lf 17114587351) (lf 3309935)) (node (lf 10773132750418740527108) (lf 1044953874766004360) (lf 1925227) (lf 15772057652)) (node (lf 11879686309) (lf 123709085573265) (lf 140754200232120) (lf 136354877866086))) (node (node (lf 9731907717) (lf 104465954029718) (lf 6241869909) (lf 3211559)) (node (lf 2214780949) (lf 680003) (lf 9445746397716005191840) (lf 136349106503696)) (node (lf 96218610196615) (lf 5436448837) (lf 16980484269) (lf 17046683712)) (node (lf 7449468967) (lf 14430134419) (lf 68726792364093) (lf 139654889193596)))) (node (node (node (lf 1597575) (lf 62126769446953) (lf 52232641470487) (lf 69826438225983)) (node (lf 1204243) (lf 35738222026805) (lf 1135030266232520916) (lf 3326271)) (node (lf 999903581619568790) (lf 56630687883271) (lf 495453140528414758) (lf 1335408)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 1144045712696787118) (lf 17047249022))) (node (node (lf 11074117765) (lf 1482805) (lf 14564384981) (lf 141304359002337)) (node (lf 3556941843) (lf 139100906021045) (lf 15101321435) (lf 3244369)) (node (lf 303139) (lf 14564335815) (lf 66527500754985) (lf 11275206696)) (node (lf 1925295) (lf 8781650092566125265038) (lf 67076786634802) (lf 138552827412566))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 6376087579) (lf 3178761)) (node (lf 116560313360516) (lf 35738356260913) (lf 53332690051105) (lf 3219847)) (node (lf 99517145063557) (lf 745539) (lf 1007723) (lf 139650057355316)) (node (lf 12684992677) (lf 15101206673) (lf 8389615707) (lf 1925232))) (node (node (lf 112161729912964) (lf 16711622825) (lf 6510321749) (lf 3162411)) (node (lf 1476558856) (lf 1728707) (lf 13060772241828601151522) (lf 12080930868)) (node (lf 127004935774343) (lf 6241755205) (lf 1957999) (lf 14362894422)) (node (lf 16040468655) (lf 51132995510293) (lf 68726725247036) (lf 16040468655))))) (node (node (node (node (lf 548869) (lf 16040452239) (lf 121510599237843) (lf 141304224653501)) (node (lf 11745222791) (lf 8254890043) (lf 6241820749) (lf 3326251)) (node (lf 14698373275) (lf 1679557) (lf 15906709669) (lf 1597603)) (node (lf 1384489) (lf 14832771277) (lf 69826572574767) (lf 876611))) (node (node (lf 872488965) (lf 97318457409704) (lf 47834259308566) (lf 141304358985967)) (node (lf 12013707411) (lf 8389107771) (lf 69825498701915) (lf 3211591)) (node (lf 532513) (lf 13893165191) (lf 128108608413863) (lf 17046986878)) (node (lf 385069) (lf 7449731087) (lf 62129722499121) (lf 15772319828))) (node (node (lf 1105927) (lf 32988905898004) (lf 15101272277) (lf 141304291852512)) (node (lf 3556941829) (lf 69823350956091) (lf 15101321423) (lf 3342691)) (node (lf 1368227) (lf 15638143173) (lf 16712016103) (lf 12080144436)) (node (lf 4094042157) (lf 62128917192781) (lf 1859763) (lf 15033303136))) (node (node (lf 2751537159) (lf 12416508055) (lf 16846119067) (lf 3326231)) (node (lf 1237139) (lf 35738289143856) (lf 53332488618016) (lf 9664200720)) (node (lf 6641602578041397330052) (lf 1794253) (lf 1941613) (lf 15033172032)) (node (lf 15906218125) (lf 5704933395) (lf 17114833147) (lf 17046683755)))) (node (node (node (lf 9518817198302440767492) (lf 35737416622097) (lf 990910679573217476) (lf 1153060609606910140)) (node (lf 26939175837705) (lf 12819341499) (lf 139103322218715) (lf 3195187)) (node (lf 270233571573268492) (lf 1613957) (lf 127558517031076) (lf 15033172003)) (node (lf 468400752277372964) (lf 15906611405) (lf 110621361578709332567638062) (lf 917571))) (node (node (lf 2483200005) (lf 11289668610479358230546) (lf 119311441748119) (lf 140204578824383)) (node (lf 12013756563) (lf 4362575917) (lf 69825364451415) (lf 3162443)) (node (lf 4362346513) (lf 127008023109831) (lf 1071984270166999206) (lf 13087604776)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 508966138500743216) (lf 139652204838996))) (node (node (lf 2617434119) (lf 103916265447589) (lf 1117015867454570708) (lf 3195139)) (node (lf 5704687637) (lf 1564859) (lf 17114587355) (lf 3211631)) (node (lf 29140078370853) (lf 1044949476048404616) (lf 16712016041) (lf 123157382692916)) (node (lf 7315234853) (lf 12396716465226540220432) (lf 141303956054201) (lf 15435915366))) (node (node (lf 9740061023700435124228) (lf 104465954128038) (lf 68725987057755) (lf 3195173)) (node (lf 14429642887) (lf 1597507) (lf 141302345441441) (lf 123154966773776)) (node (lf 10846892702916925472774) (lf 1925339) (lf 13429734148749316948012) (lf 917568)) (node (lf 4228259887) (lf 14698586323) (lf 17114816699) (lf 17046683760)))) (node (node (node (lf 1597573) (lf 35737416605713) (lf 990910679573102740) (lf 2089087)) (node (lf 7674566190327676371080) (lf 16845856923) (lf 139103322218701) (lf 3211583)) (node (lf 10805797015) (lf 1630279) (lf 56631493189671) (lf 1335403)) (node (lf 101716168335525) (lf 1695823) (lf 140203773255855) (lf 16912449603))) (node (node (lf 11074084997) (lf 1532083) (lf 999917878962077846) (lf 1153061708313116862)) (node (lf 172051) (lf 68723570810925) (lf 12913288357382577635406) (lf 3342667)) (node (lf 15100813457) (lf 14564253893) (lf 1908841) (lf 126455112319016)) (node (lf 1925293) (lf 13893165199) (lf 811091) (lf 15772336214))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 8255152219) (lf 3293443)) (node (lf 98966046916740) (lf 17114325167) (lf 17114587343) (lf 3342703)) (node (lf 99517413531813) (lf 647245) (lf 893035) (lf 12080513076)) (node (lf 12685025453) (lf 15101206733) (lf 136904768684216) (lf 138553901154406))) (node (node (lf 11342520453) (lf 104465551376534) (lf 8389369947) (lf 3227943)) (node (lf 1543675913) (lf 811075) (lf 9445746397715736690848) (lf 11274616867)) (node (lf 127005338443943) (lf 6241787981) (lf 15906480301) (lf 14227767363)) (node (lf 7449600047) (lf 14698569875) (lf 68727664902236) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 62125695639569) (lf 47834326425623) (lf 69827176546398)) (node (lf 1812127763) (lf 4362575931) (lf 1135030266232520908) (lf 3350935)) (node (lf 999903581619536014) (lf 12027664488512300269574) (lf 468430992672604198) (lf 16643981347)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 62129856946281) (lf 117661971955796))) (node (node (lf 11074183301) (lf 33538661720085) (lf 136903762043093) (lf 141304358969569)) (node (lf 46732801122323) (lf 139100905971885) (lf 123710025162959) (lf 3293521)) (node (lf 319523) (lf 15638077639) (lf 66528037642281) (lf 136350717116456)) (node (lf 1532067) (lf 1712209) (lf 2056419) (lf 139652339056726))) (node (node (lf 13355901063) (lf 846777897163456660) (lf 14967087323) (lf 3211529)) (node (lf 1237015) (lf 35738356260897) (lf 53332689952801) (lf 3277179)) (node (lf 12148088997) (lf 876635) (lf 1941739) (lf 548928)) (node (lf 11611185293) (lf 1008921229322190992) (lf 8389615675) (lf 16643981419))) (node (node (lf 9731956871) (lf 136901614280873) (lf 68725987057741) (lf 3195179)) (node (lf 2147663880) (lf 1859779) (lf 1892579) (lf 524323)) (node (lf 15503581351) (lf 7315497029) (lf 69826572574823) (lf 15033172035)) (node (lf 12819226791) (lf 50583239802948) (lf 141304224768237) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 117112149942421) (lf 141304224522429)) (node (lf 13892706439) (lf 4228341811) (lf 8389369941) (lf 3178801)) (node (lf 119859250946194) (lf 13758931077) (lf 15906414757) (lf 14227767331)) (node (lf 26940786663461) (lf 15906513101) (lf 69826438291535) (lf 1925187))) (node (node (lf 1409359877) (lf 1466419) (lf 51682885550102) (lf 141304358985919)) (node (lf 14161191059) (lf 35738221977645) (lf 53332690001999) (lf 3227975)) (node (lf 794657) (lf 15503909063) (lf 127008828350631) (lf 98967321215016)) (node (lf 483373) (lf 4058707078566841466894) (lf 508967238281003088) (lf 14227996756))) (node (node (lf 1543577607) (lf 101716973740197) (lf 136904298930389) (lf 141304157634784)) (node (lf 5704425477) (lf 69823350956079) (lf 17114603743) (lf 3178861)) (node (lf 1466531) (lf 14564237449) (lf 136904835915945) (lf 13087703092)) (node (lf 7315267629) (lf 53331750395921) (lf 1728691) (lf 136354475212896))) (node (node (lf 1140924421) (lf 12819259543) (lf 9224371956933029675162) (lf 3244315)) (node (lf 14429642899) (lf 35738289143840) (lf 141302345490593) (lf 13087408144)) (node (lf 1368103) (lf 1695939) (lf 68727060930637) (lf 15435874368)) (node (lf 8707709976289488437388) (lf 6107619411) (lf 16980599003) (lf 17047576702)))) (node (node (node (lf 1106053) (lf 62126769446959) (lf 990910679573217428) (lf 1153060609606779068)) (node (lf 44533509398537) (lf 16845873339) (lf 139103053766869) (lf 3227955)) (node (lf 414364153214615572) (lf 14295867589) (lf 129757540286628) (lf 15033720928)) (node (lf 468396903785332744) (lf 14832738445) (lf 140203773452495) (lf 1597552))) (node (node (lf 4630683653) (lf 1482931) (lf 999917878962176198) (lf 1153061709118554334)) (node (lf 14161240211) (lf 68723839311917) (lf 69825364418639) (lf 3195211)) (node (lf 6509830161) (lf 127007486173319) (lf 1044962122311188646) (lf 116559507521576)) (node (lf 1433773) (lf 14027448463) (lf 1007715) (lf 123159664394326))) (node (node (lf 4764917767) (lf 103916265447573) (lf 1794139) (lf 3227907)) (node (lf 46732801122309) (lf 17114325179) (lf 140202699579599) (lf 3244399)) (node (lf 29139809902597) (lf 1044953874094915720) (lf 1908905) (lf 126455917625396)) (node (lf 7315365933) (lf 15101206735) (lf 140754200363224) (lf 15772467302))) (node (node (lf 9731907719) (lf 104465954128022) (lf 6510321755) (lf 3227941)) (node (lf 1761431) (lf 565315) (lf 9445746397716005191888) (lf 15771762704)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 13429788191944845393964) (lf 16643981376)) (node (lf 7449485359) (lf 14295916691) (lf 9372081034554964132026) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 62126769446957) (lf 1761367) (lf 69827243663455)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 139103053717709) (lf 3277119)) (node (lf 12819112087) (lf 56630687948871) (lf 61029808136231) (lf 1925283)) (node (lf 128105521160359) (lf 5436465223) (lf 1144045712696983758) (lf 16913031292))) (node (node (lf 13221568645) (lf 1466515) (lf 999917328870719638) (lf 1148555359906676926)) (node (lf 3556941843) (lf 8389107765) (lf 123710025195735) (lf 3178833)) (node (lf 15033704592) (lf 15637995717) (lf 66528037642343) (lf 11275165736)) (node (lf 1433763) (lf 16040845519) (lf 811059) (lf 14362214486))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 6376087635) (lf 3326211)) (node (lf 116558232961156) (lf 2089151) (lf 1843297) (lf 3252619)) (node (lf 95119098552453) (lf 745551) (lf 909419) (lf 136351522422836)) (node (lf 11879686285) (lf 14027432081) (lf 2056315) (lf 139653412798566))) (node (node (lf 11342585993) (lf 12416622761) (lf 53332555767885) (lf 3260711)) (node (lf 2214764553) (lf 1614019) (lf 9445746396616225063072) (lf 11275624488)) (node (lf 11342766215) (lf 7315529805) (lf 139104127393965) (lf 14228676692)) (node (lf 11879702695) (lf 8043744303020015894674) (lf 68727664902204) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 52232641372183) (lf 69827176546366)) (node (lf 5570224147) (lf 68723839311931) (lf 1135030266232471756) (lf 3178821)) (node (lf 999903581216882830) (lf 12027736546106338197510) (lf 495453140528185382) (lf 16644333688)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 62129856946257) (lf 123159530176596))) (node (node (lf 13221666949) (lf 32988906012708) (lf 15101272279) (lf 141304224751841)) (node (lf 172037) (lf 103916332548268) (lf 140202833862871) (lf 3211615)) (node (lf 417827) (lf 15638143175) (lf 16712016103) (lf 138549740404776)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 2056403) (lf 126458870415456))) (node (node (lf 13356032135) (lf 12416606375) (lf 16846135515) (lf 3178765)) (node (lf 5838659603) (lf 35738356162593) (lf 53332622934096) (lf 10939924496)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 1958123) (lf 1597504)) (node (lf 15906218149) (lf 1728595) (lf 8523833435) (lf 16644923512))) (node (node (lf 113809185431687) (lf 136351858458792) (lf 6510321741) (lf 3244331)) (node (lf 2147647496) (lf 1613893) (lf 15638225061) (lf 1335360)) (node (lf 127005338427527) (lf 5167947789) (lf 62129856897103) (lf 15033983072)) (node (lf 11745419407) (lf 50583239802900) (lf 141304224768221) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10822f1c55b0bc5 0x3e23fac317094e 0x8bc13747f78192 0x1fee2ec86208ff3) (w 0x18823fec3e10845 0x32412047ff8b62 0x200e267842e9003 0x201603280690019)) (q (w 0x187a403c5c50a59 0x1fc04b48098afa 0x18ba03fc36f00f6 0x16e4211480b8b7e) (w 0x203e2f2860a901b 0x10d2408c3e107fd 0x1042409c4bd0642 0x90240ac0d30616))) (q (q (w 0x205e2dc82a90182 0x206611b8235020d 0x203a33bc6d10ced 0x1d643ad881b8c72) (w 0x18fc3b2481d8eae 0x1d22410c771103f 0x1d82411c7570892 0x1dc2412c76f0892)) (q (w 0x20a63b988278c72 0x183a415c6db0d5d 0x18e42e7482d8bca 0x20c629b85aa905f) (w 0x9ba419c2d704e5 0x153c394483585ae 0x20e60bc852e906f 0xc9c297483b864e)))) (q (q (q (w 0x20fe41a8772907b 0x1872420c3270865 0x211621088438b62 0x1832423c3030819) (w 0x8bc41a48498bca 0x213619484349097 0x1842427c63b1059 0xb2a428c4690aca)) (q (w 0x214e2d982290c3a 0x1aca42ac5510ba9 0x6b41af86830d82 0x21660bb827090af) (w 0xe861d083a51089 0x9ba1d2c3290041 0xa6430748458586 0x1964342485b88d2))) (q (q (w 0x8bc12b4685835a 0x199632c866490bb 0x1e4e38f87930041 0x14c242fc3290865) (w 0x5c4139486182f2 0xb3e16781be90c7 0xe92432c6390ba1 0x171c21943a585f2)) (q (w 0x50c0a2819e90cf 0x21ae1f0840090d3 0x9c2436c5df0c41 0x179c233486f8b8e) (w 0x21ce2dc840090e3 0x44a341c6830359 0x51c13848758902 0xadc2fc4877828a))))) (q (q (q (q (w 0xe341b748798902 0xf4208841507da 0x14340ca81df02ca 0x1ed40a283090a12) (w 0x175413c887b8baa 0x21fe184841090fb 0x17e2440c12105d5 0xe1c28448838bb2)) (q (w 0x221e2eb85f8910b 0x1432444c5ff0b91 0xfb41b7488b8612 0x105401e888a911b) (w 0x22462d985f8911f 0x1124449c2790ba9 0x225e2dc8240912b 0x47a44cc4a90841))) (q (q (w 0x20ac366489b84c2 0x22762c586cd86be 0xbaa44fc2b105d5 0x179431748a18552) (w 0x229636b864e9147 0x1422453c00d0cfe 0x77c2bc48a985fe 0x68a455c5090a1a)) (q (w 0x22b62bc81d903be 0x16b2457c2bd037d 0xaec45748b18aca 0x229645286b0915f) (w 0x47a459c35f001a 0x18da45ac26f1032 0x189c13748b78b82 0x1392313c2370b92)))) (q (q (q (w 0xc4c45548b98902 0x2296452835e9177 0x142245ec22f04b1 0xf8444c48bf8aca) (w 0x230e2b885089183 0x231611c85e90b91 0x195a463c15d0a15 0x8cc05846578cb2)) (q (w 0xb340ed81be8cb3 0x8bc3fc825904ae 0x232e11a85c89193 0xd4a454c8a907f9) (w 0x1a7c18048cd80e6 0xd7c356869f8c96 0x234611a81be919f 0x1722469c5d90be9))) (q (q (w 0x3341ff48d58bce 0x17d246cc47b11af 0xbfc28648bf917e 0x237610d82ea91b7) (w 0x90a46fc13109c1 0x23861ff80c90b72 0x173a471c2ab0bf1 0x4c417348e5887a)) (q (w 0x173a474c2ab11cf 0xaac17548eb8892 0x23be09888ed8436 0x1e72478c5ed037d) (w 0x15a42fb48f38892 0x23de06080fe91eb 0x138a47cc4490f59 0xef427248fb8792)))))) (q (q (q (q (q (w 0x1944327800c91fb 0x19461c685088c9f 0x3f247fc0c31021 0x37407c490180d6) (w 0x24161be85f49207 0x1ab432586c70ad9 0x2344137490786be 0x952484c14502fa)) (q (w 0xa442e4490b845e 0x5140df8909046a 0x5d40df490d82fa 0x229e45381ac82eb) (w 0x2382487c1611215 0x52c46d49118192 0x236e06489110806 0x324489c5b30481))) (q (q (w 0x1c9c471c8e30556 0x11e427249158e52 0x246633f81ac922f 0x246e1ff85b10be9) (w 0x17e2358c6b106bd 0x247e1fe891d8b62 0x2312490c6390fd5 0x21cc12148c587e6)) (q (w 0x249601e82569247 0x100a493c47b09c9 0x95a494c47b0186 0x584486492b83b6) (w 0x24be0648242925b 0x24c612a86010b91 0x242a499c13109c5 0x1ac07f493584f2)))) (q (q (q (w 0x24e613c87f8926f 0x100249dc5730a15 0x16cc310493d85fe 0x192c324800c927f) (w 0x250623d83fe8c97 0x8405380a11259 0x149c49a8257007a 0x17c3f18279045e)) (q (w 0x1722496c2f9028a 0xa3414789390156 0x58c0b08021037e 0x175419a892d0a1a) (w 0xbe40be8279045e 0x149c292805f028a 0x1a7c324492d8fc6 0x11ec4084649801a))) (q (q (w 0x1d644a1c0c90d3f 0x24b619387bb125a 0x13824a2c47b09c1 0x3742134947824e) (w 0x252e06488109293 0x18dc4a6c4a109c1 0x29c0508626929f 0x24d412b803d0042)) (q (w 0x23c2313c22f04f2 0x11e427048f18ac6 0x254e06183fe92a3 0x1d8a4aac3e108f2) (w 0xc9c4aa847911c6 0xffc2d888be92af 0x149413c85d5066a 0x255c3a584790a4e))))) (q (q (q (q (w 0x30c193892d12aa 0x24b634a82c8917f 0xc543b188c11051 0x255645f83270be2) (w 0x11ec293852511b5 0x1d2c460875a91b7 0x2cc07c4957862a 0xf84212495981ba)) (q (w 0xaf40b0893492b7 0x37449c82cd037e 0x22643f3817d12b6 0x255c0a2831507c2) (w 0xc9c45f863911b6 0x257e061894092bb 0xcd4191839306dd 0x17f42ff81dd0676))) (q (q (w 0x172449885d50bce 0xf7c1178279121a 0x149c29282f912be 0x18e43da88db12ae) (w 0x240c45f832712ba 0xcee06189550262 0x1fb246dc5e50c61 0x2282498c7b71182)) (q (w 0x4c439889558436 0xc5449889571286 0x5e413c826111b6 0x22fc19d85d10a52) (w 0x236a498c3270a4a 0x255e2e8877304c2 0x14a44ab88c10ec5 0xcec49883150a4a)))) (q (q (q (w 0x23ca19dc327117e 0x15dc28448bf864e 0x179c17c836f066a 0x23062b185e9037e) (w 0x2302479c0c501fd 0x10841ef85c90646 0x173c29383150952 0x14942e8814504be)) (q (w 0x236c2e7833b11f2 0x14942e8817d04c2 0x173c19d88bf0a52 0x205c44c48c18a4a) (w 0x1d24193879d062a 0x23043b086390f5a 0x193a47cc2790676 0x6b4010867f0046))) (q (q (w 0x243413781c1046e 0x38416182c5058e 0x1ffc1ef83e901ba 0x22fc2548899084e) (w 0x17c0a2831505f2 0x1e8c3ba87070a4e 0x175431c87ad0f4a 0x23043b0852511f2)) (q (w 0xc8c43e467f8676 0x1c1e293852505f2 0xdba43ec4490cfd 0x17242f385ff108e) (w 0x22fa446c88d117f 0x22641ef85c90ac6 0x97c19383230e0e 0xc5417c887d0baa))))))) (q (q (q (q (q (q (w 0x230433f85270a4a 0xc0c44780208e0f 0x22fc44683ef092e 0xc8c22485d504be) (w 0x51417c87070fce 0x18e4293852500be 0x225233fc67f1182 0x11242ea47078a4a)) (q (w 0x2236189850c90fb 0xac445fc13105d5 0x23e625484e09183 0x1eac460821b0f4d) (w 0x230633f833b0e0e 0x1c1c46081790e5d 0xcec38387610676 0x230624085f48e0f))) (q (q (w 0x1284498c2d70c6d 0x1cbc477876092af 0x1d2433f87ab02f2 0xcec3d3833b0e0e) (w 0x257644882408677 0x17244b0c2270481 0x9024b1c3ed0bd6 0xadc12049658556)) (q (w 0xc544a449678182 0x21e62ec88789293 0x1dca4b4c22704dd 0x221c4a7496b90f2) (w 0x17541308481056e 0x14944b581270892 0x19fc3b8833b0a52 0xaa446e87ea910f)))) (q (q (q (w 0x5e439f88870262 0xc24206494f8cfe 0x1cc4254874092d7 0xfbc11b85c892db) (w 0x25c60bc872892df 0xdbc18186510819 0x1d6c31b85bf0bd6 0x1d4c22484a10952)) (q (w 0x1d0c098848109c2 0x14a429382f90e96 0x98419383230e0e 0xcec29284490baa) (w 0x1e6445288048ca3 0x258c4b687e50e46 0x129c1a9830306de 0x37c22d8379077a))) (q (q (w 0x44c27284e100c6 0x21e407f80f9021e 0xbe4060848110f6 0x9ec19387070a4e) (w 0xc8c44382ab0262 0xcec29284490baa 0x86c3ed43798ca2 0xaac1bc873905d6)) (q (w 0x9ec32888870262 0xcec29284490baa 0xcec4a787588677 0x10c219dc67f0e0e) (w 0xa4c2e4437987d6 0xad42fb4293852a 0x20ac35f42958ad2 0x12d625a845b86be))))) (q (q (q (q (w 0xbaa044c1ff0111 0x4cc27241ff843e 0xf2427246518792 0x1c1e0ed82c08cff) (w 0xb02391c16304b1 0xfda402c1af0372 0x112c2e7482b8156 0xcd42ba850890f7)) (q (w 0x23c41d885cf06de 0x18c431a85630bd6 0xbe40a2817d04c2 0x174429485270a4a) (w 0x9e42e848878a4a 0x253e0a58244914b 0x21ec3e549638a1a 0x221e19d8525110e))) (q (q (w 0xbaa4b9c4c109e1 0x15d40b24975824a 0xd4c284850d006a 0x25de22583d5060a) (w 0x1eb44bcc0c910d5 0x25dc45582ff0612 0x14940a283270f7a 0x18fc11d87e70a4e)) (q (w 0x5e4443833b0f96 0x14341c5850a92ef 0x25f62b285a892f7 0x14944bb88930eb5) (w 0x149619d87cb0896 0x25d24bbc03506a5 0x86c31c87c90556 0x18f43b2897f8f8a)))) (q (q (q (w 0x260619d88870a4a 0x189c4c1c29912e9 0xbe40a289810e9a 0x1f1410d852700be) (w 0x221c292863d0eca 0xfac20845278676 0x260615889748c4f 0x18f429381790e65)) (q (w 0x149619d88870a4a 0xb340728103023d 0xadc24385f88a4f 0x26162438810910f) (w 0x152c2ea4987819a 0x17224c5c44b1313 0xdb42b0878b1056 0x16d428c482b8ac6))) (q (q (w 0x26124c7c425131b 0x121c1ff49918186 0x26562be861c9327 0x14ba4cbc4470ba5) (w 0x24d24ccc53f09fa 0x10ba492c22f124a 0x10ca4cdc3f1096e 0x267e074899d87e6)) (q (w 0x18ca4d0c53f0ba1 0x37441f49a3898e 0x269e0618992934b 0x26a602e805f04e1) (w 0x215a4d5c3b30b35 0x14b24d6c5870b12 0x7f40c149af89fa 0x26c62e3886f04de)))))) (q (q (q (q (q (w 0x13da4d9c5af0a31 0x176430e49b587aa 0x26e6129850e936f 0x1c1a4ddc53f0ba9) (w 0x1c1e12c8257051a 0x220a4dec3df0849 0x10e41bc49bf890e 0x270e2b2850e9383)) (q (w 0x27163d3857d0f41 0x26da4e3c0570a5d 0x171412a49c98afa 0x27362e282589397) (w 0x10d232bc6570019 0xb5416749cf897e 0x2746100826c859f 0x274e2f282d50c62))) (q (q (w 0x8bc3fc81fd04e1 0x27562f481bf03fb 0x9624ebc32b06a1 0x12fc218492b9256) (w 0x59c161827293b3 0x27762be85a893b7 0x18da4dcc9b90c21 0x278616189df8af6)) (q (w 0x278e10d82190de1 0x23224f2c2cf0ff1 0x274c45748c983fa 0x3c06b49d3845e) (w 0x9b24f4c01713cf 0x8743b649eb80b6 0x176430f49ed8dca 0x27c615887d493df)))) (q (q (q (w 0x23c40df82d10c65 0x16602c808885a3 0x165a044c5630bdd 0xbe419945978abe) (w 0x16662af85988667 0x204a1fbc2fb07ed 0x5140c145ef887e 0x166e2af859a8307)) (q (w 0x5922bcc55d0af1 0x157c4d541658286 0x15be2aa856e9027 0x5b22b6c5550ad9) (w 0x4f40b7416d827a 0x8b609f822c82df 0xc72180c2ef0601 0xbc418f431d85e2))) (q (q (w 0x16362ab858c863f 0x13ea2c5c5570b15 0x4ec0a844fb8ab2 0x54e09d815282a3) (w 0x2152492c2791249 0x110c2ea485584f6 0x22b62ae88ac9357 0x26b21d0c4af0741)) (q (w 0x6c03f49ad8aae 0x195632a800c80ff 0x32326c64d0019 0x19ec0d6400d8ca6) (w 0x19ee33e81ac8ca7 0x8b20d6c6810359 0x1a44116467d8d1e 0x1a36346822c8d03))))) (q (q (q (q (w 0xd7a116c6930459 0x1abc1af468f8d5a 0x1a4e359835e8d23 0x13ea1afc6b506bd) (w 0x1b742f144fb8d8a 0x194e36c86528bc7 0x19b2347c6d90d1d 0x1b6c326466d8db6)) (q (w 0x19ee36d867a8c9b 0x1a42346c6db0d19 0x1b5c33746918db6 0x19d636b86748cdf) (w 0x1a9a350c6d70d41 0x1b5c33e46a78dae 0x36368800c8cfb 0x19a20d6c6d10359))) (q (q (w 0x1b0435146698d82 0x1aa636086a88d47 0x1952356c6c10d79 0x1b0434946558d82) (w 0x1a6e34e869a8d27 0x8233cc69d0cf1 0xd9c010469d8f16 0xbee17d802086cf)) (q (w 0x8217bc2f70041 0xbb401046af8f12 0xbe617c802085db 0x8217ec2fd0041) (w 0xdac010436386c6 0x1ace396802086d7 0x8235ac7770041 0x1e5c01046bd8ebe)))) (q (q (q (w 0x1b163cd80208d83 0x82368c78f0041 0x1e0c01046d78ef6 0x1b6e3bf80208db3) (w 0x8236ec7470041 0x7c1b740218dce 0x1b9e382836e803f 0xdba00ac01506dd)) (q (w 0x1c5c373401b8036 0x1a7638b869c86df 0xbb2357c7150d5d 0x52417e42ed8e06) (w 0x5060a084fa85fb 0x1ad227dc6f70d65 0x1bfc35e46b38e12 0x1af639086c08d6b))) (q (q (w 0x1b42360c7250d89 0x1c2c36b46c58e36 0x1b5e38886d88da3 0x1b7236cc70f0db5) (w 0x1b7c01046db8df6 0x1b7648482728043 0x90a03fc00f00fd 0x270c2fd46df8b6e)) (q (w 0x104423485c30dcf 0xc2c17d4705882a 0x124c207841507de 0x8ac11488a68e5b) (w 0x914120814f0e8f 0x6c00f87928ebf 0x183a3bbc7df002a 0xb0412b477b83c6)))))))) (q (q (q (q (q (q (q (w 0x1dfe2e085ed1256 0x1d3a3c1c2cf04dd 0x9623c4c7550afa 0x1e3e117878b82b6) (w 0x64a3cbc1790a59 0xbaa3cdc21d00d6 0xf412a49098532 0xf941f188b29257)) (q (w 0x21ce439824093e7 0x229e0b4816b114d 0x16a24fac5e50c65 0x129443649f78af6) (w 0xefc1e2835e90db 0x27ee2df843293f3 0x16b24fec0bf01fd 0x16a2428c4e510a2))) (q (q (w 0x6324ffc5550aae 0x198a09ec13d0276 0x15ba006c0e3001a 0x240a331c6930d92) (w 0x11ac1fe4a018242 0x281625284e09407 0x18c0c94a0788d6 0x282e2f4860e9413)) (q (w 0xd2a502c46f1409 0xe343074a0d864a 0x28461908802941f 0x103a509c497108d) (w 0x132c3bb4a1581a6 0x3bc2188a1789a2 0x28661f5843b1426 0x1ad250dc0b50ca9)))) (q (q (q (w 0x287600a801b003e 0x1f9c00a801b0d81 0x288623483fe943f 0x288e34d85e10591) (w 0x1392512c57d0a31 0x3b44264a27878a 0x28a62ad85f4909b 0x10d242fc0ed10bd)) (q (w 0x17742fc4a2b89a2 0x1e4a517c2a5145b 0x187a518c0e701da 0x188a519c1ed03de) (w 0x3fa51ac1ed03de 0x8bc12d4a378166 0x28ee16b89f49473 0x1ada51ec6530d0d))) (q (q (w 0x29061e68a3f8d1e 0x10ba521c7d90f1a 0x10ec2184a45864e 0x19f448c4a4787d6) (w 0x28a2525c2871493 0x7142fd4a298aaa 0x293e14f8a2c949b 0x3fa528c04f0a39)) (q (w 0x1462529c069018e 0x294252ac39d0746 0x193c345404d809a 0x294626987f28d17) (w 0x295e35880b50c9d 0x183a52cc2c90c3d 0x187252dc25b0b82 0x188252ec55b0aae))))) (q (q (q (q (w 0x14aa52fc2c50bc2 0x15943054a61864e 0x138c1cd861c94c7 0xb141734a658956) (w 0x29a602082f694cf 0x29ae05c809f07fd 0x2102526c1c71499 0x1af2420c3eb0876)) (q (w 0xb0c3104a6d81a6 0x29a60a18a6894df 0x2872538c0ef04e9 0x171c2184a1d8ed6) (w 0x29d62f0861e94e7 0x9d253bc2f70821 0x7c17c4a7982ce 0x1b5636a858a94f7))) (q (q (w 0x1a0a533c29f14cd 0xba253ec2090422 0x6c3684a7f858e 0x2a063da801f002a) (w 0x18da541c6970595 0xf8c1fe4a858b7a 0x2a2616681be950f 0x28c65188a170869)) (q (w 0x291621d83eb1489 0x29a2545c57b0c39 0x12042704a8d8036 0x2a4615885f8951f) (w 0x12943494a938902 0x12943584a958956 0xf8c5014a978956 0x1f9c00f8a1e9407)))) (q (q (q (w 0x2a6623484e0943f 0x103a54dc4d30f59 0x20d254ec3eb087a 0x18e44244a9f81de) (w 0x51c0a182549543 0xc841948a7a9547 0x7c00d86c494f7 0x34417c4aa58fb6)) (q (w 0x20561f58814954f 0xf5c183c30706a5 0x2aae2ed85f49553 0x10ba556c2af05d5) (w 0x2ac61908aaf89a2 0xdba559c3d106a1 0xbf417c814711aa 0x2aa60398aa891ab))) (q (q (w 0x2ad61a880370691 0x95a55bc0d10821 0x2adc17c492b9256 0x20541f58329066e) (w 0x2ae61018598866f 0x2a8255dc9f51146 0xfcc17d4a0f941e 0x2afe1178a9e957b)) (q (w 0x166a560c40b04b5 0xcdc2174ac3875a 0x138a19bc3eb0876 0x14418e4a5594aa) (w 0xc0435186c8958b 0x28f651e8222958f 0x1462564c0630339 0x2954565c39b072e)))))) (q (q (q (q (q (w 0x85610a82ea94ab 0x14b2566c17104d9 0x149630a852b0a4a 0x126a567c2ab0bed) (w 0x251224dc49f06ca 0x374139449f8256 0x2b4e1e784f495a3 0x174a56ac63f0ba5)) (q (w 0xe3c03d4ad78c7a 0x25404c81d70072 0x1ee193899e8073 0x271a04ac4930829) (w 0x15cc30641d780aa 0x8042948182871f 0x15f431149c780be 0x2b6e250884c95b3))) (q (q (w 0x14b2283c5070825 0x142219dc52b0676 0x274256ec53f09fa 0x34c39149d18406) (w 0x2b7e1f584328e47 0x1124570c3090829 0x34c06884fa95c7 0x2b9e0c0899895cb)) (q (w 0x27ae11789eb1271 0x179431c89d30c1d 0x2bae02d818295d3 0xcea576c16704e5) (w 0x1872577c53f09fa 0xe841d34af18b06 0xe9e1f5840c8743 0x23c2579c54b1355)))) (q (q (q (w 0xb3c31a863313a2 0x2bde222896a95eb 0x184a570c44515c1 0x3c456f4af98926) (w 0x2bee25184e095bf 0x29341754afd88da 0x115c1ff4a4d855e 0x324200445788a2)) (q (w 0x100257fc2ef05e6 0x13f42e44b018186 0x2c162ec85ba9607 0x2c1e206803f081d) (w 0x26fa584c12701f1 0x49c2724b0b8562 0x2c3e06080f8961b 0x173a588c13101f1))) (q (q (w 0x12a424f4b138a96 0x2c5e102811c962b 0x13c22f1c1ad0bc5 0xc8c2954b19826a) (w 0x226258ec58f1637 0x298258fc2f305e2 0xaa41204b2189fa 0x77c0b24b23819a)) (q (w 0x2c9e2638634964b 0x542594c327069d 0xc242884b2b8cde 0x2cbe06180f8965b) (w 0x2cc621883b10865 0x1dd2599c43d0861 0x18e44fa4b3595fe 0x2ce658f877c966f))))) (q (q (q (q (w 0xe2620783890821 0x173a59dc21905d1 0x124420a4b3d8a7e 0x10bc02e8430967f) (w 0x2d0e1f5843d1683 0x10825a2c4430b9d 0x13ba5a3c2f305e2 0x3525a4c3bd0942)) (q (w 0x18ca5a5c00f002e 0x14225a6c62f1572 0x10ec5094b4f8612 0x35443f4b5187d6) (w 0x13f40bd852e96a7 0x4941734b558656 0x21325acc2b116af 0x15f44f74b5b8982))) (q (q (w 0x2d7e09482ea96bb 0x14320f2c1e50af1 0x13142784b6189fa 0x21c625b887096c7) (w 0x2c1617a82f31609 0x15e247ac2af11e9 0x86c2d54b6583c6 0x1e143808a3c96cf)) (q (w 0x2da614c82e6947b 0xd2a5b5c12b1141 0xc241d34b6d8756 0xfc42658430874f) (w 0x2dc61f8843096df 0x170c2868b250a11 0x2dce15482e6964b 0x9d25bac179033d)))) (q (q (q (w 0xb3c36e4b7785ae 0x28925bcc7870e06 0x9d2512c2f505e2 0x18645bdc5bb044e) (w 0x186617a82f30586 0x10325bec6390ba5 0x18ec4074b7f8926 0x9c25c1c4931703)) (q (w 0x12fc3174b8582f2 0x7760ee8164970f 0x9d4195823705d9 0x9fc0ca883902be) (w 0x143428481df16f2 0x178a5bcc4fd0a82 0xa1415582a703d2 0x8d42dd823f037e))) (q (q (w 0xbcc3c38703044e 0xd6c17a87850e02 0x9d40ca827e850b 0x52c0ef828504de) (w 0xa1611d850d0a12 0x9d42bd81670a41 0xbc42de85c50c6e 0x9fc576435b85ea)) (q (w 0xa1429a854f0a3a 0xb5c5bc878106b6 0xbd444c87990612 0x108425080dd0476) (w 0x1de417882f3084a 0xd6e222877c850b 0x2bfc3ba85cb050a 0x185c4988798850b))))))) (q (q (q (q (q (q (w 0x178e2bd84a10bae 0x292c17382831491 0xa0e00587850e02 0x84417486190595) (w 0x1a3433b869502da 0x2414181a70d02 0x260f981670016 0x1df420084450ee9)) (q (w 0x16ec004813101e6 0xbc428c851d0bc6 0x37417a82ef05e6 0x12a41ad87748013) (w 0x20d405987990802 0x1cac13b815d117a 0x108406e80090a76 0xbbc17982f1084a))) (q (q (w 0xa143a2822f0ef2 0x69e061886a8013 0x1df422282838eea 0xb2e3bc82ef163e) (w 0xa0e3bc82ef0505 0x23c41768103052d 0x5840b1824d037e 0x1c0c27e85411116)) (q (w 0xa0c16b822f0f0e 0x9bc5bb817d0302 0x374165879905ae 0x1e041428745045e) (w 0xbcc17884250012 0x9dc12b40098ef2 0x2621d80088207 0xa0e13b815d1179)))) (q (q (q (w 0xbcc0048b010ee9 0x2dda004c75d05de 0x14640b3857b116e 0x1d40cf42858a3a) (w 0x1cc1a542cb8a92 0x5400f86b286b7 0x2af22f1c7a50036 0x185e21a84310662)) (q (w 0x95230cc1fb0b35 0xd7a346c15d0462 0x173a380c38108a2 0x1040b248b7888e) (w 0x14740f9816c9493 0x13f441c4a4b8a32 0x12341f88870957b 0x16fc31d89a290e3))) (q (q (w 0xf3c1ea801a9347 0x170c2df89b895db 0x2de616788da9373 0x182c0f1828d037d) (w 0x545524b898c1e 0xcc0cc4aa58fb6 0x1d1c1204b8b807a 0x2af62a18abc8e8f)) (q (w 0x16625c6c491108d 0xc7a5c7c2050772 0x12a43fe4b91872e 0x2a260b08a889727) (w 0x25625cac12511b9 0x7545c54959824a 0x2e5e09280f89717 0x1bd25ccc2791315))))) (q (q (q (q (w 0x4c438c828311ba 0x95c14c8b990e1a 0x1bf413c822f12b2 0x256617f85108e1b) (w 0xb0c14c8b570df9 0x2a225cdc70d1272 0x2e6c12a87130272 0x24e413c81fd045e)) (q (w 0x34c3c5470d8e1a 0x216607888588f17 0x4f609e821b0e31 0x10ec40a4a898a6a) (w 0x2a242a786f4902b 0x18c07f4a898dfa 0x1bf40d18b9b824a 0xb340df825503aa))) (q (q (w 0x2a24389813902ba 0x8bc3fc81fd0166 0xcc0cf413984ee 0x2e5c37e425582b6) (w 0x4e6059813901ba 0xa0a389c1f90335 0xc2420941398272 0x26be0be89ae9513)) (q (w 0x1c7409e853d0e31 0x1bf409c86f50e1a 0x4f607784368273 0x210c21146f58942) (w 0x1c362e382588dfb 0x24ea38cc54d0ba1 0x10ec43f471d82c2 0x170c445484387d6)))) (q (q (q (w 0x2e7e14c8610973b 0x16b417584690aca 0x87c1e4813309ca 0x2e8e23484de9743) (w 0x2e962bd84a10c69 0x2e9e31b85bf086d 0x174256bc44115ad 0x12a430e4ba98c7a)) (q (w 0x14ec28d4bab8bb2 0x2ebe21f8430975b 0xd4a5d8c0c10485 0x9ec2ea4bb3870e) (w 0x289e23b8a26976b 0x2ec238cc27b0e31 0x4e437c813b027e 0x4ee25488de8273))) (q (q (w 0x29941cb85b11131 0x1be61328998827f 0x50241dc4fd1075 0xe440f2414185ea) (w 0xe4613c89ea83cb 0x2d6a4f5c3eb1665 0x10ec1d34b33887e 0x1e3e13b878e874f)) (q (w 0x20ea380c5550e01 0x1114396483b8a86 0x1dfe2f2877e8e5b 0x198a507c5e5141d) (w 0x9e457446638aaa 0x2d6e10b8aac95d3 0x36a5d8c1271289 0x283a06cc0d90022)))))) (q (q (q (q (q (w 0x1dc37940db8c72 0x1c43c94a0f8e7a 0x2844ce4bb78e7a 0x11ac23b835e933b) (w 0x4e405f8a1a9773 0x296c2df85069437 0x2a32283c60f0c26 0x1940c74a5b803e)) (q (w 0x4e43244a8d82d6 0x2eee31d88a28c93 0x182a5dec27b0ba1 0x9e42e94a219442) (w 0x88c51e868a8ba7 0x17942e442238272 0x28f606f84228d17 0x108406f83171165))) (q (q (w 0x12ca459c1390ffa 0x2a9a259c6910d7e 0xcd420746bf81a6 0x10da553c6bf0826) (w 0x11c41fe4bbf87e2 0x4e432b864906be 0x120c48283fc9783 0x2f160e181529787)) (q (w 0x18da5e3c6250b91 0x18e44514bc98b22 0x2f3625f84369797 0x2f3e0f581f30b55) (w 0x2dfa578c5b115e1 0x71c3314bd18872 0x5425e9c5a70b56 0x4e4337864f00ca)))) (q (q (q (w 0x40e117810297ab 0x8525ebc2af0bf1 0x15c21a4215825a 0xc9c4cd4bd980a6) (w 0xd6e185835a9337 0x2f6e2ef84ad0c39 0x215a5eec6ab063d 0x2f7e09c84ad095e)) (q (w 0x28ea400c2291001 0x15cc3054be18c76 0x2f962e1841297c7 0x2f9e271837509c1) (w 0x1d7a4d6c1391359 0x4e4453475f8272 0x192e09c864a914f 0x27ca326c1390c99))) (q (q (w 0x4e432b49f38272 0x193e09c864e8caf 0x1a0a32ac1390ca9 0x4e434246838272) (w 0x246609c89188d0b 0x19ea329c1390ca5 0x4e40d6467b8272 0x3609c800c835b)) (q (w 0x29f242bc13910ad 0x4e452b4a7d8272 0x4e609c874694af 0x1d1e2c185870fa1) (w 0x14b25f4c5411641 0x13f40bc8beb8a86 0x1b4325865a97db 0x54432a867097df))))) (q (q (q (q (w 0x246433a816c97e3 0x15442218bb497e7 0x2fde2208ad497eb 0x2fe6251846b09c1) (w 0x7c00a801b0db1 0x195c1af4bfb8f86 0x2a3e0958a8e97fb 0x2ffe1f980e90861)) (q (w 0x2c1c01983850695 0x182a600c3030712 0x17145f54c038b82 0x5d60a2817497d7) (w 0x8fc120802d17e1 0x18741cc85a6805b 0x6e415f4bf18b06 0x70c09c4c05835e))) (q (q (w 0x3fc12280e10052 0x6b45414c0781f2 0x302613b890a9507 0x302e0bd83310a5d) (w 0x303625384a30d61 0x2342607c1ef0b15 0x9ec139826f02e2 0x121c066895c91a3)) (q (w 0x304e16786369823 0x14ca3c5c2770f15 0x11e41ff4c1582f2 0x11e430987e2982f) (w 0x2d3a60cc55d08d2 0x15842ae8c1b8a82 0x307e25487fa983b 0x95c2e480a70d39)))) (q (q (q (w 0x30862b085631256 0x2d3a33fc12f0cfd 0xf2a5a7c5610aba 0x157c5934a3f947e) (w 0x30962b488569847 0x2bae1368aeb04dd 0x2d3e3d2854f169d 0x309e07c80b31511)) (q (w 0x15842b183eb0b91 0x52c4ac4c29845e 0x2f7632b8bdc92b3 0x14cc4a4c94904e9) (w 0x157c2b087969857 0x15742b1860a8f2f 0x142c5248508985b 0x15842ae81b5185f))) (q (q (w 0x30c61f485ba836b 0x12ac26c89f307f9 0x255a619c7870aa6 0xbe24abc55f0ac6) (w 0x231a61ac03f0146 0x1d4a463c5610aba 0xfac5e84c378552 0x124c1f58b0697a3)) (q (w 0x30ee2af8bec9873 0x30f62b0855f1829 0x18da61fc1250ed5 0x31062af8563097e) (w 0x2e1e2af8563170d 0x215a621c2ab05c9 0x20ac1384c4583ea 0x3bc139482b845e))))))))) (q (q (q (q (q (q (q (q (w 0x8a411588a6988f 0x312623c88e2914f 0xba2625c64f152d 0x3bc21a4c4d8262) (w 0x314606e8274989f 0x6141124c538586 0x31562638636844b 0x2c9e2af82c3164d)) (q (w 0xba2623c2c3188d 0xb0c5684c57824a 0x3166184834a95a3 0x215a62dc0cd10e5) (w 0x9ec0da4c5d8b02 0x313262fc8a5036b 0x17642fb4c618436 0x174662f85d098c7))) (q (q (w 0xfdc00b88c70305 0x158c117882b0b92 0x1f0c19d836d0376 0x15842af85d10c7e) (w 0x32449e85088377 0x1e941f081bb0ea6 0x15842ae841710fa 0x6ec4d587b48377)) (q (w 0x6d613c81b48377 0x6ea1b6c3df07fd 0xf841fe41bb836a 0x1e9423c84430f6a) (w 0x157428482ff10fa 0x17542b081bb0fc6 0x20ae2e8863d0f86 0x6ec2e8844b0c85)))) (q (q (q (w 0x152c0da85d51056 0x6ee1618b5c836b 0xb922e8c8870ea5 0x3bc523482b8436) (w 0x317e23c88d6910f 0x1872632c229047d 0x13c2633c4ab0b0e 0x2a1a634c4c10872)) (q (w 0x194c3634a8788e2 0x22e609888b898d7 0x29d2636c4af06bd 0x10fc4b94c6f858a) (w 0xe5c578842092e7 0x11c535800c95e3 0x30c59780ff1022 0x11a424987a514a6))) (q (q (w 0x1e1c2ae85630c22 0x1f0c09282eb0532 0x31c63ed87390436 0x86c63889810fc5) (w 0x27ba638c7db0e72 0x64a639c8570502 0xbfc0a5886b01ee 0x2984284850b0f6a)) (q (w 0x15842ae855f0a82 0x31de5f487b498eb 0xf2a496c67b1259 0x30743e74c7980d6) (w 0x2e43244c7b932a 0x3fc034865498fb 0x31c6638876a98ff 0x1394640c68513f1))))) (q (q (q (q (w 0x73c60c82c5058e 0x19141748a070532 0x1e1c2a9813105d6 0x6d43ed84d70c2a) (w 0xffc06388ce9907 0x18742d885df07fa 0x137c1e283bf0b3e 0x32163ed87870aa6)) (q (w 0x632643c1f10321 0x30cc644c1930092 0xf1433188cf039a 0x294c4a284ab124e) (w 0x1e1c2a98127140e 0x6d43ef87db0a7a 0x30ce10d876a924f 0x1f6c39c8c71124e))) (q (q (w 0x11a43228c2c924f 0x6d426b861509c2 0xe9a616c7e3024e 0x44a645c4e508d2) (w 0x21fc0e881cf0166 0xf1426c86630876 0x129409387871916 0x12a43da83eb0956)) (q (w 0x249c3d287db185a 0x31d44a241d198e2 0x1f7c29e89dd0f9e 0x31da493c7db036a) (w 0x27743e789270952 0x1f7c3ed853d0abe 0x249e3ed8c33036a 0x128425488870f69)))) (q (q (q (w 0x249c3d28c2d18eb 0x74639c8c7103a2 0x31ca493cc830ed5 0x12ac493820b0b42) (w 0x11e44418c85094a 0x159c2b487870aa6 0x31ec3ed49278fb6 0x12844434c2d8bb2)) (q (w 0x1e9463a8c2c910f 0x7442ec88c1124e 0x31520e8c73918e2 0x23062af856305ae) (w 0x158c62a49278fce 0x30b63f382c30abe 0x157c2b182c30c6d 0x315625081d10fce))) (q (q (w 0x31ce2ed84510be9 0xbac63ac469173d 0x15742b1813109c2 0x18c263bc76b18e2) (w 0x1f9c2af85630c8e 0x6d463884d703a2 0x20420e8cc770586 0x27e263bc7fd01e6)) (q (w 0x31ee27084e308da 0x320e06f80e10cad 0x31c4642cc4d0ed5 0x31c46428c5503a2) (w 0x7463ed87391866 0x1ce62ee82a30bed 0x15f4619cc3b0f9d 0x31560e887db0b56)))))) (q (q (q (q (q (w 0x10843e783151879 0x177c1f38995187b 0x30ca638c1d10fb6 0x1f3a619c37713ba) (w 0x30cc42b4c8597da 0xbac62a8af1055a 0x1e1c2a98c71024a 0xb1416381d10fb6)) (q (w 0x14dc3cb87ce9867 0x1f7c61987978a6a 0x30ce0e887db036a 0x1f9c593c63b164d) (w 0x30f2619c7c31866 0x1f6c31187ff0afa 0x1f0c619892703a2 0x3212619c7e30ed6))) (q (q (w 0x9dc61b4c718afa 0xddc2b74c47988e 0x311c0bc87cf13ba 0xab434286cb18aa) (w 0x1f6c2a9812505d6 0x1f9c16282c703a2 0x1f7a623c2c31882 0x7443ed81b50f2e)) (q (w 0x311e3b58c4718ab 0x1ed46238c570ed5 0x146a619c7c31866 0x1bf42d780e117e6) (w 0x3214645c57d132a 0x1f6c2a9855f058a 0x323662a81d1030a 0x30f2647cb270fce)))) (q (q (q (w 0x154c52f87ff1916 0x74462a81850fb6 0x85c1078c8f124e 0x30f63f1876b0fb6) (w 0x2f52645c2770ff1 0x904122802b0456 0x1e1c0648c5b01fe 0x322c3a989c10f4a)) (q (w 0xb1448c80ef0982 0xb7c16d8b270fce 0x85c0e885530586 0x188a593c7db041e) (w 0x1f6c0e8855f18e2 0x2e1e31d8b8697ab 0x2e1c3f38b2717a9 0x2f560e28856964f))) (q (q (w 0x30f43da8b270ed5 0x2c9e3f187c31866 0x176416388f51919 0x1f0c5938c2d0fb6) (w 0x249e3fd8926985b 0x1dac59387c3185a 0x157c4ca8c84985b 0x1f9c2ec87db03a2)) (q (w 0x1ed43e182c31882 0x1f0a616cb27185a 0x249e6168b27124e 0x1f3a593cb590ed5) (w 0x157c29a853714c2 0x30b60da87df0ac2 0x169a619cc3b03a1 0x27e42d58c3b838e))))) (q (q (q (q (w 0x1445f9816d0cf2 0x178428d851903e2 0x26542be85af0bbe 0x1e1c2a98c330f9e) (w 0x249c62a81d1030a 0xbfc4354c3d8fb6 0x193c18a80c70696 0x1ac421080df01c2)) (q (w 0x11ac1f087fd089a 0x135c3c3855307f2 0x2d3c3da81b5124e 0xefc1de84e117ce) (w 0x7441e486ef00ee 0x249c3ed813109c6 0x85c5cf82ea8ddf 0x1bba5cfc55d0ac6))) (q (q (w 0x1f9c31b876b09a6 0xb0c2af8563187a 0x138463a82e68ddf 0x249c2ae85630262) (w 0x30f63b586ef0fc6 0x254262acb4f03a1 0x1ed45a7847918ee 0x2d3e61e892703a2)) (q (w 0x31c64a881310ed5 0x1d4c474c8e90ed5 0x2d3c63887a51852 0x1bbe4938c3d0dde) (w 0x195a493c481128d 0x3fc06f80e10056 0xd7c61f894781f2 0x1e1c2a984af095a)))) (q (q (q (w 0x308a5a7c37b0dde 0x30c5a787e70c76 0x2f7a5a7c7e30f86 0xba4156829d041e) (w 0x154c3b5812505ce 0xb0c37787db0f0e 0x158c31d862e9847 0x308c5a74c298abe)) (q (w 0x30c435881106f6 0x1f8c3e18c290fce 0x169a5a7c6ef0942 0x85c5ef83750702) (w 0xb1c162812505d6 0x1f6c3c385530c36 0x1f9c5ab8c238dde 0xa6437784a11852))) (q (q (w 0x158c249855d0c22 0x1f8c5a787a50ed6 0x1143964c3d8f86 0x2cc06280b70c9e) (w 0x1e1c2a98717180e 0x124c2ae86110532 0x27408040458ac6 0xa0c059810f01f2)) (q (w 0x246433480450ea6 0x30fc17582170d06 0x1f6c2a982c7058a 0x30a43f384ad03a2) (w 0x184414c86ef0942 0x1dac2b184930aba 0xa643b58c3d16ae 0x2d3c3d284930c22))))))) (q (q (q (q (q (q (w 0x1f0c3f1855d0ac6 0x9140188138808b 0xb6c10b875310e6 0xb0c62382c71916) (w 0x7443ed87870aa6 0x1f8c0618b870fce 0x8bc42c8c208cd3 0xb9c14c8c3704ee)) (q (w 0x11c06e81d10cd2 0x1dac06180f901fe 0x1f0c02287b5187e 0x2ffc5a0869c8cd3) (w 0x1e9421c83eb1872 0x128402287b50cd2 0x1163e187e30dde 0x19a625489570fcd))) (q (q (w 0x172434ec3df12bd 0x1c5e2b08563045e 0xa6410788010d05 0x30645cf85ab152a) (w 0x154c23484d908ee 0x191409886ef0f0e 0x135c3ed81b50c2a 0xf1401889f290b3)) (q (w 0x13941ff840311c2 0x154c255857d10b2 0x1bbc61987cf0f0e 0x32407c80ff008e) (w 0x1f6c09887170ea6 0x154c49887e68aa7 0x1bbc250855f0ac6 0x154e02287e30ed6)))) (q (q (q (w 0x19a637786690f69 0x1e9433488870ddd 0x1ed2022c0450aa6 0x1e9417f80c910d6) (w 0x30742848753185a 0x14d429b87cf118e 0x1f7c2b0855d008a 0x1160e887db036a)) (q (w 0x7442a9c0b30505 0x1ed41f080451326 0xb0c173455d8ea6 0x19a610a806c8ac3) (w 0x169a2aec55d18a9 0xdd62b385f506ea 0x1c5e0228c231105 0x1c5c3c3c6370fcd))) (q (q (w 0x158c15582e70586 0x1ed437784a10abe 0x1dac61f855d008a 0x6ee0dd87ce8abb) (w 0x23045c28c8b0fce 0x1f6c13b822f01de 0x15743e1804503a2 0x1dae07789c08e2f)) (q (w 0x1142ec87170ba1 0x1bbc250876a8ba3 0x15742e887a50f86 0x31041618b268ba3) (w 0x1f0c2ae85d10fce 0x6ec645455d808a 0x9dc11780ef170a 0x1ed43ed804503a2))))) (q (q (q (q (w 0x6ee2ae86ef0952 0x6ec3f386470c5d 0x1bbc250855f0ac6 0x1142ae84d70be2) (w 0xb1434141bb836a 0x21e402245d1858e 0x157c2b182c30f0e 0x1d4c2ae86ef0942)) (q (w 0x6ec3a988e90376 0x7443cb80450aba 0x1160da87df0fb6 0x6d62be89b31011) (w 0xd7a0ddc3e11785 0xce428841d1873e 0x59c28f43398686 0x157e2d7851a8abb))) (q (q (w 0x24622b1c57d132a 0x7d428d462f9656 0x61c11f46ef83e2 0x2c8c2dc88d8830f) (w 0x19407080fa8e2f 0x1e1e02881908ea7 0x16aa3cbca790319 0x17423d2c3a30732)) (q (w 0x1f0e17587b5855a 0x27d23e7c4c717c1 0x72434147db8c76 0x64c32a81f10502) (w 0x38417482eb0322 0x109207ac0f301ea 0x1f7e64186570636 0x156c0d586810b75)))) (q (q (q (w 0x1f8e1cf89b68d03 0x3fa3f3c1f10319 0x15643404859824a 0x21e631087728d03) (w 0x221e3b287cf0ee5 0x63c0c981eb02dd 0x3e46418bb89183 0xf841ff84db094e)) (q (w 0x23862578886918f 0x384474c0df0c91 0xdec210895785e2 0x15040b3852e92bf) (w 0x257c0158031031e 0x108418a876709fa 0x175c30e49c187c2 0x2f4c3b64a798c22))) (q (q (w 0x48c34786b70796 0x1da42f8847b08e6 0x63c28b8a53062e 0x2704324802b0062) (w 0xffc1bd80e101be 0xf84200842105e2 0x26dc3b84b278ffa 0x145c5bb8773164e)) (q (w 0xac018818f02ce 0x37411789c10c92 0xbc43fe80e101be 0xffc200837b0842) (w 0x494529451787c2 0x8bc5bb49c192be 0x145a595c7f3164f 0xf841ff84011382)))))) (q (q (q (q (q (w 0x192228bc0c30ffa 0x2d0606f89c185de 0x2d3e3b488e10d1d 0x1db41e5857d17a5) (w 0x23844438b4f0d6e 0x4944c981230ee2 0x2d0452984db05de 0x100422b875306f6)) (q (w 0x1ade28b83e107fe 0x494470cb270ee5 0x19dc3408691095e 0xbbc35b88c10ce6) (w 0x59c52980df01ba 0x2d040158031031e 0x115c3a983ff06f6 0xf84200823b0a2e))) (q (q (w 0xf2c2d387d88d6f 0x15542ab86a10d76 0x1ac26d88cf0602 0x3ec07c839d00d2) (w 0xbbc1bd86b7084a 0xf841ff840108ae 0x28ec3b943cb8a2e 0x1ade1b984e48a2f)) (q (w 0x1aee0c78bc50321 0x19221e5c0c30795 0x2d5e42c8b4f8056 0x1cac3fe80df01c2) (w 0xf841ff840106f6 0xac4674b878796 0x2e7e21280fb073a 0x136c5e1c02b01fd)))) (q (q (q (w 0xf8420083ff118e 0x320c6368740918f 0x3fc39f802b0f9e 0x231c39981251326) (w 0x1cac5c38457173e 0xffc200837b0e6e 0x2e7a5c3c3cb07c2 0x10041bd87fd08ae)) (q (w 0x1ca25e2c3e107fe 0xf2e06183cb170e 0x1da25c3c8350eb5 0x30662aa855b159e) (w 0x1f0e53e87c305d1 0x1d643a687cf0eb5 0x10044af87fc983b 0x9124afc3e107fe))) (q (q (w 0xb0c43c4c218212 0x24bc13988330b66 0x9143aa48798e86 0x59c43c821b05c2) (w 0xc4529818f0326 0xf84200895f0056 0x1d5243cc7fd01ba 0x1d0c07a895f8436)) (q (w 0x21e406480c70ea2 0xbc43fe80df04fe 0x172c1e583e10842 0x1d445a08b9e81eb) (w 0x16ea43cc2ef0ea6 0x2d3c2ad85590456 0x23a25a0c0fb178a 0x21e45a082ef0ea6))))) (q (q (q (q (w 0xdec17784570ea6 0x21e61f083ff0802 0x1d446418c6d1839 0x3d41e5887891d3) (w 0x8b632a822c90f3 0x1d0a43cc0c310f1 0x21e41e58a53024a 0x26943b48bde9683)) (q (w 0x8a417081c504fe 0x2d044978245044e 0xc40c7819303d6 0xffc20080fb06f6) (w 0x14063806914a6 0xf2c1f080f510f2 0x4c427240058b96 0x188c22a81d081eb))) (q (q (w 0x25920e8c5d10c42 0x1f3c41a873f044e 0x74632a81d085c3 0x308222ac37b12ad) (w 0x2d3c07f84550062 0x1ff421080df01c2 0xffc200837b0e56 0xf2c1f087270192)) (q (w 0x4944794455800a 0x12bc1af8c830056 0x2f1406e82e10e82 0x1cdc395872904fe) (w 0xf841ff840106f6 0x32422a84570e66 0x172c1e580050e4e 0xc461088f285c3)))) (q (q (q (w 0x1ca222acc830056 0x2d3c07f84578262 0x231c3fe80df01c2 0xffc200837b05c2) (w 0x1c9c39587370192 0xb861f083cb000a 0xf2e2c882d911b5 0x74243cc21b13fd)) (q (w 0x276c56c41d18cae 0x1144ea492f8ac6 0x25960c0852e92af 0x26962eb8a6f04dd) (w 0x27562ad85590b75 0x276e0a682a70489 0x18824ffc07d00c1 0x138a537c5e10502))) (q (q (w 0x1bfc1674b41872e 0x308e13a8c21808a 0x1922614c2a318c9 0x19261ff840106f6) (w 0x253a616c63b0f89 0xee431b4c338532 0x28ec3e54c37823a 0xee01d81dc9873)) (q (w 0x51413641dd8a1e 0x18ec3b24c3d828e 0xacc1224c3f8ee6 0x30fc61c4c41829a) (w 0x128425384af0f92 0x31563518670988f 0x16f42844c658602 0x31c62c88bba98db)))))))) (q (q (q (q (q (q (q (w 0x16b263ac57302c9 0x1140df45ad8436 0x1fe022807e837f 0x1b7245dc0451175) (w 0x11448646dd808a 0x232602288c8921b 0xb3a455c0451155 0x11445742cf808a)) (q (w 0xb4602282d0915f 0x27924e9c04513a5 0x1143c149e5808a 0x5602280148f07) (w 0x7a00dc0450035 0x114574401f808a 0x29ee0228a7a95d3 0x2e2257ac04515e9))) (q (q (w 0x1145bc4b89808a 0x2bb60228aec96f3 0x234252dc04514b5 0x11460948d1808a) (w 0x11602281749827 0x1b6a0baca290fc1 0x3ac1394c85802a 0x2f5c0dd88569917)) (q (w 0x5a40c64c8d949e 0x160c28004991f 0x7ce0f981f113dd 0x32461ea83cf143d) (w 0x5400f801b0dad 0x7c00d8c849927 0x1b9e17f86e6990b 0x325600a801f09f5)))) (q (q (q (w 0x18ca64bc3870c15 0x15cc4244c219842 0x1360268a4a9933 0x3f432b804b0849) (w 0xf8409880b91906 0x326e2d9823e9497 0xd3264ec27705c1 0x150c5b04c9f80ee)) (q (w 0xa6c15386829943 0x329606687589947 0x2cc653c28305c1 0x32ae064874c9953) (w 0x22ba64dcc9b0bf1 0x50c12c4cad83d2 0xb645e44caf828e 0x32c61b986629793))) (q (q (w 0x292a659c2a710ad 0x5746044a4b818e 0x32de23d88fe996b 0x59c0bc851f0f7d) (w 0xb5c1ce83a304da 0x1144242877d0966 0x1ccc64e822f11fe 0x256a65cccb7000a)) (q (w 0xb3c5664cbb81ba 0x3e406e8834959b 0x30c3e78771024a 0x32e44c88c9d045e) (w 0x32f623d874c9973 0x231a65fc4510965 0x32fc47f4cc19496 0x330e16a8b88997f))))) (q (q (q (q (w 0x179431d8cc58c66 0x1d344c88759198f 0x128465c86fb196e 0x32465bc8ff08d2) (w 0x32e457f88c69973 0x83c60348c7996e 0x30b409282a91142 0x12842598c39188e)) (q (w 0x10041bd87c90efa 0x11441f088c71956 0x264465b823b11fe 0x221e4438770918f) (w 0x8344504c0789ae 0x4340e5813900f2 0x193c33086670202 0x49440082450062))) (q (q (w 0x38406f8c070552 0x1004259839d084a 0x135c22883e115fe 0x121c65b80cd118e) (w 0x1d9a106c8ff090a 0xb340df44b3957a 0x2af43eb42cd85a6 0x30b61068772918f)) (q (w 0x30e62538cc11771 0x147c0b68cad1969 0x2e1432687d70ce6 0x37407080df0056) (w 0x3e407f839d0746 0x30c0928cbf0802 0xf841178c9d090a 0x1fcc39280050e82)))) (q (q (q (w 0x1e646168c391322 0x1e2623c8ff041a 0x43417181cb011a 0x199c13a81010586) (w 0x1f5c32781790cc2 0x3fc12285190056 0xaa411385b70452 0x38406f8b23024a)) (q (w 0xe741d1842501ba 0x324200837b197e 0x30b461c8c470eb6 0x1d0447f845107c2) (w 0x2361068799000a 0x40623d8c7709c1 0x10020e5cc9d0e85 0xf845258c831786))) (q (q (w 0x4060468100841b 0x3fa171c0311165 0xc43244661969e 0x133426a8a1c8ccf) (w 0x5cc042806091ff 0x5ce09988fa810b 0xc0247dc1db0c25 0x15c450e435586aa)) (q (w 0x1ff406e884a9497 0x16bc0dd484b811a 0x8c18b851b1782 0x18dc36d874f0af6) (w 0xb5c0b3817702f2 0x170411b84c71066 0x37c60e8b870842 0x1d343fe80dd01c2)))))) (q (q (q (q (q (w 0x2341f0884b0e8a 0x327a425c2e10202 0x264460e4bc187b6 0x212e080884b193a) (w 0x2fea616c2370db5 0x1faa61cc4cd09aa 0x4b43764c478c76 0xd3c031807701fe)) (q (w 0x1d9420082ff0a9e 0x11346558421062a 0x172c1f0841707f2 0x1ccc425823b011a) (w 0x90a080c101000a 0x212a226c4010cce 0x4060808c07130e 0x2d5a4c3c0c91095))) (q (q (w 0xffc200837b01be 0x10840278aff130e 0x212c08087fd07c2 0x199c1224101811a) (w 0x212e00d8c948ccf 0x2ee24c3c1010ee5 0x83609884e1041a 0x11cc07f802b1165)) (q (w 0x10041ff837b024a 0x8bc5c287d70186 0x1d041f0875b193a 0x3740808799000a) (w 0x261c04687fd01c2 0x11cc17182449167 0x1ff407087990552 0x100446b837b011a)))) (q (q (q (w 0x4041f088b30192 0x108418a88c7130e 0x143a0808d07c2 0x8bc5c2408d8202) (w 0x2e142e288388203 0x152441c42e38a92 0x39435a48b38dae 0x5c4169827301d6)) (q (w 0x1bfc3c78103115e 0x35c41b82548f1f 0x5c416982730142 0x141fc8cb5115e) (w 0x322a41bc78f0dfe 0x20dc3b848c782ee 0x72c3a1899105c2 0x20de14b81be8397))) (q (q (w 0xaf445782cd10c5 0x39407586d8930f 0x2e4063865696af 0x22ce17e88b29773) (w 0x1004408837b173d 0x23421282f1095a 0x4945e14b9f87c2 0x233e17788ce9787)) (q (w 0xdec1af8125128d 0xbbc25784ad1022 0x2341f080b30802 0x187a4a3c1cb194e) (w 0x17442b68c078b0a 0xfec5eb8c8d11a6 0x17640dd86930d92 0x1b264578cb48377))))) (q (q (q (q (w 0x22bc60481550599 0x31de156856e97af 0x322e1f08ca90801 0x21625b0c15d16c1) (w 0x74432e82ad0cd2 0x108402782f10c9a 0xdec5e181d187c2 0x251c3fe8ca91022)) (q (w 0x322c002808d0396 0x19a64a387fd01be 0x216655e881317d9 0x69c3a281bb1309) (w 0x2340e584ad095e 0x2f0437141bb8cd2 0xdec5e188e8928f 0x6ec0618811173e))) (q (q (w 0x72c25484ad034e 0x6ee3348745011a 0x3fc096854f128d 0xc543a681d10056) (w 0x1c9c1f0842105fe 0x7461bd83fb01be 0x108410681311681 0x7444a9420d87c2)) (q (w 0x6ec3fe81a7041a 0x1d1404681cb07c2 0x25e40d3c0050cd2 0x72e0e6823e8377) (w 0x74630f8c0f05c9 0x16a2106ca3305c9 0x11545e242e58b0a 0xdec1af83fb034e)))) (q (q (q (w 0xbbc04684af095a 0x11560d3894b0376 0x14b440982d3162d 0xb7412246699072) (w 0x2d3c32480ff0062 0xfec17783e101be 0x2c8c49f804f06f6 0xf8421081a7011a)) (q (w 0x12ca16ec4550ffa 0xfee1f08421062a 0x26541af81f11445 0xfec56c83170ac6) (w 0x6ec1bd82ef011a 0x1db422a83e10842 0x2360dd82dd08e6 0x1ac20ddc1510485))) (q (q (w 0x2344a542dd8cea 0x1f32046c2e1034e 0x1abc28d80e50202 0x8b433b802302da) (w 0x155c0d481ab0d02 0x1d4439b87850ab2 0x37c05c8b968203 0xc6c55e87cc834f)) (q (w 0x4040708425062a 0x69c3b441018e6e 0x187c16188c70202 0x155c2ad83e10b76) (w 0x327400287370ab2 0x1f32080c08d0ea2 0x155c0b381790a36 0xb5c13641a78ab2))))))) (q (q (q (q (q (q (w 0x1f940028737034e 0x1d4464e822f0202 0x31445cb4101811a 0x1f3c3f2861f0586) (w 0x69c11385570f82 0x1da456787e10192 0x1cdc2ac83e10b76 0x15542ad8101000a)) (q (w 0x3745bb422d811a 0x12a426d87e501f2 0x235c0d38227045a 0x16ec00280c90e6e) (w 0x4042ac83e10ab6 0x2ddc3f24101811a 0x4043fe861d01ba 0xf842dd8227034e))) (q (q (w 0x1cdc2ac85570ab6 0x1e4a002c005011a 0x1752046c0eb01ca 0x14b2080c5510896) (w 0x18fc38c422d9026 0x2ea21fdc75905c3 0x80c40944558a9a 0x2e145f582730967)) (q (w 0x952171c17905c6 0x24ac45781710a9e 0x1fbc38f822f011a 0x136e00283e11326) (w 0xb344ab8863106d 0x302406b81550146 0xfe426d89871256 0x264c3f7871f045e)))) (q (q (q (w 0x30c141800507c2 0x136e23c88f88147 0x19de1358b8b0599 0x261458a81010f91) (w 0x9b40b888af0d03 0x28406b89250cee 0x8bc06183f90506 0x35c65747fd8146)) (q (w 0x1ff4474c01d0026 0x1b2434047fd87f2 0x1ff40fe8271028a 0x1a06051822f0186) (w 0x1b26050867701ad 0x1b043fec155059d 0x9b43648925126a 0x1af2364c0a1045e))) (q (q (w 0x264c3f948f9930a 0x11543e4493f87c2 0x24fc4c2881108f6 0xa0c3648171115e) (w 0xfe405186810186 0xbec34588f88d93 0x1b2449286c105fa 0x1a0414180a1045e)) (q (w 0x279a340c0c30146 0x4c06b46c98142 0xa0c05086c90d02 0x22bc383468187f2) (w 0xd1c0d146c984ae 0x78c2a685110baa 0x94c14681bf03aa 0x7f413881450d92))))) (q (q (q (q (w 0x1a0465a822f1272 0x143b740a38146 0x22bc4c9877084a7 0x19dc13681710d03) (w 0xa0c05080d7124a 0x94c11783e107f2 0x1a02129c3f911d2 0x5140fe8cb507c2)) (q (w 0x28c129822f04e2 0x11543a640a38186 0x115631c882c84a7 0x151c40384b31071) (w 0x12ce13885c504e6 0x2c544c983fb0e99 0x11ec12943fb87c2 0x1d5c1fd875b1022))) (q (q (w 0x1d0c06180a3000a 0x28413940a38146 0x66c0cf81f9176e 0xa0c0c2854f04aa) (w 0x32d4457817102ba 0x24ea129c71f0fde 0x9dc3ab425582b2 0x28e00280a304f6)) (q (w 0xfee1e983d90eed 0x26ca33bc4c50eed 0x15cc0df46818afa 0x272c49d81be8d93) (w 0x68c0fb88af0d1a 0x193c606419f833e 0x574434819e83ef 0x1a360988950833f)))) (q (q (q (w 0x9741188155037d 0x159c612423184ae 0x16562ca86368e0f 0x2eea416c63d0b9d) (w 0x125464248698b1e 0xb1c10648e9891a 0xaac4898ace841b 0x244e10782e491f3)) (q (w 0xd3c1a983a90665 0x12ce0bc84b28667 0x18da49fcc8306bd 0x14424a3c11d171e) (w 0x252e2a7815f061a 0x2ed24abc03110e5 0x23424bcc54d0896 0x18ac4034985859a))) (q (q (w 0x261e0bc8b8504e6 0x261a4d4c9a905f1 0x3ac35e49878a8e 0x150c5ba49b381ca) (w 0x120c23888569397 0x15b6635856c88e3 0x1bcc4f3c12d03fd 0x2c5e16982749447)) (q (w 0x2032591c17910b2 0xc5c5fe480d8942 0x204c41c4b418636 0x2e162ef899496eb) (w 0x153c5aa4b8b895a 0x123424a877696ab 0x2ea609287f6973f 0x1bca333c66710e5)))))) (q (q (q (q (q (w 0x182a5e0c9e7026a 0x2f0e2b8830518da 0x199a5f5c0290489 0x37c154879107c2) (w 0x32409280f901c2 0x143b780050146 0x12ce13d84b28147 0x2ff613d81010f89)) (q (w 0x303e070831b131d 0xcea42dc85b0481 0x3744974a8b9516 0x250c3e5492f8846) (w 0x18c41db89f4984b 0x4bc4804c6b8bca 0x4be09789369203 0x2c4a43dc54510f5))) (q (q (w 0x80413949378896 0x323622e8c849917 0x24da510c5711441 0x250e4a18765103e) (w 0x30c34f89370ec9 0xb34457890e992b 0x327649c81fd121f 0xb4264fc3d10699)) (q (w 0x27d416c88af1932 0x17c45c988289933 0x327240fcc95103e 0x1bfc40f80dd04f2) (w 0x143240fc9430e86 0x1432414c50918ea 0x258a4a1c30d02c6 0x1f424b1c86b05fe)))) (q (q (q (w 0x1fb25c9c7350a7a 0x1c6a63ac7410a7a 0x14b264ac6f70a7a 0x14f43934ca78b22) (w 0x57c6504ca98eaa 0x8b42974cab861a 0x46425d8818845b 0x180c4544119823a)) (q (w 0x16bc4ca48a988d2 0x1986330886a995b 0x32de3e7869f0f8d 0x314265cc53d0ed9) (w 0xbe41018bc5046e 0x2fb442c8cab0656 0x14dc3b38971157a 0x1da43ae80c90eda))) (q (q (w 0x32e439487430dfe 0x185440f876f000a 0x6fc0228ca692e3 0x230e18288c298a3) (w 0x8e42e483f5143a 0x1ad412a8b1d18a2 0x1d9c5aa84fd1956 0x1dcc2f2876d0a6e)) (q (w 0x1bfc65c872912e2 0x207c3b780050a6a 0x2d8417f8b008473 0x14f429b87290ece) (w 0x14d41f082390eda 0x8e640f876f000a 0x188430e82c51359 0x25c60908560903f))))) (q (q (q (q (w 0x2a2e2de85d71515 0x28ea46dc59911b5 0x13142774b018942 0xb3436e4b61879e) (w 0x1ac09680fe994f 0x133426a8aa49973 0x17945108cbf9476 0x215a660c3e10fda)) (q (w 0x33260df839503d2 0x179c2f48573143e 0xa9c14d860f0c26 0x1e643f282eb0532) (w 0x24243074ccb8e4a 0x8e466585e5199b 0x11a423b854b1786 0x8e40988bf911be))) (q (q (w 0x7a42f486c89997 0xa64651860f0c26 0x11a423b869305d6 0x1c943cc87e51022) (w 0x8e40988bf90436 0xb5c59b46c9894e 0x86c66584a10d92 0x1f2a364ccc10472)) (q (w 0x30e451d4811926e 0x20442f28a21126e 0x3092364c6c907c2 0x30c364863f0c72) (w 0x2046266884a8d93 0x2f8c1678b3718d6 0x18e42f286f708d2 0x30e458088de9873)))) (q (q (q (w 0x24dc39980c91442 0x1b243a085e50c72 0x1f42364c23907c2 0x183c2eb8a8b103e) (w 0x199c3c68299054e 0x11dc2348bf90f1a 0x37c07083e111be 0x12a411c813101f2)) (q (w 0x1d1c34985d0903f 0x2974545861d0c42 0xa64153860f0bae 0x11a423b821b05d6) (w 0x4c446f881f17f2 0x1d1e57f82390952 0x277240fc04f1131 0x152c3a34a218a72))) (q (q (w 0x15cc664884a8e8f 0x183c30985e70bd2 0x1cdc14c82a70536 0x37c5e186670dee) (w 0x2fe4234847701c2 0xf8409888df01f2 0x1d1c57f82390952 0x24dc3e247478a96)) (q (w 0x2f0e27e87be9517 0x8e25fcc22b0481 0x86c4ba8c398552 0x1d1c11c8a8b1983) (w 0x24dc3994a8b8d92 0x32436487471516 0x2a2e58a82388e8f 0x8e2664c3770cc5)))))))))) (q (q (q (q (w 0x2a2c3e287331982 0x1b2636487470c7e 0x31ac06d8c8d0c1d 0xbac1618299166e) (w 0x86c09885e5189a 0x1b24393875b0eaa 0x24dc3a647478472 0x1d1e3648747191b)) (q (w 0x3232660c06501f9 0x1d1e36487471516 0x1d342548cbd09c1 0x4c431c875b0c7e) (w 0x1d1c31f874d0472 0x8a442b46c98d92 0x236e63588da8e8f 0x2d9a646c28d057d))) (q (q (w 0x5f458b4cbd9992 0x15cc47d893a962f 0x25d6154897491f7 0x26ba665c20f1945) (w 0x15fc62e4ccf8b22 0x8fe0a6823e98bb 0xfda668c2a90ead 0xa5c231c0af08c6)) (q (w 0x174214bc2351196 0x15ec49849db93b6 0x266e21f899a99a7 0x1e2a5dfc4c9177d) (w 0x14f443c478b845e 0x27ce17989f290f3 0x2f724eec53713b9 0xbc45a74bdd85e2)))) (q (q (q (w 0x261e13d8986969f 0x2322118caa30461 0x9dc12948c9995e 0x1c1e2aa870684a7) (w 0x31725a0c2f11681 0x17044d24c5d8aae 0x2bc61cc8af0934b 0x2d3a4cbc63f132d)) (q (w 0x9f40804b4f8096 0x304615b8c108203 0x21ea3c7c2770f1d 0x31c45c4487b8c7e) (w 0x112c56a4c7193ea 0xb34050826e95ab 0x249412b816101ae 0x32be11782791216))) (q (q (w 0x243a64cc4c71931 0x7f41388939028a 0x9e409880f901ba 0x32ba487c239045e) (w 0x1c3c3e2821b1306 0x9e411c83f915aa 0x2d9a487c6c9121e 0x37464e4caf877a)) (q (w 0x2b54399813101f2 0x243c11c86f704f2 0x51445746c98d92 0x2b560848402921f) (w 0x1d6a64eccc90b55 0xb8438c8639184a 0x2e18d92 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(4,14563614787),(6,3173137230899041058820),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(22,163426221028544491710826299398),(28,66800826099900788803485832),(29,98967322140813),(34,1040433780048076967),(38,88859885128367218314510359),(44,113260906021007),(61,127008090284179),(63,539804728798110070748749037703),(66,7305698876042572267655),(68,1144052860663316666),(70,136349576364152),(74,9335065929974743072916),(81,1116985623300464725),(108,14228553877),(109,1148557009912176828),(122,53332488618049),(128,136904298635433),(129,103366241099924),(140,8301890615515527954574),(151,53329065574417),(156,2150098844208105591415719610859524),(157,572010485164728385),(158,122060220809414),(159,4685909891720273322016),(160,27381252195),(168,1315075283132653572),(169,1315079681447600132),(178,810742502202318980),(182,1324083581899038726),(183,1324114368627269638),(185,508960090515578897),(186,16912310364),(193,1035923583082487942),(195,2213848007116476194855),(207,9335097437577800917128),(211,92919940604008),(214,1806001728584532012),(218,4685981958661636407358),(221,88253540411943916274876420),(223,102266259734690),(229,490925348289396781),(232,7423676388582859890083266424193084),(235,1044962122310688903),(238,8707881124070914588813),(242,16913375373),(249,69827377356839),(251,2150175607069896720337864199553028),(254,101167217893526),(255,508942496047562769),(262,572024227247915055),(266,35738154803217),(273,18610368442077862137924355328336510980),(274,97318457409577),(278,9371990951566763212966),(280,6936804533563708219540),(284,139094060081216),(287,270245118056177705),(297,1116992224732610680),(298,1139538264241578153),(321,12148088980),(322,631416522428970897253002395718),(329,124258908332187),(330,563017031214342189),(331,75566202618122521378521275),(357,8523224517305122979973),(358,12819202210),(359,140200551743650),(360,9445881505701738938530),(366,10884056434532395089986),(368,76473745379891210655277076),(369,1144041311294529686),(370,4685981960860726591535),(374,80273342496835),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(384,178125984538628),(387,8560262142083711697029),(398,1468220762757849094),(399,1468229558850871302),(409,70126184012817578937352326),(411,8597182655677722960034),(412,129755728085129),(413,9187550532977523703905),(426,178126185865220),(429,7969952820925654245509),(431,15053020595190753755202),(433,923326993851793540),(435,932334193106534532),(437,986377388634980484),(438,116004651442196),(439,119860593524899),(442,4612235519711716900941),(444,999917878962200726),(452,972894631594926228),(455,1153060609606516909),(456,136901949825159),(464,38387453479846891496267846),(466,968383332164452484),(467,14765711573),(485,1153061709319823535),(507,981902380739747986),(509,9150598490336890331256),(550,210474592093025682629977063430),(554,1148557009912299708),(555,92365486620705),(557,12950091770787864870978),(561,117661972979867),(568,2535563671855448907461402672087084),(589,138553499295956),(591,53332622876737),(601,1144051210053296278),(602,311992929939422362203222278210),(621,4686035998007800537120),(637,756685010740740136),(643,77380587498746592842129556),(651,1153060607726960704),(658,9408961004756541432034),(659,122058341245070),(681,12148088853),(686,752161617890566214),(687,554003234286264358),(688,105007723020320),(689,4685981958661636603942),(694,33853944816841031409844268),(695,1639378441399271468),(700,138554371571884),(709,13503521126143398363182),(710,13503584177088541343790),(714,9408965499558397722799),(715,139654017630414),(716,131407076245678),(717,139654017433774),(726,4169450606598088564777),(744,14905541226988472623148),(745,140754200232117),(753,981901280825409620),(759,123709488226454),(779,69823657410009289765077124),(780,139654017433777),(787,972895731307806868),(791,32038674249289998237212676),(804,25692699230087530059710468),(805,1751936540138848260),(806,1769950938648330244),(807,1787965337157812228),(808,508960090381361169),(809,1751958533056086060),(810,1823994134176776196),(811,1842008532686258180),(812,7748447747163028619411),(816,215427259313525333075196788742),(817,37480722203628425615786028),(818,3350807),(819,210474592093057209476636098566),(820,5152306513329557715088343727079574),(822,3219749),(823,3252517),(826,3252519),(827,9150598493086273863800),(828,3350823),(829,1769972931565568044),(830,1787960941393371154),(831,62128917282833),(832,4686026999605779816518),(833,1819512527466643500),(834,1842030525603495980),(837,1148557008368713906),(838,563003286044188737),(839,14352044320389790793794),(840,14499618272979467206722),(841,14942340130748496445506),(845,3350847),(846,14160765013),(847,53332153114644),(848,3252549),(849,3318085),(851,3252551),(852,3318087),(854,3318097),(855,80273342496875),(856,14610298737421724516418),(857,954843394345042004),(858,80273342496832),(859,436899746557763616),(861,88255421988844984502124548),(862,1134987379439861884),(863,7859209291242790887558),(864,1143994578694602878),(866,80273342496880),(868,9335173989969064271892),(870,13540387581146570522690),(872,963850593599782998),(874,15053047628335000698926),(875,1035908187637710950),(876,1008886589873487968),(877,810728206269186100),(878,1040435979876663446),(879,54429382639636),(883,8338666980381257408572),(887,468430992672546863),(890,118211594469471),(892,1121523314097332375),(894,572017632124526614),(896,15053034108739421585474),(898,65289853454961072554352700),(899,309519165997544756919495245870),(902,950360688592978068),(905,70124745022643199228035236),(907,53332018733109),(908,17181909161),(910,1139538264241643693),(913,959367887847833733),(918,9335065928322052685958),(924,68726724976693),(931,2150158270771006118239079124811820),(937,47831507435527),(943,2150098844208105591415721020260358),(949,123709958054101),(955,1117012568181407864),(957,9445872513899875238061),(959,1148555906038276244),(961,9408668237791386419350),(963,3837242549296160636935),(964,1035926878865449012),(965,117110136447109),(967,1139510222869659712),(969,1116972980930379896),(971,57430544148182248330698788),(973,508963935249268753),(978,508963938873499696),(986,14905541226988472623165),(993,122106193731489567393259552),(999,17114833121),(1005,1148557008301703358),(1007,123616465476733269268643844),(1009,572025878461669447),(1011,3837206520499544596516),(1018,463924093772251215),(1019,46732801212438),(1020,104465954152598),(1021,69827377741886),(1022,9408699764637844152482),(1023,69825297276990),(1024,46733271195701),(1025,9408812373322977894598),(1026,16912982191),(1027,1071984270166614182),(1028,572024230469492798),(1029,1153061708313116883),(1030,122601385386006),(1031,1153061709319864540),(1032,9408843893572164190248),(1033,139654017376430),(1034,118211795656837),(1035,5570568245),(1036,14631198875),(1037,1148557009912430812),(1038,71334740735372763992096820),(1039,4685909891720339972103),(1040,1157562001754161216),(1041,977380083239649332),(1042,119305065365568),(1043,1157565308677881920),(1044,76473118397796776538341508),(1045,508942496182009897),(1046,1148554809748234456),(1047,1148557009912398040),(1048,4464621033075656753200),(1049,140200081932438),(1050,140200082030742),(1051,619027450555899340452879679642),(1052,1044962122311188649),(1053,15503909033),(1054,1044962122311327910),(1055,828760198038405184),(1056,127008023158934),(1057,14430150804),(1058,101167016362047),(1059,990910679573217485),(1060,1153061709319864508),(1061,981897982156013608),(1062,122060287959175),(1063,1148557008301686972),(1064,5132068656567198261872026636910624),(1065,96113661366432238636785710),(1066,16711876777),(1067,262470492037476332793191841836),(1068,139653480300713),(1069,77380587633788601904807956),(1070,103366442524820),(1071,118761685926023),(1072,1071984270166769833),(1073,855785096015585430),(1074,1148557009912398008),(1075,972895730301034646),(1076,9408979015306290381007),(1077,47834460618772),(1078,69825498669118),(1079,116010826121366),(1080,1139534415481462938),(1081,382843355748802580),(1082,4612122900578739322892),(1083,12349366422),(1084,544997684499980329),(1085,139104932913377),(1086,136904768659640),(1087,118761551708308),(1088,88515048603696),(1089,69827377725500),(1090,1044959372391325892),(1091,69277554835520),(1092,9482765988852080984242),(1093,127558517170340),(1094,1044959372659425413),(1095,70126036456880488423391365),(1096,68725651243059),(1097,136904768684213),(1098,136904768659637),(1099,45633759518740),(1100,572010484829143110),(1101,8191187626477661372558),(1102,2271904730338006202848682145497134),(1103,68723839205408),(1104,35737685065760),(1105,1153061709319880926),(1106,140754200363189),(1107,2150190453584401461496005454520324),(1108,77682819007700594703638610),(1109,1135034664614461636),(1110,76171071437359852419358856),(1111,1139514621721690274),(1112,1067415241073754160),(1113,7305671841799350550630),(1114,8191336257911761584270),(1115,1153058409375604949),(1116,68725986951233),(1117,9298203972522273767557),(1118,101167217803412),(1119,53330676514864),(1120,88859885123832280323784710),(1121,139103792021709),(1122,1139534964968611987),(1123,104465954054279),(1124,101167217688724),(1125,137454121795771),(1126,8560262142083107790981),(1127,3911115110478942609412),(1128,9187334327205899813014),(1129,69827377856604),(1130,626461136084909589234153734276),(1131,50583239802933),(1132,53332018872373),(1133,9445881522747927412910),(1134,508942496047636512),(1135,53332622934081),(1136,815242802086527040),(1137,563000536660975669),(1138,1153058409375523029),(1139,53330676531260),(1140,9335065932723052249140),(1141,140754200363221),(1142,4612194960922965778464),(1143,4612194978515957227561),(1144,1148555905367113890),(1145,29139205685253),(1146,563017031214440493),(1147,3557031944),(1148,563009331411722260),(1149,9445872504003532390573),(1150,114905475416096),(1151,140202699489344),(1152,53329065590801),(1153,10133700628),(1154,563017029805252677),(1155,277331515939624790701357154348),(1156,103908211294240),(1157,103366442524836),(1158,69823804956923239918264470),(1159,1139514621721690279),(1160,50583239565348),(1161,4685981960860726730799),(1162,6641584539998488272936),(1163,563003285440167968),(1164,1783483730447679532),(1165,563009333223923732),(1166,68725651431484),(1167,563000536661000252),(1168,1157565308677881968),(1169,382843355278901268),(1170,136901815607429),(1171,8389402718),(1172,6510256196),(1173,846777897163571333),(1174,3910998008641085620268),(1175,455600322021225297289937608786),(1176,140204511707358),(1177,53332622835777),(1178,136901815607460),(1179,17181909217),(1180,136901949825174),(1181,1139538264241578148),(1182,108307600261140),(1183,262470492369526738817313333252),(1184,53332018872340),(1185,127558516908165),(1186,53332622876704),(1187,77078245408419437501218966),(1188,7342659923133277651031),(1189,15839076485),(1190,122602056810528),(1191,90713736257556),(1192,563003286044188704),(1193,6174711890),(1194,508942495577874464),(1195,3136216737647807332357),(1196,129757941899301),(1197,47834460635158),(1198,563000534983155732),(1199,810683670544654377),(1200,98410317651988),(1201,70126035857829709702668308),(1202,1044962122311188615),(1203,8389042226),(1204,104465953898547),(1205,120960776315090),(1206,9371909852130196578344),(1207,137454121820307),(1208,105014165512252),(1209,1013430876867526816),(1210,4362510384),(1211,8560262142083107954821),(1212,16711950505),(1213,127558517104804),(1214,1067415241476603952),(1215,636378258401173301712845709353),(1216,8389140528),(1217,12684107824),(1218,1121490876557967510),(1219,9482775008696390197398),(1220,16711876792),(1221,16711950520),(1222,495453140528291910),(1223,4058752127208035762198),(1224,8389320789),(1225,68725181661204),(1226,572024230469492830),(1227,1139547610023633080),(1228,136904701427878),(1229,127008694296791),(1230,972895730300788883),(1231,118761685827731),(1232,140754200355000),(1233,1148557008301613246),(1234,1130504671607119966),(1235,8389304402),(1236,7342632901535245418628),(1237,136904768676024),(1238,314470321470415540720478142508),(1239,130857454854319),(1240,69521019982594984262156422),(1241,138548599619708),(1242,9445746396616225038496),(1243,69827377872990),(1244,76473265944736015861588117),(1245,136904701575352),(1246,116004315774998),(1247,69827377668156),(1248,342311506039324676),(1249,124257968619629),(1250,1035944471051493460),(1251,131404995559591),(1252,572025879736934494),(1253,1040432680335081608),(1254,1022418282630906004),(1255,9408852906269715513494),(1256,131403989008559),(1257,77380661434328480975593634),(1258,7181320242),(1259,8560329700476370092167),(1260,9408852906269715611798),(1261,1000293939048362538835166699540),(1262,4686017992406793510960),(1263,1148555358832672879),(1264,1148555358832025663),(1265,79169199677481),(1266,9408668239440653861014),(1267,62126769537041),(1268,14228299911),(1269,1121518367436087446),(1270,79169132568617),(1271,69827377872958),(1272,1135033556780195901),(1273,32039670540121858879045636),(1274,1153061709319749822),(1275,1076422440597127216),(1276,123314603042287727034376258),(1277,1130522268155822230),(1278,2147549189),(1279,7305658333200229924999),(1280,10805764116),(1281,53332421550148),(1282,69825498669088),(1283,572010485097603104),(1284,617050326775963684),(1285,1153060607593251003),(1286,7969930302377627287687),(1287,1116968032187777040),(1288,1148536666665402575),(1289,1139529467276443853),(1290,8117540287063797440645),(1291,1117015317564457080),(1292,1139547059596730488),(1293,222655533981702),(1294,119860593524800),(1295,1144034165945630846),(1296,4685981960860659482665),(1297,9150233644884560453692),(1298,572019282063188035),(1299,508960089911697440),(1300,8389484636),(1301,972895730905170070),(1302,68725651243067),(1303,8389361723),(1304,74961370777932934717407352),(1305,69827176046639),(1306,69825296998447),(1307,9999482888),(1308,103366241058964),(1309,140754603188446),(1310,51682885648403),(1311,262472305868950137102397882384),(1312,277330608654923736974124138512),(1313,4132476041012858945552),(1314,127008492937429),(1315,122060220833942),(1316,887308094182588581),(1317,1139541012484046912),(1318,563000535318634528),(1319,68725651284027),(1320,1135029716073300092),(1321,46731995906053),(1322,3837386691975785865248),(1323,262470492037476332790708486148),(1324,96114288681857373589422126),(1325,981897982156251301),(1326,8523702366),(1327,69825297129531),(1328,1071984270166999255),(1329,1153060609606778989),(1330,572024229395554336),(1331,572025876515348512),(1332,108312969494662),(1333,50583239319571),(1334,76170185763930494244798588),(1335,69825297096763),(1336,118210252128422),(1337,999917878961922198),(1338,69826370846779),(1339,534854480019540933231279915140),(1340,76473265944723366846775390),(1341,8043748802220791185540),(1342,14905446628855839596585),(1343,571992890025566240),(1344,981902380337037398),(1345,4649056922773817245740),(1346,1148548762098712766),(1347,68725584339012),(1348,120960574963860),(1349,1139480531223371861),(1350,468430988847120391),(1351,68725987065921),(1352,68727664771137),(1353,68727664812097),(1354,122408425186410819356295234),(1355,119688342092277903713206338),(1356,121502545199136),(1357,1004420928631717972),(1358,1121517267924459668),(1359,140202162454706),(1360,1148557009912430780),(1361,103366442524835),(1362,119860593524848),(1363,66498779337645340180627590),(1364,1044953874564259973),(1365,68726725247067),(1366,562985690770808864),(1367,972895731106570438),(1368,118761685926095),(1369,8560262141533486194824),(1370,1044953874766020741),(1371,7969952822025031950483),(1372,131407076245695),(1373,9445881522747927675086),(1374,15503769769),(1375,140202162454709),(1376,66801010733996155004666020),(1377,139654017458350),(1378,1468220762757849127),(1379,200665972908036),(1380,8560081976655523119113),(1381,468430992672694351),(1382,77075810203988687486001314),(1383,563017030878896181),(1384,101166210342935),(1385,9445746397715736682656),(1386,382843355815747604),(1387,1148554809278390456),(1388,572019281996005438),(1389,118761685311583),(1390,136905037242564),(1391,972895731307823239),(1392,123709823819924),(1393,136903963353236),(1394,7859128219301800099880),(1395,136904701427847),(1396,9408979025201559150754),(1397,8486358059002610696360),(1398,123709689569415),(1399,136905171460193),(1400,572019280922157135),(1401,16711868600),(1402,77380661294714143345311906),(1403,123709823819986),(1404,9445872506202488479932),(1405,436899747497435168),(1406,563003285842878496),(1407,5704802357),(1408,140754603188319),(1409,137454457340082),(1410,69827377520690),(1411,990910679573217413),(1412,6509740052),(1413,69827377668161),(1414,6510313552),(1415,3557031958),(1416,53330676203540),(1417,17181909208),(1418,572010484829167681),(1419,127005539819670),(1420,8302034753247350751377),(1421,1071984270166999247),(1422,1148545463832297679),(1423,69825498636355),(1424,130857454854359),(1425,1144041310891876502),(1426,8560239617486827618436),(1427,140199880605846),(1428,8560329700476840345736),(1429,9297974255951700541564),(1430,129757943079076),(1431,5704515606),(1432,972895731106570390),(1433,15101255815),(1434,14227628085),(1435,1148557009912316094),(1436,123153825849411),(1437,292768063391268881),(1438,140754200355032),(1439,8302007727800557535380),(1440,262474421489161483201370275844),(1441,1121518367436087431),(1442,140754200363223),(1443,6308945987),(1444,9445746396616224137297),(1445,12080816263),(1446,9445881521098660233422),(1447,342312608973602825),(1448,139102651064525),(1449,7969952822023957921924),(1450,15503532167),(1451,123155436830816),(1452,8389140542),(1453,563012080190726176),(1454,572025879736934462),(1455,35738154827793),(1456,1153045214430691535),(1457,8302025743848535875744),(1458,138554371571901),(1459,4169459613797343305769),(1460,103908211408928),(1461,53330676457520),(1462,8228220748206714683528),(1463,120411020517526),(1464,999919528296767638),(1465,35738289086496),(1466,76775608134158308070506665),(1467,140199679279254),(1468,9445881522748464136354),(1469,7010510428019333283922),(1470,1148557009912266936),(1471,9335065929974743187652),(1472,1148557009039925468),(1473,1148557009039925461),(1474,572019281996005467),(1475,6789212564924643917876),(1476,77380587633858430155210914),(1477,572019281995980887),(1478,1013428677710069965),(1479,16040902799),(1480,1468229559052197894),(1481,1035920281392980070),(1482,62126769537065),(1483,4362256404),(1484,16711950517),(1485,9194446868),(1486,127557644738724),(1487,9335169517714511872120),(1488,76473781971626089083576337),(1489,121502545199184),(1490,1153061705090981983),(1491,77077802650529023699435670),(1492,46733606690838),(1493,572025879535558743),(1494,4464607518428148080678),(1495,1013431976379170966),(1496,6510329941),(1497,8744801644812892143752),(1498,136904768684201),(1499,9150242661430939549736),(1500,1842018981268070406),(1501,1148557009174143198),(1502,140754200363177),(1503,1148538315932745878),(1504,74961702576085696418160700),(1505,124809602973792),(1506,3911101603527679721492),(1507,9482775003198496850098),(1508,1148555359436914863),(1509,1148557009912447198),(1510,9408852905719624155286),(1511,508963937866604583),(1512,1139534415213011140),(1513,2515298598550982996049172416266306),(1514,2150158270771006118243477641109550),(1515,9334912788343341523106),(1516,999917878961578119),(1517,69826371084375),(1518,3763487110841554223108),(1519,2576128491667288936085707345477676),(1520,140204712927454),(1521,1153060609606779053),(1522,1022438075987951764),(1523,53332622811168),(1524,15973802199),(1525,270245116042616837),(1526,15973802153),(1527,19948751844240868136501252),(1528,4686022496006420889679),(1529,32038674249289998237229062),(1530,16711868585),(1531,1139547610023649464),(1532,32988905766931),(1533,1008926177124515936),(1534,136900539973728),(1535,122060287959187),(1536,7969952822025636069509),(1537,1153060608667254963),(1538,12685050031),(1539,572024230469156911),(1540,103366241099940),(1541,8560329705974398263431),(1542,119687567288493311217205314),(1543,495453140528324615),(1544,8389304373),(1545,9408965508355497230498),(1546,1071983720075411625),(1547,563003285440184340),(1548,8389484597),(1549,129757876076757),(1550,810717210481524788),(1551,572025878663061566),(1552,9445881521098122952768),(1553,9408641212894684561472),(1554,9371954865036054929461),(1555,990909030102990870),(1556,68723436593188),(1557,589329282504707858800415850583),(1558,810746348211044404),(1559,8707908162161353261224),(1560,549493036447842323),(1561,103914922221588),(1562,7342691439533838475398),(1563,77078245372382394145046678),(1564,1139458540185296949),(1565,4169459613797343174701),(1566,12752191651),(1567,1157564200911634496),(1568,29140078370836),(1569,562985691710398512),(1570,2251609936497372893390938420232236),(1571,1157565307067269232),(1572,563003285440045109),(1573,2576128492272046993798198600974340),(1574,53330676531248),(1575,122060287959238),(1576,631419546256495266526410383522),(1577,97867675459607),(1578,2662693),(1579,4362584112),(1580,972894631460651144),(1581,46733808074805),(1582,279808000370424893023302664236),(1583,563003285440184373),(1584,508960088569397289),(1585,69827377856572),(1586,161083554308100),(1587,572024229798355023),(1588,8302025743299115614368),(1589,1153061709319626942),(1590,138004548878532),(1591,69826370871355),(1592,5192928284428645675588068839227554),(1593,68726725271643),(1594,1144006672785547369),(1595,13429788191942832037949),(1596,101553310987325458780332041),(1597,1010196855158174857030877593632),(1598,25692477882694733395968004),(1599,122406174390864111850373126),(1600,2292174757820739162940200808988716),(1601,1842020080779714564),(1602,981897982156111924),(1603,3837206520499544596488),(1604,468400752277356551),(1605,1076464776895651990),(1606,105016045502636),(1607,3837386664484639416356),(1608,1144038015041675390),(1609,1035947774888738918),(1610,92369916469353),(1611,9445872513898734297293),(1612,9445881522747591794850),(1613,563000534983155748),(1614,20605326119331164377463208779991875628),(1615,8560221604188903317640),(1616,127006747730084),(1617,14905446628856040955950),(1618,1135006070466060309),(1619,1040432680536391830),(1620,810740300024455220),(1621,15503532165),(1622,572019281996046430),(1623,7711247990048604823593),(1624,307042076292137574543114387500),(1625,17614096554156082120668584884350394414),(1626,12617949353),(1627,77078356169892591045353492),(1628,35736879530001),(1629,83018967064646),(1630,168798831569560898580178606325694585995305),(1631,1153061709319602288),(1632,22542136033287),(1633,77380661434362018496241826),(1634,77380661434362018630697122),(1635,9408979012007554154658),(1637,122105677222655503727239217),(1638,77380587633858421698461728),(1639,140203303690415),(1640,1116991671687979069),(1641,140204511576175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613237,get4 s2613237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c0ac8b571309 0x87c37680770346 0x49415482eb040e 0x1544545870f17fa) (w 0x18fc5de49858472 0x261458a874c9517 0x8e42a8827b1516 0x1442170c2e10d92)) (q (w 0x67c0ae8605068e 0x9f45de8bb5196a 0xb8636482e10aa2 0x9d21a3c1790cd1) (w 0x12ec33b46698b82 0xf8407086668cef 0x2fe45d482e10f22 0xb843ab82391872))) (q (q (w 0xaa44b082748d93 0x14c41d7859a92c3 0x5ec030808506a2 0x31b430840618656) (w 0xa5a042c46905fe 0x22bc16681bf0bd2 0x13f458b871d02f7 0x294c32443af845e)) (q (w 0xebe2a083ae8c93 0x19224c2c1cf0b51 0x15f460783e101be 0x232324c0f90a72) (w 0x13f42a083af1286 0x1cf409286490fa6 0xfe42f8841704a6 0x1b2411c871f0f22)))) (q (q (q (w 0x94e17087e90fe2 0x19261ea83cf0029 0x94e1708cb704a5 0xb8645781551215) (w 0x94a364c12d01f9 0x152c1a742538186 0x18c1a64a8b861a 0xdcc4e04b1581fa)) (q (w 0x135416c85949753 0x14fc2c7852485b3 0x22bc118452589fa 0x21ac04283fe8463) (w 0x94c002853507c2 0x14dc29d873a810b 0x1ccc29e87c48b2b 0x3ac17c852e97f3))) (q (q (w 0x250c1d7826501ca 0x9fc2ca8b9309fa 0x14d42e583f9082e 0xebe1298005192a) (w 0x14d406682a912c5 0xf3c5b14963800a 0x2ff62e2826e96c7 0x2e4c27e89630471)) (q (w 0x32a412980050b2a 0x1b724b1c253000a 0x14bc10183151976 0x1429a817d135e) (w 0xcac17c4c3989fa 0x105c61c817a98db 0x1c741d78c9507f2 0x16545c984fd12c6))))) (q (q (q (q (w 0x5ee12980050a6a 0x188a082c10508cd 0x17142bd82750586 0xc5406e852f0a62) (w 0x258e25488990846 0x38406f82990ccd 0xf840648bc5010a 0x3ac360408595fe)) (q (w 0x22bc50581be8ccf 0x30e62de860e9417 0x32de2e2823518a1 0x32ee0bc82cf04da) (w 0x9d2664c20310b1 0x11340bc8227059a 0x37c3df857301ba 0x14dc0428bc501c2))) (q (q (w 0x1d343e2870f0f82 0xf8443582ef0d3e 0x30c129817b000a 0x1d5429b874e810b) (w 0x213c664827485df 0x9141218299044e 0xbfc2348ca10296 0x2fb41f0886b07fe)) (q (w 0xc544ad80dd02f2 0x214061817b157a 0x18546168b22909f 0x213c60e8cab0656) (w 0x2af418a895b01ba 0x21426b817b0be2 0x37c0928660810b 0xdec57f8bc501c2)))) (q (q (q (w 0x8e443583e107fe 0x21417787d90473 0x8e2330c253000a 0x94c00285370f9a) (w 0x1404282ef0cc2 0x21417780cd04a6 0x9b2042c253000a 0x182450581710e26)) (q (w 0x143428881490c0a 0xaf413b822f02ba 0xf8449e8239996a 0x14042817b0a6a) (w 0x5ec042855304a6 0x5ee1158242810b 0x5ec626865513b5 0xba2129c06900ca))) (q (q (w 0x37c07c45538ba2 0x53432a85528cc3 0x86c032806904a6 0x154a129c1310cc2) (w 0x38407c4713854e 0x2e442298420909f 0x1c4a354c6a90d26 0x38421147139996)) (q (w 0x114e34986a908a6 0x21ec3cf493d877e 0x18fc45b487b8f52 0x126024816e916f) (w 0x20a4301803d15c5 0xc2444588eb0a12 0x178c2668a3a82df 0x230c04285250c72)))))) (q (q (q (q (q (w 0x3fa4edc4fd0a7e 0x276c3d6825384a6 0x5bc3ba87a30f4e 0x4c429f84fd010a) (w 0x94e098825293b7 0x14fc27e816f10f5 0x1dda43dc08513b6 0x2c740df88cb07da)) (q (w 0x94c3f885e5199e 0x222c28481df0fd2 0x13f42a088c30612 0x1ea438f87910fba) (w 0xf404a471f810a 0xc2444584451052 0x13c24edc4fd0a82 0x276c3e34ae387a6))) (q (q (w 0x21ec04287a90e3e 0x123c24b884a8e3f 0x2e4629f816e90f7 0x21438f873d0e5e) (w 0x2e443a4471f89fa 0x13f4042871f0eae 0x27fe03789fe8e3f 0x145e25084a90a2d)) (q (w 0x13f429f816f0ec1 0x1dba5c8c71f010a 0x105238fcb910e3e 0xc4c4474b91807a) (w 0x2f1658087ec911f 0x11a409d8c2d89c2 0xbac0c582449943 0x269625489a48317)))) (q (q (q (w 0xa6430785e50fda 0x3e406e8ca10316 0xe3a650c75501fe 0x37436e826f0b82) (w 0xa6462680f90586 0x3286650821b05d6 0x4ec2708b010e81 0x17943bd880e99ab)) (q (w 0x1d044d28be28ef7 0x329c66a84690ef6 0x328437b80f901ba 0x269638f85cb04fe) (w 0x23ea28bc51709c1 0x37465384fd0a82 0x172c37f827f01f2 0x2f8e32b89f891f7))) (q (q (w 0x269428b846911f5 0x2f8a28bc1270e3e 0x1a406f87a70946 0x3fc07c84e109ca) (w 0x2143ba87a30ea6 0x9bc40c811a934b 0x3e427080dd0942 0x18dc29188288237)) (q (w 0x79c50f801514b6 0x22d404880930106 0x46c5fe8273026e 0x128407c80dd09ae) (w 0x2dcc3ad409189c2 0x24e16182d70ee6 0x12a404980910db9 0x26942708497091e))))) (q (q (q (q (w 0x11a430385ff0c06 0x172c07c80dd04fe 0x1d0c46e87548123 0x15cc30882990482) (w 0x46e13782270b82 0x329c08d82d70c89 0x21dc28b84d70122 0x172c13f80f901ba)) (q (w 0xb0c4b440918e3e 0xaa408dc2e70482 0x1c9c39480f901ba 0x1c7c2e5827f0122) (w 0x79e09f84e28123 0x145e0c0832b13fd 0x2422ffc39f17b9 0xe7c6224091824e))) (q (q (w 0x109c37e83e70ffe 0x12a452f8be70846 0x15942cf8a78873f 0x22d61048a7e8dbb) (w 0x62c3e78ca30f5a 0x1e8c3cf87610caa 0xaa40c549698eea 0x27fe2498765134b)) (q (w 0x170413885731219 0x30e430786130b7e 0x27fc47d818b0532 0x9fc042806912d2) (w 0x3fc07080df01ba 0x15cc57c418b8b96 0xb9c601884491f7 0x124c47d829903c6)))) (q (q (q (w 0x1cbc3948733194e 0x37443b80850316 0x30fa0c5c5cb04fe 0x276c3224845934a) (w 0x2144b488450c2a 0x276c3b248458b96 0x37c034884491f7 0x62e0c580ff01c2)) (q (w 0x17441738ccb05d1 0x1cbc4ed8732908b 0x1c7c04880850316 0x17444af82e88317) (w 0x70407f80690caa 0x1d143a18c1d194e 0x21dc0c587270ea2 0x17c406e80df01c2))) (q (q (w 0x1c7c2e5827f0122 0x4943b0418b81f2 0x23060a788c08e3f 0x23ea38fc0850e3d) (w 0x62c048871f024a 0x13f42a0888a8123 0x15c4187850e8317 0x2c1c06a840e8e3f)) (q (w 0x23ee2f383ed12de 0x4c4432890305c5 0x1e7c3b0854704f6 0x2ef2486c0850f52) (w 0x9ec43e495f8a8e 0x25843b749698a8e 0x25841618b7292c3 0x1dbc098817901ba))))))) (q (q (q (q (q (q (w 0x25a43b7813101f2 0x1dda4b0c091121a 0x6724d2c48f092e 0x7e40df46198c32) (w 0x25844b487c683f3 0x2ed2486c091121a 0x24343ab85471046 0x257a486c091010a)) (q (w 0x2c5c40949618c7e 0x30e42e0852d1072 0xd1a4b4c1790c1e 0x52c27e871f0cee) (w 0x1f3c06e87a9048a 0x1bcc09a808512c2 0xd1e4b087e913ce 0x8dc41c8b0718d9))) (q (q (w 0x334233bc5c50b8e 0x25843ab834712c2 0x150c4b0876f172e 0x32ca1a3c091121a) (w 0x1ffc1208a65058e 0x2f9c2dc85b107ce 0x2436254896314be 0x1284113885b09c1)) (q (w 0x1eb42f28a3b16ee 0x4c407c80dd121a 0x1e8c3a4879f0ec2 0xb9a42dc0850eea) (w 0x24360928b9718a6 0x25861548241044e 0xbac07f82071591 0x1dcc44b896293ff)))) (q (q (q (w 0x258250fc7430eca 0x240c4b44a5b82f2 0x4c43ad813b08d2 0x13542668c8494f3) (w 0x212451d860f071a 0x174253cca790bca 0xb9c2298a7f842e 0x138c5f383bf05d6)) (q (w 0x4c428984a90276 0x125c2b8880e88a7 0x28ec26a84cd190a 0x29e414c84530eb6) (w 0x1d443a2874d0eaa 0x29e60bc885b14b6 0x14b44fc8ba31871 0x7242bd85850d0a))) (q (q (w 0x16c41f382430c3a 0x12a44b18a6f0b72 0x1da43ae8773143e 0x31aa2dcc7430eca) (w 0x24e50e81270126 0x2124307838d091e 0x216c2dc86150bca 0x125c04945b98eca)) (q (w 0x2032049c615091e 0xb3c611863301ba 0x179411380930ef6 0x16e414c8a1f0482) (w 0x1d0c37f87650eda 0x24e0bc885b14f2 0x171411a825518a1 0x13f40af888c8b73))))) (q (q (q (q (w 0x3ac07286db101b 0x16e62dc8b7690b7 0x296c3a486fb10b6 0x5e42e580850c8a) (w 0x24e04883470126 0x15ec29888071291 0x16c43ff861d0586 0x16e21a3c4a912c6)) (q (w 0x1dcc37f80f901ba 0x1d940938179068e 0x1862049c0910126 0x90c41c814b0766) (w 0x5e411385c5100e 0x18665ba852c8b73 0x20e40eb807505f1 0x51c2e282370b72))) (q (q (w 0x6dc30c45b99646 0x2fb230cc1790292 0x76c0df47ff9992 0x49448689ff046a) (w 0x5e44b48299180a 0x24363e784930df6 0x41a4a4c7cf1645 0x139c276811f11f6)) (q (w 0x204c16982050232 0x8d411b88071072 0x1f3c24981790b8a 0x1d2442d890d1292) (w 0x16e2083c08514b6 0x203435a41198f9e 0x1d8408c80eb01ca 0x2440838743010a)))) (q (q (q (w 0xab434140938126 0x29fc1754107853a 0x150c049411985ce 0x131c63840918122) (w 0x328a049c5e50c76 0x8164228119034a 0x1524075807100c1 0x139e114824080c3)) (q (w 0x2bdc20a83ef01a9 0x16e618484450926 0xa9c12281c305d5 0x21162a288ea900f) (w 0x104a42dc49315c1 0xbda47dc839066a 0xc3c1b7801b003e 0x24f4102490d8626))) (q (q (w 0x12a40988be714ba 0x4c425484e109c6 0x1114030872c927b 0x242030c5490c32) (w 0x2cc03046198182 0x276c04287490c2a 0x186404287490122 0x1bf403285fe80c3)) (q (w 0x4ea2ffc0fd084e 0x1d443aa84530216 0x1843a680910e8a 0x3302030c6190e86) (w 0xab42a9413b81c2 0x29f2229c1190436 0x154e17582e7058a 0x24a396c2c316d1)))))) (q (q (q (q (q (w 0x7d44be40938926 0x171c47d86769293 0x5e42a48b770b8a 0x163c26a89308cef) (w 0x258e18a89bc91f7 0x25a62c784d51795 0x3940758cab0db5 0x16a233bc6fb0cee)) (q (w 0x13842b284a119a6 0xbac14c810b0c22 0x19dc3938ca90436 0x1d5404885e50166) (w 0x24c3a681270e86 0x1d6c04287490df6 0x24e30c875700c2 0x123c24b88fb1909))) (q (q (w 0x179404287490126 0x24e03086190eb6 0x321233bc4971909 0x1dec16884cd0ae2) (w 0x1d6c37d85f1103a 0x19de247867685a3 0x172c4b483cb05a2 0x1d24049875b0c72)) (q (w 0x24e04280610c32 0x12b4168c3e70845 0x207610d8b6a8797 0x13dc2b283bd0b59) (w 0x87c37044f78c16 0xeb400d45ad8436 0x1a1436a43838706 0x23ee2a5882e8dab)))) (q (q (q (w 0x123c4b4c3ed0819 0xbec06a8a76937b 0x27fe2da842093b7 0x25a50fcac10a1d) (w 0x17946614a5b80c6 0x23ae2a588ea94ef 0x2fea53cc5bf0819 0x1ad253fc48f092e)) (q (w 0xcbc2994ac1918e 0x13ba0bfc59302fe 0x14ce222832f879e 0x2dfa2c9c0a101a9) (w 0x2be430785030b7e 0x130c52545038926 0xdbc17d4a4b9706 0x2be660288da9593))) (q (q (w 0xeea434c4c310d1 0x11fc2724087810e 0x281434987c28777 0x290403386568f87) (w 0x3fc330884f06be 0x138c5f38a050182 0xab410a484f8952 0x281409f8a4110ae)) (q (w 0x12a452f84e317ce 0x286c3308c7e842b 0x17fe07085fe96d3 0x1a4a024c0490319) (w 0xbac08c85a317b6 0x1aa41f3881e96d7 0x7041cf85d110ae 0x1cd4615817d037e))))) (q (q (q (q (w 0x18744ca82c30af6 0x17042eb85e90c42 0x4fc3078c391226 0x138c5f384690dba) (w 0x1cdc37b872b09c2 0x7d42d4439f94be 0x1b7633188570d53 0x2f9c2298a050d25)) (q (w 0x15c447f8c2088a7 0x1dcc2f2877b101e 0x1dcc58084e08ef7 0x1dee093877b08d2) (w 0x2b644ca828b0591 0x207e2eb8a628517 0x23fe4ca85b1125d 0x8ec049827f0ece))) (q (q (w 0xd1a497c53d0b96 0xa2c3b3817d0a82 0x22bc4fc81e90d36 0x138c4978743140a) (w 0x1da437f875d0952 0x1dec394876d024e 0x2cc0488734868f 0x16fc2eb8a89132a)) (q (w 0x8ec27084690c1e 0x4fc42740918952 0x29e4307484f89c6 0x15ec2a08b1a925f) (w 0x265430e8a1d0ece 0x30e42b885d70bce 0x138423486130c1e 0xd1c3b684a9024e)))) (q (q (q (w 0x15c465f43478ef6 0x4ac54c87ed101e 0xf323bdcbc5068e 0x2f9c2e8813f0d5a) (w 0x84410c82e709c6 0x1a4a10cc4a905d6 0x138c5f38a05027e 0xbac17382110ba2)) (q (w 0xa6410c43cd8952 0x1dec095873b0fb2 0xb0c57c4219868e 0x1ab614c809305ce) (w 0x11a45f2871f1095 0x27d4127824d099a 0xb0c4e984e118d6 0xa6418486ad05ce))) (q (q (w 0xd1c3a08b010dee 0x158c1628bf2849f 0xb9c607820f042e 0x24f417585950afa) (w 0x12a439b872b0e4e 0x85c64044cd91ba 0xbac52f84e3140a 0x12a426688af03d2)) (q (w 0x1cac37b8737049e 0x86414c834711ba 0x30b210cc3470262 0x1794307812b08d2) (w 0x1e343e1424f8fda 0x4fc5f38a5f0fb2 0x93c39d84a909c6 0xd1c09583470432)))))))) (q (q (q (q (q (q (q (w 0x21ec26a8a3a827f 0x93e3a085e50c1e 0x11a42d48ba509c1 0x1794424860f0aca) (w 0x128c1e286dc899b 0x11a427084e5094e 0x6b60d686968d5b 0x15942d481f51505)) (q (w 0x17c415686ad0c26 0x23743cc828110f2 0x86c17482c3099a 0x8641a3824f0256) (w 0x2c7443d424f827e 0x17945c9860f09fa 0x14d429e8c750b2a 0x93e09f8219049e))) (q (q (w 0xe7e09584a9073d 0x179c572817f1095 0x1bdc30785071416 0x2443938a9909fa) (w 0x62c0ef88c30952 0x4ac18484fd0a12 0xe7c29a85951726 0x138c1df84528123)) (q (w 0x4c42548a5d163e 0x86409f824f0122 0x86c4c14091868e 0x265440f89dc827f) (w 0x32c0b586568433 0x534620818d0176 0x16ac1bb835f0cc6 0x2ee2be89dd17b6)))) (q (q (q (w 0x1d92065c0930f7d 0x24439987c5027e 0x2ee05d80ca827f 0x1c3c2d4857b16f1) (w 0xc941a7424f8436 0x1d942b9824e868f 0x15943e28bf90e66 0x24409f87cb1092)) (q (w 0x5fc4ee87be849f 0x34c5058bfb0db2 0x15cc2b885e701a2 0x183c61c85070aca) (w 0x1d920bfc70f0c26 0x2774065439f8122 0xe7c10d824f0aca 0x24411d87330f8a))) (q (q (w 0x29fc1ca80ba8197 0x17c411d80cb0c26 0x4fc5fc87c10efa 0x1f141cf821b049e) (w 0x17fa05dc0910e66 0x186c5b480070002 0xbac2d489dd020e 0x159409282e9116a)) (q (w 0x610d87c10efa 0x58c1668b570f2d 0x170450f814b02c2 0x5fc000860d0b7a) (w 0x2fe438780bb0e9a 0xe7c10d824f027e 0x604887330f8a 0x4ac17587b51899))))) (q (q (q (q (w 0x41c4a48610800f 0x4ac1758c4d0532 0x3fc012810c8123 0x44403c80bb817e) (w 0xf141dd40798512 0x32e0348c82817f 0x23ca086c06913f9 0x19432b411180d2)) (q (w 0x320c07c80fd016a 0x2fc09fc35f021a 0x1db43ae8769024e 0x93e52e87e482ff) (w 0x79a1cfc8790fb1 0x84417541e78952 0x7c414544cd855a 0x162a145c56315b2))) (q (q (w 0x5fa283c61d03ea 0x1db41df84e108de 0x1f7c5ee458b89c6 0x3e407e80b500ca) (w 0x17060868c83084a 0x162c25384a302fd 0x52c504834c82ff 0x162e184818b0a82)) (q (w 0x106e1ef841b184d 0x212a0bfc17f0e51 0x143a2ffc3d707a2 0x1504284461b8b86) (w 0x5fe093817e8d2f 0x163411481870a3d 0xaa4450820914fa 0x11bc27041878da6)))) (q (q (q (w 0x198c354458d8946 0xab414e86850d53 0x23744fc83bf05d2 0x1ab65f384e30436) (w 0x1aa615686a9020d 0xd7c5218c831201 0x145c362471f8fb2 0x1d5406880d30fa2)) (q (w 0x205c06e8a8914aa 0x109c37883df0b6a 0x1c7c1cb83c10842 0x138c2c6873b021a) (w 0x13842348b4717ce 0x107c58a451782fe 0x1e3409f471f862a 0x141451c413f8fb2))) (q (q (w 0x2a9416c88af0c22 0x304544875507da 0x107c38f8b970166 0x19142f2871b0612) (w 0x135c00085cb02fe 0x1d540b38b2685b3 0x19542bd81870a3e 0x37407080df1262)) (q (w 0x128420d82d9084a 0x17943ec878d0952 0xdc408685cb0c8a 0x4fc23f84e5077a) (w 0x129c26b80010e76 0x61e0bf858d0a2e 0x13fc16cc22f0d15 0x1d541a58a39080a)))))) (q (q (q (q (q (w 0x3f405980c100c6 0xc5420f871f172e 0x172c0bf86450612 0x106e26b80010c0e) (w 0x59c08f881916ed 0x15ec4c7851f01ba 0x20c20d82d71262 0x12840c3848f154a)) (q (w 0xdc42e586450bca 0x13941e386f1077a 0x129c39d813f08fe 0x135c00085170b1a) (w 0x180c1f68104830f 0x5842848aa5037e 0x15040498bc9163a 0x61c3e884fd0316))) (q (q (w 0x1c6c2f2813f06e2 0x129c18486450e76 0x42e585170942 0x295a082c58d09ae) (w 0x2e5c07e84270096 0x239c14480bb1906 0x83c10b810710ae 0x1cdc4fc86930122)) (q (w 0x11a45a380bf0b1a 0x24627183bf09c2 0x2d1c048839f0d59 0x2f4a048c58d0be2) (w 0x1cac2f285f119a6 0x1e447340bb817e 0x83c10b810710ae 0x2fc347865f0d26)))) (q (q (q (w 0xbac3548c4c80f3 0x1a4c05d84d900f2 0x2fc2f8872b0e6e 0x2ee25085e51742) (w 0x14644e3858b0f01 0x8bc06e857b16ee 0xbd43a284251262 0xef436e82f105e6)) (q (w 0xa64156829d10a2 0x86c46e881d05d2 0x128425380bb073e 0x2fc32285e50122) (w 0x172c2f8858d020a 0x4c40bf84d70002 0x92c544409182fe 0x6c17d40bb8b92))) (q (q (w 0x180c05d83ef07da 0x230c2848b1d1286 0x179427e818b0126 0x16543228b930612) (w 0x14d426b80010b96 0x27e2048c091192a 0x41627184e108de 0x4fe06280b70cad)) (q (w 0x109c1cb846f14ad 0x5fe27184e117ce 0x5fc60683c70775 0x193c326865d00da) (w 0x2dea013c027016a 0xd320bfc1670a2a 0x67a0c3c54f0612 0x2b34457419f8a9e))))) (q (q (q (q (w 0x92e1178277057a 0x1462179c077033d 0x2fba1ddc5b50832 0x3f41f483c7818a) (w 0xc6c5a3842301f2 0x317428d4419884e 0x16dc11482b302fe 0xa412182450b66)) (q (w 0x30423780ff17de 0x3740c2841d02ff 0xace16b80df01c2 0x1464026855705b9) (w 0xacc21085b507ce 0x1db41df83c90832 0x2d1c27184e117ce 0xace3a18091030a))) (q (q (w 0x3e41f380c514ad 0x106e5f38b470846 0xacc127884f0fd9 0x2f6c3484515968e) (w 0x145e145857d0d2a 0x2f9c28a83bf0ee6 0xacc5a3824f09c6 0xace04987670e86)) (q (w 0x109c1e0804b0835 0xf06271841901fa 0x3fc52080671681 0x19e18b80c10b1a) (w 0x106e03880750d89 0x145606f87d900cd 0x14542c5c8170841 0x2f9c5a387d90782)))) (q (q (q (w 0x2440c282b309c6 0x107416b817e8a2b 0x17945d08091030a 0x162c06f80e101ba) (w 0x2e8420c8be7168e 0x1794048818509c2 0x9a0bfc2b30a2a 0x3f407c84270096)) (q (w 0xb740264027968e 0xc5421085b507ce 0x1b8c03b8027030e 0x1d443aa8ba1077e) (w 0x2440c285e502fe 0x138c1de8be7168e 0x37c033417f8566 0x2440c2824f0782))) (q (q (w 0x19e5a384e317ce 0x239c120869b10a5 0x30408285a3041e 0xb7627188a10552) (w 0x2d1c40b842100ce 0x28d40034067849e 0x2d1c2c682150d26 0x862003c1e717ce)) (q (w 0x2dac56c864505b6 0x19c3ad81e7000e 0x135c2e5817f049e 0x11a45f384e3168e) (w 0x1f42003c2b309c2 0x1f341598b4705ba 0x1e04980070e9e 0x320c01486df0099))))))) (q (q (q (q (q (q (w 0x30407c80ff083e 0x129c606835f0cea 0x1794498404d8946 0x5fe05f804c80cf) (w 0x5fc17882f50a31 0x1db4033857b0ed2 0x19e2508091030a 0x1e6410ac7e502fd)) (q (w 0x1d0c03387ed0952 0x1c2548091030a 0x61423f804c80cf 0x88a026c0070122) (w 0x8ac070808f0052 0x3fc40381ed050e 0x239c122824101f2 0x139445082a90182))) (q (q (w 0x19c0488185009a 0x5fc026c7d90f1a 0x23e0488185000e 0x8ac07e83c701f1) (w 0x14644ea841f0636 0x23c2ab85590776 0x2440c285e51742 0x8540268067000e)) (q (w 0x1c2548091030a 0x17944ef404d809a 0xbd43cc82d70a32 0x2fc5e9408f85e2) (w 0x16a20bfc4a3094e 0x1b1c03c82eb18ee 0x5fc26c83c50d1e 0x18dc2bd87551742)))) (q (q (q (w 0x1d6c3a882d70bca 0x17c4033808f009a 0x128c25384a90942 0x1d1c120404d800e) (w 0x30405f8217041e 0x2282033c5ab0552 0x2e8403384d900f2 0x1d9c31b857b0fa2)) (q (w 0x1e043eb82d70bca 0x128c02687cd0e9e 0x1c25084a9094e 0xb844f240078126) (w 0x37413b81fd10ee 0x2440038185004e 0x9b43fe890a809b 0x69c1258277045e))) (q (q (w 0x1c048804d0e2a 0xf2417986e4809b 0x24413b876d09c6 0x243c1394067800e) (w 0xa6447382c310c6 0x37403cccb504ee 0x134033824f004e 0x9e0038091030a)) (q (w 0x1e3c16b80d11581 0x1363b982770f16 0x30f2033c54f1115 0xa6412588e70586) (w 0x240c3c1408f84ee 0x242c55180b302aa 0x9dc117808f0206 0x1c01384a9009a))))) (q (q (q (q (w 0x394333408f8122 0x85616688c682ff 0x23c3c5817f00f1 0x24401384a9009a) (w 0xbea003c127000e 0x3044b04027802a 0x1db429b8766809b 0x192c3c2865280f3)) (q (w 0x8ac07081510cd6 0x201c12281ed0452 0xbac173824101f2 0x3fa047c2a90182) (w 0x304047817f97d6 0x1e4098808f8552 0x614184823905de 0x1e00385350122))) (q (q (w 0x88e0c5815d0125 0x1952003c091000e 0xb1453e8a1b0cc2 0x24609282e705d6) (w 0x6b211cc655020d 0xa2c0b485e10426 0x6b62b189950432 0x84e31d8a771345)) (q (w 0x143c3088c330e4d 0x2cc2e185bf1372 0x16b409a8b628497 0x15942b889dd1096) (w 0x26f410987410496 0x1ca41848af715c2 0x1bdc39d8493088a 0x1bba109c0070e66)))) (q (q (q (w 0x31e40c9424b8b6e 0x198c34881cd0d72 0x27742d5837715e2 0x1d92143c57d17b6) (w 0x86c4ba428b800e 0x54c5468b688567 0x160408389190cde 0x18442b285a905bb)) (q (w 0xbac14c829d055a 0x1f043be8125021a 0x191415985e50436 0x1f1400085cb0516) (w 0x1b2a170c595000e 0x198c2b783e70b82 0xab45b385a906ee 0xb7410d812505d6))) (q (q (w 0x434175829d055a 0x1d9410d812512ea 0x1f141708a7f072a 0x1c2f8877d0f82) (w 0x16aa156c2130b2a 0x8662be82191692 0x13bc250824f0359 0x6b62be85a7077a)) (q (w 0x26f452585331439 0x182c2b884450612 0xb762498af70b7e 0x1db416e81ad0ee5) (w 0x11142ca860b0aca 0x6b62498af70b7e 0x10841b883170a2d 0x13c45b184a1143a)))))) (q (q (q (q (q (w 0x87437283db026a 0x1d743b4876d050e 0x1c2f881ad187e 0x111418489bd0b2a) (w 0x6b62498af707be 0x13da16ecb611549 0x15c416e821b1102 0x1654497860b0532)) (q (w 0x16fc2228309137a 0xab40d6849315ee 0x8e404842dd8426 0x2e5c08688b501be) (w 0x1d4c3c687ed024a 0x28941434239873e 0xc942628086850f 0x16a400d80878af6))) (q (q (w 0x34c2b285710d82 0x32444ba875b1372 0xe7c11c821b050e 0x2cc0d682dd0c76) (w 0x2bdc57089bd07de 0xab424984450612 0x1c2f885950426 0x1cd415987d0835b)) (q (w 0x21a109c1ad0ece 0xbec2d48c9315da 0x26e406985650ae2 0x1d9c10d82130e9e) (w 0x2bdc57089bd07de 0x1f4424984450612 0x1efc5c987350e22 0x1bb2043c007035a)))) (q (q (q (w 0x85c4ee41ad8246 0x218c06882308427 0x1e2c4638b570db2 0x2f5a118c70f04ee) (w 0x8c6387823105a6 0x8e6070831b084d 0x1e32143c3e91479 0x85436242ad944a)) (q (w 0x40c60480d102aa 0x1e2c09282e70532 0x40e38d875504ee 0x2772047c125011d) (w 0x19cc10b86910ad6 0x19a10ac16d17e6 0x23a169caf70b86 0xa2e14582dd830a))) (q (q (w 0x1c14582310e99 0x16e40af82d28463 0xa2e118823b0926 0x1d0c170c15d05a5) (w 0x21c11884930516 0xa9c0e589dc8517 0x327448941cb842e 0x8520d2c1a5041e)) (q (w 0xb7404342a7858e 0xb8460e42dd8516 0x8c424980070be2 0x34446386c485e7) (w 0xb0c3c582770506 0x61a081c1030eaa 0x4b417086e307b6 0x3ec07c831500c6))))) (q (q (q (q (w 0x852096c0b3131e 0x6942b18a5d14be 0x15f45ed8317083e 0x12bc16282a6842b) (w 0x16bc2ac8cad1012 0x4b410a851f0a32 0x15f46078bdb15c2 0xb7417982ad0206)) (q (w 0x8c424981850be2 0xd4a081c28b010e 0x57c20d86c515da 0x2bdc16989bd07de) (w 0x14d429b84450612 0x21c11884930206 0xb74170874e8207 0x40c3df8493010e))) (q (q (w 0x40e0498087800e 0x75c5fd832b193d 0x2ec1f783ed05f6 0x180c2fe879b0dda) (w 0x43998bf90f8a 0x88c0a58143000e 0x150418485091186 0x62c081816309fa)) (q (w 0xcac1a44001810e 0x26f406882fb15da 0x124c2228ae115ee 0x50c08181630002) (w 0x21c0c583090a82 0x1e32986868003 0x14a4043c3b30b31 0x16fc33484370402)))) (q (q (q (w 0x10ba05dc6330c6a 0x1cda081c4bf087e 0x1f343d9839f1076 0x1524297412d8ed2) (w 0x261c5de4215864e 0x23b43ec42238a8e 0x4c4118c6390fc2 0x2cf441687690f82)) (q (w 0x88c39b84430a7e 0x1be457942838fca 0x24e2141c283064e 0x2bbc3158bc7085a) (w 0x1f0427e89bb1342 0x1d44117827915ae 0xa0e3f287b30506 0x1f34141812d0fb9))) (q (q (w 0xa0e13c8af2825b 0x2a7a145c0ef13b1 0xa2e21f828b0b8e 0x1f82153c0ef0f65) (w 0x5844858a93057a 0x156c38a89e50ed2 0xb7629b87d885a7 0xb7428d81670099)) (q (w 0x155c16987510ed2 0x1f0415387e50ab2 0x1ecc3f2812d0516 0x1da456787e08517) (w 0x156c2aa843d16fa 0x1f846248768854f 0xa9c3d1844316fa 0x2afc3a842a78fca))))))))) (q (q (q (q (q (q (q (q (w 0x1f7456b87c1054e 0xa2e3f287b30516 0x6c00a801f0d5d 0xb4e22188fa854f) (w 0x2392170cc490fc2 0x8c417087a30a96 0x1cdc3a887690262 0x1da2118c27b04f2)) (q (w 0x19e40b682e1873e 0x146c028831d0d56 0xd643ec85370a32 0x1f742ac85570352) (w 0x4b43d987e50462 0x54357416d8516 0x2dc45c484950036 0x27d42f2871517fe))) (q (q (w 0x10fc3e04231897e 0xecc16a823085e7 0x12fc5dd863b13ea 0x14ec28c4231939e) (w 0x9dc3ee87370777 0xf062ac855704f2 0x1f841e08acf0ea1 0xbcc4e783150462)) (q (w 0x1f043b4855b0aaa 0xfac21c842e8463 0x5b4077823085e7 0x4b43f287b30516) (w 0x15642ab8bac825b 0x8c607785ee82db 0x1eca145c63f126d 0xc9c3e642318462)))) (q (q (q (w 0x9d40b385210783 0x10d421883150b8e 0xb0c07785590aae 0xf1e3f0855713de) (w 0x12c4164869b0d85 0xd740d481ab06b2 0x4b421f83c68353 0x125415341ab8f66)) (q (w 0x171c5d74359891a 0x1f321aec7b301de 0x69e0bc81a705ba 0xe7c39b835d04ea) (w 0x187c12782c30352 0x18542ab855b01de 0x6a63d9812d09ae 0x16fc1f88c97054d))) (q (q (w 0xa9c19e842e854f 0x110431f84ef0b9e 0x6ac1ac81a90fba 0x1ecc26087b30462) (w 0xb0c077826e8353 0x6ae2ab855b0c3e 0x6ac13b82e10e6d 0x1eca118c22f0f66)) (q (w 0x8c43ee42838506 0x5b41e042318506 0x9cc2e38167086e 0x156c30f82c30356) (w 0x93c07784a10aae 0x172c39b827f0c2a 0xa41f2800c82db 0x9d411382430b76))))) (q (q (q (q (w 0x3e407f8047034e 0x1e142ac87690262 0x155c2ad861f0586 0x128452387a30192) (w 0x1d4430a824f01de 0x6a43e0823102da 0xffa0b6c7b3025a 0x14e42d441a7912e)) (q (w 0x1cdc3b487d90436 0x155c2aa8af304f6 0x313a0d4c3270f9a 0x6a452e81ab8942) (w 0x4b40b687dd0886 0x1c1c2fb412d8f66 0x6a6193874e82db 0x27fa118c4c515c5))) (q (q (w 0x2aea127cacb0732 0x123457b42838c76 0x21c408a8b70854f 0xa9a16ec48d09e6) (w 0x1ee2153c7a907da 0x24dc153808505ba 0x1e9c10f8ccc854f 0x21400087610dd2)) (q (w 0x1eda16ec48d0bce 0x7fe3b186eb03fe 0x48415382dd16e2 0x13cc08a8299026a) (w 0x4562f3848d0c1e 0xa6408a887103fd 0xa9c16e85e70c1e 0x123427981350242)))) (q (q (q (w 0x1d840008762822b 0x51c0a485c883ff 0xb7602f8274854f 0xb863a480850e95) (w 0xcf600080850d65 0xcba1acc321085d 0x10fc1ac432f897a 0x2ad417d4359897a)) (q (w 0xd644268bff06bb 0x12f421f83cf0642 0x10fc25e8ad28783 0x2a0404285e2878f) (w 0x14342e1842e87d3 0x12dc08a4419806a 0xf1c50085ee8837 0x3c407482f6878f))) (q (q (w 0x12f61088aac883b 0x191227bc4bf0fb5 0x145630986110bca 0x57c28680370339) (w 0x8fe15a823e8a2f 0x27ca290c1c90319 0x100c1ff80470056 0x10ba299c0f901fe)) (q (w 0x1d8a2a3c2f905f6 0x1b2c2b74559800a 0x14fc286458b8d0a 0xde01b88ac8b1b) (w 0x12ca2dcc0c1172d 0x43cf42238446 0x52429744b3810a 0x1c2c19385bb828a)))))) (q (q (q (q (q (w 0x133c2648c848bc3 0x1d2c00082e08bc7 0x181e31c88da8bfb 0x1794153c3eb054d) (w 0x116e22d84b08c17 0x143a258c4bf1775 0x13441b746138ae2 0xed41dc8ba68c9b)) (q (w 0xf941ff43b5823a 0x193205ec0bd0ca7 0x12444da464d8996 0x197e48e83fe8cbb) (w 0x146c1ce85af0c39 0x5240a1897a8cc3 0x29c2333c50b0af2 0x19ae1618145028e))) (q (q (w 0x5240a181b10ccd 0x1e00382208ccf 0x2d44190864d085d 0xcf436883eb0876) (w 0x193600c801d0026 0x19341b7848f074d 0x1e4c19e86d116a2 0xdbe00c801d0026)) (q (w 0x251427283990a65 0x49c061847b017e 0x1462339c7150c9b 0x1c2233cc51b158a) (w 0x2aaa1b7c36f0ce6 0x1fd43ef835f08da 0xdc41c68a8907be 0x1b5c28785650af2)))) (q (q (q (w 0x210c0c583090e16 0x32406280b70d66 0x64009801d0362 0x1c5438181490286) (w 0x17ea339c0b30e42 0x143c2b286878902 0xa6439081490612 0x1a3e0a1814704b6)) (q (w 0x1c2423c86e7123d 0x1bec12d82990d1e 0x50c0a380b30ce6 0x19ce1b787210292) (w 0x16c417f89c30be9 0x50c23c83ff0806 0x1704385468f8292 0x176c1d383bf13f2))) (q (q (w 0x17d41c684e50b62 0x15942bc8481024e 0x1a3c35983090a1e 0x6c4333854f09f6) (w 0x1c5438181490286 0x74009836f0e42 0x21da1b7c6730032 0x152c33345c184ee)) (q (w 0x2145a286d08ccf 0x1aca339c88b0e12 0x740098085112a 0xdba347c36f0032) (w 0x24c2f0469b8cce 0x7433946a98a8a 0x5240a180190026 0x1dc01046738a96))))) (q (q (q (q (w 0x74103821f033a 0x5140a180190026 0xdbc10d86f70aa2 0x1aa434785e08d5b) (w 0x31322f0c36f0a8a 0x4c00e86b50d5a 0x304129468f8032 0x1b6c27d866b0e16)) (q (w 0x181c13c827b0e4a 0x178434782c3187a 0x4c00e86b50d36 0x1c5438181b70032) (w 0x20b440941b786de 0x94e29f89990a5a 0x6dc387863f0ce5 0x864392436f8cce))) (q (q (w 0x35c21c84930c16 0x51c175829904b6 0x1b440db870f0286 0x1e4c29b8125067a) (w 0x6400e801306de 0x13041e984ee8433 0x124c5e8841b121a 0x7412d80d70872)) (q (w 0x17860a18013028e 0x1b44305c66b05cd 0x740098793067a 0x962333c2990032) (w 0x1782335c0d704ee 0x86410f80210cce 0xcf436881b70e1e 0x64092836f0f26)))) (q (q (q (w 0x182a10cc013003a 0x1e4c19e86d1024a 0x6400e801306de 0x2434196852e8bc3) (w 0x10e45e8841b0a06 0x178414c825b01ae 0x50c0a382190e22 0x6dc3878149028a)) (q (w 0xdbc3c9833d0da2 0x1bfc00c801d0026 0xcf41d386d08293 0x74009836f0f26) (w 0x6dc38784930032 0x50c0a3825b01ae 0x1b420dbc013003a 0x74009833d054e))) (q (q (w 0x86c37b866b0032 0x6dc14c860105d6 0x51c0a486b5024a 0x641b787930286) (w 0x197a0a4c013003a 0x122c27941b78186 0x6f40a482c08433 0x170437b41b18362)) (q (w 0x49417580dd0436 0x96c05982b1172e 0x1c840d88143028e 0x197a0a1c6ff0292) (w 0x3bc5bb4147890e 0x1ad40a2804c8293 0x7400981430db6 0xf6c4b940138032))))))) (q (q (q (q (q (q (w 0x50e26984368033 0xbcc06e8b2f0d65 0xbec17c84bf179a 0x10ca0d8c1250026) (w 0x4c17d82f90876 0x12844a886b2837b 0xbec17c8437037a 0x6c45fd86bd024a)) (q (w 0x4c1b5836306ce 0xbf417d82d901de 0x10ec2a341b18026 0x1fdc35942a78026) (w 0x6c436d8125054e 0xbe40a180dd09a6 0x10ca0a1c01305f6 0xbec17c80ef0886))) (q (q (w 0x15ec60a41b18026 0xbf456c86230dae 0x86c27d801305f2 0xbe437a42a785d2) (w 0x1b5a160c01305f6 0x8bc50589dd162e 0x81408c86db039e 0x215c34981c1042e)) (q (w 0x281c35e83bf08d2 0x254451384e309c2 0x2fec32281bd0d66 0xb1407784370982) (w 0x1abc16082a7058e 0xd9c17c836b05da 0x49400982fb06c6 0x6c43c981430d82)))) (q (q (q (w 0x19e42da83fc8287 0x31c32a41b186fa 0x8042cd41bd8172 0x1042153c52f0a56) (w 0x50c50e42c1887a 0x4c1b1836b06ce 0x1ac4353867885e7 0xdf62a588aa86df)) (q (w 0x11145a945038eee 0x1e4c29e80050d66 0xbec17b82fd06fa 0xd8c1b382f31502) (w 0x822a3c01306d6 0x17c42a3402187b6 0x111c3bb45478476 0x1af419e83e916fe))) (q (q (w 0x2a0417d82f70a8e 0xdac1b1836705e6 0xfa41be45478026 0x17c41be45c18892) (w 0x4c17b836305fa 0x1af42a588288bc3 0x8ec17b82fd0bc2 0x2a22300c013030a)) (q (w 0x151c19e82fb093a 0xbcc54080050d66 0xdac30087930a7a 0x354009836306ce) (w 0x1dc1ee45478476 0x276a03bc349069e 0x22aa1eec0130476 0x11243c9833d0a9e))))) (q (q (q (q (w 0x2a0417b82fd07ba 0xd8c1b3836b05e6 0xf762a384fb0026 0x1e4c05185371165) (w 0xbe417b82fd06fa 0x2a04359854709f6 0xdac17983dd07d2 0x28e009836706c6)) (q (w 0xbe417b810100ed 0x4c1b183670aa2 0xbf42e080a30db6 0xd9c1b582f305ee) (w 0x22aa03bc01306c6 0x2a0419e82fd05ee 0xdac03b879305e6 0x153c009836306ce))) (q (q (w 0x1ac010834a80ef 0x49450e402180c6 0x2cc24e802101fe 0xbe417b836b0822) (w 0x13ec17d836306ce 0x1272010c0050d66 0x4c1b1836b088a 0x17c403b80210be2)) (q (w 0xbcc54080050d66 0x4c1b5836306ce 0xefc251893e8043 0x139427080bf01f2) (w 0x2fec0598127021a 0x1abc0108af71512 0x1dc27d82fb05da 0xbcc54080050d66)))) (q (q (q (w 0x4c1b1836706d6 0xdac17b82fd0a06 0x17c4009836306ce 0x406224840c8043) (w 0x1034240844517f5 0x17843c980050d66 0xbec17b802108d2 0xd9c1b582f31502)) (q (w 0x174a010c01306c6 0x1124080822f1112 0x1af419e83e90eee 0xbec17b82fd0042) (w 0xd9c1b582f31502 0x28c36d801306c6 0xdf416c82a68043 0x14f429c87770dae))) (q (q (w 0x1dc27d80210a6a 0xdac17e80a30db6 0xd8c1b382f905ee 0x2572010c01305f6) (w 0x28e15b80778182 0xd32176c63b0229 0x221445542fd87ae 0xd41a6433d8692)) (q (w 0x1e942c189b686c7 0xf7623e84e486d7 0x912281c12511ed 0x2e422a3c0c1056e) (w 0xc2459240418082 0x1044b5854b0b83 0x17062e0887e8ba7 0xb022f0c21b1885)))))) (q (q (q (q (q (w 0x154443e42c187d6 0x182e24888aa8c03 0x10cc22e83b11219 0x10ba30bc3eb0c2e) (w 0x10d232fc52b076e 0x52333c3b3076e 0x19ae02084910916 0x19ce1f584b70861)) (q (w 0x1a3e0e781c705d5 0x17ea34dc3ef156d 0x2a0a354c2b90ad2 0x1ab617582e703da) (w 0x2dc2357c2b116bd 0x13f42c644b7896e 0x1ad6265890c8b1b 0x152c43f85c30a19))) (q (q (w 0x270235cc4490612 0x100c535806506fe 0x3e408680ff0226 0x70c12241138186) (w 0x164c33941c3838a 0x122c21c840f160e 0xc8400a437f87e2 0x2314022443994f6)) (q (w 0x302c12a82150db6 0x32a417784fd1956 0x2ac1ae40458a6a 0x199c32f83ad00b6) (w 0x2bbc27e8999054e 0x1bec10ac3270886 0x1c9a1aec7570a6a 0x1d3c29c859390aa)))) (q (q (q (w 0x20bc31f874d06ba 0x1143ab84430b9e 0x32121aec53505c2 0x197e22e83ab070a) (w 0x3212187c30f167d 0x1aba1ecc3d907a6 0x18e447546738b5a 0xb4c17046c18eb2)) (q (w 0x13d2169c7590d82 0x2a5c5c24117822e 0x1a4635286a70d22 0x10d45b888c30871) (w 0x13e44ca84a10a96 0xb4c3ad86fb0b5e 0x1b063ac87550886 0x59c18a886704e9))) (q (q (w 0x1b04361c51b0a32 0x110c1ae82e90586 0x1d6417087550436 0x3bc3ad874f0f12) (w 0x1d641fc82e105a6 0xd742a2821486bb 0xfe417082d30df6 0x29541b742158eb2)) (q (w 0x2fd4393435d944e 0x1d641fc82e1042a 0x1d3210ac7430256 0x8563ac82150516) (w 0xc541de835b0dc5 0x12a4213893302e6 0x3ac072874b0042 0x10ca0b9c0dd01de))))) (q (q (q (q (w 0x2d4452384cb0872 0x5c199436f87d6 0xf407f80d500c6 0x2cc301836f0a22) (w 0x21fc080813102e6 0x173c45b85c30e9a 0x1d542a5830902de 0xb4c3ad87590df6)) (q (w 0x172c10a88230e92 0x3bc1b7403d8e86 0xf4030874b02e7 0x172c411875b0df6) (w 0xb4c3ac82150e92 0x172c10a882310aa 0x1861968aae807b 0x85607880e90db5))) (q (q (w 0x1b6a169c21b1301 0xe2c01b432d956a 0xde0af850b0a1a 0x19e21b7c4d10d69) (w 0x30c29944338d22 0x10c423085c88a8b 0x1722052c0a1014a 0x104422f86170152)) (q (w 0x13f41f580a5081e 0xcc456f40a58022 0x2c1c22e8a4488bf 0x1bec052845f0db6) (w 0xe3434b40a587d6 0x294642890d081a 0xfac03084fd07d6 0x178c21840618876)))) (q (q (q (w 0x57e0af8066814b 0x117e23483bd1619 0x1b8c06e812301f1 0xf4c21a87490186) (w 0x117c3a684e90926 0x11862fe83a90cbe 0x23a4274cb0d0e99 0x118623483bd08c2)) (q (w 0x26443a5449b8936 0x185e3a484610eb2 0x197e1e7899b1909 0xe1424d82ef0c2e) (w 0xc2427e88aa8c2f 0x185c23083850a6a 0xf3c24e461785de 0x12762308385190a))) (q (q (w 0xef424e848b09d1 0x197c24d449d88d2 0x12743a480050e96 0x1d0a24dc3850c2e) (w 0x2d3c07f449d81ea 0x17d42b38c5d0a32 0x100c2d885b507ca 0x28bc354812307fe)) (q (w 0x113c24587490186 0xf3c1ed8c850dc6 0x1d143aa845f0e9a 0x11843ac838508d2) (w 0xe1624d874f0c2e 0x3d222fc80b1005 0x118623480f5877a 0x126e2ec84691521)))))))) (q (q (q (q (q (q (w 0xe143ab84eb126d 0xeb41d4845e870b 0x11841c2874c88bf 0xfac21743858e86) (w 0x170c1be4461887a 0x13a6224887f0612 0x13ae24382b1036d 0x1d4406181250a65)) (q (w 0x132c2688c848c2f 0x1d5c02285fc8d23 0x22a2022c5f1007a 0x233a34bc5b509f2) (w 0x2fa43c446b5805e 0x10e41a446c18af6 0x1b1e21d8b510612 0x1ad61fe86b507fd))) (q (q (w 0x1d5c2fe8677074d 0x1ad2365c5f1007a 0xd745e985b509b2 0x299430e86b5944e) (w 0xd76503835d0b5e 0x69434981070231 0x13f42a082a7072a 0x281c1ae874f064e)) (q (w 0x105c3a887450c2a 0x1d0c0988045144e 0x1d3421d87490eaa 0xf43ab85fd087e) (w 0x9a42e441a58be2 0x1b5e64283f1177e 0x1504297858f1186 0x17f41938be909fa)))) (q (q (q (w 0x17942f8803d0eae 0x17f42f286d68db3 0x1b5e2f8803d0eae 0x9a62e38269086d) (w 0xe5436ec47b0c2d 0x59c28f83150dae 0x10ec3a48131144e 0x1d0c022843f0e9a)) (q (w 0x230c36c874f0eaa 0x17c401e87570bfa 0x17f236bc1a50eb6 0x17c401e875701de) (w 0x9fc12a82ce8dbf 0x10dc2e3886f04ea 0x230c2f186fb0dbe 0x17c401e87570bfa))) (q (q (w 0x95636b81a50eb6 0x86c46a85170e4d 0x119c2d480ad040e 0x14242e486970aca) (w 0x10ac21c8519169a 0xc541908329066a 0x230c2f186d704aa 0x11421d87490df6)) (q (w 0x17942fe87550e86 0x6943ad86d90e9e 0x2b62f8803d0eae 0x146418a84d30279) (w 0x1142fe85c309f2 0x6943ad86d90e9e 0x9562f8803d0eae 0x143c2c5814b191d))))) (q (q (q (q (w 0xba414085650d1e 0x1c9c10d88dd0b52 0x954056854f068a 0x6943ad86d90e9e) (w 0x4c40228a270ea2 0x10ec3a487550e86 0x1d5c2fe843f0e9a 0x12d2056c5f1007a)) (q (w 0x15fc36e41a588d6 0x2b42bd8be90e9e 0x1d343a48131144e 0x1d0c2fe843f0876) (w 0x17c401e87570eaa 0x139451381a4815b 0xe9c2d1874909c6 0x228c161860305d2))) (q (q (w 0x1d142b885e30c6e 0x1d342bf84170ea2 0x1b043ad85e50962 0x17f42bd8be90e9e) (w 0xf43ab87550e86 0x1cb430841a58be2 0x139425084690c6e 0x253212ac5e509c6)) (q (w 0xb0c28a863708d2 0x168c17582e90532 0x1d342f281a504aa 0x15ec360875b0962) (w 0x1d5c3aa87430bfa 0x1d3409585f1007a 0x15ec360875b0962 0xf43ab87430bfa)))) (q (q (q (w 0x284433b41a58be2 0x1d5c2fe83eb074e 0x95605685f1007a 0x251427283bf0d69) (w 0x1d443a2844f0256 0x1d240d285fd082e 0x1d3c3aa874304aa 0x17c401e87570db2)) (q (w 0x185a1a2c469008a 0xdc409584e5077e 0x1d242348345190a 0x28443aa874304aa) (w 0x17c401e87570bfa 0x323431b4345815a 0x4ac4a281e10942 0xc141eb86110726))) (q (q (w 0x9543a485e50ae2 0x99c2e441e18e86 0x10bc18a851909f2 0x7842f180a50c6e) (w 0x17f40d280ad068a 0x1d0c2f28ba10dc6 0x1d5c36c874f0eaa 0x1a7402285f1007a)) (q (w 0x1d22052c2550e92 0xf7c1ff82550186 0x9543a48469068a 0x2f645ff802083c3) (w 0x1b8c05685fd00e6 0x1d543a185e51742 0x1142f8803d0eae 0x484347866284cf)))))) (q (q (w 0x2642d483c5077e 0x1c9c0fd821b16ce 0x10e42a78599089e 0x1d141a583530642) (w 0x1b8c0d280ad0df6 0x1d543a185e51742 0x1b640528b8f008a 0x1d5c2fe85e304ce)) (w 0xbfc07a85f1007a 0x1d0c12a874907fa 0x133 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,66527433515093),(3,262462633281657466569179332624),(4,14563614787),(6,3173137230899041058820),(9,1335409),(10,119860593524869),(12,1013430876867133585),(13,119860593524871),(15,119860593524883),(16,80273342496881),(19,65894242622850079749456006),(22,163426221028544491710826299398),(27,9298203972520327323781),(28,66800826099900788803485832),(29,98967322140813),(30,136901278269492),(32,990910679572848773),(34,139100301369396),(36,727940178934465571109608914953),(38,11140603957),(44,113260906021007),(48,1040449725718233140),(51,124259109511332),(59,68725651243061),(60,126451958227008),(61,127008090284179),(63,539804728798110070748749037703),(66,16979255381),(67,131407076188334),(68,1144052860663316666),(70,136349576364152),(71,47833118318632),(72,2576128489248662484062457617760260),(73,139103724535895),(74,9335065929974743072916),(76,631425892120716848832765902900),(81,8389361717),(82,9408979019151560155188),(86,139102785011764),(93,9445881505704490549398),(94,50583239565331),(95,62128917159968),(101,15089828501748629823497),(108,14228553877),(109,1148557009912176828),(128,1121517267790217412),(129,1148541614467727558),(130,123314603042287727302688800),(131,1819512527936528430),(134,2751725573),(136,29139809861637),(137,414377898989133856),(138,9445872500154973249752),(139,77379554490087314971680919),(140,122106193763037305243140128),(141,55616122018262019586916372),(150,876630),(151,53329065574417),(156,2150098844208105591415719610859524),(157,47831507533831),(158,122060220809414),(159,1842008535035191302),(160,27381252195),(161,7932757550916841644097),(163,68725181480980),(164,140202162405542),(168,1315075283132653572),(169,1315079681447600132),(175,124259109511301),(178,810742502202318980),(182,2535603291981519605144082547425326),(183,76473745614133375316426920),(185,1139529467410686114),(186,16912310364),(189,29139474219027),(191,270245116848013317),(193,1035923583082487942),(195,959381083128144008),(197,15503892644),(207,1139511872942579848),(210,139100301418548),(211,414377898989232148),(212,968383333372051508),(213,118761685827679),(214,123154966773793),(216,54168272163194087940543309825207550029),(218,4685981958661636407358),(219,68725651447868),(221,88253540411943916274876420),(222,1824004582758588422),(223,102266259734690),(225,29140346839060),(229,314473344153957999514575323181),(232,7423676388582859890083266424193084),(235,1044962122310688903),(238,8707881124070914588813),(240,9408979009805711319092),(242,16913375373),(243,572010484829118496),(249,69827377356839),(251,2150175607069896720337864199553028),(252,860289795288826018),(254,101167217893526),(255,1139528361589768256),(258,122106193763037305243082784),(262,572024227247915055),(265,38387859393796452441923629),(266,968372886065676340),(268,77379554490088964776173728),(273,136904701190294),(274,97318457409577),(278,9371990951566763212966),(280,8302025743848468381841),(284,56631157776391),(287,562979093835259945),(293,468430990323638319),(295,3837386685927398170694),(297,75264155684709945279103142),(298,1148557007496052788),(308,999917328065257639),(321,9408979014756534567118),(322,631416522428970897253002395718),(323,6308945939),(325,16980582625),(329,124258908332187),(330,563017031214342189),(331,75566202618122521378521275),(339,9371990951566763475142),(342,69825968529475),(345,62126769479721),(352,1121514519011033236),(357,8523224517305122979973),(358,12819202210),(359,140200551743650),(360,51683154124822),(361,68727060570153),(364,1148557008368713909),(366,896320791397974151),(368,1139528367697461300),(369,1144041311294529686),(370,4685981960860726591535),(374,9408979012007554146520),(375,1035926878462746676),(377,968354193227153521),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,8560212596989648576648),(384,178125984538628),(387,8560262142083711697029),(391,1013428677710028948),(398,1468220762757849094),(399,1468229558850871302),(406,574469467897412983883866095668),(407,9445746396616225120463),(409,70126184012817578937352326),(411,8597182655677722960034),(412,129755728085129),(413,9187550532977523703905),(414,9298203972522475045060),(419,8560262141533351903367),(426,178126185865220),(428,123709488251087),(429,7969952820925654245509),(430,1416266118938264122958458532908140306648023072),(431,15053020595190753755202),(433,8560226107788530851973),(435,932334193106534532),(437,4686036006805034360880),(438,116004651442196),(439,122609976647877),(442,4612235519711716900941),(444,999917878962200726),(446,1135044010463297732),(447,1013430327111753908),(449,1076480171736342663),(450,121510062096436),(452,972894631594926228),(455,1153060609606516909),(456,136901949825159),(463,66527634661417),(464,38387453479846891496267846),(466,968383332164452484),(467,14765711573),(471,1139512421825306709),(474,77077212323189069018562710),(477,4464607518428148318249),(480,1044958823038181538),(483,1153045214095073300),(485,69825095983126),(486,2576128492271751800856476037488672),(492,8302016732799110881332),(494,563003285104599072),(500,9335034403677772824780),(507,981902380739747986),(509,9150598490336890331256),(524,574471281581366882099606397061),(525,9445872500154771898583),(526,968382232652865668),(537,1416251146015577968656245512340924377781076034),(540,981902929958592674),(550,210474592093025682629977063430),(553,21103786607843360369071319074023481376),(554,1148557009912299708),(555,92365486620705),(557,262472306053458114634320543810),(559,77380661294731738014687439),(560,1121518367436087494),(561,117661972979867),(568,2535563671855448907461402672087084),(589,121504558719041),(590,810701265415307316),(591,53332622876737),(600,1148557009174143191),(601,1139533859148005463),(603,1013430327178879126),(606,562985690569449504),(614,35737148137504),(621,4686035998007800537120),(627,32989308690452),(628,1135044009590882452),(629,8389304385),(635,1148557008301646014),(637,756685010740740136),(641,4362510344),(643,906210496653181138927253831743),(650,9335169523762027266236),(651,8560307160485383684229),(656,3837197513300155637798),(658,140204444541135),(659,122058341245070),(665,32039928803546090067722260),(674,3911124121526622322720),(675,8389042212),(681,122106193731489567527477280),(684,963836847690784832),(686,752161617890566214),(687,554003234286264358),(688,105007723020320),(689,4685981958661636603942),(694,33853944816841031409844268),(695,1639378441399271468),(700,138554371571884),(709,37480722275684918933962796),(710,136904701411492),(713,1121515066551074856),(714,92367097765991),(715,139654017630414),(716,131407076245678),(717,139654017433774),(726,756683909819277361),(732,4362510358),(733,127558852591779),(736,70125667490454022611173508),(744,14905541226988472623148),(745,75263749811297727909527717),(752,4612194960923569856553),(753,9408843898519966613556),(759,123709488226454),(766,1139528365549494324),(767,981899629007347752),(768,136903493353641),(771,9408979025202230313134),(773,76170886942909064915099844),(777,1139534964297597092),(780,1139537711398051893),(781,129756533653668),(787,972895731307806868),(791,32038674249289998237212676),(804,123709689569413),(805,1751936540138848260),(806,62129521303637),(807,1787965337157812228),(808,508960090381361169),(809,50583239294995),(810,1823994134176776196),(811,1842008532686258180),(812,7748447747163028619411),(814,9445746394417000456352),(815,69823768085966836678950964),(816,38387453524891683795820582),(817,37480722203628425615786028),(818,3350807),(819,1076479072627450006),(820,138001461330070),(821,8302007727800624390277),(822,3219749),(823,3252517),(825,6198754595839811264529),(826,3252519),(828,98531513050719486512644174),(829,1769972931565568044),(830,1787960941393371154),(831,62128917282833),(832,4686026999605779816518),(833,1819512527466643500),(834,1842030525603495980),(835,68726725287996),(837,1148557008368713906),(838,563003286044188737),(840,1004420928095289396),(841,14942340130748496445506),(845,972894630655205523),(847,53332153114644),(848,3252549),(849,3318085),(851,3252551),(852,68727060791341),(854,38085074320371410448777248),(855,68723839205393),(856,14610298737421724516418),(857,954843394345042004),(859,436899746557763616),(860,136903493189780),(861,88255421988844984502124548),(862,1134987379439861884),(863,7859209291242790887558),(865,534855083744526913508417003618),(866,80273342496880),(867,76473118361778427094761634),(868,35735604437000),(869,1139527817538994228),(870,13540387581146570522690),(872,963850593599782998),(874,277332120402588641210264829996),(876,1148557008704012340),(877,810728206269186100),(887,468430992672546863),(894,572017632124526614),(896,15053034108739421585474),(898,65289853454961072554352700),(899,309519165997544756919495245870),(902,950360688592978068),(905,1000293939306801604551871209504),(907,53332018733109),(908,17181909161),(910,1139538264241643693),(913,959367887847833733),(924,68726724976693),(937,47831507435527),(943,2150098844208105591415721020260358),(949,123709958054101),(955,1117012568181407864),(959,1148555906038276244),(961,9408668237791386419350),(963,3837242549296160636935),(969,1116972980930379896),(973,508963935249268753),(978,508963938873499696),(999,17114833121),(1009,572025878461669447),(1011,3837206520499544596516),(1018,463924093772251215),(1019,46732801212438),(1020,104465954152598),(1021,69827377741886),(1023,139653480439977),(1024,46733271195701),(1026,16912982191),(1027,292763115857379348),(1030,1044962121438535813),(1032,9408843893572164190248),(1033,139654017376430),(1034,118211795656837),(1036,14631198875),(1037,1148557009912430812),(1038,508960088569323561),(1040,1157562001754161216),(1041,977380083239649332),(1042,119305065365568),(1043,1157565308677881920),(1045,508942496182009897),(1046,1148554809748234456),(1047,1148557009912398040),(1048,4464621033075656753200),(1049,140200081932438),(1050,140200082030742),(1051,619027450555899340452879679642),(1052,1044962122311188649),(1053,15503909033),(1054,1044962122311327910),(1055,828760198038405184),(1056,127008023158934),(1057,14430150804),(1058,140754200355029),(1059,990910679573217485),(1060,1153061709319864508),(1061,981897982156013608),(1062,122060287959175),(1066,16711876777),(1067,262470492037476332793191841836),(1068,139653480300713),(1069,139103322153108),(1070,103366442524820),(1071,118761685926023),(1072,1071984270166769833),(1074,1148557009912398008),(1076,1148557008704381135),(1077,47834460618772),(1078,69825498669118),(1079,116010826121366),(1081,382843355748802580),(1082,4612122900578739322892),(1085,9335047913926496157736),(1086,136904768659640),(1087,118761551708308),(1088,88515048603696),(1089,69827377725500),(1091,69277554835520),(1093,127558517170340),(1094,1044959372659425413),(1095,8560307184677793996933),(1096,68725651243059),(1097,136904768684213),(1100,572010484829143110),(1101,8191187626477661372558),(1102,2271904730338006202848682145497134),(1103,68723839205408),(1104,35737685065760),(1106,140754200363189),(1107,2150190453584401461496005454520324),(1109,1135034664614461636),(1110,76171071437359852419358856),(1111,1139514621721690274),(1112,1067415241073754160),(1114,571992889958408224),(1116,68725986951233),(1117,9298203972522273767557),(1118,101167217803412),(1119,53330676514864),(1120,727940178934488086356751859717),(1121,139103792021709),(1123,104465954054279),(1124,101167217688724),(1125,137454121795771),(1126,8560262142083107790981),(1127,3911115110478942609412),(1128,9187334327205899813014),(1129,69827377856604),(1131,50583239802933),(1132,53332018872373),(1133,9445881522747927412910),(1134,508942496047636512),(1135,53332622934081),(1136,815242802086527040),(1137,563000536660975669),(1141,17181909205),(1143,4612194978515957227561),(1144,1148555905367113890),(1146,563017031214440493),(1147,3557031944),(1148,563009331411722260),(1150,114905475416096),(1151,55615273684231603673088087),(1153,10133700628),(1154,563017029805252677),(1155,277331515939624790701357154348),(1156,103908211294240),(1157,103366442524836),(1160,50583239565348),(1161,4685981960860726730799),(1162,6641584539998488272936),(1163,563003285440167968),(1164,1783483730447679532),(1165,563009333223923732),(1168,1157565308677881968),(1169,382843355278901268),(1170,136901815607429),(1171,8389402718),(1172,6510256196),(1173,846777897163571333),(1174,3910998008641085620268),(1176,140204511707358),(1178,136901815607460),(1179,17181909217),(1180,136901949825174),(1181,1139538264241578148),(1184,53332018872340),(1185,127558516908165),(1186,53332622876704),(1187,77078245408419437501218966),(1189,15839076485),(1191,90713736257556),(1192,563003286044188704),(1193,6174711890),(1194,508942495577874464),(1195,3136216737647807332357),(1196,129757941899301),(1197,47834460635158),(1198,563000534983155732),(1199,140754200354985),(1201,116011832107030),(1202,1044962122311188615),(1203,8389042226),(1204,990912329042010308),(1206,9371909852130196578344),(1207,137454121820307),(1208,105014165512252),(1209,1013430876867526816),(1211,8560262142083107954821),(1212,16711950505),(1214,1067415241476603952),(1215,636378258401173301712845709353),(1216,8389140528),(1217,12684107824),(1218,4169459613796068098093),(1220,16711876792),(1221,16711950520),(1222,495453140528291910),(1224,8389320789),(1225,68725181661204),(1226,572024230469492830),(1227,1139547610023633080),(1228,136904701427878),(1229,127008694296791),(1230,972895730300788883),(1231,118761685827731),(1232,140754200355000),(1234,9335169515514951745656),(1235,8389304402),(1236,7342632901535245418628),(1237,136904768676024),(1238,314470321470415540720478142508),(1239,130857454854319),(1240,69521019982594984262156422),(1241,138548599619708),(1243,69827377872990),(1244,76473265944736015861588117),(1245,136904701575352),(1246,1139531116745236676),(1247,69827377668156),(1248,342311506039324676),(1249,124257968619629),(1250,1035944471051493460),(1252,572025879736934494),(1253,1040432680335081608),(1254,1022418282630906004),(1255,9408852906269715513494),(1256,131403989008559),(1257,77380661434328480975593634),(1259,8560329700476370092167),(1260,9408852906269715611798),(1262,4686017992406793510960),(1264,1148555358832025663),(1265,79169199677481),(1267,62126769537041),(1268,14228299911),(1269,1121518367436087446),(1270,79169132568617),(1271,69827377872958),(1272,1135033556780195901),(1274,1153061709319749822),(1275,1076422440597127216),(1276,123314603042287727034376258),(1277,1130522268155822230),(1281,53332421550148),(1286,7969930302377627287687),(1287,1116968032187777040),(1289,1139529467276443853),(1290,8117540287063797440645),(1291,1117015317564457080),(1292,1139547059596730488),(1294,119860593524800),(1296,4685981960860659482665),(1297,9150233644884560453692),(1298,572019282063188035),(1299,508960089911697440),(1300,8389484636),(1301,972895730905170070),(1302,68725651243067),(1303,8389361723),(1304,74961370777932934717407352),(1305,69827176046639),(1307,9999482888),(1308,103366241058964),(1311,262472305868950137102397882384),(1315,122060220833942),(1316,887308094182588581),(1318,563000535318634528),(1319,68725651284027),(1320,1135029716073300092),(1321,46731995906053),(1324,96114288681857373589422126),(1325,7674638247921714298889),(1326,8523702366),(1327,69825297129531),(1328,1071984270166999255),(1330,572024229395554336),(1331,572025876515348512),(1332,108312969494662),(1334,76170185763930494244798588),(1335,69825297096763),(1336,118210252128422),(1337,999917878961922198),(1338,69826370846779),(1342,14905446628855839596585),(1344,981902380337037398),(1345,4649056922773817245740),(1346,1148548762098712766),(1347,68725584339012),(1348,120960574963860),(1349,1121515067759722629),(1350,468430988847120391),(1351,68725987065921),(1354,122408425186410819356295234),(1355,119688342092277903713206338),(1357,1004420928631717972),(1358,1121517267924459668),(1359,140202162454706),(1360,1148557009912430780),(1363,66498779337645340180627590),(1364,1044953874564259973),(1368,118761685926095),(1369,8560262141533486194824),(1370,1044953874766020741),(1372,131407076245695),(1374,15503769769),(1375,140202162454709),(1377,139654017458350),(1378,1468220762757849127),(1379,200665972908036),(1380,65894242622850078675615876),(1381,468430992672694351),(1383,563017030878896181),(1384,101166210342935),(1386,382843355815747604),(1389,118761685311583),(1390,136905037242564),(1392,123709823819924),(1394,7859128219301800099880),(1395,136904701427847),(1396,9408979025201559150754),(1397,8486358059002610696360),(1398,123709689569415),(1401,16711868600),(1402,77380661294714143345311906),(1403,123709823819986),(1405,436899747497435168),(1406,563003285842878496),(1407,5704802357),(1409,137454457340082),(1410,69827377520690),(1411,990910679573217413),(1412,6509740052),(1413,69827377668161),(1414,6510313552),(1415,3557031958),(1416,53330676203540),(1417,17181909208),(1419,127005539819670),(1420,8302034753247350751377),(1422,1148545463832297679),(1423,69825498636355),(1424,130857454854359),(1425,1144041310891876502),(1426,8560239617486827618436),(1428,8560329700476840345736),(1429,9297974255951700541564),(1430,129757943079076),(1432,972895731106570390),(1433,15101255815),(1434,14227628085),(1435,1148557009912316094),(1436,123153825849411),(1437,292768063391268881),(1438,140754200355032),(1440,262474421489161483201370275844),(1441,1121518367436087431),(1445,12080816263),(1448,139102651064525),(1450,15503532167),(1452,8389140542),(1453,563012080190726176),(1454,572025879736934462),(1458,138554371571901),(1459,4169459613797343305769),(1462,8228220748206714683528),(1463,120411020517526),(1464,999919528296767638),(1467,140199679279254),(1472,1148557009039925468),(1475,6789212564924643917876),(1477,572019281995980887),(1478,1013428677710069965),(1479,16040902799),(1481,1035920281392980070),(1482,62126769537065),(1483,4362256404),(1484,16711950517),(1485,9194446868),(1486,127557644738724),(1487,9335169517714511872120),(1492,364829504176177156),(1493,572025879535558743),(1496,6510329941),(1497,8744801644812892143752),(1499,9150242661430939549736),(1500,1842018981268070406),(1502,140754200363177),(1503,1148538315932745878),(1504,74961702576085696418160700),(1505,124809602973792),(1511,508963937866604583),(1513,2515298598550982996049172416266306),(1514,2150158270771006118243477641109550),(1519,2576128491667288936085707345477676),(1520,140204712927454),(1521,2292174757820739162940198124306436),(1522,1022438075987951764),(1524,15973802199),(1526,15973802153),(1527,19948751844240868136501252),(1528,4686022496006420889679),(1529,32038674249289998237229062),(1531,1139547610023649464),(1533,1008926177124515936),(1534,124807321944214),(1535,122060287959187),(1536,7969952822025636069509),(1538,12685050031),(1539,572024230469156911),(1541,8560329705974398263431),(1542,119687567288493311217205314),(1543,495453140528324615),(1544,8389304373),(1545,9408965508355497230498),(1547,563003285440184340),(1548,8389484597),(1549,129757876076757),(1551,572025878663061566),(1554,9371954865036054929461),(1556,68723436593188),(1559,8707908162161353261224),(1560,549493036447842323),(1561,103914922221588),(1562,7342691439533838475398),(1563,77078245372382394145046678),(1565,4169459613797343174701),(1568,29140078370836),(1569,562985691710398512),(1571,1157565307067269232),(1572,563003285440045109),(1573,2576128492272046993798198600974340),(1574,53330676531248),(1575,122060287959238),(1576,631419546256495266526410383522),(1578,2662693),(1579,4362584112),(1580,972894631460651144),(1581,46733808074805),(1582,279808000370424893023302664236),(1583,563003285440184373),(1584,508960088569397289),(1585,69827377856572),(1586,161083554308100),(1587,572024229798355023),(1588,8302025743299115614368),(1589,1153061709319626942),(1591,69826370871355),(1593,68726725271643),(1597,1010196855158174857030877593632),(1598,25692477882694733395968004),(1601,1842020080779714564),(1602,981897982156111924),(1603,3837206520499544596488),(1604,468400752277356551),(1605,1076464776895651990),(1606,105016045502636),(1612,9445881522747591794850),(1613,563000534983155748),(1617,14905446628856040955950),(1618,1135006070466060309),(1620,810740300024455220),(1621,15503532165),(1623,7711247990048604823593),(1624,307042076292137574543114387500),(1626,12617949353),(1627,77077581330112742876848290),(1628,35736879530001),(1629,77077581330115491655917730),(1630,168798831569560898580178606325694585995305),(1634,77380661434362018630697122),(1635,9408979012007554154658),(1639,140203303690415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d421783150a31 0x11ec04c40f587be 0x69405685e301ea 0x1d3c12a87490bfa) (w 0x17c401e87570db2 0x30143084099808a 0x2641b085710b32 0x1b642f280a503c2)) (q (w 0x3d423489528133 0x18ec25f8ab9065e 0x2643a684b109ee 0x1d242fe81a5015a) (w 0x1d5c36c874f04aa 0x26602285f1007a 0x13f42a082010a5d 0x165c2cd80a5864e))) (q (q (w 0x16bc26e899483c3 0x14641ae82df0b56 0x1b2c3a78749036a 0x1d1418a8321064e) (w 0x1142fe84170ea2 0x1d6c0d287550e86 0x17c401e87570132 0x12ac1c08bd284ab)) (q (w 0x127427185a7094a 0x6ac2fe42678e8a 0x6ae2f8803d0eae 0x183c34982990231) (w 0x187423485d70bbe 0xf141df81ab09c2 0x191412a813104ce 0x1143a887450e9a)))) (q (q (q (w 0x69405687550e86 0x17c401e80990eb6 0x1b0c0d484348233 0xb0c2d784c101de) (w 0x29c20d4c6230c3a 0xb0c0b380ef14e6 0x1d3c0d5c1b50a3e 0x12846278315064e)) (q (w 0x2643ad81190352 0x17f43aa80ad034a 0x1142f8803d0eae 0x2660cb827e808b) (w 0x1882056c4bf0505 0x150c60541198a0e 0x28417c41a589fa 0x6a62308b4313d6))) (q (q (w 0x10c212ac3eb10fd 0xa0e250826781de 0x12443a6812709c2 0xb2216fc3eb08d2) (w 0x7d45378857055e 0x1a642ec8621136e 0xfac42342c98d26 0x3741bc42df85be)) (q (w 0x49c12a80b301f2 0x103461a8466865f 0xb7c348832e868b 0x20c01c8c68865f) (w 0x48c03186e307b2 0x2cc07c80fb0242 0xe406e85ee8073 0xcbc3a68255190a))))) (q (q (q (q (w 0xcbc3a6837f05be 0x12043ac40398876 0x17946624083808a 0xb7e022875884ab) (w 0x10f458381a91539 0x80c2cd41a987d6 0xc2c20e8840865f 0x93e1cb824e86bb)) (q (w 0x75614681d503f1 0x7741c941f98332 0xc542ae8a7083bb 0x3bc21884350b8e) (w 0xffc1bd89c086f3 0x43ba437f8802 0xcac4b243938f2a 0x104c1c68578872f))) (q (q (w 0xfbc068850902c2 0x250c35e83090316 0x29821ecc4fd072e 0x14f443587bb13ee) (w 0x2cc39f87ef0436 0x32d449a87eb0ee2 0xbfc2b281e304b6 0x13f40b0850d0a16)) (q (w 0x15041ec87ab045e 0xb3c197852c85ff 0x8bc14b825704c2 0x95c132865887b3) (w 0x80c13a4413845e 0xf62101c17d135e 0x14bc13a83b3051a 0x6cc00e822f09fa)))) (q (q (q (w 0x29c1f983ef0b7e 0x98412b43d98156 0x15e2146c22f051a 0x10ae286850b0716) (w 0xa5c3fc82bb049a 0xfbc2df81b309fa 0x14b214bc0ab07e6 0x29c14b828d07b2)) (q (w 0x23c4116428d89fa 0x13f4117828d0b92 0x8b60d981b9003a 0x2843fc82510855) (w 0xa3c148822d0826 0xa342e482930bd2 0x8b611784fd0366 0x17d424382b10ec1))) (q (q (w 0xbfc2e485d70bee 0x78c12d80d1014e 0x58438e850b0aca 0x8bc27e817d037e) (w 0xcba146c22d003a 0x29c13a85c90c5a 0x14bc1d9822f0142 0x28627e828d0a5a)) (q (w 0x58428581e304b5 0x6fc0728202814f 0x7411680a1014e 0xd9a00ec22f09fa) (w 0x26a429782a70302 0x7411784fd1286 0x78e27e83968143 0x78c35983af0da1)))))) (q (q (q (q (q (w 0x1c6a116c277003a 0x250c11640138026 0xbe2050c4fd0142 0x5140c0822d9286) (w 0x7427e852d0a56 0x118c4578836828b 0x1a2c2f28591059e 0x8bc27e871d0142)) (q (w 0xe5c53440a1828a 0xd942bc88ab0a16 0x13f447885c907ee 0x286050801d045e) (w 0x143401f839705ed 0x8bc27e8161014e 0xd9c1534145803a 0x7427e81e305f2))) (q (q (w 0x13f44a181450142 0x14bc02e822c8143 0x13f4050817d0406 0x286009801d045e) (w 0x8b6286888d05ed 0x14ac0c082f902c6 0x4c00e84fd0a5a 0x84362428d8142)) (q (w 0x8b611681630043 0x58405384070a19 0x204c31682cf0b92 0x14bc02e820304ea) (w 0x8bc27e822d0302 0xa340508013003a 0x29e19889648143 0x96c28582bb0af1)))) (q (q (q (w 0xbdc01f8a690622 0xbcc362403f89fa 0x6fc01f850d02c6 0x14bc2dd817d028a) (w 0x284053801d045e 0x76050832709fa 0x58c00a83110c25 0x58c188850e807f)) (q (w 0x762a0801c8143 0x5160b082bd04b5 0xa3604483690b35 0x1eaa0a3c0c3028d) (w 0x214398428f85a6 0x278c4f642918e5e 0xa5e60887708527 0x60427e85410a5d))) (q (q (w 0x2143dc42bb8042 0xcac01042f38f52 0x204c0dc808885ef 0x122c248884a85ff) (w 0x7b41bb88568623 0x293c17582e70bf6 0x4ec327432b949a 0xe04366432f821a)) (q (w 0x176444185f703a2 0xe8c2ec85f908a2 0x31420e8c9ef0ff6 0x26da198c5bd0bda) (w 0x1dda1b3c7fb03ea 0x2e4a1d7c48b0922 0x150c40643d98b2a 0x104e260876a880f))))) (q (q (q (q (w 0x2e32176c4b905d9 0x4d400c442b888a 0x113e267845e8033 0x162a1dac4d50769) (w 0x11242e9445f8aaa 0x12461ea865e88cf 0x94a252c5570da9 0x2dc0bd425389fa)) (q (w 0xb2652e82c882f7 0x114a195ca290655 0x14f43f544538256 0x14dc3ea44b58e7e) (w 0xbe4054826c89bb 0xb8c0bc87ff072e 0x2a600984fd157a 0x1404289910969))) (q (q (w 0x12d626e87ea85c7 0x13760028085003a 0x11341138b771645 0x109406e80e101be) (w 0x329455e8179062a 0x1e5425a84dd0eb2 0x89e04283e1000a 0x113611b8cab0041)) (q (w 0x89e1718991044d 0x3841bd802b1381 0xffc20080ff01be 0xf840618125172e) (w 0x137600982ce85c7 0x17e2283c0150041 0x331a228c5db08a2 0x89c3b1455d897e)))) (q (q (q (w 0x14322c5c76f0ec2 0x20f22c8c541061a 0x2cea2cac4fd0a82 0x43d041298252) (w 0xe743f14597810a 0xe6c1cc89b6873b 0x1cfc000872e8737 0x7c40fa851e8b47)) (q (w 0x86625d82188b77 0x24da25dc44f09e9 0x25e439f45d38c7a 0x178e1c68adc8baf) (w 0x175a2f4c2791191 0x175e3b887eb0566 0xdf4008836507ed 0x462a585c3164a))) (q (q (w 0xdf62eb8b990079 0xfde1f6848b15ed 0x195a17ec30505f9 0xb8c3b8414f829e) (w 0xfc4265813c85c7 0x17b660681048baf 0x9c2309c64f0cae 0x11ec3d54617845e)) (q (w 0xff41b989168c3b 0xb8417183e10262 0x31f2170c7490e96 0xb8409887450276) (w 0xf841ff80c707fa 0x3fa170c74b0e92 0xf72065c0f90196 0x129c251835f13f2))))))) (q (q (q (q (q (q (w 0xac419543dd98f6 0x18b625483668c43 0x2c6232cc21f0d5d 0x111432c86e307b6) (w 0xfe423c82e08cbf 0x19de098891685c3 0x1a2e2c081690a35 0x1a3e23c80390e91)) (q (w 0x1c9c01e82d30e85 0x2744575469192f2 0x1a4634887548d2f 0x1a6621785c30679) (w 0xf2183c075060d 0x1a3e348874d0d1e 0x1d0c3488a8f0e99 0x1b6a34ec03d0942))) (q (q (w 0xca434e8bff061a 0x10d4186841c8d5f 0x107634e86fb0d5e 0x1bec21c80ef16e1) (w 0x17c434e841d0d32 0x194437146af807a 0x2ffc36d86af1552 0x17c43aa86990652)) (q (w 0x1a3c348874d007a 0x107620e87430d3a 0x1072133c5c304cd 0x25a4642441d8a96) (w 0x1b8c1c283a907ae 0x18c0358353069e 0x10743a182e10e92 0x152c348874d007a)))) (q (q (q (w 0x4042338b9c8753 0x2c9401a888a8203 0x28dc20844678b86 0x4041c2835308ce) (w 0xb843a481850262 0x1d3401e841d0e86 0xea61d4854b0d22 0xb841d483090e91)) (q (w 0x1a443a68743007a 0x1b6a1d4c593083a 0x1a343a14037806e 0x208c348874d007a) (w 0x289a20ec3a90b96 0x2ee460b44678262 0x128c1f0846706be 0xc6c18b841d0eaa))) (q (q (w 0x110c3a587510e8a 0x1a443a683a91046 0xc6e01e85cb0e86 0x2ff44638237006d) (w 0x37416b827b170e 0x136c3ad831b084a 0x154409883e10be2 0xf43a182e10e4e)) (q (w 0x172c41186910e9a 0xde1d484430e96 0x39436d81570595 0x5e41118cbb118e) (w 0x154437d827b05ae 0xdc3a782e10e4e 0x208c1f088990eb6 0xf41d484430e96))))) (q (q (q (q (w 0x172c3a186910e9a 0x18ac26d875a8447 0x21842e28bbd04da 0xc5413d81791072) (w 0x154401b874f0446 0x1d2c17081310e4e 0x1d341d484431046 0x172c01e87430d22)) (q (w 0x4642cf8c62806f 0x12a42ec8bab0592 0x1a4c369847d08da 0x1d143a884e314ca) (w 0x11b425485d90a26 0x1384049875908fa 0xf63ad81270952 0x2c92111cb590e85))) (q (q (w 0x22ac1b0842b0cd6 0x13f40c583090a82 0x25bc36d42c9888a 0x2af41fb839705fe) (w 0x152427e8bed080e 0x1d3411387490592 0xdc3ab8093007a 0x8dc28b86da807b)) (q (w 0x150c0d28b2303f6 0x5e427e8bed10b2 0x69601e874b01de 0x63c0e98a5b0dc5) (w 0x52c01d8a490f36 0x82c238418f8e4e 0x17d42d481c10502 0xd842b2857918c6)))) (q (q (q (w 0x7062ec85f1072a 0x1d54455818f0a15 0x70401b87571952 0x1d143a885f113de) (w 0x1d2465487550e4e 0xd8401b87570072 0x166c56183b905be 0x13f40b3817d0a46)) (q (w 0xf43a581a50af6 0xf43a585950eb6 0xf601e874b17d2 0x10fc248899f0659) (w 0x272c0ec833882fb 0x150c65d81590336 0x2dda0c7c179157a 0x5e401e823701ca))) (q (q (w 0x6740ec894a834b 0x2d5436d815700ea 0x55e2a48179034a 0xc543a5895b0e91) (w 0x37455e883b080e 0x5e42a48cb704ea 0xf437d8157059e 0x1b6c0558b02834b)) (q (w 0x9d41988b55034a 0xb3c0bc8549196e 0x55e01e86fb02ae 0x232a0d2c4811619) (w 0x1d520e0c1bf11e2 0x1d0c0ab872705a6 0xdc3ab85fd0eb2 0xbf42eb8c8482af)))))) (q (q (q (q (q (w 0x2c7433f86e300e6 0x5f43a6803d09fa 0x11e4193800f0a82 0x1d542a0817d0e9a) (w 0x3c02283270eb2 0x3bc05d417d8e92 0x55c030817c8177 0x10dc294863680c3)) (q (w 0x10dc1f982ba82fb 0x85401e84d3064e 0xb7a01ec15700c2 0x126c57b406189d6) (w 0x1d2401c85fd0eb2 0x55e01b875700c2 0x1d5c2fe8b590eb1 0x2a3a0fdc039006e))) (q (q (w 0x17f43ac874b0952 0x1d5c03087490072 0x55c3a64039806e 0x134c52341578072) (w 0x188424e421581de 0x1143ac81310e8a 0x8543a584a3094e 0x1d3403087490eb6)) (q (w 0x2a3c3a681570106 0x1163a680450eb2 0xac4041c32b09c9 0x124c66342bb8902) (w 0x293c52686ac8593 0x1d4423482b1024a 0x11425082c90eb2 0x1843a481570eb6)))) (q (q (q (w 0x1d240228af70df6 0x104c3a442c980c2 0xa12165c04500c2 0x37416b85b505de) (w 0xf43a784270842 0x2e6a142c0370eae 0x21fc1c2834b0166 0xc542228af70612)) (q (w 0x1d6c0308749050a 0x1d2c164804502ae 0x55c3ad84c70596 0x2bb462c4045808a) (w 0x1114212831507da 0xf7c1f5874b01ba 0x55e0308749008a 0xc2c1a583850cbd))) (q (q (w 0xfbc3aa81570db6 0xc5422284230942 0x17f43ac80dd084a 0x1141ef83eb0e96) (w 0x1843a480370eae 0x18c09280fc82af 0x26c20abc0dd02ae 0xa16007807504fe)) (q (w 0x1c402a827f10dd 0xdc37d82850db6 0x1d2402283ef007a 0x3162142c15700c2) (w 0x171c37d827f1352 0x2bb41428445006e 0x1141f683ef0db6 0x7ea164c0610e92))))) (q (q (q (q (w 0xb240bb82750586 0x1141f785c70db6 0x7ee030874902ae 0xb0c13a809904dd) (w 0x3c18583330446 0x171c222828503f6 0xfac2fe8759007a 0x1d5c0308749008a)) (q (w 0x1b6a04cc157006e 0x170c0bb815782be 0x1843a4804507de 0x170c075815682bf) (w 0x1843a4804507de 0xe45bb875a82af 0x1d3402285c702ae 0x1d6201cc15f0132))) (q (q (w 0x1141f585fd151e 0x2643a680610e92 0x1a5a0abc0370eae 0x1d6c16b893104fe) (w 0xf40ab84a10952 0xfac3a585c70b7e 0xdc0308749008a 0xde01c80990e9a)) (q (w 0x11f426f83770be9 0xf625089c88073 0xc0201bc0370e85 0x4ac15d402f805e) (w 0x16ac0e38006808b 0x2ec43d740078b4e 0x2661bd890480c3 0x55e25c84c31501)))) (q (q (q (w 0x29b20afc05f069d 0x83c48341fb81a2 0x243c8422390ae 0x9b40c787fe8013) (w 0xd741a7418f82f2 0xb2600e8036850b 0x1eaa165c6811329 0x28b216fc7bb05c6)) (q (w 0x13245b842e18546 0x7de05a81f685df 0x224217ec39909c9 0xc6e4b382b70902) (w 0x5ca195cc110f4d 0x8ac61841738876 0x17c02a834a865b 0x3c4074802080bf))) (q (q (w 0xce615b8c628663 0x10e21aec56512b1 0x10fc074899f096e 0xe16222830e86f7) (w 0xea63d882270f41 0x318c203c1cd0489 0x165c3d8441d856a 0x10ae25987ae8847)) (q (w 0x195445a8ca30aa5 0x1ee221807a88cf 0x1cbc238c8dd0f4d 0x2ffc4b7879c8923) (w 0x78e29f81e28937 0x223c45d83130bc5 0x124424ec53f09fa 0x215424d81e30042)))))))) (q (q (q (q (q (q (q (w 0x13f419d86250c52 0x135c59e86430a7e 0xdc62482ab0262 0x77c0e0449b803a) (w 0xc342c8801115ba 0x215400984fd093a 0x135c59e8643199e 0x126c20b801d0a7e)) (q (w 0xaac09884908937 0x124600e80371892 0xb612080b70059 0x25bc01082f715cd) (w 0x189442a849b0922 0x190c29f84fd0676 0x8217bc4d7167a 0x124627e896f093a))) (q (q (w 0x50c193830d0679 0x78c24882df17fe 0x189431482f70fd6 0x190c29f84fd0676) (w 0x2c0a0f1c4d7167a 0x234217bc5eb07ea 0xb3c0e081650156 0xc1456e858d0aea)) (q (w 0x149466782f7003e 0x8dc00e853f09fa 0xcf62bc8c2e85ef 0x14bc1db83b91135) (w 0x4410183350b36 0x13f419d80ab015e 0x78c22482370a7e 0x135c321895f1342)))) (q (q (q (w 0xd8419e4011803a 0x22417f81b3054e 0xcec00e80110b92 0x257c11b853f09fa) (w 0x22aa008c4d70c86 0xda41b282a7066a 0xe5c01082f70022 0x78c009853f09fa)) (q (w 0x18ca008c1e30886 0x10b4214826f0b9a 0x70447882cf0b8e 0x22629f84fd199e) (w 0x2ae3f58c490f4d 0x1cba057cc49006d 0x2ac16f80af11de 0x442248cab0886))) (q (q (w 0x4600e803703c6 0xda057c4431651 0x86c098801d1142 0x164401a80af0522) (w 0x13f4008853f061a 0x25c03185028383 0x25c65c86ea812f 0x6fc49d803b03a6)) (q (w 0x2b0c1db83b90a4e 0x3240728b170b36 0x4c27e82910f3a 0x8dc00e80370126) (w 0x70401082f700f6 0xe5c00880130676 0x2a201dc4fd0a7e 0xec13d8cab10ca))))) (q (q (q (q (w 0x2a8201dc0110a7e 0x22449d857303b6 0x4c29f84fd105e 0x784132866680f7) (w 0x1ec2218af30b2a 0x74049803b0f6e 0x4429f84fd0676 0x112442a816e8077)) (q (w 0x14fc27e801d0076 0xfcc58140118022 0x13f40538a69046e 0x1894321403b8a7e) (w 0xe5c22488450922 0xcec26b853f09fa 0x74049853f09fa 0xdc14b876080f7))) (q (q (w 0x74049807b003a 0x1ec221876280f7 0x199c314859a8113 0x16541938265086a) (w 0x22459e89bb014a 0x1ec3b184fd0676 0x1e7a008c0110a7e 0xd4057407b9822)) (q (w 0x7456e81df02ca 0x106a044c53f0b1a 0xcf204bc63f0882 0x14fc59040a5835e) (w 0x27ec3128812814f 0x142c617803b035e 0x2cf400e853f09fa 0x2a65b78bfa8077)))) (q (q (q (w 0xcf415381af1025 0xe2c054863f105a 0x110c59e86670076 0x13f404480ef014e) (w 0xee008801d0a7e 0x12442e48463023d 0x97c13083b70772 0x94c2cd828d15ce)) (q (w 0x2260d781b31026 0x26ec27e863f067a 0x29e59e801d0a7e 0x2a63d780930c85) (w 0x30ba053c38b014d 0x2a431f80a70112 0x14fc4dd8b3d09fa 0xb4c3b24089803a))) (q (q (w 0x18f43e487330f8a 0x2cf429f8089105e 0x204c31f80a48113 0xc3417c82f70152) (w 0x9944cc805d060a 0x4c00e84fd0112 0x2264dd8b3d0a7e 0x14fc27e8bb31155)) (q (w 0x2b740ef8165006a 0x1eba052c58d003a 0x2c2053c0930c7e 0xfd4581846501b2) (w 0xc3419182f9003e 0x97c0098309060a 0x14b4295818104ca 0x26ec05380a50112)))))) (q (q (q (q (q (w 0x7429f84fd167a 0x112c224807a8113 0x29600e80370112 0x294053c37d0f91) (w 0x1eba052c0110076 0x2143d740a98896 0x29404980a8815f 0x4400e803b0112)) (q (w 0x63c1cb844c8023 0x14fc008827b0026 0x2a54102401189fa 0xee06583dc803b) (w 0x96a044c4510575 0xb42049c23301a2 0xadc34340a58946 0xfac21e840c8153))) (q (q (w 0x293c2b382228163 0xd4206cc2170bf6 0x5be1a785310706 0xfa2057c0af0f3d) (w 0x5400d801f0286 0x275a0a1c4950926 0x18e412a418183ae 0x6ce3248ab4831f)) (q (w 0x7061ea83cf1439 0xf541e78aed004d 0x5600a8ac8804f 0x5ba0e9c2b10e7d) (w 0x1c3202dc05300b6 0x10650a80d30082 0x1d8a0b7c1d30e51 0x6c28341d78562)))) (q (q (q (w 0x2143b1401f803e 0x6c00a41db8ec2 0x78e2c187068037 0x1e72101c4430e61) (w 0x7a111c4490886 0x7a11bc48f092e 0x45c333425387aa 0x12fc05684b1089e)) (q (w 0x97e13e8036822f 0x173a08ac63f0229 0xfbc01342618c7e 0xfdc57b835304cb) (w 0x20b43a0427d8612 0x196439d428d8e66 0xaee1ed86e1054f 0x179c2478345081d))) (q (q (w 0x2144c8873e85a3 0xbfe51985aa85ef 0x1cfa0d4c36f0351 0x135440843238902) (w 0xcee4958036866b 0x14ca19ec4d5186d 0x30c494847b0d6e 0x99427843458e6e)) (q (w 0x9961fb844515ee 0x4c457e872b0089 0x13f460d434f877e 0x267427d43518aca) (w 0xd961f583891802 0xd940198b6d1095 0x189c4ce885f09f6 0xd9621d83eb085e))))) (q (q (q (q (w 0x11741b2840b1085 0xe9c21d83eb085e 0x5bc4df43658642 0xc4c27d436f8be2) (w 0xe0e2f8816e8627 0x1ca21c5c4170405 0xee639f872f0cee 0x274023802517dd)) (q (w 0x21d408780f901fe 0x11e4395816f0186 0xf2439481310e7e 0x96397873b0772) (w 0xc0c058846912b9 0xfac1c483830166 0xb0c1c8409d887a 0x2b94394830385ce))) (q (q (w 0xe0c098809d006e 0x9421e83eb0712 0xc0a012c7290e7e 0x1ca41c18ae50262) (w 0x3742f4409d806e 0x1664402885c8607 0x1dfc17382c30c6e 0xd84394801102de)) (q (w 0x12844b687290262 0xdc39f809d124e 0xe2601b8279004a 0xaac03bc48100ed) (w 0xe2639f83890e52 0x31c05c8b410849 0x245418183ff15fa 0xdc439487370262)))) (q (q (q (w 0x11e41f080110e6a 0x1cc41c4872f0e7e 0x1a7c39840b9804a 0x25721b8c0b30607) (w 0xdc405c43b98556 0x9601283890e5e 0x2e659884cb1095 0x212c26784390869)) (q (w 0x4c448186f705de 0xdbc3a042ef8e52 0x2cc012873f05de 0xfac05c89ea85df) (w 0xbbc397802501de 0xbbe49c80368173 0x2cc181809d0e5d 0x2e203bc38300ee))) (q (q (w 0x1de39f80770886 0x2dbc42584391455 0x30c481809d8dee 0x115c39780250716) (w 0xc0e268884a8173 0x39c189436f88ba 0x941b789eb1686 0x1dc05c8a9d0582)) (q (w 0x1de1198036804b 0x115c39d834f09c9 0x1cfc01287310646 0x249401b40b98e52) (w 0xb062c282fe8467 0xa5415182290059 0x43d1402d8bb2 0x7344ee42ff8fc2))))))) (q (q (q (q (q (q (w 0x49406088068627 0x67412881a08647 0x83c1448a82833b 0x43c5ad898105ce) (w 0xda087c2b1024a 0x96401b415582aa 0x95e12b80368343 0xda12cc279006d)) (q (w 0x97401b425b84b6 0x35611d80d484bb 0xda068c0d1006d 0x94401b40d381a6) (w 0x56e0ad803684a3 0xda13bc277006d 0x8ec15f422f845e 0x91e123803684f3))) (q (q (w 0xda124c249006d 0x58401b415d82ba 0x58e0b1803682c3 0x59213fc23b04fd) (w 0x93401b41658476 0xa2615e8036849b 0x245215ec90b006d 0x232401b42bf8476)) (q (w 0xdbe4528036869f 0xda1b8c8af006d 0x7f401b438993a6 0xe2e4e6803683fb) (w 0xda1e4ca39006d 0x2ba401b43918722 0xfa655f803687ab 0xda19bc337006d)))) (q (q (q (w 0x205401b43f59372 0x103645e80368817 0xda207caa7006d 0x8ec602441b8d7e) (w 0x10a65958036884b 0xda216c8e1006d 0x326401b444d996a 0x115e4a18036889f)) (q (w 0x3232231c23b0c31 0x67c01b44658476 0x124634d8036833f 0xda16cc2d9006d) (w 0x8b401b40a18142 0xfe01f8036845b 0xda0eec23b03b9 0x8ec5a54145828a))) (q (q (w 0x127639180368937 0x402251c617006d 0x224c01b41018476 0x24e04980368967) (w 0x17020fdc1fb006d 0x10401b423b8476 0xde0ce80368083 0xae01580291245)) (q (w 0x116a0cec4fd0b21 0x176430f87fb0746 0x33c4ab82448973 0x130e60882de819f) (w 0x1b4226ac14d0489 0x2f5226dc0eb01ca 0x16a463982811466 0x26dc4f78c6317e2))))) (q (q (q (q (w 0x17ba26fc5d906ea 0x98e27b80ad04c6 0x12c42c78b9f0ab9 0x18ec21f81168963) (w 0x12c408b44e389ee 0x4c17984f7087e 0x174c3f7885b0c76 0x1bc1ad8792822f)) (q (w 0x12c6169876e86b7 0x1fa4455854f0e7a 0xc2443f84e90b86 0xe1422281170be2) (w 0x13a646e873c822f 0x21fa129c3cf04a5 0x15c20d822d0b86 0x15e248834906a6))) (q (q (w 0x10c20881e50c35 0x12443c9816301a6 0x79609583cc8087 0xd2424d803305f1) (w 0x9f457083ef004e 0x9e1fb8af70612 0x7fa17cc2b712b9 0x104c3dd43cd882e)) (q (w 0x10463d583cf8f92 0x126e3b0841303fd 0x1c3c3d781730f3d 0x1dc2208c4110936) (w 0xb8a208c411079a 0x65c18342e3810a 0x171c13a826f0306 0xbec0e08015064e)))) (q (q (q (w 0x2ffc5b884350862 0x3bc21f8b330bde 0x1bfc0ed87650982 0xb1c20883f90ee2) (w 0x2fa200ac2c303d2 0x10fc627419783c2 0x12ea0e0c4c1064e 0x25743dd41e1897e)) (q (w 0xc242a585110c06 0x253c3ce82a908d2 0xaa411185cf0166 0x1e742a583090202) (w 0x3c01a83328203 0x44080823b0d72 0x1e74184854b0446 0x8ee53288568203))) (q (q (w 0xc1e2a7815d0a21 0xcce46e82991541 0x5bc27084a70111 0x17da044c7310e66) (w 0xf4450644118b66 0x12ee249842a8937 0x6a281cb0d0f8d 0xb7200dc3ef07da)) (q (w 0xb3c318405d80ba 0xfb6092876e85bb 0x24a283c06311ee 0x57410f8bb71212) (w 0x1fa439e8a0f00ea 0x42c33f421f87da 0x64a085c9e701fe 0x52c16487d30a72)))))) (q (q (q (q (q (w 0x144e3b7821b0126 0x144c28bc29911b9 0x1bcc039806f0f26 0xfb43b7821f0216) (w 0x42e28387e900c6 0x1dbc13a82c30251 0x14c02a86f3045e 0x3545db802100de)) (q (w 0x159451040538066 0x1e6a094c50f01ab 0x1bcc10e81290296 0xd0c3e9873d06b6) (w 0x22ac29a85410a9e 0x45c43f87f10b86 0xc24029830f012a 0xfdc12984450fd2))) (q (q (w 0x1242029c10b0f8e 0x111418480530a0e 0x184a029c10b0f8e 0x3440104095816a) (w 0x10a085c8430816 0xd2c24983af064a 0x14c18483f704a6 0x171c4d44043888a)) (q (w 0x12441a58af70082 0x11141fb82530086 0x10602983090026 0x5c007822f1351) (w 0xcfc11640178026 0x103c20a8be507de 0xc2400980170836 0x45e44f87ee802f)))) (q (q (q (w 0x1dbc10d85050a2a 0x17b2094c2bd0fd2 0x145c094421d817e 0x1fa41f6854f0e7a) (w 0x1452094c0410ede 0x22e43f789091162 0x1dbc3f4821b0a72 0xe1c456421f8f8e)) (q (w 0xc3e1848307033e 0x1cf410f82c90fa5 0x4a41a683bd061e 0x10402983ed0612) (w 0x242412b4017802e 0x1dbc10d83ed045e 0x26043f741298fd2 0x1e4c379849b046e))) (q (q (w 0x34c0688409025e 0x14c18481290166 0x86c00b80410f8e 0x42a020c7e90ede) (w 0x22b2085c43b10be 0x153c183819f071a 0xc2400b80410e7a 0x57c3c9401780a6)) (q (w 0x24c01b80d30812 0x15e45b281d904b6 0xd1c3c94037871a 0x96c04980d30812) (w 0xdc020c609134a 0x57418380670b8a 0xde02983090a9e 0x102402b83bd0a05))))) (q (q (q (q (w 0x4c0208b6504b6 0x10c23480530612 0x23f41a64041871a 0x2f8a049c32500af) (w 0x144c272806500d2 0x24c116809b15f6 0x15e442189a50f72 0x584128824d0a02)) (q (w 0x1fa418480130082 0x14c1f687dd0f22 0x10c3e38469002e 0x1061c680370e7a) (w 0x24e2e282471115 0xec41d98c130c89 0x11a44d2860d00ae 0x12c43f740578f8e))) (q (q (w 0x58412680570137 0x10428485110b7a 0x1fa418480130126 0x10c00b805307da) (w 0x1e4a020c0370e7a 0x15e1f784050936 0x24e19780b50195 0x1fa401b809b0e79)) (q (w 0xcf402b8136816b 0xb3c04685e505b2 0x26943e384a90fe2 0x210c3dc80b509c2) (w 0x58c0b084ff04a2 0x14c1f683090026 0x10c3e38469002e 0x86c08b40418082)))) (q (q (q (w 0x15e3f4873d0ede 0x1fa410d89090791 0xdc020873d0ede 0x126c379404187da) (w 0x344204812f0f26 0x269402080b301a6 0x14c1f6830900ae 0x10c3e380370e7a)) (q (w 0x1061f5810a806f 0x32c06f832f0439 0x9dc39e804381f2 0xfb43ee87910166) (w 0xdc1d387b9002e 0xcbc2f640578fd2 0x2fc08680df1906 0x23404a8b96811b))) (q (q (w 0x236086813b017e 0xfb43ee87910ede 0x1fa401b83a70f72 0x57403340958e7a) (w 0xc2402b8be5012a 0x15c404d4057806e 0xc94287873d0036 0x170c128854f0836)) (q (w 0x2bdc570827d0696 0x1f1c22283f704a6 0x4c00b803700ae 0x5e02987e90612) (w 0x1fa43b782a909d1 0xd4c2a7801707da 0x1f1c1fb8253088a 0x1fba00dc30900a6))))))))) (q (q (q (q (q (q (q (q (w 0xde00d80170636 0xf74065813b027d 0x25624087ee80af 0x15fc18b898d0841) (w 0xaa43b7409b894e 0x31407f8029048a 0xda05ac3ed002e 0xfb407c40cb9432)) (q (w 0x42e00b80c101ba 0x45e00b85b90edd 0x26c07f853900d9 0x3034270846f06be) (w 0x2cc09b808b017e 0x1b626b87dd0f22 0x9bc13f819500cd 0x2a245f285c716ee))) (q (q (w 0x9ba033c2d70612 0xecc40c818704fe 0x19c4d2848f075a 0x2e3c4a3811f00da) (w 0x1fa42f2893105ae 0x1f4c00d805307da 0x42c01b801708c6 0x192c32d864f1906)) (q (w 0x3843c880b501be 0x14e06587b9022e 0x195402982050fe1 0x1dbc08b80e101be) (w 0x2d41f687dd0f22 0x5c06587b90fd2 0xa1c32b810480a7 0xfb43ee87910472)))) (q (q (q (w 0x1f4c3f4801b016a 0x1ee401b801708c6 0x6e02984a10196 0x90a029cc830209) (w 0x1cfa033c189114e 0x1ca4095872b0112 0x9e41ea406d8e66 0x6bc0dc849701b6)) (q (w 0x1cf459b8607066a 0x17c404282910b46 0x22639882d70dee 0x135c39f848100d9) (w 0x1cf4008808880db 0x1cc42f880850b46 0x293c23482648113 0x16b409a82e71506))) (q (q (w 0x4941758217041e 0x1ca415886f70e6e 0x1cfc263873b0c2a 0xb8c2d1408b8f9e) (w 0x17e42ed80d8816b 0x1cdc394816f1302 0x11a439d873f0e56 0xe5400081350462)) (q (w 0x1ca2065c4130e62 0x104c39880b5054e 0x1b82065c0cb0dc2 0x272439a40d98ce6) (w 0x318c27783510942 0x172c04587410c82 0x1cec1c183110002 0x104c39880b50196))))) (q (q (q (q (w 0x1cc405a87290576 0x1b2045c4450826 0x22c3998001082e 0x71c533823a80db) (w 0x834175847d08da 0xaac4418acf0262 0x132c18140b58bb2 0x1141cc8a8e8197)) (q (w 0x12042fc85db09ca 0x1ca4098816f008b 0x17c404587330e56 0x1cc41b2887a8117) (w 0xe9c045873f00da 0x10ba036c06d0e62 0x217c065801f05a2 0xfac37b8a131562))) (q (q (w 0x22e036873d087a 0x22c01284130e65 0x5b2012c06d0e7a 0x187c5c584af058e) (w 0x1ca4395899518de 0x15f42ec80250e62 0x1b439e80110e6a 0x22e2f8816f0e76)) (q (w 0x13cc39d813501b1 0x1d04223863d0e52 0x32e036873d0116 0x1cec37086590e51) (w 0xf4c06c40db826a 0xc4406d84f50e76 0x22c3a0863d0196 0x1b439e84470e52)))) (q (q (q (w 0x32e12984ee8117 0xdf431f8493022a 0x1b439e84470116 0x1cf404480b88117) (w 0x22c399802500da 0xbbc34982048113 0x3742d882c30fea 0x11bc37e89950c46)) (q (w 0x1cec2be88df08fe 0x4439a872b0e6e 0x1ca409580250e62 0x25b406cc06d0e7a) (w 0x1ccc01280890e82 0x36439940258116 0x1d0401284a104c2 0x1cf4224854b105e))) (q (q (w 0x272439d408980da 0x9425080110e6a 0x1b439e80890e7e 0x1ccc01284c70e82) (w 0x1b439e80890172 0x2fcc0e5822e804b 0x16cc161805114e2 0x188c165816703e2)) (q (w 0x14dc2b18a5f132a 0x1b0a036c57d0e6e 0x16bc036873d0406 0x188c07782c3132a) (w 0x1cbc17187310afa 0x1445f94089804a 0x22e14d84e680a3 0x2264e480890e51)))))) (q (q (q (q (q (w 0x16f42888c330c21 0x2744618571060a 0x110c25980c901de 0x1cfc394806d0e7a) (w 0x1cbc4e482e30e62 0x1b60448535004a 0x226012849f0e5d 0x1ca2036c06d0e75)) (q (w 0x157414840898112 0x51a04ec0250dee 0x1cfc012872f02de 0x1b43a0809d01b3) (w 0x1cca036c0890e66 0x89c3984089893e 0x9439780110e7a 0x94044872e81b7))) (q (q (w 0xc141bd40898e52 0x6cc0c0834909f6 0x1bdc4cd843f04a6 0x37e193854109fa) (w 0x1b439a80db0112 0x22619385d680db 0x1cbc39981310689 0x212c1ca8729004a)) (q (w 0x37c2a084fd1186 0xafc16440898112 0x1ccc044873f08f2 0x226012872f01be) (w 0x6aa06dc0b304ad 0x2f3c2af40df8afa 0x1cba082c57d0582 0x1ca2085c025090e)))) (q (q (q (w 0x12841bc4115858e 0x2a54399843f0586 0x2d7414081150d06 0x1cac39b857d06ea) (w 0x234c2ec85f9039e 0x1cd4036810b0e76 0xc5406f410b8112 0x14542df843f085e)) (q (w 0x157a06fc73b0c22 0x187c0da86a5158a 0x84c16d83990cf6 0x15944ee85a71226) (w 0x128439b8c6f01be 0x15f414c85cb082e 0x1a9433c40df8e76 0x29d430f867b0b5e))) (q (q (w 0x28cc0f5855e822b 0x1b406f8728822f 0x42c39f80890e6a 0x1a9438081b081bf) (w 0x47e33d868508be 0x1ccc094c3c51529 0x47c1bc85a7087e 0xb0c3948c6f0ba2)) (q (w 0x12843958737022a 0x15f4012872f082e 0x642d68728823f 0x47c25587a50e66) (w 0xe6461d87a48033 0xff401783fe823f 0x2a5c21986a10b6a 0x1ca2017c57d09b2))))) (q (q (q (q (w 0xbc39989731102 0x15ac0e38831077a 0x47c20b872b0e6e 0x47e012872f0afa) (w 0x47e08f82130e51 0xbc22c80150c3d 0xe644ee83770cc6 0x47c00c8105022e)) (q (w 0x105c39587370afa 0x37c39d80250e5e 0x42c044873500da 0x99a00cc08907b2) (w 0x105c101806d0942 0x1b2017c0190e7a 0x1cf420b82030506 0x106454540df8032))) (q (q (w 0x2eca085c30d0a96 0x42c2868439006a 0x2b6c17d830d0a12 0xbc06f83f307e2) (w 0x6439e82030a96 0x105c03684a10dee 0x152c05c828c8033 0x1b425086f7031e)) (q (w 0x2784174402f8e82 0x16b439981331062 0xef42ff82530dc2 0x77401f40b98e76) (w 0xc8421c80d90ae2 0x1bdc05c830d0b86 0x16fc1f8802f0e7a 0x1cd400c87410e52)))) (q (q (q (w 0xfe03684a10112 0x18c03986c90dc1 0xfc21a834b01ba 0x1b4250830d0172) (w 0xfc42df87290e82 0x1cd400c802f0e7a 0x213417d402f8112 0x128437b83f3005e)) (q (w 0x30c588402f80da 0x1ca406c809d0e66 0x10c4012872f01ba 0x1d0403684a1005e) (w 0x11ec17e40198032 0xbe012872f068a 0x10fc39987290262 0x1cba00cc06d0032))) (q (q (w 0x1cc401fc02505ee 0x264417140198032 0xfcc074843680db 0x33415481a68113) (w 0x4c40178944813b 0x14ca017c0250e5e 0x1ca205cc40306e6 0x152c130402f805e)) (q (w 0x74c0db40d9887e 0x37e2f880250e5e 0x125424685ef1095 0x37c5cb873f01ba) (w 0x6423480c30e52 0xfc39880250e5e 0x32a00cc02f0e66 0x10fc25f863b05da))))))) (q (q (q (q (q (q (w 0xbe2468142804b 0x179446d84250c1d 0x37e0888466807f 0x2f7a074c1f904d9) (w 0x27241ba8c6f058e 0x176447a857d16ba 0x161c25783a08217 0x2fb400c411f8736)) (q (w 0x50e22680188267 0x18720afc4791235 0x2ac3b6416d8902 0x40e19381028157) (w 0x58426d82cd04dd 0x1c2c11782bd0466 0x86c4c1816184b2 0x620b7c7b703b6))) (q (q (w 0xda424c418182ba 0x152c432418786c2 0x174438984d48313 0x2d9c1df869305d2) (w 0x86c29c847708d6 0x656064857d0262 0xf1400ec01d09c1 0x88c0b781950b56)) (q (w 0x15f42a5898910fa 0x1de43d981890f7a 0x86c00887b10a72 0x1d8c09887b70032) (w 0xf14098801c8313 0x14e43bc87b30b56 0x15f43b180190436 0x7600887b10f6e)))) (q (q (q (w 0x1ec400c81950201 0x743d987790022 0xb7200ec7b70ec6 0x15942d4857b0ae6) (w 0x1ef42f286390666 0x4c40c48259003a 0x443d885390e16 0x643b187b70436)) (q (w 0x1d8c4aa87b6803b 0x265c0b741018032 0x743d7801904b2 0x4943b1401d8202) (w 0x40638c801d803a 0xe4417780e50041 0xe2c2a6850a82df 0xb340b7418984be))) (q (q (w 0x5bc01980e882df 0x5740c4824902e2 0x584302828906e2 0x74385825f0202) (w 0x1e7423d81a681d3 0x1ebc13d80c10c02 0xaa400e80e912f2 0x6200ec0e90ec6)) (q (w 0x14f400240e98346 0x57629d80048203 0x620b0c5370009 0x132c5fd416f8a9a) (w 0xb4421c418989a2 0x65619483eb16a2 0x301a0cfc3a30949 0xddc22f4015802a))))) (q (q (q (q (w 0x12602481928347 0xb9c19181ed0271 0x3fc07c82eb008e 0x2a020c9c0c10552) (w 0x1834307845d071a 0x1eec2f289f518d6 0xaf20d5c29903ae 0x13741c4884903be)) (q (w 0x7a0d8c63b09ee 0xe4a0dac4c9099e 0xb8c17f41b785c6 0x55e25f81568373) (w 0x19720c4c4c10311 0x14e434541c7888a 0x74e00982648397 0x113a0ebc5550ad9))) (q (q (w 0x4c36341d98c76 0x7ae2ab889c83bb 0x78a08bc1ef022d 0x176410641e38b0a) (w 0x47e18b811e83df 0x9a015c0c70055 0x55400c4027888a 0x5562a18018818f)) (q (w 0x620fcc54f0031 0x1c400c420384f6 0x56e0ad801880e3 0x62102c2770031) (w 0x5e400c417182e2 0x5660ac801882f3 0x6203ac0750031 0x66c00c417782ee)))) (q (q (q (w 0x660cc80188337 0x5920c1c1850305 0x61413f4165830a 0x14340ef8164830b) (w 0x52c4e141658a12 0x77e20e892c8333 0x20a06fc13b01bd 0x20e272839908a2)) (q (w 0x31407d80290485 0xaa40bf81928053 0x64e092817f8182 0x1eaa106c7950fc2) (w 0x34523809f1282 0x3fc07c804700d2 0x105c3ca80c1024e 0x1f74061810e8427))) (q (q (w 0x6f43298654843b 0x13641608856843f 0x88e2ec847d0956 0x1e7210ec4870439) (w 0x1f40c1422d8982 0x8c65f2850e80fb 0x12e025804f01f5 0x13e402818304d9)) (q (w 0xa1207dc8dd0f89 0x1d9211dc155064e 0x91e15b87c5172a 0x9260b782030ba9) (w 0x20845894247848e 0x9463218b12849b 0x139a12bc1810819 0x53c1af425f8546)))))) (q (q (q (q (q (w 0x53e38385671852 0x21f2132c38103ad 0x2be20b80af02de 0x66e13681d50335) (w 0x2ba133c4490491 0x12a411c40af8406 0x1f6040807c8473 0x20610c84c5003d)) (q (w 0x13d4279848b04a5 0x5642854219888a 0x31c15e41598ae6 0x134c16b894684ef) (w 0x5dc07884a284f3 0xa2413b40f1840a 0x15643b04277840a 0x9f61c4814284f7))) (q (q (w 0x2ee26982d70175 0x9f6102801304f9 0x2a1a13fc20507d1 0xd7420142838602) (w 0x11e4064891102be 0xa1618c851882bf 0x9ba144c5c704b5 0x25c40f0428d8ac2)) (q (w 0x78631d80ad09ee 0x2362148c6470175 0xac023800d07ca 0x48414dc7f701fe) (w 0x3bc32385e504f2 0x105c2e580c90176 0x4840bf42a795fe 0x3bc32385e504f2)))) (q (q (q (w 0x172c15387650176 0xa9e57f8417025a 0xd6423480c906d9 0x542012c0ad004a) (w 0x120c0e6830118aa 0x23e4067824510e6 0x73606482ab11c6 0xaee1538025041a)) (q (w 0xa9c15d8025052d 0x4c43ba817e804b 0x943b0879f0f46 0x97c0eb88f8852f) (w 0x31741428706854f 0x4e423a84890b6e 0x28c4b3825f11f2 0xbac0f682170182))) (q (q (w 0x84011812505ce 0x1dd43d1884d17fe 0x7843d58537087e 0xa5c3d3843f097e) (w 0xaa401287610f42 0x1eba011c0250ec2 0x7343e440258e2e 0x8c09cc7170856)) (q (w 0x7343e782de83c3 0x7360e682de83db 0x78601181ed03c1 0x8c0f081db0985) (w 0x1dd43d1817e8047 0x9041258a8282ff 0x4940bf41e184be 0x8e011817f8ec2))))) (q (q (q (q (w 0x9b419d817106e1 0x9dc3c184dd0662 0x9fa0f6c22f040a 0x2cc29942178046) (w 0x2bd414c80c704ba 0x3e41b880da818f 0x1e0c13680dd02e2 0x814117827709ba)) (q (w 0x1284063808281b7 0x11e433b8951077e 0x289c06d82df0c8e 0x172c1178205024a) (w 0x1de43d9870b0046 0x85c002827b0f5e 0x20c00287b68107 0x16645424083842e))) (q (q (w 0x12fc0fc84570782 0x81413681710026 0x75407440c7845e 0x4c0fc8143018e) (w 0x840ad8075040a 0x10fc25f80f117fe 0x3172063c0230106 0x3d451786a90132)) (q (w 0x121c20185b107c6 0x1d743b380c3134e 0x3c631d827c81b7 0x9ec07884eb05bd) (w 0x20e0118083018e 0x11ec0f6810f0969 0x1e43df87cd0186 0x8c30a85370026)))) (q (q (q (w 0xe6405c40c78106 0x30c23d849f09ca 0x1e43e287d90262 0x81c03180e88173) (w 0xa6405982eb01fe 0x8140c0814304ae 0x20c06380b881d3 0x20c27584b48173)) (q (w 0x20c03c80b909c6 0xea429b87b680f3 0x1e60418079044e 0x3b44f48289086d) (w 0x75400c40838652 0x7e4074401984d6 0x1e43b08023024a 0x1efc0b087ae8047))) (q (q (w 0x2e660887c880f3 0x1652063c127017d 0x4e4074c02302f2 0x76c0af877081db) (w 0x55407480ed0eca 0x16c17d40e98046 0x40c4e781b307e6 0x16e21f899b064e)) (q (w 0xbc461815704a9 0x13f458e81cd0c76 0x8c0aa805b044e 0x55402d87b70026) (w 0x3a411380130046 0x554074805b0b16 0x3a601180130b96 0x8a076c3df18bd)))))))) (q (q (q (q (q (q (w 0x3a607480f18592 0x1d8401181790099 0x304a011c0f101d2 0x1360d782d51916) (w 0x9bc31b808704d1 0x3bc269804d04e6 0x4c2e5818505ae 0x94026c5e50046)) (q (w 0x172c1484025810a 0x1ec43778a82810f 0x3a629e81010bc2 0x3a43e8815d0f6d) (w 0x5342ad85af0bba 0x11e41558c9b0bf2 0x8c30a808705be 0x2ec03c40e9804a))) (q (q (w 0x9432380e90f8a 0x1343b140258b96 0x2ffa026c025010a 0x1bc01080890682) (w 0x3bc109406f80e6 0x19a403e805880e7 0x3bc13c83b5023a 0x8c608807280b3)) (q (w 0x134261804d09a6 0x1340128764809b 0x13616b8058804b 0x18dc13a82010305) (w 0x12fc5f0405980ba 0x135c30a8887041a 0x20aa02ecc11004a 0x18ec4fa82c30552)))) (q (q (q (w 0x943e784c280e7 0x171c0be402580ba 0x3bc16b8a9f1066 0x17626985e5030a) (w 0x942e587170ee2 0x3b409e40798046 0x9403c84d3064e 0x942e5805c80f3)) (q (w 0x17603c80b90046 0x16e009854100b5 0x1d8a02ec05d004a 0x40402e87af0e2e) (w 0x15c45c040798046 0xbc080807302ae 0x21a401181010ec6 0x17403c80250986))) (q (q (w 0x9411387b6804b 0x7a422f402580ba 0x159430881870b32 0xb0c31b857b0b52) (w 0x13341748299053a 0x86c09580bf11ba 0xbe2f280230a7a 0x11a402ec6530019)) (q (w 0x15ec2d485650c22 0xa6416180650c6e 0x43446e82e901fe 0x1df409280c3172e) (w 0x14f410d8417005e 0xbe26985e50046 0x198c2b78ac71405 0x20c42d483bf039e))))) (q (q (q (q (w 0x15ec528863480e7 0x294c51382c300e6 0x191c09888bf189a 0xbc3e487d50f2a) (w 0x14f430a85cb0436 0x1da4326402f8046 0xbe0178765005e 0xbe01780250591)) (q (w 0xbe01785f1010d 0xbc25f804d0045 0x16202dc02f00b6 0x1e64ec89cf0b7e) (w 0x98c0d8407d897e 0x2e5c06e807c810f 0xba416180c3045e 0x21c3b8407d8436))) (q (q (w 0x10fc090801300fa 0x8c012802f00b6 0x2a0c2c0837880fb 0xa7c15789f10586) (w 0x14f410d88dd05d2 0x36c2f88417025a 0x48425f861500fa 0xbc29e843f00b6)) (q (w 0xbe01781c10046 0xf940238ba909c9 0x2c2407f847b1252 0x1f1452980c31282) (w 0xbc3b681250046 0x311c1e380ac80b7 0xb2406184eb0fd6 0x1db4017802500b6)))) (q (q (q (w 0x11ec2a2402f805e 0x49451380610f4a 0x4043d787b30436 0x1d8a02dc0230a7a) (w 0x8c017805b0202 0x54c10f867080b7 0x6440c685f300ca 0x2a0c0fa81f10b52)) (q (w 0x186140821b055e 0x18416f863b0355 0x237417482c314a6 0x1ecc3bc853d0c2a) (w 0x4043b181250436 0xbc02d80250046 0x14ec16487d080b7 0xbc02d87b7000a))) (q (q (w 0x2372002c023004a 0x143d3879f0256 0x20a012c2a90046 0x7c40c1818d0296) (w 0x2a6c541814903d2 0xa6414082c9099a 0x8bc09288dd05d2 0x14f43d18615004a)) (q (w 0x1401187a70436 0xa3a012c0050ec2 0x8c3d380250f9e 0x960028761000a) (w 0x1e743d187750119 0x1e9c0118131004a 0x143b080050f3e 0x260400287ab0f9e)))))) (q (q (q (q (q (w 0x1d82012c0050ec2 0x8c3d380250436 0xabc5ca4005800a 0x9618084008047) (w 0x19c4017c47b043d 0x18629d89f080b7 0x17e42fb848303ad 0x4ac158804480fb)) (q (w 0x20e10a8004808b 0x1eb2043c20d0ee1 0x80c4d5408d88f6 0x2acc00f40ad82de) (w 0x28c205cc0130872 0x2d445838a17032a 0x1ea400983eb0876 0x119205fc46908f6))) (q (q (w 0x18e40da803f0aee 0x4440d818f08aa 0x2b405f403f8026 0x36e0aa850a817f) (w 0x2c204ac0bf0129 0x2c623480130352 0x25605f809502da 0x9ba05ccaa90171)) (q (w 0x4c16681bf046a 0x3a623d87a8817f 0x20743d340ed8036 0x11ec07680950162) (w 0x3b665784ee812b 0x3b2026c4d30099 0x105c3d389c5045a 0x18fc01f87ad0022)))) (q (q (q (w 0x11041308535074e 0xe9c3cf8bf70406 0xaac238403f814e 0x1e7c2208249024a) (w 0x3ea01fc3a7007e 0x5c405f40ed8552 0x2fe5fe827302b2 0x3b410180ef0235)) (q (w 0x3b606481250552 0x18fc22084c10195 0x11a404bc0a7012e 0x11a401f848701da) (w 0x10fc3e3403f812a 0x13c41fd8a228197 0xaa407784b71782 0x11a404a87c70982))) (q (q (w 0x254065803f0fd2 0x11ec3b0403f807e 0x4bc37240958eca 0xfc05880948197) (w 0x1f1c074801b012b 0xfc3b74095812a 0x3a624387a88163 0x1d8204bc4d7012d)) (q (w 0x3b623483a7090e 0xd4c01a897d0a21 0xef42d54035861a 0xd6220854b006a) (w 0x2c401f80ed012d 0x246201fc469012a 0x1ea204ac2a3056a 0xaa4060801b034e))))) (q (q (q (q (w 0x12dc00f4097807e 0xdc2058c43f0bde 0x4c21c40ed8026 0x3d6009833681e3) (w 0x5ca07dc01303b1 0x4c01341038026 0x43e00983a4804f 0x6208dc0130329)) (q (w 0x4c11d40198026 0x4e009819a823b 0x118204bc0970edd 0x8dc0ee80f10756) (w 0x284c18483a7137a 0x25a078c44307d6 0x3c43b840ad815a 0x2e4010412b8a96))) (q (q (w 0x12844268bff00de 0x3bc5b7812709c2 0x1be2a584430196 0x4ac03780c90ec1) (w 0x135c221825080df 0x932037c06f0be2 0x1d9a05cc06f0886 0xf6c46640cb8022)) (q (w 0x110c18680350526 0x10c201ac54b0a72 0xc140b285c3007a 0x1d9401a83310162) (w 0x1db42be84430a96 0x1bc05c87730196 0xd60568097007e 0x152c078809d0f4d)))) (q (q (q (w 0x135c2218b130c86 0x25c056803f0566 0xacc056403d806a 0xee4053406f806a) (w 0x1e9c06687c501b2 0xfc03787c50826 0xd601e8097006a 0x1d8201ec2ab1729)) (q (w 0x2c4c41382151822 0xacc055403f8886 0x110c5898639042a 0x174c4bf406f807e) (w 0x1bc01f84431626 0xd604b80ad006a 0x6e3f7801b05e5 0x17c401b403f806a))) (q (w 0x160c25789b6806f 0x1fec1b3892c80df 0xdc01f4097895a 0xd400d80e9006f) (w 0xdc3d483e111ae 0xdc0350f72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(2,17114497145),(3,18777576767993061740090821619862536208),(4,16644776003),(6,3173137230899041058820),(8,2040039),(9,70124671235668553455927336),(10,38387970114800438842490927),(11,136353737015348),(12,57733181584610906826932264),(13,16643981365),(14,139104932773974),(15,14631420108),(16,9798992004),(17,563012080190726185),(18,11953873010817193115652),(19,1044958823373774901),(20,29140413759493),(21,46732801024005),(22,314474553079610977659002355718),(23,14942299595602265161732),(26,14429388853),(28,563017030140936269),(29,2535581006945450578922960612229140),(30,563012080190791721),(32,14430150708),(33,279806488991775929554201477140),(34,68725986836545),(36,88859885123836129285840932),(37,4764893191),(38,1148544363246387241),(39,623991300045073529232923082793),(40,32039153918680209994088487),(41,2292174757820886763914386504605700),(43,2535581006945450578922961417609248),(44,5172633488472244526774694624542761),(45,10810228923091325599748),(46,227806962269875427860451213316),(47,972891881876021383),(48,76170812682988828035096617),(51,17614360195763416514307347751828004868),(54,712789),(55,572025879736803407),(56,9195020328),(57,11327987038224917561610492190658365418733796982788),(58,9195003944),(59,12013690932),(60,42373807876993154364377911765996060713),(61,1008922873152929845),(62,309521886191296826383117172780),(63,539804728798110070748749037703),(64,77379554494590914934702240),(65,17114521721),(66,16979255381),(67,16912449589),(68,122060220711059),(69,35738087759892),(70,1144030862041161821),(71,47833118318632),(72,2576128489248662484062457617760260),(73,15091224629179664637984),(74,14610384314609596538926),(75,314474552821469166011654029356),(76,68727664648261),(77,4169432591650964299855),(80,1062973770631782452),(81,8389361717),(82,53332421566486),(83,138555176222816),(84,68726725287989),(87,9335174020755993845800),(88,123709488201878),(90,38388006936217794929762357),(93,17181958359),(94,50583239565331),(95,9335097440876536971304),(99,7584096333),(103,46733271146501),(104,117107988783156),(105,117107988668468),(106,8744328710220323094569),(109,1062976520820391976),(111,2576128489248662484058609327276050),(118,139100905914420),(122,1049460773398159412),(125,140204712927284),(128,544997683157966889),(129,16980304085),(130,4685981958661636489263),(131,1819512527936528430),(133,2576175538829649071197918239146049),(134,2751725573),(135,118210855846020),(136,29139809861637),(137,414377898989133856),(138,21103725760616665366321801553984733228),(139,572014334193311791),(140,110621398517234025747955790),(141,9335052419175995318471),(142,8523368657785120161832),(143,572025879065714767),(148,1002769819385372382696137433154),(150,876630),(153,15973802024),(157,47831507533831),(158,122060220809414),(159,1842008535035191302),(160,27381252195),(161,12616892456),(162,1139508573870653492),(163,8389304380),(164,140202162405542),(167,1393950400650893811371717242802259910490996742),(168,1315075283132653572),(169,1315079681447600132),(170,15638257704),(176,544997684231725141),(177,11074052148),(178,8560307171478016008233),(183,16712015912),(184,11745419304),(186,16912310364),(187,11208286248),(189,3557064723),(191,14227767349),(192,11073388584),(193,1035923583015108649),(196,122609976574048),(197,15503892644),(201,58278545989685),(203,139653480636622),(204,124257968168997),(206,15503491205),(207,33854018585813373099032620),(208,828760198978109492),(209,4575283467173465800748),(210,8389402704),(214,123154966773793),(219,68177841807427),(220,68177841971287),(221,88253540411943916274876420),(222,1824004582758588422),(225,29140346839060),(227,1153045213960839328),(229,508963389318750249),(232,2576175538527417607266719249186876),(233,1013431976714739872),(239,2576175536712479175697799565393940),(240,20937876497287605657161592192580812820),(241,314474553079813667132507963450),(242,314468810091766577252987797545),(243,572010484829118496),(245,277332120254960645426268094510),(247,572025876515356719),(249,69827377356839),(251,2150175607069896720337864400879620),(252,1908776),(253,9298118361792853803060),(254,101166815035444),(255,1139528361589768256),(257,16711622696),(258,12415565864),(268,1153045214564884640),(270,74958049958629515341766721),(271,14942277077604128309252),(273,1416267480067650672120021707233110163949305900),(274,97318457409577),(275,8120885333),(279,1466420),(280,8707854111820072910996),(281,136901815214132),(284,572013784035155975),(287,562979093835259945),(291,9187487473779532890165),(292,16711876648),(295,468430991934496847),(297,15101280465),(299,101165002293288),(300,16711622708),(301,846774597487591476),(303,68723436593172),(306,4132561616001506328620),(307,16711852072),(317,963886876610854976),(321,11954053159750694699012),(323,6308945939),(325,16980582625),(326,6789203542326521593888),(330,563017031214342189),(333,29319624348477691296743444),(339,309518862548492140661449261076),(342,69825968529475),(352,4686022496006152257583),(356,1892404),(361,68727060570153),(368,68725651234869),(369,8322211925),(370,4685981960860726591535),(380,68725651185684),(393,38387859393793699971702821),(397,8389402677),(398,1468220762757849094),(399,1468229558850871302),(405,116556622069813),(406,549493036447866899),(408,14429642884),(412,69827377856565),(423,101165137297460),(426,178126185865220),(431,15053020595190753755202),(433,8560226107788530851973),(435,69827377741871),(437,4686036006805034360880),(439,140754200363060),(442,4612235519711716900941),(447,3136315798696392441860),(450,123709353992340),(455,1153060609606516909),(456,136901949448244),(459,127558852821127),(462,69827377619015),(463,66527634661417),(477,4464607518428148318249),(485,69825095983126),(486,1139477232017375296),(487,1135024212408008790),(506,76473265944736015861325876),(507,15101288661),(515,490925348289355796),(520,68726724984883),(521,15101255893),(526,572025875709927444),(529,1139537163924217958),(532,9297906693159586332724),(534,747680009971826740),(553,2576145826152753951302651254153257),(557,262472306053458114634320543810),(559,4575283464424686731308),(561,139103723774005),(584,972894630654926900),(590,959367887646138420),(601,136904768684084),(602,1135033558257049705),(604,2576175536713659888931101622157374),(605,9335047914476721348704),(606,562985690569449504),(614,35737148137504),(622,17114325164),(623,314474553079809162984198832194),(629,8389304385),(635,1148557008301646014),(656,3837197513300155637798),(675,8389042212),(687,554003234286264358),(716,131407076245678),(717,139654017433774),(733,468430990793498671),(744,14905541226988472623148),(773,76170886942909064915099844),(781,129756533653668),(790,572025878663061551),(791,32038674249289998237212676),(807,1787965337157812228),(810,1823994134176776196),(816,38387453524891683795820582),(818,3350807),(822,3219749),(823,3252517),(826,3252519),(829,1769972931565568044),(830,1787960941393371154),(833,1819512527466643500),(834,1842030525603495980),(848,3252549),(849,3318085),(851,3252551),(852,68727060791341),(856,14610298737421724516418),(861,88255421988844984502124548),(887,468430992672546863),(898,65289853454961072554352700),(899,309519165997544756919495245870),(924,68726724976693),(937,47831507435527),(943,2150098844208105591415721020260358),(963,3837242549296160636935),(978,508963938873499696),(1011,3837206520499544596516),(1021,69827377741886),(1024,46733271195701),(1042,119305065365568),(1043,1157565308677881920),(1048,4464621033075656753200),(1050,140200082030742),(1055,828760198038405184),(1057,14430150804),(1062,122060287959175),(1067,262470492037476332793191841836),(1074,1148557009912398008),(1078,69825498669118),(1086,136904768659640),(1087,118761551708308),(1089,69827377725500),(1114,571992889958408224),(1120,727940178934488086356751859717),(1127,3911115110478942609412),(1129,69827377856604),(1134,508942496047636512),(1141,17181909205),(1146,563017031214440493),(1148,563009331411722260),(1151,55615273684231603673088087),(1156,103908211294240),(1160,50583239565348),(1164,1783483730447679532),(1168,1157565308677881968),(1171,8389402718),(1174,3910998008641085620268),(1176,140204511707358),(1194,508942495577874464),(1201,116011832107030),(1203,8389042226),(1211,8560262142083107954821),(1216,8389140528),(1218,4169459613796068098093),(1221,16711950520),(1225,68725181661204),(1226,572024230469492830),(1231,118761685827731),(1238,314470321470415540720478142508),(1241,138548599619708),(1243,69827377872990),(1246,1139531116745236676),(1250,1035944471051493460),(1252,572025879736934494),(1265,79169199677481),(1268,14228299911),(1271,69827377872958),(1296,4685981960860659482665),(1298,572019282063188035),(1299,508960089911697440),(1303,8389361723),(1305,69827176046639),(1311,262472305868950137102397882384),(1319,68725651284027),(1321,46731995906053),(1324,96114288681857373589422126),(1331,572025876515348512),(1336,118210252128422),(1342,14905446628855839596585),(1345,4649056922773817245740),(1350,468430988847120391),(1355,119688342092277903713206338),(1381,468430992672694351),(1383,563017030878896181),(1384,101166210342935),(1386,382843355815747604),(1392,123709823819924),(1401,16711868600),(1403,123709823819986),(1407,5704802357),(1410,69827377520690),(1413,69827377668161),(1415,3557031958),(1417,17181909208),(1423,69825498636355),(1430,129757943079076),(1434,14227628085),(1436,123153825849411),(1448,139102651064525),(1452,8389140542),(1454,572025879736934462),(1459,4169459613797343305769),(1477,572019281995980887),(1493,572025879535558743),(1503,1148538315932745878),(1505,124809602973792),(1519,2576128491667288936085707345477676),(1524,15973802199),(1535,122060287959187),(1539,572024230469156911),(1543,495453140528324615),(1544,8389304373),(1548,8389484597),(1551,572025878663061566),(1554,9371954865036054929461),(1556,68723436593188),(1568,29140078370836),(1569,562985691710398512),(1572,563003285440045109),(1573,2576128492272046993798198600974340),(1574,53330676531248),(1579,4362584112),(1581,46733808074805),(1584,508960088569397289),(1585,69827377856572),(1586,161083554308100),(1587,572024229798355023),(1591,69826370871355),(1603,3837206520499544596488),(1604,468400752277356551),(1624,307042076292137574543114387500),(1630,168798831569560898580178606325694585995305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x315a01bc4fd01b5 0xb0c05f403f8436 0x2ae01a8762813b 0x312446e82670f39) (w 0x6c01a801d0f76 0x1eec09382b70156 0x6c01a87b7003a 0x3e40888052803b)) (q (w 0x99c3b040538182 0x1da42548052815b 0x1db405687730eba 0x272029c01b05c6) (w 0x12a407c862301ba 0x99c3d687ab138a 0xb8c008816f0406 0x1fb2008c0c10036))) (q (q (w 0x25543c687d903ca 0x4602982a90022 0xb8c41288271625 0x1eaa029c0110036) (w 0x5bc101826710ca 0x248447587a6813b 0x274029895505c6 0x49c00d82e30022)) (q (w 0x2ba008c31b003a 0x1d9415480a711ba 0x7600d80350f5e 0x30443cf8449048d) (w 0x1f143b28125003a 0x1d82008c01b0022 0x32f4510401d80da 0xd610d857d1716)))) (q (q (q (w 0x6c26b828b014d 0x112c12440538022 0x11a417c409d8036 0x29e060854b004e) (w 0x7405540ad8036 0x760298011015a 0x7204ec09d0021 0x7604e8053007a)) (q (w 0x14c00e80a70655 0x7a008c0110036 0x1c4010401b87a2 0x3cc213401d80ea) (w 0x14e61287ac807b 0x17642418bdf1329 0x1d60f7875e80e3 0x316a04ec1c51309))) (q (q (w 0x301a053c0c115aa 0x1f52055c20b190e 0x1e9422d40ad8846 0x78c49689b71466) (w 0x97c2b384750972 0x176406083390146 0x70c1898244815f 0x18bc12240b98022)) (q (w 0x14428d40bf9002 0x27405c40518a32 0x168402840b98afa 0x16dc0f08c43041e) (w 0x193a028c2410ad2 0x24b2065c6751182 0x97c5ae841d0b76 0xdc0478766819b))))) (q (q (q (q (w 0x16cc0a585f70aca 0xde15b8241048a 0x1ec206cc4110481 0x1eea06dc7d70106) (w 0x462074c7f30106 0x642078c6cf152e 0x4662ec8a3303e6 0x4ae2ab8bab0f81)) (q (w 0x4be3b980830ec5 0x4e63d780830f95 0x5363bc80830f31 0x55e15a840701b1) (w 0xf0c42b85df14b1 0x117c2d385a90442 0x56633d86950d12 0x902071c0e30051))) (q (q (w 0x3fa0adc2290542 0x38a0aec0f9008e 0x20c3f640038006 0x104c3d340e38f6e) (w 0x7408e877482bf 0x1de4193899f15fe 0x442e587810012 0x304093829a8013)) (q (w 0x10042428c64823b 0x5ec04f80bd02a2 0x3fc023802b001a 0x1d9a023c0c901f2) (w 0x105c09687810326 0x6e1eb801a82db 0x8418683630339 0xe5c1d683b70112)))) (q (q (q (w 0x13f45f48541032e 0x20e19380110106 0x2c20b7c77d0325 0x4b40c940b181de) (w 0x5e659a819282e7 0x1d8a041c08302d9 0x20c00880ad08c6 0x118c3d987790326)) (q (w 0x20e0088083015a 0x1dc2013c541004d 0xa1c06f416d8106 0x5b206fc4a90262) (w 0x20c3f087950326 0x2cd408e87608107 0x7fa08ec7630206 0x4408e841705c6))) (q (q (w 0x5b60dc812c823b 0x4740b6810302f1 0x1de40c9417d8022 0x4740bc80110002) (w 0x476008816d02fa 0x64a0bcc1b90f65 0x6b4587417d82da 0xc2c1a589bd0036)) (q (w 0x374073801d0042 0x62408d884d086a 0x6e2098b510876 0x5ec12081c9008d) (w 0x574587800d0456 0x3606480ff0056 0x33c01881091221 0x5641b98006803b)))))) (q (q (q (q (q (w 0x1e064857d0172 0x16bc2ef8acb1961 0x45c00a810505ca 0x4406480b9000e) (w 0x3405381230eda 0x1d84064815b082e 0x14dc3b640078036 0x105c09680070022)) (q (w 0x1d8c11383cc800f 0x1c57f8760801b 0x1e008800d0036 0x26b446786610a3d) (w 0x2f42008473090a 0x162428d401b813e 0xdfc32a85b50d06 0x57408880670036))) (q (q (w 0x56c6208b0f01fe 0x6e008853b0192 0x24b435183550229 0x157c00a402b8d06) (w 0x742be802b02d2 0x105c00d80a70eda 0x3240ad8c4102da 0x14ec00681030ec2)) (q (w 0x4bc3ae8011000e 0x5f4008800d082e 0x1e0418011023a 0x363bc84130ee9) (w 0x440db8aff0efa 0x202003c11d000e 0x562228219038e 0x234a003c007010d)))) (q (q (q (w 0x1fec43681e30446 0x97c0ef401b93de 0xe7401e81e6803b 0x143d6402b8952) (w 0xf618d80068063 0x52c2b281f91659 0x2542368882808f 0x31409f864f06be)) (q (w 0xa1c3fd8039003a 0x4ac31684a9016a 0x176411c8b1f18ce 0x104c3d0406789ae) (w 0x166c09987bf0f62 0x7422d81e9072a 0x159c23a89ef136e 0x2bc63188830b3a))) (q (q (w 0x18540048c11056e 0x1c008812f02ae 0x26060876d007a 0x19b4332800302a1) (w 0x16dc35286ab0486 0xe7402586ef063a 0x2d740ab80cd003a 0x4409780110a6e)) (q (w 0x2400380c10eda 0x151c02380d88007 0x74a004c031056e 0x30401b404788d2) (w 0x6ea01bc003000e 0x1bbc20f85b70052 0x19bc09f8685019a 0x303c358835f005a))))) (q (q (q (q (w 0x272414a82ad06ea 0x14dc5ae8b8b0afa 0x1db4008811f0bb2 0x440b080088053) (w 0xdc060876d0052 0xe3b480070006 0xf2c21080e1063d 0x261ab84ad07ce)) (q (w 0xaac47c808b00a1 0xa600885371832 0xaac441846915c1 0x23c001402d8166) (w 0x4b40f780be806f 0x12e15580cf02ae 0x12c028c00d02e5 0x1c00180c1006e))) (q (q (w 0x12c3e0816e8097 0x182a025c003007a 0x55427e80270612 0xf409c80070be2) (w 0x9e01b80110096 0x1edc013802901b5 0x104c06080070006 0x12c008803d0272)) (q (w 0x30443d64003806e 0x1c0088003000a 0x48400a40038096 0x1edc320821b05d6) (w 0x18542f885cb0556 0x2ba013c4130022 0xa63b6853d02ae 0x3426b80110182)))) (q (q (q (w 0xc01387b307f2 0x142013c413000e 0x1e8c01440379822 0xdc26b8011001a) (w 0xc0138c110182 0xc6c0b7400d800e 0xa63b68027825a 0xc6c096877d015d)) (q (w 0x440ab80290a7a 0x24b400d4037804e 0x52c2b282308037 0xb84614873908d2) (w 0x26dc1ba8c4a807b 0x6c08c858500ca 0x1de43d78309007a 0x4414a853d025a))) (q (q (w 0x2dc01488430bb2 0x9c01b80b3018a 0x1c001831b00f6 0xaac03a400d801a) (w 0xb40ab82a6804f 0x220c56781ef0702 0xa62ec876d0556 0xcb432a80690195)) (q (w 0x1a1448c8b5d0282 0x97c29e801d0d06 0x176414a8753004e 0xdd451f40378022) (w 0x161416084af00d6 0x25c01b83670156 0x14f43a9825f004e 0xde2ec8011052a))))))) (q (q (q (q (q (q (w 0x8f410587e7180d 0xe5444188d30e0e 0xf400f8469012e 0xb418483f715c2) (w 0xa5401b80b3070a 0x442ec80290a7a 0x25dc0b2401f89ae 0x1e040c584fd0a82)) (q (w 0x1e34129853d144a 0x1114008830907ee 0x9a00fcc19003e 0x5fa013c75302ae) (w 0xda014c011044e 0x7c014402d8182 0x7e0038003001a 0x9e09580270ed9))) (q (q (w 0x3c40f586a70011 0x12a4033802b0072 0x1f142ec862d1756 0xb2004c12b004e) (w 0x9e59c80090256 0x109c0a785a10f0d 0x3cc07b8739014a 0x307c00e801b050e)) (q (w 0x18b45d584a901be 0x14f4095802700ae 0x2403785d9052a 0x3400f80111672) (w 0x38c004c003000e 0xb4c097400d8022 0x440068009000e 0x16cc14a400d8006)))) (q (q (q (w 0x64c3b6401b847e 0x2bda00ec7d90f1a 0x52c23485650c36 0x3042a380a301b2) (w 0x4411380310612 0x240068007056e 0x9140cc80d8803f 0x155405487c0804f)) (q (w 0x4400280528053 0x16dc0e58bc28023 0x259c3a9875f004e 0xc243be801b0182) (w 0x7418d8011056e 0xc004800d003e 0x7c0038029000e 0xc02087ba8007))) (q (q (w 0x23fc2298204800f 0x2b425a87eb0136 0x1f843ca84a90592 0x260018007082e) (w 0x8bc41a849d1365 0x59c214400d8006 0x52c0b1818d1366 0x2cc02140118006)) (q (w 0x86c14c801104b6 0x12d4006820511ba 0x1fcc3f582c9045e 0x1e5409880070012) (w 0xf3c003c0030fc2 0x3e40bb8ad08013 0xa6405981fb05ce 0x494102814304ae))))) (q (q (q (q (w 0x93c01a400d8006 0x28842be81cf0b56 0x7ec12d401b8436 0x374214801100be) (w 0x460018309045e 0x18c43f89630695 0x4407c80fd0166 0x86c46e82990036)) (q (w 0xfdc22287eb04a6 0x2b425a800d0612 0x2420b82c9024a 0xc3ca80070f92) (w 0x260018040800f 0x4a003c0070ee1 0x814117818103f2 0x3e2006c0030286))) (q (q (w 0x4940b882e715a2 0x7fc14c80ed0166 0x24102814304ae 0x46001800707f2) (w 0x117a009c103000d 0x237451083c5013a 0x86c6378b67116a 0x2b40ff857d024a)) (q (w 0x1edc29e83f90592 0x1c00080130022 0x6642d4401b8006 0x7c42c084f9031a) (w 0xc242668a830396 0x86c46e8c4d0502 0x2b40ff853d0262 0xfe43db801b0592)))) (q (q (q (w 0x5e400380010022 0xfd200dc0030026 0xc245708af701aa 0x7600187b70436) (w 0x2b400e80fb0f79 0x1ebc3b184bb0592 0x400880130036 0xc00b8003000e)) (q (w 0x1e2a584b28003 0x152c001825910f9 0x1e22480068023 0x682000c0110001) (w 0x1eda008c07701a2 0xc008401382be 0x159c24488d28023 0x4ec0fb803a8037))) (q (q (w 0x49c49380c7021a 0xc075842c803b 0x840bb800c803f 0x8bc102849d0022) (w 0x1d8a006c0030302 0x4c00082d30826 0x1043db401187f2 0x4e00082d30006)) (q (w 0x52c28880f50ec5 0x27bc49681f1031a 0x234c2b2859f0b4a 0x12043548a2f025a) (w 0x4bc00183090002 0x249c25081a5001a 0x34009876d0002 0x2400887ae8027)))))) (q (q (q (q (q (w 0x318a004c00d0026 0x112008c88304ca 0x4e00082d30f1a 0x131c09a8047149d) (w 0x82404887ed1506 0x2604158810d13c6 0x4ec3c687c516b2 0x41cf8013097a)) (q (w 0x4006812505a6 0x5d43ae801c8027 0x400685f10902 0x1d9200ec0130eda) (w 0x9e004801d0026 0x1ac41af81210125 0x1d9c3208b8b002a 0x1d7400d85f10c2a))) (q (q (w 0x1bc00682c90ed2 0x2400080130eda 0x7a00ac003004e 0xa64382401b80be) (w 0x84069816304b6 0xfdc24882530036 0x8bc1848765088a 0x7400a80030002)) (q (w 0x1f42000c0090026 0x34000853d0a76 0xc00b80030592 0x3941c880208003) (w 0x96411782d7106a 0x1c00040098006 0xc11740018006 0x360018152800f)))) (q (q (q (w 0x8ca009c003069d 0xc1b740158006 0x6e00180ec802f 0x19f200ec00303f9) (w 0xc35d401f8006 0xa600180a0804f 0xb22015c0030289 0xc12c402d8006)) (q (w 0xde0018180806b 0x50a01cc0030409 0xc12b403b8006 0xa7c157819e8007) (w 0xf60e887fb13de 0x10600084eb0061 0x1f1a018c0310f51 0x143de40438272))) (q (q (w 0x2f7c4db40458f72 0xa32023c5f50ace 0xa6400380f901ba 0xe400180b30076) (w 0x43d3404b824a 0xcc4019801880a3 0x1c0b8801d04da 0x51c3b840198072)) (q (w 0x43b080190036 0xa6401c8003006e 0x1d82001c04b0076 0xce02580198002) (w 0xc019806d0ec5 0x2740d140038096 0x22d463788311442 0x14e410d812511ba))))) (q (q (q (q (w 0xc4019c57d0006 0x43d080510f52 0xd45794037805a 0x4201bc0370073) (w 0x299c45a84bd0562 0xc09280370062 0xdc00182d30002 0xbd428e40118072)) (q (w 0x194013403785e2 0x29f448c802f0cde 0x105c09680030422 0xbc2e840278022) (w 0x6440c680650392 0x59c01b802705d6 0x1c16182c514e2 0x294c45a8417025a))) (q (q (w 0xc29d81250022 0x9c0b5802e806f 0x105c096800314fa 0x1e3414e80278022) (w 0x22d401b8c4d05ce 0x14ec092801114a6 0x3fa01bc7c50006 0x174401780c300ca)) (q (w 0xc5298417025a 0x1f42017c1250022 0xde3f4802d006e 0x9c046829d0225) (w 0x36c29d814d0412 0x140168a53082e 0x49400180110002 0x72402d800c804f)))) (q (q (q (w 0x59c0c8818d00ca 0x313417582c314e2 0x14ec0a68007004e 0xb4529841701b6) (w 0x10c09280030022 0x9e3f48417006e 0x15c42e18029021d 0x2c4218843517fe)) (q (w 0xa626080ef087e 0x1efa013c0270fd6 0x6340e48029005e 0xba41618a7102ce) (w 0xbac01987810faa 0x49401680070a7a 0xa017c0030436 0x138201bc7c718c2))) (q (q (w 0x11ec08385ab0252 0x4420b812d024a 0x86c3e385390f22 0xb43e9857d0006) (w 0x9c0178037058e 0x9c001812511ba 0x9c01787ef0052 0x59c2908a82805f)) (q (w 0x289c0398a710b02 0xb406d812d000e 0xc29e8417029a 0x10a01bc2c30502) (w 0xba452980370052 0x105c09280e905d6 0xc013821b0022 0x89403f4027805e)))))))) (q (q (q (q (q (w 0xeb406b81370056 0x1664007805506c2 0x8045df80890306 0x134c026893100b2) (w 0x407782d70292 0x1794001802d000e 0x9c3f7802f0fe2 0x137400d838e801f)) (q (w 0x3c31d84f705aa 0x9c3f787f10bca 0x120c012400f805e 0x6f432a821f07ca) (w 0x322416d803c8037 0x1a84341801b151a 0x4b448c866f001a 0x176403e8a53082e))) (q (q (w 0x4445a8a67097a 0x2c12012c003024a 0x2464012800b003e 0x49453384bd116a) (w 0x18420b812d0006 0x22d42ec85f100fa 0x44533802d097a 0x6a005c003024a)) (q (w 0x14f46448049144a 0x1a84006800b0436 0x2464341866f0cea 0x12f453388b514a6) (w 0x4420b812d024a 0x2e00780410006 0x360078b0b0021 0x11e409282b10225)))) (q (q (q (w 0x3c00587c70006 0x2c3f4400f8022 0x1e2008c003007e 0x3bc05d804d09da) (w 0x3c25f80110586 0x1c005800d0fe2 0x2e01c8003005a 0x4c00e89e90305)) (q (w 0xb4003800104e2 0x1eda006c0350006 0x1b4028400f8016 0x13c00a400f801e) (w 0x1c1c52982828023 0x137c1b586a30ace 0x8c14f82c70ba2 0xbac174857d0066))) (q (q (w 0x1ec43dc80450a72 0x43ce812d0ef2 0x86c0058125005a 0xca005c003001e) (w 0xc00785390216 0x1dd43d087a90062 0x2c01680010f46 0x23d403880468027)) (q (w 0x176417482c7058a 0xb8c10d81250afa 0x4043e987dd0f22 0x3c016800b0026) (w 0xb8c080821d0006 0x3c001800b0026 0x8448480148017 0x49400680eb01ca))))) (q (q (q (w 0x3c00580030436 0xb5c07580108017 0x14ec13d40098012 0x62006c7670ede) (w 0x57402e400f8016 0x30c086847b01f2 0x2c3ae800f024e 0x4600587650006)) (q (w 0x4e00580290ee1 0x4f44d683150775 0xf7c2da83e30132 0x264c15282b90806) (w 0x17640618147090e 0x1d9c3ae800f0026 0x442608003005a 0x1dba007c00b0ec6))) (q (q (w 0x3c3b940118016 0x2c0008011000a 0xb4000800c800b 0x1420b800b0006) (w 0x2c3b18039000b 0x190c2a58016801b 0x1d840068085000a 0x262c30a80010016)) (q (w 0x20fa007c005006a 0x21400787730012 0x1c0008761001a 0xd40058003005a) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613237 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3188⟩,⟨(R u79 Z334 79),(R u21 Z1449 21),(R u14 Z2345 14),Z3522⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1735 u36 36) u50 50),(R u114 Z2574 114),Z3989⟩,⟨(R u91 Z982 91),(R u37 Z1913 37),Z2813,Z4089⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1203,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u14 Z1506 14),Z2382,Z3635⟩,⟨Z777,(R u100 Z1796 100),(R (R Z2620 u59 59) u179 179),Z4014⟩,⟨Z1040,(R u37 Z1971 37),Z2863,Z4117⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2255,(R (R Z3312 u96 96) u120 120)⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R Z1550 u78 78) u96 96),(R u79 Z2415 79),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1853 100),(R u114 (R u100 Z2676 100) 114),Z4033⟩,⟨Z1076,Z2020,(R u121 Z2941 121),Z4135⟩⟩,⟨⟨Z139,(R u91 Z1372 91),(R u101 Z2316 101),Z3375⟩,⟨(R u12 Z521 12),Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u114 Z927 114),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),(R Z4068 u96 96)⟩,⟨(R u85 Z1110 85),(R u57 Z2067 57),(R u57 Z3118 57),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1187,Z2156,Z3204⟩,⟨(R Z349 u69 69),(R u21 Z1461 21),(R u14 Z2349 14),Z3546⟩,⟨(R u14 Z687 14),(R u114 (R u100 Z1752 100) 114),(R (R u114 Z2588 114) u122 122),Z3996⟩,⟨Z992,(R u101 Z1936 101),Z2824,Z4093⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2197,Z3245⟩,⟨(R u65 Z446 65),(R u14 Z1512 14),Z2388,Z3649⟩,⟨(R u14 Z791 14),(R u100 Z1800 100),Z2639,(R Z4019 u96 96)⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),(R (R Z2881 u64 64) u184 184),Z4121⟩⟩,⟨⟨(R u1 Z91 1),Z1320,(R u100 Z2263 100),Z3317⟩,⟨(R u12 Z475 12),(R (R Z1574 u15 15) u27 27),Z2420,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1865 100),(R u100 Z2683 100),Z4039⟩,⟨(R u21 Z1081 21),Z2031,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4139⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1381 91),Z2329,Z3447⟩,⟨(R u91 Z554 91),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2472,Z3907⟩,⟨Z943,(R u101 Z1895 101),Z2768,(R Z4073 u96 96)⟩,⟨Z1129,(R u57 Z2080 57),(R u121 Z3138 121),(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1193,(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨Z381,(R u85 Z1488 85),Z2366,Z3559⟩,⟨(R (R u14 Z695 14) u142 142),(R u114 Z1757 114),(R (R u114 Z2593 114) u122 122),Z4004⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1941 101),Z2850,Z4097⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R Z2219 u123 123),(R Z3259 u123 123)⟩,⟨Z455,(R u14 Z1516 14),(R Z2404 u15 15),Z3665⟩,⟨(R u12 Z796 12),Z1811,(R Z2645 u123 123),Z4024⟩,⟨(R u85 Z1061 85),(R u101 Z1995 101),(R u57 Z2924 57),Z4126⟩⟩,⟨⟨(R u1 Z104 1),Z1328,(R u37 Z2278 37),Z3322⟩,⟨Z495,(R u79 Z1595 79),(R u79 Z2426 79),Z3823⟩,⟨(R Z906 u50 50),(R u100 Z1869 100),(R u100 Z2693 100),Z4044⟩,⟨(R u21 Z1086 21),(R u100 Z2044 100),(R (R Z3100 u122 122) u123 123),(R Z4150 u120 120)⟩⟩,⟨⟨(R u100 Z177 100),(R (R u91 Z1391 91) u123 123),Z2335,Z3495⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1672 1) 37),Z2483,(R Z3914 u120 120)⟩,⟨(R u91 Z967 91),Z1905,(R u114 Z2796 114),(R Z4077 u96 96)⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),Z3158,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1199,Z2181,Z3226⟩,⟨Z404,Z1500,(R Z2377 u78 78),Z3611⟩,⟨(R u79 Z771 79),Z1784,(R (R Z2615 u59 59) u179 179),(R Z4009 u120 120)⟩,⟨Z1036,(R u37 Z1960 37),(R Z2855 u120 120),Z4101⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1280 121),Z2250,Z3291⟩,⟨(R u12 Z463 12),(R u14 Z1520 14),Z2411,Z3690⟩,⟨Z830,(R u100 Z1848 100),Z2654,Z4029⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u57 Z2928 57),Z4130⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u122 122),(R u37 Z2290 37),Z3328⟩,⟨(R (R Z508 u76 76) u78 78),(R u79 Z1599 79),Z2437,Z3866⟩,⟨(R u114 Z922 114),(R u37 Z1880 37),(R u37 (R u21 Z2719 21) 37),Z4048⟩,⟨(R u85 Z1106 85),Z2052,(R u57 Z3106 57),(R Z4154 u120 120)⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1424 91),Z2341,Z3506⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2488,Z3983⟩,⟨(R u91 Z971 91),(R u37 Z1909 37),(R Z2803 u120 120),Z4083⟩,⟨(R u85 Z1157 85),Z2117,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3198⟩,⟨(R u79 Z335 79),(R u21 Z1452 21),Z2346,Z3524⟩,⟨(R u79 Z656 79),(R u100 Z1749 100),(R u114 Z2579 114),Z3991⟩,⟨Z985,(R u101 Z1932 101),Z2814,Z4090⟩⟩,⟨⟨Z35,Z1205,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),Z1507,Z2383,Z3639⟩,⟨(R u14 (R u12 Z788 12) 14),(R u100 Z1797 100),Z2627,Z4015⟩,⟨Z1041,(R u37 Z1972 37),Z2869,Z4118⟩⟩,⟨⟨Z87,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2257 100),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1553,Z2416,Z3757⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1854 100),(R u114 Z2677 114),(R Z4035 u96 96)⟩,⟨(R u21 Z1077 21),Z2021,(R u121 Z2942 121),Z4136⟩⟩,⟨⟨Z141,(R u91 Z1373 91),(R u101 Z2320 101),Z3427⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1627 u28 28) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u114 Z929 114),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),(R Z4069 u96 96)⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),Z3129,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1189,Z2161,(R Z3205 u122 122)⟩,⟨Z353,(R u21 Z1462 21),Z2356,Z3547⟩,⟨(R u14 Z690 14),(R u100 Z1753 100),(R (R u114 Z2589 114) u122 122),Z3998⟩,⟨Z1001,(R u101 Z1937 101),Z2829,Z4094⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2198,Z3246⟩,⟨(R u65 Z447 65),Z1513,Z2390,Z3651⟩,⟨(R u14 Z793 14),(R u100 Z1801 100),(R Z2641 u123 123),Z4020⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),(R (R Z2884 u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u1 Z92 1),Z1322,(R u100 Z2266 100),Z3318⟩,⟨(R u14 Z476 14),(R (R Z1579 u15 15) u27 27),(R u79 Z2421 79),Z3817⟩,⟨Z883,(R u100 Z1866 100),(R u114 (R u100 Z2687 100) 114),Z4040⟩,⟨(R u21 Z1082 21),(R Z2033 u36 36),Z3052,Z4140⟩⟩,⟨⟨(R u12 Z158 12),(R u91 Z1384 91),Z2330,Z3488⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2475,Z3908⟩,⟨Z946,(R u101 Z1898 101),Z2769,(R Z4074 u96 96)⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R u121 Z3143 121),(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1195,(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨Z387,(R u85 Z1490 85),Z2367,Z3560⟩,⟨(R (R u14 Z697 14) u142 142),(R u114 Z1758 114),Z2594,Z4006⟩,⟨(R (R Z1015 u28 28) u148 148),Z1957,Z2851,Z4098⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R Z2220 u123 123),(R Z3260 u123 123)⟩,⟨Z459,(R u14 Z1517 14),(R Z2406 u15 15),Z3668⟩,⟨Z797,Z1817,(R Z2646 u123 123),Z4025⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u57 Z2925 57),Z4127⟩⟩,⟨⟨(R u65 Z116 65),Z1331,(R u37 Z2281 37),Z3323⟩,⟨Z505,(R u91 (R u79 Z1596 79) 91),(R u79 Z2427 79),Z3824⟩,⟨(R Z908 u50 50),(R u100 Z1870 100),Z2700,Z4045⟩,⟨(R u85 Z1103 85),Z2046,(R (R Z3101 u122 122) u123 123),Z4151⟩⟩,⟨⟨(R u100 Z180 100),(R (R u91 Z1392 91) u123 123),(R u14 Z2336 14),Z3500⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1677 1) 37),Z2484,Z3915⟩,⟨Z968,(R u37 Z1906 37),(R u114 Z2797 114),(R Z4078 u96 96)⟩,⟨(R u21 Z1142 21),(R u121 Z2106 121),Z3178,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1200,Z2183,Z3231⟩,⟨Z406,Z1501,(R Z2378 u78 78),Z3612⟩,⟨(R u79 Z773 79),Z1785,(R (R Z2616 u59 59) u179 179),(R Z4010 u120 120)⟩,⟨Z1037,(R u37 Z1961 37),(R Z2856 u120 120),Z4102⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R u100 Z2251 100),Z3293⟩,⟨(R u14 Z465 14),Z1533,(R u79 Z2412 79),Z3691⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1849 100),Z2656,(R Z4030 u120 120)⟩,⟨(R u85 Z1068 85),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),(R u37 Z2291 37),Z3351⟩,⟨(R (R Z511 u76 76) u78 78),Z1608,Z2439,Z3868⟩,⟨Z923,(R u37 Z1882 37),(R u37 (R u21 Z2720 21) 37),Z4049⟩,⟨(R u85 Z1107 85),(R u100 Z2055 100),(R u57 Z3111 57),(R Z4155 u120 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1429 91),(R u14 Z2342 14),Z3517⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R Z2511 u50 50),Z3984⟩,⟨Z972,(R u37 Z1910 37),Z2806,Z4084⟩,⟨(R u85 Z1159 85),Z2135,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1171 85),Z2144,Z3199⟩,⟨(R u79 Z343 79),(R u21 Z1456 21),(R u14 Z2347 14),Z3525⟩,⟨(R u79 Z660 79),(R u114 (R u100 Z1750 100) 114),(R u114 Z2580 114),Z3992⟩,⟨Z989,(R u101 Z1933 101),Z2815,Z4091⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z1230 u96 96) u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3239⟩,⟨(R u65 Z440 65),(R u14 Z1510 14),Z2385,Z3644⟩,⟨(R u14 (R u12 Z789 12) 14),(R u100 Z1798 100),Z2630,Z4016⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z2875,Z4119⟩⟩,⟨⟨Z88,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2260 100),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u12 Z473 12),Z1557,(R u79 Z2417 79),Z3774⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1858 100),(R u100 Z2681 100),Z4036⟩,⟨(R u21 Z1078 21),Z2025,(R u121 Z2943 121),(R Z4137 u120 120)⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1375 91),(R u101 Z2322 101),Z3430⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3903 u96 96)⟩,⟨Z930,(R u101 Z1891 101),Z2753,(R Z4070 u96 96)⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z3132 121),Z4160⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1190,(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨Z365,(R u85 Z1475 85),Z2358,Z3555⟩,⟨(R (R u14 Z692 14) u142 142),(R u114 (R u100 Z1754 100) 114),(R (R u114 Z2591 114) u122 122),Z3999⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1939 101),Z2830,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1256 u27 27),Z2200,Z3252⟩,⟨(R u65 Z449 65),(R u14 Z1514 14),Z2394,Z3661⟩,⟨(R u12 Z794 12),Z1808,(R Z2642 u123 123),Z4021⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R Z2885 u64 64) u184 184),Z4123⟩⟩,⟨⟨(R u1 Z102 1),Z1325,(R Z2272 u76 76),Z3319⟩,⟨(R u14 Z478 14),(R u91 (R u79 Z1591 79) 91),(R u79 Z2424 79),Z3820⟩,⟨Z894,(R u100 Z1867 100),(R u114 Z2688 114),Z4041⟩,⟨(R u21 Z1083 21),(R Z2034 u36 36),Z3097,Z4148⟩⟩,⟨⟨(R Z164 u36 36),(R (R u91 Z1389 91) u123 123),Z2332,Z3489⟩,⟨(R u79 Z556 79),Z1659,Z2480,Z3909⟩,⟨(R Z957 u27 27),(R u101 Z1901 101),(R Z2776 u50 50),(R (R Z4075 u96 96) u120 120)⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),(R u121 Z3144 121),(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1196,(R Z2169 u122 122),Z3211⟩,⟨Z401,(R u85 Z1493 85),Z2369,Z3608⟩,⟨(R u79 Z751 79),Z1765,Z2610,Z4007⟩,⟨Z1017,Z1958,Z2852,Z4099⟩⟩,⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1274 91) 121),(R Z2221 u123 123),(R Z3262 u123 123)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1518,(R Z2408 u15 15),Z3670⟩,⟨(R u79 Z812 79),(R u100 Z1846 100),Z2647,Z4027⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u57 Z2926 57),Z4128⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),(R u37 Z2284 37),Z3325⟩,⟨(R (R Z506 u76 76) u78 78),(R u91 Z1597 91),(R u79 Z2428 79),Z3825⟩,⟨Z920,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),(R Z4046 u120 120)⟩,⟨(R u85 Z1104 85),(R u100 Z2048 100),(R (R Z3102 u122 122) u123 123),Z4152⟩⟩,⟨⟨(R u100 Z183 100),(R (R u91 Z1393 91) u123 123),(R u14 Z2339 14),Z3501⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1678 1) 37),Z2486,Z3981⟩,⟨Z969,(R u37 Z1907 37),(R u114 Z2798 114),Z4081⟩,⟨(R u21 Z1144 21),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1201,Z2185,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R u14 Z1503 14),(R Z2379 u78 78),Z3613⟩,⟨(R u79 Z775 79),(R Z1787 u36 36),(R (R Z2618 u59 59) u179 179),Z4011⟩,⟨Z1038,(R u37 Z1969 37),Z2860,Z4114⟩⟩,⟨⟨(R u65 Z69 65),Z1305,Z2252,Z3296⟩,⟨Z469,Z1544,Z2413,Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1850 100),Z2665,Z4031⟩,⟨(R u85 Z1069 85),Z2011,(R u121 Z2939 121),Z4132⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u122 122),(R u101 Z2304 101),Z3352⟩,⟨Z512,Z1609,Z2444,Z3870⟩,⟨(R u114 Z924 114),(R u37 Z1885 37),(R u101 (R u85 Z2736 85) 101),(R Z4065 u96 96)⟩,⟨(R u85 Z1108 85),(R Z2061 u120 120),(R u57 Z3112 57),Z4156⟩⟩,⟨⟨(R u79 Z331 79),Z1435,Z2343,Z3519⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R u121 (R u114 Z2516 114) 121),(R Z3987 u96 96)⟩,⟨(R u91 Z980 91),(R u37 Z1911 37),Z2811,Z4085⟩,⟨(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3186,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2152,Z3200⟩,⟨(R u79 Z344 79),(R u21 Z1458 21),(R u14 Z2348 14),Z3545⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1751 100),(R u114 Z2586 114),Z3995⟩,⟨Z990,(R u101 Z1934 101),Z2823,Z4092⟩⟩,⟨⟨(R u1 Z37 1),Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3241⟩,⟨(R u65 Z441 65),Z1511,Z2387,Z3645⟩,⟨(R u14 (R u12 Z790 12) 14),(R u100 Z1799 100),Z2636,Z4017⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),(R (R Z2880 u64 64) u184 184),(R Z4120 u120 120)⟩⟩,⟨⟨(R u1 Z90 1),Z1316,Z2261,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u12 Z474 12),Z1562,(R u79 Z2418 79),Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1859 100),Z2682,Z4037⟩,⟨(R u21 Z1080 21),Z2026,(R u121 Z2944 121),Z4138⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1379 91),Z2325,Z3445⟩,⟨(R u79 Z551 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2471,Z3905⟩,⟨Z936,(R u101 Z1894 101),Z2767,(R Z4072 u96 96)⟩,⟨Z1128,(R u57 Z2076 57),(R u121 Z3137 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1191,(R Z2166 u122 122),(R Z3207 u122 122)⟩,⟨Z372,(R u85 Z1482 85),Z2361,Z3557⟩,⟨(R (R u14 Z694 14) u142 142),(R u114 Z1755 114),(R (R u114 Z2592 114) u122 122),Z4000⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1940 101),Z2849,(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1265 91) 121),(R Z2217 u123 123),(R Z3258 u123 123)⟩,⟨(R u65 Z450 65),Z1515,Z2399,Z3663⟩,⟨(R u12 Z795 12),Z1810,(R Z2644 u123 123),Z4023⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R u57 Z2923 57),Z4124⟩⟩,⟨⟨(R u1 Z103 1),Z1326,Z2276,Z3321⟩,⟨Z479,(R u91 Z1592 91),Z2425,Z3821⟩,⟨Z897,(R u100 Z1868 100),(R u114 (R u100 Z2689 100) 114),Z4043⟩,⟨(R u21 Z1085 21),(R u100 Z2042 100),(R (R Z3099 u122 122) u123 123),Z4149⟩⟩,⟨⟨(R u100 Z174 100),(R (R u91 Z1390 91) u123 123),(R u14 Z2333 14),Z3491⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 (R u1 Z1666 1) 37),Z2482,Z3913⟩,⟨(R Z962 u27 27),(R u101 (R Z1904 u69 69) 101),(R Z2778 u50 50),(R Z4076 u96 96)⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),Z3155,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1197,Z2170,Z3225⟩,⟨Z402,Z1496,Z2372,Z3610⟩,⟨(R u79 Z756 79),Z1782,Z2613,Z4008⟩,⟨Z1024,(R u37 Z1959 37),(R Z2853 u120 120),Z4100⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1277 91) 121),(R Z2222 u123 123),(R Z3263 u123 123)⟩,⟨(R u12 Z462 12),(R u14 Z1519 14),Z2409,Z3689⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u100 Z1847 100),Z2652,Z4028⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R u57 Z2927 57),(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),(R u37 Z2287 37),Z3327⟩,⟨(R (R Z507 u76 76) u78 78),(R u91 (R u79 Z1598 79) 91),Z2435,Z3854⟩,⟨Z921,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37),Z4047⟩,⟨(R u85 Z1105 85),(R u100 Z2050 100),Z3105,Z4153⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1422 91),Z2340,Z3503⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1692 65) 101),Z2487,Z3982⟩,⟨(R u91 Z970 91),(R u37 Z1908 37),Z2799,Z4082⟩,⟨(R u85 Z1156 85),Z2112,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z421 1),Z1504,(R Z2381 u78 78),Z3632⟩,⟨(R u79 Z776 79),(R Z1788 u36 36),(R (R Z2619 u59 59) u179 179),Z4012⟩,⟨Z1039,(R u37 Z1970 37),Z2862,Z4115⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2254 100),Z3302⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R Z1547 u78 78) u96 96),Z2414,Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1852 100),(R u114 Z2675 114),Z4032⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,(R u121 Z2940 121),Z4134⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1369 91),(R u101 Z2310 101),Z3372⟩,⟨(R u12 Z516 12),Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨(R u114 Z925 114),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),(R Z4066 u96 96)⟩,⟨(R u85 Z1109 85),Z2064,(R u57 Z3117 57),Z4157⟩⟩,⟨⟨Z333,(R (R Z1446 u76 76) u96 96),(R u14 Z2344 14),Z3521⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1712,(R u114 Z2571 114),(R Z3988 u96 96)⟩,⟨Z981,(R u37 Z1912 37),Z2812,Z4086⟩,⟨(R u85 Z1167 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3187,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
