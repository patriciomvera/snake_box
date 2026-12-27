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
private def s2613987 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695688745) (lf 1794139) (lf 3227927)) (node (lf 13892722831) (lf 8389107771) (lf 15101321423) (lf 9664225296)) (node (lf 119859250946194) (lf 15637995717) (lf 16712016041) (lf 14228676692)) (node (lf 1384489) (lf 62128917192783) (lf 140754200232120) (lf 1384489))) (node (node (lf 4630683653) (lf 12550840499) (lf 1810525) (lf 3260715)) (node (lf 10403111059) (lf 17248526521) (lf 53332488618016) (lf 1597475)) (node (lf 1318945) (lf 876623) (lf 16980484301) (lf 17046683715)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 68726792364093) (lf 8560118005452542083208))) (node (node (lf 4764917767) (lf 846777897163571348) (lf 8389369933) (lf 3211591)) (node (lf 5704687637) (lf 811075) (lf 127558517031076) (lf 16643981347)) (node (lf 1466531) (lf 7315529805) (lf 131407143362735) (lf 136353804124246)) (node (lf 1417261) (lf 46734747664404) (lf 2089087) (lf 1417261))) (node (node (lf 2751602697) (lf 1515689) (lf 69825498701915) (lf 3318163)) (node (lf 14429642887) (lf 1630279) (lf 1071984270166999206) (lf 136350717116456)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 1007699) (lf 917611)) (node (lf 15906218125) (lf 51682885550102) (lf 17249050873) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 11215841098488869093392) (lf 6376087635) (lf 3195173)) (node (lf 44533509529617) (lf 8389107757) (lf 140202699579599) (lf 123154966773776)) (node (lf 414348759649124364) (lf 15637995657) (lf 876643) (lf 15033983072)) (node (lf 26940786647049) (lf 62128917192721) (lf 8523849851) (lf 26940786647049))) (node (node (lf 11074084997) (lf 12550824083) (lf 68725718605909) (lf 3211569)) (node (lf 7748434236364146507923) (lf 17248493745) (lf 8302034753247350751392) (lf 14228414548)) (node (lf 6509830161) (lf 1679555) (lf 1135037413930401964) (lf 126458065109076)) (node (lf 876591) (lf 5839151123) (lf 68726725247036) (lf 876591))) (node (node (lf 11208302727) (lf 12416606375) (lf 123709890928845) (lf 3162443)) (node (lf 117110136283283) (lf 1859779) (lf 61029942616135) (lf 17046683683)) (node (lf 29139809902597) (lf 14832771277) (lf 1076488969238724782) (lf 15033262176)) (node (lf 4094009381) (lf 990910679573217476) (lf 69827176415294) (lf 4094009381))) (node (node (lf 9731907717) (lf 16711622837) (lf 69825364451415) (lf 3178861)) (node (lf 1543675913) (lf 12027664488512300269574) (lf 66528037642343) (lf 13087703092)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 679987) (lf 16912449643)) (node (lf 7449485359) (lf 999917878962077846) (lf 3162371) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 14832853203) (lf 3162407)) (node (lf 7674638256168252850316) (lf 12685058221) (lf 1843297) (lf 9664593936)) (node (lf 14966595735) (lf 1044953874766020804) (lf 1925347) (lf 1597547)) (node (lf 468400752277372936) (lf 14027448465) (lf 8523833403) (lf 468400752277372936))) (node (node (lf 11074183301) (lf 32988906012692) (lf 68725987057749) (lf 3277119)) (node (lf 5704425491) (lf 140750106329248) (lf 9445746396616225063072) (lf 15033720928)) (node (lf 15100813457) (lf 1794255) (lf 62129856897071) (lf 136353669906516)) (node (lf 1417379) (lf 14295916691) (lf 141304224653533) (lf 1417379))) (node (node (lf 13355901063) (lf 12349489318) (lf 9298167940976811344076) (lf 3293515)) (node (lf 1237015) (lf 14295867589) (lf 468430992672604198) (lf 13087604776)) (node (lf 95119098552453) (lf 15906611405) (lf 62129856946225) (lf 138553498501216)) (node (lf 11879686309) (lf 990910679573102740) (lf 140754603163870) (lf 11879686309))) (node (node (lf 1140957189) (lf 8254906427) (lf 12913288357382577635406) (lf 3309935)) (node (lf 17593662603272) (lf 13893165191) (lf 16712016103) (lf 126455917625396)) (node (lf 127005338443943) (lf 16040730831) (lf 2056371) (lf 16643981424)) (node (lf 11879702695) (lf 136903762043093) (lf 3252619) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 1466419) (lf 14967070875) (lf 3326247)) (node (lf 5570224147) (lf 1135011022429913260) (lf 53332622934096) (lf 11274616867)) (node (lf 999887088542466190) (lf 1044953874766020744) (lf 68727060930605) (lf 16643981379)) (node (lf 128104447402149) (lf 123709085556881) (lf 17114816731) (lf 128104447402149))) (node (node (lf 1543577607) (lf 103916265447589) (lf 8389402717) (lf 3178821)) (node (lf 434197) (lf 1597507) (lf 15638225061) (lf 1335403)) (node (lf 417827) (lf 1053962173398220994) (lf 69826438291503) (lf 126458199326806)) (node (lf 1532079) (lf 1744981) (lf 1153060609606910140) (lf 1532079))) (node (node (lf 1140924423) (lf 11946737814) (lf 1135028616763703500) (lf 3244369)) (node (lf 1237139) (lf 1613957) (lf 128108608413863) (lf 126455112319016)) (node (lf 11342749829) (lf 1695823) (lf 508967238281003056) (lf 15435956326)) (node (lf 11611185293) (lf 52232641372183) (lf 17249067261) (lf 11611185293))) (node (node (lf 112161729912964) (lf 1126003273486450842) (lf 123710025162959) (lf 9663963152)) (node (lf 2147647496) (lf 127008023109831) (lf 15638257833) (lf 136351522422836)) (node (lf 11745419399) (lf 14966972559) (lf 137454121795762) (lf 139654620758136)) (node (lf 16040452263) (lf 15101272277) (lf 3350935) (lf 16040452263))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695672361) (lf 6376104027) (lf 3277079)) (node (lf 113811198713999) (lf 4094074925) (lf 17114603743) (lf 13087408144)) (node (lf 4093911061) (lf 14564335815) (lf 1925227) (lf 14362001475)) (node (lf 26940786663461) (lf 62127843434513) (lf 136904768684216) (lf 26940786663461))) (node (node (lf 4630814725) (lf 12148170899) (lf 53332555817045) (lf 3309867)) (node (lf 12013723795) (lf 17248526513) (lf 141302345490653) (lf 1335363)) (node (lf 270353) (lf 876635) (lf 16980484269) (lf 17047249022)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 68727664902236) (lf 8560118009301034123400))) (node (node (lf 4765048839) (lf 828761849185206420) (lf 123709890978005) (lf 3227975)) (node (lf 3556941829) (lf 1614019) (lf 129757540286628) (lf 16644333688)) (node (lf 1859747) (lf 6241755205) (lf 140203773255855) (lf 138552827412566)) (node (lf 3288703013) (lf 50583239688212) (lf 69826438225983) (lf 3288703013))) (node (node (lf 9740061023700435124228) (lf 2039993) (lf 53332690001999) (lf 3342687)) (node (lf 1761431) (lf 56630687948871) (lf 1044962122311188646) (lf 138549740404776)) (node (lf 1368103) (lf 7449731143) (lf 1007667) (lf 1925232)) (node (lf 1433647) (lf 999917878962176198) (lf 17249050849) (lf 1433647)))) (node (node (node (lf 1597573) (lf 11879702697) (lf 8255168603) (lf 3227941)) (node (lf 6493974569610265067656) (lf 12685107381) (lf 14967038159) (lf 126453501706256)) (node (lf 414364153214615572) (lf 15638143173) (lf 1007723) (lf 15435874371)) (node (lf 57727112224777) (lf 12396644407632502292496) (lf 8389615707) (lf 57727112224777))) (node (node (lf 13221568645) (lf 1482805) (lf 6241869909) (lf 3326257)) (node (lf 1220629) (lf 17248493729) (lf 9445746397716005191840) (lf 14362001443)) (node (lf 1319057) (lf 1794253) (lf 1957999) (lf 14227955796)) (node (lf 876603) (lf 102157552558725185994768402) (lf 141304224768237) (lf 876603))) (node (node (lf 13355786375) (lf 12416606359) (lf 139103322218709) (lf 3195211)) (node (lf 117110136283269) (lf 1613893) (lf 56631493189671) (lf 17046986878)) (node (lf 10773096719422698307588) (lf 15906513101) (lf 1144045712696787118) (lf 15772418144)) (node (lf 7315234853) (lf 990910679573217428) (lf 69826371108926) (lf 7315234853))) (node (node (lf 11342520453) (lf 136901614280873) (lf 69825364418639) (lf 3309933)) (node (lf 2214780937) (lf 12027736546106338197510) (lf 62129454243881) (lf 116560312827956)) (node (lf 10847144907794660253730) (lf 4058707078566841466894) (lf 67076786634802) (lf 16913358972)) (node (lf 4228243495) (lf 999917328870719638) (lf 3187075) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 11879686289) (lf 16846135515) (lf 3211559)) (node (lf 7674638256168252850312) (lf 16980091061) (lf 53332690051153) (lf 136349106503696)) (node (lf 10403111055) (lf 972891882010476680) (lf 2056427) (lf 1925315)) (node (lf 468400752277356552) (lf 123709085573265) (lf 17114833147) (lf 468400752277356552))) (node (node (lf 13221666949) (lf 29140413874196) (lf 6510321749) (lf 3309887)) (node (lf 3556941843) (lf 140750106263712) (lf 1859683) (lf 15435874339)) (node (lf 1335331) (lf 1925327) (lf 69826572574799) (lf 138552693194836)) (node (lf 1532077) (lf 14698602707) (lf 141304224653501) (lf 1532077))) (node (node (lf 13356032135) (lf 12349489302) (lf 1008927827197329612) (lf 3342667)) (node (lf 5838659603) (lf 1679557) (lf 495453140528185382) (lf 116559507521576)) (node (lf 11611218085) (lf 14832738445) (lf 62129856716849) (lf 139653010145376)) (node (lf 11879686285) (lf 1761367) (lf 140754603065566) (lf 11879686285))) (node (node (lf 5167521805) (lf 16845873339) (lf 123710025195735) (lf 3252619)) (node (lf 2147663892) (lf 15503909063) (lf 1908967) (lf 12080472116)) (node (lf 11342766215) (lf 14966972615) (lf 1859795) (lf 16912449648)) (node (lf 11879702671) (lf 15101272279) (lf 3260675) (lf 11879702671)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 14698569883) (lf 3162411)) (node (lf 10134659219) (lf 174826577149998) (lf 436900847076114464) (lf 11275624488)) (node (lf 122056529363094) (lf 1044953874766004360) (lf 62129722466349) (lf 16644595832)) (node (lf 6789194545579406164104) (lf 15101206673) (lf 17114816699) (lf 6789194545579406164104))) (node (node (lf 2617319431) (lf 101716973625493) (lf 68725718556749) (lf 3227973)) (node (lf 696341) (lf 565315) (lf 15637979301) (lf 1925283)) (node (lf 811043) (lf 1679437) (lf 110620845065368920025317422) (lf 14362173526)) (node (lf 1925295) (lf 51132995510293) (lf 1153060609606779068) (lf 1925295))) (node (node (lf 2751537159) (lf 1515701) (lf 1135030266232471756) (lf 3342673)) (node (lf 14429642899) (lf 14295867589) (lf 127008828350631) (lf 11275165736)) (node (lf 12148121765) (lf 5436465223) (lf 508967238012370992) (lf 136354877866086)) (node (lf 15906218149) (lf 51682885648454) (lf 17249067257) (lf 15906218149))) (node (node (lf 1216014783430656015) (lf 1548349) (lf 140202833862871) (lf 10939924496)) (node (lf 1269787) (lf 127008023044231) (lf 2040041) (lf 138550545711156)) (node (lf 15503581351) (lf 16040714383) (lf 2039929) (lf 139654889193596)) (node (lf 16040452239) (lf 136904298930389) (lf 3178761) (lf 16040452239))))) (node (node (node (node (lf 1106053) (lf 62125695672337) (lf 6241869907) (lf 3326231)) (node (lf 13892968591) (lf 68723570810925) (lf 14967070935) (lf 116557896908816)) (node (lf 6241394709) (lf 15638143175) (lf 893035) (lf 14362894422)) (node (lf 22542605918217) (lf 62128917192781) (lf 1153058409375531192) (lf 22542605918217))) (node (node (lf 9463472261) (lf 1532083) (lf 68725987057755) (lf 3326251)) (node (lf 14161207443) (lf 17248526497) (lf 123709890961617) (lf 1597603)) (node (lf 794657) (lf 12175328519692063703106) (lf 15906480301) (lf 117661971955796)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 68727664902204) (lf 8560118009301034107016))) (node (node (lf 2582715319200744800263) (lf 846776247694688404) (lf 139103322218715) (lf 3293511)) (node (lf 5704687637) (lf 1630403) (lf 129757942939812) (lf 16912449571)) (node (lf 1351717) (lf 7315497029) (lf 1144045712696983758) (lf 139652339056726)) (node (lf 4094042157) (lf 121510599237843) (lf 69827176546398) (lf 4094042157))) (node (node (lf 9731907719) (lf 16711622825) (lf 69825498701911) (lf 3162467)) (node (lf 14429642887) (lf 56630687883271) (lf 1071984270166769830) (lf 139649252048936)) (node (lf 56628003282983) (lf 5302181903) (lf 811091) (lf 16643981419)) (node (lf 3288719399) (lf 999917878962176150) (lf 17249018081) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 97318524493969) (lf 6376087579) (lf 3309861)) (node (lf 7674566190327676371080) (lf 16980091067) (lf 17114587351) (lf 9664552976)) (node (lf 414364153214566412) (lf 15638143185) (lf 1941739) (lf 15436636262)) (node (lf 468400752277372964) (lf 12396716465226540220432) (lf 8389615675) (lf 468400752277372964))) (node (node (lf 10000375941) (lf 33538661720085) (lf 8389369947) (lf 3162431)) (node (lf 172051) (lf 103366442483872) (lf 9445746397716005126304) (lf 14362632278)) (node (lf 15100813457) (lf 1925325) (lf 69826572574823) (lf 15772319828)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 141304224768221) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 12416508055) (lf 139103322218701) (lf 3244363)) (node (lf 98966046916740) (lf 46734412128261) (lf 495453140528414790) (lf 98967321215016)) (node (lf 10773132750418740527108) (lf 14832738501) (lf 62129856946281) (lf 15033303136)) (node (lf 7315365933) (lf 972894631594852500) (lf 1153061709118554334) (lf 7315365933))) (node (node (lf 11342585993) (lf 4228358203) (lf 12913153249393756520526) (lf 3342701)) (node (lf 2214764553) (lf 14430101703) (lf 66527500754985) (lf 117659824472116)) (node (lf 10847144907794593103878) (lf 14027448519) (lf 2056419) (lf 17046683755)) (node (lf 7449468967) (lf 123709622509781) (lf 3195139) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 14832853147) (lf 3227943)) (node (lf 7674638256168252833928) (lf 16980091053) (lf 53332690051105) (lf 138548129792016)) (node (lf 14966546575) (lf 1044949476048404616) (lf 1941613) (lf 917571)) (node (lf 97318121824421) (lf 15101206733) (lf 16980599003) (lf 97318121824421))) (node (node (lf 13221798021) (lf 32988905898004) (lf 68725987057741) (lf 3326271)) (node (lf 46732801122323) (lf 140749837828256) (lf 13060772241828601151522) (lf 15436374118)) (node (lf 303139) (lf 1794243) (lf 69826572574767) (lf 139652204838996)) (node (lf 1925293) (lf 14430134419) (lf 139104127525053) (lf 1925293))) (node (node (lf 7305658333200028598407) (lf 101167016493206) (lf 1135030266232520916) (lf 3178833)) (node (lf 5838659591) (lf 1745093) (lf 495452590436827174) (lf 117659019165736)) (node (lf 99517145063557) (lf 15906480269) (lf 62129722499121) (lf 15435915366)) (node (lf 15906250925) (lf 52232641470535) (lf 140204511707358) (lf 15906250925))) (node (node (lf 95117487743109) (lf 12550824091) (lf 140202833862875) (lf 3187075)) (node (lf 1476558856) (lf 14430036103) (lf 15638257833) (lf 15772057652)) (node (lf 15503532199) (lf 16040714439) (lf 1859763) (lf 17046683760)) (node (lf 16040468655) (lf 136904298930391) (lf 3293443) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 16846119067) (lf 3195179)) (node (lf 10403094675) (lf 12685090993) (lf 53332622934048) (lf 12080021539)) (node (lf 122056529363086) (lf 647245) (lf 13429734148749316948012) (lf 16912449603)) (node (lf 8560118009301034123428) (lf 1008921229322190992) (lf 9372081034554964132026) (lf 8560118009301034123428))) (node (node (lf 4764803079) (lf 103915996881045) (lf 6241820749) (lf 3293509)) (node (lf 3556941829) (lf 581699) (lf 129757943185604) (lf 917539)) (node (lf 1351843) (lf 5436448837) (lf 140203773452495) (lf 15772336214)) (node (lf 1925307) (lf 50583239802948) (lf 1139548160517701820) (lf 1925307))) (node (node (lf 1140924421) (lf 12416622761) (lf 1826911) (lf 3162451)) (node (lf 14429642899) (lf 13758931077) (lf 131407143297191) (lf 15771959336)) (node (lf 11611185285) (lf 6376005711) (lf 508966138500743216) (lf 138553901154406)) (node (lf 12684992653) (lf 51682885648406) (lf 17249067233) (lf 12684992653))) (node (node (lf 9731956871) (lf 4094124085) (lf 15101321431) (lf 92368640737296)) (node (lf 12550627475) (lf 8486466157489704943750) (lf 16712016041) (lf 139650057355316)) (node (lf 15503515783) (lf 8781650092566125265038) (lf 140754200363224) (lf 15503515783)) (node (lf 1071953480082833550) (lf 16711885013) (lf 3227913) (lf 1071953480082833550))))) (node (node (node (node (lf 1204357) (lf 62125695639569) (lf 8255152219) (lf 3178789)) (node (lf 1187857) (lf 8389107765) (lf 17114587355) (lf 117657408552976)) (node (lf 6241624097) (lf 14564253833) (lf 909419) (lf 15033172035)) (node (lf 26940786663433) (lf 62127843418129) (lf 2056315) (lf 26940786663433))) (node (node (lf 10000343173) (lf 1466515) (lf 6510321755) (lf 3178801)) (node (lf 14161240211) (lf 12416589985) (lf 9445746397716005191888) (lf 14227767331)) (node (lf 6509830161) (lf 1695949) (lf 139104127393965) (lf 123159530176596)) (node (lf 385069) (lf 6107619411) (lf 68727664771132) (lf 385069))) (node (node (lf 10134560903) (lf 846777897163456660) (lf 139103053766869) (lf 3342663)) (node (lf 46732801122309) (lf 1728707) (lf 1892455) (lf 16912769148)) (node (lf 29140078370853) (lf 7315628109) (lf 1144045712696983726) (lf 126458870415456)) (node (lf 7315267629) (lf 121510599237781) (lf 69827176546366) (lf 7315267629))) (node (node (lf 11342520455) (lf 12416622761) (lf 69825498701903) (lf 3342691)) (node (lf 2214780949) (lf 12027736550504854511682) (lf 1908841) (lf 12080144436)) (node (lf 56627600613383) (lf 7449862223) (lf 811059) (lf 16644923512)) (node (lf 4228259887) (lf 972895731106496662) (lf 1157564759124410592) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 14967087323) (lf 3326245)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 17114587343) (lf 15771762704)) (node (lf 10805797015) (lf 15638143113) (lf 1958123) (lf 1925187)) (node (lf 468396903785332744) (lf 15101206735) (lf 8523833435) (lf 468396903785332744))) (node (node (lf 11074117765) (lf 32988906012708) (lf 53332555767885) (lf 3211583)) (node (lf 3556941843) (lf 140750106329264) (lf 9445746397715736690848) (lf 15033172003)) (node (lf 1843361) (lf 1695939) (lf 62129856897103) (lf 14227996756)) (node (lf 1433773) (lf 14698586323) (lf 139105067180253) (lf 1433773))) (node (node (lf 11208417415) (lf 12013854871) (lf 139103053717709) (lf 3260747)) (node (lf 116558232961156) (lf 1459208065340948484) (lf 495453140528414758) (lf 11274838056)) (node (lf 99517413531813) (lf 15906480325) (lf 62129856946257) (lf 136354475212896)) (node (lf 7315234829) (lf 990909030104334484) (lf 140754603163886) (lf 7315234829))) (node (node (lf 1155085) (lf 4228341811) (lf 12913288357932669026382) (lf 3285391)) (node (lf 17593662603272) (lf 15503843527) (lf 66528037642281) (lf 123157382692916)) (node (lf 11745435815) (lf 14966989007) (lf 2056403) (lf 17047576702)) (node (lf 7449600047) (lf 14564384981) (lf 3227907) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 797232803100295312) (lf 16846151899) (lf 3309863)) (node (lf 1204243) (lf 139100905971885) (lf 53332689952801) (lf 139647641436176)) (node (lf 87971266216078) (lf 1044953874094915720) (lf 68727060930637) (lf 1597552)) (node (lf 101716168335525) (lf 14027432081) (lf 16980598971) (lf 101716168335525))) (node (node (lf 7231862348606289805445) (lf 99517816152213) (lf 6510321741) (lf 3350935)) (node (lf 172037) (lf 1153024871049330848) (lf 1892579) (lf 1925155)) (node (lf 319523) (lf 1925339) (lf 69826438291535) (lf 123159664394326)) (node (lf 1433763) (lf 8043744303020015894674) (lf 1153060609606910172) (lf 1433763))) (node (node (lf 1122313) (lf 12349390998) (lf 1135030266232520908) (lf 3211601)) (node (lf 1252047976952643590) (lf 14295801989) (lf 131407277777063) (lf 123156577386536)) (node (lf 12148088997) (lf 8707854109071898083468) (lf 508967238281003088) (lf 15772467302)) (node (lf 12684992677) (lf 47834326425623) (lf 141304359002337) (lf 12684992677))) (node (node (lf 94567664820356) (lf 16845856923) (lf 15101321435) (lf 3219847)) (node (lf 2147663880) (lf 15503777927) (lf 16712016103) (lf 12080513076)) (node (lf 127004935774343) (lf 16040845519) (lf 1728691) (lf 138555109113976)) (node (lf 11745419407) (lf 16711885015) (lf 3326211) (lf 11745419407)))) (node (node (node (lf 2483200005) (lf 1482931) (lf 9224371956933029675162) (lf 3244331)) (node (lf 12013707411) (lf 12685090977) (lf 53332622835744) (lf 12080930868)) (node (lf 122056529330318) (lf 745549) (lf 13429788191944845393964) (lf 16913031292)) (node (lf 8560081976655523119240) (lf 1728595) (lf 2072701) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 846777897163571364) (lf 8389369941) (lf 3162439)) (node (lf 5704425477) (lf 680003) (lf 129757943185572) (lf 1335408)) (node (lf 1368227) (lf 6241787981) (lf 140203773452463) (lf 14362214486)) (node (lf 1053944579064430754) (lf 50583239802900) (lf 1153060608667254972) (lf 1053944579064430754))) (node (node (lf 2751537157) (lf 16711622837) (lf 53332690034775) (lf 3211615)) (node (lf 1237127) (lf 14295801989) (lf 1071984270166999238) (lf 11275206696)) (node (lf 12148056197) (lf 7449747535) (lf 1007715) (lf 139653412798566)) (node (lf 15906349229) (lf 47834259308566) (lf 141304224751841) (lf 15906349229))) (node (node (lf 11745239183) (lf 68723570860085) (lf 140202833862863) (lf 98965710602256)) (node (lf 14698373275) (lf 14564253893) (lf 1908905) (lf 14227767363)) (node (lf 8486285992611741450374) (lf 1712209) (lf 140754200363192) (lf 8486285992611741450374)) (node (lf 1450033) (lf 16711950553) (lf 3162383) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df6171846307b5 0x94a3bfc0c101e5 0x16242e44781843e 0x1e161d083dc8f07) (w 0x12c23c3c5610b91 0x30411847898bba 0x1e3624483e28f17 0x17323c7c57509c1)) (q (w 0x15a41ee45cd8ade 0x1e4e2c985b68f23 0xfa23cac3a1077d 0xf323cbc47905da) (w 0x8c23ccc0cb05ae 0x894080479b8172 0x17943a8479d844e 0x4bc3a8479f8bc2))) (q (q (w 0x1be41fe86ea8f43 0x164c2ec85ba8f47 0x1e9e097874e8f4b 0x1dea3d4c3a107b5) (w 0x192a3d5c5db0bc2 0xa4c3d247ad8cee 0x120c2ee84aa8f5f 0x13a42ad47b1825e)) (q (w 0x1ddc2ec87788f67 0x14042c247ab8f56 0x1ed60ba84e28b0b 0xbcc27147b785e6) (w 0x1eee17983e68f73 0xf6c3dec5610b89 0x1f0616883c88f7f 0xfa23e1c5930b71)))) (q (q (q (w 0x165c13c47c585ea 0x1f2610881be8f8f 0xc9431186610ca1 0xda43df47cb835a) (w 0xa4c2dd436586ca 0x6b42fc862486d3 0x1efe0b982568c4b 0x6fa3e6c22704a5)) (q (w 0x19cc30047cf8b2e 0x18162fc86048c03 0x1c6e361871b002d 0x95a3e8c2f507cd) (w 0x15dc1f347d382de 0x4f409f81a08fab 0x1f661d083c08faf 0x9523edc58f0b91))) (q (q (w 0x165420f47dd8aee 0x1f862b483c08fbf 0x12aa311c6230359 0xd3419c4415882a) (w 0x12bc2588373081e 0x4bc241811e8fc7 0x4fc0a082548fcb 0x10e414385a68fcf)) (q (w 0xa1c2f087428fd3 0x1fb616a83cc8fd7 0x169a3f7c4210b4d 0xd2c25e47f18b12) (w 0x1fd62c385a68fe7 0xab22d6c5ad0af1 0x176c39a47f783e2 0x1fee16a84c08ff3))))) (q (q (q (q (w 0x8d23fec3d10062 0xa1c11747ff8156 0x200e2b185a69003 0xf6a402c5690461) (w 0x51425f480788ca 0x202e33985ee9013 0x14a2406c0030c3e 0x203e25e84c103b6)) (q (w 0x20461478297037d 0xc94001880b0c99 0x204e2b885d49017 0x90a40ac4390941) (w 0x145425e4817843e 0x206e1d088069033 0x15e240ec5210979 0x12fa40fc2290b2e))) (q (q (w 0x17e42fb482182ae 0x2a611180a88bef 0xb3a2fcc2250af1 0x1924411c5eb0c72) (w 0x8940df4825864a 0x20a62c485a2904f 0x10cc415c0c5077d 0x206640c85a2905b)) (q (w 0xefc06085690465 0x20c61f8857c905f 0x1364419c2630afd 0x20de2cd81be906b) (w 0x1b4a41cc3fd0e49 0x2e407c483b87fa 0x20fe1fe8734907b 0x1282420c389093d)))) (q (q (q (w 0x17bc001484386fe 0x51426245ef8be2 0x21160f882ae8be3 0x1e52423c1f10565) (w 0x18407b48498176 0x213606880f29097 0x94a427c3450b45 0x214609f817b104e)) (q (w 0x6fa429c21f047d 0x20340d6417182e2 0x215612f8816901b 0x128242bc0c1105d) (w 0x187c0d648598862 0xefc2b085a28c3f 0x1936326832490b7 0x169a42ec28b037d))) (q (q (w 0x21861de885f8ac2 0x8ca40fc3b5103d 0xc412048638fc2 0x219e21984a090cb) (w 0x10cc434c0bb0785 0x21b60ad885090d7 0x214a437c0c10465 0x18407c487184be)) (q (w 0x21d612f878090e7 0x172243bc523097d 0x17a400148798ac6 0x10cc1df45eb8bd6) (w 0x5c04d886c90f7 0x87c43882410062 0x4fc029876b04be 0x2942bc486d858a)))))) (q (q (q (q (q (w 0x5c0df827310ea 0x21b4260815f02b6 0x97c10f858305fe 0x14c09f82c502f6) (w 0x21b63b584db09b2 0x17a600188230bd1 0x7fc411c27b0559 0x21fe219879490fb)) (q (w 0x21b437d88818182 0x1272436c2f30e86 0x49424e48838866 0x221e06883e0910b) (w 0x10c4444c0c10f29 0x223622e849c9117 0x127241bc513106d 0x2ec1df488f8862))) (q (q (w 0x224e1d084311123 0x1d142c487eb0b4d 0x20d444984310bb6 0x158440c47eb85e6) (w 0x97c2c182ff077e 0x1bb421884db09b2 0xbcc43688930fd6 0x4ac15647eb8176)) (q (w 0x21b6317829a9033 0x224e192864b0cee 0x3ca3f5c5e10fd5 0xf7a44ac0d10156) (w 0x164c2e748978742 0x226e2b185c49133 0x20e23f5c7eb1069 0x149c25e483985e6)))) (q (q (q (w 0x1654162833905fe 0x149e2898597037e 0x149a44ec0bd01f1 0xf6c1cf857905de) (w 0x15f426d82e108ca 0x13642bf813f0492 0x22642be87eb107e 0x20e426e84d902f6)) (q (w 0x178426c857d0fd6 0x149e1fe85828493 0x160a41cc2df0981 0x145425e826305fe) (w 0x168a26dc4d909b6 0x924399883f8872 0x175226dc4db0fd6 0x16243fc489f88ba))) (q (q (w 0x924399883509b6 0x200c11842498fd6 0x1fae10c823089b7 0x20d605c82870461) (w 0x1fa2443c2e1110d 0x98c29348a18b12 0xf22124c24909b2 0x119437244d985aa)) (q (w 0x89c2bc48a38daa 0x27408c48a58762 0x229e1d683e48233 0x9d613b82750af1) (w 0x9de28c82850b49 0x1eb619287ad0cbd 0xe24250447188e2 0xa46148885c9153))))) (q (q (q (q (w 0x171242ec15f0485 0x18434448ab8a6a 0x22be12f857e915b 0x22c626081450469) (w 0x1f62459c47d0951 0xd3c25f48b58182 0xa418d48b78982 0x22ee21f85a69173)) (q (w 0x10fc3ca48bd850e 0x160a460c0c5117f 0x23161ff88c389f6 0xf7c463c5650999) (w 0xac410782909193 0x2ec45f48cb856a 0x233e1fa8580919b 0x24a468c43f077d))) (q (q (w 0x14b42e248d380fe 0x235e1fd858091ab 0x13c446cc4b709c5 0x233e2f288ce91b7) (w 0x219610f886510e1 0x21c61d9847307c5 0x237606e83b507cd 0x1742078c0d101e1)) (q (w 0x1dac14848df88f6 0x13c42bf48e18526 0x239624185d091c7 0x1f2a473c3750a95) (w 0x1382474c5370a72 0x157c26648eb896e 0x23be1ca84b091db 0x16242e248f1889a)))) (q (q (q (w 0x23d623e84ae91e7 0x160a47bc0d104a9 0x1fc0fe48f989e2 0x23ee068825283fb) (w 0x94247ec1311195 0x10fc3f848ff82f6 0x240e1f688a69203 0x130a46fc5dd11bd)) (q (w 0x14b439449058a2a 0x12c27149078e5e 0x242629688f28097 0x8fa485c2a311a5) (w 0x90a486c4bf0aea 0x17dc001490f8aea 0x1dd410386968bef 0x244e0fc82509223))) (q (q (w 0xc6248ac5930b9e 0x11ec1f2491785ee 0x246e0b182569233 0x47a48ec52d0ab1) (w 0x95a48fc25703ee 0x161c2de492183e2 0x2041be49238a2a 0x1a14103872e924b)) (q (w 0x24a609782b4924f 0xf2a495c04f04a1 0x7d441b492d8896 0xa5414681be925f) (w 0x24c40fa88989263 0x24d62b885ce9267 0x171a490c9210569 0x15b426149378b12))))))) (q (q (q (q (q (q (w 0x174249dc5b71273 0xa4c158493d906e 0x25064688772927f 0x15122cec5130b39) (w 0xb1417e45458a1e 0x1526287854885fb 0xeda2a3c50f0a8d 0xfcc3cb43b7858e)) (q (w 0x5fe09f817e8f2f 0x14a22a5c50f0a95 0x4f40b045298a1a 0x250e12d878082c3) (w 0x147a473c50f11cd 0x141428e451f8a0a 0x5a609b81688a3b 0x5aa0b6c13702d9))) (q (q (w 0xafc1d5416b826e 0xb3e15d82ce8757 0xb9a174c2bd05d1 0xaf417542e7857a) (w 0x14ee283853a85d7 0x52a25ac5090969 0x4d40a6414b826a 0x1efe06f87be829b)) (q (w 0x160a432c25f10c9 0xb0c3f1494587ee 0x23f62ee88fc8fc7 0xd924a3c12b0561) (w 0xa8c499436588d6 0x23a628388e89267 0xa2fac5f50005 0x17cc00145ed8bda)))) (q (q (q (w 0x17ce30d81ac8007 0x6b230dc61d0359 0x192419241ad8c42 0x188632583248c3b) (w 0xc92324c64f0649 0x194c192464b8ca2 0xeae32e83aa864b 0x12d2327c6670969)) (q (w 0x19d431644b58cca 0x17fe33a85fe8c5b 0x18fa308c6750c21 0x19d42f9463f8cea) (w 0x187633a861c8be7 0x12d21d5c6750755 0x19dc30444b58cea 0x17b633b85ec8c13))) (q (q (w 0x188230dc6770c35 0x19cc2fe46218cee 0x182e339860a8bfb 0x18ea30ac6730c29) (w 0x19cc321463b8ce6 0xe33780028c87 0x19220d6c66f0359 0x198431e46498cde)) (q (w 0x191633086448c7b 0x192a2fac6610be9 0x18dc31a464b8cc2 0x183e31b860e8c6b) (w 0x18aa30cc6370c31 0x1c4c00b462b8c6e 0xcbe19780168c6f 0x5a163c2c7002d))))) (q (q (q (q (w 0x1a8400b42c38586 0x194e38880168ca3 0x5a15cc2b9002d 0xb2400b42c5858a) (w 0xca619480168593 0x5a19ac335002d 0x1c0400b465d8da2 0x199638f80168cc3)) (q (w 0x5a333c723002d 0x1c1400b466f8e2e 0x19d638680168ce7 0x5a33bc709002d) (w 0x1a0c00b46a18dd2 0x5600a8338802f 0xce2341c6a50671 0x4419c400b8016))) (q (q (w 0xce635d86828023 0x194231bc6bb0c6d 0x1ae432946518266 0xae635182b88ca7) (w 0x1efa164c1430591 0x4ec327468384c2 0x12d609d84b48c9f 0x198232ec69b0cb9)) (q (w 0x1b1c33246618d52 0x199e36586668ccb 0x19ca337c6bf0cdd 0x1ad433a46738d5a) (w 0x19de35886768ceb 0x5a350c69f0d41 0x214412b40178cf6 0x1a962b382328cf7)))) (q (q (q (w 0x203235dc9050b51 0x8c40a4821d0436 0x5438d46d1846a 0x1ba63b3800b0022) (w 0x1c0637b852d0de1 0x1c163ee8173058d 0x64a384c17509c1 0xad2386c20700c2)) (q (w 0x83c15a47119266 0xac2389c2b11262 0xc411f47118e22 0xe941d1880a8e2f) (w 0x1c8e3f082308e3f 0x16fc2dd81d50f9d 0x5940b3880c8f7f 0x1f762c985d08f9f))) (q (q (w 0x1f860a281630319 0x2036109820f037d 0xc923edc4610fb5 0x3e2428c381070a) (w 0x141c2ac4933816e 0x4d40c649498a0a 0x2034349494b826e 0x180a4a6c6c30ece)) (q (w 0x147a001c0d70006 0x94a301c64b0cd6 0x254612d894f81c6 0x4844264953843e) (w 0x255e230849c92ab 0x96c42949598846 0x25762cb85ba92b7 0x257e2ec848d0fb9)))))) (q (q (q (q (q (w 0x1f024abc42712ad 0x12143744961889e 0x258407183e50916 0x17124b1c3ad07de) (w 0x199a491c5571246 0x25963b7800b0022 0xefa4b3c5d90fb9 0x164414d49698842)) (q (w 0x14b4266496b8c6a 0x25be12d82ac92db 0x12824b8c25b04a5 0x3843e24973870a) (w 0x25d628585a28f8b 0x169a3e8c0e10fa1 0x25e614089778b1a 0x25ee0f381e90b8d))) (q (q (w 0x25f60f381e90b95 0x3e24bfc5d90f85 0x187432a49818156 0x1c541c6c38d0cab) (w 0xbcc1f149838ec2 0x87c12d8240930b 0xeb41f783e4930f 0x39406e86649313)) (q (w 0x25d628289749317 0x3e24c6c04109a1 0x13324c7c05f017e 0x261a4c8c36106ce) (w 0xfc4c649938526 0x265609582b2931b 0xa4c42949978d2e 0xa6c2e3499984b6)))) (q (q (q (w 0x26762b885ba9337 0x267e28585070b89 0x26863b985d90ee9 0x16da4d1c2f309bd) (w 0xd7c2e249a58a2a 0xb0a4d3c467093e 0xfbc3dd49a9806a 0x1b1c47047bb875a)) (q (w 0x4f44d448e18526 0x26ae07182589353 0x171a4d6c4670b91 0xb0c1e649af8b22) (w 0x26ce00a82c49363 0x5400580110ce5 0x3243f649b58e7a 0x26e61d183bc936f))) (q (q (w 0x26161f783ad1309 0x16e24ddc64705d1 0x10e424e49bd8b2e 0x119c230864a937f) (w 0x119c230864c9383 0x1dbc00a89649387 0x2716246873492cb 0x271e1d683f10795)) (q (w 0x8fa465c12b1195 0xfaa4e4c141027a 0x270c2e249cb85c2 0x1cb44658684939b) (w 0xbd44d949cf8d52 0x4433749b385da 0x1e624e8c763002a 0x162c2d14799875a))))) (q (q (q (q (w 0x275624583e293a7 0xc6618c802b0621 0x9024ebc0c90799 0xed416347178e2e) (w 0x276e1b8854a93b3 0x127a4eec48d0ba9 0x10c17449919322 0xb3c31e866a93bf)) (q (w 0xd6c26649e18a3a 0x26464c889e386be 0x279604980250121 0xeda4f3c16f04a1) (w 0xcac22a49e9814a 0x19a428e445588b6 0x24c012807888b7 0x34412b40258122))) (q (q (w 0xe3c257451d82c6 0xb41a9807893d7 0xd4e046809303a6 0xf424f6c5e3127d) (w 0x12402549ef8896 0x27c62ed85808097 0x2262388c5d90e21 0x17842c049f38bb2)) (q (w 0x27de1c4855c93eb 0x1f124fcc52d0b95 0x92427049fb88ba 0x37c32e424989be) (w 0x32c42e49fd81b2 0x28061d683e693ff 0x1972501c2d507a1 0x236a502c0cb0192)))) (q (q (q (w 0x24ac43a4a0782fa 0xddc2a44a09843e 0x27cc3ee891509ae 0x24d41284a0b84a2) (w 0x5fa49ac17b0a7e 0x13c32e4a0d809e 0x283e12982510136 0xaba508c5330b89)) (q (w 0xd941b54a1383aa 0xdae27d857e86cb 0xf22293c4fb0a4d 0x13ec4a24a15875a) (w 0x4ac40682ac928b 0x28661fc84d8942f 0x16fa501c3f91405 0x4c43894a1b8896))) (q (q (w 0x28060728a008e27 0x12a250ec0df04a9 0x11e41c784a70556 0x100c20483be943f) (w 0xafc06083c09443 0x2ec1e04a238576 0x15e2512c2bb057e 0xafc1e04a27896e)) (q (w 0xcc1e54a298576 0x4940794a2b8792 0x4942504a2d8176 0x28c605c80f2945f) (w 0x13ec2be4a33824a 0x14f417784de946b 0xafc15e88068a7b 0x28e625b89a2946f)))))))) (q (q (q (q (q (q (q (w 0x28ee15f82bd07bd 0x174a51ec1db02c1 0x123c2e94a3f8906 0x290e16a84c49483) (w 0xf9a512ca250dfd 0xf92522c3e506e6 0x288c37f4a4787e2 0x292e29085be9493)) (q (w 0x1c82526c2690481 0x28dc3834a4f946e 0x294e278857c94a3 0xf9252ac44907a1) (w 0xfc452bc3e300a2 0xfdc2be4a59875a 0xafc15e83da94b7 0x1400680cc94bb))) (q (q (w 0x16061348580801b 0x258252fc2d50979 0x21024b0c3ad07de 0x10740804a618252) (w 0x48424e441d8b2e 0x3343f64a638842 0x299e24587c494cb 0xbdc25b817709c5)) (q (w 0x105620c841494d3 0x24da20cc3950951 0x120c2564a6b8a5a 0x29be05d887294db) (w 0x1fb20f0c1e10a51 0x12dc2604a718762 0x29d624084a894e7 0x107a53bc5e306d1)))) (q (q (q (w 0x174a53cc4750b32 0x29e253dc36f06e2 0x295c1624a79875e 0x29fe2b785b694fb) (w 0x2852540c14d0325 0xecc1f24a1585aa 0x130451e84bc9507 0x5d40d04a3d8ae6)) (q (w 0x2a162bb82588343 0x2a1e22e837f0959 0x25b616082bd12d9 0x15ac544c21904b1) (w 0x2a362bb82529517 0x1e4a547c44b0791 0x952548c44b0bae 0x1fac1294a9382ea))) (q (q (w 0x284e50987c2952b 0x13520ecc1d902c1 0x175412c852b02c6 0xb0415e856d0aea) (w 0x2a6607e8278952f 0x2a6e12e8157102d 0x1c0c3d78a4f0e0d 0x1bfc1f783c707f2)) (q (w 0xf1e4c980ab1452 0x201c22e89670e41 0xfe4381870707b6 0x1bfc15f82bd07de) (w 0xf1e1e386e71446 0x89c3fd81590571 0x34412986830aea 0x98415f82bd07be))))) (q (q (q (q (w 0x4ac04a4a2989fe 0x1c340ff8681149f 0xbc277834b031a 0x76c0b08715101e) (w 0x1c3c3fd84bd028a 0x1c2a340c6cf05aa 0x2a1254bc4b7152e 0xd4434083cf02c6)) (q (w 0x58440780310052 0x1c3c3fd84bd03b6 0x962340c94305aa 0x58c29588139026) (w 0x13cc38584d1099a 0x1c8454b868109ce 0xf6c40380d108ba 0x1c0c3838a2907be))) (q (q (w 0xafc15e83ef07f2 0xf1e51283c70582 0x1982340c0690625 0x1cb4008800b002a) (w 0xf9417d89d8944b 0x7d42a549d987d2 0x55c110823e9453 0x1f2610587c8950b)) (q (w 0x2a5e1a384030649 0x5a254ec03502c1 0x2a7e26684d103da 0x2492550c4b70f69) (w 0x26c08c49258722 0xe3c1ca80108233 0x1d8c00589d09547 0xc4013819a93a3)))) (q (q (q (w 0x149629284c28337 0x1f02550c4f51541 0x72c2d44aa58892 0x7ec1bd8548954f) (w 0xa14553822e9553 0x2aae1ad82ea954f 0x15aa556c4650f09 0x26c3284aaf873e)) (q (w 0xa4c4324ab18482 0x21d4504809b0ca2 0x3643284ab384be 0x2824559885d156b) (w 0x2ace12f8875043e 0x2154027815f1569 0x22fc07186aa90ab 0x26c32880cb0d4e))) (q (q (w 0x2acc36288550156 0x97c10f8251009e 0x14b426746ab90ea 0x4dc27986bd0d66) (w 0x94a42ac4e70276 0x21d610f8a1d009e 0x12e421087f50af1 0x90c13d84bb079e)) (q (w 0x194406483b10482 0x1a9c12d821f10ea 0x1e661f787988973 0x32c10f825b10b9) (w 0x12e635384b90feb 0x5bc0cc8291047d 0x96c12886b70266 0x4844114199843e)))))) (q (q (q (q (q (w 0x1abc21884a10b52 0x81c2a9867911fa 0x7c44a584cf0aa2 0x13cc35e86b302fe) (w 0x4cc09b81990d32 0x12e4273813b0d6e 0x87c12d8251009e 0x66642a86c91286)) (q (w 0x225225cc7171561 0x55c4cc48238242 0x87c2ec8a0a90eb 0x66612d81990d8a) (w 0x6660cc88550d91 0x1c5a42ac25d0f01 0x13c0b786510522 0x4cc42a809b04a2))) (q (q (w 0x2a6c12e821f0d6e 0x282e16a83ce912b 0x240435387f10842 0x1a9e13d89930d8a) (w 0x1af2475c17b11d5 0x1abc21c85a90aa2 0x1abe35b813311fa 0x1b242c48aaf0d4d)) (q (w 0x9ec4c986c50d5e 0x252c10f81390482 0x4d40c780610cf2 0x225434c813b099e) (w 0x244c0fe413b826e 0x5ec09d86b283fb 0x7fc030867903fa 0x4d409b894b031e)))) (q (q (q (w 0x4de44a8699043e 0x4dc27688eb0d65 0x1aac360821f1226 0x4de44a86990332) (w 0x48c411808b0cf1 0x1944016802701e6 0x2ac0fb81f102f2 0x1e0409b809b01a2)) (q (w 0xb612d821f04a2 0x117409bc0e307d5 0x87c06f84b88277 0xb435b829104b6) (w 0x1ef41ee402d8266 0xb601689428267 0x21da0bcc4fd0afd 0xfbc3f6419982b6))) (q (q (w 0x15cc3fd41fd875a 0x55c27f890c8973 0x19e622e88d48ca3 0x1a662c484650b89) (w 0x26da353c3f307c9 0xa2c54246ab8762 0x48c07c46af84ce 0x1ade05c82328d67)) (q (w 0x15f61fe85db0af9 0x94235ec34b0635 0x9942c146c1844a 0x1b2621789728d8b) (w 0x1ada0bcc26502f1 0xb434e81350272 0x4d610688d2805b 0x201a09cc36f0961))))) (q (q (q (q (w 0x8364d3835b0ac2 0x1eda34ec43109b5 0x112c50c46b7896e 0x193e160864e8f6f) (w 0x782160c2c10969 0x97c50441e186aa 0x12d61d68a4686ab 0x2a5a3dec3ef1429)) (q (w 0x13d435b48238a0a 0x22561f98a1e8d6f 0x1c4a301c5050c05 0x1f9c38247138bc6) (w 0x2662382c8dd07ce 0x10bc192414f829e 0x16c0c748fd8846 0xb42f4490d82ce))) (q (q (w 0xea406983de8bd3 0x25ce2c985789297 0x202a4dbc0d307b9 0x1e141ed80d305c6) (w 0x197c237480b805a 0x10a41de446f8c42 0xb42fb85e9064a 0x10ec42783bc9413)) (q (w 0x28760e1814c942b 0x440058015002d 0x4e42554a1f8d1e 0x291e13082568273) (w 0x102620284090931 0x2a160f281ed0ab5 0x942508c5611421 0x71c3014a9782ea)))) (q (q (q (w 0x21c2557c5570ab6 0xb5c340487185e6 0x163c23485c48d03 0x2ace32382ea9563) (w 0x1e2a55ac9690951 0x175c3ee478b8436 0x2ade2b983ce8baf 0x2ae624f833f0939)) (q (w 0x1b42474c02d11d1 0xb43e746d1805a 0x17ae01685ea8f9f 0x1c7a2f6c02d0bd9) (w 0xb42fb471f805a 0x17be01685ee8bef 0x188a2fac02d0be9 0xb43124623805a))) (q (q (w 0x187e016861e8c4b 0x186a2f9c02d0be5 0xb40d6461b805a 0xe0168002835b) (w 0x28e2016c02d0f95 0x13d427047cb89e6 0x6fa51cc4b702ea 0x15c42cb825502de)) (q (w 0x18c2f585fa84ab 0x52c2fa860c8bf7 0x187c30a81689577 0x2c0088676957b) (w 0xf9255fc74b002a 0x5c2560c3b501ba 0x106c0804171827e 0x7c55d4ac3814e))))))) (q (q (q (q (q (q (w 0x1bf255dc22f0462 0x169c2b185890462 0x214e12e8852958b 0x5de0bb82fb09c5) (w 0x2b1e231845f0c99 0x95c129816f104d 0x10fc06284da904f 0xf4401383129593)) (q (w 0x144c2dc4acb85ae 0x10c41df4acd8a1a 0x10c42df876a959f 0x297a568c50d0842) (w 0x2b4e288850d09e6 0x131256ac4650f05 0x138426f819505fe 0x656288850d0a1e))) (q (q (w 0x65436e84ef0ec5 0x17c40c6419589ce 0x138426f816305fe 0x17c6288850d0a1e) (w 0xbae326864305d5 0x22a256bc4e90ec5 0x143452f48a98252 0x49c4334a5f8a22)) (q (w 0x2b6e46e863695b3 0x26ea56ec16304a1 0x133c26885f70a5e 0x16c1e08565074a) (w 0x26ee275870f0fb2 0x2ac06282470de9 0x1b7416a872d1376 0x6c26182cb0ec6)))) (q (q (q (w 0x14340c68191028a 0x1b743b184eb0a22 0x26d40728ada9377 0xb6439680c50fb2) (w 0x1bd416a83010616 0xccc19684bb12b6 0x2b72180c2cb066e 0xc0425f8a9d043e)) (q (w 0x95c288850d036a 0x37c31b430182c6 0x6d40b089870136 0xe2a25dc16304ae) (w 0x11ac1a086558caa 0x4cc2ad8ab108ca 0x1c3c281852d123a 0x1dac10c8800930f))) (q (q (w 0x261c3b785d904a2 0x38c39e825701a2 0x13ac25d815f0dea 0x58c36e8257010e) (w 0x14340c283010986 0x21e36e87630a22 0xb5439680c501e9 0x514261895b0dea)) (q (w 0x95c06880870326 0x14340ff89bb02c6 0x6ec0da82170a22 0xa8c36e876309d6) (w 0x9ec4a340878552 0x173c3b743018fe2 0x144c21883010977 0x16da180c72d0a1e))))) (q (q (q (q (w 0x1244180876b08a6 0x143419b832d0a26 0x20062878a3e8603 0x8642b38add099d) (w 0x20043b7852d0462 0x13ac14986f5018a 0xcb422c498784f6 0x2a1c2e249bb866e)) (q (w 0x1dbc29685890ab6 0x261c3b589bb1002 0xc043a581310562 0x2092180c72d09d6) (w 0x1e5455883bd0042 0x14b438785030742 0x261c1f989b4930f 0xd7425784ad0842))) (q (q (w 0x171428b837f08ba 0x14b42c4891d0ab6 0xccc19688010ede 0x1b743b184eb066e) (w 0x16c17448018e5a 0x190c0b2819109a6 0xe0423089c3005a 0x171428b851904da)) (q (w 0x24743f886990ab6 0x140c296858914d6 0x12ec4c3c4eb0e1e 0x1dac4008abf15a2) (w 0xc04153829d159a 0x143c28981ff0e5a 0x85c19b8333065a 0x1b743b181bb036a)))) (q (q (q (w 0xb542614301810e 0x2006288850d0977 0x2a1e28785130b9d 0x158c1c285ef1399) (w 0x8bc2ad81670166 0x6455f818d046a 0x9ec37a81610896 0x6d456682930b6e)) (q (w 0xcdc199832d0a26 0x13ac387850d0a06 0x273629681450dba 0x17142ad8493130d) (w 0x261e2c4852d09d6 0xdfc568c3f9095d 0x4c42e2855b08ba 0x2b6e3b585890ec6))) (q (q (w 0x1dac56d8987157d 0x2a1c3b7852d139a 0xcb40ff83011002 0x6d410b83370666) (w 0x1b743b184eb0376 0x1a6439e4087810e 0x261e28c802c8603 0x27361288a0d04a5)) (q (w 0x297a506c261010d 0x282a56dc72d09fe 0x227c24f4add8156 0x177455f83890252) (w 0xccc10a8a1f150e 0x21c3b1832d066e 0x8c256fc5130a1e 0x238437a80b91136)))))) (q (q (q (q (q (w 0x144c2dc889b84f6 0x2b863b5850d0376 0x16f455f84211151 0x144c57082a30bc6) (w 0xccc10a8a1f0a1a 0x1dac296832d066e 0x2b7c3b780870ec6 0x2afc1c487b295c3)) (q (w 0x85450f81ff0bc6 0x14b419683370666 0x2b7c3b780870ec6 0x193402185ee95c7) (w 0x10341c184cf099a 0x159c10e807300e2 0x8c4086810b0f66 0x108437a80b90246))) (q (q (w 0x16e42db827b11c2 0x143428181bb0a26 0x2b84571876b0e1e 0xccc10a8a1f03fe) (w 0x1dac296832d066e 0x1dbc043876315ae 0xff4229407195be 0x161419b832d07fe)) (q (w 0x1c43b385e10b6e 0x283428685130ed6 0xc0455f4071810e 0xcb42c283ff07ee) (w 0x1ce29683370666 0x297c09789bb0959 0xdfc1c4874b09fe 0x14b446a87b308ba)))) (q (q (q (w 0x1cc3b385890b3e 0x1d8c5068adf0ede 0xcdc1998215143e 0x1c40ff8087065a) (w 0x1194094849c80e7 0x1cb439e8abf0862 0x1d9c52f89450bca 0xccc19684e709d2)) (q (w 0xe242ad410b866e 0xccc19685e5157e 0xc06085852d066e 0x168441280230469) (w 0x197c23687950fb2 0x1bd40608a210c42 0x13fc52f86510e5a 0x24743d985170706))) (q (q (w 0x1d9c2f3849111aa 0x1434281810b0602 0x16242cf852d0e1e 0x1cc151876f0ec6) (w 0x287c5068adf00e2 0xcb40ff8087042a 0x1d5a038c3370666 0x8d2039c07114a6)) (q (w 0xffc03940878172 0x13dc124874b0bca 0x1c43ab85110a1e 0x42e569872c80e7) (w 0x12bc22e83db0742 0xb8410b839b0262 0x6d427084df02ea 0x14444d1873d0376))))) (q (q (q (q (w 0xa8e03887570a1e 0x137c170881b0215 0x1cf428985cf0ede 0x1d5c28785111346) (w 0xcdc1518abf00e2 0x1b72151c32d0666 0x7fc27081750be2 0x1d5c0ca850f0a22)) (q (w 0xa8c039876700e2 0x656030819080e7 0xa8e03884f30ead 0x17dc559407380e6) (w 0x112c414876a8603 0x221c12c432d8842 0x10a421886548667 0x21ba19bc70f0a06))) (q (q (w 0x1bd4206c2191012 0x225c068894304a6 0x1cf42868ad30e5a 0x143c26f82e11346) (w 0xa8c03982a90a22 0x1c22038c0710eae 0x16da039c50f0a22 0x2b32151c50d0a26)) (q (w 0x13de3b581bb11c2 0x161625f8a9d0979 0x17c6288850d036a 0x1cb2328c3a90ad5) (w 0x1c7c1de465f877e 0x1c3c28184670926 0x143c289889e8e13 0xcc04e82c49013)))) (q (q (q (w 0x144428688209037 0x112c1d68a2a9043 0x227e2878a38910f 0x17524ddc0790119) (w 0x2836287851308f6 0x1f3a529c0e304ad 0x270a52fc21b043a 0x38c1f44ab38bde)) (q (w 0x2b7e16c831495af 0x2802570c4830ba9 0x2b8e1f7817f00a6 0xb2572c0c50e45) (w 0x9942f84ae78a62 0x17c2457c8af0be3 0x16242d245f184d2 0x15fe457857e95d3))) (q (q (w 0x14b42f086990ed5 0x17943a582490eae 0x1dbc3b185110a1e 0x1cf22bfc57f0bb6) (w 0x15fe2f8857f128a 0x185a2f8c39f077d 0x49407c46178bea 0x15fe27d857e915f)) (q (w 0x1bd2575c183099d 0x11744794aed917a 0x2bc6136802c95df 0x582579c27b0f35) (w 0x38c4c44af58062 0x25c03e863695ef 0x18de38f83be812f 0x171257cc21b045d))))))))) (q (q (q (q (q (q (q (q (w 0x12a257dc4670a6e 0x17da57ec47d07da 0x17c02d8093012e 0x25e038870f00ae) (w 0xf6a459c3f31165 0x197a508c35b1422 0x2e42db84210896 0x1bd45668af30ad2)) (q (w 0x144c2cf85e309ee 0x9b449b465f8a1a 0xe8c4484acd805a 0x224613685a1005a) (w 0x7240c98061066d 0x1c3c2818429005a 0x3b40c94337867e 0x1cf416581450fb2))) (q (q (w 0x13cc4d184bd097e 0x2bfe288850d0a1e 0x1d8c2778ad30e5a 0x1daa580c57f0ece) (w 0x1d2c581c65f1202 0x3b40608a80960b 0x26e451086070042 0x1c3c281802d0be6)) (q (w 0x16c07686369373 0x26e40f5819100be 0x9b42ac85190b42 0x13bc38785030b86) (w 0x18de2bf87670ec6 0x26e636e8b010ead 0x197c3b586371609 0x25a31bc35d0e96)))) (q (q (q (w 0xe2c04a865b005e 0x64c02b80610d1e 0x18dc3968801028a 0x29ac28b837f06ba) (w 0x14b448e88d50f66 0x1dac2c480711372 0x1d9c277874b0cbe 0x48436e87630afe)) (q (w 0x10a421d8af0812f 0x14cc2a885a30b4a 0x1c3c28187830b8a 0x2ec51046378b12) (w 0x140c136865b805a 0x41c2d149b98e1e 0x24044dc89370aa2 0x80410186370b12))) (q (q (w 0x1d8c3a5865f0ed6 0x2bc63e5873c9503 0x168a583c50f08d6 0x2a04584c5170876) (w 0x1dac2c48637160e 0x80c100874b0cbe 0x1d5c08587570ec6 0x24064dc89008217)) (q (w 0x8043a5865f0ed6 0x1bd24dcc7630406 0x60c4378a8192a6 0x1cf426684d30ace) (w 0x14b44dc846b06c2 0x1dac2c488d514d6 0x1d9c277874b0cbe 0x280a4dcc7630afe))))) (q (q (q (q (w 0x8f637a896f047a 0x1fc421081050da2 0x1b74038870f0a06 0x2c2e39681210e96) (w 0x9b4436c61b10d9 0x24342818b0b161b 0x1cb440086dd028a 0x29ac2ab85171372)) (q (w 0x197c3b5810b0a5a 0x15fc3b384ef0e96 0x1b7404b82030402 0x41c2d2410b8ec6) (w 0x25c08585550b46 0x1d2c32f876b0b12 0x224458140978ec6 0x1e0c38785030a32))) (q (q (w 0x16242e285330a6a 0x42e3b1865f0ed6 0x16942ae826d066d 0x1d9c3b184ef0b46) (w 0x145c08543378afe 0x171429a8533066e 0x197c3b585890f06 0x25e432d410b8ec6)) (q (w 0x146429a8b050b42 0x1c3c281855d0ab6 0x1d8c277865f0ed6 0x1d2c085857f0ece) (w 0x2246030838a866f 0x196e38785030cb5 0x282437a80af077d 0x16c097896f0e3e)))) (q (q (q (w 0x9b432d81eb0322 0x24dc582827b0b42 0x1c3c28185190a9e 0x1d2c32f876b00e2) (w 0x15fc3b3876309de 0x196e21f85a28b43 0x1dac2c483370b42 0x1d2c085898f0cbe)) (q (w 0xd74299855a866f 0x168458483368b43 0x197c3b585890216 0x15fc3b384ef0e96) (w 0x2b4c3ab410b8ec6 0x1624486c8d5066f 0x26e63b1865f0ed6 0x14b419b4b038e5a))) (q (q (w 0x2e40a643378ec6 0x224407c8193003e 0x208c310860f0cae 0x2c1638785030806) (w 0x2002584c50310d9 0x2c240f5818d028a 0x156c58287f104da 0x146428b8337126e)) (q (w 0x1684396865f0ed6 0x1d2c04b810b1606 0x15fc3b386dd09de 0xa2401643378ec6) (w 0x100c29a833f0502 0x168c2d285590aba 0x42c58185a1066e 0x1dac2c4870f0a06)))))) (q (q (q (q (q (w 0x1d9c277874b0cbe 0x25c36e87630afe 0xef405885e88217 0x15940b38421156a) (w 0x134c1cd88b307e6 0x2c1c39e8757099a 0x24dc480846b06c2 0x4c438785510a2e)) (q (w 0x18dc22e82070d1e 0x197c3b582030402 0x1d8c2bf876709de 0x1dac2c4898f0cb6) (w 0x8f2140c74b0cbe 0x9bc4008145045e 0x1fc42108403005a 0x804038870f0a06))) (q (q (w 0x81c34781310406 0x145c04b82810e5a 0x42c2a885c5126e 0x1d2c32f876b0b12) (w 0x140c58687630dba 0x154449b82030402 0x1d2c32f876b0216 0x260211ec6dd0ec6)) (q (w 0xfb426987ed030e 0x2c1c39e8757075a 0x171411e846b06c2 0x197c3b585890aa2) (w 0x15fc3b384ef0e96 0x42c140872d0ec6 0x12a20c3c6dd012e 0x26e422e83f90736)))) (q (q (q (w 0xa043968187065a 0x42c103868f0262 0x1d2c3b186dd012e 0xefc05f8824812f) (w 0x17142b0858f077a 0x12641c283810a9e 0x42e3b1870f0a06 0x6420c3c52d0ead)) (q (w 0xec0c6423d83d6 0x20940e587090326 0x119c43383850c06 0x4944ac898f1106) (w 0x1d8c277870f0a06 0x25a01dc57f0ece 0xa0604b849f024a 0x2ac06089930de9))) (q (q (w 0x1282196c4950786 0x2abc1a2832d068e 0x1554140846108ce 0x25c387803b0aa2) (w 0x1d9c3b186dd09de 0x16f201dc76b0afe 0x127c210854f1136 0x14340dd8513093a)) (q (w 0xa063b581250ec6 0xcb625084210f79 0x73c0e680ab0219 0x124c30183ef0fda) (w 0x494387832d070a 0x1cf41d6846708c2 0x1cb43b1828108ca 0x220a01dc0970076))))) (q (q (q (q (w 0x13bc48e875715fe 0x4363b1857f0ece 0x1d5c086846515e1 0x1d8c277850f123a) (w 0xb2086c57f0ece 0x154c2e2858f0b22 0x1c3c28183850702 0x73c092849e839f)) (q (w 0x1d8c08682030402 0x14b43e58756839f 0x1d8c277850f0aae 0x2a02140c57f0ece) (w 0xb44d7826d0f16 0x1cf414083850aa6 0x73c230846708ca 0x140c08682010406))) (q (q (w 0x1892086c7630e1e 0x214411a88ab028e 0x255c05c85630436 0x9ec47086f515e6) (w 0x127424f84210b7a 0x143428181bb0a26 0x1dac09287630e1e 0x119457b873c8377)) (q (w 0x1cb40dd81cf88ba 0x1b7404b803b021a 0x128458081868077 0x1d9c3b184ef0ab6) (w 0x2654347410d8afe 0x179c038810d0712 0x9ec24885c10b3e 0x15fc3b184310fe2)))) (q (q (q (w 0x8042a88acc821b 0x42c2308467021a 0x1c3c28184310fe2 0x42e3b185170a32) (w 0x73c2c4890d0ec5 0x162441f810b0e5a 0xee36e80970076 0x1dbc287851315c1)) (q (w 0x42e3a5803b012f 0x1dbc28785130ba9 0x2a1a086c45d0076 0x6ee3b781878bb2) (w 0x73e3c280e70f29 0x223c0e789dd0e79 0xa0628785130862 0x2142196c1250215))) (q (q (w 0xcde24e849f084a 0xec3b781870ed5 0x34c06a85f68077 0xec19689be8aa7) (w 0x169201dc10d0216 0x1dba085c58d04fe 0x28e43ab410d9012 0x13a40398756865b)) (q (w 0x112c151407389ce 0xcb6296832c8547 0x1d8c2bf80730ecd 0x23ec07940738076) (w 0x2bcc09082190aab 0x1c413082af056a 0x1bd439680c10076 0x1dac2f184f70546))))))) (q (q (q (q (q (q (w 0xcb42e542a38e96 0xcb63b1803b0a1e 0x227c3ab8909012d 0x1d8c151874b0076) (w 0x13a44d18756812f 0x1d9c288850f09ce 0x227c01d44f78afe 0x16860e385568b1b)) (q (w 0x5a430c88510ab6 0x13340f58043157a 0x157c2c78591099e 0x16343ab88d50a5a) (w 0xec0c0870f0a06 0x1ce3b1809700e6 0x1dba281c2cb0fb1 0x1dac287807313e6))) (q (q (w 0x18de217802c8c33 0x18643b5832d0375 0xcb656d803a8377 0x6ec039876f0502) (w 0x73c4474073812e 0xec39e8adb0862 0x1dbc4ee81bb012e 0x143c28980730f06)) (q (w 0x10e444240738376 0x6ee13082b4812f 0x134a086c4650219 0x94c0b185771396) (w 0x1d5c0718a470a5a 0x61c39e876f0b1a 0x117401d810d04c2 0xa8c3b5876300e6)))) (q (q (q (w 0x3043ec873c821b 0x1bd427b872d0596 0x1d5c4108ad3097a 0x143408684e709d2) (w 0x1d8c2bf87670a22 0xe6c256410d8076 0xec0558a9a830f 0x1cf41d0810d11a2)) (q (w 0xab2140c32d0dea 0xcfc2ab42998532 0x1dba151c5170b46 0x4bc14c432d8baa) (w 0x1c40de81b504c2 0x4343a5859f0076 0x2152038c2810456 0x1c401dc03b01c6))) (q (q (w 0x6f60718902836b 0x2bb2140c27b0fd5 0x6d60868589036a 0x1d2c039845d0379) (w 0x6d603881b50e5a 0x1c40da8a0d0edd 0xec39e40718e96 0xcb4038807308ca)) (q (w 0x1cc22e850f0a26 0xcb4450810c8077 0x1cc22e850f0a26 0xee01d86f500e2) (w 0x134a038c3a11429 0x157c267407382c6 0x6d629688d5021b 0xa660f581ef099d))))) (q (q (q (q (w 0xcb602d80d501e9 0x156a19fc0430321 0x175a27bc36706ba 0xb941ef450d8906) (w 0x15aa287c5530bee 0xd8c4794407880e 0x144e23583db0a23 0x5b22bfc1eb0319)) (q (w 0x16360c7819303ca 0x264c4cc8031019d 0x3cc2a988fc8c33 0xe841df849508c6) (w 0x1a3e06985e88cbf 0xf6c36ec2bd01aa 0x69c0b646f58686 0x163450e814d0322))) (q (q (w 0x1c3e149896e8e13 0x58c396c25b04ad 0x1cf600e8023031e 0x3441df83c10dea) (w 0x1d2e05d83a10f0a 0x34c3abc2bb0bd1 0xcb4068873d0ec7 0xe841df83c10686)) (q (w 0x1d9e2ab87608e7b 0x141c31d86590716 0x125441282cf0a0a 0x3cc1b0805f00c2) (w 0xd0c39e83df01ea 0xefc1e08a210576 0x196605d874b0742 0x209239ec01d0bd1)))) (q (q (q (w 0xf7c07a8361003a 0x125400e80f88e97 0xe841e083bf0cbe 0x1e14510874a8cbf) (w 0xe841df83c10686 0x1dbe06889428ed7 0x1b6c36788018ed6 0x1bf232cc0bb0cb2)) (q (w 0x202637d86ef0a1a 0xefc1e086f50f09 0x41c11a46f58742 0x219e00a86a09043) (w 0x1bd2442c1ef0535 0x11dc43346f58176 0x94256837900fa 0x24ec33f85210736))) (q (q (w 0xacc14a81610246 0x48437786fb0bc6 0x108441083798076 0x8c0c988bf03fe) (w 0x263c1df83c10596 0x1bd400c80bf00be 0x1d2a37ac6590742 0xaec19686f30ec6)) (q (w 0x142410e856a8ec7 0x3d43b5873d0a16 0xaec196868e90cf 0x2884196876310ce) (w 0xefc1e083430576 0x2ec37a86590742 0x6445f83788d1f 0xefc1658421131e)))))) (q (q (q (q (q (w 0xf04011819303fe 0x17c32c83a1017e 0x2a2443743798d1e 0x3440c7816306f2) (w 0x17c1e080f50046 0xde61d0868f017e 0xef424d833d0bd1 0x183438482e311fa)) (q (w 0x154c2f685f50c26 0x21fc05f80e701d2 0x1e1406a80d30de6 0x20b41d083db057a) (w 0x2ec32f40e98742 0x196407486e70de6 0xe841bc882d06f2 0xde61a186dc81d3))) (q (q (w 0xacc3df884704b1 0x208224dc03b0bc6 0x1cf407c83790046 0x1e141ed80d301aa) (w 0xefc1e083430d9e 0x19641d086cd0182 0x208444e437981d2 0x17b62a9801d0046)) (q (w 0x203a309c0c10d9e 0x12b42b68395061a 0x177428685d10956 0x184c192846b0dca) (w 0x1174510876b025e 0x1b6c36786d706f2 0xf041a182cb0842 0x3a436680c1077e)))) (q (q (q (w 0xde601d86590742 0x21e41b181ef1125 0x9ec3d286e50b8a 0x21bc11a85630436) (w 0xf6c37186dd0046 0x197c21184310f0a 0xf04210834306f2 0x1b3c36d80c1077e)) (q (w 0xe8432c80e90d9a 0x184e103838a86f3 0xade14985e3056d 0x196617181650059) (w 0x6d2347c36305d5 0x5f427146dd9236 0xd6c1b185568deb 0x126e4ce849a8e13))) (q (q (w 0x172202ac07d00a9 0x187a3b1c59104da 0x1932410c2030402 0x2be2433c43b0852) (w 0x184c2ab489384fe 0xf041a185e88c27 0x1ebc3a8489b877e 0x1bf244fc7530dde)) (q (w 0x1d4a455c77b1326 0xbc0ec48fb8fba 0x133a480c4c303b3 0x178c3a947cf8f9e) (w 0x50409f82509207 0x240e2ec8902921b 0x246e0a382830469 0x26063a889990ddd))))) (q (q (q (q (w 0x11ac3a8890311f5 0x183247dc45d08c6 0x1bf24cec2cf0c7a 0x15b425e49a38fba) (w 0x1bf42ec89a29373 0x272e29181609347 0x1f8a0dfc03b037d 0xec33d47e38076)) (q (w 0x203e01d880e8cf7 0x24c2148c03b0521 0xec40849318076 0x2e01d800a9023) (w 0x20323dfc03b0f7d 0xec008480d8076 0x5601d80148023 0x1c42465c03b1195))) (q (q (w 0xec4d947118076 0x277601d8a169367 0x1f22389c03b0e25 0xec55147c98076) (w 0x5c601d8170941b 0x952413c03b104d 0x25d43b4403b8076 0x5360e5814c84ab)) (q (w 0x1a8250ac1ff0559 0x6040744a178016 0x7b40f5893681d3 0x28764d186fa83db) (w 0x2c00a80110ce9 0x2a0603683129443 0xad4158828b0f91 0x17743a64a878bba)))) (q (q (q (w 0x2a8e41586fc9537 0x285e00a8011142d 0xac235dc2cb0d75 0xa343e44ab5825e) (w 0x2c00a865c959b 0xadc35787c895a7 0xa343e482b4856f 0x43c13c4adb8562)) (q (w 0x43e41381bf044a 0xde24c6c98d153d 0x13d45394a9f84ba 0x2b8606286fa94e7) (w 0x90a576c0c10ddd 0x1bda578c141027a 0x2044e84af38182 0x2be619e860295ef))) (q (q (w 0x2122429c15710a5 0x1b1c5434aff8866 0x134c3a34a878f5e 0xd9c128816302ea) (w 0x10f4383846f06c2 0x2a7c10f88490806 0x2c0657f80e90dae 0x2a1c10f81210aa9)) (q (w 0x23341bc8a9f0176 0x155642484211602 0x1bea543c1751551 0x2bfc37788cd0bae) (w 0x1d1a2aac45d0aaa 0x3042aa4b019542 0x2c0c511865e9607 0x23ec2374b038aaa)))))))) (q (q (q (q (q (q (q (w 0x2bb41e083430e0e 0x212420183a11606 0x23ee46685550456 0x2c0e37186830cc9) (w 0x291c3f28a870ba5 0xf7c06887e58bba 0xe84511846f06c2 0x23ec248840308ba)) (q (w 0x212421e855506f2 0x11be4b386e28807 0x29dc01d809b0c31 0x22ac0a784330ea6) (w 0x1b2c21083b90dfa 0x6ea01dc2610ef6 0x53e55a812f159a 0x30432f87531206))) (q (q (w 0x1b9442482610076 0x1dec365872101d2 0x127201dc403119a 0x6ee01d8433039e) (w 0xabc1058211021d 0x73e39e80f8821f 0xb3a201c0231135 0x3443c04555863a)) (q (w 0x22ae01d87850cbf 0x133c504855f00e1 0x1bc4295801905c6 0x5cc0ba85d50d42) (w 0x89c241825702c6 0x202412983db0ae2 0x1e1406880d501a6 0xe8445586e70dde)))) (q (q (q (w 0x1c61bc81bb0076 0x1c454f88cd1011 0x89c35040718376 0x17bc43387a09013) (w 0x9ec01187a5055a 0x1d1c118823305c6 0x94c0ba82110432 0x1c1c1308a47104e)) (q (w 0x108435880e90dae 0xf6c1d083c11056 0x1e1406880d501a6 0x8ac01d83a115da) (w 0x8ca038c1bb00e2 0x1f920ddc3c10806 0xec3c280d10906 0x2b4a038c07106f2))) (q (q (w 0x1dbc3c244038022 0x1f942198aa28fcb 0x1c401d83a10ea6 0x1e1406888548fcb) (w 0x230407486e50dfa 0x2ad242ac0710076 0x21543bd89031262 0x1e140688a4702de)) (q (w 0xec13087e50922 0x1c436580e90dca 0x2a4c2ba87b48077 0xd6c192407189f2) (w 0x127c4ac8ab90aa6 0xaf423280e7017e 0x201c23287850fcb 0xe8443d83a10076))))) (q (q (q (q (w 0x19d427c87b490ab 0x22ae4c987a090cf 0x2c0a47dc9930ea1 0x27b410f825301b2) (w 0x942123c24702aa 0x91c470816f043e 0x91e07488ab11f6 0x1f1a455c8750f41)) (q (w 0x55433b87c9013a 0x1a0c10f870f0526 0x27635887511302 0x55609e89990d8d) (w 0x1cb40cd809b1605 0xa2c47087c902de 0x2740aa82b710a6 0x233412388ab01d2))) (q (q (w 0x53a04ec37910aa 0x1bbc37d814f8bc6 0x21541bc809d0d3e 0x2761bc8261119a) (w 0x1abc27f87c90349 0x1f24494419b82ae 0x37c33b4247851a 0xb24433428b81b2)) (q (w 0x1cb615d8824856f 0x28e23e3c5350b8d 0x272412caa111ce 0x4fc5234855916a) (w 0x14d42ac4867829e 0x22d6460809c9157 0xeec04e85ed0ed5 0x11ac2348343064a)))) (q (q (q (w 0x222442a82bb0076 0x2a4c35a43bb813a 0x219c3b945ed8282 0x25aa433c0d104c2) (w 0x164443648e183d6 0x17142e5897d038e 0xd6c1b187090ab6 0x219c13086dd05d6)) (q (w 0x3441ed80410856 0xeec01d83a10f0a 0x21541a182bb116a 0x22d60a5823290cf) (w 0x1c43a386dd0e99 0xa6a4b5c0d104c2 0x159c10d88790532 0x18d4405802310de))) (q (q (w 0x1c43ac82e311fa 0x108c02080d10576 0xe841ed82e112d6 0xd0c433803b0f0a) (w 0x98404e83bb10aa 0xab449885e680e3 0x4840ff87d3056a 0xd6c1b1849f0ab6)) (q (w 0x98436e82eb0bda 0x15ec4b5842300e2 0x3441a182bb0b82 0xe841ed804105c2) (w 0xeec42a88670f0a 0x1854326403b8076 0x27401d888880e3 0x133c3aa403b86f2)))))) (q (q (q (q (q (w 0x1424283816302ea 0x86407486db04a2 0xe84284850b0ad6 0x3a436d82610076) (w 0x36438d403b8076 0xffc2c1409d81be 0x239c27040e98a02 0xd6e0ba825685d7)) (q (w 0xe843c287e507b5 0xeee4f3829086f3 0x2bc22c1c8d10eed 0x17b60098009019e) (w 0x160a3f2c9930b05 0x1f941dc809b0c32 0x160e4a183a10076 0x1f9610f83bb1499))) (q (q (w 0x33a1ddc21f0775 0x1f9404d83bb10ca 0xee42f685830772 0xeee05d821f04a6) (w 0x22fc37d85e102f1 0x2ec1dd803b0df2 0x160e0a988768777 0xeec132825d0df1)) (q (w 0x120437443bb8076 0x1f9629688ec8bdb 0x2b1a405c4210f29 0x7d427248558bde) (w 0x21de0f181be90cf 0x134a444c517130d 0x11fc37448bf85ca 0x103c22948d188ea)))) (q (q (q (w 0x11142268a1691db 0x25ae2a9832491fb 0x1ddc460c8c10775 0x2aa42ea497d8076) (w 0xb642624987823e 0x1c8a4f6c4ff02b2 0xffc3624a098046 0x25f64be8a4d89fa)) (q (w 0x2a1e06c80df0cc9 0xeec4be882d0ea1 0x682460c8c10742 0x10a401641a189ea) (w 0x1b043e444298876 0x25f60ba82588877 0x5d43da83070345 0x2a7e440874e9527))) (q (q (w 0x11a4551c58f11a9 0x29a627f8a68956b 0x1d3a566c07f037d 0x167c3d585e308ca) (w 0x2b4e1bd811e8f57 0x16da576c05d0aa5 0x26e629082d31372 0x117423287dd0ef1)) (q (w 0x53e130814e95e3 0x1d3c01d88c10d86 0x164c08748c18076 0x2302087c26115b6) (w 0xeec1d080c110f6 0x35417288c88777 0xf7406886dc9183 0x2c1644087529607))))) (q (q (q (q (w 0x164c2e783770fb9 0x212e094884a960f 0x21ca584c80d0565 0x98c1b54b0b8252) (w 0x2082588c5e1161f 0x20862c681930c2a 0x2032589c3ff1469 0x4ac15882b5051a)) (q (w 0x2c5e2f08b12962b 0x16da58cc91b0da1 0xe4418a4b1b8a42 0x2c7e0fc8548963b) (w 0x582590c12f0955 0x103c3744b2383ae 0x24c43e187a506a2 0x1f744f98b070a7e))) (q (q (w 0x178c54f4b258d86 0x12f44e584c0964f 0xb640af84c09397 0x2cae10582ae9653) (w 0x68a458c2cb1161 0x1d623ebc7d70f92 0x2cbe36c8b2d89de 0x2cc637284ef0ee9)) (q (w 0x1a6c599c4ef0d7d 0x2c16189ca966b 0x2c1c2078011002a 0x1f0c1a88b350fba) (w 0x139c25b8b310f4a 0x24c429f89f28f87 0x1f0c5988b35166f 0x2cd629f84e08f87)))) (q (q (q (w 0x2ce637b84ef0d99 0x160c3e481710339 0x67625b86af02ae 0x1abe16c815914e5) (w 0x1b6c59dc4ef0ec1 0x2cfe0fa8548967b 0x1d3a593cb270df1 0x23aa5a0c5e3105a)) (q (w 0x9345694b4383ea 0x12045a2c4e309be 0x113422286e905de 0x2d0c3df88810e9e) (w 0x12dc27986c3054e 0x2d1e44087a6854f 0xaca5a4c2eb09c5 0x2c443ad82a7168e))) (q (q (w 0xa9c5a382b0854f 0x211c43342a79622 0x16541c786e8908f 0xa9c12d86f890cf) (w 0x26c33d4b4b9622 0x6641dc89930c32 0x1d6c5a584f3096e 0xa9e58882a70df2)) (q (w 0x47c08b84770f39 0x1d3c44b80d104b2 0x138c0fd82e11102 0x1be427984b711d6) (w 0xa4c498875b02f6 0xa4c37c8b470d86 0x1be2153cb11054e 0x2c443a7879d9102))))))) (q (q (q (q (q (q (w 0x2d2e15385e304b6 0x25ba593cb11164d 0x2536349812b129a 0x1c5c12080fd019d) (w 0x25342cb822104f2 0x2c9c07ec3b914c2 0x1d3c3b887ab1696 0x8861538b110bc6)) (q (w 0x1d3c11082930f39 0x88658882a70bc6 0x1e1406889690935 0x1b0c1d0879d0e9e) (w 0x2c4437c8b470182 0x12b42908866854f 0x30440585bf0b76 0x1174578874f0df2))) (q (q (w 0x2c4437c8b47054e 0x1e763d382b0854f 0x96c588877101fa 0x202c578879c9017) (w 0xa9e1538b1104b6 0xa9a3cec55f11a9 0x96c07e480b964e 0x1d3c3b887ab1016)) (q (w 0x3f658882a70bc6 0x22fa153c4eb0ee1 0x202e2968b1902ce 0x1dc2433c0d51631) (w 0x24c40f182a71016 0xa4c05d86f90d86 0x3f43b2871904f6 0x1de2110cb110442)))) (q (q (q (w 0x21fc3a782210a1a 0x2a7a110cb110176 0xa4c37c8261048e 0x1f4a123cb110d86) (w 0x1b82153cadb12aa 0x2c4407e8221048e 0x3f414986f91682 0x171207ecb110742)) (q (w 0x201c16684230d1e 0x6ec44d83bf0ac6 0x8861d08a230fb2 0xbbc2408ad309bd) (w 0x126c226844513a2 0x139c59684b7025e 0x1ea2123c4ed09de 0x91c3a642cd857a))) (q (q (w 0x2cb459d87c30442 0x1e1406880d501a6 0x13bc0c0822b0182 0x91e01d8b3309da) (w 0x264a211c4ef0ded 0xec12384230156 0xda42b889708937 0xefc3c2842101a2)) (q (w 0xec12384230742 0xbbc5a242478936 0x1efc226844513a2 0x4bc15882b31686) (w 0x1f0c232874d096e 0x604273822b165a 0xec59984ed09de 0x2bda24dc24708ba))))) (q (q (q (q (w 0x1efc10b844d088a 0x276c4dd41f383e6 0x211c272844d042e 0xbdc023804f06d2) (w 0x47c050866f083a 0x2ca415981f3023a 0x2cb425b8199025e 0x1174276818109ce)) (q (w 0x1d342e0849b0846 0x13bc599824708ca 0x1f743ba404f8076 0x13bc123845d009e) (w 0x2cf4433404f8076 0xb340f181810f0a 0xec27786f70076 0x7ce3e18b2e8333))) (q (q (w 0x12b4255830309c5 0x4bc2c285b502f6 0x139c597874d096e 0xec1498931052a) (w 0x7cc0cc845d08ca 0x9ec14989310176 0x13bc2768b33009e 0x1bda027c03b0302)) (q (w 0x53c3a641999102 0x664123c04f0dbe 0x66442986de8333 0x17a20ccc6bf009e) (w 0xd0c06a80d30032 0xb2c1df87851396 0x2cbc06084b70fb2 0x139c1d086cf0d9a)))) (q (q (q (w 0x2cac412441d8076 0x30437882610847 0x73e0e787d88937 0xe840e7843d077d) (w 0x73e07980d501a6 0xb341308adb0242 0x13a42e0841d0936 0x2ca450742cd8076)) (q (w 0x12dc12d8993043e 0x214c2f4c4e7165e 0xb3601d84e9059a 0x1a6c347c8250d69) (w 0x66427482cd036e 0x666027803b0b82 0x1afc166c10f0ee9 0x25541ad47a98dbe))) (q (q (w 0x98456d875f0936 0x1ea427481f3021e 0x6743af449b8076 0x43c0cec26709ce) (w 0x1ea4274849b0bd2 0x10441db449b8076 0x1b2c2c985bb0af2 0x126c00981410286)) (q (w 0x13c1e983b90332 0x66423282468333 0x2d0c4b487be848f 0x2cbc36b812f0566) (w 0xaec0e7441189ce 0x98456d81210fb2 0x13c1d080bb0822 0xec274819908ca)))))) (q (q (q (q (q (w 0x140c26041cf848e 0x4f401d84e70176 0x73e0e782478286 0x13c2cf846f0dc9) (w 0x3f40e7819908ba 0x984211875e8577 0xec16684e9021e 0xaee15d80fd039e)) (q (w 0x117415d89670d95 0x66607e81cf0332 0x6763ba84e90339 0x1b643ec84b71161) (w 0x139c36686df09d2 0x98415341cf8076 0x9ec49881cf054f 0x1a3a0e7c2930176))) (q (q (w 0x6dc34d86bf09d2 0x13c01d85c1039e 0x7cc27486de839f 0x13c01d8931054e) (w 0x6640e782930176 0x984128419981fa 0x6640a0813f0d36 0x882027c0fd009e)) (q (w 0x11943c2832d01a6 0x2ce43b0874d15e6 0xec0c084ef09da 0x13a4232841c8333) (w 0x66401d86df0dae 0xb1411382508333 0x1abc550817505ee 0x73e27482610de2)))) (q (q (q (w 0x2c020f9c0c115e6 0x158c2e284c90442 0x35406982e10376 0xe843c283db133e) (w 0x1d1a110ca230076 0x98427480d106b6 0x11a43a687490e96 0xefc1a1822108ca)) (q (w 0xec1d08a230fb2 0x8840e786f68443 0x91c0cc803b03e6 0x66602785e301fa) (w 0x1d3423283791001 0xec27787150ec2 0x1b7c27485e8839f 0x6640e7885303e7))) (q (q (w 0x13c2f180fd0076 0xd6c068876a839f 0x1d7c37e80c104c2 0x1db439084e9033a) (w 0x167c4d08b310d96 0x13c2ec80fd0076 0x66414981ce809f 0x78c58c404f809e)) (q (w 0x6fc0b88b3481fb 0x676169881c8333 0x73e2c281d1097d 0x1f72110c5491131) (w 0x120425342a788ba 0x123c4e842bb871e 0x2472166c7dd090e 0xe04301437989d6))))) (q (q (q (q (w 0x107625b87468823 0x3da211c3410c05 0x185c0b6448f80b6 0x6fc2a088ea82db) (w 0x165c290852312ca 0x1b2c2dd85bf0b2a 0x88658382208937 0x23aa0ebc1d70985)) (q (w 0x14bc57344c98a7e 0x15060a3822e8a07 0x9e4053841b076d 0x21c2053c2250bf2) (w 0xfb4443427987e6 0x17a62ee88e48837 0x247230bc2bf0e3d 0xaf4180468f89d2))) (q (q (w 0x1c7e15e873c8603 0x2b6a0cdc2670335 0xaa421d473d84c2 0x1d2e27c8a928877) (w 0x140a3b5c5051111 0x15c412945038a0e 0x43e2ec810e8f0b 0x284215ec2bd0cb1)) (q (w 0x177c46b465986ba 0x1c7e01e871e8f53 0x2b22074c26b01d1 0x41c1e1426b850e) (w 0x1f662b882588f87 0x15622f6c4770bd9 0xe3c0054801839a 0x524119480b872a)))) (q (q (w 0xb6427d8316903b 0x3dc02b8314908f 0x21fe19e875690e3 0x221e2f78ac70939) (w 0x222627484ed0dbd 0x226e36b84ef0e99 0x22c622284770955 0x94a45fc38f14e9)) (w 0x15d412c48d78aea 0xf7417080d109c6 0x6fa472c465100e 0x408c81112ba))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3173137230899041058820),(5,119860593524869),(6,12080816263),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(18,62871669684270893737582734),(22,262470492037476332793191841836),(29,66527433515093),(37,1044962122310688903),(39,16979255381),(42,7305658333200229924999),(56,10884056434532395089986),(57,752161617890566214),(67,4026966052),(75,8389402718),(78,136349576364152),(83,9224389968032534331579),(84,7748447747163028619411),(116,136904298635433),(120,83015275544584),(126,433311052719343346734935998470),(133,68726724976693),(134,554003234286264358),(135,1148557005818241186),(140,999887088206897294),(153,572017632124526614),(154,7674633757517434462344),(155,122060220809414),(156,9445746396616225054880),(157,118211594469471),(165,1315075283132653572),(166,1315111018065862660),(167,139103321792674),(170,12148039804),(176,810742502202318980),(180,1324083581899038726),(181,1324114368627277863),(182,30830043577577798159613956),(184,1040433780048076967),(187,8560329705974398263431),(188,17181909161),(191,1035923583082487942),(195,9445746397716004733073),(202,468400752277372945),(204,631419546256495266526410383522),(205,99517145038984),(206,139103792021709),(208,1040432680335081608),(214,1806001728584532012),(218,4685981958661636603942),(221,210474592093025682629977063430),(222,123709958054101),(223,102266259734690),(231,8707908162161353302184),(235,1062973770028261549),(236,98967322140813),(240,16913375373),(246,69827377356839),(249,9334867745196684943400),(254,14430150804),(262,4685909891720273322016),(272,1153061709319815342),(286,3837206520499544596488),(291,89618318549077),(292,9187550532977523703905),(298,16912310364),(309,8389304373),(314,124258908332187),(315,563017031214342189),(316,127008694296791),(320,103915861745684),(325,123155436830816),(328,103915996954786),(332,468430992672546863),(337,4612235519711716900941),(339,140754603188319),(347,7305671841799350550630),(348,80273342496835),(349,1153045214430691535),(350,17614360255194815450199064448174727207),(352,26106183779),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(358,1153061709319602288),(359,178125984538628),(371,1468229559387799623),(372,1468220762757849094),(373,76775349875234925918404774),(382,1035945575865442438),(384,3763487110841554223108),(396,1044953874766020741),(402,15053020595190753755202),(404,923326993851793540),(406,47831507435527),(407,932334193106534532),(409,896314193522442327),(410,986377388634980484),(411,1010196855158174857030877593632),(412,119860593524899),(415,3837242549296160636935),(425,66800826099900788803485832),(426,16711590023),(429,127005942423702),(434,38387453479846891496267846),(436,1153060609606779061),(437,17181909176),(444,4685981960860659482665),(454,277330608654923736974124138512),(469,14351972260597132320786),(475,981902380739747986),(477,1116985623300464725),(483,14563614787),(513,981897982156013608),(515,441403896880578610),(516,53332421533776),(518,8707908162161285439541),(520,2515298598248493286729032810381356),(522,9445746396066468855963),(524,8302034753247350726816),(525,1139534415213011077),(526,124809602973792),(529,37480722203630075017445420),(532,2535563671855448907461402672087084),(541,1157522422356033698),(554,138553499295956),(557,1747458235386396716),(567,1148539962045464616),(568,311992929939422362203222278210),(583,22542136033287),(589,633902076238757693119887016062),(602,1121518367436087446),(604,127557644738724),(605,129757540425892),(612,140203303690415),(620,120960776315090),(621,563000534983155732),(635,508963938873499696),(641,279808000370424893023302664236),(646,17114833121),(647,123616465476733269268643844),(648,572025878461669447),(649,572025877991931983),(654,12348350487),(655,1639378441399271468),(658,1017926228882333860),(659,16711852216),(660,138554371571884),(669,13503521126143398363182),(670,1148545463832297679),(672,270245118056177705),(674,139654017630414),(675,139654017630382),(676,131407076245678),(677,139654017433774),(681,1842020080779714564),(682,178126185865220),(702,140204444549333),(703,3837206520499544596516),(704,140754200232117),(705,1139538264241578153),(706,8707908162161353261224),(710,88859885123832280323784710),(718,1144052860663316666),(720,4169459613797343174701),(726,9482765988852080984242),(742,1153061708313116883),(747,140204712927454),(756,17114808545),(757,1751936540138848260),(758,1117016417612955768),(759,1787965337157812228),(760,116004651442196),(761,1751958533056086060),(762,1823994134176776196),(763,1842008532686258180),(764,137454121795771),(765,19948751844240868136501252),(766,3252489),(767,3186959),(768,3252503),(769,37480722203628425615786028),(770,3350807),(772,3219749),(773,3252517),(775,3350821),(776,3186983),(777,55829868007631132777986213818562650153),(778,3252519),(779,32039670540121858879045636),(780,139102449475730),(781,1769972931565568044),(782,14352044320389790793794),(783,1783483730447679532),(784,14499618272979467206722),(785,1819512527466643500),(786,1842030525603495980),(789,3350833),(790,3187007),(794,3350847),(795,17614238568165740802326436309092384812),(797,3252549),(798,3318085),(799,3187015),(801,3252551),(802,3318087),(804,14794766178158820032578),(805,14942340130748496445506),(806,14610298737421724516418),(807,27381252195),(808,549493036447842323),(809,80273342496875),(810,262472305868950137102397882384),(812,572019280922157135),(813,68727664902229),(814,756685010740740136),(815,12349513751),(816,954843394345042004),(818,1134987379439861884),(819,1143994578694602878),(823,80273342496880),(825,963850593599782998),(826,1035908187637710950),(827,1008886589873487968),(828,1004372544080191591),(829,127005942448278),(832,7969952820925654245509),(833,1384583),(839,4686017992406793510960),(844,572025879535558743),(846,4612122914324513988628),(848,810728206269186100),(850,54429382639636),(851,1013431976379170966),(853,118761551470739),(855,15503532165),(857,1342316552),(859,15503909033),(861,8338666980381257408572),(862,8744801644812892143752),(864,12550865062),(866,136904768684201),(868,508960089911697440),(872,2150098844208105591415721020260358),(878,55616122297514336965156958),(884,1117012568181407864),(890,1044962122311188615),(896,1035926878865449012),(898,65289927250955563173068932),(900,508966138500735047),(902,508963935249268753),(903,139100369060000),(904,1148557005549748384),(905,1139534413132218513),(907,846777897163571333),(909,1116972980930379896),(911,342312608973602825),(913,382843355748802580),(918,3911115110478942609412),(926,1153060604170485920),(933,8523413694878959665321),(939,342311506039324676),(945,69825297096763),(947,495455339820154960),(949,309519165997544756919495245870),(951,1482775),(958,463924093772251215),(959,46732801212438),(960,12349513878),(961,69827377741886),(962,16845832342),(963,69825297276990),(964,9408852908468805959840),(965,46733271195701),(966,9408812373322977894598),(967,1071984270166614182),(968,51682885394454),(969,1153061709319864540),(970,50583374045204),(971,123709488226454),(972,118211795656837),(973,4026966066),(974,572019281996046430),(975,141303955292256),(976,138549270642784),(977,977380083239649332),(978,140204712886460),(979,136350247354464),(980,1139547610023633080),(981,9482766000939929952343),(982,12950091770787864870978),(983,140204712886453),(984,140202833838296),(985,4464621033075656753200),(986,1044962122311188649),(987,139103322153170),(988,1044962122311327910),(989,127008023158934),(990,14765711573),(991,77380587498732848208527522),(992,990910679573217485),(993,382843355815747604),(994,122060287959175),(995,572024230469156911),(996,102266461036706),(997,15973802199),(998,12349259923),(999,149741855825782718108185127149784916967428),(1000,118761685926023),(1001,101166815191190),(1002,972895730301034646),(1003,8560127020898335375496),(1004,16845684886),(1005,69825498669118),(1006,140754603188446),(1007,9335052421375286984858),(1008,752191854459879465),(1009,77379554463061318557016224),(1010,4686026999605779816518),(1011,12349366422),(1012,68727664812085),(1013,98410317651988),(1014,118761551708308),(1015,121504424476732),(1016,69827377725500),(1017,1044959372391325892),(1018,14295670917),(1019,846777896760828064),(1020,1157562007659987028),(1021,127558517170340),(1022,70126036456880488423391365),(1023,81917643235364),(1024,4169459613796068098093),(1025,68725651243059),(1026,45633759518740),(1027,572010484829143110),(1028,810746348211044404),(1029,123709689569413),(1030,102266460979345),(1031,1135034664614461636),(1032,77380587498728999716487330),(1033,1148548761762709654),(1034,68725986951200),(1035,101167217803412),(1036,103366442483857),(1037,7342691439533838475398),(1038,238718270792957957),(1039,1139534964968611987),(1040,2292174759936801965527034092388358),(1041,15053034108739421585474),(1042,139653480300713),(1043,828756900778885270),(1044,69827377856604),(1045,50583239802933),(1046,53332018872373),(1047,414377898519330836),(1048,1153058409375523029),(1049,17181909224),(1050,8389042226),(1051,1148555905367113890),(1052,1044959372659425413),(1053,1121515615501844520),(1054,3557031944),(1055,68727664902241),(1056,508960090515308561),(1057,114905475416096),(1058,1153024871049322663),(1059,1121515067759722629),(1060,6174728277),(1061,53329065590801),(1062,10133700628),(1063,563017029805252677),(1064,123314603042287727034376258),(1065,12617949353),(1066,2150175607069896720337864199553028),(1067,50583239565348),(1068,563003285440167968),(1069,563009333223923732),(1070,828761849185075333),(1071,68725651431484),(1072,563000536661000252),(1073,382843355278901268),(1074,136901815607429),(1075,2150150839503402592752539382505492),(1076,6174711876),(1077,6510256196),(1078,477416199010238508),(1079,46732801359908),(1080,8560226107788529762326),(1081,22542136016913),(1082,16980025513),(1083,102266125434927),(1084,69825297104947),(1085,53332018872340),(1086,101165807673393),(1087,364829504176177156),(1088,53332153114677),(1089,53332622876704),(1090,174829798416442),(1091,17614238565688953697295509570730377220),(1092,92367097765991),(1093,563003285574426677),(1094,122602056810528),(1095,563003286044188704),(1096,101553310987325458780332041),(1097,68723436593188),(1098,1013430876867518649),(1099,47834460635158),(1100,140754603188462),(1101,1008898683628757088),(1102,29139205685253),(1103,8265132206217455468596),(1104,69827377766453),(1105,9371909852130196578344),(1106,137454121820307),(1107,999917878962200726),(1108,62128917282833),(1109,4685981960860726591535),(1110,1008885487810977801),(1111,6509723656),(1112,9445872500154771898528),(1113,1013430876867526816),(1114,88253540411943916274876420),(1115,127558517104804),(1116,8560262142083107954821),(1117,68727664713788),(1118,68727664713781),(1119,1013430876934627488),(1120,495453140528324615),(1121,16711876792),(1122,16711950520),(1123,495453140528291910),(1124,4058752127208035762198),(1125,1153022671824634001),(1126,8389320789),(1127,136904298913976),(1128,9408956494009484279928),(1129,7674638264415596716168),(1130,572024230469492830),(1131,15235219606),(1132,127558852591782),(1133,136904701427878),(1134,118761685827731),(1135,140204511600855),(1136,1842042074837803047),(1137,140754200355000),(1138,70126220681077909587943506),(1139,139654017376430),(1140,314470321470415540720478142508),(1141,130857454854319),(1142,1008928926910283980),(1143,9445746396616225038496),(1144,9445872500154570481824),(1145,69827377872990),(1146,9445746394417134698656),(1147,101167016493079),(1148,136904701575352),(1149,1008905832266432608),(1150,9335065932723052249140),(1151,127005942497455),(1152,8707881124070914588813),(1153,141304223744096),(1154,124257968619629),(1155,1035944471051493460),(1156,572025879736934494),(1157,77681158607051135227404424),(1158,1507491),(1159,1022418282630906004),(1160,1143993478645424169),(1161,131403989008559),(1162,9445881522744840306863),(1163,8560329700476370092167),(1164,9408852906269715611798),(1165,29140078370836),(1167,999900284091367574),(1168,1153022671421964438),(1169,5131994380165357688429141639807056),(1170,1071978770998018193),(1171,954842291477291049),(1172,140752589357232),(1173,101167016370311),(1174,9335065929974743187604),(1175,9408970012501860516002),(1176,139100905914530),(1177,2147549189),(1178,1153061707843043503),(1179,69827377872958),(1180,138004548583588),(1181,9445872506202152796324),(1182,9445881505701738938530),(1183,1153060605177274528),(1184,1134968684453445652),(1185,1482902),(1186,16711868600),(1187,140750106329233),(1188,62129588469808),(1189,5839044627),(1191,14429913266),(1192,14429888690),(1193,1761461),(1194,10805764116),(1195,69825498669088),(1196,572010485097603104),(1197,12617949348),(1199,17114833111),(1200,139102651064525),(1201,1139547059596730488),(1202,1144034165945630846),(1203,17114833118),(1204,121501739794452),(1205,262470492369526738817313333252),(1206,572019282063188035),(1207,103366241157280),(1209,1148557008368713906),(1210,8389484636),(1211,68725651243067),(1212,8389361723),(1213,69827176046639),(1214,127005539770518),(1215,140204713017532),(1216,1008896484806754356),(1217,4132476041012858945552),(1218,127008492937429),(1219,9408965503957450621078),(1220,122060220833942),(1221,1135025313731870844),(1222,88859885128367218314510359),(1223,46731995906053),(1224,3837386691975785865248),(1225,16980025492),(1226,140750106263697),(1227,9445876983410547736592),(1228,16980025508),(1229,11732701255109542625326),(1230,161083554308100),(1231,8523702366),(1232,141295700902000),(1233,1139532763596046388),(1234,1153060609606778989),(1235,572024229395554336),(1236,108312969494662),(1237,14429864102),(1238,572024229395554366),(1239,69826370846779),(1240,534854480019540933231279915140),(1241,8043748802220791185540),(1242,981902380337037398),(1243,51682885648403),(1244,1153060608398819533),(1246,1153060608666992827),(1247,68725987065888),(1248,122408425186410819356295234),(1249,119688342092277903713206338),(1250,1004420928631717972),(1251,1121517267924459668),(1252,103366442524835),(1253,76473118397796776538341508),(1254,1035929081311772840),(1255,9445687830027510120464),(1256,119860593524848),(1257,68726725247067),(1258,972895731106570438),(1259,7969952822025031950483),(1260,69823657410009289765077124),(1261,139654017458350),(1262,846778996876394641),(1263,1468220762757849127),(1264,4132561606656395673604),(1265,468430992672694351),(1266,7674638256168252850309),(1267,101167016566953),(1268,981902380739747991),(1269,9445746397715736682656),(1270,15839076485),(1271,9335065929974743072916),(1272,140204444418232),(1273,17114833134),(1274,139104932790456),(1275,4169450606599229276177),(1276,572019281996005438),(1277,118761685311583),(1278,92369111253032),(1279,959367887847833733),(1280,972895731307823239),(1281,123709823819924),(1282,7859128219301800099880),(1283,136904701427847),(1284,3136216737647807332357),(1285,120960574963860),(1286,123709689569415),(1287,6789203552227763978280),(1289,9445881522745108791469),(1290,103366442352689),(1291,981897982156111924),(1292,123709823819986),(1293,9445872506202488479932),(1294,999898081779482676),(1295,981897982155816976),(1296,1035947774888738918),(1297,5704802357),(1298,981901280825409620),(1299,137454457340082),(1300,139654017433777),(1301,990910679573217413),(1302,6510256150),(1303,6510313552),(1304,3557031958),(1305,6509994006),(1306,17181909208),(1307,69825498636355),(1308,15973802153),(1309,5839020054),(1310,8560239617486827618436),(1311,140754603065569),(1312,140754603065551),(1313,129757943079076),(1314,972895731106570390),(1315,11342758038),(1316,14227628085),(1317,1153060607593390268),(1318,16711950505),(1319,936845489248239752),(1320,123153825849411),(1321,14429913254),(1322,8302007727800557535380),(1323,999917878962176135),(1324,1121518367436087431),(1325,140754200363223),(1326,6308945987),(1327,2150190453584401461496005454520324),(1328,62128917299217),(1329,121506840191070),(1330,7969952822023957921924),(1331,118761685901447),(1332,15503532167),(1333,572025879736934462),(1334,9445881507354093682848),(1335,46731995906065),(1336,118761551200403),(1337,127006747730084),(1339,1139548159779504309),(1340,9408852908469007327386),(1341,140754602827983),(1342,549710667370013849059780083844),(1343,1153060608667254995),(1344,7969930297429825233041),(1345,999919528296767638),(1346,508963937866604583),(1347,138548599619708),(1348,11141300275),(1349,747680009703669842),(1350,14161477782),(1351,9335065929974743187652),(1352,1148557009039925461),(1354,828744798835220500),(1355,127005942497449),(1356,1126003273486450835),(1357,141304357847136),(1358,887308094182588581),(1360,15503769769),(1361,572019281996005467),(1362,1013428677710069965),(1363,563000534513369133),(1364,16040902799),(1365,1468229559052197894),(1366,572010484829167638),(1367,2515298598550982996049172416266306),(1368,69826371084375),(1369,2576128492272046993798198600974340),(1370,572019281995980887),(1371,1022438075987951764),(1372,53332622811168),(1373,163426221028544491710826299398),(1374,32038674249289998237229062),(1375,1008926177124515936),(1376,122060287959187),(1377,14161494171),(1378,9371756706103030153236),(1379,119687567288493311217205314),(1381,8117540287063663362181),(1382,837764099563724943),(1383,563003285440184340),(1384,9445746397715535364256),(1386,572025878663061566),(1387,122060287959238),(1388,53332018855953),(1390,120960574963733),(1391,1044949476047913093),(1392,1135006070466060309),(1393,8486470664935945076903),(1394,46733808074805),(1396,69827377856572),(1397,33249297426094274868748325),(1398,15089828501747421814793),(1399,122604070346862),(1400,77380587624796249010200663),(1401,98963563388949),(1402,810742502202318997),(1404,307042076292137574543114387500),(1405,572024229798355023),(1406,8302025743299115614368),(1407,6510272597),(1409,455600322021225297289937608786),(1410,9371954865036054929461),(1411,140754603188431),(1412,9445579744734690410641),(1413,53329065574417),(1414,477416199211565100),(1415,2097401),(1416,2072825),(1417,17181909217),(1418,1153060605177118865),(1419,16980582625),(1420,262463237818372264576912883718),(1421,1153060609606779085),(1422,8560221604188903317640),(1423,131407076245671),(1424,1153045214564942040),(1425,851279296895164548),(1426,9445881522749135708280),(1428,127558516908165),(1431,1035920281392980070),(1432,1144006672785547369),(1435,1148557008704086178),(1436,810740300024455220),(1438,92367097782377),(1439,131407076245681),(1441,127558852419759),(1444,9371990951566763212966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24762ba82250331 0x6ee0dd81751511 0x253637b84e90de1 0x20424aec47513a1) (w 0x50c2d985b513ce 0x87c0ab84c1098a 0x976429829704ba 0x3ca14bc21d0465)) (q (w 0x35407945b381a6 0x2aac20283da8b6b 0x1ba2322c6450c96 0xbbc2cb85f9075e) (w 0x1b0c47584df037e 0x12f43fd81db033a 0x204627984b705aa 0xfe44e5803113dd))) (q (q (w 0x12dc27982d50ff6 0x25c61c984a891d7 0x26ee223844f0805 0x152419c5e11065) (w 0x98c4fa405580ca 0x117423289a29423 0x1ea613187a89347 0x48c342890d0e25)) (q (w 0x48c58a868894eb 0x1ea43774a938d62 0x259c4514a9f8dd6 0x13c44194aab88ba) (w 0x2b2659b87a49067 0xc5404681fb11cd 0xa4017849f06fe 0xb5440887fb1396)))) (q (q (q (w 0x204609584b709e6 0x1cc45928a610d26 0x4943b88af1009e 0x13c408873095a7) (w 0x1eac53086930bb2 0x1eae4198ad30ee2 0x1ff2408c03107a1 0x4943d547fd85be)) (q (w 0x23c42f684aa8f57 0x2b4e3a785e30f4e 0x2b6e159820f0f7d 0xfe45694ae784f6) (w 0x1cc4569c74f0896 0x1eae41987ab009e 0x127423282a70ee9 0x1db439088869067))) (q (q (w 0x1174232838512ce 0x1274250805f01a6 0x20cc19680f901e6 0x1dd435f8ac89067) (w 0xa74469893095e3 0x1afc348812b15b6 0x1e1414a85ba91a7 0x24c23c2c8d30cf6)) (q (w 0xdfc3c248d380fe 0x3445788465093e 0x2c2c07c80f300ae 0x6244a488508f0b) (w 0xafc1d382330bee 0xe0418083db0ad2 0x234c08f4af1893e 0x1b2c09584f30936))))) (q (q (q (q (w 0x2bc422e89670d2e 0x1bf224dc4ef098e 0x126e24d869f1592 0xafc1d385f710a1) (w 0x127c1c08301100e 0x126c15fc465133e 0x3cc02f80d101a6 0x1e14585832d01f2)) (q (w 0x1eac4198421098e 0x4ac57382348937 0xe2415f867d0036 0x108456486e50dbe) (w 0x3cc24e849f0072 0x1b3455585b301f2 0x131c1e9849b0d36 0x3f607e89308937))) (q (q (w 0x165c2fc83c50621 0x203425b82d509e6 0xa7401243c58566 0xbbc1c883c5052a) (w 0x126a1e2c081089e 0xe14443449b824a 0x11943b687211342 0x2bc23c2c49d0942)) (q (w 0x1bf439085ef158e 0x127a403c4ef057e 0x11941928833841a 0x268421384370bee) (w 0x201a443c7150ec2 0x221c15f876d086e 0x3cc02f80d30f0a 0x131c2cf832d01f2)))) (q (q (q (w 0x22142e247858bb2 0x8cc3b1856310f2 0x191400d8633046a 0x127c01c8381057e) (w 0x3e4079849d1572 0x2aac36f86e50b66 0x1e1436786db0d9a 0x126c26383d30bb2)) (q (w 0x86c119449b8f56 0xbdc02a46459042 0xd8c180405582fa 0x126e092849a8f0b) (w 0x24c4118817b1511 0x5242c6480784f6 0xf7c1b083008b1b 0x1e462b4821d0f22))) (q (q (w 0x20862408081023d 0x2216222844d1449 0x11dc51284f31371 0x4c44108885030e) (w 0x3cc03080d10d0a 0x178c02786d301f2 0x4c0048660910f 0x289402a8a4b100e)) (q (w 0x2084442818708ee 0x48c34240558bc6 0x13c37580d100aa 0xbfc3f140558242) (w 0x1cbc2ac852b09be 0x13cc25f84c10a2a 0x5140c58189096e 0x1e4434282330736)))))) (q (q (q (q (q (w 0x15407a806100be 0xcb42f188870242 0x131c37586d30e4e 0xf1455f4055809e) (w 0xac456d8447089e 0x3ec08441898d62 0x204046811700de 0x111c2278abf0722)) (q (w 0x204005406f8842 0x282c15483af0116 0x148c018802f0cf6 0x272c25e87fb033a) (w 0x1bc25b82d509e6 0x15c03086890312 0x34440386d701f2 0x1fea018c6ef0d62))) (q (q (w 0x514037c4b709e6 0x1d3444d86450117 0x1bbc3a486d7098e 0xcb402a803101d6) (w 0xc63d5849b0dae 0x17c3c8808b0465 0x3ae19684c701ea 0x48409588ad01f1)) (q (w 0x1b5c37780eb0062 0x154475849b00aa 0x113c37440318936 0x28a40cf4055888e) (w 0x3ee2278b1a81d7 0x1e4a084c175148d 0x20e208bc44f0a42 0xcca0c4c4b702b2)))) (q (q (q (w 0x171429584e50f1e 0x62e23288e50ac2 0x1ed40a2837501d5 0x8642ba878f0466) (w 0x1ac16240eb82ea 0x89c07587b50096 0x422075c1410aea 0x1cf409080f301a2)) (q (w 0x3ac47b80f48213 0x176421d81a300ae 0x3ae13081750212 0x9844868b37021d) (w 0x1bbc0c586fc8213 0x3ae0a7817501d6 0x95c12880511011 0x9840ba8aa10312))) (q (q (w 0x13d408480ea821f 0xc60188261121a 0x332075c21b0461 0x112c50c83d10762) (w 0x280a084c2d507f2 0x54161418b8896 0xb7c16d83390022 0xb7e05c80308563)) (q (w 0xf84099805b0f09 0x35424742ff81ee 0xd8c1d3838c8667 0xf8442583dd0266) (w 0x13e4087436388ca 0x1baa087c04f0dd6 0xafa1e2c04f11d6 0x268c09282ff01aa))))) (q (q (q (q (w 0x43c36683c50dde 0xc426380ad016e 0x285a087c2df0dee 0x1f74583848701f6) (w 0x1bf402786eb0b26 0x1bf42ec82df021e 0x285a07dc2df021e 0xf72087c447089e)) (q (w 0xebc1e442bf874e 0x4443e942ff888e 0x1cf44b382610442 0x45e08b82cc8223) (w 0xb3616380cd1361 0x1f4a1e2c57704a1 0x2e40928261109a 0x219a21dc6cb1262))) (q (q (w 0x123e05c80f30172 0x9ec49881e3024a 0x126e390876d0d96 0x15f2272c057011d) (w 0x3341e7457d89f6 0x540058011058e 0x191629082b10672 0x2e43c2c32d1631)) (q (w 0x1eae2b783c88f23 0x1ed62618af5079d 0x1f76223844f157d 0x1e123f1c6b10221) (w 0x1d243838a0b0156 0x1e9449881e304f6 0x148455f83af0d62 0x167c3ee889f0f26)))) (q (q (q (w 0x1d4c58386d70ea6 0x1f7456487e28f0b 0x1f8e3c287530d62 0x2a4432283af1431) (w 0x1e42403c44b0f5e 0x24c437b879183c6 0x16542dd8a7704f6 0x1d8438a86df0896)) (q (w 0x15bc3da48098d7e 0x16dc14a82930ada 0x274415885211436 0x1bf2404c44b1012) (w 0x29dc13d89310f22 0x1c843b6844b0b76 0x28408047918d96 0x1204042811f023a))) (q (q (w 0xcc41468931025e 0x15bc50c40858d7e 0x21622580850b76 0xda40ab8571047d) (w 0x129a080c29304ce 0x21361fc823f871e 0x2a3a433c09b0199 0x112c158864514fe)) (q (w 0x227e19c82c6910f 0x154a21bc4370941 0x1742fb48ad816e 0x16d4469c325071a) (w 0x255c05c80f90b66 0x16ce232849f1572 0x1ed22dac8ad1615 0x77401248ad85aa))))))) (q (q (q (q (q (q (w 0x150c52040918122 0x2034041802483bb 0x49c1bf867d11cb 0x228c24e84990242) (w 0xa3414a893103ba 0x10841e9869b1376 0x23944984127889e 0xf3a0eec295051a)) (q (w 0x8241d781c30ffe 0x14ac2a185590806 0x214416a862b1132 0x127424f84270712) (w 0x14540f186db0d9e 0x11ba1e7c7930a42 0x222409383cf08ba 0xa4c59b86cd0db2))) (q (q (w 0x1a6c36f86e51262 0x1dd21e7c27b0b3e 0x78c247446f822e 0x121c32245439262) (w 0x1e4c2c985d1160e 0x18ae0958090890f 0x1bf2243c293090d 0x121e24382930936)) (q (w 0xf3a24dc80d0c55 0xa9c24e43cf890e 0xa34040849a890f 0x1b2c4b286970937) (w 0x12841bf8389090e 0xf3c2108447089e 0x26ea1e7c12508de 0x11be37287a5160e)))) (q (q (q (w 0x16ec2108125090d 0x1a5a243c3cf0b26 0x18ae3ba891113ee 0x18ac3c9c12b15b5) (w 0x18ae36585bf0a2a 0xea426881670bdd 0xf7c3af80190aca 0xb8417782f1058a)) (q (w 0x14542ac852b06fa 0x34405085970b72 0x47c08e81ff101a 0x4ac39086cb132e) (w 0x117456386970102 0x25941bf83850712 0x111c22784a1093a 0x1db4598862b0842))) (q (q (w 0x49423787750e42 0x24ea050c3cf090e 0x2444f2852102c2 0xbc6107807f0256) (w 0x21041bf867d05aa 0x1a6c4988465093e 0x4941498127052a 0x1afc2a141278dbe)) (q (w 0x119451b827b133e 0x2354138829a86fb 0x267c24743cf93f2 0x9ec0f18465146e) (w 0x6d447088d488df 0x255c35a832513f2 0x11bc498813d00de 0x2ae4106837d09de))))) (q (q (q (q (w 0x119451b899f093e 0xdfc178867e86fb 0x127424f88410842 0x1bdc34f893105aa) (w 0xa54093846506fa 0x161c4d241278526 0x284092812685e3 0x23542b08b02824f)) (q (w 0x2ac01886d886fb 0x15bc2c38a0b11aa 0x8ac24e84210b76 0x210433e403188ca) (w 0xc4366825b128e 0x16ca018c4650dbe 0x1194237c49f041a 0x2c2a243c7610e2a))) (q (q (w 0x264c10689830156 0x119424f8ab912ae 0x49c01884870dee 0x1ad43c940318142) (w 0x23fc3df44878d16 0x3ec12d82af1392 0x15c42c388d5090e 0x127442084210b76)) (q (w 0x49c05084650062 0x2863d585ba8063 0x18c2018c1250061 0xc43c24127835a) (w 0x2354178868e835b 0x15b42b788ac85e3 0x121e34785150b6e 0x4741188ac315b9)))) (q (q (q (w 0x6d4267845d0ace 0x1fc09580870306 0x14b424382070d12 0x1bbc14680fb0e8e) (w 0xa5435889310526 0x226c3a6827b035a 0x17da043c0310dae 0x63405980c302ce)) (q (w 0xc9430181471236 0x1a3c558855b0682 0xe4404840b38a5a 0x81c34480830256) (w 0x3ec3a380b303fe 0x21c22787dd06b2 0x167c14989310dde 0x1b5c35887490e0e))) (q (q (w 0x6b4018874d1136 0x81c4ca86888107 0x1d1c243808783fe 0x1b5c2df852301f6) (w 0x6b404180310e9a 0x1d1c04380b28187 0x30c3ee835901f6 0x1d24383859f0456)) (q (w 0xc43a6889b0dae 0x3ca043c1ad0106 0x2ac549818d0a3a 0x260447d825b028a) (w 0xaba061c6ef0b3e 0x1bbc06181ff04b6 0x20c44d86d7010e 0xe1421b40318062)))))) (q (q (q (q (q (w 0xd8c2da838c8107 0x2ae424f820d064a 0x21e232812512ae 0x30e08381050469) (w 0x154a043c0871341 0x1d84043410580be 0x47602f8932810f 0x17da0c1c05f1139)) (q (w 0x3cc07b80ad00b6 0x6b6192811d0aa6 0x1c843b681250106 0x8362cf89a10bb2) (w 0x20ca1b1c99f0ed9 0x7ac1e7438d88ca 0x283a21bc1b513f2 0x264c12d821f02be))) (q (q (w 0x10dc36c80fb00de 0x20cc4ab86490c62 0x228c37286db0d9e 0xc436f83d30bb2) (w 0x7cc07d44878922 0x2ae42438889165e 0xc41e985d91146 0x7bc29d41f38922)) (q (w 0x17643b644878b8a 0x1274213820c891f 0x13444cf81ac89a3 0x127c04384270702) (w 0x21e2cf8a5d093a 0x2b402d850f0601 0x154c1ef80f301ee 0x117c10641ad823a)))) (q (q (q (w 0xc4043846508c6 0x2682043c1f30922 0x21c55c84650106 0x21e24880310b3e) (w 0x12f20f9c5730985 0x494043420d89e6 0xb841ec8870810f 0x134610f89728603)) (q (w 0x8de2bc82371415 0x127c24e842710a1 0x141428387668a3b 0x4d609a89308a77) (w 0x150e05e80af0bed 0x132e0b184cb1515 0x16ce27f82d50629 0xf562b283d50999))) (q (q (w 0x17ea08bc5d9022d 0x3cc07b83a9017a 0xf841728a5d07ba 0x132c28184ce87bb) (w 0x158c2b3821b0506 0x17ec00d8233046a 0xf5c05c842701f2 0x34c06a80d10302)) (q (w 0x2634283807087af 0xf6c2b283a7099a 0xe041c483dd07ae 0x127c24e8ab9022e) (w 0x1c6043818114ba 0x1a7c088c5d90221 0x1c607d808700e2 0x1c41b1846f0ee9))))) (q (q (q (q (w 0x2ac4310411794ba 0xe9e21b852d0c5e 0x854095843b0559 0xe241d3869704c2) (w 0x127c55c81170702 0x1c40438a5d06c6 0x9841be86f6822f 0x21c03881170dfa)) (q (w 0x1ad4088808680e3 0x4ac09a82ac8223 0x2104345821500da 0x98424f837f0eb2) (w 0x3ec04380710d6a 0x19c035866e80e3 0x4d62ec82a6822f 0x154c00d86a51319))) (q (q (w 0x2e407980f907b2 0x118c56383250c2a 0x1c843b6808308be 0x287409a877508ca) (w 0x117404381810b3e 0x1d7a09ac07108ca 0x1c423281350222 0x21d4043407181f6)) (q (w 0x13fc3fd407180e2 0x1c609280708223 0x96209ac00b058d 0x65e2ba88d7032e) (w 0xa9e12980d11465 0xe9e0df822504a5 0x2e407980d1104d 0x25342918261024a)))) (q (q (q (w 0x1c427382d504ba 0x15d415343d7810e 0xb5412e894d097a 0x44212ec26109ce) (w 0x972153c13d0286 0x21c03882a707ae 0x1bc0ab80fa80e3 0x1c6043807104bb)) (q (w 0x201a043c1d70f69 0x21440441d7960e 0x16441018126810b 0x2354178843702ca) (w 0xbc0b04127836a 0xa4c15d8886854f 0x178c16a82ff0142 0x1c436b83f90896))) (q (q (w 0x195c44881928143 0x196430186210396 0x2ac4347855b0682 0x2bac11942f18a5a) (w 0xa6c2e385630abe 0x2c6413e861b0c5e 0x1c1c1ebc0b9065a 0x1bba1eec0710e92)) (q (w 0x1a2409583dd0e1e 0x7fc10182070402 0x167c481852d05e2 0xc403887490e0e) (w 0x28444480710e9a 0x11741b1812685e3 0x14b42ab837f094e 0x145404281d70f22)))))))) (q (q (q (q (q (q (q (w 0x15bc1fc88890b6e 0xbc42f1844b1432 0xaec51040858142 0xbfc2f185b70a42) (w 0x28642b783f905aa 0x1c404287470896 0x2860918688810b 0x49e06a82e507c1)) (q (w 0x1c520ebc3a9136d 0x178c08042bb92da 0x28642b981108203 0x240c58387e285cb) (w 0x291a178c0710ea6 0xea606883d900e6 0x12f4262828b032d 0x1a220cbc4ff13da))) (q (q (w 0x16cc180806d0112 0x1454347855706fe 0xea446482e1032e 0x14b41be82d509fe) (w 0x1c43a6826105e2 0x224274874c8113 0x564172408980e2 0x22422581010212)) (q (w 0x11fc4ae4089810a 0x1d1c35a814e8203 0x21604280710112 0x212044c2151031) (w 0xbdc58e410981f6 0xebc163804b157e 0x1c3434482370762 0x226c3a685b10b56)))) (q (q (q (w 0x4f403880310dae 0x12f40ce825d028a 0x57c25b84f305aa 0xc6042806f0212) (w 0xb1c50682f70621 0x280c50c82ff0192 0x57c018844b07f2 0xb54279813d0212)) (q (w 0x189a018c08500de 0xdd42a440718be6 0x1f641f581f909ba 0x2162e885d30ade) (w 0x42623d83f307c5 0x4220cbc6b71679 0x1caa11bc8df0ade 0x95421084310f7a))) (q (q (w 0x298c3d2425d8ed2 0x259c59b845d0566 0x8dc3a4825d091e 0x25240ff86b905e6) (w 0x1cec3b68761032e 0x13e427141978eaa 0x98c4f842e585e6 0x1cec3b683f705e3)) (q (w 0xc040cb87648603 0xc060718918832f 0xfcc1808577129d 0xdd6071873a8603) (w 0x27cc5838b1f04ad 0x131c12e876d091e 0x65c180874906ea 0x20c212ec73b0eda))))) (q (q (q (q (w 0x10e412a430189f6 0x1cec3b6895f0ed2 0x1334170810886eb 0x1d9436d856f09da) (w 0x141c131826111be 0xf8a1d4c7490a12 0xea21eec3ad07da 0x1db439d825d06ea)) (q (w 0x2a341f24197832e 0xa6c31a866284bb 0x6a40d5832108da 0x15dc35341a98646) (w 0x171c0d483628357 0x12442e085070a16 0x254439d41a9832e 0x1d404a4321843e))) (q (q (w 0x20340df83070606 0x8941f583e50ca6 0x1d635c8577044e 0x9640bf854b0f95) (w 0x20403e807f00ea 0x2c2c346812b023e 0x262439580c10db6 0x17041b180e308ba)) (q (w 0xc8413080758de6 0x1cec0cb81a90e92 0x1d5417084d48607 0x15dc0b1817507d6) (w 0x1d4181894f04ae 0x38c22e85070a12 0x65c2e0832106c6 0x1d639d81a90e92)))) (q (q (q (w 0xefa0cbc26304a5 0x98c4a24303900a 0xc8e22e8ad68643 0xd8e23b84430951) (w 0x2c821bac48112e1 0x9843e943a9888a 0xea41fc8724884f 0x48c0c38684886f)) (q (w 0x184369443b8242 0x1aa40c38685029e 0x111421d80b901f2 0x4bc21b80310dd6) (w 0xfcc2ca844514ee 0x4b40c344378752 0x178c1f983a88877 0x13c376446f88e6))) (q (q (w 0x11d42e8448f8dd6 0xc40278660894f 0x3f613d80fc8997 0x1ab407c805b0b76) (w 0xda437680b90e06 0x1a1c23b818686d3 0x11142f183690246 0x11dc21b43698b2a)) (q (w 0x1b540d48368886f 0x11bc2f186ad0e7a 0x2c5c3984369825e 0x13761fc84d5809e) (w 0x178c09788b106d2 0x178c1b4804f086e 0x2a7c01886f886d3 0x8041eb44378dd6)))))) (q (q (q (q (q (w 0x2e4276891b0166 0x1cbc48384d50167 0x22141ac8b070e6a 0x1b4c39586ff0b3e) (w 0x124421b85e30e7a 0x13721ebc0fb0e52 0x4e439a89070166 0x14845128359160e)) (q (w 0x1ca41eb85b70e5e 0x167c24880fb086e 0x1b4c39586ff06d2 0x24fa1ebc5e30e7a) (w 0xfe409c44dd84b6 0xf5c22585b70c8a 0x4e62f1836909ba 0x2ca1ebc56f0f6d))) (q (q (w 0x1cbc48388d508d6 0x1ca439586ff0b3e 0x137421b873d0da6 0x3ec1eb873509aa) (w 0x161c2f1849109ba 0x1b0a059c1390b26 0x4e635480310f52 0x2ca1ebc7c9055d)) (q (w 0x942059c139025e 0x56c1578217108a 0x266410f82930bc6 0x167c0aa825b0e26) (w 0x55617683e28273 0xfb420d80cd1259 0x4c35686a9075a 0x1a1403080ee886f)))) (q (q (q (w 0x12bc06881210262 0x2e423c838f0f2e 0x3be1f985e3110a 0x23c4290829f0b7d) (w 0x178c0778895144a 0xa9a077c3f306d2 0xd5c2df893b052a 0x178c1ca82d30a42)) (q (w 0x8fe23c823e853f 0xfcc2f1829f144a 0x29d40788796854f 0x18415388850172) (w 0xda407787130d0a 0x10dc39286eb0da6 0x29f2077c0b30272 0x221c23c83dd1582))) (q (q (w 0x3c61d683ed0836 0x178c240844b1099 0x15b42b78086854f 0x26d429085b71436) (w 0x112c07882a70562 0x178c09c843701de 0x28c2043c0b306d2 0x98449887d301a2)) (q (w 0x1bb42f1873d0242 0x165c1eb40ef90ea 0x10dc07880ef0b76 0x2cc1b485e310ea) (w 0x3be225808704c2 0xc4c3e2806b065d 0x11e4560838f05da 0x28944428a4a81e3))))) (q (q (q (q (w 0x1f145608660854f 0x11e41f980f105b2 0x178c3548369054e 0x5bc3f5825081e3) (w 0x2e4078827b1262 0x3c613086a90dd6 0x87c30c80dd04a5 0x984077872501e2)) (q (w 0x1f9a043c0b3010e 0x2ce130814f01c6 0x53a077c10d0b8d 0x2cc043804f0d5a) (w 0x3044c986ec8167 0x4e2078c04f0156 0x26f4406414f8166 0x3f4159429d853a))) (q (q (w 0x1bb438186ad053a 0x3f62f186d50262 0x3f429088211369 0xe406881a906d2) (w 0x1ab4389813101e6 0x53c07c80610d0e 0x13c05986d501e2 0x30c41740fd810e)) (q (w 0x15a44b4893a8187 0x9ec39182310596 0x30c0a2829d0566 0x48c34381210d5a) (w 0x48c3438713009e 0x1bb407886ad0bc6 0x3f4043804f029e 0x1a3c25b87388187)))) (q (q (q (w 0x942d781ff0af2 0x20421d89e90496 0x1c4c1c984811042 0x4841dc81230d0e) (w 0x1cfc356852301fa 0x14844da8b070e8a 0x178c1b480c30a2a 0x1d02061c087009e)) (q (w 0x21c02780c3162e 0x11e41f981548187 0x2b0418c82c681e3 0xe3c17680f10f8a) (w 0xa7a07ec47907e6 0x21cc50f414f889a 0x3c421085f082ab 0x100a0d4c3f3047e))) (q (q (w 0x2ec0a781a902aa 0x2cc1b485e30272 0x4c409080870186 0xfcc23c89ea810f) (w 0xb1c23e83e28167 0x4400a800b1366 0x21c47880b30672 0x21e1f983690bc6)) (q (w 0x13c51240c38186 0x15cc1f14139936a 0xea20aac0290982 0x4bc05941a988e6) (w 0x119c29985ca8497 0x39406e82c2853b 0xa9e23d85d6853f 0x564260802b033d))))))) (q (q (q (q (q (q (w 0x165c1468a988057 0xea6142854086d3 0xefc01c801d0c2d 0xf5e07980f90786) (w 0xf7616282c707c5 0x106e312866d0a3d 0x19ea21bc4f10981 0x162c3b5443b835e)) (q (w 0x11e621c89790b4e 0x135602780310e4d 0x137609f814309c5 0x14263768031091d) (w 0xce2285c7ad08d9 0xe941df45418916 0x12142a040b5816a 0x11241c783388a83))) (q (q (w 0x16ae25584af0886 0xce42d7c44911dd 0x17742d5847f08ea 0x16ae42f83be88eb) (w 0x133c1b0855f0b89 0x50c09e88b68b63 0x4f40d884bf0a52 0x1c410445b38286)) (q (w 0xbb42a083e280e3 0x19cc1d683ef12c2 0x3c00980090996 0xce422387bc8a83) (w 0x132c33989610a82 0x3c00980090e36 0x12841ae83d68673 0x2ec21980831106)))) (q (q (q (w 0x13322a0c6b9024a 0x1aa22dac4cf13be 0x274a19cc3390a82 0x1df42878325084a) (w 0xcec1a88a0b073e 0x19d426185150a52 0x7f403782d50d5a 0x30405e80af0cc2)) (q (w 0x3c00480130362 0x1ae43518143027a 0x16a219dc0ab0d8e 0x130c28a850f8872) (w 0x9ec363814305aa 0x150609e8141048a 0x1aa421886bb10c1 0x1a7c122827b0a82))) (q (q (w 0x4f40a080ab0676 0xcee19c86c70286 0x158416589050b45 0x4f421883bf0786) (w 0x6b435645418286 0x162c3de838110a2 0x168c1a884a10ac2 0x14542948439024a)) (q (w 0x150433082d50986 0x6c42d984ff0cba 0x1ae43518143027a 0x4c00483390d8e) (w 0x16ca0d6c33b001e 0x296c33941b189f6 0x4c3fd86a9009e 0x50c09e800f0012))))) (q (q (q (q (w 0x6c42f0833989f6 0x4bc47a41ad835a 0x1ac42ef83388677 0x12aa0d8c1b1035a) (w 0x4f425d43398886 0x4f62d285150286 0x50425dc25b04a1 0x10fc2d54541827e)) (q (w 0x1ad417584dc8b17 0x50c09f84e709d2 0x240d8871b036e 0x4f20a1c00f0026) (w 0x198436386cb0b12 0x1c6c26581430076 0x3c00980090362 0x1b1c2a086a1050e))) (q (q (w 0x240d8871b0996 0x11d209ec00f0026 0x4bc536414387f2 0x4bc0a141b78bba) (w 0x4f609e81ad0d62 0x1c6c09e82470d51 0x4c004800f0362 0x4f44d58672827b)) (q (w 0x4c0078141027e 0xe6c45940098012 0xb1c1628136801f 0xb141f783e6827b) (w 0x2a0209fc009058e 0x15941de41418736 0x19820a1c3450b6a 0x7e42a541ad8176)))) (q (q (q (w 0x13cc0d8c4e309be 0x2419782c50592 0x2bbc1f142478b82 0xb1406183f30cca) (w 0x19d42968009058e 0x190c2da42eb848e 0x2409e44758c9a 0x214410187b2827b)) (q (w 0x18bc31a865d0c36 0x194c07183cf148e 0x23542c7852d0572 0x23540b181eb04e2) (w 0x2afc09e845d036a 0xcbc19a84e905d6 0x91c33a80090652 0x13f42f0880e84e3))) (q (q (w 0x294a0bcc65d02f2 0x19d427581b502c6 0x9c43748263048e 0x2419a8329065e) (w 0x1ba416182c902f2 0xcd4194832f04e2 0xb1c162813b0012 0x72431b413b8012)) (q (w 0xefc29a886f0462 0x1e1c2e588790b22 0x30409e845d0b92 0x254c35082b90ca6) (w 0xbac55f87db053a 0x2419a8329065e 0x38c09f413d8276 0x4f609e8661027f)))))) (q (q (q (q (q (w 0x5e609e848d0ccd 0x344079813f0359 0xb1c162817907d6 0x2afa09fc1250012) (w 0xcbc194813f0212 0x2416382c5066a 0x203a084c13d0cce 0x4fe374813d89f6)) (q (w 0xec33083f914c9 0xb2409e871b09de 0x4244da82c70586 0x2419a8329065e) (w 0x6b61cd801682f3 0x5e6115859f02f1 0x4e454783fb0dd1 0xb0c0bc86650996))) (q (q (w 0xcbc08489b5058e 0x5e600483350652 0x91e1fe81390279 0xca4164859f0279) (w 0x272a138c0090586 0xb24138866509f6 0x240c0822b0586 0xb1c22b8a0a853b)) (q (w 0xec33081790996 0x1c6c2778109136a 0xca41978335053a 0x5e611580cd0012) (w 0xc4418b806d0739 0x2411582cc853b 0x132c27f880e859b 0xb2416683fd0e36)))) (q (q (q (w 0xcd408489b50586 0x19740048329065e 0x13a415b42cd82f2 0xb2409e871b0776) (w 0x5e432e82c50586 0xb3409c89b50cc2 0xcbc19483350212 0x3a414e41798012)) (q (w 0xcbc28082c50586 0x5e435080090652 0x42416182c9048e 0x24194832f066a) (w 0xb24161880e81d3 0x1c6c08489b50996 0xca4197833501d2 0xc4a074c4ff0012))) (q (q (w 0x6b602b8061035a 0x95c251891f02fd 0x48c00b825b1196 0x3d407c80d10242) (w 0xf340558457035a 0xca416282c3066a 0xec330865d058e 0xcd41fc8456802f)) (q (w 0x5c2cf80090652 0x167c07481790d42 0x4244da803b0cc2 0x2419a8329065e) (w 0xe0422f896a802f 0x128424e808301e6 0x2afc0558125023a 0x194c00b8a191416))))) (q (q (q (q (w 0x3a432e82c70572 0x4244da803b0cc2 0x167c161880f09e6 0xca419783350592) (w 0xb0c164813f0012 0x24194832f066a 0xff41e440178b3e 0x10e41fc8abe827f)) (q (w 0x1c6c01d86610792 0xb0c00b842104e2 0xcd408489b5058e 0x5e0048329065e) (w 0x4fc10f85ad0b01 0x132c09c86e907fa 0xb0c16480170cca 0xcd408489b5058e))) (q (q (w 0x1a840048329065e 0x13440d8401782f2 0x13ac3748675027a 0x197400b84e709de) (w 0xb240bc86a101d2 0xcbc16282c3066a 0x5e00482c70652 0x3a614380b909b5)) (q (w 0x203a09cc3970629 0xc520bcc3110fe6 0xd2c0b081ad8052 0x91e40784bd03b6) (w 0x87c12d892b1285 0x13c218877a84e3 0xade1fe88f8853b 0x8d215cc4350941)))) (q (q (q (w 0x2042164c0b9050e 0xb5451e4035806a 0xb3601a84d909f6 0xf9c20783730561) (w 0x2a175c3ad13b2 0xca601a84490886 0xcd61d6847307c9 0x16a21cec3b113ad)) (q (w 0x2a0a144c2890a32 0x12dc21b43bb88e6 0xfee24282b0879f 0x70e0e281c30469) (w 0xf2c51588670669 0xcd61d9844307da 0x10de02b80ab115d 0x128e4d982ed0015))) (q (q (w 0xb94350881f02e1 0x12dc35781770b06 0x5c62738b39129a 0x103c1b78349142d) (w 0xb6e16d8a5485cb 0xdbe1cc8393142d 0x190c31089c31545 0x1f5412c43998c82)) (q (w 0x133c266816305c2 0x1b244c884748997 0x13461fb8a1088eb 0x123e37d83b9091e) (w 0x262424284a307cd 0xf9e07183ad12c2 0x98c2bd87a31185 0xbe44ea448f891e))))))))) (q (q (q (q (q (q (q (q (w 0x38406d83dc85f3 0x37435044d993b2 0x2c400144fd81ca 0x140618c86a08163) (w 0x5e22a0c5e51625 0x133c17084b305aa 0x156c4bd816909a6 0x1c042c484a906fe)) (q (w 0x1bec378890908ba 0x1fc421083f90dee 0x193430a803b0dd6 0x2ac4379890908d6) (w 0x1bdc37882a30dce 0x1bec2c4894d0e02 0x12f20b4c3d30a12 0x1dac14c82d50966))) (q (q (w 0xab40ff85590a2a 0x23040b4827b04da 0x171c484846b025e 0x1b9c0c082611562) (w 0x142437d85890de2 0x1bac38086f707a6 0x150437c894d0076 0x15ac13782bc82d3)) (q (w 0x12f425984cd099e 0x1a3a0bcc5150a32 0x162416a81790c26 0xf5449b803b0dd6) (w 0x242423586210cae 0x1bc415186f31562 0xf4c28486fb0b12 0x25340b486cd0dce)))) (q (q (q (w 0x1be424886f70e02 0x8fc50b41698a82 0x4c4537867e82f3 0x2cfc157426f8242) (w 0x49444742bd8b9e 0x1be42be86ea87ab 0x223c1c084708afb 0x2b3c09283a310b2)) (q (w 0x17442c3883f0a2e 0x170437986e7091a 0x2ec24783d30bb6 0x160e37c85410dde) (w 0x176c2c183010dd5 0x1baa180c6f70df2 0x6522c1c6ed1092 0x176c5894195840e))) (q (q (w 0x16ce37786f90b5b 0x10e42c183b90af9 0x1be424783010b66 0xfee24583fa8603) (w 0x1bb22bec2630df1 0x1be424789450d32 0x1c0418086fd0afa 0x160e18086fd098e)) (q (w 0x1be42c188f90de1 0x38c12e457d8afa 0x65a2d9c45d0b07 0x1c0434c45b981c6) (w 0x175e1cc85b48b77 0xfdc376846507a9 0x123c18086fd0f46 0x23ca180c57d0df2))))) (q (q (q (q (w 0x150437c43d58a56 0x15e2180c3010dde 0x26c04f83e5082e 0xbac0518578813f) (w 0x27c1e583cd0826 0x3e204fc4b7075a 0x1c04f40a38252 0xbae17d8a00813f)) (q (w 0x1a84515840f1309 0xeb434f809f05d6 0xf241a8820c813f 0xeb404f8a170562) (w 0xfbc1d682f9096e 0x4460ac8110813f 0x836210837f145d 0x19fc068812301e5))) (q (q (w 0xe4c1f486eb0176 0x83437784a50896 0xb96284836d05ca 0x23f4175ca2f0ddd) (w 0xb96210837f05ca 0x233437642f988aa 0xe4e37582e50df6 0x104e1c78279142d)) (q (w 0xd2417c894d0726 0xb5425b880e8727 0xe4c172834909ce 0xe3c22b4393929a) (w 0x105e1728349142e 0xdfc20b844305d5 0x12dc0d842eb8842 0x1bb420982f8882f)))) (q (q (q (w 0xe4c17586eb0076 0x1c7c07c42eb8692 0x168c28b8503099a 0xf0c2b08565074a) (w 0x25e41448123077e 0x100422186eb0176 0xe3c1cd8a170cfe 0x1b9c37b820d0dde)) (q (w 0xb9437d83490842 0x83617586f10726 0xdc41b685cd0f19 0x83610683008513) (w 0xb961f883ad07c5 0x1fb416a85730279 0x2864377413d87fa 0x12142458a1685d7))) (q (q (w 0x1be40b8850885f3 0x1cb20b8c59f091e 0x10cc517436d8042 0x16dc2f186ef0727) (w 0x1156106837f0b2a 0x115e33f8ad90ddd 0xdfc50b8391071e 0x142410687bd0dd6)) (q (w 0x15f62cf848f0df2 0x15f41ca839708ad 0x1ef4375837f08aa 0x123c37c8509041a) (w 0x1f2c38044558b3e 0xe4c37544578a56 0x123c37c85090f7a 0x11bc37743938b3e)))))) (q (q (q (q (q (w 0x11541a5857d0726 0x1be4284837f041a 0x5e21c9c59f091e 0xfcc2f181a91372) (w 0x167c24786f90a12 0x126c34f879282f3 0x81430144558d3e 0x156c2ab86c912b2)) (q (w 0x19fc102c3890252 0x2c1c37e845708aa 0x1bbc37b83930dce 0x1ef40b886eb02f2) (w 0x167c24786f90a12 0x1b9c102446f86b2 0x142422b86f702e2 0x8162cf848f0df2))) (q (q (w 0x12fc06d80e11351 0x15b42b783eb097a 0x15c07b449b8b7a 0x7fc08f809301a2) (w 0x77424d85150ab2 0x1a7c17c812b0102 0x167c24786f90a12 0x1bf4102867f08ae)) (q (w 0x1bdc1ac846f0bb2 0x1bac0bc86ef02e2 0x123c37c85090f7a 0x4ea2dbc3930b3e) (w 0x172c4f280db01c2 0x156424b81ff023e 0x20424d85150aae 0x16dc09081dd05f2)))) (q (q (q (w 0x1bf422b82050cfe 0x128c1ac846f0bb2 0x1bdc1c9869f142e 0x5c437581790dde) (w 0x123c37c85090f7a 0x1b43eb40e18b3e 0x14b4267807702c6 0x54c37e82a1051a)) (q (w 0xbc2de86f11646 0x12cc25b84c50bb2 0xb4c4dc83570ada 0x5c437b8521033a) (w 0x4ac03f8090805f 0x1b634f8931041e 0x1f7c01280ff1599 0x15640ff82f90256))) (q (q (w 0x1bf428a852308ae 0x1a7c03687a50b7a 0x14241d981710dee 0x16542cf848f0df2) (w 0x19fc1c48ad8804b 0x1bbc01780e1004a 0x14243de86eb02f2 0x1bdc2cf848f0df2)) (q (w 0x108451740258726 0xdb41de402f804a 0xbcc20b406d90f6 0x11c422b85b50de2) (w 0x1be428483d312be 0xcc40b8859f091e 0x1bcc20086210c82 0x4942b288830dce))))) (q (q (q (q (w 0xbc1c2838100da 0x1bcc20084470dd6 0xbe37b80250842 0x12cc25b85d70de1) (w 0x1b9c1dc8453033a 0x12440b883d30de6 0x123c37c850908ae 0x1bdc1c083850b3e)) (q (w 0xb54251831080db 0x28ba03bc3ef12c2 0x1dc375842100da 0x123c37c869f0a12) (w 0xdb41df406d8b3e 0x257c37e4091877a 0x1be4284802f00da 0x941c9859f091e))) (q (q (w 0xfcc2f1833a804b 0x14241c980250dde 0x962cf848f0df2 0x53c0d4824b142d) (w 0x1be428483f30bc6 0x9427f859f091e 0xc9c1dc8452805f 0x10dc189406d8662)) (q (w 0x38637581fd05aa 0xbb401786ef00da 0x142419383310afa 0x1b62cf848f0df2) (w 0x1bac10284550cfd 0x2c1c37e806d0f7a 0x14241ac802f0dde 0x15f42cf848f0df2)))) (q (q (q (w 0x11d207fc3270662 0x16cc2e289590abe 0x115c03687bd0dd6 0x3fc2ec82ab0dfa) (w 0xf4c37986e70242 0x9427986f102e2 0x142437b802f0dde 0x1b62cf848f0df2)) (q (w 0x248c2af83850bad 0xcf41cc40ff8b8a 0x10842da83bd0932 0x171407f855f0ac2) (w 0x81433f81dd0646 0xf4c34f86f30dce 0x9427986f102e2 0xd6437b802f0dde))) (q (q (w 0xc9c198857d05da 0x1be4284845700da 0x1bbc070859f091e 0x1be428482ed005e) (w 0xcc42be859f091e 0x1764583406d864e 0x1b603686fd01c3 0x123c37c895f0a11)) (q (w 0x38c26540ff8b3e 0x5c428488d50abe 0x4ee2cf848f0df2 0x1be4284810f0f79) (w 0x242087c59f091e 0x11d455785650926 0xd1443440918d92 0x125c24a8557155e))))))) (q (q (q (q (q (q (w 0x4ec23084670122 0x1b9c036810f0dd6 0x1bc40b883d30de6 0xbc377802509e6) (w 0x3fc37e84570dee 0x167c24786f90a12 0x130c2ba89aa80db 0x1fc03e81d902fe)) (q (w 0x19fc0958093012a 0x155c0ff82070a2a 0x24204ac6cd0ab6 0x157c2e28461092e) (w 0xe141c083990b6a 0xc2c18786eb012a 0x115c03683ef061a 0xbc37780ff0dfa))) (q (q (w 0x9427984ff0de2 0x14241e986f30dce 0x5c42cf848f0df2 0x93c1f540258dee) (w 0xb84266402f8aee 0x1b61cf856507c6 0x12dc27981f909c5 0x2462a2854b05e6)) (q (w 0x172204ac95908e9 0x13d40bb40ff890e 0x834255410f896e 0x11ec2ee813b895e) (w 0x12d404d82c4829f 0x285a0b8c2e514b2 0xeb43f641778892 0x67607183e482f3)))) (q (q (q (w 0x49424e81dd88ba 0xeb421084490dde 0x7bc3b1829a83f3 0x18cc2c485c911e6) (w 0xeb43e042058c96 0x34445341f983f2 0x4940bc80ab01e6 0xf2440d841e841b)) (q (w 0x7e417c820c849f 0x2041a98afc841b 0x48c02b867f06de 0x2ac07980f50242) (w 0xa340688796851b 0x8343778179142e 0x834377833503f2 0x9437d417987de))) (q (q (w 0x28ac0b889c683f3 0x5da0b8c3ad07e2 0xa7c3dd41778886 0x21f4574420d85ae) (w 0x24041ab428d8d1e 0xb8403989aa853f 0x38c1f283e90aee 0xefc1a1875680e7)) (q (w 0xc437f42a18782 0xbdc37a42ab8e3a 0x90412680a885cb 0x5ec12c40a9843e) (w 0x12fc1a785288483 0xa3c11c824d8982 0x6cc25b80a70f02 0x2941da83b10ade))))) (q (q (q (q (w 0x15e441b8b48814f 0x4c25b821f014e 0x93211cc1b30372 0x2a404d87810476) (w 0x9d42cb82730472 0x12dc0d980a70af2 0x77c4ad40a7843e 0x5ec0df815b097e)) (q (w 0x2a60538013096e 0x2a410f809b04b1 0x12fc0ef82448153 0x36412041df82b6) (w 0x29c05481df037e 0x4e10f84b70026 0x19ca053c4b705c9 0x4c0538661009e))) (q (q (w 0x2600486be8153 0x2a625b8b290151 0x26a211ccb290589 0x14a440784bf05ca) (w 0x20dc2bc83b70656 0x2a4009821f096e 0xcc17282c28153 0x12dc0ad81df0982)) (q (w 0x6c20efc013043e 0x12dc05382c5065e 0x2ca40ef80a90026 0x14411c40a7896e) (w 0x29c0bd824109c6 0x24009821f096e 0x130441c82c2814f 0x8e600b866e8153)))) (q (q (q (w 0x962054c0a902be 0x2a40be84e300a2 0x24009821f096e 0x38c3dd40a7814e) (w 0x8ee17d86f48153 0x91425f828f0a51 0xb0c01989a905ba 0x4243374033896e)) (q (w 0x6fc01984c102be 0x138c26e817b03be 0x29c11d8013043e 0x4e05382f3096e) (w 0x4a019c65b0dc5 0xcc42a5401389e6 0x56c29240a78b3a 0x1b4c02786d48213))) (q (q (w 0x12dc27984e282b7 0x1bb20bec23902fa 0x77e37586f90076 0x906398804f0e81) (w 0x91639780bb1281 0x6e647381b90b39 0x93622184490805 0x17ba139c0b90d65)) (q (w 0x66213ac11d0666 0x279a0ccc56d0b36 0x7bc479428f84c2 0x112437442c38f06) (w 0x222459742dd8886 0x62627a818885f3 0x6f217dc269119d 0x4b441041bd88fa)))))) (q (q (q (q (q (w 0xc3e1fc8aa4861b 0x8fa191c599094d 0x4b4007423f87e6 0x4b62448288801f) (w 0xb32144c5050835 0xe5420942cd87fa 0xa5e05782968657 0x1dca102c99f0409)) (q (w 0x1d7219ac6e309de 0x233419a433b89d2 0x1dca1abc03b009e 0x13c009833b8676) (w 0x34c0dd436f8076 0xb841ef80d101aa 0xdbc37d8ae11542 0xe8401d871d0676))) (q (q (w 0x6ee1ab88cd009e 0xdb21abc06104e5 0xdb61de83bf12ea 0x13021b7c00b0471) (w 0x1ee21c9c4f305b2 0x1ca21dbc4b709e6 0x14421efc04f0062 0xd7447943e386c2)) (q (w 0xc4369435f86be 0x7bc26944018dc6 0x11dc19c441383d6 0x12443cf8a348673) (w 0x110c50c441787fe 0x1f243a5441b875e 0x9942ba82250d8a 0x107e0dd877684cb)))) (q (q (q (w 0x11940da4437882e 0x4e6169813888a7 0xdae13185db06d5 0x9ec4ee441f883e) (w 0x10dc092875088ab 0x107c3bd84651106 0x17da20fc4370ea2 0x121409b44378292)) (q (w 0xb5412341378766 0x1472123c4b700de 0x17bc2fb8457958e 0x11c6219873288df) (w 0x3e223ac2951425 0xae2082c0f3020a 0x118c22f832510a2 0x119416142b9866e))) (q (q (w 0x19fc21c88a8866f 0xc0428486fb08ef 0x13cc25b81ce890f 0x73e0ff85590a2a) (w 0x12dc03787e109c1 0xc042bd81df09e6 0x1b3459c81cf0a56 0x7fc1808487042a)) (q (w 0x14c40b284ce839f 0x77c1878a16890f 0x174c2b7847b08fe 0x12262ee83230b9e) (w 0x2232247c1790dd5 0x15cc0ce44958862 0xc9c1988450833b 0x4fc16684b888a3))))) (q (q (q (q (w 0xb362bd8300827f 0x81407f854f15d1 0x109423285890d32 0x269c3258671086a) (w 0x131c37386f3093e 0x10d421284650b12 0x119424e80fb0df6 0x28f207fc6fd024a)) (q (w 0x203c193830f0652 0x12dc03782d509e6 0x2294350420587f2 0x2a8420d82e50372) (w 0x13e425b8a390312 0x1bbc0dd86eb040a 0xb3437c80fb01fe 0x89c01586a081f7))) (q (q (w 0x13d4087897d03ea 0x5d425b8a39104a 0xae07d86ed01c6 0x63c0e884e50cfd) (w 0x5140ec8a9d0e1a 0x80421440ff8d9a 0x168c2ac81c104da 0xc9c28a852915d2)) (q (w 0x43e2c4859f06b2 0x1bdc40780ff097d 0x43c16686f91672 0x1b9c379859f126e) (w 0x1bac59c86f70d9a 0xc9c16686f902f2 0x152c4ed837b03f2 0x12dc0b1817b09ae)))) (q (q (q (w 0x3ec376802b0a56 0x3ec37683b70dfa 0xae07d86ed0f96 0xfcc19588dd0a01) (w 0x89c06c825881f7 0x7544f640ff82ea 0x1a840a8806b033e 0x13e40ba80ff14d2)) (q (w 0x1bb444b86ea81ff 0x2a8435b818905c2 0x13e448e825901a2 0xac34f80ff02ea) (w 0x1a840528a26821f 0x9640cc8a69021e 0x3fc0ba84f9123a 0x204a07fc02b0d3e))) (q (q (w 0x1a4527410f891a 0x1c340e781610cfe 0x76437781db0696 0x81425e880f028a) (w 0x142436682d500de 0x1be40ef86f7096e 0x17741914189859a 0x62607f8188831f)) (q (w 0x6661588525142d 0x1be459c84f30311 0x17e207fc0ff059a 0x6620c4c1bf106e) (w 0x1a7c2cc883702ba 0x4e409b8a1682bb 0x14f4454867f00d2 0x3ec377802b096e)))))))) (q (q (q (q (q (q (w 0x10c4179800509e6 0x1bdc27980fb0dde 0x1401282f30df6 0x38c04240fb8dd6) (w 0x3fc04f80fa826f 0xfac1da817c813f 0x13f4015848d05e6 0x2622015c0ff013e)) (q (w 0x1bda04fc0e3091a 0x9437d84391152 0x253a07dc12b0cfe 0x43c2b8817f04c2) (w 0x159404a40ff930e 0x1bf4230852d06da 0x19fc03e807f01fe 0x216436488a906ba))) (q (q (w 0x1bb40bc86eb0862 0x1bec07d86e70de6 0xb3437c84e9004a 0x1bdc0158aa90de2) (w 0x5fa03ec113022a 0x94c02681f704c2 0x1bf44c385710fb2 0x25608981150056)) (q (w 0x2542dd807d1211 0x1bec07d802b0de2 0x46a03ec6f7004a 0x5e407186eb092a) (w 0x25601286fb01f6 0x212c33f808102b9 0x15b4088856d0d9a 0x19fc42586cc81ff)))) (q (q (q (w 0x1a8407f807f051e 0x34406c80df0ae2 0xac554811b0baa 0x3fe22e89be80ff) (w 0x77c2dd86fd00fe 0x3ec03e80950dda 0x1bdc27480250df6 0xac37882cd0df2)) (q (w 0x9407f86fa80fb 0x24c1bf881480ff 0x89415489cc812b 0x83c4068215127a) (w 0x1a7c03480950426 0x1bf406c80df0d42 0x47c07186ed0b76 0x9437d80fb00fe))) (q (q (w 0x1bec03e84770056 0x9609286f7004a 0x53a03ec3f90fd9 0xee413781df07e6) (w 0xac4a680250dde 0x98436682cd0df2 0x5dc1ca878880ff 0x177409d847f142e)) (q (w 0x1bac097809587f2 0x1bbc2ee832300fe 0x5dc20c407f804a 0x64207dc3f9142e) (w 0x25ec0f5855b1122 0x10844bc85a30ed6 0x188432b80fb117e 0x1bb40978ab108d6))))) (q (q (q (q (w 0x1bcc1fc841b02f2 0x29ac13086cd0dce 0x117438085890546 0x1bdc03f86fd1212) (w 0x1bc416686f9129a 0x1bbc06186fb0056 0xfcc03940fb804a 0x242422e80fb03be)) (q (w 0x1bc403f86fd0e02 0x9437780c30df6 0x1be4015894d0dee 0x1c04039407f859a) (w 0x1be4015894d0de2 0x9437783f3059a 0x2ec4aa40fb88ba 0x1774042c14f010a))) (q (q (w 0xfcc22e80fb0dfa 0xac4a683b903be 0xb3437c80250dde 0x177423d808481f7) (w 0x1bc407d89090dfa 0xfcc37b80c30df6 0xac4a683b903be 0x9437782cd0df2)) (q (w 0xbaa07dc48f010b 0x3fe04286eb004a 0x43e37e84ff02d1 0x253414785490912) (w 0x1bb416686f90056 0x5dc07f857701f6 0x21437580250dde 0x25414686fc8227)))) (q (q (q (w 0x1bc414f8515025e 0xac37b80c30df6 0x15cc03f82cd0df2 0xebc50b82d1072a) (w 0x94377817701fe 0x1fe08980850dd6 0x12a437e845d1211 0x1bec01586f1012a)) (q (w 0x1bac1fc86f70186 0x1fc1c78331010a 0x1bba07fc0250dde 0x43a089c025025e) (w 0x943778113012a 0x1bb404286eb0056 0x43e03f833101f6 0x6440c6801b0299))) (q (q (w 0xb4303897b03d6 0xa8c28c89790c3a 0x1c045588a6b1052 0x3fc37e84210b12) (w 0x43c366812f012a 0x1bb403f833106b2 0x253404286eb01f6 0x1bbc06186fb0dee)) (q (w 0x1bc437386f3004a 0x9616686f90056 0x91a010c021059d 0x118c24c402b89e6) (w 0x166446f407f8702 0x156c0e38070810b 0x242c14840718aae 0x3ee1488024812b)))))) (q (q (q (q (w 0x213a07fc2930049 0x27fc543410f8686 0x44e10f825b0f02 0xf7208ac3c70e31) (w 0x237418987c500d2 0x46e179839b07e6 0x9209cc20d062d 0x1f9446a413b8026)) (q (w 0x53e4a2873e829b 0x5763a1841f0e65 0xfdc3a68aff0e7d 0x23143a6416987fe) (w 0xbec3ca873e82ef 0x1d3457f814e82f3 0x1dcc05d843f02f2 0x94134816913ea))) (q (q (w 0x1cfc2328096829f 0x1dcc4f88775128a 0x5dc13483fd13ea 0x94134814f0e5e) (w 0x4044f589d0829f 0x1cfc440872e8203 0x1d3451a83f707fa 0x1dd4450874c82d3)) (q (w 0x5a42f087730bb6 0x1a720a7c14f0a82 0x13c39741698182 0x257c39f41778062) (w 0x9fc4bb417982ee 0x2a6c2d7810082fb 0x110c53c41018e9a 0x124454d8101082a)))) (w 0x66605688548203 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3173137230899041058820),(4,163),(5,119860593524869),(6,12080816263),(7,123709823836305),(8,119860593524871),(9,1892533),(10,119860593524883),(11,80273342496881),(16,178125984538645),(18,1474612),(21,9298199461774813986984),(22,262470492037476332793191841836),(23,999917328065257639),(24,139102516093015),(25,9297915684964470005800),(26,990910679572848773),(29,66527433515093),(37,1044962122310688903),(39,16979255381),(42,9335169515514951745656),(54,67103352950386161726840915),(55,15503892644),(56,2292184664061653044441381033279504),(57,8191327264451435757671),(58,876630),(59,76473118361778427094761634),(62,123709354033300),(63,508960090381541455),(65,62128917159968),(66,140202833830103),(67,16980386007),(68,103366442426513),(69,15503892517),(72,139654017507534),(74,636364051308989922481179598984),(75,8389402718),(78,136349576364152),(79,17114521813),(80,123154966773793),(81,53327656263688),(83,9372081034555299414190),(84,15503909077),(88,25995041365457279079464964),(89,1153045214095073440),(90,50583239565331),(97,2072801),(112,17114833103),(116,8389361717),(117,32989308690452),(119,4685968447862754230310),(120,123709488251087),(125,103915527094324),(126,1044958823038181538),(127,16980090932),(128,9408852906269580984432),(130,15089828501748629897236),(132,1017926228882399405),(133,68726724976693),(134,554003234286264358),(135,68727664648261),(136,124259109511301),(137,138552760770684),(138,16644776003),(139,92918531563632),(140,999887088206897294),(141,69823768117495332068409489),(142,2751725573),(147,56631157776391),(150,9445881502405955821775),(153,572017632124526614),(154,65894242622850079749456006),(155,140754602934487),(156,574474001664461023261721116808),(157,1892404),(158,1135044009590882452),(159,75264192551169896522088616),(160,8302007719553616126097),(161,54168272163194087940543309825207550029),(165,1315075283132653572),(166,4685981958661636603974),(167,2039920),(170,574471281581366882099606397061),(173,1139528367697362984),(174,138552828133500),(176,810742502202318980),(180,563003285440004149),(181,1324114368627277863),(182,30830043577577798159613956),(184,9187478468785342161058),(187,139096342003799),(188,140204712075376),(190,68725651234869),(191,1035923583082487942),(193,29139809861637),(195,9445746397716004733073),(196,9408857406568056324258),(197,139103322153108),(199,17114603739),(202,508963935249285137),(203,16711565462),(204,2150175607069896720337864400879620),(205,99517145038984),(206,124809469690071),(208,1040432680335081608),(212,9445872500154771898583),(213,1013431976378917014),(214,8560226107788530851973),(216,9371990951566763475142),(218,4685981958661636603942),(219,140202833838288),(221,8120885333),(222,15101255893),(223,102266259734690),(225,29140346839060),(235,6308945939),(236,98967322140813),(238,118761685925983),(240,16913375373),(246,69827377356839),(249,129756533653668),(254,14430150804),(272,1153061709319815342),(283,140202833797318),(284,9798992004),(285,1044962122311327879),(286,3837206520499544596488),(287,1153045214430683343),(288,1139547059529613432),(290,138552693096530),(292,9187550532977523703905),(293,140752589611215),(294,8302030245798761267240),(295,340319257460493890709275695937201821098118),(298,16912310364),(302,999917878961963158),(306,9187523510826513539234),(309,8389304373),(312,1482887),(313,3556909064),(314,14647106643979600658450),(315,563017031214342189),(316,127008694296791),(320,103915861745684),(324,4575283464424686731308),(325,123155436830816),(328,103915996954786),(331,3557064723),(332,468430992672546863),(334,9371513496330056687701),(336,3136315798696392441860),(337,4612235519711716900941),(339,140204712927447),(341,558512880086581315),(347,136904701550776),(348,1010196855158174857030407831584),(349,69825968529475),(350,77380661420840223558303928),(351,51683154124822),(352,26106183779),(353,69827377741871),(354,896305396087570564),(355,950348591616016516),(356,8389042212),(359,178125984538628),(365,1013428677710028948),(366,9150598491986426708088),(367,1139537711398051893),(370,127558852821127),(371,1468229559387799623),(372,1468220762757849094),(376,17114800344),(380,126455112474729),(382,1035945575865442438),(383,1139531116745236676),(385,414377898989232148),(390,123708950888593),(391,123709354033357),(396,1044953874766020741),(400,2040023),(402,15053020595190753755202),(404,8302007727800624390277),(406,47831507435527),(407,932334193106534532),(409,47831507533831),(410,1134999473396588649),(411,572025878663061551),(412,9445746396066469290144),(413,1135033558257049705),(415,3837242549296160636935),(425,66800826099900788803485832),(426,16711590023),(427,3557105681),(429,127005942423702),(431,69827377635407),(433,8302021240249244057760),(434,38387453479846891496267846),(436,139100771729555),(437,2089209),(438,37782326469237425478156364),(439,981897982155833478),(442,8302025743848468381841),(444,4685981960860659482665),(446,55615273684231603673088087),(454,572010484829118496),(457,127008760955013),(460,6632662411320140293001569326694466),(462,972894630655205523),(467,828758000491839638),(468,562979093835259945),(469,14351972260597132320786),(475,15503909030),(477,1013430327178879126),(482,14161477798),(487,136904701411492),(490,131400163369054),(491,32039928803546090067722260),(495,1139537157682937943),(497,69827377619015),(499,1139529467410686114),(509,122609976647877),(512,6198664521646495924264),(513,981897982156013608),(515,441403896880578610),(516,53332421533776),(518,8707908162161285439541),(520,2515298598248493286729032810381356),(521,468430990793498671),(523,16711950460),(525,15101288661),(526,124809602973792),(527,138546787311701),(529,37480722203630075017445420),(531,11745435798),(539,123615100264526885496700934),(541,127005942472854),(552,1135030266232471759),(553,38387564205356127261220902),(554,837770696633491517),(555,8276203600957061104902096953032736),(557,1747458235386396716),(567,18777495616066588343973959022728495108),(568,1135023662652203101),(570,1153061709319438509),(572,309519165997576282116886855726),(579,4169432591651031081001),(593,981902929958592674),(602,1121518367436087446),(605,12148162726),(612,140203303690415),(616,16980582615),(618,1139533859148005463),(620,8523395679932774629508),(621,563000534983155732),(635,508963938873499696),(641,279808000370424893023302664236),(645,262472306053458114634320543810),(646,17114833121),(647,68726725287996),(649,572025877991931983),(654,123314603042287727302688800),(655,1639378441399271468),(659,16711852216),(660,138554371571884),(669,7181500496),(672,2040033),(673,1842008535035191302),(675,139654017630382),(676,131407076245678),(677,139654017433774),(681,1842020080779714564),(682,178126185865220),(703,3837206520499544596516),(704,140754200232117),(705,122060287959224),(706,8707908162161353261224),(709,68725181480980),(710,727940178934488086356751859717),(720,4169459613797343174701),(725,563000536660934676),(726,17114800353),(727,9445746394417000456352),(728,38387453524891683795820582),(730,98531513050719486512644174),(732,16711868594),(747,1416251146015577968656245512340924377781076034),(756,17114808545),(757,1751936540138848260),(758,1117016417612955768),(759,1787965337157812228),(762,1823994134176776196),(763,1842008532686258180),(766,3252489),(767,3186959),(768,3252503),(769,37480722203628425615786028),(770,3350807),(772,3219749),(773,3252517),(775,3350821),(776,3186983),(778,3252519),(781,1769972931565568044),(783,1783483730447679532),(784,14499618272979467206722),(785,1819512527466643500),(786,1842030525603495980),(790,3187007),(797,3252549),(798,3318085),(799,3187015),(806,14610298737421724516418),(807,27381252195),(808,549493036447842323),(810,262472305868950137102397882384),(812,572019280922157135),(814,756685010740740136),(815,12349513751),(825,963850593599782998),(827,1008886589873487968),(828,1004372544080191591),(832,7969952820925654245509),(833,1384583),(839,4686017992406793510960),(844,572025879535558743),(851,1013431976379170966),(853,118761551470739),(862,8744801644812892143752),(864,12550865062),(868,508960089911697440),(872,2150098844208105591415721020260358),(878,55616122297514336965156958),(898,65289927250955563173068932),(900,508966138500735047),(902,508963935249268753),(904,1148557005549748384),(907,846777897163571333),(909,1116972980930379896),(918,3911115110478942609412),(945,69825297096763),(949,309519165997544756919495245870),(951,1482775),(959,46732801212438),(960,12349513878),(961,69827377741886),(965,46733271195701),(967,1071984270166614182),(972,118211795656837),(973,4026966066),(974,572019281996046430),(975,141303955292256),(976,138549270642784),(978,140204712886460),(979,136350247354464),(983,140204712886453),(984,140202833838296),(985,4464621033075656753200),(989,127008023158934),(990,14765711573),(993,382843355815747604),(994,122060287959175),(995,572024230469156911),(997,15973802199),(998,12349259923),(999,149741855825782718108185127149784916967428),(1000,118761685926023),(1005,69825498669118),(1012,68727664812085),(1014,118761551708308),(1015,121504424476732),(1016,69827377725500),(1018,14295670917),(1019,846777896760828064),(1020,1157562007659987028),(1022,8560307184677793996933),(1024,4169459613796068098093),(1025,68725651243059),(1029,123709689569413),(1031,1135034664614461636),(1035,101167217803412),(1038,238718270792957957),(1041,15053034108739421585474),(1042,139653480300713),(1044,69827377856604),(1045,50583239802933),(1046,53332018872373),(1047,414377898519330836),(1050,8389042226),(1053,1121515615501844520),(1054,3557031944),(1057,114905475416096),(1059,1121515067759722629),(1060,6174728277),(1061,53329065590801),(1064,123314603042287727034376258),(1065,12617949353),(1067,50583239565348),(1069,563009333223923732),(1070,828761849185075333),(1071,68725651431484),(1073,382843355278901268),(1074,136901815607429),(1075,98966181159044),(1077,6510256196),(1078,477416199010238508),(1079,46732801359908),(1083,102266125434927),(1085,53332018872340),(1087,364829504176177156),(1089,53332622876704),(1093,563003285574426677),(1097,68723436593188),(1103,65894242622850078675615876),(1104,69827377766453),(1105,9371909852130196578344),(1109,4685981960860726591535),(1113,1013430876867526816),(1114,88253540411943916274876420),(1116,8560262142083107954821),(1117,68727664713788),(1118,68727664713781),(1119,1013430876934627488),(1120,495453140528324615),(1121,16711876792),(1123,495453140528291910),(1125,1153022671824634001),(1126,8389320789),(1128,9408956494009484279928),(1129,18611342099260499994968268330653261830),(1130,572024230469492830),(1131,15235219606),(1132,127558852591782),(1133,136904701427878),(1134,118761685827731),(1135,140204511600855),(1137,140754200355000),(1139,139654017376430),(1140,314470321470415540720478142508),(1142,1008928926910283980),(1145,69827377872990),(1148,136904701575352),(1151,127005942497455),(1154,124257968619629),(1156,572025879736934494),(1159,1022418282630906004),(1161,131403989008559),(1162,9445881522744840306863),(1163,8560329700476370092167),(1165,29140078370836),(1167,999900284091367574),(1168,1153022671421964438),(1170,1071978770998018193),(1171,954842291477291049),(1172,140752589357232),(1175,9408970012501860516002),(1176,139100905914530),(1178,1153061707843043503),(1179,69827377872958),(1180,138004548583588),(1185,1482902),(1186,16711868600),(1189,5839044627),(1191,14429913266),(1193,1761461),(1195,69825498669088),(1197,12617949348),(1199,17114833111),(1200,139102651064525),(1201,1139547059596730488),(1203,17114833118),(1206,572019282063188035),(1207,103366241157280),(1210,8389484636),(1213,69827176046639),(1215,140204713017532),(1220,122060220833942),(1221,1135025313731870844),(1223,46731995906053),(1225,16980025492),(1228,16980025508),(1229,11732701255109542625326),(1230,161083554308100),(1231,8523702366),(1232,141295700902000),(1238,572024229395554366),(1239,69826370846779),(1245,9335047913926496157736),(1248,122408425186410819356295234),(1249,119688342092277903713206338),(1250,1004420928631717972),(1253,76473118397796776538341508),(1255,9445687830027510120464),(1256,119860593524848),(1262,846778996876394641),(1264,4132561606656395673604),(1265,468430992672694351),(1266,7674638256168252850309),(1271,9335065929974743072916),(1273,17114833134),(1276,572019281996005438),(1277,118761685311583),(1278,92369111253032),(1279,959367887847833733),(1281,123709823819924),(1282,7859128219301800099880),(1283,136904701427847),(1284,3136216737647807332357),(1286,123709689569415),(1288,16980582616),(1290,103366442352689),(1292,123709823819986),(1297,5704802357),(1302,6510256150),(1303,6510313552),(1304,3557031958),(1305,6509994006),(1308,15973802153),(1309,5839020054),(1311,140754603065569),(1313,129757943079076),(1314,972895731106570390),(1316,14227628085),(1318,16711950505),(1320,123153825849411),(1323,999917878962176135),(1327,2150190453584401461496005454520324),(1328,62128917299217),(1331,118761685901447),(1333,572025879736934462),(1336,118761551200403),(1337,127006747730084),(1341,140754602827983),(1346,508963937866604583),(1347,138548599619708),(1354,828744798835220500),(1355,127005942497449),(1363,563000534513369133),(1366,572010484829167638),(1367,2515298598550982996049172416266306),(1368,69826371084375),(1369,2576128492272046993798198600974340),(1370,572019281995980887),(1371,1022438075987951764),(1372,53332622811168),(1373,163426221028544491710826299398),(1374,32038674249289998237229062),(1375,1008926177124515936),(1378,9371756706103030153236),(1380,1148557008704340130),(1381,8117540287063663362181),(1383,563003285440184340),(1384,9445746397715535364256),(1385,1139547059461750880),(1386,572025878663061566),(1391,1044949476047913093),(1393,8486470664935945076903),(1394,46733808074805),(1396,69827377856572),(1398,15089828501747421814793),(1401,98963563388949),(1404,307042076292137574543114387500),(1405,572024229798355023),(1410,9371954865036054929461),(1411,140754603188431),(1412,9445579744734690410641),(1413,53329065574417),(1414,477416199211565100),(1415,2097401),(1416,2072825),(1418,1153060605177118865),(1420,262463237818372264576912883718),(1424,1153045214564942040),(1435,1148557008704086178),(1441,127558852419759),(1444,9371990951566763212966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66a0cfc0970ee5 0x200a0dcc1170012 0x73e41a82870872 0xea0efc2270471) (w 0x115434841f785f2 0x240608b0b0462 0x89410c86df0e9a 0x94c10f802504a6)) (q (w 0x2b8c2f3892083f3 0xfbc3dd809f07ce 0x92102c2570012 0x1dcc4a1820d839e) (w 0x1cbc102873f02ee 0x7e63a6877103f2 0x86441a81790ee5 0x5e64a18253004a))) (q (q (w 0x1cfc0bb8465033d 0x1dd4139802512a6 0x4ac348806102f2 0x1d343b886df03f2) (w 0x941488852833f 0xfbc1f341f98012 0x264416872f040b 0x1dcc0bb873f0006)) (q (w 0x17402c80f31142 0x48438a800904e6 0x7e405c812b0d22 0x109c0bc87710eea) (w 0x73c3b940598ee2 0x1d34004871102f3 0xad414a85e683f3 0x7e41d38211055a)))) (q (q (q (w 0x920fcc4270012 0x1640fc820f8f02 0xbe202cc74d033e 0x27fc397803b0026) (w 0x8343b8821f0372 0x8e43b881770ee6 0x38c06f80d90e7e 0x278202cc74d00b2)) (q (w 0x20bc1e18149021e 0x15a42b08aa70b46 0xa6a0cfcacf0862 0x17143b181ef0c5a) (w 0xb3c23389ad0c72 0xcf451741f98e5a 0x10cc3b083c303f2 0xe8c43782310292))) (q (q (w 0x1dd441685690ac2 0x2bcc0cf877312be 0x1cfc13080250dbe 0x53c3a6805904b6) (w 0xfbc1f38178833f 0x2439f819f0e5e 0x1d3402c825b004a 0x5dc0bc419f829e)) (q (w 0x16412d8025033e 0x1660a787710e9a 0x2ba42f5834708b5 0xa1c1968ac51236) (w 0x1fd40bbc0250172 0x40417087751296 0x1c541cd81310d02 0xfe400c80c30ee6))))) (q (q (q (q (w 0x663b881bb0e5e 0x9cc07b865f0049 0x96c01240f78246 0x18413980f702f3) (w 0x1dd200cc0190d22 0x524097810102ee 0x1c5441a82c9043a 0x6ec39783f90ee6)) (q (w 0x87432840f7804a 0x3de06180f682ef 0x14e02980490625 0x95c02380510625) (w 0xb54506805180a6 0x96c35582390836 0x3dc0dd872f07f2 0x274200cc7710032))) (q (q (w 0xeb4078841b061e 0x9142b4883481ef 0x30c3b98953004a 0x37411c40f781ee) (w 0x3dc39f419f81ca 0x1f3411c40198032 0x67c38282f501ef 0x3da0fcc26107e6)) (q (w 0x836130825702e6 0xfe4052809b0fd9 0x7e439f81bb0e5e 0x1cba109c6df041a) (w 0x219a03ec1bb00fa 0x5cc1e2807d0336 0x241098239022e 0x8340fc873f04c2)))) (q (q (q (w 0x504348407d8dbe 0x3cc0d082fd0246 0x169c2108035117e 0x1dd405c82870b12) (w 0x941fc82d70202 0x1cfc0dd81b90e5e 0x30c3b980d101c6 0x1ac002800704c2)) (q (w 0x4443974007825e 0x1c13088d70376 0xfcc23e825c806b 0x98400380350e7e) (w 0x1dc400c86df00fa 0x2ba2003c14f00b2 0xeec2514019850e 0xd61f980dd11ba))) (q (q (w 0x9202cc3f905b5 0x72c11a407d92a6 0x4461428ae90203 0xfaa089c11302b9) (w 0xf7c39c41178946 0x53e26a87368283 0x5720d0c5db0a95 0x2bc55d41b987ee)) (q (w 0x14a42c241f98462 0x84e13182b6841b 0x21bc369884b0d09 0xf3c1838145011e) (w 0x3441a7834b03c2 0x161410688db0432 0x5ec0fd89130876 0x178447c81af1686)))))) (q (q (q (q (q (w 0x4c012826311c6 0x13c425b82490426 0x15e40528196811f 0x12dc16c832f044e) (w 0x83440781b3014e 0x6844738327140e 0x12dc1248013011e 0x176c2f0800909e2)) (q (w 0x2a5a047c26311c6 0x98c00484f104ca 0x9ac393408f811e 0x4c012879f014b) (w 0xadc13188e30bca 0x105c3a840a784c6 0x23e04780a682f7 0xafa053c1050571))) (q (q (w 0xa1c287419788be 0xeb41f883c88343 0x6ce095811e835f 0xc62025c04b122d) (w 0x283409a41fb9016 0x227a09ac395071e 0x74c03c400b8016 0xdba03cc093011a)) (q (w 0x2a00ac0150022 0x14cc3b5400b8022 0x24e1fb86d48023 0x74e1fe83f70e49) (w 0x520dcc3fd0371 0x113c00a420d881e 0xe5400a4213888e 0x91e1d88134848b)))) (q (q (q (w 0xb5420d8a190636 0xe5423984028493 0x2cc1f984b10956 0x111c12783ca8167) (w 0x1fa4012424f8b2a 0x13c46686e284bb 0x9a64bd855a84cb 0x9be04982651075)) (q (w 0xa362a081250dad 0x98c46689450da9 0xa4613782f0851f 0x9720b8c3fb02e1) (w 0x295c06d80170f32 0x117445184b5075a 0x162436b8439093a 0x1504148828d0dca))) (q (q (w 0x9bc14786d30dbe 0x5c50886e2802f 0xc40ad401784de 0x5c370895f0daa) (w 0x3744ff865c84bb 0x96c4a18271043e 0x1b4a137c1cf004a 0x250c068826f145a)) (q (w 0x97437181cf004a 0xa3638b802484df 0x250c502885d13f9 0x9412d8271043e) (w 0x1b8c46681cf0da6 0x1b9413786d504ba 0x42449782b284b7 0xd3401285ab04f6))))) (q (q (q (q (w 0x1b4c22c88bd0176 0x10842b685870b32 0x174c2e886e307da 0x11ec15384af095a) (w 0x96c36b85dd0d36 0x2b4436941098dca 0x1b9212ec6e10376 0x97412d86d70906)) (q (w 0x42436a86e50bba 0x42600b825b0dae 0xd2409680850805 0x1b5408485dd094a) (w 0x1b8412d86d70376 0x1b5405986e5002e 0x177400b86e10376 0x216372825b0dae))) (q (q (w 0x1b4c12d83f90dad 0x9343d840b3810a 0x96c36b85dd14f6 0x21436980b30212) (w 0x96c36b812f0dca 0xeb41268a18810b 0xfa406d865c8167 0x1ce22e80728213)) (q (w 0x1b6417c88d50a5a 0x1b8404286df0152 0x228c04b40a9802e 0x16242e080a9025b) (w 0xfbc09640a9810a 0x2a604285c10152 0x250c012808b0591 0xbbc194408b93fa)))) (q (q (q (w 0x167c009806f0056 0x22c05486d707f2 0x286412384a88057 0x85a045c41b07f2) (w 0x151c17081d1124a 0x78c209896f12b6 0x9b4143829b004a 0x108412685a704f6)) (q (w 0xa8c310862f0116 0x14b422e846b08d2 0x1b6417c88d514d6 0x1b6c367812f0056) (w 0x1b8436f85c10d36 0x1b5c0428589002e 0x3c4059402b8152 0x1b5c01586d5075a))) (q (q (w 0x6a4201402b8152 0xfbc22585e3047e 0x1b8420086d512c2 0xac37183b9002e) (w 0x10043de86d48153 0xee400b86e10056 0x1a0422e81088167 0xdfc1c4867d093a)) (q (w 0xfbc36f81250942 0xbb421080a90dae 0x1b8420086d51376 0x1b8c05983b9002e) (w 0x2cc4dd8a670056 0x100436a83ef0dc6 0xee400b86e10056 0x45c1da865c8057))))))) (q (q (q (q (q (q (w 0x28a054c69b033e 0x15c034867d0182 0x3f416c86d7062a 0x8ec00980250152) (w 0xddc1b883270662 0xbcc3e584b70122 0x170434d84e705f2 0x1b8401586d3010a)) (q (w 0x2ec07c4013802e 0x15c034867d0252 0x1b5c56f802b0da6 0x3f41bb83710152) (w 0x137c11d83270662 0x2142e0869b0362 0xdb2051c4b705e6 0x92054c4310546))) (q (q (w 0x219401240b38446 0x3f629a826881e3 0x9dc13f821b03f1 0xc439541098b12) (w 0x72c34741178ed2 0x6a61218024825b 0x3320d8c25f0049 0x32401240cd8456)) (q (w 0x32e06580248193 0x920e5c2670049 0x55c01241d1843e 0x57e0af802482af) (w 0x920b0c22b02c1 0x217401242179286 0x88e4878024843f 0x9211dc9930049)))) (q (q (q (w 0x1ebc012423f9332 0x91e4e780248487 0x92126c8cb0049 0x205c012425b86aa) (w 0x66e0cd802484bb 0x9212fc76f0049 0x8ac4e5426790a6 0x9be2c0802484d3)) (q (w 0x92138c22b05bd 0x8ac0ec428f873a 0x36115800c83b3 0x92148c9ff0049) (w 0x8ac09f42938976 0x44e0898024827f 0x218a012c0950049 0x1ca200ec01d0036))) (q (q (w 0xe4a04ac731011e 0x13cc134822b896e 0x142a134ca73096e 0x16242e3878306ce) (w 0xa7e055858a852b 0x31e0638a090469 0x30c154c26b02b9 0x36433942b18e4a)) (q (w 0xac410b40df81be 0x87c13d829e856b 0x5e415a80df051a 0x57439282b103a2) (w 0x2f440e421f8186 0x2540278738851b 0x62c1538240812b 0x1c6a0c5c5ad0eee))))) (q (q (q (q (w 0x174214fc0650d02 0xfe43f688d10ade 0x1640c5859f027a 0xe3c122413d8bba) (w 0x91648985488317 0xf340f0c1e103e5 0x1c6c0af80cb006e 0x88c2604037851e)) (q (w 0x3401382c48197 0x280c1d881350622 0x106c50c82d50492 0x88e14384da826b) (w 0x39c2f78ab90c99 0x30c26a4249817a 0x1d440de8742854f 0x81439342b18e66))) (q (q (w 0xac406186b10e6e 0x156c32c84228563 0xac41558ab10ab2 0x209419d42ab800e) (w 0xac415382ab066a 0x13c20f42a78b82 0x9841ad833a8557 0x6ac4a742b1866a)) (q (w 0x6ae23e80e304c2 0xad60ae847d0d4d 0x1a541e082cb0235 0x1340c8817f00c2) (w 0x15dc1cf8259018a 0xac40d586e3056a 0x38c10b847d023e 0x5743a886c70f42)))) (q (q (q (w 0xe942f5411b8772 0xb3c062805b0782 0x147c334866b0c7a 0x15642ad81490682) (w 0x1c2778191031a 0x1cdc36b80e3042e 0x47e15580c30e0e 0x9cc02b84ff0349)) (q (w 0x89c108867702a2 0x2244a783a70d12 0x38c10b868304c2 0x30c35887371262) (w 0xa9c08d82ab023e 0x69c0f381eb03de 0x2443e5411b83c6 0x5262ec8474823f))) (q (q (w 0x88a0d5c5630b49 0xebc00541e78872 0x234c24f400b8762 0x255c07c838d1572) (w 0x7ae23281d7024a 0xa4a0cdc0670335 0xb54066871b00a6 0x14e1fc841b0316)) (q (w 0x1ff456584f305f9 0x15cc1d88053000a 0xf241e883750aee 0x6f41fc812105aa) (w 0x1a4c3a7841b0316 0x7640f040538246 0xd4c04682150fda 0x1403489e5006e)))))) (q (q (q (q (q (w 0xfe4569812105aa 0xb74040841b0316 0x48c349874f00a6 0x8e408c8a70800b) (w 0x204002807900ca 0x14c22482dd0bda 0x106c0c581230d26 0x494090874f07f2)) (q (w 0xde02b883d000b 0x1c64041833308dd 0x2b43b880050eca 0x15c00280f9016e) (w 0x1c6c06480ca80a7 0x66c03581570396 0xdc029802b09fe 0x1dda029c2d50012))) (q (q (w 0x26c522805503ce 0xeb43de82d5051e 0x1d040fe80ab07de 0x1f4411c405580a6) (w 0xeb41f7802700aa 0x14e029874103fa 0x12402ac17904ad 0x9c0668239008e)) (q (w 0x130c28a8378804f 0x11c0a2870c808f 0x1b8414f8693040e 0x13cc27f83090eb6) (w 0x1de42b9880f09ce 0xb6c4f7813d0fda 0xfe43b882d5004e 0x14c3a7841b0316)))) (q (q (q (w 0x9c01b828e804f 0x14c3a783f905aa 0xa4404e820e804f 0x2b4082403783a2) (w 0x5e401b404784ea 0xc9c00682fc806f 0xdcc3d384a8801b 0x2864501800d0016)) (q (w 0x13cc18981bd006e 0x106c0c583f90636 0x2e16a80270e9e 0x108422580e90eed) (w 0x2e01b874f0016 0x2c01b81cf0eed 0x4141998542801b 0x231c1ed40278572))) (q (q (w 0x126231852f05c6 0x222029c11d0dc1 0x1a4c11a827b04c2 0x2f407c801b00ba) (w 0x14e002803700a6 0x147202ec9630019 0x154c4b3877908ca 0x4ca03cc7650e32)) (q (w 0x1de2040c4650a5a 0x1403c808112ce 0x1d6c3b8800b00a6 0x1d04006803704e2) (w 0x17dc28e407980ba 0x1d9438c812703ae 0x1dc40058053000a 0x3401b82710eb6))))) (q (q (q (q (w 0x1e422e805d0e82 0x2e2a9851c800b 0x14e0c28a5f0465 0x1c241c2839905d1) (w 0x176274852d0aae 0x14542de882d01fd 0x10c06186d700ba 0x23540a685870ac2)) (q (w 0x5c37084e9036a 0xac36986cf0db6 0x10e0218abc80bb 0x2424155805d0dc5) (w 0x21436f802b0da6 0x13cc051815a80bb 0xf543e540798056 0x1e603c86e3010a))) (q (q (w 0x1b8403c81bb0da9 0x1e601586d3011e 0xd202ec05d0db2 0x12c188865d05a6) (w 0x9e41f9818b03f6 0xbcc27984b70d36 0x22627980a2806b 0x14b407e8a850219)) (q (w 0x23e0628302811b 0x26e015843f0da5 0xa642b2882b00f9 0x1ca04ec02b0da6) (w 0x188c4e086d707e6 0xa8c535826d013a 0x73436786db0a5a 0x1b7c41485890b4e)))) (q (q (q (w 0x22436c805d0136 0x157c32085b480e7 0x26e4d785c70c36 0x794086409d961a) (w 0xd7404e80a392f6 0x1b6c3478557038a 0xf0a04ec52d07a6 0x1b2421783450206)) (q (w 0x1b5c23084670c06 0x14540e685bf0bc6 0x1b3c13d86df013a 0x1b6401586d300ba) (w 0x27603986e30112 0xa2432088230285 0x1f2056c61b0c4a 0x2de01586d30f16))) (q (q (w 0x1b5c062c12f1165 0x8241bf83890197 0x2b4314868f0aae 0x14b436780b70c36) (w 0x1b6c1e9802b0da6 0x155c05b8288815b 0x14b4056831d06ba 0xd742d084f6815b)) (q (w 0xef401083be816f 0x270c2eb863b0aca 0x32c010c52d0926 0x146c0e387b306fe) (w 0x2dc1e986cf0db6 0x32e01586d30a5a 0x31436b83850041 0x2dc065855706fe)))))))) (q (q (q (q (q (q (q (w 0x1b4c1e986cf0db6 0x171a05bc52d0056 0x180c010840b0236 0x28c1ae868f0682) (w 0x14b405b80ad011a 0x1b4c1e986cf0db6 0x17404e86df0056 0xbe403980890db2)) (q (w 0x11740ce40218112 0x1b841e9809300ba 0x77402e40738042 0x8437083d30126) (w 0x13ec0aa88468113 0xa435e409d85b2 0x12f404e84c10946 0xecc4fd82c705b2))) (q (q (w 0x13ec0398089076a 0x1a6c01086e10126 0x2141e9805d08ba 0xac13286d28043) (w 0x8601086d50053 0xfaa02ec8cd0555 0x16d2039c3b501ba 0x181c2968afb0c7e)) (q (w 0xb2c134814b0db2 0x72401185610aca 0xefc1e18303028a 0x108403e80c110ae) (w 0x1b4c04286df0042 0x22636a80130056 0x14b42b0867900d9 0x11842b280a880db)))) (q (q (q (w 0x14b44848afb0bae 0x24428b87cb0db2 0x1b8c22885891052 0x1b6c36a80130112) (w 0x124401084210d9e 0x1b4c04285c10dbe 0x1e40fb40898056 0x214370808908ca)) (q (w 0x5e01586d3002e 0xa436a85e30495 0x1b5c22684450806 0xca03cc021002e) (w 0x1e428586e30a2e 0x14b446a84cd06c2 0x1b6c04280130dbe 0xe8c2b285610d9e))) (q (q (w 0x1b5401a86d9077e 0x108400b86d70052 0x2ec01586d30042 0x4fa009c02b0da6) (w 0x293413784fb05aa 0x112c01883f90ef2 0x178c3a2804f0e6a 0x11ac1b24017810e)) (q (w 0x4a010c35f0a6e 0x99c00940299472 0xce21c84708057 0xd639a804f0e89) (w 0x18a03cc1570025 0x27ca031c0d70002 0x159c0b384cf0a56 0x1c0c39d82311632))))) (q (q (q (q (w 0x50449881e304f6 0x1cfc27786ad166e 0x38410940858172 0x259a043c0850f4a) (w 0x25fc3d2835111da 0x2160618087010a 0x25fa043c1a50025 0x22607f824306a2)) (q (w 0x10e42d4807f08f1 0x24e277803a80ff 0xea04ec4ed0075 0x176c3a940a989d2) (w 0x9b44d740ad8bca 0x122c2428abe816f 0x258412784a28177 0x1f1a062c2f5075a))) (q (q (w 0xaac08b40cb8236 0x3761148368819b 0x25206fc0e301bd 0x11f405d40958282) (w 0x40e1fc85ae8177 0x121a082c1d10525 0x24045411789d6 0x1de00480768117)) (q (w 0x42051c1e90145 0xa9401240118a6a 0x861718020804b 0x7208cc4e906f9) (w 0xfe409a401d817e 0x4861088012817f 0x4a099c1510025 0x85400941358416)))) (q (q (q (w 0x4fe27a8012827b 0x4a0a1c4ff0025 0x19c009415184c2 0x5560e5801280cf) (w 0x4a0abc16f0025 0x54c009415b82ea 0x5660ac801282a7 0x4a035c06b0025)) (q (w 0x68c009416782e6 0x5be0c0817e8027 0x13040ed818102c1 0x56c2714161897a) (w 0x56c0a8825682e7 0x5fe0a2890482eb 0x8ca0c0c11110d9 0x66e05e80f50036))) (q (q (w 0x262404c887b0e65 0x3cc01c805f0006 0x1c7405c812501f2 0x3f4016419d87a6) (w 0x162421a84670926 0x56c0a882508347 0x6d655b84c2834b 0xf4c13880310129)) (q (w 0x59c0728256812b 0x12c18c823881cb 0x13cc25b809106e2 0x3d2025c2f30f96) (w 0x4e201ec03d0082 0x6fa020c13f05e6 0x94c112825702ae 0x3ae13f80ea8123)))))) (q (q (q (q (q (w 0x145c44984370649 0x4fc46c41398ed6 0x119409341c782b6 0x7364af814e8397) (w 0x41607d81570209 0x28cc05c80d11529 0x776082802a83b3 0x520f0c2911315)) (q (w 0x62a0f2c3390902 0xfe425784ab0886 0x9120f4c48303cf 0x237c2e982f30ae2) (w 0x7be23d823702a2 0x7de2918153097d 0x7560ea81db010d 0x101a09bc48d026d))) (q (q (w 0x177409b41db880a 0xc1d2882c826f 0x1dfc07c801d0072 0x82e0c588b2840f) (w 0x83e218885f159d 0x13c0a084e90e7d 0xcec44587388423 0x1cda108c4e90422)) (q (w 0x21da10ac7470152 0x58c02181530d82 0x145426784cd098a 0xe8c08785a30a06) (w 0xa1416585610aca 0x83c1e18acf04fe 0x754206410f8862 0x15c048825311ae)))) (q (q (q (w 0x49407980f901a2 0x756135875080af 0x24060895f00ae 0x245202bc14302a2) (w 0x38411082bd0502 0x7ba107c5d90b26 0x15c2ee823705da 0x43c107815c80af)) (q (w 0x54400481430182 0x1cec00382151446 0x84402b803b0e72 0x43e02b8007042a) (w 0x43c0f7c1bb043d 0x240ee405780ae 0x2bb407c405780ae 0x83c399410f81e6))) (q (q (w 0x1c9c0a880b9039e 0x10840db421180ae 0x1ccc0c7818b01d2 0x15e02b82110186) (w 0x7720c7c1250105 0x1cca02bc00900ae 0x56c1db41b7839e 0x6942ba817283bb)) (q (w 0x15d40a4818882e7 0x56c0d28935078a 0x4a0a4c5d902a2 0x8e40c4806b0242) (w 0x89c3c782f70a7e 0x6940b983c50aea 0x2409f815102b6 0x257c042401380ae))))) (q (q (q (q (w 0x672027c013009e 0x1234009826b01c6 0x13e02782a9009e 0x13e02781cd03a9) (w 0x14341544057826e 0x1f4027c057009e 0x85c0688a2c80af 0x15c02780930e6e)) (q (w 0x5ce02b81ef0026 0xec276813b0eb1 0x13c02b81730e7e 0x27144b3403b8026) (w 0x1c9c0db803b0b82 0x13e09b807d0076 0x2e4159827b1631 0x78c0fa86850256))) (q (q (w 0x11742a48a61024e 0x259c4f980e10bb2 0x1bfc3958271012a 0x1cbc02787250e4e) (w 0x1c9c0db803b0026 0x83412140578076 0x2264b380e10112 0x38601d873300ae)) (q (w 0x78c3fb827b00fd 0x494053407f8dfe 0x5e412e41278156 0x1fc07d82ac826f) (w 0x5140c681ff0256 0x212c3428127026e 0x5e412880d102c6 0x13bc00481d1042e)))) (q (q (q (w 0x1c94393805701c2 0x1cac37f872f009e 0x1434027c03b0026 0x1fba02bc03b0e66) (w 0x15c2e881870b0e 0x2c2202bc04f0bba 0x174402b859b04f6 0x15e02785dd0012)) (q (w 0x12bc49c830b097d 0x1c341bf8515028a 0x14ac342855b0ab2 0x4bc51f856d00ae) (w 0x13bc2ee84830bd2 0x4c01d872f009e 0x4c4241805680ff 0x13c009807f124e))) (q (q (w 0x56404340138076 0x1d4201dc06b0286 0x27c009404f9466 0x13e068804e80af) (w 0x156a03fc19f01ed 0x12fa04fc5c3142a 0x5c40d740e1827e 0xe9a07bc4210012)) (q (w 0x10cc39841278012 0x7dc0ab81268257 0x1cc2093c8d704ae 0x4c63bb843f037a) (w 0x5ea09bc0330e4d 0x3dc09b8033087e 0x3de002803389a2 0x4aa072c15101c9))))))) (q (q (q (q (q (q (w 0xce019874f01ee 0x3de01980c30261 0x2c82095c43f0e61 0x3dc21085e507ea) (w 0xce019847d0066 0x21a07bc95f0ef1 0x484099830500d6 0x55c01783e5037e)) (q (w 0x95c03f8577044a 0x117407180e5129e 0x5440928033093a 0x1f3a017c0090e9e) (w 0x9a43ad852d09d6 0xb2c437828d028a 0xf0c2b48565074a 0x1ddc38c8765077e))) (q (q (w 0xa0c39880c104d6 0xcc398808f04fa 0x1dc4135877701ee 0xbe01780050e62) (w 0x9ac3bb4033837a 0xcc398802f0186 0x54423e8582805f 0x1fe00481be8067)) (q (w 0x2772043c00901f5 0x2458a408f8012 0x3960048ac881c7 0x62207bc00909b1) (w 0x2410240fb8012 0x9600480248263 0x2fa099c0090499 0x2406240bf8012)))) (q (q (q (w 0x1060048040818b 0x41209bc0090291 0x2404841058012 0xbe190802e8013) (w 0x163bb80050481 0xec0ef4091805e 0xb945a4813511fe 0xee0ad813f096e)) (q (w 0x23ca006c59f0019 0x3d209ac53308d6 0xb0c436414987b2 0x2420abc4690f06) (w 0x14095800d801a 0x1cc41d0882b005e 0x160178741001a 0x3ea006c4b701c1))) (q (q (w 0x17740f4409182a6 0x1d0c450874481c3 0x3ee002802f1622 0x1d0c178816903a5) (w 0x3ec002802f1622 0xbc5888743050e 0x38c34240fb800a 0x98c2f0846514c2)) (q (w 0x38e50883fd0e6a 0x98c07181b91185 0x38e00282ab000e 0x34c2a985ef08ad) (w 0x12069c08301aa 0x73c07d80e306d6 0x38e131852681ab 0x1cdc071805d0e4d))))) (q (q (q (q (w 0xbe002802f01aa 0x1601785410009 0x52017cb110e85 0x19c11c40d58722) (w 0x2c1439a406780d6 0x3ee0e2880080d7 0xb042b584090755 0x1712095c14b0c0e)) (q (w 0x2b920a9c53308ce 0x1f1a0acc0b90f86 0x1d720b1c201047a 0xc404241418282) (w 0x142a0b4c00500ae 0x21b4479897b09ee 0x145c21682950022 0x2e400c80e901d6))) (q (q (w 0x4b411a40198b12 0x1cca096c0050386 0x10c26741718186 0x30c3a14173899a) (w 0x14b407d812c82f7 0x18542c685ee81f7 0x444209886c825b 0x8c2088c0eb14d6)) (q (w 0x32c0b941878356 0x5ce29685630ace 0x6263af80570e71 0x6763bd80570e85) (w 0x16244bd81ed0321 0x141c34c87488323 0x1cdc02b8752833f 0x6ae26a8750834b)))) (q (q (q (w 0x4061428101030d 0x1574428886d0fb5 0xa244e08a610412 0x186c31486250c46) (w 0x39c02241af831e 0xb9c0ed849d01da 0x214403d89c102d6 0x17fc308863f0582)) (q (w 0x18343078389070a 0x2bc0a5812b0c0e 0x8bc11881f9003e 0x16440a9821b0f16) (w 0x266a00fc1af04fa 0x8241c1802d0b1e 0x18a414485570ab2 0x172a016c61b0c5e))) (q (q (w 0x1d1a022c29b08da 0x1ee014875d0186 0xb418e831f0089 0x198c317807b0a56) (w 0x11600f86250c36 0x1ec29580b70f35 0x7e00f80450436 0x5443ae8143024d)) (q (w 0xe2403140458052 0x193455785fd0c02 0x344022854b06b2 0x63c4ab80f90072) (w 0x170405c81251466 0x18e47381c6808b 0x7c29a81e30089 0x2de06b819a808b)))))) (q (q (q (q (q (w 0x11403d80630a8d 0x7e2e0801f03c6 0x11610d827d0461 0x189431189c10a39) (w 0x2e4092818f008a 0x1ee01c80f880c7 0x3ca06bc0b91462 0x5ec39b407b80f6)) (q (w 0x4ae0b88726824f 0x4dc0ad83b70e89 0x54e002819d0312 0x49c02b80170ea5) (w 0x7c0a94017833a 0x600080b6803f 0x128405a802310fd 0x10cc43580d7105e))) (q (q (w 0x1a05bc0c1024a 0x1bfa00fc075003e 0x237451180670082 0x1c2c08a870305e6) (w 0x1da020c0050af6 0x108422381251086 0x119c1eb40778f7a 0x4940c784331106)) (q (w 0x139c03b87290182 0x7c00380c30e8e 0x81a00fc75d0082 0x7a03bc0b9024a) (w 0x10f44ce401f83ba 0x26405a814b0782 0xe400e8003052e 0xe606080f301f2)))) (q (q (q (w 0x62200fc075003d 0x7e002801f03ba 0x1ce401dc1510075 0x84a06bc5c1003e) (w 0x4c2ec80e5160e 0x1d0c06b80050e8a 0xea00fc01f0e72 0xf4c0a0803b8b82)) (q (w 0x24403740d7800a 0x5441e284b70992 0x1dec09f815d02b6 0x2541e9814101ae) (w 0x1ca200fc005003e 0x30c3a3813100ee 0xf4c3ae80410123 0x4dc3a2409583ba))) (q (q (w 0x2540a082710076 0x132403f403b800a 0x56c09f81510d82 0xec3a180d70ef6) (w 0x7c0e080950282 0xf4c048401f800a 0x10442ad403b8e16 0x255c10085351156)) (q (w 0x1d409280630106 0x35203fc00509de 0x6b41154091872e 0xddc039823905b2) (w 0x13cc08f82e506e2 0x1402b84b70f96 0x5b201dc03b05e6 0x63414b805f00b6))))) (q (q (q (q (w 0x1410184ef0326 0x13a039c147034e 0x1da027c7bb037a 0xf4c02787330e3a) (w 0xfcc46e804a809f 0xbcc02b804f0ea2 0xee01d875d000a 0x1cc093870300fd)) (q (w 0x5041388703000e 0x12e00f803b000a 0x1413880850e89 0xec0a0801f0096) (w 0x474005404b800a 0x1c74005ca33024a 0x11943b987430ed2 0x12c01d801f0e86))) (q (q (w 0x1ce27980be809f 0xbbc1868681150d 0xd8c0398449002a 0x1e841ab86950736) (w 0x1d0c0d5815d07f2 0x140a0804b009e 0x34a027c01f0076 0x1ce51981250306)) (q (w 0x1d0c3b4871d003e 0x12c3b9803b0096 0x17743d081e8803f 0x57400f81ab00ef) (w 0x1dec002803b0e86 0x22aa00fc04b009e 0x18c04680a30822 0x494041895701f6)))) (q (q (q (w 0xee00284e90172 0x7c524804b80ea 0x1cd2027c131000e 0x4c40278063816e) (w 0x1a027c00500ae 0x7c39d87030076 0x2e4107403b809e 0x131c0a8803b0e8a)) (q (w 0x46201dc04f003e 0xd4232800702a2 0xec1e980310026 0x1fa01dc005003e) (w 0x1c027c0b91236 0x5a409887030e8a 0x1fe01d80050062 0xf4c027ca49009d))) (q (q (w 0x20e003803b00fe 0x13e5248073009d 0x18a042c0cd00e9 0x1403f80130106) (w 0xd4027800680c7 0x1fc009808500c6 0x28c201ac0050076 0xc4c17f80910142)) (q (w 0x36c033823905ae 0x3143e283e901a2 0x6f44b083ef0176 0x8c40e480388077) (w 0x28c4001821d052e 0x30407c801d00f6 0x8c08388568007 0xcf4038401d818e))))))))) (q (q (q (q (q (q (q (w 0x30429680fb005a 0x163c4f18af88047 0x32c04688ab0abe 0x30407d80230146) (w 0x5640918007000a 0x30402283d30006 0x1a001c03b0256 0x1d4001800509d2)) (q (w 0xc40b8400387a6 0x8e0a781270376 0xec0018a230255 0x134a001c0050046) (w 0x10f4474872d0b62 0x26405a83c10856 0x188c29c84ce805b 0xb415085f50aca))) (q (q (w 0x3e403d818300a6 0x304022891b1462 0x26a016c00509da 0x188c436863d0aaa) (w 0x59408680ca8073 0x1c00e852d0072 0x2141e9802d02b2 0x4ac06080451236)) (q (w 0xc27680230262 0x46c077401d800a 0xb6276853902ca 0xc27682bb0039) (w 0x8c1e98017000a 0xe00f8035000a 0x5e38181bd0dfd 0x15c3a981bd0e69)))) (q (q (q (w 0x1c740258006803b 0x8e001801f07a6 0x164414c80fb0085 0x27e40a6879d0492) (w 0x2040248ab511aa 0x131c003833b08a6 0x75c0e587690e3a 0x8c3a1800508ca)) (q (w 0x7aa01ac01f0006 0xd423280b90016 0x1c7401187430396 0x2e00f80030ed2) (w 0xe1c091810f0649 0x7fc09e87b30d2a 0x5cc118827b055a 0x2ad408c80fb08d6))) (q (q (w 0x1c740a880070a5a 0x1405c80450ed2 0x1d440de87430f42 0x8e00284c70676) (w 0xfe40f3810303c9 0x13340c28148806b 0x158c2af810d0466 0x11443685c70b96)) (q (w 0x1c29680b91236 0x131c19d802d0ed2 0x1d440de87430046 0x2c00f8733000a) (w 0xfcc01940238006 0xb63a883b902ba 0x5741ab800f0d29 0x1b41df84210772))))) (q (q (q (q (w 0x13b41f980c1000e 0xb41dc815d000a 0x7c00587510046 0x34c4d0400b8006) (w 0x48411982af0036 0x94c004827b0432 0x34407c815103b2 0x1c7405c8a33024a)) (q (w 0x2c002819d0ed2 0x1dc00940098006 0x24007c751000a 0x26001800b0ef6) (w 0x1da438e80730ee5 0x14005819d0012 0x2c3bd800f0006 0x68c41440038006))) (q (q (w 0x24dc3c187db0022 0x2e07581808013 0xa007c0130e69 0x50c5214011839e) (w 0x8e0a28515003f 0x1d142ee812f0069 0x7600e800f0e6e 0xbcc23e81fb01ed)) (q (w 0x1d4c3a2827907e6 0x4fc00e83b90026 0x6f4394402d8312 0x152c01487470e72) (w 0x2c28581e306b2 0x145c216893711e6 0x6457487f10a9a 0x1704020826b050e)))) (q (q (q (w 0xc002802d0202 0xa605c80070022 0x182430280010295 0x159c32086470466) (w 0xf8c01e829905d2 0x29ac08081110016 0x72000c00509d2 0x14000801d84d6)) (q (w 0xc00880b9000e 0x5d439440018052 0x6c07a80d1003e 0x514326860b0296) (w 0x34385401b8a2a 0x110428a85130036 0x1fc45748569028a 0x55c14388350592))) (q (q (w 0x140dd810101d6 0xb240118186801b 0x6ec00dc00f050e 0xc05c8005001a) (w 0x66c45a400d8002 0x44414c83d90ace 0x42430585430c4a 0xa8c460864d064a)) (q (w 0x14b448482770576 0x16242748a6b156a 0x7e00380050042 0x7c00280a90035) (w 0x400680b9000e 0x13a43aa40018006 0x82c1bf82790a76 0x30442d84211166)))))) (q (q (q (q (q (w 0x1cec0de872b000e 0x360978505000a 0x6e210845d0115 0x3843b68975133e) (w 0x4bc00681bb0e56 0xc00280010e92 0x40400c40018022 0x2e4006c00709de)) (q (w 0xee400b8491000a 0x6f400180010e76 0x5c395800c8023 0x9ac05c8491000a) (w 0x3600180010022 0x73c03a87070031 0x14080800709de 0x2643680088023))) (q (q (w 0x10840a285150369 0x5e0be88930216 0x16c47982a31565 0x5c00481910a6a) (w 0x1d4381873705aa 0x1624002827709de 0x2f4057800703fa 0x73c05280110156)) (q (w 0x3600680030002 0x5dc2fa805f0259 0x189430f8a6b0c9e 0x3ac277800b0c46) (w 0x142c48277065a 0x18415186548023 0x58c29a80fd08d6 0x3ac0ab80110586)))) (q (q (q (w 0x1624002827709de 0x8042bf87c68023 0x1fc4414876b045a 0x54210815706b2) (w 0xb5420d8a03002e 0x9dc00880ab00b2 0x142c4800709de 0x22e40b040158922)) (q (w 0x1c2c03784b709e6 0x1c540c584ef12da 0xfe400282d50836 0x4bc00d4015802a) (w 0x5600a8975133e 0x1244008c0b90021 0x1c0dd872b1492 0x40068005002a))) (q (q (w 0x67c00840158006 0xcfa008ca51000e 0x65c1f081390aa2 0x75c07380ed0216) (w 0x119456a800b0012 0x4401383370d32 0x162413b84ef033e 0x145288007026a)) (q (w 0x4001800d002a 0x2400e80028013 0x9da005c0050922 0x692006c3a90ac6) (w 0xc002800b039e 0x7cc50c400b8012 0x61c0a284210a2a 0xb5405c82c901d2))))) (q (q (q (q (w 0xa1c00281bb001e 0x46004800b0006 0x5611a817f030d 0x5e28281a10e91) (w 0x16002801300d5 0x542b381170839 0x2e441a832d0da2 0xa1c16a8707001a)) (q (w 0x4400381cf000a 0xc00080090016 0x60088003002e 0x74410b817903c1) (w 0x44a001c0010e86 0xe000800307a6 0x40aa81d104a1 0xc03c823e800b))) (q (q (w 0x4c400140098002 0x13422e81b28017 0x3cc06880550dba 0x1c3411c81250d0e) (w 0x5140af80ab0192 0x50411f823b02f2 0x2439f84ef0276 0x400180310016)) (q (w 0x2404487448013 0x400580030062 0xc018800b024e 0xe0718001006e) (w 0x405980c90351 0xccc0cc80a68013 0x49404b818f023a 0x8e40b380048017)))) (q (q (q (w 0x7440aa82910012 0x94a002c00100f2 0x7440bc829101be 0x97c51d40098002) (w 0x167c21c82550016 0x40038003000a 0xa4402882388007 0xb5414781d102f2)) (q (w 0xfe420d818b0002 0x85c148828a800b 0x1400081d102f2 0x2c2001c0090006) (w 0x2c2c425898f007e 0xba002c129032a 0x1a411c40098556 0x40bc400b80ca))) (q (q (w 0x4600081d0801b 0x3fa00ac00102bd 0x407840178002 0x6e00080868033) (w 0x8ea00ec00100f9 0x411f401f8002 0x8e00082468043 0x4ea013c00104b5)) (q (w 0x401240298002 0xb600081b0804b 0x85a017c0010265 0x401540318002) (w 0x600081048057 0x260ae80090481 0xaa007c00f0e61 0x2743bc40018002))))))) (q (q (q (q (w 0x3c00080290ebe 0x74392400f8006 0x374067402b8006 0x5c00f8015011e) (w 0x1a1c01785e70042 0x13b439b8007000a 0x743818739043e 0x40148003001a)) (q (w 0x743a040058056 0x540098004802b 0x36448f40058006 0x27c012801b0016) (w 0x1a14011838b0736 0x188432b80470246 0x29ac151864d064a 0x1c9c095812f0b12))) (q (q (w 0x2ad422e846508d6 0x13b4003852d06fa 0xa439586ff0e52 0x4c0078001001a) (w 0x1a005c0050006 0x14000800b0126 0x1c02e8730800f 0x22ea002c0050006)) (q (w 0x2400c858904f6 0xc2dc802b01be 0x4400280310af6 0x16e41b58744800f) (w 0x1e0028011000e 0xc3978aad0e99 0x26018800701a2 0xa439480810e4d)))) (q (q (w 0xc004803101a2 0x26003805d000e 0x7c400485e51251 0x44016825102de) (w 0x1401380010052 0x2658780048003 0x176c3fc829d1091 0x1c0028009015a)) (w 0x10006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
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
  have u131 := (R Z3340 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1189,Z2276,Z3425⟩,⟨(R u79 Z335 79),(R u14 Z1510 14),(R u79 Z2417 79),Z3904⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1847 100),(R u100 Z2693 100),Z4082⟩,⟨Z989,Z2019,(R (R Z3101 u122 122) u123 123),Z989⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2329,Z3522⟩,⟨(R u65 Z443 65),(R u96 Z1645 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3990⟩,⟨Z777,(R u37 Z1880 37),(R u114 Z2796 114),Z4101⟩,⟨Z1039,(R u57 Z2067 57),Z3178,Z1039⟩⟩,⟨⟨(R u1 Z103 1),(R Z1337 u122 122),(R u14 Z2349 14),Z3644⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2591 114) u122 122),Z4011⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),Z2851,Z4130⟩,⟨Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211,Z1076⟩⟩,⟨⟨(R u12 Z158 12),(R u96 (R u91 Z1425 91) 96),Z2385,Z3756⟩,⟨(R u79 Z556 79),Z1765,(R Z2642 u123 123),Z4031⟩,⟨Z930,(R u37 Z1969 37),(R u57 Z2924 57),(R Z4154 u120 120)⟩,⟨(R u85 Z1112 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3303 96),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1203 u32 32),(R u37 Z2287 37),Z3489⟩,⟨Z373,(R u14 Z1520 14),Z2425,Z3909⟩,⟨(R (R u14 Z693 14) u142 142),(R u100 Z1854 100),(R u37 (R u21 Z2719 21) 37),Z4086⟩,⟨Z1001,Z2031,(R u57 Z3106 57),Z1001⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1280 121),Z2335,Z3546⟩,⟨Z455,(R u96 Z1650 96),Z2483,Z3996⟩,⟨(R u12 Z795 12),(R u101 Z1890 101),(R Z2803 u120 120),Z4117⟩,⟨(R u21 Z1052 21),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1369 91),Z2366,Z3661⟩,⟨Z495,(R u101 (R u65 Z1704 65) 101),Z2600,Z4015⟩,⟨Z897,(R u101 Z1933 101),(R Z2855 u120 120),Z4135⟩,⟨(R u21 Z1081 21),(R Z2164 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u96 Z1433 96),Z2394,Z3810⟩,⟨(R u12 Z567 12),(R Z1787 u36 36),Z2652,Z4037⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),(R u57 Z2928 57),Z4158⟩,⟨(R u21 Z1133 21),(R Z2221 u123 123),Z3317,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1219 96),(R u101 Z2307 101),Z3498⟩,⟨Z403,(R u96 Z1537 96),Z2435,(R Z3914 u120 120)⟩,⟨(R u79 Z757 79),(R u100 Z1865 100),(R u101 (R u85 Z2745 85) 101),Z4093⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2044 100),(R u57 Z3118 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2341,Z3610⟩,⟨(R u12 Z463 12),(R u96 (R Z1655 u95 95) 96),Z2487,Z4000⟩,⟨(R u96 Z823 96),(R u101 Z1895 101),Z2813,Z4121⟩,⟨(R u85 Z1061 85),(R u121 Z2100 121),Z3198,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2376,Z3668⟩,⟨Z512,(R u100 Z1749 100),(R (R Z2618 u59 59) u179 179),Z4021⟩,⟨Z921,(R u101 Z1939 101),Z2863,Z4139⟩,⟨(R u85 Z1103 85),(R Z2169 u122 122),(R (R Z3260 u95 95) u123 123),(R u85 Z1103 85)⟩⟩,⟨⟨(R u14 Z258 14),(R u21 Z1462 21),(R Z2408 u15 15),Z3824⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u100 Z1798 100),(R u114 Z2675 114),Z4043⟩,⟨Z969,(R u101 Z1987 101),(R u121 Z2941 121),(R Z4162 u120 120)⟩,⟨(R u85 Z1156 85),Z2252,Z3322,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R u101 Z2317 101),Z3506⟩,⟨(R u1 Z421 1),(R Z1551 u78 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3981⟩,⟨(R u79 Z772 79),(R u100 Z1869 100),Z2768,Z4097⟩,⟨Z1019,Z2052,(R u121 Z3143 121),Z1019⟩⟩,⟨⟨(R u1 Z90 1),Z1325,(R u14 Z2345 14),Z3632⟩,⟨(R u14 (R u12 Z471 12) 14),Z1659,(R u114 Z2571 114),Z4007⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),Z2824,Z4126⟩,⟨(R u85 Z1066 85),Z2117,(R Z3206 u122 122),(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2380 u78 78),Z3691⟩,⟨(R u91 (R u79 Z550 79) 91),(R u114 (R u100 Z1754 100) 114),Z2630,Z4027⟩,⟨(R u114 Z925 114),Z1958,(R (R Z2881 u64 64) u184 184),(R Z4150 u120 120)⟩,⟨(R u85 Z1108 85),Z2188,(R u96 Z3294 96),(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1496 u95 95),Z2413,Z3898⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1808,(R u100 Z2683 100),Z4047⟩,⟨(R u91 Z979 91),(R u101 Z1999 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4166⟩,⟨(R u85 Z1168 85),(R u100 Z2260 100),Z3328,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1195,(R u37 Z2278 37),Z3427⟩,⟨Z336,(R u14 Z1517 14),(R u79 Z2418 79),Z3905⟩,⟨(R u14 Z683 14),(R u100 Z1849 100),Z2700,Z4083⟩,⟨Z990,Z2021,(R (R Z3102 u122 122) u123 123),Z990⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2330,Z3524⟩,⟨(R u65 Z446 65),(R u96 Z1647 96),Z2464,Z3991⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 Z1885 37),(R u114 Z2797 114),Z4102⟩,⟨Z1040,(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1040⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u122 122),Z2356,Z3645⟩,⟨(R u14 Z476 14),(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2592 114) u122 122),Z4012⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),Z2852,Z4131⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u96 (R u91 Z1427 91) 96),Z2387,Z3757⟩,⟨(R u91 (R u79 Z557 79) 91),Z1782,(R Z2644 u123 123),Z4032⟩,⟨Z936,(R u37 Z1970 37),(R u57 Z2925 57),(R Z4155 u120 120)⟩,⟨Z1129,(R Z2217 u123 123),(R u96 Z3306 96),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1213 96),(R u37 Z2290 37),Z3491⟩,⟨Z400,(R u96 Z1527 96),(R u79 Z2426 79),Z3911⟩,⟨(R (R u14 Z694 14) u142 142),(R u100 Z1858 100),(R u37 (R u21 Z2720 21) 37),Z4089⟩,⟨Z1005,(R Z2033 u36 36),(R u57 Z3111 57),Z1005⟩⟩,⟨⟨(R u65 Z65 65),Z1288,(R u14 Z2336 14),Z3551⟩,⟨Z459,(R u96 Z1651 96),Z2484,Z3997⟩,⟨(R u96 (R u79 Z811 79) 96),(R u101 Z1891 101),Z2806,Z4118⟩,⟨(R u21 Z1057 21),Z2086,Z3186,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1370 91),Z2367,Z3663⟩,⟨Z505,Z1712,Z2610,Z4016⟩,⟨(R Z906 u50 50),(R u101 Z1934 101),(R Z2856 u120 120),Z4136⟩,⟨(R u21 Z1083 21),(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1435,Z2399,Z3816⟩,⟨(R u12 Z570 12),(R Z1788 u36 36),Z2654,Z4039⟩,⟨(R Z958 u27 27),(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4159⟩,⟨(R u21 Z1140 21),(R Z2222 u123 123),Z3318,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1222 96),(R u101 Z2310 101),Z3500⟩,⟨Z404,(R u96 Z1539 96),Z2437,Z3915⟩,⟨(R u79 Z761 79),(R u100 Z1866 100),(R u101 (R u85 Z2746 85) 101),Z4094⟩,⟨(R (R Z1015 u28 28) u148 148),Z2046,(R u121 Z3132 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3611⟩,⟨(R u14 Z465 14),(R u96 (R Z1656 u95 95) 96),Z2488,Z4003⟩,⟨Z830,(R u101 Z1896 101),Z2814,Z4122⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3199,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z2377 u78 78),Z3670⟩,⟨(R u12 Z516 12),(R u114 (R u100 Z1750 100) 114),(R (R Z2619 u59 59) u179 179),Z4023⟩,⟨(R u114 Z922 114),(R u101 Z1940 101),Z2869,Z4140⟩,⟨(R u85 Z1105 85),Z2170,(R (R Z3262 u95 95) u123 123),(R u85 Z1105 85)⟩⟩,⟨⟨(R u14 Z262 14),(R u85 Z1482 85),Z2409,Z3854⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1799 100),(R u114 (R u100 Z2676 100) 114),Z4044⟩,⟨(R u91 Z970 91),(R u101 Z1995 101),(R u121 Z2942 121),(R Z4163 u120 120)⟩,⟨(R u85 Z1158 85),(R u100 Z2254 100),Z3323,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R u101 Z2320 101),Z3517⟩,⟨(R u65 Z434 65),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z2457 u44 44) u176 176),Z3982⟩,⟨(R (R u79 Z773 79) u95 95),(R u100 Z1870 100),Z2769,Z4098⟩,⟨Z1036,(R u100 Z2055 100),(R u121 Z3144 121),Z1036⟩⟩,⟨⟨(R u1 Z91 1),Z1328,Z2346,Z3635⟩,⟨(R u14 (R u12 Z472 12) 14),(R u37 (R u1 Z1666 1) 37),(R u114 Z2583 114),Z4008⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,Z2829,Z4127⟩,⟨(R u85 Z1068 85),Z2135,(R Z3207 u122 122),(R u85 Z1068 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u96 (R u91 Z1421 91) 96),(R Z2381 u78 78),Z3696⟩,⟨(R u79 Z551 79),(R u114 Z1755 114),Z2636,Z4028⟩,⟨(R u114 Z927 114),(R u37 Z1959 37),(R (R Z2884 u64 64) u184 184),Z4151⟩,⟨(R u85 Z1109 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u96 Z3297 96),(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z1500,Z2414,Z3899⟩,⟨Z618,Z1811,(R u114 (R u100 Z2687 100) 114),Z4048⟩,⟨(R u91 Z980 91),(R u101 Z2000 101),Z3052,Z4167⟩,⟨(R u85 Z1171 85),Z2261,Z3351,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1198,(R u37 Z2281 37),Z3430⟩,⟨(R u79 Z346 79),Z1518,(R u79 Z2421 79),Z3907⟩,⟨(R u14 Z684 14),(R u100 Z1852 100),(R u37 (R u21 Z2710 21) 37),Z4084⟩,⟨Z992,Z2025,(R Z3103 u123 123),Z992⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1274 91) 121),Z2332,Z3525⟩,⟨(R u65 Z447 65),(R u96 Z1648 96),Z2472,Z3992⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 (R Z1888 u5 5) 37),(R u114 Z2798 114),Z4114⟩,⟨Z1041,(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R Z113 u131 131),(R Z1339 u122 122),Z2358,Z3649⟩,⟨(R u14 Z478 14),(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2593 114) u122 122),Z4013⟩,⟨Z883,(R u37 Z1911 37),(R Z2853 u120 120),Z4132⟩,⟨(R u21 Z1078 21),Z2144,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1429 91),Z2388,Z3765⟩,⟨(R u91 Z558 91),Z1785,(R Z2645 u123 123),Z4033⟩,⟨Z943,(R u37 Z1971 37),(R u57 Z2926 57),Z4156⟩,⟨(R u21 Z1130 21),(R Z2219 u123 123),(R u96 Z3309 96),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1214,(R u37 Z2291 37),Z3495⟩,⟨Z401,(R u96 Z1530 96),(R u79 Z2427 79),Z3912⟩,⟨(R (R u14 Z697 14) u142 142),(R u100 Z1861 100),(R u101 (R u85 Z2736 85) 101),Z4090⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2034 u36 36),(R u57 Z3112 57),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z66 65),Z1305,(R u14 Z2339 14),Z3606⟩,⟨(R u14 (R u12 Z460 12) 14),(R u96 (R Z1653 u95 95) 96),Z2485,Z3998⟩,⟨(R u79 Z812 79),(R u101 Z1892 101),Z2811,Z4119⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z3187,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1375 91),Z2369,Z3665⟩,⟨(R (R Z506 u76 76) u78 78),Z1730,(R (R Z2615 u59 59) u179 179),Z4017⟩,⟨(R Z908 u50 50),(R u101 Z1936 101),Z2860,(R Z4137 u120 120)⟩,⟨(R u21 Z1085 21),(R Z2167 u122 122),(R Z3258 u123 123),(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1449 21),(R Z2404 u15 15),Z3817⟩,⟨(R u12 Z576 12),(R u100 Z1796 100),Z2656,Z4040⟩,⟨(R Z962 u27 27),(R u101 Z1985 101),(R u121 Z2939 121),Z4160⟩,⟨(R u21 Z1142 21),Z2250,Z3319,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1225 96),(R u101 Z2311 101),Z3501⟩,⟨Z405,(R u96 Z1541 96),Z2439,Z3916⟩,⟨(R u79 Z765 79),(R u100 Z1867 100),Z2753,(R Z4095 u120 120)⟩,⟨Z1016,(R u100 Z2048 100),(R u121 Z3137 121),Z1016⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3612⟩,⟨Z469,(R u96 (R Z1657 u95 95) 96),(R Z2511 u50 50),Z4004⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2815,Z4123⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),Z3204,(R u85 Z1064 85)⟩⟩,⟨⟨Z139,(R (R u91 Z1391 91) u123 123),(R Z2378 u78 78),Z3689⟩,⟨(R u12 Z521 12),(R u114 (R u100 Z1752 100) 114),(R (R Z2620 u59 59) u179 179),Z4024⟩,⟨Z923,(R u101 Z1941 101),Z2875,Z4148⟩,⟨(R u85 Z1106 85),Z2181,(R (R Z3263 u95 95) u123 123),(R u85 Z1106 85)⟩⟩,⟨⟨Z285,(R u85 Z1490 85),Z2411,Z3866⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1800 100),(R u114 Z2677 114),Z4045⟩,⟨(R u91 Z971 91),(R u101 Z1996 101),(R u121 Z2943 121),(R Z4164 u120 120)⟩,⟨(R u85 Z1159 85),Z2255,Z3325,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R u101 Z2322 101),Z3519⟩,⟨(R u65 Z437 65),(R u96 Z1643 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3983⟩,⟨(R (R u79 Z774 79) u95 95),(R u37 Z1873 37),(R Z2776 u50 50),Z4099⟩,⟨Z1037,(R Z2061 u120 120),Z3155,Z1037⟩⟩,⟨⟨(R u1 Z92 1),Z1331,(R u14 Z2347 14),Z3639⟩,⟨(R u12 Z473 12),(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2588 114) u122 122),(R Z4009 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),Z2849,Z4128⟩,⟨(R u85 Z1073 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3209 u122 122),(R u85 Z1073 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1422 91),Z2382,Z3697⟩,⟨(R u91 Z554 91),(R u114 Z1757 114),Z2639,Z4029⟩,⟨(R u114 Z928 114),(R u37 Z1960 37),(R (R Z2885 u64 64) u184 184),Z4152⟩,⟨(R u85 Z1110 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u96 Z3300 96),(R u85 Z1110 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z1506 14),(R u79 Z2415 79),Z3900⟩,⟨(R u79 Z656 79),Z1817,(R u114 Z2688 114),Z4049⟩,⟨(R u91 Z982 91),Z2009,(R (R Z3099 u122 122) u123 123),(R u91 Z982 91)⟩,⟨(R Z1180 u95 95),(R u100 Z2263 100),Z3353,(R Z1180 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1201,(R u37 Z2284 37),Z3488⟩,⟨Z353,(R u14 Z1519 14),(R u79 Z2424 79),Z3908⟩,⟨(R u14 Z687 14),(R u100 Z1853 100),(R u37 (R u21 Z2716 21) 37),Z4085⟩,⟨Z995,Z2027,Z3105,Z995⟩⟩,⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1277 91) 121),(R u14 Z2333 14),Z3545⟩,⟨(R u65 Z450 65),(R u96 Z1649 96),Z2482,Z3995⟩,⟨(R u14 Z792 14),(R u101 Z1889 101),Z2799,Z4115⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u122 122),Z2361,Z3651⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2594,Z4014⟩,⟨Z894,(R u37 Z1913 37),(R Z2854 u120 120),Z4134⟩,⟨(R u21 Z1080 21),Z2156,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1431 96),Z2390,Z3774⟩,⟨(R u12 Z566 12),(R Z1786 u36 36),Z2647,Z4036⟩,⟨Z946,(R u37 Z1972 37),(R u57 Z2927 57),Z4157⟩,⟨(R u21 Z1131 21),(R Z2220 u123 123),(R Z3311 u120 120),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1216 96),(R u101 Z2304 101),Z3496⟩,⟨Z402,Z1533,(R u79 Z2428 79),Z3913⟩,⟨(R u79 Z751 79),(R u100 Z1864 100),(R u101 (R u85 Z2742 85) 101),Z4092⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2042 100),(R u57 Z3117 57),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3608⟩,⟨(R u12 Z462 12),(R u96 (R Z1654 u95 95) 96),Z2486,Z3999⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1894 101),Z2812,(R Z4120 u120 120)⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3192,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1381 91),Z2372,Z3666⟩,⟨(R (R Z507 u76 76) u78 78),(R (R Z1735 u36 36) u50 50),(R (R Z2616 u59 59) u179 179),Z4020⟩,⟨Z920,(R u101 Z1937 101),Z2862,Z4138⟩,⟨(R u21 Z1086 21),(R Z2168 u122 122),(R (R Z3259 u95 95) u123 123),(R u21 Z1086 21)⟩⟩,⟨⟨Z247,(R u21 Z1458 21),(R Z2406 u15 15),Z3823⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u100 Z1797 100),Z2665,Z4041⟩,⟨(R u91 Z967 91),(R u101 Z1986 101),(R u121 Z2940 121),Z4161⟩,⟨(R u21 Z1144 21),(R u100 Z2251 100),Z3321,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1231 u120 120),(R u101 Z2316 101),Z3505⟩,⟨Z406,Z1544,Z2444,Z3917⟩,⟨(R (R u79 Z771 79) u95 95),(R u100 Z1868 100),Z2767,(R Z4096 u120 120)⟩,⟨Z1017,(R u100 Z2050 100),(R u121 Z3138 121),Z1017⟩⟩,⟨⟨Z87,Z1322,(R u14 Z2344 14),Z3613⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1658 96),(R u121 (R u114 Z2516 114) 121),Z4006⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z2823,Z4124⟩,⟨(R u85 Z1065 85),Z2112,(R Z3205 u122 122),(R u85 Z1065 85)⟩⟩,⟨⟨Z141,(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2379 u78 78),Z3690⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1753 100),Z2627,Z4025⟩,⟨(R u114 Z924 114),Z1957,(R (R Z2880 u64 64) u184 184),Z4149⟩,⟨(R u85 Z1107 85),Z2185,Z3293,(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u85 Z1493 85),(R u79 Z2412 79),Z3868⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1801 100),(R u100 Z2681 100),(R Z4046 u120 120)⟩,⟨Z972,(R u101 Z1998 101),(R u121 Z2944 121),Z4165⟩,⟨(R u85 Z1167 85),(R u100 Z2257 100),Z3327,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1265 91) 121),Z2325,Z3521⟩,⟨(R u65 Z440 65),(R u96 Z1644 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3984⟩,⟨(R (R u79 Z775 79) u95 95),(R u37 Z1875 37),(R Z2778 u50 50),Z4100⟩,⟨Z1038,Z2064,Z3158,Z1038⟩⟩,⟨⟨(R u1 Z102 1),(R Z1336 u122 122),(R u14 Z2348 14),Z3642⟩,⟨(R u12 Z474 12),(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2589 114) u122 122),(R Z4010 u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),Z2850,(R Z4129 u120 120)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3210 u122 122),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1424 91),Z2383,Z3752⟩,⟨(R u91 (R u79 Z555 79) 91),(R u114 Z1758 114),(R Z2641 u123 123),(R Z4030 u120 120)⟩,⟨(R u114 Z929 114),(R u37 Z1961 37),(R u57 Z2923 57),Z4153⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3302,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1507,Z2416,Z3901⟩,⟨(R u79 Z660 79),(R u100 Z1846 100),(R u114 (R u100 Z2689 100) 114),Z4081⟩,⟨Z985,Z2011,(R (R Z3100 u122 122) u123 123),Z985⟩,⟨Z1182,(R u100 Z2266 100),Z3382,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
