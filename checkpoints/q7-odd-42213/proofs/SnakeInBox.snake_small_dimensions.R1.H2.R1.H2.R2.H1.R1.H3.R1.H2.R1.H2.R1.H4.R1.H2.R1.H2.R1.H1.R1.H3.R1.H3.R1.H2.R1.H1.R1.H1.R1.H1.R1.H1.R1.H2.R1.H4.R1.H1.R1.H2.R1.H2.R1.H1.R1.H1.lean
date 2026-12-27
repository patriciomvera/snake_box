import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 57349) (lf 57349)) (lf 483373) (lf 1679555) (lf 62129722695761)) (node (node (lf 13758472325) (lf 16107044899) (lf 13758472325) (lf 13758472325)) (lf 106114751766697) (lf 132506252353681) (lf 16980598971)) (node (node (lf 153933775536136) (lf 15436636262) (lf 153933775536136) (lf 153933775536136)) (lf 106115288719529) (lf 68725718556749) (lf 3227907)) (node (lf 29140078370853) (lf 1441187619047702576) (lf 127008828350631) (lf 3473719))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 14832771277) (lf 132507057660081)) (node (node (lf 44532435656713) (lf 138549740404776) (lf 44532435656713) (lf 44532435656713)) (lf 3959857203) (lf 1531274456545771588) (lf 139104127525053)) (node (node (lf 14832378011) (lf 15772319828) (lf 14832378011) (lf 14832378011)) (lf 12685107379) (lf 15101321431) (lf 3211535)) (node (lf 1368103) (lf 1597507) (lf 1958123) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 16040730831) (lf 2023635)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 22951944262) (lf 1153061709118554334)) (node (node (lf 990895282450497676) (lf 131956428636256) (lf 990895282450497676) (lf 990895282450497676)) (lf 11658900734477227950124) (lf 193520556802080) (lf 3211553)) (node (lf 100617059360903) (lf 14295867589) (lf 16980484269) (lf 3293521))) (node (node (node (lf 1140924421) (lf 131951059927056) (lf 1140924421) (lf 1140924421)) (lf 62125695672361) (lf 12396716465226540220432) (lf 16577781975)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 170428463505458) (lf 14967087323) (lf 141304224686305)) (node (node (lf 53330676293649) (lf 17047576702) (lf 53330676293649) (lf 53330676293649)) (lf 16980091053) (lf 15839543460) (lf 3260715)) (node (lf 10920940892388331929636) (lf 127008023044231) (lf 132507192058031) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 1216014783430656015) (lf 98967321215016) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 132504104607917) (lf 5704933395) (lf 9372081034554964132026)) (node (node (lf 153933775536136) (lf 16107044931) (lf 153933775536136) (lf 153933775536136)) (lf 136902151184565) (lf 139103053766869) (lf 3326211)) (node (lf 10773132750418740527108) (lf 106115557171377) (lf 1071983720075411622) (lf 3277117))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 13758931085) (lf 9445818464107209818288)) (node (node (lf 97316510998665) (lf 12080144436) (lf 97316510998665) (lf 97316510998665)) (lf 92484965266054652776169490) (lf 1531274456545656852) (lf 1139548160517701820)) (node (node (lf 14832328845) (lf 139652204838996) (lf 14832328845) (lf 14832328845)) (lf 16845856923) (lf 140202699612375) (lf 3391763)) (node (lf 56628540153895) (lf 811075) (lf 68727060930637) (lf 3211591))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 13893165199) (lf 2056371)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (lf 103916265447589) (lf 1761493) (lf 141304359002353)) (node (node (lf 14966546575) (lf 15772467302) (lf 14966546575) (lf 14966546575)) (lf 12685107381) (lf 141302345490653) (lf 3309861)) (node (lf 819750800968704134) (lf 56630687948871) (lf 1957999) (lf 3490133))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 132506252353743) (lf 141303956299961)) (node (node (lf 117110136283269) (lf 15772155968) (lf 117110136283269) (lf 117110136283269)) (lf 101717107859607) (lf 14967070931) (lf 141303956250817)) (node (node (lf 1843361) (lf 16913465468) (lf 1843361) (lf 1843361)) (lf 35738356211759) (lf 1892455) (lf 3211569)) (node (lf 97318121824421) (lf 13356277897) (lf 140203773452495) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 1053962173398220994) (lf 13577312604388730732592)) (node (node (lf 113809185431687) (lf 116559507521576) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 1532059) (lf 16912449603) (lf 1532059) (lf 1532059)) (lf 1116994424628740264) (lf 16980386013) (lf 3482023)) (node (lf 99517145063557) (lf 141300197695665) (lf 62129454243881) (lf 3326271))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 14832804037) (lf 1720444884832075838)) (node (node (lf 14832607393) (lf 15772336214) (lf 14832607393) (lf 14832607393)) (lf 68723839311931) (lf 14967038159) (lf 3408153)) (node (lf 56628540137479) (lf 1859779) (lf 13429788191944845393964) (lf 3162443))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (lf 1071953480082833550) (lf 8781650092566125265038) (lf 1126035161941164210)) (node (node (lf 3556941843) (lf 15772074038) (lf 3556941843) (lf 3556941843)) (lf 846777897163571364) (lf 16711950549) (lf 141304358969569)) (node (node (lf 122056529363094) (lf 139653412798566) (lf 122056529363094) (lf 122056529363094)) (lf 12953559221) (lf 15101304993) (lf 3375401)) (node (lf 1384489) (lf 14430101703) (lf 69826572574799) (lf 3424599))) (node (node (node (lf 9731907717) (lf 548899) (lf 9731907717) (lf 9731907717)) (lf 91882494582086001678942224) (lf 16174948557) (lf 2056315)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 1107986675685277862) (lf 9224371956933029675162) (lf 9482770506747171700928)) (node (lf 12953329809) (lf 69823216672815) (lf 57731273252903) (lf 3391797)) (node (lf 101716168319113) (lf 1613961) (lf 9372026984762366017742) (lf 3195235)))) (node (node (node (node (lf 106662426886276) (lf 3375473) (lf 106662426886276) (lf 106662426886276)) (lf 3288703013) (lf 7315529805) (lf 141303419363537)) (node (node (lf 13892706439) (lf 11275165736) (lf 13892706439) (lf 13892706439)) (lf 8855301943827497287824) (lf 14698569875) (lf 141304224768189)) (node (node (lf 12550627475) (lf 117661971955796) (lf 12550627475) (lf 12550627475)) (lf 4228358203) (lf 16980353229) (lf 3408135)) (node (lf 12148121765) (lf 1153027620096901280) (lf 909419) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 7449731143) (lf 679987)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 1761367) (lf 141304358887647)) (node (node (lf 846764701211852940) (lf 139652339056726) (lf 846764701211852940) (lf 846764701211852940)) (lf 68723839311917) (lf 1843297) (lf 3522841)) (node (lf 127005338443943) (lf 13758931077) (lf 139104396091597) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 62127843434513) (lf 16712130743)) (node (node (lf 5704687637) (lf 139650191573046) (lf 5704687637) (lf 5704687637)) (lf 846777897163456660) (lf 1794139) (lf 141304358772929)) (node (node (lf 1318945) (lf 2031851) (lf 1318945) (lf 1318945)) (lf 16980123837) (lf 1892579) (lf 3522857)) (node (lf 57727112241161) (lf 14430036103) (lf 69826438094895) (lf 3391835))) (node (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (lf 132503030849705) (lf 132505178579089) (lf 8523833435)) (node (node (lf 118209782145159) (lf 14362894422) (lf 118209782145159) (lf 118209782145159)) (lf 1107986125593821334) (lf 68725718605909) (lf 9482761497348356702400)) (node (lf 319523) (lf 1581121) (lf 13208364209916567371814) (lf 3522869)) (node (lf 828755251310133384) (lf 745549) (lf 1974385) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (lf 876589) (lf 1794253) (lf 62129722695729)) (node (node (lf 13758734477) (lf 2031651) (lf 13758734477) (lf 13758734477)) (lf 97318390276241) (lf 1728595) (lf 17114816731)) (node (node (lf 18790744084) (lf 1925187) (lf 18790744084) (lf 18790744084)) (lf 136902151184567) (lf 12839492374438441861196) (lf 3252619)) (node (lf 29139809902597) (lf 1441187619047702560) (lf 131407143297191) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 15906513101) (lf 1153054011731837136)) (node (node (lf 44533509398537) (lf 139649252048936) (lf 44533509398537) (lf 44533509398537)) (lf 3557187603) (lf 12544200348022960848916) (lf 1153060609606910172)) (node (node (lf 10403094669) (lf 131955623329876) (lf 10403094669) (lf 10403094669)) (lf 12685107355) (lf 140202833862863) (lf 3440913)) (node (lf 30239724216359) (lf 565315) (lf 1925347) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 14027448463) (lf 2023603)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 14967038151) (lf 1153061708850118878)) (node (node (lf 990895282853150860) (lf 16644833376) (lf 990895282853150860) (lf 990895282853150860)) (lf 106115557187765) (lf 193520556703776) (lf 3277089)) (node (lf 127005875364007) (lf 13758931077) (lf 15906480301) (lf 3375445))) (node (node (node (lf 2751537157) (lf 16644177936) (lf 2751537157) (lf 2751537157)) (lf 35737416605713) (lf 15101206735) (lf 16577781943)) (node (node (lf 12147925125) (lf 123158187999296) (lf 12147925125) (lf 12147925125)) (lf 170427993702438) (lf 14832853203) (lf 141304224686273)) (node (node (lf 1297089473536073744) (lf 16644964464) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 9298023808194401697964) (lf 15168209060) (lf 3309867)) (node (lf 10920940888539839889416) (lf 8486466157489704943750) (lf 140203907735759) (lf 3375457)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 1925327) (lf 13577312605488510992432)) (node (node (lf 1216014783430647814) (lf 100066832859176) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030833297) (lf 6107619411) (lf 2072701)) (node (node (lf 155035032051730) (lf 16107724912) (lf 155035032051730) (lf 155035032051730)) (lf 136901614280873) (lf 14832853205) (lf 3350935)) (node (lf 99517413531813) (lf 106115557171361) (lf 1108012517094375590) (lf 3309885))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 15906611405) (lf 1153054011731607728)) (node (node (lf 97317584773257) (lf 13087703092) (lf 97317584773257) (lf 97317584773257)) (lf 12282405043) (lf 14832804051) (lf 1153060608667254972)) (node (node (lf 14832607387) (lf 123159664394326) (lf 14832607387) (lf 14832607387)) (lf 1126003273486450842) (lf 14967070935) (lf 3522835)) (node (lf 56627600613383) (lf 1614019) (lf 68727060930605) (lf 3260743))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 16040845519) (lf 1859795)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 103916265447573) (lf 1843415) (lf 141304359002337)) (node (node (lf 14966513807) (lf 131956831289446) (lf 14966513807) (lf 14966513807)) (lf 139100906021045) (lf 17248821471) (lf 3211559)) (node (lf 1035927981531660455) (lf 56630687883271) (lf 69826572574823) (lf 3539285))) (node (node (node (lf 9731907719) (lf 12080021539) (lf 9731907719) (lf 9731907719)) (lf 62125695639569) (lf 123709085573265) (lf 16712130745)) (node (node (lf 954862087049461892) (lf 131954281152576) (lf 954862087049461892) (lf 954862087049461892)) (lf 135802102669463) (lf 16846151899) (lf 141303956119745)) (node (node (lf 12953329809) (lf 17047683198) (lf 12953329809) (lf 12953329809)) (lf 69823350956087) (lf 57731273482279) (lf 3244337)) (node (lf 101716168335525) (lf 1712327) (lf 140203773452463) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 1679437) (lf 141303419363565)) (node (node (lf 11745239183) (lf 117659019165736) (lf 11745239183) (lf 11745239183)) (lf 132504104607889) (lf 14295916691) (lf 1711436586065559612)) (node (node (lf 1794203) (lf 16913031292) (lf 1794203) (lf 1794203)) (lf 1116998273120780456) (lf 139103053717709) (lf 3514795)) (node (lf 12148088997) (lf 141300197695649) (lf 197919140266024) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 1695823) (lf 1007667)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388627) (lf 14832803989) (lf 210015244730430)) (node (node (lf 12684796045) (lf 131955757547606) (lf 12684796045) (lf 12684796045)) (lf 68723570860085) (lf 17114587351) (lf 3424537)) (node (lf 88859811084653856798556166) (lf 1613893) (lf 16980517101) (lf 3195211))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 1712209) (lf 17114800375)) (node (node (lf 5704425491) (lf 131953610063926) (lf 5704425491) (lf 5704425491)) (lf 846777897163571348) (lf 2040021) (lf 141304358969537)) (node (node (lf 122056529363086) (lf 16107044971) (lf 122056529363086) (lf 122056529363086)) (lf 139101174472885) (lf 9445746397716005126304) (lf 3408169)) (node (lf 26940786663461) (lf 15503843527) (lf 69826572574767) (lf 3473751))) (node (node (node (lf 11342520453) (lf 1597475) (lf 11342520453) (lf 11342520453)) (lf 91882494649641645491191824) (lf 14027432081) (lf 8523849851)) (node (node (lf 12282159239) (lf 14227767363) (lf 12282159239) (lf 12282159239)) (lf 1107986675685277846) (lf 1810525) (lf 9482770506747171569856)) (node (lf 15100813457) (lf 11732417495893935570990) (lf 61029808365639) (lf 3424565)) (node (lf 6789194545579406164104) (lf 1712265) (lf 8855513644349823500462) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 6241755205) (lf 141303419363505)) (node (node (lf 13892968591) (lf 15771959336) (lf 13892968591) (lf 13892968591)) (lf 8855301943827363070096) (lf 8043744303020015894674) (lf 139105067180253)) (node (node (lf 14698373275) (lf 123159530176596) (lf 14698373275) (lf 14698373275)) (lf 4094124083) (lf 9298167940976811344076) (lf 3178761)) (node (lf 11611185285) (lf 1153027620096835744) (lf 876643) (lf 3473729))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 12322920481182758518798) (lf 1666398938913718322)) (node (node (lf 10109185075051814354963) (lf 16644472884) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 33538661720085) (lf 188022327492678) (lf 9445881521099734106334)) (node (node (lf 990879889287708812) (lf 126458870415456) (lf 990879889287708812) (lf 990879889287708812)) (lf 68723570810925) (lf 53332555735073) (lf 3162395)) (node (lf 100616656707719) (lf 1745093) (lf 139104396091565) (lf 3342667))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 62128917192781) (lf 17114783975)) (node (node (lf 10182981059645083369476) (lf 12885450816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1499191) (lf 6241869907) (lf 141304224751857)) (node (node (lf 4362346513) (lf 16912449643) (lf 4362346513) (lf 4362346513)) (lf 12685058221) (lf 15906660517) (lf 3162411)) (node (lf 26940786647049) (lf 15503777927) (lf 110620845065368920025317422) (lf 3178845))) (node (node (node (lf 9731940485) (lf 15435874339) (lf 9731940485) (lf 9731940485)) (lf 106114751783057) (lf 16175079633) (lf 8523833403)) (node (node (lf 963870385950048390) (lf 15033172035) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288719541) (lf 53332555767885) (lf 3162371)) (node (lf 417827) (lf 35738356260913) (lf 13208337187768711561254) (lf 3359031)) (node (lf 828759099802173576) (lf 745551) (lf 62129856946257) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 286725) (lf 286725)) (lf 483375) (lf 1925325) (lf 62129722499121)) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 5839167571) (lf 17114816699)) (node (node (lf 18790645768) (lf 1597547) (lf 18790645768) (lf 18790645768)) (lf 136901614297257) (lf 12839492372788973043788) (lf 3260675)) (node (lf 29140078338053) (lf 1441187619047604256) (lf 1108016365720846534) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 14832738501) (lf 1153054011731837104)) (node (node (lf 82209907429036952849072136) (lf 100067638165556) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959873587) (lf 1531274456545771540) (lf 1153060609606910140)) (node (node (lf 12684845205) (lf 16644735060) (lf 12684845205) (lf 12684845205)) (lf 16845873339) (lf 15101321423) (lf 3457297)) (node (lf 56628003282983) (lf 581699) (lf 2056427) (lf 3195205))) (node (node (node (lf 9666409167489381498887) (lf 3473791) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 11879702695) (lf 14966972615) (lf 2056419)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 101716973740197) (lf 14430036119) (lf 1148555360443678942)) (node (node (lf 10805797015) (lf 138553498501216) (lf 10805797015) (lf 10805797015)) (lf 12953559227) (lf 1585320401323032608) (lf 3178789)) (node (lf 127005338427527) (lf 14295801989) (lf 139104127393965) (lf 3391829))) (node (node (node (lf 2751602697) (lf 138548129792016) (lf 2751602697) (lf 2751602697)) (lf 62126769446957) (lf 16174948559) (lf 16577650871)) (node (node (lf 14295408773) (lf 126456722931776) (lf 14295408773) (lf 14295408773)) (lf 170428463505446) (lf 16846135515) (lf 141304224555201)) (node (node (lf 1319057) (lf 138554572243056) (lf 1319057) (lf 1319057)) (lf 35738356244535) (lf 129757540286628) (lf 3326251)) (node (lf 10920940892388331929608) (lf 14027382981) (lf 140203907735727) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1794243) (lf 13577312605488510795824)) (node (node (lf 9731956871) (lf 105564391079976) (lf 9731956871) (lf 9731956871)) (lf 106114751733905) (lf 5839151123) (lf 68726792364093)) (node (node (lf 155037179789339) (lf 2031683) (lf 155037179789339) (lf 155037179789339)) (lf 136902151184553) (lf 16980353243) (lf 3416479)) (node (lf 95119098552453) (lf 141300197728441) (lf 1108016365720617126) (lf 3211583))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 14832738445) (lf 1153054011597390000)) (node (node (lf 6493974569610265067656) (lf 116560312827956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 14295916741) (lf 2089087)) (node (node (lf 10805747853) (lf 126458199326806) (lf 10805747853) (lf 10805747853)) (lf 1548349) (lf 17114587355) (lf 3277077)) (node (lf 30239724199943) (lf 1630403) (lf 62129722466349) (lf 3293511))) (node (node (node (lf 10134610055) (lf 92368640737296) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 14966972559) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973625493) (lf 2040023) (lf 141304359002305)) (node (node (lf 87971266216078) (lf 16644882534) (lf 87971266216078) (lf 87971266216078)) (lf 16980091067) (lf 15101305041) (lf 3227943)) (node (lf 1035923583082487942) (lf 12027664488512300269574) (lf 62129856897103) (lf 3359063))) (node (node (node (lf 11342520455) (lf 12214255651) (lf 11342520455) (lf 11342520455)) (lf 62126769446929) (lf 132505178595473) (lf 17249018041)) (node (node (lf 12282159251) (lf 16644571200) (lf 12282159251) (lf 12282159251)) (lf 100617327796375) (lf 14967070875) (lf 141303419248833)) (node (node (lf 15100813457) (lf 139654889193596) (lf 15100813457) (lf 15100813457)) (lf 69823350956079) (lf 61029942616135) (lf 3227955)) (node (lf 101716705222823) (lf 1630345) (lf 131407143362735) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 128655344124076) (lf 5436448837) (lf 132507192107217)) (node (node (lf 13892722831) (lf 123156577386536) (lf 13892722831) (lf 13892722831)) (lf 7084346957107568115856) (lf 14698602707) (lf 1711436585126035516)) (node (node (lf 12550627475) (lf 17046683715) (lf 12550627475) (lf 12550627475)) (lf 1116998273120764072) (lf 14832804045) (lf 3547567)) (node (lf 11342749829) (lf 869298094524989600) (lf 1621357445551800360) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 5436465223) (lf 811091)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 14295802005) (lf 210015244632126)) (node (node (lf 14832279693) (lf 16644751446) (lf 14832279693) (lf 14832279693)) (lf 35738221977645) (lf 17114587343) (lf 3473689)) (node (lf 100617059377319) (lf 1459208065340948484) (lf 16175177933) (lf 3244363))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 62128917192783) (lf 16712130791)) (node (node (lf 3556941829) (lf 16644489270) (lf 3556941829) (lf 3556941829)) (lf 828761849185206420) (lf 2040033) (lf 141304358904033)) (node (node (lf 122056529330318) (lf 16108052592) (lf 122056529330318) (lf 122056529330318)) (lf 12953559213) (lf 1859683) (lf 3424553)) (node (lf 22542605918217) (lf 13893165191) (lf 69826438291535) (lf 3490135))) (node (node (node (lf 11342585993) (lf 14227767331) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 132506252353741) (lf 8389615707)) (node (node (lf 14429642887) (lf 14228676692) (lf 14429642887) (lf 14429642887)) (lf 9076626847213796245654) (lf 53332555817045) (lf 9482770506746634698944)) (node (lf 15101075617) (lf 11732696719620923932718) (lf 61029808136231) (lf 3473717)) (node (lf 828759099802173604) (lf 114362498449544) (lf 9372026984762365821102) (lf 3309923)))) (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 7315497029) (lf 141303419347153)) (node (node (lf 927837190414786694) (lf 131952670539816) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 1744981) (lf 141304224653533)) (node (node (lf 10805797013) (lf 126458065109076) (lf 10805797013) (lf 10805797013)) (lf 4094124059) (lf 140202833862875) (lf 3227913)) (node (lf 12148056197) (lf 1153027619828400288) (lf 1007723) (lf 3506497))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 14027448519) (lf 2056439)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 22951944274) (lf 1153061709118619886)) (node (node (lf 990895282853200020) (lf 15033262176) (lf 990895282853200020) (lf 990895282853200020)) (lf 11658630518499585720364) (lf 193520556802128) (lf 3244315)) (node (lf 127005875314855) (lf 14295801989) (lf 132507057627309) (lf 3457359))) (node (node (node (lf 1140924423) (lf 126453501706256) (lf 1140924423) (lf 1140924423)) (lf 35737416605737) (lf 62128917192721) (lf 17114783959)) (node (node (lf 12147925139) (lf 13087801408) (lf 12147925139) (lf 12147925139)) (lf 34638307680295) (lf 6241869851) (lf 141304224751841)) (node (node (lf 6509830161) (lf 16913358972) (lf 6509830161) (lf 6509830161)) (lf 139100905971885) (lf 15906414757) (lf 3195179)) (node (lf 57727112224777) (lf 127008023109831) (lf 140203907735783) (lf 3277149))) (node (node (node (lf 11611021453) (lf 876579) (lf 11611021453) (lf 11611021453)) (lf 132504104607919) (lf 15101206673) (lf 17114833147)) (node (node (lf 2214764553) (lf 15033983072) (lf 2214764553) (lf 2214764553)) (lf 101717107974313) (lf 68725987057749) (lf 3187075)) (node (lf 811043) (lf 35738356260897) (lf 13208364209916567142438) (lf 3408183)) (node (lf 828759099802157192) (lf 12175328519692063703106) (lf 62129856913489) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (lf 876591) (lf 1695939) (lf 62129454063665)) (node (node (lf 1215997189231337478) (lf 17046683683) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 106114751766673) (lf 6107603027) (lf 16846119099)) (node (node (lf 18790744072) (lf 1925315) (lf 18790744072) (lf 18790744072)) (lf 106115288703145) (lf 15101305051) (lf 3293443)) (node (lf 10773096719422698307588) (lf 1441187618913386528) (lf 1108016365720846502) (lf 3178813))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 15906480325) (lf 1085498367919390896)) (node (node (lf 82209907429036952849055752) (lf 105565196386356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405331) (lf 1531270608053633044) (lf 1153060609606779068)) (node (node (lf 12684845197) (lf 138552693194836) (lf 12684845197) (lf 12684845197)) (lf 12550824091) (lf 17114603743) (lf 3522833)) (node (lf 30239321546759) (lf 680003) (lf 1941613) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 16040714439) (lf 2056403)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (lf 99517816152213) (lf 9076798001593970114710) (lf 141304359002361)) (node (node (lf 10403111055) (lf 139653010145376) (lf 10403111055) (lf 10403111055)) (lf 139101174472891) (lf 15101321437) (lf 3227941)) (node (lf 127005875298439) (lf 1630279) (lf 9298240007368015970476) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 139647641436176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416572945) (lf 14027448465) (lf 9372063017957162926262)) (node (node (lf 14295670933) (lf 12885778496) (lf 14295670933) (lf 14295670933)) (lf 101717107957927) (lf 14832853147) (lf 141303956250849)) (node (node (lf 1581217) (lf 139654083887216) (lf 1581217) (lf 1581217)) (lf 69823350956091) (lf 15839297700) (lf 3178801)) (node (lf 10920940892388331913224) (lf 1630405) (lf 132507191861423) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 1925339) (lf 13577312605488242360368)) (node (node (lf 96216999387271) (lf 11274838056) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 1269907) (lf 2031811) (lf 1269907) (lf 1269907)) (lf 864792845495992488) (lf 15101305037) (lf 3449251)) (node (lf 11611218085) (lf 141300197728433) (lf 9076870067985174806694) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 15906480269) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 117659824472116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 14295916693) (lf 210015244730478)) (node (node (lf 12684894357) (lf 14362173526) (lf 12684894357) (lf 12684894357)) (lf 35738222026805) (lf 140202699579599) (lf 3375385)) (node (lf 56628540203047) (lf 1728707) (lf 13429734148749316948012) (lf 3342663))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 16040714383) (lf 1728691)) (node (node (lf 1220629) (lf 12214689846) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 1843413) (lf 141304358969585)) (node (node (lf 999887088542466190) (lf 138553901154406) (lf 999887088542466190) (lf 999887088542466190)) (lf 106115557138605) (lf 17248821469) (lf 3309863)) (node (lf 1035927981128999046) (lf 12027736546106338197510) (lf 62129856897071) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 12885426211) (lf 92918464454789) (lf 92918464454789)) (lf 91880723694654925561987088) (lf 15101206733) (lf 140754200477880)) (node (node (lf 14429642899) (lf 138551351017536) (lf 14429642899) (lf 14429642899)) (lf 828762948696850582) (lf 14698569883) (lf 9482770506747171700960)) (node (lf 15101075617) (lf 69823216705591) (lf 61029942616103) (lf 3375413)) (node (lf 101716705222821) (lf 1712325) (lf 140203773255855) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 6241787981) (lf 132507192107185)) (node (node (lf 11745222791) (lf 126455112319016) (lf 11745222791) (lf 11745222791)) (lf 8855301943827497320616) (lf 14430134419) (lf 141304224768237)) (node (node (lf 14698111123) (lf 17047249022) (lf 14698111123) (lf 14698111123)) (lf 1531963) (lf 16980353237) (lf 3383707)) (node (lf 99517413499013) (lf 1153027620096901296) (lf 893035) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 7449747535) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837769598330101906) (lf 990909030104334484) (lf 141304358985967)) (node (node (lf 14832607373) (lf 138552827412566) (lf 14832607373) (lf 14832607373)) (lf 68723839311925) (lf 9371954918371161194702) (lf 3490073)) (node (lf 96218610196615) (lf 1679557) (lf 16175177901) (lf 3260747))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 53331750412305) (lf 16712130775)) (node (node (lf 5704425477) (lf 138550679928886) (lf 5704425477) (lf 5704425477)) (lf 846776247694688404) (lf 136354475983060) (lf 141304358904001)) (node (node (lf 122056126677134) (lf 2031723) (lf 122056126677134) (lf 122056126677134)) (lf 139101174472877) (lf 13060772241828601151522) (lf 3457321)) (node (lf 57727112241189) (lf 15503909063) (lf 69826438291503) (lf 3539287))) (node (node (node (lf 756683911430455428) (lf 14362001443) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318524493969) (lf 123709085556881) (lf 8389615675)) (node (node (lf 14429905047) (lf 14362001475) (lf 14429905047) (lf 14429905047)) (lf 1107986675685179542) (lf 68725987057755) (lf 9482770504547611443392)) (node (lf 303139) (lf 11732696719070832541742) (lf 13208364209916567371846) (lf 3506485)) (node (lf 792726454291169416) (lf 647245) (lf 9372022478413690945710) (lf 3342691)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 7315628109) (lf 141303419347121)) (node (node (lf 1187857) (lf 16644374568) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 51132995510293) (lf 141304224653501)) (node (node (lf 12684894363) (lf 14227955796) (lf 12684894363) (lf 12684894363)) (lf 4228341811) (lf 15101321435) (lf 3326217)) (node (lf 810742502202318980) (lf 9445602263833815416992) (lf 1941739) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 14966989007) (lf 2023651)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 188022327492678) (lf 1153061709118619870)) (node (node (lf 990895282853200012) (lf 15772418144) (lf 990895282853200012) (lf 990895282853200012)) (lf 11658900736126696767532) (lf 1585320401323032608) (lf 3293467)) (node (lf 127004935774343) (lf 1613957) (lf 16980484301) (lf 3178833))) (node (node (node (lf 2751537159) (lf 15771762704) (lf 2751537159) (lf 2751537159)) (lf 26941055115281) (lf 12396644407632502292496) (lf 17114783927)) (node (node (lf 14295408787) (lf 116561118134336) (lf 14295408787) (lf 14295408787)) (lf 1396149973036711974) (lf 12765696388745191374874) (lf 141304224751809)) (node (node (lf 6510092321) (lf 17046683755) (lf 6510092321) (lf 6510092321)) (lf 16980091061) (lf 15839543492) (lf 3244331)) (node (lf 10920688686960707141640) (lf 127007486173319) (lf 132507192058063) (lf 3293533))) (node (node (node (lf 13758505101) (lf 1925155) (lf 13758505101) (lf 13758505101)) (lf 132503030849681) (lf 16174948497) (lf 16980599003)) (node (node (lf 153933775536136) (lf 15435874371) (lf 153933775536136) (lf 153933775536136)) (lf 136901614297269) (lf 68725987057741) (lf 3195139)) (node (lf 1351717) (lf 35738356162593) (lf 13208364209366475784230) (lf 3424567)) (node (lf 385069) (lf 1695949) (lf 62129856716849) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aa24b7c3c90975 0x190c17b49718a2e 0x20ac3f342ef85de 0x15044b9c73305ef) (w 0x36427e810312eb 0x25e615582f292ef 0x25ee071819105b1 0x12f24bec6730d65)) (q (w 0x18c4250497f890a 0x18c435949818d1e 0x55402a84509307 0x13024c2c2490a4a) (w 0x1cbc4c3c7170f9a 0x2124c5c1071313 0x36415f44298852 0x1f324c7c29f131b))) (q (q (w 0x20fc3bd4991907e 0xb844cac72f1327 0x3644cbc29f0206 0x266e41a88329333) (w 0x267e347899d8fca 0x18c00549a18a82 0x68c16f49a380be 0x1d7c0c3820906e2)) (q (w 0x1c0437e87030e8a 0x2724d2c00b0df6 0x19342c349a7849e 0x172c35849a98c86) (w 0x26b62d986a29357 0x264439749af8cfe 0xb824d9c4bd1363 0x1e0c35989b58c66)))) (q (q (q (w 0x1f5438787131086 0x147c20849b78fa2 0x18e425e49b98a4a 0x26f614f82e09377) (w 0x12924dfc67d0d45 0x20fc41e49c1890a 0xb5c0f882d29387 0x43c06e813883e3)) (q (w 0x271e36389be938b 0x272645d88bd117e 0x272e45c85b31179 0x273636f86dd11c5) (w 0x27344a286eb11dd 0x274631e86a2939f 0x274e45d84d31159 0x23b44eac4d311bd))) (q (q (w 0x19f436686a693af 0x276e41f87c293b3 0x5bc47649dd8f9a 0x277425d49df9286) (w 0x278e41a879693c3 0x279636986c711dd 0x27944b686df11e1 0x27a641787b293cf)) (q (w 0x1f8a4f5c67d0d4d 0x27be41e89ed907e 0x208c31d49f18a86 0x14cc35f48238e2e) (w 0x25ac36688ec93e7 0x1f4a4fac9e712d2 0x27e63ff89f7903e 0xbca4fdc9930edd))))) (q (q (q (q (w 0x20d43e249fd8cbe 0x157a500c7e513ff 0x27b43e64a038b66 0x162a503c4bb140b) (w 0x1fb43f54a0987ae 0x150c506c79d1417 0x28464f18770941f 0xb02509c66505e5)) (q (w 0x1f1a50ac70d0ee2 0x18c43574a179056 0x286e41687869433 0x14fa50ec8390d25) (w 0x1214251453f9402 0x287e33e86a48947 0x1e52510c36b0d65 0x1b2c4f54a23907e))) (q (q (w 0x289e4c98794944b 0x28ae1c28a2985be 0x852516c64305a5 0xa7c1604a2f8502) (w 0x194c32b89389463 0x28d641f88189467 0x1ee251bc5b30d55 0x8241fe87630fc2)) (q (w 0x16842f282149473 0x28f615782d29477 0xf6400c4a3f81c2 0x290e1a986a69483) (w 0x1d96104870b0ec9 0xbba522c9830975 0xd7c3534a478376 0x292e34082149493)))) (q (q (q (w 0x62526c8350ee1 0x16e4355490f921e 0x1fb43bb4a4f8a32 0x62529c7c914a3) (w 0xd7c1694a558566 0x29660da82ee94af 0xe1a511ca231079 0x14fc2544a5b9422)) (q (w 0x29763f687c88a7f 0x297e32986c70cdd 0x2902530c30b0cdd 0x20fc3fc4a41875a) (w 0x298e33c86b28ff3 0x1042532c67f09e1 0x18e42534a678a1a 0x1d8e3b1820894d3))) (q (q (w 0x292251aca351079 0x295417a4a6b8a22 0x29b60de866307b6 0x45e24c811709e1) (w 0x552537c28503f9 0x26aa538c16f0a4e 0x260c25e4a739446 0x1c5c3e6883d14eb)) (q (w 0x295e1558a5694ef 0xe0a53cc36b05c9 0x189c37a4a27944e 0x29f650882be94f7) (w 0xdac49986cf1271 0x29fe1c3838304d2 0x2b2540c5a70ac1 0x9141ca4a8380f6)))))) (q (q (q (q (q (w 0x237c3698928950b 0x278e4f18832950f 0x20d43a94a898706 0x109c2e34a8b8ee2) (w 0x11142768536951b 0xe1a276c155029a 0xeec2b14a8f94fa 0x2a4e34386509523)) (q (w 0x204a54ac639057d 0xdb42ed83fd13d2 0x27a60bf81e09027 0x1c4c42187d51489) (w 0xb7c3bf87830e1e 0x5fc2b04a4586d6 0x2a6641587d0952f 0x2a7625d8a9b9086))) (q (q (w 0x291431986391442 0x2a7e33e86ba948b 0x1dfe421882b0efd 0x1c02550c6b305be) (w 0x2c3af8aa39052 0x2a9e1d9855e954b 0x8bc2e34aa98b4e 0x7f2555c55f0ac6)) (q (w 0x2ab62e38229045e 0x852557c1150281 0x20ac3aa435d86ba 0xd72559c81b1563) (w 0x2a8c3da435d8696 0x1a3a551c3fd0016 0x282c2a14ab59062 0x267e4cf853c956f)))) (q (q (q (w 0x1a4a55cc6490d89 0x27b43bd4abb933a 0x1c5c3bd82e293db 0x2afe1e28aaa957b) (w 0x1a42560c29f0579 0xaac16a4ac39066 0x2b1e2d3855e958b 0x13c2515c36b1455)) (q (w 0x14342784ac98226 0x16fc2af4acb8226 0x2b3e2df8560959b 0x852568c29f05bd) (w 0x299a569c34d06c2 0xdc2184a678a32 0x104410a80190b8a 0x4fc0898111017e))) (q (q (w 0x2fe5338ad30286 0x104400c867f022d 0x299c05f807f00f6 0x2b5e0c9856095ab) (w 0x1aca56ac16515a9 0x1c2c3844ad993de 0x1c2e15780cc8e13 0x158c114861f1519)) (q (w 0xc2c0c9856103fa 0x2a06540868e951b 0x194256dc0dd0031 0x2a9c2504add8562) (w 0x1c343f2854095bf 0x2b8e4c8883095c3 0x1e0c572c7ed0fa9 0x1c5c3e684ba95cf))))) (q (q (q (q (w 0x1bf43d183b495d3 0x2bb61fe87b115d7 0x3ea577c3e7158d 0x13b40a98af18186) (w 0x28f606e8a3c95e7 0x295a57ac97b0032 0x1a5c2af4af781ba 0x2bee158821495f3)) (q (w 0x25f257ec0e314ad 0x210c2a0869306fa 0x1c5c38787e31062 0x121425d87cd0fa2) (w 0x2b4257fc4fd0ce6 0x5fc2b14b0186d6 0x2c1633f86509607 0x852583c53709d2))) (q (q (w 0x19fc34084110b8a 0x299c56986ab0d4e 0x2c26563868e94cf 0x1042585c3b30ac5) (w 0x2924355867f0b7e 0x1a4a586c4f306be 0x59c0aa4b0f8ce6 0x26764ce85449623)) (q (w 0xe0a589c3e70ac5 0x150258ac541141a 0x57c2428a07940e 0xc2c18688a7115e) (w 0x13f41e3866f0986 0x2c660af8540962f 0x21643b8815d15c1 0x13f431c84850582)))) (q (q (q (w 0x20dc3474b1b81b2 0x129458ec7c70e1e 0x9140588b1b163f 0x169c21781c90496) (w 0x158c2af817f03d6 0xe6a58dc0d909fa 0x1a4c590c159065a 0x1c5c3f188310a82)) (q (w 0x22bc24284bb0f9a 0x214a591c4fd0612 0x15040ac815d016a 0x12ec3e687170fc6) (w 0x2c9627e88e1090a 0x2c22593c4850975 0x15043f2870d1066 0x9145918b2502be))) (q (q (w 0x2c6c58b81c90496 0x130c1f683e707d6 0x19c434184110cde 0xeb422286bd0b4a) (w 0x160c02b8655078e 0x1a4a58bc4fd0b02 0x28441c14b1b9512 0x1dec5684b23857e)) (q (w 0x22ba592c8310e2e 0x13f45408b2507ae 0x10f42de84109503 0x10f61d6862b0c4a) (w 0x160c32a8b170d85 0x238406c89c0962f 0x1f1c2a0815f114e 0x20dc386870f0fca))))))) (q (q (q (q (q (q (w 0x2c9627e8b091066 0x2c9255dcabb0a81 0x1af433884c307ce 0x2c9618182ff0d86) (w 0x19ba594ca050a81 0x160c32a8b17164a 0x130c3614b178b02 0x2c9626989188987)) (q (w 0x59405a4b2b8986 0x914083806510ae 0x724448815f0496 0x22b4184830b13ae) (w 0x1cbc3c182e3053e 0x1f343ea87170e26 0x19bc0d088c70982 0x2cbe5638690965b))) (q (q (w 0xe1c3cb870d1066 0x19c40af8269066e 0x224435e89d713a6 0x2cb40de830305fe) (w 0x134c1f683e707d6 0x2cac02b83c70cde 0x2cae32a85830b02 0x248a596c2690709)) (q (w 0x2cc626983eb0c56 0x7b612281ed0391 0x2cce02b866f1662 0x134c1f586231245) (w 0x1a1410a8b310452 0x2ccc0e186bd0b4a 0x2c5c59585830caa 0x2cae3428214962f)))) (q (q (q (w 0xe1c599c9e30d21 0x5642764b35866e 0x2ce657382e2966f 0x231a59dc29f0982) (w 0xf1c59d8b3d89a6 0x2d062698928967f 0xc0c1848b3f13a5 0x291459e4b3f8342)) (q (w 0x6841e389d71687 0x1a442fd8542968b 0x20f441987eb0d5e 0x1e7438b870d0e26) (w 0x2d1e33987950f2e 0x9a45a4c4d31121 0x274c19b8b47070e 0x2d2e2d58690968f))) (q (q (w 0x2d1e4eb815f168d 0xe1a59bc539166d 0x2b0a5a6c62b04a6 0x188c3cb85a70e1a) (w 0x134c1298923070e 0x274c19b83eb1662 0x2d1c4ea815f0b06 0x2cfc3398b4505fe)) (q (w 0x229a561cb41164a 0x2d0c598c8c11676 0x6f4185830d1682 0x6841e38b251586) (w 0x1ce638a87389587 0x2b0e58b83d71585 0x150a59fc1670739 0x19543374b4388ba))))) (q (q (q (q (w 0x1512561cac3168f 0xdac5404b4f88a6 0xc340f588a7148a 0x229445f86730cde) (w 0x16040d08655078e 0x285c41b4a81837a 0xecc34784a9142f 0x2d462b085630b4e)) (q (w 0x13f42c08b538ce6 0x18c42524b5581b2 0x1c4c41b87c90d26 0x2d5e3b987770e1e) (w 0x2d544788337131e 0x298454080d909fa 0x195433781eb061a 0x2d545a988d896ab))) (q (q (w 0x13f42c0866f03d6 0x298454080d9037a 0x59c1cc4a818caa 0x1c0c380800a96a7) (w 0x2d660bf8b5096ab 0x2d5c15f82c30c66 0x12925adc4fd066e 0x20dc31c870f0f8e)) (q (w 0x1f1e5ab8693057e 0x23645aec3030cdd 0x2aa42544b5f853e 0x1c4c41b87c90d1e) (w 0xb043b987770e1e 0x36432a8b5f16b2 0xb040bf8b129553 0x12943e487130eee)))) (q (q (q (w 0x23c455486310c66 0x2c5c27e858116b6 0x2382554cac301b2 0x1f3425d88c916ba) (w 0xa7c25287c30e2e 0x2c4e27e83c70c72 0xb025adc17f0acd 0x20dc387877316b2)) (q (w 0x19cc27e8ac70d1e 0x12144f084a48ee7 0x12a41d98772906f 0xb043bb87130f92) (w 0x19541eb8b1316b2 0x19cc3e383370b02 0x2b0c06c8aa909fa 0x27860b8839a8f93))) (q (q (w 0x1f1416086390949 0x9141cd4aa98ee2 0x2d6608881509627 0x2c4c5afc32d0d25) (w 0xc0c0b388310392 0x2bfc3e688a70e2e 0xf5c45784850976 0x19cc27e8057078e)) (q (w 0xdac596889296c3 0x41a596c15f148a 0x1cbc4338b6380ca 0x1f3421787170162) (w 0x121431584bf0b8e 0x82c125824502be 0x72447889390abe 0xf5c1f383ed07d6)))))) (q (q (q (q (q (w 0x258445f82ff0612 0x160c02b83c71146 0x2d9632a866f0b02 0x194406380cb02ad) (w 0x6420185370d12 0x18ac162819d0b8e 0xf9c1f5855f0ac6 0x1a2c29c83ad07a6)) (q (w 0x84c125824507ae 0xbfc0e4820b0422 0x1f243378b6516c2 0x195458b8ac31502) (w 0x1a2c2c0858300ae 0x2a0624a8a928f93 0x2b0e06c83370f8d 0x2c5e38787e70a81))) (q (q (w 0x114c5b0c5a70c4d 0x2d9e20e868e96cb 0x16ba5b4c2530709 0xff43d886fd1016) (w 0x2b6e01a8ada96d7 0x2db60e18afb05e5 0xb425b7c0cf0951 0xbdc3aa4b718556)) (q (w 0x1d6638a875885ef 0x1c543c24b7383ca 0x25ec15780188f0b 0x6e410a4b7585a6) (w 0x2de6088813e96ef 0x1de2518c0d91461 0x2a9410447798e2a 0x2dee2d3868e954b)))) (q (q (q (w 0x2aa25bec19916e1 0x5fc5854aa981b2 0x3643e28aa90952 0x18cc5ab82be9553) (w 0x2b0c19b80d91617 0x2d5e3af82089587 0x1a3a5bfc63705bd 0x1f0c41884a50c62)) (q (w 0x18cc31c8b1e9703 0x2e163da83fc9707 0x8525c3c35115e9 0xd2410a4b898686) (w 0xc2c5ba8b8b86b6 0x2e364748b8a96eb 0x1a4a5c7c9e30d29 0x20cc2508b918c62))) (q (q (w 0x20725c9c70d0f8a 0x2e563f4881d903e 0x25925cbc5450c22 0x259a5ccc6c70d9e) (w 0x2e665cc896d0db6 0x2e6e524864905ad 0x2e76341852d1591 0x2e7e3b888350e61)) (q (w 0x1e7c30887151041 0x2e8601a82d28e2b 0xb025d1c19916d9 0xc343374ba581b2) (w 0xada5d4c6df174f 0x18cc51040c98192 0x2eb617f8b709757 0xe125d7c5c10d51))))) (q (q (q (q (w 0xbfc4bc4bb18f32 0x2ed62e085609767 0x158c5dbc3b3094d 0x2eee31986b29773) (w 0x2ef61728995020d 0x129c5dfc9ff0e61 0x1bf437d800a9783 0x2f0e08981568dfb)) (q (w 0x54257ac30b15e9 0xc244774bc5821e 0x2e1c54281c8978f 0x5640af88ef06a2) (w 0x22841348b98970f 0x23bc0dc836b070e 0xb4c19683511716 0x19bc5c38103019e))) (q (q (w 0x2f2646b895d0caa 0x11fc1f284731555 0x9144328165016a 0x22840e480650496) (w 0xb8c14e8bc90616 0x1cbc3ca878305ca 0x1f343ea87170e26 0xf1c1d688d7097e)) (q (w 0x25742c080570342 0xb4a5e4c05b090a 0xbfc5c58bad15b6 0x2f45d14adb8556) (w 0x2eb416980350032 0x257432a82ff0556 0x19425d1c3ad00ae 0x8541928bb3018e)))) (q (q (q (w 0x158c0ce81990032 0x70c15583e71746 0x160402b8655075a 0x2f1c5c34ba392ba) (w 0x1c5c397810702be 0x2e8c5e484bf0f9a 0x121402b83c7075a 0x1d5a5c3c3d7126e)) (q (w 0x2f1e39a8ba3903e 0x1bee0058aeb0df5 0x12fa575c72f0205 0x12140818bc99362) (w 0x3641e3815f1797 0x24dc5c388bd179b 0x2cec46b4bcf87ae 0xf1c5e788ef0606))) (q (q (w 0x22f41eb89370342 0xcb45bc4bcf970e 0x8bc03f82c3042a 0x158c2af8aab02fe) (w 0x5640ae886517a3 0x1cbc3b7810312ba 0x1f3446b87170386 0x20dc25d8b3b09e6)) (q (w 0x12140d088ef0dd2 0x2f4e32a866f01b2 0x1c5c0af80d915d5 0x2f345e94bd58f9a) (w 0x2e1c45e8bcf07ce 0xf5c49b8581078e 0x2f3e59c84be970f 0x36441b4bd3853e)))))))) (q (q (q (q (q (q (q (w 0x15025ecc4fd17af 0x2f7638b8bdb8fc6 0x20ca5efc6010a89 0x13f45034be195c2) (w 0x2f8e1e3815f090a 0x1502595c5a51655 0xe1c3ce87130fd6 0x2f960e18ada8fd7)) (q (w 0x2f9e2528bbf0205 0x2fa64b08adb117d 0x229a5f5cbbf0949 0x2fa436988e915b6) (w 0x18cc5844adb8386 0x1e0c25082e30766 0x1c5c38987c31062 0x230425f87cd0faa))) (q (q (w 0xb4a584c4850da6 0x33c14e863316be 0x20c43c184a505c6 0x1f5438b87130f86) (w 0x236418484bf0f9a 0x2b6c58488f1117e 0x15c0d083ad17c6 0xf1c27e84850b02)) (q (w 0xcf450d881095b7 0x90c21b85fb0bb6 0x1abc11183190b2e 0x14f4349868f12fa) (w 0x1c3c3f188311086 0x12ec3e687d10e2e 0xf1c56d867315fe 0x204624284fd0ad2)))) (q (q (q (w 0x286e0bb817b1749 0x2bba56dc52d0d89 0x2f644084aef8b02 0x2e0c3b94811878e) (w 0x3642c083e7158e 0x2b0c47086d31272 0xf5c3e4881109fa 0x129457087c48ee7)) (q (w 0x40a5ecc6311613 0x18e45f34be38e62 0x2e045c18abc97d3 0x68446483e7158e) (w 0x1f2440884fd0b02 0xeb45f283d7170e 0x1dcc457893100ae 0xf5c5c387c91022))) (q (q (w 0x2dd65ba81c89707 0x77c3aacb170ea9 0x2c5e032815d04ce 0x2c5c47081671509) (w 0x6401880b110b2 0xb4c16c82af02fe 0x2a16122824b0342 0x1c344198ac70d29)) (q (w 0x23840af8a7f0f2e 0xf9c542832d06a2 0x15c1d683eb07da 0x2b1e1d984a0950b) (w 0x1a4c2d3863115bd 0x2c5e41987c50d2a 0x1c044d18975020d 0xcc4104875f0e06))))) (q (q (q (q (w 0x23dc27e8b170672 0x2c5e0af892f10ee 0x1c0c38089a3020d 0xce419882090ebe) (w 0x1c34398879714fe 0xc24470815f162e 0x8dc0dc8893150a 0x34c5f288c916ea)) (q (w 0x1dcc4578b83019e 0x23dc43b892f1262 0x160402b83ad1022 0x2e1c27e87c907ae) (w 0x1dce0b583948ebf 0x1f0c25280cf16e9 0x23a425f87cd0e2e 0x121402b83c7075a))) (q (q (w 0x17fc0f2888c9023 0x14f407e81b90bfa 0x1d4441b85411022 0x2cc43e687170fc6) (w 0x68417186330d5e 0x23043ea87130f06 0x12ec3e8870f1086 0x4f2408c3c7090a)) (q (w 0x33c0ac8b3715e2 0x92c4d18105020e 0x1c0c0e4888d0e02 0xff41af87b515ea) (w 0x204427984fb09ea 0x18cc15386af0ba2 0xeb44608b3105c6 0x21bc36380570342)))) (q (q (q (w 0x1b6c47588e711b6 0x210c3e687170e5e 0x1c4c3c187d10e1e 0x279c24284bb0faa) (w 0x1b7c1eb88e10d16 0xdca41bc3c70ebe 0x1ecc4178a7f8f1a 0x1acc2e885d307fa)) (q (w 0x2e9431982a10d5e 0x36425383b31606 0x13ec27a8be5114e 0x236c2c08057075a) (w 0x1f0c3b788e911ce 0x1c3c42187cd0e2e 0xf1c24284bb0fa2 0x2f5c45347b385b6))) (q (q (w 0x23ac41b87b317ca 0xeb447089e711d2 0xf5c3458057078e 0x1ece3af86db0dbe) (w 0x57c2c08ae11551 0x12145ea84ba8fa3 0x2a161b58998906f 0x11cc554c1130821)) (q (w 0x2b4c0b280bf027e 0x2b864158732817f 0x2c0e0818af18f32 0x2e400c807b017d) (w 0x1ccc0814b179262 0x150c387c7e70e1e 0x1ed41fe84550e67 0x2c5c4d187010e06)))))) (q (q (q (q (q (w 0x3641d6806510b2 0x57c47b8877125e 0x1c0e158832a8e03 0x104410a87b58226) (w 0x15845678bb50d2e 0x1c443ab81df02fe 0xf4c38081090e6a 0x70c4498ad304d2)) (q (w 0x24cc54288c9037a 0x13d45e689311272 0x3643e884f309f6 0x160402b81a1075a) (w 0x1c060af86db0d8e 0x2b5403d8a55160d 0x11741e9884f017e 0x15042a184f308a6))) (q (q (w 0x1f340e187170fc6 0x121452284bb114a 0x22bc45f88b71172 0x68429c83c7075a) (w 0x1c460af858100ae 0x1d5e57b8afd0031 0x1f4602b83ad05fe 0x59405a805b020d)) (q (w 0x150c229845d10a2 0x1f3438b872f0fc6 0xf1c52284bb11a6 0x59457947e782be) (w 0x19414e8867160e 0x1cbc3c1810705c6 0x1f343ea87170e26 0x236445183d3097e)))) (q (q (q (w 0x57c29c83c70fce 0x72412582450fcf 0xeb43e8835f15ea 0x1c442c080570342) (w 0x1b1c36d87b30e02 0x121432a83d70ebe 0x1c5c3bd82e48fa3 0xdac59689a38f2a)) (q (w 0x2f941af88c915ea 0x1f4449889391266 0x1b6c3d987010e22 0x19541e383ad0d8e) (w 0xf5c3af80570342 0x1c4633e86bc8e03 0x299a3d9c96114cd 0x295649887d18386))) (q (q (w 0x2c9c52a8a791191 0x29560d083c7075a 0x195453cc7111271 0x1dec3e68a55164e) (w 0x1c041e98583078e 0x1eca52ac3d70ebe 0x1ece32a81c30e22 0x1ecc579c71111b1)) (q (w 0x6e43f347b38caa 0x18ac2428a670496 0xeb40f688c911a2 0x16042c180570342) (w 0x13cc5034af78d5a 0x169449886a3090a 0x18cc3574a078b3e 0x70c5038a66962f))))) (q (q (q (q (w 0xf1c1d687b315ee 0xf4c1f5866f0b06 0xf5c32a875f0e02 0xc2c45747b382be) (w 0x29144998a85165a 0x92c3f34a0782be 0x258445f8a6116ea 0x40c5e980cf0e22)) (q (w 0x16041d68a79090a 0x18ac503872f02be 0xfac02b82db03da 0x1c5c3ca87b30b06) (w 0x1954380866f14aa 0xf1c0d083d70ebe 0x22fc18488f08f67 0x29e42428bd30e22))) (q (q (w 0x23223f3c66f0342 0x2bca503c8e10606 0x23c252ac66f0606 0x1f9e3f38a550e22) (w 0x1f4647487d11181 0x7241ac81671625 0x1f445d4830314ab 0x195402b866f075a)) (q (w 0xb6c5d48a548fa3 0x2cc4586881094ab 0x295447088e911d6 0x1f4416d81ed0c56) (w 0xfac1e987b30fce 0xf5c3af87010cde 0x68432a83c7075a 0x2c92380c58300ae)))) (q (q (q (w 0x1ece380875f87ae 0x1ecc2698b451251 0x1c042c181c30e22 0x248453347d18caa) (w 0x1c041d683d309a6 0xa7c17147d18fa2 0x22b459d875e8fcf 0xc2418184d3118e)) (q (w 0x19541e3866f0fa2 0x24623e8c7010342 0x2956522881187ae 0x24a40d083c7118e) (w 0x1f4436f88df0d8e 0x2be43284a678e02 0x1c5c3e684bb0906 0x114c1f285430fc6))) (q (q (w 0xedc2af43e5878e 0x19fc34b841114f3 0x1f3425d84830ca2 0xf1c1d687e30e2e) (w 0xeb456a4a859242 0x150c22e88571242 0x246458383e5150a 0x70c17383d707a6)) (q (w 0x15c29c865514ce 0x1b6c49186c70b02 0x1f4436f88df02be 0x29143af43e58e02) (w 0x24a40d083c7148b 0x1f4436f88df0d8e 0x1d5c4634a678e02 0x1c0402b83ad14ce))))))) (q (q (q (q (q (q (w 0xc405f43e587ca 0x158c42b85c1033e 0x150422e84f30abe 0x261c49087e30a86) (w 0x70c1e983e70ebe 0x15c1e383ad037a 0x57c36d89230b02 0x1f4436f88df07ca)) (q (w 0x291446340bf8e02 0xf1c46f8929017e 0x1b1c36f87010342 0x26c408340bf8fa2) (w 0x1d5e2ff854287cb 0xb8a05fc4d3017d 0x158a3e8c4bf0c72 0x18e425f4a45878a))) (q (q (w 0x1dec3e687d094cf 0x2b560b38394950b 0xe1c579caf1020d 0x19cc1b58b1a95ef) (w 0x2c1e5ee8a8495f3 0x2bd60dc8b8b15e9 0xf1c1eb8b071231 0x2c1e38081a102be)) (q (w 0x50c09e807f1551 0x24a2586c85702ca 0x6841e386cf14aa 0x231c05f89270f92) (w 0xeb402b892117ca 0x2c3252ac4d30e02 0xe1c03280cf065a 0x1cbc3ca81070206)))) (q (q (q (w 0xf4c48c8a850e2e 0x2954491826907ae 0x2bd44488b0709e6 0xeb40af8be5118e) (w 0x248402b81a1078e 0xb4a52ac70109a6 0x40c583c0cf06a2 0x57405a8856961b)) (q (w 0xb8c14e8b0d02b2 0xfb43ea87130f06 0x1d7c1e384c107d6 0x237c18481a10e5e) (w 0x231c122824b14aa 0x1c4e38084d30386 0x1c4c38b8a850f65 0x6841e381c3118e))) (q (q (w 0x2f92389c4d30e02 0x134c4908057075a 0xfb4546475f8e02 0x1f24389875f0392) (w 0x15c2698921124e 0x1c4e05f87010b02 0xd43afc1670285 0x2aac217822f033e)) (q (w 0x16041f3855f0ac6 0xcb419b88df037a 0x2484347869109e6 0x2fc4938b3b118e) (w 0x1c4c45683c70342 0x1ece57785f90e02 0x1f343eac3c70981 0x1c5e3d988310e2e))))) (q (q (q (q (w 0xe1c3d9cae90f29 0x2a1c0af833704d2 0x224438b86310ce6 0x1f2459d88c7037a) (w 0xf1c0d080bf124e 0x1c5e3808713115a 0x2d923e6c0d50211 0xe1c2a1869104a6)) (q (w 0x261c3ca87e31062 0x24a40af83370ce6 0x248c37486cf11be 0x22b42c183c70e2e) (w 0x1c0449387c90e26 0x2fe3808811017e 0x2fa380c10f0279 0x18cc34940bf89a6))) (q (q (w 0x1c343b88833057e 0x1c4e3cb83828e1b 0xafa38bc82d0e75 0x158239dc73714a2) (w 0x28142a1477183d2 0xa2c05947c98982 0x124c15986509023 0x261e08780cc9067)) (q (w 0x124c1598a5181be 0x2ba6506854494ab 0x1dee3bd883f0ea1 0x4f2577c6db0c55) (w 0xc9c3284b0d8226 0xcec34843298652 0xc8c1b14b1b8b56 0x2cb634286c48647)))) (q (q (q (w 0xe1a598c24b0139 0x2b9c25f4b3784ce 0xd3e1a78b8895cf 0x126a5a2c19d05a9) (w 0x19442d4b65818e 0x10bc0bf80b103be 0x9a45bac55f0ac6 0xc2441f88e30ea2)) (q (w 0x2cec4a088b1150a 0x2254465892b0c56 0x13541f583e707da 0x1b0c34184450822) (w 0x84c12584c30d7a 0xeb41e381a10392 0xafa0f6c05703da 0x268c1c24b8393f6))) (q (q (w 0x24ac59d88b09347 0xf1c0d084d51196 0x160c05f81ed14c2 0x195426186550b02) (w 0x170c2af41ed8b06 0x2cac222841107ce 0x1af436185a50d06 0xeb432a81ed0386)) (q (w 0x195433785830b02 0x130e17f866e83db 0x7b45c3c4d5128d 0x112455441ed817e) (w 0xeb44dc815502a2 0x2aa621385609373 0x7925c4c0bf170d 0x170c53c4ba99566)))))) (q (q (q (q (q (w 0x1b1410a86830822 0x16041d68655165a 0x2e24368893f0b06 0x70c1e980bf03da) (w 0x2f36269891a8b07 0xe1a5e9c0bf01b2 0x18e45db4bd59606 0x1ddc3e282bf17a2)) (q (w 0x1cdc39887ed106a 0x104429685828f8b 0x1b4449f83ad076e 0xf4c05f81ed1712) (w 0x170c14b80b68b07 0x2aac2af807f08e6 0x1f14082805b0b06 0x134c48d8ac309e6))) (q (q (w 0x2f540ac815b10b6 0x24fc2c0833717a6 0x9a40e886c7128a 0x1b4c47186cf1282) (w 0x2fc0f68b890da2 0x2f9445845838386 0x24fc02b83ad0b06 0x2fc0f68b890da2)) (q (w 0x1d445ba8aaa8b07 0xfb41f583e7107e 0xf1c1eb892b150a 0x232c134893f0b02) (w 0x160c0e4824b048a 0x250436386d311c6 0x15c0e881a10d9e 0x2fc0f68b890da2)))) (q (q (q (w 0x160e5c182e28b03 0x68419b829f17a6 0x1b4c47186c7128a 0x160444a81bd1196) (w 0x7b45c486d1017e 0x1f1457a88b08f8b 0x225449f8057075a 0x2e2436880bf0b02)) (q (w 0x4640ab41ed83da 0x2d94328458181da 0x169420785a3120e 0x20fe31a85768f8b) (w 0xe741cc827b069d 0x2a1604d8152920f 0x1aba57ac0930169 0x28d43074b658b96))) (q (q (w 0x20ac4214a358d5e 0x19542ac858a96eb 0x2e2603e81429707 0x2eb25e8c5eb0429) (w 0x12925d0c2ab1742 0xd3a5e9c97f13ba 0x8525ebc35312ba 0x1afa5eec34506aa)) (q (w 0x20bc3d24be58a4e 0x15f44fc84be8f4b 0x15402b82f48afb 0x2fbe22385f497db) (w 0x2fc62ea85d71471 0x161a5f9c6350af5 0x20ac40d4bf58ab2 0x206e2bc87fd0c16))))) (q (q (q (q (w 0xe7413e8bdd0731 0x2dd65ba87fc97ef 0x28d241ec9db1079 0x207c3ff49db8ce6) (w 0x17241e3858e946b 0x2fee3758b4697f3 0x2ff60d083c70b15 0x12fa5ffc1c305e1)) (q (w 0x14443534bf397e6 0x300e088832a9803 0x3016014802b05b1 0x1a92603c1110279) (w 0x12144964c098b66 0x1b945354c0b923a 0x12e025858a981b 0x1af258ecb1d0941))) (q (q (w 0x19341684c0f8c8a 0x304e32682d49823 0x1592384c7090015 0x9f41a74c158452) (w 0x259c1358866982f 0x306e04981549833 0xbc260ec08d0169 0x19f435e8c1f849a)) (q (w 0x288c35a4c218cbe 0x2ffe3318bfe9847 0xbba612c66312f1 0x172c3054c278342) (w 0x9a413388609853 0x1e7e3d0879e90c3 0x30ae177824b02a9 0x50a616c481016d)))) (q (q (q (w 0x89414b4c2f8062 0x30ce04a84509863 0x25fa61acb2b0d79 0xbc23ffc7ff13ee) (w 0x20ac3fe49f780a6 0x20ae2da8a788ffb 0x29e61ab83470429 0x161261bc5911299)) (q (w 0x12145e94c398ab2 0x1afc2f28b2a97a7 0x305c1cc4c3b8d86 0x19142b24c17873a) (w 0x30fe59586be987b 0x1b0a620c3530731 0x269a360c6c10c7a 0xcc21446c3889e))) (q (q (w 0x269e0278b308853 0x17da344c5a50d11 0x16842f845f78b42 0xf8e1d683e28be3) (w 0x126a2f9c5a10be5 0x16842fa449b875e 0x171e2cf85c68beb 0x322598c6591765)) (q (w 0x196426140c9864e 0x130e2d08bee864f 0x16ba2d8c5970b61 0x5e40d945af8b2e) (w 0xaa60bd82a88367 0xf321dac3a30769 0xe941e743cd874a 0x176e2cc85da879f))))))))) (q (q (q (q (q (q (q (q (w 0x61a2abc59b0aad 0x5dc0c4418782ee 0x291e0798a468313 0x2db25d0c2ff1741) (w 0x83c21e4b6d8cc6 0x2ab62cf8aac887b 0xe624dcc1691371 0xeb45364bef82d6)) (q (w 0x2fc62cc8bf094db 0x26924c2c2471309 0x1c1c00549a582ee 0x1bfe37f800a8e0f) (w 0x112005c7050015 0x1ca405d40458e32 0x2ee39580ba8e0b 0x82238cc75b0411))) (q (q (w 0x1d8410447298eba 0xaa63b682a88413 0xff2395c7b107f9 0x1ee41fe475b8f6e) (w 0xff63dd83fc8ebb 0x137a21dc7bd0875 0x1fcc2ab44df8fb2 0x1db63fb85568ec3)) (q (w 0x155a3d8c7f10aad 0x209431d45578fea 0x18ee413863a8f6f 0x137a382c8350e09) (w 0x20d43db44df906a 0x1c9640f87248f6f 0x1cda21dc81f0875 0x1e8439347378fda)))) (q (q (q (w 0x2ee3d080ba8e4f 0x1caa38cc82d0e31 0x20bc37f472b905a 0x1ca641787288dff) (w 0x1c723d0c82f0f61 0x20a43a3471d9052 0x1d36414874c8e8f 0xaa23d8c8291009)) (q (w 0x20a43b042a99052 0x1eae40a87aa8ec3 0x822005c8150015 0x20543ad4209902a) (w 0x1cfe3f0873e8eb7 0x1eb23d3c7e10f4d 0x1f843e047ad8fc2 0x1eee3f087de8f73))) (q (q (w 0x1d72383c7e10e0d 0x1e4c3c8475d8fc2 0x1c7e3c9871e8f23 0x62203c4070031) (w 0xeac00c43af875e 0x1e4e43980188757 0x623dec9050031 0xeb400c43a18742)) (q (w 0xec61d88018875b 0x62200c4010031 0x23d400c440d881a 0x1f6646e80188f83) (w 0x623efc9130031 0x242c00c47e1922e 0x1fc647c80188fdb 0x623f9c8c50031))))) (q (q (q (q (w 0x23f400c47f59202 0x201645580188fef 0x104200cc8550031 0x442084017802e) (w 0x5600a84108023 0x1db2208c301148d 0x5f42ab476d82fa 0x1e860be87a08aaf)) (q (w 0xbba3b0c17d0ec1 0xa84552481596da 0xb0c15f81830546 0x5400b890e903f) (w 0x162a412c9590022 0x20a60de88278cc6 0x20b6424878505c1 0xb52417c2310d4d))) (q (q (w 0x22ca41ac193055e 0xb5242ac8b90b96 0x26dc4bf48738322 0x23160de85869157) (w 0x11740f38ab30c21 0xaf246ec26b00ca 0xd416848f594b6 0x12242438aa291f3)) (q (w 0x4245df84a891fb 0x27fc53482be9203 0x8a45254905949a 0x1f1a485c6ab0d4e) (w 0x19f435f47c79616 0xa1c13d82149227 0x115422d83fc922f 0x29a61568c029497)))) (q (q (q (w 0xe6c48b8aa38d02 0x2ace1348386954b 0x2c2e0bc817703c1 0x19fc29584951595) (w 0x2db639c88209597 0xabc24b80ef0199 0x218a066c0dd021e 0x245a621c959122e)) (q (w 0x41a622c85111a2 0x20342d84c478e72 0x27bc2a04c498eba 0x298e27a8a631897) (w 0xbca626c2a705c1 0x199415582fb01ee 0x13d42504c4f91aa 0x314e27a854098a3))) (q (q (w 0xb8262ac65d1225 0x1a043534c578c72 0x316e04a80b298b3 0xd061a082090f11) (w 0x3176366853318a9 0x214a005c00b0e59 0x6a42bd472d82ca 0x318621586a698bf)) (q (w 0x318e298852b1049 0x4400a80170fb1 0x319e03d80b698cb 0x258400880150fc1) (w 0x1ec03880b698d3 0x30760358c1c98d7 0x44636c467016d 0x2b2637c07b00e2)))))) (q (q (q (q (q (w 0x31ce0468c7180fa 0x151263ac2fb05e5 0x76c0844c7788b6 0x31e64e1872e83b7) (w 0x256a63dc4fd0a89 0x31f62cb859d0d22 0x1e3a63fc7870679 0x320618c83750412)) (q (w 0x1a4a641c59d0d1d 0x19743624c858cee 0x31ac60e890e990f 0x3bc07a890e9913) (w 0x8ec11e86b09917 0xe9c1d184a0847b 0xb5c1558312991b 0x59c1cd4c8f85b2))) (q (q (w 0x324e36b839a9923 0x9ce13987190ecd 0x3256230872b0f7d 0x325e15582fb05a5) (w 0x2d5a64cc6c9153d 0x320a154c31f0552 0x86c34a431f8b2e 0x326e1988c849907)) (q (w 0x36a64ec16b1925 0x35c084400b8016 0xd4c64b40db80c6 0xfec1fc8460993f) (w 0x1f74069850487f7 0x32865c2875b16aa 0x328e2ce85990d5d 0x1aba652c3d70b09)))) (q (q (q (w 0xe0a653c543086e 0xaac63a4ca986ce 0x32ae01c83aa98eb 0x320a656c05f020d) (w 0x7541714c83843a 0x4245e381e6995f 0x32ce3178ca69963 0x319265ac0e7096d)) (q (w 0xa4c4284c6591d2 0x19ec3584cb791a6 0x25423680b29973 0x32ee00b83ac88db) (w 0x59c61d82890735 0x205c2ed4cbd8dae 0x205e3408c028bb7 0x1d8a654c3311951))) (q (q (w 0x161a65fc25504ba 0x1fc2660c5e10386 0x24c400b8011002a 0x32260b28c889987) (w 0x2c3a1bbc78f06ed 0x19143624cc5865a 0x332624784c6998f 0x332e57087990705)) (q (w 0xe12666caf10211 0x14344124c239846 0x1a043544ccf8a32 0x270c5d582e099a3) (w 0x1b5c61d4bab9326 0xa2413e8c3499a7 0x39c64b4c358dae 0x19fc4124c9786a2))))) (q (q (q (q (w 0x278614989e099ab 0x17243574cd78dc6 0x1614126821499b3 0x16ec32286810b16) (w 0x209266dc6ab0d4e 0x11c44124cdd8bbe 0x1ec0594cdf88ca 0x2a265448b0e99c3)) (q (w 0x25f2671c6810d49 0x17842c64c4b9896 0x3336666838499cb 0x2aea673cbc703c5) (w 0x546554ce98ce6 0x33b6322858699d7 0xe0a677c7851005 0x121c6284cf19666))) (q (q (w 0x258400b8c6898a3 0x33ce42486b498d3 0x33d636d835f149d 0x287a67bc0f713f9) (w 0x2f1c0834cf98d8e 0x295a67ec1e519f7 0x5ac4834cff819e 0x340627e8540920f)) (q (w 0x340e144827d0429 0x424682c9730a85 0x131c325858a9a0f 0x342e27e88d69a13) (w 0x32ea686c35105b1 0x2ca65dc3d107b2 0x543f64d0f84fe 0xb82688c955002e)))) (q (q (q (w 0xe1a689c7951326 0x2e3e19c85ab171e 0xe1a68ac1130271 0xdac5d549e393c6) (w 0x161412681c89757 0x2b845d84d178b16 0x2eac3ca83849763 0x6a44d14d1986d6)) (q (w 0x347619686949a37 0x33e247cc8f905a5 0x29cc1c24c6198c2 0x27bc3574a738ce6) (w 0x19cc35749ef8a82 0x33de1558cf69a3f 0x348613f80930165 0x2b2691c5e50d79))) (q (q (w 0x11042fa4d25811a 0x34a664688f29a4f 0x20321e6c0430799 0x20362d783b50f4e) (w 0x34ae1b481af05bd 0x1c1c696c1b105c5 0x10d42bb4d2f8ec6 0x34c62a18437886e)) (q (w 0x7ea699c263070d 0xbc269ac0750342 0x17242bc4d37836a 0x16140f685869a73) (w 0x34ee32986ad03db 0x126a69ec3370d21 0x4d40574d3f818e 0x350622283e2826b))))))) (q (q (q (q (q (q (w 0x19426a1c65f0e21 0x177461a4d458936 0x169c2b34c358cb6 0x12e024804a9a8f) (w 0x12f26a4c5b50c59 0x281425e4d4b8c62 0x1b343884d4d8a82 0x3546049814c9a9f)) (q (w 0x15126a9c5cb0d69 0x158a6aac60f172a 0x267434a4d579826 0x356631f8562933b) (w 0x15826adc491096d 0x12da6aec5b70332 0x193c354855d8aba 0x30e26afc2d30c92))) (q (q (w 0x2fc2c34d618b92 0x15642b040bf8b0a 0x3596367866e9ac7 0x169c6b3c5590abd) (w 0x2e4c34a8d698766 0x9140564d6b9336 0x3a45a24d6d8126 0x35c60e38b829adf)) (q (w 0xaac32c89f71661 0x2dd65ba857893ef 0x18a26b9c6db0cdd 0x732314c5a708a6) (w 0x245c59f4d7580a6 0x145c4ec4d77868a 0x2b642a04d7986b2 0x19542ac80be95b3)))) (q (q (q (w 0x35f62e886ae9af7 0x35fe26089f90aed 0x27462d989d11ae5 0x2fba4fcc9f90af5) (w 0x194c4894bef9aee 0x36060718b449aef 0x360e0b589170729 0x7326c2c6d30d7d)) (q (w 0x11ec3164d87848a 0x2a6e54d8b649b13 0x35325bec35b16f9 0xe1a6c5c4f70916) (w 0x1942641c3391906 0xa7c15f4d8d8ab2 0x323627e8c8c9b1f 0x40a6c8c3590d4d))) (q (q (w 0xdac4db4d9382be 0x1b1c46d89151b2b 0xe941d384bf0dbe 0x36662e48d7a9b2f) (w 0x366e1d383a5097d 0x367635383531151 0xb5a6cfc6df1485 0xeec25b4da196be)) (q (w 0x36960ce82d69b47 0x17a46d3c3d30b09 0x26c0aa4da98cb6 0x15643308ca49b57) (w 0x36b633e89ac994b 0x178c6d7c5230d81 0x5c00883a09b63 0x36d6117819e9b67))))) (q (q (q (q (w 0x317a6dbc3590d55 0x364262fc3a9074a 0x14946d54db98d9a 0x36ee29386c09b57) (w 0x36f62f185350d81 0x29aa6dfc1710169 0x145c6d14dc18cfa 0x36960718da49b87)) (q (w 0x348a6e2c79f070d 0x18f43374dc78cfa 0x372e26688f69b93 0x194c36385350d7d) (w 0x30026e6c36b122a 0x1dbc15f4c018dba 0xc241694dcf9046 0x35de3638d769ba3))) (q (q (w 0x1de44c7835f1151 0x374e1968d9b0fae 0xcdc689cd130705 0x375e3398a209bab) (w 0x154a6ecc29f0f6d 0x112c2fa4ddb82ea 0x37762c58585038a 0x15826efc0f5098d)) (q (w 0x170c0cf4de18b66 0xe9c06c84a69bc7 0xb242b04de58746 0x37a633887b69bcf) (w 0xdac48886df11b5 0x172c5b286b50ce6 0x37b60ae8b429bd7 0xe6a6f7c6470d4d)))) (q (q (q (w 0x11ec2a94df18c2e 0x37d629385529be7 0x338a6d9c0151b65 0x240c6d94ce38b66) (w 0x8ce11985c69207 0x290a6d9c5590ac5 0x293415f4df78dca 0x2d2e19c8b4a9bf3)) (q (w 0x37ee14f836b05c1 0x13c26fec2310b8d 0x19546c644f18a0e 0x380626a890c9bff) (w 0x134c46d883711e5 0x19bc530830d1152 0x20de70088fb074a 0x23cc2798de51b39))) (q (q (w 0x134c46d8d291222 0x1ad4357836b0ce6 0x1f3c57289ff108e 0x172c31e88c31b36) (w 0x195447f8653122a 0x14b44814837906e 0x19f46bb8c611b9a 0x57c1c2836b122a)) (q (w 0xc241af88db04d2 0x379464688a91222 0x380447d84d311e6 0x164462f49039186) (w 0x240c337865511fe 0x1f4c3cf89ff146a 0x230c6cd87d70f9e 0x20de6e58837111e)))))) (q (q (q (q (q (w 0x37ac3578d9911fd 0xe9425d8ae5108e 0x380447d88c3074e 0x244436989150ce6) (w 0x1832447c8370dbe 0x365c37a48ff903a 0x20dc2fc8e010d5a 0x366a447c88f1186)) (q (w 0x134c4798c8d13ba 0x2444481ce0111f6 0x223c48a88370d8e 0x1e1467948379b96) (w 0x27764f886b4911f 0x240e266890311ed 0x317e321866b05a5 0x245436d867d1811))) (q (q (w 0x23cc6cd8dd31b2a 0x230c481891109a6 0x133447b88371212 0x23cc6f288a89187) (w 0x1ba433784d30612 0x20dc48488c311b6 0x23dc6cd87cf13fe 0x33c2514837899a)) (q (w 0x367c1a88dd109e6 0x190c4798de51152 0x244441b84d30c7a 0x366c3e789ff1206) (w 0x236c26688f70746 0x1fc05b48379186 0x412481c4791187 0xc243374909977e)))) (q (q (q (w 0x2efe1af8a36922b 0x323633e835f1811 0x1892679c4650c55 0x371a694c62d0882) (w 0x1b2462a4d978d92 0x366e2f3862498ab 0x157a41bc8371219 0x192c6cec5631b6a)) (q (w 0x371e0de81f89b6b 0xbe26e5c2691b89 0x1b243514dcd8cca 0x1b126e9c67d0b66) (w 0x8b40cf4de58cbe 0x38060d0857e9bd7 0xcaa701c65f05f1 0x64c56241198232))) (q (q (w 0x12d42b14e0585fa 0xbec1558b06896b 0x381e03981f8960f 0x40a704c3370705) (w 0x26ec1714e0b81b2 0x4400b87c09c1b 0x29a2707c921002a 0x9fc10a8b2b1716)) (q (w 0x9242fa4e118516 0x64c15682d09c27 0x28be13a8a2e9c2b 0x2b4c2f082790c49) (w 0x198c1784e178d56 0x386e32d85849c33 0x28e256ec66315b9 0x229a70ec36f06e2))))) (q (q (q (q (w 0x268270fc0d91492 0x388e27e8e218ce6 0x8ac712c039033d 0x1a8c32285610abe) (w 0x389e36d85b3146e 0x30ca714c5591051 0x19cc4f74c3388ce 0x3342716c4fd1c57)) (q (w 0x2e4a668c21515a6 0x3843854b9389fa 0x11bc00a4e2f8926 0x26ec1704e3188c6) (w 0x3442719c9911326 0x7ca688c9550022 0x159271ac0350052 0xd643524e378b86))) (q (q (w 0x300c5174e398c8a 0x193432281670736 0x93c22785f29c77 0x10d621a83ce9c7b) (w 0x25fa71fc36b14e9 0x121431d8e4195ca 0x3532721c17d02f6 0x391e2428e4589fa)) (q (w 0x1ce40af8cff0205 0x2f4a67fc97f0fae 0x392e0678e4989e6 0x33fc4378c9f1b3e) (w 0x390c3388673110a 0x134c43a4c9f85fe 0x1e4a64fcc9f19ff 0x390e5d082d3017a)))) (q (q (q (w 0x27dc05e8afd0f25 0x1e4a726c2ff1662 0x27dc7268b4501da 0x27de17f8b310556) (w 0x2f407980e30f25 0x332e66581028f27 0x282c34a8bdf1615 0x1e643ce899b1562)) (q (w 0x21a413483870f2e 0x221c36788811c0a 0x21d443b84fd193e 0x57c19384d3099a) (w 0xb4c19684d510f2 0x221417f82ab0f26 0xd44437479393ee 0xaac0298e430f26))) (q (q (w 0x196415582f105fe 0xecc2b3479385fe 0x1941338ccc93ef 0x2d409680b097bf) (w 0x1e4e3c98b30825b 0x220a64fc0e910e5 0xa40fc47938f26 0x70c5fa40298322)) (q (w 0x286650c84bc8323 0x15e25fac0650211 0x193c16a4ccd946a 0x2ce659c84bc9c87) (w 0x21dc43a8e4d890a 0x5ec0bc84cd09a6 0x21da3c9c79310da 0x6645da4877899a)))))))) (q (q (q (q (q (q (q (w 0x177432d87109c9f 0x1dfe3bf86b09ca3 0x394e3628647098d 0x19ba72ac0cf16a1) (w 0x2d9272bc6530da2 0x5e41714e598ce6 0x1b4c48a4e5b82f6 0x270627e89c09cbb)) (q (w 0x3852672c1b919c9 0x220a72fc3070686 0x134c44147938f26 0x178c679487590ea) (w 0x398655e875099e7 0x19ba731c19503f9 0x177469d4e658da6 0x28c44fd8e5a9ccf))) (q (q (w 0x27ee3c9886b02ee 0x129427e84d510f1 0x121450d877714ba 0x21d43c9886b01b2) (w 0x13cc56348759106 0x39a637089ac9cb7 0x302263bc4fb18ed 0x19645ae4e6b8d92)) (q (w 0x27ec4364e6d9106 0xc143374e6d9cda 0x59457a4e6f8cb2 0x9a4425888108fe) (w 0x2b4c02d806504a6 0x21e40af8109070e 0x1cdc06c887f09aa 0x286c52687970eee)))) (q (q (q (w 0x1a9c196879310d6 0x297433884a509e6 0x286c3b787771046 0x12140be817b01b2) (w 0x27ec4368e6f10d2 0x21bc4418875110a 0x212e3c9886b1cda 0x21a63c98a1b10d5)) (q (w 0x349c06c8bb707e9 0x21ec6bd8b830386 0x21b41e3859100b6 0x2c045938b0b03be) (w 0x264c4c88ba314ba 0x21a43b787750eee 0x12140bb817904d2 0x2204443879310d6))) (q (q (w 0x19c38f8a4a82f3 0x19e40848b430a86 0x1ddc41187371416 0x3640af82c10ede) (w 0x5dc004800502f6 0x121443e887102fa 0x221c440879310d6 0x21e436f886f02f2)) (q (w 0x221436386db0dba 0x33fc441884b10ea 0x2632384b6800b 0x28da0bbc27715e9) (w 0x105c28241798a2e 0x5f631884ba82f7 0x300a0c8c6630321 0x14441471f8562))))) (q (q (q (q (w 0x13045fc8a18800b 0x212e1d98d668f27 0x1f1a002c00510ed 0x11042fb486989fa) (w 0x1a8a435c6250c5a 0x16ec355486d8a32 0x21c61ac8c0890df 0x194243ac359149d)) (q (w 0xca406481130d12 0x21e655e876e90ef 0x21ee0b9847d18d5 0x155a002c0051105) (w 0xea43b045578752 0x1db61d4876c8ec3 0x8ca1d4c3a90f41 0x1b247284233885e))) (q (q (w 0x1e863298e5c885f 0x21d243ec65b1ac9 0xa4c64e48758dc6 0x2fe32a80be90ff) (w 0x2742440c6531b09 0x1b2464648838db6 0x221e28489ae910b 0x305a4d7c67d18c1)) (q (w 0x165c62449d185f6 0x286e0ad8bde93f7 0x2a92585c265171d 0x82c14d4aa582ce) (w 0x18fc2c642998532 0x194c6b2429b8b12 0x163636389ae8b13 0x2a924d7c5a31c75)))) (q (q (q (w 0x1d44314aa586b2 0x1b44874b8f913e 0x13ec1fe4bb7913e 0x14445df4bdf89ea) (w 0x2e6c323855c977f 0xd7c28b86a70d56 0x5c675455d81ce 0x6ac02f81e297f3)) (q (w 0x1bee00286fa8357 0xb0a60bc28b0c59 0xcb42528a5394a6 0x312635186a509e6) (w 0x239463285df017d 0xb8c52481a90a1a 0x1b6c14e86490c9a 0x14345244c6199ea))) (q (q (w 0x1b6c51b4c8d8cfe 0x33c5e94c9d86be 0x195c62f88e119d7 0x33fe1af86db0cde) (w 0x16cc60486450ac1 0x237c67f835f059a 0x1b6c64e84f30a2e 0x361626688e09acb)) (q (w 0x157c2f383ef0c45 0x30240cc8645042a 0xd7c36d85b319c6 0x1f5c3c28c6105ae) (w 0x23a46b28d8512fe 0x2304185888d06be 0x237c2798cff05fe 0x327428888e30a2e)))))) (q (q (q (q (q (w 0x1b6c6468cf518ca 0x264c4c88e0c98c3 0x33fe32f8912993b 0x40c6b2c9b112fd) (w 0x2dfe5bf85789c77 0x12da728c65f0ca1 0x12542634e5d87ce 0x13e42504e6d8cba)) (q (w 0x1438486fb07fa 0x39ce15382e29ce3 0x27fc2808b670941 0x17ac3624e759336) (w 0x163c2d08bd09cef 0x5c00c4bd18cb6 0x217e42f80150022 0x25fa54fc6c7153d))) (q (q (w 0x14443544e79940a 0x11d428785529cf7 0x39fe18082ee9cfb 0x27ea6bec6311af9) (w 0x27ee304860f043a 0x1a4a4f8c9f116c9 0x56c6994e818672 0x3a0e33c86ae9a67)) (q (w 0xf3a0a7c16d029d 0xa844c643cf8f5e 0x11dc23580108f5f 0x3a1e3658cfe9d0b) (w 0x1502744c64b096d 0x2fc2745c543082e 0x1440f4bf1800a 0x1bf600286fc903f)))) (q (q (q (w 0x23f237fc0050dfd 0x1438448fd800a 0x2d560028b548e13 0x1d8a383c0050e0d) (w 0x143b24763800a 0x2d5e0028b568ecb 0x1ca238cc0050e31 0x141044729800a)) (q (w 0x28e60028a388413 0x32fa154c0050551 0x141394cbf800a 0xd06002834084e7) (w 0x2a650c0051941 0x14640400b800a 0x34be0028d2e9903 0x389a002c0051c39))) (q (q (w 0x1b6c4914e1d89e6 0x1b6c7374e8d924e 0x1c1c3a781b29d1f 0x3a463ad87dc8e9f) (w 0x1c1c3b14e9382f6 0x32541318a389d2b 0x3a5e4d482f484c7 0x231274cc0d91645)) (q (w 0x89431348c58ab2 0x1bf438d4e9b845e 0x1c1c3a4471b80ce 0x194c46c4e9d830e) (w 0x2a7a74fce6f0cde 0x13d45844a9f8ca6 0x194c32a89509d43 0x4400a87f69d47))))) (q (q (q (q (w 0xff2752c93f002e 0xd9465f4ea78e12 0x15e2754c383070e 0x3aae3fc82e30c6e) (w 0x1dfc5684ead8f0a 0x1dfe0d785d706e2 0x3abe0fd802b03e9 0x3a72758c6490d45)) (q (w 0x3a7615e82bf0046 0x3ace11882290735 0xdda75ac19b0acd 0xbf45b843778412) (w 0x2bee0da8afa96e3 0xc1432c82ef05e6 0xbbc57d89fc9d6f 0x327e17e8c9e95f7))) (q (q (w 0xcaa75cc0e9096d 0x210a75dc6450c9a 0x6a435881e11562 0x3af633985cb0b22) (w 0x3afe2cf85a50d49 0x1612760c6631189 0x1684761c58700ae 0xf846ef4ec58b46)) (q (w 0x3b2633989aa9d8f 0x168c2cf83bb0abd 0x167c54b81e09d97 0xfbc2af4a978b46) (w 0x167c2d086e90c46 0xbc44684ecd8b46 0x2562767c1a10352 0x164454b4ecd9d9a)))) (q (q (q (w 0x2562768c89b12aa 0x38941558ecf0cb2 0x168c2cf820f0ac2 0x157c44d81a911a2) (w 0x412767c5a30b3e 0x3b3c7684ed38e72 0x3b3e1c88ecd04a6 0x1b4c4ae8e5912c1)) (q (w 0x1d444e189590dbe 0x3b3e76689551d9e 0x3b464ae83591d7d 0x5644cd8b5f0731) (w 0x19cc68f8e2d1082 0x24841848b5f89fa 0x157c76585611c4a 0x3b562d1859f041e))) (q (q (w 0x3b5276bc5ab1471 0x25542e589591d9e 0x135449f4ecd9d9a 0x3b444ac8ecd1dab) (w 0x194c35e4ecd9d9e 0x3b3476dc9611db3 0x16842d28ecf12b2 0x3b3e3698ed89d9b)) (q (w 0xbca76ec6df1d7d 0x3afa76fc2f11aea 0x2f5e109895d17ae 0xaac63a8d7505e1) (w 0x3b3418689589aeb 0x3b8e0678da29dc3 0x16942d08ecf12b1 0x3b9e58b82be9dcb))))))) (q (q (q (q (q (q (w 0x25744ac83591db9 0x3a945af89209dbb 0x102c20284d509a6 0x25844ac85cb081e) (w 0xa3c4aa8ee11dca 0x27ba5afcedd1d9a 0x248475284fd02ba 0x10144ac8ecb0dd6)) (q (w 0x19cc2e5840f0816 0x2bb401382c29dc3 0x258477089549dd3 0x217c7728edd16be) (w 0x1014766828d051e 0x3b52202c40f0816 0x25242d185a1017e 0x196c35e4405880a))) (q (q (w 0x79603281e48817 0x25621e7c709079d 0x16943514405880a 0x38942af485f8b3e) (w 0x167c1078b5f8ac2 0x196c6a74ecd8b46 0x3b7602981c89a9f 0x188a770c32d05ad)) (q (w 0x3b9649f86e70902 0x34624fbc59f13ed 0x36542604d1982be 0x168c2cf8ad69dd7) (w 0x24fc05f895895af 0x2562776c5a30b42 0x3bb67768eef89aa 0x1c42778cad7116d)))) (q (q (q (w 0x3bce32985a10d8e 0x10144748ac31de1 0x2574765892109fa 0x1aea778c9591de6) (w 0x24fc3688ef38a4e 0x194c2d085a51de2 0x1f1417a4ef192b2 0x24c23e2c6590556)) (q (w 0x94c68c4ef5899a 0x3bde20288e9127e 0x3be619783350ec9 0x1f1445b80d91c75) (w 0x24fc0af84cd1262 0xc14490840511d2 0x25847778ef711a2 0x256426989591de2))) (q (q (w 0x4fc017813c9ddf 0x284650883809de3 0x2b0a42fc85f12b9 0x11fc3114ef789fa) (w 0x167c2d0866d1df7 0x10141078297052a 0x2b0c45b4efd8426 0x23444ae87c509fa)) (q (w 0x24843118d190db6 0x168426984cd08fe 0xa5447482530b3e 0x84c202820f052e) (w 0x16847728eef1dfa 0x3bbc14b82950b3e 0x25641098405041e 0x3bf60c181e69dcb))))) (q (q (q (q (w 0x217a5f9c3cb17e5 0x3bea42fc4f309fa 0x3b944b089590d9e 0x83c7778295052e) (w 0x10142cf82130b42 0x3bbe0af83849dcb 0x1a3a77dc74716ad 0x2f9277fc67509f2)) (q (w 0x190c1684f018cbe 0x168c2cf87709e07 0x173c51c47719dca 0x3c1e15d83869e0b) (w 0x57c42f89f70a7d 0x188c2298481127e 0xa54474859f0b42 0xae40cf8405052e))) (q (q (w 0x3b9410981cd001a 0x36410787711dda 0x24fc77b895c8a7f 0x23a429f86e70db6) (w 0x83c3b8829712b2 0x126a107c213080a 0x22dc1558651099a 0x103c2d2849d041e)) (q (w 0x19640e680130b46 0x3b9410987710396 0x24820e5c9591dda 0x25640e5820f89a6) (w 0x168c2cf85608397 0xc9c1828ecc880b 0x16942d08ed88a7f 0x161c76281c88ee3)))) (q (q (q (w 0xc34766485f8caa 0x25225ebcbd713ef 0x25542d180bf1aa6 0x167c2d081cb0c4a) (w 0x3b36288893e9d8b 0xe0c3ca89c31d8a 0x167c3518ebf065a 0x2f5c474836b0b4a)) (q (w 0x1dc44b0853f11a2 0x57c766477192ba 0x1a8c5eb88e90ee2 0x1dc62cf85a512ba) (w 0x168c10985a110bd 0x27de18489f690bf 0x3b6a513ca271379 0x2f5e2d085a506d6))) (q (q (w 0x23445eb815f144d 0x23a418588b7066e 0x3b1629f877113ee 0x23444c784d11241) (w 0x24fc18588b7066e 0x1dc44fb88e91d8a 0x264c4de4ec58a7e 0xc2c45b8ec50ede)) (q (w 0x23444fb88e917ae 0x2ac454b4ec58a7e 0x9a40af83850f32 0x16943298ef2952f) (w 0x5fc2024ecd8b42 0x24fc76689611d7a 0x25240d48591152e 0x3b1444d885f04d2)))))) (q (q (q (q (q (w 0x1dc44fb88e917ae 0x16840e5862512aa 0x14fe29f88d10b3e 0x210c54c897f041d) (w 0x258449885cb1a3e 0x83e33786530cae 0x25542d180bf1292 0x167c2d081cb0c4a)) (q (w 0x195e76a8ed10a7e 0x1a8c19684f31629 0x57c2cf85a51d7e 0x195e32b88e917ae) (w 0x252432b820f12b9 0x18944aa85a3017e 0x14fc2cf85a10396 0x1964337420f9daa))) (q (q (w 0x83e29f820f11a2 0x248229fc9ff15bd 0x210c54c8ecb12fe 0x172c36f895d1a3e) (w 0x1bac49f80bf1292 0x1ba44aa85a30b42 0x3bd410786d312c2 0x26ec41686b48caf)) (q (w 0x7323b8c36b1b2a 0x194424d801315ae 0x84c2d282ab0f8a 0x1b7449f80bf081e) (w 0x19642d185a1041e 0x2e943198b648427 0x1f2c3e187791386 0x10141d9817f094e)))) (q (q (q (w 0x84c45b80d90abe 0x23442698921090a 0x172c2cf84b90ee2 0x168c2d080bf1292) (w 0x1b1c4b086db12aa 0x1b7449f865711d2 0x99451c4213841e 0x19b41098ef4880b)) (q (w 0x1f946804213841e 0x24c424284a113fe 0x134c49084fd099a 0x25742cf855f0766) (w 0x24fc0af85a30426 0x195c474820f0da2 0x13541f78a7a881f 0x168c2cf85a10abe))) (q (q (w 0x84c32b820f0396 0x15d455041cb881e 0x1dc46ca8eeb1376 0xd441cf420f86d6) (w 0x26ec416421382b2 0xdac6eb839f936e 0x167e54e8b64881f 0x16867648a230701)) (q (w 0xafa2d1c0d11a5d 0xbec6ba45a5865a 0x1b4615082bc8caf 0x1aba16fc2a505bd) (w 0x1c6440547c58baa 0x217e2ba81e2905b 0x124c15980ed14a1 0x22de3b28a4a9137))))) (q (q (q (q (w 0x23465ab81a716a9 0x15042a184f71495 0x24860318b5491d3 0x24c633b83330d21) (w 0x292c2a1493f9472 0x183c10e86089293 0x19c38e8b5692ab 0x57c7044067843e)) (q (w 0x1d6c3ee85028e3b 0xe724b0c41b12bb 0xfc3e849f78602 0x11f42a940418082) (w 0x29460678e048fa3 0x29ee1b683670ec5 0x5520e5c1cb12b1 0x121473a4959934e))) (q (q (w 0x2a863a581b2952f 0x2b5e37285111b6d 0x15e21f4c3e90acd 0x172c5b28adf8c5e) (w 0x1c643c3833e97af 0x2fce0d88bf28f0f 0xe0456881d30579 0x74e3cf87850ef2)) (q (w 0x4124c3c2b3130d 0x149c7434d7580be 0x1c241e584be9b6f 0x13c12581cc9c13) (w 0x3a1e0b48e0302aa 0x29aa75eca7b0d69 0x149c7434ebf8dc2 0x3b1636a86c09d0f)))) (q (q (q (w 0x79a606c67d1819 0x19c43574ecb80ca 0x2efa768c6a91d9b 0x19dc3484ed58dc2) (w 0x3b6e1d186fa9db3 0x1bea772c36b0d61 0x4440a646fb8836 0xcf40ff83749ddb)) (q (w 0x1bfc383878d0f16 0x826104878886eb 0x1e2665e83551875 0xdca3c6c3bf0755) (w 0x1b2c6e047918f22 0x196c2f58710997b 0x3bce36a8df29b83 0xed276cc3311db1))) (q (q (w 0x19f46dc47a78f4e 0x309e6138bd69b73 0xbca77ac1c70b15 0x8c0f34f098c7a) (w 0x166c4114f0b803a 0xcd416148238b3a 0x3a0c5764f0d8302 0x2692787c3c90b96)) (q (w 0x1624d2c29f0302 0xc643594059811a 0x1bec2534f118cf6 0xd6446046fb894a) (w 0x98412b8b569e27 0x3c5620f85b084c3 0x3c5e28084f91709 0x232a78cc5b30acd)))))))))) (q (q (q (q (q (w 0xccc3684f1b8a22 0x3c76319868e8da3 0x36b64778dad11d5 0x234a438c8711171) (w 0x5a46f94f1f9812 0x37ae0188dea9e43 0x157a791c65f0d7d 0x17040cf4f258c8a)) (q (w 0x3ca613486109e4f 0x2afa10ac1cb0429 0x72c40a4abf8396 0x2a360e58a8c902b) (w 0x2e2a569c1cb15a5 0x72c5554b8b8396 0xd3e0e5834e9557 0x26e25eec1cb17b9))) (q (q (w 0x72c4e849b98396 0x29e60e58a7893a3 0x421aec1cb06b9 0x72c55240118396) (w 0x242e0e5890a954b 0x5248bc1cb122d 0x72c00b40158396 0x336e0e58cda802f)) (q (w 0x241a637c1cb18dd 0x72c68149078396 0x2fde0e58bf69a07 0x360a65dc1cb1975) (w 0x72c5f74d838396 0x28be0e58a2e97df 0x384270bc1cb1c2d 0x72c7184e118396)))) (q (q (q (w 0x33460e58cd09c63 0x2fe2742c1cb1d09 0x72c75b4bf98396 0x2dde0e58b769d6f) (w 0x6220e5c1cb15f5 0x444024afb8442 0x3cb61b487629e57 0x1fca63fc71918fd)) (q (w 0x1f7a797c011002e 0x59c3964f31802e 0x3cce2e4862a8e5b 0x3cd61d18c7715d9) (w 0x3cae00b80151e55 0x3cde0c785b70acd 0x19342d38d1d05ad 0xe5268ec5630ace))) (q (q (w 0x20743054f39945e 0x3cf6517839c9e77 0x229279fc399068e 0x320c3b14f4181b2) (w 0x1ec01d4f439936 0x3d1e19b86949e8b 0xaf26abc1931aad 0x1d41fa4f498c66)) (q (w 0x4400a8f309e97 0xcbc19a87629e63 0x3d3e06c88b09e9b 0x1eda7a4cf490d25) (w 0x6dc0fc4f51853a 0x3d5606c88b89ea7 0x2dc273bc65b1ced 0x64c6d94f578326))))) (q (q (w 0xaac69b8b8c9eb3 0xd1479e4b8d8cbe 0x9dc0564f3d8732 0x4ec0a1814715a6) (w 0x24c0564f5b80f6 0x3d7e02e81069ebb 0x3d8613c82850429 0x1f47b1c1110429)) (q (w 0x3d965698143027a 0x3d9e18081751e7d 0x214a79cc1111e71 0x14346324f6982ba) (w 0x1ed7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2576128490155799620174094440783916),(4,1130524467044843668),(5,25389877416323669033009156),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(20,6789217063577542893701),(32,12618969110134265028615),(34,15348006342191923396615),(37,1108012517093875847),(44,7305658333200229924999),(51,17613508314750906747807152334524432388),(93,15975249690491451768851),(95,1121527164602957921),(100,100067639189659),(102,14429888659),(109,1261054627659644933),(139,1126021967399051411),(140,1126003273486450835),(150,7674638250120938897544),(154,66800826099900788803485832),(167,8302034716959037333646),(187,7674633757517434462344),(188,1153060609002741948),(189,12839492372788973043793),(190,188024743452742),(195,1315075283132653572),(196,1315079681447600132),(200,130857387352239),(213,10920940922624901677063),(217,10847144907794660253702),(229,9408668240540165546134),(233,1072075721353374567144484126761),(237,10330397380201561718804),(242,10920940892388331929617),(246,9187586565073077551230),(248,6936791021115222950025),(260,1427699359885410348),(263,4686022490507453145143),(265,9445602261634590834721),(266,12483674284),(281,138554573168781),(286,1720444884831576111),(304,14610330271413866733609),(305,152464114477142015958780054190553332850734),(313,277330607695589446404865884176),(332,1080969475564830864),(333,130857387475110),(340,262462330902642123870004674578),(367,1396149973305188390),(375,101167352037526),(379,2892073),(399,208915598762076),(401,9298023808193998979227),(403,140754199961781),(404,1108009767241474203),(416,37480611392548597437677612),(423,106115557138606),(430,139100905971886),(442,20936679731121633869434561674052943876),(443,38085074311363111413989420),(463,1724948482110242871),(464,80273342496835),(468,26374619235),(469,108311694327940),(470,109411205955716),(471,116008275722372),(472,124804368744580),(474,178125984538628),(486,1468220762757849127),(487,30830486412040401280090116),(497,1035945575865442438),(498,23018602504),(500,129755728085129),(509,1513271053555212304),(510,15053020595190753755202),(512,112709740839044),(514,18777495598732707710884520403124232238),(515,113809252466820),(517,1153061709118554343),(518,120406322233476),(519,572025877991792695),(520,106115154387079),(532,108313439240333),(535,140204713058535),(538,1468229559052197894),(539,13208337187768711651407),(541,15680227902597896912910),(542,77380144857956366622785709),(566,8892262985418631422092),(589,981902380739747986),(593,12544200349122673803284),(602,124259109470357),(609,1144046262788087982),(623,15385134047211947704346),(630,76775054650753706875863182),(632,9224385468831423414426),(671,15385647531236814135378),(683,27112816739),(686,140754468642997),(702,33249297426088229769625638),(704,999901933895573646),(705,2213857015965065461780),(708,140204444623032),(710,1148557009912176828),(719,38387896287281850008354886),(720,314474553079777614144354091056),(721,3456759802610970293228846919682433648594952196),(722,1387212592636117012),(727,1639371844329504812),(728,1639378441399271468),(739,1135039063399170220),(749,15053047628335000698926),(760,1144046262788341966),(761,1080995317645164718),(762,1144046262788145326),(763,1144045712428351662),(788,9445818464103182475345),(797,1927607717301207090),(811,74357424277868946182750376),(836,1144052860663316666),(864,140754603065566),(865,131401304367238),(872,1387177408666705956),(893,841824919413288674461464182788),(894,1751936540138848260),(895,1769950938648330244),(896,990895282853150867),(897,1126003273486491802),(898,15384953880132746117139),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(902,15385147558008749203476),(903,23689691156),(904,1153061709319946478),(905,1873533183275270176),(906,11843318661460032880688),(907,3186971),(908,1751958533056086060),(909,19948751844240868136501252),(910,11806479210458210877493),(911,137451571470519),(914,3481873),(915,3547409),(916,1769972931565568044),(917,14352044320389790793794),(918,10805051408),(921,53331682918420),(923,3514649),(924,3547417),(925,1265544484197122068),(927,3318043),(931,3252517),(934,3252519),(935,252559716987521837668862312452),(938,163283987038240),(939,12987016795678822506528),(940,3547433),(941,14794766178158820032578),(942,14942340130748496445506),(943,990898033511268492),(944,26643054691),(945,1819512527466643500),(946,1842030525603495980),(950,27381252195),(952,572017631654584375),(953,869298094524989585),(956,3547445),(957,2548009),(959,4686022490505305563183),(962,3547447),(963,37480611406061045989883948),(964,9445881518900375175361),(966,13221642374),(968,15089724917309073965102),(969,945889562248446120852345315415),(975,3547457),(976,140204444229813),(978,3219781),(979,222656205463556),(981,3285319),(982,3318087),(983,1387155418501308469),(984,3252585),(985,176477455401030),(986,1126020315983863991),(987,1878068121400131634),(988,3318097),(989,3318109),(990,80273342496875),(992,954843394345042004),(994,1720444884832018511),(995,4612100396326377136148),(996,436896997980028960),(998,1261037034869424133),(1000,9445746397716004733073),(1002,22952861783),(1004,864771401797632064),(1007,1134987379439861884),(1008,1143994578694602878),(1011,170427993727014),(1013,3579082717203525926944),(1014,1080944183911415920),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,3383655),(1022,3449191),(1023,24092794965),(1026,810728206269186100),(1030,4132561606656395673604),(1032,72845455256526777146785932),(1033,172882053839387668386208036979474164097087),(1034,1040432681274671254),(1035,139100838912178),(1037,279807698323500495343442067494),(1038,3481969),(1039,51177427936563469212387987541813526534),(1041,227056332455986),(1042,136354073264332),(1043,1040455772025577638),(1044,1040455772025577641),(1045,16175087821),(1046,1643872141999194156),(1047,9445872513899875238061),(1049,9224480046622218576019),(1050,828761848581095571),(1051,1491011),(1054,3137877),(1055,13208364209916567248966),(1061,15839584325),(1066,8855473082259450224692),(1071,732894054785826105828500078600),(1072,1080943079768596521),(1076,4612122914324513988628),(1077,77380624486822979638263982),(1078,1153060609606910157),(1079,9445872508950931800237),(1080,77380587633843586009530420),(1081,6789217068525546537093),(1082,139104395829441),(1083,628949711360424914528582926491),(1084,169878237888550),(1085,123706870472837),(1086,1148554810352263352),(1087,1148550409084174481),(1088,1148555360644874433),(1089,1139547611097432248),(1090,140204713058485),(1091,1153060609002791125),(1095,170982581846078),(1101,14295687315),(1109,572004987136622647),(1115,2292174757820739162940200808988716),(1121,7674768869354546274440),(1122,1108016365720494249),(1128,17613609726801645310645872814238875652),(1134,34156139369260885760835601),(1140,1010265462141191375150966652960),(1146,19647258416744840498020384),(1148,846777897163571333),(1150,262468981064678267941168398340),(1151,15680241429891399680048),(1152,3394583752916426981384),(1153,8892253978219376681096),(1154,15384967400829514850324),(1155,1153027619828441233),(1156,22884286472),(1157,9445872497403912134830),(1159,136349240836228),(1161,1153061709319946462),(1162,1153058410314866869),(1163,106115355779217),(1168,14647012054641986838534),(1176,1711436585125765173),(1183,517249969098023311461261407400700556984364),(1188,1010265461698437987236273733664),(1194,13577312605488242360365),(1196,8191282202070238806160),(1198,307041169819187842248950251586),(1200,307041169819187842248950194242),(1207,1540287703248683087),(1208,1139548160517644476),(1209,2892057),(1210,154487894016032),(1211,563003285439946784),(1212,1107986675685302422),(1213,846777897163497605),(1214,210015244755006),(1215,22951944277),(1216,114860497212369227316109380),(1217,210015244410942),(1218,68009752131199995640807559),(1219,945856537129287827),(1220,18858303558),(1221,47833453690888),(1222,1387155418501259314),(1223,1387155418501275701),(1224,3383639),(1225,3383607),(1226,2547993),(1227,279253417023766548),(1228,382840056878374944),(1229,3416445),(1230,37782916796576829731733536),(1231,4612235516962065317968),(1232,4612235516962065317920),(1233,2398355982998929981472),(1234,3456788386828252150479121295447848218536230916),(1235,113260906021007),(1236,130857387319462),(1237,14093884496544566927422),(1238,1153060609606951132),(1239,1153046312130150569),(1240,2810137),(1241,18858303570),(1242,170432557203511),(1243,188574767497271),(1244,123708749963414),(1245,22951944243),(1246,170428463505461),(1247,1153061709319864540),(1248,12544348973408069525524),(1249,3383679),(1250,846776246486589580),(1251,1148557009912430812),(1252,8707854093673433104436),(1253,1067452076055724084),(1254,1157564209166024768),(1255,1157562001754161216),(1256,9445818439364641202336),(1257,12080283700),(1258,136902083248192),(1259,12885590080),(1260,1148557007965921468),(1261,38388006967750141697196080),(1262,4685968444012920029216),(1263,136350247157824),(1264,1153054008711544977),(1265,1715907196182986784),(1266,1157565308677881920),(1267,1157562001888608320),(1268,10921215642752396894246),(1269,1153061709319733436),(1270,2892087),(1271,4686022494356415152160),(1272,38387896287281850679427104),(1273,1153061709118619863),(1274,141295700901952),(1275,9445602261084499419296),(1276,12654934865557425012774),(1277,61147003104704681136571173945312116802),(1278,1148519072331612310),(1279,3416405),(1280,2892117),(1281,139104396001476),(1282,2892119),(1283,9187442420738211446838),(1284,1108012517094514854),(1285,3514721),(1286,2892097),(1287,176478126473248),(1288,1391648023146627120),(1289,968375087236792470),(1290,1878030185027371028),(1291,3121493),(1292,1720563082667606103),(1293,292768063391170577),(1294,1927609368179343420),(1295,1153061709319864508),(1296,1720444884831707191),(1297,3137857),(1298,1148557008301686972),(1299,2398355985748178935840),(1300,1445689568937787430),(1301,38385793097219529056239648),(1302,1112492474403037332),(1303,106115355779241),(1304,1387155418165714980),(1305,136905774579798),(1306,3481959),(1307,1153060609002799292),(1308,262470492037476332793191841836),(1309,1148550412171165868),(1310,103366442524819),(1311,959370087072440467),(1312,118210855846020),(1313,9445872513898734166197),(1314,124259109470341),(1315,101167352062087),(1316,1153060609606779061),(1317,123314603042287727034376258),(1318,3416373),(1319,1153060609002676412),(1320,100617462030357),(1321,1535760461839237140),(1322,117110270509203),(1323,1139511873076895892),(1324,828762948495548566),(1325,1391648023012311072),(1326,3514709),(1327,140204713124024),(1328,1153058410314768553),(1329,4685909893919564873760),(1330,9335052421375286984858),(1331,188022327394355),(1332,137451571470517),(1333,1153060609606820021),(1334,69822808715649119333564548),(1335,8892159400978538594440),(1336,1148541612990840974),(1337,314474553079777614144353992736),(1338,1720563082667417662),(1339,227057674674238),(1340,139101174472878),(1341,14905541226988472623148),(1342,1445688469291941908),(1343,14462535618802949210158),(1344,9076816018191838306482),(1345,6493974569610265034885),(1346,999912928475087002),(1347,9482747966750613733440),(1348,38388006873149807692054560),(1349,2531625),(1350,77682782190773638266167432),(1351,19647258416744840497987604),(1352,15168348324),(1353,9076816018191502762162),(1354,1387154318989631508),(1355,15385147574503235821645),(1356,3449175),(1357,1544804499364651111),(1358,210562315862086),(1359,1148557009912447198),(1360,14462706746241732370438),(1361,139100838912181),(1362,1153060605781254289),(1363,15839543365),(1364,124258572869796),(1365,1135039062660972740),(1366,76171182140342292813521032),(1367,8117414171976418877580),(1368,3449129),(1369,11806425149670160670752),(1370,1855551774141546588),(1371,235851754373152),(1372,1148553160883421363),(1373,4612235510914415558688),(1374,227052842532902),(1375,9298240001319292731525),(1376,1387141674270367780),(1377,563000536660975669),(1378,828762948898160788),(1379,1531332181376016466),(1380,1126021967399051474),(1381,16980336855),(1382,139103389196484),(1383,139103389196452),(1384,1396149973036736550),(1385,16980091054),(1386,106115490054320),(1387,139104060448961),(1388,4686022487209253781536),(1389,1148555360443678939),(1390,9224412492627606724791),(1391,13208422760010325221414),(1392,3449113),(1393,3121495),(1394,3514711),(1395,170979897262150),(1396,1445708812874547232),(1397,27649114132),(1398,32039854985043497856811012),(1399,9335174030111373131952),(1400,2629913),(1401,21542207496),(1402,7674638264415596716168),(1403,292766964349403144),(1404,38388006873149807557795872),(1405,1315111018065862660),(1406,1139511873076895877),(1407,38388006895679902000398401),(1408,11437553318590417379366),(1409,21542207508),(1410,9335160511064878760114),(1411,106115154485269),(1412,3579082728200118468628),(1413,4612194975767178092576),(1414,990912327162527892),(1415,1711437685778513980),(1416,122058743922830),(1417,9445602263833211363488),(1418,3579082717203660242976),(1419,210015244632115),(1420,193520556802113),(1421,14020088513050473570349),(1422,37783433354950489835978820),(1423,37783433354950489835978772),(1424,1153027619290587169),(1425,19647332235247982129446932),(1426,136903559659604),(1427,188022327517254),(1428,188572754477088),(1429,140204578291884),(1430,1148553160883421371),(1431,14020543417295574089788),(1432,136901480063126),(1433,1445724208050831420),(1434,37783433354935644281241632),(1435,11806208974137992675345),(1436,391858251249369126),(1437,391851654179627046),(1438,136901412159542),(1439,140750441873584),(1440,139654687866964),(1441,1585329197751205905),(1442,828761849185075333),(1443,140754200355000),(1444,136900472635432),(1445,14020088513050473668653),(1446,792359005287501326795510612000),(1447,1585381974309830688),(1448,68310359903299754909147156),(1449,140750441906360),(1450,1787965337157812228),(1451,1783483730447679532),(1452,122058341351574),(1453,15839297573),(1454,1153058410314866871),(1455,1062973768954380456),(1456,1085498366040080493),(1457,153934379614225),(1458,1720444884832100455),(1459,14020088513049064480837),(1460,1441249191900200992),(1461,277331515939624790701357154348),(1462,3023129),(1463,1531305793096949828),(1464,846777347407683748),(1465,15975348768584749072392),(1466,14130701413602044952614),(1467,1040433780048076967),(1468,990895284665188492),(1469,1711498158918287452),(1470,101167352160429),(1471,886458763938104537795170590758),(1472,15200680126069894455316),(1473,136904701427878),(1474,14610298737421724516418),(1475,139654687866976),(1476,8117414164280642797713),(1477,12685058222),(1478,631407455448583465210047963200),(1479,136348636086288),(1480,1711436584052219964),(1481,15385147560759206117436),(1482,3023201),(1483,279807093712985204193264795680),(1484,1157562001888608368),(1485,77380587498732848476881044),(1486,140202498285778),(1487,2531609),(1488,1121499673590669445),(1489,3481897),(1490,1387155418031472676),(1491,1153058410314866857),(1492,13614165527149926465544),(1493,227057674494007),(1494,1121499673590669476),(1495,1139548159443697837),(1496,1265547233580154912),(1497,1121531559427874966),(1498,139103388934308),(1499,1116972981131706408),(1500,12544803873803939233812),(1501,210015244238899),(1502,279253416017133576),(1503,1153060609002840245),(1504,1265558230038773780),(1505,122060488753294),(1506,122056529330323),(1507,2433305),(1508,154487222845510),(1509,391859901523296276),(1510,136904230830164),(1511,3210102802481504731174),(1512,77077544414117043620905126),(1513,50583374045204),(1514,292766964349403156),(1515,115465624213973144286584870),(1516,4538335941879644028948),(1517,226505905635360),(1518,12953559214),(1519,123314344747336099095494722),(1520,209463475404832),(1521,27917549588),(1522,1153061709118619873),(1523,414377900465455124),(1524,414377898385080340),(1525,1265562078530912276),(1526,9076694401758298259591),(1527,140750441873553),(1528,314470321470415540720478142508),(1529,108211478896886720403791879),(1530,1261030437799755793),(1531,1153054008711512224),(1532,981897982156251301),(1533,1121523315909337272),(1534,1108012517093335079),(1535,1040432681274720431),(1536,1139548161390158012),(1537,137451571470514),(1538,846777897163235461),(1539,990895284665188500),(1540,1153060609606951100),(1541,1035945576267300947),(1542,1148557008301465781),(1543,1153061708850118883),(1544,1022420481855627428),(1545,1022418282630906004),(1546,1017921279804940452),(1547,9445818463005818855569),(1548,9372026932528314458153),(1549,999895335282327697),(1550,936845490254913671),(1551,9076874545743393079471),(1552,77380661434325732129390767),(1553,4685968426419525910560),(1554,1040432681274744982),(1555,7748766889280406320438368174669927),(1556,111225861386506744800010288),(1557,8191183131675536392342),(1558,72846082459336082153635976),(1559,8117414159882596286597),(1560,8855301943827497287845),(1561,1071978770998018193),(1562,1148550411634352305),(1563,1117019159009239081),(1564,135255904018630),(1565,9445881518900375175340),(1566,138004548583588),(1567,9445881518899099713708),(1568,9445872482560236757152),(1569,1116998822943662096),(1570,7121280982050014674960),(1571,29058400264),(1572,5192923331761277002917761473871892),(1573,4686035998008135893024),(1574,170428463505427),(1575,1117010918041362486),(1576,1531277205727518788),(1577,1585320401255964704),(1578,1148557009375445207),(1579,170429872848951),(1580,1153060607593251003),(1581,7674777876553801015436),(1582,140204712845505),(1583,1121532109519233172),(1584,9335174030108285902912),(1585,136354408882380),(1586,981897982156210240),(1587,7674638256168252801157),(1588,1144034165945630846),(1589,936845490254913669),(1590,7637744768020833730696),(1591,8043699247229109936261),(1592,6494033124651959435400),(1593,6494033124651959386247),(1594,1107991623487627414),(1595,12987016787981436035104),(1596,3137817),(1597,12987070831176964505632),(1598,208924121587772),(1599,32038895677780574549164076),(1600,38085074315869460290191404),(1601,114859759342597481028755488),(1602,1711436584052031547),(1603,1148555359906676951),(1604,1117007068609527953),(1605,136353871487108),(1606,140754468692149),(1607,74960485212607560323203220),(1608,140750441906352),(1609,9408924951217557602464),(1610,277330608654923736974124138512),(1611,117110941868213),(1612,9408979023553701462238),(1613,1711436584052072507),(1614,227054990057510),(1615,7859137233649826865285),(1616,20605184100368234123130393486312914948),(1617,25636626539),(1618,15973802199),(1619,115465402853049207104331808),(1620,11806488233050628382752),(1621,108312969494662),(1622,153934379614215),(1623,11437229051169969840137),(1624,31433842382078812738453512),(1625,115465402853036562720612384),(1626,990909030104334517),(1627,7121262964898364047376),(1628,1720444884026376251),(1629,981902929958592644),(1630,140204712927413),(1631,14905446628855839596585),(1632,9076883578784056795311),(1633,981902380337037398),(1634,1711471770773463132),(1635,1148553160883462366),(1636,9076798001594171441302),(1637,292768064666337300),(1638,15680227915793647288358),(1639,139104865722574),(1640,1139540462862188716),(1641,9408947495606255362220),(1642,1139548711078707404),(1643,1139543209829433489),(1644,210022760964218),(1645,633901773749088904827306033340),(1646,9150670559477277343948),(1647,136355616866513),(1648,7674638256168252850309),(1649,1153060609002537147),(1650,9076883578782177681577),(1651,10367538566328553340936),(1652,4686035998008135876640),(1653,81919790997589),(1654,1130538762374013094),(1655,2941239),(1656,37783433354935644885319712),(1657,1153061708514320560),(1658,1139547611097309365),(1659,1148536114828992693),(1660,1148557009912430780),(1661,19931594760),(1662,3837138962656239288328),(1663,1153061709319749815),(1664,1585335794821406752),(1665,132504104681649),(1666,154487893917728),(1667,436893146467696648),(1668,74357461301979076122427542),(1669,9297978721614351212598),(1670,869295895300309140),(1671,72845455265533976401526924),(1672,1080983771162443888),(1673,2398355985748178911264),(1674,986391683225780364),(1675,74357461319984127709347974),(1676,572010483352526896),(1677,31132238211059700178690080),(1678,114855184802308368181993564),(1679,210015244755054),(1680,8892267488468502978700),(1681,9445881521099734130863),(1682,6493974569610130817159),(1683,1144046262788169902),(1684,1153054011597381808),(1685,11437445232199360462895),(1686,1396172513025081351),(1687,421967749342159459622661963987299036446724),(1688,886471457437845056170932953120),(1689,1441187618913361937),(1690,828759099802001447),(1691,9076626847213796319401),(1692,13208945174268498165798),(1693,1148554810150936802),(1694,14020088513050138124341),(1695,981902380739747991),(1696,1035950524204638342),(1697,1153061709319880887),(1698,619044376919506660841263349906),(1699,13154680941),(1700,1153054009718317232),(1701,22952239191),(1702,436899747228958752),(1703,1148557009174192321),(1704,788217906056052881),(1705,1720444884228038718),(1706,279807698175895011507852148768),(1707,882806694182461588),(1708,16577495204),(1709,990912328840544404),(1710,132506319233197),(1711,626464158657640977000998150292),(1712,135255433986159),(1713,15839584420),(1714,18858303573),(1715,15839584452),(1716,15503040581),(1717,15385624957713340080188),(1718,6457112614906776092808),(1719,959367887847833733),(1720,1121523314097315975),(1721,1139547611433148600),(1722,153934379515911),(1723,140204713124062),(1724,140204712829121),(1725,136905171460193),(1726,1720444884227874895),(1727,4058752127208774099014),(1728,101167217918085),(1729,869298094659272849),(1730,136902083264576),(1731,1035925232349929606),(1732,1153054011597529264),(1733,563003285842878496),(1734,1126035162276708530),(1735,1387141674270367764),(1736,1153060609606779073),(1737,153938137980948),(1738,188574767521847),(1739,1148557009711145135),(1740,136904700715105),(1741,9445818463005751771311),(1742,1017921280006226052),(1743,9335178538107838931125),(1744,940889140318006132845229064284),(1745,120960574963860),(1746,103366241173637),(1747,1108016365720846543),(1748,140203236540623),(1749,1013423727357198486),(1750,77380661285711338512711744),(1751,1153061708313141455),(1752,1153061708514468047),(1753,15503753380),(1754,950367285595668612),(1755,140204712927415),(1756,140204712886465),(1757,140754603065569),(1758,140754603090127),(1759,7674714826158011170952),(1760,1153061709319823535),(1761,139102516822164),(1762,1950094376806252576),(1763,8523224525001905701000),(1764,140754334720184),(1765,15975389310328519335968),(1766,968374537145335958),(1767,36875853429412795251048468),(1768,9187347846801680384148),(1769,140204713058524),(1770,37781330218940160975192096),(1771,1720444885033033783),(1772,15385134050509878386741),(1773,9445746397716005126337),(1774,628947897750357090497287733383),(1775,9076798001593970114695),(1776,139104396001444),(1777,8744680027829260558468),(1778,1148555359906676919),(1779,1062973769558466741),(1780,1878139039900123186),(1781,98967322140813),(1782,193521630584849),(1783,1153060607593439420),(1784,77380144862470411208065184),(1785,9445818456959444811936),(1786,9445881507354093682848),(1787,9335178524913699397813),(1788,1878034033519509524),(1789,1396185707835744309),(1790,1135039063399170237),(1791,1126036811544150194),(1792,13208620918393862373446),(1793,1148518522240155798),(1794,100617462030484),(1795,828755251310133381),(1796,1012738319093439253098075930628),(1797,153937332576288),(1798,1540401502701936678),(1799,981901280825409620),(1800,1148550408278778001),(1801,1144046262788145329),(1802,846779546632364201),(1803,77380587593334832286630057),(1804,1040432681274720422),(1805,1148548762367180998),(1806,9335174030107480490077),(1807,633901773896568260375270129685),(1808,4686036004055785635872),(1809,4686036004055785578528),(1810,887308094182588581),(1811,9335174030110164943016),(1812,127006882062505),(1813,4686036005155297263648),(1814,4686036005155297206304),(1815,959366236768223379),(1816,123709689569415),(1817,227054990114871),(1818,6789194545579406041221),(1819,1017926228882333860),(1820,1153060608667312321),(1821,47834460323860),(1822,131957436235919),(1823,14094852773211485511735),(1824,28790415445),(1825,950360688592978068),(1826,4612122915425703575584),(1827,563003285574426656),(1828,121501874036756),(1829,121506034802773),(1830,391859900516810790),(1831,139103388999853),(1832,9408965501757622247602),(1833,77078097870495646521802902),(1834,68310360011387797246804053),(1835,140204444491960),(1836,1720444885033427047),(1837,1531345382561980498),(1838,990909030104359060),(1839,106115422920873),(1840,163281168121894),(1841,828759099801927813),(1842,1148554810687496376),(1843,1148554810352263394),(1844,1139548160853287132),(1845,1148557009979580604),(1846,9408839397120100843670),(1847,140754199961769),(1848,462804790350056342200316504162916678811652),(1849,170427993604115),(1850,15385147574503101579341),(1851,1148555359436914863),(1852,23690141781),(1853,1139548160517742780),(1854,9445818456959444689056),(1855,869295344739205270),(1856,14020088513049064382509),(1857,210015244632155),(1858,1013429776952729733),(1859,77077507516117049700319382),(1860,1022438075987951764),(1861,193520556679200),(1862,9482747966750479745108),(1863,1139547611097129129),(1864,12876304794493026664514),(1865,2515281262251981731508037960171586),(1866,262463237744553761983627837444),(1867,74357719596911461265621142),(1868,25692072022796618007199776),(1869,1085498366040055973),(1870,6247145584145743035067464222392326),(1871,9445854463212917866550),(1872,3579078224600491098132),(1873,136905774579814),(1874,1008926177124515936),(1875,262470492037476332790507159556),(1876,1000352269719158943043713048608),(1877,124833028351989302738477094),(1878,130881457479341632779640870),(1879,828759099802173573),(1880,1153060608667254963),(1881,1153051809688166560),(1882,129755526832261),(1883,1121496924073304214),(1884,8117526774614708363397),(1885,124807187751066),(1886,122115601665567493672411180),(1887,1139548160853287093),(1888,130857387352233),(1889,1108016365720846471),(1890,1148550412104376542),(1891,9076838537839242788999),(1892,14093884498193834369086),(1893,10920940892388331913233),(1894,210023566270574),(1895,1148555360645005505),(1896,115461750888668854173556846),(1897,29058301960),(1898,139104395993269),(1899,20771479616327491572077834781940203566),(1900,1711436585125814331),(1901,342311506039324676),(1902,819750800968704151),(1903,74357424237336549335089320),(1904,815249400095998013),(1905,120960574963733),(1906,14093884496544365289527),(1907,115463779539564121110781972),(1908,51177427995990032112928328846229807124),(1909,572004986130014263),(1910,102815075844238),(1911,1441205211435089968),(1912,990895282853200005),(1913,9408924968812025708704),(1914,9076838540037124972679),(1915,563003285440045109),(1916,15089914069593136472110),(1917,1319612968828518444),(1918,89464347812967061796225029),(1919,1711436585126027349),(1920,1153061709118447799),(1921,1112492474403037348),(1922,18777597050402363529304283675741339692),(1923,96716463884617087231197205),(1924,1130504673822130326),(1925,10920940892388331790341),(1926,11363487112520941248532),(1927,519972560441801817345535937475277471891460),(1928,210015244230715),(1929,1139514621787897910),(1930,1639378441399410732),(1931,119688268305299409180672066),(1932,139104395755684),(1933,1139532213974204470),(1934,1711436585126035507),(1935,77380587633840837364678710),(1936,1153054010859307228),(1937,1153061709118423223),(1938,16846258372),(1939,9335119953376042066052),(1940,111225344855152482161532969),(1941,981897982156111924),(1942,122105418783589787358388268),(1943,8043708269823003770934),(1944,1135026966690889852),(1945,1153054009718079599),(1946,58488323989294119146948471849461481476),(1947,132504305901737),(1948,7121289990348245041307),(1949,15680241429891399876656),(1950,1153027619828342944),(1951,9445872482560236658848),(1952,819754093932625941),(1953,8195034411023809472904516616962080),(1954,7231862348606625349765),(1955,14020088505352482988085),(1956,114859316620739711664037924),(1957,936857587298934929),(1958,14905446628856040955950),(1959,1008905279020638229),(1960,1878099459092267090),(1961,6789190041979644346503),(1962,1080962874132307989),(1963,103366375415977),(1964,127006747828393),(1965,5131994374424177701526197203173509),(1966,6494042131851214160008),(1967,153933775511559),(1968,132503634845865),(1969,11678351515),(1970,9335043388883304874129),(1971,9445872500153026797737),(1972,864770299802419233),(1973,9335047910078071439424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18aa7b6c0270df5 0x14d46324f6f8bca 0x26444b74f718a5a 0x3dd60b08b429ee7) (w 0xfd27bbc35d0d4d 0x149c7904f798846 0x19d426f4f218daa 0x14b429a8ea489bf)) (q (w 0x129c7b682c09ef7 0x3dfe02381f29efb 0x2f740888a2f0735 0x3db67b682c29f03) (w 0x3df2797c0151e5d 0x173c3074f7d93fe 0x2b4c60382149f07 0x385e2d98e16980f))) (q (q (w 0x31347c2c23f0365 0x295c4774f879ce6 0x1340a84f899182 0x3ce409e4f8b82a6) (w 0x10b414680849f1b 0x3ce47c68139072a 0x3d9e3728f66885b 0x64c72f8a2f03f9)) (q (w 0x3e4634082149f1f 0x3e4e07680f30fed 0x3e5606980d70e11 0x7e21d1c3a315d9) (w 0x19e44ae4f97837e 0x23124aec3c916ca 0x23163318e290986 0x154a7ccc2210579)))) (q (q (q (w 0x2fda234c6e108d2 0x2d6410a4f9b8dda 0x3e765ee8f3896b3 0x3c927cfc5d30c15) (w 0x3e8e4d68fa18b66 0x61a53fc72914fd 0x340c1cd4fa5843e 0x3ea613a8bdc9f4f)) (q (w 0x3eae07980ed121d 0x22ea7d6c22703e9 0x130c2c34faf89aa 0x22ec72b88be9f63) (w 0x8cc01d4fb39c0a 0xefc0ca8fb58ace 0x3ee65ca860e9f6f 0x3eba7ddc4851a99))) (q (q (w 0x57c6a64fbd94a2 0x3f060af8e469f7f 0x3b40b28f5b1009 0x213c6508075007a) (w 0x2d0c62984f308aa 0x57c6a68e8b0a86 0x25fc4c887e301ae 0x22e445480cf090a)) (q (w 0xbba7e1c8bd1d1e 0x20046134fc5837a 0x3f144598e41108e 0x22f474788b91f86) (w 0x22ec7de88b11f82 0x33c7d94c2794a2 0x1b1c72388bc9f67 0x3ecc458815f1d3e))))) (q (q (q (q (w 0x294445d88bf05b6 0x1bac79e4c27984e 0x88c63f4fb382ce 0x1a3c18c82431f7b) (w 0x13f44be8d1f0d26 0x1b7c7374fc38ce6 0x3f0c7e4c8bd1f8f 0x22c47208839108e)) (q (w 0x294445d88a71f66 0xd445c688f094a3 0x2e3606782ab05a6 0x229c45f86d31cdd) (w 0x29445c688bb1f97 0x3eac1774a51984e 0x374071890f0376 0x34dc5c54b8d9c0a))) (q (q (w 0x1fda613c6590556 0x309c7ab4fcd89aa 0x1b9c7374b8d971a 0x3eb61158fac984f) (w 0x213c4bf8a051685 0x3abc458827702be 0x281645c88bb09aa 0x85474780f3100a)) (q (w 0xde45c688bb06c6 0xbc47d682b10566 0x3eb65c688bb0cb2 0x22c47e7c4fd17a5) (w 0x2b4c45e8fd19f5e 0x2e345288fad036a 0x3f4e71e81529f5b 0x281650282791d5d)))) (q (q (q (w 0x281410a818d1c0d 0xacc15880f3100a 0x2e3445d865905e2 0x27ae36389ea940b) (w 0x395c45884fd117a 0x395e45f8bd309e6 0x2b9451a884717ad 0x22e44bf8fd58fa6)) (q (w 0x22ec7e888bd1d1e 0x6840de88b31cae 0x2e3445d8a51140a 0x13544584a059f5a) (w 0x114c7a5884e9caf 0xecc1e385431686 0x282c25384bb02be 0x210c42389ff1532))) (q (q (w 0x3d2e2428d531082 0x39127d6ca0505dd 0x13544588e4582be 0x3f465c688bb090a) (w 0x13ec75b82171471 0x3534750836d06ce 0x1b74458815f1e96 0x12142be8e6f0792)) (q (w 0x215445c88b31152 0x6847e888bd1d1e 0x6f445d8a51140a 0x1c1a2becb8d1f5a) (w 0x13f45844a058036 0x1b1c0af88bd1e97 0x22fc26a8e6f1162 0x22ec52884850afa)))))) (q (q (q (q (q (w 0x20e47e1457d971a 0x12943e18a5d1386 0x3ecc4588fc909fa 0x15f445384851f96) (w 0x15f65288b8d1176 0x7e45db80bd05dd 0x64c70281d10052 0x25a47ab835d036a)) (q (w 0x1abc6cc88b28053 0x63c5da4a5196ca 0xc1417e88ba971b 0x3ea2bec57d1f5b) (w 0x375c7e14fb3808e 0x1f3c572899b108e 0x17842c34fc392fe 0x3f2e28388249f93))) (q (q (w 0x3f4623584771049 0x3f5e10a8b2b14d1 0x196c73b85eb19d9 0xa0c6444ced8372) (w 0x25c4874fd988fa 0x3f6e0a88155021e 0x12fa7eec28d10c5 0x6dc0fd4fdf93f2)) (q (w 0x14944124fe184f2 0x11a629284689fc7 0x25fa7f2c52d1049 0x9b44314fe79b2a) (w 0x3fae0ae88629fd3 0x2e3a7f6c0b510c5 0x3fbe02d8bbd02b6 0xdac4b585271d89)))) (q (q (q (w 0x7d40d0824d1fde 0x7445c5827903fa 0x7d4024890e9d8b 0x25ec7b080dd03fa) (w 0x64c7628e1505b2 0x3fbe207896a9d8b 0x9240aa8fb303e5 0x39dc3628e3d049a)) (q (w 0x20d416a86430c92 0x3e2c4874e778326 0x39dc06e80e3024a 0x3fbc5c581690a4e) (w 0x23544a181258972 0x3e2e72087829cef 0x1d342f985690365 0x85c51c8b570866))) (q (q (w 0x3dfc0aa4fb39fae 0x1b147d980970492 0x6840b4896b0a4e 0xb8c1b5836506d2) (w 0x243c01e8f8b05c2 0x25ec06e829d0c92 0x39dc16c8f0305a2 0x74428084f91d8a)) (q (w 0x250c0c988d5106e 0xea61d48aa09cef 0xb62092c12511a9 0x39dc762812519d6) (w 0x4964a1819311aa 0x492550c4851f7d 0x3e3a092c57d1f82 0x3744bd81d1176e))))) (q (q (q (q (w 0x33ae0c9835105b2 0x23b2639c06918e5 0x4960928ceb99d6 0xdac73bcf8b05c1) (w 0x19244b58df711da 0xd7c1688a25053a 0xa741684a258a22 0x64c51288d49bef)) (q (w 0x170410a4a2592d2 0xb640678e3a9d8b 0x33ac4b4815f06be 0x28960c98a251286) (w 0x2892675cbb50429 0x33aa092c57d024a 0x9141ae8e151822 0x3d4a512c1f903fa))) (q (q (w 0xdc1d58215176e 0xb442b18bb5055e 0x74470a82d91822 0x17ac69d4ceb8326) (w 0xff45f987089c2b 0x1e7c4104bf392de 0x28960c98a249ea7 0x3e7a7bfc2490535)) (q (w 0x3b4c3eb423d847a 0x3e5e0368f969da7 0x3e7e32986c714c1 0xb64156818b0429) (w 0x31ca7d9cb8b05a6 0x1040834c738506 0xf2c0d889f89fe3 0x12145ef8ca11c12)))) (q (q (q (w 0x13d427d80d701a6 0x11541e487c893f3 0x38c06e87de9fe7 0x239436989509feb) (w 0x3fe608781529fef 0x367e36f8dc91b3d 0x37262b083b71bf9 0x304c7fdc3f11519)) (q (w 0x3ff653081931aae 0x3fee2ac8ffb1eb1 0x3ff276bc5a91dad 0x3ff60c982d50c86) (w 0x6dc1718b8b1bed 0x1fdc03681f90342 0x232c7c580dd01c6 0x3ffe0af8e3a9bef))) (q (q (w 0x33c26a81931bee 0x3743fb4df79ffa 0x238c7c7806d00e6 0x28f403687dea003) (w 0x23bc1a88f8f12f6 0x37dc8008bd309fa 0x15f426a8ffd019e 0x37441a497b824a)) (q (w 0x20d41d54df78fee 0x3743f94ffd9aae 0x3f9c06e87e0a003 0x28f43ec5001a002) (w 0x367e2798d9f06be 0x5741af8a3d0031 0x40046cf8d4d2007 0x1d426a8df71ffa))))))) (q (q (q (q (q (q (w 0x28947cf806d00e6 0x4942be848512f6 0x141c2878016824b 0x367e0928fae92f7) (w 0x2cfc0b38fa90731 0x3efc4534df78da6 0x13f47e188bf1bee 0x121445e8d9f1162)) (q (w 0x15f409288a51176 0x364c1ac88a69bef 0x127e279849f0d4e 0x3ea64528fe7114d) (w 0x21c636f85f910e1 0x121425089f9094d 0x40167ca8a4a9f87 0x3f0c24f853d17a6))) (q (q (w 0x18bc0d88d7f0792 0x21545288bd71d06 0x22cc31e88711172 0x27fc51a87e3108e) (w 0x2b945a3866f0e72 0x1f5c3e787d31322 0x22fc7d4897f0dbe 0x1a2c6cf88b114be)) (q (w 0x229445d88371bee 0x2422092c57d024a 0x1c6a24fc4a7003e 0x4141728c4d007e) (w 0x1f5c397815b0f0a 0x21c64bf8e331c76 0x7da484c29b1299 0xe040ad8253171e)))) (q (q (q (w 0x129a6cfc1d10706 0x33c43881050042 0xa746cf832d05ae 0x121417282e10342) (w 0x1ce43c2879f03a2 0x25fc3e789ff0fae 0x2e2c5c48fd690e3 0x218c5c7847d02ee)) (q (w 0x3a525c4c16903a2 0x41c1c3805d0672 0x35c5c4815b04da 0x18425c4c0cf01a6) (w 0x25342aa85a7086e 0x2bb47ac85630ace 0x129c1bf80210766 0xda45c48e3b020a))) (q (q (w 0x3c844b1887106ca 0x1ce44ff8a35103a 0x1f3c3e9896b0f3e 0x13e44bf840f0fae) (w 0x20dc24284f30a02 0x235418388ed0326 0x41a1bfc30b1286 0x18cc6d044379762)) (q (w 0x3b846cf4b89853a 0xb9417081a1053a 0x34725d8c79f0f0a 0x1f2c41d84a10766) (w 0x3fba5d8c1931762 0x7dc7ec82771fae 0xb940ad81a110c6 0x38c7c58be7176e))))) (q (q (q (q (w 0x2ec406782cb01ba 0x23b40c981d1090a 0x2092165c30b060e 0x1b042838bb18bc6) (w 0x347636a8ef31cfa 0x3f5c16b82af1fb1 0x2e3c23e81771716 0x5de0b481d110c6)) (q (w 0x3d0c083803f0e0d 0x5dc5c4815b05c6 0x1e7c3c287391336 0x1f3c06780d301ae) (w 0x25ac4bf8bd30fae 0xdfc165836b06d2 0x23b40c988371286 0x391418588d5060e))) (q (q (w 0xc2c18388ed090a 0xdac65e896a82ef 0x50c13b84288597 0x2edc0b481b703ee) (w 0x158c10a83bf121e 0x193415682af176a 0x33c1af851105ae 0x21c21bfc19303a2)) (q (w 0x25a44a182cb0326 0x14d42f786c48597 0x193c5ce88250853 0x15847eb869d0c86) (w 0x19344898acf176a 0x33c1af82d70c86 0x14e426b48718cfa 0x23540bb82cb1713)))) (q (q (q (w 0x1274183830b11da 0x4942be88370972 0xb2e72b88ba82ef 0x10c3a74d9f82ee) (w 0x1fe417284bf17e6 0x35c3ca89931322 0x332c1c1823701a6 0x19f4353832d15a6)) (q (w 0x13ec27a88bd0cda 0x20dc24284f309fa 0x367c7f388bf02be 0x49445d830d114e) (w 0x5dc2be88a503a2 0x367c0af84851a9a 0x22ec092830d114e 0x10141c34bf382ee))) (q (q (w 0x22e4459879f1fe6 0x25fc6cb85eb0fae 0x1c44353832d15a6 0x13d445e86c70cfa) (w 0x57c27984fd09f6 0xda4202cd4d0ca6 0x57c45f8bf306ca 0xc344538d9f1fce)) (q (w 0x4940bb88bb114a 0x496242857d106e 0x243a0bbc1751e79 0x17a4412457d8376) (w 0x367e2878fca97e7 0x347629381691a39 0x36862da83b70acd 0x148e28e85231049)))))) (q (q (q (q (q (w 0x399a6fbc5351fc9 0x26444bf4e458ab2 0xafc779c76f1dc3 0x3cf677088309e43) (w 0x3cf469e86331e41 0x3f0e06c8f43866e 0x172414d4fcb824a 0x35fe1e48d7e9fb3)) (q (w 0x384a7f2cf8b1379 0x187c2b34fef87a6 0x1cc0ca83bf03fa 0x40260ad8862a00f) (w 0x402e129829117aa 0x3cdc0c783f114dd 0x152c6158b5914df 0x1bc48038fab02d2))) (q (q (w 0x2ae2615c3790d5a 0x38f43624ab99c7a 0xefc2b3500782aa 0x403e7d5900d832a) (w 0x552808cfcb0b4e 0x149c0b489fd1572 0x381c5364ab98cbe 0x63c55c8e29037a)) (q (w 0x25ac36a90110396 0x7da536c9691856 0x3eac8058073032a 0x2f144874ab985d2) (w 0xa145ac4c2b8376 0x2f145db501384f2 0x404c0e88c2b03ee 0x3cdc0da8b589857)))) (q (q (q (w 0x30ac03983bf03ee 0x43c4874c2ba026 0x63c7ed8b58a027 0x5a42a58c2b032a) (w 0x152e1bc86f11572 0x26400a83b707e9 0x2664878bb700a2 0x170c1f18ced16b1)) (q (w 0x40341fa89b90892 0x2640068073077e 0x43c089815503a2 0x266293816902a2) (w 0x264231846f1049 0x149c0b481510226 0x26e64dd82be8133 0x3642a590110131))) (q (q (w 0x25a419b84b914da 0x3bcc4c74099824a 0x26446a83370a97 0x34f204cc12512d2) (w 0xecc2d384a7142e 0x396250bc5630ac2 0x2ae63b78a6d9386 0x356204cc4d50131)) (q (w 0x250a615c195077e 0x26409289691dee 0x2c3e79e8b0e99db 0x3e4a7edcb9f0205) (w 0x2647e585a7201a 0x1bd45378eb69f97 0x1fda537c30506f2 0x19341598563077e))))) (q (q (q (q (w 0x72c0c789fd148e 0x33b41828fcb14de 0x72e0928ef70132 0x232c14f8f4f1e41) (w 0xcdc04c8a6f8572 0x14f20e5c1cb024a 0x3bdc0e54ced8fca 0x3cc3ef41cb824a)) (q (w 0x3647ff4fcb81da 0x4940e589452023 0x2f741ca40998132 0x3adc52c82810397) (w 0x405e00286b0a02b 0x2f407d800d01d5 0x406e2e88a38a033 0x3eac7dbc0731f6d))) (q (q (w 0xe3c79c813ea03b 0xe540da8bdca03f 0x153c80f4e359c6a 0x3eac80e802f1c6a) (w 0x39247c6454f8dda 0x40642a5832d1c6b 0x3644ef854f11aa 0xae425c849d11da)) (q (w 0x28e22a7c099024a 0x153a80ec50109f2 0x9c5e0454f89aa 0x1d1402d8187020a) (w 0x6840bf871903ee 0x26f41718a3106e2 0xccc19d8f8b1de6 0x25ac46a829f0a96)))) (q (q (q (w 0x23b436c83910602 0x4940e880d9090a 0x153e04c854f0cda 0xe3c5ee81b51d5d) (w 0xe54017901e871f 0x13cc017c38f1f1a 0xe3e7c98b1f02ce 0x3e4c1c785a72019)) (q (w 0xcb40b38e34871f 0xe3c80c88cb0a96 0xc3436989470ce6 0x153c4a188e31e9e) (w 0xae424284b9093a 0x269a1c7c099024a 0x5440a6828d0a4a 0x29645ee8f9d072a))) (q (q (w 0x153e18081751cfe 0x1d140c38027093d 0x26f451883710e32 0xccc19d8f8b1de6) (w 0x153c24fc8d50a96 0x23b436c80d912d6 0x135409281d1090a 0xc3480a454f8132)) (q (w 0x534226809c8e8b 0xa340368f3902a2 0x5fc1ca81f904ea 0xcb41718a310342) (w 0xa7c2a58f8b1de6 0xc340b387451196 0xe3c2a7894311c6 0x25a204ec099024a)))))))) (q (q (q (q (q (q (q (w 0x27604c809d139e 0x13f41c7c0d917a5 0x32025e0c9690a9f 0x2f0404e4e35847e) (w 0x20b42d74bc1824a 0x13f41c78124905b 0x26604e809911de 0x19cc68f85fb163d)) (q (w 0x1f9429e84fd090a 0x12943e189ff1386 0x15127c6c4fd090a 0x159a7cec15d08ba) (w 0xbc3ef501587e2 0xbe20880ed02ce 0xba80fc45515d9 0x3641868bd309e6))) (q (q (w 0x4945e080990a9e 0x59c3a2402f813a 0xbe5e08099005e 0x2194171828d1a69) (w 0x38ec3eb815d0f0a 0x1d1646b829f12fe 0xc3406c854f005e 0x2f0404e81250132)) (q (w 0x402c6709008805f 0x2660a58fab1c76 0x36240f781e905dd 0x235404c8da10b6a) (w 0x147c292840f104a 0x13cc0b4847b1be6 0xcdc06c896b1586 0x3cf469e4099824a)))) (q (q (q (w 0x23547d5900d0b4e 0x27609286731fce 0xbe20a5c63f142d 0x65448741e9837a) (w 0x7a41ed82b3142e 0x19cc3318e290ab2 0x2dd45b241e992d6 0x18dc0a582f90342)) (q (w 0xb0c15f817f053a 0x7a44a685cb1572 0x121433980d9066e 0x52e4b1812512d6) (w 0x2740a5854b11a9 0x49419b896b0132 0x2e743208be48133 0x118c23788250d06))) (q (q (w 0x149c0b4809d8aa6 0x250c04c8ac309e6 0x4944768969005e 0x25a409288ed1dee) (w 0x1294500853c8133 0x14f42e486288297 0x7a63398d1f0d1e 0x2354314c32d131d)) (q (w 0xa3c4fb8c931403 0x25ac3e5877902ce 0x1f9452e883903d2 0x12943e189c313fe) (w 0x250c27e848501b2 0x14942da882483d3 0x13cc58f4a178a3e 0x5d406c8a171be6))))) (q (q (q (q (w 0x12142d3896b0ce6 0x285e1478d891a3a 0x7a25bac4710c59 0xbc1478969142e) (w 0x5da0f4c1250132 0x12144b5849f0602 0x5de09280d903a2 0x276293816f0139)) (q (w 0x17bc2278f8102a5 0x1b040b7809d1b3e 0x25a401781770a4e 0x28041cd409d8132) (w 0x218c146816b13ee 0x27fc3bc87e51f3a 0x250c27e84a50f96 0x3640f48963013a))) (q (q (w 0xbc09284850132 0xbc737809992d2 0x5de26a8098813b 0x29ba0f4c6530cdd) (w 0x49424fc3371dee 0x38d204ec09d02ee 0x153c47149f78676 0x5dc092809d1403)) (q (w 0x251480888ee813b 0x2760928177013a 0x6f441483ed03f5 0x285e1968b5282ef) (w 0x13544654a6f8a96 0xbc7378a6f1783 0x49404c809d061a 0x34d60ac839894df)))) (q (q (q (w 0x153c5374d89865a 0x36244c74a6f824a 0x1de473788d71c16 0x362618687cb0e72) (w 0xa7c0bf8ef31749 0x39bc33788d71ab2 0x12146c484a70766 0x26404e830d005e)) (q (w 0xbe09280d914de 0x2661e583c91d4d 0x3df204ec3c71fb1 0x9b41c24a6f949a) (w 0x13ec5764d8982c2 0x29bc25384a50006 0x25405a4aed93fe 0xb0419a81869be7))) (q (q (w 0x283c6c44187857e 0x252271ac45d02c2 0xcd41be87651d42 0x1c1c53d4f7d890a) (w 0x17443dd8ebc9f03 0x3b9a281c9610a06 0x258428185d1066a 0x27fc42384a70836)) (q (w 0x2f4c77987cf15ca 0x140e06c848512fe 0x1b844b181250d16 0x1b2c4b586e511da) (w 0x1eee486802f1286 0x17244a68ec111a9 0x19e47418b651442 0x210c54c897e92c3)))))) (q (q (q (q (q (w 0x258c3dd89611443 0x1b94370896b11da 0x1eee01789430d96 0x574431828d0729) (w 0x8480f4ebd82b2 0x3af2773c1010a86 0xdc41044ebd8602 0x28c4788821f067e)) (q (w 0x3af446a854b136e 0x1f8c42384a71dce 0x2b9439c877913fe 0x13d43eb87cf1322) (w 0x2f4c4b1897f09f6 0x23b44fa86e306b2 0x364486868b2022 0x12e45c44209890a))) (q (q (w 0x1eee3dd8ebd893a 0x3f660d883cb179d 0x3352796c3651e59 0x11d62348e6908ea) (w 0x39a431686811ec1 0x50a23ac5b308ea 0x9d44854cd5865a 0x402611b87649cd3)) (q (w 0xd345698f611b35 0x338c7b08d28869b 0x11d21a6c5b3069a 0x85223ac1690a22) (w 0xbe432682b11f92 0x37144104d298cc6 0x172c353860f065a 0x38a4412894d0cfe)))) (q (q (q (w 0x118c237815b04da 0x154c431845307d6 0x258c0b485110fa2 0x1f466db896b08ea) (w 0x18f40da900f05f1 0x1aac75886a315a6 0x149428f88250b7e 0x144446a87bb0fa2)) (q (w 0x24123e8c943005e 0x371652689ff1eda 0x1a8a39ecb550e79 0x1a8e2df83b71e4a) (w 0x263a3e8cebd0fa1 0x39dc1be87d70ef2 0xa7c06c8e3b12fe 0x1f4609287d11d63))) (q (q (w 0xbc3e88f6711d9 0x1e1e10f87869e4b 0x28c411f8f678632 0x1e143bc82e3131e) (w 0xa7c4bf8e770fae 0x1a2c4a18f2511aa 0x3c963e88125005e 0x3cfe18081671e7d)) (q (w 0x5640ae8fdd0735 0x23b479283591c76 0x4943dd80d90fa2 0x1d40fe47bb805e) (w 0x1724760893a8fa3 0x2b944238e8316ca 0x23ec281897f0cf2 0x3c9632682f28cf3))))) (q (q (q (q (w 0x1a2c4e786790249 0x1b1c4a386db1282 0x19e63dd802f0dba 0x232c3458eb1139d) (w 0x1eec36e81250cf2 0x4948088679805e 0x1f6401a8f5a9edb 0x3f1407980ed1b8e)) (q (w 0x18bc6bf4fdd80ea 0x23942e58b6513f6 0x5640ae88531fba 0x1f8c18288db0a86) (w 0x13d427d84f31032 0x230477087c3094a 0x1eec36f86db11d6 0x19e4092848501b2))) (q (q (w 0x27d44bf8ae5108e 0x27ee017868b1eda 0x236c4fd853b1dcd 0x13ec25387e30e5e) (w 0x3b843e184a509ea 0x1b7c7b686db11d6 0x121406c87bb005e 0x19a4fdc679024a)) (q (w 0x28c42538021007e 0x27fc1718105131e 0xdc43c287390ef2 0x5743eb87cf06de) (w 0xa7c71d897f1156 0x3647b689f513f6 0x4940e884850cf2 0x2f02017c02f0d16)))) (q (q (q (w 0x13544a040679cde 0x3a0a455ce8f0cf3 0x25fc2818ae5108e 0x14b429a8f2e93f7) (w 0x3b9e56986a69aff 0x3db6064810f1a89 0x2e563048b950a85 0x7e27b5c5191ed5)) (q (w 0x28c40d0805b02fe 0x1ce43bc82e3020a 0x121425e87d70f0a 0x2d4a7eec29f01b2) (w 0x39bc460500b86b2 0x3b32807cfdd2016 0xcb410f86a717e2 0x1de4423898f1462))) (q (q (w 0x13d427d87d715ca 0x2f4c25e836f09e6 0xa7c06c84851cee 0x1a9c3bc8628a023) (w 0x2f4c25e84f30fae 0x19f4314c0d9090a 0x336666c80bea03f 0x2b943228671108e)) (q (w 0x12f431488e52043 0x230480f88f12022 0x39bc41b900f061a 0xbc805500f890a) (w 0x409626a88e2a047 0x494017900f2046 0xbc8079024a047 0x403e0929023061a))))))) (q (q (q (q (q (q (w 0x30024d2c1831349 0x2d1c49d4c0186b2 0x6841e38bcea047 0x4e2813c5870b0a) (w 0x17040cf8f6d0062 0x14342af85630d36 0x112c22781548d37 0x93c2768b82a053)) (q (w 0x12f2815c5f5049a 0x3c4c78f502d9322 0x244a78fc63d0cb2 0x40be33e86bd0896) (w 0x1a9c63284e10d7d 0x2b4c329867d0b1a 0x40a6814902aa063 0x25fa5b1c15d16c5))) (q (q (w 0x18b2810c6292042 0x15841f78e250512 0x1b7c2d985590abe 0x2224810888aa057) (w 0x40d6807902aa067 0x40d445c902111a5 0x3b3435350358dbe 0x2f4c57284f3108e)) (q (w 0x35ec2e48ecd92fe 0xc0c06c90211e26 0x2bd281bc6df0cde 0xfac1f684c31c26) (w 0x2ce40d08b8307a6 0x35ec52890398c66 0x1ce44238b63109e 0x22944bf87d715ca)))) (q (q (q (w 0x121481a85f9206e 0x19bc18190330d5a 0x40ce80786df122a 0x1ce481acb63109d) (w 0x40de4bf87d702e2 0xe6a819c1672065 0x1a0442e8359122e 0x18a40ac815d2022)) (q (w 0x36416d8e3b106e 0x40f60ae8bf4a077 0x2c2281fc47f0c59 0x335c428815d1c3a) (w 0x25cc81e4e1d890a 0x292a820c15d1686 0x14f40d2867b0f22 0x2f5c5b28d531d06))) (q (q (w 0x27fc3fc89c30fca 0x172c24284a50f86 0x1a04622839a8f23 0x41043c884f30d4e) (w 0x3640b38f13106e 0x1e4470e88d28f23 0x403c466888b1e26 0x40cc81d80d90572)) (q (w 0x311636f8b5d0dbe 0x15e4149847f1e65 0x1cbc31b8b63109e 0x38760d48c9d1672) (w 0x25fc3e98a351112 0x121448a88b3114a 0x18dc66687d29e67 0x21540d48b3912fe))))) (q (q (q (q (w 0x215624288b3114a 0x333636f8f33122a 0xe6442681591685 0x25fc4c889070fc6) (w 0x222444e830906a6 0x2d7436f8f33199a 0x1b7c8079033188a 0x1ce40ea8104909b)) (q (w 0x3bcc59c87d71462 0x121414f8b4392fe 0x3b4c4bf4c4581b2 0xf1c0d08b82999b) (w 0xdc41d4863a9da7 0x39dc3388ae5007e 0x18a44bf8ccd1672 0xea614f80d9090a))) (q (q (w 0x3cce26a8c451195 0x3ccc819c4d51129 0x410c36f8b5ca087 0x1b7c48a88b0a087) (w 0x403c426904309aa 0x15841ab8e24909b 0x16cc1abcc090abe 0x1e463c888d2a087)) (q (w 0x222c3c885f91e3d 0x1b7c807903b119a 0x1e4642686590caa 0x229442a87ff1c39) (w 0x38ea3ffc4851166 0x392c6e848559a6a 0x1b7c3ff83531486 0x196432a86430c7a)))) (q (q (q (w 0x21523ffc791109a 0xd4c6e88855819e 0x1ffc4448d358612 0x190c36f900f0f22) (w 0x19647994791909a 0xe623ffc791109a 0x5bc2a5832d0cd6 0x403c3ff88951116)) (q (w 0x1e4442686590dbe 0x19467381028cd7 0x241c1cc885b02b2 0x374416880cf02fe) (w 0x22c40d4830906a6 0xe623ffc6df1276 0xc241a98a430aa2 0x190c26a87fe9487))) (q (q (w 0x290c46547ff8caa 0x18f436f87ff114a 0x19ac3c8884d0cb2 0x222452188948fff) (w 0x18f43c8866b0ffe 0x19ae36f900f109a 0x28c40d181811901 0x3bcc17182e10a96)) (q (w 0x3cba3c8c29f1f16 0x19f4353858d09c2 0x2364489902f1e26 0x2d743ffc7910dbe) (w 0x222a426c66b0dbe 0x2134451901f16ba 0x290e33586df201e 0x3206286902f1e55)))))) (q (q (q (q (q (w 0x3caa673c6df1229 0x32044ec4e1d89c2 0x1b7c67388bf0b1a 0x392e3358c8186b2) (w 0x2f1c0f04a439486 0x241c4338c19207a 0x3744604817f019e 0x22fc18483531e06)) (q (w 0x228c46c81a90f22 0x190c32986591d46 0x1b7c8078a430c7a 0x213472547918cd6) (w 0xc2418188a4909b 0x2f1e14f8e4c9487 0x18f43298c01128d 0x21363c8866b109a))) (q (q (w 0x225433e865317c9 0x1e4442688a30dbe 0x2232335d00f0cd6 0x1e46807866b188a) (w 0x213640f823715a5 0x4325f2c0d91c91 0xafc18e87178e2e 0xed415180bb0f46)) (q (w 0x17c4ff84a70df6 0x13d43eb87cf00c6 0x12f46668ef309f6 0x300606c848517a6) (w 0x403c60cc8db111a 0x40bc7b54e4b8cd6 0x36b63458dad1c9b 0x35ec2f485eb2061)))) (q (q (q (w 0x19ac72590249e07 0x3dac223858a9c97 0x19c459c8e1f0342 0x172446086af0c66) (w 0x12142ac8d7b064e 0x6a419388c09e27 0x200478988e517ae 0x403c4468e41108e)) (q (w 0x392c4538c6111d6 0x19ac8124f1f8cd6 0x2fc4724f1f9e3e 0x29242e485cb0c8a) (w 0x2f4c1af84f31d9a 0x4094766cc6111d6 0x1abc6cc88e49e67 0x25fc572884716ca))) (q (q (w 0x229c78f8f329b33 0x387a78fc66b1c96 0x3c7c478867d1c9a 0x39245244e1f8cd6) (w 0x392c4538e1f1c9b 0x19ac78f88f10cfa 0x17c22a8ca09c3f 0x35342a18c7718a6)) (q (w 0x1ce406b8485020e 0x25fc4c887e30fae 0x1a7442584a098a7 0x17b4632484b89e6) (w 0x1f40888113042a 0x212c0a1813d00fe 0x3e22425c9cd1af6 0x2ce2632c8c105fe))))) (q (q (q (q (w 0x212c31988e50352 0x5641af84851b32 0x214c4bf87cf13fe 0x33c6328c5302ba) (w 0x236c63088eb13ce 0x31964e6868b111a 0x2ec38bc7170f45 0x1bec1da86330cf6)) (q (w 0x129c27d84f51b32 0x23ac46d848517a6 0x17c03187d718c2 0x33344bf87cf13fe) (w 0x279c8078c65111a 0x229c70f89cd0d16 0x2a6a05dc66b1c96 0x2ce44bf88eb0c66))) (q (q (w 0x12143c88fa918c2 0x23940d4865311e2 0x2304807888d0caa 0x2ee33580bb0cb2) (w 0x25fc57288471945 0x407c5ae88ce8cd7 0x239c36f866b12be 0x339c45a466b8176)) (q (w 0x19ae05d88e70cd6 0x1df40828caf1461 0x208c3db872f0ede 0xc0c44c88cf053e) (w 0x3642cd859d061a 0x1e4626a893c8cf7 0x28b23d1c7cf0979 0x22d41a9830910aa)))) (q (q (q (w 0x167424287a31bb2 0x196446786df0b36 0x2ee05d88e70cd6 0x157c68183ef0c59) (w 0x166e2d98ce31c72 0xea22cec9a50581 0x300444543a9988a 0xc0c41b830d0752)) (q (w 0x40fa1d4c6df0cde 0x1ce481e8851196e 0x389c27984a50f96 0x222c2c888d30b66) (w 0x3641d485692076 0xc0c1868915090a 0xea605d86df0cde 0x1a9c2798ac70d35))) (q (q (w 0x40ac45c8a510ce2 0x12e424e84850ab2 0xc344448303206e 0x2b9442387cf13fe) (w 0x19bc1ac80cf12fe 0x22e2335c6df122a 0x19ac459859119ae 0x1ce45b1884f06b2)) (q (w 0xc34444897f0fae 0x19ae36f89150cde 0x7640318e730df5 0x27fc3358ccd1aea) (w 0x1f5c3e787850e72 0xea44448a4312fe 0x20dc1868915090a 0x2ec36f866f0606))))))))) (q (q (q (q (q (q (q (q (w 0x222c80f88a28753 0xc341d483030ffe 0xea464086df0cde 0x19ae60182148753) (w 0x306234dcbe51c4d 0x408446047ff8752 0xea447287ff1cde 0x27fc80c884a8fff)) (q (w 0xcb43e7902910a6 0x152c4bf815902ba 0x12e424e88c11c76 0x36415c86ad0a72) (w 0x208e36d84851af6 0xc14462824902ed 0x1ab42ac8d7b1046 0x502411cc190db6))) (q (q (w 0x208c3ff4145828a 0x23aa3ffc3a911ca 0xae444685910d36 0x1a6e1d480bb0ffe) (w 0x1a6c73790111181 0x1a6e3ff83a911b6 0x10ec3948721010d 0x13d45188aed043e)) (q (w 0x6bc2b887cf0fa6 0x3bcc0ae853b0632 0x2ce473b897f17a6 0xa7c71d854b1fb2) (w 0x7e2043c0d9090a 0x5fc00f8f0f1c02 0x28d442382c1094e 0x13ec319862f13fe)))) (q (q (q (w 0x1f3c3e98ae500b6 0x33345e98ef31b32 0x36446d848512fe 0x21c46083050b96) (w 0x164444685cb11b6 0x1ffc34d86db11d6 0x3b3221dc3a90176 0x25fc57288471e26)) (q (w 0x36643198b388d37 0x22346328ccd03b2 0x318447580bb090a 0x3d641f88a2483b3) (w 0x1a6c0ec87ff8616 0xea421d88a711ca 0x1a0469f8adc83b3 0x17d410a840912f2))) (q (q (w 0x2eb42ac8d7b0332 0xbfc1558bff06ba 0x12e424e81d91182 0x10ec4538c610d5a) (w 0x30420ecc3a911ca 0xfc42b185670d3e 0x29841858193144a 0x23ac0ec8591111a)) (q (w 0x2ec21d88a718c2 0x407c46041d98752 0x10ee5308e6f114e 0x10ec44685911b59) (w 0x279c4788f0311ca 0x2ec34583a903b2 0x2f046228e5683b3 0xc0c18689152066))))) (q (q (q (q (w 0xea60ec89cd0cde 0x2f1c77981d71461 0x7641d4902483af 0x40ec69a88b283b3) (w 0x233475186df0c86 0x24ea1d4c6550cb2 0xea632a83a909aa 0x18fc31e904311a5)) (q (w 0xc3418486df0cb2 0x22e44e583568877 0x1a2c2c8843b03ae 0xea436f863f0c7a) (w 0x22220ebc30d0612 0xc340eb888b0c52 0x1b7c32c863d0612 0xd5e36f900a83af))) (q (q (w 0x75e0ec80bb03ae 0x23aa1d4c22b033d 0x7442c8830f18c2 0x229c80890248877) (w 0x19a421d888d0616 0x194c47888370176 0x75c460865511ca 0x229a21dc1d90cb2)) (q (w 0x6a44758bc718c2 0x195447280bb0b22 0x76432c81d71182 0x21c2b78b388c53) (w 0x402043c485053e 0x1d403680cf2006 0x64c51282d500b6 0x1f5c39c8087114e)))) (q (q (q (w 0x135461588e312fe 0x230421d8629111a 0x196441b81d711ca 0x2ec0ec86430caa) (w 0xc2433d88b4810f 0x21c4738357090a 0x2ee04b8214810f 0x276421584e11049)) (q (w 0x40bc2f58a79143e 0x14f20ebc9131a9e 0x3c9c2b141d988aa 0x6742b1443b8abe) (w 0x14c2c5456f877e 0x36cc72d890a8c53 0x19a61cd81ef04ea 0x353a33dca2f03f5))) (q (q (w 0x161a34dca790bd6 0x2ddc0fa48238bd6 0x397c0c98b8d145e 0x6546d9484b8ab2) (w 0x1a7429f4855877e 0x2f5a29fc7cf09e6 0x166c4b148999092 0x191421d48db8b22)) (q (w 0x1fe44e18bd6934b 0x44434087029397 0x642381d0411886 0x14444a149cd8492) (w 0x3644e6890b0e06 0x279e0e882b90622 0x324254dcfb10b15 0x25342cd896313ce)))))) (q (q (q (q (q (w 0x19a24f3cb53010e 0x25fc0ac87cf13fe 0x19a606c84851c76 0x3f74563cf3f11a9) (w 0x279c44f80870cd2 0x250a334c087129a 0x255c0ac817518a6 0x56471d49e7921a)) (q (w 0x2d76552886295db 0x255c3458c5302ba 0x245c0424bad921a 0x144434085bf0286) (w 0x2eb44a18a6b15ae 0x1a2c4f380cf0736 0x1564727859b12c6 0x29ae8208b5c93cf))) (q (q (w 0x2c4c12483d30535 0x14442df890b104a 0x3dfa56bcc8d15ae 0x2b5c4a14b139626) (w 0x166c4b1839b14d6 0x2bb42ac856f13ce 0x21c2ac856f13ce 0x21c33488bb129a)) (q (w 0x29ae0b38c4093cf 0x227c56bc30719d5 0x21c33488bb13ce 0x70c335466986b2) (w 0x3002335c66305f2 0x21c4a188bb121a 0x20942338c8893cf 0x50c089810f00fe)))) (q (q (q (w 0x156429f8b5d827a 0x1ce45b18863019e 0x14fe24284bd0fae 0x13cc34e8aa70945) (w 0x2d741668bb88947 0x218c29f85590946 0x1f3c39c89ff16c6 0xe4c4f384bd0fae)) (q (w 0x250c4a684850722 0xe4e33480870dca 0x2352251c7030729 0x3640b384a3188a) (w 0x250c37189631176 0x218a251c0870dca 0x314c0ae853f9b06 0x1a2c06782d3055a))) (q (q (w 0x14fa381c90d12ae 0x128c38190411546 0x250c37189630726 0xe4e33480870dca) (w 0x250c18382091175 0x250a251c9570dca 0x227c4ab86e50412 0x82442588ba8413)) (q (w 0x826043889f0946 0x19a410483590725 0xe6a104c087129a 0xe4e35386811886) (w 0x33345e9806509e6 0x21c0b388bb01b2 0x14fe2df8a1e8947 0x782334c1a9178d))))) (q (q (q (q (w 0x5fc3b1886304be 0x35c16b8707154a 0x97e4868957019e 0xe6c279827d1215) (w 0x258c12f8aed17a6 0x15e41e583710b96 0x1e1451a857b05ca 0xa7431b82a5054e)) (q (w 0x2ce43eb87d30ea2 0x21c242897f193a 0x128c04388db0352 0x235417d8a6a84bf) (w 0x97e251808704be 0x12e424e8c0d09ad 0x21c251825f12d6 0x15ac6f486a684bf))) (q (q (w 0x25fc59c84f30f9e 0x364242829f17a6 0x21c4ab87bb158e 0x128c56b88ba8947) (w 0x97e043825f113e 0x1b94251cebd1285 0xd64043820904be 0x97e734839a8413)) (q (w 0x263a2b5c1590735 0xb0a381ca311f4a 0x13cc5f547bb973e 0x8545bb88229097) (w 0xedc56648238cb6 0x21c10488ec91b7 0x8261878b46810f 0x8524f3c50d0d4d)))) (q (q (q (w 0x33043558a6b8b76 0x2a8e35386450d02 0x3a5a552c27f15e9 0x177c6d34aa78cc6) (w 0x2b365dd82c0958f 0x2c2238fc71f0429 0x350a56bc0d902be 0x188a576cad30bca)) (q (w 0x288c5dd4af58bce 0x2eb6112862c96ef 0x2ee65af856107de 0x13cc2428ad7010d) (w 0x2ee42af4bc79c4e 0x3024196884c9773 0x23ec49e8bb90c8a 0x3c3436d85b309aa))) (q (q (w 0x1ce43bc8bc71aea 0x13cc24284a50f96 0x213606c80871c4e 0x19f450f8d2315a5) (w 0x3efc4584bc78b66 0x389c279884d09aa 0x1582426c087090a 0x191466f8b5f175a)) (q (w 0x16cc35586a50a1a 0x2d7c1128560975b 0x337c57a882497af 0x19144d685190a1a) (w 0x2eb41b08ad316be 0x1aa257ac84d0b66 0x2b5a5d6c67f0a1a 0x3ffc0434be589e6))))))) (q (q (q (q (q (q (w 0x364370894317d7 0x68404e4c019176 0x303675888d4813b 0x21364268c0115e9) (w 0x135444a8be51c4d 0x1214426889f1112 0x3c3440f484d810e 0x2f9623380ae95eb)) (q (w 0x3006322867119b1 0x206a388c5f30e21 0x91c14b481b8342 0x150a60cc0b7015e) (w 0x174c80d4c2b88ae 0x10945ad8c489883 0x3b125adc6a30b7e 0x3dec67f4c498d02))) (q (q (w 0x135452f894698c3 0x2d6c26a8c6098cb 0x2e1c632867d061e 0x2fac0438379090a) (w 0x1b1c5f5894698c3 0x1c7a640c6dd18cb 0x3df238fc6a90b82 0x1e5c3f2838506d2)) (q (w 0x1c5c1da4caf865e 0x29bc25380030e0a 0xa7c1978caf13fe 0x121458484fb1d42) (w 0x3182001c29f151e 0x16fc43647179902 0x1c5e06c871690db 0x9a41c280db1f01)))) (q (q (q (w 0x24ea537c7390f3e 0xdf46a986b51ac2 0x270c25d83c714de 0x12143e587c31322) (w 0x1a9a1bec93d11f6 0x13cc1d9801b134a 0xdf425284a70df6 0x23ec1968087090a)) (q (w 0x29be02f8ccc934b 0x269653784d51349 0x18f432c8f1b0d4d 0x137438287ce951f) (w 0xa8c5e98503097a 0x269447d893d09bb 0xcb419a8a8f09aa 0x21c758868b090a))) (q (q (w 0x10ec2ac893a8a07 0xecc20d801b12ba 0x297425284a70df6 0x12ec1b68af50eee) (w 0x1e5c3e788410702 0x121447d893d1b8a 0x257604382690d16 0x140c4ae82a31e41)) (q (w 0x2fac33c84d514de 0x2fac819884d0e2e 0x3c5447f450381b2 0x1d944a446798fd2) (w 0xecc00d843a934b 0x12141be84a70df6 0x225453788fb010e 0x1a2c24284dc951f))))) (q (q (q (q (w 0x206c17c44dd810e 0x169c2c885cb1037 0x6c354893b1f26 0x19342aa855909e6) (w 0x2a3c25286fb0c8a 0x1214196833506fa 0x21c44a8a6f04d2 0x257447d893d09ba)) (q (w 0x23ec32c8a6f09ba 0x232a1bec895127a 0x2504043837d1fce 0x140c06c86dd17d6) (w 0x1a9a1bec84d0e2e 0x35dc817858d1c3a 0x194c33e8387065a 0x57c629450382be))) (q (q (w 0x2fac38bc0870d16 0x395c45c88a9116a 0xdf61be8889109a 0x25763538dc115a5) (w 0x1aaa547c2a11471 0x2bd656986a71892 0xbe2388d02f0e21 0x96c7a64c498386)) (q (w 0x31862888af498a7 0x2b5a640c5eb0321 0x1ed44124ad7890a 0x1aa42e085bf042a) (w 0x320456b84f30f6b 0x3ac45ea88d5065a 0x21c33e826902be 0x16444a685591b52)))) (q (q (q (w 0x2d6c6fb891295af 0x157a657c65b0cfa 0x143428c856117f2 0x2b5c44f469d8d3a) (w 0xdf445d884d12c6 0x320456987b495af 0x36a434e8c0d0cfa 0x21c45d8559195e)) (q (w 0x3c1234ec37d090a 0x3dcc40c47b58b9a 0x169c11b860b1472 0xcbc354871f0f6a) (w 0x3ba2657c32d066a 0x2644526890512de 0x3a841c387950f2e 0x3f640014cb7890a))) (q (q (w 0x32dc65788d5053e 0x255c58484f309f6 0x21c2428ea1121a 0x22ec44f896304d2) (w 0x19f456b869d129a 0xe043884d06fa 0x1464239807f0861 0xa34ec5bf076e)) (q (w 0x3032001c08702be 0x2b5e4a180871b6e 0xdf44b588bb0006 0x58450783868007) (w 0x1aa4431832d08ba 0x37dc66785bf0d3a 0xaf2507c67d0a6a 0x3640014c0d8302)))))) (q (q (q (q (q (w 0x307a001c37d1176 0x318435381910c92 0x3aa657c6630a22 0x8b40a1813f021e) (w 0x2e9265bcbb50336 0x64460f817f053a 0x3bcc1df871f0ac6 0x20545af8fab0d2e)) (q (w 0x23543318caf196e 0xde424e8315188a 0x5a4288832d0ab2 0x227c0438beb1286) (w 0x32da34bc37d1176 0x273414b4caf86c2 0x32bc40a8fab18d6 0x56c431851108fa))) (q (q (w 0x31145ea88d502b2 0x9a41bc849d062a 0x21c5f5894312c6 0x156442688bb113e) (w 0x2c8a34bc69706fa 0x18c77e4b7796ee 0x40b43a887c30df6 0x255c24284dd14de)) (q (w 0x21c5f58269121a 0x253444f85911176 0x21341be89630d2e 0x169c40d40038006) (w 0x191432685551cf6 0x36400144dd8c7e 0x3122001c37d1176 0x13bc24d46978cc6)))) (q (q (q (w 0x2eec15f44ef8196 0x1e543cb89c3149a 0x13bc19546fb8702 0xafa40dc2b115ba) (w 0x213614f836b1422 0x327a508c5291cd9 0x14d45424a6f8556 0x2eee3318cc0950b)) (q (w 0x315247ec3a711f9 0x19846844c498a66 0xf3e1d283ce98ab 0x3f5a64fc3071f1d) (w 0x5d47cd4caf9716 0x2bb63648aec996f 0x3b5a014c2fd0051 0xe9404c4cc18b2e))) (q (q (w 0x2f1e3648bc68133 0x3a823dac5990f69 0x19247844cd98916 0x34260b38f3899d7) (w 0x10b2003c0071f0d 0x5945ae442d82ce 0xdd618c837496bb 0x39c2438cd7710e1)) (q (w 0xd7c51e4d3591fa 0xb6428b8d5e9a9f 0x31ca6a9c35f01ce 0x1b5c3c44c7382ca) (w 0x1c7e569871e8f13 0x35ca6afc1651eb5 0x2fb46b84d618caa 0x353c52f87e117db))))) (q (q (q (q (w 0xaac17f865515fa 0x13547ff89469b33 0x308476f4da7810e 0xaac32c82ff0d8e) (w 0x1b1c33e8e4c9843 0x2cc26d3c37d1b4e 0x2bf617f8afd1f26 0x2fac57e86dd064d)) (q (w 0x3ffc4654afd86fa 0x30226d6c08709aa 0x2fe26dbc5b31bce 0x3f9c6d64dc5876e) (w 0x92410a4dd9810e 0xb926f4c62d0c46 0x3f9c0434e019f16 0x11947278de89c3b))) (q (q (w 0x2bf46ec4de98c8a 0x1b745a34afd9b4e 0x376612d8eee9b4f 0x1b1c5ad8d7f1aed) (w 0xc1445288d90cfa 0x319474f4b5b890a 0x14e40334b5b96b6 0x2bf45ad80678dba)) (q (w 0x21c75888b096b7 0x35fe75888be98cb 0x2d6e5ad8beb18c9 0x2d6a632cd7f010d) (w 0x1a045354b5b89aa 0x29ae56986a70d56 0x35fe23285e70c55 0x384a6d6c3051b59)))) (q (q (q (w 0xac44d482150bda 0x381c757818d1c32 0x6360de8fc51f26 0x387e043868b13f5) (w 0x19143408b8d0429 0x23ec70f4e398e3e 0x3a3c0c6893b0b96 0x232c455893d0d5a)) (q (w 0xac4178418d97d6 0x7ec1418277042a 0x20140ca8e069157 0x6d475b8a4701da) (w 0x13cc402ce390416 0x22c4452815f1612 0x36b40338485031a 0x38745ad8afd010e))) (q (q (w 0x1a7c80a406796b6 0x39bc7ab8a250326 0x40047fe418d8616 0x634512806d00e6) (w 0x636043830b1f3e 0xfd2033cafd00ce 0x44c7b648a587aa 0x128e03384a295fb)) (q (w 0xc25186e108e9 0xacc1d6447580ce 0x23141ed8fab0d2e 0x3ac446a8e2910aa) (w 0x19c45d80870006 0x128c29c8ad708ea 0xbe2462c0671176 0x3f8a5adc63d0c92)))))))) (q (q (q (q (q (q (w 0x24344fd4dad8a3e 0x1a2c2e589570a72 0x258c4b58067010e 0x23144a68ad700ce) (w 0x11d445d84a30a72 0x1914354447580ce 0x283c34e8fe8918b 0x2efc23a49fb9bee)) (q (w 0xf3a507c4a30dc2 0x206a56bc5d10b96 0x393c1ae82150d02 0x2efe15585590d2e) (w 0x393c60dcc1b16b1 0x25342e5859109ba 0x1a746d6835f177e 0x13746d28faa89bb))) (q (q (w 0x5640ad886306be 0x227c71d82690556 0x127434584b90052 0x23544b58475010e) (w 0x19c50789630946 0x21c7f3896a8053 0x15ea014c0670052 0x17a461944a399de)) (q (w 0x46c195457b8a6a 0xcae2c881e08237 0x1cba507ccbd1285 0x2fac5074cbd957a) (w 0xa603384750052 0x2b32033c11302a1 0x60c1604475949a 0x1e5c4e18474941f)))) (q (q (q (w 0x2ddc1c144758f2a 0x33c17f8a56959b 0x3cba52bc37d0052 0x37a25bbcc691fce) (w 0x2ddc60485b319c6 0x21c1af8cf5191a 0x1c5c4694beb8db6 0x222e41b88cf1116)) (q (w 0x4c34082ad1a89 0xf4c2f68d17042a 0x35ec72788db16ee 0x317c24e84b90ab2) (w 0xd7c3368c8d019e 0x18dc4fc4b77810e 0x27e62428d4d1672 0x317e7ef8637179d))) (q (q (w 0x6a42c88ff313f1 0x20dc3458b7712a2 0x259c451895f02be 0x21c5f5888b1fce) (w 0xf6c0e28b8292bf 0xb8c3bd81e093f3 0x27e44a881a90b22 0x6640ce82150fc2)) (q (w 0xb6414e82ad02fe 0x9a44af8a3d05a6 0x222c7f388a312ce 0x21c5f580cf06be) (w 0x2f047f389468ef7 0x21c1be8a570ef6 0x1f8c4a4437d8052 0x12f46a6899109ea))))) (q (q (q (q (w 0x1ce4656477b890a 0x12f43bd87d71f2a 0x56c21b477b890a 0x3c441a0443780ca) (w 0x3bbc1c1825504ba 0x175464a488b82be 0x1f8c7688b630a86 0x13cc27a84fb0e72)) (q (w 0x12f46a687d71322 0x2534043815f090a 0x235424e84b9177e 0x1e74423888b06d6) (w 0x36445d868b1c82 0x21c38b89630b66 0x3eac4ab890d0052 0x222c1b588d5033a))) (q (q (w 0x1e74423835f191e 0x1a2c06c8e411176 0x227c4ab8029019e 0x250c4b5808706f2) (w 0x16c1fa437d86fa 0x36646104717820e 0x2a8404349518d5a 0x1b1c33e8a4909e6)) (q (w 0x258a4afc37d0006 0xa40af88850ef6 0x255c1be8003010e 0x1dee4af889f121a) (w 0x36224afcdf70d81 0x295e0b0845d15d2 0xa743a889e905ad 0x2f924f4cb39193a)))) (q (q (q (w 0x17a469d4ae9812a 0x16444f44b778ab2 0x3a945bb893b0352 0x12141af8c8d10da) (w 0x232c363867d019e 0x21c442894104d2 0x2254014800312a2 0xdf61be877b1286)) (q (w 0x154a3bdc1690aa5 0x13541be446b88d6 0x27a62e98c2292a3 0x36b404d8fab02a9) (w 0xb4c412831302d2 0x1aac324819d0b7e 0xd7c5248c8d1736 0x318404388bb06f2))) (q (q (w 0xa406780d90a22 0x39ea5dfc95106fa 0x13745ad80850b7e 0x5a41af8fab0382) (w 0x2d744c2882489bb 0xdac21b88630d3a 0x85471884dd11aa 0x44c0878111121e)) (q (w 0x12e40b4813d0286 0x6741af851104d2 0x12741af8c8f0332 0x1b2c4b58029019e) (w 0x258c44f86e511da 0x25441be8bbf0dc2 0x2b7c4d540038006 0x1376719879486fb)))))) (q (q (q (q (q (w 0x2b847f849519dde 0x1e543cc89931322 0x57c45a8404930b 0x34aa202c48501b2) (w 0x223e1b585d7111e 0x1e524d5c0d91f51 0x27b42a24b5d9dc2 0x1a9c18d84f305c2)) (q (w 0x1a2c1c1832d0682 0xc6c1b284048637 0x140c132825b0c0e 0x194c5e38f5516ba) (w 0x3d044d58c650cfa 0x21c0af83791cde 0x22d400181251152 0x3532092c02901b2))) (q (q (w 0x26ac182880509e6 0x57c09286c7117e 0xde4014848501b2 0xa47a78003010e) (w 0x496001818d09aa 0x28941df806d0755 0x22ea0c6cd57106a 0xc6e092802901b2)) (q (w 0x23547f3888512d5 0x494001808705fa 0xa4067818d0636 0x1d92202c31b0006) (w 0x21c2281c26504b6 0x3f9c4b5819313f6 0x21c01482fd11aa 0x1ad2043c1250006)))) (q (q (q (w 0x21c0c6480586d6 0x33c18d840512c6 0x4944a180030052 0xa4001831b06fe) (w 0x18fc7924003824a 0x21e2b684ba8053 0x4961ae8c590429 0x5400b80110761)) (q (w 0xc6e32286a6831b 0x386432682b11045 0xcbc74e437f837a 0x16ec33544058402) (w 0x194431456d8d4a 0x1abc65388128cd7 0x21247458ca31306 0xe9e1d386310fde))) (q (q (w 0x3bba409c9b30205 0x3f6c160447588ea 0x296c78648238546 0x1c1c1b68a7b1e9a) (w 0x17c0af882308ea 0x27a43b1447580c6 0x1234409483594f6 0x20d419786fa90e3)) (q (w 0x11d40c0870714f6 0x21c4134805f00c6 0xcd441a447582be 0x26240814835865e) (w 0x20d662988349307 0x136e3ae84db0979 0x24944c4c4d51235 0x19f4363895c9357))))) (q (q (w 0x1b6c2d98bb892bb 0x14b467f49b38ab2 0xc5bb86c71c1e 0x26924f6c55911b6) (w 0x270c3f78f0d1d06 0x1cc43978739149a 0x308c084836706da 0x27b4494847588ea)) (w 0x23cc48f892304d2 0xc4d984d3118e 0x26966bd85c902be 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,2576128490155799620174094440783916),(3,11438305440069153259539),(4,1130524467044843668),(5,25389877416323669033009156),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(20,124806919282838),(23,9482387620504831451221),(32,12618969110134265028615),(34,15348006342191923396615),(37,1108012517093875847),(44,7305658333200229924999),(51,122060488835222),(67,12618072903707244814418),(76,262474421489161483201370275844),(78,127001042673703),(93,102266125279367),(95,1121527164602957921),(100,100067639189659),(102,14429888659),(109,1261054627659644933),(139,1126021967399051411),(140,1126003273486450835),(141,1126020315983863986),(146,9445872497403442348204),(150,7674638250120938897544),(154,66800826099900788803485832),(162,8117414157682969051276),(165,3579082728200118861844),(167,8302034716959037333646),(187,8523413676736950698153),(188,1153060609002741948),(189,12839492372788973043793),(190,188024743452742),(195,762659318182941565120581632004),(196,1315079681447600132),(198,124809201172684),(200,130857387352239),(213,10920940922624901677063),(217,10847144907794660253702),(229,869295894964846752),(233,1072075721353374567144484126761),(235,77380661434360920729772225),(236,1585329197751697487),(237,10330397380201561718804),(242,10920940892388331929617),(244,140754603155640),(246,9187586565073077551230),(248,6936791021115222950025),(260,77380439974322053792039080),(263,4686022490507453145143),(265,9445602261634590834721),(266,12483674284),(281,138554573168781),(286,945897415875457571913424764975),(303,77380587498735597725753504),(304,14610330271413866733609),(305,152464114477142015958780054190553332850734),(313,277330607695589446404865884176),(332,1080969475564830864),(333,130857387475110),(340,262462330902642123870004674578),(357,12080382004),(367,1396149973305188390),(375,101167352037526),(379,2892073),(397,1153060608063275196),(399,208915598762076),(401,9298023808193998979227),(403,140754199961781),(404,1108009767241474203),(405,89464680079540369936924708),(416,37480611392548597437677612),(422,1153060609002692777),(423,106115557138606),(427,139104932602040),(430,139100905971886),(442,2555747037490433821949160325169156),(443,38085074311363111413989420),(446,7748766872050630666602952947908646),(447,9408879910273145995433),(455,50583374045237),(457,633901773822781284637100736528),(463,1724948482110242871),(464,80273342496835),(465,3911115110478942609412),(467,8762315419401186631634338022170656),(468,851279296895164548),(469,108311694327940),(470,109411205955716),(471,116008275722372),(472,124804368744580),(474,178125984538628),(486,1468220762757849127),(487,3763487110841554223108),(497,1035945575865442438),(498,23018602504),(500,129755728085129),(509,1513271053555212304),(510,15053020595190753755202),(512,112709740839044),(514,6247145585657121684028732622389254),(515,113809252466820),(517,1153061709118554343),(518,120406322233476),(519,572025877991792695),(520,106115154387079),(532,1148555360443424943),(534,58337607600934473249751172),(535,140204713058535),(538,1468229559052197894),(539,292768063861104657),(541,9335070422577039343748),(542,77380144857956366622785709),(564,9335137992517053178016),(565,77379554490089513927573649),(566,8892262985418631422092),(570,11601929388159614577215472257690730193321508208660),(589,981902380739747986),(591,67706561076259851942240309),(593,11474343244840013709350),(602,124259109470357),(609,1144046262788087982),(621,1002834798889863699688489320514),(622,176477455237175),(623,15385147558010829815834),(630,76775054650753706875863182),(631,117661972979867),(632,9224385468831423414426),(641,15089945617330784911409),(657,1148554259522642124),(671,1153061709319610556),(677,391859900852396085),(679,563003285574426677),(683,27112816739),(686,140754468642997),(693,1153027620096835617),(694,5192923331761462127942327007068310),(695,15168086149),(701,1148544912465641617),(702,9150409312211687325828),(704,999901933895573646),(705,2213857015965065461780),(708,140204444623032),(710,1148557009912176828),(717,1153060609002578108),(718,28320028710927873761723731219455199240286527176710),(719,38387896287281850008354886),(720,314474553079777614144354091056),(721,3456759802610970293228846919682433648594952196),(722,1387212592636117012),(727,1639371844329504812),(728,1639378441399271468),(739,1135039063399170220),(749,15053047628335000698926),(760,1144046262788341966),(761,1080995317645164718),(762,1144046262788145326),(763,1144045712428351662),(788,9076838540037124710535),(797,1927607717301207090),(811,74357424277868946182750376),(820,3800421139084684468265),(821,136349105856521),(828,7383671118877813380452132694917164),(829,7121280983148990349448),(836,1144052860663316666),(843,1040432131183337622),(845,1148557008704118973),(846,16980222097),(849,140754468700365),(864,140754603065566),(865,131401304367238),(872,1387177408666705956),(893,38385793128750224341598228),(894,1751936540138848260),(895,1769950938648330244),(896,990895282853150867),(897,93098061391701701283872772),(898,15384953880132746117139),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(902,15385147558008749203476),(903,23689691156),(904,77380661434359820815483054),(905,1873533183275270176),(906,11843318661460032880688),(907,1261122258162188320),(908,1751958533056086060),(909,19948751844240868136501252),(910,11806479210458210877493),(911,1139548159443656878),(914,3481873),(915,3547409),(916,1769972931565568044),(917,14352044320389790793794),(918,10805051408),(921,53331682918420),(923,3514649),(924,3547417),(925,1265544484197122068),(926,1274554979637575684),(927,3318043),(930,343036697214118310594413753208270053875732),(931,3252517),(934,3252519),(935,252559716987521837668862312452),(938,163283987038240),(939,12987016795678822506528),(940,3547433),(941,14794766178158820032578),(942,14942340130748496445506),(943,990898033511268492),(944,26643054691),(945,1819512527466643500),(946,1842030525603495980),(950,27381252195),(952,572017631654584375),(953,869298094524989585),(956,3547445),(957,1153045214564942032),(959,4686022490505305563183),(962,3547447),(963,37480611406061045989883941),(964,1148553161084747969),(966,13221642374),(968,16710983776),(969,945889562248446120852345315415),(975,3547457),(976,140204444229813),(977,27918000210),(978,3219781),(979,222656205463556),(981,3285319),(982,3318087),(983,1387155418501308469),(984,3252585),(985,176477455401030),(986,279808000370424893023302664236),(987,1878068121400131634),(988,3318097),(989,1265544484197007380),(990,80273342496875),(992,954843394345042004),(994,1720444884832018511),(995,4612100396326377136148),(996,436896997980028960),(998,1261037034869424133),(1000,828759099802157201),(1002,22952861783),(1004,864771401797632064),(1007,1134987379439861884),(1008,1143994578694602878),(1011,170427993727014),(1013,3579082717203525926944),(1014,1080944183911415920),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,3383655),(1022,3449191),(1023,1139547610426024105),(1026,1720444884026400823),(1030,4132561606656395673604),(1032,72845455256526777146785932),(1033,47834258997268),(1034,1040432681274671254),(1035,139100838912178),(1037,619039843447665090482226553015),(1038,3481969),(1039,51177427936563469212387987541813526534),(1041,238710573607583763),(1042,136354073264332),(1043,1040455772025577638),(1044,1040455772025577641),(1045,16175087821),(1046,33853944816841031409844268),(1047,9445872513899875238061),(1049,9224480046622218576019),(1050,1000293939306801604551871209504),(1051,1491011),(1054,3137877),(1055,13208364209916567248966),(1061,1265632997030903828),(1062,38385793119740276307787796),(1066,15503532165),(1071,732894054785826105828500078600),(1072,1080943079768596521),(1076,4612122914324513988628),(1077,77380624486822979638263982),(1078,140754468946125),(1079,9445872508950931800237),(1080,47830903455763),(1081,6789217068525546537093),(1082,139104395829441),(1083,628949711360424914528582926491),(1084,169878237888550),(1085,123706870472837),(1086,1148554810352263352),(1087,1148550409084174481),(1088,1148555360644874433),(1089,1139547611097432248),(1090,140204713058485),(1091,1153060609002791125),(1093,63477127484277152055733722106160381993),(1095,4685936901221664571439),(1100,130577196959156008970412070),(1101,14295687315),(1106,936862535100989575),(1109,74355727132370471042031752),(1115,2292174757820739162940200808988716),(1121,7674768869354546274440),(1122,1139540463332327612),(1128,17613609726801645310645872814238875652),(1133,16980394189),(1134,34156139369260885760835601),(1140,1010265462141191375150966652960),(1146,19647258416744840498020384),(1148,846777897163571333),(1150,32039670540121858879045636),(1151,15680241429891399680048),(1152,3394583752916426981384),(1153,8892253978219376681096),(1154,15384967400829514850324),(1155,1153027619828441233),(1156,1117023562760503398),(1157,9445872497403912134830),(1159,136349240836228),(1161,1153061709319946462),(1162,1153058410314866869),(1163,106115355779217),(1168,14647012054641986838534),(1176,1711436585125765173),(1183,517249969098023311461261407400700556984364),(1188,1010265461698437987236273733664),(1192,3579060199205523349552),(1194,13577312605488242360365),(1196,8191282202070238806160),(1198,1148557009912389852),(1199,1153061708984336588),(1200,115461566119435809720066113),(1207,1540287703248683087),(1208,1139548160517644476),(1209,2892057),(1210,154487894016032),(1211,563003285439946784),(1212,1107986675685302422),(1213,123709890871443),(1214,210015244755006),(1215,22951944277),(1216,114860497212369227316109380),(1217,47833453690900),(1218,1445703312832987143),(1219,945856537129287827),(1220,136903425523796),(1221,47833453690888),(1222,1387155418501259314),(1223,1387155418501275701),(1224,3383639),(1225,3383607),(1226,2547993),(1227,279253417023766548),(1228,382840056878374944),(1229,3416445),(1230,37782916796576829731733536),(1231,4612235516962065317968),(1232,4612235516962065317920),(1233,2398355982998929981472),(1234,2821383227236686710109153874412418757676048404),(1235,113260906021007),(1236,130857387319462),(1237,14227865684),(1238,1153060609606951132),(1239,1153046312130150569),(1240,2810137),(1241,9335174030110903140520),(1242,170432557203511),(1243,188574767497271),(1244,12618960102935346192404),(1245,22951944243),(1246,170428463505461),(1247,1153061709319864540),(1248,12544348973408069525524),(1249,3383679),(1250,846776246486589580),(1251,1148557009912430812),(1252,8707854093673433104436),(1253,15237582624166152822822),(1254,127005875380399),(1255,1157562001754161216),(1256,9445818439364641202336),(1257,12080283700),(1258,136902083248192),(1259,12885590080),(1260,1148557007965921468),(1261,38388006967750141697196080),(1262,4685968444012920029216),(1263,136350247157824),(1264,1153054008711544977),(1265,1715907196182986784),(1266,1157565308677881920),(1267,1153060609606770876),(1268,38387564029693198516740128),(1269,1148557009912299708),(1271,4686022494356415152160),(1272,38387896287281850679427104),(1273,1153061709118619863),(1274,141295700901952),(1275,311998672742776795077575876647),(1276,136904701239431),(1278,1148519072331612310),(1279,3416405),(1280,67706930011141326133264437),(1281,139104396001476),(1282,1824030971037630470),(1283,9187442420738211446838),(1284,1108012517094514854),(1285,3514721),(1286,2892097),(1287,11363433067675876753413),(1288,1148538315932745878),(1289,968375087236792470),(1290,1878030185027371028),(1291,140750441873469),(1292,1720563082667606103),(1293,292768063391170577),(1294,1927609368179343420),(1295,1153061709319864508),(1296,25703407701),(1297,3137857),(1298,1139511872942579848),(1299,2398355985748178935840),(1300,1445689568937787430),(1301,38385793097219529056239648),(1302,1112492474403037332),(1303,106115355779241),(1304,1387155418165714980),(1305,136905774579798),(1306,3481959),(1307,1153060609002799292),(1308,262470492037476332793191841836),(1309,1148550412171165868),(1310,103366442524819),(1311,959370087072440467),(1312,118210855846020),(1313,1121502422502916148),(1314,124259109470341),(1315,101167352062087),(1316,1153060609606779061),(1317,123314603042287727034376258),(1318,3416373),(1319,1153060609002676412),(1320,945861452287701431454964391988),(1321,1535760461839237140),(1322,117110270509203),(1323,4169401060404111065105),(1324,828762948495548566),(1326,3514709),(1327,140204713124024),(1328,1153058410314768553),(1329,4685909893919564873760),(1330,9335052421375286984858),(1331,188022327394355),(1332,137451571470517),(1333,1153060609002799278),(1334,1860056473481912423),(1335,959367338091946117),(1336,1148541612990840974),(1337,314474553079777614144353992736),(1338,1720563082667417662),(1339,227057674674238),(1340,139101174472878),(1341,14905541226988472623148),(1342,1445688469291941908),(1343,32038895686787773938122796),(1344,9076816018191838306482),(1345,6493974569610265034885),(1346,1148531716178313370),(1347,9482747966750613733440),(1348,38388006873149807692054560),(1349,2531625),(1350,77682782190773638266167432),(1351,2150158270771006118239079124811820),(1352,15168348324),(1353,9076816018191502762162),(1354,1387154318989631508),(1355,15385147574503235821645),(1356,3449175),(1357,76775866424604137023193254),(1358,210562315862086),(1359,1148557009912447198),(1360,436899747228983361),(1361,633901773749088904827305951415),(1362,8892267488468502978696),(1363,8781690611767021191318),(1364,124258572869796),(1365,1135039062660972740),(1366,76171182140342292813521032),(1367,8117414171976418877580),(1368,3449129),(1369,11806425149670160670752),(1370,1855551774141546588),(1371,235851754373152),(1372,1391682112235380839),(1373,4612235510914415558688),(1374,227052842532902),(1375,9298240001319292731525),(1376,1387141674270367780),(1377,563000536660975669),(1378,828762948898160788),(1379,1108018014988288207),(1380,1126021967399051474),(1381,16980336855),(1382,38385793128750224341467156),(1383,139103389196452),(1384,1396149973036736550),(1385,16980091054),(1386,106115490054320),(1387,38387564236863727164506116),(1388,4686022487209253781536),(1389,1148555360443678939),(1390,9224412492627606724791),(1391,13208422760010325221414),(1392,3449113),(1393,3121495),(1394,3514711),(1395,170979897262150),(1396,932333093527847048),(1397,27649114132),(1398,1148557009375174839),(1399,9335174030111373131952),(1400,2629913),(1401,21542207496),(1402,140754468700334),(1403,292766964349403144),(1404,38388006873149807557795872),(1405,1315111018065862660),(1406,619044376919488645341228990619),(1407,38388006895679902000398401),(1408,11437553318590417379366),(1409,21542207508),(1410,9335160511064878760114),(1411,106115154485269),(1412,3579082728200118468628),(1413,4612194975767178092576),(1414,990912327162527892),(1415,4686035995259021467708),(1416,122058743922830),(1417,633895122885977396866228543648),(1418,3579082717203660242976),(1419,210015244632115),(1420,193520556802113),(1421,14020088513050473570349),(1422,37783433354950489835978820),(1423,37783433354950489835978772),(1424,1153027619290587169),(1425,19647332235247982129446932),(1426,136903559659604),(1427,188022327517254),(1428,188572754477088),(1429,140204578291884),(1430,1148553160883421371),(1431,14020543417295574089788),(1432,136901480063126),(1433,1445724208050831420),(1434,37783433354935644281241632),(1435,11806208974137992675345),(1436,391858251249369126),(1437,391851654179627046),(1438,136901412159542),(1439,140750441873584),(1440,139654687866964),(1441,215427259534836733910695878676),(1442,828761849185075333),(1443,140754200355000),(1444,136900472635432),(1445,14020088513050473668653),(1446,792359005287501326795510612000),(1447,1585381974309830688),(1448,68310359903299754909147156),(1449,140750441906360),(1450,1787965337157812228),(1451,1783483730447679532),(1452,999894786331902102),(1453,138000991568022),(1455,1062973768954380456),(1456,1085498366040080493),(1457,153938137784337),(1458,1720444884832100455),(1459,14020088513049064480837),(1460,1441249191900200992),(1461,277331515939624790701357154348),(1462,3023129),(1463,1531305793096949828),(1464,846777347407683748),(1465,15975348768584749072392),(1466,1153054011597365424),(1467,140204444541135),(1468,990895284665188492),(1469,1711498158918287452),(1470,101167352160429),(1471,886458763938104537795170590758),(1472,15200680126069894455316),(1473,136904701427878),(1474,14610298737421724516418),(1475,139654687866976),(1476,136353804877921),(1477,12685058222),(1478,139103388934313),(1479,136348636086288),(1480,1711436584052219964),(1481,15385147560759206117436),(1482,34156213174255431157678112),(1483,279807093712985204193264795680),(1484,1157562001888608368),(1485,77380587498732848476881044),(1486,140202498285778),(1487,2531609),(1488,1121499673590669445),(1489,3481897),(1490,1387155418031472676),(1491,1153058410314866857),(1492,13614165527149926465544),(1493,227057674494007),(1494,139104060399804),(1495,1139548159443697837),(1496,9408956502806651158732),(1497,1121531559427874966),(1498,139103388934308),(1499,1116972981131706408),(1500,9445818463007026872488),(1501,1085494518957400239),(1502,279253416017133576),(1504,136901412257846),(1505,122060488753294),(1506,122056529330323),(1508,154487222845510),(1509,391859901523296276),(1510,136904230830164),(1511,3210102802481504731174),(1512,77077544414117043620905126),(1513,50583374045204),(1514,292766964349403156),(1515,1062973768954421416),(1516,4538335941879644028948),(1517,226505905635360),(1518,12953559214),(1519,123314344747336099095494722),(1520,209463475404832),(1521,27917549588),(1523,414377900465455124),(1524,414377898385080340),(1526,75264709109527612499574919),(1527,140750441873553),(1528,314470321470415540720478142508),(1529,9408956501706602660044),(1530,1261030437799755793),(1531,1153054008711512224),(1532,981897982156251301),(1533,1121523315909337272),(1534,1108012517093335079),(1535,1040432681274720431),(1536,14094443012725268275297),(1537,137451571470514),(1538,846777897163235461),(1539,9335043388884110278804),(1540,1153060609606951100),(1541,1035945576267300947),(1542,11363464594523139973161),(1543,1153061708850118883),(1544,1022420481855627428),(1545,1022418282630906004),(1546,1017921279804940452),(1547,9445818463005818855569),(1548,4868293345967529398097962876371080),(1549,999893686014886033),(1550,936845490254913671),(1551,9076874545743393079471),(1553,4685968426419525910560),(1554,1040432681274744982),(1555,1121528813467394217),(1556,111225861386506744800010288),(1557,1585320400450224145),(1558,72846082459336082153635976),(1559,8117414159882596286597),(1560,8855301943827497287845),(1561,1071978770998018193),(1562,1148550411634352305),(1563,1117019159009239081),(1564,135255904018630),(1565,9445881518900375175340),(1566,138004548583588),(1567,9445881518899099713708),(1568,2576145827664243249198766473297964),(1569,1116998822943662096),(1570,391859900516835369),(1571,29058400264),(1572,140204713058519),(1573,4686035998008135893024),(1574,170428463505427),(1575,1117010918041362486),(1576,1531277205727518788),(1577,122105677222655503727239217),(1578,8523395679381877997718),(1579,170429872848951),(1581,7674777876553801015436),(1582,140204712845505),(1583,31435871731117794966036518),(1585,136354408882380),(1587,7674638256168252801157),(1589,936845490254913669),(1590,7637744768020833730696),(1591,8043699247229109936261),(1592,6494033124651959435400),(1593,95119098388615),(1594,1107991623487627414),(1595,12987016787981436035104),(1596,3137817),(1597,12987070831176964505632),(1598,208924121587772),(1599,32038895677780574549164076),(1600,140203236188335),(1601,114859759342597481028755488),(1602,1711436584052031547),(1603,1148555359906676951),(1604,1117007068609527953),(1605,136353871487108),(1607,74960485212607560323203220),(1608,140750441906352),(1609,9408924951217557602464),(1610,277330608654923736974124138512),(1611,117110941868213),(1612,9408979023553701462238),(1613,1711436584052072507),(1614,227054990057510),(1615,106115020169352),(1616,20605184100368234123130393486312914948),(1617,25636626539),(1618,15973802199),(1620,11806488233050628382752),(1621,108312969494662),(1622,153934379614215),(1623,140199880671404),(1624,31433842382078812738453512),(1625,115465402853036562720612384),(1626,990909030104334517),(1627,132506252222648),(1628,1720444884026376251),(1629,981902929958592644),(1630,154485075099686),(1631,14905446628855839596585),(1632,309519165997544756919495245870),(1633,981902380337037398),(1634,1711471770773463132),(1635,1148553160883462366),(1636,9076798001594171441302),(1637,292768064666337300),(1638,47834460225544),(1639,139104865722574),(1640,1139540462862188716),(1641,9408947495606255362220),(1642,990879888884990013),(1643,1139543209829433489),(1644,3579078225700204052500),(1645,633901773749088904827306033340),(1646,9150670559477277343948),(1647,136355616866513),(1648,7674638256168252850309),(1650,9076883578782177681577),(1651,1139547611432755381),(1652,4686035998008135876640),(1653,138001058816150),(1654,228704928890960),(1656,37783433354935644885319712),(1657,1153061708514320560),(1659,1148536114828992693),(1660,1148557009912430780),(1661,19931594760),(1662,3837138962656239288328),(1664,1585335794821406752),(1665,132504104681649),(1666,154487893917728),(1667,436893146467696648),(1668,869298094524932251),(1669,9297978721614351212598),(1670,869295895300309140),(1671,72845455265533976401526924),(1672,1080983771162443888),(1673,2398355985748178911264),(1674,986391683225780364),(1675,74357461319984127709347974),(1676,572010483352526896),(1677,31132238211059700178690080),(1678,140204377514209),(1679,210015244755054),(1680,8892267488468502978700),(1681,9445881521099734130863),(1682,6493974569610130817159),(1683,1144046262788169902),(1684,8892371075658784489622),(1685,11437445232199360462895),(1686,1396172513025081351),(1687,421967749342159459622661963987299036446724),(1688,886471457437845056170932953120),(1689,1441187618913361937),(1690,56494725384528361937416607972364173316),(1691,9076626847213796319401),(1692,13208945174268498165798),(1693,1148554810150936802),(1694,14020088513050138124341),(1695,981902380739747991),(1696,1035950524204638342),(1697,1153061709319880887),(1699,13154680941),(1700,1153054009718317232),(1701,22952239191),(1702,436899747228958752),(1703,139100570427539),(1704,788217906056052881),(1705,139102516609205),(1706,279807698175895011507852148768),(1708,16577495204),(1709,990912328840544404),(1710,132506319233197),(1711,626464157034160845534719443077),(1712,1139547611097522360),(1713,15839584420),(1714,18858303573),(1715,15839584452),(1716,15503040581),(1717,15385624957713340080188),(1718,6457112614906776092808),(1719,959367887847833733),(1720,1121523314097315975),(1721,1139547611433148600),(1722,153934379515911),(1723,140204713124062),(1724,140204712829121),(1725,136905171460193),(1726,1720444884227874895),(1727,1153054009650970799),(1728,101167217918085),(1729,869298094659272849),(1730,136902083264576),(1731,1035925232349929606),(1732,11806425167262682431505),(1733,563003285842878496),(1734,1126035162276708530),(1735,1387141674270367764),(1736,1153060609606779073),(1737,153938137980948),(1738,188574767521847),(1739,1148557009711145135),(1741,9445818463005751771311),(1742,1017921280006226052),(1743,136354543149262),(1744,16174915748),(1745,120960574963860),(1747,1139547610426384568),(1748,140203236540623),(1749,1013423727357198486),(1750,136354543165644),(1751,1153061708313141455),(1752,1153061708514468047),(1753,15503753380),(1754,950367285595668612),(1755,77380587633869977376202933),(1756,140204712886465),(1757,140754603065569),(1758,140754603090127),(1759,7674714826158011170952),(1760,1153061709319823535),(1761,139102516822164),(1762,119860593467557),(1763,8523224525001905701000),(1764,9298240001318218866852),(1765,15975389310328519335968),(1766,968374537145335958),(1767,36875853429412795251048468),(1768,9187347846801680384148),(1769,140204713058524),(1770,37781330218940160975192096),(1771,1720444885033033783),(1772,11806425167262682431535),(1773,9445746397716005126337),(1774,628947897750357090497287733383),(1775,9076798001593970114695),(1776,139104396001444),(1777,8744680027829260558468),(1778,1148555359906676919),(1779,1062973769558466741),(1781,98967322140813),(1782,193521630584849),(1783,1153060607593439420),(1784,77380144862470411208065184),(1785,7674777876553801015432),(1786,9445881507354093682848),(1787,140204377366732),(1788,1878034033519509524),(1789,1396185707835744309),(1790,1135039063399170237),(1791,1126036811544150194),(1792,391859900986613798),(1793,1148518522240155798),(1794,100617462030484),(1796,1012738319093439253098075930628),(1797,153937332576288),(1798,1540401502701936678),(1799,981901280825409620),(1800,1148550408278778001),(1801,1144046262788145329),(1802,1148554809681133743),(1803,9445872508951670259881),(1804,1040432681274720422),(1805,1148548762367180998),(1808,4686036004055785635872),(1809,4686036004055785578528),(1810,887308094182588581),(1811,9335174030110164943016),(1812,127006882062505),(1813,4686036005155297263648),(1814,4686036005155297206304),(1815,959366236768223379),(1816,123709689569415),(1817,227054990114871),(1818,508960088569397265),(1819,1017926228882333860),(1820,1139531664286138537),(1821,47834460323860),(1822,131957436235919),(1823,14094852773211485511735),(1824,28790415445),(1825,950360688592978068),(1826,140204444623079),(1827,563003285574426656),(1828,121501874036756),(1831,139103388999853),(1832,9408965501757622247602),(1833,77078097870495646521802902),(1834,68310360011387797246804053),(1835,136901278040116),(1836,1720444885033427047),(1838,990909030104359060),(1840,163281168121894),(1841,828759099801927813),(1842,1148554810687496376),(1843,1148554810352263394),(1845,1148557009979580604),(1847,140754199961769),(1849,170427993604115),(1850,15385147574503101579341),(1852,23690141781),(1854,9445818456959444689056),(1855,869295344739205270),(1856,14020088513049064382509),(1857,210015244632155),(1858,1013429776952729733),(1859,77077507516117049700319382),(1860,1022438075987951764),(1861,193520556679200),(1862,9482747966750479745108),(1863,1139547611097129129),(1864,12876304794493026664514),(1865,2515281262251981731508037960171586),(1866,262463237744553761983627837444),(1868,25692072022796618007199776),(1869,1085498366040055973),(1873,136905774579814),(1874,1008926177124515936),(1875,262470492037476332790507159556),(1876,1000352269719158943043713048608),(1877,124833028351989302738477094),(1878,130881457479341632779640870),(1879,828759099802173573),(1880,391859901187940405),(1881,1153051809688166560),(1882,129755526832261),(1883,1121496924073304214),(1884,8117526774614708363397),(1885,124807187751066),(1887,1139548160853287093),(1888,130857387352233),(1889,1108016365720846471),(1891,9076838537839242788999),(1892,14093884498193834369086),(1893,10920940892388331913233),(1895,1148555360645005505),(1896,115461750888668854173556846),(1897,136904700387367),(1898,139104395993269),(1900,1711436585125814331),(1901,342311506039324676),(1902,819750800968704151),(1903,74357424237336549335089320),(1905,120960574963733),(1906,14093884496544365289527),(1907,1153060609606779054),(1909,572004986130014263),(1910,102815075844238),(1911,1441205211435089968),(1912,990895282853200005),(1914,9076838540037124972679),(1915,563003285440045109),(1916,15089914069593136472110),(1917,1319612968828518444),(1919,1711436585126027349),(1920,1153061709118447799),(1923,96716463884617087231197205),(1925,10920940892388331790341),(1926,11363487112520941248532),(1928,210015244230715),(1931,119688268305299409180672066),(1932,139104395755684),(1934,1711436585126035507),(1937,1153061709118423223),(1940,111225344855152482161532969),(1941,981897982156111924),(1942,14905446628856175190060),(1944,1135026966690889852),(1946,58488323989294119146948471849461481476),(1947,132504305901737),(1949,15680241429891399876656),(1950,25569189973),(1952,819754093932625941),(1953,37782916751536984160641044),(1954,7231862348606625349765),(1955,14020088505352482988085),(1956,114859316620739711664037924),(1957,4612122914325990211604),(1958,14905446628856040955950),(1959,1008905279020638229),(1960,1878099459092267090),(1961,3023169),(1966,6494042131851214160008),(1967,153933775511559),(1968,132503634845865),(1969,11678351515),(1970,9335043388883304874129),(1971,37480611406062145702838309),(1972,864770299802419233),(1975,9445881516149381136559),(1976,1148540514217754688),(1977,1860043276791988303),(1978,1585329197751476241),(1979,9445872513898734067886),(1980,1067465824917815432),(1981,1148541065248735328),(1985,111225344837137533896097839),(1986,10847144917140509089798),(1989,20871569493),(1990,38388006967742993730805780),(1992,139105066664108),(1993,1008906931979452512),(1994,1842018981268070406),(1995,1040432680335081607),(1996,11363685274753373192237),(1998,1585329197751697425),(1999,1148557009911980201),(2000,139105067212996),(2001,1153060609002799300),(2003,9445818439364976787616),(2005,136351724003460),(2006,101717107875892),(2007,15100969012),(2008,628947897750357090495676924070),(2009,828761848916811924),(2010,76171181955672715442585733),(2011,1135039058835308677),(2012,13023910283276955811888),(2013,436899747228983328),(2014,32947139582506186584784942),(2015,436899747228958785),(2016,563003285574426689),(2017,4612172455021604511797),(2018,1040432681274646678),(2019,1139547607875903657),(2020,9076883578784056729766),(2021,1135007721545826428),(2022,1121476580557750368),(2023,563003285574426644),(2024,1117016417277452433),(2025,8855513642150262997146),(2026,12655038453846815596582),(2028,3800421137435417001991),(2029,20736901140),(2032,8892159402078049992839),(2034,391859900986613813),(2035,572004987136647223),(2037,136349106315297),(2038,74961075454363176883257360),(2039,9372026984762164437169),(2041,4169428084752130891808),(2042,1135006621899997308),(2043,9482747976646218530880),(2044,122056529305742),(2045,9482761497897508184233),(2046,6789217063576334811268),(2047,436896998315532308),(2050,2292174757820739180962846192345094),(2051,631424986976148929156377477270),(2052,1842068461975978028),(2054,15839076485),(2057,136349844816004),(2059,519972560624353408205520308518363897192492),(2062,2535563671855448907461402672087084),(2065,9445854485204156858464),(2066,136902083346496),(2067,609138438938087789090121900082),(2070,27716673618),(2071,1153061709319946447),(2073,136900472733736),(2074,10330987408381622779945),(2076,345768261881412394421881739602163487359031),(2078,1261061224729313297),(2080,508960086958440465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d6134815f08e9 0x26944f6c4d31355 0x124441249a58006 0xf4c34089fb95ba) (w 0x198c0c88585042a 0x157c548822f11b6 0x85252dc5590776 0x19f46408da913f6)) (q (w 0x296c2e4847512d6 0x157c11785b312c6 0x156446d83bb1522 0xc492890d12ae) (w 0x133c4a1447591aa 0xc492847513f7 0x2d2444f4475934a 0xc4e9800308ea))) (q (q (w 0x1b7c1818b4688eb 0x150a4d2c8c711be 0x2c5c1604b5d9f72 0x1fbc3f187791386) (w 0x3cc0358058962f 0x26925dfc1c707b6 0x2f1e23a800309a6 0x337234dc69b13b1)) (q (w 0x2f5c31288870782 0x258c2ac85b30abe 0x130a312c003124a 0x114c1fa80af049e) (w 0xac0188b170a86 0x2a4421d85c902fe 0x156445d83bb14b6 0x218c443c16b12d6)))) (q (q (q (w 0xc49281d72082 0x18942fc8663113e 0x145c1ac839283af 0x24940eb815902ba) (w 0x221c49241d78006 0x410443186cd0006 0x75c3718963113e 0x2f1c23a88ed11aa)) (q (w 0x10ec01a8c2e83af 0x156428b83bb1522 0x18960ac83590727 0x23b4001892503ae) (w 0x242a0ebcbc708ea 0x249223ac39b04f6 0x242e0018887899e 0x2f1c0eb8a5b9286))) (q (q (w 0x19f441789be83af 0x4a448b80b2905f 0x14f40a684530222 0x143442b8e0f012a) (w 0xc27985170a32 0x2c5e21c83ce937f 0x29ec1c18c530709 0x1ec0728142978f)) (q (w 0x51c74280ae97cb 0x2540aa41478226 0x2a42610c52517d7 0x136c7a64c2f8ab2) (w 0x150474582bf0ba6 0x1fbc4dd8a191afa 0x29344c889c3205a 0x40c398872f0e72))))) (q (q (q (q (w 0x57c52f89231252 0x246c46f8e8f060a 0xc479891f124a 0x26444e187928ba7) (w 0x25ac0af81030e5e 0x1a9c33e8e6f11da 0xc6e0de86630636 0x37dc3628b9d17e5)) (q (w 0x16ee2e285bb0dee 0x34a437b87d517a1 0x193c3268b5b0b76 0x1aa433182f90562) (w 0x264418d81bd16b6 0x23b40af81030e5e 0x1e4e53a896a8b77 0x12f42fc848b074d))) (q (q (w 0x29d6476896b0dee 0x117443180751abd 0x10bc4b180e50a86 0x40c39c87ef1f56) (w 0x26442dd8a7502be 0x57c081872f0e72 0x145c18d84d311da 0xc6e0eb85d30ad2)) (q (w 0x10be28485131049 0x57c15f86391025 0x358a2ddce6f11da 0xb0c0bf85bb0d3e) (w 0xc6e0eb831b065a 0x1cdc2698d9311d9 0x75c2e9831b0eee 0xc6c26989428637)))) (q (q (q (w 0xc4e981d70ba6 0x16ee28b8e168637 0xc6c46a80031679 0x174e36e8e6e8637) (w 0x231a34fc003110e 0xc6c34f88d509a2 0x3aba18dc1d70006 0xbc47d582b1145e)) (q (w 0x6f433183011cfe 0x2d1a36ecfc70d3f 0x2f4618688138dbe 0x75c18d86dd11aa) (w 0xc6e1328a7a83af 0xa6a36ec1951489 0x18c435785c90faa 0x2fce4e18991205a))) (q (q (w 0x51e03d8169028d 0x314e1c1831b070d 0x196c36585271225 0x314c0ff8f4c8d97) (w 0x2f1e3838913978e 0xafa629c1bd17e5 0x193470c4c598542 0x28641e385c90b1e)) (q (w 0x198c4c889c30982 0x3196246874e98c3 0x130464e809d1431 0x1c0606f8700813b) (w 0x9dc2ac8fb11705 0x7dc148865503ee 0x2f9438087f7037e 0xafc160832d02fe)))))) (q (q (q (q (q (w 0x250c42d8a4d0a2e 0xa7c6fd8d930efa 0x564082805b0d5a 0xdc46324c698206) (w 0x26447198c9d097a 0x25aa632c2db106e 0x1b2c4944c8d8d96 0x13460018c8d09a2)) (q (w 0x246c4a3851712b9 0x1b2e0018d931286 0x14b475285a50b19 0x251c3638d77205e) (w 0xb0c10c83868b4b 0x1354443495d866a 0x3234634891a991b 0x40c0ad8d930006))) (q (q (w 0x13443654c6983ae 0x40c346cb98d2 0x2d5c3a3874d0366 0x255c4a1815f12ba) (w 0x1cc452681d10ad2 0xda41b287370f3a 0x134414f82e3137a 0x1b2c39789931bf6)) (q (w 0x1eac3ee418783ae 0x122c0218505086a 0x13042a08e8b0a86 0x19542d2815f097a) (w 0xb8c6fd84d1030e 0x29344c989910fde 0x1b2c398872f0e72 0xa7c2b480030d16)))) (q (q (q (w 0x270c04e418783ae 0x61c4eb409d9322 0xc345a341878006 0xc37288870367) (w 0x16967b1815289a3 0x10fe220843f04a2 0x9bc2c987b10ed5 0x182416182370436)) (q (w 0x5fc2e485f50c1a 0x7dc14d876f1032 0x2eb41ed85a7013a 0x1b8c4b1843f002a) (w 0x2d412f807f08a6 0x6fc639808d015a 0x2f94380828d121e 0x57443183590a2e))) (q (q (w 0x414081805b02b2 0x1ab41bc81d10ad2 0x13444a18003124a 0x86c04e872e8437) (w 0x86c6bc896a8437 0xc0c38bd1124a 0x61e00189d303ae 0x1eb42a184350981)) (q (w 0x26f41718f2d034e 0x264c4c887ef1e1a 0x1cc43978739149a 0x242c4a1815f1b26) (w 0x15a44ab889f11da 0xc5e6421b853e 0x24a4363820884bf 0x1cbc4c98dfb09a6))))) (q (q (q (q (w 0x86c6d3825f1b26 0x61c0eb82db061e 0x82600189d70006 0xdbc25e848d0b39) (w 0xb8c0d382db106e 0x40bc217421b853e 0x27d44b5865b0d36 0x264c4c889bd0436)) (q (w 0x1a2c398872f149a 0xc492895706f2 0x97c312810284bf 0x61c0018925113e) (w 0x86a12fc20903ae 0x3fbc5c1421b9946 0xa7c17181a10736 0x2b944248a1884df))) (q (q (w 0x172413787830f0a 0x215c1ac8cd71af6 0x40c032815909a6 0x1ab436f8003020a) (w 0x270c10d8e3284df 0x1cbc52689931322 0x383a10dc26f0e62 0x1a6c28c850d205e)) (q (w 0x1b7c32a84d31252 0xc5a489ed0436 0x82412f81d7030e 0x75e76984c0830f) (w 0x61e001818713a5 0x82619a82651099 0x1a10dc0751be5 0x1e5ab87070e9a)))) (q (q (q (w 0x20a212fc5171dcd 0x9be32286471cba 0xf0400a80170755 0x70c535442f878a) (w 0x3f402f8bc6886b 0x258221fc0d101aa 0x1d7426d8ae5108e 0x3a2c2a1891308aa)) (q (w 0x57c3ca87e30a82 0x2434476896318a6 0x296c2dd88d512ae 0x136e1de83aa89a3) (w 0x33ac25b83bd1f55 0x31840e1825f0c8e 0x10fc083425f8a2e 0x97c2cec7950e5e))) (q (q (w 0x23b44b1889f02be 0x33c46a8957121a 0x17844d48bfe84bf 0x235428b843514d6) (w 0x61c268831504be 0x97e001892514b6 0x1bda21ac05505dd 0x249412f86ad099e)) (q (w 0x2ffc38f44d18006 0x1b844a145bb8c9e 0x1aa2268c25f09a2 0x161c312cad30c26) (w 0x1a6e323864b1f92 0xf9c67286250535 0x145c34d84b704de 0x33c46a8663037a))))))) (q (q (q (q (q (q (w 0x249435685390dee 0x17c1e7426f8006 0x286439c8439020e 0x26444e18a750982) (w 0x23b40af85390d5a 0x1f6c1fd817a8537 0x150c02f86fd0f7e 0x1f8c0838b630a82)) (q (w 0xc345829b0e5e 0x1ab429c86f70bf2 0x227c476815f121a 0x9bc06880d50ad2) (w 0x5ee0c3825f09a2 0x5e212fc1750731 0x120c6d1417986b2 0x59c1c9426f897a))) (q (q (w 0x249428b826e8537 0x2492137c9910006 0xd6434f80030536 0x2c5a0bdc17b11aa) (w 0x41c2608a1900be 0x5ee0bd88ba8537 0x145c33f84911591 0x2b944248e3e8727)) (q (w 0xf3e6fd87830f0a 0xfee0bd88bb11da 0x327463280430981 0x21243c944399322) (w 0x1ab44de89b70f0a 0x41c5f28fea89a3 0x1d3c01e803f121e 0x243c01e8ad68c4b)))) (q (q (q (w 0x212435784b70066 0x2ce43c286310906 0x50c31282e31676 0x13441b881670e02) (w 0xb6c41b84390e5e 0x7442678943053e 0x145c1ac89630ad2 0x97a268c003124a)) (q (w 0x3d9212fc3590dca 0x59c431839504f6 0x97c4a1835916c6 0x1cbc00189250a2e) (w 0x1344188889f04de 0x5ec1fd82db019e 0x5ee0c380d101aa 0x5ec37181791249))) (q (q (w 0x5e645d83fb0006 0x22ac42b417b89a6 0x1f8c0838f7500b6 0x246c5f9815f0e5e) (w 0xc142e981bd1d1a 0x5ec46388df1cde 0x2f4432a80030d16 0x3c1c0f3425f82f2)) (q (w 0x1cd439b8ba30f3a 0xc4f6426f820e 0x9a413743fb82f2 0x1ce43ce83a7087e) (w 0x3540af829b0e6e 0xe944e18ca301a2 0x264425e848b0982 0xe96001898884df))))) (q (q (q (q (w 0xa6c50c85fd1a09 0x57c06880d504de 0x57c2ce89c31322 0x247c4798569074a) (w 0x9be00189231122 0x15b214dc0031355 0x70c17382e915a6 0x35844e18bf31802)) (q (w 0x2d321d2c1790db6 0x29ac55185e1065a 0x150c2a0845309e6 0x57c1d287950fc6) (w 0x269413786db0536 0x1954001817b118e 0x97e12f818702f2 0x5c41ac86df08e9))) (q (q (w 0x2c4c76e8b8284df 0x383c1e9839b137e 0x5c413785190a1a 0x1cbc3f18b6310ae) (w 0x1b7c1ac8891013a 0xfec1e788df17a2 0x5ec12f82db02f2 0x279c70741798006)) (q (w 0x5e400189d282f7 0xe0c1b38cbe82f3 0x45c00b425f870e 0xa6e5768a4e84df) (w 0x3b8a1d2c17912d5 0x136c25b43a78a2e 0x27f4177864f038e 0x50a1fdc51714aa)))) (q (q (q (w 0x2047018ad3028a 0xf6c1d688250bd6 0x12444148da90b0e 0x370c327864b0926) (w 0x51628b865b037a 0x3eac1de85bb096d 0xc5428b867d07f6 0x61c6bc80cf028a)) (q (w 0x171410a4145874a 0x2b4c4b883fb9806 0x409c6d485eb104a 0x193c241864b0922) (w 0x33c32d867d1b86 0xe940a288d5053e 0x119c2284145830e 0x24920c3c09507a6))) (q (q (w 0x134c0a2c003028a 0x10fe29a8a9e874b 0x16340bd44758bd2 0x19f46e0847515a6) (w 0xc1d289290d8e 0x3caa0a2c14502f2 0x51445d417b8a26 0x14b42df8f2a874b)) (q (w 0x1a2c4e4882f187e 0x14240bd44b7917e 0x196c23a8dc1096e 0x22b41d288bf0d8e) (w 0x5e60018179028a 0xce019802d015d 0x12f20bdc48b0979 0x5947b243a5891a)))))) (q (q (q (q (q (w 0x12de04680ae88eb 0xb0a268c7650bb5 0x363a26dc1e71516 0x40a2b6c103173e) (w 0x26444dc459d8e76 0x40c398872f149a 0x190432782f08b77 0x174e03a81fa8b8b)) (q (w 0x42221fc5e3087d 0x145c6c845db8f76 0x189664e8aea8bfb 0x2f3c17186350945) (w 0x35ea251cc5f0c72 0x366c10a469b8bd6 0x19143408b8d1ec2 0x6a4251469f8b66))) (q (q (w 0x1b962f78dae8d97 0x17b40e283df0b1d 0x389c3228de6838b 0x16cc4d68883146e) (w 0x163e64e872e87bf 0xe122f6c05102a9 0xef475c46fd84aa 0x1bf61b686fc877b)) (q (w 0x1cee5b286312059 0x272a3a6c1c71c31 0x994796476b8352 0x14123c9c3870706) (w 0x18c3e645059d22 0x19441638da28f57 0x1eb62e58e82858f 0x1eee06a80d10e11)))) (q (q (q (w 0x327a3e6c4671be5 0xeec1fa47db80ea 0x1cee4e1873a8fbb 0x20a62a08e8b0a09) (w 0x18fc01481eb05f1 0x3b8c160482f8c9a 0x154a426c29d0c9e 0x12445ce488382da)) (q (w 0x3cb46968706910f 0x21c606888709217 0x10124b0c3cb0981 0x9ac76544058542) (w 0x26a61468772934b 0x368a4d5c05301f5 0x1b8c47649b781ce 0x1c643b349b98db6))) (q (q (w 0xf2c4c5476784e2 0x36546a549bf80be 0x139c28d420f841e 0x50c09c84210a9a) (w 0x10f410a451b816e 0x1a0c3428bbb0b0a 0x177461a840b0c8a 0x1334497443d8dae)) (q (w 0x30e24e4c9570a9b 0xc0c17949e78bbe 0x27d654a84a493db 0x34f2468c1a311a1) (w 0x10742d74a4f8b4e 0x296e145821494ab 0x161c2c280570391 0x18f43218c0294eb))))) (q (q (q (q (w 0xd0e1a18d029517 0xbe254acf530c19 0xc457405780ae 0x147479148ad915a) (w 0x330c0018e0e953f 0x2b262e886b49547 0x35c08480210951 0x1f944ff87ef0e72)) (q (w 0x221e28588868043 0x386a56bc3bb0acd 0x40a1eec5e907ba 0x128a575c107003a) (w 0x1c22589c1b10796 0x264c5708c4d15d6 0x150a58bc7950f32 0x1cbc3f181070146))) (q (q (w 0x137626e83851c66 0x2d3623f828b016d 0x1aac354867d0ded 0x2e7e32a8c38971b) (w 0x46634083470231 0xd1e33083d313cd 0x29125e3c33b1819 0x32525e6c19d1826)) (q (w 0x231a5f9c25904b6 0x16c2600c8c90006 0x2742601c765101e 0x82c40a49d18dd2) (w 0x19dc33a8cc0902b 0x303619b83808cef 0x2ab261ac15b166d 0x293c2b3402d805a)))) (q (q (q (w 0xb0c15f817f0c66 0x16cc6b14a4f866e 0x314e33e8e6a9873 0x1974224844f1ca5) (w 0x1ba43374c5f82aa 0x319607b8dcc98c3 0x3302634c36f1971 0xf342bb4c7386e2)) (q (w 0x134c3e043cd8af2 0x57c1348cb08aef 0x328e2428f4a992b 0xe1a653c0f71c05) (w 0x2fd2658c26d02b6 0x5bc6fa4bf582b6 0x33543484cd78db2 0x306a66ac5a70466))) (q (q (w 0x13e43494cdd81ee 0x339619c8f2c99c7 0x243a675c29f1ba9 0x35c3834cef899a) (w 0x9342fa4cf581a6 0x1daa67fc58b0b0a 0x28d444c476b8b22 0x2f7244cc7810f0a)) (q (w 0x17e45554d2d8126 0x4e26a2c3ab0762 0x134c4874d4b80fa 0x355c5518d449aaf) (w 0x101c200840d19de 0x32d62798cb4881b 0x345a6a2c2ab1ca1 0x89460a4d5f8caa)))))))) (q (q (q (q (q (q (q (w 0xbf40dd81f2982b 0x358e23983f483e7 0x108c0cf802b07e9 0x35f6555855f045e) (w 0x34446c8c0110819 0x11bc71880171b33 0x369603584b69b37 0x3d220b0c161166d)) (q (w 0x25b259bca4d1336 0xb4a6d3c00309fa 0x25aa34cc6490d32 0x33ec0f34dc389a6) (w 0x894117886a99f7 0x370c494486b8416 0x37560d487e69b87 0x1f92636c17118d9))) (q (q (w 0xc0c6304de7966e 0x16d42af4de98cb2 0xcae134832a9be7 0x264441d817d0d1d) (w 0x8520bec76f0ef2 0x345a6fac2f30562 0x142c00846298c52 0x15644134dfb8a2a)) (q (w 0x46e343811a9c0f 0x2a70bc33311a1 0x18c02f8e1b874a 0x1da47af82709c3b) (w 0x8ec3b187290e0e 0x50a70fc3870706 0x37f2191c13b0646 0x3a8c0f6435386a6)))) (q (q (q (w 0x95477741ed8ab2 0x2dd62de8b7484ab 0xf4665d83d10021 0x32ee4ee86071845) (w 0x264464e8bfd0981 0x127426688ac97fb 0x226470648ad917a 0x38360d485911faa)) (q (w 0x2a9a456c8ad13a5 0x131626288150986 0x1ff63c287fd16fd 0x15842b184270059) (w 0x1b4c0f4402d832a 0x117468241e99176 0x206240ac15d16c6 0x2f5c2d3860b17fa))) (q (q (w 0x17ac5ee839b04a6 0x1ab40f685590b92 0x15a40b386d30ca6 0x194c60780be954f) (w 0x303e5ee839a96ff 0x290c1868aa7115d 0x20c2553c8bb03d2 0x1a4a682c83b1d5a)) (q (w 0x2f7411b86950cee 0x8a45eb4677865a 0x1afc61f86451c63 0xe6c12485f30a6a) (w 0x22a42e48d050cee 0x13f40b385f90ca6 0x6a436989d3115a 0x2a9c45986cb0792))))) (q (q (q (q (w 0x7a4521830d1112 0x34d22f9c8af1176 0xa9c06b86778f86 0x2ce45e98c9d0826) (w 0x1b0434185351e56 0x6a41e485f30d7a 0x2a9c45986cb1626 0x13f432988b51152)) (q (w 0x274c4578485115a 0x7a4521830d1112 0x4fa2f9c8bb0da6 0x8542e381110856) (w 0xe6c5eb82330452 0x2dfc2ac85eb17ba 0x59c2f985911166 0x222436988ad0d16))) (q (q (w 0x17e445d81e9061a 0x163c5b142cb8596 0x17ce23f884f0b1f 0x1af414985e5181d) (w 0x32743978b63109e 0x6a445886530da6 0x22e47d78e451166 0x222452188af0596)) (q (w 0x22a645d81e9061a 0x3cac2f28b751655 0x1a0c6818cf30c56 0x1cbc81a48b58d0a) (w 0x22d44548c9d02e2 0x391445981a90be6 0xb2c45c8faf1162 0x7a41868a431112)))) (q (q (q (w 0x7a645d86d3115e 0x7a2165c5330f11 0x26820f4c8bb099a 0x9ac0f245f397b2) (w 0x2b944238a5083cb 0x31fa3c4c8ad0ce6 0x210a444c36f06e2 0x1ff635888490ffa)) (q (w 0x54a1cfc39f12f9 0x9f45ee48a98226 0x22ce59f81670732 0x59c45ac6e917ed) (w 0x1a4c19689e09487 0x57441c884f14a3 0x22bc2428d4d1c82 0x1ba44e984cd09fa))) (q (q (w 0x22b40f488bf0ce6 0x1e244bf484f9176 0x22ec4e984cd115e 0x213c45c81e9117e) (w 0x1e2679e868e83d3 0x395a427ca211cb1 0x21da0f4c8bb03d2 0x11c46a444ef89de)) (q (w 0x22e62da8d6690ef 0x131a45fc70f0a89 0x542510c0f70cca 0x54a553c0f702ce) (w 0x1b125bac3951a5a 0xdac4444bd79fa6 0x13760af84dc9113 0x28e25ecc5b71acd)))))) (q (q (q (q (q (w 0x28346584bf792de 0x941d14a0d9f3a 0x1b3432e902e99e7 0x1564126858a9a5b) (w 0x17c42fa866107ae 0x26d64da8ee48be3 0x38ce1dc80810861 0x178c297865d1931)) (q (w 0x33760b28cdc9933 0x368a633c06f18cd 0x1f7271fc49301be 0x296a725c06d07aa) (w 0x296e03d8ce11a42 0x2de2726c08d0165 0x2de613d891717ba 0x3792728c6830d7d))) (q (q (w 0xdac1c24a3b9476 0x396e4e18d1e9ca7 0x11cc6d24e5d8ede 0x59477689169cbf) (w 0xbe44d3814c9cd3 0x3bd2735c2b10222 0x2a4a736c66307b6 0xba43854a938932)) (q (w 0x5a385c2ab05a6 0x158421385c7158e 0xd2c1648e718ac6 0x1564331881b184a) (w 0x125c2498647041a 0x5a73bc499018e 0x161c22384c31056 0x19445958687104e)))) (q (q (q (w 0x198c2ac82ab1cee 0x39c273dc20d0422 0x1c2c05e8c25059a 0x1a0419286871cf6) (w 0x83473b86510652 0xb3615585590cc6 0x158411880dd05ad 0x15640e182150332)) (q (w 0xbe2385c2cd0556 0x198c38582ab017a 0x158411882d68e17 0x3b434b4e718332) (w 0xb343858e71042a 0x39b2166c2ab0ab2 0xc3f8470b8ab2 0x39de166870b0f82))) (q (q (w 0x15bc166874d0fbd 0x1d362ac82ab05f6 0x39de2ac856f1ced 0x71c73dc56f0759) (w 0x156433185870b0a 0x39b46554e7f859a 0x100c2e38aab0ac2 0x198c59586510936)) (q (w 0x39dc16682ab0ab2 0xeaa73bce7f0bba 0x39c42b180371cda 0xb3415585590332) (w 0x184c193890e9ce3 0xeac67f8e858abe 0x198c38583ad080e 0x39dc73f82cd0ab2))))) (q (q (q (q (w 0x1c2e2ac856f1ce2 0x1a5c41380551cf5 0xaac2ac870b0386 0x29141d5470b859a) (w 0xeb40ce8e778ac6 0x15642c38585038e 0x39ee331870b059a 0x6743f6c40d0fd9)) (q (w 0x15417c4e779cee 0x156473b81c7104e 0x198c38582cd0556 0x15bc1dd8e84904f) (w 0x1c2c73d88271cda 0x3bd2385c2cd0ab2 0x171a413c66307c2 0x1584008834b0bbe))) (q (q (w 0xdc65583c305ae 0x33ba1a5c5590756 0x2a041a58563033a 0x16140e18e71042a) (w 0xb3415586630b16 0xf5c2ac870b104e 0x125458242cd8e16 0xf0e5798ab28697)) (q (w 0x53e089851f029d 0x1c2e34484090be9 0xdda413c5130d51 0x38da540c25b04ca) (w 0x38c3f64af38332 0xc4494b0581ba 0x10bc2af4e379122 0x249400189349ce3)))) (q (q (q (w 0x39c46f18db29cf7 0x359a217c559085e 0x12c1ed83b71ef2 0x1a22025c5590caa) (w 0xc526f1c4c30422 0x39c617c82ef0556 0x3ef25ecc3bb17b1 0x100c29b43198632)) (q (w 0x32b45aa4e7f87fe 0xb4c157840c9d0b 0x220a748c2d9033a 0x3e1417148838902) (w 0xc0469b4e9785c2 0xe0410e86909a6f 0x90c68f421d8672 0x294c253438192fa))) (q (q (w 0x121457382e494a7 0x3a76088815295cf 0x36f274fcb79016d 0x1b643724ea18dae) (w 0x3a962938f7a8dcb 0x30820f6c56903d9 0x3a45e64c2182da 0x2a7e3418a9e979b)) (q (w 0x284a4f6c65913d9 0x1b8c2cd4a1381ee 0x10f632f843c8b37 0x300a62fc53518bd) (w 0x165c18c4c038b2e 0x13462cc84d08633 0x2de260dc1651835 0x99c21b4b7982e2))))))) (q (q (q (q (q (q (w 0x10de068882284cf 0x2fca411c4171d25 0x22f2103c263040e 0x31470c426381b2) (w 0x3f140de8e6d075a 0x1fb2062c5591c52 0x33ca5f9c2b310aa 0x33ce25084a5063e)) (q (w 0x1dea45cc3b71171 0x347a3bdc5070a3e 0xa4410d4087810e 0x3a4e19c8d328437) (w 0x376a61dc65f1875 0x43c6cc4ddb8db2 0x1ba448a4d998226 0x210c54c84bc9d5b))) (q (q (w 0x20c2de84309d5f 0x14441af81428107 0x3ae61df85628b7b 0x282633085591411) (w 0x1b8c2d98c3d1811 0x397e03f8e5e9d7b 0xe12762c07d027d 0x33d465f8ea919ca)) (q (w 0x1ce43cf8cad0206 0x18c06b810499cb 0xb7410e88d09d53 0x87615382a50c66) (w 0x1822687c4811a1d 0x87417246099806 0xb6c41b836b05c2 0xf147448562843b)))) (q (q (q (w 0x2b4c4b843c5832a 0x40c590898e9d97 0x2c8606c872f0ede 0x26d23e8c28d0fa1) (w 0x200c51a8785108a 0x134c49349b586d6 0x1940ad8cfc9d9b 0x6a42e587fc9daf)) (q (w 0x19645d982629dc3 0x30a62c88c289767 0x2aac00784030935 0x21ca771c64b1b6a) (w 0x13c217ec2ab05fa 0x15d450c44f18226 0x2f744d4886490e7 0x25fc4c887e31bda))) (q (q (w 0x251432c83051a6e 0x1b433d49a989aa 0xac401687df0376 0x24dc4d4864d0566) (w 0xc1426984cd124e 0x28bc0bb402d92ca 0x19ee182864d0562 0x19641828c610059)) (q (w 0x26a626a8968805b 0x18a42c5804f1785 0x194c02583db1e62 0x28be2ac896916ee) (w 0x32b43e484f52009 0x12147df815f1c76 0xf1c59387d70e72 0x24444ad8a2f1abe))))) (q (q (q (q (w 0x35ec2ee89650ab2 0x23bc4d4894512d2 0x2b847054a2f9142 0x170c5554b278f32) (w 0x27fc25383b31ace 0x206c10a8e0b0e62 0x12e45938ab3065a 0x57c2ac8485093a)) (q (w 0xb3445e8bc384c6 0x228444088ef145e 0x35ec2ee89650bd6 0x22064d4894512d2) (w 0x3cc42e183b71acd 0x28be5bb8b2b0d06 0x228445e8bc3061d 0x26a44a2837912ca))) (q (q (w 0x1ae433785dd195e 0xedc6b385c30ca6 0x28bc440852d1e62 0x26a44a28d7b0bd6) (w 0x28c25e1c96916ee 0x235c45e8bfd0ede 0x2f0c47783030f42 0x19bc1db8db302fe)) (q (w 0x220429686b91e62 0x28bc2ac8b770ca6 0x26a44a28d7b0bd6 0x20ac798488192d2) (w 0x1af432284eb1b7a 0x28be4b486530d82 0x368443b8225195d 0x35725e1c52d1e62)))) (q (q (q (w 0x2f0c61f86bf0c8a 0x178c2f289690ca6 0x16dc5dc4a2f945e 0x34de7ff88ee9787) (w 0x98c33488d70606 0x2e642c48a2f117a 0x22044a7859112ca 0x25a44d489450d5a)) (q (w 0x98c7ff4ee79142 0x3bb64d489451dd3 0x33c5d98b451f95 0x3bb417f82ab1c76) (w 0x25946f488ef02be 0x26a44a288a10b22 0xb347744bb392d2 0x251446b8bb3129e))) (q (q (w 0x31844b24ee99352 0x3bd67e589ec9de7 0xffc2278aab0066 0x38ec2fa8d2702b2) (w 0x25a41818659183e 0x108c12780b08067 0x359c5558deb042a 0xefc75c80710336)) (q (w 0xacc15887df122e 0x35ec2ac8e6d0066 0x3b9c2fc904110ca 0x1d3413189a9128a) (w 0x3ba44778bb3129e 0x3bcc4b488a111ae 0x196477488ef0606 0x2c82019c96911ae)))))) (q (q (q (q (q (w 0x15645dc8bfd0c2e 0x26a44a286551af6 0x25a43748033117a 0x185c334894e8c2f) (w 0x185e01988bd1142 0x185c3a6cfe711dd 0x25940198ee712da 0x2d8c48388648c2f)) (q (w 0x6a464e872f120f 0x1ba41848b47129e 0x259430b8fe711de 0x3b9c4b688a112d2) (w 0x185e01989a9128a 0x211c0b590390d5d 0x25fc40a8ae510ca 0x25a46bd85c90bf2))) (q (q (w 0x26a44a2896d090a 0x2c843a6896c9643 0x185c2c8894f1643 0xce4508ee70066) (w 0x2d0a276c05509d9 0xa7c450848504c6 0x22044b64617917a 0x2e64374874c917b)) (q (w 0x25b23a6c5f912d2 0x24544778fe71c8a 0x253c32a86170e9a 0x1c244a44b4392d2) (w 0x35c06987e300be 0x1f5c4c884f5188e 0x12144bf8fbf1c76 0x2c844b2494982be)))) (q (q (q (w 0x253c5a188a11102 0x2c861db8d629103 0x2d0e341811317ad 0x25b43d0894911dd) (w 0x24444ad89651c1a 0x25a44d489450c2e 0x241a4a4c8811142 0x3274477872f0612)) (q (w 0x1d34517896d1fce 0x25a44d489451292 0x220445081a90c2e 0x19644f2866e8c2f) (w 0x235c4b488ef0606 0x37b4432474d8c2e 0x25fc4c887e302e2 0x26a44a2896511de))) (q (q (w 0xd445d08ef49103 0x241e4b488ad0556 0x253c23985591555 0x68403d8fd51d3e) (w 0x19644f682f11f96 0x360a4a4c9650606 0xa7415882bf065a 0x129c02d83b31292)) (q (w 0x1ce43bc89ff020a 0x2f4c3eb87cf09e6 0xc0c019848512fe 0x364820886512d2) (w 0x25144508965120e 0x220430b88d71352 0x31843a6896d11de 0x185c46b86590606))))) (q (q (q (q (w 0x22b23a6c8ef12d2 0x25a430b88d7064e 0xd9c67a8cbe9103 0xcb44458cad070e) (w 0xb4c3ce88470e72 0x25fc0678e410fae 0x22045cc815f1c76 0x256c45682ff0556)) (q (w 0x22844d489451222 0x1d344b4861711ae 0x17745bf48818bf2 0x14b435f488b8d9e) (w 0xae477649078d06 0x1c22440c74d1102 0x59454149118306 0x33f402d806510ca))) (q (q (w 0x3f2c122824b0342 0x27f40af8edf05e2 0xbfc4b686591142 0x252646b88ad0556) (w 0x185c46b82cd1159 0xc9c77649e592d2 0x1d341bc86ad0dea 0x26a44b4861711ae)) (q (w 0x27944a44a2f9102 0x25144b486170066 0x22044b282691352 0x185e517874d1142) (w 0x1fbc253896f1e69 0x1cbc39c89ff1322 0x325408481830e62 0x25260af8cd9090a)))) (q (q (q (w 0x1f2c4b7c7391c15 0x13ec7f983a293cb 0x18c4f284a7094a 0x98c0af8cd91292) (w 0xcc242895b129e 0x22044b289a9128a 0x22843a686170572 0xcc51788bc8067)) (q (w 0x26a469b89448067 0xb43a2426381b2 0x26a44a28263061a 0xb606c803312d2) (w 0x406080805b193d 0x40406783511ba1 0x25fc3eb87390426 0x190c18586e9051e))) (q (q (w 0xb445680331d5a 0x1f6c432410192d2 0x25fc4c887e31bda 0x26a44a2810112ca) (w 0xcc0168969115a 0x2c140c58f968203 0x2d1a109cfb3195e 0x22b4131c30b1ff6)) (q (w 0x185e0198969005a 0x9145468b8b1821 0x64c18581fd03f2 0xcc0168969115a) (w 0x235c107896c8e8b 0x22b453083270ca6 0x23bc019802d12d2 0x185e30b894f0202))))))))) (q (q (q (q (q (q (q (q (w 0x1cc0368b051ff9 0x22b418586170e8a 0x185e4b48033005a 0xc2c17a81bb1fe9) (w 0x22b415586590066 0x3f2a3a2c969005a 0xb4456874501c6 0xbf47e5474592d2)) (q (w 0x1964185874512f2 0xcc4b4802d115a 0x1d147f388d68e8b 0xc2c30b858912da) (w 0x25a40168033115a 0x4e2016c10111de 0xce0548917022a 0x363230bc50b1b45))) (q (q (w 0x3cc415886870922 0x198c5dd8ac7042a 0x1d1645c8bd90ab2 0x1d361db8f790abd) (w 0x15e23edc15f18f5 0x22b2432c5cf034a 0x7a60f488a71f82 0x220619882a51a25)) (q (w 0x6b45058b1711d1 0x96c77789a30f3a 0x299c17041ad82be 0x33fa453c9931322) (w 0x3b7a456c4bb078e 0x14e472b48bd983e 0x25b667a87629293 0x26a627e84850941)))) (q (q (q (w 0x305a4f2cd690d1d 0x7a44584a2f8b6e 0x133445789d31292 0xc6434941e99176) (w 0x204603e8810915f 0x7d46e3822907d1 0x6f4714837f031e 0xfa636c8a9e86ff)) (q (w 0x22c610a8b2b15b9 0x1a3a45dc42b1555 0x252627f853d0832 0x30724e9c6e31f4d) (w 0x398a533c29308fe 0xd641cc4a8380e6 0x360c156811a951b 0xe641a1839c8237))) (q (q (w 0xd3c0f443438dd2 0x2600485fc869f 0x357220dc41b16cd 0x196c72845fd8ab2) (w 0x304425a82d8953f 0x54c0938d20896b 0x3d7256ec09302ca 0x344a58bcbdd16f2)) (q (w 0x26ee0af8d951376 0x54a586c50b1619 0x270c4be4b678a6a 0x17ec6764b7f8ede) (w 0x13f42528b1f13fe 0x2ece74e89168bf7 0x7a25ebc1bd1c31 0x13344994bd9859a))))) (q (q (q (q (w 0x13f45838bd2982f 0x24cc4918003005a 0x133426989d11282 0xb449349d189aa) (w 0xc241a14b07926e 0x1a4c1c083188687 0x20e4423839f0d1e 0x1e844b386731c82)) (q (w 0x24cc001802d09fa 0xde426a84cd1282 0x15d42604c1d83d2 0x318626989228aeb) (w 0x27441a188d3183a 0x14a4728434383d2 0xc7e7802c93a3 0x24cc4918c1d81b2))) (q (q (w 0x32564a084cd09a6 0x325266cc4fd0949 0xe7264ac34309aa 0x344e374830d051e) (w 0xe6a434c0d910d1 0x37c47674d378526 0xecc2b385630c8a 0x21640ae80651202)) (q (w 0x344c44986e91a6e 0x2e0452a84a89a6f 0xb8c3be899313fe 0x6a43bf8765101e) (w 0x19cc5a88559125a 0xccc0bf8d371272 0x363c5188bc7065a 0x224c49784fd01b2)))) (q (q (q (w 0x294252ac29f1a26 0x40f425288590c62 0x1de439b8a5d1076 0x224c5038a550eee) (w 0x1ba41bc84fd0a9e 0x166a528c0d91a26 0x2944583859b86b2 0x2740d4891c94a3)) (q (w 0x2f1c4164a55993a 0x1dbc3f186911292 0xe7c1b78a551062 0x2f7458382370ce6) (w 0xa7c48f832d06b2 0x2d8c42b4d379232 0x34dc52a872f13c2 0x26545b14a559232))) (q (q (w 0xa4c0d4885705c6 0x1ba4445839b123a 0x265614f8d131122 0x215c5ee847f1edd) (w 0xb8c3c1873716c6 0xe24445891d0352 0xa7c52a8929132a 0x1ba45288891118e)) (q (w 0x134c45a83031a26 0x22d62668343192a 0x1bfa4cac5dd03d9 0x31ac3a087f70172) (w 0x58c149847f14ce 0x35d4082806510b6 0x3646b28ea91c16 0x1334269892b1236)))))) (q (q (q (q (q (w 0x37a441b84d5112a 0x325445a83791a26 0x22421a1c1670686 0x1d0644a88930a9e) (w 0x3d2c39886391429 0x2b6245ac0d91c16 0x1892528cd4d0c62 0x147c27846258352)) (q (w 0x203620e880c89e3 0x2c5a52ac78518ad 0x53262bc07100f6 0x7a2226c151089a) (w 0xd0c4b142fb85f6 0x12402382ee992b 0x325e64b81e89a27 0x131a69bc4f31b45))) (q (q (w 0xf9c68b4d6387a2 0x8bc009855f1acb 0x195401a819f01d6 0x13344644d8d8ab2) (w 0x1ba436985f49b2b 0x15841e085c68dd3 0x371e0cf85591b66 0x10326f8c2690fd5)) (q (w 0x12c0a08215022a 0x2aac11981990856 0x33c1d98d671b66 0x13f424289c10942) (w 0x12e5c585590ade 0x4564748f950205 0x300270cc1650165 0x39162698e29899a)))) (q (q (q (w 0x2302728ca9d1a3d 0x29845d381e91dee 0x2f0472288d70caa 0x270c68f88d89caf) (w 0x270446087c30da6 0x13347a088c91dee 0x231c72b8ffb03d2 0x2fc2e48e4511ae)) (q (w 0xe1a72bc5591782 0x134c72b4a95952a 0x134c2a788c69caf 0x235c5e081e91192) (w 0x2cf2731c4cd1c8a 0x1f9408a4b3d89fa 0x1f2c4ff803d0e72 0xecc1f384a11abe))) (q (q (w 0x268208ac485106e 0x234c08a8d670b4e 0x133446488cf0ab2 0x395c72288d7118e) (w 0x236274fcbc102be 0x57c74f8e671c5a 0x172472288d7118e 0x134c2ac8bc1017e)) (q (w 0x39044634e9f9182 0x236468f884709a6 0x2bcc6574ecf8f42 0x233c0af81151556) (w 0x234c2f588c11cae 0x3a7c33988d9132a 0x398c26688c91d9e 0x2f042ac80bf0b92))))) (q (q (q (q (w 0x134c4638e4511ae 0x2f0472288d7167a 0x2cf619787ae822b 0x97e37e8f4d04bd) (w 0x1d1472bc4cd160d 0x39bc30d81768e8b 0x35c20bbc559060a 0xacc65581c7086a)) (q (w 0x10d632a8bec838f 0x10d41d580ed05e5 0x157c2b08039038e 0x2fc32a86130cda) (w 0x5dc5dc41c78ab2 0xeae2ac80bf059a 0x8543c68a93002d 0x19541d585b70b6a))) (q (q (w 0x156405f85df1776 0xeae0e385591cda 0x19cc69e8e5b1061 0xeac6b385a71b86) (w 0x156405f8e670b92 0xeae16681e91dee 0xeac1588bc30429 0x2fc0bb8bbb038e)) (q (w 0x71e3a282cd0ab2 0x1a0c5bb842f002d 0x156432a88330e16 0xb346e3820d0416) (w 0x1a0c24c8dfe8757 0x67c0638eb6885f 0x359c6d985c31162 0x32042178017076e)))) (q (q (q (w 0xacc166855916ee 0x10d62e38b5e885f 0x55a24ccde70a81 0x1a5c2fa844b089e) (w 0x156405f80c70196 0x10d2065c1c70566 0x378c1068cff07fe 0x195406586510d12)) (q (w 0xacc2ac80bf059a 0x14e40e386f51cde 0xf9c55540cb86f2 0x32c204840319fe) (w 0x195473687ed085e 0x248a065c1c70ab2 0x24a22efc9651dee 0x57c77b8b350ce6))) (q (q (w 0x1d1677b81e88c37 0x9a430d8c811161 0x66c2d387451122 0x177c7718b071ace) (w 0x215426683bf1d72 0x15640e380cb09a6 0x1832065c2cd03d2 0x9a422e8bf516da)) (q (w 0x71c0b28858838f 0xde41f58c1901b2 0x246406c81c710b2 0xcb440d41c78b92) (w 0x114c10a8a950d02 0x71c2c583f50386 0x133471b826902be 0x37ac0cd802b0b4e))))))) (q (q (q (q (q (q (w 0x19541df8eb91ace 0x32c0bc80bf0b92 0x71e16681e90ab2 0x89470c904110b1) (w 0x160410a8bb51bd6 0x17d4693844b089e 0x246406c80ed0d2e 0x7a40bc85591c6e)) (q (w 0x10bc26682b3059a 0x32c05f81c70fda 0x3120e3c5591cda 0x3160e3830510aa) (w 0x305a0e3c15916b1 0x32c1668179018a 0x26ca062c4d3022a 0xb3406580c51d1e))) (q (q (w 0x3644e040c5822a 0x21044ff89d50197 0x23bc26688e11a3e 0x37a447881771366) (w 0x45416681e91cce 0x3142ac80bf0b92 0x19e296806687d7 0x7a446f80d90209)) (q (w 0xc141bf4581859a 0x1ec618851a86ff 0x32042ac8eb9006a 0x146c21787ec8a37) (w 0x16c396832d1cda 0x214c1bf858110d2 0x1f9468f8f9d11e2 0x1f0c4ff87391386)))) (q (q (q (w 0x237c27e80cb0f96 0x7a40bc88ef09a6 0x156405f85c9059a 0x4541f58d8511d6) (w 0x57445a40c5818a 0x2e921bfc91910b2 0x215a0bec4fd02fa 0xdfc0be8891102a)) (q (w 0xfb40bf83430162 0xf1c2628db3160e 0x169c21384230466 0x2d7c21a8b83053a) (w 0x27340e1824f183e 0x1b4c36f86550416 0xb340f48303168e 0x5f62ac80bf09a6))) (q (q (w 0xacc32880c713d9 0x156432a83bf080e 0x10d4555820d0e16 0x1ba426183ff1ae2) (w 0x156405f82cd02fa 0x2d1c36986df07d6 0x31e06281150606 0x5f6181867b17ad)) (q (w 0x31a1bfcd3f13d9 0x31608a80c502fa 0x67c19480350281 0x10ac11985c3042a) (w 0x359c6d98aab1dc6 0x6442c28bdd07ce 0x37a416685590caa 0x31e1818b470dbe))))) (q (q (q (q (w 0x12fc0b38ae319a9 0x35f40cf83c7006a 0x36cc555842b0b86 0x1b7c6f485591ace) (w 0x5f61668303168e 0xacc385837f0ca1 0x1fb4105820d0812 0xf9c1df843519fe)) (q (w 0x39b4063817d076e 0x156432a891b090a 0x273c33986df1bd2 0x251c49582cd06f2) (w 0xc0c5a386d30dd6 0x37e2063c4cd09a6 0x2acc59a87970c66 0x34f20bec33704d2))) (q (q (w 0xafc2d383298c66 0x5fc3bc88390ac2 0x129c52987cb14ba 0xdfe19b80d9090a) (w 0x8bc73f81c702f9 0x359c6d98aab0b4e 0x134c48d83e71e9e 0x238c37a902305d2)) (q (w 0x15a426a88951282 0x64416681e9018e 0x156432a85870b0a 0x64626a894482fb) (w 0x56c1f68c1910b5 0x8cc2118b3502b2 0x82c5af84350b4e 0x9a40f485590986)))) (q (q (q (w 0x19cc4718941112a 0x19420e3c191128e 0xdfc385891b095a 0x2aac21a83b3041a) (w 0x33fc0e182e707fe 0x1bd481181c70b16 0x15a40be84d511c6 0x31c0c885590caa)) (q (w 0x1fb20bec2cd03d2 0x246c1e08abf0756 0x7a42ac83b306fe 0x64406388e3059a) (w 0x70c6be8db28387 0x70e16685591ae2 0x22c400784d30935 0x2aac117819f0806))) (q (q (w 0xb342ac8d671b66 0x34ec0e183e71902 0x2a7a0bec55902fa 0x13540be41c38a3a) (w 0x5f608a80c5099a 0x5f40e3c4d51255 0x24aa0bec0c5099a 0x5e40e342e78006)) (q (w 0x31416684cd02fa 0xb344d9417d822a 0x1de47a782c28757 0xcdc3398d3d1076) (w 0x7a447189471236 0x4422489e687d7 0x15442a385071d3a 0x100c0b483228807)))))) (q (q (q (q (q (w 0x37ac01a821507d6 0x37cc2d385b702fe 0x19546b38db31b3a 0x2eec73380c7059a) (w 0x134c1d581910ab2 0xfae2718dfe8647 0xdfc49544038d0e 0x135447185591236)) (q (w 0xc8c1d980c709a6 0xb340f483ab0322 0x31408a817d099a 0x2f5c7368bf2818b) (w 0x3141828ec102ee 0x3bba062c559022a 0x2ca426040c79606 0x2f94380840c822b))) (q (q (w 0x5f636981b282ef 0xafa0d9c26d1529 0x282c47442cd8652 0x24c428143238e12) (w 0x1e5c41d88e9070e 0x1ddc52687791416 0x23a2194c33702be 0x564705437f8e12)) (q (w 0x1f0c2fd8e5a8757 0x19cc24280cb01b2 0x143c28380108813 0x1774322840a884f) (w 0x20f468f440b9cce 0x36447888e11382 0x1464707442f9dee 0x288c4be44498a1a)))) (q (q (q (w 0x2ff43e1449b8e3a 0x3efa256c485094e 0x121426a89471b4e 0x195475644c59272) (w 0x37441568d8289c7 0x2f4c18480cf06a2 0x369c73c8f9d10ce 0xc245a386eb128e)) (q (w 0x131447884e312ce 0x30745c344c59272 0x131626281e91272 0x146e00189c10059) (w 0x14da262c4cd0989 0xb5a28ec44b0a92 0x370a2a3c2af01c2 0x3cb46ec44c5898a))) (q (q (w 0xc2468645499e9a 0x160630985608aa3 0x12d22e1ccbf1ddd 0x15846d983c11bfa) (w 0x156470a43c18ab2 0x7a4185887d0426 0x275c001802d0a9e 0x27dc15f44b5898a)) (q (w 0x1e0c3bb89bd05c6 0x23a470f45fb853e 0x31f41c382190eca 0x1cdc5058795057a) (w 0x1e0c4c98a4d1336 0x354068815f0efa 0x10c4c54219866e 0x864171874f007e))))) (q (q (q (q (w 0xcdc513836906ca 0xa7c0af82db106e 0x2c1a10cc0d501a2 0x186e25c860d89a6) (w 0x3140e884b50432 0x86615c81450ad2 0x1d2c74b80431305 0x7442b4895b0e52)) (q (w 0xb8c15c814502be 0x26f41b28369053e 0x3146c9872f1326 0x19ee19b8d8e8087) (w 0x29343ce895d0086 0x8646c987310e6e 0x10e25a815f018a 0x86618581930781))) (q (q (w 0x248c48f876511d1 0xe0c1b483650432 0x1e740af82db106e 0x146c39c87ef0e6e) (w 0x3146c9873113fe 0x23a480482128433 0x6b2109c923123e 0x20dc474876506d2)) (q (w 0x38520d6c15f05b6 0x39c7d982d30c9a 0xcb419882130616 0x57c16d88370432) (w 0x1fbc7cf830b10fa 0x1cc44ff851b0e72 0x3182109c0c51b26 0x84c19c8bd504ca)))) (q (q (q (w 0x364c39889ff0a36 0x84e185887d02be 0x57c2698e471245 0x7a410cc30b10fa) (w 0x23a41d287088663 0x261400e89911416 0xe1c57b87950f3a 0x80c19c833104ca)) (q (w 0x57c06282db106e 0x80e1b28880803b 0x20dc26e8c4d0e35 0x41c0208aeb05b6) (w 0x26443f787850e72 0x57c10181ad0fc6 0xda40038f2c8663 0x41c57580410662))) (q (q (w 0x1f8c3c287391322 0xb6c41b81ad0fde 0x247a003c15f0406 0x7400384d31f82) (w 0x8642b480c503a2 0x186a003c1e90426 0x10c0f480071f3e 0x13140be84c5096a)) (q (w 0x7658d893e800f 0x246a020c3351881 0x17a46d7404385ce 0x74e14f81d28427) (w 0xcdc0e988491bad 0x20dc19d8e1683a7 0x5e210cc2bd05b6 0x5e632a86df122a)))))))) (q (q (q (q (q (q (w 0x74a173c3d30af5 0x2aa46d941d386d6 0xf064ca84c48663 0x1a3a25ac55911b5) (w 0x20c41b884fd115e 0x103c04e839f11be 0x24c0a944dd8ce6 0x32bc5c58d4a8af7)) (q (w 0x186e06e810f0af6 0x15ec09c807d195d 0x344400a8d908d0f 0x123481687948d2f) (w 0x23a419c87091566 0x80c16d8837035a 0x1ba602f806302be 0x1ce44c88e1d1b25))) (q (q (w 0x20dc37487ef0fc6 0x1fbc0d646e985b6 0x41c1e187390672 0x41e0af82030dd2) (w 0x1cbc3c28ea90439 0x229c3eb87951062 0x6b6242836b097e 0x294210ec011075d)) (q (w 0x2745ed46e986d6 0x1d1629a86ba8e17 0x1a5a374c15f0dd1 0x141e287897b0a0e) (w 0x277234bc0170d2d 0x31dc753474b8ba2 0xb9476984be8e9f 0x212442187851532)))) (q (q (q (w 0x1e36062836b1dca 0x3b943c68a551091 0xcc23c6c0c506d6 0x3cb413343318ab2) (w 0xf4058870710b6 0x85c11480d701a6 0xf9c2e384ad1abe 0x8cc1d983ef07e2)) (q (w 0x19542b08db30662 0x24f42ac82db106e 0x12b626a8895018a 0x2e0a3c6c6730f19) (w 0x12b41f38d5f009e 0xb6c65781991b66 0x17ac062855903d2 0xb42e4878d098a))) (q (q (w 0x98e13181e8895b 0x2e7c0f683c70359 0x24f41318895095a 0x135448d802d018a) (w 0xf1c0d08ae6835b 0x1e342e48b9f0b0e 0x6b473384c506d6 0x238c4958043005a)) (q (w 0x31432a84d51236 0x3a520d6c4cd0ab2 0x1bf46268cad01b6 0x1e7c3c287391952) (w 0x7b61b582db106e 0x3141b5840b0989 0x12b632a8a608817 0x28f20d6c4d30359))))) (q (q (q (q (w 0x169c4cd8691065a 0x1fb425f8d670f9e 0x357c2b783c707ce 0xb6c2ac826313f2) (w 0x121406284e30612 0x7a43d084c50ce6 0x10c0d6891b0202 0x2c42080c4b909a6)) (q (w 0x3b74261804f1bba 0x98c54d8a750392 0x1e8427182db0ab2 0x12e426980c50086) (w 0x4040f48655035a 0x404266892a8203 0x7a40d6830917f6 0x64c2c08d7a8203))) (q (q (w 0x7a453081010ab2 0x5410e41ad8caa 0x13342078918843b 0x35cc26284d3124e) (w 0x31432a830b10fa 0x222c26244c383d2 0x24640628101081e 0x94c4a844e3899a)) (q (w 0x40406285dd15de 0xf1c1968cda8b03 0x1c2c77589bb09e6 0x215c23f8581098a) (w 0x249c746840b04ce 0x2244266891909c6 0x4040af80c50caa 0xd0c4eb8c610986)))) (q (q (q (w 0x17847c8426789a6 0x15646bd85fd1b6e 0xc60b8d610db6 0x102e133810103d2) (w 0x1ac419c81ed1091 0x13141b5867315f2 0x6b473385c91126 0x31427e85591af6)) (q (w 0x12742058e5702be 0x24bc60b810104ce 0x3f0472b41ad899a 0x404133849d0816) (w 0x13741e041ad835a 0x6b447584cd11c2 0x99c24e840b1cae 0x6b608080c50686))) (q (q (w 0x17e40f485eb0095 0x1f3c4ff81ad0d16 0x4046bd810112fe 0x247c083404b898a) (w 0x6b402589d71122 0x13143d080c50202 0x2fa025c4d303d2 0x193415682150492)) (q (w 0x4042a88dd1044a 0x35ea05fc1e906a2 0x397c7078e9d0896 0x215c6c1811b011a) (w 0x2fc0678b050a36 0x4041a88167072a 0xc2426981ad0bf2 0x37b426984dd03d2)))))) (q (q (q (q (q (w 0x12c04e87c30fc6 0x98c0628101035a 0x1a2c131404b8d16 0x1a3c63986b0817f) (w 0xb6c41b8839108e 0x36c47e41078ce6 0x266c5708cf3195a 0x3cb477787970f32)) (q (w 0x57c16d88370eba 0x16a447f87e88237 0x41a0f6cc7708b6 0x1f0c4e18a5d18d2) (w 0x1e8458c88e0820f 0x27fc3f28107098a 0x172406281ad03d2 0x12c26681011af6))) (q (q (w 0x2c2c0f6811a820f 0x2c4208dc15f04d2 0x37745c18629009e 0xd4451e87ed07b6) (w 0x46c47083090f42 0x13342b78893020e 0x17e40f482db0caa 0x17242ac80c5035a)) (q (w 0x153408080bf1af6 0x133444941078096 0x180c1da8b1c8237 0x1c840ef81e30f4a) (w 0x904198808902fe 0xf1c22380450d2e 0x17c0d38d1705ca 0xb6c32a803d0002)))) (q (q (q (w 0x35ec2ac80c50bf2 0xfe402580bf0236 0x41c33a848709b2 0x1f947ce87530efa) (w 0x34d2000c101035a 0x11666c80d301ae 0x1d8c19e836904a9 0x18040f0405f8f16)) (q (w 0x31fc29e81a304ae 0x17ac26240899b26 0x31418b8c69042a 0x5fc04441ed8b92) (w 0x6640f6805f19ea 0x1a4c2d385ab0ac2 0x11452e88391dfe 0x1d4c3f288410002))) (q (q (w 0xb6c41b87970e62 0x156406281ad03d2 0x46c2a681011af6 0x121c1fc804b017e) (w 0x3bfa000c1070cea 0x27fc4cd8c511ad2 0x608081070002 0x11616d803d1ac9)) (q (w 0x17c19e83691451 0xb6c41b88d10ec6 0xf9c5c1405f8f16 0xc5c10a824d0113) (w 0x35c0228cf500be 0x128425486390912 0x359c2b083b30332 0x20dc32a85a70b56))))) (q (q (w 0x156406281e905b6 0x27fc08d854d1af6 0x6b402580bf1ad6 0x2abc20640458202) (w 0xf40ce82330856 0x359c5558af3042a 0xecc2f58edb1b66 0x131406780d301ae)) (q (w 0x18c43398cd90942 0x35ac19680450d1e 0x17e40f489ff1336 0x35ec2ac81ad0d16) (w 0x33b400083f70202 0x4040d6800108aa 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187518948946930737204),(1,16979255381),(2,2576128490155799620174094440783916),(3,9187518973138468347991),(4,77380587498746593379098772),(5,25389877416323669033009156),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,4237311749177297981555786200275051154778791982),(16,1589821251701178373),(20,124806919282838),(22,138546787311701),(23,9482387620504831451221),(25,477901681208546733089560338569),(32,172882219992887137873398128228162129575989),(33,1139533865390080096),(37,1121523309197582388),(43,9076694401208206672007),(44,7305658333200229924999),(51,140202430693526),(65,8892321549808993599661),(67,945889557857643583224289091666),(68,136904701419686),(76,262474421489161483201370275844),(78,1860113648220561463),(93,102266125279367),(98,16711999542),(99,3578961118363514044436),(100,100067639189659),(101,12544348973408069525557),(102,14429888659),(109,1261054627659644933),(128,136904700592180),(138,436899747228860448),(139,1126021967399051411),(140,1139516821147631763),(141,136900472651816),(146,9445872497403442348204),(150,7674638250120938897544),(154,66800826099900788803485832),(162,1139537711398051893),(163,8301732974134400450693),(165,3579082728200118861844),(167,1013430322749120654),(176,11806353092076122742801),(187,66498779238544705485586545),(188,1139547610426122327),(189,22951977047),(190,1148554809680863401),(195,1071983719807049873),(196,1315079681447600132),(198,124809201172684),(200,138555176222816),(213,10920940922624901677063),(214,136904700723252),(217,279807698323392388059113979921),(225,1153061707843379419),(226,9076838540037728886919),(227,136903559741526),(229,869295894964846752),(233,4686035980413466746921),(235,1540367977261228071),(236,1585329197751697487),(237,10330397380201561718804),(242,10920981455571303841809),(244,1474612),(248,6936791021115222950025),(249,55315034761450421757214855),(257,562985691509088288),(259,18611342099260499994968268333807779889),(260,38387564029689350561570836),(263,572013783363887159),(265,1153061707843379407),(266,12483674284),(268,419248647384101933708902064080137991897092),(269,8892267506061293125777),(270,981900731069595794),(281,138554573168781),(286,945897415875457571913424764975),(303,1000352270494106844472881258528),(304,14610330271413866733609),(311,9224371956932157210771),(313,277330607695589446404865884176),(332,1080969475564830864),(333,9445881522748665733303),(340,262462330902642123870004674578),(355,619044376919515667490628083877),(357,1148553161084690625),(358,940927521757171778295085572116),(367,1396149973305188390),(371,140203236384913),(375,101167352037526),(379,2892073),(381,106115288719412),(382,824258248953725061),(396,4021678473083544305710),(397,122106193763037305243164721),(399,208915598762076),(401,71282386854973059134950982282729537540),(403,140754199961781),(404,6267574086694326884336512121970741),(405,89464680079549715785760804),(408,15503827108),(416,37480611392548597437677612),(417,16711688304),(419,132506655056079),(421,9335160511064878801074),(422,1153060609002692777),(423,106115557081140),(425,8855504620655411175605),(427,139104932602040),(430,139100905971886),(442,2555747037490433821949160325169156),(443,38085074311363111413989420),(446,7748766872050630666602952947908646),(447,58488567395543243858251839327531220996),(448,210015244754991),(455,50583374045237),(457,139103120875733),(463,572025877991768119),(464,80273342496835),(465,3911115110478942609412),(466,22951944211),(467,139102516822037),(468,851279296895164548),(469,153942433112117),(470,109411205955716),(471,116008275722372),(472,124804368744580),(478,990909030104211589),(481,4169256927622238306312),(482,990909027352477829),(486,886463599641382996314285588558),(487,572004985794388021),(488,119861197504711),(494,1148544913740849359),(495,9445872513350387859624),(497,1035945575865442438),(498,23018602504),(500,1148541614736023735),(501,9224493560170416922802),(509,76473782530127974322553006),(510,15053020595190753755202),(512,112709740839044),(513,9187519001732012531890),(514,762591013874160361819242381318),(515,113809252466820),(516,38388006967742993730805813),(518,80273342496881),(519,572025877991792695),(520,106115154387079),(525,1711436586065436741),(531,123709890871429),(532,1148555360443424943),(534,58337607600934473249751172),(535,628938224572435297047140802613),(538,76171182090802696644034728),(539,29139474317331),(540,124826276807620178953437188),(541,9335070422577039343748),(542,1148550411634352311),(543,1148557009912471759),(548,1139532215988371540),(550,113810192154774),(564,9335137992517053178016),(565,77379554490089513927573649),(566,8892262985418631422092),(570,1139531663681945745),(588,37782510945671615986565152),(589,4686035998006323953717),(591,67706561076259851942240309),(593,3837386685926659776550),(598,1153058409308135593),(602,16980435149),(603,7674566190327542120583),(610,139654688727166),(616,33854018585804027250196524),(621,257509664014224383754369138696),(623,15385147558010829815834),(630,76775054650753706875797639),(631,5152356035464600917849042652135579),(632,137454054760658),(641,15089945617330784911409),(642,307041169708493863709275947074),(643,131956496638158),(654,77682855932712290247983318),(657,1148554259522642124),(671,1153061709319610556),(675,959370086870974611),(676,67132504438017909107854767279128879148),(677,391859900852396085),(678,16710983766),(679,563003285574426677),(683,27112816739),(686,140754468642997),(693,1153027620096835617),(694,270246217769025556),(695,15168086149),(698,1540292102368976935),(699,1121476580557750356),(701,999895335282360465),(702,9150409312211687325828),(705,2213857015965065461780),(708,140204444623032),(710,1148557009912176828),(711,3579060193706555785233),(717,16980517057),(718,270245118056071188),(719,38387896287281850008354886),(720,314474553079777614144354091056),(721,3456759802610970293228846919682433648594952196),(722,999894786331902094),(727,1639371844329504812),(728,1639378441399271468),(733,391846156487098388),(734,9335065910729732423820),(737,1000352269719303060981037875241),(738,116010826260646),(739,1135039063399170220),(745,828759099802173585),(749,2213847999418753777672),(751,76171182027701718755057717),(758,999908529421860999),(760,1144046262788219086),(761,37782916796576830067048468),(762,1144046262788145326),(763,1144045712428351662),(765,1059714759403766811308606267412),(766,132506654777517),(772,61147003104704681136526135748672733228),(774,138555176960124),(779,120410819149972),(781,9408839376225688510609),(786,3800421122591070355476),(788,74357461319984127709347991),(797,1927607717301207090),(811,74357424277868946182750376),(820,3800421139084684468265),(821,136349105856521),(827,68457777346592604793550871514887274500),(828,7383671118877813380452132694917164),(829,11363757335096324431892),(835,631416522355323563336361214097),(836,1144052860663316666),(843,131956026753228),(844,9482766002593493065876),(845,1148554809680715873),(846,16980222097),(847,9445872514449899380905),(849,140754468700365),(864,140754603065566),(865,131401304367238),(869,3837386685926659776553),(872,1387177408666705956),(878,124259109511301),(882,1148541613930717359),(884,4685909894469454929975),(893,38385793128750224341598228),(894,11806488200064071442464),(895,1769950938648330244),(896,990909028627644563),(897,93098061391701701283872772),(898,15384953880132746117139),(899,1823994134176776196),(900,1842008532686258180),(902,15385147558008749203476),(903,23689691156),(904,77380661434359820815483054),(905,1873533183275270176),(906,11843318661460032880688),(907,1261122258162188320),(908,1751958533056086060),(909,19948751844240868136501252),(910,11806479210458210877493),(911,1139548159443656878),(914,3481873),(915,3547409),(916,1769972931565568044),(917,14352044320389790793794),(918,10805051408),(921,53331682918420),(923,3514649),(924,3547417),(925,1860056472676524119),(926,1274554979637575684),(927,3318043),(928,67707742059738269839958056),(930,9445881521099734106319),(931,3252517),(933,38387564173818284277743648),(934,124258572877960),(935,3925084980185476497832361012339828235668865028),(938,163283987038240),(939,12987016795678822506528),(940,3547433),(941,14794766178158820032578),(942,14942340130748496445506),(943,990898033511268492),(944,26643054691),(945,1819512527466643500),(946,1842030525603495980),(947,277330607474187983474303238160),(949,15237582624166085320745),(950,27381252195),(952,572017631654584375),(953,869298094524989585),(956,3547445),(957,140752589643984),(959,4686022490505305563183),(962,3547447),(963,37480611406061045989883941),(964,4612235516961729732693),(968,16710983776),(969,1000352269977598010409483690016),(975,3547457),(976,140204444229813),(977,27918000210),(979,222656205463556),(981,1261037035473600517),(982,1720444884228038747),(983,1387155418501308469),(984,3252585),(985,176477455401030),(986,279808000370424893023302664236),(987,1878068121400131634),(988,3318097),(989,1842008535035191302),(990,80273342496875),(992,954843394345042004),(994,1720444884832018511),(995,4612100396326377136148),(996,436896997980028960),(998,932341890627543176),(1000,869295894495002769),(1002,22952861783),(1004,864771401797632064),(1005,12987070831176964505665),(1006,117111948624008),(1007,1134987379439861884),(1008,1143994578694602878),(1011,170427993727014),(1013,3579082717203525926944),(1014,131951194325124),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,3383655),(1022,314473646274736963220564008998),(1023,1139547610426024105),(1026,1720444884026400823),(1030,504463086280081412),(1032,8892267487368991350926),(1033,1139547610426122424),(1035,139100838912178),(1038,3481969),(1039,51177427936563469212387987541813526534),(1041,307041169708493863709477290050),(1042,136354073264332),(1043,9335178530960543686844),(1044,7139715221655244057045731404955680),(1045,16175087821),(1046,33853944816841031409844268),(1047,1022417732069793942),(1050,1000293939306801604551871209504),(1051,1491011),(1055,13208364209916567248966),(1061,1265632997030903828),(1062,11364185258433106583588),(1063,4686036006804967317589),(1066,15503532165),(1071,732894054785826105828500078600),(1072,1080943079768596521),(1074,108203030288100962167283753),(1076,563003285440004149),(1077,9445877012551230136485),(1078,140754468946125),(1079,9445872508950931800237),(1080,47832312840211),(1081,115465033918157286881681447),(1082,139104395829441),(1083,140753663271088),(1084,169878237888550),(1085,123706870472837),(1087,1148550409084174481),(1089,9445818456959444811921),(1090,140204713058485),(1091,17114554581),(1092,38387305766268418042265644),(1093,1148554810352263265),(1095,4685936901221664571439),(1100,11474446833129404293158),(1101,14295687315),(1106,936862535100989575),(1108,122060488835214),(1109,74355727132370471042031752),(1110,6937213032346621642080456085790802),(1111,7707625171273715408989293098991662),(1113,140753663172792),(1115,2292174757820739162940200808988716),(1116,16175128781),(1117,9298240007367479238852),(1118,74357756485896009057452200),(1119,436899746758787092),(1121,7674768869354546274440),(1122,1139540463332327612),(1133,16980394189),(1134,34156139369260885760835601),(1140,1010265462141191375150966652960),(1146,19647258416744840498020384),(1148,846777897163571333),(1152,3394583752916426981384),(1153,8892253978219376681096),(1154,15384967400829514850324),(1155,140754603131099),(1156,1117023562760503398),(1157,421967749342159461738577318738276605116420),(1159,136349240836228),(1160,123615100264526885496700934),(1161,1000352270494138392211066626080),(1162,1153058410314866869),(1163,106115355779217),(1168,14647012054641986838534),(1176,1711436585125765173),(1188,14021110831815758454861),(1194,13577312605488242360365),(1196,8191282202070238806160),(1198,96725429056282854917668884),(1199,1153061708984336588),(1200,188023401275399),(1206,262468980437398880948345544710),(1207,238049972101152),(1208,1139548160517644476),(1209,2892057),(1210,154487894016032),(1211,563003285439946784),(1212,1107986675685302422),(1214,210015244755006),(1215,22951944277),(1216,114860497212369227316109380),(1217,47833453690900),(1219,945856537129287827),(1220,136903425523796),(1221,47833453690888),(1222,1387155418501259314),(1223,1387155418501275701),(1224,3383639),(1225,3383607),(1226,1148554810352263294),(1227,279253417023766548),(1228,382840056878374944),(1229,3416445),(1230,37782916796576829731733536),(1231,4612235516962065317968),(1232,4612235516962065317920),(1233,2398355982998929981472),(1234,10920981455571303825425),(1235,113260906021007),(1236,12544348973408069525572),(1237,963870387023831186),(1238,1153060609606951132),(1239,1153046312130150569),(1240,2810137),(1241,9335174030110903140520),(1242,1616862092596879415),(1243,120960574963893),(1244,141304224686144),(1246,170428463505461),(1247,463918593126694919),(1249,3383679),(1250,846776246486589580),(1251,1148557009912430812),(1252,876630),(1253,15237582624166152822822),(1256,1153061708849963223),(1257,9335137974922719477920),(1259,12885590080),(1260,1148557007965921468),(1261,38388006967750141697196080),(1262,4685968444012920029216),(1263,136350247157824),(1264,1153054008711544977),(1265,1715907196182986784),(1266,14020565896260846583877),(1267,1108018014988132550),(1268,38387564029693198516740128),(1269,1148557009912299708),(1271,4686022494356415152160),(1272,38387896287281850679427104),(1273,1153061709118619863),(1274,102770058275970783923052564),(1277,16644743264),(1278,1148519072331612310),(1279,3416405),(1280,67706930011141326133264437),(1281,139104396001476),(1282,1824030971037630470),(1283,9187442420738211446838),(1284,15503909030),(1285,3514721),(1286,4169401060404111048721),(1287,11363433067675876753413),(1288,1148538315932745878),(1289,118209849516210),(1290,1878030185027371028),(1291,140750441873469),(1292,1720563082667606103),(1293,292768063391170577),(1294,1927609368179343420),(1295,1153061709319864508),(1296,999917328870719671),(1297,3137857),(1298,1139511872942579848),(1301,38385793097219529056239648),(1302,1112492474403037332),(1303,1153054009718055057),(1304,1387155418165714980),(1305,136905774579798),(1306,3481959),(1307,1153060609002799292),(1308,262470492037476332793191841836),(1309,77078245457959033134047404),(1310,103366442524819),(1311,959370087072440467),(1312,118210855846020),(1313,136905372475576),(1314,124259109470341),(1315,101167352062087),(1316,1153060609606779061),(1317,123314603042287727034376258),(1318,3416373),(1319,114859316940513427484745748),(1321,25692699239116721896062996),(1323,4169401060404111065105),(1324,828762948495548566),(1325,72845455315073572302602373),(1326,3514709),(1327,140204713124024),(1329,4685909893919564873760),(1330,9335052421375286984858),(1331,1085473623806976135),(1332,137451571470517),(1333,1153060609002799278),(1334,1860056473481912423),(1335,959367338091946117),(1336,1148541612990840974),(1337,314474553079777614144353992736),(1339,227057674674238),(1340,139101174472878),(1341,14905541226988472623148),(1342,1445688469291941908),(1343,32038895686787773938122796),(1344,311995045965322454789477810225),(1345,101166882300037),(1346,1148531716178313370),(1347,9482747966750613733440),(1348,38388006873149807692054560),(1349,16577429691),(1350,1153060605781278880),(1351,2150158270771006118239079124811820),(1352,15168348324),(1354,279807698323392388059114111008),(1355,15385147574503235821645),(1356,3449175),(1357,76775866424604137023193254),(1358,210562315862086),(1360,436899747228983361),(1361,9335034403677772824780),(1362,8892267488468502978696),(1363,999917327729746074),(1365,1135039062660972740),(1366,76171182140342292813521032),(1368,3449129),(1369,11806425149670160670752),(1370,1855551774141546588),(1371,235851754373152),(1372,1391682112235380839),(1373,4612235510914415558688),(1374,227052842532902),(1376,1387141674270367780),(1377,563000536660975669),(1378,828762948898160788),(1379,1108018014988288207),(1380,1720444884227842110),(1381,16980336855),(1382,38385793128750224341467156),(1383,139103389196452),(1384,1396149973036736550),(1385,16980091054),(1386,106115490054320),(1387,15839436964),(1388,4686022487209253781536),(1389,1148555360443678939),(1390,8892330557007174426769),(1391,13208422760010325221414),(1392,3449113),(1394,3514711),(1396,932333093527847048),(1397,18790744069),(1398,1148557009375174839),(1400,2629913),(1402,140754468700334),(1404,38388006873149807557795872),(1405,1315111018065862660),(1406,619044376919488645341228990619),(1407,38388006895679902000398401),(1408,11437553318590417379366),(1410,131953543258246),(1411,138552828133500),(1412,3579082728200118468628),(1413,4612194975767178092576),(1414,986405429000274068),(1415,4686035995259021467708),(1417,468430991934283783),(1418,3579082717203660242976),(1419,66498041373285356730941576),(1420,193520556802113),(1423,37783433354950489835978772),(1424,112713230590088),(1425,19647332235247982129446932),(1426,136903559659604),(1427,176477320945696),(1429,140204578291884),(1430,1148553160883421371),(1431,14020543417295574089788),(1432,136901480063126),(1433,1445724208050831420),(1434,37783433354935644281241632),(1435,15385147558008749203492),(1436,391858251249369126),(1437,391851654179627046),(1438,1387155418836852789),(1439,140750441873584),(1440,139654687866964),(1441,77078097879507244292989088),(1442,828761849185075333),(1444,136900472635432),(1445,14020088513050473668653),(1446,8892109854234201129096),(1447,1585381974309830688),(1448,68310359903299754909147156),(1449,140750441906360),(1450,1787965337157812228),(1451,1783483730447679532),(1452,999894786331902102),(1453,138000991568022),(1454,34156213156237183216386080),(1456,1085498366040080493),(1457,153938137784337),(1458,1720444884832100455),(1459,1148531715171631246),(1460,1441249191900200992),(1461,277331515939624790701357154348),(1463,1531305793096949828),(1464,846777347407683748),(1465,15975348768584749072392),(1466,67102504260583470281212049),(1467,140204444541135),(1468,990898032773046412),(1469,1711498158918287452),(1470,101167352160429),(1471,169883070341182),(1472,15200680126069894455316),(1473,136904701427878),(1474,14610298737421724516418),(1475,139654687866976),(1476,136353804877921),(1477,12685058222),(1478,626472622134718654160500687036),(1479,136348636086288),(1480,1711436584052219964),(1481,15385147560759206117436),(1482,34156213174255431157678112),(1483,279807093712985204193264795680),(1484,1157562001888608368),(1485,77380587498732848476881044),(1486,140202498285778),(1488,1121499673590669445),(1489,3481897),(1490,1387155418031472676),(1491,1153058410314866857),(1492,13614165527149926465544),(1493,227057674494007),(1494,139104060399804),(1495,1139548159443697837),(1496,9408956502806651158732),(1497,8191223660772641087630),(1499,1116972981131706408),(1502,279253416017133576),(1503,127005875118215),(1504,136901412257846),(1506,122056529330323),(1507,11363757328498919055401),(1508,154487222845510),(1509,391859901523296276),(1510,117110337872005),(1511,3210102802481504731174),(1512,1139547610426122409),(1513,50583374045204),(1514,292766964349403156),(1516,15503646772),(1518,12953559214),(1519,123314344747336099095494722),(1520,209463475404832),(1521,27917549588),(1522,8117526762517664243845),(1523,414377900465455124),(1524,414377898385080340),(1525,999912927468372113),(1527,140750441873553),(1528,314470321470415540720478142508),(1530,1261043632543268881),(1531,465523892308099012833568045482388725547052),(1532,981897982156251301),(1534,15238118617401183100983),(1535,1040432681274720431),(1536,1139528367697477686),(1537,4575283464424686731308),(1538,846777897163235461),(1539,9335043388884110278804),(1540,1153060609606951100),(1541,1035945576267300947),(1542,11806479192865823432752),(1543,1153027619291512992),(1544,1022420481855627428),(1545,1022418282630906004),(1546,124257968726189),(1547,136905304703062),(1549,122057334636689),(1550,53332153114677),(1552,123708950888593),(1553,4685968426419525910560),(1554,1040432681274744982),(1555,1121528813467394217),(1556,111225861386506744732450857),(1557,1585320400450224145),(1558,72846082459336082153635976),(1559,15503892644),(1561,1071978770998018193),(1562,1441187618913329169),(1563,1117019159009239081),(1564,139104396042404),(1565,9445881516150320717996),(1566,138004548583588),(1567,9445881518899099713708),(1569,1116998822943662096),(1570,391859900516835369),(1571,29058400264),(1572,140204713058519),(1573,4686035998008135893024),(1574,170428463505427),(1575,1117010918041362486),(1576,1531277205727518788),(1577,140204713058492),(1578,8523395679381877997718),(1579,8117436691074872647813),(1580,1387141674538803220),(1581,7674777876553801015436),(1582,140204712845505),(1583,1148536116372308118),(1584,136905304703060),(1585,136354408882380),(1586,118209782366374),(1587,7674638261117061832837),(1588,1720444884026351671),(1589,936845490254913669),(1590,7637821338010592051336),(1591,8043699247229109936261),(1592,6494033124651959435400),(1594,1107991623487627414),(1596,3137817),(1597,12987070831176964505632),(1600,140203236188335),(1601,114859759342597481028755488),(1602,1711436584052031547),(1603,1148555359906676951),(1604,1117007068609527953),(1605,136353871487108),(1606,1843284),(1607,74960485212607560323203220),(1608,140750441906352),(1609,9408924951217557602464),(1610,16107708528),(1611,117110941868084),(1612,1148557009375387855),(1613,1711436584052072507),(1614,227054990057510),(1615,106115020169352),(1616,20605184100368234123130393486312914948),(1617,4612122915425703165972),(1618,15973802199),(1619,1148536114761842854),(1621,108312969494662),(1622,153934379614215),(1623,140199880671404),(1624,1441214007528095761),(1625,115465402853036562720612384),(1626,959382182505652317),(1627,132506252222648),(1628,1720444884026376251),(1629,314470926191647330606214791200),(1630,154485075099686),(1631,14905446628855839596585),(1632,309519165997544756919495245870),(1633,981902380337037398),(1634,1711471770773463132),(1635,1148553160883462366),(1636,9076798001594171441302),(1637,292768064666337300),(1638,47834460225544),(1639,139104865722574),(1640,1139540462862188716),(1641,9408947495606255362220),(1643,1148541614803255489),(1644,12544348973407935283220),(1646,999917327058567313),(1647,136355616866513),(1648,7674638256168252850309),(1649,14020088513048997437500),(1650,71947000835528008517151963287629668384),(1651,1139547611432755381),(1652,4686035998008135876640),(1653,4611978786491718869024),(1655,118207298977924),(1656,37783433354935644885319712),(1658,1824004582758588422),(1659,1148536114828992693),(1660,1148557009912430780),(1661,3837138962656105070600),(1662,3837138962656239288328),(1663,76775866424604137023455430),(1664,1585335794821406752),(1665,132504104681649),(1666,14056914437307206393894),(1667,436893146467696648),(1668,869298094524932251),(1669,9297978721614351212598),(1671,72846082454832482526281868),(1673,101167351799943),(1674,986391683225780364),(1675,74357461319984127709347974),(1676,572010483352526896),(1677,31132238211059700178690080),(1678,140204377514209),(1679,210015244755054),(1680,8892267488468502978700),(1681,9445881521099734130863),(1682,6493974569610130817159),(1684,8892371075658784489622),(1685,11437445232199360462895),(1686,1148557007630491841),(1687,421967749342159459622661963987299036446724),(1688,886471457437845056170932953120),(1689,1441187618913361937),(1690,56494725384528361937416607972364173316),(1691,117112082432093),(1692,13208945174268498165798),(1696,1035950524204638342),(1697,1153061709319880887),(1698,9408965501757622247605),(1699,13154680941),(1700,1153054009718317232),(1701,6936754982421592703121),(1702,436899747228958752),(1703,139100570427539),(1704,788217906056052881),(1705,139102516609205),(1706,279807698175895011507852148768),(1707,117107787350148),(1708,16577495204),(1709,990912328840544404),(1710,132506319233197),(1712,1139547611097522360),(1713,74357129242571351646634134),(1715,15839584452),(1718,6457112614906776092808),(1719,959367887847833733),(1721,1139547611433148600),(1722,153934379515911),(1723,140204713124062),(1724,140204712829121),(1725,136905171460193),(1727,1153054009650970799),(1728,101167217918085),(1729,869298094659272849),(1730,136902083264576),(1731,1035925232349929606),(1732,11806425167262682431505),(1733,563003285842878496),(1734,616563962852441363086956601493),(1737,153938137980948),(1738,136901412175926),(1739,1148557009711145135),(1740,1080977173958058118),(1741,1080987620258488526),(1743,136354543149262),(1744,16174915748),(1745,120960574963860),(1746,936836693155217543),(1748,140203236540623),(1749,1013423727357198486),(1750,136354543165644),(1752,1153061708514468047),(1753,15503753380),(1754,950367285595668612),(1756,140204712886465),(1757,140754603065569),(1758,140754603090127),(1759,7674714826158011170952),(1760,1153061709319823535),(1762,119860593467557),(1764,9298240001318218866852),(1765,15975389310328519335968),(1766,968374537145335958),(1767,36875853429412795251048468),(1768,9187347846801680384148),(1769,140204713058524),(1770,1396172513025105961),(1773,9408852909568586023105),(1775,9076798001593970114695),(1776,139104396001444),(1778,1148555359906676919),(1781,98967322140813),(1782,193521630584849),(1783,1153060607593439420),(1784,34155733486830477711319072),(1786,9076626847213527859350),(1787,140204377366732),(1789,121510330744965),(1790,1135039063399170237),(1791,1126036811544150194),(1792,391859900986613798),(1793,1148518522240155798),(1794,100617462030484),(1795,127006882062502),(1796,1012738319093439253098075930628),(1797,153937332576288),(1798,4685981958110806728745),(1799,981901280825409620),(1800,1148550408278778001),(1801,1144046262788145329),(1805,846777284107126996762873610244),(1807,29233155003409966641638077603936292865329745510404),(1808,4686036004055785635872),(1809,4686036004055785578528),(1810,887308094182588581),(1811,9335174030110164943016),(1812,1139547609150963766),(1813,4686036005155297263648),(1814,4686036005155297206304),(1815,959366236768223379),(1816,1017912483711918248),(1817,1062970472298815621),(1818,508960088569397265),(1820,1139531664286138537),(1821,47834460323860),(1822,131957436235919),(1823,14765695123),(1824,28790415445),(1825,950360688592978068),(1826,139104932511798),(1827,563003285574426656),(1828,121501874036756),(1829,959381083732123783),(1830,7674638256168252833927),(1831,139103388999853),(1832,4686036005154626093126),(1833,11806488200064608370720),(1834,68310360011387797246804053),(1835,138555176943740),(1836,1720444885033427047),(1838,169883070341230),(1839,112710680453255),(1840,163281168121894),(1842,1148554810687496376),(1844,869292044929081486),(1845,74356538807131808950567056),(1847,140754199961769),(1848,74962477478983018975903894),(1849,170427993604115),(1850,15385147574503101579341),(1851,8855455086006506766470),(1853,139104865665236),(1854,9445818456959444689056),(1856,14020088513049064382509),(1857,210015244632155),(1858,119996218070693340480946180),(1859,77077507516117049700319382),(1860,1022438075987951764),(1861,193520556679200),(1862,9482747966750479745108),(1864,6936804533561963102321),(1865,1441220604597739537),(1866,262463237744553761983627837444),(1868,25692072022796618007199776),(1869,1085498366040055973),(1870,122058341351566),(1872,140203907473601),(1873,136905774579814),(1874,140202699489376),(1876,153937332477957),(1877,124833028351989302738477094),(1879,25703407698),(1880,391859901187940405),(1881,1153051809688166560),(1882,129755526832261),(1883,1121496924073304214),(1884,15167946885),(1885,124807187751066),(1886,9335137976572322480292),(1887,1139548160853287093),(1889,1108016365720846471),(1890,8117414164280642846865),(1891,9076838537839242788999),(1892,14093884498193834369086),(1893,1139548160517644462),(1894,138555176222804),(1896,115461750888668854173556846),(1898,139104395993269),(1899,3837215527698396659729),(1900,1711436585125814331),(1901,342311506039324676),(1903,74357424237336549335089320),(1904,314473646385417427662821318697),(1912,990895282853200005),(1915,563003285440045109),(1916,15089914069593136472110),(1917,1319612968828518444),(1920,1153061709118447799),(1925,10920940892388331790341),(1926,11363487112520941248532),(1928,210015244230715),(1931,119688268305299409180672066),(1932,139104395755684),(1934,1711436585126035507),(1940,111225344855152482161532969),(1942,14905446628856175190060),(1947,132504305901737),(1949,15680241429891399876656),(1953,37782916751536984160641044),(1954,7231862348606625349765),(1955,14020088505352482988085),(1957,4612122914325990211604),(1958,14905446628856040955950),(1959,1008905279020638229),(1960,1878099459092267090),(1971,37480611406062145702838309),(1972,864770299802419233),(1976,1148540514217754688),(1977,1860043276791988303),(1979,9445872513898734067886),(1985,111225344837137533896097839),(1989,20871569493),(1990,38388006967742993730805780),(1993,1008906931979452512),(1994,1842018981268070406),(1996,11363685274753373192237),(1998,1585329197751697425),(2000,139105067212996),(2001,1153060609002799300),(2005,136351724003460),(2006,101717107875892),(2010,76171181955672715442585733),(2011,1135039058835308677),(2013,436899747228983328),(2015,436899747228958785),(2017,4612172455021604511797),(2020,9076883578784056729766),(2022,1121476580557750368),(2024,1117016417277452433),(2028,3800421137435417001991),(2029,20736901140),(2032,8892159402078049992839),(2034,391859900986613813),(2035,572004987136647223),(2037,136349106315297),(2038,74961075454363176883257360),(2041,4169428084752130891808),(2043,9482747976646218530880),(2044,122056529305742),(2051,631424986976148929156377477270),(2054,15839076485),(2057,136349844816004),(2059,519972560624353408205520308518363897192492),(2062,2535563671855448907461402672087084),(2066,136902083346496),(2071,1153061709319946447),(2073,136900472733736),(2078,1261061224729313297),(2080,508960086958440465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11626984cd1231 0x12c02284fd0001 0x172461140018202 0x57c08d8d7b04d2) (w 0x133467388e106d6 0x395c001865503d2 0x4040d68001093a 0x1d4512404b818a)) (q (w 0xdac52b88590096 0x6b433686c7098a 0x7a467388e1018a 0x127472b80030caa) (w 0x17e08084cd0002 0x85434b82ad0805 0x236c5bb85eb024a 0x15646bd84c51c9e))) (q (q (w 0x395c02f84ad0096 0x17e408081e9093a 0x30fa025c001035a 0x2ddc2e08e0f0a5a) (w 0x163467c8dc10caa 0x7a42698dc106ba 0x131436384c50096 0x17e000804b1d9a)) (q (w 0x17c374817913ad 0x31402580451d9a 0x204a025c0010202 0x275a02fc1e90612) (w 0x1d5a05fc0030ee2 0x2eac0af8d190fc6 0x2fe00180bf13ae 0x57c1b582691845)))) (q (q (q (w 0x13346bd88e10b92 0x6b406280bf0236 0x7a43ff805f0202 0x2fe2698e5680bf) (w 0x1b1c33e869b1eed 0x13cc05f805f098a 0x7a408080010096 0x1a9c27086968003)) (q (w 0x12e33e86c70b1a 0x17ac2f48d7715a6 0x17e26285f91af6 0x51402f888b182d) (w 0x17e26280010572 0x415c8145038d 0x17e02f84cd0203 0x2f444e1880511c1))) (q (q (w 0x3c518843b0ede 0x8446d982b702fe 0x195467f85f507ce 0x1ab402280c505b6) (w 0x19fc6ff85c900be 0x35ec2258cc309d2 0x156446d81450202 0x41e00082b9099a)) (q (w 0x138408386db1359 0x5142258cc30cfe 0x156446d81011af6 0x41e00082b9099a) (w 0x30e46b381eb0111 0xae46b089b30b66 0xeac0a940898002 0x5fc51887770e6e))))) (q (q (q (q (w 0x17d41f3824f1b66 0x330c33f8afd19fe 0x134c06282db0caa 0x17c3568145008a) (w 0x156446d81011af6 0xae42668089020e 0xa7c43c40898002 0x13ec3189016820f)) (q (w 0x212462884a9094e 0x1f9c3be878513fe 0x87c0bf8db30766 0x684083898f174a) (w 0x22421983d31706 0xb6c41b8d7b0b92 0x11406c854d053e 0x4040a280c500be))) (q (q (w 0x17e00082b9099a 0x22628685190d2d 0x4063c187370209 0x1a5a092c32f1645) (w 0x24620bcc5090a26 0x2ff43b741ad9dee 0x2162120c98f03db 0x28c47ce817f0fa2)) (q (w 0xd0c18687790fca 0x336447087cb13fe 0x224c27e8ef701b2 0x1354062892b1232) (w 0x17c05f84cd09a6 0x75c17142558002 0x212442187851532 0x35ec00385c91a3e)))) (q (q (q (w 0x414f891b1122 0x17c05f84d309aa 0x164c0174007818a 0x238c5ab8ba70f62) (w 0x90419b833b0666 0x3f942ac82e3047e 0x153c49e88951f16 0xa7c32a8569000e)) (q (w 0x17c05f84d5018a 0x113470940078002 0x342407580bd072a 0x59c196818f085a) (w 0x5f42fc886916a2 0x18c44708343061a 0x3bdc06c855910aa 0x224c12a8d7b09fa))) (q (q (w 0xae4003892b1232 0x133426984d50002 0x4e2003c05f017e 0x2d446f58d8d09de) (w 0x1954262867302ce 0x1c0e882b905b6 0xcb42ac80d909fa 0x24ac77b88e110d2)) (q (w 0x402f80bf09aa 0x13342698919018a 0x20ec4f284a8805f 0xb043bb877914ba) (w 0x31414f8b5102fe 0x24642ac80d909fa 0x1354495800109a6 0x2f602f80bf099a)))))) (q (q (q (q (q (w 0xcc42b08eb30869 0x28c442c817f02e2 0x1f2c39c8779207a 0x1b4c05e863119b2) (w 0x23841a185f9005e 0x246477b80d90ab2 0x135406282b91256 0x17c05f84cd09a6)) (q (w 0xbe00381d10002 0x1c0628c450001 0x39a405a40bd805e 0x364c42b815913ae) (w 0x1e0c39b8b630206 0x18a40d0804f05c6 0xf9c1f88b831a2e 0xa7c16d865507de))) (q (q (w 0x31400381d10002 0x2f42ac84d51236 0x7b4160417d89a6 0x19540be8db302fe) (w 0x3140178001053e 0x864171417d8ab2 0x75e14f87850ef2 0x67c00687d51a2d)) (q (w 0x74415c82db0caa 0x5fc0eb87d70ab2 0x247c0be80d101aa 0x1c01784d3017a) (w 0x314000805f017e 0xadc1f58140805f 0x345c341801315fa 0x2ddc1db83e717f2)))) (q (q (q (w 0x8bc11584c51ace 0x21240178d1f041a 0x19540bf8deb03ae 0x2fc26682b905b6) (w 0x31400381d100be 0x35ec2e48559123e 0x134c05e84d51236 0x5f406a80d1019e)) (q (w 0x38c4058402f8002 0x13144ca84350466 0x21245b18d1f10ae 0xb8c3c187850e6e) (w 0x2e0c68b81a1009e 0x15841f783e707e2 0x17240178db30662 0x2f448d8d7b0ab2))) (q (q (w 0xb6c32a800703a2 0x314000829f0572 0x17c05f84d309aa 0x1e3878c7a8003) (w 0x40f4017c9731f39 0x2c60b38d1480bf 0xdac19b8b7f131d 0xcec7cc8690817b)) (q (w 0x31618581e8817f 0x182c30884170f69 0x5f61b58cea8283 0x75e14f836b1645) (w 0x21e4c889c3010d 0x172c44788b713b9 0x6a419541ed86d6 0x9061a881e88433))))) (q (q (q (q (w 0x7a212ac5f90685 0xc9434442638612 0x134c427889084cf 0x227400088970236) (w 0xc44842b784aa 0xadc450811b09a6 0xc243a081e8856f 0xc45084b9093a)) (q (w 0x21a2172c4d51692 0xb943d081e9142e 0x135444a80031142 0x2d2415b88a30da6) (w 0xd44534411b8236 0xb963698398856f 0x27ba184c78515a1 0xa4c461430b8c62))) (q (q (w 0x3bc5e2431782e2 0x7a2192c1670a66 0x26dc0f4432b996a 0xcf647c81e88663) (w 0x25b21a8c53517d5 0x2d821ccc1af0362 0x39c0f443ab8b92 0xa8411d8bf681cf)) (q (w 0x13dc38e83870c72 0x26443ce82bf12ba 0x1cbc39b8a4d0e1a 0xed60af83370e62) (w 0x121408d8fbf1119 0x134c44888a109fa 0x7a208dc4cd1126 0x4740aa43c19662)))) (q (q (q (w 0x13fc386411d82ae 0x26721dac731076a 0x7a21e9c45b0b52 0x2a3c15f42af855e) (w 0xe0c1c3823b12ba 0x19d427b8aba87d7 0xfe63678dbc87ef 0x7a2201cba103d1)) (q (w 0x65c0f4435b86b6 0x62e0c581e8832f 0x7a2168c2d103d1 0x25e40f442d585aa) (w 0xb4e16981e88817 0x7a217fc2ff03d1 0xb640f442d785ae 0x105e4e281e885b3))) (q (q (w 0x7a2075c2b901d5 0x3740f440e381c6 0x38607081e881bb 0x7a2074c0e903d1) (w 0x7c40f44307860e 0xaae15581e883e3 0x7a2162c2c503d1 0xd240f442ad855a)) (q (w 0x64e0c981e88693 0x7a20ccc19903d1 0xae418a419d833a 0xc4615c8310862b) (w 0x67a187c2b9061d 0xae41b1419f8572 0xb2616481e886c7 0x7a2167c2cf03d1))))))) (q (q (q (q (q (q (w 0x29240f4435f86be 0x10d65c581e8885b 0x7a2064c2b90191 0x30140f44327864e) (w 0xd761ae81e88877 0x7a2225cb4503d1 0x304c0f444879822 0x12b662781e88943)) (q (w 0x7a2066c0cd03d1 0x323c0f444c398ea 0x13765cd81e8898b 0x7a2271ccf703d1) (w 0x37440f444e996fa 0x14266c081e889df 0x7a2289c91503d1 0xae4713451b910a))) (q (q (w 0x154671781e88a7b 0x7a22c0c2b91b69 0x2b140f4458d9c0a 0x178670881e88b27) (w 0x7a2300ced503d1 0xae4712455d8aba 0x18463d081e88c07 0x7a2314ca6f03d1)) (q (w 0x2dc40f446558cae 0x1a2675f81e88caf 0x7a234dc2b91e9d 0x327c0f446a7984a) (w 0x1c2e65781e88dd3 0x7a2387ca3d03d1 0x28940f44741945a 0x1dc66a981e88eaf)))) (q (q (q (w 0x7a23c6cd4f03d1 0xae40a2456f8ade 0xb1e16381e8828b 0x7a23d0cbcd03d1) (w 0xd4c0f447a59a8a 0xea615c83a886a7 0x7a234cc69903d1 0x28fc0f441f383e6)) (q (w 0xae615c8dea8f63 0x7a23e8ce7703d1 0x2c140f447d59aba 0x201674881e88fff) (w 0x7a2409cd6f03d1 0x390c0f445bd8b7a 0xbf617e81e8902b 0x7a22a3c54703d1))) (q (q (w 0x17f40f443bd877a 0x186e30d81e88bfb 0x7a2343c68703d1 0x448e41e9856e) (w 0x2f7401942b7924a 0x156475c403384f6 0x8f611e801c9037 0x10c603f83b70861)) (q (w 0x106a419c1810585 0x12a42448edb0c62 0x3b43f8441b894a 0x145434b448981e6) (w 0x3a242b2483d8a16 0x215631a85788acb 0x40bc604804b0d7d 0x1b7c49c8a330cfa))))) (q (q (q (q (w 0x21f67d08c0890f3 0x27fc51a88550949 0x172c3f3877d0f02 0x3af443c89330b22) (w 0x246406c8a3102fe 0x6a413184f30a2e 0xc344498379140e 0x21561ac8001125a)) (q (w 0xafc1608c690f0d 0xa7c49787851092 0x172c57a82370d16 0x281c131887d1266) (w 0x449686df06f2 0x1e1e1ac89d91272 0x33c06c80091231 0x98c42a87e70f0e))) (q (q (w 0x224c1bc8a070352 0x1b7c000892d061a 0x98c06c8b248013 0x18d425380448f0f) (w 0x24cc2c885cb0af2 0x224c000892d0a7a 0x28d43be89ff0766 0x12a448c45798f02)) (q (w 0x21e42bc84f30a2e 0x281c0d4826306b2 0x24b4186889306f2 0x27fc3c383b30002) (w 0x98c14f82e30efa 0x224c1bc8a070352 0x15e6000892d061a 0x15e43be8a4d0011)))) (q (q (q (w 0x6a4131829f05c6 0xc344498379140e 0x41a004c001125a 0x24b418688930352) (w 0x98c1bc8a070002 0x15e606a8d2e820f 0x106a080c10105c5 0x27fc4cd87371aea)) (q (w 0x13f4171877d0f06 0x28c40c184d51256 0x6a4269891901b2 0xc344498001125a) (w 0xa7c0048937020e 0x261bc8a0704c6 0x1f9a083c0d5141d 0x290c499441b9132))) (q (q (w 0x6bc12d8a2a8f0f 0x82419781ec8fcf 0x11453180d91d32 0x24bc26a892b02be) (w 0x7b61b5829f11ee 0x82615b80031259 0x366a42ac5c91529 0x1c4057446388c6)) (q (w 0x234087840090f3 0xd440aa8151104a 0xd4632f8fab1686 0x2206156834905ad) (w 0x2d2442c1691ff1 0x10d40b982450496 0x223625085629117 0x2256229845d1fd9)))))) (q (q (q (q (q (w 0x218a44bc65d1991 0x59c22e88951cd2 0x1a1c2bd84349133 0x16ac77d8afa8af7) (w 0xf4e27f83d28d0f 0x227627084211049 0xb36526899b0599 0x39f2450cc9511d5)) (q (w 0x43c3f648a382d2 0xb6001802c914f 0xb52458c5f11949 0x310c63848b58c86) (w 0x27d245bc20d10c6 0x11d2461ca4d13fe 0x2b422180930112 0x59403d8c6700de))) (q (q (w 0x3adc1b08d4a8887 0x110c3f88489021e 0x449a444382ca 0x64c2b348d1925a) (w 0x23ae3718a8c91b7 0x1e043fe8a3515bd 0x1e061b58b010b96 0x1ff60d4836b0ff9)) (q (w 0x24e245ac0cf1169 0x243c348ef8b12 0x95c7c1478791c2 0xebc2328e4a91f3) (w 0xeec249821d0b02 0x16060738616875f 0xb0c59b80cf1a6d 0x124c248821c8c2f)))) (q (q (q (w 0x101c03688a491fb 0x24561c882f091ff 0x184e483861315b5 0xfd4024804705f1) (w 0x2cb404d8214927f 0x25162f1853508a2 0x159a02ac05500ad 0xcc202bc5b70332)) (q (w 0x21cc21c495189e6 0x270c4c88c9d0982 0x21ce31f8cc68873 0x26821d7c491075d) (w 0xeae33989ef0756 0x19346c389150de5 0x157c31386230c7e 0x142c214818c922b))) (q (q (w 0x636322870b0a2a 0x256e6a085e310e5 0xf8a02ac055127d 0x356402a493f92b6) (w 0x256e548864d0776 0x36fa4b2c06d0dd1 0xa4c03583f500a2 0x227c0d4858f10c6)) (q (w 0x24d4267894312ca 0x30bc4a683bb0992 0x2232028c4d311aa 0x184c00a496781ce) (w 0x25ac4b3831311fe 0x235402889d7081e 0x1274009800d12b6 0x356426484d3126a))))) (q (q (q (q (w 0x19141dd85671b42 0x251441240519522 0x103c4b5893f0c26 0x243a309c645126a) (w 0x16362c6862901c2 0x3a240958fab0aa1 0x1546487854701c2 0x5841298c8910c5)) (q (w 0x1a5441d879f070e 0x3c07482d7065a 0x23542c6889f0aa2 0x12744eb815f0c26) (w 0x30bc6ac80570992 0x159c2d3864d1b42 0x134c4a180510656 0x2a4432583bb099e))) (q (q (w 0x130c3d08faa801f 0x9042a3416185f6 0x93c67088628987 0xe240d4862b0b1e) (w 0x227c1a7838d0716 0x1e84074830705ae 0x58446a84c3121e 0x133c4a18051001e)) (q (w 0x30bc4a683bb1ab2 0x193426984c9126a 0x37ec1de400f9522 0x1aec674896a80a3) (w 0x3841968e89113a 0x1914195890f0a8e 0x2d8c44f40e98c96 0x23b43f789650e72)))) (q (q (q (w 0x1af44b5840f0a86 0x24d46ac88d501d2 0x185422986450992 0x218c0ae85670c3a) (w 0x14426784d31286 0x192c007847f08ca 0x1fba074c3bb1522 0x5740b0c543188e)) (q (w 0x15440f9889f00ca 0x1884431805101d2 0x114c23f846507e6 0x2a442b3864b001e) (w 0xeec26984cf1286 0x337c47e8580801f 0x146269847108ca 0x1a3a074c15f1c41))) (q (q (w 0x3a44b587a50ce2 0x57c2a087e51336 0x13cc2558c9713ae 0x134c2678943093a) (w 0x124c02a890e81d3 0xaac0738da30c82 0x1442af85a701d2 0xeec007819d09a6)) (q (w 0x22f413e862681d3 0xaac5ec82fb0caa 0xbc46c3862683e7 0x2a409c424f917a) (w 0x39c403b80ab0186 0x189c49f8d8707ea 0x132426783bb122a 0x1de269890f0c7e)))))))) (q (q (q (q (q (q (q (w 0x2ae73880c31d75 0x18fc1248d87042a 0x28ec0e680aa8187 0x18b437986b90bca) (w 0x93c16480770186 0x134c02a890f01c2 0x1a2c1dd8057099e 0x19141558bd9033a)) (q (w 0x3a431f855b03e6 0x146007819300a2 0x94422883d5039d 0x257c6d4809b0c3e) (w 0x157c4158df7104a 0x64c38585e5110e 0x25ac1dd8057001e 0x24d402888d5081e))) (q (q (w 0x3a2203bc4d30992 0x39c03b863f031a 0x103c4b583bb00ae 0x132449a805111aa) (w 0x1ce438b407789a6 0x4543f783c70157 0xf5405540c38a82 0x12f4487821d0fae)) (q (w 0x356c24184931056 0x30c2798da31d12 0x3c1dd819d01ce 0x133c4a184c9126a) (w 0x6a448440ab89a6 0x327455a40c38342 0x111431385a70186 0x209404a81530a3a)))) (q (q (q (w 0x43c339832b0a2a 0x32244b584930e02 0xa4c4f0887f161a 0x2ac0ac815d10c6) (w 0x1dc47680e70482 0x23540078193113e 0x132449a83bb00a2 0x14626984cf1286)) (q (w 0x1ce43f7815d169d 0x14423f886316c6 0x250c0078193113e 0x23f44a884cf09a6) (w 0x3e028847108ca 0x145c6d182cf0d51 0x3c642af86450c96 0xeec00789690b66))) (q (q (w 0x179c313400f89a6 0x1262028cbdd04fa 0x1444eb807782be 0x142c28a8cdf104a) (w 0x133c4a1849d0ab6 0x134c28b896909e6 0x1460bf832d001e 0x1de432f8ac111a9)) (q (w 0x33a441d865112d6 0xd8c0af8f470642 0x5fc196896913ae 0x316c43140ab8456) (w 0x1b5c4b58ce902ba 0x20945ee827d1afe 0x142c098813719be 0x2ac061c32d09e6))))) (q (q (q (q (w 0x1442af882b0b4e 0x133c4a1849d0776 0x145c4b484ab09e6 0xd8a028c00f09a6) (w 0x99c342882b0186 0x8ac028864509ca 0x145c4b484cf1286 0x250a028c00f09a6)) (q (w 0x3d1a055c9690186 0x275c061c15f17c2 0x36842b385a70156 0x250c24e83bb00a2) (w 0x145c4b484f3099e 0x30a028c00f09a6 0x13845d840ab8b4e 0x30e36b8cd30d7a))) (q (q (w 0x32241ca889b0621 0x218c412821b0526 0x114c0ac815d0a16 0x25ac339899f1342) (w 0x16dc05588ed0186 0x2a442b386450b4e 0x250c1dd8d591b42 0x145c4b484f3099e)) (q (w 0x146028800f09a6 0x86c1498c6f033d 0x337c0ac815d10c6 0x10dc50240ab904a) (w 0x1d8c0cf899112c2 0xa3c3f1824309a2 0x2b644f783330676 0x2ac67483ab0a82)))) (q (q (q (w 0x5fc4ab890d0bf2 0x20942198cdf0ce6 0x57405988628187 0x8b41d5844f02b2) (w 0x209406182251d36 0x25ac285851519be 0x3a8441240e989e6 0x250c074850b0a2a)) (q (w 0x3c2648935099e 0x144269851712d2 0x275c19b807681d3 0x25a4028817f01d2) (w 0x250c24e84f30a2e 0x14600784d3099e 0x2daa03bc3370931 0x20ec2a18ed908ae))) (q (q (w 0x1b443bb87791416 0x81c1c340e98402 0x293450587970a86 0x1741f241158eee) (w 0x18e406a8709097a 0xff408a82bd0586 0x1760af8437066e 0x34cc16180d51c3d)) (q (w 0x1e7c39c8779186a 0x17422b85430fde 0x57c21b833701d2 0x3a2441588fc80bb) (w 0x3a602883bb1b46 0x322208ac0df1911 0x45608a8da30926 0x13dc27f805d10c6)))))) (q (q (q (q (q (w 0x255c48685f900ee 0x57c02884c9126a 0x3c26784d31286 0x1dda02ec49d13ae) (w 0x3a406782c3156e 0x57c19b845308ca 0x133c4a1849d13ae 0x2cba03bc00f09a6)) (q (w 0xaf430b86330c96 0x3c1dd8a4d1336 0xe1c129805c8263 0xcdc03b81310f2e) (w 0x12744eb815f001e 0x17626784d31286 0xea403bcfab105d 0x83c354803511aa))) (q (q (w 0x25344b586451d12 0x16cc0a28dd30abe 0xeec4eb805d12d2 0x13242698935093a) (w 0x1760bf8051001e 0xe72098c6e31f45 0x4be1808397025e 0xe6c4318133162d)) (q (w 0x4140ac815d00b6 0xb0c3bb87370ada 0x15ac081418d819e 0xb0419687770e6e) (w 0x4bc46a829f031a 0x21dc1d78da3019e 0x1440bf84cf1286 0xa3c0ca800f09a6)))) (q (q (q (w 0x3f840e5412f80ba 0x20ac042418d851e 0x72e088813f1d76 0x94430c84ed07e9) (w 0xe340e58215012e 0x59c533818d03d6 0x1b5c71f890f176e 0x3cdc0ca828f025e)) (q (w 0x17426484cf03a2 0x4be26983bb00a2 0x337c0b38113027d 0x243c56a831100aa) (w 0x8941d482b91c7e 0x16dc2af864d0c7e 0xeec028812f033e 0x636269800f00ba))) (q (q (w 0x2e1439c84371d09 0x13dc27f87d70156 0x334c4b580c30976 0x2b1c1fa83c71a82) (w 0x1244415843308ca 0x3a2407486410906 0xd40cd802b1b46 0x227c0c6800d0036)) (q (w 0x1740988969025e 0x255c48683bb02fe 0x134c49a84cf1286 0x176028800f0992) (w 0x114c23f866b1a0d 0x2ae31288d500aa 0x218c23f82930229 0x133c269894302ba))))) (q (q (q (q (w 0x2ac48740c380a2 0x253449a80df01ca 0x250c061889f019e 0x30bc6ac84c9099e) (w 0x1745488e890c9a 0x2ae26980510776 0x3a619b83b50205 0x2ac4eb811582be)) (q (w 0x250c4ab890d093a 0x3c2648935099e 0x3c644b48c2f129a 0x2a4474480cf09a6) (w 0x2ae02883bb00ba 0x243424e80e913ad 0x24d4267894312ae 0x30bc4a6800f0992))) (q (q (w 0x33c2698f1912d2 0xeec02e8a911d12 0x38fc2be40e980a2 0x134c18082f11506) (w 0x144548864d1ab2 0x2ac14783bb00ba 0x40c0d08cbc825f 0x38fc0728bb703ee)) (q (w 0xa3c09788d5053e 0x33c269800f01d2 0xeec02e8a911d12 0x3e05581d100a2) (w 0x3c0af80c311d9 0x3e26984cf1286 0x146476815f13f5 0x67c7068c2f1299)))) (q (q (q (w 0x24d40078963113e 0x270c50c405d8992 0x1dbc42640ab9322 0x156c2e586510156) (w 0x5144b8894d0cce 0x4cc0bf839b0dde 0x17414680ad03ee 0x3cc02984eb11aa)) (q (w 0x25ac0a680e702a6 0x22dc5ce81131b46 0x397c035869711fa 0x3c4b1800d011a) (w 0x218c29c805102b2 0x132449a89fb02ba 0x1fb462b817680a7 0x14c23388a480bb))) (q (q (w 0x258c1dd805d00d6 0x218c0288159001e 0x1f72029c9fb02ba 0x44422281390152) (w 0x322448b8bb3068a 0x20f42598467012a 0x1440ac800f00a6 0x14e4fd815d10c6)) (q (w 0x2d45d984450fb9 0x254233805102b2 0x3c0298e3f107a 0x1764fd815d10c6) (w 0x4dc5b386ef0735 0x25402e80330166 0x38fc41e851708ce 0x218c02980df021e))))))) (q (q (q (q (q (q (w 0x1444fd853902ba 0x25aa019c00f02b2 0x25446a8e0d16ce 0x15644a6889b021e) (w 0x145428b89351556 0x1fb471f84c9107a 0x27c038806b171e 0x14600789630776)) (q (w 0x3c4b1845d02c1 0x250c431805b0066 0x33f2028c051099e 0x164417a88d50352) (w 0x1245db8861062a 0x4c035804700da 0x4e476805b12c6 0x11e47683370785))) (q (q (w 0xcdc0238a0d171d 0x16c279851712d2 0x4c487404791da 0x11c71f8e8901ca) (w 0x258c1dd84cf1286 0x193431f8033001e 0x2aaa009c559129a 0x2edc71f85150a2e)) (q (w 0xac117819f03a2 0xeec0098a910abe 0x37f40f84013801e 0x11e00783bb11b6) (w 0x14e2ad8dfd0989 0x14c2b3817f19f5 0x11c44f82690b22 0x2aac023c559129a)))) (q (q (q (w 0x38fc15785150a2e 0xcc00789630776 0x4c07388ed00b6 0x2aac326804680a7) (w 0x258c1dd85150a2e 0x23b402d8033001e 0x2372023c01301ce 0x162c431894d0b22)) (q (w 0x1240bf85a7176e 0x157c2b7864100d6 0x3a246d187d11522 0xfb44a18053008e) (w 0x39c4b183bb099e 0x142009c00f0026 0x20f2009c01302ce 0x193c38582c70852))) (q (q (w 0xb4c0cc86490c9a 0x39c12082d90e82 0x368c2158352808f 0x3c24987b101c2) (w 0x1d343b88aaa80a3 0x157c028890f07b6 0x4c1dd85590ade 0x11c4b54051801e)) (q (w 0x227c028894d1c1a 0x325c46a80130dd2 0x24d2023c00f12c6 0x11e02380518992) (w 0x1f5c1968dcb113d 0x205425f82d30326 0xcc43278483095e 0x23b400789630066))))) (q (q (q (q (w 0xf1c2648935008e 0xd740e28c3680a7 0x2aac34b85a71e52 0xfd43a6855f08a6) (w 0x1e6c40e80130776 0x3c4b180331566 0x227c196804711da 0x204c1698193121e)) (q (w 0x124c24884af102a 0x14c320864f0c96 0xcb43f540538662 0x86202ec2ab05a6) (w 0xb4c0bf829d1cc2 0x6a46f8832d05b2 0x157c0bc88ba813f 0x25344b585591b52))) (q (q (w 0x17446a809f1a32 0x14c27980330776 0x258c02388ed04d2 0x39c2678943001e) (w 0x1d5c2158aac808f 0x14c023889f11b6 0x11e009800f0776 0x37f4029c4b305ad)) (q (w 0x1a84029405d8856 0x2a44326805d00a7 0x3c1dd819311b6 0x37f407382d680bb) (w 0x14e215800f00a6 0x14c0cc85170b8d 0x2a42029c42b001e 0x20f204fc64d058a)))) (q (q (q (w 0x1d644d2886308ce 0x13cc22985450fde 0x258c4a1894d0b22 0xf5444d87ec8153) (w 0xf1c36588d5107a 0x164449a80a907ea 0x5fc0ce894d0992 0x14c2af85670ab2)) (q (w 0x3c4b183bb013e 0x133c02380130066 0x38aa029c05d113e 0x3eac738405d8b96) (w 0x67404fc1e10342 0x2acc19682d702fe 0x1644476831304d2 0x1cd45d1889f129a))) (q (q (w 0x982054c7370f3a 0x7840f182a51242 0x6a40bf82e31ce6 0x90446a82d71626) (w 0x264c5d180a905f6 0x255c486872f0e6a 0x2a644f894d0b22 0x2bac00582a71671)) (q (w 0xbec46a81a90206 0x32b4241890d093a 0x1f5c3ac809e8017 0x9a41898591097a) (w 0x120c054800b11da 0x132449a894d0c82 0x258c44f8033008e 0xb5c0ce817f001e)))))) (q (q (q (q (q (w 0x14c0738da30c9e 0x40c7858e1a813f 0x1e543cc89911562 0x9a404f832d1566) (w 0x2a4656800b11da 0x243424e894d0b22 0x132449a80470066 0x193c320800f12c6)) (q (w 0x227c02980e71b46 0x1d3422088fc8017 0x1f441ed8ec307ea 0x124c320800f0776) (w 0x2c0c98a90808f 0x39c6d18e89008e 0x2e02980130776 0x11e0818cad0f75))) (q (q (w 0x21cc22384410fb9 0x4c1dd8aab1bee 0x3c41e8515001e 0x156402e894c80a7) (w 0xcc4b183bb1556 0x25ac279896913f6 0x14e28a800f00a6 0x27e431872d02ed)) (q (w 0x1f8c054c04711d1 0x12ec3eb89910e72 0xf146d1889f0906 0xf6c71f87ed01ca) (w 0x1564555874d078e 0xcc4ab890d0776 0x25a400789630026 0x14c26489350016)))) (q (q (q (w 0x26c470440ad93f6 0x3dcc3f140b3808e 0x120c05988e907fa 0x13fc27b80e51b46) (w 0x25a40198957121a 0x132449a800f12c6 0x2b44a689fb00a6 0x2ce00d800b113e)) (q (w 0x1b4419d88f91d29 0x1de459b881d195a 0x1fbc3f287e90e72 0x10dc2c888e91496) (w 0x1cd45d181aa8187 0x27a06fc0470e12 0x2cdc4d2832d066e 0x23a43f787e50eb2))) (q (q (w 0x3400d80b301be 0x227c2c88957121a 0x2b44a6800f12c6 0x14c4b489fb086e) (w 0x362a00dc0330016 0x24d44fd89690066 0x1eac061409f8992 0x255c4868975008e)) (q (w 0x2c4fd89690066 0x25340078963113e 0x1d92059c09f015a 0x79c368833b04ae) (w 0x18c5268ba30586 0x1c24398873501aa 0x12ea061c437008e 0xf244c887f9107e))))) (q (q (q (q (w 0xff43f180df8b9a 0x1fb401e80c311d2 0x27c05984ff1c7e 0xcc4ab890d0036) (w 0x132449a89fb12d2 0x227c2c8800b00a6 0x2b44a6800f12c6 0x2e5c15d81da8037)) (q (w 0xff427f85a90d2a 0x1cf4085409f9496 0x137c34983a5063a 0x27c24584f70cea) (w 0x2644656804701be 0x1f943f187391336 0x27e0c185910fde 0xafc2d380cf0ac9))) (q (q (w 0x12f2059c2a11262 0x30e2c888650c6a 0x30c3b283330165 0x29344cd89910ff2) (w 0x23a402387310e5e 0x6c0bf8181013e 0x255c48683bb113e 0x258c4b4800b0066)) (q (w 0x2b44a689fb001e 0x6e02984c9126a 0x26bc2fd86ad0ddd 0x15b4081832d0e6e) (w 0x3943f6841111aa 0x266c52788ed1c7e 0x14e40198957149a 0x27ec0058969001e)))) (q (q (q (w 0xeec74480cf0036 0x33c0198be300a6 0xeec0bf8a911d12 0xf8c3ee409f80a6) (w 0x3c55683ff0846 0x40347d580288167 0xeec18080b30abe 0x6c05684c90026)) (q (w 0x2b5c80680768167 0x1de00d83bb0abe 0x33c71f8fb7121d 0x23b419b83290586) (w 0x243400789630166 0x25a44fd800b12ae 0x169c04f801b00a6 0xc6c59a40b380ee))) (q (q (w 0x18cc4b5870719e2 0xb0c15e8e0301aa 0x23b419b8329109a 0xf420881bb01e6) (w 0x243403b85a70166 0x6c007896312ae 0x25a404f89fb086e 0x6e019800b00a6)) (q (w 0x15b43bb80d50645 0xdfa03bc4371582 0x2ce39b8a0b15d6 0xb8c160823f0af1) (w 0x2cc3c18777137a 0x10dc03b83330676 0x33c50a4077853e 0x120c1718da30efa))))))))) (q (q (q (q (q (q (q (q (w 0xa7c03b8fd90362 0x258c04f801b11aa 0xcc4ab890d001e 0x25344fd800b12d2) (w 0x14c2648935015a 0x2b944b080b28037 0x1de06a898280a7 0xf1c3ee84530e65)) (q (w 0x354009803300ee 0x368a03bc00b13f6 0x47404fce030c9e 0x379438f8e3d0382) (w 0x243c33e800f1f56 0x2b600d85171c7e 0x2862028c07700a1 0x145c00d40778b96))) (q (q (w 0x25ac6bc801a8167 0x1c1439f810c8187 0xd944858f2d091a 0x5ec4c9829f132e) (w 0x1e744ae872f1322 0x40c3988a4d0e6e 0x171436e831481bf 0x3941268da31d12)) (q (w 0xeec7d5871f1bca 0x6c33e80b30016 0x37c46a896b01c3 0x5144a680c311da) (w 0x14426489350036 0x24344ab80330016 0x1cbc4c889c300ee 0x3c4b180330206)))) (q (q (q (w 0x132449a8145129a 0x141203bc01b0016 0x2b9474588471d06 0x2ac25e8d4d0fc6) (w 0x23fa061cff30b96 0x16c2074c3bb0dba 0x9a4407860b066a 0x227c2c880471566)) (q (w 0x114c34e869701d2 0x3a2c6f6854310c6 0x27ec3458033121a 0x5144a6800f12c6) (w 0x6c00584c9126a 0x20643f1872f0f2a 0x1e4c19a8548808f 0x235407d803d0e0e))) (q (q (w 0x344028879501c2 0x25ac6bc88ed0926 0x33c6d184830186 0x24d40a2894d0166) (w 0xcc4fd868b0992 0x3c4b1890d12ae 0x6c0058077093a 0x218c7a681b281d3)) (q (w 0x11d414f8d2b0b4e 0x38421488d51d96 0x292c38384130d2e 0x12fc70483cb0132) (w 0x3a44c9899102f6 0x191c32080d100a2 0x25ac6bc88ed0922 0x33c6d184830186))))) (q (q (q (q (w 0x24d40a2894d0166 0xcc4fd868b0992 0x3c4b1890d12ae 0x6c0058077093a) (w 0x3842e486c481c3 0x191c24180c312d6 0x1dc0678da30c82 0x255c486849d0166)) (q (w 0x258c4fd868b0066 0x2c0a2894d001e 0x1de26489350036 0x11a070c4670d2d) (w 0x3a2432086c50b92 0xeec08180cf1b46 0x38fc476872f0066 0x6c1c9867d0a2e))) (q (q (w 0x82c60d8862808f 0x11c37b8af51bda 0x3c4b189fb0a72 0x6c28b87e300ee) (w 0x1fb40488898808f 0x5c426c869717ca 0x218c22a88230d3a 0xd642a08ded0a86)) (q (w 0x1f8c02385171c7e 0xcc4ab890d093a 0x258c4fd868b0026 0x11e03b801b001e) (w 0x258c6bc873b12d5 0x2c0a2894d001e 0x11c26489350036 0x394126809e81d3)))) (q (q (q (w 0x1dc6f280ad0e3e 0x1cec4b5867d0166 0x6c0a2894d008e 0x258c00584c9126a) (w 0x21543624077801e 0x292c13283350b5a 0x1c24697864107fa 0x33c06881b11b46)) (q (w 0x26f41718d2b06ca 0x27e7f9829f01be 0x19f404f807711a9 0x2cc0bd873b12d6) (w 0x1440198957121a 0x2534007896313f6 0x132449a801b028a 0x23b402389911326))) (q (q (w 0xe9a023c00b01d2 0x1ce425e81030906 0x255c52585430fde 0x1c2400789630066) (w 0x25844868051074a 0x24d400d8145129a 0x5ec00589fb0992 0x2e26489351322)) (q (w 0x1a7428284d90d2d 0x1114345800f093a 0x218c22984550fba 0x15047458ded0a86) (w 0x6c023800b0fc6 0x255c019801313f6 0x2e0078963121a 0xb5a009c6d51b61)))))) (q (q (q (q (q (w 0x66416b4033832e 0x14636d83de808f 0x40ca03bc4d3113d 0x27e345889f0236) (w 0x99415e82210c15 0x133444f40ad866a 0x224404f802d1126 0x26341af407780ee)) (q (w 0x1abc7688633065a 0x1ec0718142813f 0x18bc3d483cc8167 0x37e65c86b10e52) (w 0xb5a072ccab0ac1 0x3c426340e9833a 0xb5a078c665092e 0x1a040f4410b96de))) (q (q (w 0x1b841af86aa821b 0x28405183868237 0x28e292846a8143 0x1c42097c5bf0d2d) (w 0x350c32f85ef0bd2 0x1c3c19e890e8263 0x291c1558a59086a 0x38c17e41339f5a)) (q (w 0x243a099c1331f56 0x4de03b806f00d2 0x3e607c81c11b99 0x172c3fc89c306f9) (w 0x5de33a8ce282c3 0x231a0bcc47f1d35 0xc49c418d9a16 0x364003419b9252)))) (q (q (q (w 0x27fc4cd8980800f 0x215c00188588357 0x100c24482f28367 0xd7c17f86590556) (w 0x8640b08750838b 0x2b620b0c36b0b22 0x14460484f30ce2 0x5fc0b089330db6)) (q (w 0xdac0af80010412 0x1914352416183a2 0x72e2d986db0ac2 0x26d456f41cf86be) (w 0x24cc2c885cb0ffa 0x180a0edc001125a 0x314c0e5887d10d6 0x74419686db0002))) (q (q (w 0x35403185da83c7 0x246428b853c83cf 0xb0a0f5c1d101b2 0x24ac0f8c15f1fb6) (w 0x7ce0f581e309aa 0x7740ea8d390c45 0x230c48083ef0ff6 0xecc25885551232)) (q (w 0x1442b3856109e6 0x7ac0f9817f0b66 0x1b6c000892d03c6 0x74426a892b02be) (w 0x5820e7c1cf00a3 0x3c28d893906be 0x23240d484d51256 0x24b436d8051064e))))) (q (q (q (q (w 0x1da028c1cf0002 0x37142af41618326 0x191433f869f1bc2 0x35ca0e7c5b30db6) (w 0x157c6a4863f03de 0x1b6c21284211e32 0x143466141d58b66 0x73c4d681d5069a)) (q (w 0x1e1c02880770db6 0x241ab40518bf2 0x7561348b5c839f 0x29ec41a818103e1) (w 0x75422a875d1846 0x9a42c884fb09ea 0x75606c85cb02be 0x7540eec30b1611))) (q (q (w 0x172c02281c501b2 0x23dc4978a5f1272 0x24cc03b8001125a 0x73c470815f00a2) (w 0x57c06c81dc838b 0x172c0e788e1008a 0x449680511266 0x1dc0ea804483c7)) (q (w 0x24bc47b8001125a 0x24cc0e788e103c6 0x40bc04441e380a2 0x1e7c559832d13d6) (w 0x14449980771042 0x1b1c0e788e102be 0x2acc461879683d7 0x287c4e3832d09e6)))) (q (q (q (w 0x172435e41ef8d8e 0x7ac0f785a70c16 0x19f4363804501b2 0x71417f81e31272) (w 0x4496859102be 0x2384028893304d2 0x71c32c8077039e 0x28cc187866e838b)) (q (w 0x6a40ed89390d8e 0x232403b8001125a 0x73c4708051038a 0xedc1648566838f) (w 0x241c34b804b0b7e 0x1b1c337902f1aee 0x76c49c8a33038e 0x23840e288c90352))) (q (q (w 0x44968077039e 0x21b434b404b80a2 0x194c33e902f120e 0x71e02881c58d8e) (w 0x1d5c24383f10ac5 0xd7c02580c50326 0x7b473788c88327 0x21620edc001125a)) (q (w 0x394c6c482530ba6 0x37a0f1c36b02be 0x2b243fc8821015a 0x1e5c3cf89c3149a) (w 0x1e040d081e30f2a 0x1f9c1b585cb125e 0x172c65d815f053e 0x24ac0af819306d6))))))) (q (q (q (q (q (q (w 0x73c470804b09aa 0x449680511266 0x76c33681c71272 0x24e40c981cf11c2) (w 0x144499804b038e 0x110c06082f2815b 0x2a0c52384890fda 0xe1c658825310b2)) (q (w 0x2324182865902be 0x238426a892b015a 0x144499804b039e 0x38e427981dc8183) (w 0xc1432c88ab036a 0x19e42a140df80ea 0xdb477c880f03ba 0x216422e826d1b12))) (q (q (w 0x1a2c060833501be 0x11406c815f0b96 0x135449580ad1192 0x24e40c981cf11c2) (w 0x144499804b038e 0x2c9c4978001125a 0x1354495815f008a 0x12e0c981cf11c2)) (q (w 0xb2028c1fd00ed 0x2c49240ad9352 0x37e1e4901c8183 0x64e37586d3128d) (w 0xb5a0e3c1f900ed 0x9743b241cf81c6 0x3be41c1838706ce 0x23480941db8dfa)))) (q (q (q (w 0x420f1c15502a2 0x31b405b84e70842 0xe341c881430272 0x6d421a41eb80f6) (w 0x7b67d682ab05e2 0x3a1a0f7c071028d 0x3eb44fe41f18556 0x250a0f8c2ab03e2)) (q (w 0x57c0f881f38782 0xaac174850883e3 0x10d401941f99f26 0xbfc4a140338e16) (w 0x197c15581f905e2 0x1c2c0c5865683f3 0x3eb40f682f1036a 0x32220f6c65f0556))) (q (q (w 0x36ec45e85e105fe 0x643f686d50902 0x7f60f6865f0556 0x4c45189070021) (w 0x154a100c5270daa 0x866008842708de 0x36ec10c85ef0065 0x3a2019c0e30a4e)) (q (w 0x7bc14c40e981c6 0x10d404d8251150a 0x131204dc6b701d2 0x10a43858435032e) (w 0xcc1bc80e30136 0x56429382011686 0xec03888628067 0x2040a182c90772))))) (q (q (q (q (w 0xba40198011084e 0x38c0f682ab05fe 0x3b40fe82011686 0x7e4293865f01e6) (w 0x5640ad815f03e2 0x3cc07681fd0a12 0x57c0f881f90556 0x12da019cbd902b6)) (q (w 0x53400a812308ee 0x18f427880491842 0x4e201dc08d0c82 0x20603d843b028e) (w 0x216a04dc049096d 0x57c0f940e982be 0xac6b682f08247 0xb4c16a807b086a))) (q (q (w 0x250c7c9865901c6 0x56c074812302be 0x3382015c1590556 0x3eaa091c09308fa) (w 0x4e6122812309aa 0xbc432c85091f55 0x20209cc2ab0272 0x309c76f408181c6)) (q (w 0x3eac3f680010cb2 0x3cc15584350102 0xac0ac813901da 0x3b428480188103) (w 0xaac040815b01e6 0x56c1e088628033 0x641e040818032 0x36b403f84b68273)))) (q (q (q (w 0x2344088c1b1a26 0x1fc41241438902 0x19040e684f11a42 0xbbc61081330c7a) (w 0x50c240840b0d4e 0x261c091890e8287 0x4cc32081cd1b0e 0x1ffc20586a705de)) (q (w 0x222c3a041238286 0x102c1778d130076 0x48c046814f1fa2 0xac00c80810272) (w 0x39c23a401982b2 0xbfc26588631cf6 0x82c288815b0032 0x2d6c2df88268057))) (q (q (w 0x301c6d581c10d2e 0xd7c73d80e7161a 0x229a01dc0f30a22 0x16f4262813d0062) (w 0xc6288835f0ffe 0xec29080f916b1 0xc6155803101e6 0x541d685211441)) (q (w 0x15740088aa3002e 0x11a4323867f0b72 0xc4344811b0dc2 0x3eb40ac83790056) (w 0xae288801905fe 0x78c60d835b0165 0x2cc04d890e8063 0x36b403f8d21086a)))))) (q (q (q (q (q (w 0xbe46108d9f0062 0x852018c4810556 0x2044545807f1a42 0x78c04680311b5a) (w 0x1204059890f1f56 0x343c03f8dac8063 0x120421a8add0126 0x3eac74e8a5a8077)) (q (w 0x367c6d68c21012a 0x4f2040c4810a1e 0xc404dc10f01ba 0x56c431803b0102) (w 0xc60ac801905fe 0x2bc6d28071080d 0x28c0a9810f0252 0xee23e8525012a))) (q (q (w 0x43c0a488790801 0x1fc72f87ff0276 0xec28386970aa6 0x1bc40ac847d0ef6) (w 0xac00c82ff0062 0xbfc43183790066 0x57c4a1815b0032 0x1a5a00cc01905fe)) (q (w 0x1122015c5290a5e 0x39450140318a2e 0x1f7c1d887ed0b66 0xee23d84628067) (w 0x462040c0011fed 0x3dc24440b3856a 0x39e32f890681cb 0xb2074c15b01d1)))) (q (q (q (w 0x5ac533411995fe 0x48e0b28e5e8237 0xb2094c65d13a1 0x328c01640cb8196) (w 0x4e623c83168267 0x28a09dc6db10f9 0x340401640a382da 0x50e54b802c827b)) (q (w 0x20b20a3c4090059 0x164447c41498b2e 0x5b60b38bb2829f 0x1a1a0cbc3370599) (w 0x14b45a141c18b2e 0x7b6723802c83c7 0x15ea0f7c16b162d 0x5ac5ba41f182ca))) (q (q (w 0x31e0af80c683e7 0x1da0fcc28100ed 0xa1403b41fd8506 0x62e0c580768403) (w 0x1da10cc27500ed 0xa3c03b421b851a 0x8861828076843b 0x1da116c30d00ed)) (q (w 0xc1c03b423f8602 0x93e14880768487 0x1da130c27900ed 0x1d403b426784ee) (w 0x1be037807680eb 0x1da034c06900ed 0x3eb403b406d80da 0x6d60da807684eb))))) (q (q (q (q (w 0x1da0dbc1b700ed 0x6fc03b41b98372 0x6f60de8076837f 0x1da0c7c18f00ed) (w 0x1cc03b4195832a 0x6ee0dd807680e7 0x1da062c0c500ed 0x7ec03b41f583ea)) (q (w 0x1de0fb807683f7 0x7320e4c1d10391 0x7440cf41cd83a2 0x7de0e88294833f) (w 0xa5a13bc1d10625 0x744188427983a2 0x7460e8830e84fb 0x1612061c02d0185))) (q (q (w 0xec43f685dd075a 0x6d45ee42818fc2 0x3dc17783950507 0x8fc1ce4285847e) (w 0xa02147c21d051b 0x10341a142818cb6 0x1f0477b8fcc8523 0x19ba14ac0331aae)) (q (w 0x1f6214bc6590442 0xa464878291052a 0x33a4067832d05a5 0xbfc2c487e10266) (w 0xcc27e82910556 0xd0c3ec815f0fda 0xa5626a87f7081a 0x12fc63d84150131)))) (q (q (q (w 0x1f2c3eb87ef015a 0x3d2c67280d301ae 0x57c6c584850406 0x1f842c480c50533) (w 0x1f6414a87f3041e 0xe8426a87f70686 0x1fb4019840d0f7a 0x15dc00087f50522)) (q (w 0x33bc3f84033921e 0xa043f040338066 0x93c0b98c2c8503 0x317c4ac429180f6) (w 0x131a14ac0f71c06 0xedc31f8c6307ce 0xefc64585670ac2 0x382c1af42a58ace))) (q (q (w 0xd0c47342b58e72 0x98410a42b992ae 0x26e451b42018402 0xaee27e8f4684c3) (w 0x3ed215eca7d0f25 0xa6a162c195077e 0x16fc5c6429b8d92 0xb3604681cc858f)) (q (w 0xb3e15689170729 0xca14ac5330529 0x2912171c07300da 0x1d4217ac559032a) (w 0x9a468d42fd8ed6 0xacc0dd80328603 0xca182c9fd05de 0x55408781110176)))))))) (q (q (q (q (q (q (w 0x5842c940bb82a2 0xc2e1998c58860f 0x16a4368891107f9 0x3cb416f430d9982) (w 0x381a16fc25d197e 0x1a4692430f837a 0xf2c5e48d748623 0x18c0c184da8627)) (q (w 0xb2e32e82ca862b 0x12410a818b00a1 0x6e47e4418b836e 0x5400b8032836f) (w 0x21bc61d40118022 0x5e01c819e802b 0x1a142f581f90429 0xe635f86c10736))) (q (q (w 0x70e10981c30d2d 0x7d218bc175181d 0x24c166418b8316 0x1f40fe8234859b) (w 0x63c2b04235831e 0x8bc028418f8b82 0x14cc803422f8452 0x140c1fe431b8cbe)) (q (w 0x317c0338010863b 0x1fc04886968643 0x42048ce4d016a 0x1b540098323920e) (w 0xc9e04a80108027 0xc440f7806f19dd 0xe540f9812b024e 0x4ba093c1710436)))) (q (q (q (w 0x47c38f8b8d0bde 0x14cc6f28acb0242 0x379471e81570cfa 0x143400a412b8636) (w 0xa6c57680110a52 0x65a00ac6c91932 0x8d2097c30b0292 0xefc7a241f38b82)) (q (w 0x1ffc1ec8dde846b 0xa6e16882d90c9e 0x15841d9864d0215 0x16a434a410b8ace) (w 0xc4678b8177170a 0x27fc4cd8b9119b1 0x244677432989fa 0x42195c21b18d6))) (q (q (w 0x1b3469681290a7e 0xcac23980e08253 0xcae10d877281c3 0x1d4195828303f5) (w 0xc820fdc23f0436 0x65440d42839642 0x19341fd86a88663 0x2b4c33e865b0b16)) (q (w 0xd1615682d0867b 0xa0603680730501 0x59403e81fd016d 0x169c1d981aa83fb) (w 0x17f40db870a8357 0x21620dbc65b0ab2 0x3d402c434d9f3a 0x1661f081bf00d2))))) (q (q (q (q (w 0x6e4049826704a1 0xfb407842518bd6 0x3c6038806b19de 0x5545ad82cd134d) (w 0x99e07b831b18be 0xc6e3f68a411bbd 0x11a1a7c0d31a69 0x1ffc402404786b6)) (q (w 0x674038823486a7 0xd5e1208352846b 0x1ffc01982af008d 0x162c2f583db0e16) (w 0x15642b7865b0b0e 0x14b408981f086b7 0xd7602781cc83e3 0x20321b1c41d0291))) (q (q (w 0xca45c98695004a 0x4a012c4fd1336 0xa7c5e340139146 0x2e4c64d83628653) (w 0xcdc4cd84fd0576 0xd8e1998c848577 0xb6c41b8cf51b25 0x197c36a801286fb)) (q (w 0xe0e719819e8027 0x1a6034806f0fd9 0xe2e039819500a1 0x2d2146c6d70519) (w 0x2d60b28903064e 0x3dc6fa4327849e 0x1eba0fcc1f90432 0x23146f0438d9e22)))) (q (q (q (w 0xe5e0ca85668727 0x129a1cec53102a9 0x44422643a18f4e 0x2b2c43a89d30022) (w 0xb021d3c16706b2 0x492160c2bf1ece 0x17445ca41258542 0xf5c0de833c8753)) (q (w 0x306c80383210416 0x14cc33e866502ca 0x11745ae432181ee 0x321c43185c904da) (w 0x25ac33e85330642 0xc86279815f099a 0x277461184550639 0x1060928acd0082))) (q (q (w 0x13ec27a84cd121a 0x36419084b91392 0x169c1d4433d82be 0xad448986ab0eba) (w 0x57c2a187ef0f3e 0x1a7463142b5921a 0x28e4431821719ba 0x12e44e4845508ba)) (q (w 0x133437b82b5121a 0x13cc19e836706da 0x13ec27a853906f2 0xc8435684b91392) (w 0xc862668962856b 0x133446a42b5856a 0x1e7c5b480b6867b 0x1fbc0b2847300fe)))))) (q (q (w 0x38d42a18b8f10c6 0x2de2198455104a 0x13ec27a831d018d 0xea60af80d9024a) (w 0x57c1d48acb016d 0x25bc41040b792ae 0x57c1bd860f0757 0x20744aa8608875b)) (q (w 0xda41d6898f0eea 0x3be415e43ad86ca 0x115452582bd8eba 0x14cc64385c9075a) (w 0x255c33e80b706d2 0x3640af84cd12d6 0x20dc27d84f50d16 0x2de15a833d053e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,16979255381),(2,2576128490155799620174094440783916),(3,4612122914325856165920),(4,1121513967912951894),(5,2031829),(7,1974485),(8,14631420108),(9,1148550411231936695),(10,1148557009375387831),(11,887303695665373225),(12,100609676443681),(13,16913465557),(14,4237311749177297981555786200275051154778791982),(16,1589821251701178373),(18,126035128885300009135210540),(20,124806919282838),(21,1148549861341847756),(22,8322211925),(23,1265573624208392209),(24,139103053660244),(25,9798992004),(28,5192928282312324474437675705958440),(29,15101280465),(32,1416251145350781394406872180846409776969809940),(33,1139533865390080096),(34,16710811732),(35,97868145918004),(37,139104932773974),(40,828759099466383400),(41,71282386854973059356451552995483844626),(42,9076734940752014360711),(43,132504305901620),(44,1040449721154461736),(46,38388006967746292936835104),(47,4169401060402500108305),(51,140202430693526),(52,1080944184649654312),(54,9195020328),(55,79723788017704),(57,9195003944),(58,9731907624),(59,792724804889280552),(64,1157562001888428096),(65,8892321549808993599661),(67,124826276911212869209219154),(68,139104328851662),(72,594277112988789785409853915271),(76,262474421489161483201370275844),(77,990895282853142580),(78,1860113648220561463),(79,945879286637256328233278619733),(80,11806281034482084618249),(81,1153045214430617745),(84,58491711198744486762382026959382454304),(85,227057674862679),(86,1531277205459083332),(88,986394433883897996),(89,139101174456467),(90,8892312542607792283784),(91,2821370974411926178464751924769538611035414568),(93,999893686014886020),(94,4686035991409254129717),(95,114859316620756203868667949),(96,2031700),(97,21104009731682881502662412523723571232),(98,136901613223976),(99,436884902143983636),(100,100067571884085),(101,1531277205459083317),(102,14429610036),(109,1261054627659644933),(110,10000425012),(111,170158797820731854187705256459707433205804),(112,4868318111720413295702180814192680),(113,10000310324),(114,100615448461398),(115,140754602909879),(116,123154966519841),(117,954845044417790005),(120,999917327058346121),(124,968374537145409671),(128,247725469846372360),(131,1387137825644027909),(133,102767402377213166832230452),(134,139101174456372),(138,2535563674878206218888141754245140),(139,1126021967399051411),(140,4685909891720541683777),(141,132504104345735),(142,122055858233486),(145,13758505095),(146,2398355985198288732180),(147,67103315957859507254730792),(148,1148557007630377148),(149,2843689420111383940411896014126132072189190294),(150,7674638250120938897544),(151,69292256571965527138093659431958315028),(152,9445881522748598640823),(153,436896998315261972),(154,66800826099900788803485832),(155,1116972981668618280),(156,1085480223091335304),(157,1139547611097235644),(158,1585320400987529248),(160,500914421643819640010615308132436888911916),(161,1878068120661958733),(162,139103723774005),(163,4685981954812272091189),(164,4132561606655657492524),(165,3579082728200118861844),(167,13577312601638340780073),(176,11073388584),(182,999905232027787406),(187,1711436583985127484),(188,1085498363691180177),(189,22951977047),(190,4686035980413466746912),(195,1071983719807049873),(196,1315079681447600132),(197,56221839806623085169639464),(198,9298113876332685008950),(199,139103388934184),(200,138555176222816),(201,1157562006384918624),(202,11074052136),(203,15385147566805177770004),(204,11611185204),(205,1144053407936053374),(206,11074052148),(207,774709854475821097),(213,15385652018895737552981),(214,64685353331873199203819573),(217,1139528367697166352),(218,100617059360808),(219,1148550411633197096),(220,127005338427432),(221,100616522227752),(222,127005875298344),(223,127004801294376),(224,309519165997400627436425879556),(225,9445881515601169227980),(226,140204713124080),(227,828753601908244520),(228,819750800901324841),(229,1139547611097170084),(230,1035923583015108649),(231,846774597487468596),(232,864792845494951977),(233,4686035980413466746921),(234,172882219891467664331151523019826603139113),(235,38385793119740276307656724),(236,1585329197751697487),(237,1012731670886960647221872500768),(238,38387453493360439492608020),(241,9408947495057036632224),(242,10920981455571303841809),(243,2213848002167801380869),(244,137451907014708),(245,636359517689497831742335156357),(246,53332153114656),(247,8117436691073865973896),(248,1148538311436017716),(249,1139514071428767784),(250,828759099600830504),(251,7084346957107567919145),(252,74356870875547284786257960),(253,106115154190376),(254,936843839980765224),(256,132503634845736),(257,562985691509088288),(259,18611342099260499994968268333807779889),(260,1139537163924963430),(263,572013783363887159),(265,1153061707843379407),(266,12483674284),(268,106114751782952),(269,106114751537192),(270,132504104607784),(272,136901614297128),(278,136902151184424),(279,1067454278367510568),(281,138554573168781),(282,81373592330292),(286,2341937569817591202135650259245628383423595000802405007413),(287,106115288719400),(288,12953559092),(289,106115287646248),(295,132503030603816),(296,1148544910317723688),(298,16712081601),(303,1000352270494106844472881258528),(304,1139543211641372736),(305,136902151184436),(307,631421964071223009182487937065),(311,9224371956932157210771),(313,277330607695589446404865884176),(314,101717106917416),(315,1116998273120780329),(316,8855301943827497320489),(318,1116994424627699753),(320,1040411787466358824),(321,77076953992185002211811464),(322,7932969247040316112936),(326,77077913200371483100315688),(327,9445818439364641030184),(328,8892344033167883149352),(330,9408807852129016610960),(331,140754199961640),(332,20771337624602265345217226194257633321),(333,609139043068906719014219448372),(338,1117022464390086820),(340,262462330902642123870004674578),(341,12282388532),(342,12550823988),(343,12013690932),(346,344405636525034454776260204474187093811240),(347,14227914836),(348,7517069376),(349,8458074323586069912256351123652652),(350,306060457907565377932786196782361884021813657139937300),(352,6247289199093352951668953269518356),(354,9298239958433171284008),(355,626472622134664608764942352572),(356,103916265316404),(357,140203907539137),(358,1035919733248090153),(359,58337607600938320936443956),(360,846777896962129972),(361,846777896961998900),(362,828760198978109492),(363,846774597487591476),(364,846777896022474804),(367,1000349247404609903721594560550),(369,9799016488),(370,9408960980014576631968),(371,140203236384913),(375,101167352037526),(378,127007888285736),(379,2892073),(381,106115288719412),(382,10957937999065469345833),(383,136901614297140),(384,34155954726160522683949088),(386,9408668240538688847912),(387,828762946682650664),(388,1950092727203307558),(389,1387177408666705940),(390,28135300469020532069232304747031250388287192449030),(391,127006882062376),(392,8032775075259019681438149892390972),(393,3800421137434477232135),(394,31434285157986374969884677),(395,1153045212618424494),(396,4021678473083544305710),(397,74357793343372403699499140),(398,2292174755704676234238833057022001),(399,208915598762076),(400,16107888752),(401,1153061708849856716),(402,140202162528403),(403,8892312542605711835176),(404,11363757329598632009769),(405,869298094524735528),(408,15503237160),(416,37480611392548597437677612),(417,16711688304),(418,846779546632224820),(419,132506655056079),(420,12685107252),(421,9335160511064878801074),(422,106393367981131390320869462),(423,56494725384528361937416607972565499908),(424,5172628539734697185774289248460932),(425,8855283933274593697844),(427,8855306451272730550324),(429,1148549861878317108),(430,1035923583015182377),(431,16980090932),(433,1711436584052023349),(442,2555747037490433821949160325169156),(443,38085074311363111413989420),(446,122414069849558378749550598),(447,58488567395543243858251839327531220996),(448,210015244754991),(449,584374197137547161512853282857),(453,101166882005032),(454,14094699650824020647989),(455,50583374045237),(457,9335137998564366975140),(459,129755526504488),(460,2150190459327278751542655389589525),(462,968387730076778638),(463,572025877991768119),(464,122416283404802379837767684),(465,3911115110478942609412),(466,22951944211),(467,1139543211305869462),(468,18777495616068402064798836183643177013),(469,202865600012320),(480,136901479809076),(481,4169256927622238306312),(487,572004985794388021),(488,119861197504711),(489,4612194978516762591264),(494,1148544913740849359),(497,1035945575865442438),(500,1148541614736023735),(501,3568538477255042852988783921808678113652244500),(507,563003285842657312),(508,140204444623055),(510,15053020595190753755202),(514,762591013874160361819242381318),(519,572025877991792695),(523,846764700742025268),(525,38387564205356124442370086),(534,1153060609606778932),(535,628938224572435297047140802613),(536,1062970472298815633),(538,12685000756),(540,15237582609869212811268),(541,846777894210412596),(542,1148550411634352311),(543,1148557009912471759),(549,828760197904244788),(550,113810192154774),(566,8892262985418631422092),(570,1139531663681945745),(579,1022420481855488052),(589,4686035998006323953717),(591,67706561076259851942240309),(592,1022418281489924148),(593,3837386685926659776550),(598,1117010918040322100),(602,16980435149),(603,7674566190327542120583),(622,77380587498732847335899188),(625,1148536114828992564),(628,101167352094772),(631,9187347846801478811700),(632,137454054760658),(643,131956496638158),(644,101167016222772),(649,1153058410314866740),(653,140204713058356),(657,1148554259522642124),(677,391859900852396085),(678,16710983766),(679,563003285574426677),(683,27112816739),(694,270246217769025556),(695,15167692852),(698,1540292102368976935),(705,2213857015965065461780),(708,140204444623032),(717,16980517057),(718,270245118056071188),(719,38387896287281850008354886),(720,314474553079777614144354091056),(721,3456759802610970293228846919682433648594952196),(722,999894786331902094),(727,1639371844329504812),(733,391846156487098388),(737,1000352269719303060981037875241),(739,1135039063399170220),(751,76171182027701718755057717),(758,999908529421860999),(760,1144046262788219086),(761,37782916796576830067048468),(762,1144046262788145326),(763,1144045712428351662),(765,1059714759403766811308606267412),(768,139104395993140),(774,138555176960124),(776,140204444229684),(781,9408839364679943987252),(797,1927607717301207090),(820,3800421139084684468265),(827,68457777346592604793550871514887274500),(829,11363757335096324431892),(843,131956026753228),(844,9482766002593492795444),(845,1008859098793811989),(846,16980222097),(849,140754468700365),(865,131401304367238),(869,3837386685926659776553),(882,1148541613930717359),(893,38385793128750224341598228),(895,1769950938648330244),(897,93098061391701701283872772),(899,1823994134176776196),(901,140199410892852),(902,15385147558008749203476),(903,103366442246196),(905,1873533183275270176),(906,11843318661460032880688),(908,1751958533056086060),(909,19948751844240868136501252),(910,11806479210458210877493),(911,1139548159443656878),(914,3481873),(915,3547409),(916,1769972931565568044),(917,14352044320389790793794),(918,10805051408),(923,3514649),(924,3547417),(925,1860056472676524119),(930,9445881521099734106319),(931,3252517),(933,38387564173818284277743648),(934,124258572877960),(935,3925084980185476497832361012339828235668865028),(938,163283987038240),(940,3547433),(941,14794766178158820032578),(942,14942340130748496445506),(943,990898033511268492),(944,26643054691),(945,1819512527466643500),(947,277330607474187983474303238160),(950,27381252195),(956,3547445),(957,140752589643984),(959,4686022490505305563183),(962,3547447),(964,4612235516961729732693),(966,139100570148916),(968,16710983776),(975,3547457),(977,27918000210),(982,1720444884228038747),(985,176477455401030),(986,279808000370424893023302664236),(987,1878068121400131634),(988,3318097),(989,1842008535035191302),(994,1720444884832018511),(995,4612100396326377136148),(996,436896997980028960),(998,932341890627543176),(1002,132506319167540),(1005,12987070831176964505665),(1013,3579082717203525926944),(1022,314473646274736963220765335593),(1023,131951395651636),(1030,504463086280081412),(1035,139100838912178),(1038,3481969),(1039,51177427936563469212387987541813526534),(1042,136354073264332),(1044,7139715221655244057045731404955680),(1045,16175087821),(1049,11363464594522804396052),(1051,1491011),(1054,131956228137166),(1061,1265632997030903828),(1063,4686036006804967317589),(1071,732894054785826105828500078600),(1076,563003285440004149),(1077,9445877012551230136485),(1080,47832312840211),(1083,140753663271088),(1085,123706870472837),(1087,1148550409084174481),(1088,102815344263220),(1089,9445818456959444811921),(1090,123709957496974),(1092,38387305766268418042265644),(1094,882806693041438772),(1095,4685936901221664571439),(1098,614071458125209349542170599505),(1099,9408839394920943370390),(1104,16107044928),(1108,122060488835214),(1110,6937213032346621642080456085790802),(1111,7707625171273715408989293098991662),(1112,1144046262251348174),(1113,140753663172792),(1114,1112490274036547605),(1116,16175128781),(1119,436899746758787092),(1128,14362132566),(1134,34156139369260885760835601),(1140,1010265462141191375150966652960),(1141,1139543209829400736),(1143,9187564033877646229590),(1146,19647258416744840498020384),(1152,3394583752916426981384),(1154,15384967400829514850324),(1155,140754603131099),(1161,1000352270494138392211066626080),(1163,106115355779217),(1188,14021110831815758454861),(1199,1153061708984336588),(1200,188023401275399),(1207,238049972101152),(1211,563003285439946784),(1214,210015244755006),(1215,22951944277),(1220,136903425523796),(1221,47833453690888),(1223,1387155418501275701),(1224,3383639),(1225,3383607),(1228,382840056878374944),(1229,3416445),(1233,2398355982998929981472),(1234,10920981455571303825425),(1235,113260906021007),(1237,963870387023831186),(1238,1153060609606951132),(1244,141304224686144),(1247,463918593126694919),(1249,3383679),(1251,1148557009912430812),(1252,876630),(1253,15237582624166152822822),(1261,38388006967750141697196080),(1262,4685968444012920029216),(1263,136350247157824),(1264,1153054008711544977),(1265,1715907196182986784),(1267,1108018014988132550),(1268,38387564029693198516740128),(1269,1148557009912299708),(1272,38387896287281850679427104),(1273,1153061709118619863),(1278,1148519072331612310),(1279,3416405),(1280,67706930011141326133264437),(1284,15503909030),(1285,3514721),(1288,1148538315932745878),(1289,118209849516210),(1293,292768063391170577),(1294,1927609368179343420),(1297,3137857),(1301,38385793097219529056239648),(1303,1153054009718055057),(1304,1387155418165714980),(1305,136905774579798),(1306,3481959),(1308,262470492037476332793191841836),(1312,118210855846020),(1313,136905372475576),(1317,123314603042287727034376258),(1318,3416373),(1321,25692699239116721896062996),(1323,4169401060404111065105),(1326,3514709),(1327,140204713124024),(1329,4685909893919564873760),(1330,9335052421375286984858),(1333,1153060609002799278),(1334,1860056473481912423),(1336,1148541612990840974),(1337,314474553079777614144353992736),(1339,227057674674238),(1340,139101174472878),(1341,14905541226988472623148),(1343,32038895686787773938122796),(1344,311995045965322454789477810225),(1347,9482747966750613733440),(1348,38388006873149807692054560),(1349,16577429691),(1356,3449175),(1357,76775866424604137023193254),(1358,210562315862086),(1360,436899747228983361),(1362,8892267488468502978696),(1363,999917327729746074),(1369,11806425149670160670752),(1372,1391682112235380839),(1373,4612235510914415558688),(1374,227052842532902),(1376,1387141674270367780),(1377,563000536660975669),(1380,1720444884227842110),(1381,16980336855),(1382,38385793128750224341467156),(1383,139103389196452),(1385,16980091054),(1388,4686022487209253781536),(1391,13208422760010325221414),(1392,3449113),(1394,3514711),(1396,932333093527847048),(1400,2629913),(1402,140754468700334),(1404,38388006873149807557795872),(1411,138552828133500),(1413,4612194975767178092576),(1415,4686035995259021467708),(1417,468430991934283783),(1418,3579082717203660242976),(1420,193520556802113),(1423,37783433354950489835978772),(1424,112713230590088),(1429,140204578291884),(1430,1148553160883421371),(1433,1445724208050831420),(1436,391858251249369126),(1437,391851654179627046),(1438,1387155418836852789),(1439,140750441873584),(1440,139654687866964),(1445,14020088513050473668653),(1446,8892109854234201129096),(1448,68310359903299754909147156),(1449,140750441906360),(1450,1787965337157812228),(1451,1783483730447679532),(1454,34156213156237183216386080),(1457,153938137784337),(1458,1720444884832100455),(1465,15975348768584749072392),(1468,990898032773046412),(1469,1711498158918287452),(1472,15200680126069894455316),(1474,14610298737421724516418),(1475,139654687866976),(1476,136353804877921),(1478,626472622134718654160500687036),(1479,136348636086288),(1481,15385147560759206117436),(1482,34156213174255431157678112),(1484,1157562001888608368),(1489,3481897),(1490,1387155418031472676),(1492,13614165527149926465544),(1494,139104060399804),(1495,1139548159443697837),(1502,279253416017133576),(1503,127005875118215),(1504,136901412257846),(1509,391859901523296276),(1511,3210102802481504731174),(1513,50583374045204),(1514,292766964349403156),(1516,15503646772),(1518,12953559214),(1519,123314344747336099095494722),(1521,27917549588),(1522,8117526762517664243845),(1523,414377900465455124),(1524,414377898385080340),(1525,999912927468372113),(1527,140750441873553),(1528,314470321470415540720478142508),(1530,1261043632543268881),(1535,1040432681274720431),(1536,1139528367697477686),(1537,4575283464424686731308),(1541,1035945576267300947),(1542,11806479192865823432752),(1546,124257968726189),(1547,136905304703062),(1549,122057334636689),(1550,53332153114677),(1553,4685968426419525910560),(1556,111225861386506744732450857),(1557,1585320400450224145),(1561,1071978770998018193),(1562,1441187618913329169),(1566,138004548583588),(1567,9445881518899099713708),(1570,391859900516835369),(1572,140204713058519),(1573,4686035998008135893024),(1574,170428463505427),(1578,8523395679381877997718),(1582,140204712845505),(1584,136905304703060),(1585,136354408882380),(1586,118209782366374),(1588,1720444884026351671),(1589,936845490254913669),(1590,7637821338010592051336),(1591,8043699247229109936261),(1596,3137817),(1600,140203236188335),(1601,114859759342597481028755488),(1603,1148555359906676951),(1604,1117007068609527953),(1605,136353871487108),(1606,1843284),(1608,140750441906352),(1609,9408924951217557602464),(1613,1711436584052072507),(1614,227054990057510),(1616,20605184100368234123130393486312914948),(1617,4612122915425703165972),(1618,15973802199),(1619,1148536114761842854),(1622,153934379614215),(1625,115465402853036562720612384),(1627,132506252222648),(1630,154485075099686),(1631,14905446628855839596585),(1632,309519165997544756919495245870),(1634,1711471770773463132),(1637,292768064666337300),(1638,47834460225544),(1639,139104865722574),(1640,1139540462862188716),(1643,1148541614803255489),(1644,12544348973407935283220),(1647,136355616866513),(1652,4686035998008135876640),(1658,1824004582758588422),(1662,3837138962656239288328),(1664,1585335794821406752),(1665,132504104681649),(1666,14056914437307206393894),(1673,101167351799943),(1678,140204377514209),(1679,210015244755054),(1680,8892267488468502978700),(1681,9445881521099734130863),(1684,8892371075658784489622),(1685,11437445232199360462895),(1687,421967749342159459622661963987299036446724),(1688,886471457437845056170932953120),(1689,1441187618913361937),(1690,56494725384528361937416607972364173316),(1697,1153061709319880887),(1699,13154680941),(1704,788217906056052881),(1706,279807698175895011507852148768),(1713,74357129242571351646634134),(1722,153934379515911),(1727,1153054009650970799),(1729,869298094659272849),(1730,136902083264576),(1733,563003285842878496),(1738,136901412175926),(1739,1148557009711145135),(1740,1080977173958058118),(1743,136354543149262),(1744,16174915748),(1746,936836693155217543),(1748,140203236540623),(1750,136354543165644),(1756,140204712886465),(1757,140754603065569),(1758,140754603090127),(1764,9298240001318218866852),(1766,968374537145335958),(1767,36875853429412795251048468),(1769,140204713058524),(1770,1396172513025105961),(1773,9408852909568586023105),(1776,139104396001444),(1778,1148555359906676919),(1782,193521630584849),(1783,1153060607593439420),(1784,34155733486830477711319072),(1786,9076626847213527859350),(1787,140204377366732),(1790,1135039063399170237),(1792,391859900986613798),(1793,1148518522240155798),(1796,1012738319093439253098075930628),(1797,153937332576288),(1798,4685981958110806728745),(1809,4686036004055785578528),(1812,1139547609150963766),(1814,4686036005155297206304),(1817,1062970472298815621),(1821,47834460323860),(1822,131957436235919),(1824,28790415445),(1826,139104932511798),(1827,563003285574426656),(1828,121501874036756),(1832,4686036005154626093126),(1833,11806488200064608370720),(1834,68310360011387797246804053),(1836,1720444885033427047),(1838,169883070341230),(1842,1148554810687496376),(1844,869292044929081486),(1845,74356538807131808950567056),(1850,15385147574503101579341),(1853,139104865665236),(1856,14020088513049064382509),(1862,9482747966750479745108),(1865,1441220604597739537),(1868,25692072022796618007199776),(1870,122058341351566),(1873,136905774579814),(1874,140202699489376),(1876,153937332477957),(1877,124833028351989302738477094),(1879,25703407698),(1880,391859901187940405),(1882,129755526832261),(1884,15167946885),(1890,8117414164280642846865),(1891,9076838537839242788999),(1892,14093884498193834369086),(1899,3837215527698396659729),(1904,314473646385417427662821318697),(1912,990895282853200005),(1915,563003285440045109),(1916,15089914069593136472110),(1920,1153061709118447799),(1926,11363487112520941248532),(1931,119688268305299409180672066),(1934,1711436585126035507),(1942,14905446628856175190060),(1949,15680241429891399876656),(1953,37782916751536984160641044),(1957,4612122914325990211604),(1960,1878099459092267090),(1972,864770299802419233),(1976,1148540514217754688),(1990,38388006967742993730805780),(1993,1008906931979452512),(1994,1842018981268070406),(1998,1585329197751697425),(2005,136351724003460),(2013,436899747228983328),(2015,436899747228958785),(2017,4612172455021604511797),(2034,391859900986613813),(2035,572004987136647223),(2037,136349106315297),(2041,4169428084752130891808),(2062,2535563671855448907461402672087084),(2066,136902083346496),(2071,1153061709319946447),(2078,1261061224729313297),(2080,508960086958440465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10627d84f50081 0x169c3bc89c3013d 0x150c5ca87ef0fc6 0xe8a19ec5cb08aa) (w 0x293448282c3004e 0x3be44898797075b 0xdb419e8bdf0eba 0x13cc4e488cd0082)) (q (w 0x36441b84fb09ea 0x10219ec00102be 0x1061b5815f01b2 0xcf641b833d1392) (w 0xcf44ab804111a9 0xad425c80b7106e 0x308c22b87668083 0x2de1b589dd111e))) (q (q (w 0xfaa020c0410641 0x1cc439b8a4d0f3a 0x212411c8308856b 0xdac2ec86b51846) (w 0xdac0af89988473 0x2de5f880b68613 0x23541848dd312d5 0xc262798041099a)) (q (w 0x218a190c6490d51 0x94c05acb8f016a 0xeb43cb83871a66 0x13d45ef8a391df2) (w 0x364486895709f6 0x32cc698433d99be 0xebe3f788031092 0x2e3c43181fd1a51)))) (q (q (q (w 0x150c4a68457037a 0x25bc1d7c7ef075e 0x3dc5658cdf067a 0x544b5836706da) (w 0xc2402084cd02be 0x3be41d687128763 0xed627d84f517be 0x189c22b85c913b9)) (q (w 0x1e7c1c2825304e2 0x337c41283af0b72 0x57c2fc80f71596 0x1da400a896b0866) (w 0xed456683350e52 0x544b5890d12ae 0x57c06c83b1024a 0x9c61848041099a))) (q (q (w 0x337c12982590169 0x36456580c7016b 0x2d656580b4818f 0x13341d880c704e1) (w 0x19140c740418082 0x2b4c2d986a919a2 0x3640eb40c7846e 0x202405b859483af)) (q (w 0x13ec27a8ef91472 0xa7c2fc890d12ae 0x2de0eb832f066a 0x264c3ca80b50709) (w 0x1d7440385951a56 0x25ac1b580b70472 0x13d446a8c49053e 0x17e4486895709f6))))) (q (q (q (q (w 0x1d9a05ac04102be 0x2b346118457066a 0x4941da85d513ba 0x2e3c1938862816f) (w 0x25bc3f7412599be 0x49422b85430473 0x57c1b38acb067a 0x96605a801512d6)) (q (w 0x16545668ef91011 0x24344ab8259016e 0x25ac020815f0bf2 0x31c05a80d9002a) (w 0xb1c412401589e6 0xea474c8433065a 0x14e41bc84f31596 0x544b1890d12ae))) (q (q (w 0xaf45ef4041853e 0x2d614f84fb09ea 0x9b4196817f11e9 0xedc4318b8d0ace) (w 0x258c1bc869d0b7e 0x36405a8433104a 0x14e4279829f1596 0x2de4b1890d12ae)) (q (w 0x3dc299867d0255 0xf5c0de8c54818f 0x235429980f7018e 0x5429c8379016e) (w 0x2dc1b48040816f 0x235433e871e8083 0x13cc05b82370082 0x28e4525874a8083)))) (q (q (q (w 0xdac27d84f51df2 0x27a205bc32f066a 0xdac0eb80b704b6 0x373205bc90d12ae) (w 0x6d46318d630c9e 0x2b2c3328af50d46 0x1bdc05b88d501ee 0xde4279804112d6)) (q (w 0x57c00a89630a72 0x1060608015899a 0x10400a84b90089 0x10600d8924802b) (w 0x5405bc96909fa 0x99401185a2802b 0x34ac560867b06ca 0x1e143bc871d070e))) (q (q (w 0x8e14f83370f3e 0x10200ac4cd0029 0x20c1c140c78d16 0x13f426680c68257) (w 0xd2c17680c8818f 0x4424a8a651422 0x156425a8a0907ba 0x1bdc35c83d70cc2)) (q (w 0x3294504824d15ea 0x25a44a6853906f2 0x42064c4f3018e 0x198456588b913ce) (w 0x2eb400841d787ae 0x253211bc5b31172 0x31c4b480c903ae 0x75e1968bd48193)))))) (q (q (q (q (q (w 0x169c2e483ab0c15 0xde40eb8b8d1bca 0x19f406c815f0a72 0xea40ff8f2c83af) (w 0x13d40af875d016a 0x2d7205ac0d909f6 0x235405a84550b9a 0x57c279853303ae)) (q (w 0x164413480c712d2 0x24944b181d512d6 0x243400a800b0192 0x4ac6d040b592ae) (w 0x2fc404f412b876e 0x270c526838d1e1a 0x2f7c0ed87950f2e 0x16cc09588250866))) (q (q (w 0x337c06c815f09e6 0x13ec624896b1596 0x3244ab890d09ea 0x31c4b4800b124a) (w 0x5626680b5002a 0x19146f080170abd 0x5e36d85b3135a 0x30d204fc36103e5)) (q (w 0x188a05acbf515e2 0x1fc2da8d210bee 0x99a063c16508f2 0x65475c40c98a66) (w 0x75626589428257 0xe5a00ac4cd002a 0x13f448e41d7877e 0x1de416041db929e)))) (q (q (q (w 0x150c4ee87ef06e2 0xcb419541f3853e 0xcec4194259931e 0xaf6266800a84e3) (w 0x2ea0f9c5cb03e5 0x2cc10a42c198c6 0x29e45d742c78126 0x192415881b5042a)) (q (w 0x8fc07b8a1305de 0x42463c8c68836b 0x1c0c10f801f067e 0x1d2406c898f1462) (w 0x1cdc705401f8f16 0x1d742e5801f0eee 0x24344ab81f308aa 0x7e4b180d90d16))) (q (q (w 0x63c63181b90b49 0x12d450485f1089e 0x4260b38ca50ab2 0x1a7463780ef0581) (w 0x2e3c04f821b01c2 0x253400f815d10c6 0x23b40b38acb0212 0x249427d84f5002a)) (q (w 0x1ab42668943057a 0x7c0da88d4803f 0x133400a88ed09e6 0x22540fe82c6803f) (w 0x218c5c7821b1912 0x4260b3845308ba 0x2de423a807b01d5 0x360c1ca82110166))))) (q (q (q (q (w 0x4104431816706b2 0x36427982db04fa 0x2092075c8ed124a 0x2b2c07b8c6317d6) (w 0x218c34e81b582e2 0x258c49280d92082 0x7c07588d51286 0xaf400a88ed12c6)) (q (w 0x13cc13084cd1286 0x5426688ed06b2 0x7c6dc896a803f 0x133400a88ed09e6) (w 0x562668943016e 0x198476382f50065 0xcec002401f891e 0x1ec03781ee800b))) (q (q (w 0xa1205bc16717ca 0x5c476240eb82ce 0x17b444b41b986aa 0xc940b38c8b0066) (w 0x132c00a41ef8a66 0x1ec0378c6c802b 0x59c04a81551916 0x36445f406f8436)) (q (w 0x6e46a8821483e7 0x384077810f0166 0x7cc0ae8863171e 0x540b38acb0212) (w 0x1324492894312c6 0x57403788628167 0x54084853103e6 0x250c264892512c6)))) (q (q (q (w 0x3aa059c0b3199e 0x235411f866503f2 0x218c10d839a81d7 0x4220dcc15d0213) (w 0xcb40b3800708ba 0x21a419681b910d2 0x1bbc0b384c9124a 0x258c05989690d5a)) (q (w 0x1bc41e41099286 0x218c29981ef016e 0x86c644406f82ba 0x1c229845d10c6) (w 0x258c2648925064a 0x78c03480e0800f 0x5640ae8863064a 0x250c0598969000e))) (q (q (w 0x1e084896b0cba 0x7e2998325003d 0x25ac00f89771249 0x351c55e8b80803f) (w 0xdc01a80770342 0xcc5ee803903d6 0x944034812701b2 0x14cc192821b00b2)) (q (w 0x5740378863124a 0x1974003801f02b2 0x5414f810912d6 0x3ac4a180b312d2) (w 0xd6410e8c90800f 0x7e00383791372 0x24944b489771285 0x3bc0a840358992))))))) (q (q (q (q (q (q (w 0x11fc644852b0226 0xd40ae8863024a 0x7c003821d1286 0xcec5ab400782ce) (w 0x8e458c401f8666 0x249400a803582be 0x250c00388ed0016 0x2540b68394800f)) (q (w 0x6d44128c6304fa 0x1a74565835902e2 0x249406c805f10c6 0x2c4a18963002a) (w 0x73201bc00711da 0x2342fa8c65194a 0x39a413d82b1012a 0x9f407b839b122e))) (q (q (w 0x21a4196817117de 0x218c01b89690dde 0x5449280d900be 0x23b4005894312c6) (w 0x7245044037800e 0x5b4596808d1c7a 0x9f41ca8d8304f6 0xe6299865d02e2)) (q (w 0x3dc07883d70505 0x5c4299803904ce 0x31744b48869065a 0x36402f8863006e) (w 0x54476800b124a 0xde4b180071286 0x249400a80351285 0x27ca01ac0370016)))) (q (q (q (w 0x9f41ca40378cba 0x9f407b83a68073 0x203202cc16711d6 0x12a43478639020e) (w 0x29344ff899b094a 0xe4476406981b2 0x9cc11d86b48073 0x67c0bc81df0b92)) (q (w 0x36840d0805b02fe 0xacc6318c650272 0x1d4c4208039154e 0x17e44ab801500d2) (w 0x25ac02c89690ce6 0x43c0b38c6b0596 0x11fc47682931912 0xcb44bb815d10c6))) (q (q (w 0x25a443483330676 0x250c01a800700b2 0x1e476800b124a 0x120c5d2817f0549) (w 0x29344ff84a50c72 0x382a00ac0d9002a 0x5201cc15f0e62 0x3bdc4b480390b66)) (q (w 0xd40058925000e 0xb12003c4cb1286 0x9f4459401580e6 0xe619a8c02806b) (w 0x53c12b81a51751 0x1a61168e6480b3 0xdc6488685122d 0x1be561891a806f))))) (q (q (q (q (w 0x75a013c0270e05 0x133400340738b4e 0x16440d4841a800f 0x247477b894e8167) (w 0x23340e9894e816f 0xba4166815481c3 0x25a40058e7a81d7 0x207411e40ef800e)) (q (w 0x1cbc39a899b1386 0x3b22078c6730e62 0x1de44e1830b06e6 0x19cc00e883b1062) (w 0x3962084c75b0f1e 0x44e242896b1d5e 0x6c4928007126a 0xf242cf41278d16))) (q (q (w 0x3f940028dce8273 0x121406c8673053e 0x2ffc7a887ce800b 0x6f43318a9b097a) (w 0x1d8400288d5047e 0x19cc4ab890d170a 0x12144a6855912d6 0x24d4345801b124a)) (q (w 0x3abc68f4005800e 0x121428080050ba2 0x1c49a801b124a 0x49c4b1896b0d16) (w 0x164b180ef11da 0x3bc00284f90181 0x20840328b72800b 0x694081814102c6)))) (q (q (q (w 0x3c410281ff04ae 0x1d6c3a185910212 0xe8c0c189a481e3 0x297408184a702c6) (w 0x1dd43bb8ba30e6e 0x1d6c3a1848501b2 0xa8c0c18b548213 0x1a3408482bf0586)) (q (w 0x19a40a3859101e2 0x2e1424280d90626 0x4e4078c50109f2 0x243400d8925090a) (w 0x1a2c003893512ae 0x258c4a6896b0ce6 0x9c41c0901c8213 0x2b943bc88470616))) (q (q (w 0x255c48684bd0fae 0x24d424280d912d6 0x1a2c00d8925000e 0x2a6433188ac824f) (w 0x347c622884311aa 0x121409384330ba2 0x24d400d8559124a 0x258c4b5868b000e)) (q (w 0x1607780050212 0x3822084c68b0035 0x29ec1d681850f9e 0xb0c18e82a30b42) (w 0xcdc55c8b3d057e 0xff43ae848501b2 0x1c7e18934824f 0x288c6064163924a)))))) (q (q (q (q (q (w 0x373c150831d12fa 0x58c2d5876114f6 0x13e478b875d024e 0x249406c84850a02) (w 0x19cc4ab890d0212 0x1c49a896b066e 0x164b1800501de 0x2a6400d897f1249)) (q (w 0x142e88d1f1086 0x25ac4b180ef0d16 0x3ba002c007126a 0xe0453f401b8212) (w 0x24920b1c9c312fa 0x1c49a8109071e 0x102002c0ef000a 0x1c49a89690a9e))) (q (q (w 0x376c23781c28083 0x42647680050db2 0x1b6408482130a0d 0x250c29388ed000a) (w 0x25340a280050082 0xea020c007126a 0x36ec66b8e3d1152 0x15a40ba86d90a4e)) (q (w 0x1c49a854f1286 0x23b4279801b124a 0x426002804101de 0x12142528a5d0bf5) (w 0x42400d892501b2 0x14356895701de 0x2e22084c007126a 0x30520b6c0070036)))) (q (q (q (w 0x3eac61f8317077e 0x19142838a710dca 0x36ec7808cd71c7a 0xec36c865f0a4e) (w 0x23540b6894307d2 0x23b402085690212 0x3bdc0604041800a 0x2a02084c04101de)) (q (w 0x16746658bd50542 0x5e638a838682eb 0x38cc6f282291655 0x2bc4128e3d0126) (w 0x21ec038807b15d2 0x78c431803b06a2 0x23540ba865f02b6 0x1ab44b189571d62))) (q (q (w 0x149c279833701b2 0x24d40168ac302d2 0xb201dc943000e 0x6547d5407b9f86) (w 0x7f41f38c1b0ace 0x2be431830f171e 0x32241df8eb504f1 0x54434181171f56)) (q (w 0x2bc2188d99104a 0x13cc640807b0b4e 0x218c5df82e71586 0xcdc06c817502b6) (w 0x23544b186ad005a 0xde449a89571d62 0x56c431847d000e 0x255c01d8eb102ea))))) (q (q (q (q (w 0xcdc06c86ad12c6 0x24d401681690a4e 0x4240028943000e 0x1600589250082) (w 0x340c088844d1cd5 0x258201dc1670526 0x34bc383878315ca 0x20c43b780bf0ec6)) (q (w 0xa7c06a80d10872 0xe7c1b783710ce6 0x2be00789248083 0x1bb41cd832d0a95) (w 0x140078925043a 0xd446a8007126a 0x5b44a189df0dda 0xe5201ac8ed000a))) (q (q (w 0x33144b540bf8526 0x20e40b3828d072a 0xb427e80cb14ba 0x87411f801b124a) (w 0xd40028007126a 0x25245f8410991da 0x14dc3398d1f09b2 0x24c5ee8c9312d6)) (q (w 0x43c2268151029a 0x5ac6358c891f56 0xc2c431847f0526 0x1f9441c903d04e2) (w 0x297439c87791386 0x32c3e587c313fe 0x6c49280d9005a 0x14486894d0212)))) (q (q (q (w 0x24d429c88ed006a 0xcec0b14109800e 0x32c43487c30666 0x10f44b5801b124a) (w 0x255c084814512d2 0x23b40028007126a 0x209200dc03505b6 0x1bb418b88771afe)) (q (w 0x4144258ef08197 0x2a2c032803b1f56 0x340c1c488630222 0x32dc3bd80cb0526) (w 0x364376828f08f6 0x142678925090a 0x250c4ef8007126a 0x6e47680350036))) (q (q (w 0x3b47d581370521 0x107c1c0812e806b 0x1c340cb89c304e2 0xcdc398872f149a) (w 0x32e28f8c1a8077 0x36408183370569 0x30f2082cac30a02 0x4fc13782310456)) (q (w 0x32241f8810f0106 0x1f41458b4d08da 0x7f406540839836 0x32e431847b024a) (w 0xcdc00385bb1269 0x32a084c01b01de 0xd64318b8f006a 0x2b0c279847b0105)))))))) (q (q (q (q (q (q (q (w 0x218c0b484cf124a 0x250c002810902b6 0x20e077801b02da 0x20c6d685b50861) (w 0x133c4928ac309e6 0x4240ad886308f6 0x140b6894301de 0x9c440f40838036)) (q (w 0x25fc1b687d70ef2 0x133c12989250df6 0x35d404180ed1912 0x103c46a80350076) (w 0xcdc2fc8957121a 0x140b6894308f6 0x3bc4b58007126a 0x6c084815b10c6))) (q (q (w 0x249472485528037 0x24d40b484cf0a4e 0x1400386d508f6 0x6e00d816d1286) (w 0x2ba01ac79f0141 0x16002801b01b2 0x2cfc5a9821917b9 0x13f4587896a8037)) (q (w 0x20e40ec83108077 0x2b45c98a5d0fca 0x2a74357408389fa 0x162c1ed86c28143) (w 0x15646d489a70b0e 0x97415d40ad8cb6 0x2c543f587e50476 0xb419b84fd027a)))) (q (q (q (w 0x32e7a1802c815f 0x65a046c08d1cd1 0x149c00940ef8b4e 0x4260c181e68027) (w 0x446081873b0e5d 0x8842698a5f124d 0x1964543866e824b 0x4de11084d3025f)) (q (w 0x2b8409fca0b0151 0x51655987990f3a 0x53649c8a3300d1 0x54614f8ab9057d) (w 0x160a0b1c4d50009 0x24da0b6c29f0352 0x8b400d404b8096 0x134c00241758dbe))) (q (q (w 0x249c0ba88de830b 0x14025802d030a 0x37b40d94175800e 0xc0c39d8bef0fc6) (w 0x82436f8e0d1802 0x40bc01841958002 0x6540cd86531b72 0x249c48d88df0dbe)) (q (w 0x12c0168175030a 0x5d64508007000a 0x30a20cac4670021 0xdb41b38ab30072) (w 0x308c3ca881908b6 0x9a42e5873b16ba 0x66a01cc59102be 0x4104820f038a))))) (q (q (q (q (w 0x14025802d124e 0x122c4144197800e 0x66c39d80c30fc6 0x3fcc0cb8c01024a) (w 0x410488f3123e 0x14025802d124e 0x246c0ba815f000e 0x14025802d030a)) (q (w 0x74452f40c3800e 0x3cea092c00505b6 0x2acc6a1879b0b92 0x27ac4e3832d0b4e) (w 0xc20cbc6c704d2 0x49460081970262 0xde401c819b0d8e 0x246c061859102be))) (q (q (w 0x5d449380010412 0x14025802d030a 0xb46304039800e 0x1401c80070096) (w 0xdfa01cc00509aa 0x1fbc06a80d112c2 0xcdc011856d0fae 0x10141bb402382be)) (q (w 0x25841d2823b04ca 0x1de44c8871d070e 0x57c3f787e30f3e 0x1302061c023066e) (w 0x14ec0a7830d0792 0xe944b080a909ee 0x207450586910d26 0x1ce43bc899b1532)))) (q (q (q (w 0x21044218845108e 0x2a63398e591092 0x49617880f30399 0x251a098c737027d) (w 0x237a09fc929183a 0x194c03488e3183a 0x6b44954069827e 0x2de05b893a829f)) (q (w 0x1de43f282590699 0x1c00487cb13fe 0x1d1c0134175800a 0x1dfc72e801f174a) (w 0x24b4497814d0b96 0xa7c00380050002 0x3364254863110d2 0x246427e80d902ea))) (q (q (w 0x7e0038039030a 0x7ec42c815d03b9 0x24e2013c4fd0b96 0x232432c80271cca) (w 0x44968039003e 0x240c2891901b2 0x37d200fc005000e 0x83410882b1024a)) (q (w 0x232432c80279b06 0x5c417289390166 0x17c4348859065a 0x36427e8009003e) (w 0x24ac496891911c2 0xe40028001000e 0x20400d401f830a 0x24744728147045a)))))) (q (q (q (q (q (w 0xcac42b40b38002 0x544088832d02ba 0x237c11680b300d2 0x44402080688223) (w 0x106479891f0166 0x282c6f681fb10ad 0x4dc3398b65108e 0x2cc46f8041118e)) (q (w 0xa409583048083 0x1460e804080d3 0x10600f8039030a 0x2ce27f83a50131) (w 0xa1c0088535187d 0x16c6488b2104f6 0xa7c0b68101065a 0x1643b141018352))) (q (q (w 0x1eec07e87071496 0x2cc1b1810101a2 0x5ec0ac885703c6 0x4c4194810716c6) (w 0x29344cd873715ca 0x1df43c183c70ca6 0x1b2c589813f150e 0x247c14f8e0d1baa)) (q (w 0x24742c888df11e6 0x9c42b40598002 0x1cec19687e31bda 0x2474479891f0152) (w 0x231c32c8303025e 0x153c00088df00b2 0x61401c80050082 0x4e480e4027803e)))) (q (q (q (w 0x2f4c020c673090a 0x5443bf83330676 0x64c00d40598ce6 0x1a6c49e88fb00b2) (w 0x6e11680011276 0x166000884f1275 0x196402c81930cdd 0x6e116801b1196)) (q (w 0x3c4252873b0f85 0x16624286730272 0x2fbc42d80651999 0x232c18180590326) (w 0x238c34d801b0cd2 0x24ec47d893d1236 0x14000801f004e 0x45200dc1850072))) (q (q (w 0x61477b88f3123e 0x1bd4337401f8072 0x72013c68b0d5a 0x17fc302860715be) (w 0x200401f838704b6 0x14c4c5879d1072 0x23a42a187bb08aa 0x13dc04c80270186)) (q (w 0xcdc0af83d306f2 0x7c06880d50cb2 0x23cc01188c70442 0x434580b7123e) (w 0x3bdc0c28007029e 0x7600280390036 0x7402e80c30a81 0x14000868b016e))))) (q (q (q (q (w 0x247c003814f02be 0xe400d8ef711e6 0x247c4798145030a 0x6c19b8ef702be) (w 0x1a200ec039030a 0x1cc065401f8442 0x251c002801f1f26 0x19cc09c8126803f)) (q (w 0x2b0c27c8501090a 0x24143e783a48047 0x140478b83a316aa 0x3bc218402789f2) (w 0x4425d84730f9e 0x78c01384330792 0xc4c18a885b02ca 0x7c1348591016a))) (q (q (w 0x232c32c8023128e 0x121456184f31d62 0x23ec49e891b0d36 0x1c0a780b7003a) (w 0x61434580050002 0x6e01c801b066e 0x1a2c4a085df1142 0x58c00d81850072)) (q (w 0x7653688308037 0x1c47080091485 0x2462004c0050036 0x53a00fc007030a) (w 0x14025800909aa 0x2600f849d000e 0x28c28f80c70021 0x15d464e401f9106)))) (q (q (q (w 0x237a011c9910156 0x6c2fc8343001e 0x9540024027800a 0x280401640398036) (w 0x58c01380390012 0xe600483cf004f 0x10fc6cb803114d5 0x61449389290ca6)) (q (w 0xc600280390036 0x6c43eb80350e35 0x2cec260898b0f92 0x241c00884130132) (w 0x362c06a80d107f2 0x24a40af81150ca6 0x61448e891f1236 0x9c00d8031066e))) (q (q (w 0x40048039106e 0x6144634031800a 0x1414b81630062 0x9c24f802c8063) (w 0xc40b180358012 0x235a018c005052e 0x3c4634039879e 0xe401a817d007f)) (q (w 0x6c01886db0dce 0x14e01380050012 0x14c0af840f1195 0x1b9c36d80270072) (w 0x14004801b0062 0x3e00789288073 0x1b9c36780350072 0xd600d80050062))))))) (q (q (q (q (q (q (w 0xc436d80070c19 0x2da01cc0050036 0x81a029c00109a6 0x1e7c42383870f8a) (w 0x1f2426087d715ca 0x45406a80d10132 0x33a427f83f70ce6 0x16624d8367066e)) (q (w 0x3bdc0c2891f11e6 0x14c01c80090bf2 0x6c01886db0dce 0x3942034c005004e) (w 0x13e408285d50792 0x134c48d806f090a 0x14c03488fb127a 0xc437386db004e))) (q (q (w 0xe4004801b000a 0x2a947c98df48073 0x11fc03a8c6b03fa 0x5640af80e9049e) (w 0xc437380270072 0xd411086590036 0x3bdc5a04035800a 0x1b9c01a8b99128e)) (q (w 0x1401380310d9e 0x4092018c01b0bf2 0x134c10440358686 0x14000800701c2) (w 0x83c057803e8073 0x2400d85f902be 0xe601880270072 0x64426984d50085)))) (q (q (q (w 0x232c05e891a807f 0xe401f818509aa 0xe60028007004e 0xe40048589027d) (w 0x6c2fc834303a2 0x13540c28031000a 0x57c02c4039800a 0xcec38c87be807f)) (q (w 0x21a420c84610666 0x52c0ae85d70baa 0x13f42178673163e 0xb424280d903da) (w 0x1c15c88e511be 0x240c286ad0002 0x1400d85f90686 0x1fac279801680a7))) (q (q (w 0x249c53d8cbf042e 0x247448f88f3007e 0x2bc0c280050002 0xc400d85f902be) (w 0x5e02983670012 0x97c00b8a770f29 0x23cc48f81090e0e 0x2bc48e89bf10e2)) (q (w 0x14000801b0bf2 0xc4029815f030a 0x21ac0cf40178012 0xcb409d81cb077e) (w 0x249c74686ad002e 0x247448f88f3007e 0x57c05781850002 0x14c018801b0bf2))))) (q (q (q (q (w 0xd200bc0050012 0x5c002801b0bf2 0x2174373801e806b 0x6c0028001016e) (w 0x2d400181850d5a 0xd419b87c709e6 0x1200fc02d01b2 0xfe00b81851312)) (q (w 0x7e0188009003e 0x14e2ea83c90141 0x294c03d81810b5d 0x1cac40584850746) (w 0xcdc3e384f90a02 0x347a02cc02d01b2 0x21c5d184bb10be 0x1dbc3ba89911386))) (q (q (w 0x16403181830586 0x121433980530bf2 0x6c01680d9066e 0xfc01a801f0062) (w 0x135447d401f8012 0x5c0028791003e 0x67c03883f4802f 0x36841db828b07c6)) (q (w 0x39c00888770246 0xc4000800707f2 0x11fc00286cf0072 0x5c00740078036) (w 0x348c0fb400f8036 0x368441582250c8a 0x1964018800710ee 0xfe4008802706f2)))) (q (q (q (w 0xe400286cf01ce 0x3e00780078036 0x3bdc00b8b870009 0x3c0138009005a) (w 0x1b646dd4005800e 0x262398194800f 0x3294458844f0739 0x5e1a38236801f)) (q (w 0x574135845d014d 0x31ac019401b80ca 0x7e0b582930236 0x31ac019806b0121) (w 0xc60048917004f 0x9a00fc47f003d 0x190427840278012 0xe62098148806b))) (q (q (w 0x19ba01fc2190429 0x85202cc005018a 0x121c2b040639102 0x1be2e587fc80d3) (w 0xb6c41b83a516a9 0x1ee64580ba80e7 0x6ec13a8d13038d 0x37f42b04087800a)) (q (w 0x2e269800a8123 0x2acc2a083390281 0x32743ca87e31032 0xda466082690352) (w 0x2660af8ff30602 0x360a050c9931d55 0x1ba051c4ef055a 0x1934023406f8b22)))))) (q (q (q (q (q (w 0xca054c0050faa 0x1a2055c331037e 0x5840288227045e 0x1ac0964069800a) (w 0x44298831a815f 0x137431e85bf01c6 0xd7c2168b8d1bde 0x2ce00280cd1596)) (q (w 0x1f3409a824900c5 0xf440048c33012a 0x22428c809f02ca 0x1403a81611596) (w 0x40f46158ca080c7 0x10ec0194089995a 0x12400282410e1e 0x90c10e81f500a2))) (q (q (w 0x432024c00502c2 0x3340134095800a 0x25448b80051596 0x36c044409582d6) (w 0x22627d84f502ba 0x22a40a9810f0061 0x144034803e813f 0xd5c168806d055a)) (q (w 0x1412181610482 0x16cc1af8392807f 0x249427984fd12d2 0x2d600281610016) (w 0x27fc4cd8b7b0215 0xdac62540b7800a 0x121c72a40bd82be 0x90412180c385b2)))) (q (q (q (w 0x249433980bd11da 0x258c05a81610016 0x2d458c40c7800a 0x34c66c40cb92c6) (w 0x18cc3188d2b1a5e 0x6dc196894d016e 0x258c0b08957004a 0x24944cd8c9b13fe)) (q (w 0x266c64180050016 0x1f94010879f0f0a 0x2d40af80cb0fde 0x25ac005892512c6) (w 0x192c1524025818e 0x24d405ac5b31bc2 0x23b4012802d12d2 0x2c49281610092))) (q (q (w 0x2ba012c00512c6 0x218c13f808f19be 0x6640198a1b19a2 0x1a641688509019e) (w 0x1aac354832106d6 0xd7c3c6896b175a 0x25a449a8c490b66 0x249427984fd005a)) (q (w 0x30a024c0050016 0x474169408f800a 0x12458c4097812e 0x20dc012837904ee) (w 0x170a057c96311aa 0xdf464d8c831e5a 0x1e7c39c899b195a 0x30e0af87ef0fca))))) (q (q (q (q (w 0x255c0058925015e 0x941bc82770092 0x2be46a8963106e 0x394c656837d05bd) (w 0x1fbc3cf87850e72 0x5c4a681a91632 0xd7c0af8957124a 0x140058c4912d6)) (q (w 0x2bc0168969126a 0x24941bc82770092 0x235401289630016 0x9844b44017906e) (w 0x2c49284f309fa 0xdc418c8788804b 0x19cc356839f0076 0x7c7f5403b800a))) (q (q (w 0x24d406689630a82 0x23b412080250076 0x2c492896912c6 0x21fc431401f800a) (w 0x25ac2a0804982ba 0x23b41208025003e 0x1aca00fc00512c6 0x1a3c34982231112)) (q (w 0x90401289570ce6 0x266c4b4896311da 0x7c3f189c30fca 0x7e00288d5002e) (w 0x9040248fbb1269 0x7c4b582cb000a 0x904012800b124a 0x144b1801711da)))) (q (q (q (w 0x258c00b88ed0b36 0x40c5f48cbc802f 0x13f40598968803f 0x14e435686f709e6) (w 0x24944768fe7126a 0x318c03140258016 0x140b080b30d3a 0x192c0e7831a8093)) (q (w 0x14066863f0c9a 0x124625896880c7 0x5840128a5710c6 0x14e42fc86ad0dee) (w 0x24941b58fe7126a 0x14476815f0016 0xfe2fc803e804b 0x1c2c00885ef190d))) (q (q (w 0x126002867d1596 0x1aa45d785bf0056 0x25a449a867d06be 0x249427984fd005a) (w 0x944b585f90016 0x122015c005007e 0x14cc0318acf031e 0xb44b4893506be)) (q (w 0x140b0800b124a 0x15842d385f28093 0x2bc32286be815f 0x57c0b0865d0a66) (w 0x328c49a40af800a 0x12434586f9015e 0x17e400589250a72 0x944b588ed02be))))))))) (q (q (q (q (q (q (q (q (w 0x122057c02b007e 0x24416b40498bf2 0x2904327864b0e9a 0x14cc066831b05c6) (w 0x1400a81610cba 0x545508934802b 0x2bc06780490d16 0x17e400589250056)) (q (w 0xfc012896b11da 0x1d3a00ac8d5002e 0x282c6268ac901b6 0xf44c989c315c2) (w 0xd4c3ca87990f3a 0xdac13b8e5314c6 0x20dc1bc815f04d2 0x17e44ab800b124a))) (q (q (w 0x9600288d5002e 0x17e404a904110c5 0x2b843f480888057 0x1e400d87230e4a) (w 0x77a00dc4f30ebe 0x22c0ff81a30312 0x1c843af8ccf0866 0x33d437f80790e92)) (q (w 0x1c9c65680a7014a 0x3e743f787390eb2 0x194135845d0036 0x34c04a886302ba) (w 0x23b401580cf01ae 0x25a449a835f004a 0x2c4928837005a 0x5c2fc88d512ae)))) (q (q (q (w 0x2a2200dc005002a 0x57c1b58025065a 0x2c49284fd11aa 0x322c046839a804b) (w 0x334120819d0066 0xc2015c00502ca 0x191403181e90a56 0x140b280cd0482)) (q (w 0x218c0158b510093 0x13f47c6805f126a 0x1bbc339800b124a 0x1ab400b85f90d16) (w 0x6c01288ed0a72 0x318c18d4063802a 0x142b1856f076e 0x190c326864f00f3))) (q (q (w 0x33412085f905ae 0x27c44a64089800a 0x322c431800f08ba 0x19cc044819d0056) (w 0x1ab42fc868b0dde 0x3e00281670a72 0xc405882330ac1 0x218c01580491102)) (q (w 0x3340b3800f02ba 0x18c01d80cf126a 0x1bbc01288ed0482 0x1ab400d868b09fa) (w 0x235400589250a72 0x1400a80170bf2 0x193c04b870a801f 0x3d414d831b0332))))) (q (q (q (q (w 0x1e341a9800d0a66 0xd7c32e812904ee 0x24940168969126a 0x5400b85f90016) (w 0x36002800f12d6 0x6e2b181ab0ac1 0x1f4385824912bd 0x32240b281231b4a)) (q (w 0xd4c387845310c6 0x9dc37c87db1f3a 0x255c29c83790186 0x5400b85f911aa) (w 0x13f4345800f12d6 0x140058925001a 0x9c24a8078804b 0xdc024829b0722))) (q (q (w 0x59c32e8533019a 0x2f4c49a402b800a 0x17e402f88630056 0x3c4b58015002e) (w 0x2c492800d09fa 0x1e2015c02511da 0xdd404140378bf2 0xecc01e82e100e6)) (q (w 0x158c019877d0f9e 0x1427e856f0036 0x193c1578037126a 0xb5c321829d0c9a) (w 0xac06780d701a6 0x5c46a8957106e 0x3c0058925001a 0x1ea00dc005004a)))) (q (q (q (w 0x2d8a015c1670a66 0x1fc20b402f805e 0x27c0f88df70062 0x33c01788630126) (w 0x844015893517a6 0x6c0cc819d0e16 0x17e401288ed02ce 0x3c4b58015002e)) (q (w 0x2c492800d09fa 0x57c6f8400f800a 0x3c196824111da 0x2c492800d09fa) (w 0x360028015002e 0x3e4158dbd0645 0x146c025820f0335 0xadc46f8927099a))) (q (q (w 0x5600283430016 0x5e01684cd0095 0x38a446b4015802a 0x56006800b002a) (w 0x6e00283490689 0x1d12012c40f0089 0xedc008402b8bc6 0x1c2c02b802b120e)) (q (w 0x1400786451a46 0x24a4015c6530d9e 0x9600588df004a 0xca018c4fd0179) (w 0xb541c5818b055e 0x2f9c00d80cf0402 0x13340188939090a 0x13f40b080c50b12)))))) (q (q (q (q (q (w 0x140af8343004a 0xde0618d008063 0xd0c01284fd0a9a 0x13f4550803102be) (w 0x2872018c343004a 0x19cc047832d1c82 0x162426688f111c2 0x1427e8161018a)) (q (w 0x20c44578f1c8077 0xe7c0118b3906e2 0x7a011c0050ce6 0xfbc0678a2f1ed2) (w 0x7e00280570152 0x3c38586451a45 0x1b3c00f800f800a 0x121401188f10ca6))) (q (q (w 0xec0d484cd11c2 0x9427e803111ca 0x23a00fc3430002 0x19cc6748023865a) (w 0x584062858911b2 0x231c345818d001a 0x32012c0050016 0xaa431d4031899a)) (q (w 0x390419c857306da 0x4646258e2d01a6 0x57c339813319d2 0x214201dc005090a) (w 0x33c4808a2f00ca 0x15c05483b307de 0x236432986cf001e 0x9401888c90076)))) (q (q (q (w 0x23340c688c102be 0xd0c00f88c7119e 0x1a2c00680010016 0x2be2007c005002a) (w 0x248a00ac6730046 0x223200fc00b002e 0x33c16c84a11b92 0x1334499848517ce)) (q (w 0x2c4918161018a 0xa6460b4023800a 0x7c34584fd0046 0x252c4a988a102be) (w 0x234c00589230002 0x3e0068837001e 0x1b41f887ff1119 0x1c2a00fc00502c2))) (q (q (w 0x14403481c7048a 0x8e0028161003e 0x9a403786331455 0xbdc0f240258352) (w 0x1411a40319f3a 0x83c0118928808b 0x13342fc800b1232 0x1400680c5001e)) (q (w 0x12c27e80148093 0x3d2a00ac15f1fce 0x1bd42428059116a 0x2c0cd8939160e) (w 0x5840af83790a72 0x85202bc005018a 0x14403481c7048a 0x140b0801b003e))))) (q (q (q (q (w 0x540118056803f 0x17e40b080c50092 0x14006800f099a 0x241c8178010802b) (w 0x262011c6530d8e 0x2c8401189271b16 0xd9402d806510ae 0x128c1808cfd078e)) (q (w 0x133400589191252 0x942c881a904d2 0xb4025402382be 0x1ac0388032804b) (w 0x1664682831e8093 0x15e27e81a90532 0xf5461982490e15 0x48c25b801100fa))) (q (q (w 0x140b2861b0092 0x1ffc02280328023 0x59430d80270022 0x24bc01b4011800a) (w 0x8c01284fd00ae 0x13340af80150b22 0x5641b800d001e 0x8e00280c5003d)) (q (w 0x24b460581db1f7d 0x2c26680150412 0x8a00ac00d0002 0x8e006800f0bf2) (w 0x3400a8e4511ad 0x23644278d94804f 0x233400588c7001e 0x9c0068001002a)))) (q (q (q (w 0xe1464d8376806f 0x1f942e7879f1336 0x9a43ed8d550fde 0x57c27e8b0b0b22) (w 0x32b41a781028093 0x1f94010873913fe 0x1334464813d0fde 0x116c22a84fd02be)) (q (w 0x233401b86ad0092 0x8c013800d0002 0x3c00588c7119e 0x24a200ac015106e) (w 0x133430889191c1a 0x1401f800b056e 0x332010c00b11be 0x5c0104027800a))) (q (q (w 0x94c17e81e0806f 0x59c047839502fe 0x19cc6c282630482 0x1644706803709fa) (w 0xde00280210352 0x217406782cf09dd 0x13f40178f8d02ce 0x9042668025125a)) (q (w 0x401b88e504c6 0x42017c0050042 0x34c33b40098012 0x2f4c64e841301ae) (w 0x22008c8e71ee2 0x2c4c1e4801103c6 0x133439688e10d96 0x447888530ca6))))))) (q (q (q (q (q (q (w 0x16440d480310bf2 0x84017801709fa 0x2f4c06780a28023 0x90426688671272) (w 0xc400882630c22 0x5c27e81a90b22 0x460028021005e 0x2044728ea30a25)) (q (w 0xbc00880050002 0x3c00688370046 0x213c0124011802a 0x133400088cd1192) (w 0x34007800b118e 0x1844006400f8022 0x3c46c80151182 0xb4a006c0050022))) (q (q (w 0x14131400f800a 0x5600282fa8023 0x105a00bc00505ad 0x141554021800a) (w 0xbe00281888047 0x672018c0050331 0x141644037800a 0x15e00283c08093)) (q (w 0x112a02cc0050869 0x14256405f800a 0x1a6002834080c7 0x138a035c0050481) (w 0x14274406d800a 0x1ce002850880e3 0x184203cc0050c01 0x14385407b800a)))) (q (q (q (w 0x1fe002856e80fb 0x2f62040c0050fa9 0x1406e4083800a 0x22e00281e88113) (w 0x186a046c00505fd 0x143ff408f800a 0x24e00280e28123 0x31204ac0050381)) (q (w 0x140b04097800a 0x26e002809a8133 0x9d200cc0050031 0x14183409f800a) (w 0x11e00280468147 0x250a002c00506b5 0x3a2052c00d099a 0x16c0d08bbd00ea))) (q (q (w 0x8041b5805103ea 0x25c2c4801b128e 0xdac700401b8132 0x6a470040518352) (w 0x144015894680b7 0x246c000893b0036 0x238a00dc00b001a 0x294495801b0686)) (q (w 0x6e00689411286 0x19cc4cd8cc5016d 0x146265801a8057 0x1d60058079160d) (w 0x1d426a840f1269 0x2f9a028c01b00a2 0x1d60d78399203a 0x14426a8d1d12d5))))) (q (q (q (q (w 0xcb405b40518036 0x1e64cd84f902ee 0xca053c4d511d9 0x8405d8e9d009a) (w 0x1fc41580851b5a 0x340c144808b0c8a 0x1bb4035839b13c2 0x34053834313be)) (q (w 0x258a028c01b00a2 0x6e00d805109aa 0x6c028cbc111a9 0x17e400f401b801a) (w 0x250c00fc0970036 0x254614408b801a 0xe5204ac59103c2 0x254396825300d6))) (q (q (w 0x1d4440c8ea903ca 0xdc400880a10e5e 0x1bc70088e306de 0x24ec0d485cb0b22) (w 0x19cc04589430002 0x294021892b160e 0x6c006800b1236 0x34d2021c4cb0023)) (q (w 0x16ac347408b9d52 0x1c1c5aa87631e2e 0x2c1c0128e7a812f 0xfc20788ec814b) (w 0x2c02180a5126a 0x135400d8011191a 0x103c46840a78022 0x2c052867300de)))) (q (q (q (w 0x4402180a7191a 0x11f4644406f8036 0x25c43182530172 0x206475481e5012a) (w 0xdbc1b8872f0ea2 0x14c6828b130142 0x6a42e585911dc2 0x12144ab80a50ce6)) (q (w 0x26c0194053926a 0x2941cf8934812b 0x2c0088043191a 0x10c04e89348153) (w 0x3e541d0409d929a 0x50c3db876d0aae 0x69c16e87a3090a 0x61a057c4850ce6))) (q (q (w 0x141c28780850a4a 0x24404d8021008e 0x174404b803d0066 0xa9c42386af0b92) (w 0x25fc59c8ae5053a 0x19cc00885f9106e 0x156403f84850036 0x1f0c754806b015e)) (q (w 0xdc404e88310e5e 0x14c4a680a906de 0x24d44ab88ed02de 0x323400580a5106e) (w 0x6c0088043014e 0x4600884d500de 0xe64383806101fd 0x31343198b4b0ec6)))))) (q (q (q (q (q (w 0x264c4cd8ae105c2 0x1e5c3cc81af0362 0x9b41c289a30f2a 0x752010c15b0406) (w 0x10e49a803d801a 0x322403e82471151 0x14e04781fd0012 0x218c23e81730a4e)) (q (w 0x255c41b8021171e 0xb401f88ed12d6 0x24944a1801b0bf2 0x10c005800d0022) (w 0xa0405580768043 0x171c34181170452 0x367c1db85230d2e 0x15646d485630ac2))) (q (q (w 0x2f2a030c96b0132 0xb41cc80750792 0x11641fe406f890a 0x5e428084f91f2a) (w 0xce42d58b0b17aa 0x2f9a03ac26d02b6 0x1bc67a84a301be 0xb458980751e5a)) (q (w 0x56c1b28369090a 0x15c43d98e9280eb 0x56c242802d00de 0x15fc74987b480df) (w 0x1e7c73a8a3500f2 0x1f3c3e986330c6e 0x20dc25f8bcf0fae 0x1de242802d0036)))) (q (q (q (w 0x2d543b18f171615 0x1dc1e483cb19ea 0x1bc71d80d701a6 0x6c41b815b00ea) (w 0x1be1b28369005a 0x2e3c431847d00a5 0x84293816900de 0xfc4768061129a)) (q (w 0xc4a1895712d6 0x6c2fc800d0086 0x2c00889250132 0xa9c0454003803e) (w 0x2ce4209872f0f86 0x1a0c01a81e2803f 0x1d40b488630012 0x255c41b88ed00b6))) (q (q (w 0x25ac2938925126a 0x17e44a1894d0b22 0x44005800d0036 0x22010c03d0006) (w 0x1d440f288631152 0x5bc2e48e3d0142 0x6a42c88021000e 0x25ac2938003129a)) (q (w 0x6c2fc80111286 0x13407d4007801a 0x2404788a900ce 0x26aa010c01b0bf2) (w 0x840568155110a 0x25ac00281690a4e 0x444a18007007a 0x16006801b0bf2))))) (q (q (q (q (w 0x327400f4007899a 0x216c0b280211d4a 0x1ec47182691dae 0x16443658b130792) (w 0x24ac01284850352 0x246c49e89471276 0x6c00688370016 0x1c00280010022)) (q (w 0x135400240018006 0x3402840018002 0x1ce45fa40018002 0x1eb44df884919ea) (w 0x29ec80e868f1982 0xdb41b3801d1696 0x4e4134815b14e6 0x276a001c4850ce6))) (q (q (w 0x1634785a908be 0x8c03980890065 0x21c000809f0146 0x302003c0010132) (w 0x205c10a400d899a 0x8c013803301f2 0xdc17980490023 0x8c07b80b50062)) (q (w 0x258c4b480010cca 0x9a400c8c228037 0x4041894d0b96 0x114431401f800e) (w 0x87c00888dd0126 0x272403482170446 0x25342c889690972 0x4600380010106)))) (q (q (q (w 0x1c2c889cb0f29 0xdb400889428043 0xcb400d801f06ce 0x31940d080211566) (w 0x253400380190046 0x132c00d80010106 0x4090871e8023 0x379471e824d02ae)) (q (w 0x3dc65385330192 0x400380830046 0x25ac33e801b0bf2 0x2b62008c9690022) (w 0x4427e86730032 0x6e4a18001001a 0x2aea00fc16501d5 0x6c339801906f6))) (q (q (w 0x250c006801109fa 0x278c74040218002 0x1cc406d40258672 0x640bf802f0056) (w 0x218a017c0070002 0xbc0ef8065003e 0x645ab87550e8e 0x8400384b91392)) (q (w 0x3dc179836706da 0x13f463281a10cca 0x20c00680111286 0xbe00080230036) (w 0xbc63180391c45 0x13f41b68367004a 0x644a1801b0042 0x443398001001a)))))))) (q (q (q (q (w 0x38b44a1401b8996 0x6400d85cb0996 0x20c4a68011001a 0x474023400d8002) (w 0x8c0e6807d009e 0x4600380010106 0x55c01b811f002d 0x3e41258033023a)) (q (w 0x3dc14a80270022 0x14cc0008023194e 0x1b46538533003e 0x400380830046) (w 0x5a006c00d12d6 0x3200bc0370126 0x23bc499400d899a 0x3a00dc001011a))) (q (q (w 0x24d2007c0cf065a 0x15c000401f801a 0xac0678be28043 0x84072803700be) (w 0x19bc373892b09fa 0x1964046804b0036 0x2c48c8933003e 0x3400080190046)) (q (w 0x13f40078aba8037 0x19cc00080230266 0x13f401d400f805a 0xb6c4a689571286) (w 0x30401680010106 0x5a405d40258036 0x2046d680ba804f 0x18fc175807f1056)))) (q (q (w 0x252015c1690002 0x8c1db850f00aa 0x5a017c1690002 0x55200bc0010046) (w 0x1646d0824b1b5a 0x2ccc61a40318092 0x159c431832d0b4e 0xefc0498045002e)) (q (w 0x20ac6d64035806e 0xd72014c0270052 0x36b401381550416 0x1c0418017005e) (w 0x401182f902d2 0x401182f90062 0x9e015847b02d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,182),(1,172884213875445638383925652472756424744977),(2,34714410584686511510029950871269631431689281863696),(3,40),(4,1148549861274763409),(5,213),(6,1761345),(7,6788973829609944162336),(8,1148539962448470166),(9,140203907621047),(10,12953526455),(11,1540229),(12,12281454625),(13,7516897345),(14,1715941285406056551),(15,16643702849),(16,2039958),(17,1499315),(18,1117015861413937217),(19,1117025213840040086),(20,614091105568043993875333955716),(22,8322211925),(25,9798992004),(26,9150184108038042427433),(32,1416267480067650669642932407658787813928058924),(46,38388006967746292936835104),(49,136353871831094),(53,1581245),(56,12349530285),(57,12349489285),(65,1892535),(70,16711622839),(82,117661972267093),(95,8892199941622528737425),(96,2031700),(137,76775939693601595272650837),(156,38387896287281850008354895),(241,9408947495057036632224),(481,4169256927622238306312),(988,3318097),(1278,1148519072331612310),(1337,314474553079777614144353992736),(1341,14905541226988472623148),(1445,14020088513050473668653),(1627,132506252222648),(1793,1148518522240155798),(1827,563003285574426656),(2005,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2613087 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0xa2015c035000d 0xac7d5802700e2 0x4339802512c6 0x6e00d80c1005a) (w 0x4c005800d09ad 0x400d896b12c6 0x3b40398032801b 0x234011802101e6)) (q (w 0x36000800d0027 0x6e01684fd00b9 0xc09c80410009 0x745a58a7b0f72) (w 0x6c539836d06ce 0x9a400c85cb0ce6 0x255c486802d090a 0x7c060894d0b22))) (q (q (w 0x1c00680010106 0xb400c8e468007 0x1600f80c10002 0x380c0aa824b0021) (w 0x5a008c0010046 0x447d583c3065a 0x78c004886300ca 0x17e400c808302d2)) (q (w 0x250c29380010cbe 0x34001896b000a 0xe0008013000e 0xb6c47680631269) (w 0x23b2002c0030002 0x1ac05f40038006 0x3c0ac815d10c6 0x540028cb71286)))) (q (w 0x2c49280010006 0x1c0898962800f 0x2c49284b9014a 0x140008083129a) (w 0x1cc7d540058d5a 0x54002896b13fa 0x4c00080230006 0x2)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h11 h12 h15 h28 h44 h47 h58 h59 h64 h78 h79 h81 h95 h100 h108 h114 h116 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u101 Z1890 101),Z2871⟩,⟨⟨(R u78 Z291 78),Z4009,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1219,Z2057,(R u121 Z3138 121)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u44 44),Z4090,(R (R u12 (R Z587 u11 11) 12) u44 44),(R (R u12 (R Z587 u11 11) 12) u44 44)⟩,Z1425,Z2346,Z3321⟩,⟨Z894,(R (R Z1628 u28 28) u64 64),Z2636,Z3577⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R u101 Z1933 101),Z2901⟩,⟨⟨Z371,Z4032,Z371,Z371⟩,(R u57 Z1242 57),(R (R Z2138 u44 44) u58 58),Z3204⟩,⟨⟨(R u78 Z701 78),Z4119,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u85 Z1478 85),(R u79 Z2415 79),Z3384⟩,⟨Z936,Z1659,(R u101 (R u85 Z2742 85) 101),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),(R Z3261 u95 95)⟩,⟨⟨(R u78 Z722 78),Z4137,(R u78 Z722 78),(R u78 Z722 78)⟩,(R Z1525 u14 14),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3470⟩,⟨Z979,(R u114 Z1755 114),(R u114 Z2797 114),Z3694⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3914,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1195,(R Z2034 u36 36),(R u121 Z3039 121)⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u101 Z2304 101),Z3304⟩,⟨⟨Z797,Z4161,Z797,Z797⟩,(R u78 Z1546 78),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3522⟩,⟨(R Z1011 u28 28),Z1811,Z2839,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4017,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1223,(R u57 Z2074 57),Z3155⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4095,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1433,Z2361,Z3327⟩,⟨(R Z908 u50 50),Z1643,(R Z2643 u116 116),Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z2909⟩,⟨⟨Z391,Z4036,Z391,Z391⟩,Z1256,(R (R Z2143 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨(R u78 Z706 78),Z4123,(R u78 Z706 78),(R u78 Z706 78)⟩,(R u85 Z1493 85),Z2420,Z3403⟩,⟨Z945,(R u37 (R u1 Z1678 1) 37),Z2767,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4055,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1325,(R u108 (R u100 Z2251 100) 108),Z3292⟩,⟨⟨(R u79 Z765 79),Z4149,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u78 Z1532 78),Z2464,Z3495⟩,⟨(R Z983 u81 81),Z1782,Z2806,Z3713⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,Z1200,Z2045,Z3085⟩,⟨⟨Z505,Z4074,Z505,Z505⟩,Z1375,(R u101 Z2313 101),Z3308⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R Z4165 u60 60),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,Z1558,Z2594,Z3546⟩,⟨Z1016,(R u100 Z1848 100),Z2849,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64)⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,Z1227,(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4099,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R Z1444 u76 76),(R u78 Z2371 78),Z3335⟩,⟨Z923,Z1650,Z2654,Z3612⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z1957,(R u57 Z2924 57)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,(R u121 Z1274 121),(R u108 Z2154 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u78 Z713 78),Z4128,(R u78 Z713 78),(R u78 Z713 78)⟩,Z1504,(R u79 Z2426 79),Z3433⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),(R Z2778 u50 50),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1180 u95 95),Z2009,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z462 12),Z4060,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1336 u122 122),(R u108 Z2261 108),Z3296⟩,⟨⟨(R (R u79 Z773 79) u95 95),Z4153,(R (R u79 Z773 79) u95 95),(R (R u79 Z773 79) u95 95)⟩,(R u78 Z1538 78),(R u108 Z2474 108),Z3508⟩,⟨Z989,(R u100 Z1796 100),Z2814,Z3719⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3989,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1205,(R u100 Z2049 100),Z3105⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,(R Z1389 u95 95),Z2325,Z3312⟩,⟨(R u78 Z817 78),Z1571,Z2604,Z3564⟩,⟨Z1029,(R u108 (R u100 Z1859 100) 108),Z2853,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3826,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1077 21),(R u37 Z1908 37),Z2893⟩,⟨⟨(R u79 Z344 79),Z4028,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1233,(R u121 Z2109 121),Z3188⟩,⟨⟨(R u79 Z656 79),Z4114,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u21 Z1449 21),(R u78 Z2375 78),Z3342⟩,⟨(R u114 Z927 114),(R Z1655 u95 95),(R u37 (R u21 Z2716 21) 37),Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,Z1288,Z2170,Z3245⟩,⟨⟨(R u78 Z718 78),Z4132,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1515,Z2435,Z3439⟩,⟨Z969,(R u100 Z1751 100),Z2793,Z3668⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,Z1190,Z2021,(R u121 Z3029 121)⟩,⟨⟨(R u12 Z475 12),Z4064,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1340 u122 122),Z2276,Z3300⟩,⟨⟨Z777,(R Z4157 u60 60),Z777,Z777⟩,(R u78 Z1542 78),(R u121 (R u114 Z2516 114) 121),Z3515⟩,⟨Z999,(R u100 Z1800 100),Z2826,Z3735⟩⟩,⟨⟨⟨Z247,Z3999,Z247,Z247⟩,Z1215,Z2053,(R u57 Z3117 57)⟩,⟨⟨Z558,Z4084,Z558,Z558⟩,(R Z1393 u95 95),Z2335,Z3316⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,(R Z2616 u59 59),Z3570⟩,⟨(R Z1039 u116 116),(R u37 Z1875 37),Z2859,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1048 21),(R u101 Z1891 101),Z2872⟩,⟨⟨(R u78 Z293 78),(R Z4011 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1220,Z2064,(R u121 Z3143 121)⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),Z4092,(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44)⟩,Z1427,(R Z2353 u14 14),Z3322⟩,⟨Z897,(R (R Z1629 u28 28) u64 64),Z2639,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R Z2906 u116 116)⟩,⟨⟨Z372,Z4033,Z372,Z372⟩,(R u57 Z1245 57),(R Z2139 u44 44),(R Z3205 u122 122)⟩,⟨⟨(R u78 Z702 78),Z4120,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u85 Z1481 85),Z2416,Z3394⟩,⟨Z941,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2201 108),(R Z3262 u95 95)⟩,⟨⟨(R u78 Z723 78),(R Z4138 u60 60),(R u78 Z723 78),(R u78 Z723 78)⟩,Z1527,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3472⟩,⟨Z980,(R u114 Z1757 114),(R u114 Z2798 114),Z3707⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z3915 u60 60),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1196,(R u100 Z2042 100),(R u121 Z3040 121)⟩,⟨⟨(R u78 Z502 78),Z4070,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 Z2307 101),Z3305⟩,⟨⟨(R (R Z801 u14 14) u15 15),(R Z4162 u60 60),(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,Z1548,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3524⟩,⟨(R Z1013 u28 28),Z1817,Z2840,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1896 101),(R Z2881 u64 64)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4018,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1224,(R u57 Z2076 57),Z3158⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4096,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,Z1435,(R u78 Z2362 78),Z3328⟩,⟨Z920,Z1644,(R Z2644 u116 116),Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R Z2910 u116 116)⟩,⟨⟨Z396,Z4037,Z396,Z396⟩,(R u121 Z1265 121),(R u108 Z2144 108),(R Z3210 u122 122)⟩,⟨⟨(R u78 Z707 78),Z4124,(R u78 Z707 78),(R u78 Z707 78)⟩,(R Z1496 u95 95),(R u79 Z2421 79),Z3410⟩,⟨Z946,(R u101 (R u65 Z1692 65) 101),Z2768,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3898,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4056,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1326,(R u108 (R u100 Z2254 100) 108),Z3293⟩,⟨⟨(R u79 Z768 79),Z4150,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1533,(R u108 Z2467 108),Z3500⟩,⟨(R Z984 u81 81),Z1785,Z2811,Z3715⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3983,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1201,Z2046,(R u108 Z3088 108)⟩,⟨⟨(R Z509 u76 76),Z4075,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1377,(R u101 Z2316 101),Z3309⟩,⟨⟨(R u79 Z811 79),(R Z4166 u60 60),(R u79 Z811 79),(R u79 Z811 79)⟩,Z1560,Z2598,Z3547⟩,⟨Z1017,(R u108 (R u100 Z1849 100) 108),Z2850,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),Z1905,Z2887⟩,⟨⟨(R u79 Z334 79),Z4024,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1228,(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4100,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R Z1445 u76 76),Z2372,Z3337⟩,⟨(R u114 Z924 114),Z1651,(R (R (R Z2671 u36 36) u50 50) u60 60),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R u121 Z1277 121),(R u108 Z2156 108),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u78 Z714 78),Z4129,(R u78 Z714 78),(R u78 Z714 78)⟩,Z1507,(R u79 Z2427 79),Z3434⟩,⟨Z959,Z1712,(R u114 Z2790 114),Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2011,(R u121 Z3026 121)⟩,⟨⟨(R u12 Z463 12),Z4061,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1337 u122 122),(R u108 (R u100 Z2263 100) 108),Z3297⟩,⟨⟨(R (R u79 Z774 79) u95 95),Z4154,(R (R u79 Z774 79) u95 95),(R (R u79 Z774 79) u95 95)⟩,Z1539,Z2485,Z3509⟩,⟨Z990,(R u100 Z1797 100),Z2815,Z3721⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3990,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1206,(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z555 79),Z4081,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1390 u95 95),Z2329,Z3313⟩,⟨(R u78 Z818 78),(R Z1574 u15 15),Z2606,Z3566⟩,⟨Z1036,(R u108 (R u100 Z1862 100) 108),Z2855,Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R u21 Z1078 21),(R u37 Z1910 37),Z2894⟩,⟨⟨(R u79 Z346 79),Z4029,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1234,Z2112,Z3192⟩,⟨⟨(R u79 Z660 79),Z4115,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u21 Z1452 21),Z2376,Z3351⟩,⟨(R u114 Z928 114),(R Z1656 u95 95),(R u37 (R u21 Z2719 21) 37),Z3617⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,(R u21 Z1131 21),(R Z1983 u47 47),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z429 u11 11),(R Z4047 u60 60),(R Z429 u11 11),(R Z429 u11 11)⟩,Z1305,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3258⟩,⟨⟨(R u78 Z719 78),Z4134,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1518,Z2450,Z3441⟩,⟨Z970,(R u114 (R u100 Z1752 100) 114),Z2794,Z3670⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z1191,Z2025,(R u121 Z3036 121)⟩,⟨⟨(R Z484 u14 14),Z4065,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1341,(R u37 Z2281 37),Z3301⟩,⟨⟨(R u12 Z794 12),Z4158,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u78 Z1543 78),(R u114 Z2574 114),Z3517⟩,⟨Z1001,(R u100 Z1801 100),Z2829,Z3742⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4003,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1216,(R u100 Z2054 100),(R u57 Z3118 57)⟩,⟨⟨(R Z562 u76 76),Z4085,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1421,Z2340,Z3317⟩,⟨(R u21 (R u1 Z847 1) 21),Z1608,(R Z2618 u59 59),Z3572⟩,⟨(R Z1040 u116 116),(R u37 Z1879 37),Z2862,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1050 21),(R u101 Z1892 101),Z2875⟩,⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,(R u57 Z2067 57),(R u121 Z3144 121)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4093,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1429,(R Z2354 u14 14),Z3323⟩,⟨Z900,(R (R Z1631 u28 28) u64 64),(R Z2641 u116 116),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R Z2907 u116 116)⟩,⟨⟨Z378,Z4034,Z378,Z378⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨⟨(R u78 Z703 78),(R Z4121 u60 60),(R u78 Z703 78),(R u78 Z703 78)⟩,(R u85 Z1482 85),(R u79 Z2417 79),Z3395⟩,⟨Z943,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3633⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3884,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1316,(R u108 Z2205 108),(R Z3263 u95 95)⟩,⟨⟨(R u79 Z751 79),Z4139,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u78 Z1529 78),(R (R Z2461 u44 44) u64 64),Z3488⟩,⟨Z981,(R u114 Z1758 114),Z2799,Z3708⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3916,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1197,(R u100 Z2043 100),(R u121 Z3041 121)⟩,⟨⟨(R u78 Z503 78),Z4072,(R u78 Z503 78),(R u78 Z503 78)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u101 Z2310 101),Z3306⟩,⟨⟨(R u79 (R u78 Z805 78) 79),Z4163,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,Z1554,(R (R u114 Z2592 114) u122 122),Z3525⟩,⟨(R Z1014 u28 28),(R u100 Z1845 100),Z2841,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R Z2883 u64 64)⟩,⟨⟨(R u79 Z331 79),Z4019,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1225,(R u57 Z2080 57),Z3178⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z4097 u60 60),(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1438,(R u78 Z2365 78),Z3331⟩,⟨Z921,Z1645,(R Z2645 u116 116),Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R Z2911 u116 116)⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,(R u121 Z1268 121),(R u108 Z2145 108),Z3211⟩,⟨⟨(R u78 Z708 78),Z4126,(R u78 Z708 78),(R u78 Z708 78)⟩,Z1500,(R u79 Z2424 79),Z3417⟩,⟨Z953,(R u101 (R u65 Z1698 65) 101),Z2769,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,Z1328,(R u108 (R u100 Z2257 100) 108),Z3294⟩,⟨⟨(R (R u79 Z771 79) u95 95),(R Z4151 u60 60),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,(R u78 Z1536 78),(R u108 Z2472 108),Z3501⟩,⟨(R Z985 u81 81),(R Z1787 u36 36),Z2812,Z3716⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3985,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1202,Z2047,(R u108 Z3097 108)⟩,⟨⟨(R u79 Z550 79),(R Z4076 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1381,(R u101 Z2317 101),Z3310⟩,⟨⟨(R u79 Z812 79),Z4167,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1562,Z2600,Z3557⟩,⟨Z1020,(R u108 (R u100 Z1853 100) 108),Z2851,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1906 37),Z2888⟩,⟨⟨(R u79 Z335 79),Z4025,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1229,(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z650 78),Z4101,(R u78 Z650 78),(R u78 Z650 78)⟩,(R Z1446 u76 76),(R u78 Z2373 78),Z3339⟩,⟨(R u114 Z925 114),(R Z1653 u95 95),(R (R Z2672 u36 36) u60 60),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R u121 Z1280 121),(R u108 Z2158 108),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u78 Z715 78),(R Z4130 u60 60),(R u78 Z715 78),(R u78 Z715 78)⟩,Z1511,(R u79 Z2428 79),Z3436⟩,⟨Z967,(R (R Z1735 u36 36) u50 50),(R u114 Z2791 114),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3905,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2019,(R u121 Z3027 121)⟩,⟨⟨(R u12 Z473 12),(R Z4062 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1338 u122 122),(R u108 (R u100 Z2266 100) 108),Z3298⟩,⟨⟨(R (R u79 Z775 79) u95 95),Z4155,(R (R u79 Z775 79) u95 95),(R (R u79 Z775 79) u95 95)⟩,(R u78 Z1540 78),Z2488,Z3510⟩,⟨Z992,(R u100 Z1798 100),Z2823,Z3722⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3995,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1213,Z2051,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z556 79),Z4082,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1391,Z2330,Z3314⟩,⟨(R u78 Z819 78),(R Z1577 u15 15),Z2613,Z3568⟩,⟨(R Z1037 u116 116),(R (R u100 Z1867 100) u116 116),Z2856,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u37 Z1911 37),Z2899⟩,⟨⟨(R Z349 u69 69),Z4030,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,Z2117,Z3198⟩,⟨⟨(R u78 Z698 78),Z4117,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u21 Z1455 21),Z2411,Z3353⟩,⟨(R u114 Z929 114),(R Z1657 u95 95),(R u37 (R u21 Z2720 21) 37),Z3618⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),(R Z3259 u95 95)⟩,⟨⟨(R u78 Z720 78),Z4135,(R u78 Z720 78),(R u78 Z720 78)⟩,(R Z1521 u14 14),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3445⟩,⟨Z971,(R u100 Z1753 100),Z2795,Z3684⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3911,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1193,Z2031,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z491 78),Z4066,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1352,(R u37 Z2285 37),Z3302⟩,⟨⟨(R u12 Z795 12),Z4159,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1544,(R u114 Z2586 114),Z3519⟩,⟨Z1005,Z1808,Z2837,Z3746⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4005,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1217,(R u100 Z2055 100),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z576 12),Z4086,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1422,Z2341,Z3318⟩,⟨(R u21 (R u1 Z849 1) 21),Z1609,(R Z2619 u59 59),Z3574⟩,⟨(R Z1041 u116 116),(R u37 (R Z1888 u5 5) 37),Z2865,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R u101 Z1894 101),Z2878⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4015,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1222,(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),Z4094,(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,Z1431,(R u78 Z2359 78),Z3325⟩,⟨(R Z906 u50 50),(R (R Z1632 u28 28) u64 64),(R Z2642 u116 116),Z3598⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R Z2908 u116 116)⟩,⟨⟨Z379,Z4035,Z379,Z379⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨⟨(R u78 Z705 78),Z4122,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u85 Z1490 85),(R u79 Z2418 79),Z3399⟩,⟨Z944,(R u37 (R u1 Z1677 1) 37),Z2753,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1322,Z2222,Z3291⟩,⟨⟨(R u79 Z761 79),Z4140,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1530,(R u108 Z2462 108),Z3491⟩,⟨Z982,Z1765,Z2803,Z3710⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3917,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1199,(R u100 Z2044 100),Z3050⟩,⟨⟨(R u78 Z504 78),Z4073,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1369,(R u101 Z2311 101),Z3307⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z4164,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,Z1557,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3545⟩,⟨(R Z1015 u28 28),(R u108 (R u100 Z1846 100) 108),Z2842,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R Z2884 u64 64)⟩,⟨⟨Z332,Z4020,Z332,Z332⟩,Z1226,(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4098 u60 60),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R Z1441 u76 76),(R u78 Z2370 78),Z3333⟩,⟨(R u114 Z922 114),Z1647,Z2646,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z401,Z4040,Z401,Z401⟩,(R u121 Z1271 121),(R u108 Z2147 108),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u78 Z709 78),Z4127,(R u78 Z709 78),(R u78 Z709 78)⟩,Z1501,Z2425,Z3432⟩,⟨Z954,(R u101 (R u65 Z1703 65) 101),(R Z2776 u50 50),Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,Z1331,(R u108 (R u100 Z2260 100) 108),Z3295⟩,⟨⟨(R u79 Z772 79),Z4152,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1537,(R u108 Z2473 108),Z3505⟩,⟨(R Z986 u81 81),(R Z1788 u36 36),Z2813,Z3718⟩⟩,⟨⟨⟨Z179,Z3987,Z179,Z179⟩,Z1203,(R u100 Z2048 100),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u79 Z551 79),Z4077,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1388 u95 95),(R u101 Z2320 101),Z3311⟩,⟨(R u79 Z813 79),Z1566,Z2601,Z3563⟩,⟨Z1026,(R u108 (R u100 Z1855 100) 108),Z2852,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u37 Z1907 37),Z2889⟩,⟨⟨(R u79 Z343 79),Z4027,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1230,(R u121 Z2106 121),Z3186⟩,⟨⟨(R u78 Z651 78),Z4102,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1447,(R u78 Z2374 78),Z3341⟩,⟨Z926,(R Z1654 u95 95),(R u37 (R u21 Z2710 21) 37),Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R Z1282 u81 81),(R Z2168 u122 122),Z3239⟩,⟨⟨(R u78 Z717 78),Z4131,(R u78 Z717 78),(R u78 Z717 78)⟩,Z1513,Z2429,Z3437⟩,⟨Z968,(R u114 (R u100 Z1750 100) 114),(R u114 Z2792 114),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3907,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2020,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z474 12),Z4063,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1339 u122 122),(R u108 (R Z2272 u76 76) 108),Z3299⟩,⟨⟨(R (R u79 Z776 79) u95 95),(R Z4156 u60 60),(R (R u79 Z776 79) u95 95),(R (R u79 Z776 79) u95 95)⟩,Z1541,(R Z2511 u50 50),Z3512⟩,⟨Z993,(R u100 Z1799 100),Z2824,Z3724⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3997,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1214,Z2052,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z557 79),Z4083,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1392 u95 95),Z2332,Z3315⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1579 u15 15),(R Z2615 u59 59),Z3569⟩,⟨(R Z1038 u116 116),(R u37 Z1873 37),Z2858,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u37 Z1913 37),Z2900⟩,⟨⟨Z353,(R Z4031 u60 60),Z353,Z353⟩,(R u57 Z1239 57),Z2135,Z3199⟩,⟨⟨(R u78 Z700 78),Z4118,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u21 Z1458 21),(R u79 Z2412 79),Z3359⟩,⟨(R Z930 u81 81),Z1658,(R u101 (R u85 Z2736 85) 101),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4049,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3260 u95 95)⟩,⟨⟨(R u78 Z721 78),Z4136,(R u78 Z721 78),(R u78 Z721 78)⟩,(R Z1524 u14 14),(R (R Z2457 u44 44) u47 47),Z3447⟩,⟨Z972,(R u114 (R u100 Z1754 100) 114),(R u114 Z2796 114),Z3689⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3913,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1194,(R Z2033 u36 36),(R u121 Z3038 121)⟩,⟨⟨(R u78 Z492 78),Z4068,(R u78 Z492 78),(R u78 Z492 78)⟩,(R (R Z1363 u28 28) u59 59),(R Z2299 u47 47),Z3303⟩,⟨⟨(R u12 Z796 12),Z4160,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u78 Z1545 78),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3521⟩,⟨(R Z1010 u28 28),Z1810,Z2838,Z3747⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4006,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1218,(R u100 Z2056 100),(R u121 Z3137 121)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u28 28),Z4089,(R (R u12 (R Z586 u11 11) 12) u28 28),(R (R u12 (R Z586 u11 11) 12) u28 28)⟩,Z1424,Z2343,Z3319⟩,⟨Z883,Z1614,(R Z2620 u59 59),Z3575⟩,⟨(R u21 Z1044 21),(R u101 Z1889 101),Z2869,Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
