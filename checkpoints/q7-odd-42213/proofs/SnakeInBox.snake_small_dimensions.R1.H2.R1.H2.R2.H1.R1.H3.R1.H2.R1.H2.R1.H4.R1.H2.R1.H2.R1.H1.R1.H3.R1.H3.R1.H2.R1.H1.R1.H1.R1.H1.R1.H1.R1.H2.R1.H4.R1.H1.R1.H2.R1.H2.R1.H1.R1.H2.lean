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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 3154436111) (lf 12396644407632502292496) (lf 68726792364093)) (node (node (lf 11745239183) (lf 117661971955796) (lf 11745239183) (lf 11745239183)) (lf 1387137825643986964) (lf 14967070875) (lf 3326211)) (node (lf 12684845197) (lf 139100906021045) (lf 13208364209916567371846) (lf 3522871)) (node (lf 100617059377319) (lf 13893165191) (lf 62129856946257) (lf 3309933))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 62125695688721) (lf 16174948497) (lf 1153060608667254972)) (node (node (lf 1204243) (lf 139652339056726) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 16980353243) (lf 3522833)) (node (lf 122056529363086) (lf 69823350956087) (lf 909419) (lf 3547567)) (node (lf 10920688686960707141640) (lf 114362498449544) (lf 9445818464107209818288) (lf 3449251))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 1531274456545771588) (lf 141304359002305)) (node (node (lf 10182981059645083369476) (lf 2031851) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 864792845495992488) (lf 140202699579599) (lf 3227941)) (node (lf 15101075617) (lf 141300197695665) (lf 139104396091565) (lf 3391829)) (node (lf 385069) (lf 6241787981) (lf 2056371) (lf 9663963152))) (node (node (node (lf 9731907717) (lf 138551351017536) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 1843415) (lf 141303419248833)) (node (lf 1252047979033018374) (lf 1126003273486450842) (lf 1859683) (lf 3326251)) (node (lf 99517145063557) (lf 14295867589) (lf 110620845065368920025317422) (lf 3440993)) (node (lf 7315234853) (lf 14027448519) (lf 17249018041) (lf 12214255651)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 14027448465) (lf 1711436585126035516)) (node (node (lf 13892968591) (lf 15772319828) (lf 13892968591) (lf 13892968591)) (lf 103916265447589) (lf 53332555817045) (lf 3457285)) (node (lf 12684894357) (lf 139101174472885) (lf 131407143297191) (lf 3211583)) (node (lf 127005875314855) (lf 127008023109831) (lf 13577312605488510795824) (lf 3285391))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 62126769446957) (lf 5839167571) (lf 210015244730430)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 135252279746726) (lf 14832804045) (lf 3293463)) (node (lf 14899429518) (lf 11732417495893935570990) (lf 1958123) (lf 3227975)) (node (lf 10920940892388331913224) (lf 1695949) (lf 1007699) (lf 3391869))) (node (node (node (lf 891803995215036551) (lf 138550679928886) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751766673) (lf 14832804051) (lf 141304358904033)) (node (node (lf 12147925125) (lf 17047576702) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 9371954918371161194702) (lf 3326247)) (node (lf 303139) (lf 1153027620096835744) (lf 15906480301) (lf 3539285)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 1126035161941164210) (lf 13087408144))) (node (node (node (lf 1207006484530069517) (lf 14362001475) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12282405043) (lf 16711950549) (lf 9482770506746634698944)) (node (lf 153933775536136) (lf 68723570860085) (lf 15906414757) (lf 3227955)) (node (lf 11611185285) (lf 14295801989) (lf 140203907735759) (lf 3539297)) (node (lf 15906250925) (lf 14966972615) (lf 8389615707) (lf 14362001443)))) (node (node (node (node (lf 1597575) (lf 16644374568) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 15101206733) (lf 139105067049149)) (node (node (lf 82209907429036952849055752) (lf 139652204838996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 846777897163571348) (lf 68725987057749) (lf 3383707)) (node (lf 846764701211852940) (lf 12685058221) (lf 1108012517094375590) (lf 3326271)) (node (lf 127005875298439) (lf 14027382981) (lf 132507192107185) (lf 3441009))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 5839151123) (lf 1153061709118619886)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 15101321435) (lf 3424537)) (node (lf 6510092321) (lf 35738356260913) (lf 68727060930637) (lf 3195211)) (node (lf 101716705222821) (lf 1695939) (lf 679987) (lf 3539325))) (node (node (node (lf 1140924421) (lf 116561118134336) (lf 1140924421) (lf 1140924421)) (lf 132504104607913) (lf 14832803989) (lf 141304224751841)) (node (node (lf 954862087049461892) (lf 16913465468) (lf 954862087049461892) (lf 954862087049461892)) (lf 8254890043) (lf 1585320401323032608) (lf 3457321)) (node (lf 1351717) (lf 680003) (lf 69826572574823) (lf 3490135)) (node (lf 1532079) (lf 15906480325) (lf 16712130743) (lf 126453501706256))) (node (node (node (lf 13758472325) (lf 16107044931) (lf 13758472325) (lf 13758472325)) (lf 12282388627) (lf 1794139) (lf 3187075)) (node (lf 1794203) (lf 68723570810925) (lf 129757540286628) (lf 3473717)) (node (lf 30239724216359) (lf 14295801989) (lf 140203773452463) (lf 3408231)) (node (lf 15906349229) (lf 14966972559) (lf 17114833147) (lf 1925155)))) (node (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 35737416622121) (lf 123709085556881) (lf 1153060609606910172)) (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 12839492372788973043788) (lf 3293453)) (node (lf 990895282450497676) (lf 9298023808194401697964) (lf 197919610052710) (lf 3440961)) (node (lf 1384489) (lf 1630345) (lf 132507057660081) (lf 3359091))) (node (node (node (lf 73735) (lf 116560447045686) (lf 73735) (lf 73735)) (lf 97318524493969) (lf 14430134419) (lf 1148555360443678942)) (node (node (lf 3556941829) (lf 139653412798566) (lf 3556941829) (lf 3556941829)) (lf 106115288703145) (lf 17114603743) (lf 3195163)) (node (lf 1581217) (lf 1441187619047604256) (lf 16980517101) (lf 3342667)) (node (lf 792726454291169416) (lf 1925339) (lf 2023635) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 12885778496) (lf 92918464454791) (lf 92918464454791)) (lf 8855301943827497320616) (lf 14967038151) (lf 141304224555201)) (node (lf 712711) (lf 12685107355) (lf 15101321437) (lf 3195179)) (node (lf 10773096719422698307588) (lf 1728707) (lf 69826572574767) (lf 3277149)) (node (lf 3288703013) (lf 1695823) (lf 16577781975) (lf 138548129792016))) (node (node (node (lf 1216014783430647814) (lf 16912449603) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 33538661834789) (lf 14832853203) (lf 3252619)) (node (lf 10805797013) (lf 106115557187765) (lf 61029942616135) (lf 3408183)) (node (lf 56627600613383) (lf 12027664488512300269574) (lf 8855513644349823500462) (lf 3539303)) (node (lf 3288719399) (lf 62128917192783) (lf 17114816699) (lf 17046683683))))) (node (node (node (node (node (lf 286725) (lf 116559507521576) (lf 286725) (lf 286725)) (lf 4228243471) (lf 12396716465226540220432) (lf 1711436586065690716)) (node (node (lf 13892722831) (lf 123159530176596) (lf 13892722831) (lf 13892722831)) (lf 11363464594523139899412) (lf 14698569883) (lf 3350935)) (node (lf 14832328845) (lf 16980091067) (lf 13208364209916567371814) (lf 3178813)) (node (lf 96218610196615) (lf 15503909063) (lf 62129454063665) (lf 3342701))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 35737416605737) (lf 132506252353681) (lf 2089087)) (node (node (lf 172051) (lf 126458870415456) (lf 172051) (lf 172051)) (lf 1107986675685277862) (lf 15101305037) (lf 3277077)) (node (lf 14899478682) (lf 69823350956079) (lf 876643) (lf 3178821)) (node (lf 10920940892388331929636) (lf 647245) (lf 1153054011731607728) (lf 3187075))) (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 106114751766697) (lf 1531274456545771540) (lf 141304358969585)) (node (node (lf 12147925139) (lf 16912449643) (lf 12147925139) (lf 12147925139)) (lf 1116994424628740264) (lf 14967038159) (lf 3309861)) (node (lf 12953329809) (lf 869298094524989600) (lf 132507057627309) (lf 3424597)) (node (lf 483373) (lf 7315529805) (lf 1859795) (lf 98965710602256))) (node (node (node (lf 11342520453) (lf 139650862661696) (lf 11342520453) (lf 11342520453)) (lf 3557187603) (lf 16711950551) (lf 9482770506747171700960)) (node (lf 270357) (lf 1548349) (lf 13060772241828601151522) (lf 3457327)) (node (lf 12148088997) (lf 1679557) (lf 140203907735783) (lf 3473761)) (node (lf 7315365933) (lf 14966989007) (lf 140754200477880) (lf 12885426211)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 132506252353743) (lf 141304224768237)) (node (node (lf 927837190414786694) (lf 131955623329876) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716973625493) (lf 68725987057755) (lf 3482023)) (node (lf 14832607393) (lf 12953559213) (lf 1108016365720846534) (lf 3244351)) (node (lf 100617059360903) (lf 127007486173319) (lf 13577312605488242360368) (lf 3342703))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (lf 35737416572945) (lf 6107603027) (lf 210015244632126)) (node (node (lf 12013756563) (lf 16644833376) (lf 12013756563) (lf 12013756563)) (lf 135252212596902) (lf 16980353237) (lf 3326231)) (node (lf 1318945) (lf 11732696719620923932718) (lf 1925347) (lf 3293511)) (node (lf 97318121824421) (lf 1679555) (lf 1007667) (lf 3416479))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 14295916741) (lf 141304358904001)) (node (node (lf 14295408773) (lf 16644964464) (lf 14295408773) (lf 14295408773)) (lf 4228358203) (lf 1843297) (lf 3375401)) (node (lf 319523) (lf 1153027619828400288) (lf 139104127393965) (lf 3359063)) (node (lf 1433773) (lf 14832771277) (lf 17114800375) (lf 116557896908816))) (node (node (node (lf 9731940485) (lf 14362894422) (lf 9731940485) (lf 9731940485)) (lf 12550840499) (lf 2040021) (lf 9482770504547611443392)) (node (lf 155035032051730) (lf 35738221977645) (lf 15839543492) (lf 3375413)) (node (lf 12148056197) (lf 1613957) (lf 140203907735727) (lf 3228003)) (node (lf 12684992677) (lf 16040714439) (lf 8389615675) (lf 15033172003)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 16174948557) (lf 141304224653533)) (node (node (lf 97316510998665) (lf 123159664394326) (lf 97316510998665) (lf 97316510998665)) (lf 828761849185206420) (lf 68725987057741) (lf 3178761)) (node (lf 990879889287708812) (lf 139100905971885) (lf 1108016365720617126) (lf 3350935)) (node (lf 819750800968704134) (lf 1630405) (lf 141303419363537) (lf 3457393))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 91882494582086001678942224) (lf 14698586323) (lf 1153061709118619870)) (node (node (lf 3556941843) (lf 131956831289446) (lf 3556941843) (lf 3556941843)) (lf 106115288719529) (lf 15101321431) (lf 3473689)) (node (lf 53330676293649) (lf 35738356260897) (lf 68727060930605) (lf 3244363)) (node (lf 101716168319113) (lf 1794255) (lf 1666398938913718322) (lf 3359103))) (node (node (node (lf 2751537157) (lf 117660629778496) (lf 2751537157) (lf 2751537157)) (lf 132503030800529) (lf 990909030104334484) (lf 141304224751809)) (node (node (lf 450579) (lf 17047683198) (lf 450579) (lf 450579)) (lf 4228341811) (lf 193520556802080) (lf 3506473)) (node (lf 29140078370853) (lf 811075) (lf 62129856897103) (lf 3539287)) (node (lf 1925295) (lf 15906611405) (lf 17114783975) (lf 15771762704))) (node (node (node (lf 13758734477) (lf 16107724912) (lf 13758734477) (lf 13758734477)) (lf 12550824083) (lf 6241869907) (lf 3195139)) (node (lf 12550627475) (lf 11658630518499585720364) (lf 15839297700) (lf 3506485)) (node (lf 56628003282983) (lf 1630279) (lf 131407143362735) (lf 3424615)) (node (lf 15906218125) (lf 16040714383) (lf 16980599003) (lf 16107044899)))) (node (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 132505178579089) (lf 1153060609606910140)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228309043) (lf 15101305051) (lf 3211535)) (node (lf 990895282853150860) (lf 35738356244535) (lf 1621357445551800360) (lf 3473729)) (node (lf 22542605918217) (lf 1712325) (lf 1153054011731837136) (lf 3391859))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 14698569875) (lf 141304359002361)) (node (node (lf 5704425477) (lf 16107044971) (lf 5704425477) (lf 5704425477)) (lf 136902151184565) (lf 140202699612375) (lf 3244315)) (node (lf 1843361) (lf 1441187618913386528) (lf 16175177933) (lf 3178833)) (node (lf 828755251310133384) (lf 1053962173398220994) (lf 2023603) (lf 3473791))) (node (node (node (lf 9731907719) (lf 15772155968) (lf 9731907719) (lf 9731907719)) (lf 8855234388183685070992) (lf 1108007568553951430) (lf 141303956250849)) (node (lf 712759) (lf 16845873339) (lf 17248821471) (lf 3244331)) (node (lf 10773132750418740527108) (lf 1859779) (lf 69826438291535) (lf 3318163)) (node (lf 4094042157) (lf 5436465223) (lf 16577781943) (lf 139647641436176))) (node (node (node (lf 9731956871) (lf 16913031292) (lf 9731956871) (lf 9731956871)) (lf 33538661720085) (lf 16846135515) (lf 3260675)) (node (lf 12684894363) (lf 12953559227) (lf 57731273252903) (lf 3424567)) (node (lf 56628540203047) (lf 12027736546106338197510) (lf 9372026984762365821102) (lf 3309929)) (node (lf 4228259887) (lf 53331750412305) (lf 16846119099) (lf 98967321215016))))) (node (node (node (node (node (lf 286727) (lf 117659019165736) (lf 286727) (lf 286727)) (lf 7449600047) (lf 15101206735) (lf 1711436586065690684)) (node (node (lf 11745222791) (lf 126458065109076) (lf 11745222791) (lf 11745222791)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3416479)) (node (lf 14832607387) (lf 106115557138605) (lf 13208364209916567142438) (lf 3277117)) (node (lf 127005338443943) (lf 14430036103) (lf 13577312605488510992464) (lf 3162479))) (node (node (node (lf 78582687194285503361908741) (lf 126455917625396) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695672361) (lf 8855446076609906966672) (lf 210015244730478)) (node (node (lf 679955) (lf 15033262176) (lf 679955) (lf 679955)) (lf 135252279746738) (lf 16980386013) (lf 3211543)) (node (lf 122056529363086) (lf 69823216705591) (lf 1007723) (lf 3293509)) (node (lf 10920940888539839889416) (lf 745549) (lf 1153054011597390000) (lf 3219847))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 1531270608053633044) (lf 141304358969569)) (node (node (lf 14295408787) (lf 16913358972) (lf 14295408787) (lf 14295408787)) (lf 1116998273120780456) (lf 17114587351) (lf 3227943)) (node (lf 15100813457) (lf 1153027620096901296) (lf 16980484301) (lf 3473749)) (node (lf 483375) (lf 6241755205) (lf 1859763) (lf 100065222246416))) (node (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (lf 3959873587) (lf 2040023) (lf 9482770506747171700928)) (node (lf 172041) (lf 35738222026805) (lf 1892579) (lf 3178801)) (node (lf 11342749829) (lf 13758931077) (lf 132507192058063) (lf 3490145)) (node (lf 11879686309) (lf 16040730831) (lf 2056315) (lf 548899)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 123709085573265) (lf 141304224768189)) (node (node (lf 44533509398537) (lf 16644735060) (lf 44533509398537) (lf 44533509398537)) (lf 103915996881045) (lf 68725718605909) (lf 3514795)) (node (lf 14832279693) (lf 139101174472877) (lf 1108016365720846502) (lf 3277119)) (node (lf 127005875364007) (lf 127008023044231) (lf 13577312604388730732592) (lf 3375473))) (node (node (node (lf 11074117765) (lf 16644472884) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 5704933395) (lf 141304358887647)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 106115288719541) (lf 16980353229) (lf 3375385)) (node (lf 4362346513) (lf 11732696719070832541742) (lf 2056427) (lf 3342663)) (node (lf 101716168335525) (lf 1794253) (lf 811091) (lf 3441021))) (node (node (node (lf 1140924423) (lf 12885450816) (lf 1140924423) (lf 1140924423)) (lf 132503030833297) (lf 14295916693) (lf 141304358772929)) (node (node (lf 14295670933) (lf 138554572243056) (lf 14295670933) (lf 14295670933)) (lf 4094124083) (lf 53332555735073) (lf 3408169)) (node (lf 417827) (lf 565315) (lf 9298240007368015970476) (lf 3408215)) (node (lf 1532077) (lf 15906513101) (lf 16712130791) (lf 117657408552976))) (node (node (node (lf 11611021453) (lf 15033172035) (lf 11611021453) (lf 11611021453)) (lf 12148170899) (lf 2040033) (lf 9482761497348356702400)) (node (lf 1269907) (lf 68723839311925) (lf 15839543460) (lf 3391797)) (node (lf 810742502202318980) (lf 14295867589) (lf 132507191861423) (lf 3342691)) (node (lf 11611185293) (lf 13893165199) (lf 8523833435) (lf 15435874339)))) (node (node (node (node (lf 106662426886276) (lf 139649252048936) (lf 106662426886276) (lf 106662426886276)) (lf 1071953480082833550) (lf 14027432081) (lf 141304224653501)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 68725718556749) (lf 3293449)) (node (lf 990895282853200020) (lf 16980091061) (lf 9076870067985174806694) (lf 3375425)) (node (lf 1035927981531660455) (lf 13356277897) (lf 141303419363505) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494649641645491191824) (lf 14295916691) (lf 1153061709118554334)) (node (node (lf 5704425491) (lf 16644882534) (lf 5704425491) (lf 5704425491)) (lf 136902151184567) (lf 140202833862863) (lf 3490073)) (node (lf 1297089473536073744) (lf 1441187619047702576) (lf 13429734148749316948012) (lf 3260747)) (node (lf 6789194545579406164104) (lf 1925327) (lf 2056439) (lf 3383707))) (node (node (node (lf 2751602697) (lf 123158187999296) (lf 2751602697) (lf 2751602697)) (lf 132504104607889) (lf 1761367) (lf 141304224686305)) (node (node (lf 712723) (lf 139654889193596) (lf 712723) (lf 712723)) (lf 4228341787) (lf 193520556703776) (lf 3522857)) (node (lf 29139809902597) (lf 1614019) (lf 62129856897071) (lf 3359067)) (node (lf 128655344124076) (lf 15906480269) (lf 17114783959) (lf 131951059927056))) (node (node (node (lf 918828891648401540) (lf 2031683) (lf 918828891648401540) (lf 918828891648401540)) (lf 837769598330101906) (lf 12765696388745191374874) (lf 3219847)) (node (lf 14698111123) (lf 11658900736126696767532) (lf 1892455) (lf 3522869)) (node (lf 30239321546759) (lf 56630687948871) (lf 140203773255855) (lf 3457383)) (node (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 16980598971) (lf 2031651)))) (node (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 16175079633) (lf 1153060609606779068)) (node (node (lf 7674638256168252850312) (lf 16644751446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036711974) (lf 139103053766869) (lf 3440913)) (node (lf 14966546575) (lf 69823350956091) (lf 197919610052648) (lf 3506497)) (node (lf 26940786647049) (lf 1613961) (lf 1153054011731837104) (lf 3506547))) (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 106114751783057) (lf 8043744303020015894674) (lf 141304359002353)) (node (node (lf 5704687637) (lf 16108052592) (lf 5704687637) (lf 5704687637)) (lf 136901614280873) (lf 14967070935) (lf 3277089)) (node (lf 12953329809) (lf 106115557171377) (lf 16175177901) (lf 3293521)) (node (lf 828759099802173576) (lf 1679437) (lf 2056419) (lf 3506559))) (node (node (node (lf 11342520455) (lf 131954281152576) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 1761493) (lf 141303956250817)) (node (lf 5838921747) (lf 12550824091) (lf 15101304993) (lf 3260715)) (node (lf 95119098552453) (lf 1613893) (lf 69826438291503) (lf 3375457)) (node (lf 7315267629) (lf 7449747535) (lf 16577650871) (lf 11274616867))) (node (node (node (lf 96216999387271) (lf 17046683715) (lf 96216999387271) (lf 96216999387271)) (lf 1387141674136125476) (lf 14967070931) (lf 3293443)) (node (lf 14832378011) (lf 139101174472891) (lf 61029808365639) (lf 3473719)) (node (lf 88858040197222780681601030) (lf 14430101703) (lf 9372022478413690945710) (lf 3342697)) (node (lf 7449485359) (lf 62128917192781) (lf 9372081034554964132026) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122137102) (lf 16174948559) (lf 1711436586065559612)) (node (node (lf 13892706439) (lf 14227955796) (lf 13892706439) (lf 13892706439)) (lf 101716973740197) (lf 1810525) (lf 3449251)) (node (lf 10805747853) (lf 12953559221) (lf 127008828350631) (lf 3309885)) (node (lf 100616656707719) (lf 15503777927) (lf 13577312605488510992432) (lf 3211631))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 35737416605713) (lf 1728595) (lf 1720444884832075838)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 1107986675685277862) (lf 139103053717709) (lf 3277079)) (node (lf 14899478670) (lf 69823216672815) (lf 1941739) (lf 3211591)) (node (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 1007715) (lf 3375485))) (node (node (node (lf 13356032135) (lf 16644489270) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 1531274456545656852) (lf 141304358969537)) (node (node (lf 117110136283283) (lf 17046683755) (lf 117110136283283) (lf 117110136283283)) (lf 1116998273120764072) (lf 17114587343) (lf 3309863)) (node (lf 15101075617) (lf 1153027620096901280) (lf 16980484269) (lf 3490133)) (node (lf 876591) (lf 7315497029) (lf 1728691) (lf 105562780467216))) (node (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (lf 92484965266054652776169490) (lf 1843413) (lf 9482770506747171569856)) (node (lf 270345) (lf 68723839311931) (lf 15906660517) (lf 3211569)) (node (lf 12148121765) (lf 1745093) (lf 132507192058031) (lf 3514795)) (node (lf 12685025453) (lf 14027448463) (lf 8523849851) (lf 14227767331)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 132505178595473) (lf 139105067180253)) (node (node (lf 82209907429036952849072136) (lf 138552693194836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 846777897163571364) (lf 53332555767885) (lf 3547567)) (node (lf 14832607373) (lf 16980123837) (lf 1071983720075411622) (lf 3309887)) (node (lf 127005338427527) (lf 8486466157489704943750) (lf 141303419363565) (lf 3408241))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 6107619411) (lf 9445881521099734106334)) (node (node (lf 945853788618653843) (lf 139653010145376) (lf 945853788618653843) (lf 945853788618653843)) (lf 101717107974313) (lf 140202833862875) (lf 3408153)) (node (lf 6509830161) (lf 1581121) (lf 1941613) (lf 3162443)) (node (lf 101716705222823) (lf 1925325) (lf 811059) (lf 3506557))) (node (node (node (lf 2751537159) (lf 13087801408) (lf 2751537159) (lf 2751537159)) (lf 106114751733905) (lf 14832804037) (lf 141304224751857)) (node (node (lf 117110136283269) (lf 139654083887216) (lf 117110136283269) (lf 117110136283269)) (lf 4094124059) (lf 193520556802128) (lf 3424553)) (node (lf 811043) (lf 581699) (lf 1957999) (lf 3424599)) (node (lf 1925293) (lf 14832738501) (lf 16712130775) (lf 123154966773776))) (node (node (node (lf 13758505101) (lf 15033983072) (lf 13758505101) (lf 13758505101)) (lf 12550856883) (lf 136354475983060) (lf 3162371)) (node (lf 1532059) (lf 68723839311917) (lf 15168209060) (lf 3424565)) (node (lf 1368103) (lf 13758931077) (lf 140203773452495) (lf 3359079)) (node (lf 15906218149) (lf 16040845519) (lf 8523833403) (lf 876579)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 132506252353741) (lf 139104127525053)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 12839492374438441861196) (lf 3326217)) (node (lf 990895282853200012) (lf 16980091053) (lf 62129454243881) (lf 3408193)) (node (lf 1035923583082487942) (lf 1712327) (lf 141303419347121) (lf 3539313))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 14698602707) (lf 1153061708850118878)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297257) (lf 15101321423) (lf 3522841)) (node (lf 1319057) (lf 1441187619047702560) (lf 13429788191944845393964) (lf 3293515)) (node (lf 828759099802173604) (lf 1794243) (lf 2023651) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 126456722931776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7084346957107568115856) (lf 188022327492678) (lf 141304224686273)) (node (lf 450567) (lf 12685107379) (lf 1585320401323032608) (lf 3162411)) (node (lf 29140078338053) (lf 1630403) (lf 69826572574799) (lf 3391835)) (node (lf 1417261) (lf 8707854109071898083468) (lf 17114783927) (lf 16644177936))) (node (node (node (lf 1171471) (lf 2031811) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 14967087323) (lf 3227907)) (node (lf 12550627475) (lf 11658900734477227950124) (lf 57731273482311) (lf 3359031)) (node (lf 56628540153895) (lf 56630687883271) (lf 9372026984762366017742) (lf 3506535)) (node (lf 1433647) (lf 1712209) (lf 17114816731) (lf 16912449571)))) (node (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 15101206673) (lf 1139548160517701820)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107957927) (lf 14832853205) (lf 3457297)) (node (lf 10738679950) (lf 35738356211759) (lf 893035) (lf 3522881)) (node (lf 57727112224777) (lf 1712265) (lf 1085498367919390896) (lf 3252619))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 1744981) (lf 141304359002337)) (node (node (lf 46732801122309) (lf 2031723) (lf 46732801122309) (lf 46732801122309)) (lf 136902151184553) (lf 17114587355) (lf 3178789)) (node (lf 15100813457) (lf 141300197728441) (lf 139104396091597) (lf 3375445)) (node (lf 828759099802157192) (lf 5436448837) (lf 2056403) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 16644571200) (lf 92918464454789) (lf 92918464454789)) (lf 3691421747) (lf 16711868629) (lf 141303956119745)) (node (lf 5838921735) (lf 16845856923) (lf 9445746397716005126304) (lf 3309867)) (node (lf 11611218085) (lf 1459208065340948484) (lf 69826438094895) (lf 3408225)) (node (lf 4094009381) (lf 7449731143) (lf 16712130745) (lf 12080021539))) (node (node (node (lf 113809185431687) (lf 17047249022) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125460) (lf 16846151899) (lf 3318163)) (node (lf 10403094669) (lf 12685107381) (lf 61029808136231) (lf 3506487)) (node (lf 88859811120685952352403462) (lf 15503843527) (lf 1974385) (lf 3178861)) (node (lf 4228243495) (lf 62128917192721) (lf 2072701) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x187a46bc37508ad 0xaa246cc2e30956 0x1d82150c2a10b76 0x134c154c6b10f42) (w 0x237613482a491b7 0x237e0648161052d 0x1102470c5e70c51 0x18a2471c6030b52)) (q (w 0x2f413f48e58b52 0x1d2a474c25f11cf 0x1ed437b48eb8f6a 0x1ea2477c6ad11db) (w 0x23ce3af88f18f56 0x23de26988f58c06 0x23e60278053000d 0x72419381710539))) (q (q (w 0x19e435f86db02b2 0x1c33786770ce2 0x16ec2e2850c91f7 0x23fe2a8862691fb) (w 0x17cc480c5390c31 0x12dc25883ba9207 0x241e2f88618920b 0x1eca484c4290885)) (q (w 0x6cc148490b8f6a 0x18ec48341b3852a 0x194c3288854920f 0x243e2da8618921b) (w 0x2446416846b103d 0x217c489c46b10a1 0x17c4320861c922b 0x24663da873e922f)))) (q (q (q (w 0x247622b891b8e96 0x218248fc7ab0e2d 0x218a490c6470c76 0x248e49088d50ca6) (w 0x1872492c7a50e61 0x1ed43ae49278be2 0x1354495c7b31253 0x1a443cc85b2925b)) (q (w 0x24be3d086ee8f33 0x217a498c4c50c65 0x248c46888d30c82 0x24d62eb82a49267) (w 0x1d7c49bc7ab0e81 0x24ee29c84ea9273 0x24a622b89290e95 0x1d9249ec3830a21))) (q (q (w 0x250638e893f8ece 0x247c376494389aa 0x251e2ee82a4928b 0x252643189351065) (w 0x1c0a4a5c7a10e85 0x24e4268494d8f46 0x253e2f8861a89a3 0x1c524a8c3210c51)) (q (w 0x1e9435c49538f6a 0x255647687148d73 0x256619c8957853a 0x7524adc5bb0521) (w 0x80414e495d8486 0x97c14042018406 0x217432788608407 0x18ac31485510bce))))) (q (q (q (q (w 0x172c2e788a092bf 0x258e3da878c92c3 0x1aa24b2c5390c41 0x1eac3c7467f8cfe) (w 0x1b7c3ad87368d53 0xa424b3c1c9074e 0xe1400a496984da 0x72434186e092d7)) (q (w 0x25b647284568dc3 0x18724b7c1870541 0x17d40ea4971862a 0x1aae34186aa92e7) (w 0x524bac7ab0dd9 0x14fc310487790ee 0x1d9c3794977895a 0x111414089798e8e))) (q (q (w 0x25f6138801492f7 0xa824bfc3150521 0x254c3d949818302 0x260e4a2833a92a7) (w 0x1d1a268c4d1088d 0x18ec2f149858ece 0xaf42f149878b96 0x25ae1ab896a9313)) (q (w 0x18a23b7c7b50edd 0x171c153498b8bda 0x12841dd498d8b72 0x26462d88444931f) (w 0x1eca36fc6df0391 0x12944b8496392c6 0x10ec07a84849327 0x265e12381be932b)))) (q (q (q (w 0x26660a084b9024d 0x25fa4cdc95311fd 0x255419b497f84d2 0x24be49787ac92ab) (w 0x167c334499d8c0e 0x26864a2827e933f 0xc8444d86431141 0x268e19d8337045a)) (q (w 0x226c190822d12b1 0x269631d864f1142 0xa724d3c52f09d9 0x8241a149a98642) (w 0x214432388909357 0xc844aa829c935b 0x247e48f87a892ab 0x1eac36649af866e))) (q (q (w 0xf442a649b18dda 0xfa424084c89367 0xcea240c127023e 0xd9c27749b59342) (w 0x26e62fd85c8936f 0x1e1a4ddc5b104fd 0xc8c2b083a7124a 0x1ee43a8896c8f0f)) (q (w 0x1bec37f86870d1a 0x13b237fc321053a 0x1e843a7492582a2 0x26fe22b87b9137b) (w 0x1bfc2d585b112a2 0x27062f8862e8dff 0x1bee3dc87a10df5 0x1b6c4e1c79f0ced)))))) (q (q (q (q (q (w 0xd7427549c5800e 0x15324e4c52f138f 0x272e27584ef03de 0x15340f481ef037d) (w 0x4660798118939b 0x1b3a4e7c31303a9 0x274e3c889d18f42 0x1cca4e7c301139d)) (q (w 0x270e1d380071386 0x13524eac6cf0341 0x23d426749d7927e 0x2766479860691eb) (w 0x9f24edc3711395 0x1ea430249dd84be 0x2786134829293bf 0x25624f1c52f09d5))) (q (q (w 0x3c424249598642 0x3c4250848493cb 0x27a62a284ea93cf 0xa724f5c54509d9) (w 0x59c14749ed84be 0xc0c18b81d493df 0x263e256898e93e3 0x542a5803107ad)) (q (w 0x3bc05383bb03aa 0x27c408d811701e2 0x17cc4ca40a7931e 0x1bc03583bb002a) (w 0x13b24f9c98f014e 0x4dc4f949f582c6 0x27de495862893e7 0x2ba340c6830d01)))) (q (q (q (w 0x165c4d9468384da 0x13b40df84ef03d2 0x180a2cbc2bd02c6 0x30c00a49a7934e) (w 0x27e613785c89367 0x134a4fdc9c70881 0x1d424fec6850ebe 0x1d2c22b47518ece)) (q (w 0x1c8c1af49ff8d22 0xe9c39787238ce2 0x280e1c989e29403 0x544b4c0c312d1) (w 0x30c4bf4a0591be 0x282630584ea940f 0x25fa505c26f03a9 0xccc470497f8192))) (q (q (w 0x1e9c3dc84d30c0e 0x1d3c34886870eba 0x179c21484570e96 0xc844f64a0d8922) (w 0x28460a884ee941f 0x132423e85f30b91 0xeec2a581d49427 0x188430e85f30bea)) (q (w 0x180a50ac98f13e2 0xd742774a1793c6 0x286e2f386069433 0x135a50ec139024d) (w 0xe4c27748f391e6 0x134c4a08336943f 0x24a649484d29443 0x206441081310852))))) (q (q (q (q (w 0x178c22c82bd057e 0x134a511c49106e6 0x4bc4fe4a258262 0x10a414087cd0dda) (w 0x289e05e84910b62 0x1d0c34387ad0c05 0x2645138a298886 0xf540c9820f0412)) (q (w 0x13ac0a881ad0a5e 0x289e05e849109de 0x181c09582e30691 0x1a443ae87a709a6) (w 0x208421484570e96 0x1f1a515c4910576 0x134c095812f013a 0x115c3a586910eba))) (q (q (w 0x28b624888530852 0x285a517c42908ad 0x134c3af86850f52 0x28ac51681311463) (w 0x288c0c9820f0412 0xe641c98397144e 0x17dc1dd85e308b2 0xfa4318852d0bca)) (q (w 0x11c2e6837306ae 0x288e24885070a12 0xcda513c9af0c0d 0x27b2515c27f128a) (w 0x28b63d386910dee 0x269c51683831041 0x150c1dd49a78922 0xd5c2d1859d07c2)))) (q (q (q (w 0x1734511863687c3 0x2f44844a238a12 0x4c440c8853145b 0x1a1c3af874309a6) (w 0x285c3d487ad0d0a 0x27642694a178922 0x11641c98a1693b3 0xac431b86310bca)) (q (w 0x7a42cd4a17856a 0x285c2f14a338b46 0x141c28485cd1446 0x116622c8636942f) (w 0x1164511c46b1101 0x28de06d8838946b 0x1ea451cc9e30c09 0xbb419d87170d0a))) (q (q (w 0x24442f28131045a 0xac44018631122a 0xe4c51b8189056a 0x141c51a85e308d6) (w 0xce251ac5cd0a12 0x168c4454a3b845a 0x64a51ec46b072e 0x28f451fc209035e)) (q (w 0x222a520c0470bc6 0x7a423583970b36 0x14b42fc81d5147a 0x1734520818d0c62) (w 0x285e50b8a350a12 0x181251ac5f903a9 0xbb419d8a41923e 0x291623588389487))))))) (q (q (q (q (q (q (w 0x11ac4484a4781b6 0x291e15a8a469493 0x292e48a86ff1489 0x1352526c16f06e6) (w 0x1d9431286050b02 0x1a1434687b30f52 0x1c5438b871d0d22 0x11ac4014a4f8bce)) (q (w 0x293c19d822d14a3 0x1812527c91105da 0x4c45274a538a66 0x85c19d4a4f922a) (w 0x1a144ef4a558b46 0xcec2cd87170a5e 0x28f423582171116 0x142448882ed072e))) (q (q (w 0xac452789130262 0x288c52385e7149a 0x36c41949df9492 0xafc5258a48947b) (w 0xdcc51189df0312 0x249413e49df82de 0x14bc38b86850dda 0x291e1768a430676)) (q (w 0x277a35bc68f0d6d 0xd2a4efca170706 0xffc26a4a4b8272 0x295e2e685e2949f) (w 0xc844d349df93be 0xafc0d688190dfe 0x205c41885e70bc6 0x141c0b785cd06e6)))) (q (q (q (w 0x252c3d649a78312 0xd74301844714b3 0x296e27684ef0a5e 0x12442838a5d8bce) (w 0x16a42214a5f817a 0x1a343d687470c0e 0x298637786f30d0e 0x297c43182ed11d2)) (q (w 0x26244d380bd0922 0x17342f181ad057e 0x297c52e884a94bf 0x124428385e3035a) (w 0x26244d380bd0312 0x4e41a349a78b9a 0x297e33b800694bb 0x54452d4a638cf2))) (q (q (w 0x9fc14285ab14cb 0x299e24882ed14c2 0x16c434387430885 0x2984303827f0f5a) (w 0x29ae15a85e294d3 0x111a536c25f1096 0x1d1c4e4c6031392 0x1bcc343868d0f5a)) (q (w 0x29b453282810dde 0x287a536c0bd0b9a 0x1a34379828102a2 0x16a42d584430e8e) (w 0x141c533886314da 0x277c05e8a170922 0x20ec5358852943f 0x1cfc348874b08ae))))) (q (q (q (q (w 0xdcc2d8825f0886 0x5442794a678922 0x1bbc532828094db 0x278c30187ad0d0e) (w 0x110a377c5e70922 0x1bba537c429123a 0x1a343a3844706ba 0x299c53282810de6)) (q (w 0xbb428385cd0706 0x287c24885e714d2 0xd223a3c9df017a 0x16c42214a1f8286) (w 0x299637687410502 0x166a533c2090691 0x3bc0914a7187ee 0x29d6171860694e7))) (q (q (w 0x4e43d3819314ce 0x1d2c40c8691056a 0x20842148457141a 0x124402383730706) (w 0x28ec4024a778bce 0x28ee09886ff0642 0x212c53cc0db1141 0x178c41882b10706)) (q (w 0x2b40944a7b8b9a 0xeb426485fd0b92 0xa1c0b5854d002a 0xe5c27584ef0b46) (w 0x132c1ab837f0726 0x83c10483830bfe 0x64c0e581d103a6 0x178c53d8a770562)))) (q (q (q (w 0x285c4ef89a70e8e 0x141c28480470b9a 0x269e21b89b88e8f 0x277e05e82ed14d1) (w 0x285e343876109a5 0x167a3c5c6e10f15 0x29ee1fb8a778a5e 0x1eb453ec4d70c06)) (q (w 0x1d0c34286870ebe 0x29f23a1c4910e82 0x29f6248875d0f4e 0xce253fc3c70c05) (w 0x1c5453e8a81842e 0x19c43bf853494fb 0x26ca541c3a70e5e 0x282c15249b3805e))) (q (q (w 0x2c42234a85831a 0x2a26134828e950f 0x69c36ac68f0da9 0x1c0634787009517) (w 0xa4446f826d0029 0x2a3e0c281d4951b 0x80a548c0ef022d 0x1a3c37a4a93817a)) (q (w 0x1bd64e281c88d1f 0x2a224e2c52f0c05 0x2f45324a9582ce 0x111c0a88a18952f) (w 0x286605e8741152e 0x2a5e2d58a6104fd 0x277e4ef82ed017a 0x72254cc7ff0ff6)))))) (q (q (q (q (q (w 0x16bc14e4a9b8db6 0x16ac2d88a28953b 0x1cce39983a6953f 0x752550c3071409) (w 0xbfc0ea4aa385f2 0xaf45468aa58622 0x2a9e42d8aa4951b 0x181a554c91f0c11)) (q (w 0x1ea42208aab8b52 0x1e4a556c6850e82 0x2abe3b187938f2a 0x2332558c4d70b1a) (w 0x233a559c63b0c86 0x2ace55988d50c9e 0x2ad64b885c10529 0x2ade2fb84bf13c9))) (q (q (w 0x285255cc24503a9 0x1eac3574abb830a 0x26441404abd8dda 0x2b063768741157f) (w 0xa02561c137013d 0xafc2f14ac5817a 0x9d2564c653158f 0xac454440ab8156)) (q (w 0x2b362a3861e9597 0x2372567c7190671 0x151c2764ad18562 0x2b561ae844495a7) (w 0x2f44f688ef01d1 0x2b5e2d5862891df 0x1a56cc9370d5d 0x2812338c6710cde)))) (q (q (q (w 0x3b40914a05857a 0x2b7606d884895b7 0x2a9456589b30521 0x2b424d9c2690562) (w 0xe0c44f8add0b9a 0x2b7e3ca86d09597 0xdcc22b4ae18d66 0x1c391866e95c7)) (q (w 0x14c06a848f0cdf 0x3543374723809e 0x2b0439180e895cb 0x1a4434286ad14ca) (w 0x4c4571874b0e9a 0x62415a881310c2 0x21e43fb80db1092 0x48a391c0bd0852))) (q (q (w 0x3d409b85c908fe 0xdac1dd80150876 0x3a402a87d906fe 0x11143a086850d5e) (w 0x13bc276835d07a2 0x21240c4829f1026 0x17341ab813101b6 0x10a44628507008e)) (q (w 0x20bc3918151017a 0x3d61c1889f1596 0x1c8e43082b515b9 0x3d61c1889f01ea) (w 0xa140ea82e31521 0x272c0a881ef00de 0x4bc3ec84ef09d6 0x270a560c8c50256))))) (q (q (q (q (w 0xfe4027805301aa 0x204c56084d501d2 0x63435686eb0eba 0x1d2c42486910312) (w 0x36c243848f0912 0x19745378457119a 0x21e43fb88c310c2 0x17342f180bd0852)) (q (w 0x13c0298ae49583 0x1ab439f80e9088a 0x123c09880bd0852 0x2b8e2148ae295cb) (w 0x1a443428ae514c9 0x2844571874b0e9a 0x36c42481891026 0x2f407a83931582))) (q (q (w 0x141c1b98acb105e 0x21e43fb8383113e 0x299605e8a6e81eb 0x27f43d44ac18922) (w 0x10a424889289597 0x2b9e1b98ae58262 0x134a51ac52d1469 0xcec38e868d0eca)) (q (w 0x1d960c689b28d1b 0x2ba646489b31061 0x191c42d89b31031 0x28f24d9c18d15d2) (w 0x36c4254ae98c8e 0x2b9c4d98ae915d7 0x1e124d9c04706ae 0x16042b082f3129a)))) (q (q (q (w 0xb2c28f820507ba 0x180c470862503c6 0x1e9c3dc84cf0c0e 0x1d3c34886870eba) (w 0x179c50684570e96 0x124427a83731366 0x53456247858852 0x141c501494d8292)) (q (w 0xdcc56087849367 0x278c54f86ee8f0b 0x228405e85070726 0x12444ef88530c8e) (w 0x1bbe1c187470f0a 0x29f2501c2bd1541 0x19a419089a911da 0x29f642984cb1142))) (q (q (w 0x214c09884911461 0x110c4fe87409463 0x1244550c5a9153f 0x280c42981311462) (w 0x141c02383570726 0x1d1c3c286ef1042 0xce2501c38301ea 0x226c38b822d0536)) (q (w 0x110c3a087430d0a 0x4c424885ab0b62 0x3a406988f88537 0x1d043d489c88e87) (w 0x19dc3a186af0d0a 0xb9c0e486db0cf2 0x226c116868d05de 0x21a42488a7d0c86)))))))) (q (q (q (q (q (q (q (w 0x214c09888970fd2 0x214c098829b1542 0x1543e6429b8922 0x1204095813d01d2) (w 0x180c3d486850d5e 0x22842f3839313c6 0x83c104829b0c8e 0x280c0c9880503ee)) (q (w 0x11c0b784cb1076 0x1e1424885070a12 0x1d941c180f50e8e 0x208444c804706ae) (w 0x3d43a387850dde 0x2a340c9429b8706 0x272650b86ce8e87 0x154097822b0342))) (q (q (w 0x214c09c89aa9407 0xb404c87cd1406 0xa5c1368151002a 0x824107816f0522) (w 0x1ea44f186089357 0x4c44d187170d0a 0x26ac171830710a6 0xd5c1cb83990726)) (q (w 0x16a44fd49ab808e 0x1d0430486070a5e 0x35c00349e38f52 0x72436d86790cee) (w 0x278c4fdc2ef05ce 0x225c3f488690922 0x1c5c4fd89a293c7 0x214c09889e30d0a)))) (q (q (q (w 0x61440289ab0576 0x1d9441d874303ee 0xa6c05880b50176 0x225c44c86ef1042) (w 0xd5c3c288690fd2 0x1d1c1c18507008e 0xd0a07ac0f50922 0x28f4429429b827a)) (q (w 0x3d432983830ddf 0x1e1638483288e87 0x15641d387310f4a 0x98431286290aae) (w 0xd745088ac50b56 0x1d9440c80bd088a 0x11c1ab848f0912 0x216c42c884d0a0e))) (q (q (w 0x1d2c348873f0dd6 0x115c3a786870f72 0x1d3e14c83730852 0x1d3c3b28a651031) (w 0x248c42d885d0e86 0x11c1b9835710a6 0x193c32983830bfe 0x27f450c474381ea)) (q (w 0x2a7a3a7c1310a0e 0x253433749a38852 0xd3406a80d90dd6 0x1ab4074801d091e) (w 0x2f439f84450262 0x115c3a586910852 0x26ae3a783730852 0x2a4c33c801b14bd))))) (q (q (q (q (w 0x1a440e486eb0db6 0x35c17282eb043e 0x25544ac86f701a6 0xc8412f89a911de) (w 0x23be07883ba8def 0x4dc0538117082a 0x1e8435840a793e2 0x29a4d4c71912ab)) (q (w 0x2264050801500d6 0x19d435280e093c7 0x1f344f188f90ce6 0x1bdc1ab804f00aa) (w 0x4c443487e9112e 0x1a9613782e08ceb 0xeec0ea89e381e2 0x13b44f58ad30c16))) (q (q (w 0x1a2c36881a102a2 0xdfc33a80e90d66 0x63440289f1045a 0x226c37b883b0312) (w 0x1fa444b88991142 0x1d3c24389ab10d2 0x11c0b78357017a 0x4c4327863b0a0e)) (q (w 0x1ac4be8a128ceb 0xdfc3e180a713e6 0x135424383f707fe 0x634348875d09a6) (w 0x1bfc22b88170e96 0x20c4414882b0852 0x132c1b983571042 0x4c4283804702de)))) (q (q (q (w 0x281c4bf80148d17 0x11c1ab82b10da3 0x1f1409b84808e9f 0x1a443ae84d507fe) (w 0x1bfc22b88450e96 0x2bac09884cb06e6 0x28140c9897d841e 0x5bc1ab874f062a)) (q (w 0x1d0c33a868b008e 0xe0c07a863b0c9e 0x6823a7c4290b9a 0x1f3414a805502a2) (w 0x49c094813701f2 0x9743438a130d9e 0x2694107871906fe 0x20140c98a3b045a))) (q (q (w 0x1d9418a883b140a 0x1d3c44c88a11136 0x1d0c09886750d16 0xdcc1ab863b0c9e) (w 0x11c0b784cb0b9a 0x19d61c180f50a0e 0x1a1c02a815113a9 0x3e438c87cd052a)) (q (w 0x12040948a3b026e 0x17042f88a131142 0xd5c18a898f0c3a 0x8b444c84cb06e6) (w 0x17c4318468b900a 0x64c107868a8d9f 0x1a2e023816f1312 0x22643458abb0581)))))) (q (q (q (q (q (w 0x178c283835701b6 0x173407a867506fe 0x20ea345c32f0706 0xe0c1b9868b145e) (w 0x36c422468b8e96 0x28fc2d1889b0e87 0x178c28480470d16 0xe0c2e68675072e)) (q (w 0x1d3e44c8a148d17 0x1d3a4bfc8c91429 0x6341b98357145e 0x3d433a837f0d16) (w 0x2852345c74b0706 0x1b3c450474f831a 0x634367897e931f 0x1b3c425497f8b9a))) (q (q (w 0x28524bfc5cd12fe 0x210c2d1842912fa 0x5bc1ab8a3f1076 0x25f63118509008e) (w 0x186421484871251 0x2696293852d1132 0x28524d5c5ab0c49 0x25fc4be818d134a)) (q (w 0x178c284837306ae 0x3d433a837f072e 0x25f609883830b9a 0x1bdc51d82bd1041) (w 0x21a43f488971136 0x263a37bc1310dfe 0x28fc2d186f701b6 0x14241cb80470532)))) (q (q (q (w 0x1a2c348871512fa 0x3d42e686750bc6 0x1a2e1b9816f0706 0x1bde42982b51075) (w 0x1d3e42d874f1065 0x64c187813914cd 0x1d3c56482b512fb 0x173402385e306ae)) (q (w 0xa64564897c8e9f 0x1a2c3a782990dde 0xe0c07a867506fe 0x288a07ac0470b9a) (w 0x1a2e07a86758706 0x1a2c2358a4d1121 0x3d4284818d0d9e 0xc743c5468b8b9a))) (q (q (w 0x189431482050ac2 0x11ac4448a148ac3 0x1a2c07a835706fe 0x20e406d86748d17) (w 0x178c34582b508d6 0x2202345c0f50b9a 0x20e437f86ef8706 0x18ec448816f06e6)) (q (w 0x3d4345865310a2 0x109c50485c88e9f 0x1d74348874b08ae 0xdcc1fb839109aa) (w 0x1e2e1b184ea8723 0x17242f9860b0776 0x1a443a58457084e 0x22241b983570eba))))) (q (q (q (q (w 0x22241ab89f292fb 0x25f426a83ff0f96 0xdfc4408a130722 0x1d3c0c6829f0706) (w 0x141c02384cb0b9a 0x4c4327888b0c76 0x3d4345865310a2 0x1bfe37f86748723)) (q (w 0x18ec448816f06e6 0x3d4345865310a2 0x1d3c36888388e9f 0xe4407a804706ae) (w 0x5b401680a68da3 0x13ac27787cb0a8e 0x135426983ff090e 0x298a053c8890eba))) (q (q (w 0x72400a86db002e 0x2a1415281d704e2 0x10c406c831d0646 0x1d2c3d9845711ca) (w 0xe4c33a80a70d22 0xd5c0c4818d06fe 0x1f9c283804706e6 0x2244444888710ca)) (q (w 0x4c4327888b0c76 0x214436885cd0722 0x29e07a868b0ca6 0x224405386ff1071) (w 0x3d40b7837310a2 0x11ac345863b0ca6 0xe461b884ee814f 0x289a33ac1390685)))) (q (q (q (w 0x2202345c5e70642 0x3d41c186d181b6 0x11c1ab87651072 0x1bfe07a846b1112) (w 0x22a3a7c1390235 0xd0c240824907da 0x191c542830b0272 0x11c26585cd056a)) (q (w 0x36c41c84551112 0x3d4053888f0e8e 0x4c41168a428ecb 0x624401876510a2) (w 0x29c44780db1072 0x26cc07a86ff103e 0xcec4ff87148ecb 0x26b409882ed045a))) (q (q (w 0x200c3b285a90bce 0x1d1c06d88390312 0x207c1b980a7111e 0x3a23b2c0f50dfe) (w 0x23e4358897d8172 0x1d8433b8687000e 0xf7436d84d50cf2 0x291c11185610392)) (q (w 0x2384312831d0646 0x221c43287e709ea 0x179c32e88510262 0x158644586431122) (w 0x1354302821714f5 0x1c543ae87a70676 0x10c406c85608cef 0x1d2c3d984570b62))))))) (q (q (q (q (q (q (w 0xbb42f386770d22 0x190c42888910262 0x1d92218c88b0cba 0x6244018431031a) (w 0x14241b980db1072 0x1d1c37f881f0a0e 0x1bbc05380f5111e 0x3b408a40a781ea)) (q (w 0x29e23580a681eb 0x27a218c1370f89 0x158609b806d048a 0x181a33bc06d0135) (w 0x1bb43d4827f0b56 0x1c5c19b46798d0a 0x1a1e0d584ec8d0b 0x1352348c24d0135))) (q (q (w 0x9c42e446b18ebe 0x3b405746db886a 0x10d413880c50ddb 0x1bfe4a084d68ddf) (w 0x4523a3c64f0b45 0xb742e4474b81e2 0xbc430242df85be 0xb6418c47618a66)) (q (w 0x1d962fc863885b3 0xcea045c20f0115 0xc1455147a98456 0x25fe0b5829291f3) (w 0x263e31289630b0d 0x20f44d2c0db1125 0x1424053845908da 0x152427544598b9a)))) (q (q (q (w 0x28d41f483bb0726 0x18c431b852d0bee 0xd5c2e68459031a 0x178a22cc5090a0e) (w 0x11b445749b38562 0x1166053845913ab 0x49c09183ed11dd 0x13b2477c357120a)) (q (w 0x29c4ea490587a2 0xeec2a4878a93e7 0x1d9431c81d50bee 0x142428383570b9a) (w 0x11644f98645114e 0x27ee0c6837f014e 0x13ac2a485e11509 0x173425f83bb06c6))) (q (q (w 0xdfc453850706ae 0x11644f9864513f6 0xe0c4d24507814e 0x27cc3228507107a) (w 0x20f222cc0a708b2 0x3dc094450781b6 0x27ee52c860693e7 0x23e24fec5ad0a01)) (q (w 0x27fe1a58347047a 0x2724fdc9fb0885 0x15443124a038102 0x18944b1858a940b) (w 0x28263d087b8940f 0x284e2e684e50a21 0xd1c10681e704b5 0x231447c4a158696))))) (q (q (q (q (w 0xc2c0ea48f98612 0x12e43194a1785f6 0x289e1f5857a9433 0x28c62ad855d12cd) (w 0x1e4251dc4e50a19 0x140c3b985870f42 0x8fc50b83468f23 0x169c2804a3f8696)) (q (w 0x28265048772948f 0x281a3d9c9190f65 0x1e543ba49198bce 0x281e104834a8eeb) (w 0xb82526c18d0545 0xa414b4a5f81de 0x3bc08a4027804e 0x29ee29c861a94cb))) (q (q (w 0xa3a53ec5bd0c61 0x17141494a8d8b8a 0x1a0634080069547 0xa8a55dc2e3068d) (w 0x2040934a07940e 0x2b2603d809c9583 0x2932573c9530c55 0x176c46e4a4d8bb6)) (q (w 0x161c354874095d3 0x1d060b782a08d53 0x46a38fc7210e3d 0x79412c4aed805a) (w 0xfd604183f495df 0x1dca578ca350c61 0x14ec3c547738f42 0xc3417e81d48f17)))) (q (q (q (w 0x2bce28b88b48f43 0x28d257ac4e50a15 0x2bde31b86330ad6 0x18ca57cc5bd09e1) (w 0xc241a34afb946a 0x18d42da863695fb 0x22e021808a8c6b 0x15f22fec52d0bf9)) (q (w 0x14a42bb457d8a52 0xe3e1ab838e8aef 0x10f22bcc5290af1 0x14a42bd443d86b2) (w 0x1536293854c8af7 0x2aa31bc5d115a1 0x17444d940ab85ba 0x26ce2948a2685bb))) (q (q (w 0x14d229bc51f0a6d 0x52c0be45358a3e 0x5fe0a5817e82fb 0xd7a133c14d04cd) (w 0xd3c1bc435f869a 0xdee1a7837a86f3 0x562271c52309c5 0x5240ad41598292)) (q (w 0x148e2ed8a8482b7 0x27321f0c1cf07c1 0x36c4a449cd8a4e 0x23be09d88ee9293) (w 0x28c2513c13d068d 0x52447d4a318a42 0x19f633e800691f7 0x1a339c673000d)))))) (q (q (q (q (q (w 0x1a2401240078cf6 0x19ee36b81c8804b 0x722344c6d90391 0x1b8c10341c98dba) (w 0x99e3748266840f 0xe9a36bc72f074d 0x1cd41d346d98e62 0x1b8e39b83a68dbb)) (q (w 0x11d21d3c739074d 0x1d5c23a46e98eaa 0x1cbe3b584e288eb 0x16ca271c76d09c5) (w 0x1e742d947318f36 0x1ba63da86e88b67 0x1cc223ac7ab08e9 0x1e5434f47318f56))) (q (q (w 0x963ca80248d3f 0x1ad2103c795040d 0x1c8435046b58ece 0x19ee3d1867a8d43) (w 0x19ca36bc7a30dad 0x1e9434446738f4a 0x1b663d286d88d13 0x1b12360c79f0d81)) (q (w 0x1e7c39446c58f3e 0x99e3cf82668e43 0x1a394c79f0e5d 0x1e240e440078f12) (w 0x1b763c486dc8393 0x1a6234ac75b0d29 0x1d6c39246998eb6 0x1cae3ad872a8e4b)))) (q (q (q (w 0x19f2397c75b0e79 0x1d6c371467d8eb6 0x1c4638987108dc7 0x1a5a364c7130d91) (w 0xec400a46978e26 0xd661ac80148763 0x521aac3550029 0xd6c00a435786ae)) (q (w 0xeae1d5801486b7 0x521dbc3b70029 0x219c00a47139002 0x1cde42780148e6b) (w 0x5239cc87b0029 0x21cc00a473d90fe 0x1d5e43580148eab 0x523adc8370029))) (q (q (w 0x207400a476790de 0x563e480148ed7 0xeea009c0130775 0x441dd400d801a) (w 0xeee159896e8023 0x1ca2271c14f09c5 0x148c1504729829e 0x98c13086f48a47)) (q (w 0xa1413f81550edb 0x4400988768f13 0x14423cac8c1001a 0xa4a3cdc1890bb6) (w 0x20923cec16304da 0xa4a3cfc82b0aa2 0x624286416182c2 0x6a44e9858c8f47))))) (q (q (q (q (w 0x1e96117805507fe 0xcea3d5c98304f9 0xbc14747b585c6 0x10b421589c28f93) (w 0x3a456c84469003 0x24dc4c8827e903b 0x7a44b9483792ea 0x29a2427c6210c3a)) (q (w 0x5e437a4867952e 0x17c4319486b82e6 0x92411e81d490df 0x21ee0698a6290e7) (w 0x21fe1fc83fd074d 0xcea4b9c26b14bd 0x14842c34991845a 0x5240d149d38a3e))) (q (q (w 0x10dc4f34a698296 0x1e5a4f3c5f3097a 0x10e40574a858d6e 0x2be06180ed04da) (w 0x2a5e46088730fad 0x2b663e2884310e5 0x1a9e07080070d4d 0x134a57fc1430f89)) (q (w 0x12244c58b019256 0x9a415682a49317 0x2c1642385dd1607 0x134a583c4890881) (w 0x17544374b098912 0x242c47284429617 0x134c3af875d126e 0x2c3e2fa861c961b)))) (q (q (q (w 0x1c12588c0830135 0x2c2a17bc2f70392 0x1a8a382c641098a 0x4dc3e34007800e) (w 0x2c4e1e9861c8d47 0x2c5626184bd0f29 0x3400880130e6d 0x2c66035809e962f)) (q (w 0x1cf258dc5ab0539 0x2c76464800d0022 0x2c7e0358061013d 0x27a564c05b1591) (w 0x1ac030800d0812 0x2c8e1fe84d69643 0x21ea0cec19d01d1 0x242c356487b81ae))) (q (q (w 0x2c9e24884d6964b 0x110a594c70305e5 0x7243864b2b81c6 0x180a195c2cb0656) (w 0x17ac3034b2d8a4a 0x2cc62ea8638965f 0x2cce58f8ac910ed 0x7f60fd81fd0c4d)) (q (w 0xa5c14a82690589 0x2cde09c8348966b 0x7ec0fc8b1b03f9 0x2ce632583489637) (w 0x8d611a867b0dc9 0x1b5e20186d70e75 0x2cee13482ad0521 0x2a6a59ec63d1381))))))))) (q (q (q (q (q (q (q (q (w 0x2cb2133c2d304ce 0x76c30442d38a3e 0x2cb61738b2e83b7 0x3a2003c0070181) (w 0x1262060c0530176 0x1b745318759016a 0x170430e4b2f8e66 0x14942908624967f)) (q (w 0xc742f786288a4b 0x2d0e1c1850a9683 0x2d1626a83dd0c49 0xd525a3c31d066d) (w 0x2942214b498066 0x7740ed40a5816a 0x3a457081a883b7 0x2d2e2d38b4495c3))) (q (q (w 0x2c5a5a6c0cd08a5 0x9543e24b1790b6 0x17bc3134b4f908a 0xc4c2a0894e96a3) (w 0x20c207809a8627 0x2d4e0098356881f 0x238e1df83c311c5 0x4e457b824b0691)) (q (w 0xbbc37a4b558c96 0x2d5e2fa8a5e8deb 0x1b7a5a3c2e7168d 0x14325acc2190446) (w 0xc4a5adc567031a 0x443ab43138c7a 0x2d7644c8013001a 0xcb2599c1371665)))) (q (q (q (w 0xb8c50d432d8e1a 0x2d862de863896bf 0x29c62a7852f14e1 0x259a5b1c16f0349) (w 0x26a40744b419682 0x2b9e573833896cb 0x2d9e25684a10f29 0x187a5b4c6b70181)) (q (w 0x192c57b4b6b8bea 0x92c11f8af096db 0x33459d4af18c96 0x242c3144b3b860e) (w 0x2dc62f9879496df 0x195c50fc255143d 0x2dd62a7862496e7 0x1444285821103a9))) (q (q (w 0x18742a085bd0bea 0x15943ca4b778c42 0x101c209879496f3 0x2df6035809a96f7) (w 0x186a4d7c9af1435 0x2c044704b7f8bea 0x2e062b385129603 0x27625b2cb650671)) (q (w 0x445a44b838bce 0x2e1e2de850c970b 0xcda5c4c7010ef1 0x10ac5834b8b9482) (w 0x23240098b1c960f 0x2e363df862a963b 0x2e3e327831512ed 0x27fa5c8c63b129d))))) (q (q (q (q (w 0x124426949ff827a 0x92c11f81d49727 0x3a415484d4972b 0x116c2e18510972f) (w 0x2e6e24888489733 0x2d4a5cec0b1172d 0x26a5a9c37d070a 0x443aa4b9f8482)) (q (w 0xd5a5d0c8bd0026 0x2aa419d4ba3818e 0x442554c2ef0a66 0x247c19d4ba581e2) (w 0x142c1088192923f 0x25545674ba78a22 0x1f263e48290959f 0xce2589cb131721))) (q (q (w 0x25c24cdc5e71336 0x24ac3124b91890e 0x179c312492b89a6 0x2eae040809a9753) (w 0x15ac3184bad8482 0x2ec61f2857a975f 0x1e0201fc03f06f1 0x1e0629a835f0e4a)) (q (w 0x2ece18f817b0539 0x14025dac87b1535 0xf7626a83dd07b6 0x27c03d806b0e6d) (w 0x40404d4bb7813a 0x2eee113833a9773 0x140a5dec1810545 0x11642864bbf8a9e)))) (q (q (q (w 0x172c31184598a16 0x2f0e17686049783 0x25a5e2c20d0691 0xfa41c7410d821a) (w 0x2f262eb86ce978f 0x2bc25e5c43d0b91 0x1692578c5d30ac6 0x14240cb4bcd8a76)) (q (w 0x1b3a284c0470422 0x20408f4bcf8c82 0x2f4e2a8862a97a3 0x2f562c58aaf09ad) (w 0x18225ebcaa309dd 0x16dc27748f391e6 0x15642f7896697b3 0x115c315862907be))) (q (q (w 0x13b25edc8eb1216 0x114a5eec53d02ce 0x153c57a44e989d2 0x142c053850c97bf) (w 0x2f8627284ec814f 0x13aa5f1c6430bc5 0xd742978be589ca 0x23c4556860917cf)) (q (w 0x2fae067897e97d3 0x140a5f6c1911425 0x193c2f14a099412 0x14bc1fb85a097df) (w 0xbec4398a4a8b43 0xc3c255891697e3 0x27de4fb84d297e7 0x2fd62e684e5014d)))))) (q (q (q (q (q (w 0x243e29c890f17dd 0x154450289630b09 0x289e5f88a2697ef 0x25fa5f8c5cb10dd) (w 0xc144f7497f8192 0x4f44398342860b 0x2fe6323863293df 0x16925fdc209032d)) (q (w 0xc4454a4bfd883a 0xbbc0ed833a952b 0x2ffe27285c883b7 0x1872600c25f04fd) (w 0x153c5fa4c03861e 0x301e4bc827e980b 0x142a604c36708a5 0x174c2b78c0b86fe))) (q (q (w 0x303e0448126981b 0x13945a1c5d91685 0x304e2f889009823 0x15a425ac4b50c69) (w 0x305e0f7816c982b 0x303a60cc6411805 0x12e431a4c1b896e 0x15a42638634983b)) (q (w 0x30862f88992983f 0xcea611c4ab1811 0x11944344c258e3e 0x1e64375827e984f) (w 0x30ae15d82909853 0x15ea5f8c63b17e1 0x1444285818f07de 0x30be29c84ec985b)))) (q (q (q (w 0x1112618c54902d9 0x30ce1a68351017a 0x18ca61ac28909d9 0x2c413f4c378b96) (w 0x30ee0978a4e9873 0xd2261ec5bf0c39 0x107426f45918b22 0x2dfe29c8b7e987f)) (q (w 0x13ba0f9c1f30a99 0x301c2224c4189ca 0x310e4ba827e980f 0x1532529c2ef14a5) (w 0x126c2424c4583e2 0x311e2e68bfe890b 0x20d661380db1069 0x2e32613c7930b11))) (q (q (w 0x24b43154b8d8e02 0x312e037809e9893 0xaec2f14c4d8836 0x314618a8964989f) (w 0x314e2f8831514f5 0x31562d283e50b39 0x1672585c63d1615 0x20d443a4c578ada)) (q (w 0x13bc60b84ea906b 0x6ea62cc5c3182f 0x8b46124c5b8312 0x317e2ee82aa98bb) (w 0x17c429c863d0c31 0x318e2eb863898c3 0x31963cd85c5054d 0x13b2633c1ed02d9))))) (q (q (q (q (w 0x175c1554c6982da 0x3de07b82e098d7 0x31b6157816313c1 0x1cd2637c2ed066d) (w 0x2224008800d0026 0x31ce106857a98e3 0x31d60b1826b051d 0x16724aec23712b9)) (q (w 0x18844f885670476 0x31e62ed82a298ef 0x27e263dc5d30a15 0xc9c4b349f98bb6) (w 0x179c47b4c7d864a 0x5b2640c49118ff 0x13ac0f58c838066 0x18642de8c8589da))) (q (q (w 0x321e327853912ca 0xfd2644c4e50f35 0x179c49543f58812 0x2daa646c4911917) (w 0x2ab25b5c1d513e2 0x31c3414aad8922 0x10440084c8f886a 0x345d04c91880a)) (q (w 0x1db413f4ba1917a 0x57412281b88edb 0x15242784c9380be 0x16f4187861a992b) (w 0x84c1f98578992f 0x281e2e08a069933 0x1f9a64dc3db06f5 0xd742794c9d88d6)))) (q (q (q (w 0x1541158b64993f 0x27408380988457 0x5860678160820f 0x28ea5b2c6370fe9) (w 0x1540744a3b831a 0x328e2e382929943 0x1f8423280db0fd1 0x11943f44b6596ca)) (q (w 0x32960b38ad28fd3 0x329e2b185d30d9d 0x116a654c6fb0c4d 0x296a655c6390b7e) (w 0x19142f14cad8162 0x179c5024caf8b96 0x32ce3238c4e9963 0x2e02484c4911211))) (q (q (w 0xf444e64b81830a 0x31d265ac4ed09de 0x1fd265bc2b905f2 0x11ac3fa4b6596ca) (w 0x5940df47e78fce 0x32ee32385e29973 0x1faa65ec5631781 0x2614221849108da)) (q (w 0x2f4214894d0de6 0x1fd43f38b650fbe 0x32fe32a89008fcf 0x29ea591c48f1645) (w 0x17445354cc18c7a 0x1f82662c7f51987 0x178a662ccc501b6 0x280a663c5d1056e))))))) (q (q (q (q (q (q (w 0x1f043f98421026e 0x12c02a8217045a 0x4c4074833b13e2 0x2f43f8846d0fd6) (w 0x25d438b86f30d6a 0xb8c5b287df129a 0x179422184870c3a 0x1bac3798799130a)) (q (w 0x53c0a680bd129a 0x1f8466387dd0852 0x1fd43f387f701b6 0x2d943ef8cc50fc6) (w 0x2d944a687de8f83 0x2f456a83a08fbb 0x2fd4509818d1762 0xdcc28b804b0fda))) (q (q (w 0x28bc53481a10fc2 0x23ac56f8985141e 0x1bac37886f311da 0x5240a5822d0fba) (w 0x1fe45b287df0852 0x1a5c43f414b8fe6 0x3a452784d500ae 0x1e6435a893f0bda)) (q (w 0x4c414086eb0de6 0x14001814d017a 0x1fbc3f2814f0292 0x1fcc5b287df0852) (w 0x194c3f1814b0ff2 0x18ec32786510fd6 0x1fd43e087e70fee 0x16fc2294003993a)))) (q (q (q (w 0x52611c8a02800b 0x115a0a5c3c10931 0x5365a283db0b52 0x297a0a7c5db1475) (w 0xc3fa469784de 0x124443340038fd2 0x16941f2857c8f83 0x12b430c47dd8b3a)) (q (w 0x1f862a086208fbf 0x17223f1c30f12ed 0xb7c05580f10bfa 0x1f9e15983428fcb) (w 0x1ca2001c0030fe9 0xd4c271472986a6 0x7ce1ea81f286a7 0x32ca271c63d194d))) (q (q (w 0x195c3f147e98b96 0x29e2e680a68fc7 0x243a3f5c5cb17f1 0x18f462947ed8c9e) (w 0x127624e89028fdf 0x8aa3f8c5f11625 0x8a4554422b825a 0x1fd609b8bb68fe7)) (q (w 0x143e28785b70a25 0x1fc2289c5cb17c5 0x125447147f18c76 0x204403287d68fef) (w 0x204402e88768ff3 0x122424783a691c7 0x243e2528c509207 0x188455a85bf09d1))))) (q (q (q (q (w 0x33418a84ab0c3a 0x25360098b8489d3 0x5e60bc804f0349 0x1692337c0030cdd) (w 0x25e41424a3b849a 0x121c171844312f3 0x25c2534c6190c36 0x214a554c5f30942)) (q (w 0x2c4e06d8ad588ca 0x21ba5b2c3d10c41 0x82455c4b858bae 0x58c63a81bb037e) (w 0xb2c166829c9573 0x2a7654e8502859b 0x270a5dbc5d70b91 0xc22b80d506ea))) (q (q (w 0x2e8e0678ba29387 0x2e8c5f1c39308a5 0x175421b845a97f3 0xe9c246844098a3) (w 0x314e00186810cde 0x24dc24a8a7f0881 0x8437a4c9d91e2 0x24dc22184410c0e)) (q (w 0x18e237ac00311e2 0x4c00a4ca78ae2 0x563e98011001a 0x187a3e9c63b1381) (w 0x128c26f49c1894a 0xacc1504cb3882e 0x24b64968a04998b 0x2eea664c2ef0c0d)))) (q (q (q (w 0x17b43124bbb825a 0x48609f81209997 0x239a396c72d06f5 0x18fc5c24ccd84c2) (w 0x33462e18452999f 0x334e26a83c109a5 0x1e22518c0031461 0xc43547898006)) (q (w 0x19c6001867090d7 0x2002339c0030ce5 0xc34048018006 0x298e0018a628d03) (w 0x1b7a33ec0030cf9 0xc37046df8006 0x2a6e0018a9a8dc3 0x1a2233dc0030cf5))) (q (q (w 0xc0e446898006 0x1a9e00186a68393 0x259a5a0c0031681 0xc13349678006) (w 0x2d660018b5884cf 0xbda11ac0030469 0xc59742f78006 0x1e0018006965f)) (q (w 0x21ea195c0030655 0xc5da487b8006 0x2f6e0018bda976b 0x1db263ec00318f9) (w 0x121c64340038006 0x223c327888a8edb 0x155c2ad88b299ab 0x33663278cc699af)))))) (q (q (q (q (q (w 0x52c66dc6dd0eb1 0x337633e86de8297 0x337e36b822712cd 0x1e8a670c0bd1455) (w 0x17045de47a389ca 0x338e30f8b6b0b6a 0x33960f781e50b3d 0x339e0ac867d0d85)) (q (w 0x331c2f185cb1095 0x2a6c362817c99d3 0x1f4e2e587d299d7 0x22e2676c489153d) (w 0x1d9a677c5cb0b9a 0x229c009800d0022 0x14fc209859a99e3 0x33d634083a699e7))) (q (q (w 0x15741938ca913d9 0xf3c5b24ca982f6 0x33de2e0861896cb 0x9f413f801f19cd) (w 0x7c40f4834899f3 0x7260e4832c99f7 0x282a196c2af1511 0xa841528a0b8302)) (q (w 0x24d2544c2b70ba2 0x582505c2a11416 0x33c2294161855e 0x16f42e282e099fb) (w 0x68c4e887b899ff 0x154428b81770c4e 0x14b430d4d018bce 0x176c3d14d038a4e)))) (q (q (q (w 0x1434023850a9a0b 0x342629585291a0f 0xdee399872106f5 0x23fa685c17713d9) (w 0xd9c2754d0d8bce 0x68a687c52b0a4e 0x24962958527124a 0x19742cd839b09d5)) (q (w 0x344629585270a52 0x5bc0bb82a31085 0x344668888c09a27 0x203445e85171249) (w 0x344c2e888c09a2b 0x73c2768c8304d2 0x5dc421852b0a4e 0x14ac29384eb101a))) (q (q (w 0xd0468882171a2a 0x231465888c89a27 0x242c46086530c8e 0x344445e8d130d96) (w 0x23141878d029a27 0x23c453a83469a2b 0x2ea464687b70256 0xaec53ac4910bce)) (q (w 0x343c2768c831112 0x14ac29381cf09d6 0x346629989669a2f 0x15444608d131a2d) (w 0x229a688cd11117a 0x23046888d1788da 0x18c2688cd131a2a 0x346e4648d158b96))))) (q (q (q (q (w 0x14b468988c11a22 0x191c68a4d118a52 0x34763298d029a27 0x74c46288f91a05) (w 0x344415f88c091f3 0x34860588c089a3f 0x14b42948d131181 0x23041878d1c9a47)) (q (w 0x29d44444d1d918a 0xebc236846b19e2 0x23042a883b9076a 0x22f468f8d231192) (w 0x29d668e8d1104a2 0x33c4248812f1255 0x2304687865f1112 0x15441dc83b5075e))) (q (q (w 0x8c1424d1f8bce 0x347c45e4d259402 0x348c68e8a751192 0x34441278251002a) (w 0x561dc83b5075e 0x14ac29480a71a2d 0x18c200ac0151162 0x1a0439643af8ba6)) (q (w 0x1cb62ed82aa876b 0x186200ac0151181 0x13aa53ac5270a5a 0x73c688c4ed1906) (w 0x2f3a68bc52b0a4e 0x108c2cd4bcf8ba6 0x30e268ec8a70cb6 0x149c64f4c398b62)))) (q (q (q (w 0x14ac29389f4993f 0x229c05388c093eb 0x230268fc52b0a52 0x25b268fcd1f08da) (w 0x18ba4b6c8eb1216 0x9a4153462f8972 0x119444c4d238ba2 0x1b82694c0db1a4f)) (q (w 0xa82695c2e505d6 0x23046948843056e 0x25164a283349a53 0x277a53aca751189) (w 0x10842cd4d2d8922 0x95c29385290bc2 0x74c00a81cf04b2 0x12444ef88289a5f))) (q (q (w 0x193c42188c51a46 0x222444c859b01b6 0x14a423584650842 0x96412b885b0a4e) (w 0x34bc0e98015039e 0x149c2948d1d1a52 0x73c694825904ae 0x347646081d3002a)) (q (w 0x29d2694c1550351 0xce253ac4870922 0x12343014d2f8262 0x149c3434d318bd2) (w 0x259a343cd1d0a56 0x9ec19d4d338aaa 0x29d464f84d09a6b 0xfdc21188a70262)))))))) (q (q (q (q (q (q (q (w 0x216c29385290b36 0x5b400a825904ae 0x74c0cb800904ee 0x73c3438d1f1a3a) (w 0x34b446244d1817a 0x134432d864f114e 0x1a1c12c88c110b6 0x560e98015039e)) (q (w 0x9a42e484650879 0x14b421f80151052 0x65c007852b0772 0x74c34381950ba2) (w 0x564608d1f1a3a 0x230400a846b1111 0x14ac29384ec802b 0xb7415b8d16832b))) (q (q (w 0x14b42948d14839f 0x1434684819289a3 0xafc68b46878b9a 0x22c247cc8f914eb) (w 0x22f429580a717a6 0x149c29480150b3a 0x118e2318898993f 0x327c684c4a5114d)) (q (w 0xb8c19b87151216 0x14b429386191a06 0x210c47c885b0642 0x231426888c9039e) (w 0x13440988d0889a3 0x231430c88f910b6 0x1a1a268c5270a5a 0x1a1e29581d30a52)))) (q (q (q (w 0x346a47cc2bb14e9 0x29d6294852d0642 0x36c444845f1131 0xaf441488431a5a) (w 0x73c26888f910b6 0x229c06d846288bf 0x117e0e7884308be 0xce438c89d11249)) (q (w 0x18ba231c22d0262 0x18be294852d0b96 0x232468081510329 0x145c23188a70c5e) (w 0x1a1c11688b102ee 0x216c53a845f101a 0x167445e84d111f2 0x210c2938529002a))) (q (q (w 0x36c44c41cf839e 0x117e0e785e30b9e 0x117c42185d10bc5 0x2cac64641cf839e) (w 0x343c44484910852 0x23145d487b7126e 0x29c45885510ca6 0x14ac294865f114e)) (q (w 0x191c464865d117a 0x65a22fcd27039e 0x172421e800f13ea 0x74c29682691a46) (w 0x194445380a70772 0x17442958529039e 0xee62d58a0483a7 0x1cfc347890b158a))))) (q (q (q (q (w 0xd740a884450e92 0x20a405e84eb032a 0x11ac444842903a6 0x149c22a80db1086) (w 0x14ac29480a71162 0x18ec464864f117a 0x349c0e78651114e 0x2e4a0cac1cf0bc2)) (q (w 0x11040e9c9370ebe 0x124423288990852 0x13ac1ae846b1112 0x14ac0ca88c50a4e) (w 0x73c32288a70262 0x267a231c45f10b6 0x14a4275846d0736 0x73c00a852b0a4e))) (q (q (w 0x56231819508be 0x14120cac9bf1409 0x254c19a41cf9712 0x98413e445f9a1a) (w 0xa76132829c88c7 0x1dfa268c55b0c49 0x13fc0d245278cf6 0x14a618e8b5089ff)) (q (w 0x19ba295c0a50d4d 0x1b8443f452d816a 0x2a6c0ba8a628b9f 0x1354245887e82eb) (w 0x364340462f89a6 0xba4302464581aa 0x20364b386878bd6 0x1352414c3f912cd)))) (q (q (q (w 0x7742c2484390fe 0x4c463741dd8b16 0x1b743ac849690b7 0xd2a3acc3c5092f) (w 0x107c26f48898566 0x229e0588c6c9133 0x22c6191831d0dbd 0x49a00ac0151181)) (q (w 0x10a464e48bd8116 0xe561ca84f29183 0x2814462c5a70a05 0x1c0c17a48c98aa2) (w 0xfe448147038cf6 0x7fc102850291f3 0x1bb613886ec924b 0x16324cfc4b9199d))) (q (q (w 0x65a4fac7f70a62 0x31ac0938043041e 0x19544c94a758276 0x29d625c8a749327) (w 0xe3a595c41f0741 0xe8404e83ed00f6 0x31be64d84569713 0x6940d481f902fd)) (q (w 0x333e02a81a8993f 0x1fd639b805b0fe9 0xd3c06c80d50cdd 0x187c2f286249a03) (w 0x17ae2f586049a07 0x354302c34d0cdd 0x343e11681a69a13 0x19ba68ac3c50cdd)))))) (q (q (q (q (q (w 0x3bc08f4d17803a 0x347649a88309a37 0x2d565aa830b15ed 0xaaa68fc36b06a9) (w 0xd242da884f14ce 0x299e00a86590c3a 0x3082691c7110651 0x15c43674c218c7e)) (q (w 0x192461f46cf8ba6 0x17ae17385ea9a4f 0x1e6269bc5c50555 0x17c460c42d185a2) (w 0x1d063a088c89833 0xa9269cc1910a21 0x7c0d44d3b8b6a 0xf7c2c240198032))) (q (q (w 0xbac142401f87b6 0x2cfc53343df82a6 0x97c0a988fa94cf 0xd4e340835291f7) (w 0x18a259fc07b0091 0x135269ec5ef0596 0x5543374d3f87b6 0x110c68a84449a83)) (q (w 0x350e18788329a2b 0x3516112821b1535 0x1cca6a3c3c90a6d 0x13ca6a4c495091a) (w 0x129441e4d4b8a72 0x118e17484629a9b 0x2172101c1550405 0x2112609c8611826)))) (q (q (q (w 0xb46334d4f94f6 0x35465c2883298cf 0x13aa282c1770a09 0x151c0b64d538b7a) (w 0x355e116858c9aab 0x276a0eac01503a9 0x5429149db802a 0x165e00a85968a47)) (q (w 0x2a924f8c01513e1 0x544e54aa5802a 0x285e00a8a169397 0x1e82477c01511dd) (w 0x544e747a1802a 0x3600a800c939f 0x21ca427c015109d 0x540084873802a))) (q (q (w 0x4e00a80128023 0x2c825bbc01516ed 0x544ff4b21802a 0x2e5600a8b9493ff) (w 0x2d4a51fc015147d 0x544f74b53802a 0x289e00a8a2693df 0x31da4aec01512b9)) (q (w 0x546484c77802a 0x2dae00a8b6a9923 0x253255cc0151571 0x54544494d802a) (w 0x338e00a8ce29513 0x282a547c015151d 0x9941684015802a 0xb46006876a84cb))))) (q (q (q (q (w 0x2ca2505c31f0dbd 0x4c3ad4b298cf6 0x4c39c4d59801a 0x357609c885c9ab7) (w 0x2802351c1390d45 0x1a5a6afc34d1646 0x8dc121895d146a 0xb426b0c1390686)) (q (w 0x19ba168c0130022 0x14f4279466f93ea 0x25741a149f582be 0x35963c985869ac7) (w 0x1c4e00680130e25 0xbf46b3c95d0695 0x2ebc57d4d69868e 0x35b605e88169ad7))) (q (q (w 0x18226b7c06b0069 0x58c5eb4d7185da 0x35ce2d5827c97af 0x356a6bac0650741) (w 0x1b7a6adc00d0022 0x208a6bbc2e505d6 0x35cc3034d79817a 0x35ee12e87309ae7)) (q (w 0x329a6bec0bd1055 0x58c1964ca78ba6 0x35fe0b18c40865b 0x175c1348bbd154d) (w 0xd1c17d8d66954f 0x2526c0c64d1acf 0x91c0ea4d838102 0x3bc0ea4d858476)))) (q (q (q (w 0x46c08a806d1b0f 0x4ec6c04d8993e2 0x358e0778d629b03 0x34526c5c4a1162d) (w 0x8344e74d8d8046 0x104c679861b0b4a 0x131c58b4cf38a7e 0x23ac46b4d8f897e)) (q (w 0x60c04280489b23 0x364e4e7861c8093 0x11d26cac3cd0741 0x131c67844758bd2) (w 0x36341404cf1897e 0xc5c30f4d97888a 0x36341424d998a8e 0x1c4e00887129b1b))) (q (q (w 0x339a6acc0111ab1 0x365a673c02305d6 0x744e14d97926e 0x15542c54d9b81d2) (w 0x27c453281d49b3b 0x31de29c8c7694cb 0x334c32283db074d 0x38c05d84d51612)) (q (w 0x25740df4b09869e 0x75265bc163196e 0x2ec3404d9f8bea 0xd345004da1816a) (w 0x28142f684969403 0x26cc3d1449786ea 0x137a3d1c5db1912 0x28fa205c6550816))))))) (q (q (q (q (q (q (w 0x29cc0ea4da38cc2 0x369e50b8d629b4b 0x354a6d4c5590b0d 0x36b64808dab8a72) (w 0x5f23c2c6890f09 0x77c0ac417d83fe 0x7fe5ca834882b3 0x14326d7c46d1059)) (q (w 0x32bc4184db19366 0xd2657cc6d105a 0x59401ac4f303e6 0x2abc2c54db386d6) (w 0x28c17386f49b6b 0x2e4c4ec855d0ebe 0x12442f38429191a 0x19f2051ca0d06ee))) (q (q (w 0x229c6d74db781b2 0x209409880a29b5f 0x62463240a39036 0x28341b980a318cb) (w 0x62415040a38ba2 0x24fc58484569b73 0x1d02584c4290ea2 0x209458487bd0eee)) (q (w 0x20bc66c882b1b72 0x20b46d788230146 0x2c465740a3914e 0x2a6c10f866e995f) (w 0x2cb406c8a630fe6 0x24dc47887930882 0x12445c9875f0ec6 0x190c31d882b105e)))) (q (q (q (w 0x2d405d813119d2 0xa642148caf1046 0x229c41688311036 0x197c6b340a38146) (w 0x78c594466f8272 0x181c30182cb040a 0x179c24888e11752 0x20bc3298cc6995f)) (q (w 0x1ebc3de8caf1b5f 0x206433788231612 0x218a453c8a7105a 0x9a41488307154e) (w 0x191c6634aa78162 0x20b46ddc8191062 0x28e05188a7154e 0x30c064896f10ed))) (q (q (w 0x124458648a798da 0x2ef45524aa78262 0x1d9a5dec5d104d2 0x2ef41964dbd88da) (w 0x326409248a7914e 0x249e31d8926977b 0x1f0a6dfc46d1045 0x135452783f71aea)) (q (w 0x115c098835d06e6 0x24dc4de893f088a 0x2f4c3db87b90f7a 0x1bd43af4d758852) (w 0x12445c98323063a 0x4c406a80d9154e 0x10a42f3846d1046 0x229c416881b0146))))) (q (q (q (q (w 0x370600b867c954f 0x9c40eb876b1162 0x3646ba82a51512 0x20ac236882301aa) (w 0x28c553882f19b2 0x61c41685d11036 0x229c1508189104a 0x169c2708a5a954f)) (q (w 0x20bc2488a9e9aeb 0x331c411863b0262 0x10a4553883108da 0x2a9e453882d0146) (w 0x261448587af195d 0x36bc24884430e7e 0x10a46dd866f1046 0x229c4168aa71032))) (q (q (w 0x26044e740a38146 0x2092337c8d1065a 0x229e5028625180a 0x20b2553c15f15a5) (w 0x28c657c2b7055e 0x36be2b3850c8147 0x1e526ddc49b0f29 0x25ca6e1c40d0832)) (q (w 0x2e1a6e2c1d5146a 0x6142e98ca70ae2 0x3b40428876970f 0x6f2653c123024e) (w 0x1e520c1c23b0306 0x12dc2054dc7896e 0x372625f87948817 0x1f5a6e5c2310fad)))) (q (q (q (w 0x2743eb4dcd825e 0x374606d88469b9f 0x15445234dd38146 0x37562a381d4948f) (w 0x31d45468ad303a9 0x6ec0df8209139e 0x375e38f879698eb 0x36a263ac16318e9)) (q (w 0xc8c47041fd83fa 0x354173890b0dea 0x27643af875d01b2 0x124421481311726) (w 0x191c45c42e78bce 0xe742cb46f590ae 0x58c5eb8aa30b2f 0x165c6bf4da99312))) (q (q (w 0x14c468c459789ca 0xa4c2dd8da89a33 0x1604281429382c6 0x6ec171816f0c12) (w 0xffc3e280651572 0x1ebc2cb84d7107e 0x2614422876f0ebe 0x110c289873f126e)) (q (w 0x12444258ce91aea 0x20d4214884905ce 0xa4c28381310162 0xb9e06d816308da) (w 0x17403180c30ecd 0x1ce255cc855196e 0x32dc46f896900ba 0x237e2488861060e)))))) (q (q (q (q (q (w 0x1f143af812f1725 0x32dc2218065126e 0x2c421488491066 0x11b41498ab911be) (w 0x374c05182e701b6 0x2f5c3ce83548527 0x36c061875a85cf 0x31d402e806305ce)) (q (w 0xa4e051829305cf 0x237e24d84a30025 0xa4c55cc0db102d 0x3c43ca42938146) (w 0x35d62b48794996f 0x349c65986350936 0xaf46e84d278c92 0x131c2ba86389b53))) (q (q (w 0x171c55b87951ba7 0x132c2374dd98b76 0xa4c0518da89bb7 0x359a051c0a31572) (w 0x61c43b4293828e 0x37762b787949b53 0x349a6ddc4a31b75 0x13ca693c4b90276)) (q (w 0x37226efc53b06c6 0x19141d34dc9898e 0x57c1ce89969bc3 0x326431c499793ea) (w 0xdac2794de3824e 0x2b6c43b4de582ca 0x91c6d24de7830e 0x2b6c4714de98476)))) (q (q (q (w 0x37a40cc8de70372 0x27d40c08da49bcf 0x379c031836b0372 0x3b443b41b99bd2) (w 0x57c6538da49bcf 0x4ec26d81b902ca 0xe820dcc32f0cca 0x114043801106c6)) (q (w 0x3692022c87711c6 0xfb42a4838f170e 0xdac6f283a111de 0x664022800900c6) (w 0x48c07680f1024e 0x1e52022c4b90276 0x3c402284050822 0x6e425c813b0246))) (q (q (w 0x2f0a022cdd108aa 0xd74297844514b2 0x32c20dcc4ef09da 0x23be37584db9216) (w 0x33aa022c46d0089 0x34b44554a598646 0x2e1e02280a311a2 0xcbc33489971511)) (q (w 0xdac3b34997856e 0x25bc2e2827109de 0x265c00a815f126a 0x34b40228b87056e) (w 0x1142834ca78146 0x1d7c2674ca7994e 0x28c6968ca69bcb 0x13bc1b58738994f))))) (q (q (q (q (w 0x24d44b785c504e2 0xadc4cb801502be 0x2b740228ca7170e 0x285c1a14045994e) (w 0x2a244c08243132f 0x329e2ab8966970f 0x259a6d9c0631b65 0x22a6f4c495091a)) (q (w 0x48c08f824f096e 0x260450b8da70686 0x37441598147198a 0x369e022846d10be) (w 0x141c5c3c2bf170d 0x369c45588550272 0xb8c6b04da7808a 0x211a6b0c8670566))) (q (q (w 0x36c171812b0fce 0x179c12886071726 0x217c26588d30cc6 0x26143d789370ebe) (w 0x234424880bd0886 0x358442347e78852 0x234424880bd01b6 0x217c0518da70fce)) (q (w 0x149c29a47e7808a 0xfdc123859e8a4f 0x2ea42678a890a9e 0x36c485875f1066) (w 0x28a439f89370a5e 0x218c2f380bd0886 0x132c05184290cd2 0x11443084910fce)))) (q (q (q (w 0xe7465a42479b4e 0x9c439b815d09de 0x5449a896f0b8a 0x1f9c1238643056e) (w 0x560228a3d008a 0x179c5d485811451 0x1d7c26784910852 0x110c39f89371216)) (q (w 0x21120aec4910852 0x91e6ae80db170e 0x14d609783ff09ad 0x6fc65ac39d09e5) (w 0x14bc2d5828302a2 0xd0c17186090c0e 0x1f6c127813d057e 0x1ebc123815d0a6a))) (q (q (w 0x24dc4c2868f0ebe 0x10a424884430e92 0x4e45c34247817a 0x91c56e87e7002a) (w 0x28c00a86470cba 0x563f38da7008a 0xa82022cc6f099d 0x14ec5fe81b10356)) (q (w 0x36c3ca88471bbe 0x4ec61f84b1096e 0x1f9e05189df090e 0xaaa5c3c5b70371) (w 0x59443b4c6f8312 0x31bc1c382710372 0x179c2ed8c8909ca 0x282450241b991a6)))))))))) (q (q (q (q (w 0x16bc5c382ab02de 0xa1413f815104ba 0x6e445a855111de 0x10a42f380bd05da) (w 0x374446580a311a6 0x16e450c41b98fce 0x10443ca85f7156e 0x12e409d84df080a)) (q (w 0x22ac0dc89df090e 0x28c42f88d1002a 0x2344051885f1a5a 0x110c49c84ce8373) (w 0x133c2a785a08b5f 0x16862f38ba90c06 0x1f9e42382e311d1 0x4e412888891672))) (q (q (w 0x168446987490d1e 0x24dc3af89850f5e 0x2f4221873f1216 0x24e645584910852) (w 0x12c425b853b0f29 0x30fc2438a289413 0x179c0a380bd1412 0x349c214852f11a6)) (q (w 0x234449c825117fa 0x28c0dc801504a2 0x374415982929273 0xd22149c1b9002a) (w 0x93c09e88890fce 0x1a3c3af85350fae 0x12442218749126e 0x24e446582931156)))) (q (q (q (w 0x28c21481b9017a 0x331c0dcc8d1002a 0x11b40dc4293802a 0x22262e585e28fcf) (w 0x28c49ccd2d0a0d 0xa4c51e82930fce 0x1f9e6638adc8527 0xa4e0dc80150526)) (q (w 0x6243cd83990379 0x188c19782469413 0x2e1e1718a5c848f 0x36c5fec46d1079) (w 0x54693ccc7187f 0x9442d04d5d8372 0x1d7c39f890b048e 0x110c4c287af126e))) (q (q (w 0x91e21480bd0922 0x357412380db19d1 0xa4c15f80150146 0x543f342478372) (w 0x33d200ac2470372 0x14520dcc37706ea 0x16f455342478b8a 0x365a149c61f19c6)) (q (w 0x8c419c45a192ea 0x20c04e47e78266 0x4cc4a187e699c7 0x33b44214d5d87fe) (w 0x10a417583330dc2 0x1ac3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(2,1130524467044843668),(3,25389877416323669033009156),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9297920179767735935061),(12,10920940892388331790341),(15,13577312604388730724423),(18,128450877253388956818538501),(19,846777897163235461),(26,76171181955672715442585733),(31,1468220762757849127),(34,7140255030003477060620525169688582),(36,891808944829300871),(69,113260906021007),(81,6235476935654773530676),(82,186923151433747),(83,1121527164602957921),(85,100067639189659),(87,14429888659),(96,1261054627659644933),(122,990895282853150867),(123,1126003273486450835),(131,7674638250120938897544),(134,66800826099900788803485832),(140,8117414171976418877580),(144,1013431972284997774),(164,7674633757517434462344),(165,2515281262251981731508037960171586),(166,7748752081750438496603893685411872),(167,130857387352239),(172,1315084628981489668),(173,1315079681447600132),(174,38388006967742993730805780),(176,7859137233649826865285),(186,17613609726801645310645872814238875652),(188,10920940922624901677063),(190,10846969271807239315462),(191,10847144912193109417990),(193,8892159402078049992839),(202,38387896287281850008354886),(206,10330397380201561718804),(217,6936791021115222950025),(220,2150190460839210870385628521054212),(228,38085074311363111413989420),(231,11474370266987869290534),(233,1535796198920331296),(234,12483674284),(237,114859759342597481028755488),(238,13577312605488242360365),(249,138554573168781),(254,945897415875457571913424764975),(255,9445818439364976787616),(256,1396146124410445839),(257,11363442076524398936069),(259,128452426897000134244352014),(277,292768063391170577),(282,277330607695589446404865884176),(291,9076870067983295602854),(306,15237452002731642806327),(307,262462330902642123870004674578),(329,76473265944723370672578729),(333,869298094524989585),(334,1396149973305188390),(336,12349530278),(340,2892057),(358,1396149423549374502),(360,981897982156111924),(361,208915598762076),(364,9298023808193998979227),(366,140754199961781),(367,1108009767241474203),(371,9334881263696175505495),(379,37480611392548597437677612),(386,869295895300423853),(393,1148557009375109293),(405,38085074315869460290191404),(406,103366375415977),(425,3763581683684949934084),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(431,178125984538628),(444,1468220762757849094),(445,262474119257666047147430658054),(455,1035945575865442438),(456,124259109470341),(458,129755728085129),(467,15053020595190753755202),(469,112709740839044),(471,1153061709118554343),(472,113809252466820),(474,30830486412040401280090116),(475,120406322233476),(476,1720444884228038707),(477,106115154387079),(494,886471457437845056170932953120),(495,11363487112520941248532),(496,77380144857956366622785709),(506,1071978770998018193),(517,9335137992517053178016),(519,8892262985418631422092),(536,100066363097104),(542,981902380739747986),(556,9187586565073077551230),(559,314474553079777614144354091056),(561,1387177408666705956),(570,15385147558010829815834),(576,9371954913422083358862),(578,9224385468831423414426),(587,4259615216967070966198591963692767590933389378),(590,1153060609002791125),(602,1153061708313141455),(616,1720444884832018511),(621,1860056473481912423),(625,140204713058535),(628,140754468642997),(639,732894054785826105828500078600),(642,108202919607636518030991401),(643,123157516910679),(644,131404995559591),(647,130857387475110),(649,140204444623032),(657,127005942538412),(658,25636626539),(659,33853944816841031409844268),(660,1720444884026400827),(661,841827035181132546336299728900),(662,25692477882694733395968004),(666,1585329197751697425),(667,1639378441399271468),(678,1135039063399170220),(688,936843841591451784),(699,1144046262788341966),(700,1080995317645164718),(701,1144046262788145326),(702,1144045712428351662),(712,77380144862470411208065184),(715,9482761497897508184233),(720,8457975279314839592468633763332102),(727,3579082728200118861844),(729,1927607717301207090),(743,2292174757820739162940200808988716),(757,1711436585125814331),(766,1144052860663316666),(770,342311506039324676),(791,1010265462141191375150966652960),(794,140754603065566),(795,16711606453),(802,224855966892036),(823,9150413823508835803260),(824,1751936540138848260),(825,1769950938648330244),(826,106115490054320),(827,7674638263316085088398),(828,15385147558008749203476),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,945855437886095507),(834,1873533183275270176),(835,1711436585125765173),(836,1769972931565568044),(837,38388006873149807557795872),(838,3579082717203525926944),(839,3547445),(840,72845455256526777146785932),(842,3318025),(843,137451571470519),(844,3318029),(847,3481873),(848,3547409),(849,10805051408),(850,1126003273486491802),(851,3173137247941471289348),(852,12581188425508195205168),(853,3350807),(856,228704928792608),(858,3514649),(859,3547417),(860,3219739),(864,3252517),(866,3252519),(868,3350823),(871,1153061709319823535),(872,117661971939383),(874,3547433),(875,277330608654923736974124138512),(876,14499618272979467206722),(877,9224480046622218576019),(878,14794766178158820032578),(879,1819512527466643500),(880,1842030525603495980),(881,14942340130748496445506),(884,15237560094622271291418),(886,115461003051155),(887,14295687315),(890,9482747976646218530880),(891,9187442420738211446838),(893,3137847),(895,1445708812874547232),(896,3547447),(897,37480611406061045989883948),(898,140204712845505),(904,3350847),(905,981897982156013608),(911,3547457),(912,3252551),(913,9298280511169977049152),(914,3318085),(916,26643054691),(917,3318087),(918,127005875388582),(919,3318097),(920,1878068121400131634),(921,14610298737421724516418),(922,954843394345042004),(923,864771401797632064),(924,1134987379439861884),(926,1143994578694602878),(928,945894395664112087017563422823),(929,131953610063959),(931,9335174030111373131952),(933,990912327162527892),(935,990898033511268492),(936,3514711),(938,1080944183911415920),(939,963850593599782998),(940,307041169819187842248950194242),(941,819735405523927094),(944,14020088513050473570349),(946,1148553160883421371),(947,1008886589873487968),(949,810728206269186100),(950,9335174030107480490077),(951,3383655),(953,3449191),(954,3481959),(960,4132561606656395673604),(962,32038895686787773938122796),(963,172882053839387668386208036979474164097087),(964,51177427936563469212387987541813526534),(965,16175087821),(968,279807698323500495343442067494),(969,3481969),(970,136354073264332),(972,1860053722890649650),(973,1040455772025577641),(974,828761848581095571),(975,8855473082259450224692),(976,139101174472878),(977,9372026980360896495785),(978,34156139369260885760835601),(980,11806208974137992675345),(981,19647258416744840498020384),(985,3137877),(986,1441255788969852960),(992,4612122914324513988628),(996,846777897163571333),(1001,1148557009912447198),(1006,77380624486822979638263982),(1007,1153060609606910157),(1008,9445872508950931800237),(1009,139104395829441),(1010,628949711360424914528582926491),(1011,11806425167262682431505),(1012,140204444229813),(1013,1148555360644874433),(1014,1139547611097432248),(1015,140204713058485),(1016,1148557009912176828),(1017,4612194975767178092576),(1018,62871226962398830050443328),(1019,14021056788617746849869),(1020,136348636086288),(1024,262468981064678267941168398340),(1030,517249969098023311461261407400700556984364),(1038,3394583752916426981384),(1044,18777495616067495222851165422361100332),(1050,1491011),(1051,15384967400829514850324),(1057,1010265461698437987236273733664),(1063,9445872497403912134830),(1069,11806479210458210877493),(1075,4612100396326377136148),(1077,2150190453584585897409895756611588),(1079,1153061709319946462),(1081,106115355779217),(1083,136349240836228),(1085,218257487749124),(1087,123314603042287727034376258),(1092,140754603155640),(1100,9445746397716004733073),(1107,945861452287701431454964391988),(1112,14905541226988472623148),(1118,999912378182402192),(1120,15385147574503235821645),(1122,13208422760010325221414),(1124,115465624213973144286584870),(1131,1540287703248683087),(1132,1139548160517644349),(1133,154487894016032),(1134,135252279746741),(1135,123709890871443),(1136,210015244755006),(1137,1116972981131706408),(1138,210015244410942),(1139,1387155418501259314),(1140,1387155418501275701),(1141,3383639),(1142,3383607),(1143,1391682112235380839),(1144,3416445),(1145,37782916796576829731733536),(1146,4612235516962065317968),(1147,4612235516962065317920),(1148,1010193228122421061515146305602),(1149,3456788386828252150479121295447848218536230916),(1150,130857387319462),(1151,14093884496544566927422),(1152,1153060609606951132),(1153,123314344747336099095494722),(1154,124258572869796),(1155,1148557009912430812),(1156,12544348973408069525524),(1157,3383679),(1158,1157564209166024768),(1159,1153060609002840245),(1160,12080283700),(1161,136902083248192),(1162,12885590080),(1163,1148557007965921468),(1164,38388006967750141697196080),(1165,2810197),(1166,187472571678790),(1167,1715907196182986784),(1168,1157565308677881920),(1169,1157562001888608320),(1170,13208337187768711503919),(1171,1148557009912299708),(1172,3579082729299630407712),(1173,4686022494356415152160),(1174,38387896287281850679427104),(1175,3121461),(1176,1153061709118619863),(1177,141295700901952),(1178,140200082071730),(1179,3416405),(1180,67706561076259851942240309),(1181,139104396001476),(1182,1108012517094514854),(1183,3514721),(1184,2892097),(1185,176478126473248),(1186,1391648023146627120),(1187,118209849516210),(1188,7084378484500895293504),(1189,3449173),(1190,981897982156251301),(1191,1153061709319864508),(1192,1720444884831707191),(1193,3137857),(1194,3449113),(1195,1445689568937787430),(1196,38385793097219529056239648),(1197,1112492474403037332),(1198,106115355779241),(1199,945863872685284079609118720062),(1200,136905774579798),(1201,3137905),(1202,1153060609002799292),(1203,262470492037476332793191841836),(1204,103366442524819),(1205,118210855846020),(1206,1860056470931423294),(1207,101167352062087),(1208,1153060609606779061),(1209,137451571470517),(1210,3416373),(1211,1153060609002676412),(1212,1535760461839237140),(1213,25692699239112873404039188),(1214,1261037034869424133),(1215,101167217918085),(1216,101167352111273),(1217,1391648023012311072),(1218,3514709),(1219,140204713124024),(1220,1153058410314768553),(1221,4685909893919564873760),(1222,116010826260646),(1223,38387896287285699708518448),(1224,11806425149670160670752),(1225,1139548160853287093),(1226,1126021967399051411),(1227,869295894964846752),(1228,140202833617038),(1229,314474553079777614144353992736),(1230,1391681012522254396),(1231,140204712927415),(1232,1445688469291941908),(1233,3579082729299831422996),(1234,123159664394295),(1235,9076816018191838306482),(1236,2629913),(1237,210015244632115),(1238,9482747966750613733440),(1239,38388006873149807692054560),(1240,2531625),(1241,1144046262788087982),(1242,19647258416744840497987604),(1243,15168348324),(1244,9076816018191502762162),(1245,1387154318989631508),(1246,3449175),(1247,210562315862086),(1248,1139548160517742780),(1249,56826647010265992777535161802048978948),(1250,1711498158918287452),(1251,15839543365),(1252,163283987038240),(1253,1135039062660972740),(1254,76171182140342292813521032),(1255,139100905971886),(1256,3449129),(1257,1657386792460812336),(1258,139654687866976),(1259,235851754373152),(1260,4612235510914415558688),(1261,9298240001319292731525),(1262,1387141674270367780),(1263,563000536660975669),(1264,828762948898160788),(1265,1126020315983863991),(1266,1126021967399051474),(1267,16980336855),(1268,139103389196484),(1269,139103389196452),(1270,1396149973036736550),(1271,869298094659272849),(1272,16980091054),(1273,122058341245070),(1274,132504305901737),(1275,4686022487209253781536),(1276,9224412492627606724791),(1277,37783433282889047305846804),(1278,13208364209916567248966),(1279,1153027619828441233),(1280,3911115110478942609412),(1281,7674638264415596716168),(1282,1720444884832100455),(1283,633901169285962898889598427296),(1284,8523413676736950698153),(1285,122105418783589787358388268),(1286,38388006895679902000398401),(1287,11437553318590417379366),(1288,15168208933),(1289,136904701427878),(1290,633897844481704541626427506832),(1291,12953559214),(1292,1153061709118619873),(1293,1711437685778513980),(1294,14899749006),(1295,1153054008711544977),(1296,3579082717203660242976),(1297,136903559659604),(1298,193520556802113),(1299,140750441873553),(1300,37783433354950489835978772),(1301,19647332235247982129446932),(1302,1531274456680013877),(1303,188022327517254),(1304,314470321470415540720478142508),(1305,1153054011731607725),(1306,140204578291884),(1307,116560447070292),(1308,14020543417295574089788),(1309,9445818463005818855569),(1310,105565330792512),(1311,1153054008711512224),(1312,1445724208050831420),(1313,37783433354935644281241632),(1314,136901412159542),(1315,108203546882508916916019270),(1316,139654687866964),(1317,140750441873584),(1318,1040432681274720431),(1319,1585329197751205905),(1320,136900472635432),(1321,14020088513050473668653),(1322,792359005287501326795510612000),(1323,140754200355000),(1324,21103644529454774388236772759101038598),(1325,68310359903299754909147156),(1326,140750441906360),(1327,137451571470514),(1328,11400650838089163833364),(1329,1787965337157812228),(1330,9335043388884110278804),(1331,633901772974231057246461550752),(1332,5192923331761277002917761473871892),(1333,1153058410314866871),(1334,15839297573),(1335,414379000178720788),(1336,1153054003207970897),(1337,14899699872),(1338,9408875429213507043496),(1339,1085498366040080493),(1340,139652339056695),(1341,1153060609606951100),(1342,1153061708850118883),(1343,14020088513049064480837),(1344,1441249191900200992),(1345,277331515939624790701357154348),(1346,3023129),(1347,1531305793096949828),(1348,136901479989417),(1349,15975348768584749072392),(1350,1022420481855627428),(1351,1040433780048076967),(1352,990895284665188492),(1353,1387155418165714980),(1354,101167352160429),(1355,1116998822943662096),(1356,58035080926042198874169384),(1357,1783483730447679532),(1358,886458763938104537795170590758),(1359,3579082728200118468628),(1360,4538335941879644028948),(1361,1022418282630906004),(1362,12685058222),(1363,139103388934313),(1364,140754468692149),(1365,1711436584052219964),(1366,15385147560759206117436),(1367,3023201),(1368,279807093712985204193264795680),(1369,1157562001888608368),(1370,77380587498732848476881044),(1371,140202498285778),(1372,100067638435892),(1373,1153027619828269117),(1374,2531609),(1375,102770058244436240212721684),(1376,122057536045201),(1377,936845489248239752),(1378,1387155418031472676),(1379,1153058410314866857),(1380,936845490254913671),(1381,209463475404832),(1382,1139548159443697837),(1383,1265547233580154912),(1384,136905707937973),(1385,139103388934308),(1386,136902083264576),(1387,210015244238899),(1388,7121280982050014674960),(1389,14899478675),(1390,138550679928919),(1391,3481897),(1392,31433842382078812738453512),(1393,188029843726421),(1394,4612122915425703477313),(1395,4685968426419525910560),(1396,127005942538421),(1397,139650191573079),(1398,8117414159882596286597),(1399,8855301943827497287845),(1400,1148550411634352305),(1401,1117019159009239081),(1402,135255904018630),(1403,9445881518900375175340),(1404,138004548583588),(1405,9445881518899099713708),(1406,9445872482560236757152),(1407,869294794445602832),(1408,4686035998008135893024),(1409,135252883726517),(1410,1117010918041362486),(1411,1531277205727518788),(1412,15827783850135449673749),(1413,1148557009375445207),(1414,38386973855492675073212436),(1415,1153060607593251003),(1416,7674777876553801015436),(1417,136902083084343),(1418,136354408882380),(1419,981897982156210240),(1420,7674638256168252801157),(1421,14094708658021262041135),(1422,1144034165945630846),(1423,936845490254913669),(1424,8043699247229109936261),(1425,12987016787981436035104),(1426,3137817),(1427,12987070831176964505632),(1428,32038895677780574549164076),(1429,1013418780964036744),(1430,1711436584052072507),(1431,20605184100368234123130393486312914948),(1432,1148555359906676951),(1433,1117007068609527953),(1434,74960485212607560323203220),(1435,140750441906352),(1436,9408924951217557602464),(1437,117110941868213),(1438,9408979023553701462238),(1439,891803995416363143),(1440,63473212927219888730776961222961381420),(1441,130857387704535),(1442,115465402853049207104331808),(1443,11806488233050628382752),(1444,108312969494662),(1445,115465402853036562720612384),(1446,990909030104334517),(1447,7121262964898364047376),(1448,1720444884026376251),(1449,981902929958592644),(1450,9445881518900375175361),(1451,139100838912178),(1452,14905446628855839596585),(1453,9076883578784056795311),(1454,981902380337037398),(1455,1711471770773463132),(1456,1148553160883462366),(1457,10921224649951181832200),(1458,1153060606586691772),(1459,139104865722574),(1460,1950105370647330821),(1461,1139540462862188716),(1462,9408947495606255362220),(1463,227057674960958),(1464,1139548711078707404),(1465,1139543209829433489),(1466,210022760964218),(1467,633901773749088904827306033340),(1468,9150670559477277343948),(1469,136355616866513),(1470,7674638256168252850309),(1471,1153060609002537147),(1472,9076883578782177681577),(1473,4686035998008135876640),(1474,1153061709319749815),(1475,140750441873469),(1476,569517103277352646072343863432),(1477,37783433354935644885319712),(1478,170982581846078),(1479,1139547611097309365),(1480,1153060609606459485),(1481,1585335794821406752),(1482,132504104681649),(1483,436893146467696648),(1484,9076838537839242690726),(1485,9297978721614351212598),(1486,671089676161122312),(1487,72845455265533976401526924),(1488,1080983771162443888),(1489,959376134184804486),(1490,986391683225780364),(1491,74357461319984127709347974),(1492,210015244755054),(1493,7674638264415596716172),(1494,8892267488468502978700),(1495,9445881521099734130863),(1496,1144046262788169902),(1497,11437445232199360462895),(1498,32038969451244420835147780),(1499,9408965501757622247602),(1500,62871116281942085045723278),(1501,1441187618913361937),(1502,8855513642150262997146),(1503,13208945174268498165798),(1504,1148554810150936802),(1505,14020088513050138124341),(1506,9445809432165721956512),(1507,1035950524204638342),(1508,1153061709319880887),(1509,619044376919506660841263349906),(1510,1153054009718317232),(1511,1148557009174192321),(1512,96218006110353),(1513,1720444884228038718),(1514,279807698175895011507852148768),(1515,882806694182461588),(1516,16577495204),(1517,562167573939998182885985502073618254250028),(1518,132506319233197),(1519,135255433986159),(1520,15839584420),(1521,990909030104359060),(1522,15839584452),(1523,15503040581),(1524,15385624957713340080188),(1525,959367887847833733),(1526,1121523314097315975),(1527,1139547611433148600),(1528,140204713124062),(1529,140204712829121),(1530,136905171460193),(1531,38387896287284599928447056),(1532,8117526774614909689990),(1533,1035925232349929606),(1534,136901412257846),(1535,1126035162276708530),(1536,1387141674270367764),(1537,1153060609606779073),(1538,136904700715105),(1539,25692699239116721896177684),(1540,120960574963860),(1541,1108016365720846543),(1542,140203236540623),(1543,122059683651744),(1544,15973802199),(1545,77380661285711338512711744),(1546,1153061708514468047),(1547,1017921280006226052),(1548,140204712886465),(1549,123708951093408),(1550,140754603065569),(1551,140754603090127),(1552,140204712927413),(1553,139102516822164),(1554,1950094376806252576),(1555,15680241429891399680048),(1556,36875853429412795251048468),(1557,9187347846801680384148),(1558,628947897750357090497287733383),(1559,139104396001444),(1560,8744680027829260558468),(1561,186922681524277),(1562,1062973769558466741),(1563,1153061709118644446),(1564,1387190604416909365),(1565,193521630584849),(1566,1153060607593439420),(1567,136901412257879),(1568,15503753380),(1569,1878034033519509524),(1570,1135039063399170237),(1571,1126036811544150194),(1572,4685968444012920029216),(1573,7674768869354546274440),(1574,8892253978219376681096),(1575,1153058410314866869),(1576,1148539965468762310),(1577,462804790350056342200316504162916678811652),(1578,1153054011597381808),(1579,9445818463005751771311),(1580,950367285595668612),(1581,8523224525001905701000),(1582,15975389310328519335968),(1583,118209782366374),(1584,140204713058524),(1585,1148555359906676919),(1586,9076838524643022659753),(1587,98967322140813),(1588,8707881115274284695684),(1589,140200014921894),(1590,100617462030484),(1591,1108012514208530601),(1592,981901280825409620),(1593,1144046262788145329),(1594,1139511872942579848),(1595,9445872508951670259881),(1596,1040432681274720422),(1597,1148548762367180998),(1598,2576128490155799620174094440783916),(1599,4686036004055785635872),(1600,4686036004055785578528),(1601,887308094182588581),(1602,1062973769558425768),(1603,9335174030110164943016),(1604,127006882062505),(1605,4686036005155297263648),(1606,4686036005155297206304),(1607,117110136324243),(1608,123709689569415),(1609,779215655408902277),(1610,1017926228882333860),(1611,1153060608667312321),(1612,131957436235919),(1613,1468229559052197894),(1614,15385147574503101579341),(1615,6004321182859828938078344638955526),(1616,1261030437799755793),(1617,950360688592978068),(1618,139103388999853),(1619,21103786620225480697436294949256937516),(1620,4686022490505305563183),(1621,9408947493956988100806),(1622,68310360011387797246804053),(1623,101717107875892),(1624,1720444885033427047),(1625,9445818456959444689056),(1626,15839035529),(1627,136353267941531),(1628,828759099801927813),(1629,1148554810687496376),(1630,1148554810352263394),(1631,1139548160853287132),(1632,1148557009979580604),(1633,140754200043703),(1634,106115154387110),(1635,140754199961769),(1636,14020088513049064382509),(1637,210015244632155),(1638,1387155418501308469),(1639,10920940892388331913233),(1640,1022438075987951764),(1641,193520556679200),(1642,9482747966750479745108),(1643,1080990362929848399),(1644,1139547611097129129),(1645,12876304794493026664514),(1646,262463237744553761983627837444),(1647,152464114477142015958780054190553332850734),(1648,25692072022796618007199776),(1649,7674777876553801015432),(1650,1085498366040055973),(1651,1399649690384446239676136643772422),(1652,9445854463212917866550),(1653,262460819745340580137078677510),(1654,3579078224600491098132),(1655,136905774579814),(1656,1148541065248735328),(1657,9445872513900143550645),(1658,262470492037476332790507159556),(1659,1153060608667254963),(1660,6247145584145743035067464222392326),(1661,1153051809688166560),(1662,8117526774614708363397),(1663,124807187751066),(1664,391854953788383236),(1665,115461750888668854173556846),(1666,130857387352233),(1667,1108016365720846471),(1668,391854953653649412),(1669,11437445230550093045801),(1670,14093884498193834369086),(1671,89464680084053315413131272),(1672,1062973768954380456),(1673,1148555360645005505),(1674,841824919413288674461464182788),(1675,2804215883863232159750),(1676,2535581007852476998544656895000622),(1677,12550668430),(1678,6789226076824916705332),(1679,13221642374),(1680,120960574963733),(1681,15089724917309073965102),(1682,51177427995990032112928328846229807124),(1683,1153058405146689623),(1684,89464347812967061796225029),(1685,15089914069593136472110),(1686,563003285440045109),(1687,1441205211435089968),(1688,1711436585126027349),(1689,18777597050402363529304283675741339692),(1690,96716463884617087231197205),(1691,135255165427878),(1692,9076838540037124972679),(1693,138001058816178),(1694,210015244230715),(1695,1585320400450543648),(1696,188187742376975085190313558022),(1697,1139514621787897910),(1698,14610330271413866733609),(1699,1639378441399410732),(1700,119688268305299409180672066),(1701,139104395755684),(1702,1139532213974204470),(1703,77380587633840837364678710),(1704,77380661434346623453364278),(1705,16846258372),(1706,9335119953376042066052),(1707,111225344855152482161532969),(1708,981897982156128310),(1709,1135026966690889852),(1710,508960088569397265),(1711,58488323989294119146948471849461481476),(1712,263407994123709836569767681845810372099719854280785940),(1713,7121289990348245041307),(1714,15680241429891399876656),(1715,1153027619828342944),(1716,9445872482560236658848),(1717,77380661420849022000414892),(1718,819754093932625941),(1719,7231862348606625349765),(1720,14020088505352482988085),(1721,114859316620739711664037924),(1722,9408956502806651158732),(1723,14905446628856040955950),(1724,1008905279020638229),(1725,1878099459092267090),(1726,1080962874132307989),(1727,127006747828393),(1728,1148541612991119529),(1729,6494042131851214160008),(1730,132503634845865),(1731,11678351515),(1732,9335043388883304874129),(1733,9335047910078071439424),(1734,462835196014521888904536679894824343715846),(1735,1148540514217754688),(1736,1860043276791988303),(1737,9445872513898734067886),(1738,1067465824917815432),(1740,139104999932077),(1741,31242719746572683374399508281472702689574543065094),(1742,111225344837137533896097839),(1743,139105066664108),(1744,1842018981268070406),(1745,1085491218207932576),(1746,122057469034656),(1748,9150409312211687325828),(1749,139105067212996),(1750,1153060609002799300),(1751,9076883578784056729766),(1752,628947897750357090495676924070),(1753,1135039058835308677),(1754,13023910283276955811888),(1755,1824005682270191620),(1756,127005942538409),(1757,136354543149262),(1758,1121476580557750368),(1759,136901278040116),(1760,1824030971037630470),(1761,1117016417277452433),(1762,1148521271220617388),(1763,1117016417613070540),(1764,140204377366732),(1765,1116971880008917041),(1766,136349106315297),(1767,74961075454363176883257360),(1768,16644489303),(1769,1148555360443424943),(1770,139104127238318),(1771,3023169),(1772,77078245489483132221939887),(1773,136353804877921),(1774,9408956501706602660044),(1775,16174915748),(1776,32039855025576994484535300),(1777,77078245480486929828659360),(1778,228704928890960),(1779,136349844816004),(1780,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x365e22287590885 0x2b126d3c67d1161 0x339e05e827f19ce 0x365a637c5db18dd) (w 0x29644644d97926e 0xdcc64488b517a6 0x23ac3b7890b08ae 0x111417582e50e7e)) (q (w 0x6642148ce704fe 0x195446580a3017a 0x18fc469865910be 0x35443a80151156) (w 0x296606d884701b2 0x32243ac83751169 0x115c222844306e6 0x1bac37988eb130a))) (q (q (w 0x1d6605e88750852 0x28141ba8d970f6d 0x16ac63788b5032a 0x211c3ac8a5904ba) (w 0x2f42ff842901b6 0x234c32a88cb0146 0x21d400a88ab0c7e 0x22d4682884694b3)) (q (w 0x332c50289510a9e 0x1fe459549518bda 0x345c074812d0fae 0xd7406a80d906e6) (w 0x24dc4de844508ae 0x1efc3db87b90d6e 0x232c52c83a512a2 0x196432a88d310be)))) (q (q (q (w 0x66421488ab0c7e 0x28c05e8875002a 0x10fc22a8dda94b3 0x36406a8d169657) (w 0x29665958a5898df 0x282a673c3d9074d 0x105c5b84a0b8636 0x361220bc40b197e)) (q (w 0x105c65f85a50bea 0x361462b44178a72 0x3152181c30313e2 0x14e41818b7f1b0a) (w 0x4ec25284168607 0x9bc6d781d4882f 0x2dc62ed82ab0b8a 0x162c1718c250f2d))) (q (q (w 0x22d42f985510c3a 0x4b41188c890f2a 0xfdc1cb84050822 0x129444c84df0fae) (w 0x234c20b88cb0276 0x6041554899933e 0x33dc30c89f10b6a 0x12c43ca85450c42)) (q (w 0x211c52c8899096e 0x22664558015094a 0x25d449b8d8d106d 0x315619d8717184b) (w 0x186235dca630d75 0x32fe2a283631aa6 0x22626a9c487153d 0x1c0a44cc0db1656))))) (q (q (q (q (w 0x365e1658d8d83be 0x374415981391ad1 0x296444c885f1ad3 0x17141524899802a) (w 0x2a240af8ad314b3 0xadc6f6c5d11bd7 0x37c644c80151bdf 0x5444c86510a0e)) (q (w 0x37d615b8db89be7 0x2112149c5470525 0x5444c864f1bde 0x5f45e94def81b6) (w 0xfe4364837b1192 0x28bc26a8cd310fe 0x23ac3b7890b0ebe 0x35820bec73f126e))) (q (q (w 0x1da41728ad70646 0x1adc61285a11216 0x7407486af0d5a 0x6640be84451a2a) (w 0x37bc2148ced01b6 0x2f409880d501b2 0x30ca364c0a31be6 0x1b2448ec34f123a)) (q (w 0x2a22364c0a30852 0xfdc1ff87db0ac2 0x1d7c07484d50096 0x15863a489370d6e) (w 0x4dc12280651711 0x2e261fb83ff0fb6 0x1d7435b88eb1b35 0x2a245c484d50ed2)))) (q (q (q (w 0x10a422a8df51172 0x123c06c835d10fa 0x212c2b084450886 0x4c467686c91566) (w 0x5431d85ff01b6 0x28c6f980bd1132 0x1d0442b45618852 0xadc3b7890b1bea)) (q (w 0x2a2418b82928d93 0x1cfc2218293890e 0x2f441982b70d92 0x24cc327885d0852) (w 0x5432980a30bfe 0x158606d88990ac2 0x2ff2364c0bd0145 0x11b44544933998e))) (q (q (w 0x22642b08d269713 0x17cc4a68c2e9867 0x32fc4808dad0b7a 0x4c454f84870606) (w 0x1b2461980150ac2 0x331c4224c338852 0x36c2b088991866 0x22646f88bfc9867)) (q (w 0x33ac1758c069a4f 0x281418e83230b56 0x1dbc48588c917a6 0x2b8a603c4450e7e) (w 0x6b43568a1311d6 0xd7463784ef01d2 0x5f452b844509ca 0x6646638835107e)))))) (q (q (q (q (q (w 0x36467685611132 0x30cc0988a9f091e 0x5f669384290d92 0x1ab42d0890b0771) (w 0xd3463780e90d5e 0x364247817d180e 0x349c0988a9f01aa 0x1b2405181990852)) (q (w 0x35620bec0db1866 0x18721dcc4bf098e 0xee461b46c993e2 0x17c454f8487197e) (w 0x24cc0988cc71096 0x22640518429017a 0x560be8561002a 0x2ae05580ed1795))) (q (q (w 0x5f62c28aaf09a9 0x362a00ac0db0029 0xc3c52e4899895a 0x2abc6638832955f) (w 0x2dd40534ae381b6 0x2b8c15f8a3c96eb 0x11b442a4ae3998e 0x15862b08ae29797)) (q (w 0x228a47dc15511f5 0x99447d4ae394ae 0xd4c3a4873f0e02 0x1a3c13f828102aa) (w 0x49a132c25f0e92 0x284a1a9c3ef07e6 0x844603c2130902 0x242c3a04c338af6)))) (q (q (q (w 0x350c6a747418ede 0x21ba61bc5b50ba2 0x33ae2f8863107de 0x187458b84770c65) (w 0x27c42e585f10fe2 0xd4e1a98c329a4f 0xe6c641824b0b49 0x14e427284eb09da)) (q (w 0x36c3fe424b8ca6 0x1d0c2b0824a9867 0x30b402181269a9f 0x29bc1b98a13174e) (w 0x7526c5c4e50c46 0x18842fa8547178a 0x2fd46c584870c3a 0xad405e80db1a86))) (q (q (w 0x15fc2b086530bc6 0x178c15a8d4f1572 0x2f1609c8653189e 0x16926a7c12f1941) (w 0x1db454f4d9b8842 0x10a45b987c5025e 0x293c1548d4e8edb 0x246c4e14a4f825e)) (q (w 0x2a7c060848f1a2a 0x246e05e842919da 0x5cc2f78d2310fd 0x28145e98ccb099e) (w 0x1dbc485875f1192 0x10a4221873f126e 0x2b641a44b738aa2 0x2dcc243861d0bea))))) (q (q (q (q (w 0x4e46a18835149e 0x1db44224ad9817a 0x20fc3fe8d4315b2 0x36c05e82770ac2) (w 0x194c5358653178a 0x194c6278ab88edb 0x1db6329876d14d6 0x6a456282611a89)) (q (w 0x201a5e2c6d50d1e 0x194c5354d2388da 0x320a3b6c76d187e 0x29ec27584ed061a) (w 0x2b64422430d8a72 0x2b642bf8c3695b3 0x158406d883f0ffa 0x1db42e885cd0ca6))) (q (q (w 0x30de06d883e95b3 0x211452789ff0f89 0x30ac0588a7b01b6 0x194c55c82bb0612) (w 0x1db42e885bb0b6a 0x17442b08c3315b2 0x174461f43098eda 0xa82184c3090eda)) (q (w 0x11dc6ac476d8422 0x350c2f8861d0fe2 0x194c425886f19d6 0x194c53589ff81b6) (w 0x194c6274ad98612 0x351623b82d09857 0x2b642e585d115d5 0xad440b43098612)))) (q (q (q (w 0x7945614ad98576 0xe6c1ce8c8303da 0x353c3e384eb09da 0x183c22187490d6e) (w 0x9dc3ff8429090e 0x1fd2561c5bd017a 0x47c1f180ed16fa 0x1f1c10486a3024e)) (q (w 0x2c5c52782ab0112 0x151c2a2885d03aa 0x17d45618621190e 0x9dc3ff85c10be6) (w 0x5545e247f5817a 0x114561c3b50e42 0x1e4c3af80e7003e 0x24dc54f8b7311d6))) (q (q (w 0x110c3a4873f0e8a 0x121c297885d14de 0x1fd430e861b14f6 0x1ffc21480d901aa) (w 0x158406d8833109a 0x2ee26f7c309017a 0x47c10484c907c6 0x27c404082ab024e)) (q (w 0x217452787c70d46 0x17042f98611190e 0x132c13b87ff08aa 0x27c25dcc0bd0c46) (w 0x54c347878903ee 0x110c534874901b2 0x213421484870c2e 0x1e3a6f8c2e3017a))))))) (q (q (q (q (q (q (w 0x85c2a88587184a 0xf8c5fa809b10ae 0x4040788b1707de 0x36406a8127023e) (w 0x1f1c35189f10102 0x21742978545149e 0x2ee46f88c870c32 0x1ffc2148def05c6)) (q (w 0x36c4198277109a 0x2ee618480bd0ac2 0x189442b854f014d 0x37be2de85e5140a) (w 0x1edc49b89c70889 0x10a42de860b1bde 0x2d8a4e3c64f10ba 0xed436a8a1302aa))) (q (q (w 0xdcc3a480e710ae 0x110c54f8b7307b2 0x1ffc243889914de 0x2f42b080db109a) (w 0x35406c83090852 0x16ac5fb8c9e96c7 0x3a456286c5099a 0x1adc36a868f178a)) (q (w 0x7e419446c5817a 0x23244af85870bde 0xdec3888551140a 0x1efc22b801f1206) (w 0x10a43a987790f2e 0x1c46244848f109a 0x31bc3888d410d89 0x2f42218445091e)))) (q (q (q (w 0x213421480d501b2 0x1140738ac28e23 0x36405e8a9f16e6 0x116214845701aa) (w 0x191402981550d89 0x115c00f80451206 0x24dc47587930ebe 0x1c443a4873f0e8a)) (q (w 0x7e426842901b2 0x82469b806118d1 0x13241f180970136 0x49c08f810101e2) (w 0x187c4f883170102 0x271c5b1801f0a5e 0x217452787c70d46 0x11543118bb90c9e))) (q (q (w 0x158405e82770ffe 0xc2406d88330996 0x304c6758898803f 0x15c469340458bfe) (w 0x18622b0cbf50ade 0x131c6c785451132 0x248c43185f11aa2 0xc242ff80db003e)) (q (w 0x20ca00fc3091796 0x7c40c80db0c6e 0x174451e401f8612 0x210200fc309003e) (w 0x216432980db14d6 0x11b44524309803e 0x1b1606d88408c33 0x7e00f83090ba2))))) (q (q (q (q (w 0x13ac5ca839b0b49 0xc2629c8b7f192e 0x151c6ac857303a9 0x188465f85f30bea) (w 0x350c6c584870c3a 0x92c4228a4f0d46 0x36c3fe883f17ea 0x2f415a82bf189e)) (q (w 0x366a125c6530bc6 0x1adc6a787c5169e 0x321c24384430e92 0x1ff428b88450a72) (w 0x10a405e824b01b6 0x178c15a82bf189e 0x2b62125c01f0ca6 0x178c125871181b6))) (q (q (w 0xad44ff424b8ca6 0x92e32985e30496 0x226458b85f30c39 0x27fe52f81d492bf) (w 0x28cc14f82090c1e 0x2ddc287859b0e8e 0x257c1bf84070aca 0xb0442b85e312ee)) (q (w 0x37c2307c5e304ee 0x321c30786118c22 0x183e12587ff04ee 0x15cc4afc3ef1b49) (w 0x187430d88990a8e 0x178c13b82c10fea 0x6346034a6b97ea 0x1a8c53589f11587)))) (q (q (q (w 0x2fd4307885d149e 0x132c22a87ff0582 0x178c42b82770c46 0x28f2307c24b017a) (w 0x92c3078a6b998e 0x2bbc0f6809a8c1f 0x15cc1f984091906 0x184c44c8be509da)) (q (w 0x15ea44cc4e50c9e 0x36644afcac312be 0x2fd441989c71132 0x293c06d87c70d46) (w 0x188c26584550ffe 0x193c42e80bd04ee 0x1e8c1068a089133 0x13945fa8a3d056e))) (q (q (w 0x183c44c864f0c46 0x29ea307c24b10ae 0x217464386110fea 0x9dc3ff82c10a2e) (w 0x92c00f860f0bc6 0x37aa308c24b14d6 0x1ffc06d8833056e 0x1844327885d0a2e)) (q (w 0x183e125801f0c1e 0xaf46bf839d18e9 0x36c56888328c23 0x183e125860f1032) (w 0x29ac3ff85170089 0x248c431856110ae 0x7c2ff824b0c1e 0x178c15a8c3e808b)))))) (q (q (q (q (q (w 0x1145e58045121a 0x17342e88c36808b 0x16d418688448497 0xaec32985d10b6e) (w 0x92c28b80db057e 0x92e2e882bf1866 0x92c186c653155d 0x5b200fc045003e)) (q (w 0x321453d424b83d6 0x174400f8a3c8ac3 0xad4362401f808a 0x7e00f8859061a) (w 0x1e52022c08503a9 0x253c48b83d308ee 0x2f3c67585710f42 0x84c240460f90de))) (q (q (w 0x13ac6aa84ee8d8b 0xdac0b584ee8feb 0x22665bf8b948fff 0x1432486c95d0379) (w 0x59462049238ae2 0x1efc464495d86d6 0x29ae2de87f4938f 0x23263b7890b1191)) (q (w 0x2a5c07785f50d49 0x129445546a5949e 0x36c42884aaf8d4a 0x204400f8d689587) (w 0x2d8e0078ba695df 0x27fa57ec13915f9 0x27fe2ed82ab031a 0x23f40ea86c50a21)))) (q (q (q (w 0x232a362c26f053e 0x2f41a488990d4a 0x1a960cc82c3105a 0x18742fa8a970691) (w 0x232c5578a66952f 0x1a9445583491132 0x29741618139017a 0x1a9600f8199105a)) (q (w 0x2bf244cc545129d 0x7c06d8847055a 0x1a9600f8aef0d4a 0x1964533cb2b1155) (w 0x1a96187801f0d4a 0x566549815911d1 0x2af414246bf8d7e 0x7545478922955f))) (q (q (w 0xd8c4f449238ba6 0x7c352885e93d3 0x1a96250861c803f 0x1884547c54103a9) (w 0x18742de85f516b6 0x1d1e1208746957b 0x1e52501c2411405 0x45408d80f100e6)) (q (w 0x2bf62b28c0a95df 0xa025b9c2090b39 0x1a5c0ea4b7795ae 0x2f40988a9e8d2f) (w 0x84410485a29773 0x2f225e2c1d50556 0x166a5e7c9f10ad6 0x8445b94bf78ada))))) (q (q (q (q (w 0x301e4a98ad696e7 0xe6c605c1e50b49 0x1582609cd1109da 0x193c29c85b50b6e) (w 0x304e60984ea8ac3 0x29ec4f88b730555 0xb0460985bd0b8a 0xcbc327856117de)) (q (w 0x13b22b0c539003e 0x2dec5b9cd111816 0x188430d84a10b7a 0x7942764c0b8a72) (w 0x2fdc3ca4c379a22 0x240425684a116f6 0xc5c4f88d110b7a 0x2fde2b085391816))) (q (q (w 0x302e2f984a10c3d 0x22ac41684871771 0x242c3124c4f8caa 0x3394222854f0e7e) (w 0x344427584ed06ba 0x313c30f85bd0bca 0x234c29c8c0b16f6 0xb1c1524c4f8c7a)) (q (w 0x34442db85c5065e 0x14e42148c4f062e 0x374441680bd003e 0x28c22b0c56117ee) (w 0x2fde3148625063a 0x3452627c3df0f11 0x1edc35b89370182 0x17945ba4c698f7e)))) (q (q (q (w 0x17944c74b758b7a 0x263e310861d0a5e 0x9623c8c16f0f21 0x82e04f80970416) (w 0x96629185c50d89 0xaac305818d16d5 0x135212cc25913fe 0x156465346c587f6)) (q (w 0xf3c5368a68990b 0x2e82534ccbf0a8a 0x29a45c284bf098e 0x233c2f889870582) (w 0x233e00f832f0852 0x7541ec81f712cd 0x17d42a38b1d14db 0xb9430e86210be6))) (q (q (w 0x231c62a82e305d6 0x20dc38b4b1d90fa 0xd3662a833b069a 0x2c742f8861d05c6) (w 0x7c21480d901aa 0x2ee4243848f197e 0x10a400f813119da 0x31562fa8dd4963b)) (q (w 0x233c00f822d1639 0x2c766788b84919f 0x325e2368987115d 0xb04534846d1639) (w 0x10a44ea8c970be2 0x1584467801f065e 0x16843578d4e919f 0x27fc09b825d0fb6)))))))) (q (q (q (q (q (q (q (w 0x10a422a8bf512be 0x35406c887d115e 0x9e463781a8963b 0x24dc2d08adf088a) (w 0x145c48d86af0d66 0x36406a8b1d1172 0x10a445788c710fa 0x36406a834c84f3)) (q (w 0x187c2a38279069b 0x36c4258131045a 0x7c5dc848f090e 0xd3213cc8af0852) (w 0x304322434d8852 0xf643a489030d6e 0xd741b1894d088a 0x17cc30584eb09da))) (q (q (w 0x10a45dc82790b7a 0xd3417188c710fa 0x194431d88af0262 0x7c2ff8ab3045a) (w 0x187c2a3869684f3 0x1a5e10285888c17 0x1d7c19c831f1ac1 0x168243ec2e50e2e)) (q (w 0x10a412f887d01ba 0x233a43ec25f136a 0x1f7a13cc56104f2 0x2f413c47df8a8a) (w 0x33ac25f871284f3 0x29a42e5863b17e2 0x20542f8863b017a 0x22ca13cc42904f2)))) (q (q (q (w 0x18742f28b7517ee 0x22e643882e305d6 0x1d7c5a08d3f08ad 0x309410c82230e9a) (w 0x21c463488b9069a 0x123c2438ced1176 0x35406c84291772 0x22c2438c01f0262)) (q (w 0x18943148cd70dc6 0x4c4634852516ea 0x10a448e48b98bca 0xbac45c861c918f) (w 0x354116834d05c6 0x33b4243848f01b2 0x10a40988bb910e2 0x1c4a438c8c7003e))) (q (q (w 0x17cc2fa854714da 0xbac172861d0c42 0x20a2389c80b05c6 0x1d7c19b84d5063a) (w 0x309410f82290e2e 0x35465f8713069a 0x33b4243848f01b2 0x7c21481311772)) (q (w 0x21c4407880b118e 0x20a60608da68e27 0x1adc38f822d0672 0x18ac5ef88a290e3) (w 0xdcc438833317a6 0x1cfc475890b08ae 0x229443684290e92 0x5c535861c919f))))) (q (q (q (q (w 0x111468a848706ba 0x7c21488cf0886 0x364236886d05c6 0x17446a6861c9237) (w 0x35448d491d8b6a 0x36c17182eb123a 0x1394451491b803e 0xf1400b84970fea)) (q (w 0x110c2228d1506ba 0xc8c62786f3130a 0x1d343db833508ae 0x21b44528c250e2e) (w 0x7c11685ff0852 0x36448d80d5092f 0x9e43898b8908da 0x15843898d230ac2))) (q (q (w 0x1bec5e9471384f2 0x2f438946fb9a16 0x1da42d58b448e27 0x30435786b70b42) (w 0x7dc5a08d770cfa 0xb8c17588b90c16 0x2ee424784871176 0xcda45cc13118d2)) (q (w 0x88c38b86af1052 0x35445c834d184a 0x10a409880d919da 0x20a600f88bb118e) (w 0x342c3158c051165 0x3742d086f90f6e 0x211412f832101be 0x231c00f84291052)))) (q (q (q (w 0x2b8428b837a8b43 0x1354637815507f2 0x1da42228d1508ae 0x149443887490ea6) (w 0x123c06a82eb18d2 0x2ee406c8ced069a 0x8b446384290262 0x1d8c6a38c269053)) (q (w 0x2a7c3bf887f1167 0x19ec3708d6119da 0x17fc21483230666 0x7c17282eb118e) (w 0xd4e1a98bf48667 0x168600f88290b41 0x1cfc0748c6f0889 0x28aa3bfc4290d5a))) (q (q (w 0x242c5ed8ad705d6 0xcc465383329173 0xc8c18e88c705d6 0x1b844214333803e) (w 0x3094114875f1087 0xc741918333069a 0x36406a877f1172 0x4c45dc8ced091e)) (q (w 0xcce463801f0852 0x16862d0880b101e 0x34541ae80170fe9 0x10a4467877f888a) (w 0x201c06c886d003e 0x1e463c882aa9017 0x228c29785170aa2 0x138427284870c3e)))))) (q (q (q (q (q (w 0x202c22185bd0b8a 0x10a417182eb119e 0x7c40380d9045a 0x36406a849701aa) (w 0x1dfa24bc8070ba2 0x374451826509ca 0x20f419080df0df6 0x201c00f8429092e)) (q (w 0x168445488a510da 0x9e438980bd0ca2 0x191447c40dd8ac2 0x24fc06084d309aa) (w 0x99638c871d12aa 0x33ac3f88d450c39 0x17c419d82e317e2 0x4c413281310b96))) (q (q (w 0x20ac116881b104e 0x3743fd88310ac2 0x9e606e8dbf003e 0x18842a3813712bd) (w 0x11545fa8a9f090e 0x125e26586230852 0x2a7c28b8487131d 0xb8c24b879f104a)) (q (w 0x293c13287c30676 0x209c2148ab90262 0x7c415822d1036 0x6a428b817e892f) (w 0x1b1c45881df0342 0xce419d867d0646 0x1c7436980d901ca 0x2c2406d80b50176)))) (q (q (q (w 0x5fe00f822d0262 0x20ac40d8827092e 0x1fec2b082791b7e 0x75c12c427981ba) (w 0x17fc24382f7026e 0x115454f82e3104e 0x18ec32888230852 0x23ac4e142598ba2)) (q (w 0x161c570878d00a6 0x122417b81e303be 0x209454f8517091e 0xc7419182590f3e) (w 0x9943e183390676 0x2ae40988a4f01b2 0x206c41385ff0852 0x208c415801f045a))) (q (q (w 0x5fc31d88310ca2 0x208c415881b104e 0x9e431d88310ca2 0x3762b080dd0ff6) (w 0x27c430e8c550c41 0x9e60c682aa84b3 0x125e292896313a5 0x9622d0c21f1aed)) (q (w 0x15c40a746c7894a 0x1c4e2148bb88df7 0x15140ea89e30f29 0x121c3bfc61f0a8e) (w 0x211c17186fb0e26 0x8b409880db069a 0x1394606801f0be2 0x21ba389c517116a))))) (q (q (q (q (w 0x174c2f88a691b92 0x13b44a684ea8f3f 0x184e30984a1095a 0x158446587131021) (w 0x1dfa389c0dd105a 0x37442f886fb13e2 0x13943cf8c0d0c26 0x184e06e8429105a)) (q (w 0x1e323bfc5531a65 0x7dc2c389671b22 0x187c305877f0a5e 0x1e7e17182eb05ca) (w 0x25d441b88d71a49 0xcec38a871711d6 0x21f2405c42919da 0x202c3cf884701be))) (q (q (w 0x22fc54f8487091e 0x7c2148ced10ea 0x20b440888cb045a 0x17c43898613116a) (w 0x37e00f856101ba 0x12b420a806f07ad 0x37a309c54506c6 0x374206fc01f0262)) (q (w 0x37c389c8ab133e 0xcea06fc0dd11a6 0xffc3cfc1331286 0x184c30f87d705c6) (w 0x131c6e48b670a8a 0x54c13e480b8be2 0x20b405e80de90fb 0x20a446540df81ba)))) (q (q (q (w 0x3b40684829803e 0x5a40f6811b022e 0x211c29188b995a6 0xcbc21f82c701b6) (w 0x4ec25282e309ca 0x7c06f88291156 0x3742b0882d1022 0x148c18b88b89177)) (q (w 0xd34423812b094a 0xcbc21f82c701b6 0x20a445588cb045a 0x20b4408801f01be) (w 0x22ec06e84e50ac2 0x20a66038a2a869b 0x1cfc68a80531a51 0x35406c87410d96))) (q (q (w 0x10a416380db108e 0x7c1168875065e 0x22d44088517105a 0x158406e88cb069a) (w 0x14bc3c840df81be 0x16f42e284e11382 0x2f406f434d8b6e 0x9e206fc0dd105a)) (q (w 0x120c21e42798bb6 0x2b5c13f4483815a 0x1c5438b890b12ea 0x120c1704561866a) (w 0x9fa170c26f13f2 0x1e4612f8321128a 0x58245cc4bb18a1 0x193450c416184d2))))))) (q (q (q (q (q (q (w 0x231e2ed8b5a9177 0x2c2a400c3511001 0x17645cc48cf898a 0xed61a783b491f3) (w 0x371248dc34f1a2d 0x51c6d1491d954a 0x25161598d669287 0xdea4afc63d179d)) (q (w 0xabc337437b869e 0x258e28f8d188cdf 0x1dfa0dcc34f0371 0x10bc67645218a42) (w 0x263e2e08d3a8eff 0x37624cfc1391ac5 0x200462949b58b82 0x278e18a896893a7))) (q (q (w 0x2d5201dc03b1235 0x27c4305491b8c96 0x270e21489c28c17 0x37250cc5cd17dd) (w 0xee46b54a6b8c6e 0x17c42e5831319e6 0x1ed43f843138c76 0x8b443783b904ca)) (q (w 0x7c0988313108a 0x210431d85cb106a 0x2bac61980db17fa 0xed2189c0dd14d6) (w 0x30451784d507b6 0x1ef435b89bd127e 0x10c21edc7bf0f72 0x193c4228353149e)))) (q (q (q (w 0xf6c5ba8a9f1722 0x20f409880d901aa 0x10a422a84f508da 0x25921a9c623003e) (w 0xf6e18a864f1aa6 0x1e3402988eb1385 0x78c0ef858715c2 0x122418e832305ee)) (q (w 0x2a7c573833b091e 0x145c116855104ca 0x10a42ff83db108a 0x7c41a813101b2) (w 0xd4c41f82771082 0x14e461a8a7a84cb 0x9961328bfc86a7 0x9921edc3631299))) (q (q (w 0x8340ea426581b6 0x101c65285a50b36 0x29ac13244318b7a 0x30ca132c0dd0626) (w 0x37413283138c6e 0x29a41dc8bf084cb 0x205c42585f10c76 0x2ee21dcc429056e)) (q (w 0xa4e00f84290526 0x18ec418884b115e 0x24ca1dcc3b919d2 0xee43dac6510996) (w 0x2a3a1dcc0db04ca 0x27c430e86210bea 0x101c2b685a290df 0x32fc2f98d589267))))) (q (q (q (q (w 0x21bc11d89331202 0x121c19988450c9e 0x7c42084291772 0xadc40b8bfd0477) (w 0x8ee149823a8667 0x16f42fa8aa703a9 0x37b441e42938c16 0x9bc151423b8476)) (q (w 0x6f4122823903aa 0xa4c0e58a88929b 0x4c454f84871387 0x10a411d8823102e) (w 0x99400f83330f6a 0x32d211dc0db0772 0xcb463a81630c2a 0xaf417382bd198e))) (q (q (w 0x8ee132823b05cf 0x2aa132c3810741 0x15d43ca40ab81e2 0x3c430f860b0a8a) (w 0x318c093812901fa 0x8ec533432d8be2 0xccc32a84168667 0xd5a1dcc23b01be)) (q (w 0x1e8c1c3827904e2 0x36c4238c8912ba 0x1c4c1dc823b01be 0x105e11d83330996) (w 0x18562da85c10555 0x32da3d1c4b11b8d 0x1e8c09381230112 0x60430a89c10a8a)))) (q (q (q (w 0xb8c252813b0526 0x16ac3ac827e8f6b 0x30943db8a0512a2 0x10a406a80d90f6a) (w 0x211c45f84cb10ea 0x8ec00f85ff01b6 0x1c4c11d88cb11a6 0xccc2658417116a)) (q (w 0x8ec1dc882d01be 0x105e2de861e8773 0x372440586131b95 0x195448783b88e27) (w 0x15441da47598666 0x17d417043b58aae 0x9e465289cf03aa 0x34523dac26909ca))) (q (q (w 0xcec06081e30d52 0x8b438f86b710e2 0x2b82354c5170aa2 0x111468a8023003a) (w 0x8b428b86a90e92 0x115406a87b5116a 0x21d445f8429087e 0x234c00f87591196)) (q (w 0x17fc337881101b2 0x1aa611d83b9108e 0x3294405cac11b49 0x22d42a88517069a) (w 0x184c3d183150f6a 0x4ac09687d7069b 0x19bc40886a9045a 0x7c21f85ff08aa)))))) (q (q (q (q (q (w 0xccc42388d30772 0x36c11d87591196 0x19be28b81a28667 0x2caa354cc211155) (w 0xee419986a90476 0x3c4091423b8476 0xee64ba8b768667 0xee2354c1550501)) (q (w 0xee638a87171216 0x35623acc829066d 0x1041d0482981b6 0x14e45bf843090e3) (w 0x2e3c554882914f6 0x2112218c64f062a 0x212c42087fd02fe 0x30fc21880db106a))) (q (q (w 0x37611d80dd14d6 0x8641118d3d05ed 0x10c60988d2f066e 0x19f40b78b590341) (w 0x20a607280d90556 0x68424384fb1251 0x19f42da8b590c3e 0x4c407280d91052)) (q (w 0x19f45ac81a889f7 0x22d407280d909f6 0x10a421f84550f6a 0xc7436980b50176) (w 0x10c4190884704d2 0x17fc584871d0f7a 0x232c29c80bd105a 0x21d411d801f02fe)))) (q (q (q (w 0xc5459a8151117e 0x8ec05880bd105a 0x234c00f832f1022 0x356206ec0dd1156) (w 0x1f7c55485cb19d6 0x37c31b863b0be2 0xcb20bfc0dd01b6 0x1c4c48e86390426)) (q (w 0x1fbc46583150be2 0x59c6e8801f0bae 0x8ec0588315166a 0x37406f801f065e) (w 0x372431a40dd82fe 0xffc37f87e682ff 0x15bc5e0432d8266 0x18dc283443189ca))) (q (q (w 0x37606e88ab01be 0x137a27dc13b09bd 0x11b406e440d881a 0x15662ac8ae68a0f) (w 0x1e5409d87a3181d 0xc5455486210a8a 0x2f425286c7105a 0x1b1e28380dd0476)) (q (w 0x185403a85451381 0x4ec18a818b069a 0x3bc43b81d51ba2 0x4ec08a811b01da) (w 0xc54252822d08aa 0xc5459a816702d6 0x234c11d80b1087e 0x204432c885f0c7e))))) (q (q (q (q (w 0x37436386551196 0x23fa06ec0df0a0e 0x2e345d940df918a 0x2ae21a6c3210aba) (w 0x3746638507817a 0x75c54d463f8476 0x3641918a8914c6 0x229c41285ef17a6)) (q (w 0x2c2415b87bd1b72 0x193c4188d7d0a0e 0x206c413863f0c76 0x8ec05d80bd016a) (w 0x8ec6bc80dd003e 0x7e06e82e708da 0x31d41b5805d06a9 0x20b2173cbd70f3a))) (q (q (w 0x141e00f823b017a 0x7c06e82af1ba1 0x8ec05882e70a0e 0x1b8200fc50701ba) (w 0x18aa06ec229043e 0x16dc52c423b8642 0xdcc69b851085cf 0x141e2ed88eb08ae)) (q (w 0x75231fc4f908ad 0x248a32cc9cf161e 0x62463c85c504de 0x70c1728cf88d8f) (w 0xd861b087948da7 0x1bfe30d854113fd 0x1e1a389c0550fad 0x14944728625168a)))) (q (q (q (w 0x16a43b487bf19a6 0x21fc4eb478786a2 0xee61dc8d2e8f3b 0x22c46bb898307bd) (w 0x3541dc867d0646 0xee6029804f0262 0x20a645885590dbd 0x22c441482e50ac1)) (q (w 0x14c1dc81530cfa 0x4c406a822d009e 0xb9417588288773 0x326c23984568ac3) (w 0x1582239c72b0dc6 0x36423945618b42 0x1c541da896c88e7 0xed60988d2f15ce))) (q (q (w 0x220a395c8b1066d 0x2396446882988da 0x139432785391825 0x31c425f8b8491ff) (w 0x27a400f84310c76 0x332c421490f89ca 0x25d4485876907be 0xc8c35786ad0d6e)) (q (w 0xee457380e9063a 0x8b448788910773 0x20e443288871116 0x4c400f88ff08d6) (w 0xee2421cbf50a9e 0x23921dcc22d0262 0x210e00f884308d6 0x243e4fc84330f29))))))))) (q (q (q (q (q (q (q (q (w 0x142c0ea837f0bea 0x7bc4f485db029e 0x13941b384eb136e 0x303448781d492db) (w 0xee446985f10df6 0x14e4465896d0a9e 0xd9c4db84eb03de 0x21d445f84e513d2)) (q (w 0x243e423801f111a 0x243c4c1c4671155 0x210e421801f111a 0x7c4218a511021) (w 0x295a421c01f1222 0x20e44288653056a 0x27066da84d4921f 0x1a3c48589ab0501))) (q (q (w 0x2cfa4d5c7690eba 0x11ac48749ff80b6 0x2de252cc843003e 0x30dc2ce849d06da) (w 0x232c272853909d6 0x26ca24ec01f111a 0xfdc1d080970426 0xa401689ab09aa)) (q (w 0x26dc3fa854f02a2 0x1394416836712da 0x1f5c2cec13d11a6 0x7c446860f149e) (w 0x12742bf85db1022 0x12ac1878a96893b 0x223424e812b025e 0x1674446449d803e)))) (q (q (q (w 0x293c3eb8641003e 0x127432b88cb1022 0x2964421885f108e 0x1fd40178aec893b) (w 0x13942558367136e 0x1274095830f0b3b 0x210c42f801f111a 0x8f4427449d94b2)) (q (w 0x119c446460f8692 0x213e455801f1087 0x187a24eca59093a 0x25b629189f10a82) (w 0x115a0a6c14d09a9 0x27fa1a8c34f06a2 0xce24d5c191070e 0x22c42d0c3370b42))) (q (q (w 0x1ac065811a93ff 0x299e041812694b3 0x13944db4a69896e 0x15141b684f094d7) (w 0x7c6fa888c94db 0x18740c48614951f 0x18e455b8ddc952f 0x152c2a0866b1b92)) (q (w 0x29b44da866a9553 0x54455481d50a72 0x171c137861f0502 0xaac30a825d0b8a) (w 0x29b654b81890bb6 0x29b23c3c42f0f0d 0x127454784ab08d6 0x9fc12e82aa94db))))) (q (q (q (q (w 0x29b417181890bb6 0x4dc0a44a6d893a 0x9bc67b81f103aa 0xcec04687d70556) (w 0x121c1fb8a9705c6 0x3a426984d50096 0x176c663885f0262 0x1e1c283408d8312)) (q (w 0x13d4469866b0afe 0x21da0a4c85f0312 0x1f5c4d589231926 0x1714137827107fe) (w 0x5242718c6b1196 0x217c098818909aa 0x24fc38b808d08d6 0x1bcc4ba868f0d6a))) (q (q (w 0x12745478a6d0dd6 0x23423588aa811b 0x7c488849d151e 0x5262558c76811b) (w 0x234423801f1489 0x210c3288cc6811b 0x11a441c44e3803e 0x7c04684e3108e)) (q (w 0x624662408d893a 0x138e3298a5688d3 0x11a44238651857e 0x22c2046c49d011a) (w 0x23f4155449d8452 0x141c2d486250a9e 0xcea283c90b0bb6 0x35da3c3c337093a)))) (q (q (q (w 0x1e1e4ff87870382 0x62428348438cfa 0x248e130827e91fb 0xcea07ac0c501e9) (w 0x766175828503b2 0x295a046c0db0119 0x361c09249ab857e 0xbac114879093ff)) (q (w 0x29b60328ce28f23 0x1e6a364c4ab0d91 0x1e6e2de85bf17c6 0xd52396c5c10e59) (w 0xdc41b680110026 0x1d443de8950951f 0x1e1c1fc86e308e6 0x1d742698cd309aa))) (q (q (w 0x232c47e81310e2a 0x211c45f887510be 0x526427814909ea 0x148a239c36906a9) (w 0x1cb6396861d062e 0x1cb40c6898f0d91 0x36dc3c346c98956 0x1cb605980b90e2a)) (q (w 0x52416386c9108d 0x210a0a4c01f111a 0x2cc05c80d901c6 0x188c233866a8d93) (w 0x210e00f888d0292 0x52442186551155 0x27c42c7861e9087 0x170c6d7850d109f)))))) (q (q (q (q (q (w 0x213c28748fd8b7e 0x114c3cd83931702 0x176c0c484ab11fa 0x132c33580b1108e) (w 0x143e00f888d0c46 0x16fc57e836108a5 0xc5c4b68c0b0b7a 0x176c29181cb0a82)) (q (w 0x132c33580b10956 0xb1c44688470c46 0x7c0a488430a1e 0x4e42ce4149811a) (w 0xc3c234801f111a 0x5264168149108e 0x12ac2f9843313c9 0x52606d814886c3))) (q (q (w 0x37d441c446988d6 0x143e0a4801f08d2 0x20a22a0cd350351 0x54c0d0459d803e) (w 0xed438c88b113a2 0x36407286c90cfa 0x4c4396850702de 0x2cc05c822d0b3a)) (q (w 0x200c44388651072 0x23921dac01f1116 0x27c437f459d803e 0x141c5ba818d053e) (w 0x5243278a191216 0x159c1718a548a0f 0xfdc243886f157a 0x1c543ae84d509a6)))) (q (q (q (w 0x193c2ce81310a0e 0x11a441c890f076a 0x2340a485cd003e 0x31c20a4c0db0a1e) (w 0x7c48843b58d4a 0xc745ac41498292 0x4a234c33b066e 0x257c4bb4507932a)) (q (w 0x16760a488d28a1f 0x171c0c8847308a5 0x12ac37789350542 0x308c2e38c6a88a7) (w 0xb1c22944738312 0x2345f980b108e6 0x152c0ea408d8b3a 0x2346e8445394be))) (q (q (w 0x1502046c01f111a 0x232239c71f0daa 0x131c3e9454188d6 0x1fc41da454b8ade) (w 0x17c4367854b13e2 0x7c2a088910c76 0x3622046c08d0292 0x5c44f64149826e)) (q (w 0x1ec04b43b5864e 0x6a44d882848a83 0x167603281bc8a97 0x300a352caaf01d1) (w 0x15c45fa46c98956 0x361462b81d48d9f 0x14e42de85f5154e 0x63c1c585148dff))))) (q (q (q (q (w 0x16f461a418f8ae6 0x24043f68965190e 0x15e4689438b8a72 0x1cb62b587468a2b) (w 0x33f23a3c2190671 0xc8c3a3436986d2 0x1e6e0c88c788e8f 0x282a3e9c1771191)) (q (w 0x1fb619d83370452 0x27ba24cccdb0931 0x14c322484384de 0x21be029897c909f) (w 0x53648588eb0299 0xdee22b803d06f5 0x1a02472c5511995 0x338a059c0b90166))) (q (q (w 0xd9c1d048fd8812 0xb9c0d682aa921f 0xa024a8c5c50b6e 0x25b612e85c71a42) (w 0x1b4a4bbc13f09bd 0x8bc66746d384c2 0x2656127829a931f 0x30224d8c1910555)) (q (w 0x195c42f49e5819a 0x19ec3724a558c9e 0xfac2bc46e58466 0x142c1f081d4952f) (w 0x16f42fb85f9118e 0x192c2b18af1075e 0xf862328896875f 0x159457a4aa7917e)))) (q (q (q (w 0x2abe15a82a49553 0x5d24ddc9bb0885 0x14bc5e1417582e2 0x16d42dd8a5e956f) (w 0xbe617c8b94957b 0x1622560c5b71395 0x98c6124ad79bae 0x11c1554aeb8b62)) (q (w 0x207c00f882095db 0x2d7400f8c7095e3 0x2c2e2ab862a95eb 0x2ec074801d088d) (w 0x1d7c49b87690d6e 0x2c761b384f2961f 0xe262b7838918f5 0x2cae0ed8b2d1535))) (q (q (w 0x2cfe210824d013d 0x188430f85f10cd5 0x17d417e80f69683 0x17641bf8aa881ef) (w 0x21f6178887c85fb 0x110c01c801d1001 0x1b5a5a2c0e9088e 0x20e236bc21d043e)) (q (w 0x14da5aac83b003e 0x1c5229bc6e10f06 0x72c2914b5b96de 0x2dd6176833496df) (w 0x27325bbc12d0f51 0x2adc279402b8056 0xa1413f81510b56 0x14e45f04ab785da))))))) (q (q (q (q (q (q (w 0x2dfe2f88cc096f3 0x17541f683f31955 0x19742f14b81824e 0x2e261928b50970b) (w 0x14025c6c32712c5 0x1cd201fc503007e 0x8b4570450188d6 0x4b419d4b8f8262)) (q (w 0x4b46504b918462 0x2ee623288769733 0x2f3e05a80bb0cf9 0x144428582110af5) (w 0x1f4e28b87d297a7 0x1bf43808775138d 0xd6c2bf89ca938f 0x1b40884bd786aa))) (q (q (w 0x2f7e235887697b7 0x2ee45ef8af517ad 0xede1d883ab076e 0x2eda5a6c4871699) (w 0x17345d34bb784d2 0xabc0c381b497af 0xabe20a83a0836b 0xf340b680290741)) (q (w 0x2f864e584eb03de 0xeda5f1c5571751 0x4c5d08bf7801a 0x1502208c4111922) (w 0x16c44fd4c0380b6 0xa0e53082830b56 0x35ca099c1330f51 0xa423d4c97511e2)))) (q (q (q (w 0x234a306c5c10c1a 0x7bc3ee49fb88d6 0x22423eec1cb03ca 0x1ea43af49fb93f6) (w 0x174415a8b8494c3 0x301e29d84ea980b 0x19ba607c23d142d 0x9bc0ea466f845a)) (q (w 0x127c0064c21854a 0x3540034c238952 0x7ec6db86de800f 0x46a61ac33b066e) (w 0x116216cc11305b2 0x34ba22cc4e519de 0x230430242198432 0x230649b84290882))) (q (q (w 0x131c16883bd0c09 0x23042f28633097e 0x2cac19c83231062 0x110409887690e3e) (w 0x110c5e78b59016a 0x209c40d89370852 0x2e4c24888f1165a 0x177c232882101b2)) (q (w 0xcbc0cc82c70bc2 0x1102168c1310182 0x10a422180b50c0a 0x20aa2efc9370922) (w 0x144c54d83390d2e 0x20c4177871f0f26 0x179c47987690ec6 0x1fdc64e83c709ae))))) (q (q (q (q (w 0x2d6453182d10bbe 0x110c2208bcf016a 0x2084237842901b2 0x132c21f88271036) (w 0x2cb449b81310182 0x32168c49111e2 0x2b9a1becb5306fa 0x18c22c1cc490b06)) (q (w 0x119457845df942a 0x65a34bc82f087e 0x1a5c48847f78012 0x230620d8bac8d2f) (w 0x1dce38087731539 0x13b427783d10055 0x242c453402b82ca 0x229e34b85e70eba))) (q (q (w 0x22224d1c4911345 0x29a444c82d0c8e 0xd2250ac5cb14fa 0x120c16f4a7d942e) (w 0x2cae2b58a7c953b 0x20b441087111111 0x246e262891a9113 0x222641684651111)) (q (w 0x2ca2550caa111ed 0x1ee2594c325064e 0x1dce31387bf0ee6 0x4e451fc65d147d) (w 0x287a61fc82d16a7 0x30fa50fc60705c6 0x20b423288210e22 0x119406d88208e23)))) (q (q (q (w 0x20b456c8c3f905a 0x9bc18589ee95b3 0x205c2e882a50a46 0x229c29a87c3187e) (w 0x222441889110922 0x2b64388882b0d2e 0x2c2422147c3905a 0x32c43db87bd126e)) (q (w 0x208421487c3104a 0x20ac48884650922 0x20b434b88270e22 0x20b46df88891062) (w 0xd2c60783468e23 0x120e24187e48f87 0x2f923f2c4131799 0x177422d482b8a76))) (q (q (w 0x229e09c81229113 0x2ca231ccbbd0c71 0x14f45f24ad98642 0x2ef646b89669653) (w 0x250629a89411721 0x16fc30f858f0c39 0x28025a1c5c31686 0x17546754c0f8042)) (q (w 0x171c22d4c3f8c82 0x13941088510989f 0x15dc2bd85d90706 0xd9403883d68aef) (w 0x13042ea8b3c80e3 0x4dc40543658ad2 0x2c6602f8b189017 0x2cf621a80c51811)))))) (q (q (q (q (q (w 0x314602e8381121d 0x34f44b382ef0651 0x179c3148ba9040a 0x26a387c6e30e1e) (w 0x285c5484c5380f6 0x18ca548c23d10e6 0xc8419c4c558bee 0x31a64858ba898af)) (q (w 0x10546014c6f8dd6 0x4dc68d887298ef 0xaac045811e98f7 0x1812648c26f01de) (w 0x324e2228443078a 0x325e2ed83871a71 0x4a4dcc43b1371 0x13b41e8854d15fa))) (q (q (w 0xc041448c9b89de 0x13942ed82e115d2 0x10e421a85bf039a 0xa2c64d4c9d8876) (w 0x17d42fd868315d2 0x73464e85c905be 0xb7e13484e50bb6 0x13b40f880c30529)) (q (w 0x13940c681d502ce 0xaaa16fc2df04d2 0xb7e2ed82df04d2 0x59c27681f10529) (w 0x326e2728c968d07 0x1ffc16f879b0e71 0x1e6e2728269055a 0x142c0c887ff06ad)))) (q (q (q (w 0xb7c27285db0a1a 0x13b464b8b48993b 0x10f41d6854d1396 0x13942ed8a350b92) (w 0x158c3da82df04d2 0x325c1aa47b5993a 0x59c34184ef0062 0x1a0e16f826909ca)) (q (w 0x13ac2c782dd10ed 0xec41aa8bd3193f 0x13942ed8c9b06ae 0x1a0c3da8c9d05be) (w 0x9a413c84e50ffe 0x13bc1c883548f6b 0x6441ab816b0723 0xb7c272850d0a16))) (q (q (w 0x1d52286c5db0f6a 0xe440b58755876e 0x9a427289b10723 0x326e2ed87b505be) (w 0x325c3ff8367193d 0x13943da850d1936 0xe3469c450d85be 0x15942a6438d8bb6)) (q (w 0xa54276800d0602 0xd540188b4906de 0x5ac5dc430189ca 0x7544d3830109de) (w 0x1444285818d0d06 0xe3416f82690bb6 0x14341c184e50a1a 0x3c4258812085bf))))) (q (q (q (q (w 0x17f41d9857a8243 0xd56253861e8603 0x226a1c6c5db1361 0x3252286c8051a1e) (w 0x3243aa468382ce 0x7c40247b58186 0x2a3c27549a79006 0x223400f889c9363)) (q (w 0x26c46188c40992b 0x17f24d8c4e5151e 0xb1a547c9b303a2 0x30c615582a104d2) (w 0x1322594c3671651 0xeda64dc3a9075a 0xa5c0b5829104da 0x25de2118976993b))) (q (q (w 0x327e47082051751 0x4924bcc9790889 0x192c60f4ca181de 0x116627a8458994f) (w 0x2aba534c13f14d1 0x195c1844aaf8ba2 0xebe2eb83ae8613 0x14da5c0c4c71701)) (q (w 0x50c54845378a3e 0x52e1e0814a9523 0x71e66f81c70dad 0x20ba36bc5250e1d) (w 0x25743aa470f817a 0xb4c6074cab84e2 0x20aa169c4410886 0x12c427d482b86c6)))) (q (q (q (w 0x18fc5d444fb8936 0x29b61298a6c8c7f 0x2bda607c2ef1775 0x38c4954af78bae) (w 0x35c6d04cb58aa2 0x150c1eb4cb781d2 0xc5408d454380e6 0xdac2774cc1894a)) (q (w 0x1764272893c998b 0x14e457c8a7a927b 0x1bc63b4ccf8cae 0x335e036811698ef) (w 0x16125cfc423173d 0x334427745378a6e 0x9fa1b8c16506e2 0x10f22c2c25f1576))) (q (q (w 0x31644e5800b075a 0x3c42424abb8b86 0x61c02e890c890b 0x9c4137802b0e72) (w 0x2e1415b8aaf0b8a 0x144a486c5d1056e 0x1da40a64cdb856e 0x324a66fc6ad0d6e)) (q (w 0x53439f8445003a 0xec2224ce38852 0x1d7449b88eb145e 0x338e2148ce30ebe) (w 0x3422674c46d11a1 0x255422280d90182 0x10a438b8719126e 0x21fc49b86b099db)))))))) (q (q (q (q (q (q (w 0x30406a86451926 0x1ac63bf842901b2 0xd745f285491395 0x1ac43578937088a) (w 0x264417182e103aa 0x115454f848f19da 0x4c42728429087e 0x2b7416f86b18e1e)) (q (w 0x21e446187eb10c2 0x158c46685711026 0x33a445688d117ea 0x15241b18be48fd7) (w 0x10c451a85f71ab6 0x230c35882c099df 0xcbc466881310f2 0x158c48e8ce9115a))) (q (q (w 0x15242e5862d0bc6 0x12fc6ad836317ca 0x2fd42b88cef0fd6 0x23442188ce9115a) (w 0x1fac31685e30e46 0x2fd42b88cef0b96 0x18b64688ce9115a 0x11fc60f878b1ab5)) (q (w 0x172c31a86310b7a 0x79448e447f91a2 0x12fc6ad8ddf0fca 0x18cc2de8bdc8d63) (w 0x23442e586b115f6 0x11fe23f85690ad6 0x16f42b4c53d1825 0x1ac62e5863315ee)))) (q (q (q (w 0x17140b687f718d5 0x304c2cd81e5041a 0x14ec6ef84130fca 0x307c35884bf1ab6) (w 0x2acc23f80db1092 0x18b445b8517119a 0x11fe40988d10c46 0x1d3406081b9145d)) (q (w 0x337c06041b98d5e 0xf7c64982e512ce 0x6e44ba8937184a 0x123c06c8ced0e8e) (w 0x4c454f877f01aa 0x20bc38781b98852 0x33a445688791186 0x30144308ad10d63))) (q (q (w 0x23544098517119a 0x1c8e46885d108fe 0x11143228b690e91 0x14643be870f0262) (w 0x33a4456842910f2 0x305a28cc8b705be 0x14641ae8605002e 0x2a7c06a848f01b2)) (q (w 0x20bc38781310772 0x2fd427282df0a9e 0x234421488791186 0x212439188b71026) (w 0x33a4456847f11aa 0x337c67180e88773 0x33a445680d901aa 0x19145b4875288ff))))) (q (q (q (q (w 0x123c23f83a706f6 0x230c0988a9f0efe 0x33a4456842910f2 0x1fae5c288cc8a33) (w 0x2623fbcaaf11a1 0x319c0ea83cd0426 0x1840b48be51396 0x1ce4439836b198a)) (q (w 0x325c3fb827104de 0x293c3ec8bf509ca 0x1c3c67488ad0afe 0x218439188b70f36) (w 0x234440988490772 0xee443082b50fd6 0x36c46888490ba2 0xee631688d48133))) (q (q (w 0x18e2157c363055d 0x96a316c5f701e2 0xd1c0f385df140e 0x24842f145df8696) (w 0x234443082b50ba2 0x2aba31cc0db1092 0x234434b872384d2 0x1bac46488b68f37)) (q (w 0xb8c185827f0a46 0x974137816f13de 0xad404c8aaf0542 0x2f452787d911a2) (w 0x21243cd8ce9115a 0x218440988cd01b6 0xad45c2863911aa 0x234406d88490ba2)))) (q (q (q (w 0x2b4434b463990c2 0x234406d88490ba2 0x190c2b18a148f37 0x104c5198bc48fb3) (w 0x12fc2e085f91ab6 0x18d660f86350c62 0x1fae2fb84bf0c65 0x34dc2848871032d)) (q (w 0x104c29d836309d6 0x18d42b587eb1ab6 0x17443218c1f0fb2 0x23540dc85188a13) (w 0x21e4461870f0a12 0x36c4248ce9115a 0x204c31c879b04ee 0x24d446a41b991a2))) (q (q (w 0x212434b82690562 0xb7435888128a13 0x18e419786230cd2 0x33a446880db1092) (w 0x1c3c28c46358372 0xcbc311866905ba 0x36c4248ce90372 0x18d4409863911a2)) (q (w 0x234406d85088a33 0x235c6af45098a32 0x24dc4758769088a 0x55435786ad0d6e) (w 0x1dfc2148b8f01d2 0x2c8c6f046358262 0x24dc475875f11ae 0x324a358c4290e7e)))))) (q (q (q (q (q (w 0x18d402986b101aa 0x1c3c098877f01b2 0x10a443c88c3116e 0x233467488ad0132) (w 0x18e428482770372 0x14641dc40999026 0xac39c40998132 0x24d44b782e704e2)) (q (w 0x212466382b70cd2 0x234404c8ce901b6 0x6e44868adc8373 0x14720dcc09911a2) (w 0x123c23f86e30ef6 0x336c46a877f153e 0x5409880db1092 0x22b421488791186))) (q (q (w 0x2640cc88d119d2 0x560dc857f017a 0x544308c050371 0x295a00acadd11a2) (w 0x23720dcc2bd0b2e 0x5434b85d1057a 0x5656e809911a2 0x24c43980f30221)) (q (w 0x3ce24f8c088133 0x9bc2fd843317fd 0x231c57e81d51ab6 0x20ac59484e50bb6) (w 0xd8c6ca84ea8773 0x142609881d288ff 0x1da43af86b705a1 0x142422083bf164e)))) (q (q (q (w 0x2bc400a84290262 0x14b2168c81f1042 0x1104168881b01b2 0x207c21484430176) (w 0x1da45c942d19042 0x540e982d0877f 0x2084098881f15e2 0xb4642780e883a7)) (q (w 0x74e21f849103a5 0x75228cc131164d 0xdcc5e9451d8316 0x132c6df452d88ae) (w 0x1c7449f814c8c6b 0x2f9c301414d8e2a 0x1ac629e8a3a8c73 0x119441085d11571))) (q (q (w 0x283427c8c8c8e1f 0x144c015876a89f3 0x34744b782e704e2 0x17fc06d8817056e) (w 0x28c09884f91062 0x1c4440c81d30ff6 0x244431a88230d2e 0xae41384651042)) (q (w 0x28e2328ab91041 0x11944108ae51221 0x206431a88230d2e 0xadc63244f98e22) (w 0x209427c83730146 0x74c3fd870f0056 0x18d441184651222 0x20b434b87111032))))) (q (q (q (w 0x28e03686908057 0x6dc62d81e90729 0x62464486c702be 0x75451a89f883a7) (w 0x133c1e18602872b 0x195c0ff44f98926 0x9542108ac883ff 0x1a460318cb88c6b)) (q (w 0x19346c087c30bbd 0xd1c17c834a8bbf 0x1436442f98cba 0xf161e28a7e800b) (w 0x2f7234bc5511381 0x174c62a46c789ca 0x4940808bac8d93 0x360a387c081026e))) (w 0x1d2a388ca171522 0x131c092474b893e 0x24dc2c08de48ed7 0x160624884431452))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(2,77380587498746593379098772),(3,26297235926888731872641028),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,138546787311701),(12,10920940892388331790341),(15,16979255381),(18,128450877253388956818538501),(19,846777897163235461),(21,1474612),(26,76171181955672715442585733),(29,342312608973602825),(31,886463599641382996314285588558),(34,102266125279367),(36,891808944829300871),(56,1062970472298815621),(69,113260906021007),(70,139103724535895),(76,477901681208546733089560338569),(81,8892267487368991350926),(82,186923151433747),(83,1121527164602957921),(85,619044376919488645341228990619),(87,14429888659),(89,1842008535035191302),(96,1261054627659644933),(110,15089945617330784911409),(111,7748766872050630666602952947908646),(121,120410819149972),(122,990909028627644563),(123,1139516821147631763),(131,7674638250120938897544),(134,66800826099900788803485832),(140,8117414171976418877580),(144,123709756153998),(153,11806353092076122742801),(164,1139531663681945745),(165,307041169708493863709477290050),(166,11843381705806361255968),(167,130857387352239),(172,93098061391701701283872772),(173,1315079681447600132),(174,38388006967742993730805780),(176,959367338091946117),(186,2150098843603716459575852614696964),(188,10920940922624901677063),(190,34156213174255431157678112),(191,1153061708984336588),(193,8892159402078049992839),(199,9076838540037728886919),(202,38387896287281850008354886),(206,10330397380201561718804),(217,6936791021115222950025),(218,55315034761450421757214855),(220,1135044010798653609),(227,18611342099260499994968268333807779889),(228,38085074311363111413989420),(231,11474370266987869290534),(233,1148544910922014889),(234,12483674284),(236,96725429056282854917668884),(237,114859759342597481028755488),(238,13577312605488242360365),(249,138554573168781),(254,945897415875457571913424764975),(255,9335137974922719477920),(256,1396146124410445839),(257,11363442076524398936069),(259,128452426897000134244352014),(261,4868293345967529398097962876371080),(268,11806353092076257009705),(277,292768063391170577),(282,277330607695589446404865884176),(285,1720444884026400823),(291,9076870067983295602854),(293,851279296895164548),(300,140754468700334),(306,936862535100989575),(307,262462330902642123870004674578),(316,127005875388591),(321,37782326446705681499455508),(329,1139531664286138537),(333,869298094524989585),(334,1396149973305188390),(336,12349530278),(340,2892057),(343,112713230590088),(358,1396149423549374502),(360,123622995624126564679286804),(361,7708157486396675288924312371314764),(364,623988277804270929959900577932),(366,140754199961781),(367,15503646901),(368,619039843447665090482226553015),(371,15235219639),(379,37480611392548597437677612),(380,9187564022332774588576),(382,132506655056079),(384,76776087835077566113726638),(385,1153060609002692777),(386,869295895300423853),(388,139104395731132),(390,139104932602040),(393,1121495824292569128),(405,38085074315869460290191404),(406,4169401060404111065105),(409,14899962016),(422,4685936901221664571439),(424,22951944259),(425,77380587633869977376202933),(426,9335178530960543686844),(427,109411205955716),(428,116008275722372),(429,124804368744580),(431,178125984538628),(432,139103120875733),(434,1148557009375387855),(436,990909030104211589),(440,990909027352477829),(444,1468220762757849094),(445,846783027168961058541601931340),(446,119861197504711),(452,1148544913740849359),(453,9445872513350387859624),(454,127005875388551),(455,1035945575865442438),(456,8855455086006506766470),(458,77077544414123640489361580),(467,15053020595190753755202),(469,112709740839044),(471,1148550411634352311),(472,113809252466820),(474,11437553313092724973609),(475,80273342496881),(476,9298244507667698999420),(477,106115154387079),(479,1945623765011046432),(482,1711436586065436741),(493,119860593467557),(494,886471457437845056170932953120),(495,11363487112520941248532),(496,16710983766),(506,1071978770998018193),(517,9335137992517053178016),(518,77379554490089513927573649),(519,8892262985418631422092),(520,1080987620258488526),(523,1139540463332327612),(536,140204444541135),(542,981902380739747986),(553,76473782530127974322553006),(556,136905171460222),(559,314474553079777614144354091056),(561,1387177408666705956),(564,1000352270494106844473351020576),(569,8782540869556344792471200375939080),(570,15385147558010829815834),(575,124258572877960),(576,9371954913422083358862),(577,5152356035464600917849042652135579),(578,1126023616800710866),(587,572019282264522800),(588,307041169708493863709275947074),(590,122106193763037305243164721),(602,1153061708313141455),(616,1720444884832018511),(621,1860056473481912423),(625,1139547610426122424),(628,140754468642997),(636,14021110831815758454861),(637,140752589643984),(639,732894054785826105828500078600),(640,1121476580557750356),(642,108202919607636518030991401),(643,9224371956932157210771),(644,1535796198920331329),(646,6004187518583481351833409825325064),(647,9445881522748665733303),(649,140204444623032),(650,631424987086829393597561315502),(652,12987070831176964505665),(654,837770147548946567),(656,279808000370424893023302664236),(657,127005942538412),(658,25636626539),(659,33853944816841031409844268),(660,1720444884026400827),(661,841827035181132546336299728900),(662,6937213032346621642080456085790802),(666,1585329197751697425),(667,61147003104704681136526135748672733228),(672,7674566190327542120583),(673,8892321549808993599661),(677,257509664014224383754369138696),(678,1135039063399170220),(684,38387564029693198516740128),(688,1000293939306801604551871209504),(692,9445818457506381668520),(699,1144046262788219086),(700,1080995317645164718),(701,1144046262788145326),(702,1144045712428351662),(704,309521886228307428463625256980),(705,314470926191647330606214791200),(706,762648442573521548352986456084),(712,77380144862470411208065184),(715,9482761497897508184233),(718,828759099802173585),(720,1000352269977598010409617891360),(727,3579082728200118861844),(729,1927607717301207090),(743,2292174757820739162940200808988716),(751,631423777828900811304762532000),(757,1711436585125814331),(766,1144052860663316666),(770,342311506039324676),(773,1139548159443656878),(774,9482766002593493065876),(775,77380587498735597725679761),(776,1139547610426024105),(777,16980222097),(778,16845824166),(780,16710983776),(790,77078097879507244292989088),(791,1010265462141191375150966652960),(794,1085473623806976135),(795,16711606453),(796,14020565896260846583877),(799,945889557857643583224289091666),(802,224855966892036),(808,1139547610426122409),(812,9445872497403442348204),(823,89464680079549715785760804),(824,1751936540138848260),(825,1769950938648330244),(826,106115490054320),(827,7674638263316085088398),(828,15385147558008749203476),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,1017926228882399405),(834,1873533183275270176),(835,1711436585125765173),(836,1769972931565568044),(837,38388006873149807557795872),(838,3579082717203525926944),(839,3547445),(840,101166882300037),(842,3318025),(843,314470925970277394523451949088),(844,3318029),(847,3481873),(848,3547409),(849,10805051408),(850,2213847999418753777672),(851,3173137247941471289348),(852,11363433067675876753413),(853,3350807),(856,1153054009718055057),(858,3514649),(859,3547417),(860,3219739),(861,1274554979637575684),(863,117277168079804643483648004),(864,3252517),(866,1585320400450224145),(867,132506654777517),(868,1153061707843354843),(871,1148554809680715873),(872,117661971939383),(873,762591013874160361819242381318),(874,3547433),(875,7748194943147169216750660604108854),(876,14499618272979467206722),(877,9224480046622218576019),(878,14794766178158820032578),(879,1819512527466643500),(880,1842030525603495980),(881,14942340130748496445506),(882,277330607474187983474303238160),(884,15237560094622271291418),(886,115461003051155),(887,14295687315),(890,9482747976646218530880),(891,9187442420738211446838),(893,140203236188335),(895,9445872514449899380905),(896,3547447),(897,37480611406061045989883948),(898,140204712845505),(903,8892330557007174426769),(904,66498041373285356730941576),(905,136349105856521),(911,3547457),(912,3252551),(913,136902151168181),(914,3318085),(916,26643054691),(917,1000352270494106844473351045152),(918,77078356174462719247114385),(919,3318097),(920,1878068121400131634),(921,14610298737421724516418),(922,954843394345042004),(923,864771401797632064),(924,1134987379439861884),(926,1143994578694602878),(928,124828380101258145784725607),(929,131953610063959),(931,11806488200064071442464),(933,986405429000274068),(935,990898033511268492),(936,3514711),(938,131951194325124),(939,963850593599782998),(940,38385793128750224341467156),(941,819735405523927094),(944,14020088513050473570349),(946,1148553160883421371),(947,1008886589873487968),(949,1148531715171631246),(950,131403989049519),(951,3383655),(953,314473646274736963220564008998),(954,3481959),(960,4132561606656395673604),(962,32038895686787773938122796),(963,1000352270494138392211066626080),(964,51177427936563469212387987541813526534),(965,16175087821),(968,38387564029689350561570836),(969,3481969),(970,136354073264332),(972,1860053722890649650),(974,1062275868309898563590482837536),(975,3579028674007997480977),(976,139101174472878),(977,136354543165644),(978,34156139369260885760835601),(980,15385147558008749203492),(981,19647258416744840498020384),(985,3137877),(986,131953543258246),(992,4612122914324513988628),(993,1153027619828269201),(996,846777897163571333),(1001,15237582624166085320745),(1004,1148554810352263265),(1006,9445877012551230136485),(1007,140754468946125),(1008,9445872508950931800237),(1009,139104395829441),(1010,140753663271088),(1011,11806425167262682431505),(1012,140204444229813),(1013,140754603131099),(1014,1000352269977598010409483690016),(1015,140204713058485),(1016,1148557009912176828),(1017,4612194975767178092576),(1018,9335070422577039343748),(1020,136348636086288),(1023,15168086149),(1024,32039670540121858879045636),(1029,14899576977),(1030,517249969098023311461261407400700556984364),(1038,3394583752916426981384),(1044,136903425523796),(1045,16175128781),(1050,1491011),(1051,15384967400829514850324),(1057,7121289990349184721041),(1069,11806479210458210877493),(1075,4612100396326377136148),(1077,2150190453584585897409895756611588),(1079,1261037035473600517),(1081,106115355779217),(1083,136349240836228),(1085,218257487749124),(1086,11363757328498919055401),(1087,123314603042287727034376258),(1092,999917328870719671),(1100,1153061709319610556),(1107,14899749018),(1112,14905541226988472623148),(1113,7383671118877813380452132694917164),(1116,140202431144134),(1117,1148555360443572417),(1118,999912378182402192),(1120,8892253977669620867212),(1122,13208422760010325221414),(1123,1085494518957400239),(1124,15237582624166152822822),(1127,140204713058519),(1131,1540287703248683087),(1132,1139548160517644349),(1133,154487894016032),(1134,135252279746741),(1135,123709890871443),(1136,210015244755006),(1137,1116972981131706408),(1138,1720444884228038747),(1139,1387155418501259314),(1140,1387155418501275701),(1141,3383639),(1142,3383607),(1143,1391682112235380839),(1144,3416445),(1145,37782916796576829731733536),(1146,4612235516962065317968),(1147,4612235516962065317920),(1148,1040453574143295654),(1149,421971238626495623837783361260723659489286),(1150,932341890627543176),(1151,9335174030110903140520),(1152,1153060609606951132),(1153,123314344747336099095494722),(1154,124258572869796),(1155,1148557009912430812),(1156,12544348973408069525524),(1157,3383679),(1159,117111948624008),(1161,136902083248192),(1162,12885590080),(1163,1148557007965921468),(1164,38388006967750141697196080),(1165,1148553161084690625),(1166,140199880671404),(1167,1715907196182986784),(1169,1387141674538803220),(1170,13208337187768711503919),(1171,1148557009912299708),(1172,3579082729299630407712),(1173,4686022494356415152160),(1174,38387896287281850679427104),(1175,3121461),(1176,1153061709118619863),(1177,1153054009650970799),(1178,140200082071730),(1179,3416405),(1180,67706561076259851942240309),(1181,139104396001476),(1182,15503909030),(1183,3514721),(1184,4169401060404111048721),(1185,132506252222648),(1186,1153027619761234080),(1187,118209849516210),(1188,7084378484500895293504),(1189,3449173),(1190,74355727132370471042031752),(1191,1153061709319864508),(1192,124806852059301),(1193,3137857),(1194,3449113),(1195,1445689568937787430),(1196,38385793097219529056239648),(1197,1112492474403037332),(1198,15503532165),(1199,1148557009375174839),(1200,136905774579798),(1201,309519165997544756919495245870),(1202,1153060609002799292),(1203,262470492037476332793191841836),(1204,103366442524819),(1205,118210855846020),(1206,11364185258433106583588),(1207,101167352062087),(1208,1153060609606779061),(1209,137451571470517),(1210,3416373),(1211,9445818456959444811921),(1212,25692699239116721896062996),(1213,25692699239112873404039188),(1214,1261037034869424133),(1215,101167217918085),(1216,101167352111273),(1217,16644743264),(1218,3514709),(1219,140204713124024),(1220,1153058410314768553),(1221,4685909893919564873760),(1222,116010826260646),(1223,10920981455571303825425),(1224,11806425149670160670752),(1225,1139548160853287093),(1226,869298094524932241),(1227,869295894964846752),(1228,140202833617038),(1229,314474553079777614144353992736),(1230,1391681012522254396),(1231,869298094524932251),(1232,1445688469291941908),(1233,4612122915425703165972),(1234,123159664394295),(1235,1139528367697362984),(1236,2629913),(1237,1153058409308233897),(1238,9482747966750613733440),(1239,38388006873149807692054560),(1240,571994192466255513928947007620),(1241,1144046262788087982),(1242,9408956491259429937327),(1243,15168348324),(1244,9076816018189959184531),(1245,102770058275970783923052564),(1246,3449175),(1247,210562315862086),(1248,34156213156237183216386080),(1249,1139547609687842985),(1250,1711498158918287452),(1251,11474446833129404293158),(1252,163283987038240),(1253,1135039062660972740),(1254,76171182140342292813521032),(1255,139100905971886),(1256,3449129),(1257,56494725384528361937416607972364173316),(1258,139654687866976),(1259,235851754373152),(1260,4612235510914415558688),(1261,9298240001319292731525),(1262,1387141674270367780),(1263,563000536660975669),(1264,828762948898160788),(1265,139100570427539),(1266,120960574963893),(1267,16980336855),(1268,16980394189),(1269,139103389196452),(1270,1396149973036736550),(1271,869298094659272849),(1272,16980091054),(1273,122058341245070),(1274,132504305901737),(1275,4686022487209253781536),(1277,17046683732),(1278,13208364209916567248966),(1279,999894786331902094),(1280,3911115110478942609412),(1281,8892267488468502978696),(1282,1720444884832100455),(1284,8523413676736950698153),(1285,14905446628856175190060),(1286,38388006895679902000398401),(1287,11437553318590417379366),(1288,15168208933),(1289,136904701427878),(1291,12953559214),(1292,1139547611097522360),(1293,1711437685778513980),(1294,14899749006),(1295,940911810001544263169584611420),(1296,3579082717203660242976),(1297,136903559659604),(1298,193520556802113),(1299,140750441873553),(1300,37783433354950489835978772),(1301,19647332235247982129446932),(1302,1531274456680013877),(1304,314470321470415540720478142508),(1306,140204578291884),(1307,116560447070292),(1308,14020543417295574089788),(1310,105565330792512),(1311,1121528811319918752),(1312,1445724208050831420),(1313,37783433354935644281241632),(1314,136901412159542),(1315,108203546882508916916019270),(1316,139654687866964),(1317,140750441873584),(1318,1040432681274720431),(1319,508960086958440465),(1320,136900472635432),(1321,14020088513050473668653),(1322,141304224686144),(1323,140754200355000),(1324,8117526762517664243845),(1325,68310359903299754909147156),(1326,140750441906360),(1327,137451571470514),(1328,13023964316573926596644),(1329,1787965337157812228),(1330,9335043388884110278804),(1331,122059683528849),(1332,15101190289),(1333,15503892644),(1334,8892267506061293125777),(1335,414379000178720788),(1336,1153054003207970897),(1337,14899699872),(1338,9408875429213507043496),(1339,1085498366040080493),(1340,139652339056695),(1341,1153060609606951100),(1342,1153027619291512992),(1344,1441249191900200992),(1345,277331515939624790701357154348),(1346,3023129),(1347,1531305793096949828),(1348,136901479989417),(1349,15975348768584749072392),(1350,1022420481855627428),(1351,76776087835077566113988807),(1353,1387155418165714980),(1354,101167352160429),(1355,1080995317645107374),(1356,58035080926042198874169384),(1357,1783483730447679532),(1358,9076816015442857910427),(1359,3579082728200118468628),(1360,37782916796576830067048468),(1361,1022418282630906004),(1362,12685058222),(1363,876630),(1364,1108018014988132550),(1365,1711436584052219964),(1366,15385147560759206117436),(1367,136902151168178),(1368,279807093712985204193264795680),(1369,1157562001888608368),(1370,77380587498732848476881044),(1371,114859316940513427484745748),(1373,623994323245169878979963158696),(1374,16577429691),(1375,102770058244436240212721684),(1376,1135042911891194052),(1377,76775866424604137023193254),(1378,1387155418031472676),(1379,1153058410314866857),(1381,209463475404832),(1382,1139548159443697837),(1383,1265547233580154912),(1385,139103388934308),(1386,136902083264576),(1387,11843318662559812943920),(1388,38387305766268418042265644),(1389,14899478675),(1391,3481897),(1392,31433842382078812738453512),(1393,9445854485204156858464),(1395,4685968426419525910560),(1396,127005942538421),(1397,1032467684872914422983616004102),(1398,1107994922022486151),(1399,74961518311344329976971412),(1401,1117019159009239081),(1402,9335034403677772824780),(1403,9445881516150320717996),(1404,138004548583588),(1405,9445881518899099713708),(1406,1108018014988288207),(1407,869294794445602832),(1408,4686035998008135893024),(1409,135252883726517),(1410,1117010918041362486),(1411,1531277205727518788),(1412,15827783850135449673749),(1413,1720444884227842110),(1414,38386973855492675073212436),(1415,1589821251701178373),(1416,7674777876553801015436),(1417,136902083084343),(1418,136354408882380),(1419,981897982156210240),(1420,7674638261117061832837),(1421,14094708658021262041135),(1422,15839436964),(1423,936845490254913669),(1424,8043699247229109936261),(1425,12987016787981436035104),(1426,3137817),(1427,12987070831176964505632),(1429,77380661380312773841780896),(1430,1711436584052072507),(1431,20605184100368234123130393486312914948),(1432,1148555359906676951),(1433,1117007068609527953),(1434,74960485212607560323203220),(1435,140750441906352),(1436,9408924951217557602464),(1437,117110941868213),(1438,14765695123),(1439,8892109854234201129096),(1440,626472622134718654160500687036),(1441,76473450461721297935818940),(1442,6896712543703496560642099014533140),(1443,11806488233050628382752),(1444,108312969494662),(1445,115465402853036562720612384),(1446,959382182505652317),(1447,7121262964898364047376),(1448,1720444884026376251),(1449,136905372475576),(1450,1139528367697477686),(1451,139100838912178),(1452,14905446628855839596585),(1453,176480140083262),(1454,981902380337037398),(1455,1711471770773463132),(1456,1148553160883462366),(1457,74357461319984127709347987),(1458,1153060606586691772),(1459,139104865722574),(1461,1139540462862188716),(1462,9408947495606255362220),(1463,127005942538415),(1464,1085494516071628966),(1465,77380144848953566018568360),(1466,11806479192865823432752),(1467,1441187618913329169),(1468,139104396042404),(1469,136355616866513),(1470,7674638256168252850309),(1471,140204713058492),(1472,140202162643104),(1473,4686035998008135876640),(1475,140750441873469),(1476,1720444884026351671),(1477,37783433354935644885319712),(1478,21104030014093391368996621587340279863),(1479,279805884528767029303580983304),(1480,1441214007528095761),(1481,1585335794821406752),(1482,132504104681649),(1483,436893146467696648),(1484,1261043632543268881),(1485,9297978721614351212598),(1486,671089676161122312),(1487,72846082454832482526281868),(1488,1080983771162443888),(1489,959376134184804486),(1490,986391683225780364),(1491,74357461319984127709347974),(1492,210015244755054),(1493,7674638264415596716172),(1494,8892267488468502978700),(1495,9445881521099734130863),(1496,1144046262788169902),(1497,11437445232199360462895),(1498,32038969451244420835147780),(1499,9408965501757622247605),(1500,118207298977924),(1501,1441187618913361937),(1502,465523892308099012833568045482388725547052),(1503,13208945174268498165798),(1504,1148554810150936802),(1505,14020088513050138124341),(1507,1035950524204638342),(1508,1153061709319880887),(1509,136902083346496),(1510,1153054009718317232),(1511,1824004582758588422),(1512,96218006110353),(1513,76775866424604137023455430),(1514,279807698175895011507852148768),(1515,75264155684695099590377606),(1516,16577495204),(1517,6936754982421592703121),(1518,132506319233197),(1519,117107787350148),(1520,623994323687828678106798162085),(1521,1720444885033427023),(1522,15839584452),(1523,15503040581),(1524,15385624957713340080188),(1525,959367887847833733),(1526,1121523314097315975),(1527,1139547611433148600),(1528,140204713124062),(1529,140204712829121),(1530,136905171460193),(1531,8043708269820587851889),(1532,8117526774614909689990),(1533,1035925232349929606),(1534,136901412257846),(1536,1387141674270367764),(1537,936836693155217543),(1538,136905372475575),(1539,132506319429828),(1540,120960574963860),(1541,139104060399804),(1542,140203236540623),(1543,1441220604597739537),(1544,15973802199),(1545,9445818463007026872488),(1546,1153061708514468047),(1547,1017921280006226052),(1548,140204712886465),(1549,123708951093408),(1550,140754603065569),(1551,140754603090127),(1552,1107986675685245100),(1553,121510330744965),(1555,15680241429891399680048),(1556,36875853429412795251048468),(1557,1139547611432755381),(1558,628947897750357090497287733383),(1559,139104396001444),(1560,9150693051633669308582),(1561,100066833129512),(1562,435579043694478446618574909295448597610500),(1563,1062973768954421416),(1564,1387190604416909365),(1565,193521630584849),(1566,1153060607593439420),(1567,1148557007630491841),(1568,15503753380),(1569,1878034033519509524),(1570,1135039063399170237),(1571,1126036811544150194),(1572,4685968444012920029216),(1573,7674768869354546274440),(1574,8892253978219376681096),(1575,1108007568553853107),(1576,959381083732123783),(1577,7674638256168252833927),(1578,1153061708849987803),(1579,11806488200064608370720),(1580,950367285595668612),(1582,15975389310328519335968),(1583,118209782366374),(1584,140204713058524),(1585,1148555359906676919),(1587,98967322140813),(1588,227057674985582),(1589,140200014921894),(1590,100617462030484),(1591,169883070341230),(1592,981901280825409620),(1593,1144046262788145329),(1594,1139511872942579848),(1595,112710680453255),(1596,1040432681274720422),(1597,106114751537294),(1598,2576128490155799620174094440783916),(1599,4686036004055785635872),(1600,4686036004055785578528),(1601,887308094182588581),(1602,2576145827664243249198766473297964),(1603,9335174030110164943016),(1605,4686036005155297263648),(1606,4686036005155297206304),(1607,117110136324243),(1608,9076725928604957147280),(1610,139104865665236),(1611,127008761110663),(1612,131957436235919),(1613,1144037465621446861),(1614,6936804533561963102321),(1615,210015244754991),(1616,122058341351566),(1617,950360688592978068),(1618,139103388999853),(1619,140203907473601),(1620,4686022490505305563183),(1621,8855477587511835172998),(1622,68310360011387797246804053),(1623,101717107875892),(1624,1720444885033427047),(1625,9445818456959444689056),(1626,38387896287281850679525397),(1627,123622995615119366364069896),(1629,1148554810687496376),(1630,1148554810352263394),(1631,140754468700365),(1632,9335065910729732423820),(1633,140754200043703),(1634,15167946885),(1635,140754199961769),(1636,14020088513049064382509),(1637,210015244632155),(1638,1387155418501308469),(1639,9335137976572322480292),(1640,1022438075987951764),(1641,193520556679200),(1642,9482747966750479745108),(1643,8117414164280642846865),(1644,1139547611097129129),(1646,262463237744553761983627837444),(1648,25692072022796618007199776),(1650,1085498366040055973),(1651,15053475467550016503874),(1653,1153061709319946447),(1658,262470492037476332790507159556),(1661,1153051809688166560),(1663,124807187751066),(1664,391854953788383236),(1665,115461750888668854173556846),(1666,130857387352233),(1667,1108016365720846471),(1670,14093884498193834369086),(1672,1062973768954380456),(1673,1148555360645005505),(1679,13221642374),(1681,136900472733736),(1685,15089914069593136472110),(1686,563003285440045109),(1687,1441205211435089968),(1688,1711436585126027349),(1694,210015244230715),(1700,119688268305299409180672066),(1701,139104395755684),(1703,1261061224729313297),(1707,111225344855152482161532969),(1708,981897982156128310),(1710,508960088569397265),(1714,15680241429891399876656),(1718,819754093932625941),(1719,7231862348606625349765),(1720,14020088505352482988085),(1722,9408956502806651158732),(1723,14905446628856040955950),(1724,1008905279020638229),(1725,1878099459092267090),(1734,37480611406061045989883941),(1736,1860043276791988303),(1737,9445872513898734067886),(1739,37480611406062145702838309),(1742,111225344837137533896097839),(1743,139105066664108),(1744,1842018981268070406),(1746,122057469034656),(1748,9150409312211687325828),(1749,139105067212996),(1750,1153060609002799300),(1751,9076883578784056729766),(1753,1135039058835308677),(1757,136354543149262),(1758,1121476580557750368),(1760,1824030971037630470),(1761,1117016417277452433),(1764,140204377366732),(1766,136349106315297),(1767,74961075454363176883257360),(1768,16644489303),(1769,1148555360443424943),(1773,136353804877921),(1775,16174915748),(1776,32039855025576994484535300),(1777,77078245480486929828659360),(1778,228704928890960),(1779,136349844816004),(1780,2535563671855448907461402672087084),(1786,136904701305001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e23bfcca110e5 0xb7c015479b8312 0x1fee5238a048fef 0x223a40bc4651135) (w 0xbe240cc89f002a 0x36c44d42f98576 0x11ac445481b88ca 0x206e40d8844903f)) (q (w 0xbe6015872305f2 0x2112391c4bb18a9 0x161615f8585128a 0x1f543e182b50e85) (w 0x1a3c2c2880f1a9e 0x124422187490d6e 0x2f400f80150852 0x1194235889b1116))) (q (q (w 0x124422145859152 0x2abc42187d48e87 0x119444d89a3025e 0x2f4248886705c6) (w 0x22a42f0881f1036 0x11b42c28653119a 0x9441a5458585f2 0x1f023e1c65d057e)) (q (w 0x2cac42547c1817a 0x10842d1854f1752 0x1ff46a787c5169e 0x1cfc35b890b01b6) (w 0x168e05e89090e92 0x344a3eac2550691 0x13cc27785bd0b22 0x4bc02a881d06ba)))) (q (q (q (w 0x201432e87d50f9a 0x32a45da45918f86 0x179c52d84e5112a 0x5440aa85911142) (w 0x2a4c43e82e305d2 0x225c24880bd1802 0x164612f87c3100a 0x110c3e685a9143d)) (q (w 0x1ad44c287b11a9e 0x1bdc2c886f30d1e 0xcbc24885a3100a 0xad441a87c30cba) (w 0xc3c1844591817a 0x16462c888190613 0xad42c88a371101 0xbe42c2846b147e))) (q (q (w 0x158c22c42f988ca 0xbe46028bfc88b3 0x11944d245858b0a 0x4e417c858508da) (w 0x1616619880485f3 0x1d2435b8d4f15fd 0x164605e80db1212 0xba4102803d19b9)) (q (w 0x2dc05f89f705e2 0x24a42f38b83191a 0xf624884291346 0x81a05bc4b10909) (w 0x8042ae817b1636 0xf1c3c040bf864e 0x18403587108403 0x48c1f8811e840f))))) (q (q (q (q (w 0xab6156802a87e3 0xa82242c2f91195 0x2cec01545a38082 0x1e060f082848e23) (w 0x116a3e1c4871811 0x34b45fe47d586fa 0x11ac41c82bf1066 0xe4c5d348218056)) (q (w 0x7bc00784eb1047 0x1734017816d01a2 0x2d8c068482589ca 0x209462080310726) (w 0x11ac27285cd1042 0x11142848bfc8063 0xa2c4198c4106ba 0x2c421480310576))) (q (q (w 0x20ea018c46b1072 0xc601880d188ca 0xa2e32e86470af5 0x3104276836d0a99) (w 0x19da284c16d09ca 0x72c5d8857b07e6 0x2086116868c8cef 0x209e3178da105a1)) (q (w 0x2d52416c1370135 0x20c6235882f88ca 0x20ca421c9bf1751 0x2624563802b1a5a) (w 0x2ff441888490b9a 0x242c5d4884a909f 0x2424419873f0c8e 0x11946b6883b1a5a)))) (q (q (q (w 0x213c2cb88718056 0x153c41888491072 0x165e2728bfd014e 0x165a427cad70675) (w 0xcbc160459788d6 0xf4c08948798b2e 0x30dc6ac80ef03e6 0x1f141a487eb10e6)) (q (w 0xb8c3a486b71a9e 0x35b42c887c11212 0x21e4419846b1072 0x1ff427285cd1076) (w 0x1164218802b0b2e 0xc42f08bfd0c46 0xc623288311092 0x20cc2358d2d1071))) (q (q (w 0x21240188a570c8e 0xc60158bfd1062 0x20e22c8c4911489 0x29c2a7846b10e2) (w 0x2ff4418884909ca 0x34445b9867690e3 0x4bc29787c5186e 0x24ac30183f70256)) (q (w 0x1ef449f85e7099e 0x153c5d487b711e2 0x29c2cb85911096 0x21c45fe803109ca) (w 0x209a018c8311092 0x24dc01b86b70ebe 0xe4c2208bd70e92 0x133e214883506ba)))))) (q (q (q (q (q (w 0x133c5f2852f11ed 0x1ff442084e5108a 0x212441c84651076 0x2ff409885971062) (w 0x32f4646884a8cef 0x212441c81310cee 0x2ff4053854f1062 0x19de419846b09ca)) (q (w 0x11ac41c8b091211 0x2ea43db87bd126e 0x209e42087e91096 0x133c4e586831239) (w 0x165c3fe88410262 0x116442285711066 0x209c33b85e71096 0x153c01884651076))) (q (q (w 0x21245fe84e5014e 0x164423588391062 0xc65fe88311092 0x11a222cc2e51999) (w 0x2062234c7471aee 0xee61dc84cf88ca 0xadc66385951411 0x644150459189ca)) (q (w 0x13b415282711692 0x17342c785e109d6 0x304a2cac4e5014e 0x139405382df0b22) (w 0x347c4dc80128b2f 0x165c29e853b03aa 0x29c2b288c70b9a 0x16542728c9709ca)))) (q (q (q (w 0x2f0c63487a68acb 0x2f9429789fb0bce 0x29c65e854f0aca 0xb7c0158d2d09ca) (w 0x9bc2b481d48acb 0x164446385950aca 0xee416f84e5014e 0x10c44d880128773)) (q (w 0x173436d83010bee 0x14240e681cb09ca 0x10ec623450985be 0x2a240b6443b8bee) (w 0xd8c5f28c410a92 0xb7c218843b0026 0x1534688443b84e2 0x15a653084d28acb))) (q (q (w 0x15ec1f783f30251 0x139405380ad04f2 0x1592056c3b904e2 0x2a3c0e68bd30752) (w 0x173405685c90bfa 0x9c427280a705be 0x132c1dc8669198e 0xe4c4e540ad865e)) (q (w 0x2b41d983ad17a6 0x173464b87550876 0x222a056c3b909ca 0x22421d9c8cd1a5a) (w 0x4c46968a430bce 0x165e696802a8b2b 0x8b42ca86fb0729 0x5a429785971006))))) (q (q (q (q (w 0xecc55d881917ca 0x2574232836b198a 0x13941dc80ad08d6 0x1622056c2df0056) (w 0x8b41ff8b99150a 0xee409b87cc8773 0xcbc1cb820b017a 0x220405e83b90f9a)) (q (w 0xb8c17043978a9e 0xfdc0ea884f0bea 0xe5c28883a1031a 0x11944d3822d0262) (w 0x319c0b480290a5e 0x17341b58cc517ca 0x2b404680a70a9e 0xb8616f802b09ca))) (q (q (w 0x7944168a4f0f99 0x27cc0ea8ad318ce 0x15ec5d883ef07e6 0x269c44080bd04f2) (w 0xb7c015808d09ca 0x1d5421d846504e2 0x325c05680a705c2 0x369213ccdf509ca)) (q (w 0x9e440b42e18256 0xc405682df011a 0x336447f427988d6 0xc416f80ad04f2) (w 0x9e605e8908815b 0x2ea43db89371226 0x23fc430846510a6 0x32f460288630b22)))) (q (q (q (w 0x153c01882df0056 0xe5e05684e5014e 0xe521dcc4bf0665 0xd8c5f28abb0a92) (w 0x139435183b9162e 0x10ee37d843105be 0x218c21d82b703a5 0x242c3af8ba90a6a)) (q (w 0x124413c873f126e 0x234430846b10a2 0x29c2a782df0056 0x2b5422a885d09ca) (w 0x2b60568031072e 0x2aba0e9c2b516dd 0xdac1d8843b84e2 0x26cc1d48bed1396))) (q (q (w 0x139405381d30516 0x295c3238653072e 0x29e0568031056a 0x2f944e585490a45) (w 0x295c3298c0509ca 0x10ec3aa40ad856a 0x139464b80ad06d6 0x16ac62140ad980a)) (q (w 0x8b44c88a430e2e 0x16ac5e141d385da 0x13b413f852f0517 0x26140a8868f0f5e) (w 0x10a422289790e92 0x74a1cbc2ed017a 0x14bc0f78c9b05c2 0x35e45f28c411396))))))) (q (q (q (q (q (q (w 0x215423588830726 0x2b423688071152 0x142c0a782df0056 0x22b20a7c4e50b9a) (w 0x82c3e741d388da 0x290c095812d0732 0x159429781f3079a 0x13944d981cb1a22)) (q (w 0x22a4403822d0056 0x74c45785e710aa 0x220c22585c88417 0xd740e683970602) (w 0xa7c1d489cb0aca 0x82c2888bd3031a 0x11b442a866915c6 0x13942e684f5029e))) (q (q (w 0xb7c01580ad03a6 0x276c2848754829f 0xd741cb888306da 0x215416f802b09ca) (w 0x31020c6c1d3015a 0x13945f6818d17c2 0x11ac21e418d85be 0x5b41d683950016)) (q (w 0x2f9462089cb03de 0xe4c37d82df09ca 0x13940a78bc1031a 0x63625786c8829f) (w 0x29c232846d029d 0x11b4449414f8062 0x29c232814f0417 0xa7e046820a829f)))) (q (q (q (w 0x29c16f8465029e 0xb7c47f414f8062 0x1a3c6bc828485c3 0xbb42f38bc30f62) (w 0xac42a88af1106 0xdb64978bc28603 0x328400683ed1551 0xe5626e84d90936)) (q (w 0xc041ca813b05b1 0x544633802f03aa 0x305c603852f0a7a 0xb7c2e68be51882) (w 0x13944638cbd015a 0xb6623582e103a6 0xc062fd8479188d 0x139444183971125))) (q (q (w 0x2b4235846d10aa 0xb840e982d906ba 0x53c23282df0056 0x32aa053c0a70062) (w 0x34142c8879b192e 0x139401880a7056e 0x296407a83b68063 0x2b632389aa814f)) (q (w 0x179c64080e31451 0xdb413f40f58922 0x53e17685b10b52 0x177a0e9c28b04fd) (w 0x1a1c06e428b828e 0x1c5c3d8862f0676 0x1bcc4ba868f127e 0x18ba16cc2ed0262))))) (q (q (q (q (w 0x160463442df85a2 0x10a413c80bd0e7e 0x1ecc5d442e18bce 0x2f443188531212) (w 0x12b4638436d9a5a 0x29c407a43958942 0x2f4214836d0b5e 0x3d631184550922)) (q (w 0xe5e42d895311c1 0xeb62328a790061 0xfb613680c70529 0x34ba21dc58f09d9) (w 0x8c43cf443d96b2 0x11e63b0880c8897 0x12d2257c2eb1909 0x241462044b58ade))) (q (q (w 0x137627289e889b3 0x14265d0801117ed 0x14222c0c00d06b1 0x126e25188df0936) (w 0x3122284c0130a11 0x2c8c67a45898aae 0x164606d80308b1f 0xaa26cc4e509b1)) (q (w 0x164444941b98372 0x33722cac46508da 0x1d1c06980d70182 0x20d438f86b7168e) (w 0x17344c445978532 0x58c21d8bf48bbf 0xac4c4859509ca 0x442c0443b8b9a)))) (q (q (q (w 0x11ac23286d08b03 0x367a2fdc0310bef 0x2fd436383530ace 0x205c50c864f09ca) (w 0x17ec2ca802b003e 0xbbc2cb87be86a7 0xc842f3868b0c4e 0x32f42a78805075a)) (q (w 0x12442728bf50876 0xd4c26781310062 0x205c2ca85fb087e 0x2c4c2c88465112e) (w 0x6e21a9c03105f2 0x2e3431341b98bfe 0x20d43d787bd0c06 0x200221dc5e70532))) (q (q (w 0x255416980d70182 0x34bc38b871911e2 0xa6441a86e31416 0x309c3b142d38262) (w 0x159e59183fd0a62 0x242c4c28b890875 0x2894429443b8e7e 0x1d7c21d83ad0fd2)) (q (w 0xc41a9802b126e 0x11942ca8bf50a9e 0x159c169443b8b22 0xb4e098822d0fe6) (w 0x30b450980431439 0xc1c4b48755070e 0xb4c42982bb0fd2 0x11943ff88050876)))))) (q (q (q (q (q (w 0xd4c2bf802b0b9a 0x2fd42a784e50062 0x16441f085950372 0x10ee232880485a7) (w 0x274a2b3c0d70061 0x165e3a180b50176 0x1b7c179831f0431 0x34c33e42198e0e)) (q (w 0xa6441a82190bf7 0x7542b883ac8cef 0x153c01882c91712 0x19dc02980248d0f) (w 0x14d410c869900d2 0x8645e78151074a 0x13b41ae81670d0e 0x181c297853317ca))) (q (q (w 0x1d144c287af1a62 0x1d7c3db85670b2e 0xac14c88350e2e 0x2fd4272803106a6) (w 0x6e421d83e10b2a 0x17a421583a50b22 0x2f9c698402585a6 0x9449b88f1160e)) (q (w 0x208a012c59505a6 0x255a034c299006e 0x1b7c10c82f3063e 0x1c1c14c883502ea) (w 0x8661c98a1282eb 0x5d416481d50422 0x10b405d8069179e 0x59c22084470b62)))) (q (q (q (w 0x14cc5f284ed06ba 0xa6441a85cd0a5e 0x2fd427280310056 0x2fa449b843b07c2) (w 0x16541a985910372 0xf4c08c83b680d3 0x75401b816b03e6 0x31045f289cb0d06)) (q (w 0x2ec1ae85710c0a 0x11041d680b1016a 0x180c2d485e70e86 0x23c45f482e300d2) (w 0x17fc2bf802b126e 0x16545fa84e506a6 0xfe46f280250746 0x962ca8353004a))) (q (q (w 0x1a623584651101 0x164403484910049 0x153c57340258b2a 0x4c421d8bf5045a) (w 0x119461588530642 0x133c00f85cd0056 0x16541a98025087e 0x19463a41198062)) (q (w 0xc8419687cd0232 0xd4c2f0863b075a 0xac61588530062 0x10fc267801f0b9a) (w 0x5d62ca8465004a 0x754284826b0601 0x27a421885710cb2 0x13945fa83ad194a))))) (q (q (q (q (w 0x133c0ba85df0232 0x15fc2ca802b087e 0xc42fb802506a6 0xac15d84e28233) (w 0xc841168ae682eb 0x2fd4429854f0262 0xc406d843b08ca 0x18440ba859506a6)) (q (w 0x11ac26741758056 0x17c43678d928373 0x6e40ba83ad0c76 0x16540128119090e) (w 0x11dc28440258056 0x17c431d87f10c3a 0x15bc5f889f10233 0xeb42bf8bf50ae2))) (q (q (w 0x5d43ec881682eb 0xeb40128277011a 0x9413b829e82eb 0x5d60ba8465053f) (w 0x1944485823b10a5 0x2c54987f50dd6 0x744620827502a2 0x17345e9857b0726)) (q (w 0x188c03480310532 0x17cc623854f02ea 0x2fd41f78b5d08fa 0x13944f4808d053e) (w 0x8ee012827708ca 0x11dc11d864f1201 0x2341f78b5d0be6 0x13944f4829f17ea)))) (q (q (q (w 0x8ee012827708ca 0x2de45f281ad0431 0x9dc50c88ff0a72 0x84c0944219804a) (w 0x2d742f980ab0af6 0x11ac01882990b9a 0x2fd40ba8623011a 0x8ec27289e9053e)) (q (w 0x9413b84650432 0x283c50e88528157 0x4a2109c6eb11da 0x54456981d5153a) (w 0x284c0b78213158a 0x2ac1bf83f30ae6 0x17342728bf50476 0x5d4034846b04be))) (q (q (w 0x119414f808d0062 0x1422055c02504ee 0x28aa0bac4a1095a 0x34b4440421385ca) (w 0xd0c1f88c728433 0x1f0409c82e3133e 0xbe415f80ad0afe 0x20145fa8d2d10a6)) (q (w 0x942c888931102 0x6e4232846b08da 0x120c08840ad8156 0x4e452d8c67104a) (w 0xa642e683ad0bce 0x1244056819904ee 0x1f0417184e5017a 0x11b44498d2d10a6)))))))) (q (q (q (q (q (q (q (w 0xc401280ab0372 0x8ee232846b1102 0x26143d88639088d 0x54414086f30d1e) (w 0x1244018825f14b6 0x11ac44084e5017a 0x11942368893004a 0x159213ac0ab0372)) (q (w 0x50c26c84ed19f6 0x353c54987cd02a2 0x1d0c3a486b70d1e 0x8ec32382750b52) (w 0x139442982f90afe 0x224c4408d2d017a 0x11ac236803104ee 0x9405581b908ca))) (q (q (w 0xc406d80ad0332 0x353c1548534804b 0x2ae09c8ba48063 0x1482056c2bd0055) (w 0x6e62c3858d0782 0x28aa11dc5e71485 0x18fa13ac25f0642 0x57214fc8eb1216)) (q (w 0xaa62f38491196a 0x15441a685cf1891 0x5dc33742bd8642 0xb4e183802a8593) (w 0xaa179c57f05f1 0xb6c2fe42bb8576 0x11ac154880285b7 0x201c01288090876)))) (q (q (q (w 0xc06179880f08da 0x10ec235801f1005 0x1612180c3011026 0x1f021a9c455056a) (w 0xd4c3f4802b170e 0x11b4403801f1026 0x294418088150c8e 0xc1c4b943018876)) (q (w 0xd4e3238346860f 0x24aa1bfc70113d9 0x95462543a58b52 0x131456d43ad8286) (w 0x2d3401543c18272 0x10c64f2802a8857 0x299a21dc7c90055 0x31f436b4441898e))) (q (q (w 0x644123447d91c2 0x6462ed8387071a 0xaa123c54f14ed 0x7ec5de40cd819a) (w 0x216c19d85b104c2 0x1c7413f81d90916 0x1ad44ba867911d6 0x4c417686af0d5a)) (q (w 0xc041898a98871b 0x11ac40188130922 0xaa180c465100a 0x3e409343138c6e) (w 0x124c33c44838252 0x23ca267c6af071a 0xaa26cc3fd0a62 0xe34074426d84da))))) (q (q (q (q (w 0x122c4ec438d8262 0x190c60f44e38bd2 0xc46188802a8a43 0xaa147c28f0055) (w 0xa44015456591ba 0xac6158802a8523 0xaa14ac2950055 0x3240154297852e)) (q (w 0x30e061802a8193 0xaa063c0c70055 0xae401540cf819e 0x6ce0d9802a8573) (w 0xaa134c2690055 0x9ac0154287850e 0xbfe17f802a84d7 0xaa0b1c1630055))) (q (q (w 0x5ac015416782ce 0xb1e13b82c682d7 0xb02161c2770585 0x9dc0b642c184ee) (w 0xc6613b831882db 0xaa144c2890055 0xc54015428d851a 0x159e4b8802a862b)) (q (w 0xaa2b7caa50055 0x9c01542dd85ba 0x15c64e7802a804f 0xaa2b9ca8d0055) (w 0x2c1401545859546 0x2be057802a8b23 0xaa2cacb030055 0x2ad40154597966a)))) (q (q (q (w 0x173e54a802a8b9b 0xaa2efc97f0055 0x9dc64345fd8fde 0x18de647802a8c23) (w 0xaa31cc27718b1 0x2784015463f98da 0x19665fc802a8ca3 0x320a274c4e90055)) (q (w 0x2e8c015466f84ee 0x1a0e3f4802a8cef 0xaa0b0c1610055 0x9dc6bc46879326) (w 0x1b26574802a8d33 0xaa367c91d0055 0x256c01546d192d2 0x1b6e63a802a8daf))) (q (q (w 0xaa3a2c9e30055 0x9dc046479b8ffe 0x1e7e5db802a811b 0xaa125c2770495) (w 0x6d4015460d8c1a 0x9de13b8c66836b 0xaa1c8c3910055 0x1ed401547b397ba)) (q (w 0x1f2664e802a8f6b 0xaa3eccbeb0055 0x328c01547e99982 0xfb61f6802a8fdf) (w 0xaa1b4c3690055 0xc1401546c78d8e 0xae183802a860b 0xc1e00e801b157d)))))) (q (q (q (q (q (w 0x1fd644680251109 0x26611e8a170131 0xf5a0fec1fd08f1 0xa123fec06f06c6) (w 0x16a41e247ff82a6 0x110c223842d0c0a 0xaec47486f6878b 0x12a42844807865e)) (q (w 0x33442784809893e 0x20361da8bb489e3 0x18ca407c5ad0a05 0x17c46758a7b0232) (w 0x204e32988a112c2 0xaec19782030ded 0x29ea101c2bf100a 0xb3440648159b56))) (q (q (w 0x1dd44078442859b 0xb3437c86fd126e 0x204c44d85170aa2 0x77c1018151199e) (w 0x220440380bd1526 0x21a444b84870956 0xcbc37b81770576 0x9444a82bf100a)) (q (w 0x2e246c64203861e 0x1c043df827f0502 0x7dc2ff825f112e 0x205444d855104b2) (w 0x194c19786f70576 0x245c4508025112a 0x1e9444942cd861e 0x23ec3078c1b0f9a)))) (q (q (q (w 0xc9406980d70272 0x2284434889713da 0xc3c310852f122e 0x2f400288808c1f) (w 0x145c30782cd0162 0x9642a2889b16ba 0x188430e85f3102a 0x1bdc0bb82bb0406)) (q (w 0x225415f8805065e 0x161878653004a 0x80e15d80bd1445 0x140c2d6844500d1) (w 0x184444d85170aa2 0xd744028025112a 0x1bf43ba86f9126e 0x140e2238880859b))) (q (q (w 0x204c16684870956 0x1bdc0bb82bb061e 0x225415f8805065e 0x24dc101835d004a) (w 0xf4428442cd8df2 0x241c2f88dd30fd6 0x20321e8c8a112c2 0x68c0d2822500a6)) (q (w 0xa143788adf0b5b 0x1e841e8832511f6 0x194c434889705c6 0xb3406b80d313da) (w 0x184444d851702ee 0xcbc37b82bb0406 0xafc4028025112a 0x7543078b5c87a3))))) (q (q (q (q (w 0x18742a385f30bea 0x145c1e88b650c42 0xb3432986111136 0xafc40281770576) (w 0xcbc37b8025112a 0x2a4c255888087a3 0x183e19786f70576 0x1bcc4c283670a05)) (q (w 0x121c1ae82030c1e 0xc9447d420387a2 0x1fac6758b5c8a07 0x80c28188a112c2) (w 0x34c06b83d1079e 0x21a444b82cd13da 0xcbc37b81770576 0x9444a82bf100a))) (q (q (w 0xc3c3f842038ca6 0x194c67587eb16ba 0x12166c8a112c2 0xf4610186f912ea) (w 0x16b2002c2030009 0x1bc456f82f90a2e 0x34c06b88fb000a 0xb341e889ed064a)) (q (w 0x5dc15d8869112e 0xafc402832f0dee 0xa0a002c025112a 0x11b444088930922) (w 0x14c5da82cb08d6 0x694112821b01ca 0x225c17c85170346 0x2b7c002889f10d2)))) (q (q (q (w 0x1bac47689ed0de2 0xafc40281770576 0xcbc37b8025112a 0x224c24883c4834b) (w 0x80e072846d00d2 0x224c05e8491088d 0xef4302846d00d2 0x1f3409e844116ba)) (q (w 0x1ec410181a7045e 0x145c3788adf0d1e 0x258445086470fd6 0x225c43489ed0a06) (w 0x34c06b81a502aa 0x20140bb86eb11da 0x1bdc0128895057e 0x227c3798985065e))) (q (q (w 0x69617c82bb000a 0xc9414080b91769 0x97c4f683b50a06 0x69e06b80d302ee) (w 0x24dc47880d70789 0x28d468942038df2 0x2cdc0fb85790492 0x228419586470882)) (q (w 0x27b40d387cd0272 0x224c24882030062 0x2a4c171815508da 0x11ac4408807017a) (w 0x22540bb8869112e 0xafc402887d004a 0x97c002889f034a 0x15fc19786f70576))))))) (q (q (q (q (q (q (w 0x2e4354400585f2 0x27b4192880c834b 0x69e4e3815502a6 0x2562101cb531135) (w 0xaf2141c17b043e 0x2f4670879105ca 0x224c09880691316 0x97c434889708da)) (q (w 0x7c44a42bd8642 0x101420842cb8fea 0xc960308096859b 0xcae13582ff0529) (w 0x514104820f0139 0x161427741458ade 0xfdc1ff8dce876b 0x4bc02a8b9c878b))) (q (q (w 0x31dc0ea87d715de 0x20442638dc901de 0x61c093811f142e 0x36c46988470316) (w 0x4e4021816f1192 0xf1463d87d687a3 0xf44202c13907fe 0x13621e8c0410086)) (q (w 0x23c40e944118926 0x121442e41d392ea 0x136609d8cb2890b 0x1cca281c0ed0ea9) (w 0x2e40718a6319a6 0x5600f80148af3 0x26ea2c2c5771821 0x5222d6c975126e)))) (q (q (q (w 0x2541f3808102ea 0x4dc0358b1900be 0x2a2418b8bda812b 0x4dc04a875701da) (w 0xf9e0b184f2812b 0x1bf43b987751189 0x18161908a0f0aa2 0x80e42980050405)) (q (w 0x3142307c21b1b39 0x160431c8359080e 0x3ca1acc367086a 0x2c43e140f3819a) (w 0x302231cc2850f52 0x10cc2c046a98212 0x1041554581886a 0x59c27946f78742))) (q (q (w 0x16dc5b046f98a7a 0xd6621983588dfb 0x179c495824711ed 0x1bde57686f6848f) (w 0x26dc2e2836717b2 0x1dd606d889c8ee7 0x11ac423879188ba 0x22743b98dd08f87)) (q (w 0x21da3b9c45d08d6 0x58631f8161018e 0x31c66881050c6d 0x1f5a063c87707da) (w 0xcec09982171666 0xb8c30487b10e3e 0x31c00580cf052a 0x1dd442381611022))))) (q (q (q (q (w 0x117421f89150262 0x10ac279852f0b8a 0x119c23588ab0ee6 0x2e4db85c306ce) (w 0x2f6400585951ba1 0x11ac22e889d06ce 0x33e61183688017 0xcaa082cdd11139)) (q (w 0x62c6a781d50162 0x13543b486b70556 0x31c0da8811025e 0x16643eb80cf0f86) (w 0xfdc2108407073e 0x13cc2e285c30016 0x119c4558bd9136e 0x2e1b386f908d6))) (q (q (w 0x101c5bd858101e5 0x31fa063c46b0826 0x179430140cf8262 0x23c406788d30f3e) (w 0x245409884d30ebe 0x10fc24384490e22 0x33e23584671156 0x16e421a86f710ed)) (q (w 0x33c13480cd1812 0x11ac06384eb0a5e 0x33e1b3800b02d6 0x167c079cbfb1861) (w 0x3ca099c46b0b6e 0x65c61840f38b6e 0x3cc2d286670ad6 0x119c23586f70266)))) (q (q (q (w 0x9a43fb85ff06ce 0x33c2db84e70b2a 0x37440058163018e 0x2e235845d113a) (w 0x12ac604828d0c3d 0x352c27585bd0b86 0xd9c00588d10a72 0x15b42cf400b88d6)) (q (w 0x15a2063ca17047e 0x31c48a80cf8262 0x127c2548b7b0f2a 0x119c455843f09ce) (w 0x11ac25588d1090e 0x31e0a882e30016 0x1a3c2eb89dd108d 0x2e0c3d885c911a6))) (q (q (w 0xc640988d7105ae 0x54417188d1122a 0x2c443eb40f383d6 0x192c4698b83025e) (w 0x1e5450b823f1266 0x127c085810f16f6 0x3cc085c2e3090e 0x31c275878b0a5e)) (q (w 0x119c455843f06ce 0x12ac4688449090e 0xc62063c00b08d6 0xb6c2fc878b0216) (w 0x7ac06385bd08f6 0x12ac46884671156 0x22aa063c00b08d6 0x35c2079c8d10216)))))) (q (q (q (q (q (w 0x2454085c1311596 0x377c279852f01e6 0x22ac21f8367018e 0x12ac468848708ce) (w 0x42a063c00b08d6 0x11dc6ba40f38a5e 0x42e3258b6d0c62 0x2ccc1a186ef0585)) (q (w 0x1f5c3ca8a6d04aa 0xfdc095812f093e 0x234c2f388f511ee 0x14f4079885f0216) (w 0x26dc27985bd0a5e 0x22ac1b38bd91bbe 0x12ac468848708ce 0x31e063800b08d6))) (q (q (w 0x29b412a8b2102d9 0x2dec095812f0fae 0x3546e0410b8f2a 0x81436f816d01b2) (w 0x24ac17482f104a2 0x42c5c1824713ee 0x2dec2f388bf10ea 0x4bc04d87d68217)) (q (w 0x7b412383f30256 0x1e5408581e519ca 0x234c24f84a916f6 0x329c3ca4133890e) (w 0x22ac099849f0952 0x2c22e889d08ce 0x31c23584ab11a2 0x245417680ce8267)))) (q (q (q (w 0x234406381510266 0x22ac21f84870956 0x31e005846b08ce 0x2a0a067c2ed0ad1) (w 0x1ec426a85eb07f6 0x118c379868f127e 0x71c19d41338386 0x25d449f871709aa)) (q (w 0x2e432241618de6 0xe9c0b08285036b 0x30d20b0c13105da 0x1a3c5dd82850172) (w 0xfec26a87690e3e 0x354176813302c2 0x1e2c2c041338262 0x31c1b38c0919a2))) (q (q (w 0x70e0628b3282c3 0x70c60484351665 0x124c09987d70387 0x21d42bf80cf0916) (w 0x31c22e889d117e 0x119c23588ab0262 0x33e21f89150016 0x2c414289d70de5)) (q (w 0xbb41fb840702c2 0x22ac21f89150262 0x4ce005846b08ce 0x18e42d585c31471) (w 0xd9c4ba88f104fa 0x85c06741c78016 0x4cc0e387170676 0x2454098800b05da))))) (q (q (q (q (w 0x119c23588ab087e 0x211c4a8824a819f 0x334406d861f005e 0x234429c84eb0b7a) (w 0x11ac44e8367019e 0x544063800b08ba 0x71e32b8dac8267 0xacc1a281090695)) (q (w 0x1f941ac8c091ba2 0x11ac063845d113a 0x4cc12881650016 0x9440c189968213) (w 0x33fc3c580748307 0xe8203ac0ef022e 0x21410a85930902 0x6b419f807503aa))) (q (q (w 0x238c09c86350306 0x4243258b3d10ee 0x6644fa816504a2 0x31c099845d08ce) (w 0x45a03ac46b06ce 0x1bdc5bd813901e2 0x2cf443b86750586 0x16dc0f2824b04ee)) (q (w 0x5b429e84eb0b8a 0x4cc1b380c700ea 0x378203ac46b0016 0x234c085848b0926) (w 0x2bf41d08bc716da 0x10cc3c583d9080e 0x302466881610b72 0x5c01781690052)))) (q (q (q (w 0x71c46880750012 0x22fc43a83670266 0x11ac44e84671156 0xbe063800b08ba) (w 0xfdc2108713172d 0x1d606d88470dee 0x1f5c21082550385 0x119c23588ab025e)) (q (w 0x1d443b4109818e 0x2c444e80c50196 0x119c45581091022 0x33442e28bd908ba) (w 0x31c1b3802f136e 0xb441d3407588d6 0x124c267874d11ae 0xbb40e9814f0916))) (q (q (w 0x1d448a813101e6 0x22fc43a843f1022 0x117444e84671156 0x234453588b50016) (w 0x13cc297846b1a96 0xbc4db8cd10162 0x191203ac0c706ce 0xe341d381098036)) (q (w 0x122c249874d11ae 0x3cc17681d3029e 0x21d421f8915019e 0x227423388ab117e) (w 0x29ac45a800b08ba 0x14bc2358d4b11a2 0x26dc66880b109e6 0x2e0638367005e))))))))) (q (q (q (q (q (q (q (q (w 0xa8c3488b3d1b51 0x17145ec846b0566 0xd9c01780c7136e 0x2c6e8807504a2) (w 0x2e235845d113a 0xbe42f81311305 0x31dc28480f1023d 0x1f5c095800b00f6)) (q (w 0x29a03ac983025e 0x992063c755040e 0x31c02d80750812 0x4ac00588cb06ce) (w 0x260c09787d7005e 0x444049890e80eb 0x1dfc17d80ef07d2 0x10240418b3310e6))) (q (q (w 0x2c03a880908a2 0x4bc3eb802f0256 0xfa448740759306 0xbc095809d0efe) (w 0x2cf440480830812 0x4bc3eb800b00ea 0x198c1a440939306 0x26404d810f0ed6)) (q (w 0x12ac20480830126 0x3140768b3d1012 0x132c09787d700ea 0x2c095802f1306) (w 0x1d63778dd0805f 0x16c3aa845d113a 0x2e5a049c00b00c2 0x2c423388ab07fe)))) (q (q (q (w 0xbc00588cb0133 0x26e04987d70096 0x31645a85170d2d 0xffc06d88470322) (w 0x37241f788ab11a6 0x238c1178127096e 0x232c0078009010e 0x8bc062400f8752)) (q (w 0x18c014881114d6 0x2c46583ff005e 0x21c03a8876810f 0x3724455807591a6) (w 0x22741d487d7096e 0x1d43eb408788ba 0x1bf203ac45d113a 0x3b409289cb07e6))) (q (q (w 0xea4005836710ee 0x23c03b8126818b 0x14bc27840778d42 0x1e5c29a858d090e) (w 0x22d428b80770ed2 0xa44088a6b045e 0x1d45f980c500c6 0x21c23388ab07fe)) (q (w 0x2c4658367001e 0x24c3eb804b005e 0x3e04d845d113a 0x46c02e824b05a5) (w 0x13ac01483d510ee 0x30246688581136e 0x3c4048b3d06ce 0x24c3eb80990016))))) (q (q (q (q (w 0x12c017800b1196 0xb1c1538dd0801f 0x211a03ac05d0082 0x66406d82c7126a) (w 0x1dc4a087f880ef 0x23441768b8311a6 0x1de42f84870956 0x3344065807510ed)) (q (w 0x22744558077167a 0x232c1b3845d08ce 0x17142db802f0016 0x12a425589ca80eb) (w 0x5b40cc88e3167a 0x26dc275802903de 0x1d6005836700ea 0xd9c1f38c450365))) (q (q (w 0x31142cb40778016 0x3b431b408789ce 0x1bdc423409380ea 0x13cc014887701b6) (w 0x2b042e28077010e 0xd9c25484ab1396 0x33422e889d0016 0xa6049839f00ea)) (q (w 0x1f5c45a85170f49 0x54429788e30a22 0x1e6c2dc805b0082 0x30241c889b709d6) (w 0x22ac049802919a2 0x232c1b384670732 0xa60058075019a 0x3e0148139001d)))) (q (q (q (w 0x2272014c7111ba1 0xa6014807588ba 0x1e44423898d0861 0x10d41c84047808e) (w 0x11c33b865919a2 0x2bca023c00b06ce 0x14bc6ab8571031e 0x13ac1fb89cb0a12)) (q (w 0x3c1b383a108fe 0xbc4c8871b0f26 0xa442f800b1196 0x58c43b881105c6) (w 0x11343f787d90522 0x171c2e184350866 0x11e21880470b72 0x9a414882e30d19))) (q (q (w 0x11c243802f1ba2 0x232c014885f045a 0x33423388ab0016 0xf4c4e6402980ea) (w 0xa440883e70db6 0x3c0058367008e 0x11e22882948053 0x11a03bc3d3188a)) (q (w 0x171403b80478c2e 0xd9c0b183e7136e 0x33414a40778016 0xf4c0058047188a) (w 0x59c255854c808f 0x11e1e9800b008e 0x21e2e28287136d 0x263c3eb84091011)))))) (q (q (q (q (q (w 0xfdc26b87690daa 0x22ac45a8517090e 0x1bbc3aa40939196 0x36c42388090702) (w 0x117444e80930742 0x13cc272815102d6 0xd9c043804709d6 0xa4007802f0016)) (q (w 0x11e03b881108ce 0x30c203bc5511915 0xa540a881a302de 0xb14116899105c6) (w 0x204445a851710be 0x1ad438e86b315be 0x24e1568dd0810f 0x297c28e4087810e))) (q (q (w 0x5ac0b388770556 0xb1421a85bf052a 0x30242dc85c70126 0x11c22e889d019a) (w 0x6400340998052 0x1c744e8893f05be 0xc544c888d10e32 0x217c116809905c6)) (q (w 0x145c04380d90126 0x22fc43a843f116a 0x117444e8029005e 0x171c2dc800b1196) (w 0x204402380cd1812 0x11fc1f28580800f 0xe441c38d070742 0x10d42dc800b06ce)))) (q (q (q (w 0x1c0b189b68033 0x3346048cd10032 0x260c023800f06ce 0x660da82d0800f) (w 0x1bf41f583e5121d 0x3c1b389cb1b92 0x2c40484a90016 0x139403b88b48053)) (q (w 0xbc46583671396 0x234c24388d11306 0xa6254800b0052 0x11e3eb86a3014d) (w 0x1d74043c0190c5d 0x115c3a988eb0d6e 0xdc46048811084e 0xe1c59e87550196))) (q (q (w 0x13944e5847f06e6 0xbc45f887506ce 0x234400588cb001e 0xa422e889d000e) (w 0x36443ae40939306 0x109c322862f074e 0x124c24580cb1812 0x234401788bf10ea)) (q (w 0x117444e800b1196 0x24c45a89830052 0x183c66e4099802e 0x1e4c06c846305e2) (w 0x1d7c3b1868f0f52 0x145c317887f0ed2 0x2b7c0bc409b81aa 0x29e00c86810d66))))) (q (q (q (q (w 0x263c17182ed008d 0x1da43af86d50f52 0x5c04c80a70c5e 0x145c45f88750012) (w 0x22d400588cb1022 0x23444c180d50126 0x1c014845d113a 0x25b46354047805e)) (q (w 0x217c347875507a2 0x1da43ae8847167a 0x134c06d88d305da 0x122c2f4807713b2) (w 0x22744c188d1005e 0x145c003802908ba 0x22d400588cb1022 0x26a04cc0470126))) (q (q (w 0x21d446d801910de 0x2274468802f117e 0x2044003898308ba 0x24c45a800b1196) (w 0x86c370409b8132 0xa140d4846305e2 0x2e4029897515be 0x6434086af0d66)) (q (w 0x27f422b40a781aa 0x154c1ba88eb0ede 0x18bc1d3875d018b 0x2cf43aa8037014e) (w 0x11c04c809b0926 0x234401788bf10ea 0xa422e889d1306 0x232c4088517000e)))) (q (q (q (w 0x11e04988b50016 0x1824558827b0339 0x21fc1d384930a62 0xb3c35d80ea8133) (w 0x17a423a860701aa 0x31404c842f0916 0x1adc47880d90032 0x145c3b4875f0eba)) (q (w 0x1914317401982aa 0x11c0aa80190133 0xbc45f88751022 0x2c46588d1000e) (w 0x227404988b51306 0xeec6e8401988ba 0x217c59e80cb0eaa 0x2c4ba88f1156e))) (q (q (w 0x117444e800711a2 0xd9c66880b10032 0x42431740478052 0x11c357875f01d2) (w 0x234401788bf10ea 0x117444e800b1196 0x26dc66880b11306 0x11e014836702a2)) (q (w 0xea41e6838f121d 0x13aa04dc00b139a 0xd9c159809b05ce 0x64049845d001e) (w 0x13ac4a88b1c8127 0x21da04dc01906ce 0xa140588b3d1b66 0x24c42f82ed05b2))))))) (q (q (q (q (q (q (w 0x22fc43a800b1196 0xa44688983000e 0x26c29780470032 0x2e2c24e8a428127) (w 0x2e42d588d30cfa 0x25b4142827d18d6 0x61c42f82ed05b2 0x14bc04980370776)) (q (w 0x232c45f88750136 0x260c06a80190016 0x117444e88d1008e 0x374401780070052) (w 0x211a00cc45d113a 0x2cf443b80db12de 0xa600b80190956 0x18542c086a90c39))) (q (q (w 0x12404283810902 0x2c3358cbf04b2 0x12ac4c184cb001e 0x26d2023c1870032) (w 0x31ac30585c513d2 0x61c15980470be2 0x12ac22a80db108e 0x2cf443b80290032)) (q (w 0xa600b80190956 0x1c0c60c8d3d11a5 0x86c112885f1216 0x25f45708b8f0d5a) (w 0x145c02981550d4a 0x22fc25580291022 0x260c05c85ff005e 0x23445a800b1196)))) (q (q (q (w 0xa603a8019000e 0x1f5a023c4090a11 0x7dc09b8d771722 0x211c2eb860b1bc6) (w 0x36406a80db0cfa 0xa445f88750be2 0x2274046800b1196 0x1c42f871508ba)) (q (w 0x1f5a024c0190956 0x96461d81cb1016 0x260c26580490cd6 0x12ac3ae800b1196) (w 0x1fc20240498032 0x11c42848a590eaa 0xfe40a586130286 0x134c61d84d50fae))) (q (q (w 0x1242558b3d061e 0x22fc43a843f0eba 0x260c2ff800f005e 0x12600c800b1196) (w 0x211c28480890c15 0x15141b08139024e 0x281468185e501b6 0x2fcc18788d30aa2)) (q (w 0x2c48588cb0956 0x64003808d116a 0x1d6024845d113a 0xa9416381ad136d) (w 0x302466885c718d6 0x12ac044c5d706ce 0x32646f1812901f2 0x2c2f885d718c6))))) (q (q (q (q (w 0x1d400c8007011a 0x117444e80db108e 0x332c3ce871c8127 0x234c04dc5510f0e) (w 0x354322867d0126 0x242c03a885f01b2 0xbc45f88750092 0x2c46589830052)) (q (w 0x117444e808d116a 0x235a024c019000e 0xe9c04488d91872 0x37241de84a70a8a) (w 0x1a3c2f880db108e 0x1a0443f84d50ed2 0x22d406c802901aa 0x21d400c8007011a))) (q (q (w 0x232c22e889d117e 0x1244c1802f0016 0x1da462e805680eb 0x24e26a844b172e) (w 0x2c404983f7121d 0x129c2a2808911b2 0x36c1b988471b92 0x17c403a842f08ae)) (q (w 0x22fc42f809b11a6 0x2c465800f005e 0x1a4c33e86811216 0x21d401480d50ce2) (w 0x23445a88eb01b2 0x22740248019000e 0x109203ac98308ba 0x20441f182b3132a)))) (q (q (q (w 0x24943d085170742 0xca4423837303ee 0x16a42f780db08ae 0x1544502862b0b4e) (w 0x227426588d31936 0x242c3b788eb1196 0x1c2c03a8bf3065e 0xd9c06c80d514c6)) (q (w 0x260c014800f10ea 0x1c04688b50016 0x12422e889d0032 0x12642388508800f) (w 0x17fc005843f0c26 0xfdc1fc890f07d2 0x334c61d84d50fae 0x124003875d09a6))) (q (q (w 0xbc00789830032 0x2c4658875117e 0x3e3248c14800f 0xa52014c57904fd) (w 0x193c1c5402f82ce 0x1d623588108093 0x17fc40883011a45 0x9f40f085868113)) (q (w 0x2042049c2eb0452 0x22400a880508ca 0xc5203ac0751006 0x340c2d582e311ce) (w 0x32408d40898c4a 0x1c9c01f409b80d6 0x2d4431386890b4e 0x29e5a484ec807f)))))) (q (q (q (q (q (w 0x3162ee843908b5 0xaa063ca870529 0xc5431040cb8bea 0x12dc20640cf8caa) (w 0x3e62a2850881e7 0x426437867d08d1 0x15bc368843b10ed 0x32bc4b782691302)) (q (w 0x43e0c58c5e8217 0x15443b7890b01bd 0x4462108ce481bf 0x46e06980d70ce1) (w 0x2282099cb9b1071 0x1afa0a5c891003e 0x1da408dc11b0d1e 0x53e14c883509ae))) (q (q (w 0x5863e5801f0f99 0x145c16480df0d95 0x17944fb41798642 0x193c0248a7b090e) (w 0xb2c0a881791136 0x6641908131004a 0x13b42de861a82f3 0xc540c1c5390c9e)) (q (w 0x315c073850c831f 0x8b406f87150d96 0x9444a889b0a2e 0x19ba0c8c1990642) (w 0x2dfc0c188150fba 0xb8c0cec64f004a 0x14c35241ad8332 0x6640ce41b38172)))) (q (q (q (w 0x22042558610833b 0x25ea0dac199017a 0x10b4392848f06be 0x4242348263014a) (w 0x2614352804f0366 0x1bcc35a89750e2e 0x27c2027c131050a 0x108402788a10e5a)) (q (w 0x1a9402a87cd00d2 0x224c0988869112e 0x6d40ce81ad08da 0x66c5df859a833b) (w 0x20741cd8771033e 0x113c27088810b5a 0x13cc276848706ba 0x6740a885390092))) (q (q (w 0x9444a81ad036a 0x11b444981310c9e 0x63e0c780498332 0x17f4450831502f1) (w 0x5dc23688930016 0x193c02482dd1076 0x1260c78025112a 0x13aa0bcc16300e9)) (q (w 0x17cc37f8c2f07b6 0x63e29c864f0b7a 0x2f342db81b117dd 0xf3c1e58d4b09d6) (w 0x2d720cdc5390c9e 0x24040cd83030942 0x12403a864f031e 0xc32024c57f0406))))) (q (q (q (q (w 0x8b44e0418f800a 0x15840a9804e8337 0xfe43718ae71162 0x145c24784890336) (w 0x2f42a88131045a 0x66e1d28a9e809f 0x1a418980bd009e 0x225c4c388a10aa2)) (q (w 0x1d4012889510d2 0x214c09880491136 0x2f40cd419d831e 0x63c42980690262) (w 0x2254024889b0aa2 0x13c034419f804a 0x21a4012889500ea 0x63c429819f112e))) (q (q (w 0x5d20cfc0491136 0x2644171892719d6 0x226c03a87970e3e 0x63c42981310092) (w 0x16b438b41ad8c76 0x241c17184871322 0x18c20d8c63b129e 0x6c429785870a9e)) (q (w 0x18ec03480bd035a 0xac40cf88a10be2 0x225428b8131033a 0x12444d822d004a) (w 0x174403a818f10a6 0xb042f1419d8416 0x644450863b12c2 0x1d4012889502ee)))) (q (q (q (w 0x214c024819d1076 0xa24279419f831e 0x142408c854506c6 0x178c6758bf10fd6) (w 0x22844b0819f0c76 0x67441d81770322 0x225403a818f10a6 0x142208cc049004a)) (q (w 0x17c467587eb0fbe 0x646024863b0b96 0x1b6c2b9839d09dd 0xc5408c80ad02c6) (w 0xaf4663883a82c7 0x1f320cec025112a 0x315c3f382170b3a 0xfa0cfc3210262))) (q (q (w 0x2c2c3b787970126 0x1c5c38f890b12ea 0x18140b7819f0e2a 0xa0c1908551112e) (w 0x15442c1813104be 0x224c09881630642 0x63c429811908da 0x9444a80491136)) (q (w 0x6742f081911142 0x22840b1818f10a6 0x12444d81190322 0x25405482a4807f) (w 0x1f34348896f0eaa 0x4c419d8b91042e 0xfc41d82b70ba2 0x63c429846d1126)))))))) (q (q (q (q (q (w 0x24e024889b0232 0x60414984870335 0x19415b85d1129a 0x66c45984d4812b) (w 0x1f9c1918d2b0f06 0x2543e683ff0462 0x15442ff809305d6 0x20ec03480bd0262)) (q (w 0x214c2368893007e 0x6444508163031e 0x2254024889b0232 0x292024c897004a) (w 0xc1c4e186a7090e 0x24dc4aa80e90072 0x12438b871912ea 0xfc41d8069017a))) (q (q (w 0x21a423688930262 0x58c0c788530232 0x1260df8074807f 0x22ba049c0071119) (w 0x1d204ac65f0c8e 0x32414a40a98376 0xc7411186e08233 0x1d1c69583370676)) (q (w 0x48c03d8de682c7 0x9a453a418f824e 0x64465789348323 0xc4c455419184d2) (w 0x1fdc0988191033b 0x3fc20c85408323 0x104534811f0022 0x1ec2dc85b5016e)))) (q (q (q (w 0x67e020854081ff 0x6720d6c1310f9d 0x107c5be419d8262 0xc4c3eb41b18102) (w 0x1bc2a041b5825a 0x28c40585a30f46 0x1e520ddc42300f6 0x65c05b8bad00de)) (q (w 0x29a408585b50b72 0x108c2b286c90542 0x6c443b40b78376 0x16e40cb8bfb0dda) (w 0x159436482a10216 0x1b5a05bc0b70f6a 0xa842d180ff028a 0x1ec0908dc30aca))) (q (q (w 0x6740da8313016e 0x3340a440b78256 0xac423087d7192a 0x72c252812d016e) (w 0x18542a2835481ff 0x299460d818b0a12 0xc5464a80cd0e96 0xb428140cd894a)) (q (w 0x1ed43f48597022a 0x3692016c4a5062a 0xb406684b3021e 0x12cc444402d84d2) (w 0x2bd4009801106ae 0x17cc29f84e9001a 0x33c32a840b0b7e 0xcbc07f802d0d0e))))) (q (q (w 0x2dc1588caf0256 0xc4404d402d894a 0x21da066c18f1016 0x2eb42b7809b033e) (w 0x36ec06687a300de 0x108c13482ab14d2 0x1bc5d681d4819b 0x3343d180a3157a)) (q (w 0x26c43b818f00f6 0x1bc3d1409b8846 0x15bc3878081173e 0x29a46dd40a38846) (w 0x3b40618114819b 0x28c066809b019f 0x2dc158812d0fae 0x9b8256))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(2,1121513967912951894),(3,2031829),(5,1974485),(6,119860593524869),(7,140203907621071),(8,119860593524871),(9,119860593524883),(10,8322211925),(12,16913465557),(15,16979255381),(18,2040039),(19,846777894210412596),(20,3925350400431674829831746381600431594044276742),(21,137451907014708),(22,9335065911822867922977),(23,846774598091571252),(24,4169401060402500108305),(26,76171181955672715442585733),(29,342312608973602825),(30,2576175536713696768907899732140064),(31,139104932773974),(34,102266125279367),(35,1080983771363770513),(36,828759099466383400),(39,172882219891467664331151523019826603139113),(52,16710811732),(56,1062970472298815621),(58,1376296),(59,38388006967746292936835104),(67,479164098140114835557433659434000871399456),(68,945879286637256328233278619733),(69,113260906021007),(70,139103723774005),(73,2031700),(74,1157562006384918624),(76,7139717699651274885052054884319236),(77,8892344054053838684193),(82,186923151433747),(83,1062973770095018118),(84,828753601908244520),(85,986394433883897996),(86,136901614182452),(87,14429610036),(89,1842008535035191302),(91,828762941112614945),(95,1052364497245899770231578312751),(96,1261054627659644933),(97,10000425012),(98,999917328065290387),(99,841856052795360005665344487476),(100,10000310324),(101,139101174456372),(103,990895282853142580),(104,136901412175926),(110,15089945617330784911409),(111,124826276857169123924754470),(121,9445746396615620690065),(122,5192893603666888559323205893529653),(123,1139516821147631763),(124,1139542663026655438),(130,16644751542),(131,7674638250120938897544),(132,435607955214782188190436114303638661382150),(134,66800826099900788803485832),(135,968374537145409671),(136,1085498363691180177),(140,846774597487468596),(141,130869356217043954319032324),(153,9298113876332685008950),(165,1144053407936053374),(166,11843381705806361255968),(167,1967621538214065934683247552495620),(172,93098061391701701283872772),(173,1315079681447600132),(174,38388006967742993730805780),(176,1139528367697166352),(177,1012731670886960647221872500768),(179,11611185204),(181,11074052148),(182,774711505958502453),(186,139104328851662),(188,11073388584),(190,34156213174255431157678112),(191,1153061708984336588),(193,1139547611097170084),(198,1153061707843379419),(200,1148518514655920161),(202,38387896287281850008354886),(205,38387453493360439492608020),(210,1387137825644027909),(211,172882219891470142023622563907202590228517),(214,1008885485730537488),(217,2213848002167801380869),(220,500914421643819640010615308132436888911916),(221,614091105568043993874528608391),(228,38085074311363111413989420),(231,11474370266987869290534),(233,126035128867268016761905172),(234,12483674284),(236,96725429056282854917668884),(237,114859759342597481028755488),(238,13577312605488242360365),(249,138554573168781),(254,2341937569817591202135650259245628383423595000802405007413),(255,9335137974922719477920),(256,504463086280081412),(265,19647332230744382502076436),(268,64685353331873199203819573),(277,292768063391170577),(282,277330607695589446404865884176),(285,38388006945207401125904416),(300,140754468700334),(307,262462330902642123870004674578),(308,12282388532),(309,12550823988),(310,12013690932),(314,38385793119740276307656724),(316,12544348973408069525557),(324,103916265316404),(325,77078097879504493567475895),(327,846777896962129972),(328,846777896961998900),(330,846774597487591476),(331,846777896022474804),(333,869298094524989585),(334,1396149973305188390),(335,124826276911212869209219154),(336,12349530278),(340,38388006967746292936794197),(342,106115288719412),(343,112713230590088),(344,136901614297140),(348,106115288604724),(349,136902151184436),(353,1116994424628641845),(355,1116998273120665653),(357,1139537163924963430),(358,131956496613585),(360,123622995624126564679286804),(361,12953559092),(368,38388006967742993730805813),(371,15235219639),(377,16712081601),(379,37480611392548597437677612),(380,16711688304),(382,132506655056079),(383,12685107252),(386,869295895099056180),(387,102770058244427991660699653),(388,16980517057),(392,12684992564),(393,16711606324),(394,16980090932),(402,7674566190327676371077),(405,102815344263220),(406,4169401060404111065105),(409,14899962016),(422,4685936901221664571439),(424,22951944259),(425,9408960980014576631968),(427,109411205955716),(429,124804368744580),(434,1148557009375387855),(438,628938224572435297047140802613),(444,1468220762757849094),(445,846783027168961058541601931340),(446,119861197504711),(447,1950092727203307558),(452,1148544913740849359),(454,170158797820741757707687475590031625846792),(455,1035945575865442438),(458,1139532215988371540),(459,4686035998006323953717),(467,15053020595190753755202),(469,112709740839044),(470,8892267504963391987848),(471,1148550411634352311),(472,113809252466820),(473,76171182027701718755057717),(474,882806693041438772),(475,80273342496881),(476,17114554528),(479,1945623765011046432),(480,140202162528403),(482,614071458125209349542170599505),(494,886471457437845056170932953120),(495,11363487112520941248532),(496,16710983766),(504,13892845722),(506,1071978770998018193),(519,8892262985418631422092),(520,4612194978516762591264),(523,1139540463332327612),(542,1000352269719303060981037875241),(544,140201625387153),(549,4169401053807041282065),(553,76473782530127974322553006),(556,1387155418836852789),(559,314474553079777614144354091056),(564,1000352270494106844472881258528),(569,8782540869556344792471200375939080),(572,4237311749177297981555786200275051154778791982),(574,63473212974266446369630740651736277036),(575,124258572877960),(577,14899388558),(578,16107044928),(587,572019282264522800),(589,131956496638158),(599,172882219992887137873398128228162129575989),(602,1153061707843379407),(616,1720444884832018511),(620,1153054010859307213),(621,1860056473481912423),(622,16980435149),(625,563003285842657312),(636,14021110831815758454861),(637,140752589643984),(639,732894054785826105828500078600),(640,1121476580557750356),(642,108202919607636518030991401),(643,9224371956932157210771),(644,131956026753228),(647,9445881522748665733303),(649,140204444623032),(650,631424987086829393597561315502),(652,12987070831176964505665),(656,140204444623055),(657,127005942538412),(658,25636626539),(659,33853944816841031409844268),(660,1720444884026400827),(661,841827035181132546336299728900),(662,6937213032346621642080456085790802),(666,1585329197751697425),(667,61147003104704681136526135748672733228),(673,8892321549808993599661),(677,257509664014224383754369138696),(684,38387564029693198516740128),(688,1000293939306801604551871209504),(691,1153060609606778932),(695,12685000756),(697,1022420481855488052),(699,1144046262788219086),(701,1144046262788145326),(702,1144045712428351662),(706,1144046262251348174),(708,38387564173818284277743648),(711,3925084980185476497832361012339828235668865028),(712,1117010918040322100),(720,1000352269977598010409617891360),(721,101167351799943),(727,3579082728200118861844),(729,1927607717301207090),(742,77380587498732847335899188),(743,101167352094772),(751,101167016222772),(763,16710795319),(765,1823994136659804164),(773,1139548159443656878),(774,9482766002593492795444),(775,111225344837137533896089641),(777,16980222097),(778,16845824166),(780,16710983776),(790,77078097879507244292989088),(794,1085473623806976135),(802,224855966892036),(808,828762947757178932),(825,1769950938648330244),(828,15385147558008749203476),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(833,140204444229684),(834,1873533183275270176),(836,1769972931565568044),(837,38388006873149807557795872),(838,3579082717203525926944),(839,3547445),(842,3318025),(844,1008859098793811989),(847,3481873),(848,3547409),(849,10805051408),(851,3173137247941471289348),(853,3350807),(856,1153054009718055057),(858,3514649),(859,3547417),(860,3219739),(864,3252517),(866,1585320400450224145),(867,132506654711860),(871,140199410892852),(872,103366442246196),(873,762591013874160361819242381318),(874,3547433),(876,14499618272979467206722),(878,14794766178158820032578),(879,1819512527466643500),(881,14942340130748496445506),(882,277330607474187983474303238160),(884,15237560094622271291418),(890,9482747976646218530880),(891,9076734940752014360711),(892,132504305901620),(893,140203236188335),(896,3547447),(898,140204712845505),(911,3547457),(912,3252551),(913,1153061708849963223),(916,26643054691),(917,1000352270494106844473351045152),(919,3318097),(920,1878068121400131634),(921,14610298737421724516418),(922,954843394345042004),(923,864771401797632064),(924,1134987379439861884),(926,1143994578694602878),(928,124828380101258145784725607),(929,12544348973407935283220),(930,139100570148916),(935,990898033511268492),(936,3514711),(938,131951194325124),(939,963850593599782998),(940,38385793128750224341467156),(941,819735405523927094),(944,14020088513050473570349),(946,1148553160883421371),(947,1008886589873487968),(950,131403989049519),(951,3383655),(954,16644751415),(959,8191223660772641087630),(960,11363685274753373151252),(962,32038895686787773938122796),(963,1000352270494138392211066626080),(964,51177427936563469212387987541813526534),(965,16175087821),(969,3481969),(970,136354073264332),(972,1860053722890649650),(973,15167692852),(976,139101174472878),(977,136354543165644),(978,34156139369260885760835601),(981,19647258416744840498020384),(985,132506319167540),(986,131951395651636),(992,563003285440004149),(996,6936804515419081547828),(1001,15237582624166085320745),(1002,9076798003243573199052),(1006,9445877012551230136485),(1008,9445872508950931800237),(1009,139104395829441),(1010,140753663271088),(1013,140754603131099),(1014,1000352269977598010409483690016),(1017,4612194975767178092576),(1019,15503646772),(1020,136348636086288),(1021,115465624213973144286584902),(1022,1062970472298815633),(1023,11363464594522804396052),(1024,32039670540121858879045636),(1029,14899576977),(1034,1153060609002602684),(1036,138552828133500),(1037,136905305276528),(1038,3394583752916426981384),(1039,136905304703060),(1040,34155733486830477711319072),(1044,136903425523796),(1045,16175128781),(1047,1139547609150963766),(1048,139104932511798),(1050,1491011),(1051,15384967400829514850324),(1057,4686036005154626093126),(1069,11806479210458210877493),(1075,4612100396326377136148),(1077,2150190453584585897409895756611588),(1081,106115355779217),(1083,136349240836228),(1085,218257487749124),(1087,123314603042287727034376258),(1100,1153061709319610556),(1107,14899749018),(1112,14905541226988472623148),(1116,140202431144134),(1117,1148555360443572417),(1118,999912378182402192),(1120,8892253977669620867212),(1124,15237582624166152822822),(1127,140204713058519),(1133,154487894016032),(1136,210015244755006),(1138,1720444884228038747),(1140,1387155418501275701),(1141,3383639),(1142,3383607),(1143,1391682112235380839),(1144,3416445),(1148,1040453574143295654),(1150,932341890627543176),(1152,1153060609606951132),(1153,123314344747336099095494722),(1155,1148557009912430812),(1157,3383679),(1164,38388006967750141697196080),(1165,1148553161084690625),(1167,1715907196182986784),(1169,1387141674538803220),(1171,1148557009912299708),(1174,38387896287281850679427104),(1176,1153061709118619863),(1177,1153054009650970799),(1178,140200082071730),(1179,3416405),(1180,67706561076259851942240309),(1181,139104396001476),(1182,15503909030),(1183,3514721),(1185,132506252222648),(1187,118209849516210),(1188,7084378484500895293504),(1189,3449173),(1193,3137857),(1194,3449113),(1199,1148557009375174839),(1200,136905774579798),(1201,309519165997544756919495245870),(1202,1153060609002799292),(1203,262470492037476332793191841836),(1205,118210855846020),(1210,3416373),(1211,9445818456959444811921),(1212,25692699239116721896062996),(1218,3514709),(1221,4685909893919564873760),(1223,10920981455571303825425),(1224,11806425149670160670752),(1228,140202833617038),(1229,314474553079777614144353992736),(1230,1391681012522254396),(1232,1445688469291941908),(1233,4612122915425703165972),(1234,123159664394295),(1236,2629913),(1238,9482747966750613733440),(1239,38388006873149807692054560),(1246,3449175),(1247,210562315862086),(1248,34156213156237183216386080),(1250,1711498158918287452),(1252,163283987038240),(1257,56494725384528361937416607972364173316),(1258,139654687866976),(1260,4612235510914415558688),(1263,563000536660975669),(1267,16980336855),(1269,139103389196452),(1271,869298094659272849),(1272,16980091054),(1275,4686022487209253781536),(1279,999894786331902094),(1280,3911115110478942609412),(1281,8892267488468502978696),(1282,1720444884832100455),(1285,14905446628856175190060),(1286,38388006895679902000398401),(1288,15168208933),(1291,12953559214),(1293,1711437685778513980),(1296,3579082717203660242976),(1298,193520556802113),(1299,140750441873553),(1300,37783433354950489835978772),(1302,1531274456680013877),(1304,314470321470415540720478142508),(1306,140204578291884),(1310,105565330792512),(1312,1445724208050831420),(1316,139654687866964),(1317,140750441873584),(1318,1040432681274720431),(1319,508960086958440465),(1321,14020088513050473668653),(1322,141304224686144),(1325,68310359903299754909147156),(1326,140750441906360),(1329,1787965337157812228),(1331,122059683528849),(1335,414379000178720788),(1337,14899699872),(1340,139652339056695),(1342,1153027619291512992),(1344,1441249191900200992),(1349,15975348768584749072392),(1353,1387155418165714980),(1355,1080995317645107374),(1357,1783483730447679532),(1360,37782916796576830067048468),(1363,876630),(1364,1108018014988132550),(1365,1711436584052219964),(1366,15385147560759206117436),(1367,136902151168178),(1369,1157562001888608368),(1374,16577429691),(1377,76775866424604137023193254),(1378,1387155418031472676),(1382,1139548159443697837),(1383,1265547233580154912),(1386,136902083264576),(1388,38387305766268418042265644),(1391,3481897),(1395,4685968426419525910560),(1397,1032467684872914422983616004102),(1403,9445881516150320717996),(1404,138004548583588),(1405,9445881518899099713708),(1408,4686035998008135893024),(1412,15827783850135449673749),(1413,1720444884227842110),(1414,38386973855492675073212436),(1415,1589821251701178373),(1417,136902083084343),(1418,136354408882380),(1423,936845490254913669),(1424,8043699247229109936261),(1426,3137817),(1427,12987070831176964505632),(1430,1711436584052072507),(1431,20605184100368234123130393486312914948),(1432,1148555359906676951),(1433,1117007068609527953),(1435,140750441906352),(1436,9408924951217557602464),(1439,8892109854234201129096),(1440,626472622134718654160500687036),(1441,76473450461721297935818940),(1442,6896712543703496560642099014533140),(1445,115465402853036562720612384),(1449,136905372475576),(1450,1139528367697477686),(1451,139100838912178),(1452,14905446628855839596585),(1453,176480140083262),(1455,1711471770773463132),(1459,139104865722574),(1461,1139540462862188716),(1464,1085494516071628966),(1466,11806479192865823432752),(1467,1441187618913329169),(1469,136355616866513),(1472,140202162643104),(1473,4686035998008135876640),(1476,1720444884026351671),(1479,279805884528767029303580983304),(1481,1585335794821406752),(1482,132504104681649),(1483,436893146467696648),(1484,1261043632543268881),(1492,210015244755054),(1493,7674638264415596716172),(1494,8892267488468502978700),(1495,9445881521099734130863),(1497,11437445232199360462895),(1498,32038969451244420835147780),(1500,118207298977924),(1501,1441187618913361937),(1508,1153061709319880887),(1509,136902083346496),(1511,1824004582758588422),(1512,96218006110353),(1514,279807698175895011507852148768),(1516,16577495204),(1519,117107787350148),(1521,1720444885033427023),(1534,136901412257846),(1536,1387141674270367764),(1537,936836693155217543),(1541,139104060399804),(1542,140203236540623),(1543,1441220604597739537),(1544,15973802199),(1548,140204712886465),(1550,140754603065569),(1551,140754603090127),(1552,1107986675685245100),(1556,36875853429412795251048468),(1559,139104396001444),(1565,193521630584849),(1566,1153060607593439420),(1567,1148557007630491841),(1570,1135039063399170237),(1572,4685968444012920029216),(1574,8892253978219376681096),(1575,1108007568553853107),(1577,7674638256168252833927),(1579,11806488200064608370720),(1583,118209782366374),(1584,140204713058524),(1585,1148555359906676919),(1589,140200014921894),(1591,169883070341230),(1595,112710680453255),(1597,106114751537294),(1600,4686036004055785578528),(1606,4686036005155297206304),(1608,9076725928604957147280),(1610,139104865665236),(1611,127008761110663),(1612,131957436235919),(1615,210015244754991),(1620,4686022490505305563183),(1622,68310360011387797246804053),(1623,101717107875892),(1624,1720444885033427047),(1627,123622995615119366364069896),(1629,1148554810687496376),(1631,140754468700365),(1633,140754200043703),(1634,15167946885),(1636,14020088513049064382509),(1638,1387155418501308469),(1642,9482747966750479745108),(1643,8117414164280642846865),(1648,25692072022796618007199776),(1651,15053475467550016503874),(1653,1153061709319946447),(1664,391854953788383236),(1670,14093884498193834369086),(1685,15089914069593136472110),(1686,563003285440045109),(1687,1441205211435089968),(1694,210015244230715),(1700,119688268305299409180672066),(1703,1261061224729313297),(1710,508960088569397265),(1714,15680241429891399876656),(1719,7231862348606625349765),(1720,14020088505352482988085),(1725,1878099459092267090),(1739,37480611406062145702838309),(1751,9076883578784056729766),(1758,1121476580557750368),(1766,136349106315297),(1768,16644489303),(1773,136353804877921),(1775,16174915748),(1776,32039855025576994484535300),(1777,77078245480486929828659360),(1780,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c60180610761 0x3cc09280ed0206 0x25e20f84b70106 0x3b408e83250755) (w 0x1bc63b87b50226 0x25c24d850909be 0x1994095841f09f6 0xb405b82b10136)) (q (w 0xac43eb832f0322 0x4c4455812d016e 0x1422016c0b70562 0xe5204bc4bb0982) (w 0x29c49d409b8956 0x1ce41ad87550a72 0x29e20e82cc8147 0x3da05bc0250de9))) (q (q (w 0x175c3f540cd84e6 0x3fe09681ac81ef 0x313a081ca0d0029 0x4f431a410b8b76) (w 0x45609b8c768227 0x5208ec5d50e45 0x268c00a412184f2 0x51620d83ac824b)) (q (w 0x3ca0a4c64f1029 0x2e4c00a40f3827e 0x63e1708014827f 0x183a0c8c51f0a4d) (w 0x4e43bf419d8a2e 0x6b617681d2833f 0x520d8c4bf0c59 0xffc225403d807a)))) (q (q (q (w 0x6fe05d8306836b 0x1d20e1c24300e9 0x8dc03a41c7848a 0x786127807483a7) (w 0x1d20f6c25100e9 0xafc03a4203856e 0x81e1598074840b 0x1d2105c2b900e9)) (q (w 0x6ac03a421584a6 0x89611c80748357 0x1d20d7c1af00e9 0x17c03a406580ca) (w 0x16602c807480bf 0x1d202ec05d00e9 0x60403a4237995e 0x6160c280748303))) (q (q (w 0x1d20c4c18900e9 0x59403a415f82be 0x18e031807482cb 0x1d20c3c18700e9) (w 0x6dc03a40ad815a 0x1d60de8074836f 0x65a0c9c1990325 0x6640b641978332)) (q (w 0x6f60cc825682db 0x96a11cc1990589 0x664163423f8332 0x6660cc82c28487) (w 0x5b2122c52508f9 0x91e27584ef03de 0x92e2ed81890a21 0x1d542b183570a15))))) (q (q (q (q (w 0x285a127c73d06b6 0xa841a182518302 0x81c1a54253840e 0x4b4607872a84af) (w 0x93e2e9824e84b7 0x36f2132c3b705f1 0x28c5ef87351a5a 0x174410185e284e7)) (q (w 0x994139873684ef 0xb8c148426590ee 0x1cf40928b830162 0x99413482b10a26) (w 0x4c43aa80a30922 0x1d9c1db82f90e6e 0x36c3ad40a388da 0x28e43b85010146))) (q (q (w 0x28e0518bb90ead 0x22f2127c24f0e79 0x32da132cc6b1702 0x116a139c31f159e) (w 0xd8c2db8b150726 0xa13cc4f309da 0x3a401c801b03b2 0x217c0fb80bd050a)) (q (w 0xb8c18789f1062a 0x1a3c35b871f117e 0x22fc17c88588007 0x9f652a896484f7) (w 0xa0e3de87770ff5 0x1fb2143c4911ae1 0xdac01a428d9342 0x18f4287403582ca)))) (q (q (q (w 0xa8e2a28b408527 0x2eaa153c07b032d 0x13141324225844a 0x18c02e80a284cb) (w 0xace3e986ca8563 0x28a15bc18103a9 0xae61508271030e 0x11405142bd926a)) (q (w 0x48c09380ed01de 0xafe0bc8650808b 0xa72160c2e91245 0xa761118b591416) (w 0xa82161c3c90321 0x5542a542c5830e 0x14a443542c780a6 0xcd438a890b01be))) (q (q (w 0x154428b822d1162 0x6a4073810881bf 0x25d456f86b50e2e 0x54c1ef86f10de6) (w 0x145c163867d01be 0x175448d40df845a 0x4260c28dae81cf 0x3400880130145)) (q (w 0x463f08af6801b 0x2be2009c03302d9 0xce2a4816906de 0x54e25a818d0a11) (w 0xa9a0b4c14714f9 0x71c0fa418d8102 0x13b20d4c15f00da 0x1220fac54702be)))))) (q (q (q (q (q (w 0x378a0f4c1e903de 0xe9a0f7c5d7098a 0xee400640dd81ba 0x1fc28442a79702) (w 0x1fe629809d00de 0x3c164c7eb0019 0x20c006400f8c92 0xa2e103828a859b)) (q (w 0x182c5a0857501f1 0x318c4f380fd01f6 0x326409485f1098a 0x4207cc1ef18c6) (w 0x257c00684bb0942 0x4631e83650526 0x35ba0d4c5470351 0xe1422d429386d6))) (q (q (w 0xa3c14b85c70f6a 0x123430081b8859f 0xd742e280c685af 0x1d0a063c4f309da) (w 0x124449b88f11556 0x2c7c03f8bb885b3 0x226400642db83c2 0x4763208c3f023a)) (q (w 0x11e16d8415008d 0x1d214dc1e10535 0x784032829b04a2 0xabc1534075840e) (w 0x1714229861e84a3 0x27c42f885d30a22 0xb76696883c85b7 0x93a16fc26b051d)))) (q (q (q (w 0x27a127c05d00c6 0xb8609b806d038e 0x139436381090d9d 0x14d43e641098ba6) (w 0xc063b68c6285f7 0x24d45988a970215 0xe64062410b8602 0x316030805b1772)) (q (w 0x49c30a818d0115 0x116a0f7c1ef1702 0x2d44e9430192d6 0xbe188802e8607) (w 0xa4a183c7b50f91 0xc1a149c16b00c2 0x10c0cb430d85a6 0xc661e381908623))) (q (q (w 0x2ab430480210401 0x8624888f105b2 0xc62007c4d9001d 0x12441438aad165a) (w 0x17ea143c2ed11e2 0x3a16cc299106a 0x5b2007c5d70c92 0x17c3aa431980e2)) (q (w 0x192c12b405980b2 0x3134166809c80bf 0x85610a809d826e 0x70e0e181d31841) (w 0x12212bcd3d1999 0x105c617415f82be 0x404460800c859b 0x204405811f0986))))) (q (q (q (q (w 0x279c09b89f1062e 0xc9626181268203 0xfc219ac1370106 0x1f8c0ff800d01de) (w 0x7fe09c830f13ce 0xcfe13f8d970501 0xada109c2610425 0xa9415081d704de)) (q (w 0xd162ab817c856f 0x72c1c1818905b5 0x4dc4058de3054e 0xa9e26285f10bba) (w 0x153c11883ff1381 0x13141538b310fae 0x4c423288d30be2 0xfe406e42a7890e))) (q (q (w 0x1d642578c4915ce 0x119443a82db8426 0x1154553848f0912 0xd2e09880bd054e) (w 0x1884371852f0689 0x1da438f80030f0e 0xd1643a813109aa 0x202c1aac6131629)) (q (w 0xffc4b387d703ae 0x21d422a8aa707f2 0xc8c232866b068a 0xcbc243834b063a) (w 0x2a9c24784890996 0xa9e153862308aa 0xa9c1a2c4651195 0xb640ec8a0a854f)))) (q (q (q (w 0x1121a5c71f0d1e 0x211a035c06b00da 0x2a0404f435788ca 0x4dc20a806f0e3e) (w 0x13543fc87d70ed2 0xf641fc87951aba 0x25d449b81be86b3 0x1684139871710f6)) (q (w 0x1b8c39980dd12ce 0x84c24784891206 0x4c467082eb017a 0x279c1ac427384be) (w 0xd6645f813104e6 0x24dc07481bf10f5 0x1e5c3c786b70d1e 0xbac1988a9b0b16))) (q (q (w 0xc6c18f8131017a 0x1e4c0ee853686b7 0xc7c1ad88e90de2 0x34ac14641dd8636) (w 0xfe443f835b8dc6 0x1314598854f03ba 0x22fc2f88359063e 0x2f4098846511a6)) (q (w 0x20d424784890bfe 0x776153835704be 0xb6e247848905b5 0x14bc347890b0111) (w 0x13540be87690eba 0x28020bec55107f2 0x25d441b82850046 0x34ac3c3871706af))))))) (q (q (q (q (q (q (w 0xc8c0be89030dc6 0x121c553883f05b6 0x2f441a848f0912 0xb6a0bec0250262) (w 0xb6e1908131017a 0x5f641a817d154e 0x5f445f82db108d 0xa9c22a81dd106a)) (q (w 0x2b9c1fd86e482fb 0x7761908c49069a 0x7620bec17d0689 0x1e2a153c71f0d1e) (w 0x1e5429f861f0b7a 0x21d445f896707b2 0x73a16dc2eb05c6 0x5ee5188bb302f6))) (q (q (w 0x176422d84dd1629 0x5ec45a83831686 0x115436c872706f2 0x22fc2478489090e) (w 0xdfa0bdc25f10ea 0x18ac57387bf03f2 0x5ec0e7c3210abe 0xb8c17589e705b6)) (q (w 0x4c4670821301ae 0x123c0be8465017a 0xc8412f84870912 0x77651881dc82f7) (w 0x211c0bd8c6111a5 0x5ee243817d08ca 0x2daa0fcc5c10c3d 0xb6e3eb85390352)))) (q (q (q (w 0x2763fc809d0fad 0x1c5c19d8bbb042e 0x240c4b38d2b06ae 0x21d445f848f0912) (w 0xf721a2cb7b017a 0x1da43bc87bf1696 0x1f5c1708b70869b 0x22d41fd81890ff2)) (q (w 0xd363b4834d09aa 0xd660c380a10145 0xe462f867f01c2 0xa9c07481f91162) (w 0x1c41a686b70006 0xd141ec87950a7e 0xc7419189e716f6 0xa6443a88bf08aa))) (q (q (w 0x4c405e801111a6 0x5ec0be848708ca 0x34ac1ab8684854f 0xd7e24784891206) (w 0x167c1fd854f1891 0x1c7c19c82170466 0x2dec3ca834d0a7e 0xf64098857f13ce)) (q (w 0x1a24373801111a6 0x22fc1af875905d6 0x84c00888d310ea 0x119409880bd054e) (w 0x272119c17b02fa 0x2765bd8217043a 0xdf44b5853f00e1 0x284222835d0742))))) (q (q (q (q (w 0xe40df80e11002 0x24dc4aa80e90096 0x34bc38b871912ea 0x11544f38b7b013a) (w 0x1aac05e8131117e 0x22fc24784871206 0x272050c29910ea 0xfec16d409d93ce)) (q (w 0x27c4050855f1892 0x4c4153823303ee 0x11940bd801111a6 0x7d2050c17d090e) (w 0x14e430f8b6b0b7a 0x9d20bdc1f713e2 0x77428d417d817a 0x122469589670efa))) (q (q (w 0x15fc43a88bf091e 0x5f417282eb04be 0x1c5404e833883bb 0x1dec28d8bb311da) (w 0xc840ee81cf0dc6 0x211c467825f11a6 0x21d445f848f0912 0x27605081310afe)) (q (w 0x2b9c1fd82eb0dc9 0xd7c2ad8c490eb2 0x8543eb41cf8426 0x317a0eecb7b0ff2) (w 0xc0fc86a706b2 0x2e5c3b4804d00a2 0x1c40ee83fb09aa 0xd141ec87950a7e)))) (q (q (q (w 0x115418e89e716f6 0xa64243813110ea 0x27405e801111a6 0x1d64695877c8007) (w 0x22fc00181cf0a36 0x284098857f10ea 0x27405e801111a6 0x1e52001c48702f6)) (q (w 0x33841ec82e30546 0xcbc24389e704e6 0x232c43a88bf0996 0x240a008c25f0006) (w 0x97c247848906b6 0xb8c0a887aa813b 0x1f5c5a084f30462 0xcbc309854506c6))) (q (q (w 0x2741ec87951196 0x121c12f89e7017a 0x232c43a88bf0996 0x13142f880f88143) (w 0xe0c0c488f881f3 0x28442384c501f2 0x28600184cb065e 0x46050831f0021)) (q (w 0x4442385f10c15 0x4624380a103ee 0x34ac4b3887f0b11 0xbac190848f0912) (w 0x87c2ac40a185ca 0x22fc190817d0142 0x171c62f40a190ea 0x32fc0c08b150faa)))))) (q (q (q (q (q (w 0x211c4f385dd04b2 0x44469866b0142 0x232c265832f090e 0xe23281310006) (w 0x115403440118126 0x2232001c0110006 0x234424880118032 0xe232800300d3)) (q (w 0x2f412f85fb0519 0x80c28940a181ae 0x5ee15b88b081f3 0xc62008c5ff0021) (w 0x1194008417d8a86 0x22e400640118922 0xe0c27284dd0712 0x24f410882590cd6))) (q (q (w 0x22d4265832f1822 0x73e243801111a2 0x279c4158aa90019 0x28a0fbc3830bb2) (w 0x454038811701da 0x4dc3ca853f00de 0x32038c42113ce 0x84e29c882b1816)) (q (w 0x23440e781f71169 0x17c408541cf8022 0x9cc0e08a0a8217 0x122409886e3013a) (w 0x270204ec0bd091e 0x211c04e83f90aa6 0x90c09884c50216 0x4446884f5065e)))) (q (q (q (w 0x13c4698517045a 0x1c0e7888d1196 0x13e45f88750006 0x2761b1817d1bbd) (w 0x95c1ef8a310111 0x1c5438b890b12ea 0x1e541ec890302c6 0x4c42438539013a)) (q (w 0x234c4f38b7b017a 0x21d4244848f119e 0x1c44681cf117e 0x13c001801111a2) (w 0x4c275400388ca 0x14e448085bd185e 0xc5c0d440118c9e 0x2e644d48b768027))) (q (q (w 0x2eb42be859a809f 0x4dc20d806f0a76 0x22626281ee80df 0x331204ecb5b066d) (w 0x604610410b82ca 0x58e17382a103ea 0x119400184611155 0x215424888608007)) (q (w 0xc9c347833e82cb 0x97c26a8c490ed2 0x23a4171829a82fb 0x73e17887fe8353) (w 0x5f20fbc465000d 0x2c54022417d8aa2 0x20406681d4842b 0x7543d08acc843b))))) (q (q (q (q (w 0xa842e0826f0302 0x2e2210fc207128e 0x6c17a80e9164a 0x23a4549815903be) (w 0x8c638386c3017a 0x21ec0eb80170089 0x242c05f8b890dbe 0x8c437586f111da)) (q (w 0xd5409c825f0aa2 0xffc37187330fae 0x22fc42f817d07f2 0x232c05e85ff10ea) (w 0x2c540c289fe817f 0x24f42bb83f303ea 0x4e460884e509ba 0x184c590821482fb))) (q (q (w 0x4bc3eb801303c2 0x279c0be88b5017e 0x1224001885f0272 0x22ac0fb888d091e) (w 0x211a05fc62308ca 0x217c24380bf043e 0x87205fc4650006 0x78459983c505c2)) (q (w 0xfdc1ff87d70ff2 0x1b410a417d8272 0x2c545338794830b 0x184c0a189e7042b) (w 0x2f410eca4f0fae 0x87e45588cb111a 0x7dc001885f017e 0xc3c243827d08ca)))) (q (q (q (w 0x2fe001846510be 0x121c05f8c1911a5 0x1a4232800310be 0x94a001c4651156) (w 0x50c66b40698272 0x118400140bf8616 0x7de09c8a668007 0x135c3b48b0f0235)) (q (w 0x2fc5e881d48237 0x1fe402380ed019a 0x5f408d812f0fae 0x21d4001813913ce) (w 0x117444688ab1196 0x4bc0fb87d6817f 0xc0be84c30236 0x117444688cb10ea))) (q (q (w 0x2fe05f8b671156 0x81c2ee81c300d1 0x2fe05f8069908e 0xd22066cb0f029d) (w 0x4bc08dc7d703c2 0x3360668b26829f 0x4e406683ff0235 0xb8c0a787c105c6)) (q (w 0x4e422e888d0f82 0x234400186230cc6 0x46e45588cb017e 0xffc3eb81e11665) (w 0x22341e080cd07ee 0x33600188cb08ba 0xf040d88059008d 0x334095812f0fae)))))))) (q (q (q (q (q (q (q (w 0x175445580bf11a2 0x22a02cc11b11a6 0x2e0409388f9008e 0xf0426283831172) (w 0x234c1e0824f0272 0x11e034811b00b2 0x295418781ed166d 0x300202cc047065e)) (q (w 0x2c3c43d40bf933a 0x2a6c43a80cd89a6 0xba445a8ca905e2 0x39c46985e7017e) (w 0x22fc46880031156 0xcca08dc45d111a 0x46c09781dd097a 0x4e402c80471156))) (q (q (w 0x3360668a9a8237 0x22fc06683271601 0x2fc17882e910ea 0x22ac07388d30bce) (w 0x33644688d10006 0x77421b84bd08b5 0x11741c180cd025e 0x11c455811b0bb2)) (q (w 0xbc454d404780b2 0x1174446405985d2 0x11e0348047017a 0x4c400183211619) (w 0x35c1a54069817a 0xcb429a8769161e 0x752066c0bd0262 0x29cc1fb82e1044a)))) (q (q (q (w 0x131458784d700d6 0x35c16c406b826e 0x28943b4871f0b42 0xbac5da411b8262) (w 0x46c050831b063e 0x234c098887500d6 0x22fc46580cd0fae 0x1a406687f90006)) (q (w 0x22fc0018007111a 0x22ac023885f1196 0x24dc3af853480d7 0x38400080a500ae) (w 0x601c86950cfe 0x25d449b81bf0a55 0xe400087870e2e 0x2f409888db01d2))) (q (q (w 0x2c3c49b852a8003 0xb8440540578ebe 0x14d426b87d707ee 0x3a401c804b00ae) (w 0xc22a84c511b6 0x446980bd10ea 0x232c0358007111a 0x21d445f800308aa)) (q (w 0x22ac023885f0262 0xe609888da8003 0x3a4026805709a5 0x11544f381dd0072) (w 0x2f409888750006 0x234c0348d2d11a2 0x223469688d1119e 0x22ac000885f08ba))))) (q (q (q (q (w 0x1c10f4001808e 0x65a01cc00110be 0x1ec2bd8c5f1822 0x31ec11e826f0106) (w 0x289c0cc834910e6 0x198c3e082e30286 0xc43eb803911a2 0x232c001888d017a)) (q (w 0x442f80071156 0x32640c9893c8073 0x8f40cf876500f6 0x50c0cc834313de) (w 0x942023c4c50baa 0x11c0f780c50706 0x1f041718143098a 0x1f5c01c870511a2))) (q (q (w 0x1c44680bd0062 0x4455800310be 0x4dc10a40399196 0x34b4468861313ce) (w 0x22ac05e80310fae 0x223400080031196 0x24c201cc039000e 0x6641a140478baa)) (q (w 0x15e35b83be809b 0x51404f8b1f0309 0x1f5c025842104aa 0x4e405e8d4f01d2) (w 0x694100405780ae 0x110c22386030b62 0x2f44ba893711e2 0x136026885e80d3)))) (q (q (q (w 0x153c11a81fb0c55 0x5440b681110342 0x5146ef816f0096 0x229c1388b1518be) (w 0x1a436687b7009a 0x179c2bf88bf0006 0x39c46981ff11a2 0x2ccc0768139163e)) (q (w 0x1f5c210885f04aa 0xbc41718057025e 0x7fc46887c105d2 0x223445580390002) (w 0x1c2026c85f000e 0x40402bc33516ce 0x9e2034c04f0fae 0x16c42138ac502a2))) (q (q (w 0xc4ba89370886 0x15c3eb4003817a 0x1a417186af1a9e 0x15e05e8d2d11a2) (w 0x234402b85390005 0x1c446804d1a5a 0x118400088ab0072 0xe03180348003)) (q (w 0x32ea01ac25d0549 0x17e44394039840a 0x220a023c047166e 0x8c0ac404d93be) (w 0x6232800080af 0x20d412f81a70501 0x18e28b81770532 0x141426880d706f1)))))) (q (q (q (q (q (w 0x18c375876f1216 0x154428b80590e42 0x18e2f380bf1952 0x1a641c82dd1091) (w 0x1ae4428d2d116d 0x3252038c18d024d 0x27e00088d1000e 0x2274469818f0125)) (q (w 0x7f2050c8cb0002 0x1acc478890b0f26 0x2962f386af0d5a 0xa1409a822105ad) (w 0x280401d802301d2 0xb0422280d512ce 0x1bac39f878d0ec2 0x6543a087a70d5a))) (q (q (w 0x1af421480bd0bce 0x36c42382070dba 0x644468495091a 0x444e88d30bfe) (w 0xee42f8875117e 0x242c16083291a19 0x11e43d887a70d1e 0x2fe36e870d0bce)) (q (w 0xd0c15281ab17b1 0x2bac1ae82e30542 0x1cfc398844504ba 0xa7c3db84f706ee) (w 0x81c01d8cb1032a 0x179c43a80db108e 0x227421480bd11a6 0x6444681470002)))) (q (q (q (w 0xee455885f0bfe 0xec062c3750329 0x227400c888d0852 0x234c2f385ff0002) (w 0x29346bd874c8077 0x6242ed8ac306f6 0x1ca406d8847040e 0x179c45f88750e66)) (q (w 0x10a445a84e511a6 0x22742ff8019111a 0x92c42340cd8002 0x26f422b80db06e6) (w 0x3342ab8ba90f72 0x13944468429092a 0x17fc000889d0032 0xec45a88cb11a6))) (q (q (w 0x232c04f885f0142 0xec24680928077 0x154545403b813e 0xb440dc81350f2e) (w 0x7140e0821b02e6 0xe9c28b80bf014a 0x263a050c6dd0d7a 0x111409a8a0102aa)) (q (w 0x2b7c35a898505a2 0x10a405e86f10de6 0x29636e86bd074e 0xa14131815514c5) (w 0x28430080a504fe 0x36406d818f0a2e 0x12542468733017a 0x223421480c50143))))) (q (q (q (q (w 0x227445f88750032 0x234c2f385ff0002 0x37a2052c8cb116a 0x1ef416081cf193e) (w 0xdec3a987510d1e 0x13d446988bf10ea 0x444e8429017a 0x64446848d092a)) (q (w 0x176c29640bf8bfe 0x36c3dc8847137a 0x2fc1ec85571752 0x64272888d0852) (w 0x234c2ff8001113a 0x27c01d80a51196 0x2962ff80188077 0x117c45881570c89))) (q (q (w 0x23bc22c828501ba 0xe9c37180bd05da 0x6b43a6837a817f 0x227421480bd117e) (w 0x2dd2066c88d0002 0x98406e88e112a6 0x14cc39488b11852 0x352437180bf019a)) (q (w 0x2f42148495091a 0x22fc43a80a5111a 0x227446982ed0bce 0x232c01d809f0002) (w 0x115c0118d00819b 0x2f42148837050a 0x1ee44de8019111a 0x155c6378ba90f6e)))) (q (q (q (w 0x17fc17680cd0746 0x234c465803b013e 0x2232011c001113a 0x2f8c122403b945a) (w 0x242c3d7860705e2 0x10a4221873f130a 0x21d4052888d017a 0x232c0118001113a)) (q (w 0x336469809f0bce 0x28a206ec0a5013d 0x37444680bd0852 0x444e80cd0a62) (w 0x27c2f388cb0046 0x1ae407540cd91a6 0xb5406d83290e12 0x1ba406a88e1193e))) (q (q (w 0x10bc2f387a71216 0x1e12070c001113a 0x3ae48588e1193e 0x234c2f380e10c0d) (w 0x36c075873e81c3 0x29444680bd0886 0x10bc07082e905e2 0x444e88bf019a)) (q (w 0x336469809f0046 0x1eb44a580a50075 0x1cfa01dc001113a 0x286a052c44309b6) (w 0x27c06682ed0076 0x412011c8d30046 0x23400c403b8002 0x11bc000889d116a))))))) (q (q (q (q (q (q (w 0xf5a00cc0010996 0xa2a039c0730a92 0xcc12340cd8ba6 0x1bec1b188bb146a) (w 0x19340a980cd09ca 0x174c01d80191156 0x6642f8023116a 0xce00080dd1bb5)) (q (w 0x193460e8c991331 0x6427a80331156 0x24a00cc02310be 0x33600c809f1a5a) (w 0x5c045864519cd 0x65c0d787551666 0x185449a820f0086 0x22fc43a8de30b82))) (q (q (w 0x49c2eb812301da 0x1ca045c0db108e 0x7543aa879506d6 0x139437d8c97181a) (w 0x3b407880a70116 0x36c0918a73108e 0x22ac01184b90276 0x121c2468495019a)) (q (w 0x223400a801913be 0x66000889d000e 0x2e5407783f11921 0x2232011c13904aa) (w 0x9541a140738016 0xd0c5af88d28117 0x26143d7813900be 0x223400a84910242)))) (q (q (q (w 0x22740f6820701ba 0x217c01d80190002 0x11c427c8a3080bf 0x234c26485e71752) (w 0x47c0408a171672 0x2ccc07683f10246 0x1f5c2108255027a 0x1ebc6a781cf0582)) (q (w 0x1adc347890b0ebe 0x1d2439f8937130a 0x223405e80150242 0x21d445a805f01ba) (w 0x2274265885f0032 0xbc4075405f8002 0x4843e0873f05d2 0xebc46980dd111a))) (q (q (w 0x22fc02f808d11a2 0x217c00c8001113a 0x1e5202fc03b0532 0x19840b487e51266) (w 0xcf455e80228103 0x250c27d8081172a 0x22ac00c8661083a 0x8e42f803b00be)) (q (w 0x6b438e81d90585 0x1abc35a89750cf2 0x202a01dc2ed01d2 0xd5c357405f8962) (w 0x25e2040c0bd01d2 0x204322801b003a 0xe9c21480bd05da 0x2be200dc9df092a))))) (q (q (q (q (w 0x45c28381f103d6 0x2ccc1ce80ed0a86 0x1b41268b3f081e 0x25d43c0401d9016) (w 0x96c11387170476 0x144531867d1536 0xb8402f405185da 0x17e3eb841d03ba)) (q (w 0x65c54d81d70a45 0x14c15081bb14c6 0x1f5c501805f0486 0x36401d804b00a2) (w 0x15fc45f887501aa 0x227400c841d065e 0xcc455813b0002 0xc741918275108e))) (q (q (w 0x8c04f82ed0eb2 0x107400e403b91a6 0x119c44689df090e 0xec09687d70276) (w 0x8c01988ab0032 0x14ec3fe401d813e 0x277c243801d0f46 0x1f5c20e8467111a)) (q (w 0x22ac04f803b025a 0x7601180190066 0x227425c800f1ba1 0xcc45580190002) (w 0x2f4039401d803a 0x285a00cc019003a 0x765258a5d03a6 0xa1a011c9bf0c49)))) (q (q (q (w 0x1a343af81fb0446 0xbb4248813f1442 0x1ec63d4033802a 0x14629781ac8077) (w 0x6ca007c4b9001d 0x26b42f1405f82aa 0x80c23580738ba2 0x14c0aa8b8e80f7)) (q (w 0x36406f85610cfa 0x21a040c51701aa 0x1c6438e8955127e 0x258401c408d9322) (w 0x11b400c40399142 0xfe01f889e813f 0x29e32982050039 0x2142066c46b0031))) (q (q (w 0x54066888f014e 0x29e0008019007e 0x289c3ae8c3b02c1 0x36c5aa82b50e82) (w 0x9416585170ca6 0x26e675809a81bb 0x3740a585cb1832 0x223c44188510ca6)) (q (w 0xfc00a80a7019a 0x29e24280010032 0x239206ec4090019 0x2cc239887f0f7e) (w 0x270406c808101ca 0x8b428b81310aa2 0xd443a882828103 0x8b424b8081069e)))))) (q (q (q (q (q (w 0x80c0b140818a2e 0x223c06d8b550ba2 0x6401f8015019a 0x153c6b240b38002) (w 0x14bc4c88bc90e36 0x8b4493890705c6 0x18ec04d40df8c76 0x2d540a585d101be)) (q (w 0x2cc28b80db0102 0x9416580a70262 0x540668883111e 0x2060008019007e) (w 0x401f8015103d 0x6423680190102 0x26e323801c8103 0x7ec11486d30391))) (q (q (w 0x216c19d80d901aa 0x4c43b4871f0d1e 0x1e22053c0db05da 0x21c266819d01c6) (w 0x24fc3b0860701b2 0x1adc34788f10f26 0x1efc3db87bb0f7a 0x224a043c5e71962)) (q (w 0x1ac45140df8432 0x1d7c0d482fa80d7 0x143a489370d1e 0x15a070c0190002) (w 0x31bc02c8ac50d82 0x225c01c85511952 0x400c8025112a 0x111c2d487c104be)))) (q (q (q (w 0x124405e80e10e86 0x404080cd1102 0x1f34097819a8073 0x15e248855100ea) (w 0x174402b8cbb1141 0x225404080391076 0x33444080bd004a 0xe600c8001000a)) (q (w 0x27bc0e681d11841 0x18c41d85d100af 0xb8c0a183531142 0xe401887c10f9a) (w 0x214c05e8491000a 0x224c44b88951102 0x20400c80250002 0x2dc00e4039819a))) (q (q (w 0x221442b818f040a 0x1d43e5401d804a 0x28143de893f1876 0x36c41c807b0bce) (w 0x1f6a00ec01d10a2 0x81404d884b00ea 0xb9c08582bc80b3 0x20cc43180638406)) (q (w 0x24dc3af853500b2 0x36c0c781210922 0x2040668019003a 0x15c3e5401d8072) (w 0x1d04171875d1876 0x145c4328887010e 0x174415a8073110a 0x9442880db1072))))) (q (q (q (q (w 0x28d4263851480af 0x2cdc11e824915f6 0x212c3e285cb0c8e 0x9246104059804a) (w 0xd0c32387db047a 0x1642e882b5068e 0x326431840598272 0x91c07685bd023e)) (q (w 0xd8c15780610146 0xdcc220800d022a 0x1cfc475842908ae 0x1ce01281b10242) (w 0x3456283631421 0x2524173844104ba 0x1a8c0d880730bc2 0x20cc43187c70ba2))) (q (q (w 0xc4171868f00b2 0x48424887c10e92 0x15c06d818f017a 0x20400c8025003a) (w 0x37a200ec039019a 0x15e2f38429018a 0x191400b82b9155d 0x12340ca8375074e)) (q (w 0x10a4452886d092a 0x179c06d883d040a 0x228c05280251146 0x1662148699004a) (w 0x174402c80950bc5 0x16610280db107a 0x28422187410e7d 0x145c21485e7018a)))) (q (q (q (w 0x1cc04a8cc280e7 0x16406d883d056a 0x229444188550d32 0xe400e88a310da) (w 0x3340408019004a 0x1f2c0e3815e803b 0xa840c08c21036a 0x12c41c85d10406)) (q (w 0x2194443838d01b6 0x4c420880cd1a5a 0xe600c808105da 0x17fc31186690bc5) (w 0x12c05380988097 0x2e42e88131065e 0x36c41c82030072 0x17fc035888710ca))) (q (q (w 0x33400080df004a 0x64040801d1a5a 0x4c44438865011a 0x7406f82ed1a5a) (w 0xe60008081019a 0x12e45780630031 0x10a42f380c5017d 0x1664ef848d092a)) (q (w 0x18e6a480d514c5 0x10543a680510ff9 0xf641ba800d08ae 0x1f3c09b81b100c6) (w 0x145c02780d9058e 0x164457804b045a 0x121c06d883d0ba2 0x220c34c842913be))))))))) (q (q (q (q (q (q (q (q (w 0x1ac01c886d114a 0x64012800101be 0x7417680cd0bfe 0xecc242801d8102) (w 0x33404085ff1152 0x1e9a00ec09f003a 0x145a9403989b6 0x6400e800110a6)) (q (w 0x40668880800b 0x1423680de8097 0x10fc0008019007e 0x1bc00640058096) (w 0x12e4bb80f30962 0x15fc17c800b10a1 0x62028c019003a 0x218a02cc01d05e6))) (q (q (w 0x36c07a883301f2 0x1400a801d10aa 0x27c00c805100b2 0x1744101803480b3) (w 0x1cfc41984fd0f32 0x110c53780db06da 0x59442a88570bce 0x190c32d865d10c6)) (q (w 0x5421480bd00b2 0x940008051003e 0xd6002801d0032 0x20e202cc0db0009) (w 0x6413b8059019a 0xd449c801480c7 0x18c04f806f800a 0x20e2031c01904ee)))) (q (q (q (w 0x196c03780db0016 0x64002801d00c6 0x2e005889080df 0x1ce012846b00d5) (w 0x19f413880170145 0x364162817b054a 0x334443886501aa 0x80c2e88d2d072e)) (q (w 0xd403780b3000a 0xdd442140178032 0x10a4246801b0ab6 0x22942358883009a) (w 0xd4039801710da 0x64031865b0c9e 0x5e0598005003a 0x1941708a031841))) (q (q (w 0x5c09580ff0842 0x74031865b006a 0x6403782030ba2 0x22bc6968a48802f) (w 0x190c32d80171566 0x15fc00c803500c6 0xbe451e4017803a 0x1400e857f0032)) (q (w 0xd617c8bca8037 0x402c8b5500d1 0x6423680cd0036 0x19f40a684688037) (w 0x3642498645074e 0x2e0c271805f01aa 0x1cea026c13105da 0x100c17482f10cf6))))) (q (q (q (q (w 0x15742ad87c10786 0x179c51485af025e 0x2f401e849106da 0x213442880150852) (w 0x94000827b10ae 0xbe400280cd0c46 0xf600c801d0afe 0x75c34684870021)) (q (w 0x13444788b116b2 0x33400c888710ca 0x742bf81310066 0xf418e8005002e) (w 0x16ac2f680288023 0x53404e8975127e 0x11a400887170e3a 0x2194443805f0cfa))) (q (q (w 0x15fc01980d901aa 0xf409880cd003a 0x5b2008c005002e 0x5240c1836b0fba) (w 0x3354311801105c6 0x221c432804d111e 0x4c401980cd004a 0xf400b801d0afe)) (q (w 0xd2008c019000a 0x4400c801d0afe 0x1f4432d804a8053 0x7400c802500d6) (w 0x13c00f80cd0c46 0xa41768867090e 0x6200fc015017a 0xce00880cd1052)))) (q (q (q (w 0x7e00b8005003e 0x8e2ad83750045 0x219c24684951bc1 0xd600a80bd05da) (w 0x2b7c22b84ff1751 0x1bc4475890b053e 0x14c0aa82850dd6 0x10a42f38023006a)) (q (w 0x5c00a80bd05da 0x140198029003e 0x7c236886c803f 0x4600880190c32) (w 0xe3c0b680610741 0x4546ef8363049a 0x148407b800d0fca 0x6c00b80250002))) (q (q (w 0x7421080190c86 0x1adc6a787c70003 0x2f400b81210e92 0xbe4008886300a2) (w 0x1400c801d0afe 0x742bf82f91796 0x44005401f8032 0x2ebc0de400b803a)) (q (w 0x377c3c581e50b7a 0x174400b80010fca 0x1484006801f065e 0x6c00c864301ee) (w 0x2e0058001803a 0x34b400889d50031 0x2c00f8005002a 0x105406e40018002)))))) (q (q (q (q (q (w 0x16141f98324800b 0xbf4109400b9822 0x8bc1ff80908023 0x28a00bc055025e) (w 0x4f412a8113163e 0x28c02d807e8033 0x14439801b963e 0x662108018803b)) (q (w 0x64200dc0050035 0x74c0ea401f877a 0xa619581d48047 0x2a2019c57309d9) (w 0x40c382370b46 0xf662284ec806b 0xba003c46b000d 0x12e00087b30b8a))) (q (q (w 0x1240f381e90065 0x41a019c00102f2 0x130c180404d80b6 0x16d42a280c9001a) (w 0x159c5a08c3d0b9a 0x405789e7062a 0x4341068028809f 0x141fa808311fa)) (q (w 0x12b4009813706fa 0x1940bc89e702ea 0x1b1459740058002 0x28a009c0d71a9e) (w 0x416986d1004e 0x7b40db80490082 0x9e00081790416 0x6a014c0010195)))) (q (q (q (w 0x21cc00089e7015e 0x4a014c13d0052 0x123c244812f0182 0x12401980228027) (w 0xc34147805d04d6 0x4105817905a6 0x14e418a82cc8047 0x2234243849111a2)) (q (w 0x1060008179000e 0x24dc47889c5018d 0xc8458040518002 0x15cc65640538262) (w 0xb4c1058059852e 0x22342f3805310be 0x232c0208179000e 0x104512405b8002))) (q (q (w 0x2ecc5da405f9196 0xb8c45a80510b56 0x5e445f80210212 0x22344788b2d1196) (w 0x23c40ed8001000e 0x1d7c587871f0e02 0x104098805f0ed2 0x234c003888d1196)) (q (w 0x170c13c402180b6 0x2274020c539185e 0x217c010801511a2 0x1c4468179004e) (w 0x132010c0011196 0x1f5c120807d16f6 0x59c051822b16d6 0x183414785df0162))))) (q (q (q (q (w 0x188430f81f90642 0xc543a288d31816 0x234444e88cf0a72 0x22342438491002a) (w 0x162013c001000e 0x120c148404d8002 0x9c5124059810a 0x20d4010832f0472)) (q (w 0x10f202dc8cb108e 0xb6459681db1416 0x2c3c38f88f101ae 0x17e09887690ebe) (w 0x22fc003888d00b6 0x841978239004e 0x16e42388cb106a 0x315c06b82d90539))) (q (q (w 0x1da4587871f0e02 0x4445a8177144a 0xc5409888bf111a 0x400388cf11a6) (w 0x16c00a88d1113a 0x22341978239004e 0x211c01088cb000e 0x9f44684011906a)) (q (w 0x1c44684870922 0x134c00c8dcc8043 0x36c44e80af1196 0x232c42f82d30042) (w 0x2b6431440198002 0x179c301860703c6 0x217c1698021117e 0x1d7c47888d11196)))) (q (q (q (w 0x4400c875d1216 0x41200cc001108e 0x217c00c88d301ce 0x217c18488cb0022) (w 0x2342008c8cb0022 0x19ac2438491009e 0x36c44e84cb0c46 0x1200cc007111a)) (q (w 0x5e40278613162a 0x46418040058002 0x2bc2db85c50b86 0x2c0446840218002) (w 0x6419687d7000a 0x15fc311866b02f2 0xc8406d889d0996 0x16000885f0262))) (q (q (w 0x2cc200cc57f0045 0x279c367800d0aea 0x25c006c0010be2 0xc5430f8acd0a8a) (w 0x54468889d0be2 0x1c44684870922 0x6400288d30afe 0x7d400640238002)) (q (w 0xc54262802113d6 0x223400a88d1113a 0x360008179000e 0x9e276852f1541) (w 0x131401385bd0c65 0x409881790baa 0x342ff866d0eea 0x15fc003888d0996))))))) (q (q (q (q (q (q (w 0x6400288d310be 0xf414a40238046 0x25ac2e385c308fe 0x131405783010562) (w 0x400181790baa 0x2c400685ff0eea 0x14469857f0046 0xe42380110032)) (q (w 0x34c58580c10b1d 0xdc4858955127e 0xc1c38a87190e3a 0xc8411c8c571316) (w 0x20d41978131045a 0x15fc45f8007111a 0x1600088470022 0x1a7c4aa87630025))) (q (q (w 0x1d3c03380170d3a 0x56c0d0400d890e 0xf6403c81c102e2 0x1b0c34d874f16ce) (w 0x23c5e7867300ce 0x1b5435080d70122 0xffc00685350ed2 0x1f5c0978055045e)) (q (w 0x2c405d80b50052 0xc54002885f043a 0x20d400a88d1113a 0x211c45f8007111a) (w 0x400180110afe 0x1417189ae801b 0x124442381310642 0xd22002c007111a)))) (q (q (q (w 0xb4c0b580a30076 0x4e0008137015e 0x8401584bd0039 0x4dc05782d30b7a) (w 0x4c52d80178002 0x574018889d0fae 0x179c003888d0922 0x442bf85ff0cc6)) (q (w 0x1442f84cb0c46 0xc0200cc003001a 0x13bc3cd8363162a 0x17142e380218002) (w 0x2bc16982950b76 0x24b445a40238002 0x4c3eb800b07fe 0x17fc33185e70046))) (q (q (w 0x4e426586230afe 0x2ac0f984ec8017 0x4c00b832b003a 0x4e4005812f0fae) (w 0x36c058889d015e 0x1442f82d30032 0x188c00685ff0cc6 0x442bf88470996)) (q (w 0x1b3a002c0010006 0xc040b385c700b2 0xc1c00484c5059e 0x175408e82390e8a) (w 0x54468889d062a 0x442bf8007111a 0x400288d30006 0x1b3c106817e8013))))) (q (q (q (q (w 0x4dc08a8c0300da 0x1b441fb87d71666 0x19b428c8535060e 0x132c197805f0472) (w 0x442bf8847117e 0x17fc00288d30006 0x1c44680090922 0x10dc010400b8002)) (q (w 0x5c16783410036 0x175426280af008e 0x1f5c3ba80010272 0x442bf88470062) (w 0x124400288d30006 0x217c003888d0012 0x843ba400d8016 0x16ec2e285c704da))) (q (q (w 0x211c00680b1052a 0x1314022400d8002 0x59c0b587750272 0x211c005885f001a) (w 0x16000800511a6 0xb4c42f81311041 0x24248800505c6 0xc0088007111a)) (q (w 0x307c16440038002 0x36c01f40058f16 0x20bc424400988ca 0x2e00180070012) (w 0x3600082ff05bd 0x119453c849100a5 0x42fb80ad0a26 0x4e02f8b928023)))) (q (q (q (w 0x4c42fb849107c2 0x2eba008c0db0022 0x400286cf0b7a 0xbe40088b12800b) (w 0x5e171804c8023 0x144c42585e71706 0x4cc0018179015a 0x400388390bfe)) (q (w 0x6e23280028033 0x13f419182670b65 0x323405a8b0905de 0x4945c181031602) (w 0x421481310bce 0x1ac402a87c4803b 0xd741cd80b1103a 0x190c00286f90096))) (q (q (w 0x20ec00e884b0b96 0x20cc09880190036 0x20e4420883f0266 0x9400382f90022) (w 0x400585ff0006 0x179c00b868a800b 0xc002881a8017 0xe743da83b4800b)) (q (w 0x46000817900ba 0xcc05482090d9d 0x40bc80110092 0x660008292802f) (w 0x2a00dc5f70005 0x4c406d803f0922 0x2a410481d48017 0x3400880490066)))))) (q (q (q (q (q (w 0x29e2006c00102f2 0x2b400d800b002e 0x14232857f02f2 0xfa005c0010006) (w 0x225c0094011802a 0x17dc008849101b6 0xc23281310016 0x4056800c8017)) (q (w 0x4e06d8894801b 0xc002857f0019 0x2c4188848801b 0xaa406840178006) (w 0x1c41c80051096 0xc012800b107e 0x2cb40e4401b802e 0x155438f88f10672))) (q (q (w 0x14645ea87690ebe 0x12443f98517045a 0xc0c5a240218262 0x2c3c35b893701b2) (w 0x8e09f87690ebe 0x124409884651076 0x188c01083fd07f2 0xc012883f0036)) (q (w 0x20e4420800d002e 0x2c41a8005000e 0x5e00080ae8017 0x54410b82b30345) (w 0xb4c09c804d0686 0x12442f38ad50576 0x5dc28b80db0012 0x4a004c0010bee)))) (q (q (q (w 0x26012800908ca 0x2c4c341846514f1 0xc00680010012 0x42004c00b000a) (w 0x9441f883b0552 0x14003883908ca 0xa002c0090006 0x212c00588330d06)) (q (w 0xe0008009000a 0xab2002c0010521 0x414a40098002 0x3600082688017) (w 0x59a009c00102b5 0x40b5401b8002 0x9e0008288804b 0x15ba014c0010625))) (q (q (w 0x42c8402b8002 0xce00082f68063 0x173a01bc00105a5 0x42ef403b8002) (w 0xfe00086ce807b 0x1eca023c0010f35 0x43fb40498002 0x13600080c28097)) (q (w 0x322027c0010609 0x40bc40538002 0x16e00080ce80b3 0x8da016c0010059) (w 0x415f405d8002 0x186000830c80bf 0x22aa000c001005d 0xc4d2800308ca))))) (q (q (q (q (w 0x23c45af8050805f 0x118401740518bce 0x18c236877480c7 0x1e8c022402f805e) (w 0xbc5fe884680c7 0x4464a40038006 0x16c05140119032 0x2f3c35b8b98805f)) (q (w 0x258c47280d90f7e 0x294c4588de90c06 0x266c191831d0072 0x179c062822d025a) (w 0x100448c405b8852 0x28a032c6030a62 0x17c006803d009a 0x16401a800300ba))) (q (q (w 0xaa446940358006 0x1194049403d9156 0x43c5ab81d4809b 0x16600680170146) (w 0x6c01282a5004e 0xc2ee800d0082 0x2b9a00dc8cb11a2 0x22d42a8822d005a)) (q (w 0x10601a80030096 0x1e9402980190fad 0x75c0f181df00b2 0x234422a8aa70066) (w 0xc02588b50a2e 0x232438a4033806a 0x22aa02cc0350a2e 0x10418e83230066)))) (q (q (q (w 0x1644c882e30036 0xb40068c5f02de 0xc02588b5006a 0x182a019c4610036) (w 0x844094800301fa 0x13140448c631932 0xd4025800d18d6 0x17c400d857f0006)) (q (w 0x6e468803311a6 0x12442f3802d13ed 0x22ac001804d0036 0x10609b80708067) (w 0x179c016833113b1 0x13400d84910066 0x332202cc0031156 0x30202ec2ef123e))) (q (q (w 0x54400980510d5e 0x4e01a8003005a 0x68402a80410fad 0x2a6c4e486c10026) (w 0xd422a8aa7005a 0x5bc18e832300b2 0x6c455849118be 0x34019804b009a)) (q (w 0x7c64040138006 0xc7402e8013162a 0xcc02c84910646 0xc026802d1156) (w 0x4e230801b0bce 0x15442308c8d1155 0x6c026802d0026 0x4e001804b116a)))))))) (q (q (q (q (q (w 0xfc02184830001 0xc025800d032e 0x3ec0054001806a 0x28c2418129004a) (w 0x5c000810f041e 0xc0068c6b04ca 0x31ac2628041098a 0xc01a804b001a)) (q (w 0x2a009c01311a6 0x4a005c02500a6 0xb8c002401388ca 0x4c44e40058162) (w 0x6e0148002802f 0x144ec401f802e 0xc00681250922 0x72002c0150bce))) (q (q (w 0x22d445f88ab0922 0x54001804b0532 0x11200ec01f0126 0x12403140298276) (w 0x4ec2db80470f16 0x128c37b802e8067 0x4ec001800d06c6 0xc006800a805f)) (q (w 0x83c3d181268017 0x9e013802b1bbe 0xb8c2978a4116ed 0x6400584f30fae) (w 0x66012836b00a6 0xa4173878b0f45 0x49c0e58310804b 0x2c01787a30052)))) (q (q (q (w 0xaac09d80350096 0xaac0138003001a 0x107409d8003001a 0x6401a400b8066) (w 0x2c01d80248033 0x179c00e88cb0032 0x7c04980150006 0x1c009846e8017)) (q (w 0x2c46988cb001e 0x1da005c01b0006 0x192007c0150922 0x1cbc02d80c500ae) (w 0xc7401c8a531162 0x179c007899b0646 0x10a4116802d0aa2 0x145c45f8875002a))) (q (q (w 0x12c00b8093116a 0x3e01a800b0006 0x12441fc83fd0045 0x5401682990042) (w 0x22fc02588b510ea 0xd40058003001e 0x2005c0170126 0x346358127041e)) (q (w 0x22ac25c813b0006 0x6c00788d30016 0x217c018889c8003 0x2e00080030532) (w 0x22a000c00110bd 0x4ac09787d7006e 0x2c4a188ab000a 0x223400180010012))))) (q (q (w 0x31ec11f4005800e 0xd0c150818b0086 0x13c01a803700c2 0xf40a08009001a) (w 0x115400880051196 0x12c45a8007111a 0x4311800b0006 0x1449a88d2800b)) (w 0xc00680010012 0x36 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),(R Z2033 u36 36),Z3178⟩,⟨⟨(R u79 Z334 79),Z4114,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3327⟩,⟨(R u78 Z705 78),Z1533,(R Z2615 u59 59),Z3579⟩,⟨Z967,(R u100 Z1798 100),Z2862,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1192,(R u100 Z2056 100),(R Z3210 u122 122)⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,(R (R Z1388 u75 75) u95 95),(R u78 Z2365 78),Z3399⟩,⟨(R u79 (R Z772 u75 75) 79),Z1560,(R u37 (R u21 Z2716 21) 37),Z3620⟩,⟨(R Z1010 u28 28),(R (R u100 Z1867 100) u116 116),Z2909,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,(R (R Z2138 u44 44) u58 58),Z3294⟩,⟨⟨(R Z484 u14 14),(R Z4157 u60 60),(R Z484 u14 14),(R Z484 u14 14)⟩,(R Z1441 u76 76),Z2425,Z3491⟩,⟨(R u79 Z813 79),Z1650,Z2794,Z3708⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2941 121),Z3898⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4077,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1242 57),(R u108 (R u100 Z2254 100) 108),Z3310⟩,⟨(R (R u11 Z538 11) u15 15),(R Z1496 u95 95),Z2488,Z3525⟩,⟨Z923,(R u100 Z1749 100),Z2829,Z3760⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R u108 Z3097 108),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),(R u100 Z2044 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4119,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1325,Z2330,Z3334⟩,⟨(R u78 Z709 78),Z1539,Z2639,Z3608⟩,⟨Z971,Z1808,(R Z2883 u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1197,(R u57 Z2067 57),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1392 u75 75) u95 95),(R u78 Z2373 78),Z3428⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),(R Z1574 u15 15),(R u101 (R u85 Z2742 85) 101),Z3645⟩,⟨(R Z1015 u28 28),(R u101 Z1889 101),(R u57 Z2924 57),Z3874⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4063,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1222,(R u108 Z2144 108),Z3298⟩,⟨⟨(R u78 Z502 78),Z4161,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1447,Z2429,Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1656 u95 95),(R u114 Z2798 114),Z3715⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),Z3905⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4083,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u121 Z1265 121),(R u108 Z2261 108),Z3314⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1507,(R u114 Z2586 114),Z3557⟩,⟨(R u114 Z928 114),(R u100 Z1753 100),Z2840,Z3764⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u57 Z3111 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R u100 Z2048 100),Z3194⟩,⟨⟨Z379,Z4123,Z379,Z379⟩,(R Z1337 u122 122),Z2341,Z3341⟩,⟨(R u78 Z718 78),(R u78 Z1543 78),(R Z2644 u116 116),Z3612⟩,⟨Z982,(R u100 Z1845 100),Z2889,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,(R u57 Z2080 57),(R Z3259 u95 95)⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,Z1424,(R u79 Z2412 79),Z3434⟩,⟨(R u12 Z796 12),Z1608,Z2767,Z3663⟩,⟨Z1026,(R u101 Z1894 101),(R u57 Z2928 57),Z3879⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4068,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1226,(R u108 Z2156 108),Z3302⟩,⟨⟨(R Z509 u76 76),(R Z4165 u60 60),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u21 Z1456 21),(R (R Z2457 u44 44) u47 47),Z3512⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2811,Z3722⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z3029 121),Z3911⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4095,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1277 121),Z2276,Z3318⟩,⟨(R u79 (R u78 Z648 78) 79),Z1518,(R (R u114 Z2592 114) u122 122),Z3568⟩,⟨Z941,(R u114 Z1758 114),Z2850,Z3786⟩,⟨(R u85 Z1111 85),(R u101 Z1999 101),(R u121 Z3132 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1187,Z2052,(R Z3205 u122 122)⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,Z1341,(R Z2354 u14 14),Z3378⟩,⟨(R u78 Z722 78),Z1548,(R (R (R Z2668 u36 36) u50 50) u60 60),Z3616⟩,⟨Z989,(R u108 (R u100 Z1853 100) 108),Z2901,Z3833⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4054,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1214,(R u121 Z2106 121),(R Z3263 u95 95)⟩,⟨⟨(R u12 Z473 12),Z4153,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1431,(R u79 Z2418 79),Z3443⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1631 u28 28) u64 64),(R u114 Z2790 114),Z3670⟩,⟨(R Z1038 u116 116),(R u101 Z1901 101),(R u121 Z2937 121),Z3883⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,Z1230,(R u108 Z2201 108),Z3306⟩,⟨(R u12 (R u11 Z521 11) 12),(R u85 Z1481 85),(R u108 Z2462 108),Z3519⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1703 65) 101),Z2815,Z3746⟩,⟨(R u21 Z1077 21),Z1958,(R u121 Z3039 121),Z3916⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4099,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1293,(R u101 Z2307 101),Z3322⟩,⟨(R u78 Z698 78),Z1527,Z2600,Z3574⟩,⟨Z946,(R Z1787 u36 36),Z2855,Z3792⟩,⟨(R u21 Z1130 21),Z2019,(R u121 Z3144 121),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4023,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1143 21),(R Z2034 u36 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4115,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1313 u58 58),(R u101 Z2320 101),Z3328⟩,⟨(R u78 Z706 78),(R u78 Z1536 78),(R Z2616 u59 59),Z3598⟩,⟨Z968,(R u100 Z1799 100),Z2878,Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1193,Z2057,Z3211⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4134,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R Z1389 u95 95),(R u78 Z2370 78),Z3417⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),Z1562,(R u37 (R u21 Z2719 21) 37),Z3632⟩,⟨(R Z1011 u28 28),(R u37 Z1873 37),(R Z2910 u116 116),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R (R Z2140 u44 44) u58 58),Z3295⟩,⟨⟨(R u78 Z491 78),Z4158,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1444 u76 76),(R u79 Z2426 79),Z3495⟩,⟨(R u78 Z817 78),(R Z1653 u95 95),Z2795,Z3710⟩,⟨(R u21 Z1046 21),(R u37 Z1908 37),(R u121 Z2942 121),Z3901⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4078,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1245 57),(R u108 Z2255 108),Z3311⟩,⟨(R u12 (R u11 Z566 11) 12),Z1500,(R Z2511 u50 50),Z3540⟩,⟨(R u114 Z924 114),(R u114 (R u100 Z1750 100) 114),Z2837,Z3761⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),(R (R Z3100 u116 116) u122 122),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),Z2045,Z3186⟩,⟨⟨(R Z349 u69 69),Z4120,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1328,Z2332,Z3335⟩,⟨(R u78 Z713 78),(R u78 Z1540 78),(R Z2641 u116 116),Z3609⟩,⟨Z979,Z1810,(R Z2884 u64 64),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1199,(R u57 Z2070 57),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4138 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1393 u75 75) u95 95),(R u78 Z2374 78),Z3430⟩,⟨Z777,(R Z1577 u15 15),(R u101 (R u85 Z2745 85) 101),Z3649⟩,⟨Z1016,(R u101 Z1890 101),(R u57 Z2925 57),Z3875⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z1223,(R u108 Z2145 108),Z3299⟩,⟨⟨(R u78 Z503 78),(R Z4162 u60 60),(R u78 Z503 78),(R u78 Z503 78)⟩,(R u21 Z1449 21),Z2435,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1657 u95 95),Z2799,Z3716⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),(R u121 Z3026 121),Z3907⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4084,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1268 121),(R u108 (R u100 Z2263 100) 108),Z3315⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1511,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3563⟩,⟨(R u114 Z929 114),(R u114 (R u100 Z1754 100) 114),Z2841,Z3769⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u57 Z3112 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),(R u100 Z2049 100),Z3198⟩,⟨⟨Z391,Z4124,Z391,Z391⟩,(R Z1338 u122 122),Z2343,Z3351⟩,⟨(R u78 Z719 78),Z1544,(R Z2645 u116 116),Z3613⟩,⟨(R Z983 u81 81),(R u108 (R u100 Z1846 100) 108),Z2893,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1205,(R u121 Z2096 121),(R Z3260 u95 95)⟩,⟨⟨(R u12 Z462 12),Z4150,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1425,(R u79 Z2415 79),Z3436⟩,⟨Z797,Z1609,Z2768,Z3665⟩,⟨Z1029,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3880⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4069,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1227,(R Z2168 u122 122),Z3303⟩,⟨⟨(R u12 (R u11 Z515 11) 12),(R Z4166 u60 60),(R u12 (R u11 Z515 11) 12),(R u12 (R u11 Z515 11) 12)⟩,(R u21 Z1458 21),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3514⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2812,Z3724⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),(R u121 Z3036 121),Z3913⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4096,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u121 Z1280 121),(R u37 Z2281 37),Z3319⟩,⟨(R u78 Z650 78),(R Z1521 u14 14),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3569⟩,⟨Z943,Z1765,Z2851,Z3787⟩,⟨(R u85 Z1112 85),(R u101 Z2000 101),(R u121 Z3137 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,Z2053,(R Z3206 u122 122)⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,(R u11 Z1353 11),(R u78 Z2359 78),Z3384⟩,⟨(R u78 Z723 78),Z1554,(R (R Z2672 u36 36) u60 60),Z3617⟩,⟨Z992,(R u108 (R u100 Z1855 100) 108),(R Z2906 u116 116),Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,(R u121 Z2109 121),Z3291⟩,⟨⟨(R u12 Z474 12),Z4154,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1433,Z2420,Z3445⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z1632 u28 28) u64 64),(R u114 Z2791 114),Z3689⟩,⟨(R Z1039 u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3884⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4074,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1231,(R Z2222 u75 75),Z3307⟩,⟨(R u12 (R u11 Z522 11) 12),(R u85 Z1482 85),(R u108 Z2467 108),Z3521⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1704 65) 101),Z2823,Z3756⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R u121 Z3040 121),Z3917⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4100,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1305,(R u101 Z2310 101),Z3323⟩,⟨(R u78 Z700 78),(R u78 Z1529 78),Z2604,Z3575⟩,⟨Z954,(R Z1788 u36 36),Z2856,Z3799⟩,⟨(R u21 Z1131 21),Z2020,(R u121 Z3150 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4024,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1144 21),(R u100 Z2042 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4117,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3331⟩,⟨(R u78 Z707 78),Z1537,(R Z2619 u59 59),Z3602⟩,⟨Z969,(R u100 Z1800 100),(R Z2880 u64 64),Z3818⟩⟩,⟨⟨⟨Z61,Z4043,Z61,Z61⟩,Z1195,Z2061,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4135,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R (R Z1390 u75 75) u95 95),(R u78 Z2371 78),Z3424⟩,⟨(R (R u79 Z774 79) u95 95),Z1566,(R u37 (R u21 Z2720 21) 37),Z3639⟩,⟨(R Z1013 u28 28),(R u37 Z1875 37),(R Z2911 u116 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R (R Z2141 u44 44) u58 58),Z3296⟩,⟨⟨(R u78 Z492 78),Z4159,(R u78 Z492 78),(R u78 Z492 78)⟩,(R Z1445 u76 76),(R u79 Z2427 79),Z3501⟩,⟨(R u78 Z818 78),(R Z1654 u95 95),(R u114 Z2796 114),Z3712⟩,⟨(R u21 Z1050 21),(R u37 Z1910 37),(R u121 Z2943 121),Z3902⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4081,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1248 57),(R u108 (R u100 Z2257 100) 108),Z3312⟩,⟨(R u12 (R u11 Z567 11) 12),Z1501,(R u121 (R u114 Z2516 114) 121),Z3545⟩,⟨(R u114 Z925 114),(R u100 Z1751 100),Z2838,Z3762⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z3105,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),Z2046,Z3188⟩,⟨⟨Z372,(R Z4121 u60 60),Z372,Z372⟩,Z1331,Z2335,Z3337⟩,⟨(R u78 Z715 78),Z1541,(R Z2642 u116 116),Z3610⟩,⟨Z980,Z1811,(R Z2885 u64 64),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4047 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1200,(R u57 Z2074 57),Z3245⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1421,(R u78 Z2375 78),Z3432⟩,⟨(R u12 Z794 12),(R Z1579 u15 15),(R u101 (R u85 Z2746 85) 101),Z3651⟩,⟨Z1017,(R u101 Z1891 101),(R u57 Z2926 57),Z3876⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4065,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1224,(R u108 Z2147 108),Z3300⟩,⟨⟨(R u78 Z504 78),Z4163,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u21 Z1452 21),Z2450,Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2803,Z3718⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z3027 121),Z3908⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4085,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1271 121),(R u108 (R u100 Z2266 100) 108),Z3316⟩,⟨(R u79 (R u78 Z645 78) 79),Z1513,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3564⟩,⟨(R Z930 u81 81),(R u114 Z1755 114),Z2842,Z3774⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R u57 Z3117 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4033,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1180 u95 95),(R u100 Z2050 100),Z3199⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,(R Z1339 u122 122),Z2346,Z3357⟩,⟨(R u78 Z720 78),(R u78 Z1545 78),Z2646,Z3614⟩,⟨(R Z984 u81 81),(R u100 Z1848 100),Z2894,Z3830⟩⟩,⟨⟨⟨Z87,Z4051,Z87,Z87⟩,Z1206,(R u121 Z2100 121),(R Z3261 u95 95)⟩,⟨⟨(R u12 Z463 12),(R Z4151 u60 60),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1427,Z2416,Z3437⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1628 u28 28) u64 64),(R Z2776 u50 50),Z3666⟩,⟨Z1036,(R u101 Z1896 101),(R u121 Z2935 121),Z3881⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4070,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1228,Z2170,Z3304⟩,⟨⟨(R u12 (R u11 Z516 11) 12),Z4167,(R u12 (R u11 Z516 11) 12),(R u12 (R u11 Z516 11) 12)⟩,(R u21 Z1461 21),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3515⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),Z2813,Z3733⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),(R u121 Z3037 121),Z3914⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4097 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1282 u81 81),(R Z2299 u47 47),Z3320⟩,⟨(R u78 Z651 78),(R Z1524 u14 14),Z2594,Z3570⟩,⟨Z944,Z1782,Z2852,Z3789⟩,⟨Z1128,Z2009,(R u121 Z3138 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,(R u100 Z2054 100),(R Z3207 u122 122)⟩,⟨⟨Z404,(R Z4130 u60 60),Z404,Z404⟩,(R (R Z1363 u28 28) u59 59),Z2361,Z3394⟩,⟨(R u79 Z765 79),Z1557,(R (R (R Z2673 u36 36) u50 50) u60 60),Z3618⟩,⟨Z1001,(R u108 (R u100 Z1859 100) 108),(R Z2907 u116 116),Z3840⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4056,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1216,Z2112,Z3292⟩,⟨⟨(R u12 Z475 12),Z4155,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1435,(R u79 Z2421 79),Z3472⟩,⟨(R u79 Z811 79),Z1643,(R u114 Z2792 114),Z3694⟩,⟨(R Z1040 u116 116),Z1905,(R u121 Z2939 121),Z3885⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4075,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1235,(R u108 (R u100 Z2251 100) 108),Z3308⟩,⟨(R u11 Z528 11),(R u85 Z1490 85),(R u108 Z2474 108),Z3522⟩,⟨Z921,Z1712,Z2824,Z3758⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R u121 Z3041 121),Z3981⟩⟩,⟨⟨⟨Z332,Z4101,Z332,Z332⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2313 101),Z3325⟩,⟨(R u78 Z701 78),Z1530,Z2606,Z3577⟩,⟨Z957,(R u100 Z1796 100),Z2858,Z3800⟩,⟨(R u21 Z1133 21),Z2025,Z3155,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1154,(R u100 Z2043 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4118,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1316,Z2329,Z3333⟩,⟨(R u78 Z708 78),(R u78 Z1538 78),Z2636,Z3603⟩,⟨Z970,(R u100 Z1801 100),(R Z2881 u64 64),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1196,Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1391 u75 75),Z2372,Z3427⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),Z1571,(R u101 (R u85 Z2736 85) 101),Z3644⟩,⟨(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R (R Z2143 u44 44) u58 58),Z3297⟩,⟨⟨Z495,Z4160,Z495,Z495⟩,(R Z1446 u76 76),(R u79 Z2428 79),Z3505⟩,⟨(R u78 Z819 78),(R Z1655 u95 95),(R u114 Z2797 114),Z3713⟩,⟨(R u21 Z1052 21),(R u37 Z1911 37),(R u121 Z2944 121),Z3903⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,Z1256,(R u108 (R u100 Z2260 100) 108),Z3313⟩,⟨(R u12 (R u11 Z570 11) 12),Z1504,(R u114 Z2574 114),Z3546⟩,⟨(R u114 Z927 114),(R u114 (R u100 Z1752 100) 114),Z2839,Z3763⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),(R u57 Z3106 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),Z2047,Z3192⟩,⟨⟨Z378,Z4122,Z378,Z378⟩,(R Z1336 u122 122),Z2340,Z3339⟩,⟨(R u78 Z717 78),(R u78 Z1542 78),(R Z2643 u116 116),Z3611⟩,⟨Z981,Z1817,Z2887,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,(R u57 Z2076 57),Z3258⟩,⟨⟨(R Z455 u75 75),Z4140,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1422,Z2411,Z3433⟩,⟨(R u12 Z795 12),Z1606,Z2753,Z3661⟩,⟨Z1020,(R u101 Z1892 101),(R u57 Z2927 57),Z3878⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4066,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1225,(R u108 Z2154 108),Z3301⟩,⟨⟨Z505,Z4164,Z505,Z505⟩,(R u21 Z1455 21),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3510⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),Z2806,Z3719⟩,⟨(R u85 Z1064 85),(R u101 Z1936 101),(R u121 Z3028 121),Z3909⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4086,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1274 121),(R u108 (R Z2272 u76 76) 108),Z3317⟩,⟨(R u79 (R u78 Z647 78) 79),Z1515,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3566⟩,⟨Z936,(R u114 Z1757 114),Z2849,Z3784⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),(R u57 Z3118 57),Z4005⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z1182,Z2051,Z3204⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R Z1340 u122 122),(R Z2353 u14 14),Z3359⟩,⟨(R u78 Z721 78),(R u78 Z1546 78),Z2654,Z3615⟩,⟨(R Z985 u81 81),(R u108 (R u100 Z1849 100) 108),Z2900,Z3832⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,Z1213,(R u121 Z2102 121),(R Z3262 u95 95)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,Z1429,(R u79 Z2417 79),Z3439⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1629 u28 28) u64 64),(R Z2778 u50 50),Z3668⟩,⟨(R Z1037 u116 116),(R u101 Z1898 101),(R u121 Z2936 121),Z3882⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4072,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1229,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3305⟩,⟨(R u12 (R u11 Z520 11) 12),(R u85 Z1478 85),(R (R Z2461 u44 44) u64 64),Z3517⟩,⟨Z900,(R u101 (R u65 Z1698 65) 101),Z2814,Z3735⟩,⟨Z1076,Z1957,(R u121 Z3038 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z300,(R Z4098 u60 60),Z300,Z300⟩,Z1288,(R u101 Z2304 101),Z3321⟩,⟨(R u79 Z656 79),(R Z1525 u14 14),Z2597,Z3572⟩,⟨Z945,Z1785,Z2853,Z3791⟩,⟨Z1129,Z2011,(R u121 Z3143 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,(R u100 Z2055 100),(R Z3209 u122 122)⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,Z1369,(R u78 Z2362 78),Z3395⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z1558,(R u37 (R u21 Z2710 21) 37),Z3619⟩,⟨Z1005,(R u108 (R u100 Z1862 100) 108),(R Z2908 u116 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,Z2117,Z3293⟩,⟨⟨Z479,(R Z4156 u60 60),Z479,Z479⟩,Z1438,(R u79 Z2424 79),Z3488⟩,⟨(R u79 Z812 79),Z1645,Z2793,Z3707⟩,⟨(R Z1041 u116 116),(R u37 Z1906 37),(R u121 Z2940 121),Z3886⟩⟩,⟨⟨⟨Z179,(R Z4076 u60 60),Z179,Z179⟩,(R u57 Z1239 57),(R u108 Z2252 108),Z3309⟩,⟨(R u11 Z532 11),(R u85 Z1493 85),Z2485,Z3524⟩,⟨(R u114 Z922 114),(R (R Z1735 u36 36) u50 50),Z2826,Z3759⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R u108 Z3088 108),Z3983⟩⟩,⟨⟨⟨Z333,Z4102,Z333,Z333⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2316 101),Z3326⟩,⟨(R u78 Z702 78),(R u78 Z1532 78),Z2613,Z3578⟩,⟨Z962,(R u100 Z1797 100),Z2859,Z3810⟩,⟨(R u21 Z1140 21),Z2031,Z3158,Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
