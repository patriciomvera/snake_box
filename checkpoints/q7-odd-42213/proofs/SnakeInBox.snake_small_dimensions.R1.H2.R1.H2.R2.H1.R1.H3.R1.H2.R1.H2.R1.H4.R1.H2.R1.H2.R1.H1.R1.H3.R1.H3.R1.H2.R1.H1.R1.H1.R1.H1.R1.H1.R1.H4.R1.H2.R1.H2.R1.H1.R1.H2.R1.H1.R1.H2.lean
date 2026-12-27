import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2609013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 11342766215) (lf 7315496973) (lf 140754200363192)) (node (node (lf 84122371432581) (lf 15772319828) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 52232641470487) (lf 3252619)) (node (lf 86321931657363) (lf 12819161239) (lf 139103053717661) (lf 3473729)) (node (lf 102814874558611) (lf 17114325179) (lf 893035) (lf 3359091))) (node (node (node (lf 2483101701) (lf 1335403) (lf 2483101701) (lf 2483101701)) (lf 128104447402121) (lf 7449862223) (lf 68727732019261)) (node (node (lf 3154255887) (lf 16644923512) (lf 3154255887) (lf 3154255887)) (lf 401455) (lf 999917878962176150) (lf 3490065)) (node (lf 6641530511650192507012) (lf 1116994424494424216) (lf 69825364418639) (lf 3260747)) (node (lf 8117414157133615939732) (lf 1728707) (lf 139104127393965) (lf 3506557))) (node (node (node (lf 1006706695) (lf 136350717116456) (lf 1006706695) (lf 1006706695)) (lf 1532077) (lf 1728595) (lf 1153060609606779068)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 6376087635) (lf 3522847)) (node (lf 14429659287) (lf 4094124061) (lf 15906709669) (lf 3539287)) (node (lf 10805772432) (lf 6912794631) (lf 1144045712696787118) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 1531274456545771588) (lf 140204578824415)) (node (lf 29139004465171) (lf 103916265447573) (lf 68725718605853) (lf 3260715)) (node (lf 88520954912905) (lf 139100906021045) (lf 131407277777095) (lf 3457383)) (node (lf 95119098552453) (lf 647245) (lf 2056371) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 548899) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 14027432077) (lf 8523849851)) (node (node (lf 684626317392527492) (lf 126458199326806) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702671) (lf 1540278906820018198) (lf 3350935)) (node (lf 117108525670547) (lf 104465954029718) (lf 1826911) (lf 3178821)) (node (lf 119857237680274) (lf 175926021685296) (lf 1941739) (lf 3424633))) (node (node (node (lf 4630683653) (lf 16912449571) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 14966989007) (lf 1711436586065559612)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 3288670225) (lf 136903762043093) (lf 3326229)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 140202699579599) (lf 3277139)) (node (lf 4228079639) (lf 5704818693) (lf 7449927759) (lf 3441023))) (node (node (node (lf 1543626759) (lf 13087703092) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 6107619411) (lf 69826438225983)) (node (lf 10134659219) (lf 1532083) (lf 16846135515) (lf 3211559)) (node (lf 1253401) (lf 4094074925) (lf 129757943185572) (lf 3342685)) (node (lf 417827) (lf 127008023109831) (lf 202317522370608) (lf 10200834072))) (node (node (node (lf 1677795335) (lf 1925187) (lf 1677795335) (lf 1677795335)) (lf 15906218149) (lf 1531274456545656852) (lf 1153061709118554302)) (node (lf 29139004497941) (lf 846777897163571348) (lf 8389369933) (lf 3375413)) (node (lf 119309428007049) (lf 139100905971869) (lf 131407143297191) (lf 3309933)) (node (lf 11342749829) (lf 1679555) (lf 137454121795762) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 14227767331) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 15906611405) (lf 8523833403)) (node (node (lf 756688309946753156) (lf 138552827412566) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040452263) (lf 119311441748119) (lf 3514795)) (node (lf 117108525703317) (lf 16711622837) (lf 6376054863) (lf 3375433)) (node (lf 51131384569877) (lf 21475328048) (lf 1941613) (lf 3539321))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 16040714439) (lf 139105067180253)) (node (lf 1225005488064790536) (lf 97318524493969) (lf 136354006221012) (lf 3473689)) (node (lf 5838675991) (lf 16845873339) (lf 23623090268) (lf 3473749)) (node (lf 6375530511) (lf 13758931077) (lf 69826438291535) (lf 83572547584016))) (node (node (node (lf 79187223900077411688054791) (lf 12080472116) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703013) (lf 14698586323) (lf 1720444884026638398)) (node (lf 14161207443) (lf 29140480991253) (lf 16846119067) (lf 3375401)) (node (lf 1261021641035644936) (lf 8389107757) (lf 1892455) (lf 3440993)) (node (lf 1466531) (lf 963883583311200390) (lf 1007699) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 16644595832) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 121510599237829) (lf 141304359002361)) (node (lf 46732801155093) (lf 12819308723) (lf 51132995575837) (lf 3506485)) (node (lf 7969822186296669536392) (lf 1135011022429847708) (lf 1071984270166769830) (lf 3342703)) (node (lf 6641602578041397330052) (lf 1794255) (lf 3080313) (lf 116558702215196)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732491784) (lf 1695823) (lf 17114816731)) (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 122609976631495) (lf 3178761)) (node (lf 99516339626117) (lf 101716973658265) (lf 778319) (lf 3490121)) (node (lf 88521223397517) (lf 680003) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 876603) (lf 16040714383) (lf 141304224522429)) (node (lf 6493974569610265067656) (lf 97318457376912) (lf 1794139) (lf 3391773)) (node (lf 10268893331) (lf 16845856923) (lf 1859683) (lf 3408215)) (node (lf 1288081174635397134) (lf 5839118407) (lf 140203773452463) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 139650057355316) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 14698569875) (lf 141304358985919)) (node (lf 1220629) (lf 1387137825643986964) (lf 8389369947) (lf 3506473)) (node (lf 84122774184073) (lf 68723570810909) (lf 13208364209366475784230) (lf 3539297)) (node (lf 29139809902597) (lf 180324605132808) (lf 679987) (lf 126454038577176))) (node (node (node (lf 79790579942186610048679940) (lf 17047249022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719375) (lf 972894631594852500) (lf 3162371)) (node (lf 46732801122309) (lf 12819308695) (lf 121510733455517) (lf 3350935)) (node (lf 3959660571) (lf 516143) (lf 136904835915945) (lf 3457393)) (node (lf 10846892702916925472774) (lf 1679437) (lf 141303956185305) (lf 15771861020))))) (node (node (node (node (node (lf 286739) (lf 11275624488) (lf 286739) (lf 286739)) (lf 15503532199) (lf 14027432133) (lf 140754200232120)) (node (node (lf 92918464454789) (lf 136353669906516) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 52232641372183) (lf 3260675)) (node (lf 99516071190675) (lf 104465954128038) (lf 139103053652125) (lf 3506497)) (node (lf 120407060603027) (lf 17114325167) (lf 909419) (lf 3252619))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 101716705222821) (lf 7449731087) (lf 68726792364093)) (node (node (lf 5301739535) (lf 16912449643) (lf 5301739535) (lf 5301739535)) (lf 3288703017) (lf 972895731106496662) (lf 3178773)) (node (lf 7822122132367603810436) (lf 1531963) (lf 6376054863) (lf 3293515)) (node (lf 8117414157133615939724) (lf 1859779) (lf 1135037413930401964) (lf 3539325))) (node (node (node (lf 1543577607) (lf 138549740404776) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 5839167571) (lf 1139548160517701820)) (node (lf 1204243) (lf 11289668610479358230546) (lf 6107586587) (lf 3178789)) (node (lf 14429642899) (lf 8389107771) (lf 15637979301) (lf 3178845)) (node (lf 1335331) (lf 56630687948871) (lf 7449976881) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 1531274456545771540) (lf 140204578824383)) (node (lf 46731190509587) (lf 101716973625493) (lf 6241820749) (lf 3309867)) (node (lf 119307280490633) (lf 139100906021021) (lf 131407277777063) (lf 3506535)) (node (lf 11611218085) (lf 745551) (lf 1859795) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 15503515783) (lf 14832738501) (lf 8389615707)) (node (node (lf 756683911430455428) (lf 14362173526) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 1540282755446259734) (lf 3416479)) (node (lf 117110136283283) (lf 104465551376534) (lf 6376087639) (lf 3227973)) (node (lf 119859250954395) (lf 21475344444) (lf 1958123) (lf 3449251))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 113261375783055) (lf 138555109113976) (lf 113261375783055) (lf 113261375783055)) (lf 401449) (lf 119311441764505) (lf 3375385)) (node (lf 1677910035) (lf 12819341499) (lf 122610177982670) (lf 3375445)) (node (lf 6375563287) (lf 11953868503918561476612) (lf 7449927727) (lf 3473791))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 5839151123) (lf 1720444884832075870)) (node (lf 12013707411) (lf 1466515) (lf 14967070931) (lf 3227943)) (node (lf 13745439023113) (lf 4094074909) (lf 127558517031076) (lf 3318163)) (node (lf 811043) (lf 118211393151111) (lf 24696963120) (lf 10939990040))) (node (node (node (lf 2751537159) (lf 1597547) (lf 2751537159) (lf 2751537159)) (lf 12684992653) (lf 121510599237843) (lf 1153061709118423230)) (node (lf 46731190542357) (lf 828761849185206420) (lf 6241755165) (lf 3391797)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 1071984270166999238) (lf 3342701)) (node (lf 12148121765) (lf 1794253) (lf 2039929) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 14228414548) (lf 1597575) (lf 1597575)) (lf 1333091880732508196) (lf 14832738445) (lf 17114833147)) (node (node (lf 9887797121271134789636) (lf 139652339056726) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 122610110881991) (lf 3547567)) (node (lf 99516071190661) (lf 12416524441) (lf 8523604055) (lf 3408201)) (node (lf 10478020865789331144716) (lf 1597507) (lf 8389501005) (lf 3187075))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 13893165199) (lf 139105067180221)) (node (lf 88520417992841) (lf 97318390276241) (lf 119311374647448) (lf 3490073)) (node (lf 47830433718279) (lf 12819325107) (lf 23623090268) (lf 3490133)) (node (lf 6375858199) (lf 14295801989) (lf 69826438291503) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 15772057652) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 14295916691) (lf 14093884496544365527102)) (node (lf 12013756563) (lf 33538661720085) (lf 9224371956933029675162) (lf 3408169)) (node (lf 153933305790472) (lf 8389107741) (lf 61029808136231) (lf 3473761)) (node (lf 1859747) (lf 1035941177349128326) (lf 1007667) (lf 13087473688))) (node (node (node (lf 1677860873) (lf 16912449603) (lf 1677860873) (lf 1677860873)) (lf 1433647) (lf 121510599237781) (lf 17249059068)) (node (lf 29139004465157) (lf 12416606375) (lf 68725718556701) (lf 3522869)) (node (lf 7969822190145161576584) (lf 1564735) (lf 1071983720075411622) (lf 3375473)) (node (lf 1368103) (lf 1925327) (lf 3080313) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 6375989319) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 138553901154406) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719401) (lf 118211661586583) (lf 3244301)) (node (lf 117108525670533) (lf 136901614280873) (lf 1040479) (lf 3539273)) (node (lf 103914654638229) (lf 811075) (lf 16980484301) (lf 3416479))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 14027440332) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 97318323159184) (lf 6376104027) (lf 3490077)) (node (lf 118207768879251) (lf 9224227824150620029082) (lf 1892579) (lf 3424599)) (node (lf 88521223381137) (lf 6912860231) (lf 131407143362735) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 8043744303020015894674) (lf 141304358887647)) (node (lf 15944596496403) (lf 11363464594523139899412) (lf 6241869853) (lf 3522857)) (node (lf 119307280507029) (lf 68723570745373) (lf 1612345298024710182) (lf 3359079)) (node (lf 10773096719422698307588) (lf 180324605132808) (lf 1666398938913718322) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 990909030104334484) (lf 3187075)) (node (lf 83417800140907063963435012) (lf 12416508055) (lf 139103053766813) (lf 3375425)) (node (lf 6107144219) (lf 8523341871) (lf 16712016041) (lf 3482023)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 141303956185273) (lf 136349911810076))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 14832771277) (lf 136904768684216)) (node (node (lf 92919001325701) (lf 138552693194836) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 1540282755446358086) (lf 3293443)) (node (lf 117108257235091) (lf 104465954128022) (lf 995415378645057692) (lf 3522881)) (node (lf 120409073885339) (lf 139650796044462) (lf 876643) (lf 3375481))) (node (node (node (lf 2483134469) (lf 16643981347) (lf 2483134469) (lf 2483134469)) (lf 128105521160357) (lf 12322920488879339913230) (lf 1711436586065690716)) (node (node (lf 9961593105863934074886) (lf 16913358972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703017) (lf 999917878962077846) (lf 3227925)) (node (lf 7822230218758660702340) (lf 4228358203) (lf 8523604055) (lf 3342667)) (node (lf 8117414155484147122316) (lf 1613893) (lf 1957999) (lf 3359103))) (node (node (node (lf 2617319431) (lf 139649252048936) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 6107603027) (lf 1153060608667254972)) (node (lf 1543675923) (lf 1482931) (lf 14967087323) (lf 3227941)) (node (lf 14429642887) (lf 68723570860085) (lf 15906414757) (lf 3277149)) (node (lf 303139) (lf 56630687883271) (lf 24696963180) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 1531270608053633044) (lf 140203773386943)) (node (lf 46732801122323) (lf 103915996881045) (lf 8389369941) (lf 3326251)) (node (lf 119307817394313) (lf 103915996946589) (lf 128108608413863) (lf 3539303)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 1859763) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 15906480325) (lf 8389615675)) (node (node (lf 756688309476966532) (lf 15772336214) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226791) (lf 122610110882003) (lf 3449251)) (node (lf 86321931657349) (lf 12416622761) (lf 8523604059) (lf 3293511)) (node (lf 119859250946194) (lf 175926021685296) (lf 1925347) (lf 3473785))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 14027448463) (lf 141304224768237)) (node (node (lf 113261375774854) (lf 139654620758136) (lf 113261375774854) (lf 113261375774854)) (lf 3288670225) (lf 136903762043033) (lf 3408153)) (node (lf 47830433718291) (lf 12685107379) (lf 139652943790286) (lf 3391829)) (node (lf 6375858203) (lf 14295867589) (lf 8523735119) (lf 3506559))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 102157552558725185994768402) (lf 1720444884832075838)) (node (lf 14161191059) (lf 12550824083) (lf 16846151899) (lf 3309863)) (node (lf 1261021641035644936) (lf 8389107765) (lf 129757540286628) (lf 3375457)) (node (lf 1351843) (lf 127007486173319) (lf 24696946736) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 1925315) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 119311307530437) (lf 1153061708313116862)) (node (lf 29138736029701) (lf 846776247694688404) (lf 8389369885) (lf 3424565)) (node (lf 7969714099905612644488) (lf 851282596235411612) (lf 1071984270166999206) (lf 3211631)) (node (lf 11611185285) (lf 1925325) (lf 3080313) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 15906480269) (lf 16980599003)) (node (node (lf 86321394720901) (lf 15435915366) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 122610110881943) (lf 3358983)) (node (lf 117108257235077) (lf 16711622825) (lf 778327) (lf 3424585)) (node (lf 10478164998020038606868) (lf 565315) (lf 8389500973) (lf 3219847))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 16040845519) (lf 141304224653533)) (node (lf 114909770817679) (lf 97318457409704) (lf 136354006220952) (lf 3522841)) (node (lf 5838659603) (lf 16845889723) (lf 2883678) (lf 3539285)) (node (lf 1288081174635429910) (lf 954875284410613892) (lf 110621361574202983892762670) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 14698602707) (lf 141304358985967)) (node (lf 14161240211) (lf 1387141674136125476) (lf 1810525) (lf 3424553)) (node (lf 153933305774088) (lf 33538661785629) (lf 1612349146651181126) (lf 3490145)) (node (lf 1351717) (lf 4765294601) (lf 811091) (lf 116558433779736))) (node (node (node (lf 2751602697) (lf 16913031292) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 990910679573217476) (lf 17249059064)) (node (lf 46731190509573) (lf 12416606359) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 7969822190145161560200) (lf 516155) (lf 16712016103) (lf 3408241)) (node (lf 56628003282983) (lf 1794243) (lf 3080313) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 876579) (lf 872488965) (lf 872488965)) (lf 101716168335525) (lf 7449731143) (lf 9372081034554964132026)) (node (node (lf 918828892453707908) (lf 139653412798566) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 122609976533143) (lf 3260685)) (node (lf 117110136348821) (lf 136901614280857) (lf 69825364451415) (lf 3162443)) (node (lf 121506840682645) (lf 1614019) (lf 16980484269) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 14027440272) (lf 1153060609606910172)) (node (lf 7674638247921714299016) (lf 1466419) (lf 6241869907) (lf 3522845)) (node (lf 10268893319) (lf 1548349) (lf 15235326117) (lf 3473751)) (node (lf 10805805208) (lf 6912925767) (lf 140203773255855) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 1744981) (lf 141304358887615)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 68725718605909) (lf 3162411)) (node (lf 88520954929289) (lf 95509714816837451367415836) (lf 1612349146650951718) (lf 3408231)) (node (lf 10773132750418740527108) (lf 22012280840) (lf 2056419) (lf 15771828248))) (node (node (node (lf 92918464454791) (lf 126458065109076) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 990910679573102740) (lf 3195139)) (node (lf 83418980732527781374738436) (lf 12819259559) (lf 139103053717709) (lf 3408193)) (node (lf 3959644179) (lf 1040447) (lf 136355080093864) (lf 3506545)) (node (lf 11745435815) (lf 7315497029) (lf 141303956054201) (lf 138548935098396))))) (node (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 15906513101) (lf 2056315)) (node (node (lf 92919001391241) (lf 139652204838996) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 1540282755446358038) (lf 3326211)) (node (lf 99516339626131) (lf 101167016493206) (lf 1135028616763637916) (lf 3547567)) (node (lf 102265051635858) (lf 4228358193) (lf 1007723) (lf 3408249))) (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 14027448519) (lf 1711436586065690684)) (node (node (lf 96216999387271) (lf 17046683755) (lf 96216999387271) (lf 96216999387271)) (lf 401453) (lf 999917328870719638) (lf 3277077)) (node (lf 7822230220957683957892) (lf 4228341787) (lf 140202699612375) (lf 3359055)) (node (lf 8117414157133615890572) (lf 5704884293) (lf 8523735143) (lf 3383707))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 5704933395) (lf 2089087)) (node (lf 1812127763) (lf 12148170899) (lf 14832853203) (lf 3309861)) (node (lf 963853893275631750) (lf 68723570860061) (lf 129757943185604) (lf 3293533)) (node (lf 319523) (lf 98531217821735768159698950) (lf 202317522370608) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 876611) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 12544200348022960848916) (lf 1153061709118554334)) (node (lf 15944596496389) (lf 846777897163571364) (lf 6241820701) (lf 3277107)) (node (lf 119309428072601) (lf 139100905971885) (lf 127008828350631) (lf 3178861)) (node (lf 12148088997) (lf 1695949) (lf 1728691) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 13758931085) (lf 8523833435)) (node (node (lf 756688309946753158) (lf 136353804124246) (lf 756688309946753158) (lf 756688309946753158)) (lf 11745419407) (lf 119311441748167) (lf 3482023)) (node (lf 99516339658901) (lf 12416622745) (lf 778331) (lf 3342663)) (node (lf 1286173) (lf 21475344432) (lf 2056427) (lf 3506553))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 14966972615) (lf 141304224768221)) (node (node (lf 1187857) (lf 139654889193596) (lf 1187857) (lf 1187857)) (lf 401425) (lf 136903762026649) (lf 3424537)) (node (lf 1677910023) (lf 12685107355) (lf 23623090268) (lf 3424597)) (node (lf 4228046863) (lf 117111747289221) (lf 8523735087) (lf 3539327))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 14430150867) (lf 1720444884831944766)) (node (lf 12013723795) (lf 1482805) (lf 14698569883) (lf 3326247)) (node (lf 153933305790484) (lf 4094009373) (lf 129757942939812) (lf 3408225)) (node (lf 1368227) (lf 127008023044231) (lf 1007715) (lf 98966247473176))) (node (node (node (lf 1677795333) (lf 16643981379) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 117112149942421) (lf 1148555359906676926)) (node (lf 46730922074117) (lf 846777897163456660) (lf 68725718556749) (lf 3473717)) (node (lf 7969822190145161576596) (lf 1135011022429913260) (lf 1044962122311188646) (lf 3285391)) (node (lf 12148056197) (lf 1695939) (lf 3080313) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 95118293082253) (lf 15772467302) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 119311441649815) (lf 3383707)) (node (lf 117110136316053) (lf 16711622809) (lf 8523604047) (lf 3457353)) (node (lf 10478164998020038557708) (lf 581699) (lf 7315497005) (lf 3375485))) (node (node (node (lf 11074183301) (lf 116559507521576) (lf 11074183301) (lf 11074183301)) (lf 876591) (lf 14966972559) (lf 141304224653501)) (node (lf 97317584773257) (lf 97318457409680) (lf 136354006204568) (lf 3244315)) (node (lf 5838659591) (lf 12550824091) (lf 2883676) (lf 3359063)) (node (lf 1288081174635429902) (lf 1630279) (lf 140203773452495) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 14430134419) (lf 141304358985951)) (node (lf 7748434236364146507923) (lf 1387141674136125460) (lf 6241869909) (lf 3457321)) (node (lf 88520954929301) (lf 68723570810925) (lf 1612349146651181094) (lf 3514795)) (node (lf 29140078370853) (lf 22012280900) (lf 811059) (lf 117657945423896))) (node (node (node (lf 2751668233) (lf 17046683715) (lf 2751668233) (lf 2751668233)) (lf 4228259887) (lf 990910679573217428) (lf 17249042680)) (node (lf 46732801187861) (lf 12819308711) (lf 139103053766869) (lf 3277117)) (node (lf 1946378259) (lf 8523341883) (lf 15638257833) (lf 3441009)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 3080313) (lf 10469859356)))) (node (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 128104984289447) (lf 5302181903) (lf 2072701)) (node (node (lf 1171471) (lf 16643981419) (lf 1171471) (lf 1171471)) (lf 3288719377) (lf 999917878962176198) (lf 3293455)) (node (lf 117110136283269) (lf 136901614182553) (lf 6376087639) (lf 3244363)) (node (lf 8117288054694580748428) (lf 1630403) (lf 15906480301) (lf 3473789))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 14027423888) (lf 1153060609606910140)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 6241869851) (lf 3359007)) (node (lf 118207768879239) (lf 4094124085) (lf 15906709701) (lf 3490135)) (node (lf 10805805200) (lf 5839052807) (lf 1076488969238724782) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 51132995510293) (lf 141304358756543)) (node (lf 46730922074131) (lf 103916265447589) (lf 51133398294557) (lf 3244331)) (node (lf 119307280507017) (lf 103916399665309) (lf 13208364209366475784230) (lf 3424615)) (node (lf 99517413531813) (lf 22012264456) (lf 2056403) (lf 136349643374616))) (node (node (node (lf 92919001325703) (lf 14227955796) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 1761367) (lf 3227907)) (node (lf 83418980840616371454885892) (lf 12013854871) (lf 121510330736797) (lf 3440961)) (node (lf 10404369013426366930962) (lf 8523341871) (lf 1925227) (lf 3539313)) (node (lf 127005338443943) (lf 7315628109) (lf 140754200363224) (lf 139648446742556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212458c3bd0909 0x1fea459c3c30a22 0xcf41a586430a02 0x22de3c58750916b) (w 0x22ee29888b98d5e 0x193a45ec2c50609 0x110c24348bf8c12 0x230e2e8864e9183)) (q (w 0x1a5c462c7370915 0x1454463c1530d56 0x232e207809a9193 0xb5a466c5150915) (w 0x14a424f48cf81e2 0x234e3d3873691a3 0x1e6c3cc48d58e22 0x189446cc74f11af))) (q (q (w 0x102c0d248db8a62 0x1b400248dd881e 0x17942b648df80ce 0x238e2d3864c91c3) (w 0x2f2472c1e705d9 0x2761fb809d0152 0x632054c5df0ccd 0x239e0cf81a7065e)) (q (w 0x121c474c8d30d55 0x23b62ec848691d7 0x11dc01c81090031 0x177c23b48ef88ea) (w 0x184c31e48f18c7a 0x23d6221846291e7 0x23de08181130031 0x1e5c47cc7a70f49)))) (q (q (q (w 0x182429286290c9e 0x189446b877491f7 0x3a416b48fd8b8a 0x233247fc5d90696) (w 0x19c447948cd8262 0x215442b88591203 0x1ae63cd86b89207 0x17c43d287a70f09)) (q (w 0x241e08b8476920b 0x242639b87a70e55 0x1902485c79b0df9 0x1e9c3a6490d8c26) (w 0x14d4488c7a5121f 0x1a5c3c085da9227 0xc6418e88408bb7 0x245633885fe8f03))) (q (q (w 0x245e3b0877b0e79 0x1d3c48cc79b0e59 0x243e48787369237 0x1c0c48ec7570ea9) (w 0xe34490c535123f 0x249648586ea9247 0x1eb4493c91d0a65 0x1a2c37582d89253)) (q (w 0x24b63c5872e9257 0x1214497c5d10c95 0x24ce3d086289263 0x1e04418831f10a9) (w 0x24d6381838e8f03 0x1bea49bc6130c7d 0x185c19d49398f4e 0x24f63d387969277))))) (q (q (q (q (w 0x24fe3f581170fe1 0x250626a85910c85 0x250e41b81171061 0x1d6c4a2c7a70ee5) (w 0x1aee34886ba928f 0x252642c8117110d 0x252e2f886910f1d 0x1d3429a494d8eaa)) (q (w 0x1b8c3a58722929f 0xc1a4a8c23b07ca 0xb1c17449538402 0x42c00c49558216) (w 0x107c211893092af 0x24c61b98304883f 0x1b9611d86890dc9 0x2566375879b0f0d))) (q (q (w 0x113c23b495b8be2 0x257e100830892bb 0xc124b0c74f0a6d 0xdcc1c749638596) (w 0x43c088884a92cb 0x140423b493f927e 0x13e427f83f692cf 0x14d448f838e92d3)) (q (w 0x6be0d881af12d7 0x6c618783131061 0x9324b6c3130fd1 0x1e6c375496f84be) (w 0x209c438801892e3 0x25ce189883c90e3 0x25d639987570de1 0x14da4bbc46505b2)))) (q (q (q (w 0xda417449799236 0x25f60fe830892f7 0x1e921c0c3810499 0x26061c7897f9272) (w 0x11a24c1c9250721 0x1d5c399498592f2 0x26263388600930f 0x8b24c5c31b0c01)) (q (w 0x1e224c6c1cd039e 0x264637f898f8f16 0x26561c789938bde 0x11944cbc9190f0d) (w 0x1e9c3ad49998be2 0x2676307864e9337 0xfda4cfc5e7060d 0x176423249a189f6))) (q (q (w 0x1b8e371823a9347 0x172c4a2c9450f49 0xfda4d3c651134b 0x134a4d4c4c50816) (w 0x5d20c1c4590306 0x13b40cb4459821e 0x73c0e883069357 0x25ee162897a935b)) (q (w 0x21e409e81390031 0x26c61d98018935f 0x1e724b4c96911dd 0x47c4ab49b38f16) (w 0x26d6276862892af 0x26de0ea85910a91 0x11da4dcc3b308f1 0x151a4d4c4791352)))))) (q (q (q (q (q (w 0x26ee21d8403080e 0x26f618b83110f9d 0x12842f486570ce5 0x26fe22782fb05e6) (w 0x26de10989b70b99 0xfdc4e0c3ad08e9 0x80c3e649c38c5e 0x271e4858798938b)) (q (w 0x1e6c36949c98716 0x1e2c37f49cb8dd6 0x273e1c889cd8daa 0x11da4e8c40d0b45) (w 0x1812317c5e90c5e 0x176416b49d38622 0x275e17985e893ab 0x1bec4ecc2ab0721))) (q (q (w 0x144c24287370d2e 0xbdc3e6866f0fc6 0xedc4eb8441062a 0x1bac16e49db8c0a) (w 0x1d3c2a4868b03aa 0x1f8c06c85130a6a 0xd2c338862f0c5a 0x18be2f085df0bfe)) (q (w 0xb5c2ec85150909 0x1a5c34687370dda 0x18a406c87970f3a 0x1f8428384ed08ee) (w 0x276c2ef86070c5e 0x11fc1e883f1085e 0x63c03083b7073e 0x32400c462f8696)))) (q (q (q (w 0x11d423b84a10072 0x276e22784c9099a 0xf2422783f713ae 0x73c1cf862f0fae) (w 0x1f742b3856900c2 0x18be3e785650c0a 0x18144df84fd1381 0xf9c1e8844f0bfe)) (q (w 0x159c030839f0c5e 0xaac4db462f8aca 0x1e6434586d30eea 0xc543e6834d0c52) (w 0x23bc26a85010fc2 0x73c1cf85df0c0e 0x18142b3806103e6 0x18bc3e387cf0aca))) (q (q (w 0x10bc3378672937f 0xbcc2f4844f07a2 0x2776030839f05ee 0x25a24efc18d0341) (w 0x73c1cf83d1089e 0xe941eb496980c2 0x1a5c23e871113c3 0x121400c87370236)) (q (w 0x110422985010a26 0x19bc2f489dd0fc6 0xedc1cf82f705e6 0x159c2b48061039e) (w 0x26fc2b285ff0c0a 0x25a41e487d7085e 0x18be3ee862f0f8e 0x1cea4dfc1d50a91))))) (q (q (q (q (w 0x27763d4873b8f16 0xc4431749e3890a 0xe3a317c5650c0a 0x1de44db49e586fa) (w 0x1c04346868f0daa 0x1e2c38a468f8dfe 0xf744f3c751136f 0x1a3c4f249e98a6a)) (q (w 0xc543e682ab13d7 0xbdc33649ed83e6 0x27b64f687e313df 0x27b24f8c6130ccd) (w 0x1d43d849ed8bfa 0x27d63c1867e93e7 0x151a4fbc0050dbe 0x27ee2c889f9874a))) (q (q (w 0x1c7433d87090755 0x9a42d149fd87ca 0x8c24ffc5470a96 0x28062d1826304d2) (w 0x1b52501c3670499 0x84c3bb8a058f16 0x152c2c881d50b9a 0xd845014a078a8e)) (q (w 0x281a504c2e91407 0xaac2b3856503e6 0x1d4429a4a0b8f9a 0x28361eb87150d1a) (w 0xedc1018a0b074a 0x18bc25487d70a26 0x144fa871e9417 0x247429a49f587ca)))) (q (q (q (w 0xc1419a861c941f 0xc12508c2cb0bd2 0x284e16585e90cb2 0x285634587990c51) (w 0x14dc50bc8d90c51 0x286e1d989fe9433 0x1c4434b85151189 0x2316509812907ae)) (q (w 0x62509c7990c4d 0x286c1d2846d118a 0x73c1db839f13fe 0x1f742b3856500c2) (w 0x28763c1871e918b 0x231250fc2c505d5 0x180450587e30ce2 0xf441f3842f13da))) (q (q (w 0xe7c31784a90fae 0x159c2b4856500c2 0x231628984848c5f 0x27b6396879b0e25) (w 0x27aa505c2630a91 0x15944e282ab03e6 0x271633887e30ace 0x17324f5c51b0a69)) (q (w 0x27ee15583d713f6 0x17a2510c59b0a91 0xb9a511c2cd0c2e 0xdac1264a2583d6) (w 0x140c4d0436386c6 0x289e0f385489343 0x193a514c28f0159 0x146c29a8a2b9222))))))) (q (q (q (q (q (q (w 0x1a243434a2d86fa 0x1a2616380d68d0f 0x8c42a5826313a1 0x274618d81e70a92) (w 0xba408c81070031 0x1f3c4de87c7058a 0x28be19e834d06a6 0x27ea518c2c90bd1)) (q (w 0x11824fdc7130eea 0x18ac2e8859113f2 0x27e639687990c52 0xe7c51789fb0d16) (w 0x159403081cf076e 0x1f543f084e50ace 0x271410187cd0c5e 0x1cfe3ab873e938b))) (q (q (w 0x9324fdc10712f5 0x4644bd4a2f8592 0x28d63a685309467 0x121451bc7370d2e) (w 0x28ee27284431473 0x17a251ec1d50a95 0x3dc2314a3f8c2a 0x16841264a4189ce)) (q (w 0x190430a861707ee 0x290e4d083630c8a 0x1594522c4b30bfd 0x18be317847f138a) (w 0x152a523c9bd0c01 0x166c1fb4a49874a 0x27142b28a469497 0x1f8452187c6949b)))) (q (q (q (w 0x293e3ee834d0696 0xb62528c6090c51 0x1a3c1c84a5383aa 0x236429b468f8556) (w 0x1f340f9868e91b3 0x29341048a4f0406 0x27141cf81cf0792 0x159c31787d70aca)) (q (w 0x180424989ee8c5f 0x247c1c5468f8bfe 0x246c29849c58a62 0x27264e48628949b) (w 0xb5c527c9250715 0x285e50b853094ab 0x27ba52bca371199 0xe7c30083d1085e))) (q (q (w 0x124c33349ef80c2 0x1a3e34789ee94b3 0xe3a4f7c4a90bfd 0x15943474a5b8556) (w 0x186c126468f8ad2 0xe444e3862694bb 0x273c10b4a5f869a 0x213403b82ab069a)) (q (w 0x7cc10183111072 0x1a5c39b88cc939f 0x298e2ca862694c3 0x2322532c6091459) (w 0x1a2c50948c98262 0x299e03b88c89427 0x1d5c38c4a699062 0xf74536c6d914d7))))) (q (q (q (q (w 0x2112537c2ab042e 0x273c1db8a6514ce 0x26fc16a49cf8406 0x1ad634986b4937f) (w 0xedc5374a6582aa 0x20dc538c07703e6 0x27bc53ac20314e7 0x1a3c3178565139e)) (q (w 0x29de0948152939f 0x273e4e785650c01 0x1e7253cc0eb0fd5 0x1894234892d925a) (w 0x15242a58591074a 0x18a42e8846294f7 0x1a443ce873314fb 0x1a4637686f10d1a))) (q (q (w 0x1a04376c67f0009 0x174c0ea8a7a8e67 0xd3434882d705ba 0x1cbc2314a7f89ca) (w 0xb5c3ce85d90d1a 0x29fa397c6910c52 0x18bc07885670aca 0x153a53fc9cf0f3b)) (q (w 0x2312540c59103aa 0x110c2318a839212 0xb642ec8462950b 0x552543c6eb0e5a) (w 0xd3439748bb9176 0x2a2e18886009513 0x7c41f582410c39 0xc441da85e910a6)))) (q (q (q (w 0x15242a3803b05e6 0x73c30486250b22 0xc4442c4a8d8c3e 0x11743cc8a8d151f) (w 0x146c2984a8d89ca 0x1d3c2728a8f1523 0x12cc2478a8d0d16 0x80c53f845d0bfe)) (q (w 0x15942b3868f139e 0x1a3e2b28601073e 0x53a4e7c0f11511 0xff43124a7f8252) (w 0x82451783049513 0xfb45084a8d839e 0xec00c83b507d6 0xb9a508c5470a92))) (q (q (w 0x22dc36a4a8f858a 0x22de19a85e88dab 0x73c1268a8d0592 0x1a4c36d4a938412) (w 0x14dc4f383d88db7 0x2a56163801887b3 0x284254bc1ff0499 0xe7c3028497091e)) (q (w 0x2a6603b83dc9423 0x8ea379c6930de5 0x7bc54a49f793ee 0x2a3a54dc2ef05d2) (w 0xc445084a9d83d6 0x287a508c061039e 0x279c29b4a9f8622 0x2a8e03b8a6e9543)))))) (q (q (q (q (q (w 0x2a8c3da807307b1 0x9341478285017a 0x103c2f48a110c36 0x115c16383ed0806) (w 0x7ac00c83b5011a 0x15241d2803b03ce 0x73c1db839f0a8e 0x2582142c06103e6)) (q (w 0x2364312428f8d16 0x115c16385e90c0e 0x73c1cf81ef0032 0x2a7a1ecc59100c2) (w 0x152c20683b50072 0x187c1cf828507b2 0xf660788a86850b 0xf6423481d51491))) (q (q (w 0xb5a1ecc0f10e5a 0x2a1e2e98a118d22 0x273e4e7834d01e2 0x13945518aa59062) (w 0x186c16685e8954f 0xa141018aa6859b 0x159c2b281f3076e 0xa16272845d0c5e)) (q (w 0x19ba553c6df0475 0x17443124aa986e6 0x2aae395879708c6 0x932556c71f07c9) (w 0x2a52557c36506be 0x2a5617782e903ca 0x18a2558c9c70c55 0x1e642308ab38ba2)))) (q (q (q (w 0x1de255ac68b0e5a 0x2ade3a987798ef6 0xf7255cc5370b9a 0x279c1eb4abb9542) (w 0x184c52c85fe957b 0x216418d8a9494b3 0x210a55fc0d901e2 0xedc560caa30406)) (q (w 0x115c5114ac383e6 0x7a40f18019049a 0x2b1627389849447 0x17a419b81a50ffe) (w 0xed422a8039006a 0xe9455f824d07ee 0x18d4316859d0b36 0x288c2a4854b0c6e))) (q (q (w 0x22a4551884503fe 0x73c1db839f0ce2 0x159c2b2806103e6 0x69622e8ac30792) (w 0x1ffc07883a51589 0x87452188590a96 0x18040e781ff1316 0xedc551498b9152)) (q (w 0x1bac3cd86ac957f 0x262c5388844958b 0xe7c56181a514b2 0xf242b385690aca) (w 0xb7c13281f0834b 0xec1da840b0c8a 0x87422e81cf0a8e 0xfdc30a89d6843b))))) (q (q (q (q (w 0xe7c10e85890b36 0x15942ff848f0c02 0x128210ec3c90ace 0x69432382fb0a5a) (w 0x18541e4862f050a 0xbcc2fe85670bd2 0xec2a3498b843a 0xe7c4c584570032)) (q (w 0x159c2b28061039e 0x1734349877e9317 0x115452546938e0a 0x262c2c4862d0bd2) (w 0xf242b3839f05e6 0xe14182421d843a 0x275e01b82e89317 0x7b400c82cb1315))) (q (q (w 0x8245498241073e 0x73c1db8aa3107e 0x125c247864703e6 0xa140d2821d0c0a) (w 0x1842b285670c5e 0x87613282e8834b 0xfb42c483b50a8d 0x1840e7839f1446)) (q (w 0x7fc22e85670aca 0xb620d2c1a503d2 0x1dec38b498b81e2 0x29e2511c6b10e2f) (w 0x18b42a44a4b81e2 0x55253cc5e914b3 0x139c3f54ac79446 0x2b2e51083f69593)))) (q (q (q (w 0x69a524ca491309 0x3ac5244acd812a 0x292655187e909ce 0x190a567c311151d) (w 0x20fc4d08ad18b3a 0x123c5498a59073e 0xf245218605092e 0x29241048363073e)) (q (w 0x73c41f85650ace 0x26861db81f31546 0x20fc1cf84551595 0x268452182f314f2) (w 0xf240e7839f0412 0x20fc2b285671492 0x18bc1db81f31546 0x1ed20d2c203034a))) (q (q (w 0xf724d0c07700e6 0x292603b8a43958e 0x55452cc8b90a6d 0x2b1e18888bc94f3) (w 0x1192565c59d0a91 0x174c3274ad3874a 0x2b5e48c86ac95ab 0x138c2304ad988ca)) (q (w 0x19ec33c800495b7 0xa140d28ac08cf3 0x69631781f3076e 0x159418884b30c09) (w 0x1dec36b428588ba 0x552560c6b10cf7 0x2b0c3174add80ee 0x2b7e1db88cc9587)))))))) (q (q (q (q (q (q (q (w 0x122a570c4e70a61 0xdcc5634ae38252 0x145452b4ae58252 0x29762c78a5c94af) (w 0x2b9e2318ad7029d 0x262a574cad708c5 0x295a575c1c50392 0x273a576c4e5076e)) (q (w 0xa144264aef89ca 0x6945618aed0f3a 0x6cc29842858c5e 0x1bf43a7814f071e) (w 0xaac1ec868b0d5a 0x159c2b282031072 0x3c41db8a8501e2 0xf6452b889287b3))) (q (q (w 0x21121ecc671076e 0x2a16101879d9546 0x2b0e1db867103e6 0x2bb639b8697129d) (w 0x110c5618513118a 0x1bec4f24ac3876e 0x1e2c3574af18556 0x53c57ac6ff15e7)) (q (w 0x4ac57cc38f15ef 0x6bc0a74afb86fa 0x14d43a8868d0d5e 0xf9428b85ad084a) (w 0x237c33f86810e3e 0x2bc434b872715f6 0x217c40a888b01e2 0x27920d7c3b70556)))) (q (q (q (w 0x554357868d0dfe 0x80c41c82ab035e 0x138c26b8ac31126 0x6be33880f107b2) (w 0x80c34b8af11061 0x216422188c50e6e 0x621ecc3b7109a 0x53a46fc9fb1466)) (q (w 0x2bc60948ac381b2 0xdcc19e8ac705d2 0x1aac37d838f0722 0xaac46287370d2e) (w 0xc4446f87e90ffe 0xedc1cf8203058a 0x6bc1ec8061039e 0x18bc0d282850ce2))) (q (q (w 0x28dc46241af8886 0x139c52b42858a26 0x6be31783b7035e 0x80c1eccaa31071) (w 0x6bc31781f3076e 0x184c33441af834a 0x295e22188c491bf 0x242e1c8890b0e59)) (q (w 0x291257dc131029d 0x159422e81a5035e 0x6be1cf83d0834b 0x2916076806f02a9) (w 0x19fc34680050d5e 0x1b7c29a86810ea2 0x2a8c40088310476 0x185c2c1824d049e))))) (q (q (q (q (w 0x192c1bb837b0b1e 0x112c46181330bd2 0x122c1cc84410ba2 0x1a5c39b87a5090a) (w 0x7cc1db8513129e 0x73c17983110ace 0x1e7431785650c02 0x237c31781f3076e)) (q (w 0x1594300820905ee 0x24e439b467f8ad2 0x29843a646818722 0x80c33f468d8a6a) (w 0x29cc25483d88cff 0x7cc1db867f0406 0x15942ff81a50c5e 0x18bc0d28a748cff))) (q (q (w 0x122c57288c28d5f 0x144c39b87a5118a 0x1e9626a84768dbf 0x24e60f983b707b1) (w 0x24e4539c44f0941 0x80c2b2860505f6 0x1a361db868c9273 0x29d6126862d1461)) (q (w 0xedc254868d07b1 0x18bc357851b03e6 0x1404477468d8406 0x231447f84410fd2) (w 0x1a5c34587370dd6 0x20c429a874d0e9e 0x2a8e1cf83b7157e 0x270a55fc07713d1)))) (q (q (q (w 0x12642f4858f0c2a 0x2a8c49c83d9085e 0x7cc0e783b7073e 0x1abc28d856700c2) (w 0xbcc101862f0cfe 0x1a362b2868d0c0a 0x224a49cc37d0715 0x1a3454249c38a2a)) (q (w 0x19c431781f3076e 0x280c54a468d8cfe 0x1e740e781ff0636 0x19c40f983b71152) (w 0xe7c0e7806112ae 0x102c27b83f683ff 0x12a4227847908ee 0x28223cec39f07a2))) (q (q (w 0x18ba504c1cf058a 0x1e9c36f4a7194e2 0xf6428985350e9a 0xedc41f879d0792) (w 0x73c030895703e6 0x7fc5388203073e 0x18bc33f86af0d1a 0x114c0f7801883ff)) (q (w 0xecc2a5467f8bd2 0x1b7e57a81528d1b 0xfcc12683310cfd 0xba413284a907a2) (w 0xc441628a9f0c0a 0x73c1cf89570412 0x19fe2b3856500c2 0x1e76136833106e1)))))) (q (q (q (q (q (w 0x19fc5388203106d 0x298437d41a5834a 0x19fe1a682ab0722 0x6ba4abc0ed02a9) (w 0x145429a4a7180c2 0xb5c2e98628950b 0x1a2c3758799152b 0x29c425489689547)) (q (w 0x86e10d854892d3 0x54a572caed0915 0xaf41824aed9446 0x2bfe1db8a6695fb) (w 0x18ba580c3b308f9 0x2244101884315fe 0xeb451e4aff83fe 0xfdc34586eb05ba))) (q (q (w 0x17a40aa89db0d5a 0x1ff4179834b01d2 0x113c4b4860500ee 0x210c57f83c90952) (w 0x1840e7839f114a 0x1abc0ff85670aca 0x270251ec62f0406 0x276c1fb8a1709aa)) (q (w 0x17a4284858f0c0e 0x181417d82f30942 0xe7c1e484a9089e 0x159c2b28061039e) (w 0xbce51e834d0d5e 0x23bc3f98a670fd1 0x1840e783b7073e 0x53c0d9838a91df)))) (q (q (q (w 0x1e6434586ad0dfa 0xd3426a8629142e 0x196430e48ef91de 0x163c54983050482) (w 0xf6232cc5e10bbe 0x1bac16b85d90912 0x1ab434b868b0e6e 0x1964094814f0d56)) (q (w 0x7cc1db88ef0bfa 0x181c2ef834d0ace 0x28f41798a7107e2 0x18bc0ff86af0406) (w 0xedc28a8ae48d17 0xf661db83d90252 0x17f423b84d51431 0x1a2c06c83d90cb2))) (q (q (w 0x177c3038a7107e2 0x1abc0ff856703e6 0x28f41a6862f0406 0x11b44ff43d985e6) (w 0xbdc17e86050bd2 0x22fa17ec6730cde 0x1ab453f468b8a36 0x1e642fe879b0cb2)) (q (w 0x13b4283862908ea 0x181c1ec818f01d2 0x159c2b282fd0bbe 0xfcc35781ff0ad2) (w 0x18bc21783f107ce 0x211217eca3d069a 0x26fa32cc8390a26 0x18a431585d30b22))))) (q (q (q (q (w 0x25843cd86eb0f32 0x28f41a685670aca 0x114c16585e88d2f 0x13b41ec89b10dd7) (w 0x73c51e82fd0d2e 0x1abc2b38061073e 0xbf4534884c85fb 0xf240d2862f076e)) (q (w 0x299c42142fd8406 0x1a3c3008891062a 0x15941db83c905fa 0x1d6217ec1ff0c5e) (w 0x1a3e06c83d994ca 0x1dc28489a90a62 0xc5417d88310942 0xe7c1e884a9089e))) (q (q (w 0x1fac276885300c2 0xbcc42b885312d2 0xe7c1e884a90c0a 0xbf40d281ff0c5e) (w 0x69603085650d5e 0x1d543ab870313b1 0x1e843788a9483ff 0xbf618b860485e7)) (q (w 0x6942b2862f895e 0x2fc04c843a8d2f 0x14da357c1bb0172 0xc5c0d24799923e) (w 0xf5c1d28a0691df 0x80c38888310556 0x216446287370f4e 0x215c42686710886)))) (q (q (q (w 0x159c1db81f31096 0x23bc30284ad0d2e 0x116a39bc1a50aca 0xcc445e85e90272) (w 0xba4132824d0656 0x23dc1628209153e 0xf441f983f10e6e 0x73c4778605095a)) (q (w 0x159c2b28061073e 0x15945238697034a 0x181234bc1a50292 0xc5c2b28737895a) (w 0x1c4c1eb4969834a 0x1e0c03586ec9353 0x3e41f2871f14de 0x119426b84e301ca))) (q (q (w 0x26a43cd872d08c2 0x228c43988290886 0x1bb41d289fe8ddb 0x1a5c2b383b703e6) (w 0x80c42188910aca 0xe7c1e8841907ce 0x29d2376c96900c2 0x242a48acb08b6)) (q (w 0x17a238fc3b50076 0x7c4164800908b6 0x152c316859d049a 0x6041c2472d8a8e) (w 0x1c7e38f872c9353 0x82416781cf0dda 0xe7c1e883f107ce 0x80c2b3896900c2))))))) (q (q (q (q (q (q (w 0x2212376c5650d2e 0xf9c1f886ed0e3e 0xe7c0e7896907a2 0x80c10482cf00c2) (w 0x18042b285670d2e 0x1a5e0d283170aca 0xf42376c4af0c09 0x1bb434b83f30e6e)) (q (w 0x1594030839f062e 0x102421d4697834a 0x1b42204c0bf0172 0xaa43e1471f8f4e) (w 0x139c4bc8a408e5b 0x3dc50847378886 0x293c16a497986b2 0x26fe1ac8a169363))) (q (q (w 0x17a24edc31f0dd9 0xbf219cc339066e 0x145451d4a07895a 0x27e2508c697076e) (w 0x159c2b2834d051e 0xdba147c69709ca 0xabc1c6432f865e 0x1d5c381839093f3)) (q (w 0x28ee29b87558eaa 0xe4251ec2a90721 0xaac28a8a479242 0x1bb4101883714cb) (w 0x1a5c1a681a50aca 0x1a5e14781a5062e 0x159434b862f10f5 0x1594503828f034a)))) (q (q (q (w 0xc74302428f834a 0x1bb4508884a8d2f 0x21342b281a511de 0xdc2147c28f12d2) (w 0x7bc1754a1184ca 0x29a60e78a9a94cf 0x17a454680d108b5 0x99412683310656)) (q (w 0xe7c0e782c5153e 0xfc453482090ace 0xa3c47b83d107e6 0x73c4b488ef0dda) (w 0x6942b28061073e 0xa3e25785fe834b 0x1b5c3bd86b102a9 0x10342a443d1842e))) (q (q (w 0xe9423e43f38a96 0x1dec35881528acf 0x23be10b86d78dae 0x11e247bcaf70721) (w 0xd4c1c84969889e 0x25e6279897894d3 0x29c6292837d0c9d 0x1812496c92d0c51)) (q (w 0x1dc1e84a758952 0x2a4e03b821687a3 0x194e2aa85cf0ca5 0x2a5600a8011028d) (w 0x122454dc5d50aa9 0x3ac27988f495ef 0x24b6496846295ff 0x169c3254b0389e6))))) (q (q (q (q (w 0x2c1e2798462960b 0x1ea24d2c9a50c95 0x9041c24b098f16 0x14ec2b74b0b847a) (w 0x51a587c575161b 0x932588c009000e 0xcac1b84b138b72 0xb144eb8ace962b)) (q (w 0x50c22b84a293af 0x2c660a18870962f 0x2c6e460890908c5 0x153258ec5750c01) (w 0x2ba40a64b1f874a 0x24f649e875a95d3 0x2c862ae89170911 0x288e1ee8a230299))) (q (q (w 0x2c8e02f8061060d 0x2a3c064803710e1 0x1702592c2c505d2 0x17542ad4b278862) (w 0x2cae29d856c9653 0x832596c78b0eed 0x267c1828b2f851a 0x1dcc2e54b318bce)) (q (w 0x2cd602a81729667 0xc1c1828b23165d 0x1222597c1410946 0x110c1de88f51212) (w 0x5d401782ea9213 0x2c243af4b378226 0x269630489a49613 0x26b23b0c77b0ec1)))) (q (q (q (w 0x2cbe597877b8282 0x11e238fc71f0eb5 0xedc2b9475b8a86 0x7cc09483069673) (w 0x5cc016816e9677 0x2cfe2ba8604967b 0xbac174832b1421 0x1c5659687149423)) (q (w 0x26cc3c44b2d8b9a 0x26ce2f686290f13 0x234c3c24b418c12 0xef42f6848b1687) (w 0x2d1e48288be968b 0x265e2f6899708c5 0x22925a4c5910a99 0x169c43e4b4b8c7e))) (q (q (w 0x21f42218888969b 0x25be143896e969f 0x1c625a8c0570add 0x252e1ee87199296) (w 0x11e25a9cb430bd9 0x169c4d24b55822e 0x61e0c384d2934b 0x125abc44f16a9)) (q (w 0x98c2a646878d0e 0x2d6e03a83de96b3 0xe125aec20b060d 0xdf447d4b5f8656) (w 0xe061c1838091f7 0xc0a5b0c24706e1 0xe0c3348b638522 0xa341834b658c26)))))) (q (q (q (q (q (w 0x19425b3c2c5117a 0x2da62d3838d12fe 0x2d7e45e8b6716bd 0x2da210ec21d05d5) (w 0x19ba5b4c52506fa 0x13cc47d4b6b8b4a 0x44c53348fb86a6 0x1c16383870496db)) (q (w 0x2dc63d78b6f871a 0x22f25b9c37d0719 0x27742434b758702 0x2776304852514e2) (w 0xba25bbc25f0569 0x1ec25afc2c516be 0xef45904b79855a 0x2d945014b218b4e))) (q (q (w 0x1c0914b7b858a 0x1741814b7d801e 0x2e06584865096ff 0x2e0e1de85a70aba) (w 0x2c1a3afc78b0ebd 0x110c58d478b81ee 0x1b0638386c09637 0x29c25c2c6090c99)) (q (w 0xdf44ca4b878c12 0xf9450e870a9713 0x2e1c1be8980943b 0x2e362ee854c9717) (w 0x28a2465c0351195 0x163c30e405980b2 0x16fe2c585be8c3b 0x116a1e9c39f07a5)))) (q (q (q (w 0xe741da445b8742 0x8360e7820c876b 0x168a2e0c58b0b81 0x7340f845a38b12) (w 0x1e76319879c83e3 0x25ba514c4ab16ad 0x162c593496f839a 0x16662c08598964f)) (q (w 0x7ea0fcc1c703f1 0x72416141fb838e 0x11361cc844c8587 0xf1a1d5c3950755) (w 0x160c2da43c7872e 0x76e0e281da8b6b 0x26ba0eec1c503b9 0xc444eb49af905e))) (q (q (w 0x28062c48a0093af 0x26fa20fc521083d 0x4c04e49bf89da 0x1a163428004813b) (w 0x1233ec67d0009 0x1a5402840058d06 0x1a0e36e823a80a3 0xb0a11dc6e10475)) (q (w 0x1bd419442c38dce 0x1a5638e83e48653 0xf9236ec72107c9 0x1c941f246e18e46) (w 0x1096393842487cb 0x1afa226c7290899 0x1e9c02846bf8f4e 0x10963d3842480a3))))) (q (q (q (q (w 0x1a82194c79b0651 0x1d5c35946a18eae 0x1af638386bc8d67 0x1a52341c7930d05) (w 0x1e5433e46958f26 0x1a963c186a48cfb 0x1b2a362c7830d89 0x1e0c38546cb8f06)) (q (w 0x1a763b7869c8dcf 0x8ea002c76f0009 0x1dbc36e423b8ede 0x1a7e3a5869e8dbb) (w 0x1d1a37ac74b0e19 0x1d2c34247078e96 0x1b863a586e08d0b 0x1aa2367c6f90d9d))) (q (q (w 0x21b400c46a98df2 0xfbe1f780188df3 0x621d0c3a10031 0x202c00c439d873a) (w 0x1c3643580188e17 0x621c9c3930031 0xe8c00c439f873e 0xfa61f480188747)) (q (w 0x621fac3f50031 0x217400c471d906a 0x1c8e43a80188e43 0x62392c8790031) (w 0x219400c472790c2 0x1d1e3e980188e53 0x623a5c8490031 0x5c1fb40198fde)))) (q (q (q (w 0x1d5e40783f6802f 0xfda006c00d07ed 0x208c3ab40138026 0x1be641186f887ef) (w 0x1c32385c1c30e15 0x20341c9470d9042 0xe8e0e983a28727 0x1c8238ec8030e39)) (q (w 0x20ac39147219026 0x1c9641787248e47 0x1ca2393c8170e4d 0x1f2c3a347299036) (w 0x1d2e403874a8e8f 0xc2200cc7e70031 0x15ec4e84757951a 0x276003809c8edf))) (q (q (w 0xe423c1cb490c55 0xd343fe47939326 0xafc4fb47958696 0xb5c0ec879b8582) (w 0x5c43847a785ba 0x1f4e450800d0026 0x1fbe09e81390739 0x21c2405caa30df9)) (q (w 0x15ba407c13d0272 0x9b432048238406 0xade14382b6906b 0x21260f382c705d5) (w 0xe2a42ec3810609 0xdf4430c5f11322 0x21ae1a5879290cb 0x21b608281150e39))))))))) (q (q (q (q (q (q (q (q (w 0x213a43ac34b10c9 0x147c3704879877a 0x169c42749d18a46 0xb140f282ea951b) (w 0xd341a987ea96af 0x267c10083a0971f 0x2e4e101856c9723 0x128a5cac98305a9)) (q (w 0xdc1734b978252 0x111c22289f49733 0x55456b84689737 0x129a56bc4e701d6) (w 0x268c16b4b9d8a12 0x1cba5cfc9711232 0x12a4301472f950e 0x7d40fb89f6950f))) (q (q (w 0x27de309866a83eb 0x1c824cec50d1339 0x177c2514ba1820e 0x14dc4a085cc9747) (w 0x2e9628785309283 0x2e9e2d285090ccd 0x2ea62e586490a69 0x2eae2c085830b8d)) (q (w 0x2eb60e381c50425 0x2ebe27380eb08c5 0x2ea63ac877f1751 0x1da637087690b31) (w 0x135c28689291339 0x2ec633d878c933b 0x135c2304bb38bee 0x2ede26b8ba4976b)))) (q (q (q (w 0x2ee606f812b029d 0x246447c88c308c5 0x2eee298874f0e9a 0xbb25dec5270fa5) (w 0xa2c5bb4bbf83aa 0xd7411d86f69783 0xd7600286a68477 0x190237bc11d08ed)) (q (w 0x13dc3e94bc38822 0x184c49b86410822 0x2f1e06d8684978b 0x22a400680130e49) (w 0x24dc2c885c49793 0x2f3609781529797 0x160c2e24bcf80ce 0x10842e24bd18b02))) (q (q (w 0x2f5603b815297a7 0x14da5ebc1450e49 0x189c4514bd989ca 0x18925edc5810b0e) (w 0x18343144bdd8b0e 0x2c621a3c34717bf 0xe542304b19828a 0x3640aa4be18732)) (q (w 0x2f9616282ec97c7 0x8525eec58117b9 0x18aa5f3c1c7038a 0xd0c5ef4be984a6) (w 0x3fe1ae80fe97d7 0x5521aec04d0ab5 0x1aaa5f6c06d01de 0x10842aa405180a2))))) (q (q (q (q (w 0xd76025835c97df 0x54c5f8c6b50f21 0x5fc0db4bf38be6 0x2fde03b821497eb) (w 0x1d1406f80db09e9 0x2fe655686dd0e66 0x2fee17685e10c81 0x2ff62c385830c95)) (q (w 0x2ffe1bb86110c9d 0x11ea600cbf10be9 0xcf41c54c03889e 0x301e2c8863c980b) (w 0x3fa604c5170a69 0xec1ce4c0b818a 0x1bde22786f6981b 0x303e1a183750715))) (q (q (w 0xbb213cc27917e9 0x95c5f44bf581b2 0x304608f872297d3 0x304e0aa8ac10431) (w 0x11ea60aca6b0f1d 0x193a60bc44f023a 0x7346064c1986e6 0x306e1bc838e981b)) (q (w 0x141a60ec6110c99 0x1e3260fc4790816 0x308e2f98c218ec2 0x14c4612c8b902a5) (w 0xa6c15186e2984f 0x3400987269853 0xf7a615c88d002e 0x85a4f3c53513ce)))) (q (q (q (w 0x1fea616c38f139a 0x113c2534c2f86a6 0x1ad45f18c029863 0x14d44f38759074a) (w 0x2bcc37f838a97c7 0x30d657a81549867 0x1f4a61bc8f90ca1 0x2fb261cc50309f6)) (q (w 0x1c5c1ef4c3b8d6a 0x19ec10c4c3d8d62 0x4a41db84a4987f 0x310e28d88ae9883) (w 0x1cca622c457094d 0x2f3e5e78bb917da 0x285a623c3a507b5 0x2722624c51b0c12))) (q (q (w 0x1b824e4c4ed06a6 0x2ab2625c5170a1a 0x2ed2626c5170a1a 0x5c5e44bb5888a) (w 0x30dc3a64bc99152 0x113c2548476986f 0x2e5e1db8b96989f 0x24da628c91f0a61)) (q (w 0x29dc1834c538ce2 0x30b437f81f315e6 0x7cc6164a77871e 0x315e0d9815298ab) (w 0x2eea62cc4e50a61 0x199c4544c5b89ca 0x7341734c5d8b1e 0x162c62e4c5f83a2)))))) (q (q (q (q (q (w 0x31861db84a698bb 0x22e429a4c638252 0x62633c15518cb 0xe7a634c11d023e) (w 0x2ac41c84c6b8216 0x31a2558c3510b2a 0x13e41fb4c698216 0x17a2636c019073e)) (q (w 0x2c5c24f83a30cae 0x126c4d68b308caf 0x31c648d846298df 0x2e641744c738a62) (w 0x31d614985be9733 0x18725e1cbc318a5 0x115c1d04c778992 0x14c4488864a98f3))) (q (q (w 0x47455782e89223 0x31f607587f298f7 0x31fe28d837d134d 0x2fd214fc29f1835) (w 0x32060a78bf5867a 0x14c2641c3b7093d 0xe541eb494d929a 0x146429a4c85872e)) (q (w 0x32260fe8302990f 0x17c2645c527093d 0x17444d94c8d8f0e 0x15ac0d2856c991f) (w 0x324e1a686269923 0x17c217849d035d 0x325e068845a992b 0x1e3a64cc4ad0c05)))) (q (q (q (w 0x4a41844c9b923a 0x327e08782e8993b 0x32862d3860911f9 0x1942651c7790b89) (w 0x16442a74ca58f5a 0x2d4602a8b50994f 0x5c2654c3bd13d1 0x121a655c30700aa)) (q (w 0x243c2434cad8ba2 0x504250490f8a62 0x17b464d8534995f 0x26fe30489be9963) (w 0xd64659c5d1142d 0x14c43a789190f16 0x15a4106478b89ca 0x2eea65ac0610522))) (q (q (w 0x234c4584cb789ce 0x32ee4cf84a29973 0xabc55c4cbd8282 0x33061d28b48997f) (w 0x1284661c42f07a5 0x331e22b84a3198b 0x33262d483bb0aa9 0x146c665c5a70ca1)) (q (w 0x2adc29b4ccd86fa 0x14c0ba4ccf8b96 0x17444874cd182de 0x2e9c2aa4cd3942e) (w 0x18aa66ac3bd1162 0x18444a84cd791b2 0x1944327841d0b5e 0x107646988f9090a))))) (q (q (q (q (w 0x11ea594cb291161 0x150431f4cd98a8a 0x404086871c99b7 0x169c39f8ca499bb) (w 0x234c2434ca59162 0x15d429d854699bf 0x2d8a671c59119c3 0x47c5334b638526)) (q (w 0x339e22784a299cb 0x1c72674c1070e39 0x2c3a675c11f0216 0x2dfc5634ced8416) (w 0x2dec3204b7f858a 0x337a677c6130ce2 0x14d4516874d0ba2 0x33c61de848a99bf))) (q (q (w 0x171a679c05d0419 0x28ac2984cf58532 0x15d429d8c909457 0x33e62d6864a99ef) (w 0x16b41dc841f0849 0x155220fc8f911a6 0x25142e24917922e 0x19ac5b18a5c99f7)) (q (w 0x299a67ec3810cda 0x266c57b4cff8232 0x36410e4af791a6 0x2a761b28a9c9a03) (w 0x33a2681c14519cd 0x11244874ce98232 0x335a682c4d90a16 0xe42683c4e90b26)))) (q (q (q (w 0x19325f4c35117d2 0x118a684c609120a 0x2e12260c4bb0982 0x26625c2c5a506e6) (w 0x26661ca839901e2 0x11da685c53b0bd1 0x1182686c4750072 0x13945f04d0f9232)) (q (w 0xba41638c0c97c3 0x3a40a74d1185de 0x3ac27384689a27 0x345e2d28cf69a2b) (w 0x1eb44318d198ca2 0x2b8268dc73f194a 0x25d416b4d1d8a26 0x347e28a890e92eb))) (q (q (w 0x348618c81e705dd 0xb5a60acc1507b5 0xe5c1ed4d2381ee 0x9a40f84d25872a) (w 0x1dc38c8d249a4f 0x34a628086429a4b 0xe42695c6c503b5 0x10bc2514d2d8e0a)) (q (w 0x12a42504d2f8942 0x34ce18e82e89a63 0x11e269ac67113ed 0x11da69bc4770816) (w 0xf244684c1f983e 0x34ee2948d309a73 0x128269ec5750bfd 0x129269fc49f00be))))))) (q (q (q (q (q (q (w 0x12a469f4d418796 0x2e042aa4d43889e 0x35161da854a9703 0x7c26a3c05d0945) (w 0x3c42324d498b3e 0x17fa6a5c3950732 0x31d43354d4d8a7e 0x1c646424d4f8cce)) (q (w 0x179c31c82e88e33 0xb5a6a8cb5508fa 0xf2c2534d538696 0x355e08889669aab) (w 0x53a6acc44f0956 0x2b661ca839915b2 0x35026adc45308ed 0x9bc2d14d41827e))) (q (q (w 0x357629d854a84df 0x119260acc150bd9 0xd44531497592ea 0x357e15785ca94c7) (w 0x34fa6b0c26d0b45 0x29ac6424d6388aa 0x359e2aa87631acb 0x172a6b4c9b70dfd)) (q (w 0x1de42e44d6b8556 0xe5c68d84849adb 0xb5268dc5130732 0x23546424d6f869a) (w 0x35ce1cc88b11ae3 0xe6c1cb85a71acd 0x35d648986509acf 0x14d26bbc111189d)))) (q (q (q (w 0x4ec1c94d798a12 0x4544dc4d7b827e 0x113c2508d7b1afb 0x14542984d7b8956) (w 0x36061e9849e9aff 0x257608b84ab12b9 0x21ba6c1c4550941 0x361e17e8d858e32)) (q (w 0xe2a6c4c2cb060d 0x80c1164d8b8696 0x21dc2898d729b1b 0x4f46554d8f8ce2) (w 0x217c28a8d729957 0x218c23c844f1b23 0x3656155838c9b27 0x21cc3b283590e0a))) (q (q (w 0x7cc1b98d8f0ab6 0x113c4cf830510be 0x4f41cd83970bce 0x13545508c848ecb) (w 0x211c3f6876508ea 0x45408b81110726 0x20cc3018d93020a 0x1c5c642476590c6)) (q (w 0x363c4398be10e62 0x169c4d347318c06 0xdcc32f88770556 0x10bc1e980610612) (w 0x20cc25184a10a12 0x2e02550c14110c6 0x197c28488770b4e 0x2c8c18284a506e6))))) (q (q (q (q (w 0x5045508b310bce 0x1d9442d873110be 0x15ec59f860310c6 0x361c1cd880d072e) (w 0xc5c6c247319b0a 0xc2a398c7310ecb 0x35c42444b8192ca 0x217c0948399072e)) (q (w 0xe043ab4d878282 0x152a6c7c869101a 0x15d46708d8f04d2 0x361c38c886f062e) (w 0xdcc68d4d8f8a76 0x152c42f82690eae 0xc5c256857519c2 0x14ec6c3873110d2))) (q (q (w 0x9a66c28d8f10ee 0x1c6443784ad1b21 0x9a6398826910c6 0x180a398c6710c05) (w 0x13546034d1b895e 0x361e1018306980f 0x5c26c7c11705d5 0x32f26c8c0310072)) (q (w 0x1e4a65ec05500ae 0x365e1a68d938556 0x14246bd851510bd 0x321438b87530a6a) (w 0x366615e82d69af7 0x18042ba8cd510c5 0x2f8443986710c26 0x21dc64287131232)))) (q (q (q (w 0xe6c1cc8397118a 0x35943b18d7b10b6 0x197c296439b9ae2 0x2cc41828b23094a) (w 0x180c2bd8aa10bce 0xf9c1f58b3f05fa 0x5042568d91076a 0x9a4406839b10be)) (q (w 0x190a134cd851af6 0x40c175439b89aa 0x308c2ad4aa183ce 0x308e36581fa97c3) (w 0x7c2134c76504d1 0x79c50f426784ce 0x34943e84765861a 0x29843c24cd584d2))) (q (q (w 0x35961a6838a9a4b 0x4c00680170e41 0x44c3904d719102 0xf3c63c4d7b8206) (w 0x170263cc4a50942 0x29345204d858516 0x12ec1f24a4d89ce 0x182446d4d9187fe)) (q (w 0xec0f84d9b89ca 0x156c13f81f89b3b 0x14ec4114d9f8aaa 0xc4408e82ea9b43) (w 0x15045674da3858a 0x2a2c3098b7b0c7e 0x39407c86869b4b 0x36a62728ab49b4f)))))) (q (q (q (q (q (w 0x3400980170e8d 0x42c3444dab8fba 0xe0446f4dad88a6 0x9b4195824c9b5f) (w 0x89a6d8c6410c7a 0xb5a6d9c037005a 0x1154645479b8f36 0x18241ac89b49917)) (q (w 0x36d6089821c936b 0x8aa6dbc4b102dd 0x36e604181e10566 0x36826ddc59f0a99) (w 0x96c3154da18aee 0xa5421c85be9b7b 0xd5c6de82d49b7f 0x2eb26dec8d712e2))) (q (q (w 0xef4155855b0e3e 0x72c0e385751032 0x7140e48d6e8e3f 0x370610888009adf) (w 0x144c27285db1469 0x12bc40a88110886 0x18240e581c9095a 0xd345278d6e946b)) (q (w 0xdf468c4a4f900a 0x234c47c88b11032 0x346622185130e9a 0x2a126e1ca6d07bd) (w 0x12bc40a88111a32 0xabc4b54d19895a 0x6ec3d98dc586fa 0xdcc56388049b8f)))) (q (q (q (w 0x1c141c8838f0696 0x37243ac85349b93 0xc5c0b78dc70fca 0x21c4004dc78a26) (w 0x372615782ab0f66 0x36418b81711b8e 0x30b436d8ba89b8f 0x372e0e281c70422)) (q (w 0x1fc0428cc70e15 0x372c4004dcd8af2 0x372403286051b9a 0x372e06c831702e2) (w 0x34646e58dc71029 0x8442bd88009a33 0x7140e387590db6 0x371e41484e51afe))) (q (q (w 0x1bfc2bd8a051b81 0x7140e383530722 0x173420080929b83 0x1b6c350877f0162) (w 0x24e11a80010db2 0x20042bc8ca91031 0x1a7428a80930422 0x3f40dd86a70f66)) (q (w 0x71c6e38dc10fca 0x5240e280030002 0x2c66e480651052 0x20141a689831add) (w 0x3ea34ec697046b 0x1a6c1c886a5069a 0x84433d80930e02 0x6ec6e687b31002))))) (q (q (q (q (w 0x370405887e5102a 0x40e3816f0d3a 0x52406c81c50006 0x66e480651052) (w 0x200410889cb1add 0x71c18e831f100a 0x247429b4093838a 0x1c2a34dc6f10163)) (q (w 0x1a7603f80851092 0x1dfc40c8d170b95 0x84453786db077a 0x35bc402869d1002) (w 0x205440884e50d36 0x24c00084ad095e 0x7140e380651b92 0x20b4338882901b2))) (q (q (w 0x2eb440040019a32 0x35bc19e88051a42 0x1c1436d86f30722 0x204427285370eb2) (w 0xc7411a4093895e 0x2012049c09302e2 0x20443f280f703ce 0x17e425781bb0462)) (q (w 0x200418f817102d6 0xa6415782ab0f66 0x19c441480010126 0x606c8d19105a) (w 0x200410886d51509 0x71c09c870b010a 0x24e0298065038a 0x24c11ac1411029)))) (q (q (q (w 0x2e0c40c40939b92 0x2eb234dc1c70af2 0x2004155838f139a 0x146c1be869b0d3b) (w 0x1a6e3388605105a 0x1f94350c4ed0a65 0x145415787b30376 0x25c448e86fd0722)) (q (w 0x20a46b7834d0de2 0x5d40a088150d36 0x1bc2049c3170126 0x1a6e6b784e5124e) (w 0x20a43388cdf1059 0x205440885150d36 0x4a404984ad095e 0x2a7c0f7870a8127))) (q (q (w 0x24c402813d0272 0x32c2049c0d90002 0x2474542469b8a2a 0x121c48288c28d4b) (w 0x1a9e292837d16a6 0x53a36ac7651001 0x299c38549839802 0xb1440a81450286)) (q (w 0xd4c50b49cb8622 0x3243854b5389da 0x7f450189d705d2 0x70c5638b7f0606) (w 0x300618882c5103e 0x8ba68ccdb316ad 0x2122690c0530af6 0x3464690870b0192)))))))) (q (q (q (q (q (q (q (w 0x2db438548498622 0x2db6162813d0272 0xa3414388490d39 0x1a761b9831116ce) (w 0x33b463f85a71031 0x275c4fd870b1646 0x7ac1558381105a 0x280c17381e71002)) (q (w 0xb140e1881f0d3a 0x281454948498622 0x1f2468cc38f0dfe 0x3332690c2ab038e) (w 0x20643a68db391f2 0x146c273820b0a62 0x45c38583071022 0x1f94690810316da))) (q (q (w 0xe04400882d1092 0xba417381eb03ce 0xdcc34e8a0313ae 0xc44162881f0386) (w 0xcf415588f68d3b 0x364064870b13ae 0x3004400812916fe 0x1a745638b6d0f92)) (q (w 0x2da44e548498622 0xcf410482ab1032 0x207c42482e91412 0x300440082c50606) (w 0x1a76188869d158e 0x1a7441686711b49 0x1a76188881f0386 0x27744168a9d0701)))) (q (q (q (w 0x2dfc0a288150886 0x47408c88110e16 0x20a4188881f0386 0x212606481290d3a) (w 0x4a44e5cc33029d 0x21243f2835301b2 0x2dfc1b9869d1052 0x2acc5834a098622)) (q (w 0x53c356891911ae 0x47c40884f306a6 0x21243f28a090e16 0x1a7441480d90192) (w 0x15d440c48498252 0x1dc36b8be69413 0x1b5642486d50252 0x2322424cac117cd))) (q (q (w 0x2ba2464c077077a 0x284406c84430262 0x20a42798ac7058a 0x2d9c55787e50d3a) (w 0x70c40f83110daa 0x2b061db8aba9567 0x156a5b4c65f094e 0x14244cd84a7076e)) (q (w 0x20b45288bbb0f2e 0x194559881516d2 0x13cc2bd86010462 0x71c08580cd1022) (w 0xcf41b988290396 0xcac126826504c2 0x2abc50880d90fca 0x70c5b3881f158e))))) (q (q (q (q (w 0xc1c10188190d3a 0x1e5e18882c50daa 0x2946016857b0461 0xc1c10087970e16) (w 0x1a741628aaf1422 0xcac126826504c2 0x1b545b381c3158e 0x153a3cbc81f0622)) (q (w 0x21240aa4ab3874a 0x3643cb880100ee 0x207c0e18aaf1422 0xc441628b670d3a) (w 0x34823cbc6d5158e 0x79c40083730292 0xc44162879705ce 0x206236ac6d5158e))) (q (q (w 0x14bc2ba874d1972 0x205427284430a2a 0x2a2c68d8c991022 0x1f2434e88290622) (w 0x340423147978daa 0x1d3c5b6891916ea 0x139422185150a62 0x12bc2568811102a)) (q (w 0xc44162881f0386 0x1b543e4869d1052 0x71c1de855a9093 0x266c5048b698396) (w 0x3006542874d1413 0x40c5918b9118dd 0x36d425284a118f2 0x2b1c5ba865f043a)))) (q (q (q (w 0xb1440f81c30282 0x1e5c36a87c90622 0x300440a47979092 0xc4442486050f2e) (w 0x1eac28d8b048f2f 0x71c2d385570ec2 0x12bc5aa48498396 0x20a4304884896ab)) (q (w 0x1e5c41688190d3a 0xc4451a86049093 0x1e5c41686d50f92 0x21242ba869d1052) (w 0x7140e38bf68d3b 0x1e5e0a289528dab 0x2eb2424c35310c1 0x1e4436d8a358556))) (q (q (w 0x1b52600c5ef17ef 0x30044004bb39766 0x1a74412830d1803 0x44c100870a9867) (w 0x2db43b28aa1060e 0x24c2550cc33058a 0xcf40a7838b0252 0x79c3b282e701b2)) (q (w 0x17dc3c887050d6a 0x30cc1628aa10f92 0x2094600869d104a 0x17d441245f78d3a) (w 0x24c62d28dae8d3b 0x169c2f78c210aad 0x17c45f881549543 0x1a9e09886a696db)))))) (q (q (q (q (q (w 0x2a82595c2091655 0x260a550c1cb038e 0x24bc2434bf18252 0x1c60388154925f) (w 0x1c2a600c5e705d5 0x30860068013002e 0x2b2a619c57b0c01 0xcf43214cb983d6)) (q (w 0x1e4c26a85911a03 0xabc690c5370b9a 0x370636a88009b4b 0x11326e3ca351001) (w 0xc7464c444d8dba 0x372e2bd86049b93 0x129a6e6c40d0769 0x2c126e7c66f0bbe))) (q (q (w 0x28243684dd18a12 0x2c1468b88189413 0x13b429b4dd38c96 0x23d627288f49bab) (w 0x6ba226c4bd0899 0x5aa25ec56d0862 0x20626ebc13d00fe 0x25c46b74dd99b42)) (q (w 0x20126edc5f7100a 0x208a6b7c5f71ade 0x24746bf4ddd897a 0x37866ed8c8c9bbf) (w 0x378e6ed874f1509 0x2baa6f2c3150c09 0x37a64128de792b6 0xb626f5c6f305a9)))) (q (q (q (w 0x3dc4acc5f112b2 0x19426f6c1c9038a 0x138c29b4def86fa 0x7140e489589be3) (w 0x3644acc5f7100a 0x37d634d88249be7 0x1b52619c3151865 0x2bac6fbc6ef0cf6)) (q (w 0x200430083170f92 0x17dc4028df51866 0x37d461988010e3e 0xb6404987c88e3f) (w 0x20140e281c915d6 0x19ec5d64df98bee 0x37ee1558df90dde 0x295c1db88b11bb1))) (q (q (w 0x110c6fc86e911a6 0x20b46fd88010a26 0x20a46fa871f0ce2 0x4c40a9471f9bc6) (w 0x37ee03b86b31bb3 0x20046fd86d90da9 0x180414787c9062a 0x2312147c71f1022)) (q (w 0x374c6d085d1076e 0x20b42898b691032 0x378c414828f0ce2 0x1d3447c899b11a6) (w 0x14d43ac86db1b82 0xa3c338882d0a26 0x1f22147cde31052 0x1c7c408828f0c5e))))) (q (q (q (q (w 0x1b4a5b4c57b051f 0x20041558bad1256 0xc5c301809316d2 0x20140e281c9095e) (w 0x24e38f88110bee 0x2da44008a090da9 0x24e04987c9051e 0xb52147c5010c81)) (q (w 0xd2c3f2471f92b6 0x24e0498df49257 0x293a4adcadf1b41 0x80c1e94a098bee) (w 0xc543004a4f885e 0x17dc575880495bf 0x370606c847896d3 0xe9403b8dc30da9))) (q (q (w 0x12a422780d908f2 0x1b5616c8093102a 0x1b526e9cba9071d 0x17dc40281c50392) (w 0x12a46f246d59bee 0x1b544008093102a 0x1b5636a88010af6 0xc5c0a08001150d)) (q (w 0x1b543e48093102a 0x2eb433d86ef05ba 0x15ec40082ab0696 0x20140e28d570fca) (w 0x2054254844f0bee 0x636a87c90126 0x376c369857b1b8d 0x1f2431780011052)))) (q (q (q (w 0x19ec51a40018daa 0x146c41646d38dde 0x13944148adf0ce2 0x440885370a6a) (w 0x20042bd86f1123a 0x37e440846d38da6 0x1f2236ac6d30002 0x17dc4028aeb062e)) (q (w 0x1bbe36980011022 0x1b4c0008b691021 0x20543778c988003 0x43e486d50126) (w 0x1b4e40f8c208003 0x1b560008aa11049 0x1a7211ac0930469 0x1bbe3c8869d8002))) (q (q (w 0x16b41fd845f0899 0x192c29783d70bb6 0x128c4168509076e 0x177c30386130942) (w 0x20240e580030392 0x23e40498815103a 0x113626a85368007 0x247400188098c82)) (q (w 0x1a743c2878f14d6 0x8d416c82d5067a 0x7140e486ef0de6 0x1712001c5f7100a) (w 0x24dc2c8859d1262 0xed2377c81f0386 0x151c281881d8076 0x28c2498c6450a92))))))) (q (q (q (q (q (q (w 0x2cac247824d0c2e 0x16742e285a50ad6 0x206429d89310b22 0x70c377882d0daa) (w 0xcf43c68779103e 0xb6407b87e505aa 0x20942f687910de6 0x20440e281c90002)) (q (w 0x24c40a80030956 0x2042001c5f7100a 0x441285011bce 0x1c7a377c5f7100a) (w 0x20940e281c9067a 0x24c62fb88050002 0x1b4c1e485bb0ad5 0x19142ce859b049a))) (q (q (w 0x20b436a88191262 0x177430986170c2a 0x24c40a881f0386 0x177600187c90dde) (w 0x1bbc2ee89310c81 0x25622eec0030f92 0x1f242ee87e501d2 0x201400088250006)) (q (w 0x1a72001c5770bee 0xe001880117ee 0x104429385290da5 0x169432089370cce) (w 0x266c16a8557067a 0x71c3c887850de6 0x20140e581c50392 0x184c04988150bee)))) (q (q (q (w 0x20b400088250bde 0xe00188190daa 0x20140008ded1049 0xc41441c78bee) (w 0x46f088248007 0x433b80038006 0x8c417c866e8397 0x14fc2a285a5094e)) (q (w 0x142414c83b700ca 0x25041eb83df0b8a 0x34a41d285910a6a 0x72c28086131806) (w 0x1de43c7891d14d6 0x36416a833d0f1a 0x20545758811089e 0xb6407487e50126))) (q (q (w 0x200434e87910de6 0x72400088251766 0x19d42fb8805038a 0x5aa2eec0030002) (w 0x1ecc0dd80870626 0x28d430988011b4a 0x1de416c80d90cea 0x1f9436d86f3123a)) (q (w 0x71c3c8878f0f1a 0x20940e281c90d3a 0x8d42fb88050002 0x12ac40880030f92) (w 0x24c40a85dd0f92 0x46f441c78396 0xc1a0e5c5f7100a 0x2c5c16584a1149e))))) (q (q (q (q (w 0x32f4042870b08ae 0x205411a831302e2 0x20a22eec1c70126 0x113c1be8a0912ce) (w 0x72c07488110fca 0x205406c85dd0f92 0x17dc40281c70126 0x1776000882512b2)) (q (w 0x1a760428df302e1 0x70c0a083131722 0x115c0e38001104a 0x1f2236ac093102a) (w 0x113c40886d50396 0x20a236ac093102a 0x1bcc3f289671ade 0x25643c880d901d2))) (q (q (w 0x209436a81c70be2 0x20442fb88050002 0x1a741f441cb8396 0xc2436982cb0402) (w 0x197c2938529060a 0x1f240a083130942 0x20540e186d50396 0xc00088250126)) (q (w 0xe2ee882d038e 0x24aa049c5091961 0x1ecc11a816d0376 0x71c5d980750f92) (w 0x1b6c5f3806505aa 0x1e4437982d901b2 0x209400188010bde 0x17dc40281c90002)))) (q (q (q (w 0x9a43e84001838a 0x70e20a826e8007 0x34c20e2c31116fd 0x352c00141c7889e) (w 0x72e08b8d7a8393 0x34ea11ac30d16ad 0x26640014269889e 0x17762c08d9084df)) (q (w 0x331a2fbc3131bad 0x184c5e1469d801e 0x1b562c087688da7 0xa377c31119dd) (w 0xa9c558470b95b2 0x107e290841e8ed3 0x2423d9c51319bd 0xaea047c08f000e))) (q (q (w 0x10f2048c2b9047a 0x1b4a15cc43f07ce 0x144c65242bb8ce2 0x135c27183e4887b) (w 0x40738bc6887f 0x2fec2ef8cd881cf 0xda428086410c8a 0x1dc4f946d3823a)) (q (w 0x7dc03382148f93 0x1f9618886028fa3 0x12bc400c31d0c05 0x112c0968488900b) (w 0x23a44604811877a 0x15ec1144815829e 0x207e1de85549033 0x265a412c6130bd1)))))) (q (q (q (q (q (w 0x1140fc48298baa 0x23a618c8c9e905b 0x8b2495c12d090d 0x14da498c07f0402) (w 0x265e2f689599936 0x121409683c313e9 0x12224ccc0011182 0x47c63549f3877a)) (q (w 0x282622a84a693eb 0x24642778a8908c1 0x1a8c07d4a3591ae 0x270a07dc0010cf2) (w 0x19542f449c38a36 0x15cc2c58b12949f 0x2a8633889f09513 0x118c23483a91735))) (q (q (w 0x2ac600086230b26 0x9fe13a827f0b95 0x1b5256cc5d119f1 0x2bae2e285cb04ae) (w 0x2392489c9131609 0x18425248e5858a 0x15c2524b1380ba 0x147c2434b5780a6)) (q (w 0xafc4674b698262 0x1e9e00087a6919f 0x19e20fac00103e9 0x400246798002) (w 0x19f6000867c800b 0x1a1a5bfc0011735 0x439946878002 0x1a1600086848e67)))) (q (q (q (w 0x1b92371c0010dc5 0x455346e58002 0x1a0e0008682954f 0x30a24a8c00112a1) (w 0x411d4b9b8002 0x2eb60008bce8477 0x3fa5d9c00117f1 0x460540ff8002)) (q (w 0x1076000841c9787 0x369a3cdc0010f35 0x42438e40018002 0x2f3e2bd8de4978f) (w 0x2f9e3ef84ab111d 0x2f9c25484af0fad 0x1fc100822e97cf 0x21ec25687d497ef))) (q (q (w 0x404086887097f3 0x1b7636e874497f7 0x6da3a2c92505a9 0x14b2024c1b50092) (w 0x24841c54925898a 0x2fe2605c37d0a36 0x37925fcc5eb17ce 0x23841834c218af2)) (q (w 0x80c2bb856c9853 0x41f24c6b8a76 0x76c34286c69937 0x1b8c35b8278993f) (w 0x5ca13cc6850e66 0x7e2652c1bb010e 0x1f020fccaa70d96 0x32963fd87df194a))))) (q (q (q (q (w 0x31ca663c5131775 0xf9266cc50b09ae 0xee41eb4cdf8d0e 0x115c0a184a099df) (w 0x3c407487f099f3 0x2a5e0e78a969a63 0x29ca69dc30f16cd 0xf4c2524a738282)) (q (w 0x9c64f4d4b98f2 0x153a64fc2d505ae 0x4c440a41ed83da 0x8f4123836c902b) (w 0x35ee09787329adf 0x15ba6c8c30d151d 0x3ea6d3c205079e 0x142c55640fb818a))) (q (q (w 0x7f45174dc78a22 0x299a517c30910ba 0x19ba6ebc113061e 0xd2c6914ddb8702) (w 0x37861d38cde9a47 0x121a6f1c11f08f5 0x15ca6f3c5250262 0x20742a44de98406)) (q (w 0x16342c483ed0a8e 0x37b60f98572903b 0x2292536ca6d0431 0x162426a84e50c8a) (w 0x37d602b81ae9be7 0x15dc2c6858b1725 0x17a406686f89727 0x16342c78b9905d2)))) (q (q (q (w 0x37e60a083069bef 0x2ec62f98bb1042d 0x37ee0b980c902e9 0x37f609c813d0df1) (w 0x5426ffc60911c5 0x29d440e4e018d6a 0x350c2278d809c07 0x38162ca89509b03)) (q (w 0x33ce1818cf30609 0xf5a703c52b0cdd 0xe944468e09877a 0x16242bd85471c06) (w 0x113c2f44e0b8b1a 0xb14706c58d0b1e 0xc2c1db8ae29c1f 0x229469487f895c7))) (q (q (w 0x15246ce85469c23 0x16342c482431b3b 0x1be46fe89629c27 0x385609e81ae9bfb) (w 0x279202ec05d1669 0x90c15a4b358e0a 0x228270cc2491c2f 0x26544504e1b8bea)) (q (w 0x16342c48a269c3b 0x387e4cf84a0944f 0x2d2a710cb931c31 0x16242c786751bfe) (w 0x191c71088970bd6 0xd2c1a68e109c47 0x38462c4858f067a 0x88c16a82bd0605)))))))))) (q (q (q (w 0xe241b9854903aa 0x389614c858d0b12 0x1c147128e111039 0x38962f887910de6) (w 0x3894713ca2710a5 0x38a63388ade9c4b 0x38a4452834d1c4d 0x15241118e0a9c4f)) (q (w 0x389c1c886ff136e 0x225c14c858d0b12 0x88e71288a11c42 0x10f2713c0f11029) (w 0x12b44468e298886 0x12ca715ce21112e 0x389445083151c06 0xd243724e2d8292))) (q (q (w 0xdf47154e2f867e 0x22844408e2d0fba 0x38ae11188a91c4a 0x214c2458e110d01) (w 0xc0c18482c50252 0x230c45846818532 0xe3c37d88d311f2 0xef418a868106e6)) (w 0x38ac254888d0a26 0x228471088970532 0x379411188a91c4a 0x111ce251142))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,548888),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(36,1288081174635429895),(40,84929621543246900267909127),(44,13825794191),(46,7969822193993922060423),(56,1261030437329993745),(71,92369178460297),(72,11879645328),(73,1826937),(78,38884340957047103400135936313234882695),(84,1153061708313116883),(88,3514460),(115,14942159953224739758086),(125,163423802254450953630540414980),(127,207993875794555023565875363844),(193,9224371956933029240979),(195,619037123143232545580559597714),(210,136904701436071),(215,117661570228358),(216,101715093651496),(225,16913375373),(226,136901949825159),(227,1121518367436087446),(228,186922681524277),(229,815235655193903188),(237,1315075283132653572),(238,1315079681447600132),(246,1062977068563013765),(248,810742502202318980),(250,2150190453584585897409895756611588),(252,32038674249289998237229062),(253,1324114368627269638),(255,23689920553),(262,1035923583082487942),(269,8707908162161151910055),(270,828761849185280148),(273,1058473467660542118),(282,99517144924293),(285,307041168527758110209454997532),(307,810740302977540228),(308,9408960992110882447510),(311,66526158282805),(316,26125523834746536901935366280785028203013233229828),(319,24696447015),(322,572007736050073670),(327,9445872513898264363165),(335,21475221521),(347,105015240130704),(348,1712272),(349,1148557009912176828),(353,1801471740275482642),(358,1148542163887808659),(377,15790975927630359339028),(382,136904768684185),(404,126035017979635242799349786),(407,1135011022027194523),(412,124258908332187),(419,1711436584052023325),(430,1612345298024325127),(433,9335106447525364908189),(448,1148546560659128482),(457,80273342496835),(461,1139548160517439581),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,1459212463857246212),(474,116561924366468),(483,12027736550504854511622),(488,216195324652494868),(489,126457663250566),(492,194065480187912),(498,15053020595190753755202),(500,923326993851793540),(503,932334193106534532),(505,127558517104804),(506,986377388634980484),(507,119860593524899),(516,7600851279873414643848),(526,562167573797991605099480959979389916266540),(527,227057674674255),(530,15237506052525449068558),(542,572013783364026430),(543,15053020596840490975298),(550,2883805),(556,65288783476248604570755208),(557,981902380739747986),(606,70126220951341722831732870),(608,1531276106215890964),(691,990910679572709445),(716,1639378441399271468),(721,138554371571884),(730,13503584176538181550126),(735,131407076245678),(736,139654017433774),(749,1860053722890649650),(750,15053034108739421585474),(763,761196308224704647),(782,1144052860663316666),(791,136904768659609),(809,945894393560854486646461612094),(811,5213210682848442147901098020618372),(812,1144031964371345448),(828,1751936540138848260),(829,3481897),(830,1769950938648330244),(831,4612077870081433215001),(833,1751958533056086060),(834,1823994134176776196),(835,1842008532686258180),(836,7748447747163028619411),(837,210015244755006),(838,1044959372659425413),(839,194073801728008),(840,11400650838089163833364),(841,21542830128),(842,14352044320389790793794),(843,1121523865061073049),(845,991319),(846,1035946675980648595),(847,3318031),(848,193522435866653),(850,3514455),(851,69827109249049),(852,3350805),(855,62266173671216612128178312),(857,3514649),(858,3547417),(860,3416349),(861,3514653),(862,3547421),(863,3383583),(864,3547423),(866,3252517),(869,3252519),(871,3350823),(873,1153060607123431581),(874,37480722203628425615786028),(875,163279154626568),(877,3547433),(878,12876304794493026664514),(879,176473294159880),(880,14942340130748496445506),(881,1819512527466643500),(882,1842030525603495980),(883,3252549),(885,137454121820307),(886,1121523864859771033),(887,77078356174458871761772706),(889,3547445),(890,3318087),(891,8117540288163510395037),(892,129202415255684),(898,3547457),(899,3318109),(901,46733740654612),(902,80273342496875),(906,3023177),(907,3481929),(908,991299),(910,756685010740740136),(911,544968543817842724),(912,954843394345042004),(913,1134987379439861884),(914,1143994578694602878),(915,963850593599782998),(916,1035908187637710950),(918,1134986279256465449),(919,4612100396326377136148),(920,1148557009912266936),(921,1787965337157812228),(923,47834460495901),(925,3449175),(927,3514711),(930,1445688469291941924),(931,684627416702812184),(933,810728206269186100),(938,23689920560),(939,8634116662475946819734),(941,8597155632980245651604),(943,3449191),(944,3481959),(946,12148088980),(948,8389361709),(951,76171514168236915129917576),(956,3481969),(957,118209849352345),(960,833250051756556328),(961,114856291674506783621873724),(964,3121529),(965,563001636172505117),(969,8120664112),(970,138548934582325),(971,968375086901174407),(972,2629724),(973,51177427936563469212387987540404125700),(974,138004615635100),(978,972894631594459229),(979,51177427936563469212387987541813526534),(985,8523538454),(996,83572547723273),(1000,10920936384940078211079),(1001,1117012568181407864),(1010,140754200232117),(1015,887298197302730884),(1024,1153058408301502617),(1026,1153058408100176025),(1028,1585407823303360700),(1029,11843372695856515293204),(1031,1116976830361927800),(1032,1540287703248216083),(1034,423386199433093140),(1036,9187307307807158878372),(1038,15772483796),(1039,1612349146651181143),(1041,1044962122311188649),(1042,1148557008368713906),(1044,544989986912116756),(1046,1324083581899038729),(1050,9445872513899875238061),(1060,68727597416477),(1070,77077654905419305472770198),(1072,8120680508),(1074,8523817020),(1077,66524010643485),(1078,7859069664260307075112),(1080,1116972980930379896),(1082,69827108970525),(1084,1035926876180766772),(1112,1540287703718486098),(1113,1540287703248683087),(1114,626473226892776360600414953525),(1115,1017928977325973682),(1116,2892057),(1117,423388944185589768),(1118,104465954152598),(1119,1720444885033271358),(1120,1540282755446382614),(1121,1720444882952806462),(1122,1540300897388216390),(1123,3468379737509561810952),(1124,56630687637529),(1125,108313439240333),(1126,188022327394329),(1127,11363577188362718978073),(1128,9408812373322977894598),(1129,3383639),(1130,2810185),(1131,3416445),(1132,3121244),(1133,563017030879133788),(1134,7564052382712138514580),(1135,1153061709319880894),(1136,1071984270166614182),(1137,1720444884832018494),(1138,103366241099924),(1139,66498963579883003948712076),(1140,6936791021115223023769),(1141,1265563178176757782),(1142,1540282755446104086),(1143,1771072099553237975048),(1144,77380587570808037050065044),(1145,1153061709319864540),(1146,1531292598621872148),(1147,270242367599198228),(1148,3383679),(1149,572025877991956509),(1150,563017031013466204),(1151,1387154318519672857),(1152,1148557009912430812),(1153,71334740735372763992096820),(1154,3137657),(1155,8117540287063797440665),(1156,3800443658184345960468),(1157,22884614192),(1158,1153061709319733436),(1159,423388948346847254),(1160,572024230268092508),(1161,69827176489054),(1162,1148557009912398040),(1163,1544795152240623686),(1164,3416405),(1165,2892117),(1166,3514721),(1167,2892097),(1168,2629726),(1169,51681207746608),(1170,139652943814862),(1171,28790472796),(1172,25703465052),(1173,12617996332616565071891),(1174,37783433282889047305846804),(1175,115465033918161135642271766),(1176,8560118005452407775367),(1177,1927609368179343420),(1178,28723101744),(1179,1153061709319864508),(1180,21475876924),(1181,9334908288592877338778),(1182,3121511),(1183,689132662241525788),(1184,13578389044424064073776),(1185,6198795141428650868776),(1186,3137905),(1187,3023207),(1188,9371635122109512581172),(1189,8120745992),(1190,8120942684),(1191,3375198),(1192,262470492037476332793191841836),(1193,828760199313670279),(1194,959370087072440467),(1195,1261037034399662085),(1196,3088476),(1197,1540358077495828505),(1198,990910129817165977),(1199,855785095612776583),(1200,3407964),(1201,104465953898643),(1202,21476401200),(1203,9335025395928627650708),(1204,972895731307806868),(1205,6308741168),(1206,833251703238492188),(1207,1053947328648847525),(1208,3416373),(1209,101715094102056),(1210,25692699239116721896177684),(1211,25692699239112873404039188),(1212,562996686222671901),(1213,1139511872942481556),(1214,855785096015585430),(1215,3137857),(1216,25703202864),(1217,66522131382292),(1218,50583239688212),(1219,3514709),(1220,1148557009912398008),(1221,11363577184513824161817),(1222,1044936279962443912),(1223,3449209),(1224,3088705),(1225,2629753),(1226,8120680496),(1227,991324),(1228,31240779577655527425639675988981227375052806209540),(1229,3383655),(1230,69825095966782),(1231,116010826121366),(1232,92368640614409),(1233,1531270607113969684),(1234,572025879065772080),(1235,572017632124321840),(1236,9371806272641328963731),(1237,10478313616807741784076),(1238,12349366422),(1239,1143998428126150782),(1240,279256165802983460),(1241,563017031751532604),(1242,1711437685778194461),(1243,3449161),(1244,972894631594459269),(1245,127558517137614),(1246,136901613223960),(1247,572025878461456413),(1248,990910679573217485),(1249,17047404639),(1250,51683221028924),(1251,3121473),(1252,68727664525341),(1253,279256163923705876),(1254,2629929),(1255,563000536660877337),(1256,14942340133497879494722),(1257,136904768684213),(1258,1387154318989631508),(1259,136901815607429),(1260,21475328041),(1261,1121523864859648153),(1262,572025877991931926),(1263,544759510679549847462585991314),(1264,22013321286),(1265,1724930340168548422),(1266,21475876912),(1267,6308790280),(1268,6308806664),(1269,2883711),(1270,2793801),(1271,1153058409375523029),(1272,1153061709319880926),(1273,1540287703248683030),(1274,7859209291242790887558),(1275,1153061709319749822),(1276,175926021685265),(1277,1139511872942481555),(1278,262470492258846274375257702404),(1279,9298212983020935807172),(1280,76171071437359852419358856),(1281,9335106447525834768546),(1282,3449129),(1283,136904768675993),(1284,999919528229519510),(1285,1044959370243580068),(1286,6308806724),(1287,3514462),(1288,76169374120719644240347284),(1289,1878069772278399036),(1290,1878069772278267964),(1291,563017029939593276),(1292,68727664771132),(1293,76170960756907506736398469),(1294,11990861078954968186946),(1295,101167217803412),(1296,1139538264241840292),(1297,315265719287840776),(1298,846777897163571373),(1299,129208187003049),(1300,968391031027835033),(1301,572024229194334270),(1302,1040506),(1303,631420149206582900915682164886),(1304,137454121795771),(1305,1139511872942481541),(1306,15385147574503101579341),(1307,23019110492),(1308,423388948346847302),(1309,6174507056),(1310,175925887311889),(1311,1139534965237235890),(1312,1531270608053510173),(1313,38484584857608),(1314,153935184863237),(1315,6308724784),(1316,38485658640404),(1317,810733700538114069),(1318,423385099720368157),(1319,9482775003198496850098),(1320,75262421465556245397282949),(1321,1387199398496583700),(1322,279256165802983444),(1323,1540300897388240966),(1324,2302044),(1325,21475344425),(1326,1148555905367113890),(1327,563017030878797872),(1328,227054990180377),(1329,208915598884909),(1330,5838962729),(1331,828761849185075333),(1332,175930249445405),(1333,3514697),(1334,1481710668435718152),(1335,38485658746888),(1336,210015244730455),(1337,999917878962200729),(1338,1121523864994226360),(1339,55617155022412750564565000),(1340,50579212763144),(1341,574472488588319747308102787092),(1342,114860497212360430753120276),(1343,153941761531924),(1344,127556503052325),(1345,1535797297760845894),(1346,2883671),(1347,1153058408234655928),(1348,631419243840446821342454792354),(1349,140754200363189),(1350,1035926878865449012),(1351,103366442524836),(1352,23623360604),(1353,1333091880732508185),(1354,117658684162199),(1355,8634116660276118233255),(1356,180324604911641),(1357,1612349146651058246),(1358,101167217877149),(1359,136901345706132),(1360,1148557009912447198),(1361,15385147558008749203476),(1362,54407860551667615931891737),(1363,1783483730447679532),(1364,1148555359906676799),(1365,15200680126069894455316),(1366,14610298737421724516418),(1367,8633927506343123763357),(1368,56494725391962349291945290659000385542),(1369,129757942677573),(1370,15385147558010427047996),(1371,3023201),(1372,7248511024),(1373,6174588936),(1374,23690002500),(1375,51681744461849),(1376,13355417608),(1377,153941627314198),(1378,2531609),(1379,136901949825174),(1380,810733701075476532),(1381,1139538264241578148),(1382,66497856775238581375606917),(1383,136901815607460),(1384,1139548159443697837),(1385,1531332180906229780),(1386,1720444882952634419),(1387,382843353668198408),(1388,1720444882952806479),(1389,1531270608053706820),(1390,153934379556884),(1391,140754200363177),(1392,193520355418141),(1393,103370500236973927715029079),(1394,51682885550102),(1395,3394583760612538630164),(1396,27808430166937916458303496),(1397,111225750692521606310887490),(1398,180871340670984),(1399,68725181423641),(1400,153941762547737),(1401,3449113),(1402,2629913),(1403,15237506057473788264470),(1404,279249566853939220),(1405,153937466564628),(1406,104465953898547),(1407,12544348967910376710169),(1408,990910679572709509),(1409,37783433251362199170162708),(1410,1720444884832018526),(1411,12544348966810663755796),(1412,3137895),(1413,17047216301),(1414,127558852591782),(1415,136904701427878),(1416,117657945956485),(1417,999917878961823879),(1418,1135012122142802076),(1419,118761685827731),(1420,1117010915222388856),(1421,3468402264857574031380),(1422,140754200355000),(1423,129757540024389),(1424,4685936913318104317974),(1425,109413756452999),(1426,74960337620640570996211832),(1427,139654017376430),(1428,108211478892378172974219302),(1429,130857454854319),(1430,22079701040),(1431,569517707998579925212902785177),(1432,69521019982594984262156422),(1433,27649753136),(1434,29059178544),(1435,65288783476258500376731781),(1436,1071983720075149383),(1437,101167015452695),(1438,7969822190145161576581),(1439,136904701575352),(1440,572025880273715260),(1441,3088727),(1442,544992186069606422),(1443,572025880273731646),(1444,124257968619629),(1445,9445858995404277252220),(1446,1035944471051493460),(1447,1035945576267300947),(1448,1044962122310688903),(1449,68727664787485),(1450,9187437930889862357145),(1451,999917878961578119),(1452,1017921279804940452),(1453,180324470693905),(1454,1040432680938946695),(1455,1144015472569794708),(1456,1135011021691650204),(1457,131403989008559),(1458,9445881522744840306863),(1459,101167217893526),(1460,1540281106178916377),(1461,1148555358832672879),(1462,66522131365896),(1463,238048428654640),(1464,210560637960240),(1465,175930383761456),(1466,77077654905420954740211862),(1467,97318457376933),(1468,684626311486185496),(1469,633902378470221580884275273890),(1470,954848893111279751),(1471,262468981064678267941168398340),(1472,1441249748434731056),(1473,4685936917166730756134),(1474,1720506462113882237),(1475,210015244755031),(1476,8523817008),(1477,69827377684528),(1478,138004548583588),(1479,98966516506685),(1480,63777626147688221615734916),(1481,15772475561),(1482,270245118056202276),(1483,972895731105456151),(1484,846777897163571333),(1485,1819512527466668073),(1486,968389381894357087),(1487,15384967400829514850324),(1488,64079746868077093224218708),(1489,1130522268155822230),(1490,23623073883),(1491,1153061709117513823),(1492,237503034941488),(1493,24696938544),(1494,14647975849154721423385),(1495,1531270608053313561),(1496,544961945942671368),(1497,168797668150216573936684183442075429158916),(1498,186923084324932),(1499,23623065685),(1500,153937332346899),(1501,4685896383670438576148),(1502,77078171589914098054824056),(1503,846776247694557221),(1504,131403519164581),(1505,207993875794555024665588318212),(1506,633902378470284644474674446456),(1507,64381498707634834069553192),(1508,1144034165945630846),(1509,13577956699959549460590),(1510,153933305675783),(1511,16711876777),(1512,3014763),(1513,202317388046415),(1514,153934379556886),(1515,9371914346387263750270),(1516,23623344213),(1517,208924121587772),(1518,208915598762076),(1519,1711436584052031547),(1520,544992186337902630),(1521,8117535783456384163848),(1522,103366241058964),(1523,977398225181523992),(1524,1711543788650594349),(1525,208915598639163),(1526,1261054627659587589),(1527,13208332681420103868486),(1528,83021248274452),(1529,66522131382280),(1530,815249400095285269),(1531,8560118009301034016903),(1532,1121515609998917656),(1533,9150292209824074612856),(1534,210015244607582),(1535,210015244501051),(1536,950360688592978068),(1537,990910129817288852),(1538,21476384830),(1539,1153060609605869661),(1540,23623360591),(1541,1040444),(1542,108312969494662),(1543,21475860539),(1544,76170185763930494244798588),(1545,1771072098453726330888),(1546,66525151657992),(1547,8117535783463230546077),(1548,1720480069539807326),(1549,21475229743),(1550,1720444884026376251),(1551,76170370389032406965518484),(1552,136904701575337),(1553,1787985130246430726),(1554,194065480204296),(1555,423388944185606152),(1556,8781695141205238923414),(1557,981902380337037398),(1558,279249567927812104),(1559,1116978477884440637),(1560,999917329072046230),(1561,17181909161),(1562,176473294143496),(1563,1589840494832894014),(1564,9335169515514481582200),(1565,1950105370647273477),(1566,18858147848),(1567,1914056232663285768),(1568,999917878961037335),(1569,139654889177183),(1570,999917328065020051),(1571,180333127974920),(1572,69827377725500),(1573,14942434715137905098818),(1574,14610393321811133169730),(1575,1121517267924459668),(1576,21542715484),(1577,1148557009912430780),(1578,752135225852895240),(1579,1261060126694121480),(1580,193522435866709),(1581,4686035996358398689300),(1582,140753260757118),(1583,103366442524835),(1584,999917328870326343),(1585,999917328869679127),(1586,2302046),(1587,51678724390920),(1588,959366236432547868),(1589,15973802153),(1590,4482939947130961613721524744781852),(1591,69521167678161807784345734),(1592,1589821251701587988),(1593,423388948212629524),(1594,131407076245695),(1595,1144052860663341242),(1596,69823657410009289765077124),(1597,579420320474669516182225436829),(1598,7895909072374262341653),(1599,8523726896),(1600,84631485896109622806388758),(1601,999917878962176071),(1602,2687043),(1603,2883663),(1604,855785096216961193),(1605,1148538315999994054),(1606,3407993),(1607,563016480049487932),(1608,1121527164670107874),(1609,1711436586065690677),(1610,14966907031),(1611,981902380739747991),(1612,1153058408234418329),(1613,2150158272886700134584118252052486),(1614,104465954029591),(1615,6247145584145743035067464222392326),(1616,572025879401390172),(1617,28522168428),(1618,5030572427419408926793447288012816),(1619,127556503502957),(1620,56631157776392),(1621,7969822200040766210183),(1622,1540298698834763798),(1623,999917878962176153),(1624,991326),(1625,563001636642512956),(1626,131404995559591),(1627,4685896379820604104724),(1628,1139538264241643693),(1629,7969961822626411495574),(1630,7969961814927749488775),(1631,7248510993),(1632,124255820685381),(1633,126458804101254),(1634,69521204589670402033369222),(1635,4685887373722404765716),(1636,196819494387791),(1637,1720444883556876350),(1638,25636626535),(1639,7382728752),(1640,7969822190145161560199),(1641,4612109407375734571030),(1642,8120721449),(1643,68726725247036),(1644,409875400551448596),(1645,9445872513899606540453),(1646,6198813158030546354216),(1647,262470492037476332790507159556),(1648,136905037242564),(1649,136904701411437),(1650,959367887847833733),(1651,972895731307823254),(1652,6678478045741919027240),(1653,7859128219301800099880),(1654,136904701427847),(1655,180325746073668),(1656,1540287703718486038),(1657,8486358059002610696360),(1658,202322018680940),(1659,16712057063),(1660,122060287959187),(1661,25703596140),(1662,633902377769191260138602070178),(1663,828761849185149061),(1664,1139548160517701693),(1665,972895731307823239),(1666,68725584355350),(1667,8389238844),(1668,572025880273862718),(1669,137454457340082),(1670,990910679573217413),(1671,1878051627853299780),(1672,7268863942938726662278),(1673,1261037034668236822),(1674,1531270607113789465),(1675,16711999599),(1676,279249567927812121),(1677,1153058408100200601),(1678,1585336893661945885),(1679,50583374020630),(1680,13578389044424063524912),(1681,1387155418031472669),(1682,207263780880409),(1683,1067452079008948356),(1684,9335178530960543547549),(1685,1787953244006555652),(1686,29058629680),(1687,972895731106570390),(1688,954848886466486293),(1689,9187325324955051303060),(1690,1148557009912316094),(1691,972894631594926228),(1692,9408879927867479834831),(1693,99517547618454),(1694,140754200355032),(1695,999917878962176135),(1696,8191327264457945718919),(1697,1121518367436087431),(1698,8560307180278941778052),(1699,7969961829224420794503),(1700,8744680027829260558468),(1701,549710667369995814319500083332),(1702,1153058409711075525),(1703,9445881521098660233422),(1704,5213205731088211156345612422815892),(1705,1387137825643929620),(1706,8191322758109539254407),(1707,9335025395928627650713),(1708,1139528917520195737),(1709,990910679572709523),(1710,127558852575396),(1711,24696963089),(1712,138554371571901),(1713,999919528296767623),(1714,175930249560117),(1715,8523669571),(1716,2695489),(1717,24696963113),(1718,233653603762224),(1719,103915929854108),(1720,981901280825409620),(1721,56631157776451),(1722,69826371108926),(1723,9187469458837173674137),(1724,2883807),(1725,14647012045846229434372),(1726,972894631594500229),(1727,23623073879),(1728,75264118773202451481403598),(1729,999919528296767638),(1730,139654017433777),(1731,1040432680939102358),(1732,101166211055763),(1733,175926021627933),(1734,8560329682881567031432),(1735,7859141737249454194841),(1736,103366241099940),(1737,8120664105),(1738,175926021685289),(1739,68727597342761),(1740,1387207095547764756),(1741,572025879401316437),(1742,8707908162161353261224),(1743,108209708004949294739423238),(1744,15503769769),(1745,1121513417351659677),(1746,13578389044424063524881),(1747,8560329705974398263431),(1748,1878069769795043388),(1749,981897982155882520),(1750,959366236768223379),(1751,77380661434355422365843618),(1752,633901773896631326170330546338),(1753,27717001319),(1754,6789217068525815013509),(1755,614082944839146236566297559188),(1756,8560068465856640852101),(1757,1017926228882333860),(1758,15385147558008279416877),(1759,16040902799),(1760,972894631594852373),(1761,19931889672),(1762,8523595793),(1763,14610298740171107565634),(1764,1153058408234393753),(1765,136903694680233),(1766,130306356584580),(1767,77077802650529023699435670),(1768,1720497661725851751),(1769,237515987476528),(1770,23623344157),(1771,99517748945029),(1772,153937466564616),(1773,77078245444454833737531554),(1774,70126220951341720818466950),(1775,28790456407),(1776,2150158272886700103058918511525892),(1777,8117526774614708363397),(1778,136904768684201),(1779,1540300897388216345),(1780,1071983720075411625),(1781,1950091627557437476),(1782,1071983720075411495),(1783,210015244632158),(1784,23623016525),(1785,1153050709840339029),(1786,117661570228361),(1787,8670816492540652830854),(1788,968375086901149849),(1789,7969822190145161552008),(1790,8670825499738028163204),(1791,1720444885033345086),(1792,1950072384023330824),(1793,1121525515402535096),(1794,2535571103424878000936832075251758),(1795,77078245444446037107916990),(1796,180326819881028),(1797,12102185637865646792807),(1798,129207046414514),(1799,129207046414517),(1800,129206910951477),(1801,129208186994856),(1802,963883583310864535),(1803,129204495958184),(1804,15772033192),(1805,25234964715),(1806,136355212935216),(1807,8191327264456402321558),(1809,115461086589685774922227774),(1811,423386199433322521),(1812,572013783364051006),(1815,1842030525804879918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609013,get4 s2609013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2542340c5a718fd 0x4a41854e2186a2 0xef45944e2586e6 0x90c11182b49653) (w 0x15ec45042238492 0x15ec14c8e1c9c57 0x9241218223056a 0x263c2fa8e2a9c3b)) (q (w 0x19bc28485350ea2 0x38741b9858b0b1e 0x88c1218249056a 0x182c26e86249c3b) (w 0x376603b8dd89c57 0x3862716c131118d 0x862111c2230af6 0xd345a54e1980ee))) (q (q (w 0x2d2e2c4858f067a 0x22a41118e231141 0xdf41c4833d1c3a 0x1e443c2870511f2) (w 0x17bc70e88a90532 0x84a111c2231142 0xdcc64e4e1d83ea 0x8340308d02993b)) (q (w 0x351e0308d469c47 0x2ca6469899b1651 0x16342c4821f0435 0x1b943b8421b8446) (w 0x88e03083d2843f 0xe423b8c5ab12a1 0x12a47114e3185a6 0x92410d8e169c47)))) (q (q (q (w 0x16342c485488437 0x385e18a8e128493 0x18243134e339516 0x38ce71986009c6b) (w 0x2072701ce031119 0x266c40f4e378c5e 0x14d4489874d0b9e 0x38ee2898e398b4e)) (q (w 0x16342c58c91112e 0x380c71986711152 0x385e1888e169c07 0xd346054e039c06) (w 0x1dc5368a989c67 0x1f7453a888d077a 0x75440e82ab1c6e 0x225c5138249107e))) (q (q (w 0x20762c6858b1922 0x17a438d82bd1bd5 0x9242368e0b03aa 0x2bbc44085471c26) (w 0x163c40e8853069a 0x1f7470188a50b12 0x162c64888971c6e 0x1b32124c6050b1a)) (q (w 0x20766cf846d8d0a 0x15d4124ce170491 0x22046bb87f8944f 0x29b626a84e509da) (w 0x37ae45885d5103d 0x922701c51b1225 0x1845984e0b8af6 0x384e70f84a1094a))))) (q (q (q (q (w 0x207a70bc5130a5d 0x4442834947928e 0x20fa71bc47508f2 0x22a271ec2490af6) (w 0x31441c84e3f8a36 0x39060ea821898a3 0xe943ac854d0db6 0x16342c489e70a6a)) (q (w 0x2a642a985ca93cf 0x1bfc38089b70ef2 0x19bc1b98d19071e 0x15d444b89e70a12) (w 0xaac124858b0b1e 0x374a68cce3d00ee 0x374e33d86db0e02 0xf7c38ac7150b95))) (q (q (w 0x153444b83a50b4e 0x374c10c81d50aea 0x162403b8d191152 0x38f415582490b1a) (w 0x142419e89229a33 0x237c550893706e6 0xaac2c4858b0ce2 0x6ec22c4dd39c7a)) (q (w 0x1efc42987f90bf2 0x1d41a683530cd2 0x279c1c8837300ca 0x9242c5858f12d6) (w 0x34643ee8e3d0556 0x1d643828dd3114a 0x278423e44598a6a 0x22043fc83bd0222)))) (q (q (q (w 0x29b427284ed111a 0x26dc48e853709aa 0xdcc1c786ff0e06 0x142462e866f0bf2) (w 0x163c6e988a508b2 0x1f7471e82ab0b16 0x15d444b86471a32 0x38fc50744598492)) (q (w 0x225c2d385cb0efa 0x11644548e3d0556 0xe4222cc2490aea 0x278c58245f9986a) (w 0x17543af881e93c7 0x169c58289e30f52 0xaac4b549e3877a 0x31742848e0b107e))) (q (q (w 0x17ec454866906e6 0x162c2c7824908b2 0xe444e6821893cf 0x283e55b85ca939b) (w 0x15d444b85a7199d 0x1354705883f0556 0x17ec2c4858f0c7a 0x29b64f3824908b2)) (q (w 0xdf45b8cb711bfd 0x225c18888531696 0x382c41f82ab144e 0x11642fd8a6d114a) (w 0xb52124c9e70492 0xa45e14459857e 0xf7c1fd853693cf 0x29b61bb8c1c944f)))))) (q (q (q (q (q (w 0xaac1248b891141 0xaac5c44b4b907e 0x30d603b8150983b 0xf7a62ecbad1559) (w 0x163c5544d1980ee 0x14245a588a90b16 0x92465888a09697 0x4b409986869ba7)) (q (w 0xe3c5a58dd29c17 0x22842fa87910e0a 0x20fe41f82ab0492 0x22f25a5c5af154d) (w 0x17c0d74e3d861a 0x390e3048b049c7f 0xc3416287971bed 0x391615383889bef))) (q (q (w 0x2e4c41f4e4786a2 0xa9c68087929727 0x92445085890b1e 0x39261ff85c49a03) (w 0xda42208baf0ff1 0x163c1628df70bd2 0x22343ee883f0b1a 0x1b8a2c6cdd30a2a)) (q (w 0x312c19e82a1119e 0x138c6f98d010b96 0x374c434857f09aa 0x1e343bc87910de6) (w 0x19d43ee88a10bea 0x169c29b82490c8e 0x1e3c5c98897123a 0x1e1c48c858d10a6)))) (q (q (q (w 0x225e12488a10bea 0xcfc467c2a112a1 0xe3c28c8b938692 0x19bc26083730716) (w 0x225c42988a901e2 0x15fc2c5858f0b1a 0x1c146e9850910d2 0x37c43c389190f22)) (q (w 0x1f742fa878f123a 0x130645282491142 0x22322bfc5151ba5 0x1304440857f1c1e) (w 0x374c28a888c8b1b 0x19d4280863c90d3 0xdcc074866f0ff2 0x163c708838b05ae))) (q (q (w 0x14243ee85890b16 0x383415e82491ba6 0x17d43c886f30e0a 0x214c43482491142) (w 0x229426088810b1a 0x162606c87648983 0xf5a2c6c3730715 0x21a61d287dd8836)) (q (w 0xe2c12489931141 0x2ebe28d8dd2912f 0x2ebc45486770ccd 0x374c284858b0b1e) (w 0x130612484c10c3e 0x2ebe1bd83770dc5 0x2c0251ac4431469 0xaac10b4d018236))))) (q (q (q (q (w 0x37de1a689d89be7 0x155a706c9930711 0x2544734e0f8b9e 0x1e443828a5a9c23) (w 0x25ec4524e4b8bea 0x393608a8170914b 0x14c270dc2491c35 0xaf45294e4f89aa)) (q (w 0xc4c1008797044e 0x1be4260807f0436 0x130406c810d0202 0x1be612e85cc8437) (w 0x294e69185d91481 0x14242c5858f0cdd 0x12ac250458b9ba6 0x22922c7c881089e))) (q (q (w 0x1e3c48e853709ca 0x130418c8e1b021e 0x11340d34881907e 0x5ac04280870136) (w 0x26e26083ed0486 0xdcc121c2af071d 0x1efc28d88a90b16 0xfb66e984c10376)) (q (w 0x225c1b985f71bf9 0x5ac04d8085067a 0x1304189821b07da 0x1c1441f857f111a) (w 0x1e3c48e87910de6 0x214c12488a10bea 0x256470d409b9102 0x26e04d87f909ce)))) (q (q (q (w 0x86e379891914a5 0x2234260809b0b1d 0x5046e985090afe 0x26e260857f111a) (w 0x121a124c0f90e65 0x10842e543ed8a2a 0x15fe09889828983 0x161c11c82c30bb5)) (q (w 0x26641e18bee8473 0x143998239155a 0x164cd88d30886 0x7ea11cc60b1365) (w 0xb0e10a821904ea 0x189a10ac04f0429 0x8cc0fd458b8c1a 0x176e2d38aea8b1f))) (q (q (w 0x17cc3c886b51bb1 0x16042c38c928bef 0xc1c0e78b748f7f 0x1fe604d830f058a) (w 0x20fe087830f12f5 0x162a429c30f060d 0xee466f458b8686 0xaac5d548818752)) (q (w 0x17cc3c68779111b 0x22866118aa6912f 0x15ba452c83f0ffd 0x306418248a98416) (w 0x9c10c49998c0e 0xc3c3f04bef803e 0x374e16288529833 0xb726fec8a50fc5))))))) (q (q (q (q (q (q (w 0x194270dc1d70692 0xc943274e518b5e 0xa74553464f8c22 0xffc2cc429d854a) (w 0x13bc26e8aac854b 0xd2419f8e1c9ca7 0x11661a284589c3b 0x39561ba8379154d)) (q (w 0x173272bcb9b0711 0x1b3c0fd4e5987fa 0x396e1dc83bd07ca 0x220231dc63b0a99) (w 0x852440c3a7077e 0x85609b8489008e 0x99a72ec6d50b99 0x99e2a680338066))) (q (q (w 0x122272cce5907c9 0x73c1814e5f826e 0xd5416e4e6183a2 0x1ac1ed435583ae) (w 0xefc72f4e63877e 0x399609e87229cbf 0x16740f84e678272 0x39ae15585cc9cd3)) (q (w 0x272126c09b0499 0x26c50d409d8136 0x1d5e04d87569437 0xd8a3b7c09b0edd) (w 0x26c55743638136 0x27fe04d89fe955f 0xe024b7c09b12dd 0x26c50143818136)))) (q (q (q (w 0x2dee04d8b7a9407 0x21725bac09b16e9 0x26c006485d8136 0x4e04d8012801b) (w 0x31ea00bc09b002d 0x26c3774c7b8136 0x33f604d8cfc8ddf 0x36ba6d8c09b1b61)) (q (w 0x26c6ed4daf8136 0x2a5e04d8a969bb7 0x16d204dc09b145d 0x28be2e285cd04f6) (w 0x1d2a736cbdd1145 0x4dc07d4e6f801a 0x4c73740fb8006 0x7341754e6f802e))) (q (q (w 0xe943c14e7183a2 0x39ce23f89c28f07 0x39d600680170e39 0xf21aec35d1b3d) (w 0xd343154e77812a 0x39ee2e982d49cf3 0x357273ec34d0c51 0xd243714d5d8aee)) (q (w 0xd4c3f44e7f867e 0x3a0e73d86289d03 0x292c3e380f70f9d 0x3a162d2866c9497) (w 0xda4743c1e71b21 0x3a2e1a188609d13 0xd9455783811911 0x2a5418348e591ca))))) (q (q (q (q (w 0x8044294c89839e 0xedc6d0887890a7 0x19ac1c18db09d1b 0x3a461ba89509d1f) (w 0x2baa4afc13d12bd 0x4c46894e938b4a 0x3a5e06c8d989d2b 0x14aa74ccda11139)) (q (w 0x3a6e4fb88df086a 0x20c204dc3810135 0x2b4274ec7e9107e 0x4c00c4ad186d6) (w 0x191274fc00d002e 0x280c3204ea184ca 0x41c08c87469d47 0x16946af4ea58f8e))) (q (q (w 0x3aa602982269d4f 0x39d2755c2cb1b0d 0x139c3ff4e758026 0xedc1de8e989d5b) (w 0x3ac4bd87fe9d33 0x16ac2e54eaf81b2 0x3ace1628d869d63 0xc0a75ac5130a69)) (q (w 0xcec1264eb78406 0x3aee5018a8e9d73 0x1a1a6f0c3a91bc1 0x193275ec0df01de) (w 0x10c1ed4ebf8b5e 0x1e1446983bf0912 0x3a1a760c78f14d6 0xa1c1134ec39406)))) (q (q (q (w 0x15dc1164ec59406 0x31ac5464ec7840a 0x2c9c6354ec98b4a 0x170c1c44ecb9b42) (w 0x155c44a4ecd8c9a 0x16142c181f30406 0x11b6011846c9d9f 0x7344038a9f104d)) (q (w 0x206613088189da3 0x15e425ec4bd0add 0x3b56593856c9da7 0x3b662bc8ed78ade) (w 0x3b6e3fd80eb0fbd 0x239616288e51159 0xe026e5c4b31b95 0x3b76181822704c2))) (q (q (w 0x2a1276fc1330d09 0x3b8e4698ee18e9a 0xa41ef4ee59182 0x1d4407d89b7003e) (w 0x63c0a48a850f66 0x18142bc884e9dcf 0x3ba623f84b31c76 0x3ad2775c293164d)) (q (w 0x3b9c7744eed923a 0x1a6c2c4885508ba 0x139c74682849dcf 0x110c2c48ee70fd6) (w 0x3ba64078b749dcf 0x1d344698e8d0915 0x21e45724e8d98b2 0x215c3388adf0af2)))))) (q (q (q (q (q (w 0x343a777c1291d1a 0x316407d874f0052 0x3ee22184e51d1a 0x215c687c6711865) (w 0x215442c814901f6 0x372a07dc18f0d36 0x215407d847f08ba 0x1a6c28a8ee70b12)) (q (w 0x6bc6fa8ec681f7 0x33dc6d081e30b6e 0x26c46988b1109e 0x139c2988eef0e9a) (w 0x215442c80fb0fd6 0x11fc28a8ee70b12 0x1a6c06c8ed10886 0x162609889dc81f7))) (q (q (w 0x22aa746c1290f65 0xc241b98c5b1d12 0x21c410085131d1a 0x3ec3b281070232) (w 0x139c6384c5b8d36 0x3b12638c4431a3a 0x23ec4558e8705ca 0x21c403f895f0402)) (q (w 0x1a6c41381130206 0x18241a98b0291f7 0x108c0208cde9607 0x1194328802302ee) (w 0x1eb40a681b50372 0x1cfc35a86c11232 0x13c426f87410e72 0xdf40988b1b1182)))) (q (q (q (w 0x1d9447d87df0a4a 0x3ec2218c5b0ff6 0xe02020c69b10de 0x21c41008303153a) (w 0xb1447281070232 0x1a6c02088ad104e 0x203c42988708083 0x1a6c3b281130206)) (q (w 0xf14002414d858a 0x18ac0bb8401003a 0x1e840ca81970912 0x261c28f86bd11a6) (w 0x2ba458d87350e56 0x1622184f3160e 0x3240cbcb110245 0x24ca0dac47f08ba))) (q (q (w 0x2c1c00289870b9e 0xcf450188ab09e6 0x1a6c413886f0886 0x2d9c44c8e870262) (w 0x1f7c3b281b51d66 0x1a6c02087fb029a 0x2774392400581f6 0x4e409e83831cca)) (q (w 0x7f45b383030252 0x3b4454f8aaf03ca 0xb14087883f11d2 0xa1c75481468083) (w 0xb1455781fd0606 0x11946608626829b 0x27cc39c891911ae 0x182476c881b0886))))) (q (q (q (q (w 0x9140e981cf0c8e 0xda4172814d1056 0x41c094847f067a 0x10407d87651d0e) (w 0x6d6221869b000a 0xe145c883a3116d 0x8045af81070232 0x2b1c5b38307039e)) (q (w 0x141628647036a 0x41c172814c836b 0x11fc54a847f1d0e 0x2b3c0ef8b74829b) (w 0x73c1008aaf0e4a 0x4640a68b67060e 0x1040da8765020e 0x14162869b0886))) (q (q (w 0x53663880188083 0x65c064813d0226 0x11fc22e87650192 0x5320cbc04101f6) (w 0x15720a6c1130206 0xef42d38dff1612 0x6d62218b030fea 0x4b40dccde108c9)) (q (w 0x14842ae875d1232 0x2e0c2d381330a3a 0x21cc44d83bd1642 0x3b0c0da84430fc2) (w 0x73c1008b5f029a 0x2d9c183837303e6 0x191c0cb8eb3158e 0x10400282c501f6)))) (q (q (q (w 0x56476e8724829b 0xb9406482c50226 0xe020acc0c9028e 0x275c567872503be) (w 0x324162830302b2 0x1c8c279890882b3 0x2c420cbc0190e52 0x4a450181970226)) (q (w 0x56410181fd0192 0x1040a680fb0eca 0x65a0dac47f000a 0x1c941d183a1104a) (w 0x56410181b513ae 0x32409482c508fe 0x14020814d0eca 0x4f4091415981f6))) (q (q (w 0x1cc20cbc0c9000e 0x317c091837102b6 0x8fc005824b105e 0x1d94064819702b2) (w 0x534020800508ba 0xba45018a10829b 0x11740818dca82b3 0xe742a641b588fe)) (q (w 0xc1c10081cf0746 0x98413681b514a2 0x564172832b049a 0x2b1c5b38307039e) (w 0x1040a68e87058a 0x99440c4005800a 0x3a3442c83810083 0x201c34d88550602)))))))) (q (q (q (q (q (q (q (w 0xdf421e414d800a 0xdba0dac84f02b3 0xc0c16480411a1e 0x2c6a020c69b10aa) (w 0x7f41b1885709ca 0x3a3428a88590082 0x1440380fb029a 0x19c448640418252)) (q (w 0x13542728857029b 0x3a3428a88591636 0x1a6c002885501f6 0x208a020c0410252) (w 0xc242bc88e11dd6 0x38a2125c3070bca 0x191c125884f06e6 0xc2434d800510aa))) (q (q (w 0x167442b42e58082 0x28e426a84e51206 0x1a6c22188790a2a 0x238432e8ade86df) (w 0x216404d836f0af2 0x201c183830905ca 0x10434d800510aa 0x1d8c39f8a5685cb)) (q (w 0x213c0f988790aba 0x141728203151a 0x173c29c8a7a8803 0x118c395899b0ab6) (w 0x2b7c338885709ca 0x110c43c857b03c6 0x108e427869b10aa 0x10f648c874f1afd)))) (q (q (q (w 0x100442c84230135 0x10417281f30406 0x106002880701f6 0x2164403836f0135) (w 0xdbe273890885cb 0x31c41b7812905c9 0x1402087eb109e 0x145435042e581f6)) (q (w 0x2c1c48c874f06df 0x15e456f867110ae 0x1fac638885905ca 0x215407d84430082) (w 0x213a002c69b000a 0x106582864b1a2e 0x215207dc1e31595 0x1a6c0028315061a))) (q (q (w 0xb962ce824c800b 0x10063fd84e71a3d 0x168a211cb511d8d 0x137e2a58549081a) (w 0x1dfa278c7331b8d 0xa9c2e6451d8e0a 0x148648d8e168a3f 0x1d02395ca210769)) (q (w 0xe46e647659c02 0x1a1240cc54b0a92 0xf0c5724853807e 0x139457348b78a22) (w 0x23a62c98e0491cb 0x33ba47dc51d071d 0xbb2484c41f0e22 0x30f40a9490d86ca))))) (q (q (q (q (w 0x24ce1da89fe9237 0x92a4eec71707b9 0xe946534a218406 0x295e2db81ae94a3) (w 0x16244564a7b80be 0x78c505822a8b13 0x16262c488aa9417 0x234c4e888ed05ad)) (q (w 0x1aac15386e312e2 0x23dc1ba83790d5a 0x13bc09889cb029e 0x80c76948ed939e) (w 0x2a560158b9e939f 0x139422181291a3d 0xc2432e88e095d3 0xe7a581c2031b0e))) (q (q (w 0x3dc6384b059646 0x4a428a8ee49613 0x2c862bc8b029637 0x371c67788d51181) (w 0x3e40008733087e 0xf5a5c1c4e301ca 0x21450048d591aa 0x152c2a4839d081a)) (q (w 0x2e4649885e50596 0xe34231802904f1 0x1c1436089191b52 0x4d409b860b0c1a) (w 0x1e2c50b87590e9e 0xdcc28a8c591a3e 0x93c0f18b91060a 0x110c33989ad0136)))) (q (q (q (w 0x139418a834d0af6 0x2bbc33b8ae90006 0x11fc22e84b3000a 0x9e633b857b1bca) (w 0x14545428b290e99 0x2e4418381f30f17 0x15ec339809b03c6 0x28825c8c3151056)) (q (w 0x2c6c5c8889b1606 0x19dc18a82790af6 0x2e4628a88149637 0x2c6c3f08c3d81e2) (w 0x31aa13cc279000a 0x7a41134b1b8b4a 0x31c62bb8d8c98b7 0x329e27784dd12a1))) (q (q (w 0x145451bca371161 0x22c42e789169b0f 0x395248bc9e3077a 0x38cc45649e39a56) (w 0x372e3998e549a57 0x248c09a81370752 0x1d3c28a8d1f1b52 0x329412782af0a6e)) (q (w 0x21bc22183130136 0x12c427287df104e 0x34ac39b845d08fe 0x1a6c002834d15d2) (w 0x23b2574c69b1156 0x3c4455834d10de 0x23b6002869b15d2 0x30ca574c139060d)))))) (q (q (q (q (q (w 0x1f1a13cc8ed04f2 0xf0c66f48ed89e6 0xa4c18443c5878a 0x19d2652cc6b1d96) (w 0x29ec5814cdf8c8e 0x22642bb8c6b1b42 0x2a143a688d31162 0x11fc66f88ad0a2a)) (q (w 0x1fea53dc69b0886 0x166c3e94a4d949a 0x1a4c1c44b038c86 0x1f7c1898a7a99bf) (w 0xac41264a7b8d36 0xa9c1c84dcd8566 0x145471380049c03 0x11c1eb4a7b94f6))) (q (q (w 0x6da5c1cb8307be 0xa7c0bf86fb0d7e 0x1ccc37186b70142 0xd2419f899d0d0a) (w 0x1f04605837d026e 0x2c243fd886f0376 0x28607c80e5115a 0x5fe1be85a70ca5)) (q (w 0x194214fc37d1995 0x181c51646539636 0x2846db46b78c82 0x243c663812901b2) (w 0xdf419e86b709aa 0x11fc22e86471816 0x29ec13c80050886 0x1a6c3ef83130a2a)))) (q (q (q (w 0xa2c0428c5a8143 0x26c6d781fd101e 0x1ade413836b06c6 0x167427d83811d35) (w 0x1adc35fc9370c82 0x22b452688270c26 0x110c23f83130142 0x1f7c53d8279000a)) (q (w 0x2052050c5150d36 0x30f405046b78a4a 0x19c473940a1800a 0x2e0a40ac2790142) (w 0x1c5c3a68e1708be 0x2054460873d11a6 0x31fa460c0050006 0x1a1437185af0542))) (q (q (w 0x302c09b8349067e 0x288618a8a20926f 0x3e40728003126d 0x253a460c8c1000a) (w 0x2eec1a484e3083a 0x110c605837d19b2 0x14d2516c815000a 0x29361578a0f941e)) (q (w 0x230646080031459 0x2054516ce9915c9 0x28413c86711182 0x227477188b094f7) (w 0x230453d81291442 0x28413c86710886 0x7240dc4279902a 0x1d3c3a68919083e))))) (q (q (q (q (w 0x6e62218cd90a6a 0x1440a8e2704f1 0x20562d3891684f3 0x230613c8c330141) (w 0x30ca48bc33d1389 0xc54301427984f2 0x37c45db83c494f7 0xd8c3204b09890a)) (q (w 0x2e0e07b87fe9637 0x14d261ec57b1311 0x118a55bc5c5156e 0x562290c4430a42) (w 0x14544584c5b8886 0x19a421a89f6998f 0x15d44c449f78c26 0x34cc2f08cda99b3))) (q (q (w 0x1de42e54cdb85de 0x36de25986029a67 0x38161db81f3161d 0xb0c10c86cb0539) (w 0x1d963b289f28587 0xc22713c3951bc1 0xd543d34e298522 0x4c43b247a78de6)) (q (w 0x1bcc16e476580ee 0x30d635a8c349ccb 0x2252739c5131dc9 0x4f44e74e8982b2) (w 0x7c274cc53b1442 0x82c4384e9b84ca 0x3ace2d789509d53 0x39a62a38e690a95)))) (q (q (q (w 0x1e42761c5b90ad9 0x139c6394ec59cca 0x2b1656282dc9d8f 0x2a5e1268a971d85) (w 0x2b52761c4fb0c81 0x97c2a44ad592fe 0x13546394ed39b3a 0x17fc18b84b29db3)) (q (w 0xc5c30145ff8c02 0x36bc2dc83629dbb 0x1b6c46982149dcb 0x16e46d742158002) (w 0x3b961b58ee49dcf 0xad2775c5bf11bd 0x3bbe06080bb0512 0xdf41a4841d0df5))) (q (q (w 0x10762898c0b13ca 0x1722172c61705c9 0x184c35f4ef18506 0x166c281863c8d7f) (w 0xe5c54181c89de7 0x33dc3ec4a838886 0x3bd663f85a50b4e 0x1d9c3a982a51ad9)) (q (w 0xdec341853518e6 0xd24289861f0886 0x169463f42a5867e 0x10fc6394d6d99ee) (w 0xd2415286e50b5a 0xddc54185130886 0x19c0a942a586f6 0x11742ba85fe9def))))))) (q (q (q (q (q (q (w 0x1dc63345ff88fe 0x1a96352877c9df3 0x1d0436a86f31c35 0x22c42d484e309ae) (w 0xc221861f146e 0xdcc4914efb9df2 0x227462988df067a 0x172c2c885a51df6)) (q (w 0xaac2ff86a50b9a 0x22c422f88d49dfb 0x3bfe2218a37077a 0x1afc542833d0ea9) (w 0x22743fa881b08fe 0x3dc15585ff1dfe 0x3b0a35fc5151dfa 0x16dc2dc8e7506c6))) (q (q (w 0x184c4018cf71de6 0x25423aac7370fd2 0xa9c2d48ec3857e 0x17342e282d704e6) (w 0x1de42c8833d06c6 0x1cf431e86410de6 0x135427184d70e82 0x20ec51b88b11dfe)) (q (w 0x200c41e84430eaa 0x1cdc3f486131066 0x1afe35f88450a2a 0xd8c32082e50c89) (w 0x1ac0fb821685cb 0x314c2ce838083ef 0x3bae4fb8eea8eab 0x39aa1b6c32b06d9)))) (q (q (q (w 0xaac63f4efd8b22 0x107c70d895098ff 0x225420e4f018de6 0xaac0ac84e309ae) (w 0x17fc2218a830a42 0x16843224f038d7e 0x39a2782c363049a 0x1cae00581cd0e56)) (q (w 0x17e2783c3b51cd1 0x7cc54945f980ee 0x16747508aca9e13 0x2eac4a388949d43) (w 0x17e24a3c5830b0a 0x2cd43ac4f0b8696 0x23544624e179c2e 0x24241f28001077e))) (q (q (w 0x385c22f84e309ae 0x251c07880030886 0x3c0c35f85ff0556 0x17fc0ac883a91ab) (w 0x17fe35f88d50886 0x33dc2d286a51ad5 0x172c77d85cc8d7f 0x110c458873d0ef2)) (q (w 0x22744e188d58556 0x2426338847f0d7e 0x135c7318cef1935 0xf724a3c45f09c6) (w 0x37844408c9b80d6 0x118429785110a16 0x24644db891d128e 0x110c3ba87770efa))))) (q (q (q (q (w 0x145477f4cef81ca 0x172c2d28cf7113a 0x229c155890919de 0x3c02484c67110ee) (w 0x1dfc3b9837706f6 0x144c15585cb134e 0x1dcc47c8bfc9bc3 0x144c15585cb1bc2)) (q (w 0x37842c1841c9bc3 0x2a0c29084e309ae 0x107648484430556 0x1c6c38881d70429) (w 0x251c2d686d507ca 0x35ac2e684e309ae 0x187c2218cef1c2e 0x85607880030556))) (q (q (w 0x8545fe89451755 0x2cca10ac2ab0a26 0x107220fc41f0b5a 0x10762ff8909042a) (w 0x6e2484c2a11cfd 0x20f43d98135026e 0x17fc33888450a26 0x24dc3d941b9883a)) (q (w 0x21140dc80f901ca 0x19c420e883d1066 0x5244de41b98bfe 0x15d42598601083b) (w 0x17fe338847f1a7a 0x13543bc8efd1205 0x21e42428a370e7a 0x24de30f8515109e)))) (q (q (q (w 0x110c49b845d0bfd 0x17fe0dc883110b2 0x110c0da82ab1ad9 0x247e48f8a84836b) (w 0x370c5f7493793ca 0x6d44184945803e 0x2caa0dac5ff0372 0xd2c48541b98b72)) (q (w 0x308c72a45ff9482 0x16a43b8490b86f2 0x242e022890a8ee3 0x1b64469891d1611) (w 0x251e28a84430da2 0x2b32541c2d31c39 0x2b5452a4acd821a 0x16443528e6a95ab))) (q (q (w 0x3b62352c6130c86 0x1a9622186a50a2a 0x6d419e88ad1082 0x25d40f88b1e9613) (w 0xc2c0d782bd000e 0x15cc31b8c95085e 0x16e4104866f11be 0x1a941b583630702)) (q (w 0x14ec309882708fe 0x210415585ff0ff6 0x22b40da844310aa 0x23522ffcb09036a) (w 0x21042ff88990a2a 0x269a2ffc1b510aa 0xa9427184d71d66 0xd2420f85130a42)))))) (q (q (q (q (q (w 0xed42a642a5867e 0x354267845a883f 0xaac15285fe81ab 0x227c43788551082) (w 0x2b541c442a5836a 0x17fc15282ab06fa 0xa960da88551082 0xb2451880d50675)) (q (w 0x17fc29282a4899f 0x84c4858218854b 0x1d6438286db071e 0xb4c44f82ab150a) (w 0x215442085510692 0x29ba290c1b5054a 0x16ac73f868500d6 0x7d4368899b0aba))) (q (q (w 0x148444c83bd1506 0x2104155886f113e 0xd2415280e501f2 0x14860da8855067e) (w 0x6d42908a651081 0x17fe2938a088a43 0x375a31bc4ab14e5 0xc4c4af46a5858a)) (q (w 0x235618989308da3 0x2dfa485c31317ed 0x11245b443998732 0x257e2548d809263) (w 0x2c824bac1d11911 0xe5c4404a09862a 0x23a62c088e89103 0x1dc21e2c3970789)))) (q (q (q (w 0x17844cc47718b06 0x29be1df8e5a9333 0x347a539c3951cb1 0xe5c5374a838262) (w 0x29be5d58a72872f 0x33b2539c5811561 0x15d44c487251646 0xb141888a3313f6)) (q (w 0x139c2d28cce93f7 0x26243ff82ab19ee 0x27ee4fd83110aea 0xc444fd8cd91089) (w 0x56c4ba49fb836a 0x1d524baced1135a 0x2d94679897516f6 0xc4416786710e62))) (q (q (w 0x1d943f14755858a 0x139c4e18a368ecb 0x22744228765114a 0x6d4221847f0eaa) (w 0x110c639476593f6 0x25d61888db6914b 0x24da4fdc1bb02e9 0x12cc59f49378556)) (q (w 0x3a72519c47f08ba 0x110c2898a331d8e 0x28ce49b8311059e 0x24dc5198c5b1075) (w 0x23023b2c1b50eca 0x28ce18a8c3d114e 0x1cc0aa4ab18eca 0x1f6c74c8e8895ab))))) (q (q (q (q (w 0x191c221847f1182 0x1d963b28ab10d6e 0x1d943ef86b71159 0x2ac62f0830a8d6f) (w 0x1d9444f80a10549 0x2e640818ea8854b 0x34ec5018b5f060e 0x121c45881291132)) (q (w 0x2c2618782c5104e 0xe8258fc1f31701 0xc1c2f481030416 0x14ec407899916be) (w 0x1cfc44c87ad0d4a 0x209c2218b09102a 0x1adc18788ad058a 0x22b42928765054a))) (q (q (w 0x280c51246b78eca 0x1f7c1878d3b16ea 0x1d9441382c50262 0x1ade09486b7054a) (w 0x1cfe3b28b910fbd 0x110c39f883f0801 0xa963b286b7054a 0x3aba10fc21f0b69)) (q (w 0x139c48744019ce6 0x10043f187c70a26 0x4a406c897b0886 0x6d406c831116be) (w 0x3b8c2434401854a 0x4a4221847f1386 0x6d418b80d916be 0x8ea0dac401054a)))) (q (q (q (w 0xe2c14d82a30c9e 0x1c0c3d6837d071e 0x1f7c07880eb1dda 0x210444f82a50c3e) (w 0x85442a44018a26 0x395a10ac841054a 0x134342837d17fe 0xa14487870511f2)) (q (w 0x139c19e87590e9a 0xba407a80e31a3a 0xc3c41f82c50ff6 0x227c15280d90886) (w 0x100410a851310de 0x38e0da8841115a 0x25d207acddf0e05 0x148422e847f0ce2))) (q (q (w 0x2dec66d41b581c6 0x6d418e86011ce2 0x19c429082a501b2 0x370c10c41b581c6) (w 0x15cc64a8dda842b 0x93410485b90616 0xa161c0853b099e 0x135c27187d11765)) (q (w 0x4c45418947116e 0x226406f80ef0886 0x187c23f82c5050a 0x227c30982a508ba) (w 0x7ac1b4882710de 0x3b6c1b48be503aa 0x148415280d90fbe 0xa160da884101c6))))))))) (q (q (q (q (q (q (q (q (w 0x3ba2200c7990485 0xc3c16286a5043a 0x36414285b5904e 0x6d40718521054a) (w 0x15d42db8c9081c7 0x3ac3f441b58a76 0x16bc4d342858f9a 0x8bc1648dcc854b)) (q (w 0x28cc07145218606 0x144c67d8bfc8c9f 0x38c46085810b06 0x10043e0464f8c9e) (w 0xa9c15086e48d6f 0x227c05080e28e7f 0xc12050c69b0c9e 0xc4c04d40e38bca))) (q (q (w 0xc2c1b986508c9f 0x15bc2b885e50b4a 0x231424383b70252 0x1d9628988d311f2) (w 0x2a5a3e8c4d51afd 0x22de2f288158592 0x230610183810606 0x23aa462c2931d95)) (q (w 0x53a487cafb0262 0xa9437148eb91d6 0x4b447542a5975e 0xd2415248eb8896) (w 0xf42152c909067e 0x251e1558a491c0a 0x28c24bac3b7188d 0x12ec1cb499988a2)))) (q (q (q (w 0x14dc5138ef904fe 0x1d641558a4907a2 0x1ac435a87170ef2 0x251c44f807702aa) (w 0x1a1473f82d6872f 0x4cc03785d306f6 0x53c0aa864b0ca2 0x1d3435a86f311f2)) (q (w 0x196429a88eb0eb2 0x20f4419847f108a 0x13dc27e8e748cb3 0x9344cc8e7491d7) (w 0x23ac31e8ea10b36 0x184c0dc81b50ce2 0x15d464885a50cb2 0xe5c4208803106e))) (q (q (w 0x20c21cbc53b0142 0xe5e1cb8855128e 0xe5c3ef86bf0f99 0x4242298966872f) (w 0x196645c814e8c7b 0x145409888b98a6a 0x266601b847c91d7 0xf62512c3b30d1a)) (q (w 0x1dc5b643d980ee 0x184c41a88f29467 0x15fe2bf8396906b 0x1f1a479c37315f9) (w 0xcf44a0428f851e 0x184c1558d209283 0x24743e68eb50fc6 0x17c43c687790f1e))))) (q (q (q (q (w 0x2c26104824c95fb 0xe5e1cb857f15f9 0x15fe1c58909071d 0xeb42a64909975e) (w 0xdcc62a4afd8b36 0x29c42928cac9643 0x2d962bc8ade9667 0x80c18a8a090495)) (q (w 0x273c02f88228497 0x234c4ad49cf8af2 0xe5c098814f0d56 0x13dc27e87d292b7) (w 0xb5c2ec890e96d3 0xa1e143824c921f 0x243a5bfc6b512ad 0x243e0a786ad12e2))) (q (q (w 0x1ac25c8c2031bb9 0x277656a807313ba 0x2eae0a78e250715 0x2eaa5fbc2a7175d) (w 0x8aa5d5c34b1b32 0x7a43464c2384c6 0x23845714c478a76 0x192c1b985a50ae2)) (q (w 0x144c3b285d11186 0x208a325c8f911a6 0x36323b2c3a3073e 0x231463541e183c2) (w 0xe2c5fb8390918b 0x2b8c1198e7e95c7 0x242634282339212 0x2b8e46988f91665)))) (q (q (q (w 0x23e41be85250ca5 0xc2a329c5ed0f0a 0xb5a5fbc3810592 0x17941814c55857e) (w 0xedc2d283730ae6 0x121c245892f1186 0x121262dc8d311f2 0x194446185a51672)) (q (w 0x92c74687e29187 0x15e418a8b651312 0xe5c4ad869b0fbe 0x256e084874a872f) (w 0xd2416e82510721 0xcf41a5828e9673 0x2c6e2808b1a851f 0xfdc00980170739))) (q (q (w 0x2422644c3b3075a 0x242606e80ed00ce 0x54a325c2030c95 0x1aac48482331dbe) (w 0x242606e80ed0df6 0x54c64ac0690d09 0x1a41df88c6995b 0x8cc57186fa877f)) (q (w 0x149409883bf0d0a 0x3b4329889f10de 0x316a329c39701ba 0xdf4616890903e6) (w 0x227c03b81310a4a 0x1a9c42082ab10de 0x194e1cb86530642 0x1dc1ef84b50acd)))))) (q (q (q (q (q (w 0x24260998ef68acf 0x21521dfc133077d 0x2b7a329c6530d4e 0x862125c5790496) (w 0x19ec3818ae39c62 0x30b60a986b10d66 0x345c4974cd98556 0x4c447c88d30a26)) (q (w 0x24bc289894e925f 0xa9c72a46538ca6 0x20d47738b1a925f 0x5a58dc6130a02) (w 0x17745174cdb8306 0x3b0433e86870eda 0x11f423b83a50882 0x14dc65884b50a22))) (q (q (w 0x1de43c7891d08fe 0x3b406c85510f1a 0x1fec2f887ed01ba 0x1e3c48e87d101d2) (w 0x1db607487fb0be2 0x1e14469813107d9 0x12d44b384410be2 0x194c3b680d908fe)) (q (w 0x368442043ed872e 0x1d441db89b70ace 0x4c428a8a8515ca 0x140406c847f07da) (w 0xfb61cb86530eda 0x33622b3c5b71911 0x1a6c441476d80ee 0x2b8a1f6c0a107da)))) (q (q (q (w 0x14d23e8c7050db6 0x1c6c3ac8a990906 0x1dc155876d0fa2 0x1dc6d08844945f) (w 0x1d641db86b502a6 0x11fc4e1853515ca 0x200a571c6530262 0x54a66ccb1b145e)) (q (w 0x1454632c07718ca 0x33643f48cef8262 0x33663388b6501d2 0x33ee1f383eb0a55) (w 0xfb41cb8cd915c5 0x2d943b6883695c7 0x221c1cb81310ce2 0x2b8c05083ed0ca6))) (q (q (w 0x1db627e8e6e87db 0x1454571ccb110a9 0x1db268ec3ed19b3 0x2f54418476d89ee) (w 0x1d6435a867116ca 0x145409888590a6a 0xfb61f68d1d0ca6 0xc33c86a301f9)) (q (w 0xb0c6d087cc8ca7 0xedc3298027003e 0x17440628137090a 0x154453888751666) (w 0x2ffc46986db0fb6 0x1e44292878511f2 0x2d2a161c7cf0bda 0xa742e685cb0b2e))))) (q (q (q (q (w 0xb0c1cb429d955a 0xfb43f183ed0142 0x3b82161c3ed0fbe 0x25121cbc5790c96) (w 0x24dc3e640298052 0xfb416187e3072e 0xfb434d87de8587 0x165e155886a872f)) (q (w 0xa3c325c2ab148d 0x19c43098b650f9a 0x1f5416183970a2a 0xa3e1f687cf0142) (w 0xb0e15582af0f69 0xe5e18981391d55 0xf342b9843900c5 0x1a8e228847487db))) (q (q (w 0x21d65948b3b0915 0x1f0219dc1890675 0x11442f4493780e6 0x291e18f8d1a928b) (w 0x3a4538cac502a9 0x2bb41ee4ac58696 0x2cce2d28dea95db 0x2a5a59dc0c90241)) (q (w 0x12bc76e4b4b8aee 0x34862928e2c9a3b 0xe3a6b6c4eb0a6d 0x36061bd829b8536) (w 0xc0a6ccc2610569 0x317c4034db78416 0x370e4c98b7298bf 0x13d26ebc02103b9)))) (q (q (q (w 0x1b44ab46dd8dba 0x2ff65fe88a69bbb 0xd3e1a782a30721 0x15342a7853b0af9) (w 0x8641d2859103aa 0xab403a8b5b0b9a 0x17541ae848a9bbf 0xe826f0c8b1077a)) (q (w 0x1fbc0b84e058026 0x8c1d547ef88fa 0x1b721d5c3dd07ae 0x1a1a70bc5c507fe) (w 0x14da70ec0ed01ba 0x1de43c7891d1c2e 0xa3c3ec4e178f1a 0x2eae0748baa9c4b))) (q (q (w 0x260a716c30f1b1d 0x47c3a34e3181d2 0x24ae225892a9caf 0x20761de88111039) (w 0x11ea72cc2a10b95 0xc4c4604e5b875a 0x7bc1d9854c9cc7 0x3a261a589b09ce7)) (q (w 0x1d34469899b1039 0x27a429a806900de 0x28bc524481d877a 0x3a7625786969d33) (w 0x22b2750c37712a1 0x280c5924ea986fa 0x22f41818db70412 0xb144138a7706e6))))))) (q (q (q (q (q (q (w 0x1c0c58f8a9294ef 0xaac35886b30cf6 0x2c9621885be963f 0x2ac425382910ad2) (w 0x15a6335866d0bbe 0x53c0a980dd1929 0x219c2fa87910d6a 0x15e45048ade90cf)) (q (w 0xc2432e86009413 0x299c38648e191c2 0xe045ba81c50286 0xc441628821043a) (w 0x5c6364c959116 0x149c251800d0026 0x113c25484771a6e 0x3a443f81c704d2))) (q (q (w 0x26e2636c0d901e2 0x21fc4dcc44f0952 0x5143ed870d01e2 0x36de06c81410286) (w 0x12b4755c317167d 0x36dc63687db1d5f 0x222c06c8c9510a2 0x251c3ed4c6d914e)) (q (w 0x229c504883d1d5e 0xc544a3883c992b 0x228c577887e9b6f 0x15d46db898914ea) (w 0x229c64a81410fb6 0x293c2488ac6992b 0x2cfc58e8cf70cba 0x214416283110a76)))) (q (q (q (w 0x229c4458c6d192a 0x325606c898298db 0x5143ed870d14ce 0xb1409481410286) (w 0x3ace3bc8bd09b6f 0x3ad644f85f30f1a 0xc22636c89518da 0x1e242f74ec18446)) (q (w 0x3b2e248899e9d8f 0x219c36680771059 0x214211bc153046e 0x155c11b88679b6e) (w 0x1c3400d85850b06 0x1e144cd8143028a 0x4a42f887910d6a 0x228a11bc88b18da))) (q (q (w 0x1fdc54789c906ce 0x22f454e81eb06e6 0x36de2c3882116ea 0x17c43c388d71925) (w 0x161c2c088a31da3 0x16741b1863e9db3 0xe041c187f70cbe 0x3b2c1848bab094e)) (q (w 0x15542ab83b703e6 0x1c1435a86f31336 0x184c2f887910f0a 0x20846db88511db2) (w 0x8dc45385850b06 0x32ea11bc88b18da 0x15542ab83b703e6 0x160c2f887851336))))) (q (q (q (q (w 0x13547364cbb8b0a 0x21fc680844f12ce 0x344c06c80f10fee 0x1e1c35a88d7029e) (w 0x4a443385f10f22 0x32ec0a181450e1a 0x8de636888b046e 0x324c3cfceb30f3d)) (q (w 0x160425487311146 0x30f445148678b0e 0x3acc358496795de 0x259c41e807702aa) (w 0x229c433887f01e2 0x21fc37b87f690cf 0x14dc26a84e509da 0x228c5e8877d123a))) (q (q (w 0x23f237bc88b0e62 0x160433888a309ca 0x228a4b3c5830b0e 0x208426a84e50dde) (w 0x1bbc46c8bdc8ddf 0x2b3c2a08c528ddf 0x228a46cca8b16f6 0x21fc4b388d90dde)) (q (w 0x219c42886f70952 0x222c4108237113e 0xdac6294237914e 0x1ad43e881548ddf) (w 0x1dc1558bd10efe 0xc54188883d10a2 0x8de3ed82371d6a 0xc5c4b98897113d)))) (q (q (q (w 0x219e25687308def 0x225e45386f71d6a 0x13942af893d1cd9 0x387c43f83b703e6) (w 0x16142c18637094a 0x21422afc8a30282 0x139443f895d1da2 0x161c2c088db09aa)) (q (w 0x157e451855f0a12 0x13b443f8d770fed 0x236a2c2c4d509ca 0x16142c385810a12) (w 0x21fc4b38c988b0b 0x157c44f85850c6e 0x1e24736455f9146 0x21fc44f84e50bda))) (q (q (w 0x228c2af84ab095a 0x31b411b86f7112e 0x193211bc88b114e 0x17c43c288f906fa) (w 0x19422afc5830b0e 0xc2470f83730a12 0x22542b284a48b0b 0x161c32888e30a12)) (q (w 0x69411146f78b06 0x16141be86f68f13 0xbf45e8877311f2 0x12b418b81410b06) (w 0x1bde2af889e8b0b 0xaac78545858b0a 0x24f62ba856a912f 0x7cc03b8387042d)))))) (q (q (q (q (q (w 0xb1471e830b107a 0x6cc0a7438786e6 0x25ce1e984a692cf 0xdf4545c2ab134d) (w 0x50c0a2870c97bb 0x191c28d8bfc98db 0x2cfc2bd8e2297fb 0x12a453a8b67060e)) (q (w 0x20f265dc2c50622 0x2d9c5018e8718fe 0x160c41086f70622 0x1ad464089388def) (w 0xdf432887af0e0a 0x4a463681ef0a36 0x1f6c16285830dee 0xecc6f146f79116))) (q (q (w 0x236c43f84d5089e 0x1604636851b1b36 0x139455548db8b0e 0x2ff443f80d911f2) (w 0x16041888cbb16be 0xe1c5ed4aab8c8e 0x1e443c386db11ae 0x2aac44f85f11a12)) (q (w 0x160c37b88a311b6 0x8da1c3c7db1116 0x1354613455f8abe 0x1c3409485091a1a) (w 0x2c5c68184a3093e 0x3be237bc44f0952 0x146c428883d01e2 0x20f403b86f710fe)))) (q (q (q (w 0x1d7c76746f7913e 0xc1c1b9864d0f52 0xc542c18587060a 0x22542bc882291b7) (w 0x179c25385091226 0x236e2c388db0bca 0x161c2bc89131129 0x21fc07888b89557)) (q (w 0x236c0948aab14ea 0x214437b83150a36 0x275423146f7913e 0x2aae55f883c91b7) (w 0x80c46284970611 0x15ec6f28913112a 0x2aac3238587062a 0x227c37b851b076e))) (q (q (w 0x2316078814e8def 0x1f6c1c3855f0ded 0x8de44582370b0a 0x2ab472984e10ca5) (w 0xc2a1c3c0030e66 0x3b142f944e18282 0x14742e4455f8696 0x54c63183dc8a3b)) (q (w 0x1e443c786b514d6 0x4ac09786868b0b 0x74c2f4465387ca 0x18418546f783a2) (w 0x212c050884c9557 0x15cc0e78b08957f 0x26845b64b098a76 0x1f346ef87b097b7))))) (q (q (q (q (w 0x17cc61a879097fb 0x30ac0508d70984f 0x309603b8c24986b 0x129425184cb0a59) (w 0x318e215843a8997 0x3bc0aa802308d1 0x1d3c48c87590d6a 0x81461185a298db)) (q (w 0x308e0d78df516d2 0xcdc5e2865b09a5 0x98c2d18a97065a 0x209c2a28c230456) (w 0x17a402b83cf075a 0x15b464484510c32 0xcb629d8577040a 0xcde2a481e31029))) (q (q (w 0x17a42bb8827065a 0x3224228853b0c32 0x31e423884d2865b 0x6bc06780d30a4e) (w 0x18642f4832d10e2 0x14ec4138c8908a2 0x15aa069c577188e 0xe72196c5b70792)) (q (w 0x327a238c1450286 0x7c0a745458b2a 0xd444e6481582a6 0x2fac55349cd8546) (w 0x1e5442b4bc597d2 0x190c30986749847 0x14ec49e46458c8a 0x32062f38d36927b)))) (q (q (q (w 0x118c02180230731 0xe660a7815508d2 0x115c165814301ad 0x1c8460b801881af) (w 0x32ee26a84e509da 0x1dae372876b0b31 0xcf41a9893f05d1 0xad404e4d77859e)) (q (w 0x2c2c0df83e70852 0x17432f84550a5a 0x2c4c6a38cbd0402 0x2b1c64c810f0396) (w 0xb140a0830716ce 0xe045af405d862e 0x504563805d043a 0x524409887b17f2))) (q (q (w 0x1c8202ec2c5062e 0x2dd404ec1390d4a 0xc5c655821d1026 0x2745af4429858a) (w 0xb1418b8cab0852 0xe3459486fa813b 0x221428a82ab06a6 0x20dc71d88870ce2)) (q (w 0x7cc105820110fa 0x65c0e2830706e6 0x27449f810f0396 0xb1416783170fca) (w 0xef443a409d80ba 0x56c10e419791a6 0xb1418183070702 0x20dc68b8d6a8853)))))))) (q (q (q (q (q (q (q (w 0x1de40cb887d0406 0x145429a874d0ea6 0xb1418b88130852 0x21f20cbc09d00ba) (w 0x65c02e88871c76 0x1747468b5e8853 0x17618b8197110e 0x1740ad8b5d0395)) (q (w 0xc5c162809d0852 0x2761a58c0a80bb 0x1c820adc5750a95 0x398c09e815f03c2) (w 0x204c2bc824b072e 0x57e7558887062e 0x57c41b86bf17f1 0x1ecc0afceab0292))) (q (q (w 0x65e0a0887b0252 0x8243ab82931851 0x345c50741cb847a 0x288441b81e18556) (w 0x65c0af86470a26 0x57c503887a82bf 0x13b44e2415f8aea 0x182c47441978a2a)) (q (w 0x13b41a386290853 0x10a63068428868f 0xca45f7817d01f9 0xafc1ba86a905ae) (w 0x18a426c88e907ca 0x16ac2c983470852 0x1de46b585cd0b52 0x1c044b888d7140a)))) (q (q (q (w 0xd341c886fd0dfe 0x216c39888850556 0x212c18b814910fe 0x21f45e7883700ba) (w 0x384c43d405d82be 0x3f640985090a4a 0x2f720bec34d0711 0x1744438b4d01fa)) (q (w 0x57c18b8bcf106e 0x29bc1558de080bb 0x332433e86870d92 0x38242ea84490046) (w 0x1de402281351162 0x2b94469899b136e 0x1d343a8875313d2 0x216c54285150f16))) (q (q (w 0x57c43e8bf9077a 0x2b92022c05d0292 0x1454094805d877a 0x21ec0af887d01fb) (w 0x1712022c0450282 0x2e9c24541358ee2 0x51a0afc8d315ee 0x15e46c643298192)) (q (w 0xc450046a9862a 0x235404287648d7f 0xe5c1898203045a 0x234c47f89f2872f) (w 0x53c35686ab12e2 0xd3438f47b381d2 0x73c0e9856e8e3f 0x28862938e6e90eb))))) (q (q (q (q (w 0x1a6c4264ba78a52 0x32662d3872897bb 0x36360e981cf0ae5 0x8fc30f857509bd) (w 0x1dea11fc1d3039a 0x19c47754d9b862e 0x377e155871c9b6f 0x26b26f0c51500b9)) (q (w 0x366c40b831701fa 0x3b526f1c7cb104e 0x12bc2ba8b0f122a 0x8fc41580a10e42) (w 0x366c40b8de31036 0x9140e981cf104e 0x4400580150f96 0x366e187877a847f))) (q (q (w 0x1bda3bdc3130ef5 0x296c38e4de3889e 0x171452883d694b7 0x1e345358779039a) (w 0xedc2fa8a518f1e 0x74c2b685a50ade 0x12f26f2c81b039e 0x12f60e981cf0022)) (q (w 0x200a6fac3fb07ad 0x142431b4e138aee 0x378e3098de29c47 0xaac2e68cc107ad) (w 0x2c00a85770e3a 0x29ac0e981cd0022 0x17d43c687790f1e 0x379440d8d8d076e)))) (q (q (q (w 0x1de46b58e129983 0x33042d285f50f1a 0x1522660c81b1bca 0x168a6f2c1d3039a) (w 0x1a6c11f4e13875a 0x18dc66184a29c7b 0x330e255844f0282 0x4400a800b0e42)) (q (w 0x543938cc10aa2 0x201a731c0110016 0x38f439387cb1b36 0x366e00880150016) (w 0xfda736c59b0a99 0x1caa1fbc5270a52 0x3652395c1d30afa 0x3ace1b98eab869a))) (q (q (w 0x1c14759872b1055 0x1dec38e85f30f22 0x17ac0e781d109c2 0x543938cc10aa2) (w 0x398c22e80110016 0x10e46e744e1859e 0x394124472b8866 0x38f42708d9a8493)) (q (w 0x118a11fc7cb047e 0x142424f44e1888e 0x320e2848c828ef7 0x118a660c42707a5) (w 0xd3462f4d9b991e 0x7341f94c5f867a 0x303c4a843f383a6 0x15dc2df841915d6)))))) (q (q (q (q (q (w 0x200c15382a107fe 0x1de46b585cb0b8a 0x12ec3c8878d0e0a 0x9144cb8cb10bda) (w 0x373e2d28821101a 0x1c1435a8c57071d 0xaac6b58a0f0efe 0x209c2bd871d00ee)) (q (w 0x4400580151b9e 0x172a62bc23f0b4a 0x15ec4c648fb91f6 0x26b40948aed00ca) (w 0xe3a6e7c23f062a 0x38f61558a991ad2 0x2d260e981cd1691 0x398e33b86130cdd))) (q (q (w 0x19244178eb38cda 0x19261b985090b4a 0x3ad6410880d1d21 0x106c2df857714a1) (w 0x184c3378eb50832 0x12ec2848245105e 0x35ac40183731962 0xffc2e582a1054e)) (q (w 0x17d43c687790b8a 0x312c5d74a51932e 0x3ad6410880d175f 0x19dc3368c571bc9) (w 0xffc75a882f14a2 0x172c2e282a70b22 0x32c428483730c92 0x17d43c68779132e)))) (q (q (q (w 0x4400a800b10e2 0x29465e989508c93 0x203474584e90c46 0x1de425d88611042) (w 0xe3c15082a70f1a 0x2f4e2fa87910e0a 0x1b8473f8d91100d 0xcf4410880d039a)) (q (w 0x17141d28b489b23 0x20ba5a4c4210fba 0x378c2d28d8d1932 0x37d43908e17076e) (w 0x2d246c884eb09c6 0x2f4c415869b0e4e 0xe3c15582a11006 0x12ec3828a6b0ef2))) (q (q (w 0x265c3c8878f0f1a 0x5443085f51962 0x208440680110016 0x20866ef88fa901b) (w 0x44005801515be 0x2a842d28c570ce2 0x20344138509105e 0x38f438e4adf8a36)) (q (w 0x15b42b98579076e 0x73c008800b002a 0x20825a4c23f03a6 0x4400580150af2) (w 0x245424786f69043 0x12f443a882f0c26 0x2d242d288210ca2 0xf9c2c8841e891f))))) (q (q (q (q (w 0x7342d285bf0b8a 0x107e005824503a6 0x2a841fb8c050575 0x22c43938de3083e) (w 0x20bc30986f70882 0x1de424787291996 0x1d4c38288d311f2 0x2b7c29a87590e9a)) (q (w 0x209c008800b002a 0xc6c52d43f7901a 0x107e008800b002a 0x201c20f8c5f0715) (w 0x209c3ac87051aca 0x107e1fb882b101a 0xef474c8dcf1005 0x123e11f880d104e))) (q (q (w 0x1c9c0e38af1189d 0x359437f8af3091e 0x142426a880d104e 0x14dc27287210a6a) (w 0xfdc415823f083e 0x123e00880150016 0x7342478da3100d 0x139439084ed0fce)) (q (w 0xfdc415841f0a6e 0x209c00880150016 0x293c593448f901a 0x12f443a89ef089e) (w 0x206c5a485a51042 0x14dc2728721091e 0x209c1fb882b083e 0x2c0e88015101a)))) (q (q (q (w 0xfde12281d30022 0x7446488a4f13dd 0x21d4593844f03a6 0x15d412281d31922) (w 0x3c44a341d39036 0xc4418a874b0e3a 0x4400580151cc2 0x204c40d8373047e)) (q (w 0x74e1fb864903a6 0x206c0e985750979 0x39820e9c3f70c92 0x23da20fc8070622) (w 0x1c7403b82ab185a 0x398418583150252 0x4400581d1002a 0x20ac1a6823f039e))) (q (q (w 0x19241be882f1b6e 0x74c2a883f706e6 0xdcc324841f048a 0x19dc334401187ee) (w 0x74e3c18ab483a3 0x30211fc2ab1825 0x9161da840f0806 0x18a21fbc2af0721)) (q (w 0x12dc3bd441f89ba 0x1f4a247c5eb1962 0xe7c0a4848f1a1e 0xfa41f7845d0742) (w 0x219a247c01107ea 0x50425344bd863e 0x21c426eccb10a12 0x441d0839f097a))))))) (q (q (q (q (w 0x12f42478746897b 0x123e1c782ab0e3a 0x260c65881291739 0xe7c1ce8c0301b2) (w 0x247422680110742 0x1d2a25ec5f50f1e 0x356451480190696 0x19c42548a7a8033)) (q (w 0x643a384bd0fa6 0xe2c1ce848f0e42 0xfbc1c782ab0e3a 0x6600883f507d2) (w 0x353a247c67113dd 0x14243208e9f1dca 0x14dc29a84d509ce 0x19c41fa83e907de))) (q (q (w 0x1c0c48e86130022 0x17c443846498032 0x6437f898f0c92 0xe7c04984a68c93) (w 0x128a334c0110742 0x19c42548a8705ea 0x1c842f485ed0fa6 0x6437f898f0c92)) (q (w 0xfbc1cf83f50746 0x184c00883a107d2 0xe841cf84dc8033 0x264c6b244dd8022) (w 0x1bde00c87230c93 0xcf41558e870e39 0x1d2c4c9838b071e 0xb1432b46f78dee)))) (q (w 0x15ec38e46578fca 0x1c141c782ab13fe 0xfa41d185370eb2 0x1c8c008839d1976) (w 0xfbc37b87d30032 0x1dee00883e907ea 0x12a43a38aef0e41 0x783895a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,548888),(2,761166616981053492),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,77078356021288100147789886),(20,26391030702085),(25,98967322140813),(32,115461603062463553644249140),(34,136903425990740),(36,1288081174635429895),(40,84929621543246900267909127),(44,13825794191),(46,56631157776406),(56,1261030437329993745),(71,92369178460297),(72,11879645328),(73,1826937),(77,9408668234492650209430),(78,8523259933),(80,16979255381),(84,1153061708313116883),(88,3514460),(105,5172628537013986830294072018935928),(106,117661972979867),(107,118207835963539),(113,124807321944214),(115,14942159953224739758086),(122,21542699095),(125,1139538264241578153),(126,10134282327),(127,207993875794555023565875363844),(154,911156513711604122249974988844),(166,1148557009912299708),(172,69825901289554),(173,1121523315976470692),(175,1022615853111144877463259627542),(190,1441220604396478512),(191,14094924830806597419078),(193,9224371956933029240979),(195,619037123143232545580559597714),(203,562997786338361373),(210,136904701436071),(215,117661570228358),(216,101715093651496),(218,140204444541135),(220,140203303690415),(225,16913375373),(226,136901949825159),(227,1121518367436087446),(228,186922681524277),(229,1044962119492427926),(232,9408974522153567109310),(233,1032556849055537519418724229180),(237,1315075283132653572),(238,1315079681447600132),(240,136904700575785),(246,1062977068563013765),(248,810742502202318980),(250,2150190453584585897409895756611588),(251,1333122117772058631),(252,32038674249289998237229062),(253,1324114368627269638),(255,23689920553),(262,1035923583082487942),(266,306271165692018696),(269,1950287892530503709),(270,828761849185280148),(271,311994441502579288907440308268),(273,126457663250599),(281,1819630179841818677),(282,99517144924293),(283,876630),(284,563016480049553468),(285,307041168527758110209454997532),(287,184667377609375752),(289,21475344401),(290,64080337249461892902092932),(292,14647097636781151133702),(293,136904701190294),(294,102266259734690),(307,8707881124070914588813),(308,9408960992110882447510),(311,66526158282805),(316,1121489223062052949),(319,24696447015),(322,6198808653876867432469),(323,860289795288826018),(327,1139537711398584407),(333,175926021578793),(334,8032745365302281415640391833042985),(335,210015244574814),(338,14905541226990418763829),(347,105015240130704),(348,1712272),(349,1148557009912176828),(353,11275468849),(358,1148542163887808659),(370,9445872497402972487837),(377,15790975927630359339028),(382,136904768684185),(404,963853893275656326),(406,9408884439714182652111),(407,1135011022027194523),(411,631420755219230909291843362978),(412,124258908332187),(413,619035913110468662295442718866),(419,940872212810493491212571754525),(423,175924880678941),(426,11363433064927097757716),(430,108209708004949294739423255),(433,1139514621251829917),(438,860291444757594268),(439,193522435809309),(448,140200551743650),(451,20771337599837721755763337266649415684),(457,80273342496835),(459,8560329674634894262425),(460,6896712543703496560642099014475796),(461,1139548160517439581),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,1477358804298989638),(474,116561924366468),(479,51682885181447),(482,262474421489161483201370275844),(483,12027736550504854511622),(488,216195324652494868),(489,126457663250566),(492,194066553970708),(498,15053020595190753755202),(500,923326993851793540),(502,69823804943402543954854023),(503,932334193106534532),(505,15570935971),(506,986377388634980484),(507,21475328017),(512,6174523409),(516,7600851279873414643848),(526,136901614051380),(527,14020088513048997437500),(529,70126220951325228144033927),(530,15237506052525449068558),(532,4612240021110173220910),(542,22884876375),(543,15053020596840490975298),(550,2883805),(556,1387177408666705956),(557,981902380739747986),(566,10883889788148015767558),(568,968382232652865668),(583,9408979025202364735701),(606,64987621774860940143960089),(608,202316515500080),(613,9371918885175290282134),(615,75566202618122521378521275),(622,7932789082711437377657),(623,1135034664614199460),(624,1531274456545263635),(632,262472003526792244403747471364),(654,176478999117872),(655,24696946733),(656,574461608994011161171470721160),(674,51177813408810595619684113652467777542),(687,544964694386122772),(691,9408915964911037358277),(692,9445881505704490549398),(703,1819630178432172085),(706,13909844948905871220744),(708,76776087821500786332549145),(709,208915598770235),(710,21476401212),(711,1324114368560160774),(715,66524010586141),(716,1639378441399271468),(721,138554371571884),(730,9408956469815530389624),(735,131407076245678),(736,139654017433774),(749,911162256884069097326898675778),(750,15053034108739421585474),(763,66526292287513),(764,270242368672964628),(767,1148538315932745878),(782,1144052860663316666),(791,136904768659609),(795,122060220833945),(797,9335070436322008604836),(798,1139529467276009619),(802,1139547061006074044),(804,68727597416501),(805,6308724777),(807,9408614189647384486038),(809,262470492037476332790977060868),(811,5172631008360667382489904929882244),(812,194065480204308),(820,7932775571912555266169),(828,1751936540138848260),(829,3481897),(830,1769950938648330244),(831,4612077870081433215001),(832,8523669552),(833,1751958533056086060),(834,1823994134176776196),(835,1842008532686258180),(836,7748447747163028619411),(837,210015244755006),(838,1044959372659425413),(839,194073801728008),(840,11400650838089163833364),(841,21542830128),(842,14352044320389790793794),(843,1121523865061073049),(845,991319),(846,1035946675980648595),(847,3318031),(848,193522435866653),(849,990912329042010308),(850,12147957893),(851,69827109249049),(852,1121523312151003272),(855,62266173671216612128178312),(857,3514649),(858,3547417),(859,1116971880478900286),(860,3416349),(861,3514653),(862,3547421),(863,623993417214851918167220232325),(864,3547423),(866,3252517),(869,3252519),(871,3350823),(872,104464947290247),(873,1153060607123431581),(874,37480722203628425615786028),(875,163279154626568),(877,3547433),(878,2515281262251981731506388558430236),(879,176473294159880),(880,14942340130748496445506),(881,1819512527466643500),(882,1842030525603495980),(883,3252549),(885,137454121820307),(886,1121523864859771033),(887,9408979025202632827037),(889,3547445),(890,3318087),(891,77076953757983526729228350),(892,202314233544749),(898,3547457),(899,3318109),(901,46733740654612),(902,80273342496875),(906,22079717424),(907,3481929),(908,991299),(910,756685010740740136),(911,563016477431971876),(912,954843394345042004),(913,1134987379439861884),(914,1143994578694602878),(915,963850593599782998),(916,1035908187637710950),(917,77077212323189069018480783),(918,1134986279256465449),(919,4612100396326377136148),(920,1148557009912266936),(921,1787965337157812228),(923,47834460495901),(925,3449175),(927,224857241894961),(930,1445688469291941924),(931,684627416702812184),(933,810728206269186100),(938,631425893781149059775397691512),(939,1040435979876663446),(941,8597155632980245651604),(943,3449191),(944,3481959),(946,70126220694607953212260484),(948,8389361709),(949,37480722275684918933962796),(950,9335047913926496256052),(951,9298280533713791295624),(952,33551491928950896100589612),(956,3481969),(957,77076953915616110891270206),(960,833250051756556328),(961,616559731722591021449333415989),(964,136903023714471),(965,6912925734),(969,8120664112),(970,138548934582325),(971,968375086901174407),(972,2629724),(973,51177427936563469212387987540404125700),(974,138004615635100),(975,3121259),(978,972894631594459229),(979,71946615370702779726509971208621162502),(985,3800421121490753363990),(991,208915598762037),(996,83572547723273),(1000,15975119085003753037832),(1001,1117012568181407864),(1006,180326282944580),(1010,140754200232117),(1015,4462664967282427803512542579458180),(1020,1148517422325768342),(1024,1153058408301502617),(1026,1153058408100176025),(1028,1585407823303360700),(1029,11843372695856515293204),(1031,1116976830361927800),(1032,1540287703248216083),(1034,153933305790469),(1036,1044959372592316565),(1038,31133455840301346478948377),(1039,1612349146651181143),(1041,1044962122311188649),(1042,1148557008368713906),(1044,544989986912116756),(1046,1324083581899038729),(1050,1153061709319733421),(1055,139100368904345),(1060,68727597416477),(1065,1824032070549258244),(1070,9408668237791386419350),(1072,8120680508),(1074,8523817020),(1076,180333128179791),(1077,66524010643485),(1078,7859069664260307075112),(1080,1116972980930379896),(1082,127558852591779),(1084,1035926876180766772),(1088,32039855025580842439712786),(1094,24696938537),(1099,238713322185367572),(1104,32040297616812779986280454),(1106,423388948346871828),(1108,1044962122311188615),(1112,1540287703718486098),(1113,1540287703248683087),(1114,626473226892776360600414953525),(1115,77077581330112742876848290),(1116,51678724407316),(1117,423388944185589768),(1118,104465954152598),(1119,1720444885033271358),(1120,77077581330115491655917730),(1121,7748727289405614060789395989651518),(1122,1261054628464893974),(1123,3468379737509561810952),(1124,56630687637529),(1125,108313439240333),(1126,188022327394329),(1127,262470492037476332793191866412),(1128,9408812373322977894598),(1129,3383639),(1130,1044928033289609351),(1131,3416445),(1132,77380661434361466324426914),(1133,102770058275970783923052564),(1134,7564052382712138514580),(1135,1153061709319880894),(1136,631424684228144633746916950166),(1137,1720444884832018494),(1138,4612068869477369036820),(1139,66498963579883003948712076),(1140,37782953658532082238308398),(1141,5838675988),(1142,5756068766866458976280),(1143,1771072099553237975048),(1144,77380587570808037050065044),(1145,101165136601139),(1146,1531292598621872148),(1147,270242367599198228),(1148,3383679),(1149,7382482992),(1150,563017031013466204),(1151,1387154318519672857),(1152,1148557009912430812),(1153,71334740735372763992096820),(1154,3137657),(1155,8117540287063797440665),(1156,1261055727171215367),(1157,1044931881915850887),(1158,6678523090535292575892),(1159,28412966764657727445843988),(1160,572024230268092508),(1161,69827176489054),(1162,1148557009912398040),(1163,103910157811774),(1164,3416405),(1165,37385073246216),(1166,3514721),(1167,2629719),(1168,2629726),(1169,51681207746608),(1170,139652943814862),(1171,28790472796),(1172,25703465052),(1173,1540282755445891091),(1174,37783433282889047305846804),(1175,217710416355377),(1176,188022595969049),(1177,9298203972522206658692),(1178,28723101744),(1179,1116971880478351369),(1180,21475876924),(1181,9334908288592877338778),(1182,136905171460294),(1183,689132662241525788),(1184,13578389044424063033392),(1185,6198795141428650868776),(1186,1126024166355148978),(1188,9371635122109512581172),(1189,8120745992),(1190,8120942684),(1191,3375198),(1192,262470492037476332793191841836),(1193,828760199313670279),(1194,959370087072440467),(1195,1261037034399662085),(1196,3088476),(1197,64381941429492603098791988),(1198,990910129817165977),(1199,9187514498681872752846),(1200,3407964),(1201,104465953898643),(1202,21476401200),(1203,1261060126694121492),(1204,972895731307806868),(1205,6308741168),(1206,833251703238492188),(1207,105015844151461),(1208,3416373),(1209,69521425950599287017750662),(1210,180333263233032),(1211,25692699239112873404039188),(1212,562996686222671901),(1213,1139511872942481556),(1214,855785096015585430),(1215,3137857),(1216,25703202864),(1217,66522131382292),(1218,50583239688212),(1219,3514709),(1220,1148557009912398008),(1221,11363577184513824161817),(1222,1044936279962443912),(1223,3449209),(1224,3088705),(1225,2629753),(1226,8120680496),(1227,991324),(1228,8117540287062857785477),(1229,3383655),(1230,69825095966782),(1231,116010826121366),(1232,92368640614409),(1233,1531270607113969684),(1234,572025879065772080),(1235,572017632124321840),(1236,9371806272641328963731),(1237,10478313616807741784076),(1238,12349366422),(1239,1143998428126150782),(1240,279256165802983460),(1241,563017031751532604),(1242,1711437685778194461),(1243,3449161),(1244,1121514519010640005),(1245,127558517137614),(1246,136901613223960),(1247,572025878461456413),(1248,990910679573217485),(1249,17047404639),(1250,51683221028924),(1251,3121473),(1252,68727664525341),(1253,279256163923705876),(1254,562974695184695304),(1255,9187519004480455909527),(1256,14942340133497879494722),(1257,136904768684213),(1258,1387154318989631508),(1259,136901815607429),(1260,21475328041),(1261,1121523864859648153),(1262,38484584857617),(1263,544759510679549847462585991314),(1264,22013321286),(1265,3910993494594889752580),(1266,21475876912),(1267,207994783005536658841307095046),(1268,6308806664),(1269,2883711),(1270,2793801),(1271,1153058409375523029),(1272,1153061709319880926),(1273,1540287703248683030),(1274,7859209291242790887558),(1275,1153061709319626942),(1276,175926021685265),(1277,65288783368158364619120776),(1278,262470492258846274375257702404),(1279,1135034664614461636),(1280,76171071437359852419358856),(1281,1139514621721690274),(1282,3449129),(1283,136904768675993),(1284,1148554809680666774),(1285,8560307158836116242568),(1286,6308806724),(1287,7382745136),(1288,76169374120719644240347284),(1289,1878069772278399036),(1290,1878069772278267964),(1291,563017029939593276),(1292,68727664771132),(1293,9298203972522273767557),(1294,11990861078954968186946),(1295,101167217803412),(1296,77077249216676667621539892),(1297,315265719287840776),(1298,8560307184677793996933),(1299,193536058826760),(1300,968391031027835033),(1301,572024229194334270),(1302,9371707167057019330582),(1303,391842307391037461),(1304,137454121795771),(1305,66523205148692),(1306,15385147574503235821645),(1307,463922444840394834),(1308,423388948346847302),(1309,6174507056),(1310,175925887311889),(1311,1139534965237235890),(1312,1531270608053510173),(1313,38484584857608),(1314,153935184863237),(1315,1153058408100077721),(1316,38485658640404),(1317,810733705034899477),(1318,7382745105),(1319,9482775003198496850098),(1320,61146678568815328171453619924724203564),(1321,1531393203801333789),(1322,279256165802983444),(1323,9408915964910768808070),(1324,2302044),(1326,1148555905367113890),(1327,563017030878797872),(1328,227054990180377),(1329,208915598884909),(1330,5838962729),(1331,828761849185075333),(1332,175930249445405),(1333,3514697),(1334,210015244632123),(1335,15054200538293124767792),(1336,2213847999418284015624),(1337,6896328783197754171519024765239302),(1338,1121523864994226360),(1339,42041865976263585510657810174289584136),(1340,50579212763144),(1342,114860497212360430753120276),(1343,153941761531924),(1344,127556503052325),(1345,50583374020633),(1346,2883671),(1347,1153058408234655928),(1348,631419243840446821342454792354),(1349,572017632124321833),(1350,1035926878865449012),(1351,103366442524836),(1352,23623360604),(1353,1333091880732508185),(1354,126033652911562739270451205),(1355,631419546256495266526410383522),(1356,180324604911641),(1357,1612349146651058246),(1358,101167217877149),(1359,136901345706132),(1360,1148557009912447198),(1361,15385147558008749203476),(1362,54407860551667615931891737),(1363,1783483730447679532),(1364,1148555359906676799),(1365,896320791397974151),(1366,14610298737421724516418),(1367,851279847053607069),(1368,138001461330070),(1369,129757942677573),(1370,15385147558010427047996),(1371,7382859870),(1372,7248511024),(1373,6174588936),(1374,23690002500),(1375,1139528367697461300),(1376,13355417608),(1377,153941627314198),(1378,238710573406298120),(1379,136901949825174),(1380,810733701075476532),(1381,1139538264241578148),(1382,66497856775238581711151237),(1383,136901815607460),(1384,1139548159443574941),(1385,1531332180906229780),(1386,153933305774097),(1387,382843353668198408),(1388,1720444882952806479),(1389,1531270608053706820),(1390,153934379556884),(1392,193520355418141),(1393,136351522209844),(1394,51682885550102),(1395,3394583760612538630164),(1396,828760199112368275),(1397,111225750692521606310887490),(1398,38484584873992),(1399,68725181423641),(1401,3449113),(1402,2629913),(1403,15237506057473788264470),(1404,279249566853939220),(1405,153937466564628),(1406,1139534964834541732),(1407,12544348967910376710169),(1408,990910679572709509),(1409,626473226892704305760928497784),(1410,7342632901535245418628),(1411,12544348966810663755796),(1412,1071983718196265132),(1413,17047216301),(1414,127558852591782),(1415,136904701427878),(1416,117657945956485),(1417,999917878961823879),(1418,1135012122142802076),(1419,118761685827731),(1420,1117010915222388856),(1421,77380661434351572665778333),(1422,140754200355000),(1423,1265609361892646937),(1424,860279341270245384),(1425,109413756452999),(1426,131407076188334),(1427,139654017376430),(1428,1860043277261791270),(1429,130857454854319),(1430,22079701040),(1431,569517707998579925212902785177),(1432,69521019982594984262156422),(1433,13209409119247152169047),(1434,29059178544),(1435,65288783476258500376731781),(1436,1441321209106374676),(1437,6641530511650326749316),(1438,7969822190145161576581),(1439,136904701575352),(1440,572025880273715260),(1441,3088727),(1442,544992186069606422),(1443,572025880273731646),(1445,77077544414110445611589794),(1446,1035944471051493460),(1447,1035945576267300947),(1448,1044962122310688903),(1449,68727664787485),(1450,9187437930889862357145),(1451,999917878961578119),(1452,1017921279804940452),(1453,180324470693905),(1454,1040432680938946695),(1455,1144015472569794708),(1456,1135011021691650204),(1457,131403989008559),(1458,140754200354985),(1459,101167217893526),(1460,9335169515514951745656),(1461,1148555358832672879),(1462,66522131365896),(1463,238048428654640),(1464,4686036001304657494064),(1465,175930383761456),(1466,9408668239440653861014),(1467,97318457376933),(1468,684626311486185496),(1469,77380661434328480975593634),(1470,954848893111279751),(1471,1950087777387347973),(1472,1441249748434731056),(1473,9371648620261259255829),(1474,1720506462113882237),(1475,210015244755031),(1476,8523817008),(1477,69827377684528),(1478,138004548583588),(1479,98966516506685),(1480,8560329705974331154566),(1481,262470492037476332793393225777),(1482,270245118056202276),(1483,972895731105456151),(1484,846777897163571333),(1485,1819512527466668073),(1487,15384967400829514850324),(1488,64079746868077093224218708),(1489,1130522268155822230),(1490,23623073883),(1491,9408843898519966613556),(1492,237503034941488),(1493,96725430024618897746141209),(1494,14647975849154721423385),(1495,38387305910391853193617452),(1496,544961945942671368),(1497,168797668150216573936684183442075429158916),(1498,186923084324932),(1499,23623065685),(1500,153937332346899),(1501,4685896383670438576148),(1502,77078171589914098054824056),(1503,846776247694557221),(1504,131403519164581),(1505,207993875794555024665588318212),(1506,119697677108564914904727598),(1507,64381498707634834069553192),(1508,1144034165945630846),(1509,13577956699959549460590),(1510,153933305675783),(1511,16711876777),(1512,3014763),(1514,153934379556886),(1515,9371914346387263750270),(1516,23623344213),(1517,756683910355820564),(1518,117659824758836),(1519,1711436584052031547),(1520,544992186337902630),(1521,8117535783456384163848),(1522,103366241058964),(1523,977398225181523992),(1524,1711543788650594349),(1525,208915598639163),(1526,1261054627659587589),(1527,1333091880732368901),(1528,83021248274452),(1529,66522131382280),(1530,815249400095285269),(1531,9408681745291330994326),(1532,1121515609998917656),(1533,9150292209824074612856),(1534,911223011752837758630902235160),(1535,210015244501051),(1536,950360688592978068),(1537,990910129817288852),(1539,1153060609605869661),(1540,23623360591),(1541,1040444),(1542,108312969494662),(1543,21475860539),(1544,76170185763930494244798588),(1546,66525151657992),(1547,8117535783463230546077),(1548,1135008823070654488),(1549,21475229743),(1550,8523817001),(1551,76170370389032406965518484),(1552,136904701575337),(1553,1135006072613863485),(1554,194066553970710),(1555,544958096578101268),(1556,8781695141205238923414),(1557,981902380337037398),(1559,1116978477884440637),(1560,999917329072046230),(1561,17181909161),(1562,9335034403677772824780),(1563,1589840494832894014),(1564,9335169515514481582200),(1565,1950105370647273477),(1566,1148557009912004777),(1567,1914056232663285768),(1568,999917878961037335),(1569,139654889177183),(1570,999917328065020051),(1571,1044962121438535813),(1572,69827377725500),(1573,14942434715137905098818),(1574,14610393321811133169730),(1575,1121517267924459668),(1576,51683221012528),(1577,1148557009912430780),(1578,1387141674538803220),(1580,193522435866709),(1581,1022608294704956338390071697430),(1582,5679337159514763458467752835358745),(1584,999917328870326343),(1585,16040730828),(1586,51679798173718),(1587,51678724390920),(1588,959366236432547868),(1589,15973802153),(1590,1589821251701121029),(1591,69521167678161807784345734),(1592,1040432680335081608),(1593,423388948212629524),(1594,131407076245695),(1595,1144052860663341242),(1596,69823657410009289765077124),(1597,64382089111547529435299997),(1598,7895909072374262341653),(1599,8523726889),(1600,972894631259168916),(1601,972895731105652807),(1602,2687043),(1603,2883663),(1604,119861063303365),(1605,1148538315999994054),(1606,3407993),(1607,563016480049487932),(1608,1121527164670107874),(1609,1711436586065690677),(1610,81921736646678),(1611,981902380739747991),(1613,180324604911623),(1614,101166210342935),(1615,6247145584145743035067464222392326),(1616,572025879401390172),(1617,28522168428),(1618,9371986422124787318934),(1619,2535563671855448907461402672087084),(1620,56631157776392),(1621,7969822200040766210183),(1622,122414069709913802066247684),(1623,999917878962176153),(1624,991326),(1625,563001636642512956),(1626,131404995559591),(1627,4685896379820604104724),(1628,1139538264241643693),(1629,532373460936253588940776251485),(1630,7969961814927749488775),(1631,7248510993),(1632,126457864577158),(1633,1035946126090641542),(1634,69521204589670402033369222),(1635,188023401275474),(1636,196819494387791),(1637,1720444883556876350),(1638,25636626535),(1639,7382728752),(1640,7969822190145161560199),(1641,4612109407375734571030),(1642,8120721449),(1643,68726725247036),(1644,136351522152500),(1645,75566055071188231870718099),(1646,6198813158030546354216),(1647,59377789141040),(1648,136905037242564),(1649,136904701411437),(1650,959367887847833733),(1651,972895731307823254),(1652,6678478045741919027240),(1653,7859128219301800099880),(1654,136904701427847),(1655,5838807065),(1656,1540287703718486038),(1657,8486358059002610696360),(1658,202322018680940),(1659,16712057063),(1660,122060287959187),(1661,14967029965),(1662,77380661294714143345311906),(1663,828761849185149061),(1664,990910679572783237),(1665,972895731307823239),(1666,68725584355350),(1667,8389238844),(1668,572025880273862718),(1669,137454457340082),(1670,990910679573217413),(1672,7268863942938726662278),(1673,1261037034668236822),(1674,1531270607113789465),(1675,16711999599),(1676,180324470693913),(1677,1153058408100200601),(1678,140754200207513),(1679,50583374020630),(1680,572004986129686536),(1681,1387155418031472669),(1682,207263780880409),(1683,1067452079008948356),(1684,9335178530960543547549),(1685,1144050653183541301),(1686,29058629680),(1687,972895731106570390),(1688,954848886466486293),(1689,28522168368),(1690,1148557009912316094),(1691,972894631594926228),(1692,9408879927867479834831),(1693,99517547618454),(1694,140754200355032),(1695,999917878962176135),(1696,8191327264457945718919),(1697,1121518367436087431),(1698,8560307180278941778052),(1699,972895731106242695),(1700,8744680027829260558468),(1701,549710667369995814319500083332),(1702,1153058409711075525),(1703,9445881521098660233422),(1704,5213205731088211156345612422815892),(1705,1387137825643929620),(1706,8191322758109539254407),(1707,9335025395928627650713),(1708,1139528917520195737),(1709,990910679572709523),(1710,127006747730084),(1711,24696963089),(1712,138554371571901),(1713,999919528296767623),(1714,175930249560117),(1715,8523669571),(1716,2695489),(1717,24696963113),(1718,23622950941),(1719,103915929854108),(1720,981901280825409620),(1721,56631157776451),(1722,69826371108926),(1723,55617266225352479594938429),(1724,2883807),(1725,14647012045846229434372),(1726,972894631594500229),(1727,23623073879),(1728,175930383654953),(1729,999919528296767638),(1730,139654017433777),(1731,56631023558738),(1732,101166211055763),(1733,175926021627933),(1735,7859141737249454194841),(1737,8120664105),(1738,175926021685289),(1739,68727597342761),(1740,103915728519336),(1741,102763306898248045389381652),(1742,8707908162161353261224),(1743,108209708004949294739423238),(1744,15503769769),(1745,1121513417351659677),(1746,13578389044424063524881),(1747,8560329705974398263431),(1748,1878069769795043388),(1749,981897982155882520),(1750,959366236768223379),(1751,9445881522748464136354),(1752,77380587633858430155210914),(1753,27717001319),(1754,6789217068525815013509),(1755,9408979025202230313134),(1756,8560068465856640852101),(1757,1017926228882333860),(1758,15385147558008279416877),(1759,16040902799),(1760,972894631594852373),(1761,69827109027888),(1762,8523595793),(1763,14610298740171107565634),(1764,1153058408234393753),(1765,32038969473756369778688004),(1766,837766848812695697),(1768,1720497661725851751),(1769,99516943638678),(1770,23623344157),(1771,1315079681447600137),(1772,153937466695705),(1773,9408965508355497230498),(1774,1261037035473543173),(1776,6912925718),(1779,1540300897388216345),(1780,1071983720075411625),(1781,13209409048328652177495),(1782,1071983720075411495),(1783,210015244632158),(1784,23623016525),(1785,162730472685576),(1786,180326148710470),(1787,175930249486377),(1788,968375086901149849),(1789,7969822190145161552008),(1790,9372085499664435216408),(1791,1720444885033345086),(1792,21475328045),(1793,8523825255),(1794,65894242622850079749456004),(1795,77078245444446037107916990),(1796,180326819881028),(1797,15089828501747556081668),(1798,66524614721584),(1799,1612356293946564646),(1800,544759509646401568347849367685),(1801,1135037412521058476),(1802,963883583310864535),(1804,1333091880732491801),(1805,1387137825308483604),(1806,15089733919008555704326),(1807,8191327264456402321558),(1808,2535563670948496279326199804018734),(1809,118211795427423),(1810,9334863232799689334808),(1811,32039855016569794759639046),(1812,1076464776895651990),(1813,1711436585126027349),(1814,959366238378950809),(1815,1842030525804879918),(1816,544964693916327958),(1817,8523849781),(1818,1711437685778645052),(1819,623987674226953477864749039769),(1820,69825901346903),(1821,8523669591),(1822,38487068057625),(1823,117661570228375),(1824,1333156202632519688),(1825,1720444885033345118),(1826,175926021685293),(1827,175930249560109),(1828,202317522247757),(1829,8120680489),(1830,65289853400911829846261893),(1831,23624130654),(1832,1720444882952634415),(1833,119688268305299409180672066),(1834,217710416355372),(1835,64381978300462753186365464),(1836,24696963119),(1837,990909030104408212),(1838,911161348935213191654696943660),(1839,188022327492615),(1841,9482775008147104579774),(1842,1950091627557322772),(1843,1134991228871409788),(1844,76473118397796776538341508),(1845,24696946729),(1846,1139534964297597092),(1847,981897982156111924),(1848,101167217795220),(1849,1062973771169046661),(1850,981897982156013608),(1851,59243416400319521383055493),(1852,1711436585126035509),(1853,1387176309222187044),(1854,1711436586065559605),(1855,1819512527668027438),(1856,756690507694317608),(1857,114859316620739711664037924),(1858,1153061707239112815),(1859,12617949353),(1860,279252317310844957),(1861,68727597416507),(1862,10134478935),(1863,77380661434362018630697122),(1864,262470492037476332793527386156),(1865,111229993506708954290946114),(1866,1261055727976554521),(1867,1387207101520511029),(1868,391851654045311001),(1869,851279296895164548),(1870,1121523864859746457),(1871,981897982155915292),(1872,2576128490155799620174094440710188),(1873,77380587633858429484122274),(1874,6678405983748827086872),(1875,24698019857),(1876,139654620708927),(1877,1441220604396478505),(1878,1144000075715551317),(1879,136904701567129),(1880,202317052117039),(1881,1148554260395049150),(1883,1040435979876712617),(1884,619027450555899340452879679642),(1885,9334881263145949888674),(1886,15089819494548301324294),(1887,1720444884831682607),(1888,8486430124843791220886),(1889,2150158270771006118239079124811820),(1891,3121273),(1892,810740850182971444),(1894,115464222261428490498195516),(1897,8707908162161353302184),(1899,9371990951566763212966),(1901,9150287705672744869909),(1902,140754200232089),(1904,3375191),(1905,2809943),(1909,9445881522747927412910),(1911,62870489056614781230874760),(1912,1657384040728494127),(1913,1153060609606656157),(1914,1121479878622183448),(1916,51679798173716),(1918,24698003497),(1922,633901772789696058665725083805),(1923,626467785914823264191076696196),(1924,1333157302144147481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2609013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13944e58dc10e41 0x4a40a085310e8e 0x1e0c24f84a30a12 0xd341c58703123a) (w 0xe7c1ce877b0e96 0x1f4c00c87230742 0xfa41fa83ef0dee 0x32ec4cb40198022)) (q (w 0xe741d188250e46 0x21c400882c50742 0x1dee16288248def 0x1ad43718bb91959) (w 0x31b43b4837506f2 0x4a43a385370eb2 0x12a456384ad0e42 0xdcc1c9870d0dee))) (q (q (w 0x1dec3918cbb0032 0x441ce83a30742 0x14244a688708def 0x32ec37b849f0cae) (w 0xe741d1877b0e46 0x195e00883a1073e 0x205437bc1db05a9 0x174c36286b50de6)) (q (w 0x285c72a82ab0eb2 0xd343b48c510a62 0x1f9c26a84748fcf 0x441d0839d0e1a) (w 0x5043a38aef0e42 0x127c25185090252 0x6400883a1073e 0x1c823f3c6570e96)))) (q (q (q (w 0x13743a38aef097a 0x1d2c3f3878310e2 0x12f443847838cae 0xdcc3c187231a6a) (w 0x3c44c144bd8032 0x195c3a584bd0e42 0x1e0c3918d3510e2 0x1c8225ec01906e6)) (q (w 0x260c06c80f108f2 0x17a417a873110e2 0xe8c09484bd092a 0x184c00883a1073a) (w 0x195c3a587830e46 0x36da334c669097b 0x1c7418a8a0912fa 0x12a439080f11df2))) (q (q (w 0x128c28486690fa6 0xe841cf84bd094e 0x441fa83e907de 0x195c3a5801906e6) (w 0x3b7200cc7830e46 0x195e33884bd895a 0x1c8c32b84dd10e1 0x643a344dd8f06)) (q (w 0x169449e401989ba 0x23e414f86510e52 0xe7c28d85350e9a 0x1376392837d0022) (w 0x15e43b246578032 0x1ca42d28de88cd3 0xe7c1d18ccb0ca2 0xaac38e89050022))))) (q (q (q (q (w 0x146c3924651932a 0xdf432847658032 0x21c400c87250eca 0x3bc34240198cae) (w 0xa442e0465181be 0x11e232bc56f0ad6 0x15d432b47658952 0x1f9e28d8cb08f07)) (q (w 0x13542768c6908f5 0x19a60088668901b 0xe8c409c57b13fd 0x2aec032876e9037) (w 0x1c944128723101a 0x1ca41de83a31c76 0x1c3400287210cd2 0x30ac1ce83a1059e))) (q (q (w 0xfd41f483ef0032 0x2c22334c2c50022 0x874123870d96c6 0xc4474f8c6918f6) (w 0x1a3c23d476f858a 0x187c40685070a6e 0x1dec3c14507831e 0x1a3c28387228d1f)) (q (w 0x1dc1cf83a30ede 0x2d543a386690e3a 0xfa41f7839d0742 0x14da283c01107ea) (w 0x1d543a98723101a 0x38ec1ee87250e2e 0x1dc2838729077a 0xe841ce8b550e8e)))) (q (q (q (w 0xfa41f780191856 0x1c742f5801107ea 0x13946c345078cd2 0x6461584430cd3) (w 0x441fa83e907de 0x30d439187210e52 0xfa41fa80190a0e 0x23f2347c01107de)) (q (w 0x1a3c67184e51a2e 0xe8c16285e90c0e 0x1c8c39083a1073a 0xfd400c8507186a) (w 0x141e00883ef07d2 0x110c05086690e45 0xfa41f780191856 0x27fa334c01107ea))) (q (q (w 0xe8c33487290aea 0x6461580a1073a 0x441fa83e907de 0x1a3e12f8b588cd3) (w 0xe741d1861f1025 0x276a3aac01107d2 0x1c923b7c28f0af2 0x1dbc3948159187a)) (q (w 0x30ac28386690e42 0xfd41f483ef0032 0x1d5439183150022 0x1754240881c82b3) (w 0xfa41ce881a8903 0x120402e47558022 0x291c6a787470a12 0x38ec39286130ce2)))))) (q (q (q (q (q (w 0x1ca40ac820f0726 0x19a439087550ede 0xfbc00c8c2b0a0e 0x56600883f507d2) (w 0x1d1a1c9c4af1c6d 0x1ca41de83931d32 0xe8c30f89ff0aea 0x6461583a1073a)) (q (w 0x19a439081590e3a 0xfbc1f485070e96 0x353a1c9c01107ea 0x19c473485750a56) (w 0x13741c987230c26 0xe741d1850702b2 0x441fa83ef0032 0x6434d8c2a82b3))) (q (q (w 0x441fa83e907de 0x12220acc15910e2 0x134400b43938ba2 0xe8e29d83c90bd2) (w 0x12060a989e702a9 0x7bc7398d6117c9 0x1e742a644dd8a76 0x2c0a334c2df0a0f)) (q (w 0x2da423d85df08a2 0xa3c44182e305be 0x114c19c47298142 0x322439447559b5a) (w 0x18541268b090b76 0x19d23b7c8270c2e 0x1504394863f0b6e 0x82c2b9856f0a86)))) (q (q (q (w 0x14ec3b786eb10e2 0x1ca616f81eb03de 0x1dc35882ab187d 0x18644a2476f9bb2) (w 0x220c069854a8ef7 0x2e2c45688f701e2 0x15c1e6822b0532 0x22ac5c88203069a)) (q (w 0x52429d8855051e 0x34e186888f0262 0x1ac43c1c71707b5 0x152c6ec83a500ee) (w 0x223c29d80d31082 0x1dc57640d3876e 0x4c406985771082 0x3822069c3b7111e))) (q (q (w 0x1e76221846113da 0x1bfc5798bd50fbd 0x772406c2ab0722 0x1a1436186cd0b1e) (w 0x12c013812d0cf2 0x2a4c10c815502a6 0x1c9a2c7c2ab00ee 0x1c9a40dc1030226)) (q (w 0xba240ec139027a 0x2143934821822e 0x3dc4d1482780fe 0x219e48c89711a46) (w 0x23f631589c713b1 0x1764496490586a6 0xb6e34882db0ba6 0x1a464b888d71d05))))) (q (q (q (q (w 0x23c623e8d4d11e1 0x201474e85431aa1 0x201433984af063a 0x24b62a18604900b) (w 0x216444389491009 0x24f60f38858900b 0x251637f8a051c31 0x1f8c0ea89d90556)) (q (w 0x8624a3c33d108a 0x13a429b46d78dae 0xdcc4a2838e92fb 0x21144eb8725038a) (w 0xc4442289550556 0x1f8c49e894703aa 0x221c4568859100a 0x24f637e89d8900b))) (q (q (w 0x1404457834d0d21 0x75426a8ac50ffe 0x25843f1884500ee 0x15d434e494789aa) (w 0x754517823e9347 0x271e3f1884500ee 0x224c62780d9047d 0x21140ea8077138e)) (q (w 0x8fe4a388ad0fc6 0x2e24a3c03b1331 0x1d3a216c0c1085a 0x271e29b89998d22) (w 0x1ffc1a580f513b1 0x224c26a86730a02 0x251c23c844f1a36 0x251e25781150076)))) (q (q (q (w 0x1d6c2f38cab1661 0x2cfc41789af0c5e 0x251e2578845128e 0xd2c16e89711279) (w 0x211406c81110ffe 0x26c249ec1d5128e 0x1e6451e4947869a 0x8fc18b893c935f)) (q (w 0x15ec317423f915a 0x26c6456823f127b 0x1d924ebc51115c9 0xdc3b249db889e) (w 0x227201dc44f0076 0xb3c098828f1bc2 0x2e5c1eb47658fc6 0x1d4435a89b7029e))) (q (q (w 0x313c06c85350eb2 0x12a42278475074a 0x18f43928d430a12 0x1d9444984a90076) (w 0x27ba3b2c7e30a02 0x22b2112ca87044a 0x28b23b2c9b10eca 0x224c3f181310a2a)) (q (w 0x22b43b28673044a 0x71a112c9b1047e 0x3a5409488931af2 0x1bc4359891d1a26) (w 0x3a40ea834b05ba 0x26c411287ff0fc6 0x89644388ad100a 0x28cc112423f8be2))))))) (q (q (q (q (q (q (w 0x1bc606c81e7108a 0x48458b842f19f1 0x13f427b85011792 0xf2c681476588e6) (w 0x13fc27c87251792 0x22bc1ac87ff0212 0xf2e42c84730eca 0xb92239c34d10b1)) (q (w 0x1ccc55382730cea 0xfc59c815500de 0x229c41787250242 0xafc16085eb10ee) (w 0xdc1e58473115e 0x36442c82dd05b2 0x1ffa160c7e303aa 0xb7416081090696))) (q (q (w 0x1e4438286b50de6 0x1f8c3788859047e 0x36411281d5110e 0x4442af87fe8583) (w 0x221c06c82c11292 0x14c2160c22503aa 0x8fc3c7891d1c46 0x113c255847709aa)) (q (w 0x322216cc8870582 0x31e425184c5085e 0x10d424f43cb889e 0x10d425244738ad6) (w 0xedc1eb46f18862 0x221c22783a5094e 0x1d963c7823e8e4b 0x29ac11280930e49)))) (q (q (q (w 0x2f3211fc23f0f1e 0x2016399872580d2 0x12e034804b02a5 0x300c417c4d5132d) (w 0x221c11282c1047e 0xb0603b8584847f 0x1dc0a986b30ec9 0xb643f1823f0252)) (q (w 0x7a40a18bd685b3 0x8fe11f82d9108a 0xb6627f84f90019 0x1b3e6cf86cf0bb9) (w 0x24741ea8d790b09 0x95c3c943d58f1e 0x1654315476584ba 0x1a6c449435b86b6))) (q (q (w 0x896112823f1293 0x8fe3c886db1c31 0xf0c24249b18be2 0x2746371895113a2) (w 0x67e0cf832f034d 0x1a5a0adc53b02b5 0x374342432f895a 0x27b608887fe93cf)) (q (w 0x5ba516c4f908ed 0x11da517c317095e 0x1d3a523c4530216 0xb7210dc7590436) (w 0xa6a52dc25304a2 0x2fa45d68aa71caa 0x1c1435a88d7181e 0x142462c87590e9e))))) (q (q (q (q (w 0xa6e2728851108e 0x296253dc7590a6d 0x39541c74ac589ca 0x14dc3ac870517d2) (w 0x139446b8beb1736 0x2f54097868512c2 0x2b145d68bb917da 0x146c6ba4ac589ca)) (q (w 0x13b449f847695bf 0x2b2572c45d09aa 0x4ec3a54af1852a 0x12bc69e4b03827e) (w 0x13f423a4b31851e 0x27dc2938c891cde 0x12a442b86711a6a 0xedc71e4b49889e))) (q (q (w 0x20c43e782f90946 0x15ec5a4831706e6 0x2a1c4f7844f0952 0x245a5a4c8570ce2) (w 0xe042ce8c530a2a 0x13543b689f706e6 0x17248bc671100e 0x2d662848b558262)) (q (w 0x245c41a83811a6a 0x2cc44278d1d0f9e 0x19c44038b49109a 0x27dc510483590ae) (w 0x166c2ce83811a6a 0x3baa48bc671100e 0x102c2818ce11ade 0x34d44fb85271cde)))) (q (q (q (w 0x245e48b8c530ce2 0x353c15585091245 0x248e1f3840b19c2 0x20c4510c2ab199d) (w 0x149c5504b319866 0x248c59885050b4a 0x245c61983731062 0x135455f86710c26)) (q (w 0x240c0c78c53067a 0x215c41a86470bd6 0x14a42de8aa0922f 0x3bcc1b184fb1cde) (w 0x240c62989170fd6 0x184c32388070bd6 0x215c41a8abf0ce2 0x14dc65187529207))) (q (q (w 0x201c17284d5122f 0x342c63a42e58ce2 0x36c428283f1098e 0xa4c126833305ca) (w 0x2e9c69a8aa10b4a 0x201c2c8859b0b3a 0x20d455f86710c26 0x1bb2172c90310ae)) (q (w 0x38ec427828f0aea 0x11fc55f82e510b2 0x38ec42c433390ae 0x107414744c785ca) (w 0xccc42b84c7109e 0xb941be88588667 0xb9442c85a715be 0x1bb652c8ad4898f)))))) (q (q (q (q (q (w 0x20d62638b65109d 0x125c0e58b271851 0x3adc1b98ade9207 0x208c2b885e50b4a) (w 0x17f442c82031206 0x131c42782e50af2 0x308441a8333109a 0x29e2263c4c7109e)) (q (w 0x1dc0a48a4b09ce 0x15c63f584c71062 0x127c09483b715d9 0x15e622784a9038e) (w 0x14246328b9713d1 0x12a422780770af2 0xccc42684c71062 0x20d600381209047))) (q (q (w 0x15c62b888231095 0x1f3c58181151371 0x208e199884d0ae2 0x21641be8a8d1515) (w 0xf3c263883105ca 0x313c68681050e96 0x208c2518d2f0eda 0xb9442c844f0a36)) (q (w 0x215c2b887cf095a 0x35aa2b8c333109a 0x2a34510476d951a 0xb9442c84c71062) (w 0x1fac2b8884b09ce 0x248e68b8cce9047 0x139c41189b98556 0x20c43f585711096)))) (q (q (q (w 0x26e44184571898e 0x12c2404823898e 0x34640aa8a9308be 0xaac42387cf00ee) (w 0x1dfc36d86b51062 0x3abc025c777136e 0x63c199884d1ad6 0x345c26388310ae2)) (q (w 0x36cc3b943339046 0x20c417288590eda 0xb96199884f098e 0xcce0a281430e95) (w 0x213a240c4f31209 0x103435f44c79a7a 0x15c60f485490a96 0x18243a688f90081))) (q (q (w 0xf3c681404185ca 0x1db627288a48d7f 0x212a411c4e5142d 0x14243ac857917b2) (w 0x1dc5ea8c650d6a 0xf6429b457985ca 0x22966c3884e87b3 0x32c25084cd0bd1)) (q (w 0x33c2f440cb8192 0x11dc23c84c90796 0x32e29d844f0196 0x2a5a067c6590a6d) (w 0x2406542cd859a 0x357451988308197 0x36408a80370f9e 0x1afc3a583b308f2))))) (q (q (q (q (w 0x32e22788070196 0x4841e78b030945 0x28cc3e741218e96 0xdc4188121020a) (w 0x10442a3854d0aee 0x34dc23a80d909fe 0x113c0658e6f1912 0x31943e740cb8a76)) (q (w 0x35f458143cb9062 0x11cc28485770796 0x34bc1e48129093e 0x32e29d844f0196) (w 0x29ac54c83d507bd 0xf2e03b85ed0f1e 0x12ac3e7844f1062 0x186437540cb8196))) (q (q (w 0xb340f1854b1912 0x2162166c5770a76 0xcb416643d58fce 0xf542bb853b089e) (w 0x369c623874b100e 0x32e06585770a76 0xf4a166cba70941 0x2bc2196cc8b1ac6)) (q (w 0x1a439944398872 0x161435fc06f0cb3 0x26e61f8843a920b 0x127a52cc3bb1c4d) (w 0x20c2545c4a9089e 0xfac4dc4ad58af6 0x2bc628d8dee9373 0xbfe2f382ff094d)))) (q (q (q (w 0x175424f83b70aa9 0x9c232449f8882 0x2b6a232c1dd0752 0x11c1e34adb874e) (w 0x14ba1e3c3d707be 0x111452c4b038a2e 0x118c234855b088e 0x266c3c389191052)) (q (w 0x369a2adc5f30f0a 0x128a414c53b0aee 0x50c1834a59879e 0x14244f44b318596) (w 0x2d2625184a1076e 0x11d25b2c50f12a1 0x1e3c48e8c891c9e 0x128429385091a5e))) (q (q (w 0x17b40a0844f0956 0x24f441843d587aa 0x5ec0bc87711ad6 0x235c3bc819506b6) (w 0x1d643a787530d7a 0x4841a9884f0a66 0x45449f8111020a 0xb341fc8d3701b2)) (q (w 0x142422e884710b2 0x12ac5728141038e 0xf5442a82e5089e 0x187c3398d1c8243) (w 0x215417281210c8e 0x15e456a412187aa 0x4a409087cf13de 0x182448942cd838e)))))))) (q (q (q (q (q (q (q (w 0xb3428484c705ca 0x191c172861f0ce6 0xf5608d895a859b 0x350c0e380c9073d) (w 0x32c42a44c79516 0x24f63f388548af3 0x3c41a42cd859a 0xb34254893c906b)) (q (w 0x196632c8aac859b 0x300a49ec6191a9d 0xf543a5895b8766 0x2b9635f8bf295ab) (w 0xc225b4c2b9082d 0x12a44e04b918cbe 0x216422784d5174e 0xde471049c1859a))) (q (q (w 0x2e5e607838f0722 0x270628489c115c5 0xe02571c6131d1d 0x218419e86430b42) (w 0x184c26a880706e6 0x2e76172885510ae 0x146425d8bb312cd 0x1644322833d10c2)) (q (w 0x2e7433785a50b8a 0x32c42c2806f00d2 0x13542278851108e 0x216430983f91382) (w 0x1de43c886b5059a 0x1f3c42b85f50f1a 0x2e7617288550242 0x322460180d912cd)))) (q (q (q (w 0x16942e2862310c2 0x1ad41f583e70cda 0x32c43c687790f22 0xb3442c85f51382) (w 0x2e7409087cf09aa 0x188c1508a509793 0x21841c78e8b1c8e 0x1de46588bc906e6)) (q (w 0x17d43c8878d0e0a 0x2144423867709b2 0x21545ce861f07f2 0x34342638c4e94a3) (w 0x2944263c44f0952 0x294640384d51382 0x2b525cec95b0031 0x60e26a89c10306))) (q (q (w 0x16c05e8199017d 0x37340c18145094e 0x1cc03b87b71062 0x26e40c2858500ca) (w 0x1f3c2f6844f09a6 0x270426388550242 0x355205fc80709aa 0x60e4e0844f028a)) (q (w 0x260c07f80c31739 0x63c22e88470252 0x17b42c2806900de 0x39bc0c183d5089e) (w 0x131c42a8a51017e 0x1f3c40384d51382 0x187c33b40c38242 0x10c46fa86670dba))))) (q (q (q (q (w 0x12ec06184a7076e 0x117442888471962 0x63c1668859089e 0x21542f6878f14d6) (w 0x201c26a89c1098e 0x294405f8e6f0832 0x303c4678b96817f 0x106427484d914c6)) (q (w 0x18643098e6f10ae 0x1c1446b80bf0c0e 0x211c2f687910f0e 0x2154166885910a2) (w 0x201c26a89c1098e 0x4ac4c140bf94a2 0x1bc5568bb3120a 0x14642fa858500d2))) (q (q (w 0x13b426d84eb1962 0x21542278851108e 0x201c26a89c1098e 0x4843e780bf0fd6) (w 0x3644f089da817f 0x1d4435a89b7029e 0x4843e785370eb2 0x71c1db8129017e)) (q (w 0x2902061c8551516 0x1d6437980f713aa 0x11da07fc74f1232 0xa4c2e0418397ce) (w 0x40c0f58a1e830b 0x3ea0ccc30f0ff2 0xed21eac53b0aee 0x1c82269c035081e)))) (q (q (q (w 0x1fe6064802d00a6 0x241609e81390e41 0xa1e1958261050d 0x35ac10b85a51bd9) (w 0x99c20b49b98556 0x12142ea835c84cf 0x27064cd88d30916 0x2756095812f1b95)) (q (w 0x1a0a4f0c12b1af5 0x15b2528c37906ea 0xba417b8381030a 0x1a22531c2c5099e) (w 0x2a2e16282e905f6 0x2cac56ac2930615 0xcac5314b9d8412 0x14ec2b7830b0862))) (q (q (w 0x177c1208015058a 0x344066845708a6 0xcac17b82e894c7 0xb7c26f42f7858a) (w 0x14ec26788bd06c2 0x115c22985df0482 0x298c2b640d181a2 0x14ec06680d105ee)) (q (w 0x17a452e8ed681a3 0x5429d82c501a2 0x137a17bc241048e 0x2a2c06488bd05c6) (w 0x185c198833505ee 0x90406885e90672 0x2102068c2c50a76 0xbde44187fb0902)))))) (q (q (q (q (q (w 0x9b4176810b1031 0x82412681eb0a92 0x34400a82c50a76 0x17a433181848673) (w 0xb1406480cd0616 0xce42b6856f0862 0x9b417640cd8a76 0x6ba240c1eb0a92)) (q (w 0x12041268b9d0286 0x15bc2b68431019a 0x3c00a80d10672 0x299a00ac2c50a76) (w 0xfba066c1ef1032 0x2c142b786570416 0x54162853b019a 0x1fcc3e48ad6819b))) (q (q (w 0x34641c87d710f6 0x17c1e68b9d0b81 0xb14105856f0ada 0x28439343398a76) (w 0xce600a83390e42 0x20645ce8a0305d9 0x14ec19c81ef1622 0x44066830f058a)) (q (w 0x168c1b0824c819b 0x20641d8848105da 0xe7c0f7854b0a92 0x15ac59581cf0416) (w 0x54162853b0ada 0x3545018eb8839f 0x209430985b90702 0xb1429d8cb9019a)))) (q (q (q (w 0x7bc1da40cd839e 0xfac2d189ff0a92 0x14ec52e85e908b6 0x3560668015058a) (w 0x14ec0f588190901 0x2c9c2b74339858a 0x133e0e7853b0416 0x133c1cf83ef0cad)) (q (w 0xce406a80150a76 0x15241d885a281ab 0x14ec06a81ef0a96 0x15ba066c339019a) (w 0x8242dd8b9d1c7e 0x73c162853b019a 0x1a341ce40cd8022 0xe7c0f780d58a96))) (q (q (w 0x14ec2b6856b0416 0x73e0668011002a 0x3541f7c1ef02b1 0x1204237854a81ab) (w 0x198c1c085e903d6 0x17c5ce830b164e 0x14ec06a820b0ade 0x3340088015058a)) (q (w 0x5406a40cd839e 0x1dc60a40d58a76 0x35600880d4839f 0x168a237c3cf1151) (w 0xec4176854906c2 0x14ec1ce8039181a 0x152c0f780188903 0x82419c824d0902))))) (q (q (q (q (w 0x54162856f10ea 0x14ec066846f01aa 0x17a431985a28903 0xec4176800d08aa) (w 0x7bc2a585491032 0x541628339073e 0xf2429d846f01aa 0x351200ac0cd0902)) (q (w 0x5400581cd07e6 0x14ec066846f01aa 0x166c1c0861c8017 0x561f583350b3e) (w 0x28fa066c2e301ad 0xec473640d588aa 0xf5a0e6c1ef001a 0xce62fa878f14d6))) (q (q (w 0x1dc1ed8b350e35 0x22b43ef88410556 0x27921f9c3a50672 0x1f7c42082ab128a) (w 0xaac70c4481915a 0x62c2818644899f 0x153416f82e30d12 0x20942cd833507e6)) (q (w 0x5c187830b0bd2 0x64598814308ae 0xb1429d80d5039a 0x15941db85770aea) (w 0xfce1e483cf0016 0x1c60388bf507ed 0x252a26fc7c91295 0x137e26f87cd1342)))) (q (q (q (w 0x1b6c10c81d500e1 0xf7438d87050d6a 0x1f7c4208937055a 0xf2038c2c509be) (w 0x542f4403d8232 0x640a184570616 0x7542a681c3007a 0x1e441d286db0432)) (q (w 0x1f2415585f5039e 0x1c43e087b50f62 0x15d4162853b011e 0x15941e783b70aee) (w 0x2432038c00b0022 0x60430e838103d6 0x41c344830b0bd2 0xb1429d814308ae))) (q (q (w 0x38f4420408f8022 0x6061b988610fbe 0x239c05980b7052d 0xcf455784110302) (w 0x46401e82ed0a9a 0x23c1cf81ef0762 0xb1429d80710132 0xedc00885770aea)) (q (w 0xf3c00585650ac2 0xbdc455403d87d6 0x1e1c50987e080e3 0x23e2c885f51306) (w 0x53c3f083531d49 0x1e4435a80d9011e 0x164417680710bea 0xec4303854d0cd2))))))) (q (q (q (q (q (q (w 0x126c1cf85e903de 0xc0c18581290286 0x15dc2ba82c50a76 0xf3c00585650022) (w 0x2ff2047c3f3007a 0x3640168eef17b6 0x1e3c53587910db6 0x2ce2fa878d0ef2)) (q (w 0x6f40598b1505d9 0x1c42f484570742 0x70c2cf8407002a 0xb1429d85910a82) (w 0x2c00885770aea 0x23c1f9803d079e 0x7bc1d8854c802b 0x1fec1a985f88167))) (q (q (w 0x265445587df1082 0x36417082710532 0xe041b9818b01ae 0x15342698b310022) (w 0xcd430e838103d6 0x2cc00c84570bd2 0x15d4162853b002a 0x2c2b280110aee)) (q (w 0xfcc01e83eb079e 0x35842a64015811e 0x299c5cc8039007b 0x14ec5988b0503de) (w 0x2c2b28011058a 0x3b6c15585f8811f 0x1282059c7df1082 0x276205bc2f9096e)))) (q (q (q (w 0x210403b80d78dbe 0x54a0c0c3390fbe 0x4a40c041c39342 0x133419e80b70616) (w 0xe9401c85e905da 0x7bc006854d08aa 0x15dc2ba82c50a76 0xf240058565076e)) (q (w 0x2de1f98015011e 0x115c1d180cd0a99 0x14ec05b8019076a 0x5404783cf058a) (w 0x13cc312408f87e6 0x33642187e9016f 0x17d43c78a6b1531 0x1f8405b8ea48303))) (q (q (w 0x235c0668181016f 0x1c430385f50f0e 0xb1422b81070bd2 0x33451980b6839f) (w 0x17d4303878711ae 0x46422a80710bd2 0x3640e7839f001a 0x16442a08d6105da)) (q (w 0xb1429d8015011e 0xedc00885770aea 0xfcc1e483cf0016 0x23e5988018802b) (w 0x220a05bc6a5061e 0x5441b87d50302 0x15dc2ba83cf016e 0x560058565076e))))) (q (q (q (q (w 0x2de1db81810fa9 0x1a941878905060d 0xb1441b8883016e 0x2c2b285770aea) (w 0xc3c5748b04816f 0x272a066c2c50d4a 0x2843f987d701d6 0xe0419e861d12f6)) (q (w 0x44162821d05d2 0x141a0e7c33506e6 0x7bc08c8b990072 0x17a40e780c9073e) (w 0x6bc09483f1192e 0x14ec1818b23060e 0x442b280cd058a 0x1f5a0e7c0150016))) (q (q (w 0xab634d88391466 0xab444780a100e1 0xe42a6859100e3 0xbde0f780d90232) (w 0x1a6c1568c7d0fad 0x17c0a343358166 0xb7c1b4803c828f 0x20e411f87d6807b)) (q (w 0x210211fc69b0bea 0x15d444787df0ede 0xaac11f43398aee 0x15dc19c869b1072) (w 0xbb401e866887e7 0x3241da83f303aa 0x325c2f481470012 0x17c0d783e707e2)))) (q (q (q (w 0x159406682c50a76 0x73c00a800b0022 0xf41764147816e 0x364038403d820e) (w 0xf419a833d05da 0xf9c1da854d0b22 0xf6004800f035e 0xcf417682f70245)) (q (w 0x34c3ef4071866a 0x1594066857501a7 0x364156800b0022 0x33400a80b7039e) (w 0x2c00885770aca 0xab660e88928247 0xe04069869b1072 0x1c409182ed06ca))) (q (q (w 0x15dc2ba853b007a 0x73c00a8011019a 0x15940a3830b016e 0xfca01ec2c50016) (w 0x33401e807183aa 0x5400580110aca 0x22b403b8d20802b 0xe0434d87df1082)) (q (w 0x1e4c069403d847a 0xc0c00880cd0aea 0x2de162800b0aca 0x6bc21982970532) (w 0xc0c18582df00be 0x15dc2ba82c5007a 0x15940668561076e 0xf619e800b0022)))))) (q (q (q (q (q (w 0x934161826b0179 0x2343758331016e 0x10cc21384dd073e 0xb7c02f81af07ce) (w 0x14ec181830b05c2 0x546cc833d058a 0x280c2bb8565019a 0x2de0058011007a)) (q (w 0x1dc1c48d6907b5 0x48e70687df1082 0x210442188490fd1 0x15341d281230556) (w 0xcac12681eb04da 0x2abc50180b706e6 0x15d429d833d007a 0x159406683b70aee))) (q (q (w 0x210201ec00b0022 0x15dc2ba82ab0d36 0x12d43ad40b78016 0x27d4220812385da) (w 0xb14094805f0912 0x1e1446983b70aea 0x5401e80cd0bea 0x2e0400580110aca)) (q (w 0xb142fa87910e0a 0x2de05b800b0aca 0x3340a3c1d50671 0x73e00580110aca) (w 0x2a3a14bcb1f02a9 0xf405b81cf01a6 0x442b280cd0aea 0x604447403d8016)))) (q (q (q (w 0x15d401e88390fae 0x159406683b70aee 0x3201ec00b0022 0x256c73984c90822) (w 0x11ec27f818a816f 0xe8c26880cd875a 0xe7c0a18dad0eaa 0x113c4fa85e9016e)) (q (w 0x5401e83cf0792 0x5600882c50a76 0xf6268844f0199 0xdac2ce85010c89) (w 0x14a4584861d0316 0x134401e8017086a 0x50c6d68755094e 0x17a400a800b0aea))) (q (q (w 0xf629d82c5089e 0xbb431884111ac1 0x2de4ad81ef1ce6 0xc2c21a86610309) (w 0x51410584a70ae6 0x2de08f80b6819b 0x2dc00c810b0079 0x14ec22785e9019a)) (q (w 0xbb201ec015058a 0x2b5205bc1eb06ce 0xb141268b090412 0x62a066c0150022) (w 0x3340f582ed06ca 0xb146d6875509a2 0x34e29d86eb0216 0x37620c0c6b50385))))) (q (q (q (q (w 0x223c42089d915ea 0x6060c087910bea 0x1ec42f989911479 0x6060c087df0f9a) (w 0x62e198870d0499 0x441628955043a 0x14ec375810b002a 0x1f8c1558dc28387)) (q (w 0x5a0e7c7df0f9a 0x211217bc61515fa 0xcae41c8843170e 0xbdc63b84b5148d) (w 0x441268a890b76 0x4e400a82fb0ae6 0x2c2ba803d01a6 0xb7c29d86eb0662))) (q (q (w 0x6f405c42f78386 0xbdc1b2826104d6 0x15cc21c8009011a 0x5429d81c305f6) (w 0x4a409c8181001e 0x15d42bb803d01a6 0x15d416281230016 0x34c09c8453007a)) (q (w 0x48a046c10b0016 0x15d4162808d067a 0x34c09c8453007a 0x2a22046c10b0016) (w 0xfc42e040d38c36 0x18642b341818c3a 0xe7410585730302 0xd9413686691ce6)))) (q (q (q (w 0x8f412081eb05da 0x5400882c50a76 0x1dc19541c3811a 0x73c35a88f902a6) (w 0x17d419e87910f0a 0x4a423d854305da 0xf42bb80cd18ee 0x15d429d82c50bd2)) (q (w 0xcc409141cf8016 0x442ba80d3039e 0x17a401e80150016 0xbb2069c53b058a) (w 0x82c584833107de 0x2c0e180d30ac6 0xb142f4808d002a 0x11ea069c30f0a76))) (q (q (w 0x16ec6448c2b09fa 0x2dc34d8b09049a 0x4406986150c2e 0xb142f4803d002a) (w 0x16ec3e940d38a76 0x1ca4584824d15fa 0x14ec30a8617016e 0xc3c00a8011058a)) (q (w 0x2c2ba803d111e 0x16e45c588ac8247 0x540088b09049a 0x2104155803d111e) (w 0x2c2ba88ab0aee 0x51e0a382ec839f 0x48c0e181cf0662 0xf4005830f01a6))))))))) (q (q (q (q (q (q (q (q (w 0x34e29d82c50bd2 0x34c10e818b05d1 0x44162853b0bd2 0x12d423e40d3802a) (w 0x48e1b88d6109fe 0x48c0e68afd1c09 0x322400882df0a9a 0x13f4321412388a2)) (q (w 0x224435387e08317 0x62c0e1c37d1a12 0x8941d080130672 0xbb40ea81ef0a82) (w 0x2d8c2dd830f0246 0x2c2412685a50b72 0x442ba82c50a76 0xf422e80150016))) (q (q (w 0x34c22885df011a 0x1b8c0738afa8247 0x20f441c87e91cbe 0xde412883910556) (w 0x1ad438288610722 0x17d43c288d30f22 0x39c4ec87cc81cf 0x1c642fa87910e0a)) (q (w 0x754176833d06be 0x16946b540e78646 0x84c0f981cf8ae6 0x1e443c686db0ef2) (w 0x9b63e685f30556 0x1b6c267869b1071 0x39c13685f50f22 0x2c2bb82c50a76)))) (q (q (q (w 0x34c220803d002a 0xcf440640e78246 0xce409881d505da 0x39c44787df1082) (w 0x2c2bb8575058a 0x37cc41c40e7807a 0xb7e0f58dba84db 0xe04185813d01cd)) (q (w 0xb1410585730b82 0x91c1f380150022 0x14ec1d682df0246 0xe8435280e685ef) (w 0x23400880d305ee 0x34e29d83ad05be 0xe0418182e10675 0xb1412385c10c36))) (q (q (w 0x1f8a073c20b0022 0x1f7a0e1c9830386 0x11040e1888f0b12 0xb8c57e861d0bd2) (w 0x334126812916c6 0x15cc2d280e71512 0x45c08e83e90416 0xb1406980d9023e)) (q (w 0x5400580110aea 0xfac1f3808d007a 0x34e29d83ad05be 0x612073c3810309) (w 0x163a0e1c0130ef6 0x1ad4449884510ee 0xb862fa87910db6 0x396436581fb04d9))))) (q (q (q (q (w 0x20e442f829d00ee 0x19342c3860f0d36 0x23e43bc82e114da 0x1e443c2878d0db6) (w 0x36414b41fb8bea 0x1ca450182f905da 0x4400a82c514ee 0xaac03b803d111e)) (q (w 0x2c2ba85771082 0x18244c0864c84db 0x22b4155826d1156 0x10642db81fb1082) (w 0x15441b982930386 0x34c2bb82c5059e 0x82c2b985a5007e 0x15d401e80150a76))) (q (q (w 0x14944d341c38016 0x210445682ab06fa 0xdf40fd426d911e 0xb3c2e0841905c2) (w 0x48a0fdc5a504da 0x7ec11e8247192a 0xfc2bb855104da 0x5429d85730b4a)) (q (w 0x4a40058575007a 0xb1410581c30616 0x16dc3bd80128387 0x91e34d87d683f7) (w 0x2c2ba81c30fbe 0x82c2b981fb007a 0x14ec16280d3002a 0x70e09e8b5c807b)))) (q (q (q (w 0xf6162803d061e 0xbb42ce83610245 0x47c0f78e7309ba 0x14ec069803d02b2) (w 0x2c5a01ec08d058a 0xa4c557408d896e 0x1fcc17685730616 0x2a4c53481d503e6)) (q (w 0x23444887d7047e 0x1c14155869b058a 0x34e2f687910db6 0x50c091cbd50fad) (w 0x1ad434d80d30252 0x2d7a069c5ed0f22 0x34c18781390332 0x442bb85750a76))) (q (q (w 0x34e01e80150016 0x1a9418781c302b1 0x51409141c3858a 0xcf44ec41238252) (w 0x48c0ac81ef05da 0x1ad4382869b058a 0x34c0e185ed0f22 0x1f1c27981d28247)) (q (w 0x8245498aaf0fc2 0xe241b9830b03e6 0xb1429d82ed067a 0x74e46b82ab0022) (w 0xfb42b980e70615 0x84c0ac806503e6 0x7540f781eb0432 0x5400882c50a76)))))) (q (q (q (q (q (w 0xd7c1b280cc81cf 0x48c07381d28433 0x1c1436d80d30386 0xaac2f687910f0e) (w 0x39e10c82ec81a7 0x2340cc830f16bd 0x5400585750286 0x21745af4123807a)) (q (w 0x7420e9c2c5043a 0xe0430d830b0ac6 0x442ba82c5019a 0x13cc6cd423f8016) (w 0xcf410c87e9050a 0xc2a136c00b0aee 0x82c4228573170a 0x7bc0f58159047e))) (q (q (w 0xb1429d826d05da 0x48c0e18843002a 0x2c34d85771072 0xe44497838a84db) (w 0x54c5dc833d0d7e 0x5140ac81ef05da 0x70c3e6826d0252 0x1ad448c88f90246)) (q (w 0x1e443c387850e0a 0x34c41988390bda 0x15dc162869b046e 0x1dc5f940d38016) (w 0x20dc0e1826d8faa 0x4a40058577007a 0xa7409c826c853b 0x2c2bb88370252)))) (q (q (q (w 0x754073426d807a 0x1b6c5348e190fe2 0x1f542f687910e0a 0xaac13681d3061e) (w 0xb140698837110a 0x2c2bb803d0022 0x39e51987d481a7 0x9b627983531b35)) (q (w 0x9b4752820b039d 0x246406c8a330fc2 0x17d43c687790f0e 0x70a073c0d901ce) (w 0x110456941cf8206 0x198c73a85e905be 0x21142ff823f0b6e 0xc2c2d283731a12))) (q (q (w 0x1fa4674820b0ae6 0x20e43c3891904da 0x20dc421869b0bda 0x54162853b01ce) (w 0x3640058577007a 0x1f32073c0d3039e 0x3a9211fc1291306 0x1f5c3f0814504da)) (q (w 0x17d43c3891917e2 0x1f52136c0d90d36 0x4a411f826d184e 0x34c06c81cf01ce) (w 0x34e01e800b0aee 0x39e083811902b1 0x70c0cc81cf16bd 0x6620e7c30f0333))))) (q (q (q (q (w 0x15d4352830f101e 0x30bc19a41998016 0x8640a3423f9106 0xf41628123047e) (w 0x34c2bb81991156 0x1202091c00b0aea 0x564105830b0702 0xb140ea81ef03d6)) (q (w 0x15d42bb81990022 0x86405941478016 0x48c0a382ed067a 0x66401e8883058a) (w 0x2c2ba80d30aee 0x86636f89e48247 0x2cc55785b9115a 0xbb417d833d0ae6))) (q (q (w 0x44162853b143e 0xf444182ab002a 0x21040cc87df00ee 0x2c2ba80d30aee) (w 0x1b5a059c1230252 0x48c09480b303aa 0x6643ef80770556 0x15d406985771082)) (q (w 0x1de44dc40b38016 0x4a40a886b10cf6 0x36442080770a76 0x5541628b1e8247) (w 0x1dc05980d90246 0x34c42081990fbe 0x5400585770aea 0x34e03b82968167)))) (q (q (q (w 0x15dc42082c501b2 0x2c2ba81990fbe 0x17a422b81468247 0x3341b0861705da) (w 0xb1429d8123016e 0xf444180a1111e 0x33600585750166 0x16dc33d8f090ae5)) (q (w 0x8640a988ad0d62 0x50c0a28159039a 0x1dc06a80cd0252 0x28415587df111e) (w 0x14ec44188410332 0x2c2bb8575058a 0x336059803d002a 0x48e10482fb1d75))) (q (q (w 0x15342ce893b0499 0x39c01c82f90312 0x16ec50182ed05ce 0x7bc0e681230ae6) (w 0x14ec06a814502b2 0x2cc00a8011058a 0x1f5405087d68073 0x38641b48bbe8247)) (q (w 0x28407587f30556 0x376443d40eb81b2 0xb145f880eb028f 0x17d43c886db0d6a) (w 0x28441c41898246 0x6260c48199906e 0x2c2bb81c30072 0xe606680b3007a))))))) (q (q (q (q (q (q (w 0xe40a181390311 0x2cc01e800b0aee 0x3ac0694039819a 0x1ad41628123028e) (w 0x6642fa87910db6 0x3ae01c81ce81a7 0xe4075808d01a5 0x15dc00a803d019a)) (q (w 0x236059800b0aea 0x82c2b981850615 0x34c06a81cd02b2 0xf4066803901d6) (w 0x2cc0058577002a 0x51e046853b058a 0x14140f780e705d9 0x82c5018ea302b2))) (q (q (w 0x2e8c37885730412 0x51c1f38675096e 0x3ac06980d50022 0x5401e80cd0072) (w 0x2cc00585750aee 0x51e046853b058a 0x82c2b986650615 0x35429481cd02b2)) (q (w 0x33401c80eb01a6 0x2c2bb8015007a 0x23429d82c50166 0x12dc252408d828e) (w 0xe407580d3011a 0x5401e80b3019a 0x2e00585750aee 0x18fc2058e9b0c75)))) (q (q (q (w 0x184c332865d15c6 0x3a6c0c540158b36 0x15cc1e7845b15fa 0xc2c1c083d5002a) (w 0x82c005853b104a 0x12c201cc59b0c26 0x15d4258403d8316 0x166c29d854915fa)) (q (w 0x184c15d803c811b 0x3a6c1328b4a8167 0x14ec1e7808d0166 0x129a046c59b0016) (w 0x184c31f803d0cb6 0x153412280aa807b 0xf474d826115fa 0xc840b3816900c6))) (q (q (w 0x2a242dc80150612 0x2346d08b0f0ae6 0x14ec01c85e70592 0x4c2cd820b0016) (w 0x51458784b4802b 0x5402f803d827a 0x82c01e40158416 0x19941908308807b)) (q (w 0x2c3c25a844f094e 0x2c29d820b0ae6 0x251c455408d9b42 0x1e5416a40ab90aa) (w 0x20c45c789d88167 0x1c1437980b310ae 0x2ac066c5f50f22 0xc2415e80d386e6))))) (q (q (q (q (w 0x3ae105816716ba 0x51e2f486630615 0x2102066c2bd0199 0x13fc0a380cd1442) (w 0x169400984d508d6 0x1fea066c20b0ae6 0x20c20b4c8551d12 0x1de405981859ad6)) (q (w 0x17d43c8878d0de6 0x19ac1b981690167 0x5a633b82bd0bc2 0x6261c589c91845) (w 0x174c0c48d6b12d9 0x1e3438287790166 0x65a059c5f50f22 0x22ac3fd888f0f2a))) (q (q (w 0xc2c1b980b310aa 0x2d40d18169060e 0x1ec031818d19f6 0x12ac06684170572) (w 0xcc0f88241011a 0x32242a681d51d36 0x2c3c6d080130016 0x82c29d85730b4a)) (q (w 0x5640088015007a 0x1c043bc8d6a807b 0xaac1a6808d8722 0x368442085730b4a) (w 0x2c3c42a88ab0a76 0x1512059c00b0416 0x18ac07282d11ad6 0x1e443798d9b0d22)))) (q (q (q (w 0x1de43c388d71232 0x13941a685f50f1a 0x210a05ac719007e 0x2d40c240cd9ad6) (w 0x17d43c68779019a 0x368429d85730b4a 0x2d600581590416 0x20dc4428d971095)) (q (w 0x2c01e80b3016a 0x5646d08011002a 0xc0c09e8320807b 0x9341c082c90616) (w 0x15cc2dc803d0b3e 0x2c29d8da1161e 0x440ac80130416 0x2ce6448546807b))) (q (q (w 0x78c05acbf70499 0x3362bb8d5d0372 0x1f543e481311235 0x27743db4169906e) (w 0x292c22189770f9e 0x25e43f4416982d2 0x33820c2c8371086 0x32240c4c15b1a4e)) (q (w 0x2c25a84b30496 0x56401e805f079e 0x33ec069866c8317 0x17d445540d38cee) (w 0x1bf437f8691131e 0x1faa0cbc7950716 0xdcc0cb88571392 0x33ec069866d0ba6)))))) (q (q (q (q (q (w 0x19dc15c841709aa 0x2e625780eb0172 0x2e427f86af16d1 0x97c2cf85470ac2) (w 0x14ec0ea803303e2 0x4400a80130016 0x16c02f8057079e 0x62c6448159007a)) (q (w 0xe0455881d08173 0x15342a5859f0ac2 0x14ec64484af0172 0x4400a80130416) (w 0x62c0ac803d00be 0x15d44708b22802b 0x2e602f820b062e 0x215445589790ff5))) (q (q (w 0x3aac44840d39106 0x1e44382869b1072 0x5425840eb8bea 0xf40c580b9079e) (w 0x78c46a401582b2 0x540cbc5770c9e 0x4401e805f0316 0x2f7442a401582b2)) (q (w 0xdcc07580aa807b 0xf415e85e10cd6 0x210415588fa8157 0x2ac185837301d6) (w 0xf40ac805f19f6 0x82c2b685a50cee 0x2c0ea83cf0172 0x14ec008805f032e)))) (q (q (q (w 0x190a055c1590026 0x2ac3098e690816 0x65c005853b1d36 0x4c2cf805f0022) (w 0x4c2cf854902b2 0x6e405a853b02b2 0x56402f820b0022 0xe045588e068157)) (q (w 0x82c02f8011079e 0x2d6055856102b2 0x68e44180a1111d 0x2ac433783cf0a55) (w 0x15840ac805f0416 0x24413841c38156 0x5c409381bb0336 0x56402f805702e6))) (q (q (w 0xd3428a88228123 0x181c44188ab111e 0xbc441285e901d6 0x103c22d803d0122) (w 0x2c29d8543075a 0x2e40088197079e 0xdcc2cf815900be 0xaac48f817c8123)) (q (w 0x3ac42088ab111e 0xf3c0058039007a 0x17c05c8011032e 0x2f40df403982b2) (w 0x73623a8111080a 0x6ec0ce82b904cd 0x5c401981cd024e 0xbc42a6868f02e6))))) (q (q (q (q (w 0xdcc04880390bce 0x2ac05a859f0386 0x44005853b032e 0x17c02b80150026) (w 0x153201cc15900b6 0xe042cf854700e2 0x82c008853b0612 0xc82038c05f079e)) (q (w 0x1c600580710312 0x63446e816901a1 0x75474d80bd074a 0x3b4c51882bd0123) (w 0x324432a8a4f0a92 0x14ec1908d3d0aea 0x100c005812508b6 0x242055c40f081a))) (q (q (w 0x49429d85491da6 0x246207840d0806 0x239c33b828f01a1 0x178429581c10cce) (w 0x237407580d2816b 0x2d405e8d990c86 0x63401e80910ac2 0x178416483730706)) (q (w 0x2c8c1848b3f057a 0x1034205840f0156 0x82c03883a50806 0xf3c1db80150026) (w 0x56402d805f00ae 0x16e01c800b024a 0x320423a84ff1069 0x167c67040718bce)))) (q (q (q (w 0xc2c58283810642 0x2c02d8c8900e2 0x54009820b0022 0x5601c815900be) (w 0xcda01ccc890199 0x14ec0668147081a 0xe422d8c6b0aee 0x441e7805f002a)) (q (w 0x560ac80130416 0x11e423a84f91069 0x35240ad403988a2 0x15d429d8c890166) (w 0x10542078ce080b7 0x2de438a83dc80e3 0x2f0405e40918f92 0x2462d287cd0122))) (q (q (w 0x23e43c887051d99 0xd343048c930f0a 0x25ba055c78711ae 0x42c72b40b38592) (w 0x2eb472a8994816b 0x2652066c84710a2 0x96c06640d186e6 0x1b6c3bc8e190b9a)) (q (w 0x17d43c8878d0d6a 0x3ac2066c7cf0556 0x1712069cbc50542 0x1182075c3e10ed6) (w 0x3ac4a883a71c92 0xa9c15088311d92 0x18243078b890556 0x211c42885d10c22)))))))) (q (q (q (q (q (w 0x1e343bc87871232 0x3ae166884b0be6 0x2d2092c1411039 0x6ec56640b5822e) (w 0x5a621b872a824f 0x23620c4c5031e09 0x16043b5418d8ce2 0x6761e48472832f)) (q (w 0x74a0e0c3b913ad 0x263429041c39ce2 0x2ec14480ac839b 0x3afc37140ad8182) (w 0x3c442b40bb8dc2 0x2a0434840c18fc2 0x235c1d2845f1cf2 0x232c0cf41cf869a))) (q (q (w 0x7460088380833f 0x26ca0e9c00d02b1 0x8f45b0421989ca 0x182c25d8628847f) (w 0x2e1c4bf8938848b 0x3c0a1897284bf 0x99e0a0885c84c3 0x9b619784ad1345)) (q (w 0x356a144c57b065d 0x1afc55342978212 0xae61b18d28853b 0x1572168cc250a6d) (w 0x9e2141c27d0506 0x104467042799146 0xb8618881c285bf 0x22aa171c65f0609)))) (q (q (q (w 0x40c39142e78d36 0x30ec39a42f18226 0x76434342f79c16 0x110c7718cc683b3) (w 0xcae71d889a8647 0x145417381e11085 0x23ba0f0c3231136 0x9e4173432380ce)) (q (w 0x1ec39141e183c2 0x371c29a407b8102 0x4fc09d872284f3 0x52460c81c285cf) (w 0x1a94733432f822e 0x156c44d432f865e 0x40c391803f16ba 0x228c0e18db501b2))) (q (q (w 0xc1c0f9882b04ce 0x22140f088910282 0x2c12198c2c5065e 0xcd616281130206) (w 0x99c2738a9d0ff9 0x78444882c51056 0x99e198832f110a 0xcc613387e7115d)) (q (w 0xcc219bcc4315c1 0xa2444843198632 0x22ac197888503c2 0x111c71342898632) (w 0xc662348463088a 0x1e3c48e8c430a5d 0x139c3fe43318be6 0xcbc442816b021e))))) (q (q (q (w 0xcee16283068673 0x4fc198833900aa 0xcbc44281e11122 0x1c8a198c1491832) (w 0x5045af4339805e 0x52419882f11832 0xcbc44281e11122 0x52460c82668663)) (q (w 0x32f417843318662 0x12b418e816f02e6 0x78444883311156 0x22440a0832f110a) (w 0xbc6197888503c2 0x2d5c22b83391801 0x1cb472043318942 0xedc36d84a31802))) (q (w 0x210c29a89e90eb2 0xcc428480650512 0x12b4178815d02c2 0x22140f08891063a) (w 0x9b403d4161865e 0x784448815d02c2 0x22ac178832f110a 0x2bb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,548888),(2,761166616981053492),(5,1892533),(6,119860593524869),(8,163),(9,119860593524871),(10,77077544378092645520654468),(11,119860593524883),(12,118207298977924),(20,26391030702085),(25,98967322140813),(28,66196658576715274691739783),(29,1121514519010779269),(30,136353804615732),(32,13024522811310728790068),(34,136903425990740),(36,1288081174635429895),(37,111530048444004383328731164),(40,84929621543246900267909127),(44,13825794191),(45,5050891985501732191076794517225604),(46,56631157776406),(56,136904701485197),(61,9297848144166682435708),(70,60477166452777),(71,968375086095581316),(72,39714905531269648248846079303436779544),(73,1826937),(77,9408668234492650209430),(78,8523259933),(80,16979255381),(84,1153061708313116883),(85,1697926886896156725),(86,62871743399174749788635270),(88,3514460),(89,105015374389413),(90,959366236432547864),(91,1139510223473844372),(92,9408961000906035503239),(93,519972560624343499849060016147181894844460),(95,968391029953372212),(96,9297969744653746610197),(97,8191322759756994510900),(101,8523364153083766448180),(102,6641512480204957057065),(103,50579212779540),(104,12818784304),(105,980563372645129426349283139676),(106,1139534965237276850),(107,270238519308501000),(113,124807321944214),(115,99516339626118),(117,7932910669455277629492),(122,21542699095),(125,1139538264241578153),(126,10134282327),(127,1589817401732931613),(144,968391029953863732),(145,1139528367697231896),(146,84122774044758),(147,8117414155484079988869),(154,911156513711604122249974988844),(163,77077839562028819506577558),(166,1148557009912299708),(172,9798992004),(173,136904701411492),(174,9297974248804002529400),(175,1022615853111144877463259627542),(180,9408807865323961368719),(190,1441220604396478512),(191,14094924830806597419078),(192,9372081034555299414190),(193,66498779337617298539855896),(194,76170148811899393718763560),(195,619037123143232545580559597714),(196,77380587431177754084917405),(197,631419243545384495549795942532),(198,9408979025199143231650),(203,4575283464424686731308),(204,1139528367697362984),(206,70126220951342823417462991),(207,5111711973283744732749792606847120),(209,1139547059529613432),(210,136904701436071),(215,117661570228358),(216,101715093651496),(218,140204444541135),(220,140203303690415),(224,5839118358),(225,101167217688724),(226,136901949825159),(227,1121518367436087446),(228,186922681524277),(229,1044962119492427926),(230,70124708129151753072550024),(231,126039076547071979991506965),(232,17114325164),(233,981897982155833478),(236,123615100264526885496700934),(237,1315075283132653572),(238,1315079681447600132),(240,138546787311701),(246,1062977068563013765),(248,810742502202318980),(250,2150190453584585897409895756611588),(251,1333122117772058631),(252,32038674249289998237229062),(253,631421661876679606973020651655),(255,23689920553),(262,1035923583082487942),(266,306271165692018696),(268,563017031751475260),(269,194069506990109),(270,828761849185280148),(271,311994441502579288907440308268),(273,126457663250599),(274,139649050722388),(281,1819630179841818677),(282,99517144924293),(283,876630),(284,563016480049553468),(285,307041168527758110209454997532),(287,138551150108828),(289,21475344401),(290,1711436584253612092),(291,117657945710616),(292,14647097636781151133702),(293,136904701190294),(294,102266259734690),(303,69827377684540),(304,8486502191235264528531),(307,77078318988207607008690297),(308,9408960992110882447510),(311,66526158282805),(316,14611406631726754660418),(319,24696447015),(321,1612345296145604655),(322,6198808653876867432469),(323,105016045478050),(324,1135006623242330236),(327,1139537711398584407),(331,990910679572783251),(333,67404255834378798083940377),(334,262463237744553761984097697801),(335,210015244574814),(338,14905541226990418763829),(342,1144031961217155113),(347,105015240130704),(348,76473782525628771802038429),(349,1148557009912176828),(352,13909844948905871351833),(353,11275468849),(358,968391029953650740),(360,50580286545942),(364,995412629462950021),(365,37782326446705681499455508),(367,1121523315641000132),(368,136901345591444),(369,9482774994399584993430),(370,136901278269492),(371,9298127371192272715900),(376,1135006622638350460),(377,15790975927630359339028),(379,1012738016271679523085051174935),(382,136904768684185),(383,999917328065257639),(396,102762605791365006471888902),(401,1771072099553237975047),(404,963853893275656326),(405,1135033558458400855),(406,77077507502626044578029774),(407,1135024216233681020),(409,968372886065676340),(410,7342632903184512917653),(411,12987651880743663738909),(413,101167217819798),(419,940872212810493491212571754525),(423,175924880678941),(426,11363433064927097757716),(429,1711436584051908637),(430,108209708004949294739423255),(433,1139514621251829917),(438,860291444757594268),(439,193522435809309),(448,140200551743650),(451,20771337599837721755763337266649415684),(457,1540298698364862486),(459,8560329674634894262425),(460,6896712543703496560642099014475796),(461,1139548160517439581),(469,1477358804298989638),(479,51682885181447),(482,262474421489161483201370275844),(483,12102532341912853659716),(485,968389376726081561),(488,216195324652494868),(489,126457663250566),(490,139103724478633),(492,50580286545940),(498,15053020595190753755202),(502,69823804943402543954854023),(506,986377388634980484),(507,21475328017),(512,6174523409),(516,7600851279873414643848),(526,136901614051380),(527,14020088513048997437500),(529,70126220951325228144033927),(530,15237506052525449068558),(532,4612240021110173220910),(534,7637744768020833730696),(540,16040190086),(542,22884876375),(543,15053020596840490975298),(550,2883805),(556,1387177408666705956),(562,102769467948633578021421093),(566,10883889788148015767558),(567,1044962122311327879),(568,968382232652865668),(583,9408979025202364735701),(591,108207052182773762571952211),(606,140754200223897),(608,202316515500080),(611,9187478468785342161058),(613,9371918885175290282134),(617,14228693133),(624,1531274456545263635),(632,262472003526792244403747471364),(654,176478999117872),(655,24696946733),(687,544964694386122772),(692,9445881505704490549398),(696,9298203972520327323781),(700,9150625510285655834676),(703,1819630178432172085),(706,13909844948905871220744),(709,208915598770235),(710,21476401212),(711,732945131827845787274214449177),(715,66524010586141),(716,1639378441399271468),(721,138554371571884),(730,9408956469815530389624),(735,131407076245678),(736,139654017433774),(749,911162256884069097326898675778),(750,15053034108739421585474),(763,66526292287513),(767,1148538315932745878),(791,136904768659609),(795,122060220833945),(798,1139529467276009619),(802,1139547061006074044),(804,68727597416501),(805,6308724777),(807,9408614189647384486038),(808,14942245541958624911366),(809,262470492037476332790977060868),(811,9371990951566763475142),(812,2150158270771006118223683747127300),(828,1751936540138848260),(829,3481897),(830,1769950938648330244),(831,4612077870081433215001),(832,8523669552),(833,1751958533056086060),(834,1823994134176776196),(835,1842008532686258180),(837,210015244755006),(838,1044959372659425413),(840,15385147558008749203492),(841,21542830128),(842,14352044320389790793794),(843,1121523865061073049),(845,991319),(846,1035946675980648595),(847,3318031),(848,193522435866653),(849,990912329042010308),(850,12147957893),(852,1121523312151003272),(855,62266173671216612128178312),(857,3514649),(858,3547417),(859,1116971880478900286),(860,3416349),(861,3514653),(862,3547421),(863,1787965337627672585),(864,3547423),(866,3252517),(869,3252519),(871,487302462251557303297562401978346656563206),(872,104464947290247),(873,1153060607123431581),(874,37480722203628425615786028),(875,1771072098453726347272),(877,3547433),(878,2515281262251981731506388558430236),(880,14942340130748496445506),(881,1819512527466643500),(882,1842030525603495980),(883,3252549),(885,137454121820307),(886,50579212763153),(887,9408979025202632827037),(888,1076479072627450006),(889,3547445),(890,3318087),(891,762659317998474124383754715140),(892,202314233544749),(898,3547457),(899,3318109),(901,46733740654612),(907,3481929),(908,991299),(910,756685010740740136),(911,563016477431971876),(914,18790686727),(915,963850593599782998),(919,4612100396326377136148),(920,1148557009912266936),(921,1787965337157812228),(923,47834460495901),(925,3449175),(927,224857241894961),(930,1445688469291941924),(931,684627416702812184),(933,810728206269186100),(939,1040435979876663446),(941,8597155632980245651604),(943,3449191),(944,3481959),(946,8121065517),(948,8389361709),(950,563001636306984980),(952,33551491928950896100589612),(956,3481969),(960,833250051756556328),(961,233650919079944),(964,136903023714471),(965,6912925734),(969,8120664112),(971,968375086901174407),(972,2629724),(973,51177427936563469212387987540404125700),(974,463921344993206340),(975,3121259),(978,972894631594459229),(979,71946615370702779726509971208621162502),(985,3800421121490753363990),(991,208915598762037),(1000,15975119085003753037832),(1001,1117012568181407864),(1006,180326282944580),(1010,140754200232117),(1011,1040505),(1015,4462664967282427803512542579458180),(1020,954846144130785364),(1024,1153058408301502617),(1026,14647975838706609307652),(1028,1585407823303360700),(1029,11843372695856515293204),(1031,1116976830361927800),(1032,1540287703248216083),(1033,9298280533715335020713),(1034,153933305790469),(1036,1044959372592316565),(1037,7896021699202881994838),(1039,1612349146651181143),(1040,7859159753297432559769),(1042,1148557008368713906),(1043,7895967656007152246870),(1044,127008022798471),(1046,1324083581899038729),(1047,1810553),(1050,810733705035423879),(1055,139100368904345),(1060,68727597416477),(1065,1824032070549258244),(1070,9408668237791386419350),(1072,8120680508),(1074,8523817020),(1075,1878047778421514269),(1076,180333128179791),(1077,66524010643485),(1078,7859069664260307075112),(1080,1116972980930379896),(1084,1035926876180766772),(1088,32039855025580842439712786),(1094,24696938537),(1099,238713322185367572),(1104,32040297616812779986280454),(1106,8486312972422694453300),(1112,1540287703718486098),(1113,1540287703248683087),(1114,626473226892776360600414953525),(1115,77077581330112742876848290),(1116,51678724407316),(1117,423388944185589768),(1118,104465954152598),(1119,1720444885033271358),(1120,77077581330115491655917730),(1121,7748727289405614060789395989651518),(1122,1261054628464893974),(1123,3468379737509561810952),(1124,56630687637529),(1126,188022327394329),(1127,262470492037476332793191866412),(1128,9408812373322977894598),(1129,3383639),(1130,1044928033289609351),(1131,3416445),(1133,102770058275970783923052564),(1135,1153061709319880894),(1137,1720444884832018494),(1138,4612068869477369036820),(1139,66498963579883003948712076),(1140,37782953658532082238308398),(1141,5838675988),(1142,5756068766866458976280),(1144,77380587629354832205881492),(1145,101165136601139),(1146,1531292598621872148),(1147,270242367599198228),(1148,3383679),(1150,563009333223718953),(1151,1387154318519672857),(1152,1148557009912430812),(1153,628943666177883989524696465574),(1155,8117540287063797440665),(1156,1261055727171215367),(1157,1044931881915850887),(1159,28412966764657727445843988),(1160,572024230268092508),(1161,69827176489054),(1162,1148557009912398040),(1163,7382859868),(1164,3416405),(1165,37385073246216),(1166,3514721),(1168,2629726),(1169,136904700559408),(1170,139652943814862),(1171,28790472796),(1172,25703465052),(1173,1540282755445891091),(1174,1121515067693007013),(1176,188022595969049),(1177,9298203972522206658692),(1178,28723101744),(1179,1116971880478351369),(1180,21475876924),(1182,9445881510103007060174),(1183,689132662241525788),(1184,13578389044424063033392),(1185,6198795141428650868776),(1188,139652339056761),(1190,8120942684),(1191,3375198),(1192,262470492037476332793191841836),(1193,828760199313670279),(1195,1261037034399662085),(1196,3088476),(1197,990910129816895621),(1198,990910129817165977),(1199,9187514498681872752846),(1200,3407964),(1201,104465953898643),(1202,21476401200),(1203,1261060126694121492),(1204,972895731307806868),(1205,6308741168),(1208,3416373),(1210,180333263233032),(1214,23623344205),(1215,3137857),(1217,66522131382292),(1218,50583239688212),(1219,3514709),(1220,1148557009912398008),(1221,11363577184513824161817),(1223,3449209),(1225,2629753),(1226,8120680496),(1227,991324),(1228,13023964316573926596644),(1229,3383655),(1230,69825095966782),(1231,116010826121366),(1234,572025879065772080),(1236,9371806272641328963731),(1237,10478313616807741784076),(1238,12349366422),(1239,50581561745425),(1240,544961945942655001),(1241,563017031751532604),(1242,1711437685778194461),(1243,3449161),(1244,111232096917493292151939080),(1245,127558517137614),(1246,136901613223960),(1247,572025878461456413),(1248,124832438024648248009474088),(1249,17047404639),(1250,51683221028924),(1251,563000534983155748),(1253,279256163923705876),(1254,562974695184695304),(1255,9187519004480455909527),(1256,465523892308099012833568045482388725547052),(1257,136904768684213),(1258,32038969473756370248589316),(1260,21475328041),(1261,1121514519011033236),(1263,544759510679549847462585991314),(1264,1787965337627713540),(1265,3910993494594889752580),(1266,21475876912),(1267,122406174444903459155132420),(1268,6308806664),(1269,2883711),(1270,9371905340287721914396),(1271,1153058409375523029),(1272,1153061709319880926),(1273,1540287703248683030),(1275,1153061709319626942),(1276,175926021685265),(1277,65288783368158364619120776),(1278,262470492258846274375257702404),(1279,1135034664614461636),(1280,76171071437359852419358856),(1281,1139514621721690274),(1282,3449129),(1283,136904768675993),(1284,1148554809680666774),(1285,8560307158836116242568),(1286,6308806724),(1287,7382745136),(1288,76169374120719644240347284),(1290,1878069772278267964),(1291,563017029939593276),(1292,68727664771132),(1293,9298203972522273767557),(1294,11990861078954968186946),(1295,101167217803412),(1297,315265719287840776),(1298,8560307184677793996933),(1299,193536058826760),(1300,968391031027835033),(1301,572024229194334270),(1302,8080646798916378140820),(1303,9187437903399185727636),(1304,137454121795771),(1305,66523205148692),(1306,15385147574503235821645),(1307,463922444840394834),(1308,423388948346847302),(1309,6174507056),(1312,1531270608053510173),(1313,38484584857608),(1314,153935184863237),(1316,38485658640404),(1318,7382745105),(1320,213862125658156),(1321,1531393203801333789),(1322,279256165802983444),(1323,9408915964910768808070),(1324,8523368657784918950023),(1325,1387137825576951828),(1326,1148555905367113890),(1327,563017030878797872),(1328,227054990180377),(1330,5838962729),(1331,828761849185075333),(1333,3514697),(1335,15054200538293124767792),(1336,2213847999418284015624),(1337,6896328783197754171519024765239302),(1338,1121523864994226360),(1340,50579212763144),(1341,3539036),(1342,114860497212360430753120276),(1343,153941761531924),(1345,50583374020633),(1346,2883671),(1347,1153058408234655928),(1350,1035926878865449012),(1351,103366442524836),(1352,23623360604),(1353,1333091880732508185),(1354,126033652911562739270451205),(1355,631419546256495266526410383522),(1356,180324604911641),(1357,1612349146651058246),(1358,101167217877149),(1359,136901345706132),(1360,1148557009912447198),(1361,15385147558008749203476),(1362,54407860551667615931891737),(1363,1783483730447679532),(1364,1148555359906676799),(1365,896320791397974151),(1366,14610298737421724516418),(1367,851279847053607069),(1369,129757942677573),(1370,15385147558010427047996),(1371,7382859870),(1372,7248511024),(1373,6174588936),(1374,23690002500),(1375,1139528367697461300),(1376,13355417608),(1377,153941627314198),(1378,4612163446721562877977),(1379,136901949825174),(1380,810733701075476532),(1381,1139538264241578148),(1383,136901815607460),(1384,1139548159443574941),(1388,1720444882952806479),(1389,186922681647181),(1390,153934379556884),(1391,8523726910),(1393,9445881522747390787746),(1394,14647259766365857431570),(1395,3394583760612538630164),(1397,111225750692521606310887490),(1398,38484584873992),(1399,68725181423641),(1400,25636626542),(1401,3449113),(1402,2629913),(1403,15237506057473788264470),(1404,279249566853939220),(1405,153937466564628),(1407,12544348967910376710169),(1408,990910679572709509),(1409,193522570068047),(1410,7342632901535245418628),(1411,12544348966810663755796),(1413,17047216301),(1414,127558852591782),(1415,136904701427878),(1417,999917878961823879),(1419,118761685827731),(1420,1117010915222388856),(1421,77380661434351572665778333),(1422,140754200355000),(1424,860279341270245384),(1425,109413756452999),(1426,131407076188334),(1427,139654017376430),(1428,1860043277261791270),(1430,22079701040),(1431,569517707998579925212902785177),(1432,118209849376915),(1433,13209409119247152169047),(1435,65288783476258500376731781),(1436,1441321209106374676),(1437,6641530511650326749316),(1438,7969822190145161576581),(1439,136904701575352),(1440,572025880273715260),(1441,3088727),(1442,544992186069606422),(1443,572025880273731646),(1444,972895731106103304),(1446,1035944471051493460),(1447,1035945576267300947),(1448,1044962122310688903),(1449,68727664787485),(1450,56631157776409),(1452,122602459422745),(1453,180324470693905),(1454,1040432680938946695),(1455,1144015472569794708),(1458,262472003194750851079660224556),(1459,101167217893526),(1461,1148555358832672879),(1462,66522131365896),(1463,238048428654640),(1464,4686036001304657494064),(1465,175930383761456),(1466,9408668239440653861014),(1467,97318457376933),(1469,77380661434328480975593634),(1470,954848893111279751),(1471,1950087777387347973),(1473,9371648620261259255829),(1475,210015244755031),(1476,8523817008),(1478,138004548583588),(1480,9482774994399584895126),(1481,262470492037476332793393225777),(1482,270245118056202276),(1483,792319407985621443576091656240),(1484,846777897163571333),(1485,1819512527466668073),(1486,1044962119089774742),(1487,15384967400829514850324),(1488,64079746868077093224218708),(1490,23623073883),(1491,9408843898519966613556),(1492,237503034941488),(1493,96725430024618897746141209),(1494,14647975849154721423385),(1495,38387305910391853193617452),(1496,544961945942671368),(1497,168797668150216573936684183442075429158916),(1498,186923084324932),(1499,23623065685),(1500,153937332346899),(1501,4685896383670438576148),(1502,77078171589914098054824056),(1505,207993875794555024665588318212),(1507,64381498707634834069553192),(1509,13577956699959549460590),(1511,16711876777),(1512,3014763),(1514,153934379556886),(1516,23623344213),(1518,117659824758836),(1519,1711436584052031547),(1520,544992186337902630),(1521,8117535783456384163848),(1522,103366241058964),(1523,977398225181523992),(1524,1711543788650594349),(1525,208915598639163),(1527,1333091880732368901),(1529,66522131382280),(1532,1121515609998917656),(1533,9150292209824074612856),(1535,210015244501051),(1536,950360688592978068),(1537,990910129817288852),(1539,1153060609605869661),(1540,23623360591),(1541,1040444),(1542,108312969494662),(1543,21475860539),(1544,76170185763930494244798588),(1547,8117535783463230546077),(1549,21475229743),(1550,8523817001),(1551,76170370389032406965518484),(1552,136904701575337),(1560,999917329072046230),(1561,17181909161),(1563,1589840494832894014),(1564,9335169515514481582200),(1566,1148557009912004777),(1568,999917878961037335),(1570,999917328065020051),(1572,69827377725500),(1573,14942434715137905098818),(1574,14610393321811133169730),(1575,1121517267924459668),(1576,51683221012528),(1577,1148557009912430780),(1578,1387141674538803220),(1580,193522435866709),(1581,1022608294704956338390071697430),(1582,5679337159514763458467752835358745),(1584,999917328870326343),(1585,16040730828),(1586,51679798173718),(1587,51678724390920),(1588,959366236432547868),(1589,15973802153),(1590,1589821251701121029),(1591,69521167678161807784345734),(1592,1040432680335081608),(1593,423388948212629524),(1596,69823657410009289765077124),(1599,8523726889),(1600,972894631259168916),(1601,972895731105652807),(1602,2687043),(1603,2883663),(1604,119861063303365),(1606,3407993),(1607,563016480049487932),(1608,1121527164670107874),(1609,1711436586065690677),(1613,180324604911623),(1614,101166210342935),(1615,6247145584145743035067464222392326),(1616,572025879401390172),(1618,9371986422124787318934),(1619,2535563671855448907461402672087084),(1620,56631157776392),(1621,7969822200040766210183),(1623,999917878962176153),(1624,991326),(1625,563001636642512956),(1626,131404995559591),(1627,4685896379820604104724),(1630,7969961814927749488775),(1631,7248510993),(1632,126457864577158),(1633,1035946126090641542),(1634,69521204589670402033369222),(1636,196819494387791),(1638,25636626535),(1639,7382728752),(1640,7969822190145161560199),(1641,4612109407375734571030),(1642,8120721449),(1643,68726725247036),(1644,136351522152500),(1645,75566055071188231870718099),(1646,6198813158030546354216),(1647,59377789141040),(1648,136905037242564),(1650,959367887847833733),(1651,972895731307823254),(1653,7859128219301800099880),(1654,136904701427847),(1655,5838807065),(1656,1540287703718486038),(1657,8486358059002610696360),(1658,202322018680940),(1659,16712057063),(1660,122060287959187),(1662,77380661294714143345311906),(1663,828761849185149061),(1664,990910679572783237),(1665,972895731307823239),(1666,68725584355350),(1667,8389238844),(1668,572025880273862718),(1669,137454457340082),(1670,990910679573217413),(1672,7268863942938726662278),(1674,1531270607113789465),(1676,180324470693913),(1678,140754200207513),(1679,50583374020630),(1682,207263780880409),(1685,1144050653183541301),(1686,29058629680),(1687,972895731106570390),(1688,954848886466486293),(1689,28522168368),(1690,1148557009912316094),(1691,972894631594926228),(1692,9408879927867479834831),(1693,99517547618454),(1694,140754200355032),(1695,999917878962176135),(1696,8191327264457945718919),(1697,1121518367436087431),(1699,972895731106242695),(1701,549710667369995814319500083332),(1705,1387137825643929620),(1707,9335025395928627650713),(1708,1139528917520195737),(1711,24696963089),(1714,175930249560117),(1715,8523669571),(1716,2695489),(1717,24696963113),(1718,23622950941),(1719,103915929854108),(1720,981901280825409620),(1721,56631157776451),(1722,69826371108926),(1723,55617266225352479594938429),(1724,2883807),(1727,23623073879),(1728,175930383654953),(1729,999919528296767638),(1730,139654017433777),(1732,101166211055763),(1733,175926021627933),(1735,7859141737249454194841),(1737,8120664105),(1738,175926021685289),(1742,8707908162161353261224),(1744,15503769769),(1745,1121513417351659677),(1746,13578389044424063524881),(1748,1878069769795043388),(1749,981897982155882520),(1751,9445881522748464136354),(1755,9408979025202230313134),(1756,8560068465856640852101),(1758,15385147558008279416877),(1759,16040902799),(1762,8523595793),(1763,14610298740171107565634),(1764,1153058408234393753),(1766,837766848812695697),(1768,1720497661725851751),(1769,99516943638678),(1770,23623344157),(1771,1315079681447600137),(1773,9408965508355497230498),(1774,1261037035473543173),(1776,6912925718),(1779,1540300897388216345),(1781,13209409048328652177495),(1784,23623016525),(1786,180326148710470),(1787,175930249486377),(1788,968375086901149849),(1789,7969822190145161552008),(1790,9372085499664435216408),(1791,1720444885033345086),(1792,21475328045),(1793,8523825255),(1796,180326819881028),(1797,15089828501747556081668),(1799,1612356293946564646),(1800,544759509646401568347849367685),(1801,1135037412521058476),(1802,963883583310864535),(1804,1333091880732491801),(1805,1387137825308483604),(1806,15089733919008555704326),(1807,8191327264456402321558),(1809,118211795427423),(1810,9334863232799689334808),(1811,32039855016569794759639046),(1812,1076464776895651990),(1813,1711436585126027349),(1814,959366238378950809),(1815,1842030525804879918),(1816,544964693916327958),(1817,8523849781),(1818,1711437685778645052),(1820,69825901346903),(1821,8523669591),(1825,1720444885033345118),(1826,175926021685293),(1828,202317522247757),(1829,8120680489),(1830,65289853400911829846261893),(1832,1720444882952634415),(1833,119688268305299409180672066),(1834,217710416355372),(1837,990909030104408212),(1838,911161348935213191654696943660),(1841,9482775008147104579774),(1842,1950091627557322772),(1845,24696946729),(1850,981897982156013608),(1851,59243416400319521383055493),(1852,1711436585126035509),(1853,1387176309222187044),(1854,1711436586065559605),(1855,1819512527668027438),(1856,756690507694317608),(1858,1153061707239112815),(1859,12617949353),(1862,10134478935),(1864,262470492037476332793527386156),(1865,111229993506708954290946114),(1867,1387207101520511029),(1868,391851654045311001),(1872,2576128490155799620174094440710188),(1875,24698019857),(1876,139654620708927),(1878,1144000075715551317),(1881,1148554260395049150),(1886,15089819494548301324294),(1888,8486430124843791220886),(1889,2150158270771006118239079124811820),(1891,3121273),(1899,9371990951566763212966),(1901,9150287705672744869909),(1902,140754200232089),(1904,3375191),(1909,9445881522747927412910),(1911,62870489056614781230874760),(1912,1657384040728494127),(1913,1153060609606656157),(1914,1121479878622183448),(1916,51679798173716),(1918,24698003497),(1923,626467785914823264191076696196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2609013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a41a083a7032d 0x1c1448c89d9069e 0x14dc2d587590e9e 0x226c1558ab9199e) (w 0x78444884ad167e 0x36408787fd09ce 0xc74144884302e2 0x22140f08891095a)) (q (w 0x22ac0ae8141065e 0xcbc44281e11122 0x6ec19b87fc82bb 0xaa43c787c3123a) (w 0x5864578b890bde 0x5740b0826702b9 0x2214144884305e2 0x265a0aec30f065e))) (q (q (w 0x21544258161817e 0x36403b88ba84cf 0x14245d3826d9a6e 0x216413381c70952) (w 0x212c22782cd017e 0x14448441c78252 0x3bc75e8e0b00ce 0x118c17b88e480a3)) (q (w 0xe3c13e828100a2 0xf9437089511736 0x14628585110886 0x1b8c5cd8ef1071d) (w 0x1ad43bc89090ca2 0x1d4c1a883430e0a 0xff45ec8cd70eb2 0x214421e846308c2)))) (q (q (q (w 0x2afc0f08443108e 0x842033c84b109a 0xe3c13e807708ca 0x194436386e31736) (w 0x1ad436d8be91212 0x118c42388510e0a 0x212c0f08beb0886 0xb42108c84d157e)) (q (w 0x144428583e51c16 0x2144108875918b2 0x118c0778067108e 0x21342218abf03c2) (w 0x13c462c42119096 0x1e8435a891d1212 0x37c07782110f46 0x110c423885108c6))) (q (q (w 0x212c4268abf03c2 0x3af40a7421180ce 0x1444285848307ca 0x242462c8beb00a2) (w 0x1ad43a787a117d2 0x1cd448c89870e0a 0x2afc0f080670422 0x213442388511096)) (q (w 0xef469285ec80a3 0x1dc440f40678f9e 0x117427280508423 0x139405f884a80a3) (w 0x99e1d7847c817f 0x67c120826b13bd 0x56a0cfc47d11ce 0x7cc0ea8b0f12ea))))) (q (q (q (q (w 0x26dc50282171c32 0x14418426b80ee 0xa0628d8a2a800b 0xa0205fc0bf05c9) (w 0x182405f828186fa 0xbc6172828990b2 0x34da14dc29b05c9 0x212c0e3844f1586)) (q (w 0x2f3c41887cf0536 0x2e9c29887590d6a 0x71e05f82f10a12 0x128c2f382e31db9) (w 0xbc40e38141062e 0x197c3c48308838f 0x127421783171dba 0x9b442542e3838e))) (q (q (w 0x2e9c17187cf0536 0x14245e78831017e 0xb9414481c70932 0xb446208aba838f) (w 0x2fc56084a484db 0x1f3c0a081c700ca 0x71c05f806504da 0x5c214dcbcf1062)) (q (w 0xc6405480d90bf6 0x1d3c03588591232 0x2aec2d285a9151a 0x2fc4288ccf0a6e) (w 0x1284090884b0536 0x213c0a084a5076e 0x2f3c41882ab0aea 0x1dc13640a9838e)))) (q (q (q (w 0x20c405f80a90f9e 0x1812054c1c7179e 0x212a054c0a9137a 0x71c05480c3158a) (w 0x211c4288bcf1062 0x2aea054c5eb05ca 0x1b6c2c740c380ee 0xef429b87590d6a)) (q (w 0x2a442688470186 0xedc4dc88788187 0x19ec23a85e31492 0x3640aa86b10ef2) (w 0xe9406184d508fa 0x1dc17280511096 0x20c2028c0a9109a 0x14602880c3979e))) (q (q (w 0x39ac38d86231a59 0x20c402582ab1a32 0x52417284ed179e 0x3084418404b80a2) (w 0x26dc704884f1a32 0x213402585370ea2 0xa02025c0510152 0x2cfc45240518c12)) (q (w 0xb94272804b137a 0x71e054884d0886 0x9b63f5893f13f5 0x13b40ffc1ff0a6d) (w 0xb94136829b86a6 0x1d43db81c700ca 0x30e02587cf0186 0x71e1a984ed1475)))))) (q (q (q (q (q (w 0x30e02589bd0185 0x2a12025c04b1379 0x30c1ee87170ea6 0x21340258b3f10f2) (w 0x174450a404b8152 0x35fc51c80a98e9e 0x139449140c38a2a 0xb9402584af1096)) (q (w 0xb9427282ab114a 0x2134257884b0886 0x2822136c04b095a 0x12171c859139e) (w 0x12bc426884b04da 0x160258851095a 0x16946b5826b0eed 0x20c4135c2ab19ee))) (q (q (w 0x1f3c32382e304db 0x144c020853485c7 0x10642682e310b2 0x9b43e742e385e2) (w 0x282424b8da084db 0x104171826d05e3 0x106002853b0096 0x9b628584491471)) (q (w 0x1bc33e86c91381 0xefc096874d00ee 0x145402e853513d2 0x1443c87cf108e) (w 0x2132171c041109e 0xa2617282e30512 0x26c00cc1430031 0x153c3cb81e303d2)))) (q (q (q (w 0x15ec4098a010bca 0x297433742f7862a 0x12540e681fd0b7e 0x153a0e6c09b0702) (w 0xf9c0e681e30b3e 0x1edc1eb83a505ee 0x1d440328073136e 0xa2418a85371576)) (q (w 0xb9430f88070af6 0x10400287cf0096 0x1ce171884d017e 0x21440398ac51061) (w 0x212c00287cf108e 0x12c171884d0952 0x16ac667407385ca 0x37c39980d2839b))) (q (q (w 0x235c3bc831901de 0x1d3c3a987051232 0xf041dd85370eb2 0x12a405f884b00e6) (w 0x10442782e3109a 0x211c42880050f9e 0x3364002c04b05ca 0xdf4075864c8083)) (q (w 0x21542f9878511f2 0x213463585a5000a 0x212a025c8590082 0x10442682cd019a) (w 0x12c418885510b2 0x2152020c149000a 0x12e42c8005183a 0x21545ee81411949))))) (q (q (q (q (w 0x1043e781b1000a 0x10602588310406 0x12e2bb81e3072d 0x15c40f184230e95) (w 0x1794165857707aa 0x10440383070136 0xc40f640738406 0x31c415982630112)) (q (w 0x23040f1804b0452 0x80c6d0857700be 0x12e020880700e6 0xccc3a582cb0615) (w 0xe3c35f8e5480e7 0x4a42ca81531772 0x22dc14c830b0b8e 0x7a46dc80830456))) (q (q (w 0x211c428880700e6 0x32c42588290aee 0x1edc3c886b50e0a 0x17b43c687791abe) (w 0x215410781b10f9e 0x31ac2d2804b000a 0x352a039c2030082 0xbe43328db9096e)) (q (w 0x15dc403807303a2 0x1edc06585b71052 0x17b43c687791abe 0x1442a820f0362) (w 0x10463585a50096 0x126c185404b8406 0x22dc54b8a3100e7 0x215c07d86130702)))) (q (q (q (w 0x14ec6d085770096 0xf41018041100e 0x2974518404b800a 0x1401e4089849a) (w 0x2fe00285788137 0x212c00280cd10a9 0x12c418809b017e 0x35e47318568817f)) (q (w 0x24743bc8d6b0b4a 0x1042f9878f0f1a 0x20c404d80bf0282 0x10600288550096) (w 0x20c40028e4b10a9 0x106025804106e6 0x5540a9812f1d79 0x2ee41f28aad0d7e))) (q (q (w 0x2fe27289968097 0x1912065c00510aa 0x16946ed836b0b3a 0x184c423880715d6) (w 0x24746bc878d0ef2 0x215442b85ed0f1e 0x321c6f88bb7000a 0x1e3c48e853709aa)) (q (w 0x1442a80cb0bda 0x1e3c48e85371592 0x32e00288550bda 0x2edc6f88c870095) (w 0x23e407588e28097 0xf442785f30f0a 0x21641be800510aa 0x26a01ec0410196))))))) (q (q (q (q (q (q (w 0xf43e7884b0242 0x21540b0884c8137 0x19c01e884b000a 0x1442a809b0292) (w 0x1572002c041109e 0xa0c4ca827504f6 0xf62fa87851336 0x10624588150789)) (q (w 0x19e2f68b4313e5 0x24f204dc3b71889 0x49445e40cb87e2 0x42c60840cd8d4a) (w 0x3ee2d38a0e81d7 0x2212090c6190cd5 0x108405d416189ce 0x2f205dc8bf0c9a))) (q (q (w 0x14a45de41ed812a 0x9d600580048457 0x296213dca5902b1 0xb147164283827e) (w 0x29042e88a188513 0x14dc3a7891906b2 0x78444242cd89ca 0x149c06542e39122)) (q (w 0x46c08481588197 0xbde28d8bba85cb 0x25a217cc5271b05 0xbe460f431d9a22) (w 0xcc61658158865f 0x1fca00cc1450031 0x14c18443338d36 0x1a6c444405380aa)))) (q (q (q (w 0x38d412d82dc80ab 0x5743f0425b86ae 0x139427687f0866f 0xd7e273887a8673) (w 0x15221b0ca610dd1 0x15d429d815b1c26 0x14741c8437183e2 0x18bc25682e28713)) (q (w 0x38cc3f1439785fa 0x1f521cec005095e 0xe861ce839f808a 0xecc41b82ab0711) (w 0x33e4375887a8747 0xee61358838876b 0xf562ba853b08de 0x289450d83b305bd))) (q (q (w 0x23216fc5750a76 0x56416f88370556 0x2f3c2d283b507aa 0x14ec64886550cb6) (w 0xd3469e86730aea 0x236005800515de 0xb7c1dac26b106d 0x2c0028aef179e)) (q (w 0x1457783b487b7 0x37464f43b58016 0x19fc419836105ae 0xc2c15e8361869a) (w 0x82c676805f076e 0x1bac1278159007e 0x2341ed83b506e2 0x19740058005179e))))) (q (q (q (q (w 0x15d429d8c910caa 0x3a62046cd3d0ce6 0x1467683d5076e 0x562105c8430016) (w 0xb7e29d86eb05be 0x2341dac26b1085 0x73c55a408d979e 0x172c3978775039f)) (q (w 0x1f5427282ab069a 0x142d282df07b7 0x14ec64886550016 0x1f343f08d3d0ce6) (w 0x2f3c2ba82fd011a 0xe944db83d685bf 0x172c01c83e98eee 0x33b41ed83b7002a))) (q (q (w 0xaac16f800f000e 0x6d404687e10f9a 0x2f3c17e8d3d0ce6 0x32442d2800b000a) (w 0x27fa00ac5750a76 0x62c1f58d6b07d2 0x117425783a10f9a 0x14ec64885a50016)) (q (w 0xf3400780150aea 0x2c7201ccced076e 0x12cc18b80b90ce6 0xe600a8ced0072) (w 0x2c74182865d0ce5 0x14ec64883170272 0x36aa046c2cb0aea 0xe7430c81b500b6)))) (q (q (q (w 0x56404684b30dd6 0x5429d800b0072 0x2361cb87e08073 0x23205cc9cf0495) (w 0x14ec05c85750072 0x6d402d80168073 0x14ec37581810c32 0x2c1b88241047a)) (q (w 0xaf41b0820a80b7 0x2c9c0c583eb03f6 0x33b41e683d5076e 0x93c02d8159007e) (w 0x5242598371047a 0x2c00280b90072 0x542ba853b1922 0x16e4cc85308073))) (q (q (w 0x51c33081a5094d 0x17a449983e70b82 0x5641658457173a 0xe4254846f0032) (w 0x542ba853b1922 0xc142fe866a8073 0xe042f38491091a 0x14ec0dc808914ba)) (q (w 0x182444341478aea 0xb0c1da8aef14be 0xa541db80bd0122 0x51c2e086571b0a) (w 0x4464884ad0952 0xf9c4dd8071002a 0x167c2c8853b0aea 0x56c0f4802f19c2)))))) (q (q (q (q (q (w 0x2c00280390762 0xe442e98744802b 0x2461da834d14be 0x244046834d0711) (w 0x164464885a50586 0x140ad81e903aa 0x15d41d88ce10016 0x2f2048c0390a76)) (q (w 0x8245bb809100b2 0xbc00a81af0ade 0xec44dd815b03d2 0x15d429d83e700e2) (w 0x324200ac039000e 0x1c2ba853b0872 0x14ec6488c63017a 0xf6c3e640598aea))) (q (q (w 0x2bbc1d14071811a 0x169403883b5069a 0x15242c88a1b1922 0x27fc60680310d52) (w 0x242ba853b002a 0x2c0028039000e 0x1dd416185ca80e3 0xe5c022834d1b52)) (q (w 0x168c131805900e2 0xc401a85490d52 0x27fc50d83a5181a 0x16940058005002a) (w 0x242ba853b1922 0x224a00ac039000e 0xbc4481403998fe 0x80c5e78da10172)))) (q (q (q (w 0x1c62ba853b062a 0xe3a048ccb51205 0xb0c3ab83730a3a 0x2e668580590922) (w 0x2b2c2c8862d056a 0x303401880350a92 0x11bc58e8c910b4a 0x3c1c0048b3f0966)) (q (w 0x15d400a80710016 0x2ddc05c41818a76 0x16743168033005e 0x604670815b0b22) (w 0xf9c21a8f0705fe 0x2442b786570412 0x169459f8b1d0966 0x542ba853b1922))) (q (q (w 0x2022048c00b00e2 0x1df448e8389067a 0x16416180b98b92 0xcc0178b7700b3) (w 0x1694670815b0b22 0x1c40058f071922 0xbe29d8575002a 0x2b2c2c882b500b1)) (q (w 0x303401880350a92 0x17f42ef8457005e 0x1bc421a84a71e0e 0x195c10482fb07ce) (w 0x5464885a50ade 0x11bc048800b00e2 0x2b7a017c5750a76 0x2e4155884506fa))))) (q (q (q (q (w 0x2112018c6150bfa 0x1de42e482ab15e2 0x14d43a6875311f2 0xbd40188d830a12) (w 0x166c783800d01aa 0x2c9c11e8d9d0b22 0x32442d2802f0792 0x1c400a85750a76)) (q (w 0x48a017c0910016 0x314a018c19904d6 0x51c565859d04ca 0x1c4018802f122a) (w 0x5400885750a76 0x6640508038805f 0x12b4022898900e2 0x1694017831705fa))) (q (q (w 0x542ba853b1922 0xc603883b8805f 0x18d43758a2502b1 0x170411e8d9d0c5a) (w 0x27bc237844f033a 0x15d400580710952 0xc43eb40338a76 0x2e0058015051e)) (q (w 0x18bc005848f0065 0x15d429d8c91005e 0x179c039400b802a 0xbe1d8800c802b) (w 0x8ca018c96302b1 0x1ad453f40339896 0x2d6c3e8871a806b 0xd44372403980ea)))) (q (q (q (w 0x1fc405087f280b3 0x1ce00c827a80e3 0x52c35f81c11559 0x1644629409181ba) (w 0x31946418aec81ab 0x51e03b8b490252 0x52e28d892113c9 0x334409c808102b1)) (q (w 0x6ec517808182ea 0x5ba0adc111095e 0x140c6b840818102 0x2d74634418189f6) (w 0x2e820c5c2c50386 0x22fa0cec7f10232 0x23d40f041a592fe 0x247402541af8142))) (q (q (w 0x7ee1938950836b 0x82622784a908e9 0x3600682d904cd 0x82e26c860b142d) (w 0x13941a681cf0e5d 0x31e409f8158839f 0x98e18e80048497 0x92e125813b18f1)) (q (w 0x1b72132c4511459 0x2b8a133c5350976 0x3a04421426b8ce2 0xa561a987f284f7) (w 0x5e00b801303a5 0x23a20e9c5ad1ae9 0x30dc29842b58b5a 0xb7e48c831885b3)))))))) (q (q (q (q (q (q (q (w 0x5a178c33f14a9 0x21ea17ac4f709fa 0x37435f42fb95de 0x1afc0a942fd82a6) (w 0xc6e18d8004863b 0xdf449c897f1bfd 0xdc64948e4286c3 0xdc21cbc5930755)) (q (w 0x322410443718a36 0x38ec422439d85ea 0xe8e2e889108743 0x14a4468843113e1) (w 0xed61d989688763 0x256a1dcc3bb0849 0x2e6400243c98236 0x1bc0768150879b))) (q (q (w 0x29ac6fa83aa82a3 0x1a54384845d0f1e 0xeae3c78a6b1bea 0x2f1a1eac0f10731) (w 0xeac4cb43db8236 0x24740258837190e 0x20f43c886b50f1e 0x143c2fa83b71066)) (q (w 0xef44e043ab9962 0xfbe08e800487d3 0xfce30f827b069a 0xff617c8d2f1ce9) (w 0x34c4f08bb90639 0x1c1435a88d70ef2 0x1d643a7875318da 0x12b43e680d38a6e)))) (q (q (q (w 0x2c41d883d1066 0x34a18ec83709ca 0x2c41d883d1066 0x210c41b80d389ca) (w 0x210c27280508807 0x6ec18b8080880f 0x31ba040cc510586 0x32bc70f84a500c2)) (q (w 0x337404040618282 0x179c6a3834d030a 0xc141848005057a 0x184284865f117a) (w 0x139400583170282 0x3b743e68843106e 0xc7441b8407108a 0x18620187cd1086))) (q (q (w 0x1424276892705e5 0x21b40888d430fd2 0xfcc06c845d1286 0x184254844f1a6e) (w 0xa843cd40819086 0x1c14379839114b6 0x319c3ac806f00d2 0x20cc4af85090a6a)) (q (w 0x3641f3800b107a 0x12a42278d3707e6 0xe2c1b981c4830b 0x1fa427687990587) (w 0x614002811d19d6 0x34dc1f980810f9a 0x210c03084a9089e 0x1bfc5798afa8103))))) (q (q (q (q (w 0x33ac3e682c31072 0x117406c83f31286 0x4a4170411d800a 0x234c4958040830b) (w 0x14d43ac874d0d6a 0x4740c28d05107a 0x2c41d800507f2 0x20e442185151072)) (q (w 0x8fc67940418102 0x150c23e84ff1422 0x32044108d8f0d2e 0x1043e684af0f02) (w 0x474002800b0bd6 0x396a020c8430102 0xb0e4f9823f8882 0x29c4358802b0f05))) (q (q (w 0x382c35f80ed12ae 0x20f441983e5155a 0x22ca015c34d07f2 0x13fc161802b047e) (w 0x2c41d8811077a 0x9b626c826c847f 0x14d2161c6bf12ad 0x9b411f42e18a22)) (q (w 0x8fe005883b077a 0x100e0a7809102a5 0xb84201812d0055 0x1d0446986b50e9a) (w 0x20cc1de826d047e 0x2c41d83f9107a 0x371c00e87328057 0x1a844d58133025a)))) (q (q (q (w 0x1d3c35d814f02aa 0x3a455182f30d5a 0x9dc4e8401d89da 0x35941c885d9057e) (w 0x1c0c16b8b3909b2 0x1acc4b88aa311a6 0x8fe1a686ad0d56 0x1fa401580d915f6)) (q (w 0x20ec41e8833003a 0x761a683f90016 0x142c288825503f5 0x1a844d5819504ee) (w 0x1d3c35d838b0722 0x13b455182f30dfa 0xeb423e402b869a 0x1fa408881fb89fe))) (q (q (w 0xfe441e88330056 0xae00e87cd095e 0x2d4a12ac34d0185 0x9541e2860b0a16) (w 0x20f427680e101e6 0x1fa2070c00b1076 0xfe406c80e103f6 0xac00e87cd095e)) (q (w 0x20442180411072 0x347c09481c2803b 0x110c2f580050f02 0x7441b884309ca) (w 0xf12015c0811072 0x14540618a170c16 0xd3439780e501f2 0x20ec1fc883d0056)))))) (q (q (q (q (q (w 0x20dc42184e50016 0xae0408839003a 0x1224469874d17b1 0x341407780df078a) (w 0x1f34552818515ce 0x20ec1fc883d0056 0x210c27284430016 0x20441c801d106e)) (q (w 0x139421e81ae8057 0x43c00240419072 0x95606c804081c3 0xaa170c34d0e5d) (w 0x20400e883704aa 0x37543f4401d9086 0x1d3c1708005021e 0x210c27281af1232))) (q (q (w 0x2a8c4b0402b81b2 0x4443f4808189da 0xac41b894307e6 0x2112015c0d91086) (w 0x34bc73a85271c66 0x113c4368d3f027e 0x312212ac8371286 0x14a46a0440389ca)) (q (w 0x100c42282f91cea 0x40c13d871d027e 0xb840028113021e 0x20e4256825509ca) (w 0x36400e88430056 0x1f3406988428057 0x146c0d240d38056 0x43e1f9893906fa)))) (q (q (q (w 0x35940ca81ad0a65 0xbcc37e874f0d76 0x34343f484d51546 0x33ac38e80050236) (w 0x113c06c80c9028a 0x210c069883707e6 0x113c087884507fa 0x7442180d3106e)) (q (w 0x34e56380048193 0x14544e5890f06e6 0x20dc1f988390262 0x2a8a087c0d90082) (w 0x474356823f09d2 0x2c41d883d1066 0x10441b83f31072 0x4a4087404181b2))) (q (q (w 0x10606c8041029e 0x10406484a90639 0xae421802b0f9a 0x1061f885270659) (w 0x23441db8abd0a6d 0x7400580411cea 0x276c1d2844f0952 0xac0308c4f09aa)) (q (w 0x13540288842803b 0x21140158061189e 0xb1c002401d803a 0x11f44968c0080a3) (w 0x244463406188ee 0xc5c6554091921e 0x2ce476182d68193 0x43e1c5839104ee))))) (q (q (q (q (w 0x314402d82511ca9 0x4dc124834d138a 0x139417084431a3e 0x140c2805c80b7) (w 0x47628a800b1076 0x20cc27483c50121 0x82c005883b107a 0xd3448780ed01ba)) (q (w 0x2446598a828123 0x24628a834d0262 0x2c41d83bd0185 0x1c72061c11d069a) (w 0x179c22980c91a02 0x135427684770fd2 0x2443e684af0186 0x145408e805b106e))) (q (q (w 0x2b6a02dc83d1066 0x16c41c40919232 0xae421802b003a 0x39ea02dc0e91671) (w 0x1d941c88c9304a2 0x1e8c53e40c38692 0x6a40a7411d8e6a 0x65435a87050716)) (q (w 0x120c2c3530d7a 0x77c00241a586ca 0x6b617580048353 0x120efc8bd0009) (w 0xc44002423f85d2 0x45e08b800484a3 0x1212ac2ed0009 0x464002427b85de)))) (q (q (q (w 0x41e08380048233 0x12081c1030009 0x44c002410b8216 0x47e08f80048227) (w 0x120f2c1e50009 0xc3c00242c7861a 0xb16162800485d3 0x120f3c1e70009)) (q (w 0x7bc00241eb83d6 0xbae167832083df 0x120f8c2cf03e1 0xd9c00242ed86d2) (w 0xbce483800485df 0x12186ca8f0009 0x2abc002430f959e 0xc7654f80048623))) (q (q (w 0x12190ca290009 0x280c002421d843a 0xd965af8004865b 0x121b3cb7b0009) (w 0x2d9c002436996ea 0xff659b800487e7 0x12201ca670009 0x2f940024407982e)) (q (w 0x103667580048817 0x12207cc690009 0x2a7400241c5838a 0x105667f80048823) (w 0x1220bcdc90009 0x25740024423943e 0x109e6d18004884b 0x12219c6d30009))))))) (q (q (q (q (q (q (w 0x1a9400244359a76 0x10f61678d6e8873 0x12223cdfd0009 0x374c0024451907e) (w 0x1186743800488b7 0xdb2232c5b50009 0xb3c712436d859e 0x11ae6bb800488d3)) (q (w 0x120c6c18d0009 0xb3c14744738fca 0x11e61678b3a851f 0x30223ec8210009) (w 0x70c00240c1859e 0x2de05b80048387 0x1205ac0b50009 0xb3c41a40e781ce))) (q (q (w 0x120e67280048903 0x1219dc33b0009 0x3004002415d82ba 0x67e167819e8917) (w 0x1211ac2350009 0x33400242cf866a 0xa261448004819b 0x1219ac9d30009)) (q (w 0x206c0024337866e 0x62e0c58004891b 0x12075c0eb0009 0x2004002419d833a) (w 0x160308004891f 0x186189812502d5 0x1246441800b10f9 0x1e1c07c8a9505b9)))) (q (q (q (w 0xca24bc7910de6 0x28444444998e0a 0x16946ed449b8922 0x132640589d8893b) (w 0x18a202cc34300b1 0xba40ef44cd86a6 0x134608a8b00899f 0x78226ec2751131)) (q (w 0xb1459741e18142 0xccc3fd44df85d2 0x13e62d38d7489e3 0x141e4b8891911b5) (w 0x224a264c0d90991 0x2f3c447451d987a 0x33242ed88928a43 0x15ec26185d51312))) (q (q (w 0x266c3bc81951482 0x22441d386bd1232 0x1d643a7874d0ea6 0x217c29b82cd130a) (w 0xd2c273800b1112 0x36a44b044c381ee 0x1840f48e77074a 0x14ae27281bb010e)) (q (w 0xb6c39381d511a9 0x14ac06c810d0202 0x1fcc1a684e50af6 0x14840a48bf90986) (w 0x242a295c88f063e 0xc1c1648dcd0af6 0x18408087270402 0x333428e4061824a))))) (q (q (q (q (w 0xc7c29b874d11f2 0x2244447800b1112 0x10ec056451d8a56 0x25447383f107d6) (w 0x6ec0048007021a 0x147426a8061000f 0x21c26187f30376 0x14845fc831f102e)) (q (w 0x242a004c149111e 0x17942bd8a0b056e 0x18610086d1060e 0xc7c0b181010e4e) (w 0xc7c0304095824a 0x224c4e184f880c3 0x7f41b98363029a 0x1c9c1658307060a))) (q (q (w 0x2c444881700c2 0x13944488125063e 0x2426a814917f2 0x682030c88f0a42) (w 0x8841b189891352 0xb2c183830503fa 0x254030882702ca 0x205c26a84e51122)) (q (w 0x223c2908bf9063e 0x18609280090292 0x16443a78ab31569 0x2561a68cd70a6e) (w 0x169c44986ef0c9d 0xabc65f8ccf0b22 0x223c0058889102e 0x18409280090f76)))) (q (q (q (w 0x15ec0f18094815b 0x286430488930c9e 0x1840568891069a 0x14845fc8817024a) (w 0x252030c149111e 0x256272857b03d2 0x224c2d389c31499 0x18404a8891187a)) (q (w 0x2fe418f800b1112 0x1eec0a4888f0a42 0x130c3f940098012 0x5242908bf90012) (w 0x254a004c88f063e 0xb14089848d024a 0x8d409281c280c3 0xc7c004806180c2))) (q (q (w 0x31fc41c4009911e 0x2c44485a70012 0xcf46294095911e 0x36bc284859d0c96) (w 0x2e2056c6711542 0x2b42d28ccf180e 0x2b63388613102e 0x20e4155888f1126)) (q (w 0x224405cc0950012 0x182c3b88e0e82c7 0x3e4072859303ea 0x1da447e8beb0c52) (w 0x1bec4cd84e51546 0xd344ec86fd11ae 0x179c064808a8343 0x13540c184d10fde)))))) (q (q (q (q (q (w 0x1fcc31481bb0222 0x16ac2d483470852 0x21ec5fc85cb1cd6 0x1c0446b87790342) (w 0x222c1a689d90dfa 0x22240a4885f102e 0x20e40b182ab0016 0x492045c88f0012)) (q (w 0x8d608b81c30872 0x14dc14a8b6f0eb1 0x3341b983810822 0x2441c82ab102e) (w 0x22c11a887b09ca 0x22e447831702c6 0x22e04580951125 0x67a04ac5a71ad5))) (q (q (w 0x56c0888265052e 0x1354272887b17f2 0xc5c448808b0292 0x68443d408b911e) (w 0x22c4d787bb02b6 0xc5c15581c70fe6 0x222c05c8891069a 0x223c005888910be)) (q (w 0x3a82045c0091072 0x2e61c58d81069e 0x24fc43d8bf90009 0x52426a84ed09ca) (w 0x10e2002c88f083a 0x2dbc08e419f8116 0x38408b829510f6 0x77c0e1837301b2)))) (q (q (q (w 0x1074002819f024a 0x20e4155888f0116 0x8fa002c1630012 0xda41564009858a) (w 0x20e4092830d03d6 0x205c004811308c2 0x20e2004c33d000a 0x1400480611b26)) (q (w 0xd642768aa28013 0x22e02f8aaa80c3 0x1212070c10b02b1 0xf0c469899b1536) (w 0xb7208ec5110b52 0x1ae44b88193004a 0x58e128818c804b 0x63669a83731b16))) (q (q (w 0x200c0c68e391089 0x1a6c420800b1076 0x11c343418d8a2a 0x64e0f58254808f) (w 0x1e4438289e30715 0x36f407985f1107a 0x13b41a680610d22 0x13b431485d3191a)) (q (w 0x34dc73a419f869a 0x44431b85290a4e 0x1a6c41c844f0956 0x26cc64385dc8343) (w 0x1b9429a834d1926 0x3b40ed423584ee 0x8d42e9871f05ae 0x20cc41e8aa70d8a))))) (q (q (q (q (w 0x35941a6839104ee 0x6843e68c0f0186 0x1e443c78705123a 0x1fa464689710be2) (w 0x2ea0cfc845033e 0x13a41f286e506fe 0x1e3c48e86091812 0x20cc2f8878511f2)) (q (w 0x201205dc83d09b2 0x2ec12d80ed01ba 0x26cc27484d9155a 0x20cc3c886f30d6a) (w 0x24743048c09107a 0x2ee0cf85f10f1e 0x1e1447c837f0d15 0x20cc41e89510be2))) (q (q (w 0x17c43c7891d1812 0x136429841a186ae 0x13a44cb42358a1a 0x247405d82350342) (w 0x2ee0cf85f10f1e 0x1e1447c851b17fd 0x2ee2f880bb033e 0x1fa4088844f0f49)) (q (w 0x1f34255819f136a 0x39f434d88390176 0x62a05dc19f0c12 0x113c26f82e90282) (w 0x1a6c41c818f0956 0x131431b418b8176 0x109430f818b183e 0x113c05d84ab022e)))) (q (q (q (w 0x129a0c5c69b1072 0xfd20cfc1450756 0x149c66d819f12b6 0x200c1f883eb0c32) (w 0x20e41f787cd089e 0xfbc4ad419f8d36 0x129a0d0c69b1072 0x113c40181a108e2)) (q (w 0xeac34d8839080e 0x14a464441a18f9a 0x20e4203819f0342 0x1f9c42280bb0d36) (w 0x265a05dc82f0316 0x3b1c05d87e909da 0x62e4ad80188177 0x129c094898301b2))) (q (q (w 0x113c65883ab0a12 0x210c6ac87cd0a02 0x67e34d88390176 0x3645d9886908f5) (w 0x4a40378069029e 0x1ad45358c310b0a 0x135427584db0a12 0x32c41d587910f1e)) (q (w 0x20cc41e85ed132e 0x2ec34d8839089e 0x32c205dc19f0fd2 0x1a6c41c819f9c46) (w 0x1fa205dc0bb0f9a 0x6861ed840d013a 0x135411ac929053d 0x20ec28d81a1189e))))))))) (q (q (q (q (q (q (q (q (w 0x68605d88410016 0x10412dc3b10739 0x2c0d088450ce2 0x2ec42084a9089e) (w 0xa561be8d748343 0x2c41d82978b4e 0x12a40d08d3f0a12 0xab605d8841089e)) (q (w 0x211402085290739 0x2c0d08d3f055a 0x2ec42084a9089e 0x7605d8841003a) (w 0x7441c80f50319 0x19c44018ae309aa 0x3d605d88410056 0x20e40058e3b1075))) (q (q (w 0x3d442280bb1082 0x9ac1d040f5803a 0xac07a87e90a02 0x2104005883b1006) (w 0x2d6400e88390176 0x2ec420800b1076 0xe8207ac01d1072 0x3d43e68d1d0ce2)) (q (w 0x2ec420800b1076 0x2104015801d1072 0x9fc0fc401d8176 0x18447078555009e) (w 0x244c2d3883d0b9e 0x1eac3bc87a90ebe 0x9745b940bb853e 0x169c05d82a70b8e)))) (q (q (q (w 0x1eac3bc87af0e0a 0x166c73a40bb853e 0x66448085290a4e 0x32c4420802b04d6) (w 0x2ec422801d1006 0x3d627984cc8177 0x6364a88ca70471 0x21020ccc37b1ca1)) (q (w 0x2ec41d800b1962 0x37c45c9838e8177 0x1c14287851910c2 0x17d43c7891d0f22) (w 0x7e628d80ba8343 0x210211cc27f1c1d 0xac272829f932e 0xab600e88371086))) (q (q (w 0x2114156826b053d 0x200c05d850903f2 0xdcc0d08450856f 0x1694025866f0f9a) (w 0x138c2738aeb0fd2 0x24743bc82b709ae 0x1e443c7878d0d6a 0x184c13588410bda)) (q (w 0x200c41e82ad0c3e 0x211405d85091066 0x146400e883703f2 0x7bc12a40bb8176) (w 0x7e601f83188343 0xab622b8143094d 0x1a5429782a10981 0x2b6c0ed86c30d06))))) (q (q (q (q (w 0x2464348891d0ef2 0x1e342e8860b0c1a 0x17c410c87870f1e 0x3e617080f9069a) (w 0x3e43c385d31b79 0x3e61a685f10432 0x8663c7891d17b1 0x210400e80bf106d)) (q (w 0x6d2015c61f0056 0xade3c8878f0d6a 0x245a170c82f0175 0x314c55085910b4a) (w 0x39d429482e11082 0x135427d850305da 0x78441c88430176 0xb8600e88370056))) (q (q (w 0xbbc03281bd1ddd 0x104c20282bb02aa 0x32c3ac85050d6a 0x1bb43da800b0a6e) (w 0x135400e8837050a 0x2ec33884170f9a 0xac0f088391086 0xa7c170801d106e)) (q (w 0x14da0dec0bb09aa 0x7441b821b8436 0x17141b180d4850b 0x34d455085a50526) (w 0x263c3bc85ed1082 0x14a422687510ea6 0x1fa427d85031cea 0x135440181bd050a)))) (q (q (q (w 0x78441c88430176 0x7600e88370056 0x21040058ccd1075 0x1d4447c898f0bda) (w 0x211426a8a910e9a 0xc6200ec0bb003a 0x374424f402b8492 0x95205dc5a70ba2)) (q (w 0x33c444740d581b2 0x3bac21e8640837b 0x37dc3f042858c26 0xa7e13a87d88527) (w 0xa7a15dcc6b0039 0x34242f785a70156 0xd342c640ab86e6 0x4d214fc99304ea))) (q (q (w 0x118400e42e18006 0x39e4735833d0633 0x38ac17084ef0c56 0x175c37b43478b16) (w 0xcf40d28cc90752 0x78c04b86c504e2 0x233c00e87b1154e 0x35ac14c82af0542)) (q (w 0x1dc42c887db0b96 0x15f21abc003049e 0x7ac208854f058e 0x1e4438285eb02fa) (w 0x1f2c1c0829f0bde 0xd8e1b980ab0fc6 0xd0c5f5845f18a9 0x1e1c46b87910de6)))))) (q (q (q (q (q (w 0xd5c1f1818c86ff 0x9c40d2837f067a 0x743d881e3012e 0xa6415582af0542) (w 0xd1c2c8859306c6 0x1bcc3ed8003074a 0x266c3c388d70f22 0x17bc3c687790f0a)) (q (w 0xe04127829f0fb2 0x63605587e30f96 0x1552157c60b083d 0x173c7078249009e) (w 0x2fac3148aa3154e 0xe1a027c34d11ae 0x3941eb83c10776 0x170c0278497173e))) (q (q (w 0xc1a6817d0542 0x1e4438287870fb6 0x1e3c53587851336 0x13e2c987d50bde) (w 0x188c3b8844508cd 0x746ca8d6b0686 0xc4412a82c701b2 0x13c16281eb0822)) (q (w 0x1c1412787cb0006 0x1de43c389190f22 0x164c3ea85ef0f1a 0x1f2c1c0829f0fb2) (w 0xdcc05587e30706 0x119a027c7d5031a 0xcf416281eb01aa 0x18943158e790ba2)))) (q (q (q (w 0x162c71582e109de 0x24643ea818d009e 0x1e343bc878711ae 0x93c14f87d90bde) (w 0x2ac3f187cb0702 0xfbc188840a809f 0x13c32487cb03d6 0x1f8c1c0838306e6)) (q (w 0x1f1a027c7cb0156 0x13e1b9804f1092 0x2ae29a8c8716c9 0xf7c1eb801f008d) (w 0xce40b087fc803f 0x221c0508892808f 0x15b452b856e81ab 0x1ee405087ba82c3))) (q (q (w 0x6360f3801c82fb 0x79e1f383f10a09 0x2b600e82ab0159 0x35ac50784990efd) (w 0xe8c639429f8556 0x2b4340889285c3 0x74155800b1112 0x154c69986b0815b)) (q (w 0x1dc52483d102aa 0x30cc05643478556 0xca406940ad8ce2 0x270c14a4357838a) (w 0x222444985a71126 0x1e1a056c0ad0016 0xba400442958a0e 0x8c6118801c86c7))))) (q (q (q (q (w 0x8fa1bfc5e307d9 0x1440d643878bce 0x5040b543a18206 0xeae0a084348747) (w 0xec609d813f10e1 0x5c402b83870945 0x148c243413f827e 0xf0e1cf8882870f)) (q (w 0x721edc4651159 0x38ec3ff407f80fe 0x4ec34e43df8fea 0x721f5c4ad0016) (w 0x1843a743ed8af6 0x8b6116801c80c3 0x4e27e84f70025 0xda60a082e906d1))) (q (q (w 0xe2c02d82770f35 0x1e4402187050de6 0x17c45b689830f26 0x28621fac0e90696) (w 0x13a4650440589da 0x2bd45ea44078b26 0xba41b2440b8722 0x149c294801686cb)) (q (w 0xd246438950881b 0xade15b85ec8827 0x60220fcb8d0c85 0x91410541818a02) (w 0x676207819c848b 0x126a21dcaff03c1 0x2c6db443d80aa 0x3608d800c88c3)))) (q (q (q (w 0x782233cc5903c1 0x1db40f0448d946a 0x98622b8260892f 0x332167c2e9059d) (w 0xc5c0ad40cd85d2 0x92e008824a82b7 0x3aa210fc583043d 0xd34235449b8016)) (q (w 0x127e0058eb288d7 0x9215ac5af0569 0x95c467402581e6 0xe6154803881e7) (w 0x95e16289ad10b9 0x7218fc31f0039 0x6a400e42b38566 0x130e2bb801c8353))) (q (q (w 0x7218ac3150039 0x21c00e42b18562 0x216042801c810f 0x72041c0830039) (w 0x79400e407d80fa 0xc4e189801c83cb 0x72163c2c70039 0x7f400e42218442)) (q (w 0x816102801c83fb 0x72101c2030039 0x7a400e41e383c6 0x806100801c83d3) (w 0x7218dc31b0039 0x89c00e42298452 0x76117801c844f 0x7c2106c20f0419))))))) (q (q (q (q (q (q (w 0x83c17541f1841e 0x8be26c8ba4841f 0x1812175c12b0d7d 0x133625684c5863e) (w 0x11f616282e908f9 0x23a26fc31514e9 0x37e2047c313010a 0x78c11344ef8626)) (q (w 0x399227bc20100fa 0xfd45b687910042 0x86074834b0be2 0x821fac20102b1) (w 0x1a1227cc8731146 0x10fa270c65109c2 0x13ee29b85350a2e 0x22b210ac2ab0429))) (q (q (w 0x6641db87d30bfe 0x2a9c1eb84190fba 0x92447c89b7155a 0x39ac03587730eee) (w 0x7c420f8591042a 0xec426980970132 0x1f040dd8127034e 0x227c0a480030072)) (q (w 0x219c3fd8919176a 0x36444184e309aa 0x66677e8644824f 0x5fe3d6876302fd) (w 0x5620d3c4e51cf1 0x21403f82211b12 0x166c32241f18626 0xebc08d847a842b)))) (q (q (q (w 0x30e44418221889e 0x24dc1ee424987ce 0xebc6b483f6875f 0x16a42e243af8f82) (w 0x107e100830287ef 0x5cc27ec13d02b1 0x179446145039bf6 0x4a4184830706e6)) (q (w 0x23e4469820318b6 0x140c03f81588a0b 0x148608081588a3b 0x148e10081450611) (w 0x113c6738d2f1d81 0x15061a48e448a57 0x5cc0b78cbd0a41 0x151659e85218282))) (q (q (w 0x88c184865f0c05 0x50465783170946 0x8322a3cd2f0016 0xfb41c1865f1626) (w 0x3b745038307060a 0x152e0058141062e 0x14aa266c3ed0999 0x3240ac452b8282)) (q (w 0x96a064c5e708a6 0xfb4262425b889e 0x154e0428e4c898b 0x339a190c3b30641) (w 0x7a434643b3998a 0xf4a0f4c4c30a76 0x15561f38d370902 0x11da2adc3150c09))))) (q (q (q (q (w 0xdfc265455d924a 0x88a1bfc283079e 0x3243ad442f885e 0x158619a81170512) (w 0x562179c63905e5 0xc722b1cb051a06 0xeca01dc11f0076 0x80c04743b3889e)) (q (w 0xc14146820c8acb 0x159e16581431662 0x13f22b0c4390ac1 0x2cc00e44fd8272) (w 0x93200ec309060e 0xb2418480b383fa 0x1802126c85d0702 0x634144438187da))) (q (q (w 0x108e0c684228513 0x164c22c81d907c9 0x130c58641d991d2 0x27622b5c20308b3) (w 0x11ae17482c508d6 0x8a200ec01d0459 0x17fa2b6c303050e 0x1041e984b70276)) (q (w 0xa5614a85f28277 0x149c30c813b030d 0x33e209dc3f108aa 0x23c0ac8b17085e) (w 0x23e03f808502ca 0xcf416b88f310c1 0x1bcc4cb84d50c86 0x59630985ed0f22)))) (q (q (q (w 0x1b842848aa90afd 0x37c45db8c871962 0x167406c8164830f 0x50412681f102d6) (w 0x17ac33b80110626 0xc6421a832c82cb 0x19dc00881650282 0xedc5f041658bd6)) (q (w 0x13bc32f81f3094e 0x17942f1853901c6 0x1522071c1410626 0x20921e9c59d03c6) (w 0x5621f8c2cb08ae 0x932042c07f010a 0xc4c008814107a6 0x11567538186885f))) (q (q (w 0x19dc0718165085d 0x3a4c0c341658bd6 0x1de425d84e30a32 0x265c6588705123a) (w 0x17d43c8878f0f1a 0x184c30f816510fa 0x52400185eb0cee 0xe6a0b2c47f046e)) (q (w 0x16740df899706d6 0xbfc66080bc8737 0xbc182852902d2 0x564430813b06e6) (w 0x9c4100833d0c72 0xe6c15981bb044e 0x167404782410c26 0x9340f185eb0cee)))))) (q (q (q (q (q (w 0x134c00883130282 0x16740f183f10a9a 0x50412685eb0cee 0xbe07180110626) (w 0x1fd40dd84550f79 0x1c1448e877909ce 0x1e443c7878d132e 0x594017887d0bea)) (q (w 0x19dc309847f046e 0xbe0a480030bd6 0x38e18981f102e5 0x4ee59c89e31b15) (w 0x1c42af8a5310fe 0x5d400d80d9021a 0x4f409c808502b2 0x1bcc382831301c6))) (q (q (w 0x17d43c389190f22 0x2a141af807081c7 0x5bc0428101132e 0x1e3c48e831302e6) (w 0xa6443541018bea 0xdc086823100e2 0x4e4042815902ea 0x38c1898101027a)) (q (w 0x362c4798d52806f 0x5c40dd80d900e2 0x4412681f10736 0xc4c2f584b10c26) (w 0x4066d2817c81c7 0x1c45298de110f5 0x4a408080718376 0x1bcc382861301c6)))) (q (q (q (w 0x24743c389190f22 0x17d43c687790f1e 0x17ac258803700aa 0x21c159823081c7) (w 0x4412681e30736 0x21ea080c3130c26 0x5f45e88a8508aa 0x24743c887050c26)) (q (w 0x17d43c687790f1e 0xc080812900e2 0x24643c886f30292 0xdc07185f50f0e) (w 0xbc01bc0550962 0xc32017c5eb0cee 0x95c19680718352 0x38e0d88141086a))) (q (q (w 0x40609c81030385 0xb140d883fd0a39 0x116c08983f48207 0x44e0d881010386) (w 0x56409cc1e50359 0x40c089813d02ae 0xb1407184b10202 0x19dc008802f0362)) (q (w 0x1f4113402f8bd6 0x1a142bf40e38402 0x2edc749410193aa 0x9bc6f88187190e) (w 0x1e3c48e87910e0a 0x40e2fa878d0ef2 0x37d209ec6130c3e 0x129436e8157876e))))) (q (q (q (q (w 0x14dc64385090a1e 0x216c3ea80211962 0x17d43c7891d14d6 0x12dc09ec61f027a) (w 0x147c72a41658bd6 0x1a14343857f0bba 0x321c03480dd0d7e 0x2fcc4c18cb10a6e)) (q (w 0x1c14081885b0faa 0x1de43c7891d0f22 0x6400d85f50f1a 0x8dc0b281038252) (w 0x19dc309861f08fe 0x21ea0b2c02f0bd6 0x2f4434d885f056e 0x1de40b281698246))) (q (q (w 0x17ac33b85f50f1a 0x51419d402f805e 0x1c20b2c2c70402 0xc62038c2c705de) (w 0x74418181fd065a 0xbc16382c500e2 0xbe00885eb0cee 0x37c41508bb70825)) (q (w 0xc430838f067e 0x8f477583730292 0x1e443c7891d0e0a 0x25c21641758bea) (w 0x1ee400b80870376 0xa643f882430312 0x21841c781750696 0xdcc2fa87910e0a)))) (q (q (q (w 0x93411e82411dd6 0x32c00883130282 0xdc23f8237005e 0x1b842bf40378bd6) (w 0x12ec2b48373190e 0x1c1465889970a12 0x1e3c48e8df10f22 0x139407c40978bea)) (q (w 0x52400180968197 0x25f446740f98282 0x321c1c88245181e 0xc07c8885069a) (w 0x504126824f0292 0x1e4438280110626 0x1e3c48e878711ae 0x8dc01b802f0bea))) (q (q (w 0x2a1443d40f988fe 0x24740a480030196 0x235c3df85ed0f1e 0x3e417185ed0f0e) (w 0xd9c18c4037806e 0x6c401780f98022 0x5040894175806e 0x1a6c43d4113806e)) (q (w 0x44c0c3c0bf02fb 0xde01b817502ba 0x184c30f81030279 0x231406587e08207) (w 0x1ad40e480970252 0x17d43c389190f22 0x303c1bc80aa812f 0x216c4be8d650186)))))))) (q (q (q (q (q (q (w 0x1bcc3828097110a 0x24743c388d70f22 0x8dc08185f50f1e 0x17ac25b802f08fe) (w 0x1de40b44097806e 0x21ea081c5f50f1a 0xb8c34d885f0196 0x1e343bc8bd10206)) (q (w 0xde01b80970bea 0xcda04bc2c701f1 0x1ad410c88730096 0x12e3c7891d0f22) (w 0x2e5c065c73f07c9 0x25f46438c0f0a1e 0x12c442885b1962 0x1e443c78705123a))) (q (q (w 0x11fc11b80970bea 0xb8a025c02f006e 0xdc04b804b030e 0x117c00f402f805e) (w 0x16a41dc403781ca 0x25e12986f88097 0x1dc2072c33912b1 0x6c400440f98b26)) (q (w 0x40e2ea8cc88013 0x260c153806f13a9 0x44e430879316da 0x3b44ea8ae5154d) (w 0xdd41bc80c301ba 0x1e4437987050226 0x44e2f7878711ae 0x136427486230269)))) (q (q (q (w 0x104c0658390826b 0x1b842bf837906ea 0x1e443828df1190e 0x2edc3c389190392) (w 0xcb209ec78f123a 0x6418183cd03fa 0xb1c038885d03a2 0x164c3154071858a)) (q (w 0x5a672982af155a 0x139448c88d714f9 0xc04143822682eb 0xc4c2b2801c830f) (w 0x14ec23782030282 0x4f42f641898986 0x11fc0d8c2370353 0x74400a80888393))) (q (q (w 0x2c340dc853b07a6 0x6a200ac2030986 0x17c00e83130fb6 0x130c586816116a2) (w 0xada044c2030a76 0x2bbc0f0885f1116 0x22601781c90112 0xba0d4cb6b0b89)) (q (w 0x22604481b984ea 0x221401780110029 0x13a406541c98112 0x1e4c1ba84bb0a32) (w 0x7964308cb1132e 0xd34044885b10fe 0x226044817d0392 0x58402b805f0039))))) (q (q (q (q (w 0x80c29d84c3161a 0xd34089886080af 0x22604481b880bf 0x8f41c18e291bb5) (w 0x19bc59282fe8227 0x44e0898309060a 0x16442ce849d0b89 0xf0464d41618c26)) (q (w 0x7262f081128373 0x19bc18582910419 0x1a6c0d8408b8116 0x5044b283048363) (w 0x1c1415582c505d2 0x6c404485f50f22 0x9741bc823a83e3 0xc9433785a50b8e))) (q (q (w 0xaac4ec838f06e6 0x1e343bc87910e0a 0x1e343bc888d0bea 0x184c0d880890bea) (w 0x16fc1398196841b 0x171c2c8864303ce 0xd041b9866f0b4a 0x27641a7838f067a)) (q (w 0xaac106818f1ada 0x1e3c48e87910e0a 0x2242fa878d0ef2 0x135410a420d8c26) (w 0x1e3c48e85eb0a62 0x1e4438289d9067a 0x856284840d0bea 0x3172106c089041a)))) (q (q (q (w 0x172c2d48219976e 0x1f8444d88731be2 0x24743bc888d041a 0x1e443c7878d0d6a) (w 0x7c404482ab0bea 0x37c46438218841b 0x24743c886b50433 0x228c43985f50f1e)) (q (w 0x164441786428463 0xdcc24f85a50b8e 0x8344ec838f067a 0x1de43c887050556) (w 0x184c04485f50f1a 0x1f82106c089042a 0x2240f8820d0462 0x247410c40bf817e))) (q (q (w 0x64e0d2819283e3 0x1f5a066c3730199 0xaac4ca80cd0432 0x1ad43c7891d10be) (w 0x1a6c44585ed0f22 0x2fe05f81b10112 0x364a066cdd70425 0x1e3448e87791282)) (q (w 0x22415585f50f1e 0x69605f88850c26 0x6820d8c97d0155 0xb140a28019033a) (w 0x7cc0668bb08343 0x294436181a10616 0x1b6c162838f06e6 0xcf41a683510e0a)))))) (q (q (q (q (w 0x3946c98791031e 0x2fc155887f0bea 0x1662044c1a50112 0x2240be40cd87c2) (w 0x321c3704089817e 0x133a05fcbb71be2 0x2fc37140e58282 0xd145ef40bf86ea)) (q (w 0x30c13b81b082fb 0x30e43083750f26 0x194a055c3750155 0x1ad45ea8c8712fa) (w 0x1e3c48e822f0f22 0x6863c8807716fe 0x45c31c813f04c5 0x392209fc4ab084a))) (q (q (w 0x259c3378bb30b4a 0x12ec309861f06e6 0x55c55641a58a12 0x55e09489e1094e) (w 0x20e03e808302b1 0x1b7400c8c611be9 0x113c22e818f0236 0x43a0d8c47f046e)) (q (w 0x6c43e38d6d0696 0xc23f823701b2 0x62c253410f8c6e 0x300c1d283d7076e) (w 0x1bcc382844f021e 0x1e3c48e8a6b0f22 0x135465884bb0bea 0x22430f8c87132e)))) (q (q (q (w 0x1c42fa878f123a 0xc4c295410f8022 0x1de409a418b8956 0x7943c683510686) (w 0x1f643f085ed132e 0x8dc0448637021e 0x43e049800308fe 0x55c2bf89e7029d)) (q (w 0x1614034806f034a 0x1c6465885370976 0x1ad43828089089e 0x1e343bc8a6b0f22) (w 0x17d43c7891d190e 0x164467a81ec826b 0x129c15c80830032 0x113c21885bd055a))) (q (q (w 0x7b62d286130022 0x20c04c828b0179 0x7b413080170b7e 0x8dc09a40839b7e) (w 0x43c008807108fe 0xa9c72a857e80e3 0x173435f86850133 0x1b740a783ff01ba)) (q (w 0x321c02f815709f2 0x1ad4382847f046e 0x1e343bc8a6b0f22 0x14dc65884bb0e32) (w 0x1bc034878f123a 0x117405ec5f50b0a 0x9ac089089e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15089819494550180372486),(1,548888),(2,117658012811350),(3,8117274541696071303301),(4,963854438668599336),(5,2040039),(6,8043753310768690602117),(8,163),(9,1139532216055480455),(10,9408979015305618800680),(11,14631420108),(12,14429642884),(14,8560118003802200670248),(15,15090913870360015446034),(16,4464589483685653487641),(18,15384854802590412783621),(20,26391030702085),(21,8052958443916356020440079561826310),(23,1148544363044741160),(24,855785094337577092),(25,96718751519598848607010869),(26,238054401056788),(27,123624766538589685598822421),(28,306273914470965265),(29,1121514519010517044),(30,66527366266927),(32,1148544363515281623),(34,136903425990740),(35,138552693456989),(36,1288081174635429895),(37,1860043277261725710),(39,860271100101074968),(40,12013690932),(41,104465953792135),(42,126458199482470),(43,1148544912935288872),(44,1842040974185308206),(45,11807303344999421419545),(46,56631157776406),(47,4612231012260845625369),(48,1589839391495528468),(51,544992185599803414),(56,77078356088883881435930664),(57,8523368657784918917252),(61,9297848144166682435708),(62,79723788034088),(63,84121834545192),(64,562982942327152660),(65,33617381348029050449003016454909510755042278383656),(66,84122438541352),(67,84122371432488),(68,17114497145),(69,5172633488472244526774694624542761),(70,1135044010865295384),(71,8486470636347233214504),(72,229253879316557),(73,1826937),(74,202318663180329),(75,24696561709),(76,14906752812938730840113),(77,999917324843769927),(78,8523259933),(80,16979255381),(84,1589839394113216572),(85,106389383178140853591195692),(86,139104932773974),(88,3514460),(89,837764099899408424),(90,959348643239198744),(91,1139508573870653492),(92,53171695959886790715772456505453125661),(93,115465624614849587759079507),(94,623988883115866044611300859929),(95,106389383218673250237530156),(96,9297843628468399939605),(97,63145470000338706393904779438506606645),(100,75263602223833238027272324),(101,32039854985043497655418929),(102,1639378441399296044),(103,50579212779540),(104,12818784304),(105,136901949571124),(106,1144053407936053374),(107,270238519308501000),(112,959348643239854132),(113,6789194542829217570856),(114,118210251923508),(115,86321663098932),(117,9298118361792853803060),(121,269902968419197943425664499761),(122,1711436586065502237),(124,309518561534693502997133475884),(125,69825901346864),(126,10134282327),(127,1589817401732931613),(128,53171269930238727069423392065815887876),(129,196819494264911),(131,86321663205428),(133,117107988783156),(135,9408875423711787024408),(137,5172633488472244598832289065222294),(139,117108257234996),(140,86321663090740),(142,227056064061519),(143,117107988668468),(144,1153061707239350462),(145,1139528367697231896),(146,84122774044758),(147,20941962460332596501796123920896836154599708100538043229044757),(154,77078319159363082398375961),(156,6789203541231573303336),(157,6491133676271224084736272620486660),(158,207265056071733),(159,77682818931132251730288692),(163,972895731105210393),(165,1040432),(166,1148557009912299708),(168,1261037034399776773),(172,9798992004),(173,1121513415740956817),(174,138548733771828),(175,1022615853111144877463259627542),(176,13577952195259336999074),(177,1148557009911824436),(178,118206560108584),(180,980563363679048014214071861308),(186,1878069769794977812),(190,1711436584052023349),(191,1927610466415919174),(192,1139532215585316948),(193,66498779337617298539855896),(194,15975443368365374251028),(195,472950223541132554774550478888),(196,127008022667304),(197,8486470664937018695720),(198,11073388584),(201,801735851965055028),(203,4575283464424686731308),(204,13577943185310162059305),(206,671110017394835484),(207,118211795427449),(208,113945870662115075046055961),(209,1139547059529613432),(210,33617660110068614650819151555099945279860399718404),(211,1711436585125978165),(212,13577952193609062662252),(214,828760198978109492),(215,186922815889428),(216,446487355838399770177101386847816405073986),(218,15828567481418280091673),(220,180326819504135),(222,103372308125947652242915350),(224,5839118358),(225,101165137297460),(226,136901949448244),(227,8389001245),(228,5172583968452563177381713262428310),(229,1044962119492427926),(230,56631023239215),(231,1878128596351623221),(232,17114325164),(233,69825297244222),(236,3434484919870058033868481706730741713162354694),(237,1315075283132653572),(238,1315079681447600132),(239,104465953898548),(240,8322211925),(241,11611185192),(242,563016480988872764),(243,121510263644316),(244,127007888285736),(245,11611185204),(247,11074052148),(248,129667624807778550511116313),(250,2150190453584585897409895756611588),(251,1333122117772058631),(252,102763675765575525170003988),(253,972894631258988692),(254,11745419304),(255,6174507049),(256,11208286248),(257,15503515688),(258,127004801294376),(260,1121517267924459716),(261,68725785714748),(263,1116994422614433833),(264,7261357683377394186456381132324908),(269,50583239565341),(270,828760199582089268),(271,38085258954455229361668140),(272,8117535783463834329221),(273,126457663250599),(274,139649050722388),(275,6789194543930004275240),(276,8560118009300832780328),(277,9408956492909435781240),(278,8560118003803140194344),(279,23623344219),(281,1819630179841818677),(282,69825901346908),(283,876630),(284,13578415994544176554031),(287,846777896961998900),(290,208915598630972),(291,117657945710616),(292,626472621212241802047096029268),(293,8523395679932774555780),(294,9408668234492180348968),(296,16711622708),(298,846774597487591476),(301,633902378470289150823752196309),(303,69827377684540),(306,986407079945412756),(307,7139715221655096456068245295218716),(308,9408960992110882447510),(309,9408979025201693687970),(310,68725584355398),(314,1892404),(316,14611406631726754660418),(317,846777896022474804),(319,24696447015),(320,8523825244),(321,8523368657784918974599),(322,633902378470203583528598470709),(323,105016045478050),(324,117108256440360),(327,1139537709519003701),(329,11807051197846651215896),(330,4464526443736700723220),(331,8523669598),(333,8388943901),(334,262463237744553761984097697801),(335,38387453533884038771023913),(338,14905541226990418763829),(343,1711436583985127484),(344,97318524297256),(345,97318390079528),(346,38388006958742391747002426),(348,76473782525628771802038429),(349,15973802024),(352,13909844948905871351833),(353,119996218070699937080950789),(354,1466420),(355,12415565864),(358,68725181423645),(359,896305396557455412),(360,50580286545942),(364,572017632124567614),(365,37782326446705681499455508),(367,126034427818946618084982790),(368,4685968442364458082324),(369,138552828133500),(370,117108525670534),(371,9298127371192272715900),(372,12416393268),(373,1787965337627713545),(374,139100905775156),(376,279255616047169556),(377,636377652720728908618011975732),(378,139103053717710),(379,572007735915692052),(380,1148538315999994006),(381,7896161295393939169305),(382,119996218070699937080983573),(390,103366442385460),(391,136901815468084),(392,851275997957562420),(393,12416393256),(394,16711622696),(396,12616892456),(397,136901613223976),(398,136900204724276),(399,136901614051368),(400,968391028141760564),(401,1771072099553237975047),(404,963853893275656326),(405,1135033558458400855),(406,1139514621251829812),(407,5172638436000903108288948598915220),(408,12013584516),(409,117658214146076),(410,136904768684084),(411,138546787024920),(412,116558702551133),(413,101166211055668),(419,56627600498708),(426,11363433064927097757716),(427,9187442423491420397620),(429,1711436584051908637),(430,108209708004949294739423255),(432,69827377815612),(433,117658012532788),(434,1143998428059172916),(436,9408807846080628858932),(438,860291444220592181),(439,193522435809309),(440,69827377815644),(447,5152304032915601240192936613838983),(448,140754199969832),(451,1540278906820091926),(452,60480387776560),(457,1540298698364862486),(459,12102523347359526191174),(460,6896712543703496560642099014475796),(462,9335174017465445949646),(463,136903425425432),(464,828752501658509364),(465,7932928701997742456968),(469,118209245290548),(471,9150233644881674731545),(472,9150553418602596302968),(473,8486475169637701173382),(474,972895731307413637),(479,51682885181447),(481,116556286296088),(482,262474421489161483201370275844),(483,12102532341912853659716),(484,990910129816969349),(485,968389376726081561),(488,216195324652494868),(490,6896712543703496560642099014705177),(492,50580286545940),(493,9150274192675242442804),(495,1144040759658995740),(498,15053020595190753755202),(500,15238334719805694337064),(501,136903627317395),(502,16712015912),(503,117108525670452),(505,101166815035444),(507,202317388111951),(512,6174523409),(513,828760197904244788),(514,68727664508957),(515,69827377815629),(516,7600851279873414643848),(517,270242368672964630),(518,140202699579596),(519,959348643239198748),(520,101166680875060),(522,828760198508224564),(523,1153058408234164276),(526,136901614051380),(527,855785096216633384),(529,101165002293288),(530,990910129816936500),(531,1121513416210751540),(532,4612240021110173220910),(537,1153060607123234868),(540,10268745780),(541,1531271707766267929),(542,1139537163924963430),(543,15053020596840490975298),(547,9372085469422899396632),(550,2883805),(552,139098758258740),(556,127006881923112),(557,91269733990452),(560,1148557009912053934),(562,9408956454422031826996),(563,193520355434581),(564,9334737104521325355032),(565,11806605326642215026729),(566,10883889788148015767558),(568,968382232652865668),(569,140754200231988),(572,5756068781163868618805),(574,117110606078004),(576,702645114753835061),(577,959367887646138420),(581,950360687451996212),(582,1878068120661958733),(583,1153058408301273140),(584,116556286443604),(587,51682885672980),(588,130870905923712122792460341),(589,139653479858239),(591,1148548762367148222),(606,140754200223897),(608,202316515500080),(609,15638257704),(610,136903694426152),(611,9187478468785342161058),(612,5497692734500429537321),(613,9371918885175290282134),(614,136903627317288),(616,990910679572750469),(622,136347495743540),(623,1121523864994226216),(624,1002834193910409017964586123268),(631,968371787560853544),(632,136353804419100),(635,6789194547777019895848),(637,15054128501041931132994),(638,10268893316),(641,7969822190145161461892),(642,124830114099704672834740264),(643,15384998935372755279892),(656,65289927187891973445066884),(657,968378385838432296),(661,69521204589672050697109657),(672,175926021627949),(674,65289927187891973445066902),(675,77078208451877048350351510),(677,9408960992660772241561),(681,65289853400911829846237224),(682,4665489063319903932123921270374453),(685,136904768684072),(686,76775017766280458648797332),(688,1121515068766494772),(689,534855084593230300673674985604),(690,8523364120095532040232),(691,8486470648991214256169),(693,15503769640),(694,574461306762596789910957735976),(703,1819630178432172085),(706,13909844948905871220744),(710,21476401212),(715,66524010586141),(763,66526292287513),(791,136904768659609),(795,122060220833945),(798,1139529467276009619),(802,1139547061006074044),(805,6308724777),(812,2150158270771006118223683747127300),(828,1751936540138848260),(830,1769950938648330244),(832,8523669552),(833,1751958533056086060),(834,1823994134176776196),(835,1842008532686258180),(841,21542830128),(845,991319),(847,3318031),(849,990912329042010308),(855,62266173671216612128178312),(857,3514649),(858,3547417),(859,1116971880478900286),(862,3547421),(863,1787965337627672585),(864,3547423),(866,3252517),(869,3252519),(871,487302462251557303297562401978346656563206),(874,37480722203628425615786028),(875,1771072098453726347272),(877,3547433),(878,2515281262251981731506388558430236),(880,14942340130748496445506),(881,1819512527466643500),(882,1842030525603495980),(883,3252549),(889,3547445),(890,3318087),(898,3547457),(899,3318109),(901,46733740654612),(908,991299),(914,18790686727),(920,1148557009912266936),(921,1787965337157812228),(923,47834460495901),(925,3449175),(931,684627416702812184),(941,8597155632980245651604),(944,3481959),(952,33551491928950896100589612),(956,3481969),(965,6912925734),(969,8120664112),(972,2629724),(974,463921344993206340),(975,3121259),(979,71946615370702779726509971208621162502),(985,3800421121490753363990),(991,208915598762037),(1000,15975119085003753037832),(1001,1117012568181407864),(1011,1040505),(1015,4462664967282427803512542579458180),(1020,954846144130785364),(1031,1116976830361927800),(1036,1044959372592316565),(1042,1148557008368713906),(1046,1324083581899038729),(1065,1824032070549258244),(1070,9408668237791386419350),(1072,8120680508),(1074,8523817020),(1077,66524010643485),(1080,1116972980930379896),(1088,32039855025580842439712786),(1099,238713322185367572),(1104,32040297616812779986280454),(1112,1540287703718486098),(1114,626473226892776360600414953525),(1116,51678724407316),(1122,1261054628464893974),(1124,56630687637529),(1126,188022327394329),(1129,3383639),(1131,3416445),(1135,1153061709319880894),(1140,37782953658532082238308398),(1141,5838675988),(1142,5756068766866458976280),(1144,77380587629354832205881492),(1147,270242367599198228),(1148,3383679),(1151,1387154318519672857),(1152,1148557009912430812),(1159,28412966764657727445843988),(1161,69827176489054),(1164,3416405),(1165,37385073246216),(1166,3514721),(1170,139652943814862),(1173,1540282755445891091),(1176,188022595969049),(1178,28723101744),(1179,1116971880478351369),(1188,139652339056761),(1190,8120942684),(1191,3375198),(1192,262470492037476332793191841836),(1197,990910129816895621),(1200,3407964),(1202,21476401200),(1205,6308741168),(1208,3416373),(1214,23623344205),(1217,66522131382292),(1218,50583239688212),(1219,3514709),(1221,11363577184513824161817),(1227,991324),(1229,3383655),(1230,69825095966782),(1231,116010826121366),(1234,572025879065772080),(1240,544961945942655001),(1243,3449161),(1247,572025878461456413),(1249,17047404639),(1251,563000534983155748),(1253,279256163923705876),(1254,562974695184695304),(1258,32038969473756370248589316),(1260,21475328041),(1264,1787965337627713540),(1268,6308806664),(1269,2883711),(1270,9371905340287721914396),(1272,1153061709319880926),(1273,1540287703248683030),(1275,1153061709319626942),(1276,175926021685265),(1278,262470492258846274375257702404),(1282,3449129),(1286,6308806724),(1287,7382745136),(1292,68727664771132),(1294,11990861078954968186946),(1297,315265719287840776),(1299,193536058826760),(1305,66523205148692),(1307,463922444840394834),(1313,38484584857608),(1314,153935184863237),(1320,213862125658156),(1324,8523368657784918950023),(1330,5838962729),(1333,3514697),(1335,15054200538293124767792),(1337,6896328783197754171519024765239302),(1340,50579212763144),(1341,3539036),(1343,153941761531924),(1346,2883671),(1347,1153058408234655928),(1353,1333091880732508185),(1356,180324604911641),(1361,15385147558008749203476),(1363,1783483730447679532),(1366,14610298737421724516418),(1371,7382859870),(1372,7248511024),(1373,6174588936),(1378,4612163446721562877977),(1384,1139548159443574941),(1388,1720444882952806479),(1389,186922681647181),(1390,153934379556884),(1391,8523726910),(1395,3394583760612538630164),(1397,111225750692521606310887490),(1398,38484584873992),(1399,68725181423641),(1401,3449113),(1403,15237506057473788264470),(1404,279249566853939220),(1405,153937466564628),(1409,193522570068047),(1411,12544348966810663755796),(1413,17047216301),(1420,1117010915222388856),(1421,77380661434351572665778333),(1424,860279341270245384),(1425,109413756452999),(1428,1860043277261791270),(1430,22079701040),(1432,118209849376915),(1433,13209409119247152169047),(1436,1441321209106374676),(1438,7969822190145161576581),(1440,572025880273715260),(1442,544992186069606422),(1443,572025880273731646),(1446,1035944471051493460),(1447,1035945576267300947),(1450,56631157776409),(1461,1148555358832672879),(1464,4686036001304657494064),(1470,954848893111279751),(1473,9371648620261259255829),(1475,210015244755031),(1476,8523817008),(1480,9482774994399584895126),(1482,270245118056202276),(1483,792319407985621443576091656240),(1485,1819512527466668073),(1492,237503034941488),(1493,96725430024618897746141209),(1494,14647975849154721423385),(1495,38387305910391853193617452),(1505,207993875794555024665588318212),(1509,13577956699959549460590),(1512,3014763),(1521,8117535783456384163848),(1523,977398225181523992),(1525,208915598639163),(1527,1333091880732368901),(1532,1121515609998917656),(1533,9150292209824074612856),(1537,990910129817288852),(1540,23623360591),(1541,1040444),(1543,21475860539),(1549,21475229743),(1550,8523817001),(1560,999917329072046230),(1564,9335169515514481582200),(1572,69827377725500),(1574,14610393321811133169730),(1575,1121517267924459668),(1580,193522435866709),(1586,51679798173718),(1587,51678724390920),(1593,423388948212629524),(1600,972894631259168916),(1602,2687043),(1603,2883663),(1604,119861063303365),(1607,563016480049487932),(1614,101166210342935),(1616,572025879401390172),(1620,56631157776392),(1624,991326),(1627,4685896379820604104724),(1631,7248510993),(1633,1035946126090641542),(1636,196819494387791),(1639,7382728752),(1641,4612109407375734571030),(1642,8120721449),(1643,68726725247036),(1647,59377789141040),(1651,972895731307823254),(1655,5838807065),(1662,77380661294714143345311906),(1665,972895731307823239),(1667,8389238844),(1670,990910679573217413),(1674,1531270607113789465),(1676,180324470693913),(1678,140754200207513),(1685,1144050653183541301),(1687,972895731106570390),(1688,954848886466486293),(1692,9408879927867479834831),(1699,972895731106242695),(1707,9335025395928627650713),(1708,1139528917520195737),(1711,24696963089),(1714,175930249560117),(1715,8523669571),(1717,24696963113),(1718,23622950941),(1721,56631157776451),(1722,69826371108926),(1733,175926021627933),(1746,13578389044424063524881),(1748,1878069769795043388),(1749,981897982155882520),(1762,8523595793),(1763,14610298740171107565634),(1770,23623344157),(1774,1261037035473543173),(1776,6912925718),(1779,1540300897388216345),(1781,13209409048328652177495),(1786,180326148710470),(1792,21475328045),(1793,8523825255),(1796,180326819881028),(1799,1612356293946564646),(1800,544759509646401568347849367685),(1802,963883583310864535),(1804,1333091880732491801),(1805,1387137825308483604),(1806,15089733919008555704326),(1811,32039855016569794759639046),(1815,1842030525804879918),(1816,544964693916327958),(1817,8523849781),(1821,8523669591),(1825,1720444885033345118),(1834,217710416355372),(1838,911161348935213191654696943660),(1852,1711436585126035509),(1855,1819512527668027438),(1858,1153061707239112815),(1862,10134478935),(1864,262470492037476332793527386156),(1867,1387207101520511029),(1868,391851654045311001),(1878,1144000075715551317),(1899,9371990951566763212966),(1901,9150287705672744869909),(1902,140754200232089),(1904,3375191),(1913,1153060609606656157),(1914,1121479878622183448),(1916,51679798173716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2609013 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c07584ed0309 0x59467e821d01b2 0x22409a82c5058e 0x1c433b85f50f22) (w 0x24c08780110bd6 0x406095810080e3 0x1bcc3828b391306 0x1bc087c5f50f22)) (q (w 0x1ad44c18155025e 0x161209ac5f50f22 0x4e20abc089089e 0x4e600c82c5058e) (w 0x54c4be80dd0cb1 0x24744c1822f190e 0x1e4435a81510f1e 0x72418241518bea))) (q (q (w 0x42460141538022 0xf3c1eb8159074a 0x113c00c84a7076e 0xc2c1e783308213) (w 0x6161018019094e 0x18dc03880150fc1 0x7920e4c0110112 0xc23f8237069a)) (q (w 0x5403841c98392 0x113c22e80bd0022 0x265a00ac1c90112 0x17d43c7891d04ce) (w 0x56408f8138817b 0xb1c0b28b310676 0x22403880150406 0x92c08a83b4802b)))) (q (q (q (w 0x1694068866e80e3 0x1f8430982ab1ad6 0x18dc2fa878d0ef2 0x113c16080150112) (w 0x34600a80890bea 0x542fa807702ad 0xe3c1bc8058823f 0xf943708b9b0f26)) (q (w 0x1c141178c0f190e 0x1e3c48e897d0f22 0x55e11b81398be6 0x344001801508fe) (w 0x4540ac4015823e 0x456101830881a3 0x5208fcc891805 0x6401840158126))) (q (q (w 0x9f40fa88a08063 0xe3c5f7832504b2 0xaac4ec8a931c32 0x4f444340939466) (w 0x2f4400a8cb10a36 0x7262fa878d0ef2 0x4f20f2cead110d 0x221c2f68015114e)) (q (w 0x7b618983a2827b 0x1732106c09d0fe1 0x2fc3a98779032e 0xde41ba84e309ca) (w 0x9ac24a8730832f 0x85600881410fbe 0x191408985a10455 0x184c184820308c2))))) (q (q (q (q (w 0x44e008824d047a 0x85410ccad10499 0x13343f142158c26 0x267c2a3421d915a) (w 0x5c408681590402 0x12b41f58141010a 0x8560088214845f 0x8c618a83130fbd)) (q (w 0xafc1784215842a 0x319c17588b88477 0xa840658aa70a32 0x86211ec4e309ae) (w 0x866008861309aa 0x4a457c82a70479 0x3c411d886f0432 0xdac24a824c8433))) (q (q (w 0x864135814d0e62 0x6d210cc01109aa 0x6d637f870315e6 0x6d41c785410479) (w 0x86418a886f047b 0x44a10cc0f10476 0x44e008824d06d6 0x3c40da8b39017d)) (q (w 0x1d64356897106f2 0x3c4462870b0d6a 0x1bcc59c89d4817f 0x1d64037886f0e0a) (w 0x44c29a8c67062a 0xdcc05f81290366 0x135410a80f10432 0x3c411d823c836b)))) (q (q (q (w 0x2ca10cc877042b 0xc14184824f0592 0x6c05f812913aa 0x8641b985230062) (w 0x22b443b8315043a 0x1032059c011036a 0x9ac33886131de6 0x11fc11b80b2836b)) (q (w 0x93412789d48167 0x148c01881290036 0x4410a8373017e 0x6c11787e08037) (w 0x22ac4578873062a 0x11fc11b84e50166 0xc628b81d28037 0x5fa059cd6710c5))) (q (q (w 0x145c1dd84fb123a 0x2fe15380cb0dca 0x2fc5d48499141d 0x2fe1bd83770b4e) (w 0x1d4406589b71909 0x52c29a8031067e 0x135c28d837d1816 0x6c23f823709c6)) (q (w 0x1c143798b3882ff 0x145c2d88d7483a7 0x8762f086428433 0x6d2117c7591811) (w 0x8dc10a41b58022 0x8ee49b8be2842b 0xde45288e2f1c01 0x321c3ac87050afe)))))) (q (q (q (q (q (w 0x13d43a187490e0e 0x227c0c7861f0dba 0x30c211ec17f10de 0xedc601895b08e2) (w 0xf8426a8df50362 0x58445a41b18022 0x29ac382877d0716 0x21bc30f81b10e36)) (q (w 0x441fc822b0c26 0xdcc3be81a882c3 0x187c0d8816114d6 0x8ac1ff861310de) (w 0x220c456823d07f2 0x1f4204416182fe 0xb940cd82b1014e 0x166c08f86450572))) (q (q (w 0x44441861307ce 0x20e2158082814f 0x6dc34f82a10149 0xdcc2bf838f0092) (w 0x8ac00b80830cde 0x1c14309889f014e 0x1d4c3bc87590d82 0x1f7c11d80af0a6a)) (q (w 0x2ada024c8831ab2 0x22d4150821f0b22 0xe2c1c78541067e 0x1d6438288ad0c26) (w 0x124c03940838a6a 0xc2c2f282cb0ae6 0x80c0c280190cb6 0x5c2db849e80e7)))) (q (q (q (w 0x2c6c03982490456 0x1242a8808306e6 0x4444188ad089e 0xf8c25c84bb097e) (w 0x1260bf84d502c2 0x1ce44c85a715bd 0x8bc38387050465 0x1ca041c6dd09ea)) (q (w 0x26dc1e3407386fa 0x27ac15287510dea 0x1b741fd851b1816 0x227c0c7847f0062) (w 0x187c039855110de 0xc6024817f06fa 0x42403184370a59 0x46c0a283cf00fa))) (q (q (w 0x80c1d28c0305ca 0x26dc11986f5078e 0x1d643a888990e0a 0x183c29a823b1226) (w 0xc41f184b90a1a 0x1f7c44f84d508fe 0x191c0bf88831ab2 0x166c20640318092)) (q (w 0x44443890104d6 0x143430789128093 0x146c55b40638106 0x216c43f806307fe) (w 0x2d34248818f0c3e 0xc400584d50092 0xfb426f406382fe 0x1d6401a8ce680fb))))) (q (q (q (q (w 0xd65068535076e 0xc6018807d00c5 0x53a031cd2f1911 0x1ad40e98d8b13aa) (w 0x319c3ac806f0e0a 0x21bc44f85090a6a 0x4ec16e407d81d2 0x1d6403787050de6)) (q (w 0x3a41a5853518ce 0x23dc1ba80ca8107 0x9437e40a59396 0x6cc4f081ab0716) (w 0x20c28c8aad014a 0x3a41a5886f113e 0x963fd847f17ce 0x34341d882f900c5))) (q (q (w 0x1282031c44f08ea 0x18c3ef847900fa 0x22b40128d0d08ee 0x1fec04e844f0ff6) (w 0xa0c0ac40259106 0x9203ec44f020a 0x1fec27384eb09b6 0xdb2012c03109aa)) (q (w 0x19c420682850b42 0x2c480826b029a 0x2fc10a40838022 0x1fdc3fa84cd0f8e) (w 0x135c27384e30fda 0x20c0f2800b08fe 0x8340f240a589aa 0x9405284d50106)))) (q (q (q (w 0x12041d940a58062 0x313c68684cd08f2 0x2c052844f0952 0x9626a8031004a) (w 0x8c46618b231a05 0x11fc4418be70fbe 0x29617e89ca8063 0x29409582c313c1)) (q (w 0x2bcc48e8c87155a 0xd346b286ff0e06 0x1f7c0888182814b 0x2be227847f014f) (w 0xeec1fb86e7072d 0xe4415380cb1caa 0x1d4c38289b70ef2 0x2fe1ba87590ea2))) (q (q (w 0x32c2848e850711 0x46e643853511d2 0x21bc44f80bf1131 0x9c06e8852823f) (w 0xb5416b822102b2 0x32013c2bd0596 0x9c1858b19092a 0x36437822b0a4e)) (q (w 0x4840c282210fa5 0x106408f8203001a 0xe4415380cb0dc6 0x46c3ac87050de6) (w 0x22b41b9837906ea 0x21bc44f8c0b014a 0x220c057844f069a 0x9e2618548801b))))))) (q (q (q (q (q (q (w 0x13643fd86770019 0x22ac27284ed09d2 0x2a1a006c02509aa 0x2be18a80191722) (w 0x131c28484a90069 0x313c06c8209074a 0x2bc3f1411b8022 0x44468684c70236)) (q (w 0x12a462782e51a8e 0x46e7198011089e 0x6405782010765 0x12a40058c0b0ffe) (w 0x12a42278d0d0236 0x13b4008834d098e 0x13343f040af89aa 0xe9406c80af006a))) (q (q (w 0x8242548c4f0a12 0xd600884d5098e 0xd3405280bf0a69 0x23a43498b96815f) (w 0x14641bc83750196 0xf0c057c0af014a 0x21fc24884d909d2 0x3401a84e510b6)) (q (w 0xc541c040bf804a 0x6c28d82968237 0x226c01a8885008e 0x94006800b017e) (w 0x9fc06e81d8801b 0x5542e684c1009a 0x2bcc3bc83dd1526 0x1c044b889b7140a)))) (q (q (q (w 0x276432586fd0dfe 0x1dc1a682ab01ae 0x31946ee89d48037 0x25443ac85190d6a) (w 0x2941ba83790156 0x4a415e885c804b 0xa8c0eb840b172a 0x227c1a68025049e)) (q (w 0x440a4820f10de 0x1360eb89cc806b 0x11fc05380351a55 0xd644187fb089e) (w 0x313c06c85091df1 0x92052c011098e 0x21fc42d8077009a 0x13a426c8035014a))) (q (q (w 0x135400684e509da 0x1fd408887d8804b 0x2964f687e2809b 0x292053c2ab1349) (w 0x313c1d6840d1c66 0xf0c00884c70412 0x13a426c8035004a 0x3426a84e509da)) (q (w 0xd63e88758804b 0xaac03b8ef90a6a 0xffc5968d188157 0x146415586dd07f6) (w 0x227c00680ab0a1e 0x2ae22e802510de 0x22b405fc2ab0295 0x3ee15580fa823f))))) (q (q (q (q (w 0x3405580e9112d 0x276419e81988157 0x1acc3bc87030243 0x220c0788add0d62) (w 0x3401288ab0156 0x16a436a40ab89aa 0x1de41aa85cd1ad6 0x276437e870112e2)) (q (w 0x21bc09dc34b0556 0x22644558d590ff6 0x36403e84eb09b6 0x2f9c0c18d0d0ff6) (w 0x11fc441844f1ab2 0x94455800d09aa 0x1d3a0a5c0ab0fbe 0xd2419f82d3024e))) (q (q (w 0x11743258535067a 0x2ac3ef814b08be 0x2ae01288ab001a 0x438d806b0fa1) (w 0x2ac28c843f006e 0x52c155886f113e 0x1de40cc4037801a 0x192c29a833d0ea6)) (q (w 0x1de470d8e5c80d7 0xaac37e870112e2 0xe3c1bc8e2e8157 0x146421f80ab13b2) (w 0x21bc44f84d500d6 0x22ac15584e309ae 0x52c012800d006e 0x1de42d48d6a806f)))) (q (q (q (w 0x2272055c7010156 0x1346ac8083013a 0x142406c8ef90fb2 0x4400584c7189e) (w 0x12b418b8544824f 0x58605f889c8297 0x124427387f5036a 0x226c00684d5024e)) (q (w 0x49e01b800b004a 0x1a040bfc1b5110d 0x60e06c8c4f0556 0x22140c18d310785) (w 0x3426a80d9189e 0x60e0938037004a 0x4440c2c3470fc1 0x2920ccc885189e))) (q (q (w 0x5fc62781b5068e 0xaac340417f831e 0x13540cc817f0337 0x13ac26d813a82ff) (w 0x5fc43987fd0277 0x1ffc43b813a8333 0x66426a80830336 0x94006818302fe)) (q (w 0xb9a09dc127006e 0x6ec03d816d1c22 0xfac02080390f86 0x22bc25680d90016) (w 0x19cc76e407b89aa 0x304256807b0c8e 0x5040a5407b88be 0xe4060c7c50376)))))) (q (q (q (q (q (w 0x3c426a81b50fc6 0xa7a01cc07b08be 0x169c078800309c6 0xe60cd803880f7) (w 0x1fdc041807b1705 0x117426a8039008e 0x179c2a3403989ce 0x1ee25681410a96)) (q (w 0x52e01c88af030a 0x65a0bfc1b510ed 0x2ac4ec838f0692 0x138c26b847f046e) (w 0x13540a5817f0556 0x169c14f40398072 0x66c01c40ab89c6 0x20c05587fe8073))) (q (q (w 0xe402387ed0fee 0x135409d845d09ce 0x49c01b8025001a 0x961f6855a801b) (w 0x3e005800f0acd 0x2cf40a482310a41 0xde0a482310282 0x21f201ccb0b06d9)) (q (w 0x380a041c89b09ca 0x23b43ea40ab8c12 0x1fc102837e824f 0x4360868bfb0762) (w 0x33243b8823912a1 0x18342ca899b0ef2 0x1d343a985cf0c16 0x14dc6838a1919ae)))) (q (q (q (w 0xa7209dc86f113e 0x55413b8327018e 0x16c0ca8391019e 0x16e1a580e90716) (w 0x554021806f0201 0x1c1435a80cf03a6 0x227c43785370eb2 0x39fc70040c7801a)) (q (w 0x1ccc2bf83791caa 0x3b406e87250d0a 0x1d6438286b5018e 0x3444f886f0a6e) (w 0x33e1be82f6818f 0x14da063c0c70fbd 0xaac1ec8077006a 0x52e00883108203))) (q (q (w 0x1fba0bfc0110659 0x440b141838022 0x616008828682c7 0x9aa0cbc011059d) (w 0x441b441998022 0x6a600885628337 0x15b20c3c011030d 0x4412641ab8022)) (q (w 0x6c61d88d2e8023 0xcba0d9c1050109 0x1f60f483b100fa 0x2f9c29b80ff1105) (w 0x31c0a4800d08fe 0x14da0dbc34b036b 0x34bc00940ff81fe 0x220c2278cc300c6))))) (q (q (q (q (w 0x13ba009c0c70282 0x179469784a30446 0x78c231854d0882 0xe943a789190b3a) (w 0x4c07b89850a6e 0x340a083130022 0x27445681b7018e 0x6fc15984f68027)) (q (w 0x330c2a9807f0a06 0x220a0e9c3130282 0xc4c00881d3059a 0x6dc00988ab0282) (w 0x1fec063809d115a 0x1fec1a5800d03fe 0x18c69c82f48027 0x18e0638883089e))) (q (q (w 0x220c031844f00f9 0x27445681b501fe 0x1fec1a580c7001a 0x142403840638026) (w 0x1c0c441891d0a66 0xaac1c881b501fe 0x31c006801300c6 0x8d2009c7fb0696)) (q (w 0x3445680638a36 0x7e45fd40719132 0xf7203ec89f01b2 0x5ac03280850136) (w 0x3420c852900fa 0x31c25588830026 0x1d444db874f1232 0x1464051804a8137)))) (q (q (q (w 0x27c28c804a8147 0x26c48c86af00fa 0x4c006874f0e9a 0x21c0b584ab1106) (w 0x40c231404b818e 0x30e203ec0d900fa 0x26e0a981130a52 0x4c0dd82b30095)) (q (w 0xdcc04d404b818e 0x4c00688ab0802 0x26e06381410626 0xd345f5824511d1) (w 0x32fc05185ab0136 0x4402587c11abe 0x235c3bc81410626 0x14dc3a7874d0ea6))) (q (q (w 0x2264063886f001a 0x8ac31b401180e2 0x220c08880311902 0xc600980c70292) (w 0x266c047807d02e1 0x50418980371232 0xc429b874f0e9a 0x4c063800d0022)) (q (w 0x3952008c0711132 0xe3c0dc83490056 0x1c1448c89b713b2 0x16a43ac874f0ea2) (w 0x220c018cccf0a6e 0x227c437800d0956 0xde1558899018e 0x44431b81fb0455)))))))) (q (q (q (q (q (q (q (w 0x12e00980c71106 0x4415580370062 0x227c437800d00e2 0x2444a840119132) (w 0x8642e8874f0b66 0x14c416c8349067e 0x302c1be8281133a 0x1f4416f40318a36)) (q (w 0x1d643a783c10776 0x1d415485371576 0xf3c1028458806f 0x1f0428d8dc480e3) (w 0x1fc2b2407d8376 0x26e00880c70123 0x220c45680d9019d 0x4c03e81ed0956))) (q (q (w 0x22b404d800d018e 0x26c086816c813f 0x31c456809f00fa 0x2fea03ec0110026) (w 0x6ec35b407180e2 0x26e0068013018e 0x59c04d83730229 0x7b204dc011018e)) (q (w 0x31c009801100e2 0x31c00880910136 0x118c2208a5880e3 0x5c204dc0d917f6) (w 0x246404d83130122 0x31c00685370e9e 0x1c402580110026 0x4e063814100fa)))) (q (q (q (w 0x1a0c10f87670199 0xdd41bc834d0692 0x1d64382838f13b2 0x2fc29b8ccf1572) (w 0x227c006804b8556 0x4600980110aa2 0x169c009c51b05c1 0x1bcc35e805a80e3)) (q (w 0xe640198ad880b7 0x3324575403388c6 0x111401987d90b4e 0x1de423182370baa) (w 0x1ad448c899b11f2 0x1d3c3a687530e0a 0x261429b83a70eb2 0x18c43e40338166))) (q (q (w 0x44254800b001a 0xce078803280fb 0x1f6c00580310fb1 0x2c23f80b30066) (w 0x44006807d0c3e 0x118c08183d48067 0x1ad448c899b074e 0x1d643a7874d130a)) (q (w 0x229c443853701e2 0xcc03ec7e3113a 0x44254800b001a 0x21f405588848067) (w 0x111415a80128123 0x246446b84630c4a 0x14dc50c874f068a 0x2c44d860901e2))))) (q (q (q (q (w 0x1f82009c0f100e2 0x2cc00987d906e2 0x3400584a90122 0x288a009c0330022) (w 0xce1e0812f00d2 0x2c006801300f9 0xc2009c0110952 0x19c408d40318fb6)) (q (w 0x1d3c1a68aa280e3 0x1c603888850a6e 0x176436381db1315 0x1de423184e1012e) (w 0x1a437989190a0e 0xea43ac874f0ea6 0x261429b8a79072a 0x44254801300e2))) (q (q (w 0xcf45e54071801a 0xdcc4f8838b0b4a 0x1c143bc89f70a52 0x1243ac87530302) (w 0x12632386710a6e 0x173c66480f30721 0x39e46838a19048a 0x235c4cd817d069a)) (q (w 0x1d643a7874d0e0a 0x216c005887d0a6e 0x12444280f110fe 0x340388d3101e2) (w 0x12600980110952 0x4433882310701 0x1d3c1f681ce80e3 0x3403887e10a6e)))) (q (q (q (w 0x11fc0248bf90022 0xd2024c0130022 0x21f429b83470556 0x3c453c403580ee) (w 0x2c01ac077006a 0x1c144b288de80e3 0x14dc66787590b4a 0xa4a03ec6710556)) (q (w 0x1f401a80918f32 0x4c024800b0952 0x42009c011001a 0x51a01ac013004a) (w 0x19c412d4049889e 0x12403840978082 0x2c03187d88093 0x18c04b87e280c7))) (q (q (w 0x2dc2031c0490016 0xaac1a680a7175e 0x1f8c2038ca10b2a 0x2c3ec87db0006) (w 0x1c602480630fc2 0x5c10484ff0aa9 0x113c67382691912 0x132200bc00b0082)) (q (w 0x5c00c83b5069a 0x12403187e100e2 0x1f640018030802f 0x12400b87d50016) (w 0x5c03e87e2802f 0xd402480910092 0x4e0098011001a 0x5e00984cd0021)))))) (q (q (q (q (q (w 0xe4351853f0c85 0x355c1ce82f50bc2 0x339c69786731646 0x330c3178d1d0a56) (w 0x12b42278141062e 0x8dc02540318016 0xac626403588fe 0x6e42978b0315b6)) (q (w 0x23e44db891d0176 0x1ddc3be89191336 0xae04a87750ee6 0xdc01580c10ffd) (w 0x8dc022821b006a 0xc256847f0062 0x4400980170292 0x44009807b001a))) (q (q (w 0x21f4577889a801b 0x1ea439d8de68023 0x4e22185251c86 0x4ea00bc5a5156d) (w 0x3874487402b89da 0x4c41df81c107ca 0x21bc26c85150063 0x341c006888f113e)) (q (w 0x14ec0134035869a 0x271c66b81d50b22 0x22ac1a680350202 0x1f7c006888f051e) (w 0xfa43a640279132 0x1a146e385350d9a 0x4b4521806f0d7e 0x3a43d984eb0266)))) (q (q (q (w 0x378201ac3bd1d32 0xde006888f0262 0x9a01cc11d129d 0x1b5a013c7df006e) (w 0x16a450e40378252 0x1062e685cb072e 0x12629780a9146d 0x181c3108b6b0b91)) (q (w 0x3b8418985048097 0x223c71d88990a26 0x344568027023e 0x1c608280d080c7) (w 0x11b203ac0751951 0xfa44f4844b026e 0xef445881bd1c12 0x234c447851510de))) (q (q (w 0x1f402b889880fb 0x2a143a68751136e 0x34447831300c6 0x14543258027804e) (w 0x18e006888f0696 0x68c280851500d5 0x18c3fd800d111e 0xd345324063804e)) (q (w 0x9c03188ab00d7 0x22ba013c00d111e 0x2c448889b1c76 0x1f61ac840480c7) (w 0x24644989bf0fe5 0x1f6204dc0e911d5 0x2c04d809f9c76 0x1f8c5aa889c8147))))) (q (q (q (q (w 0x2b400589c30146 0x16a051c027001a 0x16e3ac87050d6a 0x2b400580a307bd) (w 0x2272051c027001a 0xd6427689bf0092 0x2c006809107be 0x1f43f940a9804e)) (q (w 0x2a2055c5130c12 0x9c00680631386 0x2ac04840638146 0xcaa048c8931122) (w 0x9c00585130152 0xf7a048c00d0122 0x14013800b013a 0xc1a04ec00d00c6))) (q (q (w 0x7cc37981711d2e 0x1e2c094875900ca 0x270c02e853513d2 0xef41a584af062e) (w 0xf7c04e889d01aa 0x18c00280270016 0x3cc0e64065801a 0x144430684290b26)) (q (w 0x13b4136807d19ae 0x22bc1de834b0152 0xf7c048889d114e 0xc03280270016) (w 0x340318149000a 0xd402d853680c7 0x2b404d8468806b 0x1e202dc027001a)))) (q (q (q (w 0x29bc34c89f90556 0x237c343867906e6 0x112c47f85a50046 0x22c46f58e090892) (w 0x234c4cd89b70ef2 0x1d4c02187050de6 0x27a43ac874d0ea2 0x14d46b9805d0072)) (q (w 0x16c1de834b0a2a 0x340138671015a 0x11340cc405b80c6 0x1740af85090e9a) (w 0x1761de86130ce2 0x2c3fa87c70262 0x16c013800d015a 0x1424325405b80c6))) (q (q (w 0x16c68e804480cb 0x2b405080630ce2 0x8e202dc027001a 0x1de466488e90ee2) (w 0x182c30685951336 0x341c3a687530b9e 0x13b429b807d19ae 0x217c444889106b2)) (q (w 0x18e013800b001a 0x3a427680610a6d 0x18600587d91136 0x20443988a30069) (w 0x155a01ac0e90696 0x1dc44cd877904fe 0x1d343a9851111d2 0x173c30685950b26))))))) (q (q (q (q (q (q (w 0x9b466b85370092 0x1f841ac84ed00fa 0x1841de80350006 0xd602d8063004e) (w 0x299401383ed0c5d 0x18c39b80450696 0xd6013803500b6 0x9fc36582ab1059)) (q (w 0x26dc3bc8aad0082 0x1d343a887531652 0x9b401c89e90a6a 0x12427484e5077a) (w 0x1fb43fb834d0a2a 0xd43f987f50ffa 0x16c013800b001a 0x4b43998278806b))) (q (q (w 0x1f5a01ccd6d0266 0x940134041800a 0x16e05688908093 0x8cc4958a450d09) (w 0x1d3438286b511a6 0x144c1df85350eb2 0xdcc00b88de80c3 0x14d43ac87050716)) (q (w 0x240419e85090b22 0x2274338814d0332 0x2c44a886300c2 0x22747468170802f) (w 0x12bc31e8731010a 0x5c3ec804d063e 0x63c005889b0a02 0x3402d8de1002f)))) (q (q (q (w 0x16c0988027006a 0x19f2031c027001a 0x1b24704844b0046 0x234c1f489b71162) (w 0x14d4021874d0ea2 0x1454011c3bd13d2 0x5c00180799bc2 0x18c013803500b6)) (q (w 0x8c6f04017801a 0x66419e80648047 0x218c030889d029a 0x186280800b112a) (w 0x184031c3bd1d31 0x9c006805b006a 0x18c44d4061802e 0x9c006805b0016))) (q (q (w 0x582030c01700c2 0x13425788f10ce2 0x63c013800b0fb2 0x322026c0350a02) (w 0x2942578d5709a2 0x14040c780270fc6 0x266c59988de80cb 0x337c3b9837311a6)) (q (w 0xcf428485910b9a 0x19c40a681991202 0x14040268e3b00ca 0xaac013805b006a) (w 0x1360068061002e 0x56c3e1851500e9 0x1343f0800b1136 0x16c01a801700c2))))) (q (q (q (q (w 0x35200bc00d004e 0x2c21e8e3b00ba 0x9c02d81e1110a 0x12cc0124035801a) (w 0x5c0988034809b 0xd6006802700b6 0x221401a80450245 0x9c02d81e1002e)) (q (w 0x143c0574017801a 0x2224445885f08ba 0x3468380270016 0x2ba01ac017069a) (w 0x222468380350416 0x9c005885f1116 0x3400b834d08ba 0x1efa02ec515006b))) (q (q (w 0x225401840618f3e 0xd4013800b10c6 0xd3402e820b1a0e 0x35cc0114031802e) (w 0xc601a805d0062 0x6c3e887a30489 0x1dc1a682ab068e 0x2224445885f002e)) (q (w 0x33bc00680270016 0x1454020401b8062 0x8a018c01b001a 0x2c3ec80238006) (w 0x12bc00680410062 0x1f6201ac01b004e 0x9c011800b098a 0xc4006801b0082)))) (q (q (q (w 0x29940204023806a 0xc600b834d001a 0x8c00b806b0081 0x12200dc01b001a) (w 0x6c00681490966 0x3417d801100c6 0x6c30f80270016 0x22042424011802e)) (q (w 0x1d340628da911a6 0x334c1058c730e9e 0x21f45a7851518b2 0x9c00588950106) (w 0x5c1a6801b0c3e 0x8e00680110082 0x76c3d08595034d 0xd340d782db130e))) (q (q (w 0x173c108403589ca 0x69c314817d0b2a 0x1ce439e88d70ec2 0x142c3ce83a7069a) (w 0x1262728443146e 0x266c31485cf06b9 0xf74389871111ae 0x402489f30086)) (q (w 0xf9436286cb006a 0xea428585111b8e 0x13943ce8a37074e 0xef4030839f0886) (w 0x6c0138003069a 0x340088041002e 0x600880310046 0xf24084400d8fce)))))) (q (q (q (q (q (w 0x22bc14788930392 0x13542fa878f14d6 0x465885090ffe 0x1bcc4cb8bab00be) (w 0x80c3c887050d6a 0x227445388770bea 0xf72008c001001a 0x173200bc3c100d2)) (q (w 0xffc34287330132 0x321c08780bd01ba 0x113c2c2845d00de 0x24743c887050392) (w 0x1e343bc8bd10f1e 0x32c4284899710ee 0x17c00089490002 0x3443b80170042))) (q (q (w 0x1e34535877917a2 0x400885ed0f1e 0x6e3f387e28023 0x1b72008c0010022) (w 0x3c407484bb0836 0x28cc6588537144e 0x2a6403b891d19aa 0x42f9878f14d6)) (q (w 0x8e09e80008043 0x2f4466a81a10041 0x442f9878d0ef2 0x343f140118002) (w 0x7c38740118022 0x37405e83fb078e 0x265c5d58135190e 0x5434d80550406)))) (q (q (q (w 0x1ad4382871908ba 0x247453587910de6 0x1e343bc8bd10f1e 0x7e00080890bda) (w 0x38c40aa806f0071 0x1e4435a871901d2 0x42f6878f123a 0x7e00f8010804f)) (q (w 0x1de45e8871900bd 0x7c00085ed0f1a 0x1de45e88020803f 0x400f85f30f1a) (w 0x1de45e88cd50342 0x400f85f30f1a 0x9c6fa80bc803f 0x29ac3c283bd023a))) (q (q (w 0x1e3c48e85370e32 0x15fa010c0010bda 0x3b406e8685034a 0x844488135190e) (w 0x22422e8cb10a6e 0x1ad43828011002a 0x1de45e8891d0f22 0x29ac00b87190f1a)) (q (w 0x400f85ed0f1e 0x2ab416186868043 0x544643812b07ca 0x429b84d912fa) (w 0x2f4448e87910d6a 0x29ac00b878d0ef2 0x217c00085ed0f1e 0x5c1de88cc802f))))) (q (q (q (q (w 0x234c00880150042 0x400f85ed0f0a 0x4400a8246802f 0x2242008c0170002) (w 0x21da00bc8af002a 0x222a00fc85f002a 0x22406a40218d36 0x1ffc00a87f2804f)) (q (w 0xd604488868063 0x3b5c2dd8e150395 0xc4c10182bb0ad6 0x10e18980568073) (w 0x10c29d84c30071 0x5bc0d981728073 0x62401c40438022 0x1a6c00040398022))) (q (q (w 0x52400180c28093 0x1bcc382888b0022 0x24743c388d70f22 0x402485ef0f1e) (w 0x1c0924057869a 0x44428081bb02d6 0x12ec6438e90800f 0x32c44cb82a70542)) (q (w 0xd2c435838b1ada 0x1eec04380070fe6 0x222c0a480031b4a 0x1e4438280110626) (w 0x1e343bc878f123a 0x224430980010bde 0x1f9c024889300ae 0x1f9c44940078002)))) (q (q (q (w 0xe4003802f0092 0x150c07140078002 0x4441c281bf0562 0x60c00e82c908ea) (w 0x23c1008b23124a 0x18dc67385531a5e 0x113c0218cc30316 0x5401c81c90956)) (q (w 0x440a083130002 0x4e400b4007800e 0x524001844f1aae 0x11fc11b8011000e) (w 0x400a80230002 0x18dc697855c803b 0x540088141089e 0x3dc14a40238002))) (q (q (w 0xd2c011888703ca 0x5423f801d0062 0xde43d340238002 0xfc2f788610f22) (w 0x1c0a4800300e2 0x11fc11b80110002 0xa52017c34b01b2 0xd2c017888703ca)) (q (w 0x8c06c801d0062 0x34000801508fe 0x12ac0e48000801b 0xe12006c011001a) (w 0xc1c1828617040e 0x48200ec21d0c86 0x1e4438285010bd6 0x22442fa878d0ef2))))))))) (q (q (q (q (q (q (q (w 0xccc0068001000e 0x165c000800d10f6 0x9a011c001000e 0x1c00082ab1712) (w 0x34448802308ba 0x52400181388047 0x222c00080070022 0x434d8023001a)) (q (w 0x1e0a083648003 0x420b841d027d 0xc8417a819f0362 0x574255844f084a) (w 0x1a6c1b1400d8002 0xa22008c001001a 0x126c4b540238002 0x8c1558e3b1132))) (q (q (w 0x1582017c5130c8e 0xbc018c001095e 0xbc08b83da805f 0x9ea01cc001000a) (w 0x1cc4112848b05e6 0xe4257841d091e 0x1408b845d005e 0x57400680110002)) (q (w 0x1f9c00b40058002 0x2d4211400d8d36 0x143eb82c702ca 0x382008c0010d36) (w 0xb1c0b284230906 0x260a00bc001058a 0xbe0fe8861193a 0x108c19e817f01b2)))) (q (q (q (w 0x3400882c70632 0x2543ec40118002 0x17d43c6877904ea 0x1400a87e30022) (w 0x113c1e540398002 0x26c201cc0110072 0xfbc176825503aa 0x7dc04940438002)) (q (w 0x1e4406d87050db6 0xaac42f85f51466 0xb1402a80430fe6 0x1f5c01082ab04ea) (w 0x1a6c00280110072 0x6a2006c001001a 0x94401d8011801e 0x12a40128021858a))) (q (q (w 0xe6000800d1156 0x3bd201dc00b012d 0x2f9c01d87e30556 0x11fc00680050fbe) (w 0x2e201dc0170072 0x1dfc27581910e0a 0x25428b850d199e 0xaac1a380fb0b4e)) (q (w 0x19d421987fb09ba 0x4437889f0c8e 0x1b6426a80b08087 0x75429e8e1908f6) (w 0x22c25340498556 0x192c20585090252 0x7440248255067a 0x3641628825016e))))) (q (q (q (q (w 0xaac2278899068e 0x22b413a80010c26 0x5c00680390086 0x8201cc0010076) (w 0x400b80390952 0x137443780788043 0x40068021111e 0x1467787de8073)) (q (w 0xe40068021111e 0x6ac10080ea801b 0x63416283190846 0x3400083ed0636) (w 0x84464805a8073 0x2c44d80050fc2 0x27a01cc039001a 0x34002805b0016))) (q (q (w 0x58c3f1403b8042 0xe400680050076 0xa340d5403b8002 0xc64211835702fe) (w 0xfb418d818d058a 0x3401080050002 0x16c01d8cef0072 0x1f5a002c00d0042)) (q (w 0x6b2004c0010012 0x3600080510216 0x13c18482010169 0x400282c70846) (w 0x108436786268043 0x2bdc1c985d5191e 0x2d141de8067007e 0x4a43ec833d016a)))) (q (q (q (w 0x9d416383190846 0x234c4cd80230042 0x143c3878511ae 0x400b80090006) (w 0xd8c3eb40098be2 0xba400d40218002 0x6e0008021002a 0x1e0008117000d)) (q (w 0x77c0a181450e8d 0x6c2418007009e 0x8400a8005058a 0xdbc3e340158002) (w 0x1c1422e846a8037 0x1400085f10f22 0xf9402c89d88047 0x10644be803d04da))) (q (q (w 0xfbc0fd82651b56 0x1e3c48e87910e0a 0xef43ed80050be2 0xc00480230fb2) (w 0x12d400d800104ea 0x247423f80090046 0x1400a85f10f1e 0x8b40c280528013)) (q (w 0x410082c70452 0x1ad453f8306802b 0x56410085f10f22 0xb14241818d001a) (w 0x4163842301b2 0x1466a81568037 0x6c2fb80090036 0x97c00240098012)))))) (q (q (q (q (q (w 0x223c456847d067a 0x1f7c08b8465000e 0x38a003c0010012 0xef41d7841f030a) (w 0x120c447833d10e2 0xb1c00b8319001a 0x9d444c82c5031a 0x5e00080070012)) (q (w 0x6e000812f1785 0x13a426c83bb13f9 0x6c1688aed1236 0xaac1a38029038e) (w 0x21bc44f800508ba 0x9d444c801700ee 0x1e0008009000e 0x562004c29b0f8d))) (q (q (w 0x63418c800d002a 0x1c12882c50906 0x44012400d8002 0x17ac22e8bf90082) (w 0x1c12882c50906 0xfb400640178002 0x7140ac400d800e 0x10443ad81d108a6)) (q (w 0xb14241842707de 0x4003833504a2 0x94416280108037 0xa6c3f940118002) (w 0x11cc339801b0022 0x120c00680050c3e 0x40038251058a 0x70c0ea80368023)))) (q (q (q (w 0xaac1a380d9063a 0x2c00884a91112 0x34003825100ee 0x70a008c001002e) (w 0x1f6400483ef01fa 0x944008800d0016 0x400280070062 0x16008800d19de)) (q (w 0x16a003c6b303e1 0x411f400983c2 0x3600082548017 0x772008c0010589) (w 0x40f540178002 0x8e00081ee8037 0xc3a012c0010619 0x406940298002))) (q (q (w 0xde000814a8063 0xfca01cc00102fd 0x4201403b8002 0xfe0008410807b) (w 0x10e2020c0010829 0x422340438002 0x13e00084508093 0x1192028c00108b5)) (q (w 0x40b140538002 0x16600081c280af 0x65a02dc00104e9 0x419b405d8002) (w 0x186000819c80bf 0xba2031c001020d 0x412840658002 0x1a600080e680cf))))) (q (q (q (q (w 0x632035c0010231 0x40cd406f8002 0x1d600082c680e3 0xe8203cc0010755) (w 0x418c407d8002 0x20e00084228103 0x64a042c00102c9 0x407240878002)) (q (w 0x22e002804c8003 0x2617180090345 0x224a047c0351105 0x1f8a048c88f0112) (w 0x2522049c7df0112 0x163418240958112 0x260c3c881290e0a 0x20419e80110be2))) (q (q (w 0x25e03a808301b2 0x1bc021807d02b1 0x3124049407d80ea 0x1f4040833d000a) (w 0xce45a04099810a 0x18c0ac4035806a 0x1d404180110082 0x4a401d80388083)) (q (w 0xcf401a8983110a 0x1d404180d90102 0x21403e87d50082 0xeec0654035800a) (w 0x164c3b885cb0ab2 0xd6c315817b02f2 0x235c4cd8779032a 0x1d3c3a687530d7a)))) (q (q (q (w 0x22140238dd50eb2 0x7cc0fe85390072 0x220c1f681ab1032 0x216c43e8061006a) (w 0x1bc02d8011000a 0x20c06c8081067a 0x10423f823700ea 0x21943f14035810a)) (q (w 0xcf40028089012e 0x11e042807d0102 0xc0c58c802d030d 0x22ac01c81fd0076) (w 0x2040378011008e 0x262016c0750106 0x10403e8005024e 0xac3fd4047810a))) (q (q (w 0xb402380971132 0x104040833d00b6 0x16441fb402b810a 0x5dc1d28e270a9e) (w 0x1de40ca8d1502f6 0x1d3c3a986bd1232 0x139c29b80330eb2 0x16c046889b0ffa)) (q (w 0x8dc04180d9067a 0xd4042804108fe 0x1bc0d581fd0072 0xfb4040801100ea) (w 0x5d44b0402b8056 0x174407a402d89ca 0xce48c88d7160e 0xcf401a802d0055))))))) (q (q (q (q (q (q (w 0x1d404180d90102 0xc0c3fc81868057 0x4400281fd0076 0x1d4041808100de) (w 0xd60408039005b 0x220c04785131299 0x114026403b90f6 0xb401b83390076)) (q (w 0xd4442802b0102 0xbc01c402d800a 0x78400482e30042 0x364040833d000a) (w 0xb401580750106 0x1541b08094805f 0x20419e805b000a 0x89a01ac02f0056))) (q (q (w 0x1fc100841f030a 0x1d4037801100fa 0x4c01640378102 0x223c02d8899005e) (w 0xd401b87df0056 0x1a40e8841e8027 0x1d40418011007e 0x4e01a8013115a)) (q (w 0xca418381f31c1d 0x18ac1ad85930ee2 0x1e841578beb0c52 0x13cc01989870eba) (w 0x4c2788b7d0876 0x226444780370fbe 0x44002803510de 0x364040833d00b6)))) (q (q (q (w 0xbc01580750106 0xac0454013805a 0x1bc1f6801500fa 0x23a009c0130102) (w 0x140098883183a 0xf400c8058802b 0x3641a3402b8022 0x54033839f0056)) (q (w 0x4c02d800510fa 0xe400d8024802b 0x16c3f380728037 0x7c11b8006804b) (w 0x4049801308fe 0x1e3c382838f06e6 0x5400285ef0f22 0x7e01280130556))) (q (q (w 0x19403c801b00e1 0x1ad42738a7a8037 0x364035814f0ff6 0x4a400c8023001a) (w 0x1c0c4ec833d0022 0x11fc11b886f000e 0x22b400d87df002a 0x4c00f88ab004a)) (q (w 0x5c3628e54801b 0x85c109806d04b2 0xdcc006830b03e6 0x1c0c36c838f13b2) (w 0x11fc11b8011000e 0x4c43782ab002a 0x94456801b0fbe 0x3b6a003c01f1156))))) (q (q (q (q (w 0x3600880d9010e 0xabc31580f91c1d 0x266c46b80f517d6 0xd4c1c686fb0dfa) (w 0xdcc12787fb03e6 0x4038803f00a2 0x1f7c0218065101e 0x11fc11b84e5158a)) (q (w 0x94456886f002a 0x7c44c80070556 0x122000c01300b6 0x79c00e400789ce) (w 0x56401c84cb0b22 0x12b403c805d1572 0x1c02184fd009e 0x3c00a80050fc6))) (q (q (w 0x19c009802b0556 0x1fd2003c00100ae 0x16c07d87d9009e 0x5428d8cb70026) (w 0x4033802b01b2 0x29a003c00706fa 0x12f43f187d90a36 0x402d80130ce6)) (q (w 0x29ca007c00700be 0x286448c89b70372 0x16a4214874f0ea2 0x333c55c85370b56) (w 0x3c03d87d909ca 0x54001800700be 0x36402d80130556 0xe00080670056)))) (q (q (q (w 0xc0c35983731269 0xf4403b81f302aa 0x4c15580110006 0x4033802b01b2) (w 0x68c3f3808e8003 0x8400282e303c2 0x2d1c1e140038002 0x2e1c3d6891d08ce)) (q (w 0x8428a800506fa 0x1a6c45640078002 0x3640448052801f 0x23c0498497001e) (w 0x14540028003000e 0x334a001c0010042 0x2c02c833d0252 0x110c2728c7301b2))) (q (q (w 0xc033839f03c2 0x8400880050a2a 0x9c00440038002 0x1de42e6400785c6) (w 0x2b9c47b86b10c46 0x26221813115f6 0x14240b4804b0919 0x12241c38bad078a)) (q (w 0x2bcc3bc8931090e 0x1bfc38088d311ae 0x110c09886fb0dfa 0x7d419187328017) (w 0x306c6078351154e 0x340e8800b13b2 0x227c00480ef01be 0x3c34d886f1132)))))) (q (q (w 0x23c04880070262 0x16c00282ab004a 0x4c00181490002 0xcf40ea80288003) (w 0x2c8418340058dae 0x1dc15580110062 0xc009800100ce 0x4a400280d6800f)) (w 0xaac0018077000e 0x10026 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h36 h44 h48 h52 h56 h58 h59 h64 h91 h96 h112 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2609013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z970 91),(R u37 Z1915 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z178,Z4119,Z178,Z178⟩,(R u21 Z1143 21),Z2183,Z3322⟩,⟨Z486,(R u91 Z1384 91),Z2374,Z3617⟩,⟨Z650,(R u91 Z1592 91),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R u37 Z1972 37),Z3167⟩,⟨⟨(R u15 Z308 15),Z4157,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2219 u123 123),Z3397⟩,⟨Z506,(R Z1446 u96 96),Z2399,Z3666⟩,⟨Z720,(R u101 (R u65 Z1703 65) 101),Z2799,Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4031,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1062 85),Z2064,(R Z3207 u122 122)⟩,⟨Z405,(R u57 Z1245 57),(R u37 Z2287 37),Z3467⟩,⟨(R u91 Z548 91),(R u32 Z1503 32),(R u114 Z2580 114),Z3724⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u36 Z1775 36),(R Z2856 u120 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),Z3251⟩,⟨Z465,Z1326,Z2339,Z3522⟩,⟨Z602,Z1533,Z2626,Z3789⟩,⟨Z921,(R u37 Z1873 37),(R u121 Z2941 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),(R u101 Z1935 101),(R u57 Z3106 57)⟩,⟨⟨(R Z189 u100 100),Z4126,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨Z492,(R (R u91 Z1392 91) u123 123),Z2382,Z3632⟩,⟨(R (R Z666 u69 69) u79 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,(R u32 Z1199 32),Z2252,Z3420⟩,⟨Z512,Z1470,Z2425,Z3703⟩,⟨(R u15 Z736 15),(R u36 Z1727 36),(R u56 Z2812 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4037,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),(R u57 Z2076 57),Z3231⟩,⟨(R u65 Z434 65),(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),Z3500⟩,⟨Z565,(R u32 Z1511 32),(R (R u114 Z2589 114) u122 122),Z3749⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3920⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4092,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),(R Z3259 u123 123)⟩,⟨Z471,(R Z1337 u122 122),(R u48 Z2343 48),Z3563⟩,⟨Z611,Z1545,Z2639,Z3816⟩,⟨(R u114 Z925 114),(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1010 u28 28),(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨(R Z193 u100 100),Z4131,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1168 85),Z2200,Z3337⟩,⟨Z498,(R u91 Z1424 91),(R u48 Z2387 48),Z3652⟩,⟨Z690,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2753,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R u101 Z1996 101),Z3192⟩,⟨(R (R Z379 u16 16) u40 40),Z1214,(R (R Z2270 u100 100) u112 112),Z3436⟩,⟨(R u15 Z519 15),(R u85 Z1482 85),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3712⟩,⟨(R u15 Z742 15),(R u114 Z1757 114),Z2823,Z3895⟩⟩,⟨⟨⟨Z113,Z4044,Z113,Z113⟩,(R u21 Z1077 21),(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z447 65),Z1296,(R u101 Z2322 101),Z3508⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1515 32),Z2594,Z3760⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),(R u57 Z2924 57),Z3926⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,Z1128,Z2154,Z3291⟩,⟨Z475,(R u91 Z1368 91),Z2347,Z3569⟩,⟨Z615,(R Z1550 u96 96),(R Z2645 u123 123),Z3825⟩,⟨Z930,(R u101 Z1895 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1015 u28 28) u52 52),Z1958,(R u121 Z3143 121)⟩,⟨⟨Z288,Z4151,Z288,Z288⟩,Z1182,Z2207,Z3351⟩,⟨Z502,Z1434,(R u48 (R u15 Z2391 15) 48),Z3658⟩,⟨Z699,(R u37 (R u1 Z1677 1) 37),(R Z2778 u50 50),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1057 21),(R u101 Z2000 101),Z3200⟩,⟨Z400,(R (R Z1233 u96 96) u120 120),Z2276,Z3452⟩,⟨(R u91 Z541 91),(R u85 Z1493 85),Z2488,Z3718⟩,⟨(R (R u15 Z749 15) u16 16),(R u36 Z1770 36),Z2850,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u121 Z2109 121),Z3241⟩,⟨Z459,(R (R Z1312 u28 28) u58 58),(R u48 Z2332 48),Z3514⟩,⟨Z593,Z1519,(R Z2617 u52 52),Z3764⟩,⟨Z897,(R (R (R u36 Z1840 36) u40 40) u44 44),(R u57 Z2928 57),Z3933⟩⟩,⟨⟨⟨Z162,Z4102,Z162,Z162⟩,(R u21 Z1132 21),(R Z2167 u122 122),Z3317⟩,⟨Z479,(R u91 Z1373 91),Z2362,Z3613⟩,⟨(R u15 Z621 15),(R u32 (R u15 Z1561 15) 32),Z2682,Z3829⟩,⟨(R Z957 u27 27),Z1905,Z3095,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3982,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z971 91),(R u101 Z1932 101),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z179,Z4121,Z179,Z179⟩,(R u21 Z1144 21),Z2188,Z3323⟩,⟨Z488,(R (R u91 Z1389 91) u123 123),Z2375,Z3618⟩,⟨Z651,(R u91 Z1597 91),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1026,(R u37 Z1974 37),Z3178⟩,⟨⟨(R u15 Z309 15),Z4158,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1193 32),(R Z2220 u123 123),Z3412⟩,⟨Z507,Z1447,(R u15 Z2400 15),Z3668⟩,⟨Z721,(R u101 (R u65 Z1704 65) 101),(R Z2803 u120 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u57 Z2067 57),(R Z3209 u122 122)⟩,⟨Z406,(R Z1256 u27 27),(R u37 Z2294 37),Z3488⟩,⟨(R u91 Z554 91),(R u32 Z1504 32),(R u114 Z2583 114),Z3742⟩,⟨Z830,Z1782,(R u56 Z2863 56),Z3916⟩⟩,⟨⟨⟨Z139,Z4089,Z139,Z139⟩,(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3252⟩,⟨Z466,Z1328,(R u48 Z2340 48),Z3524⟩,⟨Z606,Z1536,Z2627,Z3791⟩,⟨(R u114 Z922 114),(R u37 Z1879 37),(R u121 Z2942 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z982 91),(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨(R Z190 u100 100),Z4127,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨Z495,(R (R u91 Z1393 91) u123 123),(R u48 Z2383 48),Z3635⟩,⟨(R (R Z668 u69 69) u79 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4165,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u56 (R u32 Z1200 32) 56),Z2253,Z3432⟩,⟨(R u15 Z513 15),(R u85 Z1475 85),(R (R Z2430 u79 79) u112 112),Z3707⟩,⟨(R u15 Z737 15),(R Z1737 u50 50),(R u56 Z2813 56),Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),(R u57 Z2080 57),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z440 65),(R u121 (R u91 Z1277 91) 121),(R u101 Z2313 101),Z3501⟩,⟨Z567,(R u32 Z1512 32),(R (R u114 Z2591 114) u122 122),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3921⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4093,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1110 85),Z2144,(R Z3260 u123 123)⟩,⟨Z472,(R Z1338 u122 122),(R u48 Z2344 48),Z3564⟩,⟨Z612,Z1546,(R Z2641 u123 123),Z3817⟩,⟨(R u114 Z927 114),(R u101 Z1891 101),Z3052,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1940 101),(R u121 Z3132 121)⟩,⟨⟨(R Z272 u5 5),Z4132,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),Z2201,Z3339⟩,⟨Z499,(R u91 Z1428 91),(R u48 Z2388 48),Z3653⟩,⟨(R Z692 u16 16),Z1659,(R u56 Z2767 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z3193⟩,⟨Z384,Z1220,(R (R Z2271 u100 100) u112 112),Z3437⟩,⟨Z521,(R u85 Z1484 85),(R (R u48 (R (R Z2459 u16 16) u40 40) 48) u64 64),Z3713⟩,⟨(R u15 Z743 15),(R u114 Z1758 114),Z2824,Z3898⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u121 Z2100 121),(R Z3237 u59 59)⟩,⟨(R u65 Z449 65),Z1305,Z2325,Z3509⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1516 32),Z2613,Z3761⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),(R u57 Z2925 57),Z3927⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4099,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1129,Z2156,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z476,(R u91 Z1369 91),Z2348,Z3570⟩,⟨Z616,Z1553,(R Z2646 u123 123),Z3826⟩,⟨Z936,(R u101 Z1896 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z1016,(R u37 Z1969 37),(R u121 Z3144 121)⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1187 32),Z2211,Z3375⟩,⟨Z503,Z1435,(R u48 (R u15 Z2392 15) 48),Z3660⟩,⟨Z709,(R u37 (R u1 Z1678 1) 37),(R u114 Z2796 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3204⟩,⟨Z401,(R (R Z1234 u96 96) u120 120),(R u37 Z2278 37),Z3456⟩,⟨Z542,Z1496,(R u121 (R u114 Z2516 114) 121),Z3719⟩,⟨Z814,(R u36 Z1771 36),Z2851,Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z2112,Z3245⟩,⟨Z460,(R Z1313 u58 58),(R u48 Z2333 48),Z3515⟩,⟨Z595,Z1520,(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨(R Z906 u50 50),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3934⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z3318⟩,⟨Z480,(R u91 Z1375 91),Z2365,Z3614⟩,⟨(R u15 Z622 15),(R u32 Z1562 32),(R u114 Z2688 114),Z3830⟩,⟨(R Z962 u27 27),(R u37 Z1910 37),Z3096,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 Z1933 101),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z181,Z4122,Z181,Z181⟩,(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3325⟩,⟨Z489,(R (R u91 Z1390 91) u123 123),(R Z2377 u112 112),Z3619⟩,⟨Z654,(R (R Z1603 u79 79) u96 96),(R u37 (R u21 Z2719 21) 37),Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4011,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1030,(R Z1983 u40 40),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4159,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 Z1195 56),(R Z2221 u123 123),Z3415⟩,⟨Z509,(R u21 Z1449 21),(R u15 Z2401 15),Z3670⟩,⟨Z722,Z1712,Z2806,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4033,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u57 Z2070 57),(R Z3210 u122 122)⟩,⟨(R u1 Z408 1),(R u121 (R u91 Z1265 91) 121),(R u101 Z2304 101),Z3491⟩,⟨(R u91 Z558 91),Z1507,(R u114 Z2586 114),Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3917⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3257⟩,⟨Z469,Z1331,(R u48 Z2341 48),Z3525⟩,⟨Z609,Z1543,Z2630,Z3792⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R Z191 u100 100),Z4128,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1166 85),Z2197,Z3333⟩,⟨Z496,(R u91 Z1422 91),(R u48 Z2385 48),Z3649⟩,⟨(R (R Z670 u69 69) u79 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1039,(R u101 Z1988 101),Z3186⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4166,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1201 56),Z2259,Z3433⟩,⟨Z516,(R u85 Z1478 85),(R (R Z2432 u79 79) u112 112),Z3708⟩,⟨(R u15 Z740 15),(R u114 Z1755 114),(R u56 Z2814 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2086,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),(R u101 Z2316 101),Z3505⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 Z1513 32),(R (R u114 Z2592 114) u122 122),Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3922⟩⟩,⟨⟨⟨Z155,Z4094,Z155,Z155⟩,(R u85 Z1111 85),Z2145,(R Z3262 u123 123)⟩,⟨Z473,(R Z1339 u122 122),(R u48 Z2345 48),Z3566⟩,⟨Z613,(R Z1547 u96 96),(R Z2642 u123 123),Z3820⟩,⟨(R u114 Z928 114),(R u101 Z1892 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,(R u85 Z1171 85),Z2203,Z3340⟩,⟨Z500,(R u91 Z1429 91),(R u48 (R u15 Z2389 15) 48),Z3654⟩,⟨(R Z694 u16 16),(R u37 (R u1 Z1666 1) 37),(R u56 Z2768 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u101 Z1998 101),Z3198⟩,⟨Z388,(R (R Z1230 u96 96) u120 120),(R (R Z2274 u100 100) u112 112),Z3439⟩,⟨(R u15 Z525 15),(R u85 Z1488 85),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u44 44) 48) u64 64),Z3715⟩,⟨(R (R u15 Z747 15) u16 16),(R Z1760 u100 100),Z2832,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1079 21),(R u121 Z2102 121),Z3239⟩,⟨(R u65 Z450 65),(R (R Z1310 u28 28) u58 58),Z2329,Z3510⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1517,(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨Z883,(R u36 Z1822 36),(R u57 Z2926 57),Z3929⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4100,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1130 21),(R Z2164 u122 122),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z477,(R u91 Z1370 91),Z2354,Z3591⟩,⟨Z617,(R u32 (R u15 Z1556 15) 32),(R u114 Z2675 114),Z3827⟩,⟨Z943,(R u101 Z1898 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4005,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1017,(R u37 Z1970 37),Z3155⟩,⟨⟨(R Z298 u69 69),Z4153,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1189 56),Z2214,Z3376⟩,⟨Z504,Z1436,Z2394,Z3661⟩,⟨Z710,(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z3876⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,(R u85 Z1060 85),(R (R (R Z2062 u100 100) u112 112) u120 120),(R Z3205 u122 122)⟩,⟨Z402,Z1235,(R u37 Z2281 37),Z3458⟩,⟨(R u91 Z546 91),Z1500,(R u114 Z2577 114),Z3721⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u36 Z1773 36),Z2852,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),Z2117,Z3246⟩,⟨Z462,(R (R Z1314 u28 28) u58 58),Z2335,Z3517⟩,⟨Z596,Z1525,(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨(R Z908 u50 50),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z2939 121),Z3935⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,(R u21 Z1140 21),(R Z2169 u122 122),Z3319⟩,⟨Z481,(R u91 Z1378 91),Z2372,Z3615⟩,⟨(R u15 Z630 15),(R u32 (R u15 Z1563 15) 32),(R (R Z2698 u100 100) u120 120),Z3831⟩,⟨(R u91 Z967 91),(R u37 Z1911 37),Z3097,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u101 Z1934 101),Z3105⟩,⟨⟨Z184,Z4123,Z184,Z184⟩,(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨Z491,(R (R u91 Z1391 91) u123 123),(R Z2379 u112 112),Z3620⟩,⟨(R (R Z665 u69 69) u79 79),(R u32 Z1608 32),(R u37 (R u21 Z2720 21) 37),Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z332,Z4160,Z332,Z332⟩,(R u56 (R u32 Z1197 32) 56),(R Z2222 u123 123),Z3417⟩,⟨Z510,(R u21 Z1461 21),Z2420,Z3680⟩,⟨Z723,(R u36 Z1723 36),(R u56 Z2811 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3211⟩,⟨(R u1 Z417 1),(R u121 Z1271 121),(R u101 Z2307 101),Z3495⟩,⟨(R Z560 u79 79),Z1510,(R (R u114 Z2588 114) u122 122),Z3747⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3918⟩⟩,⟨⟨⟨Z149,Z4091,Z149,Z149⟩,(R u85 Z1108 85),(R Z2142 u58 58),(R Z3258 u123 123)⟩,⟨Z470,(R Z1336 u122 122),(R u48 Z2342 48),Z3559⟩,⟨Z610,Z1544,Z2636,Z3810⟩,⟨(R u114 Z924 114),(R u101 Z1889 101),(R u121 Z2944 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨(R Z192 u100 100),Z4130,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1167 85),Z2198,Z3335⟩,⟨Z497,(R u91 Z1423 91),(R u48 (R u15 Z2386 15) 48),Z3651⟩,⟨Z671,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1040,(R u101 Z1995 101),Z3187⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,(R u56 (R u32 Z1202 32) 56),Z2265,Z3434⟩,⟨(R u15 Z517 15),(R u85 Z1481 85),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3710⟩,⟨(R u15 Z741 15),Z1756,(R u56 Z2815 56),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u121 Z2093 121),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u65 Z446 65),Z1288,(R u101 Z2320 101),Z3506⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1514 32),(R (R u114 Z2593 114) u122 122),Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u57 Z2923 57),Z3923⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4097,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),Z2152,(R Z3263 u123 123)⟩,⟨Z474,(R Z1340 u122 122),Z2346,Z3568⟩,⟨Z614,(R Z1548 u96 96),(R Z2644 u123 123),Z3823⟩,⟨(R u114 Z929 114),(R u101 Z1894 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1014 u28 28) u52 52),Z1957,(R u121 Z3138 121)⟩,⟨⟨Z287,Z4149,Z287,Z287⟩,Z1180,Z2205,Z3341⟩,⟨Z501,(R u91 Z1430 91),(R u48 Z2390 48),Z3656⟩,⟨(R Z697 u16 16),(R u37 (R u1 Z1672 1) 37),(R u56 Z2769 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1052 21),(R u101 Z1999 101),Z3199⟩,⟨Z396,(R (R Z1232 u96 96) u120 120),(R (R Z2275 u100 100) u112 112),Z3445⟩,⟨(R u15 Z530 15),(R u85 Z1490 85),(R (R u48 (R (R (R Z2461 u16 16) u40 40) u44 44) 48) u64 64),Z3716⟩,⟨(R (R u15 Z748 15) u16 16),Z1765,Z2849,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u121 Z2106 121),Z3240⟩,⟨Z455,(R (R Z1311 u28 28) u58 58),(R u48 Z2330 48),Z3512⟩,⟨Z592,Z1518,(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z894,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u57 Z2927 57),Z3930⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4101,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1131 21),(R Z2166 u122 122),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨Z478,(R u91 Z1372 91),Z2361,Z3602⟩,⟨(R u15 Z619 15),(R u32 Z1557 32),(R u114 Z2677 114),Z3828⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,(R u37 Z1971 37),Z3158⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,(R u32 Z1190 32),(R Z2217 u123 123),Z3388⟩,⟨Z505,Z1440,(R u15 Z2395 15),Z3665⟩,⟨Z719,(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z3877⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,(R u85 Z1061 85),(R (R (R Z2063 u100 100) u112 112) u120 120),(R Z3206 u122 122)⟩,⟨Z404,(R u57 Z1242 57),(R u37 Z2285 37),Z3460⟩,⟨Z547,(R u32 Z1501 32),(R u114 Z2579 114),Z3722⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u36 Z1774 36),(R Z2855 u120 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),Z2135,Z3247⟩,⟨Z463,Z1325,Z2336,Z3521⟩,⟨Z600,Z1532,(R Z2620 u59 59),Z3787⟩,⟨Z920,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u121 Z2940 121),Z3937⟩⟩,⟨⟨⟨Z175,Z4118,Z175,Z175⟩,(R u21 Z1142 21),Z2170,Z3321⟩,⟨Z484,(R u91 Z1381 91),Z2373,Z3616⟩,⟨(R Z643 u5 5),(R u15 Z1573 15),Z2700,Z3832⟩,⟨Z969,(R u37 Z1913 37),(R (R Z3099 u122 122) u123 123),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
