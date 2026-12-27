import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2608539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 1417379) (lf 16040714439) (lf 2072701)) (node (lf 11342520453) (lf 1482931) (lf 1794139) (lf 3326229)) (node (lf 14295408773) (lf 8389107741) (lf 14832836769) (lf 3473749)) (node (lf 1319057) (lf 1035945575865442498) (lf 1957999) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 16643981379) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 5704933395) (lf 69826438225983)) (node (lf 1140973575) (lf 846777897163571364) (lf 51133398294557) (lf 3309863)) (node (lf 14429642887) (lf 516155) (lf 15637979301) (lf 3162467)) (node (lf 11611218085) (lf 745539) (lf 7449976913) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 136353804124246) (lf 13221666949) (lf 13221666949)) (lf 91277957943850287122137102) (lf 1531274456545656852) (lf 1153061708313116862)) (node (lf 7674638256168252850312) (lf 104465551376534) (lf 14832738461) (lf 3391797)) (node (lf 972878685320429716) (lf 21475328048) (lf 131407277777095) (lf 3482023)) (node (lf 11342766215) (lf 7315529805) (lf 2056403) (lf 1335363))) (node (node (node (lf 10134610055) (lf 139654889193596) (lf 10134610055) (lf 10134610055)) (lf 3288702993) (lf 118211661586583) (lf 3350935)) (node (lf 46731190509587) (lf 12819341499) (lf 14967038159) (lf 3375433)) (node (lf 10478164998020038606868) (lf 13758931077) (lf 876643) (lf 3342715)) (node (lf 97318121824421) (lf 8707854109071898083468) (lf 140754200232120) (lf 17046986878)))) (node (node (node (node (lf 548871) (lf 138550545711156) (lf 548871) (lf 548871)) (lf 1532079) (lf 16040714383) (lf 1711436586065559612)) (node (lf 24740957921293) (lf 1482805) (lf 6376087635) (lf 3490077)) (node (lf 117110136348821) (lf 68723570745373) (lf 17248755921) (lf 3408215)) (node (lf 417827) (lf 5436399685) (lf 8523735119) (lf 13087408144))) (node (node (node (lf 4630618117) (lf 17046683715) (lf 4630618117) (lf 4630618117)) (lf 11611185293) (lf 14698586323) (lf 1720444884026638398)) (node (lf 9961593105863934074886) (lf 846777897163456660) (lf 68725718556701) (lf 3424553)) (node (lf 12416458903) (lf 1040447) (lf 127558517031076) (lf 3359079)) (node (lf 12148121765) (lf 1679555) (lf 202317522370640) (lf 126454307012636))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 121510330671253) (lf 17249067257)) (node (lf 3422724115) (lf 1515689) (lf 139103053652125) (lf 3522869)) (node (lf 1946378259) (lf 680003) (lf 131407143297191) (lf 3391859)) (node (lf 127005338427527) (lf 7315628109) (lf 1728691) (lf 14362001443))) (node (node (lf 13355901063) (lf 3288670225) (lf 999917878962077846) (lf 3547567)) (node (lf 46732801187861) (lf 12550824091) (lf 140202699579599) (lf 3490121)) (node (lf 8117288054694580748428) (lf 5839118407) (lf 1925347) (lf 3441021)) (node (lf 128104984289445) (lf 7449747535) (lf 8389615707) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 14362001475) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 663629) (lf 141304224653501)) (node (lf 95118293082253) (lf 33538661720085) (lf 14832853203) (lf 3178789)) (node (lf 5838659591) (lf 103915996946589) (lf 1153043565163249824) (lf 3539287)) (node (lf 1466531) (lf 1477224662940811272) (lf 69826438291503) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 14227955796) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 14698569875) (lf 141304358887647)) (node (lf 113261375774854) (lf 12819308695) (lf 14832853205) (lf 3195179)) (node (lf 12416458901) (lf 17114325167) (lf 56631493189671) (lf 3309933)) (node (lf 1368103) (lf 1794255) (lf 1007715) (lf 138548935098396))) (node (node (node (lf 2617434119) (lf 16643981419) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 3187075)) (node (lf 10403094675) (lf 16711622837) (lf 8523604059) (lf 3408193)) (node (lf 120409073885339) (lf 1728707) (lf 1071983720075411622) (lf 3424633)) (node (lf 26940786663461) (lf 15906513101) (lf 3080313) (lf 876579))) (node (node (lf 2751537159) (lf 97318457409704) (lf 14564384981) (lf 3293449)) (node (lf 10537312403) (lf 4094124061) (lf 14967054545) (lf 3244363)) (node (lf 4228079639) (lf 5839052807) (lf 8389500973) (lf 3383707)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 8255135803) (lf 15771959336)))) (node (node (node (node (lf 1597575) (lf 876611) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 114912791199888) (lf 1153060609606779068)) (node (lf 112711552966797) (lf 11363464594523139899412) (lf 14698569883) (lf 3309861)) (node (lf 1237127) (lf 851282596235411612) (lf 1859683) (lf 3342685)) (node (lf 29139809902597) (lf 647245) (lf 131407143362735) (lf 10469269532))) (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 1531274456545771588) (lf 140203773386943)) (node (lf 6493974569610265067656) (lf 104465954128038) (lf 14832804045) (lf 3522863)) (node (lf 14564139169) (lf 175926021685296) (lf 13208364209366475784230) (lf 3375473)) (node (lf 10846892702916925472774) (lf 1053962173398220994) (lf 811059) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 17046683755) (lf 9597689991) (lf 9597689991)) (lf 3288719377) (lf 1540282755446358038) (lf 3260675)) (node (lf 14161240211) (lf 4228341787) (lf 8523604047) (lf 3522881)) (node (lf 1286173) (lf 5704818693) (lf 16712016041) (lf 3539321)) (node (lf 1333091880732508196) (lf 13758931085) (lf 3080313) (lf 16644333688))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 16711885013) (lf 3522833)) (node (lf 10537312389) (lf 4094074909) (lf 14966988961) (lf 3359055)) (node (lf 1288081174635429902) (lf 127008023109831) (lf 16980484269) (lf 3506559)) (node (lf 483363) (lf 14966989007) (lf 16980598971) (lf 12080144436))))) (node (node (node (node (node (lf 155653) (lf 12080472116) (lf 155653) (lf 155653)) (lf 1532077) (lf 13893165199) (lf 68727731888189)) (node (lf 11342585993) (lf 12148170899) (lf 6376104027) (lf 3293463)) (node (lf 14295670933) (lf 33538661785629) (lf 17248788689) (lf 3490133)) (node (lf 1335331) (lf 963883583311200390) (lf 8523735143) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 16644595832) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 6107619411) (lf 1720444884832075870)) (node (lf 3154255887) (lf 846777897163571348) (lf 68725718605853) (lf 3326247)) (node (lf 10805764245) (lf 8523341883) (lf 15906414757) (lf 3228003)) (node (lf 99517145063557) (lf 876635) (lf 7449976881) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 121510330785989) (lf 1148555359906676926)) (node (lf 7674638256168252833928) (lf 12416622761) (lf 16980353181) (lf 3424565)) (node (lf 972878684649324680) (lf 1597507) (lf 131407277777063) (lf 3506545)) (node (lf 15503532199) (lf 6241755205) (lf 2056371) (lf 1597603))) (node (node (lf 11208351879) (lf 401453) (lf 999917878962176198) (lf 3416479)) (node (lf 46732801122323) (lf 12685107355) (lf 17114587351) (lf 3408201)) (node (lf 10478164998020038557708) (lf 14295801989) (lf 1007723) (lf 3375485)) (node (lf 128104984289447) (lf 1695823) (lf 136904768684216) (lf 98967321215016)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 8781650092566125265038) (lf 14020088513050138345532)) (node (lf 42333143965709) (lf 33538661834789) (lf 8255168603) (lf 3522845)) (node (lf 7822230220957683957892) (lf 103916399665309) (lf 17248755873) (lf 3424599)) (node (lf 811043) (lf 4765294601) (lf 8523735087) (lf 116557896908816))) (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 14295916691) (lf 14093884496544365527102)) (node (lf 96216999387271) (lf 12819308723) (lf 68725718491165) (lf 3457321)) (node (lf 12416376969) (lf 8523341883) (lf 129757540286628) (lf 3424615)) (node (lf 11611185285) (lf 1794253) (lf 202317522370608) (lf 10469859356))) (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 990910679573217476) (lf 17249050873)) (node (lf 3422740499) (lf 16711622825) (lf 1826911) (lf 3391803)) (node (lf 3959660571) (lf 811075) (lf 1071984270166999238) (lf 3252619)) (node (lf 15503515783) (lf 7315496973) (lf 137454121795762) (lf 14362632278))) (node (node (lf 13356032135) (lf 401425) (lf 999917328870719638) (lf 3383707)) (node (lf 46732801122309) (lf 16845856923) (lf 14967087321) (lf 3539273)) (node (lf 8117414157133615939732) (lf 6912860231) (lf 2056427) (lf 3506557)) (node (lf 128105521225897) (lf 6375989319) (lf 8389615675) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 663569) (lf 139104127525053)) (node (lf 112710479126669) (lf 1387141674136125476) (lf 14832853147) (lf 3195173)) (node (lf 1252047976952643590) (lf 139100905971885) (lf 1153043565163184288) (lf 3359067)) (node (lf 1859747) (lf 180324605132808) (lf 110621361574202983892762670) (lf 136349106503696))) (node (node (node (lf 10000343173) (lf 15772319828) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 8043744303020015894674) (lf 141304358887615)) (node (lf 44533509398537) (lf 12819259543) (lf 16980353243) (lf 3244331)) (node (lf 12416360585) (lf 139650796044462) (lf 61029808136231) (lf 3342701)) (node (lf 25841275035655) (lf 1925327) (lf 1007699) (lf 139648446742556))) (node (node (node (lf 4764917767) (lf 16644923512) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 990910679573102740) (lf 3195139)) (node (lf 12013707411) (lf 16711622825) (lf 69825364418639) (lf 3440961)) (node (lf 102265051635858) (lf 1859779) (lf 16712016103) (lf 3449251)) (node (lf 22542605918217) (lf 14027432077) (lf 3080313) (lf 1335403))) (node (node (lf 1140924421) (lf 97318457409680) (lf 16711885015) (lf 3293453)) (node (lf 12147925139) (lf 8389107771) (lf 17248805081) (lf 3260747)) (node (lf 6375563287) (lf 6912794631) (lf 7315497005) (lf 3408255)) (node (lf 8560118009301034123400) (lf 7449731087) (lf 114248139091603012690067514) (lf 136350717116456)))) (node (node (node (node (lf 1335443) (lf 1925187) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 1728595) (lf 1139548160517701820)) (node (lf 918828891648401540) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3162407)) (node (lf 14429642887) (lf 1135011022429913260) (lf 13060772241828601151522) (lf 3211615)) (node (lf 10773096719422698307588) (lf 630851) (lf 140203773255855) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 1531274456545771540) (lf 1153061709118554334)) (node (lf 7674566190327676371080) (lf 104465954128022) (lf 16980353237) (lf 3277107)) (node (lf 14564139145) (lf 21475344444) (lf 1612345298024710182) (lf 3408241)) (node (lf 10847144907794593103878) (lf 1679437) (lf 679987) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 17047576702) (lf 10134560903) (lf 10134560903)) (lf 401455) (lf 1540278906820018198) (lf 3293443)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 12913288357382577635406) (lf 3547567)) (node (lf 51129237069845) (lf 11953868503918561476612) (lf 136355080093864) (lf 3162491)) (node (lf 1333088032240467976) (lf 15906611405) (lf 141303956185273) (lf 16912449571))) (node (node (lf 9731907719) (lf 3959857203) (lf 1777877) (lf 3490067)) (node (lf 12147990677) (lf 8389107765) (lf 17248805025) (lf 3375445)) (node (lf 10805813393) (lf 118211393151111) (lf 15906480301) (lf 3539327)) (node (lf 876603) (lf 16040730831) (lf 17114816731) (lf 13087703092))))) (node (node (node (node (node (lf 548869) (lf 15772057652) (lf 548869) (lf 548869)) (lf 1925293) (lf 16040845519) (lf 1711436586065690716)) (node (lf 756683911430455428) (lf 1532083) (lf 8255152219) (lf 3391773)) (node (lf 99516339626117) (lf 68723570810925) (lf 14832771233) (lf 3539285)) (node (lf 303139) (lf 1035941177349128326) (lf 7449927759) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 16912449603) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 5839151123) (lf 1720444884832075838)) (node (lf 5301739535) (lf 828761849185206420) (lf 68725718556749) (lf 3375401)) (node (lf 10134659209) (lf 516143) (lf 129757943185604) (lf 3309923)) (node (lf 12148088997) (lf 12175328519692063703106) (lf 7449747505) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 117112149942421) (lf 141304359002361)) (node (lf 1204243) (lf 1515701) (lf 139103053717709) (lf 3473717)) (node (lf 972878685320429704) (lf 565315) (lf 128108608413863) (lf 3539313)) (node (lf 11745419399) (lf 7315497029) (lf 1859795) (lf 14227767331))) (node (node (lf 13355835527) (lf 3288670225) (lf 999917878962176150) (lf 3449251)) (node (lf 29139004465157) (lf 12819325083) (lf 17114587343) (lf 3424585)) (node (lf 103914654638229) (lf 954875284410613892) (lf 1941739) (lf 3391869)) (node (lf 128104447402121) (lf 5436465223) (lf 2056315) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 1712209) (lf 1711436585126035516)) (node (lf 9887797121270329483268) (lf 33538661834773) (lf 104576584825608357357961242) (lf 3359007)) (node (lf 1237015) (lf 139100906021045) (lf 1153043565163249872) (lf 3473751)) (node (lf 1351843) (lf 5436399625) (lf 7449731119) (lf 117657408552976))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 14698602707) (lf 141304358985967)) (node (lf 113809185431687) (lf 12416606359) (lf 12839352759550854397980) (lf 3522857)) (node (lf 14563860617) (lf 8523341871) (lf 129757942939812) (lf 3457383)) (node (lf 12148056197) (lf 1925325) (lf 202317522141232) (lf 15771861020))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 990910679573217428) (lf 141304291885304)) (node (lf 82814444134824463330082835) (lf 2039993) (lf 69825364451415) (lf 3350935)) (node (lf 6107144219) (lf 1614019) (lf 1071984270166999206) (lf 3375481)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 2039929) (lf 15435874339))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 14564384981) (lf 3490055)) (node (lf 10182836931262867980292) (lf 1548349) (lf 17248805085) (lf 3162443)) (node (lf 8117414157133615939724) (lf 5302181895) (lf 1941613) (lf 3539325)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 8523833435) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 14027448465) (lf 1153060609606910172)) (node (lf 95118293049477) (lf 1387141674136125460) (lf 14967070931) (lf 3227941)) (node (lf 1237139) (lf 139100905971869) (lf 1153043564894748832) (lf 3178845)) (node (lf 1351717) (lf 180325276237832) (lf 140203773452495) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 136353669906516) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1744981) (lf 141304358756543)) (node (lf 10035389090457605750792) (lf 12013854871) (lf 14832853149) (lf 3309867)) (node (lf 14563844233) (lf 4228358193) (lf 1612349146651181126) (lf 3211631)) (node (lf 56628003282983) (lf 1794243) (lf 1007667) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 16912449643) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 1761367) (lf 3227907)) (node (lf 10403111059) (lf 1531963) (lf 6376054863) (lf 3473729)) (node (lf 119859250954395) (lf 1613893) (lf 15638257833) (lf 3473785)) (node (lf 26940786663433) (lf 14832738501) (lf 3080313) (lf 1925283))) (node (node (lf 2751537157) (lf 97318457376912) (lf 1777879) (lf 3293455)) (node (lf 14295408787) (lf 68723570860085) (lf 14967054497) (lf 3293515)) (node (lf 6375858199) (lf 56630687948871) (lf 13429788191944845393964) (lf 3441023)) (node (lf 385069) (lf 100949364644900102929432590) (lf 17114833147) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 1597547) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 5839167571) (lf 1153060608667254972)) (node (lf 918828892453707908) (lf 101716973625493) (lf 1810525) (lf 3211559)) (node (lf 1761431) (lf 1135011022429847708) (lf 1892579) (lf 3318163)) (node (lf 10773132750418740527108) (lf 876621) (lf 1076488969238724782) (lf 92369446043676))) (node (node (node (lf 13221601413) (lf 14362173526) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 1531270608053633044) (lf 1153061709118554302)) (node (lf 7674638247921714299016) (lf 101167016493206) (lf 14832803997) (lf 3309875)) (node (lf 828750302433935496) (lf 175926021685296) (lf 1612349146650951718) (lf 3441009)) (node (lf 11745435815) (lf 5436448837) (lf 1666398938913718322) (lf 548899))) (node (node (node (lf 11208302727) (lf 138555109113976) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 1540282755446259734) (lf 3318163)) (node (lf 1220629) (lf 3959840795) (lf 14967070935) (lf 3178821)) (node (lf 51131384569877) (lf 14295867589) (lf 893035) (lf 3187075)) (node (lf 1333091880732508168) (lf 14832738445) (lf 140754200363224) (lf 16912769148))) (node (node (lf 11342520455) (lf 3557187603) (lf 16711885013) (lf 3178773)) (node (lf 14295474325) (lf 4094009373) (lf 14832836817) (lf 3391829)) (node (lf 1319069) (lf 127007486173319) (lf 139104127393965) (lf 85771570872336)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 17114816699) (lf 116560312827956))))) (node (node (node (node (node (lf 155655) (lf 136351522422836) (lf 155655) (lf 155655)) (lf 1433763) (lf 14966972559) (lf 1711436586065690684)) (node (lf 1155085) (lf 1466515) (lf 6241869851) (lf 3440925)) (node (lf 117108525670533) (lf 68723570810909) (lf 17248788641) (lf 3359063)) (node (lf 319523) (lf 1035945575395639430) (lf 7449927727) (lf 9664225296))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (lf 12684992677) (lf 14430150867) (lf 1720444884831944766)) (node (lf 3154239495) (lf 846776247694688404) (lf 51132995575837) (lf 3408169)) (node (lf 14563860629) (lf 8523341871) (lf 129757943185572) (lf 3342691)) (node (lf 11342749829) (lf 1695949) (lf 7315529777) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 119311307415701) (lf 17249067261)) (node (lf 1543675923) (lf 16711622837) (lf 139103053717661) (lf 3506485)) (node (lf 972878685320413320) (lf 581699) (lf 127008828350631) (lf 3359091)) (node (lf 15503581351) (lf 5167947789) (lf 1859763) (lf 14228414548))) (node (node (lf 11208417415) (lf 401449) (lf 972895731106496662) (lf 3514795)) (node (lf 46731190509573) (lf 16845889723) (lf 140202699612375) (lf 3457353)) (node (lf 6936696433977169445004) (lf 1630279) (lf 1958123) (lf 3416479)) (node (lf 101716705222821) (lf 6376005711) (lf 8523849851) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 663631) (lf 141304224768189)) (node (lf 86321394720901) (lf 29140480991253) (lf 14967087323) (lf 3522847)) (node (lf 5838659603) (lf 139100906021021) (lf 999920078052524192) (lf 3490135)) (node (lf 1368227) (lf 180325276237892) (lf 69826438291535) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 14430134419) (lf 141304358985919)) (node (lf 113261375783055) (lf 12819308711) (lf 12839492372788972978204) (lf 3162411)) (node (lf 14564139159) (lf 17114325179) (lf 1892455) (lf 3260781)) (node (lf 6641602578041397330052) (lf 1695939) (lf 202317387923504) (lf 136349911810076))) (node (node (node (lf 1543626759) (lf 139653412798566) (lf 1543626759) (lf 1543626759)) (lf 16040452239) (lf 972894631594852500) (lf 3162371)) (node (lf 10134659219) (lf 12416622761) (lf 6376087639) (lf 3375425)) (node (lf 120407060603027) (lf 1630403) (lf 1044962122311188646) (lf 3408249)) (node (lf 1384489) (lf 14832771277) (lf 3080313) (lf 15436374118))) (node (node (lf 1122313) (lf 97318390276241) (lf 136903762043093) (lf 3211529)) (node (lf 10182981046450943836164) (lf 4094124085) (lf 14967087265) (lf 3195211)) (node (lf 8117414157133615890572) (lf 6912925767) (lf 8389501005) (lf 3359103)) (node (lf 8560118009301034123428) (lf 5302181903) (lf 8523833403) (lf 11275165736)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 14027432081) (lf 1153060609606910140)) (node (lf 112710479093893) (lf 1387137825643986964) (lf 14967070875) (lf 3260709)) (node (lf 14429642899) (lf 139100905906333) (lf 1153042465383121056) (lf 3277149)) (node (lf 29140078370853) (lf 180325276221448) (lf 140203773452463) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 138552693194836) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 51132995510293) (lf 140204578693311)) (node (lf 10035389090457605734408) (lf 12819161239) (lf 121510733455517) (lf 3326251)) (node (lf 14564139157) (lf 175926021685296) (lf 1612349146651181094) (lf 3285391)) (node (lf 56627600613383) (lf 1925339) (lf 811091) (lf 11275624488))) (node (node (node (lf 79187223900077411688054791) (lf 16913358972) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288719401) (lf 1540282755446358086) (lf 3252619)) (node (lf 14161207443) (lf 4094124083) (lf 8523604055) (lf 3506497)) (node (lf 119859250946194) (lf 5704884293) (lf 136904835915945) (lf 3506553)) (node (lf 26940786647049) (lf 15906480325) (lf 3080313) (lf 16643981347))) (node (node (lf 2751602697) (lf 97318323159184) (lf 16711885015) (lf 3457297)) (node (lf 117108525670547) (lf 4094074925) (lf 17248805073) (lf 3342667)) (node (lf 1288081174635429910) (lf 56630151012359) (lf 16980484301) (lf 3473791)) (node (lf 483373) (lf 14027448519) (lf 16980599003) (lf 139649252048936)))) (node (node (node (node (lf 873787397950718084) (lf 1925315) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 6107603027) (lf 2089087)) (node (lf 1171471) (lf 103915996881045) (lf 68725718605909) (lf 3227943)) (node (lf 14429642899) (lf 1564735) (lf 15906709701) (lf 3514795)) (node (lf 99517413531813) (lf 745551) (lf 1144045712696787118) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 12544200348022960848916) (lf 1153061709118423230)) (node (lf 7674638256168252850316) (lf 104465954029718) (lf 16980353229) (lf 3375413)) (node (lf 972865490509791368) (lf 21475344432) (lf 13208364209366475784230) (lf 3457393)) (node (lf 127005338443943) (lf 6241787981) (lf 2056419) (lf 1597475))) (node (node (node (lf 13355786375) (lf 139654620758136) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 12617996332616565440534) (lf 3326211)) (node (lf 29139004465171) (lf 94905178124558541550665754) (lf 17114587355) (lf 3227973)) (node (lf 10478020865789331144716) (lf 117111747289221) (lf 909419) (lf 3219847)) (node (lf 1333091880732491784) (lf 15906480269) (lf 140754200363192) (lf 17046683683))) (node (node (lf 9731907717) (lf 11289668610479358230546) (lf 2040025) (lf 3277077)) (node (lf 12147925125) (lf 8389107757) (lf 17248788697) (lf 3424597)) (node (lf 10805813393) (lf 127008023044231) (lf 1135037413930401964) (lf 9663963152)) (node (lf 1433773) (lf 14966972615) (lf 9372081034554964132026) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a2f9c5630be5 0xa0415d486386de 0x4140d182a890cb 0x21a62f3862690cf) (w 0x59a435c41d08b1 0x10e2436c2270452 0x189a437c6050b66 0xf6404d48718b66)) (q (w 0x21ce27484628137 0x1d9243ac7710e0d 0x171c2a648778ece 0x21ee2c1862490f3) (w 0x18ea43ec1a5054d 0xb8c0ab487f8b82 0x1162440c16902de 0x170422648838b76))) (q (q (w 0x17d430a48858c2a 0x222620e843a910f 0x1d8c445c7710edd 0x179c26b86090c4e) (w 0x1a163b38684911b 0x174c3b787710e99 0x2246081844c911f 0x224e38387710df5)) (q (w 0x1cba44ac7670da1 0x17d430c472f8e6e 0x19ac3a385bc912f 0xb3c16887f28e8f) (w 0x17d418986189133 0x19142ee489b8c8e 0x227e3a986c2913b 0x228639687410e19)))) (q (q (q (w 0x1b02451c7670df9 0x1b0414b48a5912a 0x1d4c37f48a78cc6 0x188a455c6871153) (w 0x22be22b88ad8b66 0x22643f182d3100d 0x22c62fa86169133 0x225a459c7710d9d)) (q (w 0x227c14d48b58c8e 0x1e9245bc3370da6 0x1ce245cc79f0206 0x22f639488bb8ee2) (w 0x1a2232ec65d0d05 0x40c40446838cce 0x40c41c4689906e 0x1d9c39d48bf9016))) (q (q (w 0x174c33387568e77 0x1ad438e86f49183 0xaf2461c1fd074a 0xfcc45748c58382) (w 0x67c15443ef87de 0x7f433086b6915f 0x1b043b3874e8d6f 0x23260e082be918f)) (q (w 0xcfa465c2870575 0x3f43fe48cd863e 0x113245cc8b901f6 0xb243f148cf898e) (w 0xb243ce48d1858a 0x235610f821091a7 0x7a46bc7670d81 0x1fba411c7d91046))))) (q (q (q (q (w 0x1c7c36348d98592 0xc5415148db8e06 0x237e197821091bb 0xcfc470c8b30edd) (w 0x2396452834091c7 0x1d42473c71f0e05 0x23ae36988e98ea6 0x23be19f88ed8ba2)) (q (w 0x10f4478c8a30e9d 0x23d620e88f38ba6 0x1ca247bc17d027d 0x172415e48f98ee2) (w 0x23f62fb849a91f7 0x7f247fc5bb0879 0x12ec45a46b58d6a 0x16b445d876e9203))) (q (q (w 0x10c40a7849a8edf 0x10c647885ce829f 0xaf245dc8e110f5 0x2372481c18f0322) (w 0x45400f48dd8502 0x1da2482c82b0232 0x1d4c3b44907913e 0x241e48386089213)) (q (w 0x113a485c49d0c11 0xf44292490d86c6 0x22543b2490f879a 0x51a489c33b1223) (w 0x1d4c369491581f2 0x19a43b649178d52 0xb1c2f149198c12 0x24762dd82949237)))) (q (q (q (w 0x76248fc2670681 0x1d4c3854921832a 0x115c491c7750e17 0x249e3a986e4924b) (w 0xe52494c5f50c75 0x1952495c6650dca 0x24b600586b30e96 0x1494294822b0afd)) (q (w 0xc4e1898210925f 0x1142354c7530d51 0xc341894931893a 0xc4e1948868861b) (w 0xa92499c363125d 0x1d9c37149358502 0x15dc29346e38dfa 0xc3c18b8210926f))) (q (q (w 0x24e60d28526861f 0x197a49dc2490161 0xa142e5465f8cc2 0x1c3e38f870e8cc3) (w 0x19ae335870708ad 0x84249ec0d902d5 0x132c189493f850a 0x25062f386048627)) (q (w 0xcea4a1c5e70c11 0x251e14a8945914a 0x8424a4c267067d 0x2444303494b8bfa) (w 0x181a4a6c2fb0682 0x1c7c374494f8ae2 0x22a6454876892a3 0x254e30485b30875)))))) (q (q (q (q (q (w 0x199433387690e06 0x2a333c6c30d8e 0x10ea32ac6570caa 0x1da42dd86650dfe) (w 0x195e3338609052a 0x19962b681950a59 0xaea361c3c50c09 0x1c0e0c781c7127e)) (q (w 0x1ab23b4c2810541 0x6fc10846ad8cd2 0x255618f8624837f 0x7f2334c6690d91) (w 0x6a43b446c9925a 0x255e1638934925b 0x16d4333c6670529 0x1ace35981fc92b3))) (q (q (w 0x842378c6f10749 0x1832185c3110616 0x16cc304495b9222 0x198c37e87650872) (w 0x1cfe3a0873e92bb 0xa8a4afc03f0545 0x183c2e54961844e 0x1b9e3a086e68c1f)) (q (w 0x1da24b1c08f02dd 0xb1c4324965858e 0x25a62bc852692cf 0x2a4b5c5b50c4d) (w 0x1aaa327c6510c9e 0x15ac4a546518e82 0x252e2fa863c8d57 0xe0a44ac8950df9)))) (q (q (q (w 0x22cc3834383869e 0x22ce21384648e0f 0x14a24b6c3290675 0x246436c496f86c6) (w 0x25c604880be9233 0x25ce14a85b50c11 0x198e33186c10eca 0xaea0f0c1e10a4d)) (q (w 0xd8c22946c184f2 0x25d60ba833a8ecb 0x25de21582870b95 0x1b1e3b586c712e5) (w 0x11f44bcc2cd0bc5 0x25f603f80ba92f7 0x1e52352c7710d49 0x3a4333497f84ca))) (q (q (w 0x25141494667860e 0xbac17485ca928b 0x15c4182860685d3 0x260e037813c9303) (w 0x25f24c2c70b08ad 0xb8c18d4987811e 0x262e135833c9313 0xc724c6c2650681)) (q (w 0x6b4152498f844e 0x35e06b84329323 0x246a4c9c2cd0bbd 0xfdc287499588fe) (w 0x26662b685aa932f 0x199a4cdc3010681 0xca431346678952 0x18224cfc4d7133b))))) (q (q (q (q (w 0x12a444489a19152 0x18aa4d1c30701d2 0x172a315c5350b62 0xedc2b4881f01ae) (w 0x16dc29a40d78ad6 0x12a444443b788b6 0x269e23985e0934b 0x268625489a10875)) (q (w 0x160c31149a98bce 0x26b6254843a9357 0x52e0a5814d1185 0x1dd20a6c76f0c45) (w 0x11e42f0476f8ea6 0x7fc1018332935f 0x26ce28e854e9363 0x165c10849b58aa6))) (q (q (w 0xa044af8964936f 0x10b426e846292bf 0x47c21784669373 0x26f626b885e9377) (w 0x26fe43588930875 0x116a4e0c4130f09 0xaf24e1c53d1142 0x167a4e2c06900d6)) (q (w 0x8a40b749c78802 0x163c2c888c29393 0x272e2db853a8b23 0x1cf24e6c51d0a99) (w 0x91c0e649cf8ea6 0x27462e488fb0576 0x5124e9c7390b59 0x224c22d49d580ba)))) (q (q (q (w 0x224e20e836f1112 0x10e24ebc5b10a69 0x1dbc39549d98712 0x5362f3814c8edf) (w 0x240a396c7410e59 0x12d428849db823a 0x1a9439449dd89ba 0x1ca61b385508d4b)) (q (w 0x21824efc40d0a2d 0xaf24f0c84309ae 0x5024f1c4670a8a 0x114a4f2c1450066) (w 0x154c2f149e7893a 0xa8c170898e93d3 0x11fc4f4498f854a 0x1b964e786e493d7))) (q (q (w 0x1824484c9090ea1 0x27be2f389ed8b9e 0x11744f8c8750e99 0xf824f9c36f0b9e) (w 0x27c422c49f586aa 0x10744fcc5cf13ef 0x27f623688b293f7 0x23c62e788f10875)) (q (w 0x14f24ffc56d0a55 0x160c4174a018d4a 0x235612188d49407 0x1ba2502c05f0a9d) (w 0x10c44d646e99182 0x281e4f885ce9183 0x27ea504c103089d 0x104c1cb4a0b89ae))))))) (q (q (q (q (q (q (w 0x283e1e88516941b 0x52a32fc65f0015 0x2260b081630112 0x14aa508c4e308d1) (w 0x1dc1cb4a13844a 0x474505883e942b 0x72c15e4a0b821a 0x28661348796942f)) (q (w 0x58250dc2e10665 0x1c24343845702e6 0x1bf437f87670ea6 0x1bfe194888c8d0f) (w 0xc72446c33111bd 0x92c15c48df8412 0x17d4198863d143b 0x219412382bc943f))) (q (q (w 0x23843144a218502 0x16b437283949447 0x173a372c4130b06 0x288450d4a258e9a) (w 0x10744604a1b90ca 0x1bf639d86fc9183 0x1d4239dc9610549 0x138c2324751939e)) (q (w 0x273e18f82be92c3 0x160c2d54a278362 0x28ae27d81449453 0x1bfa44ac8950679) (w 0x2642516c3010952 0x1b6c36c4a2f81fe 0x1dec518c33d0db3 0x28d6194833c9467)))) (q (q (q (w 0x116251bc88d10c9 0x179c26b899f1246 0xa0450d82a29247 0xa0450f830c9437) (w 0x28ee03382b89473 0x1caa51ec76f0c51 0x12ec226472b8ea6 0x28fe07489ac8ea7)) (q (w 0x26124dfc41d137d 0x267a4c2c77509ae 0x290619485e71466 0x267a347c6db0d1d) (w 0xca44774a438bce 0x291e36c833e948b 0x238e521832911c5 0x1854524c5bf0a55))) (q (q (w 0x26e01e809a9497 0x17fa031c0631275 0x159c2ce45ff8ad6 0xe061a783808b3b) (w 0x10ca1c2c34f0709 0xd341b2443386a2 0x7360c781cc86cb 0x167a1c3c34f070d)) (q (w 0x15942bf459f8ace 0x6be0c681ae8aff 0x271a46ac18d11a9 0x15742ba493b8ace) (w 0x6e60c381b88aeb 0x9fa0ddc1870375 0xd141ad427f8312 0x164e2af859286b7))))) (q (q (q (q (w 0x66a28dc5610a35 0x6140ce419b830a 0x24163f08904833b 0x261a4afc2c712bd) (w 0x134c1f7498782f6 0x16462af859087df 0x2a32dc65b0015 0x196400546538ca6)) (q (w 0x15e33680568017 0x7f2066c67b0199 0x1ac40fe46598d5e 0x90635c824083fb) (w 0x9fa336c6bb04fd 0x1b2c16f427f8d7a 0x19ee37683a485bf 0xe92357c6ef0749))) (q (q (w 0x1bd41d246b18de6 0xe9637b83a48d73 0x12321fac6f907e9 0x1c8c28d448d8e26) (w 0x1af6393851a8d77 0x146a365c7250a35 0x1d242de451b8e42 0x1bb63b085f28b7b)) (q (w 0x1a322f9c75b0be5 0x1dc41fa468d8ee2 0x12363b8848c87eb 0x16f216fc76705bd) (w 0x1d0433b45bd8ece 0x15e38f80568cef 0x1a2a066c71f0199 0x1b6c33c468b8db6)))) (q (q (q (w 0x90636d82408cf3 0x196234dc75d0d35 0x1d7433d46598eba 0x146e3ae851a8cf7) (w 0x1a4a2f9c75d0be5 0x1d7c32946938ebe 0x7f63af81fc8ca7 0x1a52357c75f0d5d)) (q (w 0x1d2c34f46958e96 0x1b6e3a586de8d3f 0x1a5a35dc74b0d75 0x1cdc00546978e6e) (w 0x1ac639b86b08017 0x19ca338c71d0ce1 0x1c7433a46738e3a 0x196e38e865a8ceb))) (q (q (w 0x1a8a35cc71d0d71 0x1b3434046a38d9a 0x1b3640f801e8d03 0x7a1d7c3af003d) (w 0xd3400f435186a2 0x1b7e3df801e869b 0x7a377c81d003d 0xd3c00f43438686)) (q (w 0xd4e1a9801e869f 0x7a1d4c3a9003d 0x1f9c00f43b5876a 0x1bd6407801e8de7) (w 0x7a37bc827003d 0x204c00f46f99056 0x1c7640b801e8e27 0x7a38fc7fb003d)))))) (q (q (q (q (q (w 0x1e8c00f47218f12 0x7600e83b8803f 0xee2391c7c30771 0x641dc40138026) (w 0xee63ea87228033 0x1b7a366c7d50d99 0x1f4c37741838306 0xd0e3e083428dbf)) (q (w 0x1af21a9c19306a5 0x62c36546bd8316 0x146e0c5851a8d97 0x1bca35dc18b0d75) (w 0x1f1c37a46ef8f6e 0x1bd63ee86f68de7 0x1c4a37bc7e10df1 0x1f3c38e46f98f96))) (q (q (w 0x1c763dd871e8e27 0x7a38fc7810e41 0x1c0c15f401f8f36 0x17144ff860c8e07) (w 0x1c86229844f093a 0x1ec2391c8ed0681 0x1b22392c2f905f6 0x664393c27d04f6)) (q (w 0x208a39bc29b052a 0x214c0098019003a 0x46408a834c8e83 0x1d2e33186d08e93) (w 0x3a417c84a90682 0x46408a88228eb7 0x1d7e0e1854e8ebb 0xc1c51f86871125)))) (q (q (q (w 0x12a41b7841d01d2 0x137c27280188d0f 0x1d9e11686188ec3 0xa523b8c24304e5) (w 0xa923c0c5d1118e 0x223415d47898506 0x174c475833a8f47 0x1c8a3e1c3290f7f)) (q (w 0x3a447947e785f2 0x3d408086ee8ff7 0x204e17c87c2901f 0x195240bc36f1001) (w 0x116422e842506e2 0x135426786b8903b 0x209e2c18800903f 0xa92415c26b11dd))) (q (q (w 0x1e7a4e3c2810346 0xd42526c2fb0602 0xd32527c8fb0382 0x114c4488a518856) (w 0x46408a86ee94a7 0x46408a871c94ab 0x173c3a885ae94af 0x70c2a64a598826)) (q (w 0x2396472829294b7 0xa5252ec03f0541 0x297e46b88a311fe 0x1b2232bc9590cad) (w 0x18fa364c1b5036e 0x16042d549598bea 0x298e2e0846694c3 0x29962c084cb0c75))))) (q (q (q (q (w 0x299e2ae855f0b55 0x29a60c3818503b1 0x15d2535c04706a5 0x1d52398c6b90e62) (w 0x10f2536c5d90ca2 0x132c3134a6f81ba 0x4c00c86f694e3 0x127421d4a7390b6)) (q (w 0x15b42d44a758c36 0x29e62c1853494ef 0x15742b1860710a9 0x29f606e844c94f7) (w 0x189253fc5eb0c11 0x10e2540c2370472 0x18a2541c349068a 0x76a542c2370472))) (q (q (w 0x29fa543c187030a 0x14c29d4a7f85e6 0x157c3114a8980a2 0x17bc3134a8b8ac6) (w 0xbc40af4a8d8646 0x2a3e176833a85e3 0x2a4617983210675 0x189a549c1cb0581)) (q (w 0x132c2344a95863e 0x17943214a9786ce 0x2a6e192833e9533 0x1d5254ec5ef0c49) (w 0x21ba54fc5d50e5a 0x1822550c3bd0782 0x97435a4aa38bd2 0x6437c4aa584aa)))) (q (q (q (w 0x2a9e41f801d0026 0xcfc48bc91703b9 0x2aae2df86429553 0xcfa556c41f0871) (w 0x17e430d4a239446 0x2ac64458626955f 0x250a559c36708d1 0x6cc0ee49139226)) (q (w 0x216c00e8a72956b 0x109c237844c94e7 0x2ae60d88aa8956f 0x216a55dc4010c85) (w 0xa8255ec56b0c76 0x2af255fc191031a 0x256c1a04abd8ace 0x27424adc2ff0ae2))) (q (q (w 0xa8a560c4611206 0x9342ce4a5d94ba 0x2b164ac89291587 0x22ee2f388bb067d) (w 0x188a563c42f06a1 0x24c0b74ac98bce 0x96612c8a9a9597 0x2a6e1f483e50a69)) (q (w 0x2b361a38345071d 0x2b3e0608031017d 0x174a568c4e708c5 0x16cc4f64ad38e9e) (w 0x2b5e17d860695ab 0x2b662a084010709 0x2b6e31782e70bfd 0x2fc06080310139)))))))) (q (q (q (q (q (q (q (w 0x2b7e07d82a295bb 0x1782570c64b0bc1 0x1840584ae38c92 0x10744784061880e) (w 0x2b96265845691e3 0x114a573c47f15c1 0xdbc3724ae98976 0x2bae02f83848dcb)) (q (w 0x2bb6232846709c2 0x2b8a502c05d1409 0x1740a14aef88fe 0x16cc22c4af1857a) (w 0x2bd608e846495e7 0x218a57bc5790c2d 0x23ec2334af990ea 0xffc1c24afb823a))) (q (q (w 0x10bc233846515fb 0x16141b5853495ff 0x2c062c1862886d7 0x51a581c11b0289) (w 0x260a582c14100b6 0x2c1e21e839701ba 0x2c2607880f90ddd 0x119a50ec24d1439)) (q (w 0x72c4da4b0b884e 0xa0451d8966961b 0x2c3e03381cc9477 0xda41f7c3ef07e9) (w 0xfd644588750b12 0x112a450c8a10a69 0x28743554b1186aa 0x287644686410c7e)))) (q (q (q (w 0xeda082c1051321 0x18921dbc87511f2 0x37439d4b138ede 0xc46188892c962b) (w 0x1892496c1211615 0x10ea58bc5e7111e 0x1132244c4830912 0xe1258cc44b0082)) (q (w 0x20448a4b1b8a3a 0x224623d8890922b 0x116a58ec40d1599 0x2c860868b1f940e) (w 0x265a591c349068e 0x25c440499789c2 0x23ce06e88f2812f 0xd0a592c4e50c81))) (q (q (w 0xa52593c01d0026 0xd1c1c94b2981d2 0x8ac0d74b2b868a 0x2cb62ca85508457) (w 0x186a374c6e91655 0x2a7c29a44c7898e 0xc409f4b2b8b06 0x1452018c0f902de)) (q (w 0xffc2334b2f882a 0x11bc2324b3188ca 0x2cd62bb861c9667 0xcfa59bc4790ea5) (w 0x160429a4b3984ca 0x1dbe3b785349677 0xd2c1a3858310f6 0x2cf44f48814967b))))) (q (q (q (q (w 0x26aa59ec8250bce 0xd2c1a385830ede 0x154c2ee476f8bce 0x2d0625c8452967f) (w 0x2d0e231806908c9 0x2d0a5a2c37b08d1 0x14d25a3c42708de 0x19c2334b49947a)) (q (w 0x2d360be85109697 0x2214574851f0bb9 0x1dbe26b876e910b 0x2b0e31d8ac30c7d) (w 0x233a5a7c0dd0529 0x109c2388b5181fa 0xd24479813e96a7 0x170430c48f3868a))) (q (q (w 0x1264249844c96ab 0x2d66049888096af 0x18725adc5c11685 0x10ac2264a0f941e) (w 0x206c00c8b2696bb 0x2d1608d8b44964f 0x8bc2bf4b5f89c2 0x2d8e28e852896c3)) (q (w 0x2c9a47ec4dd11f9 0x1bc3744b6589ca 0x13742708b2696cf 0x2dae22b881096d3) (w 0x126e26f85fb0935 0x2db61fc83fb0c81 0xf4422585c10c29 0xbfc4a74b6f879a)))) (q (q (q (w 0x9ac20985ac929f 0x2dce0c0878716e3 0xd0a5bac42d1685 0x155c2f14b7781ea) (w 0x2de649386d28aaf 0x1f925bdc2670b59 0xa4a5bec33f04ce 0x4045bb4b7f85f6)) (q (w 0x1f4040834296ef 0x2e0e1c284629703 0x11925c2c42d08c9 0x2e262168b8796d2) (w 0xfe42344b8b823a 0x4745c58b2707ee 0x1e1c4c387a09717 0x1fe437480770ff6))) (q (q (w 0xd0c0d381ad0fca 0xdec2018529101a 0x11a42e28427085e 0x4741a2834908ca) (w 0xdee5b489791042 0x2e2c1bd8b89164d 0x12e4225437b823a 0x50a5c4c42716d3)) (q (w 0x1dc3fd80dd11a2 0x228c3c387a1087a 0x23cc3a7818102fa 0xd141a485cf0dd2) (w 0x4741bd8b89101a 0xaf21bdc9791042 0x70c5764b8b850e 0x2e04143842f057a)))))) (q (q (q (q (q (w 0x2d9c1bd4b8d823a 0x14921bdc9791042 0x8ae2e285290456 0x2e3e1668b671041) (w 0x43409f817d0f41 0x10f422d80dd01d2 0x1d3c3a688a310ea 0xd141a483470ba6)) (q (w 0x14ec0e887e69723 0x654294851d102a 0x1d3433488f90536 0xbe41a583470eb2) (w 0x3f406e87a10ba6 0x2e3c5c8880d089e 0xb3441082c90fca 0xdec40882c50ff2))) (q (q (w 0x2094392860c83a3 0x21dc24e84bb097a 0x15b422985d30e9e 0x171411585250202) (w 0x2e3c5c8880d03a2 0xb3416487f91042 0x7461bd8811058a 0x1fe45c7c2f90675)) (q (w 0x228c21e880d0206 0x174c3ac874f0db2 0x21d422d845702ea 0x5f406e87a1144a) (w 0xd1c59181450286 0x20440e883450692 0x7c21bdcb6706f6 0x2e460d38b238386)))) (q (q (q (w 0x7441bd85e31041 0xdee08c8af083a3 0x20943b78ae31051 0x99c19e476f95ce) (w 0x99c2c18a2295e3 0xafc18f86351052 0x132c1ff838500d6 0x20543f2846708ca)) (q (w 0x160c5a44b93823a 0xc7c31a84cb1052 0x17244e282bb08d2 0x204408e8b9313a2) (w 0x27a42f088150ede 0xd2c3e083470ab2 0x29bc0a141d183a2 0x1ba43a7806f1146))) (q (q (w 0x18d61a283490baa 0x119424783ff164d 0x109c5c4844b08ce 0x6043c34a6f823a) (w 0x18d44064b49828a 0x4740e8882114de 0x10ac0408a4e94df 0x2e263e0844f0286)) (q (w 0x60456684130f0d 0x5142e7875712a2 0x20345c480f51702 0x1dc5a446358c6a) (w 0x18d43f286e900de 0x204459081d11042 0x20841a4834714de 0x2c7c40841d183a2))))) (q (q (q (q (w 0xd241a3810d023a 0x29be18f8af08c6b 0x1e840be8b6711e5 0xc7c19c48f38ff6) (w 0x20540e582c11643 0x9e40e981d70a76 0x1e8417c82950536 0x3d408080fd0686)) (q (w 0x23e40c0813f01ba 0x1d343c386d90cd2 0x175403780770eb2 0x1f941a583470dd2) (w 0x208416287f90592 0x20320e9c1d1059a 0xd141a481d311e6 0xb3441082c50ff2))) (q (q (w 0xb34410863503a2 0x11fc41041d183a2 0x23ce0e8863503a7 0x60409e82c916f9) (w 0x2b3403784130f0e 0x116c22b81750dd2 0x37436c887512a2 0x23d43ac874d0eae)) (q (w 0xd141a483470ba6 0x203423a881111e6 0x4f2479c1d108f6 0x135c22b48f581ba) (w 0x60447a4b499022 0x23d64518787087a 0x2cae1a583471655 0x19c603c86710d41)))) (q (q (q (w 0x140ea80b30372 0x5d419f41d58012 0x11d4408845b08ae 0x8f40ea8349068e) (w 0x254429d8535159a 0x1d5c36c887511f2 0x175437487590e9a 0x74a0eac34b068e)) (q (w 0x17820e8c1d111e6 0x12ec22541d38c8a 0x2d9e323888691e7 0x70c15e4b7d8976) (w 0x2e5608182a49713 0x10c3a48a371435 0x1f040818b950e76 0x2e5e14081d11036))) (q (q (w 0x2e6601b80410285 0x5040c08b8d0109 0x74408e8b990286 0x17402f8afa971b) (w 0x2e6e1b187489733 0x2e34445899f1021 0x50c03783930dc2 0x2e361a2834716ee)) (q (w 0x1bac133831f148d 0x1741c987e5057e 0xd1c0a1806f00fa 0xc7c59e4a47868a) (w 0x17437482bf1042 0x222c4cf4b3d80de 0x2b342d08b72973b 0x1d8c37087390c0e))))))) (q (q (q (q (q (q (w 0x180459e8145173a 0x2e1c4084b3d8bce 0x3f42228a4d167a 0xd745c68a470206) (w 0x1c8a222c5e703a2 0x2cf617d8a4784ce 0xb243fc88210fca 0x11ec22282c5059a)) (q (w 0x11145778828888b 0x9ac475834096e7 0x2e365268b878bae 0x2e5c0c0817d0f0e) (w 0x2084374806f028a 0x143a5b9c47b16e6 0x4fc5bb84490ec2 0x11ec4a88181163a))) (q (q (w 0x1bc03b87570f0e 0x20843f286e90bae 0x20a45b982cd0592 0x7441ae881b088a) (w 0x1d86265850e888b 0x2d9258ec5e71739 0x221c31f83d709be 0x2d9625d85f50c8e)) (q (w 0x204c3d08b531691 0x1d3443a8349068e 0x2e5a5a4c445104a 0x22345b24b73858a) (w 0x191c45a8887045a 0x2dcc3fc8b491052 0x74440d87c10976 0x2daa5a4c445104a)))) (q (q (q (w 0x10141eb8b2709ce 0x256431e86150996 0x17d40e88349068e 0x2d265a485d6964f) (w 0x20845b2c2cd15cd 0x2e6c22288251692 0x2052222c1d10f82 0x1dbe23f89e90ede)) (q (w 0x271402e8a2b08d1 0x2e4c2e488fb13a2 0x27a44bc85e10ab2 0x1dbc408811d08ee) (w 0x934108476f8f82 0x68415e82bf050a 0x274640d87c10386 0x1d3a5a4c49d0c35))) (q (q (w 0x1764037807711ea 0x20841a283490dd2 0x1766222880d0ede 0x23d60e887c10e92) (w 0x27441438b8103e1 0x1f940e1854d057a 0x7443e0874911ea 0x17643f248f58a3a)) (q (w 0x23d401b80431646 0x1dbc410863503a2 0x1dbc31a882091eb 0x20840ea81408c6b) (w 0x99419b41d58ede 0x6043d0878702ba 0x75415f831f02fa 0x10e429d80dd0362))))) (q (q (q (q (w 0x1b6445188f9087a 0x17543ac874f0e9a 0xd141a483470c6a 0x2084222880d0696) (w 0x3cc15247878ede 0x174c41049d1834a 0x10f4451874f0ede 0x20341a2834901ba)) (q (w 0x1fec3d04b6b888a 0x1fe45b581d502fa 0x1d241a1828713a2 0x7441a283490f82) (w 0x1dbc4108445101a 0x23d440a87870fca 0x6c454f853a83ab 0xd1c01b804303e2))) (q (q (w 0x1dbc41081d10696 0x23d440a87870fca 0x223459588288687 0x1f415f81f10342) (w 0xd0c3a481d50382 0x23d440a87870fca 0x20840e8881b0f82 0x104c33841d18ede)) (q (w 0x14ec56685870372 0x1d5c47c89510a6a 0x20542ea86e90e9a 0x141a381cf0aaa) (w 0x1dbc410834b0012 0x18d42ec400583a2 0x18ea002c0050fca 0xd1c53c41d189c6)))) (q (q (q (w 0xb6c19c41d58696 0xa3c14886590b7a 0x1ef40dd81d9032e 0x1f941a580091032) (w 0x1d6435686d90592 0x175c3a788a3087a 0x1fe41a282cd1042 0x11144068005058a)) (q (w 0x16aa004c69b0692 0x240fa858b0aea 0x1d3447c839b03aa 0x20842eb87550e7e) (w 0xb243f28267059a 0xc5c4464009800a 0x20a432388b5164e 0x1c5438b872f0012))) (q (q (w 0x206c3e08825095e 0x1d3443a83a10736 0x3a43d08439093a 0x175c3a788a3087a) (w 0xd241a282cd1042 0x203400282c50ff2 0x1c8c4104009888a 0x1fe400482fb059a)) (q (w 0x6ea004c005058a 0x99c00441d58d3e 0x1600282c90fca 0x24d2004c229035d) (w 0x1bca16dc2c3034a 0x20cc00c8013003a 0x3cc07f86f28687 0x11941bf8ac68737)))))) (q (q (q (q (q (w 0x3e437943a188d2 0x24c0b4444581e2 0x107458f45d98982 0xf2424183a48c6b) (w 0x19c623c85dc8cb3 0x1d7a34dc043035d 0xc3c55746e98a3a 0x3ac32f472f8422)) (q (w 0x10b447e476f81c6 0x22344a547878966 0x8b417082108f43 0x7b23fdc6190c2a) (w 0xa5240cc03f0066 0x10b456847278e4e 0x209607f873a9037 0x23d608e847508d1))) (q (q (w 0x1ba247ec57b0a55 0x10242ce46e98aaa 0x82418d424f849e 0x1a945344a7983fe) (w 0x1f341b782670a76 0x1a960c581870aa6 0x2abe0c2818916fd 0xbe418f89670f71)) (q (w 0x2b1e36c8341067e 0x99c3bf80830f69 0x27a43e64acd84d6 0x2b1c194877b10f6) (w 0x504566817d0f32 0x1f7c2f382cd0286 0x11fc32586490fb6 0x4743e44ac781ba)))) (q (q (q (w 0x290c32487de959b 0x1f6c55786bf1116 0x1afe08e87c90c96 0x4544ab81ad0305) (w 0x2b1c35f87b90232 0x12744df46bf81ba 0x4545178182958f 0x2b9a517c2810232)) (q (w 0x2c5421d4ad1858e 0x61c1b7853a95cf 0xb1c5774b158316 0x1cb43bb8a42963f) (w 0x62c0c385830a6e 0x1ddc4aa8966964f 0x14dc3e4872d023a 0x154c3e68583164e))) (q (q (w 0x179c0c58187132a 0x2b443ed8b1f0fbe 0x1f7e08e8466830f 0x29a24aac3010f7d) (w 0x1d643568ad184ce 0x2cae3da8b278ba2 0x2dae0c387d70586 0x60a5b9c4e311e9)) (q (w 0x274415e80ff0382 0x2dac1408a2f05b6 0x61e0c387d71656 0x274608c81150305) (w 0x27e632184cb13f1 0x11624e6c1c71399 0x13bc0a048ad915a 0x28be5cc814489df))))) (q (q (q (q (w 0xa9258aca9f1629 0x15642ef4b2b8b92 0x2dde176861a96d7 0x14da5bfc3c5071d) (w 0x15642f14a3d947a 0x2e4e1eb83649703 0x177a5cbc47315c5 0x10041c14b9b8c92)) (q (w 0x1f409e4b9d8a9a 0x235c5574b9f8232 0x2abe56981870f72 0x1ed2569c2850571) (w 0x1ba25d0c5590d4a 0x11fc3eb4ba386ce 0x2e842f14ba5955e 0x2abc3eb82cd174a))) (q (q (w 0x2e8616585e2955f 0xbe43ac86690525 0x6240be87990ba6 0x2e960c387b9030a) (w 0x231e2e988c7052d 0x1ee40c4818501d2 0xca43144ba7830e 0x19ec2c484d31753)) (q (w 0xf0c25787150be6 0x7e421d843d090a 0x1d1c44587d10f7a 0x2abc20e818b0312) (w 0x15545ce418b974e 0x1f340e186e90a3a 0x1ed41648b9f162a 0x174c3ac86ad15a2)))) (q (q (q (w 0x11545d2818b01ba 0x6140c488c68317 0x1f5a0fcc1870f72 0x10c43eb8a250316) (w 0xb2c5b5418b8fae 0x1a944c9818a8be7 0x1a960c585f30f6a 0x6140c486bf052d)) (q (w 0x1a923dec1870f72 0x2abc3ed818b0c96 0x1a9626186188317 0x62c3e2864b0ce1) (w 0x19c62ac8aaf0fb6 0x99c53488a70d4d 0x178435f86710f6a 0x6140c4847d059a))) (q (q (w 0x62c3e281870f72 0x12ec5aa87528ce3 0xfe428b46a788f6 0x1f3617c87988d7f) (w 0x51c0a0808113a1 0x19c43eb81f901ba 0xb240c587c508f6 0xbe413588e48317)) (q (w 0x5f40c087990efe 0x62459387b50316 0x1ee433887d7030a 0x17b42de418b830e) (w 0x1e6646d843a8ce3 0x1f161ff81c30709 0x1b16362865115a1 0x11cc3628ba10f69))))))))) (q (q (q (q (q (q (q (q (w 0x1ed42ac818b0f92 0x269a362c7bd0d8a 0x1b140c587c9059a 0x1ef60c58acc8d8b) (w 0x283a3e8c04306c9 0x11b43a947db897e 0x11d43e448a7884e 0x12f422648c78316)) (q (w 0x11943e282bc91b7 0x60c21789bb050e 0xb240a18b990102 0x231c0c587c90f7a) (w 0x1b143eb81f901ba 0x4fc0bd87cc8307 0x231c03b877f0f7a 0x1ab4543806f0526))) (q (q (w 0x1d64334829701ba 0x1f5c0c187b50ba2 0x61c3dc81890d8a 0xd2c3654183830a) (w 0x61e1a586ba830b 0x146a0c4c34b0d79 0xf7c5b0418b8696 0xd2e1638a3a83f3)) (q (w 0xe6a28dc4271665 0xb0c4e3439b8206 0x1af61e78b6e8d77 0x19622ecc17f0bb1) (w 0xb245cf46598aba 0x1b2e00a8afe8d8b 0x1cc23bfc10314a5 0x98c4ad47318aba)))) (q (q (q (w 0xfd626983f48f6b 0x9d613a81ff04ed 0xfd213bc4a51541 0xf640b643f5881e) (w 0x191c49447b987aa 0x1f1616385e08f7b 0x16ec30488a91359 0xdbc29a47c98b6a)) (q (w 0x1f5e2fa85ca8f9b 0xb2408e89db0f45 0x231e1678ade9153 0x239603e81c103e1) (w 0x256e00a800d0215 0x10e24c9c36f08b5 0x21dc45184a50d86 0x193c33e80ec8d87))) (q (q (w 0x8540ce49ad8306 0x274631685ca938f 0x15444dbc567136d 0x1afe35f8510941f) (w 0x16b251dc4c30c35 0x23ca529c235047a 0xa0443e4a6988da 0x19c035846890fb)) (q (w 0x16c02f8468950f 0x17b4266862280b7 0x133426988c29543 0x10540094aaf8306) (w 0x60c0a54acd882e 0x2260c180888297 0x1cda2c8c1830b21 0x60c36447378306))))) (q (q (q (q (w 0x193e0c1864e8d93 0x194a005c1830015 0x60c32f46538306 0x19560c186548cbf) (w 0x1ad232dc1830cb5 0x60c35b46b58306 0x1ace0c186b28d6f 0x20720fec18303f9)) (q (w 0x60c461481d8306 0x2a960c18aa49187 0x1dba393c1830e4d 0x15645d041838306) (w 0x3c407c88228edf 0x5dc027817895a3 0x2b7e1b9853a809f 0x1162054c0a902f1))) (q (q (w 0x21e415e4aff8222 0x70c2aa854c962b 0x196c34c4b278a3a 0x6e25aac19b1667) (w 0x2b825b0c6b30d3e 0x1f40a24b6b88e6 0x2dbe48a875d1046 0x11925cfc65f0749)) (q (w 0x199a5d2c42f023e 0x5ba5d3c9a30b6a 0x6fa5d5c22f045a 0xb1451041bf831e) (w 0x46c02d813e975b 0x22ce08e88b2975f 0x12b633d87150959 0x2ec61d0838508d1)))) (q (q (q (w 0xa4c14a802b16a9 0x2ed60d5852c9767 0x2ede269836908ad 0xdbc1b881830311) (w 0x7fc10483189773 0x2ef616187689777 0x24fa5dfc0c71359 0x24fe15f87a3037a)) (q (w 0x235c25480e912e5 0xb144c8497390ee 0x15ec5da4bc181fe 0xd8415e87a30a8a) (w 0x2f0e4468642976b 0x2f161ed83d10a1d 0x2e7a594c2f91651 0x6c43944bc786ae))) (q (q (w 0x2f2e0e185509793 0x2f362b2856b0c2d 0xeb429287d10a4d 0x215a3e8c5690aca) (w 0x159c52d4bcf979a 0x152a52dc5550ad2 0x15a42b3854d00d6 0x277e4ef838e97a3)) (q (w 0x37407d88c10f59 0x61e0c386f09183 0x20ca5e9c55b0a49 0x51a460c1031182) (w 0x1b325eac145019e 0x21ea5ebc1150232 0x29b40ef4bd98bce 0x2acc29e4a6d80ee)))))) (q (q (q (q (q (w 0x159c2b5863c9567 0x2f762b888c297b7 0x23e414a85b90f99 0x73415c4bdf8cd2) (w 0xae458782ba97c3 0xd2c1408be0961f 0x2f8608081468697 0x1eb25f1c36f071d)) (q (w 0x18525f2c857098e 0x14925f3c5650ad6 0x81434dc5270d36 0x4f25f4c5690aca) (w 0x2f5c4654beb81f2 0x4641c148cb8d9a 0x2fbe5e08bd697db 0x2fc607980ff0d99))) (q (q (w 0x512033c06713a9 0xc045e749d5823a 0x2f3e129834105da 0x82c5f9c20504e1) (w 0x15a42b2893897eb 0x2fde51d87ac9273 0x201417d82f910ae 0x29a62138a6897f3)) (q (w 0x2fee25d84271631 0x2fd25fec8fb08c9 0x159c5e54a5b94b6 0x16c43e64bcb8ad2) (w 0x107453a4bff90f6 0x40c180883310ae 0x231c15187ad01ba 0xbb42b2856b059e)))) (q (q (q (w 0xbe417d8be494eb 0x2f962b2856b05da 0x79c14982790571 0xce418f8527032a) (w 0x3006271864c83cf 0x94c2b4856503cd 0x79c5f287d083cf 0x174c3ac86690db2)) (q (w 0x15ac271864283cf 0x24e44024be58ace 0x15ac0e841e783ce 0x11e43e841d18ace) (w 0x24e60f388530fa3 0x2e82601c3330571 0x79e0f388531272 0xa8415280fb0639))) (q (q (w 0x22cc265899c9273 0x8140f38270933b 0x73c13841e78416 0x17a424f8604980b) (w 0x14ac02082da980f 0x1c8a604c5690aca 0xb6c08487ad0602 0xeb42958c0906ca)) (q (w 0x215c12985690aca 0x302e32488530c8e 0x2014606c2fb0e45 0x215c0f48c0b181f) (w 0x1924323885304e2 0x79c129820b040a 0x304618f863c9817 0x159c2b582fb0672))))) (q (q (q (q (w 0x111c4ef4c1384a6 0x14ac1b283550892 0xeb460988051812 0x21241b785690aca) (w 0x25443ac86d914b6 0x74441f85d70eae 0x111c16d8c0e888f 0xbb41a0444784a6)) (q (w 0x277e1298bcd0893 0x111c0bf8bcf0f59 0x1d6436c89df10ae 0x8140f482730bae) (w 0x7a660581e70416 0x9ce2b3856b1821 0x82c10281e904e1 0x214c2ac827083d3))) (q (q (w 0x79c105820503d2 0x9c647d846a83d3 0x111e0f3855917e9 0x277e2338aeb027d) (w 0x15942b5828117f1 0xca419c8c0305da 0x1d6436c8bf503d6 0x79c129820f0416)) (q (w 0x214c2e881e910b6 0x1b240ec41e7888e 0x7ae0358b4a83d3 0x15a42b281e303c1) (w 0x1ac1c241e183ce 0x11d41b7883e83c7 0x111e08e8a1083cf 0x230a52dc1950525)))) (q (q (q (w 0x7845f94aeb8b0e 0xb2c5f441e18416 0x2f3626187ac9697 0x2d2a5e7c5e70c0d) (w 0x1f442f14b4b858e 0x78c5fe47d19696 0x22f645e87cc9697 0x2fa63e885590fe1)) (q (w 0x26aa5f9c4eb0c29 0xbec2f3834111c2 0xd2c570880510ae 0x216c2c18a23063e) (w 0x73c133820b15c6 0x26aa1a5c84917d2 0x1cac3e64925924a 0x26ac49287750b6e))) (q (q (w 0x135c492c36f0b06 0xd2a5f4c5e71092 0xd2e23f87d10aa6 0x132c08e8b4b11e9) (w 0x1f442a983b30696 0x2fa441f434b88fe 0x11fc57088570696 0x1f442a98aef10b6)) (q (w 0x28cc5ec434b859a 0x14aa570c3290fa3 0xfc0d74b4b832a 0x2fd613d829297d3) (w 0x29125fcc3231539 0x29bc5ed4c0384ce 0x3026323827297b7 0x21925f3c4bb17cd))))))) (q (q (q (q (q (q (w 0x191c0e84c0b8586 0x303e2f389aa83a3 0x18ea608c2630671 0x304e2b3856b0c8e) (w 0x2fda60ac3c90b51 0x15942954bf785f2 0x2f2c4244c178ad2 0x306e06e82da9833)) (q (w 0xcea60ec3bf0b5d 0xfac1c74c1f863e 0xc8c35a4c2187ce 0x275c43d4c23864e) (w 0x1fc453a896c93af 0x1d3c13386d91146 0x214c2eb88ef0eb2 0x29d619482810696))) (q (q (w 0x20fc08e833310c9 0x187c107820b14ea 0x2fc416d4a75858a 0x2c743a64c258382) (w 0x10743614b1d8ba2 0xd2c46088528d87 0x279402d86cc9183 0xc645a44c27828a)) (q (w 0x81406e80f111e2 0x214c2b2820f0ad6 0x10460b4b498696 0xd9460b4c29807e) (w 0x2fda1d6c3ad08f6 0x99c194833905da 0x15942b582c90fe2 0x20142e887590db2)))) (q (q (q (w 0x2fde1a5885314ea 0x6bc1d64c1790ae 0x21ea1d6c205039e 0x14f42d881b1139e) (w 0x273e2c181e70f9a 0xeb40ee8c291305 0x2f2c0d887f104ce 0xe0c4e788490aa2)) (q (w 0x1ab42b483b30ace 0x1d3444588f90eb2 0xd2c4298a750ba2 0x2d24419498388aa) (w 0x27940a086cd01ea 0x2f424c1ca751306 0xeb442487f10aaa 0x1d3444588f9139e))) (q (q (w 0xd2c4298a750ba2 0x154442443ad801a 0x1e443f882650dca 0x1bc02f807b00fa) (w 0x260c1d6814500ce 0x51a1d6c5690ace 0x11ec0808453006e 0x282c5eb88330976)) (q (w 0xd2c4298c17075a 0x9ac52243ad90ae 0xd2c42981810f22 0x232a1d6c3ad1307) (w 0x5144f28b990666 0x83c105898317ee 0x20fc08e84750c3e 0x20ca1d6c857075a))))) (q (q (q (q (w 0x3c407a87ad12e6 0x260e03d813e9197 0x214a366c8cb0d99 0x232e1d6834b163a) (w 0x5f4189864d0a21 0x267441989730f5a 0x187c465883f08ea 0x18042f3874d1116)) (q (w 0x21dc17d8943093a 0x29d440285d10e9e 0xeb61d6834b10a6 0x27940a080670d99) (w 0x41c3b246cd857e 0xd9c0f38c188f5b 0xafc0d8853c83cf 0x191c5f987bc9197))) (q (q (w 0x26762b285670ad6 0x6c4037826703b9 0x13d455e49cf8fe2 0x30944e744f58a16) (w 0xa0416282bd027a 0x212415b8a0e9417 0x4644c989f90706 0x230427a8a0b021a)) (q (w 0x15ac102899d10ae 0xecc10787d50ace 0x107422a885b0ad2 0x1d3443a87590d5a) (w 0x214c23d88330baa 0x35c27742058696 0x185416282811826 0x191c5f3856b0aca)))) (q (q (q (w 0x1d3c451843b01ba 0x1274419841d0baa 0x15ac323861517ce 0xd2c42984550aca) (w 0x50c4e782bc81af 0x1d6435682c517de 0xd2c42988c10ba2 0xb6c14080d710ae)) (q (w 0x81406b88571182 0x190a06bc3ad10b6 0x159c2b584f314de 0x115a102c85b17b6) (w 0x1fc40f3863512ea 0x10741a58853040a 0x215c17d847b1066 0x1d3436c8875133a))) (q (q (w 0xeb442d85d50eb2 0xd2c42980d7100a 0xbe45e6861c83cf 0x2122102c56505da) (w 0x2bc43f88bcb06de 0x21d422b8367040a 0x17543ac874d0db2 0x2f9c2658833083a)) (q (w 0x214c3238c091826 0xbec48f42058696 0x214a1d9c6d9041f 0x1e42277c34b167a) (w 0x9ac5eb8061159e 0x190c27d84f70d9a 0xcec1a0831f04e6 0x1b6427787f10592)))))) (q (q (q (q (q (w 0xbec2e887590e9e 0x159c2b5820510ae 0x214c40281e10416 0x35c1d6885b0696) (w 0x5f44c7406183ce 0x2e944e28c2717e2 0x111c1628281023a 0x2f9427181d108ea)) (q (w 0x99c476833881af 0x78617d834b10a6 0x309c0c0882b0f21 0x138c08e8ba50592) (w 0x7843f8834b10a6 0xc7c23a80d7100a 0x20fc0e8885717ca 0x1861d6885b00c2))) (q (q (w 0x26ac06bc5b10a6d 0x1b644a441d18b06 0x2faa0f0c5d70eb2 0xc7c3df41e78102) (w 0x82e0758654840b 0x9ce1f883e70b59 0xbf639182fd1845 0x115c1a5c053177d)) (q (w 0x1d3443a841d13f6 0x25621d6c0050baa 0x19b43a344478c8e 0x12ba277c56303f6) (w 0x13ba27ac6b10e2e 0x17a44f644ef8ac2 0x6ea2b3c49f0acb 0x15a60ed81df046a)))) (q (q (q (w 0x9fa2b5c05503b5 0x188a0fbc19d03ee 0x181a311c61b0bca 0x7d40dd46358bd6) (w 0x15a44e3819d03ba 0x196c34e86990cdb 0xd5c1d246cd8ca6 0x76c4e381dc8f23)) (q (w 0x1fc613585ae8fab 0x20162ae856315ad 0x2a3455282fd11dd 0x14ce299862885fb) (w 0x9fa1d1c3a3095d 0x63c51b48338cb6 0x1841628281057a 0x1a4434f866c907f))) (q (q (w 0x77a424c67b0de2 0x214e012802f04ce 0x2372351c6a30cd9 0x1a8a42bc0fb058a) (w 0x62e0c581890d22 0x62c3a384851091 0xaf20c5c6cd0196 0xbcc31a4691858a)) (q (w 0xd641b48b9e8d47 0x175457c874c9093 0xda40c5485b883a 0x1ab43a6841d06b2) (w 0x14c1e185d50eb2 0x21d422b885b0716 0x27ec20e85d50e9a 0x228c21d843d000a))))) (q (q (q (q (w 0x62e20e85d50e9e 0xa8a42dc26714cd 0x3ec460c2ed058a 0x1d5439f885a91bb) (w 0x62e0c588ef8baa 0x25d61ba81b51185 0x1eca0eac1d50d65 0x289c580499d90ae)) (q (w 0x72c2a741d183a2 0x179454a82ba938f 0x12842538b9e939f 0xac0ef49f981ce) (w 0xca42994a0b8042 0x974359869f0ad2 0xac50581db04aa 0x1a42299c0530042))) (q (q (w 0x99c5054a278502 0x1d6435683ad14df 0xda44fc43ad8baa 0xeb4073800b09de) (w 0x115c02980c7000a 0x10742ea874d10ea 0x15843a343ad93f6 0xeb40c54a758ac6)) (q (w 0xf941f685a8952b 0x2a561448a94957b 0x222c14484ef05f9 0x115c029800b0cb6) (w 0x14c5df800510ea 0x10e4016800508ae 0x31c54a874f1146 0x1074144818b13f6)))) (q (q (q (w 0x2e2ea874d10ea 0xa6a277c36f0ad1 0x1aca54ac19705ee 0xa4417b81d9047a) (w 0x2a9419483390c52 0x3ac07186550cb6 0x196c17e423d800a 0x14c0028533177e)) (q (w 0x62c4018a8d018e 0x222c3ac86ad0016 0x17543a6887508ae 0xa6a005c9fb083a) (w 0x1aca17ec197042e 0xe9217ec2fd150a 0x18a431383ed0bda 0x65c1c581de8a67))) (q (q (w 0xbf4299832d0d66 0x1d6433486ad151a 0x10ec21e83c31116 0x197c32a874f1146) (w 0x1d3443a845700a6 0x144fd841d0baa 0x17543a6888b1516 0x17b41f684f485fb)) (q (w 0xbf2542c6270c52 0x15a217ec9fb021e 0x8d4359869f1356 0x76c2da827b042e) (w 0x9414b829b03be 0x1ab421e82fd0332 0x1d3c45187590cd2 0x107443a845700a6)))))))) (q (q (q (q (q (q (q (w 0x1d344458a8b13f6 0x162c31442178baa 0x1b64546823c85fb 0x222c54587590d5a) (w 0x1d3443a845700a6 0x85c4fd841d0baa 0x2ee42f68746842f 0x38c20e83571092)) (q (w 0x2e10b800a847b 0x13ba10bc02d0d99 0x1a7c2b444ef8716 0x1b360ed86b312ea) (w 0x1acc55283250671 0x12143a3827b0516 0x196c1b78849030a 0x1420e81990caa))) (q (q (w 0x13ba4bac0530786 0x14c00286530d3a 0xe7c24380a89357 0x99419a86cd0cea) (w 0x76c0ef8235154a 0xa6c13d89ab004a 0x1454a8975052e 0x1ab436c80530786)) (q (w 0x10f43ac86690d1e 0x115c3a788a30876 0x10742ea874d10ea 0xda433d40a993f6) (w 0x8d61e184af0e2a 0x1d1c1b4836f030d 0x8d61e182350c06 0x216c4fd810f0151)))) (q (q (q (w 0x62c2ea87550e7e 0x12145dc87468153 0x62e1478005083a 0x1d1c17784850dd9) (w 0xe741d143358526 0x97c12b86b2873b 0x129424f86f084af 0xbdc17781e8873f)) (q (w 0xe8e17a8bf483d3 0x19d619083250d65 0x85e1b7838b042d 0xce41df81d7072d) (w 0xa440c58675095e 0x60c38c80e9032e 0x6ea0c5c437000a 0x2a940ec8339064a))) (q (q (w 0x62c19a827b051a 0xdbc0028183083a 0x60c38c839d1772 0x1b643a680e9000a) (w 0x25443ac86690d5a 0x196c32a85cf0eae 0x14c07586530d3a 0x2dea0c5c005018e)) (q (w 0x29ec1d283e507da 0x180417d8567094a 0x1cfc3a788770316 0x14c0c185cf0eaa) (w 0x2a9419c418b800a 0x1d1c42486750be2 0x65c147829114ea 0x10745dc835709de))))) (q (q (q (q (w 0x194c34e865b0caa 0x14c00280c701d6 0x1d3420e818b0872 0x228c3ac86ad0db2) (w 0x21d422b85cf0e9e 0x27ec20e85cf0e9a 0x10e2005c0a90016 0x1420e8217075a)) (q (w 0x1d6435680a9018e 0x115c029874f1146 0x10742e7874d10ea 0x16ba005c00b13f6) (w 0x14aa054c3bd078a 0x1e4421c418b8c26 0x115c016834a8377 0x1d3445188750872))) (q (q (w 0x10742e789fb0e9e 0xdc442441d7800a 0x4440c1421786ae 0xd5c10b83a508b6) (w 0x135426780e3083a 0xd2e2fb8a72866b 0x44422d804d0ad5 0x133c1d28183073b)) (q (w 0x13d21d6c41d09aa 0x10f424483c30fce 0x99c139885b0876 0x13d41e48c1c877b) (w 0x133c19a843907cb 0xfb60748273083a 0x14ac004c03b0011 0x9cc24183e489df)))) (q (q (q (w 0x216c1f683bc87cb 0x2c002841d04ce 0x1d3443a874f1146 0xef62ea87550e7e) (w 0xcd21f6c11108b5 0x63c15c456b800a 0x1c41ca45f18322 0x65c181829a8bef)) (q (w 0x184e13e865e8607 0x197c12a82730749 0xa6c0cc8a950e6e 0x2ad212ac29504fa) (w 0x1ae44618071154a 0xf9c1f88b7a84e7 0x29ec13d825504e6 0x180417d8a95052a))) (q (q (w 0x9ce26a83a484ab 0xf9c22d80490729 0x129412a468f87d6 0x1ab4002843b0912) (w 0x1cfc43b87590cd2 0x17543a788a30eaa 0xf141d64255883a 0x16d421b860b0aba)) (q (w 0x182e002828f051a 0xeb625280050759 0xa34305843914f6 0x21dc3ac86ad051e) (w 0x228c300874d10ea 0x95420e85d50e9e 0x29d443a856a851f 0x17543a6828f083a)))))) (q (q (q (q (q (w 0x15ae00583bd04aa 0x14139c18304e5 0xdc403883928c17 0xeb41488a468d9b) (w 0xa3c53a856b0872 0x1d64356800b04aa 0x228c1de874d10ea 0x95620e85d50e9e)) (q (w 0x116c4c9838b0cd9 0x32e32f80cb051f 0x1ac438b815f095d 0x9fc16e82d7000a) (w 0x1a8406580030052 0x1435c83a50d32 0x1d6434586ad10ea 0x10ec21e83c30912))) (q (q (w 0x10742ea874f1146 0x1a640fb427f89aa 0xfac1f385f683ef 0x41ce81f70d72) (w 0x12241e1827f000e 0x228c4a8843b087a 0x1d643a787570d5a 0x21d4002841d0baa)) (q (w 0x23bc51282550016 0x52408780cc83ef 0x2a940a582f0819b 0x76c0ef81b504ba) (w 0xbc01280290ad2 0x13d435080cd0cbe 0x13541e186b9074a 0x1a2c3568757000a)))) (q (q (q (w 0x7dc3a68a750eb2 0x10ec21e800b0912 0x10742ea874f1146 0x52e1b883ec8293) (w 0x1c43ea805108b5 0x1ae434c837104bb 0x52413fc0010d1e 0x10f4244843b0786)) (q (w 0x1d5c4a8874f1146 0x1d3443a81f714ea 0x9542ea87590d5a 0x52620e80050016) (w 0x13d407086cd13f1 0x129c1f241f7886e 0x135442d826703ee 0x1cfc241875712a2))) (q (q (w 0x7de00285d50eaa 0x45416bc1190de9 0x1cec0c68a3705bb 0xb1414089351322) (w 0xbc6030880910c2 0x133c26a827f173d 0x1a64350828e875b 0xeb440f827f018e)) (q (w 0x2a4147c4cf005a 0x1442d80a984ce 0x1d3443a87590d5a 0x1d5439f875712a2) (w 0x1d3c45181f70872 0xe720fbc41d0baa 0x3244198935032a 0x140fd8a75058a))))) (q (q (q (q (w 0x27e20fdc87501ba 0x7dc00543bd81c2 0xe5a0a4c14904aa 0x15e40d741f78042) (w 0x12be13385ae87db 0x8420aec15d0675 0x184499421180c2 0x17de03087028ad7)) (q (w 0xc2a187c061061d 0x184497430b80c2 0x1a2e03088d48cdb 0xc32347c0611119) (w 0x18451c430d80c2 0x1bb60308a368d63 0x4a381c0610f45 0x18400c401380c2))) (q (q (w 0x76030801c8033 0x1fea38ac0611439 0x1843d0471780c2 0x1cbe030872e8e33) (w 0x22a23c8c0611599 0x1845e147a180c2 0x6fe03081be8f47 0x2ed23eac061127d)) (q (w 0xefc0fb406180c2 0x1fee300814883ef 0x200a11cc2390b25 0xfac12e41fb83f6) (w 0x19f433f867b0d2e 0x1c00080ed03f6 0x3b2003c875000a 0xe943408993018e)))) (q (q (q (w 0x1c72076c02d000a 0xf14147425d8026 0xc040fd84390c1a 0x2c20e80e70952) (w 0x1d64356800504aa 0x21d43a788771146 0x17543ab89510e9a 0x954054800a83f7)) (q (w 0x21d43ac86ad000a 0x1cfc3ab89510e9a 0x1d3c45184390eaa 0x612054c41d0baa) (w 0x6743a381d90a62 0xbcc17f8603154a 0xe7c35c8695148e 0x2efc064845b07d6))) (q (q (w 0x1412a841d135a 0x1d3443a87590d5a 0x129400584830baa 0x120c252800714de) (w 0x954005841d0152 0x17543a687590d5a 0x9e4460400783f6 0x1c4018a7514f6)) (q (w 0x1d343fd8255083a 0x3742ea874f10ee 0x32c11a845a800f 0xe9434c86a1021e) (w 0x9fc26a881f075a 0x954523800510ea 0x25443ac86ad0e9a 0x2c244843d0eae))))))) (q (q (q (q (q (q (w 0x1c21d84a5134a 0x17543a788a3083a 0x1c429843c8017 0x1d64356874f1146) (w 0x2e005841d0baa 0x29ec3d5827911b9 0x1074005880314ea 0x21dc3a687fb04aa)) (q (w 0x1d3c4518007134a 0x10f2003c1490baa 0x49c288400b877a 0x63c15286910246) (w 0x191c44d8715031a 0x1bd2054c2c50502 0x6438940cb803a 0x9720a4c013003a))) (q (q (w 0xa920fdc01d0032 0x1bba11ac191031a 0x23c212ac013003a 0x1ac443e425d81ba) (w 0xa3e17d860c84ff 0x2d8a17fc5b50525 0x6406543ad8aaa 0xbdc35a40cb8026)) (q (w 0xc043ce453185de 0x6a452a87028b27 0x1edc3fb89351322 0xa0447880dd000e) (w 0x23c406e82db058a 0x1a0617f86088cff 0x19fc54183350fc5 0x21d420e88a30872)))) (q (q (q (w 0x23c42e7874f0e9a 0x2e8c4004697800e 0x38406380ed08b6 0x1074378814b0caa) (w 0x13542678357005a 0x228c21c867f1506 0x1d3c3a68875083a 0xcd434b88f10b9e)) (q (w 0x228c43a84391506 0x173c478874f0e9a 0x97416d402d883a 0x1c544518ae681db) (w 0x1fdc2ea86470e9e 0xa04003841d0f6e 0x191c13f4335858a 0xb1412e823504ff))) (q (q (w 0x20c0a3425d866a 0x19fe1878896866b 0x5f40c0882b0ef9 0x1a660d28bbc8d2f) (w 0x29521d6c1a50759 0x1e7418886ed020a 0xb1414080070f6e 0x1a3c18588ae820b)) (q (w 0xdbc38946a18662 0x70c22d830b10ce 0xae40868115037a 0x3ec14086a11816) (w 0x173c3a68875046a 0x107407d817d0d8a 0x70434846a1858a 0x7c38ac1190d23))))) (q (q (q (q (w 0x1a8416d80f301fe 0xa0401684a9020a 0x1c05487f4820b 0x191c35888b48f57) (w 0x3fc38a86f48ff7 0x1eac05482f101e6 0x12742658281020a 0x191c33f40a9805a)) (q (w 0xd9c3748816820b 0x1f8c086867f88b6 0x1eae4e083968e2b 0x1c5409e806f0106) (w 0x19fa38ac7e30592 0xd640a5865f021e 0x1c3f1841d0e2a 0x25443a6887502fa))) (q (q (w 0x12a43cf85cf0eae 0xb42528483074a 0x7b233fc0a90ff2 0x1a3c2e381a11426) (w 0x70403e82bf057a 0x10f452b871d06aa 0x1eec06e80f101f2 0x135433f47158592)) (q (w 0x173c3a788a30e2a 0xb420e84a90f3e 0x19fe05480070fc6 0x17d431f83310209) (w 0xcc438b481f8c8e 0x17d432388338c7e 0x1eec33f880910a7 0xb424e84cb0152)))) (q (q (q (w 0x19fe19088c28153 0xf92433c1191191 0xc94461487d84d6 0x1c8c3df827b042a) (w 0x1d643348b290536 0x223617c80e90b9e 0xd643094897894e 0x52c305843d052a)) (q (w 0x1426a83a5083a 0x1d3443a84a505f6 0x1d64334874f1146 0xb405484830baa) (w 0x19bc43e80788c27 0x38c0a583970ca6 0xefc1e1843d01d6 0x107430984d509ea))) (q (q (w 0x228c0028483000e 0x25443a688750e9e 0x17543aa873f0eae 0x2232309c02d0152) (w 0x2a4241800509aa 0x2a60168613094e 0x1fdc40580fb05b5 0xb425487b3000e)) (q (w 0x1ba442746138152 0x116c4c9836710fb 0xd6432a810f111b 0x22a620e814b1052) (w 0x22a40a5860b0879 0x1d3c3a688a310ea 0x107426a839f0b9e 0x20a400387f70906)))))) (q (q (q (q (q (w 0x184c054802d094a 0x10740a583bc8c17 0x22a421e46139052 0x1fdc20e874f1146) (w 0x1bc430985cf000e 0x267425388290906 0x2a43058861005a 0x225a309c4d5140e)) (q (w 0x120c0be87b309aa 0x2a4309880b1052 0x43444648a9805a 0x1fdc2ea874d10ea) (w 0x223620e80a9000e 0x13d41df83c3160d 0x223444b82c91052 0x228c4148483083a))) (q (q (w 0x17543ab89510e9e 0x1fdc30586131016 0x22a401680a9000e 0x1a3c3ea402d89aa) (w 0x135607881408153 0x18241e285e91091 0x31c0eb83010c1a 0x228c002843b0872)) (q (w 0x115c029874f10ee 0x10742e7874d10ea 0xdbc3d441d793f6 0xf1614086a11712) (w 0x240c3ce83110dd9 0x1a42188c007078a 0x234418843c58502 0x115c254810d000e)))) (q (q (q (w 0x10742e7874d10ea 0x1c72188c1d713f6 0x205c0408b89050e 0x234438a86c5027a) (w 0x182e0be87e3083a 0x75c25483110f3e 0x434451887508ae 0x173c4fd874f0e9a)) (q (w 0x1bba0ebc007083a 0x137c25f80f30032 0x226c39d882509ca 0x1fd414086ed04ba) (w 0x23440768903000e 0x75c4fd810d000e 0x205c33540ed805a 0x14ac2e7851d0e9a))) (q (q (w 0x10e41aa81a10af2 0x202400387e3083a 0x1f8c3dd80a90862 0x23444fd810d000e) (w 0xb40eb80ed000e 0x288438b886481db 0x27ec2fa8647021a 0x97600387b70fea)) (q (w 0xbc2188c1c10de9 0x240c24e825d04fe 0x75c07689fb021a 0x9fe00388d1005a) (w 0x3fc3fd8311144d 0x434481827f01e6 0x1c468825d13f6 0xb40eb80ed093a))))) (q (q (q (q (w 0xda410b800a83af 0x1e7c005c4a1083a 0x228c43a84570c16 0x10742e7874f0e9a) (w 0x4440878007000a 0x3b40eb89fb021a 0x9f410b40ed805a 0x107414a843d03af)) (q (w 0x16045b8425d8ace 0xbc6374884c84ff 0x10e2188c2871711 0x10741b48217073e) (w 0xcec13086748c17 0x6043be42618e46 0x1954305461382fa 0x159c12e80e301d6))) (q (q (w 0x1d64334800505f6 0x14c2ea874f1146 0xb544db87ec84bb 0x96c13186b506de) (w 0x2eac38c85810b56 0x130c0be88870ada 0x1edc3fa879d0c8e 0x84c33a86968acf)) (q (w 0x5f4469879b0152 0x96429882608c17 0x130c5d5888684b3 0x9643ca42618c8e) (w 0xa1c5c487a88cd7 0x19ac130801f06de 0x2a409e80810106 0x182c16486c51206)))) (q (q (q (w 0x1b6408680070ace 0x17543aa873f0eb2 0x196c07480dd04ba 0x38c02980eb0caa) (w 0x1d3443a8457000a 0xb44fd841d0baa 0x12840eb426181da 0x6412a41d79652)) (q (w 0x16bc39a823884ab 0xd641c486530b52 0x221c2b68abd06de 0x14c3aa873f000a) (w 0x98421e843b093a 0x1fd4323874f1146 0x21d422b825d000e 0x27ec20e85d50e9a))) (w 0x27ec08780ed005a 0x239805a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,66526292647977),(4,98967322140813),(5,56494339986560056255400372176335028230),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,4649124500410211164245),(24,66498889919009148548333701),(39,1288081174635429895),(43,129659876868988179732037639),(45,999917878961578119),(48,5172586439194116691944832922468485),(49,13825794191),(51,972878685790273671),(68,386578382959305069783817540949021120692241),(75,544759511306622050728527675525),(77,108313439240333),(84,9408668234492650209430),(101,1135026966690889852),(102,129660504256460463630614547),(107,1612356293946564646),(118,77073670124933019561795636),(130,9408979009255553384605),(164,1035947774888738918),(165,188022327492615),(166,4686036005155095838768),(167,9224371956933029240979),(174,1441203012210237461),(193,15089819494550180372486),(194,27112816739),(195,32040297801484556246286402),(196,27381252195),(197,9335070436322008604836),(205,1315075283132653572),(206,1315079681447600132),(215,810742502202318980),(220,1324083581899038726),(221,8276064949556524417625346827468866),(223,1040433780048076967),(230,1035923583082487942),(232,115465624470698665555320926),(233,1148557009912266936),(234,32040297616812779986280454),(235,51177428003420392763785145586964406301),(240,8120680489),(241,126457663250599),(243,6789163015433608151173),(244,402911936794586906575333554695848488747012),(245,972895731106242695),(251,12101482989454572560389),(252,16913375373),(253,981897982156111924),(254,1769972931565568044),(258,12818784316),(261,119989023840511190087385094),(263,175930249486377),(264,102266259734690),(267,262470492369558261266127536146),(277,8560239617486827618436),(282,101167217795220),(284,77075219673961456913277013),(286,4605276764553005239723485886665544237253304326),(288,130870278536229392593764366),(295,16040902799),(298,981897982156013608),(299,1783483730447704105),(300,122116119043602332936216593),(302,309521583738490014785331437591),(304,77073670124933019561795605),(312,8191322751510926114966),(313,17614197995917986568899588593723547654),(314,11879645328),(315,14021056788617746849869),(319,24698019857),(327,1711436585126035509),(363,1134990129024237692),(365,12148088980),(366,138548599619708),(367,126035017979635242799349786),(372,124258908332187),(376,1135015969090928742),(382,1720444882952634415),(383,1387176309222187044),(385,11363433064927097757716),(389,851279847053607069),(390,1139514621721690274),(391,1139514621251829917),(392,1040432680334966931),(393,210021687222397),(410,7969822195093433647249),(417,981901280825409620),(421,9372085538152712339582),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(429,1459212463857246212),(434,116561924366468),(437,196819494387791),(445,972878686528372871),(448,126458200178887),(449,117661570228358),(450,126457663250566),(451,126458200121478),(461,99515802632276),(462,103374078441400680801665031),(463,119688268305299409180672066),(464,69823657410009289765077124),(465,1387177408666705956),(466,15053020595190753755202),(468,923326993851793540),(470,127006747828393),(471,932334193106534532),(473,238052656455721),(474,986377388634980484),(475,15237506057473788264470),(476,119860593524899),(478,262471398990104467994314973190),(482,99517144940679),(498,911161349525585572552916729884),(502,9335119953376042066052),(503,68629144009654251201440942259461283910),(506,227057674674255),(536,2793593),(537,981902380739747986),(546,954849442665644116),(547,140204712902846),(548,21476384816),(580,1531276106215890964),(582,124826092304153396034289690),(589,1148538865957093530),(598,262471399174598936929398964252),(599,202317387923497),(611,9335178530960543547549),(618,7969822190145430012051),(631,8707881124070914588813),(634,307041169708493860410606764060),(653,1121518367436087446),(664,1819512527668027438),(665,8276168942867201469388755357417534),(683,1121523315305283753),(690,563016480049553468),(692,89471357796387604540751878),(693,9298203972522273767557),(698,1639378441399271468),(703,138554371571884),(712,314470321470415540720478142508),(713,756690507694317608),(718,131407076245678),(719,139654017433774),(734,1878068121400131634),(748,923324245609709713),(760,12752191651),(761,17181909161),(763,1040435979876663446),(767,1144052860663316666),(775,9482765988851342614706),(777,10804756496),(785,945862663279975253389777682526),(789,945894393560854486646461612094),(794,1711436585125773371),(807,1751936540138848260),(808,3481897),(809,1769950938648330244),(810,1787965337157812228),(811,4612100396326377136148),(812,15053034108739421585474),(813,1823994134176776196),(814,3318039),(815,1842008532686258180),(816,137454121795771),(817,15385147558008749203476),(818,127556503052325),(819,562996686222671901),(820,3547445),(822,1135034664614461636),(824,15385156568508619440178),(825,3318029),(826,217710416355372),(827,3481873),(828,3547409),(829,14352044320389790793794),(831,262470492037476332793527386156),(832,114859316620739711664037924),(833,3514653),(834,3416349),(835,4612149937023467560989),(836,1134989028035821620),(837,105015844151461),(838,3383583),(839,140200551743650),(840,815249400431558791),(841,3219749),(842,3252517),(843,88518806716444),(844,12617949353),(845,8707908162161353261224),(847,3252519),(849,208915598770235),(850,1153060609606516893),(851,1153060607123488916),(852,3449129),(853,1148555905367113890),(854,3547433),(855,14499618272979467206722),(856,77380661434328480975593634),(857,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(860,14942340130748496445506),(861,99517144924293),(862,9445872495206566863053),(863,1153042465383112864),(864,104465953898547),(865,15385147574503235821645),(866,92919471177863),(867,15790975927630359339028),(868,2150190453584585897409895756611588),(869,1035946675980648595),(870,1477228511097069575),(876,3547457),(877,3252549),(879,80273342496875),(881,2793801),(882,4685936913315822444552),(883,3481929),(884,15503769769),(886,9408668239440653861014),(887,756685010740740136),(888,14610298737421724516418),(889,954843394345042004),(890,1134987379439861884),(891,1143994578694602878),(892,963850593599782998),(894,3023189),(895,572025878327517244),(897,9408668237791386419350),(899,2810177),(901,3449175),(903,3514711),(905,1035908187637710950),(907,77380587633858430155210914),(908,9445881522748464136354),(910,810728206269186100),(911,657604719426961424),(912,940899719710343969995888762940),(913,8120664112),(914,138548934582325),(915,51177427936563469212387987540404125700),(916,1071983720075149383),(917,3449191),(918,3481959),(919,76473265944715673285705885),(920,37480722203628425615786028),(923,51177427936563469212387987541813526534),(925,828761849185280148),(927,3481969),(928,1117012568181407864),(931,1860053722890649650),(932,108312768209028),(933,11843372695856515293204),(936,3088753),(937,1139529467276443796),(941,562996686222655517),(942,136349576364152),(943,1044962122311188649),(944,990910679237263455),(946,990910679572709509),(947,9445872513899875238061),(948,103366442524836),(951,16711876777),(952,105015240130704),(959,66498890031610684440100996),(960,544968543817842708),(963,139102919516314),(964,828761848245551251),(968,119860794368133),(972,1391662868097286164),(976,1148536114426249385),(977,9408965508355497230498),(981,12101874839455793577992),(982,990910679572783237),(986,8389361709),(988,7564052382712339865754),(990,140204713033950),(991,8120680508),(993,8523817020),(994,140754200232117),(996,37782326446705681365180436),(998,1612349146651181143),(1000,4686036001304657494064),(1003,1148557008368713906),(1005,9445872495206029820064),(1007,118761685926086),(1011,66524010643485),(1016,202317387923473),(1026,208915598762037),(1031,959359089606967336),(1033,69827108970525),(1035,1035926876180766772),(1036,6789194545579406041221),(1037,1148538315999994054),(1038,119998505593084561080893444),(1039,9408979010358152020125),(1041,1116972980930379896),(1043,1035926878865449012),(1045,8120680465),(1049,77380661434362018630697122),(1055,140199880654998),(1065,1148557008100360354),(1067,16980025501),(1069,24696938537),(1073,1540287703718486098),(1074,104465954152598),(1075,104465954054279),(1076,1720444885033271358),(1077,1540282755446382614),(1078,6383316631413488566420),(1079,114860497212369227316109380),(1080,1720444882952806462),(1081,9408812373322977894598),(1082,3383639),(1083,3416445),(1084,1071984270166614182),(1085,1720444884832018494),(1086,1144023168345686118),(1087,1153061708313116883),(1088,66498963579883003948712076),(1089,1540282755446104086),(1090,77380587629354832205881492),(1091,1153061709319864540),(1092,1531274456680013844),(1093,3383679),(1095,3137657),(1096,120960574963893),(1097,3800443658184345960468),(1098,187470893776944),(1100,101712879058984),(1102,1148557009912398040),(1103,3449141),(1104,1544795152240623686),(1105,3416405),(1106,2629941),(1107,139102651064468),(1109,2793757),(1110,115465033918161135642271766),(1112,1153061709319864508),(1113,122060287959253),(1114,140204712886460),(1115,2287666510257906286612),(1116,81919253839900),(1117,572025879065509936),(1118,1661888742552256599),(1119,1143996227424780340),(1121,262470492037476332793191841836),(1122,828760199313670279),(1123,846776247694729373),(1125,108205871447002122956890182),(1126,21476401200),(1127,9335025395928627650708),(1128,12415565864),(1129,101715294879772),(1131,3416373),(1132,12416016424),(1133,972894631594533012),(1135,1135011021691650204),(1136,3137857),(1137,69827377684528),(1138,1044936279962452103),(1139,3514709),(1140,3449209),(1141,3088705),(1142,2629753),(1143,8121049129),(1144,544986138285875220),(1145,1139529467276443844),(1146,14899929286),(1147,972863841242349704),(1148,3383655),(1149,116010826121366),(1150,1017926228882333860),(1151,1531270607113969684),(1152,140204712829116),(1153,12349366422),(1154,139648111247486),(1155,1391681012522254396),(1156,3121529),(1157,1711489362825265212),(1158,972894631594459269),(1159,127558517137613),(1160,3121473),(1161,572025878327312444),(1162,7969822195093433720965),(1163,1445681871416770568),(1164,1445724208050700348),(1165,136904768684213),(1166,1387154318989631508),(1167,21475328041),(1168,1333156202632519718),(1169,572025877991931926),(1170,572024229798330455),(1171,3449161),(1172,1153061709319880926),(1173,231452566929416),(1174,972895731307823239),(1176,959382182505381981),(1178,101167217803412),(1179,1139538264241840292),(1180,76169189653278907144962212),(1181,139654017376430),(1182,66498705451568411452801171),(1184,1711437685778645084),(1185,1711437685778513980),(1186,279256165802983460),(1187,279256165802983444),(1188,21475344425),(1189,1153061709319880894),(1190,563017030878797872),(1191,208915598884909),(1192,3514697),(1193,114860497212360430753120276),(1194,68727597416477),(1195,136901345706132),(1196,1153061709319749822),(1197,954862087519248519),(1198,15385147558010427047996),(1199,136901815607429),(1200,1148536666665402518),(1201,66497856775238581375606917),(1202,136901815607460),(1203,136901949825174),(1204,1139538264241578148),(1205,1720444882952634419),(1206,21475876924),(1207,1044959372659425413),(1208,62870636653085369849487502),(1209,15385147554160458506269),(1211,137454121820307),(1212,16712007896),(1213,16712007893),(1214,7674566190327676371077),(1215,1134986279256465449),(1216,1711436586065240109),(1217,7969714098256210960519),(1218,1724948482110406726),(1219,936835043887792261),(1220,1135011022027194523),(1221,175926021685265),(1222,175925887311889),(1223,76169374120719644240347284),(1224,828761849185075333),(1225,1540287703248683030),(1226,16712007861),(1227,8117540288163107889312),(1228,202326045212720),(1229,175930249445405),(1231,210015244730455),(1232,37783433251362199170162708),(1233,4612235505416387600413),(1234,12544348967910376710164),(1235,140754200223928),(1236,38388006841633956014825492),(1238,19949194611137382822494212),(1239,140754200207544),(1240,17047216301),(1241,127558852591782),(1242,136904701427878),(1244,120411020517574),(1245,118761685827731),(1246,1144050652847792215),(1247,3468402264857574031380),(1249,33249260460539738727956502),(1250,109413756452999),(1251,1044962122311188615),(1252,66497856833789775383339156),(1253,1612345297018077222),(1254,130857454854319),(1255,115461676867482286417764446),(1256,9482775003198496850098),(1257,226506777952304),(1258,972895729361354888),(1259,115465624213971494951764030),(1260,12544200348022960955463),(1261,14429913251),(1262,9445719372819370082461),(1263,569517707998579937306322583700),(1264,1144052858179518559),(1265,576949881743031782161312530582),(1266,972878685320429701),(1267,972894630654935133),(1268,136904701575352),(1269,16711999672),(1270,563017031751532604),(1271,572025880273715260),(1272,3088727),(1273,544992186069606422),(1274,8707854109071897624645),(1275,1697908742404325398),(1277,544987237797502998),(1278,122060220833942),(1279,124257968619629),(1280,1337629569381351462),(1281,1035944471051493460),(1282,1044962122310688903),(1284,972894631594852533),(1285,1333091880732368901),(1286,180324470497288),(1287,631419243840446821342454792354),(1288,1148536666665304214),(1289,1017921279804940452),(1290,1477224662806372369),(1291,1040432680938946695),(1292,1143993478645424169),(1293,1144015472569794708),(1295,9445881522744840306863),(1296,101167217893526),(1297,572017632124321840),(1298,3375225),(1299,12148064406),(1300,1657394489109307440),(1301,9482630875363218210952),(1302,572025877991956509),(1303,7969961814928219357319),(1304,238048428654640),(1305,210560637960240),(1306,175930383761456),(1309,1139548160517439645),(1310,38387453520385336395939878),(1311,12544348966810663952413),(1312,572025877991751728),(1313,210015244755031),(1314,8523817008),(1315,8120664105),(1316,138004548583588),(1317,9445872506202152796324),(1318,98966516506685),(1319,63777626147688221615734916),(1320,7859263343234412232836),(1321,202315508604967),(1322,92369111253032),(1323,98966181019700),(1324,66527701630993),(1325,1387199398966370354),(1326,846777897163571333),(1327,15384967400829514850324),(1328,202326179414064),(1329,1130522268155822230),(1330,1153061709117513823),(1331,24696938544),(1332,139102651064516),(1333,124804368728071),(1334,544961945942654993),(1336,1720497661725851710),(1337,1144034165945630846),(1338,227056332455986),(1339,202326045212752),(1340,138551150149807),(1342,990910679573217301),(1343,208915598639163),(1344,1720444884831576111),(1346,519972560664908320265842578934665906208796),(1347,999917878961823879),(1348,1612345298024325127),(1349,210015244607582),(1350,210015244501051),(1351,21476384830),(1352,21475860539),(1353,1040435979473830023),(1354,1387137825308483604),(1355,972895727079120967),(1356,1148548761762906235),(1357,1612345298024800335),(1358,1720444884026376251),(1359,2941049),(1360,1720444884026613847),(1361,1711436584052285500),(1362,1819512527466668073),(1363,981902380337037398),(1364,279249567927812104),(1365,1148548762098712766),(1366,1531274456948449348),(1367,2576128491667288936085707345477676),(1368,1860056473280430142),(1369,886432171481282684980134993958),(1371,1121517267924459668),(1372,752135225852895240),(1373,9408965499558397796542),(1375,103366442524835),(1376,69521167678161807784345734),(1377,9445881521098660233422),(1378,9445881522747927675086),(1379,8153884266779054882836),(1380,1720444885033402462),(1381,66498484090639526938181777),(1384,1116979029250982008),(1385,104466155503782),(1386,563016480049487932),(1387,1711436586065690677),(1388,131407277514886),(1389,1157563659545428159),(1390,515044718053547161499015979150),(1391,1612345298024448007),(1392,572025879065493552),(1393,140204444418232),(1394,1540353673946349638),(1396,1139529467276329108),(1397,2251609940426824538008949281472556),(1398,8486475169637499846793),(1399,17114800312),(1400,175926021685289),(1401,1540298698834763798),(1402,122060287959250),(1403,1153060609606516909),(1405,972895730301075622),(1406,126458804101254),(1407,1540282755446358023),(1408,1720444883556876350),(1409,7969961814928219242631),(1410,972878685320413319),(1412,756691059061342248),(1413,972895731307823254),(1414,136904701427847),(1415,8486358059002610696360),(1416,990910679573217349),(1417,1616862093402554430),(1418,8781695141205238923414),(1419,572025880273862718),(1420,990910679573217413),(1421,124808395808902),(1422,69827377963095),(1423,17114800309),(1424,175934678728752),(1425,8560329682881567031432),(1426,1153061708312993982),(1427,15973802153),(1428,1387155418031472669),(1429,950360688592978068),(1430,9408879933364501004454),(1431,9445732883617715323025),(1432,972895731106570390),(1433,1319590975911280644),(1434,1153060607593390268),(1435,1139547609218302100),(1436,175926021529617),(1437,1612420065151172678),(1438,68727597342761),(1439,140754200355032),(1440,972894631259308180),(1441,999917878962176135),(1442,999917878962151559),(1443,1121518367436087431),(1445,129757540286501),(1446,1153043565163249821),(1447,1387190602873348146),(1448,1139529467276443805),(1449,139102651064477),(1450,19948899517284195091136516),(1451,986407079945396372),(1452,544759511306622050728527675537),(1453,1130525566757953671),(1454,990910679572709523),(1455,118761685901447),(1456,32038674249289998237229062),(1458,2072825),(1459,140204713017564),(1460,972894631594926276),(1461,139104932782264),(1462,1153061706366836926),(1463,614083548268970821759007867000),(1464,24696963089),(1465,17114521798),(1466,999919528296767623),(1467,1139548160517701693),(1468,2695489),(1469,202317522141225),(1470,140204713017557),(1471,1477240606530576454),(1472,136903694680233),(1473,69521425955105635693084806),(1474,999919528296767638),(1475,8120664081),(1476,1040432680939102358),(1477,101166211055763),(1478,810733703223255057),(1479,175926021627933),(1480,8560329682881566802053),(1481,130306356584580),(1482,959367887847833764),(1483,140204444410040),(1484,972895729361166471),(1485,140204444549304),(1486,70126220951341722831732870),(1487,262470492037476332790507159556),(1488,136904768684201),(1490,122060287959187),(1491,562997787881807901),(1492,210015244632158),(1493,8744747577974843482260),(1494,12148138134),(1495,8191327264454791561351),(1496,549710667369995814319500083332),(1497,6247145584145743035067464222392326),(1499,1540300897388216399),(1501,103915929854108),(1503,19949194611138482535448580),(1504,12148162693),(1506,1067475171974684832),(1507,2150158272886700103058918511525892),(1508,1071983720074371111),(1511,1711437685778645052),(1513,9150648036531002441896),(1514,972878685320405128),(1516,1720444885033345086),(1518,2535571103424878000936832075251758),(1519,1072180899670762143335433281556),(1520,7969952807728964501637),(1521,1477237308465479748),(1524,810742502202318997),(1526,117661570228375),(1532,210015244632123),(1533,1139529467410686085),(1534,8191327264456402321558),(1535,115465624213971494951903294),(1536,1157563659344142551),(1537,8523817001),(1538,97318457409577),(1539,1711436585126027349),(1542,68727597342768),(1543,1720444885033345118),(1544,175926021685293),(1546,1657385142253649997),(1549,12148088853),(1551,21476401212),(1552,180326282944580),(1553,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608539,get4 s2608539 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608539 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec4818a1f0e2d 0x1d1c13c85f50592 0x191c087865b030a 0xd6427a848505e2) (w 0x434002836f06d2 0xf0c24e805306ce 0x75c20e843d0876 0x1d6433480050472)) (q (w 0x1d3443a845704ba 0x10f421d802d13f6 0x1d3c451841d04c2 0x21f2076c0ed0baa) (w 0x21d422b836706de 0x3b43fb85d50e9a 0xb6003841d005a 0x197c0dd40ed89ae))) (q (q (w 0x38607380e1077a 0x1892073c359178d 0x1241c941858b16 0x1d3443a837108b6) (w 0xb2024c75712a2 0xefc1cb41bb963a 0x2efc0fb8a8483af 0x17b407380e10872)) (q (w 0x1d3c451899f0652 0xd1c3ab89511116 0x31c0dd845700a6 0x21d420e8bb713f6) (w 0x3b401685cf0e9a 0x43c0058a8481c3 0x14c1a38a430652 0x384478843d0786)))) (q (q (q (w 0x115c445874f1146 0x173c3a68875083a 0x2e01680ed13f6 0x209a070c1890ce1) (w 0x2c9a0fbc581164e 0xce211cc6e91276 0x232a12ec6250b46 0x2a0419c4261863e)) (q (w 0xe262c585aa85e3 0x38c0758655073d 0x75a1dec43d0872 0xca412c853300f2) (w 0x6260c485bc83af 0x195432f866f03ad 0x3ac02986530cb6 0x254421e845701c6))) (q (q (w 0x1b6445188751116 0x1d643a7874d0eae 0x10742e7800513f6 0x3b4005802d000e) (w 0x204c1948a8483af 0x222c01683c3068a 0x173c3a6887508ae 0x6ec00580ed083a)) (q (w 0x5c424641bb83ae 0x8f407385330b6a 0x38c21c8357176e 0x115c02981831116) (w 0x1d3420e843b10ea 0x3b401685cf13f6 0x2c0dd8431000a 0xb61df838e8017))))) (q (q (q (q (w 0xd64073865f01c1 0x38632f818880a7 0x211a076c6e9108d 0x157c0d881c30a6e) (w 0x1f3407641838ac2 0x2c3f785610abe 0x43422d8367000e 0x60c13c8875057a)) (q (w 0x10742b1874f0b7a 0x173c3a688f90ac2 0x236400580070fde 0x207a003c0070016) (w 0x255c3ec400b8986 0x153a076c18d0f76 0x24ec2a64183973a 0x17ca0ddc54f0313))) (q (q (w 0x8f640481d78c96 0x9664038b651011 0x201c1dfc5591735 0x11fc0a04485800e) (w 0x884347448d82fa 0x202a299c2b903da 0x1bd2242cc1b090a 0x159e08c811516ca)) (q (w 0x123420e810d1245 0x1c60d880701ba 0x1c60d8807047a 0x1e7c5168258847b) (w 0x8f60038c1b047a 0x121212cc75d0dd9 0xf0c27a423d847a 0x1cb43bc81d0890b)))) (q (q (q (w 0x2682246c70d0e1e 0x208a305c5e70602 0x3fc079875d0d22 0x194e140800705b6) (w 0xcc416b89230ded 0xae408681150232 0xc2c0d181bd1442 0x215c46380ed12ae)) (q (w 0x1c20e828101f6 0x192c06540ed8ca6 0xea41d785e10c16 0x3fc093801f076a) (w 0xb6c067841d0232 0x68e0768653047a 0x83416bc3330be1 0x68e30f81a3040e))) (q (q (w 0xebc3058b650195 0x3cc00f83b50752 0x70450d841d01fe 0x187c0d182bd031e) (w 0x3b43298281047a 0x49429986f68347 0xa7c067828101fe 0x1bdc0cf868e824b)) (q (w 0xae4092895f12ca 0x224a092c0cf0502 0x7c38986f50952 0x43418680ff033f) (w 0x4940e181bd019e 0x3b40d1823d05b6 0x1f5c0cf429f8ca6 0x257c37b835306a2)))))) (q (q (q (q (q (w 0xa0409281c3053e 0x68c16d80cf021a 0x49611e865301da 0x2afc18e812703a5) (w 0x494100820d0fc2 0x3b432982db0232 0xefc4d840ed8346 0xaf40c782e10422)) (q (w 0x1a6414089671442 0x1a92076c65301da 0x261452141258c96 0x156423f85e2833f) (w 0x3b60768007100e 0x201a0d1c1a112d1 0x1c07682cb0586 0x74e25a874081db))) (q (q (w 0x8f620a84170e81 0x14b214fc6471161 0x15e410842db8afe 0xc76323894a8617) (w 0xefe040807d0de9 0x14a429383d70afd 0x182e49b836487af 0x14a429380411725)) (q (w 0x197e2b78bdc8ca7 0x19ae25a84c10039 0x16aa338c26b0f09 0x1772348c5af07d2) (w 0xd9433645dd8c92 0x1a962ca87bc8d43 0x1d020e9c4c103a5 0x7ea38ac4df09ca)))) (q (q (q (w 0xbc239ac4b3097e 0x96c1c442f1864e 0x1d1e530854c8713 0x19323eac36708ad) (w 0x12c4e147fb8c3e 0xe4c20785a1077a 0x2b5c3048437071e 0x21dc451836f05f6)) (q (w 0x264c38686e70e12 0x8840b7404b883a 0x6c43d181ed012a 0x16c43e6853b0b02) (w 0x19fa412c36f0bca 0x2dc419e85850b0e 0x114047879304d6 0x127c21e867f86aa))) (q (q (w 0x1b0c4c086090096 0x2dbc27f84f3104a 0x28fc3d7817d01f2 0x228c43b872d0e7e) (w 0x1c44384870d0db2 0x4544c98081034e 0x208420e810d0eba 0x212c07682fb0fb2)) (q (w 0x2e2c41146c3800e 0x4f4362808103ca 0x55c1d58364904b 0x88c2e3816d0a56) (w 0x7b415e82250442 0x80c07888230382 0x4d4414c0f90342 0x4d628584ff104a))))) (q (q (q (q (w 0x4d40be84d516dd 0x1b0c05486870f5e 0x3b421a85551096 0x2e4209ac0070fb2) (w 0x1c3ae86c30102 0x20a409e44d5826a 0xc7c51886ea8a17 0x9ac20982bb072a)) (q (w 0x20c4118793050e 0x142a361c06f0102 0x5f4361814509fe 0x10d41b786870f5e) (w 0x1b0a375c00705f6 0x212c3748b2306ce 0x2a40d088e50dd6 0xbec3ec813509aa))) (q (q (w 0xe0a09ac00701da 0x4d442f44d58b2a 0xb24003885d0ff6 0x1bae44f873c826b) (w 0x1cf62ac847f1741 0x4d2017c02f14bd 0x1b6459041358e7a 0x20964e2834e8ff7)) (q (w 0x2c8a414c581164d 0x127c46148498aaa 0x16c44504857894a 0x21f6492836f10c6) (w 0x115c1b482170779 0x1dd424f88a30e16 0x1bfc08781110ee6 0x85e4918a4309ae)))) (q (q (q (w 0x217417d8821083a 0x19fa1dec00701da 0x21dc39f843d129e 0x129424f86d91146) (w 0x224c38887090e1a 0x208420e804b1326 0x1c4d187af05f6 0x25604a88808097)) (q (w 0x18ec34784df09d6 0x16043e6467f8c7a 0x12c2f285b10cfe 0x5f407c89150e5a) (w 0x1a1c4c987af0e1a 0x10740d388491096 0x43416487d901da 0x1c3ae8081022a))) (q (q (w 0xef442f885d026a 0x171c509404b800e 0xd940e082bd03da 0x142c07884c11046) (w 0x1ebc0be81e7027a 0x10d4424884b0d0e 0x212a0f3c1a10592 0x1b0c143836f1712)) (q (w 0x79c040807d1046 0x1f6405480ed05f6 0x217c42e80070592 0x12e0258007077a) (w 0x17ca0f3c4df0e81 0x115a025c04b026a 0xafa09ac36f091a 0x8e65938239049a))))))) (q (q (q (q (q (q (w 0x217c09a884b0386 0x1de4580884a826b 0x2040d3870f1092 0x4d4086875d10d6) (w 0x191c42f84d70652 0xef60258007083a 0x123647c888b03a1 0x66a285c5770e81)) (q (w 0xa5e14a829705ee 0x10ea1dec2c90779 0x26f2242c43d090a 0x130c26587d9103e) (w 0x137c2be87408cff 0x130c40f888709ca 0x1a1e3ec82c90152 0x19fe074867f0f5d))) (q (q (w 0x1b0e003804b01da 0xadc2bc85331161 0x217c4ac868f0566 0x1d7404081a709ae) (w 0xace26587d90592 0x212a299c0071379 0x12fc44987410b2a 0x7fc38b849d0966)) (q (w 0x17d405487bd12b2 0xb2426587d90a66 0x1bfe02583bd000e 0x1bfa082c4c30209) (w 0x12c1de86c30566 0x22ac21d42b3800e 0xbe40b9849d02c2 0x25640ff87af0e2e)))) (q (q (q (w 0x1f642fa80a90016 0x19fc299810d0996 0xacc003841d0592 0x5ce02583bd01da) (w 0xace19485830c55 0x185427284df0a15 0xacc42f85f50016 0x3a43d784c306de)) (q (w 0xb24424884b0fb2 0xca4580450b800e 0x1a3c38a89588a67 0x15dc2bc853310be) (w 0x10f424e83551496 0x228c3ec841d137e 0x21ac38787790e12 0x1c3c39687790a16))) (q (q (w 0x2124425886b0e1a 0xb243ae8081034e 0x20a4314450b800e 0x1c3c3bc85331096) (w 0x18ae003832910d6 0x1ebc30a80e9158d 0x17d405486870af2 0x1f64285862b10be)) (q (w 0x4d2285c0070592 0x4d6003841d0c3e 0x1ef42ca88631095 0x1d0437d84e510ea) (w 0x127425984bf0876 0x15e43d7861501d2 0x217c2fa80a90d0e 0xb24285810d026a))))) (q (q (q (q (w 0x4d600387d9083a 0x1ebc07487991651 0x4d2285c49d0986 0x12c1de80ed02e6) (w 0x4d4325804a826b 0x10e420884f48097 0x5ce37d86e1071e 0x21f21dec47f0a29)) (q (w 0x17cc09a462b8b06 0x12c2f9467f8096 0xa5e2dc82968097 0x28322f9c0e90f65) (w 0x16e429a468780ee 0x1b8620289588d87 0x95a37fc5f50c7a 0x95e2b481df0d3e))) (q (q (w 0xafa073c34501cd 0xc0c39b43458496 0x15a6125859c8607 0x208a34fc227035d) (w 0xfb429447998396 0x165c2a643ed8a4a 0x58c04580888a53 0x8440df85288113)) (q (w 0x6fe470896a8117 0x267a294c4c31169 0x2a5439b481f8bca 0x178616685e09053) (w 0x1c620b3c22f02cd 0x16744a5422f8b2e 0x1ab4385839c9093 0xc2a43ec77b0eea)))) (q (q (q (w 0x132430a430b8bf2 0x16fc34d45f98aee 0xc9c39b488d8c2a 0x225e1e087309127) (w 0x2cfa44dc27b1185 0x5f428b489f88fe 0xc2c30e48a188fe 0x772185c30f0c32)) (q (w 0xbb439b8071036e 0x127418586190466 0x19a44518a951112 0x6de38887090d5a) (w 0xc62185c6ff1091 0x7fc117484985c2 0x182c1f6422f820a 0x211a1f6c011031a))) (q (q (w 0x157c2b08a67117a 0x188631085ac8c17 0x274a1c6c38d16f5 0x222620783f50b12) (w 0x2bba454c25b0a61 0x192c44f48ab859a 0x22be2cb89cc913f 0x1bfa458c58515d5)) (q (w 0x10ec3a087050ff6 0x191c24e84b3097e 0x22f60cb82928ff7 0x258a0f4c29103d1) (w 0x6fc4a348c181f2 0x191c3ec822e837f 0x18fc37f81e6845f 0x18545dd85770e2e)))))) (q (q (q (q (q (w 0x191c2fa87d9116a 0x13942ca887e83cf 0x12fc13c87410b96 0x8bc0f3850b0966) (w 0x1074403851d0c8e 0x8be5b2885f0bea 0xbe4285c5290f5d 0x20a2463c85f05da)) (q (w 0x5d40888337114a 0x6dc119899310c6 0x1f644108851020a 0x6de32385f5083a) (w 0x231c0db87fb03cd 0x99c42f822f1096 0x2d9420e88070fe6 0x2b4409b8a16836f))) (q (q (w 0x10cc078893c83cf 0x125c0ab4337892a 0x3640a88432892b 0x121437e84ae82a3) (w 0x10cc2878481081a 0x5440b580f103ce 0x115421a82850cc2 0x20844288601083a)) (q (w 0x28ec2b6817d0986 0x126421941518f5e 0x1cfc25740d981b2 0x121446187010822) (w 0x154438587d483cf 0x1d044cf85990eea 0x71c0f384810bda 0x2144300841d0466)))) (q (q (q (w 0x79e13388891042 0x5440b5811915a1 0x844330833701b2 0x15b42bc857703ce) (w 0x1f6422a84351476 0x147426182671112 0x95a0a8c7af02fa 0x43c1c580530516)) (q (w 0x10f4435845715fe 0x1dd435688a30e16 0x17944cf877b0ee6 0xbe4176888902a2) (w 0x10740db82ef05ee 0x208440387f304ce 0x135c2978b6510a2 0x18ac4254053836e))) (q (q (w 0x6dc20e84d700a6 0x6fc19c405396ca 0x99c0f3c32902a3 0x201c3f981b700a6) (w 0x14e0db84d716ca 0x217c17680e90a15 0x6de5b28053100e 0x5ca145c07b1045)) (q (w 0xd5c1b8814b10ea 0x120429888c30cb6 0xa1c10881570466 0x107430d85cb0af2) (w 0xbbc17b82ed0c02 0x10d422a80d905d2 0x1dcc43e80e082e7 0x14740b985e5133e))))) (q (q (q (q (w 0x1f644108851083a 0xa4414680e301d6 0x5f40b582671112 0x3743f984c305da) (w 0x38629780e90f5e 0x160c0f486c91401 0x6dc070884b06de 0x208442882f705de)) (q (w 0x38c07587f304ce 0x3865b2880700a6 0x1c3439f8999110d 0x25642c084cb10c6) (w 0x14a418b868f0e32 0x1f6420e86470986 0x212c07487af04ce 0x14c3f9885f045e))) (q (q (w 0x1ad20b9cb65100e 0x196c2c58293032e 0x2bfc546862912d6 0x1b4443a888b11ae) (w 0x135c19483390d9e 0x1fcc07580e304ce 0x38420e88511042 0x2d94403805302e6)) (q (w 0x5ce07e844481c3 0x2f020dbc4711165 0x11b45fd41e98502 0x8ce1648866845f) (w 0x26b2146c2c911c9 0x10940664291800a 0xcde25487c8819b 0x22c21c5c55d0cbd)))) (q (q (q (w 0xb245b744458abe 0x125e2e189ce890b 0xf92030c01100c1 0x192c4d743e594ce) (w 0x197e18389728a17 0x104437ec075173d 0x1f2620a82548e03 0x14a3eac5c30581)) (q (w 0x14e5b28851026a 0xaf452e80f30f31 0x212c5d6830d1436 0x1f6422c8863021a) (w 0xd423ccc2c50502 0xaf42e580f30396 0x14743ae84971436 0x1c3c425877903d2))) (q (q (w 0x1f6420e87990c56 0x14c162885f0502 0x2d9442f84d716ca 0xe3c3808392892f) (w 0xa840d486ec8e03 0xb140f486b10eba 0x14c1408b650fb2 0xcea029c4970c8e)) (q (w 0x1cec12c41bf837e 0x1f64162828103d2 0xa8603f813e84b3 0xc3224bc58b1445) (w 0x7a4151875d175a 0x14c06e82c50502 0x14e0708b650fb2 0x21ea070c70710d5)))))))) (q (q (q (q (q (q (q (w 0x75c02946b181ae 0x98c12d86b683af 0x214409a80528e0f 0xf341b2405383ae) (w 0x14e0038052826b 0x2a20ebc5c70575 0xa1404540a98592 0x70c34782b90b8e)) (q (w 0x308c24b86b48e1f 0x125e45482ef05ee 0x1de607b842b119d 0x1ad212bc39d04ad) (w 0xfc229439d8ce6 0x1e661b1896f0ce7 0x1d9e2fa8767110d 0x14aa360c31f0d81))) (q (q (w 0x2bca3fdc57706ba 0x842414c99f09ae 0x69c4b748678486 0xd3c3af486b8a3a) (w 0xa14160475f86a6 0x9ec14a487d8d1e 0x15442e382b8910f 0x21c41b38581063e)) (q (w 0x222c22c845d115a 0x1ca422b445990ea 0x1ca631488710b02 0xbdc14d82150681) (w 0x229613281de9113 0xee400c801d0699 0xafa454c36306ba 0xd2422b48ad8396)))) (q (q (q (w 0x135c22c4347868e 0x22c617183188693 0x3ba459c1970d65 0x3be002864f0cfa) (w 0x193e32a81111039 0x22a233ec2670fcd 0xc7c34b48c789be 0xb2403e8233028a)) (q (w 0x103425742338232 0x1a5e30a85170ada 0x232654a889302a1 0x1ebc1198c030f39) (w 0x2412465c7b3003e 0x9e45c4810d1052 0x19a443a888b052a 0xb242e987590e9a))) (q (q (w 0x233c3ae8238919f 0x2a4a467c1c30592 0x99c18f86ef14aa 0xa5413c87e70676) (w 0x174c3ac86d90cd2 0xbe408080f501ba 0x235c26b88c891ab 0x11c13383410da2)) (q (w 0x214442f88230fe6 0xbe4467800511aa 0x232c06e80f50202 0x3f408080f508f6) (w 0x232e08688289193 0x233e0e182c9057a 0x260a46ac47b0ec9 0x184c46a801f0e92))))) (q (q (q (q (w 0x233c3ce86870efa 0x1d5c43a888b12a2 0x1ebc3cd85d30e9a 0x113421585c90f66) (w 0x233e23d845306aa 0x1bdc08683490e99 0x121436282bd0ba6 0x5f40e182c9122a)) (q (w 0x15b428f8746890b 0x224c19c44c7898e 0x2a540c784c705da 0x1bdc377835104ce) (w 0x10ac2e285c10dbe 0x22a4202850e898f 0x17c1cb8551081a 0x4640e5813f00de))) (q (q (w 0x147e23d845306aa 0x20a2362c03d1101 0x99c50580ef018e 0x147c26386f70dde) (w 0x21d444589510e7e 0x12436c86ad0cd2 0x1d643a687570eaa 0x106c00280530ba6)) (q (w 0x172424283550b8a 0x10a4467817d0d8a 0x11ec229844d0856 0x1d0c5bd40498976) (w 0x15444a884130b02 0x1ec02f851f0f26 0x208c3f9813f0396 0x12142e280490eba)))) (q (q (q (w 0x233c0be86c50b92 0x114c226842b0852 0x1b3a024c4bb08f6 0x1efc19d885f0692) (w 0xaf415c810d063e 0x1bda063c1c30592 0x9ac3c143499026 0x6043f3848584ce)) (q (w 0x147c1b18348898f 0x174c3ab8951098e 0xbe4063842908a6 0x11ec2e485c50856) (w 0x147c0c087928693 0xce436989270d0e 0x208c0e582c1063e 0x11ec22983550eba))) (q (q (w 0xd241b187f304ce 0x10a402482f9018e 0x114c2e485c50856 0x12625d847b089a) (w 0x31e16481150621 0xc460e182c90471 0xce2024c8c90091 0x300c468434996ee)) (q (w 0x1ec3d5451f900e 0x19c4522474380de 0x1d0c0a281810ce3 0x147c47d88f306aa) (w 0x201c2e7875712a2 0x40438e81cb08f6 0x1c7228fc80b01ea 0x2ba43a9842b06c6)))))) (q (q (q (q (q (w 0xc7c4a4474388f6 0x72c1bd82c111a2 0x17243ac86d90e86 0x201c28f87530b9e) (w 0x27da28fc04908f6 0x2c642e7841b09ae 0x11ec28f810d14ae 0x12440588070976)) (q (w 0x147e4d887708093 0x1d0e176881f0c31 0xee41a8834d11e5 0x2d5c36287488e8f) (w 0x5ac3bc84530282 0x154c4bd477181fa 0x232c18840498092 0x174c3a688751116))) (q (q (w 0x20e2188c0531072 0x14c18887e91806 0x227c0248053106a 0x1eae2db84568623) (w 0x64c1dc84290b95 0x2fa4228481f8322 0x2d4445848938a56 0x22d4214849b1122)) (q (w 0x212244fc47b0976 0xfec5b6887f1122 0x11ec35f850d02fa 0xdf42a848b189ca) (w 0x22a0e4c5990392 0x11f42f0408b8aaa 0x11e425d88849193 0x233e1dc83509197)))) (q (q (q (w 0x2292352c4e50d49 0x16cc31548a580ee 0x40c228462b924a 0x15b42ad888c91ab) (w 0x22362e6852f1452 0x193e40e810f0c9d 0x156a40eca8b10b1 0x654295852d0a3a)) (q (w 0x16bc0ef83550ada 0x77e1348077142a 0xdbc20d8b110725 0x171429548dd90c6) (w 0xe3c012835a91cb 0xbe43df4025872a 0x23c6015819a86b7 0x218a491ca770a49))) (q (q (w 0x21d44cf84d70b66 0x175c3a689259116 0x222c3a187c2925f 0x18aa3a1c5d10e9a) (w 0x227c12a493389ae 0x22d43b385771162 0x1fda49ec4bb16fa 0x1d0e25d893d0e86)) (q (w 0x24fe13384491169 0x145c34b86bd0695 0x1eca1a5c4bb0d7e 0x202c1a5817d098e) (w 0x84c44b434b88f6 0x22345148b7b1542 0x24fc1a5858307ea 0x1b6425d860104ce))))) (q (q (q (q (w 0x1cfc3a6888b0eb2 0x143a185d70eaa 0x24f449287f68697 0x1a5e1628b94898f) (w 0x1b6408184490d4d 0x1d3426382670eb2 0x1aba1a5c34b0bae 0x1a7451485ad0782)) (q (w 0xc9c5b081b904c6 0x16c4028887b0646 0x1f341db853d1542 0x1fbc3fb83f50b06) (w 0x222c47c836f0fca 0x6043b088628893 0x2dec3cb85b7081a 0x23ca263cb710f9a))) (q (q (w 0x15b41aa85250b8a 0x1bf2257c4af071e 0x16dc21184251512 0x132c43189f311ba) (w 0x104c3cb81810a1e 0x1614257840d0822 0xdbc25d847b098e 0x25443a688f910ea)) (q (w 0x1d5439f885b0eae 0x112449280050bae 0x175c3a687550e7e 0x17342ad834b0c8e) (w 0x112625d893e8697 0x1b642248c03109d 0xd2c3f685d70eb2 0x11261318a288697)))) (q (q (q (w 0x22c444f88a915d1 0x12ec45a864708f6 0x1d1a257cb7d0af2 0x227c07a81010032) (w 0x191c23d84af1162 0x15e42bb84bb116a 0x40448244af96fa 0x20c0c08147028a)) (q (w 0x1dc2263c2c908f6 0x1f9c17687b302fa 0x131c3cb826b0682 0x12bc3f0847b0592) (w 0xd2c2e887590db2 0x28a2263c92f0976 0x1a7413186af0ae6 0x14f402881b916c2))) (q (q (w 0x23e41b783f5076e 0xc8c44585831542 0xb3c5954051864e 0x22fc4058753034a) (w 0x1d4402841b988f6 0x23e43e685610b9e 0x2ffa028ca250b06 0xfd62c188f91116)) (q (w 0x12bc0dc8051144a 0x131c00281cf00a6 0x245438940518696 0x1ea4119817d0ef2) (w 0x213c40982c908f6 0x6e6028834b095e 0x224416785c91729 0xd2c0dc8801034a))))))) (q (q (q (q (q (q (w 0xa9a028c0510976 0x1220dcc61b0a46 0xc32024c051095e 0x8d20e4c34d0392) (w 0x22a40dc81c9058a 0x1724215842906c6 0x40c4488ae90b82 0x12425d851d08f6)) (q (w 0x10042ce404980a2 0x69416181ee80a3 0x68c34789588373 0x200c56b88550c8e) (w 0x157428e85550372 0x70c27185630fa6 0xafc31985de8373 0x11cc2ee41c990f2))) (q (q (w 0x20f442c855303df 0x299c12981b88467 0x1d3c3aa88770e7e 0x214447785d50fde) (w 0x20f442c88470466 0x8ce48485d08373 0x2ff40d88a9f0a7d 0x15842af836708c2)) (q (w 0x191c38b42c389c6 0x109c23684628697 0x2364477885088c3 0xb0c4b044af859a) (w 0x2e5c23a8b7310a2 0x21640dc84af023a 0xca431241b9907a 0x158c2e9874d1116)))) (q (q (q (w 0x132c31442c38abe 0x12be15f8bfd063e 0x7ac1ff85450709 0x17244bc846508ce) (w 0x11dc166811d0576 0x28f44f4884683d7 0x11dc166855f0ac2 0x131e0f5831f0362)) (q (w 0x15144238b130a71 0x132c234836712f2 0x15842af8563098e 0xc7c0d88477023a) (w 0x21dc40241eb83d6 0xa0440184af0ee6 0x2d9442a81eb057a 0x4742af82cd08ee))) (q (q (w 0x7ac161885083d7 0x112a0dcc83d0372 0x247421d41eb9152 0x131e2b68ad68587) (w 0x1bc41cf84a301dd 0xb02077c0050caa 0xf9c3d5439f823a 0x191c56245239536)) (q (w 0xeac1d884188a73 0xec40c084188a7f 0x12cc288850d0756 0x158605880b88abf) (w 0xb02046c39d0119 0x14c3ff439d80d6 0x14c37945638ffa 0x8a434d45738092))))) (q (q (q (q (w 0x14c3e345858a4e 0x14c1a145df8f96 0x276c2ef469b954e 0x254439f81de8bbf) (w 0x1d643ab87550d5a 0xe1234ec4130baa 0x29a2353c3f70032 0x6400e83b9069a)) (q (w 0xd0e20b87910686 0x157a37ec4e1165d 0xa14199471789ba 0x90e15f82bd0486) (w 0x2da2223c4e3088d 0xc1445e47439152 0x179453884648e8f 0x47c06d47518b82))) (q (q (w 0x77a3b0c42f050e 0x1ccc2ba41df8826 0x22e415145758d6e 0x1dc613388e28e67) (w 0x26543b885590fd1 0x2bbc41c8b65106e 0xc043994771859a 0x19a399c28905da)) (q (w 0xaf41cd8a8709f6 0x1dc4416811d1436 0xb3423f8aef0f8a 0x2ac436747718502) (w 0x17dc1268b148ef3 0x27aa2fbc1ff038e 0x17a41c547ab859a 0xbec19c48598bd6)))) (q (q (q (w 0x21e613387d090b7 0x20e42ac83290fd2 0x20bc1668aef12f2 0x20dc17d847f0f56) (w 0x1dc63b887fd16ca 0x21d41db8a6508b9 0x108c266886288bb 0x16d4263852c899b)) (q (w 0xbec14d8295032a 0xa34040875e898f 0x31c16481c303e2 0x22365a5829a8ebf) (w 0x158e3ff80490ac5 0x24e2448c4b50771 0x8340c681910402 0x18042a983d6912f))) (q (q (w 0xf5e0c9818d0402 0xb5a44fc2cd13b5 0xb5e1068207059a 0xa9444b80530735) (w 0x63400b819105a2 0xb5a1cdc89f0f96 0x177a16bc7d90c3e 0x177e1668645135e)) (q (w 0x116c38886d910b5 0x1bba322c41d06de 0x1f1c322867f04ce 0x5c008801b135e) (w 0x4342f8831f0fa6 0x1f7432482cd1206 0x1f2c16b86f70bbe 0x1f641cd871d113e)))))) (q (q (q (q (q (w 0xb5e00d8011002e 0x154c4da889d0311 0x1f7402986f308fa 0x1f2c16b87cf07ae) (w 0x64c0c787d9113e 0x5c008801b040e 0xb5e16289da8313 0x24ea1cdc2c913b5)) (q (w 0x64c2a6854f040e 0x8043d043d7831e 0x6c2b986f90322 0x1bba2efc0170022) (w 0x1d6436c85df1292 0x177e00b801b0022 0x177c2f8c31f073d 0x15cc37c83d70b9e))) (q (q (w 0x440c781910fba 0x17c21ebc01b002e 0x22422efc18f0322 0xeb43db46458982) (w 0x25743dd826706aa 0x7c180865f0672 0x4400d849d0c8a 0x4d416d43ad802e)) (q (w 0x6041d6850f082e 0x63410084e308ea 0x24ec2ef83790c02 0x1b643a7854f040e) (w 0x1cfc5b8871f0eb2 0x16043e385cf0eaa 0x6c0c781930a9a 0x6da100c0170022)))) (q (q (q (w 0x80458b86f709c6 0x63c2a685810bbe 0x6c00b80110326 0x60a100c7cf07ae) (w 0x8040c9818f002e 0x22e415341838f9e 0xbb417d83010f76 0x190a100c18d0322)) (q (w 0x1b644f685e5183e 0x15cc3ee85cf0eb2 0x4400b801b0dee 0x108c241845685b7) (w 0xb61e1802c875b 0x1ae455285550f6d 0x921ebc7d30f82 0xce41eb86350b4e))) (q (q (w 0x1d3c43b87590db2 0x1bc436d80070402 0x1f043ab8951005a 0x1f3c2a88367075a) (w 0x1d3443a818f0326 0x5c2b987dd0b9e 0x18d63e980110036 0x18d419083d70681)) (q (w 0xffc16d83ad005a 0x64c0c7855106ce 0x21d43ac86d90f9e 0x173c3ab89510e9a) (w 0x5c2b987dd0402 0xf8c00380110036 0x173c3a6888b1486 0x6c2b987dd0306))))) (q (q (q (q (w 0x154216dc0170022 0x63c3e582db0706 0xb6e00b87cf0326 0xb6a1e4c3c90959) (w 0x3ec15343d78bbe 0x1e6c17682fb0f76 0x187c199839e854f 0x834103818f0322)) (q (w 0x138c3de420785b6 0x255415387be841b 0x8343ee818d0322 0xb6c1eb82070dee) (w 0x81e00d80170022 0x2c5a153c4170a1d 0xb6e0c781910be2 0x6c16d8b730ded))) (q (q (w 0xb6e2c080170022 0x222c47a84cb1751 0x2b643f085d70e9a 0x5c10385810306) (w 0x14441e783b88667 0x11d40c087170a2a 0x2dc438f84e30c8e 0x16542e787550e7e)) (q (w 0x4416d87dd0666 0x5c56c85810036 0xb6e3e78183040e 0x22a41ae85fb103d) (w 0x99c2d5856d0a56 0x4400d85550dde 0x16540c9818d002e 0x290c3f043338b02)))) (q (q (q (w 0x1d54445873f0666 0x1f7437985d50e9a 0xb6c3e58573000e 0x4400d8183040e) (w 0xd020c1c7cf002e 0x19ec36e80250b4a 0xb43e6845707e2 0x18342d885b30bd2)) (q (w 0xdbc3e987c10c0e 0x21dc3ac86d9000e 0x1d3447c88750e9e 0x1f742e7875712a2) (w 0x4400d80170ae6 0x12b40ba8954804b 0x16dc4f68457075a 0x1f0429a83b70b62))) (q (q (w 0xe3c29183c10fa6 0x942b6852b06aa 0x1c0c9818d0402 0x21d447c875712a2) (w 0x15cc3ee85cf0e9a 0xdbc008801b002e 0x14ac1aa838f0b42 0x64c0c680250ada)) (q (w 0x2544003820106de 0x15cc3ee85cf0eae 0x4400d81890306 0x2bf42334025802e) (w 0x11c4213811d036e 0x6c00886f30403 0x1be40c1852f002e 0x81e00b80110036))))))))) (q (q (q (q (q (q (q (q (w 0x9437c82d70f75 0xb5e00b801b0022 0x64e0c9855b07d9 0xc7c16dc2fb15e1) (w 0xccc0c987dc8667 0x1bbc2ea87590db2 0x63c0c8839f0736 0x1be40c1852f0b9a)) (q (w 0x10d400b80110036 0x82a008c289040e 0x4416b401781c6 0x1952008c189004a) (w 0xc1c00f401b86e6 0x60e1fb8384804b 0x10ea0c4c47f0bc1 0x15bc437418f95aa))) (q (q (w 0x27fc302419186ae 0x81e25e84528327 0x1442105c4e313f9 0xf3406142d7879e) (w 0x63a1b9c36507b2 0x11cc231418f8862 0xeb644785328737 0x112a1dbc49f0c11)) (q (w 0x12940c843b9893a 0xd441a787de8323 0xfb623a83d78022 0x153c2a5824b0b3d) (w 0x15fc295443b8aa6 0x1296271839a893f 0x1dba291c4bd0895 0x3b4379857f88f2)))) (q (q (q (w 0xea41d783ed154e 0x3b61448011076a 0x2b6c2ff8209161d 0xa043e28ae30b96) (w 0x16861a9852f058e 0x168438982c713d1 0xd44076847911e6 0x168600883b5069a)) (q (w 0xb9e10482e7161d 0x3b41738aef0bfd 0xed41f685a10d36 0x172c16383af0752) (w 0xd4c00883510502 0x3b458f843a81db 0x441d7834f06a6 0x2a9c36f804a81db))) (q (q (w 0xed41d483af07da 0x6bc24f42e78022 0x127e11389c88877 0x1f422d0cbab0a56) (w 0x2bbc15f86f7063e 0x10ec0ff81cd059a 0xb9c37782fb04ce 0x3b438e834d06a6)) (q (w 0xfb455380530dea 0x441da83a9075e 0x19b2173c52f021a 0xd4c17387130aa6) (w 0xfb45538053069a 0x441da83a9075e 0x10ee10f8a1285cf 0x1bbc4c983b30e21))))) (q (q (q (q (w 0x19b42a985590e26 0x1c7420e834d06a6 0x2a9c02986f501da 0xed41d483af07da) (w 0x1d8a173c2e70022 0x160c304876d17be 0x1c4c45586f70bce 0x1bd4183866d0aa6)) (q (w 0x23cc00f849d01ba 0x11e4291844b089e 0x2a9c1a8834d06a6 0xed41d483af07da) (w 0x1bcc076871d0022 0x160c3e640ed85ce 0xd4423d844a85cf 0x3b441180070de6))) (q (q (w 0xea41d783ed154e 0xece008834d076a 0x127425e80250c11 0x11ec504871d0766) (w 0x1c3798351069a 0x1bd42e7874f10ee 0xebc1f68aa70ae6 0x208c00883b50752)) (q (w 0x296c295402581da 0x7c183860d0ada 0x1d64334834d06a6 0x1bd42e7874f10ee) (w 0xebc1f68aa70ae6 0x208c00883b50752 0xd4e01285b501da 0x5cc103c47b040d)))) (q (q (q (w 0x1c379834d06a6 0xfb455380ed1046 0x441da83a9075e 0x1c7423d8a0882e7) (w 0x1bcc1a8834d02e6 0x2a9c0768823000e 0xed41d483af07da 0x1bcc49881738022)) (q (w 0x2a9c0768823000e 0xed41d483af07da 0x2d3c008834d06a2 0x127430188d50e3a) (w 0x19a401285b502e6 0x1c2e786f30eb2 0x3b441185730dea 0xea41a883ed154e))) (q (q (w 0x441da834d075e 0x3b62708b42804b 0x116a0b9c4dd1685 0x1b8c5f1434d8b66) (w 0xea6323855e86a7 0xece07980ff0df1 0x1be21dac1190789 0xa8a1e2c1150232)) (q (w 0x3a447f45238206 0x157e45188d71652 0x18342b9c911123d 0x235c43b86808b4b) (w 0x105420b8a728bbf 0x114c29085e28be3 0x10e02186728bff 0xff606183fd0171)))))) (q (q (q (q (q (w 0x11a2301c2fb1289 0x1c8a202c401080a 0x183231ac21d0432 0x5ba184c3090ae2) (w 0x2a8a322c1691312 0x103c20886f101de 0x3f446d46738caa 0x19fe26e8b848cf7)) (q (w 0x1132340c4771235 0x3f410344b7896e 0xb3423e8140840f 0xfc069834e8db7) (w 0x34e43681ae807f 0x218236ecaef1071 0x1b7423e8ae30a16 0x1a2407e87248dbb))) (q (q (w 0x43413381410672 0x6042ac845f0fea 0x2dc417387950b6e 0x1b3c39c870b0e56) (w 0x2c042c183f50eea 0x25e44f5884d06de 0x11fc36e84d70652 0x2e6451542e78a16)) (q (w 0x210a22fc47f0a36 0x159c22f868985ce 0x1bd421a847f0bc2 0x1b7e285810101ea) (w 0x51c226803714a1 0x5f425e8207160a 0x2aa40d888fa8dc7 0x50c283806f089a)))) (q (q (q (w 0x1b6e23f85e10db6 0x99c36d811d0d11 0x10d436e83290fea 0x802344c50b0dbe) (w 0xb9c421811d08be 0x11fc2f086890aae 0x542100c50b086a 0xb9e3d8872501d2)) (q (w 0xf84171857b0635 0x24c2ec841702de 0x1504508431b8982 0x138c31f863b0562) (w 0x2b64158864088bf 0x17045ad8961094a 0x11cc324845f0a17 0x169222fcb9709c6))) (q (q (w 0x19242854557949a 0x142e5cb84e308e6 0xcc415884050b39 0x117c285863f0c76) (w 0x138c2398649172e 0xf3c0fd41ef83de 0x11321fcc48f07f2 0xd745a0445f9172)) (q (w 0x105c20a81fa8a17 0x4a41fb84688b4b 0x4a627086bf0a1a 0x176619482671175) (w 0x11fc4bc85590fc6 0x192c40486491016 0x130404b46898312 0xb344f440978756))))) (q (q (q (q (w 0x1a2623f86891002 0x129236dca8f0c2d 0x12962e08b5b15b2 0x16ba36ec37f1259) (w 0x2934391425f84be 0x1c2e51988688dbf 0x1374389c74303f5 0x206c5ba83848e3f)) (q (w 0x1ffc00387fc8e57 0x202a3a1c47508f6 0xfe43de84150ce2 0x2c9a338c73507f6) (w 0x2bd43ff476387f6 0x12c424887fd000e 0x13f41e783f903f6 0x173434e87e28923))) (q (q (w 0x124420a87850ec6 0x60c4ad8bae8923 0x202c52689ee8d3b 0x12c425a869d1036) (w 0x202424883f9093a 0x21ca282c5050ce2 0x209c5b8469d90fe 0xfec3c2869d1016)) (q (w 0x14140fd85a50d4e 0x1cfc1e783f90a06 0xfe624885cf0eaa 0xfe2248c42708c5) (w 0x2e343c243f989fa 0x202425e84b10b4a 0x1ffc00387fd0ce2 0x1a2440343f987f2)))) (q (q (q (w 0xfdc34e43f987f2 0x11bc24843f787f6 0x23e444589d68923 0x11ec22f45038b06) (w 0x1c5b987fe88bf 0x234413386de8a0b 0x2ec42e481fb00c2 0x1eec08e8af50cfe)) (q (w 0xdfc1bc84e30e86 0x27bc405850502b2 0x1c3ff83010952 0x17a4222853480c3) (w 0xc2453f86090b62 0x1d3c3a6887711f2 0xd9c03088010b9e 0x27bc40587f90a0a))) (q (q (w 0x2b54218843906ae 0x11aa030c4a90602 0x14e215ac5c9056a 0xfe4288443189c6) (w 0xdfc23343f98a2a 0xa1c08f82bc88cf 0x6dc270871e8a0b 0x23da29cc471084e)) (q (w 0x2a5c299467181fa 0xd3a34ec88b0a06 0x12445a3851b019e 0xd3e25c81fa819f) (w 0x124626e84e103f5 0x20ca28dc5fb1585 0x33c55b46df8bea 0x33e213846f1632))))))) (q (q (q (q (q (q (w 0xd3a38fc17f0a1d 0x9342cf434f8962 0x3c07c8096849b 0x6a449a409782fa) (w 0x167e162883f01e6 0x68e28e85550345 0x1d8e01e83d906c9 0x1dbe32185c30571)) (q (w 0x1bce08c81150de5 0xb86170822110cd 0x109621184250e01 0x19a44a785b50e8d) (w 0x1d1e3a788770eb2 0x2aea277c4ef07c1 0x26423cdc38307fe 0x271a329c1ad0ca6))) (q (q (w 0xd8429547a186fe 0x14141f647c1835a 0x1f3e60188448f8f 0x1f462ea88eb1319) (w 0x283a3e9ca430fed 0x131430d45fd8bfa 0xca426b8a22898b 0x1f7e08c8a168fb3)) (q (w 0xb1408a859f1435 0xb143ef80248b3f 0x167c3efc28103d2 0x1cec3818a1a8b3f) (w 0x3cc3ef473b8502 0x14c3f5459f8b3e 0x13fc30d47df8fd2 0x1a7c0c547e18c2e)))) (q (q (q (w 0x18cc36f861707aa 0x62e2bb85f50c72 0x10cc3fd869f0989 0x68c0c5855106fe) (w 0x14743eb82c10d1e 0x15dc2fa81cb0b3e 0x14ac1ea834a898b 0x1a3c0d187e10d3e)) (q (w 0x17d42cf851d0662 0x150418e41a38aee 0xc762bb851d0a4e 0x22a1a5c5f50fc1) (w 0xc741a5869f044e 0x15dc2cf851d0346 0x14ac1b980ae8117 0xd2c34f82210ff6))) (q (q (w 0xafc09c813b00da 0x154450785970316 0x1314142808b0dd2 0x15dc0e5859f0a3a) (w 0x2172045c1190032 0xa4a057c8070c06 0x293448f418b8e4a 0x19a40c588090fc6)) (q (w 0x68e2eb87590db2 0xafc13c831f015e 0x2be0e58139142e 0x89e33380e9066d) (w 0x1b4444088771215 0xc7c347885b0132 0xaf41608139026e 0xc7617d82790b6a))))) (q (q (q (q (w 0x2dec01580e30ce5 0x21dc39f82950526 0xbec36886d511ae 0x1ebc18e83410057) (w 0x4413382fb044e 0x15442c08019008e 0x1ba43f988511042 0x26d4403885d0a3a)) (q (w 0x26d441a859f0396 0xac42d43378396 0x1ffc3f5884304ce 0x9e418f863908d6) (w 0x11c50b82bf11f6 0xae0dc81cb0b02 0x1e9c3c684c116b1 0x1d0c421865f16e2))) (q (q (w 0x1cfc3a7800716e6 0x4e409b85d70eaa 0x15442c080070056 0x72c374851d000a) (w 0x1ff2015c59f004a 0xac3f48837167a 0x167c08c847b066e 0x1ba4008808b0032)) (q (w 0x22a4292402b804a 0x8421a5c57b066f 0x7244e2437390fa 0x1a40e582cd0aa6) (w 0x144c0be80ae8393 0x149c09a83d5032a 0x18e4319857b0a4a 0x442cf82bf0d1e)))) (q (q (q (w 0x72c2a681c900d2 0x199c3d740af8a3a 0x4d641a880710ba 0x1d0c3ac86690315) (w 0x1a7c0b781350bae 0x149c2c283d5032a 0xa14108857b0a4a 0x4d62cf851d04f2)) (q (w 0x1c3f48b3d106d 0x1fac16d88428317 0x62e3ac86d90316 0x2202235c5d70e86) (w 0x2e9c3d781d30132 0x20d4403885d1082 0xb0418f868f08d6 0x2bc09c8137026a))) (q (q (w 0x640e5859f115e 0x11ec03480110116 0x9401581c906fe 0x4d63a18806815f) (w 0xd5403b831b0f25 0x38c339838f072a 0xa4c14a819901ba 0x1b4c46b8877124e)) (q (w 0xbec42880050da2 0x13cc31e413990ba 0x175a18dc7d50c86 0xc7409c418b8316) (w 0x2e9c42d87af02fa 0x1fcc42e884104ce 0x4d4008818b106a 0x150418d831f0b3e)))))) (q (q (q (q (q (w 0x72c023847b015e 0xd9c008808b0032 0xac0e4806906fe 0x684146408b804a) (w 0x22c054c5550152 0x94008802b00d2 0x3740be80d28057 0x2e9c17d88b70f5e)) (q (w 0x1fcc42e884104ce 0x22e0c58195106a 0x1ff440380070ffd 0x21045d387ae815f) (w 0x5f40d1883510ba 0x5b408540d3815e 0x14941ea80d3027e 0x22c18f82c104f2))) (q (q (w 0xdfc0e5851d015e 0x654012806900be 0x55c2cf80090d3e 0x2a434f81c9053e) (w 0x167c008802500d2 0x80c2bd851d066e 0x149c01280190056 0x147401280190af6)) (q (w 0x72c00888af06e6 0x42a045c02500d2 0x24c1ef83d91126 0x13dc276813f0176) (w 0x844128827509f6 0x190c31e85c9050a 0x147434787d50582 0x17c01580190b3e)))) (q (q (q (w 0x1a400880a900ca 0x22c2a080250396 0x1f54323863c81a7 0x150401280690396) (w 0x4e44c641a38116 0x1e0441a87f30f26 0x42c05d87b905da 0x13bc1ae83d9015e)) (q (w 0x13b40ab813f01ba 0x9e40d184fb09ee 0x1f5416086430c7a 0xac023859f0a3a) (w 0x19402f837f06ce 0x1a40e480110152 0x80c04585410396 0x9400c80d30af6))) (q (q (w 0x59413a82308273 0x5140a1810b02f6 0x68e012806900be 0x172c56d86370a19) (w 0x10cc0d182ab0fae 0xd741e683d507b2 0xdfc2cf851d0a42 0x9403480110152)) (q (w 0x1dc3c941a38af6 0xf842068417072a 0x1b4c04c89270982 0x99c5d3885b0f5e) (w 0x20d43f9885d1082 0x177a04cc0af0316 0x22dc36880dd13ce 0x99c0c5c2fb10b6))))) (q (q (q (q (w 0x8c640387f310ba 0x2e41e7813108a5 0x9a453640b9817a 0x1fd4242818a817b) (w 0x2f43f1413183c2 0x8c405c81310f0a 0x14ac21d81950012 0x147426288250132)) (q (w 0x17c1bf83670b3e 0x72400880a900ca 0x262bd802500d2 0x50c5b4817d0215) (w 0x242e482ab028a 0x34c09c831f0346 0xac00c859f0116 0x26012806900be))) (q (q (w 0xf7c1ec83d309dd 0xdf4596402b87ba 0x1b6412e408b8396 0x2b5c3a6888b0eb2) (w 0x1d3c43b82fb0bce 0x3d408083ae8133 0x12c425c82548153 0x2f6142868a8173)) (q (w 0x92069c2651335 0xaa40d682a30506 0x16c459d86428263 0x10bc38e41398bca) (w 0x4fc03d807f15da 0x62e0c08475023a 0x143c39a837911e9 0x98c2bb83488347)))) (q (q (q (w 0x16242f285ed1186 0xca431486270b16 0x124454687350776 0x1fe440184cb09c2) (w 0x8c610e833c8393 0x68c128c67f0f21 0x1eec0e481350742 0x222c3ac86d90b9a)) (q (w 0x16a20d1c5d50e9a 0x9761cc840f0aea 0xd5c2088c150871 0x1f8c0fb825d1186) (w 0x2914133826304b6 0x16cc2f785e70bda 0x1d3c45187f91006 0x1ff42ea87550e7e))) (q (q (w 0xf045bf41f78a72 0x1d3c43b802d1282 0x9762e7875712a2 0x9a625884b90e81) (w 0xf1213ac55510d5 0x137c1d4428d823a 0xfe0c6803e853f 0x232a0c6c17b1181)) (q (w 0x10b40b942ab8c96 0xc6e27483f682e7 0x4d218ec47b0ce1 0x10541a141358d12) (w 0xcf62ae8574866f 0x17f2094c4750251 0xc1c11343438b7e 0x8d611a873a844f)))))))) (q (q (q (q (q (q (w 0x277a1a3c3470c9d 0x10436243499662 0x77e0e781de8083 0x30c05d82450161) (w 0xa3c33285de848b 0xbec43b8355086e 0x7e45d5864486e7 0x26e04d864486fb)) (q (w 0x1a3a1ccc68f15a5 0x4c01243a98022 0x29d40c385bc8783 0xf160ff88de830f) (w 0xf3e52188e112d9 0x14421eac5590d01 0x2d0a1ecc4e30c8e 0x3dc5ae43dd89c6))) (q (q (w 0x10ce20b814887ef 0x11cc4ee86fd0a2e 0x3f4417446b82fe 0x11ac248c83b00a6) (w 0x20ba235c4c30c96 0xcda258c0530092 0x5fc261851713ba 0x20ec5a9882e866f)) (q (w 0x126457a44c58962 0x14c41d84dd0f0e 0x10ce20a84328933 0x10e41aa857707c1) (w 0x21c42f6858909ea 0x211c40a86270c52 0x222c19483bb0c02 0x173c3a7874d1146)))) (q (q (q (w 0x524049864b1096 0x143c28b84cb09c2 0xf6442784990866 0x20ec0bf84c302b2) (w 0x14c41d847500a6 0x1054270850e8867 0x192c262884a8933 0x10cc417846d066e)) (q (w 0x11e42358884866f 0x20ec024884b0c96 0x130c219882f066e 0x212c24882aa866f) (w 0x20ec02984b1105e 0x1434353839a8557 0x17042bb814909c2 0x130c0b281250c3a))) (q (q (w 0x192c15584730e2e 0x200413581e6824b 0x213c3ed82ed062a 0x14441ec81490996) (w 0x130c06e81250d7e 0x192c38b83370f1e 0x1b2a092c2ab08e6 0x13e4440816901aa)) (q (w 0xe141cd40d588e6 0x18542e080d516b6 0x1c5c26183d107a6 0x3561d384730c96) (w 0x59632584c31141 0x59406a81290291 0x11cc32587170986 0x35609282ab16d6))))) (q (q (q (q (w 0x2e0a092c4c31669 0x4a62e083a716b6 0xbb4194877912d9 0x213c09484cb024a) (w 0x17e415585e50bea 0x5240be86be824b 0xaac2618717024a 0x354522884a824b)) (q (w 0x4941358647109e 0xaaa06ac3370f1e 0x2b2206ac0d508ea 0x1fa2092c3e907ce) (w 0x14f20a4c7f50092 0x14520b2c23b047e 0x2154025423b8636 0x15fc42188370fea))) (q (q (w 0x140c367404b8fea 0xaae0c08334847f 0x1fd402584731701 0x2ce2025c7f50596) (w 0x159a070c79501c2 0x2782165c68903d2 0x5f419482e7023a 0x624133864910c2)) (q (w 0x38218ac2cb0096 0xb9c07c814700fe 0x159c42189e10652 0x218423f82cd023a) (w 0x12c0c482670c92 0x38618a82cb021a 0x210c3728b0d1099 0x1ec02f8b990f2a)))) (q (q (q (w 0xb2e166814500de 0x1c940d889170671 0x1bd414380f1057a 0x5044f2806f0596) (w 0xb2e1668267028a 0x1e545fe80771571 0x5f40c082e713c2 0xb3419482cb09f6)) (q (w 0x99c324886108fe 0xb2e070804b0312 0x2a1c2c187d91085 0x19c0e584fb109a) (w 0xaf407980ff0dea 0x218423f8281046a 0x12c0c482670c92 0xb2c34482d101c2))) (q (q (w 0x3862e285268097 0x12c41b82cd0401 0x1c08e88428097 0x12c003885c8403) (w 0x3fc07986f48597 0x2aa218ac3b505cf 0x1ec37a426584ca 0xb1411a433580fe)) (q (w 0xb721cdc103066f 0xe6e1cd82dd83d2 0xa0407f80f31049 0x50c3c483be876b) (w 0xe6c41b8201059e 0x20dc165884308ea 0x210a100c1a50736 0xe6c41b82cb07aa)))))) (q (q (q (q (w 0x80618a820110ba 0x210c08d8475145d 0xb3e1cd88370596 0xb2c42184750289) (w 0xb3a18ac39b106e 0xd437a42cf858a 0xb1408e8a1a806b 0xb2c42182cf05ce)) (q (w 0x2582167c39b106e 0xefe23a8117085e 0x2d1417382c50281 0xb3c23a82dd09c6) (w 0xe6c41b82cb1086 0xcd43e0808487a3 0xefc100813f175e 0x32c5e289610b8a))) (q (q (w 0x138c16e867f07a2 0xb2c4218475059e 0x14aa1e9c39b106e 0x17c1aa8315053a) (w 0xf4c06e82e7087a 0x106c508874f1146 0x32c5e289610b8a 0x138c16e867f07a2)) (q (w 0xb2c4218475059e 0x32e2eb839b106e 0x5040a28b9905cd 0x32c42e847705a2) (w 0xe6c41b82cb1086 0x20dc1658843023a 0xd459540cb8736 0xd6232805b085e)))) (q (q (q (w 0x25fa02dc04b10b9 0xa764308a450302 0x1f7407f83a10ab5 0xe6c41b82cb1086) (w 0xb3e02d85cd0402 0x138c16780350285 0xe6c41b82cb1086 0x17143298824806b)) (q (w 0x258450880350b92 0x1f7414e83bf05ba 0x32c3fa82cb1086 0x16c100839b106e) (w 0x20dc165884308ea 0x7ea01ac2c50736 0x1f3202dc173168a 0x266a065c56f088a))) (w 0x724405420184d6 0x201c2b188f516e6 0x14da0e4c8090d12 0x14ec587036a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,8120885333),(4,77077544378092645520654468),(5,1148557008099885213),(8,163),(9,119860593524869),(11,14647097636781151133702),(12,119860593524871),(13,14647178704324095262724),(14,119860593524883),(15,702641815212294172),(18,9798992004),(21,1017926227808551053),(22,180326148710470),(23,126033652911562739270451205),(24,66498889919009148548333701),(26,16912916604),(31,896314743211597958),(32,66498963746517840032841861),(33,990910679572848773),(36,139102516093015),(37,16913473660),(39,1288081174635429895),(40,131407076188334),(41,16979255381),(43,129659876868988179732037639),(45,67103352950437843873882164),(48,6641390883015018053661),(49,13825794191),(51,972878685790273671),(68,47189744013587044282383003896950980625),(69,1148544913740783751),(70,262466260059102798556430442500),(74,544759510126030430011116372101),(75,13758603397),(76,1697926886896156725),(77,5111711973283744732749792606847120),(84,959380530956247174),(87,1117010369560608820),(92,995412629463040040),(94,105015374389413),(99,15503532179),(101,59485488382477503791283546229934866476),(102,15827698255900113534995),(103,9187478468785342161058),(105,1441220602986995729),(106,139103657238630),(107,1612356293946564646),(108,117661972979867),(112,129757943062692),(115,32039855016569794759639046),(118,972895731106570375),(119,2535563671855190644012429787316228),(130,1148557004878659741),(146,1720444885033164879),(148,9261301474976778084557),(152,846777897163325574),(154,14564098100),(156,108208269694890482143649862),(164,6198664521646495924264),(165,188022327492615),(166,4686036005155095838768),(167,9224371956933029240979),(168,38386863039906499495591956),(174,1441203012210237461),(178,1612345296145604655),(179,71635791567149200395419796),(185,120411020517511),(193,126457864577158),(194,1720444884831682607),(195,69294386217543248529812264674453372978),(196,2097401),(197,8486470646792258199604),(198,990895282651799685),(199,4612231004565539356692),(200,1711554783766814797),(201,114856291674506783622119516),(205,1315075283132653572),(206,1315079681447600132),(207,572025877991931974),(209,42041521135685032474680729870177083444),(215,810742502202318980),(219,14899929301),(220,876630),(221,9371990951566763212966),(223,4685896367176086364180),(228,14094753733058587754548),(230,1035923583082487942),(232,115465624470698665555320926),(233,1117014217448464504),(234,32040297616812779986280454),(235,124807321944214),(239,13578280981672371757073),(240,8120680489),(241,126457663250599),(243,4685896366076104933396),(244,1482885),(245,8117549295912521187534),(247,17114800343),(251,7932910669455277629492),(252,16913375373),(253,981897982156111924),(254,1769972931565568044),(256,175930249289745),(258,12818784316),(259,14295793821),(261,140202162692246),(262,140204713033943),(263,175930249486377),(264,102266259734690),(267,2576175536713327825017577018982453),(275,68725181423645),(277,8560239617486827618436),(279,139102651064453),(280,1441211808303415341),(281,3121273),(282,101167217688724),(284,9371986422124787318934),(285,77380661294731738014671008),(286,1117012568382251128),(287,1445725306287079486),(288,130870278536229392593764366),(289,1144015472301490326),(290,62871743399174749788635270),(294,139654017433791),(295,16040902799),(296,7969961828671443574917),(298,981897982156013608),(299,56830500675521953608086827419430060040),(300,1148554256569237624),(302,572025880273592390),(303,1657384041869320233),(304,108205649932928860409086015),(306,279245719435616264),(308,1117014217918627960),(312,8191322751510926114966),(313,17614197995917986568899588593723547654),(314,127007888580741),(315,14021056788617746849869),(319,24698019857),(325,9150242665829321703544),(326,10134519894),(327,1711436585126035509),(328,1918587496001439842308),(331,93098061454750995682852868),(334,1612345298024521769),(335,140204712878296),(336,7969714098256210960517),(339,8191345279406076854417),(341,972878685924393105),(345,14094924830806597419078),(346,999917328065257639),(353,102770058275970783923052564),(357,138546787311701),(363,9445732883617849909408),(365,1441220604396478505),(367,126035017979635242799349786),(368,105016045478050),(372,124258908332187),(376,14094753694022032130095),(382,1720444882952634415),(383,1387176309222187044),(385,51177427936563469212387985891740778502),(388,1711436584051908637),(389,9445881522747927412910),(390,1139514621721690274),(391,1139514621251829917),(392,1144053409076641879),(393,210021687222397),(397,9445881502405955821775),(398,117108525678728),(409,1441256892508053545),(410,1134987380178100348),(411,12147933332),(414,4575283464424686731308),(417,77078282306397989200248994),(418,1076464776895651990),(419,1788117074863382532),(420,69521204589670399416123540),(421,70126036447871639431520429),(422,1540298698364862486),(423,995412629463138356),(424,950348591616016516),(425,1535784103621296196),(429,66524614664221),(434,116561924366468),(437,196819494387791),(441,126039076547071979991506965),(445,972878686528372871),(446,76171071383303461140668564),(448,126458200178887),(449,117661570228358),(450,126457663250566),(451,126458200121478),(452,202318663221295),(453,37782953658532082238308398),(454,1657385140776935433),(460,9408681751888803446946),(462,896320791397974151),(463,118210252128422),(464,69823657410009289765077124),(465,1387177408666705956),(466,15053020595190753755202),(468,17114325164),(470,69827109380190),(471,932334193106534532),(473,963869836059918422),(474,896317493064515733),(475,14020088513048997437500),(476,972894631594852445),(478,1153058408704376992),(479,17114521747),(480,981897982155833478),(482,138551150108828),(484,269902968529932455462302138396),(487,69827377684540),(491,972895726811005060),(494,1148536666665402503),(498,111225750624969260362235932),(502,118207298977924),(503,68629144009654251201440942259461283910),(506,1860056472005304382),(507,990910679572783251),(508,9445732883615903383604),(510,7637744768020833730696),(514,1076479072627450006),(530,54500497978026192790541564128384065542),(536,1148557008637190350),(541,124257968726189),(546,33551491928950896100589612),(547,140204712845502),(548,1657394489109307437),(556,1022608294704956338390071697430),(558,1022615853111144877463259627542),(559,8117526774607191113756),(560,122060220833990),(563,8523368657784918950023),(578,11275468849),(580,1531276106215890964),(582,15237839349687421558878),(586,122608030015634),(587,14905541226990418763829),(588,8117540288163107569809),(589,1148538865957093530),(591,8117346605888185802900),(594,631425289318279795305568993495),(598,262471399174598936929398964252),(599,945851479941218425294440882286),(600,1139537157682937943),(603,8080646798916378140820),(611,114859317102682050759401492),(614,1540300898462031959),(618,9408915964910768808070),(634,307041169708493860410606764060),(641,1860056472005165118),(642,118209849376915),(645,118761551667348),(653,9445881510103007060174),(655,139650795970704),(657,959370087072440498),(660,140204712624285),(664,1819512527668027438),(665,210015244574814),(668,118211795648564),(671,14698553488),(683,6641530496804033626153),(687,1878047778421514269),(688,510084495341827310257418862726),(689,1139528365549494324),(690,563016480049553468),(692,131407076245671),(693,9298203972522273767557),(697,25568968745),(712,314470321470415540720478142508),(713,756690507694317608),(718,131407076245678),(719,1892533),(720,68312426258419626032734356),(722,981899629812654132),(734,1878068121400131634),(748,69827377815593),(750,140204444549336),(752,17181909208),(760,1144034166146474110),(761,9371648620261259255829),(763,1044962119492427926),(764,1153060609606656157),(767,75263749811297728177938580),(773,126451018555440),(775,9482765988851342614706),(777,10804756496),(784,13577375647635077586992),(785,945862663279975253389777682526),(789,69825901346903),(794,8121065517),(802,623988277361513036796581281932),(808,3481897),(810,1787965337157812228),(811,4612100396326377136148),(812,15053034108739421585474),(813,1823994134176776196),(814,3318039),(815,1878069769794920477),(816,137454121795771),(817,15385147558008749203476),(820,3547445),(821,121509860581523),(822,1135034664614461636),(826,217710416355372),(827,3481873),(828,3547409),(829,118761551708317),(830,66524010586141),(831,120411020517526),(833,3514653),(834,3416349),(835,180324470693905),(836,16711581748),(838,3383583),(839,140200551743650),(840,202317387915312),(841,3219749),(842,3252517),(843,117110136520868),(844,12617949353),(845,9335034403677772824780),(846,124829560837006696595120190),(848,9298203972522206658692),(849,208915598770235),(850,140204712976591),(851,1035947775090065607),(852,3449129),(853,1148555905367113890),(854,3547433),(855,14499618272979467206722),(856,115465624213971494951698470),(857,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(860,14942340130748496445506),(861,99517144924293),(862,9445872495206566863053),(863,1153042465383112864),(864,101165136601139),(865,1612349146650951731),(867,15790975927630359339028),(868,2150190453584585897409895756611588),(869,1035946675980648595),(870,1477228511097069575),(876,3547457),(877,11807069267783719944254),(878,1040450275608535175),(879,9445881522747390787746),(880,9445881522748531531966),(881,7969952807729098891412),(883,3481929),(885,3023157),(886,9408668239440653861014),(887,756685010740740136),(888,14610298737421724516418),(889,116558367064148),(891,1143994578694602878),(892,963850593599782998),(894,9445705861470195286161),(895,1153061709319626942),(896,54500497985452321573822414011513323526),(897,9408668237791386419350),(899,224857241894961),(901,4686035996356855169072),(903,77077581330115491655917730),(905,65894427121819315724517428),(906,1148554259388268664),(907,1153060607526371543),(908,9445881522748464136354),(910,810728206269186100),(911,8191345279406278156433),(912,940899719710343969995888762940),(913,8120664112),(914,138548934582325),(915,51177427936563469212387987540404125700),(916,7748727289405614060789395989651518),(917,77077507502626044578029774),(918,3481959),(919,76473265944715673285705885),(920,37480722203628425615786028),(921,6789217068522593222717),(923,51177427936563469212387987541813526534),(926,2039977),(927,3481969),(928,1117012568181407864),(931,1697925782552551465),(932,108312768209028),(933,11843372695856515293204),(936,115461677011617815458734142),(937,1139529467276443796),(941,562996686222655517),(942,136349576364152),(943,1044962118485704866),(944,118207835963539),(945,14228693133),(946,990910679572709509),(947,1153061709319733421),(948,103366442524836),(951,9408911456361728376998),(952,16711843924),(956,1445725307562344510),(959,66498890031610684440100996),(972,8560307184677793996933),(973,9408965495159814340742),(976,1044962122311327879),(977,9408965508355497230498),(981,2040039),(982,990910679572783237),(986,8389361709),(990,140204713033950),(991,8120680508),(993,8523817020),(994,140754200232117),(995,968375086095581316),(996,8043721780620946448424),(998,1612349146651181143),(999,1144031961217155113),(1000,66524480348177),(1001,14094456478986815594536),(1002,138001461330070),(1004,69826371051568),(1007,1139528367697362984),(1011,66524010643485),(1016,202317387923473),(1026,208915598762037),(1031,959359089606967336),(1033,69827108970525),(1035,1035926876180766772),(1036,6789194545579406041221),(1038,210023767433310),(1041,1116972980930379896),(1042,7342632901535245418628),(1044,1720563082667417622),(1045,8120680465),(1060,860291444757594268),(1065,1148557008100360354),(1067,2535563671855448907461402672087084),(1068,4612240021110173220910),(1069,1441220604396478512),(1073,1540287703718486098),(1074,104465954152598),(1076,1720444885033271358),(1078,6383316631413488566420),(1080,1720444882952806462),(1081,9408812373322977894598),(1082,3383639),(1083,3416445),(1084,4686036001304657494057),(1085,1720444884832018494),(1088,66498963579883003948712076),(1089,1540282755446104086),(1091,1387141674538803220),(1092,1441321209106374676),(1093,3383679),(1094,93095995991450509312958484),(1098,187470893776944),(1100,101712879058984),(1101,2150158270771006118239079124811820),(1105,3416405),(1106,162730472669201),(1107,139102651064468),(1108,119861063303365),(1109,2089209),(1110,1040435979876483207),(1113,119687567112829833253822501),(1114,140204712886460),(1117,572025879065509936),(1121,262470492037476332793191841836),(1122,828760199313670279),(1123,1148540514821849285),(1124,17181909205),(1126,21476401200),(1127,65894242622850078675615876),(1128,12415565864),(1129,101715294879772),(1131,3416373),(1136,3137857),(1137,69827377684528),(1138,129756533653668),(1139,3514709),(1140,3449209),(1142,2629753),(1144,1315075283132653589),(1146,14899929286),(1148,3383655),(1149,116010826121366),(1150,1017926228882333860),(1152,140204712829116),(1155,1391681012522254396),(1158,972894631594459269),(1159,127558517137613),(1160,3121473),(1161,572025878327312444),(1164,1445724208050700348),(1167,21475328041),(1168,1333156202632519718),(1169,13577848597621748121680),(1171,3449161),(1172,1153061709319880926),(1173,231452566929416),(1175,69827109380183),(1177,8523669591),(1179,1139538264241840292),(1185,1711437685778513980),(1187,279256165802983444),(1189,1153061709319880894),(1190,563017030878797872),(1191,208915598884909),(1192,3514697),(1193,114860497212360430753120276),(1194,68727597416477),(1196,1153061709319749822),(1197,954862087519248519),(1198,15385147558010427047996),(1200,1148536666665402518),(1203,136901949825174),(1205,1720444882952634419),(1206,21475876924),(1208,62870636653085369849487502),(1211,137454121820307),(1212,16712007896),(1214,7674566190327676371077),(1217,7969714098256210960519),(1219,936835043887792261),(1221,175926021685265),(1222,175925887311889),(1223,76169374120719644240347284),(1225,1540287703248683030),(1227,8117540288163107889312),(1233,4612235505416387600413),(1234,12544348967910376710164),(1235,140754200223928),(1236,38388006841633956014825492),(1239,140754200207544),(1240,17047216301),(1241,127558852591782),(1244,120411020517574),(1245,118761685827731),(1249,33249260460539738727956502),(1253,1612345297018077222),(1256,9482775003198496850098),(1258,972895729361354888),(1260,12544200348022960955463),(1262,9445719372819370082461),(1265,576949881743031782161312530582),(1266,972878685320429701),(1271,572025880273715260),(1272,3088727),(1273,544992186069606422),(1274,8707854109071897624645),(1281,1035944471051493460),(1282,1044962122310688903),(1286,180324470497288),(1287,631419243840446821342454792354),(1288,1148536666665304214),(1291,1040432680938946695),(1292,1143993478645424169),(1297,572017632124321840),(1298,3375225),(1299,12148064406),(1300,1657394489109307440),(1302,572025877991956509),(1306,175930383761456),(1309,1139548160517439645),(1311,12544348966810663952413),(1312,572025877991751728),(1313,210015244755031),(1314,8523817008),(1315,8120664105),(1316,138004548583588),(1318,98966516506685),(1319,63777626147688221615734916),(1321,202315508604967),(1322,92369111253032),(1323,98966181019700),(1324,66527701630993),(1327,15384967400829514850324),(1329,1130522268155822230),(1332,139102651064516),(1333,124804368728071),(1340,138551150149807),(1342,990910679573217301),(1343,208915598639163),(1344,1720444884831576111),(1348,1612345298024325127),(1350,210015244501051),(1351,21476384830),(1352,21475860539),(1354,1387137825308483604),(1356,1148548761762906235),(1358,1720444884026376251),(1363,981902380337037398),(1365,1148548762098712766),(1366,1531274456948449348),(1367,2576128491667288936085707345477676),(1369,886432171481282684980134993958),(1371,1121517267924459668),(1376,69521167678161807784345734),(1377,9445881521098660233422),(1381,66498484090639526938181777),(1384,1116979029250982008),(1387,1711436586065690677),(1390,515044718053547161499015979150),(1391,1612345298024448007),(1392,572025879065493552),(1393,140204444418232),(1394,1540353673946349638),(1398,8486475169637499846793),(1399,17114800312),(1400,175926021685289),(1402,122060287959250),(1403,1153060609606516909),(1405,972895730301075622),(1409,7969961814928219242631),(1410,972878685320413319),(1412,756691059061342248),(1413,972895731307823254),(1419,572025880273862718),(1420,990910679573217413),(1421,124808395808902),(1422,69827377963095),(1426,1153061708312993982),(1427,15973802153),(1428,1387155418031472669),(1429,950360688592978068),(1432,972895731106570390),(1433,1319590975911280644),(1435,1139547609218302100),(1436,175926021529617),(1438,68727597342761),(1442,999917878962151559),(1446,1153043565163249821),(1448,1139529467276443805),(1449,139102651064477),(1450,19948899517284195091136516),(1455,118761685901447),(1456,32038674249289998237229062),(1458,2072825),(1459,140204713017564),(1461,139104932782264),(1464,24696963089),(1465,17114521798),(1468,2695489),(1469,202317522141225),(1470,140204713017557),(1472,136903694680233),(1474,999919528296767638),(1475,8120664081),(1479,175926021627933),(1484,972895729361166471),(1487,262470492037476332790507159556),(1490,122060287959187),(1491,562997787881807901),(1494,12148138134),(1495,8191327264454791561351),(1497,6247145584145743035067464222392326),(1501,103915929854108),(1508,1071983720074371111),(1511,1711437685778645052),(1513,9150648036531002441896),(1514,972878685320405128),(1516,1720444885033345086),(1520,7969952807728964501637),(1526,117661570228375),(1532,210015244632123),(1534,8191327264456402321558),(1536,1157563659344142551),(1537,8523817001),(1538,97318457409577),(1539,1711436585126027349),(1542,68727597342768),(1543,1720444885033345118),(1544,175926021685293),(1552,180326282944580),(1553,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608539 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2167c35f08a5 0x138447a42dd823e 0x6040d142e786f2 0x1d6435681df0f0a) (w 0x1d5439f875712a2 0x1a2440385630ba2 0x1a244038563023a 0x5f41fc41a39016)) (q (w 0x184189864d0f3e 0x1ff42ea874d1116 0x201c405853908ea 0xc4e0d188090d12) (w 0xc563448b1d100d 0x68e0d188091016 0x1ffa1afc1cb0e39 0x1e7a0d1c3130346))) (q (q (w 0xdc3c2820701a6 0xde080813f00fe 0x1c7404088190285 0x47457d824306fe) (w 0x1f8c0e180c711a2 0x8e2063c1350346 0x68c3f181c311a2 0x8e413a8a568473)) (q (w 0x1f8c34480c7015e 0x6843af40c78346 0x1eec2aa870f0aaa 0x1f5432141a3818e) (w 0x68c0e788d08473 0x106c57286428347 0x23f40fd42438b82 0x106c12b42759152)))) (q (q (q (w 0xd0c507866105aa 0x6540d581db0362 0x19820edc51d0a5e 0x115a12bc2110d56) (w 0x1b342128701099e 0x19b438e8355018a 0xe0c1d383e30ad6 0x152c2a683670396)) (q (w 0x14743f187f91006 0x1d3443a81a3015e 0x158c2e7875712a2 0xb5634488070ffe) (w 0x1f54097890d14ad 0x2a41ff879b0ede 0xb542a2851d0116 0x1d3443a83670486))) (q (q (w 0x201c3dd80af0b9e 0x4be06387ff0d12 0x243ea84df0c85 0xe0c00a800d0232) (w 0x31c16a8545025e 0x9d41338920825f 0x10ac4bb82570bf6 0x1d6435687e30e3a)) (q (w 0x31c0d180af0b9e 0x6c434488070f76 0x4bc2a881cb038e 0x6ac13a42438a3a) (w 0x9d63dd85fb0d56 0x4040fd81350a15 0xb5634480af0486 0xb54214848f08a1))))) (q (q (q (q (w 0x4041b182750c86 0x1a2405780c70486 0x14740978551038e 0x6ac24e81928487) (w 0x17042f286ab08a2 0x1eec1b184e50c86 0x201c2e7874f10ee 0x2ccc0ce41938d12)) (q (w 0x7640ee807500e2 0x10ac12b821304ce 0x2a40c9871d018a 0x6c40e381cb0486) (w 0x1d64356812f0aa2 0x31c3fc87bb0b9e 0x14742b188090fc6 0x1a240d18807015e))) (q (q (w 0x17ec1a581fa825f 0x72c2a1871d12ee 0x64e06385950a3a 0xc7438981530935) (w 0x1e1403d8135069e 0x1f544bb8b710e3a 0x1eec12b82030326 0x165c2c080af0a3a)) (q (w 0x173c3aa873f0b2a 0x1a2440380c7025e 0xd7c160419394ae 0x295c0c985c90856) (w 0x1e620c9c689015e 0xd8c29283db026a 0x1141c681da833b 0xae4086812b08b6)))) (q (q (q (w 0xac0ce85430582 0x172420d842903f6 0x14743f188030f76 0x21d43ac86ad0b02) (w 0x173c3aa873f0e9a 0x2bc1b181010ffe 0xe0c34481a3100e 0x4bc2ca8193001a)) (q (w 0x4d4227400d818e 0x64c0808363001a 0xe7a006c689015e 0x17042e486430a92) (w 0x4d42718b7312c2 0x3600680c7023a 0xae34481e1100d 0x68c006831f0fc6))) (q (q (w 0x23440ef8784801b 0x3407c89e50316 0x5f423a811d0d12 0x143c2d28784818f) (w 0x16c46884c103be 0x1724063871d104a 0x2dcc0be8af50cfe 0x1eec08e8475077e)) (q (w 0x254439f84e30d12 0x1d643ab87550d5a 0x1e7c21a80af0ba2 0x16e344880700c2) (w 0x8340e484010861 0x10d40578809001a 0x1d3444587590db2 0x1a24403805b0b9e)))))) (q (q (q (q (q (w 0x222c0fb887a80b7 0x2bc40085d50e9a 0xca43448435100e 0x16e006805b1016) (w 0x1ffa030c0f90541 0x14e42b18809062a 0x16c34488070ffa 0x31e23d83b8815f)) (q (w 0x6041a080b30f09 0x1034256850f0602 0xd541c78c210726 0x1fe4401847b018e) (w 0x12743ac86d90996 0xb42b188090906 0x1ff429c87ff06de 0x175c3ab895100b6))) (q (q (w 0x344008689100e 0x2ce25d8852805b 0x96c2d8836b10b1 0x31e1a086090c1a) (w 0xd9c40b84610ffd 0x31c180845e8257 0x20243a688f90ff2 0x1d6436c87bb0166)) (q (w 0x20042eb874f10ee 0x132c0168689100e 0x16c3fe80af1016 0xc7c09c40c7801a) (w 0x1e7c52689550c12 0xb409580c7097a 0x1d3c3a6887711f2 0x202400688010bae)))) (q (q (q (w 0x2bc40584cb0166 0x201c3dd805b0ffa 0x6c411c402d8d12 0x2ce29a853b0b02) (w 0x202c26f84e50e25 0x16c3fe847b015e 0xac5488b60818f 0x14ec0598587063e)) (q (w 0x434544894f0f9a 0x218c4f985b30b6e 0x2bc405880306de 0x1d6436c87ff005a) (w 0x23e443a874f10ee 0x20042e980c70e9a 0x14e42b18809001a 0x1a24403805b0ffa))) (q (q (w 0x40404081428057 0x1eec3f188d1149e 0x16c3fe802b0856 0xdc221822a805b) (w 0x1e140c085a50a1e 0x11ec214855b03be 0x25443ac86ad0db2 0x17443aa873f0eae)) (q (w 0x73c21385631012 0x4340168689100e 0x21d422b845b0996 0x1ffc20d85d10e9a) (w 0x1ff423d802b084e 0x1a24403800d00b6 0x109c3ff800d102e 0x3602d87fd0056))))) (q (q (q (q (w 0xae2e789f11325 0x149429581a70ab5 0xde2b8825e805b 0x146a02dc4bd0e3d) (w 0x139455340af8762 0x17ec31f40b389be 0x4ae2cf800c818f 0x92097c4670049)) (q (w 0x109c3a9822f01ea 0x62e25c82ce826b 0x20da0c9c2810d2d 0x2ba0cec8430596) (w 0x3dc01241a389ce 0x139c5c240f7820e 0xc1c2548906820f 0x48609082dc8357))) (q (q (w 0x20e20e4c233179d 0x78642281db800e 0x7de3d380070f49 0x7ee41d8007105d) (w 0xa6a115c279142d 0x86e1828bcf0436 0x59a119c4b11075 0x59e4368527045a)) (q (w 0x1c5a11cc37312b9 0x4a121c64b08e6 0x16d456b425f86c2 0x31e26f80c684eb) (w 0x1872150c4170a2d 0x9d414a42cf8986 0x946128850e84eb 0x4ba16ac41704a9)))) (q (q (q (w 0x1fc012412f8242 0x5040a38b05022a 0x9de13b88c285bb 0x4fc030807b06a1) (w 0xb44595844c860b 0x137445442d188fa 0x109c237844a8627 0xd0e08d8024862b)) (q (w 0xb5e23f82d70779 0x1a6a1a5c5951649 0x4c00c801d07da 0xe821a7c4bf0976) (w 0x137c16a43438686 0x60428885170d7e 0xd0c08b83a085ab 0xd4621484b68687))) (q (q (w 0x233a1afc4c91101 0x164c3fa40138026 0x2ec111809c86c3 0x641e0409d8182) (w 0x130433584b50447 0x7600e82228707 0x72111c17f0541 0x5fc11189dd0dfa)) (q (w 0xe3620b871e8543 0xe6e2ca84e91251 0x251a009c0190025 0x137c00e43b985de) (w 0xef611185110d7e 0x192431f84a50c81 0x28d21e0c4e308e6 0x12f41fb43d184d6))))))) (q (q (q (q (q (q (w 0x25b44708bd887a7 0x17743fb43d58652 0x14c4d282ca87b3 0x192449987f687b7) (w 0x6263d587ed0312 0x7aa1f4c4c10445 0x137c05743ed8172 0x1c3f543f78f56)) (q (w 0x1c0a443f98fd2 0xffe1a887c88293 0x32200ca55027d 0x18041b082fb0212) (w 0x160c3d587ec8213 0x2b0220dc7f70c9a 0x2bd45fe846900d6 0x3ec006406b823a))) (q (q (w 0x109617d865681f7 0x1caa219c9670019 0x32221c3b109ce 0x17fc16842838506) (w 0x342e6889908fa 0x222444d829485a3 0x114619d8341046e 0x132c22bc2cd00d5)) (q (w 0x1eac3f68583029a 0x11ec080818a829b 0x162c54085ac8317 0x1b64310833e88b7) (w 0x117e3aa873f0eb2 0xd0456b821505fd 0x254a10ac2f70c6a 0x3217fc7050eda)))) (q (q (q (w 0x219400642a5854a 0xa8e151800c88c3 0x32163c2c70019 0xaa400641038206) (w 0x42e144810a8553 0x32079c0f30019 0xb1400640ff81fe 0xa06140800c858b)) (q (w 0x3218cc2890631 0x6a400641a5834a 0x6b60d6800c8353 0x320d7c289035d) (w 0x263c00644658ed2 0xc36186800c88cf 0x32234c6ed0019 0xa2453c446b8efe))) (q (q (w 0x1246144895a88fb 0x32252cbad0019 0xa245dd41e983d2 0x12c6513800c895b) (w 0x3225bc6990019 0xa24424425984b2 0xc461448310898b 0x32264c7330019)) (q (w 0x148c00644cf8f8a 0x13a6144864489cf 0x32277c2890aad 0xa2404d4235846a) (w 0x4c6098800c8137 0x32144c28906f9 0x1aec0064035806a 0xed61da800c86fb))))) (q (q (q (q (w 0x320c9c1930019 0xcdc00643b38766 0xcde23a8442801b 0xa6a27cc4911609) (w 0x19a43a780eb005e 0x17340ef402f8eb2 0x1d5c4a887590d5a 0x77e2e787550e7e)) (q (w 0x14560ee8bc90729 0x146e0ab8495015d 0xaf403381e50399 0x1d2c48f4067828a) (w 0xaa60ca82a883cb 0x1c2a249c49302a9 0x7aa290c32904d6 0x20d40f5c46d084e))) (q (q (w 0xe9c304849d0952 0x1dcc43b85e70756 0x7e4472452390d2 0x1b8a022c045089e) (w 0xb1423041f988f6 0x14960808764889f 0x9d646b887704e9 0x22a2165c0530595)) (q (w 0x11b45348b310cfe 0x9342a84537884e 0x14e608e800c849b 0x136a11dc4e30475) (w 0x11aa26dc6af0e36 0xb0a235c1031306 0x210a161c8d71146 0xbe417d87a7059e)))) (q (q (q (w 0x65439042cf85da 0x2bbc2ec8844832b 0x20ec5b28843059a 0x210439e87eb0f56) (w 0xecc14688c48a77 0x8d229ec28101fe 0xdf629e837d051a 0x1f3a151c2810545)) (q (w 0xa3423281a908d2 0xa8c07f84b70fd6 0x6a6176853b0f96 0x6a41be8a470fd5) (w 0xbec4f741a98a76 0xa8e3f587f70292 0x6642dc829d0e4d 0xa7614d8295032e))) (q (q (w 0xdf621584290025 0x7921cec0690739 0x9c14d446585f6 0x9e34288d702be) (w 0x11320afc4270cf5 0x1fb436e880f0172 0x1d3447c888b0566 0x2c2c3fb83670ba2)) (q (w 0x47426584e309c2 0x11a62368427036e 0x40403d80ad0139 0x1edc054818101fa) (w 0xb1204ec415074e 0x11a43f58149181a 0x1054060814704a6 0x2b72054c181013a)))))) (q (q (q (q (q (w 0xd040aa82530406 0x234414382f901b6 0x1d6436c83b1074e 0x29540a0879d0ba2) (w 0x1ec03f83af0856 0x27420a87b70152 0xbac3d140a98302 0x23440aa82a30406)) (q (w 0x10ac143814101b6 0xec43db83af14aa 0xa8c54c86088183 0x51c15888d105f2) (w 0x1274060807f027e 0x101c20480ad0a1e 0x1d3c43b879d0152 0x11a43f581490ba2))) (q (q (w 0x2760c0809d082a 0x27402d84e50fa5 0x5242e8874d1116 0x16e20a84690fd6) (w 0x1b6404ec2010f39 0x1fac0a485d10eb2 0x2a602d878308d2 0x283403787ad0801)) (q (w 0x3f4103817d06aa 0x16c3c180a9097a 0x16e2e8875712a2 0xe5c1b48023173d) (w 0xdf42258355071e 0x128c13e8783082e 0xa6c14a82010956 0x40c3ce80470cc6)))) (q (q (q (w 0x37408480fd101e 0x103405c87e50fde 0xf341be844c8047 0x16c05c802308a6) (w 0x1d3c3ac86690db2 0x5242e8875712a2 0x1932011c4690fd6 0x5f428b850f118e)) (q (w 0x2e402485cd040e 0x8c23487eb00b6 0x2ecc0b888828153 0xc00080e5004e) (w 0x8dc13186b3068e 0x2a444aa872308d6 0x137c00e818b14aa 0x145c287864d0996))) (q (q (w 0x1f943db87ef0302 0x19a402d80b90b9a 0x8c3a688750e9e 0x8043c1804906c2) (w 0x1d6436c80a90f3a 0x11a43f581490ba2 0x203c59b400188f6 0xe00087f3084e)) (q (w 0x109c12180ed07d9 0xc00087f308de 0x82c15883c08007 0x11bc3fb83d915c6) (w 0x1fb2011c0010fe6 0x8c3fa87ab07aa 0x1edc06784bd06c2 0xe00180010fe6))))) (q (q (q (q (w 0xc27084dd07d9 0x43f9846f084e 0x8e08182d08007 0x1482013cb790729) (w 0x1fd432487f709ae 0x1e7417c8b651192 0x604011817d0f06 0x43f980030fd6)) (q (w 0xd8420b83fe8047 0x1f6419d84850212 0x1dec36c832908f2 0x1fd400187eb1486) (w 0x106c3fb80010fe6 0x143c288864b0c92 0x43f984790046 0x11e41668ae28047))) (q (q (w 0xf3c3fb80010fe6 0x12f400187eb06c2 0x8e01184bb0fea 0x16e00088c90fe5) (w 0x16c324862b0fed 0xc3f580230996 0x43f987ab0fda 0x5145cc8b088003)) (q (w 0xe08e82cd05ba 0x226407d8b050261 0xd8417d847f02fa 0x1fcc30083d505da) (w 0x303c3ba88e90b9e 0x15602a8b608047 0xeb43f98b650fe9 0x8c42d540238046)))) (q (q (q (w 0x138c36f405b84c6 0x1edc3ef80a98c8e 0x4a412a40b98002 0x68c286831b1586) (w 0x2d32060c4e308e6 0x1e0a076c4e308ea 0x3b404e847505aa 0x1fcc2e887590db2)) (q (w 0x2e43fa852f0182 0x110c24c8254813b 0xa9c076c4750302 0x8043c184750302) (w 0x42627187f50f3a 0x17141ee818308c5 0x5f4287855b121e 0x1592098c4e308ea))) (q (q (w 0x4220a3c8c310ae 0x17443ac86d90262 0x2e404e86490fe6 0x4c629780230fee) (w 0x1714440803d0059 0x2d144398b090dde 0x15b419b84190d4e 0x143c242840d0b5e)) (q (w 0x11d41df817d01da 0x1b6439f81090262 0x1fcc2e887590eaa 0x2e4297809d0c92) (w 0x8e01187f709c6 0x1fa400381890fe5 0xf63f5802d8002 0xc9c17e40238046)))))))) (q (q (q (q (q (q (q (w 0x88c600838c813b 0x89c33f879d04aa 0x43f4812b023a 0x11d424c86010f56) (w 0x1eac3f983f90302 0x3b600080230fda 0x121409582fb0681 0x173c3ac86d901da)) (q (w 0x8c3f687ab0fe6 0x17942c4818681db 0x4c6445861b0c46 0x4c446182ed1821) (w 0x18a44b588710b12 0x189c2f6888b013a 0xeec2bb83291116 0x1fdc33f8255151a))) (q (q (w 0x1fbc05c847505ce 0x1d6436c874f0fca 0x1fd42e7874d1116 0x1fcc1fc811d01da) (w 0x401187ed0f56 0x3b623a8af48047 0x1fa432f80b90fe9 0x25c00941318002)) (q (w 0x3b41738343020e 0x1e7408e8475077e 0x1edc3fb812b0262 0x175c3a780230996) (w 0x117a009c7ab0fe6 0x175c3c184850826 0x60412883428263 0x1edc098811d08ea)))) (q (q (q (w 0x1fcc00980230996 0x11dc22b40138f56 0x1b6410e896c8263 0x6a0a4c5cf0eb2) (w 0xe5c1c780210842 0xd5c20884410872 0x1acc35b833d0cb2 0x1f943f7838b0292)) (q (w 0x1d5c4a8874f1146 0x6e00087e90b9e 0x16a420884491185 0x160c3f287ef0036) (w 0x13442e787550e7e 0x4c3f687f30046 0xe1200dc02309b2 0x8623989b902e6))) (q (q (w 0x192c12187c90a19 0xe2c46187f50776 0x16a43c1821909a2 0x1f943f78b710b5a) (w 0x18620a4c4730996 0x1fd42f2864b151e 0x1b642c18bd90c4a 0xca439c888b0e8a)) (q (w 0xd841ea87f482e3 0x143c286817f0c96 0x2dc40a48783081a 0x6c23984d902e2) (w 0x1fb42c180230996 0xd8419d401b8026 0x143c286817f0c96 0x105401082548293))))) (q (q (q (q (w 0x2dc43c18149082e 0x1cfc2e787f308e6 0x1dd43bb86d911d2 0x1fb42c18a9d0ef6) (w 0x35a0a4c4cb0656 0x23e42c1845b14a6 0x1d5439f874d1116 0xe2445d873081af)) (q (w 0x1fb43f2817104b6 0xe220b9c1f50026 0x2c5c3aa87310e7e 0x10440b987f30b9e) (w 0x7d43f685830fca 0x6c19684d909a2 0x5ce01180130292 0x1fcc0b8825b0b59))) (q (q (w 0x6c0b980d70b9e 0x1fb401185830292 0x4a4353401b8026 0x4a62e084630a1a) (w 0x1fd4302856d17a5 0x173400d87f70172 0x4c2e7874f10ee 0xf9c2ad89228293)) (q (w 0x14643aa873f0b9a 0xfc43a688f90a6a 0x2544610835507d6 0x1fb401185cf0eae) (w 0x192406041718026 0x30600d87f70026 0x32414883bf14d5 0x14b428c81ad0b7a)))) (q (q (q (w 0xd541ac856d0292 0x12245568c0706e6 0x136c20f84830916 0x156c084819102b2) (w 0x1d3c36c88a310ee 0x1fcc2e781710eb2 0x1fdc05c87f50182 0x1fbc22a80130036)) (q (w 0x8c00087e90fca 0x1eac0984013807a 0x1fac51682ca8037 0x1e7400087e90036) (w 0x8e5d382ca8037 0xb412a823b0fd5 0x1fdc32482d7015e 0x6e3d5847f0036))) (q (q (w 0x863d583b10041 0x1fac1658ba7099d 0xf63ce80010fd2 0xca43fa83611225) (w 0x138c27087f7069e 0x123c27584ed007a 0x178201ec013093a 0xf400d85010a0e)) (q (w 0xc040c7401b8026 0x1fa400d87f30f3a 0xf6009849d0002 0x89c01e80dd0a71) (w 0x1fcc00387eb0f3a 0xf600087e90036 0x1c3f58205088d 0x1fda057c0010fd2)))))) (q (q (q (q (q (w 0xf43fa80af0f86 0x1faa057c01b0fe6 0x43f4800711ea 0xde4162806a8173) (w 0x2bc17c84750172 0x12fc259825509c2 0x1c3f5803d0fea 0x1fa43ce801b0fe6)) (q (w 0x14e200dc0130002 0x4c24e89ef05f6 0x1214209814c807b 0xf43f980030f06) (w 0x138423a8b451612 0x12d412a84c30fea 0x6c0be80130982 0xd540d6852c8007))) (q (q (w 0xe2c0a38aad05f6 0x29642c3856d0ae2 0x1fbc3c1848516e2 0x29fc3aa873f0fca) (w 0x21dc0c88013093a 0x1fa42e7874f1146 0x47403040018002 0x1fd43f6855b0002)) (q (w 0xefc37783e30986 0x19243f984e1168a 0x130425a82550476 0x1fdc0be84750026) (w 0x6c01687eb0006 0xe124840a8003 0xb43f582e70001 0x6c26084b504aa)))) (q (q (q (w 0x6ac59440018026 0x239c21f85bb0b66 0x12cc1a740138d8e 0xb626e87408037) (w 0x10c22987490019 0x212a006c1930206 0xb24155403d87ea 0x99c13580010f26)) (q (w 0x1ae2c18b708087 0x17d418584ad0c31 0x1c6434786e0815f 0x163c26983ee8173) (w 0x3064458875024a 0x160c47c888b0d61 0x42659380008193 0xbb4092c4b70001))) (q (q (w 0x29fc21b88868263 0x21dc3ac866905e6 0x17a41db41478e9e 0xddc36182928293) (w 0x1a5407580170336 0x403b826481d7 0x2b7a0a6c1b10386 0x9f40cc829d0d92)) (q (w 0xa5414d85b904f6 0x20e4029884482e3 0x153426a854e82e7 0x217c315884a8307) (w 0xbec10b41879082 0x6940004189883a 0x63e54a81708317 0x4a0cdc4130fe1))))) (q (q (q (q (w 0xb140d4401381d2 0x3cc14182a48347 0x6ae08e84a4834b 0x6b608b811b1045) (w 0x20facb810001 0x2794012407d80fa 0x1eac08b86ca8403 0x3740b8411788ee)) (q (w 0x7e607e81f8842f 0x210cc5590001 0x81c37941f183e2 0x45408c801f0e92) (w 0x876524861a803f 0x2ca111c3ab06bd 0x19241fb40b389c6 0x1860bd80608463))) (q (q (w 0xb2a11bc4c10719 0x1eac561423b9346 0x92616283b48487 0xd0a09ac47b0269) (w 0xbec26442518022 0x9560bf83bc84a7 0x102131c2fb04e9 0x179c178400f801e)) (q (w 0x9960bd83048083 0x4a060c3750181 0xb4c0004013860e 0x9be137800084eb) (w 0x2141c5550001 0x20c000426d84da 0x20604080008107 0x2148c2c90001)))) (q (q (q (w 0x70c00041bd837a 0x6860d080008387 0x20d3c1a70001 0x7b400041c18382) (w 0x60f9800083db 0x6ba0e6c1cf0399 0x73c2ad41af839e 0x2160e7808483e7)) (q (w 0x11dc0e7c2750bc5 0xa0416284e6853b 0xa4404087c68547 0xa9e0e08024854b) (w 0x66a016c4e10059 0x70415c42ab8ada 0x30c02c80be8593 0x2fe01d81ae80b3))) (q (q (w 0xb4629583e10452 0x514169c1190049 0x272c01542d597aa 0xc7c2e3872885af) (w 0x116408682bf057a 0x289444588750386 0x772175c29109ae 0xbdc0ea865b00ea)) (q (w 0x2bc408781110a62 0xca4414809d04ce 0x135c546881d09ae 0x1d6435686d90c3e) (w 0x173c3a6888b10ea 0x213203ac00505d6 0x1d422a8233163a 0x23c414a40759266))))))) (q (q (q (q (q (q (w 0x7f417a827b0746 0x3c4012409d8d26 0x7f617b8c1083ab 0x752175c0830289) (w 0x4740a281411732 0x1542178c9e503ab 0x86414e42f38c72 0x22941aa8194853b)) (q (w 0x1dc49386a90722 0x113414480e0832b 0xbde06f80ee81c3 0x119c1e281cd0571) (w 0xb1414082a306f6 0x8640e741038206 0x132c0d88ab2839f 0x23e444581d1095e))) (q (q (w 0x2f8416a41d18b06 0xa8e3758b7a8433 0xa9217ec69d0d9d 0x91c0e642a58386) (w 0xa1c08f85050576 0x91e08a82d2823f 0xafc15e80bd0001 0xafc0de82108003)) (q (w 0x2f6381868f050a 0xa161ed83011129 0x160c47c82610a05 0x64e0c5819284c3) (w 0x1efa169c2f5110d 0x21d4015886302ea 0x26ca015c5d30e9a 0x247a0bac1c30506)))) (q (q (q (w 0x1b64162828104a6 0x7c2129c5d50eb2 0x92429c40018002 0x92600d86de83e3) (w 0xbd627180110736 0x31e1a580c70039 0x1efa182c2131765 0x92183c2950d82)) (q (w 0x8d2185c07d0102 0xa9a079c11501e6 0x3cc11a84b101fe 0x1a5414b40f391a2) (w 0x230c359836b01d6 0x47407940eb888a 0x3fe38383a481e7 0x101214bc1b105ad))) (q (q (w 0x11d4218820d023a 0xc7c39287be854f 0x17240a282bb02fa 0x138c0768291023a) (w 0xa9c1df830b08ea 0x2c2fc80b285af 0x1c8a005c5f50c8e 0xf0c250836b01fe)) (q (w 0x157c16185b904f6 0x1d3c17c80e91652 0x1d3447c87590cd2 0x2c0fb40ff8b9e) (w 0x6e416b819d01fe 0x2e00280070022 0x2e00582d703f5 0x11420fbc29113a9))))) (q (q (q (q (w 0x50c0f180dd07c6 0x2dcc08e80ed11f6 0x52400288d30322 0xc2c23a84e305f6) (w 0x5f40fb42c3877e 0x19a436c82270586 0x1d3c43b88a30eb2 0xefc18584750bae)) (q (w 0xe3c0268078844f 0x1a8c0a385a7072e 0x9ac04e80eb0cde 0x14606821504b6) (w 0x1d6433486d9005e 0x1d5c4a8874d11f2 0x228c0c882fb0292 0x7ec2eb874f10ee))) (q (q (w 0x1d3c43b8805044e 0x144a005c00b0bae 0x10c410684c307f6 0x1b6a026c4e30c8e) (w 0x111c05c831f0af2 0x4432385f50862 0x27646881a880f3 0x72075c00b01e5)) (q (w 0x2720a3c417082a 0x2e00580eb000e 0x172404ec2050575 0x138c148811d01da) (w 0x5fc415878a81d7 0x1e94223804d063e 0x3ac17d82f9106e 0xc12075c00b01e6)))) (q (q (q (w 0x44401580bd0b76 0xa4422e810d021e 0xdbc40686470bea 0xdac1c540f3905a) (w 0x16cc2db842315ae 0x1d3c43b802b0642 0x1d3447c836f02ca 0x168c3e6410f8b9e)) (q (w 0x16cc2db885b15ae 0x1d6436c802b021e 0x1d3447c874f10ee 0x3cc41b802b8b9e) (w 0x20bc416880d0022 0x173c3a687590cd2 0x20dc29487a481e7 0x3cc17682fb05f2))) (q (q (w 0xae4086829681e7 0xa043df831f08c2 0x1d3447c836f11a2 0x20b4079882f0ba2) (w 0x3cc098800b01d6 0x131a005c00b01d6 0x7c45b940eb81ba 0x9dc2d740f38022)) (q (w 0x2087cc070d22 0x70c08e8291054a 0x4c6141851d0f42 0x2a0bfc64705e9) (w 0xa445fe41a98262 0x20f8c475023a 0x60c50280690522 0x70c28e82831366)))))) (q (q (q (q (q (w 0x6a60d4800b040b 0x85627186470491 0x2113c4e303e1 0x26cc0c1805f00d2) (w 0x60e1851d0506 0x7fc19883450f45 0x190c02882b480d3 0x170c03482bf0576)) (q (w 0x18411b86a080a3 0x3fc3d881df0f2a 0x11d400285cd03e6 0x138c076811d0b8a) (w 0x6a415380070372 0xb0412581cc80d3 0xccc07fc39d0c86 0x3b408e85c10b92))) (q (q (w 0x1d6436c84e316e6 0x1a60d485d500d2 0xe2c222840f16f5 0xc84192810f0ade) (w 0x1d6436c80788307 0x83c42640798bae 0x175c3ac86d900f2 0xb3a034c0690352)) (q (w 0xc7c2d58af10ada 0x99c3de89590b02 0x15b45b340798c8e 0x99c4a585810b56) (w 0x1e4272801b0c8e 0x15f4167420f8352 0x83c18f868f15e2 0x4432380790166)))) (q (q (q (w 0x20440c1420f8352 0x5240038267107a 0x1d1c16d81a903f6 0x1c107819d05f6) (w 0x21dc45187590db2 0x174c3aa873f0e9e 0x88a034c1a900d2 0x9e4143829501ba)) (q (w 0x5ee0bd8aca8307 0xe52107c0170e4d 0x8de207807106da 0x7404b8725123d) (w 0x11d4173811d020e 0x11d412881a911da 0x41e271806902fe 0x43c10782370715))) (q (q (w 0x52419283210cea 0x83e2bb8b66821f 0x1b6439f80790166 0x1c2eb87590eaa) (w 0x1e635281a90036 0x254439f810f10b5 0x1b6433488a310ee 0x1d3c3ab87550e8e)) (q (w 0x20442eb802f0eb2 0x67417d8267107a 0x6a4003806900f2 0x233415d402f820e) (w 0x99c14082c5023a 0x6a42eb87590db2 0x87c4b84069805e 0xecc15481d880f3))))) (q (q (q (q (w 0x118415c81190362 0xbb418f8281058a 0x1b64356891f067e 0x1c13385d70eb2) (w 0xbe034802f0352 0x1a610684050429 0xc7c45a86ff0035 0x1b6448f833f05da)) (q (w 0x99c32385d70eb2 0x6e0d4802f106e 0x2ce0d48267181a 0xbc05982530035) (w 0x474227401b8352 0x2ce0db801a805f 0x14600880510575 0x2ca080c1010049))) (q (q (w 0x3e437b40b389c6 0x2fc10e410781e2 0x5bc2df87630b42 0x9f407340bf8c36) (w 0x67613d83b8821f 0x6a623b82cd05e1 0xbec0f341d9823a 0x33c2708312841b)) (q (w 0x4a41214215862a 0x8c4271850d0636 0x5408f41298c92 0xca443c421d8f56) (w 0x11cc3d58128843f 0x7660be81d88253 0x20ba118c2cd16d5 0x12c392821f042a)))) (q (q (q (w 0x8c600887ab0462 0x4a411882151071 0xc2c58142158022 0x26bc07a802509f6) (w 0x109c0678ab71632 0x1dc4008827508ee 0x132c0f340cf842a 0x12c392821e83cf)) (q (w 0x2d94025421596ca 0x1ea411bc4a90463 0x1eca10ac7ab042a 0x12740948215046e) (w 0x12740ec80cf053a 0x8bc0908536819f 0x99c1f285328243 0x76621680ec8253))) (q (q (w 0x26ec03783670725 0x10dc4938223027e 0x2bc40a886d301ba 0x217c19484cb02fa) (w 0xb40498097035a 0xa843268b53106a 0x99c2718475093a 0x301402c4215819e)) (q (w 0x125456882030412 0xbb40b6816f01a2 0x8f424e817d042a 0x33c016809309ba) (w 0x34404181f681a3 0x22ca068c17d08ea 0x54414982df002e 0x170451d401791ae))))))))) (q (q (q (q (q (q (q (q (w 0x3142bb812f02db 0xbb424b865d0226 0x121c0bb804f002e 0x2d4c27a88350bda) (w 0x208442884550c02 0x25c1dd847502b2 0x16242c586d1005a 0x288c2c1884b0d1a)) (q (w 0x1b3c445896b04d6 0xca406887931672 0x33c271885f0996 0x154402f8084802f) (w 0x3740a6813f0a3a 0x212c00b885d041a 0x11d451185810b06 0x217c19484cb02fa))) (q (q (w 0xb404b81ad09c6 0x33c068879304d6 0x17e14881d4802f 0x11d40168097002e) (w 0x8f200bc0cf02fa 0xb9c20c40c583b2 0x4a44258251012e 0x1b3c36a888b0e7e)) (q (w 0x180406287931672 0x208430f83290c9a 0x5c288850f02b2 0x1274067847502fa) (w 0x5f4062850e81a3 0x9440f940c588ea 0x171420c890f012e 0x143c5b98af5132e)))) (q (q (q (w 0x217c062847502fa 0x1274067801701a2 0x4744f2805e802f 0x5f400b805f8522) (w 0x604175401788ea 0x132c17c81be81a3 0x229c41a41138652 0x20d2094c0dd01d2)) (q (w 0x1ebc0948113036e 0x65c0e181f0829b 0x21ec14d86b51096 0x222c46b86b9030a) (w 0x1b3c36885b509b2 0x2e3c4a381bf033a 0xbe441088510652 0x44c0a684a1094e))) (q (q (w 0x33c00b87af0252 0x18a41f980ee8253 0x1a344458179009e 0x37c072815b0d9e) (w 0x132c19481bf171e 0x217425582f910a2 0x33c00b87af0252 0x21742548835036e)) (q (w 0x33c00b87af0252 0xb41948522809f 0x2a2016c2f90996 0x14940d640a98022) (w 0x217425488350416 0x11d4027885f0152 0x127406780170f5e 0x170c2b4863c802f))))) (q (q (q (q (w 0x7aa027c2bb057e 0x1452054c4dd09c2 0x842067c6510dce 0x4435540ef8022) (w 0x536008830e8253 0xe820adc0110619 0x4439741778022 0x416008810482f3)) (q (w 0x20920c2c01105c1 0x4412b41978022 0x6b60088264833b 0x7a0dfc01103f1) (w 0x4405c401f8022 0x36008800c8173 0xe6205ec0110179 0x4403441d98022))) (q (q (w 0xa41e3808c8023 0xcec0b0816305b2 0x9ac12d86d10d06 0x1d6c009865f0d8e) (w 0x217417c88510f6a 0xa607a830a8027 0x160c2d681d10e71 0x2242c38b7080d3)) (q (w 0x1b4436a86850e7e 0xc7c1f180e91316 0x82c02881e3106a 0x217c2718b73044e) (w 0x2084428801700d2 0x104c135884b05f2 0xa4408e80d10f26 0x7b2028c7af08ea)))) (q (q (q (w 0x147c1bf8143007e 0xafc15e8afb0616 0x70c06882270a0a 0x11d4028811d0522) (w 0xb4090885c807f 0x8fc1a04051836e 0x99c47a83670652 0x20d407481e71096)) (q (w 0xfc13382f900a2 0x4400940518f5e 0x5c105883501d2 0x4608e87af08ea) (w 0x46008805110bd 0x1b74016813510b9 0x2232016c475036e 0x1b4446b857704be))) (q (q (w 0x3b412885c50682 0x7413382f90226 0x11d408e867f05ce 0x4c016883501d2) (w 0x5c016883501d2 0x21743ad88348027 0x4c42f817f0416 0xfc133811d0022)) (q (w 0x3c418540118f5e 0x6b2009c1450282 0x17a016c349085e 0x4401fc17d08ea) (w 0x17e23a8b5e80a3 0x1dec0da809f0481 0x24c299833d0176 0x7543a084cb0266)))))) (q (q (q (q (q (w 0xc401684990a1e 0x1e4c20684110986 0x2dec42e82ed05de 0x16c5788b391452) (w 0x1a74367873905b6 0x160c08e867f0652 0x440be847510be 0x16e02882671096)) (q (w 0x1b440b380dd0cc5 0xcbc1d482db02ae 0x17242e280ff063e 0x138c4b08a110b82) (w 0x13442e811d05f6 0x7cc02d8337077e 0x440be8475002e 0x57c41a404d80a2))) (q (q (w 0x5b202dc01108ea 0x3c40a8812f05da 0x11d40bb84cb01ba 0x244416d4069823a) (w 0x22617d83291286 0x132046c53f0a1d 0x9341cf409f85ce 0xdfc0e585c90b8a)) (q (w 0x3460788ad1025e 0x88c28b842f0c1d 0x235c3b183cd0306 0x2bc40d786d10a56) (w 0x15dc05f82ed062e 0x16c21a817d0a3a 0x25c068885f0652 0x27c08e867f0e82)))) (q (q (q (w 0x11d40bf80510986 0x23202dc011009a 0xb9c0e98741018a 0x217c2718251012e) (w 0x14402d885d0112 0x5f423a804d002e 0x13623980118022 0x13602681cf0021)) (q (w 0x138405484b90039 0x16e044804a80a3 0x16a044c2fd067d 0x1440db405b96ca) (w 0x5f42f981e480a3 0x13e4100408d85f6 0x1443b8808d0352 0x4741668b650096))) (q (q (w 0x8408b847700b6 0x7bc00b8011009a 0xec27440118022 0xa241b1852b0b42) (w 0x142a00bc0f7004a 0x22c3a0402188f6 0x12f428e8021002e 0x250c1e48606802f)) (q (w 0x1de419f403b8bce 0x402025c5e704ce 0x1fc145404d81ea 0x1af411e841880b7) (w 0x23625d85170d7e 0x217c18883290079 0x2df201ec0111082 0x1b5439f803d0556))))) (q (q (q (q (w 0x70c0ec403d8d9e 0x240405787670632 0xf4418f885f0c8e 0xa4425d803d1316) (w 0xf641a87af05f2 0xa641c8807316a9 0x1b5c46b8927019a 0x262c1aa86d10da6)) (q (w 0x9e42e3831f0a56 0x7b415e82bf044a 0x84c0d080470382 0x50c05e80dd009a) (w 0x1ce20982f90522 0x48c1b181a70089 0x212c1b780730eba 0x290442f88210002))) (q (q (w 0x1e4c13582f910ba 0x210423d82190302 0x1e4c01e80110522 0x11ec14882190302) (w 0x113201ec8350f5e 0x217c05e82030926 0x1d4c06d885d1482 0x10ac08a82870086)) (q (w 0xbe401e830b01ea 0xa4400888410f5e 0xc2a01ec83508f6 0x4c10c8043822a) (w 0x20d423d803d02fa 0x32c42540138522 0x1dac0008309051e 0x1bec473885f11f2)))) (q (q (q (w 0x26a42d885e90bd6 0x3a4254823b147e 0xbec20e82911042 0x4442080130596) (w 0x61c1b38174807b 0x107442f84d7033e 0x11600888410596 0xd5420983530879)) (q (w 0x7b4137843b0f26 0x107400081a11096 0x70415e85c71082 0x2f409e80dd15a2) (w 0xdbc49540738522 0x70c4c5884b0da6 0xaec15e8413063e 0xc2c04182870f26))) (q (q (w 0xbec148807300de 0x5f400888410596 0x2540944073808a 0x1824321849d0bf6) (w 0xadc4e181390b02 0x25608681b1037a 0x262c2b883210889 0x3ba04fc19b16e2)) (q (w 0x1e4c137826d03b2 0x52404a81ed013e 0x21dc396873f0322 0x1c2438686d91146) (w 0x212c1b789930e22 0x10744108001034e 0x1c5408688410596 0x454040809701f2))))))) (q (q (q (q (q (q (w 0x5f402280730eba 0xb2c17d803d0f5e 0xa4400888410026 0x914201897c8003) (w 0x12c188885c8027 0x419484d7030e 0xf6008884110be 0x216418182f70c11)) (q (w 0x15b41e58b7d10ba 0x28405180a50332 0x2d4452819b016e 0x214441080770826) (w 0x1b4443b88d704ce 0x1cfc33b86d30d52 0xbe4000891f0daa 0x191c14f808c808b))) (q (q (w 0x10a453e81708097 0x1ce2068147006e 0x1c54010835d01d5 0x212c0f980730a1e) (w 0x1b3c47c88511042 0x1cfc368887711ae 0x217417c891f0daa 0x1143c981810096)) (q (w 0x401e847b0f5e 0x25dc0a94073906a 0x10a42fd849b05d2 0xb442b682628103) (w 0x1c54010835d01ba 0x1474040823d0a1e 0xbe448f86d100e6 0x1e4c0c0804b10ba)))) (q (q (q (w 0xf423d87af008a 0x15a010c8350002 0x4440d98071014e 0x2164378865506e2) (w 0x37c072856f0bd2 0x1194277860907c6 0x2174010849d04d2 0x1143c981810096)) (q (w 0x247c36886d710ee 0x214441087af05f2 0xf423d80011082 0x382010c011106a) (w 0x7cc04d88810452 0xd4400f8017035a 0x12c3d683d3089a 0x5f425e820701fa))) (q (q (w 0x11ec01e802102b2 0x33a00bc001106a 0xa8c14a402184fe 0x2632022c2790b02) (w 0x9e03b8413004e 0x190c35083a70b39 0xaec15f85c3038a 0x3e4568813703ae)) (q (w 0x63455586a08097 0x15e1d3847d0b36 0xd942968079035d 0x7343ea4071930e) (w 0x1c412780ad0c86 0x5f41d3841500ae 0x1d8c0d7852c80af 0x7fc23e84e9031a))))) (q (q (q (q (w 0x149c031807880e3 0x2aac28487d50252 0x1c42ce86410c86 0x10d4025828900ae) (w 0x1e4c0f9817d00a6 0xbec425836f004e 0xf401187af0596 0x40088841002e)) (q (w 0x6440a482728097 0x21dc0a5886302e2 0x21d447c88d71146 0x2bc410986cf0da2) (w 0xbec20e831f0752 0x88427440578596 0x4ec09b80c302de 0x13cc2788093009e))) (q (q (w 0x15c025871509ca 0x212c1b780270f26 0x5f402988511042 0x401187af05f6) (w 0x210400b82cb007a 0x1cfc010404b8022 0x1dc209898d0daa 0x4dc456402184ce)) (q (w 0x8841fe404f95a2 0x4ec0ce809102de 0x170c3ea82bb038e 0x1c62ca86430b82) (w 0x1d8c04781af0a55 0x843c9843509d2 0xa2416582fb0a3a 0x8c3d7805302fa)))) (q (q (q (w 0x4442080170002 0x1f54031897080e7 0x18e32086430a12 0x18b403bc23d0a25) (w 0x16405840798bf6 0x18fc284808192e2 0x5bc110806300f2 0x1c403981ff0122)) (q (w 0x843c9817d009e 0xb2c17d804b0a3a 0x5c01e80230f5e 0x18e00080111082) (w 0x2b4409b822b0529 0x6c415e407181ba 0x1bc09d828703ba 0x1ce1d883fd1102))) (q (q (w 0x1de2fd862f00ed 0x18ea03cc0910101 0x10342848b7b0b02 0x614039807700f2) (w 0x1aa439f807102de 0x1b4436986d511ae 0xea41988af10122 0x99c0be8063063e)) (q (w 0x12c28e80210f26 0x8c3d782cb05f6 0x444208017007a 0x88403c40638002) (w 0x1c60b784e908fa 0x13c0e5800905e5 0x24c0388ad101e2 0x139426f84f1012e)))))) (q (q (q (q (q (w 0x843c980630e2a 0x5f4029804b0a3a 0xf401187af05f6 0x4442080170596) (w 0x1424038404b8002 0x2204171851b0762 0x1e4c0c6808f02d2 0x2104425836f004e)) (q (w 0x13e0be80010022 0x13a41d882210ac1 0x634047847d1102 0x13c28e80210f26) (w 0x45408c8127025a 0x5f4029804b0eba 0xf401187af05f6 0x4442080170596))) (q (q (w 0x261c350404b8002 0x19043c985bf0812 0xdbc02b80270c7e 0x2144410884b03e6) (w 0xf417d8053086a 0x1ebc26083830596 0x210400b80010046 0x13fc27e84eb0022)) (q (w 0x2464578404f8096 0x31c31d831f0bca 0x13ac27f804f0b2a 0x12c24e83830982) (w 0x401187af05f6 0x210400b82cb007a 0x92c036404b8022 0x16c411859d049e)))) (q (q (q (w 0xe042fd814f0c86 0x5f42878415028e 0x1cb40c7404f80c2 0x1c4438680dd0cd2) (w 0x13dc431809300e2 0x2084265871509ca 0x4008884110a2 0x11f42ce406382fa)) (q (w 0x1d742fd818d0c86 0x143c0278415028e 0x14c20e825500c6 0x214402b804b02fa) (w 0xdbc01387931042 0x1ebc16582fb1096 0x210400b803d0046 0xa027c0010022))) (q (q (w 0xe1c16081cd0496 0x4fc02d807b050e 0x264c11c87088007 0x105406e8003021a) (w 0x12741c1842509ca 0x15c0138793009e 0x208442581f306de 0xbec0be841d10a2)) (q (w 0xb2c01e80230f5e 0x40088841002e 0x11416040038096 0x163408740458c86) (w 0x1cfc39b829516f6 0x1b4436a88d714be 0xc7c1d48af10426 0x11c0e580dd008a))))) (q (q (q (q (w 0x53c02d8823027e 0x10340a384810bf6 0x5f442888210a1e 0x843c9804b00c2) (w 0xb2c17d80030a3a 0x5c01e80230f5e 0x11600080111082 0x3c40e580090aa1)) (q (w 0x18c4049807115a2 0x1c5427284df09ee 0x5f40298061008a 0x843c9804b04aa) (w 0xb2c17d80030a3a 0x5c00080230f5e 0x2601e80111082 0x3642fd89d10c85))) (q (q (w 0x5a444082b1055a 0x3e4047871505ba 0x243ae8115012e 0x12c0be843504aa) (w 0xc28e80210f26 0x8c3d782cb05f6 0x444208017007a 0x4441a640098002)) (q (w 0x25740a4860901ce 0x1b441b3887510ee 0xabc57885510d9e 0x1822022c2cb063e) (w 0x11432185e50ae6 0x165406e80e305ba 0xe0c21283e309ca 0x843c98009093a)))) (q (q (q (w 0xbec02580030a3a 0xf401187af02fa 0x210442880170596 0x1132000c0010022) (w 0x3c00f83d3035a 0x10d40be81590762 0xe07e820708f6 0x413a847903e9)) (q (w 0x222c55782b28013 0x1b3c2b8856f11f2 0x179c133891f129a 0x5e43c83270646) (w 0x104c0ca8037042d 0x235c36788f90da6 0x1b5439f86d110ee 0x8c4000401f81a6))) (q (q (w 0x423f81ce8043 0x6040418218806f 0x2bbc1e7884e807b 0x11617c87ab059a) (w 0x5e1b782f9002d 0x13200fc2f9003d 0x60410c82dd00f6 0xb34577801f0f2e)) (q (w 0x1141b7860b002e 0x14011877108f2 0x43d580110a76 0x5e010803704ce) (w 0xb34577821f0f65 0x843d587a905f6 0x5e0008017006e 0x176c293849f035d)))))))) (q (q (q (q (q (w 0xd443d688a90d7e 0x11e425e844d0b8a 0x5f410381bf0512 0x180400484bd01fa) (w 0x2600b80010042 0x244238189105d 0x8400280010f56 0xbec57080110a76)) (q (w 0x2601b82670042 0x43d588ab109d 0x1ec16a401f8012 0xb3416e80f9020e) (w 0x22ac3cb847f02fa 0x7c17d836f004e 0x4008853b0012 0x60108037002e))) (q (q (w 0x2132004c0410e6d 0x1243d340118466 0x59458b40178f62 0x97410d85911186) (w 0x23e443a80c1099a 0x7e00082d306de 0x8642780b31075 0x8e43080b31085)) (q (w 0x1ae4611815d0075 0x97426689ef003e 0x1b64003836f0182 0x1d3c43b87590cd2) (w 0x42e8874d10ea 0x3543d4401f85f6 0x6c0b94027909a 0xee4098000806f)))) (q (q (q (w 0x1e9a020c4c5015d 0x20e2022c7b30166 0xbec004404b8036 0x2641ad80268013) (w 0x8400085d10652 0x2fb42fb40218002 0x4240ba81bb0b32 0x147414182910386)) (q (w 0x14e41d861f009f 0x20ec02982051089 0x13a010c0210262 0x9ac606404f840a) (w 0x115402740538002 0xa40a240578042 0x14c3c740298282 0x4423d8291007a))) (q (q (w 0x8402b845503f6 0x4c402740538002 0x8640218028809f 0xbec002802a8053) (w 0x1f9a015c0530002 0x1e540be87b104d6 0xa4423d803d0052 0xa600080490056)) (q (w 0x11ec01e8b870f19 0x4014829105f6 0x6fc3b380408057 0x210c25d86471202) (w 0xa44422804f0056 0x18d400f402b8052 0x1ac3c6401f8392 0x1d5439f847b007a))))) (q (q (q (q (w 0x20ec148802b0ba2 0xa6000804f0052 0x13c014800b03b5 0x1400f402b8002) (w 0x1c17d80011062 0xac014800100a6 0x44497802a803f 0x46000801f009e)) (q (w 0x7e17d87c30001 0x44014800b108a 0x2762015c001009e 0x16cc12d80d707ca) (w 0x140c0fe887b00aa 0x204c19485330192 0x1b6441e882d000a 0x1cfc3a788a30eb2))) (q (q (w 0xac2c18bf90eaa 0x174c3a6888b1076 0xa40058011108a 0x9c2005c001009e) (w 0x3241b384cb0362 0x1d341948261091a 0x47414880010b9e 0x4600584550042)) (q (w 0xa440a180dd060d 0x86000800b023a 0x82014c03f0015 0x2ca4185883908e2) (w 0x1d643348279050e 0x400580b30ba2 0x11417c809d05f2 0x422a80110052)))) (q (q (q (w 0x2e005811d0522 0x11d424c817b0039 0xf7c0bc401182fa 0x125400c82030412) (w 0x21400a805f175e 0xc40b7816b0022 0xb9c33540158986 0x1e5401683350022)) (q (w 0x19fc00583291672 0x5f423a811d027e 0xbb400a82fb05da 0x47409f867f0016) (w 0x2a00ac17d08ea 0x54194833904ce 0x42e887590db2 0x1d6433c80b6802b))) (q (q (w 0x21c3cb85d50826 0x130c0b780111432 0x2c17682fb0046 0x4fc037867f0166) (w 0x11540be8475023a 0x18444fa40218002 0xd9c00880710726 0x26ec335809307d2)) (q (w 0x1ec17383d7003a 0x1e5c2f88061005a 0x1d5c36c8951131a 0x2c01085d50eb2) (w 0x1bc33f80010166 0x5f423a811d027e 0x11802a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,990909029902688401),(2,67),(3,8120885333),(4,4259877945526861834522528969287551932489170950),(5,434216),(6,120960776314932),(7,8117549285463603519621),(8,118208037290037),(9,515043206305855224667444396165),(11,7896165816038547464220),(12,119860593524871),(13,17114497145),(14,14631420108),(15,8523849781),(17,1134976383652405334),(18,9798992004),(19,126452159528988),(23,14429962292),(26,16912449588),(27,1139528367697019001),(29,8523259933),(34,702630819223224348),(36,139102516093015),(37,116556689252436),(38,14295408774),(40,14631493845),(44,7674638256168252833927),(47,14430101639),(51,576949579511437249322713088150),(52,344404972235634360159450490632383886696496),(58,69827109249077),(62,9195020328),(68,65289927034751440547987504),(69,1148544913740783751),(77,5111711973283449530799767854121013),(89,17114521721),(92,1153061709319626924),(121,17114521652),(125,10537312308),(129,76170813110890172370026537),(130,140204712509597),(133,7822122130718134927413),(143,8486470648991214256169),(146,12616892456),(149,1892404),(163,14631444625),(166,139100905914525),(173,139100905914420),(179,70126036245180515852959892),(194,12819341489),(197,11073388584),(201,14294614056),(203,896317492863058052),(209,14362001460),(210,101166076813364),(213,14429839412),(214,65289779492336695667474577),(215,774709854475821097),(220,876630),(223,14295695517),(224,11208286248),(234,7969961814928219414660),(239,8120508433),(240,1144031967324389497),(244,1089588),(246,6789194543930004275240),(249,136355080093737),(259,14295793821),(263,140204712886477),(270,1121514517064474665),(282,101165137297460),(290,62871743399174749788635270),(291,1237124),(300,1148554254354415668),(320,1466420),(322,37782141979266043579965460),(326,10134519894),(328,1515560),(335,140204712878296),(354,1515572),(355,16711622708),(356,855785096216633384),(357,8322211925),(383,15938549880221713530900),(398,117108525678728),(424,986407079945412756),(446,117112150016204),(468,17114325164),(489,118761551274131),(500,1153040265621250193),(537,136901949571124),(547,140204712845502),(584,954848892909838389),(642,118209849376915),(645,118761551667348),(760,1144034166146474110),(777,10804756496),(820,3547445),(830,66524010586141),(831,120411020517526),(835,180324470693905),(846,124829560837006696595120190),(863,1153042465383112864),(876,3547457),(892,963850593599782998),(936,115461677011617815458734142),(942,136349576364152),(944,118207835963539),(952,16711843924),(991,8120680508),(1000,66524480348177),(1004,69826371051568),(1011,66524010643485),(1093,3383679),(1108,119861063303365),(1109,2089209),(1137,69827377684528),(1146,14899929286),(1152,140204712829116),(1179,1139538264241840292),(1192,3514697),(1212,16712007896),(1214,7674566190327676371077),(1235,140754200223928),(1240,17047216301),(1245,118761685827731),(1265,576949881743031782161312530582),(1281,1035944471051493460),(1309,1139548160517439645),(1314,8523817008),(1329,1130522268155822230),(1354,1387137825308483604),(1363,981902380337037398),(1398,8486475169637499846793),(1403,1153060609606516909),(1421,124808395808902),(1436,175926021529617),(1438,68727597342761),(1448,1139529467276443805),(1470,140204713017557),(1490,122060287959187),(1537,8523817001),(1538,97318457409577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608539 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1e5400ac64d07d1 0x2c2e683291672 0x19fc00c80010166 0x8602f84750236) (w 0x1a74013857700d1 0x1400481590652 0x19fc00c8267152a 0x6e402f84750236)) (q (w 0x37422a874d1116 0x3c407c8025008e 0x17443ac86690db2 0x2401080010016) (w 0x19a44458a950372 0x17443ac874d0db2 0x1154000800b000a 0x3e4012804701ba))) (q (q (w 0x2a002c01101e2 0x1e5a004c0010fa2 0x8c17d8009002a 0x115400280b30b9a) (w 0x46c33f80190002 0x3e4012805f08ea 0x2a004c01101e2 0x28ea00ac00103be)) (q (w 0x298c0a68c050afa 0x2ec02c80650156 0x543cb85f10126 0x19fc09980190012) (w 0x2cc005800503aa 0x17c0be84750002 0x3c407c80250236 0x7c3d840058022)))) (q (q (q (w 0x24da004c0050076 0xb040d785470a8a 0x554172801d0406 0x10bc3b084e115da) (w 0x944dd8ba5050e 0x2c09f807f00f6 0x4623a811d0cfe 0x47433f80510921)) (q (w 0x2c6c2e5401588ea 0x2e94143842f09c2 0x101c47a40199376 0xe44be82450026) (w 0x5402680190216 0x51c3a6888b0ea2 0x4423a811d0cfe 0xca459c86130efa))) (q (q (w 0x174401d87590db2 0x24da009c0010016 0x151c00e89b1035e 0x141427082bb13c6) (w 0x2e9408f8287085e 0xcc03d80251376 0x4059800b0266 0x4c23a811d0cfe)) (q (w 0x2ce4309877d0022 0x1d6436c803b0652 0x24000800b0ba2 0x19f40224009800a) (w 0x422a800b0012 0x29140004005800a 0x211419881048013 0xc7402e82c10012))))) (q (q (q (q (w 0x3c2e4828d004a 0x81c1e98b5106a2 0x12ec23d817d01fa 0x14133882d1086) (w 0xec3d340098016 0x2a9a004c0050012 0xa7c11680b9041e 0x2114480864716fa)) (q (w 0x20b423d84bb0012 0xda004c0051086 0x2c0008267148a 0x144218009086a) (w 0x55c0f981668013 0x26c32682030116 0xdf437c81ad0d7e 0xf4c1a8828d0b8a))) (q (q (w 0x11ec2858363089a 0x173407e8207097a 0x24300800b0002 0x3e00287a702fa) (w 0x3c00d801f03c1 0x2600480050002 0x99c00487e70001 0xd4445440098016)) (q (w 0x1d5c4a88686801f 0x81c1aa800b0ba2 0x460008005002e 0x1e5400784bd0005) (w 0x3f4103847b0022 0x240248005002e 0x2cf400540038002 0x2c33e80030002)))) (q (q (q (w 0x1d441c40038002 0x2400380030036 0xe0c980018002 0x423d84bb0019) (w 0x68a002c001006a 0x6fc08140098002 0x430082c508f6 0x400180050256)) (q (w 0x1600082808007 0x56a005c0010865 0x40f4400d8002 0x460008258801f) (w 0x4aa009c0010469 0x416240158002 0x6600082c6802f 0x62a00dc00101f5))) (q (q (w 0x40d5401d8002 0x8600081a4803f 0x3ca011c0010249 0x401740278002) (w 0xa602588348003 0xc0425486d905fd 0x3c01080248057 0x7b2010c291003a)) (q (w 0x1f40e082c9030a 0xa4400e80050042 0xc7c044401d8046 0x3c146800108ea) (w 0x8600e826708aa 0x212a011cc030039 0x8600a80230042 0x1b6419f831f0001)))))) (q (q (q (w 0x7413385d10eb2 0xea40068af6804b 0x17d432384470662 0x84012885d10be) (w 0x5c0cb88f4801b 0x112012c005001e 0xc7c00d87bf0602 0x5c14680010026)) (q (w 0x3422a8023001e 0x84013885e8003 0x13ec03340018002 0x3c123801f004a) (w 0x269c4bc8015000a 0x6400e821d08e6 0xb2c50140018002 0x5400188e30fb2))) (q (q (w 0x7413380010012 0x1ebc18f8284801b 0x1d7406e801b0576 0xb2c008800f002e) (w 0xc014800710be 0x99c0008009000a 0x1eca002c00d003a 0x37400d833f0056)) (q (w 0x91c0058013063e 0x74133800f1156 0x143b882cb0032 0x40018009001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  intro h15 h16 h28 h32 h36 h44 h52 h56 h58 h59 h64 h76 h91 h96 h112 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2608539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R u101 Z1996 101),Z3158⟩,⟨(R u76 Z181 76),(R u121 (R u91 Z1265 91) 121),Z2276,Z3420⟩,⟨(R u76 Z500 76),(R u32 Z1516 32),(R u112 Z2474 112),Z3712⟩,⟨(R u112 (R u76 Z821 76) 112),(R Z1812 u100 100),Z2806,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4097,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u57 Z2074 57),Z3231⟩,⟨(R u15 Z305 15),(R Z1336 u122 122),Z2336,Z3505⟩,⟨(R u91 Z558 91),(R u32 (R u15 Z1556 15) 32),(R u114 Z2583 114),Z3765⟩,⟨(R u114 Z922 114),(R u37 Z1882 37),(R u56 Z2862 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1154,(R (R Z2143 u44 44) u58 58),(R Z3262 u123 123)⟩,⟨Z404,(R (R u91 Z1393 91) u123 123),(R u112 Z2370 112),Z3564⟩,⟨(R u76 Z614 76),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2626,Z3830⟩,⟨(R u91 Z970 91),(R u37 Z1908 37),(R u121 Z2940 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1196 32),Z2211,Z3328⟩,⟨Z466,(R u85 Z1475 85),(R u112 Z2413 112),Z3652⟩,⟨(R Z694 u16 16),(R u114 Z1757 114),(R u37 (R u21 Z2719 21) 37),Z3872⟩,⟨Z1016,Z1957,(R (R Z3101 u122 122) u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4048,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z261,Z1288,(R u37 Z2287 37),Z3456⟩,⟨Z504,Z1520,(R u112 Z2478 112),Z3718⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1819 36),(R u56 Z2814 56),Z3905⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4101,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z323 u5 5),(R Z1340 u122 122),Z2348,Z3510⟩,⟨(R u76 Z597 76),(R u32 (R u15 Z1563 15) 32),(R (R u114 Z2591 114) u122 122),Z3784⟩,⟨(R u114 Z927 114),(R u101 Z1890 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),Z2161,(R u112 Z3296 112)⟩,⟨(R u1 Z414 1),(R u91 (R u76 Z1428 76) 91),Z2375,Z3570⟩,⟨(R u15 Z619 15),(R u37 (R u1 Z1677 1) 37),Z2639,Z3835⟩,⟨Z981,(R u37 Z1913 37),(R u121 Z2944 121),Z3997⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1201 56),(R Z2221 u123 123),Z3339⟩,⟨Z478,(R u85 Z1490 85),Z2425,Z3658⟩,⟨Z719,(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101),Z3876⟩,⟨Z1028,(R u37 Z1961 37),(R u57 Z3111 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2023 36) 56),Z3199⟩,⟨Z287,Z1305,(R u101 Z2307 101),Z3488⟩,⟨(R u15 Z530 15),Z1543,(R u112 Z2484 112),Z3724⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1841 36) u52 52),Z2824,Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4118,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u121 Z2109 121),Z3245⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1373 91),(R u112 Z2356 112),Z3519⟩,⟨(R u76 Z603 76),(R u91 Z1597 91),Z2610,Z3816⟩,⟨Z936,(R u101 Z1895 101),(R u57 Z2923 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R Z2168 u122 122),Z3318⟩,⟨(R u65 Z437 65),(R u76 Z1436 76),(R u15 Z2398 15),Z3615⟩,⟨Z654,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3860⟩,⟨Z990,(R u101 Z1934 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4005⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1230 u96 96) u120 120),(R u76 Z2253 76),Z3357⟩,⟨(R u76 Z486 76),(R u32 Z1503 32),(R u112 Z2466 112),Z3665⟩,⟨(R u15 Z736 15),(R u36 Z1774 36),(R u56 Z2768 56),Z3881⟩,⟨Z1039,(R u37 Z1972 37),(R u57 Z3124 57),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R (R Z2060 u100 100) u120 120),(R Z3207 u122 122)⟩,⟨Z293,(R Z1313 u58 58),(R u101 Z2320 101),Z3495⟩,⟨(R u91 (R u76 Z546 76) 91),(R Z1547 u96 96),Z2488,Z3749⟩,⟨Z897,(R u37 Z1873 37),Z2851,Z3941⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R (R Z2138 u44 44) u58 58),Z3257⟩,⟨Z400,(R (R u91 Z1389 91) u123 123),(R u112 Z2366 112),Z3543⟩,⟨(R u76 Z610 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2617 u52 52),Z3826⟩,⟨(R Z957 u27 27),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1190 32),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨(R u65 Z450 65),(R u21 Z1461 21),(R u15 Z2402 15),Z3619⟩,⟨Z671,(R u36 Z1727 36),(R u114 Z2688 114),Z3864⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1938 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4012⟩⟩,⟨⟨(R Z162 u12 12),Z1235,(R u112 Z2261 112),Z3399⟩,⟨(R u76 Z496 76),(R u32 Z1512 32),(R u112 Z2470 112),Z3680⟩,⟨(R (R u15 Z748 15) u16 16),Z1808,(R u114 Z2797 114),Z3885⟩,⟨(R u21 Z1053 21),(R u101 Z1986 101),(R u121 Z3138 121),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z3168⟩,⟨(R u76 Z184 76),(R u121 Z1271 121),(R u37 Z2278 37),Z3428⟩,⟨(R u76 Z501 76),Z1517,(R u112 Z2475 112),Z3713⟩,⟨Z830,(R Z1813 u100 100),(R u56 Z2811 56),Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u15 Z308 15),(R Z1337 u122 122),Z2339,Z3506⟩,⟨(R u76 Z592 76),(R u32 Z1557 32),(R u114 Z2586 114),Z3769⟩,⟨Z923,(R u37 Z1885 37),(R u56 Z2863 56),Z3948⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2148,(R Z3263 u123 123)⟩,⟨Z405,(R u91 Z1422 91),(R u112 Z2371 112),Z3566⟩,⟨(R u76 Z615 76),Z1659,Z2627,Z3831⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),(R u121 Z2941 121),Z3992⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u32 Z1197 32) 56),(R Z2217 u123 123),Z3331⟩,⟨Z469,(R u85 Z1481 85),(R u112 Z2414 112),Z3653⟩,⟨(R Z697 u16 16),(R u114 Z1758 114),(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨Z1022,Z1958,(R (R Z3102 u122 122) u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z2009,(R Z3183 u58 58)⟩,⟨Z262,Z1293,(R u37 Z2290 37),Z3458⟩,⟨Z510,Z1532,(R u112 Z2480 112),Z3719⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1822 36),(R u56 Z2815 56),Z3907⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R Z3237 u59 59)⟩,⟨Z332,(R u91 Z1368 91),Z2349,Z3512⟩,⟨(R u76 Z599 76),(R u15 Z1569 15),(R (R u114 Z2592 114) u122 122),Z3787⟩,⟨(R u114 Z928 114),(R u101 Z1891 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),(R Z2164 u122 122),(R u112 Z3302 112)⟩,⟨(R u1 Z420 1),(R u91 Z1429 91),Z2382,Z3591⟩,⟨(R u15 Z621 15),(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3854⟩,⟨(R u91 Z982 91),(R u37 Z1915 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3998⟩⟩,⟨⟨(R u65 Z130 65),(R u56 (R u32 Z1202 32) 56),(R Z2222 u123 123),Z3341⟩,⟨Z479,(R u85 Z1493 85),(R u112 Z2462 112),Z3660⟩,⟨Z720,(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨Z1033,(R u37 Z1969 37),(R u57 Z3112 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u56 (R u36 Z2030 36) 56),Z3204⟩,⟨Z288,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z3489⟩,⟨(R (R Z536 u12 12) u27 27),Z1544,(R u112 Z2485 112),Z3733⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2832,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2112,Z3246⟩,⟨Z372,(R u91 Z1379 91),(R u112 Z2358 112),Z3521⟩,⟨(R u76 Z605 76),(R (R Z1603 u79 79) u96 96),Z2613,Z3817⟩,⟨Z942,(R u101 Z1896 101),(R u57 Z2924 57),Z3960⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4157,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R Z2169 u122 122),Z3319⟩,⟨(R u65 Z440 65),(R u76 Z1440 76),Z2399,Z3616⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R u114 Z2675 114),Z3861⟩,⟨Z992,(R u101 Z1935 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨(R u36 Z154 36),(R (R Z1232 u96 96) u120 120),(R u112 Z2255 112),Z3378⟩,⟨(R u76 Z488 76),(R u32 Z1504 32),(R u112 Z2467 112),Z3666⟩,⟨(R u15 Z737 15),(R u36 Z1775 36),(R u56 Z2769 56),Z3882⟩,⟨Z1040,(R u37 Z1974 37),Z3129,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),Z2064,(R Z3209 u122 122)⟩,⟨(R Z296 u69 69),(R (R Z1314 u28 28) u58 58),Z2325,Z3498⟩,⟨(R u76 Z547 76),(R Z1548 u96 96),(R Z2511 u50 50),Z3752⟩,⟨(R Z906 u50 50),(R u37 Z1874 37),Z2852,Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R (R Z2140 u44 44) u58 58),(R Z3258 u123 123)⟩,⟨Z401,(R (R u91 Z1390 91) u123 123),(R u112 Z2367 112),Z3559⟩,⟨(R u76 Z611 76),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨(R Z962 u27 27),Z1905,(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨Z455,(R u21 Z1462 21),(R Z2403 u48 48),Z3620⟩,⟨Z678,(R Z1737 u50 50),(R (R Z2698 u100 100) u120 120),Z3865⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1939 101),Z3096,Z4013⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1242 57),(R u112 (R u76 Z2262 76) 112),Z3408⟩,⟨(R u76 Z497 76),(R u32 Z1513 32),(R u112 Z2471 112),Z3707⟩,⟨(R u76 Z814 76),Z1809,(R u114 Z2798 114),Z3886⟩,⟨(R u21 Z1057 21),(R u101 Z1987 101),(R u121 Z3143 121),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4045,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z190 u100 100),(R u121 (R u91 Z1274 91) 121),(R u37 Z2284 37),Z3452⟩,⟨Z502,Z1518,(R u112 Z2476 112),Z3715⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u56 Z2812 56),Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u15 Z309 15),(R Z1338 u122 122),Z2346,Z3508⟩,⟨(R u76 Z593 76),(R u32 (R u15 Z1561 15) 32),(R (R u114 Z2588 114) u122 122),Z3773⟩,⟨(R u114 Z924 114),(R u37 (R Z1888 u5 5) 37),(R u56 Z2869 56),Z3950⟩⟩,⟨⟨⟨Z87,Z4132,Z87,Z87⟩,(R u85 Z1158 85),Z2152,Z3291⟩,⟨Z406,(R u91 (R u76 Z1423 76) 91),Z2372,Z3568⟩,⟨(R u76 Z616 76),(R u37 (R u1 Z1666 1) 37),Z2630,Z3832⟩,⟨(R u91 Z979 91),(R u37 Z1911 37),(R u121 Z2942 121),Z3995⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1199 32),(R Z2219 u123 123),Z3333⟩,⟨Z476,(R u85 Z1487 85),(R u112 Z2416 112),Z3654⟩,⟨Z709,(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨Z1025,(R u37 Z1959 37),Z3105,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4081,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),Z2011,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z270 u5 5),Z1294,Z2299,Z3460⟩,⟨Z512,Z1533,(R u112 Z2482 112),Z3721⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),(R u56 Z2816 56),Z3908⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3239⟩,⟨Z333,(R u91 Z1370 91),(R Z2351 u48 48),Z3515⟩,⟨(R u76 Z600 76),(R u15 Z1573 15),(R (R u114 Z2593 114) u122 122),Z3789⟩,⟨(R u114 Z929 114),(R u101 Z1892 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),(R Z2166 u122 122),(R (R Z3312 u96 96) u120 120)⟩,⟨Z429,(R u91 (R u76 Z1430 76) 91),Z2394,Z3613⟩,⟨(R u15 Z622 15),(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3858⟩,⟨Z985,(R u101 Z1932 101),Z3052,Z4003⟩⟩,⟨⟨Z139,Z1214,(R u112 Z2250 112),Z3347⟩,⟨(R Z480 u12 12),Z1500,(R u112 Z2464 112),Z3661⟩,⟨Z721,(R u36 Z1772 36),Z2753,Z3879⟩,⟨Z1036,(R u37 Z1970 37),(R u57 Z3117 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u112 Z2046 112),(R Z3205 u122 122)⟩,⟨Z290,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z3491⟩,⟨(R u91 (R u76 Z541 76) 91),Z1545,(R u112 Z2486 112),Z3742⟩,⟨Z883,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2849,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2117,Z3247⟩,⟨(R Z378 u16 16),(R u91 Z1381 91),(R u112 Z2359 112),Z3524⟩,⟨(R u76 Z606 76),(R u32 Z1608 32),(R (R Z2615 u52 52) u59 59),Z3820⟩,⟨Z943,(R u101 Z1898 101),(R u57 Z2925 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1187 32),Z2170,Z3321⟩,⟨(R u65 Z443 65),Z1447,(R u15 Z2400 15),Z3617⟩,⟨(R (R Z668 u69 69) u79 79),Z1712,(R u114 Z2677 114),Z3862⟩,⟨Z995,(R u101 Z1936 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4008⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1233 u96 96) u120 120),(R u112 (R u76 Z2256 76) 112),Z3388⟩,⟨(R u76 Z489 76),Z1507,(R u112 Z2468 112),Z3668⟩,⟨(R u15 Z743 15),Z1782,(R Z2778 u50 50),Z3883⟩,⟨(R u21 Z1044 21),Z1983,(R u121 Z3132 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨(R Z298 u69 69),Z1328,Z2329,Z3500⟩,⟨(R u91 (R u76 Z548 76) 91),(R Z1550 u96 96),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨(R Z908 u50 50),(R u37 Z1876 37),(R Z2855 u120 120),Z3943⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4127,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),(R Z3259 u123 123)⟩,⟨Z402,(R (R u91 Z1391 91) u123 123),(R u112 Z2368 112),Z3560⟩,⟨(R u76 Z612 76),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨(R u91 Z967 91),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3989⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1193 32),(R (R Z2195 u44 44) u59 59),Z3326⟩,⟨Z459,(R u21 Z1464 21),(R u112 Z2409 112),Z3632⟩,⟨Z690,(R u114 Z1755 114),(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1940 101),(R (R Z3099 u122 122) u123 123),Z4014⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1245 57),(R u76 Z2265 76),Z3412⟩,⟨(R u76 Z498 76),(R u32 Z1514 32),(R u112 Z2472 112),Z3708⟩,⟨(R u112 (R u76 Z816 76) 112),Z1810,Z2799,Z3896⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u121 Z3144 121),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4047,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),(R u101 Z1999 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z247,(R u121 (R u91 Z1277 91) 121),(R u37 Z2285 37),Z3454⟩,⟨Z503,Z1519,(R u112 Z2477 112),Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u100 100),(R u56 Z2813 56),Z3904⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1107 85),(R u121 Z2093 121),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u15 Z317 15),(R Z1339 u122 122),Z2347,Z3509⟩,⟨(R u76 Z595 76),(R u32 Z1562 32),(R (R u114 Z2589 114) u122 122),Z3774⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),(R u56 Z2875 56),Z3951⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u85 Z1166 85),Z2158,(R u112 Z3293 112)⟩,⟨(R u1 Z408 1),(R u91 Z1424 91),Z2374,Z3569⟩,⟨(R u76 Z617 76),(R u37 (R u1 Z1672 1) 37),Z2636,Z3833⟩,⟨(R u91 Z980 91),(R u37 Z1912 37),(R u121 Z2943 121),Z3996⟩⟩,⟨⟨(R u65 Z128 65),(R u56 (R u32 Z1200 32) 56),(R Z2220 u123 123),Z3337⟩,⟨Z477,(R u85 Z1488 85),Z2420,Z3656⟩,⟨Z718,Z1765,(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨Z1026,(R u37 Z1960 37),(R u57 Z3106 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u56 (R u36 Z2017 36) 56),Z3188⟩,⟨Z284,Z1296,(R u101 Z2304 101),Z3467⟩,⟨(R u15 Z525 15),Z1536,(R u112 Z2483 112),Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2823,Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4117,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3241⟩,⟨(R (R Z350 u69 69) u79 79),(R u91 Z1372 91),(R Z2353 u48 48),Z3517⟩,⟨(R u76 Z601 76),(R u91 Z1592 91),Z2594,Z3814⟩,⟨Z930,(R u101 Z1894 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1171 85),(R Z2167 u122 122),Z3317⟩,⟨(R u65 Z434 65),(R u76 Z1434 76),(R u15 Z2395 15),Z3614⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3859⟩,⟨Z989,(R u101 Z1933 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨Z141,Z1220,Z2252,Z3352⟩,⟨(R Z481 u12 12),(R u32 Z1501 32),(R u112 Z2465 112),Z3663⟩,⟨Z723,(R u36 Z1773 36),(R u56 Z2767 56),Z3880⟩,⟨Z1037,(R u37 Z1971 37),(R u57 Z3118 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u112 Z2052 112),(R Z3206 u122 122)⟩,⟨Z291,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3493⟩,⟨(R u76 Z542 76),Z1546,(R u112 Z2487 112),Z3746⟩,⟨Z894,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2850,Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2135,Z3253⟩,⟨(R Z379 u16 16),(R u91 Z1384 91),Z2362,Z3525⟩,⟨(R u76 Z607 76),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨Z946,(R u101 Z1901 101),(R u57 Z2926 57),Z3982⟩⟩,⟨⟨⟨Z113,Z4159,Z113,Z113⟩,(R u56 Z1189 56),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R u65 Z447 65),(R u21 Z1452 21),(R u15 Z2401 15),Z3618⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1723 36),Z2682,Z3863⟩,⟨Z1001,(R u101 Z1937 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4011⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1234 u96 96) u120 120),(R u76 Z2259 76),Z3395⟩,⟨Z492,(R u32 Z1511 32),(R u112 Z2469 112),Z3670⟩,⟨(R (R u15 Z747 15) u16 16),Z1784,(R u114 Z2796 114),Z3884⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u121 Z3137 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4094,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u57 Z2070 57),Z3211⟩,⟨Z300,Z1331,Z2335,Z3501⟩,⟨(R u91 Z554 91),Z1553,(R u114 Z2579 114),Z3763⟩,⟨Z920,(R u37 Z1879 37),(R Z2856 u120 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R Z2142 u58 58),(R Z3260 u123 123)⟩,⟨Z403,(R (R u91 Z1392 91) u123 123),(R u112 Z2369 112),Z3563⟩,⟨(R u76 Z613 76),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2620 u59 59),Z3829⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1195 56),(R Z2196 u59 59),Z3327⟩,⟨Z465,Z1470,(R u112 Z2411 112),Z3635⟩,⟨(R Z692 u16 16),Z1756,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1941 101),(R (R Z3100 u122 122) u123 123),Z4015⟩⟩,⟨⟨(R u76 Z178 76),(R Z1256 u27 27),(R u112 (R u76 Z2268 76) 112),Z3417⟩,⟨(R u76 Z499 76),(R u32 Z1515 32),(R u112 Z2473 112),Z3710⟩,⟨(R u112 Z818 112),Z1811,(R Z2803 u120 120),Z3898⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z3155,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
