import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2739506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 99517145063557) (lf 1477224663142154308) (lf 131407143362735)) (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 14966972559) (lf 1153061709118423230)) (node (node (lf 86321931657363) (lf 16644882534) (lf 86321931657363) (lf 86321931657363)) (lf 3557187605) (lf 16846119067) (lf 3522869)) (node (lf 14698127515) (lf 69823216672815) (lf 1062977070778040484) (lf 3506533))) (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 1044949476249747592) (lf 1007667)) (node (node (lf 7379454317793767399556) (lf 126456051843126) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7449485359) (lf 123709085573265) (lf 3350935)) (node (lf 30238247673875) (lf 1396146124410372118) (lf 12913288357382577635406) (lf 3522881)) (node (lf 10805797007) (lf 811075) (lf 1071984270166999238) (lf 3457393))) (node (node (node (lf 4764803079) (lf 13423108168) (lf 4764803079) (lf 4764803079)) (lf 8486322024707295297670) (lf 6241787981) (lf 16712007864)) (node (node (lf 11745222791) (lf 1925187) (lf 11745222791) (lf 11745222791)) (lf 3288719401) (lf 1728659) (lf 3277079)) (node (lf 118207768879239) (lf 136901614297257) (lf 1843297) (lf 3539273)) (node (lf 10805813393) (lf 15369609413) (lf 1117020816129425576) (lf 3408255))) (node (node (node (lf 22541129293831) (lf 17046986878) (lf 22541129293831) (lf 22541129293831)) (lf 6789194545579406164104) (lf 6376005711) (lf 2097388)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 97318323159184) (lf 12617996332616565440534) (lf 3375401)) (node (lf 153933305774088) (lf 12550824091) (lf 1859683) (lf 3277149)) (node (lf 1466531) (lf 113812943986823) (lf 15906676941) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 16644243480) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 1477224663142154248) (lf 1144045712696787118)) (node (node (lf 110512261111943) (lf 125356405981236) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 53331750412361) (lf 17249067233)) (node (node (lf 12147925139) (lf 17046683755) (lf 12147925139) (lf 12147925139)) (lf 101716973740181) (lf 1567305453124927564) (lf 3473719)) (node (lf 6241361941) (lf 17114325179) (lf 1892455) (lf 3424615))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 745551) (lf 1666398938913718322)) (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 123709085524113) (lf 3547567)) (node (lf 47832447000599) (lf 105015777091751) (lf 140202833862871) (lf 3293509)) (node (lf 14966841505) (lf 1859779) (lf 1071983720075411622) (lf 3359091))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (lf 1333088032240467976) (lf 7315628109) (lf 8523833403)) (node (node (lf 10035389090457605750796) (lf 17046683715) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288703017) (lf 1720516) (lf 3473689)) (node (lf 118209782145171) (lf 136901614280857) (lf 1585320401457348688) (lf 3260747)) (node (lf 15100813457) (lf 1630279) (lf 893035) (lf 3539327))) (node (node (node (lf 13745036271621) (lf 13087604776) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034123400) (lf 5302181903) (lf 69826438225983)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 122060220809366) (lf 3506473)) (node (lf 101715094446217) (lf 483357) (lf 1876069) (lf 3293535)) (node (lf 55528357437477) (lf 127008023109831) (lf 1067481769849749676) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 92369446043676) (lf 1597575) (lf 1597575)) (lf 8412526040113556504708) (lf 110514274869385) (lf 7315529777)) (node (node (lf 92919001325701) (lf 16644472884) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 5436448841) (lf 3162371)) (node (lf 10268876933) (lf 101167217918100) (lf 1826911) (lf 3211583)) (node (lf 88521223348365) (lf 17114325167) (lf 1612345298024710182) (lf 3309933))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 1679555) (lf 1859795)) (node (node (lf 918820095555379332) (lf 14362894422) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 1008921229322158224) (lf 3293455)) (node (lf 10256777044238822162438) (lf 855785096552530070) (lf 140202699612375) (lf 3260743)) (node (lf 14966546575) (lf 55530236715013) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 15906513101) (lf 2056379)) (node (node (lf 7674566190327676371080) (lf 125357748158536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 401449) (lf 1605780) (lf 3391773)) (node (lf 118209782145159) (lf 1116994424628740248) (lf 141302345490593) (lf 3359063)) (node (lf 1008894837687255184) (lf 47833655336967) (lf 1941739) (lf 10939924496))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609442) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 16644833376) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1794139) (lf 3244331)) (node (lf 828746454143238280) (lf 1423169371576303644) (lf 13134568224772871192612) (lf 3440993)) (node (lf 55528894341157) (lf 8486466157489772093634) (lf 7449927727) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 1044949476249747652) (lf 202317522141232)) (node (node (lf 110511187435657) (lf 109963377180726) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693858444) (lf 5436416017) (lf 3252619)) (node (lf 12147990677) (lf 1499191) (lf 69825498701911) (lf 3408193)) (node (lf 87971467575436) (lf 1597507) (lf 131407277777063) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427527) (lf 1794243) (lf 141303956185273)) (node (node (lf 9731956871) (lf 15302418532) (lf 9731956871) (lf 9731956871)) (lf 16040583343) (lf 5839151123) (lf 3391763)) (node (lf 10268893319) (lf 101717107974313) (lf 14967038159) (lf 3408201)) (node (lf 999903581619568782) (lf 125907840344261) (lf 136904835899561) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1925283) (lf 13356032135) (lf 13356032135)) (lf 128105521160357) (lf 15906480269) (lf 17181917420)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 1540282755446358086) (lf 3211559)) (node (lf 1261021641035644936) (lf 483379) (lf 140752589668512) (lf 3490135)) (node (lf 417827) (lf 98531217785703672605851654) (lf 1941613) (lf 9664225296))) (node (node (node (lf 40134926016521) (lf 16644374568) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 14966972615) (lf 140204578824415)) (node (node (lf 29139004497941) (lf 15772450916) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 1270064576834273307) (lf 4228309039) (lf 130307766132901) (lf 3539297)) (node (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 69826438094895) (lf 13087473688))))) (node (node (node (node (node (lf 548871) (lf 126454038577176) (lf 548871) (lf 548871)) (lf 125906229469349) (lf 12101424440460528091144) (lf 140203773255855)) (node (node (lf 110510650499207) (lf 109963242962996) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 16040714383) (lf 1153061708313116862)) (node (node (lf 99516071190675) (lf 139653412798566) (lf 99516071190675) (lf 99516071190675)) (lf 3557072917) (lf 1126021967331868826) (lf 3359031)) (node (lf 981886983818403986) (lf 11732696719070832541742) (lf 1044961022799544484) (lf 3539301))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 1044949476249731208) (lf 811091)) (node (node (lf 86321394720901) (lf 12214689846) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 123709085556937) (lf 3416479)) (node (lf 47830433718291) (lf 1396149973036613654) (lf 123710025195735) (lf 3547567)) (node (lf 12819112091) (lf 1614019) (lf 1071984270166999206) (lf 3482023))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 5436448781) (lf 140754200363192)) (node (node (lf 13892706439) (lf 1597547) (lf 13892706439) (lf 13892706439)) (lf 3288719401) (lf 14698602707) (lf 3375385)) (node (lf 118209782161559) (lf 136901614297241) (lf 53332690051153) (lf 3162443)) (node (lf 15100813469) (lf 13758931077) (lf 1049465172316979368) (lf 3441023))) (node (node (node (lf 22541666164743) (lf 98967321215016) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 7449747535) (lf 2089087)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 122609976631495) (lf 3408169)) (node (lf 101715094462613) (lf 16845856923) (lf 6913040483) (lf 3293533)) (node (lf 1859747) (lf 127008023060679) (lf 15906676909) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 1477224663142137864) (lf 7449976913)) (node (node (lf 84122371432581) (lf 126455917625396) (lf 84122371432581) (lf 84122371432581)) (lf 368677) (lf 5436465225) (lf 141304358969569)) (node (node (lf 86321931657349) (lf 17047576702) (lf 86321931657349) (lf 86321931657349)) (lf 99517816152213) (lf 1567305453124927516) (lf 3506487)) (node (lf 6241361933) (lf 12819292335) (lf 61029808136231) (lf 3457383))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 745539) (lf 2056419)) (node (node (lf 95118293049477) (lf 13422362691) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1008921229322191048) (lf 3383707)) (node (lf 47832446984211) (lf 105015777091735) (lf 15101321431) (lf 3342661)) (node (lf 12819062935) (lf 1613893) (lf 136904835916005) (lf 3391859))) (node (node (node (lf 10134560903) (lf 15301640227) (lf 10134560903) (lf 10134560903)) (lf 1333091880732508168) (lf 6241755149) (lf 8255135803)) (node (node (lf 10035389090457605750792) (lf 17047249022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288703017) (lf 1720468) (lf 3490073)) (node (lf 12282159239) (lf 136901614182553) (lf 193520556818512) (lf 3293515)) (node (lf 88521223381137) (lf 47834058006599) (lf 909419) (lf 83572547584016))) (node (node (node (lf 22541129293829) (lf 109962437656616) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034107016) (lf 7449862223) (lf 1720444884832075870)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 118211594469526) (lf 3522857)) (node (lf 6789122479188201341064) (lf 434221) (lf 59930162274341) (lf 3318163)) (node (lf 29139809902597) (lf 118211393151111) (lf 1957999) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 128106595147913) (lf 202317522370640)) (node (node (lf 110511187370117) (lf 139650057355316) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 6510223437) (lf 3187075)) (node (lf 12147957909) (lf 828761849185206420) (lf 53332690034775) (lf 3277119)) (node (lf 720662262378037388) (lf 1144019321196298414) (lf 1612349146650951718) (lf 3342701))) (node (node (node (lf 11074183301) (lf 12214255651) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 1794253) (lf 1859763)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 1008921229187940496) (lf 3457297)) (node (lf 10268893331) (lf 828762948696850582) (lf 14967070935) (lf 3293511)) (node (lf 855771900466610318) (lf 11953832472922519257092) (lf 136904835915945) (lf 3252619))) (node (node (node (lf 13355835527) (lf 876579) (lf 13355835527) (lf 13355835527)) (lf 101716168335497) (lf 14027432077) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 126457259802696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 1761367) (lf 3178789)) (node (lf 7896026202252887867526) (lf 1116994424628641944) (lf 141302345375905) (lf 3408215)) (node (lf 1335331) (lf 56630687948871) (lf 1958123) (lf 92368640737296))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 14966989007) (lf 141304358985967)) (node (node (lf 15944596496403) (lf 139653010145376) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 6376104027) (lf 3260715)) (node (lf 828750302635278472) (lf 1564735) (lf 1603336999258325028) (lf 3473761)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 8523735119) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 936859236700815496) (lf 202317387923504)) (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 6510223377) (lf 3260675)) (node (lf 12147925125) (lf 34638307581975) (lf 69825498701903) (lf 3440961)) (node (lf 86321998758028) (lf 565315) (lf 128108608413863) (lf 3375473))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 1053962173398220994) (lf 17181909224)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 6107586579) (lf 3178773)) (node (lf 12282175639) (lf 101717107974297) (lf 17114587351) (lf 3424585)) (node (lf 999903581619536014) (lf 15369576645) (lf 128108474212521) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 2031651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447385737) (lf 1062963875027648652) (lf 17181917420)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 97318457409704) (lf 1540282755446358038) (lf 3227943)) (node (lf 153933305790484) (lf 12819325107) (lf 1153045214564843680) (lf 3539287)) (node (lf 811043) (lf 98531217821735768159698950) (lf 7315693645) (lf 13087408144))) (node (node (node (lf 40134926082057) (lf 139649252048936) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 16040714439) (lf 140204578824383)) (node (node (lf 29138736029701) (lf 16644866148) (lf 29138736029701) (lf 29138736029701)) (lf 6863008549520194945170) (lf 16846151899) (lf 3391797)) (node (lf 1270064576834265106) (lf 8523341879) (lf 128108474179749) (lf 3375461)) (node (lf 99517413531813) (lf 1646665) (lf 110621361574202983892762670) (lf 109961363914776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 12101424440460528091144) (lf 1144045712696983726)) (node (node (lf 92919001325703) (lf 117659824472116) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 8781650092566125265038) (lf 1148555359906676926)) (node (node (lf 10268876947) (lf 2031723) (lf 10268876947) (lf 10268876947)) (lf 1387137825643986964) (lf 53332555816989) (lf 3408183)) (node (lf 1286173) (lf 12819325111) (lf 1062975421309026468) (lf 3359079))) (node (node (node (lf 4630814725) (lf 10469859356) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 630851) (lf 811059)) (node (node (lf 95117487743109) (lf 15772074038) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 114912724066449) (lf 3449251)) (node (lf 30238247673863) (lf 105015777091763) (lf 15101321435) (lf 3178821)) (node (lf 14966595739) (lf 1630403) (lf 1044962122311188646) (lf 3506545))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 10920688686960707141640) (lf 6241755205) (lf 2056315)) (node (node (lf 13892968591) (lf 2031683) (lf 13892968591) (lf 13892968591)) (lf 3288719377) (lf 14430134419) (lf 3408153)) (node (lf 12282159251) (lf 101716973658265) (lf 1585320401457348688) (lf 3195211)) (node (lf 10805780625) (lf 15369543813) (lf 1117020816129196200) (lf 3473791))) (node (node (node (lf 40133852209159) (lf 100066832859176) (lf 40133852209159) (lf 40133852209159)) (lf 8560081976655523119240) (lf 6375989319) (lf 69827243663455)) (node (node (lf 12013707411) (lf 16644751446) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 118211661586583) (lf 3424553)) (node (lf 101715094462601) (lf 1126004372998078618) (lf 15504023779) (lf 3342685)) (node (lf 1351717) (lf 118210990497927) (lf 130307497500845) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 8412490009117514285188) (lf 114912455614661) (lf 7449976881)) (node (node (lf 92918464454789) (lf 12080472116) (lf 92918464454789) (lf 92918464454789)) (lf 892973) (lf 6510223439) (lf 17249018081)) (node (node (lf 10537345173) (lf 17047683198) (lf 10537345173) (lf 10537345173)) (lf 101716973625493) (lf 1567303803656044572) (lf 3522871)) (node (lf 10478164980977407000588) (lf 140200551833775) (lf 1612349146651181126) (lf 3506535))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 12175328519692063703106) (lf 2056403)) (node (node (lf 112710479093893) (lf 13423370312) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 941365585509941392) (lf 3178761)) (node (lf 47832446984199) (lf 101717107859607) (lf 15101321423) (lf 3211591)) (node (lf 14966546583) (lf 55530505183301) (lf 128108608659657) (lf 3473779))) (node (node (node (lf 11208302727) (lf 15302156388) (lf 11208302727) (lf 11208302727)) (lf 1333091880732491784) (lf 7315496973) (lf 2089211)) (node (node (lf 10035389090457605734408) (lf 117661166649416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 401453) (lf 14094467220) (lf 3522841)) (node (lf 14429642887) (lf 833265998702641304) (lf 193520556802128) (lf 3342667)) (node (lf 123705863938201) (lf 56630151028807) (lf 876643) (lf 85771570872336))) (node (node (node (lf 40133315338245) (lf 117659019165736) (lf 40133315338245) (lf 40133315338245)) (lf 385069) (lf 7449731087) (lf 1720444884832075838)) (node (node (lf 14161240211) (lf 15033262176) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 122060220711062) (lf 3162411)) (node (lf 720660063086346376) (lf 434205) (lf 1603340847750594628) (lf 3375457)) (node (lf 55528894308389) (lf 127007486173319) (lf 8523735143) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 114912455598217) (lf 202317522370608)) (node (node (lf 110512261111941) (lf 12214362166) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 6510223433) (lf 3195139)) (node (lf 99516339626117) (lf 99517749035156) (lf 69825498701915) (lf 3350935)) (node (lf 720662262378037388) (lf 516145) (lf 13208364209366475784230) (lf 3211631))) (node (node (node (lf 13221666949) (lf 12215148598) (lf 13221666949) (lf 13221666949)) (lf 100617059360903) (lf 1695939) (lf 1728691)) (node (node (lf 918828892453707908) (lf 15033983072) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 1728595) (lf 3490065)) (node (lf 100615582834835) (lf 855785096552431766) (lf 17114587355) (lf 3342663)) (node (lf 999887088542466190) (lf 11953940561512599404548) (lf 128108608430249) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1925155) (lf 11208417415) (lf 11208417415)) (lf 128104447402121) (lf 15906480325) (lf 17114816699)) (node (node (lf 7674638256168252850316) (lf 13422649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 401425) (lf 52232641470535) (lf 3227941)) (node (lf 1253401) (lf 1116994424494424216) (lf 140752589668560) (lf 3424599)) (node (lf 303139) (lf 56630687883271) (lf 1925347) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 11275165736) (lf 22541666230281) (lf 22541666230281)) (lf 1417379) (lf 16040730831) (lf 141304358887647)) (node (node (lf 29138736029715) (lf 126459138850916) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 6241869907) (lf 3309867)) (node (lf 828750302635262088) (lf 4228341815) (lf 1603340847750348836) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 8486430125394151096454) (lf 8523735087) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 8560226109437932765320) (lf 1007715)) (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 123709085573321) (lf 3293443)) (node (lf 6641530511650192507012) (lf 1396149973036711974) (lf 69825364451415) (lf 3473729)) (node (lf 87971467526284) (lf 581699) (lf 127008828350631) (lf 3408241))) (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 6715398561535624495238) (lf 1679437) (lf 140754200363192)) (node (node (lf 11745239183) (lf 15436636262) (lf 11745239183) (lf 11745239183)) (lf 8781505959783715618958) (lf 1761491) (lf 3277077)) (node (lf 14429659287) (lf 136901614297269) (lf 17114587343) (lf 3457353)) (node (lf 999903581216882830) (lf 13490495621) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 1122313) (lf 2031779) (lf 1122313) (lf 1122313)) (lf 128105521225897) (lf 1695823) (lf 2097402)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 97318457409680) (lf 1540278906820018198) (lf 3309863)) (node (lf 1261021641035644936) (lf 12819325083) (lf 1153045214564843680) (lf 3359067)) (node (lf 1351843) (lf 118211393167559) (lf 7315693613) (lf 109960827043856))) (node (node (node (lf 79791760605864921497911300) (lf 100067638165556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925295) (lf 13893165199) (lf 1153061709118554334)) (node (node (lf 10182728842672787832836) (lf 139653278580836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1482805) (lf 14967070875) (lf 3473717)) (node (lf 10537361555) (lf 8523341871) (lf 130307497435301) (lf 3391845)) (node (lf 95119098552453) (lf 40136939708425) (lf 140203773452495) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 15771828248) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 1477220814650114056) (lf 1076488969238724782)) (node (node (lf 110511187370119) (lf 123157382692916) (lf 110511187370119) (lf 110511187370119)) (lf 401453) (lf 1712209) (lf 17249067257)) (node (node (lf 10537312403) (lf 2031851) (lf 10537312403) (lf 10537312403)) (lf 101716973740197) (lf 53332555702301) (lf 3424567)) (node (lf 1946329101) (lf 140200551866551) (lf 1062977070777794724) (lf 3408231))) (node (node (node (lf 9463472261) (lf 16644276252) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 745549) (lf 679987)) (node (node (lf 95118293082253) (lf 16644489270) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 123709085556881) (lf 3514795)) (node (lf 47830433718279) (lf 101717107957927) (lf 123710025162959) (lf 3227973)) (node (lf 14966595735) (lf 1728707) (lf 1071984270166769830) (lf 3539313))) (node (node (node (lf 4765048839) (lf 15033172003) (lf 4765048839) (lf 4765048839)) (lf 1333091880732508196) (lf 7315497029) (lf 8523833435)) (node (node (lf 927837190414786694) (lf 2031811) (lf 927837190414786694) (lf 927837190414786694)) (lf 401455) (lf 14161584277) (lf 3424537)) (node (lf 14429642899) (lf 136901614280873) (lf 193520556818524) (lf 3244363)) (node (lf 15100813465) (lf 8412634141899923931268) (lf 1117020815994978472) (lf 3506559))) (node (node (node (lf 40134925950983) (lf 11274838056) (lf 40134925950983) (lf 40134925950983)) (lf 8560118005452542083208) (lf 7449731143) (lf 69827243663423)) (node (node (lf 14161191059) (lf 139652339056726) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 122060220809414) (lf 3457321)) (node (lf 101715631349909) (lf 483381) (lf 8634112179769926238370) (lf 3211615)) (node (lf 29140078370853) (lf 127007083520135) (lf 15906480301) (lf 16644177936)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 128106595147973) (lf 7449747505)) (node (node (lf 110510650499205) (lf 15772057652) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 53331750395977) (lf 141304291852512)) (node (lf 99516071190661) (lf 101167217918116) (lf 1567305453124812828) (lf 3277117)) (node (lf 88521223397525) (lf 17114325175) (lf 1612349146651181094) (lf 3539303))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 1695949) (lf 2056371)) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 1008921229322190992) (lf 3211535)) (node (lf 10256632912558071889926) (lf 855785096552530086) (lf 17114603743) (lf 3227975)) (node (lf 12819062927) (lf 42336097181701) (lf 128108608659625) (lf 3506547))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 101716168335525) (lf 14027432133) (lf 2056411)) (node (node (lf 6493974569610265067656) (lf 123158724870216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 14094467220) (lf 3293467)) (node (lf 14429905047) (lf 1116994424628740264) (lf 141302345490641) (lf 3359055)) (node (lf 123705863938193) (lf 56630687899719) (lf 1007723) (lf 9663963152))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 368675) (lf 100949364644900102929432590) (lf 1720444884831944766)) (node (node (lf 7748434236364146507923) (lf 15772418144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 999917328870719638) (lf 3195179)) (node (lf 828750302635278484) (lf 368669) (lf 1603340847750594596) (lf 3408225)) (node (lf 55528088969221) (lf 127008023044231) (lf 7449927759) (lf 10939990040)))) (node (node (node (node (lf 873787397950718084) (lf 10469531676) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 128106595131529) (lf 1657385143260282928)) (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 53331750363153) (lf 3227907)) (node (lf 10537312389) (lf 101167217803412) (lf 53332690001999) (lf 3375425)) (node (lf 87971467575444) (lf 21475344432) (lf 131407277777095) (lf 3285391))) (node (node (node (lf 13221798021) (lf 548899) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 1794255) (lf 137454121795762)) (node (node (lf 1216014783430647814) (lf 15301640259) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452263) (lf 6107619411) (lf 3522833)) (node (lf 118207768879251) (lf 855784546461073558) (lf 140202699579599) (lf 3375433)) (node (lf 999903581619568790) (lf 13758963909) (lf 136904835899593) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1335403) (lf 13355901063) (lf 13355901063)) (lf 101716168319113) (lf 13758931085) (lf 17249034477)) (node (node (lf 7674638256168252850312) (lf 16644636744) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 52232641372183) (lf 3309861)) (node (lf 13745439023113) (lf 516155) (lf 123709957996704) (lf 3473751)) (node (lf 319523) (lf 98530627489893313900199942) (lf 2056427) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 15771959336) (lf 40133852274697) (lf 40133852274697)) (lf 1532077) (lf 14027448463) (lf 141304358887615)) (node (node (lf 15944596496389) (lf 15301697636) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 8255152219) (lf 3326251)) (node (lf 50029725442067) (lf 8523341883) (lf 130307766132933) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 8486466154191170060422) (lf 69826438291503) (lf 10201096216)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 1044945627757707400) (lf 1007699)) (node (node (lf 7379454317793767399558) (lf 125356540198966) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4228259887) (lf 114912858284177) (lf 3326211)) (node (lf 1237015) (lf 1396149973036711958) (lf 69825364418639) (lf 3506497)) (node (lf 10805797015) (lf 680003) (lf 131407143297191) (lf 3441009))) (node (node (node (lf 2617319431) (lf 13422362659) (lf 2617319431) (lf 2617319431)) (lf 8486285992611741450374) (lf 5436448837) (lf 17181909176)) (node (node (lf 13892722831) (lf 876611) (lf 13892722831) (lf 13892722831)) (lf 1450033) (lf 1794259) (lf 3211543)) (node (lf 100615582834823) (lf 101717107875993) (lf 9371954918371161194702) (lf 3490121)) (node (lf 10805813401) (lf 125907571875973) (lf 1117020816129425608) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 17046683683) (lf 13745036271623) (lf 13745036271623)) (lf 128105521160329) (lf 5436465223) (lf 2048236)) (node (node (lf 82814444134824463330082835) (lf 126458199326806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318457376912) (lf 1540282755446259734) (lf 3326247)) (node (lf 153933305790472) (lf 16845889723) (lf 140752589553824) (lf 3178845)) (node (lf 1368227) (lf 127007486189767) (lf 13429720636300764741676) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 12080144436) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 16040845519) (lf 1153061709118554302)) (node (node (lf 10182836931262867980292) (lf 15435915366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3557187621) (lf 14698569883) (lf 3506485)) (node (lf 12550643867) (lf 69823216705591) (lf 1062977070778040516) (lf 3457381)) (node (lf 125905692598437) (lf 44535120437257) (lf 140203773452463) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dc2487c3cf09b1 0x244e36389118f6a 0xc5a48ac2ef0661 0x19ba48bc1150402) (w 0x1eec3be49198c3e 0x137a48dc79d0efb 0x247636186ab0ea2 0x14dc273491f82be)) (q (w 0x248e3df87509243 0x1efc38149258e6e 0x56c18f86c3124f 0x1bc002492985ca) (w 0x85418e492b80c6 0x1bc40fb82710702 0x1a5c34986990da6 0x168a496c0050d22))) (q (q (w 0x17b4336492f8c66 0x24ce49186c29263 0x1dc0af893589b6 0x24e6310831e926f) (w 0x1f0c385893b8cde 0x1d543ac86a50d4e 0x14b4292843a927b 0x250631384da927f)) (q (w 0x132c01a8107002d 0x18b426549438992 0x251e172831e928b 0x13a24a4c64d0cb1) (w 0x1efc3de494b827a 0x149c1ee84ec929b 0x46c1de84cc929f 0x60a4a9c62d12a3)))) (q (q (q (w 0x25224aac2f705ea 0xd1c32049578d0e 0x256e2b1858c92b3 0x132a368c7bb0da1) (w 0x1ee43a2495d8226 0x2586326865c92bf 0x1ef44b1c7bf0ed9 0x18a24b3c54b12cb)) (q (w 0x21e23d4c6ab0f52 0x5b24b4c3450692 0x1a1c31d496b838e 0x23c44b7c5b112db) (w 0x25c647588f3119e 0x25ce25e853b09d1 0x25d63c587a30ead 0x190a4bbc38f0669))) (q (q (w 0xe3c19849798b7a 0x20042db880892f7 0x16ec2bf497d8ff6 0x258e4b1875092ff) (w 0x1aac37c498189b2 0x1dd63bb87749307 0x261e2a589858e3e 0xc124c4c7750a91)) (q (w 0x13aa351c6a30df6 0x14ac274498b87c6 0x263e30f866a931b 0xedc264499189b2) (w 0x218c1a588909327 0xf94276496992d2 0x265e1bd866e932b 0x16a4ccc34712f1))))) (q (q (q (q (w 0x1efc38b499b8466 0x267e3448960933b 0x1c5a097c6bf025d 0xe5c18e86bf924e) (w 0x209c1a588109343 0x26961db84d09347 0x197a4d3c7030639 0x19ac1c149a98bb2)) (q (w 0x1e6a4d5c62105ce 0x26be3c289ad8f7e 0x22424d8c5bd0c81 0x1afc1cb49b38226) (w 0x26de0898892936b 0x1d2a4dcc76d0a95 0x9c421686f50ed6 0x26f611783329377))) (q (q (w 0x26fe08482f30621 0x26424e0c109002d 0x5a234c46908da 0x1a8437b446d87ca) (w 0x12f426546f784e2 0x270e48c84d89323 0xe5a4e2c6510501 0x14ec4a549c786e6)) (q (w 0x272617783109297 0x272e20f844f0841 0x1bea4e6c28f0501 0x231c00b49cf8f76) (w 0xf9427548c790ba 0x274e08384d093a3 0xa024eac2e30609 0x26743de4387870e)))) (q (q (q (w 0x18f24ebc397133b 0xd1c31e49d98d0e 0x11b61d2846c93b7 0x99a4eec63509d5) (w 0x19824efc1dd03be 0x71c2ac49e18bb2 0x27960e6816c93c7 0x1e124f3c52f0375)) (q (w 0x191c33749e98f7e 0x27b631a833293d7 0x9c24f7c64f0a05 0x26b43de46f58dea) (w 0x27c63388619135b 0x16d44f9c23304d1 0x27de48c84da93eb 0x27e635587510f7a))) (q (q (w 0x77c0f083331069 0xfa41ef88cc93f7 0x1aac381832093fb 0x28061b6888293ff) (w 0x2702501c53b11b1 0x42450049c18236 0x132c2648035002e 0xfcc25e89431036)) (q (w 0x280602c81df074a 0x10ea502c36d1109 0x281e26584bf134a 0x77c5028a099382) (w 0x45c2684a0591c6 0x130421d8017076e 0x2074505c943097e 0xe945034a0d940a)))))) (q (q (q (q (q (w 0x4440828016940f 0x281e1d28a07141f 0x2682508c09902d9 0x239c4d0c37b05a2) (w 0x1742114a138d0e 0x12f42744a15890e 0x12f450784ca942f 0x1fcc19e87f4941f)) (q (w 0xd0c1a4887c9433 0x14444cb4a199432 0xc7408f862109d2 0x1aac38187bd0646) (w 0x286e1bd83970e2e 0x1fca50ec37b0639 0x42c0ba4a1f86da 0x1b943da871a9443))) (q (q (w 0x289627e853e9447 0x289e0dd81b308f2 0x1640ef83df140d 0x28a61dd8582940f) (w 0x2822515c4bf0875 0x1fac50f8a0983be 0x77c1d283df1416 0x5a516c80700b2)) (q (w 0x132c274803501c2 0x12542a64a2f8992 0xe9431689429463 0x287c3f5805903be) (w 0xfcc25e89429467 0x28d602c81df074a 0x166c51bc34d0c81 0xeac2004a398486)))) (q (q (q (w 0x125435584d10e6e 0x136400b8751022e 0x202c25a84c10a32 0xca419386850c6e) (w 0x77c1e483a51472 0x1fec2ce859f00b2 0x11e4519859b0c82 0x1fac51a83e90ffa)) (q (w 0x270a2cfca2d143e 0x1a9435387c30eb2 0x146418e87070e16 0x1a1c40546a586f6) (w 0x8c43fa82e50d4a 0xfa43fe859f0fe2 0x1fcc50f87eb146a 0x18ec51682130792))) (q (q (w 0x12f450d459f8b36 0x16410983a507e6 0x1d563da87549437 0x28ce26c8a1f8f86) (w 0x1a943108627132e 0xb4450d46a58a32 0x202c35287fd07d2 0xd1c50c87f112da)) (q (w 0xf24320859f05fa 0x167e516859b0426 0x1dc450dc7b50e75 0x28e62a58409145b) (w 0x1c1a51dc64d0cf9 0x28f63e187078f6a 0x1f2a51fc66f063a 0x1ecc34b4a4180f2))))) (q (q (q (q (w 0x1b92521c0050de2 0x291e3cf8a458f6a 0x1a12524c7750a95 0xbbc1894a4b8c5e) (w 0x293e28c84d8949b 0x15fa528c1810a05 0xdec1cb4a538bc2 0x295e172831c94ab)) (q (w 0x15ca52cc1c10375 0xd741c94a5b83da 0x1a7a0dac1bb036a 0xbcc07743938d42) (w 0x1a8617a86368d3f 0x1c2c3acc7770eb1 0x297e0f6824694bb 0x295a530c2f50501))) (q (q (w 0x193c31b4a6386f6 0x299e24a854a94cb 0x151a4c0c9810a8d 0x166c31d4a6992c6) (w 0x29b6168839694d7 0xc82537c6550501 0xb9426f8a5d94ba 0x1ddc39f4a718252)) (q (w 0x102453ac6e914e7 0xb4424a8a778496 0x1b3635486cc94f3 0x47c0af4a7b82c2) (w 0x29fe24d854a94fb 0x2a0634c86970009 0x29e24d3c6ab134d 0x5fc0db4a8380f6)))) (q (q (q (w 0x22641bd8a6c950b 0x1d40af4a8790d6 0x2a2e03d84069513 0x206a546c11f02b5) (w 0xcc2547c81100f6 0x2a460ef823714c2 0x1b92549c2ef061d 0x1aa437546e59222)) (q (w 0x1c36354870c8dd7 0xbcc00b4911863a 0x2a5e1168280952b 0x1ec54cc4950811) (w 0x1aa635487009537 0x2932380ca4304e1 0x28b42a64a43867a 0x2a7e24a8400953b))) (q (q (w 0xc72378c6f104e1 0xdcc3424aa18c4a 0x1d1e3a3842c9547 0xc5c18882011529) (w 0x1e863d187a0952b 0x153430d8aa58ee6 0x2a7654e8a98954f 0x28b42004aa9892a)) (q (w 0x2ab634388fc9557 0x2abe329853514a1 0x1bee37d87bb0d89 0xc42558c2d114bd) (w 0x26d450e4ab38066 0x1cf255bc37b156b 0x2ae6364873d8f46 0x18dc1b0835b0379))))))) (q (q (q (q (q (q (w 0x3ac17d435b8ca2 0x2aee55c816081d7 0x1ef450e8621132d 0x1db455ec6ab0e06) (w 0x126c3ee4abf8a96 0x28c0ce4ac1892a 0x2b1654188649587 0xe5a563c33d1525)) (q (w 0x2aec54c4ac98e36 0x244c2a64acb80f6 0x1a5c4954acd82c2 0xcf448a46978d32) (w 0x24ae2f185808d33 0x19ba496c1eb1259 0x2b4650e8acf8c42 0x1a4634986910009))) (q (q (w 0x1be2349c1ed1259 0x1e8c373492d9246 0x1372569c6c90dcf 0x4a41728a5d94ba) (w 0x2b5e08f84de95ab 0x2b6608f83730d31 0x57a537c5d714dd 0x1ed43634adb824a)) (q (w 0x56c56ec71b0d8f 0x3c40ad4adf872e 0x1a944144ae1823e 0x17453e4ae3902a) (w 0x2b9e326867e95cb 0x1f741b68a591035 0x296623e83df08f2 0x2ba60b086fb0609)))) (q (q (q (w 0x3ec575c07102c1 0xdfc165869295db 0x92c1248121024a 0x1c0c3748321063a) (w 0x1cdc39f86ab0d4e 0x239c172807b1532 0x21b444d8885119a 0x1a4e457884311c2)) (q (w 0x293c26f8ad91231 0x1a9e28c87510f7a 0x35a39fc05d02bd 0x1b0c0e081b515ca) (w 0xb54355881d0fbe 0x8b4381836d057e 0xb943498a57156e 0x226c23e847106f6))) (q (q (w 0xf241d283f3110a 0x146428880590426 0xe9425e8a2e8d27 0x2072517c05903be) (w 0xf7c5064a05940a 0xe9451788e30d26 0x1444343805903be 0x283446646938a32)) (q (w 0x238c4368a8313fa 0x84c0ef83c9074a 0xcb450b89fd80b2 0x2836118859b0c82) (w 0x2b664368a831199 0x144428c8a0d0d25 0xdcc24d8a588d27 0x1c5c3b683970a96))))) (q (q (q (q (w 0x63c071818294b3 0x6ec0de835b0996 0x1aac3a88a4f096a 0x2a0c168888314b2) (w 0x11e423e84370792 0x12d44a1881086b7 0x1aac3a88a4f06da 0x21ac24a854b0eda)) (q (w 0xfcc1e4835b10c6 0x152a1adc3a509a6 0xeac52cc4951556 0x11e42718a010992) (w 0xf241ad8a0d15b2 0x167402c821303be 0x8c42cf8a6b0d26 0x166c3208329065a))) (q (q (w 0x193c4c9843a86b7 0x121c21144e38c6e 0x1db4014854b1403 0x1d441db86ab09a2) (w 0x1304527843b002e 0x21dc27184b5097e 0x152a506c3c9074a 0x13440788161142a)) (q (w 0x138a50ac76d0d86 0x2ac44474a2b9456 0xedc1dd8a2b11f2 0x138a50ac6e1142a) (w 0x293c25a86370bae 0x283450a86ab0ea2 0xd6c1f183df13fa 0xe941188641064e)))) (q (q (q (w 0x16410981df0792 0x29ac349859d0b36 0x1a94471435b8b3e 0x183c2a544e3914a) (w 0x27f61b6887c8b3b 0x28141e48ae30d4a 0xf8c1ef84e31416 0x84c0ef83c9074a)) (q (w 0x2afa271c68700b2 0x205440d8a05892a 0xdb424a8882941b 0x1a4c50689fd157e) (w 0x281444d49fd8426 0x27f44a184bd119a 0x16410981df074a 0x250a4fec4e30d26))) (q (q (w 0xdb45278815096a 0x152c3b686ab0ea2 0x1a9443e8899092a 0xf241d284e313fa) (w 0x1a4c02c821303be 0xd6e2cf8a6b06b6 0x28d4271c36d1051 0x29c447383e307d2)) (q (w 0x20a2349c2130792 0x2b5425a836d1286 0x1a4c2888a2f11ce 0x77c1e483a51152) (w 0x1a1c44980590426 0x1a4e2cf8a6b06b6 0x23641ef8a0b09c5 0x1a4c118887b1506)))))) (q (q (q (q (q (w 0xe941ad88931216 0x16410981df0792 0xd6e53586870b3e 0x1a4e0ef83471529) (w 0x23644a1c3df1411 0x242c349887b1506 0x270434382130792 0x1a4e1d281df00b2)) (q (w 0x250e02c83a51285 0x27f61d2899107e5 0x1c5c39b8a8b150d 0xeac52787510d56) (w 0xcf426584d1096a 0x77c02c89c10c82 0x84c1218ad9074a 0x272411e46ab8792))) (q (q (w 0xfa4355475183be 0x27042cd894313fa 0x1a4c1d281df00b2 0x1aae2cf8a6b06b6) (w 0x8f4502c33d0c81 0x77c12186ab04fa 0x1aae1ad859b00b2 0x2b143b687bf0d4d)) (q (w 0x2b6428c8abf0a96 0x21ac4fe849507d2 0x84c1e488771286 0xe940ef80591382) (w 0xd6c34986ab12b2 0xd6e2cf859b14d6 0x160a2cfc76d0a8d 0x189c26e4693878a)))) (q (q (q (w 0x1aae1c786848d4f 0x65a43bc0fb02c1 0x258c2a5494382fa 0x2ae40af4a0989be) (w 0x28364b18a4e9417 0x21ea50ac3c509a1 0x18da515c86d0a32 0x3ba517c4c105ee)) (q (w 0x2a0e0838a3582fa 0x1de254ac4c105ee 0x283c4424a7b94f6 0xd2434388930d4a) (w 0x84c320863b1432 0x1641d283c903be 0x2aae1ad81550b36 0xe5c4c2c9850a99))) (q (q (w 0x2afe04580d09573 0x166c562c3430c81 0x114c2554ad586b6 0x1b82229c0d7019e) (w 0x1c0e3818ad98f7e 0x1641d281df141d 0x1a944364a0f86b6 0xd2c3204ae390ca)) (q (w 0x2bbe1ad859b15cb 0x1f5c578c1c501ad 0x226453c805d00f2 0x284c31d4af38d4a) (w 0xf24579889b05ca 0x2b8c155847d08e2 0x77c1098aef047a 0x2aac1ad859b0792))))) (q (q (q (q (w 0xe9450783f315aa 0x13042654a1380b2 0x1e457887e89557 0x21ec1558a7900ba) (w 0x1a1c46c8aef047a 0xd6c1e481df0426 0xfcc23e847115aa 0x284c31d8059074a)) (q (w 0x281a507c59b141e 0x19041a5823d04fa 0x166c02c81df141e 0x18da13ecad506b6) (w 0x1d9a1adc36306c2 0x1d9e290842d12be 0x18524afc3490c81 0xc8a503c66b135a))) (q (q (w 0x18f235fc3970d7e 0x14ac2ab4a0f867a 0x2b5634688f29427 0x285a571ca6b04fa) (w 0xeac2684aef8a56 0x2bce2ec861495e3 0x91a57aca470495 0x1a1c5714af78dd6)) (q (w 0x12f42664a6b94d6 0x2be63df877a95c7 0x2bee1a1813b0661 0xc1457ec6250add) (w 0x92c569816095ff 0x1ec1254b0180f6 0x2c16311858c9607 0xa3c1874b0789ba)))) (q (q (q (w 0x2c26148865b0c5e 0x35a585c4990811 0x17b43354b0d817a 0x2be657c87bc961f) (w 0x1692588c7b50f85 0x672589c5ab0aca 0x17fc1404b15814e 0x2c6629384e6962f)) (q (w 0x2ace1778ab3158d 0x52458dc4c509d5 0x2c7e25e84ea963b 0x2c8603d80750fb9) (w 0xc3a591c5b70c81 0x2c9613b82f1041a 0x2c9e02b80590665 0x2a4c0708033118d))) (q (q (w 0x1822594c2ef0622 0x188c2c84b2b88f6 0x27061d289c0965b 0x2cbe30a89af0b19) (w 0x1902598c5650b45 0x1ed43cf4b338b62 0x2cde3c48615166b 0x27b419882b3047d)) (q (w 0x1e6c30c4b398c6a 0x2cde59b858e9677 0x163259ec91b0c29 0x44c1894b3f8c3a) (w 0x2d0e251855e9683 0x1ef25a2c7770f01 0x176432d47bd9306 0x2c4658887889307)))))))) (q (q (q (q (q (q (q (w 0x24fa5a3c75709b1 0x1e2a447c881111e 0x2b643c2478b8f46 0x24fe0498a208f0b) (w 0x28862f583c90b51 0x17ac33e4ad98426 0x13ac2cd83329693 0x1dfe3d1877e9697)) (q (w 0x2d360b9802902dd 0x19025a7c02d09a1 0x44c1884b518b56 0x1cee59a873a96a7) (w 0x126459ac40b0c36 0x8dc1974b5580f2 0x2d6625a84dc96af 0x65a1b2c17f06c9))) (q (q (w 0xab44e64b5b82fe 0x273602785a4855b 0x102a5aec1130999 0x12642054b5f8756) (w 0x2d8e228855e96c3 0x13b21c9c3930009 0x1e42054b658a46 0x2da611d833296cf)) (q (w 0x6ea5b5c2d30fd1 0x2e406b4b6d817a 0xe1e1c6838696df 0xcba5b8c2090625) (w 0x19341c6867f056e 0x24541598332871b 0x26743384b7385de 0x186439d8408933b)))) (q (q (q (w 0x163a5bac4990bda 0x14a42744b778ac6 0x2dee39d861896f3 0x2df610983730669) (w 0x1a125bfc5ed0c29 0x1c8c3904b818bd6 0xcd415a81ba8e43 0x158c2c84b838716)) (q (w 0x191432f4b85879e 0x1f2a5c4c5d9170f 0x2fc2424b8b85a6 0x15d45a286ca971b) (w 0x2e3e0738636968b 0xcba5c8c6450c6d 0x2c443384b9380aa 0x1e263da8788972b))) (q (q (w 0x19623dac5110ab1 0x1c841cb4b978aee 0xbbc09d897a9733 0x196431585849737) (w 0xa041c48680973b 0xa4c1064b9f94de 0xbea5d0c1dd005e 0xe941fc42fb83c2)) (q (w 0x181e2e9860687f3 0xfc2302c5d30c09 0xe941fa43f1874a 0x159e1d4856687eb) (w 0xf1a1f9c3a507e5 0x77c11e43c78746 0x9060ef8240847b 0xfda11fc1df047d))))) (q (q (q (q (w 0x174c30443f7874a 0x17a62e885e88c13 0x82a106c1dd0419 0x774107420b83ba) (w 0x8460ee8210841f 0x2e6a075c36101d5 0x7741564b9b8676 0x2cae2e98b2a855b)) (q (w 0x88a2efc5c90bbd 0x75c113422383ae 0x8960eb8224844f 0xf5a1dac39b0769) (w 0xe741ed43d7873a 0xf661ce83d887b7 0xeca0fac1d503e9 0x172c2fd43b38736))) (q (q (w 0x7de0ea81f68bf7 0x27d20fcc1d503f1 0xcf455949f58112 0x2e8e1a089b09567) (w 0x2c925d2c68d0c7d 0x147c234427f84fe 0x2c961698b5488d3 0x124d5c2e51355)) (q (w 0x1a54002469d8d3a 0x1634d80048d2b 0x9c206fc6b901bd 0x1bbc138469b8dda) (w 0x9c637982708d73 0x10b2376c7430859 0x1d2421646ef8e8a 0x1d0e3a5842c8de7)))) (q (q (q (w 0x11ba216c74d0859 0x1d7427c446f8e9e 0x1d163d5862889f3 0x18a23a4c7b10c51) (w 0x1eb4314474b8f5e 0x11be3df846e8c53 0x37a27cc7bf09f1 0x1eec3a240df8f76)) (q (w 0x1ace3d186b28e8b 0x1b2a35ac7770d69 0x1c8c35b46cb8eee 0x1a6e3db869a8d6f) (w 0x1a52376c7b70dd9 0x1ee435c46958f72 0x1bbe3dc86ee8d73 0x1b6a36ac7b30da9))) (q (q (w 0x1ecc39346db8f66 0x1c9e3d9872e8e47 0x12397c7970e61 0x1e5c13840058f2e) (w 0x1bce3cb86f284e3 0x1b3a358c76b0d61 0x1dac39446cf8ed6 0x1cc63b587328e53)) (q (w 0x1da2399c76b0ec5 0x1dac34e474d8ed6 0x1d0e3b587428d3b 0x5a36fc7150dbd) (w 0xe9c00b4435886a 0xe8e1d18016874f 0x5a38ac839002d 0xe6400b474f9186)))))) (q (q (q (q (q (w 0xe961d280168733 0x5a1d4c3a9002d 0x10e400b44318862 0x1d7643480168873) (w 0x5a3b1c8b9002d 0x232c00b4769915a 0x1dde45880168ed7 0x5a3cbc897002d)) (q (w 0x1fe400b47a3917a 0x1eb645a80168f57 0x5a3d7c881002d 0x206400b47b18fb6) (w 0x5600a843a802f 0x10ea3d9c83d0875 0x4421d400b8016 0x10ee42c87b28023))) (q (q (w 0x3aa2b3c1e30acd 0x74c38a40eb83c2 0x1d3e42b874e8e2b 0xea21ccc83b0731) (w 0x20b43ae43a983c6 0x1d8e42687628ebb 0x1daa3b4c8410ed1 0x21143bb476b90c2)) (q (w 0x1e5e41a87968eef 0x1eaa3d1c8510f45 0x21243d647ab8fde 0x1ebe41887ae8f5b) (w 0x5a3d8c7d10f61 0x2a4419a4017901e 0x1ede0f68afe8f67 0xe9a3dcc1ed0ae9)))) (q (q (q (w 0x134426087bb877a 0x5446347bf8996 0x1f46483800b0022 0x1f6e09f81350745) (w 0x1fe609f8135118d 0xc7a40cc2310b49 0x20f63e488398e1a 0x132c42cc62d0cb9)) (q (w 0x99c147821090d3 0x8cc2da89f5051f 0x225e31783109103 0x222a456c3870661) (w 0x2a02458c883079e 0x136c26f84b907a2 0x22e62f6888a916b 0xe8a45ec2010625))) (q (q (w 0x13444ae88c38982 0x27d61d5856c9197 0x126c1268a470c35 0x13aa523c2d300ea) (w 0x2a6c46b4a91823e 0xc3a57fc3c907c6 0x9fc1788b558066 0x2e865d0819c84ff)) (q (w 0x12542054ba7862e 0x2eae14a85e89753 0x198432e82911389 0x85c10e8700938b) (w 0x2ebe3268680975b 0xc4401982950419 0x198432e862f061e 0xbc413f83109763))))) (q (q (q (q (w 0x2ece0908a8084ff 0x158c2f6821b0b1d 0x91c0f486f4976b 0x2ede1c0831b06fe) (w 0x10b24f5c51513d5 0x10b25dcc48d0926 0x152c30d851b0bb6 0x1a745db89eb1772)) (q (w 0x1bc03181210726 0x184a5ddc16102b6 0x18b42754bbd8bb6 0x2f0607b8160977f) (w 0x186a5e1c21b16ed 0x1c441c14bc59352 0x2f1e17883648e23 0x2f260af831b0495))) (q (q (w 0x2f2e2f585110cf9 0x2f3630c86690a95 0x2f3e2e485cb0c29 0x2f460eb81d5048d) (w 0x193c29984c314a1 0x2f5636687a697a7 0x2f2637586cd1791 0x18c090869d176d)) (q (w 0x1b345e4815b00de 0x1de43d38bcc976f 0x4c400286c097af 0x177a360c0430263) (w 0xe4a3c8c7430f22 0x10b25ecc06f00c6 0x186c30c85db0be6 0xbac090831e97b7)))) (q (q (q (w 0x86410a86f70726 0x93412581ef03d2 0x2f7e176831e97bb 0x2f645ee4be18242) (w 0x14542a34bdd97c2 0x2f9629d8bae97c7 0x1f425f3c9e10c35 0x79418a4be98a62)) (q (w 0x9c43874beb81e2 0x2e40dd437186e2 0x5845f5824c8e1f 0x2f6a5f5ca450d8e) (w 0x2f6e5ee89eb1772 0x2f8a002c0050d79 0xe4c5dc86bd8a0a 0x18c0378bbb01e6))) (q (q (w 0x2fb622b80b497c7 0x92c07980f70d81 0x1bac366816102be 0x2fbe08c84ca8d83) (w 0x14ec2734bf1897a 0x484079815a97e7 0x2f2434b86f097eb 0xe5c1ba83790d2f)) (q (w 0x1bac5e8872106de 0x16425fbc6cd17ea 0xf8420d4bf98436 0x51c08d83a297f7) (w 0x13ac26584c9029a 0x18542f6890107c6 0xe041bf86f70bba 0x12f4482885b10ba))))))) (q (q (q (q (q (q (w 0x1c343758bdc97fb 0x57c0928a8097ff 0x2fd45dd8be301ee 0x1d1c5ee870b0d96) (w 0x2ffc3e48493091a 0x24ea5f1c6bd1772 0x139c2758511023e 0x2ed448083e31803)) (q (w 0x1f245f186e1124e 0x235c42d8bff0f1e 0x241435e8bb9092a 0x1af45dc8bfd118a) (w 0x235c25e88c5120a 0x3c42654bfd892a 0xf8c6008bb71807 0x27a44a68bb51202))) (q (q (w 0x1de43b6870d0dd6 0x12f4462890510b6 0x2f245fa8bd8976f 0x2ee43d38bff0d9a) (w 0x235c5db86bd17fa 0x2314482885b092a 0x2f6657f84e6976f 0x10b42888bff0e82)) (q (w 0x216c35e854b179a 0x176c25e88c5120a 0x24042f988fb0c36 0x1a5a5e6c6190bda) (w 0x2ffc216469786fe 0x25345fa869713d6 0x2f343bc876d0d9a 0x17742ed85f50be6)))) (q (q (q (w 0x241442d861b0c32 0x2f6234bc8fb118a 0x2ed42a589010a22 0x1e944f48a1b0eea) (w 0x2edc34b879b0f3e 0x209a34bc4bd11f6 0x243434b84bd17de 0x2ede1ee89208d2f)) (q (w 0x139c071811b08d9 0x1f4429885030996 0x12f442e8bb71326 0xeac59a4bb78c9a) (w 0x46432f84cf0bb2 0x23144828bf6966b 0x2f663d38bc4979b 0x125459a8827179a))) (q (q (w 0x19345db88d700f6 0x1f4234bc4bd0d2e 0x53c27884e90a72 0xdbc1be86f71772) (w 0x216c390839706ae 0x132a59ac8c5120a 0x5441d48bcd8236 0x159c57f8b1d09d6)) (q (w 0x231a483c4bd120e 0xf7458e84eb02a2 0x18dc32789530fa2 0x209c59a8741120e) (w 0x125446b8bef1326 0x1a5c45382ef097a 0x14e429987d0920f 0x264c0a784e912a7))))) (q (q (q (q (w 0x1e9c5f34aff897a 0x2bfc46b807b0d82 0x241c5f888270d1e 0x231442d8541121a) (w 0x241e4728697114e 0x12545f5879f1789 0x19345db88d700f6 0x1a5c45382ef120e)) (q (w 0x3cc34e469791ca 0x158c2f6858c920f 0x2f9e2b5861a966b 0x12542058beb849a) (w 0x188418e4bf580f6 0x2c008876a97fb 0x23c06c4bff9216 0x20c5b74c018146))) (q (q (w 0x2e405380ce96df 0x17242e58612980b 0x76c2b7884a980f 0x4945d94c0983aa) (w 0x206c1f188229767 0x132c57084e89817 0x2b8625e854b0a22 0x24ea4cac14d1329)) (q (w 0x1db4386893b929a 0xb4434b4c0d8ef2 0x115c01883c68d2f 0x303e08c819d099e) (w 0x13b24e8c14d13a1 0x2dbc4634c118a72 0x5344634b6f9802 0xa843364c01828e)))) (q (q (q (w 0x3c40b04c13853e 0xc541778352982b 0x53c2754c17862e 0xa745fe8c129833) (w 0xf8c2734c1b853e 0xecc1c9872a983b 0x30861cd8023183f 0x285a611c38f175d)) (q (w 0x17342b74c25829e 0x30a63128590984f 0x30ae14f829d0645 0x30b60eb81d50491) (w 0x1642002c00501fd 0xa745bb40ff808a 0x11ac2c642a18542 0x10c07f446b88ca))) (q (q (w 0x30be312831e81ff 0x15b2618c43f0765 0x12243a34c338ac6 0x1d84079850c986b) (w 0x30de3a386f31502 0x197261cc14f066d 0x19aa61dc3150c5e 0x19ba2e7c5cf0b96)) (q (w 0x15b261ec3770c92 0xf8c2d04c3f8892 0x310e2b180fe9883 0x260a622c3ab15c5) (w 0x118c3354c478c9a 0x309a624c51b0a96 0x3740024c278b92 0x313601b83a29897)))))) (q (q (q (q (q (w 0x2b6a627c07b02c1 0x841244adb80c6 0x54008876298a3 0x1bc1264c538016) (w 0x12f44c54c5583de 0x5840218c4a98af 0x31665e8824b02be 0x316e36486e70495)) (q (w 0x31760b08ad30499 0x133a62fc61d1891 0x305a630c4bd0232 0xdcc3374ba19742) (w 0x31360ee8c4c98c7 0x13b262ccc5518b1 0x47c632c3c90a22 0x31a6324866c98cf))) (q (q (w 0x31ae08f8213066d 0x1d1a636c0150749 0x121c2104c6f8e4e 0xb0416486f498e3) (w 0x2c008877698e7 0x102a471c8e3002a 0x2dba516c54b145a 0x1c4c1c14b6f8382)) (q (w 0xe5c511824a8707 0x31d631586849447 0x31de1f2815109d5 0xf2463cc4bd09dd) (w 0x1b3460a8ae298f7 0x152c51687790756 0x31fe61e89ba98fb 0x5820c6c4430319)))) (q (q (q (w 0x2534338444395ba 0x26764ce83969903 0x24ea641c6510cbd 0x1b340af493b924e) (w 0x321e3ba854c990b 0x102a644c7850495 0x1322645c6c90e7a 0xec42034c8d8c5a)) (q (w 0x2f0c2338590991f 0x3072648c21b0ac6 0x17ac3354c1d897a 0x325639a83d69927) (w 0x83264bc1090995 0x326619e8a931566 0x101a221c443072d 0x2c1e34c9b8756))) (q (q (w 0x327e386878e993b 0x328628d85150e85 0x328e28d85150e8d 0x1b82290c4f30a41) (w 0x545ff49a7934e 0x32043b6490b9216 0x320625e84c897ff 0x2b46493894d15a1)) (q (w 0x2a42652c0f11321 0x1f243384ca78792 0x32ae29d88c89953 0x158c10d8c890b21) (w 0x5445e687689913 0x226425e8c9709d2 0x2a6a657c07b195b 0x47c0af86c90e7a))))) (q (q (q (q (w 0x12f427384e90792 0x2b4e569815e9963 0x84c08f8cb38496 0x32d6177832f122a) (w 0xcca656ccb11959 0x1c6c10986c714fa 0xdcc53ec3971446 0xb44177833d196a)) (q (w 0x32bc6564cb59132 0x290c62684cc995b 0x2d2c0a887690236 0x12f43208c970b86) (w 0x1ec44c833d05de 0xeac5164caf8486 0x32e624a8cb79902 0x32d265dc11b1485))) (q (q (w 0x32b42888caf1972 0x1e3c2c84cad8d2e 0x234c5fb85630436 0x27f45f883e9151e) (w 0xf2402b87690236 0x235412184e709d2 0x1ec46882d11156 0x2eea547c4bd192e)) (q (w 0x1b1c52287a10eea 0x1c7438f80f1129a 0x2a1c26587170e36 0x20fc18c82431406) (w 0x234416888ab11aa 0x2a3e54784bd00f6 0x234c08d83e913f9 0xf2402b8c890ed2)))) (q (q (q (w 0x12f464b84e709d2 0x27f654782d111a2 0x20fc5708be31895 0x58462a88ab11aa) (w 0x29143d0877502be 0x1c7438f82190d8e 0xdec5438a230e36 0x234416889fd1406)) (q (w 0x2a3c18c824305fa 0x286c3d08bf493fb 0x280e38d871d148a 0x32c2543cbc9072d) (w 0x2b8665689fd151e 0x1de4543c721150d 0x32da5ddc2d10a96 0x27f457084950a22))) (q (q (w 0x12aa4feccad151e 0x7741874a8f88e2 0x244c2a54ae183c2 0xc425f1c1611793) (w 0xfbc2754bf58c6a 0x15b2656c14d17ef 0xf946364caf8efa 0x2a942a44c6d87ba)) (q (w 0x32c65dc86188a93 0x280265ac4bd12a1 0x14e42734a018756 0xedc6364cb787ba) (w 0x133450b84eb09fa 0xbcc084814701de 0x1e5a077ccb5097a 0x12f465a80ef13a2))))))))) (q (q (q (q (q (q (q (q (w 0x1082077c835114a 0x1c5c53648a58106 0x51c3b5837b1276 0x139c2758511023e) (w 0x784532843a9973 0x325c65ec3a9074a 0x32dc4e88cb91326 0x24ea65cc4bd196a)) (q (w 0xadc11e493b86f6 0x2b2265fc5a50b42 0x30342a54ac98d8e 0x139c2758511023e) (w 0x17562ea85669983 0x330e210802d0831 0x3bc65cc6871971 0x331e38b8396998b))) (q (q (w 0x3312664c37b1276 0x332e34b89fd067a 0x13ac4fd89bf0749 0x332c66289d1029e) (w 0x27f434b8cb5097a 0x331610d86be93f7 0x288a665c1090999 0x32e44fd4ccd8436)) (q (w 0xc424fdc9fd0d2e 0x25343364b5596aa 0x103c66583a49973 0x103e65a84bd07ca) (w 0x2582667c2b90c0d 0xcf40774cd193f6 0x27f434b89fb0c7e 0x139c0a38cbc81df)))) (q (q (q (w 0x274465b8993142e 0x103c5484cd3897a 0x14cc485843b1992 0xb4465b8cd30a22) (w 0x3bc25e8993196a 0x27f44fd863b19a2 0x13141d340ef8d2e 0x151c4b2866a881f)) (q (w 0x2a460a6876a93fb 0x1a5a668c0a90339 0x1a1c4b04cd392da 0x2d5a66bc69719ab) (w 0x1b0462c4b578716 0xdec5eb86cd0dd6 0x12541688a03072e 0x233403d8cd711ce))) (q (q (w 0x2374457884305fa 0x2e406746c181de 0x196c14a8ac69407 0x196e343864d1932) (w 0x2ddc62cc7890e35 0xccc1b98213072e 0x326619e82ef0d32 0x52c0a28ab30eed)) (q (w 0x237c16885ed1932 0x239c36088dd0b62 0x3bc12186970cb6 0x3bc44d833d0c82) (w 0x18d418a4c998d2e 0x29143d08bda99af 0x1c6c38e8927129a 0x239c1bd83970e2e))))) (q (q (q (q (w 0x22bc42182d119a6 0x326407788dd11c2 0x2cdc2ec895697b7 0x334e10d856305a2) (w 0x29142c88bdd1929 0x1c6c031892713d2 0xdcc1cb8a230e2e 0x334c2f585ef15ce)) (q (w 0x86c2b182d10d0e 0x2ed462c839697bb 0xb445ee88e706f6 0x32645ed85b111be) (w 0x210c34b86c107f6 0x3bc46e88e1115e 0x1b0623a86088d2f 0xe5a5edc06502bd))) (q (q (w 0x1b6c1124bdd8542 0x11541e34c598de2 0x100403283da992b 0x11ac2a54c998816) (w 0x334e02383d688d7 0x33661bc821f0639 0x2ecc66dc2210641 0x337637a86f10d3a)) (q (w 0x11ac231845f0b19 0xe6c20088aa88c7 0x9c06a446b873a 0x14c4273402781ae) (w 0x29ae53585a299bf 0x338e3318ce18b42 0x33962cb847b07e9 0x1572673c3bb0419)))) (q (q (q (w 0x18fa674c52d093a 0x11e41fc4ceb8d16 0x24c087817499db 0x33c628884d899df) (w 0x1862679c63516b9 0xf3c5ba4cf58f42 0x263609e898c96eb 0x28e24e6c04d1399)) (q (w 0x1340b84cf7879e 0x187c26d4cf98666 0x151c4b184da99f7 0x1640d4833492c7) (w 0x33f625e84eb09d2 0x13aa67fc08b02e9 0x186a680c14313da 0x21c1d34d038936))) (q (q (w 0xb5424d8aa69a0b 0x13a423c83f49a0f 0x342e2628d0989d6 0x714686c13902e5) (w 0xf342c64d0f80fe 0x17b433843cd8bde 0x344e552854c9a23 0x5040b94d158c32)) (q (w 0x5bc02581749a2f 0x243c5e5858c9a33 0xef46734d1b879e 0x34762f1865e99cf) (w 0x243a68fc9af0b25 0x9f42d14b2d965a 0x22c0b5427d8b42 0x15942bf4d218216)))))) (q (q (q (q (q (w 0x52c3ae4d238b56 0x339c2684d25828a 0x46c084875c99cf 0xbbc5c986989a4f) (w 0x34a610983349727 0x34ae2d5856504f9 0x22d409181270725 0x11ba696c747085a)) (q (w 0x248c2f983cb08d2 0x25d42c64469929a 0x1642697c4df08df 0x26b43094d3192ea) (w 0x34d61d584c89a67 0x2dd269bc3bb0991 0x27a45834d3980ee 0x1cdc2044b079246))) (q (q (w 0x34f6588866c9a77 0xcca69fc151163d 0x15ba6a0c2130296 0x6b40ca4d438ac6) (w 0x12dc4b141a7834e 0xc726a3c5131a8b 0x13726a4c1d703b2 0x159431b4d4b8252)) (q (w 0x132401a84ca9a9b 0xc441798c4c9a9f 0x1ec4334d51862e 0xe626a9c34702be) (w 0x13fc6a784cb01c6 0x14641bd893c9aab 0x4a434388c91aaf 0x35661ce839f1a96)))) (q (q (q (w 0x356e1cd839d153d 0x17ac6954d5d8e7a 0x358634689e29abf 0x13426b1c2bb0375) (w 0x359e08b8d65877a 0x155a6b4c36d102d 0xf7c2d04d6b8392 0x12f44a54d6d8bfa)) (q (w 0x5400583989adf 0x35ce23b81ba9ae3 0x35d61d0839b14b5 0x2fe26bbc2950415) (w 0xe626bcc3a1073a 0xc5c188820905e6 0x35f61dd84cc9af7 0x1d6a6bfc3e3083d))) (q (q (w 0x146449e48399072 0xe7c1ce8129149e 0x360e25e8d4e9b03 0xdec1cc8d81115e) (w 0x353a6c0ccd51192 0x21661cc868d10b2 0xc46c2c1bf0339 0x21fa6c3c11109a2)) (q (w 0x444626831506da 0x361c40b84d10732 0x22cc6c087f70222 0x26c242cc39910b2) (w 0x2bdc3c14d818696 0x361e1a48b5495ef 0xe841cf86450f51 0x231442c88949b13))))) (q (q (q (q (w 0x362e346865c90b3 0x35ec48b89fb10cd 0x13a24fdc8af022a 0xc429c819d033e) (w 0x1a5c2f085830016 0xc1c31c834710ce 0x23046ac88af13f6 0x362c45981150c66)) (q (w 0x18bc32f86350cba 0x35ec48b8ba693f7 0x27ec3fb8349037e 0x3ac1b08183022a) (w 0x23146aa889510b2 0x16dc31d41158732 0x352c499815a86c3 0x11e427548598252))) (q (q (w 0x714508491789d2 0x27ee1a483109267 0x3b607180ed0995 0x18ea508c687175d) (w 0x1b8c1264ba78b62 0x3b607681149aab 0x15ca08acd5d0c51 0x1d5a314c6fd0efe)) (q (w 0x35e44334d7b9aba 0xb3c1cb4d8d9176 0xd8c1ae86809b1f 0xd8e25e898c86bb) (w 0x17b44988b110b19 0x1d2a4c6c3a1073a 0x35d4433474b8eb2 0x364e1bd866c9b23)))) (q (q (q (w 0x13826cac5ab0c75 0x13861cf839d0252 0x18ea6cbc52b115d 0x19145a44d998d16) (w 0xe744f487a90b1a 0x139a3d4c3a1073e 0x15c2744b49897a 0x159c1ad4d9b89ce)) (q (w 0x43426481830782 0xfbc1f580111322 0x13f4006814109d6 0x4526cec4bd1b36) (w 0x22cc17286370c8a 0x2fbc295887f01d6 0xe7c2b3835b0306 0x13f400688950742))) (q (q (w 0x12f44e888ab1b36 0x22ca075c8c101da 0x1e345398a9b0a56 0x3ac2dc88671af2) (w 0x366c44a839d1176 0x1fdc25e89d11156 0x3ae46080ed1b3a 0x13aa08ac4550bd1)) (q (w 0x366c07583ef035a 0x366a075c0ed097a 0x1ea446441ad897a 0xdec5ca858c8acf) (w 0x1ea634388c90bda 0x14441d0839d0c76 0xe743d44d9d912a 0x36740d647a98742))))))) (q (q (q (q (q (q (w 0x426cec0eb01da 0x13ac27684730986 0x13402a84211396 0x36860a684ee9b3f) (w 0x2c7a6d1c6311959 0xfbc6d185a500aa 0x3b40758d9d1176 0x367602a84ea81d7)) (q (w 0x60c6d1c1c30ab1 0xd76345835d001a 0x140434081a30ab1 0x14bc076868b06ba) (w 0x6ae0d58a1086bb 0x36962b6891b0c25 0xb4424a8b7b080d 0x16c43388ab00ba))) (q (q (w 0x16642cb85b30b62 0xe7451d863b0bd6 0x6ac50881af0736 0x6be2f2820a8357) (w 0x22cc07686870355 0x35745a341ab86ba 0xe742cbc5b11156 0x14444b68599873e)) (q (w 0x22bc1ae88b30356 0x364443f41ab81d6 0x34ac4af834b116e 0x19c409485eb0fee) (w 0x1df43e3837b127a 0x166432087530eb2 0xe741aeca4f0a32 0x24946a545e5873e)))) (q (q (q (w 0x219c3fb807b080e 0xe7c1ce83470692 0x1a34459493d8736 0x19722f2c8c90bca) (w 0x22dc52d877b1b12 0x18ec2d985ab10ce 0x21fc17283a10736 0x2e9c455863f127a)) (q (w 0x22bc44a81ab0bca 0x24f431f41ab81d6 0x14442aa45e58d1a 0x2dee2968554968f) (w 0x1d122f2c5e51165 0x352c32e87530c8a 0x170c31f834b0fee 0xfec1d0839f073a))) (q (q (w 0x357643f82e50d1a 0x13f400885e10cc1 0x4a43fb8d610a5a 0x35e43c7870d0642) (w 0x35742dc88670436 0x21fc172868d1182 0x18ec45d88b30bca 0x57a27ec8b30d1a)) (q (w 0x13f445745e580ee 0x19f4667868089fb 0x1e3c3868a1c9abb 0x16546c4c6211ac3) (w 0xe841ce85ed131a 0x219c2cac37b0436 0x16324ccc999131b 0x4a418f87090f16))))) (q (q (q (q (w 0x1654433834b0fee 0xe841ce837b0bda 0x190c4cc887f05ca 0x22cc27e88ab0d1a) (w 0x3ac45781ab1176 0x2632321c89501da 0x13f445586430b7a 0x3b407581ab1176)) (q (w 0x33a46ae4643912a 0x14bc3268a110346 0x22ac34686431192 0x3ac07688b309fa) (w 0x352a27ec1ab112a 0x21fa321c39f073a 0x86c1a489999562 0x5c4089899899d3))) (q (q (w 0x1fdc043813919d2 0x1e3437587590c86 0x219c10d8d790f1e 0x18ec2db85bd116e) (w 0x225407588af01da 0x2a7a076c1ab1176 0xe746bc878d14e6 0xd2c31f49998736)) (q (w 0x35ec32187f719d3 0x3b4455899910ce 0x22ec44a80eb115e 0x19c2076c4fd0356) (w 0x287c28c85ed06f6 0xe7434388c9149e 0x22ec27e80ed073e 0x225407588af0356)))) (q (q (q (w 0x44c5fa8b5c81d7 0x6ae25e899281db 0x132a1f5c3eb09dd 0x266625e84fd821a) (w 0x366a27fc4ff0995 0x2d8c3304b5d8c5a 0x2fd6295899496c7 0x1342075c0eb1189)) (q (w 0x36460898d7b8776 0x35c646080111ae1 0x160a6d3c4c11af9 0x14b42ab4da98aca) (w 0x148c2938d709b57 0x36be2928d709b5b 0x2c626d8cd9b0749 0x18b432c4db3897a))) (q (q (w 0x113c2288db58992 0x35c425f89ee9b6f 0x71c2af4db99b6e 0x20e26dec68d1b77) (w 0x365c17284e10252 0x1fdc29788c906f6 0x155441cc511112a 0x23143468dbd1b7f)) (q (w 0x22ac6a9863e9b83 0x56c07884d1076e 0x1384094875b0d9a 0x14446cb8dbd0fee) (w 0xb4462c44e18d1a 0xc45f8837059a 0x155434688c48007 0x22546e0887f09c2)))))) (q (q (q (q (q (w 0x36b42aa44e1918a 0x16c4455893d115e 0x22fe4f48d791176 0x35a42af81cd0699) (w 0x225412188bf10fe 0x159a45fc4e1118a 0xb9441c8567966a 0x16e443f88bb116e)) (q (w 0x219c1a583470b66 0x22541ce863f117e 0xc7a41cc9e9118a 0x316617288bf86f6) (w 0x20e431d4d538252 0xd1c4c64839918a 0x18ec4624d9790fe 0x370e4b088c89b83))) (q (q (w 0x2634462834b1b7d 0x23146cb88951b86 0x18624c6cdc3112a 0x18fa6cbc2d50932) (w 0x1f624c6c8c5131a 0x157420284990392 0x22bc3fb8dad00f6 0x21fc31f893d0692)) (q (w 0x22ac45b886714b6 0x22ec2d885ab0b66 0x1cdc3bd8dc1131a 0xe841cd839d1072) (w 0x1a3427088c5112a 0x130c6cd44e1918a 0x20e608283988abb 0x16a449ec62b0cb9)))) (q (q (q (w 0x92c6bc82131176 0x1d0439b86eb13d2 0x1f641698079080a 0x128423a84711156) (w 0xe6c1ce8d71093a 0x36e24c6c68d090e 0x3ac44a898d086e 0x2636462868d09c2)) (q (w 0x13844c684731b5d 0x36b6327865c931b 0x36b26d7c5b30c81 0x36fe4628db98d1a) (w 0x101439b89e90acd 0x21fc3fb82e500ee 0xe6c1ce83470696 0x16cc45d85b9116e))) (q (q (w 0x1f64346863b0c7e 0x127423984a11156 0x231444a8dbf1ae2 0x263443384e1090e) (w 0x159e539846a880b 0x36fe2c6898d8f1a 0x10162708db70809 0x1012270ca1b0e35)) (q (w 0x22ca202c8c50d1a 0x356e39e84051ab6 0x22ac2de85b11b19 0x356e44a878b1ab6) (w 0xd243fb86430d2d 0x18fc20288b3112a 0x1df46ba887f0c87 0x22ec45b8d790f0e))))) (q (q (q (q (w 0x16f42d885b710ce 0x36366ad8757112a 0x190e6ad87570c85 0x35e26e0c3490c7d) (w 0x16ac45d898d931a 0x22ac24a88950c86 0x190e20288b31b1a 0x363445584951319)) (q (w 0x263644a84051166 0x22dc52d85670f01 0x21fc4c688bb0b56 0x12541d0839b0c86) (w 0x10144598d8d1156 0x17ac6558a3a8acf 0x27a459a858d1192 0xe841ce846b0e6e))) (q (q (w 0x22cc6c688ab092a 0x22ec2dc88b7080a 0x190e2b388670b66 0x1cdc4f4864d1a35) (w 0x22bc527846b1192 0x219c2d988bb0c86 0x363445584950ace 0xe7c1ce8d5b0eae)) (q (w 0x159e20288b30742 0x18ea321c2d10c31 0x1ea445d45678ace 0x16541ae88ba931b) (w 0xe74320834b10ce 0x22cc6ac87f7073e 0xd7644a8567080a 0x14641ae85991319)))) (q (q (q (w 0x22542b384051166 0x243c492846a86bb 0x16561cf88ab092a 0xd7446486870acd) (w 0x2c4c6cf8cbe86bb 0xd1c43380ef0aca 0xf8c20288b31182 0x32a2077c5b1115e)) (q (w 0x152c30785998e1a 0x47c6068cc9063e 0x12f460e898b0a22 0x22cc077887f05ca) (w 0x1a1c464837b080a 0x22bc59988950ace 0x13144c540ef86ba 0x32fc6cf85a4924b))) (q (q (w 0x35d24c6c5b107c6 0x47c288893b0ef6 0x15944c584e7116e 0x219c43f898d0c62) (w 0x3bc3fb8d8112be 0x225446083e30b62 0x22bc2b386871192 0x14443d440ef86ba)) (q (w 0x22ec25e84e70f53 0x22bc44a856701de 0x1ea428148c186ba 0x23041ee8d710c9e) (w 0x3bc45d81ab097a 0x159c1ae88af01d6 0x17b46df40eb912a 0x2872077c3a1073a)))))))) (q (q (q (q (q (q (q (w 0x186431082c70006 0x22541bd866d18d2 0xe6c306856c8007 0x14442a5435d8742) (w 0xd743908a548f53 0xc2f58d2b116e 0x1cdc4a68a730f4a 0x1ce43be87410e1a)) (q (w 0x125407788bb08d6 0x3ac20288b31156 0x159c34388c9112a 0x3ae4b386708007) (w 0x2562077c1111071 0x4f450b435d8b7a 0x11ae10d86a4880b 0x1062001c0031189))) (q (q (w 0xf7c21045678776 0x20e608989908d4b 0x92a44ac3bb1901 0x130c27448c18426) (w 0x32a6088817092b3 0xcca655c143142d 0x35dc2bf4d1b85ee 0x356e3188d598b06)) (q (w 0xc6b8c3431189 0x35e60828da69aef 0x36366bb86411189 0x22cc46485190b29) (w 0x33e26cfcba50d0e 0x4ec59c4cf9827e 0x20ec266863519f2 0x367c4574b398006)))) (q (q (q (w 0x13c67e81729b4f 0x369c67ec13f1a7e 0x2ce408281110732 0x16dc45d80030c7e) (w 0x23146c685b916a2 0x36361c783369673 0x2ce26d3c9c7066d 0x18fa59cc0031ae2)) (q (w 0xe3c1974dbf8d0e 0x3b46ba887e9b87 0x1e1c6c0877d10ce 0x22dc1ce8b350b2a) (w 0x2ce46df88c90a32 0x3b42cb88ba81db 0x19046df88c90a32 0x35c4462839f073a))) (q (q (w 0x33f407740ed8006 0x35dc00184bd099a 0x22ca076c0ed115e 0xc1a180ed174a) (w 0x165602c80ee81db 0x23122cbc2310665 0x71c0b740ed81da 0xb401a81709673)) (q (w 0x1340278d0099fb 0xe640778aaa9a03 0x84c2c888bb0476 0xe8600183a1073a) (w 0x21fa6b8c5110aad 0x18d417784fd1ad2 0x1e2c1d04d698006 0xe7c1ce8a4f0eae))))) (q (q (q (q (w 0x13ac2ca89908743 0x33f41d088af097a 0x23245d288b301da 0xc46283431b7e) (w 0xe846b483328743 0xe8600188c50686 0x22bc2d98d9f1175 0xe843ed83bd0286)) (q (w 0x190431f80ed1076 0x16564628d770006 0x101c0e280790fb1 0x219c6ba878114e6) (w 0x290c0ba887f0b2a 0x22dc4558d77118a 0x3bc1e2802d077a 0x4fc09a87db189a))) (q (q (w 0xe6c41d839d0742 0x2b12076c0ed0006 0x2740b940ef8b6e 0x165636d82268743) (w 0x29323c0c2930415 0x36323ecc3390406 0x163410985eb1496 0x23c20d47db8b22)) (q (w 0x29364a083209497 0x2f1e5378389178d 0x13b427483ef081d 0xfbc05c899a881f) (w 0x35a615886089337 0x35d622484f30859 0x88a6bbc0370415 0x36062c68591054a)))) (q (q (q (w 0x2e326cfc5651031 0x320c1404b8d893e 0x4400a87aa9907 0x1a7a403c8070016) (w 0x426e2c4c10212 0xc7a6e3c49d0946 0x248c49381291282 0x372e09d83349b93)) (q (w 0x3736019802904c1 0x99266fc4c319bd 0x373e04681fd05b2 0x181a6cfc5af1b3d) (w 0xf626e8c2bb0906 0x1c0c5e84dd388be 0x375642f82d1143a 0xdec6ebc51913ed))) (q (q (w 0x210c29d86829bb3 0x217c1b981290bd6 0x28746a4832116ee 0x2f44370892713d2) (w 0x75c2d8884f05a2 0x1e145e8468383b2 0x213c1e782d10b22 0x376e0ed81d70b56)) (q (w 0x20ca6eec1c502d5 0xd2c1a1882b1342 0x20ba4d0c1d903ae 0xdb41b988330d32) (w 0x1c843868397143a 0x20fa6efc1d903ae 0x152c3e784950132 0x20346ef877914fe)))))) (q (q (q (q (q (w 0x26840b8816f037e 0x25c4154ddf8a32 0x378616a82d10f9e 0x2140488d0b0e29) (w 0x20326f1c09d0b66 0x1ad44cc80cd030e 0x378c41582450dd2 0x19040e287cf0936)) (q (w 0x1740b781d503ae 0x3c44d081711bc2 0x1f3c6ef88428f9f 0x3c44d081711bc2) (w 0x2036343885e8f9f 0x268459c47cf8f9e 0x1f3c423868b10be 0x376440647cf81e2))) (q (q (w 0x1c343e4870b0eb2 0x26860ec81d70642 0x210c4d0868d108d 0x47c09d813d1066) (w 0xb445e847cf8f9e 0x2ddc3c786eb1343 0x16f4427882b0bda 0x212c0eb86410b62)) (q (w 0x3c44e44ddf867a 0xcf46f1c1611bc3 0x1b243738c2c9bcb 0xcba6f2c07b1bca) (w 0x2c3c1b9884f0462 0x152c3b6894d0cde 0xbbc6f2882b092a 0x377a6f3c519067a)))) (q (q (q (w 0x213a6efc33d1646 0x136c487811f0b2e 0x12542a5876d1246 0x37946f3882b0c3e) (w 0x379628c833d05de 0x377e6f28ddf107d 0x1c526f2c3c909bd 0x2e4c559831101c2)) (q (w 0x379e19e82ef0d32 0x1c526efcddf0d2d 0xbbc18880e10296 0x196a6f4cab3067a) (w 0x2154187838703f6 0x37ae19e82ef03a6 0x1c542ea835f171d 0x7ec11782310502))) (q (q (w 0xd7e177885503a6 0x1fb46ef8ba5108d 0xd7c4158113067a 0xc3c42f8de90666) (w 0xbbc1c583111566 0xa021afcdeb067a 0xc3c1af8207070a 0xbbc42a81d30716)) (q (w 0x18fa0e9cde7067a 0x2b4c616435f867a 0x1c562db883f00f6 0x110e03a82cf0885) (w 0x64606b819101a5 0x22f242ac14309d5 0x74c42d48bd8236 0x2cc611b8b3083a7))))) (q (q (q (q (w 0x5824c7c98f09b5 0x17b42c74b8f80ea 0x377e31a8312985b 0x37526f3cba510b5) (w 0x37560ec81d70d12 0x287442f852f13c5 0x7640eb86e1124e 0xd144158dd51342)) (q (w 0x278e0e988331bce 0x18ec6eac68d10b5 0x1a0c4254de790b6 0x216c6ea86838b6e) (w 0x20cc4f187ed1bce 0xdcc6a44dd583a6 0x287442f852f1422 0x1b84493885b03b2))) (q (q (w 0x375441f807b0492 0x278c3f681d503ae 0xc824f1c1d31066 0xd1c5d24dd58252) (w 0x278e42d89e31056 0x24aa6f3c3470c7d 0x1a0c41f4de9840e 0x1c24373824900f6)) (q (w 0x7640eb81290642 0x18ec6f3882b03aa 0x1fb2341c1d31066 0x2eea341c6831b82) (w 0x125453c871518ce 0x1a5c2db883f00f6 0x210c31f83490fda 0x379c415863b0d06)))) (q (q (q (w 0x211c0e9883303ae 0x12f46be468393c6 0x319e3188a288e2b 0x266a341c68310b5) (w 0x1a1c42d499b8102 0x268441546838d06 0x1c24373885b068e 0x20cc0ec81d7143a)) (q (w 0x379e341885f03a6 0x2874384878b1859 0x30b60ed81d903ae 0x37ae1bd87091a91) (w 0x18641688daf1055 0x1e84599883f092a 0x20cc4f188471bd6 0x75c55a4deb83a6))) (q (q (w 0x74c419837b03b2 0x17ac6958c090c1a 0x278e4f188471bd6 0x278c3c1870d1a91) (w 0x216c0e9883306f6 0x217c6f38c2d109e 0x74e0e988330d06 0x19b2341cb950b1d)) (q (w 0x19024f1c37b147a 0x18b42774ab58b72 0x1b9c4d04b958d0a 0x7640eb8dd49343) (w 0x2c3c6af884e985b 0x11ec1f94d498cd6 0x20646eac5a31abf 0x37ae25a84ca9bcf))))))) (q (q (q (q (q (q (w 0x17a26f6c3410c81 0x20fa6f7c459052e 0xd0c5d24ddb9bb6 0x37ce346863a9be3) (w 0x29c628c83cf14e1 0x197c6fac62d099d 0xeac2ec80f11bef 0x15cc2b783051bf3)) (q (w 0x37f61e48a4e9bf7 0x20ac0ab82d10489 0x187c6f6830509b6 0x25345318d491066) (w 0x1c3437586a91246 0x7640eb87790eda 0x14640e9882f03aa 0x211c31d868710be))) (q (q (w 0x1f246ec4dff9be6 0x30b4094870d1aae 0x273c3be8dfa985b 0x7640eb8ab10dc6) (w 0x74c41781db03aa 0x199c3c886149bf7 0xe5c24684410c8e 0x1e9c2a585471a92)) (q (w 0x1bac6ff894d0e3a 0x2f4442586e10dce 0x37b441582d11bf6 0x20dc1378c2d1066) (w 0x1a1c42f851910a6 0x9be6f988470c76 0x75c50e86a30e09 0x74c41781d503b2)))) (q (q (q (w 0x1a8c56288328d47 0x217c13787ed0f9e 0x376a137c63b0d0e 0x212a3e7c26f0b6e) (w 0x28423e7c7cf1bf6 0x15ca3f6c511071e 0x1df41828c091bf2 0x2e143c787870d52)) (q (w 0x16cc41f884b109e 0x7640eb85bd0b72 0x74c41781db03aa 0x1f3c415426f84de) (w 0xb5c586426f84de 0x20de04e816c8f9f 0x143241fc4730abd 0x187c52748478882))) (q (q (w 0xd92429cc4908be 0x121c2a54bd185ea 0x9be137885a9813 0x288626f8a21131d) (w 0xc141378ca51085 0x74c41781d503b2 0x7665eb839683a7 0x74e0e989a10df9)) (q (w 0x20cc4c880f10d45 0x20ac13788431bda 0x1a8e31d880d03a6 0x1df4406cd350ae5) (w 0x217c2f6858f0f0e 0x16cc425884f19aa 0x74c41586a30b72 0x12f40ed81d503ae))))) (q (q (q (q (w 0x24920e9c26f1086 0x2c4458741d5826e 0x74e0e9885a83af 0x2e4a076c0ed0fed) (w 0x5344cd41db867a 0x1a8e2e48d7484df 0x22023fbc00d1a15 0x44c465482b800e)) (q (w 0x1e462e48790905f 0x282234c51f08d1 0xb8204fc09f000e 0x12c2050c2df04e6) (w 0x325a16fc4b3085e 0x22441542e18982 0x11a624584688963 0x12ce43c8089118d))) (q (q (w 0x296a415c0e11635 0x3dc48348338ac6 0x464434484383a6 0x2c8452087fa9097) (w 0x216e6f7819c909f 0x3fc380485f8cc2 0xc1414f835701ba 0x1aa452b8321048e)) (q (w 0x86c172870d0dd6 0xa1c123470183a6 0xa1e10d86eb0e02 0xa8415489a7048d) (w 0x1a72150cbc30436 0xc8401180ff01ba 0x1df449383050ae6 0xb9437186e1139e)))) (q (q (q (w 0x7b42b183190006 0xc12380c1d30436 0xb9435482870036 0xeca143c3190006) (w 0x15bc00f83fd088e 0x92414387830ae6 0x164437a87290e02 0xb9415085630436)) (q (w 0x74c5e185cb03da 0x192c25d87488543 0x192e39183b28977 0x307a380c4470e8e) (w 0xa2415087010976 0x15cc2b783fd088e 0xc6400182870f06 0x91c5e185cb1922))) (q (q (w 0x86c2c882490082 0xc12143c1d30ac6 0x18c12443fd83e6 0xd0431e44bb843a) (w 0x1ca622a86608e03 0x1d2649389231499 0x1372440c4a90abd 0xf3c465c4b90246)) (q (w 0x18a63148304920f 0x24961ab83590639 0x16324cdcaa10b1d 0x269e2b189a1879e) (w 0x1b02520c12902b9 0x23e46294a5b8562 0x2a86326863691f3 0x5840af80dd1841)))))) (q (q (q (q (q (w 0x48c26d4b1b83a6 0x2e4e1e784dc9643 0x188c1d685db0ad9 0x2e1464f8320983f) (w 0x31264e084ca985b 0x6ec0de81bf0305 0x4ac17683208307 0x324615285fa98a7)) (q (w 0x1f4264bc10f19fd 0x16a67fc53d0a6a 0x19cc31b43f187e2 0x35262ff86849a17) (w 0x174e2d485d3162d 0x28ea41fc83f0ab1 0xa9430c4b178d0e 0x1df43db4d75853a))) (q (q (w 0x186414487909bb7 0x259c58742898c26 0x111c2ee89ba92cf 0x37e60e985730ade) (w 0x19aa525c3bd1495 0xf626fdc6470a3a 0x147c4dd4dff8e6a 0x2a700c1d30a3a)) (q (w 0x308a701c4a70942 0x18c42674e058d12 0x152c22085469c0f 0x2eb60e98bac9c13) (w 0x1a52348c1d30d21 0x74c1c9469583a6 0x2a060e98a808727 0x1bd234ec1d30d39)))) (q (q (q (w 0x74c37b46f583a6 0x1bc60e986f08def 0x1ae234dc1d30d35 0x74c13846b983a6) (w 0x22d60e988b484e3 0x31fa098c1d30261 0x74c4dd4c7f83a6 0x31ce0e98c729377)) (q (w 0x30821b8c1d306e1 0x74c61b4c2183a6 0x160e98004986f 0x2eca625c1d31895) (w 0x74c66e4bb383a6 0x74e0e98d2c99bb 0x15b2696c5b91bd9 0x892705c9bb075a))) (q (q (w 0x1d82706c69d0dba 0x211e42386f38de6 0x37b2707c69d0de9 0xd0c5994e118b66) (w 0x23740f6886c9c27 0x158c2f686829c2b 0x1f434886ac9c2f 0x1bc436d822280fb)) (q (w 0x1ab628f86708447 0x186270cc49513e1 0x14643384e1b892a 0x2c00887ac9c3b) (w 0x10b2477c8ef002a 0xf2c2004e1f8726 0x5242744e218912 0x6940ce4e23898a))))) (q (q (q (q (w 0x7b418241a58336 0xa5e14b819c9c4b 0x13b254bc1df152d 0x1a540974e2787ea) (w 0xe0e1388382825f 0x1692714c3391525 0x1d1a715c23307de 0x2982716c5170a26)) (q (w 0xd0419a83310452 0x43c19d8b7094c3 0xef408884d09c5f 0x38ce014841a9c63) (w 0x133a71ac3bd09a2 0x4a418f4e378236 0x7b41264e3985ca 0xc446a88cf29c77))) (q (q (w 0x1682679c1131a32 0xf6271ec5a300b2 0x368271fc7470e4e 0x3840ba4da187de) (w 0x86c52b4e4182e6 0x39162db85809c87 0x268263dcc7b0b25 0xa341504e478c4a)) (q (w 0x27a44938e4306fe 0x1b8c3be856f0dc2 0x15ba724c56303da 0x39241234af795ee) (w 0x39361e784009c97 0x137a727c1290e91 0x1ec5af4e518252 0x394e1c986a296bf)))) (q (q (q (w 0x2b5a6ffc3931bfd 0x352a56bc3370792 0x15fa72ac3210c4e 0x1d126bbc5811aee) (w 0x4ac26d4e578972 0x15402881829cb3 0x50c0b94183801a 0xd407183a49cb7)) (q (w 0x14640948cc8806b 0x14646ab84de81c7 0xbbc19d8b409993 0xbbc19d8b529683) (w 0x17442eb865e9cbb 0x175e4f684e88ba3 0x270e491894d1385 0x15ba72fc37d1261))) (q (q (w 0x1bda730c28b051a 0x243a731c36706d6 0x3996491894d1232 0x392e10d81ed1c95) (w 0x399e1eb83930e69 0xc72596c3cf1659 0x2e643d3431d9852 0x1ec1264b999c36)) (q (w 0x39a65d682469853 0x1e626cec0591b39 0x1641fa4e6b8dee 0x39be1a1863e9cdb) (w 0x39c652f878516ed 0x1db430e89e91341 0x17b424a854b12ce 0x20f43384e738a32)))))))))) (q (q (q (q (q (w 0x4a41bd8d571282 0x1a7436e483d8a32 0x162c51f4e759b02 0x14646ab8cc91282) (w 0x28fe094837b107a 0x299a664c4951371 0x18d42654e778a22 0x125428c85449cf3)) (q (w 0x39ee4d789a08a8b 0x372a73ec13b19f9 0x1c740ec4dcb86e6 0x17742ed89ba83b3) (w 0x28ce5198b0e9cff 0x1f0c31187891341 0xf3c2f68b0f1466 0x33361bd8ccc9467))) (q (q (w 0xfd253dca7b1461 0x3d466e4e8180a6 0x3a16019820a9d07 0x932728c5191ca1) (w 0x2a0a743c1e90592 0x2a0e26082f7028a 0x123c20584450a99 0xeb461f854c9d13)) (q (w 0xddc6344c3f891e 0x3a3603d840a9d17 0x3a3e37882191501 0x3a4609181270725) (w 0x2bba749c06f1501 0x2ee42a54aef829e 0x3a5e1d684009d2b 0x4a4020803f1ca9)))) (q (q (q (w 0x3a6635c86d89cab 0xeac23084650801 0x3a6e74c822488c3 0x3a761be83770de9) (w 0x17b474fcb3f1261 0x3a8e08b8a149d43 0x3a9619a82130b25 0x2c3c753c61d0b1d)) (q (w 0x4b45404ea98bda 0x1a4435d80fc9d57 0xa8c154858e81fb 0x3ab610c869c8d77) (w 0x1bd2757c21104c9 0x3812758c74303d2 0x1d41264e058a5e 0x197c322866a9d67))) (q (q (w 0x3ade168824a9d6b 0x2ac275cc2d50c35 0x16543784ebb975a 0x3aa45be8d108b2b) (w 0x3af611d85a496fb 0x318e3228c630661 0x932628c01b18a1 0x184a010c01b0042)) (q (w 0x10b222fc45f08ce 0x19c433784670c8e 0x3b0605c805a9d7f 0xb2e16582c30de1) (w 0xf3c21686df044d 0xa9c05b46df8796 0x3b16223861a9d87 0x1614017c02f0f01))))) (q (q (q (w 0x2ee4762842c8f03 0x7840ef832e9d8b 0x2f7e0958bde9d8f 0xa021ecc21b07b1) (w 0x17443d942818ba2 0xab62e882ac8f67 0x2e7a1c3c5d1070d 0x17444564b9f8ba2)) (q (w 0x2e2e8800a915b 0x424e2c5d11389 0x174400a40118ba2 0x32762e88c9c802b) (w 0x2632636c5d118d9 0x17446e3498d8ba2 0x320e2e88c829b8f 0x2982701c5d11c05))) (w 0x174454b4a618ba2 0xba3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,1333091880732368901),(19,7674638256168252850309),(23,98967322140813),(26,7342691439533838475398),(62,178283314408939000453610389508),(79,900812294652559497),(80,11879645328),(111,126033542186047456325828627),(113,4685909891718528237593),(117,4685968444013859700798),(118,548888),(119,1121522214787014809),(126,19948309149407446254534660),(127,1612345298024325127),(138,130307430326444),(151,19949268380100378662846468),(152,25994340335139282386731012),(193,67103426624814251550908551),(198,85837127758382136922685460),(200,62870636581021727692275848),(210,122606083801228),(211,1004389038701052044),(213,14430085321),(214,14899929223),(215,71637304344289428509073540),(218,76774980719648480066453646),(233,465523892125557326400555437718122614956036),(234,1040449724912705683),(235,1616862093402497118),(236,15939896475752556265520),(237,1121500773102297223),(250,10773132750418941878276),(251,10773348923201055662084),(252,10773348927599370608644),(261,810742502202318980),(262,1026915284316102788),(263,1026919682362613892),(264,1026919682631049348),(273,262460819745340580137078677510),(274,10847144907794660253702),(275,10847144912193109417990),(286,819750800968704134),(287,1035923583082487942),(288,1035927981531652230),(311,1040449722765156487),(312,1806001728584532012),(318,9187550532977523703905),(319,1026923531727184040),(320,102266259734690),(323,59488956659663841706005026728650768388),(324,911157118063833467322133741634),(327,4706083584322330999130647692378244),(331,1067448230181314708),(336,886396201694690895436865437737),(342,105015844151461),(357,1783483730447704105),(367,123159329702032),(368,1482899),(381,837769598330101906),(398,108210298300744259745538086),(429,124258908332187),(430,136902688022697),(431,140754199961781),(432,140754200338633),(433,15101255833),(434,1126004372998078621),(440,3910970980995202121756),(449,38085074311363111413989420),(451,1148522920622260386),(454,9445881484811622039727),(457,1842008532686258180),(460,80273342496835),(464,7416419872882147139734),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(473,1459208065542299652),(474,1459221259950268420),(483,1026932878649892996),(486,1612345298024783945),(491,12027664488512367419398),(492,807160482324201356930176049158),(493,12027736550504854511622),(501,8191322758109539254407),(504,4665484109443757495728421985124487),(505,963883583378350214),(506,1035941177416278150),(507,1035945575462789254),(508,1035945575865442438),(510,11363649242107861958661),(514,14899929241),(519,8523395679379461947524),(534,15053020595190753755202),(536,923326993851793540),(538,932334193106534532),(540,986377388634980484),(541,119860593524899),(545,279245718563225617),(553,554659404659050867546205044872),(559,202317387915335),(560,1477288986048847945),(561,13209454080476299665487),(564,1860056470931497033),(565,38387195238940657773371433),(566,7933005284632488460420),(567,1544795152240623686),(600,69823878703367138647023751),(601,9150490364358582894632),(605,10920936384940078211079),(624,2695489),(625,139648446742581),(636,124826092304153396034289690),(638,14094147737),(639,14698111124),(656,12913288357382778961998),(674,12987079838376689066057),(676,1661881595122647120),(686,122060489285767),(691,1044961021591625926),(714,262474118076966323544475885574),(715,8523224525002509721750),(716,1400689310483333182),(718,1585328098240086065),(719,226505905651804),(743,210015244607582),(744,1040433780048076967),(745,631419243840446821342454792354),(746,15436906723),(747,8191322743814277611670),(751,1639370194458083372),(754,1261048029516054545),(756,130307430383788),(765,13503584176538181550126),(770,139654017630382),(771,131407076245678),(772,139654017433774),(788,30528992813381748808515604),(801,202317522141225),(805,1787970838340345860),(813,9408960999255694549160),(833,38387453520385336395939878),(840,1751936540138848260),(841,1044961022799282309),(842,1769950938648330244),(843,8412530502476195242009),(844,1121500773102297238),(845,1751958533056086060),(846,1823994134176776196),(847,7748447747163028619411),(848,1126024165750956215),(849,15053034108739421585474),(850,8560329696078257004680),(851,1540278906014556182),(852,3547445),(853,1148555359906676919),(854,14093884489945752133694),(856,3318031),(857,3481873),(858,3514641),(859,3547409),(860,1769972931565568044),(861,1612345298024652847),(862,1585336894333083677),(863,279253416688271382),(864,139654017458350),(867,3449113),(869,3514649),(870,3547417),(871,3318043),(872,3416349),(874,3252517),(877,3252519),(879,144294679154188313281223648958407906746374),(882,2892073),(883,3481897),(885,3547433),(886,14352044320389790793794),(887,14499618272979467206722),(888,1783483730447679532),(889,12876304794493026664514),(890,1819512527466643500),(891,1842030525603495980),(893,2531609),(896,1153058409375260841),(897,2548009),(899,3449143),(902,3547447),(903,8191210140627239051399),(904,14462814841979846180910),(906,125908511432852),(912,3547457),(913,3252549),(915,3252551),(916,17181548741),(919,3285319),(920,3318087),(921,3318109),(925,3023177),(926,3481929),(927,153940822007830),(929,14942340130748496445506),(930,1878068121400131634),(931,14610298737421724516418),(932,15237433991081509568534),(933,1544801748974714930),(934,3318111),(935,80273342496875),(936,55617266207346330241761414),(938,3449175),(940,3514711),(942,756685010740740136),(945,1026900988382969956),(947,311992929939422362203222278210),(948,900800198816596040),(949,1143994578694602878),(954,3514721),(955,963850593599782998),(958,3416421),(959,3481957),(960,71335072983970160288530573),(962,2941225),(964,3449191),(965,3481959),(968,32946918338680239438708780),(971,819735405523927094),(976,3481969),(977,1035908187637710950),(980,193529012559952),(981,684627416702812184),(982,1008886589873487968),(983,810728206269186100),(984,657604719426961424),(985,8523251547150365327510),(986,140752589160543),(987,107605761626495690282967060),(988,13134568224770857803817),(989,7785431330943300419718),(990,3137845),(991,110511791440006),(999,7674633757517434462344),(1000,136354073264332),(1004,1031424932129874068),(1005,7261734054629727131314445433454662),(1014,140204444147807),(1019,1035946125218201747),(1020,1116993323170717828),(1027,981897982155882520),(1030,1603396922843611172),(1036,8560329705973257527465),(1045,118210788761747),(1047,815240603264663684),(1049,13134545706772720951337),(1051,7416352313939464470676),(1052,14429888665),(1054,4685968444013389733913),(1055,140752589545632),(1057,14942159953224739758086),(1059,262471399174585426130516852764),(1061,17181352093),(1063,900803498021822473),(1065,945892588104301574292467490895),(1066,968389381894627481),(1068,3210102802481504526356),(1069,1067478466751078548),(1071,1153046859671117972),(1076,2097300),(1083,1261037034399662085),(1088,1153045213155164305),(1095,1013432525396541492),(1098,15369691337),(1099,138001058799764),(1106,8560226109437932347527),(1110,77075810226508334890238102),(1112,8486403092793753395252),(1114,983027757818548728225922727940),(1116,1035926878865449012),(1118,828761849185247365),(1119,1396185707164614678),(1120,1333157302144147464),(1121,950367834143244420),(1123,136349240836228),(1125,1540278906014343187),(1137,981902380337037398),(1143,1008926177124515936),(1148,1026940575633997924),(1155,12618036865012607426579),(1157,1144034165945630846),(1159,12618036868861838114889),(1160,1950092727203282982),(1161,2892057),(1162,855785096552554646),(1163,118211594543254),(1164,1720444882952806462),(1165,3023205),(1166,1265563178176659478),(1167,3468379737509561810952),(1168,1148536116574019782),(1169,3383639),(1170,170428262178854),(1171,3383607),(1172,2287643992258225815572),(1173,1044961022799356068),(1174,2810165),(1175,1071984270166614182),(1176,1720444884832018494),(1177,905307647808536721),(1178,1265563178176757782),(1179,28412966863747914364272657),(1180,1396183508611162134),(1181,1860056471401062422),(1182,2097379),(1183,7416419867934143488133),(1184,1540282755446104086),(1185,87971467526291),(1186,2056340),(1187,1396149973036736534),(1188,17181958380),(1189,140202162667673),(1190,3383679),(1191,1013428127551529110),(1192,115462211281029),(1193,136354408882380),(1194,981885336094474395),(1195,17114800364),(1196,122060489285782),(1197,1612349146651205702),(1198,14094344345),(1199,136904768397465),(1200,2097407),(1201,3579091739247999860758),(1202,3137889),(1203,4686022490508124471376),(1204,101715093651496),(1205,1013394038865428616),(1206,17114800360),(1207,140204444541129),(1208,1008875592609431624),(1209,17114521750),(1210,2941271),(1211,1148519072331514006),(1212,1153058407294894249),(1213,1148519072331612310),(1214,1049422282772512792),(1215,8707894651363880632489),(1216,3579091739247999860806),(1217,17181917293),(1218,176478126571600),(1219,176478126587984),(1220,1932097572764876880),(1221,1040449725517078678),(1222,75264155684704446714396840),(1223,115465033918161135642271766),(1224,1761428),(1225,14094541001),(1226,122060220735623),(1227,1720444884831944759),(1228,14429692057),(1229,108210298332287599078989862),(1230,572017632124321840),(1231,2089185),(1232,13208364209366475923529),(1233,833251703238492188),(1234,13758963860),(1235,13208364209366677250121),(1236,2048109),(1237,945882303675396962261567692846),(1238,3137905),(1239,3023207),(1240,136902688047273),(1241,136349710721076),(1242,20871364656),(1243,1143998427991883828),(1244,226505905651792),(1245,262470492037476332793191841836),(1246,6789226075724801294471),(1247,12349513875),(1248,896315842521899142),(1249,15237582613719651237950),(1250,140749368049826),(1251,21476401200),(1252,101167352160404),(1253,1044947826982305928),(1254,1044962122310688903),(1255,3416373),(1256,118211594494087),(1257,13154623635),(1258,1387207095077863444),(1259,25703202864),(1260,140204444549304),(1261,1153058409375244457),(1262,118210789007510),(1263,1044936279962443912),(1264,2097261),(1265,1400689311288770615),(1266,8301741982433502462088),(1267,9408852891972372971662),(1268,3383655),(1269,1720444883154198590),(1270,950360688727212182),(1271,122060489244826),(1272,4685968442363652587568),(1273,70126220762169645747732615),(1274,1603389776487817314),(1275,115465033918152339079282710),(1276,15237582613719651172374),(1277,1121495824964198548),(1278,4686022494356415168604),(1279,1860016886029533206),(1280,1044945623596015685),(1281,6493974569610130817159),(1282,136904768413877),(1283,4686022494357153366064),(1284,3579091736498750930966),(1285,180871340670984),(1286,13023973326523772584006),(1287,1153058409375260853),(1288,140204444467390),(1289,123709488234656),(1290,15369142405),(1291,14899929238),(1292,1121498015665127448),(1293,3449161),(1294,1396185707164614694),(1295,3137879),(1296,7748727289405614060789395989651478),(1297,279249567927812104),(1298,9371954918370892693659),(1299,628941247698974383220416757902),(1300,1044961022799585444),(1301,9371909852130196578344),(1302,3579091732649990455304),(1303,137454121574547),(1304,193520556802121),(1305,4686022490507923087433),(1306,7748434238013413949587),(1307,9187523483888545759384),(1308,3579091732649990471688),(1309,140754603065566),(1310,3137847),(1311,38387896242242555199545369),(1312,10330568524683177787400),(1313,1121496924677243028),(1314,3449129),(1315,3984933591627522580497),(1316,235851754487888),(1317,936859236700397701),(1318,103374594981762691779313686),(1319,12618144956902162448454),(1320,1126021967331868829),(1321,1044961022799618244),(1322,175930383720496),(1323,1396149973036736550),(1324,436900845800964164),(1325,139654017458353),(1326,26297162157928486757777430),(1327,10920927384338698674214),(1328,75262642858011976906588310),(1329,1396185707164639270),(1330,124259512500402),(1331,193520556818505),(1332,188572754493532),(1333,75264413966151874183225470),(1334,21475344425),(1335,1148555905367113890),(1336,2576121064631516120094526006411289),(1337,3514697),(1338,2695465),(1339,24181209932205710035435528),(1340,3578997151558109806600),(1341,3579082721599223398408),(1342,455617249380587450256148602888),(1343,193520556818449),(1344,1787965337157812228),(1345,12282208403),(1346,8191210155471317213334),(1347,15975128092203007811592),(1348,1261030437330010129),(1349,12101392913613734617113),(1350,153941761531924),(1351,1008921229187940551),(1352,9371914346387263750270),(1353,101167352160420),(1354,100615851262099),(1356,1477234008990990344),(1357,12101501001654193168409),(1358,3579082725450735730696),(1359,1477234008990990404),(1360,140202900865202),(1361,1148555359906676799),(1362,3023201),(1363,486442092244631600),(1364,436899746289336328),(1365,1212563),(1366,1157562008733728868),(1367,140202431103133),(1368,1333121018595975206),(1369,136901480063109),(1370,136904567095465),(1371,571987392601653286),(1372,436899746759032880),(1373,180871340654600),(1374,1860056471401062438),(1375,62870046267194771252543621),(1376,109960827248721),(1377,720662261975359621),(1378,136904768413849),(1379,136901480063140),(1380,18858098736),(1381,3578997151558109700116),(1382,3579082725447514095624),(1383,1720444882952634419),(1384,15237582613717973393446),(1385,163279154626568),(1386,1157564758922084448),(1387,846811137941312940441556729943),(1388,1040455766186188839),(1389,1261038134985170951),(1390,2629913),(1391,279249566853939220),(1392,12349513891),(1393,14430011540),(1394,136904768299161),(1395,140754603065534),(1396,1955580071587468181512),(1397,1261048029516038149),(1398,1261048031395127301),(1399,15101255863),(1400,1212485),(1401,202326045212720),(1402,1661854653530554376),(1403,32644723813277031559643172),(1404,3137893),(1405,1121500773102272665),(1406,1603340847750209572),(1407,136353871896759),(1408,2693440830086247030804),(1409,10920801280799883444249),(1410,1612349146651058246),(1411,15237506057473788264470),(1412,1153022671824756909),(1413,1477220814649696264),(1414,7674638264415596716168),(1415,1720444884832018526),(1416,3137895),(1417,1121523316177813670),(1418,779210707002622097),(1419,140204444598494),(1420,1013428127752904902),(1421,84627611602420354080899078),(1422,118210789040275),(1423,14430027926),(1424,12617996332616565071891),(1425,136904567234744),(1426,486428896494166033),(1427,896317493198864519),(1428,9150413823508835655814),(1429,139654017376430),(1430,108211478892378172974243878),(1431,4058770141607283441712),(1432,8781695141208258961583),(1433,136904701452472),(1434,1612358492500041798),(1435,4058770141607283261478),(1436,1013411081497002132),(1437,226506777952304),(1438,196270208417840),(1439,1612356293946564678),(1440,100617461989529),(1441,1153045213423935648),(1442,1265570875697561636),(1443,140752589553759),(1444,14899929286),(1445,576949881706115761722038304918),(1446,828750302635278469),(1447,9933234309),(1448,136904701681848),(1449,101167217918105),(1450,101167217918085),(1451,1040432681274720431),(1452,1540347076876484630),(1453,102815075901588),(1454,138003609215111),(1455,12101951365465422241817),(1456,1477220814515478536),(1457,140752589529248),(1458,1013430327111630998),(1459,12101424440460393652241),(1460,8523224525002509566087),(1461,1143993478645424169),(1462,8191210148874247389329),(1463,74961075566961964667256977),(1464,8449437547608159715461),(1465,828762948898250902),(1466,38387195193896963441565704),(1467,1612349146651205670),(1468,1148541614467727510),(1469,140752589553871),(1470,945894395664112099662886658142),(1471,1657394489109307440),(1472,1148555358832672879),(1473,8191183131675536392342),(1474,13208332683068834390054),(1475,1933435),(1476,1007725),(1477,684626311486185496),(1478,8781650092015966797969),(1479,1261030437329993745),(1480,124258908258427),(1481,12618036865013211799574),(1482,77077802650529023699435670),(1483,1153058959198560453),(1484,495449290224156720),(1485,140200014946457),(1486,1153051262348460196),(1487,9445881505701738938530),(1488,614087174935744697604647354516),(1489,136902688039081),(1490,16711950520),(1491,140754200355017),(1492,1477234008990973960),(1493,130307430383781),(1494,2150190453584585897409895756611588),(1495,140754602934462),(1496,1153046861281927336),(1497,14647012062339038109700),(1498,13208440770560342286377),(1499,1148554258851373237),(1500,15053020599039849799746),(1501,29319919473858824393400328),(1502,1657385142790520909),(1503,138003139313814),(1504,1261023840260128773),(1505,13208364209366676987945),(1506,202326917382192),(1507,77075920897963378869551261),(1508,154487894032464),(1509,1153061709117513823),(1510,14094344325),(1511,24696938544),(1512,1126004372998119581),(1513,14698602653),(1514,3023129),(1515,15938558890169411821616),(1516,237511289471024),(1517,1261048029516054535),(1518,13209309965288424849455),(1519,1396163717401862163),(1520,1396149973036507155),(1521,3579091732646768836616),(1522,140754602877118),(1523,13577258545797690425381),(1524,9408956492909435797708),(1525,911213333151293993680575471624),(1526,887303695062114436),(1527,14094344349),(1528,14429888669),(1529,140202162667718),(1530,123709488177287),(1531,1040449725516660871),(1532,13208332681418425950249),(1533,7674777890300112208007),(1534,1396183508611162150),(1535,1589840494832894014),(1536,136353871487108),(1537,1720341),(1538,53199119357155448965890183),(1539,24696938576),(1540,193528073035870),(1541,7932996253789706584092),(1542,13023973324872827199510),(1543,8412661163496614133917),(1544,118211393142934),(1545,1720444884831576111),(1546,153941627314184),(1547,9150400304462475493524),(1548,118211594469559),(1549,14094708658021262041135),(1550,127008492937417),(1551,1603336998251765833),(1552,2804229396311583113222),(1553,140754602934455),(1554,14899929271),(1555,195720251220004),(1556,10920801280799883427865),(1557,1396146124343336982),(1558,255046176679795867854066466838),(1559,1396170314471628822),(1560,1459210814321369092),(1561,1603340847884836932),(1562,980480551227314684194674253890),(1563,17614157431096058850378155918396276740),(1564,968378385771675814),(1565,140749636403348),(1566,210015244501051),(1567,107607384908447333017559113),(1568,8781695141208057897161),(1569,1612345298225651719),(1570,14429618245),(1571,17181958253),(1572,945865335302799494),(1573,19949194611138482535448580),(1574,108312969494662),(1575,1261048030589820948),(1576,1333088032240345093),(1577,1396163716931960851),(1578,10920927381589449711621),(1579,127008023060630),(1580,1396185707164639254),(1581,1265537886321950728),(1582,1771072098453726330888),(1583,14094897809208564785231),(1584,118210654806173),(1585,945862056898437423727169757278),(1586,118207567093831),(1587,1044961021792952484),(1588,1720444884026376251),(1589,855784546460033047),(1590,65894390187793823386845316),(1591,12064648055249806393410),(1592,1044945627757215825),(1593,1819512527466668073),(1594,1148548762098712766),(1595,968389382095954055),(1596,122060220711062),(1597,108207052178234428816678950),(1598,64983341896018968130560008),(1599,63473212927221098099327446318045315116),(1600,1761476),(1601,129754050429090),(1602,238045945315336),(1603,235851754471504),(1604,31133566412661804285370376),(1605,1265555480655724552),(1606,2056388),(1607,12101519016052702380037),(1608,13503584176538181550119),(1609,1720506457818873950),(1610,1067478469435760772),(1611,6789217058628868120709),(1612,6653437517734143567478510691319833),(1613,1477288984572379144),(1614,8412697195593711812805),(1615,2941239),(1616,122408425186410819356295234),(1617,119688342092277903713206338),(1618,1761301),(1619,118211593429015),(1620,828746454143139973),(1621,122060220588185),(1622,127008023134343),(1623,1878060425020194884),(1624,1010270297291035981310715248688),(1625,1771072099553237975048),(1626,118210990350469),(1627,118211594543305),(1628,1860056473280561214),(1629,1121496924677243013),(1630,63476206507170135196876932),(1631,70126220951332925597876358),(1632,532377692803725949911637147703),(1633,1044949476249747589),(1634,3800308532600855928854),(1635,27649359920),(1636,226505905651785),(1637,115461875736723),(1638,4685936895723636596744),(1639,131407076245695),(1640,923325895078477969),(1641,12027664488512367419431),(1642,2089209),(1643,116010624778388),(1644,1396172513025081391),(1645,11437445226701466550279),(1646,3456759802610970293228846808983953707041439748),(1647,140202431144134),(1648,9187550532977523703934),(1649,9408961004756541432034),(1650,1076488417469587590),(1651,905318094377099412),(1652,140754199847065),(1653,140204444491960),(1654,1035950524204638342),(1655,7416419879479216906373),(1656,1540353673946349638),(1657,101167217770649),(1658,233653603532848),(1659,31133418946813199999639560),(1660,6789226075723727536263),(1661,1540298698834763798),(1662,887310291930628229),(1663,140204377366732),(1664,7932928714642126086279),(1665,1657384043010195473),(1666,63778253305456582278062212),(1667,59380138213393),(1668,8486470663288422318214),(1669,9482775003198496850098),(1670,828750302635163783),(1671,101165338599559),(1672,1720444883556876350),(1673,202866405638224),(1674,495449291499372592),(1675,7932928701997742358663),(1676,828750302635262087),(1677,828762947891413139),(1678,16779092141),(1679,1661888742552027174),(1680,55616491367525793297211525),(1681,1121526065091354820),(1682,824251100920053800),(1683,815243901531111464),(1684,855785096552300583),(1685,1121527164602982497),(1686,136904567087273),(1687,33249260510085932839911446),(1688,1544791303614152742),(1689,210563859578960),(1690,1720389),(1691,15369650377),(1692,38387195193896963441631249),(1693,1855527031841275912),(1694,1616862093402554430),(1695,118210789040263),(1696,828762948696596519),(1697,1603340847884836900),(1698,3579091739248268337174),(1699,436899747497435158),(1700,9408965504507206680751),(1701,12617964804669589348377),(1702,1126026915805282482),(1703,1720453),(1704,887310293809660038),(1705,11437553330685045284889),(1706,1873523836016951304),(1707,12655038445049581330454),(1708,70126147164355531113824388),(1709,70126147096801536703266948),(1710,9445881521098660233422),(1711,1076477972109123718),(1712,1616862088905768998),(1713,8818543570815791923350),(1714,13490094213),(1715,13490167941),(1716,139654017433777),(1717,123709957996689),(1718,9408884439714182586569),(1719,17114521753),(1720,123709018079327),(1721,8191295734861366821014),(1722,202315508604967),(1723,71335183677961894102401192),(1724,125907571515539),(1725,15369576596),(1726,125908175888532),(1727,8560329699926145007752),(1728,886453927976544622506294968326),(1729,1761413),(1730,86321931649164),(1731,1121495824964198533),(1732,1616862093469212710),(1733,16779256033),(1734,1148518522240155798),(1735,175926021529617),(1736,125907571744921),(1737,1720444884832075831),(1738,140754200355045),(1739,202317522083857),(1740,140204444549345),(1741,122060220809351),(1742,118211594215559),(1743,1040457421293019305),(1744,1040453574143393927),(1745,140752589668509),(1746,4058770140507771895876),(1747,11806740463773598007344),(1748,1044962122512498852),(1749,123709018464416),(1750,2097371),(1751,136904701313193),(1752,67103316034428948330987652),(1753,123709488226502),(1754,17181802692),(1755,17181581517),(1756,16711950555),(1757,140752589553817),(1758,136904298856601),(1759,17114800312),(1760,140754199945369),(1761,1148519072331612326),(1762,99516138307731),(1763,1013429776953188487),(1764,15237433991081979469849),(1765,828762947891437631),(1766,6789194545579406041221),(1767,8560068465856640852101),(1768,16040902799),(1769,12027736547755672788998),(1770,574474002033391393989526339718),(1771,115465033918153988346724374),(1772,115465033918153988346667030),(1773,126041880375618785197236244),(1774,6789090952341408063624),(1775,950360688592978068),(1776,101167352160277),(1777,10331005444226245926920),(1778,1540340480276619286),(1779,4706091024657542299553403883536518),(1780,1044961022799421613),(1781,1212499),(1782,136904768413865),(1783,15906668685),(1784,136904298651801),(1785,16712007905),(1786,16845930644),(1787,15839297684),(1788,59152795997940253360276976861945643044),(1789,1720444884026613847),(1790,12618469232568678670418),(1791,252563344724350999821138575364),(1792,2576128491667288936085707345477676),(1793,1013429776952729733),(1794,17114603703),(1795,15235317908),(1796,193520556818509),(1797,3969679664935280474793129573946818688950059052),(1798,252559716987521837668862312452),(1799,262463237744553761983627837444),(1800,136904701305001),(1801,1121523314298642585),(1802,8412679160296561352741),(1803,4685936921015491215398),(1804,38387453493361538199175216),(1805,1657385142522028080),(1806,14093884489946423287870),(1807,262470492037476332790507159556),(1808,12101501009351378804804),(1809,122060220588179),(1810,11363649242107862130708),(1811,69521425950597087591841926),(1812,100617462030500),(1813,8560329705974398263431),(1814,119687567288493311217205314),(1815,8449433044008532385925),(1816,13490135173),(1817,7674750867053080649861),(1818,114362699792517),(1819,115461875736709),(1820,11437373172956055117849),(1821,10920927384338698674184),(1822,1071984270166999175),(1823,2150187984958800258232302042628102),(1824,828750302635253896),(1825,11437445230550093045801),(1826,9187541524128665772196),(1827,13208364209365737611315),(1828,89767428043307229095829545),(1829,38387195256937462955900969),(1830,12101528030949210136644),(1831,15237433991081509568537),(1832,103367843486942513972305945),(1833,269899643983874462136911577092),(1834,103374594950219900188172295),(1835,15385134050510213890067),(1836,12617996332616565317651),(1837,7932928714642595979400),(1838,12282405017),(1839,1720444884832018479),(1840,195719848542253),(1841,224857241853998),(1842,124826276812127629019258942),(1843,212949263467218831024366600196),(1844,402911936794586905668454704529741002719236),(1845,1652879341253935148),(1846,1035941177416278183),(1847,140754199961753),(1848,33249260523574189116170278),(1849,572013784035156041),(1850,59485042142221567771490256506192969732),(1851,193529012559945),(1852,1466516),(1853,13614192578988086059081),(1854,887310293943918725),(1855,269902968825080357342314709038),(1856,1035941177416278159),(1857,28317776302989068642130713966038496449290116964356),(1858,810742502202318997),(1859,1333121018059104264),(1860,12987985061900783788040),(1861,210015244632123),(1862,12101424440460393652249),(1863,17613609726801645310645872814238875652),(1864,15089828501747556081668),(1865,119988322751631005075972102),(1866,123323420585954960468557890),(1867,12101519019901463371846),(1868,1328620168083259436),(1869,262474118076930293647676858374),(1870,1819524075560099884),(1871,115465624213971494951764030),(1872,14094924830806597222462),(1873,15369216133),(1874,886422498893990032041250185286),(1875,1612356293946564646),(1876,14094924830806597419046),(1877,119989097627488584571437060),(1878,122406174453919455710953476),(1879,4706083583113257583045430704406660),(1880,17614319690372888063741565640026431525),(1881,10920688686960572833809),(1882,1720504808551333982),(1883,162730472685576),(1884,202317387923473),(1885,402911936794673563889425295793762731180036),(1886,8560329705973257527431),(1887,8276168942867201469388755357417534),(1888,7305658333200229924999),(1889,1216014784571498502),(1890,8276134274198908866357629110730800),(1891,104465954168995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739506,get4 s2739506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5e07680dd025d 0x184c2fd82c30c35 0x3b2e00587ae9d93 0x186a766c14b0669) (w 0xa8c2ca4ecf85a2 0x3b461bc86f48b2b 0x197c22c82970bd1 0x543cb4ed3833a)) (q (w 0x70c5d04ed58016 0x3b5e3268ed29743 0x2c00a80110f45 0x540088eca9db3) (w 0x2c00a875c9d97 0x111e22386129db7 0x360276ec3910501 0x28c01c40ff81fe))) (q (q (w 0x36a62d78da88073 0x3b7e1b3836b0de9 0x3b860f081dd0625 0x6ea771c5630ae5) (w 0x2a42f44ee59ba2 0x3b9e0ce865f014e 0x207a6a4c3911a91 0x1f32774c1bf038e)) (q (w 0x2042775c1bf038a 0x2f40674eed837e 0x3bc60bf82809ddf 0x3bce0ce8197014e) (w 0x38a277ac6d303ed 0xe141404e298406 0x30402d4ef78716 0xa5c32f4ef98456)))) (q (q (q (w 0x3bf6228841c9df7 0x3bfe29a853d11dd 0x17ec648837914ad 0x3b6e0088eda9923) (w 0x186276ac0111da9 0x2d6c1404f018be2 0x3c0e151822496b7 0x1eb2766c22f1d99)) (q (w 0x24c2782c1450296 0x2a141404f078c3a 0xdcc7524f099dee 0x3c2e2fa86149d4b) (w 0x18cc19b8efb1ded 0xe2c6b14f0d8c56 0x358e40c85a31656 0x1002787c2950501))) (q (q (w 0x14944034f118882 0x3c5609d8b389e27 0x7744188a4310b9 0x52c0a288c69e2f) (w 0x37566ea85a49e33 0x2cac2d14f1b8b66 0x25d64ba8b929e3b 0x1a7278fcaa50c31)) (q (w 0x8c5d44f21824e 0x14445c04f238036 0x3c960ff892a9703 0x231a793c0770fcd) (w 0x3cae0998f298272 0x1f42796cb1116ed 0xa02797c4a1094e 0x34c46a54bc7978e))))) (q (q (q (q (w 0x3cc6094815a9a63 0x1f9a799c52d0fa1 0x2046024f3585aa 0x11a41e58d3a980b) (w 0x2cfe2f68b3e9e6f 0x1e5a79cc5e30501 0x2a047164f3b8266 0x3cfe39087a69e7b)) (q (w 0x18522a2ca0d0a89 0x36c3cb4285850a 0x3d0664f8b76941b 0x276a7a1c29b0501) (w 0x7ec1404f458d0e 0x3d1e188831705e2 0x3d263d6803b0d39 0x2822602c2d91809))) (q (q (w 0x3d2e28b848d07a6 0x3d362f8821f0b1d 0x2d827a7c1330f5d 0x3d463cf80771436) (w 0x1f42147c28f04d1 0x2b240af4f538302 0x3d5603b82d51593 0x1a127abc2c7072d)) (q (w 0x1f4429e8f598c06 0x57a7adc635155e 0x1cf42044c8b9916 0x3d7e2fe87d09ebb) (w 0x1c343c58e47063d 0x391e5c9875b0eae 0x391a7b0c3e10021 0x284458b83730bd6)))) (q (q (q (w 0x3d961638f0a9ec7 0xfe27b3c06502b9 0x3da620f842308e2 0x2cd27b5c5eb0b4d) (w 0x37443424f6d879e 0xf4470f4f6f8376 0x298677b8a609ee3 0x3cea7b9c37d0445)) (q (w 0x4cc3b54f3b8272 0x19dc4974f758272 0x3dde1188597066a 0xe927bcc6fb02b5) (w 0x16cc7bb4b27964e 0x99c15582409eef 0xafc30c4f7b84d6 0x2c1c69d4f7d890e))) (q (q (w 0x11ba69dc5ed079e 0x28cc1e7890f0c3a 0x3dfe24d854c88df 0xcda542c3891509) (w 0x4d41994f818716 0x3e162978da29f07 0x2bea7c3c1810329 0x7f477b4f89871e)) (q (w 0x7740ef826283fb 0xf541e98e1e9f17 0x3e3e5888d109f1b 0x18627b5c3c91ed5) (w 0xb541cb4f918936 0x197c2f087d09f27 0x3e5e39d86129f2b 0x7de182836b03ed)))))) (q (q (q (q (q (w 0x3e4a7ccc7a10c35 0x26727cdc49b130e 0xde470742c5858a 0xfcc2d44f9d86ea) (w 0x3e8616a8d029f3f 0x2522768c3751da1 0x308c4864fa38bc6 0x2b0a7d2c5110a32)) (q (w 0x3c7c53f4fa78216 0x2dd27d4c49b05aa 0x17b42374fab85aa 0x184c552854a88df) (w 0x324e649827c9f5b 0x13627d7c9e9050d 0x1b941264fb18eb2 0x3ece2ec87b88dcb))) (q (q (w 0x168410983c914b9 0x120c0da4fb58b46 0x2df20dac60108fe 0x27a44a684db023e) (w 0x1e45b04fb79246 0x22642db889e9f73 0x1dec3758fae9f77 0x158c0f6856f0f06)) (q (w 0x11fc5d74faf85ca 0x32fa7dec64d0cfe 0x1e8470d4d5f9abe 0x29fc4898b8e9f7f) (w 0xf241098b129f83 0x1ede4f087b69f87 0x2ebc1c88fa3173d 0x3e8e1b28280973f)))) (q (q (q (w 0x3f16304847f1e11 0x67e0ce819f0335 0x289a7e3c0c10501 0x1542d24fc98576) (w 0x3f3604e89de9f97 0x36a27e7c5ff0b45 0x3aa26d4c3bf040a 0x1692754c9e9129a)) (q (w 0x2fc0684fd19e3a 0xcdc11b8fa29fa7 0xa047e485a49f47 0x3f2617a8327125e) (w 0x5400580110ed1 0xa042e88fce9fab 0x294e1dc8a528ba3 0xc127d1cef71f45))) (q (q (w 0x2f441404fcf959e 0x3f5e1738e0e97a3 0x34a61238ef71a51 0xcda7ecc0070415) (w 0x193c32f4fdb8276 0x3f7e1098f6a9fbb 0x11aa1c4c3891db9 0x4ec0b6446b879e)) (q (w 0x18ac3228c929dbb 0x3f863ce86149927 0x19742ec8645140d 0x181c5734a078cc2) (w 0x2b9e59e8d428c0f 0x2dea59ec5111845 0x2fc4854b7b893a 0xa440cc80cf0302))))) (q (q (q (q (w 0x3f8e0e085e9014e 0x36406882af05b5 0x3f8c25280a90bce 0x29c7e942af8382) (w 0x70436082810c12 0x35c252890a9fa7 0x3f4c15d82b10c02 0x197c315865104fa)) (q (w 0x21840e082af1fba 0x3bdc3d942af8b62 0x3bdc3198fc88f67 0x2be461347b38f66) (w 0x4ec0b94af98b9e 0x2ac27f1c3431f93 0x1f241098fe58dd6 0x318e3178c630666))) (q (q (w 0x3b7a7f3c07518b9 0x3fae10a8fe98d3a 0x854558870314ad 0x194479c4fed86f2) (w 0x3bfe77f8c229e73 0x197c2f18ef717a1 0x3fbe2f0865897a3 0x3fc629a853d1fa9)) (q (w 0x200a7f9c5351db5 0x3fd62f585ed1a56 0x390c7fbca3d1a21 0x3a5637b8e949ff3) (w 0x17ac2f68d2b1141 0x8544da8a629ff7 0xdec168869d1dbe 0x3ffe031815e9ffb)))) (q (q (q (w 0x40062ac8b43111d 0x400e2f58d2b1111 0x1982802c07b17c5 0x181a79cc65d1e72) (w 0x125480246079f7a 0x40262ec8ecea00f 0x3e02805c6450cb9 0x8ec1f94f81846e)) (q (w 0x403630485a30b42 0x9a807c5e30cc1 0x39ec47f40279c06 0x39ee2e585cd179e) (w 0xf3c1098b131205 0xb445658b010792 0x173c4d68bcea023 0x246e48d8ecea027))) (q (q (w 0x122c23485f31675 0x40561d58d589677 0x2ea280bc2c71dbd 0x6c0108a7594ea) (w 0x406e2ff8b30a033 0x1aaa80ec5fd0d55 0x3b961c7813b1dca 0xee425280a908b5)) (q (w 0x33fc6a4501f8bc2 0x408e3d08ecea043 0x3e7a812c07f118d 0xaee06280c10576) (w 0x38ba5f6c03117d9 0x4ec79d4e2f85de 0x284e0e18a129e77 0x4ba1d0c34b0741))))))) (q (q (q (q (q (q (w 0xe746ff412f81da 0x3dde1a08f769bff 0x3bfa770cee11e8d 0xe7471f4eff9c0a) (w 0x6d62fe81b49c7f 0x3e3273fc5c91cfd 0xad415d4f47873a 0x3cde2458f368577)) (q (w 0x1b7a143c1ed050d 0xe7475f46df87a2 0x3d6e3178f5a9d7f 0x37e2762c39b1d89) (w 0x39e41884df9984e 0x30127cfc1191f1b 0x4044a14c058382 0x1b7e1ce86dea04f))) (q (q (w 0x3d6a75fc5cf1d7d 0x2f3c7624f5b8722 0x3c360f18f0c9d8b 0x2e9a561c1c11585) (w 0xd2459950298d1a 0x290603d8a40a057 0x2dda816ca45048d 0x40be1098643135e)) (q (w 0x1a0c3e486251221 0xa02341c5ed1a22 0x2f4431586511e4a 0x40c61f0841c9223) (w 0x23f2819c07702c1 0x3c4a81ac8d90b6e 0x70c6d1883f1686 0x358e1188d629687)))) (q (q (q (w 0x3cca6d1c62f066d 0x3147a94f138a4a 0x178478981bb036e 0x8a41c58da30cbe) (w 0xdb441381c31222 0x11dc304491190ba 0x16c77c84210b4e 0x21e277cc3e70466)) (q (w 0x17b45734c4f989e 0x17cc2f68dfe9e67 0x40de74e83969ea7 0x2db677b8b6d1e11) (w 0x38026d3c2131b4d 0x19a414586430922 0x1c7c1cb837706fa 0x1b243658c5d0f42))) (q (q (w 0x21e462782d100f6 0x1642784c8c5120a 0x17f45c64591993e 0x9fc7874b8d8a7a) (w 0xcec1c6830f1292 0xde41b789ba84ff 0x27fc361438d86ea 0x39ae73585fa9e1f)) (q (w 0x3f3a81cc181036d 0x1c647e7c94d139e 0x3f3c370503b8e2e 0x40f60f68fcf8dc6) (w 0x209a13fc2ef04fd 0x189452e503f86da 0x2c4a698c1291a62 0x3b7a11cc3e70472))))) (q (q (q (q (w 0x3ab67f68ab11d5a 0x1a741098c730489 0x47c0ab8127066e 0x2e7e3438b9ea083) (w 0x3e4a53aca750499 0x3d624c2c49b130a 0x5b27acc53d0722 0x17f467150438116)) (q (w 0x2bda671c5650b56 0x18046704af78bb2 0x17d44ce4ce19216 0x70c789855aa08b) (w 0x1c343c5831c8ab7 0x24c218ec75b0eae 0x372438b50479d4e 0x39540af5049872e))) (q (q (w 0x249c49186c72097 0x3362826c7170e36 0x16661bd85f70b32 0x320a827c9d911b1) (w 0xb1c37b4c838bd2 0x18041f95051859a 0x41562928558a0a7 0xcc26d5c49d1b55)) (q (w 0xf9c1d250578c66 0xcdc1b98670a0b3 0x16942d386330bd6 0x293c26d83c9023e) (w 0x416e28c8923129a 0x1daa82ec2a51c19 0x4e47a7505f8296 0x418608f8c589e9f)))) (q (q (q (w 0x206a831c0750fcd 0xdb4408506586da 0x41a631d88d6a0cf 0x1ec574c1ed15d1) (w 0x273c3be87b6a0d7 0x243408f8c628f6f 0x1974362864d02b6 0x23ec7d288910f6e)) (q (w 0x318e31d835510f2 0x292249ac93502b5 0xabc4144a499772 0x3f9c1b6805d0fd2) (w 0x23f416881ed18ba 0x40ee81d8396855f 0x48c7bccf790609 0x3a7481d506d85d2))) (q (q (w 0x7b41b3836b18e6 0x26041b6850c98e7 0xe741cf84250856 0x18c03787330d3a) (w 0xb4457c8c5d18e6 0x109628c81ed20da 0x10ae34e837d1dbd 0x18c28c906d2076)) (q (w 0x411437a4c7380de 0x48c49a50459d3a 0xd9c82249358972 0x1bc63981e70d3a) (w 0x146449a82d100c6 0x416c11d876298e7 0x216c27a8107022e 0x208437b81c1085a)))))) (q (q (q (q (q (w 0xdb41be848d0cbe 0x151c704854b06ce 0x1de41b58c93072e 0x1b2c366894d0e3e) (w 0x23dc45b85190d86 0xdac822506f85a2 0x31cc0b0507186ce 0x23dc7e087e320de)) (q (w 0xabc28c8425116e 0x41c2608a34855f 0x349419b823b0eba 0x9cc59585a48fc7) (w 0x18cc3d9832704fa 0xdcc0e08d250fc6 0x74034903b0fa6 0x28ac43d85410032))) (q (q (w 0x22de48e815a8f67 0x1a7248ec1270082 0x21d443390710f66 0xdb44088a2b10f6) (w 0x3f4c6fe85a68f67 0x1f0c1c283290eaa 0xb8c5678f810fc6 0x28d62698a2b10f6)) (q (w 0x1dd45278e091d7d 0x1be437f8923129a 0x134c5158a3507fa 0xff251ac01910f6) (w 0x1ef631389190f7a 0x643de8d251469 0x3b7c37b87d30d3a 0x1ecc16382d5072a)))) (q (q (q (w 0xd9c1b5836d1022 0x21ec49a887510ce 0x134c515891d00ba 0x374c27a84d88f67) (w 0x41c23dec7310e86 0x49c26d491da02e 0x1ef63a187bd09ea 0x38242a5848d123a)) (q (w 0x1b3449187790a8e 0x28ac3d981610d86 0x219c43a887110f6 0x134c3438641055e) (w 0x376a3d9c3fb0b12 0xa8c52f4a35939e 0x1c643718acf872e 0x176434e8edf146a))) (q (q (w 0x317432f806300de 0xb446edc64d20da 0x21e447d868f03da 0x15043d98905118a) (w 0x1c5c7a989c28f67 0x270e28c8397133a 0x9f411b832d1f89 0x37f6311856120b6)) (q (w 0x2f5c6fe8c310ae1 0x1b8437581c10efa 0x7a412388130dc6 0x89c14185dd06de) (w 0x1c944e1837d1d3a 0x1bc34e86910dba 0x21fc446858900c6 0x1ef2618c89305a2))))) (q (q (q (q (w 0x151c7049045091a 0x1de46498c3d178a 0x7a4491894d0f42 0x317436186c90d9a) (w 0x22342c48c3102c2 0x1f5449a82d110fe 0x190444985191f82 0x224443188890d0e)) (q (w 0x1ece63183fb0f66 0x20b44188687055d 0xabe63187b310ba 0x1ece03d81ed18b9) (w 0x30c646c88fd05a2 0x1464212900711a1 0x23ec3d988d6987b 0x30c416889610d0e))) (q (q (w 0x1a7448e47b3987a 0x5840938c6380e2 0x152c3bc86cd02b6 0x134c43d8a2b126a) (w 0x37f624a887510ce 0x19fc2f58c470c25 0x19343b987a1071e 0x311c59e854a988f)) (q (w 0x21ac24a8dfd0d0e 0x1ece3d98879167b 0x169c36485eb19e9 0x2c041e481610426) (w 0xb44565807b092a 0xabc3d988631106 0x1c642ed8a34855f 0x147428f8397085a)))) (q (q (q (w 0x1a741c9891d1d3a 0xb4447688b311e6 0x35c448e47b386d6 0x209c34e84a9039e) (w 0x2414462890d0fce 0x18c03787b32052 0x41b47f38c5d06da 0x23a23d9c2d103da)) (q (w 0x3f82623c8fb2052 0x38144784cf5946a 0x311e62387b312da 0x35c6467868d20d1) (w 0x35c46fec07b18b9 0x235a75fc2d103da 0xb440f68ebf1bfa 0x23ec6f988e89bfb))) (q (q (w 0x3afc6238dfc9d7f 0x21e46f9886e988f 0x22446f988869bfb 0xabe1578dfd188e) (w 0x30f4623ccd51861 0x376c4864c3d8b62 0x23ec21281ed05a2 0x30f661e8905118a)) (q (w 0x30f443c85b11679 0x30f63268bc4967b 0x1b2428c87a11126 0x1ec24a8161200a) (w 0x218c2d882d11106 0x247259ecb3d1122 0x1a740e7868d0f6a 0x206c45588cf11aa)))))))) (q (q (q (q (q (q (q (w 0x1ec031806f109e 0x41b462e8c3106da 0x1ed666a81ed05a2 0x415441f8b6311f1) (w 0x1a341b688210386 0x1ed62d887b511d2 0x171c478899f0f65 0x1ece59e87b511f6)) (q (w 0x45c2648b63078d 0x362c408862d039e 0x1ed63e9868d06da 0x1f8a427c86b00ee) (w 0x362c408862f022e 0x1c7c1cb837306da 0x213e42781610d96 0x21a442782d50f69))) (q (q (w 0x21e443785b10d1a 0x1eba3d9cb3d0f66 0x368c6a7814b028a 0xe5c1b9865d0c5a) (w 0x58410986cb0e3e 0x1ed603d82d11602 0x213e2ac8db7111d 0x16c434687b51105)) (q (w 0x1ecc4488863110e 0x89a157c2af167a 0x182c4d54227807e 0x28d44a68bd7060a) (w 0x1b8c37086eb139e 0x89c126460b83da 0x1c4c36c860b1562 0x40ec1be82710d72)))) (q (q (q (w 0xb440f6836706d6 0x1ae436c822684e3 0x9c628c82708c17 0x9c4389ccd51015) (w 0x182a3d9c589100a 0xe5c1b3836b0546 0x1b8c558824d05a2 0x1a343db860b8e32)) (q (w 0x7b416887b30ffe 0x1fcc3f88801100a 0xabe2c482af1012 0x1ec4ec85b11131) (w 0x22742128c5d1152 0xd340f682d1174a 0x219444f887d0fea 0x339a157c2af114e))) (q (q (w 0x15fc6ac82950066 0x3a523d9c3bb1452 0x25343bc836b1bf6 0xddc1be86c30d9a) (w 0x1464639899d02c2 0x223e2b287b28f6b 0x3f0c58048f98b56 0x1ed24d5c2d11596)) (q (w 0x335446c47b585a2 0x22ac46a87b5167b 0x34ac2f588f91356 0x31ce1e48c9a96c7) (w 0x79439e8b130b06 0x2c0462e86c90426 0x1ec2d5856502c2 0x2d8c47c8d7105a2))))) (q (q (q (q (w 0x1f425b1c2af0b56 0x194464dc6a1097e 0x2cc42d0828107be 0x28a414a8a5310ba) (w 0x16b42b283bb0afe 0x1a8625f86a09ab3 0x406c6b68c9b0501 0x17ac3da890d0c9a)) (q (w 0x28a42bf82951ab2 0x15942d68a530776 0x326e42e88c5120a 0x40146ba84f30dbd) (w 0x12545808a311d12 0x1e843bc82d11596 0x58436486cd0e7a 0x241464d88d700f6))) (q (q (w 0xcc26846df914e 0x15942d687b29937 0x3c2408f88b49ab3 0xa8c48683350de2) (w 0xe5c1b3899f06e6 0x79c0f589230e3e 0x317436186cb0426 0x23144828c4f1602)) (q (w 0x356446b82d100f6 0xd5445386df11e2 0x10aa36fc2af16c6 0x584338812700e2) (w 0x1db4366894d02b6 0x28ac2a589350ef2 0x21d443384d310f6 0xa043508eda8857)))) (q (q (q (w 0x1a1c32c900f0bc2 0x10ac326901b19c6 0x9f443585eb092a 0x21942d58dfd0f66) (w 0x159436f8879105a 0x26ac443442b855e 0x16ac3d98df31106 0x1594215889110c6)) (q (w 0x2844405442b855e 0x152c1b985110a32 0x19663908775072e 0x17ac30c87a70f4a) (w 0x1ffc69582d1092a 0x16ac3d98df30ff6 0x159421588090fe2 0x3c7c2a542af855e))) (q (q (w 0x1a860838aaa8857 0x52c36fc0831d81 0x56a4d5c23b07ce 0x326c3494b639226) (w 0x1edc47d4ce3878a 0x2e762ec8b9c9aeb 0xcca6edc36d1125 0x152a74ac1e103be)) (q (w 0xe7c527485390a6 0xf9c36f439f873a 0x8dc14046df8476 0x3c7e80b83969e13) (w 0x45c3df4f539d3a 0x28c08b819c9f83 0x3f1605f81ba9f87 0x176c31283b30ae5)))))) (q (q (q (q (q (w 0x28a27e9ca35060a 0x35a7f0c5650b5a 0x3f9e05f81bb08e6 0x403e2f083c10b09) (w 0x28bc6a7811d0995 0x1c0280bc64f097e 0x40ee7d2901b8b66 0x38242a584950f79)) (q (w 0x1dd422e891d0a8e 0x1f0c3e387d10eaa 0x243477b866f0bce 0xd0448288c510ba) (w 0x47c6d1859706e6 0x191431782310b12 0x28822cbc64d0c9e 0x56c3618923129a))) (q (q (w 0x19342cb901b121a 0x24f4330865d2076 0xa5410845978462 0x1a145578f5e9443) (w 0x3d7e2f3868f19fe 0x23ec8078f5b0d1d 0xa6c76f869d03e6 0xdb44138f5f0502)) (q (w 0xbd432f830503ca 0x368c17186330c6a 0x21744628905066e 0x40ec1c7868ea077) (w 0x8c408f8123024e 0x14446f2503b8b2e 0xa043478d490ba6 0x18cc6d1885d1ebe)))) (q (q (q (w 0x209c19b82f50c6a 0x8c46d1865f06da 0x56c36189230b2e 0xe3c6eb890c8ba7) (w 0x1b0c4a6892306e6 0x2b0c3f34dd782b6 0x70479a4ac38936 0x2f442f5885b0c2e)) (q (w 0x152c2888d490d0a 0x193442e81171586 0x1e8481f8f190bb2 0x56c36687790d92) (w 0x174c347864d0cbe 0x165c708903b1bae 0x373c46345d3855e 0x235c2da86df0ba2))) (q (q (w 0xbdc24d84950fce 0x1a3c6c6863305ea 0x174642e82310a96 0x3d7c2f390170fa1) (w 0xbd414085fd0cbe 0x352434286330c6a 0x2434326838f1b1a 0x47c2e885110a32)) (q (w 0x165c708885d02b6 0x174c37f86cb0eea 0x23c22cbc2af0462 0x165e15785971c22) (w 0xabc2cb8e111121 0x12546318be28b2f 0x174e2d9863a8ba3 0x1b7e3bc851914cd))))) (q (q (q (q (w 0x2472561c36d1029 0xedc76a84f10e86 0x26c210842307be 0x29fc243848d0fae) (w 0x228c0018e090a96 0x643cb4c639152 0x247440a869d0d42 0x3be4451800306da)) (q (w 0x1de4366816100ba 0x49c2e8889918c6 0x16cc4518003023e 0x17464548519126a) (w 0x1ef41ab828b2089 0x119c48c83050c1e 0x137c704854b0a8e 0x1b7c4c784db1282))) (q (q (w 0x273c491894d0ef2 0x56c36286c30d9a 0x1a1c45485190ba2 0x21f4451889d0ba6) (w 0x16242cb8003114e 0x1a3480d428b855e 0x193c4c987d088cf 0x2dec32e85978c5a)) (q (w 0x3e0459545d188ce 0x24f431785a31032 0x21da2e9c2310cba 0x1a743e480710d9a) (w 0x368c1b9891d0cde 0x183e46289050c8a 0x1ef636084710b51 0x1f443de855b207d)))) (q (q (q (w 0x368c7c08ef70bce 0x24f4330862f0c9e 0x156e702885d0cba 0x379a2e9ce050ba5) (w 0x52c49e862f8462 0x174626985d10ba6 0x40fc0e1811710bd 0x184a2adc55b1e32)) (q (w 0x16bc2ad45d38922 0x119c44882310ba2 0x231c2598ef88ab7 0x165c32f885b022e) (w 0x209c0e18a951b56 0x119c121836d1222 0x52c7e08f188b2f 0x21741b68597104e))) (q (q (w 0x3c34317459788ce 0x17461188007022e 0x7cc43b83b11689 0x197c34e85d900e2) (w 0x2314482860f123a 0x12647cc86c88c1f 0x30143f3903305aa 0x18cc32f8fa30bb2)) (q (w 0xdb4413885d0c56 0x25061398eae8f7b 0x27341f68b2b1ad2 0x231c3de85a31032) (w 0x209c0e18a950ba2 0x2244118836d1222 0x3b4a2e8c46711ae 0x18bc08b862b0aca))))))) (q (q (q (q (q (q (w 0x209c0a58f190386 0x119c448836d0ba2 0x1a2444884d30b2e 0x2ac7a1459788ce) (w 0x65c0ce8edf02fe 0x174600c81170d3a 0x12643decf5d0d91 0x2db2488d03300ee)) (q (w 0x135c48887e7180a 0x231c307885d0a22 0x8c409181270ba2 0x243442e88c5120a) (w 0x23ec2da88d70d12 0x209c54a81c30b5e 0x368a2e8c46706da 0x67432f80ab1dee))) (q (q (w 0x24d2307c11710b6 0x3d9421e869d1c02 0xb8c2ec85e907fa 0x3bdc6d183370cbe) (w 0x23ec42e88c5120a 0x32a5a2c36706d6 0x1dc7aa84991d86 0x2d1460287e705aa)) (q (w 0x1e8438f8f530d62 0x1b2c4e784690d66 0x56c36286c30d92 0xdb4413836b120a) (w 0x174430788c70076 0xdb441381c3152a 0x1a24486885d0462 0x119c2da88d70b5e)))) (q (q (q (w 0x197c0188df48ba3 0x70c08b885b033a 0x174478c903f0c1f 0x22442cb84670b5e) (w 0x37ca233c55b08ce 0x119c453855b8b66 0x1a4a145c2af0516 0x2b5a233c565040a)) (q (w 0xdcc2f585a7125e 0x416c30f89190cd6 0x165e4a689230a32 0x1bd20d8c1b101a1) (w 0x174a2e8c36906de 0x174e6fd842d0bb6 0x22d425b8c1f0e8d 0x248c28c846909b6))) (q (q (w 0x2a5622783c68cd7 0x3b7a56bc01f0ae5 0x1a745a2cf5304da 0x1d0c2488e9698c7) (w 0x3b026e7c4d70a3a 0x38444044dd78102 0xa2e157828b0fea 0x263a157c4b91c19)) (q (w 0x379672887491fbe 0x231a4a1c1071285 0x3cc41454de7820e 0x1b0c4938c589c0b) (w 0x3a5e14581291c0a 0x1d2426d8381055d 0xc6400189231b92 0x267c48642af8252))))) (q (q (q (q (w 0x185a786c55b1d5f 0x1a142f583951352 0x193424a854b0a22 0x1b243d088f1121a) (w 0x38e41b986cd0ef2 0x3c3479886c3124e 0x23ca79ac28b1d2e 0x11142014f4399aa)) (q (w 0x123c112854d07a2 0x145c37889bb0db6 0x472a88b50a26 0xc37886db044a) (w 0x284245ac1290632 0xdac45a89091cee 0xb9409483210b12 0x38e41bc837506e6))) (q (q (w 0x1de479a8e559e86 0x1b3449389230e7a 0x90c79886c30d92 0x39de1458e971e1a) (w 0x17a274bc3b71e25 0x1d0c2b48f35887a 0x12dc28b81f71ebe 0x352c26f865d096a)) (q (w 0x8944138001008e 0x1b5436d836d0cbe 0x19341b58ed10de2 0x162448288f1121a) (w 0x273c12183190006 0xdd41b989230d8a 0xb941908e3906f2 0x1b0c4938c591e1a)))) (q (q (q (w 0x3d4e14581291c0a 0x32441ca8e7f0c2d 0x12dc28b81f71772 0x40238d4b09be) (w 0x1e6436a86db044a 0xc48486f70de2 0x316417283210632 0x38e41bc83750252)) (q (w 0x374c397876083ef 0x12dc1b680470a1a 0x137c2a38e090a96 0x7dc508851109b6) (w 0x3c347a98f4306d6 0x38e41908c5906e6 0x249c49187a10ef2 0x1b0c36486cd139e))) (q (q (w 0x4a42c48e050d8a 0x39dc14582e50486 0x248c4a68de483ef 0x19ba112c5190252) (w 0x6e236ac70d0f92 0x11d423982bd1de2 0x8944b688928db7 0x37cc443815b0d86)) (q (w 0x4a40fb88910b66 0x389447d41f78516 0x1b2c52088d71ab2 0xb94382870b139e) (w 0x3164757472f90f2 0x1cbe094872f0ec3 0x11942898ec50815 0x1ec5659007092a)))))) (q (q (q (q (q (w 0x2ee430b4d5985a2 0xc28b85131922 0x137a3ccc7990632 0x35643cc854b1ba6) (w 0x1934168865f0bb2 0x243410c86f70e62 0xc841ba83791da2 0x1de41b58e3918b2)) (q (w 0x249c491873d0f42 0x56c36186c90d9a 0x241443c872f11e2 0x1cbe17281290b12) (w 0x1b0c4938c591e85 0x2ccc46747998252 0x1e6643787991482 0x30c416884951879))) (q (q (w 0x30c2520c3fb0b56 0x395452089d92022 0x1e8439e892307f6 0x316436687790d92) (w 0x4a40ad86c3124e 0x21ac4b7887a9483 0x16ac2d88c4692df 0x3164520896f0c82)) (q (w 0x1e640ad86c3124e 0xd343978ba50252 0x1cbe0fb828b0632 0xfcc20380072029) (w 0x2c4c2d183c908f6 0xfec47485650b56 0x25be5d3886a8f33 0x224a520cba7119d)))) (q (q (q (w 0x221c0718c3199aa 0xc641a68ba505a2 0x7dc39788631122 0x1aa471241f78516) (w 0x30f602384de8e5f 0xd32623c1f71011 0x2e946f98c918b66 0x24b45274d598632)) (q (w 0x169c70683c907fa 0x2f7c0968213054a 0xc2c48c5914c6 0x17ac1bd82e50632) (w 0x4b4095869c925b 0x273c3ac83fd1bb2 0x200449687050e16 0x17d47fa836b0dea))) (q (q (w 0x265c48c86710c92 0xb9440283190006 0x16cc121837b0a32 0x299e53387fe925b) (w 0x374e40283fd18c5 0xe946f2c4c10991 0x20046d483bb1626 0x26c77c87ef1ba6)) (q (w 0x4b41098a670ff6 0x31645318bdf023e 0x1c8438686a90eea 0x1f2c49687c90f8e) (w 0xb9418c80031f36 0xdec3ff85190cc6 0x408c37e492d8b66 0x20045dc8e251cfe))))) (q (q (q (q (w 0x3fd42f9836b0dee 0x27ac33886490bea 0x201418c8003132e 0xb444eb837b05ca) (w 0x1fcc1bd892d0fe2 0x311c6ac87ff0a32 0x311c38981f70516 0x380c1e341f783ee)) (q (w 0xa2e2278471095a 0x367c31780571ac5 0x57a496c5af0aca 0x311e3618a679e4e) (w 0xe8a6acc0f9104d 0xf0421d8011002a 0xe9c2674d63878a 0x440058c9d002a))) (q (q (w 0x18c6314c9d8876 0x217a6d4c0f501f6 0x8c42cb485f8382 0x381607888689ba7) (w 0x3c840af4e5583ee 0x1c5c3618da9168a 0x318a73bc0f501f6 0x318e07a80fb024e)) (q (w 0x102c20483ad1ee1 0x37d61e38df49de3 0x216c0ce80af0cbe 0x2be0e18b5b0c1e) (w 0x2062307cb59099d 0x1efc26583e70c62 0x12c43df4b598b6a 0x60401344b19af6)))) (q (q (q (w 0xb5c5b681b91e32 0x9cc0e1885d017a 0x318c0af40278716 0x3bc43a087210d9a) (w 0x9c3f3849900ee 0x70c49688fb015e 0x134c288851d0a3e 0x241407a80fb0cc6)) (q (w 0x21745ac88d7118a 0x60607880f9104e 0x3c4c06a845709a1 0x2f416b80270a9e) (w 0xeb40e940278386 0x24dc6458923096e 0x32a0dcc077188e 0x1c7435786b3016e))) (q (q (w 0x6e40938c630d2a 0xb5424c80771676 0x2bc14d80270fce 0x3d407d80f111f6) (w 0x209c42e88c5120a 0x1342013c8d701f2 0x18bc1f685251ac6 0x15942d78d9f125a)) (q (w 0x198c26981c3004e 0x3e4413885d16b2 0x247a013c18101e2 0x229a05bc06507a2) (w 0x198c34781f7004e 0x414c2d240279caa 0x2e0c319892f0296 0x16a0c0c23716ae))))))))) (q (q (q (q (q (q (q (q (w 0xfb4061823b0296 0x29c6b183a3013e 0x6744a184cf0156 0x2f445ad862d0c9e) (w 0x133c1e283a2813f 0x2e0c31a82f70296 0x2ba04fc09f16ae 0x70c04f85c70302)) (q (w 0x358c5ab80ae813f 0x149426584d10c6a 0x3c4269809f0a5a 0x27e07c882710ba) (w 0x132c11d814b13d9 0x229c42e809f0f7e 0x1a3c078802706aa 0x9e0fb8e550cc6))) (q (q (w 0x1de204fc0411bfd 0x2ea2055c0cd0d6e 0x1742057c07b15e2 0x3ffa061c5d30bea) (w 0x49c05b4181824e 0x9e0138890816f 0x6e632784bf14a1 0x6e4797873f0f9d)) (q (w 0x70c77986cb0a22 0x235c7aa87e711e2 0x4a462c870b06f6 0x12c44fb885d104e) (w 0x1c2c3ac837b10ba 0x4a462c870d0f92 0x1c343ac87c91bb2 0x74e0948c590e16)))) (q (q (q (w 0x36a412282191fd5 0x249c37387170606 0x21e462c82d10e12 0x4a407881d3120a) (w 0x3ec07c83190006 0x4a46ec41d381ea 0xd440e98890848b 0x9e013831903ee)) (q (w 0x1d2415780471ca1 0x74e28c81291246 0x4a43a48c3d055d 0x374c40f42af9246) (w 0x384444e44b1902a 0x136a292c5b31be6 0x149428c854f9bd6 0x26c44c462f9246))) (q (q (w 0x12540e08ef30f9e 0x29fc2a587d7090e 0x318c28c871f0eea 0xc41a88a3113a) (w 0x3c4258862f1c22 0x12c62d98df301f2 0x132c35087bb09a1 0x125434e88990076)) (q (w 0x228c40a854b168a 0x14647088003106a 0x12c438b876d0a4a 0x3d407d80f901e2) (w 0x21a2258c02703ee 0x2b4c12645258d1a 0x932357c07b0c5f 0x1b2437383038606))))) (q (q (q (q (w 0x233c03d86b782be 0x1cfe078852505a2 0x13743d6803b1bfd 0x1a8426884b5077a) (w 0x147c39f83fb0996 0x149407c881f0b12 0x153c07880fb01ea 0x23a239fc92301e2)) (q (w 0x1eee2d5824d03da 0x93410981ed0f31 0x3afa3ccc86f1606 0x1e646b888f91c76) (w 0x286c52287bb8f76 0x134c0ab8c630e36 0x23b4459802703ee 0x1eea3e7c86f05a2))) (q (q (w 0x1c5c37087371b52 0x21bc16887cf0e7e 0x134c29288b311da 0x12c401381f701e2) (w 0x1eee16886b68e7f 0x248c28c80f10a9d 0x318c24a89868a9f 0x1f3e28c886710d6)) (q (w 0xe6c3bc872118c5 0x146424a8a2d0a96 0x2914743439b82ae 0x1a7474e871b106b) (w 0x22ac4e188d118c6 0x3d407d85ab0736 0x23e61688157024e 0x3a7438d883511a1)))) (q (q (q (w 0x270c631869d17a2 0x8dc1cd88ab1036 0x23e42cb8c9303be 0x3d407d80f905a2) (w 0x49c28c894d0b9e 0x25342e787cf02ae 0x1f8a3e7c54f0a32 0x41023f1c8111aca)) (q (w 0xddc74e8a4503ce 0xb4463189c30e36 0x3d409380fb0d3a 0xc9c19487e3073e) (w 0xfec2d886410b2e 0x25342e7854f0f9e 0x146407c80f11246 0x23544558da88653))) (q (q (w 0x10ec1d2459790d6 0xef41db84c1097e 0x108c26583df07ce 0x165c2e7c5b10842) (w 0x152c02e8495090e 0x1b0c38b80f102be 0x165e19485190eda 0x1f3e46a88ab18c5)) (q (w 0x16944e681df074d 0xb420886310982 0x16c42e784cb09a2 0x173c24a87ce8b9f) (w 0x1db42cb854b090e 0x146407883290e2e 0xe6c59988988653 0x21941a68e770a9e)))))) (q (q (q (q (q (w 0x7dc19480031146 0xca639f84b1004e 0x3b7c7e189431e91 0x3bcc14d81c111da) (w 0x3c47aa87e10382 0xc6400180f501f6 0xdec07c881f1092 0x11d4477439b8252)) (q (w 0x12d431883b71f6a 0x233c2e784cb09a2 0x27dc28881b90736 0x1c2c38687590f92) (w 0x3c42d9837b18b2 0x3e440f82e50252 0x1b9c39e87988737 0x1ec62c82d10e12))) (q (q (w 0xe6c09484d310de 0x12c60fb80270652 0x12c446785b1146d 0x149419483190736) (w 0xe6e0fb80f1004e 0x146441e859d01c5 0x355c51e89f68963 0x153e28c837b18b2)) (q (w 0xca619481290736 0xf4425c8f230009 0x248c43f8a0909b6 0x152c3b88a1b0eda) (w 0x3a321cdc519092a 0x384462588630046 0x1dc450d839b024e 0x146443f84950a96)))) (q (q (q (w 0x9f423a8eca8b2f 0x173c31884bf076e 0x220c26584d10b62 0x165c39fc525110e) (w 0x165e0788525110e 0x22343359003131d 0x2534491851910fe 0xdbc1b490448cd7)) (q (w 0x210c431879985a2 0x1df433581271c22 0x12542a5876f0eda 0x3dc28c887f111a) (w 0x3c429288870b2e 0x103475e83a68b2f 0x173c1de86310982 0x1f3e2d884d10996))) (q (q (w 0x3c441885971106 0x221c1cd873e8b2f 0x21f409480f10a4a 0x1df4335439b8b2e) (w 0x12542a5876f0eda 0x1db4258466b8a32 0x19ac44185b1044a 0x21f4094839b01ee)) (q (w 0x3c429288870b2e 0x9e19481f7004e 0x3f0c77380a91be9 0x8c41aa4329833a) (w 0x12c675788f08737 0xaa45794597804e 0x19ae013890c8553 0x327239fc2a31fd1))))) (q (q (q (q (w 0x3a8c1e181a7203a 0x69e2688f190062 0x69c6c6839b0661 0x12fc31a864d071e) (w 0x356407883fb0996 0xaf20d3c1f70cd6 0x8b416b80bd0722 0xe6e0e08ef30bfe)) (q (w 0x1f8e1d580771915 0x21e23ddc07b0f75 0x1f8c3f387bb0736 0x217445384950252) (w 0x356407884d1034e 0x69e33581f70b2e 0x136c26e8517013d 0xe3c73c8330813f))) (q (q (w 0x2b40cf83368737 0xf9c1d287d10cee 0x12fc40c8d6d0b46 0x132c31a86310982) (w 0x21744b082310b6a 0x70452387e6815b 0x23ec2ec885b03da 0x18d45ab8bd10cbe)) (q (w 0xe6c78c83bd099e 0x2b443c885d0c9a 0x235c07880ad06aa 0x19ac0fb8d59034e) (w 0x179c14040ad8b2e 0x17fc3e8865f06ca 0x12fc7da8d6d0cee 0x132c31a84b50c62)))) (q (q (q (w 0x21744b0864d0b6a 0x2b6c1bc8fe8833f 0xe6e39086cd072e 0x133c77983b72041) (w 0x27c3f384b50382 0x2174326858900ea 0xe6c3ad86b711ae 0x3c40cf887905a2)) (q (w 0x231448280f501f6 0x229c172812911ae 0x19ac6ac81a7015a 0xc0a04fc59703ee) (w 0x135c2a540ad8dd6 0x2b43a087791536 0x1ec24a82d10f76 0x23cc708887b033f))) (q (q (w 0x21843e788d90a4a 0x9c0fb809f01e2 0xe6e14d8ede834f 0x1a743f481c11de6) (w 0x2424430806500ee 0xdac45a45979192 0x38e4190837506f2 0x249c491873d0ef2)) (q (w 0x57c36186c90d9a 0x4a448485890b2e 0x165e479824305ca 0xedc7da8ce10d81) (w 0x134425a8631097e 0x165c46c85cf0996 0xb9409485250b66 0xd3459988d88b2f))))))) (q (q (q (q (q (q (w 0x3ec2cb887b033e 0x27c29288f301ea 0x7dc07c882901e2 0x69e01381a71152) (w 0x69a2cbcbc902bd 0x1aaa04fc09f19aa 0x27c44841a78bd6 0x19ae013809f1862)) (q (w 0x14743ddc4b709b5 0x3f607680fc8fc7 0x152c35e848d0e85 0x396240ccb451c12) (w 0x70477948358972 0x152c35e8c34916b 0x19ac40448f99c12 0x137c0218a78925b))) (q (q (w 0x136a497c3d100ce 0x24de07e8a970972 0x24da4c3c0232031 0x1464491892f06da) (w 0x26e449bc2d1130e 0x38443f884950a32 0xc6407885250ffe 0x7dc496880b0fe6)) (q (w 0x3dac52749c38cd6 0x287448c86710426 0x14644938923129a 0x6c205491986f6) (w 0x1db440c80fd0046 0x37448c87170e6e 0x3b42d9854f025a 0x12544058519100a)))) (q (q (q (w 0xb9407885250ffe 0x3747fe4a378fea 0xb442a78987025a 0x28dc3f88a4781da) (w 0x14943ff880b100a 0x7dc4e187f501e2 0x270e496866b0fe6 0x1f3a51bc36d0fd5)) (q (w 0x641d347cf8fde 0x3f477c84cb0d42 0x1f2c40c809b0fd6 0x4b406e87170eda) (w 0x153c48c8f9b023e 0x1fd41a682e506f6 0x1fec2d886410f9e 0x1fbc3f980ed1386))) (q (q (w 0x14943ff8519100a 0x202c0fb80f1125a 0x141c4dd40fd8cd6 0x24b466a80fc83ef) (w 0x1f3e086903e81fb 0xcfc78a481981fa 0x2afc24085569233 0xc41e28e03193a)) (q (w 0x132c25f84d10786 0x358c23f8556925b 0x102c2e385a9090e 0x5b402e89cd009e) (w 0xeac1fd813f0476 0xb476e49c389a2 0x17ac3d28642949f 0x1f9c2d48a730932))))) (q (q (q (q (w 0x8ec03f804f1386 0x1fe4463887902da 0x73452789190c62 0x132c26084bf104e) (w 0xb543e947a589a2 0xdb43d247f985a2 0x1e9640c80fd11e2 0x4402dc48300b5)) (q (w 0x21c09f823b0b52 0x235c3df83e7076e 0x134431884bf10ba 0x3f43d288190996) (w 0xfb402d85a88f4b 0x1e963d2889080b7 0x34240cc3c91bad 0xdb44d149198172))) (q (q (w 0xd3c12180fd021a 0x20dc12f8dd49387 0xe9c0ef81c702da 0x25aa12fc63109a6) (w 0x2144b548378122 0x132c260883704be 0x1e941a789c301fa 0x97c3e78b3884bf)) (q (w 0x3ca212fc89101fa 0x3e4a41bc1050222 0x24b449387e70e2e 0x231c3b087bf06f6) (w 0x71c42e890d114e 0x20dc26584c1023e 0x11d4008476181fa 0x4e43b04837889e)))) (q (q (q (w 0x224412f80fd0f4a 0x1d861b6881e84bf 0x132212fc25f11e1 0x36dc31687a5878e) (w 0x59c2d5855f0cba 0x37cc34690290222 0x5b20b3c525174a 0x2cc589807f00aa)) (q (w 0x23bc14b885b07da 0xc422b865f0f5a 0x1a8426884ff0c5a 0x4340cb819d09fa) (w 0x36ba018c36d103e 0xdb477441978696 0x97c0b388870062 0x27a4150403181fa))) (q (q (w 0xa8625f84c884bf 0xcba1f6c0f11bd5 0x28940dd492d8c6a 0x6ce05e8fe70366) (w 0x25ae3f3807711ad 0x78c21d84bf0c6d 0x1be471249c383c2 0xe9c08e84ce944b)) (q (w 0x10ec00a800b0022 0x3892527c5e11ac6 0x1e0c37586a918a2 0xb940f68faf1a86) (w 0x1ef40b04a518436 0x260e4c18a508f7b 0x2a5e1c58da30cb9 0x236417281291859)))))) (q (q (q (q (q (w 0x200255fc8a91016 0x227c46888fd14e2 0xdac1ba8e8294e3 0x1b3471c815b15a7) (w 0x247c3ad80710e1a 0xf3c09482e509be 0x282e5058408923f 0x297419086230b21)) (q (w 0x297669886270b23 0x17ac1918c9f1785 0x86c5088b1706e6 0x2bc610d8b8495b7) (w 0x1e921fbc3f70909 0xbac70744859a9e 0x29760948a5c8f4b 0xf3c52e4af38436))) (q (q (w 0x12dc70f4b398436 0x2d5e5c98907079a 0x4725acc49d0aa9 0x128c2aa4b8581c2) (w 0x12163168484985b 0x198432e8c951919 0x121261ac11b1863 0xa8261ec65d1b6e)) (q (w 0x32325cbc64f172e 0x15de330865d0aee 0x311e6b18a4f1b69 0x44628c43b074d) (w 0x1a84751862d1fde 0x311e6b18c470992 0x3552631c5771be5 0x1edc0f682d300ea)))) (q (q (q (w 0x33863138b929927 0x123c698c5070a99 0xb061608396891f 0x34126aac5d106f2) (w 0x38c4265816d0982 0x4e409983a29ab3 0x35667188d5909a2 0xdf41604d65821a)) (q (w 0x35c607b8c368583 0x1d0a6cfcdfb0e85 0x36a670487990d7a 0x36d6587861f1f6d) (w 0x11be519861f08dd 0x1972519c23b065d 0x2b844184c8d991a 0x34c62498d309ba7))) (q (q (w 0x14326ecc1191dad 0x1fc0b54deb8de6 0x1cc1d88ba89beb 0x380e0378e909bff) (w 0x21da5e0c06f1781 0x248c4294e0f80de 0x1cc1da4853929a 0x2a6624a8a990802)) (q (w 0x3b242fd826d0f21 0x1c943ca8a99079e 0xa242e586ed0dde 0x434268426d892a) (w 0x161c2b285c48513 0xeac2ec81e50b0a 0x1e45b3861b049a 0x1c922e2c3fb05a6))))) (q (q (q (q (w 0x127c76d45fb8d22 0x127c48546ed894a 0x6fc6b24795894a 0x2a661778aa09217) (w 0x2ee25b3c507186d 0x35962a585470a0a 0x3d5a70fc5ed1bf5 0x1d0c71cc5d106f2)) (q (w 0x2742dd84229cab 0x4ac7554e598776 0x1a9624f86a49cef 0x3b7a743c63114a5) (w 0x34c472a4eab8e86 0x3b2625b8dea9d7f 0x3b5e07d80f50725 0x3b762dd83bb0839))) (q (q (w 0x135631184d50b19 0x2b5a6dac94d1b69 0x1a7256bc87703e6 0x16ec5144ee790ee) (w 0x3bce0a2905e9de3 0x15d277cc0250ad9 0x107a786c01d003e 0x2746bc83bb20b2)) (q (w 0x3c867f081dd08ce 0xfe40088e871325 0x3964150841f08e2 0xe9a743c3bb013a) (w 0x2bc44004f238016 0x1fec3f887f51006 0x2a2e1e78a8a9e4f 0x1742097c4b9025d)))) (q (q (q (w 0xddc5d64f298d3a 0x373e6e785d09e93 0x17425d0c1191741 0x12fc5574f539086) (w 0x108c0278418955f 0x26de4db880a9ebb 0x336a7afc14b066d 0x3b44378869d1cee)) (q (w 0x46c3d54cdb86ea 0x323e0388c8e9cef 0x3d9609383d509bd 0x56a590c4b91641) (w 0x241c73a4f6b9ea6 0x3c1c4d04e75879e 0x3c1e2f689e9129a 0x3aca7b8d04b1ed5))) (q (q (w 0x26a43dc4eb385a6 0x197c5d583148f73 0x17a439484ce9757 0x1a727ccc2950c5a) (w 0x3d7a575c84315d6 0x15f418a4f5f8476 0x240c52888fc9f47 0x3ed623588929f5f)) (q (w 0x11ac486864d1305 0x23ec43c89011122 0x220a7dbc8f111ae 0x234c468886b1306) (w 0x3f7e31d8fb69f83 0x86c7f2cfe50f1d 0x21e4480889115e2 0x21ea7f3c8d711f6)))))))) (q (q (q (q (q (q (w 0x21bc4398a2b08de 0x3f945784feb89a6 0x2ac27f2c21b11fa 0x3f9423588e91c92) (w 0x1cc7fe4e498436 0x3f96096812b049a 0x153c52382d11f9e 0x240c28c81ed06f6)) (q (w 0x392447588ff11ea 0x3ed44434e4981da 0x39267f58e491116 0x236428c837b1ff1) (w 0x234c467886b1106 0x3f9c3438e491f6b 0x350a724c1551fbe 0x193424a89a91236))) (q (q (w 0x21e448081ed11ae 0x4ba48dc89111f6 0x243c26f8c4300e6 0x27a47328395049a) (w 0x1e0c3bd86eb1246 0x4be28c83cf03da 0x37da621c62d0cbd 0x17641b68827021a)) (q (w 0x4bc2b98d430756 0x158c0f6891b121a 0x23ec43c89011122 0x4be0aa88f111ae) (w 0x226448dce731151 0x2b144b6889d1142 0x208a097ce49025e 0x392627e8df786da)))) (q (q (q (w 0x218a097c5c3025d 0x222c3f988831672 0xd342e189d89ccb 0x3ede0978fb70632) (w 0x28ac43d8599123d 0x134c43988750fe2 0x166617283190006 0x86c2358abf14e1)) (q (w 0x4a42a7446b8632 0x166423589031006 0x21bc59c87fe88d7 0x28fa235c46b11d6) (w 0x1fec46c8fc10c8a 0x3edc23588d3119e 0x11ac7da4599825e 0x4bc2cc8fe70d0e))) (q (q (w 0x39d2235c12f1cca 0x1db42ccc92313d2 0x28e42a5806500e2 0x125451c491f879e) (w 0x2afe0cf8aca94e3 0x2afc732ce731015 0x67c2124e75879e 0x39d447a89031006)) (q (w 0x1e1412644259fd6 0x1ec3c2c2d11eda 0x23cc3ff8e7583da 0x109447588e910de) (w 0x3992212c12f12c2 0x21e2732c8090d0e 0x2afc7f54fb5957e 0xf3c7328fb50d0e))))) (q (q (q (q (w 0x9c27dac425025e 0x200c3438903033e 0x240447f88f510e6 0x1094235812f1f6a) (w 0x1a1c3c288f284e3 0x23c43ff81ed00f6 0x9c447588e910de 0x3d22138c12f084a)) (q (w 0x39c407a80fb0bba 0x10963da8ae7133a 0x258446c85190bda 0x7b445588d505a2) (w 0x1fec468886b11a6 0x1e1613888cf025e 0x14642f682d10849 0x7b43c2868711b2))) (q (q (w 0x2354455886b0ff6 0x235c46988cf11a2 0x224a138c12f04e2 0x12547398a390fda) (w 0x218c458887d00f6 0x222c3f988871106 0x4bc23582711122 0x9c661e8dba825f)) (q (w 0x93441983ff0c85 0x27a4375877d0f36 0xb447b6878f0f0e 0x21e448681ed0bda) (w 0x267c138868d11f6 0xffc6f9880887ff 0x37f21ffc12f0b86 0x2cd448644258a82)))) (q (q (q (w 0x93437089e912c2 0xf3c47d81ed05a2 0x1096212863b00f6 0x23ec43c8e751219) (w 0x170c212868d0d12 0x37ca1ffc12f07fe 0xffc48084258b86 0x109446b43ff825e)) (q (w 0x22421ffc12f07fe 0x4be09783ff084a 0xffe43c8dc10fe1 0x2272212ce5d114d) (w 0x314c34e446b86be 0x19c390870d1aaa 0x2bc4644878f00e6 0x243413f88a70436))) (q (q (w 0x23141e782d11ce6 0x21e447d885d120a 0x229a033c84b104e 0x1ec5798a391f4a) (w 0x21e424a80671012 0x1e32033c3cf11e2 0x1254168878f0cb2 0x37041ff87ff1e4e)) (q (w 0x9fe2e1812f141e 0x189c26a8c9f063d 0x3d8c2f5837309ab 0x28242888b171422) (w 0x3fac43284950252 0x2d9a32cc3cf10de 0x2a744c385170a26 0x1254565821d1472)))))) (q (q (q (q (q (w 0x228c40a82d114f2 0x196403d8af3113a 0x19c507800304fe 0xf3c097884b0b86) (w 0x10042b58ece80cf 0x1bac539879b048e 0x2bc43c7878d13d2 0x229c16883cf0436)) (q (w 0x282c1c78c6a84ff 0x2e6c404807b14f2 0x1a3c24a827f05de 0x4bc47888fb10f2) (w 0x1ffa13fc067079e 0x8745b3456b9cca 0x2b2c53c80f7153a 0x23244848829092a))) (q (q (w 0x1ec28c85170a26 0xcf47cf8a71079e 0xf3c579807b1236 0xb046e7815e8cb3) (w 0x207c39086cd14e6 0x3cdc7cf878f0f1a 0x23cc19e8f6d08de 0x22cc47688e9113a)) (q (w 0x15ac03d8af30cb2 0x9fc3438feb12be 0x4bc1e780670b86 0x9fe38f8e5480cf) (w 0x145c28986cb075a 0x4a45dd815f1916 0x170c50784951142 0x3704411880300f6)))) (q (q (q (w 0x22ec480812f1096 0x21cc47a88eb11fe 0xcf44e4456b80ce 0x38c80288a101e2) (w 0x257c24a82d11006 0x1a1c48185c30a32 0x240447588730ad6 0x33ea033c12f00ce)) (q (w 0x14640948a3f1aae 0x19666f08be28ad7 0x1d241bc86c31ed5 0x236456d85112092) (w 0x4a4579856b07aa 0x283c44c82d10436 0x370440d87fb0b86 0x233c46b812f1096))) (q (q (w 0x234c46888ab11aa 0x36a23a4c06710d6 0x3e7c6da881b0eda 0x2264215833d091a) (w 0x257c16887fb01c6 0x23642e185190bda 0x22ac43587490d0e 0x235c46988cf11aa)) (q (w 0x1742033c12f00ce 0x30d443447498e86 0x2e1c336412f825e 0x17642ee87431d3a) (w 0x18546fd84910916 0x1e2c3cd87c50c86 0xb442f68f6d13d2 0x23ec43c8901121a))))) (q (q (q (q (w 0x1a24462890511ae 0x19e033812f0d1a 0x4be03c86e50a95 0x1db44a6900b132d) (w 0x57c36686de8dcb 0x5dc28284f88dbf 0x2a043338e7f0972 0xe5c4978dff1d9e)) (q (w 0x248c50d87a10de2 0x17d41b783690e42 0x1de43b687710ee6 0x146424a854b0856) (w 0x35d20bbc2d11676 0x1dbc3b686e5126e 0x224428c84950a96 0x23ec0bb88271096))) (q (q (w 0x13e60aa88c5120a 0x2ebc2f585110855 0x3f2333c64d0cfe 0x5dc27c88271096) (w 0x24144628961121a 0x235c478806711f6 0x26a476744f990f2 0x243432687730f42)) (q (w 0x2e6c58188088cff 0x3afc2e888a70546 0x1e9c39086eb072e 0x145c2898743178a) (w 0x231433f854b1a62 0x19341688495120a 0x2bc40442a3921a 0x3b3c3cf8a1b037e)))) (q (q (q (w 0x4646ec865f0bb2 0x2be32688f1092a 0x243405782a3104d 0x1a3a057c87911e2) (w 0x2be05782a38cc6 0x43432681bf1da5 0x24341b688270cff 0x2bc07e88910546)) (q (w 0x2be27c88d700ce 0x4be1678497025d 0xddc113836b1d31 0x7b41cb824d14be) (w 0x89e39082c10dd6 0xa8e486837b0849 0x12541688beb1751 0x1cf437388fd084b))) (q (w 0x1b9c21244f98f42 0x9b2212c7a10e7a 0x10942a584650a26 0x1de474484951536) (w 0x1b24366873d0f42 0x9b603d812902be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,1333091880732368901),(19,8523206493558146785305),(23,98967322140813),(24,1144041311025496151),(26,7342691439533838475398),(28,59243416400319521383055493),(45,69823804943402543954854023),(51,1035953272043929687),(62,178283314408939000453610389508),(79,8523206493555462152217),(80,11879645328),(85,13023761630398553096200),(86,15975119085003753037832),(87,9150612004433703534679),(91,423386198627786759),(97,4549901980283292397362930326199211641780322333),(111,126033542186047456325828627),(113,4685909891718528237593),(117,4685968444013859700798),(118,548888),(119,1121522214787014809),(126,127005673848919),(127,886453927976544622506294968343),(138,130307430326444),(151,3579091728799552012305),(152,25994340335139282386731012),(179,136904701649049),(187,2576128493481046649932570027171869),(192,1261055727171215367),(193,67103426624814251550908551),(198,85837127758382136922685460),(200,62870636581021727692275848),(203,136904701190297),(207,29319661187915495556456469),(210,122606083801228),(211,1148555358832615535),(213,14430085321),(214,14899929223),(215,71637304344289428509073540),(216,67405289009711401925705864),(217,42207532655818064223487422742362464392),(218,8818584112558756855958),(220,14899962013),(233,8376949633909305832046789602254852),(234,1040449724912705683),(235,1616862093402497118),(236,15939896475752556265520),(237,1121500773102297223),(250,10773132750418941878276),(251,17614238568165740544017971682778382365),(252,10773348927599370608644),(254,7047480487808664354949),(261,810742502202318980),(262,1026915284316102788),(263,1026919682362613892),(264,1026919682631049348),(273,262460819745340580137078677510),(274,1022608598670229528097451335705),(275,8782597827191449590630946798174249),(284,9187519006128850985095),(286,819750800968704134),(287,1035923583082487942),(288,1035927981531652230),(290,115465033918153988346667033),(303,1022569606016082725675769102377),(310,311990209561103751917900996633),(311,1040449722765156487),(312,1153046864033546393),(318,9187550532977523703905),(319,1059708713483270558811305730077),(320,102266259734690),(322,1657385143259996197),(323,7261835529744121302002566739337220),(324,13154623641),(325,68917073734766663411753157),(327,574473093789347041394067308676),(331,1067448230181314708),(336,1794244),(337,1144050656941908031),(340,1657454959228485679),(342,105015844151461),(343,8376949633909195151582347344945156),(349,8523413693230765957263),(352,175930383654953),(354,4685968442362444505105),(357,1783483730447704105),(367,123159329702032),(368,1482899),(381,837769598330101906),(385,10920711208807335895048),(398,12654930343813439741990),(404,8412616105508497162385),(429,124258908332187),(430,136902688022697),(431,140754199961781),(432,140754200338633),(433,15101255833),(434,1126004372998078621),(440,3910970980995202121756),(449,38085074311363111413989420),(451,1148522920622260386),(452,140200551743650),(454,262470492037476332793527459869),(457,1842008532686258180),(460,80273342496835),(461,222113093730357),(463,1540300898059345987),(464,9187383865151929393302),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(473,1459208065542299652),(474,1459221259950268420),(483,1026932878649892996),(486,1612345298024783945),(491,12027664488512367419398),(492,807160482324201356930176049158),(493,12027736550504854511622),(501,8191322758109539254407),(502,679957),(504,4665484109443757495728421985124487),(505,963883583378350214),(506,1035941177416278150),(507,4827783005190447967763901656973446),(508,1035945575865442438),(510,11363649242107861958661),(511,1153021021683777560),(514,14899929241),(519,8523395679379461947524),(530,15680187379546696523784),(533,495449291633590320),(534,15053020595190753755202),(536,923326993851793540),(538,932334193106534532),(540,986377388634980484),(541,119860593524899),(545,279245718563225617),(547,1657385141381210181),(553,554659404659050867546205044872),(559,202317387915335),(560,1477288986048847945),(561,13209454080476299665487),(563,1044962122512277637),(564,1860056470931497033),(565,9445854485203955482678),(566,7933005284632488460420),(567,572013783833829449),(578,138004011778248),(583,1585320400316342301),(600,16644030560),(601,9150490364358582894632),(605,10920936384940078211079),(618,272377941987911969985345806358),(624,2695489),(625,139648446742581),(636,1052325808594401567112666882056),(638,14094147737),(639,14698111124),(656,12913288357382778961998),(658,16711950484),(674,38386973855493775927353414),(676,1661881595122647120),(679,4685909891718528278550),(685,136904701649065),(686,122060489285767),(691,1044961021591625926),(693,4685936918815998140441),(699,17181778149),(712,31133049903827740552118294),(714,262474118261451783078127394822),(715,3579091732646768853000),(716,562163585951727637223389267108929155940356),(718,1585328098240086065),(719,226505905651804),(738,61151141169391593008600843702168264721),(743,1121523314768552084),(744,222108462727197),(745,555404300916011506268322922775512043036738),(746,15436906723),(747,8191322743814277611670),(751,1639370194458083372),(754,1261048029516054545),(756,130307430383788),(765,1463706163987136516),(770,139654017630382),(771,1153061707775983790),(772,139654017433774),(773,8437744869238758282679788591456292),(775,12618455733313997422614),(788,30528992813381748808515604),(791,1771072098453726347272),(801,202317522141225),(805,1787970838340345860),(812,455617249491425565976748564488),(813,9408960999255694549160),(819,9445881488104384757808),(821,1040430480170344473),(831,140203034648729),(833,4685936917165052977190),(840,1751936540138848260),(841,1044961022799282309),(842,1769950938648330244),(843,8412530502476195242009),(844,1121500773102297238),(845,1751958533056086060),(846,1823994134176776196),(847,7748447747163028619411),(848,1286291),(849,15053034108739421585474),(850,8560329695528098078856),(851,1540278906014556182),(852,3547445),(853,1148555359906676919),(854,14093884489945752133694),(855,2693440830086112813078),(856,3318031),(857,3481873),(858,3514641),(859,16020038181986242775916552),(860,1769972931565568044),(861,1612345298024652847),(862,1585336894333083677),(863,279253416688271382),(864,139654017458350),(867,3449113),(869,3514649),(870,3547417),(871,3318043),(872,3416349),(874,1400689311288639550),(877,34730280319139297086324912641604296846),(879,38386973832968077383483400),(882,1589911414473736247),(883,3481897),(885,3547433),(886,8043721778971679006760),(887,14499618272979467206722),(888,1783483730447679532),(889,12876304794493026664514),(890,1819512527466643500),(891,1842030525603495980),(893,2531609),(896,1153058409375260841),(897,2548009),(899,3449143),(902,3547447),(903,8191210140627239051399),(904,14462814841979846180910),(905,136899399237656),(906,125908511432852),(912,3547457),(913,3252549),(915,3252551),(916,17181548741),(919,15975335260535250034708),(920,3318087),(921,3318109),(925,3023177),(926,3481929),(927,262463237929052725169335877636),(929,14942340130748496445506),(930,1878068121400131634),(931,14610298737421724516418),(932,32039854985043497655320605),(933,1544801748974714930),(934,3318111),(935,80273342496875),(936,55617266207346330241761414),(938,3449175),(940,3514711),(942,756685010740740136),(944,123155772080181),(945,1026900988382969956),(947,311992929939422362203222278210),(948,900800198816596040),(949,1143994578694602878),(954,3514721),(955,963850593599782998),(958,3416421),(959,3481957),(960,71335072983970160288530573),(964,3449191),(965,3481959),(968,32946918338680239438708780),(970,9371927889075674161278),(971,819735405523927094),(972,14905541226990418599965),(976,3481969),(977,1035908187637710950),(978,2150098842696874529921138170052612),(980,193529012559952),(981,684627416702812184),(982,1008886589873487968),(983,810728206269186100),(984,657604719426961424),(985,8560320698774204088488),(986,21103725760614549155751579856371130388),(987,15385737534507267203092),(988,13135207735917944414249),(989,1540282755714834454),(990,2951807853050911162376),(991,110511791440006),(999,136349710721077),(1000,136354073264332),(1004,1031424932129874068),(1005,7261734054629727131314445433454662),(1009,1540300897656692758),(1019,1035946125218201747),(1020,11275468849),(1027,981897982155882520),(1030,1603396922843611172),(1036,6235747176925075923015),(1045,118210788761747),(1047,815240603264663684),(1049,13134545706772720951337),(1050,1540282755446136851),(1051,1076480171736342663),(1052,14429888665),(1054,4685968444013389733913),(1055,140752589545632),(1057,14942159953224739758086),(1059,262471399174585426130516852764),(1061,17181352093),(1063,9445746390566494797876),(1065,124834577955048839111696463),(1066,968389381894627481),(1068,3210102802481504526356),(1069,1067478466751078548),(1071,1153046859469717649),(1076,2097300),(1083,1261037034399662085),(1088,1153045213155164305),(1095,8560329707622726271144),(1098,15369691337),(1099,138001058799764),(1106,8560226109437932347527),(1110,77075810226508334890238102),(1114,783715406141620369),(1115,3468379737509561810964),(1116,1035926878865449012),(1118,828761849185247365),(1119,1396185707164614678),(1120,1333157302144147464),(1121,950367834143244420),(1123,136349240836228),(1125,1540278906014343187),(1137,981902380337037398),(1143,1008926177124515936),(1148,8032705751221024315005589015511069),(1155,12618036865012607426579),(1157,110511791513753),(1159,12618036868861838114889),(1160,328801257382903825),(1161,2892057),(1162,855785096552554646),(1163,118211594543254),(1164,7674566190327542120583),(1166,1819524075560353845),(1167,140212620182001502745039476981979731525657),(1168,1148536116574019782),(1169,3383639),(1170,170428262178854),(1171,3383607),(1172,2287643992258225815572),(1173,1044961022799356068),(1174,950363987329343654),(1176,1720444884832018494),(1177,905307647808536721),(1178,423386195406520339),(1180,1396183508611162134),(1181,1860056471401062422),(1182,2097379),(1183,7416419867934143488133),(1184,4706083583113257596556229586518148),(1185,10738704531),(1186,2056340),(1187,1396149973036736534),(1188,17181958380),(1189,140202162667673),(1190,3383679),(1191,1013428127551529110),(1192,115462211281029),(1193,136354408882380),(1194,981885336094474395),(1195,17114800364),(1196,122060489285782),(1197,1612349146651205702),(1198,14094344345),(1199,136904768397465),(1200,2097407),(1201,3579091739247999860758),(1202,3137889),(1203,4686022490508124471376),(1204,101715093651496),(1205,1117002668414541833),(1206,17114800360),(1207,9445854489051373568040),(1208,1008875592609431624),(1209,17114521750),(1210,13245226163519336554518),(1211,1148519072331514006),(1212,1153058407294894249),(1213,1148519072331612310),(1214,1049422282772512792),(1215,8707894651363880632489),(1216,3579091739247999860806),(1217,77380476291299412604788777),(1218,53332488470545),(1219,3578997139463481761797),(1220,1932097572764876880),(1221,1040449725517078678),(1222,75264155684704446714396840),(1223,115465033918161135642271766),(1224,1761428),(1225,14094541001),(1226,122060220735623),(1227,1720444884831944759),(1228,14429692057),(1229,108210298332287599078989862),(1230,572017632124321840),(1231,2089185),(1232,13208364209366475923529),(1233,833251703238492188),(1234,13758963860),(1235,13208364209366677250121),(1236,2048109),(1237,1040442027123286151),(1238,3137905),(1239,3023207),(1240,136902688047273),(1241,136349710721076),(1242,20871364656),(1243,1143996227424518168),(1244,226505905651792),(1245,262470492037476332793191841836),(1246,6789226075724801294471),(1247,12349513875),(1248,896315842521899142),(1249,137452779569315),(1250,140749368049826),(1251,21476401200),(1252,101167352160404),(1253,1044947826982305928),(1254,1044962122310688903),(1255,3416373),(1256,118211594494087),(1257,13154623635),(1258,1387207095077863444),(1259,25703202864),(1260,140204444549304),(1261,1153058409375244457),(1262,118210789007510),(1263,1044936279962443912),(1264,2097261),(1265,1400689311288770615),(1266,8301741982433502462088),(1267,9408852891972372971662),(1268,3383655),(1269,1720444883154198590),(1270,950360688727212182),(1271,122060489244826),(1272,4685968442363652587568),(1273,70126220762169645747732615),(1274,1603389776487817314),(1275,115465033918152339079282710),(1276,15237582613719651172374),(1277,1121495824964198548),(1278,4686022494356415168604),(1279,1860016886029533206),(1280,1044945623596015685),(1281,6493974569610130817159),(1282,136904768413877),(1283,1152991330977955888),(1284,3579091736498750930966),(1285,2951807853050911178760),(1286,819728808319303699),(1288,140204444467390),(1289,123709488234653),(1290,15369142405),(1291,14899929238),(1292,1121498015665127448),(1293,3449161),(1294,1396185707164614694),(1295,3137879),(1296,1067478468093321348),(1297,279249567927812104),(1298,15200572009439448866836),(1299,628941247698974383220416757902),(1300,1044961022799585444),(1301,9371909852130196578344),(1302,3579091732649990455304),(1303,137454121574547),(1304,193520556802121),(1305,8523251547150365376647),(1306,15385071001762416369684),(1307,85772107948056),(1308,3579091732649990471688),(1309,140754603065566),(1310,3137847),(1312,9445854489055131861064),(1313,1121496924677243028),(1314,3449129),(1315,21103644608690191010825628886476455957),(1316,129672347174268019105546306),(1317,936859236700397701),(1318,103374594981762691779313686),(1319,71637304402850518121283736),(1320,3984960646211910934569),(1321,1044961022799618249),(1322,175930383720496),(1323,1396149973036736550),(1324,436900845800964164),(1325,139654017458353),(1326,3800421130838347137049),(1327,10920927384338698674214),(1328,9187302802008508219542),(1329,1396185707164639270),(1330,124259512500402),(1331,10331293653154673139734),(1332,188572754493532),(1333,75264413966151874183225470),(1334,21475344425),(1335,1148555905367113890),(1337,3514697),(1338,29319144656560684773179400),(1339,24181209932205710035435528),(1340,3578997151558109806600),(1341,3579082721599223398408),(1342,455617249380587450256148602888),(1343,193520556818449),(1344,1787965337157812228),(1345,12282208403),(1346,9408839379524223475862),(1347,15975128092203007811592),(1348,1261030437330010129),(1349,99135717629532080812924953),(1350,153941761531924),(1351,1008921229187940551),(1352,9371914346387263750270),(1353,101167352160420),(1354,1026935627428962436),(1355,1153022121666199702),(1356,1148542163887775925),(1357,12101501001654193168409),(1358,3579082725450735730696),(1359,1477234008990990404),(1360,140202900865202),(1361,1148555359906676799),(1362,3023201),(1363,486442092244631600),(1364,436899746289336328),(1365,1212563),(1366,1157562008733728868),(1367,17114554525),(1368,1333121018595975206),(1369,136901480063109),(1370,136904567095465),(1371,571987392601653286),(1372,436899746759032880),(1373,180871340654600),(1374,1860056471401062438),(1375,29319661187924842210730009),(1376,109960827248721),(1377,100066027552821),(1378,136904768413849),(1379,136901480063140),(1380,279249566853939208),(1381,3578997151558109700116),(1382,3579082725447514095624),(1383,96724986496554672675217449),(1384,15237582613717973393446),(1385,3456759802610970305608247312536236396311126020),(1386,1157564758922084448),(1387,107604728577300715888910341),(1388,1040455766186188839),(1390,2629913),(1391,279249566853939220),(1392,12349513891),(1393,14430011540),(1394,136904768299161),(1395,4058770141607484588068),(1396,30527332525343722908581896),(1397,1002816059322052934992117514246),(1398,1261048031395127301),(1399,15101255863),(1400,108202661339699891323461673),(1401,3800421130838347161625),(1402,1661854653530554376),(1403,71632581495848822443917348),(1404,572015983326904356),(1405,1121500773102272665),(1406,1603340847750209572),(1407,136353871896759),(1408,2693440830086247030804),(1409,10920801280799883444249),(1410,1612349146651058246),(1411,15237506057473788264470),(1412,1153022671824756909),(1413,1477220814649696264),(1414,7674638264415596716168),(1415,1720444884832018526),(1416,3137895),(1417,1121523316177813670),(1418,779210707002622097),(1419,140204444598494),(1420,1013428127752904902),(1421,84627611602420354080899078),(1422,118210789040275),(1423,14430027926),(1424,1540282755445891091),(1425,136904567234744),(1426,486428896494166033),(1427,60150848751903525773131908),(1428,9150413823508835655814),(1429,139654017376430),(1430,108211478892378172974243878),(1431,4058770141607283441712),(1432,8781695141208258961583),(1433,136904701452472),(1434,1612358492500041798),(1435,4058770141607283261478),(1436,3800421132487614603289),(1437,572004986734059568),(1438,136902620463176),(1439,1612358493842235462),(1440,100617461989529),(1441,9445746386166904717336),(1442,1819630179841818677),(1443,140752589553759),(1444,14899929286),(1445,576949881706115761722038304918),(1446,828750302635278469),(1447,9933234309),(1448,136904701681848),(1449,101167217918105),(1450,101167217918085),(1451,32704912707004740904179855737169377780289610235908),(1452,1153045214564835529),(1453,6420241645858012242068),(1454,138003609215111),(1455,12101951365465422241817),(1456,1477220814515478536),(1457,194065480204308),(1458,1013430327111630998),(1459,144295842350413746536595093409384898805764),(1460,8523224525002509566087),(1461,1143993478645424169),(1462,549700692145365843807141281937),(1463,74961075566961964667256977),(1464,8449437547608159715461),(1465,828762948898250902),(1466,38387195193896963441565704),(1467,1612349146651205670),(1468,1148541614467727510),(1469,140752589545673),(1470,945894395664112099662886658142),(1471,1657394489109307440),(1472,1148555356684542047),(1473,8191183131675536392342),(1474,6641530511650326749316),(1475,1933435),(1476,1007725),(1477,684626311486185496),(1478,9408879922918737887377),(1479,1261030437329993745),(1480,124258908258427),(1481,12618036865013211799574),(1482,77077802650529023699435670),(1483,140753126596827),(1484,495449290224156720),(1485,140200014946457),(1486,1153047411842908269),(1487,1148554809546883234),(1488,74961813544814053623570584),(1489,136902688039081),(1490,16711950520),(1491,140754200355017),(1492,1477234008990973960),(1493,9224398969732150476948),(1494,2150190453584585897409895756611588),(1496,1153046861281927336),(1497,14647012062339038109700),(1498,13208440770560342286377),(1499,1148554258851373237),(1500,15053020599039849799746),(1501,29319919473858824393400328),(1502,1657385142790520909),(1503,138003139313814),(1504,1261030437598470149),(1505,13208364209366676987945),(1506,202326917382192),(1507,9408654724793481052317),(1508,154487894032464),(1509,1153061709117513823),(1510,14094344325),(1511,24696938544),(1512,9224403461786435862685),(1513,14698602653),(1514,3023129),(1515,15938558890169411821616),(1516,237511289471024),(1517,1261048029516054535),(1518,13209309965288424849455),(1519,1396163717401862163),(1520,1396149973036507155),(1521,3579091732646768836616),(1522,140754602877118),(1523,13577258545797690425381),(1524,9408956492909435797708),(1526,108313439338637),(1527,14094344349),(1528,14429888669),(1529,140202162667718),(1530,123709488177287),(1531,1040449725516660871),(1532,13208332681418425950249),(1533,7674777890300112208007),(1534,1396183508611162150),(1535,1589840494832894014),(1536,136353871487108),(1537,1720341),(1538,779215654804922503),(1539,24696938576),(1540,193528073035870),(1541,7932996253789706584092),(1542,13023973324872827199510),(1543,8412661163496614133917),(1544,118211393142934),(1545,1720444884831576111),(1546,153941627314184),(1547,9150400304462475493524),(1548,118211594469559),(1549,14094708658021262041135),(1550,127008492937417),(1551,1603336998251765833),(1552,2804229396311583113222),(1553,140754602934455),(1554,14899929271),(1555,195720251220004),(1556,10920801280799883427865),(1557,1396146124343336982),(1558,1153045214564819145),(1559,1396170314471628822),(1560,140752790814852),(1561,1603340847884836932),(1562,1153046862355669141),(1563,17614157431096058850378155918396276740),(1564,968378385771675814),(1565,140749636403348),(1566,140752790888648),(1567,107607384908447333017559113),(1568,8781695141208057897161),(1569,1933523),(1570,14429618245),(1571,9445764409914551599256),(1572,945865335302799494),(1573,19949194611138482535448580),(1574,108312969494662),(1575,10331293666348812673044),(1576,65894242622850078675615876),(1577,1396163716931960851),(1578,10920927381589449711621),(1579,127008023060630),(1580,1396185707164639254),(1581,1265537886321950728),(1582,1771072098453726330888),(1583,14094897809208564785231),(1584,118210654806173),(1585,140754200338657),(1586,118207567093831),(1587,1044961021792952484),(1588,1720444884026376251),(1590,65894390187793823386845316),(1591,12064648055249806393410),(1592,1044945627757215825),(1593,1477290092405530632),(1594,1148548762098712766),(1595,968389382095954055),(1596,122060220711062),(1597,108207052178234428816678950),(1598,64983341896018968130560008),(1599,63473212927221098099327446318045315116),(1600,1761476),(1601,1026932876904857762),(1602,238045945315336),(1603,235851754471504),(1605,2951807851951399550984),(1606,2097348),(1607,12101519016052702519301),(1608,75264229494182245739954328),(1609,77374978936352478427512849),(1610,1067478469435760772),(1611,6789217058628868120709),(1612,6653437517734143567478510691319833),(1613,13154689157),(1614,8412697195593711812756),(1616,122408425186410819356295234),(1617,119688342092277903713206338),(1618,1761301),(1619,118211593429015),(1620,828746454143139973),(1621,122060220588185),(1622,127008023134343),(1623,1878060425020194884),(1624,1010270297291035981310715248688),(1625,1771072099553237975048),(1626,118210990350469),(1627,118211594543305),(1628,1860056473280561214),(1629,1121496924677243013),(1630,63476206507170135196876932),(1631,70126220951332925597876358),(1632,532377692803725949911637147703),(1633,1044949476249747589),(1634,3800308532600855928854),(1635,27649359920),(1636,226505905651785),(1637,115461875736723),(1638,4685936895723636596744),(1639,131407076245695),(1640,923325895078477969),(1641,12027664488512367419431),(1642,2089209),(1643,116010624778388),(1644,1396172513025081391),(1645,3456759802611396243639982158753626492445540356),(1646,3456759802610970293228846808983953707041439748),(1647,140202431144134),(1648,12618036865012607639574),(1649,127558718603397),(1650,1076488417469587590),(1651,905318094377099412),(1652,140754199847065),(1653,140204444491960),(1654,1035950524204638342),(1655,7416419879479216906373),(1656,1540353673946349638),(1657,101167217770649),(1658,33249444991014926211686420),(1659,31133418946813199999639560),(1660,6789226075723727536263),(1662,887310291930628229),(1663,140204377366732),(1664,7932928714642126086279),(1665,1657384043010195473),(1666,63778253305456582278062212),(1667,59380138213393),(1668,8486470663288422318214),(1669,9482775003198496850098),(1670,828750302635163783),(1671,101165338599559),(1672,1720444883556876350),(1673,202866405638224),(1674,495449291499372592),(1675,7932928701997742358663),(1676,828750302635262087),(1677,828762947891413139),(1678,16779092141),(1679,1661888742552027174),(1680,55616491367525793297211525),(1681,1121526065091354820),(1682,824251100920053800),(1683,815243901531111464),(1684,6004048859930054122425796314603556),(1685,1121527164602982497),(1686,136904567087273),(1687,33249260510085932839911446),(1688,193520556679197),(1689,210563859578960),(1690,1720389),(1691,15369650377),(1692,38387195193896963441631249),(1693,38387195193900813410025480),(1694,1616862093402554430),(1695,118210789040263),(1696,828762948696596519),(1697,1603340847884836900),(1698,3579091739248268337174),(1699,436899747497435158),(1700,1148555359436914863),(1701,12617964804669589348377),(1702,1126026915805282482),(1703,1720453),(1704,887310293809660038),(1705,11437553330685045284889),(1706,14906410421715883859997),(1708,905312596281991316),(1709,70126147096801536703266948),(1710,9445881521098660233422),(1711,4848070369274782622717381442863238),(1712,1616862088905768998),(1713,125908712800453),(1714,123323420585954960468361245),(1715,13490167941),(1716,139654017433777),(1717,123709957996689),(1718,9408884439714182586569),(1719,17114521753),(1720,17614157431096058850378158117688090630),(1721,8191295734861366821014),(1723,71335183677961894102401192),(1724,125907571515539),(1725,15369576596),(1726,125908175888532),(1727,8560329699926145007752),(1728,886453927976544622506294968326),(1729,1761413),(1730,86321931649164),(1731,1121495824964198533),(1732,1616862093469212710),(1733,16779256033),(1734,1148518522240155798),(1735,175926021529617),(1736,125907571744921),(1737,1720444884832075831),(1738,140754200355045),(1739,202317522083857),(1740,140204444549345),(1741,122060220809351),(1742,118211594215559),(1743,8215321714056394086118746592215106),(1744,1040453574143393927),(1745,1130507972356915350),(1746,4058770140507771895876),(1747,11806740463772523429927),(1749,123708951306400),(1750,2097371),(1751,136904701313193),(1752,67103316034428948330987652),(1753,123709488226502),(1754,124828380101258145113555031),(1755,17181581517),(1756,16711950555),(1758,136904298856601),(1759,17114800312),(1760,140754199945369),(1761,1148519072331612326),(1762,99516138307731),(1763,1013429776953188487),(1764,15237433991081979469849),(1765,828762947891437631),(1766,6789194545579406041221),(1768,16040902799),(1769,12349366324),(1770,70126220951341722898841734),(1771,7305671852795540676743),(1772,1148543261453058205),(1773,139650057355293),(1774,6789090952341408063624),(1775,950360688592978068),(1777,10331005444226245926920),(1778,1605779),(1779,1116979029250982020),(1780,1044961022799421613),(1781,32039965719552235623956508),(1782,136904768413865),(1783,15906668685),(1784,136904298651801),(1785,16712007905),(1786,55616491349509745386070151),(1787,126454307012661),(1788,7220787912409933663549492291813412),(1789,1720444884026613847),(1791,12101519029247043510277),(1792,2576128491667288936085707345477676),(1793,123615875086324775648419849),(1794,2097173),(1795,15235317908),(1796,193520556818509),(1797,3969679664935280474793129573946818688950059052),(1798,252559716987521837668862312452),(1799,1261037035473543173),(1800,136904701305001),(1801,1121523314298642585),(1802,8412679160296561352741),(1803,4685936921015491215398),(1804,38387453493361538199175216),(1805,1657385142522028080),(1806,14093884489946423287870),(1807,1720444883556851799),(1808,12101501009351378804804),(1809,122060220588179),(1810,11363649242107862130708),(1811,69521425950597087591841926),(1812,125906363785385),(1813,8560329705974398263431),(1814,119687567288493311217205314),(1815,1031424932129742981),(1816,13490135173),(1817,7674750867053080649861),(1818,114362699792517),(1819,115461875736709),(1820,1819630178432114717),(1821,10920927384338698674184),(1822,1071984270166999175),(1823,262474119257666047147497807878),(1824,828750302635253896),(1825,11437445230550093045801),(1826,9187541524128665772196),(1827,272377941692741541310297989142),(1828,1035943373284622389),(1829,38387195256937462955900969),(1830,12101528030949210136644),(1831,15237433991081509568537),(1832,103367843486942513972305945),(1833,269899643983874462136911577092),(1834,792313664997628419433094897693),(1835,15385134050510213890067),(1836,1031438677367398553),(1837,7932928714642595979400),(1838,12282405017),(1839,1720444884832018479),(1840,195719848542253),(1841,224857241853998),(1843,212949263467218831024366600196),(1844,402911936794586905668454704529741002719236),(1845,311994441502579288907440308268),(1846,1035941177416278183),(1847,140754199961753),(1848,33249260523574189116170278),(1849,572013784035156041),(1851,6678405983749633261592),(1852,1466516),(1853,1035886744006369328),(1854,887310293943918725),(1855,32946955232168386186657838),(1856,1035941177416278159),(1857,28317776302989068642130713966038496449290116964356),(1858,810742502202318997),(1859,70126184071364374428983449),(1861,210015244632123),(1862,12101424440460393652249),(1863,17613609726801645310645872814238875652),(1864,15089828501747556081668),(1865,119988322751631005075972102),(1866,101167352012950),(1867,1117016417612931269),(1869,262474118076930293647676858374),(1870,1819524075560099884),(1871,115465624213971494951764030),(1872,14094924830806597222462),(1873,15369216133),(1874,886420685468218481171663208511),(1875,1612356293946564646),(1876,1860056472005361702),(1877,32039854985043497655377966),(1878,6003855716497035109320900632264708),(1879,16644841598),(1880,17614319690372888063741565640026431525),(1881,1333088032106160145),(1882,1720504808551333982),(1883,162730472685576),(1884,202317387923473),(1885,402911936794673563889425295793762731180036),(1886,8560329705973257527431),(1887,7140200494150643926110192521371677),(1888,7305658333200229924999),(1889,1216014784571498502),(1890,123324010841229073163264048),(1891,104465954168995),(1892,262471399063913968887514284060),(1893,981897982156111924),(1894,855785096552456327),(1895,202317387923497),(1896,1819512527802261548),(1897,1126025261906894996),(1898,981897982156128310),(1899,15089733919008555704326),(1900,1035947774888738918),(1901,981897982156013608),(1902,8449545644995675234440),(1903,222108462784558),(1904,828761848916811924),(1905,1603338098971279396),(1906,77078245408419437031456921),(1907,1002816059063739968965534875654),(1908,88520954478620),(1909,88520953921552),(1910,756693258352263196),(1911,6494042131851214160008),(1912,1031448572972048548),(1913,1144014920800567422),(1914,14315123785353289572356),(1915,105015642783906),(1916,13134568224772870938629),(1917,1125995025337131156),(1918,71637415024765417651994760),(1919,1153061706031095904),(1920,1657381293090275375),(1921,10847144917140509089798),(1922,1008906931979452512),(1923,15237582618667453587518),(1924,8523233532201361793186),(1925,1657394489108856879),(1926,1603340847749865477),(1927,1265541735216627734),(1928,12101482989454908506180),(1929,136354543165644),(1930,1013411083510292628),(1931,100616253898804),(1932,136351724003460),(1933,616563963369094323334083297414),(1934,76775349875234925918404774),(1935,1819630178432172085),(1936,8560329707622726181017),(1937,65894242622850079749456006),(1938,1044961022799356073),(1940,32038969397186929776181252),(1941,136349710737540),(1942,1724939137335468070),(1943,1117016417277452433),(1944,1261055728110739476),(1945,4685959440113609343012),(1946,130307430121549),(1947,572004986734059528),(1948,140752857710754),(1949,84122774044726),(1950,2150175607069896720337864199553028),(1951,3023169),(1952,1400679964164792358),(1953,136904231075936),(1954,1148554809747873961),(1955,262474421489161483201370275844),(1957,463924093772226582),(1958,1612345298024587311),(1959,810732055700734004),(1960,1661868399237734417),(1961,32038969397186930246066182),(1962,328796859336409105),(1963,21475344431),(1964,140204511453359),(1965,9408956482461659160733),(1966,1044949476249731207),(1967,1040435979809603719),(1968,981896882443313287),(1969,5172631010169923487232804662992918),(1970,12618036868861837647879),(1971,10330505457795518857223),(1972,70126184003803232857030790),(1973,693278460969210140873755639814),(1974,13208440770560342548553),(1975,77078245408419437501218966),(1976,465557791212017642115339499372938180894742),(1977,2576128481994812368921111155761158),(1978,1143998428126150782),(1979,77682892871240829436764310),(1980,1955580071587468197908),(1981,574473698252265855907775185030),(1982,202324166713454),(1983,193520556802065),(1984,1040432131183337622),(1985,6789226075724599992467),(1986,140754602959005),(1987,986376289861664908),(1988,1148554806459515033),(1989,1044936280432255139),(1990,12349513876),(1991,1616862092127354942),(1992,1657385142521823249),(1993,21475344401),(1994,1126036261654184142),(1995,180877045629008),(1996,9445863499553190486164),(1997,53332622688273),(1998,262463237929061735117369688068),(1999,12349513885),(2000,202317388062737),(2001,8744788123567038808212),(2003,720662262310903941),(2004,60479649857553),(2005,4685936913317500166152),(2006,495455339148984400),(2007,628943061603883831368224251945),(2008,1932095923027591238),(2009,13135149189122788597801),(2012,1477220814515675153),(2013,9187527987482803634230),(2014,140754602811582),(2015,1914090321282146352),(2017,87971467501701),(2018,8191286718314249896081),(2019,837764099563708551),(2020,828762947488784520),(2021,8560329705973257265287),(2022,8560194574892745908377),(2024,9371990951566763212966),(2025,567650145242201098988627591347942621085700),(2026,981897982156275784),(2027,2150098842092411620113823582699524),(2028,810742502202318983),(2029,855784546461073561),(2030,1933531),(2032,127008962584740),(2033,1121496923267866760),(2034,3300683170438963756231573751024586596699897879),(2036,32038969428721473016610820),(2038,454893802491338793),(2040,1148540514217820232),(2041,9408843893572164190248),(2043,1400689310013571134),(2045,75264081699521383719772214),(2048,9445746386168448286772),(2050,29319919473868719998050324),(2051,3579091728799551922196),(2052,202326044966953),(2054,5152306513329557679079889955119278),(2055,125909249663140),(2057,69826169782320),(2059,8338914710252506284184),(2063,1031437028099858577),(2066,9150274191577006022788),(2067,87971467567251),(2068,136904701649097),(2069,1121523314298626201),(2070,1896041834153820196),(2071,6161707973209628475433),(2072,70125372315538792245166215),(2073,1261048029516038161),(2074,9372067513853228646472),(2075,14906410433264178561068),(2076,8191340761509778399382),(2078,735374770456954323109096529940),(2079,16644276277),(2081,5903647236803349586053),(2082,122106193731505510311919660),(2083,115465624213971494951698470),(2086,11843201538727361036295),(2087,9187523493784418500680),(2088,224857241894961),(2091,1022421581367271574),(2094,274853518764904977228000968708),(2096,1396198906136027189),(2097,1116971875176751113),(2098,109961632350261),(2099,92369446150184),(2101,30528070408622419048865812),(2102,3209972179398599802899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1094333871d138d 0x227c454849505a2 0x9b603d800304da 0x1c4c136833d1761) (w 0x258443d426d81fa 0x258446c426d84da 0x9b603380af04da 0x9b6136896111e5)) (q (w 0x20a4333c10d10d1 0x37044b0889306da 0x3f2136c0af04da 0x3f923c2c84b0cce) (w 0xdec2a78a47207a 0xb44076881b102a 0x1fb628c81ed15f2 0x204a458c15506da))) (q (q (w 0x2234441891b82ee 0x22c60aa80ed1162 0x2224497c36d1041 0x152a458c8b1126f) (w 0x25bc43284950dca 0x1e1407e8e6f1162 0x9b428c8067015e 0x1a741c980c28dcb)) (q (w 0xcf432c806500e2 0x1e84590824510ca 0x1dcc491894d08d2 0x204424a854b0eda) (w 0x21d4438886707fe 0x2262061c51912de 0x1faa122c7fb01c6 0x1fec400880502ee)))) (q (q (q (w 0x228c0bb881487ff 0xb4412280e3113e 0x1ec36f42458006 0xc12283fe9163) (w 0x18fc19e80c3048b 0x1e1413686e51b82 0x2b22061c067015e 0x11ac372c37b0252)) (q (w 0x290407e87ff00f6 0x221a235c86f05a2 0x207c2358dc106da 0x2bc13680c30f0a) (w 0x39e44fd40c380ce 0xc4235c11304db 0x2bc061868700ce 0x1ec16886e48f0b))) (q (q (w 0x2acc782496f90de 0xbbc53e83730662 0x1ec4b7889d067a 0xb443c280fd0ffe) (w 0x19c467886f11e6 0x1e1605780c30d0e 0x1dac3b488b10f55 0x1d4455981091a4e)) (q (w 0x76c197811f046e 0x3f419e82ef0662 0x4a4364815e8ea3 0x13e612288a909f2) (w 0x1eae43d837b10c9 0x18d432f84551755 0x4645f784d10c5a 0x202c03d84f89163))))) (q (q (q (q (w 0x1d443d5824511b2 0x1b7a3a8c06706e6 0x13e443d88650252 0x1fc41ff880a89f3) (w 0x74c4dc46df8006 0x125443d8a2b10ca 0x1b7c27c807b00e2 0x91446c41d389a6)) (q (w 0x35920e9c1d310d6 0x1dd459082458726 0x18c38b871f1246 0xb4453e839700de) (w 0x206c3fd88d90a32 0x13e646a88ab10d6 0x29f21ffc0ed07fd 0xffc36fc07b05a2))) (q (q (w 0xffc36f880a87ff 0x2c841638f2887ff 0x1db43908923072e 0x152c03280710ef2) (w 0x1fc451584950cb2 0xffc43a88671022 0xbbc19e84d309f2 0x3f4458875103a6)) (q (w 0x74e34380670b12 0x3ee402e8eeb02e9 0x136c3ab873d084a 0x17451643ff8a32) (w 0x14641ff811f02e2 0x17ac21543ff892a 0x14641ff863904fa 0xdec4f843ff892a)))) (q (q (q (w 0xd0c13e889f0bd6 0x39f41d344f98c72 0x1966426863519f2 0x3e6c08f8eeb02dd) (w 0x196444f837b0a9e 0x12541ff888909f2 0x14641d58631096a 0x13f435088b1030a)) (q (w 0xffe168810d09a2 0x297c2008ad91c35 0x125437187390f3a 0x13e43be87b889f3) (w 0xffc556889305a2 0x134431686310756 0x1a1c08688b109fa 0x13e66ed882887ff))) (q (q (w 0x22c0b78105002d 0x3bac6878fe30276 0x5dc3e687ed0686 0x3b40f68af9025e) (w 0x5e497851902aa 0x5c444888d1235 0x3b434383ff09f2 0xd0c0b7401782aa)) (q (w 0x18b47768ed2825f 0xdb4408810d09fa 0x11ac033801710c6 0x2bc061878503a6) (w 0x17ac1bd899c802f 0x18e41a1827d1132 0xb4434388d90a32 0x1da20bbc4fd0c62)))))) (q (q (q (q (q (w 0x6fc0ba8d19005a 0x43435084d102ee 0x5c435888320ca 0x30c3c281d308d6) (w 0x3f200bc0af00ce 0x1a342928c3502ce 0x4032057c01700ce 0x8ec78c8f8100b6)) (q (w 0x267c49e89cd06a6 0x42408d8309118e 0x17a202dc0fd09a6 0x3e6460b40c38e52) (w 0x5c02d86610cba 0x2bc03380fd0b8e 0x9c403380fd1762 0x1b94453405b802e))) (q (q (w 0x28cc59441779012 0xbbc53e8373122a 0x3c6408d8c1683a7 0x1b24373824d03ca) (w 0x202443c811f02be 0x1c7c6d38b0284e3 0xb4436486cb0dce 0xe5c334879887ff)) (q (w 0x253438e87a70ba6 0x93437086e70dd6 0x3a4460b884303ca 0x2f040af80f1024e) (w 0x231413883ff189e 0x5dc1778f37120a 0xb4446b880900f6 0x209a0bbc0fd10f2)))) (q (q (q (w 0x243447d81771742 0x5c057805b0d12 0x20ba0bbc06701fa 0x2574318802d139a) (w 0x1444145855684e3 0x47c09c893b197e 0x1c5c0e3827102da 0x18c425f88a7072e)) (q (w 0x257472e82a309a2 0x171c42e80670226 0x16c1688689121a 0x5c0bb80af10f2) (w 0x150402d86890062 0x19ba02dc067002e 0x26ea033c64906fe 0x14a450b4177875a))) (q (q (w 0xa2e24a8c0684e3 0x16cc1a08f770c79 0x13e665288e08547 0x28d43ce82d10c29) (w 0x36522f4c5cb0b92 0x21d42f488f70d0e 0x53c48488a30546 0x16cc32d42a39146)) (q (w 0x17a619e856913b2 0xcf42f48b5111ed 0x228c27c82a3111a 0x2dc2151c90911c2) (w 0xa8c48244f98236 0x39b419a42a391fe 0x19660498ca88bd3 0x242236fc14f16f1))))) (q (q (q (q (w 0x1cba3a8c9051b7e 0x309c1718783194a 0x23dc2ea81ed1542 0xcf4446834110ea) (w 0x1b3405681608e5f 0xb4460387a70eaf 0x16dc46a807b092a 0x1a1c25e863b0e5e)) (q (w 0xd0419e8875111a 0x24242c48751120a 0x201415188a311c2 0x9c613888ec8547) (w 0x14a45a484e50dbd 0xa8c47682711146 0x32aa138c90911c2 0x228c48482710a76))) (q (q (w 0x16f443a427191c2 0x2f3c14582d111aa 0xdcc28886708547 0x2382272c3350bae) (w 0x238429588a3184a 0x1b7e2888c248baf 0x12542a58aa50515 0xa8a145c8d50dbe)) (q (w 0x23dc3208b35135e 0xf8c47f83c91646 0x1b7e1688b2e8547 0x1724151834110ea) (w 0x23fc1e485cd0b96 0x11cc71942a387c6 0xef4150800b099a 0x31dc273874f0356)))) (q (q (q (w 0xa2c1518b1d097a 0x9c42eb88ed120a 0x3a3a138c8a311c2 0x35cc2ab428b842a) (w 0x78c31b42a38a5a 0x16419b452d83c2 0x2d247118db08b9b 0x12f46c18c470a4e)) (q (w 0x16a40ef8f088baf 0x17cc338472f8aca 0x5241d147518a36 0x6c0ad478582a2) (w 0xf5452e401b82be 0x6c1c947998442 0x1c6c49386c717c2 0x193434747b98e2e))) (q (q (w 0x16823e6c6610cbe 0x139a3f6c5650b56 0x1712402c3a5074e 0x1e4c2ef45c58932) (w 0x124c5de482f8dee 0x24f62d585829237 0x137a4b7cd1f1c35 0x26be4918b071796)) (q (w 0x323a4e3c9e91b01 0x21b24fdc78d14e6 0x78c2d24a0f8d2e 0x21141f18a3383be) (w 0x29062db896c947f 0x98c7bd809705b9 0x77c0ee800f04ea 0x12f4296426384f2))))))) (q (q (q (q (q (q (w 0x29c61a48ae0948f 0x1ebc1b68999101d 0x4c004800f14e2 0xd0c79d8e9494fb) (w 0x3c00480130f2e 0x21247398768954b 0xd2c1318ba50b7a 0xc6453e88450b12)) (q (w 0x24007885d154a 0x1f2482342638026 0x390c384870d0f16 0xdec131875d0436) (w 0x29c43d785ed154a 0x21740098009001e 0x2c5c2888b2c84c7 0x1da41e785930bd6))) (q (q (w 0x1d64558884d1482 0x1c2438586e70f16 0x1dac53e88451c86 0x217453887af04c6) (w 0x3c00480130436 0x181e34386068b27 0x162413c859306e6 0x1fbc42e82630ed6)) (q (w 0x164e00780090026 0x164c416868719d1 0x4c3f782630ed6 0x164e42e8009001e) (w 0x2822538c2d10eb9 0x1e5a552c3cf092a 0x98c3b585931f12 0x24007885d03c2)))) (q (q (q (w 0x3f32131c7ef0026 0x3c78d834b0b66 0x3f422c9c1e303be 0x77c5d385b10d0e) (w 0x3c72564c27903c6 0x2bc2d58b1312da 0x98c42885931592 0x77c42e8a7d108a)) (q (w 0x98e3f7827903c6 0x37522c9c64d148d 0x1fbe0f181df001e 0x10ea523c4451e21) (w 0xf74608443b8986 0x197c2f0885a94fb 0x11f42418b9490b7 0x16dc5144ac98376))) (q (q (w 0x1e9a56dc84d15b3 0x1ec1688643150e 0x16cc66a8604950f 0x1254543882d04f2) (w 0x1ea2302c5eb04c6 0x2c443a847a98eea 0x2bb466e4ae1879a 0xb343108ebf06e2)) (q (w 0x2f8449889eb18d2 0x1b243e28773072e 0x215c41d871d0e12 0x217257cc37b04c6) (w 0x39fc42685810b72 0x78c0ee89eb18d2 0x21362ec85ed1076 0x3aac41883471ba5))))) (q (q (q (q (w 0x152c42e844909e6 0x21343e387751462 0x20ec57c87a10c26 0x2a1c416837b10ae) (w 0x213613184950bda 0x146c570861d12cd 0x17b45cc82c7109a 0xe5a426c49506f6)) (q (w 0x13861688a9b09c2 0x2a1e3bb859310c1 0x3c0098009118d 0xfa421d8cbc95c3) (w 0x3c00480130b52 0x2e6221dc1e303be 0x3a541a08a7194e2 0x4c4268797029e))) (q (q (w 0x1e8a426c00f0012 0x181409487ef1ec6 0x308c2968797096a 0x21843268687162e) (w 0x2400984d30a32 0x144413183fb001e 0x4c42e8a870c0b 0x213257cc00f0012)) (q (w 0x1ddc3d18af90bda 0x4c004885d0c0a 0x13843ae4605801e 0x168c2d485b30792) (w 0x77c00780090026 0x29c2270c26303c6 0x3c00480130b66 0x28cc4b68b2a909b)))) (q (q (q (w 0x181427085eb109a 0x2182302c85d04f2 0x17ac426867112da 0x164c3bb44e189c2) (w 0x193429684b5121e 0x13843d18d1110c2 0x152c3b68923129a 0x3c00480130c0a)) (q (w 0x18ea270c85d092a 0x78c0f0827d1a16 0x9f45198b2b097a 0x2f5a296c27903c6) (w 0x1ebc430837b044e 0x1d8c16886970b26 0x14b42d985ab0eba 0x215c00780090026))) (q (q (w 0x89e269885104c6 0x4c1bd8c390f2d 0x77c007800903c2 0x1254113452d86e6) (w 0x12113c4e115c2 0x67c4c380dd024e 0x5840af8a310312 0xb4421286c90ee6)) (q (w 0x16ac3ae876300f6 0x89c42287ef1e36 0x3c004801310a2 0xfec41d81e303be) (w 0x2182113cae104c6 0x2b8473985938c0e 0x89c2c484e106e6 0x14b42c9460584f2)))))) (q (q (q (q (q (w 0x4c00486050eee 0x13841b98ae1001e 0x89e13c82270b12 0xf5a1bfc37f18d1) (w 0x138642b883b18de 0x18162c78cd30b19 0xb723f7c72b0765 0xb761338f8b0136)) (q (w 0x213641685bd068e 0x21040f181dd15b5 0x1e5a519cae1044e 0x1aa41a083fd05ca) (w 0x3c34416878313be 0x24009805d00de 0xff24efc0fb001e 0x7cc4e7877d15fa))) (q (q (w 0x277c2de882c94e3 0x29c4362816100de 0x2b8411388411466 0x77456c49df81f6) (w 0x89c4208a3383c6 0xd744164a7195c2 0xb44071435d8d2e 0xcf41a387970eba)) (q (w 0x244b6864110c2 0x2b66570800f0026 0x1b8c011877d0ae1 0x7bc1688c5518ba) (w 0x1e8c3ae856300de 0x89c42085b10b7a 0x4c538876315c2 0xd7456c800f0012)))) (q (q (q (w 0x21044ef883114e2 0x21822b8cae1044e 0x3912372c6e512ae 0x3c5a4efc1e303ba) (w 0x1b9462e879701e2 0xbf403782d103de 0x17644ef835d0ec6 0x2b8411388410ae2)) (q (w 0x213400780090026 0x9e40ef81dd04ea 0x7be57082271082 0x77c0ee827505b9) (w 0x28fc42842dd84f2 0x56c56b81290ac6 0x1bf437f877f0d96 0xd043cb82e507fa))) (q (q (w 0x3c004801305ba 0x317216ec5bd01f6 0x1b96037835d85a2 0x1d8c0f982dd0eba) (w 0x7bc3d780fb13be 0x2400985710bb2 0x2b841138841001e 0x16c407e8a3e83df)) (q (w 0x99404d87b085bb 0x2400982bf05aa 0x15c60ef81dd001e 0x164a3b1c9b5063d) (w 0x164e13c837306f6 0xb4441685bd0ae1 0x15c657082271082 0x35947168ca3150d))))) (q (q (q (q (w 0xb9454080051a62 0xfc3b187b917c2 0x1dd4191815b02be 0x1c6c38f89270d8e) (w 0x2400983970e2e 0x15c442b883b001e 0xb7456c8a3e807f 0x2b8411388410b62)) (q (w 0x17b465842dd82aa 0x213642b883b13d6 0x193429d8a7d1ab9 0x1ddc42688610d0e) (w 0x4944a687a10726 0x1c7408f81210252 0x164c1cb803f0e2e 0x2b8411388411076))) (q (q (w 0xb743d1857103de 0xfe00780090026 0x2b8413c838f0c0d 0x11c27041ef85ba) (w 0x18642c6858f0926 0x24c42f6861d1c3a 0x7bc43089eb0ea2 0x1e5c16e87a3044e)) (q (w 0x1c5c4a689e9007e 0x15c41cb871d0f42 0x7be00780090026 0x2a405f862d1385) (w 0x70406c80d70996 0x1ec4243880f00ba 0x10ac07880f90d6e 0x211428c87b51f52)))) (q (q (q (w 0x1d7416d852d0bda 0xd0408f88610f5e 0x3b1c19b8607067a 0xfc3cb81ef06e6) (w 0x9d42b882dd0f46 0x3c00481e10026 0x215c41d827903be 0x2caa01fc26315c2)) (q (w 0x2c4c2d181e19b32 0x7842d241ef8b56 0x9e40f181df0b46 0x32020f0c03f1092) (w 0x3394346843b0e52 0xfc42481e10b62 0x36cc30441e1801e 0x78c2d4899f04f2))) (q (q (w 0xfc42481e103be 0x40a478d80ae83c3 0x78c0ef800f03de 0x211401f884904f2) (w 0x1a2c7c241df83c2 0x37cc2bb85c283c3 0x16e431d41e38d1a 0xfc424868d03df)) (q (w 0x241fd8c3103c6 0xfc424868d03be 0x19840618c8c83bf 0x9d40ef88411466) (w 0x231c01f88490d1a 0x2600780130012 0x1e8a007c14f16d9 0x107a01fc2130b52)))))))) (q (q (q (q (q (q (q (w 0xe945f940c38136 0x30620efc009074e 0x78e00483a7074a 0x2af468885eb007d) (w 0x241d283a9133a 0xdec1cb8717129a 0x89e2888804807f 0x1dac00482d1007e)) (q (w 0x9d60f1879703be 0x2f8418f80650f49 0x1b1c383815f0036 0x89e004822684f3) (w 0x17ac3d185b30b41 0xe941d486711a22 0x47c13c42dd8012 0x16f4061443b89d6))) (q (q (w 0xb743e1843b1faa 0xb5416682c70f62 0x9d43ae8227007e 0x1d3c0f1879706f6) (w 0xe941d184390732 0x241d38431086a 0xfe46381df0ed6 0xe9c1d2813d09d5)) (q (w 0x10d4218803f100e 0x182201fc0090872 0x30e2d285a1056e 0xb9c16580631d25) (w 0x389452f824905d2 0x16c465f41df83da 0xe9c1d184c883c7 0xd1c6d742278012)))) (q (q (q (w 0x248c4f48b568493 0xb2e2d5805a84eb 0x268216ec19701f9 0x187c26e43998bda) (w 0x1f641048c168863 0x18b425f8f948873 0x10ee07e830d099e 0x13866e284c106b5)) (q (w 0x1cbc3008d630875 0x2174328864f0502 0x16942bc865e8877 0x10ec51788c70476) (w 0xd4c10382090aca 0x1a246d6443b8406 0x15c608884cc8a5b 0x164e081810f0eed))) (q (q (w 0x1ade09a813f0eed 0x1c1e045807f0eed 0x2f723a7c0f50d29 0x24623d1c5630d76) (w 0x145c1c647a58106 0x3cc17689350ec6 0x145c526438d8252 0x1c7c62a8e550516)) (q (w 0xdbc49389230dce 0x1b0c36486cb06d2 0x1d8e09482d102b6 0x10340f1883704f9) (w 0x13442e78631097e 0xe343b180f10996 0xcf428285071152 0x22c432082d11052))))) (q (q (q (q (w 0x242481585b11016 0x243443d88fd1192 0x224a1c6c541002e 0xd1c7c6440d88d6) (w 0x48457585d088d7 0x27a43d1815b0ec7 0x1de43b687210d9a 0x1b0c03882748f63)) (q (w 0xf3c0948f311416 0x152c28881ad11ce 0x232448487b11a62 0x9d624a803b0ac6) (w 0x22a43d8cef30665 0x23645d288f304ea 0x240c32085bd04a2 0xc2c414876b1b5e))) (q (q (w 0x11ac07881190212 0x80c47e8201068e 0x1c4032859884eb 0x21847798a608617) (w 0x166604089f288d7 0x103440582751125 0x1ec2cb4275921a 0x1ed64c888e68b2f)) (q (w 0x386a3ecc0b901a5 0x34ac3d085eb05a2 0x5c0af89030d92 0x21ec1fd807b1672) (w 0x339a407c1290a82 0x145c72a483b840e 0x1de42a38d310a26 0x213636586cd0e3e)))) (q (q (q (w 0x1dd42a38d311c59 0x210c5408d550e3e 0x1bc426815b01e6 0xe34414862f00c6) (w 0x2424168883b1162 0x4a443d81e51192 0x121c6c80f11b2 0x314c289815b1d7e)) (q (w 0x393c36587750e3a 0x1b8437486e7124e 0x1e64317824700de 0x86c09482d11e96) (w 0x1ed41c68903101f 0x242419e830d1152 0x21ec40581e51192 0x203a1c6c893081a))) (q (q (w 0x5a3dac8c91212 0x1ed44818b3316a2 0x1ed62a0887b121a 0x3c40d68511200d) (w 0x82426590350ed6 0x1a5c32084bd0ad2 0x40b2407c9bf11ce 0xe5c3d8871b0426)) (q (w 0x2acc177887b05a2 0x76c1b9890d1152 0x1ed44548ab30ed6 0x21ec40581e5101e) (w 0x103413a838d137e 0x1aba13ac90d1126 0x18e4434438d85a2 0x23cc6f98ba5061a)))))) (q (q (q (q (q (w 0x9d6486889304ea 0x82c14a868d0cc1 0x83a206c2fd0066 0x18ec26880370af6) (w 0x103617e840d0d1a 0x13446bd8037041d 0xeec6ad8d368af7 0x15ec019820f0b6e)) (q (w 0x15ee078835c841f 0x1ec0f2819f06b9 0x202c43d840d11e6 0x10362bd8990833f) (w 0x79403d819f11ce 0x67e486880b10f6 0x23622bdc0371935 0x243417e820f033e))) (q (q (w 0x36423b80ce833f 0x1ed608684e28d5f 0x3612407c2d1048d 0x20ee1b68829021a) (w 0x2e62426c53312b1 0xa4c41d485185a2 0x1642149c2fd0416 0xa4a41dc21b079e)) (q (w 0x19020cfc19f0af6 0x3dd2149c34b04b6 0xd2c3da81710af6 0xa4e0cf890d0526) (w 0x18a23dac0f11ef1 0x7f419748578ac6 0x18fa0fec8610f62 0x1224504425984b2)))) (q (q (q (w 0x3c3c0af47b18a2e 0x18ea4d0c0650442 0x240a12ccad504b2 0xbf407e815b1d06) (w 0x1bfc36586f9124e 0x24243788bb305ca 0x38b24e1c8c91016 0x18342a589a70c96)) (q (w 0x2b5c2b985db0c22 0x3f448185631a86 0x202c17e88c91212 0x1bf43bf86f913d2) (w 0x184637f87750d96 0x301446c90330fd1 0x3c4108876b13a2 0x12f44c8857b0d42))) (q (q (w 0x1ae44e187108c97 0xe5c2b186bb15ae 0x239c07e86111206 0xd9c1b588290c96) (w 0xbf40f2890906da 0x67c14982591016 0x27a413a88fd121a 0x1b2c37e877f0df2)) (q (w 0x9664e787190dfe 0x1332308c1471521 0xde25e80370066 0x132c0fe80f113a9) (w 0xd040f28ded04a2 0xb94601830483fb 0x192c0fe88a88c97 0x84414a8c4303ca))))) (q (q (q (q (w 0x67c12c857b05fa 0x358a0fec90d04ea 0x285c5e984c90a72 0x132a12cc4bd0c22) (w 0x1ed4268464b8f6a 0x192c316865f0afa 0x239c09482e503ca 0x7fc23588a904b2)) (q (w 0x7f41b68829040a 0xa4c405819f121a 0x11fc273419f84ea 0x11fc27641fd8b42) (w 0x10c0af425988f6 0x3f2c65f427580ca 0x11ae1f48b188527 0x409a2bec4c11995))) (q (q (w 0x10fc1da464b837e 0x10fe0f68856876b 0x24f235dc52312b1 0x14cc6b146ff8aca) (w 0x1dfe02c84208e23 0x20a22b8c3bd0ae1 0x13f441447b5821a 0xaac760485786da)) (q (w 0x6ce05c8a270366 0xaae2b28a6b0fd9 0x5d4265802d1185 0x1fb60e682891a32) (w 0x2d45f684590b0d 0x230e65086f488b3 0x2a2b3c5b70acd 0x358a49ecc6d07ba)))) (q (q (q (w 0x39448b8d4d09f6 0x320426584bd01c2 0x159425e8e2b0f5e 0xb4421549c388ce) (w 0x1a344278dbc93ab 0x1284765484f838e 0x34f45e149df894e 0x25a45da8a1893e7)) (q (w 0x2bc4424a3382aa 0xf141de813d015f 0x28fe7a78197099a 0x9f423d8e3107e5) (w 0x28fc31884bd0526 0x65c4278887158a 0x2ba51fcf4f000e 0x28fc2d885ab032e))) (q (q (w 0x72c7d340af827a 0x2640e28174947f 0xdec09d887c949b 0x29343ea849b13e2) (w 0x293616885ed0a32 0x24c0438aab0f5d 0x213c4438a4d02e2 0x218a526cdbf1126)) (q (w 0x220a526ca4d1362 0x224c28c8a4d08de 0x293642788871b7e 0x21a252fc37b1c2d) (w 0x146452f4a618d0e 0x286410d8a611126 0x221c0aa8a4d12d2 0x39fc7d04a4d909e))))))) (q (q (q (q (q (q (w 0x25343d089eb00ce 0x1c5c38e85f50be6 0x24cc3ea8f93133a 0x25b4449851906f6) (w 0x384c2d882d110fa 0x65c0578863002e 0x221c43f8a4d1116 0x27ca00bc569109e)) (q (w 0x17b4519837b1b12 0x55450c89690436 0x29362de863a9467 0x2c3a535cd630991) (w 0x1c9c3778ca30c8e 0x277419b46ef8e5a 0x163c2c682130792 0x86c5fe89f28b1b))) (q (q (w 0x27765e1878f0e1a 0x405c76583b71919 0x1a348008b7b0386 0x281a4f9c5d51106) (w 0x29c62888a0785a2 0x285c4428519140d 0x281e66a889314e2 0xf242438a4b0fa9)) (q (w 0x146469789d51f52 0x52c0a28885044e 0x292e441811f029e 0x1c1de808f1ed1) (w 0x2c3c1098f2c94e3 0x405a53ec6451b46 0x289c1db8ecb0382 0x2e4210842307c2)))) (q (q (q (w 0x1f5453887af0106 0x22e44ea8fa9090e 0x13aa4eac8871126 0x6ac50b8533127a) (w 0x28bc4ea4a71897a 0x14644ce837314fa 0x281c31c8a71110a 0x158c4f988871496)) (q (w 0x220c41888890baa 0x335444988b9069a 0x2756445886305a2 0x1ecc4f9c6310991) (w 0x220c4ea85b70776 0x281e0a78a7093ab 0x20c44ea8027110a 0x220c1a687f31126))) (q (q (w 0x1014442402799aa 0xdec34185110a32 0x222c10d884f110e 0x28644318cd51126) (w 0x2802202c02702aa 0x5c767856d02d2 0x19c44485611cfe 0x1e84695827d13d6)) (q (w 0x17d42f9894d0efa 0x1c5c38c871d0bd6 0x21fc28c8397133a 0x221c0aa8a1906f6) (w 0x16c466a8893109e 0x2ba4eac2d11106 0x27544428c5702c6 0x218c4418027080a))))) (q (q (q (q (w 0x2be6a7803e804f 0x12f453889d1028e 0x1a0a0b1c8831062 0x367a202c37b0436) (w 0x18643e28e9d091a 0x1e6c3c585db0bba 0x3aa470b8b77166e 0x1a0e2b185ed0a32)) (q (w 0x17b41b98a4b0669 0x27544eb8d1093ab 0x22242b186830426 0x101443e86410b6e) (w 0x218c446887f05a2 0x14644418b331116 0x2e944438cd51126 0x20c45034683804e))) (q (q (w 0x21f41bd89dc93ab 0x2214591888913aa 0x2ccc44588b90d06 0x33544498863004e) (w 0x16f46f940279106 0x1fca341c883004e 0x275612189690ad6 0x5c1098111051d)) (q (w 0x274743888914be 0x22e44ea883d0fe6 0x222c34188870a32 0x21f40b1888505ba) (w 0x220c0138ba30b7a 0x222a00bccd51126 0x33544498e7316a2 0x39cc4454027802e)))) (q (q (q (w 0x3354449801705ba 0x58c013805a82c7 0x224a013c01707f6 0x58e00b8cd51ce6) (w 0x28641bd82d11c31 0x3f469581550bd6 0x218c02d81631116 0x224c28c801707f6)) (q (w 0x222a0b1c02719aa 0xd0416e887d13aa 0x3354449802702c6 0x51c6a783a4804f) (w 0x58e6cd8a1709ce 0x224c41880eb0a22 0x9c44284bd19aa 0x22e4147c017092a))) (q (q (w 0xb762c48cd51126 0xd040a78ecd1a11 0xb741b9837b10fa 0xfec66a8893097a) (w 0x16240138885002e 0x1dcc4f58ebe85bb 0x1cdc39e8721129a 0x33041e484010e82)) (q (w 0xa3c2f98c810756 0x12f4708887d06f6 0x3354449888d10fe 0x9c44282dd1116) (w 0xa3e4098017092a 0x249416682c706e1 0x1a0e390870d072e 0x103c0e089c30651)))))) (q (q (q (q (q (w 0x6c0b0811f01e2 0xb1c706801900e2 0xe5c5f082750faa 0x1c3436686831f26) (w 0x223443f88310e42 0x1fcc121801707f6 0x22141478185032e 0x21f41bd85b3004e)) (q (w 0x224c16e888b1c22 0x6b405742dd99aa 0x2012057c4bd0d42 0xca6207814d028e) (w 0x1de42a58511015d 0x9c442828f05ba 0x282a057c017092a 0x285c273811f0792))) (q (q (w 0x329c51c428f897a 0xa3e14785110b2e 0x5c16ec07b092a 0x22140578863097a) (w 0x1c08e440f804e 0x103c09e87f28d07 0x1902409c027110a 0x358c44485c31466)) (q (w 0x1ebc1f7888b0a66 0x26442648d4f020a 0x204c50b84eb122e 0x2bc00b83fb097a) (w 0x103c3f98cd51126 0x266a013c027110a 0x30c2057c70d0f12 0xfec207c68d1b06)))) (q (q (q (w 0x5c2b48027110e 0x30f45a3846e8f5f 0x224c2b487af110a 0x1a3400b83fb19aa) (w 0x34e23d7c027110e 0x277c3ea881385aa 0x11bc2888dad0aaa 0x5c66a8893110a)) (q (w 0x221c42787f30d1a 0x175c1a647d5804e 0x2e9431d85b91b5a 0x20c43d788890faa) (w 0x9c443884f0d1a 0x1ebe0e7855e8baf 0x3f44428d95081d 0x213c34685d71116))) (q (q (w 0x5c1fd8027110e 0x13ac1f78226802f 0x2a2424d8bc8804f 0x1f56175828a8baf) (w 0x19b43e480af0f85 0x1bbe3778604815f 0x18da0c9c17f0325 0x38407284e909f6)) (q (w 0x159425e84cb09d3 0x1fce5b1854c89f7 0xfd2418cc15099d 0x13ba2aeccdf0aba) (w 0x194540484f829e 0x814778486380e2 0x21fe09e895890fb 0x3a7a443c5f10705))))) (q (q (q (q (w 0x22262f689e9129a 0x3412445c9391b25 0x1041ed488d8126 0x3a020c4010816) (w 0x16bc715400f8382 0x52419943db8aca 0xeec4e9440b85ee 0x22e60888b4e9127)) (q (w 0xe9249cc10d13c9 0x2d240d68a1701c2 0x266e25e8cac92b3 0x140a341c00d0d05) (w 0x23e2281c4c9006a 0xf0c57149c39946 0x35605c80d493a7 0x2b8a4eac0771415))) (q (q (w 0x12f40b149df878a 0xfae0a683ea82c7 0x363a4f2c8630e8d 0x72c05a4a0186f6) (w 0x182205ac0d301ae 0x1e1462b4a078572 0x16bc7924785877a 0x104437f4a338aca)) (q (w 0x16dc12982570b4a 0x3ec3a744118aca 0x214e28c88528e9f 0x116a3d2c4a50f49) (w 0x3e440e445b8f02 0xeca3c0c8850ffa 0x188c07f4885803e 0x27a449184df09b2)))) (q (q (q (w 0x73e0e7888081ff 0x142e28784270a15 0x1a7a287c3e71d79 0xcb61778311065a) (w 0x2cc415cc2b9066d 0x29bc7e8469f846e 0x159417784c10c6e 0x220613b827b0026)) (q (w 0xd6c44081090659 0xc52196c5650982 0xa04103835b8212 0xcb400982ef046e) (w 0x18dc33d8a069103 0xbbc07080e7066e 0x22042d185a508f6 0x81c18a4a4b8aca))) (q (q (w 0x294c327801494df 0x52407483f30c6e 0x292c53782810d3e 0x22042d285a308f6) (w 0x15940068013065a 0x1a4c1d1401385de 0xe9410480e98b06 0x15942d185a10476)) (q (w 0x89a196c0090026 0x160a074c0e90412 0x18dc1038a6f098e 0xcdc595867b070e) (w 0x8ec2d280570d3e 0x4c177856501d2 0x3af2009c32d0012 0x130c532432d87de))))))))) (q (q (q (q (q (q (q (q (w 0xcec7c18b268987 0xe9233dc2ef1c5e 0x3bdc19b8057028a 0x166c1778209040e) (w 0x58234fc0130012 0x46c78c83ff87fe 0x1ec34f831501e2 0xbbc404887911ae)) (q (w 0x19ec2d785ab0b5a 0x166e00980090b36 0x19ee25e83c1099d 0x140433d85390029) (w 0x166c0a48dc509de 0x159417784bd0c6e 0x19ee10483148a03 0xcdc23f8679140d))) (q (q (w 0x54411d84ef0b52 0x19e608d867a8b53 0x19e401f81090a01 0x159425e86370b52) (w 0xae2280c59b05de 0xbbc140872f046e 0x1384537859b0012 0x5142b2810905de)) (q (w 0xae675b886c846f 0xcac18a80f107fd 0x166c17781d30876 0x235c03d850111ca) (w 0x16bc43c82d10b5a 0x19b20e9c0130b56 0x74c7af432b93ae 0x4c2d5880905de)))) (q (q (q (w 0xcec09f8b6883a7 0x10e209fc2ef03a6 0x4fc113811b1c5e 0x4e11b80130b56) (w 0x1bfa09fcd630afd 0x15946b1813f035e 0xbbc1aa41af8b56 0x10d20e9c337066a)) (q (w 0x39da11bc1050222 0x10cc29f43ff8212 0x6045404439885e 0x16ac155443b9782) (w 0x138609c8df48557 0x140618f8f030641 0x119a29fc3b10801 0x50c35b44678b5e))) (q (q (w 0x16a6299887e8b37 0x318a1ffc11307fd 0x16ec79046798d1a 0x1a7e29e8ac88cf7) (w 0x7f22e4c5c9105d 0xb9414341fd87d2 0x1ade0e08b6c850f 0x216a33dc67b1d0d)) (q (w 0xf2c3d8472f8c9a 0x20be07a906c8f63 0x1b6a423c441108d 0x4944d0447788ee) (w 0xc2e03d830a8db7 0x89a2e2c2430b89 0x21543cb485b8016 0x106242ac3a5074e))))) (q (q (q (q (w 0x9f41ef86010d82 0x5043d6487f8b62 0xd5c18f4881826e 0x2a43d2435986b2) (w 0x12842538fd48f4b 0x220c3468dc08943 0x127433c8c3c894f 0x1a346db8dad1db2)) (q (w 0x70c2af48839202 0x220e480868d1106 0xed620483b5080d 0x5a203c1bf2071) (w 0x135472349a19b82 0x1f1444544d586f6 0xdec3c7878b0e1a 0x47c1e4895b1117))) (q (q (w 0x281e16a8a5493af 0x32ca525c5ed13b9 0x1c0c1914a6580ea 0x3ec14347039606) (w 0x1b9c38289cf1c4a 0xc84537c7090f16 0x17ee2fd83b494e3 0x263a53ec4bf1a6d)) (q (w 0xbdc57d4a878b16 0x1b343bc88529523 0xfcc65f4aab8d86 0x2b2666c8cda957b) (w 0x194e32985350d01 0x1a066be8c491d09 0xee61dc8efd0afd 0xe4c56ace2d1ac9)))) (q (q (q (w 0x138256cc0051502 0xbbc19944e1838a 0x2b8662b881a95b7 0x269431686351755) (w 0x5824d2c1190996 0x35aa57cc15b1c06 0x319c69b4afb8952 0x22961f388a495fb)) (q (w 0xc7a588c1292099 0x1a9e49389230d4e 0x1bfa58cc2350501 0x84c0f28b1318e6) (w 0x286c522824b1852 0x83c6334b1d80f6 0xac514420f8992 0x214a594c6311ab6))) (q (q (w 0x214e38b871f0eea 0x2fe2596c1bf02e9 0x20ec312862712ea 0x4ec0df812e92eb) (w 0x190c58e879e9663 0xb4424a8d2b0bd6 0x12241e58a38963b 0x144c25b89808797)) (q (w 0x2d1e4c38c4a9303 0x18b425a8cf10d09 0x1226244854a969f 0x1a6a5abc10b2085) (w 0x4947b34b6386f2 0x5e00b889096d3 0x238a23ec47d1d01 0x1f7a448c45108e2)))))) (q (q (q (q (q (w 0x47c7c983a1038a 0x1f144988621063e 0xe861bd871d0e12 0xf241348f7d0841) (w 0x1e842c78b350426 0x2742de83a10f16 0x17b41bd89dd10da 0x37475643a18ac6)) (q (w 0x28d4522831f0042 0x1c5c38c871b124e 0xe5c172837b05a2 0x23841bd82d1115e) (w 0x25344f58e7e8043 0xe5c4ce87170be6 0x3b7c01085db1942 0x22bc4708fed06ce))) (q (q (w 0xea2010c37b05a2 0x17b421540dd8212 0x27760908cdc8b1f 0x2c3a51ac53717d1) (w 0x5045fb4b3f967e 0x225e44b801696db 0x34323eac2ed0fa9 0x4cc1134b71810e)) (q (w 0x89a5b8cb7116f3 0x29c25cac117020e 0x285a538c2e50436 0x35445714ba1828e) (w 0x2ebe1748e569757 0x2ec60a88149044d 0xcd25dec145044d 0x5a5e1c04d0096)))) (q (q (q (w 0x15ec1d34bc99cba 0x37aa5e5c4cb05c2 0x293c09f4bcf9c12 0x38ac11384fb0d42) (w 0x168c23d80fd1136 0x16ac2b2824f1626 0x119c5a883470696 0x89c0728636949f)) (q (w 0x226c71584bd1322 0x293c2c0865701fa 0x36542d5856508ce 0x3965a883470696) (w 0x293e1f7829317ed 0x3b546b1857d035d 0x293c0fe879709f6 0x15942d580e5097a))) (q (q (w 0x1e5c01b86928f2f 0x10aa3cbc5ab0aca 0xbf43d98899092a 0x219416885651432) (w 0x14645a88ffb01ca 0x1a3444e87971136 0x16ac4b688a91b2a 0x21fc1508ed48f2f)) (q (w 0x25b42b283bb14a6 0x3654346889d0b56 0x226458e879690ff 0x2194346889d10fe) (w 0x3b7a072cd9501ca 0x2c7443647978582 0x1eca43fcd2d119a 0x338c11347b39a5a))))) (q (q (q (q (w 0x9cc6bb8657145e 0xcb425e81fd0c12 0x16ac0098d2d0c76 0x21fc3fe4b1d8aca) (w 0x2c7243fc01301fa 0x2b143d9887f12da 0x16ac2b2827d0026 0x13146a647b381ca)) (q (w 0x15941968c4d05ee 0x14d481c432d8b56 0xa5401b820a8a6b 0x21fe0098d230dfe) (w 0x2c7643f83c51761 0x2d4419384c31ac5 0x16841f485a310fe 0x2caa2d1c5650b56))) (q (q (w 0xcb41398bbf0ce6 0x16ac2b285811aee 0x23ba196cd950026 0xcb422a868d109a) (w 0x2c742d18d9504b2 0xcb607287b310fe 0x168e07e868d11b5 0x4c2d58ac51b2a)) (q (w 0x34b407287b3065a 0x29a426f40e581ca 0x3f0c4a18226865b 0x22f406e8ee08ce7) (w 0x169c31980dd845a 0x17ac15f85990b42 0x3e84309861b0fae 0x174c74586f68b33)))) (q (q (q (w 0x1ece2ee82c70c1a 0x169c319823301b9 0x1ecc21585eb0b42 0x253445180030b32) (w 0x1dcc3d0876d08d2 0x37624a85190a96 0x2aa44c08c1f13c9 0x11a43b7877d0a8a)) (q (w 0x152c3b689231642 0x137a2a2c519092a 0xeb4282842d1d22 0xf2464784010a8a) (w 0x248c2348a1b01ba 0x14642a5876d0ee2 0x3d1445888a9102a 0xc2d980fd068e))) (q (q (w 0x1254072889f1146 0x2d1206ece110fea 0x283434e45459942 0x1c843eb8b4504de) (w 0x1de403b806500e2 0x14441d5854b145a 0xc0b184c91a9e 0x36bc1a380171146)) (q (w 0x12542d98ae50fea 0x9be25e88a9113a 0x226a2ccc6cd1519 0x244b680dd04de) (w 0x384444e85b315ca 0xfe4e8803e81bb 0x12f44c88d4f1056 0x2b9407e889b07c6))))))) (q (q (q (q (q (q (w 0x22646d783470b66 0x3762ad8e1101ba 0x9be6b386a1044d 0x2c8462a81810d39) (w 0x1c6c4918a450d8e 0x2c8421d47b38e2e 0x1db4366892310ff 0x1bc437b8d650ef2)) (q (w 0xdbc82287b30582 0x1a5c40a851906d2 0x22a41a682d1134a 0x16c4814896d113a) (w 0x37443288a30006 0x1ece0aa80e5113e 0x226c34b840f1139 0x21943d9805b069a))) (q (q (w 0x1ece0aa80e501ba 0x2402d890b1585 0x89a45ec0e501ba 0x5040b2841f077a) (w 0x16c462b83e303aa 0x226c4cc8ac282cb 0x1ecc3fa8a19117a 0x132c082885483ab)) (q (w 0x44457147b3897a 0x12f45fb87b319fa 0x7543d9c009027a 0x22f65a9801690ab) (w 0x39442a805b1135 0x21560ea8b3301ba 0x10943648c0302c1 0x227c02d889b097a)))) (q (q (q (w 0x374432807b01ca 0x2ccc44c88550fea 0x7545d2889d03aa 0x1fb608687ec83ab) (w 0x30a242ad029081d 0x23343db82d10dc6 0x21b446e87fd1c2a 0xd7c078801710aa)) (q (w 0x40a4346852500b6 0x3740ea80e51be2 0x1b8e599805a86bf 0x353c013cbb1004d) (w 0xbdc5a547b78d42 0x143a42acbb1004e 0x18b44d4450f8c62 0xeac3d384cf0c36))) (q (q (w 0xd7453a80ad01e2 0x233470a849500f6 0x23be00b82d101fa 0x75419e834301ba) (w 0x3f43fe498181ca 0xcf41a1898113cb 0x27c436498183aa 0x3744c08a0d8fe2)) (q (w 0x75419e80170686 0xd0c06e8a0c9303 0x28360ea833d002e 0x1e04137850f0995) (w 0x3c42d883430cd6 0x27c457450f867a 0xd0c3354781802e 0x1df47e9466b867a))))) (q (q (q (q (w 0x2ac2516c719139e 0xc1437e86e70b2a 0x28b41cb813105d2 0xd9c13882d102b6) (w 0xd74031806f06d6 0xe5c174873e8b2b 0x1b9c38f8e2503be 0x1b1436486cb139e)) (q (w 0x77e031806f05a2 0x273c3738719159d 0x1a6c17483050dfa 0xdac1b382d10d22) (w 0xba4392859485d3 0xd74037806303be 0x19ac70a88dd04e2 0x3942c487810a1e))) (q (q (w 0xcf400b834301ba 0x28344c083fb03aa 0x75419e834313ca 0xb440f6860a80c7) (w 0xba625e87b683bf 0xcf400b8343146e 0x762287c06303aa 0x125403d80ad084a)) (q (w 0xdb400b41d985a2 0x3894312880c8b2b 0x7b40ef89cf0efa 0x3942c485951042) (w 0x134c138833d002e 0x182e0ea8063097a 0x20a43c281d91035 0x3c407c8ae31042)))) (q (q (q (w 0x5c00480e50c16 0x143c03181d5067a 0xcf400b80dd20ce 0x143e0ea806305d2) (w 0x353c2648c951291 0x12f42878687174e 0xa3a031c06301ca 0x8ec4f6428f80f6)) (q (w 0x2152013c027044e 0x19046c18027098a 0x131634b8016804f 0x9e031802703a9) (w 0x9a287c0371975 0x23ba013c1d5029e 0xbf401380dd02aa 0xeac7d9460b81ca))) (q (q (w 0x77c268865f0efa 0x207427e810d0c5a 0x16c13887fd06da 0x39406e80270b12) (w 0x16c46e41df8c16 0x39406e802703be 0x21b20efc0631666 0x18c013860b8dc6)) (q (w 0x77e06e80e503be 0xbbc34b8b530ff9 0x77c00b860b0dc6 0x3740728063004e) (w 0x1b8c46d402783aa 0x1904287885480c7 0x236a031c063097a 0x2ccc3d981df80b6)))))) (q (q (q (q (q (w 0x9c1af80e501ba 0x236c17487608a1f 0x5c28782e981fa 0x9c07281d500c6) (w 0x262a031c0dd06be 0xba400b40dd8c62 0x9c0318343067a 0x3f8a013c1d506be)) (q (w 0xd32031c099038a 0x39602789c102d2 0x18420b4c9cd0ed5 0x315c2d88d7f077a) (w 0x1dac41584ca83ab 0xf8c0ea8089012a 0x3f447341d5897a 0x16c41248ae503aa))) (q (q (w 0x5c42b834c83ab 0xd6a174c4c10632 0x754174835b85e6 0x9c2d88641033e) (w 0x23c041876a85d3 0xb940f6862886bf 0x3cc45ea8ece8a1f 0x26dc34b865f0bb2)) (q (w 0x132c078850f002e 0x12fc479862b0ac2 0x1e5425483ab0186 0x229420f8487093e) (w 0x23f42d8802707ce 0x75443d819f1fc2 0x108c15087948c17 0x16c43058227077a)))) (q (q (q (w 0x46c1a6460b85d2 0x89c308ce3109a2 0x2992335c41f07ce 0x3c428789b70252) (w 0x18c42b082130996 0x307413e85a711ce 0x23f4257847308ea 0x21ec167819f1fc2)) (q (w 0xf9c21083b70756 0x75433583bd044e 0xba401383190c82 0x182c3f488f30b62) (w 0x27341d344afa052 0x1324308860b8c62 0x16c432080270632 0xba42578861082a))) (q (q (w 0xc541a6441583aa 0x1dac26680930c6a 0xc6420c83e701ca 0x19040cf8861004e) (w 0xba425781d50b62 0x176468140e5882a 0x1e84814865f11e6 0x173c07881590d92)) (q (w 0x18ac62b88e70252 0x21c4e6804b1016 0x105407283bd0ed6 0x1741af87e9059e) (w 0x75443d82e9095e 0x2ea2072c0270b62 0x23cc07288d900f6 0x1ec0b086c90e7a))))) (q (q (q (q (w 0x39446c82fd136e 0x2d4447e41d581e2 0x55403d834d15d2 0x90c07288d90632) (w 0xba6013801705ca 0x5c17488571015 0x3d5a0eac0f103aa 0x1a74174cedf1da2)) (q (w 0x56c1b5812106bf 0x1c403287210d9a 0x14442a58be30ef2 0x27c24a88e702c6) (w 0x92457280171016 0x131c0ea887b0b66 0x9c18c800301e2 0x39446c890910c2))) (q (q (w 0x3f20eac8f30756 0x264447384158492 0x12be2d98ae503aa 0x21ea0b4c02d02d1) (w 0x1fc1d344af895e 0x1fa203fc16d16ae 0x120c59282db016a 0x357c41b85d90c02)) (q (w 0xf044958d6302d2 0x16ac15586930b02 0x18c426084bf00b6 0x9c18c80fd0996) (w 0x264447383ab033e 0x90c07288d903aa 0x335c26540b5895e 0x144c3dd4169833e)))) (q (q (q (w 0x7540b480b48557 0x148c6b1840e816b 0x394430816308d6 0x16a0b4c4c7016a) (w 0x16ac6f941d58486 0x3940b488e703aa 0x156c43d4169816a 0x2d429280b502d2)) (q (w 0x10520b4cc81016b 0xb6e0b488e702aa 0x1bfc16d81d510f5 0x5a4473819f016a) (w 0x65c02d42db81ca 0x1bfc07282db1016 0x5a4473819f016a 0x3965bc816e816b))) (q (q (w 0x5a609683d109bd 0x107c2d388370841 0xf9c0448233032f 0x2e544c842db84de) (w 0x1fac20accad07a3 0x3f43fe84bd06da 0x36bc1a3834b002e 0x19c451e8c5888d7)) (q (w 0x139c2758511023e 0x25346c9448386f6 0x3694309861d0f36 0x137e2f58482895f) (w 0xbe632882f91a99 0x9c1f184df0b4d 0x365461a834c87c7 0x1a348148525174a)))))))) (q (q (q (q (q (q (w 0x11ac26fc0270632 0xc7c3ea83228ab7 0x1ffa335c3190006 0xdec05a455b8ab6) (w 0x14bc5084691804e 0x2e9c0ef46e386e6 0x1b8c1b98d9517ca 0x1a44343846b0d22)) (q (w 0x64305816c8d23 0x47c086894309fa 0x3164531881f0516 0x5c1b6836706d6) (w 0xc640018bdf12be 0x207a0b6c02711da 0x5c145c36d1332 0x1c84536460b92be))) (q (q (w 0x1cfe43787c90dc7 0x5b2165c5b10595 0x257c00b836d1dd2 0x5b643782cb136a) (w 0xb2e43782d11369 0xc7c00b82e31b0d 0x1dae08f888118b2 0x1e0a3c0ce611c15)) (q (w 0x17cc73f87810dc6 0x19c430e86470bea 0x285c28880670cde 0x16c42d588cf11d2) (w 0x1dac47683190006 0x236c165860b004e 0xb4405a873f02da 0x98c2358cd510de)))) (q (q (q (w 0x156c0b386910ab6 0x4145b683a282cf 0x12f44c88c811a9e 0xb2e5d5801682db) (w 0x30422adc2fb1a99 0x19be1f4860b827a 0x7f46b184e90745 0x32044c88ce3149e)) (q (w 0x11ac0138319097a 0x132a348c5ab0aca 0xf7c5c646e3897e 0x1cfe4af801687bf) (w 0x7146878c9701c9 0x1dae089801681cb 0x26323d9c8510ff5 0x376013831901ba))) (q (q (w 0x10bc21985e1027d 0x1eca217c5ab0aca 0x1fc4013837b0776 0x59c69585eb08d6) (w 0x12fc34047b7816a 0x30c42887fb0472 0xdec13184370c12 0x2d43f885ab0aca)) (q (w 0x34ac2f5802708d6 0x348c2f186ff02ce 0x10743d942398f6e 0x11d47e88cbf009a) (w 0x8e4403860108f6 0x34ac2f5842f0f6e 0x1fc440085650b56 0xdec23581670632))))) (q (q (q (q (w 0x8e60138cd5016a 0x2d40b3837b10a1 0x10be2f5802719aa 0x267428c83291199) (w 0x15942d58cbf000e 0xc64168842f11a2 0x9c1bd846b04c6 0x17ac0b38cd5016a)) (q (w 0x28aa217c47b08fe 0x7143fc899d0c16 0x335405a837b036a 0xa4c2f5823902ce) (w 0x11ec01383190aca 0x10bc23588710b56 0x16c33788dc8527 0x59c23582931a56))) (q (q (w 0x5b446e42938472 0x8e4131846b00b6 0x10bc1318690885f 0x444af81ae88ff) (w 0xc6423f8abd000e 0xa4c11c846b004e 0x6be21785ab0aca 0xa4e2d8846b111d)) (q (w 0x5c131890b125d 0x8e42d8895f0526 0x16a40d7c1af0527 0x242c49b442f8472) (w 0x10bc46e805b2056 0x10be11c846b04c6 0x182425f827b0ab5 0x10dc01383190c9e)))) (q (q (q (w 0x34ac11c8cd512be 0xa4c55e800d02ce 0x10dc21785650b56 0x9c18c846b035e) (w 0x5b6131816c835f 0x3ac20d7c239035e 0x187430d856f0926 0x27ac4cb80671cfe)) (q (w 0x17cc4a6877d0f42 0x1c6438e85cb0bea 0xc1cb899d0e2e 0x8e61bd82d10632) (w 0x43408985951039 0x6bc235856900b6 0x9b400b411382da 0x21a434380b50042))) (q (q (w 0x5b4089805b10da 0x15a4013846b02ce 0x144411c4113835e 0x9c131816702c6) (w 0x15a402d87fd0fe2 0x2d4089846b035e 0x30743fe411399aa 0x1fc411c85110a32)) (q (w 0x6bc013846b02ce 0x44c5d38687016a 0x86010886c82db 0x2d40d7823902cd) (w 0x9c0898ba70d0e 0x4423a827c84db 0x9bc31883b70b9e 0x13f4144810d0dc6)))))) (q (q (q (q (w 0x5b408985b102ce 0x5c235826d20ce 0x44c2d8816d12be 0x1a1c05a81670a32) (w 0x82136c113174e 0x257c00b826d02ca 0x9c34380b502da 0x19040d7816708d6)) (q (w 0x860898ba70b62 0x1afa089cc0d0b39 0x3c8a0b2c37b0ff2 0x59e251849d1b8e) (w 0xe920b6c00b18a1 0x37446d41af8012 0x2d2136c11f0252 0x2a8c05a427d8d0e))) (q (q (w 0x7440da42898d7e 0x29546578718836b 0x197c16885610bb2 0x25c44b6864f0186) (w 0xeec1d188e907ce 0x12fc15089510756 0xfec0138589086e 0x21bc2d8884905c2)) (q (w 0x9b401342938492 0x1540cb426d8042 0x22940da40558096 0xedc41b81190022) (w 0x169c31884c90996 0x55401383190b4a 0x16c414980550042 0xb44315828880ab)))) (q (w 0x11cc35285a102ca 0x272c20f8011106e 0x154109804d0842 0x9b443785b1004e) (w 0x2ac2930492 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(4,163),(5,119860593524869),(7,67103315912816914985099409),(8,119860593524871),(9,127008962437301),(10,119860593524883),(11,1474612),(13,153933305790469),(16,16711999512),(19,16711999542),(23,98967322140813),(24,1144041311025496151),(26,7342691439533838475398),(27,14429757573),(28,59243416400319521383055493),(31,968389382095650948),(32,812187196989031197201966637124),(42,616563963295248799145382699104),(45,125357748715607),(49,1121506820416020625),(51,1720444882952609847),(62,178283314408939000453610389508),(63,4279989567306056674019465418129553),(79,8523206493555462152217),(80,11879645328),(85,13023761630398553096200),(86,15975119085003753037832),(87,38387896273771049448300582),(90,139654688727166),(91,423386198627786759),(97,9371990951566763475142),(106,7674638256168252833927),(110,9187518998432269533334),(111,126033542186047456325828627),(113,4685909891718528237593),(114,828761847507353745),(116,70126147164347283568476294),(117,4685968444013859700798),(118,548888),(119,1121522214787014809),(126,127005673848919),(127,1022627332297918447693611843624),(137,314470321249072618537153339414),(138,130307430326444),(151,9187302795410364612756),(152,25994340335139282386731012),(159,8707908163813708087502),(177,14899929250),(179,68010121084113462272213138),(180,12617996332615961337863),(182,8043730788922128744582),(187,17614319690372887953074616395503091756),(192,1261055727171215367),(193,67103426624814251550908551),(198,85837127758382136922685460),(200,62870636581021727692275848),(201,842261101785809036),(207,17047003262),(210,122606083801228),(211,1148555358832615535),(213,14430085321),(214,14899929223),(215,109411205955716),(216,67405289009711401925705864),(217,42207532655818064186526375102639046791),(220,14899962013),(231,1153045213155139729),(233,74960411403106120388247702),(234,125357748052009),(235,1616862093402497118),(236,314467298934429001423299747861),(237,1121500773102297223),(239,8412724221589253849184),(240,140204444491933),(241,616563963369035775440288284806),(247,140754200338601),(250,10773132750418941878276),(251,17614238568165740544017971682778382365),(252,10773348927599370608644),(254,8560329705974398599375),(261,810742502202318980),(262,1026915284316102788),(263,75264192591695696098656424),(264,1026919682631049348),(273,262460819745340580137078677510),(274,1022608598670229528097451335705),(275,9798992004),(283,932334193576419462),(284,4685927911617213161513),(286,819750800968704134),(287,1035923583082487942),(288,1035927981531652230),(290,7139670653093635900641845482405892),(292,136904701288617),(300,131406069620886),(303,1022569606016082725675769102377),(305,1335320),(311,13490167942),(312,7181353014),(314,1261048030455603207),(316,69952773394358380187960934883754450966),(318,141303956168830),(319,1059708713483270558811305730077),(320,102266259734690),(322,1657385143259996197),(323,886454532439467932373360123908),(325,1008924524299419701),(327,64987510873690425371467801),(331,1067448230181314708),(336,1794244),(337,1013423728363831446),(340,1657454959228485679),(341,1540284404982276118),(342,105015844151461),(343,8376949633909195151582347344945156),(348,10921436354321060249608),(349,8523413693230765957263),(352,175930383654953),(354,4685968442362444505105),(357,968375084887621684),(365,8560329701575412228253),(366,7933045760948068229145),(367,123159329702032),(368,1482899),(372,14906410421715883958316),(380,1040457422098358419),(381,837769598330101906),(385,10920711208807335895048),(389,8376890211578125316253144548843529),(398,12654930343813439741990),(404,1040453574143000708),(405,572024230267830320),(406,3579091739247999762454),(428,170428262178838),(429,12148048019),(430,184667377609375752),(431,6490633536406168440485859173646340),(432,140754200338633),(433,15101255833),(434,1126004372998078621),(440,3910970980995202121756),(447,1720444884026351671),(449,38085074311363111413989420),(451,1148522920622260386),(452,140200551743650),(454,328785315202539542),(457,1842008532686258180),(460,13208440770560141221961),(461,222113093730357),(463,1540300898059345987),(464,41376562302168200027302563253911732279),(465,887298196832829572),(467,950348591616016516),(468,124804368744580),(473,1459208065542299652),(474,99143871148959455724503044),(476,70126147164360480325681288),(483,1026932878649892996),(485,3579091736498683846664),(486,1612345298024783945),(488,14429692038),(491,12027664488512367419398),(492,807160482324201356930176049158),(493,1040457422433755271),(495,1148544912465666193),(497,5050894465310893480573382517841973),(501,999917328870793351),(502,679957),(504,4665484109443757495728421985124487),(505,963883583378350214),(506,1035941177416278150),(507,4827783005190447967763901656973446),(508,1035945575865442438),(510,11363649242107861958661),(511,99515802632216),(514,572013783833567273),(515,8191340761509577040022),(517,968375087236694163),(518,968296462289149960),(519,1121521666642075848),(520,75264155698207547941265545),(522,127008023134365),(530,15680187379546696523784),(533,495449291633590320),(534,15053020595190753755202),(536,1540298698364862486),(538,932334193106534532),(540,1144037465621446861),(541,983009019209995691254937231378),(543,31133566403653505653219348),(545,279245718563225617),(547,1657385141381210181),(553,554659404659050867546205044872),(556,70126146921143557438939268),(557,584376917884737610024945615016),(559,202317387915335),(560,1477288986048847945),(561,13209454080476299665487),(563,127008962322565),(564,1860056470931497033),(566,7933005284632488460420),(567,572013783833829449),(571,4239536171769933726358021562695837),(574,126457260597391),(577,64987511328579828742283317),(578,138004011778248),(580,1585320401457242185),(583,1585320400316342301),(592,8302016732800453058632),(595,9187491968584946090036),(599,38387453542904982860759095),(600,16644030560),(601,9150490364358582894632),(605,10920936384940078211079),(609,124259512541362),(610,8412152194057900466201),(618,314470019238983161109105008662),(623,1121523315909132440),(624,828746454008995975),(625,139648446742581),(626,945851176566060885467527635054),(628,8338914727846705537171),(636,1031425481885761669),(637,1040457422702567571),(638,14094147737),(639,14698111124),(640,767611684168060962188527058950),(641,619037123106298518987569537158),(645,191321466445852),(647,30528992813382848521510932),(656,12913288357382778961998),(658,16711950484),(662,17114603739),(666,9408825870374608806038),(671,12101519019901194911749),(674,792320012448562785433919438901),(676,1661881595122647120),(679,4685909891718528278550),(686,77077507502626044510847176),(691,1121522215256924358),(693,4685936918815998140441),(696,115462211051653),(699,17181778149),(701,1351813),(702,13154820243),(710,886430054901723552358106718306),(711,4685936918816468107312),(712,31133049903827740552118294),(713,7896021699202881994838),(715,29319919473868719998050326),(716,238054401056788),(717,824242854582845526),(719,226505905651804),(721,77682671429237805579173984),(724,14698602649),(738,911223011752837792160704438289),(740,4021840609816753848364),(742,7342659925882862485639),(743,1121523314768552084),(744,222108462727197),(745,555404300916011506268322922775512043036738),(746,15436906723),(747,3579091711206292111377),(751,1639370194458083372),(754,1261048029516054545),(756,569514685130579030131716055190),(765,6652877960071084024494451570294788),(770,886463599641378489965073776712),(771,1148554809613729966),(772,139654017433774),(773,118211393142937),(775,12618455733313997422614),(776,7416473924875245125765),(788,30528992813381748808515604),(791,1771072098453726347272),(801,202317522141225),(805,10537345171),(809,140754602909886),(812,905324690440110213),(813,9408960999255694549160),(819,17181155481),(821,767554863178799545422083964932),(825,87971467501702),(828,16711983329),(829,8560320692177134231705),(831,140203034648729),(833,810733705035423879),(841,1044961022799282309),(842,1769950938648330244),(843,8412530502476195242009),(844,1121500773102297238),(845,1751958533056086060),(846,1823994134176776196),(847,9408807865323961450646),(848,1286291),(849,15053034108739421585474),(851,15237402456538739040278),(852,3547445),(853,1148555359906676919),(854,14093884489945752133694),(855,7637744768020833730696),(856,3318031),(857,3481873),(858,3514641),(859,67102135271651103778979985),(860,1769972931565568044),(861,123709756727446),(862,1585336894333083677),(863,279253416688271382),(864,139654017458350),(867,3449113),(869,3514649),(870,3547417),(871,3318043),(872,3416349),(874,1400689311288639550),(877,3800358072196891090951),(879,4058770141607283441705),(882,184667377609375749),(883,3481897),(885,3547433),(886,8043721778971679006760),(887,34897343597547565584624555564750278609618363547714),(888,1783483730447679532),(889,12876304794493026664514),(890,1819512527466643500),(891,1842030525603495980),(893,2531609),(895,1121523316177797284),(896,1153058409375260841),(897,180757986115227590320183255062),(899,7895895594564756512854),(902,3547447),(903,8191210140627239051399),(904,1031446924644434117),(905,136899399237656),(906,125908511432852),(912,3547457),(913,3252549),(915,3252551),(916,17181548741),(919,1148530615660028052),(920,3318087),(921,3318109),(925,3023177),(926,3481929),(927,136904768167988),(929,14942340130748496445506),(930,1878068121400131634),(931,14610298737421724516418),(932,32039854985043497655320605),(933,1544801748974714930),(934,3318111),(935,14499438108649850052614),(936,1720444883154100286),(938,3449175),(939,15975119085003753070600),(940,3514711),(942,756685010740740136),(944,123155772080181),(945,46525129968649237669736376670609399814),(947,311992929939422362203222278210),(948,900800198816596040),(949,10268876852),(954,3514721),(955,963850593599782998),(958,3416421),(959,8560226109435851899015),(960,484580037223544979833145699944680015740974),(962,8523364146487838040226),(964,3449191),(965,3481959),(968,32946918338680239438708780),(970,9371927889075674161278),(971,14906410433264178602025),(972,463918594066161671),(976,3481969),(977,1612464595372122159),(978,7564070381717485133959),(980,235860210229328),(981,1144014372185038888),(982,1008886589873487968),(983,1153045213624901777),(984,436896997912944662),(986,1143998427991883804),(988,1012731970867714610003559235590),(990,2951807853050911162376),(991,110511791440006),(998,16644931808),(999,136349710721077),(1000,136354073264332),(1004,7674638247921580048519),(1005,7261734054629727131314445433454662),(1009,1540300897656692758),(1014,1013411082101039257),(1015,1837510434241421316),(1017,3579082725447514112020),(1019,1035946125218201747),(1020,11275468849),(1026,8191322731717166416004),(1031,162730472685604),(1033,4685936913317500231697),(1036,6235747176925075923015),(1047,391842307055493139),(1048,1261123357538197512),(1049,13134545706772720951337),(1050,1540282755446136851),(1051,1076480171736342663),(1052,14429888665),(1053,31133049917338539434254358),(1054,4685968444013389733913),(1055,140752589545632),(1057,14942159953224739758086),(1059,32039965719553885025615900),(1061,17181352093),(1062,14698602646),(1063,999917328870719671),(1064,495449290224156713),(1065,1445725305884565583),(1067,1144029764341710901),(1068,3210102802481504526356),(1069,981897982155833478),(1071,1153046859469717649),(1073,14647043593583743614985),(1076,2097300),(1083,1261037034399662085),(1086,1031448572972048517),(1087,8052963448264860111174443603304473),(1089,126458937974886),(1090,1459208065542299657),(1091,311994441502583784260730535980),(1092,1860056472005165118),(1093,1616862092596797462),(1094,7785431311701242953865),(1096,8744738593318865789014),(1097,125907571548307),(1098,15369691337),(1099,138001058529332),(1106,8560329696077853892743),(1110,77075810226508334890238102),(1112,15302303901),(1114,783715406141620369),(1115,3468379737509561810964),(1116,10268778629),(1118,101167016386612),(1119,1396185707164614678),(1120,1333157302144147464),(1121,2576128492272046993798201285656620),(1123,136349240836228),(1125,1540278906014343187),(1137,981902380337037398),(1148,8032705751221024315005589015511069),(1155,12618036865012607426579),(1157,110511791513753),(1159,12618036868861838114889),(1160,328801257382903825),(1161,2892057),(1162,855785096552554646),(1163,118211594543254),(1164,7674566190327542120583),(1165,1657385142790660173),(1166,1819524075560353845),(1167,140212620182001502745039476981979731525657),(1168,1148536116574019782),(1169,3383639),(1170,170428262178854),(1171,3383607),(1172,2287643992258225815572),(1174,950363987329343654),(1176,1720444884832018494),(1177,905307647808536721),(1178,423386195406520339),(1180,1013396238090027144),(1181,1860056471401062422),(1182,8043748802220925706402),(1183,7416419867934143488133),(1184,4706083583113257596556229586518148),(1186,2056340),(1187,1396149973036736534),(1189,140202162667673),(1190,3383679),(1191,1013428127551529110),(1192,115462211281029),(1193,136354408882380),(1194,981885336094474395),(1195,17114800364),(1196,999917325649092740),(1197,1612349146651205702),(1198,14094344345),(1200,2097407),(1201,3579091739247999860758),(1202,3137889),(1203,4686022490508124471376),(1204,101715093651496),(1205,1117002668414541833),(1206,17114800360),(1207,33249260505570787199418406),(1209,17114521750),(1210,31133049917346786107006998),(1211,1148519072331514006),(1212,1153058407294894249),(1213,1148519072331612310),(1214,1049422282772512792),(1215,8707894651363880632489),(1217,77380476291299412604788777),(1218,53332488470545),(1219,3578997139463481761797),(1220,1932097572764876880),(1223,115465033918161135642271766),(1224,1761428),(1225,14094541001),(1226,122060220735623),(1227,1720444884831944759),(1228,14429692057),(1229,15503908999),(1230,572017632124321840),(1231,2089185),(1232,140754199715892),(1233,833251703238492188),(1234,125357815931037),(1235,13208364209366677250121),(1236,2048109),(1237,1040442027123286151),(1238,3137905),(1239,1022615853111144877463259627542),(1240,136902688047273),(1241,136349710721076),(1243,1143996227424518168),(1244,226505905651792),(1245,262470492037476332793191841836),(1246,6789226075724801294471),(1247,12349513875),(1248,896315842521899142),(1249,8032705751221024314995693410861085),(1250,140749368049826),(1251,1022627332297936452745198632966),(1252,101167352160404),(1253,1044947826982305928),(1255,3416373),(1256,118211594494087),(1257,118211258515589),(1258,2951807853050911178769),(1259,60149631014555694454841399),(1260,140204444549304),(1261,1153058409375244457),(1262,3456759802610970293228846808983953707041480708),(1263,125908510998661),(1264,2097261),(1265,1400689311288770615),(1267,9408852891972372971662),(1268,3383655),(1269,1720444883154198590),(1270,950360688727212182),(1271,122060489244826),(1272,4685968442363652587568),(1273,1859780),(1274,1603389776487817314),(1275,115465033918152339079282710),(1276,15237582613719651172374),(1277,13245217148622694719493),(1278,4686022494356415168604),(1279,1860016886029533206),(1280,1441221703438245905),(1281,6493974569610130817159),(1282,136904768413877),(1283,175930383720465),(1284,3579091736498750930966),(1285,2951807853050911178760),(1287,68916667739741308687400985),(1288,140204444467390),(1289,123709488234653),(1290,15369142405),(1291,14899929238),(1292,1121498015665127448),(1293,3449161),(1294,1396185707164614694),(1295,3137879),(1296,1067478468093321348),(1297,279249567927812104),(1298,15200572009439448866836),(1299,628941247698974383220416757902),(1300,1044961022799585444),(1301,9371909852130196578344),(1303,137454121574547),(1304,193520556802121),(1305,127008962355369),(1306,1148554259388358860),(1307,85772107948056),(1308,3579091732649990471688),(1309,140754603065566),(1310,3137847),(1311,86321931624581),(1312,140204444524745),(1313,1121496924677243028),(1314,3449129),(1315,1477231810236194886),(1316,129672347174268019105546306),(1317,4685936921013343674409),(1318,140754200109225),(1320,3984960646211910934569),(1321,1044961022799618249),(1322,175930383720496),(1323,1396149973036736550),(1324,436900845800964164),(1325,139654017458353),(1326,3800421130838347137049),(1327,4685936921015491158054),(1328,17114800276),(1329,1396185707164639270),(1330,1771072099553237975057),(1331,10331293653154673139734),(1333,125908712833230),(1335,770029838001851637697752670233),(1336,31133566345106709893292054),(1337,3514697),(1339,24181209932205710035435528),(1340,3578997151558109806600),(1341,3579082721599223398408),(1342,15369724105),(1343,193520556818449),(1344,1787965337157812228),(1345,12282208403),(1346,9408839379524223475862),(1347,7748727257969004527485739950465046),(1348,1261030437330010129),(1349,99135717629532080812924953),(1351,1008921229187940551),(1352,1121500773102067859),(1353,101167352160420),(1354,1026935627428962436),(1355,1153022121666199702),(1356,1148542163887775925),(1357,12101501001654193168409),(1358,3579082725450735730696),(1359,1477234008990990404),(1360,140202900865202),(1362,3800466180030908145686),(1363,486442092244631600),(1364,436899746289336328),(1365,1265581320789745743),(1366,1157562008733728868),(1367,17114554525),(1368,1333121018595975206),(1369,136901480063109),(1370,136904567095465),(1371,571987392601653286),(1372,436899746759032880),(1373,180871340654600),(1375,29319661187924842210730009),(1376,109960827248721),(1378,136904768413849),(1379,136901480063140),(1380,421967749342211455522458759613479662010372),(1381,3578997151558109700116),(1382,3579082725447514095624),(1384,15237582613717973393446),(1385,3456759802610970305608247312536236396311126020),(1386,8276203673190378826876190141726749),(1387,107604728577300715888910341),(1388,479135186863234662784820887092604862251012),(1389,828762948898177174),(1390,2629913),(1391,279249566853939220),(1392,8523364121745671389212),(1393,14430011540),(1395,4058770141607484588068),(1397,1002816059322052934992117514246),(1398,1261048031395127301),(1399,15101255863),(1400,108202661339699891323461673),(1401,3800421130838347161625),(1402,1661854653530554376),(1403,71632581495848822443917348),(1404,123622995624126564679229460),(1405,123709957939345),(1406,127558718398628),(1407,136353871896759),(1408,2693440830086247030804),(1409,10920801280799883444249),(1410,1612349146651058246),(1411,15237506057473788264470),(1412,1153022671824756909),(1413,1477220814649696264),(1414,7674638264415596716168),(1415,1720444884832018526),(1416,1445703312832929799),(1417,1121523316177813670),(1418,779210707002622097),(1419,140204444598494),(1420,6863013048720970498183),(1421,84627611602420354080899078),(1423,14430027926),(1424,1540282755445891091),(1425,136904567234744),(1426,486428896494166033),(1427,60150848751903525773131908),(1428,574473397017020715468198314121),(1430,828748653367820424),(1431,4058770141607283441712),(1432,1121496923066540180),(1433,136904701452472),(1434,1612358492500041798),(1435,4058770141607283261478),(1436,3800421132487614603289),(1437,572004986734059568),(1438,136902620463176),(1439,14094924830806597419078),(1440,100617461989529),(1441,9445746386166904717336),(1442,1819630179841818677),(1443,16118370228216974523296889276744245254),(1444,14899929286),(1446,828750302635278469),(1447,103372566488501108851007558),(1448,136904701681848),(1450,101167217918085),(1452,1153045214564835529),(1453,6420241645858012242068),(1454,138003609215111),(1455,12101951365465422241817),(1456,1477220814515478536),(1457,14352044305545041469484),(1458,1013430327111630998),(1459,144295842350413746536595093409384898805764),(1460,10330505474288394600455),(1461,1143993478645424169),(1463,74961075566961964667256977),(1464,7416419867933875036292),(1465,828762948898250902),(1466,38387195193896963441565704),(1467,1612349146651205670),(1468,84122774061188),(1469,140752589545673),(1470,945894395664112099662886658142),(1471,1657394489109307440),(1472,1148555356684542047),(1473,8191183131675536392342),(1474,6641530511650326749316),(1475,1933435),(1476,1007725),(1477,684626311486185496),(1479,1261030437329993745),(1480,124258908258427),(1481,12618036865013211799574),(1482,10537312390),(1483,140753126596827),(1484,495449290224156720),(1485,140200014946457),(1486,1153047411842908269),(1487,1148554809546883234),(1488,14899929235),(1489,136902688039081),(1490,16711950520),(1491,140754200355017),(1492,1477234008990973960),(1494,2150190453584585897409895756611588),(1495,15385134050510213914643),(1496,118209782145156),(1497,14647012062339038109700),(1498,13208440770560342286377),(1499,1148554258851373237),(1500,15053020599039849799746),(1501,29319919473858824393400328),(1502,100615448477828),(1503,138003139313814),(1504,1261030437598470149),(1505,855785096552194183),(1506,202326917382192),(1507,9408654724793481052317),(1508,12282175540),(1509,815242253136199814),(1510,14094344325),(1511,7139670653093636022272574553079836),(1512,9224403461786435862685),(1513,14698602653),(1515,15938558890169411821616),(1516,237511289471024),(1517,1261048029516054535),(1519,1396163717401862163),(1520,1396149973036507155),(1521,3579091732646768836616),(1523,13577258545797690425381),(1527,14094344349),(1528,14429888669),(1530,123709488177287),(1531,1040449725516660871),(1532,13208332681418425950249),(1533,7674777890300112208007),(1535,1589840494832894014),(1536,136353871487108),(1537,1720341),(1540,193528073035870),(1541,7932996253789706584092),(1543,8412661163496614133917),(1545,1720444884831576111),(1546,153941627314184),(1549,14094708658021262041135),(1550,127008492937417),(1552,2804229396311583113222),(1557,1396146124343336982),(1558,1153045214564819145),(1559,1396170314471628822),(1561,1603340847884836932),(1563,17614157431096058850378155918396276740),(1565,140749636403348),(1566,140752790888648),(1567,107607384908447333017559113),(1568,8781695141208057897161),(1569,1933523),(1570,14429618245),(1577,1396163716931960851),(1578,10920927381589449711621),(1579,127008023060630),(1580,1396185707164639254),(1581,1265537886321950728),(1582,1771072098453726330888),(1583,14094897809208564785231),(1584,118210654806173),(1586,118207567093831),(1588,1720444884026376251),(1592,1044945627757215825),(1594,1148548762098712766),(1595,968389382095954055),(1596,122060220711062),(1597,108207052178234428816678950),(1598,64983341896018968130560008),(1599,63473212927221098099327446318045315116),(1600,1761476),(1601,1026932876904857762),(1602,238045945315336),(1603,235851754471504),(1605,2951807851951399550984),(1606,2097348),(1608,75264229494182245739954328),(1609,77374978936352478427512849),(1610,1067478469435760772),(1612,6653437517734143567478510691319833),(1614,8412697195593711812756),(1616,122408425186410819356295234),(1618,1761301),(1620,828746454143139973),(1621,122060220588185),(1622,127008023134343),(1625,1771072099553237975048),(1626,118210990350469),(1627,118211594543305),(1628,1860056473280561214),(1633,1044949476249747589),(1634,3800308532600855928854),(1635,27649359920),(1636,226505905651785),(1638,4685936895723636596744),(1639,131407076245695),(1640,923325895078477969),(1642,2089209),(1643,116010624778388),(1644,1396172513025081391),(1646,3456759802610970293228846808983953707041439748),(1648,12618036865012607639574),(1653,140204444491960),(1654,1035950524204638342),(1655,7416419879479216906373),(1657,101167217770649),(1658,33249444991014926211686420),(1659,31133418946813199999639560),(1660,6789226075723727536263),(1663,140204377366732),(1664,7932928714642126086279),(1667,59380138213393),(1668,8486470663288422318214),(1671,101165338599559),(1672,1720444883556876350),(1673,202866405638224),(1674,495449291499372592),(1675,7932928701997742358663),(1676,828750302635262087),(1677,828762947891413139),(1678,16779092141),(1680,55616491367525793297211525),(1682,824251100920053800),(1684,6004048859930054122425796314603556),(1685,1121527164602982497),(1686,136904567087273),(1688,193520556679197),(1689,210563859578960),(1690,1720389),(1691,15369650377),(1692,38387195193896963441631249),(1693,38387195193900813410025480),(1695,118210789040263),(1696,828762948696596519),(1697,1603340847884836900),(1698,3579091739248268337174),(1699,436899747497435158),(1700,1148555359436914863),(1701,12617964804669589348377),(1702,1126026915805282482),(1703,1720453),(1705,11437553330685045284889),(1708,905312596281991316),(1709,70126147096801536703266948),(1710,9445881521098660233422),(1712,1616862088905768998),(1713,125908712800453),(1714,123323420585954960468361245),(1715,13490167941),(1716,139654017433777),(1717,123709957996689),(1718,9408884439714182586569),(1719,17114521753),(1720,17614157431096058850378158117688090630),(1724,125907571515539),(1725,15369576596),(1726,125908175888532),(1727,8560329699926145007752),(1729,1761413),(1733,16779256033),(1734,1148518522240155798),(1735,175926021529617),(1736,125907571744921),(1737,1720444884832075831),(1739,202317522083857),(1740,140204444549345),(1741,122060220809351),(1742,118211594215559),(1744,1040453574143393927),(1745,1130507972356915350),(1746,4058770140507771895876),(1749,123708951306400),(1750,2097371),(1754,124828380101258145113555031),(1755,17181581517),(1756,16711950555),(1759,17114800312),(1761,1148519072331612326),(1764,15237433991081979469849),(1765,828762947891437631),(1766,6789194545579406041221),(1768,16040902799),(1771,7305671852795540676743),(1772,1148543261453058205),(1774,6789090952341408063624),(1775,950360688592978068),(1777,10331005444226245926920),(1778,1605779),(1779,1116979029250982020),(1780,1044961022799421613),(1781,32039965719552235623956508),(1782,136904768413865),(1783,15906668685),(1784,136904298651801),(1785,16712007905),(1787,126454307012661),(1788,7220787912409933663549492291813412),(1789,1720444884026613847),(1791,12101519029247043510277),(1792,2576128491667288936085707345477676),(1794,2097173),(1795,15235317908),(1796,193520556818509),(1798,252559716987521837668862312452),(1799,1261037035473543173),(1802,8412679160296561352741),(1803,4685936921015491215398),(1805,1657385142522028080),(1806,14093884489946423287870),(1807,1720444883556851799),(1808,12101501009351378804804),(1810,11363649242107862130708),(1811,69521425950597087591841926),(1812,125906363785385),(1814,119687567288493311217205314),(1816,13490135173),(1818,114362699792517),(1819,115461875736709),(1820,1819630178432114717),(1821,10920927384338698674184),(1822,1071984270166999175),(1823,262474119257666047147497807878),(1824,828750302635253896),(1828,1035943373284622389),(1829,38387195256937462955900969),(1830,12101528030949210136644),(1831,15237433991081509568537),(1832,103367843486942513972305945),(1833,269899643983874462136911577092),(1834,792313664997628419433094897693),(1836,1031438677367398553),(1837,7932928714642595979400),(1839,1720444884832018479),(1841,224857241853998),(1843,212949263467218831024366600196),(1844,402911936794586905668454704529741002719236),(1845,311994441502579288907440308268),(1847,140754199961753),(1848,33249260523574189116170278),(1849,572013784035156041),(1853,1035886744006369328),(1855,32946955232168386186657838),(1861,210015244632123),(1862,12101424440460393652249),(1864,15089828501747556081668),(1867,1117016417612931269),(1869,262474118076930293647676858374),(1870,1819524075560099884),(1872,14094924830806597222462),(1873,15369216133),(1874,886420685468218481171663208511),(1875,1612356293946564646),(1876,1860056472005361702),(1877,32039854985043497655377966),(1879,16644841598),(1881,1333088032106160145),(1882,1720504808551333982),(1884,202317387923473),(1885,402911936794673563889425295793762731180036),(1887,7140200494150643926110192521371677),(1888,7305658333200229924999),(1889,1216014784571498502),(1890,123324010841229073163264048),(1892,262471399063913968887514284060),(1895,202317387923497),(1896,1819512527802261548),(1897,1126025261906894996),(1899,15089733919008555704326),(1901,981897982156013608),(1902,8449545644995675234440),(1903,222108462784558),(1904,828761848916811924),(1905,1603338098971279396),(1906,77078245408419437031456921),(1907,1002816059063739968965534875654),(1908,88520954478620),(1909,88520953921552),(1911,6494042131851214160008),(1912,1031448572972048548),(1914,14315123785353289572356),(1915,105015642783906),(1916,13134568224772870938629),(1917,1125995025337131156),(1919,1153061706031095904),(1920,1657381293090275375),(1922,1008906931979452512),(1923,15237582618667453587518),(1925,1657394489108856879),(1927,1265541735216627734),(1929,136354543165644),(1930,1013411083510292628),(1932,136351724003460),(1933,616563963369094323334083297414),(1935,1819630178432172085),(1940,32038969397186929776181252),(1941,136349710737540),(1943,1117016417277452433),(1944,1261055728110739476),(1945,4685959440113609343012),(1946,130307430121549),(1947,572004986734059528),(1948,140752857710754),(1950,2150175607069896720337864199553028),(1951,3023169),(1952,1400679964164792358),(1953,136904231075936),(1955,262474421489161483201370275844),(1957,463924093772226582),(1958,1612345298024587311),(1960,1661868399237734417),(1961,32038969397186930246066182),(1962,328796859336409105),(1964,140204511453359),(1965,9408956482461659160733),(1966,1044949476249731207),(1967,1040435979809603719),(1968,981896882443313287),(1970,12618036868861837647879),(1972,70126184003803232857030790),(1973,693278460969210140873755639814),(1974,13208440770560342548553),(1975,77078245408419437501218966),(1976,465557791212017642115339499372938180894742),(1977,2576128481994812368921111155761158),(1980,1955580071587468197908),(1983,193520556802065),(1984,1040432131183337622),(1987,986376289861664908),(1991,1616862092127354942),(1992,1657385142521823249),(1993,21475344401),(1995,180877045629008),(1997,53332622688273),(1998,262463237929061735117369688068),(1999,12349513885),(2000,202317388062737),(2001,8744788123567038808212),(2004,60479649857553),(2005,4685936913317500166152),(2006,495455339148984400),(2007,628943061603883831368224251945),(2008,1932095923027591238),(2013,9187527987482803634230),(2014,140754602811582),(2015,1914090321282146352),(2018,8191286718314249896081),(2019,837764099563708551),(2020,828762947488784520),(2024,9371990951566763212966),(2027,2150098842092411620113823582699524),(2028,810742502202318983),(2029,855784546461073561),(2030,1933531),(2032,127008962584740),(2036,32038969428721473016610820),(2038,454893802491338793),(2040,1148540514217820232),(2041,9408843893572164190248),(2043,1400689310013571134),(2045,75264081699521383719772214),(2050,29319919473868719998050324),(2051,3579091728799551922196),(2052,202326044966953),(2055,125909249663140),(2057,69826169782320),(2063,1031437028099858577),(2066,9150274191577006022788),(2068,136904701649097),(2071,6161707973209628475433),(2072,70125372315538792245166215),(2075,14906410433264178561068),(2079,16644276277),(2082,122106193731505510311919660),(2083,115465624213971494951698470),(2087,9187523493784418500680),(2088,224857241894961),(2091,1022421581367271574),(2094,274853518764904977228000968708),(2096,1396198906136027189),(2097,1116971875176751113),(2098,109961632350261),(2099,92369446150184),(2101,30528070408622419048865812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c3d6863112a1 0x924013831900aa 0xef4308405585c2 0x1eb41f3805482cb) (w 0x16c4320816505c2 0x15601383190492 0x65e361822504f9 0x9c09480f102b6)) (q (w 0x20dc2d041b58042 0x132c2688631097e 0x840da869684db 0x9c0cb8f30836b) (w 0x12f44e841978042 0x3f840da819710da 0x92413680f1061a 0x6d62d88641174e))) (q (q (w 0x6ea0cbc19710d9 0x20f405a86750cee 0x8401381970d2e 0x169c0e885eb0492) (w 0x134078811901ba 0x10842e7804b0092 0x5540da8567114a 0x16c45d382490042)) (q (w 0xea40f1404980aa 0x19040b282e10092 0x9c18c82490b62 0x1241f381ae8093) (w 0x190481482e102ca 0x92401383190b62 0x15ec66b4049802e 0xb841138bcd0236)))) (q (q (q (w 0x37612481de80ab 0x840b2c05b141d 0x16ac0ef85ab0492 0x65e02a899b0492) (w 0x924010816501b9 0x160202ac0551336 0xc241868d4d0cae 0x1594320863b0996)) (q (w 0x18d42638fa281bb 0x134418686fe82cb 0x6bc0b2865e835f 0x190402a80dd0c5a) (w 0x55426f4055832e 0x12402a82490042 0x15ec6ef4049802e 0x216a02acbcd0236))) (q (q (w 0x283c46d40dd8022 0x37600a80dc832f 0x1ce4245845f0801 0x17cc07541af8f3a) (w 0x187c4f1831e836b 0x3daa0e8c37b0c4e 0xc6400186c517b6 0x46608c801683bf)) (q (w 0x35120b6c01102d9 0x56a0f1c5130a0a 0x151a124c6c30312 0xa945cc426d97fe) (w 0x111464c427d853a 0xa4e34689608513 0x2c4c1278fd90479 0x9c18c847b0c02))))) (q (q (q (q (w 0x353211ec04905fa 0x238a152c4bf0c9e 0xbec152813f0bc2 0xa9626082f8827f) (w 0x15143a887350511 0x1f2437b8a310a96 0xb1c39e87750e2e 0x249c386836706d6)) (q (w 0x298c55b87090e16 0x125417283190006 0xd9c74d428986f6 0x1b2c1b5827505f3) (w 0x1bec1fe43098e16 0x38321d2c07110ee 0xea662c8be1024a 0xea21d2c0fb0749))) (q (q (w 0xe8a184c27d0612 0x12f46408d4f195a 0x28847ee43a98012 0x26c16d823304ca) (w 0x233216dcd6704de 0x1f7c2d982db0512 0x238416882d510da 0x2d455b82bf0752)) (q (w 0x9c17285890d0e 0x55402482fd013e 0xb6e35085690042 0xc6431d8c910c7d) (w 0xbf40108155004e 0xb6e16d83a98092 0xdec835827d05f1 0x9f647088cd06d6)))) (q (q (q (w 0x16242688c8101e2 0xbf404f802705ca 0x2d4024802102aa 0x9f217cc3a90d0e) (w 0x18b426580f11336 0xec17c8c950cbe 0x9c1728589044e 0x840aa82fd013e)) (q (w 0x1a1c05a86a10092 0x9f62b482db0752 0x233443681d920d5 0x353c31884bd1e36) (w 0x27c01382e5000e 0x840aa804905fa 0x9f41d48687016a 0x25020ecc2db0426))) (q (q (w 0x10842d386c10562 0xd34113808907ce 0x7642d88b331ace 0x9c18c82db0426) (w 0x12417e802102aa 0x15a41d486870d42 0x9f61b6881c83b3 0xe94144828f0611)) (q (w 0xb9418c8003092a 0x18344fa428986f6 0x1dec55b841f0ac2 0x24ec10982531882) (w 0xf8c1a685110bd6 0x2ccc60e8483023e 0x206c6058ae10b62 0x16241b688250512)))))) (q (q (q (q (q (w 0x9f425e82e50632 0x7641d48687016a 0x1240aa82fd013e 0x207a0ecc0270042) (w 0x168c25e836d082a 0x5540ec83a90d1a 0x76602482fd0042 0x1eb4129c4fb1ac5)) (q (w 0xd341ed84671902 0x15942d58b5103fa 0x1a342d188e9097a 0x55401383190752) (w 0xa2602482fd0042 0x24a2158c36d0091 0xf440788bf7023e 0x12f415888211322))) (q (q (w 0x12417e809f11ba 0x9c1bd802102aa 0x2d61d48687016a 0x8f41508d7f11c5) (w 0x3f841dd8a530822 0x55402482fd013e 0x2d442d585650042 0x3409f423d9466)) (q (w 0x30c30483f304f6 0xa943bb40c38aca 0x18047e882810466 0x27c01383190186) (w 0x840aa804905fa 0x28cc2d585650012 0x3202061c23d08ce 0x7f41ed822704a6)))) (q (q (q (w 0xd3423380c3097a 0x15942d58b511a56 0xa241d48687016a 0x840aa80270632) (w 0x860ec804905fa 0x3dfa013c4a301b9 0x4192024cb8f1226 0x18fc1a3801703c2)) (q (w 0x2d66cc85bd0d16 0x2332061c347002d 0x1f243868d530a56 0x1fec00b837b0ce2) (w 0xd041a583471132 0x234c46c85ed174a 0x4fe28880b50042 0x7661bd8ff71aa5))) (q (q (w 0x4fe3468a4d027d 0x281a0f0c34b1749 0x1f746a989270e2e 0x15540b184a1119a) (w 0x226400b868d1b5a 0x210409f8341068e 0x226205ac0b511b2 0x2d45d241fd95de)) (q (w 0x2d40f087fa816b 0x30b45ac80dc816b 0x2d409f868d1b72 0x17740f88ae6816b) (w 0x191c4fe413f859a 0x1d4448d86ee83e3 0x1bf44f4894d0f42 0x8f62b185ed0df2))))) (q (q (q (q (w 0x1812129cf4114c5 0x17b43c787c90ea2 0xa9610d880e8513 0x8fa158c37516c5) (w 0xbdc19883330716 0x3da216dcd250eba 0x140c26542f9877a 0x1e3c75043098c9e)) (q (w 0x353c3ae43478f92 0xea63868a56874b 0x18a21edccf3002d 0x358c64041f383e6) (w 0x248423d8a3a87c7 0x45c4e943f38a6e 0x104629e8ff28803 0x3f12217cb55002d))) (q (q (w 0x3ec0ae445f8a7a 0xf74305446780e2 0x1774142856e87bb 0xf0c7c38c9c850b) (w 0x7040518ae313be 0x3fe1e780fe88d7 0x1222188c311002d 0x1a6400b447b8a2e)) (q (w 0x6f40c781ba88ff 0x10dc298855c8917 0x131e29c8eda8943 0x33e2179c2f3002d) (w 0x2acc00b44df8686 0x7ee0fd801689f7 0x5a17dc2fd05f5 0xc3c00b43498692)))) (q (q (q (w 0xc4e1898016861f 0x5a281c915002d 0xc5400b433d867a 0xc5e18b8016862b) (w 0x5a08ec2fd0239 0x42400b41038206 0x43e08780168213 0x5a08dc11b002d)) (q (w 0xd1400b430d861a 0x8061008016868b 0x5a19cc339002d 0xbbc00b433b8676) (w 0xc1e183801685df 0x5a178c2f1002d 0x81c00b42038406 0x8261048016840f))) (q (q (w 0xd321aac2fd06a9 0xbf41a8434d85fa 0xd3e17e834e86a3 0x842105c2fd0415) (w 0x257400b421185fa 0x15764ed80168ab7 0x5a2b3ca93002d 0x272400b457b958e)) (q (w 0x167652180168b2b 0x5a2d0cb9b002d 0x2dcc00b45a39612 0x16ae5f780168b4b) (w 0x5a2d8cbb7002d 0xb8400b45b3981e 0x173e61d801685c3 0x5a0edc1db002d))))))) (q (q (q (q (q (q (w 0x33bc00b46018cb6 0x18265f880168c0b 0x356a305cd91002d 0x32d400b460d85fa) (w 0x18a641c80168c23 0x5a327c84b002d 0x38dc00b46579382 0x19be5e380168cb7)) (q (w 0x5a33ace29002d 0x37a400b46779f3e 0x27e17e809e8d03 0xc2348cee1002d) (w 0x376400b403185fa 0x1a666f180168d2f 0x2e1207ec2fd01f9 0x22c400b46a585fa))) (q (q (w 0x15f62be80168d83 0xba371c9bf002d 0x2a6400b402f85fa 0x4e00980168ddf) (w 0x116a074c0e9002d 0xffc00b445b85fa 0x1a0e17e868287ff 0x5a27cc4f9002d)) (q (w 0x318400b46fb95b6 0x83e17e820e8dfb 0x5a17ec2fd1651 0x269400b46ff9bbe) (w 0x1ce65a080168e6b 0x5a39eca05002d 0xd6c00b45938b26 0x1d765e5801686b7)))) (q (q (q (w 0x5a072c0e5002d 0x15400b416582ca 0x5e0cb801680ab 0x5cc08080870eed) (w 0x1dda0cbc93f02de 0x29ea0a2c14b028a 0x2aec5d447b380f6 0x1eee12f86e08f6f)) (q (w 0x1f5610f82c7156d 0xeb4403c7210a89 0x12543098da50f4e 0x20341b38e7e901b) (w 0x1254075851b0a2a 0x12644f8480f86f6 0x1f7c288882b85aa 0x236c61e87af0aaa))) (q (q (w 0xdb410f881d101e 0x23842b4856304a6 0xdec2f683fb115e 0x2e940f7834c8f5f) (w 0x237447281550632 0x239434688db0f5e 0xebc3db41ef91b6 0x33744dd80fb00e2)) (q (w 0x249c4a68be106fe 0x3ac28a851b05ca 0x1a8a1bfc5ed092a 0x1e6c51886131cc6) (w 0xb3428d837f0eda 0x17b43ea8b9901d6 0xdfe172849506f6 0x18da1d7c64d0d09))))) (q (q (q (q (w 0x9a32ac65505e2 0x2c543374027893a 0x19be78c86b6893b 0x3a2351c2f10629) (w 0x15942d6841907ce 0x18c46be47b78afa 0x108c027865701d2 0x3aa2407c57d0832)) (q (w 0x366c40248378a32 0x12f46c184cb01c2 0x2c7a294c9730a52 0x359c6f348058096) (w 0xdcc19d85029073 0xcee168839706da 0x21fa420c1111429 0x1c5c38d89230d8e))) (q (q (w 0x1af47048c7e9097 0x1b34555894d0ef2 0x2156160836f0d86 0x1bda42dc0f31269) (w 0xe5c1b4865f0552 0x19341b782d11aca 0x21543d08779121a 0x212c21d86c90d9a)) (q (w 0xaa642d88c5120a 0x212e4638d67104d 0xf944a78b650021 0x253c35d80148023) (w 0x89a00ac1ab01c2 0x472070cbf50c22 0x12f400a80e11a9e 0xe8c0a08010802b)))) (q (q (q (w 0x38c408282630992 0x460d584bd02aa 0x41c6b38bf5044d 0x12f42658011002a) (w 0x561678ccc8023 0x14743348c2f0f01 0x1dac0b740e186b2 0x16ca131c60516e2)) (q (w 0x46439a8ed30c5a 0x31641ac83708747 0x1b340ad45b38e1a 0x6342a6460581e2) (w 0x26ec367850702f6 0x30ac5f0851b0ba2 0x1b0c36889271276 0x56c1b783690d8a))) (q (q (w 0x1de407888af11c2 0x207430287c913d6 0xdec0788adf06f6 0x18c452980dc82f7) (w 0x108c20f84c908e2 0xff20c6c3bb0542 0x239c0c688dd047a 0x1ff41ca80fb12da)) (q (w 0x22bc47082690696 0x236c01088df057e 0x37b444d82e5016a 0x7ca0c6c5bd07f6) (w 0x133446e83ab0ac6 0xdb440e81071afa 0x1ff43bb80fb0982 0x640c6809d0112)))))) (q (q (q (q (q (w 0x226c172802111be 0x83a0c6c5bd1bda 0x28a20f9c5b70776 0x2c8c186823d93e6) (w 0xff61dd85b71af6 0x8f61dd85b70479 0x108c20f88910afd 0xa8426482570c62)) (q (w 0xeec320823d041e 0xdec525423d87fa 0x5c6cc88e704af 0x1cfc436889b0ffa) (w 0x8446f80c30e7a 0x132200bc8dd0c82 0x368c32f43fd9886 0xdcc1fe83bd028a))) (q (q (w 0x176c37a8ca1133a 0x2b9c10982170bb2 0xd9c2f68e71027e 0x2384168896d11ce) (w 0x8446f8e15115e 0x21b434688db069a 0x18ec11e88dd002e 0x7cc46640178c82)) (q (w 0x18164f08a50899b 0x1a343028e6f1135 0x237401088df10da 0x2e920f0c8e503c2) (w 0x78647281e10692 0x2bc3108d611d4d 0x17b4334c37b0c0b 0x226c10d8ceb11ce)))) (q (q (q (w 0x1aee01088df1cde 0x1c24057878b1d4d 0x2be1bd8a630bda 0x86c057829311cd) (w 0xd2401088df10da 0x21b4737889b0d76 0x2ad2149c8e50d1a 0x23940f082930696)) (q (w 0xa4e1588ef483c3 0x39040ba81110eed 0x1aee04b81c51a1e 0x1f7a368c2d51731) (w 0x236c36886bb8d76 0x239c2f6837b03c2 0x8446f834b1b7e 0xe8446e478191ca))) (q (q (w 0x1e0446685bd0cf6 0x8446f8dbf11ce 0x23321d0c8e50696 0x23941a5867b9362) (w 0x27b427e827c8f03 0x27a45bb82130276 0x17b43c08d970f36 0x237401088df11ce)) (q (w 0x23941a58dbf1a5a 0xd2c35d83a11136 0x166c4de46bb91ca 0x1654177810f0b26) (w 0xd2c1d0889b0d76 0x2b4438b43a191ca 0xe84436821b1402 0x164e472802111be))))) (q (q (q (q (w 0xd222cdc2d30855 0x6fc40e88e506da 0x1e066df88e68d77 0xfec01085c30e7d) (w 0x20741b683a111ca 0x6fc13e4855837e 0x21de66a88e690c3 0x1e84321887f8bda)) (q (w 0x21b401088df0e3a 0x86c2b3889a9103 0x21b412682b903ca 0x113415385c88573) (w 0x1e9c06680cb0c36 0xae437486eb0d6a 0x22046c7836f06ae 0x21b4167802111be))) (q (q (w 0x125c42a856910c2 0x78446d88e500f2 0x6fc40e83a110da 0x32e35d81c50fbe) (w 0x237424d85ed205d 0x4ec17780ef0666 0xe8443681e111b6 0x239c46681c50fbe)) (q (w 0x237c35d80cb1b7e 0x2fe2153c8e50042 0x1ac31282ed1cce 0x27a45118a1d00c2) (w 0x164c38b851b124e 0x226c10d837b1402 0x8446f88af054e 0x1f7c16781e111b6)))) (q (q (q (w 0x239c1d0886d038a 0x239435d80cb1b7e 0x32e2f6864280d7 0x6fc40e836d00d5) (w 0x4ec0cb827c80d7 0x23941a1806b119a 0x1bac4608334832f 0x1b4409d87a706e6)) (q (w 0x8446f85ed0c86 0x21b403c88e50686 0x78446d84970742 0x60c3bb427d832e) (w 0x14440b5810b080e 0x2df417a8707103a 0xcc454883350676 0xdcc39089e9129a))) (q (q (w 0x2e6409d87a70f36 0x1f7c24a85ed0c86 0x8446f819704fa 0x1ac43681e111b6) (w 0xb4447283430742 0xd0c3c083a110da 0x21dc472410b91ca 0x20cc01182868307)) (q (w 0x60a011c2e51c4a 0x42c44d821b015e 0x21b4472802111be 0x1ac1ed410b8742) (w 0x1ae08588e50692 0x106c1f082371af5 0x246bc888d0776 0x60e2f0845a8217)))))))) (q (q (q (q (q (q (q (w 0x3964085816d0c16 0x35e425f86310776 0x2e238800a8217 0x7da0cbc2c31e01) (w 0x11c40b641e18a0a 0x16ec4bf841f08a2 0x223425f86310776 0x7de0858d790012)) (q (w 0x107c3068a530015 0x114432f400b8c62 0x8de25f862d02da 0x86c1b98fdb114d) (w 0x17b441b8e1d0426 0x363a13ec94d0c6a 0x9f4486868506e6 0x186c3d3879b0e42))) (q (q (w 0x23c448087e705a6 0x310c2ec806b10f2 0x8dc23a849f08e6 0xeec00585b70b5a) (w 0x121c44684bd0c5a 0x12fc004810b02ce 0x2e30581f71af2 0x34da085c49f17f5)) (q (w 0x14645f1400b8016 0x130425f816c82cf 0x10d4044903082db 0x134025833683ef) (w 0x15c2e64237883a 0x394454382ae84fb 0x248c28c81291c9e 0x14f463a4287929a)))) (q (q (q (w 0x8de13e8236854f 0x42a13ec0830fb1 0x25344c7410b8106 0x3c3c0ac42af9246) (w 0x240409482e50436 0xbf419985ad114e 0x22402684b306aa 0x239431a80f10096)) (q (w 0x1324268826f1d46 0x1741dd8893112a 0x134215cc00b1012 0xae61dd82b90232) (w 0xd6c25942eda07e 0xbf643c80950406 0x6240c380ab1efd 0x1acc06640ab8936))) (q (q (w 0x58402486c90316 0x126168849b0156 0x49c3ba8d3115b1 0x93431780f70dd2) (w 0x23141ad81e506ba 0x36c1688809120a 0x1f9c0478083118e 0x209c02e82fd0092)) (q (w 0xbb400588090572 0x2ae44a88e48093 0x316c0ac40498092 0x2432066c1290436) (w 0x1c743d08b7f071e 0xdcc2c28d8f0bb2 0x18c44f68337061a 0x33445382ef1a6e))))) (q (q (q (q (w 0x13448087e705a6 0x89c3db80830096 0x3c4014811d0966 0x2c40483bb0012) (w 0x29f401382b900ba 0x124478801111ca 0xeec6f283bb09a2 0x1260798ad88053)) (q (w 0x1db47988bc11a62 0x424113404d8d86 0x279a0acc7150c22 0xdcc1bd890d0392) (w 0x86c03a86bf0fce 0xb4445380cd0252 0x21e4593805700a6 0x240431a83a701e2))) (q (q (w 0x34dc6bd80550b76 0x2394407841b0f6e 0x29f400880270afa 0x2c40483bb0012) (w 0x216445340538052 0x132407884b513da 0x1de475f40cd89a2 0x16406641878e3e)) (q (w 0x225447283bb00ae 0x1661e4800b1012 0x2402c865709a1 0x15e43e640598776) (w 0x86c4ff804c819b 0xc3c45382e30252 0x241446280cd0ace 0x34c456a404d91e2)))) (q (q (q (w 0x24040268878819b 0x16b42dd803b104e 0x15420f88c70232 0x239402c857d09a2) (w 0x2c40483bb112a 0x2be2026c0530052 0x14e363843b01e6 0x15636586cd030d)) (q (w 0x4a47988f4b03c6 0x202448288c5114e 0x18545bf888680b3 0xdbc1b487cd0bb2) (w 0x1b2c3d0871f072e 0xb442a089050d92 0x7e41b48e68830f 0x62e16886e906de))) (q (q (w 0x1b5c0c587750199 0x2be4091843b0d3a 0x21e40c38bc102b6 0x240402c83190672) (w 0x209c4638fe10076 0x46408d8109061a 0x2414462856901e2 0x23940058809009a)) (q (w 0x10ec56a4059912a 0x34c45e081231d22 0x334024815a819b 0x1265e081811a62) (w 0x3b3c4638487046d 0xc542ec82090af2 0x1e841cb83730f9a 0xeec3bc87730e42)))))) (q (q (q (q (q (w 0x35f426086350a82 0x122066c2d100b2 0xd4c18c80cd030e 0x24140058809118a) (w 0x240444a88e5009a 0x3c640e9404990f2 0x82412380cd8426 0xe5c1b9831503ca)) (q (w 0x1b9c43c835305a2 0x61e365871f0d92 0x3320c5c5110cdd 0x1bac1cb824706e6) (w 0x62c26d875b0e42 0xb441a98a890fce 0x12425a8827030e 0x2024026889511ca))) (q (q (w 0x79443c80090016 0x18d418a8209040e 0x2c62066c0591afa 0x47c77b833706ca) (w 0x82410388c7019a 0xd4c260862d062a 0x35f40248635104e 0x2c026800900b2)) (q (w 0xee423a816c8093 0x3a41f38e3d083a 0x13041dd80090b5a 0x1241018ef0819b) (w 0x1646be8e07019a 0x5b2024c0290776 0x195c1f085850bc2 0x35ec20d8631061a)))) (q (q (q (w 0x23c453e80271a6e 0xeec004804d0092 0xdb442540498052 0x13040c1816d07c2) (w 0x106c0248d370c62 0x29f401384230b76 0x1361dd802911e2 0x16657c81811dad)) (q (w 0x248c4f48b0509b1 0x33628b85ef07a6 0x243478a971e71 0x3a6117804d0a82) (w 0x2f443198a531eb5 0x8bc074864d1b1a 0x2408f8129114e 0x3a62dd800b1012))) (q (q (w 0xf243bc8c091db9 0x3a400d88b70d9a 0x202402480fb0052 0x224c463804d0016) (w 0x7ac1ae40e98032 0x3a443c818380de 0x2c404804901f6 0x61e1b6804881d3)) (q (w 0x3a602480e9207d 0x1f9a02ac0551e61 0x112c15f849f0192 0x15342dd826903ee) (w 0x124c43c8ec301ba 0x84c10d86b1087a 0xde41908ed11d56 0xd4417281291252))))) (q (q (q (q (w 0x23141dd8009114e 0x400c8029120a 0x144c28b809f1202 0x249c28881b91126) (w 0x1de436486b30d86 0x61c413836b0d9a 0x202407d804d01d2 0x35f2000c0490016)) (q (w 0x122c064cd8d0c6a 0xe3c5e88dd1046a 0x19340048f190d56 0x3cc20c5c893118e) (w 0x209c0c588a70002 0x144428c890d030e 0x64026809f01d2 0x124005880901f6))) (q (q (w 0x17b44c740018156 0x1b3c0bc40ab8a32 0x2b2476884b901be 0xb94494805506ea) (w 0x248c15589271e96 0x56c362836b0d86 0x24b443e835480ab 0x45c15b8d7d1c0e)) (q (w 0x3c645e8838f0d56 0x12400583bb0012 0x243441380df8c9a 0x240408f8055114e) (w 0x444a88e5013e 0x20244828049009a 0x1241b688c50016 0x1b0c491894d0156)))) (q (q (q (w 0x27c480804d02b6 0x2024024889511ca 0x37aa055c11f0016 0x1d6470487c71bf6) (w 0xabc26d89630eda 0x3a67a585190bda 0x242dd887d03ed 0xdac2ef41798776)) (q (w 0x16416887930c2a 0x407c06e817910f2 0x29fc2a587e7090e 0x13446285691c12) (w 0x2024024889511ca 0x1e6c3b686c30016 0x1a741b582e882f3 0x37c45381530076))) (q (q (w 0x130407a80010e2e 0x35f425a80e9121a 0x27c480811f01e2 0x2414026889511ca) (w 0x2ac07c8827118a 0x54e024800b1012 0x229c1728cd91dbd 0x13741ea869d01be)) (q (w 0x40a989271246 0x12d4074890d01ea 0x240408f80f11afa 0x13444a88e5013e) (w 0x3e441388c5120a 0x12400588090156 0x37e24f80dc8157 0xafc3f385e116de))))))) (q (q (q (q (q (q (w 0x224c1cb8f930cbe 0x3dfc729861682a7 0x1f9c24d82d500be 0x3dbc2f581c102f2) (w 0x3c407a8e070d0a 0xeec7a5815b02be 0x24040268001118a 0x2ac44a88e5013e)) (q (w 0x1243cd876d0d86 0xdcc449800b1012 0x1c5c0dc864d02a6 0x229c1cd8bd082a7) (w 0x49c09181290d3a 0x2314004864d02a6 0x22544728001120a 0x54e00588090092))) (q (q (w 0x229c13986b70fcd 0x14642b58f3914fe 0x240a9890d0d1e 0x27c480804d0a82) (w 0x2024024889511ca 0x40fc3b680ab0016 0x17b415741538092 0xadc06441798a32)) (q (w 0x1aac0c58bd1022e 0x243432680ab0012 0x54c1b6882702f2 0x2254472809f1202) (w 0x2c4048049009a 0x251c66c8ad28193 0x229a02ac2e500aa 0x241446280550192)))) (q (q (q (w 0x27c480804d0002 0x54c493889511ca 0x15600588090092 0x3bc2064c18f207d) (w 0x36341988355049e 0xeec6be8e070c6a 0x6f4064838f0016 0x1aac1c78dd11ede)) (q (w 0x2ac024809f0c9a 0x239402a8129114e 0x2ae0058809112a 0x2d146fd8a490e3d) (w 0x243428c80c98bda 0x48c748869d0156 0x54c4a68055024e 0x1340008905118a))) (q (q (w 0x2254472809f1202 0x15600588090092 0x193467f85e10cbd 0x32448680ab80aa) (w 0x1a741c9894d120a 0x3d9446280011642 0x12404f89011246 0x225447280550a22)) (q (w 0x60058809009a 0x407c6f584f101b9 0x4746be40c9830a 0x3400380c902da) (w 0x54e0058ced08f2 0xbc5bf868f1739 0x2dbc05f80d1057e 0x209c44980c90382))))) (q (q (q (q (w 0x3b7443c80591aca 0x2ac486843902a6 0x152c3f38487091a 0x1e6c2a38e0914fe) (w 0x144400086c30eda 0x239404f890100aa 0x1240268541112a 0x231440489050052)) (q (w 0x89a000c00b0776 0x34c1ad8029811e 0x37bc14a805b04fa 0xdb415f8957173e) (w 0x3e4c1cb84750fa6 0x37441b98ccf0712 0x844168b171422 0x714131402f90f2))) (q (q (w 0xdb43f8886b12d2 0x3e4c2b58e730fa6 0x219401787ab10f6 0xbe43c802110e6) (w 0x47c026c36d08fd 0x9b43b6837302f2 0x21e202ac5ed0a8e 0x14cc263405999aa)) (q (w 0x2ae23084ce813f 0x27c06e830909cd 0x20b44c98cb713a2 0x51c1d240bf897a) (w 0x32625e84eb029a 0x386c3e982bf01a5 0x2cd44f4879b1b2e 0x21c401088730bda)))) (q (q (q (w 0x13c22b8d63089e 0x21bc43d83f50992 0x14ec2998539013e 0xf2443584bd0a56) (w 0x21e401080c908fa 0x27e4168163017e 0x3aa05fc3f307c5 0x2c5c43d40c9892a)) (q (w 0x3b6c4358d3908ea 0x9c3fc87f10fa6 0x15540e381c91b6e 0x21cc3468db90ab2) (w 0x21e404f886d0042 0x1744163904481a3 0x12343a1836f06d2 0x1320a3c76d0a96))) (q (q (w 0xabc338811f06e6 0x141c2828147129a 0x15ac43285ed00aa 0x84439886710ea) (w 0x13643c809f10da 0x1fc47d480630fa5 0x21ac2f68a2b009a 0x21e401088731ce6)) (q (w 0x344437809f10da 0xba02ac05910f6 0x21cc68887c90e42 0x28ac43d886d0042) (w 0x1eac068886f013e 0xbe43c805900aa 0x21ec739890b10d5 0x20b408688690d0e)))))) (q (q (q (q (q (w 0xbc408802110e6 0x27c43680d110de 0x15ac3f8405590f2 0x84439886500aa) (w 0x335443d809f10da 0x15643c80d110de 0x1bb435b80a71231 0x3ea43e980830382)) (q (w 0x17b451581b91a4a 0x39cc435826f1ace 0x21b4010887300aa 0x204466a887b013e) (w 0x20b4068886f005e 0x83c39e402f90f2 0x15643c85b70776 0x7644378027101d))) (q (q (w 0x21ec02a88650ad6 0x2c4b682a10fe2 0x21cc41685b70776 0x144404f886d0042) (w 0x34a02ac879005e 0x37cc24087f9082e 0xa4476d85ed133a 0x21ec3d581151bde)) (q (w 0x33543308c8d0e52 0x21cc3468dad004e 0x21e401785110042 0x1dac072406380aa) (w 0x3e4c1b687d30692 0x1f2448587211022 0xdec2b58d110fe2 0x21b40108873105a)))) (q (q (q (w 0x21e40178511013e 0x18e031886f10ca 0x18c068ccd510f5 0x16443d406390f2) (w 0x20440178511009a 0x2d1456b869c80b3 0x51e38b86c30ef6 0x20dc3388e8b1ee5)) (q (w 0x17b409f8147129a 0x1fc449a80d10ac6 0x419c137810d0076 0x21b4433887501e2) (w 0x14440108873013e 0xc6402a8871005e 0x6ca068c87900c6 0x20c0e088b50716))) (q (q (w 0x359c13787d31a4a 0x144441680591f52 0x17b404f8541005e 0x344434868710f6) (w 0x21e4010887300c6 0x196404382da80b3 0x1fc41a1813b02e2 0x18c01080d100b2)) (q (w 0x1343f8405990f2 0x19dc43d88111792 0x144402c833d0c02 0x21e40318055005e) (w 0x130471a83a6809b 0x3b6c341899319da 0x844168b7b0386 0x1a342af802f013e))))) (q (q (q (q (w 0xcf46d6802710f2 0x2e9434685251be2 0x21e4031804d10de 0x39cc33c886e809b) (w 0x134435805b10f6 0x84439809f10da 0x1784208405590f2 0xbc43c805512ae)) (q (w 0x27c436804d00b6 0x11e0238222805f 0x169414082070af5 0xa3430a404d867a) (w 0x30c5d24055859a 0x18b42ad880880b3 0x3ca2031c0590cba 0x231c56f803b1856))) (q (q (w 0x173c1ad865b01e2 0x15b40f280250756 0x2f8418f86250ade 0x197431683190006) (w 0x27e3278827120a 0x295460980651ea5 0x1c5c3e48f3102be 0x1c2c493870d0d96)) (q (w 0x34609483190006 0x3cc413a8c1b1ea5 0x1c84366894d14aa 0xc6400187830ef6) (w 0x27c094837b0646 0x2434413837b01a2 0x193c094890511f6 0x1764472865d0c8a)))) (q (q (q (w 0x18c02c8661133e 0x22f431a855a80b3 0x9d47b54063868a 0xc38686cd0646) (w 0x1994068409f8632 0x147473f85d301c2 0x27c3ad89f70a3e 0x77c3cf87c30efa)) (q (w 0xda416382790dee 0xc640018a5506de 0x417204fc37b0252 0xc8c5ef85d30036) (w 0x11a478386c70f42 0x2c443dc8927129a 0xc38b871b0e3a 0x27c1bd81290632))) (q (q (w 0x1f9c0e483a3104e 0x2434094837b1eaa 0x2394404890511f6 0x164346868900c6) (w 0x48457540598486 0x11bc297880a80c7 0x4a445b409f8a22 0x27e28883cf013e)) (q (w 0x155404f88831bed 0xd2c4348c3d01e2 0xfec010868d174a 0x1f1473185d2813f) (w 0x147c10f878b0f36 0x2bc7b685ed1e0e 0xc41bd890108de 0x241418c8003121a))))))))) (q (q (q (q (q (q (q (q (w 0x27c47d8541133e 0x1ebc29788e6813f 0x1a3446f8c3d0aaa 0x27c46e88e50042) (w 0x121202cc05907f6 0x27e646865d0e52 0x16c47280d18d1a 0x11ba02cc05907f6)) (q (w 0x16e09485ed09aa 0x26ca070c5ed1055 0x28fc79541478f9e 0x176c1c987ee82a7) (w 0x61e2b9856f003e 0x6620c5c1d71669 0x194432f817f1bde 0x383c34e8796831f))) (q (q (w 0x23404088c68367 0xafc16880cf005e 0x6f608b846a819f 0x74e21b84330959) (w 0x17b44f4894d208d 0x77e59187fa83af 0x3e420f5c675005d 0x1b4a0fbc7cb1716)) (q (w 0x1c5c52a41f98562 0x8446f82d103ae 0x12ec0d9420786f6 0x6ce39086cd0dd6) (w 0x123c0388bb31385 0x1b2c3ba816102b6 0x5ee08c817a8413 0x2eb407a83b3087d)))) (q (q (q (w 0x514171838d0032 0xdcc19a832f023e 0x1bd43928ca1133a 0x84c10b85db0d36) (w 0xd9c09f8e7115ce 0xb4445788e10bda 0x23742628e150f02 0x1ff4017802111be)) (q (w 0xc0c34c420f80d6 0x2f5c36686eb02c2 0xb4424a807b10a2 0x10ac40387a6846f) (w 0x2332123c2d10c86 0x239c2f682371646 0x8446f820f19aa 0x83e03587fd005e))) (q (q (w 0x385431c89e115cd 0x23340f9801711ba 0xbc1688d15092a 0x8446f85ed00d6) (w 0x13dc1eb818a802f 0x87435c89bb0e5a 0x7cc46e8e71027e 0x1254249848d119a)) (q (w 0x2674215837706fa 0x237c01785ed05a2 0x7ce47088af0042 0x20cc74684cd11b9) (w 0x1e7c222877d1436 0x150c32182470f3a 0x22bc470801703e6 0x17b403587fd005e))))) (q (q (q (q (w 0xcf443b802111be 0x3efc3644017841e 0x2b2c58081610b16 0x236a0f9c2d100f6) (w 0x33d2107c0170cf2 0x237c10788dd10fe 0x3c401782d10042 0x278400b88db0a4a)) (q (w 0x83e00b88db0d1a 0x5c46d833d1749 0x81c43b4017841e 0xbc01088df0436) (w 0x2e9200bc0171136 0x278430942078682 0x125433687c50f42 0x239c2f68ba511b6))) (q (q (w 0xdcc01088df19aa 0x16f446680c30c8a 0x83e00b865d0aba 0xbbc19782510acd) (w 0x19b211bc0c30e02 0x198432285d91a66 0x335447385ed0cba 0x23345d288db092a)) (q (w 0x237c00b80c312f2 0x8dc44d837b0042 0x5c66a88e7041e 0x11fc27d8144841f) (w 0x5161b9837b1136 0x8de0ed8bbd08fd 0x15ec27d81fb1dee 0x230a123c8451136)))) (q (q (q (w 0x246c02a867118d2 0x1c2438687a10f92 0x80c17188dd063e 0x1a4418b83110536) (w 0x17b445788e102f6 0x514061802111be 0x1a3446d824711ce 0x1ac3fe801719aa)) (q (w 0x246c4dd4055841e 0x2b9c3be82cd0f3a 0x31a43a88e7f1bf2 0x5ee2b185ed13d6) (w 0x281c59a88190fbd 0x89a127c7210f12 0xf246e68dd70dc6 0x2cd415f87df0426))) (q (q (w 0x1e2452a8a0716ee 0x17b43e487c30e42 0x98e0618ab484a3 0x2e6425782cd02ed) (w 0x1f5433d8e7f092a 0x27ac63487510c42 0x22bc47082510cda 0x237c0a280c30bda)) (q (w 0x8ac12741778042 0x5ec11387c90f86 0xa6c0f2820105e6 0x5dc34883170622) (w 0x15408f826311ba 0x22bc4708145048e 0x3354473802111be 0x1a3446d80170186)))))) (q (q (q (q (q (w 0x81c44d4055841e 0x6345d9414583de 0x84c39085b314aa 0x94c37887310512) (w 0xd9c1b58edf0ac6 0x1f5411e88dd06da 0x22bc47082e506f6 0x16f401088df0bda)) (q (w 0x1ff405a88db119a 0x3354473805500d6 0x398c5dc40b5802e 0x2d45d1889a82ef) (w 0x226a05ac017119a 0x1ac3fe837f1a5a 0x2384457802111be 0x33544738055016a))) (q (q (w 0x2e244b3417b802e 0x32e20c6c5ed1f5a 0x328432287171d3a 0x17642ed865f0a8a) (w 0x158c24a818d101a 0x5ec46e85ed027e 0x335447388af11c2 0x2d402a802111be)) (q (w 0x5ec0a288da82f7 0x33544738055016a 0x237c03587fd002e 0x126475c40178042) (w 0x2d600b88e480ab 0xba0a2c26b005d 0x18d4188417b8406 0x40c1798312831b)))) (q (q (q (w 0x13c0c684ea83df 0x1c3a0c6c14102e2 0xba101c8c71e56 0xb4c5ba4207956a) (w 0x23cc47588cf0fc2 0x8f600588e8841f 0x29da042c085005d 0x4dc3fb42478436)) (q (w 0x2c44c41378042 0x99c017424f913e 0x6ac184893c84a3 0x2432129c3e5097a) (w 0x1b544a340c98192 0x99e1f480dc84c7 0x9ae298853701b9 0x181a13ac0f1099d))) (q (q (w 0x72c690427d8042 0xa6e0e087a48513 0x1d72157c0211ab9 0x172c73541dd83ba) (w 0x39e07384e8856f 0xf2a15cc1c10ce5 0x72c03f42db8a2e 0x72e0e0849c80ff)) (q (w 0xba174c011081d 0xb6401742ed8696 0x7ee0fd802e85b3 0xba17ec5b9005d) (w 0x16bc01743038b7a 0xc7e2da802e8613 0xba191c341005d 0x97401742d785ae))))) (q (q (q (q (w 0x25e04b802e84bb 0xba04dc09b005d 0x244017409d813a 0x236046802e8123) (w 0xba040c081005d 0x80401740898112 0xcde19f802e8403 0xba19cc339005d)) (q (w 0x8a4017425584aa 0x8ae115802e8453 0xba116c22d005d 0x8c401742338466) (w 0x7fe0ff802e8463 0xba102c205005d 0x96c0174095812a 0x8be117802e84b7))) (q (q (w 0xba061c0c3005d 0x9a4017426184c2 0xbe132802e84d3 0x83211fc243047d) (w 0x90c105420d8486 0x28612180a08417 0x171a132c24306a5 0x90c2e1433b8486)) (q (w 0xd0612185c0867f 0xd3a1a2c2430699 0x5ec2c142438486 0x160c14a820a8697) (w 0x904017420b8afe 0xd3617686408483 0xc121a7c0c30c81 0x57607d815d003a)))) (q (q (q (w 0x29416c808d01b1 0xd4e1178226814b 0xc8c82b8335145e 0xe442ff83ae86ab) (w 0xd9609e84ec86b7 0x23c43e684952011 0x1f1c3c68b3e8717 0xbe600382f8871b)) (q (w 0xc8452b80451f39 0x95468d82268643 0x95619b8091010a 0x12f42658c771071) (w 0x1f9c4b58b0a8737 0x942fd43a191ae 0x241c581824d043a 0x1ec1e78755148a))) (q (q (w 0x1ada012ca1b1516 0x2e4c4538511023e 0xf3c42e8d4b121e 0x40608082268747) (w 0x2cfa1d2c0911951 0x17a21d3c5110792 0xece25e8b1f122e 0x5cc0b78d010201)) (q (w 0x2de2080cb4d0286 0xbf41a643b98272 0xabc12c867c8797 0x256212cc53b027a) (w 0xc0c32042af822e 0xeca1edc2ed07af 0x137c11343f38286 0x2fa1fac6350982))))))) (q (q (q (q (q (q (w 0x8cc2d340bf897a 0x814349440787ce 0x2012207c3090aca 0xc0c1a7441187ca) (w 0x107619f8640882f 0x1394288821318f5 0x17b44f4894d16fa 0x344463288888867)) (q (w 0xafc1344435929a 0x43c1008316886f 0x10e617e873e821f 0x112e5938d3f044d) (w 0xde08d80370b39 0xf242888f8f1669 0x331a226cb1f142e 0x53c23f843306e6))) (q (q (w 0xb44662444f867a 0x118619183d688b7 0x2e42234c4350e2d 0xf84192818b02da) (w 0x2e47608a270792 0x3ad2192c1c10536 0x82a1f0c6e1129a 0x6444c8420b8c62)) (q (w 0x11ae25e8d088323 0x15e02b84831139 0x12e025804f163d 0x13e19882b3047d) (w 0x52617b81490816 0x4d417b804f0665 0x8404380930f5a 0x954562404f8686)))) (q (q (q (w 0x21404887ad026a 0x9560868760826b 0x4d417681710ed6 0xbb46df41358276) (w 0x1f142188d928567 0x17b43c6878b0eb2 0xacc1e788f30732 0x158c4678135113a)) (q (w 0x4d608f802111d6 0x132c04284c1044d 0x89a159c3a502e2 0x1a840ba8d191172) (w 0xdb440f8ee9021a 0x4d4159439985da 0x1dac21c82ed11d2 0x8a414041358732))) (q (q (w 0x22b41c382f5066a 0x25dc17b83528567 0x3f1c11342f792f6 0x6dc0dd817d02fe) (w 0x4d61ed813486a7 0x4d412b8dbf11e5 0x8447585b711d2 0xe6409d889c8733)) (q (w 0x9545e443998c82 0x23ac4798257113a 0xe640b88dbf0042 0x4d432085b711d2) (w 0x40c179831084ab 0x36fc479823d1c96 0x22743f08227059e 0x21c02780990126))))) (q (q (q (q (w 0x4d401088eb04aa 0x1e2c011823c809f 0x1c244e7877d0dce 0xd241728a1d0e0a) (w 0x13c1a1889d0436 0x8e01088eb026a 0x21e32686871305 0x8c479800b11d2)) (q (w 0x13c1a18349113a 0x8e09a802111d6 0x71402e80150fc1 0x20ea00ac16f02e2) (w 0x1dac00a811f19c2 0x227410d837b063a 0xf3c09a83491792 0x844758023119e))) (q (q (w 0x2ba00accd511e6 0x84475804f8436 0x79c1648d288127 0x12443c840af8506) (w 0x40e2f68b7f0c32 0x17b44f48ea51111 0x1e6c057810283cf 0x147409d81e70dc2)) (q (w 0x15a4168846f1676 0x22741a18ac5067e 0x335447980150126 0x4d401188cf079e) (w 0x2124459802111d6 0x119426d401591e2 0x7bc113402389ba 0x24e042809104b6)))) (q (q (q (w 0x7ec7828ef70a05 0x2be2bd88490402 0x4d605781170ec1 0xf0c114892d099d) (w 0x1a1c1c78eff04fa 0x1bdc2188e5e847b 0x1f142e98e8b1d22 0x27a43c587590f36)) (q (w 0xf3c7b6813f0f1a 0x956237851f0bda 0xbf434983c51c0d 0x8f609a823c84b7) (w 0x954474820504b5 0x6409a823d11e6 0x543ff88ed1166 0xf5c467802111d6))) (q (q (w 0x2e0c45a4135815e 0x365c3f087610382 0x144478281e70f36 0xf3c42485ed08de) (w 0x4d478282f683cf 0x96e0408a02847b 0x1adc11382d9014e 0x1d8413ec1c11506)) (q (w 0x3c44888f050fc2 0x23cc23781e70a22 0xf3c0578135047a 0x1ffc42483d7119e) (w 0xc8c01088eb002a 0xeec10584c8815f 0x14647b241358b6e 0x7a60f4866a83cf)))))) (q (q (q (q (q (w 0x7fc05382d90531 0x178c0ff8580847b 0x214048822683ff 0xb260fd85668123) (w 0x1bea167c69d1e3d 0x54619c822f02a2 0x3c7a164c3390591 0x5446d42f386e6)) (q (w 0xc76828842c802b 0xc640018be1059d 0x1a7c29a80dc859f 0xe961b589dc8733) (w 0x3721e1c3371cb5 0x35406b80a90176 0x1b60368b608177 0x98206bc2d51f21))) (q (q (w 0xe2452b82d90426 0x8f2205c00906e6 0x1144255423d8bc6 0x29c06c86af0532) (w 0x5600a87fe81b3 0x4ce0ba81330121 0xba0bac2f1061d 0x53476044318466)) (q (w 0xfbe1f782330102 0x2f605e82d70579 0x8b62ff822d0722 0x3b2211fc2b5047d) (w 0xad6491890f019a 0x3b946d18051047d 0xb2a028c13b0376 0x2d220c6c76b031a)))) (q (q (q (w 0x240d5826b04a6 0x33641d2815a847f 0xfac15c425385ca 0x23411342bd897a) (w 0xcdc1f9408d8102 0x89c054825a8597 0x7041c8c1bd01ba 0x2940d080d2874b)) (q (w 0x34e3b18f6a814b 0x89a0d0c0090a51 0x358c57141118222 0xfce5e980dc87d7) (w 0x6d2065c4950195 0x3cfc06b41b58a36 0xe241a944399f26 0x28e00480a3014e))) (q (q (w 0xd4e44c83db0fe9 0x26743e4829d0751 0xdec28d85f90ce2 0x1f2462f8462853b) (w 0x1d921d4c7790f1e 0x37ac286829d1cc6 0x25ac24b8c7c853b 0xe921edc8d70fce)) (q (w 0x1b445cc87e7057e 0xfac47d43a591ae 0xdcc158848b027e 0x389c23e800d074a) (w 0x3742008c0118f2 0x24042f7853b155e 0x1d7c22e823f120a 0x178464a8ae28563))))) (q (q (q (q (w 0x37432f8b950802 0xac429d8aaf1b42 0x117411f864d097a 0xe8439d8d968563) (w 0x17ac1e4827d0fce 0x229c355814f109e 0x235c32684bd0562 0x2abc06e84010a76)) (q (w 0x11744cc8809047e 0x6146f5850d0012 0x152158c8c5120a 0x37415e87e71ea2) (w 0x235c4cc8809155e 0x11142248a35047e 0x15648682b1087a 0x20412d82ad0815))) (q (q (w 0x2a47138f6f150a 0x7040de80dd1802 0x229c1a8853b057a 0x20611f864d1332) (w 0x2a84193808d005d 0x17541598211145e 0xafc2f085e70b7e 0x2432683970cbe)) (q (w 0x8464d48c32837b 0x9d4182839517cd 0x2a8417182110756 0x125432688fb0baa) (w 0x1f32108c90111ae 0x2ec40de82110bc2 0x8fc25e85410802 0x28d415e80dc837b)))) (q (q (q (w 0x1c343908081037a 0x1dbc3be87790d52 0x12542a587730f42 0x202411f83db11ae) (w 0x2e5445a41bd9332 0x12f429d822d1b42 0x17f41d742118012 0xf6c10881bc84eb)) (q (w 0x243411f89991012 0x15602a84f109e6 0xea439987211689 0x291a0decdeb0a1a) (w 0x213c3cf83c91436 0x10f422489530c26 0xdfc2f688a7037a 0x231448281851202))) (q (q (w 0xab646b8495097a 0x3d54207885f0fcd 0xfa4277811f1802 0x2f4c6d080dd172a) (w 0xdec14e843d12a6 0x12f44628905030a 0x150402a86630d1e 0xa7646b89991012)) (q (w 0xf6a133c267109d 0x37ac113851b07de 0x24140c2843d0802 0xac64cc8809118a) (w 0x2a0c158895304cd 0xab414e88a717a6 0x1544cc8809097a 0x2b8c1f78b9484cf)))))))) (q (q (q (q (q (q (w 0x2d1439880410756 0x1dc448087211436 0x152c1ed89670ef2 0x99c21485150c8e) (w 0x241426988d7092a 0x10602a89991012 0xdec08f851104c5 0x229c3228bbf16ba)) (q (w 0xe6c350865d08da 0x98e0048d6704de 0x154331868f0082 0xc8c19a40418a82) (w 0xf2450d8a9e80ab 0x5342a584eb0ee2 0x11544ab88d9092a 0x94a133c3ab0a22))) (q (q (w 0x1c34366839706ea 0x1de403888a90e42 0x152c5f18323057e 0xbf424a8641005e) (w 0x240c484819f1016 0x9ac1e388d91192 0x353c640802104ce 0x264407881630a22)) (q (w 0x2402584bd1b3a 0x1fd2129c4bd13a2 0x11341b9837b00aa 0x36741e08801029a) (w 0x1560108803097a 0x2a3c3e582bf0321 0x120c07089f108fa 0x190419187f506f6)))) (q (q (q (w 0x125402a83c705fa 0x150440187fb0bda 0x12c28884bd0042 0x19141aa889880ab) (w 0x11340c5837306f6 0xf2452c88d311a2 0x841e0814d09d6 0x3861d58511097a)) (q (w 0xf243bc8599163d 0x64624a8a590a96 0x17b4241847907e5 0xc8c0c888d31132) (w 0x3841e382fd0c82 0xeac28884bd0042 0x320a070c99900aa 0x130c17d827704f6))) (q (q (w 0x1754210847301ba 0x2254230830307ca 0x12c12980e10356 0x353c1e886a101e2) (w 0x26640b18c811322 0x240208021097a 0x12e0d483c28083 0x2052070c041207d)) (q (w 0x11341b9837b0596 0x20841eb82270282 0x208c1e582ed020a 0x175407341918042) (w 0x245c0d5889501ba 0x1a94341811d08d6 0x64441440e7897a 0x353c66a80e706da))))) (q (q (q (q (w 0x38401084bd1322 0xc242c040418082 0x2054083803e81c3 0xbd4198403f897a) (w 0x41e0048ef70502 0x200a08ec53301b9 0x20820c8c823021a 0x202a0d4c801021a)) (q (w 0x14e438842538f6a 0x9ae056877884cf 0x125403d90070a96 0x9de11f88d705a2) (w 0x13246568035163d 0x7040548cd10332 0x254c2008c0107b6 0x14444808827097a))) (q (q (w 0x24ec51240358012 0x3c4453811f05ca 0x26441cd8c5711f6 0x9dc48680350002) (w 0x240441380410a22 0x3a343ab8740806b 0xb4424a8ae30756 0x235c6d0807b172a)) (q (w 0x1044808035183a 0x2d7a01ac827097a 0x3c40568ae30e82 0x9dc2a182d103e6) (w 0x163a13bc04100f6 0x9dc48682d1092a 0x9ee020803511ae 0x243413d85150559)))) (q (q (q (w 0x162441388d704ee 0xeac2874277806a 0x3c445384c90ac6 0x44c8839b11f6) (w 0x104413803504ee 0x40fa01ac36d097a 0xd440482779332 0x1dcc3d0838a806b)) (q (w 0x9ee24a85410a96 0xd6c5428d1d0501 0x3aea14ec0090c9a 0x1e0c1b583670dd6) (w 0xdb40c842ad9066 0x264428880f1200a 0x2424a802102c6 0x4061a181008563))) (q (q (w 0x8402082b111a5 0x8e445042b1806a 0x12f401083d118ee 0x144447a89031bee) (w 0x840b18895047e 0xd402082b10012 0x4fc5d68e708563 0xace2f682d106ce)) (q (w 0x23f445482e5087d 0x7cc46c889518ee 0x2e541d58cd504a6 0x61425e8c811322) (w 0x10fc310818a857b 0x6a40f988d085eb 0xd1469f83c905ea 0x99c010833f0c82)))))) (q (q (q (w 0xfa0d4c3ab0a22 0x12f402781a918ee 0x26446a78999172a 0x61425e81631902) (w 0x227a01fc009057a 0x99c010833f158a 0x58c288804f05ea 0xf941e48c810756)) (q (w 0x4141138141163e 0x2425e8d4f1322 0x12f44c88d4f01ce 0xfc66a84e30042) (w 0xac401a8041194a 0xfe0a18100806b 0x12f44c88d4f01cd 0x220c47540418042))) (q (q (w 0xf8c23c8d3e8203 0x18fc19f8b97068a 0x23a20a0c0210c76 0x23a2158c68d04ce) (w 0x2ec402b42bd85d2 0x17b409f8e9d089a 0xba415e88f311da 0x353c5ca8cd504ce)) (w 0x12f40b18c811322 0x1ccc00480210202 0x15e0c280350a16 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644874441),(1,1491011),(2,19949194611137382822494212),(4,163),(5,15369576601),(7,67103315912816914985099409),(8,15101255881),(9,127008962437172),(10,123159664394264),(11,16711860310),(13,153933305790469),(16,2040039),(17,1540278906820091926),(18,8539149489011801589452036743962649),(19,123709689569481),(20,905303799182205062),(23,8560081975006121230376),(24,1144041305388277813),(26,118204010307637),(27,1121514516997251124),(28,59243416400319521383055493),(31,9187446923243294007449),(32,1121514515185467445),(35,262464748901864310168371920935),(36,136354811420724),(37,67405547403755416007540776),(38,75264081717566571977818164),(39,572013781216305193),(40,631418941461381934648392884265),(41,1042469140390452431277776936985),(42,186344292816714818166376685182454628992978082765013016),(43,1121514515252092981),(44,1026944424460492855),(45,4685936913317500477465),(49,8215069157966257760551216481492998),(51,1720444882952609847),(53,14362550358),(54,1477220814515478533),(62,178283314408939000453610389508),(63,522459663867091640850098307217),(64,421992509154936438906108950821249638375464),(66,84121834545192),(67,77078207942907607892009001),(68,110510113611816),(70,80274080735272),(72,84122438541352),(73,8597011484801921089576),(74,110510113595432),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,17181737160),(80,11879448617),(81,77077212075463599038013581),(82,4219177004745136744132275436822568),(85,12102009949645450109001),(86,15975119085003753037832),(87,9187487455635644801064),(90,1753174),(91,423386198627786759),(93,539804727765020336780639010951),(94,8781505959233355653160),(95,1153061707709104343),(97,136901613223976),(100,76775939626038804164976702),(101,13577375652034265030697),(102,1860043277463117903),(103,74959304431815865608011825),(104,136904500322504),(105,5679337154376127645231491292798982),(106,7674638256168252833927),(107,202317522280465),(108,4543754980432807702245641485951112),(110,14631420108),(111,981899631423725713),(112,8707903660214080274472),(113,4685909891718528237593),(114,828746454008995892),(115,69521167430437987406610485),(116,2576128494085509559744832416743446),(117,4685968444013859700798),(118,548888),(119,1121522214787014809),(126,127003794268213),(127,1022627332297918447693813170216),(128,126454374121568),(129,61147063927171668474762922607654600748),(131,828762948428464278),(132,10000425012),(133,932355636938809479),(135,828746453001601064),(136,84122639941766),(137,314470321249072618537153339414),(138,130307430326444),(140,10537312308),(141,10000310324),(142,122609976590540),(151,9187302795410364612756),(152,25994340335139282386731012),(153,6789122479188268449832),(154,9187509983531801944105),(155,1121514518138265747),(159,495452590638014509),(160,5192913420079939192178165108088873),(162,8560118009300698333224),(163,16644251797),(164,69521167556555819269013545),(168,968374534258720808),(169,1116979029519556753),(172,1031442525657808948),(174,93097618525725993520513029),(177,14899929250),(178,1067479019929772084),(179,38386973832971925674164232),(180,12617996332615961337863),(182,14161658060),(186,102816686571572),(187,32040113293506473896615982),(188,15237582618668124790806),(189,125905154768936),(192,1261055727171215367),(193,238713321916891141),(195,7220787912409269526703147860434950),(197,4686022490508392906822),(198,118209849270324),(199,125356876234909),(200,1035909834756816920),(201,842261101785809036),(203,1657381293090267177),(207,17047003262),(208,17114603735),(210,122606083801228),(211,1148555358832615535),(212,1526532446754527790418126976670072425292182068932097835028),(213,14430085321),(214,14899929223),(215,1873556823916224580),(216,67405289009711401925705864),(217,71947041400352655986627024470765936658),(218,572010484359356478),(220,14899962013),(222,21103644623548494534826630339604422684),(229,77075441197039722041581620),(231,1153045213155139729),(232,572017631386066966),(233,120410550632592),(234,125357748052009),(235,1860056472005099558),(236,38387195225429857884610585),(237,1121500773101920308),(238,90719642501172),(239,9187509974187295440920),(240,2150175606465101724096830399414301),(241,436899197472710678),(243,103367843513969610435272711),(244,6287809450948010921296975135686660),(245,125906362728488),(247,828752501658509364),(248,4685968444013859799131),(249,3800466168482948653076),(250,10773132750418941878276),(251,111226783863323117767434264),(252,1319612969164136492),(253,95118829191208),(254,1013428127080710198),(255,1044961022799355944),(256,90718635196456),(257,614085361879020636341609308292),(258,125905155432488),(259,136904567095336),(260,71282427402458384919758670520064876564),(261,70126147096801533481099305),(262,1026915284114505769),(263,5152301559452820807228901766275080),(264,9408879927313831174184),(273,262460819745340580137078677510),(274,1022608598670229528097451335705),(275,9798992004),(276,100617059360808),(277,96218475716648),(278,1148544910317723688),(279,100616522227752),(280,127005875298344),(281,127004801294376),(283,1121500773101895732),(284,4685927911617213161513),(286,1031419432960925736),(287,17114521801),(288,4706088535477877643378293350645800),(289,1116994424627699753),(290,7139670653093635900641845482405892),(291,255039829302720546188015509512),(292,1855534175713697814),(295,819739251532431414),(296,8560118003803140194344),(297,1143996227424321560),(298,21103644623549703239208749392168427524),(299,572013784303329321),(300,9445881521099935244441),(301,6493974569610130808872),(302,128105521225768),(303,1022569606016082725675769102377),(304,6789194543930004275240),(305,77380403008781258459177013),(306,1116994424628510761),(308,8560118009300832550952),(309,13023640033210224779272),(310,4685968444013859799102),(311,13490167942),(312,7181353014),(314,1148544913472348350),(315,136353871503413),(316,69952773394358380187960934883754450966),(317,1116946040210661417),(318,549700691776408438836449804328),(319,1059708713483270558811305730077),(320,102266259734690),(322,13578406980197492211757),(323,1022576859423557065249462099972),(324,6789108968389319204997),(325,1008924524299419701),(327,64987510873690425371467801),(329,262473513798528459466831339524),(331,1067448230181314708),(333,923348435066822791),(334,77077544427641034897596566),(336,1794244),(337,1013423728363831446),(338,1333122118241820708),(339,1148548762098589886),(340,982999348172499781774869766169),(341,1540284404982276118),(342,2150190464163055853005164232458244),(343,999917325649158293),(344,77682671393209559456448608),(345,2576128494085657039105885321969668),(346,562164084513662869733742491557176617222172),(347,38085258954455229361668140),(348,10537279622),(349,8523413693230765957263),(352,175930383654953),(354,4685968442362444505105),(356,100616924201000),(357,69521167628617264013713448),(359,6491138628031713335213489223942148),(363,97318524297256),(364,97318390079528),(365,436896997912944648),(366,7933045760948068229145),(367,123159329702032),(368,1204276),(372,136904500322519),(374,136901614051368),(375,12282388532),(376,12550823988),(377,1819630184136785973),(379,9408668240538688847912),(380,8560325195776761331845),(382,136904835899432),(385,136904835670056),(387,101716839407668),(388,128108608659496),(389,8376890211578125316253144548843529),(390,101715899752500),(391,101167016476724),(392,101167016345652),(393,828760198978109492),(394,97867541938228),(395,101166076821556),(398,32039854985043497655418929),(399,128108608430120),(400,421967748693122351399040358732620361777156),(401,136901614297128),(402,104500889763110319585074434674298838517320764915109987732882759774),(404,1040453574143000708),(405,572024230267830320),(406,3579091739247999762454),(411,101717107744808),(412,101717106917416),(413,1117020815994978345),(414,136901614297140),(415,1049465172316979241),(416,1117020816129425449),(418,833265996822650921),(419,1945624864925204542),(420,136901614051380),(421,8560320698773867495464),(422,136904768167976),(423,136904767340584),(425,9187298243425580941336),(428,170428262178838),(429,140203236507823),(430,184667377609375752),(431,6490633536406168440485859173646340),(432,140754200338633),(433,15101255833),(434,122060220711065),(440,3910970980995202121756),(449,38085074311363111413989420),(451,1148522920622260386),(452,140200551743650),(454,1927610466415919174),(456,36225824113295491616301871976443682856),(457,1842008532686258180),(460,77076954019223093321638038),(461,1117010918578249885),(463,1540300898059345987),(465,56829527283285688383513279477358075929),(467,14094924883589598273639),(471,140203706269886),(473,69521167628617264081068182),(474,99143871148959455724503044),(476,10268893316),(481,7932924198398114988072),(483,1026932878649892996),(485,136904566841384),(486,1612345298024783945),(488,14429692038),(491,136902688047144),(492,807160482324201356930176049158),(494,118211393167513),(495,1148544912465666193),(496,1337698840224841822),(497,125908712874190),(502,679957),(504,4665484109443757495728421985124487),(506,9187428908844314689668),(507,4827783005190447967763901656973446),(508,1035945575865442438),(510,1933508),(511,81922609283096),(512,118211258589317),(514,572013783833567273),(515,8781695141206379520040),(518,968296462289149960),(519,127008962027560),(520,118210989990023),(522,127008023134365),(523,136902686965800),(526,9187514501979400765481),(530,15680187379546696523784),(533,495449291633590320),(534,15053020595190753755202),(535,101167016222772),(536,70126220726134249444401192),(537,124829523803925104213090407),(538,15237978961275870044222),(539,8560118003801260433448),(540,60479649595409),(541,983009019209995691254937231378),(545,279245718563225617),(547,1657385141381210181),(549,64986552030362042471956612),(550,7932775561465114173502),(551,75263565195190918942457904),(553,554659404659050867546205044872),(556,70126146921143557438939268),(557,463904850170945558),(559,9408771827179080302737),(560,136902688038952),(563,10330505473188882989061),(564,11843778051713312546878),(565,1035946125218201734),(566,7933005284632488460420),(567,572013783833829449),(571,4239536171769933726358021562695837),(573,1585320400987480137),(575,1121500773102043188),(577,64987511328579828742283317),(580,1585320401457242185),(583,1585320400316342301),(592,1148544363515273416),(595,9187491968584946090036),(600,16644030560),(610,8412152194057900466201),(624,828746454008995975),(636,1031425481684066356),(638,14094147737),(639,14698111124),(640,767611684168060962188527058950),(645,191321466445852),(656,12913288357382778961998),(658,16711950484),(662,17114603739),(671,12101519019901194911749),(676,1661881595122647120),(679,4685909891718528278550),(685,14094114868),(691,101167352021044),(693,4685936918815998140441),(696,115462211051653),(699,17181778149),(701,136901479923764),(710,886430054901723552358106718306),(712,31133049903827740552118294),(714,101167351889972),(715,29319919473868719998050326),(717,4058720597062371844113),(719,226505905651804),(720,140200014716980),(721,1153022671556288564),(724,14698602649),(725,14094147636),(728,1148554258851373108),(738,911223011752837792160704438289),(740,4021840609816753848364),(746,15436906723),(747,3579091711206292111377),(754,1261048029516054545),(770,4685968447310246895654),(772,14429691956),(775,12618455733313997422614),(776,118210989957172),(788,14429659188),(791,1771072098453726347272),(801,202317522141225),(805,10537345171),(807,17181155380),(809,140754602909886),(810,1148542163887808564),(819,17181155481),(820,572017632728244262),(827,12349317172),(828,16711983329),(831,140203034648729),(832,1044961022799355956),(842,1769950938648330244),(843,1148543260043747380),(844,10331005444217588883464),(846,1823994134176776196),(848,1286291),(849,102815344263220),(851,15237402456538739040278),(852,3547445),(853,1148555359906676919),(854,14093884489945752133694),(859,67102135271651103778979985),(862,1585336894333083677),(863,279253416688271382),(864,15302107188),(867,3449113),(869,3514649),(870,3547417),(877,3800358072196891090951),(879,4058770141607283441705),(881,12349235252),(882,184667377609375749),(885,3547433),(887,1148542163887775796),(888,1783483730447679532),(889,12876304794493026664514),(891,1842030525603495980),(894,118210654609460),(895,950360687451996212),(897,180757986115227590320183255062),(902,3547447),(905,136899399237656),(912,3547457),(913,3252549),(915,3252551),(919,1148530615660028052),(921,3318109),(922,125357815734324),(924,100616321048628),(926,136904768413748),(927,136904768167988),(929,14942340130748496445506),(930,1878068121400131634),(931,14610298737421724516418),(932,32039854985043497655320605),(933,1544801748974714930),(934,3318111),(935,14499438108649850052614),(940,3514711),(944,123155772080181),(947,311992929939422362203222278210),(948,900800198816596040),(949,10268876852),(954,3514721),(958,3416421),(959,8560226109435851899015),(962,8523364146487838040226),(964,3449191),(968,32946918338680239438708780),(970,9371927889075674161278),(972,463918594066161671),(976,3481969),(977,1612464595372122159),(980,235860210229328),(984,436896997912944662),(985,3579082721600297181204),(989,735367516901874501899172282409),(990,2951807853050911162376),(991,110511791440006),(998,16644931808),(1000,136354073264332),(1005,7261734054629727131314445433454662),(1009,1540300897656692758),(1014,1013411082101039257),(1017,3579082725447514112020),(1031,70126147083293487673917492),(1033,4685936913317500231697),(1047,391842307055493139),(1048,1261123357538197512),(1049,13134545706772720951337),(1050,1540282755446136851),(1053,31133049917338539434254358),(1054,4685968444013389733913),(1055,140752589545632),(1056,15369183365),(1057,14942159953224739758086),(1059,32039965719553885025615900),(1062,14698602646),(1064,495449290224156713),(1065,1445725305884565583),(1067,1144029764341710901),(1069,423386195674996755),(1073,14647043593583743614985),(1076,2097300),(1090,1459208065542299657),(1093,1616862092596797462),(1099,138001058529332),(1114,783715406141620369),(1118,101167016386612),(1119,1396185707164614678),(1123,136349240836228),(1125,1540278906014343187),(1148,8032705751221024315005589015511069),(1157,110511791513753),(1159,12618036868861838114889),(1160,328801257382903825),(1161,2892057),(1163,118211594543254),(1165,1657385142790660173),(1166,1819524075560353845),(1167,140212620182001502745039476981979731525657),(1169,3383639),(1170,170428262178854),(1171,3383607),(1172,2287643992258225815572),(1176,1720444884832018494),(1177,905307647808536721),(1178,423386195406520339),(1180,1013396238090027144),(1181,1860056471401062422),(1186,2056340),(1189,140202162667673),(1190,3383679),(1193,136354408882380),(1194,981885336094474395),(1195,17114800364),(1196,999917325649092740),(1197,1612349146651205702),(1201,3579091739247999860758),(1202,3137889),(1203,4686022490508124471376),(1204,101715093651496),(1205,1117002668414541833),(1206,17114800360),(1207,33249260505570787199418406),(1210,31133049917346786107006998),(1214,1049422282772512792),(1218,53332488470545),(1219,3578997139463481761797),(1220,1932097572764876880),(1224,1761428),(1226,122060220735623),(1227,1720444884831944759),(1230,572017632124321840),(1231,2089185),(1232,140754199715892),(1233,833251703238492188),(1235,13208364209366677250121),(1237,1040442027123286151),(1238,3137905),(1239,1022615853111144877463259627542),(1243,1143996227424518168),(1244,226505905651792),(1245,262470492037476332793191841836),(1249,8032705751221024314995693410861085),(1250,140749368049826),(1251,1022627332297936452745198632966),(1253,1044947826982305928),(1256,118211594494087),(1258,2951807853050911178769),(1259,60149631014555694454841399),(1260,140204444549304),(1263,125908510998661),(1268,3383655),(1269,1720444883154198590),(1271,122060489244826),(1276,15237582613719651172374),(1277,13245217148622694719493),(1278,4686022494356415168604),(1283,175930383720465),(1284,3579091736498750930966),(1285,2951807853050911178760),(1288,140204444467390),(1289,123709488234653),(1291,14899929238),(1292,1121498015665127448),(1293,3449161),(1294,1396185707164614694),(1295,3137879),(1303,137454121574547),(1304,193520556802121),(1307,85772107948056),(1308,3579091732649990471688),(1310,3137847),(1311,86321931624581),(1312,140204444524745),(1314,3449129),(1315,1477231810236194886),(1322,175930383720496),(1324,436900845800964164),(1325,139654017458353),(1326,3800421130838347137049),(1327,4685936921015491158054),(1328,17114800276),(1330,1771072099553237975057),(1331,10331293653154673139734),(1333,125908712833230),(1335,770029838001851637697752670233),(1336,31133566345106709893292054),(1337,3514697),(1340,3578997151558109806600),(1343,193520556818449),(1344,1787965337157812228),(1345,12282208403),(1354,1026935627428962436),(1357,12101501001654193168409),(1358,3579082725450735730696),(1359,1477234008990990404),(1362,3800466180030908145686),(1363,486442092244631600),(1364,436899746289336328),(1366,1157562008733728868),(1367,17114554525),(1368,1333121018595975206),(1372,436899746759032880),(1375,29319661187924842210730009),(1376,109960827248721),(1378,136904768413849),(1382,3579082725447514095624),(1387,107604728577300715888910341),(1388,479135186863234662784820887092604862251012),(1390,2629913),(1391,279249566853939220),(1395,4058770141607484588068),(1398,1261048031395127301),(1399,15101255863),(1400,108202661339699891323461673),(1401,3800421130838347161625),(1402,1661854653530554376),(1403,71632581495848822443917348),(1405,123709957939345),(1406,127558718398628),(1407,136353871896759),(1411,15237506057473788264470),(1414,7674638264415596716168),(1415,1720444884832018526),(1416,1445703312832929799),(1421,84627611602420354080899078),(1423,14430027926),(1424,1540282755445891091),(1426,486428896494166033),(1430,828748653367820424),(1431,4058770141607283441712),(1432,1121496923066540180),(1434,1612358492500041798),(1435,4058770141607283261478),(1436,3800421132487614603289),(1437,572004986734059568),(1438,136902620463176),(1441,9445746386166904717336),(1442,1819630179841818677),(1443,16118370228216974523296889276744245254),(1446,828750302635278469),(1447,103372566488501108851007558),(1453,6420241645858012242068),(1454,138003609215111),(1459,144295842350413746536595093409384898805764),(1460,10330505474288394600455),(1461,1143993478645424169),(1467,1612349146651205670),(1469,140752589545673),(1470,945894395664112099662886658142),(1471,1657394489109307440),(1472,1148555356684542047),(1475,1933435),(1479,1261030437329993745),(1482,10537312390),(1484,495449290224156720),(1488,14899929235),(1490,16711950520),(1492,1477234008990973960),(1494,2150190453584585897409895756611588),(1495,15385134050510213914643),(1497,14647012062339038109700),(1498,13208440770560342286377),(1500,15053020599039849799746),(1501,29319919473858824393400328),(1504,1261030437598470149),(1505,855785096552194183),(1506,202326917382192),(1508,12282175540),(1511,7139670653093636022272574553079836),(1513,14698602653),(1516,237511289471024),(1520,1396149973036507155),(1536,136353871487108),(1537,1720341),(1546,153941627314184),(1550,127008492937417),(1552,2804229396311583113222),(1561,1603340847884836932),(1563,17614157431096058850378155918396276740),(1567,107607384908447333017559113),(1570,14429618245),(1577,1396163716931960851),(1578,10920927381589449711621),(1580,1396185707164639254),(1582,1771072098453726330888),(1592,1044945627757215825),(1600,1761476),(1602,238045945315336),(1603,235851754471504),(1605,2951807851951399550984),(1606,2097348),(1609,77374978936352478427512849),(1610,1067478469435760772),(1616,122408425186410819356295234),(1618,1761301),(1620,828746454143139973),(1621,122060220588185),(1625,1771072099553237975048),(1633,1044949476249747589),(1634,3800308532600855928854),(1636,226505905651785),(1638,4685936895723636596744),(1642,2089209),(1644,1396172513025081391),(1646,3456759802610970293228846808983953707041439748),(1659,31133418946813199999639560),(1663,140204377366732),(1667,59380138213393),(1671,101165338599559),(1672,1720444883556876350),(1673,202866405638224),(1675,7932928701997742358663),(1678,16779092141),(1688,193520556679197),(1690,1720389),(1693,38387195193900813410025480),(1696,828762948696596519),(1697,1603340847884836900),(1699,436899747497435158),(1700,1148555359436914863),(1701,12617964804669589348377),(1703,1720453),(1705,11437553330685045284889),(1708,905312596281991316),(1714,123323420585954960468361245),(1715,13490167941),(1716,139654017433777),(1717,123709957996689),(1718,9408884439714182586569),(1719,17114521753),(1720,17614157431096058850378158117688090630),(1726,125908175888532),(1729,1761413),(1733,16779256033),(1735,175926021529617),(1741,122060220809351),(1744,1040453574143393927),(1745,1130507972356915350),(1746,4058770140507771895876),(1749,123708951306400),(1750,2097371),(1754,124828380101258145113555031),(1755,17181581517),(1759,17114800312),(1761,1148519072331612326),(1764,15237433991081979469849),(1765,828762947891437631),(1774,6789090952341408063624),(1781,32039965719552235623956508),(1783,15906668685),(1785,16712007905),(1787,126454307012661),(1788,7220787912409933663549492291813412),(1791,12101519029247043510277),(1792,2576128491667288936085707345477676),(1794,2097173),(1796,193520556818509),(1803,4685936921015491215398),(1806,14093884489946423287870),(1807,1720444883556851799),(1808,12101501009351378804804),(1810,11363649242107862130708),(1814,119687567288493311217205314),(1820,1819630178432114717),(1821,10920927384338698674184),(1823,262474119257666047147497807878),(1828,1035943373284622389),(1830,12101528030949210136644),(1834,792313664997628419433094897693),(1841,224857241853998),(1848,33249260523574189116170278),(1849,572013784035156041),(1853,1035886744006369328),(1855,32946955232168386186657838),(1861,210015244632123),(1864,15089828501747556081668),(1867,1117016417612931269),(1870,1819524075560099884),(1873,15369216133),(1876,1860056472005361702),(1877,32039854985043497655377966),(1879,16644841598),(1881,1333088032106160145),(1888,7305658333200229924999),(1890,123324010841229073163264048),(1896,1819512527802261548),(1897,1126025261906894996),(1899,15089733919008555704326),(1903,222108462784558),(1905,1603338098971279396),(1906,77078245408419437031456921),(1907,1002816059063739968965534875654),(1908,88520954478620),(1909,88520953921552),(1911,6494042131851214160008),(1915,105015642783906),(1916,13134568224772870938629),(1917,1125995025337131156),(1922,1008906931979452512),(1923,15237582618667453587518),(1925,1657394489108856879),(1929,136354543165644),(1930,1013411083510292628),(1932,136351724003460),(1935,1819630178432172085),(1941,136349710737540),(1943,1117016417277452433),(1944,1261055728110739476),(1945,4685959440113609343012),(1946,130307430121549),(1947,572004986734059528),(1950,2150175607069896720337864199553028),(1951,3023169),(1953,136904231075936),(1955,262474421489161483201370275844),(1957,463924093772226582),(1958,1612345298024587311),(1961,32038969397186930246066182),(1962,328796859336409105),(1964,140204511453359),(1966,1044949476249731207),(1967,1040435979809603719),(1968,981896882443313287),(1974,13208440770560342548553),(1975,77078245408419437501218966),(1976,465557791212017642115339499372938180894742),(1977,2576128481994812368921111155761158),(1980,1955580071587468197908),(1984,1040432131183337622),(1993,21475344401),(1995,180877045629008),(1997,53332622688273),(2000,202317388062737),(2004,60479649857553),(2005,4685936913317500166152),(2006,495455339148984400),(2007,628943061603883831368224251945),(2008,1932095923027591238),(2013,9187527987482803634230),(2014,140754602811582),(2020,828762947488784520),(2024,9371990951566763212966),(2027,2150098842092411620113823582699524),(2036,32038969428721473016610820),(2038,454893802491338793),(2040,1148540514217820232),(2045,75264081699521383719772214),(2055,125909249663140),(2057,69826169782320),(2066,9150274191577006022788),(2075,14906410433264178561068),(2079,16644276277),(2087,9187523493784418500680),(2091,1022421581367271574),(2096,1396198906136027189),(2097,1116971875176751113),(2098,109961632350261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739506 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99e5bf89ad161d 0xdec49390610869 0x89c01980d8857b 0x66412d817d011a) (w 0xb6413981c1116a 0xfa019c009014e 0x614027889d1dd2 0x840068148807f)) (q (w 0x7fc1148106801b 0x102053d057066a 0xd8c145405780ae 0x15440488d1681b3) (w 0x353c31f8105044e 0xbb425e81631322 0x36402b41078012 0x12f420a4057806a))) (q (q (w 0xdec38b8f1e81b3 0x240457788a7057a 0x142c486873301b2 0x23c40c289050342) (w 0x15c81f8057006a 0x15e16b8eee806b 0x11e75480470719 0x13246a7878501cd)) (q (w 0x36600484bd1322 0x19242ee829f008d 0x10ac075876d0eea 0x17b42a589671f5a) (w 0x39e4ca8226808f 0x5264318bb302bd 0x5f6291852707c5 0x58a0cccd9b1729)))) (q (q (q (w 0x158459741638012 0xac2c385830bb2 0xefc66184230792 0x25ac24b8acc8057) (w 0xd7a0ffc8d70fce 0x5845b4812100e2 0x1c8424a87f306d6 0x48651887790d9a)) (q (w 0xdec62c8125059d 0xc6c1b5832084b7 0x25ac4c285e50806 0x1c3424a82e50fce) (w 0x1dc450d87790d9a 0x48407a80fb1462 0xa2e48288c511ae 0x2065e982110101))) (q (q (w 0xc640408c450515 0x3ec12d890d01e2 0x28c43bc87210e1a 0x231447888d70242) (w 0x98a040c035120a 0x20411f890d0d1e 0x206404836d104e 0x14e41c882d71389)) (q (w 0x7045e98033001e 0x1a3c34e80db0012 0x23144828663168a 0x235c51887790e42) (w 0x9f2007c03511e2 0x14ec0e083990802 0x243406dc009071e 0x47c01e8071001e))))) (q (q (q (q (w 0x209c0ff87f302c2 0x28c43bc86cd06da 0xd447888d7092a 0x57c0228aa8801f) (w 0x36c533404580ca 0x2314269814f0262 0x1a745a2890d114e 0x3c07d80f5008a)) (q (w 0x1b341b68827114e 0x235c51887790e42 0xd448288c511e2 0x202404088a715fe) (w 0x1163d988d6801f 0x2ed448089531839 0xb9471286f913d2 0x229a040c00111f6))) (q (q (w 0x6ac486808101b2 0x209c07c8045047e 0x3c4788809006a 0x2434078808081b3) (w 0x8fc0d584cb114e 0x28c2040c4bd0736 0x235c022807b04d6 0x20406c404585a2)) (q (w 0x2024478800f008a 0x24140400f806a 0x2060048386808b 0x1efa06cc0091389) (w 0x2477b40db8012 0x4860048b5a81f3 0x22d2098c0090d6d 0x2423b41ff8012)))) (q (q (q (w 0x96e004890a8423 0xca2131c0091ab1 0x244ac426b8012 0xa06004838884fb) (w 0x203a03fc00900fd 0x243f6428b8012 0x72e00481ca853f 0x11b2026c0090099)) (q (w 0x2415742bd8012 0x26004844a855f 0x12f44c8817d0331 0x284a0ccd03f001e) (w 0x3c6c18c81152a 0x3c0088199207e 0x245c4268a6a801f 0x4140484199897a))) (q (q (w 0xb66219879a859f 0x17b4219879b01ad 0x17b416c861885eb 0x138414488c685b3) (w 0xbee41985c88513 0x15e02b81930089 0x29a007c277001d 0x85c57a419381f2)) (q (w 0x18ea0cbc1970586 0x34d454f427785fa 0x47c50d8b1f0792 0x125451887f30ee2) (w 0x5340cc4305897a 0xd4182431b87a2 0x1542644305994a 0x26441e882af022e)))))) (q (q (q (q (q (w 0x202c51b84bd001e 0x33540074055860a 0x1a1c05f405580aa 0xa3a08bc4a1017f) (w 0x662147c495097a 0x53c0cc4305823e 0x84401804f0fea 0xc8408b880a8643)) (q (w 0xdcc2c643218042 0x1e6c0a789e9086a 0x202c1a285ed0196 0x2004320896d0ac6) (w 0x844018321067e 0x1560078055051e 0x1132147c31b20c9 0xf44468831b829a))) (q (q (w 0xdec1b6881b051e 0xa3e007802111a6 0x8422683730765 0x81c4688321829e) (w 0xc9e01088d30646 0x3c193828f1131 0x335402a88d900aa 0x6a4264428f801e)) (q (w 0x26441e882af01e2 0x234c25e836d1036 0x154007828f0042 0x25b405f833e8353) (w 0x6a446c80bf8942 0xa3c02a800f0042 0x1c341828c5880ab 0x17b424183c9068e)))) (q (q (q (w 0x227447588f306f6 0x81c17e83231be6 0x11320d4c4bd0042 0x12f41bd848313ae) (w 0xc8c190428f8bda 0x23ac479828f113a 0x840d482e911d2 0x6a602a800f19aa)) (q (w 0x11ac0a082b10991 0x13c44e814f142e 0x12f401088eb11e6 0x5f413e41418ad2) (w 0x12f40a084cb1b06 0x5060d4800f00aa 0x1ec47481ed0819 0x53c5778344829f))) (q (q (w 0x1540a0833f0c82 0x50600780210352 0x1ffc0a7c17d02c5 0x5043ff82e902c7) (w 0x7f20a0c00f00aa 0x234c46c88cf009e 0x6a402a81410042 0x8405f4055801e)) (q (w 0x15600781a900aa 0xe3205fc0211bed 0x144458f83c91312 0x215a0a0c13d142e) (w 0x32aa0bec055097a 0x502025c2cb0096 0x13f405f817d092a 0x3c02a8035097a))))) (q (q (q (q (w 0x3bac09e8172806b 0x17b41bd836d0872 0x12c147889c817f 0x8447581370122) (w 0xd447983cb11d2 0x1546b7800f00aa 0xd602a800f020e 0xf0c17a81c50fb9)) (q (w 0x233c05f88990286 0x24417688d9174a 0x35bc01088d3026e 0xd602a800f006a) (w 0x12e25e80211c91 0x12f4025804f10ad 0x2c7c1d38a168097 0x1e6c09e89e9129a))) (q (q (w 0x8445488a10196 0x2b140cc833e817f 0x8402580bf0286 0x23cc01f87608097) (w 0xfe010804b11d6 0xfa025c469072d 0x3c02a803506c6 0x1da201fc0551ade)) (q (w 0x2b040e28d0f169a 0x2fc1b188ce817f 0x22640a1834305b2 0x234c09b88d9009e) (w 0x96205fc2d10042 0x2fc4a5862d0d0e 0x3c02a8035007e 0x27441e88040806b)))) (q (q (q (w 0x3e0078035097a 0x15d201fc30312d9 0x1df43d08e7f1d8a 0x1c7428d85151cc6) (w 0x3fb411c83670e32 0x23fc47a839703da 0xc6400182d1009e 0x24943dd404186f6)) (q (w 0x29bc10d85dd1562 0x202c48188fd1f5e 0x97a020c04105ca 0x177455886e106ce) (w 0x13c7d7821b11fa 0x16a40d580dc80ab 0x3e01a800f07ba 0x11242208f97148d))) (q (q (w 0x11242228da4806b 0x369205fcdeb108e 0x1422065c4450882 0x13cc28f81078de6) (w 0x39cc1e7846f006a 0x239448288c511ae 0x112406541378bda 0x13cc28c81068197)) (q (w 0x2fe1b680be820f 0xb9c5bb87a30445 0xf5439087450f12 0x62c3e487c10f86) (w 0x2fc32384f51c3e 0x32c09f810703b2 0x3ec2065c5ed0ac6 0x41e0c5838d0c3e))))))) (q (q (q (q (q (q (w 0x9320a0c3d30a3e 0x1bac3be8baf030e 0x39c43e487c1043a 0xb440f686471c3e) (w 0x158c0a080cb017e 0x4dc1fd800111f6 0x231407e89010bda 0x202400788e5120a)) (q (w 0x152448d4137921a 0x81401c41438926 0x52c78c8b95078a 0x4c201cca83011a) (w 0x1e6a01cc039047a 0x3a7418e8f0b1e0e 0xdac1b38edf0f22 0x147c48288c50e86))) (q (q (w 0x3f448088d708de 0x236486800f11ca 0x29cc3cd84471c99 0x5f6248878d13d2) (w 0xb4432180250f3d 0x62c01c903e8317 0x231447d808d0922 0x16c45385110bda)) (q (w 0x235c40987e708de 0x202448680fd1202 0x95201cc00f11ca 0xf3c01c89a713f6) (w 0x202448288c511ae 0x239407e89010bda 0x23c201cc90d001e 0x236288851915f6)))) (q (q (q (w 0x70c2ab81b9004d 0x62e288851911e2 0x1d0c1b68827123a 0x23ec0a08905118a) (w 0x3c472890d0002 0x12a47898d6a8353 0x7b47b941c38fce 0xb545738b37133a)) (q (w 0x70c2f6813f0ac6 0x50c478826f0076 0xdb4413818b03b2 0x6a421e85db06ce) (w 0x447d8809120a 0x3f4480890d0bda 0x4dc01c800f11ca 0x17641d583fc8073))) (q (q (w 0x1d1417f8d431dc6 0x1df400088fb0ac6 0x387c23787c111ae 0xe4323851d096e) (w 0x239448680fd1202 0x8543814039801e 0x4de16181290702 0x62e00780fd11c9)) (q (w 0x248c5a78c0302b5 0x1d0439b85eb0d9a 0x4a46f58a47006a 0x7fc2f580bc8353) (w 0x1fcc3b680f1160e 0xcc14081a91462 0x2974413896b0426 0xf3c1b68a0b0a26))))) (q (q (q (q (w 0x235c24a8aa51076 0x150401c8905118a 0x4a44808f4b05ca 0x3c4728809114e) (w 0x3d403e40bd8316 0x56c0ae815f1f42 0x1df436686a90f3a 0x11242228c330f06)) (q (w 0xaaa0d4ca7105ca 0x37ac27b84f50e96 0x158c3cc82e50352 0x5da0d4c12906da) (w 0x5de49487f306f2 0x341c3bc807d1909 0x10b45dc85db0a9a 0x5dc07d80f51dae))) (q (q (w 0x29c40bbc1a91a8e 0x2f41fd800111f6 0x3d2c48288c50f32 0x229c094818b1202) (w 0x2f600788e51012 0x2402070c56501c1 0x3f600788e501fa 0x1aac6f585eb0069)) (q (w 0xd628885130a2e 0x29643b684450569 0x23141b680350a96 0x23941e78495120a) (w 0xe8a01ac64d001e 0xdb431188270066 0x1db44b589230616 0x231401a8a31153a)))) (q (q (q (w 0x2afc24a83190a82 0x235c00788e5079e 0x1c7c3d18ede806b 0x56c36186cb13d2) (w 0xef43ac860e8317 0xec4ad82270f1a 0x3ec07a8ed71e8e 0x10b43a1818b01e2)) (q (w 0x3c4728905118a 0x246a0c5c00111f6 0x2fc0c584931a26 0x144428986ab0bd6) (w 0x23ec2b18905118a 0x42ea864d145e 0x23947a58589006a 0xc040ad40bf801e))) (q (q (w 0x1d6c3a986cd0e8a 0x37ac27b84f50556 0x62e1b68f4b0ac6 0x3d1c36686a902b9) (w 0x189c25b84b90ef2 0x62c19689630a8e 0x2c847d0807c82bb 0x1e84558815f0036)) (q (w 0xf5436686eb1246 0x1de43b687730b16 0x124c7048fad1412 0x231405f815d0bb6) (w 0xfec00788e5120a 0x1f601a800111f6 0x1e6c56b891b1e79 0x1e1c4f486cd0efa)))))) (q (q (q (q (q (w 0x1aac3ed85eb0f1e 0x47c2b1851109ae 0x2fe1c78123024e 0x26e20aec36d1bd5) (w 0x3f5a066c0cd091a 0x1d144f487a315ae 0x1c84366836b0efa 0x158c3bc876f0eda)) (q (w 0x65404781b08317 0xa6c0548b95044e 0x70422f8f6f0fa2 0x152c53f84870fce) (w 0x13d428288270316 0x23140ae84f109ee 0x193400088fb120a 0x3340918127023e))) (q (q (w 0x23e00788e50b12 0x27a43d18ad71fd1 0x1db439086cd0efa 0x23c2a387790ede) (w 0x23ec2b18905118a 0x239409181270002 0x69c7d6408f801e 0x10f42ed849319fe)) (q (w 0x1f41c780bf011e 0x2414462864d145e 0x175447d800f11ca 0x3f42c480350002) (w 0x601c8809017a 0x4478899f0071 0xd650f87e28003 0x1bc474e85f70589)))) (q (q (q (w 0x17c0348a810d3a 0x382461088328073 0x1d6c3bc878303ce 0x17e07a81ed0366) (w 0x1a6172821b0b21 0x1f66a4862b0575 0x2ca047c09102d5 0x80a059c5e10bc6)) (q (w 0x209a05ec64b147e 0x4347836d0cce 0x41408840bf8a82 0x6fc541808e81fb) (w 0x23e08683370276 0xfda045c08b2049 0x1c20780c50c06 0x2cc3e882df0242))) (q (q (w 0x3b4c39780bd052e 0x6fc2a0865f033a 0x2fc32685110372 0xdb4413800f021a) (w 0x3bec14040bd8002 0x2fc326810d017a 0x41b68827037e 0x4340518056817b)) (q (w 0x25c0df81530066 0x1a7400c80b28147 0x197c768819d1da6 0x23143f38f9b06d6) (w 0x5a441a81bf120a 0x2fc32688e511ae 0xdb4413800f021a 0x2a402b40b38002))))) (q (q (q (q (w 0x25c051803319fe 0x2fc2a0810d0166 0xdb441388a7037e 0x1db449180bd0002) (w 0x2f446b84950a96 0xdb4047882680af 0x2c9202bc0570002 0x17647558aa7088a)) (q (w 0x23146c7865f06f2 0x19341688495120a 0x9ec28b8513017e 0x3c47288d700ae) (w 0x10942e288fa811f 0x1c7450d8a450f42 0x15c03c808f0e36 0x54c144407991ae))) (q (q (w 0x43432580790fce 0x90c000836d104e 0x3b4a03cc057114e 0x6fc09d8ee5053a) (w 0x9ec086864d0a22 0x235c05f800100f2 0x15e02b836d104e 0x1e61b6825b104d)) (q (w 0x9a202bc00100ae 0x12b2047c42114b6 0x157c41f8db71e5e 0x28e7958938812f) (w 0x1643508ea30122 0x23c481f88a7001e 0x2a646b800100ae 0x23c40008d670145)))) (q (q (q (w 0x40fc054809d00ae 0xb3c7e440a38002 0x28c19b81c71e2a 0x28e000805711e2) (w 0x209a054c3cf048d 0x23c4000836d053e 0x2ce051824300ae 0x1f9c7d580311201)) (q (w 0x235c4728a830116 0x402b80b3121a 0x4ec49c805d001e 0x23c4000836d104e) (w 0x2552018c0b300ae 0x22e05c8f5f03a6 0x3f406384ff1e5d 0x6ec2ab82a30116))) (q (q (w 0x1f409d81c7036e 0x14bc1c780510376 0x28c00781c70276 0x15c47880010062) (w 0x14b404b40518166 0xc402881cd0d12 0x1e402b88f10002 0x39cc40d40018002)) (q (w 0x1f72018c8231052 0x1f943f487e11ce6 0xdb401840518fbe 0x1e602d889c80af) (w 0x32c2cf407d91d6 0x15a045c0cd1b6a 0x400780170042 0x335400040578ec2)))))))) (q (q (q (q (q (q (q (w 0x3bac0b9405780ae 0x56c0bc86c2812f 0x36fc1a283028147 0x18ea059c6870c76) (w 0x25345be40bd8606 0x2cc41440bf93d2 0x8441188150ad6 0x60c34e40c582aa)) (q (w 0x28c49a8127123a 0xac10540c78a32 0x20842db83bb1afa 0x121c06380f100be) (w 0xfec28c85ed0856 0x11841688825102e 0xae0108823018a 0x1bc4ab8bad15ed))) (q (q (w 0xb441ae836b06ce 0x20bc70281ed0ac6 0x1a1c1b0882103da 0x205c230802b1052) (w 0x3140108823104a 0x3ea408f80968057 0x20a428c85ed0a9e 0x207401f809d05da)) (q (w 0x8441187eb001e 0x21c02a405f8002 0x208c005882100be 0x2e00087eb0042) (w 0x39c44ce82131b95 0x20a416885190bda 0x844118dbf08c2 0x205407788210686)))) (q (q (q (w 0x401587eb0016 0xdb4007881d00ae 0x1ac3fe400b8ec2 0xbf44b688288057) (w 0x208c40e805900b6 0x2e9419188150042 0x15c05e881a80af 0x2e9434689a30fd6)) (q (w 0x37cc2bb833e80af 0x3cca02fc0210d1a 0x19840f688290bb2 0x17c1b08821133e) (w 0x3c346805705a2 0x2c00080211046 0x42c06e400b86da 0xeac14d80578542))) (q (q (w 0x2c84576869c80bf 0x1c843668923168a 0x2dc2a587790eda 0x240a043c4950a32) (w 0x22ec043809799aa 0x240a043c02111fe 0x22844b681290a9e 0x21c469830308c2)) (q (w 0x24459640c58042 0x3be17686a10123 0x23ac06288030322 0x64a062c1850042) (w 0x6f425b80e9023e 0x1db411e85471c12 0x6147d48db50fba 0x15ac44c85190bda))))) (q (q (q (q (w 0x3f673988d51156 0x3f2045c5190115 0xc8c04588d105fa 0x39cc44c88ab11aa) (w 0x2bc03c408b8ad6 0x1e6062808b119e 0x2e41b9821108a5 0x3c45ca89290176)) (q (w 0xcc0e0825d10d2 0x2ee16b80d88117 0x2ec130808b005d 0x15a41b582928117) (w 0x3c40c789291ef2 0xb9416b81ff008a 0xba05dc1c10252 0x22c05d82610c72))) (q (q (w 0x1dc0dc80510066 0x24240cf805d00e2 0x335450582130a22 0x840948a5d154a) (w 0x5c06283cf00f2 0x1254000800b001e 0xbc66a88a8805f 0x400b800b00f2)) (q (w 0x2c03c8b3d001e 0xbe0078001002e 0x56c5188c3f186d 0xc2c361876d0ef6) (w 0xf3c505806500e2 0x271a038c563092a 0x10243a787370db2 0x4c2045c0771222)))) (q (q (q (w 0x49c04580510066 0x144c28b8071023e 0x842b1891f0a22 0x5c1e783190016) (w 0xce24a800f0002 0x8a41178b9503fd 0x17403b825100a2 0x29c39082f280e3)) (q (w 0x47c09387410d3a 0x282c20480fb01ea 0x23f417e80710f7a 0x2324484819f0066) (w 0xbc19180790042 0x3c00b80c5079e 0x335424a80010016 0x5c03c8b3d0002))) (q (q (w 0x3d0c000800b001e 0x400b800b00f2 0xfb4074402f801e 0x3b9a019c1850146) (w 0xd9c48e86cd0072 0xe653f877906d6 0x27f474e86470e85 0x32c0a1813f04da)) (q (w 0x15c1dd889f0282 0x48c01c87d70536 0x15ac28c88a30066 0xce01d80030bda) (w 0x3d2c57e817711f9 0x24240cf88a90252 0x1184001830307f6 0xc0c4b684610066)))))) (q (q (q (q (q (w 0x37a019c26f0076 0xf243f084211396 0x1d6438b8d4b140e 0x74438589270372) (w 0x7640948d530a22 0xcc479889d0bda 0x5c4b6826f0112 0x42308303001e)) (q (w 0x3c00b80c5005e 0x3ba017c0010016 0x61466a880b04a6 0x43404840339ce6) (w 0x2c3fd86a105da 0x1a5201cc02f0002 0x1b6472684b9003e 0x248c07f8a1b121e))) (q (q (w 0x152c01e876d0ee2 0x7e24a83cf1472 0xdec45f8a3d1c39 0x200201ec5ed05ca) (w 0x3b041dd83c9166a 0x1f2c109829b00ae 0x1c343c48f93143a 0x47c3e487c30e42)) (q (w 0x17b41bd803d1c3a 0xd4c172834d1016 0xc0c230826f0112 0x3140198039007e) (w 0x54000800b002e 0x1b92017c00f005e 0x146448e869d01f6 0x7b44178cd51206)))) (q (q (q (w 0x9bc09a803b11ea 0x23fc04388d31ace 0x2afa019c0211176 0xdac17d4039879e) (w 0xddc0c08b7f1842 0x1e6c07a849306fa 0x10ac4ce86c30ef6 0x17b428c81790146)) (q (w 0x10201ec03905a2 0xfe01083190166 0xeac442843d00ad 0x1fa41c982ad0e56) (w 0x20bc317807500de 0x232448488fd03da 0x335401d803905a2 0x2cf46b3826f026a))) (q (q (w 0xf60198039007a 0x2b45dc87c91c3d 0x49c06381571dae 0xb4428c85ed0856) (w 0xe7c3ac838c8083 0x14648098041073a 0x3b14156404185a2 0x2b407d8ed70f4e)) (q (w 0x15e0f682d118ba 0xab43be879d1d89 0x15c03781871d22 0xe416885130a2e) (w 0x7b42b181270246 0xab43658b1a80e3 0x15c07d86e9084e 0x7b41688c5d049a))))) (q (q (q (q (w 0x1fa402f82ac80af 0x33402b807500de 0x232448488fd00e2 0x10409381230072) (w 0x359c137813519aa 0xe401e8041167a 0x3c00b800b0066 0x4d2019c02f0002)) (q (w 0x1c8c1da40399ace 0x1cdc3a384671c76 0x147424886c30dc2 0x11bc59d8d3b160e) (w 0x3d0c03d83cf0bda 0x8447588ed1166 0x39fc01a8e1e807b 0x5047388ae7042e))) (q (q (w 0x23a42f681ed06ce 0x233c66a803911e6 0x5c45982d1007a 0x4007802111d6) (w 0x1e6c71d8102806b 0x6ec1b98f070dc2 0x4c414182b90172 0x83c288851d0382)) (q (w 0xb44331846f1676 0x1ec1fd88eb1166 0xf8201ec0211e86 0x31542ec85db1c02) (w 0x39c41598ae7042e 0x17b40f68367027e 0x335401c88f311d2 0x48c44e803d119e)))) (q (q (q (w 0x23b401a811f0252 0x8401988eb1166 0x400780170016 0x2282019c02f05a2) (w 0xd6010854f1662 0x144450837b1f35 0x47c0df807f025e 0x240c28c825b006a)) (q (w 0x13f443486a10d0e 0x401088030322 0x2c0078015030a 0x13f442083f4806b) (w 0x202c12981d51152 0x186a01ec1850002 0x255c4d785d90f36 0x1a401e864d0d0e))) (q (q (w 0xfec1e78e73092a 0x2cc2020c2d10002 0x1463fd8899021a 0x2fc3ce832503ed) (w 0x174419877b0efa 0xf84391824d110a 0x85c2ec85db0de2 0x4fc7388ae70426)) (q (w 0x20040a581ed06ce 0x17b4331825b0fea 0xe42ea826f2026 0xb44007801500a2) (w 0x4010800b009e 0x1461fa84fc809f 0xd400a8519009d 0x3c0008017005e))))))) (q (q (q (q (q (q (w 0x434530404f8066 0x17e3fd88d900af 0x8402a8057007d 0x14445440398072) (w 0x33540c2880b04a6 0x13c02f8d670072 0xcc01a800b002a 0x3c0008017005e)) (q (w 0x1cc2f88fe88073 0x4b4054812b12de 0xf3c07682d10436 0x335401e403f892a) (w 0x39cc73d8041007e 0x8401a803907f6 0xb4400080170016 0x3c0198015005e))) (q (q (w 0xbe5e78546801f 0x1a3405e8277013d 0x23f464987e88067 0x19142ec8cd504ce) (w 0x15542888d8b0cc2 0xcfc6d681cf004e 0x4041688df30cf2 0x3c434680210a82)) (q (w 0x2c00780330a4a 0x2d0c19f40358002 0xcc0868df30cf2 0xd434680210a4a) (w 0x60058001001e 0x89a005c01f1549 0x89a007c0950112 0x2a00fc2f70296)))) (q (q (q (w 0x1fd2005caa50252 0x3d741fc4035849e 0xc10440398832 0x12243a1403d8632) (w 0xfe24786bd1942 0x1066b685fd054d 0x2c32027c4a501bd 0x7040ff804f05ae)) (q (w 0x472028c09b155e 0x2abc06e40558a72 0xd240c640418082 0x431440578002) (w 0x40b2865e80bf 0xdbc1b481e080d3 0x17f40b64071954e 0xa0402283af0caa))) (q (q (w 0xd6c3e68d1d0bc2 0x19342a0827b0a22 0x1ce48080010aca 0x1344265894500d1) (w 0xc52034c0010ed6 0x4642d580778c6a 0x30c10340798002 0x104420f407f8002)) (q (w 0xeec0ac83e50b6e 0x3400440878002 0x22e177833d006e 0x664600811b13bd) (w 0x1fe03f80918002 0x2561bd85ed10a1 0x28e0438021022d 0x200c04a844f0fe9))))) (q (q (q (q (w 0x58c00082d10042 0x21c3fd80a31016 0x25603f80691012 0x226408f837b08b5) (w 0x234c168844f0332 0x28c043802111b2 0x29e25e82dd0002 0xb44666808b1139)) (q (w 0x233c47988eb00f6 0x21c05180a7029e 0x1fc04a80910042 0x7ac453407f8002) (w 0x22e000856b010f 0xc2445382251991 0x146404589010026 0x22e000804911ae))) (q (q (w 0x235c480805b010d 0x132a02dc0010092 0x5ec070800102ca 0x42b283090696) (w 0x231c05c80ce810f 0x4640848adf08b2 0x103c0bd808701e2 0x7242b283090d02)) (q (w 0x229c1bd8f550fce 0x402488d70026 0x16c00988a70252 0x1a4404808b11e2) (w 0x16e000807f11ca 0x1de00080770995 0x1fcc365850704fd 0x7a043c1291e62)))) (q (q (q (w 0x46c04388a70672 0x144c03b80f10212 0x2314482800b0a2e 0x12540bd8079104e) (w 0x2e000804911ae 0x3c41ad86a30089 0x1ec40f1808719fe 0x403c45386810252)) (q (w 0x24042b280130612 0x1e441384950016 0x12446b88c5120a 0x1fc47280691012) (w 0x402d890d02f6 0x7e4cf88f08017 0x2e02d890d0016 0x1b341608f5302c1))) (q (q (w 0xaa447c87790e42 0x23144828519016e 0x2d1c2cb405b80f6 0x146402d8167016e) (w 0x1254168807b118a 0x594268405b8002 0x408c84cb0cbe 0x3dc0218b6680ef)) (q (w 0x29e45548a0b0a26 0x12541e78cf703e6 0x209c039807b05b6 0x16c486864d00ee) (w 0x12446b88c5120a 0x1fc47280691012 0x40a021c0010016 0x14743cf8615051a)))))) (q (q (q (q (q (w 0x240423780250bda 0xb4446285690026 0x4e000807b1e6e 0x209c10c8f5315bd) (w 0xdec09b86770e06 0x4c45382650252 0x1fc47288c5120a 0x1a4404804911ae)) (q (w 0x3abc000800b05a2 0x942005c04311e2 0x2974505821300ba 0x202c73981de8027) (w 0xbf45d289d9002a 0x401088030186 0x25f439e8034804b 0x200c28c8e73080a))) (q (q (w 0x942b480010042 0x19e400a8069002e 0x1a4389807f0016 0x420b40258016) (w 0x10e00081ea806b 0x234c467856b1131 0x6c14340498042 0x152c3bc876d0d9a)) (q (w 0x39cc4508129092a 0x10c024807d0a32 0x5c0128021006a 0x126005867900fe) (w 0x121c027859b0fad 0x3fec1dd828b0542 0x146439e80011132 0x91202dc0010ad6)))) (q (q (q (w 0x1db442d8bc10302 0x19dc6da80310d86 0x16dc19e88ab11aa 0x15a42b5805b1f76) (w 0x428c86630042 0x4a42eb87e48063 0x1cf415088a1009e 0x234c1dd85b70516)) (q (w 0x401085190062 0x1f841698a648063 0x227402781290436 0x16dc145873d0542) (w 0xc446788eb0776 0xc600086790042 0x16e24a807b1775 0xcf42a589130d31))) (q (q (w 0x39cc24a805b1142 0x403d80210a32 0x11fc1c2804c80b7 0xbbc19e84f91e0a) (w 0x16c4758b39113a 0x9401080490062 0x2c33c807f002e 0xd482740318002)) (q (w 0x12600080c305fa 0x1e545b58a650fd1 0x16dc14582a112da 0x255a026c0010776) (w 0xdcc5088ff10bc2 0x86c02688d908b6 0x22a2024c0490252 0x42db873d12da))))) (q (q (q (q (w 0x2904481404d967a 0x84026804911a6 0xbf424a80128093 0x4a459c817b0186) (w 0x22a2009c001079e 0x30c17e89d90086 0x1b3434c40438002 0x22a454d833d0e82)) (q (w 0x10c66a800100f6 0xc402483cf0026 0x2c03f8017004a 0x2c01886791e86) (w 0x2c0108031012e 0x232c01183d88017 0x1c9c54084b918a6 0x4e09483190006))) (q (q (w 0xd3a011c0011791 0xf3c4ba40258002 0x8ac0ba80448063 0x2140a282510b46) (w 0x43c11340438002 0x10e00081ef0086 0x1a1c3298fbd01b9 0xa604180288093)) (q (w 0xc4a026c001061d 0x4188405b8002 0x1ce000831480d3 0x46203bc001062d) (w 0x4084407d8002 0x20e000811a80ff 0x7d2045c0010619 0x417740918002)))) (q (q (q (w 0x25e0008306812b 0x156a051c00105e1 0x42b340a78002 0x2b6000857a8153) (w 0x2862059c0010b29 0x439f40b78002 0x2ee00085a08173 0x16c205ec001112d)) (q (w 0x417040bf8002 0x31e0008370818b 0x1312002c0010009 0x40ed40cb8002) (w 0x366000842e819f 0x268206fc0010c11 0x430840e18002 0x3b6000864e81d3))) (q (q (w 0x26da077c0010d2d 0x434c40f58002 0x3f600086c081f7 0x1b8a07fc0011179) (w 0x437741018002 0x41600083fe8207 0x2b62084c001094d 0x437e410b8002)) (q (w 0x43e00086fe821b 0x1ce2088c0010e69 0x40ee41178002 0x46e00086768233) (w 0xcf208ec0010ed5 0x41a441218002 0x39600080e4824f 0x30a097c0010395))))))))) (q (q (q (q (q (q (q (q (w 0x44b440c38002 0x4d600082368263 0xce209bc0010401 0x40fd413b8002) (w 0x24e0008092827f 0x113a0a0c0010591 0x40a841438002 0x60008036828b)) (q (w 0x34a01bc1271749 0x42446b414f8d86 0x1b345c741098ff6 0x3c045843082a3) (w 0x31606284cb044e 0x2022073c0e901cd 0x154073405f80be 0x1564c881ab00fe))) (q (q (w 0x123c07b81491385 0x89a01ec775007a 0x89a06cc10101b2 0x16a073c07f0106) (w 0x2ca02dc083026e 0x51402d822700fe 0x8bc06c407f8276 0x2540a080f9066a)) (q (w 0x25403f40d98276 0xb1c11080d280ff 0x10d402586050d86 0xfa025c37b0bda) (w 0x3a671c80d31226 0x249c3638be10079 0xf638b871b0e3e 0x3a43b8812504f1)))) (q (q (q (w 0x38e416682c7007e 0xf61bd803d14aa 0x235c01e80ed104d 0x229c482805f00aa) (w 0x239400186630d1e 0x32c404403f91e2 0xfc03f802311e2 0x1f9a01fc8e50016)) (q (w 0x19a02ac05d1bba 0x1da033c54b12ca 0x41411380e9826e 0x20c07440f78202) (w 0x352074c101044e 0x1c1e38a9508ae 0x125402340d58016 0x234401e8820828b))) (q (q (w 0xc40088f7113e 0x53407441498016 0x2264469837b089a 0x15c1eb81490042) (w 0x54e06180170236 0x11344c8814d0209 0x41602b80211006 0xdec4c8831b01cd)) (q (w 0x23fc01e8822829b 0x841bd8105029a 0x3a201ec0c30236 0x2282082c0c3035a) (w 0x54c01e8271028a 0x41428880030042 0xf5c0a4803f002e 0x5c03f811b00ae))))) (q (q (q (q (w 0x3f201ec03f0186 0x87c0a741458016 0x47c52f893b0442 0x41444e804b0a22) (w 0x23ac47688b300fe 0x23a401a88cf0042 0x15c0a2881f0ffe 0xfc00b803d0016)) (q (w 0x2540008008802f 0x2602b803e8003 0x200a000c00d0001 0x36005880104ae) (w 0x19a2000c0010fe9 0x32a201ec5ed0436 0xd945d082bd0826 0x23d411c8511027a))) (q (q (w 0x2e4093833f007a 0x12e0058021001a 0x12c05b80090001 0x5c065803f002e) (w 0x50c44e40018016 0x23a400b82d104ae 0xfc010800111d6 0x32c3fe40018016)) (q (w 0x446d801700d6 0x2c47d40018016 0x5e09888088013 0xfe3f384e101ed) (w 0x12e09d822f01d1 0x25402d8f1901b1 0x1ae45380578276 0x12c0a080f9065d)))) (q (q (q (w 0x10ec3a3404b812a 0x1bc2017ce09005e 0xba03fc37d06ee 0x2534363877513d6) (w 0x1c5c38d871f10a6 0x216c1b486f10582 0x1fc017c36f0a32 0x231428c82a906de)) (q (w 0x18d4034407f920a 0x48405940d98996 0x35c07287e68167 0x17b468887c50f42) (w 0x3caa06bc37b0a32 0x240418f8043026e 0x235c04e817101ae 0x198c3478809023a))) (q (q (w 0xc72021c001002e 0x39fc30d856d075a 0x1e844cb89eb0c3a 0x1db43b9877d129a) (w 0x152c03385f50ede 0x10c24a80c9036a 0x14643318009120a 0x41bd83190006)) (q (w 0x38c089883c8087 0xdec00085190252 0x2411c804280cf 0x10e000851900ce) (w 0x8c404406b80d6 0x3b403f88268193 0x198c347806b0192 0x10e0008043114e)))))) (q (q (q (q (q (w 0x2344093840507ad 0x2c010880111ea 0x8401a88d280d7 0x23d4739806a80ff) (w 0x1ae00580210a32 0x47401a80e50fb9 0x26c63840c98186 0x1f2c18180eb0137)) (q (w 0x2cd41e480c90ff6 0x34447d487c30f12 0x428c8e730bda 0x47c4fc40c986f6) (w 0x24c2a581710eda 0x47403f8025092a 0x14641bd80c91006 0x1ac06180210002))) (q (q (w 0x9603380430002 0x428c823900d5 0x9603380250086 0x23d42308e7311a1) (w 0x19e0058021113e 0x2c44f80231001 0x1fe08e80d880d7 0x4d41b98d411c2d)) (q (w 0x254059808301ce 0x146403f87f51006 0x1ae03580b70042 0x228c3eb809b008d) (w 0x2262023c30308c2 0x30c7d480470096 0x41c1e485ed1ce6 0x2282023c51900ce)))) (q (q (q (w 0x11c06180210096 0x11e0008043004a 0x267404183730269 0x2c44f82d10166) (w 0x7840f889ba80cf 0x39a03fc51906de 0x1fc40a80b3019e 0x124c1b9837d06ee)) (q (w 0xb44809842b133a 0xe7400580fd0a32 0x17b40668067020e 0x2b7421d40678a32) (w 0x4d41b9802f072e 0xb44059885b0106 0x228447f88bb1046 0x3f4010851900ce))) (q (q (w 0x94023800b00d6 0x3cc2012c0430002 0x1e64361821f1ea6 0x4a41e786a714ba) (w 0x2b7c0078436805f 0x87c7a983030202 0x1e6406188cf0426 0x4a41bd802f0c0a)) (q (w 0x23b4459801504ae 0x23ac47485ed09a6 0x23c407e881f0042 0x3e00580250002) (w 0xe5c10981d70e2d 0x4d478283730666 0xb4409080950106 0x23ac007889d015e))))) (q (q (q (q (w 0x9400088f10042 0x23c4007889d0166 0x3e0088001804a 0x2008c13302dd) (w 0x39c06d402595de 0x14ac6a7826a8087 0x4740084047897a 0x4840254011838e)) (q (w 0x71c08e82628097 0xac1b1800080cf 0x23d203fc80900d7 0xf6005889f007a) (w 0x1ac3fa800d0065 0x1ae000807f0042 0x1fc03581211749 0x11c000406b8002))) (q (q (w 0x197c2a88b5c808f 0x39c64a809f01aa 0x2c4c88d831902 0x281c3f38a55057e) (w 0x337203fc8a70002 0xa146fc8e7f1df2 0x24c474586210c8e 0x1df43d08be1079a)) (q (w 0x1c7449389e9129a 0x87c03f87170e32 0xc2f685630c0a 0x229c1bd890511f6) (w 0x34a03fc00b11ae 0x11c480408396d2 0x94035800f00fe 0x2c1748000801f)))) (q (q (q (w 0x1ab2007c0b5001e 0xf2012c00f0be6 0xcc00588fb0042 0xce005800111f6) (w 0x202200bc0c3002d 0x400b8ba50022 0x24ec04687e68023 0x56c56f86c305aa)) (q (w 0x158c4458f4d1ea6 0x241401980030bda 0x444413812906f6 0x16446b80430076) (w 0x400784d3114e 0x35a4062403d8016 0x10844e5847502da 0x198c18f83e7080e))) (q (q (w 0x2402023c089000e 0x10c023803d807a 0x30c453805911ae 0x44000800f09a6) (w 0x23c20340478016 0x198c18f823307ce 0x235c021803d0112 0x11c5d288a700b2)) (q (w 0x3c26980010022 0x19c08440118016 0x134c453880900b2 0xf60058001001e) (w 0x84093800d016d 0x44000803d174a 0xedc5bd80dc801b 0x36b404f803d991a))))))) (q (q (q (q (q (q (w 0x2c00082650d1a 0xbac0f48df8808f 0x9428e8c550c4a 0x24ec3be8a45117e) (w 0x1c6c10a8927129a 0x295435f87170e32 0x2414453837b0252 0xc0078047174a)) (q (w 0x4416880330002 0x1a9a006c00d02aa 0x8c00640119c7e 0x9602b800c8047) (w 0x9c06e83b70071 0x3c2698dad16f6 0x1b3460a40278002 0x190c0b687a70996))) (q (q (w 0x17b400084870946 0x155c74b8f5c8067 0x401283410086 0x418c01940398016) (w 0x24046d580390952 0x40118809004a 0x368c11a80448067 0x22c32f82990ca2)) (q (w 0x11c4a2865e808f 0x542023c043001a 0x2dfc03987a701e2 0x2542ec8115052a) (w 0x15e00582d1001a 0x11c1b98b870655 0x3d741db80b100ae 0x7242a980a10fce)))) (q (q (q (w 0x1c08882d10066 0x9c021814b0bda 0x8c404800d1202 0x2c00080250682) (w 0x1f9c0a887a6804f 0x17b424384a90c86 0x3c401188091202 0x3404a802700d2)) (q (w 0x1dfa019c0250002 0x110a023c3351786 0x7243f3804706e6 0x1a407880330072) (w 0x2541a0814b004e 0x940118809001a 0x9e00580010086 0x3acc0f28c1500e5))) (q (q (w 0x1d438d8a450d8e 0x26ac1b987e7072e 0x25402180271ebe 0xb440118809001a) (w 0x177481b4027804a 0x5f436f87430e42 0x3db41e7851d0f1e 0x24142f6856308de)) (q (w 0x235c59d88fb118a 0x3c013802505a2 0x3254418400f8016 0x18c438d865f0d8e) (w 0xdcc7e883970c56 0x52c11d8f5f1f02 0x3404a8663000e 0x46403940338016))))) (q (q (q (q (w 0x3401980e7012a 0x235c03d800f1202 0x9416880270676 0x3e00580231012) (w 0x2011c00b1da5 0x340078121174a 0x13441db816c8003 0x3e0a380a7001b)) (q (w 0x9609b810f0ae1 0x3caa013c05f0055 0x4c404e8171004a 0x3d641f84025828e) (w 0x4fc02280c10456 0x1dc09c80850146 0xce09880e901fe 0x17ac1d58b4f099d))) (q (q (w 0x27a450d89a71c9a 0x125438b871b1246 0x940194039879e 0x4c40a3890d017a) (w 0x162401384d31012 0xa4412040338002 0x454003802d04e6 0x43432f8097192a)) (q (w 0x152a003c00b0236 0x1b343bc8a310a42 0x12547a683cd01a6 0x10e0008e390e9a) (w 0x1c343668cd90105 0x38e442180430f1e 0x14143b340438db6 0xf34518854b1a62)))) (q (q (q (w 0x1c5c38f89e90eea 0x125400388270086 0x16fc47888d705c6 0x12f40d080bf0c6e) (w 0x158c00185890baa 0x193448280330012 0x448688e5114e 0xa0c79a40078016)) (q (w 0xaac7a680c7186e 0x27a41ac815b0036 0x1e6c38686cd1246 0x17646838fa10f4e) (w 0x1f4028865f0fce 0x19344828563104e 0x1e640948f4b121a 0xcc45380070012))) (q (q (w 0x11e000800b0006 0x39544218493010d 0x3cc08540519c72 0x1dd40ad801b1a62) (w 0x14438d871f0d8e 0x3d2c3cc804703c6 0x229c09489050006 0x243400f80070066)) (q (w 0x704077401b8002 0x3c401c401f8016 0xbc028808706e6 0x27543f3801f104e) (w 0x1ec455284950a26 0x1641e7879911e2 0x134c094801b11ae 0x241448688a7000e)))))) (q (q (q (q (q (w 0x2c00480030066 0x9440440078002 0x89c05e8a2e8037 0x4fc054401f81ce) (w 0x7c117832f0102 0x243409d809500b6 0x42c485d5000e 0x8b409740078016)) (q (w 0x9606f88e4803f 0x4472823f1219 0x2440fc8f92805f 0x27bc05285750fce) (w 0xb406e84ab0efa 0x6bc14182910032 0x45464a845508ba 0x39542ec8def0756))) (q (q (w 0x141c282865f099e 0x3684073864d11f6 0x684478853b097a 0x94413802f11ae) (w 0x24340018905114e 0x2c47280071202 0x19442140198002 0x18a016c7f302be)) (q (w 0x1de4366802d024a 0xc71c80191462 0x9441388a7120a 0x6844788495004e) (w 0xbc46b88e5121a 0x2ac3b340198002 0x123c518854b0a0a 0x1c6c38f8a1b0eea)))) (q (q (q (w 0x14ec6d080e70032 0x12f40d088f1092a 0x1c48089050006 0xbc46b8025104e) (w 0x66000890d11ca 0x3882012c0170235 0x11ec1d887711436 0x4b471c8e550d3a)) (q (w 0x9e28285070256 0x10b426b853f0725 0x286c3ba847b0a96 0x1414013871b0e3e) (w 0x4ac09684950a0e 0x2ea40368054804f 0x286c71c869d0762 0x15343bc87710e42))) (q (q (w 0x47c096812b004e 0x2c48288fb092a 0xec1718500805b 0x1b7449380f701fe) (w 0xbe72a87430e2e 0x141c2ed8d07007d 0x202408e801711f6 0x78c01740338016)) (q (w 0xcc003802d0f62 0x4740018905114e 0x9441380171012 0x5e00c801b11ae) (w 0xd6c02285e70081 0x66c0d2817f0346 0x1934011865f1bde 0x240418f890d00fa))))) (q (q (q (q (w 0x6e000800b000e 0x8e0948dc90491 0x1c3436689231ee1 0x9609487790eda) (w 0x1bda016cb111ae1 0xdd40128d6506de 0x21a011c02306f2 0x150c28b8e55005a)) (q (w 0x4a40f185070046 0x941bc8dc88047 0x92016c5470eda 0xbe2a68ab9058e) (w 0x395438b8b110021 0x4a40f1802f0926 0x1d22008c02d0a2e 0x441bc80251a62))) (q (q (w 0x78c011802d0a2e 0x241446b801b104e 0x6400b8129000e 0x322a00dc003114e) (w 0x134400f83ab12d6 0x403e83fb121a 0x229c09480071202 0x5c00c801b092a)) (q (w 0xbc1bc8024803f 0x7c41380231462 0x2414001801b092a 0x12c400c8017114e) (w 0x8c46e140178002 0x25409d890d1202 0x1e0008007002e 0x30c0cf80f500ed)))) (q (q (q (w 0x36fa00bc001000e 0x5c00380198186 0x4143d4871e802f 0x242400188e70086) (w 0x20a424a88fd0ac6 0x23cc01089030236 0x22a400380c3174a 0x6e0058001002e)) (q (w 0x7e09480230fe5 0x7c00d82e30099 0x236424a807701e2 0x46c4798829006a) (w 0xc00380c3174a 0x448488a9002e 0x1c00c8001033e 0x5c0258006802f))) (q (q (w 0x5e000890c800f 0x243200cc0610d39 0x3354404401b815a 0x32a017c0bb003f) (w 0xce00580071672 0xd601081270839 0x40cf81171015 0x1a2c19f863a8073)) (q (w 0xee003800b0042 0x202c07a812700ed 0x1c6a01fc001033e 0x34c47168bb900a6) (w 0x94016854d00a2 0x3f4414802303c6 0xde43cc8f4b1212 0x4a4010890308b6)))))))) (q (q (q (q (q (w 0x2c00080070196 0x23cc454890d007e 0xee201fc0010006 0xd446b404185f2) (w 0xd6003800b0ff6 0x7400c4043847e 0x38e462982a50496 0xb44390870d0dd6)) (q (w 0x24ca00cc0070436 0x7608e80990082 0x1f9c24d801917b1 0xd0412d8827003a) (w 0x193448282d11202 0x2f1200cc00b000e 0xdcc7c9871d0f42 0x14f43f386850936))) (q (q (w 0x3c00c85fd07be 0x5400382d10c9a 0x1a1c070400f8056 0x36fa007c01f001e) (w 0xc00788a7016e 0x3e01f80350086 0x34c430a8f3f1ca9 0x1a140128e7f0bd6)) (q (w 0x441b9837906ea 0x4a40f188fb05a2 0x241401685170a22 0x46003800b0196) (w 0x248c69880130e8d 0x1bc38b8025124e 0x3314659805106f2 0x145c008821b0f32)))) (q (q (q (w 0x209c01181e3005a 0x2414132864d0236 0x4a40aa800305a2 0x335400580070196) (w 0xe2008c00f007e 0x3e0078013805e 0x440580371219 0xfa007c00f133e)) (q (w 0x56000819f0036 0x32c467823f11b5 0x229a00cc0070016 0x4600a801119aa) (w 0x1741db8db70835 0xdcc65983c90092 0x23ac662821b15e6 0x227401086870252))) (q (q (w 0x64168801111e2 0x46003800f002a 0xef41db8f61044d 0xa402784210846) (w 0xd040818a2f097e 0x1c66a864d0baa 0xa5410640198016 0x1c03c8d670cbe)) (q (w 0x34265401b8016 0x10e45c08f9a801b 0x741ab8382803b 0x1d424d836f032e) (w 0xc642c480190fce 0x6c413890511e2 0x1c66a838f0c9a 0x14f413a40198002))))) (q (q (q (w 0x24047af80e7001a 0x335404a838f0032 0x6673f8070801b 0x3c00a800d0021) (w 0x3466a88d6801b 0x4757400d802a 0x1a346d6803c801f 0xec46b4011801e)) (q (w 0x34000801111b2 0x20246b788e4801b 0x56005867e8023 0xc43c68027190d) (w 0x6e003849515e2 0x3b4450d8dff0d39 0x4b42a68ab90ee2 0x125416880270256))) (w 0x1d800e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,1491011),(2,2435096330065307287556),(3,40),(4,2031716),(5,229),(6,72),(7,2031841),(8,140204376244248),(9,1499160),(10,17114046617),(11,2081016),(12,144296507045541278014044025325117627547677),(13,2150190464164125858748028355534877),(14,17614319707706768586150556312598192151),(16,2040039),(25,463924092832505881),(92,16712007833),(101,1026874047126118425),(104,136904500322504),(125,1261109063014621192),(141,1507485),(144,16711622839),(192,1261055727171215367),(241,436899197472710678),(306,1116994424628510761),(347,38085258954455229361668140),(415,1049465172316979241),(530,15680187379546696523784),(863,279253416688271382),(984,436896997912944662),(1206,17114800360),(1219,3578997139463481761797),(1304,193520556802121),(1366,1157562008733728868),(1484,495449290224156720),(1953,136904231075936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2739506 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x2e6435f8215056d 0x7e000800705a2 0x78c00f83790031 0xda41b7801d0f62) (w 0x1c00d849505a2 0x5400cc827120a 0x4440488a70012 0xc00688f1002e)) (q (w 0x405c880a8023 0x44010833f12da 0x1c005800d07f6 0x32c08d80188023) (w 0x99447888fb114e 0x2c00381550006 0x22a401989028007 0xcfc4b6800111e6))) (q (q (w 0xfec00880030042 0xe0058007001a 0x32c47840118026 0x12009c0070016) (w 0x48c4c38189118a 0x6040af81611462 0xb4421286c90ee6 0x23c4003800d00f6)) (q (w 0x3ea002c0130012 0x1c03d84250d92 0xcfc31e8aad1e86 0x4400280210242) (w 0x400683fb0006 0x3c000c0070016 0xfec00580d08007 0x18001001a)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h96 h106 h108 h110 h120 h122 h123 h126 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,Z923,(R (R Z1839 u44 44) u52 52),Z2851⟩,⟨⟨Z173,Z4037,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R Z3260 u123 123)⟩,⟨⟨Z486,(R Z4151 u60 60),Z486,Z486⟩,(R u30 Z1294 30),(R u101 Z2322 101),Z3570⟩,⟨(R u79 Z648 79),Z1571,(R Z2589 u122 122),Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R Z1869 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z193,Z4058,Z193,Z193⟩,(R u21 Z1133 21),Z2046,Z3328⟩,⟨Z515,(R (R Z1365 u28 28) u59 59),(R Z2408 u15 15),Z3619⟩,⟨(R u79 Z752 79),(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,Z988,(R u37 Z1907 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u79 Z343 79),Z4092,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1187 32),(R u121 (R u106 Z2100 106) 121),Z3427⟩,⟨Z547,Z1429,Z2435,Z3660⟩,⟨(R u79 Z805 79),(R u106 Z1755 106),(R Z2695 u120 120),Z3882⟩⟩,⟨⟨⟨Z147,Z4016,Z147,Z147⟩,Z1036,(R u37 Z1960 37),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1234 u96 96) u120 120),(R Z2196 u59 59),Z3508⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u85 Z1490 85),Z2488,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),Z1798,(R u126 Z2796 126),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3937 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,(R (R Z1843 u44 44) u52 52),(R Z2856 u120 120)⟩,⟨⟨Z177,Z4042,Z177,Z177⟩,(R u21 Z1080 21),Z2016,(R u126 Z3293 126)⟩,⟨⟨(R u106 Z495 106),Z4160,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1317,(R (R Z2350 u42 42) u62 62),Z3577⟩,⟨(R u30 Z690 30),(R u79 Z1595 79),Z2594,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,(R u21 Z1144 21),Z2055,Z3339⟩,⟨Z522,Z1372,Z2414,Z3639⟩,⟨(R u79 Z760 79),(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1913 37),(R u57 Z3118 57)⟩,⟨⟨(R Z377 u16 16),Z4101,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1193 32),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3436⟩,⟨Z554,Z1436,(R (R Z2459 u16 16) u64 64),Z3666⟩,⟨(R u79 Z812 79),Z1765,(R u37 (R u21 Z2710 21) 37),Z3886⟩⟩,⟨⟨⟨Z152,Z4021,Z152,Z152⟩,Z1040,(R u37 Z1971 37),Z3231⟩,⟨⟨(R u65 Z447 65),Z4133,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1245 57),(R (R Z2219 u108 108) u123 123),Z3514⟩,⟨Z605,(R u32 (R u30 Z1503 30) 32),Z2541,Z3755⟩,⟨Z896,Z1808,(R Z2802 u120 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,Z934,Z1848,(R u56 Z2875 56)⟩,⟨⟨Z181,(R Z4047 u60 60),Z181,Z181⟩,(R u85 Z1106 85),(R u56 Z2023 56),Z3317⟩,⟨(R u106 Z500 106),(R (R Z1337 u94 94) u122 122),Z2382,Z3608⟩,⟨Z708,(R u79 Z1599 79),(R (R Z2618 u52 52) u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨⟨(R Z295 u69 69),Z4084,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1159 85),(R Z2062 u120 120),Z3388⟩,⟨(R Z538 u15 15),(R Z1390 u123 123),Z2420,Z3647⟩,⟨(R u79 Z765 79),Z1728,Z2681,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,(R u101 Z1934 101),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z401,Z4106,Z401,Z401⟩,(R u56 (R u32 Z1200 32) 56),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3452⟩,⟨Z558,(R Z1443 u96 96),Z2471,Z3716⟩,⟨(R Z829 u96 96),Z1774,(R u101 (R u85 Z2736 85) 101),Z3899⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z459,(R Z4138 u60 60),Z459,Z459⟩,(R u121 Z1268 121),Z2276,Z3521⟩,⟨(R Z615 u108 108),(R (R u30 Z1525 30) u62 62),(R Z2564 u52 52),Z3760⟩,⟨Z901,Z1812,(R u56 Z2813 56),Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z944,(R Z1865 u108 108),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z185,Z4053,Z185,Z185⟩,(R Z1128 u94 94),(R u56 Z2030 56),Z3322⟩,⟨(R u106 Z504 106),Z1341,Z2388,Z3615⟩,⟨(R (R Z721 u94 94) u110 110),Z1659,Z2627,Z3825⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,Z981,(R u101 Z1898 101),Z3096⟩,⟨⟨(R u79 Z331 79),Z4088,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3403⟩,⟨(R u79 Z543 79),Z1422,(R u79 Z2426 79),Z3653⟩,⟨(R u79 Z774 79),Z1750,Z2688,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1030,(R u101 Z1941 101),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨⟨Z405,Z4113,Z405,Z405⟩,Z1220,(R (R Z2191 u44 44) u59 59),Z3500⟩,⟨(R (R Z586 u16 16) u28 28),(R u30 (R u21 Z1452 21) 30),(R (R Z2484 u108 108) u110 110),Z3722⟩,⟨(R u21 (R u1 Z847 1) 21),Z1788,Z2753,Z3904⟩⟩,⟨⟨⟨Z160,(R Z4031 u60 60),Z160,Z160⟩,(R u85 Z1065 85),(R u101 Z1995 101),Z3251⟩,⟨⟨Z471,Z4143,Z471,Z471⟩,(R u121 Z1280 121),Z2299,Z3563⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1558 32),Z2580,Z3764⟩,⟨Z908,Z1817,Z2826,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,Z924,(R Z1840 u44 44),Z2852⟩,⟨⟨Z174,Z4038,Z174,Z174⟩,Z1076,(R u101 Z2000 101),(R Z3262 u123 123)⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,(R u30 Z1305 30),(R Z2325 u110 110),Z3572⟩,⟨(R Z669 u69 69),(R Z1579 u15 15),(R Z2591 u122 122),Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R Z1870 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z284,Z4059,Z284,Z284⟩,(R u21 Z1140 21),Z2048,Z3331⟩,⟨Z516,(R (R Z1366 u28 28) u59 59),Z2409,Z3620⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u37 Z1909 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u79 Z344 79),Z4093,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u56 Z1189 56),(R u121 Z2102 121),Z3432⟩,⟨Z548,Z1430,Z2437,Z3661⟩,⟨(R u79 Z807 79),(R u106 Z1756 106),(R Z2696 u120 120),Z3883⟩⟩,⟨⟨⟨Z149,Z4017,Z149,Z149⟩,Z1037,(R u37 Z1961 37),Z3211⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2207,Z3509⟩,⟨Z594,(R u85 Z1493 85),(R u57 Z2490 57),Z3747⟩,⟨(R u85 (R u65 Z875 65) 85),Z1799,(R u126 Z2797 126),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,Z930,(R (R Z1844 u44 44) u52 52),(R u56 Z2862 56)⟩,⟨⟨Z178,Z4043,Z178,Z178⟩,(R u30 (R u21 Z1081 21) 30),(R u56 Z2017 56),Z3296⟩,⟨⟨Z496,Z4161,Z496,Z496⟩,Z1322,(R (R Z2352 u42 42) u62 62),Z3578⟩,⟨(R u30 Z691 30),(R u79 Z1596 79),Z2613,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R u37 Z1882 37),(R u121 Z2939 121)⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,(R u85 Z1156 85),(R Z2058 u120 120),Z3341⟩,⟨Z528,Z1373,(R u79 Z2415 79),Z3641⟩,⟨(R u79 Z762 79),Z1712,Z2675,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4001,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1914 37),(R u57 Z3124 57)⟩,⟨⟨(R Z378 u16 16),Z4102,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u56 Z1195 56),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3437⟩,⟨(R u79 Z555 79),Z1440,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩,⟨Z814,Z1770,(R u37 (R u21 Z2716 21) 37),Z3895⟩⟩,⟨⟨⟨Z153,Z4022,Z153,Z153⟩,Z1041,(R u37 Z1972 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),(R (R Z2220 u108 108) u123 123),Z3515⟩,⟨Z612,(R u32 (R u30 Z1511 30) 32),Z2560,Z3756⟩,⟨Z897,Z1809,Z2806,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,Z1854,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z182,Z4049,Z182,Z182⟩,(R u85 Z1108 85),(R u56 Z2025 56),Z3318⟩,⟨(R u106 Z501 106),(R Z1338 u122 122),Z2383,Z3610⟩,⟨(R Z718 u94 94),(R Z1601 u96 96),(R (R Z2619 u52 52) u59 59),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨⟨(R Z296 u69 69),Z4085,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R Z2063 u120 120),Z3395⟩,⟨(R u79 Z539 79),(R Z1391 u123 123),(R u79 Z2421 79),Z3649⟩,⟨(R u79 Z771 79),(R Z1734 u42 42),Z2682,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u101 Z1935 101),(R u121 Z3143 121)⟩,⟨⟨Z402,Z4107,Z402,Z402⟩,(R u56 Z1201 56),Z2170,Z3488⟩,⟨Z562,(R Z1445 u96 96),Z2481,Z3718⟩,⟨Z830,Z1782,(R u101 (R u85 Z2742 85) 101),Z3900⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,(R u85 Z1060 85),(R u101 Z1986 101),Z3239⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3522⟩,⟨(R Z616 u108 108),Z1553,(R (R Z2565 u52 52) u58 58),Z3761⟩,⟨Z903,Z1813,(R u56 Z2814 56),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R Z1866 u108 108),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z186,Z4055,Z186,Z186⟩,Z1129,(R u56 Z2031 56),Z3323⟩,⟨(R u106 Z505 106),Z1358,Z2390,Z3616⟩,⟨(R (R Z722 u94 94) u110 110),(R u37 (R u1 Z1666 1) 37),Z2630,Z3826⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z333,Z4089,Z333,Z333⟩,(R u85 Z1171 85),(R u57 Z2083 57),Z3412⟩,⟨(R u79 Z544 79),Z1423,(R u79 Z2427 79),Z3654⟩,⟨(R u79 Z775 79),(R u106 Z1752 106),Z2689,Z3875⟩⟩,⟨⟨⟨Z139,(R Z4011 u60 60),Z139,Z139⟩,Z1031,(R Z1957 u110 110),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2193 u44 44) u59 59),Z3501⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1484 85),(R Z2485 u110 110),Z3724⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,(R u56 Z2765 56),Z3905⟩⟩,⟨⟨⟨Z161,Z4033,Z161,Z161⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z3252⟩,⟨⟨Z473,(R Z4145 u60 60),Z473,Z473⟩,Z1282,(R u101 Z2316 101),Z3564⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1560 32),Z2583,Z3775⟩,⟨Z920,Z1818,Z2832,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3934,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R Z1841 u52 52),(R Z2854 u120 120)⟩,⟨⟨Z175,Z4040,Z175,Z175⟩,(R u21 Z1077 21),Z2009,(R Z3263 u123 123)⟩,⟨⟨(R u106 Z489 106),(R Z4156 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1312 u28 28) u58 58),Z2333,Z3574⟩,⟨Z671,(R u79 Z1591 79),(R Z2592 u122 122),Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u37 Z1874 37),(R u57 Z2927 57)⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,(R u21 Z1142 21),Z2050,Z3333⟩,⟨Z520,Z1368,(R u79 Z2412 79),Z3632⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1010 u28 28),(R u37 Z1910 37),Z3105⟩,⟨⟨(R u79 Z346 79),(R Z4097 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1190 32),(R u121 Z2106 121),Z3433⟩,⟨(R u79 Z550 79),Z1434,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R u79 Z808 79),(R u106 Z1758 106),(R Z2698 u120 120),Z3884⟩⟩,⟨⟨⟨Z150,Z4018,Z150,Z150⟩,Z1038,(R u37 Z1969 37),Z3225⟩,⟨⟨(R u65 Z440 65),(R Z4130 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1239 57),Z2211,Z3510⟩,⟨Z599,(R Z1496 u94 94),(R u121 Z2516 121),Z3749⟩,⟨Z883,Z1800,Z2798,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,Z1845,(R u56 Z2863 56)⟩,⟨⟨Z179,Z4044,Z179,Z179⟩,(R u30 (R u21 Z1085 21) 30),(R u56 Z2019 56),(R u126 Z3302 126)⟩,⟨⟨(R u106 Z498 106),(R Z4166 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1328,(R (R Z2354 u42 42) u62 62),Z3579⟩,⟨(R Z693 u16 16),Z1597,(R (R Z2615 u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨⟨Z291,Z4080,Z291,Z291⟩,(R u85 Z1157 85),(R Z2060 u120 120),Z3351⟩,⟨Z532,Z1375,(R u79 Z2417 79),Z3644⟩,⟨(R u79 Z763 79),Z1724,Z2676,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1915 37),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R Z379 u16 16),Z4104,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 (R u32 Z1197 32) 56),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3439⟩,⟨(R u79 Z556 79),(R Z1441 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670⟩,⟨Z816,Z1771,(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨Z154,Z4024,Z154,Z154⟩,(R u21 Z1044 21),(R u37 Z1974 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4135,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1251 57),(R (R Z2221 u108 108) u123 123),Z3517⟩,⟨(R Z613 u108 108),(R u32 (R u30 Z1512 30) 32),(R (R Z2562 u52 52) u58 58),Z3758⟩,⟨Z898,Z1810,(R u56 Z2811 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,Z1857,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z183,Z4051,Z183,Z183⟩,(R u85 Z1109 85),(R u56 Z2028 56),Z3319⟩,⟨Z502,(R (R Z1339 u94 94) u122 122),Z2385,Z3613⟩,⟨(R Z719 u110 110),(R u32 (R u30 Z1608 30) 32),(R Z2620 u59 59),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,Z979,(R u101 Z1894 101),(R u121 Z2944 121)⟩,⟨⟨(R Z298 u69 69),Z4086,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),Z2064,Z3397⟩,⟨Z541,(R Z1392 u123 123),(R u79 Z2424 79),Z3651⟩,⟨(R u79 Z772 79),(R Z1737 u42 42),Z2683,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R u101 Z1937 101),(R u121 Z3144 121)⟩,⟨⟨Z403,Z4108,Z403,Z403⟩,(R u56 (R u32 Z1202 32) 56),Z2181,Z3491⟩,⟨Z565,(R Z1446 u96 96),(R (R Z2482 u108 108) u110 110),Z3719⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u101 (R u85 Z2745 85) 101),Z3901⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,(R u85 Z1061 85),(R u101 Z1987 101),Z3245⟩,⟨⟨Z462,Z4141,Z462,Z462⟩,(R u121 Z1274 121),(R u37 Z2281 37),Z3524⟩,⟨(R Z617 u108 108),(R u32 Z1554 32),(R (R Z2567 u52 52) u58 58),Z3762⟩,⟨Z904,Z1814,(R u56 Z2815 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,Z1867,(R u57 Z2923 57)⟩,⟨⟨Z187,Z4056,Z187,Z187⟩,(R u21 Z1130 21),Z2042,Z3325⟩,⟨Z506,(R (R Z1363 u28 28) u59 59),Z2394,Z3617⟩,⟨(R (R Z723 u94 94) u110 110),(R u37 (R u1 Z1672 1) 37),Z2636,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,Z983,Z1905,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u79 Z334 79),Z4090,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1180,(R u121 (R u106 Z2093 106) 121),Z3417⟩,⟨(R u79 Z545 79),Z1424,(R u79 Z2428 79),Z3656⟩,⟨(R u79 Z776 79),(R u106 Z1753 106),Z2693,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4012 u60 60),Z141,Z141⟩,Z1033,Z1958,(R u126 (R (R (R Z3207 u94 94) u110 110) u122 122) 126)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2194 u44 44) u59 59),Z3505⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1487 85),(R Z2486 u108 108),Z3733⟩,⟨(R u85 (R u65 Z862 65) 85),Z1796,(R u56 Z2766 56),Z3906⟩⟩,⟨⟨⟨Z164,Z4034,Z164,Z164⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R Z3258 u123 123)⟩,⟨⟨(R Z481 u42 42),Z4147,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1288,(R u101 Z2317 101),Z3568⟩,⟨(R u79 Z645 79),(R u32 Z1562 32),Z2586,Z3776⟩,⟨Z921,Z1822,Z2849,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3935,(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,(R (R Z1842 u44 44) u52 52),(R Z2855 u120 120)⟩,⟨⟨Z176,Z4041,Z176,Z176⟩,(R u30 (R u21 Z1078 21) 30),Z2011,(R u126 Z3291 126)⟩,⟨⟨(R u106 Z492 106),(R Z4157 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1316,Z2344,Z3575⟩,⟨(R u30 Z688 30),Z1592,(R Z2593 u122 122),Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3958 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨⟨Z287,(R Z4062 u60 60),Z287,Z287⟩,(R u21 Z1143 21),Z2052,Z3337⟩,⟨Z521,Z1369,Z2413,Z3635⟩,⟨(R u79 Z757 79),(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3999,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1911 37),(R u57 Z3117 57)⟩,⟨⟨(R Z349 u69 69),(R Z4098 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 (R u32 Z1191 32) 56),(R u106 Z2152 106),Z3434⟩,⟨(R u79 Z551 79),Z1435,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨(R u79 Z810 79),Z1761,(R Z2699 u120 120),Z3885⟩⟩,⟨⟨⟨Z151,Z4020,Z151,Z151⟩,Z1039,(R u37 Z1970 37),Z3226⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R (R Z2217 u108 108) u123 123),Z3512⟩,⟨Z603,(R u32 (R u30 Z1501 30) 32),Z2537,Z3752⟩,⟨Z894,Z1801,(R u126 Z2799 126),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,Z933,Z1847,(R u56 Z2869 56)⟩,⟨⟨Z180,Z4045,Z180,Z180⟩,(R u85 Z1103 85),Z2022,(R (R Z3315 u96 96) u120 120)⟩,⟨Z499,(R (R Z1336 u94 94) u122 122),(R (R Z2355 u42 42) u62 62),Z3602⟩,⟨Z698,(R u79 Z1598 79),(R (R Z2616 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,(R u85 Z1158 85),(R Z2061 u120 120),Z3384⟩,⟨(R Z533 u15 15),(R Z1389 u123 123),(R u79 Z2418 79),Z3645⟩,⟨(R u79 Z764 79),Z1725,Z2677,Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1017,(R u101 Z1932 101),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z400,Z4105,Z400,Z400⟩,(R u32 Z1199 32),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3447⟩,⟨(R u79 Z557 79),(R Z1442 u96 96),Z2469,Z3680⟩,⟨Z818,Z1773,(R u37 (R u21 Z2720 21) 37),Z3898⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,(R u21 Z1045 21),Z1983,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,(R u121 Z1265 121),(R Z2222 u123 123),Z3519⟩,⟨(R Z614 u108 108),(R u32 (R u30 Z1514 30) 32),(R (R Z2563 u52 52) u58 58),Z3759⟩,⟨Z899,Z1811,(R u56 Z2812 56),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,Z1860,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z184,Z4052,Z184,Z184⟩,(R u85 Z1112 85),Z2029,Z3321⟩,⟨(R u106 Z503 106),(R (R Z1340 u94 94) u122 122),Z2387,Z3614⟩,⟨(R (R Z720 u94 94) u110 110),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2626,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4087,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3399⟩,⟨Z542,(R Z1393 u123 123),Z2425,Z3652⟩,⟨(R u79 Z773 79),(R u106 Z1749 106),Z2687,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1029,(R u101 Z1938 101),(R u126 Z3186 126)⟩,⟨⟨Z404,(R Z4111 u60 60),Z404,Z404⟩,Z1214,Z2188,Z3495⟩,⟨Z567,(R u30 (R u21 Z1449 21) 30),(R (R Z2483 u108 108) u110 110),Z3721⟩,⟨(R u21 (R u1 Z842 1) 21),Z1787,(R u101 (R u85 Z2746 85) 101),Z3902⟩⟩,⟨⟨⟨Z159,Z4029,Z159,Z159⟩,(R u85 Z1062 85),(R u101 Z1988 101),Z3246⟩,⟨⟨Z470,Z4142,Z470,Z470⟩,(R u121 Z1277 121),(R u37 Z2284 37),Z3525⟩,⟨Z625,(R u32 Z1557 32),Z2579,Z3763⟩,⟨Z906,Z1815,Z2824,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R Z1868 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z192,Z4057,Z192,Z192⟩,(R u21 Z1131 21),Z2044,Z3327⟩,⟨Z512,(R (R Z1364 u28 28) u59 59),Z2399,Z3618⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1677 1) 37),Z2639,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,Z985,(R u37 Z1906 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u79 Z335 79),Z4091,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1182,(R u121 (R u106 Z2096 106) 121),Z3424⟩,⟨Z546,Z1428,Z2429,Z3658⟩,⟨(R u79 Z804 79),Z1754,(R Z2694 u120 120),Z3881⟩⟩,⟨⟨⟨Z146,Z4015,Z146,Z146⟩,Z1035,(R u37 Z1959 37),(R u126 (R (R (R Z3209 u94 94) u110 110) u122 122) 126)⟩,⟨⟨Z429,Z4126,Z429,Z429⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2195 u44 44) u59 59),Z3506⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1488 85),(R (R Z2487 u108 108) u110 110),Z3742⟩,⟨(R u85 (R u65 Z868 65) 85),Z1797,(R Z2778 u62 62),Z3908⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u85 Z1069 85),(R u101 Z1998 101),(R Z3259 u123 123)⟩,⟨⟨(R Z484 u42 42),Z4148,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u30 Z1293 30),(R u101 Z2320 101),Z3569⟩,⟨(R u79 Z647 79),Z1566,(R Z2588 u122 122),Z3780⟩,⟨Z922,Z1831,Z2850,Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
