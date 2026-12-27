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
private def s2738181 : Store4 := (node (node (node (node (node (lf 57349) (lf 401453) (lf 1612345298024710182) (lf 13087473688)) (node (lf 110511187435657) (lf 16845856923) (lf 811059) (lf 16644374568)) (node (lf 153933305774088) (lf 118211393151111) (lf 3522841) (lf 15301697636)) (node (lf 127005875314855) (lf 1728659) (lf 3318163) (lf 127005875314855))) (node (node (lf 4630585349) (lf 12550824083) (lf 128108608430249) (lf 1597468)) (node (lf 12013723795) (lf 69823216672815) (lf 8523833435) (lf 109963377180726)) (node (lf 999887088542466190) (lf 128106595131529) (lf 3244331) (lf 999887088542466190)) (node (lf 128104447402121) (lf 122060220809414) (lf 3457383) (lf 128104447402121))) (node (node (lf 11208302727) (lf 1396149973036711974) (lf 7315693645) (lf 548899)) (node (lf 810731505810817156) (lf 811075) (lf 141304358985967) (lf 15302418532)) (node (lf 55528357437477) (lf 7449731143) (lf 3375425) (lf 55528357437477)) (node (lf 1925295) (lf 17114587351) (lf 3252619) (lf 1925295))) (node (node (lf 40134925950981) (lf 101717107974297) (lf 140203773255855) (lf 1925283)) (node (lf 100615582834823) (lf 1630279) (lf 3326211) (lf 16644636744)) (node (lf 8412490009117514285188) (lf 5436465225) (lf 3457353) (lf 8412490009117514285188)) (node (lf 7449485359) (lf 1603336999258325028) (lf 100065222246416) (lf 7449485359)))) (node (node (node (lf 1204357) (lf 401425) (lf 128108608413863) (lf 125354526933016)) (node (lf 9731956871) (lf 434221) (lf 2056403) (lf 13087703092)) (node (lf 6789122479188201341064) (lf 8486430125394151096454) (lf 3227941) (lf 15435915366)) (node (lf 6715398561535624495238) (lf 14161584277) (lf 3473761) (lf 6715398561535624495238))) (node (node (lf 11074084997) (lf 1387137825643986964) (lf 136904835670185) (lf 15301640220)) (node (lf 29138736029715) (lf 17114325179) (lf 2056379) (lf 126456051843126)) (node (lf 10805772432) (lf 1044945627757707400) (lf 3391797) (lf 10805772432)) (node (lf 8560081976655523119240) (lf 999917328870719638) (lf 3342701) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 105015777091763) (lf 130307833233580) (lf 13422362659)) (node (lf 30238247673863) (lf 1859779) (lf 1153061709118554302) (lf 1925187)) (node (lf 55528894341157) (lf 14027448519) (lf 3506497) (lf 55528894341157)) (node (lf 1417261) (lf 193520556818512) (lf 3416479) (lf 1417261))) (node (node (lf 84122371432583) (lf 136901614297241) (lf 7449976913) (lf 17046986878)) (node (lf 14429642899) (lf 47833655336967) (lf 3514795) (lf 126458199326806)) (node (lf 56628003282983) (lf 6510223437) (lf 3195211) (lf 56628003282983)) (node (lf 7449600047) (lf 125909316706469) (lf 117657408552976) (lf 7449600047)))) (node (node (node (lf 1335431) (lf 3959857203) (lf 1044962122311188646) (lf 16644243480)) (node (lf 10035389090457605750792) (lf 1423169371576303644) (lf 1728691) (lf 125356405981236)) (node (lf 828750302635278472) (lf 1477224663142154308) (lf 3375401) (lf 2031723)) (node (lf 10920688686960707141640) (lf 52232641470535) (lf 3375461) (lf 10920688686960707141640))) (node (node (lf 13221798021) (lf 101716973625493) (lf 909419) (lf 2031644)) (node (lf 10182836931262867980292) (lf 17114325167) (lf 17181917420) (lf 139650191573046)) (node (lf 417827) (lf 1695939) (lf 3359031) (lf 417827)) (node (lf 385069) (lf 69825498701915) (lf 3375473) (lf 385069))) (node (node (lf 22541129293831) (lf 105015777091735) (lf 7449927727) (lf 786467)) (node (lf 47832446984199) (lf 55530236715013) (lf 17249067257) (lf 17046683715)) (node (lf 99517413531813) (lf 14966972615) (lf 3227973) (lf 99517413531813)) (node (lf 892973) (lf 6913040483) (lf 3473791) (lf 892973))) (node (node (lf 110511187370119) (lf 136901614182553) (lf 202317522370608) (lf 13087604776)) (node (lf 14429905047) (lf 98531217785703672605851654) (lf 3522833) (lf 139652339056726)) (node (lf 56628540203047) (lf 6510223377) (lf 3359055) (lf 56628540203047)) (node (lf 16040583343) (lf 1062977070778040484) (lf 139647641436176) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 128108608659657) (lf 11274616860)) (node (lf 1204243) (lf 4228309039) (lf 140754200363192) (lf 16644472884)) (node (lf 12483518610) (lf 128106595147973) (lf 3506473) (lf 17047683198)) (node (lf 1333091880732491784) (lf 1540282755446358038) (lf 3539301) (lf 1333091880732491784))) (node (node (lf 2617434119) (lf 99517749035156) (lf 1958123) (lf 12080021539)) (node (lf 99516071190661) (lf 1597507) (lf 1720444884832075870) (lf 14362894422)) (node (lf 1466531) (lf 7315497029) (lf 3506487) (lf 1466531)) (node (lf 1532077) (lf 69825364451415) (lf 3482023) (lf 1532077))) (node (node (lf 22541129293829) (lf 828762948696850582) (lf 110621361574202983892762670) (lf 15435874339)) (node (lf 118207768879251) (lf 13490495621) (lf 3227907) (lf 125357748158536)) (node (lf 125905424130181) (lf 16040714383) (lf 3342663) (lf 125905424130181)) (node (lf 15906218125) (lf 59930162274341) (lf 9663905808) (lf 15906218125))) (node (node (lf 92919001325701) (lf 12819325107) (lf 1007715) (lf 125355600674856)) (node (lf 1261021641035644936) (lf 127008023060679) (lf 3408153) (lf 1925216)) (node (lf 88859811120685952352403462) (lf 6107619411) (lf 3473751) (lf 88859811120685952352403462)) (node (lf 3288719401) (lf 1892455) (lf 92369177608216) (lf 3288719401))))) (node (node (node (node (lf 548871) (lf 3288670225) (lf 1612349146650951718) (lf 109961363914776)) (node (lf 110512261177481) (lf 483381) (lf 679987) (lf 139649252048936)) (node (lf 101715094462613) (lf 127008023044231) (lf 3293467) (lf 15772450916)) (node (lf 127004935774343) (lf 14430134419) (lf 3375457) (lf 127004935774343))) (node (node (lf 2483200005) (lf 6863008549520194945170) (lf 136904835899593) (lf 13422362652)) (node (lf 7748434236364146507923) (lf 11732696719070832541742) (lf 8523833403) (lf 117659958689846)) (node (lf 999903581619536014) (lf 1044949476249747652) (lf 3260715) (lf 999903581619536014)) (node (lf 128104447385737) (lf 122060220809366) (lf 3506535) (lf 128104447385737))) (node (node (lf 13355786375) (lf 1396149973036711958) (lf 7315693613) (lf 1597475)) (node (lf 1237015) (lf 1614019) (lf 141304358887615) (lf 15435874371)) (node (lf 29139809902597) (lf 5302181903) (lf 3408193) (lf 29139809902597)) (node (lf 1532067) (lf 17114587343) (lf 3449251) (lf 1532067))) (node (node (lf 22541666230281) (lf 136901614297269) (lf 1144045712696983726) (lf 2031651)) (node (lf 118207768879239) (lf 47834058006599) (lf 3350935) (lf 139651399532616)) (node (lf 8412526040113556504708) (lf 6510223439) (lf 3490121) (lf 8412526040113556504708)) (node (lf 4228243495) (lf 1603340847750348836) (lf 9664225296) (lf 4228243495)))) (node (node (node (lf 1335429) (lf 97318457409680) (lf 127008828350631) (lf 126454038577176)) (node (lf 13892722831) (lf 434205) (lf 2056371) (lf 109963242962996)) (node (lf 720660063086346376) (lf 8486466157489704943750) (lf 3211559) (lf 15772467302)) (node (lf 8486322024707362447522) (lf 1613973) (lf 3490145) (lf 8486322024707362447522))) (node (node (lf 13221568645) (lf 101716973740197) (lf 1117020816129425576) (lf 15435874332)) (node (lf 15944596496389) (lf 12819292335) (lf 17114816699) (lf 12214689846)) (node (lf 1335331) (lf 1044949476249747592) (lf 3473717) (lf 1335331)) (node (lf 8560118005452542083208) (lf 12765696389844703002650) (lf 3211631) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 101717107957927) (lf 1957999) (lf 13423108168)) (node (lf 47830433718279) (lf 1613893) (lf 1153061709118423230) (lf 1597547)) (node (lf 55528894275589) (lf 14966989007) (lf 3522881) (lf 55528894275589)) (node (lf 401453) (lf 193520556818512) (lf 3359103) (lf 401453))) (node (node (lf 92918464454791) (lf 101716973658265) (lf 7449976881) (lf 98967321215016)) (node (lf 118209782145171) (lf 56630687948871) (lf 3547567) (lf 14362173526)) (node (lf 30239321546759) (lf 6510223433) (lf 3244363) (lf 30239321546759)) (node (lf 11879702695) (lf 130307766132901) (lf 9664462864) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 10035389090457605734408) (lf 1564735) (lf 137454121795762) (lf 126455917625396)) (node (lf 828750302635262088) (lf 1477220814650114056) (lf 3408169) (lf 2031851)) (node (lf 1333091880732508196) (lf 52232641470487) (lf 3391845) (lf 1333091880732508196))) (node (node (lf 1105927) (lf 101167217918116) (lf 876643) (lf 17046683676)) (node (lf 99516071190675) (lf 1144019321196298414) (lf 2089087) (lf 13422362691)) (node (lf 811043) (lf 1925327) (lf 3408183) (lf 811043)) (node (lf 10994736881380318609442) (lf 53332690001999) (lf 3408241) (lf 10994736881380318609442))) (node (node (lf 22541666164743) (lf 101717107859607) (lf 8523735119) (lf 1335392)) (node (lf 10256777044238822162438) (lf 11953832472922519257092) (lf 17249059064) (lf 17047249022)) (node (lf 125905692598437) (lf 16040714439) (lf 3293509) (lf 125905692598437)) (node (lf 11879686309) (lf 15504023779) (lf 3506559) (lf 11879686309))) (node (node (lf 110512261111943) (lf 833265998702641304) (lf 1657385143260282928) (lf 109962437656616)) (node (lf 118209782145159) (lf 118211393167559) (lf 3277077) (lf 15301640288)) (node (lf 56628540137479) (lf 114912858284177) (lf 3359063) (lf 56628540137479)) (node (lf 16040452239) (lf 1044961022799544484) (lf 10200776728) (lf 16040452239)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 128108608659625) (lf 12080021532)) (node (lf 1543675923) (lf 8523341879) (lf 17181909176) (lf 139650057355316)) (node (lf 1946329101) (lf 114912455614601) (lf 3522857) (lf 1946329101)) (node (lf 101716168335525) (lf 1540278906820018198) (lf 3359079) (lf 101716168335525))) (node (node (lf 4764917767) (lf 101167217803412) (lf 1925347) (lf 12080930868)) (node (lf 10268876933) (lf 565315) (lf 1720444884832075838) (lf 786499)) (node (lf 1859747) (lf 7315496973) (lf 3522871) (lf 1859747)) (node (lf 1925293) (lf 69825364418639) (lf 3506545) (lf 1925293))) (node (node (lf 40133315338245) (lf 855785096552431766) (lf 140203773452495) (lf 15436374118)) (node (lf 10268893319) (lf 125907571875973) (lf 3252619) (lf 126457259802696)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 3375433) (lf 125906229502117)) (node (lf 1433647) (lf 1603340847750594628) (lf 10939924496) (lf 1433647))) (node (node (lf 110511187370117) (lf 12819325083) (lf 1007699) (lf 126455112319016)) (node (lf 153933305790484) (lf 118210990497927) (lf 3424537) (lf 2031712)) (node (lf 96218610196615) (lf 5839151123) (lf 3490135) (lf 96218610196615)) (node (lf 401455) (lf 61029808136231) (lf 98966247473176) (lf 401455))))) (node (node (node (node (lf 9518817198302440767492) (lf 401449) (lf 13208364209366475784230) (lf 117657945423896)) (node (lf 110512261243017) (lf 483357) (lf 1666398938913718322) (lf 100067638165556)) (node (lf 101715094462601) (lf 8486466157489772093634) (lf 3391773) (lf 16644866148)) (node (lf 127005875364007) (lf 1728709) (lf 3408225) (lf 127005875364007))) (node (node (lf 4630683653) (lf 1482805) (lf 136904835899561) (lf 14362001436)) (node (lf 1220629) (lf 12819325111) (lf 8255135803) (lf 12214599734)) (node (lf 999903581216882830) (lf 936859236700815496) (lf 3309867) (lf 999903581216882830)) (node (lf 6789194545579406164104) (lf 118211594469526) (lf 3539303) (lf 6789194545579406164104))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 13429720636300764741676) (lf 1335363)) (node (lf 30238247673875) (lf 1630403) (lf 140204578824383) (lf 15436636262)) (node (lf 55528894308389) (lf 7449731087) (lf 3440961) (lf 55528894308389)) (node (lf 1925307) (lf 193520556818512) (lf 3187075) (lf 1925307))) (node (node (lf 40134926016521) (lf 101717107875993) (lf 1076488969238724782) (lf 2031779)) (node (lf 118209782161559) (lf 56630151028807) (lf 3449251) (lf 14362083414)) (node (lf 1368103) (lf 53331750395977) (lf 3539273) (lf 1368103)) (node (lf 7449468967) (lf 128108474425509) (lf 13087408144) (lf 7449468967)))) (node (node (node (lf 1597573) (lf 1466419) (lf 1071984270166999238) (lf 10201423896)) (node (lf 11745222791) (lf 368669) (lf 1859795) (lf 117659824472116)) (node (lf 828750302635278484) (lf 1646665) (lf 3227943) (lf 16644882534)) (node (lf 8486285992611741450374) (lf 14094467220) (lf 3514795) (lf 8486285992611741450374))) (node (node (lf 11074183301) (lf 101716973740181) (lf 1049465172316979368) (lf 876572)) (node (lf 29139004497941) (lf 140200551833775) (lf 2105595) (lf 15772074038)) (node (lf 303139) (lf 1044949476249731208) (lf 3506485) (lf 303139)) (node (lf 8560118009301034123400) (lf 1826911) (lf 3285391) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 101717107957911) (lf 8523735143) (lf 14362001443)) (node (lf 47832447000599) (lf 55530505183301) (lf 1153061708313116862) (lf 2031683)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 3547567) (lf 88255274378863047984037892)) (node (lf 7315267629) (lf 23623114832) (lf 3383707) (lf 7315267629))) (node (node (lf 110510650499207) (lf 136901614280873) (lf 7449747505) (lf 100066832859176)) (node (lf 12282159239) (lf 56630687883271) (lf 3383707) (lf 15772336214)) (node (lf 56628540153895) (lf 53331750363153) (lf 3293515) (lf 56628540153895)) (node (lf 12819226791) (lf 128108474179749) (lf 126453501706256) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 3959873587) (lf 1071983720075411622) (lf 286748)) (node (lf 7674638247921714299016) (lf 4228341815) (lf 141303956185273) (lf 12080472116)) (node (lf 50029725442067) (lf 1477224663142154248) (lf 3424553) (lf 17046683755)) (node (lf 1333088032240467976) (lf 52232641372183) (lf 3457381) (lf 1333088032240467976))) (node (node (lf 2617319431) (lf 101167217918100) (lf 1007723) (lf 11274616867)) (node (lf 10268876947) (lf 516145) (lf 69827243663423) (lf 13423370312)) (node (lf 1351843) (lf 15705161922) (lf 3424567) (lf 1351843)) (node (lf 1433773) (lf 69825498701911) (lf 3441009) (lf 1433773))) (node (node (lf 40133852209159) (lf 855785096552530086) (lf 8523735087) (lf 15301640227)) (node (lf 10268893331) (lf 11953940561512599404548) (lf 3162371) (lf 117661166649416)) (node (lf 99517145063557) (lf 13893165199) (lf 3342661) (lf 99517145063557)) (node (lf 15906250925) (lf 8634112179769926238370) (lf 3539327) (lf 15906250925))) (node (node (lf 84122371432581) (lf 1116994424628641944) (lf 202317522141232) (lf 117659019165736)) (node (lf 1253401) (lf 127007486189767) (lf 3277079) (lf 15435874400)) (node (lf 88858040197222780681601030) (lf 14027440272) (lf 3408215) (lf 88858040197222780681601030)) (node (lf 1450033) (lf 1062975421309026468) (lf 10200834072) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 136904835915977) (lf 12214255644)) (node (lf 10134659219) (lf 8523341871) (lf 16712007864) (lf 12214362166)) (node (lf 1279038238836817932) (lf 128106595147913) (lf 3162411) (lf 1279038238836817932)) (node (lf 128104447402149) (lf 1540282755446259734) (lf 3408231) (lf 128104447402149))) (node (node (lf 4765048839) (lf 1499191) (lf 2056427) (lf 12214255651)) (node (lf 12147957909) (lf 581699) (lf 1720444884831944766) (lf 1597536)) (node (lf 1351717) (lf 1695823) (lf 3277117) (lf 1351717)) (node (lf 1433763) (lf 140202699579599) (lf 3539313) (lf 1433763))) (node (node (lf 22541666164741) (lf 855784546461073558) (lf 140203773452463) (lf 1925155)) (node (lf 12282175639) (lf 15369543813) (lf 3260675) (lf 13422649416)) (node (lf 125906229436549) (lf 1712209) (lf 3408201) (lf 125906229436549)) (node (lf 3288719399) (lf 1603340847750594596) (lf 92368640737296) (lf 3288719399))) (node (node (lf 110512261111941) (lf 16845889723) (lf 1007667) (lf 11275165736)) (node (lf 1261021641035644936) (lf 127007083520135) (lf 3473689) (lf 17046683744)) (node (lf 127005338443943) (lf 6107586579) (lf 3539287) (lf 127005338443943)) (node (lf 3288703017) (lf 1612349146651181126) (lf 100065759117336) (lf 3288703017))))) (node (node (node (node (lf 1106053) (lf 3288670225) (lf 128108608643271) (lf 10201333784)) (node (lf 11543879812) (lf 3959857181) (lf 2056419) (lf 12080144436)) (node (lf 101715094446217) (lf 7896134315035445444742) (lf 3178789) (lf 139653278580836)) (node (lf 127005875298439) (lf 1728661) (lf 3440993) (lf 127005875298439))) (node (node (lf 10000343173) (lf 3557072917) (lf 128108474212521) (lf 786460)) (node (lf 15944596496403) (lf 140200551866551) (lf 2089211) (lf 125356540198966)) (node (lf 10805780625) (lf 8560226109437932765320) (lf 3326251) (lf 10805780625)) (node (lf 8560118009301034123428) (lf 122060220711062) (lf 3309933) (lf 8560118009301034123428))) (node (node (lf 11208417415) (lf 1396149973036613654) (lf 15906676909) (lf 1597603)) (node (lf 47830433718291) (lf 1728707) (lf 1153061709118554334) (lf 876611)) (node (lf 55528088969221) (lf 100949364644900102929432590) (lf 3473729) (lf 55528088969221)) (node (lf 1053944579064430754) (lf 23623114846) (lf 3219847) (lf 1053944579064430754))) (node (node (lf 40134926082057) (lf 136901614297257) (lf 1144045712696787118) (lf 17046683683)) (node (lf 12282159251) (lf 56630687899719) (lf 3482023) (lf 125358687682646)) (node (lf 30239724216359) (lf 5436448841) (lf 3162443) (lf 30239724216359)) (node (lf 4228243471) (lf 130307497681061) (lf 109960827043856) (lf 4228243471)))) (node (node (node (lf 1204359) (lf 3691421747) (lf 1071984270166999206) (lf 15771828248)) (node (lf 927837190414786694) (lf 3557138461) (lf 1859763) (lf 12080382004)) (node (lf 828746454143238280) (lf 40136939708425) (lf 3309863) (lf 139653412798566)) (node (lf 1384489) (lf 1761367) (lf 3539297) (lf 1384489))) (node (node (lf 13221666949) (lf 99517816152213) (lf 893035) (lf 1925148)) (node (lf 29138736029701) (lf 17114325175) (lf 2105581) (lf 16644489270)) (node (lf 319523) (lf 12175328519692063703106) (lf 3522869) (lf 319523)) (node (lf 8560118009301034107016) (lf 53332690034775) (lf 3342703) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 105015777091751) (lf 7449927759) (lf 14362632278)) (node (lf 47832446984211) (lf 42336097181701) (lf 1148555359906676926) (lf 2031811)) (node (lf 88255274414894044026257412) (lf 14027448463) (lf 3178821) (lf 88255274414894044026257412)) (node (lf 368677) (lf 1859683) (lf 3441023) (lf 368677))) (node (node (lf 92919001325703) (lf 136901614280857) (lf 202317522370640) (lf 11274838056)) (node (lf 14429642887) (lf 98530627489893313900199942) (lf 3490065) (lf 16644751446)) (node (lf 56627600613383) (lf 5436416017) (lf 3342667) (lf 56627600613383)) (node (lf 16040452263) (lf 1062977070778040516) (lf 16644177936) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 136904835916005) (lf 1335324)) (node (lf 7674638256168252850312) (lf 8523341883) (lf 17181909224) (lf 15772057652)) (node (lf 1270064576834265106) (lf 1477224663142137864) (lf 3457321) (lf 17047576702)) (node (lf 1333091880732508168) (lf 1540282755446358086) (lf 3506533) (lf 1333091880732508168))) (node (node (lf 4764803079) (lf 828761849185206420) (lf 1941739) (lf 11275624488)) (node (lf 12147925139) (lf 21475344432) (lf 69826438225983) (lf 14362001475)) (node (lf 1368227) (lf 5436448781) (lf 3473719) (lf 1368227)) (node (lf 1417379) (lf 69825498701903) (lf 3457393) (lf 1417379))) (node (node (lf 40134925950983) (lf 855785096552530070) (lf 69826438291503) (lf 15302156388)) (node (lf 100615582834835) (lf 15369576645) (lf 3187075) (lf 13422559304)) (node (lf 125906229469349) (lf 16040845519) (lf 3227975) (lf 125906229469349)) (node (lf 15906218149) (lf 1876069) (lf 83572547584016) (lf 15906218149))) (node (node (lf 110510650499205) (lf 516155) (lf 202317387923504) (lf 11275075624)) (node (lf 13745439023113) (lf 113812943986823) (lf 3375385) (lf 876640)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3424599) (lf 88859811084653856798556166)) (node (lf 3288719401) (lf 1062977070777794724) (lf 10939990040) (lf 3288719401)))) (node (node (node (lf 2483101701) (lf 12282388627) (lf 136904835915945) (lf 548892)) (node (lf 14161191059) (lf 69823216705591) (lf 2056315) (lf 13087719478)) (node (lf 14966841505) (lf 114912455598217) (lf 3195179) (lf 14966841505)) (node (lf 101716168335497) (lf 122609976631495) (lf 3424615) (lf 101716168335497))) (node (node (lf 10134560903) (lf 34638307581975) (lf 1941613) (lf 12215148598)) (node (lf 12147925125) (lf 680003) (lf 1720444884026638398) (lf 15301640259)) (node (lf 29140078370853) (lf 6375989319) (lf 3277119) (lf 29140078370853)) (node (lf 1532079) (lf 14967038159) (lf 3539315) (lf 1532079))) (node (node (lf 40133852209157) (lf 101717107974313) (lf 131407143362735) (lf 1335403)) (node (lf 14429659287) (lf 1026930679425286276) (lf 3293443) (lf 15772221512)) (node (lf 6641602578041397330052) (lf 53331750412361) (lf 3424585) (lf 6641602578041397330052)) (node (lf 4228259887) (lf 13134568224772871192612) (lf 98965710602256) (lf 4228259887))) (node (node (lf 92919001391241) (lf 12550824091) (lf 811091) (lf 15771959336)) (node (lf 153933305790472) (lf 127008023109831) (lf 3490073) (lf 126459138850916)) (node (lf 100616656707719) (lf 1761491) (lf 3359067) (lf 100616656707719)) (node (lf 3288703017) (lf 1612349146651181094) (lf 10201096216) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18c238dc2e7072d 0x170c2c3471d8516 0x95a390c4fb0e3f 0x11ec25e47238432) (w 0x164e2e485928e4b 0x15cc1ce47278b66 0x1ca607f84f709da 0x15ca395c3bd0741)) (q (w 0x1cbe2ad872d8b9a 0x14e420084810489 0x15ec27384e90b42 0xb9c0b6839d0af2) (w 0x1cc62e6853089cf 0x1cce029805d0009 0x12ea39ac48f081d 0x12242634737889a))) (q (q (w 0xe6439684f68e73 0x1cf623e82428e77 0x173c29c873f897a 0x15dc2bd84e509d2) (w 0x1d0e24183988e83 0x172a3a2c0df0745 0xb641c647478b9a 0x9b424e4749817e)) (q (w 0x1d361e883fc8e97 0x160a282c5c90a09 0x1d462e5874f8b9a 0x9bc34047538796) (w 0x134424b426b84d6 0x1bec3abc41d0eab 0x1d6637a86fd0dae 0x1d6e2d085b90af1)))) (q (q (q (w 0x95a3aec2af04b5 0x108c308475f855e 0x15ca3b0c6030c12 0x1d8e1cb874f8e9e) (w 0x15242c5c58d0b15 0xf223b3c3cb0ecb 0xbe41d247698b16 0x1db623d84b88ed7)) (q (w 0x9c434c476f872e 0x12c2135c26b0cd6 0xbec1d34771894e 0x1dd614d84bc8ee7) (w 0x15023bbc5cd0a81 0xadc12087798e62 0x1df629882408ef7 0x11f410884b90545))) (q (q (w 0x1e062e685b08eff 0x10a424e47838b36 0x1e1e05e86988f0b 0x1a6a3c4c779056d) (w 0x160c1e5478b817a 0x14942c0856c8f1b 0x9623c7c1b3065e 0x87411a479182fe)) (q (w 0x2dc00c4793816e 0xd0c1a2876e8f2b 0xd1617d80188687 0x149e0d984e30a4d) (w 0xada3b7c725072d 0xf043a247978526 0x1e6610c82348e8b 0x1e6e1e58765056d))))) (q (q (q (q (w 0x623cec5c90a51 0xe92367c6650d9e 0xa9c0e3479f85f6 0x1dde3bb85ca854f) (w 0x134424c47a1856e 0x1e9613684988f47 0x6aa1a2c2c50689 0x166a3d3c135026e)) (q (w 0x128425e47a98b9a 0x1eb624882588f57 0x172a292c5250365 0x12fc23a87818f02) (w 0x1ec60c181ac8f5f 0x172c3d9c7250731 0x18fa3dac4ed0ae6 0x1ede09b813904b2))) (q (q (w 0x1ee617f82f50da9 0x1eee27685310489 0x1ef6311828b0d15 0x1e523dfc3c10dc5) (w 0x1bb419a4795817e 0x1f0e16283348f83 0x1dea085c0810215 0x1344378829b040a)) (q (w 0x1f161bf83a28ef7 0x1f1e2fd82630bf9 0x1f1c134826f0d09 0x1f2625684928f8f) (w 0x1f2e0c481c10669 0x11f41d183ad0ee9 0x172c12382410186 0xadc2a084ed0a62)))) (q (q (q (w 0xa6c12047cd8536 0x1f4614585fa8f9f 0x1f4e28a85c30a89 0xfca3eac2f50f85) (w 0xbd419a47d785ae 0x1f6e30787d48fb3 0x1dba3eec36b0799 0x139427485cf0af6)) (q (w 0xed412085350a72 0x1f442f944e58536 0xc1c1bf87cc89d3 0x1f360258165058a) (w 0xe5c2e785c30aed 0x11f424187750aef 0x1f32272c3b509ca 0x139430282ff040a))) (q (q (w 0x1f1c2fc87550c26 0x1274274822504da 0x1f6c204816505c2 0x1f462e1855e8f9b) (w 0xf2c18a87db8b0e 0x1f8625384c68fbf 0x173c29ac5c30a69 0x1f9625e82410fc7)) (q (w 0x1429085c109b1 0x1fa62e185148fcf 0x86411b47eb8b6a 0x1fbe1da83968fdb) (w 0x9023f8c29b056d 0x5141f047f3841e 0x1fde3a884bc8feb 0x48c090827b0565)))))) (q (q (q (q (q (w 0x9ee27184e08243 0x15ea051c21d0145 0x138e29c84e18b1a 0x1fca2bdc1450325) (w 0x1d8c1e347f98536 0x1fee3a783c68ec7 0xada3fec409092d 0x12ac0e347ff840a)) (q (w 0xdac03387de8957 0x138c122480185c2 0x334107839d09c7 0x20061da88009007) (w 0x14642b1c58d0ac5 0x201e0cb8315100b 0x1402404c20506d6 0x202e080850189d6))) (q (q (w 0xf2a406c0c301fd 0x1364002480f86e2 0x13b43be481189b6 0x204e03388088efb) (w 0x19cc350829b0ffd 0x205e03180fe902b 0x188a40cc0c301f5 0x207630c881b80ce)) (q (w 0x145240fc2190465 0x86434b45158e3e 0x146e275851a8e3f 0x90429dc4eb0a75) (w 0x208e10e80189043 0x19c412c36b0629 0x13ae275852e904f 0x1fb2297c7e70365)))) (q (q (q (w 0x1f6c1e647e784c6 0x20ae1b583109053 0x902290c5210365 0xa4c267482d8902) (w 0x15ae2b5832e905f 0x8ec11a81551045 0x16de2dc85b69047 0xf3423b88318b12)) (q (w 0xdac41488249067 0x20de2688706906b 0x14a629485c909f1 0x1f3a2e4c2050af5) (w 0x1a8440a85450a6a 0x20ee01682349073 0xa6c41ec7890f9d 0x15862dc8560907f))) (q (q (w 0x210e080884189fa 0x172c3e7847d0ee9 0x160c276c4ed0a62 0xdc42f348458796) (w 0x204c336484786d6 0x212e131881e9093 0x2092426c545056d 0x1cca427c0671086)) (q (w 0x1c8a26cc4db09b2 0x111c1f844db84c6 0x214623e84bc8e67 0x135400248538f9e) (w 0x16e428b44d589ae 0xe6a28bc4fd09af 0x30c1ce44e389c6 0x30c14984da90ab))))) (q (q (q (q (w 0x12ae21e84aa90af 0x151427dc5c309f5 0x216e15b80fb10b3 0x217630e84e50c65) (w 0x1fee1da87fb0fdd 0x188a42fc4a70991 0x218e17a88618516 0x2bc432c05f0201)) (q (w 0xe7442b872490cf 0xed42b985cb0fde 0x215e14586248ae7 0x21ae1da88698d1a) (w 0x28411181c50669 0xbfc1bf83a30f92 0x21ac2058137058a 0x1ee43e040a1875a))) (q (q (w 0xb8416286751026 0x94c3e287b982ca 0x21ae0c08409093a 0x21b633a88130da9) (w 0xeb41da886b0141 0x204c431868a8143 0xa2c30c486385c2 0x218c438c66b10df)) (q (w 0x218e162838f060e 0x21ac436839f0f91 0x12c0b282e110c6 0x6043e687fd0816) (w 0xe7e204849d0496 0x1fea431c35d0659 0x21ae17087c906ee 0x1ee2439c5c90d2d)))) (q (q (q (w 0x92c1cf82f910d6 0x102c2048181093a 0xf2a1cfc7cd0ffa 0xa2c342440b88da) (w 0xb8442e84e50f73 0xb1417c82f50f82 0x21123e0c4d102ca 0x217630e862306d6)) (q (w 0x2114145836b0d15 0x594050885d0f72 0xa2c30e40a18f82 0x2823e0c6850f73) (w 0x2863e687fd073e 0x1a6c1cfc28b0c65 0x1ff405084d110bb 0x4dc13688228143))) (q (q (w 0x204c3ec86e29047 0xb8438b88230d06 0x12c3ca84d102ca 0x20e23ecc2c5026e) (w 0x21b43fd84831002 0x127413182e1031e 0x1e640c447fb82ca 0xbfc3fd4801826e)) (q (w 0x1f6420487d50f86 0x1fee3e687fd0142 0x624409c2630939 0x4dc0c787fb0382) (w 0x1fee05084090096 0x21242c185cd0ae5 0x21b41da88450796 0x19cc3e1836b05fe))))))) (q (q (q (q (q (q (w 0x594170867f0faa 0x2843ec87fb0e96 0x2863e684090ffa 0xfca2b9c583078d) (w 0x120c1cd47cd85ba 0x1fee15784ce8fb3 0xf2a411c0af0201 0x21161ce88398e9e)) (q (w 0x1fba420c84101fd 0xed434148498e9e 0x87c249486b8cea 0x202c2c7486d8702) (w 0x21d61e380a51017 0x139434682ff0669 0x9bc34b84d10d36 0x59424e84970f8e))) (q (q (w 0x3d420482c505c2 0x1d941e648778142 0x127243cc2b70ecb 0x284204887b84d2) (w 0x21fe2e6851090fb 0x9c43e545318a62 0xb1409b82ff093a 0x21f405084090096)) (q (w 0x19b427286748f97 0x220e138849c9103 0x25a442c0a10812 0x1942f08097824e) (w 0x13943508809009e 0x83c3bd8496910f 0xd2417088870d46 0x62444081eb06aa)))) (q (q (q (w 0xb8409b8165110a 0x21f443b80a10812 0x12c16287cb060e 0x19404b85f08ef7) (w 0x1a0c0f58809009e 0x134437188850312 0x284170813702ca 0xc1c1aa834910fa)) (q (w 0x1dec24b804b058a 0x1f5204bc4090f96 0x127413881890382 0x10240258137012e) (w 0x124a04bc87d0142 0x1272050c28104fe 0x1de4123427f84de 0x98c24c4281856e))) (q (q (w 0x1dee04b86fc8ef3 0x1dea3e5c7eb032d 0xe323bdc7fd09a2 0x17342c847d586fe) (w 0x21de24083dc8ffb 0x145c080487d8452 0x65a440c067032e 0x11fc1fe488580ce)) (q (w 0x8ca444c39b110f 0x754258848b03a6 0x222e22684b883ab 0x173a2e5c7fd0b95) (w 0xf4c20847fd8b86 0x20ec425488d882e 0xe0c1d2483b8432 0xdfc1d2488f81d6))))) (q (q (q (q (w 0x224e211849c9123 0x6e410d81610465 0x1240258258912b 0x27401686ce912f) (w 0x226610c8235103e 0x1e5244dc35308cd 0x1e0c1fe4795858a 0xf4c207489d88e2)) (q (w 0x228620e849c913f 0x11c4451c5c30b69 0x7b40c648a58b3e 0x229e24887ad04ae) (w 0xffa454c5b108e9 0x1c9c23848a5914a 0x22b623c83fc9157 0x12c2457c0bd046d))) (q (q (w 0x1ff42cf48b1887e 0x22ce2bc83968ffb 0x166a2d0c5b90b41 0x102412c459b90fe) (w 0x16e42ca487f874a 0x444013810c8b2b 0x22d620b849c8b73 0x157a45bc0bd0469)) (q (w 0x10c208455f9146 0x22e605e838c9147 0xc5a45dc48f0465 0xdfc45c436f86de) (w 0x9ee13d8004917b 0x17c245fc18704b1 0xab415348c1840e 0x230e0ae8236854f)))) (q (q (q (w 0xab426481ef04a9 0x7b412c42ad894e 0x12fa462c2190e46 0xf441ff47778eee) (w 0x594149825a918f 0x11c2465c4bf1193 0x112c26748cd889a 0x152e2a6854a919f)) (q (w 0x234617383d10801 0x124a045c08b06b5 0x11c12a409f813e 0x234e3fe84be86b7) (w 0xada2cfc5c30b3d 0x3743af45c38a96 0xaa426548d58432 0x62a46bc4ab038e))) (q (q (w 0x4e4111418b826e 0xc2e162830a8447 0x118a232c43908c9 0xb1418244638872) (w 0xc261628308860b 0xc1a1eac2c907a9 0xb0c16f4307858a 0x62609b818885bf)) (q (w 0x119a0c6c1370319 0x10dc22444678872 0x58609a81608893 0x58a0afc13502bd) (w 0x98446a4163826a 0x226e21c889a91ab 0x5d2222c42f0889 0x4bc0bc4175825e)))))) (q (q (q (q (q (w 0x5de097817682f3 0xbba16ac2bb05a9 0xaf417842ef857a 0xb4e15d82d285e3) (w 0x53222cc43108b1 0x4b40a7414d825a 0x20ee131883a829f 0x225246cc2670f09)) (q (w 0xeec1a141c38386 0x1dfe107877e8687 0x1226fc4df0009 0x14740d9400589ba) (w 0x147628f81b289bb 0xcba0d9c5230365 0x15a4197451f8ace 0x159e2b6832e8a47))) (q (q (w 0xd1a197c56f065d 0x15fc1d543478ae2 0x12162df84848757 0xeaa1a3c5cd068d) (w 0x163427743ab8b9a 0x13fe2c684fe89df 0x1372278c54d09e1 0x171428f44dd8b8a)) (q (w 0x14762e3851c8a3f 0x1422291c5c70a45 0x170428645098b82 0x15362e085508a1b) (w 0x122a8c5c10aad 0x16b40d940058b5a 0x140e2c085028367 0x137a2a9c5810aa5)))) (q (q (q (w 0x16042b344df8b02 0xcc619880188aaf 0x62163c2c70031 0x190c00c42c38586) (w 0x15a636580188acf 0x6215cc2b90031 0xb2400c42c5858a 0x15b633880188593)) (q (w 0x622b7c6c10031 0x1b4c00c45718d6a 0x160635c80188aff 0x622c6c69f0031) (w 0x180400c45ad8d8a 0x170635e80188b7f 0x622e2c6890031 0x188400c45c78bca))) (q (q (w 0x5e00b83348033 0xcd22e6c6470669 0x4c19a400d801a 0xcd633085cc8027) (w 0x159a1eac13b07a9 0x197c2b445678256 0xae632282b88ad3 0x15b2164c13b0591)) (q (w 0x195c2b7456d8c6e 0x15c632585708adf 0x16022bfc6690afd 0x18fc2c645818c9e) (w 0x16b632d85ac8b1b 0x17022dfc5f70b7d 0x18ec2e245c18ca6 0x171e2ed85c68b8b))))) (q (q (q (q (w 0x21f200cc6170031 0x5c36745cd828a 0x176e389800d0026 0x179607080d70585) (w 0x18062ea853b0485 0x188622688cb118d 0x58e0d581d302c5 0x1a4a0e9c48b0469)) (q (w 0x2042245c68b05ce 0xe641ce837b05d2 0x191e22686928c87 0xf6a338c155046d) (w 0x1fac23b46898596 0x18c1b881990d3f 0x30c1d246b5840e 0xbe441386e08d73))) (q (q (w 0xb411946bd85c2 0x70e0e1821b0d83 0xc5a362c36b062d 0x146c0cc46cb9052) (w 0x1b2c419858f07b2 0xdac03382050fba 0x1b4e0eb84488d97 0x1fae0b4816f0a5d)) (q (w 0x8d2414c4a70995 0x20420e1c21b0386 0x5b41ff487d818a 0x149244ac3d1089a) (w 0x8fc14f81930282 0xec43d548cb8542 0xd8c1b4832e8f57 0xedc220832e91b7)))) (q (q (q (w 0x1eac46d83cb08ee 0x31413d84df1196 0x40407d805d00a6 0x2376220846e9197) (w 0x231a46fc0ab0201 0x8fc0cb48e182da 0xeb4263423f81fe 0x12dc1e548e38896)) (q (w 0x10c423848e588ea 0x4b40c948e7885e 0x140411f48e9825e 0x16f4472423f8a36) (w 0x1427a48eb8b1e 0x169c22240d381a6 0x14c13d44f58aae 0x114c19745a780ba))) (q (q (w 0x23b623b84750882 0x9ec10a80c50485 0x5040b581670a4e 0x23be0cc8197028e) (w 0x23c606282170485 0x23be47885a711dd 0x20a2479c3b1078d 0x6cc29e48f58782)) (q (w 0x236c47642918522 0x13ca29ec8ef0f56 0x23cc46d4005800a 0x17446580a704f6) (w 0xc416f44f380a6 0x23de1e083a091db 0x23e606280a701f5 0x136611f84d90a41)))))))) (q (q (q (q (q (q (q (w 0xa3415b82950532 0x23e428d88e90a96 0x5b420048fb8a02 0x23fe17b832491fb) (w 0x110c23884b7078d 0x198c150829f0a4e 0x146c47744b78e22 0x32440849018a76)) (q (w 0x232c27980ab01fe 0x23bc29c84ff11f2 0x17541b483630ad6 0x13ce47988db1202) (w 0xe941d680c30e7d 0x225438682f90742 0x175427985110e62 0x1b8433189010b4a))) (q (q (w 0x1c4447988db06d6 0x23cc46d84b70d9a 0x12de1bf86cd0e22 0xe84481c3bf0bb5) (w 0x1ea444a870d05f2 0x169a482c37f0b06 0x2404280823f11f2 0x23cc25b88db0b7a)) (q (w 0x198c1b586e1120a 0xe8225bc6cd0e22 0x24042b285a78d7a 0xf2c472832f075a) (w 0x1b34388866311e6 0x1c1423b844106fe 0x11d4226870d08a6 0x136614f84d88d7b)))) (q (q (q (w 0x13643d58901065d 0x160c280874711f2 0x115422986bd0b1e 0x11dc23a84430882) (w 0x1c1436687110cc6 0x1c341d685a689b3 0x1f442c588950796 0x16c42da85bb0f52)) (q (w 0xdfc38284b709b2 0x1caa25bc7190c62 0xdfc2ed84d985e6 0x1b3438888fa8b4f) (w 0x23962c783cc8d7b 0x1b841b586310d7a 0xe8a25bc4b70b4e 0x23e607886bd9206))) (q (q (w 0x23e2480c3ad078d 0x1bbc25b86af06fe 0x23e605384de896f 0x24161e8844d07f9) (w 0x241e0cc83d908ed 0x15fa484c47d0481 0x242e38b800d0026 0x2436217843108dd)) (q (w 0x4b409983dd0ca9 0x21f6064887c921f 0x244631182f90c55 0x1cfa3b9c0ef0ee5) (w 0x160c29d873f8e8e 0x81425b49138b1e 0x1e7e077879e896f 0x1b3a48ac3bf074d))))) (q (q (q (q (w 0x9d248bc0e901de 0x246611d82390432 0xe8248dc0f10749 0x9ec2aa491d85f2) (w 0xabc414455585a6 0x248607887c4923f 0x1002491c43307b9 0x77412349258902)) (q (w 0x4b40ca492783be 0x140584929825e 0xee01d8400800b 0x2c60f081dd118d) (w 0x97201dc0390075 0x10c425c41e181e2 0x112c470492b886a 0x24be17c840c925b))) (q (q (w 0x12491c42f1245 0xc416149318136 0x24d601181949267 0x3400b80130add) (w 0x51c02e8198926f 0x24ee1bf876a9273 0x24f608085170331 0xe9a499c1351265)) (q (w 0x24fe06182e1075a 0x9724a0c4a30975 0xb124a1c0c302ca 0x15442b54945802e) (w 0x25261ae832a928f 0x14924a5c72101fd 0x16024a6c1f703fa 0x1bb400b800d0026)))) (q (q (q (w 0xf2c3ed8316929f 0xa8e29f82a292a3 0x1f4e15b87d3032d 0x254e17d80f30749) (w 0xea6170837f0751 0x12fa08ec3370239 0x1ddc15b43378e8e 0x1cfe398873e8eef)) (q (w 0x65a4aac58b0799 0x158418b49578b36 0xd04200495989fa 0x256e0b683d111c2) (w 0xbba48ec37f1239 0xb7c1c6495d8ab2 0x2600480b712bf 0x98c40f883b02c1))) (q (q (w 0x258e165831292c3 0xb7a43ac8750719 0x259e1c68965801a 0x155a4b4c53b0b49) (w 0x15aa4b5c3b70762 0x14424b6c3b70762 0x5c485477d8efa 0xcdc2c1490b8e2e)) (q (w 0x21d61bf8874866f 0x214e398874710a5 0x259a4b7c2e10d71 0x175425f4971817e) (w 0x25d61e086d092e7 0xf440b689570801 0xbfc4b8857092af 0xe8c1d0842d01e6)))))) (q (q (q (q (q (w 0x1b7c1bf849d0012 0x13443b8497184c6 0x25c64b886a092ef 0x209a4bcc18f00ce) (w 0x30c07f84fd0ac2 0xdfc1d083a305c2 0x145e28b80fe92f7 0x594061897d832e)) (q (w 0x25fe10c82550e46 0x25c60c7897b12e1 0x59427d880d04b1 0x203615b87d30a8a) (w 0x864131897f0526 0x25c24bfc6a1040a 0xe324b8c4b712f2 0x15c405f87e71266))) (q (q (w 0x24216887f01e6 0x98c10c837f093a 0x25e60c780670d42 0x21d643a82cb12a1) (w 0x2fc3f3498186d6 0x25e44c0897e9307 0x25c625b8971075a 0xf440b685a50801)) (q (w 0xbfc40e86db11f6 0x63c1d082e10f86 0x81435986df0dba 0x20761bf80670db2) (w 0x1fa42db858b1195 0x1524052874709f6 0x259c2a085450a8e 0x63c3df83bf102a)))) (q (q (q (w 0x1b7c36e8649047a 0x19c36c82050d66 0x1f0a40ec81d06fe 0xb844ab86db05fe) (w 0x1b7c36c837f0742 0x24c23e1c81d040a 0x1b7432483cd09e6 0x3fc08089390d66)) (q (w 0x13ec3f485b70b16 0x15142a3854902d6 0x1efc14d88150fa6 0x89436c82050f86) (w 0x13ce40e823d031e 0x25ea11fc23f056d 0x1efe4b884f3103a 0x163c11fc54b047d))) (q (q (w 0x21d23e1c2050796 0x13cc3df836b075a 0x8ca279c971103a 0xf2a3dfc139026a) (w 0x207608088158e42 0xe9243ac4910469 0x23ee07788cb8606 0x24c617982fb1289)) (q (w 0xf224a2c0130585 0x236c23a43c99062 0x25e61bf874892e3 0xe82431c2cb10c5) (w 0x25fe179897b877e 0xdfc07489310749 0x1e7c2c6498192f2 0x1ab41bf89791302))))) (q (q (q (q (w 0x1b4195463f8c7e 0x1cfc2a087fe930b 0x30c074857f0536 0x261e1d083a5075a) (w 0x1f224c4c3350589 0x5410e89810876 0x25fc3cf89871312 0x1cfa4c0c37f12f2)) (q (w 0x7bc0c4473f8536 0x21320c4c411081a 0x10ec1ea484d89f6 0xcac015832287ab) (w 0x26062688980930f 0x150415b498b8c7e 0x263e14d873f131b 0x12dc27982631315))) (q (q (w 0x1edc3c982c49323 0x262c3cf80f1074a 0x12dc4bc837f1322 0x5b414047b789e6) (w 0x264605b838c9317 0x1eda4c9c16d0fa5 0x1ede27984b71302 0x2512360c6c10469)) (q (w 0x8b44bb838d086e 0x129c2498139043a 0x125c20e83d50936 0xc644c882c4845b) (w 0xc664bc837f05f6 0xdfc4bc84d90459 0x13660f88464845b 0x13cc25b87b70459)))) (q (q (q (w 0x126c131863e845b 0x18fe27984b70f6e 0x1f141d080e91311 0x1e7e1bf879f12fe) (w 0xcd44c783190d71 0x25fc3cf83ad1216 0x18fc1bf8979040a 0x13cc3db8497045a)) (q (w 0xe0c163422d896e 0xf1c3a884b88633 0x18fe077857e89e7 0x1b5235cc755096d) (w 0x1e7e11686e70d96 0x258425881d71095 0x15123dbc4d1094e 0xadc46389458b3e))) (q (q (w 0x136c12c829302ca 0x16024b0c2630432 0x258407680e71076 0x10743748205089a) (w 0x1edc378879f0dce 0x1274116818f096e 0x12dc11686a304c6 0x1fa42db853c92c3)) (q (w 0x15142a387310e8e 0x1bc414d82b70a82 0x1adc32682050d72 0x258411686e70dd6) (w 0x229421f89768a7b 0x5b41e882050d73 0x1004477895c9303 0x14c39887a90fd2))))))) (q (q (q (q (q (q (w 0xadc3e985410a8a 0x112c227885f0526 0xf4410284d11302 0x251415b48ef82da) (w 0x23bc378829b112a 0x14f420e86e9040a 0x12dc3cf830d12c2 0x1b9c37586b70c9a)) (q (w 0xd3423344b7845a 0x1e7e05882b68a7b 0x23be290850d02ed 0x251614c81710481) (w 0x137c43e81730489 0x1aca4aec5250a42 0x258615e82bb0622 0x12cc206877b081d))) (q (q (w 0x1ec05c81128ef7 0x262624888b89303 0x228a4cac5b708e9 0x10408748a38082) (w 0x11ec1cc499784b2 0xf1c3a783989333 0x12c08f825a8e9f 0x266e1bf83a50746)) (q (w 0x11da4cec0750225 0x1c4163499f86e2 0x8241b888329343 0xe8c1a883089347) (w 0x269e1c189a5874a 0x49c4d4c0db0221 0xb941fe49ab80d2 0x113425f42e5889e)))) (q (q (q (w 0x11d441883cc935b 0xc41f68160935f 0x43401f811282c3 0x1c6c47183fc9363) (w 0x1e0c20149b385ce 0x103404b840e936b 0x105c1e983ee812f 0x2fc05b856c936f)) (q (w 0x8641ad84da9373 0x26ee023818c86b7 0xf1a4dec16504b5 0xf4c04b47f78fee) (w 0xd0c1a349bf882e 0x1d1c396845305c6 0xd1e3ad83fc8687 0x1d6c20049c1873a))) (q (q (w 0x270e3c0846e8eb7 0x222639687a91111 0x12ea4e2c55b0629 0x3cc44849c78ffa) (w 0x59407682589393 0x27361e883dc9397 0x273e1d783790e9d 0x274609781310481)) (q (w 0x124a4e9c0cd0735 0x87449949d587a6 0x3ea4ebc23b046a 0xa6c3a049d9815a) (w 0x134436889db876a 0xaf415f89d3019a 0xaec15e882a93bb 0x187a4efc5611057))))) (q (q (q (q (w 0xbd420649e18516 0xdfc3a249e388b6 0x5c00682b893cb 0xb0415d87f493cf) (w 0x27ae0eb815e93d3 0x27b616082bd11f9 0xca24f7c2d70719 0x164c1f049f185f2)) (q (w 0x27d6138878493e7 0x125a4fbc26f0d81 0xd441d249f98846 0x49c08549fb8746) (w 0x27f613782348217 0x125a4ffc4d11051 0x16541f04a01883a 0x27b43374a038a56))) (q (q (w 0xef41d14a058d86 0x282610182b6940f 0x113439b87fd07f9 0x19ba505c2c1057a) (w 0xa6c25d4a0d93d2 0x284620b8496941f 0xe8a509c37f0741 0xe9a50ac3a10092)) (q (w 0x2852180c0ef0602 0x234c1fe4a1586fe 0x1344368844d0536 0x4a50bc2c1057a) (w 0x11c19583a70696 0x11c1d24a198082 0xf6c393846e9437 0x1acc4ef88b28e4f)))) (q (q (q (w 0xafc15e88b3883a 0x1afc506868693bf 0x17fc4df827f04e2 0x1d0425f80cd0896) (w 0x13842c985d30536 0xed44ef849d0aea 0x14f419545758fde 0x131c26c84ca8e83)) (q (w 0x169429d87ce8997 0x101450ec47d141b 0xb0415e844d1416 0x274a202c29b02da) (w 0x126a505c2bf057a 0x21d445c4a1f84e2 0xca2511c0bd1443 0x4c4f34a2585fa))) (q (q (w 0xe044f749e78d92 0x80410288ee944f 0xe00186c70c82 0x1906107829b0485) (w 0x1272363c0b50571 0x158c4b048ef883e 0xff4515c5a31453 0x28be3e88544945b)) (q (w 0x20ae2b0882b0d75 0x1acc214841d1409 0x20ae34e85a11056 0x9bc2ff8a0b096d) (w 0x281624d86bb0d3a 0x16742c989e90d0e 0x19bc36186bf13da 0x1a74214841d0846)))))) (q (q (q (q (q (w 0x2812505c82b0af2 0x126a502c82b0af2 0x28ac4f64a3184de 0x281420b86c313db) (w 0x282c359836b0d3a 0xdac4f64a058d76 0x1a7435d8a0b0d66 0x1fd4514859693db)) (q (w 0x27b436184170d7e 0xb0415d8a050d0e 0x1aec50586b306d6 0x112c4ba87e093db) (w 0x1ea448283fd0da2 0xb0415e89610ab6 0x1aec50586b306d6 0x107c36184250d7e))) (q (q (w 0x26ca4bac9ed0cde 0x1b442ad87a9094e 0x25d435b87ef12c2 0x27b4337841f0d86) (w 0x15e450586b306d6 0xb0415f82bd1056 0x81423a482b8d76 0x20ae415849692eb)) (q (w 0x1b0a4d9ca170d85 0x9c433784050aea 0x17fc15f82bd093a 0x1a7441586bb13ba) (w 0x10144ef89b2880b 0x1a7441586bb076a 0x1c6c3978960880b 0x15d615f86b306d6)))) (q (q (q (w 0x101436884d11055 0x223450c8188880b 0x9b4337822d07a6 0x1adc17c86bb0d92) (w 0x14ec4b9422d883a 0x90c1e5846d0e5f 0xeb40618913131e 0x83c1bf891d0ed6)) (q (w 0xa6c35d822d0d0e 0x1a7441584d10da2 0x8b620286b71142 0x1042236c3830ed5) (w 0x107417c81891432 0x1cfc2c889e892e7 0xe8435f80c3075a 0x25cc24683d30ed6))) (q (q (w 0x27d413f866f0d0e 0xbe420e822d0bfe 0x1344368869d0d92 0x8b620286b71056) (w 0xdfc1d083ad142d 0x1a74415822d0d86 0x279a116c4050d6e 0x101435b822d05e6)) (q (w 0xaf42268a2c845b 0xc3e744058582 0x250423a847d03f6 0xe34e829b0976) (w 0xb0415d846b07b5 0x26ce1d683ca8d93 0x1afc364854b0fe1 0x16ec001844b137e))))) (q (q (q (q (w 0x14ec2ad87470ac6 0x25842ae85930aca 0x1acc1b584050d86 0x1b4434e822d0d76) (w 0x12fa001c82b09a2 0x2ec363422d8ea6 0x156e214874a880b 0x13922aec0df0f89)) (q (w 0xc36644e582da 0x1c41a583248007 0xe8234ec0e3074e 0x2ec08746c78612) (w 0x1d2e07287c48d93 0xfba415c21f04b1 0x12344b0c3f313d6 0x277e13486cc93bb))) (q (q (w 0x2d451349eb8006 0x27ac24e86cc93db 0x1b441da8574940b 0x265a505c4d10d76) (w 0x374453499781c2 0x19141c68491132e 0x282c35b4a178006 0x10c4cd81109433)) (q (w 0x28644cdc0e11392 0x285c05a80bb0572 0x108c36180030936 0x1b345028425116a) (w 0x285e3cb825c940b 0x281600189df1409 0x95250cc4d10935 0x27a43434a27855e)))) (q (q (q (w 0x27d42c9866f1446 0xaf448285750b3a 0x286436883b50d7e 0x22cc3614575940a) (w 0x286436883b50aea 0x1b3415f82bd093a 0x10122bac00313be 0xc1bf838d1336)) (q (w 0x1aec2ba86b713d6 0x16760c082588aeb 0xbe015802f021d 0xb7a459c2930b85) (w 0x59420086c3083a 0x266e2ba82c1057a 0xe8c1d2835113cd 0x278434349df86fe))) (q (q (w 0x1b0a4f0c0030432 0x1684200899b116a 0xafc15e87ef0af2 0xc134849d0582) (w 0x277c35b42c182ca 0x1aec2ba802f0582 0x1b341348a190da2 0x278412c42c18006)) (q (w 0xc36682690582 0x107c50586c28583 0x179416c80e50d6e 0x126c2ba86450582) (w 0x1b344f58003093a 0x49c03285e29337 0x27a42cb85630626 0x44c343899b0cde))))))))) (q (q (q (q (q (q (q (q (w 0x1acc4f586cd0fce 0xb7401582d90d7e 0x35c2f28933080a 0x191415e82c101c2) (w 0xae2ba80030576 0x442160c42310f5 0x14340bc4313810a 0x97c0ab87ec880b)) (q (w 0x165e03b83248aeb 0xc622f1c7430489 0xc661d383a30606 0x17960ab821b0465) (w 0x5d23f6c03102bd 0x24ce1fe840103ca 0x16fa045c3730115 0x183c0068013002e))) (q (q (w 0xe0405b80a29337 0x2786153885e93bf 0x1cc406687430485 0x37412d49e78e5a) (w 0xb401381a493d3 0x7cc1ac8464834b 0xa6c1da87b283e7 0x19341e084cc93d7)) (q (w 0x199c14980cd0896 0x1f3c4e88245118e 0x23a428887310f52 0x4bc20e8659040a) (w 0x49c08444cd8262 0x23a610288e893eb 0x113446385a50a36 0x107421486590c6a)))) (q (q (q (w 0x98c32a812f093a 0x282e0528798940b 0x28a61318a238202 0x28a427e84d71251) (w 0x60412a4a2980ce 0x12f444582930cb2 0xdac1e585830e8e 0x98c10c8a290c6a)) (q (w 0x224c5024a2b876a 0x167432c4a0584c6 0x1cb41cc871b0186 0x11ec1b583cb0b06) (w 0x8645148a2b0c6a 0x1922514c3b504c6 0x159a502ca29140a 0xd6c41d8235013a))) (q (q (w 0x28a6131821909b6 0x159a502ca05096d 0x86411a809d01da 0x1eda515c83b04c6) (w 0x197411982a702a2 0x28b613182190256 0x159c1ea827d013d 0x5440bf8181038e)) (q (w 0x27e10c865d0256 0x2f42fa8a050ca1 0x28ac12c809f0c6a 0x8d441d82330cce) (w 0x28b413182190556 0x56c15281c6813f 0x4ac1558233013e 0x28a413182190cba))))) (q (q (q (q (w 0x4ae131849a813f 0x192403385171251 0x3941d2427d8846 0x197605f86708acf) (w 0x227a04fc09f0cc5 0x1db41cc4671830a 0x227e03181008edb 0x8da494c44d07fd)) (q (w 0x133432a4a058922 0x9b424d44cd8846 0x28a60ad87328cab 0x65403384cd0c91) (w 0x334122853709ae 0x18d40968131025e 0x27c31e84970caa 0x4b451885f4825b))) (q (q (w 0x9f449f87c2825b 0x1924033836b1012 0x9bc2fa84b70846 0x125c096864d0936) (w 0x18f409786550c6a 0x27ba096c651013e 0x4b4331427d86fe 0x4b42688662825b)) (q (w 0x9b44748634825b 0x1f3c29b84d70cc6 0x27c31e8131025e 0x24a2266c12d0cce) (w 0x4bc3e785370b42 0x2742099c1330262 0x18d22fac29b0a6e 0xdac23a820511de)))) (q (q (q (w 0x17d42db88a10c92 0x17d604f863d0ca2 0xa6c098812f1079 0x243c235809f0c7a) (w 0x19442fa844b137e 0x166429d89d0825f 0x27c31e829b025e 0x133409986590cc6)) (q (w 0x27c31e812d0cce 0x4b646983fe813f 0xc1a097c4250939 0x1442098c40f06a6) (w 0x99c24e41338f76 0x13360ec8448860f 0x17d61da82e71005 0x27c31c828b0c29))) (q (q (w 0xeb415789fe813f 0x18d647582b68c2b 0x222a236c0d908d9 0xac2ff46398ffa) (w 0xd6e131835a8057 0x269a2ffc37f140d 0x10bc27a463d801e 0xd0e1dd834289eb)) (q (w 0xd0a004c3810011 0x1cc367434386c2 0xf443fa46498d02 0x27c05588f88c9b) (w 0x26c01d852e8ca3 0x64c11481df04ee 0x146c27587f3048a 0x27c0b6820f0a76)))))) (q (q (q (q (q (w 0x14bc0e581928a5f 0x64a0e5c16d0a36 0x5b405881e90efa 0x26c26f40b191c2) (w 0xf8412280250076 0x1e742c987310452 0xc10785130a22 0x5b40a283d1047a)) (q (w 0x74114403b813e 0xc10784eb0396 0xce416941cb847a 0xf841ee8021061e) (w 0xec0ca81cb0b32 0x5b420085250aa6 0x51410780b107a2 0xee04f88e10862))) (q (q (w 0x2c6252837d0909 0xce42b5854d05a5 0xdf4058855486fb 0xc3c19c81cd0076) (w 0x72c2cc83e107ba 0x10c44ad823d0006 0x65401b819311c2 0x27c1e8816d0802)) (q (w 0x72e0a582288163 0x5be0b780530329 0xc3e398872d0bc5 0xdf61bd80c70735) (w 0x280c114448585ce 0x14be41683fe894b 0xb7e01883ed05bd 0x3f22a6c2e707f9)))) (q (q (q (w 0x1c0c49b4553819a 0x178e25384928aab 0xe6a32ac0c70731 0x11041ed465985ce) (w 0x912331c47f059a 0x492333c8d112d2 0x85c12241198232 0x79422c4125819e)) (q (w 0x53e283814e8efb 0x176a283c0b91339 0xc1402647f58786 0x13062608492860b) (w 0x1732401c4d10fc1 0x73427a45cd8b26 0x222a0e6c46f08ea 0x10c1d3482d8ea6))) (q (q (w 0x110c3c7483d807e 0x27c1f083dd0672 0x165e16c85968673 0x234e25083b90971) (w 0x1faa474c55905e1 0x27c26a47eb813e 0x9ee04f827a89ab 0x137a408c09f1021)) (q (w 0x27c29244df813e 0x149e04f85268a4b 0x1372290c09f0a41 0x27c28e44dd813e) (w 0x6ce04f81b28a3b 0x34a321c09f0c85 0x27c3c740d3813e 0x23e604f894c8f1f))))) (q (q (q (q (w 0x12148c09f0521 0x27c43e4005813e 0x27e04f895c90fb 0xf6a487c425060d) (w 0x5da494c78f059a 0x149249bc4df0a1e 0x107c183493f89be 0x253613488a0860f)) (q (w 0x256e37381450ce9 0x25761e8844d0259 0x5d6290850d02e9 0x11d24cec36b0f5d) (w 0xed425f49a786d6 0x3400985c093a3 0xcba501c6f9002e 0x5141144a0784f6))) (q (q (w 0xa8e0d982a29457 0x15aa516c25f103d 0x230a519c3b3075e 0x133a51ac0b904c2) (w 0x9c1924a37854e 0x83c06682429473 0x10dc21e84b09477 0x8d44eb8988947b)) (q (w 0xbc24c4c0bd1362 0x44a4d8c56b0aa2 0x1fca51fc111013a 0x108c1f84a4182da) (w 0x28541bf86c69487 0xea61d484028d8f 0xea522c4810a99 0x1cc4520829f03a2)))) (q (q (q (w 0x164c1ee85110f52 0x291e1e881450a26 0x26ee12a89bb04ad 0x292635680f104b5) (w 0xc42525ca470325 0x1c7c12a4a4d85ce 0x65c0cc8165028a 0x293e066830e8e3f)) (q (w 0x23a2528c0cd0739 0xb8442a48e984f6 0x120c4e9485584ba 0x1fb41f74a53848a) (w 0x10dc0dd87ed87e2 0x11408c41bb8876 0x442022c00f0092 0x3344c74a5581ca))) (q (q (w 0x276c1ce498f876a 0x9844574a57876a 0x98445b48af8432 0x15743764a598432) (w 0x18be145862e94b7 0x1dba52ec7ad0745 0xf723b7c72d0e8e 0x25da0e7c1cf03a2)) (q (w 0x18bc34b4a5f886e 0x5b40a28a4a8c5f 0xbbc13d85589497 0x249649282408ab3) (w 0x16f2530c2630c5d 0x29222e1c9a70b86 0x662524c2930536 0x12c50d4a6380ce))))))) (q (q (q (q (q (q (w 0x299629385ae9437 0x126a025c04b0611 0x10dc1f84a6784d2 0x166c4634a698876) (w 0x292c3814a6b8af6 0x19fc0dd8697040a 0x9a4138826f0d5a 0x1c2c2688717093a)) (q (w 0x10e424b86f9012e 0x1ea42a641bb8876 0xf2c416858308f2 0x29b61da844d06d6) (w 0x276c3a18601097d 0x18061da80cd0536 0x11343008a610d59 0x10ec21c80970e16))) (q (q (w 0x6ec30784d10e2e 0x298624e84970df2 0x8ac33f8a69096d 0x6ec30786f904da) (w 0x2984376837f0926 0x18bc24e843b087a 0x24cc26f850e8377 0x1d0c1fd87e4887b)) (q (w 0x18041da89db14ae 0x1e32317c0cd0536 0xeb4363474386d6 0xdac1da83c48d8f) (w 0x12fc0b28a48878b 0x1f963d48747118e 0xccc36383cb0b06 0xdac22684250e06)))) (q (q (q (w 0x1c5c37c8a6d0dda 0x1c2c21486df1432 0x19fe0dd867f083e 0xc2444b82b30089) (w 0x37c1d183a70922 0xccc0e281c1075a 0x30c31086ac808b 0x1ea43a3874f112a)) (q (w 0xf1c279858308f6 0x286438b83b5089a 0x1074385867f0dda 0xc260dd84230e06) (w 0x292452e83ad0eed 0x29ac356816501e2 0x1c0c25b86971496 0x1f942b94621871e))) (q (q (w 0x286438b844d0e06 0x6ec211841d0e16 0x23c08c46c78612 0x229c2dc82b3024e) (w 0x1dcc1d18383058e 0x183c36383ad01be 0x286438b844d0c42 0x7140e086610612)) (q (w 0x19fc102818f0666 0x6ec20e870b0846 0x70614989e8811f 0x200c14983ad0f35) (w 0x81421c84d110be 0x23c36f867f06d6 0x23ac28d871e838b 0xed4356879b0526))))) (q (q (q (q (w 0x19c1b58205131e 0x146c2a386348567 0xacc25b430989ae 0x6641eb81450d2e) (w 0x1b7c033836b0612 0x157c4d342b3840a 0x1c2c165844d062e 0xacc381841707ea)) (q (w 0x1c5c1848199027a 0x10ec21b8067038a 0xdac33f82050376 0x21ca0e2c08f0dbe) (w 0x37412d84db02ca 0x19fc149829b0d5a 0x297c38b81c50c1e 0xeb41da8a5a8567))) (q (q (w 0x183c38182b30f36 0x297c38b8309038a 0x81404786df06d6 0x1143b442b38cfe) (w 0x113437689a70b76 0x19fc102870b14da 0x183c04786df06d6 0x11652f8717038a)) (q (w 0x6ec02284170565 0x110c220878e808b 0x11602286f8811f 0x15320e2c5771115) (w 0x7142e7847f0b3e 0x716173844d1116 0x6ec02284951479 0x6ee14d8992808b)))) (q (q (q (w 0x27a159c80b0fb9 0xed452843098152 0xcce1b283cc862f 0x137a1b2c2971281) (w 0x9ea21bc10100ba 0x204221cc0c70196 0x236c1e5443b80ba 0x157e1668310892b)) (q (w 0x33401b803514a5 0x15de28e850a806f 0xa5c292460f82ee 0x1143894621853a) (w 0x18d64568736808b 0x5942014661889a 0x11e41ff440384b6 0x1a5e226888b0cff))) (q (q (w 0x1ab60f181e907fd 0x14920b5c16b09bd 0x6620a0c5570282 0x8140cb46c780c6) (w 0x101620285208dbf 0x1bb634b88c91359 0x66237cc01d1269 0xfd2011c01d0046)) (q (w 0x2240264703888e 0x7fc0fc85208e17 0x48c1ac84ce83ff 0x4e409b82548247) (w 0xbc60b682f08e27 0xa9a0e3c045038d 0x11446b42a7808a 0x36022800c8e2f)))))) (q (q (q (q (q (w 0x5a009c0450025 0x1144b34017808a 0x1f9602289648e3f 0x25ca405c0451261) (w 0x1144f04873808a 0x1160228a36914f 0x11bc22c81f908ed 0x235e00685c49193)) (q (w 0x64a498c0ed04b5 0x81423b493382d2 0x10160f18404926b 0x16324b2c2990a49) (w 0x235a4b3c00d002e 0x11c246bc0170026 0x5c2b649738b6e 0xac40e34993801a))) (q (q (w 0xa0c144852493c3 0x4e409a823693d3 0x28f609385d8946f 0x71a516c1571459) (w 0x62155c2ab054a 0x292600680170026 0x11643be82990fe5 0x264e00989928efb)) (q (w 0x11d24b3c01312cd 0x78c0bb4a4b88a2 0x24c60bf893094a3 0x294e07380ed0b81) (w 0x100a52bc4550975 0x75c0e344038526 0x18ec3f3866494b7 0x39c3674a5f826a)))) (q (q (q (w 0x4c42084a6181da 0x103a534c41f0263 0x20c423a4a6f9136 0x29ce06584de94e3) (w 0x1cca467c3ad119d 0x36c367415382a6 0x1d6c4e94a7581aa 0x29de06680fa8eb7)) (q (w 0x27161a182e31389 0x71a456c44d1159 0x7ac2f288bb0e66 0x16f20f5c1ab035e) (w 0x11244bb45e58a96 0x1cce42483c48893 0x7ae0ab87a703d5 0x71a3d2c4d10f49))) (q (q (w 0x8d411d821b02a2 0xd8c17588449093 0x5c41ff48bb8766 0x3542e2445188a2) (w 0x58e0b181ac94f3 0xada426c84d01fd 0x11842674a7b83f6 0x25664ac80fe88c3)) (q (w 0x14ec2d08a450485 0x291632c857d0af2 0x291253ec2f70025 0x27fc40182930896) (w 0x3f602a80fc94ff 0xca419683490615 0x2a0e22584129503 0x15fa542c2e71209))))) (q (q (q (q (w 0x1cd2543c0db01aa 0x6042ce825b0986 0x167629480fa8987 0x130a44bc8970589) (w 0x7d423a44c3883e 0x20e438d4a8986ba 0x11e41a3483986d6 0xd1e0e282e70e36)) (q (w 0xf32545c44d076a 0x35c12c4a8d86e2 0x4d409b81a6951f 0x2a463fe89ac834f) (w 0x11d2541c2e11505 0x82415b4a9386e2 0x8a4144814c952b 0xdc43b38a94829b))) (q (q (w 0x267e104899e8ecf 0x1dc24b2c29512c9 0x247c38c4a97888e 0x203a54cc3ad076a) (w 0x203e1b8820914e2 0x11ba1a3c44d068d 0x1ea405843c98792 0x2a7627083969537)) (q (w 0x48254fc5150331 0x48622f835706b2 0x1d1c1cc80c30dd9 0x1a9a1acc72d0f52) (w 0x2a6a550c6a10846 0xf742cc85910a36 0x2a6e10783d1028a 0x129c26483571051)))) (q (q (q (w 0xb840b2888c9547 0xac454b8716954b 0x11c20847179052 0x1ea43a38696808f) (w 0x29be53784108d2f 0x5c00680130ae1 0x21464288228954f 0x26f60c982ab1379)) (q (w 0x2782541c1651505 0xb9c27249e18552 0x1196232885e89cb 0x247a42fc8ab1399) (w 0x172c49148ab875a 0x37408845cb9256 0x146c2e44aa984d2 0x2ab626f89e89557))) (q (q (w 0x59c2e485310fe5 0xf0c55345318532 0x29043f189ac8fe7 0x125629384949483) (w 0x112c22689bf0d51 0x59c3c487f8955f 0xa6c10284df13d2 0x2ace55188d69563)) (q (w 0x3fa55ac2b70526 0x26fc3484ab780a6 0x19c40e4ab98896 0x119655184649577) (w 0x239a55ec36b1575 0x22a23c0c92b0f02 0x22a61b0834308a6 0x1b1255fc1fb13d1)))))))) (q (q (q (q (q (q (q (w 0x201600e8023100a 0xc4a51ac2191469 0xaf4474431384e2 0x130e13384c291d3) (w 0x26c2424ca371091 0x116c09049b1857a 0x23e217808e8243 0x2c21b0c3611389)) (q (w 0x248c19c40b1828a 0x154e03385528673 0x134415682af1375 0x64a4ddc21904c6) (w 0x1e0c46349c58fd2 0x25ca51bc16512ea 0x20824b9c547087e 0x26b409685d50902))) (q (q (w 0x22cc2c7412d889a 0x1b8c21187069043 0x114c22688e89583 0x285e0b28a169587) (w 0x22a200c9690801 0x462045c3c308b6 0x70c52d41198562 0x98415682330ee2)) (q (w 0xab63dd84f68387 0x21423b8ca6508b1 0x150c3ddc7470f3a 0x1eec28848518a82) (w 0x296e0a287bb8a26 0x138a0e1c2190385 0x1d6e066875b0902 0x14c42e4816b13d1)))) (q (q (q (w 0x59447c819082d7 0x3dc065825d09be 0x134438b41918186 0xf0c15884608e2f) (w 0x2996130879888c3 0xf4c20b845b0ef5 0x2b161d688028ef7 0x2492563c4550eed)) (q (w 0x15f42bc853b0b42 0x249633f87368af3 0x2b2615b89e70a81 0x13ec01bc03701fd) (w 0x15042a287310e5a 0x115c39789449597 0x1e8c37144578536 0x8040fd85268e5f))) (q (q (w 0x2b3e17e82c4959b 0x112c12e8293097d 0x30c2088413091e 0x1d1c3f7839905c2) (w 0x15fa568c3b50e5a 0x36c53c4ad381da 0x2b5638e869894f3 0x1cec07d4ad7892e)) (q (w 0x214642882b68e77 0x84c063859d0451 0x23e431088508b3b 0x23e60a282830512) (w 0x137c15e82bf0ec5 0x24f447c805300ba 0x5142ce82050b96 0xa744f448f9876a))))) (q (q (q (q (w 0x16744288ad989be 0x2b6e02e8053076a 0x2b1e3108ac70a49 0x31e1bd80c70e75) (w 0x4fc26f8283158d 0x814029805d15b6 0xf1a39dc3b5018e 0x2b762808adb8b1e)) (q (w 0xa245634adf876a 0x1cec0804ae18506 0x23e435f870115be 0x2afc57046bf873e) (w 0x2b8656e810095bf 0x1afe26886bf10dd 0x15ea2e6c79d0b99 0x1c72571c2b703c6))) (q (q (w 0x2b0c3b746bf8d7e 0xed415b87770a82 0x1884146861a8edf 0x14c02e84df0ede) (w 0x1a6c10286870d2a 0x1a6c1da80c715c2 0x1afc34c866b09a2 0x24f235fcad7061a)) (q (w 0x814561c067028a 0x1b6256bc6e30e0e 0x2b861da88f9157a 0x51449e828b1035) (w 0x22ac55d481b840a 0x2b9640d86d906d6 0x13443828ac30dc1 0x2b8456b820515ca)))) (q (q (q (w 0x17c26f8ade9587 0x140407d81010196 0x21ac06383cb0b1e 0x19f4337838f0d06) (w 0x2a8c4c94ae786d6 0x19cc57384d1055e 0x2b0e561868115cf 0x104c27e844b1329)) (q (w 0x2204170810102ca 0x814427806706d6 0x1afc561866b0d16 0x150c22085cc8d7f) (w 0xee41dd82b7065e 0x137c13d8adf0c42 0x81437b86bb0dfa 0x24f4029805d0512))) (q (q (w 0xeee10281450b3a 0x1bcc1dd87550df5 0xeee35f86770d1e 0x2b8456b84d115c9) (w 0x2b9a2cec71d083a 0x16762ce8681083a 0x1a2c159c0670565 0x167434c866b083a)) (q (w 0x107440d86f28b3b 0x167433b859d0df6 0xeee1dd859d0d1e 0x1dfa0bcc03502f1) (w 0x1d1c475822908d2 0x144428d879d0b9a 0x662234c1450a26 0x142c23485c902f2)))))) (q (q (q (q (q (w 0xa740d9851d0a7e 0x514141828910a2 0x17ca0d9c3b5040a 0xeec27444698516) (w 0x1e8c20e86a08777 0x23e449e86b100ce 0x9cc0a282050d4a 0x19b435386850bfa)) (q (w 0xfba1ddc3bb0d5e 0x142e16b8497095e 0x163c14488d30929 0xa7427b85010e8e) (w 0x1cec3bb8101052e 0xf4c2854495876a 0x2a94440451d882e 0x125229fc205109e))) (q (q (w 0x14fc4304495840a 0xb844b1459d8a3a 0x158444683f30d7f 0x24f427e8165027a) (w 0x105c1e981011102 0x147436b820500ce 0x176a2cec3bb0b3a 0x10641e9840d05ea)) (q (w 0x1c644f185da8e77 0x106439d844b092a 0x1cee366871107a6 0x1dfe280858f0fb9) (w 0x1bec39d82b30dc1 0x2b62159c3bb0b3a 0x40425f80cb00be 0x160c280874701f6)))) (q (q (q (w 0x21ac1e580c70b1e 0x19f4337838f0d06 0x16743bd89928b3b 0x25c339844b06d6) (w 0x1a0420b86770a16 0xace1dd83d30566 0x142c345853f0d1d 0xacc34c866b082e)) (q (w 0x184a159c3bb07a6 0xa4c1d683b513fe 0x152c2c582b70796 0x11d42de85bb0a7f) (w 0x26fc102836b0896 0x105c28586030c0e 0xf4c15986110bf2 0x29c41e542b38776))) (q (q (w 0x167639080fa8777 0x9622ddc27b11b5 0x1fba39dc139026e 0x23a215fc2bd057e) (w 0x6140e343418682 0x188455f82b68ef7 0x120416983e08fdf 0x206e2e682290882)) (q (w 0x21461e984190fad 0x220615983070e39 0xacc44083070d31 0xf162c783c48567) (w 0x11ba159c2b30f81 0x5643e647c186ce 0x1cd442a415987a6 0x12e4149844b0826))))) (q (q (q (q (w 0xed4568847b0e4a 0x149225cc7470e5a 0x1f02392c285051a 0x1cd6469832f0882) (w 0xa1e143828f0a49 0x190c1bc86630ad5 0x1cb41da83430732 0xf8601083e0851f)) (q (w 0x190e3f781b113d1 0xd9c2af47c189be 0x157e1ca83b90aae 0x24da385c06b0e15) (w 0x2a0c3b647ef86f6 0xaca42ac317061e 0xa843f7488194ee 0x1cb44f3830f0732))) (q (q (w 0xa86066823d0006 0x1bf42688aa31405 0xad404784728fdf 0xecc0a688db0efa) (w 0xf44e9839d06f2 0x142428681770002 0x1c5429385210b5e 0x83c122823d0006)) (q (w 0xa6414a80cd0c82 0x24044ff40019476 0x1c743f782890002 0x163c51d86410526) (w 0x1e74398872d0b6e 0x13e427b84fd0a02 0x63c06683f91102 0x1d1c42a40018566)))) (q (q (q (w 0x5361da80cd0e5a 0x13dc0a687550d35 0x1a6420f868f01f6 0x615980cd0002) (w 0x28ec32082930fdd 0x5de06684f70e62 0x5dc2a988a10dad 0x1dfc07d42b58cee)) (q (w 0x1d5c3414473819a 0x1fcc4ff45098ce6 0x105c20e8ad70a1b 0xa4c2398509093a) (w 0x13dc3988a3b0c82 0x1c7406682b501f6 0x4159823d04e6 0x11ce5008672856b))) (q (q (w 0x2ad2284ca010dad 0x1a6c27f84d10a92 0x814347898f01f6 0xad43358699019a) (w 0x28aa000c2b30002 0xf41ce42b389d6 0x154e20f8272856b 0x266a3bec58b078d)) (q (w 0x1fbe1d6880308b6 0x18c2000c00109d1 0x5c16147f3815a 0x215616e83350026) (w 0x2a405780530f81 0x23a60c084b89103 0x3fa3f9c7f30001 0x13dc440864314e6))))))) (q (q (q (q (q (q (w 0x190e05480af0a82 0x2a405780cb0f81 0x240625984d28f83 0x13c604984f10b1d) (w 0x1db403380530681 0x1c921a0c0ff073a 0x2ada4b1c73508aa 0x1fcc34c49958196)) (q (w 0x27ae06689ea93a7 0xc3c150803d062d 0x29c61da80cd0e5a 0x33418782b50541) (w 0x23a431342a18e5a 0xed42b942b58c3a 0x2b431382b511d3 0xad64e9841f0002))) (q (q (w 0x19c28bc5170331 0x89e113819894e7 0x2a0e07f84fd09ae 0x4552c0ad0c4d) (w 0x2a0e1028a82956b 0xd0427f85491102 0x1d1c49580a9015e 0x1cb41da839d057a)) (q (w 0x220605683f90c32 0xaec2c7854b0f81 0xed41b589510796 0x2b431180f781ee) (w 0x22041da87471256 0x1fa409f81908577 0x1dbc2a282970c42 0x2bc26f82050f82)))) (q (q (q (w 0x186415f80a90196 0x127425c824b049e 0x220415d830d083a 0x2b439687471256) (w 0x1a820c8c8e9076a 0x190c44080f71142 0xc355866d04e6 0xad44e980010322)) (q (w 0x102c4c740f7956a 0x1eca0c8c3b50c02 0xa6c32089db0fc6 0x33455a824b876a) (w 0x2ae43b640f781ee 0xed43438695051e 0x2b1a127c7470e5a 0x19ac102828d050a))) (q (q (w 0x93c06583070ca2 0xf2c2c285830b26 0xed4343869506d6 0xa3e347861b0156) (w 0x2b1c1a080cb0ca1 0xa14280872d0e8e 0xf1c2c78583051a 0x1a2c46c866b040a)) (q (w 0x186c05380ab051e 0xed4343869507f2 0x164c127428f8d1e 0xdac1e585850b06) (w 0x160c0c8424f876a 0x93c345841d029a 0x1a14066861b0156 0x44e9868f051e))))) (q (q (q (q (w 0x15449b40f781ee 0x78e0f18aac8323 0x89a127c0671505 0xe541e5428f8a36) (w 0xa3c2b2858f104e 0x19c1b58205049e 0x40568632849f 0x205407f42b581ee)) (q (w 0xafe1e188028577 0x2b4524434188b6 0x1fcc00082b50682 0x1a6c1a088d68003) (w 0xad607b800113a6 0x15c1ce80391011 0x9440242e985d2 0x34404d8ab0872b))) (q (q (w 0xac102824b072a 0x12e615a84e8872b 0x159610282090bb9 0x4a321c2e10e15) (w 0xa2c313476f869a 0x1f0613888ee8f67 0xea3f9c7b30d1d 0xa2c524403b8f52)) (q (w 0xaa41578222900b 0x13ac37c8a2a8553 0x2a6c4e685990a36 0x1be60b6820f028a) (w 0x33433348819162 0x1ac430986e3041e 0x1c1c2fa86088ccf 0xc222fac6a70db2)))) (q (q (q (w 0x28ec07d8289052a 0x15f402f853b0a02 0x334107839d0e52 0x210418a430985ce) (w 0x91423f8400862b 0x120c53f440189c6 0x5b42738401075a 0x120c20044e385ce)) (q (w 0x25a447044e78eb6 0x200c149844b048e 0x23422bec16d13fe 0x85449f472982da) (w 0x139e06684e6842b 0xb9c273475b82da 0xde4503484182da 0x22c632c848505ca))) (q (q (w 0x334056817701f5 0x125c1a0842c82ef 0x2b144f348d1943e 0x3fc37a84f708b6) (w 0x1edc35280cd09c6 0x19dc033828b0d1e 0x1a3c1368a1889c7 0x2a8c14984e302ee)) (q (w 0xb1a0bbca030c4e 0x120c32c4335866a 0x7de0fb82b689c7 0x187232cc7250532) (w 0x10da474c633123e 0x7da21bc651018e 0x234c2ab41f7853a 0x222c23d835891a7)))))) (q (q (q (q (q (w 0x71423d834686b3 0xd1e0c38254838b 0xf32495c2f70651 0x1a4084493f86d2) (w 0x18416886c480d3 0x10e602e84388213 0x208a46fc05d11bd 0x18416a495180ba)) (q (w 0xb561b588250622 0x232422c81b109e9 0x153c2d582d505ce 0x734218851f0a46) (w 0xdcc48541b186d6 0xb5610c85e2839b 0x1c9428fc29914f5 0xcb22d5c5570a47))) (q (q (w 0x209616b8085084e 0x2762464c93f0b55 0x109c0f549cd819a 0x11fc1c883fc83d7) (w 0xd663a383588723 0xf86411814b07c1 0x2b4a4e9c4270fad 0x841f149d981ce)) (q (w 0x2b3c1944021803e 0x56404289ed05ae 0xc2a1f1c851026a 0x209419483490026) (w 0x1822185c2d7010a 0x17e42fe860b0e52 0x137c39248258c06 0x157e2af872490a3)))) (q (q (q (w 0x184a503c6510e49 0x3b412e4a3b8f16 0x2a0e05f85be94f7 0x3ea32ac37b0ca9) (w 0x121421e4a9b940e 0xbb4444443d85ce 0xdc54d44858196 0x1b1e10386c6806f)) (q (w 0x2196328886509bd 0x1c1a53dc18714f5 0x1a6a37cc70f0df2 0x129c4404aad89ca) (w 0x1c3434c84e50e32 0x1bec37087050d02 0x19cc440868a956b 0x2ad255bc6db0db2))) (q (q (w 0x2aac2d24ab9892e 0x1a64394816d1557 0x1b8438286810e1a 0x21ac0e28682957f) (w 0x2b0e1c786770cf6 0x5b43838aab0e51 0x1bcc52385c89557 0x291e0b68aab09ca)) (q (w 0x33c0cc80611561 0x8143dd8aab81a2 0x51414d824b072a 0x1c2437f870f076a) (w 0x1eee0158a470dea 0x1eec3498aad0d1d 0xa6c52047bb9586 0x19cc34586e3076a))))) (q (q (q (q (w 0x1eec520c6db0dae 0x3d455c8abf09a2 0x1a8453686b08f77 0x21ec3aa86a50d52) (w 0x18aa3ddc7bb15aa 0x10b43dd4a478516 0x1a2c420866a8f77 0x1e8a556c6930bf6)) (q (w 0x2ad411e8273085a 0x115c1844ab18f76 0x19f42fc886b0d06 0x8f4001838f0cf6) (w 0x199c2fa4309841e 0x115e11e816d09ca 0x1c3c30580cd0495 0x181a184c30908ae))) (q (q (w 0xc2437a86771082 0x2adc24f862e8613 0x1b6c36b86030dc6 0x115e3dd8ab10612) (w 0x2afc26883091481 0x1eec55687bb08ae 0x1cb43d4843c8613 0xf2c02a805f0b06)) (q (w 0x22ac21ec2e70fbe 0x17e433683d106d6 0x1f7a22bc6790cde 0x127e03382e706d6) (w 0x127a2fac24f109d 0x1e8c13984691156 0x2b9222bc4570e3a 0x19ec354860b049e)))) (q (q (q (w 0xc243dd842d08ae 0x29b430944578f66 0x199e17385f5093f 0x1c3c305824f11f1) (w 0x199e56186670dfe 0x814542859b0331 0x181c0a280670b37 0x1bd437986770dfa)) (q (w 0x115e3dd84570cce 0x127e30884d1093d 0x2b0a333c5f50d01 0x127c33384d10bea) (w 0x199e22b87bb05ce 0x1344387824f0365 0x1c2437f867b0c16 0xc243dd86670e1a))) (q (q (w 0x166c37e41b388ae 0x181c0a2806709a2 0x1bd437986770df6 0x21843dd84570366) (w 0x1f7c30a869a8367 0x1a14033836b14da 0x1a3c345866b0916 0x6cc34c86930bf6)) (q (w 0x17e20d9c7bb0612 0x1aba127c6811462 0x4ac352430994b2 0x196409284de88af) (w 0x18402b854b0a76 0x5b439489570b4a 0x29b438c81c30d5e 0x1c4436682e7040a)))))))))) (q (q (q (q (w 0x18c434087050cca 0x1f7c54c86ae80af 0x15c30880670eb6 0xb9c37d868106d6) (w 0x169429f85a280af 0x181c412836b040a 0x6cc3bc8a31049e 0x25a412141c3885a)) (q (w 0xa4c1c8c4830722 0x200c4ff8a7f0896 0xdac0668845075a 0xb9c33b8ac30cda) (w 0x1d6c41a86a48907 0x1de40e1848300ce 0xb9c0d9842d00ae 0xc441ec893480af))) (q (q (w 0x146c2b185b10326 0x1ca42d285a30f52 0x1abc10282e702da 0xc5415789428387) (w 0x235430880671012 0x134c1b581c30432 0x6cc37d87050d02 0x181a0e1c05705ce)) (q (w 0x19c41a4311893e 0x157c07f43d985ce 0x152c280856303ee 0xd842d285a30c4e) (w 0x1bcc37e8a85038a 0x19c1ec86bb0dee 0x1344561827f0622 0x6cc02b842d0386)))) (q (q (q (w 0xb342a485aa80af 0x25641d983af09fe 0x1aa406687c301fe 0x19c216877906d6) (w 0x6cc518862b0c16 0x1bd438486c30e1a 0x70e02b867b0dfe 0x294188c2630f31)) (q (w 0x182c4c78abb0d52 0xed413f836b040a 0x70c268870f085a 0x15c38686f50cf6) (w 0x276c4cc40578366 0x70e1da80cd0c5e 0x2a6a1b0ca0b1039 0x2b24187829909ee))) (q (w 0xbb4371857d075a 0x5b4066875b0386 0x10b43bc86a1040a 0x6cc51886230c06) (w 0x1acc36e86d70dc2 0x15c33986db0db2 0x61f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523206493555462152217),(1,1491011),(2,19949194611137382822494212),(4,125357748822163),(6,1687685),(9,1687687),(11,1687699),(12,80273342496796),(16,1603340847749865477),(17,1333091880732368901),(21,548888),(23,887310291930628229),(27,465557791212017642115339499372938180894742),(29,1022569606016082725675769102377),(34,77078245444448234050519202),(35,8560329705973257265287),(37,1035941177416278183),(43,8486529204583871995977),(52,55616491349509745386070151),(69,9408879922918737887377),(71,32946955232168386186657838),(75,9187550532977523703905),(79,3456759802610970293228846808983953707041439748),(80,124258908332187),(81,7748447747163028619411),(88,7261835529744121302002566739337220),(99,423386195406520339),(105,25994340335139282386731012),(123,8523206493558146785305),(126,10330505457795518857223),(132,12101519029247043510277),(133,905307647808536721),(140,77077212192567084954304654),(142,10478115467769986367508),(144,8818584112558756855958),(145,77078245372382394145046678),(146,1396163716931960851),(149,140754199961781),(150,4685936917165052977190),(151,136904567095465),(152,70126220951341722898841734),(153,1337599329254555670),(160,17614319690372888063741565640026431525),(166,1022608598670229528097451335705),(167,14315123789751604518916),(169,1044961022799356073),(172,1044962122512277637),(175,810742502202318980),(176,1049447026616762533),(177,574473093789347041394067308676),(181,6003855716497035109320900632264708),(183,10920936384940078211079),(186,262460819745340580137078677510),(187,5192928283218907591172370446344217),(188,10847144912193109417993),(196,70126220951332925597876358),(197,1035927981531660455),(198,1035923583082487942),(200,16949137725580733259975432717446750212),(210,6789194545579406041221),(211,1044936280432255139),(216,4103783587932404344066997937319498791137067049),(217,8486529204584677965911),(221,4685936895723636596744),(224,828762947891437631),(225,4685936918815998140441),(226,572013783833829449),(227,102266259734690),(229,11363649242107861958661),(230,1144029217807278206),(231,195719848542253),(233,138001058799764),(234,1153022671824756909),(240,968378385771675814),(241,262463237929052725169335877636),(245,8449514110451293954184),(249,16040902799),(251,175930383654953),(255,1783483730447704105),(266,2150098842696874529921138170052612),(273,837769598330101906),(275,10920711208807335895048),(278,4685968444013859700798),(287,15975128092203007811592),(293,4685909891718528278550),(295,1153021021683777560),(309,101715093651496),(317,1842008532686258180),(318,125908511432852),(319,136904768397465),(320,279253416688271382),(323,1819512527131099165),(327,15975119085003753037832),(328,3910970980995202121756),(336,8376949633909195151582347344945156),(337,38085074311363111413989420),(339,1148522920622260386),(340,1148522920420991122),(341,105015642783906),(342,1265541735216627734),(345,15975335260535250034708),(346,1040430480170344473),(348,80273342496835),(349,3579091732646768853000),(351,140204444598479),(352,1121522214787014809),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(361,1459208065542299652),(362,1148542163887775925),(367,128106528022693),(370,1612345298024783945),(372,103366736668787292718309383),(375,12027664488512367419398),(376,807160482324201356930176049158),(384,122060220784775),(386,4665484109443757495728421985124487),(387,136904701305001),(388,136351589802038),(389,70126184071364374428983449),(391,9445768919011334357079),(392,136901480063124),(393,9187383865151929393302),(394,2951807853050911178760),(395,103367843486942513972305945),(396,8523395679379461947524),(407,15053020595190753755202),(408,932334193106534532),(409,193520556679241),(410,950372780871827588),(411,1589840494832894014),(412,7220787912409933663549492291813412),(416,140204444541135),(417,1860056470931497033),(418,7933005284632488460420),(419,8523251547150365376647),(428,124828380101258145113555031),(429,1121500773102297223),(432,455617249491425565976748564488),(434,210015244632123),(439,1477220814515478536),(446,1540278906014343187),(456,272377941987911969985345806358),(458,21103644608690191010825628886476455957),(463,17046683701),(468,108207052178234428816678950),(469,15237560095721782919194),(477,495449291633590320),(482,1945624864522690633),(484,495455339148984400),(490,15436906723),(492,3800466176181677662233),(496,107604728577300715888910341),(497,8560329707622726181017),(512,31133049903827740552118294),(513,886420685468218481171663208511),(514,262474118261451783078127394822),(517,1585328098240086065),(539,8215069164313893126325308689162246),(540,123615875086324775648419849),(541,119988322751631005075972102),(542,140212620182001502745039476981979731525657),(546,1639370194458083372),(548,140204444516524),(552,1612345298024587311),(555,1153058405951995958),(556,13503584176538181550126),(560,140204511453359),(561,139654017630382),(562,1153061707775983790),(563,139654017433774),(564,10200981528),(566,1040449724912705683),(569,9445854489051373568040),(578,15237506057473787895815),(581,8486403092793753395252),(586,21103725760614549155751579856371130388),(594,30528992813381748808515604),(597,1148555905367113890),(603,8412530502476195242009),(604,127005673848919),(608,9482775003198496850098),(609,77682892871240829436764310),(613,9445881521098660233422),(614,15906668685),(618,1751936540138848260),(619,3481897),(620,131407076245695),(621,1121500773102297238),(622,1751958533056086060),(623,1823994134176776196),(624,3514711),(625,12618036865012607639574),(626,38387195238940657974698025),(627,3800421130838347137049),(628,12080840728),(629,3547445),(630,1860056471401062438),(631,3514641),(632,13023761630398553096200),(633,572024230268117086),(634,32946918338680239438708780),(637,3449113),(639,3514649),(640,3547417),(641,3318043),(642,3416349),(643,6789217058628868120709),(644,1153058409307439176),(645,1121523865933856969),(646,1148554807600463944),(650,2892073),(651,1771072098453726347272),(653,3547433),(654,136904701681865),(655,21475287087),(656,1783483730447679532),(657,1819630178432114717),(658,1819512527466643500),(659,1842030525603495980),(660,2531609),(663,108210298332287599078989862),(664,454893802491338793),(666,3449143),(669,3547447),(670,139654017458350),(677,3547457),(678,13208364209366475923529),(680,3252551),(681,75264229494182245739954328),(682,15302508644),(683,14942340130748496445506),(684,212949263467218831024366600196),(685,136902688022697),(686,14899929241),(688,3481929),(690,11275468849),(691,968389381894627481),(692,80273342496875),(693,14610298737421724516418),(694,756685010740740136),(695,1026900988382969956),(696,900800198816596040),(697,27649646686),(698,1031424932129874068),(699,1328620168083259436),(700,12654930343813439741990),(701,10920927384338698674214),(702,631424683858633245882367418390),(703,1143994578694602878),(704,963850593599782998),(709,3514721),(710,819735405523927094),(713,3416421),(714,3481957),(715,936859236700397701),(718,194065480204308),(719,3449191),(720,3481959),(723,140204377301193),(725,792313664997628419433094897693),(726,1035908187637710950),(731,3481969),(732,828750302635278469),(733,262472608100405034158728986628),(735,684627416702812184),(736,80273342496864),(737,495449290224156720),(738,810728206269186100),(739,657604719426961424),(740,1333121018595975206),(741,572015983326904356),(742,15385071001762416369684),(749,2031822),(753,140202900865202),(754,3023169),(762,29319661187924842210730009),(767,140202162643094),(768,4685968444013389733913),(775,262474118076930293647676858374),(784,1819524075560099884),(794,115465624213971494951764030),(796,1616862093402497118),(798,1035946125218201747),(799,9371914346387263750270),(800,1396185707164639254),(801,6235747176925075923015),(803,1035926878865449012),(804,9150490364358582894632),(806,13134545706772720951337),(808,14942159953224739758086),(810,1540282755445891091),(812,14906410421715883859997),(814,828761849185247365),(816,14094924830806597222462),(817,1603336998251765833),(824,8781695141208258961583),(831,1612356293946564646),(836,1603389776487817314),(843,1860056472005361702),(846,64987400661665223802036359),(847,163284725137456),(854,1612345298024652847),(858,3984933591627522580497),(860,77078207974433907680870438),(862,136353871970454),(863,1477290092405530632),(864,101167217918085),(866,1477234008990973960),(867,1333088032106160145),(868,828746454143139973),(869,454916893577650201),(871,136349240836228),(873,15906668709),(879,162730472685576),(886,945894395664112099662886658142),(892,628943061603883831368224251945),(897,1031448572636536996),(901,7305671852795540676743),(905,104465954168995),(907,1148554809546883234),(909,12618036868861838114889),(910,2031669),(911,1026936177587454100),(912,2892057),(913,855785096552554646),(914,222108462727197),(915,4058770140507771895876),(916,108202661339699891323461673),(917,1148536116574019782),(918,3383639),(919,9187523493784418500680),(920,3383607),(921,4685909891720340381766),(922,555404300916011506268322922775512043036738),(923,1720444884832018494),(924,1153061708313116883),(925,101167352012950),(926,1396183508611162134),(927,1860056471401062422),(928,76775608134141813517041800),(929,226505905651785),(930,140202162667673),(931,3383679),(932,115462211281029),(933,122060220588185),(934,1612349146651205702),(935,436900846740586518),(936,3137889),(937,210562987049040),(938,17114800360),(939,140204444541129),(940,69276078440520),(941,3800421130838347161625),(942,1148519072331514006),(943,1148519072331612310),(944,1049422282772512792),(945,436900846740586566),(946,21542740048),(947,53332622688273),(948,235851754487888),(949,1040449725517078678),(950,115465033918161135642271766),(951,16040730759),(952,311994441502579288907440308268),(953,122060220735623),(954,1720444884831944759),(955,572017632124321840),(956,1153058409375260853),(957,8523233532201361793186),(958,28790497374),(959,18858385481),(960,69826169782320),(961,3023207),(962,136902688047273),(963,136349710721076),(964,20871364656),(965,1143998427991883828),(966,226505905651792),(967,262470492037476332793191841836),(968,6789226075724801294471),(969,12349513875),(970,896315842521899142),(971,21476401200),(972,101167352160404),(973,436900846270660656),(974,3416373),(975,13209309965288424849455),(976,25703202864),(977,140204444549304),(978,1148554809747873961),(979,1044936279962443912),(980,3383655),(981,1720444883154198590),(982,950360688727212182),(983,4685968442363652587568),(984,70126220762169645747732615),(985,786485),(986,15237582613719651172374),(987,9408960999255694549160),(988,12214255669),(990,13423247432),(991,12349513891),(992,136904701190297),(993,29319919473858824393400328),(994,14899929238),(995,1121498015665127448),(996,141302412492978),(997,1661854653530554376),(998,1044961022799282309),(999,1396185707164614694),(1000,3449161),(1001,279249567927812104),(1002,14430011540),(1003,1044961022799585444),(1004,1540278906014556182),(1005,2892105),(1006,23623114825),(1007,3579091732649990471688),(1008,140754603065566),(1009,3137847),(1010,125358151631045),(1011,1121496924677243028),(1012,3449129),(1013,2150190453584585897409895756611588),(1014,71335183677961894102401192),(1015,9408961000902880911384),(1016,175930383720496),(1017,1474656),(1018,17114792159),(1019,572024229395677246),(1020,1396185707164639270),(1021,1148555359906676919),(1022,3137895),(1023,21475344425),(1024,55617266207346330241761414),(1025,140204444598494),(1026,1687605),(1027,24181209932205710035435528),(1029,968384434159239300),(1030,455617249380587450256148602888),(1031,60479649857553),(1032,1787965337157812228),(1033,136904768413877),(1034,154487894032464),(1035,1261030437330010129),(1036,153941761531924),(1037,567650145242201098988627591347942621085700),(1039,101167352160420),(1040,23690993712),(1041,1261037034399662085),(1043,12101501001654193168409),(1044,140754602934462),(1045,828762947891413139),(1046,4686022490508124471376),(1047,1148555359906676799),(1048,3023201),(1049,59380138115120),(1050,53331213467656),(1051,1157562008733728868),(1052,3800466180030908219465),(1053,136901480063109),(1054,122060220211335),(1055,571987392601653286),(1056,3800421132487614603289),(1057,180871340654600),(1058,3579091736498750930966),(1059,109960827248721),(1060,828761848916811924),(1061,136901480063140),(1062,279249566853939208),(1064,32038969397186929776181252),(1065,15237582613717973393446),(1066,15369617605),(1067,14362001461),(1068,2629913),(1069,279249566853939220),(1070,17047126142),(1071,4058770141607484588068),(1072,13422362677),(1073,1044945623596015685),(1074,1002816059322052934992117514246),(1075,1261048031395127301),(1076,14362771542),(1077,9371909852130196578344),(1078,137454121574547),(1079,11274723368),(1080,12080971816),(1081,75264155684704446714396840),(1082,116010826244244),(1083,1603340847750209572),(1084,53331683164208),(1085,136904768413849),(1086,14647012062339038109700),(1087,576949881706115761722038304918),(1088,77380476291299412604788777),(1089,136904768299161),(1090,10920801280799883444249),(1091,1612349146651058246),(1092,15237506057473788264470),(1093,1720444884832018526),(1094,1121523316177813670),(1095,118210789040275),(1096,14430027926),(1097,136904567234744),(1098,13208440770560342286377),(1099,60150848751903525773131908),(1100,9150413823508835655814),(1101,139654017376430),(1102,4058770141607283441712),(1103,1261030437329993745),(1104,136904701452472),(1105,1044962122310688903),(1106,4058770141607283261478),(1107,9445881514498435940514),(1108,572004986734059568),(1110,1612358493842235462),(1111,100617461989529),(1112,32704912707004740904179855737169377780289610235908),(1113,29059702832),(1114,136904701681848),(1115,101167217918105),(1116,115461875736729),(1117,463924093772226582),(1118,118210654806169),(1119,8523224525002509566087),(1120,1143993478645424169),(1121,8449437547608159715461),(1122,828762948898250902),(1123,1612349146651205670),(1124,7140200494150643926110192521371677),(1125,1040449725516660871),(1126,1657394489109307440),(1127,1148555356684542047),(1128,77380661416335524486512793),(1129,8215321714056394086118746592215106),(1130,140200014946457),(1131,13825900596),(1132,136902688039081),(1133,15053020599039849799746),(1134,1657385142790520909),(1135,1261030437598470149),(1136,13208364209366676987945),(1137,1153061709117513823),(1138,28991823952),(1139,24696938544),(1140,1153043558853689372),(1141,15938558890169411821616),(1142,125357748953253),(1143,136904701313193),(1144,1396149973036507155),(1145,193522570109019),(1146,140754602877118),(1147,140202162667718),(1149,127008023134343),(1150,13208332681418425950249),(1151,7674777890300112208007),(1152,17249009791),(1153,16644825303),(1154,1612358492500041798),(1155,911213333151293993680575471624),(1156,1396183508611162150),(1157,17047339134),(1158,24696938576),(1159,136904567087273),(1160,968383328137314332),(1161,13023973324872827199510),(1162,118211393142934),(1163,136353871487108),(1164,9150400304462475493524),(1165,118211594469559),(1166,127008492937417),(1167,140754602934455),(1168,14899929271),(1169,195720251220004),(1170,115465624213971494951698470),(1171,1396146124343336982),(1172,3969679664935280474793129573946818688950059052),(1173,8560221605838170685575),(1174,13208945173718607781929),(1175,8781695141208057897161),(1176,855785096552456327),(1177,10920936388789107236900),(1178,202317387923497),(1179,252559716987521837668862312452),(1180,10920927381589449711621),(1181,127008023060630),(1182,1771072098453726330888),(1183,23623114829),(1184,1720444884026376251),(1186,1396172513025081391),(1187,12064648055249806393410),(1188,1044945627757215825),(1189,194065480204296),(1190,1121523314298642585),(1191,14362984534),(1192,1261037035473543173),(1193,968389382095954055),(1194,28790497360),(1197,8412679160296561352741),(1198,4685936921015491215398),(1199,1026936177184374916),(1200,70126147164355531113824388),(1201,4549901980283292397362930326199211641780322333),(1202,1819512527802261548),(1203,13825916982),(1205,122408425186410819356295234),(1206,119688342092277903713206338),(1207,118211593429015),(1208,1010270297291035981310715248688),(1209,176487521959984),(1210,202317522141225),(1211,17114800364),(1212,118210990350469),(1213,118211594543302),(1214,1771072099553237975048),(1215,118211594543305),(1216,7416419879479216906373),(1217,1121496924677243013),(1218,8560226109437932347527),(1219,1044949476249747589),(1220,101167217770649),(1221,3800308532600855928854),(1222,27649359920),(1223,4685909891718528237593),(1224,115461875736723),(1225,13825802280),(1226,1261055727171215367),(1227,6789226075723727536263),(1229,13825671192),(1230,38387453493361538199175216),(1231,202317388062737),(1232,63778253305456582278062212),(1233,7248551953),(1234,8486470663288422318214),(1235,1657385142522028080),(1236,828750302635163783),(1237,101165338599559),(1238,1720444883556876350),(1239,60479649742896),(1240,262474119257666047147497807878),(1241,193529012559952),(1242,1661888742552027174),(1243,1121526065091354820),(1244,815243901531111464),(1245,9408961000355206176936),(1246,6004048859930054122425796314603556),(1247,1121527164602982497),(1248,33249260510085932839911446),(1249,210563859578960),(1250,1896041834153820196),(1251,1616862093402554430),(1252,118210789040263),(1253,828762948696596519),(1254,10330568524685056909337),(1255,53332421566486),(1256,14093884489946423287870),(1257,1031448572972048548),(1258,1126026915805282482),(1259,887310293809660038),(1260,1144014920800567422),(1262,70126147096801536703266948),(1263,99516138307731),(1264,140200551743650),(1265,9408884439714182586569),(1266,17114521753),(1267,15237433991081979469849),(1268,222108462784558),(1269,115465033918153988346667033),(1270,125907571515539),(1271,125908175888532),(1272,8560329699926145007752),(1273,1878056576527925284),(1274,6789090952341408063624),(1275,1121495824964198533),(1276,140754200338633),(1277,118211594543254),(1278,1121495824964198548),(1279,140204444467390),(1280,140754200355017),(1281,1687648),(1282,950360688592978068),(1283,32038969397186930246066182),(1284,175926021529617),(1286,1616862088905768998),(1287,1720444884832075831),(1288,140754200355045),(1289,14899929286),(1290,14899929223),(1291,11806740463772523429927),(1292,17114800312),(1293,118211594215559),(1294,1616862093469212710),(1295,140754199847065),(1296,882806694182330516),(1297,10331005444226245926920),(1298,8560329692229227577479),(1299,1148519072331612326),(1300,1044961022799421613),(1301,11363649242107862130708),(1302,125906363785385),(1303,2695489),(1304,140754199945369),(1305,119687567288493311217205314),(1306,1031424932129742981),(1307,6161707973209628475433),(1308,7674750867053080649861),(1309,1143996227424518168),(1310,88520953921552),(1311,828750302635253896),(1313,9187541524128665772196),(1314,272377941692741541310297989142),(1315,15435874357),(1316,1687580),(1317,1657381293090275375),(1318,12101528030949210136644),(1319,15237433991081509568537),(1320,10847144917140509089798),(1321,100615448461408),(1322,7932928714642595979400),(1323,1720444884831682607),(1324,12282405017),(1325,735374770456954323109096529940),(1326,8191322743814277611670),(1327,100616253898804),(1328,136351724003460),(1329,10920801280799883427865),(1330,100617461899412),(1331,140754199961753),(1332,616563963369094323334083297414),(1333,33249260523574189116170278),(1334,572013784035156041),(1335,9371990951566763212966),(1336,8376949633909305832046789602254852),(1337,2693440830086112813078),(1338,136349710737540),(1339,1261055728110739476),(1340,810732055700734004),(1341,1040435979809603719),(1342,13490512007),(1343,5172631010169923487232804662992918),(1344,70126184003803232857030790),(1345,6678405983749633261592),(1347,1143998428126150782),(1348,202324166713454),(1349,4685936918815998361673),(1350,23623114769),(1351,6789226075724599992467),(1352,1616862092127354942),(1353,1657385142521823249),(1354,21475344401),(1355,140754602991789),(1357,693278460969210140873755639814),(1358,1932095923027591238),(1359,1589797059492610056),(1360,9187527987482803634230),(1361,140754602811582),(1362,52780115107861),(1363,13826064456),(1364,1121496923267866760),(1365,3300683170438963756231573751024586596699897879),(1367,75264081699521383719772214),(1369,1153061705091547188),(1374,3579091728799551922196),(1376,9372067513853228646472),(1379,122106193731505510311919660),(1380,3468379733113528778777),(1381,11843201538727361036295),(1382,224857241894961),(1389,28991823966),(1390,18858385502),(1391,1819524075560353845),(1393,96724986496554672675217449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738181,get4 s2738181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c1acc3590ae5 0x814301898f0d42 0x1b8c21683b504fe 0x1b5c339830f09a2) (w 0x6cc02b86e10db6 0x6ce2ab872480af 0xc3e0328a9f0795 0xf1607f85010789)) (q (w 0x23c1bd81150755 0x42449a8811096a 0x16dc29082b705d2 0xa142a5872d0fa2) (w 0x161c2c48455051a 0xf2c1dd858f0b06 0x81445483b506d6 0xeea174c631022b))) (q (q (w 0x1324414844b075a 0xa4c43c43ab894e 0xba438c44838756 0x1c4436682050906) (w 0x1b8437d836b0e0a 0xcf422c42e98d02 0x7a429385af0bb6 0xadc4ba828d050a)) (q (w 0x163c2c4854b0b6e 0xfe41e682050e22 0x1a0437d863106d6 0xba437080571202) (w 0x80c1b6830e83d3 0x5e4144857685d3 0xadc0cc857b052e 0x152c0fb851b028a)))) (q (q (q (w 0x1c6414d830882f3 0x81448386c48613 0x135c383830f86d6 0xc3a19ec5b70ac2) (w 0xc3e2db856109ae 0xf2c19f83af0361 0xccc1b58827061e 0x14042b085b70b1e)) (q (w 0x19c06680ff09fa 0xeac2a387968363 0x1ac41b58205061e 0x19c00181b10d4e) (w 0x11662c487dc8363 0x6c422c87b70679 0x20841d541b180ce 0xdac10287ef0796))) (q (q (w 0x6c625c81b10c26 0x6c434183411325 0xa4c1d68ac88363 0x2a9c22d8aa30fc2) (w 0x1b8c3db82050d42 0x7a40d886730c06 0x1a920d8c0570972 0x181c37e87b702ee)) (q (w 0x7a425c81b10a12 0x201446b417780ae 0x21740f48a3111a2 0x5de0f481771462) (w 0x92c1ca8a5b1555 0xac311861d0536 0xed40a285cb040a 0xd0607a828b0363))))) (q (q (q (q (w 0x1a2c1cac1150c35 0x3d401583410d2a 0xeae14586288683 0x21c41a084598d22) (w 0x15c0f484b914ce 0x9ec4b1434182ee 0xd8402a805f09be 0x19544f5866d04c6)) (q (w 0x1cb43a383430b6e 0xdac1e585830b12 0x19e4337824f0c32 0x93e1da84730cfa) (w 0x11ce301898f0d41 0x182430681150be5 0x45430e449f8c06 0x11cc4c786a70d56))) (q (q (w 0xf12239c003040a 0x11cc24f44b580ce 0x98c12784738006 0x5dc1a08a310936) (w 0x2132127c05703d2 0x115c1a0c29b019a 0x142425c860700ce 0x1a3a22bc677040a)) (q (w 0x189c22b8a310516 0x15c0f48177049e 0x124447688b882ef 0x93e05e823b13fa) (w 0x1fca22bc1e90fe6 0x7a422b84c984de 0x19c102834088af 0x20ec52945098cee)))) (q (q (q (w 0x864406829304ae 0x19c28486a504c6 0x81422b84b90c0e 0x15c36b86770dfa) (w 0x115e0f4817709a2 0x15fc2b884b50b7d 0x200441d80b71372 0xd6c12a80c3030a)) (q (w 0x12e4131821904ae 0x33427e80fe896b 0xcf623986b1067a 0x1426341829b0cd9) (w 0x1b8c30980670679 0xa4c25a850908e6 0x3341e244b580ae 0xcf619e86830cda))) (q (q (w 0xc2fc849f0c25 0x19b4538878c878b 0x17c1b5868310d6 0xe3c1e2833d00ce) (w 0x19cc23986e2867b 0x1df42a4433d867a 0xed410282b7078b 0x127a239c6730dc6)) (q (w 0x814406449f8056 0x127e24f853f80ce 0x127e24f853f0c25 0xadc32a81fb10a1) (w 0x163c2c1854b0e5a 0xd841e5805500be 0x18642fc886b06d6 0x11cc24f867d0cde)))))) (q (q (q (q (q (w 0xcf410c8263071e 0x15c1fc84b9096a 0x9bc127405789a2 0x43405a8018849f) (w 0x26ac55480dd00ea 0x17640d88269147a 0x5142e582e9022a 0xeac1da80f50056)) (q (w 0x1a4434a839480eb 0xac268885d00ea 0x15c127887101ea 0x1ef40f4817708ae) (w 0x5dc22b8057049e 0xd1c44c402b83d2 0x86440682930e46 0x152450b888480af))) (q (q (w 0x81427e84ff09ae 0x128c14f84bc80eb 0x5de166878e822b 0x12620d8c36b1219) (w 0x7a620f82670986 0xba605685ff1491 0x39430680ad0c59 0x18341348a18867b)) (q (w 0xc4434a833d05d2 0x1c5435586eb014a 0x16cc10284708623 0xcf6218842f0b9a) (w 0x1c041a3c4d11421 0x1aac0f4867d067a 0x7a635580f10e2a 0xf5c3d1841f0f6d)))) (q (q (q (w 0x22d4380433d84c6 0x7a434a8263067a 0x1c5437586ab0622 0xc4605f88c283d3) (w 0x7a638481e90e21 0x1c52025c04b04b5 0xfac369433d9432 0xd863bc884b12ee)) (q (w 0xaca19ec33d0e21 0x834126859905d2 0xf540a285e31246 0x1a54133867d0e02) (w 0xa3c080424d84c6 0x81448685bd0a02 0x108c36e806706d6 0x13441bf8497049a))) (q (q (w 0x99c131867d0d2a 0x1c541fc833d0e22 0x18340f486ab0dd6 0xf043a541e98dee) (w 0x1bac355871503d2 0x1b74214867c83d3 0x93647381b1040a 0x297414983ad097d)) (q (w 0xeb4490428f84b6 0xf2c41881b08567 0x6c636e82b306d6 0x127448287830499) (w 0x1c2417088930e02 0x81444e424d85f2 0x10bc12682670cfa 0x1c2417084330862))))) (q (q (q (q (w 0xd2c51c424d85f2 0x15a416c800d071a 0x223c1bf89530742 0x1bdc38881b1049a) (w 0x6c635586eb03d2 0x7a609c813b0925 0x1dea126c40707a9 0xace1e98415026e)) (q (w 0x12fa174c0671295 0x3ea19ec3b708a6 0x139a00ec0ff003a 0x9ea176c17305da) (w 0x1cc427d88f1003a 0x10321cac5410a8a 0xe821d5c3d3082e 0x1112203c2c5058e))) (q (q (w 0x2372219c5270b52 0x105c1f9444586d2 0x11ce4da89a688af 0x1cb444488e30739) (w 0x127e25b8674873b 0x12d609b813b0821 0x1d52261c64f05f2 0xdfc0f4453f8846)) (q (w 0x158613787be8abf 0x15842e2828b0c2d 0x199400a800b0022 0x119626884648ac3) (w 0x15b22b0c5610bed 0xdac4224563840a 0x129c2af457385ce 0x4dc00881308abf)))) (q (q (q (w 0xbcc48a41318276 0x166e21187d68aef 0x8fc2de45a98cae 0x8fe033820512ea) (w 0x107c23181b70891 0x8fc31b81bd084a 0x1126225856106d6 0xcf2231c58b1365)) (q (w 0x27a172c2e50ffa 0x11f4464829110ce 0x1cdc3d589410402 0x17442c482b711e2) (w 0x19142a3853709fa 0xa4614d85610cbe 0x195c1f884250cc9 0x4d43d58941011e))) (q (q (w 0x10fc22686450276 0x172e2c587dc8b5f 0x16dc23785af0ba6 0x8fc31b829b0522) (w 0x8fe2b0836b089a 0xedc17284791059 0x11342e181fb047e 0xada11fc36b0536)) (q (w 0xa461028827145e 0xb962c0855f0cd1 0x4400a800b0d9d 0x158e2b185c28b5f) (w 0x1634078873b04ce 0x440058015047e 0x4c453f85ac847f 0x16341bb8449019a))))))) (q (q (q (q (q (q (w 0x1344401891f03d2 0xe3c1da8669094e 0xc34008800b002a 0xb94224c3ad0ac2) (w 0x4400580150cca 0x1764226823e8bb3 0x199422485810b5a 0x8fe00880150016)) (q (w 0x107c17082910ad9 0x2c00a840f082a 0x158409d81370022 0x5420f85628893) (w 0x226a2b1c0110016 0x112c2b184b50eaa 0x19940de823f0892 0x12fc3aa8668847f))) (q (q (w 0x1126224844b0ac6 0xddc38d855f0b01 0x26b433484a703d2 0x1cb43a384490b5a) (w 0x5411f83cb0b06 0x19941b580110016 0x25c260849683d3 0x226c1bf813b0272)) (q (w 0x6f409d8097096a 0xa6c0bc88ea847f 0x12dc2af85c50cd2 0x105c2b6856f040a) (w 0x2c00a823f083e 0x196c2b0865f0022 0x7842c64179871e 0x2c09c80150536)))) (q (q (q (w 0x4e614981370022 0x7a42d7836b02f1 0x15b4365856e82f3 0x5e40988a69082e) (w 0x4400580150cb6 0x1584186813b026e 0x119433441318b5e 0xa4c2d78a6d02f3)) (q (w 0x6f409883f903d2 0x160409c817883c3 0x4400a800b03c2 0xfe40f482930b5e) (w 0x2502098c1bd0262 0x251c17741e1853e 0x82a0f4c65f0c8a 0x69e0d581a70106))) (q (q (w 0x82e31b842904da 0x192c09d81350b51 0x163211fc5af0262 0x13ac13381cb041e) (w 0x8431b85990f4e 0x2c00a804f00ba 0x72a010c0af0022 0x52c3ce859310ee)) (q (w 0x842148636853f 0xa7c27c810100ba 0x16bc098864b047e 0x4d42cd4021815e) (w 0x16bc098864b0276 0x12dc2ad8636847f 0x15b4102898e853f 0x19a4131826d0b1a))))) (q (q (q (q (w 0x540058755093a 0xf7a177c5af0022 0x24f428980250b26 0x1740a382051272) (w 0x10a42d6856d07a2 0x16bc098864b083a 0x2c00a823f0ade 0x8fc14f82ef0022)) (q (w 0x4c432580210c76 0x25dc33440218b5e 0x4d4521423f8682 0x29452f413b8276) (w 0x51c11f893d0b1a 0x15bc112805d040a 0x8421f813b053e 0x542d781310c96))) (q (q (w 0x6dc10580110016 0x192c0de8137026a 0x69a0a3c5af0262 0x6f409b8135036e) (w 0xf44261865a834f 0x13fc07d83e1019a 0x72c295852d0b2a 0x69c133858d041e)) (q (w 0x2bc008800b002a 0x81449e41a78852 0x69c2b6805d036f 0x2bc09d856f0296) (w 0x8421f81470b8a 0x192c008800b002a 0x130a010c5af0262 0x171a09dc41d0972)))) (q (q (q (w 0x7d410481a90106 0x4d4008800b002a 0x1e241214135826e 0xa4c14d8178826f) (w 0x10a409a4147837a 0x4c432582050c6e 0x25b417241358b5e 0x204449f83c71466)) (q (w 0x91c07f803511e2 0x152439884fb0b16 0x5415b85410a8a 0x197c32280110016) (w 0xbbc2614035826a 0x4c4325841d0276 0x25c209dc0f50b5e 0x197c32287ab089a))) (q (q (w 0xf042bb84ca8297 0x52c33484d1094e 0x1d1c2db827b0b02 0x30c06280cd0192) (w 0xadc01a85410a8e 0x4c43258645028e 0x16b409a80210b5e 0x4400580150276)) (q (w 0x6f415784648043 0x7a201ac13b0b5e 0xff41ff8369007a 0x113423c89d108ea) (w 0x19a43d5833d0e6e 0x4ec2d68131006a 0x1d1c3d480210b1a 0xadc2a385b70a82)))))) (q (q (q (q (q (w 0x440058015026a 0x12540568616806b 0x15b409c844d0c9e 0x98c13386690b8a) (w 0xd4149871308ca 0x4ec2d680210b1a 0x6f4008800b002a 0x15842d7865f0c8a)) (q (w 0x4621284968017 0x16b2005c00b0ca5 0xca2010c165082a 0xb1447b40358106) (w 0x246a098c00b058e 0x4d600582c7058a 0x13b44d6844b0041 0x2c16282c90eee))) (q (q (w 0xa6c15b85410e8e 0x4e61d684068043 0x15fc00582050042 0x4ee09a858d0262) (w 0x91c07f801d0321 0x1d1c27d873714ae 0x151423e82170e62 0xa6c15b81370a82)) (q (w 0x90c02a8214826f 0x14d407f801d11e2 0x2c09c414789f6 0x16b420f840c8273) (w 0xb2425f89ad0896 0x51a0a5c00b058a 0xd20bcc3a50186 0x173c0bc8aa70852)))) (q (q (q (w 0x8040fd85c70296 0x15b409c80210412 0x4d42c6829b0276 0xb1416182b90ad2) (w 0x15fc00582c70662 0xe92010c6cf0262 0x266c16382c501be 0x8600583310042)) (q (w 0x104420681ef08cd 0x7fc029843a806b 0x15ec0ca82130422 0x622098c1451456) (w 0xa2c00c4135883a 0x8643e4812a8033 0x134420e84ca8257 0xd742bf8323094e))) (q (q (w 0xf1c1e683ad076a 0x163453b85010b1e 0x2942df8a030256 0xb242ed838d1172) (w 0x253c16382c50586 0x2c1988aa70042 0x23ba00cc0190b8a 0x1ea4458412b84da)) (q (w 0x160c3ee41398e5a 0x13441d684ca8277 0x29b42bf8573094e 0x4ac2d680cd1406) (w 0xb0c16388b90b7e 0xcc4010894f0032 0x178c2bf414b8016 0x4ac2d682c914da))))) (q (q (q (q (w 0x844a78019058e 0x163410c800b0662 0x2c1988a030296 0x5e620b802a8297) (w 0xc3416282c90312 0x844a780190296 0xd20c8c00b0662 0x64401582d5082e)) (q (w 0x52c18682c50592 0x844a78019058e 0x16320c8c00b0662 0x29b43ad857f1376) (w 0x280c0c885ad05ce 0xb1c16188b90b7e 0x2c1988021129e 0x6460a5856d0032))) (q (q (w 0x20e20cac7c10971 0x129c26884cb075a 0x16b45018a8b0afe 0x844a78191032a) (w 0x69e00c800b0662 0x11fc1c980cd0879 0x132c2df83ad0ae6 0x15fc25384d1143e)) (q (w 0x63c15c836b14da 0x6440ca85ad034e 0x2c1988021129e 0x2c1988a030032) (w 0x16b40bc8034834f 0xb14164857f14da 0x844a781a7061a 0x6400583311406)))) (q (q (q (w 0x299c2fa85be806b 0xaa423281bf0446 0x124c20b85ad05ce 0xac25384d112c2) (w 0x69c2b68a03006a 0xb0c16481910b8a 0xcc4010894f058e 0x8600c830d0016)) (q (w 0x1b3a01ac44d0a99 0x11ec1cd40218042 0x15d40ae8918834f 0x277c1c080a08353) (w 0xacc22f85da837b 0x7a633284a9038e 0x176c258845b09a5 0x61c20a841107d6))) (q (q (w 0xf4c0f4886d0d9e 0x55c13a815b02ba 0x7fe2808a9a83d3 0x1602105c0bb0719) (w 0x1602108c0b30172 0x1e7a10ac0d701c2 0xe3211fc3d10d5a 0x9ee11d824785be)) (q (w 0x93c1908a87021d 0x9fc510803107da 0x93e34d878b04de 0x9b4214887512bd) (w 0x1c9214fc26d093a 0x3ec154c0c510ca 0x152c28087a9047e 0x4e211fc58f0b06)))))))) (q (q (q (q (q (q (q (w 0x29dc18a84f700be 0x285437882e7019a 0x8fc49f83cb075a 0xcc1e886d10e2a) (w 0x276412c413986d6 0x1bf409c86b1047f 0x1274214819d0dc6 0x18cc2bf88ef0e1e)) (q (w 0xa7c05280b7045e 0x55c383815504da 0x1ae03587b08273 0x93c30981390d35) (w 0x19c15d41398e32 0xfa43e48496833b 0xdfc0ad838d02c2 0x58634186f1096e))) (q (q (w 0x16aa044c0890129 0xf1c49f83af0766 0x13fc28085490b1e 0xf1c49f8a32845f) (w 0x204432c85490b16 0x8bc07d80a70ca2 0x18cc28b805300ba 0x4f43688715040a)) (q (w 0x12117c0cd0d06 0x4941d780fb1192 0x293c27f858b0a8e 0x144428c84d70e62) (w 0xbb428b819300ba 0x5b406682051176 0x1ac41178160800b 0x184c131822b0462)))) (q (q (q (w 0x120b0c69b049e 0xaa002c6d10e2a 0x1438788a1116a 0x2af2002c6830e32) (w 0x15fc0528a15075a 0x574449827b1582 0x12dc24e837f07ae 0x2712117c7930de2)) (q (w 0xadc11f854502ca 0x20ec10c8683040a 0xd6c14987190d62 0x14358883b0afe) (w 0x1a0c309813d045e 0x93c09c81610f26 0x29ca002c7190d36 0x1437e4139840a))) (q (q (w 0x27bc16b89dc800b 0x1f141a8890a82c3 0x8140c9422f874a 0x8fe10285c28327) (w 0x93e0b682e70801 0x211214fc3d10949 0x3fa15cc3b306be 0x5ce02a8173055a)) (q (w 0x18fa002c39f0009 0xb41c642ad81d2 0xe82018c37f0062 0xe9a15dc40d06ae) (w 0x3fa16fc35306ae 0x62201cc0550072 0xe044c84047808e 0xa7e0a2829e85cb))))) (q (q (q (q (w 0x82a177c3d308ad 0x25ac292420b85b2 0x202c179800c8643 0xdde10283ba8683) (w 0x1f1a1c9c9c711c1 0xf7e07a826b112a 0x37c1f0c02b0d19 0x1f041c682dd05b2)) (q (w 0xd4c46b43e994f2 0xfa42468047012e 0xfa63e0868f10f6 0x107420b87c107c1) (w 0x44a1f0c0df07d2 0x1a121f4c081024e 0xdc43d7829b01ba 0x11341da83e90bbe))) (q (q (w 0x87c3e443e9840a 0x6ec2e286850702 0x43c027807b00e2 0xf54347820507d2) (w 0x286434d83d707f2 0x1e1433543e98936 0x71434543e987d2 0x286434d83b507d2)) (q (w 0xa6c4ae43e98d1e 0x1ea449684c687d7 0xa4c15b85410786 0x129c26888d71546) (w 0x1a6c1da83ea87db 0x1f1c102816d07da 0x1a3c07a83e904d6 0x454047899e87d3)))) (q (q (q (w 0x114c3a385b70f56 0x1ddc2a0854708aa 0xa6c08585df152a 0x1a143aa869b076a) (w 0xac4a6841d040a 0x1a4c3e083e10cd6 0xf5c347868707d2 0xa6c50e839287d3)) (q (w 0x9ac0b6844d07be 0x2aca1efc0f50f8e 0x1a6c14983ed89a2 0x124a1fec26f07be) (w 0x1cc4120820d070e 0x1a6c25382b70a82 0xf541f483df040a 0x9ac0b683d707f2))) (q (q (w 0x10a424b424187fa 0x5c454d861a870f 0xe7427382ed09ee 0x9cc06683870916) (w 0x1a5434382410bf6 0xfe426884a7047a 0x280401542419432 0x9043498195070f)) (q (w 0x235a120c4d107ae 0x11cc22588030786 0x1a2c245816d040a 0x126c347842304d6) (w 0x1a4450886930eaa 0x19aa1efc4d10482 0x1a4434588410022 0xf7c2fd89f90d26)))))) (q (q (q (q (q (w 0x134412086911422 0xe9417082908023 0x17ec13982510d1e 0xfb44f282930cd6) (w 0xdfc21284230d16 0x906268849b092e 0x9e44fd80e90445 0x107c1ea849311ae)) (q (w 0x126c24b84a704e6 0x2794120837f09a2 0x124c12683a48447 0x129c111824904a2) (w 0xdfc268849b092e 0x88e2688ab30482 0x4611180110d19 0x134446b82af1545))) (q (q (w 0xe4a008c0110d0a 0x169429d816d1212 0x121421b422391c2 0x163c2c187250a02) (w 0xefc34683c70483 0x1ddc14e88d70c36 0x81434a8687075a 0xf1c120861a8493)) (q (w 0x1a341da8777053a 0x1a5434382490f8a 0x90610280110d36 0xb841ae85970bbd) (w 0xed44e08377101e 0x3b4073868d0032 0x6634580c301e2 0x9261bf83410749)))) (q (q (q (w 0xf4434780190481 0x191c13985fb0d22 0x1a4c33580110d36 0x13c0078a808483) (w 0x4f4016893d0182 0x294257824907ee 0xf3c34789ef0032 0xb5c2858497091a)) (q (w 0x191c10282410846 0x1a2c008869b0c76 0x1a4c13985fb0cd6 0x9060788248805b) (w 0x18ec01680f70d1a 0x1a2c13985fb0d36 0x1574346402d8022 0xa6c09683ad076a))) (q (q (w 0x1a6c349816d0d1e 0x3d43e3866b0022 0x41c43140f7805a 0x23c1f4893507b6) (w 0x1eac08a8691079e 0x164c2db89bf012e 0x112c22a84530e8e 0x1ddc2a085430a8e)) (q (w 0xa6c34383b5056e 0x1a6c34780f50f8e 0x814345841d0022 0x24ec08183e08493) (w 0xb407b82490d1a 0x235a016c66b0d16 0x3de345837f12fe 0x40e14d816d0259))))) (q (q (q (q (w 0x1744310836311a5 0x1684220844308ea 0x257446388a50b62 0xf4422683b50d2e) (w 0xa4c00c825a825b 0x1e844d64019889a 0xf4409681650032 0x1a1424e84230d22)) (q (w 0x1a5434382050206 0x1a2c45086930cd6 0x1a3c008869b076a 0x18ec1204019805a) (w 0x1a1414d8222825b 0x1a344498691025a 0x228434986470032 0x4434d866b005a))) (q (q (w 0x70c2fd40198d16 0x58a016c18f04d6 0xfac1f481650176 0x17ec042830b0d22) (w 0xed4323802d0c02 0x1a340ca86930d1e 0x2364214868501ee 0x4434d868b0032)) (q (w 0x29b445a86928033 0x3de00c80110d36 0x640ca8a6d0d25 0xaa096c0110d36) (w 0x64186812d01ee 0x44536869a81ef 0x8144ce412d8032 0x3d422587c70536)))) (q (q (q (w 0x4b434984b9137e 0x64186866b0056 0x3dc008869b076a 0x1a140168692825b) (w 0x3dc0968267032a 0x163a016c0110d36 0x186c0fd805503fe 0x1a1409b83150fba)) (q (w 0xe8406182e101e2 0x1a1c11683ad0f8a 0xdfc008869b0d2a 0x641b5802d0d1a) (w 0x4b61d6855c81ef 0x17ec09687531359 0x1a6c323818f01ee 0x641b583f90022))) (q (q (w 0x269207bc02d0d1a 0x1a1413380f11262 0xdfc07b82930536 0x6418680110d36) (w 0x461fc802d0d1a 0xdfc46b82ff12f5 0xb434680110d26 0x3bc07484068023)) (q (w 0xb8418a40ef8632 0xdfc3e283a10186 0x6744b787de81ef 0xdac07bc0f7075a) (w 0xdfc00c812d80ce 0xb434680110cd6 0x4406f85fa8023 0x235a008c02d0d1a))))))) (q (q (q (q (q (q (w 0x1a341bf801113f6 0x167c2974011805a 0x4434740198a76 0xe9418180208023) (w 0x205c1b88814805b 0x175400c85ce826f 0x16741e640198976 0x17c02a881082c7)) (q (w 0x7fe39c872a832b 0x11343d487470c69 0x92639e8a0e8483 0x962126c07b1341) (w 0xb1213cc21f01d6 0x284c50a87c5013a 0xc0e1bf88fa8523 0x15aa18cc96d078d))) (q (q (w 0xa6c5044377832a 0xf4c20d81528727 0x1814056862482a7 0x94c05143df8d1a) (w 0x972051c219046a 0x61433881f183e2 0x124c2558a6e87c3 0x541e982190702)) (q (w 0x28a0dcc1b9037e 0xe0405081b9016e 0x2dc11c40a187a6 0x6140e3815b0147) (w 0x5605080150432 0x5a050c15b0471 0x54208840f06a6 0x1f34161401587a6)))) (q (q (q (w 0xb140ae81b987e6 0xf4c207840d030e 0x82161c00b002a 0xfca0dcc1b902ba) (w 0x124c0ad80a10712 0x97444d84c5054e 0x61c208804907c2 0x5410c83d30372)) (q (w 0x225a00ac2c30016 0x86451a8261151e 0x12407382c48587 0x5740ad82ab04ba) (w 0x5400584090432 0x1d603a81008093 0x8e405280bf14c2 0x1a0437080670092))) (q (q (w 0x105c20c82190c22 0x2c20482c30836 0x6140f84049802a 0x2c10c81c70566) (w 0x8640de80a10092 0x28607383d3016e 0x1d20c2c6df0ce9 0x7a41288239014a)) (q (w 0x19c024821900ae 0x1a0410284190dc2 0x29ec00a84170836 0x5420b86110432) (w 0x98407088be8093 0x6a2024c2190092 0x12401080bf146a 0x560508015082e))))) (q (q (q (q (w 0xfba024c15b0e05 0x2ec198405790aa 0x2dc5414075816a 0x237c4ca88108143) (w 0x1a606d806881c3 0x6a61218a510489 0x8520acc41b02b1 0x2f405041bd81ca)) (q (w 0x7a621383e28143 0x10ca0f8c4d106c1 0xbfc15d4215885e 0x7fe1de81fe84a3) (w 0xc2a058c20f0161 0xb8c15c41e983d2 0x5ce064817284bb 0x1632130c00d0041))) (q (q (w 0xace16282c70ace 0xbd422f853d0645 0x170215cc41d012e 0x1f7215dc0d901c6) (w 0x28c400842c385d2 0xa6c1c88a4485c7 0x14ec2e8824885d3 0x1d3414d85a50b42)) (q (w 0x1fc2124c0c305c2 0x1134111430b8412 0xd86031897c8663 0xf1a1c4c3fb0ed9) (w 0x22da1c8c8111466 0x49c03443e18922 0xf8e10c825880d3 0x4021f4c93b0c45)))) (q (q (q (w 0x26121f5c0fb0872 0x33456543ed85fa 0x1cb43ec824287f7 0x1afc17743fd8e62) (w 0x298c0b2813d111a 0x19c3e887e9032e 0x101e28a86c68803 0x112c4ba84010b69)) (q (w 0x1006102836b137e 0xde61d783790ec5 0x13721afc35f0795 0x76404343af8532) (w 0x3f606480fc810f 0x17a2008c0110d31 0x30c54a8313024e 0x174439b847d0486))) (q (q (w 0x76614d85470a6e 0xb840d68a890655 0x16dc1ff890502ca 0x21421481d90b42) (w 0x113414d82230cea 0x26c0b541d987a2 0x17343f482430046 0x15042a185450e62)) (q (w 0xadc107829b040a 0x1bac14d82050d6e 0x1d1c3d5808e8047 0xadc3bb854108a6) (w 0x27a4011844112d6 0x1adc37585310506 0xb22011c29b040a 0x22b4445409b816e)))))) (q (q (q (q (q (w 0x88e07188ca82d7 0x26a20e9c1d30021 0x35401042c980e2 0x1fda164c2c901ab) (w 0xc4e1da874f08f6 0x1f521ffc0e90f89 0x3ac010440993ae 0x39c010441181e6)) (q (w 0x10ce52c8010882b 0x2234207835312cd 0x22d420b83d30336 0x103e25783f08337) (w 0x284420b83d30336 0xdfc12889668337 0xeea21bc3d3082e 0xf4c28586a106d6))) (q (q (w 0x2abc0cd866d040a 0x1a9421b86a3076a 0x66e20b87550d62 0x19d221bc1f713d1) (w 0x100648786d50802 0x119c0da84af0fd9 0x243c24b837f04a2 0x6d61e98417002a)) (q (w 0x5425c84010c09 0x10043aa81b48803 0xf4c04b887b0a16 0x57a0dac19b082e) (w 0x26dc17781d70062 0xb742084401802a 0x215420044398802 0xf4c20b840d05fe)))) (q (q (q (w 0x100416f8a028803 0x10060cd81b50872 0x21ec21cc4b90dc9 0x6d42008015082e) (w 0x66e0cd890f0336 0x5f432e809b1091 0x1034209848f0137 0x178422581f500d6)) (q (w 0x1ae4cf846f08ee 0x11ac39a83650a4d 0x26a0bec44303f6 0x1034209848f0306) (w 0x1ac0be83bb0896 0xd0c3a386ab0006 0xf2c2c485b70b06 0xdda035c36b076a))) (q (q (w 0x1ccc41a83790cc6 0x19541a185850b26 0xdac1e585830e5a 0x1ac403582e1076a) (w 0x107c25c826d0f4a 0x66c35386ab0006 0x2062035c3070bfa 0x163c4fd80ad0a02)) (q (w 0xdfc3ee89670c3a 0x220c2fe806b0d46 0x9b400886a5083e 0x1872035c30711de) (w 0x20c2f0409b815a 0x5f61ae83710656 0x5f448e83ad1029 0xd2c4b3417d85f2))))) (q (q (q (q (w 0x5f407c804f0656 0xbe448e80c30136 0x17f425c86a31276 0x44352841f1106) (w 0x1ac35088ef04da 0x1a7c363406b860e 0x265426f40f9840e 0x1fa427d86551272)) (q (w 0x5f62a085450e5a 0x1404396865501c1 0x14841e3858f0b06 0xa34563817d03ee) (w 0x12dc30e83b5050a 0x1a943588273040a 0x1aac001841d0eaa 0x66c353806b0cda))) (q (q (w 0x12dc352417d81ea 0x19b40be802b04e6 0x5f607a819b00d6 0x41419482d90041) (w 0x24ec17c846d01c6 0xbfc0ff4105883a 0x1ee43e341b588b6 0x2d4159417d82fa)) (q (w 0x1f520ffc37f12be 0x232c0ff802f0176 0x37c1bf88a10336 0x420ffc17d0016) (w 0xac35142b3916e 0x2284035819b03fe 0x26c08041ff82fa 0x12dc187801109fa)))) (q (q (q (w 0x19c0cd86a70056 0x7fc2fe806b0cda 0x1a940be88a10d42 0x5f6450802a8137) (w 0x21fa016c4110059 0x7fe208802d043e 0x256c03383df036d 0x1ac00884b90daa)) (q (w 0x66c04d826304d2 0xd0e25c8604860f 0x26c1318269060e 0x17e40008674860f) (w 0x9a4035830706cb 0xc1e04d82630022 0x44134806b06c9 0xf7a1b2c09b04c6))) (q (q (w 0xdde1318269056a 0xf7e00880010d6d 0xad613182690569 0x150c3ce85931035) (w 0x135c20285c88803 0x34c10982290a56 0x81407d8401056e 0x17414482830362)) (q (w 0x78a069c1b700a6 0x28ac09882b70426 0x13fc3ce84d70a92 0x17410284f909fa) (w 0x150c571413180a6 0x8a4295879d09ae 0x81426a84dd0426 0x34a0f1c2890506))))))))) (q (q (q (q (q (q (q (q (w 0x14c09881e30a9e 0x1b9c0d881b700ba 0xf7c1bb82b512b6 0x9a4035819b07f2) (w 0xc3404d82630022 0x9a41a18365060e 0x11a2069c09b04c6 0x26c131801104d2)) (q (w 0x341ab84128263 0xe941d0802d04a6 0xa2c00841e3911e 0x107416186228427) (w 0xbfc4fd81e30186 0xdfc13182131492 0x21bc098809b01a6 0x26c131801100d6))) (q (q (w 0x3de03380f681a7 0x1eb2098c0f113f5 0xb60168021030e 0xb6016838303fd) (w 0xb41bf89fb0019 0x12dc008402d893a 0x34c016809a830f 0x78e0188982805b)) (q (w 0xb604d80f10059 0x1ac016802b10ad 0x8a606988a10336 0x1812129c17d0ce9) (w 0x5f410c84b7116e 0xb4114801104a6 0x26c035819b01a6 0x34e0be86e4805b)))) (q (q (q (w 0xdfc24e81e303fd 0xac37240d381a6 0x26c06987f282fb 0x1ae035802d0336) (w 0x1fca069c48d0ed5 0x26c016806b04c6 0x2040938aa8805b 0x1e54083827280d7)) (q (w 0x1043a0409b8086 0x8f4446813503de 0xab2083c3d3005a 0x24ec20e89f105b2) (w 0x104c1ab890a8337 0x247417c819b033e 0x1bc20cdc41d093a 0x4ac441819b0972))) (q (q (w 0x874051419b883a 0x78e002885d0147 0x7be03b806d0afd 0x7fe19482f51215) (w 0x25c24782390425 0xe2c37e876f0c66 0x8417e832b000a 0x10740f181ff05b2)) (q (w 0x104013857e812f 0xd342468413071a 0xc7c37e83750572 0x25c0f7841d0636) (w 0x8e413941ef83c6 0x15fc1c6807b0922 0x8f419182fd0136 0x12740028669005a))))) (q (q (q (q (w 0x78c04b819b083a 0xe2c11c407b83de 0x66c11e8273000a 0x1074451848f093a) (w 0x1ec16c857f00e2 0x1ee016809703c6 0xaa04bc12b0971 0x37c4fd409b831e)) (q (w 0xe2c1c2807b0e3e 0x66c07b86128337 0xe1437186fd06d6 0xefc509419b80f6) (w 0x105c20741e385fe 0xa2c17141ef87a6 0x1bc41b580f70c26 0x7fe01586fd0c66))) (q (q (w 0x1a0c0cd802b0de1 0x1ec1cf80110256 0x1b8a0cdc00503de 0x28441c2807b03fe) (w 0x66c24b841f0d06 0x15fc04e822e8337 0x66c3ea837f0606 0x7bc05f885c83df)) (q (w 0x25a0f7c19b0faa 0x25e0f786f101ea 0xbbc04b809b0d05 0x7bc37880050336) (w 0x1f04015409780f6 0xbbc03d80970c26 0x7bc37880050336 0x25e06a810c80f7)))) (q (q (q (w 0x13a204dc76f0655 0x66e477826d04e2 0x30c25f87e30c81 0xa6c1d083a5075a) (w 0x16c43a38a0e83df 0x7fe393846f08f2 0x2752109c44b03dd 0x104a110c4a90442)) (q (w 0x84e01682f90426 0x8a6016829b00f5 0x284447a8a0102f9 0x13440cd82290526) (w 0x132450c417d8452 0x1fca117c6070453 0x152c3ff425384fe 0xad633b85d5055b))) (q (q (w 0x5e6129841d02f1 0xae633b82050f11 0x90c008820d13ed 0xaee06182bb0c82) (w 0x16620e7c1cf1251 0x114c04781cf055a 0x12fc23c84a108aa 0x1f141d68115097a)) (q (w 0x107420b86d70de6 0xaec37b823d0006 0x1b9415c8253005a 0x19dc03d82b502f2) (w 0x5f4303819b045e 0x5f6204801082f3 0xbfc0e7c0df1229 0x94e0f1899a845f)))))) (q (q (q (q (q (w 0x42045c2f50115 0x141c04b42ad84fe 0x4204bc1271356 0x8fc30142b5817a) (w 0x8f406988728573 0x6d42aa40d3805a 0x6d61a384b3106e 0xd1c3738837070d)) (q (w 0x6d6259819b036a 0xb414d82d70571 0x26fc225819b0bf2 0xae215dc07b02f2) (w 0x29bc0c48041064e 0x266c22f8353069a 0x105c4df844b0576 0x8f42fc860907a6))) (q (q (w 0x1ec14d819b02f2 0x8fa15cc02d036a 0x6d403d81790536 0x1b5215dc44b005a) (w 0x1c3bb83b501de 0x1b641e984170312 0x158411e82050576 0x1ec016829b0336)) (q (w 0xd5c2258179036a 0x73c43540ef86a6 0x48409385650eee 0x5e40da807b0536) (w 0xf4c023844b0572 0x105c1a9802d047a 0x11e077819b0cf2 0x26fc015822f0dcd)))) (q (q (q (w 0xae40bc819b008e 0x15a077c555008f 0x284420b83d3095e 0x1162023c0ef008e) (w 0xae420e827f0a3a 0x8bc3f24047808e 0x15e02383d70faa 0x11dc1ee83690281)) (q (w 0x1dd408a808f08f2 0x1d1c2c985b70f56 0x151c218845508a6 0xadc3bb85410a86) (w 0xa6c102823d0006 0x2d4111802081df 0x15e02b837f0176 0xf5c01580bd10d1))) (q (q (w 0x2d602b80470336 0x9ea05ec85705c5 0x4413f826f07c2 0x2f4268807b0046) (w 0x15c05a802b0cea 0xf5c016819b02f2 0x94c3024057808e 0x66c02383d70056)) (q (w 0x2474302405780ae 0x17e407783ad076a 0x11c016819b02f2 0x15c50084d100f6) (w 0x8e0118674816b 0x1ec02380ef02f1 0xb402b8a0109a2 0x9fc008819b10de))))) (q (q (q (q (w 0xed402b841d016a 0x2804268807b02f2 0x41401140bd80ae 0x2d413f8011017a) (w 0x66c01684d100f6 0x107424e804702f2 0x102a011c0571402 0x41c1d540479226)) (q (w 0x15941404057883a 0xbd400640b58536 0xb411e82c7026a 0x2c1c0848d0256) (w 0xbf44518328817b 0x41e0068334820b 0x12341c281050179 0x2c16240bd883a))) (q (q (w 0x1d2417a82fd002e 0x27cc2a14105817a 0x28c102813d0fe2 0xb2c18683f90eb2) (w 0x8f40078135079e 0xb5c3798105005a 0x4d6172812b0cee 0x12dc33a80e901a5)) (q (w 0xb9416b812b0046 0x50614d831281d3 0x28040a084d100f5 0x5060168023019a) (w 0x104a074c13501d2 0x34c50d803f0136 0x15c25b86750ada 0x1d2409580230eae)))) (q (q (q (w 0x41405e8141083a 0x1ea02bc01101d2 0x33405a8281105e 0x104c372848702ca) (w 0xd3448e8205081a 0xb4009834b06e6 0x26e33b841d0046 0x4c20981290241)) (q (w 0xfb4195803f0082 0x3d4016823d0136 0x15c2e0841d0046 0x2f43a4810501d2) (w 0x982020c0110256 0x127c37240578026 0x2fc1df82908137 0xac04d805704f6))) (q (q (w 0x22d4004812b0046 0xb0a05ac49d0016 0xdfc04d40bd819a 0x4ac01180b50056) (w 0x2d600888b50082 0xac04d81e300ad 0x26e09580230012 0xfc41c2822b13a9)) (q (w 0xf4c25684af136e 0x2d404d8a11082e 0x15a020c0110082 0x114c1164017802e) (w 0x4e009810680af 0x26e1d6829313fd 0x170a05ac337078d 0x882069c1dd03ca))))))) (q (q (q (q (q (q (w 0x172c29c40e98702 0xa0c30741058ff2 0x14e427f82890072 0x208c29481ca8073) (w 0x32449b410780be 0x41a090c64111e2 0xe40904107815e 0x154c24d403981a6)) (q (w 0x3d4016823d092e 0x34e02082250046 0x41c08280f70071 0x83c11e800306d6) (w 0x11ac34440398536 0x164441f8329079e 0x1cfc0b2819f125e 0x84c13983ad0896))) (q (q (w 0x228448e81ef0186 0x188c48883e9083a 0xfe4145862d0072 0x215c1bf820f047a) (w 0x406984d100f6 0x8c02080f5044a 0xe602087b3005a 0x105c03dc251002d)) (q (w 0x10e4379837f07a6 0x104112802301ea 0x18a4145804081ef 0x60c0748580820b) (w 0x253c22f8a6f038e 0x3d402082250002 0x105c1e9800b0046 0x1ea000c15902a6)))) (q (q (q (w 0x26fc139800106fe 0x4141e98417116a 0x8f407b80d309a2 0x89401180f5005a) (w 0x2a32000c0390082 0x42011c89f0e42 0x52442f402d84da 0x13ca01cc2010886)) (q (w 0x5b40c940418942 0x34e14a83ae80f7 0x9fc540800702c1 0x108c000838d049a) (w 0x2a02074c9ed05ae 0x37c2fc40f785b2 0x17542d28660820b 0x4864c48010820f))) (q (q (w 0xef439583530fc1 0x4d61e189928257 0x48a0a0c6c10021 0xbcc0e741238786) (w 0x54e179869c8293 0x420acc2350021 0xefc4c9416189b6 0x60e10e801082f3)) (q (w 0x420c4c269132d 0x54400841939076 0x66e137801082a3 0x420cfc2330021) (w 0x1c8c00841b5846e 0x73e13180108397 0x420eec2390021 0x89406041e38476))))) (q (q (q (q (w 0x2ce05980108183 0x4205bc0b70021 0x2fc00840b98172 0x7961188010817f) (w 0x420aac1550021 0x864008421384be 0x87611580108433 0x4210dc21b0021)) (q (w 0x56c008415782ae 0x5760ae801082b7 0x57a110c22504e5 0x207c008415f844a) (w 0x8ae42580108447 0x42117c7990021 0x235400842318fce 0x8d645e80108467))) (q (q (w 0x420eac1d50021 0x240084237918a 0x8e61ad80108013 0x4211dc7b70021) (w 0x8944ee42519302 0x94e4bc8010844b 0x4212fc7950021 0x28b40084261946a)) (q (w 0x9b6514801084c7 0x42137ca650021 0x7ac00842739092 0x9ee511801083d7) (w 0x4213fc3090021 0x52c00841f183e2 0x6460c880108297 0x42144c2e50021)))) (q (q (q (w 0xb5400842918f26 0x5600a80108573 0x420dcc1b90021 0xc4400840a18142) (w 0x12602480108577 0x42161c3e30021 0x22bc00842c7940a 0xb96409801085ab)) (q (w 0x42108c2110021 0x25c00840a38146 0x3b407385808023 0x39e42186c4812f) (w 0xbbe0b881fb107d 0x2bc02f82cf01cd 0x23c40f0809f0f1e 0xedc10787310e8e))) (q (q (w 0x11341b5822d0762 0xbbc2e182010276 0x27e107829b089a 0x772057c4a7099d) (w 0x12344f740e78436 0x10c12f81b903c3 0x97e1448323065a 0x1bba01fc03f1121)) (q (w 0x147c54d42899206 0x152c28080ff00aa 0x31a167c7dd0b1e 0x2b7407042f3814e) (w 0x6ea17ac2f30d9a 0xad408642f98406 0x3ea128c2510592 0xf32164c0a50a02)))))) (q (q (q (q (q (w 0x1e3c2818117023a 0x249c47883b70e4a 0x13dc28287310e7e 0x3ec146828509f2) (w 0x163c05286b70dd6 0x189416485d50f56 0xa6c052885b0536 0x47614d8330822f)) (q (w 0x6423e8a0d0cfd 0x19fa17ec29b0593 0x113429b80190b42 0x160200cc29b0ff2) (w 0x26ac51f81130176 0x170a03fc07f024e 0x1fc2f440bb8412 0x113414d86e50176))) (q (q (w 0x1ba41388a190de2 0x1b9a03fc6ef0002 0x1b5421481e903b2 0x1ba450c86f100fe) (w 0x1fe37782710002 0x1e4205dc7850da9 0x86405c8211037a 0x1fc3518857045e)) (q (w 0x150203fc6ef04e2 0x19d40b6839310a6 0x1bbc00086e900fe 0x6f610383ba8227) (w 0x1344453844712ed 0x1bbc145819a83b3 0x286437842118c4a 0x421682ac85ff)))) (q (q (q (w 0xa2c03f86ef061a 0x7c437843038c4a 0x25d40b6844d0d46 0x151c3f485b7030a) (w 0x19d400086e90a8a 0x5b411186a2860f 0x19d40cc8185027a 0xcec0f38214830b)) (q (w 0x16f4049809108ee 0x61428c851b09de 0xc1c504828d04ee 0x19d410180010dd2) (w 0xdb418183d710ae 0x19d437286ef00ca 0x49c2f4862500fe 0x113451b40658422))) (q (q (w 0xb0412c86e706e2 0x19d437280dd0432 0x1b5409385e900fe 0x8440328a190de2) (w 0x24637780010dd2 0x120410b855911f9 0x1f4c3e7805100b2 0x15041db87310f52)) (q (w 0x5b414d83930226 0x1ba435b80910d46 0x17a410186e50002 0x1bc403f8675024e) (w 0x1bbc10880651432 0x196226897480b3 0x166312828b00b1 0x28ac32680250161))))) (q (q (q (q (w 0x1640904025841e 0x16642b86ef0336 0xcb403fc4230e39 0x2c4f6824d05ae) (w 0x2440ae81dc8123 0x124417b8075058a 0x27b4005824d064a 0x1d64f6801305ae)) (q (w 0x292a006c3490019 0xd24009409183f2 0x93416b84270652 0x24e03a89ed0016) (w 0x36194800d0449 0x2c622683b50775 0x1bec38685ef040e 0x32089c0590d02))) (q (q (w 0x1d412682d700fe 0x3604989ed0016 0x44c38c89e1099d 0xca420c835d0092) (w 0xd341b983490696 0x3415a80e90026 0xdfc12680750126 0xb5c0058489091a)) (q (w 0xdcc47f400d93da 0x12620c8a248027 0x7a203ac153002d 0x27b40108075084e) (w 0x1fe16b800d0416 0x462049c349002d 0x1343fd818b037e 0x44c38c84a714ea)))) (q (q (q (w 0xdcc1a5834d069e 0x24c1948423002e 0x1d4038804906ba 0x3410589ed0042) (w 0xc92024c07f05ae 0x84038804914fa 0x3410582d713da 0xc5c1c482a0801b)) (q (w 0x1cb41da80cd149e 0x1b404440498e8e 0x1cb43a3876c809b 0x55c051864880e3) (w 0x2a3203ac68100fa 0x8c1b8811b09e2 0x24fc1c8407f840a 0x2ac28c80cb0b16))) (q (q (w 0x4f40db81990a2e 0x184438886cd0146 0x1b3c044c099040a 0x1fc2f7807700da) (w 0x1844318804f00ea 0x5a03ac71d001a 0xdfc04e807f93f6 0x24e03a86ef04fa)) (q (w 0x24c01082891079 0x1d4377827d004e 0x2dc01040278df6 0x1ea03ac27d04a6) (w 0x56409e820d0266 0x24e066816d03c6 0xf4c20c89e3002d 0x24c4c7870d0e32)))))))) (q (q (q (q (q (q (w 0x1bec102822f0d5e 0x5a049c00d0c22 0x8c36785ef0026 0x24c05280bf016e) (w 0x184437d802705ae 0xa243b94093801a 0x24e04986ef00ea 0x9c04981eb0d01)) (q (w 0x2fc49586ce8127 0x2762ed81dd0146 0x109c0ab89d3091e 0x272074c02705ae) (w 0x17ba04ec02705ae 0xc9c1ae837301f2 0x18c04440f985ee 0x3a434083730bde))) (q (q (w 0x44e37d800d0c22 0x20cc029805d0b75 0x17bc04a81f50112 0xb841aa83790d6a) (w 0x6e404c8113064e 0x1bbc318808701f2 0x7941f3827d0bb6 0x2c04e813d02ba)) (q (w 0x3430886cd05ae 0x1bec04980270e22 0x14e21f80e90d02 0x21e247821d0fad) (w 0x1d6c357804509a5 0x116170835106a6 0xdcc1e684070bdd 0x12c4022832706ba)))) (q (q (q (w 0x9f437786fb0bb6 0x4f40ad81e50e1a 0xfbc1fb848707a6 0xb5c005808700a6) (w 0x24c013800d0c22 0x1b3a022c0e90d02 0x21e1c080538026 0x13ec07080a707d5)) (q (w 0x48c04381288113 0x278453084a70572 0x176c37d83b50e32 0x146c4998520810f) (w 0xbd42c78285051a 0x9d41028087078e 0x79413e86ef0c62 0x4f40ae815b07ca))) (q (q (w 0x3430882d70016 0x1bec04980270e22 0x106438680e90d02 0x2fc0294045808a) (w 0x17bc2ed81dd0146 0xfd2029c43f1346 0x1bec10c805303c2 0x11602282d7004e)) (q (w 0x8c36780130bdd 0x11405280bf016e 0x1a0401382d70bb6 0x1bec006861101d2) (w 0x3a4049800d04ea 0x1ea444383968027 0xecc22782eb0e5a 0x1740a181b68047))))) (q (q (q (q (w 0x1161b98016804f 0x14e1da844d00e1 0x25405180770321 0x13340eb802b009a) (w 0xa2c0fa89770e2e 0x2a5415b834d0bba 0x7cc14984d913c2 0x431b880313fe)) (q (w 0x49c128402b8d02 0xa2c2fc867304d6 0x2a540e18a6d0bba 0x19b401585090d06) (w 0xae34080010cf6 0x14c061828b02c1 0xf1c05a85830526 0x4d44ff404d889a))) (q (q (w 0x5a038c2af0d02 0x1862043c37f12fe 0x3c43368677059e 0x5e41d180c3020a) (w 0x19bc33e80870ce6 0x4ac00b409386fe 0x2661b5822c812b 0x16dc21f88db08dd)) (q (w 0x151c4bb89cf072a 0x19b401580cd07f6 0xa4c337867d00e2 0x1a04401844b13fe) (w 0x1c633b80930cea 0x1c42fc828b04d5 0x19b2038c6811432 0x433d81c3009a)))) (q (q (q (w 0x13634080930cea 0x17e4407806b0bb9 0x19cc226886b009a 0x1a04000867b14da) (w 0x1a0c33b80930cea 0x152c015406b80e2 0x433d89ad0baa 0x24c43586830cea)) (q (w 0x1c403585090cee 0x1862015c6190d02 0xac1d68677009a 0x1d54341800d0bf2) (w 0x42035c6810846 0xa2c2ee819b056a 0x17542a58619152a 0xa6c0e189ad0bf2))) (q (q (w 0x24c33a80010cf6 0x19b4340802b075a 0x4d401540718cee 0x1c60388683013b) (w 0x1864219804d0bf1 0xeb4437823b0d06 0x1a04038806b0056 0x29b433b402b8cee)) (q (w 0x19d401586730d06 0x1a04000867b0126 0xf40ba402b813a 0x71c0ad822a807b) (w 0x11c2026c1cf046e 0x2192035c20103a2 0xba40e24071818a 0x1e1a049c0cd089a)))))) (q (q (q (q (w 0x18e4482409d8e3a 0x254426f84368147 0x1ea43a38924816b 0x224c30140c5889a) (w 0x3e6131802a81d3 0x81406285410fe1 0x41614d80010dd2 0x140428d816f0169)) (q (w 0x21f418c40b58a96 0x40407d833300be 0xa7a02fc4ff0b16 0x6c3f580a905a6) (w 0x30c04b820d0272 0x1ddc149825b04aa 0x1374292854f12d6 0x217c0b281690882))) (q (q (w 0x1134141803914d6 0xbfc10286b70dd6 0x1ba4373818712b6 0x164302802b0002) (w 0xdac22589ae8037 0x1e8c21186d503b2 0x6c01582050c9e 0x404113827a8073)) (q (w 0x8fc47585010a36 0x406102836b00ce 0x113408088930da9 0x1ba400d80390de2) (w 0x164302802b0002 0x6c42b81ce8037 0x22040c3401b8dca 0x129c02c86050dce)))) (q (w 0x5b408286f109a2 0x1a8c01580010dd2 0x5a01cc6e50036 0x44e26881019546) (w 0x13440898a9713c1 0x5b408286f10072 0x193c015801b0d46 0xdc0010dd2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,17047003262),(4,125357748543540),(5,163),(6,15369576601),(8,828746454008995892),(9,136354811420724),(10,127008962437172),(11,206),(12,572013781216305190),(13,136903560331350),(14,153933305790469),(16,9798992004),(17,1860043277463117903),(18,7261984144513478249273217291558953),(19,238713321916891141),(21,1376296),(22,136901614182452),(23,887310291930628229),(24,14429757573),(26,13208440770560141221961),(27,465557791212017642115339499372938180894742),(29,1022569606016082725675769102377),(30,262464748901864310168371920935),(31,118210788663431),(32,572017632325910619),(34,14027399313),(35,314470321249072618537153339414),(36,1022576859423557065249462099972),(37,569514685130579030131716055190),(38,75264081717566571977818164),(41,15237582618668124790806),(43,4685909895568496910398),(44,14362550358),(47,8701468188776658315400228334936084),(50,1657394488773574697),(52,828746454008995975),(53,24696963117),(56,8215069157966257760551216481492998),(58,1031442525657808948),(61,1333122118241820708),(63,14430126230),(67,1761481),(68,1042469140390452431277776936985),(69,1148544912465666193),(71,32946955232168386186657838),(72,1657381293090267177),(73,4685936913317500477465),(74,140754602877138),(75,963870935705747542),(76,4685968444013859643454),(77,140204443426879),(78,16644251797),(79,2576128494085509496685640802541593),(80,81922609283096),(81,4686022490508392906822),(87,140203706269886),(88,4685936918815998345264),(89,84122639949876),(90,71947041400352655986627024470765936658),(91,10000425012),(92,84122639835188),(93,9187442420194025848904),(94,3579060203603099983897),(95,10000310324),(96,684629066775560245),(98,1860056472005099558),(99,423386195406520339),(105,1751958533391704108),(106,84122774061188),(112,983009019209995691254937231378),(115,102815344263220),(116,9187509974187295440920),(119,4685927911617213161513),(123,70126184003803228830482565),(124,125906362728488),(126,10330505474288394600455),(128,17181958334),(129,572013783833567273),(131,1945624864925204542),(132,12101519029247043510277),(133,905307647808536721),(137,17114800318),(138,1720444882952609847),(139,529883373986833293762355208214),(142,572013784303329321),(146,1396163716931960851),(150,7933045760948068229145),(151,136904567095465),(152,118211594543287),(155,3579091711206292111377),(157,27649646665),(160,101167016222772),(163,69952773394358380187960934883754450966),(164,118211393167513),(165,9187239737317724815412),(166,1022608598670229528097451335705),(167,14315123789751604518916),(168,95119098552372),(170,92919806599220),(171,125905424130100),(172,101167016345652),(175,774711505958502453),(176,1121500773102043188),(177,436893145997950996),(181,14094924830806597419078),(185,3800358072196891090951),(187,17614319690372887953074616395503091756),(190,968375084887621684),(193,12013690932),(195,8412152194057900466201),(196,9187302805305969246343),(198,1035923583082487942),(201,136901479669812),(202,14647043593583743614985),(205,136901614051380),(206,29319919473868719998050326),(207,101167016476724),(210,6789194545579406041221),(211,1540298698364862486),(212,767611684168060962188527058950),(216,7181353014),(217,32039854985043497655320605),(218,828760198978109492),(219,184667377609375752),(221,4685936895723636596744),(222,4058720597062371844113),(224,828762947891437631),(225,4685936918815998140441),(226,572013783833829449),(227,102266259734690),(229,855785096552300596),(230,1144029217807278206),(231,136901614297140),(233,138001058529332),(234,1153022671556288564),(238,97867541938228),(241,101166076821556),(247,64987511328579828742283317),(248,140204444147764),(251,175930383654953),(255,38387453542904982860759095),(261,115462211051653),(265,101717107875892),(268,12282388532),(269,12550823988),(272,833265997897203765),(273,101167352021044),(276,140204443902048),(277,136901479923764),(278,4685968444013859700798),(279,101167351889972),(280,1121496923536261172),(281,140200014716980),(282,118210654576692),(284,1121500773101920308),(287,495449290224156713),(288,1860056472005165118),(291,1049454175321366676),(292,60149631014555694454841399),(293,4685909891718528278550),(295,31133049917338539434254358),(302,436896997912944662),(303,70126147083293487673917492),(304,1031424930250530868),(309,101715093651496),(310,1044961022799355956),(311,100615582810164),(313,828758000290398260),(316,968375087236694163),(317,10331005444217588883464),(319,1144050655062122548),(320,279253416688271382),(323,1819512527131099165),(327,945851176566060885467527635054),(328,12349235252),(337,38085074311363111413989420),(339,1148522920622260386),(340,46525129968649237669736376670609399814),(341,105015642783906),(342,136904768167988),(345,101167016386612),(346,10268876852),(349,1031425481684066356),(351,140204444598479),(352,1121522214787014809),(353,828762947891413044),(355,950360687451996212),(356,4685968447310246895654),(362,100616321048628),(367,131406069620886),(369,140754199715892),(370,136904768413748),(374,463918594066161671),(375,572013781216280623),(376,807160482324201356930176049158),(377,423386195674996755),(378,982999348172499781774869766169),(380,4685936895723166638088),(382,572017632728244262),(384,122060220784775),(386,4665484109443757495728421985124487),(389,175930383720465),(391,15680187379546696523784),(394,2951807853050911178760),(396,119696643221691613122756674),(400,2576128492272046993798201285656620),(407,15053020595190753755202),(409,193520556679241),(412,7220787912409933663549492291813412),(414,1720444883154100286),(416,118210990497954),(418,7933005284632488460420),(428,55617339782617703767588951),(431,1585320401457242185),(432,1771072099553237975057),(439,1477220814515478536),(446,1540278906014343187),(456,7139670653093377691281150787502084),(462,1022615853111144877463259627542),(463,17046683701),(468,108207052178234428816678950),(477,495449291633590320),(482,21542740062),(484,495455339148984400),(490,15436906723),(492,3800466176181677662233),(509,1445703312832929799),(510,15237402456538739040278),(511,14899929235),(513,886420685468218481171663208511),(522,100615448477828),(537,12282175540),(546,1657385142790660173),(552,1612345298024587311),(560,140204511453359),(561,235860210229328),(564,10200981528),(569,33249260505570787199418406),(577,1153061698849603632),(613,9445881521098660233422),(619,3481897),(623,1823994134176776196),(624,3514711),(625,12618036865012607639574),(626,38387195238940657974698025),(627,3800421130838347137049),(634,32946918338680239438708780),(637,3449113),(640,3547417),(646,1148554807600463944),(653,3547433),(656,1783483730447679532),(657,1819630178432114717),(669,3547447),(671,140204444524745),(677,3547457),(680,3252551),(683,14942340130748496445506),(693,14610298737421724516418),(696,900800198816596040),(700,12654930343813439741990),(702,631424683858633245882367418390),(709,3514721),(713,3416421),(719,3449191),(720,3481959),(723,140204377301193),(725,792313664997628419433094897693),(731,3481969),(732,828750302635278469),(736,80273342496864),(737,495449290224156720),(740,1333121018595975206),(749,2031822),(754,3023169),(768,4685968444013389733913),(798,1035946125218201747),(800,1396185707164639254),(801,6235747176925075923015),(808,14942159953224739758086),(843,1860056472005361702),(860,77078207974433907680870438),(862,136353871970454),(866,1477234008990973960),(868,828746454143139973),(869,454916893577650201),(871,136349240836228),(886,945894395664112099662886658142),(892,628943061603883831368224251945),(901,7305671852795540676743),(907,1148554809546883234),(910,2031669),(912,2892057),(916,108202661339699891323461673),(918,3383639),(919,9187523493784418500680),(920,3383607),(929,226505905651785),(930,140202162667673),(931,3383679),(933,122060220588185),(936,3137889),(938,17114800360),(942,1148519072331514006),(943,1148519072331612310),(944,1049422282772512792),(946,21542740048),(947,53332622688273),(948,235851754487888),(952,311994441502579288907440308268),(954,1720444884831944759),(955,572017632124321840),(959,18858385481),(960,69826169782320),(966,226505905651792),(967,262470492037476332793191841836),(973,436900846270660656),(974,3416373),(977,140204444549304),(980,3383655),(981,1720444883154198590),(985,786485),(986,15237582613719651172374),(993,29319919473858824393400328),(994,14899929238),(995,1121498015665127448),(997,1661854653530554376),(999,1396185707164614694),(1000,3449161),(1002,14430011540),(1005,2892105),(1006,23623114825),(1016,175930383720496),(1018,17114792159),(1027,24181209932205710035435528),(1031,60479649857553),(1032,1787965337157812228),(1045,828762947891413139),(1046,4686022490508124471376),(1049,59380138115120),(1051,1157562008733728868),(1056,3800421132487614603289),(1059,109960827248721),(1066,15369617605),(1067,14362001461),(1068,2629913),(1069,279249566853939220),(1071,4058770141607484588068),(1072,13422362677),(1078,137454121574547),(1084,53331683164208),(1085,136904768413849),(1086,14647012062339038109700),(1088,77380476291299412604788777),(1096,14430027926),(1099,60150848751903525773131908),(1102,4058770141607283441712),(1108,572004986734059568),(1113,29059702832),(1117,463924093772226582),(1120,1143993478645424169),(1123,1612349146651205670),(1126,1657394489109307440),(1127,1148555356684542047),(1133,15053020599039849799746),(1138,28991823952),(1140,1153043558853689372),(1144,1396149973036507155),(1145,193522570109019),(1154,1612358492500041798),(1163,136353871487108),(1183,23623114829),(1184,1720444884026376251),(1186,1396172513025081391),(1188,1044945627757215825),(1194,28790497360),(1198,4685936921015491215398),(1199,1026936177184374916),(1202,1819512527802261548),(1205,122408425186410819356295234),(1209,176487521959984),(1211,17114800364),(1214,1771072099553237975048),(1219,1044949476249747589),(1221,3800308532600855928854),(1222,27649359920),(1223,4685909891718528237593),(1233,7248551953),(1234,8486470663288422318214),(1237,101165338599559),(1238,1720444883556876350),(1240,262474119257666047147497807878),(1246,6004048859930054122425796314603556),(1249,210563859578960),(1252,118210789040263),(1253,828762948696596519),(1254,10330568524685056909337),(1255,53332421566486),(1266,17114521753),(1267,15237433991081979469849),(1271,125908175888532),(1274,6789090952341408063624),(1277,118211594543254),(1283,32038969397186930246066182),(1287,1720444884832075831),(1289,14899929286),(1290,14899929223),(1292,17114800312),(1299,1148519072331612326),(1305,119687567288493311217205314),(1309,1143996227424518168),(1310,88520953921552),(1315,15435874357),(1316,1687580),(1318,12101528030949210136644),(1321,100615448461408),(1322,7932928714642595979400),(1328,136351724003460),(1331,140754199961753),(1333,33249260523574189116170278),(1334,572013784035156041),(1338,136349710737540),(1339,1261055728110739476),(1342,13490512007),(1352,1616862092127354942),(1353,1657385142521823249),(1354,21475344401),(1357,693278460969210140873755639814),(1358,1932095923027591238),(1360,9187527987482803634230),(1361,140754602811582),(1362,52780115107861),(1367,75264081699521383719772214),(1382,224857241894961),(1389,28991823966),(1391,1819524075560353845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2738181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x134442b802d0935 0x270c25d40398036 0x5840c98096820b 0x25e149829b0d46) (w 0x46611c841502c1 0x8ac0c981510556 0xc8208dc64f0d46 0x111403584bf1282)) (q (w 0x14dc29d85b70baa 0x55c10686e70486 0x9cc0f1815903b6 0x113435b86eb022e) (w 0x25c01680010dd2 0xe4372811b0de2 0x1ae02c86050036 0x8042d984450f1d))) (q (q (w 0x23c19c885f0b26 0x11343d58941067a 0x190c2f4411787a2 0x152c2cf830b120a) (w 0x1c2c14880208243 0x17a40b282e1034a 0xc2c463890503ea 0x173c2a5859f0fe2)) (q (w 0x4ba091c44d0baa 0x8040bb4129805a 0x23c1b585c303fe 0xcf423e82ef0176) (w 0x48c25d87ab1282 0xb422686b70dd6 0x2ee00086e9012e 0x17542e7817b0241)))) (q (q (q (w 0x5540c181170296 0x78c0ac81db027a 0x4a437380bb04e6 0x25c08d806b0186) (w 0x437486b70dd6 0x6c01680390de2 0xaa00dc8570dca 0x55c0154039835e)) (q (w 0x25e248815880d7 0x2ce05981830369 0x2ee06c80e30d9d 0x43c02180970749) (w 0x4bc015404381c6 0x38e00686f2812f 0x201a037c06f0055 0x36431e411782da))) (q (q (w 0x29b435440d98002 0x1a9c00686a08237 0x48e0d5802a8243 0x5a04cc0990e31) (w 0x3041c64129877a 0x4ae1df83008183 0x132a097c0010c79 0x10c43b841338002)) (q (w 0x4e6000827e826b 0xaa09ec2710055 0x1094015414382a2 0x546214802a8297) (w 0xaa0a9c41b0055 0x99c01541578842 0x20e041802a82b3 0xaa042c0850055))))) (q (q (q (q (w 0x1cc015407980f2 0x5560aa802a80e7 0xaa0adc2650055 0x684015415d8426) (w 0x5d60bd802a82df 0xaa0bbc1810055 0x68c015407d80fa 0x5ee0bf802a82f3)) (q (w 0xaa016c02d0055 0x63c0c6402b835a 0x57e0c7815e82ff 0x10aa0c0c18f0859) (w 0x63c1104183831e 0xfcc0eb815e830b 0x4f424e415f87de 0x636016849c8317))) (q (q (w 0x2ba0c7c17b0041 0x1c220c8c2b108ba 0xe9a0c9c7110002 0x168c0b5419981be) (w 0x1c07b41a18ba6 0x5bc415802081ef 0x5be0ad807900de 0x5aa0d1c0790d91)) (q (w 0x12a0b5c3ad05c2 0x12e1bf889113f6 0x62a06ac0db01a9 0xb7c263418b8296) (w 0x4ce1e080df0266 0x4f40d2c1510939 0x6b6072804a8357 0x12441c081890041)))) (q (q (q (w 0x2561bf80948313 0xfa0d7c15505a9 0x5440c6403f85f6 0x6fe16e87d48373) (w 0xea20e8c1810939 0x1bb414783ad02ca 0x75e22687a90e8e 0xaa0ecc2dd0469)) (q (w 0x5540f1402b83ea 0x52c15640b98172 0xb540c4824683b7 0x9840c4c2e5056a) (w 0x225c4e4802083c3 0x2fc018823083cb 0xeb454889048063 0x79e44887c505c2))) (q (q (w 0x5840eb82931319 0x262a0f4c1cf01e2 0x5640d241eb840a 0x57e246815e83e7) (w 0x5fa0fac37f1349 0x3ac13c825703da 0x5bc43d40eb843e 0x1bc03c85c101ae)) (q (w 0x43c3d982b481af 0x35e06e80d7027a 0x283a0b7c13d1431 0x168427085d1034e) (w 0x1bf401a844d0b46 0x35c352816f05ce 0x437a83d10dae 0xe0401040358186)))))) (q (q (q (q (q (w 0x68c087895f00de 0x76c09e86f3006a 0x63a01ac7b3056a 0x35e3af875d043e) (w 0x10ca01ac1ab0069 0x1bf408e86a50f66 0x1bcc50c80010dea 0x5be01a849d0846)) (q (w 0x135c2d0802501c5 0x14cc29b879d0b26 0x5b40cd820f0f9e 0xd40b782690d4a) (w 0x2202012c0010dea 0x1bcc071c4a709a2 0x1a9401286fd001a 0x1bd40b782690336))) (q (q (w 0x17aa012c0350002 0x43c093804f05f2 0x138c127410d821a 0x15e415a810d0186) (w 0x10cc352816d0536 0x1b5c17380350336 0x1bf400086f5004a 0x5b400c410d8452)) (q (w 0x5be00086f50033 0x72409f81fd1379 0x11d41b384f4827f 0x9020bfc44d119a) (w 0x63e22687a90806 0x14442d8813f02fd 0x22a41dc80dd031e 0x6041eb8205038a)))) (q (q (q (w 0x5bc352826910f6 0xb9c11486fd021a 0x1bd401a80250dae 0x1bec32986bb0002) (w 0xe6c19f8398804b 0x5e40598020806b 0x72a06ec06f00f2 0x5540a18a530556)) (q (w 0x5643d9822b0ca6 0x1bc03c8020821b 0x4fe0a1822280f3 0x5740bd80f30585) (w 0x4fe0ae813e81e7 0xcba012c0250dc9 0x56c52a416f959a 0x16e02d836e82f3))) (q (q (w 0x181a0bfc2091525 0x86c0cf418f804a 0x34e069814e8347 0x10e15a804302f9) (w 0x2c09483411425 0x53e0ad81ac8253 0x1920adc2a91535 0xedc02b406586d6)) (q (w 0x2a542f2817e80af 0x69e22d80ae82fb 0x126208fc11f02f1 0xefc42a41ab8296) (w 0x3c07541ad8de6 0x1134082400f8002 0x1a5c01e81a081d7 0x162c251844303be))))) (q (q (q (q (w 0xf241dd822d0b06 0xf622683cb105a 0x4160ca887d01fd 0xfcc21f83cf1139) (w 0xcb4170802907ee 0x27ea014c2db130e 0x2c0e340bb8176 0x71600582a6832b)) (q (w 0x1c5a0e3c00b0555 0x2c12f41c98016 0x136005804c8397 0x7920edc00b0689) (w 0xdfc03f400b8016 0x7960eb85b083bf 0x11340eb85b102fd 0x11340f2847483af))) (q (q (w 0xdfc06f86bc83cb 0x7e40b487ca83db 0x452340918122 0x7e60a5849682d3) (w 0xdac0b180c300fd 0x27c319407f86fe 0x3aa04fc0030c3a 0x10d40d887150536)) (q (w 0x4c452440eb885e 0x1fc056809f06fe 0x1c740b4836b01d6 0x25203fc469071e) (w 0x1fc38e809589a2 0x27e06181de80ff 0x40f382930095 0x1fc430404b81e2)))) (q (q (q (w 0x14ec04f864080ff 0x11340f782e1020e 0x1a9437a86fd0536 0xdfc000809702b2) (w 0x7bc12481e6813f 0x2b6226837f0536 0x2b435281590095 0x27c37986f50dfa)) (q (w 0x1fc38e80950002 0x1c0d680c08097 0x3c43e2812f03ea 0x1bd437e80190d4a) (w 0x1fc1eb837f0002 0x6da003c04b0e3a 0x19c3798145154a 0x181c025807f000e))) (q (q (w 0x25403f86d700fe 0x1da40d040078e3a 0x1f141d6889105c2 0x47c3a5404b81be) (w 0xdac025407f829e 0x1c740038169073e 0x28f406f81108097 0x113414d828b02fa)) (q (w 0x1fc05686a4813f 0x437a80d900f2 0x12c37e818b0de6 0x1c4f2871d000e) (w 0x75c09385e68097 0x27c35080e502f2 0x1e409e86e30dae 0x279400086db01b2))))))) (q (q (q (q (q (q (w 0x12e003871d0096 0x1e60b48019073d 0x1d1c448816b0f89 0x1942d880df0f52) (w 0x19600086b10d52 0x1e403280e503bd 0x1c74003804b0f66 0x15c2032c00713ca)) (q (w 0x211c09389ab0b72 0x39413481e50dae 0x36437180190d42 0x1e610280010db6) (w 0x1d1424484d10265 0x1c025806500f2 0x1d52003c0870e3a 0x7cc2fe404b82a2))) (q (q (w 0x1444141803a80cb 0x5b438384430b92 0x5a00cc0190df2 0x11ec54e403b8292) (w 0x1e3203cc0a30342 0x2b6a011c02306c6 0x1fe0548145016a 0x188a04fc2e7022d)) (q (w 0xa2c315863314da 0x1bd404986a48147 0x6c00080a28127 0x28e3d9871d000e) (w 0x5a054c2af0201 0xe7409d40ad8786 0x2d617384a709a2 0x2d406680ad11d1)))) (q (q (q (w 0x18ac2f984d10966 0x1c74003801b0002 0xa1a056c0a30516 0x91449f81710aae) (w 0x273c45d87310b1e 0x273406684f70a02 0x2a435040b5841e 0x1b6c3018623016a)) (q (w 0x405686b30dba 0x1c00d80a309a2 0xafc00b40ad8e3a 0x5b4239844b016b) (w 0x126c173813d040a 0x299c145862b0c3a 0x6c05184d1015a 0x218438e8001000e))) (q (q (w 0x28f408840a38f66 0x3ec02984f6815b 0x28640c2815080a7 0x70c31984d1092e) (w 0x3d4000862b0c3a 0x2b7c01384de8183 0xed402980c70196 0x27bc014815e804f)) (q (w 0x1fc314842305ae 0xeec1ae8027014a 0x18b430f83b5089a 0x18ac06081f3040a) (w 0x134405440278002 0x30401386330053 0x203c06180ac804f 0x18cc1da844d0496))))) (q (q (q (q (w 0x18940258085027a 0x431585f3000e 0x38c00c404b8e3a 0x18ac00686290096) (w 0x6638e85f30002 0x29ac3bb81650381 0x18cc10283b5089a 0x43158a1903e6)) (q (w 0x1874160862904d2 0x1c7401385f30032 0xa2c00386250146 0x16430240078f66) (w 0x9e01486fc8033 0x12e03e80730041 0x35c029c0ed0041 0x1f609085fc80e7))) (q (q (w 0x17a032c0650c05 0x155a02fc23d0006 0xccc479896b06be 0x1c0cd804280ff) (w 0x76400b80bb0087 0x78a051c00706fe 0x1c15a806b04d6 0x1c3409c879a8153)) (q (w 0x1b84102836b14da 0xed425980a9001a 0x40c36d40ad800e 0x1d9c00885ec8177) (w 0xed414d80bb09ca 0x340f040bb800e 0x46c09040c1800e 0x40cd80bb0182)))) (q (q (q (w 0x3415a83d7015a 0x1ea056c0070152 0x146c15b828d01a6 0x18c41e6858f0a96) (w 0x1c441eb809f00c2 0x1b84054836b040a 0xad413786af001a 0x22cc0574061800e)) (q (w 0xf343fa845b0b1e 0xdac030870d002e 0x343708719040a 0x3602c80ad0152) (w 0x66c50c800503c5 0x16415a80ad001a 0x360518025000e 0x25a012c49103b9))) (q (q (w 0xca2030c007005a 0x1d417d8423007e 0x2a01fc00705ae 0x8640e78031001e) (w 0x245c05f81be80eb 0x18404bc00703be 0xa6c226823e80c3 0x27c0f485fc813f)) (q (w 0x1c10280010c16 0x180c04a86130c0e 0x1840068611007e 0x30c14d81ea813f) (w 0x8140f481df0d42 0xfc00086e30db6 0xdfc0968007012a 0x6ec03a86a48147)))))) (q (q (q (q (q (w 0x1bf437a8067040a 0xfc04a80a30dae 0x18404f80970002 0x3e4357403f800e) (w 0x1d0a030c0070386 0x540a986af029a 0x1b841da80610e1a 0x184437d80070026)) (q (w 0x18601f86ef001a 0xb2c3ee87db1499 0x1b84012836b071a 0x58a012c0070026) (w 0x5740394075819a 0x2dc05f80750d5e 0xdac0358025014a 0x9600380130dc2))) (q (q (w 0x2940c880e70329 0x1abc13680750fea 0x1c341e9801502a6 0x4c370836b004a) (w 0xfc377800d0c22 0x1c030871900d6 0x2f435740258df6 0x1b841ec870d002a)) (q (w 0x1bbc00686110026 0x1bec0038025007e 0x59402781228027 0x3a200ac4e7062a) (w 0x1e8c0c7861314da 0x4305802d0296 0xb9403e4025800e 0xed453681030ec2)))) (q (q (q (w 0xf5c00380010c16 0x63c006801b004a 0x1d52030c03f0026 0xdac24140738ec2) (w 0x184c268820500e6 0xf5c012818f00c2 0x4c01f801b001a 0x9600381b8801b)) (q (w 0x1a82030c00701f1 0x436d86d70386 0x140400e804880e7 0xdac1e5858f0b06) (w 0xed453686a9019a 0x9403080730126 0xfc00d800d0002 0x6f42f040498026))) (q (q (w 0xb5c0e5835d008a 0xb9400386a1155e 0x1ce00381c3076a 0x1cc55081cf06b1) (w 0x1c1da83d70386 0x33409b85ec80e7 0x72c17286a9008a 0x1cc36d82d70846)) (q (w 0x1ce0038001076a 0x5b42f5820706c1 0xb943528045019a 0x1bd416b84230396) (w 0x1c00080730dae 0xdac03387c280e7 0xf2c390827a80fb 0xdac03e86a9039e))))) (q (q (q (q (w 0x19c00083b514da 0xa94026407d800e 0x73c15d8a5302c2 0x1bd442086a50432) (w 0x4024807300fa 0x4c01f801b001a 0x943974049800e 0x136003802d0296)) (q (w 0x73446083610be1 0xb5c21181cb0eaa 0xa4c2864073800e 0x5b403986e303d6) (w 0x1ac2026c04d019a 0x1c21182e50eaa 0x1b8c0f886a080e7 0x1c3a039c00700e6))) (q (q (w 0x1cc02686db0a7e 0xdac00a404d8002 0x2104035802d0296 0x5600382e7019a) (w 0x52c3d180610d61 0x541ec8007005a 0x6c0068049009a 0x6aa00ac013007e)) (q (w 0x7c43528841005a 0x13400a86fd09a2 0xfc00d800d0092 0x72200ac0070026) (w 0x3340fc819d075a 0x13440f8836b0d52 0x13400a870f0dea 0x400d800d0092)))) (q (q (q (w 0x36003803f0026 0x4941be803505e1 0xc2a8881106f6 0x10ca009c0cd047a) (w 0x1c0c64015800e 0x5d40d18194806b 0x1bc01c812303aa 0x2e40104039800e)) (q (w 0xe600380b30072 0xfe03680770041 0x6d2024c007033d 0x1c0f1404d800e) (w 0x1ae00380b680c3 0x862036c007017d 0x1c10d4073800e 0x1f6003822280ef))) (q (q (w 0x8ba049c0070455 0x1c3e34095800e 0x27e00382ac812f 0x8d2051c0070465) (w 0x1c0e940a9800e 0x260038008815b 0x8e2057c007030d 0x1c0a040b3800e)) (q (w 0x2e600382e2816f 0x9ea05dc0071475 0x1c15940bd800e 0x3060038290817f) (w 0xb1a050c0070141 0x1c16a40c7800e 0x34e00382b48197 0x66a06bc007039d)))))))) (q (q (q (q (q (q (q (w 0x1c00840d9800e 0xb6003802c8023 0x462071c00704d5 0x1c0aa40e5800e) (w 0x3a6003815c81cf 0x622075c0070285 0x1c06e40ed800e 0x3c6003813e81bb)) (q (w 0x3ca07ac00703d1 0x1c01840f3800e 0x1e00381ae8063 0x37c017803b12bd) (w 0x341bf80d30152 0xee0f68610805f 0xccc05581050631 0x8202fc58b00be))) (q (q (w 0x82054c0c1016e 0x132055c06b00da 0x252026c06d01ce 0x3cc026802100d6) (w 0x5ec054406b81d2 0x1cc07881c704b6 0x1aa05bc0e90153 0x1c8403f406b80e6)) (q (w 0x17a079c52302b6 0x152439884fb11e2 0x51a02fc5410a8a 0x1fc07985870192) (w 0x1fc4291820103f6 0x1b84318829b00be 0x1abc388803b010e 0xee37d86ef0006)))) (q (q (q (w 0x5437d80af0c21 0x1bbc006803b00d6 0x13c4fa85ee8077 0xf2c3a88114809f) (w 0x1ae073806080bf 0x1fe06080a10042 0x304010806d00d5 0xb400b812b00d7)) (q (w 0xb450a806a810f 0xec043801a8143 0x1cc018800a8037 0xc6021803a8017) (w 0x182a005c00f0015 0x3e0068609023a 0xbf2005c00b0bf9 0x1b22021c44d02da))) (q (q (w 0x6641ff81db063a 0x1bfc07783ad01be 0x27c06c81810086 0x3e0068001001e) (w 0x3c04b80310015 0x6c057803b0036 0x3d4352400b801a 0x1bcc00d8205023a)) (q (w 0xec000800b0dea 0x2bc302400b801a 0x2c372801b00b2 0x34382400b801a) (w 0x6e0718610801f 0xc62f7806900fd 0xee074817b00d5 0x1cc0268a61016d))))) (q (q (q (q (w 0x952021c6af01d2 0x1cc01d80f1038e 0x14841e281f68077 0x16614683b5050a) (w 0x1a638883b505ea 0x17ba043c0d70129 0x17442db817f0022 0xa6c1da844d135a)) (q (w 0xe40738a74812b 0x43c04a870d02ae 0x184406986e1010a 0x2c00d84b309a6) (w 0xf6c166816e8073 0x1eac23c808f08ee 0x164c3a385b70eea 0x11542c285830b12))) (q (q (w 0x26402b83cb00be 0x3c388803906d6 0x8f400183b50966 0x180201cc00b0536) (w 0xed4066898f008e 0xe2023c29b0016 0xed4023800f01de 0x10e02180398016)) (q (w 0x18c202bc0150c21 0x1abc021805700d2 0x69201cc00b0072 0x1bfc36c80d90206) (w 0x10e00680010c12 0x15e00080250db5 0xed437f8a6d0085 0x179a021c00d0002)))) (q (q (q (w 0xb406980250022 0x1a6041894880bf 0x180c2eb8151045a 0x167c48282e100be) (w 0x11344d6880f0b9e 0xa6c00583b514da 0x160c06187b480bf 0xdac06e83cb021e)) (q (w 0x182c0698057006a 0x2c1da829b00be 0x2c021802d0002 0x10a01ac0470072) (w 0xe400583b501de 0x1b6201ac047006a 0x1a9c37f81f314da 0x3b2021c00d0002))) (q (q (w 0x943508007800e 0x1c354404780ca 0x11c1868a6d0c16 0x5430440078002) (w 0x178200ac00d0d4e 0x81405883710022 0x406980870d52 0xa4c4e5895c8023)) (q (w 0x21c03680ab01ca 0x442fe860b00e6 0x5404b8001076a 0x1a401e4007800e) (w 0x5440f986ab0bc2 0x4401d86a08023 0x1134536802d101e 0xed4021807905c2)))))) (q (q (q (q (q (w 0x401d86a88023 0xe401a8011005a 0xa4c07240118016 0x814043877700da) (w 0x1e3a00ac00d0d4e 0xee1da828d0082 0x187404380b30155 0xa4c14e82970076)) (q (w 0x1e041dd877706d2 0x1e415e83b5040a 0xed42268023002a 0xadc42c80e0802b) (w 0x1b4072829300b2 0x18ac102808705e6 0x5435487090d86 0x440038001076a))) (q (q (w 0x1e01c800b006a 0x13dc0b88a0714ed 0xb9c1fe84e705da 0x12c0154011819a) (w 0x281c0a880c110b6 0xb436b816502e2 0xa6c00882c905da 0x1aec0c7811d019a)) (q (w 0x1bcc226838f0dee 0x1bec31380010dea 0x2e00680070016 0xadc0b280c50a81) (w 0x394529829304b2 0x81406b807300da 0x1bd400586a5021a 0x21c00386fb0002)))) (q (q (q (w 0x1c37d800b0d4a 0x2a40048052800f 0x35c03981f3009a 0x2e07e815a8013) (w 0xff2008c02d0035 0x31c10540159362 0xbc308401b81ce 0x29d2011c0110032)) (q (w 0x38c042810f0036 0x1184182401b813a 0x3ac0ca808d02ea 0x18406d806f00ee) (w 0xae071806b017e 0xaa017c36b0ec9 0x27438c80ad0036 0x8c1c7861101c6))) (q (q (w 0x56a015c00707f2 0x2a01ac4510efe 0x169429d8501128a 0x5cc2918651006a) (w 0x834318802f0017 0x169c24986fb0dc2 0xc1fc83d506fe 0x1c44015800f07a2)) (q (w 0x1c6437786af094e 0x1d201ac00d000e 0x148c2d5865106d2 0x24fc05383908073) (w 0x13ec2c580fb003a 0x273c01c85450a92 0xc45d82ed0c62 0xac35780cd0e22))))) (q (q (q (q (w 0x184200ec6fb006a 0x2b4436401b8036 0x1f2015c0ab0042 0x5ec12a81c501d6) (w 0x3a4039804d0056 0xfe41ea801d0e32 0x1c6200ec00d000e 0xae00386ef0252)) (q (w 0x58c07f80550ca1 0xd40648070806b 0x148c3ee858f0a02 0x18c435787110006) (w 0x1b8437d836b0046 0x1b8437d802f0056 0x16c02740238056 0x148c26f82d10d8a))) (q (q (w 0x163c2c3854b0fa2 0x30c06880cf079a 0x34388870506d6 0xcc10681a88057) (w 0x143c398807f017e 0xbe2d585570a82 0x1c1422089a30061 0x3430880d30022)) (q (w 0x9744e7802e8063 0x1abc018801d0056 0x184406980030e22 0x6c37086310022) (w 0x1cb401b40118046 0x163c2c1853b0a02 0xa644f3401b819a 0xae1e385830036)))) (q (q (q (w 0xf3443c81fb0035 0x15041fd8014805f 0x273c01783690b56 0x5601583b3019a) (w 0xa6400d893f0365 0x273c01583b3002a 0x33400e87110c62 0xc35780230022)) (q (w 0xbc14c801a8063 0xc41b586310fba 0x4435787110006 0x289a008c6fb0046) (w 0x3a438c870d02ee 0x1c00e801100e6 0x1405d80608023 0x760038011005a))) (q (q (w 0x44011c02d1431 0x118c2a4401d803a 0xc378800b0142 0xdac38383d10e2a) (w 0x1bf4000870f0c66 0x1c00e86b10022 0x834024400b801a 0x18405280750016)) (q (w 0x1bf401286e306d6 0x1ac400e8011005a 0x8c0038005000e 0x24008400b8022) (w 0x1c62004c00d0016 0x14426f400b800e 0x7604987188023 0x8e05180290c21))))))) (q (q (q (q (q (w 0x340048841015d 0x406c81d0804b 0x140658612805b 0x364030402f800e) (w 0x1c00286130176 0x236c04485448063 0xf3401c893f1466 0x18cc4e7801b0056)) (q (w 0xa6417688bb0e2a 0x334000870f03d6 0x340038009015e 0x1bf435887190062) (w 0x352018c0070006 0xb4370403381ee 0xb6004800d0c06 0x7c00840358252))) (q (q (w 0x148c092807b032e 0x8142a5853b0a36 0x42a008c00902da 0x7e06980810066) (w 0x17bc1b8801111c9 0x1c340c18631003e 0x4600680090e22 0xdc414987651529)) (q (w 0x22c1e185ef099e 0x129c2ed801108b6 0x2e2008c019031e 0x1ae2008c01109a2) (w 0x5b41e880b50896 0x182430880010c16 0x3400482050022 0x1abc04b8a188023)))) (q (q (q (w 0xb401a80030022 0x17942d540118062 0x23c225893f08e2 0xa6414a84cf0036) (w 0x1c1410280150526 0xecc1d680cd139e 0x3405787110056 0x4c2b540198012)) (q (w 0x6c398872d127e 0xe414c805d0a82 0x5b4176898b12fa 0x273c01583b30032) (w 0x81438884a70c62 0x2405780cd0006 0xa4c0894013801a 0x33410280199316))) (q (q (w 0x6e004800d015e 0x18ac015809b0029 0x4c000801b0326 0x2400680af0006) (w 0xaa009c0110062 0x3342be8623075a 0x1b6c36e86d9015e 0x5600680090002)) (q (w 0x4400dc023005d 0x1400e80308023 0x4a43724005800e 0x2400680af0dae) (w 0xadc4b98976803b 0x13441028aa30526 0x5c00480b50896 0x4e00280130d5e))))) (q (q (q (q (w 0x406680190de9 0x81400986fb0d4a 0x240088005003a 0xb6453e80208027) (w 0xfc022832b065a 0x129c1ea818310da 0x6600680090052 0x760be88cf0ecd)) (q (w 0x24400e82770545 0x17bc0318371051a 0x1bec11e83f90032 0xabc25386310e22) (w 0x6600380090052 0x1c3400b83c3034d 0x5e01482af0032 0x4a00cc08f1065))) (q (q (w 0x4e0088005002e 0x1b8400a80290d41 0x4400986b30dae 0x27943774005800a) (w 0x25542d140118c22 0x4e004836b0e52 0x25943e8810909bd 0x3441e688790b0e)) (q (w 0x241b58205019e 0xa040b38134802b 0x1c00482050b86 0x5c14c8018802f) (w 0xa3400a825d139e 0x4c1b58205050a 0x4e31887110012 0x2c00886af001e)))) (q (q (q (w 0x2e00180050df6 0x1d54003809f0c25 0xc3400580010302 0x2e004800d000a) (w 0x1c143578013015d 0x3400480030df6 0x1ac4012870e8007 0x6043aa80070dfa)) (q (w 0xc3400580030002 0xe0068009000a 0x1b2c002400b8036 0x3e00786fb0012) (w 0x19c18784fd0179 0x126441b80270012 0x3c00080d70302 0x1418680030016))) (w 0x4800d000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u110 (R u106 Z2361 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2367 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2372 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2374 106) 110) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2738181 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 (R u32 Z1197 32) 56),(R (R Z2618 u52 52) u59 59),Z3927⟩,⟨Z185,(R u85 Z1493 85),(R u57 Z2927 57),(R Z4031 u60 60)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1809,Z3439,Z4142⟩,⟨Z971,(R u121 (R u106 Z2100 106) 121),Z3756,Z971⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1280 121),Z2683,(R Z3948 u78 78)⟩,⟨(R u65 Z446 65),Z1571,(R u57 Z3117 57),Z4053⟩,⟨(R u79 Z772 79),Z1860,Z3521,(R u79 Z772 79)⟩,⟨Z1025,(R (R Z2217 u108 108) u123 123),Z3789,Z1025⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1363 u28 28) u59 59),(R u56 Z2765 56),Z3989⟩,⟨(R Z506 u78 78),(R u37 (R u1 Z1678 1) 37),Z3239,Z4088⟩,⟨Z896,(R u37 Z1970 37),Z3614,Z896⟩,⟨(R u85 Z1068 85),(R u79 Z2427 79),Z3854,(R u85 Z1068 85)⟩⟩,⟨⟨Z157,Z1423,Z2852,Z4008⟩,⟨Z546,Z1765,Z3327,(R Z4111 u60 60)⟩,⟨Z932,(R u56 Z2017 56),Z3656,Z932⟩,⟨(R u21 Z1133 21),(R (R Z2565 u52 52) u58 58),Z3902,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 (R u32 Z1202 32) 56),Z2630,Z3932⟩,⟨(R u79 Z331 79),(R u32 (R u30 Z1511 30) 32),(R u121 Z2940 121),Z4037⟩,⟨Z612,Z1814,Z3491,Z4148⟩,⟨Z983,(R u106 Z2152 106),Z3761,Z983⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),Z2693,(R Z3953 u78 78)⟩,⟨Z462,(R u79 Z1595 79),(R u126 (R u121 Z3138 121) 126),Z4058⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z1868 u108 108),Z3564,(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1038,(R Z2222 u123 123),Z3817,Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1368,(R (R Z2802 u102 102) u120 120),Z3993⟩,⟨Z520,(R u101 (R u65 Z1704 65) 101),(R Z3259 u123 123),Z4092⟩,⟨Z901,(R u101 Z1985 101),Z3618,Z901⟩,⟨Z1076,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3875,Z1076⟩⟩,⟨⟨Z172,Z1430,(R u56 Z2862 56),Z4016⟩,⟨(R u79 Z551 79),Z1774,Z3337,Z4126⟩,⟨Z943,(R u56 Z2025 56),Z3663,Z943⟩,⟨(R u21 Z1144 21),Z2577,Z3908,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),(R Z2644 u123 123),(R Z3937 u60 60)⟩,⟨(R Z378 u16 16),(R (R u30 Z1525 30) u62 62),(R u121 Z2944 121),Z4042⟩,⟨(R Z616 u108 108),(R (R Z1839 u44 44) u52 52),Z3508,(R Z4156 u60 60)⟩,⟨(R Z1010 u28 28),Z2181,Z3775,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1328,(R u37 (R u21 Z2716 21) 37),(R (R Z3958 u60 60) u78 78)⟩,⟨(R Z484 u42 42),(R u79 Z1599 79),(R u126 (R (R Z3206 u94 94) u122 122) 126),Z4064⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3572,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1044 21),Z2385,Z3826,(R u21 Z1044 21)⟩⟩,⟨⟨Z147,Z1373,(R u56 Z2813 56),(R Z3999 u112 112)⟩,⟨Z532,Z1728,(R u126 Z3291 126),Z4101⟩,⟨Z920,(R u101 Z1995 101),Z3635,Z920⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u57 Z2490 57),Z3884,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨Z176,Z1440,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4021⟩,⟨(R u79 Z557 79),Z1788,Z3399,Z4132⟩,⟨Z954,(R u56 Z2031 56),Z3680,Z954⟩,⟨(R u85 Z1170 85),(R Z2589 u122 122),Z3917,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),Z2676,(R Z3943 u78 78)⟩,⟨Z406,(R u32 Z1558 32),(R (R Z3100 u122 122) u123 123),(R Z4047 u60 60)⟩,⟨(R (R (R Z669 u69 69) u78 78) u109 109),Z1847,Z3514,(R Z4166 u60 60)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3783,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1339 u94 94) u122 122),(R u101 (R u85 Z2742 85) 101),Z3983⟩,⟨Z499,Z1659,(R (R Z3232 u59 59) u64 64),Z4084⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z3578,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1062 85),Z2394,Z3830,(R u85 Z1062 85)⟩⟩,⟨⟨Z153,(R Z1391 u123 123),Z2832,Z4003⟩,⟨Z542,(R u106 Z1753 106),Z3321,Z4106⟩,⟨Z925,(R u101 Z2000 101),Z3651,Z925⟩,⟨(R u85 Z1112 85),Z2560,(R Z3896 u78 78),(R u85 Z1112 85)⟩⟩,⟨⟨Z181,(R u85 Z1484 85),(R u57 Z2923 57),Z4026⟩,⟨(R (R Z586 u16 16) u28 28),Z1799,Z3433,(R Z4136 u112 112)⟩,⟨Z962,(R u57 Z2076 57),Z3721,Z962⟩,⟨(R u56 Z1189 56),Z2594,Z3922,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1199 32),(R (R Z2619 u52 52) u59 59),Z3928⟩,⟨Z186,(R u32 (R u30 Z1501 30) 32),(R u57 Z2928 57),Z4033⟩,⟨Z594,Z1811,Z3447,Z4143⟩,⟨Z972,(R u121 Z2106 121),Z3758,Z972⟩⟩,⟨⟨(R u1 Z43 1),Z1282,Z2687,(R Z3949 u78 78)⟩,⟨Z455,(R Z1579 u15 15),(R u57 Z3118 57),Z4055⟩,⟨(R u79 Z775 79),(R Z1865 u108 108),Z3522,(R u79 Z775 79)⟩,⟨Z1031,(R (R Z2219 u108 108) u123 123),Z3791,Z1031⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u28 28) u59 59),(R u56 Z2766 56),Z3990⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),Z3246,Z4089⟩,⟨Z897,(R u37 Z1971 37),Z3615,Z897⟩,⟨(R u85 Z1069 85),(R u79 Z2428 79),Z3861,(R u85 Z1069 85)⟩⟩,⟨⟨Z158,Z1424,(R Z2854 u120 120),(R Z4011 u60 60)⟩,⟨Z547,Z1770,Z3328,Z4113⟩,⟨Z934,(R u56 Z2019 56),Z3658,Z934⟩,⟨(R u21 Z1140 21),(R (R Z2567 u52 52) u58 58),Z3904,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1232 u96 96) u120 120),Z2636,Z3933⟩,⟨(R u79 Z335 79),(R u32 (R u30 Z1512 30) 32),(R u121 Z2941 121),Z4038⟩,⟨(R Z613 u108 108),Z1817,Z3500,Z4149⟩,⟨Z984,(R u110 (R u106 Z2161 106) 110),Z3762,Z984⟩⟩,⟨⟨(R u65 Z65 65),Z1316,(R Z2695 u120 120),(R Z3954 u78 78)⟩,⟨Z470,(R u79 Z1596 79),(R u121 Z3144 121),Z4059⟩,⟨Z830,(R Z1869 u108 108),Z3568,Z830⟩,⟨Z1039,(R Z2299 u46 46),Z3820,Z1039⟩⟩,⟨⟨(R u65 Z130 65),Z1369,Z2806,Z3994⟩,⟨Z521,Z1712,(R Z3260 u123 123),Z4093⟩,⟨Z903,(R u101 Z1986 101),Z3619,Z903⟩,⟨(R u30 (R u21 Z1078 21) 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3880,(R u30 (R u21 Z1078 21) 30)⟩⟩,⟨⟨Z173,Z1434,(R u56 Z2863 56),Z4017⟩,⟨Z554,Z1782,Z3339,Z4127⟩,⟨Z944,(R u56 Z2028 56),Z3665,Z944⟩,⟨(R u85 Z1156 85),Z2580,(R Z3909 u112 112),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),(R Z2645 u123 123),Z3939⟩,⟨(R Z379 u16 16),Z1553,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4043⟩,⟨(R Z617 u108 108),(R (R Z1842 u44 44) u52 52),Z3509,(R Z4157 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2183,Z3776,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z88,(R (R Z1336 u94 94) u122 122),(R u37 (R u21 Z2719 21) 37),(R Z3960 u78 78)⟩,⟨Z488,(R Z1601 u96 96),Z3211,Z4079⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z3574,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2387,Z3827,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z149,Z1375,(R u56 Z2814 56),(R Z4000 u112 112)⟩,⟨(R Z538 u15 15),(R Z1734 u42 42),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4102⟩,⟨Z922,(R u101 Z1996 101),Z3639,Z922⟩,⟨(R u85 Z1103 85),(R u121 Z2516 121),Z3885,(R u85 Z1103 85)⟩⟩,⟨⟨Z177,(R Z1441 u96 96),(R (R u56 Z2883 56) u64 64),Z4022⟩,⟨Z558,Z1796,Z3417,(R Z4133 u112 112)⟩,⟨Z956,Z2044,Z3716,Z956⟩,⟨(R u85 Z1171 85),(R Z2591 u122 122),(R Z3918 u78 78),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),Z2677,(R Z3944 u78 78)⟩,⟨(R u1 Z408 1),(R u32 Z1560 32),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4049⟩,⟨(R u30 Z688 30),Z1851,Z3515,(R u30 Z688 30)⟩,⟨Z1017,(R (R Z2194 u44 44) u59 59),Z3784,Z1017⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1340 u94 94) u122 122),(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨(R u106 Z500 106),(R u37 (R u1 Z1666 1) 37),(R (R Z3233 u59 59) u64 64),(R Z4085 u112 112)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1915 37),Z3579,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1064 85),Z2399,Z3831,(R u85 Z1064 85)⟩⟩,⟨⟨Z154,(R Z1392 u123 123),Z2849,Z4004⟩,⟨(R u79 Z543 79),Z1754,Z3322,Z4107⟩,⟨Z927,Z2009,Z3652,Z927⟩,⟨Z1129,(R (R Z2562 u52 52) u58 58),Z3899,Z1129⟩⟩,⟨⟨Z182,(R u85 Z1487 85),(R u57 Z2924 57),Z4027⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1800,Z3434,(R (R Z4138 u60 60) u112 112)⟩,⟨Z968,(R u57 Z2080 57),Z3722,Z968⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2613,Z3923,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u32 Z1200 32) 56),(R Z2620 u59 59),Z3930⟩,⟨Z187,(R u32 (R u30 Z1503 30) 32),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4034⟩,⟨Z599,Z1812,Z3452,(R Z4145 u60 60)⟩,⟨Z980,(R u110 (R u106 Z2148 106) 110),Z3759,Z980⟩⟩,⟨⟨(R u1 Z44 1),Z1288,Z2688,(R Z3951 u78 78)⟩,⟨Z459,(R u79 Z1591 79),(R u57 Z3124 57),(R Z4056 u112 112)⟩,⟨(R u79 Z776 79),(R Z1866 u108 108),Z3524,(R u79 Z776 79)⟩,⟨Z1036,(R (R Z2220 u108 108) u123 123),Z3792,Z1036⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1365 u28 28) u59 59),(R Z2778 u62 62),Z3991⟩,⟨Z515,(R u101 (R u65 Z1698 65) 101),Z3252,Z4090⟩,⟨Z898,(R u37 Z1974 37),Z3616,Z898⟩,⟨(R u85 Z1073 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3866,(R u85 Z1073 85)⟩⟩,⟨⟨Z160,Z1428,(R Z2855 u120 120),(R Z4012 u60 60)⟩,⟨Z548,Z1771,Z3333,(R Z4124 u112 112)⟩,⟨Z936,Z2022,Z3660,Z936⟩,⟨(R u21 Z1142 21),Z2571,Z3905,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1235,(R Z2641 u123 123),Z3934⟩,⟨(R u79 Z343 79),(R u32 (R u30 Z1514 30) 32),(R u121 Z2942 121),Z4040⟩,⟨(R Z614 u108 108),Z1818,Z3501,(R Z4151 u60 60)⟩,⟨Z985,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3763,Z985⟩⟩,⟨⟨(R u65 Z69 65),Z1317,(R Z2696 u120 120),(R Z3955 u78 78)⟩,⟨Z471,Z1597,(R u126 (R u110 Z3187 110) 126),Z4060⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u108 108),Z3569,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1040,Z2382,Z3823,Z1040⟩⟩,⟨⟨Z139,Z1370,(R u56 Z2811 56),Z3997⟩,⟨Z522,Z1724,(R Z3262 u123 123),(R Z4097 u60 60)⟩,⟨Z906,(R u101 Z1987 101),Z3620,Z906⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3881,(R u21 Z1080 21)⟩⟩,⟨⟨Z174,Z1435,(R u56 Z2869 56),Z4018⟩,⟨(R u79 Z555 79),Z1785,Z3341,Z4128⟩,⟨Z945,Z2029,Z3668,Z945⟩,⟨(R u85 Z1166 85),Z2583,Z3911,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),(R Z2646 u123 123),(R Z3941 u78 78)⟩,⟨Z402,(R u32 Z1554 32),Z3096,Z4044⟩,⟨Z625,(R (R Z1843 u44 44) u52 52),Z3510,Z4160⟩,⟨(R (R Z1013 u28 28) u52 52),Z2188,Z3780,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1337 u94 94) u122 122),(R u37 (R u21 Z2720 21) 37),Z3981⟩,⟨(R u106 Z489 106),(R u32 (R u30 Z1608 30) 32),Z3226,Z4080⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3575,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1060 85),Z2388,Z3828,(R u85 Z1060 85)⟩⟩,⟨⟨Z150,(R Z1389 u123 123),(R u56 Z2815 56),Z4001⟩,⟨(R u79 Z539 79),(R Z1737 u42 42),Z3317,Z4104⟩,⟨Z923,(R u101 Z1997 101),Z3641,Z923⟩,⟨(R u85 Z1106 85),Z2537,Z3886,(R u85 Z1106 85)⟩⟩,⟨⟨Z178,(R Z1445 u96 96),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4024⟩,⟨Z565,Z1797,Z3427,(R Z4134 u112 112)⟩,⟨Z957,(R (R (R Z2061 u102 102) u112 112) u120 120),Z3718,Z957⟩,⟨Z1182,(R Z2592 u122 122),Z3920,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),Z2681,(R Z3945 u78 78)⟩,⟨(R u65 Z434 65),(R u32 Z1562 32),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4051⟩,⟨(R (R Z693 u16 16) u46 46),Z1854,Z3517,(R (R Z693 u16 16) u46 46)⟩,⟨Z1019,(R (R Z2195 u44 44) u59 59),Z3786,Z1019⟩⟩,⟨⟨(R u1 Z104 1),Z1341,(R u101 (R u85 Z2746 85) 101),Z3985⟩,⟨(R u106 Z501 106),(R u37 (R u1 Z1672 1) 37),(R (R Z3234 u59 59) u64 64),(R Z4086 u112 112)⟩,⟨Z883,Z1958,Z3602,Z883⟩,⟨(R u85 Z1065 85),Z2425,Z3832,(R u85 Z1065 85)⟩⟩,⟨⟨Z155,(R Z1393 u123 123),Z2850,Z4006⟩,⟨(R u79 Z544 79),(R u106 Z1758 106),Z3323,Z4108⟩,⟨Z929,Z2011,Z3653,Z929⟩,⟨(R u21 Z1130 21),(R (R Z2563 u52 52) u58 58),Z3900,(R u21 Z1130 21)⟩⟩,⟨⟨Z183,(R u85 Z1488 85),(R u57 Z2925 57),Z4028⟩,⟨(R (R Z589 u28 28) u44 44),Z1801,Z3436,(R Z4140 u112 112)⟩,⟨Z969,(R u57 Z2083 57),Z3724,Z969⟩,⟨(R u32 Z1193 32),(R (R Z2615 u52 52) u59 59),Z3924,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z1201 56),Z2623,(R Z3931 u112 112)⟩,⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R u30 Z1506 30),(R u121 Z2939 121),Z4036⟩,⟨Z605,Z1813,Z3488,Z4147⟩,⟨Z982,(R u110 (R u106 Z2150 106) 110),Z3760,Z982⟩⟩,⟨⟨(R u65 Z63 65),(R u30 Z1305 30),Z2689,(R (R Z3952 u78 78) u112 112)⟩,⟨Z460,Z1592,(R u126 (R u121 Z3132 121) 126),Z4057⟩,⟨(R u79 Z808 79),Z1867,Z3525,(R u79 Z808 79)⟩,⟨Z1037,(R (R Z2221 u108 108) u123 123),Z3816,Z1037⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u28 28) u59 59),(R u126 Z2797 126),Z3992⟩,⟨Z516,(R u101 (R u65 Z1703 65) 101),(R Z3258 u123 123),Z4091⟩,⟨Z899,Z1983,Z3617,Z899⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3868,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z161,Z1429,(R Z2856 u120 120),Z4015⟩,⟨(R u79 Z550 79),Z1773,Z3335,Z4125⟩,⟨Z941,(R u56 Z2023 56),Z3661,Z941⟩,⟨(R u21 Z1143 21),Z2574,Z3906,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1239 57),(R Z2642 u123 123),Z3935⟩,⟨(R Z349 u69 69),(R u30 Z1517 30),(R u121 Z2943 121),(R Z4041 u112 112)⟩,⟨(R Z615 u108 108),Z1822,Z3505,Z4153⟩,⟨Z989,Z2170,Z3764,Z989⟩⟩,⟨⟨(R u65 Z70 65),Z1322,(R u37 (R u21 Z2710 21) 37),(R Z3956 u78 78)⟩,⟨Z473,(R u79 Z1598 79),(R u126 (R u110 Z3198 110) 126),(R Z4062 u60 60)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z3570,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1041,Z2383,Z3825,Z1041⟩⟩,⟨⟨Z141,Z1372,(R u56 Z2812 56),Z3998⟩,⟨Z528,Z1725,(R Z3263 u123 123),(R Z4098 u60 60)⟩,⟨Z908,(R u101 Z1988 101),Z3632,Z908⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2488,Z3883,(R u30 (R u21 Z1081 21) 30)⟩⟩,⟨⟨Z175,Z1436,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4020⟩,⟨(R u79 Z556 79),Z1787,Z3397,(R Z4130 u60 60)⟩,⟨Z946,(R u56 Z2030 56),Z3670,Z946⟩,⟨(R u85 Z1168 85),(R Z2588 u122 122),(R Z3915 u60 60),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1251 57),Z2675,(R Z3942 u78 78)⟩,⟨Z404,(R u32 Z1557 32),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4045⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1844 u44 44) u52 52),Z3512,Z4161⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3782,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1338 u122 122),(R u101 (R u85 Z2736 85) 101),Z3982⟩,⟨(R u106 Z495 106),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3231,Z4083⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1909 37),Z3577,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1061 85),Z2390,Z3829,(R u85 Z1061 85)⟩⟩,⟨⟨Z151,(R Z1390 u123 123),Z2824,Z4002⟩,⟨Z541,(R u106 Z1752 106),Z3318,(R Z4105 u112 112)⟩,⟨Z924,(R u101 Z1998 101),Z3645,Z924⟩,⟨(R u85 Z1109 85),Z2541,Z3895,(R u85 Z1109 85)⟩⟩,⟨⟨Z180,(R u30 (R u21 Z1449 21) 30),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z4025 u112 112)⟩,⟨Z567,Z1798,Z3432,(R Z4135 u112 112)⟩,⟨Z959,Z2064,Z3719,Z959⟩,⟨(R u32 Z1187 32),(R Z2593 u122 122),Z3921,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1277 121),Z2682,(R Z3947 u78 78)⟩,⟨(R u65 Z441 65),Z1566,Z3105,Z4052⟩,⟨(R u79 Z760 79),Z1857,Z3519,(R u79 Z760 79)⟩,⟨Z1023,Z2207,Z3787,Z1023⟩⟩,⟨⟨(R u65 Z116 65),Z1358,Z2753,Z3986⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1677 1) 37),(R (R Z3236 u59 59) u64 64),Z4087⟩,⟨Z894,(R u37 Z1969 37),Z3610,Z894⟩,⟨(R u85 Z1066 85),(R u79 Z2426 79),Z3841,(R u85 Z1066 85)⟩⟩,⟨⟨Z156,Z1422,Z2851,Z4007⟩,⟨(R u79 Z545 79),(R Z1761 u102 102),Z3325,Z4109⟩,⟨Z930,Z2016,Z3654,Z930⟩,⟨(R u21 Z1131 21),(R Z2564 u52 52),Z3901,(R u21 Z1131 21)⟩⟩,⟨⟨Z184,(R u85 Z1490 85),(R u57 Z2926 57),Z4029⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1808,Z3437,Z4141⟩,⟨Z970,(R u121 (R u106 Z2093 106) 121),Z3733,Z970⟩,⟨(R u56 Z1195 56),(R (R Z2616 u52 52) u59 59),Z3926,(R u56 Z1195 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
