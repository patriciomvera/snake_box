import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2695774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 15906250925) (lf 14564384967) (lf 3457285)) (node (lf 1215997189231337478) (lf 103366442524820) (lf 193520556818512) (lf 3424567)) (node (lf 18790645768) (lf 21475344432) (lf 62129722662989) (lf 3539297)) (node (lf 30239321546759) (lf 14832738501) (lf 2040039) (lf 125353990062096))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 91277957943850287122137102) (lf 14967087323) (lf 3293463)) (node (lf 97316511015053) (lf 101717107974313) (lf 6913040483) (lf 3227973)) (node (lf 990895282853200012) (lf 6912925767) (lf 139104396091565) (lf 3244397)) (node (lf 8486322024707362447522) (lf 14027448519) (lf 16712016057) (lf 15436333158))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 3288670225) (lf 16980353243) (lf 3227943)) (node (lf 84672462880915) (lf 104466222637210) (lf 1062977070777794724) (lf 3293515)) (node (lf 417827) (lf 180325276237892) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 128105521160357) (lf 6510223377) (lf 1711436585126035516) (lf 15033172003))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 3959857203) (lf 6510338127) (lf 3178801)) (node (lf 5838659591) (lf 1135011022429913260) (lf 136905372803301) (lf 3539287)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 132507192107217) (lf 3539325)) (node (lf 1433763) (lf 14832836805) (lf 141303956250849) (lf 100066832859176)))) (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 16711885015) (lf 3211535)) (node (lf 96217938927759) (lf 1499191) (lf 123709890961617) (lf 3359035)) (node (lf 10671579283) (lf 1613893) (lf 62129722466349) (lf 3391845)) (node (lf 56628540203047) (lf 15906480269) (lf 1892535) (lf 131951059927056))) (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 68725987057755) (lf 3424537)) (node (lf 7674638256168252850316) (lf 101717040857256) (lf 59930162274341) (lf 3227975)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 8855504637150434525356) (lf 3244399)) (node (lf 26940786663461) (lf 16040845519) (lf 1024123) (lf 16644292728))) (node (node (node (lf 1543626759) (lf 15772418144) (lf 1543626759) (lf 1543626759)) (lf 91882494582086001678942224) (lf 139103322218701) (lf 3408169)) (node (lf 1243022085866012676) (lf 68723570860085) (lf 61029808136231) (lf 3457359)) (node (lf 1351717) (lf 180325276221448) (lf 1080995317913796814) (lf 3449251)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 139104060407996) (lf 15435874339))) (node (node (node (lf 2751602697) (lf 16108052592) (lf 2751602697) (lf 2751602697)) (lf 92484965266054652776169490) (lf 123710025195735) (lf 3162419)) (node (lf 10256777044238822162438) (lf 4228309039) (lf 1080992019110461608) (lf 3293533)) (node (lf 125905692598437) (lf 1679437) (lf 9445818464107210014896) (lf 3441023)) (node (lf 1925307) (lf 14765719700) (lf 3162371) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 1794139) (lf 3358995)) (node (lf 113811198828687) (lf 1396149973036711958) (lf 123709622460577) (lf 3375425)) (node (lf 120409073901723) (lf 1459221259950268420) (lf 68726792233005) (lf 3539301)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 3080313) (lf 1335454))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 1567320846489067610) (lf 3244315)) (node (lf 1543675923) (lf 1531963) (lf 1603336999258325028) (lf 3424585)) (node (lf 8191210140077751713934) (lf 127007486173319) (lf 7584211047) (lf 3375473)) (node (lf 1333091880732508196) (lf 6510223439) (lf 1007675) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 1810637) (lf 3522857)) (node (lf 12147925125) (lf 68723570810925) (lf 1612349146650951718) (lf 3162451)) (node (lf 29139809902597) (lf 876635) (lf 62129856946225) (lf 3187075)) (node (lf 385069) (lf 132505178579089) (lf 7449862207) (lf 1925283))) (node (node (node (lf 92918464454791) (lf 16913358972) (lf 92918464454791) (lf 92918464454791)) (lf 33538661720085) (lf 123710025097375) (lf 3375413)) (node (lf 100615985488007) (lf 4228309039) (lf 893035) (lf 3293535)) (node (lf 125906229502117) (lf 5436448781) (lf 9445818463007429755056) (lf 10604380176)) (node (lf 4094042157) (lf 1761367) (lf 3252619) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 15772074038) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 6376087635) (lf 3227925)) (node (lf 10035244958226898321416) (lf 12819308727) (lf 9445746397716005191840) (lf 3506497)) (node (lf 14832328845) (lf 1026932878448541828) (lf 139104396091621) (lf 3457383)) (node (lf 100616656707719) (lf 5302181903) (lf 3080313) (lf 1597598))) (node (node (node (lf 11074183301) (lf 14362173526) (lf 11074183301) (lf 11074183301)) (lf 3288703017) (lf 139103322218715) (lf 3227941)) (node (lf 5570224147) (lf 4228341811) (lf 129757943210180) (lf 3162443)) (node (lf 15100813457) (lf 5436399685) (lf 7584210991) (lf 3482023)) (node (lf 97318121824421) (lf 7583965261) (lf 1711436586065690716) (lf 1597475))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 797232803100295312) (lf 53332690034775) (lf 3260715)) (node (lf 1237015) (lf 12685058221) (lf 128108608659625) (lf 3359063)) (node (lf 55528894341157) (lf 1794253) (lf 1657386792662171696) (lf 3416479)) (node (lf 1433773) (lf 1080978823360118928) (lf 210014103650366) (lf 16644333688))) (node (node (lf 9731940485) (lf 1387141674136010772) (lf 1843297) (lf 3506485)) (node (lf 1543675913) (lf 4228358193) (lf 1941739) (lf 3440993)) (node (lf 8412526040113556504708) (lf 100344827939109294114897932) (lf 811091) (lf 100065222246416)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3326211) (lf 13087703092))))) (node (node (node (node (node (lf 155653) (lf 12080472116) (lf 155653) (lf 155653)) (lf 12684992677) (lf 14564384919) (lf 3514795)) (node (lf 1216014783430647814) (lf 101167217803412) (lf 193520556802128) (lf 3473719)) (node (lf 155035032051730) (lf 21475328048) (lf 62129722662957) (lf 3195235)) (node (lf 56628540153895) (lf 15906480325) (lf 2040023) (lf 126453501706256))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 14967070875) (lf 3326231)) (node (lf 6493974569610265067656) (lf 136901614297269) (lf 13060772241828668530722) (lf 3293509)) (node (lf 990895282450497676) (lf 5839052807) (lf 139104127590605) (lf 3309933)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 16711884985) (lf 1294443))) (node (node (node (lf 1543577607) (lf 125359358771296) (lf 1543577607) (lf 1543577607)) (lf 7583703081) (lf 15101305037) (lf 3309863)) (node (lf 1220629) (lf 1548349) (lf 1892455) (lf 3342667)) (node (lf 811043) (lf 1477224662940811272) (lf 132507192058063) (lf 3375481)) (node (lf 128105521225897) (lf 7583965201) (lf 140754468831452) (lf 15033720928))) (node (node (node (lf 1140924421) (lf 136354877866086) (lf 1140924421) (lf 1140924421)) (lf 3557187603) (lf 6376087639) (lf 3211569)) (node (lf 5838921751) (lf 1564735) (lf 132506789388457) (lf 3490139)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 132507057660081) (lf 3359103)) (node (lf 1532079) (lf 14832836757) (lf 141304157634800) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 136904298930391) (lf 3244303)) (node (lf 113810124972175) (lf 30239992635415) (lf 141302345474257) (lf 3391803)) (node (lf 12550660251) (lf 6778626117) (lf 68726792429645) (lf 3424613)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 1761463) (lf 136349106503696))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 68725987057741) (lf 3473689)) (node (lf 7674638256168252850312) (lf 136351858475188) (lf 1603340847750594628) (lf 3293511)) (node (lf 8191210140627843104918) (lf 12027736550504854511622) (lf 9298240007368015970476) (lf 3285391)) (node (lf 26940786663433) (lf 14966972559) (lf 8389615707) (lf 16912728188))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 97318524493969) (lf 15101305037) (lf 3424553)) (node (lf 12147925139) (lf 4094074925) (lf 1612349146651181126) (lf 3211601)) (node (lf 29140078370853) (lf 745549) (lf 1076488969238724782) (lf 3473785)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 1153060608667254972) (lf 15436374118))) (node (node (node (lf 139273) (lf 16643981419) (lf 139273) (lf 139273)) (lf 1482805) (lf 123710025195679) (lf 3195187)) (node (lf 100615985488019) (lf 516151) (lf 1117020816129425576) (lf 3342685)) (node (lf 99517145063557) (lf 5436448837) (lf 8892402629997261095088) (lf 3473791)) (node (lf 1053944579064430754) (lf 14497120404) (lf 3187075) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 6376104027) (lf 3490067)) (node (lf 927837191354310790) (lf 1396146124410372118) (lf 141302345441441) (lf 3408193)) (node (lf 981886983952621714) (lf 15369609413) (lf 110016382146554406048989228) (lf 3359079)) (node (lf 100617059377319) (lf 7449747535) (lf 3080313) (lf 11275583528))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 3288719401) (lf 1567320846287716428) (lf 3293467)) (node (lf 3422724115) (lf 4228358203) (lf 1603340847750348836) (lf 3457353)) (node (lf 10805829777) (lf 1035945575865442498) (lf 62129856897103) (lf 3408241)) (node (lf 1333088032240467976) (lf 7583965263) (lf 2072701) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 132503030833321) (lf 2072797) (lf 3162411)) (node (lf 1220741) (lf 11658900734477227950124) (lf 1071984270166769830) (lf 3227987)) (node (lf 55528894308389) (lf 1486246157188972620) (lf 62129856716849) (lf 3219847)) (node (lf 483373) (lf 132506252353681) (lf 210014909087838) (lf 16107044899))) (node (node (node (lf 92918464454789) (lf 136355548954736) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136125476) (lf 122610245099679) (lf 3391797)) (node (lf 118208171532423) (lf 105015911309471) (lf 909419) (lf 3318163)) (node (lf 125906229436549) (lf 6241755205) (lf 1007715) (lf 10939924496)) (node (lf 3288702989) (lf 52232641470535) (lf 3260675) (lf 136350717116456)))) (node (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 8255168603) (lf 3277077)) (node (lf 10035389073414974177288) (lf 12416639127) (lf 9445746397716005126304) (lf 3522881)) (node (lf 12684894357) (lf 1630279) (lf 132507057823949) (lf 3506535)) (node (lf 127004935774343) (lf 7449862223) (lf 17249018089) (lf 14362591318))) (node (node (node (lf 13221666949) (lf 15772336214) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 15101305051) (lf 3309861)) (node (lf 82814444134824463330082835) (lf 94905178124558541550665754) (lf 129757943210148) (lf 3195211)) (node (lf 1335331) (lf 4765294601) (lf 7449927759) (lf 3539313)) (node (lf 101716705222823) (lf 62128917192781) (lf 1711436586065690684) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080961229026328744) (lf 6510338139) (lf 3309867)) (node (lf 3691175955) (lf 139100905971885) (lf 136905372803303) (lf 3424599)) (node (lf 55528357404677) (lf 1925325) (lf 13577312605488510795824) (lf 3441021)) (node (lf 1417379) (lf 6107619411) (lf 141304224751857) (lf 16912449571))) (node (node (lf 11611021453) (lf 103916265447573) (lf 53332690051153) (lf 3522869)) (node (lf 18790662164) (lf 175926021685296) (lf 1958123) (lf 3473761)) (node (lf 1368103) (lf 14027432133) (lf 811059) (lf 13087408144)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3350935) (lf 117659824472116))))) (node (node (node (node (node (lf 155655) (lf 15772057652) (lf 155655) (lf 155655)) (lf 11611185293) (lf 999917878962077846) (lf 3547567)) (node (lf 87420906365063) (lf 103366241058964) (lf 123710025179345) (lf 3506487)) (node (lf 155037179535378) (lf 1614019) (lf 68727060930637) (lf 3342691)) (node (lf 56627600613383) (lf 13758931085) (lf 2039991) (lf 9664552976))) (node (node (node (lf 1409392645) (lf 15302418532) (lf 1409392645) (lf 1409392645)) (lf 11879702671) (lf 122060556427418) (lf 3375385)) (node (lf 7674566190327676371080) (lf 136901614297257) (lf 1876069) (lf 3342661)) (node (lf 990895282853150860) (lf 6912794631) (lf 139104127590573) (lf 3342701)) (node (lf 8486322024707295297670) (lf 14027448463) (lf 141303956054201) (lf 1925278))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 62125695639569) (lf 16980386013) (lf 3326247)) (node (lf 3556941843) (lf 4094124085) (lf 61029808365607) (lf 3440973)) (node (lf 1351843) (lf 180324605132808) (lf 132507192058031) (lf 3408249)) (node (lf 128105521160329) (lf 101553901350691461298487312) (lf 140754468831420) (lf 15301640227))) (node (node (node (lf 2751537157) (lf 138553901154406) (lf 2751537157) (lf 2751537157)) (lf 3959873587) (lf 6376054863) (lf 3244337)) (node (lf 47832446984211) (lf 4228341815) (lf 136904835899561) (lf 3178845)) (node (lf 99517413531813) (lf 1925339) (lf 141303419314353) (lf 3383707)) (node (lf 1925295) (lf 14564237461) (lf 141304157634784) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 16711950553) (lf 3457297)) (node (lf 113811198713999) (lf 34638307581975) (lf 123709890896033) (lf 3178813)) (node (lf 14698143899) (lf 5167947781) (lf 68726792429613) (lf 3457381)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 2039929) (lf 138548129792016))) (node (node (node (lf 78582687194285503361908741) (lf 16107724912) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452239) (lf 12839492374438441861196) (lf 3490073)) (node (lf 7674638256168252833928) (lf 136351858475176) (lf 1603340847750594596) (lf 3375433)) (node (lf 8191210140627843104910) (lf 127008023109831) (lf 9298226494919463764140) (lf 3309935)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 8389615675) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 132503030849705) (lf 16980386013) (lf 3457321)) (node (lf 1220755) (lf 8389107765) (lf 1612349146651181094) (lf 3244369)) (node (lf 24741763391493) (lf 876621) (lf 1974385) (lf 3506553)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 8255299647) (lf 1925155))) (node (node (node (lf 2751602697) (lf 16644923512) (lf 2751602697) (lf 2751602697)) (lf 33538661834789) (lf 123710025162959) (lf 3227955)) (node (lf 118208171532435) (lf 516143) (lf 1117024664621465768) (lf 3211615)) (node (lf 125906229469349) (lf 6241787981) (lf 9445818464107209818288) (lf 3506559)) (node (lf 1417261) (lf 14765555860) (lf 3195139) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 6241869907) (lf 3522835)) (node (lf 1187857) (lf 1396149973036613654) (lf 9445746397716005191888) (lf 3440961)) (node (lf 10805797013) (lf 13758931077) (lf 110016824881924623630434348) (lf 3408231)) (node (lf 96218610196615) (lf 6375989319) (lf 3080313) (lf 12080889908))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 1567320846489067596) (lf 3326235)) (node (lf 5570207763) (lf 4094124083) (lf 130307766132933) (lf 3490121)) (node (lf 15100813471) (lf 963883583311200390) (lf 62129856897071) (lf 3441009)) (node (lf 1333091880732508168) (lf 62128917192783) (lf 68727732019293) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 132503030833297) (lf 16980353229) (lf 3195179)) (node (lf 1482901) (lf 12685107381) (lf 132506789404901) (lf 3277139)) (node (lf 55528088969221) (lf 1695949) (lf 62129722499121) (lf 3375485)) (node (lf 876603) (lf 1080987069898670284) (lf 210014909087806) (lf 16107462768))) (node (node (node (lf 92368171745412) (lf 138554572243056) (lf 92368171745412) (lf 92368171745412)) (lf 1387141674136125460) (lf 122609976598687) (lf 3424565)) (node (lf 118209782210711) (lf 105015642808479) (lf 876643) (lf 3375457)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 1007699) (lf 92368640737296)) (node (lf 7315267629) (lf 47834326425623) (lf 3293443) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 136351656640566) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 6376087579) (lf 3227927)) (node (lf 10035389090457605750792) (lf 12282290327) (lf 9445746397715736690848) (lf 3547567)) (node (lf 990879889287708812) (lf 5839118407) (lf 132507057823917) (lf 3539303)) (node (lf 100617059360903) (lf 7449731087) (lf 17249018073) (lf 15033679968))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (lf 3288702993) (lf 16980353243) (lf 3326245)) (node (lf 10134659219) (lf 12819341499) (lf 127558718357668) (lf 3244363)) (node (lf 303139) (lf 5436399625) (lf 7449927727) (lf 3359091)) (node (lf 128104984289447) (lf 53331750395921) (lf 1711436586065559612) (lf 14362001443))) (node (node (node (lf 1122313) (lf 15435915366) (lf 1122313) (lf 1122313)) (lf 1080961229026328720) (lf 53332690001999) (lf 3326251)) (node (lf 5838659603) (lf 16980091061) (lf 132506789404841) (lf 3473751)) (node (lf 55528894275589) (lf 1695939) (lf 1657386792661942320) (lf 3473789)) (node (lf 1532077) (lf 5839151123) (lf 141304224751841) (lf 16912769148))) (node (node (lf 13758505101) (lf 103915996881045) (lf 1585320401457348688) (lf 3359031)) (node (lf 153933104447496) (lf 21475344444) (lf 1941613) (lf 3490145)) (node (lf 30239724216359) (lf 14832771277) (lf 679987) (lf 117657408552976)) (node (lf 11879686309) (lf 1540278906820018198) (lf 3416479) (lf 123157382692916))))) (node (node (node (node (node (lf 1161947396767268868) (lf 131953475846196) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906218149) (lf 15101272279) (lf 3383707)) (node (lf 96216999387271) (lf 846777897163456660) (lf 141302345490641) (lf 3522871)) (node (lf 155037179789339) (lf 1630403) (lf 68727060930605) (lf 3375461)) (node (lf 30239724199943) (lf 15906611405) (lf 1892567) (lf 15771762704))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 1810525) (lf 3408153)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 55531981545509) (lf 3211591)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 130307497500845) (lf 3211631)) (node (lf 1384489) (lf 13893165199) (lf 1153058409375531192) (lf 16107421808))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 7583703057) (lf 1843421) (lf 3375401)) (node (lf 3556941829) (lf 8389107771) (lf 56631493189671) (lf 3359055)) (node (lf 1368227) (lf 180325276237832) (lf 132507191861423) (lf 3424633)) (node (lf 6789194545579406164104) (lf 132506252353743) (lf 140754468700348) (lf 15302156388))) (node (node (node (lf 73733) (lf 16107044971) (lf 73733) (lf 73733)) (lf 3691405331) (lf 12913153249393756520526) (lf 3326257)) (node (lf 47832446984199) (lf 516155) (lf 136905372803241) (lf 3277149)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 3408255)) (node (lf 1532067) (lf 14765719748) (lf 141303889133792) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 136354476007638) (lf 3522833)) (node (lf 96217938911367) (lf 1396149973036711974) (lf 141302345441489) (lf 3350935)) (node (lf 14698373275) (lf 6778560517) (lf 59930162339885) (lf 3506533)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 3080313) (lf 1294371))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 1567305453124927564) (lf 3522841)) (node (lf 1204243) (lf 136351858458792) (lf 13134568224772871192612) (lf 3408201)) (node (lf 8191210140627843072142) (lf 118211393151111) (lf 1957999) (lf 3342703)) (node (lf 10920688686960707141640) (lf 1712209) (lf 1007707) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 132503030849681) (lf 16980353229) (lf 3506473)) (node (lf 12147925139) (lf 8389107757) (lf 1612345298024710182) (lf 3293521)) (node (lf 55528357437477) (lf 745551) (lf 62129856946257) (lf 3539321)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 8255168575) (lf 1335403))) (node (node (node (lf 335881) (lf 16912449643) (lf 335881) (lf 335881)) (lf 29140480991253) (lf 123710025162911) (lf 3309875)) (node (lf 118209782145171) (lf 4228341815) (lf 1925227) (lf 3244383)) (node (lf 125905424130181) (lf 7315529805) (lf 9445818464106941382832) (lf 3539327)) (node (lf 3288703013) (lf 120960776175764) (lf 3227907) (lf 15771959336)))) (node (node (node (node (lf 1335443) (lf 12214689846) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 8255152219) (lf 3178773)) (node (lf 44533509398537) (lf 105015777091751) (lf 8302034753247350751392) (lf 3473729)) (node (lf 12684845197) (lf 15369543813) (lf 110016824868412175078228012) (lf 3424615)) (node (lf 127005338443943) (lf 7449731143) (lf 3080313) (lf 12215107638))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 7583703087) (lf 15101305051) (lf 3178789)) (node (lf 1812127763) (lf 8254890043) (lf 130307497435301) (lf 3539273)) (node (lf 123705863954577) (lf 1035945575395639430) (lf 7584211023) (lf 3457393)) (node (lf 1333091880732491784) (lf 6510223437) (lf 68726792364093) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 131956697071716) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 1826911) (lf 3244331)) (node (lf 12147925125) (lf 16980091067) (lf 136904835916005) (lf 3342675)) (node (lf 29140078338053) (lf 1679555) (lf 1657386792662171728) (lf 3391869)) (node (lf 10994736881380318609442) (lf 1008921229322190992) (lf 210014908956734) (lf 16643981347))) (node (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (lf 1387137825643986964) (lf 1008928926708973774) (lf 3473717)) (node (lf 118209782145159) (lf 105015844192430) (lf 1007723) (lf 3408225)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 1007667) (lf 98965710602256)) (node (lf 4094009381) (lf 52232641372183) (lf 3318163) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 138550679928886) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 10035389090457605734408) (lf 855785096552431766) (lf 9445746396616225063072) (lf 3178821)) (node (lf 990895282853200020) (lf 6912860231) (lf 139104396091597) (lf 3178861)) (node (lf 127005875298439) (lf 100949364644900102929432590) (lf 17249018041) (lf 15302115428))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703085) (lf 1810651) (lf 3211559)) (node (lf 10403094675) (lf 12685107355) (lf 129757741613220) (lf 3260747)) (node (lf 319523) (lf 5436383241) (lf 7449731119) (lf 3391859)) (node (lf 101716168319113) (lf 7584096337) (lf 14020088513050138345532) (lf 14362632278))) (node (node (node (lf 2751537159) (lf 15772467302) (lf 2751537159) (lf 2751537159)) (lf 3691421747) (lf 6510338135) (lf 3457327)) (node (lf 3691175943) (lf 16980091053) (lf 136904835915945) (lf 3490135)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 1657386792527724592) (lf 3506557)) (node (lf 1925293) (lf 1522266157846519826) (lf 141304224686305) (lf 98967321215016))) (node (node (lf 1171471) (lf 103366442524836) (lf 193520556818524) (lf 3408183)) (node (lf 18790662152) (lf 175926021685296) (lf 68727060930661) (lf 3514795)) (node (lf 56628003282983) (lf 15906513101) (lf 1666398938913718322) (lf 123154966773776)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3449251) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe243cc32107f1 0x172243dc32708ba 0x21fe161887d88a6 0x18a4440c7490df1) (w 0x175a442c47f1107 0x15d42eb48878b52 0x4bc02c83ac9113 0x88c113811308e2)) (q (w 0x1d64384405983c6 0xffa384c733044f 0x1cce31286070db2 0x1d9436c488b81fe) (w 0x223e3b2867c911b 0x1d643ab48918c4a 0x16e444ac6f71127 0x142c215889788fe))) (q (q (w 0x17c03280069133 0xbc40be828e9137 0x18dc32b816103ae 0x17a42f785eb0be2) (w 0x14c42ea489d800e 0x146401d8318913f 0x22862e183e707d2 0x228e1fd888d0c49)) (q (w 0x175c452c5770521 0x180c3b48685114f 0x22a636d86df0bfe 0x22ae238846b06cd) (w 0xa42456c57d07f5 0x1d943b148af84be 0x132a459c7551163 0x1d943a148b58942)))) (q (q (q (w 0x165245bc5930ec6 0x1be445cc5ff0e8e 0x22f63ac86929177 0x1bd245fc7530d75) (w 0x230e3b188c18eca 0x1cf42bf48c58902 0x1d8c2eb473d8c0e 0x19d2463c6910c0e)) (q (w 0x1ce436e46758e92 0x146425c48c98e32 0x1b6646086d89197 0x1bfc37e48c187f2) (w 0x1204466c6990dfb 0x234645e8672919f 0x9da469c5a90ba5 0x15d42e948d5803e))) (q (q (w 0x165246cc3f911af 0x23762fe88db8e8a 0xc0a46fc5a90ba9 0x233c18148e18d26) (w 0x5b442a81ea919f 0x175a471c14502ca 0x239e2d488e585d6 0x1a52474c7650d21)) (q (w 0x23b618088eb9172 0x1d8c30386910601 0x23c6447869091df 0x9dc46ec8dd0ce5) (w 0x23ce010801f04be 0x86610e8219051d 0x23ac47ac2eb0601 0x23e612f827691ef))))) (q (q (q (q (w 0x1cc247dc5770ba5 0x23fe38988fd8eca 0x1882480c5190b95 0x22ec24045f78bee) (w 0x196c37986c08c43 0xa02481c1d706a6 0xe7446c4905819e 0xb0c2e343998732)) (q (w 0x75c2fd865c873b 0x19cc3ac87448cbb 0x241e44483f891b3 0x171a484c57b0961) (w 0x117c240490b85ba 0x18763a0861c921b 0xfa2487c5310bb1 0x17ec311491188a6))) (q (q (w 0x244e3ac86728c47 0x20be3ec882f0035 0x115448ac51f0b95 0x2466084801a922f) (w 0xa7a48dc2dd0501 0x35448d491d8326 0x23a64748762923f 0xc0a490c8ef0bb1)) (q (w 0x13f42e5492391a2 0x249e3a48746924b 0x1d9438949298d2a 0x24b62d785d69257) (w 0x1e4a497c5770bad 0x196c0eb493188de 0x23f647e87628cb7 0x24d62ec89338aba)))) (q (q (q (w 0x9da49bc8fd0ba9 0x1d8c33985d70aee 0x1a4434986070bfa 0x1c4c26549398602) (w 0x24ee25085310c0e 0xfea477c8ef113d 0x1e6400d493d9112 0x23c417e47998f22)) (q (w 0x19d633a875a927f 0x16f24a0c7490eb5 0x248c13c49438cea 0xbf2491c1530486) (w 0x17f4349894585d6 0x251e12f82750ce6 0x16ea4a4c5a90b79 0x253627e894b8b52))) (q (q (w 0xa3a4a7c88f0ea9 0x181c33e895185d6 0x255634882fc92a7 0x255e175893f051d) (w 0xbf445ec8bd0ead 0x192c3a4869492b3 0x11da4aec30312b7 0x254c34844238846)) (q (w 0x117c1fc495f91ea 0xd4c45f872692c3 0x241a4b2c54112c7 0x17fc30187690dbe) (w 0x117c14786810d0a 0x1d2436d45ff85d6 0x1b6e1fc87690c07 0x17fc2bb857d11ca)))))) (q (q (q (q (q (w 0x1d2435845ff88be 0xd1c4b3c6f9120f 0x1a024b5c48112d3 0x25b63b486818e92) (w 0x17ba4b7c5d7051e 0x1c32b89718e82 0x25d63a4864a92e7 0x1af24bbc42707d9)) (q (w 0x25c61a9800712e2 0x120c4bcc8950b79 0x25f612f827292f7 0x1af24bfc7570b75) (w 0x15cc25649818e82 0x261622084249307 0x26124c3c10d0849 0xb0c17f4985821a))) (q (q (w 0xb0c14049898b92 0x26362bd828e9317 0x7aa4c7c25f051d 0x12c24c8c2d705be) (w 0x230c2eb499382a6 0x17e62fd85f8932b 0x1a142fdc6ff0dbd 0x265e0a981b08dbf)) (q (w 0x263a4ccc5a90b71 0x344092499b85d6 0x267e1df8480933b 0x11fc466c8cd05f9) (w 0x2306460847e9343 0x268e40984ff1035 0x9d44d2c8d105f9 0x26a61df8482934f)))) (q (q (q (w 0x11fa4d5c0e30529 0x22f42dd497992f2 0x26be1668303135b 0xffc36fc6df0525) (w 0x16ea4d8c0e304be 0x26d616689b38a0e 0x1ad24bfc5fd12fd 0x26de32786b58dfe)) (q (w 0x18ba4dcc5510b75 0x13fc4d7462f8c0a 0x1bc1a349bb8486 0x26fe1df855e937b) (w 0x27062f885ef000d 0x14b2442c8850201 0x270e2b4856f06fe 0x4aa4e2c3af0add))) (q (q (w 0x1bc1a249c78216 0x272e32e872e9393 0x192a4e6c3750b71 0x1814328464b9102) (w 0x1a1e30286868ca3 0xd1a440c19703d5 0x274603789cf877e 0x75a302c6050cf5)) (q (w 0x259c241467b92e6 0x195e32b81d692e7 0xd4a4e9c5730955 0xb540f546bd8d7a) (w 0x1ce439b49d585b2 0x189a4ebc6fb0e6f 0x265a4ecc6730eb2 0x89c32449978486))))) (q (q (q (q (w 0x2776101828093b7 0x18ac359c7390d65 0x23924f0c10113bf 0x19f43b189510aee) (w 0x120437a89e38c0e 0x279e34a830093cb 0x27a6037806b0ee9 0x27ae03789e1139d)) (q (w 0x27b608088830905 0x25424f7c5250975 0x224407f49f1925e 0x17a400349f3852a) (w 0x1bc0d945e98bd6 0x193639c864c8bd7 0x1bc08049f58c56 0x1b7e36f83fc93ef))) (q (q (w 0x1a4c2fe87571291 0x37c07f49f9928a 0x17bc44d800713f7 0xcfc24045ef8be2) (w 0x226e08683668be3 0x1a54314c7490c51 0x23024ffc0fb13fb 0xc1c19a4a0188be)) (q (w 0x150417389ca866b 0x272e2e985d7043e 0x9da501c6f5133d 0x19c0804a0593b2) (w 0x114c2e54a07818e 0x282e12f82929413 0x2836061842707d1 0x12f22a9c5530901)))) (q (q (q (w 0x27f407f4a0f862e 0x3fa509c3031423 0x117c23f4a1580de 0x28660638100942f) (w 0xa4a50dc1530365 0x47a303c6070cfa 0x15dc2de467d8212 0x19cc3ab8275143b)) (q (w 0x1e448c45fd8bfa 0xf941f08125023e 0xffc36c84808ce7 0x1d5e4ef80fe8db3) (w 0xfba48cc2550151 0x30c1f64a1f862e 0x1bc50d4a2184ea 0x289622f87e49447))) (q (q (w 0x280621483db1401 0x334513c1090181 0x16fe2d485be9453 0x47a515c7650c8d) (w 0x26941394a2d821a 0x28be27f85b8934b 0x1bb61a988bf0dd9 0xc0a15fc2bf05c1)) (q (w 0x91c3b842e18482 0x174c47e8558917f 0x28ce29c82351463 0x23c618088f10529) (w 0x4bc09583a71135 0x12ea1d3c3071156 0xfba44dc4bd0706 0x27fc1814a358612))))))) (q (q (q (q (q (q (w 0x28de3b2870693ff 0x9dc51cc57b0959 0x6d44fa81009477 0x1bc0da4a3d80de) (w 0x24de49b8558947f 0x29061fe85790995 0x1034521c44507cd 0x291e1e18346948b)) (q (w 0x174a524c0890155 0x28dc3b14a4b8a62 0x24ce49985d28ec7 0x16e251bc7490ed1) (w 0x12fa526c4ab0ae6 0x8140924a4f8612 0x14ec29e890294a3 0x29562bc84ce94a7))) (q (q (w 0x23fe2ac88ff0995 0x156452bc7490e69 0x1cc42ae4a598e2e 0x13fc52c84cc94b7) (w 0x156252cc4a10a62 0x14c42654a5d8e12 0x2986298855894bf 0x1c2a531c5730995)) (q (w 0x28dc38b470b8e92 0x24ce2d48932946f 0x1fe440288ab0f29 0x1c6639c87189157) (w 0x29961e3846d0939 0x11a4533c43b0931 0x1c4e515871294d3 0x1c32515c4ff0b75)))) (q (q (q (w 0x295c358470d8e72 0x29ae1a4855f0d63 0x1d1a536c089045d 0x163c2de89419282) (w 0x1d0a538c5a914df 0xc842c783ff111a 0x29d622685c694e7 0x221a53bc10b0581)) (q (w 0xc242584a79916e 0x29f6085811e94f7 0x20f253fc5190b89 0x14c42664a818642) (w 0x2a1618483489507 0x1a543c3c30691 0x1b41a445f98bf2 0x2a2e4a0858e9513))) (q (q (w 0x4ba546c32109a1 0x5cc1414a8f8112 0x157435883469523 0x1332549c3c30a62) (w 0x1d0c2c74a958942 0x27764ee8282952f 0xa7a3a3ca570e8d 0x1a6a52bc17b05c6)) (q (w 0xbfe17f869b8d3a 0x2b254cc3c30abd 0xd40924a9b87a6 0x2a7e25084ce953b) (w 0x1d2438b4aa18642 0x1d2622283e88e2f 0x1a82551c4b50b85 0x5da4c0c3531302))))) (q (q (q (q (w 0x2a960a28035040a 0x152a0d0c1470341 0x13ec2a4454b89f6 0xcce18383328a93) (w 0x69218cc3050631 0x51c0d141a5828e 0xc1e18383368347 0x14aa19bc4f90a51)) (q (w 0x13e4296452989f2 0x5de0a281768a57 0x5e20bac14502e9 0x13c428b4179828a) (w 0x145627885148a2f 0x632289c4f10a25 0x4fc0c8418d827e 0x63e09f818e8323))) (q (q (w 0x57a134c14104d1 0x13cc2a0415f827a 0x128e27a84a28a5b 0x58a0b0c13d02c1) (w 0x4d41d34163827a 0x15061b188a0874f 0x294a1ccc4650731 0x89402c48a189e6)) (q (w 0x19ce182867280b3 0x1a44ec13d1139 0x17b400345f58bea 0x1e2f980068bdb) (w 0x2ea016c6010059 0x184c05d45f38c22 0x2ee30a80ba8c03 0x75a308c65303ad)))) (q (q (q (w 0x19640eb46138caa 0x88632f822083af 0x9a230ac66d04d1 0x19bc13446538cd6) (w 0x9a633482688cab 0xaea32cc6890575 0x1ae41a942bb8d16 0x19a635d83528cbf)) (q (w 0xd4a335c6bf06a5 0x1b0c1a9466d8d82 0xde6362837886a7 0xe7a337c6c7073d) (w 0x1b4c1ef439f8d92 0x1a2e36a83de8d13 0xf7a35cc6d707bd 0x1b8c20f43df8da2))) (q (q (w 0x1aee38284a2883f 0x15fa251c7030945 0x1d942f9457f8e7e 0x19663b286588be7) (w 0xaea337c7650cdd 0x1d642bf42bb8eb2 0x183639c860c8aff 0x882016c7390059)) (q (w 0x1ce41cf42218e72 0x18b637f862c873f 0x107a300c6ff0c01 0x1a74307441f8dfe) (w 0x2ee34e80ba8c1f 0x9a2308c7510c21 0x1d4432f42698ea2 0xf7e3a883de8cbf)))))) (q (q (q (q (q (w 0x184a2f6c7530bd9 0x1d4c32946138ea6 0x19a63a986688ca7 0x1862251c7530945) (w 0x1d0431c46198e82 0x19063a086408c73 0x1aa234ec7410d41 0x1d0430a46a18e82)) (q (w 0x1a263a086888c2b 0x75a003c72b000d 0x1cac33541d78e56 0x18ce37986328cd7) (w 0x1aaa351c6f30d45 0x1bcc36746a98de6 0x1afe37986e88d57 0x17d2360c6f30de1))) (q (q (w 0x1bcc33645f58de6 0x18f6347863c8cdb 0x191231ac68f0c69 0x1a3c33346458d1e) (w 0x1a3e415801a8ccf 0x6a1aec35d0035 0x1ee400d4305860a 0x1b16414801a8d87)) (q (w 0x6a1abc3570035 0x1f8c00d436386c6 0x1b26412801a8d8f 0x6a367c8310035) (w 0x208400d46d1905a 0x1b56406801a8da7 0x6a36bc8270035 0x1fe400d46e39046)))) (q (q (q (w 0x6e3bd801a8dd3 0xd9a00cc01906cd 0x3c1b346f18f76 0x5600a8366801f) (w 0x1a3a1b3c7d10de1 0x4ec361468f8fa2 0x1b163e786c48d87 0x128a35dc1430d75)) (q (w 0x1ebc36344a38286 0x1b263e386c88d8f 0x1b42367c7dd0d9d 0x1efc36946d18faa) (w 0x1b563db86d48da7 0x1b8a36bc7cb0dad 0x1ecc37446e38f86 0x6e3b9801a8dd3))) (q (q (w 0x1622a0c3590a81 0x4cc33940598022 0x1bc60a98a3a8ce7 0xc0a379c4fd097d) (w 0x242413946ff91d6 0x98433d470382a6 0x9d40a8870584c6 0x89c381472b84f2)) (q (w 0x6441747399226 0x1cfe436800f002a 0x15cc34982270959 0x54c27f89bb0606) (w 0x1d4651c82728e83 0x1d4e3b786870521 0x1d6619b82090b8d 0x1d962c888d904e9))))) (q (q (q (q (w 0x24a417e477384be 0x13fc54c477b8b26 0xdd448147b9848e 0x12b425884f103ea) (w 0x1f4619088008f77 0xffc1ee83231381 0x14c440047e387f6 0x91c47647f9900e)) (q (w 0x20860b58282901b 0xfb23acc7590b85 0xb343a048238612 0xb0c18147418486) (w 0x209e01c827e904b 0xd22414c737137d 0x25cc1a4482b877e 0x5fc0c2867a905b))) (q (q (w 0x236606d89c09063 0xd4a475c45b1259 0xd4a494c3b50776 0x17342bf492d8a02) (w 0x2de05b810492e7 0x26ee0928aa50509 0x2a524dfc5010aad 0xa340da4a398306)) (q (w 0x36c4b84a3b81fe 0x554132867a92e3 0x1202529c1b3051e 0x2a9e2ae8a998ba2) (w 0xb4e308868d05a5 0x1562346c2430605 0x6c2554c4f109e6 0x2612555c13f027a)))) (q (q (q (w 0x3b40604aad88e6 0x28ea060c0cb0212 0x2a9a51dc6510c5e 0x187a553c7010e76) (w 0x145a30fc0e9000e 0x17e2557c66d0e46 0x11fa558c06500be 0x36c1484ab39186)) (q (w 0x5f432e85f904ca 0x6d40aa814f0302 0x99c1484ab5836e 0x2ad255cc0db156f) (w 0x1d2a558cab91562 0x15fa2ccc5990c9a 0x6dc0da828b094e 0x15f4148428b81fe))) (q (q (w 0x2ad60a48284894f 0x4040db8abb8186 0x2afe4ba8629157b 0x186a560c0d51375) (w 0x32406f8007800e 0x3fc0db8ab9004e 0x18bc3438a3b0202 0x1b942194ac38ca2)) (q (w 0x2b1e2098ac58cbe 0x179c564c4530b8d 0xd4a565c54d08f2 0x1bc0db4acd9562) (w 0x1a1c3288ab0959f 0x2b4e06a83e895a3 0x11cc39f4ad588a6 0x128452f4ad788ea)))))))) (q (q (q (q (q (q (q (w 0x6dc254855e94bf 0x2b6603783bf0692 0xa3a565c2dd1595 0x6041494adb8aee) (w 0x2b7e27e855695bb 0x2b86042807b0145 0x2b8e27884f30aad 0x4f40a184ad0f89)) (q (w 0x2b9e1cd855695cb 0x3f246cc0df11b1 0x30c4bb4ae98192 0x404241830912ef) (w 0x2bae03783bf0692 0x1a1c453c8b1114d 0x12aa576c7010dea 0x16ec4374aef89fe))) (q (q (w 0x28aa578c4f109ee 0x30c1f44af38b52 0xe1401b831895eb 0x2bde06a812507da) (w 0x16f257cc4f70b71 0x18bc5754afb8b5a 0x1d3437e86b50e9e 0x224c4cc4aeb8b2e)) (q (w 0x2bfe27f899895fb 0x20a43ae4b0190b2 0x90c43b84ff1602 0x20a65758acb10b2) (w 0x2c0607680f3105d 0xc2403783bf14d5 0x20a421380d507da 0x216443b84ff0486)))) (q (q (q (w 0x1752414cacb15d6 0x402535c213042a 0x12c0d94acb8186 0x1944317805f01fe) (w 0x197c38f851495d7 0x13c40fa836f1607 0x2c0e2788b02960b 0x2b6c5354b0783ea)) (q (w 0x12ca584c2130422 0x6a41474b0b8052 0x1a1c25584b30af6 0x2c363a282270e9e) (w 0x29b2587c1f50a29 0x6ac1494a6d85ea 0x2c46317868701fe 0xd4a589c0290201))) (q (q (w 0x12b407484f50c46 0x1d14113874f15d6 0xd4c173865c8c47 0x162c40b823305fa) (w 0x5240f782850586 0x30c0588ae50c46 0xedc08080ff160a 0x18bc34d882900de)) (q (w 0x165c3a282270e9e 0x12b2311c45b0722 0x5241a98b1589ea 0xb0c18782850bf2) (w 0x2b9417582fd161a 0x2c1406180b101be 0x1bc1db810101fe 0x18bc34d88290c46))))) (q (q (q (q (w 0x165c3a282270e9e 0x195a311c45b0722 0x11fa15cc2b90c2a 0x1d3437e84830c46) (w 0x14b42ea46238b2e 0x2c5e2c5881e961b 0xd4a58cc57b099d 0x84414a46678cce)) (q (w 0x13c457c4b1b8426 0x3a400080c895f3 0x15b43e98902963b 0xb1c2f285d50a5e) (w 0x29ac2d9823105f2 0x6ca58fc1f10b52 0x2c7a590c13f027a 0x116c2dc84fd0a16))) (q (q (w 0x20a423c85a914e2 0x224c57c87431162 0x120c1c883af0e8a 0x2c7e2cb874d0dfa) (w 0x2bea591c1f10b81 0xdac5264b25858e 0x1c0644a4d8a16 0x11fc58f8622800f)) (q (w 0x188e2cb874d0dfa 0x2a52593c04d099d 0x1d2a594c2150422 0x1654256870d8e1a) (w 0xe6c2654b2b8942 0x1c4fb4b2d872a 0x2c4e0328b1293ef 0x40407f80b10bf1)))) (q (q (q (w 0x2c9a597c1ad02aa 0x18bc3a74b278096 0x2cce2ca80ff1663 0x12aa332c9c10cc9) (w 0x5545854b358942 0xdcc1bb84b29617 0x2ce616e8284966f 0x13d458989711621)) (q (w 0x2b9425684b30af6 0x18bc5758b37160e 0x2cee1bb8b0692e3 0x2c430f804d068d) (w 0x6b40aa80ff0202 0x1c9c5864b3d88f6 0x13d4481866905ce 0x2cdc2568b2b0ae6))) (q (q (w 0x1d0c4588745044e 0xab41414b0d8b2e 0x2cf408082890186 0x2b945868149035a) (w 0x69c20984611676 0x1d3c31786231052 0x1d3435a8745044e 0x2cf611c82330b2e)) (q (w 0x13c4587865d0e49 0x13dc27985d2961f 0x75c30d80c8967f 0xa1416182fd05ce) (w 0x3fc08080c30162 0x52409e81ad02aa 0x1d3c317869b04d6 0x22c459f82390466)))))) (q (q (q (q (q (w 0x23aa5a0c5970e86 0x2d0e5878b3b05ce 0x12b459585731395 0x2cfc3a282271686) (w 0x2d0e2cb87431162 0xb9c2b98b0f0959 0x2d0c1c985d90ba6 0x1d0c4588745044e)) (q (w 0x2c825a1c36d0b2e 0x2d045a18b4580de 0x188c4148b3d0902 0x1d3437e874f0ca2) (w 0x2cf611c82330b2e 0xb9c5a0c5b10bad 0x2d1e1bb84aa9687 0x2c9a5a4cb310b2d))) (q (q (w 0x17dc0744b4b8942 0x12840c88643169b 0xe4c2e94b4f8962 0x2c525a8c4610902) (w 0x7c42dd4b1589e2 0x9a42bf4b538a1a 0xf7c32f81d509ea 0x1c06480df0c2e)) (q (w 0x55407f81010162 0xb9c17e41ad835a 0x2c3448185b704d3 0x9ac5a881ad162a) (w 0x18bc34d84290856 0x1d3437e82270e9e 0x2d4c3a188b114d6 0x165c3a288930b52)))) (q (q (q (w 0x12c406a8822835b 0x16ea30bc13d0286 0x2c400349d393a6 0x2d5601e8304961b) (w 0x1945898b4f0365 0xf041a440038006 0x14344c18b529627 0x89c30b81ac969f)) (q (w 0x109c59e85970e8a 0x1b220d6c8290c46 0x4cc57b4617819e 0x2aec080462385ba) (w 0x2aee317805f15d6 0x6ca4fdc05f13f5 0x4040c18aeb804e 0x17d42c3806510a2))) (q (q (w 0x2cf64fd87c501b6 0x3fc13380650be9 0x214c32d8b3d1622 0x18bc4fd86510f8a) (w 0x188e22986229623 0xbf4163885b0f3e 0x162c4098b1105ca 0x9043c082390466)) (q (w 0x2c462cb874f0d36 0x3c00c80150d91 0x2c8e0fa8b22967b 0x6da0d6c1ad1621) (w 0xc02588c15500ca 0x1d3c34d8b5385da 0x12c5864b578b2e 0x2aac0da80ff0202))))) (q (q (q (q (w 0x2d6e31680fa96b3 0x3ea5aec0d70d9d 0x27d40db4b499692 0x1ad43a64b5f8202) (w 0x2d8e2cb834916c3 0x1944588806f16b1 0x9ac2ca874f0c5e 0x2d9e2b98b5096cb)) (q (w 0x12025b2c1ad16c9 0x3541f64b698762 0x2d560a28b5496d7 0x2db6317865116b1) (w 0x19445accb1116b1 0x115c2024b6f8c5e 0x18bc3288abc96e3 0x2dc618d8b70957b))) (q (q (w 0x175a5b9c7290a59 0x18740744b7588c2 0x2c9451d82170cae 0x2be4555869b0602) (w 0x2c432881b50096 0x2dde31780ff0202 0x2de627884f50955 0x1d2a5bdc5b10ba9)) (q (w 0x2dfe2ca8b7d8e32 0x2e0604583cb0151 0xf2c2a1832d0759 0x204a196c4750116) (w 0x1a6c18082eb0b16 0x2d940d685970e9e 0x19b43918512835b 0x2e0e397852c96cb)))) (q (q (q (w 0x11ec58f845b1609 0x8e42b984a11396 0x5545888b0b0962 0xd24026838f161a) (w 0x30c1f78309068a 0x103c03780ff0202 0x1ef4414826b08f2 0x1d3c328862f1072)) (q (w 0x1d0c4588745044e 0x20d42cb874d0d6a 0xb1c1344829835a 0x8cc11c865a84d3) (w 0xb3c1768902970b 0x35459c4b878602 0x293458f8b869673 0x20e43de8a71164a))) (q (q (w 0x224c113874f0d36 0x116c24183910e8a 0x165c3a686fd08fe 0x210258fc1ad106a) (w 0x109c58f8b8988a6 0x1b4a0d6c1ad1052 0x20ec00c800f002a 0x1c0a480029053)) (q (w 0x2af455d82850466 0x1abc113865104d6 0x18bc07f81010162 0x24c05340038d6e) (w 0x4cc089801100ea 0x7f41aa83590f16 0xebc1e081d903ba 0xd2409181770632))))))) (q (q (q (q (q (q (w 0xa140018aa5007a 0x21643eb81a71376 0x3540378b6b0612 0xd22001c1ad084e) (w 0x2d62008c48112ce 0xc0c34a862912ea 0x29e34d82688127 0x11841a489030d6e)) (q (w 0x44e214842b08f6 0x240c17388c704d1 0x16a408980110762 0x275410780930472) (w 0xc2403780030586 0x109c215842916d6 0x21ac3eb87d904d6 0xe0d6885910da))) (q (q (w 0xc2c34d82691205 0x1184241882d0e02 0x22f4134409388b6 0xedc0494113964a) (w 0x8cc11c890300de 0x1184089886b0fae 0x256c0da409388b6 0xc3c5b641238602)) (q (w 0x1bc241882d0e02 0x2afc161894883bb 0x7f634986951126 0xedc0fe8b870605) (w 0x116c049806f03ba 0x21ac3eb826b08c2 0xbe444340938226 0x7740378b7683bb)))) (q (q (q (w 0x1bd416788931162 0x11fc4bc87010dee 0x216400185a90126 0xba40914003835a) (w 0x36c082409382fa 0x1a5432c862901fe 0xb9413282fd0d22 0x2b42082c2c70b5a)) (q (w 0x18d435b8105170a 0x11ec33683530692 0x10a421582eb08c2 0x9a45c2410580de) (w 0xec434d8ac30cda 0x77647280110ede 0xfb4184806f020a 0x109c215842901aa))) (q (q (w 0x16a443587d704d6 0x194585802c83fb 0x27041b5837102aa 0x1bf455c89fb0906) (w 0x1d7c343862f0e16 0x16e43b0875b0eba 0x8e432b89030a16 0x142c1a9402d8466)) (q (w 0x224c4ba85b91562 0x1a443498695111e 0x118422d802d0602 0xb608982eb0b52) (w 0x7f40168ab311c9 0x21ac3eb80030b52 0x2af2001c1ad10b2 0x120a089c69b104a))))) (q (q (q (q (w 0x188c3c541fd92d2 0x162c40e43718482 0x259e0d6883f0cb3 0xfb2463c8c705f9) (w 0x1c04184862f1596 0x175a4b4c4810022 0x188c3d44aa58ede 0x2aee5a189028c47)) (q (w 0x188e12086230f15 0x1adc1a483731589 0x21ac23d83710226 0x116c230806f10ee) (w 0x2ae42f74abd8f52 0xc2c343862f0d7a 0x120c4168701061e 0x25d455845ef80de))) (q (q (w 0xc043488695111e 0x17bc1db835306e2 0x118422d87a9157a 0x216443b886b0fae) (w 0x188c43b437185d6 0x223c4ba8acc8c47 0x1dbc348869511d6 0xec431181130602)) (q (w 0x1f5c213896906da 0xbac037885910d6 0x16c4169462386e2 0xbf4119823911ca) (w 0x1bd434d81131162 0xdc4311847f0e02 0x9ac037896705d6 0x6b4001886b0fae)))) (q (q (q (w 0x44e4fe81008007 0x229a0d6c1330f51 0xc043488371911e 0x229e38981b48c47) (w 0x259e31586b30691 0x6ca558c30f0689 0x12840c184b113b6 0x2afe1a2832b157b)) (q (w 0x28e435089fb0655 0x174435e862f1256 0x17bc18587010dea 0x1bc0fe882d0906) (w 0x2a22f7c45b08c2 0xe0418c4acb80f2 0x2522566c3e907d6 0x2acc443495992b2))) (q (q (w 0x2ae2559c2eb005a 0x160c00148919122 0x2d662d48978963f 0x1c725b6c00f0631) (w 0x26b417e4b778d0e 0x118422d866c935b 0xb6082802c970f 0x2b444fd8b2f0365)) (q (w 0x24a082c62f0ca2 0x116c35e40938466 0x2e141454b2f88c2 0x15f4132862f0ca2) (w 0x23ac4b7876f0ece 0x27941d886bd0b5e 0xc2c46c85f5165e 0x27cc06f80db061e)))))) (q (q (q (q (q (w 0x8e4529428b85d6 0x1adc56186870ca2 0x36c04983b70692 0xa2c17589f301be) (w 0x55435b8abe9717 0xd4c35088d9020a 0x118422d8b8b165e 0xa2c17589f301be)) (q (w 0x12c40a78a52820b 0x15ec3438651044e 0x175c4b7876f0ece 0x257c0f8890294a7) (w 0x15dc2d885af12ae 0x27941d883b714a6 0x36c06f828b020a 0x41604982eb13e6))) (q (q (w 0x23644e0889101fd 0x18bc55c89f69123 0x25aa4fbc76f0d0e 0x176435e83970762) (w 0x224459789f711d6 0x2246175830f0616 0x2b444588b7b1709 0xcac4e486b70d5a)) (q (w 0xd4c39686a10a5a 0x11841758b87165e 0x6a44b846a188b6 0x1adc3578ac3044e) (w 0x1a841db85ef0692 0x60c049846108b6 0x17be08281811122 0x15140f582b105a5)))) (q (q (q (w 0x8c42b8856f0a42 0x148617e830103e2 0x1bf44758ac508fd 0x148434886991162) (w 0x441d783b1076e 0x6cc4a986468a43 0x1a8645889f08adf 0x133a396c76f0bb1)) (q (w 0x229e2508183114e 0x2b624a9c9f501fd 0x1a5c4ba89070e6e 0x28ec18049718d2a) (w 0x90c24087010d36 0x27d61de848293e3 0x27de08088830901 0xa4251dc24f0151))) (q (q (w 0x16e2529c691111e 0x22f41814abf8b56 0xdc61758370917b 0x188a4f3c62913cd) (w 0x60c091462385d6 0x209c140412385d6 0x2b0e0c18a58904f 0x1562477c5a911dd)) (q (w 0x2b462568a950352 0x230c2e94ad98e6e 0x1f409248c388fe 0x93c04480a89717) (w 0x3544ea8280971b 0x2e462c28002971f 0x16a4037802d03b9 0xb655984290856))))) (q (q (q (q (w 0xb414581811121 0x1ef41358b91101e 0x2c7c41a806f1072 0x20dc4488520805b) (w 0x17bc08281830302 0x20e43de87bf1076 0x1bc04988410a9a 0x161440782eb106a)) (q (w 0x9ac01688410bb6 0x203a016cb1f0006 0xc58f80938b0a 0x7740c1810483bb) (w 0x9ac01684db106e 0x1bc41c87bd0006 0x2a9a001cb1f106a 0x90c4b8830116de))) (q (q (w 0x1bc001883d077e 0xe58f883504d6 0x2b0a016c0850145 0x14c456841058486) (w 0x1ac58941dd8942 0xd041ca84808517 0x1fa415088128a43 0x14861d885208bdf)) (q (w 0xa12448c06101fd 0x2ca4180497181aa 0xc2c28584aa9567 0x2b461c183189587) (w 0xd241a080610655 0x2c7e59684809627 0x2cb61748189051d 0x23645b7c18b0525)))) (q (q (q (w 0x2e4632d86570bea 0x2e4e1c9838f0995 0x8f41814b1f963e 0x2e5e0fc815e972b) (w 0x11fa5ccc4790bc9 0xb342dd4b9b9176 0x2e7e37e874c973b 0xa7a5d0c3c10901)) (q (w 0x16a45184ba381b2 0x16a449b4a318a62 0x177c2e1493789fe 0x2e9e28c85c2974b) (w 0x1302549c3211525 0xc844b54ba989fa 0x1bd444683fa9757 0x2ebe2ba83fa975b))) (q (q (w 0x25e25d6cbad08fd 0xefc3104bb18aea 0x14cc18f84ca9767 0x25e42ba8bac976b) (w 0xa0c4ee8176975b 0x295652a8878976f 0x11fa5dcc32107fd 0x3842fc4995932a)) (q (w 0x1af41a987e301ba 0xe661cc866e9777 0x22c44468537063a 0x2ef646484ca8cdf) (w 0x12845774bbf87fe 0x2f0646484ce95df 0xf9a47ec8fd0aad 0x1ac5494bc38612))))))))) (q (q (q (q (q (q (q (q (w 0x2f1e20383e8978b 0x2902543c06b150d 0xd1a520c88d1256 0x28dc2ea4bc98d5a) (w 0x2a460688a909797 0xc0a5e6c4a10959 0x1752591c2cf1646 0xff25e7c5a9116e)) (q (w 0x1c342c74bd181c6 0x2f56447874297a7 0x2f661488bd78b26 0x97c13a4bdb84be) (w 0x2f7e175829097bb 0xfa233ccb5b0cf1 0x133a01dc3e70076 0x22a25adc6830e32))) (q (q (w 0x17525f0c45f05d6 0x1a6c4a249b99372 0x12aa4a2c5930e9e 0x125a386c5910e1a) (w 0xf4c24d4be38272 0x2440974be58bbe 0x164c5b0834497cf 0x2f9e2388be697d3)) (q (w 0x12725f5c69b0605 0x19240db4bed8792 0x2fc6206874897df 0xe061f4838107d5) (w 0xbf25f9c5450ad5 0x110c1f74bf594a6 0x2fe628c84ba97ef 0x1c2625587090aad)))) (q (q (q (w 0x2f7a5fdc1350931 0x38c1494bfd84be 0x146428f831897ff 0x300e03580fe9803) (w 0x301638e868712a1 0x1fe171807f025d 0xa125ecc57717b1 0xfa2603c2810382)) (q (w 0x14c45e74c09888e 0x303610585289817 0xf9a607c2eb05f5 0xb3c4d94c1186f6) (w 0x112c09a84969367 0x30560718bfc9827 0x305e12383c30ab9 0x109260cc2090a51))) (q (q (w 0x241c34a4c1b8876 0x307e121855c983b 0x9ca2adc7370ab5 0x1a1c3964c21859a) (w 0x308e46285d88e5b 0x309625e83e50505 0x309e1e8807d0159 0x2542614c2dd1201)) (q (w 0x114c1f34c2b82f6 0x24062ef8900985b 0x190a617c6410321 0xa8414046ab8d56) (w 0x30ce2d985e49863 0x30d6150816d0505 0xbf261bc3e50979 0x22b41494c39859a))))) (q (q (q (q (w 0x151412685689877 0xcd261ec5cb1322 0xd4a61fc4d30b0e 0x5d2620c3770826) (w 0x12e4101803d807a 0x31162ed8ba69887 0x132c267821b0319 0x312627f870c988f)) (q (w 0xa8c625c0d50505 0x313e4c885c8989b 0x145e0a982cd0a2d 0x38c628c8ad0521) (w 0x9d2629c88d111e 0xb442de47058e0a 0x39c56e816098ab 0x196c32b85f50c72))) (q (q (w 0x9cc0fc85c098af 0x3166449891305a2 0x316e175845f1279 0x1a1434385fb0ede) (w 0x17fe19085fe98bb 0x317e09f85810f92 0x317e62f840d0f81 0x308609e81411841)) (q (w 0xc8455088c907fd 0x2c863268b209193 0x1e3a630c2f50f1d 0x7f2631c6c301e2) (w 0x4ec4ea4c65877e 0xc842674c678f9a 0x12b2634c143027e 0x276c5724c6b89fe)))) (q (q (q (w 0x1f1412184ff1556 0x276e26f84d70f5a 0x138c3e98a830f91 0x4fc5a287ad09b2) (w 0x24ac3a786510286 0x35c4104a838e86 0x31a42c587bc9043 0x1eb43e984dd0f92)) (q (w 0x1f145a28ae509fe 0x2a0c32882271256 0x163c3a787450e86 0x2d12541c5850fae) (w 0x247c3ed45998b32 0x247a541c2a11506 0x16643d64aab8542 0x2a0e2c287d71506))) (q (q (w 0x2b962c88b7d0999 0x2cc62c98b310201 0xbc0e64b4580ba 0x2f414e8c6302d6) (w 0x9fa05ec2a11506 0x72214ec2a118ce 0xa740c9829f0446 0xa7605e82a11506)) (q (w 0x2a0e0c98c61053d 0xb040cc80bf0d85 0x7ac3c782f3053e 0xe413e81651506) (w 0x1f3409d80bd053a 0x29ec1f640bd8542 0x3ac07886c2817f 0x319c0c982f5053e)))))) (q (q (q (q (q (w 0xa84140828302d6 0x1f2205ec78f017a 0x235c1fd413b98d2 0x16142cc87d684fb) (w 0x40205ec0bd0f5a 0x2f5c4a8429d80d2 0x16660a0813f0583 0x1f5c361c0bd0f6a)) (q (w 0x50409f89508f1f 0x235e5bf8c688f9b 0x29ee2ca8bd50525 0x4fc2ee82c10fad) (w 0xb0605e87b50282 0x160c2d38c5f0f79 0x50409f856e9507 0x2a0c15387ad027a))) (q (q (w 0x1f5c05e87b50582 0xa9c3d6806f0d86 0xb0405e87b51506 0x2542160c6c30fae) (w 0x6cc323888f0282 0x15be09e813f00de 0x29125bec0bd0f6a 0x1c5411384b10612)) (q (w 0x1f143e487bd1542 0x1eb427284df0b06 0x1b0c3eb82c116fa 0xb060a1813d027e) (w 0x16043e4845f1191 0x30942d346c3827e 0x1b0c3e284e502da 0xa9c05e87b501c6)))) (q (q (q (w 0x1ef2160c2c10f82 0xb0616086c38b06 0x1eb23e2c0e307fd 0x2f43da82c10ade) (w 0x1bc59086828583 0x23260b889ee8adf 0x1f4a160c2c10f1d 0x165c29887d70bb6)) (q (w 0x223c38c8743099a 0x50409f89510d06 0xdd41a041438286 0x1a2e335868a8f1f) (w 0x16042ccc5990fad 0x2f43da81430f92 0x276c3e941438582 0x1f343da42c189b6))) (q (q (w 0xb0409d47cd817a 0xb062c087c88277 0x2a0c2f087d30a62 0x4ec2d482eb0baa) (w 0x1a0c34387190ede 0x1f6c05e87b50f9a 0x4ee2c187bd0286 0x1eb4071856f0525)) (q (w 0x50409f813b054e 0x160c3de80bd0f6a 0x50409f8bfe8277 0x16a422f85d28287) (w 0x38c62e81428adf 0x160c3de813b0f82 0x1ed42cc80bd0f6a 0xf044b540bd817a))))) (q (q (q (q (w 0x16661e084828277 0x1eb626983a1187d 0x2f43d889131841 0xb023e9c8db0f9b) (w 0x1f5c3e6871518d2 0xb0c49242c18fa6 0xe2410583368f9b 0x1f4e22f847c866f)) (q (w 0x9e4338888f1335 0xfa43da82c30186 0x103422285850b8e 0x1ec409e813f0bba) (w 0x4f616087db017a 0x26c2160c2c31591 0x1ed43e4845f0642 0x1ec409f85850b02))) (q (q (w 0x2f609e87c1017a 0x28d209ec5890f91 0x237413947b18186 0x1f261258a488f83) (w 0x10ca3edc3a3093d 0x235c09e48db86da 0x1d3c34381430f6a 0x2f605e87d70b26)) (q (w 0x2d441c7857512c1 0x50e0618910827b 0x263a361c0bd0d85 0xf342b848d797ae) (w 0x101c3a448dd8a3e 0x26c628c85c8924b 0x1f5a4edca371495 0x1ed2361c6c3152e)))) (q (q (q (w 0x4fc44789510b16 0x1b0c05e87bd0282 0x4fe1c48c0c817b 0x31020a0c37d1821) (w 0x10f42a046c389e2 0x1ed62aa8b048a83 0x2aba02cc35f00b1 0x7dc28b47bd89e2)) (q (w 0x1f5e0f78b4e8a2f 0x30f2337c4650cdd 0xdb45264a3589ba 0x19be1d9866e946f) (w 0x30a24c9c4a11325 0xb745644a4d889a 0xcde19b81249507 0xacc0588b270cf5))) (q (q (w 0x6c413b82730426 0x1944302898f0526 0x2f40c1825f0d0e 0x6c40f882728cf7) (w 0x97c32886050cf6 0x97c30288d50306 0x1c4419d84b08cf7 0x6cc51c84f30cf6)) (q (w 0x23562508183099e 0x6ca557c15d04ed 0x242a582c18500be 0x223461d44418882) (w 0x14bc4e24b21911e 0xf7406e83fc938b 0x9225bec321169f 0xa3a332c0bd0cca))))))) (q (q (q (q (q (q (w 0x13325bfc2b3056a 0x854109898d931a 0x2ffe19084ca97af 0x208c1a04c0d8942) (w 0x3f2608c74d0d6a 0x215459e4c2181c6 0x3096022818c967b 0x120a614c0dd07f5)) (q (w 0xff261dc58f173e 0x14042554c3d8642 0x58a61fc5790616 0xf0461d4c4183de) (w 0x317e22f883e98bb 0x16a630c31907d9 0x8b611685470666 0x13fc199c9831455))) (q (q (w 0x1f6e3ed84989307 0x126a631c44d0b91 0x1572633c3cd0896 0x290a634c2110436) (w 0x89c3784a43880e 0x15740fa87bc98db 0x23145254c6f8aae 0x31ce16785bc98e3)) (q (w 0xbac12f8a5305f5 0x16bc23185d294a7 0x31de09b812898eb 0x240a63ccbd90ba9) (w 0x31ee05e846308ca 0x3a17fc2ff0ec1 0x11fa63ec3cf0792 0x272a63fc48106da)))) (q (q (q (w 0x2f445049cb817a 0x1cae05e872a9143 0x1eea418c0bd1061 0x2f42f447bb817a) (w 0x17b605e85ec8bd3 0x27022fcc0bd0bf1 0x2f42fa49c1817a 0x196e05e865a8beb)) (q (w 0x195a32ec0bd0cb9 0x2f43084657817a 0x184e05e86128c23 0x1f8a0ebc0bd03ad) (w 0x2f430f47e3817a 0x2aee05e8aba8c3f 0xae2481c0bd1205 0x2f45c242b9817a))) (q (q (w 0xb4e05e82d2970b 0x2c32003c0bd000d 0x2f45874b0d817a 0x236605e88d8961f) (w 0x2eea5c8c0bd1721 0x2f43824bbb817a 0x2f605e8c568e0b 0x252262bc3b11205)) (q (w 0x160440a4c81859a 0x190c0c74c838b0a 0x19ac3734c858bea 0x196a46dc8db0dcf) (w 0x190c0c64c878bea 0x32260588b270bea 0xc8c29689c10e51 0x322e43c8961072e))))) (q (q (q (q (w 0x323641a81530fc9 0x1452647c54b0ad5 0x12844c984ad06ea 0x17d431d4c9182a6) (w 0x19040c6463b82c2 0x11942ec4c938cae 0x325e1df855c992b 0x6400780150dc5)) (q (w 0x17e41a94c999092 0x32760a982769937 0x327e0e780310391 0x82610582090249) (w 0x10ba440c1471101 0x18ea650c65f0dca 0x18ee1398275004e 0x14dc2e983910aad))) (q (q (w 0x1d2c39b87431162 0x840f787049947 0x3ec080827901c2 0x329e150827e994b) (w 0x32a622e84590d79 0x2082655c2150a59 0x35c1f648218542 0x32b64ba876881af)) (q (w 0x14c40c185d50362 0x38c1484caf8b52 0x13e42e24cb184be 0x32ce02a83348b8b) (w 0x21c265ac153036d 0x60c4c74cb78b8a 0x32ee2d4889e9973 0x293a49bc531126d)))) (q (q (q (w 0x1ad40db83490292 0x16543a7874d0ca2 0x3d43d24a4f89f2 0x20642c58828997b) (w 0x6d41a281830642 0x1d3c3a686510d6a 0xd941b0835b0b2a 0x33062838902997f)) (q (w 0x14c42688713147d 0x33162bd8bfe9987 0xa7a663c1830369 0xa5265ec819197a) (w 0xc841a04cc98ba2 0x333618d84d29997 0x117c667c0e31641 0x134c0bd85871076))) (q (q (w 0x1bc5424cd189f6 0x293e0378a4e950b 0x1562669c87d10e1 0x15f45e84cd589fe) (w 0x13e42e14cd78526 0x12ec01e84b899b3 0x15fa01ec4f903be 0xf4c2b34cdb816a)) (q (w 0x206266ec8490bc2 0x21b4118858911ee 0x38c3114cdf8b02 0x2f841ff462388be) (w 0xb3465b4ce188be 0x111c24d4cb78586 0x339622f883a99c7 0x12ea673c5871075)))))) (q (q (q (q (q (w 0x7a40f2885511c6 0x1a1c35041e989f2 0x2f42350c74f0e86 0x1a1c07184a7894e) (w 0x238e3a1888d0e9e 0x334a47bc23111ed 0x334e16184f9059a 0x2062674c4450075)) (q (w 0x1a6c1804ceb8b12 0x23b2677c74f19db 0x23d2678c29f05c6 0x33ce3a7869b0462) (w 0x227c67ac57317fd 0x95c434853119ef 0x24ac66f885f0f0e 0x8c41804cf99162))) (q (q (w 0x290267dc74f0d36 0x337c42f85310642 0x33fe118830299fb 0x17244248427142d) (w 0x13e4166887118c6 0x3645a44d018586 0xa84140829f0186 0x33fc1618d01100a)) (q (w 0x162c41d8cfb05c6 0x1a6c37e8cf31032 0x33ee2c9874f0e9a 0x206267fc2ed113d) (w 0xfdc14a4d0185d6 0x3416013815e9a07 0x341e0fb81fb0959 0x342667d840d10d9)))) (q (q (q (w 0x342e16282cb0cb9 0x2234458888910f1 0x343e2c288189a1b 0x2124204883b0c46) (w 0x33ec43682311a12 0x234646882fa9a13 0x1774434893710e1 0x344e2c1883a9a23)) (q (w 0x20146698a5301c6 0x344268ac8190462 0x20ec31188490bc2 0xa9c0f485a70b06) (w 0x161440c82eb1a2a 0x342466f885f0462 0x20ea67dccfb10da 0x17842c188490bfe))) (q (q (w 0x17fe66f885f0b4e 0xf4c424845f13c9 0x167c41d8567075e 0x13e427d85ff0b06) (w 0x7940ef825b04b2 0x1fbc66f885f0306 0x98413188308bff 0x33ec2ff8d0e93cb)) (q (w 0x34264e08b2e8bff 0x20ea5d5c45f1755 0x337c42f8bab0812 0x16742b34bab80de) (w 0x13e427d8bab075e 0x33ec12d85ff0fde 0x13ec66e81e503be 0x33ec12d825909f2))))) (q (q (q (q (w 0x2e4a2ffc1e503be 0x1b3442a83c50942 0xc241b589c10982 0xd140c281490056) (w 0x2df44de81b5036e 0xc8411884f900de 0x2062366ccdf10be 0x1bc6638bab8b16)) (q (w 0x16443a786510462 0x33764368cdf10be 0x194466e86cd1075 0x1d0c495888d0e9e) (w 0x21b42c8874d0d6a 0x25412d854d0bfe 0x1fbc0f281df04b2 0x2c644a846cd99f6))) (q (q (w 0x24ac3a786870306 0xb3c4814b198e86 0x187a688c2c719bb 0x4040c280b1004e) (w 0x331c0da81b701fe 0x18bc1f88d1580de 0x1fbc2cb874f0ca2 0x21b467d8cdf10be)) (q (w 0x6da68bc2310bfe 0x9c5dd4d1982a2 0x1bc63f8101036e 0x15d41ed85d30a76) (w 0x345c41d845f10f2 0x194444688b10dfa 0x1d3c3a1874d0c5e 0x17fc43686cd0b2e)))) (q (q (q (w 0x337c42f823109de 0x29522ffccfb0fde 0x1bc45346cd8642 0x1fbc11885851032) (w 0x96c19084e110aa 0x217c2ff81e503be 0x1cea52acd1319be 0x32f2676cc9719da)) (q (w 0x336265ec2e305d6 0x13fc43885dd088a 0x1cc464b85591092 0x12841188bff1256) (w 0x21a429884e510aa 0x217c2ff8a5509ce 0x21b252acd1319be 0x2eac47bca5511ee))) (q (q (w 0x21b41188cf099f7 0x20944134cf194aa 0x3c4075869b0d1e 0x8c42cb87a50e9e) (w 0x20966788a5510da 0x165c3a1888d1879 0xc240378cbe99e3 0x8c422380d507da)) (q (w 0x21b43f78cdf10be 0x26743474cbf94aa 0x42404280a10586 0x4ac09786ff084e) (w 0x4cc4248477142e 0x1bf414c829b197e 0x9642cb87a50e9a 0x7940ef88250386)))))))) (q (q (q (q (q (q (q (w 0x17fc118836506c2 0x33ec41d8a5510da 0x8c465b83028143 0x20142c8874f0d36) (w 0x17fc2b28a5510da 0xb8c5d140a18142 0x70c67c8cfd0533 0x21a412e825b012a)) (q (w 0x77c2c887430142 0x295443685ff03ca 0x164a050ccfb1076 0x23dc40c41c391c6) (w 0x1a1c68140a18142 0xbac3a78b190d42 0x1b3212dc5970306 0x12ea12ec88d1256))) (q (q (w 0x28427c81bd0372 0xa5c13f8804837b 0x4bc1618cd30292 0x4dc17d81b100ae) (w 0x1fbc12c81a30342 0x36422b85d11092 0xfe44b081bd0f4a 0x134442a8579187a)) (q (w 0x77c1908aa1099e 0x2840bd823103ca 0x22343a786510d36 0x217c2cb87431256) (w 0x33cc40c405799be 0x15c41d85970b16 0x68e32e872e80af 0x77e22685df0b95)))) (q (q (q (w 0x337c0f285850349 0x696050805710da 0x160c41d80e313fd 0x206402b886d0462) (w 0x30c05081a50332 0x10342d341a58586 0x6e40d2827e84b3 0x6ec14180a10376)) (q (w 0x1c720d2c0a10372 0xc0a0dccaa117d6 0x160c43641bb84e2 0x334c0dc429780ae) (w 0x5ec66f885f0462 0x21540d288050142 0x69614b883b037a 0x2840f285850341))) (q (q (w 0x69402b886d19be 0x28627c84ba80af 0x15c2b489a910d1 0x21220d0c4f909f6) (w 0x1bf40d081a5889a 0x171416182fd0d32 0xbac27c85c3084e 0x68643885851032)) (q (w 0xbac689893f1961 0xa9c40282cd1032 0x2820dcc5850342 0x296465788550292) (w 0x1604121885f0306 0x68417581b90fde 0x13ec02b856910d2 0x6862c2881909f2))))) (q (q (q (q (w 0x15bc3b486031771 0x20ec298845f01c6 0x68412c41b98b06 0x160c67289a08343) (w 0x17142e182c3084e 0x21c20dec2eb09f2 0x160442f81bd0372 0x13ec02b856910d2)) (q (w 0x68442441b989f2 0x2ffa0d0cd0f0372 0x31c437a85731256 0x117c29883bf0902) (w 0x22b43a985d88373 0x117c07182eb17c2 0x16040dc885e837b 0x177442485db10d2))) (q (q (w 0x7220f2cd130342 0x2c431d42598292 0x97c65c82750522 0x266c4d98a2b0316) (w 0x181434385a9059a 0x32ec3b388930ede 0x17d4321429785d6 0x25ba1b2cc470537)) (q (w 0x2f8467088ad0992 0x38c17581bd08be 0x1fbc12c84ac8acb 0x128427f89370486) (w 0x227c3b3822700ae 0x5b405042598b52 0x60c42a88050fde 0xa540bd8259052e)))) (q (q (q (w 0x21a444f876f0d0e 0x38c2b288490bc2 0x217c40c883b05d6 0x16a42c085850b06) (w 0x167c0f288710342 0x6a426640a18342 0x6861138717179a 0x1d74495870b15b1)) (q (w 0x79625087550eb6 0x2ffa12cc32114bd 0x180c38b88790af2 0x171622f856f0ed2) (w 0x1f4a2ffc2b31205 0x1bf40d2868f877e 0x14c42138c0d0e36 0x217c27c85c31a26))) (q (q (w 0x21a4272885509be 0x227a0d2c0a109ce 0x1dac515855905f2 0x24ac38c88930e62) (w 0x16a429884ff0e2a 0x1a846068d128d43 0x21a40d288710a62 0x217c272885509ce)) (q (w 0x344a0d2c0a109be 0x6942ee88490372 0x137c42f84e710d2 0x155a0d2c0a10fde) (w 0x89c39b84ab0672 0x32f465d87670ed6 0x303454a883b02f6 0x21c427f86a114be)))))) (q (q (q (q (q (w 0x21a42508531034a 0x1394273885f10aa 0x69605087ef09be 0x69437c89071379) (w 0x15b41d7845f0902 0xc8402b84f909f6 0x21a426d885f1076 0x229c68744df8142)) (q (w 0xf4c3c3806d0482 0x20ec19084df1092 0x215426d885f034a 0x13ec2b680a109c2) (w 0x160c02b84f910d2 0x240a26dc0a10b36 0x13a226fc5030a02 0x136c2a680a10b02))) (q (q (w 0x343a274c1a5034e 0x90c1908cc30306 0x135c42f84db034a 0x69668980a109d2) (w 0x1d4a26bc1130605 0x136e47388a9115a 0x166e17584e981c6 0x297a366c6db1495)) (q (w 0x1c5c5ff46a18d42 0x292c36687690af2 0x9ca366c3210a62 0x114c2e146db82a6) (w 0x2842d081a48e17 0xc0c4ad81b68143 0x168617f8a2a834b 0x60c65d8cad147d)))) (q (q (q (w 0x31aa3a9c24305d6 0x1012412c4a102a6 0x20ec3d2846f080e 0x20ea453c0d901c6) (w 0x117c3e248f7880a 0x1af4214847c8f8b 0x336a49bc4ef165e 0x23644e080fd04ce)) (q (w 0x15fa49fc349061e 0x31413180fd0172 0x25be1a4830f1382 0x2aba4cec2e311d5) (w 0x2e5c25549ff818e 0x24fc033833b0962 0xc9418f89370c72 0x1ad43a7862f0b52))) (q (q (w 0x1284561874d0dfa 0x21b42c78745044e 0x31464d49378142 0x29561308272927f) (w 0x174a147c265051d 0x2c3252cc4610a76 0x1a941884ad98052 0x16cc5cc4b198bf2)) (q (w 0xc8447b4b978142 0x339a47bc3470636 0x217c2c4881901c6 0x1ac07f80d911ee) (w 0x121c24783d30f0e 0x13e427d856b075e 0x2d2c4b7448780ae 0x198c124806b01fe))))) (q (q (q (q (w 0xc0c53586570c26 0x18bc34d84ef04d2 0x1d0c458892b0e9e 0x1434250874d0d6a) (w 0x1d1444982cd0b76 0x16a4050886d0b26 0x11bc203849691ef 0xc6c4538baa92df)) (q (w 0x321a453c0ff068e 0x2ae429e87d78fae 0x13bc1758bcf11da 0x1d1444982270d0e) (w 0x164c3a7869b04d2 0x2eac5ccc0a110da 0x18bc453806700c2 0x164c3a686b50e9e))) (q (q (w 0x311a453c0a110da 0x1842f68b990c7e 0xc845be834700ce 0x24ac44688a71076) (w 0x164c3a686b50e86 0x12840d380a110da 0x2e8e223896e914f 0x2e625dcc4631935)) (q (w 0xfac40c8319003a 0x2d2c1ad84070b16 0x1d0c495885501fe 0x1d3c31781010186) (w 0x2fae050886d0b26 0x2e641e286ab188d 0x19c0358061067a 0x2e4c3a282271586)))) (q (q (q (w 0x164c3a1892b0942 0x3222355c0a110da 0x38c1a2853d061e 0x20ec1908aa1181a) (w 0x1aac07f810117d6 0x24ac3a7862f1092 0x164c3a686b50e86 0x215425080a110da)) (q (w 0xf6c23183f88d57 0x1aac4534b998642 0x1374271885f10aa 0x1d3c31781a7090e) (w 0x21242c9874d0d6a 0x121e050886d10d2 0xbb401380b1190d 0x3fc08082cf009e))) (q (q (w 0x28fc47681b704d2 0x26f43c382410606 0x1a6c27783af07a6 0x1ad43a786510c5e) (w 0x28443685930e9a 0x184438f46ab80de 0x7d42898a6b17d7 0x29c42dd830306ee)) (q (w 0x1d1444985a909de 0x1a6c13487431162 0x28443685930e9e 0x2f3c264834498d7) (w 0x6dc41882f90052 0x201414281490366 0x31ac16182cd059e 0x3fc08080b10186))))))) (q (q (q (q (q (q (w 0x18bc34d84ef04d2 0x1d3435a874f0ca2 0x1bc050886d0b26 0x187a635c4a50fde) (w 0x32845384cad84c6 0x130c63584ea995f 0x1fbc355856b0142 0x13ec43480571092)) (q (w 0x17d45c24c6b89f2 0x286c50c83030096 0x3fc05884ef059a 0x1a658c06f0202) (w 0x26f41a4804d061e 0x217a65bc0b100de 0x8e40db4cb98b0e 0xfdc41d4cbd829e))) (q (q (w 0x13bc1c78cb91396 0x330e20383ea997f 0x330c41d80e1000d 0x32fc4e48309061e) (w 0x2c40618cb1196e 0x16a413480ff0202 0x1d0c458862f0d36 0x215465e874d0d6a)) (q (w 0x1aac2b5885f09aa 0x13e427d886900ae 0x164c3a7865100de 0x1fbc63580a110da) (w 0x121e5cb8849090e 0x2a7a5cbc0eb1451 0x15b2635c1850652 0x15c27c84fb0d56)))) (q (q (q (w 0x10ac1ca86bc8d57 0x212424184810852 0x2c401489c10d56 0xd2407f8101009a) (w 0x1ad437e89bd00de 0x165c3a7874d0c5e 0xebc050886d09de 0x15c27c84fb0ada)) (q (w 0x217c1d788a68d57 0x1fbc271885509ba 0x15c2b4856d0d56 0x229e43484f909f6) (w 0x206418489370681 0x201441d858b16d6 0x120435a88f708be 0x1d3437e8483084e))) (q (q (w 0x2124050886d0b2e 0x138c42f8855114e 0xebc35587ef09ba 0x13ec24385690ada) (w 0x121e434805709f2 0x285c1a284271045 0x21fc17e46ab8642 0x23de27c82e7114f)) (q (w 0xedc1a483730905 0x2e1c5c28d14926f 0xc945a64cb189de 0xbf41a28b8505d6) (w 0xfb416183090606 0x32c423f84270b92 0x13e427786ab11ee 0x2c406186510d36))))) (q (q (q (q (w 0x1d3c31780ff0202 0x1d3435a86fd126e 0x21b43f7806f0b2e 0x21c42ef88490142) (w 0x286a355c869090e 0x2c2c40289c10096 0x117c5978b030006 0x1bc277845b08c2)) (q (w 0x2d4a47bc8550162 0x16bc3368abb170a 0x2d0c24083b11396 0x135442a8cbd11ee) (w 0x1a6c27786ab10be 0x22c43a282270ca2 0x18bc08080ff0e86 0x1ad437e89370e9e))) (q (q (w 0x1fbc03785970e9a 0x177c42480a110da 0x1aae434848710e2 0x120402680291a11) (w 0x15ac1d789bd0692 0x40405889370d56 0x18bc35a86fd01fe 0x1bc2cb874f0e9a)) (q (w 0x13bc27d85df1092 0x21b4434805709f2 0x1fbc24388710142 0xbb413882d28d57) (w 0x4040db82b303ee 0x18bc32883030602 0x13bc2cb874f0d36 0x1bc12080a110da)))) (q (q (q (w 0x1fbc24383d30f0e 0x13e427d86ab0ada 0x336247bc86900ae 0x1d3437e8483084e) (w 0xebc47b88490b2e 0x13e427d86ab0ada 0x284436886900ae 0x12c2355c48710e2)) (q (w 0x2c44e0830f004e 0x128407f81011696 0x2c2e46c8baa91ef 0x31440282dd10f9) (w 0x1844e08b0b1692 0x13bc59788f700ce 0x20ec050886d09f2 0x2d1c24148f788be))) (q (q (w 0x20ea585c3b70616 0x21e440c8b478b16 0x223420b841511ca 0x11fc562847f1162) (w 0x128458f8b0b11ee 0x1d3c317887109de 0x1d0c4958745044e 0x21b42cb874d0dfa)) (q (w 0xbac5d548f78142 0x117c17e883b169b 0xebc402848119a6 0x2154271856b03d2) (w 0x7a602b84f909f6 0x19c03085ed0cc5 0x7c41a38cb18492 0xbf455c831b1612)))))) (q (q (q (q (q (w 0xbac66880950602 0x15ac40c83af07ae 0x23dc42f84dd0b12 0x22c435a86fd03d2) (w 0x1d0c3a6869b0d0e 0xd6c27d85970e9e 0x69c02b84f906c2 0x21a443885df1092)) (q (w 0x20ea04ac0a110da 0xd1c18483211486 0xf4c3c3806b0692 0x23dc42441e9875e) (w 0x16543a686b503d2 0x1374271885f10aa 0x1aac04a85690ada 0x13ec434848710e2))) (q (q (w 0x284436805709f2 0x2561738b7a80af 0xf40f4c2dd18c5 0x13e40f4403d89f2) (w 0xb0c6078cea83d3 0x215401e8c6309da 0x6dc0f4880502a6 0x21242a684f900de)) (q (w 0x165c3a786510d36 0x1fbc12180a110da 0xebc671403d80ae 0x14c4525855d08ae) (w 0xd862c4885e86b7 0x1e9440c813506b6 0x178c2d4830105d6 0x1534121803d10e2)))) (q (q (q (w 0x22c43a7869b1092 0x165c3a587370e86 0x28443680570fde 0x284527886c807b) (w 0xf5e22383ec86b7 0x1572243c1830bd5 0x215227dc3910a6e 0x15c27f854f06b6)) (q (w 0x17ae1b68ca086b7 0x2012355c06f0691 0x85c0da41e983d2 0x195c0c089c08f0f) (w 0x21a61bb8c3a8f4b 0x11fc21385e719b1 0x28423c80570a9a 0x14c465c48f790e2))) (q (q (w 0x1d2c39b855d149f 0x28443680570b2e 0x23dc22f883b077e 0x21b42cb874d0dfa) (w 0xf412180570142 0xd6a47bc0570fde 0x1d0c45885d30aa2 0x28443680570b2e)) (q (w 0xd6c64b4cb78b52 0x15c2cb874b0e6e 0x2eaa1adc0a110da 0x15444818bcf05de) (w 0x117c41d835b046a 0x141465b845b08c2 0x21b402b84ef0a0e 0xacc66e435b8142))))) (q (q (q (q (w 0x328c2778a791466 0x16e42dd842b0852 0x165c3a2889306b6 0x28443685a900ae) (w 0x32de121855e9757 0xd6c2dc8bab08f6 0x224c39b88f70b52 0xf42cb87450e96)) (q (w 0x28443687ef00ae 0xd6e1ee89c0807b 0x1fbe2d584130b71 0x11fc24084291251) (w 0x37407085f891ef 0x16b416485ba9757 0x32fe21589029973 0xc0c16184f918c5))) (q (q (w 0x164c3a7869b10e2 0x195a631c0a110da 0x318c4244cc38a72 0x38464984cc98c7) (w 0x14c4525827d0ae6 0x13bc173836186c2 0x24ac44681a700ae 0xf42c987431162)) (q (w 0x334614480a110da 0xd82669c2eb1032 0x69c02b84ef1686 0x2064458892b111a) (w 0xf42c9874318a6 0x8dc66980a110da 0x17621b0c057047e 0x164c3a188b1149e)))) (q (q (w 0x2d3402b80a110da 0xd8663183611076 0xbb440c89b319a1 0x1d14449859b0b52) (w 0x28443680570b26 0x1d0c458888706c2 0x28443683610b26 0x2d362d48a4a949f)) (w 0x2844368a7906c1 0x34045278b4686c3 0x149f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,234198726703366148),(7,1053962173398220933),(8,436900846270709768),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(22,53198639737299335484866695),(29,14765719685),(30,1925288),(43,1925232),(44,557135889458790364289495687303),(63,8191075032088661450767),(73,136903559659574),(74,25636487227),(80,2040043),(83,29059162171),(91,155037179535383),(93,130869245464505973024653331),(94,3456759802112935725411180041723928952518623236),(95,13135072653769861513252),(96,118209647992979),(107,120959433875589),(130,4612194981816908046377),(137,21542109192),(145,463901001410486280),(157,436900845599203336),(158,115465403821309382422569039),(159,138554573168781),(160,14497226957),(161,16980312085),(175,10773132750418941878276),(176,10773348923201055662084),(177,10773348927599370608644),(186,810742502202318980),(187,1026915284316102788),(188,1026919682631049348),(198,10846928735012546469894),(199,10847144907794660253702),(200,10847144912193109417990),(208,8539926918379562255679575762018345),(209,1652879341253935148),(210,270242368673054728),(214,136350247559288),(220,62129319977047),(221,1441181021038223381),(222,60479649800247),(225,544983388365766711),(235,1806001728584532012),(238,911232080909486138256526188585),(239,1139543212715417788),(242,115154353777909426801123369),(244,139103993339956),(254,436899746759098376),(260,1067474069577007252),(268,1396146124410445839),(272,128452426897000134244352014),(275,3416421),(278,4888652519339961606468618897391751),(300,1612350795918647383),(301,544992185599582249),(302,1860043277261791270),(308,21475860539),(318,14094852763866106617878),(325,180326417072145),(327,1396149973305188390),(331,563012082740944949),(332,828762947890700311),(333,162179173105668),(334,153934379515921),(348,262462330902642123870004674578),(349,126035017979635242799349786),(351,1135011022027194523),(352,17181941821),(361,37480611392548597437677612),(368,175925887311889),(383,209461126332464),(386,887298196832829572),(387,126458200121478),(396,125358017388676),(406,8892371093253319286929),(409,940942028867029695485570416676),(410,117661570228358),(411,72544293960510362747142292),(425,1837526928123871308),(427,923326993851793540),(429,1787976886391980036),(430,932334193106534532),(432,129199059484734),(433,986377388634980484),(434,7261357683376656168054850616082436),(435,119860593524899),(440,227055459819542),(444,126941195970631135958433804),(448,14497194132),(460,8377581055865370199753447348756550),(462,140754468700221),(463,128452427041132916653998094),(467,70730462401132714161070230),(491,15101100180),(495,1751949738842415122),(527,129661795582611912733114394),(529,1008928926440472731),(544,140754468692149),(579,1333122118241820708),(593,216060880781411),(595,103374594950228149008785430),(619,32988570222600),(621,4612109404625277739030),(623,279807396018245097444260397102),(628,563001636306796599),(637,1657386791655301168),(649,13429734148748914294828),(650,13429788193594314162220),(651,110016271317446433922424869),(656,1585447395251576900),(660,1135039063399170220),(661,1135037413527748780),(662,13503521126143398363182),(672,1153060609002791128),(676,131957436235982),(677,131407076245678),(681,12987016795678822875185),(685,15680241429891399680048),(690,549495785898303543),(695,1720443784515035223),(703,1878068121400131634),(716,193520556802065),(717,68725785681975),(720,37783433377473434231472176),(735,1711436585126035516),(738,563010433473847383),(756,213856219611140),(757,3911142140323983663182),(758,216055242866692),(759,8412548563055132721192),(760,1585320401457160201),(761,124824616366432827151122451),(762,222652312633348),(763,3318039),(764,224851335888900),(765,3514711),(766,15385147558008749203476),(767,262470492037476331144125726764),(768,129660319644891343849947155),(769,3449175),(770,3547445),(771,1860016886029533206),(774,3481873),(775,3547409),(776,1751958533056086060),(777,1769972931565568044),(778,14646976032994075500562),(779,8412530531066719535204),(780,3252501),(782,3252503),(783,3173083187703512612868),(784,66526963810384),(785,53332152868912),(788,3449113),(790,3514649),(791,3547417),(793,3318043),(794,3350811),(796,3252517),(797,6247229764068414440926157362839558),(798,3350821),(800,3252519),(802,3350823),(805,2892073),(806,3481897),(808,3547433),(809,14499402080404399087634),(810,14905230450026009223186),(811,1783483730447679532),(812,136353871233078),(813,1819512527466643500),(814,1842030525603495980),(815,1751958535203831884),(818,2271751207637107473949635981131780),(819,1373656166504710220),(820,1769972933713313868),(821,1806001730732277836),(822,1824016129241759820),(823,227056735150159),(825,65591494578024475350147206),(826,3121461),(828,20736819220),(829,71951726636971100703095590799884451849),(830,8117414157133750108307),(832,3449143),(835,3547447),(836,1787978535861379090),(837,32039855021076143770533906),(838,175929444237353),(839,1585329197751697495),(845,3547457),(846,3252549),(848,563012082741321798),(849,3318085),(852,3318087),(853,180325276221481),(856,3023177),(857,3481929),(858,3514697),(860,1837518131762454546),(861,224307217989731),(862,1783483732595425356),(863,3318109),(864,3318111),(865,1837528577726980174),(866,80273342496875),(867,756685010740740136),(868,1026900988382969956),(870,549501283859152983),(871,1134987379439861884),(872,1080944183911415920),(873,963850593599782998),(874,819735405523927094),(875,1035908187637710950),(876,3579091736498750930966),(877,11363649245956354228265),(879,26297162157928486757777430),(881,1008886589873487968),(883,1571814550109012044),(884,810728206269186100),(886,1580821749363753036),(888,107605761626495690282967060),(889,125907236061293),(894,3514721),(895,8120664112),(897,107605761594952351419375657),(898,6247244619348885847475056300572676),(900,34156213174253781957345348),(901,17181941996),(902,544994935318528068),(905,2941225),(907,3449191),(908,3481959),(917,6247244619348885847475057709973510),(918,170981440864318),(921,1265563178176659478),(923,3481969),(924,15385039458423552778281),(926,1860053722890649650),(927,1117012568181407864),(928,563012082606710825),(931,3088753),(932,139103322177684),(936,107605761626495690752827428),(937,563012082740944937),(939,22078996488),(940,9445872508401713119436),(945,3137893),(946,544968543817842708),(953,544968543952085012),(957,8120680508),(963,10920756244804012417032),(967,1477240606530576454),(972,86871217586308),(978,2150079035656061487387155575750660),(982,8781695141206916644998),(984,120960775135253),(986,4575283472122811891761),(988,1657393389933207569),(989,7220787912409933663545093641322532),(990,37480722248671019093557292),(992,544968543817842724),(994,1540284404713701431),(996,62870599741582824055120008),(998,1153060607592603709),(1000,1035926876180766772),(1001,1585320401323090000),(1003,517288350901202567492977914605763867754500),(1005,9445746396616225054880),(1009,14648255077280829849604),(1015,1711436585126060123),(1020,1080990366486618164),(1030,66528037290001),(1040,100617462030469),(1041,14765162565),(1042,107599010140683813456879657),(1043,103366442524805),(1044,981902380337037398),(1045,1477242806694608904),(1046,436899746759081992),(1047,1116972980930379896),(1048,262474420308376188456381071364),(1076,544995484805759053),(1084,1540287703718486098),(1085,12618036870511105556559),(1086,16980476092),(1087,16980475965),(1088,8634116660276118233255),(1089,2892057),(1090,436900847075622920),(1091,210015110283326),(1092,210013029818430),(1093,423386198426435592),(1094,3383639),(1095,3383607),(1096,18790662151),(1097,3416445),(1098,3121505),(1099,4612235516962065334364),(1100,4612235513113774637133),(1101,127558718431396),(1102,421967749281292422864199527452802608578564),(1103,1720442135448969278),(1104,4095641104608263618604),(1105,1265563178176757782),(1106,1396183508611162134),(1107,175938840920126),(1108,1544786353395785750),(1109,1013432525396541492),(1110,1540282755446104086),(1111,1396149973036736534),(1112,3383679),(1113,3137917),(1114,1612349146651205702),(1115,3137657),(1116,3448953),(1117,2891897),(1118,25568968752),(1119,86871083196465),(1120,3579091739247999860806),(1121,549499634189058140),(1122,210562987049040),(1123,67076518035516),(1124,1139538264442970285),(1125,1139543212447015108),(1126,23689936956),(1127,436900846270644272),(1128,169878707732528),(1129,210015110414430),(1130,886454532439467932373360123940),(1131,544969643463712806),(1132,218256749289476),(1133,37480611536681379645997132),(1134,77380587593332632860598448),(1135,210015110414398),(1136,27917778992),(1137,1697904892972613687),(1138,210014908956727),(1139,210015110283319),(1140,3137857),(1141,210013231210558),(1142,8120680496),(1143,563012082741002288),(1144,279253416688271382),(1145,544965795038437381),(1146,21475287088),(1147,123323420671532150286983262),(1148,1387138925356941332),(1149,210014103650355),(1150,1724940787072729168),(1151,34156213174254881468891184),(1152,9335137994716412084412),(1153,32039854985043497118449708),(1154,103366442524819),(1155,3449161),(1156,1603336997244919844),(1157,140754468700341),(1158,193520556761168),(1159,1720437186975481918),(1160,16980312212),(1161,3416373),(1162,9445872508950931939516),(1163,1153060609002676412),(1164,72845455256526777146785932),(1165,139100570427540),(1166,7010591510958125162646),(1167,16980050101),(1168,60479448268848),(1169,4169419057209629024276),(1170,139103322169492),(1171,3449209),(1172,15053052129185513554001),(1173,3383655),(1174,123314603055803474457083982),(1175,210013029646387),(1176,1013432526134640680),(1177,4612194985664729186352),(1178,4169459608299785142320),(1179,1585447395251560456),(1180,3468267138174572331028),(1181,1860048775424024646),(1182,14094852755069543628822),(1183,262470492037476325643882905604),(1184,3121529),(1185,1391681012522254396),(1186,8120664119),(1187,32989040254996),(1188,208915598639164),(1189,208915598770236),(1190,208923115102268),(1191,3121463),(1192,170427993702438),(1193,19931512840),(1194,27649359932),(1195,32989040230438),(1196,68725651259452),(1197,2629929),(1198,19931824176),(1199,30239925600294),(1200,1540284404713799750),(1201,1652879343401680972),(1202,277332120402588647808677019694),(1203,154486752968712),(1204,990845250644344840),(1205,436900846270726152),(1206,3137847),(1207,8302025743298779676831),(1208,12617949348),(1209,15385084510913977376818),(1210,3449129),(1211,13154099221),(1212,4612235510914550038588),(1213,4612235510914415722556),(1214,1387141674270367780),(1215,1878069772278399036),(1216,1463728159052120140),(1217,114861087508182335404605476),(1218,139103120875679),(1219,122060556427423),(1220,11807055747636974305328),(1221,101167217672253),(1222,108210298332287599078989862),(1223,1396149973036736550),(1224,1139539361270186146),(1225,13134545706772720951337),(1226,549492487162134590),(1227,10920981453922841731110),(1228,208915598770268),(1229,170427993727014),(1230,210019539492955),(1231,193521630584926),(1232,436900847075967036),(1233,8855464076159572877366),(1234,279256165802983460),(1235,279256165802983444),(1236,193521630584924),(1237,1396163717401862182),(1238,563017030878871612),(1239,563017030878797872),(1240,1139543212245614780),(1241,1711436586065731629),(1242,14020088513050473570349),(1243,2695465),(1244,945901042579129439503023308849),(1245,68916889132202542184530068),(1246,180325276237865),(1247,13577312605488041033805),(1248,218254266122244),(1249,5192920853161189796119410466226348),(1250,9445818460804647608401),(1251,8191210155471317229718),(1252,180324605132841),(1253,945823066384076886365602168876),(1254,14020088513049064480837),(1255,1477242806694625288),(1256,1477242806694625321),(1257,114861087508179586625601596),(1258,1053946228801650850),(1259,3023201),(1260,2531609),(1261,1616859344019447902),(1262,101167217877140),(1263,2695449),(1264,22078980104),(1265,227055459819558),(1266,262474420123940274566078980100),(1267,18858098736),(1268,11275468809),(1269,508960088904769556),(1270,436899746758688776),(1271,1139538264442904740),(1272,34155733495845922967724040),(1273,279253416017051656),(1274,1585320401323008017),(1275,436900846270316552),(1276,68725651243063),(1277,153935319212039),(1278,2629913),(1279,1387164214124494853),(1280,563003285842878534),(1281,226506979418206),(1282,1265540635704983572),(1283,18790916101),(1284,140754468831420),(1285,1396146124611698710),(1286,14496276501),(1287,127558718095493),(1288,21542125576),(1289,32988570238984),(1290,18790817814),(1291,193520556802135),(1292,153935184723973),(1293,10920927384338228887560),(1294,1711436584052031539),(1295,1031445275443626117),(1296,11364185249079271792690),(1297,1333121018595975206),(1298,963862685744357416),(1299,87421241950355),(1300,10671538323),(1301,14020088513050473963580),(1302,8117553784115428581524),(1303,14020088513050473963612),(1304,4612194984565821653040),(1305,4501514520122959978537),(1306,5192923329041194579903115133526178),(1307,14021128846212858519629),(1308,13208364209366676987945),(1309,72845455265533976401526924),(1310,26391030841364),(1311,162730942472230),(1312,15237506057473788264470),(1313,139103322169540),(1314,139104932864196),(1315,1477242804882251784),(1316,62870636662092569238446216),(1317,1720442135448969310),(1318,9445872508951536083125),(1319,129199059484735),(1320,8117414164280978440340),(1321,270246217769156630),(1322,1387141674538803236),(1323,828762946816958503),(1324,1720442134777831503),(1325,1855545176266244144),(1326,1607847196761096240),(1327,1612350795918647366),(1328,1657386792527913008),(1329,1612356293946564678),(1330,77380144799408473029337248),(1331,9445746397715938082976),(1332,9445746396066469306528),(1333,210014908588079),(1334,71937838568131166416920721),(1335,563017031751532604),(1336,68727597662268),(1337,544992186069606422),(1338,140754468741308),(1339,104466222637215),(1340,68727597678654),(1341,544965794837348374),(1342,8117414171977224282260),(1343,1153060609002873020),(1344,1080981565830127687),(1345,17181941941),(1346,180333128056873),(1347,180327490813969),(1348,1477224662806372369),(1349,3121273),(1350,1612349146651090982),(1351,67102393539577835217404049),(1352,125906430894213),(1353,4169428079251954999304),(1354,1612349146651205670),(1355,3375225),(1356,1585328098239971391),(1357,72846082459336082153635976),(1358,8117414159882596286597),(1359,1612345298226036774),(1360,1612345298226176038),(1361,9445872504553489531077),(1362,237502699651134),(1363,15938495839774628634672),(1364,202317723689008),(1365,139100503318697),(1366,139102919516319),(1367,11363649242107861958661),(1368,1477236207812411397),(1369,13209309965288424849455),(1370,103366240927781),(1371,1396149973036482579),(1372,170428463505427),(1373,945818230016643570405973803052),(1374,31133566403654604560826376),(1375,1711436585126035547),(1376,8412706192895818137760),(1377,1603350193599430733),(1378,4575269962973801201740),(1379,4575269964073514156108),(1380,17181941948),(1381,7674638256168252850309),(1382,125358822293636),(1383,162730942472228),(1384,130307430326404),(1385,14765719733),(1386,16980312245),(1387,9150589481488032718968),(1388,310776963134562310),(1389,1396183508611162150),(1390,11437229051169969717255),(1391,1657454962584436816),(1392,53199119357156548477517959),(1393,202317723689040),(1394,544996034964373542),(1395,13577312604388126752847),(1396,84634990209952006361120772),(1397,10920657160112907026437),(1398,1589822349669490710),(1399,13134644792563942072388),(1400,208924121587772),(1401,1711436585461653564),(1402,14765719573),(1403,1026941673937477792),(1404,208915598762076),(1405,1711436584052031547),(1406,229256563884124),(1407,1711436585461653596),(1408,9150553421901131186296),(1409,37480832969667857997201452),(1410,1333122117302255623),(1411,37480832969667857997201457),(1412,1720545485649223727),(1413,13135667103081949831245),(1414,234199826416320516),(1415,307042983687456031321362907180),(1416,1333121018260430853),(1417,99143944944950097314693188),(1418,195720251220004),(1419,138552894521398),(1420,3689691126247949647876),(1421,1396146124343336982),(1422,688378080897308045903734677522),(1423,13209454080476299665487),(1424,15237433991081509568534),(1425,1711543788650594349),(1426,208915598639163),(1427,1612345298024325127),(1428,1612345298225864751),(1429,544994935452770340),(1430,1396172513025081391),(1431,1783483733065326668),(1432,8120336392),(1433,8120352776),(1434,1603340847884836932),(1435,1603336998922854436),(1436,16980025508),(1437,37480832969669508069965873),(1438,1026940575633997924),(1439,25636462686),(1440,210013029646395),(1441,25636356155),(1442,9194905620),(1444,8120352788),(1445,1612345298225651719),(1446,1720443784716410974),(1447,188022327394323),(1448,1720568579890094159),(1449,21475229743),(1450,108312969494662),(1451,8120565807),(1452,563003286044246076),(1453,1400676115538296870),(1454,9297974246605583335548),(1455,216195324518236168),(1456,3088713),(1457,66525822746632),(1458,277331515939669833294834925612),(1459,1720568578346590287),(1460,193520556818511),(1461,14765555893),(1462,8634103167071704154309),(1463,11437445226701466550279),(1464,972895727079120967),(1465,14610325770565971460142),(1466,1720442134375030846),(1467,2941239),(1468,195720251220036),(1469,210014103388219),(1470,188023401275411),(1471,1396149423549374502),(1472,72845418376549429549342860),(1473,15053047628335000698926),(1474,1819512527466668073),(1475,1824016129711661132),(1476,121510397182038),(1477,8117490733720645304465),(1478,72845455265533977341075596),(1479,1053943480022581410),(1480,51509735027116656698627264127892078596),(1481,1612345298024800335),(1482,175925887344657),(1483,12282224787),(1484,188023401308247),(1485,66526963810396),(1486,1711436586065690677),(1487,3088737),(1488,193520556818449),(1489,1013428127618302111),(1490,1139543212715417820),(1491,1153060609002873052),(1492,1044961020786016365),(1493,224855966539780),(1494,37782510954696409709248534),(1495,1540298698834763798),(1496,4612122919274464043068),(1497,66528037576798),(1498,1612350795918622799),(1499,8412544059460069523588),(1500,262472003526801257100560351236),(1501,846783026873813153361980653572),(1502,1544795152240623686),(1503,33249260510085932839911446),(1504,1544791303614152742),(1505,14765719621),(1506,508963388580560913),(1507,123709823836308),(1508,226504764604424),(1509,197370525368382),(1510,1603340847884836900),(1511,68727597809726),(1512,1540278906820018231),(1513,2924665),(1514,3088695),(1515,108210298300736012535848998),(1516,554009278781251606),(1517,544969643463712790),(1518,1387141674270367764),(1519,170427993702422),(1520,1544788004340949014),(1521,8302034753247350751377),(1522,76473450434700800018350225),(1523,68009715161149554038136982),(1524,66525151657992),(1525,1643872141999194156),(1526,77379554490087314904318097),(1527,1873523836016951304),(1528,139104932864148),(1529,72846488539946319787458735),(1530,279256165937201174),(1531,1013428677173084308),(1532,1139543212447015076),(1533,9445746397716005191839),(1534,170427993726998),(1535,1612349146651181143),(1536,1139543212782297220),(1537,18790662161),(1538,197366028582950),(1539,1049442079418425492),(1540,15101264020),(1541,563016481458937918),(1542,1612349146651205719),(1543,175925887426608),(1544,1697978015730499654),(1545,8302034751047790600351),(1546,170430141227061),(1547,202317723713553),(1548,1135039063399170237),(1549,123709958086810),(1550,2695489),(1551,1657386792661942313),(1552,1261055728110698504),(1553,495449291633590334),(1554,10846928735012546469897),(1555,8892253978219376681096),(1556,1540282755446358035),(1557,170435509936178),(1558,16980312260),(1559,14647174191377277050886),(1560,846777347407683732),(1561,141303889002621),(1562,1031424932129874068),(1563,1044961022195302549),(1564,175930249560117),(1565,66526963794000),(1566,1540287703248683030),(1567,1603343596529541197),(1568,10773348927599706152964),(1569,71335183677941553137254565),(1570,1139547611097506012),(1571,886453927976544622506294968326),(1572,4612231016111485501508),(1573,12349513892),(1574,136901480063140),(1575,9335115479466718380194),(1576,103374594981762692249214998),(1577,1860038328989499447),(1578,14020088513049064284205),(1579,262472608100405039658971807788),(1580,15385147558008279416877),(1581,14094852756718811013142),(1582,66526963793937),(1583,1117010363385913439),(1584,1026941675010949252),(1586,508960090381402120),(1587,9445818456959444689056),(1588,1657386790648406055),(1589,13208332683068834127879),(1590,126041880375618785197236244),(1591,7464233777429770628539699872514124),(1592,4501514517374382620752),(1593,1711436586065559597),(1594,210014103625815),(1595,68010268423848631332905102),(1596,14093857468346309992470),(1597,32040039493016630860300332),(1598,8634089656273022886021),(1599,193520556818509),(1600,208915598639157),(1601,16710942774),(1602,30829305680793252013326340),(1603,32038674249289996760563716),(1604,59485042142216731330278984096908746756),(1605,56826768724532771194585053812261797892),(1606,8412679160296561352741),(1607,596758434119235748101247860910),(1608,7383678546518012167724833513504809),(1609,262460819745340580137078677510),(1610,1720435536634175550),(1611,1657386792662081584),(1612,1008926177124515936),(1613,32039854985043494433767428),(1614,11363649242107862130708),(1615,8560118009301034123397),(1616,3911142140323983638604),(1617,1697924137312157775),(1618,6247675436386458527031313486430228),(1619,846777347407683748),(1620,14610298741271156154444),(1621,13503521126143398363185),(1622,25993897608793307228454916),(1623,309521583738530549931226791996),(1624,277313379838514095941117673481),(1625,117661570228361),(1626,10920927384338698674184),(1627,1657386792527724585),(1628,1711436585125765173),(1629,1720443784716410942),(1630,1333121018059104264),(1631,2535563673064669929031003797831724),(1632,2535581007852476998544657566089262),(1633,14610330274165867102252),(1634,1612349146651090995),(1635,10920936392637465042952),(1636,11437481277489053745174),(1637,1477237308465479748),(1638,1071984270166507591),(1639,1860038328989442086),(1642,13577366650333441073200),(1643,103374594950228148538884118),(1646,309517049676330112222100930606),(1652,139103322177669),(1654,508967237542461488),(1655,25300549680),(1656,544992185599803414),(1658,1612356293946564695),(1659,115465624150921100168716350),(1663,1720442135448969263),(1666,10773132750418941878293),(1667,1603336999258267693),(1669,1842030525804879918),(1670,1860043277261791294),(1672,37782842978067640652111918),(1676,10920711208807335788549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695774,get4 s2695774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c5a3c23f05f5 0x2ecc527836098c7 0xd8602b80a110da 0x293e2ae81f50aad) (w 0x2242668c3231381 0x31c06289c101c2 0x172416184ef194a 0x195c0f4844509f2)) (q (w 0xbb41738303047e 0x18bc34d805709de 0x21b42cb874f0c0a 0x13e42e482c30142) (w 0x172416182fd088a 0x212443884f9088a 0x21b42cb874f0d36 0x251440c41e98142))) (q (q (w 0x11142e482c30b16 0x21b427c81e91076 0x7a642488710142 0x38c023804519ad) (w 0x13e42f3870a9093 0x11e405080570a9a 0x260a0f4c87103d2 0xa0c16188550292)) (q (w 0xf41508c31186a 0x224c113805703d2 0x2156309863e89f3 0x13c438c18f04ca) (w 0x2f3c14a82910a72 0xbac4d988e31976 0xf40d384ef0b52 0x284436805703d2)))) (q (q (q (w 0x1d14449874f0d0e 0x13e201ec7431162 0x38c01e44f981aa 0x165c3a284f91032) (w 0x20ec40280a110da 0x16ec2828ca0807b 0x16a4232846314e2 0x1d14449836109de)) (q (w 0x21b402b883b0b2e 0xf40f482cd0142 0x16e41b68556807b 0x1cdc3a288930a0a) (w 0x32ec42f44f98e96 0x16443a188b10b0e 0x7a42c5881905d6 0xf4050886d00ae))) (q (q (w 0x20162038498807b 0x32fa42ac855031d 0x13bc4d989a904d2 0x1d14449874f0d36) (w 0x15c2cb874d0dfa 0x7a42d480a110da 0xf41b0846108b6 0x206417585d50a72)) (q (w 0x16a422f883b0b16 0x165c3a188b106c2 0x21b402b81e9007a 0xb9c32d403d8142) (w 0x2865c3805785da 0x14c40f4ca63113d 0x13be2d8889e86c3 0xa5240cc0d3143d))))) (q (q (q (q (w 0x109c347483b82f6 0x21b62b984cc90bf 0x240a448c5311496 0x10ac4fa49838852) (w 0x85c10f84cc93eb 0x263c0d48272943f 0x1a6c343860505f6 0x298e1758bda8353)) (q (w 0x54c250867b0365 0x17c07080fc8cf7 0x30d62fa805697b7 0x2eac2fc832907f9) (w 0xd4c2318b42994b 0x334e20b873c997f 0xfe466bc39711a5 0xe5466b4cd988ca))) (q (q (w 0xb7422689ba99af 0x337e09a879299b7 0x642670c50d0b75 0x338e0d981b70422) (w 0x6ca672c069036d 0x38402f83fd009e 0x29362ef8a4c99cf 0x219a2d6c5ad0b75)) (q (w 0xbac2ea4ceb8aae 0x6cc62081b499e7 0x33e626482949883 0x91c2af4cfb98f2) (w 0x13c427b8b9c99fb 0x19562fa86549a03 0x340e165815904f1 0x6c2670c2cf19c1)))) (q (q (q (w 0xb1c2d6416382c6 0x2aa61218aa89a13 0x1cf2617cc2f0cad 0x295c4874d0f856e) (w 0x7c57548919122 0x7c01381b694af 0x13dc27a873c95d7 0x345631f8ce29a27)) (q (w 0x52c68bc2cb04f1 0x34760fa81b69a37 0x22725a0c2ef1681 0x22760a9825f0296) (w 0x175a68fc08500b5 0x195a690c5b10566 0x210a11dc23b046a 0xb2452a4d23889a))) (q (q (w 0x87610e808294ab 0x12e2692c043068d 0x39455b4d2789aa 0x7ae01e81ea81cb) (w 0x26424e1c03d1385 0xf44ea4991807a 0xe9e01e83a693ab 0x52007c03d001d)) (q (w 0xf400c4015807a 0x2ade01e8b6c8033 0x28d25b6c03d171d 0xf46274a35807a) (w 0x313e01e8c7c971f 0xd0201ec03d1101 0x994687488186da 0x39c19183fc98fb)))))) (q (q (q (q (q (w 0x34a600786e89a1f 0x196a695c0f1053d 0x6436a4d2d85d2 0x4d466d4d2f801e) (w 0x1de45f2881a99b7 0x34ce00c86ce9a63 0x3c00c80150dad 0x34a600a8d289a6b)) (q (w 0x643634d378032 0xdd42ab4d39801e 0x34f65938c469a77 0x170269fc079007d) (w 0x15dc1394d41859a 0x351626c84bc9a87 0x34ce00780151a65 0x9cc31d81ef05f5))) (q (q (w 0xb14165865a9a8f 0x352e07586c89a93 0x12c26a6cd430b79 0xb1c3bd4d4f8942) (w 0x354e27f84b29aa3 0x28a6a2c16d1a89 0x42c0f54d558112 0x49408f807b1aaf)) (q (w 0x5b46534d599322 0xbd417981ea9ab7 0x654047805a9abb 0x357e10185ca80b7) (w 0x3586165815904e5 0x34ba69cc0151a71 0x29f40f54d2f802a 0x6646954a7d9322)))) (q (q (q (w 0x3ac07886e29a57 0x7dc0f786fe9ac7 0x359e29c85d49acb 0xc8c1fe80430689) (w 0x1d3435a8743111a 0x329c0b28d5c9ad3 0x35ae17a891c994f 0xd22653c2dd194d)) (q (w 0x15842694d6d86da 0x35c60fc82729adf 0x15c2ea855105f5 0x16a416685bb136a) (w 0x175465582fa9ae7 0x177c1e3849a9aeb 0x35744e381ea9aef 0x35e653582fa938f))) (q (q (w 0x1f2a6bdc5390ab1 0x3ac4174d7d8b12 0x275c2ae4d7f81e2 0x36066bf87a893af) (w 0x360e273824d193d 0x1e2a6c2c5dd14e9 0xf3c39f4d8780d6 0x2f045e84d898792)) (q (w 0x177c1e9849e9783 0x3636238873e9b17 0x2b826c7c4711aed 0xc745e44ae180e2) (w 0x177c5d34bc98cde 0x146427184ba9b23 0x139c2f085a69b27 0x32a64e08ca89b2b))))) (q (q (q (q (w 0x32126cbca6b1af5 0x36662ea80670a72 0x17d26cdcb771529 0x2b826cec6e30082) (w 0x6242664ae184a2 0x141466045358a6a 0x367e00481789983 0x112e21d844b0031)) (q (w 0x3fa6d0c1350f51 0x1ac12389e793ce 0x369622b859a9b47 0x3fa6d3c1350f29) (w 0x11345fd496792ce 0x10ec2258d2897f7 0x1c6466282908897 0x30f437086dd0d0e))) (q (q (w 0x33161768d788dbb 0x3f2694c2371af5 0x35ee0708d7980c2 0x2efa6d4c52f09a5) (w 0xd4a5dfc465064e 0xc245d44dab9756 0x1a6c3028d469753 0x36be3368d729b5b)) (q (w 0x1b3a6d8cbcb1529 0x144a6d9c0eb01e2 0x15cc5de4beb97d6 0x2ef6366832110f2) (w 0x135e035824709ad 0xbf26dac3cd093d 0x43408e41138226 0x36a618d8da89b6f)))) (q (q (q (w 0x36e623185af0d99 0x582358c6b10aad 0x58613a82770596 0x36ee128824b03d5) (w 0xc0a6dec54d0bcd 0xb946964dbf847e 0x34b6161812485cb 0x2ef2549c2471525)) (q (w 0x26442e34bbd8a62 0x5146c987d49b83 0x22760a8889c9b87 0x2242325c64b036d) (w 0x24ac45883fb01b2 0xf045444891911a 0x371e39b8c969b8b 0x1bc26e4c46b1a5d))) (q (q (w 0x7aa3e6c2790f9a 0x276413c4dcb811e 0x373e28f85709b9b 0x7aa524c24f1491) (w 0x23a44974dd194ee 0x36a60bd8da89ba7 0x175c2e982e71141 0x375e6ae812e9bab)) (q (w 0x2f326ecc4d50975 0x1d8c58a4a5d94ba 0x17d46a44763967e 0x240a6eec17d1bb7) (w 0x35746e84ddf841e 0x170a6e8c5c90a4a 0x1ef222ac52308aa 0x17c07f47bd86de))))))) (q (q (q (q (q (q (w 0x378e03789f69bc3 0x37962e1837f0eb1 0x27ba6f3c7bd183d 0x15724f7c5251abe) (w 0x10740834d5f8ba2 0x19bc29b8a5a883b 0x8dc6a44a5b8766 0x2bac4db882a9bd3)) (q (w 0x11346e04deb803e 0x37be03e838a9bdb 0x269a6f8c14b04e5 0x52c32d49a79ba6) (w 0x33a62038ce89ba7 0x2e8a46ec5df11b9 0x7d45874ba3826a 0x33062788cc0961f))) (q (q (w 0x8b226fc4f109bd 0x6245eb422d8a8a 0x2f261d98bc897af 0x272a46ac15311a9) (w 0xb7448249cb967e 0x12d401d83189be7 0x10341f383830b4e 0x12d62ee84450b86)) (q (w 0x8b2570c13315c1 0x26446e842298452 0x37460378c20845b 0x4023dec7bd0ab9) (w 0x16044004df580d6 0x24ac32688d49bef 0x36362358d8c91ab 0x15626fcc0570601)))) (q (q (q (w 0x2a3c4e34dfb83f6 0x181c3124a8f9aba 0x269e4d382fc8c0f 0x38c5e0857b0dbd) (w 0x1a603489e69783 0x126a4f3c3c90935 0x227a6fec1351b1a 0x212407f4dff90da)) (q (w 0x2126447888d0c52 0x2cb2700c6910d2a 0x1cb6175853d0e5a 0x380e11f82370cb9) (w 0x28d2621cc431bb1 0x15346e18519089a 0xb1431d4dc38bbe 0x3645fe4e0583a6))) (q (q (w 0x38261628b0e9c0f 0x2c3a705ccbd1395 0x9dc378893704c2 0x244c11386b30e02) (w 0x189c315862f0466 0x54c037810116be 0x244c11387cc8de3 0x160440e47cd82a6)) (q (w 0x228c07d4e0d8b12 0x37433c82769147 0x2d444e5467984c6 0x1c0468d82770aee) (w 0x189431789131162 0x24e2707c1530c4e 0xb141658b8500ae 0x2e144704e1182a6))))) (q (q (q (q (w 0x269c13c82e71226 0x2f6c03285f51c22 0x117c4338e0f0202 0x17d2470c1530cf2) (w 0x2d7c708805f00ca 0x238412189230ec6 0x1d8e22f81530cf2 0x228e1ee80dd1145)) (q (w 0x1c12399c73301f5 0x2386681827902ba 0x31b24d3c0e107f5 0x1bc442b4b5f9226) (w 0x383e02b82fc98db 0x23ea0c8c0450321 0x22c455382770a9e 0x191c328891316be))) (q (q (w 0x6da47dc1530c92 0x18fc47d89970322 0xb2c49c82ed0c26 0x90c0a98923058a) (w 0x310c480419188be 0x125a47dc4d50a32 0x113c69c49238792 0x1604404444f887a)) (q (w 0x265e4eb84809273 0x24324ebc0cd1221 0x2436080862f0e02 0x2cc2553c88301f5) (w 0xf6c4b04b5f80de 0x19c1d8833d1776 0x384663f84811887 0x1f82709c13d0901)))) (q (q (q (w 0x37a41804e1596be 0x385e02b8de985fa 0x385270ccb5f0fbd 0x338a70ace0d0b12) (w 0x34c0924e1b82a2 0x22c0974e1d80f2 0xe8c0554e1f88e2 0x267a710c08b025e)) (q (w 0x81c0bc499f8dfa 0x7aa0bcc1c9193e 0x109c2e342238446 0x8dc4704c9f88fe) (w 0x38961dc85569c47 0x34c19bc3370b91 0x15a713c445026a 0x117c5d94e29847e))) (q (q (w 0x12b41ba8c7a9c57 0x9b44978d670962 0x24b2716c5770af6 0x14e46948c9518ea) (w 0x2abc5d589c10cae 0x37468182c51c5a 0x388c17d492d81c2 0x1a6c496c0e1125a)) (q (w 0x1d14113874f0c0a 0x1d2c39b87431162 0x38a41814e238b26 0x14047124e2985fa) (w 0x2422712cc7506a6 0x5745578909861e 0x1c1429c8e24955f 0x9e413181590bf2)))))) (q (q (q (q (q (w 0x30fc35e4e2d84ea 0x30fe1fd87e307b6 0x388a717c37b0631 0x2d2406e80e1186a) (w 0x2abc26e881b102e 0x18146818745044e 0x164c3a784d91026 0x11ac46e8d2e9c63)) (q (w 0x206c6988d8f04ae 0x17d409b80571c46 0x205c6fa8aaf0ef2 0x18bc3cb8745044e) (w 0x340c07080dd088a 0x23762c9874f0c0a 0x204a698c0230961 0x7446a448dd91ba))) (q (q (w 0x17d470bce171c52 0x205c08080671c47 0x18bc07080dd0d36 0x206c5a485930e9e) (w 0x38c45a488dd1b86 0x117c70848dd8fee 0x1bf43a1888d102e 0x1d3c31781010e9a)) (q (w 0x162446e88110b26 0x347a46ece151c1a 0x98413a4e0d80e2 0x298e0718a629c23) (w 0xa540728d991841 0x1a1c31788b10646 0x163c3a7874311c6 0x238a6ccc0e317b2)))) (q (q (q (w 0x31e42c9852f199a 0x223c41d80e31162 0x189407d483b81c6 0x366440384dd1076) (w 0x38c2618a6305d6 0x20ec54b4ccd834e 0x333666688dc9b33 0x2c8470acda904f9)) (q (w 0x3343744e298f8a 0x298c6e887de9c63 0x33342c9874f0c5e 0x33433e4ccd91ba) (w 0x237407180fa8cfb 0x18944478bfc9c67 0x237646e80e31c66 0xb2c13c81ef0605))) (q (q (w 0x22344588e289c67 0x2a92714c45f01c6 0x237449c4aa58d0e 0x1dec3d448dd999a) (w 0x65c6e04939826a 0x32cc2694ccd828e 0x35dc2b185610396 0x1e5a2b0c4dd0936)) (q (w 0x367c19a45638b12 0x126c6b78d770ac2 0x162440e433589ba 0x32ce2c488128ac3) (w 0x73a6b7c5891035 0x134c3d682ab00aa 0x157c29782310b12 0x1d2c39b8d6f0aae))))) (q (q (q (q (w 0xb5c01e85610b26 0xebc2e385c309fa 0x136422289ef0936 0x1bfc45f87a6807b) (w 0xb0c2b081350272 0x1114659803d0b8e 0x73e2078910807b 0xe0c1f647ad87e2)) (q (w 0x30c22285c30eb2 0x372245fc4a50eb3 0x11542c4879708e2 0x237445f8759007a) (w 0x11ac2c48d2e807b 0xb7c09a8d8f066a 0x11142e1851f0b8e 0x33346e183f10ac6))) (q (q (w 0x30c3d68445007a 0x16243f0403d91ba 0x158e09b8be4866b 0x32cc19a81530ea1) (w 0x171c2e182c309fa 0x9040db4751888a 0x89c3a848bf80de 0x164c3a787450c0a)) (q (w 0x1d462b0844511f6 0x1ad406188230d55 0xcd424d83af0e9a 0x1bfa488c445026a) (w 0x24443c987a70486 0x244622285c70586 0xd9c00a80190609 0xfb44f7c3170626)))) (q (q (q (w 0x1114238846b1967 0x6dc13886fe999b 0x1e4c3d3824300de 0x19440618911199a) (w 0x1d642b085930e9e 0x24460cf829e8eb3 0x1d6255bcab707d9 0x388a3a8c8dd0ea2)) (q (w 0x17e06280c700be 0xf43a880c3039d 0x5e201ec8dd07e2 0x267c3a64179849a) (w 0x384711475188be 0x17d23acc0c5018e 0x267e70b80ff00c2 0x214c5bc833f0aad))) (q (q (w 0x17d470b84f109e6 0x18bc34d80ff00c2 0x1cdc3a282270e9e 0x31c3ac85930e96) (w 0x164c3a7869b018a 0x1f8c1cb8b7296f3 0x267a5b9c3ff04fa 0x18bc4cfc0c5018e)) (q (w 0x1a6c40b881b0eb2 0x23742c485930e9e 0x184191888a999b 0x333666685609a5f) (w 0x1eb26cfc15319c5 0x23740618ccd0bbe 0x11e40e7403d807a 0x23ac1768c8a839f)))))))) (q (q (q (q (q (q (q (w 0xec45dd83db18ea 0x333620783e88f5b 0x34523d6c45f0f59 0x1a7c1884d158bda) (w 0xf42c487f69b93 0x37860708de0807b 0x2222697c0e11a5d 0x2dcc13e83fb043e)) (q (w 0x1f2402e80fe96e7 0x18b422b89851b12 0x1e2c42681351ab2 0x1ea417588731b46) (w 0x114c0718bfd0d0a 0x17ec175893d0fb2 0x2ff4343876f0d0a 0x17ec3b78c5b01c6))) (q (q (w 0x298c5fe86850d0e 0x6046ee4e3581c6 0x1a44138805f035e 0x1a0c4478a530c9a) (w 0x21cc3f98bfd0486 0x30c71a8a6310d6 0x17e06280c701c6 0x370451a819702f1)) (q (w 0x5e626e85df1b86 0x9ca0cbc0e318b5 0x23ec42c8153073a 0x21342ef81790fe6) (w 0x244c2fd876f032e 0x2ff433f86850d0e 0x17c53187d908a6 0x12ba02fc0e304be)))) (q (q (q (w 0x1ffc26f8029004e 0x13642bd8265190a 0xa540728d6708c6 0x20ec33783230522) (w 0x1a1c11388b106e2 0x1d3c3a2874311c6 0xbac5ec84c30b1e 0x1a0bcc1a701c6)) (q (w 0xa540728aeb0302 0x90c3a786870ca2 0x201c0bc87df0b26 0x36620bcc2eb01c6) (w 0x184a0d7c2eb09ba 0x14b40378727197a 0x1354132817d0ffe 0xa4414a8c7908ca))) (q (q (w 0x194445883711076 0x164c3a787430d0e 0x5e42a681af0fbe 0x17c404880305d6) (w 0xa2446e84c30556 0x2f201ec03d01c6 0xf202fc1530296 0x254c0db403d8b02)) (q (w 0x5e60dd81b6817b 0x18ac316864d0d32 0x6be121806f01fe 0x1bf449b87ad0901) (w 0x6ee22f8b3f0d6a 0x338c138814b1c1d 0x2cfc0dd86990c9e 0x17b431f85f508be))))) (q (q (q (q (w 0x3672257c0c7018a 0xb0c6a48e1d0cfa 0x24f2326c133108e 0xbac5fe8be112da) (w 0x2dca341c0e308be 0x3fa46ec88d1162 0x237646e88fb8c4a 0xc0c17e82e71709)) (q (w 0x17e12f805e92db 0x5e251ac0e30f2d 0x12020bcc69b0ca2 0x1adc38089d107ee) (w 0xefc12181af02f2 0x2e7c4d441af80de 0xcc05249d18b1e 0xfea529c319006e))) (q (q (w 0x330a5b9c46307b6 0xee42af855d0a12 0x356211dc6bd0476 0xa46f54b9f8266) (w 0xbc40be898e97b3 0xefc12188ce98b7 0xf6c3f1823a919f 0x2140524cc387f6)) (q (w 0x2b760738adc99c7 0x1ce46acc0c31045 0x1ec413c4d9d8f9a 0x19745c147398e72) (w 0x234646886da8f63 0x2f725c1c43d07cd 0x29ea4ecc0fb13b2 0x9d253dc25f0306)))) (q (q (q (w 0x1894489888d115a 0xfe26e1c0fb0c4e 0x38c53d4ddd8af2 0x2fe2bc80be9bd7) (w 0x38840938423025d 0x223462844238112 0x16543a787430d0e 0xec56883e698a3)) (q (w 0x15f44b04ad18b86 0x1c1c302888d0db6 0x1c4c50d4e218e22 0x37340804e359542) (w 0x2b462d18ad09b9b 0x2d6a3abc757068d 0x1b7e36f82930af2 0x1b7a5adc3e10981))) (q (q (w 0x1d1236fcbc10afa 0x1c125e0c39d1b3a 0x11146ce4e379af6 0x26f271cc445073a) (w 0x20043e88c0d138a 0x13ae3ff87df09d6 0x2a824e2ce390e89 0xc3c2584e3b8306)) (q (w 0x2abc71b4e3d82aa 0x261271bc27902b2 0xc1c1d64e3f88d6 0x39061328c86860f) (w 0x60c36fc0e30dbd 0x60c19086de9c87 0x28165028dd08dbf 0x391625a844515a1)))))) (q (q (q (q (q (w 0x2e9a6f2c4451bc9 0x2a8c5c14e47888a 0xc2c6838b029547 0x54c4c986db1656) (w 0x60c33d4e498942 0xa34444467b8ca2 0x289412e8a7310f2 0x1d0c458888d07e2)) (q (w 0x2c5433d4e4b8b26 0x392c3f34e4d82a6 0x1d14113874f1c9a 0x392e2c987431256) (w 0x15f41ed853b1c91 0x1ec2724c879181a 0x17644b083970436 0xbac4cd8b431112))) (q (q (w 0x392c6b0845f167e 0x1d3c302868704be 0x164c3a188b1111a 0x392e6b08c92872f) (w 0x14f4726cb4b0afa 0x2a846068a7310f2 0x24ac446874f0c0a 0x1d0c4588b43167e)) (q (w 0x117c7248e4f8b26 0x1d3c302854d0b66 0x24ac4468745044e 0x1faa724c5930e86) (w 0x12ba728c26b007a 0x30c05f8ce700de 0x19442a684530f9a 0x22c43a282270e9e)))) (q (q (q (w 0x164c3a1888d02a6 0x15341cb8e491ca2 0x1f9c2298bc0817f 0xa7a05fc593017e) (w 0x36444482e3055e 0x29cc43c881302f6 0x9ac2c68deb04ba 0x22c43f4845f111a)) (q (w 0x21421cbc5930e86 0x2fc4218397007a 0x2a0c3fe40bf84d6 0x12be1198300872f) (w 0x16bc444c8791395 0x32f455d8bc187b6 0x93c04480ab00ba 0x1ddc0998dc1041e))) (q (q (w 0xebc1d883c1084e 0x1534240847f18fe 0x200c3d9888d0ca2 0x1d3437e845f0f2a) (w 0x164c3a787431162 0xe5c05f8a830fbe 0x2a0c3ff4e49817e 0x2caa05fc0bf1c92)) (q (w 0x1bfc4708b0f04de 0x39262c9874f0c0a 0x12ba728c0651979 0x114c5d344af85da) (w 0x7aa05fc0bf1ca7 0xc844e44e55849e 0x1d1411381dc9caf 0x1d2c39b87431256))))) (q (q (q (q (w 0x292c2ba889083bb 0x1b342ba8bbc9123 0x4f45e0866c8d9b 0xbf42408c7f00ae) (w 0x1a6c44688b10dfa 0x1d3c3a1874d0472 0x2ef622f85930dfe 0x2fc3f888670586)) (q (w 0x1b343f54bc19c56 0x2f0422f8c9e9c57 0x2f062cb874d0dfa 0x211453084fd0b85) (w 0x16443a58737007a 0x2fc42582431506 0x2fe2298bc10fce 0xf6c2d782cb1111))) (q (q (w 0x2f0619c84b29113 0x222416981f703f6 0x2d0c3a282270fda 0x1d3437e8481027a) (w 0x258445888eb05da 0x164c3a1888d07b6 0x31c6454c9f8fd2 0x322e06e87ed11c2)) (q (w 0x35414281491781 0x2c3c64587df05ba 0x181434d8c9f0606 0x15343a282270e9e) (w 0x23ac1768c751686 0xf6c1fd8961009a 0x22c4240813d11b6 0x1bf450b87ed18fe)))) (q (q (q (w 0xfc451285b30e9a 0x1fa42c98743111a 0x11e405f858d0bce 0xcde2298336827b) (w 0x2862587c0651755 0xc9c45a4bc180ca 0x2c1c2594c8b8a66 0x2eec18781551622)) (q (w 0x22c44468e12960f 0x1d3437e8743193f 0x21e419e8e0a9c27 0x396655488669c17) (w 0x2c1a5f9c24f17e5 0x1d3c328813d0b66 0x22342a68745044e 0x164c3a188b1167e))) (q (q (w 0x1d3c3288e0a960f 0x22341ed83f91162 0x4f42a686210e86 0x1d3437e847f082e) (w 0x164a310cb070b26 0x18863108b079c26 0x114c06a82dd1375 0x1bf463f86209c17)) (q (w 0x179c22f85930e9a 0x188623c80bf0b1a 0x272a583c45f160d 0x1eb443c8aeb0472) (w 0x1d3c3288b0716be 0x1d3437e84811162 0x223422f83fb01ba 0x2ef23d6c5970e86))))))) (q (q (q (q (q (q (w 0x222622f8b071112 0x4cc0a488bf0f01 0x35416e8e0b050a 0x11fc56288890ffe) (w 0x194444688b10dfa 0x165c3a787430e9a 0x2c1c3cf845f0b66 0x188409e88530a9a)) (q (w 0x188645d8c7e827b 0x4f2444c0790631 0x16342f3845f0c42 0x14b209ec479017e) (w 0x12fa310c5d3043e 0x6dc18484fd0292 0x9140368a890abe 0x1a7e2f4869e9177))) (q (q (w 0x2a261908bc30689 0xc842bc8d3d07fd 0x67c2694bbd90f2 0x21e436387eb09aa) (w 0x11e41f8840f1032 0x14bc06c831b1452 0xf6c63a83fb07f2 0x65c46d87930fc2)) (q (w 0x16cc3f687f1160e 0x2234458813d0b1a 0x384c562413d884e 0x1d3437e8c7f0b66) (w 0x165c3a188b1167e 0x1bf463f87ac833f 0x1d0c4588b3f0e9a 0x67c1ed84170b2e)))) (q (q (q (w 0x165c3a686fd08fe 0x11fc3a18c7f027a 0x165c3a686fd0902 0x11e405f858d1b7a) (w 0x14c463a40bf88be 0x190452c86bc827b 0x21e45de857507b6 0x22c459f892b111a)) (q (w 0x13cc606885c833f 0x13c42798cea882f 0xd0401183108f5b 0x1dc0924b07868e) (w 0x155c1bb8ac49787 0x31c06285f899d7 0x1bf467584829b7b 0x33ae3a587370e9a))) (q (q (w 0x384e44688b1032d 0x132a72dc5970e86 0x2e7a72ec57907e6 0x69c0cf43e587ca) (w 0x16543a18e5b017e 0x16543a686fd18fe 0x2a5c4588890817f 0x28640ae8d30833f)) (q (w 0x286406281ba9123 0x1d3c3178c430202 0x12043a1888d1162 0x165c3a686fd18fe) (w 0x2fc42e88010ea2 0x2fe22f803d0b2e 0x16341f880d5039d 0x34ac6a540bf817e))))) (q (q (q (q (w 0x66430b891a8377 0x1ff20e7c8210542 0x1f9c40888430cf6 0x1ffa30bc847108a) (w 0x1f7c3fb88011c76 0x1a1c60a87e08cf7 0x37ac40947518e9e 0x19ec3a889c510a2)) (q (w 0x1d0c49586170bbe 0x185e05f85910e9e 0x21143f3825b1021 0x177c541467b817e) (w 0x185e30b867b0ea3 0x2e9248dc2c31289 0x185c28c867b088a 0xc441208d188c2f))) (q (q (w 0x1af4365869d078a 0xd141a3836b0cd2 0x19ee2328463078b 0x103c03784531511) (w 0x1d3435a858d07e2 0x1b2e05f87e70b22 0x21124e2c1331c15 0x2ada365c0bf0d96)) (q (w 0x261449c8c671aee 0x1e4c06184570ba2 0x16341618e371c9e 0x181431785df088a) (w 0x1fb43a282270e9e 0x3034550821b0fbe 0x165c3a1892b0fd2 0x111414487eb0b8e)))) (q (q (q (w 0x185e36586170bbe 0x15e41ed8b930789 0x26f41e2c67b10f2 0x38e4429832100de) (w 0x1d142ef854d017e 0x24ac446874f0ca2 0x165c3a686b50e86 0xbec17388308cf7)) (q (w 0x32f44e48231061e 0x13ac0378b7d153e 0x19ec40187d10ffe 0x194434d85df0b1a) (w 0x1d0c495888d0e9e 0x165c30b874d0d6a 0x2142275c2c30d96 0x19ee2ef88011c72))) (q (q (w 0x185c33d84eb0b8d 0x165c3a285df088a 0x4d46c744eb8d96 0x11146c884ea8c2f) (w 0x17e465f44eb8d96 0x32f41878b931062 0x12846358aa1082e 0x2a0c275441786d6)) (q (w 0x1fa2275c6cb0bbe 0x163c3a1892b04b2 0x115c366467b8fe2 0x4dc24d49398932) (w 0x19ee275867a9393 0x1d3c328841710ad 0x16443a188b11256 0x1a9412c8310882f)))))) (q (q (q (q (q (w 0x6dc0c2802b0bf2 0xdac20b8243036a 0x1bc5be8e57137a 0x22343a786510642) (w 0x1d3435a87431256 0x105e275867b0b22 0xf1619083c5100d 0x19a233dcbab0d49)) (q (w 0x18fc530855d06de 0xbac649818d047e 0x12c44f82e705da 0x29042688c750ae6) (w 0x1fc4337853117fe 0x22c449583210fda 0x6140158b189513 0x26f451f81b70772))) (q (q (w 0xc845be806f1cae 0xc245b583c49633 0x2fc0378e57137a 0x194419084a5088a) (w 0x1ad4495888d0e9e 0x1cdc5448e590e9a 0xf162cb87430e96 0x2a241e282431631)) (q (w 0x194444686b50e6e 0x1d3c3a1874d0e96 0x13ac20b84a50b2e 0x35466d43c58d96) (w 0x6dc3d081531002 0x2184121885100de 0x165c3a786510fd6 0x105e27586cb078a)))) (q (q (q (w 0x1b2e65b8ba90d55 0xa7c63d80d91985 0x296c17182e705da 0x305440a83010486) (w 0xabc40081510296 0x2a263f5824310ba 0x27bc69a85230981 0x2a2258cc47108d6)) (q (w 0x52436583b91672 0x1bc51f81b702f6 0x223435a8737082e 0x1d2c34d86870ca2) (w 0x165c3a787430e9a 0xf143f588610486 0xf16275858d09da 0x105e60685d114e5))) (q (q (w 0x15fc31f82630bd9 0x13ae50f85cf031a 0x12841908d3d082d 0x1b2e0f78a608b9f) (w 0x324c26f823f14c1 0x322c54a8c750652 0x24ac458873714be 0xb9c29887430e96)) (q (w 0x33ec4714a8985da 0x1a1c07182eb1753 0x310e3a188b10e9e 0x174c19485771c95) (w 0xbb41738a95116a 0xffc72683f8997f 0x22343a786050992 0x340a661c7431256))))) (q (q (q (q (w 0xca42758c93018e 0x174454a88b51cba 0x336e17682e70942 0x20846958df30dc5) (w 0x19343bf4cfb8542 0x30c6fa8e37155e 0x2df4606853d07d2 0x18bc2c683f1081e)) (q (w 0x1d14113874f0c0a 0x211c3a1892b111a 0x321a326c5970f3a 0x14f46b08b4b01ba) (w 0x17645a1892f127a 0x24ac446874f0c0a 0x24bc4ff87431162 0x1d0c458874f0c0a))) (q (q (w 0x193605f864c927b 0x27fe3e18ca719f5 0x27fc3fe84530c99 0x210c3ce8c431022) (w 0x30d2326c597017e 0xfec45683dd1ac2 0x2cac1ba8e4887f7 0x15c6a481590962)) (q (w 0x3741fa85f50e7a 0x330c267832907f6 0x181459f8cbf0b9a 0x22343a282270e9e) (w 0x310c3a188b11256 0xbb417384a10b2e 0xfee2e88c0c87eb 0xfec1fac89107e9)))) (q (q (q (w 0x1d14113874f0c5e 0x12842cb87431256 0x2cfc49e43fb8a9a 0x3fa258c7431162) (w 0x17360358df51912 0x177c222839d0ef5 0xa6a1fdc5b307f6 0x2df420b85cf1696)) (q (w 0x105e0338ab08537 0x24ac0d383210536 0x1d0c446874d0d6a 0xa41a2429b8b2e) (w 0x1ac6fa85cd0b9f 0x14f422b85630eee 0x1f446068d0d1542 0x2a0c250892b0f2a))) (q (q (w 0x11142ef874f0c5e 0xa6c3a1874d0d6a 0x165c62181a707f6 0x9d214dc3c50c9a) (w 0x184c2f682cb018e 0x2ef4070857d0c7e 0x1d3c3028a7310f2 0x1d0c4468b7d1256)) (q (w 0xb2c5ca43fb8b2e 0x13443c080e11926 0x115c2e885631482 0x1d3c34d832107f6) (w 0x165c3a18c431256 0xbb4173879f10a6 0x26146c78b3c8ac7 0x343422b813518ce))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c48587ff0ac6 0x193422285df0536 0xf140d385970e86 0x38419483fe8537) (w 0x17361ee8c288ac7 0xd961908b7d06c9 0x18bc4338cdb07e9 0x1d14113874f0c0a)) (q (w 0x165c62187431256 0xfcc27543f58942 0x2c5459f832902ba 0x14c45448a5f152a) (w 0x24ac3a2822707ea 0x165c62187431162 0x37405d43f58942 0x11407f40bb87ba))) (q (q (w 0x13ae0708329153e 0x1d0c495853d1819 0x41c05d464d8b2e 0x18cc2fa827104da) (w 0x1dec1628d490f76 0x18bc34d88910602 0x165c3a282270e9e 0x193427588670942)) (q (w 0x118c232874f0c5e 0x16cc0d383f50962 0x9642cb87431256 0x2ee2cb87431256) (w 0x9b640d8aab100d 0x24ac62180bb04b2 0x2a3205dc5970e86 0x24ac37f823f1926)))) (q (q (q (w 0x165c62188530e86 0xbb417388570a62 0x1c121fac1a70586 0x8fc13c81010042) (w 0x30c27e8a6105f2 0xfd4176833710fa 0x1cdc3a786050c5e 0x165c42b88530e96)) (q (w 0x2ec421879f026a 0xfd605f83c50536 0xca607083291481 0x22c449583f519ed) (w 0x2ec42b85310652 0xa6c2cb8743078a 0x329c0dd829e87eb 0x1ffc2f78821039e))) (q (q (w 0x1f1c3cf881307ea 0xa6c2cb8c430176 0x364205dc3c5034e 0x33d42ea41bb888a) (w 0x73e298892b1162 0x8fc334850914c1 0x12c0c68c930c7e 0xc843378a4109a2)) (q (w 0x22c42988c751256 0x163c3a382ed05ce 0x14c44958bff09ea 0xfd662185968537) (w 0x8bc11481bf1b25 0x93417a808f123a 0x12c60cc83f1045a 0x212c0e7c29b039d))))) (q (q (q (q (w 0x20643718d630962 0x16341f8840f13ae 0x204422987c3034e 0x2fc1fa879d017e) (w 0x204214dc5970e86 0xffa258c79d13fe 0x98470244eb8ba2 0x115c54787888c9b)) (q (w 0x324c2e982cb172a 0x134406c85730c9a 0x22c45208bff0652 0x22345be83211256) (w 0x76440d87d510ce 0xb2c6494747841e 0x2086302864d1b5a 0x18407e8d590689))) (q (q (w 0x15e429e84cf1042 0x30f452085d10afa 0x1ad4495862f14e6 0x1d3c3438c150e9a) (w 0x1d0c4468b7d0642 0xbb41fd48218b2e 0x1a1c60a87431a1a 0x8b21fdc5970e9e)) (q (w 0x206c3ea84a50e8e 0x31c0ab8d168e8f 0xc8426783651926 0xc34033834482af) (w 0xb2c6a488a10bea 0x17440ab857b1b5a 0xfec23187470a7a 0x4d441080e10c9a)))) (q (q (q (w 0x2df40e788670f4e 0x181434d84450642 0x12943a686b5111a 0x24ac3a78687182a) (w 0x29820abc5970e86 0xfee11f82cb1ae2 0xa6c0dd81a702ad 0x9b20abc3c50176)) (q (w 0x1d0c0ab8c43039e 0xa6c0dd81a70b2e 0x34d205dc3c50176 0x363c5d2851f1c7e) (w 0x21820abc135088a 0x1e8442e815716f2 0x9b605d80bf108a 0x2abc07e80611c59))) (q (q (w 0x1d14113860504da 0x2184337874b0e6e 0x22c43d0885d02ae 0x2fc422874f0c5e) (w 0x2ec428858f0e86 0x2b8422b8a8e8537 0x37d45578783187e 0x19f436b80f104da)) (q (w 0x1f2c14d82c31c4e 0x1d141138605088a 0x55c430866f026a 0x1a1c60a881510ba) (w 0x1d3c317888d0f42 0x1d0c1e280bf108a 0x9b605d88510b1e 0x24b46818aaf1869)))))) (q (q (q (q (q (w 0x9b407080dd0eb2 0x1d1411386050d36 0x55c430874b0e6e 0x1d0c45887a110ba) (w 0x2114428858f0e9e 0xcda0abc0bb017e 0xb7406a826d826a 0x1e840ab88010ea2)) (q (w 0x55e05f80bb108a 0x6ec430885d133d 0x8bc1e485488537 0xbd4044824b0f92) (w 0x174116864d8326 0xa6c6fa80fd0f06 0x4d40dd84450f96 0x7140df8b188537))) (q (q (w 0x7643268d6b151e 0x8b409a81bb0f96 0x3643ac8df50f06 0x11143e5885d0536) (w 0x305440a81bb10c2 0x55c05f8845078a 0x1d3c31786870d36 0x71605d87a10b2e)) (q (w 0x714400816d1671 0x2ee05d83c502ae 0x2ea0abc24519c9 0x22fc3bf41c5807a) (w 0x382c59c81330292 0x1d3c328803d0f3a 0x2fc05d87e70b22 0x179c26e883a845b)))) (q (q (q (w 0x2aac541881105d6 0x16342c88743038a 0x8b611680bf0176 0x1d0c122c2eb1075) (w 0x7143a8822c8537 0xa24156891e878b 0x1d1e1218ace8c9b 0x71454184931c15)) (q (w 0x3541168749045a 0x8fc2964493838a 0x191460786130e5e 0x301c0c782c30c7e) (w 0x13c13284f30436 0xa541488c7908ca 0x91417583710386 0x71405d84c301c6))) (q (q (w 0x1a1c34d8493034e 0x165c3a188b10e9e 0x30c413687968387 0x71411681c305ba) (w 0x71406a83c50926 0x172425b82848387 0x9b62c6864c845b 0x9b41e2c5891021)) (q (w 0x9b605f81c50176 0x165c3a182450961 0x2fc13684d9038a 0x8b205fc0bb0386) (w 0xb740e2422d85ba 0xa24156828104db 0x2ea249c1c50b1a 0x90c6b744b1866a))))) (q (q (q (q (w 0x1944258806f036e 0xa140a485970e9e 0x1114249826d1202 0x2ec0e180bf038a) (w 0x2a5a136c1c501aa 0x11141164493848a 0x9b40e28d45017e 0x71406a80bb0386)) (q (w 0x289436687f08177 0x2fe1f887e70fd6 0x70e19082c11c41 0x71640086df0fbd) (w 0x1f9a116c1b91035 0x71434188450dbe 0x22344958364838b 0x18403386f504db))) (q (q (w 0xb06190896b0902 0x19821b2c1af13d5 0x1f82258c2490c22 0x2ec3f9864d8b0a) (w 0x2f3427e870a8ea3 0x2ec42c81530386 0x1b843288cbc8387 0xf6c71089611922)) (q (w 0xedc39086bd1a92 0x25ac4e085f50762 0x314063818502fe 0x205c3788e3508be) (w 0x1c2e03783211026 0xbf41808e091799 0x54c68686910e0e 0x25ac1db8e3502fe)))) (q (q (q (w 0x171a3acc06f0642 0x2245c68127022e 0x114c0998dc105ea 0x70c2c2870a8f93) (w 0x19220e1c54d0b66 0x190c6a48d9f1b3a 0x3704070820f0bea 0x31406388dd08a6)) (q (w 0x2144378845f00de 0x1d440e1885d0f96 0x21ca0e1c5b30a9a 0x8b41b280bb0b0a) (w 0x6bc3b1470b8642 0x2fc385885110c2 0x1c4c0db41c38386 0x1614408470b84b2))) (q (q (w 0x70c3b1c84d0ea3 0x1bc20e1c1c50176 0x21643f9840f0286 0xfc42d9854d0bb6) (w 0x257465e41438176 0xb9c02b8d49170a 0x31406387590bea 0x6144338c6d08be)) (q (w 0x215c0378e3502fe 0xc840a180bf06ca 0x6420a1c1c30b66 0x1fac2ed8861035e) (w 0x50c431885d10a2 0x1d8c0e181c50176 0x1dda0a1c1c50176 0xebc1e080d90f92))))))) (q (q (q (q (q (q (w 0x176c22f896b1116 0x1bc3d980bb1012 0x201a0c8c7df0f2a 0x1f443fb81910372) (w 0x7140a188010ffa 0x9040368bee8287 0x21643c581531c72 0x2b4425a41918bbe)) (q (w 0x70e72287f2835f 0x39120e2c5df0176 0x14bc53646f18bbe 0x30346e087a90462) (w 0x192438a817b036e 0x54c71c8e350322 0x1bc43ec8859103a 0x177c0e2806f0dbe))) (q (q (w 0x6460a184450176 0x90c0db893b0c8d 0x2ec42c887302a6 0x70c0d7806f0642) (w 0x1c2a0e1c4450176 0x21cc121815300de 0x70c2ee88590fe6 0x6460a180bb0322)) (q (w 0x218c0d7c5dd035d 0x50c22280bb0322 0x6440d788088323 0x50e05d8143088a) (w 0x15f472e8b770521 0x6be54181428323 0x25ac1e089c50f15 0x1fcc22f806f0f52)))) (q (q (q (w 0xc840a185db109a 0x6ba0e1c0bb035e 0x247a0e2c1c30bce 0x390c11686498546) (w 0x1924408422d8642 0x71405f8e43045a 0x2fe0a183210386 0x233c06182a31315)) (q (w 0x90c3118de3102a 0x176c430845f077e 0x218c42287eb035e 0x2fe0a180bb017e) (w 0x38c2b28be1175d 0x15c4c4414388be 0xecc27e85030cda 0x307c2ac8c750772))) (q (q (w 0x1c6434d87310ed6 0x14c412c871d1256 0x1fcc43188730486 0x17742ef886b10b2) (w 0x2ec05f8445035e 0x1b43258480817f 0x2a0c01e80be835f 0x9041e081ae8387)) (q (w 0x15c13089a4835f 0xf20e2c239170a 0x192605f822d84d6 0x6b43c58ab5035d) (w 0x114c06a82dd1376 0x202422f80bb0fe6 0x6b605d884d0c92 0x2b520d7c2eb0fc1))))) (q (q (q (q (w 0xf42d2c91f0b4a 0x6b40e1c1c3017e 0x2ec6d08e0a835b 0x2fc01e81ad0386) (w 0x184c1628272817f 0x63c642863f02ba 0x39414880e71ac2 0x97c3438605131e)) (q (w 0x219c1df87ac81cf 0x13d42798ae4835b 0x192606189248387 0x192e40b858b1071) (w 0x13d627a84f30995 0x1bc6061845307d9 0x16ea385c24311fd 0x1e9238ac2651982))) (q (q (w 0x11c4491475982fa 0x2e4c1c88ddc8ec7 0x1eb612a81ea8f4b 0x31c3ac88d90525) (w 0x36c23acc25f018a 0xf623e4c2f10312 0x4e41ac835f0a82 0x10e621c8499092a)) (q (w 0x2ec20389850f35 0x97c65645418872 0x2cc43b2804300ce 0x8ac17b48219692) (w 0x20ee05d87be8457 0x1bc50d8211036d 0xc14521489182a6 0x313c00a801906ce)))) (q (q (q (w 0x11b45f648bf879e 0x118429b85d891bb 0x3dc077830491ff 0x3fc00f80fa81df) (w 0x3de0ad84ac803f 0x56e11c82cf0349 0x69616782c718f5 0x18a455c801f0bf1)) (q (w 0x24063488695111e 0x24765918b250cad 0xdd45c880671055 0xefc2ab8c6f0a12) (w 0x6843b4437588b6 0x2d342988a310ece 0xf9a0d0c4ff0942 0x37c2284c9ef0886))) (q (q (w 0x3314395492385a2 0x1a6c30288b11a36 0xd4a496c74f0e86 0x285c63f893b8852) (w 0x19742d48b5108be 0x11402384ce927b 0x2f1a4aecb4b01fe 0x2f5458d498981aa)) (q (w 0x321a4c5c8ed0b26 0x7c07f8265008a 0x18bc4c58291052a 0x164c3a786871572) (w 0x262e45b8b08808b 0x168617585a90b41 0x15c24cfc42716d5 0x2f4c4e949a58bca)))))) (q (q (q (q (q (w 0x22ea45cc8b90eb6 0x11ac2a048bb8786 0xeee1dd89be8a83 0x26ee38d86b5082d) (w 0x26fe1aa837b191d 0x1fea3e0c2cd0f81 0x7d40d849c58176 0x1d3c328814f179a)) (q (w 0x1b5a0a7c745044e 0xefc36c49d38a62 0x14646ec49ff8642 0x28c622383e6944b) (w 0x2c1a440c3731101 0x32822aac4ff0aaa 0x1bb42334a7386ee 0x2a261758c788ddb))) (q (q (w 0x252a54bc1450975 0x2a7e2c787451126 0x2a865c9831f0681 0x2aae0a28519097d) (w 0x240a558c3951205 0xa645204ab5876e 0x2b9645885311976 0x12ec29481451135)) (q (w 0xddc3e780a09137 0x174464b8557047e 0x1cdc4e88bb3077e 0x3441785970e96) (w 0x240a050c013002e 0x354421585b715ce 0x1cdc209877b0f9e 0xc0411b823f0e96)))) (q (q (q (w 0x16de2cb874f0d36 0x1184675858713a5 0x16dc3ee80bb0da6 0x165c5d989d10826) (w 0x1f3c009800d002e 0x160c36945b7877e 0x3400b845f13a7 0x2b9e2db87d90026)) (q (w 0x22c42c0890f0dad 0x5c57384810dea 0x1f641df8013001a 0x51462545b78b6e) (w 0x2842c087ca95cf 0x344e981b90b6e 0x16dc0508013002e 0x16de0dc86d68143))) (q (q (w 0x226a4e9c58f105d 0x1eca0edc14503b6 0xbbc5bd489b92e2 0x2afe2148abe92e3) (w 0x2bf62cb8afd0e89 0x19da58cc1430da9 0x321a33bc67111aa 0x60416480c7018a)) (q (w 0x286c4be8c9d1246 0x1f3c32886051122 0x60612f806f02a6 0x1b5246acae70f65) (w 0xa9c15186c7020a 0x5c2c086d711aa 0x9ac3ee8013001a 0x2c6e2c286d4820b))))) (q (q (q (q (w 0x5c2c086d7052e 0x4143748013001a 0x4c00680170fba 0xb0c166889a820b) (w 0x1d4c58d489b828a 0x1f1c0ed84e50d8e 0x1b5c2a687dd020a 0x4c00680170b02)) (q (w 0x46c49c87be820b 0x1b5c5f88a750b06 0x4c00680170b02 0x414222840d0bba) (w 0xaa2082c0a10f86 0x2d7c41741db8b0a 0x24e612383028ea7 0x1f0c4c4c4471311))) (q (q (w 0x395c6be4b398142 0x5c00686c7055a 0x26e46074b4b8026 0x1b544dcc5a905d6) (w 0xfb41848b4b0542 0x22c435a82850586 0x111c573869b1126 0x1d143a1874d01aa)) (q (w 0x2ec3ee858f0e9e 0x1f0c0a28b390f7e 0x34082882f0142 0x1b52573c013002e) (w 0x3400b8013182a 0xf6c23189a69673 0x31c062842f0bea 0x73c6be49a78d7e)))) (q (q (q (w 0x12fc1848d69125a 0x1a1c59c8289028a 0x15f427e8a2b0f8e 0x16ec28289a704ea) (w 0x1a6c4588d730b52 0x1d1444989490f9e 0xb340508743111a 0x1f742c9874f0c0a)) (q (w 0x20bc57386e90176 0x4c00b800d020a 0x1f1e2c586d4839f 0x1d3c34d82cd1372) (w 0x1d0c45887451126 0x1ba40e786d30b22 0x34082882f15ce 0x25ba3e7c013002e))) (q (q (w 0x4d470f8367079e 0x36400d844d155a 0xbdc1758bfd101a 0x1f0c0f381e10daa) (w 0x16443a786870142 0x2b9c37481cf0da6 0x41441787cf0fba 0x162c0098017001a)) (q (w 0x5c00681cf0da6 0x5c00687990026 0x3d454740a18026 0x97c1668bf4820b) (w 0xa440308e40839f 0x1a0407f801f1572 0x160c4e941e78c52 0x240c585837485ef)))))))) (q (q (q (q (q (q (q (w 0x132c360839508ce 0x15dc2b9841b0cb6 0x243c65d889f16f6 0x8dc2c386d70a62) (w 0x1cdc1808ab9047e 0x24ac45886b50dfa 0x1d2c34d8687044e 0x1d3c3a287430e9a)) (q (w 0xfc436282eb05ee 0x22dc48742f78f8e 0x1a0620483ea86eb 0xf9a379c6f31679) (w 0x16042db4799880e 0xd5c1ae82f71052 0x1b5a2dbc0a106c6 0x80c52847c38b02))) (q (q (w 0x3262101c209097e 0x103451847cf948a 0x14c42e28c99116f 0xd7417b8829060a) (w 0x1b3c050836306ae 0x16dc3e747c38f86 0xd7418283630f86 0xf9a2dbc0a106ae)) (q (w 0xc1464c840f10be 0x20a42c7874d0dfa 0xd8c1ab835d05ee 0x1f0e2db882f0142) (w 0x1f3e3b2857714dd 0x52451586f31739 0xb343b282790aee 0x217e2988bfe8de7)))) (q (q (q (w 0x30c06a86f30dd1 0x1814182844707da 0x163c3a288930e9e 0xbdc41480bb0d9e) (w 0x2841b1835706ba 0xbde3e185b7105e 0x4021fec57507f9 0x234a2bac0ff15b2)) (q (w 0x17b22dbc4fb0a6e 0x287c55946f3818a 0x287436d47c38942 0x3532496c9131126) (w 0x9b24e9c9131126 0x120a136c06700c2 0x28c61db8a1d8856 0x28a502c25f1409))) (q (q (w 0x1b62051c0ad074a 0x3fa1d2c45d0762 0x181e030818b0c0e 0x1b66030804b01fd) (w 0x254e03789531435 0x2916228843f001d 0x1bfa528c4431b69 0x2b9e0fd8ab383ea)) (q (w 0x2ce603080df1665 0x4923e0c25f0f81 0xc4215fc11d057e 0x13842d34b3d86d6) (w 0x10fc1f44b778bc2 0x7c40f7827896f3 0x2ef62c98808975f 0x196a5e3c6f9124e))))) (q (q (q (q (w 0x2d625e9c4af170e 0xdf469b4b5988be 0x28521bec4210746 0x2fda210c4811106) (w 0xf1c22548838626 0xf2469b4bd5879a 0x2f2c51c4bed879e 0x2fbe37e870e9797)) (q (w 0x1a1c0c18adb1795 0x200251cca390e3a 0x1fdc405803d0286 0x176c729403d8b0a) (w 0x2e065c0854a95b7 0x1fda5e5c3d11b9d 0x1c5c4c64bf785d6 0x160c3fd498d8d0e))) (q (q (w 0x34da01ec03d180f 0x3912614c3c7079a 0x1ff440585dd094a 0x91c5e24c31807a) (w 0x12545f68777186b 0x201c36684570872 0x1fec20684451c8e 0xf43fe880b0bba)) (q (w 0xf62c18c310ffe 0x37da21cc139093d 0x112c24c403d807a 0x2b92225ca6518ce) (w 0x16e2572c4d102f6 0xd12618ccc1085e 0x7bc5e64c3f864a 0x1da25e6c50314c2)))) (q (q (q (w 0x26362ea876f131a 0x34da621c3bf0aad 0x117c2744c4b821a 0x27bc28d8d2689d3) (w 0x2a9e5538482989f 0xa4c52b8267000d 0x3bc07e87f70306 0xc9420287b301b2)) (q (w 0x194435a83450636 0x1d3c3a686870c5e 0x3be03783090b2e 0x99e03380611381) (w 0x31b621383af1875 0x3226636844d0ff9 0x1bf4223868f0ff9 0x161c3fd858f0e9a))) (q (q (w 0x1a3e5ea8807084e 0x1a3e3478c6d0ff9 0x112a5eac0850251 0x122c246837d0912) (w 0x32ea1becc6d0ffa 0x1d0c458858b17ee 0x20041be88070b1e 0xdf6644880b0d1e)) (q (w 0x1bf43e984470ff9 0xdf43fd858f0e9a 0x37da1bec427075e 0x201c3bb8247178a) (w 0xdf44048c2917da 0xdf44048c070876 0x94080443b8ffa 0x1bd2012c0630136)))))) (q (q (q (q (q (w 0xebc21384831c26 0x202421d85830ff6 0x16143fb406386fa 0x18e1be880900c6) (w 0x7a204dc87b1205 0x7a6298892b1162 0x34da1becb2716dd 0x1ba221dc47308ea)) (q (w 0x229467940ed81da 0x122621d87948897 0x412245c6210bad 0xec423e41058266) (w 0x3594259448d88c2 0x163c3a2822715ce 0x127403184988967 0x106405a868a893b))) (q (q (w 0xeec4b88902816b 0x14c42508bcd0a6a 0x8c466387de8777 0x338c054805d00e2) (w 0xe141bd80850266 0x10ec5d083e70eee 0x1fdc079840508ae 0x194437e87950b16)) (q (w 0x14d62cb874f0e9a 0x14ec43c835b0d79 0x89c577435b88be 0x1a2e0698e308c43) (w 0x3b2244c4510911 0x12241f440ed81e6 0x1a3e229880a8913 0x16cc12b84e31349)))) (q (q (q (w 0x116c10985fe8fa7 0x2d3464b8cbb0a0a 0x7ec3e988070ff2 0x1a3c538899909fa) (w 0xa2c24687df0eee 0x161c18b880101de 0xc242c188091006 0x3be3fe8063084e)) (q (w 0x11fa2ffc1330f29 0x7ac3ef82b117a6 0x2b4112825504ae 0xcc01b85ff14a6) (w 0x200c14583190eee 0x7ec28583090f66 0x29c45178999100e 0x3bc34787ff0b52))) (q (q (w 0x1d3c34d842700c6 0x1d0c45887451126 0x1cdc3a686fd0d6a 0x12243fe85970e96) (w 0xfac1f485831012 0xde1c083e9088e 0x234c10f8d2119b9 0x338a077c5a90bae)) (q (w 0x1e5429a813300aa 0x202434585871002 0xa2c3bb80370b06 0xe142c7874d0d6a) (w 0x1ff41f3830906f6 0x89622885831012 0x1ddc5f68ba30f29 0x1d3c31780c31bea))))) (q (q (q (q (w 0xdc1ac82250b1e 0x261a112c5831012 0xe0669b82b1887e 0x10ec0798405065e) (w 0x89401b868b0f2a 0x89646c86bc806f 0x2b8402d8d570251 0x16e09980f3010a)) (q (w 0x1ecc1f6891b0ce5 0x1fdc01b84091012 0x16c1f5c68b0b16 0x109c61d405b8f66) (w 0xa2c3bb879500b6 0xd0418d834900ba 0x1d3435a86ab0fbe 0x202420387fd0b2e))) (q (q (w 0xfa244c0370812 0x1ec34586e902ce 0x41407a8a2915c2 0x10fc6db403f8f66) (w 0x18c1d0805a82cf 0x59c69b808b014a 0x1ac3bb813300ba 0xcbc02d40638f2a)) (q (w 0x4a408481190dd2 0x3b4099805d0116 0x296035877700f2 0x29469b843f07d9) (w 0x1224184879500c6 0xcbc625812880c7 0x1a2c02d80f3010a 0x1ddc099806307c6)))) (q (q (q (w 0xdc3ca805d00d6 0x165c3a7862f0202 0x386401b84091012 0x16e01b84091012) (w 0x4bc1d6810b0455 0x162c20184010252 0x1eb2031c08b0266 0x18c01b40a5971a)) (q (w 0xf043bb83af0702 0xdc20387fd00b6 0x7c4180405b8f2a 0x466022894501db) (w 0x165c3a7869b05d6 0x3642c587f70457 0xdc20488091006 0x4ac0458c4a87c7))) (q (q (w 0x34b43bd4401825e 0xfc08283e100f6 0x10041718ab90fee 0x28543ef86870f66) (w 0x3fc030800700ba 0xf8c6018777003e 0x165c3a7862f0186 0x16c01b84091012)) (q (w 0x300c3bb85ff0f2a 0x20242cb874f0c5e 0x15d200fc0370812 0xf041458347009a) (w 0xb8c47586bc807f 0x186409984010762 0x1340648795068e 0x2c407c88030002))))))) (q (q (w 0x1e54031838087c3 0xf842ba8349075e 0x3e449b803f0eee 0x1ad437e83e3003e) (w 0x1d0c3a6862f1162 0x1ff402d85970e9e 0xdc2048809080e 0x10245988808803f)) (w 0x3f806e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(3,234198726703366148),(7,119860593524869),(8,436900846270709768),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,999917328467918900),(18,10331401704357599756293),(22,53198639737299335484866695),(27,118761685680180),(29,14765719685),(30,136901278269492),(31,968372879420981256),(34,4464589481486764572694),(43,222108462866476),(44,557135889458790364289495687303),(47,421967749017621098016838501415330152333316),(52,279249567927681041),(63,8191075032088661450767),(73,136903559659574),(74,25636487227),(77,465523892308116344900996899985041612193836),(80,1335409),(81,7637744768020833730696),(82,4888575753757976779519106636456076),(83,29059162171),(90,32040039488516880866050069),(91,155037179535383),(93,16979533911),(94,216195324518252552),(95,139103523110999),(96,118209647992979),(107,120959433875589),(114,1396163717401862163),(115,71946615459846855299159063254878502952),(118,175926021693485),(119,945823972857026618659296608317),(123,13134568224772871004165),(130,67103315912816914985115793),(137,34088887156744),(140,11806461201007302336534),(145,463901001410486280),(157,436900845599203336),(158,1720437186975457367),(159,138554573168781),(160,14497226957),(161,56631359103031),(167,13909308957866978517030),(171,1333127614860394513),(173,562974695184695304),(175,10773132750418941878276),(176,762659319474213650280250245124),(177,6004316229888901275515296751599620),(179,986376289995882636),(186,810742502202318980),(187,1026915284316102788),(188,15975119085003753037832),(192,130872234174857119925706793),(198,10846928735012546469894),(199,10847144907794660253702),(200,272377941987911969985345806358),(203,1720563080654151735),(207,55617339755601603964158039),(208,4612194981816908365865),(209,1652879341253935148),(210,37782843000590586591289390),(212,130868507639794965915516969),(214,202326246514785),(215,100066832932904),(220,62129319977047),(221,139104396026081),(222,60479649800247),(225,66527634972710),(226,122105418761066291059302436),(231,562984041973194774),(235,1806001728584532012),(237,136901614272680),(238,13909353997715435724841),(239,1139543212715417788),(242,115154353777909426801123369),(243,127243353503436763616870422),(244,1860048775423770686),(245,102266259734690),(254,436899746759098376),(257,8449599685440746815636),(260,1067474069577007252),(268,1396146124410445839),(270,1216014784571498502),(272,128452426897000134244352014),(273,860289795288826018),(274,32039854985043496916934660),(275,3416421),(276,72846599139315178533879943),(277,66527567470614),(278,139103723774005),(285,980559736458867315306297507881),(290,15238055566999353483319),(300,1612350795918647383),(301,544992185599582249),(302,1860043277261791270),(307,26642366473),(308,21475860539),(310,124825391345890242318368777),(318,14094852763866106617878),(325,180326417072145),(327,1396149973305188390),(331,563012082740944949),(332,828762947890700311),(333,13909889993692265766967),(334,153934379515921),(344,14899962015),(348,262462330902642123870004674578),(349,126035017979635242799349786),(351,76170444013856571874508940),(352,255045270354460631542750691368),(361,37480611392548597437677612),(368,175925887311889),(370,1819512527802261548),(379,80273342496881),(383,209461126332464),(386,887298196832829572),(387,589328980125787105439928926342),(396,125358017388676),(404,1860047126156468231),(406,8892371093253319286929),(409,940942028867029695485570416676),(410,127004867739688),(411,9335133490564545380500),(425,1837526928123871308),(427,923326993851793540),(429,56826748429745580649484227051712987140),(430,932334193106534532),(432,14094924823110015828030),(433,986377388634980484),(434,4169401057655667466281),(435,119860593524899),(440,227055459819542),(442,544997684231782462),(444,126941195970631135958433804),(446,108210298300759652438523911),(459,1153060607860932660),(460,8377581055865370199753447348756550),(462,140754468700221),(463,128452427041132916653998094),(466,436896997912920086),(467,8301953676907440758934),(477,4259943288053630270451914797814193658670989367),(482,127008626180150),(491,15101100180),(495,1751949738842415122),(498,626464158805255456488487641233),(501,66498852989491653549015092),(506,66527366406199),(509,111232539107858675455639597),(510,1540298698364862486),(523,180326685523973),(526,155037515333659),(527,129661795582611912733114394),(528,436900846270488598),(529,37222724788103240020365959704943403144),(540,9445746396616225063057),(541,8228216242956611608628),(544,140754468692149),(549,14094708648675883016214),(551,1139532215585407016),(554,140754468774093),(579,1333122118241820708),(581,115465919339359775612452942),(582,193520556802127),(585,1044962115263848503),(590,77379554490087313092378676),(593,216060880781411),(595,103374594950228149008785430),(599,21475221545),(600,277330607474187983474303238160),(601,66527232032813),(602,139104932864184),(619,62126433665041),(621,4612109404625277739030),(623,34156176249234388490338350),(628,563003285574238263),(629,12618072893809425375254),(631,1720437186975219771),(634,196819762864198),(636,13909408048608216727629),(637,1657386791655301168),(644,8449622215536397631693),(649,13429734148748914294828),(650,13429788193594314162220),(651,110016271317446433922424869),(656,1585447395251576900),(660,1135039063399170220),(661,1135037413527748780),(662,13503521126143398363182),(672,9445872500154771431545),(676,131957436235982),(677,131407076245678),(681,12987016795678822875185),(682,812186593374793230410742022193),(685,15680241429891399680048),(688,136354944974902),(689,1540287703718486023),(690,549495785898303543),(695,1720443784515035223),(703,1878068121400131634),(716,193520556802065),(717,68725785681975),(720,4612194980714644955184),(722,141304224751797),(726,1711436585125773371),(731,14094969865704030462000),(735,1711436585126035516),(738,563010433473847383),(742,188022797295635),(743,1477219162093846533),(756,213856219611140),(757,3911142140323983663182),(758,216055242866692),(759,8412548563055132721192),(760,1585320401457160201),(761,124824616366432827151122451),(762,222652312633348),(763,3318039),(764,224851335888900),(765,3514711),(766,15385147558008749203476),(768,129660319644891343849947155),(769,3449175),(770,3547445),(771,463901001544548359),(774,3481873),(775,3547409),(776,1751958533056086060),(777,1769972931565568044),(778,14646976032994075500562),(779,9335137992517053178015),(780,3252501),(782,3252503),(783,3173083187703512612868),(784,15385147569556507369540),(785,53332152868912),(788,3449113),(790,3514649),(791,3547417),(793,3318043),(794,3350811),(796,3252517),(797,6247229764068414440926157362839558),(798,3350821),(800,3252519),(802,3350823),(804,139103322169365),(805,7181353014),(806,136900472389672),(808,3547433),(809,14499402080404399087634),(810,17531416866987303042596868),(811,1783483730447679532),(812,136353871233078),(813,1819512527466643500),(814,1842030525603495980),(815,1751958535203831884),(818,2271751207637107473949635981131780),(819,1373656166504710220),(820,1769972933713313868),(821,1806001730732277836),(822,1824016129241759820),(823,227056735150159),(825,65591494578024475350147206),(826,3121461),(827,11400551763843150684201),(828,391842307055452179),(829,178676478173188),(830,990895282853240979),(832,136903627669652),(833,53332152868917),(835,3547447),(836,1787978535861379090),(838,175929444237353),(845,3547457),(846,3252549),(847,178671847522308),(848,563012082741321798),(849,3318085),(852,3318087),(853,180325276221481),(856,1481746407194722384),(857,3481929),(858,3514697),(860,1837518131762454546),(861,224307217989731),(862,1783483732595425356),(863,3318109),(864,3318111),(865,1837528577726980174),(866,80273342496875),(867,756685010740740136),(868,1026900988382969956),(869,13577312604388663336997),(870,62129319952471),(871,1134987379439861884),(872,1080944183911415920),(873,963850593599782998),(874,819735405523927094),(875,1035908187637710950),(876,18790801415),(877,11363649245956354228265),(878,33249260460539738191224854),(879,56630687752233),(881,1008886589873487968),(883,1571814550109012044),(886,32040076422541273759072332),(888,16980148245),(889,1769943792024076292),(894,3514721),(895,8120664112),(897,107605761594952351419375657),(898,6247244619348885847475056300572676),(900,34156213174253781957345348),(901,34156213174254881468891177),(902,544994935318528068),(905,2941225),(906,63140865403075485482535976146993307694),(907,3449191),(908,3481959),(917,6247244619348885847475057709973510),(918,463922442357063727),(921,423386198426435604),(923,3481969),(924,8458527442285835888176340052287524),(926,1860053722890649650),(927,1117012568181407864),(928,563012082606710825),(931,162735304548388),(932,139103322177684),(936,136904230830134),(937,9150242659781671460884),(939,43985162911752),(940,8052884167512744383904839171907605),(945,68010194893606652984156305),(946,544968543817842708),(953,544968543952085012),(957,8120680508),(963,10920756244804012417032),(967,1477240606530576454),(972,123709823836356),(978,108211478892374324280942662),(984,277332120402588641210264829996),(986,4575283472122811891761),(988,1657393389933207569),(989,7220787912409933663545093641322532),(990,61147003104704681321083656176239247404),(992,563016477566214180),(993,1612464595372122159),(994,1540284404713701431),(995,968354193227153462),(996,4501501006575768625199),(998,1032519373351505834276999733268),(999,4612231004563861577748),(1000,1035926876180766772),(1003,517288350901202567492977914605763867754500),(1005,9445746396616225054880),(1009,14648255077280829849604),(1015,1711436585126060123),(1020,1080990366486618164),(1026,9445746397716005183648),(1030,66528037290001),(1036,125908847100037),(1040,544982837938790420),(1041,14765162565),(1042,107599010140683813456879657),(1043,103366442524805),(1044,981902380337037398),(1045,1477242806694608904),(1046,436899746759081992),(1047,1116972980930379896),(1048,262474420308376188456381071364),(1053,139102583545977),(1060,15534018544541993451527),(1066,262474118076930293647676858374),(1071,1612350795918622807),(1076,544995484805759053),(1078,1612356293946564646),(1080,2150187974379703077300932383662086),(1084,1540287703718486098),(1085,12618036870511105556559),(1086,16980476092),(1087,16980475965),(1088,180326148710470),(1089,1031448024223162516),(1090,436900847075622920),(1091,210015110283326),(1092,1026932878448140429),(1093,423386198426435592),(1094,3383639),(1095,3383607),(1096,1333121018596024361),(1097,3416445),(1098,3121505),(1099,4612235516962065334364),(1100,4612235513113774637133),(1101,10939768893),(1102,6287809437951800097015480319098886),(1103,1720442135448969278),(1104,4095641104608263618604),(1105,51682885140499),(1107,175938840920126),(1108,1544786353395785750),(1109,1013432525396541492),(1110,1540282755446104086),(1111,1396149973036736534),(1112,3383679),(1113,3137917),(1114,1612349146651205702),(1115,16711950532),(1116,4612231013362706186300),(1117,111233277801849628905512977),(1118,25568968752),(1119,76472860107361394892587153),(1120,3579091739247999860806),(1121,549499634189058140),(1122,210562987049040),(1123,67076518035516),(1124,1139538264442970285),(1125,1139543212447015108),(1126,23689936956),(1127,508960090515537961),(1128,30527664611779644701933609),(1129,210015110414430),(1130,12349366324),(1131,544969643463712806),(1132,218256749289476),(1133,37480611536681379645997132),(1134,77379554463065167384281233),(1135,210015110414398),(1136,762603104460526585018107199494),(1137,1697904892972613687),(1138,210014908956727),(1139,210015110283319),(1140,3137857),(1141,210013231210558),(1142,8120680496),(1143,563012082741002288),(1144,279253416688271382),(1145,544965795038437381),(1146,21475287088),(1147,123323420671532150286983262),(1148,1387138925356941332),(1149,27649032200),(1150,1724940787072729168),(1151,1720437186572705854),(1152,15090882341863350779910),(1153,32039854985043497118449708),(1154,103366442524819),(1155,3449161),(1156,1603336996103946245),(1157,140754468700341),(1158,436896997979619336),(1159,1720437186975481918),(1160,8523251547150365147271),(1161,3416373),(1162,9445872508950931939516),(1163,1153060609002676412),(1164,72845455256526777146785932),(1166,119697677108564914904727598),(1167,16980050101),(1168,60479448268848),(1169,11363757328498919055401),(1170,139103322169492),(1171,3449209),(1172,15053052129185513554001),(1173,3383655),(1174,126035128835757662777286697),(1175,210013029646387),(1176,1013432526134640680),(1177,4612194985664729186352),(1178,4169459608299785142320),(1179,1585447395251560456),(1180,175929444237329),(1181,123315045764145496264917068),(1182,7748752016165438019259163612659756),(1183,262470492037476325643882905604),(1184,3121529),(1185,1391681012522254396),(1186,8120664119),(1187,32989040254996),(1188,208915598639164),(1189,208915598770236),(1190,208923115102268),(1191,3121463),(1192,170427993702438),(1193,454892702174330902),(1194,27649359932),(1195,32989040230438),(1196,68725651259452),(1197,2629929),(1198,13209129821303330324487),(1199,30239925600294),(1200,1540284404713799750),(1201,1652879343401680972),(1202,277332120402588647808677019694),(1203,43985028694024),(1204,990845250644344840),(1205,436900846270726152),(1206,1819630178432155689),(1207,8302025743298779676831),(1208,210014103363639),(1209,15385084510913977376818),(1210,3449129),(1211,13154099221),(1212,4612235510914550038588),(1213,4612235510914415722556),(1214,1387141674270367780),(1215,1878069772278399036),(1216,1463728159052120140),(1217,2535563673064669874986708757757996),(1218,139103120875679),(1220,15101255861),(1221,1396182408629723183),(1222,4501501006573151379494),(1223,1396149973036736550),(1224,139100905914530),(1225,13134545706772720951337),(1226,549492487162134590),(1227,4169459609949992255536),(1228,208915598770268),(1229,170427993727014),(1230,210019539492955),(1231,13154820189),(1232,436900847075967036),(1233,8855464076159572877366),(1235,1002834798520928818214163882005),(1236,193521630584924),(1237,1396163717401862182),(1238,563017030878871612),(1239,563017030878797872),(1240,1139543212245614780),(1241,1711436586065731629),(1242,14020088513050473570349),(1243,2695465),(1244,115466436739913713262755895),(1245,197369115754501),(1246,180325276237865),(1247,596758434119235746451376439470),(1248,218254266122244),(1249,633901471333153050184327233708),(1250,1139528365549494324),(1251,549700692219197857197966221462),(1252,77379554490089513994674321),(1253,115456917283210310982418476),(1254,14020088513049064480837),(1255,1477242806694625288),(1256,66528037576796),(1257,15385147558008749203492),(1258,103915996954786),(1259,16980312211),(1260,270246217768943636),(1261,1616859344019447902),(1262,101167217877140),(1263,2695449),(1264,22078980104),(1265,227055459819558),(1266,262474420123940274566078980100),(1267,77379554490089513927573649),(1268,11275468809),(1269,508960088904769556),(1270,436899746758688776),(1271,125908712800453),(1272,34155733495845922967724040),(1273,279253416017051656),(1274,1585335794821341201),(1275,436900846270316552),(1276,68725651243063),(1277,153935319212039),(1278,2629913),(1279,4169428084752600719382),(1280,563003285842878534),(1281,226506979418206),(1282,3209981195944777252884),(1283,18790916101),(1284,140754468831420),(1285,1396146124611698710),(1286,14496276501),(1287,127558718095493),(1288,21542125576),(1289,32988570238984),(1290,18790817814),(1291,193520556802135),(1292,153935184723973),(1293,10920927384338228887560),(1294,1585335794821365837),(1295,1612345298024652847),(1296,11364185249079271792690),(1297,1333121018595975206),(1298,1139543212379906212),(1299,87421241950355),(1301,14020088513050473963580),(1302,8117553784115428581524),(1304,193522435891277),(1305,4501514520122959978537),(1306,100066162040855),(1307,14021128846212858519629),(1308,4058747622507218919465),(1309,72845455265533976401526924),(1310,26391030841364),(1311,162730942472230),(1312,15237506057473788264470),(1313,139103322169540),(1314,14832746629),(1315,1477242804882251784),(1316,72845455265533977341075592),(1317,1720442135448969310),(1318,1139543212245655733),(1319,1657386792661942317),(1320,9445818456959042035872),(1322,1387177408666705956),(1323,1333088032240345093),(1324,1720442134777831503),(1325,62128246087728),(1326,34156213174254881670037540),(1327,1612350795918647366),(1328,1657386792527913008),(1329,66526292402229),(1330,77380144799408473029337248),(1331,9445746397715938082976),(1332,9445746396066469306528),(1333,210014908588079),(1334,71937838568131166416920721),(1335,563017031751532604),(1336,68727597662268),(1337,4021867642411983519822),(1338,140754468741308),(1339,104466222637215),(1340,68727597678654),(1341,4464575966839457521686),(1342,626464157218722869561577955476),(1343,1153060609002873020),(1344,1080981565830127687),(1345,17181941941),(1346,180333128056873),(1347,180327490813969),(1348,1720441585491435542),(1349,3121273),(1350,1612349146651090982),(1351,549700692145365843807275499665),(1352,125906430894213),(1353,508963388580306952),(1354,1612349146651205670),(1355,129757943210147),(1356,1585328098239971391),(1357,72846082459336082153635976),(1358,8117414159882596286597),(1359,68727597793340),(1360,13209345994085242626116),(1361,77380587557302186238763224),(1362,170982246170686),(1363,436899746758705172),(1364,202317723689001),(1365,1139543212245418147),(1366,139102919516319),(1367,13135468944695324999685),(1368,262472003637472711597468532780),(1369,66527768838189),(1370,262472608100405040758483435564),(1371,8412706209390170570900),(1372,170428463505427),(1373,945818230016643570405973803052),(1374,31133566403654604560826376),(1375,1711436585126076507),(1376,8412706192895818137760),(1377,1603350193599430733),(1378,4575269962973801201740),(1379,4575269964073514156108),(1380,17181941948),(1381,7674638256168252850309),(1382,125358822293636),(1383,162730942472228),(1384,9445872513349515444409),(1385,14765719733),(1386,16980312245),(1387,9150589481488032718968),(1388,310776963134562310),(1389,139104932995301),(1390,11437373169107428777991),(1391,1657454962584436816),(1393,202317723689040),(1394,68628656840651636662133108715886927942),(1395,8121065517),(1396,84634990209952006361120772),(1397,1333091880732368901),(1398,1589822349669490710),(1400,208924121587772),(1401,1711436585461653564),(1402,14765719573),(1403,1026941673937477792),(1404,208915598762076),(1405,1711436584052031547),(1406,68727597793372),(1407,1711436585461653596),(1408,9150553421901131186296),(1409,37480832969667857997201452),(1410,1333122117302255623),(1411,12102523333613684621382),(1412,1720545485649223727),(1413,13135667103081949831245),(1414,234199826416320516),(1415,1842020079101992969),(1416,1333121018260430853),(1417,99143944944950097314693188),(1418,195720251220004),(1419,138552894521398),(1420,55011511845290075386290263),(1421,1121476580557750326),(1422,688378080897308045903734677522),(1423,13209454080476299665487),(1424,15237433991081509568534),(1425,1711543788650594349),(1426,208915598639163),(1427,1612345298024325127),(1428,1612345298225864751),(1429,544994935452770340),(1430,1396172513025081391),(1431,1783483733065326668),(1432,8120336392),(1433,8120352776),(1434,1603340847884836932),(1435,1603336998922854436),(1436,8120623111),(1437,37480832969669508069965873),(1438,1459221260285812740),(1439,25636462686),(1440,210013029621815),(1441,25636356155),(1442,9194905620),(1443,1441214007326769197),(1444,8120352788),(1445,99141067626718453243240516),(1446,1720443784716410974),(1447,188022327394323),(1448,1720568579890094159),(1449,21475229743),(1450,108312969494662),(1451,8120565807),(1452,563003285909987388),(1453,8707908163813372534948),(1454,9297974246605583335548),(1455,8120508436),(1456,3088713),(1457,66525822746632),(1458,277331515939669833294834925612),(1459,1720568578346590287),(1460,193520556818511),(1461,14765555893),(1462,101167217885346),(1464,972895727079120967),(1465,188022595969046),(1466,1720442134375030846),(1467,9187564042126735638712),(1468,14698610836),(1469,210014103388219),(1470,188023401275411),(1471,1396149423549374502),(1472,4888652519338559649412119413268620),(1473,139102919524548),(1474,1819512527466668073),(1475,1824016129711661132),(1476,121510397182038),(1477,8117490733720645304465),(1478,72845455265533977341075596),(1479,1139540462862188706),(1480,51509735027116656698627264127892078596),(1481,1612345298024800335),(1482,175925887344657),(1483,12282224787),(1484,188023401308247),(1485,66526963810396),(1486,1711436586065690677),(1487,76472675441733133778714769),(1488,193520556818449),(1489,123709488234655),(1490,1139543212715417820),(1491,1153060609002873052),(1492,7748813969080774874793317218312214),(1493,224855966539780),(1494,37782510954696409709248534),(1495,1387137825576951828),(1496,4612122919274464043068),(1497,66528037576798),(1498,1612350795918622799),(1499,8412544059460069523588),(1500,262472003526801257100560351236),(1501,846783026873813153361980653572),(1502,206724830494772),(1503,4058747620859629395990),(1504,153935184994309),(1505,990895282853150733),(1506,508963388580560913),(1507,194080446775348),(1508,62128246087688),(1509,77380587593332631518183569),(1510,13578406981846893895725),(1511,68727597809726),(1512,1540278906820018231),(1514,67101286662872519467475079),(1515,13209264929289064030255),(1516,4169401036213244305413),(1517,1261055727171174407),(1518,1387141674270367764),(1519,170427993702422),(1520,1544788004340949014),(1521,8302034753247350751377),(1522,76473450434700800018350225),(1523,68009715161149554038136982),(1524,66525151657992),(1525,277331515939669825596911108140),(1527,2924897),(1528,139104932864148),(1529,72846488539946319787450513),(1530,279256165937201174),(1531,100067638239284),(1532,1139543212447015076),(1533,9445872500154973225119),(1534,170427993726998),(1535,1612349146651181143),(1536,1139543212782297220),(1537,18790662161),(1538,197366028582950),(1540,15101264020),(1541,563016481458937918),(1542,1612349146651205719),(1543,175925887426608),(1544,1697978015730499654),(1545,8302034751047790600351),(1546,170430141227061),(1547,202317723713553),(1548,1135039063399170237),(1549,123709958086810),(1550,2695489),(1551,1657386792661942313),(1552,1261055728110698504),(1553,495449291633590334),(1554,10846928735012546469897),(1555,8892253978219376681096),(1557,170435509936178),(1558,16980312260),(1559,262474118076966323544475885574),(1560,517287021673246400286541739026170610401326),(1561,141303889002621),(1562,62129319895057),(1563,1044961022195302549),(1564,175930249560117),(1565,66526963794000),(1566,1540287703248683030),(1567,1477237307189821447),(1568,732948758531360015135107252228),(1569,1657386792662171745),(1570,1139547611097506012),(1571,886453927976544622506294968326),(1572,4612231016111485501508),(1574,136901480063140),(1575,8892371100950639263949),(1576,4464535452035601326102),(1577,1860038328989499447),(1578,14020088513049064284205),(1579,262472608100405039658971807788),(1580,15385147558008279416877),(1581,1396146124611772457),(1582,66526963793937),(1583,1117010363385913439),(1584,1026941675010949252),(1585,1441220607819104301),(1586,508960090381402120),(1587,9445818456959444689056),(1588,1657386790648406055),(1589,13208332683068834127879),(1591,7464233777429770628539699872514124),(1592,4501514517374382620752),(1593,1711436586065559597),(1594,210014103625815),(1595,68010268423848631332905102),(1596,14093857468346309992470),(1597,32040039493016630860300332),(1598,15237452002731642806327),(1599,193520556818509),(1600,208915598639157),(1601,16710942774),(1602,30829305680793252013326340),(1603,32038674249289996760563716),(1605,13208377720165559361615),(1606,8412679160296561352741),(1609,262460819745340580137078677510),(1610,1720435536634175550),(1613,32039854985043494433767428),(1614,11363649242107862130708),(1615,15238595925285546942543),(1616,3911142140323983638604),(1617,1697924137312157775),(1618,123625283092460846325055492),(1620,262472608284899501991146864644),(1621,13503521126143398363185),(1623,309521583738530549931226791996),(1624,277313379838514095941117673481),(1625,1031445275578318996),(1626,10920927384338698674184),(1627,1657386792527724585),(1628,1711436585125765173),(1629,1720443784716410942),(1630,1333121018059104264),(1632,37783101318059662709833774),(1634,1720550987703746607),(1636,11437481277489053745174),(1637,1477237308465479748),(1638,1117015867655897236),(1639,1860038328989442086),(1640,1787976885586771972),(1641,15237452008780970213426),(1642,13577366650333441073200),(1643,210015110160455),(1644,14094852772111974023247),(1647,123706333732904),(1648,1711436586065633325),(1649,62870046294216368882516103),(1651,103374078441400680801665031),(1652,139103322169477),(1654,508967237542461488),(1655,25300549680),(1656,544992185599803414),(1657,210014909087799),(1660,93695846661227923003334678),(1662,1657386792527724561),(1663,1720442135448969263),(1664,208915598762037),(1666,10773132750418941878293),(1667,1603336999258267693),(1668,208915598770235),(1669,1842030525804879918),(1670,1860043277261791294),(1671,1540278906819895303),(1672,37782842978067640652111918),(1673,227056332455986),(1674,6003845798770920023015486570676228),(1677,1387137825308483604),(1678,10920963408737201324040),(1679,59847953106111429574983815),(1680,210013029638203),(1681,1139536064882180192),(1682,1477224662940442631),(1683,1085497268072390852),(1684,202317723697199),(1687,6308945927),(1689,1135026966690889852),(1690,1035947774888738918),(1692,981897982156013608),(1693,13577312605486631723077),(1694,886453927976544622506294968343),(1695,7231862348606625349765),(1696,1711436585126035509),(1697,1387176309222187044),(1699,53175367061161308051770947012514693126),(1700,1819512527668027438),(1703,1603338098971279396),(1704,68727597416507),(1705,13134644792563807584292),(1706,53199193144132843315757192),(1709,1031427681043259561),(1710,860288145685758111),(1711,13577312597240294400048),(1712,1387164214124494893),(1713,8264965591174996852832),(1715,1720442135448633391),(1718,1477231810236153864),(1719,131956898398262),(1721,1000371018179327175831755505717),(1722,7748786737422262079492633850789948),(1723,76473450434700800018735264),(1724,153933104447495),(1725,153937466523655),(1727,9150409306713055330424),(1728,1116993323036344440),(1729,75264524430412744175698053),(1730,139104932864188),(1731,136349106503689),(1732,9150598490336890331256),(1733,76473450434699700238286993),(1734,9150598493085333971064),(1735,76473450434699699634307231),(1736,1139543212245655772),(1737,1139543212245196964),(1738,9187564039927108141225),(1739,14094969864054763257903),(1740,8560329648241446993975),(1741,1400679964164792358),(1745,62126567899153),(1746,122603935817783),(1747,123707139039284),(1748,1044962114592628775),(1749,32039855025576994484183044),(1751,63478344906698528809865811883142512693),(1753,9297983259302731743356),(1756,62129319927895),(1757,837766848812695697),(1758,224853684822022),(1759,175929444237357),(1760,1153060607593136290),(1761,3468379732013882720276),(1762,1477234008655208465),(1763,1914091971422199856),(1764,1747451636101980164),(1765,6862963503626974257287),(1766,270245117116448776),(1768,1261055728110870548),(1769,122105418752059091603234853),(1770,115456917242673516021121068),(1771,549700692145365843807275499662),(1772,1085497268072390820),(1773,32038784961280735921094660),(1775,52894415723250505335914540),(1776,153937466695687),(1777,436900846270488596),(1778,9445872508401713160401),(1779,61147003104704681321083656176239214633),(1780,14906410425567597281333),(1782,1153060607928680610),(1783,8707854109071898083473),(1786,18790645777),(1787,136901278089268),(1788,1819630178432057388),(1789,13577312605485356417069),(1790,633900261816956547207403921528),(1791,115465624150921100168511526),(1792,1445703312832905223),(1793,1842034377115516977),(1795,170434436194357),(1798,59848063818106017361830023),(1799,1819630178432155692),(1800,1387141674538803220),(1802,7748727289708029658852625431715862),(1803,1819630178902294581),(1805,6004321182253595136336352428212229),(1806,990895282853126277),(1807,68009715161141307633746065),(1809,96718235010741691102576644),(1810,8276169015705240427661283792969806),(1812,15238055566997742870583),(1813,8486258940772507901992),(1815,125358352932996),(1817,1441321209106374676),(1822,1603336999258103813),(1827,1153060609002873057),(1832,1333121018059104261),(1834,8892168410377017901201),(1835,1477237308465381417),(1837,66526963753015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e01b8409178d 0x32ec47f83bb18dd 0x200c40387f9077e 0x2a2031c8eb1002) (w 0xb8c03183d1014a 0x214094812f0216 0x1f41b487b301e6 0x22c439b83eb0266)) (q (w 0x1d0c3a582271256 0x162c3fb85970e8a 0x102440484070ffa 0x161c00f8451006e) (w 0x208c145401f8f2a 0x30ec3a684270d6a 0xf0401f80c30b2e 0x1ff400f877700d6))) (q (q (w 0xdc2048809080e 0x23ac53c88da803f 0xfb40618b30807f 0xfa031c309067e) (w 0xfe2cb87431162 0x12e2052c2cf11b5 0xe06271812993de 0xe043ff80630965)) (q (w 0x1f7c4a5880b0a3e 0x29418181f5170a 0x1d3c34d866d1576 0x11d423987451126) (w 0x2d0c1df8427100e 0xbb42cb87431162 0x10ec1b483b1007e 0x1ff400f84570f2a)))) (q (q (q (w 0xdc2048809080e 0xf941c5403f9006 0x4cc03e851f171a 0x109c3d984291016) (w 0x16c5d08777007e 0x7c3ca843b08ae 0x1ff41df8807075e 0x1ff423f8037080e)) (q (w 0x16c22b8037080e 0x115c02d8481003e 0xdc20387fd003e 0xde18b83ec803f) (w 0x1284594895d190d 0x15c1bb866c807f 0x17542dd85bd08ca 0x22c43b08c7511a6))) (q (q (w 0x16e2d486710c0a 0x1e92031c0c70de5 0x117c64f40a5871e 0xaf40ff82228703) (w 0x88e4798a1883ff 0x122c690821f0345 0x16a42318c75110e 0xfe42bc8d3c857b)) (q (w 0xeee495888d07fe 0xd2e21a834b0861 0x1f521f0c0cb0509 0x1f740a280a1144a) (w 0x12f4507830487c7 0xfae17b86d087cb 0x2fa20b9c3e502e6 0x2843ea43e580de))))) (q (q (q (q (w 0x10064ad8ace8143 0x2b3a201ca110d19 0x31da218c74f0ca2 0x259221ac10d08d6) (w 0x8542a8839b0826 0x1a6c17d85d70baa 0x2bc43a188b10e9e 0x16a45ce83770b66)) (q (w 0x1d1444982cd1292 0x10dc2218d388877 0x12ce48986da8913 0x1704109836f1205) (w 0x2c8c592830305fa 0xa440d588708a6b 0x22041fb8047052a 0x1ad43a7868716c6))) (q (q (w 0xdb41b985910e9a 0x35d41bb89628aeb 0x104c2d48a710b76 0x1d3c34d85a90b7a) (w 0x1d0c45887451126 0x2f3c53c839b0b22 0x17fe2be8d0e8b83 0x226c3bd468b8522)) (q (w 0x12042148c568d1f 0x240a368cc7f08fe 0xee437646e99462 0x15d42af46f389f6) (w 0x69466083b91332 0x14e44d989b9058e 0x23941cd846305d6 0x262c0d145758b52)))) (q (q (q (w 0x86c4d541a39956 0x170416382cf0f62 0x1a1c34d88030aea 0x1cdc3a288930e9e) (w 0x23941cd82eb0e96 0x1d0c45887f70b52 0x271440587fb0b1e 0xbec0fa85ba8aeb)) (q (w 0xc3c1a04777859e 0x19b433783930a26 0xdbc3c747a589e6 0x1d1444988811332) (w 0x1e3e2c7874d0d6a 0x1e941c98d251381 0xfe41ed83dd1206 0x31ec39288d307fe))) (q (q (w 0x223432d865d0cae 0x87c46947a59162 0x2aac05047ad910e 0x1f4e09b8e1e8f67) (w 0x22fa21ec43d1545 0x13cc3d847d58792 0x1f7e29d8bbe8f63 0x2b423fcc133151d)) (q (w 0xe0c4df459f8b3e 0xe9618e83a48fff 0x19e2034c24100d1 0xdb446d4679818a) (w 0x181e06f860690e3 0x2472136c06f04d9 0x2cfc07748a595f2 0x14d657c853481df)))))) (q (q (q (q (q (w 0xafa45fcc0f101d 0x2e5246dc13f0412 0x344c1a948e5859e 0x3740718bab0caa) (w 0x13dc0ea8b9d01c2 0x7565d5835309e2 0x42432ac00f07d5 0x315428948f3821a)) (q (w 0x16a461848ff9332 0x16f248dc65f0dca 0x12b248ec5ab0826 0xacc148495b83de) (w 0x1b7c42242b5856a 0x19de33b897c92c7 0x28ea4c3c0cd07d1 0xf3c69a49a587a6))) (q (q (w 0x76e0ed84b4937f 0x113424f8a690fa9 0x25bc3d04a0f8272 0x20dc22681390faa) (w 0x2ab43d047d58176 0x1f5605d88370faa 0x26fa4b7c58b1029 0x11bc3d049bf8792)) (q (w 0x17743ea88629423 0x72a3eac407141e 0x12dc6dd8071032a 0x10f42e182d703b6) (w 0x2e0c1b18d851bda 0xfa44df8de501a6 0x127c5418d8b130e 0x2ec43185dd081a)))) (q (q (q (w 0x1f2c09c87d5106e 0x11ac3d041db889a 0x11343ed84991a6a 0x2ec43185dd081a) (w 0x46c6c242d7906e 0x10340a082d717e2 0x50641b80bb10c6 0x127c16bc1350f41)) (q (w 0x103422685dd0282 0x50641b80bb10c6 0x113416b8a110931 0xb5e0a0840b0bba) (w 0x502205cbfb0f41 0x102e205843d9422 0x3d440682eb1029 0x125c69a83a1080a))) (q (q (w 0x11343d08135155a 0x21840a081db0f06 0x102c16b88630bbe 0x11b42348d3483b7) (w 0x290a0edc14103b6 0x10f43d08c1306f6 0x5020edc14103b6 0x234a0a0c1db080e)) (q (w 0x1bfa0edc3930722 0x2ec3fa42d7859a 0x85c10f84d08743 0xd1c59e83448817) (w 0x1f562358a66887b 0x207a4dfc57b10bd 0x21040718a0f8b0a 0xbac0c886dc9423))))) (q (q (q (q (w 0x21043668a0f0323 0x21d42c088650a62 0x28443fa840d1b2a 0x91c47a46dd8b06) (w 0x28a657a80fa9423 0x38c517c447081a 0xa9440f85831082 0x1a1431687f50dba)) (q (w 0x2104153880b182a 0x1b74152881f0b06 0x314c47d46dd8fea 0x23ee17580e300de) (w 0x1b7436f858110c9 0x10dc2218d328dbb 0x1b742c188409477 0x28e62988a388dbb))) (q (q (w 0x283a34fc69f0879 0x43460d46dd8dba 0x299e22f8b6894a7 0x2192547c1510bf1) (w 0x88c6ed4aa38372 0x21042c388649557 0x2234458819715a3 0x30ea570c5970e86)) (q (w 0xcac65589291102 0x191433486a90e5e 0x2dd40c7863f0c86 0xb4c15b8b7f012a) (w 0x22340cb874d0d6a 0x7c43a188b111d6 0x262c11580df1556 0x1a1c55c869b11ea)))) (q (q (q (w 0x165c3a7862f05d6 0x16e2321c4c3128a 0x68c4818cc10856 0x16a45e782c716ea) (w 0x224c26186430347 0x23ac343898b0e8a 0x7c417587431162 0x165c3a7869b11ea)) (q (w 0x224c0d14643928a 0x1d3c343898b0e8a 0x165c3a188b111d6 0x1e0a0d1c1f105d6) (w 0x34d4123832f1c1a 0x19a439783691956 0x7431f86450dae 0x2dd40bd8c85031e))) (q (q (w 0x2ab415b8b7f012a 0x3040d18ae105a6 0x20dc3d088010fd6 0x22c4475888d032e) (w 0x2aac06c81f10e86 0x23d44c5822b01be 0xbac3438ab90d36 0x25142cb874f0c5e)) (q (w 0x114c5b541a38c86 0xcbe250870c856f 0x402386c06f1109 0x2872397c0fb161e) (w 0x117422c83531252 0xe24295488591ee 0x341c4a5420b8416 0xe2644982270a1a))))))) (q (q (q (q (q (q (w 0x32ba47bc45f0f59 0x163c3a188b101de 0x202c401878f0a76 0x132c1ed83f1138a) (w 0x16b2494c5790642 0xbfe16382e705fe 0xf4404801f1389 0xce41fc45ad9016)) (q (w 0x2b865d58ae8943b 0x28de1858a3716c5 0x2ba63fb86df1bed 0x2fd2577c45f0b35) (w 0x2212587c2c704ca 0x61c480c6fd1202 0x8dc18088f10d32 0x240434c418781c6))) (q (q (w 0x79c37c48f181c6 0x2c3c631865d110a 0xf43fb818701c6 0x212447841879006) (w 0x200c0c386910d2a 0x61e3fb80e3007a 0x3ea0f3c0e31c01 0x400280e30192)) (q (w 0x223c446868a800b 0x75c30d80050c4a 0x79c6318301046e 0x63a002c0e3161e) (w 0x8dc32b8641113e 0xa4463183010aee 0x223c4588699052a 0x2c3c40186250c5a)))) (q (q (q (w 0x2234253418f807a 0x63c51741d7911e 0x61c3fe8803000a 0x1fdc071803d15d2) (w 0x16145fb40058b0a 0x4d424e4005800a 0x95472a41878f2a 0x369c52888aa831f)) (q (w 0x103400288070bc2 0x201c2f0840d030e 0x7c3fd4005800a 0x29c3b74005800a) (w 0x33820c3cabb1206 0x79e1678239117a 0x23da24ec8e9095d 0x56a253c4af11d2))) (q (q (w 0xc744b5414d829a 0x61e0c3815b8762 0x99c697847b0ead 0xeea345cbab0bf2) (w 0x2f6458647958c7e 0x1fec2d48564900f 0x16042c187f71002 0x143fe803d0b0a)) (q (w 0xf6573894a800b 0x31fc49e842901de 0x9a447b8b5108fe 0x1a6c44988b10dfa) (w 0x1d3c3a287430e9a 0x159622f85a90b26 0x1592424c0051779 0x1ec48c45659006))))) (q (q (q (q (w 0x1d3437e86d0913f 0x1d0c4588b4311ee 0x15fa455c45f0b26 0x328463940b38166) (w 0xbb43e8878f18f6 0x234c63a85d508ca 0x16a43fd8803012a 0x202400f89c51016)) (q (w 0x1d144498479000a 0x162442487431162 0x20244948878917b 0x32844a448f1800a) (w 0x23c42318901834a 0x11e440187d10f1e 0x1440489c51016 0x14ec29e801f0ff6))) (q (q (w 0x24ac45e85891002 0x1d143a18893111a 0x15943fd47d19092 0x202400f89c51016) (w 0x1f443fe4565800a 0x14d424145658aca 0x84410a84d08a6b 0x1d0c495840b11da)) (q (w 0xdbc2dc47d18b2e 0x33e223ec42b08fa 0x2f3c3a788e30d0e 0x2714071880b0b26) (w 0x1fdc00288090ff6 0x2004175801f0aca 0x35e23fdc5650fee 0x111c5f147fd81be)))) (q (q (q (w 0x1d0c4588a889003 0x332466748038b2a 0x38c3a786870e86 0x2f3c00f85749017) (w 0x16b417587fb0986 0x1440485650fee 0x7e1b989cc800b 0x2e42067c0cf16b9)) (q (w 0x270411d456581b6 0x15d652b80068477 0xaea2d6c40714d1 0xaee2d8826505de) (w 0xa1a2ffc5ff15b9 0x45c5c64287986e 0x45e0448133025a 0x24e404f82c31785))) (q (q (w 0x2cc434d860f0186 0x91c2c7806b0e9e 0x117c4568bf4825b 0x16405547f797c2) (w 0x10fc51640598792 0x202646689a88ff7 0x212606980cd07d5 0x2cba456c0c51061)) (q (w 0x14bc4e148bd91b2 0x23e407c81b291e3 0x1a1c3288605113a 0x1d3c17780db01be) (w 0x60c2ca88d714f6 0x24a62358a529233 0x14f40c48bd70441 0x236210cc2f10432)))))) (q (q (q (q (q (w 0x2ec43a42218446 0x4ac1d58126927b 0xe1e1c3852a8757 0x1460298051053d) (w 0x8ba029c42715f9 0x9e2043c19d010e 0x676168894b03f2 0x20da295cc7f1589)) (q (w 0x2ec41949c38176 0x273605d8834938b 0x25b249fc0c7127d 0x18ea4b6c4af1a92) (w 0x26ba31dc275018a 0x15dc5ce49af8b52 0x28be36e884e945b 0xbda529c135057d))) (q (q (w 0x1a2a56ece1d0cfa 0x1a2e06380c519a2 0x2382574cb871c2d 0xf3c24f4b0f9af6) (w 0x37140bc86b69647 0x116444b406d80da 0xb3c32e44598b56 0x28b65168274912f)) (q (w 0x30c4838a8507dd 0x24e426b83c30d2a 0x54c489873889af 0x1ce4213892c8e73) (w 0x226421481868e73 0x117c2d48b59094e 0xd4c345872e830f 0x31fc21483b10d7a)))) (q (q (q (w 0x2864654847f0902 0x1abc37b8de1126e 0x19e403787390c4e 0xfdc20144a782a6) (w 0x99c1d286bc8cf3 0x2212345c0c501f2 0xc00247398e5e 0x89c44983328007)) (q (w 0x2754092433389fe 0x56c0638c9a925b 0x27de03589f6950b 0x2ca63688937170d) (w 0x2cf64e5831d0f49 0x23a661c88e9110d 0x3352381c2cd0e05 0x113421c4b5d8486))) (q (q (w 0x2da620483e68873 0x2002073c21101cd 0x97c0d44b6f8792 0x8cc46885128353) (w 0x19b44b2872303a2 0x175420983770736 0x127a119c5bb11ce 0x8ca391c4451bca)) (q (w 0x1d843b7894915e2 0xb3412f85a90352 0x234652b85f48467 0x8ce2d982eb0465) (w 0x2b1e2418ac70901 0x1c522a9caed0aa5 0x22c444982911ace 0xbec3488693111e))))) (q (q (q (q (w 0x1e6a38ac2eb0b52 0x90c38a4b9581c6 0x195600a86548e2b 0x195244ac89515fd) (w 0x4e459146558032 0x29a446e86549647 0xf6246ec1391646 0x24479811d00f2)) (q (w 0x23ce29b8c228013 0x1bb2534c5af0dd9 0x275400246ed8736 0x2c8e06a800493ab) (w 0x3302199c3330ded 0x6ac42a4bbd8a6e 0x23d408082cb1612 0xbac4a882fd058a))) (q (q (w 0xdcc58941ab84be 0x16a417589ac9627 0x16ec33a8bdc977f 0x14e447e8d668ceb) (w 0x10742f94bc385e2 0x54402f87e307ba 0x196c3ac8633140a 0xa4c0be888d0cae)) (q (w 0x17e12f80e3111e 0x2be2149c65f1b91 0x248c02f441d885e 0xa9c002405f84be) (w 0x2d344598af2854f 0x1d6622389868be7 0x29720e7c2eb039d 0x56611f850302b2)))) (q (q (q (w 0x2b2a459cd9b1335 0x1c741b0418f831e 0x27bc1f343618ede 0x13fc2828b06930f) (w 0x2976343898e940b 0x124cfc99f0009 0x31c07e4827904e 0x2aac0024bc780ce)) (q (w 0x8ac48f898b01be 0x6bc47a8ab9128a 0x16343f687e1055a 0xf601e80568457) (w 0x2ada555cad30009 0xfb401b831502ce 0x29160998a4500f2 0x2ade1668d431739))) (q (q (w 0x112a1ddc3210775 0x1d3c3a186871162 0x2624002444b85d6 0x2b4e1668b229313) (w 0x19342c081430fd5 0x8443d81d48c9b 0x9d413c84290afa 0x223448988930bfa)) (q (w 0x75616686910d26 0x15f413082130135 0x38cc2148c390606 0x17f4446869904ea) (w 0x189c312862d1226 0x454097409b859a 0x10ac2fe41158262 0x2302098c6270136)))))))) (q (q (q (q (q (q (q (w 0x1a2c445487b9762 0x26c080468b9b86 0x1a2c06e8d2f150a 0xc84500887b0856) (w 0x22341ad409b859a 0x20437a86fb073e 0x1af410983b114ce 0x99c61c83030c16)) (q (w 0x19c07c81d500d6 0x10ac34580dd0136 0xc84500887b1a5e 0x16ac21489788103) (w 0x75668689548137 0x24b21adc2cd13f1 0x2d3c5dc40d581aa 0x1572345c78f07fe))) (q (q (w 0x18ea2aec53914d6 0x26d4164826115e6 0x41c30048c18b52 0x118c1f98263018a) (w 0x196c3f189c10c66 0xcf42ae88c10cae 0x1842d489b50d16 0x224c3a786050e9a)) (q (w 0x1cdc458888d0e8a 0x16543a1866f0e96 0x1a6c6af8300820f 0xfce3a587370e9e) (w 0x2982300c0bb10dd 0x7bc6a1463383f2 0xb2c5738303173a 0x7c1dc83488d17)))) (q (q (q (w 0xb6616c80048693 0x120b2c1650009 0xa0c002427f84fe 0xa0614080048507) (w 0x12151c2a30009 0x3440024285850a 0x32e065800481a3 0x1213dc27b0009)) (q (w 0xa84002416b82d6 0xb5616a80048543 0x120b6c16d0009 0x9ac157417182e2) (w 0xaa613582a8855f 0x5d2155c26b0555 0xb74002417584d6 0xb6e16d800485bb))) (q (q (w 0x123f1c9dd0009 0x304002492d95aa 0x25565b580048183 0x124eecaf70009) (w 0x17bc00249f996da 0x2a1654880048bdf 0x12548cc4d0009 0x11040024a4d949a)) (q (w 0x2a0e54180048883 0x1206bc0d70009 0x356c0024905920a 0x247e48f800495ab) (w 0x12464c8c90009 0x242c0024ac19582 0x16962d280049217 0x1215fc26b057d))))) (q (q (q (q (w 0x5cc0024af7976e 0x236e13588da82e7 0x1215bc2b70009 0xf840024287850e) (w 0x33e067800487c3 0x12135c26b14a5 0x1bb4443400581aa 0x16da06ac5a90baa)) (q (w 0x1d2c39b87431162 0x76c66b83468b6f 0x1d3c32888ba8ddb 0x1d2c39b874d0d6a) (w 0x3ac3694a538b1e 0x27844154b4f81e2 0x2276177889c93c3 0xbbc13b80c71721))) (q (q (w 0x97c4c78c5b113a 0x227606f80db0306 0x257e0c4823712bd 0x2ba22cfc59f0b4d) (w 0x1c2439d830b0d36 0x202239dc3bf0aae 0x140426f8ac5058a 0x308c230845b0e76)) (q (w 0x24d2280c2eb077e 0x1df422b82470786 0x10346f28439092a 0x62428084531066) (w 0x20e425284a11166 0x210417585310a9a 0xb0c4a34439852e 0x21045f88d850186)))) (q (q (q (w 0xe746a34501852e 0x62c34d860501b6 0x246446b874f0896 0x20e4280883f0b2a) (w 0x1114175853104be 0x196a1cec2971082 0x106c23386c10312 0x33cc4b8890f07f6)) (q (w 0x24ac4588737176a 0x1d3c3a1874b0c0a 0x20e441f859511ae 0x626175853104be) (w 0xe7641984390739 0x235c26381e90e85 0xbac41f81890b2a 0x6242ee839c8313))) (q (q (w 0x62614b88411066 0x31c033830d13c1 0x2ae44b88b911206 0x118412f888f1162) (w 0x14c41df8c2308b6 0x155c68586c2861b 0x1bd439882fd1352 0x8fc230830d0d22)) (q (w 0x14c44af8ced1846 0xc3612f83bf05d6 0x261a16ac2d50509 0xb1c44b439d880e) (w 0x27403f830087f7 0x244c4498a2c80ff 0x131e2988802813b 0x1c7c2fa84170a25)))))) (q (q (q (q (q (w 0x2284308865b0fde 0x13240c582650f1e 0x2f3c29e82950522 0x1d3435a87451126) (w 0x221c3a786871572 0x62e2c987431162 0x29c454f891d14e5 0x14062c887451126)) (q (w 0xffa360c13518cd 0x22c44468b211c2a 0x1d0c0718d990ba2 0x7d44ad473b8b26) (w 0x10ac2148b648fdf 0x16a42de85bb14b2 0x1a2437784669007 0x22c439e85d70832))) (q (q (w 0x33a46008a428833 0x2c5c42041df83be 0x1bbe061828288cf 0x101406c8a7b01fa) (w 0x225e0a58d1c9013 0x92404183bd0049 0x19843058b2f0bf2 0x961ef86890d72)) (q (w 0x20e16e8b23066d 0x28e219bc2cd1711 0x26dc21e43bd85d6 0x1a8c2fa8325160a) (w 0x71420043df80de 0x31c06283df12da 0x200a0e2c06f1b9a 0x1a4434988b11126)))) (q (q (q (w 0x10061bb851287bf 0x182e16685bd173a 0x2ca2344cb870da1 0x1d6c3af89070dfa) (w 0x9a432e87250c16 0x52c1ef84af12da 0xb342d4806f038a 0xf7e5a88902838b)) (q (w 0x182e2bb8c0510d9 0x1d7e0c182eb1319 0x200e10d821f11ad 0x1002459c31701ad) (w 0x74c52a8cb902a6 0x1d14449874f0c0a 0x235e22289c48803 0x24d651a8b95101d))) (q (q (w 0x25924adc0e313b1 0x2cfc13e8cd70992 0x22344588ccf0f8a 0x1d0c178842b0852) (w 0x117c2c984e915fa 0x11f4077427d81c6 0x1f1659183ee81df 0x1cbe3978de11b79)) (q (w 0x252c1bb8ab31ba9 0x16a453787451126 0x257e2c987431162 0x83c0d286130f29) (w 0x4d408f810b03d6 0x1e3c45587e7088e 0x1ebc3f683f50642 0xb1c2c987430f26))))) (q (q (q (q (w 0x2b4c1428171059e 0x1fa41d082cd0586 0x135412287e08f2b 0x1fa62c987430b12) (w 0xbac6798cf911c5 0x22c43a7868701c6 0x1e5428048ab8e86 0x119449587ed181a)) (q (w 0x1d0c458856f11a6 0x133a3cac3a10b26 0xf6c4af82cf1926 0xc842b183f90af2) (w 0xbb417387950ba2 0x1d0c495888d0fda 0xe842d485931156 0x14043c781a48f2b))) (q (q (w 0xc8422f84650a7a 0x1fb43ca8887179e 0xe842c987431162 0xb343f48ac08f2b) (w 0x1e543f583a10586 0x4d422385010fd3 0x11943c983a10fda 0xf2455c45f0fce)) (q (w 0x1a6c17e87451126 0x28a201ec5930e9e 0x1e4a4afc0d9080e 0x257a4c3c3c71746) (w 0x1d3c31789870912 0x4dc24b495f8b2e 0x27a41d78793130f 0xf9c18483450682)))) (q (q (q (w 0x101c202831b088e 0x257c2cb874d0d6a 0x30c07d49319262 0x1dd41d7898692bf) (w 0xc245438341130f 0x364202831b07ce 0x1fc4203846f12be 0x1d3c31787930912)) (q (w 0x24c42cb874d0d6a 0xd06203848907d2 0x1dd2202c4071811 0x1d3c3178df516de) (w 0xd0423684070b2e 0x2cf21a0c4050186 0xb9c455837715ce 0x16a43ca8a71153e))) (q (q (w 0x1d0c45887ed0426 0xe842c9874d0d6a 0x10162a683410fca 0x12262d488b11679) (w 0x221a202c4050dfd 0x1d0c45884051156 0xd043f283a10b26 0x1f9466f84470fd2)) (q (w 0x21544d544058682 0x1043f081af041e 0x42c363858903d6 0x19f41428035040a) (w 0x2b4c1668125023e 0x1ebc3f682c3058e 0x26e419a40358fd6 0x26cc3c987eb006a))))))) (q (q (q (q (q (q (w 0x1a1c34d85a90f2a 0x1d0c45887451126 0x164c3a78cdf088e 0x1fc41a087e50742) (w 0x26cc4b24035880a 0x1e545a184291206 0x15bc3f68cd7142e 0x11f43a188b111ee)) (q (w 0x1bf43a2889308be 0xd43f385930e9a 0x25920d7c3a10b52 0x1e541c08481077e) (w 0x22c447b856f0fda 0x224c22f847d0e86 0x164c3a686fd0e8a 0x25841ed83a10b52))) (q (q (w 0x164c3a1888d035e 0xa120d7c0350fce 0x2e4442a417182e2 0x7d413483de866b) (w 0x331437f842b0852 0x16a41668949173a 0x1d0c458874f0d36 0xd062c9874d0dfa)) (q (w 0xe8622d842908fd 0xd43f387ed0681 0x10162288b8a87bf 0xf40f5820f07f5) (w 0xd4c336810b040a 0x109c215811f024a 0x164c3a686fd0742 0xbb453588ec8f2b)))) (q (q (q (w 0x30ec639836f1206 0x9a41d087951332 0x1d3434d88b10dfa 0x16a42c9874f0e86) (w 0x1f9c14287af0fda 0xe341ef8b23006a 0x10a433647959a72 0xb0c4a4803d0856)) (q (w 0x1fb469c838d0f2a 0x1dd21c6c0350fce 0x8c435a80a90516 0x165c37f808f0e9a) (w 0x277436380050586 0xc4c18a838506f6 0xe3422889550612 0x30401a87e70f5e))) (q (q (w 0x160d787e507be 0xc562cb8b610515 0xd43f389550612 0xe142138c5c870b) (w 0xf7c00281330eea 0x1dd2002c0350fce 0xd601a87e7062a 0x291436380f317a9)) (q (w 0xfb418480350266 0xd7c21f8473021a 0x6bc3f280c1000a 0x2a2c3c983df1646) (w 0x18bc2c5822a800b 0x164c3a7869b0d0e 0x6bc3f280050fea 0x142c187f2800b))))) (q (q (q (q (w 0x16c3b089b4806b 0x2aaa02dc5a90c0a 0x1fcc20680f3888e 0x261c2ab41af800a) (w 0x1d7434d87371272 0xbb466085bb0ec2 0x2542ea813d08ca 0x103401a87e51496)) (q (w 0x16043f585310b52 0x8ae22380050fe6 0x217c2bd8af504e9 0x111c11587690e2e) (w 0x1fb429881af00b6 0xd43f285810fd6 0x6be00287f3081a 0x30c1a189df1be9))) (q (q (w 0xc841f383e90612 0x4dc1d7877513d2 0x1fac115c499092a 0x103401a87e50b02) (w 0x111c00287f30bc2 0x3ca0d7c1af0fe2 0x1fcc20681af059a 0x111411541af800a)) (q (w 0x1fac0d786dd0bba 0x103401a87e50b02 0x6be3c980050fe6 0x1f940d7864d0fcd) (w 0x6be00287f3006a 0x38aa115c2a3123d 0x115c00287f30b02 0xd7e01a87e5035e)))) (q (q (q (w 0x113c1d183a90acd 0x6bc2708519174e 0x1fcc1af87f10bb6 0xd43f280bf000a) (w 0x1f846d281ae86bf 0xd7c3fa80350fca 0x1600287f30b0a 0x8fc13981f90ab1)) (q (w 0x13c64940358596 0xd7e1e989c8835f 0x155a096c3c30259 0x31a443643858766) (w 0x22c449585310aba 0xe363a587370e86 0x21b2076c0ed0ef5 0x22ba1d1ca6b0422))) (q (q (w 0x23821d4c98f0096 0xf7e3bd86ff0426 0x24521f3c1491a9d 0x11c44f344498892) (w 0x1cfc2c08d34889f 0x20e09b808288e7 0x1a6c508877d0f36 0x20fc41e858f0e9e)) (q (w 0x1ea4041878a8c9b 0x21cc07182eb1b46 0x177c2ee864d0176 0x38c39940839506) (w 0x12540a084570642 0x139c3a48de50186 0x16042ee840d0b3e 0x1a1c1b04495888a)))))) (q (q (q (q (q (w 0xd8643982eb182a 0xffc3c5845706bd 0x1a1431285fb1806 0xbac60a81d70f52) (w 0x38c19083610bbe 0x111424a822d10c6 0x139c21c883c86bf 0x177420688370b3e)) (q (w 0xd7c41a883f0b02 0x2e421afc083088a 0xbac55c84190b62 0x11e46a78aa102ba) (w 0x1d0c4958745044e 0x18146b0874d0d6a 0x97c59684a11072 0x5762ca874f0d0e))) (q (q (w 0x2ae42fa8d490ef5 0xc3c17583619072 0x1a1c1be8b2d02ba 0x24ac12f84a10e9e) (w 0x273404185950e86 0x34a441e415d86be 0x17242e384fd0bbe 0xbac4cd83a910aa)) (q (w 0x1a1c16182c5089a 0x18146b0874b0e6e 0x20e412f85950e9e 0x8441d4836086fb) (w 0x31c4cd88bf05d6 0xa240ae837d0eca 0x1a1c34d825f034e 0xd7c4e685950e9e)))) (q (q (q (w 0x20e1af80bb0106 0x177425a82a91505 0x20c14480bf107e 0x1bc65a891e82bb) (w 0x14bc28f856c86bf 0x115c17585d91052 0xf4c5f285411b1e 0x20f43be85df026e)) (q (w 0xd7c11882430482 0x111432888b10f36 0x27342c8874f0e86 0x5742c682ad000a) (w 0x20c05f82890106 0x14c40c886cc8107 0x276c52f419181c6 0x2f042fa896c8463))) (q (q (w 0x1cc038882e86bf 0x34c5224361800a 0x2541768c7a86fb 0x14c465d8b4d09f2) (w 0x224c4d987431162 0xe6220cc5a90e8a 0x22340ed853b08ca 0x22c46ff43999162)) (q (w 0x16f221cc5311256 0x2b540024495941a 0x15b6175843a8a83 0x16f606d80df0bd1) (w 0x90c21c869111e9 0xbac2c08837107a 0x17262c6815c8873 0x24c2e484451889))))) (q (q (q (q (w 0x2c143898b268b93 0x20dc25082890c3e 0x31406388350b02 0x69c646806f1b9a) (w 0x172441984e10006 0x1b1e026861e8c9b 0x323433b864d101d 0x17244198003034e)) (q (w 0x160441b84e1106a 0x189c4f284b28c9b 0x254c05e8a150472 0x20e46e680c70c9a) (w 0x323441a8581106e 0x1bc0d384e10006 0x286a259c5c91066 0x4045e0864d915a))) (q (q (w 0x12b4388862f0ca2 0xb1416585cb09fa 0x1bc22984b30586 0x20d400184a1191a) (w 0x160441b883909c2 0x69c2e488330bb6 0x194432681008967 0x13f425687110c5e)) (q (w 0x176c41c806f1412 0x54c2c088370942 0x169c2c282a88b97 0xb1416585ca8c9b) (w 0x176c53f45cb8586 0x189c19b87cc8cef 0x20d42e580c71782 0xcde2ed82c30cee)))) (q (q (q (w 0x172e06380651b99 0x18bc3288b0506bd 0x208c4c946778d36 0x20d464686770e22) (w 0x30c0628453188a 0x69c2c088371072 0xcdc0378dcc8e27 0x2d6c62243378e26)) (q (w 0xcdc0a48c8d0a32 0x12cc0d385db0c9a 0xcdc56d8002866f 0x2a0a19bc5c91066) (w 0x176c48544b38bb6 0x31846c189908b93 0x251c4ab80c302f6 0x170c2e3851f0586))) (q (q (w 0x97c2ed87bf188a 0x161440784530b92 0x167a0bdc337000a 0x139c2ed85a3174e) (w 0x5ec19b800508a6 0x90c1df899682f7 0x371c31543378a62 0x27ac51e81010992)) (q (w 0x10e22cfc24300de 0x142c2880f0306 0x10e60bd8581106e 0x168e21c82a7123d) (w 0x12d22e3c8fd0ba9 0xc3404945c9854a 0x160441b85a31072 0x20ca326c17b107a))))))))) (q (q (q (q (q (q (q (q (w 0x62440784390b92 0x160441b85a30c9a 0x33f20bdc17b107a 0x1a6c29a41898786) (w 0x1bf43a288930e9e 0x29ac5a944398e9a 0x19b41a9803d07f6 0x1a6c2d489f50742)) (q (w 0x1bf43a188b10e9e 0x1201ec5930e9a 0x15dc4bf416d82da 0x14d617e8bf50d26) (w 0x1d0c45881db1821 0x224c24a8bdc8b47 0x142423944959226 0x17260e680048a13))) (q (q (w 0x39e34380e7131d 0x1972159c2b316f5 0xbf418182e70472 0x1ec2326c4af1a16) (w 0x24bc67987138736 0xbb46b347498aee 0x1e4e55288ae8eeb 0x338a3cac581106d)) (q (w 0x69428047af80fa 0x175453c853d0a76 0x164c3a188b10b52 0x269403e8d8c8f7f) (w 0x49a08bc1170112 0x2c8c09247cd810a 0x168e18e85a28fc3 0x1ea405d858b0f35)))) (q (q (q (w 0x11223f2c7ab0b0a 0x2ec40744498bbe 0x41e03381068fcf 0xd9a3f4c4e31195) (w 0x20221b3c46908da 0x101c1898367055a 0xd9e1448b55000a 0x1cec57e8c750bd5)) (q (w 0x1f2c6ec84d509fa 0x1cee2ca87431162 0x1b240c082ad15ed 0xd14061838f0e76) (w 0x18bc35a8dd10d56 0x20bc2ca874f0e9a 0x1b7c03787cb0b02 0xc2400286c507d6))) (q (q (w 0xa2423c830516aa 0x226c4a541818da6 0x224c1828a9709fa 0x160c41785950e8a) (w 0x2d541f58bf90d9e 0x162c1b386d48e77 0xf943a7831b0c5e 0x1bc36b83090b1e)) (q (w 0x1cec26a84e3000a 0xfac2c1882f060a 0xc145d187908637 0x1eda18dc31b1c5e) (w 0x5743ec83678b0a 0x139c2b3473b8176 0x16042f0854b0302 0xc6c18281e107d6))))) (q (q (q (q (w 0x1f2c26e82448a97 0x1b4c36a83eb07ea 0x20bc2c787430302 0xdec1aa86d50a96) (w 0x1b4c39d86cf0706 0xdee18983050636 0x2d0c3d283210911 0x119428044899162)) (q (w 0x338454f8cc50912 0x1a6c2d484791136 0x22c43a288930e9e 0x163c3a686b50e86) (w 0x12242c287d88913 0xda436282f706f6 0xc4c39d86cf0d92 0xdee182831b0da6))) (q (q (w 0x1436b832107c9 0x138427184d5105e 0xc62244c30907d6 0x19d4153437b86f6) (w 0x226c2d480c30302 0x1b3c27e83e90daa 0x13845fc8a970b0a 0xc6c5aa83eb16ee)) (q (w 0x25320c0c37b060a 0x12243a28a971126 0x2ec36785931136 0x111c0c04489860a) (w 0x1b4c24487d9081a 0x6061bd83050636 0x184218dc9930005 0x2c0c38f845b1686)))) (q (q (q (w 0xdbc434437b8a2a 0xbdc3e18b1f06f6 0x24ac3a7869b0d8a 0x1d3437e87431162) (w 0x89c6a781f90942 0x1b5c19785930e8a 0x60437186c90612 0x1b4a244c6d30b0e)) (q (w 0x247404d45018b0e 0x92433186690a2b 0x1a6c3e1889b0dfe 0x24ac3a288930e9e) (w 0x1b1417b858f0e86 0x142c6a781f9060a 0x2a843a28227166a 0xa2c25087431256))) (q (q (w 0x163c3a686b50612 0x60437186c90dae 0x163c3a282270636 0xc2424485010dae) (w 0xc6e36481810dc6 0xc6c244c5830fb1 0x2aea18dc3050da6 0x117c1d0cb510742)) (q (w 0x7d4109850b0b52 0x264c15188d48427 0x1b7c35787b7044e 0xc242c086d71cae) (w 0x140618d86c9060a 0x18143818b4b11a9 0x1ad43a282270e9e 0x20bc0d385930e9a)))))) (q (q (q (q (q (w 0x69c05f86cf0a02 0xc6c36483050612 0x1bfc10988b88a03 0x22c437e889b0d1e) (w 0x1b3c2c787430e9a 0xc1418486c50176 0xc6c0c086e30d92 0x7341528b188427)) (q (w 0x1b8c0a38b5500ba 0xfac273831b0302 0x160436b8501000a 0x73618282130fb2) (w 0x1acc00d86fb1741 0xc843ff834504ae 0x139c0f083090632 0x1b5c280800507d6))) (q (q (w 0xc1410987d90b02 0x604371845f039a 0x13f45df41cd8636 0x1b3c182889b0976) (w 0x2d540e684e117f2 0x786182836707d6 0x161c36a827d0da5 0xfac6ec84fd0b12)) (q (w 0x1b8c0e68b5505ee 0x84e0f0882f0302 0x31c1338c3f0bf1 0xd4c35e8285018a) (w 0x252c21584290586 0x30c2d48a591332 0x22c43a2889309fa 0x163c3a686b50e86)))) (q (q (q (w 0x78441782130dae 0xc245aa81810dc6 0x162c156427d8d8a 0x2d5414181e10637) (w 0x10a42d588fe86cf 0x31c2fc872506a6 0xc941db8367018a 0xf9435586d3063e)) (q (w 0x2a5c27180051cae 0x30c10986d704fa 0xc2436282f707d6 0x1d3435a87451126) (w 0x20bc0c086e30b1e 0xc140e684a503c2 0x95c5a281ca8427 0x51c5af800509c6))) (q (q (w 0xc241f5828b0036 0x1b8c0e6830516aa 0x84c0f0882f0302 0x20bc2c7874d0d6a) (w 0xc6c141418183c2 0x285406180b106be 0x18bc1f2832516be 0x142ca874f0d36)) (q (w 0xf8c6c9883b0dae 0x1b141f581810fba 0x7341828b550612 0x1d4a0c0c1e1105e) (w 0x114c1f68b690186 0x1b4a0e6c0050302 0x7340c087b3017e 0x60452140bf8d9e))))) (q (q (q (q (w 0x22c4573837a839b 0x2b1a0f0c5930e86 0x2c2c0f084ab067e 0x1b5c25087c3163e) (w 0x17412b81cb09ba 0xfac6fa8b310036 0x1a6c0a3814505ee 0x1d14113874f0c5e)) (q (w 0x1d3437e87431256 0x1b140e686e30b26 0x6043d986c9017e 0x1b3c0c086f10d9e) (w 0x57437140bf8912 0x161436b86d50286 0x1b4c41d87d90b02 0x1b3c0c087b3017e))) (q (q (w 0x10340a186e2817f 0x11cc2c286d5185a 0xd740c080bb0e7e 0x1b3c05f835706c6) (w 0x51e2048c2c828b 0x5763678181056d 0x1b5c06286770e9d 0x349c0a48b5f0b2a)) (q (w 0x1fa428c84bf000a 0x7360c086c507d6 0x35241978b870be1 0x1f0c58f8b0b03c2) (w 0x89c3a7869b0942 0x1bf43a1892b0e8a 0x1b520f0c5970e9a 0x78469a81ab0b12)))) (q (q (q (w 0x2cc45a4804307be 0x1a1c31786051162 0x165c3a787430d36 0x1b1417b81cd0d92) (w 0x51c417835706c6 0x5143698a430dc6 0x2fc1ae815d0de2 0x2d3a05fc1810d9e)) (q (w 0xd54627414581ea 0x57609b8762828f 0x2a0a0d5c137089d 0x340c741cd8b4a) (w 0x7862788bea831f 0x1f22109c181133d 0x2840b9427d8a7a 0x5ce27989648143))) (q (q (w 0x1fda182c4f116c9 0x4cc56e431b85d6 0x56e22e815a865f 0xe8a02cc08d00b1) (w 0x14e45de408d842a 0x276166809c867f 0x33121abc42908b1 0xc9c1cc43678b52)) (q (w 0xe66282855486f7 0xaf21d1c4a112b9 0x90403642bd869e 0xf7e273800480db) (w 0x12128c2510009 0x594002425384a6 0xf8e272800482cb 0x12227c4e30009))))))) (q (q (q (q (q (q (w 0x1374002445989b2 0xa96152800488bb 0x1212bc2570009 0x92c002424d849a) (w 0x1ce03980048497 0x12038c0710009 0xa84002416b82d6 0x7060e080048543)) (q (w 0x120c9c1930009 0x66c0024195832a 0x5a60b480048337 0x120b7c16f0009) (w 0x66400241bf837e 0xa9e15380048333 0x120e4c1c90009 0x72c00241c7838e))) (q (q (w 0x5de0d38176800b 0xab20bac1a702e9 0x69c27641cb834e 0x1d60d38074855b) (w 0xaa2157c1a7055d 0xb3409841a7834e 0x1160f880448263 0xaa616888971295)) (q (w 0x181450589231139 0x1b142ca874f0d0e 0x20bc12f8183017e 0x1b5c2c586d509c2) (w 0xb461f5844f09aa 0x12fc27e82131331 0x194444984870292 0xb442ca874f0e8a)))) (q (q (q (w 0x20bc36b858b0daa 0x604270844f09aa 0x267a168c0bf07d6 0x13f410385b902ea) (w 0x224c09485a9097a 0xd8c0c085950e8a 0x5d605f82d106ba 0x2ada103c16d0979)) (q (w 0x1d3c3a286051126 0x12f427e81490b2e 0x2fc1ae83630252 0x5d40c082d1040e) (w 0x5d42c1882e82eb 0x1b4c5778b1a82eb 0xb4637180bf0b06 0x9e21aecc33017d))) (q (q (w 0x28821b1c9d312ee 0x16fc2dd84270aee 0xd8c0a484bf09fa 0x113c10343639126) (w 0x295402587d688e7 0x54c5118891196a 0x25041a0448780de 0x1b1426cc5930913)) (q (w 0x13762c1882f017e 0xfbc06187730f8d 0x101c0c08a71084e 0x160c41784dd0dc6) (w 0x1f3a26ec0bf059a 0x60445b44e1859a 0x23842b189ca89c7 0xd9c66c8c7b03c2))))) (q (q (q (q (w 0x16d41bb857d04c2 0x22c413a827903f2 0x1a6c302809d111a 0x164c3a787450e86) (w 0x138c41784e589c2 0xb3422383ef0186 0x2fc0c082f70d8a 0x1392271c4dd0da6)) (q (w 0x2fc17b86c5059a 0x103441784dd0da6 0x239470744e589c6 0x15c3df843a89cf) (w 0x224c4a4894b06ee 0x12e2276c2cd0e8a 0x7d43648acf089e 0x269c2768ce103f2))) (q (q (w 0x25244a584fd06ee 0x1944449888d0b52 0x164c3a787450e86 0xfac36284e5059a) (w 0x20bc23c80bf0302 0x137436984e3081a 0x20ba168c2d10973 0x2fc36282d109b2)) (q (w 0x1b5a168c4b90dc6 0x169a25cc5810286 0x178436f83df054e 0xfac25c86e3081a) (w 0x2c6c2c086d705a2 0x2c8c34044b9905e 0x20bc25c86d30302 0x29ac25844b985a2)))) (q (q (q (w 0x99410d87488963 0x2622148c291052a 0x23540ba44dd85a2 0x163416880030396) (w 0x137437183f10972 0x7041c3857082eb 0x16cc142828102ca 0x6c12b8483075e)) (q (w 0x1d3437e82130b32 0x1b8c1f584730b26 0x2fc0c082d109ba 0x247421c401b8972) (w 0x120c1c887451126 0x25520e0c74d0dfa 0xb0c59181750036 0xa242c98b9b0382))) (q (q (w 0x2fc16882130302 0xd7426e86e30972 0x13742c6858b0daa 0x2704452401b8972) (w 0x1b520bac3a30f86 0xfac22e8589048a 0x70625c801b0da6 0x223407184eb03ad)) (q (w 0x12844958bff0642 0xd4c30d8ae08427 0xd1c5c98b990cd6 0x2b0c20b821304da) (w 0xb44362832116fa 0x1d14113874f0c5e 0x1d3435a892b111a 0x1d0c0e086d70942)))))) (q (q (q (q (q (w 0x6c36980bf0b2a 0x234432d41c18972 0x12bc1348ce1185e 0x37845af80ff01ba) (w 0x1944317869b0d8a 0x16543a288930e9e 0x16a425c801b0da6 0x130c0e0806f017e)) (q (w 0x2e6471e8c9a8427 0x12846358b7d06f6 0x1bc51b82130dae 0x1d1444982270d8a) (w 0x16543a1892b111a 0x12e400d86d3017e 0xa42109c6c90382 0x16a41758cf319c2))) (q (q (w 0x84c071825b04db 0x1a1c44988b10382 0x16543a787450e86 0x6c36980bf05ee) (w 0x3fa0e0c6c90972 0x1bc6f08b5f15b2 0x18bc2c486d71cae 0x16543a686b50e9e)) (q (w 0x60416881c108e6 0x12e400d86d307d6 0x13f402983ec8427 0x374436b80c31a4e) (w 0x18bc10986d50dbe 0x70423985950e9e 0xb4425c801b0da6 0x6e05f83eb0302)))) (q (q (q (w 0x14e12b81391535 0x2f1c642418180f2 0x1b3a0e0c04f0642 0x2140398213972e) (w 0xa4609b80ad0152 0x472005c00b00e9 0x2c05f802f0216 0x7ac04281370886)) (q (w 0x1092005c7dd0112 0x34cc21b846b0222 0x2243ee81eb0016 0x339c68a400b8116) (w 0x15f413182611062 0x216c36d8a2302a6 0x21bc10684bf0586 0x223410481ed1082))) (q (q (w 0x1d3c3a186510c0a 0xcc01780d70b2a 0x174144801d0062 0xa440058213015a) (w 0x21436e8877015a 0x22c51d81370152 0x15aa005c1370152 0x1574481402f889e)) (q (w 0x16a4215846108f6 0x94c12681ea8063 0x2a603e878a8067 0x2fe3c58d87148d) (w 0x55a06bc0d91481 0x1adc26086510292 0x1e2c2a680bf055a 0x110c1898dee8223))))) (q (q (q (q (w 0x1a9421e4157879e 0x614015869e8413 0x25d45be8a3f036e 0x395c03783210c06) (w 0x21cc5308862836f 0x6de48381b68427 0x90c0db87350425 0x55c27e851b10e6)) (q (w 0x1e6441f8863094a 0x55e20684430626 0xc8408884fd0311 0x4463c5883f10c6) (w 0x21dc1668b2307ad 0x21cc17082c30892 0x6dc34a87350222 0x12940ab878b0482))) (q (q (w 0xc4c3cc883f10c6 0x4a2088c40d0886 0xd641aa851b089e 0x307449c41118222) (w 0x1ea20abc78b017e 0x36434d860f00fe 0x2fc12387570d6e 0x12146c4878b1b0e)) (q (w 0x2a203fc3af0922 0x1af406e82671526 0xda4435846508c6 0x1f405f40a98d9a) (w 0x14c40548a410d5a 0x444439807f0716 0x1e6441f88630642 0xd6420684430626)))) (q (q (q (w 0x2a6299838480ff 0x84e2d58b9d12a9 0x207422b80d90ff1 0x21e461e80bf0f52) (w 0x1d6c446890717a2 0x1f641ed82130eaa 0x10343cc883f0642 0x4042e7843c8427)) (q (w 0x2a435e869d04ce 0x2234483873716fa 0x1d543ad875d0c5e 0x2c1a129c3210ec2) (w 0x17e435e86a50766 0x986033806104ce 0x16fc6a082c30fc1 0xd1c1d98ca10523))) (q (q (w 0x11e405f813904c2 0x4e4148426190d6 0x624054878b1942 0x982054c86b08f2) (w 0x1cd4446890716fa 0x84c12980a90e62 0x20fc190886b094a 0x149c20688770f32)) (q (w 0x1fc27e8523027e 0x444439886306d2 0x1fe2218313081a 0x2a60cc8d81053d) (w 0x256c3d480c304d5 0x149c2b08877059a 0x4a41038523027e 0x1e6441f835508b2)))))))) (q (q (q (q (q (q (w 0x1fc1ac81470886 0xd8a088c313081a 0xb3434686931226 0x9fa094c22d10ee) (w 0x284c0a4813f8586 0x20740e580e3017a 0x1bc12181290b12 0xc4c3cc883f0222)) (q (w 0x1fc0a388730886 0x230203fc40d06b2 0xb2400080c70e56 0x2f61ed857e8003) (w 0xd241fb806f020d 0x1ad43a288930f1e 0x118c6d785a90e9a 0x1d14449874f0d36))) (q (q (w 0x2ec3d587a31162 0x41e2c987430cde 0x26d45dd80011205 0x14145ce40018b52) (w 0x22343a786050002 0x1d1444985a90cde 0x164c3a188b10f5a 0x153c0158b628003)) (q (w 0xb345ce80c704f2 0x26d432b82671382 0x45b980e11686 0x41c46987ad0b9a) (w 0x2ec3d587a30b52 0x1d14449874f0c0a 0x164c3a188b1111a 0x41e1658b468003)))) (q (q (q (w 0x98c4f2804b1a29 0x54c64e8aaf01fa 0x1d1411386050c5e 0x1d3c3288a2300de) (w 0x1d3c32887468097 0x4460a9884b0b22 0x4a6062826304ed 0x11e023804d01f9)) (q (w 0x22c44878b7103d1 0x62610d8854828f 0x1a1c44988b104d9 0x84e3a787450e86) (w 0x94e2c082971089 0x4240858dcb0971 0x2982095c12b025e 0xa0a097c5310f7a))) (q (q (w 0x39c6a3426182da 0xea417d80e5165a 0x1a6c174825f0352 0x3842073c6050d0e) (w 0x2a3c1a941a98592 0x9ae660850514aa 0x8e45c282e5051d 0x9de1bb81e084db)) (q (w 0x2eac32e83fd19fd 0x1cc43b58e25012a 0x1c6c49587190bf6 0x14c4190825902b2) (w 0xb20acc6cd08ca 0x14f446f402d80e2 0x2df4133428f85da 0x234c50f8ab08523))))) (q (q (q (q (w 0x128445085d5116a 0x1b7c40f42ad8b52 0x3c00d42e990ca 0x2944007c019002a) (w 0x562038a650b5a 0x663ea8471001d 0x5a403d82510419 0x5960b2827e82d3)) (q (w 0x71e0cc8071038d 0x59217bc5f51bd1 0xd4a0b2c2a105b6 0x342c1a942db9c06) (w 0xbde55c82f68627 0x15921a3cd0110dd 0x105466943599c66 0xe160a0886486bb))) (q (q (w 0xe1e09c81350ee1 0x20a1c5c08b001d 0x8845a443918376 0x8862c9874f0c5e) (w 0xf520b4c52502d1 0x2b4051820d06fe 0x94405640a380f6 0x3062106c13300f6)) (q (w 0x2c9c30f437f8706 0x34454e828487ab 0x5c616c817087af 0x16f407c86371881) (w 0x2d740b142d994ae 0xfec575821f042e 0x221439c82cf0c7a 0x1a6c12183010dfe)))) (q (q (q (w 0x1bf43a786510c5e 0x165c3a587370e9a 0x1945758c2082c7 0x1a6c167868c842f) (w 0x7ec2dc421f8e9e 0xb2457d441594de 0x8e416786fe8593 0x2cb41ac80fa884b)) (q (w 0x1ac658435984be 0x1c403983ea886f 0x47408482d087d7 0x114403e807100e6) (w 0xb208ec257184e 0xdf4007801b00fa 0x2f74162835885a3 0x113c00243598446))) (q (q (w 0x4cc168437d82da 0x34009801a8873 0x5e45af400d802e 0xddc574401380de) (w 0xf425840179886 0x2c40b0444384d2 0xe2c05544499382 0x3a1c5c133184e)) (q (w 0x95c613838b0796 0x13cc679864a88e3 0x200c2ec447389ee 0x11d408242f185e2) (w 0x148c2928aad0caa 0x11d46eb4485801a 0x3d41e5808b113e 0xd4a07ac00d0266)))))) (q (q (q (q (q (w 0x124622d83b70c9a 0x23ca25fc10b0755 0x181471944c188c2 0x4cc23844dd8d36) (w 0x1de4271c05d08e3 0x2972272cdf50202 0x1764490876f0422 0x13ae17584610a7e)) (q (w 0x37d408084e30f15 0xec429d8c2289c7 0x2d9c58f44ed88c2 0x13c6380871d0ede) (w 0x344c889b110b1 0xb2c063866489ef 0xbf41808ba109c6 0x1a6c31786fd0f52))) (q (q (w 0x1e4c3b7876d01b6 0x116c2d788eb0e5a 0x181c175854d0822 0x10dc49b441184be) (w 0xc045968ab91ac2 0x1a1c30286b50dfa 0x2cd4388870f0d36 0x1a6c453450184be)) (q (w 0xf2c3c5828b0d6e 0x2ab439f8547005e 0x146427b824d0f52 0xdcc1bb850110b2) (w 0x13b42088ac506d2 0x153443585b310c6 0x2332017c42705d6 0x13ac37584811a16)))) (q (q (q (w 0x2b1421984610762 0x161c017441185d6 0x13ae2c48862805f 0x2e5c12b80f50871) (w 0x361c1e0896881eb 0x161c43144398f16 0xbe01786588a03 0xcae19580630d4d)) (q (w 0x13c435f869b1c2d 0x1962219cac50866 0xc364358863061a 0x160c01788730b0e) (w 0x116c2d78c70805f 0x347a219c3bf0866 0x892278c0710332 0x251c0e784ed018e))) (q (q (w 0x133a112c2cd05d6 0x89432c44cf8db2 0x22f2112c86b10c6 0x251c0e788e9018e) (w 0x89228dc2cd05d6 0x10a421582258b0e 0x12ea017c02f10ee 0x160c01744bb88b2)) (q (w 0x31a4062826a805f 0x4042af84fb009a 0x18a439b89cf147e 0x1a5c489890712ea) (w 0x1a3446786930d2a 0xb3412183bf0806 0xdc42c426b80de 0x10436c84b91446))))) (q (q (q (w 0x40406180c50c3e 0x25d43148bc1142a 0x1a22201c06f07e2 0xc0c4b684af0472) (w 0x100c34a86f904d2 0x146c3d4881d172e 0x10ac2c1886b059a 0x1be225cc427005e)) (q (w 0xec45cb84810806 0x21ac2088ac5103a 0x1ea4213802f0972 0x1a6c317835e8823) (w 0xf445c68b8e89f7 0x1f421988730a3e 0x1ea456b813306d2 0x21ac21384570872))) (w 0x3428084b910ee 0x7a3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,711635269162033205),(1,1026874047126208553),(2,8560081975006121230376),(3,234198726703366148),(4,4868323061667661521313334222291077),(5,41875245939286879331379080837299535996),(6,163),(7,14631420108),(8,436900846270709768),(9,1950125162662068265),(10,1153054010859249824),(11,7464719049925170524632907390885941),(12,77379554494590914330362015),(13,9798992004),(15,1711436586065436741),(18,14062375326232660419236140746580539076198747480197786587250694),(22,53198639737299335484858408),(23,7932640436982947160104),(24,520012603678581085247640590247119049670700),(25,1085469776657268776),(26,111232539107862523746336813),(27,125908846542981),(29,14765719685),(30,4612231012262926204945),(31,59488632148538429675023304766473256964),(34,36573917032342874652811286),(35,153936392781831),(37,933438829881882041356288073748),(40,855785096552194183),(41,8892344033168151609384),(43,222108462866476),(44,557135586046667267725002342535),(45,765084727379687581946692993077),(47,8377397775155182643885397886017577),(49,216057591799814),(52,34087612104721),(54,3578974624214123978769),(56,79723788034088),(57,79723788017704),(58,75325540171817),(63,1031448024290271352),(64,309517050156031036428818808885),(65,1139536065151549495),(67,71938096854073946101915783),(70,1720571877149515823),(73,136903559659574),(74,25636487227),(77,563003286044237884),(78,1878069771338424340),(80,8855482116398015103028),(81,4868332958840008307124918316834952),(82,13209409044479287631951),(83,29059162171),(84,614075690251206363318582181928),(89,15385134050509878108179),(90,32040039488516880866050069),(91,155037179535383),(93,16979533911),(94,15385134050510482628658),(95,12102181084233944932422),(96,118208171499572),(101,10000425012),(103,1134989028707237940),(104,10000310324),(106,945823972857035625859088220222),(107,15237690708907875033158),(114,1396163717401862163),(115,130870131074873391208374319),(118,175929981124653),(119,63478344985926691656131012606640635965),(121,15101263924),(122,72845824380572081010647080),(123,13134568224772871004165),(130,67103315912816914985115793),(131,1441214007326711853),(136,72543813863213859053412393),(137,34088887156744),(138,8191210140077483270286),(139,337600155543001177655257490515148986785912),(140,11806461201007302336534),(142,596749062287482799547981668392),(145,463901001410486280),(148,169328347742227),(149,4503165401215386987793049480888440),(150,990879887072829457),(151,7464233777429512374122667804327980),(152,695760084921420339375214338068),(157,436900845599203336),(158,1720437186975457367),(159,101166076108852),(160,139103657795686),(161,56631359103031),(162,824246153117728854),(163,124829560837006695655596094),(166,562974695184465925),(167,13909308957866978517030),(171,9150233644884560494652),(172,34156065577783193405661188),(173,53332153065480),(174,8302025743848468373649),(175,10773132750418941878276),(176,762659319474213650280250245124),(177,309521583996830006808328699945),(178,1139511322648936488),(179,986376289995882636),(180,9335083928977404993576),(181,90718635196456),(182,125905154768936),(183,125905155432488),(184,125905692426292),(185,33854018585810625662386222),(186,63145591694787865823108953177464127492),(187,1026915284114505769),(188,15975119085003753037832),(189,139104932773974),(192,8892344033167883149352),(195,2535563674273743309077527222624264),(196,274854729018971232707811794950),(197,2535600815799799987878025486499862),(198,10846928735012546469894),(199,72845455315073572302602373),(200,62129319895095),(201,100617059360808),(202,96218475716648),(203,1720563080654151735),(204,100616522227752),(205,127004801294376),(206,14020912673427523215380),(207,55617339755601603964158039),(208,4612194981816908365865),(209,4464589503479815790632),(210,37782843000590586591289390),(211,101717039816745),(212,1387177408666705940),(213,9445746396615620681873),(214,202326246514785),(215,262464748901864310168371920935),(219,15532622435806481874985),(220,62129319977047),(221,139104396026081),(222,60479649800247),(223,101715899654184),(224,5679290112049692235092119580229650),(225,66527634972710),(226,309518863655467947711808315433),(227,55617340003327623834951720),(228,8560118009300832780328),(229,136351858475049),(230,16980582452),(231,68723168157718),(234,463922444504645692),(235,15237402456538739040278),(237,210015110176847),(238,13909353997715435724841),(239,1139543211977138364),(240,33853944789819433645621292),(242,115154353777909426801123369),(243,563017030408970281),(244,1860048775423770686),(245,102266259734690),(254,436899746759098376),(255,105016045478050),(257,8449599685440746815636),(259,1044961020785098792),(260,15054020399805050716164),(261,138554371768461),(262,7674624744819614875688),(265,113945870689156467240919062),(267,89470841220007243649720325),(268,128461577598983638876569647),(270,1216014784571498502),(271,1697925786579083305),(272,1787995576210989076),(273,1261074419808641029),(274,614083243860579406383132803125),(275,3416421),(276,72846599139315178533879943),(277,139104932519988),(278,139103723774005),(280,4501514517374651056198),(281,4612190477664437837865),(285,61146779980861834829728285065610313732),(290,15238055566999353483319),(293,97318524297256),(294,132503030849576),(296,97318390079528),(297,75263896975367770275766325),(299,132503030603816),(300,1612350795918647383),(301,544992185599582249),(302,1860043277261791270),(304,1031425479670136872),(307,26642366473),(308,21475860539),(309,37783101304552712923684905),(310,122112945239815046927032358),(315,33853944789828779494457388),(317,103916265185332),(318,549495786166476847),(319,103366442385460),(320,103366442254388),(321,101166076821556),(322,103365100077108),(323,70126147123818736689381428),(325,180326417072145),(327,210015110357039),(328,1788117075467362313),(329,32040223973969267557703684),(331,563012082740944949),(332,828762947890700311),(333,13909889993692265766967),(334,153934379515921),(336,101717106917416),(337,136901614297140),(338,136901614297128),(339,136901613223976),(340,114858873898860501151326216),(341,136351858475061),(342,63477898210884890385217608871913668652),(343,136351857418281),(344,14899962015),(345,210014103380027),(346,1396149423549374486),(347,16980148276),(348,262462330902642123870004674578),(349,1878034033922203674),(350,7748189987458593565387013698854956),(351,76170443977821176980406325),(352,255045270354460631542750691368),(356,1711436584052023349),(360,539804123302110530565630468136),(361,37480611392548597437677612),(362,102815344263220),(363,68727597342768),(364,732890728431811546300861833237),(365,34156065519223753127968817),(366,16980090932),(368,175925887311889),(370,1819512527802261548),(372,9298194941127789568041),(376,14093857459549747191855),(379,6491138630148956864543875502489604),(383,68726724976688),(386,33853944789827131569438764),(387,589328980125787105439928926342),(390,74961887286720813391945781),(393,32039854985043497319833646),(394,66526963597329),(396,125358017388676),(397,436896996637728790),(404,1860047126156468231),(405,30830781591473529152512006),(406,8892371093253319286929),(407,8117414156583054655601),(409,13023964328121550209060),(410,3456759795133839690623293922477205027643506692),(411,508963389252026409),(415,4612194986215491715130),(416,14020088512500248354869),(419,208924121587765),(420,114860054490519156277485576),(421,191323345518685),(425,1837526928123871308),(427,563009333559517271),(428,53175408141029460405740483465955418132),(429,68725651202101),(430,1860040528415645746),(431,96724396223262311636418566),(432,9150242665829321605160),(433,126041880920606571743379509),(434,4169401057655667466281),(435,1720550987905073199),(440,227055459819542),(442,544997684231782462),(444,126941195970631135958433804),(445,1860055372493676623),(446,72846230033291969760231464),(447,1135039063399112893),(448,1860180166660776015),(450,126458937704550),(451,15100813328),(452,1878069770869030957),(453,72845824349043035328356488),(454,1697919188838514735),(456,1139543211977130039),(459,1153060607860932660),(460,99143871261571439259074609),(462,8449622216636043550926),(463,128452427041132916653998094),(464,63477776516432104289135975947875762220),(465,1612442605139566599),(466,53332153065494),(467,8301953676907440758934),(468,1396149973036736519),(469,7637807818416556556438),(477,124832438024648248009343016),(478,508963389520142377),(482,127008626180150),(488,74961629032303780384448565),(490,886396201584136531232405209092),(491,990895282853027892),(495,136905372803112),(496,103365100068916),(497,136904835899432),(498,66525151658025),(499,1603372183966228548),(501,1080944184649654312),(505,1697919188301643824),(506,66527366406199),(509,1842040974185308206),(510,1540298698364862486),(512,933516806482952131245741875241),(513,8539508527895691633445962391134249),(514,923341288442593425),(517,1612345296145604655),(520,5030569932193860658835798140485685),(522,14020088513051010760749),(523,180326685523973),(524,13909408043659944583255),(526,114860792360273857181597772),(527,129661795582611912733114394),(528,436900846270488598),(529,37222724788103240020365959704943403144),(530,68727597277225),(536,207261163397156),(538,8302021208908934291598),(539,33851730937318615227187209),(540,9150575931650850168926),(541,1697925785841025077),(542,12102523333613012975620),(544,140754468692020),(545,4259877915120670008992854668644928409492095016),(548,65969186995971582951074521176621498372),(549,207265324261398),(551,132506789388328),(554,140754468774093),(556,128108608659496),(558,132506789404712),(563,138546787303478),(568,8892312515667676954664),(569,25636462678),(574,114860939934234693262360653),(578,626470204172367430312216748177),(579,4237626200992595553742750400532104340266172420),(580,13909408048057991045173),(581,115465919339359775612452942),(582,193520556802127),(584,792313665255959400408278278185),(585,1044962115263848503),(586,126038486251281961647005749),(590,25703079977),(593,216060880781411),(595,4381309991438843055628890155687977),(599,21475221545),(600,7748182559818357654923888069771280),(601,139104932995124),(602,139104932864184),(604,7932662967625736495157),(605,1062976521021718568),(607,7637807833260030681238),(608,508960089576169534),(611,544997684231462934),(615,13209129821303128768519),(619,8117540232078148575249),(620,563016480989126709),(621,4612109404625277739030),(622,238047824551956),(623,34156176249234388490338350),(624,563016480049242132),(625,693321384292941576618339794964),(626,693319267824044894035630161940),(627,14906410432164667031569),(628,563003285574238263),(629,136351723749478),(630,56631359037502),(631,1720437186975219771),(632,59848580295409935699730472),(634,196819762864198),(635,76473708761174323391037540),(636,13909408048608216727629),(637,15975357778532782718982),(640,136353871233126),(644,69219305189674169398132838),(649,13429734148748914294828),(650,1711436584387829820),(651,110016271317446433922424869),(653,4612163453319303847989),(656,1585447395251576900),(660,1135039063399170220),(661,871547268268462411506967593038),(662,13503521126143398363182),(666,4612172441276031361046),(672,1031427681042202664),(676,131957436235982),(681,279808000149081970839977861142),(685,15680241429891399680048),(688,136354944974902),(694,1697925785840967733),(695,1720443784515035223),(698,89462429297534701574176774),(703,1878068121400131634),(716,193520556802065),(717,68725785681975),(719,508963389251592212),(720,4612194980714644955184),(721,13909835904867273203791),(731,1697925786579361840),(736,37783396479484438648438844),(738,563010433473847383),(739,4501514521223411400766),(740,8560118003803140194344),(741,270245117452124165),(742,188022797295635),(756,213856219611140),(757,3911142140323983663182),(758,216055242866692),(759,8412548518521824772136),(761,4612194981816908365884),(762,222652312633348),(763,3318039),(764,224851335888900),(765,3514711),(766,15385147558008749203476),(767,12618969110134265290759),(768,68177841971287),(769,3449175),(770,3547445),(771,56628540227591),(773,554003234218762278),(774,3481873),(775,3547409),(776,1751958533056086060),(777,1769972931565568044),(778,14646976032994075500562),(779,9335137992517053178015),(780,3252501),(782,3252503),(783,3173083187703512612868),(784,15385147569556507369540),(785,53332152868912),(788,3449113),(790,3514649),(791,3547417),(793,13577312601636193280037),(794,3350811),(796,3252517),(797,762601289559132622183368818694),(800,3252519),(801,8522940755889350959144),(802,3350823),(804,139103322169365),(805,7181353014),(808,3547433),(809,14499402080404399087634),(811,1783483730447679532),(812,136353871233078),(813,1819512527466643500),(814,1842030525603495980),(815,1751958535203831884),(819,1373656166504710220),(820,1769972933713313868),(821,1806001730732277836),(822,1824016129241759820),(823,227056735150159),(825,65591494578024475350147206),(828,34155659677339483271143432),(829,178676478173188),(830,990895282853240979),(833,53332152868917),(835,3547447),(836,8215247437049426439003903078285356),(837,114859760166774358537576493),(838,175929444237353),(845,3547457),(848,563012082741321798),(849,3318085),(852,3318087),(853,180325276221481),(856,1481746407194722384),(858,3514697),(860,1837518131762454546),(861,224307217989731),(862,1783483732595425356),(863,3318109),(864,9445818456959444689055),(865,1837528577726980174),(867,3173159765939943784452),(869,13577312604388663336997),(870,62129319952471),(872,871547570499917315161912098860),(873,963850593599782998),(876,18790801415),(878,138555177050236),(879,56630687752233),(883,1571814550109012044),(884,7139717697535322627802981325979692),(886,1720555385951739912),(887,101166076035093),(889,7464206540632769634495989434425392),(894,3514721),(895,8120664112),(898,6247244619348885847475056300572676),(900,34156213174253781957345348),(901,34156213174254881468891177),(902,436900847075794964),(905,33854018585813373099032620),(906,309519165296514429026660851734),(907,3449191),(913,77380587588826834210062496),(917,6247244619348885847475057709973510),(919,1842126185061326889),(921,423386198426435604),(923,3481969),(926,1860053722890649650),(927,1117012568181407864),(928,563012082606710825),(936,136904230830134),(939,43985162911752),(940,15101264019),(943,549499634591391785),(946,544968543817842708),(954,210014909112367),(955,14020966716627682312237),(957,8120680508),(963,10920756244804012417032),(967,68727597539398),(970,136903559790678),(982,210015110283311),(983,62871706505694299286470791),(984,33854018585804027250196524),(986,4575283472122811891761),(988,1657393389933207569),(989,7220787912409933663545093641322532),(992,563016477566214180),(993,1612464595372122159),(994,120960776175668),(998,57429880105955486069825671),(1000,66527366266927),(1001,8301967182756440096913),(1005,9445746396616225054880),(1007,463924643528040470),(1009,101166680801332),(1010,12282216572),(1011,1139528365683712054),(1015,1603336999258169389),(1020,67102135271651103913197713),(1021,986391683225870484),(1022,153935319040007),(1024,1013431976446263441),(1026,9445746397716005183648),(1027,279803767248299175874127896582),(1029,1697918088252940326),(1030,66528037290001),(1036,125908847100037),(1040,544982837938790420),(1041,14765162565),(1042,107599010140683813456879657),(1043,103366442131508),(1045,1477242806694608904),(1046,436899746759081992),(1047,1116972980930379896),(1048,262474420308376188456381071364),(1060,16107348102),(1066,262474118076930293647676858374),(1071,1612350795918622807),(1080,4575269962973801226318),(1084,1540287703718486098),(1085,37782510954696409709330492),(1086,16980476092),(1087,16980475965),(1088,180326148710470),(1089,1031448024223162516),(1091,210015110283326),(1092,1026932878448140429),(1093,423386198426435592),(1094,3383639),(1095,3383607),(1097,3416445),(1098,1589839395522650204),(1099,10920963413135516311560),(1100,4612235513113774637133),(1103,8892267487368991350926),(1104,4095641104608263618604),(1105,51682885140499),(1108,1544786353395785750),(1112,3383679),(1113,125908846420020),(1115,16711950532),(1117,111233277801849628905512977),(1121,549499634189058140),(1122,210562987049040),(1123,67076518035516),(1124,1139538264442904628),(1127,508960090515537961),(1129,210015110414430),(1131,1139532216121892960),(1132,218256749289476),(1133,76171182140351087295758389),(1134,77380107905922524700663953),(1135,210015110414398),(1136,762603104460526585018107199494),(1137,1697904892972613687),(1139,210015110283319),(1140,68725785477173),(1141,210013231210558),(1142,8120680496),(1143,563012082741002288),(1144,633901471333126026384050061423),(1146,21475287088),(1147,1720443783642538031),(1148,1387138925356941332),(1149,51682885427241),(1152,63140865363456266475191943953803477038),(1153,32039854985043497118449708),(1154,103366442246196),(1155,3449161),(1156,1603336996103946245),(1158,436896997979619336),(1159,1720437186975481918),(1160,8523251547150365147271),(1161,3416373),(1163,1153060609002676412),(1164,4464589504026753015849),(1165,63140865380790449376629787574810394670),(1166,1711436584253612092),(1167,16980049972),(1170,139103322169492),(1171,3449209),(1172,15101288607),(1173,3383655),(1174,16980312116),(1177,4612194985664729186352),(1178,117659959279639),(1179,1585447395251560456),(1180,175929444237329),(1181,123315045764145496264917068),(1182,1080932088410931287),(1183,32039854985043496782700550),(1185,1391681012522254396),(1186,8120664119),(1188,208915598639164),(1189,208915598770236),(1191,3121463),(1192,170427993702438),(1196,68725651259452),(1201,8486511133005321789481),(1203,43985028694024),(1205,436900846270726152),(1206,1819630178432098345),(1207,126458266435638),(1208,210014103363639),(1209,15385084510913977376818),(1210,3449129),(1212,4612235510914550038588),(1213,4612235510914415722556),(1214,1387141674270367780),(1216,1463728159052120140),(1217,2535563673064669874986708757757996),(1218,139103120875679),(1220,15101255732),(1221,1396182408629723183),(1224,139100905914530),(1226,549492487162134590),(1228,208915598770268),(1229,170427993727014),(1230,210019539492955),(1232,436900847075967036),(1233,8855464076159572877366),(1235,1002834798520928818214163882005),(1236,193521630584924),(1238,563017030878871612),(1239,68726724927536),(1241,1711436586065731629),(1242,14020088513050473570349),(1245,197369115754501),(1246,180325276237865),(1247,1612350795918532659),(1248,218254266122244),(1249,1139537163924217958),(1250,1139533865389334624),(1251,549700692219197857197966221462),(1253,115456917283210310982418476),(1254,1139536064412590180),(1256,66528037576796),(1257,15385147558008749203492),(1258,103915527094324),(1259,16980312211),(1262,1026941673937305652),(1265,227055459819558),(1270,436899746758688776),(1271,125908712800453),(1272,34155733495845922967724040),(1273,279253416017051656),(1275,436900846270316561),(1276,101166748024884),(1277,153935319212039),(1278,2629913),(1279,4169428084752600719382),(1280,563003285842878534),(1281,226506979418206),(1282,99143871261571439259156550),(1283,18790916101),(1285,1396146124611698710),(1287,138555176222774),(1288,175929444196369),(1290,18790817814),(1291,193520556802135),(1292,153935184723973),(1294,12617996332616565530693),(1297,1333121018595975206),(1298,1139543212379906212),(1299,87421241950355),(1301,14020088513050473963580),(1303,138555176222816),(1304,193522435891277),(1305,4501514520122959978537),(1306,100066162040855),(1312,15237506057473788264470),(1313,139103322169540),(1316,72845455265533977341075592),(1318,1139543212245655604),(1319,1657386792661942317),(1320,9445818456959042035872),(1321,1031390842704961553),(1324,1720442134777831503),(1325,62128246087728),(1328,1657386792527913008),(1329,66526292402229),(1331,193520556761167),(1332,37178380095291270349045836),(1333,210014908588079),(1334,71937838568131166416920721),(1335,563017031751532604),(1336,68727597662268),(1337,4021867642411983519822),(1338,140754468741308),(1339,104466222637215),(1340,68727597678654),(1342,626464157218722869561577955476),(1344,1080981565830127687),(1345,17181941812),(1346,125906430500916),(1348,1720441585491435542),(1350,1612349146651090982),(1352,136901479923764),(1353,508963388580306952),(1354,1612349146651205670),(1356,1585328098239971391),(1359,68727597793340),(1361,9298194909241214246999),(1363,436899746758705172),(1364,202317723689001),(1366,139102919516319),(1370,262472608100405040758483435564),(1372,170428463505427),(1374,31133566403654604560826376),(1375,1711436585126076507),(1377,1603350193599430733),(1378,4575269962973801201740),(1380,17181941948),(1381,7674638256168252850309),(1382,125358822293636),(1383,162730942472228),(1384,138546787434582),(1391,1657454962584436816),(1393,202317723689040),(1394,68628656840651636662133108715886927942),(1395,8121065517),(1396,96718235010765885526343733),(1397,1333091880732368901),(1398,1589822349669490710),(1399,68725987008567),(1400,208924121587772),(1401,1711436585461653564),(1404,208915598762076),(1406,68727597793372),(1407,1711436585461653596),(1408,9150553421901131186296),(1412,1720545485649223727),(1414,234199826416320516),(1415,6247675436386975157466415852011540),(1416,1333121018260430853),(1417,812187196989062725698027372621),(1418,195720251220004),(1419,138552894521398),(1422,688378080897308045903734677522),(1423,13209454080476299665487),(1425,1220660),(1426,208915598639163),(1429,544994935452770340),(1430,1396172513025081391),(1431,1783483733065326668),(1432,8120336392),(1433,8120352776),(1434,1603340847884836932),(1435,1603336998922854436),(1436,8120623111),(1437,37480832969669508069965873),(1438,2531968509808861649259167685872597715696934309228620136492),(1440,210013029621815),(1441,25636356155),(1444,8120352788),(1446,1720443784716410974),(1448,1720568579890094159),(1451,8120565807),(1452,563003285909987388),(1455,8120508436),(1457,66525822746632),(1465,188022595969046),(1466,1720442134375030846),(1468,14698610836),(1470,188023401275411),(1471,1396149423549374502),(1472,4888652519338559649412119413268620),(1473,139102919524548),(1474,1819512527466668073),(1475,1824016129711661132),(1478,72845455265533977341075596),(1480,51509735027116656698627264127892078596),(1483,12282224787),(1484,188023401308247),(1486,1711436586065690677),(1487,76472675441733133778714769),(1489,123709488234655),(1490,1139543212715417820),(1491,1153060609002873052),(1492,7748813969080774874793317218312214),(1493,224855966539780),(1494,37782510954696409709248534),(1495,1387137825576951828),(1497,66528037576798),(1504,153935184994309),(1505,4501514520122020519983),(1506,508963388580560913),(1508,62128246087688),(1509,77380587593332631518183569),(1510,13578406981846893895725),(1511,68727597809726),(1516,4169401036213244305413),(1517,1261055727171174407),(1518,1387141674270367764),(1519,170427993702422),(1523,68009715161149554038136982),(1527,2924897),(1528,139104932864148),(1529,72846488539946319787450513),(1530,279256165937201174),(1532,1139543212447015076),(1534,170427993726998),(1537,18790662161),(1541,563016481458937918),(1542,1612349146651205719),(1543,175925887426608),(1545,8302034751047790600351),(1546,170430141227061),(1547,202317723713553),(1551,1657386792661942313),(1554,10846928735012546469897),(1555,8892253978219376681096),(1557,170435509936178),(1559,262474118076966323544475885574),(1562,62129319895057),(1565,66526963794000),(1571,886453927976544622506294968326),(1572,4612231016111485501508),(1576,4464535452035601326102),(1580,15385147558008279416877),(1583,1117010363385913439),(1584,1026941675010949252),(1585,1441220607819104301),(1586,508960090381402120),(1588,1657386790648406055),(1592,4501514517374382620752),(1594,210014103625815),(1596,14093857468346309992470),(1597,32040039493016630860300332),(1598,15237452002731642806327),(1599,193520556818509),(1600,208915598639157),(1601,16710942774),(1602,30829305680793252013326340),(1605,13208377720165559361615),(1609,262460819745340580137078677510),(1610,1720435536634175550),(1616,3911142140323983638604),(1617,1697924137312157775),(1618,123625283092460846325055492),(1625,1031445275578318996),(1627,1657386792527724585),(1629,1720443784716410942),(1630,1333121018059104264),(1637,1477237308465479748),(1638,1117015867655897236),(1640,1787976885586771972),(1643,210015110160455),(1648,1711436586065633325),(1652,139103322169477),(1655,25300549680),(1656,544992185599803414),(1657,210014909087799),(1660,93695846661227923003334678),(1664,208915598762037),(1666,10773132750418941878293),(1668,208915598770235),(1670,1860043277261791294),(1672,37782842978067640652111918),(1674,6003845798770920023015486570676228),(1677,1387137825308483604),(1681,1139536064882180192),(1687,6308945927),(1693,13577312605486631723077),(1695,7231862348606625349765),(1700,1819512527668027438),(1703,1603338098971279396),(1704,68727597416507),(1705,13134644792563807584292),(1706,53199193144132843315757192),(1710,860288145685758111),(1713,8264965591174996852832),(1715,1720442135448633391),(1718,1477231810236153864),(1719,131956898398262),(1721,1000371018179327175831755505717),(1723,76473450434700800018735264),(1727,9150409306713055330424),(1730,139104932864188),(1731,136349106503689),(1732,9150598490336890331256),(1734,9150598493085333971064),(1736,1139543212245655772),(1739,14094969864054763257903),(1740,8560329648241446993975),(1745,62126567899153),(1748,1044962114592628775),(1749,32039855025576994484183044),(1753,9297983259302731743356),(1756,62129319927895),(1758,224853684822022),(1759,175929444237357),(1760,1153060607593136290),(1761,3468379732013882720276),(1768,1261055728110870548),(1769,122105418752059091603234853),(1770,115456917242673516021121068),(1773,32038784961280735921094660),(1775,52894415723250505335914540),(1776,153937466695687),(1777,436900846270488596),(1779,61147003104704681321083656176239214633),(1780,14906410425567597281333),(1782,1153060607928680610),(1786,18790645777),(1788,1819630178432057388),(1789,13577312605485356417069),(1790,633900261816956547207403921528),(1795,170434436194357),(1803,1819630178902294581),(1805,6004321182253595136336352428212229),(1809,96718235010741691102576644),(1812,15238055566997742870583),(1815,125358352932996),(1817,1441321209106374676),(1822,1603336999258103813),(1827,1153060609002873057),(1832,1333121018059104261),(1835,1477237308465381417),(1837,66526963753015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c1d6805500e9 0x93c04883cb0a8e 0x2ab45cf8cb3006e 0x22c44ce4037801a) (w 0x6c3128085022a 0x34c06681011602 0x2af440e40758186 0x76442c810502a6)) (q (w 0xfb45cf80370612 0xedc2084037801a 0xdc06180751bc6 0x109c21c833710e6) (w 0xf443d4806f10ee 0x1d601784b90a02 0x30c03680370f15 0x1aac35b862f0202))) (q (q (w 0xc34562887306e6 0x1d422d847b08c2 0x109c03783d10f52 0x12e443b886b005e) (w 0xbe2c185010986 0x51a01bc1411089 0x1b6175888f1c0e 0x28a03ac2df02d1)) (q (w 0x4241f5801b0072 0x4cc5cf8121005a 0x1ec12882df03b2 0x27f4170402d801a) (w 0xf3c0074039853a 0x46c00a40918792 0x5649281df0bbe 0x1b417586911bd1)))) (q (q (q (w 0x161c431858b103a 0x541a588730d7e 0x2134203886b0b66 0x1cfa051c583005e) (w 0x2e8c1e683c70562 0xbc42687a908de 0x125432c40cd8b06 0x23743c589390d26)) (q (w 0x16a406688730bc6 0xbc4268407084e 0x160c0518877059a 0x1b046bb800e805f) (w 0x28e2ef846f026a 0x3552066c3c113ed 0x14c42e340d38496 0xc7c192893e822b))) (q (q (w 0xae01583108243 0x5061d888c514b1 0x4ee3c58d870275 0x51e234846d0739) (w 0x3a0a9c94317b9 0x27b20b4c451087e 0x77e3c58d870782 0x19c2fa82e51bd1)) (q (w 0x137408087fd01b6 0x18bc34d83bf154e 0xbda06dc9a90e02 0x9461758bfd01be) (w 0x1c0434d8687018e 0x213443980db1352 0x370206dc02f10d6 0x41423a82d10496))))) (q (q (q (q (w 0x4cc2298aad005a 0x320443b402d801a 0x17d405787a9005a 0x1a6c4358e170bce) (w 0x26a437b88930e02 0x19c017884d10e6 0x77c55381010086 0xefc4d487010c5e)) (q (w 0x2be017884d10e6 0x18407f804d18c9 0x2bc06380c51c46 0x1c0434d862f103a) (w 0x21ac42688731352 0xc4a057c0db005e 0x120c2468211076e 0x266c47582fd11ea))) (q (q (w 0x223c45886990e02 0xbac312862d0c5e 0x1bf41db848281b7 0x268446c8699165e) (w 0x4161758bf505fa 0x116c1db8ddf173d 0x11fc241848d0f16 0xa76006886b0b32)) (q (w 0x266c58480df0669 0x1a1c45888f517fa 0xa7438086f50d36 0x31408282cb058a) (w 0x2ab427180c3018e 0x36c1ad887708a6 0x97c435802f0f52 0x2ab407a42d1909a)))) (q (q (q (w 0x116c2308ab481eb 0x25ec17682e709ba 0x16a44ac876112f2 0x3d443b82cd1292) (w 0x21ac01781df0f52 0x300c363834283bf 0x1c0437c862f120e 0x1e2c6c385990782)) (q (w 0x208c40e83f101ea 0xedc11240f588a6 0x16a44bc897b08b6 0x1ea407a8877059a) (w 0x77c06180c7018a 0xb4440e884d005e 0xec424840af815e 0x1a6438080f58906))) (q (q (w 0x1c34080862d0c5e 0x2134435802f00de 0x1bf414e41df815e 0xd7c16582c50d32) (w 0x97c06d810513f6 0x3d423f40db90d6 0x2e5c20186950df2 0xbc22980db103a)) (q (w 0x1a6c24840db90d6 0x25ec4bc87610762 0x21dc16685a91292 0x1ea4435802f01b6) (w 0x77c06180c7018a 0x7aa057c0af109a 0x344c840db801a 0x41600689d481eb)))))) (q (q (q (q (q (w 0x27e20efc00d0ce5 0x346ae41eb801a 0xa7600689c6844b 0x3702168c00d1bd9) (w 0x3453e42df801a 0xbde00687f885cb 0x7fa186c00d173d 0x3409541ff801a)) (q (w 0x3600680328257 0x21fa019c5a902a5 0x200417e83af15be 0x1a443988a110f16) (w 0xbac431853100da 0x51c2c5881d0b0e 0x2bc2268873080e 0x38bc5d187a8828f))) (q (q (w 0x51c0578ce91486 0x30c019881c828f 0xb3401783e90b16 0x21dc0578447080e) (w 0x2ba019c147005f 0xbe019802f002a 0xce0bf808d0369 0x240a017c583005d)) (q (w 0x8cc43240af88b6 0x24a44f74147902a 0x14c44958ae482a7 0x1ac4440417f8642) (w 0x1c220dac37706da 0x8c2119c37306da 0x8c62d4832708ca 0x10b2085c10b01b5)))) (q (q (q (w 0x6d420984650dce 0x21ac0dc83210d9a 0x8ca189c531107e 0xc4c431423386ee) (w 0xbc41f8877045a 0x6d42098ca08627 0x14c40dc83210d9a 0xbc41f886b10c6)) (q (w 0x1a1c60a8560836b 0xddc5ce831f8ec2 0x21ac209845f1942 0xc9e017883f0b52) (w 0x20fc193859b0ac1 0x21cc18981b5005e 0x15f44de863a836b 0xe7c1ff83f90092))) (q (q (w 0xbc41f831d0766 0x180c48389b31456 0x1d9c3b4876b1126 0x14dc232805b11a6) (w 0xc4c16685a9036a 0xbc41f887310d6 0xc5c0b78d3e8093 0xfac0788d7f1092)) (q (w 0x1d417b405b972e 0x2f143c5805b80b6 0x115c298809505b6 0x11943d48191103a) (w 0x8b443188730d9a 0x21ac017883f10ee 0x241c02d80be80eb 0x115c19080750ed2))))) (q (q (q (q (w 0x1b343d48191103a 0x21dc116886310e6 0x191a03ac02f107e 0x7b444b82f701ae) (w 0x1e2c39a812f14c2 0x1bc1218a93036e 0x119422b83210a62 0x1b343d48191103a)) (q (w 0x20fc43b822d10c6 0x21644398075005e 0x1cc469d8cca80eb 0xee438d892b0d6a) (w 0x207422b805a817f 0x1e2c36687a90322 0x21cc1168863186a 0x1cd202dc02f107e))) (q (q (w 0x35e1218c1f036e 0x216403a83b900b6 0x21dc11688630a62 0x16e017883f10e6) (w 0x16c60689bb02b1 0x218c298886b0642 0xbc41f8877045a 0x8b44318db910e6)) (q (w 0xbc41f887310ee 0xb3418f894880b7 0x324a03ac02f107e 0x2a342bd82af006a) (w 0x217c0bf80950652 0x21ac03a88630a62 0x1cdc495860510e6 0x1d5445883670eba)))) (q (q (q (w 0x1a1c60a881d0d36 0xb3402489490ec2 0xd6017883f00b6 0x370a024c07f1105) (w 0x34bc1d283531b7a 0xeac043810a80b7 0x227c5658d7f105e 0x37f203ac3cb0116)) (q (w 0x2fe203fc355078e 0x8bc14f8229037e 0x6c17a8193011e 0x113c40c84f71afe) (w 0x21e22989d7094a 0x2b461388891705 0x4cc1d783610716 0x2164250813b0582))) (q (q (w 0x275c41f8321010e 0xbcc53b4087903a 0x21c126800d01ea 0x20fc0a1845f103a) (w 0x4c450c400d90ee 0x16c5d58dbd00ce 0x504697842b06a6 0xb342d4845f16b2)) (q (w 0x1742388d86810f 0x3d61b08470815b 0x34043ca01010d 0x2134207803510d6) (w 0xbc41f88630642 0x2bbc2b0400d8f52 0xbc41f822d10ee 0x2eb4215805a8217))))))) (q (q (q (q (q (q (w 0x20fc435881d01c6 0x16e01782cd0136 0x36426810b0019 0x21c41a98dbd0e19) (w 0x13ec370410b876e 0x25ac06e810b1732 0xc8422f8d2f1116 0x218c085c06f02b6)) (q (w 0x20fc4358877045a 0x4c6006884d005e 0xb3443584a70389 0xbc41f840f109a) (w 0x3401a854d0262 0x317c426415990c6 0x244400d416f805e 0x109c17188191afe))) (q (q (w 0xbc41f8b5911d2 0x5bc02d8b97059a 0x21ac2538859055e 0x56441f840f059a) (w 0xbc426800d0262 0x261439f400d8f52 0x147c5d2405b9b1a 0x177c222807f00b6)) (q (w 0x1ea443b8035001a 0x1fe07181ce80b7 0x16c017883f103a 0x1b0c0fa865c8263) (w 0xbd45f341598606 0x256436189ac82df 0x5bc14e81ed00ae 0xd4c1b482b10e7e)))) (q (q (q (w 0x3640708bab0bea 0x40407f8a19018a 0x3409a82cd10d6 0x16c2d484570262) (w 0xbc41f846508c6 0x9a41b3815881c3 0x22c434c89490b76 0x189c312862d1126)) (q (w 0x21ac2d4846501c2 0x16c166802f107e 0x29246bf829c81c3 0x361c0c083d3041a) (w 0xd409880e100ba 0x4c6006813508ae 0xd45cb82b101e9 0x4c609887a881eb))) (q (q (w 0x16a44a48a730b75 0x4c403780e082b3 0x238413b40e18f52 0x17f404e86991c66) (w 0x404313862d1226 0xe4c10e4131859a 0x18344698099013e 0x8f434886971162)) (q (w 0xb9c176865b09ce 0x363204cc5a9118e 0x2643c580f5023a 0x196c0f682bf00ee) (w 0x18c2fa8609088e 0x4c406180c7018a 0x34bc46382ed05ce 0x16cc01a854d10d6))))) (q (q (q (q (w 0x16a40068135059a 0x16c070859b103a 0x60203bc02f107e 0x2660758d7f06c2) (w 0x14b203bc0770f51 0x10bc4698e57069e 0x22c4483831113a6 0x1a540f3814b0a22)) (q (w 0x15c4d786910d26 0x1a943758b8512da 0x18c6de85f50e4e 0xb9c09880c7018a) (w 0xb3469788c705da 0x153441f886b0b52 0x3423c802f006a 0x1de03b80e100b6))) (q (q (w 0x83404c846b05ed 0x166c3d4881d08e2 0x38402d802f107e 0x361c1e9806f00ba) (w 0x3601a800d00ee 0xc3201ac7b11185 0x42400d405b88a6 0x2104551887480ef)) (q (w 0x64440840998b02 0x3860a885ca813f 0x14c409e8de714c1 0x4f40ac40eb8486) (w 0x6dc3ad876914b6 0x4260bd884081eb 0x385c2e68a070be9 0x1bd434d862f111a)))) (q (q (q (w 0x117c69784810e02 0x160442e8131877e 0x5be2c0884502a3 0x5bc0dc8585013d) (w 0xb7c1258004813f 0x27c084416f87c6 0x17b204fc02f001a 0x18fc66583dd0046)) (q (w 0x22341dd890710f2 0x120402186f50df2 0x8e1df832112d6 0x2182021c52b08fd) (w 0x206a0bdc5810286 0x212c0bd81818b0a 0x3404f802f0212 0x29d408d8722813f))) (q (q (w 0x12dc1f5816e82f7 0x127c22a88b707b2 0x46c0ca85c30fb6 0x11340bd8d8505a2) (w 0x212420689d70bba 0x16140d3411b97e2 0x27c36e811b096a 0x7c4c0409f801a)) (q (w 0x16a46658557140a 0x119423183210a62 0x1cc435687550d9a 0x8e01189fe8237) (w 0x20dc04f82970125 0x5be017800d0b02 0x5ba0bdc0f10035 0x54400641a788be)))))) (q (q (q (q (q (w 0x38c011415182de 0x5bc0d3815113fe 0x5fc3aa81588047 0x2044152846308ca) (w 0x211c04f82cd04a6 0x8c422802f1066 0x2114366800d0b02 0x8c419800d0b02)) (q (w 0x2a040434023805e 0x16044308867013e 0x212c017883d001a 0x1d8428a40238046) (w 0x90c2cf826b02f2 0x20e404f806f059a 0xbc0068581106e 0xd9433c88ce82a3))) (q (q (w 0x54404f806f059a 0x1d0407a41518046 0x211442382cd0486 0x54401788330b02) (w 0x3d6006809f0046 0x54621583b703f9 0x56c445842b1b55 0xb3404d80e110f6)) (q (w 0x27c540806f08be 0x342c0886110ce 0x3d4425802f107a 0x10ac4c140238046) (w 0xbc14b88368137 0x38604f800d0b02 0x119460a894f02b1 0x160442e859b08c6)))) (q (q (q (w 0x38414b82cd08f2 0x38604f800d0046 0x3d6006802f0125 0xa3c04a8a4f1925) (w 0x22c4194873709a2 0x56408d875d1256 0x119423185310642 0x161440b411b8d9a)) (q (w 0x115c24b83af0236 0x11e461a86cd070e 0x111c16680f51906 0x34011840d01c2) (w 0x10d428440f5813e 0x135c3c1815d010a 0x206400d87a101e2 0x1d64223881510a2))) (q (q (w 0x342c08023081a 0x27c3a082cd01c2 0xebc06b40e181ea 0x14c43668457092e) (w 0x111c26b838701af 0x3843a082cd081a 0x3d4011809f02de 0x1fc0c04023801a)) (q (w 0x34011802f107a 0x10ac1ad4023813e 0x11840a0409f8a36 0x42404f809281c3) (w 0x27e006802f1072 0xbac24a869305f9 0x20cc2068585101e 0x42416685a9013e))))) (q (q (q (q (w 0x6204fc02f001a 0x111c00cc49914a2 0x151c1e5830681e3 0x11c4007808900e2) (w 0x95c5e5898505be 0x1dfc22b8a2f08a6 0x300c1ff807f0f3a 0x8c1ef802f0642)) (q (w 0x1604422862d01c6 0x17ec343876f032e 0x3404f8c150d0a 0x404719843681eb) (w 0x1a4431286710602 0x1da08dc45f1a1a 0x108c093807300e2 0x4cc044811b05c6))) (q (q (w 0x228c06c89350ef2 0x15340178733019a 0x160440a832108be 0x83c04f8811001a) (w 0xc0a03bc023049a 0x97434887070fde 0x2e9c40940cd8942 0x6340ea8057019a)) (q (w 0x18c2fa863f1a92 0x83c03b80c7018a 0x8c697845305be 0x3440b8581102a) (w 0x207c04f881108be 0x117c040407781ea 0x205c2c08815013e 0x204403b82cd001a)))) (q (q (q (w 0x391c041407781ea 0x19fa017c023005e 0xb3460a85a9092a 0x28bc04f800d081a) (w 0x1dc23c800d005e 0x111c09a8018805f 0xbc00cc40d0f2e 0x1614006802300ee)) (q (w 0x1a0c517402f801a 0x1fc40a4077903e 0xbc2ed80770b02 0x206006809f0046) (w 0x2044043c321010d 0x178403b807f102e 0x27c011802f0bb6 0x342c28081001a))) (q (q (w 0x1de20680f0805f 0x205440b80870215 0xdc0a3407f8d06 0xbc03f80230a9a) (w 0xde0068581013e 0x204400cc5e10031 0x1fc01b86df0046 0x3404f802f0b02)) (q (w 0xbe09a80768047 0x147403d8b810ad1 0x8a01bc1d904aa 0x1da006c00d0b0a) (w 0x17840174023826e 0x1de027843c805f 0x215203fc9450019 0x11cc47a8b090752)))))))) (q (q (q (q (q (q (q (w 0x1a6c34182eb1336 0x1d0c458874f0d0e 0xb2c162800d0b26 0x106c379407f80fe) (w 0x1dd44c582f118d2 0x41c17e82c510aa 0xbac60a899b0752 0x1a6c03f884b108e)) (q (w 0x1d0c458874f0d0e 0x342c9874b0e6e 0x17d46a4894480ff 0x31c06280818c0e) (w 0x97c0d68359165a 0x181431786870d36 0x164c3a587370e9e 0x7e43654087801a))) (q (q (w 0x9d401380c51722 0x37ea04fc25f12fa 0x2b2442740cd83e2 0x27c16182970bce) (w 0x211c298821912e2 0x97c2c680871096 0x24ac3a786050d0e 0x1d2c39b87431162)) (q (w 0x1fe006807f0b26 0x21e29b84610ba5 0x2ba423086a91625 0x27440988bb31c2e) (w 0x1ad43a7869b077e 0x3c600685930e9a 0x3c407acd6f10c1 0x164c3a58737035a)))) (q (q (q (w 0x2eca078c07f001a 0x1a6c29889d1002e 0x163c3a587370e9e 0x162c41e4017801a) (w 0x5c40d88750176 0x6b43a288930682 0x342c7874b0e6e 0xb65cb802c802f)) (q (w 0x5e03f801701e1 0x3c600b807f0789 0x2112016c02d1389 0x1dfa078c01701e2) (w 0x1cdc2988c17005a 0x212c3ce858f0e96 0x13e4217402d801a 0x25242d48b4d123a))) (q (q (w 0x1afc016884f059a 0x1d3c34d88471c2e 0x1d0c45887451126 0x212c298800d0b1e) (w 0x5c40880f10bce 0x5e03f800d0b1a 0x24dc22d84611589 0x1bf435a8bb31352)) (q (w 0x1bc00685950e9a 0x136026832a805b 0xfb418483e50a42 0x2d7c50a80c308a6) (w 0x1bf435a874f0c5e 0x3405d85950e9a 0xc5c138836280ff 0x10436c801b0366))))) (q (q (q (q (w 0x19443a283f10c3e 0x18bc5e0806f0c0a 0x2d7c06285950e9e 0xd0443a40f1801a) (w 0x1d3c009824300fe 0x1cdc0d687451126 0x3400b85950e96 0x1cdc0d6802c80ff)) (q (w 0xb600685950e96 0xb4083c4d90019 0x16543a58737035a 0x187a016c00d002e) (w 0xfb418483e5064a 0x2d7c50a80c3018a 0x16543a7862f1782 0x2ec229800d1232))) (q (q (w 0x16543a58737035a 0x6b4244410b801a 0x342ca874b0e6e 0x1fc016810b10ea) (w 0xe3c026402d802e 0xfb418483e50d56 0x2d7c59980c308a6 0x1bc2ca874d0d6a)) (q (w 0x5c026c00d0176 0x170a03fc02d109e 0x342c684850bce 0x294c3bf879d08a6) (w 0x44442189c51022 0x1fc00688471232 0x5c016884b109e 0x1e745cb80f080ff)))) (q (q (q (w 0x2d7c06284871086 0x19443178bc1108e 0x18140378b331126 0x16543a282270e9e) (w 0x2f2078c811001a 0x345435d835304de 0x20cc3378de10e5e 0x314243856d01e2)) (q (w 0x1d0c5e08b5f1666 0x1d3c30286510c5e 0x224c2d48349044e 0x1d3435a806f0e8a) (w 0x2f600688470b2a 0x3c6006856d0b29 0x1a8c2fa80770365 0xb24537865b04e2))) (q (q (w 0x1d14449874f0ca2 0x342ca874d0d6a 0x8d43c38d6680ef 0x2f605e884a8217) (w 0x48465081db1379 0x2d7c06280770826 0x22c43a7862f1782 0x16543a686b50e86)) (q (w 0x2d342d4800d00de 0xd2408580bd104a 0x211c03f85a9136a 0x1944037802d1096) (w 0x1d1444982270e9e 0x1d3435a87431162 0x5e00680170b2a 0x25ba016c9c310c9)))))) (q (q (q (q (q (w 0x88c12840778b0e 0x1a6c03b807f801a 0x163c3a7862f0d0e 0x1ebc00740bd801a) (w 0x13c421a83310122 0x364161832f010a 0x1d3c31780fb1042 0x21609a800d0b1e)) (q (w 0x34c02080790da5 0x31c062830d0bea 0x2e5c1f580850186 0x4b43be807f101e) (w 0x1a6c70b879b026a 0x163c3a7862f0d0e 0x210441b8445001a 0x4a042c017017a))) (q (q (w 0x11cc042874f0486 0x342c787431162 0x335c36188d28027 0x1a8c1cc85510cba) (w 0xb5c134836714e2 0x1a6c1668d73173a 0x1ad43a188b10e9e 0x224c2d489b50e9a)) (q (w 0x216006858f0e8a 0x4c2d983470026 0x342c787451126 0x98c54a84488027) (w 0x19041108267031a 0x19c15986570c72 0x40407d882100c2 0x24ac3a786050c5e)))) (q (q (q (w 0x342c787431162 0x1b423340bd8a62 0x1d0c05e80c3124a 0x1b6203800d0b1e) (w 0x27c410864908cd 0x1a1c03681d3019a 0x1d2c39b874f0c0a 0x1b6298800d0b1e)) (q (w 0xecc1dc8a69121d 0x22c41c682ed0eea 0x11e4036809f8e86 0x1c12036c00d0b1e) (w 0x18bc080806100ce 0x18cc13c40d38c0a 0x1f4c2a4410b975e 0xbd40c98a6d01b2))) (q (q (w 0x99c18680ff0496 0x2f432b80c3018a 0x27c261874f0c5e 0x113400684790b1e) (w 0x2f40668dbe817b 0x305c3cd880f0efa 0x1b4420807f012a 0x18bc343869b002e)) (q (w 0x1d2c39b88b10e9e 0x14c4006858f0e86 0x6bc266406d8026 0x334085407f8996) (w 0x1b6042806c817b 0x336192818509a1 0x145a05ec5310179 0x90c60f8a610772))))) (q (q (q (q (w 0x17dc39280e90252 0x1cac159865b0cba 0x181431780fd017a 0x1d2c39b88b10e9e) (w 0x14c4066891900de 0x163c04f87431256 0x2b3a074c00d08f2 0x17d412180951ba6)) (q (w 0x27c07480c7018a 0x22c43a7865108f2 0x1d0c4958531019a 0x4c00b800d0b1e) (w 0x2e8c3d1401380da 0x4c41c8ae3075e 0x163c3a58737002e 0x162440f4013801a))) (q (q (w 0x2ec1f8802d14c6 0x27e006801300db 0x3363208e1b1381 0x1dd415980eb1925) (w 0xca42bd85730eca 0x19bc42f80bd151a 0x27c1fa853104b2 0x24ac3a786050c02)) (q (w 0x1d2c39b87431162 0x2f600680130b1e 0x31d4133854f16c5 0x1afc32b802b085e) (w 0x1a6c6b983670d46 0xb343a188b10e9e 0x163c3a288931a02 0x141427f8507001a)))) (q (q (q (w 0x138413a827904c6 0x1d1423c82cd013a 0x163c3a786050352 0xd4420e402b801a) (w 0xac05e40e9869a 0x822015c013002e 0xca45208dbd01f2 0x27c190853104b2)) (q (w 0x1d3435a87431256 0x31c00680130b1e 0x33441a2409f8056 0x17a205ec2930d7a) (w 0x1b943c2832f0082 0x3a41e184270586 0x2145718af915e2 0x1cdc3a288930002))) (q (q (w 0x314063858f0e96 0x5c23c800d0b66 0x6009802b013e 0x204a009c67b0879) (w 0x4a015c8150976 0x161c430401381f2 0xd9c58740418002 0x13f40a484bb10ae)) (q (w 0x1a6c430809d04f2 0x1d143a786050c5e 0x219c2c987431162 0x3405d8875059a) (w 0x215c2548344810b 0xff403084bb173a 0x4d40e08c8511b6 0x1e9c50580e70292))))))) (q (q (q (q (q (q (w 0x1a1c43080e30f82 0x1d14449874f0c5e 0x1d3435a8743111a 0x2ec43a82cd0b26) (w 0x31c0618867088e 0x20f40068085018a 0x3d400b80010082 0x1c9420040858002)) (q (w 0x17fc02f8dbd0592 0x181431786871ba2 0x22343a288930e9e 0x17e00685930e86) (w 0x144c06e80cd0e41 0x27407e804b06ee 0x1d145ed84e11a36 0x1d3c30286510c5e))) (q (q (w 0x17c037800d0b26 0x15c1bb89a68097 0x10ec53882a91296 0x1d14449874f0ca2) (w 0x342c98743111a 0x214037804b059a 0x10441e80bb10ea 0x219c006801708f2)) (q (w 0x2445d140418002 0x37d43c487a7155a 0x18bc00b883d0c92 0x4006858f0e9e) (w 0x11bc09a88048097 0xb3453887a7084e 0x20f402588750bc6 0x3400080170b1a)))) (q (q (q (w 0x240c2058bce8097 0x2e643c7819d1142 0xc84495888d06f6 0xab202fc00d0352) (w 0x2f42be82c918b2 0x31c1488ca51942 0x1e3c02f86bd06a6 0x1d3c302837b1732)) (q (w 0x22c449587451126 0x2df4190874d0d6a 0x342c78743111a 0x11e402580bb10ea) (w 0x1040008867002e 0x68c4224001801a 0x18bc6fa4017801a 0x12e0d1877e8083))) (q (q (w 0x12c12b8c2b0391 0x1a1c47c81490082 0x342cb874f0c0a 0x3212020c45d04be) (w 0x254459c88f51612 0x22c43a786870d36 0x97c00685970e86 0x2ab408e800e8097)) (q (w 0x31c062804a810b 0x163400b82ab0082 0x139200bc00d0002 0x1d3c3178797155a) (w 0x4cc19680848083 0xc2418a87790f2e 0x104061845307da 0x2044407881f102a))))) (q (q (q (q (w 0x342cb8001002e 0x1061c88840802f 0x5c02085870709 0x2ab4051404b8002) (w 0x203c00a881e810b 0x5600080170096 0xd1200bc28900ed 0x52025c0ff0d8e)) (q (w 0x16240164017802e 0x11cc0068015002e 0x342cb87431162 0x211200ac00d00da) (w 0x13400a4017870a 0x56006806d15a2 0x2cbc245404d81e2 0x162c419406d8e52))) (q (q (w 0x13403b880e813b 0x23840238344809b 0x78413184a904ce 0x67413a82790cae) (w 0x1d3435a86050c5e 0x22c43a7869b06ce 0x16a45ce83770e86 0x29c42c987451126)) (q (w 0x20da023c00d059a 0x1342c580778b12 0x13cc2b78846809b 0x18140d48046813f) (w 0x269c34580568147 0x1a6c21d82e7008e 0x1d0c446874f0c0a 0xb3453883771a02)))) (q (q (q (w 0x1d1444985a9173a 0x3404083800d0b26 0x164c3a28893009a 0x5400680010a9a) (w 0xb141108656802b 0x86447c8bdd03ee 0x1814343874b04be 0x1d0c45884731256)) (q (w 0x11e006858f0e9e 0x128454a897311d9 0x18e433181610492 0x3432b86131926) (w 0x2360468b56809b 0x2e402640bd801a 0x34c30f82c504c6 0x37d423986050e8a))) (q (q (w 0x137431780fb008e 0x2cc403380610e9e 0x1d0c49588b1017a 0x42a6800d0b1e) (w 0x97c0404047802a 0x22c405e80c5018e 0x342c787431256 0xfc3518310809b)) (q (w 0xb9c02b89370096 0x18bc37f877b086e 0x1d3437e86b50e9e 0x24ac05e80c5018e) (w 0x1d0c4588473009a 0x10f2025c00d0b1e 0x17d413383250746 0x3524033c6570d46)))))) (q (q (q (q (q (w 0x1d3c317804b058a 0x31c239874d0d6a 0x24ac45880bd018a 0x12e006858f0e86) (w 0x311c266833d1531 0x184031863f031a 0x1d3437e87431256 0x3fa030c00d0b1e)) (q (w 0x9cc2bd806107aa 0xb2c07686ff03de 0x18bc34d804d0096 0x31c239874f0c0a) (w 0x24ac45880bd018a 0x12e006858f0e86 0xbac1d48ddb05f9 0x314063825f0432))) (q (q (w 0x17d4192843c809b 0x10dc01f80618d46 0xc0c17682e700ae 0x1d3c317869b05fa) (w 0x1d3435a87431256 0x31c006803f8b1e 0x19c32d4081818a 0x1d0c495874f0c5e)) (q (w 0x19e2c7874d0d6a 0x1d0c458892b011a 0x236162800d0b1e 0x1d0c45884730102) (w 0x314063800d0b1e 0xde420f81208103 0x133419d833d0ba2 0xd2c6128c470206)))) (q (q (q (w 0x1bac31f863101fe 0x36f403189c10c3e 0x1d3c31789270e9a 0x342c787431256) (w 0x133a031c0c5018e 0x15ec2be8063064a 0x7bc0f982730aee 0x18bc076830315ce)) (q (w 0x24ac4588473009a 0x1d2c34386050e86 0x1a6c16581d103a6 0x204006858f0e9e) (w 0x153400a80470096 0x28c3a740478002 0x19a025c00d0b1e 0xa3c3a7869b04d2))) (q (q (w 0x31c2c787431162 0x1a2c006804b018a 0x224c3a7869b0c0a 0x22c423980470e8a) (w 0x54006858f0e86 0x213a023c0010a9a 0x299c295404b8176 0x207a026c45f142e)) (q (w 0xe9c27840638fce 0x1f41128db30036 0xf4c005807b00f2 0x1eac3c68b9704ae) (w 0x13402580630176 0x1814317805f1bea 0x1bf43a288930e9e 0xfd45cc83f10e9a))))) (q (q (q (q (w 0x24ac19084f5111a 0x2e006858f0e86 0xfe006808d007d 0x2cac2be801319e1) (w 0x2b9c18181ef04e6 0x181434d803f0596 0x2df43a686b50e9e 0xc8427a80c7111a)) (q (w 0x342c787431256 0x4023854d0016 0x70c48c4001802a 0x32005c00d0306) (w 0x18201fc00116be 0x1944418865b1446 0x163c3a686b50e9e 0x314063806f001a))) (q (q (w 0xb14173877a808f 0x8e4567404d801a 0x192c02680470296 0x1d3c328800b0066) (w 0x163c3a188b11256 0x5401f806f001a 0x1cbc1a9400b8002 0x395c1b5862f1732)) (q (w 0x1ad44de80a50e9e 0xc8427a888d0e9a 0x342c787431256 0x600a80010016) (w 0x16a44588c7b1679 0x29c41b382e706ee 0x2e45885c11296 0x2bf2006c1bb1079)))) (q (q (q (w 0x221c475833f0062 0x1cdc3a188b111be 0x24ea00ac5930e96 0x142c59a40338856) (w 0xfdc0f4403f803e 0x1324679404786ea 0x1d0c45886ec809b 0x36a02fc74d0d6a)) (q (w 0xf2c44f8225097e 0x101400740618116 0x1f3400d40678ff6 0x59c03d8079044a) (w 0xbda03ccb97021a 0x1e423b89ef0406 0x2e64450407982d2 0x179c5414081981a))) (q (q (w 0x236000808b88f2 0x28e00082dd10f9 0xa12052c58d0119 0xbac3bd80b98586) (w 0x4591800102da 0x1dec1618280817b 0x2f45af81cb0186 0x42c6828905d6)) (q (w 0xb4a062c841162e 0xbac4a281a309de 0x11418d40c78002 0x116071862305d6) (w 0x113c1fa8d990059 0x33606282eb07e2 0x131c01684590925 0x38c1f880cd10ea))))))))) (q (q (q (q (q (q (q (q (w 0x135414d40cd818a 0xa2406282e90b2a 0x13c11d40d3819a 0x2ae414a8537056a) (w 0x112c6078b7311c6 0x1a1c34d80e305d6 0x1d2c39b8743111a 0x18bc1218651042e)) (q (w 0x21d4073c5970e9e 0x31443780cd01a6 0x2d240cc8298819b 0xb0c06180cf05fa) (w 0x1a6c150854104c2 0x33403185970e9e 0x30e00080c507e2 0xc8407f80290025))) (q (q (w 0x18bc0378e5716be 0x165c3a686b50e9e 0x162401680c30027 0x3141f880cd00c6) (w 0x113c5fc40c3894a 0x4066c16d018b 0x42f38396819f 0x1634052898901a7)) (q (w 0x29606180cf0002 0x9340ca807106f9 0x33406140718002 0x449640cd8002) (w 0x11e4074c40f019f 0x23c05540eb8b1a 0x33c1f5848f0496 0x16c09a867d065e)))) (q (q (q (w 0x1df459182dd1506 0x163c3a7869b1422 0x235c00080bb107a 0x2ec3cd80eb1066) (w 0x16e05280c3019a 0x18c047c2dd0a81 0x406180a500b6 0x2960e5891e80b7)) (q (w 0x2ae00082890b1a 0x16342c580010149 0x292066c0c300b6 0x146405140eb8512) (w 0x1f12076c0c30147 0x1bc415830908a6 0x1ad423c858d081e 0x3b441e85970e9a))) (q (q (w 0x30c05d80cd00b6 0x10c42cb40ed8002 0x2c8c16e82850292 0x20cc00682430002) (w 0x2ec02d80cd01da 0x160c43b400d8186 0x314439405b801a 0x30e2c1800102da)) (q (w 0x22a062c0011505 0x16c2c180c30a9a 0x2132045c001001a 0x342c1808b1312) (w 0x3ac02d408b8002 0x3432c80010116 0x22c204892c8117 0x207202dc00100b6))))) (q (q (q (q (w 0x40a1808b811e 0x21cc7148a02811f 0x16245128459103a 0x5b422f808f10c6) (w 0x644045408f8002 0x11146c8887310c6 0xfac02c408b8002 0x77c08f806705ca)) (q (w 0x111416e80cf0cfa 0x1e2c5918001026e 0x38c1758da30f52 0x116440e82071192) (w 0x3644439808b0b12 0x20fc047884d088a 0x4006887700b6 0x34bc403842080b3))) (q (q (w 0x90c037845f121a 0x28c4398001077e 0x3443b805b107e 0x2934426408b80b2) (w 0x400688770116 0x4bc0fd868c8117 0x118c34a87350ab2 0x218c36681b70a62)) (q (w 0x2f2412184a50b12 0x16c41f80a500de 0x164045887310ee 0x2192006c001001a) (w 0x50c50740598286 0x1604432805b0212 0x3612045c00d145e 0x45f884b504f6)))) (q (q (q (w 0x34153891e811f 0x12ca051c0010116 0x8ac40d40a58002 0x422f86cd0dbe) (w 0xefc03789f08187 0x3341158814819b 0x160422f80c310c2 0x1b7c3a840c38002)) (q (w 0x28c05280c3108a 0x23c02d81090b02 0x1d7a006c08b001a 0xdfc25e405b8a62) (w 0x342d984590976 0x2002045c00102da 0x1cc69f40918122 0x36c038801b062e))) (q (q (w 0x30416a8133006e 0x4227816d1646 0x1c60658282806f 0x1ddc5ba84430601) (w 0x224c3a7869b05d6 0x164c3a188b10e8a 0xbac60540738b52 0x2c8c14240a38346)) (q (w 0xc8c0c440c18586 0x1ddc14a84f304ca 0xbac6798bdf03ae 0x1a6c07185a907ea) (w 0x1d14449874f0d0e 0x32e2c987431162 0x9a43bb828f0cb5 0x1a6c44988b10cda)))))) (q (q (q (q (q (w 0x1adc35786ad0856 0x44145882d08b6 0xf046fa8b0d0052 0x1ea401b878b1b0e) (w 0x384175886b01be 0x342c388630b52 0x1ea2008c001017a 0x4407f8d87006e)) (q (w 0x1ba2008c0bd0b0e 0xa3c47582690eee 0x224c45886990e02 0x189c312862d0c5e) (w 0x384175886b0022 0x342c388630b52 0x28c46884011817a 0x1c0414788eb05fa))) (q (q (w 0x18b431788b10d32 0x3362d480e10c4a 0x342d985e50021 0x2f443980bd109a) (w 0x1dbc05382da8023 0x31c465d850508b6 0x21ac431811511de 0x161c1df84c10b52)) (q (w 0x2134008800d05d6 0x2f441f8989017a 0x2bbc00640118002 0x2f44268011014f) (w 0x1c60008070819f 0x3fc16187fb0159 0x4d4348862505fa 0x38c17587a903ae)))) (q (q (q (w 0x4419080011646 0x14d2067c0bd019e 0x13f400080e30182 0xbac06788630976) (w 0x2f4008816d001a 0x64400840c18002 0x2f443180c110e6 0x91c297855a819f)) (q (w 0x1e2c269862b0786 0x1741f5805501fe 0x804050819b000a 0x13f41c1852907c2) (w 0x116425d808b040e 0x5b400685b3019e 0x304439801101c6 0x1ec2002c001017a))) (q (q (w 0xa345e78d5100be 0x2ccc16c818302fa 0x1944212806f16be 0x129400085910e9e) (w 0x4fc6074011801a 0x194456781490002 0x1654121874f0d36 0x1414481cb0022)) (q (w 0x328400f8d6c8023 0xdbc00f86aa80ab 0x16a44cc8415060a 0x22e000857480bb) (w 0x1bf41368a31170d 0x191c327888f13c6 0x3344f9810105b2 0xbac03781830246))))) (q (q (q (q (w 0x129428080a18002 0x2624426886b001a 0x20fc00080050022 0x29e05380bd8022) (w 0xfb40f584b717e5 0x426a8b230506 0x72c034878b07a6 0x111c071828905d6)) (q (w 0x1b7c43180a7109a 0x3060088005017a 0x1c546c482c30ff5 0x1a42318dfd0f16) (w 0xbac2cd8bc90bc6 0x111c59180e30b66 0x21cc03787a9026a 0x213459180490002))) (q (q (w 0x2f400680c1014e 0x160008011000a 0x10a432283bb02e5 0x299c47b809f0066) (w 0x117c2b7847d08fe 0x22c43a2889308f2 0x16a43a686fd0e86 0x1e3c13489028023)) (q (w 0x1d3c34d837b1732 0x1f442c98743111a 0x10a401840a78642 0x16a44d48bb31366) (w 0xde2c380368063 0x1de401b80311035 0x9a45a88797007a 0x204440b85b30bca)))) (q (q (q (w 0x1d3c34d880f0b52 0x1d0c45887451126 0x1d2c39b874d0dfa 0xc600680050b26) (w 0x164c22f8bb30021 0xc4408800d0023 0x2bc3684031800a 0x28c421284af04d2)) (q (w 0x1bf43a7869b102e 0x1bc02f85930e9a 0x3440880310b26 0x26244074031800a) (w 0xde00280310002 0x2e6405382cf02b1 0x1d0c44687451126 0x2e44a5405f8b26))) (q (q (w 0x34252802b09fa 0x17c000816d1646 0x164c3a28893102e 0x164c23c85a3001a) (w 0x42238b23001a 0xae0188005006e 0x1d14449805500b9 0x1bc2c9874d0d6a)) (q (w 0x194c1ae40558b52 0x272c39384150946 0x118c2e68b430916 0x16a42d180551732) (w 0x224c23c8817094a 0x1d0c458888d0e8a 0x111c591800d0b26 0xfb202ec0010a9a))))))) (q (q (q (q (q (q (w 0x178c3cb81ab02a6 0x111c591800d0b66 0x1de400080050062 0xac02e881b1176) (w 0x19443a686b50062 0x164c3a587370e9e 0x142015c005006e 0xa840e485c903fe)) (q (w 0x982018c0010332 0xde00082a11646 0x2c430c861d1639 0x12bc1348b330cae) (w 0x1a6c3258b5f084a 0x403785970e9e 0xac01b800d00a3 0x9a4617405d800a))) (q (q (w 0x1c0458aeb0422 0x4c06e800110ba 0x2d7c6f0842501fe 0x1d3c328862f0d36) (w 0x12942c4806f0b22 0xac002803700ba 0x7fc0e34013801a 0x113c43981570152)) (q (w 0xb0c41783210062 0x15040388a85107e 0x218c0b682a10b16 0x4c002881d0b12) (w 0x4c32c402b8002 0xc6009883f000a 0x894030824f00e9 0x2c8c0b88a2700f2)))) (q (q (q (w 0x4ec29780d90266 0xfc422f85c51116 0xc843d4800d08f2 0x1440e858910c6) (w 0x4c015806f0062 0x2eac3ab40378002 0x90c2cf83bf17b2 0x5441a9803710e6)) (q (w 0x21ac0068a0102b6 0xc4190802b00de 0x4c40e858910c6 0x22cc095402b800a) (w 0xc60008135088e 0x363401888b31afd 0x5c42238049044a 0x2134002881d1646))) (q (q (w 0x1ea400080130056 0x13cc3af40058026 0x12009c5a90142 0x2c8c141402b8b06) (w 0x4002816d054e 0x4c07988328063 0x160441b800d094a 0x203c0188001000a)) (q (w 0x1bbc08940378056 0x2ae45188b2f04ce 0x1a4434c888f0dfa 0x16a417588c705fa) (w 0x14153800d1072 0xa1c161800102da 0x203c0b682a707c6 0x1401b840d1066))))) (q (q (q (q (w 0x20cc00980010056 0x203c41b8037081a 0x160400684a50056 0x40794013800a) (w 0x2c8c5bc80908057 0x166c03484570f06 0x142c086df108a 0xbac00684e901c6)) (q (w 0x10344b140378002 0x3417584e9006e 0xc400980050b02 0x231c0a68056806f) (w 0x19b41a98bab07f6 0x28040a8888b0a7a 0x1bc22f85c501c2 0x2042024c5a90642))) (q (q (w 0x205c3cb8049005e 0x4c0068581102a 0x17600280370062 0x2f643ab8bab0065) (w 0x167c1df815b03fa 0x34121806f0642 0x205440b80310026 0x17440d80050b02)) (q (w 0x4d406b400d806e 0x204420684470f2e 0x205402e881b001a 0x16042528031006e) (w 0x12006c013000a 0x182a002c00d0b0a 0x36298805b0306 0xa0a009c00104fd)))) (q (q (q (w 0x414040318002 0x16e0008284806f 0x9ea02ec0011645 0x4068405f8002) (w 0x1c600080c880c3 0xb7203ac00102bd 0x408240798002 0x28600087e28123)) (q (w 0x2772054c0010c29 0x415c40af8002 0x2e600082d28163 0x2c32003c001000d) (w 0x400140bd8002 0x30600081ea8007 0x209a064c0010bdd 0x454840cd8002))) (q (q (w 0x3460008440819f 0x73206bc0011311 0x448240d98002 0x3ae00082b681c3) (w 0xa8a076c001123d 0x415340f18002 0x3d6000816a81e7 0x59207cc0010541)) (q (w 0x468240fb8002 0x40e00083d681fb 0x1c4a000c00102c5 0x29e45e782c7059e) (w 0x52402d41058b82 0x16bc20985d6820f 0x1d9c44987768217 0x139c17d80d50492)))))) (q (q (q (q (q (w 0x19b41a9866307f6 0xbac29e853b0cd2 0x13cc06a410d8b52 0x2dc5ef40d5979e) (w 0x99416382bb0c6a 0x21da05bc90306a6 0x1e5441f4111945e 0x11cc03987968227)) (q (w 0x1ea42c987431162 0x132420b85f88237 0x2dfc63e89710d72 0x1ad43d084a10172) (w 0x1a1c5848ab90e9a 0x7c43a188b111d6 0x46406f88ed05fa 0x1e8c2c9874f0d36))) (q (q (w 0x190c002879f05d6 0x46c3d487970f46 0x46e3ce80050006 0x2c7c5a080b518f9) (w 0x2e459889370942 0x1cc42d84370346 0x2ae4584847303e2 0x22c435a86fd05fa)) (q (w 0x1d3434d86871256 0x23b42c9874f0e86 0x2d600282eb0006 0x47600283150f01) (w 0x12ac59d87b51875 0x2dd40d184c5023a 0x2e42d88b7f12e2 0x2c2423988eb03e2)))) (q (q (q (w 0x89c45888f505fa 0x1d143a1869b0d0e 0xc2417580030e9e 0x2bc0998593000a) (w 0x16cc229807901d6 0x15a05ac0b5000a 0x12c447682ed0d12 0x9a46708b51007a)) (q (w 0x1d3c34d85a91462 0x1d0c45887451126 0xf62c9874d0dfa 0xc24099828b0ef1) (w 0x114c03c80eb015e 0x1ad401e881f000a 0x204c40b85930e9a 0x15e0028003016a))) (q (q (w 0xf04035830b1059 0x19844ca8249170e 0x1974308865b0066 0x1ae2d484ed04fa) (w 0x2d651886890cb5 0x9a40f8806b0a01 0x216443588f505fa 0x1c2035c00505d6)) (q (w 0x4044a880fd1212 0x186c31b82670436 0x19ac32f86bd016e 0x237c5ba8ce11462) (w 0x18a437e8ab911d6 0x223c45882271126 0x1a4434986950d32 0xbac42c886b00d6))))) (q (q (q (q (w 0x2f2035c0050b52 0xda40808319003a 0x1adc56280df0c5e 0x116c230882d12ce) (w 0x1e2c21c83c10516 0x2bc05683090266 0x21ac2298aad01d6 0x21dc03c800510ee)) (q (w 0x15c40e887300d6 0x76002811b0006 0x9600280030049 0x9463e84a10345) (w 0x2e42d88b4116a2 0x262c47580df03e2 0x1bf408c82fd1572 0x1a1c317860f1162))) (q (q (w 0x1d3c3a1874d0d36 0xbac039859311da 0x203c41f88351072 0x760028003003a) (w 0xa46a78587002d 0x10dc59880bd004e 0x1d14113884f0156 0x7c4343898b1572)) (q (w 0x46406f88ed05fa 0x1d3c34d82eb108e 0x5e00288430b26 0xc3c59880271a9d) (w 0x1ec42508e3d086e 0x2f3c32d839b0bea 0x37c00b826911ce 0xbf408c898b03e2)))) (q (q (q (w 0x89c34d884711da 0x2ae43a188b10e8a 0x164c3a7868705d6 0x213441980051086) (w 0x6a00bc01d1022 0x2d200dc0e1019a 0x3d4018401d84d2 0x162c00b402580c2)) (q (w 0x66403c801a804f 0x3e407d8225053e 0x6c01e88408037 0x3e4012879b028a) (w 0x9c41f88350006 0x1400b82890c96 0x5200bc017013a 0x5627f8c631a12))) (q (q (w 0x207a013c0a3018d 0x11cc013808d003a 0x22c437e823f046e 0x1d0c3a683f30d36) (w 0x163c1df8bb30e9e 0x1400b854d0006 0xcc44a80b4803b 0x2f0c1fd82c7059e)) (q (w 0x21dc2d484ff135a 0xbac1df84c1018a 0x7440e886b10b2 0x1400b854d0bce) (w 0x9e16180ae803b 0x16a457f8a2b084e 0x1dfc069884f0266 0x1d14449880d0f3a)))))))) (q (q (q (w 0x204442682eb0b26 0x5c2a6801d1086 0xa62c5801d800a 0x9a404382ed0135) (w 0x16a400a8aff1366 0x1e6c0a2801b1082 0x22c400180f9004a 0x1d143a1869b1126)) (q (w 0x20d441985910e9e 0xa243258029107e 0x560028017003a 0x1204180809701fd) (w 0xdc457686910c4a 0x2fbc518401785d6 0x223c05b401b9586 0x26b434886930a1a))) (q (q (w 0x9f41a983fb05fa 0x160c00a401b8036 0x231c1618036803b 0xbac08485a901e6) (w 0x116c230801a8053 0x16a441c805d0052 0x20d408984a10212 0x54002858d05d6)) (w 0x6e00a801d0126 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,37783396483988037940469801),(1,125350835830825),(2,229),(3,11546080100356),(4,4868323061667661521313334222291077),(5,4605621167199132012967893436233456940260753452),(6,62129319632937),(7,14631420108),(8,4612231007314452594728),(9,12617973924),(10,16644833366),(11,436900844592611345),(12,1121528813467385910),(13,123151812575272),(14,15034146902),(15,1711436586065436741),(17,9445854494552757624977),(18,12349120552),(19,125359090827325),(21,1843416),(22,1035945570361876582),(23,136905372737695),(25,15053106172381042024526),(26,20272998818164663982616030506287218732),(27,12617973908),(28,32988100460561),(29,14765719685),(31,114861087508187283341484109),(32,8892344071100228616247),(33,106390047396052540467134542),(34,544993835538374711),(35,124826055496239688580579351),(36,4612163456619248279593),(37,1008874494372872279),(38,14093861968098250645543),(40,563016479646597161),(41,8892344033168151609384),(42,2535600815799799974385920651149353),(44,9298194909240140423223),(45,12617810068),(46,149),(47,12685090965),(49,963870384137904182),(51,7600905323069882663057),(52,34087612104721),(54,8032780026112445564769477312757836),(58,1315075283132653572),(59,117660025929814),(60,2072765),(63,59485184138905808780370772040410824744),(64,886468435086393518202598932524),(65,1139536065151549495),(66,9335137992517053243551),(69,10920657160112907108358),(71,16980582625),(72,1548462),(74,25636487227),(76,9298280541412586913889),(79,1720498211347325015),(80,12349448340),(82,16980582641),(83,4612231012263328931884),(84,1787960941527588882),(88,32038858752763381045100562),(89,15385134050509878108179),(92,4575269945379467411500),(93,16979533911),(94,12645793054724),(95,13245271212161403379789),(96,1507502),(97,9335174029552153976873),(98,2097405),(100,1026922426577371176),(101,563016479713714216),(103,16711606436),(104,17181941979),(106,945823973410437948070374768702),(107,1843415),(108,2072825),(109,12483674284),(114,1396163717401862163),(115,4464621030875559551017),(116,139104865747158),(118,2072760),(119,63478344985926691656131012606640635965),(120,16711622839),(121,16711622696),(123,13134568224772871004165),(124,12416639016),(126,1315075283132653589),(129,120958896832645),(130,37783396479484438648438830),(131,12617678885),(132,136903559970902),(133,210012962775102),(134,3568289391559803722806695877533739096541159464),(136,138546787582048),(137,117655798071382),(138,4501514520123564228670),(139,337600155543001177655257490515148986785912),(158,1720437186975457367),(167,13909308957866978517030),(172,114852565026842542084833340),(173,53332153065480),(185,33854018585810625662386222),(186,63145591694787865823108953177464127492),(187,1026915284114505769),(189,824246153117843588),(192,136905304703030),(195,2535563674273743309077527222624264),(197,2535600815799799987878025486499862),(199,72845455315073572302602373),(201,100617059360808),(207,55617339755601603964158039),(208,4612194981816908365865),(210,37782843000590586591289390),(213,9445746396615620681873),(220,62129319977047),(222,60479649800247),(229,136351858475049),(235,15237402456538739040278),(238,13909353997715435724841),(242,115154353777909426801123369),(243,563017030408970281),(261,138554371768461),(265,113945870689156467240919062),(271,1697925786579083305),(275,3416421),(280,4612194981816908308559),(281,4169459612149284053069),(290,15238055566999353483319),(294,132503030849576),(299,132503030603816),(300,1612350795918647383),(301,544992185599582249),(308,21475860539),(318,549495786166476847),(327,210015110357039),(342,63477898210884890385217608871913668652),(346,1396149423549374486),(350,7748189987458593565387013698854956),(368,175925887311889),(383,68726724976688),(396,125358017388676),(397,436896996637728790),(409,13023964328121550209060),(427,563009333559517271),(430,1860040528415645746),(432,9150242665829321605160),(445,1860055372493676623),(448,1860180166660776015),(452,1878069770869030957),(464,63477776516432104289135975947875762220),(478,508963389520142377),(495,136905372803112),(499,1603372183966228548),(509,1842040974185308206),(523,180326685523973),(524,13909408043659944583255),(530,68727597277225),(549,207265324261398),(558,132506789404712),(574,114860939934234693262360653),(590,25703079977),(599,21475221545),(602,139104932864184),(621,4612109404625277739030),(623,34156176249234388490338350),(629,136351723749478),(662,13503521126143398363182),(681,279808000149081970839977861142),(703,1878068121400131634),(717,68725785681975),(720,4612194980714644955184),(721,13909835904867273203791),(731,1697925786579361840),(738,563010433473847383),(742,188022797295635),(757,3911142140323983663182),(758,216055242866692),(761,4612194981816908365884),(762,222652312633348),(768,68177841971287),(776,1751958533056086060),(779,9335137992517053178015),(784,15385147569556507369540),(785,53332152868912),(788,3449113),(791,3547417),(808,3547433),(811,1783483730447679532),(813,1819512527466643500),(819,1373656166504710220),(822,1824016129241759820),(830,990895282853240979),(835,3547447),(845,3547457),(848,563012082741321798),(858,3514697),(870,62129319952471),(878,138555177050236),(879,56630687752233),(894,3514721),(895,8120664112),(901,34156213174254881468891177),(907,3449191),(923,3481969),(926,1860053722890649650),(936,136904230830134),(955,14020966716627682312237),(982,210015110283311),(984,33854018585804027250196524),(988,1657393389933207569),(989,7220787912409933663545093641322532),(993,1612464595372122159),(1007,463924643528040470),(1010,12282216572),(1029,1697918088252940326),(1066,262474118076930293647676858374),(1091,210015110283326),(1094,3383639),(1095,3383607),(1097,3416445),(1100,4612235513113774637133),(1108,1544786353395785750),(1112,3383679),(1135,210015110414398),(1137,1697904892972613687),(1141,210013231210558),(1144,633901471333126026384050061423),(1146,21475287088),(1147,1720443783642538031),(1149,51682885427241),(1152,63140865363456266475191943953803477038),(1153,32039854985043497118449708),(1163,1153060609002676412),(1165,63140865380790449376629787574810394670),(1166,1711436584253612092),(1173,3383655),(1177,4612194985664729186352),(1182,1080932088410931287),(1210,3449129),(1233,8855464076159572877366),(1247,1612350795918532659),(1248,218254266122244),(1254,1139536064412590180),(1287,138555176222774),(1290,18790817814),(1291,193520556802135),(1294,12617996332616565530693),(1305,4501514520122959978537),(1306,100066162040855),(1325,62128246087728),(1333,210014908588079),(1338,140754468741308),(1340,68727597678654),(1348,1720441585491435542),(1359,68727597793340),(1364,202317723689001),(1372,170428463505427),(1375,1711436585126076507),(1377,1603350193599430733),(1382,125358822293636),(1398,1589822349669490710),(1399,68725987008567),(1400,208924121587772),(1401,1711436585461653564),(1406,68727597793372),(1407,1711436585461653596),(1416,1333121018260430853),(1418,195720251220004),(1426,208915598639163),(1432,8120336392),(1433,8120352776),(1435,1603336998922854436),(1441,25636356155),(1444,8120352788),(1452,563003285909987388),(1455,8120508436),(1465,188022595969046),(1470,188023401275411),(1478,72845455265533977341075596),(1483,12282224787),(1484,188023401308247),(1492,7748813969080774874793317218312214),(1497,66528037576798),(1510,13578406981846893895725),(1511,68727597809726),(1519,170427993702422),(1528,139104932864148),(1537,18790662161),(1545,8302034751047790600351),(1555,8892253978219376681096),(1559,262474118076966323544475885574),(1572,4612231016111485501508),(1576,4464535452035601326102),(1584,1026941675010949252),(1594,210014103625815),(1596,14093857468346309992470),(1597,32040039493016630860300332),(1599,193520556818509),(1601,16710942774),(1602,30829305680793252013326340),(1605,13208377720165559361615),(1610,1720435536634175550),(1616,3911142140323983638604),(1617,1697924137312157775),(1627,1657386792527724585),(1629,1720443784716410942),(1630,1333121018059104264),(1638,1117015867655897236),(1648,1711436586065633325),(1655,25300549680),(1657,210014909087799),(1660,93695846661227923003334678),(1681,1139536064882180192),(1705,13134644792563807584292),(1713,8264965591174996852832),(1739,14094969864054763257903),(1745,62126567899153),(1748,1044962114592628775),(1753,9297983259302731743356),(1770,115456917242673516021121068),(1776,153937466695687),(1788,1819630178432057388),(1815,125358352932996),(1822,1603336999258103813),(1832,1333121018059104261),(1837,66526963753015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695774 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5400d85831065 0x6e02e8acc802b 0x7441980030029 0x18040224003800a) (w 0x2dcc1c98666802b 0x22a4240824918fe 0x5c0f8821515da 0x188c0de82eb0636)) (q (w 0x396c071845f10d6 0xbd414f40178006 0x30400ec0f90326 0x943f28db30053) (w 0xfc403180f90176 0xf607c80ec8063 0x5c0188877103a 0x4400140318006))) (q (q (w 0x3332008c031002e 0xdc1618b59084e 0x3e400183f100ba 0x5c0188011103a) (w 0xc07680588023 0x5e00880f30b02 0x5c07980ed141d 0x9400d40178022)) (q (w 0x2bbc001401b800a 0x1712022c0170063 0x2842ce824d11e2 0x3cc641801b0182) (w 0x1402e83df0b66 0x5c00881810006 0x3b443b4011808a 0x5614480150396)))) (q (q (q (w 0xfe4264814f0161 0xf6c4758c7506ba 0x1d0c458888d08be 0x39444e040178942) (w 0x31d400b806d0f62 0x285c63f80430b5e 0x37842e68b430702 0x223445886fd095e)) (q (w 0x1d3434d862f0ca2 0x21bc2c9874f0e86 0x1422f887710b6 0x5400183f101d2) (w 0xe8200ac0110006 0x1d0c45888f7084a 0x16a43a686fd08fa 0x117c2c987451126))) (q (q (w 0x164c3a188b1013e 0x12743d640178006 0xfec01980348037 0x1240c3815b058e) (w 0x21640f3801b00de 0x16a422f801710d6 0x5400880050006 0xc22f88fa802b)) (q (w 0x283c05280c2802f 0x540088003002e 0x205c0248814802f 0xc2c2801b95de) (w 0x5c00a85810022 0x5649e88728023 0x38c31185530379 0xbac008800308be))))) (q (q (q (q (w 0x21644e6885a802f 0x2ecc43b4033800a 0x15342f380c508be 0xc401ac0030022) (w 0x2bcc55f80ee8063 0x328c44988b10dfa 0x165c3a287430e9a 0x67c2c488508087)) (q (w 0x117c42c88130192 0x117c0214045800a 0x13aa021c4ff0b52 0x17401b82c30be6) (w 0x114021881d01f2 0x44001845f0062 0x442c4031806a 0x24ca000c00510a6))) (q (q (w 0xbfc4818537076a 0x90c44c835703ce 0x13fc0218a3310d6 0xc22f80310002) (w 0x601a85a90022 0x142c081b910a1 0xfc406c80988063 0x4008854d0006)) (q (w 0x12041618332806b 0x33c1df80370292 0xc402e81b9102a 0xc62c0845f01e6) (w 0x5c01885810035 0xc0088001006a 0x213a000c0010b0a 0xc025884d01b2)))) (q (q (q (w 0x33e410940118002 0x38c1758a8903ae 0x22c43a786871086 0xc00085930e86) (w 0x358c0144017800a 0x43ce80f9004a 0x15fc1ed87ba8037 0x17d405481551622)) (q (w 0x2cc5a44029844e 0xdec01480dd07ba 0x378432887430942 0x12bc32b865b0c5e) (w 0x16a43a2889319c2 0x1a6c13488471086 0xc00085930e9e 0x37450a4029800a))) (q (q (w 0x22c03281008063 0xa461780310bea 0x6c2578de10cb6 0x338400b881104d2) (w 0x1a6c31786511126 0x210c2c9874f0e8a 0x400885a9108e 0xa5200bc0050006)) (q (w 0x223c45881d7009a 0xd6175800301c6 0x564561827d0349 0x119442184a1108e) (w 0x1d54001859b08c6 0x160442280350e0e 0x1400885a90002 0x5c01ac84d0ea2)))))) (q (q (q (q (q (w 0x15ec5ef40178002 0xad448d801f1892 0x328c42380e316e6 0x2bcc446874f0d0e) (w 0x22c46cb87451126 0x1d2c39b84ff0e86 0x210c00b80030b1e 0x1400885a90002)) (q (w 0x6c46f08c2e803f 0xa410f82ff0292 0x204400d805b0486 0x365c02e82c3003e) (w 0x224c458873715e6 0x1d0c3a5862f0ca2 0xc2c7874f0e8a 0x5c27f85a9108e))) (q (q (w 0x1400088430022 0x212000c001006a 0x1e7c00284791a46 0x1442b88350002) (w 0x204a001c00510b6 0x214407880f30dbe 0xfc40198581096a 0x14000885b0006)) (q (w 0x4606b80008007 0x1400080d71069 0x132413287b0802f 0xa545ef84650436) (w 0x166c4718cf30eee 0x1a6c2d482eb01c6 0x1d14449874f0d0e 0x5c2c987431162)))) (q (q (q (w 0x5ec00e401b8006 0x7601280c1172e 0x7e00288130192 0x2c2d182bd00a9) (w 0x17400f8425014e 0x11e43cf801b088e 0x1d3c34d800110a6 0x1d0c45887451126)) (q (w 0x5c2c9874d0d6a 0x169a001c0050006 0x1b7c00dc0f307be 0x214400085e1081a) (w 0xc42c80050b02 0x5e0028857002e 0x216400b85851025 0xab2001c0050006))) (q (q (w 0x423c80d505de 0xfc3a188b11256 0xe2411388930b52 0x5e2c887450942) (w 0x9600880410001 0x17d402d830f07cd 0x37c59282c30cb6 0x4340c5810b123a)) (q (w 0x423c828f007e 0x22c41138a79179e 0x2ae441c805d0e86 0x1d1444987770d0e) (w 0x1d3c34d85a905d6 0x23d2014c0030b22 0x16a4175810514d6 0x1d0c458874f0d36))))) (q (q (q (q (w 0x5d201ac8390b22 0x5c0148e3d0216 0x22c455c80350942 0x18bc11388931256) (w 0x1d143a1869b0d0e 0xbac01285910e9e 0x5e00888390006 0x245c00786170f35)) (q (w 0x177c226807901a2 0x9600888410002 0x144014c0f90039 0x5c40780250f36) (w 0x4441e40178022 0x47a00bc017004b 0x24406d800f021e 0x1ec2b585450a86))) (q (q (w 0x11740298c270416 0x1409c825707a6 0xbc008879a801f 0x40088017107e) (w 0x13244714017804a 0x112c175880b0426 0x28d400185930f2e 0x2ec3d54025802e)) (q (w 0x912012c017004a 0x238c264802d08ba 0x38c1758c79052a 0x1d3c34383f100c6) (w 0x84a017c7431162 0x1a1c07182eb1752 0x164c3a188b10e9e 0x375201ac003002e)))) (q (q (q (w 0xfc1478b991202 0x338400b800108f2 0x2a020c0030b52 0x111c2d18041004e) (w 0x5c000805d026a 0x2234113874f0d36 0x1d3435a87431162 0x1d1444985a919c2)) (q (w 0x1440b80030b26 0x164c017800b806a 0x9e07c8025002e 0x164c017801d0fc9) (w 0x2a439e402f802e 0x31ec32b83db0b9a 0xfc147837b1206 0x162413487a10942))) (q (q (w 0x1d3c34d80250f46 0x1d0c458888d044e 0x224c2d48ce1006a 0xc00b85930e8a) (w 0x9400e800b004b 0x312005c027005e 0x2b0c0d240258bbe 0x75c3aa870702b2)) (q (w 0x166c3ef832108c6 0x423c84a104fa 0xbac00b80e310d6 0x3a013c0030b52) (w 0xb0c3c5867d06c2 0x1d5431281591806 0x4d443b886b08f2 0x3e000805d088e))))))) (q (q (q (q (q (q (w 0x75c14a8da911bd 0x118c007888f1162 0x218c22e859b08ca 0x1ea417580e3004e) (w 0x5c0128877001f 0x2c07c881d0002 0x11e40128110804f 0x16cc00740258002)) (q (w 0x3e00b800b004a 0x96161805d006d 0x207400ec01d0f51 0x2e0058027001e) (w 0x2d7c5be8e3d000d 0x22343a282270942 0x1d3c3178de10e86 0x1e00b80030b22))) (q (q (w 0x105c61783f71685 0x32f406e80bd0116 0x19445af806f1666 0x1d3435a87431162) (w 0x18bc6f082890c02 0x16443a7869b095e 0x1e00380170006 0x1c9c28780f70bd9)) (q (w 0x9940b9852d0f62 0xe54027821b0af6 0x31445ef8b73052a 0xbac55c88e31512) (w 0x1c03180e304b6 0x89c3a7868707e2 0x1d0c458888d0e8a 0x1e00b80030b22)))) (q (q (q (w 0x2704032808b1661 0x24ac4468080801f 0x224c2d4803f0e86 0x5c2c88745044e) (w 0xc400740278006 0x37843288657185e 0x3e2c8874f0c5e 0x2bc458a82c3020d)) (q (w 0x224c113805d001e 0x9a401385910e8a 0x16cc3a7869b095e 0x1d1444985a919c2) (w 0xd400b80030b22 0x1e0058007004f 0x40c02d820502ed 0xbe002805d024a))) (q (q (w 0x3182018c0070f51 0x2245c6818f00fa 0x1e2c1e980c103c6 0x4d4223805d00d2) (w 0xbac0e58031000a 0x2074071800b0002 0x2f201bc017000e 0x18a45888c031bc2)) (q (w 0xb8401c869512ea 0xf4c08b40398482 0x24417a80390f16 0x4d4223802f0586) (w 0xc400580170006 0xe01b80070002 0xc2f0840d0035 0x8c3d040078002))))) (q (q (q (q (w 0xbac36f80690f06 0x42f0858101c6 0x400180170032 0x16140014007800e) (w 0xa440d4003800e 0x5401380350f4e 0x1e001801710e6 0x1a005c05f14e9)) (q (w 0x136a00ac001011e 0xc647178c1308ae 0x111c02e83ef0076 0x5c07182eb0f4e) (w 0x400a86dd081a 0x6040028003000e 0x34001c0070006 0x360028082800f))) (q (q (w 0x14409800710a1 0x1d9c19c8620800f 0x563508cbb022a 0x1f0c5e6809500fd) (w 0x1d1411385310942 0x1cdc3a188b11256 0x5e00185910e96 0x44000800d1081)) (q (w 0x8407e8b308033 0x184459b863700ea 0xb1c1678903044e 0x104c29c85370e8a) (w 0x2f3c57e8591153e 0xbac41c883f14f2 0x20d4001801909fe 0x20da00dc0050022)))) (q (q (q (w 0x13fc00d8581002a 0x20d400180190b52 0x5600282eb0022 0x17aa006c00d0001) (w 0x16dc57f8cb70826 0x3442084ff14f2 0x1d143a588930e6e 0x90c1de81130b22)) (q (w 0x11e440782eb002a 0x20e441a80030002 0x1da006c0050022 0x16443a7869b002e) (w 0x20e441a8109107e 0x1400682890022 0x3e40128a9e802b 0xc00a84ff001a))) (q (q (w 0x560028011106a 0x5400cc585107d 0x2e200ac00d0022 0x89c37f8839179a) (w 0x12bc3a587370e8a 0x1d3c34d830105ce 0x20d4084883f0b22 0xc00a82430022)) (q (w 0x440068077000a 0x109c09a802e8037 0x1bfc57e879b0586 0x4441a84ff0002) (w 0x6c00180150486 0x440068019000a 0xbac0238742801b 0x14c400685910896)))))) (q (q (q (q (q (w 0x137c0ee40118006 0x5c645813d012a 0x1a6c49588b10f86 0x18042c8874f0e86) (w 0xc298858d0066 0x4600683f10022 0x3400185371929 0x321426f80f6802b)) (q (w 0x14e42bd826510aa 0x112c5ef8295009e 0x180407188e316e6 0x22343a282270022) (w 0x543a7868701ca 0xc2c887431162 0x163400683f10066 0x3430080e705d6))) (q (q (w 0x162403140158006 0xfc4008802d002a 0x32c0064011801a 0x90c67740158022) (w 0xc17580150b2a 0x1de40d58066802b 0x1743cb81350f72 0x1d2c21382c30e6e)) (q (w 0x268c2c88afd153e 0x178c00080151026 0x442d980030a9a 0x1e7a00ac0050b1a) (w 0x1400a8289003e 0xbe450e855e802f 0x2cdc2bc81a5110e 0x365c6a98b15095a)))) (q (q (q (w 0x3400884ff0b52 0x52400940198006 0x223445887370032 0x1d0c3a582c3044e) (w 0x2bf42c88a9f0e8a 0xc07c801709fe 0x3a009c0150022 0xb1c2578aa90832)) (q (w 0x87c37f869b0e6e 0x1654121874f0e96 0xc00a82890026 0x1a007c011001a) (w 0x1400788590b02 0x38c4df8bde800f 0x1dbc3b486870e2e 0x3cc25a86dd1976))) (q (q (w 0x16041758851000e 0xc00088591026 0x1e002800f001a 0xfc407980831039) (w 0x14000800f001a 0x2418c401181da 0x6ac24d83cf07da 0x368c2cd878b08ae)) (q (w 0x111c02e87a9026a 0xc007854d0002 0x1400680e305d6 0x4442a6881d0bc6) (w 0x423c800f0022 0x103401540098006 0x2600480118002 0x72c5f885dd0015))))) (q (q (q (w 0x2e00480ed0002 0x20740e580250b41 0x90c00581110022 0x423c80070012) (w 0xf4003c00f0006 0x3c00084790222 0x1a6c2818df88013 0x1c7405f870b0cda)) (q (w 0x1b3412c832108c6 0x216443585310942 0xc004824314b6 0x26002800d001e) (w 0x244318589000d 0x3c00e4009801e 0x3282005c00701f2 0x7942318aff0466))) (q (w 0x14c40d082310942 0x21ac006800108f2 0x3c42c800909fe 0x13ac00280030016) (w 0x1c2c28007001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R u123 Z2204 123),Z3334⟩,⟨(R (R Z321 u5 5) u15 15),(R (R Z1337 u89 89) u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3575⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2765,Z3764⟩,⟨Z944,(R u101 Z1936 101),(R u123 (R u121 Z3027 121) 123),Z3910⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1154,(R u101 Z2304 101),Z3428⟩,⟨Z382,Z1422,(R u57 Z2490 57),Z3635⟩,⟨(R u78 Z721 78),(R u36 Z1773 36),Z2794,Z3813⟩,⟨Z984,(R u101 Z1985 101),(R u123 Z3087 123),(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u32 Z1199 32),(R u78 Z2365 78),Z3501⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1496 u89 89) u125 125),(R Z2593 u122 122),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2829,Z3854⟩,⟨Z1030,(R u36 Z2029 36),(R (R Z3184 u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4150,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u57 Z1242 57),(R u63 Z2390 63),Z3545⟩,⟨(R u12 Z521 12),(R Z1548 u96 96),Z2684,Z3724⟩,⟨Z906,(R u101 Z1896 101),Z2888,Z3879⟩,⟨(R u85 Z1065 85),(R u106 Z2154 106),Z3307,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R u106 Z2252 106),Z3384⟩,⟨Z334,Z1341,Z2472,Z3589⟩,⟨(R u78 Z645 78),Z1712,Z2769,Z3776⟩,⟨Z954,(R u101 Z1941 101),(R u123 (R u121 Z3040 121) 123),Z3914⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),Z2332,Z3434⟩,⟨Z403,(R (R Z1441 u76 76) u96 96),Z2560,Z3645⟩,⟨Z772,Z1785,Z2802,Z3821⟩,⟨Z990,(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63),(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1205,Z2369,Z3509⟩,⟨(R (R Z484 u14 14) u42 42),Z1507,Z2613,Z3684⟩,⟨Z883,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2853 u127 127),Z3861⟩,⟨Z1037,Z2046,(R (R Z3209 u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4155,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1256,Z2409,Z3553⟩,⟨(R Z538 u15 15),(R u32 Z1558 32),(R Z2696 u100 100),Z3747⟩,⟨Z922,Z1905,Z2907,Z3883⟩,⟨(R u85 Z1073 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3317,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2276,Z3401⟩,⟨Z346,(R (R Z1364 u28 28) u59 59),Z2479,Z3614⟩,⟨Z660,(R (R Z1737 u33 33) u42 42),Z2773,Z3783⟩,⟨Z962,(R u37 Z1960 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R (R Z2352 u14 14) u42 42),Z3445⟩,⟨(R u1 Z408 1),Z1447,(R (R Z2565 u52 52) u58 58),Z3654⟩,⟨Z776,Z1810,(R u63 Z2811 63),Z3826⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z2016 36),(R u63 (R u57 Z3118 57) 63),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R u106 (R u78 Z2373 78) 106),Z3515⟩,⟨(R u78 Z502 78),Z1518,(R (R Z2619 u52 52) u59 59),Z3697⟩,⟨Z897,(R u37 Z1885 37),Z2863,Z3866⟩,⟨(R u21 Z1044 21),Z2053,(R u63 Z3231 63),Z4008⟩⟩,⟨⟨⟨Z173,Z4159,Z173,Z173⟩,Z1305,Z2417,Z3563⟩,⟨Z555,(R u63 Z1571 63),(R u37 (R u21 Z2710 21) 37),Z3755⟩,⟨Z927,(R u37 Z1909 37),Z2911,(R Z3897 u15 15)⟩,⟨(R u21 Z1078 21),Z2170,Z3322,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R u37 Z2287 37),Z3415⟩,⟨(R Z374 u16 16),(R u123 Z1374 123),Z2484,Z3618⟩,⟨(R u78 Z706 78),(R Z1761 u100 100),Z2790,Z3789⟩,⟨Z970,(R u37 Z1971 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4127,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1193 32),Z2358,Z3491⟩,⟨(R u1 Z421 1),(R u21 Z1458 21),(R (R Z2588 u113 113) u122 122),Z3661⟩,⟨(R u78 Z818 78),(R u36 Z1819 36),(R u63 Z2815 63),Z3830⟩,⟨Z1016,(R u36 Z2023 36),(R (R Z3179 u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1229 u96 96),Z2383,Z3522⟩,⟨Z512,(R u78 Z1543 78),Z2677,Z3716⟩,⟨Z901,(R u101 Z1891 101),(R (R Z2881 u52 52) u64 64),Z3875⟩,⟨(R u85 Z1060 85),(R Z2060 u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4012⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1314 u28 28) u58 58),Z2435,Z3569⟩,⟨(R u12 Z567 12),(R u32 Z1608 32),(R u101 (R u85 Z2736 85) 101),Z3760⟩,⟨Z934,Z1931,(R u57 Z2926 57),Z3902⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3327,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),(R u123 Z2206 123),Z3337⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1338 u89 89) u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3577⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2766,Z3767⟩,⟨Z945,(R u101 Z1937 101),(R u123 (R u121 Z3028 121) 123),Z3911⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R u101 Z2317 101),Z3430⟩,⟨Z400,Z1424,(R Z2511 u33 33),Z3639⟩,⟨(R u78 Z722 78),(R u36 Z1774 36),Z2796,Z3816⟩,⟨Z985,(R u101 Z1986 101),(R u123 Z3088 123),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1200 32),(R u106 Z2366 106),Z3505⟩,⟨Z459,Z1500,Z2594,Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1840 36) u44 44),Z2838,Z3858⟩,⟨Z1033,(R u36 Z2030 36),(R (R Z3205 u122 122) u125 125),Z4000⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4151,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1245 57),(R u63 Z2394 63),Z3546⟩,⟨(R u12 Z522 12),Z1553,Z2686,Z3739⟩,⟨Z908,(R u101 Z1898 101),Z2901,Z3880⟩,⟨(R u85 Z1066 85),(R u106 Z2156 106),(R (R Z3312 u96 96) u127 127),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z2255,Z3385⟩,⟨Z335,Z1355,Z2475,Z3591⟩,⟨(R u78 Z647 78),(R u36 Z1724 36),Z2770,Z3778⟩,⟨Z956,Z1957,(R u123 (R u121 Z3041 121) 123),Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2343,Z3436⟩,⟨Z404,(R (R Z1443 u76 76) u96 96),(R (R Z2562 u52 52) u58 58),Z3649⟩,⟨Z773,(R Z1791 u33 33),Z2803,Z3823⟩,⟨Z995,(R u101 Z1999 101),(R u57 Z3111 57),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1214,(R u78 Z2370 78),Z3510⟩,⟨(R u78 Z491 78),(R u32 Z1511 32),(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨Z894,(R u37 Z1875 37),(R Z2858 u127 127),Z3862⟩,⟨Z1038,Z2047,(R Z3210 u122 122),Z4004⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4156,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1288,Z2412,Z3555⟩,⟨Z550,(R u63 (R u32 Z1560 32) 63),(R Z2697 u100 100),Z3749⟩,⟨Z923,(R u37 Z1906 37),Z2908,Z3884⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3318,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),(R u37 Z2278 37),Z3408⟩,⟨(R Z352 u69 69),(R (R Z1365 u28 28) u59 59),Z2480,Z3615⟩,⟨(R Z670 u69 69),(R u106 Z1755 106),Z2776,Z3784⟩,⟨Z967,(R u37 Z1961 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1187 32),(R (R Z2354 u14 14) u42 42),Z3447⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),(R (R Z2567 u52 52) u58 58),Z3656⟩,⟨(R u78 Z805 78),(R Z1812 u100 100),Z2812,Z3827⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2017 36),Z3158,Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1221,(R u106 (R u78 Z2374 78) 106),Z3517⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1525 u14 14),(R Z2643 u113 113),Z3701⟩,⟨Z898,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2869,Z3868⟩,⟨(R u21 Z1046 21),Z2057,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4009⟩⟩,⟨⟨⟨Z179,Z4162,Z179,Z179⟩,(R (R Z1310 u28 28) u58 58),Z2421,Z3564⟩,⟨Z556,Z1591,(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨Z929,(R u37 Z1910 37),(R u57 Z2923 57),Z3899⟩,⟨(R u21 Z1079 21),Z2181,Z3323,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4061,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R u37 Z2290 37),Z3417⟩,⟨(R Z375 u16 16),(R u123 Z1377 123),Z2485,Z3619⟩,⟨(R u78 Z709 78),Z1765,Z2791,Z3791⟩,⟨Z972,(R u37 Z1972 37),(R u123 Z3083 123),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,(R u78 Z2359 78),Z3495⟩,⟨Z429,Z1470,(R (R Z2589 u113 113) u122 122),Z3663⟩,⟨Z830,(R u36 Z1822 36),(R u63 Z2823 63),Z3832⟩,⟨Z1020,Z2025,(R (R Z3180 u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,(R Z1230 u96 96),(R u63 Z2385 63),Z3524⟩,⟨(R u12 Z515 12),Z1544,Z2678,Z3719⟩,⟨Z902,(R u101 Z1892 101),(R Z2883 u64 64),Z3876⟩,⟨(R u85 Z1061 85),(R u57 Z2076 57),Z3301,Z4013⟩⟩,⟨⟨(R u78 Z287 78),Z1326,Z2437,Z3570⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3761⟩,⟨Z936,(R u101 Z1932 101),(R u57 Z2927 57),Z3905⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3328,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4045,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R Z2218 u105 105),Z3339⟩,⟨Z331,(R (R Z1339 u89 89) u122 122),Z2466,Z3578⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),Z2767,Z3774⟩,⟨Z946,(R u101 Z1938 101),(R u123 (R u121 Z3029 121) 123),Z3912⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1158 85),(R (R Z2325 u105 105) u125 125),Z3432⟩,⟨Z401,Z1429,Z2541,Z3641⟩,⟨(R u78 Z723 78),(R u36 Z1775 36),Z2797,Z3817⟩,⟨Z988,(R u101 Z1988 101),Z3097,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1201,(R u106 Z2367 106),Z3506⟩,⟨(R u12 Z462 12),(R u32 Z1501 32),Z2607,Z3674⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2839,Z3859⟩,⟨Z1035,Z2035,(R (R Z3206 u122 122) u125 125),Z4001⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4152,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1248 57),(R u63 Z2399 63),Z3547⟩,⟨Z528,(R u32 Z1554 32),Z2688,Z3742⟩,⟨Z920,(R u101 Z1901 101),Z2903,Z3881⟩,⟨(R u85 Z1068 85),(R u106 Z2158 106),(R (R Z3313 u96 96) u127 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R u106 Z2261 106),Z3395⟩,⟨Z336,Z1358,Z2476,Z3598⟩,⟨(R u78 Z648 78),(R u36 Z1725 36),Z2771,Z3780⟩,⟨Z957,Z1958,Z3052,Z3916⟩⟩,⟨⟨⟨Z61,Z4096,Z61,Z61⟩,(R u85 Z1171 85),(R Z2350 u42 42),Z3437⟩,⟨Z405,(R (R Z1445 u76 76) u96 96),(R (R Z2563 u52 52) u58 58),Z3652⟩,⟨Z774,Z1808,Z2804,Z3824⟩,⟨Z1001,Z2009,(R u57 Z3112 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1215,(R u78 Z2371 78),Z3512⟩,⟨(R u106 (R u78 Z492 78) 106),(R u32 Z1513 32),(R (R Z2616 u52 52) u59 59),Z3691⟩,⟨Z895,(R u37 Z1876 37),Z2859,Z3863⟩,⟨Z1039,Z2051,(R u63 Z3226 63),Z4006⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4157,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1293,Z2413,Z3557⟩,⟨Z551,(R u63 (R u32 Z1562 32) 63),(R Z2698 u100 100),Z3752⟩,⟨Z924,(R u37 Z1907 37),Z2909,Z3885⟩,⟨Z1076,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3319,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R u37 Z2281 37),Z3410⟩,⟨Z353,(R (R Z1366 u28 28) u59 59),Z2482,Z3616⟩,⟨(R u78 Z698 78),(R u106 Z1756 106),Z2777,Z3786⟩,⟨Z968,(R u37 Z1969 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R (R Z2355 u14 14) u42 42),Z3449⟩,⟨(R u1 Z415 1),(R u21 Z1452 21),Z2579,Z3658⟩,⟨(R u78 Z807 78),(R Z1813 u100 100),Z2813,Z3828⟩,⟨(R (R Z1014 u28 28) u52 52),Z2019,Z3166,Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1224,(R u78 Z2375 78),Z3519⟩,⟨(R u106 (R u78 Z504 78) 106),(R u78 Z1532 78),Z2674,Z3703⟩,⟨Z899,(R u101 Z1889 101),Z2875,Z3873⟩,⟨(R u21 Z1057 21),(R Z2058 u100 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4010⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4163,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1311 u28 28) u58 58),Z2426,Z3566⟩,⟨Z557,Z1596,(R u37 (R u21 Z2719 21) 37),Z3758⟩,⟨Z930,(R u37 Z1911 37),(R u57 Z2924 57),Z3900⟩,⟨(R u21 Z1080 21),Z2185,Z3325,Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4062,Z35,Z35⟩,(R u21 Z1143 21),(R u37 Z2291 37),Z3425⟩,⟨(R Z378 u16 16),(R u123 Z1387 123),Z2486,Z3620⟩,⟨(R u78 Z719 78),(R u36 Z1770 36),Z2792,Z3792⟩,⟨Z979,(R u37 Z1974 37),(R u123 Z3084 123),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1196 32),(R u106 Z2361 106),Z3496⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R (R Z2591 u113 113) u122 122),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1825 36),(R u63 Z2824 63),Z3833⟩,⟨Z1022,Z2026,(R (R Z3181 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,(R Z1232 u96 96),Z2387,Z3525⟩,⟨(R u12 Z516 12),(R u78 Z1545 78),Z2680,Z3721⟩,⟨Z903,(R u101 Z1894 101),(R (R Z2884 u52 52) u64 64),Z3877⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),Z3302,Z4014⟩⟩,⟨⟨(R u78 Z288 78),Z1331,(R (R Z2456 u44 44) u64 64),Z3572⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2753,Z3762⟩,⟨Z941,(R u101 Z1933 101),(R u57 Z2928 57),Z3908⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3331,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4046,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1109 85),(R u106 Z2250 106),Z3341⟩,⟨Z332,(R Z1340 u122 122),Z2469,Z3579⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2768,Z3775⟩,⟨Z953,(R u101 Z1939 101),(R u123 (R u121 Z3039 121) 123),Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),Z2329,Z3433⟩,⟨Z402,Z1435,Z2551,Z3644⟩,⟨Z771,Z1782,Z2798,Z3820⟩,⟨Z989,(R u101 Z1997 101),(R Z3104 u122 122),(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1202 32),(R u106 (R u78 Z2368 78) 106),Z3508⟩,⟨(R u12 Z473 12),(R u32 Z1504 32),Z2610,Z3680⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2842,Z3860⟩,⟨Z1036,Z2045,(R (R Z3207 u122 122) u125 125),Z4002⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4154,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1251 57),(R Z2404 u15 15),Z3551⟩,⟨Z532,(R u63 (R u32 Z1557 32) 63),Z2691,Z3746⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z2906,Z3882⟩,⟨(R u85 Z1069 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z3315 u96 96) u127 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R (R Z2274 u76 76) u100 100),Z3399⟩,⟨Z343,(R (R Z1363 u28 28) u59 59),Z2478,Z3613⟩,⟨(R u78 Z654 78),(R u36 Z1728 36),Z2772,Z3782⟩,⟨Z959,(R u37 Z1959 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R (R Z2351 u14 14) u42 42),Z3439⟩,⟨Z406,(R (R Z1446 u76 76) u96 96),(R Z2564 u52 52),Z3653⟩,⟨Z775,Z1809,Z2806,Z3825⟩,⟨(R Z1010 u28 28),Z2011,(R u63 (R u57 Z3117 57) 63),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1218,(R u106 Z2372 106),Z3514⟩,⟨(R u106 Z495 106),(R u32 Z1515 32),(R (R Z2618 u52 52) u59 59),Z3694⟩,⟨Z896,(R u37 Z1879 37),Z2862,Z3864⟩,⟨Z1040,Z2052,(R u63 Z3227 63),Z4007⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4158,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1296,Z2415,Z3560⟩,⟨Z554,(R u63 Z1566 63),Z2700,Z3753⟩,⟨Z925,(R u37 Z1908 37),Z2910,Z3886⟩,⟨(R u21 Z1077 21),(R (R u106 Z2169 106) u122 122),Z3321,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R u37 Z2284 37),Z3412⟩,⟨Z372,Z1372,Z2483,Z3617⟩,⟨(R u78 Z705 78),(R u106 Z1758 106),Z2778,Z3787⟩,⟨Z969,(R u37 Z1970 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1191 32),(R u106 Z2356 106),Z3488⟩,⟨(R u1 Z417 1),(R u21 Z1456 21),Z2586,Z3660⟩,⟨Z812,(R Z1815 u100 100),(R u63 Z2814 63),Z3829⟩,⟨(R (R Z1015 u28 28) u52 52),(R u36 Z2022 36),Z3178,Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,Z2382,Z3521⟩,⟨(R u106 Z505 106),(R u78 Z1536 78),Z2675,Z3706⟩,⟨Z900,(R u101 Z1890 101),(R (R Z2880 u52 52) u64 64),Z3874⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2059 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4011⟩⟩,⟨⟨⟨Z247,Z4165,Z247,Z247⟩,(R (R Z1312 u28 28) u58 58),(R Z2429 u127 127),Z3568⟩,⟨Z558,(R (R Z1601 u96 96) u127 127),(R u37 (R u21 Z2720 21) 37),Z3759⟩,⟨Z932,(R u37 Z1913 37),(R u57 Z2925 57),Z3901⟩,⟨(R u21 Z1081 21),Z2188,Z3326,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),Z2299,Z3427⟩,⟨(R Z379 u16 16),(R Z1388 u89 89),Z2487,Z3632⟩,⟨(R u78 Z720 78),(R u36 Z1771 36),Z2793,Z3810⟩,⟨Z982,Z1983,(R u123 Z3085 123),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,(R u32 Z1197 32),(R u106 (R u78 Z2362 78) 106),Z3500⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R (R Z2592 u113 113) u122 122),Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),(R u63 Z2826 63),Z3835⟩,⟨Z1029,(R u36 Z2028 36),(R Z3182 u64 64),Z3998⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4149,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1239 57),(R u63 Z2388 63),Z3540⟩,⟨(R u12 Z520 12),(R u78 Z1546 78),Z2682,Z3722⟩,⟨Z904,(R u101 Z1895 101),(R (R Z2885 u52 52) u64 64),Z3878⟩,⟨(R u85 Z1064 85),(R (R Z2086 u33 33) u42 42),Z3304,Z4017⟩⟩,⟨⟨Z300,(R (R Z1336 u89 89) u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3574⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2764,Z3763⟩,⟨Z943,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3909⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3333,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
