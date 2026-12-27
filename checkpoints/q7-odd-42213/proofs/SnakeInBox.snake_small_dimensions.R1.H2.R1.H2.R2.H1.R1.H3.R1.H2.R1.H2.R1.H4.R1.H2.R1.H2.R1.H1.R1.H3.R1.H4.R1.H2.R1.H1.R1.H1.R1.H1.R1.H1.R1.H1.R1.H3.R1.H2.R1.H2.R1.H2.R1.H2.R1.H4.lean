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
private def s2652399 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9076798002144061472918) (lf 141838207991812) (lf 141838207991812)) (node (lf 12751945878) (lf 811059) (lf 12751945878) (lf 12751945878)) (node (lf 12819243183) (lf 3375413) (lf 12819243183) (lf 12819243183)) (node (lf 499771) (lf 3383707) (lf 499771) (lf 499771))) (node (node (lf 13355901063) (lf 1044961022799544484) (lf 13355901063) (lf 13355901063)) (node (lf 125905424130181) (lf 3080313) (lf 125905424130181) (lf 125905424130181)) (node (lf 3959873587) (lf 3375433) (lf 3959873587) (lf 3959873587)) (lf 516145)) (node (node (lf 13960085640) (lf 136904835916005) (lf 13960085640) (lf 13960085640)) (node (lf 127005338443943) (lf 25636356158) (lf 127005338443943) (lf 127005338443943)) (node (lf 846776247694688404) (lf 3309923) (lf 846776247694688404) (lf 846776247694688404)) (lf 180325276237832)) (node (node (lf 5838659591) (lf 16108069036) (lf 5838659591) (lf 5838659591)) (node (lf 163831125229612) (lf 3490073) (lf 163831125229612) (lf 163831125229612)) (node (lf 9076653869361651826838) (lf 3539315) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728659))) (node (node (node (lf 2483200005) (lf 6376087639) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 2023635) (lf 1351717) (lf 1351717)) (node (lf 3288703017) (lf 3359031) (lf 3288703017) (lf 3288703017)) (node (lf 4094074925) (lf 3539327) (lf 4094074925) (lf 4094074925))) (node (node (lf 2751537159) (lf 1612349146651181126) (lf 2751537159) (lf 2751537159)) (node (lf 810742502202318980) (lf 136904835801273) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12148170899) (lf 3162443) (lf 12148170899) (lf 12148170899)) (lf 6778560517)) (node (node (lf 3556941829) (lf 136904835915945) (lf 3556941829) (lf 3556941829)) (node (lf 127005875298439) (lf 3195139) (lf 127005875298439) (lf 127005875298439)) (node (lf 1396149973036711974) (lf 3539301) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 7315497029)) (node (node (lf 14429642899) (lf 7584210991) (lf 14429642899) (lf 14429642899)) (node (lf 7315267629) (lf 3227943) (lf 7315267629) (lf 7315267629)) (node (lf 136901614297257) (lf 3424633) (lf 136901614297257) (lf 136901614297257)) (lf 1777861))) (node (node (node (lf 11074117765) (lf 194620404039779) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 1126035161941164210) (lf 55528894308389) (lf 55528894308389)) (node (lf 16174686383) (lf 3506487) (lf 16174686383) (lf 16174686383)) (node (lf 516155) (lf 1753174) (lf 516155) (lf 516155))) (node (node (lf 11342520455) (lf 128108608413863) (lf 11342520455) (lf 11342520455)) (node (lf 56628003282983) (lf 1121531562716496056) (lf 56628003282983) (lf 56628003282983)) (node (lf 1387141674136125476) (lf 3359063) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 1630279)) (node (node (lf 12147925139) (lf 136905372803241) (lf 12147925139) (lf 12147925139)) (node (lf 1333088032240467976) (lf 3293443) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 101717107957927) (lf 3539303) (lf 101717107957927) (lf 101717107957927)) (lf 1958087)) (node (node (lf 14429905047) (lf 132507192058031) (lf 14429905047) (lf 14429905047)) (node (lf 11611185293) (lf 3457321) (lf 11611185293) (lf 11611185293)) (node (lf 4228358203) (lf 3187075) (lf 4228358203) (lf 4228358203)) (lf 1540282755446358086))) (node (node (node (lf 7231862348606289805445) (lf 1603340847750594596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 16577781975) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466419) (lf 3473729) (lf 1466419) (lf 1466419)) (node (lf 4228309039) (lf 2031736) (lf 4228309039) (lf 4228309039))) (node (node (lf 1417357) (lf 9076843046387410583718) (lf 1417357) (lf 1417357)) (node (lf 56628540203047) (lf 3113020) (lf 56628540203047) (lf 56628540203047)) (node (lf 103916265447589) (lf 3490135) (lf 103916265447589) (lf 103916265447589)) (lf 14430036103)) (node (node (lf 12147925125) (lf 7315693645) (lf 12147925125) (lf 12147925125)) (node (lf 8560118009301034123428) (lf 3449251) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7010591510958326464662) (lf 3408241) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1974481)) (node (node (lf 155037179535378) (lf 1657386792527724592) (lf 155037179535378) (lf 155037179535378)) (node (lf 4228259887) (lf 3244331) (lf 4228259887) (lf 4228259887)) (node (lf 16845873339) (lf 3416479) (lf 16845873339) (lf 16845873339)) (lf 9076798002144061571270)))) (node (node (node (node (lf 1204357) (lf 9076798001593970114710) (lf 1204357) (lf 1204357)) (node (lf 14899429526) (lf 679987) (lf 14899429526) (lf 14899429526)) (node (lf 12819226791) (lf 3391797) (lf 12819226791) (lf 12819226791)) (node (lf 4094124085) (lf 3408255) (lf 4094124085) (lf 4094124085))) (node (node (lf 13356032135) (lf 1062975421309026468) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 3080313) (lf 99517413499013) (lf 99517413499013)) (node (lf 3691405331) (lf 3408201) (lf 3691405331) (lf 3691405331)) (lf 499761)) (node (node (lf 1543675923) (lf 128108608659625) (lf 1543675923) (lf 1543675923)) (node (lf 100616656707719) (lf 2105584) (lf 100616656707719) (lf 100616656707719)) (node (lf 846777897163456660) (lf 3375461) (lf 846777897163456660) (lf 846777897163456660)) (lf 180325276221448)) (node (node (lf 5838921751) (lf 15906668716) (lf 5838921751) (lf 5838921751)) (node (lf 1532077) (lf 3195163) (lf 1532077) (lf 1532077)) (node (lf 9076653868811560468630) (lf 3252619) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14430134419))) (node (node (node (lf 4630814725) (lf 1827031) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 2023603) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583703081) (lf 3408183) (lf 7583703081) (lf 7583703081)) (node (lf 12685107381) (lf 1376296) (lf 12685107381) (lf 12685107381))) (node (node (lf 2751537157) (lf 1612349146651181094) (lf 2751537157) (lf 2751537157)) (node (lf 1026915284316102788) (lf 1153058410315186392) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12550856883) (lf 3293515) (lf 12550856883) (lf 12550856883)) (lf 1459221259950268420)) (node (node (lf 1243022085866012676) (lf 136905372803301) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 819750800968704134) (lf 3227907) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1396149973036711958) (lf 3359079) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1712327)) (node (node (lf 118209782145171) (lf 7449927727) (lf 118209782145171) (lf 118209782145171)) (node (lf 7315234853) (lf 3375401) (lf 7315234853) (lf 7315234853)) (node (lf 136901614280873) (lf 3449251) (lf 136901614280873) (lf 136901614280873)) (lf 14564237461))) (node (node (node (lf 13221601413) (lf 15504023779) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 16712130791) (lf 55528088969221) (lf 55528088969221)) (node (lf 132503030833321) (lf 3522871) (lf 132503030833321) (lf 132503030833321)) (node (lf 516151) (lf 1867876) (lf 516151) (lf 516151))) (node (node (lf 11342520453) (lf 9076870068535266394310) (lf 11342520453) (lf 11342520453)) (node (lf 30239321546759) (lf 2056378) (lf 30239321546759) (lf 30239321546759)) (node (lf 1387141674136125460) (lf 3408215) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 6912925767)) (node (node (lf 12147925125) (lf 7584194661) (lf 12147925125) (lf 12147925125)) (node (lf 1333091880732508168) (lf 3326211) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 105015777091735) (lf 3178861) (lf 105015777091735) (lf 105015777091735)) (lf 130856783577286)) (node (node (lf 118209782145159) (lf 1974385) (lf 118209782145159) (lf 118209782145159)) (node (lf 15906218149) (lf 3522857) (lf 15906218149) (lf 15906218149)) (node (lf 4094124083) (lf 3219847) (lf 4094124083) (lf 4094124083)) (lf 1540282755446358038))) (node (node (node (lf 1105927) (lf 1603336999258325028) (lf 1105927) (lf 1105927)) (node (lf 95119098552453) (lf 16577781943) (lf 95119098552453) (lf 95119098552453)) (node (lf 3691421747) (lf 3522881) (lf 3691421747) (lf 3691421747)) (lf 12819325111)) (node (node (lf 11812307080) (lf 9076870068535266164902) (lf 11812307080) (lf 11812307080)) (node (lf 56628540137479) (lf 25502253116) (lf 56628540137479) (lf 56628540137479)) (node (lf 846777897163571364) (lf 3539287) (lf 846777897163571364) (lf 846777897163571364)) (lf 127008023044231)) (node (node (lf 1237015) (lf 7315693613) (lf 1237015) (lf 1237015)) (node (lf 8560081976655523119240) (lf 3547567) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9076653869361651925158) (lf 3457393) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6107619411)) (node (node (lf 1269907) (lf 141303419347121) (lf 1269907) (lf 1269907)) (node (lf 7449485359) (lf 3309867) (lf 7449485359) (lf 7449485359)) (node (lf 12550824091) (lf 3441021) (lf 12550824091) (lf 12550824091)) (lf 8191327264458147414166)))) (node (node (node (node (lf 1204359) (lf 16711885015) (lf 1204359) (lf 1204359)) (node (lf 14899724442) (lf 203416228479026) (lf 14899724442) (lf 14899724442)) (node (lf 1071961176731410598) (lf 3424565) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 499765) (lf 3441023) (lf 499765) (lf 499765))) (node (node (lf 1122313) (lf 1892455) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 3080313) (lf 125906229502117) (lf 125906229502117)) (node (lf 12282405043) (lf 3424585) (lf 12282405043) (lf 12282405043)) (lf 175926021685296)) (node (node (lf 7748434236364146507923) (lf 136905372803303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127005875314855) (lf 3162371) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 3391845) (lf 1499191) (lf 1499191)) (lf 22146662476)) (node (node (lf 47832446984199) (lf 1957999) (lf 47832446984199) (lf 47832446984199)) (node (lf 1532079) (lf 3309861) (lf 1532079) (lf 1532079)) (node (lf 101717107974313) (lf 3375481) (lf 101717107974313) (lf 101717107974313)) (lf 14564352197))) (node (node (node (lf 11074084997) (lf 1859683) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 1859795) (lf 55528357437477) (lf 55528357437477)) (node (lf 11216124826914795126824) (lf 3424567) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12685058221) (lf 1474612) (lf 12685058221) (lf 12685058221))) (node (node (lf 2751537157) (lf 1612345298024710182) (lf 2751537157) (lf 2751537157)) (node (lf 1368103) (lf 1153058410315186360) (lf 1368103) (lf 1368103)) (node (lf 12282388627) (lf 3342667) (lf 12282388627) (lf 12282388627)) (lf 15369543813)) (node (node (lf 12147925139) (lf 132506789388457) (lf 12147925139) (lf 12147925139)) (node (lf 1035923583082487942) (lf 3252619) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1396146124410372118) (lf 3424615) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1827025)) (node (node (lf 12282159239) (lf 1648379043718676526) (lf 12282159239) (lf 12282159239)) (node (lf 11879686309) (lf 3408169) (lf 11879686309) (lf 11879686309)) (node (lf 101717040857256) (lf 3473785) (lf 101717040857256) (lf 101717040857256)) (lf 118761350267028))) (node (node (node (lf 11074183301) (lf 1876069) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 16712130775) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174686381) (lf 3391803) (lf 16174686381) (lf 16174686381)) (node (lf 516143) (lf 1884262) (lf 516143) (lf 516143))) (node (node (lf 92368171745412) (lf 9076870068535266394278) (lf 92368171745412) (lf 92368171745412)) (node (lf 56628540153895) (lf 3113068) (lf 56628540153895) (lf 56628540153895)) (node (lf 1387137825643986964) (lf 3424599) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5839052807)) (node (node (lf 1220741) (lf 7584194637) (lf 1220741) (lf 1220741)) (node (lf 1333091880732491784) (lf 3350935) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 101717107859607) (lf 3285391) (lf 101717107859607) (lf 101717107859607)) (lf 7583965261)) (node (node (lf 188437) (lf 1657386792662171728) (lf 188437) (lf 188437)) (node (lf 15906349229) (lf 3162411) (lf 15906349229) (lf 15906349229)) (node (lf 11584834534455804051482) (lf 3375485) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1540278906820018198))) (node (node (node (lf 10134560903) (lf 1062977070778040516) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 16577650871) (lf 99517145063557) (lf 99517145063557)) (node (lf 3959857203) (lf 3547567) (lf 3959857203) (lf 3959857203)) (lf 12819292335)) (node (node (lf 13959790728) (lf 9076870067985174806694) (lf 13959790728) (lf 13959790728)) (node (lf 10847144912193109417990) (lf 25636487262) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 846777897163571348) (lf 3318163) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436399685)) (node (node (lf 3691175955) (lf 13429734148748914294828) (lf 3691175955) (lf 3691175955)) (node (lf 8560118009301034123400) (lf 3277077) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9076653869361651925142) (lf 3482023) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5839151123)) (node (node (lf 1532059) (lf 8892402629997261095088) (lf 1532059) (lf 1532059)) (node (lf 7449468967) (lf 3326251) (lf 7449468967) (lf 7449468967)) (node (lf 16845856923) (lf 3539325) (lf 16845856923) (lf 16845856923)) (lf 9076798002144061571222)))) (node (node (node (node (lf 9798992004) (lf 1826911) (lf 9798992004) (lf 9798992004)) (node (lf 14899724438) (lf 2023651) (lf 14899724438) (lf 14899724438)) (node (lf 1450033) (lf 3522869) (lf 1450033) (lf 1450033)) (node (lf 499757) (lf 3506559) (lf 499757) (lf 499757))) (node (node (lf 2751537159) (lf 61029808136231) (lf 2751537159) (lf 2751537159)) (node (lf 125906229436549) (lf 3080313) (lf 125906229436549) (lf 125906229436549)) (node (lf 12550840499) (lf 3539273) (lf 12550840499) (lf 12550840499)) (lf 6778626117)) (node (node (lf 3556941843) (lf 132506789404841) (lf 3556941843) (lf 3556941843)) (node (lf 127005875364007) (lf 3187075) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638307680295) (lf 3424613) (lf 34638307680295) (lf 34638307680295)) (lf 5436448837)) (node (node (lf 12282159251) (lf 7584211047) (lf 12282159251) (lf 12282159251)) (node (lf 12483674284) (lf 3211559) (lf 12483674284) (lf 12483674284)) (node (lf 136901614297269) (lf 3408249) (lf 136901614297269) (lf 136901614297269)) (lf 1728709))) (node (node (node (lf 13221568645) (lf 6913040483) (lf 13221568645) (lf 13221568645)) (node (lf 29139809902597) (lf 1859763) (lf 29139809902597) (lf 29139809902597)) (node (lf 132503030849705) (lf 3473719) (lf 132503030849705) (lf 132503030849705)) (node (lf 1564735) (lf 1490998) (lf 1564735) (lf 1564735))) (node (node (lf 335881) (lf 1612349146650951718) (lf 335881) (lf 335881)) (node (lf 30239724216359) (lf 1153058410315055288) (lf 30239724216359) (lf 30239724216359)) (node (lf 1482805) (lf 3178833) (lf 1482805) (lf 1482805)) (lf 15302434948)) (node (node (lf 1220755) (lf 136904835899561) (lf 1220755) (lf 1220755)) (node (lf 1384489) (lf 3260675) (lf 1384489) (lf 1384489)) (node (lf 1396149973036613654) (lf 3457383) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1827015)) (node (node (lf 14429642887) (lf 16175194343) (lf 14429642887) (lf 14429642887)) (node (lf 12684992677) (lf 3424553) (lf 12684992677) (lf 12684992677)) (node (lf 136351858475176) (lf 3539321) (lf 136351858475176) (lf 136351858475176)) (lf 52232641470487))) (node (node (node (lf 13221798021) (lf 1603340847750594628) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923201055662084) (lf 16712130743) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16174686377) (lf 3375425) (lf 16174686377) (lf 16174686377)) (node (lf 4228341815) (lf 1966192) (lf 4228341815) (lf 4228341815))) (node (node (lf 1155205) (lf 8781695141208057757862) (lf 1155205) (lf 1155205)) (node (lf 56627600613383) (lf 25502253116) (lf 56627600613383) (lf 56627600613383)) (node (lf 1387141674136010772) (lf 3473751) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15503909063)) (node (node (lf 1482901) (lf 7584194605) (lf 1482901) (lf 1482901)) (node (lf 101716705222823) (lf 3416479) (lf 101716705222823) (lf 101716705222823)) (node (lf 135802102669463) (lf 3342703) (lf 135802102669463) (lf 135802102669463)) (lf 184725470322764)) (node (node (lf 153933104447496) (lf 1657386792662171696) (lf 153933104447496) (lf 153933104447496)) (node (lf 3288719399) (lf 3195179) (lf 3288719399) (lf 3288719399)) (node (lf 12685107379) (lf 3391869) (lf 12685107379) (lf 12685107379)) (lf 1540282755446259734))) (node (node (node (lf 11208302727) (lf 1062977070778040484) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 3080313) (lf 125906229469349) (lf 125906229469349)) (node (lf 3557187603) (lf 3178821) (lf 3557187603) (lf 3557187603)) (lf 516157)) (node (node (lf 13960085644) (lf 132506789404901) (lf 13960085644) (lf 13960085644)) (node (lf 96218610196615) (lf 25636487230) (lf 96218610196615) (lf 96218610196615)) (node (lf 828761849185206420) (lf 3514795) (lf 828761849185206420) (lf 828761849185206420)) (lf 180324605132808)) (node (node (lf 5838659603) (lf 132507057823917) (lf 5838659603) (lf 5838659603)) (node (lf 8560118009301034107016) (lf 3408153) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076626847213796245654) (lf 3391859) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1761491)) (node (node (lf 1269901) (lf 811091) (lf 1269901) (lf 1269901)) (node (lf 11879702695) (lf 3211569) (lf 11879702695) (lf 11879702695)) (node (lf 1548349) (lf 3359103) (lf 1548349) (lf 1548349)) (lf 9076770979996205891734)))))
set_option maxRecDepth 65536 in
private def p2652399 : Prog := (q (q (q (q (q (q (q (q (w 0x5820f8c1b303e1 0x50a0acc1590516 0x28e02980a3031a 0xd120b0c12502b9) (w 0xe04198434586f2 0x6fc0fb83210663 0xe0418443218366 0xe761bc83768737)) (q (w 0xe7e145828f0469 0xb021d0c267057d 0xb6619a82d9070a 0xdfa1d1c28303e5) (w 0xa2410043a58702 0x55c09e41fb83f6 0xa261ce83588403 0x8a213ac275056a))) (q (q (w 0xe041b24359841e 0xc121bfc2a306fe 0xd7419b430586d6 0xe6c1804337869e) (w 0xe9e0c982c08603 0xcaa171c37305c5 0x3840e282fb067a 0x144094813c8753)) (q (w 0x38416a82fc8757 0x3b607680e685fb 0xab2181c3790605 0xe041a543ad82d6) (w 0xbee17d80e0875f 0x4cc182c30506f5 0xece1b5837a8763 0xcd2182c3050571)))) (q (q (q (w 0xdac192433586d6 0xe141b5830c864b 0xbe41b182ca861b 0x3cc13043b58002) (w 0xbba1dbc21d0442 0x49409f42ef86d6 0x52608d81488773 0x112169c2d505a5)) (q (w 0x3bc07342d58252 0x58409f813d0336 0xcfc19c43bb824a 0x39a1dec3110673) (w 0x64c0a443bf8256 0x3fc06b80ca8783 0xef61de814c81af 0x7021e1c257056d))) (q (q (w 0xb2c00043c5805e 0xbc0df42cb859a 0x7260e482b4859b 0x4ea1dfc3bf02b9) (w 0xb6c17943c7824a 0xc4e16d831285e7 0xc1a1e4c0c101cd 0xed407042db85b6)) (q (w 0xed60b383b8860f 0x39a17cc2f901c1 0xd6a1e5c18d0316 0x5409e435b86ba) (w 0x3be077813c879b 0x5821e7c167078d 0xb1400043d182ce 0xd7417842c5858e))))) (q (q (q (q (w 0xbc61de81f4858f 0x3421dec1ad0441 0xddc15c43d38122 0x45401f42d785ae) (w 0xf5601783d286ef 0xf5e0f0812d0521 0xf66027807b0089 0xc241c0c38105d5)) (q (w 0x5f40bd82908613 0x5f6180813282f7 0x862180c1df03d9 0x81415843db8502) (w 0xf7e01780d287bb 0x8a60fa827f0451 0x4941e380150401 0xf1e13382bc8403))) (q (q (w 0x8e21f0c36b0709 0xf8e14982410426 0xf9615b83b3068d 0xf3609283cd079d) (w 0xf9e010802302bd 0xd1a1f4c26704ed 0xf841a6434786d6 0xd3e1ae834e869b)) (q (w 0xada1a5c3810695 0x31c0ad435d84a6 0xae41d9836886d7 0xdfc1604369853e) (w 0x3b608080ec8703 0x40615a828904f1 0x4fa144c28f0275 0xb4c00043b3851e)))) (q (q (q (w 0xf86064815e85a7 0x57a1f5c0a7027d 0xfb609281610206 0xa7a115c20f0455) (w 0x3bc09f43ef86ca 0xc6e18e831a81df 0x8b218ec18f02b5 0xeea1f8c1b3041e)) (q (w 0x7c01d43bb87da 0xf4614b83d087e7 0xf321eec29507b9 0x55c10043cd82ce) (w 0x806168800082af 0x2164c2c90001 0xbd40704001859e 0x38617b80e0859f))) (q (q (w 0x7120bac31502e9 0xcac0e242d18652 0x71619681c485eb 0xa12108c3410421) (w 0xd8414242f786be 0x5d61bc8174850b 0xb8217bc37905ed 0xdc416742e1867e)) (q (w 0xb461b882d0859f 0x382164c3730591 0xd8c17440e186e6 0x61aa800085d3) (w 0xbd2100c33d0401 0x47418342f5867a 0x4dc099808f023e 0x3bc00680aa811f)))))) (q (q (q (q (q (w 0xf6c09840ab827e 0xdf41bd82db068e 0x3be0488253056e 0x31409bc29b0471) (w 0xe24189814a862b 0x27604e813e8653 0xa7403983f302bd 0x4ee00a813a8657)) (q (w 0xabe14a8205055d 0x2c605880b7060d 0x4a40f180690089 0x52a022c04d00f6) (w 0xdb202ec05d0246 0xa0c0a5407b858e 0x600082dc860f 0x35216ec0b50459))) (q (q (w 0x94c15a432d805e 0x3e407d82be867b 0x504092816e81f3 0xb44197433f8286) (w 0x4160ce810485a3 0x352000c0010095 0x352015c0930056 0xfa025c2a700f6)) (q (w 0x6dc0e9407b83b2 0x74e10581d904de 0x6fa136c35704d9 0xdc01f432f8352) (w 0x1440d781ec807f 0x76401e40038006 0xd56138823a8683 0x52a1a8c31306a1)))) (q (q (q (w 0x1a18bc3170736 0x4ec09e435780a2 0xd7e0ce836a8277 0xd8602b83cb0279) (w 0x85a1b1c0570281 0xada12cc1a704b2 0x16c0ac436b830a 0x9d6133827486e3)) (q (w 0x87a1b9c29b07c1 0x7fa1bcc25f014a 0x90415643db83be 0xcdc11643e18526) (w 0xcc41d78228866f 0xd361a682be8453 0x8621edc07307b5 0xdfc15f43f5841e))) (q (q (w 0xfde03181f486ff 0x4ca1fcc2130521 0x64c0a543fb8236 0x3be0c280ee87fb) (w 0x8b6187834f0459 0xd22079c0f30151 0x73c0ff434f85b6 0x8140fe41cf83fa)) (q (w 0xa4c15541ff852a 0x7f21ffc2410557 0x7ea200c1f90042 0x10020dcc06f0372) (w 0x7ee14a81df040a 0xff2037c06f0405 0x99c1bf42038236 0x1006109822087fb))))) (q (q (q (q (w 0xf0a201c1930349 0x18c10143c3830e 0x101e07a8260880b 0x4fa204c2490561) (w 0x3cc10e440b83d6 0xba405e40f38442 0x3c607880a885d3 0xee60b2809f0771)) (q (w 0x2a20f5c1eb0441 0x14416a40a9802e 0x3ac15d440d83c2 0x272075c1890262) (w 0xc3415f42bb80b2 0x3041aa430d8326 0x103e0e8823486ab 0xd7a0ffc1df03fd))) (q (q (w 0xa4c1fc435f8536 0xf6e14e83da87f3 0x8ea123c24706a9 0xa11bc237050e) (w 0x5a4156400383c2 0x17c0fa423b852e 0x86a143c1b303ba 0x1da156c135069e)) (q (w 0x1641ab434f80c6 0x46c18b81a486ab 0x82415e43178326 0x104610483a886af) (w 0x104e1be831b0349 0x25e04b820105c9 0x36606e800d01b1 0x4c40998009012d)))) (q (q (q (w 0x25e0b282ba8013 0x80608d80630295 0x8ca15dc0ad0479 0x1ba172c2350046) (w 0xa2c09d406f8376 0x52605a81488277 0x34a0ddc2570751 0x6c411b40d3816a)) (q (w 0x87c054821c846f 0x95e18383f68153 0xcc41b7831300c6 0x63c1b843a986ca) (w 0x52c021800886e3 0x2ec08d81490266 0x6141e083c306ba 0xe741c482db0626))) (q (q (w 0x260c983a10706 0xe9c16c83a30651 0xd72021c19300c6 0x47409840bb8826) (w 0x52616783528267 0x236046810901a9 0xf62084c2d103ad 0x75e0f0812d00ce)) (q (w 0x2ce17c80b30595 0xd9c1ce82550569 0x6540c882fa8597 0xb46056814e859f) (w 0x9e013806100ed 0x2f216cc25b056d 0x2f606880d501ee 0x53a17dc193057d))))))) (q (q (q (q (q (q (w 0xca615f8227844e 0x7160e281b505a5 0xbe2169c18705b1 0xb9c05e42d985d2) (w 0xbe607480d485d3 0x4ca108c2f50421 0x4407841338306 0x6d401481be8023)) (q (w 0x1940da81f48053 0x6601b801880cb 0x3c604f82430801 0x39a03ec07d01cd) (w 0x1a0c1c19d0336 0x6920dac06700da 0x9a413b41f581f2 0x924207823884ef))) (q (q (w 0xe7c0e8831486a7 0xa5c0af828f0492 0xe8e1388234862b 0x9da19bc33707ed) (w 0xc2c0a540f981f2 0xf06149840884ef 0x50c093809901cd 0x9540dd4099827a)) (q (w 0x39c1e483a28377 0x6560ca81f48793 0xd4a0fac0c50629 0xd341154315818a) (w 0xd4e1f38006869b 0x9721ecc24f0561 0xa5c18a41498292 0x7d60b481f484bb)))) (q (q (q (w 0xe4a13cc1a304f1 0xbc218ac39507c2 0x8d411980ad0362 0x6c405683e287c3) (w 0x1006184814a87cf 0x25a204c1110081 0xbc1a74097824a 0xcdc14082f0869f)) (q (w 0x734020433780c6 0x8dc1d44087810e 0xe9415f82a304ca 0x736031839b05a2) (w 0x712027c04f000d 0x69e0e181c1034e 0xf20e1c2c905d1 0x3e0d78013001e))) (q (q (w 0x4e10481db03e5 0xf4a01ec2fd04d9 0x8b20d7c3f10696 0xa0c178814d04fe) (w 0x6a410d414d866e 0x18c0a641c58126 0x8020a6c0b50366 0x444073417d82fa)) (q (w 0x7ce0d982cc83b7 0x21a100c2c5063d 0xe941e3421b8222 0x71c084422d87de) (w 0x9b60368162846f 0x18c0c983290751 0xd941d2836f0626 0x64c0e642a7854e))))) (q (q (q (q (w 0x9b6064826c839b 0xb1605381ad0445 0xd32059c0af0165 0x32a05cc1990172) (w 0x32e11a82330046 0xbc1e980f701a9 0x60420840f78122 0x90411942d1830e)) (q (w 0xef2174c2930426 0x2ea178c0a70766 0x90411040bb8326 0x364089818285fb) (w 0x44e08d817c81b3 0x8a2079c24b01e5 0xe9413383a106e2 0x65e0cb82be82fb))) (q (q (w 0x85a114c2c30555 0x8140f641bd837a 0x88411f8406842f 0x6b405382c5067e) (w 0x5ea110c2130772 0xb22155c40d03c2 0x77c10b42bf808e 0x5c00a8216858b)) (q (w 0x71c0d5401583be 0x6ae10982fc802f 0x5f611780ad02f9 0xd620ddc1bb0569) (w 0xdec1d78347037a 0x2ca0dec20f06ea 0x99415e41c78242 0x8d401180d6842f)))) (q (q (q (w 0x77c0fc40238466 0x57a06bc295040a 0x8be14e812d00d6 0x6e2027c055009d) (w 0x12415f41b98416 0x4f40aa82d48467 0x103c09b4155824a 0xaf614d8213056b)) (q (w 0x5e415e805102a9 0xa6c0f0829102f6 0x502028c1250426 0x87c07a8155809a) (w 0x84c06380e7014a 0xa6c15a8051024a 0x29c00340518426 0xef400340c78192))) (q (q (w 0x31e06480c702f3 0x5e600380a702f1 0x14410980c70469 0x74409b40c78536) (w 0x14410981790192 0x101c1114051818e 0x19c00340c78272 0x2940c181630042)) (q (w 0x31a052c125014e 0x840338007035a 0x84c0ce815b02c6 0x8fc118829b024a) (w 0xd8a010c3cb00a2 0x1441188125014a 0xaca010c0210536 0x84c14d83d70556)))))) (q (q (q (q (q (w 0xa6c136406780ce 0x63c1bf8398814b 0xa6c064823d04ca 0x14412080210426) (w 0x882010c125014a 0x904010800700b2 0xdca010c06700a2 0x4ac076405180e6)) (q (w 0x69407482b680cf 0x1641784073830e 0x31e10882f6814b 0x3260b981710295) (w 0xe44074c14d0729 0x6b402c82c50356 0x5ac1e04059814e 0x51c03980b2814f))) (q (q (w 0x52c0a781230242 0x5c0df412b8326 0xc240a740178382 0x80400b413987be) (w 0x4940b2809c802f 0x83415d80d0813b 0x95a049c1c50126 0x76a0a3c39b0662)) (q (w 0xb0c1ff414d822a 0x5c601c837682c7 0x24a0b9c02d065d 0xb60b9802d0362) (w 0x75412a8279056d 0x84c11f83788127 0xa240f5814282e7 0x5ee09181c682f3)))) (q (q (q (w 0x5620d2c313060d 0x20200ec01f003a 0xfc03f803500da 0x7e0ec807b0082) (w 0x9041098261043d 0x20613080a880ff 0xeda0dfc21304b9 0xaca0e0c2410426)) (q (w 0x79404083f901c6 0x54412082130382 0x85411282c3062a 0x90411a802102c6) (w 0xa420e0c2130526 0x20407182b303ca 0x74411c8151076e 0x8940e082c3062a))) (q (q (w 0x90410982150526 0x2061c7802102c6 0x3cc008800d0681 0x84c01081e90356) (w 0x4640f38290801b 0x87410f80890262 0xb6c071825f0566 0x460c282b906fa)) (q (w 0x2a40c1827b003d 0x20400683ff0022 0xe3412082130526 0xe3c0df838f0042) (w 0x56c147825c801b 0x4606281690526 0x7e12482c30475 0x92414982c30759))))) (q (q (q (q (w 0x7e00f838e8103 0xeac003806d06e5 0x59c1af83cb079a 0x3bc1c5406d824a) (w 0x7c1c7806d071a 0x7e0068393072e 0x17c0e1406d83a6 0x83411982ac80bf)) (q (w 0xb6409b82e7023a 0xb3401481b1017a 0x34405680f7044a 0x17a014c091005e) (w 0x1ea013c077004e 0x70c00d8007006e 0xa40d48027008e 0xcb4046810703ae))) (q (q (w 0x89416f82ed0646 0xbc1c88091071e 0xe4c0c2824505ae 0x36006806d003e) (w 0x7d400880d90369 0xe2c0b480c5048a 0x3600f838f001a 0xf2a008c1b5071d)) (q (w 0x49400883cd06be 0xe3c006838d02ce 0xeec1b983548023 0x4409281670526) (w 0x361c7800d071a 0x98a008c0c10745 0x4a40aa401b81ea 0x9e04f8178803f)))) (q (q (q (w 0xa60a5817b029d 0x17e0db820b01ad 0xb42015c02b0165 0x4e402180bb015e) (w 0xe5c0c980630216 0x341c583910726 0xaa036c241048a 0x1a015c3df0302)) (q (w 0xa3401182e5007e 0x5140ec800f03da 0xac4006800304de 0xfe2001c293048a) (w 0x39409481e10566 0x9bc17280cb000e 0x514149838b00b2 0xc1098245001a))) (q (q (w 0x7540804003814e 0xe4c036810b04a6 0x8a402f838b072e 0x29c02b800302c6) (w 0xf9c1fb4003871a 0xe141898335029e 0x18c0c982fb0712 0x6941c4400f801a)) (q (w 0x18c0c982fb001e 0x8341f0400f801a 0xfe14081c48047 0xd141ce814b0256) (w 0xe241c1831b0626 0x18c00782fb0726 0xf2007c00d0326 0x53c0468121015e)))))))) (q (q (q (q (q (q (q (w 0x1b618982f30296 0xa60a5803f0051 0xa0c09180650001 0x8e01182848003) (w 0x77412c8109034d 0xd3c000802304fe 0xc4416382e1005a 0xdf41698029061e)) (q (w 0x1b4193833b0692 0xbc1328063044a 0xd40e584088003 0x16417482e50196) (w 0x99400083930426 0x10c0c98209001e 0xe340a282930716 0x91400682050722))) (q (q (w 0x102a000c003072e 0x3c404f83c902ee 0x8e1098173004e 0x262013c3cb0719) (w 0x5ac008802700ae 0x46149838d048a 0x9c40e5801b04f9 0x4f40138247021e)) (q (w 0x8c008828f00ae 0xe34149800102d6 0x60018397048a 0x413980810719) (w 0xb0c05d83148023 0x42c139800d044a 0x6e00080110716 0xcb4011c19f0801)))) (q (q (q (w 0x50c09e80890232 0x42c02b801b02fe 0x18c1c680110716 0x3400182050722) (w 0xa41c940118002 0xe6c0d880ad07c6 0xbac0a38139068a 0x18c196819f05da)) (q (w 0x3a00dc10b001a 0xf7c056823504ca 0x50408c828f0046 0x5fc0c3801b0112) (w 0x15c08582a90526 0x4008816b0716 0x34102839100c6 0x8e2007c38d0006))) (q (q (w 0xa4c147839f03a2 0x1fc05d83928037 0x2b400d8141031a 0x3419683df0112) (w 0x5ac1c5810b04e6 0xc64201401b80ae 0x42c007801b058e 0x440b582a90716)) (q (w 0xc1c6800d0002 0xe02b838c8003 0xe42007c30d0405 0xb5c185401180be) (w 0x340008185080a 0x5ac1c640018022 0x78c03481fc801b 0xd9c1ce833c8023))))) (q (q (q (q (w 0x65c0cc81ba8037 0xd9c1ce835706fe 0x8e1518365074a 0xe32014c3d10719) (w 0x4fc1c6402d8252 0xfe051838c806b 0xe3202bc1610719 0x5041c6405982ce)) (q (w 0x1960a1838c80bf 0xe32029c0530719 0x5941c6404d809a 0x1b6092838c80d3) (w 0xe3203fc1270719 0x27c1c640818316 0x27e097816c8133 0xe32051c3cf0719))) (q (q (w 0x55c1c640a7876a 0x2ce1dd838c8153 0xe3205dc3ed0719 0xecc1c640bd87d6) (w 0x116022838c8183 0xe32055c0ab0719 0xd841c640c5867e 0x25e04b838c8197)) (q (w 0xe32068c13b0719 0x841c640a5814a 0x27604e838c8043 0xe3206bc1790719) (w 0x20402f401f803e 0xe741b5407f80fe 0x36614580348103 0xe82045c08b05f1)))) (q (q (q (w 0xe9417a83c3059e 0xd941658209073a 0x38e14f822d06ce 0xe2a072c3a50741) (w 0x2641c540df81be 0x3c61a882dc8133 0xbea079c3d90715 0xa5c05940f5807a)) (q (w 0x45407283968167 0x1441958365072a 0xfc01c80070546 0x11402b818f0306) (w 0x146036829d00e2 0x15e03680bb0195 0x25c07f80ab0075 0xdc0c1815b0196))) (q (q (w 0xde02980bd007e 0xee0368057036a 0x6d4054817f06d1 0x56407f808680af) (w 0x2740c180270156 0x14c05e803f01a2 0x74043403f80da 0x75c088819d000e)) (q (w 0x1b407183970196 0x15c01f829b072a 0x7602883910076 0x1c05180ed07e5) (w 0x14c02680270072 0x57c05d81830336 0xe6414b80290166 0xda014c01d00da)))))) (q (q (q (q (q (w 0xa41cc81b5052e 0x20a00ec01d00da 0xe4a014c08502a6 0x99c1ca802104a6) (w 0x67c15c4037872e 0xd9c1ce803706fe 0x7402c83990542 0x8400d8392806f)) (q (w 0xd6c01b83e9072a 0xe5c08582a106da 0x1641cc80690716 0x85c0824021803a) (w 0x17c03f8027029a 0xcb41ef8089015a 0xdbc1b282f3074a 0xe2c0368003054a))) (q (q (w 0x7402c839900d2 0x6841c040378042 0x7402c8399006e 0xe408a807a806f) (w 0xa4204807c8073 0x12c0ec802502e2 0x5fc0d180c50112 0xdc10383690006)) (q (w 0x1641cc80690716 0x2e200ec021003a 0x9441c5402184d6 0xa604d838a804b) (w 0xe2a01bc24f0715 0x90c1c5403b849a 0x12e0b4838a807f 0xe2a028c1170715)))) (q (q (q (w 0xcc1c54057821e 0xc6018838a8067 0xe2a02fc0bf0715 0x30c1c540698142) (w 0x36006838a80f7 0xe2a03ec0dd0715 0x33c066408381b6 0x21e067816e810b)) (q (w 0xda204bc0cf013d 0x3f407a409b830a 0x2760a5814f0242 0x272032c00300c9) (w 0x2760c982fb05a6 0x5a03dc07b000d 0xf7c06a80b70016 0x6cc19a82ef050e))) (q (q (w 0x2e19281f3005e 0x4d200bc17f00c9 0xef2032c047023e 0x1a601f821300d2) (w 0x27204fc1ad0601 0xd94189839d074a 0x1a04ec36f06ce 0x29a050c35307b6)) (q (w 0x21200ac053002a 0x1ac117815d0206 0x19c03e4053825a 0xe52033c15902be) (w 0x862004c0010012 0x96c1f2825b012a 0xa403d406b8312 0x4840ba402980ce))))) (q (q (q (q (w 0xbfc17180e100f2 0xec0414067821a 0x76402040798132 0xfc10f404180a2) (w 0x1ee0c183be807f 0xa54000800500a5 0x14e0188006800b 0xa640378069000d)) (q (w 0xc141fd406983be 0x1f6102839880df 0x1a02ac055013d 0x1d413b40838372) (w 0x46c0c9806f05ae 0x6f413a406f830a 0x2161338253067a 0x44003804f013d))) (q (q (w 0x1f414a820b03f6 0x2141c940118732 0x440008395072e 0x1bc1c740118732) (w 0x92c027c3dd0096 0x1c410581fe80df 0x1bc12583dd012e 0x13e012804e80df)) (q (w 0x4cc03281c50161 0x24410783d5011a 0xb6c1a383950726 0xae41be837b05e6) (w 0xe64000802f030a 0xe64008804f00de 0x99c1d7817c8023 0x84c01f404f8366)))) (q (q (q (w 0x19609980b0807f 0xe7402380eb00cd 0xc2c08980fb0606 0x10140c98317001e) (w 0x3e0c2811b00c6 0x1dc0c282d705bd 0x1be0ce821a80cf 0x2e005837b0571)) (q (w 0x12c02783750571 0xe440c28009071e 0xe6400083950022 0x3bc0054009872e) (w 0x41ca81850216 0xe6400480110722 0x8240074009872e 0xcc020400b8086))) (q (q (w 0x460088390801f 0x37c037802900f5 0xcc029402980a2 0x3c00340298052) (w 0x24139800a809f 0x6d2005c38f0022 0x12c0eb8029001e 0xe64012800b052e)) (q (w 0x41ca400b8012 0xb6c032400f8732 0x24410781af00d6 0xf12014c0470676) (w 0xdec19281f3046e 0x11e0d982090572 0xb0404581910291 0xe1c1b581c9032a))))))) (q (q (q (q (q (w 0xce418d82f3073a 0xc840fb833b0666 0xec2025c1850366 0x6140f882b90506) (w 0x22c0ca808e80a3 0xbcc16d8081070e 0xcec19983390636 0x18403a8051030a)) (q (w 0x1240144051805e 0x14403381f70096 0x241398185008e 0x2c00781b3005e) (w 0x1e2004c09b0022 0x2402b805f0062 0x3e004801c8017 0x340794011871e))) (q (q (w 0x7bc063401d8012 0xe740dd81210296 0x101c01f40298412 0x6201fc0090132) (w 0x2c00381ad0066 0x11403f803901ce 0x6600480990006 0xb6016804d0069)) (q (w 0x661c88019072d 0x1a2019c19307f9 0xe5401f801f0416 0x2413980990066) (w 0xe5200cc0190722 0xe5c01d82a7039a 0x7e00c82a306ca 0xe9c13480930051)))) (q (q (q (w 0xc4c15380230326 0xe941b3839d06de 0xa8c1b6835b06ca 0xe6400f8019042a) (w 0x7e004802c8033 0xbc06981a306d1 0xa841b782f3072a 0xf405783de8047)) (q (w 0xbec03981810346 0xe741d2819306d2 0xd9c1b2831b05e6 0x8c11282a306de) (w 0x2400b84028047 0xc6c179832d0112 0x8c152810b06de 0xe6400c8145010e))) (q (q (w 0x20a00bc00f071e 0x81402a8009008a 0xc06c4019802e 0x5c04c800d003a) (w 0x641c8401d8012 0x304203821e8033 0xc013800b0012 0x29404c801f000e)) (q (w 0x2400b800d006e 0xdc00e809901ae 0xe0048017001a 0x6400b800101d1) (w 0xe007838f0006 0x1b2003c0ad0639 0x24051400b8012 0x660048044802f))))) (q (q (q (q (w 0x3200ec00900b1 0x2400a400d8012 0x5fc04480168013 0x13c0188040802b) (w 0x68c01540178032 0x17416980170572 0xd9c18982f3073a 0xe5c0c982a306de)) (q (w 0xe4c1c783990722 0xa8a007c00f0006 0x3c1c983990036 0x341ee400f8006) (w 0x5e0078391004a 0xe4400b82c3055d 0x282006c00f001a 0x3c40a740098012))) (q (q (w 0x7f40fc805b0362 0xe241d34017816a 0x53c00b8313040e 0x2200bc193016a) (w 0xe3c005801d000a 0x8140e7805b002e 0xe4c107829503be 0x340078001072a)) (q (w 0x272002c3910006 0x64c17d8147044e 0xdbc189839300c6 0x141518365074a) (w 0x51a004c0110006 0x18c1cd83a50652 0xb42006c193000a 0x83c15c82590042)))) (q (q (q (w 0xdd400280430726 0x41ca800d0686 0x241cc80110006 0x4c06481ba8013) (w 0xcc41b7831300c6 0x3e41b3839d06ba 0xd6c1298365074a 0x24002829f06da)) (q (w 0x1600880030726 0xe4c00683750679 0x141cc8001072a 0xe82006c0030012) (w 0xebc1d2822b000e 0xe4c000839504ce 0xa5c00e800b0012 0x141cc800d071e))) (q (w 0x541fa40078006 0x1c1ba834306ba 0x41ca800d071e 0x2412980050732) (w 0x30726 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2652399 : (runProg 5 (evenMask 217) (s2652399,get4 s2652399 0) p2652399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u79 := (R (R (R Z3972 u15 15) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u62 := (R (R (R Z4139 u48 48) u112 112) u126 126)
  have u103 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u109 109) u117 117)
  have u39 := (R u103 Z1958 103)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have good : Claims4 f s2652399 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2221,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R u79 (R Z771 u71 71) 79) u80 80),(R u57 Z2927 57),(R (R u79 (R Z771 u71 71) 79) u80 80),(R (R u79 (R Z771 u71 71) 79) u80 80)⟩,⟨(R u85 Z1157 85),Z3563,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3881,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2591 u122 122),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z925,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z925,Z925⟩,⟨(R u57 Z1248 57),Z3652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u32 (R u16 Z1614 16) 32)⟩,⟨⟨(R (R u72 (R Z404 u71 71) 72) u80 80),Z2675,(R (R u72 (R Z404 u71 71) 72) u80 80),(R (R u72 (R Z404 u71 71) 72) u80 80)⟩,⟨Z969,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z969,Z969⟩,⟨(R Z1339 u122 122),Z3773,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨⟨(R u12 Z521 12),(R (R (R Z2803 u102 102) u117 117) u126 126),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3437,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1392,Z3841,Z1392,Z1392⟩,(R u121 (R u106 Z2100 106) 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z2394 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R u121 Z2937 121),Z883,Z883⟩,⟨(R u32 Z1193 32),Z3572,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u62 Z1518 62),Z3886,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z2615 u52 52) u59 59),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R Z930 u81 81),Z3098,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u121 Z1271 121),Z3661,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u36 Z1728 36)⟩,⟨⟨(R u12 Z473 12),Z2682,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z982,Z3319,Z982,Z982⟩,⟨(R (R Z1363 u28 28) u59 59),Z3783,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R u37 Z1911 37)⟩,⟨⟨(R u79 Z551 79),(R u63 Z2815 63),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u21 Z1080 21),Z3501,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1429,Z3860,Z1429,Z1429⟩,(R u110 (R u106 Z2154 106) 110)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,(R (R u121 Z2945 121) u122 122),Z898,Z898⟩,⟨(R u72 Z1218 72),Z3578,(R u72 Z1218 72),(R u72 Z1218 72)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z4124 u48 48) u112 112),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u72 Z173 72),Z2630,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z943,(R Z3102 u122 122),Z943,Z943⟩,⟨(R (R Z1310 u28 28) u58 58),Z3716,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,Z1765⟩,⟨⟨(R u106 Z495 106),Z2691,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1013 u28 28) u52 52),Z3325,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1369,Z3792,Z1369,Z1369⟩,(R u103 (R u101 Z1996 101) 103)⟩,⟨⟨(R u79 Z557 79),Z2839,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u85 Z1108 85),Z3512,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u21 Z1449 21),Z3866,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨⟨Z87,(R (R Z2563 u52 52) u58 58),Z87,Z87⟩,⟨Z920,(R u121 Z3039 121),Z920,Z920⟩,⟨Z1235,Z3617,Z1235,Z1235⟩,⟨(R u63 Z1571 63),(R (R Z4138 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z2644,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z954,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z954,Z954⟩,⟨Z1325,Z3722,Z1325,Z1325⟩,(R u103 Z1809 103)⟩,⟨⟨(R u106 Z505 106),(R u62 Z2770 62),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1037,Z3333,Z1037,Z1037⟩,⟨Z1388,Z3827,Z1388,Z1388⟩,(R u103 (R u72 Z2047 72) 103)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z2885 u52 52) u64 64),(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1131 21),Z3521,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1482 85),Z3875,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2222,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u79 (R Z772 u71 71) 79) u80 80),(R u57 Z2928 57),(R (R u79 (R Z772 u71 71) 79) u80 80),(R (R u79 (R Z772 u71 71) 79) u80 80)⟩,⟨(R u85 Z1166 85),Z3564,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u62 Z1507 62),Z3882,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2592 u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z926,Z926⟩,⟨(R u57 Z1251 57),Z3653,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u32 (R u16 Z1620 16) 32)⟩,⟨⟨(R u1 Z408 1),Z2677,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z970,(R (R (R (R Z3314 u96 96) u112 112) u126 126) u127 127),Z970,Z970⟩,⟨(R Z1340 u122 122),Z3775,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨⟨(R u12 Z522 12),(R (R (R Z2804 u102 102) u117 117) u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u85 Z1062 85),Z3443,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1393,Z3854,Z1393,Z1393⟩,(R u121 Z2106 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u103 (R u79 Z2426 79) 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R u121 Z2938 121),Z894,Z894⟩,⟨(R u32 Z1200 32),Z3574,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u78 Z1532 78),(R (R Z4025 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z2616 u52 52) u59 59),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z932 u81 81),(R Z3099 u122 122),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u121 Z1274 121),Z3668,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z1737 u33 33) u42 42)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z2684,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨(R Z983 u81 81),Z3321,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3784,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,(R u103 (R u101 Z1985 101) 103)⟩,⟨⟨Z554,(R u63 Z2824 63),Z554,Z554⟩,⟨(R u21 Z1083 21),Z3508,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1435,Z3861,Z1435,Z1435⟩,(R u106 Z2158 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2516 121),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R u121 Z3027 121),Z899,Z899⟩,⟨Z1221,Z3579,Z1221,Z1221⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z4133 u48 48) u112 112),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u72 Z179 72),Z2641,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z944,(R (R (R (R Z3155 u109 109) u117 117) u126 126) u127 127),Z944,Z944⟩,⟨(R (R Z1311 u28 28) u58 58),Z3718,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,(R u36 Z1773 36)⟩,⟨⟨(R u78 Z502 78),(R u62 Z2764 62),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R Z1014 u28 28) u52 52),Z3327,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1373,Z3810,Z1373,Z1373⟩,(R u103 (R Z2009 u71 71) 103)⟩,⟨⟨Z558,Z2859,Z558,Z558⟩,⟨(R u85 Z1109 85),Z3515,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u21 Z1452 21),Z3868,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨⟨Z88,(R (R Z2565 u52 52) u58 58),Z88,Z88⟩,⟨Z921,(R u121 Z3040 121),Z921,Z921⟩,⟨(R u57 Z1239 57),Z3619,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u79 Z1591 79)⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u80 80),Z2645,(R (R u72 (R Z400 u71 71) 72) u80 80),(R (R u72 (R Z400 u71 71) 72) u80 80)⟩,⟨Z956,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z956,Z956⟩,⟨(R Z1336 u122 122),Z3724,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z1811⟩,⟨⟨Z512,(R u62 Z2771 62),Z512,Z512⟩,⟨Z1038,Z3339,Z1038,Z1038⟩,⟨Z1389,Z3829,Z1389,Z1389⟩,(R u57 Z2076 57)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z2900,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1133 21),Z3524,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1490 85),Z3876,(R u85 Z1490 85),(R u85 Z1490 85)⟩,Z2218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u106 Z2252 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u79 (R Z774 u71 71) 79) u80 80),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u79 (R Z774 u71 71) 79) u80 80),(R (R u79 (R Z774 u71 71) 79) u80 80)⟩,⟨(R Z1180 u71 71),Z3566,(R Z1180 u71 71),(R Z1180 u71 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3883,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩,⟨⟨Z141,Z2594,Z141,Z141⟩,⟨Z927,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z927,Z927⟩,⟨(R u121 Z1265 121),Z3654,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨⟨Z455,Z2678,Z455,Z455⟩,⟨Z971,Z3317,Z971,Z971⟩,⟨Z1341,Z3776,Z1341,Z1341⟩,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u53 53)⟩,⟨⟨Z532,Z2806,Z532,Z532⟩,⟨(R u85 Z1066 85),Z3495,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1422,Z3858,Z1422,Z1422⟩,(R u106 Z2145 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z896,(R u121 Z2942 121),Z896,Z896⟩,⟨(R Z1205 u8 8),Z3575,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u78 Z1543 78),(R (R Z4041 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z2618 u52 52) u59 59),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z936,(R Z3100 u122 122),Z936,Z936⟩,⟨(R u121 Z1277 121),Z3670,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u106 Z1758 106)⟩,⟨⟨(R u78 Z491 78),Z2686,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z985 u81 81),Z3322,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3787,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,(R u103 (R u101 Z1986 101) 103)⟩,⟨⟨(R u79 Z555 79),(R (R Z2829 u39 39) u53 53),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u85 Z1103 85),Z3509,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3862,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,(R (R u106 Z2167 106) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2541,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,(R u121 Z3028 121),Z901,Z901⟩,⟨(R u72 Z1224 72),Z3591,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z4134 u48 48) u112 112),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z2642,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z945,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z945,Z945⟩,⟨(R (R Z1312 u28 28) u58 58),Z3719,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u36 Z1774 36)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R u62 Z2767 62),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R (R Z1015 u28 28) u52 52),Z3328,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1375,Z3823,Z1375,Z1375⟩,(R u36 Z2023 36)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z2880 u52 52) u64 64),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u85 Z1111 85),Z3517,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1470 u61 61),Z3873,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2588 u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,(R u121 Z3041 121),Z923,Z923⟩,⟨(R u57 Z1242 57),Z3620,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u79 Z1596 79)⟩,⟨⟨(R (R u72 (R Z401 u71 71) 72) u80 80),Z2646,(R (R u72 (R Z401 u71 71) 72) u80 80),(R (R u72 (R Z401 u71 71) 72) u80 80)⟩,⟨(R Z962 u17 17),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1337 u122 122),Z3756,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u36 Z1819 36)⟩,⟨⟨(R u12 Z515 12),(R Z2776 u53 53),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1040,Z3417,Z1040,Z1040⟩,⟨Z1390,Z3830,Z1390,Z1390⟩,(R u57 Z2080 57)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z2908,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1142 21),Z3525,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u85 Z1493 85),Z3879,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2219⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2382,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R u79 (R Z775 u71 71) 79) u80 80),(R u121 Z2936 121),(R (R u79 (R Z775 u71 71) 79) u80 80),(R (R u79 (R Z775 u71 71) 79) u80 80)⟩,⟨Z1182,Z3570,Z1182,Z1182⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3885,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩,⟨⟨(R u12 Z149 12),Z2613,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z929,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z929,Z929⟩,⟨(R u121 Z1268 121),Z3660,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u36 Z1724 36)⟩,⟨⟨(R u12 Z462 12),Z2680,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z980,Z3318,Z980,Z980⟩,⟨Z1352,Z3778,Z1352,Z1352⟩,(R u37 Z1906 37)⟩,⟨⟨(R u79 Z550 79),(R u63 Z2811 63),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3500,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1424,Z3859,Z1424,Z1424⟩,(R u110 (R u106 Z2148 106) 110)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z2490 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R u121 Z2943 121),Z897,Z897⟩,⟨Z1215,Z3577,Z1215,Z1215⟩,⟨Z1553,(R (R Z4056 u48 48) u112 112),Z1553,Z1553⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z2619 u52 52) u59 59),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z941,(R Z3101 u122 122),Z941,Z941⟩,⟨Z1288,Z3689,Z1288,Z1288⟩,(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z2688,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z989,Z3323,Z989,Z989⟩,⟨(R (R Z1366 u28 28) u59 59),Z3789,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R u103 (R u101 Z1995 101) 103)⟩,⟨⟨(R u79 Z556 79),(R u103 Z2838 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1107 85),Z3510,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R Z1445 u76 76) u96 96),Z3864,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,Z2183⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2562 u52 52) u58 58),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z906 u17 17),(R u121 Z3029 121),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u72 Z1227 72),Z3614,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨(R u63 Z1566 63),(R (R Z4137 u48 48) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z2643,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z946,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z946,Z946⟩,⟨(R (R Z1314 u28 28) u58 58),Z3721,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,(R u103 Z1808 103)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R u62 Z2768 62),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1020,Z3331,Z1020,Z1020⟩,⟨Z1377,Z3825,Z1377,Z1377⟩,(R (R (R Z2035 u8 8) u39 39) u48 48)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z2881 u52 52) u64 64),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),Z3519,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u85 Z1478 85),Z3874,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2589 u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z924,Z924⟩,⟨(R u57 Z1245 57),Z3632,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u32 (R u16 Z1609 16) 32)⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u80 80),Z2674,(R (R u72 (R Z403 u71 71) 72) u80 80),(R (R u72 (R Z403 u71 71) 72) u80 80)⟩,⟨Z968,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z968,Z968⟩,⟨(R Z1338 u122 122),Z3763,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨⟨(R u12 Z516 12),Z2792,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1041,Z3433,Z1041,Z1041⟩,⟨Z1391,Z3835,Z1391,Z1391⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u110 (R u78 Z706 78) 110),(R u57 Z2926 57),(R u110 (R u78 Z706 78) 110),(R u110 (R u78 Z706 78) 110)⟩,⟨(R u85 Z1156 85),Z3546,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1500,Z3880,Z1500,Z1500⟩,Z2220⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2652399 ok2652399)
