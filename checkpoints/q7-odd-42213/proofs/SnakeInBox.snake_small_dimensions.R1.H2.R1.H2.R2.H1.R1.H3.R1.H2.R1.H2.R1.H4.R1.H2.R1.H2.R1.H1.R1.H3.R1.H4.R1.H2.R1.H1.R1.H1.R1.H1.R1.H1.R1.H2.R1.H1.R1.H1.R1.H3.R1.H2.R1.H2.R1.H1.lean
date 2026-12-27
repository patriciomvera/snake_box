import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 1695823) (lf 7382745150)) (node (lf 11342585993) (lf 12282405043) (lf 52232641470487) (lf 3342701)) (node (lf 87970997764232) (lf 4362592311) (lf 59380406698020) (lf 11275165736)) (node (lf 6641602578041397330052) (lf 8412634141899923931268) (lf 62129856897103) (lf 116561655005256))) (node (node (lf 2483101701) (lf 4228259887) (lf 16040845519) (lf 3293443)) (node (lf 2951695242168969035784) (lf 103366241173652) (lf 6510321755) (lf 9664380944)) (node (lf 414364153214615572) (lf 35738356260897) (lf 60480052543558) (lf 15772057652)) (node (lf 127005338443943) (lf 1646665) (lf 62129789599792) (lf 14227996756))) (node (node (lf 1105927) (lf 16040452239) (lf 123709085573321) (lf 3244331)) (node (lf 7748434236364146507923) (lf 1107989974220062870) (lf 6510338139) (lf 1597475)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 136904835915945) (lf 136351656640566)) (node (lf 22542538801160) (lf 647245) (lf 1859795) (lf 136354475212896))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 14698586323) (lf 3195211)) (node (lf 954862087049461892) (lf 4094074925) (lf 53332488618016) (lf 917539)) (node (lf 55528088969221) (lf 46734143692805) (lf 1941739) (lf 13423370312)) (node (lf 385069) (lf 5436448837) (lf 16980599003) (lf 2064491)))) (node (node (node (lf 1106053) (lf 3984766962290204639244) (lf 6375989319) (lf 141304224555201)) (node (lf 7379454313395251101828) (lf 12282388627) (lf 51682885648406) (lf 3252619)) (node (lf 10738647176) (lf 516155) (lf 130307766132901) (lf 16912810024)) (node (lf 30239724216359) (lf 56630687899719) (lf 7449927759) (lf 126457259802696))) (node (node (lf 4630814725) (lf 7449468967) (lf 62127843434569) (lf 3211529)) (node (lf 7674638247921714299016) (lf 1499191) (lf 6241820749) (lf 15771762704)) (node (lf 270353) (lf 35738289143856) (lf 135805324288167) (lf 105565330604086)) (node (lf 100617059360903) (lf 40136872591368) (lf 1007667) (lf 15301640278))) (node (node (lf 2617434119) (lf 62125695688745) (lf 114912724066449) (lf 3244337)) (node (lf 46732801122323) (lf 4501284810151336230938) (lf 6510338135) (lf 14227767331)) (node (lf 319523) (lf 1153027620096835744) (lf 128108474212521) (lf 109964048269376)) (node (lf 92919941079177) (lf 12175328519692063703106) (lf 16712130791) (lf 15772450916))) (node (node (lf 40134925950981) (lf 106114751766673) (lf 50583239802948) (lf 3178833)) (node (lf 47832446984211) (lf 106115557138605) (lf 1153045214564941984) (lf 2064547)) (node (lf 88253503491431971867082756) (lf 55531042021381) (lf 1941613) (lf 1597526)) (node (lf 1417379) (lf 7315497029) (lf 139104127525053) (lf 16913465464)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 7449731087) (lf 141303889002688)) (node (lf 112161729912964) (lf 33538661720085) (lf 1794139) (lf 10939924496)) (node (lf 745499) (lf 106115691405495) (lf 1062977070778040484) (lf 13087703092)) (node (lf 56627600613383) (lf 98531217785703672605851654) (lf 131407344877774) (lf 136352864600136))) (node (node (lf 13221568645) (lf 11879702695) (lf 62128917192781) (lf 3326245)) (node (lf 1204243) (lf 34088551858198) (lf 123709890928845) (lf 11274616867)) (node (lf 6509830161) (lf 35738154827808) (lf 8781695141208057757862) (lf 116560447045686)) (node (lf 6715398561535624495238) (lf 128107132035271) (lf 67076786634802) (lf 917590))) (node (node (lf 11208302727) (lf 35737416605713) (lf 1008921229322190992) (lf 3178821)) (node (lf 46732801122309) (lf 16845889723) (lf 6376054863) (lf 15033172003)) (node (lf 1368227) (lf 811075) (lf 1049465172316979368) (lf 125357211287616)) (node (lf 128104447385737) (lf 1925325) (lf 141303956300009) (lf 15435915366))) (node (node (lf 9731907719) (lf 864788446912544912) (lf 121510330785941) (lf 3318163)) (node (lf 47832446984199) (lf 864795044787683500) (lf 6913040483) (lf 11274838056)) (node (lf 95119098552453) (lf 125907840344261) (lf 13429734148749316948012) (lf 15435874371)) (node (lf 1532079) (lf 15906513101) (lf 1139548160517701820) (lf 1532079)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 16040730831) (lf 3195139)) (node (lf 113261375783055) (lf 32988905898004) (lf 4501428942933745877018) (lf 105562780467216)) (node (lf 6241394709) (lf 105565935550638) (lf 1892455) (lf 123157382692916)) (node (lf 88859811084653856798556166) (lf 127007083520135) (lf 62129856716849) (lf 125358553464916))) (node (node (lf 11074183301) (lf 11745419407) (lf 62127843385361) (lf 3309863)) (node (lf 10134659219) (lf 855784546461073558) (lf 1008927827197329612) (lf 12214255651)) (node (lf 6510092321) (lf 141300197728433) (lf 136904835916005) (lf 126456051843126)) (node (lf 26940786663461) (lf 936859236700815496) (lf 2023603) (lf 126458870415456))) (node (node (lf 13355835527) (lf 62125695639569) (lf 5704933395) (lf 3227975)) (node (lf 12147925125) (lf 4094124085) (lf 53332622934096) (lf 15435874339)) (node (lf 29140078370853) (lf 1859779) (lf 893035) (lf 12885819456)) (node (lf 8560081976655523119240) (lf 1794243) (lf 17181909224) (lf 16913317990))) (node (node (lf 110512261111943) (lf 3557187603) (lf 120960574963860) (lf 3342691)) (node (lf 10805764245) (lf 4362592315) (lf 1876069) (lf 11274993704)) (node (lf 125905424130181) (lf 125908377247941) (lf 1067481769849749676) (lf 917571)) (node (lf 1053944579064430754) (lf 13758931085) (lf 7449862207) (lf 1053944579064430754))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 5436465223) (lf 67077592039486)) (node (lf 13490069641) (lf 12550840499) (lf 47834326425623) (lf 3211631)) (node (lf 87970997764232) (lf 4362592303) (lf 55531914428452) (lf 15771959336)) (node (lf 8412490009117514285188) (lf 8412670172895966150788) (lf 62129856897071) (lf 13422477384))) (node (node (lf 4630585349) (lf 7449485359) (lf 16040714383) (lf 3326211)) (node (lf 114910844690577) (lf 99517749035156) (lf 6241869909) (lf 123154966773776)) (node (lf 414364153214566412) (lf 35738356162593) (lf 60480052543526) (lf 12080513076)) (node (lf 100616656707719) (lf 40136939708425) (lf 62129655382064) (lf 136353669906516))) (node (node (lf 1543577607) (lf 8781505959783715618958) (lf 114912858284177) (lf 3309867)) (node (lf 1220629) (lf 9076653868811560468630) (lf 6510338139) (lf 1597603)) (node (lf 123158188531856) (lf 1153027620231151776) (lf 128108608430249) (lf 16912924726)) (node (lf 26391030841352) (lf 745551) (lf 1859763) (lf 16913268832))) (node (node (lf 1122313) (lf 97318524493969) (lf 14295916691) (lf 3244363)) (node (lf 1237015) (lf 106115557187765) (lf 141302345474209) (lf 1335408)) (node (lf 29140078338053) (lf 55530236715013) (lf 1958123) (lf 14227767363)) (node (lf 876603) (lf 6241787981) (lf 16980598971) (lf 2064619)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 7449731143) (lf 141303956119745)) (node (lf 3020038157) (lf 6863008549520194945170) (lf 47834259308566) (lf 3187075)) (node (lf 10738630792) (lf 4228309039) (lf 128108474179749) (lf 100067638165556)) (node (lf 56628003282983) (lf 47833655336967) (lf 7449927727) (lf 13422649416))) (node (node (lf 9463472261) (lf 4228243471) (lf 62128917192783) (lf 3326217)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 123709890978005) (lf 9664593936)) (node (lf 532513) (lf 35738289143840) (lf 128108608413863) (lf 12214362166)) (node (lf 127005875364007) (lf 43985364631560) (lf 811091) (lf 15435874390))) (node (node (lf 4764917767) (lf 62126769446959) (lf 123709085524113) (lf 3227955)) (node (lf 3556941829) (lf 12819341499) (lf 6510338127) (lf 14228414548)) (node (lf 417827) (lf 565315) (lf 136904835670185) (lf 116561118134336)) (node (lf 128104447402149) (lf 1695949) (lf 16712130743) (lf 15301738596))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 50583239802900) (lf 3211601)) (node (lf 3691175943) (lf 139101174472885) (lf 9445746397716005126304) (lf 98967321215016)) (node (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 62129722662989) (lf 15033172035)) (node (lf 1532077) (lf 7315628109) (lf 1153060609606910172) (lf 1532077)))) (node (node (node (lf 1335431) (lf 11611185293) (lf 4058707078566841466894) (lf 1157563659344150720)) (node (lf 96216999387271) (lf 32988906012708) (lf 6241869907) (lf 92368640737296)) (node (lf 14631256219) (lf 106115691372719) (lf 1044961022799544484) (lf 109963242962996)) (node (lf 56628540203047) (lf 98531217821735768159698950) (lf 131407344681134) (lf 16913072200))) (node (node (lf 10000375941) (lf 12819243183) (lf 62127843418129) (lf 3162407)) (node (lf 1543675923) (lf 30239925518358) (lf 139103322218709) (lf 11275624488)) (node (lf 6510092321) (lf 106115691421873) (lf 9076843046387410583718) (lf 12214517814)) (node (lf 8486285992611741450374) (lf 128107132035269) (lf 2056439) (lf 16643981398))) (node (node (lf 13355786375) (lf 62126769446957) (lf 1728595) (lf 3227973)) (node (lf 12147925139) (lf 1548349) (lf 778327) (lf 15033720928)) (node (lf 1466531) (lf 1614019) (lf 1117020816129196200) (lf 126456722931776)) (node (lf 128104984289417) (lf 1695939) (lf 140754200477928) (lf 15772467302))) (node (node (lf 110510650499207) (lf 1466419) (lf 117112149942421) (lf 3162467)) (node (lf 12282159251) (lf 1135012671898730668) (lf 106993846205060452603936802) (lf 13087604776)) (node (lf 125905692598437) (lf 125908377215173) (lf 13429720636300764741676) (lf 15436636262)) (node (lf 1925295) (lf 14027432077) (lf 1153060608667254972) (lf 1925295)))) (node (node (node (lf 873787397950718084) (lf 15906218125) (lf 14966972615) (lf 3227907)) (node (lf 113261375774854) (lf 103915996995749) (lf 14832853203) (lf 13087408144)) (node (lf 6241624097) (lf 105015844192430) (lf 61029808365639) (lf 125356405981236)) (node (lf 88859811120685952352403462) (lf 127007486173319) (lf 62129722499121) (lf 126458065109076))) (node (node (lf 13221666949) (lf 16040452263) (lf 62128917192721) (lf 3326247)) (node (lf 14161191059) (lf 1107989974220161190) (lf 1135030266232520908) (lf 12215148598)) (node (lf 12953329809) (lf 141300197728417) (lf 128108608659657) (lf 12214689846)) (node (lf 22542605918217) (lf 1044945627757707400) (lf 2056419) (lf 15033262176))) (node (node (lf 11208417415) (lf 62126769446929) (lf 6107619411) (lf 3293511)) (node (lf 14295408773) (lf 35738221977645) (lf 436900847076114464) (lf 15436374118)) (node (lf 55528357437477) (lf 1613893) (lf 909419) (lf 136352327729216)) (node (lf 1044928033423917192) (lf 1925339) (lf 2056315) (lf 917611))) (node (node (lf 9731907717) (lf 3959873587) (lf 117112082825364) (lf 3178861)) (node (lf 10134659209) (lf 4362592315) (lf 55531981545509) (lf 123156577386536)) (node (lf 125906229502117) (lf 117111747289221) (lf 1135037413930401964) (lf 1597552)) (node (lf 1417261) (lf 15906611405) (lf 8188182622) (lf 1417261))))) (node (node (node (node (lf 155655) (lf 7315234853) (lf 6376005711) (lf 141304224751841)) (node (lf 110512261177481) (lf 12148170899) (lf 52232641372183) (lf 3285391)) (node (lf 10738647188) (lf 532543) (lf 59380406452260) (lf 11275206696)) (node (lf 8412526040113556504708) (lf 1630279) (lf 7584211023) (lf 123158724870216))) (node (node (lf 2483200005) (lf 4228243495) (lf 1712209) (lf 3350935)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 6510321749) (lf 125353990062096)) (node (lf 4228079639) (lf 35738221944865) (lf 56631426072614) (lf 136351522422836)) (node (lf 127005875314855) (lf 44535120453641) (lf 1007715) (lf 16913170516))) (node (node (lf 2617319431) (lf 1450033) (lf 123709085573265) (lf 3326251)) (node (lf 3556941843) (lf 4228358203) (lf 53332690001999) (lf 13422362659)) (node (lf 1335331) (lf 9445602264933595480224) (lf 136904835899593) (lf 12885450816)) (node (lf 26391030824968) (lf 876623) (lf 1728691) (lf 126459138850916))) (node (node (lf 40133315338247) (lf 106114751783057) (lf 1744981) (lf 3293515)) (node (lf 3691175955) (lf 139101174472891) (lf 1153045214564942032) (lf 16644333688)) (node (lf 55528894341157) (lf 55531042086981) (lf 1925347) (lf 14228676692)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 141304224768221) (lf 16643981424)))) (node (node (node (lf 1335429) (lf 11879686285) (lf 5302181903) (lf 141304157634784)) (node (lf 5167521805) (lf 1482805) (lf 51682885550102) (lf 3219847)) (node (lf 221203) (lf 516151) (lf 130307497435301) (lf 105565196386356)) (node (lf 30239321546759) (lf 56630687948871) (lf 110620845065368920025317422) (lf 15772221512))) (node (node (lf 10000343173) (lf 7449600047) (lf 53331750395977) (lf 3178789)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 139103322218715) (lf 136349106503696)) (node (lf 794657) (lf 292768064666468384) (lf 9076870068535266394310) (lf 13087719478)) (node (lf 127005338427527) (lf 43985364615176) (lf 811059) (lf 876630))) (node (node (lf 4765048839) (lf 35737416605737) (lf 1008921229322191048) (lf 3277107)) (node (lf 5704425477) (lf 12685107355) (lf 794719) (lf 704547)) (node (lf 811043) (lf 581699) (lf 1117020816129425608) (lf 12885606464)) (node (lf 128104984289447) (lf 1679555) (lf 16577781943) (lf 136354743648356))) (node (node (lf 9740061023700435124228) (lf 864788446912544936) (lf 46734747664404) (lf 3293521)) (node (lf 5838659591) (lf 139101174472877) (lf 1153045214564843680) (lf 100066832859176)) (node (lf 88255274414894044026257412) (lf 97926681079912863791333380) (lf 62129722662957) (lf 15033983072)) (node (lf 1925293) (lf 14027432133) (lf 1153060609606910140) (lf 1925293)))) (node (node (node (lf 1597575) (lf 15906218149) (lf 14027448519) (lf 3162371)) (node (lf 113809185431687) (lf 32988906012692) (lf 8255152219) (lf 98965710602256)) (node (lf 4093911067) (lf 105565935583414) (lf 1062975421309026468) (lf 116560312827956)) (node (lf 56628540137479) (lf 127007486189767) (lf 62129856946257) (lf 14227783764))) (node (node (lf 11074117765) (lf 16040468655) (lf 62128917192777) (lf 3211559)) (node (lf 3422740499) (lf 34088551759894) (lf 139103322218701) (lf 12080021539)) (node (lf 4362346513) (lf 141300197744817) (lf 9076870068535266164902) (lf 123157516910646)) (node (lf 8486322024707295297670) (lf 128106595131529) (lf 2023651) (lf 2064470))) (node (node (lf 10134610055) (lf 35737416572945) (lf 5839167571) (lf 3342661)) (node (lf 14295408787) (lf 35738222026805) (lf 14967062734) (lf 15301640227)) (node (lf 1859747) (lf 1630403) (lf 1117020815994978472) (lf 12885778496)) (node (lf 792726454291169416) (lf 1794255) (lf 17181909238) (lf 15435956326))) (node (node (lf 11342520455) (lf 3691421747) (lf 121510330671253) (lf 3228003)) (node (lf 12282159239) (lf 1564735) (lf 15504023779) (lf 109962437656616)) (node (lf 99517145063557) (lf 117111478853765) (lf 139104127590605) (lf 1925187)) (node (lf 1532067) (lf 14832738501) (lf 8255299679) (lf 1532067)))) (node (node (node (lf 1089541) (lf 1433647) (lf 16040714439) (lf 3252619)) (node (lf 1187857) (lf 103915996881045) (lf 14832853147) (lf 109960827043856)) (node (lf 6241624085) (lf 1581121) (lf 56631493189671) (lf 126455917625396)) (node (lf 100617059377319) (lf 927851487757353094) (lf 62129789829200) (lf 14227955796))) (node (node (lf 13221798021) (lf 12819226767) (lf 101553310987325458780586000) (lf 3162411)) (node (lf 12013723795) (lf 1107989974220161174) (lf 1826911) (lf 12885426211)) (node (lf 15100813457) (lf 141300197630113) (lf 128108608659625) (lf 15772074038)) (node (lf 26940786647049) (lf 1044949476249747592) (lf 2056403) (lf 15772418144))) (node (node (lf 13355901063) (lf 91880723694654925561987088) (lf 5839151123) (lf 3342663)) (node (lf 14295670933) (lf 4362575925) (lf 53332622934048) (lf 1925155)) (node (lf 29139809902597) (lf 46734412161093) (lf 876643) (lf 16913006656)) (node (lf 1044931881915957384) (lf 1053962173398220994) (lf 1007707) (lf 1925232))) (node (node (lf 11342520453) (lf 3691405331) (lf 990909030104334484) (lf 3195245)) (node (lf 10805764233) (lf 35738356211759) (lf 59930162274341) (lf 125355600674856)) (node (lf 125905692565637) (lf 125908377182341) (lf 1957999) (lf 16644595832)) (node (lf 3288703013) (lf 14832738445) (lf 8188182590) (lf 3288703013))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315365933) (lf 7449747535) (lf 141304224751809)) (node (lf 13490266249) (lf 12550856883) (lf 51682885648454) (lf 3342703)) (node (lf 10067542152) (lf 4228341815) (lf 130307766132933) (lf 136350717116456)) (node (lf 1368103) (lf 47834058006599) (lf 7584210991) (lf 125357748158536))) (node (node (lf 4630683653) (lf 3154436111) (lf 53331750412361) (lf 3178761)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 6510321741) (lf 126453501706256)) (node (lf 1318945) (lf 292768064666468384) (lf 60480052314150) (lf 16912908340)) (node (lf 127004935774343) (lf 43985364631620) (lf 1007699) (lf 15033172054))) (node (node (lf 4764803079) (lf 35737416622121) (lf 123709085556937) (lf 3178801)) (node (lf 5704425491) (lf 4094124083) (lf 6510338135) (lf 13423108168)) (node (lf 303139) (lf 1153027620231053472) (lf 136904835899561) (lf 13087801408)) (node (lf 97318121824421) (lf 876635) (lf 1126035161941164210) (lf 15301697636))) (node (node (lf 40134925950983) (lf 106114751766697) (lf 51132995510293) (lf 3342667)) (node (lf 5838659603) (lf 139100906021045) (lf 1013431976714698912) (lf 2064419)) (node (lf 55528894275589) (lf 46734412128261) (lf 2056427) (lf 704579)) (node (lf 1433773) (lf 6241755205) (lf 141304224522429) (lf 2064496)))) (node (node (node (lf 1597573) (lf 15906250925) (lf 7449862223) (lf 141304157438144)) (node (lf 3020005381) (lf 33538661834789) (lf 423386199232135190) (lf 9663963152)) (node (lf 483355) (lf 516143) (lf 1062977070778040516) (lf 12080144436)) (node (lf 56628540153895) (lf 56630687883271) (lf 131407143362735) (lf 13422690376))) (node (node (lf 11074084997) (lf 4058562945784431820814) (lf 62127843418185) (lf 3309861)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 139103053766869) (lf 16912613392)) (node (lf 4362346513) (lf 35738289045536) (lf 9076870068535266394278) (lf 109963377180726)) (node (lf 127005875298439) (lf 128106595147973) (lf 679987) (lf 1925206))) (node (node (lf 10134560903) (lf 62125695672361) (lf 941365585509941392) (lf 3350935)) (node (lf 5704687637) (lf 16845873339) (lf 6376087639) (lf 1335382)) (node (lf 1351843) (lf 680003) (lf 1117020816129425576) (lf 123158187999296)) (node (lf 97318121808009) (lf 1794253) (lf 2039929) (lf 16913301604))) (node (node (lf 9740205138888510980100) (lf 797232803100295312) (lf 50583239688212) (lf 3277139)) (node (lf 5838921751) (lf 139100905971885) (lf 1153045214430625952) (lf 105564391079976)) (node (lf 99517413531813) (lf 117111747322053) (lf 62129722466349) (lf 15302418532)) (node (lf 1433763) (lf 14832771277) (lf 1153060609606779068) (lf 1433763)))) (node (node (node (lf 1335443) (lf 12684992653) (lf 14966989007) (lf 3187075)) (node (lf 113811198713999) (lf 29140413874196) (lf 6376087635) (lf 100065222246416)) (node (lf 4093911061) (lf 105565935583406) (lf 1062977070777794724) (lf 12080300084)) (node (lf 88858040197222780681601030) (lf 113812943986823) (lf 62129856946225) (lf 123159530176596))) (node (node (lf 13221601413) (lf 12819226791) (lf 53331750363153) (lf 3227943)) (node (lf 3025491222364862709779) (lf 279253416822489110) (lf 139103053717709) (lf 12080930868)) (node (lf 6509830161) (lf 106115557105825) (lf 9076870067985174806694) (lf 125356540198966)) (node (lf 1384489) (lf 1044949476249747652) (lf 2023635) (lf 125359358771296))) (node (node (lf 11208351879) (lf 62126769446953) (lf 6107603027) (lf 3211591)) (node (lf 117110136283283) (lf 4362575931) (lf 1843297) (lf 15302156388)) (node (lf 1351717) (lf 1728707) (lf 1925227) (lf 15772155968)) (node (lf 1044931881915957412) (lf 1925327) (lf 16712122600) (lf 136354877866086))) (node (node (lf 13490004103) (lf 3959857203) (lf 120960574963908) (lf 3309923)) (node (lf 100065692762246) (lf 35738356244535) (lf 8634112179769926238370) (lf 116559507521576)) (node (lf 125906229469349) (lf 125907571875973) (lf 139104127590573) (lf 1925315)) (node (lf 1925307) (lf 15906480325) (lf 8255168575) (lf 1925307)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 13893165199) (lf 3260675)) (node (lf 44532435656713) (lf 103366241173668) (lf 1810525) (lf 116557896908816)) (node (lf 270233571573268492) (lf 35738356260913) (lf 61029808136231) (lf 12080472116)) (node (lf 96218610196615) (lf 1035941177349128326) (lf 62129789829168) (lf 15772319828))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 101553901350691461298487312) (lf 3195179)) (node (lf 14161207443) (lf 1107986125593821334) (lf 53332690034775) (lf 12886237248)) (node (lf 15101075617) (lf 869299194305052832) (lf 136904835915977) (lf 12214730806)) (node (lf 26391030841380) (lf 1044949476249731208) (lf 2056371) (lf 15033303136))) (node (node (lf 13356032135) (lf 91882494582086001678942224) (lf 102157552558725185994768402) (lf 3162443)) (node (lf 117110136283269) (lf 4362575917) (lf 53332622835744) (lf 1925283)) (node (lf 55528894308389) (lf 55531042054213) (lf 1007723) (lf 13422362691)) (node (lf 1044931881915941000) (lf 1679437) (lf 1007675) (lf 16644923512))) (node (node (lf 13490004101) (lf 92484965266054652776169490) (lf 120960574849172) (lf 3309933)) (node (lf 10805747849) (lf 4362592311) (lf 59380406698052) (lf 126455112319016)) (node (lf 125906229436549) (lf 7822338331541218279556) (lf 7584211047) (lf 2064579)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 8188051518) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4ac3f5c2ff0655 0x1fbe1c484868fdb 0x1fc61c684c5090d 0xae615c85b90581) (w 0x1222160c2810579 0x169c2ff47f388aa 0x1fde1c4848c8feb 0x7941858189055d)) (q (w 0x1874316864102d6 0x1c30a861b0c2e 0x16e42e1852e82d7 0x1fee2bf85fc8ff3) (w 0xf7404880950151 0x1ffe2d482b08ffb 0x16bc24448018bfe 0x17ac2de84789007))) (q (q (w 0x201e13a82b0900b 0x1154235480981de 0x2036077848a9017 0x3bc407c4d30911) (w 0xdd423d481188aa 0x1d3a40ac0df1027 0x1d7240bc6070c0a 0x206640b87c30c16)) (q (w 0x11e240dc4f10a41 0x152c2ec481d81ba 0x20862d58502903f 0x1bbc3a485490ea1) (w 0x20962a4850e9047 0x121c413c5a70bf5 0x20ae1b784769053 0x17fa416c45508d9)))) (q (q (q (w 0x16e4150482f8602 0x20ce13381f89063 0xaba41ac275052d 0xcba113c22b044e) (w 0x374375422b8602 0x37438948378dee 0x37439848398f02 0x172c2eb483b8e16)) (q (w 0x1e8a41fc54b107b 0x1c9a420c72501ba 0x1e82421c7a501ba 0x1682422c72301ba) (w 0x19c433248478afe 0x21260f283c90c86 0xa82425c5cb0ba9 0x20a2426c0d7050a))) (q (q (w 0x175a206c40d0822 0xbac2f744118a96 0x7943128644909f 0x21460d182b88c8b) (w 0x140a429c2890579 0xe1424348558b5a 0x21662f181f890af 0xef242dc57f0c01)) (q (w 0x7e242ec3bb07da 0x1df400d485f8416 0xa2400d477d8dca 0x218e0ce82b890c3) (w 0x219638c813f0e19 0x219e3cb813f0e95 0x1e9c434c13f0e99 0x21b6278850290d7))))) (q (q (q (q (w 0x21be0a7815103b5 0x17fa438c5690be5 0x171415f48738bba 0x16a42ff48758b6e) (w 0x21e62d7846c90ef 0x772321c64303c9 0xafa43dc543034e 0x6942e6839910c2)) (q (w 0x21f62be860090c3 0x21fe133816f03bd 0x772440c7f50911 0x3dc0fc805b04c2) (w 0x21fc43780bd0506 0x220e26384de90ff 0xa52442c15f0531 0x181c3a6488784ea))) (q (q (w 0x42a444c2dd0f6a 0x20c084488b80c6 0x17962f285c6911b 0x9d4447c301055d) (w 0x224e1b985129123 0x175a44ac4c7090d 0x20ba44bc52b0b92 0x131c44788998b52)) (q (w 0x2276182832e9137 0x1a2430d489f8266 0x15ea450c0070c82 0x228e2878513042a) (w 0x229617382ef03f1 0xa4a453c0290381 0x1a2433148a984ea 0x22b614082a29157)))) (q (q (q (w 0xaba457c5750a1d 0x4e419748b184ea 0x22d60af85029167 0x302311c6250c45) (w 0x16ac27f4625850a 0x4e426e48b788d2 0x17fa45dc4c71173 0x6fa45ec2f50bb6)) (q (w 0xa1c0fc48bf82be 0x230e067846a9183 0x57c28248c5894a 0x1d441af8748918f) (w 0x232e12283309193 0x11a2466c43b09bd 0x186c00348cf86be 0x8c41a2461b8c3a))) (q (q (w 0xd7c1d4461d846e 0x1c4c1af871a91a3 0x6ac46082bc91a7 0xa0414f48c182a2) (w 0x228645081e491ab 0x79246bc17b11a9 0x198c1e446418c82 0x236617181f88cc7)) (q (w 0x22fa46dc43509c1 0x129446d48dd84ae 0x238601c82a091bf 0x1442471c2110541) (w 0xb7444248e58aee 0x23a625284dc91cf 0x185630b8615000d 0x123230bc4a51015)))))) (q (q (q (q (q (w 0x131c26e48eb81c6 0x23be13a82b291db 0x122a478c37d0a25 0x12ec23e48f38b5e) (w 0x23de1be847e91eb 0x237a47cc4c70df1 0x129445d48df8272 0x23ee06786169177)) (q (w 0x41247ec3050659 0x4b426e48ff824e 0x240e46484689203 0x122a482c0870215) (w 0xba446c490781c6 0x242610882f291b3 0xbce0f381f105e5 0x2252485c5870bf5))) (q (q (w 0xd6c23f490d8b56 0x134c18285fe921f 0x244e2d685009223 0x8e404d4915852e) (w 0x245e269848c8473 0x246624585ab0a41 0x16e42f68509053d 0x14262ec85d50b66)) (q (w 0x17b42df820b053d 0x15fc2fd491b841e 0x43c0888848923b 0x14e427a85328223) (w 0x238446a491f8b92 0x1f8c46c48e18502 0xd6c28a492185d6 0x249621c86949247)))) (q (q (q (w 0x7ac1418183053d 0x17402f82be924f 0x24ae20e85929253 0x24b62c4858b1091) (w 0x14ba497c5ab0a49 0x14fc2eb493189ea 0x24d602881089267 0x364085802f0545)) (q (w 0x24e62788524926f 0x167a49dc57f0a41 0x1694290493d8afe 0x12d422384ee927f) (w 0x250e2b485ec9283 0x15f44a2c3850a6d 0x252626987b4928f 0x252e084802d0209))) (q (q (w 0x17244a6c5390bad 0xa841658908929f 0x10e41d649098546 0xd1a4a9c06b12a3) (w 0x16fc15049558462 0x11b424f80c30bde 0x6ac15d495788d2 0x256e497848a92b3)) (q (w 0x14b24aec31103f1 0x15fc3cd495f8afa 0x15fc29149618f42 0x25961c4848a92c7) (w 0x14ca42fc23310bd 0xa0c42f496780a6 0x25a61a482a1054e 0x1fca4b5c0dd08f5))))) (q (q (q (q (w 0x170c14f496d89a6 0x25c62e182a292df 0x13ba4b9c235068d 0x188c003497587e2) (w 0x48c04581108c47 0xeb2088c1290242 0x255415d497780d6 0x25b43d749558626)) (q (w 0x6bc15f497981c6 0x25f6165831692f7 0xaea4bfc17f0545 0x8dc15f49818476) (w 0x211a11bc2810582 0x13c429148478872 0x25662e689589307 0x25f24c2c5cd0581))) (q (q (w 0xa8a4bec2c1046e 0x2407b48e391c6 0x95c19349878016 0x262e17a82b89313) (w 0x263e300898d830e 0x264612b82550d55 0x42a4c9c3890ea5 0x8c415c499589c6)) (q (w 0xa044be82a0932f 0x26661c4852692fb 0xdcc0c1499b8afe 0x212a4cec2a308f6) (w 0x9643f3499f8c16 0x9643d049a18d5e 0x12cc23c49a38d3e 0xbb417281f8934b)))) (q (q (q (w 0x257e1c2895e934f 0x265e1898997068d 0x11ea4d4c57d0a6d 0x22ac32949ab8062) (w 0x1d0a455c36d0792 0x15842f649ad81de 0xd0c15089690b7e 0xd7c3e7496985d6)) (q (w 0xa1407b49af8f26 0x84c0c149b18502 0x15c11c49b3806a 0x8e60a789b280af) (w 0x1642145c1530515 0xd541cf45918ac6 0x13de1ac84f6873f 0xe0a1cec3550739))) (q (q (w 0xd4c1bf438386a6 0xe061a9838086ff 0x6d20d8c1510361 0x5440d941b582a2) (w 0x164e2b185928367 0x15ea2bcc5610af1 0x53c0c1457b8ac2 0x6060a781808307)) (q (w 0x217a0c2c14f0309 0x158c495485f829e 0x15ce2ac85729257 0x65a2b8c5590ae1) (w 0x5240cd41978292 0x6660a481988337 0x117a13fc14b04fd 0xd2c1b6445f869e))))))) (q (q (q (q (q (q (w 0xe4e1a6839286db 0x5a21c8c34d0721 0xd2c1b54169828e 0x16362ad858c86d7) (w 0x5b2279c55d09e5 0x1e443d416d828e 0x24ce2e4893290f7 0x230248dc2ef1235)) (q (w 0x7d449348c18b9a 0x21861aa8860924f 0x24b2206c4d10819 0x543fe492d8ab6) (w 0x5ae0a3816a8ffb 0x1a310c621000d 0x187c00346198c32 0x187e31e81e4800f))) (q (q (w 0x9fa0f2c63f03c9 0x193413f463d8c96 0x18fe32f83c884ff 0xf22325c6610791) (w 0x199c1e4464d8cca 0x117e337845e8793 0x13ca32fc67509e5 0x19dc27946618cf2)) (q (w 0x13ce33984f28ccb 0x187a319c68b0c65 0x1a2c31f461f8d16 0x13ce34584f28c7f) (w 0x1862333c68d0cf9 0x1a340f246198d1a 0x192e346864a83cb 0x194a31bc6890c6d)))) (q (q (q (w 0x1a2432c46538d12 0x18f6344863c8cb3 0x1a32fc6890cbd 0x19c432d40078d0a) (w 0x19b6338866c8cb7 0x1932310c6710c41 0x193c318464d8ce2 0x18ee327863a8c63)) (q (w 0x6a315c64f0c55 0xf4c00d464f8eee 0xd5e1ab801a87a7 0x6a1a9c3530035) (w 0xd5400d466f8d82 0xd661ac801a86ab 0x6a1e6c3cd0035 0x1bcc00d43d987b2))) (q (q (w 0x19ce3b7801a8ce3 0x6a33ac7610035 0x1d1c00d46778eca 0x19f63bf801a8cf3) (w 0x6a342c77b0035 0x1cb400d46898ed2 0x1a363b9801a8d17 0x6a360c76d0035)) (q (w 0x1a6c00d46f38e22 0x6600c83dc8037 0xf7234dc6c307b9 0x541ee400f801e) (w 0xf7636f869a802b 0x13da327c6df0c9d 0x51433744f782aa 0xd660aa83588cdf))))) (q (q (q (q (w 0x1992330c14d0cc1 0x5342794665829a 0x197e0a6865e89e7 0x19ca338c6b30ce1) (w 0x1b1c33a46738dae 0x19de36586768ceb 0x19f233cc6bf0cf1 0x1b8c342467d8dd2)) (q (w 0x1a2636786888d0b 0x1a32345c6bb0d15 0x1b4c360468d8db6 0x1b0635b86f28d37) (w 0xae200dc6910035 0x243fe46919182 0x1b7e140887e8d87 0x19e2379c15f1229))) (q (q (w 0x2022388c0f501e6 0x2154149472d85fe 0xdd41ab474782be 0x12cc23c847f08c6) (w 0x9e413b88a08ec3 0x1d9614c829502ba 0xa8c471802f0305 0x5400c877c8ed3)) (q (w 0xd4a3b6c7df001e 0x1df23b7c0f501e6 0xa4a3b9c0f501e6 0x3bc15847779226) (w 0x1734299477b85fe 0x260a3fec1a50eff 0x17ba43fc57f131e 0x16f4460c5790432)))) (q (q (q (w 0x201423c847f07ee 0x8cc13849138966 0x76c1058184922b 0x263e0d3854310f6) (w 0xcaa404c30d1011 0xb7419849b3860a 0x35406d8670936b 0x26e616e89b2936f)) (q (w 0x156410083e91091 0x1c724ddc5010a06 0x186a4dec7130712 0x1224246845d0716) (w 0x1c8c2bf871c937f 0x270e12d832e9383 0xa044e2c1750545 0x272646085ea938f))) (q (q (w 0x11fc40e846306a5 0x11dc1fb89c89397 0x3d40798670939b 0x3d407986c0939f) (w 0x274e21c85a293a3 0x25724eac1a50a5d 0xd241a1826504d2 0x275e189834692bb)) (q (w 0x25764ae89a704ca 0x11f24ecc49f09b9 0x15f42fe49db86b6 0x27762dd85db0a6e) (w 0x277e119823d0149 0xa0c4f0c039053d 0x8cc0fc8927924e 0x25a41a483431236)))))) (q (q (q (q (q (w 0x27960ab850293c7 0x11a406185ab054e 0x8542bc49e788de 0x17bc14f83fb13d3) (w 0xfee2d985b90bda 0x216243cc8790529 0x21662f985ef041e 0x27ae0c581911141)) (q (w 0x60a4f1c2eb13c5 0xa7c1508039042a 0x27b62f985ef0b7e 0xa824f7c31d0c21) (w 0x7e2493c283124e 0x148a134c26904ca 0x27c6278857f031e 0xf224f9c4c110e5))) (q (q (w 0x260a4fac42b0862 0x130c26e49f7831e 0x27e612b83308987 0x27ee2ac855b0b3d) (w 0x27f60a48147037d 0x27fe326867f0ae5 0x6fa500c27d0561 0x71227dc4fb0336)) (q (w 0x178c2f74a0380c6 0x130e25084c2940b 0xfe40484a0793ea 0x28261ad850487f3) (w 0xa94505c03d0701 0x13343004a0d87ee 0xee2508c30d141f 0x12dc4154a13872e)))) (q (q (q (w 0x285606f84789057 0x19e250bc4f11275 0x286600780150032 0xaca50dc5a9055d) (w 0x127c2354a1d831a 0xc242ff4a1f8be2 0x53428086d48613 0x88c2fe4a21828e)) (q (w 0x88c3004a238442 0x19ec2b84a258442 0x19ee10085590c7e 0x88410f8a1b1445) (w 0x288e31f86689437 0x15c2513c1b9055d 0x188c32a4a298402 0x28ae1a5802706d6))) (q (q (w 0x1402516c2810541 0x16b42924a2f8aba 0x28ce11082ae9463 0x260a51ac04b0a49) (w 0x1402111c223043e 0x103c2904a3789e2 0xbac51644098812 0x28d60248a34881f)) (q (w 0x28a251cc3e106d5 0x13c427f4a3b87ca 0x28fe2138662947b 0x17ba520c2eb11a9) (w 0xbac521c2a50b7e 0x19ee1f5867a948b 0x156451486450d01 0x157c2ad85fa9453))))) (q (q (q (q (w 0x29262ef85fe948f 0xfac27f4a4b85f6 0x29362b485ea87d7 0x132c26f84070bf5) (w 0x28be2ac8a2e949f 0x1372528c03d06a5 0x543394a53899a 0x248252ac00f0032)) (q (w 0x294252bc2eb0dd2 0x1d5c50c4a51829e 0x29660ab85049433 0x22de1f083e5116d) (w 0x12ea52dc5df0bf9 0x190a52ec47b07ea 0x1a2252fc247049a 0x1ebc00c800f002a))) (q (q (w 0x35c471899c94c3 0xac24cec815050a 0x80428048999132 0x11ec1fa838094c7) (w 0x2c06b8a6588f2 0x29a61ea84ba94cf 0x132c535c4c10c99 0x132c260866294db)) (q (w 0x54c0a7829e94df 0x29be53785fa94e3 0x1f7400c80150d09 0x29d603983bc94e7) (w 0x6c244cc3011131 0x29de299852d0476 0x21761de885d08a1 0x283a27bc56509ed)))) (q (q (q (w 0x35c23d4a0f860a 0x27864f082a094f3 0x167a4a1c2d31285 0x29ee28089830372) (w 0x29ea53ec3050c01 0xcba53dc4f10afe 0xfdc1c04a7f8446 0x102620484de9503)) (q (w 0xbf40c9c193055d 0x2a160ca82b29507 0x2a1e20384030a41 0x8140b444098812) (w 0x2a261b9818282d3 0x2ac056802b0121 0x2a2e09c88e88057 0x1752546c0e30571))) (q (q (w 0x7c418c4a8f8c0a 0xff404841f1862a 0x29c056820d0066 0x34c03b86708067) (w 0x42a106c1050212 0x25a218ac07f01b2 0x172c54743198c12 0x2a46259847e87fb)) (q (w 0xd242f9820f04dd 0x25ee2e6897a9527 0x259a54ac98d0bf9 0x26a4300496780a2) (w 0xafc02881069353 0x2a662b484fe952f 0x42a54dc43509bd 0x181c2ea4a9d80f6)))))))) (q (q (q (q (q (q (q (w 0x2a8612d88fc953f 0x175a551c07706ad 0x133442d4aa58a8a 0x3bc3f94aa7860a) (w 0xf428581829553 0x414027810a9557 0x2a261ba8a88809f 0x2ab630a865106d9)) (q (w 0xa8c557c8e30305 0x2ace20583909563 0x102c2c385df1091 0x2ad624386010bfe) (w 0x14ba497c92f0fdd 0x220a44bc52d112e 0x8fc4c04ab78266 0x6ce02d81b29303))) (q (q (w 0x172429c84f5112d 0x2aee2c285fa9573 0x16141c3840d0825 0x104e4718aaa881b) (w 0x11da55ec35f0a05 0x12cc2f94abf86e6 0x25760a0895c9583 0x2b0e0a4814b055d)) (q (w 0x11e2562c3010561 0x2942563c4770076 0x2b2615382a1050a 0xd344064acb88fa) (w 0x4c4466480d869e 0x2b3e067882c959b 0x2b4616e81390fd5 0x14b2569c2d30fd5)))) (q (q (q (w 0x5dc1534ad5872a 0xd3c1a6889495af 0x2b6e097889c95b3 0x33c14a4add84aa) (w 0x2b8610a818095bf 0x11f2571c087020d 0xdf423e4ae58a1a 0x2ba61b9847a95cf)) (q (w 0x412575c5b708f5 0xb7456f4aed827e 0xfd423d4adf84ea 0x297423c4aef88f2) (w 0x2bc612a832e94bb 0x1752579c60b0bb1 0x12f42724af58b92 0x3744894af7884a))) (q (q (w 0x16dc28385d295f3 0x143a402c8051522 0x63c44d4afb86e6 0x2bf603a81dc9137) (w 0x137257fc2dd0529 0xc341584b01824e 0x2c161cc83ba9607 0x13a2395c80d0e55)) (q (w 0x17ba406c13f0c12 0x25d42f94b078b7a 0x2c2e1b9847e9613 0x38c4b64b0d81ba) (w 0x2c462318ae8961f 0xcba589c4f50a25 0x2c5e17f8b158256 0xca258cc609109d))))) (q (q (q (q (w 0x16f42f54b1b8602 0xfb61f683f108ee 0x1682562c2751589 0x175a58ec25b0872) (w 0x82c4724b1f8a82 0x2c8e12b85a09643 0x26d2592c0870ed1 0xe541de4b278272)) (q (w 0x2cae09c832a9653 0x42a395c72b0ecd 0xbd41614b2d8062 0x2cc609388e8965f) (w 0x17042898ae10a1d 0xd34269848695c3 0x2cd63b38b33869e 0x422588c0d51621))) (q (q (w 0x2a5a59bc0f500ee 0xbd442d4a9781ea 0x17c42b485a29673 0x2cf625984769677) (w 0xa8a59fc1a5057d 0xec0834b4181ba 0x4ac4dc4b438062 0x2d1606e840e9373)) (q (w 0xa8a5a3c49f0be1 0x4225a4c17701a6 0x2c940834b4b810e 0x2d3631b819a964b) (w 0x22b2109c2130301 0x6433b4b4f82ee 0x2d463cf8015001e 0x2d4e06980d90ced)))) (q (q (q (w 0xacc17b80b31141 0x164a450c2af1506 0xa0c14f4b55846a 0x9844194b5782ee) (w 0x2d662e682ba9067 0xe0e01d84750705 0x2d6e183830b1091 0x65a5aec03d0301)) (q (w 0x2d7e29085250452 0x188a5b0c4f50ff9 0x525b1c0c901a2 0x29ca5b2c441088e) (w 0x11ea539c7dd001e 0x137a5b3c5b701aa 0x2d825b4c4370262 0x100c1c84b618a7a))) (q (q (w 0x2db6263888096d7 0xcba5b7c3890a49 0xc144404b7184ae 0x15a45104b7389a6) (w 0x2dd6079866e9443 0x2a7a5bbc0d912fd 0x5245b74b798b96 0x258c36c4b6f829a)) (q (w 0x2df606f89c496f7 0x2dfe0a681471579 0x2e06362854316f5 0x2dfe0a6814916fe) (w 0x1b545bf8b450d91 0x1b843738a4102ee 0x2dfe2668a9a8dab 0x5340a48b810dc2)))))) (q (q (q (q (q (w 0x1b5435e81390dc2 0x27f412b86e09703 0x2e065c086b11707 0x30c252880b0d99) (w 0x1b9c5c086bd081e 0x2e1616989b29703 0x37435e82a10272 0xa045c086c9168a)) (q (w 0x9644fe4b818dce 0x18244ae868f0dc2 0x1b5435886dd028a 0x1a3e5c086d10dce) (w 0x1a3c36acb830d79 0x5340a48b7a93fb 0x3644e34b7b8dc2 0xafc2e68b7a9703))) (q (q (w 0x34c33781a301ea 0x27f43588b810502 0x2e0609589b293fb 0x27f41508b8385a6) (w 0x1a3e34786bd0502 0x17c24fec0f516e9 0x202c373849f1442 0x1d40ed829d02ee)) (q (w 0x364364866f0346 0x1a3c06180dd01a6 0x1b12510c6cd0b66 0x1b341408b6f164a) (w 0x28845a785cd0db2 0x27f406c89c48d8b 0x1b1614086c5138b 0x25f24e2c2811389)))) (q (q (q (w 0x22b40b781f90622 0xb0411b86dd028a 0x19ba510c6c5138a 0x2dbe0698b2581b2) (w 0x271415f81a31442 0x1b9a362c2810d8a 0x1b1435886d5081e 0x24c60d589308dab)) (q (w 0x14d405c805d1649 0x17340d58981046e 0x1a3e36a868f0502 0x1494031838500c1) (w 0x19bc15c823d0382 0x52406980d913fa 0x1b6436a814d028e 0x149636286b10d1e))) (q (q (w 0x1b5429281a916dd 0x149625289008353 0x1294347c4cd1201 0x148c2bf86e08dab) (w 0x271609e80ac8dc3 0xafc5b781af16f5 0x70403181070502 0x1b1435881470292)) (q (w 0x173437086d88d63 0x5260a4814d0d62 0x2dcc35e88d91459 0x38c07a8b6f0d9a) (w 0x6a436e81450292 0x5264138488828b 0x17b20a6c5c50545 0x23920d4c4b50af2))))) (q (q (q (q (w 0xc3456146b182f6 0xdfa0a2c1450d72 0x37408546b987ee 0x175c2dc8b408d8b) (w 0x1b8606e89048db3 0x2d5a413c4631339 0x10741ce48d985c6 0x1d4080441d8a5e)) (q (w 0xe64299499d81ea 0xb7414949fd834e 0x21c616988709443 0x52c0a380cf052d) (w 0x702561c1450d6a 0x52c14b4b2580c6 0x2dbe0a286b5028e 0x243a5bac4c709b1))) (q (q (w 0x16dc2ea490f8186 0x2e1e09d834696f7 0x2c1e2598b071349 0x2e2608e811711d9) (w 0x51c0a58293052e 0x13ba5c5c1450d6a 0x4fc4068417882e 0xb741fb86bd002a)) (q (w 0x16f42f0866f167a 0x2b042f780db01aa 0x1ad436e82d3160e 0x1b4414984b3028a) (w 0x1b9c0a3814b1716 0x51435a8ac30d92 0x182451086bc8cdf 0x1ad437381470296)))) (q (q (q (w 0xa4a337c66f028a 0x19bc3688b6f1712 0x51435a81470296 0x100c2d38894828b) (w 0x17344984147949e 0x12344a381488297 0xae415d80e30b86 0xd22337c4c70b9a)) (q (w 0x51436646b58276 0x1af625a8b08828b 0x1992364c2d30691 0xd4432f466586a2) (w 0x19861a886608cbf 0xe0a1a8c35109e5 0x166c51d438387ea 0x166e06e8b5289e7))) (q (q (w 0xfb2366c5c9112d 0x5c41343ed87de 0x1b76004898e8da3 0x27fa373c0dd1395) (w 0x18244ae48278ab2 0x24c62d989dc912f 0x10324a3c3cb14d1 0x16d429a440d89a2)) (q (w 0xa145a445318a62 0x25762318a668a6b 0x22da36ec0790db9 0x131c3f748b787c6) (w 0x1036214840c931f 0x2902214c15f1069 0x13c445a49cb82de 0x290c2de8ae4916b))))))) (q (q (q (q (q (q (w 0x16c24eec5ef0be6 0x59c14b49ff8cc2 0x293e0a28aac9477 0x2d02533c3f70be5) (w 0x16dc2dc896b0826 0xaba209c0dd0baa 0xe02163c2c5058e 0x2bbc285c03d0a16)) (q (w 0xd5a534c0dd12d6 0x1714017876900ea 0xe242904aad829e 0x1ee44fb86fa9587) (w 0x13c45614ae58e6a 0x29563e48a54960f 0x46008800901c1 0x9f6074827d0565))) (q (q (w 0x2a72584c1fd02d9 0x2abc5a04a9d81b2 0x4fc0854aaf81ba 0x1f44c381069693) (w 0x2d4e5be80dd0502 0xf341ec835311e9 0x2dbe0968a9a91eb 0x53c06e8aad11e9)) (q (w 0x134c1868880955b 0x67c0ea4b8981de 0x2e3629a895c9717 0xa845c7c2eb0f85) (w 0x1ee25c8c0dd050a 0x20cc1ad887b10da 0x1b7c0ab847b14d2 0xa9c3db85c50506)))) (q (q (q (w 0x1b4c3de8ad70542 0x1a6c06e8075020e 0x1b7e5c78b531722 0x2d4c0ee8afd1559) (w 0x42a534c17705d6 0x25720e7c337039e 0x5dc0ee8a69010e 0x21720e7c0dd039e)) (q (w 0x2e2c0fc485d873e 0x23d41ed80751066 0x54c2e2828514ba 0xa8c17482eb05c6) (w 0x29a65a980dd054e 0x217247ac35711e9 0xf6c1ea81f90342 0x23d4231895d14ba))) (q (q (w 0x53c5a982eb05c6 0x4ec0e5816f02ee 0x724083805b0216 0xa820e5c0dd14d2) (w 0x41c02d81cb1362 0x72653480dd0392 0x127c36f812714a5 0x11ec1a9804f103a)) (q (w 0x2d4c15082850b8a 0x72e06e8a69029e 0x1ed242ec8ed0f69 0x207422984cd0912) (w 0xbac36f885d093e 0x41c071810b024e 0x7240e581cf03a2 0x1e3a0e4c0dd14d2))))) (q (q (q (q (w 0x6a0e5c43b086e 0x1aa400a800f0032 0x74620b84e8839f 0x105e10f82290b41) (w 0x209a36fc5a71575 0x21762ce85a10402 0x175222fc49708bd 0x15b4424460f8c1e)) (q (w 0x514281850107d2 0xc3407782b491eb 0x177426785fa94a7 0x1ffe3ff85fc94bb) (w 0x2122534c65d0721 0x2ab60a284cf09a2 0x2aee4e485770bd5 0x2bf626f83e309b9))) (q (q (w 0x24b2088c1450221 0x5143b2492d828a 0x27ae0a289ea8ecb 0x18524ddc1451375) (w 0x5140034615828a 0x18660a28618800f 0x186a311c1450c45 0x514310461b828a)) (q (w 0x190e0a286428c43 0x1902322c1450c89 0x51430f4641828a 0x7960a281e48c3f) (w 0x21224dfc145137d 0x51452f4849828a 0x28ae0a28a2a94bf 0x2ad2514c1451451)))) (q (q (q (w 0x5144504ab5828a 0x2d4e0a28b5a9143 0x7720a2c14516c5 0x12225adc0750346) (w 0x18e40cc4b6381c6 0xc145954b8b8c42 0x2e3e07684889657 0x13d40d2853d0a5d)) (q (w 0x1ea40af86f89723 0x2e560c381d49727 0x2e5e3c984370d5d 0x189a4b1c4f112c5) (w 0x18dc0cb46158c2a 0x134430046278c82 0x2e6e21a85a09733 0x1a6a5cec0750211))) (q (q (w 0x1ef400c800f002a 0x2e8631183c8973f 0xcac19882f714bd 0xfd61fa8a669747) (w 0x17aa533c15f052d 0x150c2974ba58b7e 0xd125d3c5c30b72 0x121a107c219041e)) (q (w 0xa4a5d4c4d1070e 0xd745d04bab82ca 0xc401d810a975b 0x173459f403186fe) (w 0xdd406d847e86ff 0x172454f87e2967f 0x2ec60d28536975f 0x2ece2b085670bd9)))))) (q (q (q (q (q (w 0x1f8a5dac0e30211 0xcce19983351766 0x275219ac5cd1721 0x1ac0e249d58b9a) (w 0x4040618834976f 0xac445880e30376 0x7125dcc06304ea 0x17144b54bbb82be)) (q (w 0x13c1508ac9177b 0x24a429b4ac981ba 0x2efe2b28563035e 0x2f0633186590721) (w 0xaba5e1c5b913c1 0x230a5e2c275031e 0x2e40854bc788aa 0x3d43274bc98212))) (q (q (w 0x10ec2704bcb81e6 0x15942b08afa979b 0x2f3e09b84e095f7 0xf44416c82d14c1) (w 0x1c825e8c3db07ae 0x2f4406180cf054e 0x173c2a983730f3e 0x171a5e8c35b0a32)) (q (w 0x36c2398bcb0516 0x2f24084803101ba 0x1f7c2a285d10216 0x18c288851517a2) (w 0x159c0df81c302ae 0x15942b083d103ee 0x36c5e5428b8e06 0x18c1e8810b0062)))) (q (q (q (w 0x1e7c067882c8063 0x2354390803106e6 0xf5c1e881ed1556 0x2f2a018c35b07b6) (w 0x15840188511007a 0x63c39e82b90aca 0x10f2018c1870e06 0x131c26883e51446)) (q (w 0x24f40a485a114ba 0x11ce3ba85570afe 0x145408580391795 0x15942b080630062) (w 0x1c0c0c7873d0572 0x181c3f14031830e 0x1f7e28c85530ba3 0x14543ef83771795))) (q (q (w 0xc40e281570a22 0x61c0c7873d0572 0x15942b082450516 0xce438187c90666) (w 0x12e42f54031867a 0xf442b384d70fc6 0x2982145c56107b6 0x1c8424f80cf1016)) (q (w 0xf442b382eb0bd6 0x1f8c2b083db07ae 0xa2c3de81410686 0x7b413783330f3e) (w 0x154a0a0c03103e6 0x1584288851506e6 0x186c537428b8aca 0x64406285a90862))))) (q (q (q (q (w 0x6fc14c82930b42 0x604259801d173e 0xbac2f582d30e42 0xf442b381ed1766) (w 0x15842ab83db07ae 0x15fc0ab87030eea 0x9140a0828b0fc6 0xc43e487dd0a32)) (q (w 0xa2e2a28afa8283 0x1e7a19cc5450bb1 0x17ac24f84b3178e 0x1e323efc5670ac2) (w 0x2e7c25c8b9b0516 0x1f7c1ed83d707a2 0x159c2b085eb0afe 0x2ecc175872114c2))) (q (q (w 0xf5c1e882450fc6 0x50401887dd07b6 0x63c0e140318f92 0xf5c1ed8a608283) (w 0x295c5d9428b87a2 0x1f8a3efc1f30fc6 0x6cc15d482d9482 0x294a0d9c2810582)) (q (w 0x1c0c39e828b031e 0x2f0c19b89369447 0xa040f6882d0306 0xccc0f98a230366) (w 0x6ce01884f90a32 0xe2414b845d1455 0x1fcc24688030912 0x64415c80e309a6)))) (q (q (q (w 0x28dc1f481bf030e 0xa2c1998245116a 0x1c84381803102be 0x36c5a4428b8366) (w 0x1cf40c781be905b 0x6cc390815f0516 0xc63818031048a 0x2e7c0d9c43b0b41)) (q (w 0x36c085428b8c12 0x1e7c4bc81089447 0x1ef43c684b3010e 0xcdc2d0843b0872) (w 0x159c12285ed0bd6 0xf5c13581cf0ac2 0x1f8c2bf83d107b6 0x91414580310fba))) (q (q (w 0xf6c1eb826b039e 0xc43ee857f07a2 0x24405340318fc6 0x294e2a1826e8517) (w 0x23aa534c62314d1 0x14dc475c2c3070a 0x159c2f54a6f8b9a 0x2ebc3e94afb8ac2)) (q (w 0x2a3c3f14baf8062 0x2eee0358bba9787 0x55c0af85110f91 0x15942b081c517a3) (w 0x14445ae850e97a7 0x15942b081ed16bb 0x20d4061810a97ab 0x2e2439e41bb8376))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc29785cd17af 0x61c5e881be97b3 0x71e0e3851097a3 0x9d415980ef0f5d) (w 0x158c2b28bd897b7 0x9d407782b297b3 0x2f640c381a50e7a 0x2f6601887d30f5e)) (q (w 0x1594381856117a1 0x222e061888a97a3 0x2f5439e8a550852 0x2f4c5e8852f0b9a) (w 0x2f64381826f0276 0x7cc2b181ed048a 0x15941ed83d707a2 0x2f4614680310fa6))) (q (q (w 0x70c15980631769 0x18c0dd4bd384ea 0x7b4137813b17a6 0x6ee381824503e6) (w 0x4245eac0e31605 0xd741d44bd984ea 0x125c22f83930cc6 0x17fc2c285b10902)) (q (w 0xc1c52d85df0562 0x1c0b586650cba 0xea630d86210c46 0x2f64038807b0c9d) (w 0x14ec3c683a90162 0x57c0ac815d0f92 0x2f4c0c681bb038a 0x1f4c3ba8557048a)))) (q (q (q (w 0x4ec3ee82750062 0x7b45e8870304de 0x245c3d740b183e6 0xae429b80e3070a) (w 0x158c058873d0b9a 0xc43e983330aca 0x193c5e588528163 0x4044bc879e8377)) (q (w 0x1f2428a803b06fa 0x55c0af80630276 0x7b40df81c304de 0x1c0c2b2856103e6) (w 0x6bc0dd8245030e 0xc43e980b10a52 0x2f4a0ddc33317a2 0x6ec39e826f0276))) (q (q (w 0x91438180b1030e 0x1362058c1f303da 0xac45cf85f9023a 0x4041a180e30c12) (w 0x20d414980c305a6 0x3a424441bb84ea 0x1ebc22e84cf0753 0x66431a86190c96)) (q (w 0x59c27e83ad00ca 0x161c2c28bdb0376 0x155c1ed83d707a2 0x1f8c2b584390eea) (w 0x17cc24f84e080cb 0x4fc19e8337173e 0x6dc2b08065024e 0x168c3f185a103a6))))) (q (q (q (q (w 0x73c2a1878d0872 0x29543ee824504d6 0xf6c5e880b10a7a 0xc43e983d707a2) (w 0x3d41ce40658666 0x1cf42e682b90a6e 0x2c42a181cd00ca 0x15941eb856317a2)) (q (w 0x19601887d30666 0xb045e58b770aa9 0x2d640d28baf0b9a 0xccc03287210502) (w 0x42a058c0310fa6 0x2c452980830276 0x2f2c06c81f303da 0xc43e985cd0582))) (q (q (w 0x2c603287210666 0x2c42968385122d 0x173416080e30f5e 0x1f4c19985650ac6) (w 0xc603287210062 0x2f5a032c0d50209 0x6c2018c7af0062 0x12e42f840b180b6)) (q (w 0x159c3f187df0c12 0x6c62b083db07a2 0x9b202dc05b1269 0xc40f981ed0a86) (w 0x73e095889c8377 0xc40f981ed04d9 0xcce1408aae84db 0x186c25184a90cc5)))) (q (q (q (w 0xcf61228b1a866f 0xf6e2b2856313a9 0xca222fc877055d 0x91458a449785ba) (w 0xc43ab83010973 0xbd424b872089fb 0x1745df82b90502 0xf6c29b81bb073a)) (q (w 0x13f439e85cd034a 0x9142b283d70ac6 0x6ee13680310eae 0x15942b185cd1761) (w 0x1484242847287b7 0x1fec30085a51586 0x1f4c12287dd0afe 0xe2423944fd8376))) (q (q (w 0x1f4c2bf82451232 0x115450f44738376 0x30c06e879f0fc6 0xb4c2b085670542) (w 0xad624282b48a53 0x214e10182070a01 0x212248bc0810d51 0x1fd43f74935845a)) (q (w 0x287e0c788be93ab 0x28c60c78a31111d 0x1ba497c389125d 0x3c44ad46158c2a) (w 0x262c3fa495b871e 0x13f43d7498b81c6 0x7b40f98271013a 0xad422f44fd8062)))))) (q (q (q (q (q (w 0xad60c783011462 0xc042398a8d0e79 0x9c427e809d05ea 0x1d5c0f981ed0fba) (w 0x71a018c7af0062 0xc42b28561039a 0x260c2bf87dc813b 0x61c136809d0f92)) (q (w 0xc60dd87d30062 0xa8204ec5d10bb1 0xc0430041bb81ba 0x2743ab883d0e7a) (w 0x158c36687d30afe 0x1ebc26387dd0aca 0x2762ec86050f7a 0x1f8a0e3c4c71535))) (q (q (w 0xe2450b409d813a 0x207c3c687dd039b 0x11ce0af829284db 0x1f4c13a826d0e06) (w 0x1cf43d782d315ea 0xbac3908a9f0b96 0x266a136c6071766 0x1c0c3ee878d031e)) (q (w 0x13f604e85470a8a 0x1ebc27e826d0f91 0x1f4c54f85cb0e7a 0x9b63f1860715ea) (w 0x1eba27ec43516e9 0x1f242a087d3039a 0x1f742a5878d0a8e 0x1d5a2e8c703013a)))) (q (q (q (w 0x95c197826d060a 0x9b43ab87dd0ba2 0x15b42b588488d9b 0x1d5c09c86cc9337) (w 0x2f0c3de426d84da 0x27c439e426d84da 0x1f742e485cb0fa6 0x1b3613687c90ba2)) (q (w 0x1cf43d7818f1331 0x1e342bf826d0b96 0x1b3429c85450fa6 0x2762e887dd013a) (w 0x602136c35f08d9 0x5a427f45d18072 0x9340e241698a06 0xda428146cd82b6))) (q (q (w 0xe3c49c416182c2 0x9428149398322 0x28c617d8a5a9333 0x294e20186df090d) (w 0x2a36320818d0c35 0x2bea58ac2570651 0x161c3204afb8966 0x1684100859c975f)) (q (w 0x2ece52b81b09763 0xcaa5dfc1e50c69 0xbec3214bc385ea 0x24fc3fd42fb8606) (w 0x4ac29489b297a3 0x1d5c3d785298502 0x1f8c30487de97a7 0x226607788988fbf))))) (q (q (q (q (w 0x2f4c39e8bd989a6 0x1f7e3d787df0eae 0x30c40582f1168d 0x15840fb856703da) (w 0x41432780d50f3e 0x14da178c7df1296 0x95442387d30b9a 0x1c403a86a90e06)) (q (w 0x42402d878d00a6 0x15942b182f1166e 0x2cb423f40538eae 0x2f2c3cf84b301b6) (w 0x1f743f1805312f2 0x96c44e40538f7a 0xbc6093813d0d52 0x30c12d89170205))) (q (q (w 0xac407188871636 0xbc416e82750602 0x1ef43ef87210fba 0x5740af816a8ac3) (w 0x2c6c0e282df05aa 0x158438182571772 0xc0415880f101d2 0xbc4029873d04ea)) (q (w 0x1d5c3ba85570fba 0x1ebc3de87df0e42 0xa640ac876480a7 0x158608c832a85e3) (w 0x188c2b3c40b0791 0xa41f384a30c06 0xa6423584870b52 0x21e407680e7052a)))) (q (q (q (w 0x155c26984550fe6 0xb4c3d780cf0eea 0xc41a3834905ea 0x1e7c09f87df0e42) (w 0x14c3f1860915f6 0x95c44f40538f7a 0x6c2327c0530c07 0x2f5c3f182eb168a)) (q (w 0x1c0c3ee864f0eae 0x14a62948bd68363 0x14a43ab81c91765 0x14c26b81f30362) (w 0x14a62d285228363 0x2122327c57f123a 0x289457e87bd880e 0x2adc30089f305b6))) (q (q (w 0xc14595889f0266 0x131c3ba85571496 0x1f7e0d8872100a6 0x23d23f1ca0709bd) (w 0x14ec3ee87c902be 0x1e7a2abc7750aae 0x179c59f812d11d2 0xc419f83470c1a)) (q (w 0x27604e805309ae 0x49c09d88cd0d51 0xac354460d80a6 0x4b426f88cd084a) (w 0x2745e582b900ae 0xf5c1e881ed0c1a 0x2763ee80530062 0x1e343ee8b6f00a5))))))) (q (q (q (q (q (q (w 0x202439e84c7013a 0x1d5c0d8872100a6 0x155c296409d8fbe 0x216c2c387d30b9a) (w 0x1f7430085650ac6 0x7b4226802a8aaf 0x135c01883d707a2 0x137a018c13b00a6)) (q (w 0x15c01841ed825a 0x1aa43e985cd0a6e 0x155c3c68b690fde 0x16942ef83850816) (w 0x18044f985ff112a 0x1cf404e82f50fea 0xf5c2b187031012 0x1c8402984c70aca))) (q (q (w 0xc63ef87570362 0xf6c3e9885b0fb9 0xc6c3fa8895070a 0x7cc018809d05ea) (w 0xc602984c703ee 0x186a029c4c91131 0x6544ad405781e2 0x8941168522813b)) (q (w 0x6c606d8106832b 0x22e20f9c15703a9 0xc045e241f7893e 0xc601887ae87a3) (w 0x20821ebc35f13cd 0x34430d43db86be 0x155e20585a0889b 0x158e197811b0651)))) (q (q (q (w 0xe44023804d0385 0xcc416f82fa8acb 0x16c42c384fa8c1b 0x18ec05a85dd14ba) (w 0x195c32e86190c96 0x13ee025834b0aca 0x19742b28b6b0aad 0x1fcc243804b0c46)) (q (w 0x45c194455788aa 0x3a42ab46a9865e 0x188a2abcb350fe6 0xfac234470381e2) (w 0x9fc2d8436586ca 0xcba0f1c55f03c6 0x15740f1427f8c1a 0x9f42ad8ba087d7))) (q (q (w 0x66a306c18f13ee 0x1c860e081c5043e 0x27b239ec04d0381 0x17ea3abc2eb0c12) (w 0x66a3bac5f10bb6 0x2c240b681c303c2 0x18d4317816d8e42 0x70a3c6c6190c42)) (q (w 0x293a3cfc1c11612 0x9fa3d7c0230746 0x1f26525827f94be 0x1c823e9c51f0c01) (w 0xe3442447dd8a3e 0x217431d87dc8fbf 0x1f760e0834d0792 0x17fc30084950acd))))) (q (q (q (q (w 0xbea2b3c62105f6 0x46c03783290d9a 0x18ac52f87c9026a 0x292c59a83c90c9a) (w 0xb0417a8b9880df 0x1d4c20587290b9a 0xb0622a8487071a 0x190c0ad8a63037d)) (q (w 0x16942ef82ad0616 0x102c16085fb1732 0x39c31086230792 0x121c02580e3166a) (w 0x2e62160c36908aa 0x1be037840b060a 0x121c02583e70582 0xd7c1b487f308aa))) (q (q (w 0xb04037870c8583 0x12c23583e70946 0xd7c1b487f3090e 0x1a6a037c45508da) (w 0x19f2160c1af01a6 0x41408480d300ee 0x4fc3ab89af062a 0x21fc2bf8ae48c57)) (q (w 0x278416046cd8a32 0xa0451685cd057e 0xf0c1838ab48583 0x29a4512824f0c86) (w 0x1cd407485570c42 0x1efc36687b90582 0x2cd431587c305d6 0x1154243804b01c6)))) (q (q (q (w 0xd7c1b484f90fe6 0x15fc2ab84fa8583 0x121c3f985a10816 0x9641af836908aa) (w 0x13bc212844b0d2a 0x1c9c43286090e46 0x13e4160871911a6 0xf9c24f806f063a)) (q (w 0x1be22a846d08d6 0x1c0f1860d14d1 0xf1c2ae85b1016a 0xd7c037855f078a) (w 0x11b41f38b3506d2 0x1154243804b08d6 0x146c2d8406f8fe6 0xf0c24a8a5d0722))) (q (q (w 0x18b431b816c83c7 0x5b2160c63f0cc6 0x18c431d862301d2 0x39c52743c58792) (w 0x16c4155879e878f 0xe2425183c489f7 0xf9c1e383870746 0x18ec0b643a38096)) (q (w 0xd461a886610c5a 0x121c3f98b350745 0x1f4c3a943a388aa 0xae415f82f50b9a) (w 0x14c21e2c1870502 0x63c3a9853b10fa 0x1d241e28729055a 0xe14071870d0ea2)))))) (q (q (q (q (q (w 0xf1e0c38455090e 0x18f40cd81e30fbd 0x78e0f286350c82 0xc0415a8ab30c01) (w 0x93452f865b03c6 0x70410f83c71496 0xd840118029038a 0xf9c59a83a30006)) (q (w 0x1fcc22a84870096 0x16c424a82c083c7 0xb063c680b506a2 0x1984317849509f5) (w 0x16c432d866486a3 0xe8e1e184950722 0xe240c788a7149d 0xe1c5d043c38f5e))) (q (q (w 0x78c23643c786c2 0x78e037845508d6 0x16c4318851d0f3d 0xdb405a84950caa) (w 0x12c1f38a4f1156 0x295c4cb874289f7 0x1f9a28ec34905d6 0x1efc09f851d0c12)) (q (w 0x1f7412c843c8a3b 0x14743914557838a 0x18fc33485570a3b 0x704122851f14ba) (w 0x38c27d8029038a 0xe243f9804b07ce 0x13ee22a8487071a 0x12542d8851b14b9)))) (q (q (q (w 0x8c3d788ab016a 0xf9c1c4838d09f6 0x1fcc22a84870096 0x18cc318816c892b) (w 0x5b61b686510caa 0x147412785730b39 0x196c1c88b6b0816 0x91431a86390cce)) (q (w 0x5b401481c50e42 0xd841c382c082db 0xf9c071845502da 0x39c3d7416d8096) (w 0x12c1f3849502da 0x5b63f98455090e 0xe8c5e0840b1731 0xa40e082ad0556))) (q (q (w 0x3a41e187af149e 0xd42155c3e70096 0xd841e386230c42 0x3a41e187af08aa) (w 0x5b415583e70096 0x5b63f98455090e 0xaae17586090691 0x11b40f18b3502d9)) (q (w 0x1be037845508d6 0x1ba0b6c25713f5 0x188c2b3406f948e 0xe340c5884883c7) (w 0xd465a686408583 0x115423584a500dd 0x193c4c6885a80df 0x17bc45e834286db))))) (q (q (q (q (w 0xc4c0a881f88747 0xc415e82bf0622 0x290c2b48a58857b 0x33419b43c38be6) (w 0x7c01281c4866f 0x17341c68752892b 0x2cd4394897d066e 0x38c55487550186)) (q (w 0x121c025806f0166 0x1f4a27dc7f308aa 0x190431b8721060a 0x12540e08247049a) (w 0x146e025801f004a 0x13ec08c811d1365 0x15742d844fb80de 0x102c2ce451d8abe))) (q (q (w 0x1efc19b85690806 0x16fc304851d0be2 0xbac150895704e6 0x119c24f80c3166a) (w 0x1f0a233c455090e 0x12c233855795da 0x13ec07180b3090e 0x1bc06184550fe6)) (q (w 0xf145924467851a 0xa041518157020e 0x4ac3e443c58e52 0xa341f583c509f7) (w 0x12c003862101c6 0xf22003cb35090e 0x2aa400343c586ba 0x11a401380b30186)))) (q (q (q (w 0x1bc3f9845508ce 0x29c44b44007851a 0xbac39a813f0c12 0x4fc15543eb881e) (w 0x30c55483ea88cf 0x159e003828d00de 0x1f0c3f980e315d9 0x1bc06180070ace)) (q (w 0xb6c14c4007851a 0xc7c43b456782b2 0xa414b8299038a 0x8a4320431f8046) (w 0x180414882db037e 0x188452f83050652 0x2cd406880c90c36 0xf9c18f81e281a3))) (q (q (w 0x13ea0f1c46d0ace 0x12c59a851b0c42 0x1c345548a4b0166 0x121c003806f0e3e) (w 0xa6218fc7f308aa 0xc2227dc15903fe 0x289432043098bbe 0x17741e4451b89f6)) (q (w 0x183630085ff0816 0x7142d688530f5d 0x19040ac82970532 0xc2428d860d061e) (w 0x186c235846d07ce 0x1154243804b0c46 0x291c28dcb350fe6 0x15fc52e88aa8c57)))))))) (q (q (q (q (q (q (q (w 0x18aa316c389071a 0x21ca315c7f301ce 0x293c0b583c7060e 0x3a441a815f02b2) (w 0x1fcc243804b04ea 0x1154235846d07ce 0x18dc48e87208c5f 0x7fc10f86410eb2)) (q (w 0x7140e085a904ee 0x78c41a82970532 0x18ac001815d0046 0x12c59a846b08da) (w 0x291c3f98455090e 0x412001c31f019e 0x21943f980c301c6 0x1c001806f063a))) (q (q (w 0xa641038570800f 0x18ba037c15f0de6 0xc7e41a81e382ba 0x1cfc2d985bf0579) (w 0x17cc3e585770bde 0xb1432045718c12 0x16c448585ff0cbe 0x15c431685ef0bb6)) (q (w 0xa540af815905a6 0x2cd428d8279052e 0x182424387f301c6 0x11ac23683e7093e) (w 0x66a315ca4708aa 0x7942b88635123a 0x9dc16981ff043e 0xa640e281c10b52)))) (q (q (q (w 0x5741b48023052e 0x12c0718a470c56 0x127c23687f3090e 0x78a2b8c45508d6) (w 0x15c413a88350a3a 0x18020f1cb3508aa 0xc1c524451d8b0e 0x9d40ac816a8ae3)) (q (w 0xc06781e282d7 0x9e428d4003800e 0x11b40af8369052e 0x39c28d41e388aa) (w 0x18ae3dd87f302ba 0x1ebc0e0898d10ed 0x78c315829704f2 0x12c0718b350e6a))) (q (q (w 0xf9c3dd87f3090e 0xc7c22a846b08da 0x5aa0f1c7bb166a 0x33c0f1416b82be) (w 0x1fca001c0070006 0x128c16041e381ce 0x13ec32086370e42 0x7040e28277043e)) (q (w 0x12c0ae8023052e 0x11b41f387f3090e 0x146a27dc45508d6 0x1f8459a84fb03c6) (w 0xc24068875c83c7 0x30c2ab804b0fc2 0x115424380e303c6 0x33c18f40d18fe6))))) (q (q (q (q (w 0xc00387e101a2 0x17fa001c525166a 0x16c2003c5df058a 0x92432040d18cca) (w 0xf9c52741e3849e 0x11a218fc46b08da 0xe2c1e343c5878a 0x11c39e43c786ba)) (q (w 0x12402181c089f7 0xa0e0c4fb0916 0xd4109400389a6 0x54415d40358a2a) (w 0xb8414c421382a6 0x3a424544fb82b2 0x63c2fb89fe8a37 0x149a2abc2b30562))) (q (q (w 0x39c05b45b1831e 0x15fc06840b7821a 0x3d433e40d18bea 0xcde0638336821b) (w 0xeb22fac0e91401 0x15dc0c0401f803e 0x158608e85608bef 0x1b0a0fcc03103f1)) (q (w 0xc4348462b8062 0x18be01888a28c5b 0x269a319c03110bd 0xc4452463d8062) (w 0x3e018800e8cab 0x216232fc03113c5 0xc413446618062 0x56018801484d3)))) (q (q (q (w 0x225a00cc0310031 0xc441946658062 0xc60188b648ccf 0xcfa001c1b70005) (w 0x3c3604669848a 0x1b0e51687348d23 0x190a366c2570b45 0xfac38c473d85fa)) (q (w 0x29c432f43eb8f86 0x11b23abc2eb0cbf 0x54346478d866e 0x1a423cfc00f0032) (w 0x19c2348c019002a 0x6a23d7c00f0032 0x199c33088d90bc6 0xbac15582611236))) (q (q (w 0xd0c18886668353 0x199c4eb42ab8692 0x1f2615582e50c7a 0x122a3e9ca3516bd) (w 0x14f45894047808e 0xb5416d86428917 0x54c0a782a28fbb 0x23240bb848a8fbf)) (q (w 0x273c082448b86b6 0x24941d64821862a 0xe145b089bc9067 0x214607a885090a7) (w 0x235242ccb4b0e91 0x8f404c485f82ee 0x8f61dc80610882 0x202c06188ff09b9)))))) (q (q (q (q (q (w 0x240a43cc7f301c6 0x202c0618b4f15c6 0x38c3f9489788aa 0x122e24589929133) (w 0x1f435285350035 0x1d0a00dc0750102 0xf1c3c6410d821a 0xe1e2518455070e)) (q (w 0x1e363dc8b610f6d 0xdfa451c2db1755 0x543d748a58512 0x229e5a587928f5f) (w 0x18f2455c31103f1 0x1682155c2ab132e 0x92c19748b98b06 0x170c3fe48bd85fa))) (q (q (w 0x1c223fec54306fe 0xc37586ed081e 0x23642638aa891b3 0x2c3c08248d98186) (w 0x30c46c86fb027e 0x203438448d98006 0xc22a846b093e 0x1fcc071820c91d3)) (q (w 0x4fc18a88e9097a 0x1bac46c86170df6 0x2cc4082420d8006 0x185e26387f301c6) (w 0x1c2246cc2250331 0x185c37d813f0632 0x185e00186b30186 0xbd443b80b7070d)))) (q (q (q (w 0x115423586f1130a 0xe1a474c3890dfe 0x12c47486ed01d2 0x134c3f9848701c6) (w 0x83437a861708d6 0x115437886ef0dd6 0x18240d4420d8006 0x1cd420787c28353)) (q (w 0x53c52086e88c2f 0xcdc31183c491d3 0x141219bc0cd018e 0x129443c43c58ad2) (w 0x141440886168a0b 0xc4c4554811827e 0x22ae4e5885110f3 0x1f0c4558aa90e69))) (q (q (w 0x36428286d30d36 0x83409f881101a6 0x2264082481189a6 0x1fca44cc4d31022) (w 0x141434d8075176a 0x38c5ce867c9157 0x240e53881a891ff 0x22ac48188ff0fe5)) (q (w 0x67c03a81d49157 0x1ba433e866711ff 0xbac1718a57053a 0x226406980d91156) (w 0x199e269820d1022 0x121c3a48387112d 0x39c0768ae30e52 0x11543f980e301de))))) (q (q (q (q (w 0x8f44644811966a 0x21440d1835b070a 0x1ca4236848710be 0x8f622a87f301de) (w 0x218c4b680ef0e51 0x19540cf81d50466 0x1d3c09e823d053a 0x3fc07c86790a0a)) (q (w 0x204406180d301b2 0x1afc269820d0eba 0x199c40840ff8cce 0x122a11ec20d09a6) (w 0x216423684870742 0x30c22a87f301c6 0x83433380ff047a 0x141443240ff89a6))) (q (q (w 0xaac077870a847b 0x134c2828718853b 0x38c14e448b81fe 0x122c304896d0d6e) (w 0x3fc386823d0e4e 0x2eb207fc20d09a6 0x49c4d9420d86c2 0x1bfc1c486f51042)) (q (w 0xa844be82d30b9a 0x8f618e86ed0502 0x1634236842f003d 0x196c34383670722) (w 0x18e431d864b0c32 0x147c11481990c6a 0x180422f85dd0816 0xc180882f01d2)))) (q (q (q (w 0x1fcc22a84870096 0x2f0416f892c803f 0x18041e3832b0816 0xf9c18280e70256) (w 0x30c405846d0946 0x38c025801f047a 0x134c52587f3090e 0x3fc00184550de2)) (q (w 0xa762c385fc847b 0xcda1b0cae30f0d 0x12c1a689110bba 0x11545d487f3090e) (w 0xe1a19bc0ff09a6 0x12c1a6836781ce 0x115424383371016 0x1cba19bc4d30fe6))) (q (q (w 0xd861b08b4f15c6 0xf2431180271331 0x1804205836106ca 0x244418285a50bba) (w 0x12c1a680e3047a 0x2cc19b8455090e 0xe4607f84d30fe6 0xc1407386230c19)) (q (w 0xd34071836106d2 0xf9c22a84870096 0x11541c8880b08da 0x8f407f84d30fe6) (w 0x15245ad4361866e 0xe463c287b70d36 0x6c084813d0d55 0x6c1c887348037))))))) (q (q (q (q (q (q (w 0xb7c196824504a2 0x2f041b4885b125a 0x1834205812b0c46 0xc1407385dd0c02) (w 0xd340718a4b1222 0x1fcc22a84870096 0x202c23688bb07ce 0xd8406180d301b2)) (q (w 0x1154269823d066e 0x121c1a6801f01fe 0x6e07f845509a6 0x17345b0892b1721) (w 0x6c3878386803f 0x2cc23484870096 0x134c3f9845508da 0x3fc571871281ff))) (q (q (w 0x30c07180030dd6 0x134c22a87f308da 0x214c46940ff8036 0x1bac0618ae2847b) (w 0x9463f980e30006 0x21fc52e842510b9 0x1c3c39189c10772 0xf9c3fe871d010e)) (q (w 0x1c741c682511016 0x1fcc1c280e30ffa 0x1154243823d06b6 0x6c00186eb0e16) (w 0x6e5c484d301fe 0x81414940ff959e 0x9462c3859e847b 0x229c42c86c70555)))) (q (q (q (w 0xd2c1b342ab9696 0x182442c43378096 0x208a155c8a70556 0xeec3ac875310fe) (w 0x4fc3a480870ffa 0xe144dc83370556 0x11543f980e3090e 0xd6c269801b0006)) (q (w 0x26e400d42ab81fe 0xd8643087fc866f 0xd7c1c484a50f19 0x121c1c282ab01fe) (w 0x1efa1b3c4d308aa 0x1ee21b4c455118a 0xdb446287850ffa 0x121c1c2836706d2))) (q (q (w 0x6c22a87f301c6 0xe1a155c2ab09a6 0x1fcc24380e701da 0x3fc1a584d308aa) (w 0x65c31b866286cf 0x193c27884a3032a 0x1ce439b838d10b6 0x12c1dd85430a92)) (q (w 0x1cfc3f98487070a 0xd6c269800308aa 0x21c07f83e70696 0x2f1c15583670e5e) (w 0x18f454940ff8036 0x1c243328609132e 0x1acc19b86ef027e 0x3fc3f980e30dda))))) (q (q (q (q (w 0x230c24f84d30006 0x1bea155c4550036 0x6c22a82ab118a 0x6a001c00301fe) (w 0x17ea001c0031012 0x6e2ad855f09a6 0x148c3e840038006 0x15742ad8187034a)) (q (w 0x150420e853281ff 0xcde495852e8557 0x2e9c15c823f1255 0xd9e0d287fd06fe) (w 0xa0447182bd12f9 0x84e18b8212857b 0x24fa0d4c13f0351 0x23940fc43178afe))) (q (q (w 0x8c432a8b5712de 0x21c2a481db03be 0x2c04085436982ee 0x1f403a867c870f) (w 0x144c35c85108723 0xf9e09c81c6878f 0x139220ec30110b5 0xf2c1e783f109aa)) (q (w 0x236a22ac9c90bd6 0x15f4297448b8272 0x172458f44a38bfa 0x8641fb857a8a0b) (w 0x25c415385130a22 0x1ae228fc1770a8e 0xee28985110076 0x156e2da85b90546)))) (q (q (q (w 0xa9c141816f03f1 0x169447a455d8542 0x1836263841c8abf 0x942333c25b0d29) (w 0x15f429846878496 0x1c3e49483548d73 0x76c0dac2310369 0x9142d0423183be)) (q (w 0x1614424478d884a 0x1ff62a385d68fe7 0x4245e480f50ce5 0x204607982be9017) (w 0x208607980f50ce9 0xaaa411c1651091 0xe345d042ab8b92 0xe1435c4853871e))) (q (q (w 0x133c2ee891c8d73 0x2176263885a90b3 0xa5c18f802908d9 0x182426387c08053) (w 0x255431e431f8eb6 0x1cf617b873c90c3 0xc9a431c30510b5 0x10c455a487f84b6)) (q (w 0x226603683ac912f 0x19820b5c15d02d5 0x172454748a78466 0x22ee37f86fb1157) (w 0x230e24480e306d9 0x2326278815f0a01 0x214e44a8a5d10a5 0x155a469c0b9057d)))))) (q (q (q (q (q (w 0x5945df48db8c8a 0xd2c10649178332 0xa6443886f2841b 0x174e2a285d28697) (w 0x4fc0d485090cbd 0x6020d4c2eb0c0e 0x33c13641818422 0xd2459088788cbf)) (q (w 0x25cc0a548718686 0x21c4176863d10f2 0x16142af487189ea 0xc2430085ff0b0e) (w 0x249621d84d88abf 0x143e28785f70a25 0x17de1bb817f0a25 0x442437c08710dd))) (q (q (w 0x52a088c123011a 0xcdc2994123846a 0x3c00a8674846b 0x874178492d8032) (w 0xdc61b888ae927f 0x1c62457c1870d71 0x25d44e449579136 0x161c3f9495b8bd6)) (q (w 0x25b64e781088fe7 0x25be2f585bb16b9 0xa4a4b8c3030ec9 0x624448497382d6) (w 0x283a4bac6210fba 0xfc44e449799382 0xc1424b498d8bd6 0x266603381c29327)))) (q (q (q (w 0x2dda01bc03707f1 0x80451443f98502 0x185659a8614934f 0x2b3205bc45d016d) (w 0x29c42ae49af899a 0x26f61a68bc08abb 0xb024cdc5591335 0x101452942c1869a)) (q (w 0x23d651788f4880b 0xfdc2ec85071181 0x12cc2f585b708ee 0x230630285d50b66) (w 0x2c8a481c2eb1205 0x4ac47e49cb884a 0x1efc44d87d4939f 0x278e269886293af))) (q (q (w 0x279e2f084ad08a9 0x167a4fdc0770779 0xe0c1dc459f840e 0x1dbc08449ff8216) (w 0x239428a83b506ee 0x18cc2bb85ed0b76 0xd241a1831110f2 0x16d42e189548623)) (q (w 0x23961228b9486ef 0x249a4aac95f0c01 0x95c0e742e785ce 0x257e09f8756924f) (w 0x1902500c5290ff5 0x92c3224a0783f6 0x19542ae424b84a6 0x117c45786008abb))))) (q (q (q (q (w 0x121a457c4c7112a 0x255618284d312aa 0x1802514c39906a9 0x170c2be82c305ea) (w 0xe1407185330a62 0x131c2e688950912 0x195450281f89487 0x293e2dd85ee940b)) (q (w 0x1e3a00fc23f003d 0x57c1a54a53810e 0xbec28e86428697 0x2dac249848694b3) (w 0x1f72249c65b0c9a 0x66a32dc621053a 0x79431a819b808a 0xcbc16a82db044a))) (q (q (w 0x2722442c257110a 0x17842f54a638bc2 0x143c01c8a9094d3 0x13d429d83731126) (w 0xe601c847e94e3 0xd161a282650cc1 0x1986169893f0c79 0x24fe0a98151057d)) (q (w 0xb0a549c14709bd 0x102c49a4aa984e6 0x12340a4845b0fea 0x131c5258afd0912) (w 0x21e40d58aa88817 0xb4c176863d052a 0x6ac0fc49358b9a 0x15a42ca87749553)))) (q (q (q (w 0x2ace17a829c8eeb 0x2d4255bc15d0e41 0x140a567c4ad096a 0x224a571c5ad06d6) (w 0x1452449c4f50a76 0x198257dc57506f2 0x198639d86bb0e56 0x1aee1a188a70691)) (q (w 0x1db625784b70ed9 0x23c2453c25305f5 0x23aa0bcc4f502f2 0xbd42be85310ff2) (w 0x290c2d387f50bf6 0x2ab2475c5cd098e 0xa74281850107d2 0x16a42d6828f10ee))) (q (q (w 0x7e00f8334851f 0xa6414b8277051d 0xa7654085f0851f 0x140e16b82df0c85) (w 0x229e19588a70661 0x133c22d85dd0931 0xb6417086428933 0x28ec1b188549487)) (q (w 0xb4c14e436382ce 0x16a413c865a853b 0x196e14c82970642 0xc9616983251675) (w 0xbd429b85c316b1 0x5243fa83850afa 0x21562e68489091a 0x1fd42be8945090d)))))))))) (q (q (q (q (w 0xcdc48f49458c02 0xa640fe8330866f 0x299c3a8491f85b6 0x131c3fa88ae9603) (w 0xacc026848c915f 0x176c2514b0981e2 0x20a2251c5b30b76 0x2d8419a83850afa)) (q (w 0x1dde0af8776866b 0xd4a414c2550389 0xde41ee80150032 0x6944754b0f86fa) (w 0xd341a7848691d7 0xb7c16b8a58869b 0x116c2444a59914e 0x6e40cc44cf899e))) (q (q (w 0xb7435482931436 0x9d459a86190c6a 0x2eba0dcc8910602 0x10bc2d185a10ade) (w 0x26fa0f1c66303c6 0xa4a2b7c61b01da 0x150c47546a9804a 0xea622e83a891d7)) (q (w 0x2bf426f84c3147d 0x25d409c832c947f 0x2b1424a80f10166 0xcb659a82570602) (w 0x2c4e18581891161 0x212258fc257164d 0x177455a4b21894e 0xc8421785ff0fea)))) (q (q (q (w 0x25c41944321864a 0x38c5b943258ace 0x25c61ad8b3c8acf 0xa3e1398b2f051d) (w 0x2c9612b825b0d25 0x26d459289910e09 0x22924c8c127027a 0xb6c19048a581e6)) (q (w 0x244444e83290bb6 0x182190c4d3060a 0x18f435d44238846 0xa52592c609132e) (w 0x9cc2df801f053a 0x21d415f82b9167a 0x30c25985cd034a 0x18f41d1401f81b6))) (q (w 0x182425e8997127e 0xa7633c813f101a 0x24c42aa839b161d 0x2a02251c5e10946) (w 0x128c2e385f109ea 0x6bc2e682c305ea 0x947 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(3,6308732987),(7,119860593524869),(8,116560313360519),(10,119860593524871),(12,119860593524883),(13,876631),(15,42041521160453808374288313939001516085),(20,16617074155171688346047988177509171206),(21,62871669684270893737582734),(24,1013429776953188487),(25,66800826099900788803485832),(26,71335072983970160288530573),(27,13221855373),(28,990909029164556421),(29,70126147164364328548991125),(35,391858249034440711),(39,10738630791),(41,53332152950839),(43,119989097627488584571437060),(45,11208491143),(50,117108727005331),(55,110016382110509113201205268),(78,56630687752199),(88,819750800968704151),(91,47832111415315),(104,122105677245192745599516722),(127,100616656707691),(134,1134990129024237622),(136,2150163222530794297853257200074769),(145,8560329707621518287023),(160,463901001410486280),(162,15089819494550180372486),(163,436896998047211552),(164,60479448473622),(165,8781695141208258961583),(166,116010624778388),(176,454917444138770437),(180,88255311515560969450618884),(181,2150098843603716500108249126813702),(182,62129588150313),(188,8560329707623531487365),(192,851279296895164548),(193,1026915284316102788),(194,1026919682631049348),(201,463904850171019311),(202,56631426015279),(203,10846928735012546469894),(204,10847144907794660253702),(205,10847144912193109417993),(212,9335174021312259989666),(216,117108055801989),(217,508967237542346769),(218,1035927981732978822),(220,252559415088166864237891731460),(221,117110606307506),(224,391858250309730311),(227,508960090045882400),(228,1008923427472842921),(229,109957673000977),(230,508963389520404553),(231,532528),(232,1153045214430617760),(241,8032114009534794968867087099314217),(242,1769972931565568044),(246,6510329936),(248,12886466742),(249,792726454290939941),(251,121502545199169),(252,102266259734690),(262,262470492295739760873408970758),(263,9445800424966601416864),(265,9076662877660418261155),(273,56631627227183),(275,30239925592079),(277,35737819283488),(280,70126183859670450447646854),(282,9076843046387410387110),(283,1107986125795221654),(284,125355601207437),(286,490925348289396781),(293,15089945617330784911409),(296,62129655119919),(308,869296994543485073),(310,454910297112125460),(318,47832447107091),(319,14905446628855839531040),(325,515044717905919157466534314116),(327,184095772001244896231407376491206402036597795984801812),(334,42041825396599978142191068809540960320),(341,75264155684696198229573766),(346,463918594737496105),(348,104465886920854),(350,1107986125795016852),(352,17614360255194815450199064448174727207),(355,33539064520742),(371,1139536062601142440),(376,262463237818372264576912883718),(377,138551351550127),(381,1819512527936544812),(388,770107),(392,5192923325413125664302841235521696),(394,110513066606725),(395,67627549253702),(396,76472859994752709356159124),(399,77682819079699906169593920),(400,42041297776617256470854164363486863408),(402,2150098845719521151878435837214726),(406,2292174757820628410412116864213013),(409,8412674664949647474820),(410,8523427186985136799831),(411,616568497062355384218412236966),(412,140754200338633),(414,97311141625911),(418,5192923322692747408753945948192913),(421,77380587498685011130130452),(422,6308945987),(424,262474118076966323544475885574),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(432,69822882498114117493244036),(433,454903698095767557),(434,454917444139106381),(435,1040442027123482774),(436,9335083936124767641762),(437,11953868503918762827780),(438,824241202765029470),(440,9335097462319832735945),(443,9445755388969857966240),(447,1040432131183288470),(448,1026932878649892996),(449,125359158239381),(451,666607518151852124),(456,138549807693961),(457,12027736550504854511622),(462,113263121064070),(463,126457663250566),(465,77380587498735597725679710),(468,51682885427219),(481,633901772789619494721535385668),(482,130298906443812),(483,70126147164364328548991108),(484,15053020595190753755202),(486,923326993851793540),(488,463906499438485545),(489,932334193106534532),(491,6936790978778857381961),(492,986377388634980484),(493,454910297179234340),(494,119860593524899),(499,508960090045882433),(501,8265010621120264978484),(502,1153060607123661005),(506,1153060606586691772),(508,125906363785349),(509,9445872512250003554485),(510,139104932864183),(514,62128246104143),(516,463924644199129120),(517,262472607989657015174050349078),(518,62128246087753),(519,1139516820879220884),(520,136905708085417),(521,9445854490153905987752),(523,62127776063527),(526,508963389050462263),(529,72240955565824604694970503),(532,454893802491289620),(550,119989023840511190087385094),(554,9445872513899271299292),(559,51681207705638),(563,1139534413736353968),(569,454896551270432809),(581,508960090381426753),(585,4516045199375589387113056489969447148821430278),(586,26391030702085),(587,35738289086512),(588,50583642497050),(593,1551071084091064514279811181171351422463442275999576809604),(604,11878801470),(609,6510305312),(615,6107619350),(633,200118431785009),(635,15436906723),(637,29140078370836),(638,508960090381541449),(641,1819512527936528430),(642,16711999657),(644,9445872513349582291125),(645,1049450876786745509),(647,626467786025566774630070681732),(653,391858252256043027),(654,62128715710511),(655,9298280535363058737300),(658,6510329941),(660,67627347927078),(664,1071984270166769830),(666,125906229469331),(683,1010189298707611369461237751830),(685,74659729681894429093699748),(686,9334867748498441519252),(687,279806489139381420537086984228),(688,51131653275669),(689,51131653275696),(690,98531217785703672605704233),(691,10134151233),(695,119989355976491107170271236),(696,6308716599),(697,1639370194458083372),(700,130307430383788),(701,138554371571884),(710,13503521126143398363182),(712,16040902862),(713,16040706222),(717,99515802632276),(719,508967235126427693),(728,495452588557656105),(744,810742502202318997),(745,1153058410315161801),(754,77682819070750989487849650),(762,47832917008403),(763,8560320698774204096645),(769,62128917061673),(774,4169428084752130777143),(775,1135044011805638848),(778,2656412220204165152772),(779,8265010639265696841782),(780,1769950938648330244),(781,1787965337157812228),(782,9445602263833211363488),(783,1751958533056086060),(784,1823994134176776196),(785,1842008532686258180),(786,7748447747163028619411),(787,262460819745340580137078677510),(789,539804728798110070748749037703),(790,1040435979809554582),(791,9298203974172413624516),(792,3350821),(793,105015844151461),(795,3252519),(797,3350823),(798,1139516821281816738),(799,14352044320389790793794),(800,1783483730447679532),(801,1819512527466643500),(802,1842030525603495980),(805,14499618272979467206722),(806,14942340130748496445506),(807,62129319952422),(809,3252549),(810,1139514621721690274),(812,3252551),(813,18777495539307655967587166688951451652),(815,454910297112125493),(816,5131927531707496608902344106737670),(817,14610298737421724516418),(818,9335065917328345809041),(819,6641476447008549404721),(820,869299194304921649),(822,3318097),(823,8523251546599468048471),(824,756685010740740136),(825,1026900988382969956),(826,900800198816596040),(827,954843394345042004),(828,864771401797632064),(829,33853944758301934177763377),(830,138548264091780),(834,80273342496880),(835,62129655259183),(836,80273342496854),(837,819735405523927094),(838,1035908187637710950),(839,794716),(840,981897982156111924),(845,1008886589873487968),(852,270245118055981061),(856,9335097462319832539309),(858,1153027620096835729),(860,1044962118283944007),(861,77380587498735597725696160),(862,9445872500153832145056),(864,810728206269186100),(865,8264988121267559989302),(866,117110136373384),(868,1153027619291398205),(870,508966136890007593),(872,959377233696587923),(874,794709),(876,1121523864859746468),(878,8523422693281852891271),(879,62128715882575),(880,959377233696596128),(883,8117526758669507674244),(889,486444288650321940),(897,123615875086332472095555588),(903,74356280534697629862477956),(904,864791743903596608),(912,88859811120683203371794438),(917,1491011),(918,47833118335029),(926,14905446628856175190060),(931,454900949786730537),(939,77380587534764394274947232),(944,76472860084835697019748486),(946,2150098844208105591415721020260358),(948,8412530547011919970441),(950,9335169515514951745656),(951,887309742778802308),(953,1116993323036344440),(954,76472675504756587171135569),(955,486444289120182313),(957,47833118335026),(958,1116972980930379896),(959,8560329705973257527462),(966,114910844297326),(975,1035947774888738918),(983,981897982156013608),(990,2251609936497483573855380341899308),(996,77380587377132908953485472),(1001,88859848212345678522023959),(1006,14905446628856040955950),(1007,12148039828),(1009,123314603042287727302688800),(1013,35738154885152),(1014,4362567735),(1015,463922444504809545),(1016,463924093772251215),(1017,279808000481105357465559973932),(1018,6308913214),(1019,463922444504735766),(1020,1071984270166614182),(1021,67077793439806),(1022,136905708314793),(1023,60477300727830),(1024,51681207705622),(1025,51682885394454),(1026,5192923331458787924176897119510676),(1027,34088551882774),(1028,5838921781),(1029,8412539544313422446692),(1030,1139534415682830529),(1031,5839142934),(1032,1107986125593821331),(1033,959382182840926341),(1034,959382182841196677),(1035,1157564209166024768),(1036,141303955062848),(1037,60480052568134),(1038,120960574963893),(1039,140754200109225),(1040,900820540922560584),(1041,17614319690372888063741565640496234533),(1042,8707894651363880632489),(1043,32946918338680239438708780),(1044,292756518183510024),(1045,1139527817807634633),(1046,1013427027099844741),(1047,67076518060087),(1048,135802303979668),(1049,54406975053898435843751944),(1050,30240126828564),(1051,756686656652083240),(1052,900801844728102964),(1053,819737051435286580),(1054,16712007863),(1055,136902688039081),(1056,1116974629257904180),(1057,138548465008692),(1058,81921133150260),(1059,508963387641036817),(1060,262470492037476332793191841836),(1061,17181909175),(1062,117110606307475),(1063,9445872513898734166197),(1064,104465886945415),(1065,18279035132505548083509082654974820356),(1066,8523220012051395698710),(1067,109407715909714),(1068,62129319927895),(1069,62129319952446),(1070,508963389251969086),(1071,1031427681043259561),(1072,5192923330550765231742688251101344),(1073,62129319952449),(1074,810736450055700532),(1075,954851638131720256),(1076,123705863356480),(1077,88517129191488),(1078,56631627382820),(1079,127556839088291),(1080,5192923326320926995790571054055584),(1081,6308978750),(1082,116010759012502),(1083,6308741171),(1084,869299743725289634),(1085,1040442026653720711),(1086,16039788606),(1087,4169256928723025002513),(1088,51682885484566),(1089,53332153073696),(1090,1260136400390260315981450312678316257067565065),(1091,32989040254996),(1092,1157561999203737653),(1093,10737590281),(1094,110511657238673),(1095,35737819299878),(1096,35737819324454),(1097,1040457422299799716),(1098,53332153090118),(1099,153825244086834827106400024754958344110124),(1100,653656521952603979257793789956),(1101,3800466176181140906025),(1102,4362469408),(1103,6510092336),(1104,144296838723723621971026709771024144056324),(1105,454899300049502253),(1106,127005875314835),(1107,14905478176593689411616),(1108,32989040255012),(1109,139104932913377),(1110,100617461989524),(1111,8560329635047307460663),(1112,34088551882790),(1113,53330676531248),(1114,463926291520200745),(1115,55531042119757),(1116,508963388110798895),(1117,9335173989970070994984),(1118,508942495712141344),(1119,454892702644117542),(1120,139104932864213),(1121,6752017294366746533970),(1122,53332018872373),(1123,486444289657053225),(1124,486445391383273513),(1125,97311141625888),(1126,508960090515308561),(1127,454914145604223049),(1128,454910296508121096),(1129,9076622340864584360083),(1130,103366375415972),(1131,1031427681043259565),(1132,10847144917140509089798),(1133,144296340851457172001687375244899727515670),(1134,4169419059958408093734),(1135,508960089911664705),(1136,103366375415941),(1137,99517749108884),(1138,761198506106298407),(1139,454899300049428500),(1140,106115154485411),(1141,8523301086195570450519),(1142,53332488675360),(1143,30240126844950),(1144,8560320698775009263749),(1145,47833453846550),(1146,2292162378722577750530310229311524),(1147,1031445275242299525),(1148,92365487071272),(1149,53332153114677),(1150,35738154827808),(1151,792729753027379335),(1152,6510329948),(1153,9335065917328211648672),(1154,110512261300372),(1155,83018967040070),(1156,9298023809293577765012),(1157,67077793366063),(1158,54432335847494),(1159,120960573808661),(1160,8187994177),(1161,9445872501804441968788),(1162,864796143695265936),(1163,17614340000011127101951973209923690502),(1164,495452589698629654),(1165,1153060604975915181),(1166,67077793439838),(1167,292763115857379348),(1168,869298644079460514),(1169,1062975421308764229),(1170,508960090515800081),(1171,7583834153),(1172,1107994922022486151),(1173,16040648878),(1174,981897982156275784),(1175,463922444504735782),(1177,16711999689),(1178,5132021616359666952859180178251796),(1179,99517749002373),(1180,463926292795170823),(1181,62129319985222),(1182,62129655570480),(1184,9445872500153832251552),(1185,1153060609605869629),(1186,74357461319966529617059902),(1187,138553499295951),(1188,2064479),(1189,10738647173),(1190,136905708331237),(1191,16711999717),(1192,508946894630821896),(1193,508946894631018513),(1194,74357498236005660052045889),(1195,554651543062154149557237612585),(1196,1040435979809603759),(1197,77380587633862830483800224),(1198,1026937826452086931),(1199,77380587534781987266404520),(1200,126458065182804),(1201,62129320009766),(1202,463918595878494230),(1203,9076843046387410083975),(1204,77380587377131808972079252),(1205,117112082825397),(1206,6752265023685152243752),(1207,5192923327529889708908190853595304),(1208,1139534415078768709),(1209,17613609731754312494234035557071208454),(1210,17613609744134619581452544328597553156),(1211,360328106927792145),(1212,1035926876851806260),(1213,1040432131183132807),(1214,9076662876011016405140),(1215,1031423832416747653),(1216,1108016912255041711),(1217,60480052568102),(1218,1040435979809628310),(1219,12215050373),(1220,4169256928723025076256),(1221,824249997582819351),(1222,9445872513899271258321),(1223,463924093772251209),(1224,1013402285940154421),(1225,4362510384),(1226,1157548814124613768),(1228,328789163828887559),(1229,279807395833728110513388732462),(1230,824251651279978631),(1231,136904298733751),(1232,138548129177641),(1233,954842291477291049),(1234,1139534415078768788),(1235,4132561606655657517102),(1236,74357461319984126634999870),(1237,959382179284066437),(1238,138550679625751),(1239,7584096273),(1240,99517816037510),(1241,4362567712),(1242,35737685065760),(1243,959359089606967336),(1244,532533),(1245,2048766033420227578026672261546020),(1246,262474119257666047147497807878),(1247,119989355976491107170304004),(1248,126455917699124),(1249,508942496181780497),(1250,8301971678658546483336),(1251,824258248953725061),(1252,9445872513899271258316),(1253,941314451909910569),(1254,633901773896644841369205645522),(1255,4362567728),(1256,824257697989820468),(1257,508966136420106257),(1258,463922444504735806),(1259,69521499273637190808559657),(1260,121502545199136),(1261,990909030103941189),(1262,633901773121805020831254225044),(1263,7047444454062500708488),(1264,103366241173637),(1265,62129319895105),(1266,90716488089668),(1267,1153060608130425051),(1268,130307430383781),(1269,2150190453584585897409895756611588),(1270,77380587534779238151790760),(1271,141303889002561),(1272,508963389520142377),(1273,6510305342),(1274,123314603042287727034376258),(1275,495452590638030889),(1276,508942496047636512),(1277,1044949476249747591),(1278,74357498236005667703169159),(1279,68916926115773679280586888),(1280,508967237945114662),(1281,75319768064036),(1282,77380587498728999716487330),(1283,1783520567308533806),(1284,108309143920676),(1285,1026932878649893029),(1286,586852494772573226141796941972),(1287,7382769729),(1288,7382769719),(1289,7674777890300112208007),(1290,990909030104211589),(1291,62129320009798),(1292,981897982156210240),(1293,3691388975),(1294,247725470047715335),(1295,3800484172986658979881),(1296,35737685082148),(1297,117108726890629),(1298,6308634671),(1299,2287643990610569142309),(1300,8523301094991194112132),(1301,25390246441303524251942918),(1302,103366375415956),(1303,7181475876),(1304,7382507579),(1305,247725470584791078),(1306,56631425687559),(1307,59380540940324),(1308,11953868506667541897220),(1309,454892702778163205),(1310,59380540940356),(1311,119687567288492760521785376),(1312,1139516820879220900),(1313,1819512527668027438),(1314,77380587498735597255950484),(1315,876638),(1316,6308741179),(1317,6308765755),(1318,1153060609606778989),(1319,1153060608063275196),(1320,108312969494662),(1321,92917927379016),(1322,1026940575633997924),(1323,106115557138606),(1324,14905478176595635609632),(1325,7382483003),(1326,7382720599),(1327,14905446628855839596585),(1328,119860593524822),(1329,9445872501804106473676),(1330,8412674679794329354372),(1331,454892702778335252),(1332,1153060608667255003),(1333,122407650382626226256314434),(1334,14942340134597927993410),(1335,4827785482278566801817606686490711),(1336,626467483794107376720407855272),(1337,119860593524848),(1338,8560226109437932347527),(1339,609136625549358428175966994566),(1340,959382182505652371),(1341,508966138433806377),(1342,7382745153),(1343,3800484178484821090336),(1344,1067478469435760772),(1345,463906499438460975),(1346,463901001544548359),(1347,56631426162767),(1348,7859218307238809895077),(1349,53332622876737),(1350,17613609726801645310645872814238875652),(1351,139104933036257),(1352,1139534415078654100),(1353,436900846740561952),(1354,824241203369066535),(1355,1107986125593673863),(1356,130298906689604),(1357,508960090515644448),(1358,99516540919941),(1359,139104933036225),(1360,508942496047562769),(1361,7785431311700773118084),(1362,136905708314825),(1363,62129319977025),(1364,8523233532201361793186),(1365,1049447026616762533),(1366,262472003526792244406432153644),(1367,8412674663849934520452),(1368,8412530547011919970436),(1369,105011548659759),(1370,18777495608639855208526839753340338220),(1371,727939572700690847966047551493),(1372,136905171460325),(1373,9445872513898734256301),(1374,454917444139032612),(1375,1031445275242807497),(1376,9445872506202488479932),(1377,495452590436966473),(1378,35737819324438),(1379,120960574963845),(1380,117110606307488),(1381,66498779337639292866560134),(1382,62128917299217),(1383,9335065932723455115348),(1384,53330676473909),(1385,103908211351584),(1386,74357719601440902302261449),(1387,1031427680908943508),(1388,6510272579),(1389,4362469393),(1390,4362412049),(1391,46733606707253),(1392,70126147096801536703266948),(1393,802215673933267005062020104196),(1394,69521499588933697965695072),(1395,8449599694789078581381),(1396,1031441426750709908),(1397,135803981824148),(1398,123708011364500),(1399,117112082899092),(1400,292768063391268881),(1401,136904768757953),(1402,17181909223),(1403,1153045214429700177),(1404,9445872501804441968821),(1405,9335083949870810767524),(1406,53332622811168),(1407,35737685082132),(1408,68915855556017683991699476),(1409,3691397142),(1410,8560329692229227577479),(1411,495452590638293065),(1412,423386197420032007),(1413,1031445275242733716),(1414,1031445275242733749),(1415,1031444175731146949),(1416,125908377215123),(1417,30240126918697),(1418,508942496182009897),(1419,4362526768),(1420,9335178524913699397813),(1421,35738154885168),(1422,508967235931873297),(1423,508960088569323561),(1424,2150175606465544500002193808932908),(1425,508967236401635369),(1426,626465670073192429766506184854),(1428,8560329696078257004680),(1429,6510092348),(1430,108312633966725),(1433,712771),(1434,67),(1435,110513200824455),(1436,105010944598110),(1438,1139534415078768836),(1439,120960574890117),(1440,117110136520868),(1441,13221675141),(1442,1139527816666603701),(1444,123708011348104),(1447,1031424932129874068),(1448,981901280825409620),(1449,262470492037476332793527459884),(1450,16040706225),(1452,1040435979809603750),(1454,71335183677961894102401192),(1457,83019436843090),(1459,135803981824147),(1460,53332622778385),(1462,53332152926230),(1463,62128917299273),(1464,508942496181854240),(1465,5839003670),(1466,53332488675408),(1468,139104932602039),(1469,17181909203),(1470,959366238378991749),(1471,62128917127200),(1472,532540),(1473,1548353),(1474,12684107808),(1475,1153027620231053457),(1476,712759),(1477,252559716987521837668862312452),(1478,959376683940782227),(1479,51682885648391),(1481,1026913079789002789),(1483,1135017066924613713),(1485,508967237542551600),(1487,1008926177124515936),(1489,122105418783588137889505312),(1490,1153060608667254963),(1496,62129789599789),(1499,328789163828871185),(1501,3726571094802407170065),(1502,117111143178419),(1505,105007723020320),(1506,463904850171043881),(1508,10738622600),(1510,508960090381090833),(1511,53332488618001),(1512,508967237945180222),(1514,10133889074),(1516,5839003703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6404981230149 0x254c01b81f912ce 0x2a042bb85070dde 0xa1c2f785f10c12) (w 0x173425185bf0b86 0xd6c00983a10966 0xbc455982c28247 0x1d5437782730b52)) (q (w 0x48c1698935052a 0x6bc02080130b9a 0x128e49a86ba8247 0x14da091c1231679) (w 0x48a211c39b0846 0x7c0618b3510ea 0x36c14e81af0742 0x48e2e684b301aa))) (q (q (w 0x1bbc43a897112a5 0x48c09e813f0d32 0xa740d783a1003e 0x173425980d501b6) (w 0x128e30484a28247 0x4c0918759027e 0x30c25985cd053a 0xf62091c0db01aa)) (q (w 0x74442a84d502a2 0x1c44406860909a6 0x141e07180f901ea 0x1d6200fc367003d) (w 0x1d440af8a67051e 0x1d243778a7109f6 0x173459a84a30eaa 0x9cc580428f8966)))) (q (q (q (w 0x1d2437782bf14e2 0x6bc00f828f027e 0x30c2e6829d0026 0x48c25980d501b6) (w 0x26e406a80db0a0e 0x173454b401f8966 0x48c5a1829c8247 0x171454884b30b9a)) (q (w 0x203a091c9a508c6 0x2694229812301c6 0x251200fc9b9003e 0xae42e182f509a6) (w 0x1a6a091c5cd057e 0x1a8a147c0d501b6 0x4ec03181c304b2 0x1bec1478105020e))) (q (q (w 0x48c0c381a5035e 0x26fc0f141238f7e 0x1e1214ec48908b6 0x1b7c37d829d1026) (w 0x215424481a508a6 0x1a6c2698309003a 0x38c07a80f3051e 0x1eec3df874f0246)) (q (w 0x7659a89b9003e 0x7e03180711065 0x42409e8667039d 0x21d459e835b003e) (w 0x36c36081af0e46 0x249c375401f81aa 0x1c8c00f871306ce 0x118c5a186c0803f))))) (q (q (q (q (w 0x171454b8a91134a 0x7e2e6801f134a 0x7c38688651649 0x7438c84b30d6e) (w 0x48e229880e803f 0x7c07189d1158e 0x7600e87190966 0xe8a00fc0930149)) (q (w 0x182440682d3097a 0x1a2c33c8887027e 0x17d42fc83a8814b 0x96421c816b0b42) (w 0x1a64377874905b2 0x1aea14ec7590eaa 0xb4c14e83678c12 0xd9a14ec835110e))) (q (q (w 0xa7437687290cc2 0x424038807500ee 0xa760208013166a 0xa7409f88090e51) (w 0x26e4259801d014a 0x29606d80d50186 0x4fc14ecb890e51 0x26e405281050747)) (q (w 0x2e2438540a5803a 0xa72052c01d014a 0x200c14a82d306ce 0x3e407b801309a6) (w 0x38c25980c301aa 0xd9c09189a486cf 0x294071801d1372 0x277c13283468247)))) (q (q (q (w 0x18f404880fb089e 0x17bc55d89a5157e 0x178423089e7130e 0x13bc0e883ed0d22) (w 0x2f6438688650c12 0x29409186b70e16 0x1912052c01d0966 0x17d41d48557044a)) (q (w 0x5ac22e80e904fa 0x221c10182750852 0x3c450e40fb906a 0x3ee13a80fb0247) (w 0x634240862101a1 0x296c00382b10bea 0x57407d8307058e 0x3ee13a88350852))) (q (q (w 0xac42ff848101a1 0x188418385df14b6 0x34613a812302d6 0x1c64101c8090e69) (w 0xd2a00ec01d014a 0x30c4ed40a58186 0xd1e1a58747058f 0x57c3a3890f0531)) (q (w 0x120643c862c86cf 0x221c14980250371 0x17d407882dd04ea 0x18820dcc301158a) (w 0x2cf2251c0c50196 0x95c4c945078702 0x146441e85411176 0x172454f874f0f7e)))))) (q (q (q (q (q (w 0x2a7c16e874e8aaf 0x2c6c39a45f98b92 0x1bec12b85f90aae 0x172454f874f0a0a) (w 0x7446087190f7e 0x40403e86768aaf 0x9cc14a80c3133a 0x11a1bfc8a506fe)) (q (w 0xb0c0c381c30086 0xa5417882730b5e 0x61c14482c28087 0x1ec03881c30cee) (w 0x10c061810300c6 0xc0c19881350d3e 0x1bdc12b832905ea 0x2cd43d082dd06fe))) (q (q (w 0x1c542b385cd0f3a 0x1cc2021c0030aae 0x1c5428c80430372 0x282021c0030aae) (w 0x234219856500d2 0x2124094865d0c42 0x39c2ee86450c86 0x1c2c28587171e)) (q (w 0x1fd444085ff090e 0x21e426981fb0c02 0xd0c34f89a305ea 0x2cd43e486650dee) (w 0x1e8430486cb0f3a 0x290a023c2d30006 0x286091808d8946 0x11c0dcc8090e61)))) (q (q (q (w 0x6e2023c0030e2a 0x182400186cb0f92 0xa6444581c48373 0x254c2b4892286ff) (w 0x21c429d878113a6 0x55c0af879909ea 0x199434f89a306fe 0x1e843cb86090d96)) (q (w 0xea418388da86ff 0x34422e80e90bea 0x11cc149802502b2 0x1cc413a8b13110e) (w 0x2cd43d0804706fe 0x1e5c0dc86f70f3a 0x1d2c00185190e2a 0x10e00185570086))) (q (q (w 0x1c5402189b910cd 0x11ca021c0030aae 0x35423c404784ea 0x6e620985d881a3) (w 0x28aa1bfc0cb1475 0x11da209c29904f2 0x136a219c4af08c2 0x127c26d44a3884a)) (q (w 0x16dc2e282ba8acf 0x3bc24642bb88f6 0xb1e16388c68bf3 0x171a0b7c16f053d) (w 0x54c0aa83dd08c2 0x23244a184728c5b 0x27a42f6465d84ea 0x20d2330c2a70b7e))))) (q (q (q (q (w 0x28613a8b130142 0x11f2333c5bd08ed 0xfaa36fc5150ba2 0xfae14680dd1712) (w 0x2d021e1c9db0785 0xa041998a91007a 0x12dc5cf480f81ba 0xbac14f4813895e)) (q (w 0xe02419c14f02a6 0x37454885c516fa 0x141a432c4b3103a 0x1f2a283c4b3158e) (w 0x11da433c7050eee 0xf7400a887586a6 0x16f406d80d507da 0x115448984ef13ce))) (q (q (w 0x7a445c4b3027e 0x9a400fc3d900e2 0xb9431e844f01aa 0x2afc5638479006e) (w 0x118421985ef1576 0xfb43718a730bc2 0x22ee259813f09de 0x12cc464c13f03a1)) (q (w 0x6b41cd853691b7 0x2324445439b8b1e 0x15e4560458f8966 0x27242df82eb02de) (w 0x1994227416f8966 0xfb42de8506921f 0x2692491c4b3131a 0xd5a402c4b3100a)))) (q (q (q (w 0x2cd4050493187ba 0x1fbc0c3898a8143 0x24d6263892f0fee 0x26fc05980b5016d) (w 0x49c3ab40b58ade 0xfac3a740b789ba 0x140c5d143eb8e32 0x250e25384e0927f)) (q (w 0x91c1974971885a 0x24fe49f82fd1317 0x9fe261864d04fd 0x265e57e84df028e) (w 0x26762638a4b0272 0xa044d982d30375 0x20a60358828937f 0x2a8a4dfc12b137d))) (q (q (w 0x40e23c810308c6 0x274613a80a108e5 0x2202081cb3f0205 0x208a440c30d01de) (w 0x10262788a370812 0x24024c5c3031315 0xc1c4b949d3893e 0x25ce13a81230752)) (q (w 0xa4c0918a4902d5 0x291c13a83a912e6 0x25ce2ed89108247 0x2e243768879170d) (w 0x9a44edc6ef0d66 0x1bbc46682e50d26 0x287626386b30e0a 0x2cfc041813b1015))))))) (q (q (q (q (q (q (w 0x1d4439b87870d4a 0x1ddc0918a9b119a 0x2b6426382d310ce 0x7140cd81be90cf) (w 0x56c1278a370337 0x291c44083090c8a 0x130c32683c90c72 0x1c3435b863d043a)) (q (w 0x287443387230e36 0xf7c2b484df028e 0x291c56c82190af2 0xe721efc12d098e) (w 0x1554297852d035a 0x18f437f839d9056 0x1c1437787af123a 0x16543e546398d66))) (q (q (w 0x137c1698867068e 0x20ac3894867898e 0x219c39186911536 0x131c2fd857d0c72) (w 0x16ec2de85db0bc2 0x173c1ef85eb0b66 0x1b5c4308750943b 0xb4c09183470e6e)) (q (w 0x27041ce863c868f 0xd1c38686910d6e 0x15f431c8a1d024e 0x17842638ad90bf6) (w 0x16cc2dd85bd0bb6 0x173c1ef85eb174a 0xf7e06e847e873b 0xfde177857907ee)))) (q (q (q (w 0x2a6c3a4836f07bd 0x178450c812d098e 0xbac3ac83f70bd6 0x4ec015439d873a) (w 0x10941fbc269012e 0xf2c46684df0d26 0x155429646398d66 0x25c01584150886)) (q (w 0x4dc349802b84d2 0x18f437f8639024e 0x1c14377891d05da 0x18e626383cb0d66) (w 0xbb431e83f70d29 0x1c3435b84250876 0x18e443384df0e46 0x16f426385fb0afa))) (q (q (w 0x16cc2dd85db0bc6 0xfde2e783cb1392 0x18f409b802b0d29 0x1c3435b89c105da) (w 0x18e41fb8127068e 0x131c56c85fb0afa 0x16f42dd85b30b9e 0x27242f185db0b7e)) (q (w 0x243427f402b8796 0xf7c32c835b0aca 0x2a6c2ca85990cc6 0x1d1457e84df0986) (w 0x247409684c70eaa 0x1bbc3ac84c70bf6 0x176c01582eb0ea2 0xe741e584011392))))) (q (q (q (q (w 0x127c26389008057 0x4ec1a2402b8056 0xd145668692868b 0x17fc17a87050d66) (w 0x274c47c85ef0bb6 0xd2a1a3c6ef11f2 0xd1435242c7858e 0x131c36b87cb119a)) (q (w 0x23341a28694873b 0xe7416387230d6e 0xbd42de85f30ad2 0x17bc2ed84c70bfe) (w 0x15e41fa8476873b 0xbd41ce8127041e 0x16f42f984c70bfe 0x1cfa1cec5ef0bb6))) (q (q (w 0x27b41ce43f79712 0xd0a1cec02b068e 0x2ad43914639824e 0x140427f815f07c2) (w 0x225c3e546598fea 0x15a42bc81fb0cb2 0x1fd42ed85a50bda 0x291c56c85ff13e6)) (q (w 0xbd431c4659898e 0x131c26e84d90cb2 0xe7424f84b7016e 0x2de01584c7068e) (w 0xb1c38680dd0785 0x17cc2f785690b7a 0x131c05b89d30ea2 0xee2015c02b068e)))) (q (q (q (w 0x20c22980b790ae 0x297432643479056 0xe7619888a70b32 0x51c1ce827f0e09) (w 0x291c56c84df15fa 0xb4c09c84c71496 0x12c44a439d8056 0xbec424849308b6)) (q (w 0x6ac0fc81fb0816 0x15f437f86ed14de 0x17ec48e882f05ea 0x16fc2ed85e30bfe) (w 0x51c2f78a4f0d0e 0x2bf454d849f0eea 0x1acc37884dd09be 0x23e409c8a4b0e02))) (q (q (w 0x130c32641fb8e0a 0x7ea17dcafd14b2 0x292c5238ad9132e 0xac1ce8139098e) (w 0x7ee04183b88057 0x276a1cec083077d 0x131c466869304ca 0x1bbc17686b30c7a)) (q (w 0x186a1e1c705025a 0x32c06285af171e 0x21240ac84fb0526 0x18f4261821d0cc6) (w 0x2bf456c82d30dc6 0x11430a440b898e 0x7140df80cb018a 0x21240ac824f09f6)))))) (q (q (q (q (q (w 0x2bf45238ad90986 0x2a6c18484df028e 0x87422dc4c7119a 0xc3c42d44938c7a) (w 0x1b1c449845b0db6 0x102c54d8493029e 0x137c0a38a470612 0xc4c5c3440b898e)) (q (w 0x1a5413288810e16 0x1c8c35b863d119a 0xbac1e184c70816 0x102e1328b868787) (w 0x176c526449390f2 0xac09683c28c2b 0x19e41cb8a188787 0xd1c59f84330772))) (q (q (w 0x1d241b980831622 0x24742d388c28c73 0x18e631c86988cb3 0x137c466849f084a) (w 0x1a462638a9b09ba 0x1a42378c45316c5 0xac1e18759025a 0x1a462d387ee8787)) (q (w 0x2ef40dd4701923a 0x1aac55f81ca8e8b 0x176c2ff82f5068a 0x137c24f85ef0b7a) (w 0xf0c26386e309ba 0xa4405046ab8056 0x291c56c812301f6 0xd1434e40fb898e)))) (q (q (q (w 0x17bc2de8abf0d8e 0x17bc2ed85ff05ea 0x2a6c26e88cd093e 0xf0c263802b0d56) (w 0x1c8c5a2873e868b 0x215e0d78b588d57 0xea4003816b0141 0x131c09182751612)) (q (w 0x28633385ee800f 0x193a091c39b0029 0x4b41a24667831e 0x15f429d8ad4868b) (w 0x24742fd8a190ea6 0x15d42d985db0bc2 0x127c2f985ef149e 0x4b454d84dd0e92))) (q (q (w 0xf0c1a28759098e 0xe5c3d7402b8056 0xd1c21986710772 0xdcc5888b3f0106) (w 0x137c37a849f084a 0x9fa1a2ca9b09ba 0x2bf452587db0ef2 0x1c1426384df028e)) (q (w 0x9fe01581390056 0x2b6426f842b05f5 0x9fc09c84c7148e 0x25643dc402b8056) (w 0x1cd45568879123a 0x16a413a82770ada 0x11cc3bb83e904e6 0x1b4c3dd876b0e8e))))) (q (q (q (q (w 0x185449e427f843a 0xdcc36f4347923a 0x25bc2dd85bd0aa6 0x146449e85690bd6) (w 0xbd420543c38b9e 0x96435184d310b6 0x155c3dc83c30817 0xbac38c827f0f6e)) (q (w 0xb4c17686d30c7a 0xf0e01586fb0f7e 0x31406581910c45 0x209c0ac84fb037e) (w 0x29742d083e50792 0x102c0c8c57f127a 0x204c20085570f72 0x18f438c827f0786))) (q (q (w 0x1eec3b582ed05d6 0xac3df86fb0da6 0x95c4e7427f85a6 0xb4c13f874f0df6) (w 0x1ee213fc02b0f7e 0x6ec38c43c38aae 0x15a42de85bf058e 0x9fc37d85f30bde)) (q (w 0xf0a163c02b0f6e 0x9dc13c802713d6 0x11cc3a382990ada 0xa343dd876b0eee) (w 0x23d2013c15f117e 0x15fc278818b14ba 0x22fc01382d90786 0x57c14684010ed6)))) (q (q (q (w 0x96435a86a284f3 0x1d3c13c840b848a 0x37433081ba84f3 0x204c13c87190b77) (w 0x1bec3db82c7096e 0x9e6015827f0f7e 0x155c3dc84d31239 0xac3df85ef0bb6)) (q (w 0xac2ab461584fe 0x1ee420581908cc3 0x185440984010cc2 0x1bec3dd876b051a) (w 0x13e413f802b0f7e 0xe6c49e87b88817 0x37c5028b9f0d36 0x15d42d985e101ae))) (q (q (w 0x293c4ee85690aee 0x185636985f30bde 0x1d3c13c840b07d5 0xb7401342798056) (w 0x1bec3df827904ae 0x95c58b40278056 0x23521f5c6fb0f7e 0x17b2205c579042a)) (q (w 0x1cd420585ed92e6 0x1c6416384b707d6 0x9e413f87b7004e 0x24f41e140278056) (w 0x1efc13c82570ad2 0xb1e015828d0df6 0x100433081910f71 0xa3416385f31026)))))))) (q (q (q (q (q (q (q (w 0x95c13f87bb0ed6 0xac37d87bf04f2 0x7ea163c02709f2 0x10bc3c28373072a) (w 0x45435184991092 0xcbc16f82d7026a 0x10043dd876b0652 0x1b3449e87b9084a)) (q (w 0x15a418082570d0e 0x45406e86c2822b 0x185424f88130bda 0x95c13f82c70e32) (w 0xac37d87bf04f2 0x120c0a44027804e 0xae2bf8a171186 0x4ec0418b3f12d9))) (q (q (w 0x10ec21a86930dea 0x202437686ef03da 0x1c1447c89d311f2 0x11f42b48a08822b) (w 0x16fc2e281570be2 0xbac41b81bb054e 0x2b220fdc6ef0dd6 0x7ec24f84dd024e)) (q (w 0xc08a86eb05d6 0x45637788f90dfa 0xcc419582530e79 0x9c2e7861083f7) (w 0x45413cc31d09ae 0x9fe2188942822b 0x1bc06280cb0add 0x51c326867f0cc6)))) (q (q (q (w 0x130c2638afd09be 0xf0e0658a38858f 0x2cd4163806f0e8e 0x1c8c5a283f6858f) (w 0x1bc08e82c687d7 0x198c33f865307d6 0x1f6c3e581470c9a 0x1be2508b350006)) (q (w 0x57c3a383c30531 0x2b2c4b380ae828f 0x171413482390f12 0xa9c41889f10b86) (w 0xbac39781bb05ce 0x1a74389840f0276 0x2be2aa88390d8e 0x40e23c86f10205))) (q (q (w 0x1b044408b370e15 0x2cfc35b810301aa 0xb1c1758ac8858f 0x6ec2e2881c858f) (w 0x4ec19d869505cf 0x173c00180af058e 0x4743ba86f2815f 0x194c057814705a6)) (q (w 0x2cd40018a470cc6 0x19ca057c425093e 0x3ec06a8737166e 0x2cfc09d82c70206) (w 0x2bc36b87870d4a 0x1bc54d842b0876 0x2bf408a84d7004e 0x137c26e84a1093e))))) (q (q (q (q (w 0x135c01385cf0c22 0x46c08c829880df 0x11cc2098746815f 0x4b403740fb82be) (w 0x40e038810080df 0x1c0a037c4c700dd 0x2c2208ac34d0752 0xd3431181151006)) (q (w 0xe3440d41158752 0x5b43ed41478b02 0x23341a2869282db 0xb1e38288f900de) (w 0x290c30d86a905e1 0x62c02485af08ba 0xd1649787ef0fee 0x1fd42fd822d0b19))) (q (q (w 0x57405a438d8b4e 0x121c1c583a50e42 0x2cd40038345071a 0x1e3ac83eb0fb6) (w 0x1a142298077016d 0xdcc59f8b1108ee 0x18d434180070f1e 0x2a4c32586630c9a)) (q (w 0x128424f8b350fb6 0x1e26f842509ba 0x24f424a8207023d 0x214c321824f011e) (w 0x169c2ef80e7024a 0x216c48e81490316 0x10ac326857f0c9e 0x23e26e84a109be)))) (q (q (q (w 0x2de2d3890b08b5 0x121c244804b1379 0x2a6c05b8712823f 0x3740818aca816f) (w 0x1a7405b813b05d6 0x159424680e3157e 0x169c22985fb0b32 0x192c32b808f023e)) (q (w 0x10ec2158639148e 0x128421280071536 0x2cd426e84df093e 0x1e03782c7098e) (w 0x1e00384c715f9 0x145428b84f50aa5 0x7141ad856902ae 0x96403589770b46))) (q (q (w 0x110c3d7406f8742 0x4b4003408f8892 0x16ac3e9848c800f 0x137205bc7ef0712) (w 0x1d920aec4bf0942 0xb744da891f048e 0x1a1439180c30082 0x2cd459f8b0d08fe)) (q (w 0xb1e3ed8b1106e6 0x2b9a003c279000d 0x2d1439c427988a6 0x32c1b143458e3a) (w 0x209c50d825086c7 0x20d444381631486 0x193408a80cb06fe 0x9d452384c30fc6)))))) (q (q (q (q (q (w 0x2b8a08acafd1526 0x59414c82930196 0x193442486531486 0x18020b1c4c30cc6) (w 0x58c2c58299861e 0x1e3c47583090faa 0x2bf452387cb0e7e 0x23ac01586a682c7)) (q (w 0x233434b869d0d4a 0xd8c05a8a3e8717 0x291c59a8a9b0f96 0x58e59a816286c7) (w 0x2f2408480550d15 0x202a02ac72f167e 0x13fa1c6c787167e 0xdfc2fd836b0b2a))) (q (q (w 0x47c2d785a70b56 0x291c261863f0ca2 0xe340158afd09be 0x20409d80ad00aa) (w 0xd8c0b1838b04d6 0x137c26e8425093e 0xc0968b351526 0x1c4a02ac881000e)) (q (w 0xd1409688eb1536 0x1aac38d870b0056 0x135c0e4888100aa 0x28942814055800e) (w 0x47e52389b3113a 0x19340fd88bd0a05 0x47e326811e82c7 0x1f6c59a8afd02ba)))) (q (q (q (w 0x1d6426f84271536 0x1d4a0fdc0551536 0x2cfc38883610056 0x1d443a487290eb2) (w 0x22943ea402b8d7e 0x214459f84090d0a 0x1f6c39f878f134e 0x7ca1a2cb350f96)) (q (w 0x28bc39d80ff010e 0x94c424878b0f8e 0xbd417c83450856 0x26d419582450442) (w 0x41a07fcb3505ba 0x211459f86e701ea 0x1cfc529878f0e46 0x1e2c08f41f38dc6))) (q (q (w 0x1bc4083411f966a 0x10ac08f808708f2 0xac0ae80ff03e6 0x22040fd8afd00aa) (w 0xc00384dd093e 0x88c281411f89be 0xbd438e832b065e 0x1b0432688510dba)) (q (w 0x20ec41c871b0e3e 0x47c06e80db01aa 0x57407f81f30856 0x7ec0158afd166a) (w 0x137c26e849f1102 0xae001800700aa 0x15623f876f020d 0x1f52015c12d0055))))) (q (q (q (q (w 0xf2431d80b7066a 0x109c250873f0fb6 0x137c26e8afd1536 0x1c0968b35036e) (w 0xefa05bc8810056 0x1e3c1b980ff8a92 0x454389411f94a6 0x135c0e4811f166a)) (q (w 0x109426e849f0c72 0x1c05b802b09be 0xdcc04380fe822b 0x47c21d811481ff) (w 0x137c21280ff016e 0x4b402980070056 0x208413c8488822b 0x21e2080c10101c6))) (q (q (w 0x68c42881d502e6 0x40406d80d50cea 0x1a74040813b04d6 0x3fc36387490396) (w 0x2f0c4284101884a 0x35441c867505ba 0x26e4389411f81b6 0x404001811f169e)) (q (w 0x45421280ff0e5e 0x2dc26f84dd093e 0x1e09680070056 0x792015c0e900ad) (w 0x117428d405785ee 0x8c03686290c32 0xe2404e83a70756 0x110c5944023966a)))) (q (q (q (w 0x2762e0837080db 0x1a05bc2f510a1 0x220439c4007898e 0xdcc51483ba8203) (w 0x4560bc80871622 0x452068c46301a1 0x20aa08ac893029e 0x10541cf8015013a)) (q (w 0x21c07f84330776 0x3c1ab409d86e6 0x24442698690823f 0x5e6269870082e7) (w 0x1ee43df80070f0a 0x114c59e41cb800e 0x12f41d387ef06b6 0x4fc27784e9084a))) (q (q (w 0x29a20fdc3890966 0xfb42ce892d0ad2 0x4fc46484ef084a 0x12cc0fd878f0afe) (w 0x1d640bc87488443 0x199408042218442 0x13bc25e83ed089e 0x12cc09f88c909d2)) (q (w 0x8843a981018db6 0x169454a42218396 0x2464561852701c6 0x15fc1c485b10e52) (w 0x1bbc3a987590e92 0x8860e582210c12 0x28c4160422382e6 0x285c2918a5d04f3))))))) (q (q (q (q (q (q (w 0x15fc53d856d0ad6 0x1e3c3c5878709e2 0x88e11082230dea 0x71217cc0db15c1) (w 0x81421e8331013e 0x192c413866b040e 0x24f459183e5080a 0x1e2c2bf825714ba)) (q (w 0x5cc37a875f0f1e 0x884003822309f2 0x244c052871c813f 0x2963e284b315f2) (w 0x1f14102c2dd0e8d 0x10a432d8884840f 0x81c1ad8a910186 0x57c0e2806900ce))) (q (q (w 0x95c3e88771117e 0x81e3ea87890f8a 0x2c6c1698a0d0be1 0x1ce454885bd0b8a) (w 0x1c7440780dd103a 0x1f5412b84b3040e 0x72c110809f0dfe 0x12cc190871c840f)) (q (w 0x1e2412b87d10ee2 0x27c11086ff0faa 0x111414542218396 0x1a9c04a8071027a) (w 0x1ac458789530dce 0x11841ad837906fa 0x37440e8a910b82 0x12cc2e785530442)))) (q (q (q (w 0x1e243ea86db0dfe 0x27e10381cb013e 0x1ebc44583730865 0x182409f88c91282) (w 0x278c38241cb8966 0x1c37d81cb0dde 0xb1407d41cb813e 0x2d14160871914b6)) (q (w 0x260c52e856d0ad6 0x15fc53d8a1715ca 0x1eec1d080030e9e 0x1c04f89390f7e) (w 0x1c3db89ef0396 0x3ea103c0270b9e 0x22d416e8a3707d2 0x169448e422182be))) (q (q (w 0x6442d084d1150e 0x109431541918afe 0x15a42ba85770b3a 0x1a8c17882d30be2) (w 0x64412282590492 0x13e43dd876b0afe 0x30c2de80770082 0x2c2c55f869b0e32)) (q (w 0x2c440038b3f161a 0x2b2111c3730866 0x4ec22183b9083e 0x91412c86a30106) (w 0x1d3c3a287190322 0x27bc00387bb0ed6 0xdcc11188130bce 0x27c2e7820709f2))))) (q (q (q (q (w 0x1c3df80270396 0x88e304858e840f 0x163c3a8428b8eb2 0x163c57c870c85e3) (w 0x244c06182f10696 0x3ec38642f18966 0xb044078a5b058a 0x27c44c18a5d0e52)) (q (w 0x15b42b58939142e 0x1d543a8857f14f6 0xc14582f10c12 0xc44fd428b8742) (w 0x203c1108722858b 0x1f2c15a873f1272 0x88614583a10006 0x29742b6856b04f1))) (q (q (w 0x15fc49e8a171306 0x5b60e5825702da 0x9e63e382570321 0xdbc4fd839714a9) (w 0x1b9c54884610062 0x9e438d80dd103a 0x8840b686d7167e 0x12cc0e58b350516)) (q (w 0x173c2a7809f040e 0xd1c57b85a082db 0x236c45d42218afe 0x48213cc7590c12) (w 0x177c160812507c6 0x247442d84870912 0x12f40938a470c9e 0x167421284e509de)))) (q (q (q (w 0x884127857f14ba 0x2842f582d30ad2 0x2afc22985bd06e6 0x9e42598b0b0186) (w 0x1644e286988243 0x6441dc824504b2 0x19e438680770062 0x18243aa8b3f161a)) (q (w 0x13e459a82790242 0x2afc23183730866 0xc8c43b41218966 0x12f41638295064a) (w 0xc416e899109ce 0x211459f86850082 0x30c55f84630fb6 0x1742092cb351616))) (q (q (w 0x15a428a85f10422 0x95c1b9828d127a 0x2bec0c085f08423 0xee41cb80150aea) (w 0x2c3436080770062 0x16f41b98433167e 0x12cc55f84630b82 0xc09282110443)) (q (w 0x16f41b984331616 0x4842598abf0b82 0x27c0e5820702da 0x1bfc30480a48243) (w 0x29600381210f72 0xc44fd83970f3d 0x2a443b0846106de 0x1c72092c6db134a)))))) (q (q (q (q (q (w 0x49406188e701ba 0x153c3e280a50ea6 0x1ee437f809f0b9e 0x1e7a052c0070242) (w 0x18242f585751192 0x2afc2de83730866 0x4843dc84b3014a 0x882092c09f000e)) (q (w 0x4943a982571326 0x1ee437f87d5014a 0x27e003809f0242 0x1efc3db81cd0f09) (w 0x15410140a5800e 0x2dc42d41218da6 0xa3c40484d30e6a 0x1d3c0e487190242))) (q (q (w 0x21c59f80070f7e 0x189c0b288f4816f 0x216c184838f044a 0x202450b898314ba) (w 0x486278857f09a6 0x29405b88130802 0x1d3c0e487190f7e 0x6dc00387bb0f6e)) (q (w 0x482052cb35013e 0x1d643aa81b7028e 0x2d0205bc2230ea2 0xf7c2e2835b13ca) (w 0x13c405b870d103a 0x2cd404f82230ea2 0x282052c0a50966 0x12cc0b782eb06de)))) (q (q (q (w 0x278c3df40a18c12 0x2a1205bc007014a 0x1cf432086210056 0x2f64052412185ee) (w 0x16942428520824b 0x5cc4dc81f282db 0x12cc001816f93c6 0x2dc052809f024a)) (q (w 0x2de2a4809c814b 0x1c3c281790f7d 0x496052809f016e 0x19620b9c60903f5) (w 0x1d64394817989a6 0x5e43c741cb82e6 0x29405b81cb0e5e 0x5e6092830d013e))) (q (q (w 0x5ce3ac81730f1d 0x2dc0b984d310b5 0x4940bc809f014a 0x1fec0b6885a814b) (w 0x2e240b7416d8afe 0x49405284b30006 0x8f449e40a5813e 0x402092c25305b6)) (q (w 0x1d4c1118609016e 0x29400387b9013e 0x1ce2080c9b9016f 0x67c16981dd067a) (w 0xf341508075152e 0x15742db85c506f6 0x2074432895d1522 0x1534080871d01ba))))) (q (q (q (q (w 0x1b6c04f85cf0742 0x2dc00387b90966 0x2e14150416f814a 0x207437085c5024e) (w 0x1e24080871d01ba 0x1ee4259809f02de 0x2de05b8007014a 0x5dc40e85c51681)) (q (w 0x27c05b81010e3a 0x1c05287b90966 0x173c146801c813f 0xb9a052c007013e) (w 0x1c052871905d6 0x9cc0778b02816f 0x1c6406e81bb0c2e 0x1c05b85e7014a))) (q (q (w 0x9e003874f004e 0x27c2e781c90039 0x7601380070e9e 0x9e0038043013d) (w 0x9a052cbd90039 0x1c0528735137e 0x150c4fe4007803a 0xa7200ec5c10b6e)) (q (w 0x20742de8b19101e 0x29600380270966 0x27c2e7855512a9 0x20742e084530b6e) (w 0x29400380270966 0x4061cc82c4816f 0x1b9c53b83950c59 0x17042de85b70202)))) (q (q (q (w 0x40659f881d08c2 0x5be2f889e90549 0x48e3b081230ca9 0x1084198812709cd) (w 0x1acc316853704ae 0xb4c09181510dc6 0x4041d783b302de 0x118405280b706de)) (q (w 0x16dc2de85c50b82 0x37440e880f1522 0x1c01384b3013e 0x15e41fa847c814b) (w 0x2c642f982150b7a 0x12cc30482eb148a 0x1afc091816e816f 0x17142e0846106de))) (q (q (w 0x2a4405b85b70b7a 0xe8a05bc4b3134a 0xdec1e6804f152e 0x2a443ef85b70b8a) (w 0x37440e886512ba 0x29401380070966 0x11045aa887a8203 0x69c03c8531077a)) (q (w 0x35c06f86790732 0x4042a180a1016e 0x2940138007013e 0xc14269887c80f3) (w 0x1d4083805d0a6e 0x17041bd83cd0342 0x2a443ef855d0b6e 0x12cc40e886512ba))))))))) (q (q (q (q (q (q (q (q (w 0x2940138007013e 0x1e601380dd00f2 0x269400e87df0ec1 0x9c052807901ba) (w 0xa9200ec007013e 0x145203cc5f10a1a 0xe6c32a40a186fa 0x2c3c03c87df06a6)) (q (w 0x1714231846106fa 0x207454885b70b7a 0x1e625984f501ba 0x9a050c17f0141) (w 0x1c00e809f00f2 0x762ec8790800f 0x1c02013c7010eb1 0x1e443eb87e5063e))) (q (q (w 0x1d4c013874880f3 0x205c3038027898e 0x1c043f2407980f2 0x17643e087d7098e) (w 0x760038079003a 0x1bfc47c87010e09 0x23743db409f8df6 0x2960c7889b13ae)) (q (w 0x221c0e2806912e9 0xcb412b80f101d2 0x1f143ea815f158a 0x2cd405287b90fa2) (w 0x2944ab871c814b 0xf44389409f813e 0x7404f87890dea 0x263c2d78292813f)))) (q (q (q (w 0x1f5c392815f05ba 0x1f043c887cd0e0e 0x1c0439f40a5800e 0x1cd439c872f098e) (w 0x27c052883d016f 0x275200ec551003a 0x131c380409f8602 0x3a630f8646814b)) (q (w 0x1d6a080c8c10e0d 0xf2c26a41239182 0x115427285bd0a0e 0x5be259892313ce) (w 0x1f340b9c1cd0fc9 0x74003816f0c0a 0x5e446087d682f3 0x1e420bcc01d000e))) (q (q (w 0x7400381791182 0x16ec25b89ec803b 0xf9c3ad417985d6 0x5e600387e502f2) (w 0x720e5c0070f82 0x740e581cd8372 0x72c4f780788397 0x179c23c4079800e)) (q (w 0x3742eb85b71062 0x72c2a8807903e7 0x15440f94079803a 0x1c0e687908397) (w 0x1e43c881cb00f2 0x2be403cc01d000e 0x5cc3eb401d803a 0x7430287910f9a))))) (q (q (q (q (w 0x137a00ec00700f2 0x131c21a84fd015e 0x1c392815f00f3 0x1c1c3f287cd02f2) (w 0x1c3c887c1000e 0x2d144408740815f 0x1f0430884c7000e 0x1e43e04173800e)) (q (w 0x1f34392815f0fca 0x1e443838173000e 0x7203cc0af000e 0x157a057c07915ea) (w 0x2bbc505417390e6 0xa9c15085c512d6 0x2aac5a0417981ba 0x179c40e847f0b8a))) (q (q (w 0x5e606e817905de 0x742e485d70aae 0x7ca0e5c079015e 0xb74595417982f2) (w 0x7341f38722839b 0x1e405781cb02f2 0x7cc0e6871283e7 0x1e405781cb02f2)) (q (w 0x1d6409681c6815f 0x1e42e48a9f0e92 0x1d3a0bcc0af003a 0x17240578179153e) (w 0x230400ec01d00f2 0x2be0b7801c80f3 0x1f9430489270eb5 0x1c03c8707015e)))) (q (q (q (w 0xb54149401d803a 0x2e2c31a816703ca 0xac407888a30332 0x2be13a88b10bea) (w 0x2af204fc4c7013d 0x1fc0d8416f82be 0x66606f897e82f3 0xb220d8c1891519)) (q (w 0xbe423b410f821e 0x16d431741cb88fe 0xf3c1ea844e83cb 0x7cc55f898c83e7) (w 0x7ce23084ad0bc2 0xb4c19841fb8f46 0x1ec412d85ef0407 0xc27481270bc2))) (q (q (w 0x21a42744207895a 0x1a840018207095a 0xc25684e50896 0x13a409e844e840f) (w 0xf3c25683d509ca 0x1d32103c2070423 0x1d2a10ac74b000e 0x203434f81271542)) (q (w 0x112c0f987a109d2 0xb4c2728211040e 0x7ce2f084ad0bde 0x81e1e783d5121d) (w 0x1c54108c0030e2d 0x1c00186768443 0x1ea429d88708447 0x16142bf899b0f56)))))) (q (q (q (q (q (w 0xc242d085a30b0e 0x13bc25e8425040e 0x1d9c256849109d2 0x1f2437c87b104b2) (w 0x1b3c33286a10c12 0x124c31e4207827e 0x212c27786e503f6 0xc2f782ed027e)) (q (w 0x17842568609040e 0x10c32c879a83f7 0x12f43d08003000e 0xc0fd800703e6) (w 0x12b442784d7040e 0x1b2a0f9c6090bc2 0xd0a0fdc6cf0006 0x2904175817b10f2))) (q (q (w 0x89629485fc840f 0xb4c31e821d0221 0x14dc0a88aa8847b 0x33c11e425389ea) (w 0x1c5c35084010252 0x7cc332831114c2 0x4fc3048941166a 0x1b3c00187ad093e)) (q (w 0x14ec5ae423d8006 0x18f40c883770f36 0x1e844d182ed0bd2 0x1c5433283110f2a) (w 0x2cd4365879d0dee 0x13e4259813f0c12 0x23a41034191847a 0x64609f86090322)))) (q (q (q (w 0x13b420d8a0313fd 0x11045c98259047b 0x298438b87b10d42 0x9e64a080030df2) (w 0x268c220815f0479 0x9e45a886f70f32 0x7cc4a082210cca 0x18240c887570966)) (q (w 0x64625981fb027e 0x240c5e4800d01c1 0x64404389050f92 0x38609f86090966) (w 0x2d440c8c00314c1 0xd5c13ccb3d047b 0xf7400c800f06a6 0x2cdc4a080e103a2))) (q (q (w 0x38609f81f30c12 0x182427481d109a9 0x1ea20f9c13f03e6 0x1ac4a8835f00de) (w 0x1ec435087830872 0x3841fe80030df2 0x12cc0fd87c90cca 0x1ae09f860903e6)) (q (w 0x7ec3e4820712bd 0x4fc30481f30966 0x10c423879a840f 0x1e8437b89a30d3e) (w 0x1e52145c0030f02 0x1994103828b00d6 0x12cc0fd86090f92 0x135c09f80e103e6))))) (q (q (q (q (w 0x63c18682b680d7 0x9642d040e184ea 0x221a103c57f03e7 0xa3e169828b819e) (w 0x180214ec30d100d 0x12ea15ac4cb0b0a 0xb0623f847b0936 0x1ccc162c0030e61)) (q (w 0xb26001874c858f 0x10e403742d5842a 0x1914340857280df 0xbb61fe87a485cf) (w 0x1d2c18289890f41 0x24dc37b81270676 0xaf4079867702ea 0xa8c1508a9705a6))) (q (q (w 0xaf62e5884b0502 0x71c3cc85450f01 0x1e6c09387a112c6 0xafc0c381af00b6) (w 0x175c15e859b01ea 0xbb43cb82810b96 0x2a7c3d2405b8f2a 0x71e2e581cd0e96)) (q (w 0x1c540e382ed0f2d 0x1c3cb405b80b6 0x16ac13641c78006 0x1c110416f82de) (w 0x11c41c342bd8e2e 0x23040fd42ed893e 0x8c4040827083f7 0x53c00981e903ae)))) (q (q (q (w 0x84a0ebc1ef02a2 0x3400b868b0b96 0x7a60fa81ef0026 0x54c15180030b35) (w 0x54e367814f0026 0x152c369809f0ce9 0x1b3c28c81d703f6 0x19e40f486e90552)) (q (w 0x5c00680130dca 0x27c5e28670813f 0x1b0433c81e90602 0x5c006801302a6) (w 0x1504437409f8dca 0x5540a880130556 0x54429f823482a7 0x75e2e481ef02aa))) (q (q (w 0x75c03c8539066d 0x54c37480030cee 0x1b3c04f86db0b92 0x7bc0aa81510dca) (w 0x27e009800d002e 0x1b3c0a8c2230dd1 0x55618087fe82a7 0x3400b801302a1)) (q (w 0x5c0068689013e 0x324226409f8026 0x75e54f86e882a3 0x2f120f4cb890d9d) (w 0x172c0eb41ef861a 0x4c006868b013e 0x54c3be41d7802e 0x3400b81e903ae))))))) (q (q (q (q (q (q (w 0x294346400d8026 0x3a6074825c8027 0x164a0a9c30714b5 0x75e299852d0476) (w 0xd5c1a982790cf9 0x341ec83cd07a6 0xf341e9823c83d3 0x1a2a0fac00d07b2)) (q (w 0x239c13a8a1916f2 0x179442541fb94ce 0xf4c1e681fa8427 0x143a0fdc00d07b2) (w 0x19f40fd8a550a8a 0xd640fa847b0186 0x6dc146835706a6 0x341ec83cd07a6))) (q (q (w 0x1df4111867c83f7 0xf4c53081fb0463 0x24b400683d9079a 0x341e683d307b2) (w 0x341ab887483f7 0xeec0428450846b 0x88c25d423b876e 0xd4c11d854b0efa)) (q (w 0xf644968a6106aa 0x19c400683cd07a6 0x19f20fdc23503f6 0xd5c1a981fb167a) (w 0xf640c841fb801a 0x64600683cd07a6 0x84a0fdc1fb03e9 0x8f2109c5cb0502)))) (q (q (q (w 0xf641ab835312d6 0x1b0400683cd07a6 0x15040eb41fb83f6 0xf4c1aa83590b92) (w 0x29840fd8013001a 0x341ec83cd07a6 0x4c59e8b9e8027 0xf4c1a983d90cfa)) (q (w 0x19dc0068357079a 0x7433e40138322 0x1a342e481d70a72 0xe841aa8359014a) (w 0x298400981910cee 0xf341e981e9173e 0x8c40fd800d07b2 0xf641e983cd14c2))) (q (q (w 0x36c23d4013801a 0x34c06c86888323 0x3cc07a868883af 0x1ec038868883d3) (w 0x1d403e868883f7 0x13c40ca8a7e8447 0x2bbc285847a832b 0x8d61ed84688463)) (q (w 0x2b8201cc03d0071 0xe211dcae906e6 0x97606d802f132a 0x642138c46314f1) (w 0x35c23c419186ea 0x138c596427988c6 0x1aba155cac708f6 0xbbe384807b1052))))) (q (q (q (q (w 0x138c23f835b0409 0x1c9c0af82ef0216 0x2304384825d115a 0x118c54b8356840b) (w 0x27c1028a650b8a 0x172c4258793063a 0x210a04fc8c10f9e 0x1c2412b809f092e)) (q (w 0x23041828505129e 0x27c42d87d8813f 0xc145ec87430fce 0x1f9a04fc8c109a6) (w 0x27c49987d910b6 0x4fc3ae89490602 0xc9a102c4651182 0xc0416e8255026a))) (q (q (w 0x63c4d081c285df 0x20642ea85c90fb2 0x1c438486af05de 0x354421867d0722) (w 0x424082894b00c6 0x135c23288c1040a 0x814071829c840b 0x230423288430f6a)) (q (w 0x230439687b485df 0x1f9c5b8870885e3 0xbe6460812b060a 0x27e208809f0f69) (w 0xbc43a185cb05f2 0x27a178c8c108ca 0x207a04fc4651182 0x2df41c0890509c6)))) (q (q (q (w 0x16e4577847912d6 0x1c9c28f809f0b6e 0x119446082f11086 0x1d0c1698b1a813f) (w 0x119442185cb1062 0xbc439387e704ae 0xbe6460809f0e12 0xed405e82311681)) (q (w 0x414027810b06a6 0x2f623c896b09c6 0x13c55584e308fd 0x118c1ab88e31682) (w 0xaaa05ec0bd0b8a 0x175c05e825d029a 0x210c04f81b905f2 0x1ba423282f10e4e))) (q (q (w 0xa74393409f9182 0x38c1da82310546 0xbbc102847b1692 0x1ed43a185b70b72) (w 0x20644258af30baa 0x135c460809f0eba 0x2f60978af0813f 0x6e638c809f0441)) (q (w 0x1c5c39184c70ccd 0x1bac303884b0e16 0x1c7439388c10e32 0x1c4c10887151266) (w 0x8144bc870c840b 0x1c9c46089330e32 0x81610887150e26 0x81441f88810e15)))))) (q (q (q (q (q (w 0x81638b84d30e26 0x141438e80a50e45 0x2944a7871c8423 0x1e212ec2050e46) (w 0x8141d0825d0422 0x6e438b87270442 0x6e6133818480f3 0x81639282bd0e4d)) (q (w 0x15b449e81fd146d 0x84612d8ada83fb 0x16bc22c81b10565 0x96e2bf8bd08443) (w 0x2a8a12eca351509 0x85c048429d80fe 0x7740dc81da842f 0xaae06d89aa8373))) (q (q (w 0x2a4a15ec4cd16dd 0x3cc33b42ef898e 0xd41ff42f181ea 0x1e9400187b4806b) (w 0x144410c88d485f3 0xf1c29d84f502f6 0xb0a183c4f502f6 0x17340d5814b047e)) (q (w 0x8fe1658a2c8297 0x2ec11f80bf1309 0x28b405c89848177 0x2ec2e382cf05a2) (w 0x2ee14084f50b9a 0x86415280d7060d 0x6ac0fc817b0a22 0x5c005828109ea)))) (q (q (q (w 0xa0446940bf8176 0xa9206bc5cd017e 0x8660bd85110432 0x35c10c898103f1) (w 0x5c05d80bf0a5e 0x5e14084f50b9a 0x5fc2fb803b12fd 0x6bc494877e8077)) (q (w 0x7d414084f50b9a 0xa0427a803b002e 0x144c47883528077 0x6bc1aa817f0177) (w 0x5c27a852f0a5a 0x2fe2e6803b001a 0x5fc06bc0130d09 0x52c49540bb8176))) (q (q (w 0x2ec0d7877f00ba 0x3400b828109ea 0x1c3a00bc0bf0076 0x14ac14083f91022) (w 0x5e2e68017001a 0x248401dc98104a5 0x173451688e305c6 0x2ee00b800d0502)) (q (w 0x235a05fc4b70be1 0x25ea0a5c8791242 0x26040a541f581ea 0x14dc006828110ae) (w 0x5c27a85cd035e 0x261411b814a8433 0xea0a5c00d0b9a 0x2784171892105d2))))) (q (q (q (q (w 0x8640a580b901ae 0x3414085cd0176 0x3cc4be4017802e 0x35a00bc0170b9a) (w 0xee14083f903ea 0x34c01d4017802e 0xc37c4017802e 0xc3d9403b8dee)) (q (w 0x36c1e940b98f46 0xa1c31940bb81aa 0x8662d4888e8297 0x5fc15082850025) (w 0x23641594237854e 0x12cc567423f8562 0xb0e006836884a7 0x20120d4c8330351))) (q (q (w 0x152408a42cb8c0a 0xb3e2ac82e6822b 0x8d204ec1150139 0xd3405a411586be) (w 0x4460948110816b 0x5ca094c34f0441 0x4e417d4173945e 0x1be0db806e8443)) (q (w 0x8d63998b1b0e99 0x1e62168c00f01ad 0xb9e3d482e38006 0x6fa164c2c90e95) (w 0x1c3cd41bf9466 0x20c36242fb8006 0x10ec09888828107 0x1c2400386f68263)))) (q (q (q (w 0xc4600187a4860f 0xc4218fc0c315fd 0x2c72188c7b5013e 0xb4c19543218afe) (w 0xc9656e86ae8647 0xc9e23084ab157d 0x21c1c88b8d05f1 0x4865418120865b)) (q (w 0x271c198c0f30219 0x9cc0dd43358e86 0x1e943f6877b05a6 0xcd43ae83378006) (w 0x7241968b488677 0xcb600187a50676 0x238c16682f303f1 0x118c1428625109a))) (q (q (w 0x2424428867c859b 0xcdc3a18281138e 0xcb4374875d059a 0x72219bc0030f4a) (w 0x1e94196833715da 0x2a6c3f3432d8006 0x132403b8793066f 0x19f458880888677)) (q (w 0x1e943b481990676 0x41c57687c30006 0x666082813b024e 0x127c03b8b9709b5) (w 0xa14155881d0cfa 0x4ec26481990b8a 0x1e940828107024e 0xcb457687c30006)))))))) (q (q (q (q (q (q (w 0xcee5c487428333 0x2e24086433d945a 0x1e9419686d1102a 0xbb423f43458006) (w 0xd142e282a31512 0x132407e833d05d2 0xc3d2832d0332 0x2072176c13f0f86)) (q (w 0x2e5c24484530ace 0x4ec3e184c905da 0xc3d28127027e 0xcda176c19901c6) (w 0x25c0554337825a 0x25e2558b0f088a 0x25c3e184c9066d 0x1b9c1388265006e))) (q (q (w 0x1da449b867d0112 0xcb40cc86e91362 0xba452b804f0f26 0x42c00187a51592) (w 0x171449b403785da 0xcc43a140898556 0xc54027867c812f 0x1e9417680370da2)) (q (w 0x1fb201bc32d0006 0x2b2404b80ab85a6 0x9c600187a5020a 0x236454808d1069) (w 0xba603d80710cf9 0x1ed401b82710eb9 0x22606e810b0112 0x4fc09e83250eb9)))) (q (q (q (w 0x9c63e187090112 0x374138832d0f69 0xb34174814284e3 0x9c426b86e9063a) (w 0xb3606e81070112 0x66606e81990f69 0x6660cc82cd0eb9 0x26c1f788cb0151)) (q (w 0x50c17982c10eba 0x8e401c8947006e 0x1ed45a08a5105a6 0x3cc07a83f913c2) (w 0x1d0c19a80970502 0x49c13884d701ba 0x226044819901fa 0x1d7413880530f69))) (q (q (w 0xdc3da40538112 0x53201bc0dd00a6 0x14e06e82ab005e 0x832044c4cd1515) (w 0xbe204bc45708b2 0x25c2354037806e 0xfcc048409788de 0x2a618688008137)) (q (w 0x223207ec2ff0179 0xe6453a41998276 0x160c0c58522841b 0x8e647982b08317) (w 0x137a138c5c90c1d 0x1e410242ab884e 0x168410080e880f3 0x101c5a940e98b3a))))) (q (q (q (q (w 0x221c3fa85fb05c2 0x11bc2d3845707c2 0x129426c80cf118a 0x81629287a68403) (w 0x9944ef809b0159 0x7ec053409b83ce 0x2441378445012a 0x12d4256823314c2)) (q (w 0x1aec48183431236 0xdc175860908ce 0x34c06c86890d9e 0x7fc3de4091827e) (w 0x27cc1848afd09be 0xcbc4d98a0f144a 0x298204ac3050266 0x20941dd83f1082a))) (q (q (w 0x29e1b980ff0a92 0x2982056c189037d 0x1e20c4c4ad096a 0x8642fe41bf85d6) (w 0xef210cc301031e 0x61c1c281dd0f1a 0x21c2a58523142e 0x13c42bf89f70df2)) (q (w 0xb0612b88b284df 0x1c17142cd8602 0xbb62db897c85c7 0x2d02179c3171239) (w 0x1b2402343158502 0x22c218bca1f048a 0x11c169834105ea 0x1f540c78a1f048a)))) (q (q (q (w 0x207c29f87cb0e0a 0x1f9a192c5d90672 0x1e3c39f83250c0e 0x181c28483fa864b) (w 0x1f9c196ca9f05d6 0xe7a192c32500f2 0x1f9a198c3b9128e 0x22d2192c32516f2)) (q (w 0xc2c0c9433586b6 0x8be50d822e8327 0x1c19bc0030f41 0x1f943f387b1067b) (w 0x1f9a1a1c3250683 0x1441dc4345867a 0x3cc06b405180be 0x9e401c8356868f))) (q (q (w 0xdc03c427988f2 0xbee17d87aa8697 0x1ea20e3c1c70f4d 0xc443e142e385c6) (w 0xd3e0018732869b 0x253c399801d0e85 0xd3c39889330a0a 0x7a44bd8012869f)) (q (w 0xd4e14080d901a6 0xd6618883fd069d 0x2562175c2eb006d 0x24cc00e43138626) (w 0x1f9c00187a106c3 0xd8e3d8894f0a0a 0xa0447083131241 0xc00e805a8627)))))) (q (q (q (w 0xdae3c1879306d3 0x16c00e81cd0e99 0x253c282835904e2 0x1ec0094377869e) (w 0x414085804f01e6 0x1ee47d87a88027 0xddc03d80cf02dd 0x253c282834f06d6)) (q (w 0x5be54f87b480f7 0x10d40b784c903d9 0xd8c03d836b0b92 0x24cc4a78505069e) (w 0x1be41b0803a80f7 0x14144a7807b0e12 0x24cc1b4870880f7 0x7401b416f8df2))) (w 0x179c13c41ed9266 0xc540dd884b04e2 0x9c6140835303ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,139102516093015),(6,163),(7,119860593524869),(8,116560313360519),(9,824246702672322673),(10,119860593524871),(11,127008962437301),(12,119860593524883),(13,876631),(14,9335079439123485098071),(15,4442283510990026350577335271522436),(17,31133049948873632766033936),(19,8486403099391494381632),(20,16617074155171688346047988177509171206),(21,14647106643980540108804),(24,1013429776953188487),(25,66800826099900788803485832),(26,4787215711312213236697871265726632),(27,2064565),(28,120960574595205),(29,14228455464),(33,1139537711398125655),(35,454896551404675113),(39,10738630791),(40,936859236566360199),(41,117110136184965),(42,66498779216027807061704836),(43,118780872779649556926545964),(45,136903426236500),(50,117108727005331),(53,139103321989303),(54,8560329695528098078856),(55,9150616447001911697425),(60,1474612),(61,1121523307318263861),(65,959377233696522385),(68,6510256193),(70,32038969437732522441342982),(71,8043721778971679006760),(72,1013416031178367062),(74,477434893123993665),(75,32039928803546089866297350),(77,477902587829124466117000102020),(78,9335097462318960287913),(79,16711950549),(80,8707894651364685815941),(82,508963389251969097),(83,567044850345252185822425317462),(84,6308683798),(85,12684107831),(86,247725470450524196),(87,144296673280162957671179105701973771796520),(88,819750800968704151),(90,1787980734951661572),(91,8486511190186302038070),(92,16644735096),(93,959380530956247174),(94,35738288988177),(95,9335178530960543686844),(104,14765695123),(107,9798992004),(112,463901001746030614),(116,2292184664060767528668248936874000),(125,250089278182088114108220383238),(126,35737819226129),(127,1031441426616492201),(128,9335065928322455109672),(129,720658413684662407),(134,1134990129024237622),(135,549473243426676786),(136,262471096500341100812165087249),(138,454914145604149284),(143,65894242622850079749456006),(144,144296839149656702550584573363150118862852),(145,9335065928324065722432),(146,4169428067157662908461),(148,2150145892881106406623418683408388),(152,62128917241873),(160,463901001410486280),(162,15089819494550180372486),(163,508963389520404559),(164,60479448473622),(165,860288146155643045),(166,116010624778388),(168,14647097636781151133702),(169,7382458423),(170,60477502054422),(174,53332421566496),(176,454917444138770437),(177,2292174755704676234238833056997408),(180,88255311515560969450618884),(181,2150098843603716500108249126813702),(182,508963388580675607),(183,9187519005577887154216),(185,4169419075902199283748),(188,117111478468741),(192,851279296895164548),(193,1026915284316102788),(194,1026919682631049348),(196,1139534415615606870),(197,508963389318750249),(200,117112082866309),(201,56628540227631),(202,463926291318824992),(203,10846928735012546469894),(204,110513871831185),(205,88859811120687052333850660),(212,1139547610023469237),(216,2150098843603716459575852614696964),(217,508967237542346769),(218,1035927981732978822),(220,574473094121388434720839237764),(221,117110606307506),(223,139101174472756),(224,391858250309730311),(227,139103254290528),(228,1008923427472842921),(229,70126147137343280272277672),(230,6510092341),(231,532528),(232,1153045214430617760),(235,99515802632278),(241,8032114009534794968867087099314217),(242,9298271529816292950212),(244,100615448461398),(246,75264155693710545115218007),(247,56628540252201),(248,12886466742),(249,508967236401438737),(250,127005875388551),(251,121502545199169),(252,102266259734690),(253,80274080735318),(254,62129320009773),(256,32040113311523071429369909),(257,103908211294240),(258,123151611248725),(259,508963388110741521),(262,8560329696077853892743),(263,9445800424966601416864),(264,7583834129),(265,76473745587109028571832501),(266,1139516266961862720),(267,112162870763652),(268,495452588222111785),(272,34156065550757746746867777),(273,92918531563606),(274,60480052248614),(275,30239925592079),(277,35737819283488),(279,4058562949632722518030),(280,8597142120531425009812),(282,864791189785116720),(283,8449455562004655816817),(284,391851654649405462),(285,574473397090807682966138028164),(286,119860996194508),(287,88859811125191751070040070),(293,15089945617330784911409),(296,62129655119919),(297,1139534415615606868),(301,62129319755838),(302,463924641380319239),(308,869296994543485073),(310,454910297112125460),(311,75263048371091686885605431),(312,41376907160085470064117751277585047638),(318,47832447107091),(319,62128917159968),(325,46733271162933),(327,103909553528885),(332,7382745135),(334,950370033166598281),(341,436900846203641888),(346,62128917176382),(348,104465886920854),(349,7859195785393120526484),(350,7584096329),(352,508960088569397289),(353,1139536613296480425),(354,116560447070262),(355,14228570166),(356,14228652096),(357,9335174023513430990996),(358,508960088569339945),(359,4021840609816753848364),(360,981897982155833478),(362,139101106806848),(369,139103522725988),(371,15302557796),(372,138548264181897),(373,12953559221),(374,7785390790851347792020),(375,53332153065504),(376,954863736451006548),(377,62129319952454),(380,2064596),(381,139103656943718),(387,756671263690883112),(388,770107),(392,16913473761),(393,8523265057399357325445),(394,117110270763172),(395,633883636688333136483735478313),(396,76472859994752709356159124),(399,81917978779698),(400,508963387641176081),(401,103908211408928),(402,136902150586440),(403,1031448024424554697),(406,139104932602037),(408,5111736740246292517920210892685446),(409,8412674664949647474820),(410,887265758219247657),(411,14227996759),(412,140754200338633),(413,16912924759),(414,139096342003799),(416,2031728),(417,12952928328),(418,8121090135),(419,100615448477828),(421,2064436),(422,16913473632),(423,136904701296694),(424,262474118076966323544475885574),(425,8523220020301424107606),(426,896305396087570564),(427,950348591616016516),(428,136904701648950),(432,76473745609630875200585815),(433,16711999600),(434,454917444139106381),(435,8117526714682196795433),(438,824241202765029470),(440,9335097462319832735945),(447,55528894382085),(449,125359158239381),(457,12027736550504854511622),(462,1044949476249731217),(463,126457663250566),(482,130298906443812),(484,15053020595190753755202),(488,463906499438485545),(491,6936790978778857381961),(502,1153060607123661005),(508,125906363785349),(509,9445872512250003554485),(510,139104932864183),(518,62128246087753),(519,1139516820879220884),(520,136905708085417),(523,62127776063527),(526,508963389050462263),(529,609136323133350497794323972231),(537,139102919499972),(559,51681207705638),(569,454896551270432809),(576,8523265057398753345686),(581,508960090381426753),(593,941305654743367712),(604,11878801470),(609,6510305312),(615,6107619350),(633,200118431785009),(635,15436906723),(637,29140078370836),(638,508960090381541449),(641,1819512527936528430),(642,16711999657),(654,62128715710511),(666,125906229469331),(685,74659729681894429093699748),(686,9334867748498441519252),(688,51131653275669),(689,51131653275696),(691,995348850271715360),(696,6308716599),(700,130307430383788),(701,138554371571884),(712,16040902862),(717,99515802632276),(719,508967235126427693),(745,1153058410315161801),(764,51682885550135),(769,62128917061673),(774,4169428084752130777143),(780,1769950938648330244),(781,1787965337157812228),(782,9445602263833211363488),(784,1823994134176776196),(787,262460819745340580137078677510),(789,539804728798110070748749037703),(792,3350821),(795,3252519),(797,3350823),(798,1139516821281816738),(800,1783483730447679532),(801,1819512527466643500),(805,14499618272979467206722),(806,14942340130748496445506),(807,62129319952422),(810,1139514621721690274),(812,824220861128753239),(814,633901773896041289189075361833),(815,454910297112125493),(819,508963389050380329),(820,869299194304921649),(822,3318097),(823,8523251546599468048471),(829,33853944758301934177763377),(836,80273342496854),(837,819735405523927094),(839,794716),(860,1044962118283944007),(862,9445872500153832145056),(874,794709),(876,1121523864859746468),(880,959377233696596128),(889,486444288650321940),(896,508963389050642505),(904,864791743903596608),(917,1491011),(926,14905446628856175190060),(930,117111143235765),(931,454900949786730537),(944,76472860084835697019748486),(946,2150098844208105591415721020260358),(950,9335169515514951745656),(951,887309742778802308),(953,1116993323036344440),(958,1116972980930379896),(983,981897982156013608),(1006,14905446628856040955950),(1009,123314603042287727302688800),(1013,35738154885152),(1014,4362567735),(1016,463924093772251215),(1017,279808000481105357465559973932),(1018,6308913214),(1019,463922444504735766),(1020,1071984270166614182),(1021,67077793439806),(1022,136905708314793),(1027,34088551882774),(1028,5838921781),(1030,1139534415682830529),(1038,120960574963893),(1039,140754200109225),(1041,17614319690372888063741565640496234533),(1042,8707894651363880632489),(1043,32946918338680239438708780),(1044,328798509677707281),(1045,1139527817807634633),(1046,1013427027099844741),(1047,67076518060087),(1048,135802303979668),(1052,900801844728102964),(1054,16712007863),(1055,136902688039081),(1056,1116974629257904180),(1058,81921133150260),(1060,262470492037476332793191841836),(1061,17181909175),(1062,117110606307475),(1063,9445872513898734166197),(1066,8523220012051395698710),(1068,62129319927895),(1069,62129319952446),(1070,508963389251969086),(1071,1031427681043259561),(1073,62129319952449),(1077,88517129191488),(1078,56631627382820),(1084,869299743725289634),(1087,4169256928723025002513),(1089,53332153073696),(1091,32989040254996),(1092,1157561999203737653),(1096,35737819324454),(1100,653656521952603979257793789956),(1101,3800466176181140906025),(1102,4362469408),(1103,6510092336),(1104,144296838723723621971026709771024144056324),(1105,454899300049502253),(1108,32989040255012),(1109,139104932913377),(1110,100617461989524),(1111,8560329635047307460663),(1112,34088551882790),(1115,55531042119757),(1116,508963388110798895),(1119,454892702644117542),(1120,139104932864213),(1123,486444289657053225),(1124,1153045214430617793),(1127,454914145604223049),(1128,454910296508121096),(1130,103366375415972),(1133,9445872500154369171649),(1134,4169419059958408093734),(1135,508960089911664705),(1137,99517749108884),(1138,761198506106298407),(1139,454899300049428500),(1142,53332488675360),(1143,30240126844950),(1147,1031445275242299525),(1150,35738154827808),(1151,792729753027379335),(1153,9335065917328211648672),(1155,83018967040070),(1162,864796143695265936),(1163,17614340000011127101951973209923690502),(1165,1153060604975915181),(1166,67077793439838),(1169,77380587534781988608811208),(1170,508960090515800081),(1171,7583834153),(1176,65894242622850078675615876),(1177,16711999689),(1178,824215363167903817),(1181,62129319985222),(1182,62129655570480),(1183,14905446628855638204448),(1184,9445872500153832251552),(1186,74357461319966529617059902),(1187,138553499295951),(1189,10738647173),(1190,136905708331237),(1191,16711999717),(1197,77380587633862830483800224),(1200,126458065182804),(1201,62129320009766),(1202,463918595878494230),(1204,77380587377131808972079252),(1205,117112082825397),(1208,53331481927712),(1217,60480052568102),(1219,12215050373),(1221,35737282355232),(1228,328789163828887559),(1229,279807395833728110513388732462),(1230,3911146640623465406505),(1231,136904298733751),(1232,138548129177641),(1234,1139534415078768788),(1236,74357461319984126634999870),(1238,138550679625751),(1239,7584096273),(1240,99517816037510),(1241,4362567712),(1242,35737685065760),(1243,959359089606967336),(1244,532533),(1245,2048766033420227578026672261546020),(1249,508942496181780497),(1252,9445872513899271258316),(1253,941314451909910569),(1254,633901773896644841369205645522),(1256,32040260853933970167242788),(1260,121502545199136),(1265,62129319895105),(1269,2150190453584585897409895756611588),(1272,508963389520142377),(1274,123314603042287727034376258),(1276,508942496047636512),(1280,508967237945114662),(1282,77380587498728999716487330),(1283,1783520567308533806),(1288,7382769719),(1289,7674777890300112208007),(1290,990909030104211589),(1296,35737685082148),(1297,117108726890629),(1299,2287643990610569142309),(1301,25390246441303524251942918),(1304,7382507579),(1310,59380540940356),(1311,119687567288492760521785376),(1315,876638),(1316,6308741179),(1319,1153060608063275196),(1320,108312969494662),(1326,7382720599),(1327,14905446628855839596585),(1329,9445872501804106473676),(1330,8412674679794329354372),(1331,454892702778335252),(1333,122407650382626226256314434),(1334,14942340134597927993410),(1341,508966138433806377),(1342,7382745153),(1345,463906499438460975),(1348,7859218307238809895077),(1351,139104933036257),(1352,1139534415078654100),(1355,1107986125593673863),(1356,130298906689604),(1357,508960090515644448),(1358,99516540919941),(1359,139104933036225),(1360,508942496047562769),(1362,136905708314825),(1363,62129319977025),(1367,8412674663849934520452),(1368,8412530547011919970436),(1371,727939572700690847966047551493),(1372,136905171460325),(1374,454917444139032612),(1375,1031445275242807497),(1380,117110606307488),(1382,62128917299217),(1384,53330676473909),(1385,103908211351584),(1387,1031427680908943508),(1391,46733606707253),(1392,70126147096801536703266948),(1396,1031441426750709908),(1397,135803981824148),(1398,123708011364500),(1401,136904768757953),(1407,35737685082132),(1409,3691397142),(1410,8560329692229227577479),(1411,495452590638293065),(1412,423386197420032007),(1413,1031445275242733716),(1414,1031445275242733749),(1415,1031444175731146949),(1416,125908377215123),(1418,508942496182009897),(1419,4362526768),(1423,508960088569323561),(1424,2150175606465544500002193808932908),(1425,508967236401635369),(1429,6510092348),(1433,712771),(1434,67),(1435,110513200824455),(1436,105010944598110),(1439,120960574890117),(1444,123708011348104),(1447,1031424932129874068),(1452,1040435979809603750),(1459,135803981824147),(1460,53332622778385),(1462,53332152926230),(1465,5839003670),(1466,53332488675408),(1468,139104932602039),(1469,17181909203),(1471,62128917127200),(1472,532540),(1473,1548353),(1476,712759),(1477,252559716987521837668862312452),(1478,959376683940782227),(1485,508967237542551600),(1496,62129789599789),(1499,328789163828871185),(1501,3726571094802407170065),(1508,10738622600),(1510,508960090381090833),(1511,53332488618001),(1514,10133889074),(1516,5839003703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b413883130665 0xd4c55841ed801a 0x23f2138c2810626 0xd4c15082d30266) (w 0xa04138874d04ae 0x4cc001805a8267 0x1e4006816f03da 0xd3c282894f00f6)) (q (w 0x1e5a03dc36306b2 0x1e9c3e1800306c2 0xd64099c94f0a0a 0x94310407b80f6) (w 0xa54451873d01e2 0x22c4159827d0526 0x9613a82a90e56 0xa52078caf30f4d))) (q (q (w 0x13ba0b7c0cf1112 0xd320f6c4b31246 0x1d32099c1331156 0x1d74164850506c2) (w 0x9e60af89d084e3 0x9c455c857d1421 0x1ed2138c13300f6 0x1ec2e48a9f1712)) (q (w 0x87c194427184e2 0xc00e879884fb 0xcce5c487948627 0xd3e12b889f0265) (w 0x141437e82710f96 0x9c21a9c5c9129a 0x57c03d82751442 0x1c241a9803700f2)))) (q (q (q (w 0x2243d040378a0a 0x9c21acc2710266 0x1bda1a7c359069e 0xd64282834f11be) (w 0x1ea1a7c2710266 0x141437a82570456 0x4cc138813906b2 0xb343d8422b869e)) (q (w 0xdc115801d0df2 0x1ec28282710266 0xde499835309f2 0x111c2208031023d) (w 0x47e007893080f7 0x285406f80390299 0x6400a82d08267 0x8ae2f0823c8033))) (q (q (w 0x6200ac015023d 0x168a08fc4af096e 0x1e0a138c8c707c2 0xbe2168c7810006) (w 0xd3e164881f0c0e 0x20fc163800304dd 0x11ec2db85d686a7 0x298a1acc3730a8a)) (q (w 0x2e2437c4361879e 0x1e21b1c99f0dda 0x12bc1b043699592 0xdcc05286f486d7) (w 0xdc37f843306c2 0x2dec41543618e0a 0xd843d780a50dea 0x1c1401b86ff023e))))) (q (q (q (q (w 0x1be430383630df6 0x27221b0c7090076 0x17542d985b7157e 0x1bfc05286f50e12) (w 0x1a4a1bbc705006e 0x42c09d8379924a 0x1bd42638475076a 0xddc24f85d9014a)) (q (w 0x1c1401d83610796 0x1bec01b86ff0df2 0xdee384860706c6 0xe5c1dc808f06f1) (w 0x131c1ea89b700ee 0x23c5758a9e811f 0x1bd41bb849f06f6 0xd8c37d8705014a))) (q (q (w 0xec01b86ff0c0e 0xd841e587090df2 0xd864b48078811f 0xc1a04ac4cd0129) (w 0xdcc0e543078006 0xd8e40e80788397 0x1e21bbc4cd16d1 0x1c3ce4285850a)) (q (w 0x2a443da43798fc2 0xa7e14f807886f7 0x1e2151c2a300f1 0x37403c42a18542) (w 0xa96152807881bb 0x1e2153c2a700f1 0x36403c40d381a6 0x37e06f807881b3)))) (q (q (q (w 0x1e20bac17500f1 0xa6c03c42818502 0xa0e14180788537 0x1e20bbc17700f1) (w 0x5fc03c417b82f6 0x616146818482ff 0x1e21c0c8d500f1 0x25ac03c4387915a)) (q (w 0xe3648d80788717 0x1e21c7c8e300f1 0xfec03c43918caa 0xe6e4d88078872b) (w 0x1e21d1c40f00f1 0x2b5c03c43a5961a 0xea64278078874f 0x2b821d5c59b00f1))) (q (q (w 0x2d3c03c43af851a 0xede29a80788767 0x1e21dec6d900f1 0x2a7403c41c98392) (w 0xf1e5c680788787 0x421e6caaf00f1 0x1b8403c4011851a 0xf4e1fc8078879f)) (q (w 0x1e21eac85f00f1 0xc6403c43d99206 0xf6e41880788633 0x1e2161c2c300f1) (w 0x6a403c43dd8ab6 0x6ee0dd80788353 0x1e21efca0500f1 0xa3402143e18aba)))))) (q (q (q (q (q (w 0xf8e3a280788087 0x602050c0a100f1 0x213403c4181851a 0x84e109807887cf) (w 0xd20dcc28d0371 0x8dc03c4035851a 0x5e00b8078846f 0x1e2041c08300f1)) (q (w 0x14c03c414d829a 0xc5618a807880a7 0x1e2048c09100f1 0xbb403c41d783ae) (w 0x8ee146823a85db 0x1e2175c2eb00f1 0xf5c03c432d865a 0x1e6099807887af))) (q (q (w 0x1e6a099c28d0395 0x13a0e5c7a3006e 0x8ac2f740118022 0x33c1b0422b83a2) (w 0x1fd4235828d8186 0x12f424f87950d9e 0x624186844109da 0xd86304806b058e)) (q (w 0x11ac2d780eb1605 0x10041b08783012e 0x1eb4163849f0312 0x1b3c146806b0f2a) (w 0x208a04bc6090f2a 0x16943fa817306ca 0x18042c385850bfe 0xa340678028851b)))) (q (q (q (w 0xac43fa80e501d6 0x8f42b88491061a 0x1ec44068941097a 0x9d41d087670f5a) (w 0xb1c3ca809703a2 0x1eaa014c60900d6 0x106c21086670a6e 0x110430e84eb097a)) (q (w 0x15d42bb823d07be 0x1be403582c70d9e 0x6fc52785f307b2 0x18241d485e10b66) (w 0x17cc4a08578847b 0x83a146c609037e 0x8f414681e70636 0xea42f985e30f62))) (q (q (w 0x1ac3048029037e 0x1af41154029812e 0x8aa107c609037e 0x197a115c0970c12) (w 0xb8c1af84ff0b56 0xa410787830f2a 0x25c30485f30ad2 0x18242f9822b0aea)) (q (w 0x25c107828f012e 0x4fc03582c70f2a 0x1ac3da402985f2 0x74400c40978f4e) (w 0x9f20e8c6090d7a 0x1eaa107c0250e7a 0x44a115c1cb0006 0x131c3274113893a))))) (q (q (q (q (w 0x6c44cc8620847b 0x36c0c085148363 0x60623b847f0b82 0x1d6213ec0db11ed) (w 0xcb43d1428d8686 0xc6e09e83c2851f 0xaca196c5b90545 0x1d320c6c18d01d6)) (q (w 0x18143da436185ba 0x7241118b4886cb 0xcfa1d4c0dd076e 0x1e0a132c2650276) (w 0x55c3d88259176e 0x99219fc0dd054e 0x4ec0fd80930136 0x7e4574833f0d42))) (q (q (w 0x5ec2e282830d12 0xa9c15083e702fe 0xea437c80dd0d9e 0x6fc3da409b8e9a) (w 0x1eaa04dc74d0136 0x1be411d853b01c2 0x41c053873301c6 0x1704230829d152e)) (q (w 0x2ba434485b70b8a 0x1e0a053c6cf1622 0x13c09d86a106ee 0x8ee3a6804f10d6) (w 0x11e43d384b30f69 0x29c11d868908c6 0x10b453542658136 0x1a8219fc4e109ba)))) (q (q (q (w 0x49c09d84e1086e 0xddc5ea810486ef 0x1e0c2318479093e 0xddc08243a984ea) (w 0x9941d4873303d2 0x1a242318479093e 0x1d3405387830476 0xddc3c140a78136)) (q (w 0x1a8421b8bce8477 0x2c11d810b03f6 0x8ee3c1827d093e 0x4ec3508bcd0f61) (w 0x8ec03f810b024e 0x1e9a11dc27d093e 0xdf43a6823b06f6 0xcb42ea40a7814e))) (q (q (w 0xff40a087328477 0x9543da80370f56 0x382031c6f900c6 0x2bb4399823b01c6) (w 0x18c3a680970c16 0x1f40fd86f90d42 0x1eac3d3802d005e 0x252a005c00b006e)) (q (w 0x1d344358097130e 0x221c399402d89ae 0x75c16e87b507fa 0x2601680090186) (w 0x261c016c3fd0f69 0x1cca004c009020e 0x2c0044063805a 0x2b7c3ca400989ae))))))) (q (q (q (q (q (q (w 0x1ecc0168733013e 0x18141ca8a8e8017 0x18c3f682d30f6a 0x1ed2005c7b30016) (w 0xc5c37c402d8352 0x624200811080c7 0x18f410e895b093e 0x74c350834905a6)) (q (w 0x1a240678bc90102 0x2a7c3ca80110b66 0xb403187b5013e 0x1eac3b386cf0f5a) (w 0x21ac3d48009006e 0x3c404b87330c16 0x1ecc26b800b0e9a 0x1ed40f781a88013))) (q (q (w 0xdc3d580970e66 0x2e37c87b309ae 0x15fc008c3010449 0x212c399818f0f62) (w 0x1d3437c80370f56 0x2e3d9800b06ca 0x2c2a383650bb1 0x1e9a004c7b30012)) (q (w 0x2e3d880090916 0x1e0c1a982c30f51 0x1ecc01b87ab0016 0x1e9c25287b108ca) (w 0x12943d3400b8012 0x5bc40f402d8012 0x122c13a87b30f06 0x1e9c3d8802d0016)))) (q (q (q (w 0x2e3da874d0012 0xb600481cd0f4d 0x106423083cb0c55 0x5dc1218a650b22) (w 0x261c47f819f0126 0x41c0f3826301ee 0x50c06e83c70446 0xf84111810b03e2)) (q (w 0xe8401680dd078e 0x1d3400480370d9e 0x1ed400587950552 0x9bc3d4402d8f66) (w 0xb43c1854b013a 0x1ed400587950f62 0x2e3d980370f56 0x1ec2016c1571579))) (q (q (w 0x1ecc01b87ab10b6 0x243d384cd061a 0x133453e874c80c7 0x1ecc01b87ab0afe) (w 0x1ec45bc80090f4e 0x1ed43d980630e66 0x8a411688b080c7 0xedc111810a8127)) (q (w 0x4ac04d40e181ba 0xc543f5873281e3 0x1fb439941118136 0x37408281e90283) (w 0x5fc088416f8136 0x40a078c0f102de 0x2f415886a101c6 0xa04344873305fe))))) (q (q (q (q (w 0xa841f3817f04e6 0x1be407882d3054e 0x2f604d80dd01c2 0x1cca070c5e90af5) (w 0x3741d983a715a6 0x3c605e81270136 0x40e05e81270221 0x1e9c09e88290d41)) (q (w 0x1be405e809b1656 0x3c6081815701e2 0x1a22088ca970281 0x2ba42db811102fe) (w 0xa6c07887831622 0x26c06e82d30206 0x2c3c200833e8207 0x1ed44d284af0f4e))) (q (q (w 0x127c3b387ad0a06 0x1e0c04d838b08f2 0x87407880dd15d2 0xa0c57481f90f06) (w 0xa9c150817b0b8a 0x37405e81270206 0x1c4083409b8d9e 0x3f415886a101c6)) (q (w 0xa14399868905fe 0x1be40bf82730502 0x1c61d382a70542 0xcba05ec2570f61) (w 0x9cc17f82af11ca 0xf5403a829f0e66 0x1c409581d702ee 0x1be405e889c80e3)))) (q (q (q (w 0x1c6169812b00e2 0x2e02078c2850541 0x1334102407180e2 0x18c01487a70f2a) (w 0x1c604d80710e9a 0x5f428a821b007d 0x3f618386f8807f 0x1f9c3ec85ad1275)) (q (w 0x15ec28a81570526 0x4941674103800e 0x16b449e830307ca 0x95c58a8b231462) (w 0x1ec43a6857f0a42 0x40e27c81030f56 0xd8400382dd0eb9 0x1f02081c0fd0206))) (q (q (w 0x1d6c3f48761039a 0xfc1e583850206 0xe5c05d83550b82 0xee41df85450a76) (w 0x2c4414e80ff06e6 0x241c0bc4103801a 0x114c081831d014e 0xe5c05d8355070a)) (q (w 0x2c44006829d0772 0x38415240a786e6 0xfc053817f0142 0xe5c05d83551616) (w 0xee42e085c50796 0xdcc588800d053a 0x17406e8106807f 0xefc29d803f073e)))))) (q (q (q (q (q (w 0x3414e83730772 0x11c408340a19622 0xefc29d839f00ba 0x3414e83730772) (w 0x23ba053cb11007e 0x1c243ec818f135a 0x16dc15f87430f6a 0x29c01a85750b8a)) (q (w 0xe7c028805d0142 0xee429d803f002a 0x17041b980ff077e 0x2c44006829d08c2) (w 0xfe1f784ba806b 0x1f0a007c415001d 0x1ed43f386af0262 0xd403d803e80a3))) (q (q (w 0x2865888461001a 0xa543b285ad0315 0x92445c40a789f6 0x3862508b208177) (w 0x29c05d82d916ea 0x1f643e184fb0fe2 0x1f843da87e70e12 0xd5c061853b0082)) (q (w 0x28459f8b0b0266 0x1ec2128453166a 0x2c44230800d006a 0xfc420a80148083) (w 0xdcc2a488250776 0x3414e84610b82 0x3a050c0351622 0x17041dd83af06e2)))) (q (q (q (w 0xfc40c080be801f 0x11842de8015023e 0x1ec410386a0814f 0x1f5c10386ac8177) (w 0x1be205fc7070fca 0x2ee00382fb0176 0x14ec0538443017e 0xdcc020800f0a8a)) (q (w 0x3401a8425053a 0x3e0508b1108c2 0xfa020c425017d 0x14ec020809b000e) (w 0x5422184150776 0xe9406e83ef06b2 0xd403d80a1001e 0xdcc0068461053a))) (q (q (w 0x2ec4a3400f9622 0xd621283ef08a2 0x1abc020c43b179d 0xe5c08f87c30fce) (w 0xd624f80350772 0x12c40188a130031 0x1dc55f8373064e 0x3c0c88b1101ae)) (q (w 0x1ee2218a128063 0xca04dc12711d9 0x2dd2019c3b900b2 0x1f0c04d8033084a) (w 0xd403d811f0f6a 0x2c12019c077093e 0x28c0ee40358a76 0x17402f84510212))))) (q (q (q (q (w 0x3fc1dd894707de 0xcc02cc549013a 0xc403b803515d2 0x2afc0c88b1101ae) (w 0x162019c373001e 0x2c4406b803100ee 0xdcc0078abf0322 0x184c2e987e880b3)) (q (w 0x11440f28aa50332 0xec420a805d023e 0x64458880d70062 0x2afc1f7803306e6) (w 0x47c3f4405d801e 0x17c22180be80bf 0x109402e83bb0a8a 0x35c0198077006a))) (q (q (w 0x3c55f81911622 0x17a01ac05906e6 0xefc1dc8545072e 0x35c03b8033006a) (w 0x2afc0c883731622 0x118400a400f801e 0x1cc03d401588c6 0x131c2bf81488067)) (q (w 0x1662668308806b 0x1bfc26688630e09 0x1c1c04786ef006e 0x40202ec6fb01fa) (w 0x176384805d01fa 0x147202fc04d0c4d 0x17401d40738606 0x22c402488068077)))) (q (q (q (w 0x169454c85f08093 0xe4c468405d8bb6 0x195c0b480010042 0x115c1e4864b0c62) (w 0x2342010c5ab157a 0xa203dc3ad0806 0x62047c4650006 0x12cc00788c906d6)) (q (w 0x26e304813f1282 0x23e001808f0011 0x26e04d809d8666 0xea050c60911b5) (w 0x28404e40a383de 0x17bc2f081d08143 0x23c129813f0c12 0x35400f40a78142))) (q (q (w 0x6400a8269134a 0x9f41f6844f042e 0x18f404e81ed09de 0x23c12980a705ca) (w 0x1824050800d027e 0x6fc15040158136 0x190a047c285003f 0x26e154872b0362)) (q (w 0x8204ec15b0229 0x9b42fe87fb0b0a 0x127c254856100ba 0x1eb43d8835f07ae) (w 0xb9c1808b890f2a 0x6dc00a872b0592 0x17141b140218552 0x8601084b30376)))))))) (q (q (q (q (q (q (q (w 0x5416987ed0e99 0x2ac01040a18042 0x1d2c10a81228043 0x5405080030042) (w 0x545c4800a8043 0x1e5418f8a908017 0x762050c35b06be 0x118c12282230a9a)) (q (w 0x29e2e789a5046a 0xca409784f31131 0x186417b86290656 0x54406486810c82) (w 0x61c0538795028a 0x2bfc06188a10522 0x28f4436815702ce 0x13c4541825d0142))) (q (q (w 0xe84154872b0a32 0x8413a88a3036e 0x1eb4171801505aa 0x2b7c16a40a78016) (w 0xf142f840ab802a 0x2e2a05dc2d30522 0x8d4180821f0092 0x5416a82a90e56)) (q (w 0x18d417e80568193 0x14059823f100e 0x59c064400584ea 0x224405d88a9000a) (w 0x1e5425989a50b7a 0x228c0db80c30156 0x5416a80a10f5a 0x8413a8aff04ea)))) (q (q (q (w 0x2c171801505aa 0x11744b24057814e 0xaa43958121055a 0x97c2cc80228143) (w 0xca40158649026a 0x2c1c05082390656 0xaa43958a830712 0x2bc310820e8047)) (q (w 0x8c002830d0092 0x221c454802502ce 0x9d445182a90e56 0xc1bc801505aa) (w 0xb8c16a805705ba 0x6dc00a80210016 0x72c4f887a0800b 0x24001801d0626))) (q (q (w 0x26002803b0742 0x2e00a8bd905a9 0x12c46840218012 0x6c431081bd0252) (w 0x47449f8115119e 0x1cac16f811705ae 0x8e06680c70552 0xeb403d88b7087d)) (q (w 0xd7c336862100ce 0x9ec5138114804b 0x24fc52f873d0232 0x1cac1268255004a) (w 0x8d406680c70552 0x1eb401184d70552 0x1401d82d505c6 0x26a012c009002a))))) (q (q (q (q (w 0x46417e82f7013a 0x944fc8257162a 0xb5406380cd0046 0x14171803b002a) (w 0x26a011c0090f5a 0x962b182fd05ee 0x95c33d81bd00f5 0x2af427f815b004a)) (q (w 0x16ac22c845702c2 0xd7c011826d08de 0x1cac01087ad0f2a 0xec16a82e30552) (w 0x8600a8009000a 0x8400380bd162d 0x24002803b05aa 0x1dbc1764005802a))) (q (q (w 0x3741b1803908fe 0x15fc5004009862a 0x8e0c389628043 0x1f5a012c3d50075) (w 0x1a82015c7b30e02 0x18a01cc69f0006 0x1ac399404b8b9e 0x2b343504057802a)) (q (w 0x1e52033c13b099a 0xaf436a87830106 0x1ec44d786a100ce 0xf341e783c680cf) (w 0x13c029839b01ee 0x2440148b49020a 0x19c3d3886b012e 0x14e18e806300e2)))) (q (q (q (w 0xd2a033c1df0075 0x170c150407b8632 0x14dc12080988107 0xa7a030c0610846) (w 0x5dc01d40918506 0x34c14282a2812f 0x23e069808e8133 0x3c204dc4a50f01)) (q (w 0x6b429b409d81a6 0x29e26487968143 0x1c055c3330e61 0x2840fc40af80a6) (w 0x5ec11b857d070a 0x743eb8a11091a 0x20c1ed83a1014a 0x7607784c7029e))) (q (q (w 0x10ec05889a9017d 0x79c3568397020e 0x2a2409d876d00ee 0xf8c1b4847914a2) (w 0x131c186801d0f22 0x72454f87c10e82 0x23c04183db051e 0x2bc00f82830b8a)) (q (w 0x14c00183a3054e 0x2a7c3f2401d8696 0xc1d180af003a 0x761ed80530696) (w 0x1ea00fc7fd0075 0x7409f82a7029e 0x42c01780d6803b 0xbac00e402f809e)))))) (q (q (q (q (q (w 0x13e035834a803b 0x13c39880150695 0x7406e80530006 0x7406e80aa809f) (w 0x1ec263865880f7 0x7406e80030f2e 0x14a03dc04f00a6 0x1ec14640838006)) (q (w 0x211203dc3a1063a 0x1e5c03d8839014a 0x14c027801d01ba 0xea027c0530006) (w 0xa040fa407580ea 0x1cc45c4805280f7 0xeac027879b00f6 0x7600e80dd0106))) (q (q (w 0x18a027c0a50e71 0x72029c5cf0006 0x8c0dc407b8146 0x152c04385b70322) (w 0x1f3c00e807b0822 0x1f9c0528793001e 0xdc3ec85cf00c6 0x6ca011c2f9069a)) (q (w 0x15fc0cc86af1342 0xfc198407b8fce 0x6441ba807f08c2 0x3cc07a810d167e) (w 0x1d0c41f803b00f6 0x1f9c05287930046 0xbe418880370fb2 0x8e1a685cf00c6)))) (q (q (q (w 0xfe2e78b8900c5 0x2da03dc9cd0bd5 0x173c0318037007e 0x8c303884b013e) (w 0x1a5c2128206807f 0x1dc1cb80330772 0xdc39c8b670d16 0x1cdc19a801c8067)) (q (w 0x212c01b87390066 0xec1d083250322 0xdac4158019103e 0x2a7c2db803f001e) (w 0x128a019c0230c0e 0xe5c26683b9025a 0x6445b380d700ee 0x127c1b5882b0032))) (q (q (w 0x16cc2db800f00f6 0x8c303803f153e 0x41c07182b28107 0x17640418383076a) (w 0x16cc2db800f00f6 0x63c00e8275153e 0xfc40f803b0066 0x1eda03dc0230c0e)) (q (w 0x3c04f807b13e2 0x207c01d83a1064a 0xcc0118607007e 0x1f4413c87c480f7) (w 0x207c01d803300f6 0xdc00e803f001e 0x8c30385cf00c6 0xec2d9865c8067))))) (q (q (q (q (w 0xce41a78a9f0f32 0x7418e80a50f02 0x173c0e5860700c6 0x16c39880150f2e) (w 0xfe02980330046 0xc941c480a70bf1 0x16c3988015007e 0x18c01180330396)) (q (w 0x1cba011c0530b9e 0x18a019c737001e 0x76c01d403f898e 0x20e056808c80f7) (w 0xb1a047c3e5059d 0x8aa050c733000e 0x172c54b40a385f6 0x2ae0978aa0814f))) (q (q (w 0x9c2004c01d0011 0x99c01d40ad8ad6 0x2c60b8803a815f 0xea059c2610075) (w 0x151c01d40b784d6 0x2f62a5803a8177 0xea05fc53d0075 0x150c01d40c78a92)) (q (w 0x206040803a8193 0xea042c0850075 0x1f401d4087810e 0x3360ba803a80fb) (w 0xea069c19d0075 0x68401d40f1833e 0x3f60d3803a81ef 0xea07fc1a50075)))) (q (q (q (w 0x75401d41018346 0xee0ee803a8207 0x1542086c1b70305 0x3c3a54111836e) (w 0x6ea08ac7510e92 0x16bc0e041178502 0x71a07dc29301f6 0x21c03d400b8016)) (q (w 0x2d6405888788233 0x92412840b180f6 0xdc0118752823f 0x34c11982b88243) (w 0x49603e882c8247 0x2f2408480f501ad 0x19607980648253 0xafc17a85c31289))) (q (q (w 0x3fc42a80e30572 0x1d406b412f8b9a 0x4c609280650252 0x70a099c4d3025d) (w 0xb6c1a8862100d2 0x2c5407380ed0fba 0xc145b9807304ae 0xb543ae407389a6)) (q (w 0xc24523807301cf 0x1a455b407389a6 0x631b80b50002 0x38c2408587140d) (w 0x40f18a5d099e 0x342698309148e 0xaa409980730552 0x1d0a034c40d166a))))))) (q (q (q (q (q (q (w 0x1a440480738142 0x1e04003879280d3 0x1a603480030143 0x1a405ac2fb0fb1) (w 0xc38080a080d3 0x422034c06909a6 0x29c06b40a18102 0xc52053c5c508c6)) (q (w 0x2040a140ed819a 0x175a09ac107020a 0xa1c0584141817a 0x2bc059818503f2) (w 0x32407f803b00f6 0x1ec05781848163 0x288c09440af8076 0x4a604b83bc8167))) (q (q (w 0x36606c80cd054d 0x37418a80a70461 0x5261e98145907a 0x1ee401189e30e9d) (w 0x4a20a7c7bf006e 0x6d403d41298176 0x52c01d415180ce 0x20f20a5c2b9057e)) (q (w 0x3d41a3415b817a 0x1f040e387c281eb 0x52c03d4161829e 0x5403587308297) (w 0x4fc09841678e96 0x1d403e80d68263 0x5be0b087a682d3 0x5720b8c24b0791)))) (q (q (q (w 0x214033415d8272 0x131426f4085816e 0x57413f81630856 0x9d404141638272) (w 0x5d600e87288107 0x35a07dc15f01f5 0x1b543d040db81b6 0x26c347417796fe)) (q (w 0x66a04dc12d02ee 0x2820acc24f02b2 0x2f42ec40a1827a 0x54035874082ef) (w 0x89c20b822e802b 0x543f4406b8616 0x5f600681f882f7 0xe420bfc00d0c79))) (q (q (w 0x343b74181801a 0x61600684808307 0x2202ac00d00a9 0x340584009801a) (w 0x21241ae846e801b 0x132c16c82e1019e 0x3540b440b18982 0x3ac072861a8313)) (q (w 0x62e518805e81d7 0x1d420c8c05b0e61 0x6763e7873716f2 0x1e4421a88830f65) (w 0x1f5a0cfc12d0fca 0x1eca0d0c30d10b6 0x123a0d1c30d16da 0x1fd430081870d72))))) (q (q (q (q (w 0x1ecc26380c9056e 0x6840cf830d04ea 0x6863d984c70fca 0x6620d2c56d0411) (w 0xee435683750306 0x1234212843b070a 0x131c3a0808709be 0x21c3a080b3024e)) (q (w 0x1ecc3ad81a10307 0x68605c819f0fca 0x67c00780470f99 0x7ca023c1a10172) (w 0x2cc09d86ad0876 0x69e3eb857f0172 0x354231833508f5 0x69c03f807701ae))) (q (q (w 0x1f9400787cd0fae 0x170c03041a78172 0x1df40fa8399035e 0x2cfc02a877301aa) (w 0x10ec2b380558b9a 0x2cc093813b0d5a 0x44c23c403f807e 0xa2423180c103d6)) (q (w 0x1dcc06b818501aa 0x69c01f807f00ee 0x1d0401fc0b90fca 0x1d6c0cf81a1008e) (w 0x18607787b2808f 0x1f5c030812f0e81 0x131c3c887e5014a 0x1f5a030c0470f66)))) (q (q (q (w 0x3415c87e51672 0x3bc3be87410202 0x3c0bc810701aa 0x38c3d980b9098e) (w 0x1d6c03080c1810e 0x3443be4061808e 0x69c2b3805500ee 0x4b421d80ef0e82)) (q (w 0x2e40bc81990d5a 0x1f943d984c701c6 0x67c03080470eb6 0x131c08d84de808f) (w 0x1ecc3f28047086a 0x1e443f284fd0f22 0x2e243d940478f66 0x168425087f280ab))) (q (q (w 0x96421d8925015a 0x2e40c187b280c3 0x1de3ad80470182 0x1d6c02380c10345) (w 0x1d6a03bc7e500ee 0xfe03b8047007e 0x1ecc01f88090e81 0x11e06a80da807f)) (q (w 0x1d6a01fc1cd007d 0xc3d1407782f6 0x15602a87408183 0x1d6c16e80ab0fc9) (w 0x1f0402a87a30262 0x2cc09e86ad007e 0xfc3e080550f46 0x118c4d287e880ab)))))) (q (q (q (q (q (w 0x1e8c02a816901aa 0x5a202ac03f0f82 0xc02a40ab81e6 0x5ec3e040558f66) (w 0x49c4fc40d5807e 0x272c27340db80aa 0x1f5c015857f097a 0x1f0402a87b30086)) (q (w 0x1d6c16e80db007e 0x1fa43c887e501aa 0xac25987e88057 0xc3d1803f0f82) (w 0x12cc05c402b8f66 0x1f3416e836681ab 0x5406a80310eb6 0x1f0401580550172))) (q (q (w 0x9a00ac7e9007e 0xdc0b08023039a 0x482015c063002a 0x216a018c01515a2) (w 0xc401a823d055a 0xd601187548063 0x1ca2018c4c70061 0x540188023039a)) (q (w 0x2b4439f403180c6 0xac1d08031051a 0xfe00787ce8063 0x247202ac827023d) (w 0x36e53380d58b52 0x3560af80d50525 0xb6417089eb1305 0x36c06280cb01aa)))) (q (q (q (w 0x6742bf84c7166a 0x4841468035154a 0x56c1d085cb0552 0xac01881cd002a) (w 0x8c3a5402b80c6 0xae015816e8063 0x12c00188c102cd 0xac00a84d7069a)) (q (w 0x8e0118758806b 0x28a02dc8c100b5 0x1762065c0371182 0x230416380050176) (w 0x32c00a40d58c0a 0x23041e882c68197 0x541a680d50196 0x32e01a802b09ae))) (q (q (w 0xd3400188c10f01 0xac065801509ae 0xc02d40cb80c6 0x5403184d7069a) (w 0x4f404080b281ab 0xac06a80ca81b7 0x5430281768197 0xb1c1e880a281ab)) (q (w 0xd3401b80d51182 0xd400a802b09ae 0xff400a40358196 0x135c1a680350056) (w 0x1d3a00ac02b002a 0x110c00c4027804e 0x2ec00287808057 0x64430285d902ee))))) (q (q (q (q (w 0x1e6c44d8190806b 0xfc3c940cb806e 0x9d4049806a807f 0x24e0ff859e80d7) (w 0x212202bc0570e99 0x59c3d2405580aa 0x148402f852281ab 0x15e02b87b480bf)) (q (w 0x193204dc09b0f2d 0x25c42618a6d0556 0x3ce266829881df 0x1e5a080c0570f4d) (w 0xd0c3a6411381aa 0x47e1a1874a8237 0x1eb2015c4490055 0x1c06a415b8036))) (q (q (w 0x59e0e381010006 0x1902014c0290e99 0x26e408040eb81d6 0x5de00387e682d3) (w 0xbe20bcc01502d2 0x5ee0b480438086 0x844357417982f2 0x584003874301b6)) (q (w 0x5a45ec801502d2 0x24541ba82ba8307 0xec105871101f2 0x36c08c80b30296) (w 0x21c2e680ff0262 0x3f4057403b8192 0x1ca40928b49008e 0x1a404380c90076)))) (q (q (q (w 0x60c4048161002a 0xee0bd817902d2 0x5400380690fcd 0xee0b4803b001e) (w 0x11e08281890211 0x2d40b4803b0085 0x2cd404a403b802a 0x146401d80438f5a)) (q (w 0x131c097807280d3 0x5403485190076 0x1464568803a80d3 0x2dc033406980d2) (w 0x1c3ae40818102 0x55c185808c815f 0x2c2459a8081115e 0xec2638a4704ea))) (q (q (w 0x4bc3a140818a32 0xec00384c71712 0x1d3205bc0150a32 0xea07cc0b700d2) (w 0x1e0c3d88519057a 0x161c48b40fd816e 0x1640b9804908be 0xd0c266830d1422)) (q (w 0xe8400787a90f5a 0xec59a80f901fa 0x1ec2024c0b70a32 0x3439940f9857a) (w 0x1d3407e800f010e 0x3603480b70092 0x2cd4164815b0129 0x12600685190076))))))))) (q (q (q (q (q (q (q (w 0x80414584a50161 0x1ec421a806b166a 0xb440ad8b890136 0x3428c803b09ae) (w 0x204566803880d3 0xec0648343098e 0x1a41d080490a32 0x21401c406b801a)) (q (w 0x129414b804102ae 0x3241a18275019e 0xe8402485190076 0x34035879500d2) (w 0x10409782c68083 0x3428c803b098e 0x10436a87948083 0x3600685190076))) (q (q (w 0xee05980ab008d 0x10600a80070675 0x11e00389b90eb9 0x19643f34049802a) (w 0x124098816f098e 0x340038041016a 0x26e43a64041802a 0x4dc07740498082)) (q (w 0x54c5d8864301d2 0x64c59a857f086a 0xc7408087b104ea 0x1eac3d687830092) (w 0x3aa024c041001a 0xdfc02c80a902ca 0x26e408084cd011a 0x1ea4278819304ba)))) (q (q (q (w 0x2cd413a8049001e 0x10400687ab0f5a 0x1ec419086a08093 0x1cc0e687a701b6) (w 0x1043d587830092 0x402034c015001a 0x1043c1806901f2 0x7a42b38b3e80d3)) (q (w 0x1334350843b06da 0x1d34080811b0276 0xe8401d81271372 0x1eac024807300d2) (w 0xee00680150082 0x10600a8b8900e5 0x12601d89b90591 0x131c32c89350685))) (q (q (w 0xc7405a80030226 0x3401d80410092 0x13341004041802a 0x4043d68795166a) (w 0xee01d80411372 0x1340cb863b13e9 0x193c07980e90bba 0x15fc566891d05e6)) (q (w 0x2cd426680590f62 0x40400687ab0f5a 0x3601d80411372 0x5ac2ef82d9021d) (w 0x634158808301ca 0x3459a8275061a 0xee00a807302b6 0x17ec31b85970335))))) (q (q (q (q (w 0x1bcc2d48641123a 0xec1548a6709f6 0x4a020c00d02be 0x4740d240138276) (w 0x249403082590116 0x10406180130d42 0x1642668173061e 0x57c3d6803b166a)) (q (w 0x4e0068b1f0e9a 0x10600782bd0f05 0x54020801305c5 0x1e543d8816f0f6a) (w 0x4c4dc80568027 0x1064d7816e8027 0x12600986d502dd 0x119402489b90051))) (q (q (w 0x1aba009c0150026 0x342e7803f00de 0x13e400a8013000e 0x1abc5dd87ce8093) (w 0x35a026c00d1342 0x1940598b3700fe 0x16b413b89ba80b3 0x57c07d84730782)) (q (w 0x4e44da803f048e 0xc59a815d05ba 0x540098007001a 0x16409d805080c3) (w 0x1c01d875d0f26 0x5bc03080150026 0x5bc263801280a3 0x4b40008a3e80c3)))) (q (q (q (w 0x3401d82a9166a 0xec000c9350026 0x5bc028806102b6 0x12402640518026) (w 0xd0c02380128093 0x3145154047802a 0x1d1c05681c5008a 0xb7412b88dd11ce)) (q (w 0x340af80130006 0x1d7409f8058808b 0xec01f8793008a 0x14400a8013000e) (w 0x5dc00a403f808e 0xba402440458026 0x1d7409f80b300ca 0x144003803b1372))) (q (q (w 0x1140098015007e 0x1e74000811e802b 0x26e408984c70076 0x60098003002a) (w 0x15431d81e102b1 0x128409682ef0fc6 0x2cd4184868f094e 0x432c879d0552)) (q (w 0xc0068113098e 0xec00a89b90026 0x5fc334403f89f2 0x19bc0c381ab117e) (w 0x44c26386590146 0xe409d803b001a 0x401f87990082 0x4c00187a501aa)))))) (q (q (q (q (q (w 0xe600a89b90592 0x57c01c82f502e5 0x131c000803f0f32 0xc0068b350226) (w 0x600a89b90026 0x1c2006c57f0431 0x4e000834b000e 0x4a200ac01f0f21)) (q (w 0x3dc3fc401f8002 0x18043eb857d017e 0x60426380a50602 0x12cc1b140398002) (w 0x1f943a080390f82 0xa9c1968015003e 0x25c1c3814d0546 0x56000800f01ba))) (q (q (w 0x5600a86030fc9 0x7e000800f0291 0x7c019804f0e7d 0x13e400a80371712) (w 0x2e243a0401580c6 0x5bc25982cb0012 0x403180dd002a 0x8c052814e802b)) (q (w 0x1d6c3a482cb0242 0x3c0098063002a 0x406e801d0696 0x4e0008070801f) (w 0x5606b807d02a1 0x3c40c0809102f9 0x1d4033807b071a 0x3dc0c0401f8002)))) (q (q (q (w 0x5403e80d900f6 0x404c801f01ae 0x129c16b8170802b 0x13845cd832b0982) (w 0xc0409c8601056a 0x1e843988961086a 0x7e395879d0f02 0x7a019c0010695)) (q (w 0xc00a80bf018e 0x404b800f05f2 0xbe4160833c802b 0x54162800f0602) (w 0xc7400984d70c22 0x4c00780c1001e 0x3c00e82c8802b 0x5600a801f8002))) (q (q (w 0x8a01cc00f0f41 0x8e00a80390112 0x3c0e5860d0095 0x8c00780310b9e) (w 0x5600a8053002a 0x54011c00f058d 0xc600082a2802b 0xa9201dc0010541)) (q (w 0x406f403f8002 0x11600082808083 0x2102023c00106c5 0x442240498002) (w 0x13e0008380809b 0xe3a028c001070d 0x40c040558002 0x18600083d280b3))))) (q (q (q (q (w 0xf72031c00107b5 0x40dd40658002 0x1ae000821280d3 0x5a037c00101b9) (w 0x40a640178002 0x1ee000831480e3 0xc6a03cc00100f1 0x404b407d8002)) (q (w 0x76000801c80ff 0x332040c0010139 0x400440838002 0x21600081448013) (w 0x92044c0010131 0x408b40258002 0x23600080ec8117 0x4a000c00102e9))) (q (q (w 0x25601c80918006 0x1fa204bc01502dd 0x7408a4099869a 0x12e4033409b89f2) (w 0x1fc04d80870602 0x2440078781018e 0x26e02980b880cf 0x1e5404b8bd901a9)) (q (w 0x73c014409d801e 0xa40338257001e 0x2740018095001e 0x4406a4029812e) (w 0x3c0e5818f0afe 0x3c04b80670136 0xbe2008c029012a 0x4c00a800f0016)))) (q (q (q (w 0x175a005c00f0172 0x1fc00580bb00ca 0x4600883a1001e 0xc06a800d0145) (w 0x2c025803705f2 0x3c04a80970022 0x649380008017 0x15fc12d818b0041)) (q (w 0x2e00580228023 0x1fc030808901ad 0x48c08140158016 0x18400a82f100ea) (w 0x2c069807f001e 0x1e94005802500b2 0x23a00ac091001e 0x28c42d0893d0126))) (q (q (w 0x4ac27c89f91316 0xe42bf801504ae 0x2c00b800f0f36 0x2e00f80130006) (w 0x3e02080830061 0x1ce2009cb830115 0x10c3d34015954e 0x1f9200bc01d0e9a)) (q (w 0x4d200fc017068a 0x179c023402181ea 0x2f42ec85b700c6 0x38c3fb40238282) (w 0x50403a878f020e 0x34403c85b701ae 0x276401b87d5008e 0x131c3ac804d0272))))))) (q (q (q (q (q (q (w 0x1e8400b801f00a6 0x137200fc01f00a6 0x162c2c482df01c2 0xc0410c8a490fd6) (w 0x55c01f40258272 0x15a423b85010b8a 0x169402e85f106b6 0x4e418083230bb6)) (q (w 0x1f3426381f7105e 0x5c00380030092 0x276459f40298016 0xf44ec847e8063) (w 0x4ac03d8055021a 0x1240148741008a 0x131c01980070eb6 0x2c00b8003003e))) (q (q (w 0xe6057875a8053 0x1d2c3ce87631339 0x5c00f80030052 0x1c402a810c8053) (w 0x2c59f84790b8a 0x1cfc053806a807b 0xc43ed87d5004a 0xdc27b84c7007a)) (q (w 0x2cd4037800b0272 0x2e2441e873e804b 0x9400580370222 0xa400f80170066) (w 0x4342f38078804b 0x11402880550076 0x1d62018c00b1096 0x14c0654025804a)))) (q (q (q (w 0x5c00f8029004a 0x1cc3a0401f8eb2 0x7e00e801e804b 0x1b41ce836f0031) (w 0x1f5c06481430056 0x1e44043810b0c1a 0x18441b5806f0072 0x5c0198007003e)) (q (w 0x131c09c8a9b0016 0xb3400b8039003e 0x1e00f80170072 0x1c3a5879d02c5) (w 0xc00f82a90e56 0x1bc0104007802e 0x1c0128045001e 0x1f3417187ce801f))) (q (q (w 0x80c04540198016 0xe400782570256 0x5c0038025003e 0x4ac1778220800f) (w 0x1c3a5879d0ec6 0x7c00b84c70006 0x1d4420e87c4800f 0x8a007c00b006e)) (q (w 0xdc3c4802180de 0xb344f887528047 0x3e263800e804b 0xc0400f885d002d) (w 0x4e454d80228053 0x7c00b84c70052 0x8c01080268047 0x1c01b80170066))))) (q (q (q (q (w 0x5c012800e8047 0x8c0038037003e 0x8e0468084801f 0x1ce2010c0210e5e) (w 0x841d080a50046 0x543944021806e 0x8401b806f0062 0x7c00b800f0066)) (q (w 0x18343a5400f800e 0x1c2e780530396 0x560078017003e 0x131c00a86590e61) (w 0x1c2e780530396 0x740078017003e 0x74073400782de 0x560b38032801f))) (q (q (w 0x27c1a0401789ae 0x763d88337000e 0x3400e40018002 0x1a8407180a0801b) (w 0x15fc00389c302aa 0x7e0958305003a 0x112c040820d01ad 0x32435082d300fa)) (q (w 0x743d589c31366 0x1cca010c007060a 0x7e0958021003e 0x7c12b8b170001) (w 0x143c14001803a 0x11b2002c0070016 0x1cca00fc469023a 0x60198001000a)))) (q (q (q (w 0x840fe81950021 0xaa43d6812b060a 0x2c3d4801d0002 0x1412b889c800b) (w 0xb2002c12b003a 0xb4c00f804f0b56 0x4c3ca89b306be 0x1ea409580050f06)) (q (w 0x17a000c00b0002 0x13c40ca81fd1462 0x72a002c01d0afe 0x1a005c731001a) (w 0x5b2000c00100ae 0x15fc00081550602 0x1c26b8015003a 0x28c44cd8a7a801b))) (q (q (w 0x654002814710b2 0x6400d8b330256 0x3400e857f0b9e 0x1600380170002) (w 0x135c00a8bd90001 0x4cc039400d800e 0x400280b5001a 0x14493801c800b)) (q (w 0x21fc3564005801e 0x1a401782d3027a 0x3442e280710256 0x1d041808049008e) (w 0x1194002801d1182 0x135c04c80070966 0x1e8a006c005000e 0x135c0018099006a)))))) (q (q (w 0x340028001000e 0x3c001800a801f 0x2e0028001001a 0x26403b88c10225) (w 0x400384d70006 0x24005c00b000a 0xc04c87a30966 0x14000800709ae)) (w 0xc02d80988013 0x14000800709ae 0xb0012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h107 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),Z1958,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u76 Z184 76),(R u121 Z1265 121),Z2183,Z3817⟩,⟨(R (R u76 Z612 76) u92 92),(R u63 Z1560 63),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4028⟩,⟨Z930,Z1761,Z2812,Z4103⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R u101 Z1998 101),Z3325⟩,⟨(R Z379 u136 136),(R (R Z1337 u92 92) u122 122),(R u14 Z2333 14),(R Z3908 u107 107)⟩,⟨(R (R u14 Z694 14) u142 142),Z1609,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4045⟩,⟨Z969,Z1818,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4120 u120 120)⟩⟩,⟨⟨Z88,(R u85 Z1171 85),Z2042,Z3521⟩,⟨Z455,(R Z1392 u92 92),(R u63 Z2385 63),Z3990⟩,⟨Z823,(R Z1654 u92 92),Z2682,Z4062⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R u121 Z2942 121),Z4138⟩⟩,⟨⟨Z139,Z1213,(R u121 Z2096 121),Z3663⟩,⟨(R Z510 u78 78),(R u14 Z1517 14),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4009 u120 120)⟩,⟨Z899,Z1727,(R u101 (R u85 Z2736 85) 101),Z4080⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R u121 Z3137 121),(R Z4158 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1102 u150 150),(R u37 Z1969 37),Z3306⟩,⟨Z190,(R u121 Z1277 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3854⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u63 (R u15 Z1569 15) 63),Z2580,(R Z4032 u62 62)⟩,⟨Z941,Z1773,(R u63 Z2823 63),Z4107⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1142 21),Z2017,Z3352⟩,⟨Z402,Z1341,(R u14 Z2347 14),Z3913⟩,⟨(R u15 (R u14 Z779 14) 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2629,Z4050⟩,⟨Z979,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2925 57),(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),Z1189,Z2050,Z3547⟩,⟨Z469,(R Z1470 u157 157),(R u15 Z2389 15),Z3995⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),Z2689,Z4067⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),Z4143⟩⟩,⟨⟨Z157,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3689⟩,⟨Z528,Z1537,(R Z2484 u108 108),(R Z4014 u62 62)⟩,⟨Z904,Z1732,Z2753,(R Z4084 u107 107)⟩,⟨(R u85 Z1061 85),(R u37 Z1911 37),Z3204,(R Z4165 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1107 85),(R u37 Z1974 37),(R (R Z3315 u120 120) u127 127)⟩,⟨(R (R Z298 u69 69) u78 78),Z1305,Z2276,Z3899⟩,⟨(R u15 (R u14 Z622 14) 15),Z1580,(R Z2589 u122 122),Z4037⟩,⟨Z946,Z1788,(R (R Z2853 u120 120) u127 127),Z4111⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2025,Z3496⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2366,Z3981⟩,⟨(R u15 Z786 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2643,Z4054⟩,⟨Z983,Z1850,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4129 u107 107) u120 120)⟩⟩,⟨⟨(R u65 Z117 65),Z1196,(R Z2061 u120 120),Z3632⟩,⟨Z479,(R u85 Z1488 85),(R u63 Z2399 63),Z3999⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R Z2696 u120 120),Z4071⟩,⟨Z1031,(R u101 Z1892 101),Z3083,Z4148⟩⟩,⟨⟨(R u76 Z172 76),(R Z1232 u120 120),Z2150,Z3756⟩,⟨Z532,(R Z1547 u78 78),(R u57 Z2490 57),Z4020⟩,⟨Z921,Z1750,(R Z2777 u62 62),Z4089⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R Z3209 u122 122),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),(R u101 Z1987 101),Z3319⟩,⟨(R (R Z350 u69 69) u79 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3903⟩,⟨(R u14 Z684 14),(R (R Z1604 u79 79) u127 127),Z2594,Z4041⟩,⟨Z959,Z1801,Z2869,Z4116⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2030,Z3505⟩,⟨(R u65 Z434 65),(R Z1388 u92 92),(R Z2377 u78 78),Z3985⟩,⟨(R u14 Z793 14),Z1647,Z2675,Z4058⟩,⟨Z990,(R Z1866 u108 108),(R u121 Z2938 121),Z4134⟩⟩,⟨⟨(R u65 Z127 65),Z1201,(R u57 Z2074 57),Z3645⟩,⟨(R u76 Z499 76),(R u14 Z1506 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4003⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),(R Z4075 u120 120)⟩,⟨Z1038,(R u101 Z1898 101),(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4152 u62 62)⟩⟩,⟨⟨Z177,(R u57 Z1245 57),(R (R Z2166 u108 108) u122 122),Z3774⟩,⟨(R u76 Z592 76),(R u15 Z1556 15),Z2541,(R Z4024 u107 107)⟩,⟨Z925,Z1755,(R Z2802 u120 120),(R Z4095 u120 120)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u63 Z3231 63),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R u37 Z1959 37),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u76 Z185 76),(R u121 Z1268 121),Z2185,Z3820⟩,⟨(R (R u76 Z613 76) u108 108),(R u63 Z1562 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4029⟩,⟨Z932,Z1763,Z2813,(R Z4104 u107 107)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R u101 Z2000 101),Z3327⟩,⟨Z399,(R (R Z1338 u92 92) u122 122),(R u14 Z2336 14),Z3909⟩,⟨(R (R u14 Z697 14) u142 142),Z1614,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4046 u120 120)⟩,⟨Z970,Z1822,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4121⟩⟩,⟨⟨(R u1 Z90 1),Z1180,Z2044,Z3524⟩,⟨Z459,Z1393,(R u15 Z2386 15),Z3992⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1655 u92 92),Z2683,(R Z4063 u62 62)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1879 37),(R u121 Z2943 121),(R Z4139 u62 62)⟩⟩,⟨⟨Z141,Z1214,(R u121 Z2100 121),Z3665⟩,⟨Z512,Z1527,Z2477,(R Z4010 u120 120)⟩,⟨Z900,Z1728,(R u101 (R u85 Z2742 85) 101),Z4081⟩,⟨(R u21 Z1057 21),(R u37 Z1907 37),(R u121 Z3138 121),(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R u37 Z1970 37),Z3309⟩,⟨(R u14 Z261 14),Z1282,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3866⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u63 Z1571 63),Z2583,Z4034⟩,⟨Z943,Z1774,(R u63 Z2824 63),Z4108⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1143 21),Z2019,Z3359⟩,⟨Z403,Z1355,Z2356,(R Z3914 u120 120)⟩,⟨(R u15 (R u14 Z780 14) 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2630,Z4051⟩,⟨Z980,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2926 57),(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),Z1191,Z2055,Z3557⟩,⟨(R u14 Z476 14),(R u85 Z1475 85),(R u63 Z2390 63),Z3996⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2693,Z4068⟩,⟨Z1019,(R u101 Z1889 101),(R u121 Z3029 121),(R Z4144 u120 120)⟩⟩,⟨⟨Z160,Z1225,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3690⟩,⟨(R u15 Z529 15),Z1539,Z2485,Z4017⟩,⟨Z906,Z1734,Z2765,Z4085⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R Z3205 u122 122),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1108 85),(R Z1983 u167 167),(R Z3316 u120 120)⟩,⟨Z332,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3900⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1584,(R Z2591 u122 122),Z4038⟩,⟨Z954,Z1791,(R (R Z2856 u120 120) u127 127),(R Z4112 u62 62)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1157 85),Z2027,Z3498⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2367,Z3982⟩,⟨(R u15 Z787 15),Z1634,Z2644,(R Z4055 u107 107)⟩,⟨Z985,Z1856,(R u121 Z2935 121),(R Z4130 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1197,Z2064,Z3635⟩,⟨(R u76 Z488 76),Z1500,(R u63 (R u15 Z2401 15) 63),Z4000⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R Z2698 u120 120),Z4072⟩,⟨Z1034,(R u101 Z1894 101),(R (R Z3099 u108 108) u122 122),Z4149⟩⟩,⟨⟨Z174,Z1235,Z2152,Z3765⟩,⟨(R u76 Z541 76),(R Z1550 u78 78),Z2511,Z4021⟩,⟨Z922,Z1752,(R Z2778 u62 62),Z4090⟩,⟨(R u85 Z1068 85),(R u101 Z1935 101),(R Z3210 u122 122),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),(R u101 Z1995 101),Z3321⟩,⟨(R (R Z352 u69 69) u79 79),Z1319,(R u101 Z2307 101),Z3905⟩,⟨(R u14 Z687 14),(R (R Z1605 u79 79) u127 127),Z2606,Z4042⟩,⟨Z962,Z1810,Z2875,Z4117⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2031,Z3506⟩,⟨(R u65 Z441 65),(R Z1389 u92 92),(R Z2379 u78 78),Z3986⟩,⟨(R u76 Z820 76),Z1648,Z2676,Z4059⟩,⟨Z992,(R Z1868 u108 108),(R u121 Z2939 121),Z4135⟩⟩,⟨⟨(R u65 Z128 65),Z1202,(R u57 Z2076 57),Z3649⟩,⟨(R u76 Z500 76),Z1511,(R (R Z2457 u44 44) u176 176),Z4004⟩,⟨Z896,Z1712,(R u37 (R u21 Z2716 21) 37),Z4076⟩,⟨(R Z1039 u92 92),(R u101 Z1901 101),Z3105,(R Z4154 u120 120)⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1248 57),(R (R Z2167 u108 108) u122 122),Z3810⟩,⟨(R u76 Z593 76),(R u63 Z1557 63),Z2551,Z4025⟩,⟨Z927,Z1756,(R Z2803 u120 120),(R Z4096 u120 120)⟩,⟨Z1076,(R u101 Z1939 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1083 21),(R u37 Z1960 37),Z3302⟩,⟨Z186,(R u121 Z1271 121),Z2188,Z3823⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u63 (R u15 Z1563 15) 63),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4030 u120 120)⟩,⟨Z934,Z1765,(R u63 Z2814 63),Z4105⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1140 21),Z2011,Z3328⟩,⟨Z400,(R Z1339 u122 122),(R u14 Z2342 14),Z3910⟩,⟨(R u15 Z736 15),Z1620,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4047⟩,⟨Z971,Z1825,(R u57 Z2923 57),(R Z4122 u62 62)⟩⟩,⟨⟨(R u1 Z91 1),Z1182,Z2046,Z3525⟩,⟨(R u14 Z465 14),(R u21 Z1449 21),Z2387,Z3993⟩,⟨Z830,Z1656,Z2687,Z4065⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1880 37),(R u121 Z2944 121),Z4141⟩⟩,⟨⟨Z148,Z1216,Z2117,Z3668⟩,⟨(R u15 Z524 15),Z1530,(R Z2482 u108 108),Z4012⟩,⟨Z901,Z1729,(R u101 (R u85 Z2745 85) 101),Z4082⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z3187,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1105 85),(R u37 Z1971 37),(R (R Z3311 u120 120) u127 127)⟩,⟨(R u14 Z262 14),Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3868⟩,⟨(R u15 (R u14 Z619 14) 15),(R u63 (R u15 Z1572 15) 63),Z2586,Z4035⟩,⟨Z944,Z1782,Z2829,Z4109⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),Z2022,Z3488⟩,⟨Z404,Z1358,Z2358,Z3915⟩,⟨(R u15 (R u14 Z781 14) 15),(R (R Z1630 u64 64) u160 160),Z2641,Z4052⟩,⟨Z981,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2927 57),(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1193,(R Z2058 u120 120),Z3559⟩,⟨(R u14 Z477 14),(R u85 Z1481 85),(R u63 (R u15 Z2392 15) 63),(R Z3997 u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2694 u120 120),(R Z4069 u107 107)⟩,⟨Z1022,(R u101 Z1890 101),(R u121 Z3040 121),Z4145⟩⟩,⟨⟨(R Z162 u12 12),(R Z1230 u120 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3694⟩,⟨(R u15 Z530 15),Z1541,(R Z2486 u108 108),Z4018⟩,⟨Z908,Z1735,Z2766,Z4086⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R Z3206 u122 122),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1109 85),(R u101 Z1985 101),Z3317⟩,⟨Z333,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3901⟩,⟨(R u14 Z674 14),(R (R Z1602 u79 79) u127 127),(R Z2592 u122 122),Z4039⟩,⟨Z956,Z1797,Z2862,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2028,Z3500⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2369,Z3983⟩,⟨(R u14 Z791 14),Z1641,Z2645,Z4056⟩,⟨Z988,Z1860,(R u121 Z2936 121),(R (R Z4131 u62 62) u107 107)⟩⟩,⟨⟨(R u65 Z125 65),Z1199,(R u57 Z2067 57),Z3641⟩,⟨(R u76 Z489 76),Z1501,(R (R (R Z2434 u79 79) u107 107) u127 127),Z4001⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),(R Z2699 u120 120),Z4073⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z4150 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1239 57),Z2161,Z3769⟩,⟨(R u76 Z546 76),Z1553,(R u121 Z2516 121),Z4022⟩,⟨Z923,Z1753,Z2796,Z4092⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R u63 Z3225 63),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R u101 Z1996 101),Z3322⟩,⟨Z353,Z1331,(R u101 Z2311 101),Z3906⟩,⟨(R u14 Z690 14),Z1606,Z2610,Z4043⟩,⟨Z967,(R Z1813 u107 107),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4118⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),Z2033,Z3517⟩,⟨(R u65 Z446 65),(R Z1390 u92 92),Z2382,Z3987⟩,⟨(R u76 Z821 76),Z1652,Z2677,Z4060⟩,⟨Z1001,(R Z1869 u108 108),(R u121 Z2940 121),Z4136⟩⟩,⟨⟨(R u65 Z129 65),Z1203,(R u57 Z2080 57),Z3651⟩,⟨(R u76 Z501 76),(R u14 Z1512 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4006⟩,⟨Z897,Z1723,(R u37 (R u21 Z2719 21) 37),(R Z4077 u62 62)⟩,⟨(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3117 57) 63),(R Z4155 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1251 57),(R Z2168 u122 122),Z3811⟩,⟨(R u76 Z596 76),Z1558,Z2560,Z4026⟩,⟨Z928,Z1758,Z2806,Z4098⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1085 21),(R u37 Z1961 37),Z3303⟩,⟨(R u76 Z187 76),(R u121 Z1274 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3825⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u63 Z1566 63),Z2579,Z4031⟩,⟨Z936,Z1770,(R u63 Z2815 63),Z4106⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1141 21),Z2016,Z3351⟩,⟨Z401,(R (R Z1340 u92 92) u122 122),(R u14 Z2344 14),Z3911⟩,⟨Z777,(R (R Z1627 u28 28) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4048 u62 62)⟩,⟨Z972,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2924 57),(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1187,Z2048,Z3545⟩,⟨(R u14 Z466 14),(R u21 Z1452 21),(R u63 Z2388 63),Z3994⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),Z2688,Z4066⟩,⟨Z1016,(R u37 Z1885 37),(R (R u121 Z2945 121) u122 122),Z4142⟩⟩,⟨⟨Z151,Z1219,Z2135,Z3670⟩,⟨(R u15 Z525 15),Z1533,(R Z2483 u108 108),(R Z4013 u62 62)⟩,⟨Z903,Z1730,(R u101 (R u85 Z2746 85) 101),(R Z4083 u107 107)⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),Z3200,(R (R Z4163 u62 62) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1106 85),(R u37 Z1972 37),(R (R Z3314 u120 120) u127 127)⟩,⟨(R u14 Z264 14),Z1293,(R (R Z2196 u59 59) u171 171),Z3898⟩,⟨(R u15 (R u14 Z621 14) 15),(R u63 (R u15 Z1573 15) 63),(R Z2588 u122 122),Z4036⟩,⟨Z945,Z1785,Z2851,(R Z4110 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1154 u151 151),Z2023,Z3495⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2361,(R Z3916 u62 62)⟩,⟨(R u15 Z785 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2642,Z4053⟩,⟨Z982,Z1847,(R u57 Z2928 57),(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),Z1195,(R Z2060 u120 120),Z3613⟩,⟨(R u14 Z478 14),(R u85 Z1482 85),(R u63 Z2394 63),(R Z3998 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R Z2695 u120 120),Z4070⟩,⟨Z1027,(R u101 Z1891 101),Z3052,(R Z4146 u62 62)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1231 u120 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3703⟩,⟨(R u15 Z531 15),Z1544,(R Z2487 u108 108),Z4019⟩,⟨Z920,Z1749,Z2769,Z4088⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R Z3207 u122 122),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1110 85),(R u101 Z1986 101),Z3318⟩,⟨Z336,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3902⟩,⟨(R u14 Z683 14),(R (R Z1603 u79 79) u127 127),(R Z2593 u122 122),(R Z4040 u107 107)⟩,⟨Z957,Z1798,Z2863,Z4115⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2029,Z3501⟩,⟨(R Z429 u137 137),(R (R Z1367 u59 59) u155 155),Z2372,Z3984⟩,⟨(R u14 Z792 14),Z1646,Z2646,Z4057⟩,⟨Z989,(R Z1865 u108 108),(R u121 Z2937 121),Z4133⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R u57 Z2070 57),Z3644⟩,⟨Z495,(R u14 Z1503 14),Z2435,Z4002⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2700,Z4074⟩,⟨(R Z1037 u92 92),(R u101 Z1896 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4151⟩⟩,⟨⟨(R u76 Z176 76),(R u57 Z1242 57),(R (R Z2164 u108 108) u122 122),Z3773⟩,⟨(R (R Z564 u79 79) u107 107),Z1554,Z2537,Z4023⟩,⟨Z924,Z1754,Z2797,Z4094⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u63 Z3227 63),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u101 Z1997 101),Z3323⟩,⟨Z371,(R (R Z1336 u92 92) u122 122),Z2329,Z3907⟩,⟨(R (R u14 Z692 14) u142 142),Z1608,Z2613,Z4044⟩,⟨Z968,(R Z1817 u107 107),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4119⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2035,Z3519⟩,⟨(R u65 Z447 65),(R Z1391 u92 92),Z2383,Z3988⟩,⟨(R u76 Z822 76),(R Z1653 u92 92),Z2681,(R Z4061 u120 120)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1870 u108 108),(R u121 Z2941 121),(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1205,Z2086,Z3661⟩,⟨Z505,(R u14 Z1514 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4008⟩,⟨Z898,Z1726,(R u37 (R u21 Z2720 21) 37),Z4079⟩,⟨(R Z1041 u92 92),Z1905,(R u63 (R u57 Z3118 57) 63),Z4157⟩⟩,⟨⟨(R u76 Z182 76),Z1256,(R (R Z2169 u108 108) u122 122),Z3816⟩,⟨(R u76 Z602 76),(R u15 Z1559 15),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4027⟩,⟨Z929,Z1760,(R u63 Z2811 63),(R Z4100 u62 62)⟩,⟨(R u21 Z1078 21),Z1957,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
