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
private def s2685745 : Store4 := (node (node (node (node (node (lf 548869) (lf 4094009381) (lf 6375989319) (lf 141304224751841)) (node (lf 7379454313395251101828) (lf 1482805) (lf 1108007568218308758) (lf 126453501706256)) (node (lf 10067542152) (lf 4228341815) (lf 59930162520101) (lf 109963377180726)) (node (lf 125906229469349) (lf 56630151028807) (lf 7584211047) (lf 126459138850916))) (node (node (lf 4630585349) (lf 4228243495) (lf 62127843434569) (lf 3293449)) (node (lf 114910844690577) (lf 34088551759894) (lf 6510321755) (lf 1597603)) (node (lf 6241624085) (lf 35738154827808) (lf 1892455) (lf 126456722931776)) (node (lf 88859811084653856798556166) (lf 43985364631620) (lf 1007715) (lf 2064496))) (node (node (lf 2617434119) (lf 35737416605737) (lf 123709085524113) (lf 3178813)) (node (lf 1220629) (lf 12819325083) (lf 1826911) (lf 2064419)) (node (lf 6510092321) (lf 565315) (lf 128108608659625) (lf 876611)) (node (lf 26940786663433) (lf 745549) (lf 1728691) (lf 26940786663433))) (node (node (lf 22541129293829) (lf 106114751733905) (lf 414377900465750036) (lf 3342701)) (node (lf 1237015) (lf 139100906021045) (lf 53332622835744) (lf 100067638165556)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 876643) (lf 16913072200)) (node (lf 1044931881915941000) (lf 7315529805) (lf 16980598971) (lf 1044931881915941000)))) (node (node (node (lf 1204357) (lf 15906250925) (lf 14027448519) (lf 141304157438144)) (node (lf 112161729912964) (lf 270245118056103956) (lf 4501428942933745877018) (lf 16912613392)) (node (lf 483355) (lf 516143) (lf 55531914428452) (lf 126456051843126)) (node (lf 6641602578041397330052) (lf 13893181639) (lf 7584210991) (lf 136354743648356))) (node (node (lf 10000343173) (lf 12819243183) (lf 62127843418185) (lf 3227941)) (node (lf 1204243) (lf 1107989974220161174) (lf 6510321741) (lf 14228414548)) (node (lf 423372451980984342) (lf 141300197744817) (lf 60480052314150) (lf 136352327729216)) (node (lf 100616656707719) (lf 43985364615176) (lf 811059) (lf 100616656707719))) (node (node (lf 11208302727) (lf 62125695672337) (lf 6107603027) (lf 3227975)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 6510338127) (lf 105564391079976)) (node (lf 15101075617) (lf 1614019) (lf 136904835899593) (lf 917571)) (node (lf 26391030841352) (lf 1679555) (lf 16712130743) (lf 26391030841352))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 120960574963860) (lf 3187075)) (node (lf 1237139) (lf 139100905971885) (lf 141302345490593) (lf 109963242962996)) (node (lf 55528894308389) (lf 112713432342661) (lf 1925347) (lf 14227955796)) (node (lf 1532077) (lf 3984911095072614285324) (lf 1153060609606910172) (lf 1532077)))) (node (node (node (lf 1335431) (lf 15906349229) (lf 14966972615) (lf 3195139)) (node (lf 96216999387271) (lf 103366241173652) (lf 14967070931) (lf 12080930868)) (node (lf 14631002258) (lf 105015844192430) (lf 130307766132901) (lf 136351656640566)) (node (lf 30239724216359) (lf 127007083520135) (lf 131407344877774) (lf 15435956326))) (node (node (lf 11074117765) (lf 16040452263) (lf 62127843385361) (lf 3309863)) (node (lf 10403094675) (lf 1531963) (lf 139103053766869) (lf 15435874339)) (node (lf 270353) (lf 141300197728417) (lf 9076870068535266394310) (lf 14227767363)) (node (lf 127005338427527) (lf 128106595147913) (lf 2023651) (lf 127005338427527))) (node (node (lf 11208417415) (lf 62126769446929) (lf 14698586323) (lf 3244363)) (node (lf 12147925139) (lf 4094124085) (lf 15101321435) (lf 116559507521576)) (node (lf 303139) (lf 1613893) (lf 1117020816129425608) (lf 2064579)) (node (lf 128104984289447) (lf 1794255) (lf 2039929) (lf 128104984289447))) (node (node (lf 13490004103) (lf 3959873587) (lf 14967005383) (lf 98965710602256)) (node (lf 12282159251) (lf 35738356244535) (lf 9445746397716005126304) (lf 126455917625396)) (node (lf 55528894275589) (lf 125908377247941) (lf 62129722662957) (lf 16913170516)) (node (lf 1925295) (lf 14027432077) (lf 1153060608667254972) (lf 1925295)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 16040714383) (lf 3293443)) (node (lf 1187857) (lf 1499191) (lf 16846119067) (lf 12886237248)) (node (lf 6241345549) (lf 35738289143856) (lf 1062977070778040484) (lf 109964048269376)) (node (lf 56627600613383) (lf 15503777927) (lf 62129789829200) (lf 1925232))) (node (node (lf 7231862348606289805445) (lf 35737416622121) (lf 123709085573265) (lf 3309867)) (node (lf 12013723795) (lf 4501284810151336230938) (lf 139103053717709) (lf 1925283)) (node (lf 6509830161) (lf 9445602264933595480224) (lf 9076870068535266164902) (lf 15301640259)) (node (lf 8486322024707295297670) (lf 1044945627757707400) (lf 2056403) (lf 8486322024707295297670))) (node (node (lf 1122313) (lf 97318524493969) (lf 1744981) (lf 3318163)) (node (lf 14295408773) (lf 4094074925) (lf 53332690051153) (lf 11275165736)) (node (lf 1351843) (lf 46734143692805) (lf 1117020815994978472) (lf 13422649416)) (node (lf 128104984289417) (lf 1053962173398220994) (lf 2056315) (lf 128104984289417))) (node (node (lf 13490004101) (lf 12148170899) (lf 122059885166742) (lf 13087408144)) (node (lf 10805747849) (lf 4362592311) (lf 6913040483) (lf 16912908340)) (node (lf 99517413531813) (lf 8412634141899923931268) (lf 139104127590573) (lf 15772418144)) (node (lf 1417261) (lf 1695823) (lf 8188182590) (lf 1417261))))) (node (node (node (node (lf 548871) (lf 7315234853) (lf 7449731143) (lf 141304224751809)) (node (lf 5167521805) (lf 32988906012708) (lf 1794139) (lf 15771762704)) (node (lf 10738647176) (lf 516155) (lf 59930162274341) (lf 116560447045686)) (node (lf 125905424130181) (lf 56629748359175) (lf 62129856897103) (lf 15301697636))) (node (node (lf 2483200005) (lf 7449468967) (lf 44535523123217) (lf 3211535)) (node (lf 6493974569610265067656) (lf 279253416822489110) (lf 6241869909) (lf 13422362659)) (node (lf 2214813719) (lf 106115691421873) (lf 60480052543558) (lf 12885778496)) (node (lf 88859811120685952352403462) (lf 360328107062231048) (lf 1007699) (lf 16913465464))) (node (node (lf 4764917767) (lf 62125695672361) (lf 941365585509941392) (lf 3178821)) (node (lf 3556941843) (lf 16845889723) (lf 6510338139) (lf 2064547)) (node (lf 53330676293649) (lf 581699) (lf 136904835915977) (lf 1925187)) (node (lf 26940786647049) (lf 647235) (lf 1126035161941164210) (lf 26940786647049))) (node (node (lf 40133315338245) (lf 864788446912544936) (lf 50583239688212) (lf 3285391)) (node (lf 3691175955) (lf 106115557138605) (lf 53332488618016) (lf 105565196386356)) (node (lf 29140078370853) (lf 97926681079912863791333380) (lf 1007723) (lf 123159530176596)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 139105067180221) (lf 10994736881380318609442)))) (node (node (node (lf 1335429) (lf 12684992677) (lf 14966989007) (lf 141303889002688)) (node (lf 3154255887) (lf 32988905898004) (lf 14967087323) (lf 11274616867)) (node (lf 745499) (lf 106115691405495) (lf 59380406452260) (lf 12214689846)) (node (lf 8412490009117514285188) (lf 113812943986823) (lf 7449927759) (lf 16913301604))) (node (node (lf 11074084997) (lf 16040468655) (lf 62128917192781) (lf 3309861)) (node (lf 1543675923) (lf 1107986125593821334) (lf 6241820749) (lf 15033720928)) (node (lf 423372451980984334) (lf 141300197744801) (lf 131407277777095) (lf 16913006656)) (node (lf 127005875314855) (lf 128106595147973) (lf 679987) (lf 127005875314855))) (node (node (lf 13355786375) (lf 35737416572945) (lf 5704933395) (lf 3342663)) (node (lf 5704425477) (lf 1548349) (lf 794719) (lf 11274838056)) (node (lf 123708011454609) (lf 1630403) (lf 136904835899561) (lf 1597552)) (node (lf 26391030824968) (lf 1794253) (lf 2023655) (lf 26391030824968))) (node (node (lf 9731907719) (lf 3691421747) (lf 117112082825364) (lf 3219847)) (node (lf 12282159239) (lf 864795044787683500) (lf 1153045214564942032) (lf 116560312827956)) (node (lf 55528088969221) (lf 125908377215173) (lf 2056427) (lf 15772319828)) (node (lf 1925293) (lf 14027432133) (lf 1153060609606910140) (lf 1925293)))) (node (node (node (lf 1597575) (lf 15906218125) (lf 16040714439) (lf 3227907)) (node (lf 113809185431687) (lf 99517749035156) (lf 16846151899) (lf 12214255651)) (node (lf 14631256219) (lf 1581121) (lf 128108474179749) (lf 16912924726)) (node (lf 56628003282983) (lf 15503843527) (lf 131407344681134) (lf 136354877866086))) (node (node (lf 11074183301) (lf 12819226767) (lf 62128917192721) (lf 3162411)) (node (lf 12013707411) (lf 4228358203) (lf 123709890928845) (lf 15436374118)) (node (lf 532513) (lf 141300197630113) (lf 9076870068535266394278) (lf 14228676692)) (node (lf 127005875298439) (lf 128106595131529) (lf 2023635) (lf 127005875298439))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 14295916691) (lf 3293515)) (node (lf 14295408787) (lf 35738221977645) (lf 15101321423) (lf 123156577386536)) (node (lf 319523) (lf 46734412161093) (lf 1117020816129425576) (lf 116561655005256)) (node (lf 97318121808009) (lf 1925327) (lf 17181909238) (lf 97318121808009))) (node (node (lf 9731907717) (lf 3691405331) (lf 14161600663) (lf 100065222246416)) (node (lf 12282159239) (lf 4362592315) (lf 1153045214564843680) (lf 12080472116)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 13429734148749316948012) (lf 125359358771296)) (node (lf 1532067) (lf 14832738501) (lf 8255299647) (lf 1532067)))) (node (node (node (lf 1089541) (lf 4228259887) (lf 8781650092566125265038) (lf 3326211)) (node (lf 44533509398543) (lf 34088551858214) (lf 9224371956933029675162) (lf 548899)) (node (lf 4093911061) (lf 35738289143840) (lf 1044961022799544484) (lf 116561118134336)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 62129789829168) (lf 2064491))) (node (node (lf 1105927) (lf 62125695688745) (lf 123709085556937) (lf 3326251)) (node (lf 14161207443) (lf 12819341499) (lf 1008927827197329612) (lf 917539)) (node (lf 6510092321) (lf 1153027620231053472) (lf 9076870067985174806694) (lf 15302418532)) (node (lf 1384489) (lf 1044949476249747592) (lf 2056371) (lf 1384489))) (node (node (lf 22541129293831) (lf 106114751783057) (lf 50583239802948) (lf 3228003)) (node (lf 14295670933) (lf 11658630518499585720364) (lf 53332622934096) (lf 15771959336)) (node (lf 1368227) (lf 55530236715013) (lf 1925227) (lf 15772221512)) (node (lf 792726454291169416) (lf 1679437) (lf 1007707) (lf 792726454291169416))) (node (node (lf 11342585993) (lf 12550856883) (lf 135254830104726) (lf 109960827043856)) (node (lf 87970997764232) (lf 4362592303) (lf 106993846205060452603936802) (lf 105565330604086)) (node (lf 95119098552453) (lf 8412670170696942895236) (lf 1067481769849749676) (lf 15033303136)) (node (lf 3288703013) (lf 5436465223) (lf 8188051518) (lf 3288703013))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315365933) (lf 5302181903) (lf 141304224555201)) (node (lf 95117487743109) (lf 32988906012692) (lf 6376104027) (lf 9664593936)) (node (lf 10738630792) (lf 4228309039) (lf 59380406698052) (lf 123157516910646)) (node (lf 125906229502117) (lf 12027628456416746422278) (lf 62129856897071) (lf 15772450916))) (node (node (lf 4630683653) (lf 7449600047) (lf 62128917192783) (lf 3178789)) (node (lf 7674638256168252850312) (lf 855784546461073558) (lf 53332555767885) (lf 13423108168)) (node (lf 4228128791) (lf 106115691421857) (lf 60480052543526) (lf 15772155968)) (node (lf 96218610196615) (lf 40136872591368) (lf 1007667) (lf 96218610196615))) (node (node (lf 4765048839) (lf 35737416605713) (lf 1008921229322190992) (lf 3227973)) (node (lf 5704425491) (lf 12550824091) (lf 6510338139) (lf 98967321215016)) (node (lf 12953329809) (lf 680003) (lf 136904835915945) (lf 1597547)) (node (lf 26391030841380) (lf 12175328519692063703106) (lf 16712130791) (lf 26391030841380))) (node (node (lf 40134925950981) (lf 797232803100295312) (lf 121510330671253) (lf 3342703)) (node (lf 3691175943) (lf 139101174472885) (lf 123710025212113) (lf 12080144436)) (node (lf 55528357437477) (lf 117111747322053) (lf 1941739) (lf 125358553464916)) (node (lf 1433773) (lf 7315497029) (lf 141304224653501) (lf 1433773)))) (node (node (node (lf 1597573) (lf 11611185293) (lf 16040730831) (lf 3162371)) (node (lf 5301739535) (lf 99517816152213) (lf 16846135515) (lf 11275624488)) (node (lf 120409073868947) (lf 106115691372719) (lf 130307497681061) (lf 15772074038)) (node (lf 8412526040113556504708) (lf 15503794375) (lf 7449927727) (lf 15435915366))) (node (node (lf 13221568645) (lf 12819226791) (lf 62128917192777) (lf 3211559)) (node (lf 3422740499) (lf 1107989974220062870) (lf 123709890978005) (lf 15301640227)) (node (lf 423372451980951566) (lf 106115557105825) (lf 135805324288167) (lf 13422362691)) (node (lf 127004935774343) (lf 110514274869385) (lf 67076786634802) (lf 127004935774343))) (node (node (lf 10134610055) (lf 62126769446953) (lf 12470404363979179180050) (lf 3162443)) (node (lf 5704687637) (lf 35738222026805) (lf 778331) (lf 13087604776)) (node (lf 123158188531856) (lf 1728707) (lf 128108474212521) (lf 16644595832)) (node (lf 97318121824421) (lf 1925325) (lf 16577781943) (lf 97318121824421))) (node (node (lf 92918464454791) (lf 3959857203) (lf 990909030104334484) (lf 10939924496)) (node (lf 1237127) (lf 1135012671898730668) (lf 1013431976714698912) (lf 123157382692916)) (node (lf 29140078338053) (lf 117111478853765) (lf 1941613) (lf 14227996756)) (node (lf 1433763) (lf 14832771277) (lf 1153060609606779068) (lf 1433763)))) (node (node (node (lf 1335443) (lf 8707709976289488437388) (lf 16040845519) (lf 3252619)) (node (lf 113261375783055) (lf 846776247694688404) (lf 14967070875) (lf 12215148598)) (node (lf 119859250946194) (lf 35738221944865) (lf 130307497435301) (lf 12885450816)) (node (lf 30239321546759) (lf 13893165191) (lf 62129856946257) (lf 16913317990))) (node (node (lf 13221666949) (lf 16040583343) (lf 123709085573321) (lf 3195179)) (node (lf 14161191059) (lf 4094124083) (lf 139103322218709) (lf 1925155)) (node (lf 794657) (lf 869299194305052832) (lf 8781695141208057757862) (lf 15033172035)) (node (lf 6715398561535624495238) (lf 1044949476249747652) (lf 2023603) (lf 6715398561535624495238))) (node (node (lf 13356032135) (lf 91882494649641645491191824) (lf 1794259) (lf 3342667)) (node (lf 117110136283283) (lf 4362575925) (lf 123160269373646) (lf 125355600674856)) (node (lf 417827) (lf 55530505183301) (lf 1049465172316979368) (lf 123158724870216)) (node (lf 128104984289445) (lf 1794243) (lf 16712122600) (lf 128104984289445))) (node (node (lf 110510650499205) (lf 12282405043) (lf 14966907031) (lf 105562780467216)) (node (lf 10805764245) (lf 35738356211759) (lf 1153045214430625952) (lf 15772057652)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 13429720636300764741676) (lf 126458870415456)) (node (lf 1925307) (lf 15906480325) (lf 7449862207) (lf 1925307)))) (node (node (node (lf 1409359877) (lf 3288719375) (lf 1712209) (lf 3350935)) (node (lf 26940249612297) (lf 34088551858198) (lf 1810525) (lf 1597475)) (node (lf 6241394709) (lf 292768064666468384) (lf 1062975421309026468) (lf 123158187999296)) (node (lf 56628540137479) (lf 1646665) (lf 62129789599792) (lf 2064619))) (node (node (lf 2617319431) (lf 35737416622097) (lf 114912724066449) (lf 3178801)) (node (lf 12013756563) (lf 12685107355) (lf 1135030266232520908) (lf 1335408)) (node (lf 4362346513) (lf 1153027620096835744) (lf 136904835916005) (lf 15435874371)) (node (lf 26940786663461) (lf 1044949476249731208) (lf 1859795) (lf 26940786663461))) (node (node (lf 40133315338247) (lf 106114751766697) (lf 50583239802900) (lf 3309923)) (node (lf 117110136283269) (lf 106115557187765) (lf 53332622934048) (lf 11275206696)) (node (lf 1466531) (lf 55531042086981) (lf 893035) (lf 13422690376)) (node (lf 1044928033423917192) (lf 5436448837) (lf 1007675) (lf 1044928033423917192))) (node (node (lf 13490069641) (lf 12282388627) (lf 135254024700054) (lf 116557896908816)) (node (lf 87970997764232) (lf 4362592303) (lf 15504023779) (lf 12214362166)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 1135037413930401964) (lf 136354475212896)) (node (lf 4094042157) (lf 6376005711) (lf 7382745150) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 11879686309) (lf 7449862223) (lf 141303956119745)) (node (lf 112711552868493) (lf 29140413874196) (lf 6376087635) (lf 136349106503696)) (node (lf 1269787) (lf 516151) (lf 59380406698020) (lf 125356540198966)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 7584211023) (lf 15301738596))) (node (node (lf 4630814725) (lf 11879702695) (lf 53331750395977) (lf 3195173)) (node (lf 7674638256168252833928) (lf 1107989974220161190) (lf 6510321749) (lf 14227767331)) (node (lf 6375612439) (lf 106115691323553) (lf 56631426072614) (lf 12885819456)) (node (lf 127005338443943) (lf 43985364631560) (lf 811091) (lf 127005338443943))) (node (node (lf 10134560903) (lf 62126769446957) (lf 1728595) (lf 3211591)) (node (lf 46732801122323) (lf 16845856923) (lf 6510338127) (lf 100066832859176)) (node (lf 15100813457) (lf 811075) (lf 128108608430249) (lf 1925315)) (node (lf 22542538801160) (lf 1695949) (lf 2040055) (lf 22542538801160))) (node (node (lf 40134926016521) (lf 864788446912544912) (lf 120960574963908) (lf 3252619)) (node (lf 12282159251) (lf 139101174472877) (lf 123710025212065) (lf 13087703092)) (node (lf 29139809902597) (lf 125907840344261) (lf 1958123) (lf 126458065109076)) (node (lf 1417379) (lf 7315628109) (lf 141304224522429) (lf 1417379)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 14027448463) (lf 3187075)) (node (lf 9961593105863934074886) (lf 103366241173668) (lf 14832853147) (lf 12080021539)) (node (lf 12483518610) (lf 105565935583406) (lf 130307766132933) (lf 12214730806)) (node (lf 1368103) (lf 13490512007) (lf 110620845065368920025317422) (lf 15772467302))) (node (node (lf 10000375941) (lf 11745419407) (lf 53331750363153) (lf 3227943)) (node (lf 10134659219) (lf 9076653868811560468630) (lf 139103322218715) (lf 15302156388)) (node (lf 1318945) (lf 141300197728433) (lf 128108608413863) (lf 13423370312)) (node (lf 127005875364007) (lf 114912455614601) (lf 2056439) (lf 127005875364007))) (node (node (lf 11208351879) (lf 62125695639569) (lf 1745107) (lf 3195211)) (node (lf 46732801122309) (lf 4362575931) (lf 778319) (lf 109962437656616)) (node (lf 1335331) (lf 1859779) (lf 136904835670185) (lf 2064451)) (node (lf 92919941079177) (lf 1695939) (lf 2023607) (lf 92919941079177))) (node (node (lf 11342520455) (lf 3557187603) (lf 120960574849172) (lf 92368640737296)) (node (lf 1499287) (lf 1564735) (lf 1153045214564941984) (lf 125356405981236)) (node (lf 55528894341157) (lf 125907571875973) (lf 62129722662989) (lf 136353669906516)) (node (lf 1532079) (lf 15906513101) (lf 1139548160517701820) (lf 1532079)))) (node (node (node (lf 1597587) (lf 1433647) (lf 14966972559) (lf 3260675)) (node (lf 113261375774854) (lf 103366241058964) (lf 14698569883) (lf 12885426211)) (node (lf 2214813717) (lf 292768064666468384) (lf 1062977070778040516) (lf 13087801408)) (node (lf 56628540153895) (lf 127007486173319) (lf 62129856716849) (lf 917611))) (node (node (lf 13221798021) (lf 1450033) (lf 114912858284177) (lf 3244331)) (node (lf 10403111059) (lf 8254906427) (lf 139103322218701) (lf 1335403)) (node (lf 4362346513) (lf 1153027620231151776) (lf 9076843046387410583718) (lf 15033983072)) (node (lf 8486285992611741450374) (lf 936859236700815496) (lf 2056419) (lf 8486285992611741450374))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 1728659) (lf 3277139)) (node (lf 12147925125) (lf 4362575917) (lf 1843297) (lf 126455112319016)) (node (lf 811043) (lf 55531042054213) (lf 1117020816129196200) (lf 126457259802696)) (node (lf 128104447385737) (lf 1925339) (lf 17181909224) (lf 128104447385737))) (node (node (lf 11342520453) (lf 12550840499) (lf 135254830104774) (lf 9664225296)) (node (lf 10805764233) (lf 4362592311) (lf 1859683) (lf 12080513076)) (node (lf 88255274414894044026257412) (lf 7822338331541218279556) (lf 139104127590605) (lf 15033262176)) (node (lf 1053944579064430754) (lf 15906480269) (lf 8188182622) (lf 1053944579064430754)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 53331750412361) (lf 3211529)) (node (lf 2951623176328392572936) (lf 30239925518358) (lf 53332555817045) (lf 1335363)) (node (lf 6241624097) (lf 35738289045536) (lf 1062977070777794724) (lf 125357211287616)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 62129655382064) (lf 16643981424))) (node (node (lf 4764803079) (lf 62126769446959) (lf 123709085556881) (lf 3211569)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 1135028616763703500) (lf 16644333688)) (node (lf 6509830161) (lf 1597507) (lf 128108608659657) (lf 15436636262)) (node (lf 22542605918217) (lf 647245) (lf 1859763) (lf 22542605918217))) (node (node (lf 40134925950983) (lf 106114751766673) (lf 46734747664404) (lf 3309933)) (node (lf 954862087049461892) (lf 139101174472891) (lf 436900847076114464) (lf 16912810024)) (node (lf 1859747) (lf 55531042021381) (lf 909419) (lf 136352864600136)) (node (lf 1044931881915957384) (lf 6241787981) (lf 16980599003) (lf 1044931881915957384))) (node (node (lf 13490266249) (lf 6863008549520194945170) (lf 135254830006422) (lf 123154966773776)) (node (lf 10738647188) (lf 532543) (lf 1876069) (lf 13087719478)) (node (lf 99517145063557) (lf 1630279) (lf 1957999) (lf 16913268832)) (node (lf 7315267629) (lf 7449747535) (lf 67077592039486) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4cc3d2c2f70635 0xa942da82ac8f4f 0xab613a82a8854b 0xa6a3d4c5a30bf5) (w 0x5d40f183050322 0x183c30a86250c6e 0x1eae002860d0c26 0x1eb62da85bf0a65)) (q (w 0x43a3d7c5810bf1 0x169414e47b18162 0xa723dac5fb0f67 0x16cc23f47b784d6) (w 0x134c1c4847988f2 0x1ee61b6846a88ff 0x180438e47bb81ba 0x181c39547bd8c06))) (q (q (w 0x17a23dec7bd0efe 0x36c23447bf8b5e 0x1f0e1c780568f83 0x14da3e2c5a70a11) (w 0xe3423e47c7871a 0x1f2e00e82868f93 0x11e23e6c36508cd 0xbe42fd47cf871e)) (q (w 0x1f4e2da82908fa3 0xa1a3eac25d03ed 0xd9423747d784d6 0x1f6617c831e86cb) (w 0x1f6e36880db0d89 0x194a3eec5c90ba9 0x78c1e286390cb2 0x1f862e385d28fbf)))) (q (q (q (w 0x1f8e06a82790521 0x623f2c54f0ba9 0xbbc15447e7871e 0x1fae17285ec8fd3) (w 0x18ee0f1861d0c75 0x17523f6c7a908bd 0x113c23447ef8b8e 0x1fce13e82a88fe3)) (q (w 0x17f23fac5e103ed 0xfac1dd47f78b02 0x81c0fb47f98772 0x1afc3a680188ff7) (w 0x1f9e1a587e68e9b 0x1ff63b181490e35 0x14223ffc5c108f9 0x524355480189f2))) (q (q (w 0x201627485ec9007 0x201e0ac815b03b9 0x1f3a404c56d0be1 0x176c2fd47cf89a2) (w 0x16cc2e082aa9017 0x203e2d285fa901b 0x117a408c5df0935 0x18e40f148138b56)) (q (w 0x20562bf85fc8c73 0x1a5440bc5cf0555 0xa1240cc15b02ba 0x1f407e481b84d6) (w 0x207e02c8104903b 0xa6a410c07d0205 0x89c19a482385f2 0x9ac4114825845a))))) (q (q (q (q (w 0x20a60608100904f 0xa12415c36b0a35 0x17142ea482d8b56 0xd441d0482f8a5e) (w 0x20ce2d287d09063 0xbfc18f48359046 0x184a41cc13b106f 0x1431b883b8cce)) (q (w 0xb8417481f6907b 0x1441d8650907f 0x9ac141483b878a 0x210e33386509083) (w 0x138a422c2750525 0x15dc28b4847894e 0x212e2bb85189093 0xa6a426c5a90535))) (q (q (w 0x50418f484f84d6 0x214e0b4850890a3 0xbfc42ac4cb0bf5 0x186e30e861a90af) (w 0x141230ec279017d 0x216e22d88598b4e 0x71242ec14109b9 0x9ec0fb485f82d2)) (q (w 0x218e2ef85c290c3 0x219625380cd08b9 0x1c62433c161050d 0x116a434c71f06ae) (w 0x184c002486b86ae 0x16ac22e46138c2a 0xd5c1d24615850e 0x1ba41ab86ee90db)))) (q (q (q (w 0x1c1c1ab870090df 0x6bc43082a890e3 0xdc1bd486182b6 0x21d613a828e90e7) (w 0x218413d82c30b85 0x21de0d7815b03ee 0xe9a43cc1a703ed 0x20f40f1487b885a)) (q (w 0x21f60c28874907b 0x78a43fc42d0741 0x168428246378c6e 0x194632883c49103) (w 0x138a441c2dd03ed 0xd5c1d04885885a 0x22262538462910f 0xa42445c4a71109))) (q (q (w 0x13043f6420b8416 0x9fe05e827e8fdb 0x19ea446c4a709b5 0x1462447c42d0866) (w 0x129c26e48918af2 0x183c30680049127 0x183e253845c8c1b 0x11b244ac3750a35)) (q (w 0x130423d446d897a 0x226613e85c2912f 0x3fa445c1411115 0x4d426e489b825e) (w 0x227e227847a913b 0x220a450c07f0209 0x7bc176488385c6 0xfd428c42ed83ca)))))) (q (q (q (q (q (w 0x113c23548a38a36 0xa1c2d48506914b 0x8be1178096914f 0x22a62f58511051d) (w 0x17ac2dd8207051d 0x16042fb48ab8412 0x42408587de915b 0x7940f4830e915f)) (q (w 0x22ce26984769163 0x22d622a84d108ed 0x173c078845708f9 0xd5c3e2845e916f) (w 0xb943ce88829173 0x22f61a8851c9177 0xa3a45fc86908bd 0x23060f482770316))) (q (q (w 0x230e02980550555 0x1f7a462c4130b25 0x1752463c58b0b1a 0x8b40db48c98a86) (w 0x170440682a91197 0x233e0248102919b 0xaac15488c31195 0xa4a465c0ef08fa)) (q (w 0x234606b81050056 0x148a469c4f90a4d 0x16042cd48d58b02 0x13c60a584f091af) (w 0x13d246cc5a10a45 0x17aa46dc4b70876 0x3bc40c48dd8ada 0x22ba465c8cb11bf)))) (q (q (q (w 0x14bc155408b8116 0xa407f48e188fa 0x127423748e38206 0x239e29e85d491cb) (w 0x10c41d448e98b8a 0x89c19d48eb80ce 0x23be18581f691db 0x23c6014802b052d)) (q (w 0x23ce3b685810ecd 0x1fea47ac5810a49 0x12c29b47fb8452 0xa5c13b87fa91ef) (w 0x11aa47cc33d0522 0x16fc14748fb81b6 0x23fe2e5853a91fb 0x13d247dc44f11f5))) (q (q (w 0xfdc044490187de 0x186e30d800487ef 0x23fa481c4d108f1 0x19c1d4490589fa) (w 0x24260d982aa920f 0xa4a485c2bb061d 0x8c4153490d830e 0xab411682aa921f)) (q (w 0x13e4292491184ea 0x24562e682ac9227 0x242e15689111215 0xa4a48bc3910775) (w 0xbbc152420b8416 0x89c1524919831e 0x9d448582909237 0x247e10785f0923b))))) (q (q (q (q (w 0xa4c235836b0315 0x19f4127876c9243 0x12402780a29247 0x249e14c88de924b) (w 0x7da494c4b508d1 0xcea495c2e705be 0x14ea48dc30d1236 0xb4235492d8afe)) (q (w 0xf144218644925f 0x16dc28e464586c6 0x15942f548438bd2 0xcdc14888f90b76) (w 0xd5c3c548f985ca 0x8340c549318ec2 0x13c11740318062 0xc60ac8030809f))) (q (q (w 0xe6a106c5670b21 0xd241be422f8696 0xdde1a4837686fb 0xdea1bcc34906f1) (w 0x56c0da437b8692 0x6e60ad81b8836b 0x164a0dbc15b036d 0x15942bd439b8ace)) (q (w 0x15f62b2857c8af7 0x6220c5c1590315 0x5640c6418982b2 0x16461a48872831b) (w 0x1fea13fc2c504fd 0x159c462459382b2 0x15d62ae85748ff7 0x67a2b9c55d0ae5)))) (q (q (q (w 0x54c0d1419f82a6 0x6860a981a08347 0xd8a226c3450899 0xd0c1c243638682) (w 0xe1e1a18386870b 0xd820b9c15102e5 0x157c2c743618682 0x13ee2b084fa8b1f)) (q (w 0x5da0bac15102e9 0x1714464417782a2 0xba617488aa90e7 0x2302430c5cd10c1) (w 0x16cc46648ab83e6 0x23162af88c69183 0x232a43bc5cd10ed 0x5443d548c78532))) (q (q (w 0x186630c80048f57 0x12308c6110009 0x18cc0f140058c2e 0x78e31a81e28c2f) (w 0xf12319c64d0789 0x194c1e246358c9e 0xf1632a83c48c9b 0x13ea226c6570899)) (q (w 0x197427d464f8cb6 0x185e334861689f7 0x189a319c6690c65 0x19ac30846278cd6) (w 0x78e33581e28c23 0x18a231ac66b0c69 0x199c31746298cce 0x192633386488c5f))))))) (q (q (q (q (q (q (w 0x12327c6670c9d 0x196431040058cc6 0x186632c86188c43 0x62326c6590c99) (w 0xf3c00c46538e8e 0xd361a68018879f 0x621a4c3490031 0x1d1400c46558d3a)) (q (w 0xcfe19f80188caf 0x621a5c34b0031 0xf2400c434f869e 0xf561ea80188793) (w 0x6232cc6cd0031 0x1cbc00c465b8e76 0x198e39980188cbb 0x62333c7170031))) (q (q (w 0x1d2c00c46698ea2 0x1a7637f80188cd7 0x62366c73f0031 0x1b9c00c46ff8e6e) (w 0x6633c80188dcf 0xf6200bc01707b1 0x341ec46798d42 0x4e00983d8801b)) (q (w 0x194a1ecc6b90cf1 0x57413f46538d72 0x19560a7865484ff 0xcfa32bc6b70cad) (w 0x57c1a7433f8d3e 0x13ee0ab84fa869f 0x1962327c1570c9d 0x1abc32d46598d1a)))) (q (q (q (w 0x1976352865c8cb7 0x199a331c6a90cc5 0x1b0c33446678d32 0x19ae35e866a8cd3) (w 0x1b3233cc6950d39 0x1aac37f469d8d66 0x1b3634886e68d43 0xa9200cc66d0031)) (q (w 0x173c463466d90c2 0x1bfe0b488a68dcf 0x59c137826d1079 0x62a38bc28b050a) (w 0x1cbe149820b0056 0x1cce07580e70691 0x1cde0d585cd0a6d 0x1cee2bd82110bd9))) (q (q (w 0xa4a133c22904cd 0xbfc18d473f84f2 0x1d1e16a83208e8b 0x19623a5c0cd08bd) (w 0x1d123a8c0d301b2 0x1604378486185aa 0x94418f48a78dee 0x23260bf8292918f)) (q (w 0x232e40681a90699 0x119c1fa873b0bd1 0x4a4045812c919b 0x167a045c12d011a) (w 0x6ac299408d8862 0x96c12f88ee8253 0xcea096c33d066e 0x24ac12d88ef861a))))) (q (q (q (q (w 0x127426e412d825a 0x3cc49282aa9267 0x9a414e49358b9e 0x8a411980a2926f) (w 0x24ee019828e9273 0x7dc455c8ab04ee 0xcf419b82e90452 0x112441d493d91f2)) (q (w 0x10b41d4483b8896 0x25060b08508927f 0x116c06085a7052e 0x1304240494388c6) (w 0x204e4098284928b 0x17c42f682090fe9 0x64c0cc883c8feb 0x24f6172893c928f))) (q (q (w 0x22ae13b88ab0521 0x252612f825b03ed 0x13e42c081970a49 0x2536261880a9297) (w 0x17f24a7c5b908f9 0x65c48949518b2e 0x131626284dc92a7 0x25562ae855f0b35)) (q (w 0x15d24abc38d0a75 0x117a32fc64d0cbe 0x127c22d49598182 0x257624f84c492b7) (w 0x17b24afc7a908b9 0x128426249618bc2 0x81e103818a898b 0x17644b1c4c10bf5)))) (q (q (q (w 0x65c293496588f6 0x25a626585fc92cf 0xe2c1db496b860e 0x130407087b48717) (w 0x1f324b6c47708fa 0x13e446a496f8972 0x4c00b866691ab 0x169414d4971801a)) (q (w 0x129c21584e292e7 0x25de18185fa92eb 0x25e610d821f0bf1 0x25ee1a2834108b5) (w 0x25f610d821f0bf9 0x86c10c897312f1 0x95430b863c92ff 0x172c1c6847684ab))) (q (q (w 0x15ce0ff85728c7b 0x141a4c0c2750521 0x16a429349838ac2 0x261e10d829a930b) (w 0x26260a98151038d 0x244a021c0430a4d 0x141a4c5c21f0432 0x101c291498d89f2)) (q (w 0x263e1728980880f 0xa72021c0410085 0x13e428249918b52 0x265620f86509327) (w 0xe9a4cbc2e510e9 0x18ec3304999870e 0x17da2b9c55d0ae6 0x17ea4cdc5630abe)))))) (q (q (q (q (q (w 0x267e179899d8bba 0x14c24d0c3e70a09 0x13e402149a3871a 0x260e2ae8982934b) (w 0x13724d3c0370691 0x4c32d49a98996 0x1f224d5c00d002e 0x173c15649ad889e)) (q (w 0xb9436188ba935f 0x26ce17785fa9363 0x11e24d3c159134d 0x130423c49b581c2) (w 0x25c24dcc0e1136f 0xdfc4db49718e4a 0xc7a4dec0e11377 0x17742fc42fb85f6))) (q (q (w 0x11ac1f984bc937f 0x270e00b834a9383 0x19422c7c6650b1d 0x18e2332c3870c92) (w 0x24824e2c2390482 0x1eec13c80d50416 0xe3c079847c9243 0x112422d49c78b9e)) (q (w 0x20ce419829c9393 0x18f24e5c197038d 0xdfc23c463d889e 0x13524e7c0e1139b) (w 0xe341dd49d1878e 0x11ac1f9837893a7 0x2406a89d588d2 0x27661a883a493af)))) (q (q (q (w 0x19324edc00d06f1 0x19424eec4c70986 0x256a4efc4c70986 0x10bc270495b8892) (w 0x5740ac828e93c3 0x2796323838693c7 0x279e24085bd0a6d 0x270e1c4838f1385)) (q (w 0x1e6400b80130cd5 0x27ae22787ba93d3 0xee24f6c38d08f1 0xf624f7c7f906fa) (w 0xd3c1a5815d10c6 0x20ce17c883293e3 0x14dc29882310369 0xeec3fc844493e7))) (q (q (w 0x27de20583ba93eb 0x27e61dd802d0769 0x25a24fdc37d0769 0x2064460496985fe) (w 0xa4240cc29908e6 0x10f41db48c19276 0x11e203ac07506d2 0xd3249dc38f01e6)) (q (w 0xbfc2fe49fd88ae 0x2806206839a93ff 0xc7a11ec23d05f5 0xe0420342fb9316) (w 0x262e4bd8730880f 0xe12501c3f506f1 0x66c14d4a05808a 0xa7a504c2f5140f))))) (q (q (q (q (w 0x5841494a0b833a 0xd041d0872c941b 0x80c0b94a0f8686 0x14ac209822e82e7) (w 0x28460a088928a57 0x174a509c43509e5 0x35c0824a158c02 0x23e250cc079142f)) (q (w 0x139c40248f98c0a 0x20162e48a1489cf 0x40c06f800f0101 0x242250dc8e301fe) (w 0x3bc07f49098b9a 0x45615e8114943b 0x134c50fc04b045d 0x23da510c47b08fa))) (q (q (w 0x24b42fe48f78092 0x289602481009447 0x15b42824a278556 0x28ae077847a9453) (w 0x412516c42d09c1 0x180c2e94a2f80e6 0x3bc406847c9463 0x28d6038834c9467)) (q (w 0x8ba2a4c5490ba9 0x28e623d8a378822 0x28ee2e3845708fa 0xbfc51ec4cb0fed) (w 0x29060398100947f 0x1ac521c0ed0205 0xdc289818a948b 0x3fc0238104948f)))) (q (q (q (w 0x183432183629493 0x1836105818a86c7 0x15e42f74a4b8526 0x14c44178532949b) (w 0x294627e8518949f 0x11f2487c235121d 0x179c3f84a53889e 0x13f45274a558fc2)) (q (w 0x1f82527c5c50a7a 0x161c2fb46038c06 0x2966227846694af 0x119a52dc3570a11) (w 0x52c0964a5d86d6 0x297e0798a52825b 0x118a42cc85908bd 0x55414d4a6186ae))) (q (q (w 0x18143a74a6382a6 0xa72533c4ef14cb 0xd42344a6985f2 0x13f41174a6b88ce) (w 0xa4413c89a694db 0xd0c1d24a6f852e 0x117c3984a718682 0x29d6058833e94e7)) (q (w 0xd0c1d0842d0e91 0x29ac53a4a778682 0x36453a4a7988d2 0x29e4432873094eb) (w 0x29ee2478497068a 0x83c19f81870af5 0x83e148829704f2 0x83c06880d7067d)))))))) (q (q (q (q (q (q (q (w 0x29ec37282e50bde 0x1d3c24784990796 0xd041a2845e841f 0x1b9453ec0cd14f7) (w 0x5245334a7f8e62 0x1254247820f0e6a 0xd041a1887e841f 0x262e253898a90ff)) (q (w 0x125c53c8a678e62 0x5043d24a81891e 0x1e92542c2d51507 0x2a1e2f787a58596) (w 0x2a261a383410a09 0x60c37280d70529 0xb14086833f05aa 0x2f40c08294821b))) (q (q (w 0xb5408786e50162 0x10742208a0e858b 0x1b2c08682c49517 0xbe418f831b049a) (w 0x15b454487390f4a 0x1d242478499150e 0x2a2c276410d8e9e 0x123c24a813d0cee)) (q (w 0x2a0439a810d025e 0x43610787150dfa 0x78a107c181052d 0x26c0478623059e) (w 0x1d0434d83c309c2 0x87418d81fd0006 0xbdc18f81070256 0x1c5439a84cb0276)))) (q (q (q (w 0x113c53c408f8dfa 0x148c2c087488137 0xd0c2e5873d020f 0x1641d2421d868e) (w 0x44405b80fd058b 0xf0e39683410686 0x2dc3a784e708f5 0x44c08882bd058e)) (q (w 0x1d22163c21d0786 0x115c08843c3918e 0xd041a28959058e 0x268a04dc09b0e62) (w 0x4dc41b42c78b96 0x19dc311c24b0933 0x3f403f807d0d96 0x26c08880b1016e))) (q (q (w 0x19dc17b83c28137 0x26e04d812f028e 0xb161a083430589 0x1c521e1c74b0dc9) (w 0x43437e808f0136 0x1a6e0e685328137 0x1d0600b800d067d 0x1cc43a5c49d12f5)) (q (w 0x29e625a874e8f4b 0x23c04d874b0e62 0x26e0668284811f 0x5840c385090e71) (w 0xd0419f8115052e 0x44a08aca75068e 0x45405e8291057a 0x26a439a40bd94ea))))) (q (q (q (q (w 0x127407f812f0292 0x1e9453a8111016e 0x11f208ac10d011e 0xd04429474b8b96) (w 0x129c39a47a5868e 0x2a1e05b81109503 0xd0c1d280590202 0x402545ca750682)) (q (w 0x2dc3658a8d80fe 0xdb439c833f0f4a 0x1b94545872d06d6 0x2f653a846f017a) (w 0x1cc40a4898b0e69 0x29d654380fe9317 0x259a3e4c5cb0f91 0x29d2543c3470686))) (q (q (w 0x43408a80bd1316 0x2f43988959011e 0x4540868341068a 0xfac2058740811f) (w 0x52427a84ef08de 0xdac23540bd8e86 0x4564fc89fa821b 0x16b24fdc5770bdd)) (q (w 0x29d61a383450bb2 0x11f2545c43909e5 0x3fa547c47b0822 0x171c23d4a918292) (w 0x26e16a809a9527 0x9ac2d64a9584d6 0x1fc254bc347068a 0x1ec07d4a998972)))) (q (q (q (w 0x11a41f9846a9537 0x27064e08468953b 0x2a1e39e8a870d95 0x11ea54fc24b063d) (w 0x442029c47700a6 0x2a8e24a8aa1801e 0x11e2552c4a710d5 0xe5423c4aa781da)) (q (w 0x171c22780529553 0xd1c1a181069557 0x6c420a839a820f 0x4a0d8c5370a62) (w 0x11540094aad8816 0x1fe423e84790816 0x12402885c70776 0x2ac61bb851a955f))) (q (q (w 0x43a559c05108f9 0x1bc0ef4ab5857a 0x25be227896e956f 0x3f24bdc4a712f5) (w 0x2ae61a0834512b2 0x19da55dc3070539 0xfd45564abd885e 0x2ab62f484f509de)) (q (w 0x2afe2d785b900a5 0x14a480c9010be1 0x2a8c5508497043a 0xd9c1db408f811e) (w 0x115c05f421d8876 0x125e07480d104f2 0x1f3e23f87cf0025 0x1c52550c237106d)))))) (q (q (q (q (q (w 0x4c3a04aa38292 0x3b455447418e86 0x1f3a560c4d31553 0x1c4076838f043a) (w 0x14fc2a68a86843b 0x2a1e06080fc8f9f 0x15f2561c7430439 0x1f3c28f4ac58426)) (q (w 0x1f3c1de4ac5958a 0x1bf2564c435158f 0x12bc24d4acb8f9e 0xe428d8ac50b6e) (w 0x134419f80d7030e 0x1d04047849708aa 0x2b2c37e8ac31592 0xe421d8ac68073))) (q (q (w 0x125c19f40398dfa 0x23c01c836f158b 0x114c08640399586 0xe403c8ac4958f) (w 0x1d3a01cc08f1586 0x2042047c44f1252 0x36c047481189a2 0x23c53d8730811f)) (q (w 0x4cc18f408f8182 0x231a561c2f714f7 0x51c38a867705ee 0xcfa562c12f0292) (w 0x41403880790e7e 0xd1c1a0850902c2 0x1ce43a486fd158a 0x41201cc08f0072)))) (q (q (q (w 0x10c402c8677028e 0xd041a18a0f074a 0xe601c87490e5a 0x23e06080db14e5) (w 0xe61a083450072 0x134c3a04a7394fe 0xbe418c4a7f89a2 0x52455680bc958b)) (q (w 0x304237892908a2 0x1d3c2f682cb050a 0x2f62ec826b0e86 0x2ab638a82d50f4d) (w 0x2a8a05eca97017a 0x2ab254bc12f10c2 0x1b9453980bd14ca 0x29cc53c86fd0072))) (q (q (w 0x119c2dc85e88073 0xeda05ec3eb07de 0x5242794a6580f2 0x29e61358a6894e7) (w 0x2a8e12884310b39 0xcfa556c2110af9 0x15142ea4ac981a6 0x2b2e126859c8a8b)) (q (w 0x1f22083c1070e79 0x2abc29b4acd88ae 0x150c1c685c713e6 0x2b3e2a787ee955f) (w 0x1cba564c0d91591 0xc1c4b64ad180fe 0xd0c46a873d0b96 0x21fc39683890dfa))))) (q (q (q (q (w 0xee24b6c0390e6a 0x34c1e780710f9e 0x1ce41b5810d01b2 0x21fc396838912da) (w 0xe439a86fd0d3e 0x5043a347cf889e 0x1d043e7874892db 0xc6a3e7c4b90962)) (q (w 0x102c1db4ad38282 0x2b56076847900e2 0x3f256bc071079d 0x1f3c3a74ad980e2) (w 0x1bc03b833e8f9f 0x122c117847695b7 0x2b7654e84bd07a2 0x12743e7845b0e61))) (q (q (w 0x2a223e7c341068a 0x1fc43984a898ada 0xb2c40d80c110ca 0x1f3c01c8735068a) (w 0x29d43e785ef0dfa 0x2a2437e874f04d6 0xe44bd87348dfb 0x29d606d87f092f7)) (q (w 0x1ce437e86e514ce 0x1bf63e780390e6a 0x29624bdc97b0e61 0x1cb44bd8a8986d6) (w 0xe439a874910fe 0xee201cc7cf0dfa 0x270c3a088b715ae 0x1bf601c87430d3e)))) (q (q (q (w 0x34c39884a708c1 0x1cd413e80bf0182 0x271c24a8a7f067e 0xd1437e845508f6) (w 0xe407785cf0682 0x1bf61e589d088c3 0xe407785cf08f6 0x25ee17782ae8f9f)) (q (w 0xe3c19f84570f9d 0x11841de83b90876 0x115c3e486e688c3 0x1fc038833f04fa) (w 0x118601c80ef08c2 0x29fc3e7c45508f5 0xe42e7843b0e82 0x364444873093a3))) (q (q (w 0x274439a81010182 0x1e41de83b90812 0xe4077834108c2 0xcfc0c383c288c3) (w 0x115c1ca851b0e62 0x11ec23c85bd089e 0x173c0778341068a 0x29dc39a43958072)) (q (w 0x1184396839514fe 0xf0e0978892872b 0x119c39848899572 0x29fc24587351112) (w 0x1d0422a847b0982 0xe42e780ef072a 0x119c25c874e872b 0x20a422f4889889e))))))) (q (q (q (q (q (q (w 0x1cc41a0834513a3 0xe407783951112 0xaac0d58a20872b 0x173c56d827d08ae) (w 0xe5253bc03901de 0xb16230872d058a 0x23e1a08345011d 0x2b1a1cac1ab03b9)) (q (w 0x1c4081446181a6 0x289a55cc0eb14ff 0x1644e84a2781d6 0x3bc1a0834514e2) (w 0x10443a049d18072 0x119c23e847b0916 0x3bc2e7844f1112 0x274439848898072))) (q (q (w 0x14fc08348899112 0x41e16288890e5a 0x167a162c0ef0071 0x2a1a444c5ef0ada) (w 0x274633b845f028e 0x188603486210c61 0x1352543c7a50d95 0x10442338ac78916)) (q (w 0x135c227847b08fa 0x299c01c80ef0b9e 0x1ce403f8a8695af 0x2a5c39a4a87820e) (w 0x2a1c53b4adf95ae 0x1e943658adf0206 0x1cd407781070e72 0x119a3d2c03915ae)))) (q (q (q (w 0x6ac1554a77896a 0x2b5e06d8292950f 0xd040478a0d0a11 0x9d40838739068e) (w 0x23e01c87a50dca 0x4044d383ad116d 0x41e07785cf144e 0x2ae40c581491161)) (q (w 0x3444d3821d0352 0x23c3a18037020e 0x9d42e782ab055a 0xa3a1d6c03901de) (w 0x9d455c81491216 0x40239cc0ef0b9e 0x40a3d2c02d006a 0xe407786e5152e))) (q (q (w 0x1240258a329217 0x173c44f4a0d8b9e 0x21860998860944f 0x1b9406d85cf1239) (w 0x2b7e189803910c2 0x1d024c7c0db131d 0x11a454e84110962 0x173c227847b08fa)) (q (w 0x1cd23a0c74f0072 0x1cb45078145157a 0x28341c781031216 0x113c23e87411592) (w 0x2b7c38a898f0b9e 0xe407780390e9e 0x9ec11a81f68e83 0x6ac0be82ab054a))))) (q (q (q (q (w 0x5f601c87430d3e 0x30426c83c301f5 0x16422f845b141e 0x1cc41a0834514e2) (w 0x41a26cc72d0e82 0x117c06087c90b82 0x23c01c8341068a 0x1ccc26c87410e62)) (q (w 0x41e047869f0072 0x29c402c806713a1 0x1d043988341068a 0x6cc45b833e9217) (w 0x242c396838d0a6e 0x1a7c01c87330b9a 0x13f40838735011e 0x224422b8876820f))) (q (q (w 0x1d3c01c84fd0e86 0xe3429b81b3067e 0x23c34f873309fa 0x21de01c85cd020e) (w 0x21dc1bb884b0e9d 0x41c04784fd0e82 0x9f456d81dc820f 0x6ac29982ab02fa)) (q (w 0x1a7c39981070d96 0x13f401c85cd011e 0x5f64858734820f 0x1b2c1b7890b0e59) (w 0x41c0168037072a 0x1cd21cac039011e 0x41c1b7839509b2 0x41e01c80ef011e)))) (q (q (q (w 0x19dc090824b062d 0x1c54540812f028e 0x3fc152898b05de 0x116c29380c1031e) (w 0xd141a182c508be 0x1cc401c83470682 0x1d0453343178e82 0x6040688292872b)) (q (w 0x19de03f810289b3 0x1cc41a0834512b1 0x2a5c07f48778e82 0x9f426c86e510ee) (w 0xe434f8733067e 0x1cf418b86cb011e 0x21de1ca8735020e 0xdc0ee818f0a4d))) (q (q (w 0x23c1a38343005a 0x41c39e83170d96 0xc7c09781029217 0x8dc2c9830b0e2a) (w 0xa940ee81df05de 0x1ccc43b81a900de 0x1cf418b86cb1216 0xe43a1869f020e)) (q (w 0x10c43104107811e 0x149c5078585033e 0x1cb439e8a710a46 0x6ec2a685410e92) (w 0xd1c00180010686 0x608380390532 0x1cb443f82c502f9 0xc5c39e87490a7e)))))) (q (q (q (q (q (w 0x608380010d96 0x1ce2001cad10201 0xc068833f075a 0xe5439a82c50f4a) (w 0xe413a808f0002 0x1d0453e87308007 0xe00186e5020f 0xd408388450dc9)) (q (w 0x4001837b0b22 0x63a0808f0072 0x198a001c62f0345 0x1dac009800d002e) (w 0x34406b8662811f 0x11ec1cc89fc820f 0xe6a0bec5cb08f2 0x9dc14741a38456))) (q (q (w 0x95c3ea422b8302 0xc5e2e682a6858b 0xcfe01a846506f9 0xf121bdc5cb0a65) (w 0x26b21cac3e7090a 0xc143ef43ad8b96 0xdc0c445918602 0x12bc22a88108c43)) (q (w 0x10d421d80128e2b 0x84415d81f68e5b 0x27a239ac5ed0bd2 0x76a39cc799001a) (w 0x138239ec0330052 0x11e23a0c42f0272 0x12cc3e647d581de 0x21de126831e9023)))) (q (q (q (w 0x243243fc0e70ca9 0x3bc23e490b81ae 0x23d647a86b092b3 0xc6a06ec0dd1191) (w 0x54452d498b8266 0x151c47a498f82ae 0x55c0a9898f0d46 0x263e2658a2c8d47)) (q (w 0x1aec0ab815311e9 0x21fe075887e91eb 0x9d443f80d71191 0x7dc185891c90ff) (w 0x1ad40a7884502f2 0x173c43f82ad1222 0x34406b8654829f 0xaac0d4814f108b))) (q (q (w 0x53e13a85cf10fe 0x227243fc4a71139 0x26b625388c98996 0x274629285810d75) (w 0x23d24f4c15302ae 0x9d415588450366 0x54c0e380590202 0x53e0a7868b02a2)) (q (w 0x53c2e689d10d61 0x53e077815302ae 0x1f820abca0d0205 0x12d453a48458c02) (w 0x5540a9829e93a3 0x15ec2f549fd8d26 0x5c32a4a0f896e 0x432533c00d0026))))) (q (q (q (q (w 0xb2c2f74a71889e 0x268a540c56d14fb 0xc1c53149a389fa 0x53e0a78a638d26) (w 0x228254bc3f506ed 0x248255ec14901b6 0xb74115492188a6 0x2b4616a82829593)) (q (w 0xa1a404c2cb1011 0x5541434adb819a 0x2b7e0a7868f02a2 0x1382570c40b09e9) (w 0x8242bd4ae3883a 0x10440d5822e8413 0x2b9e03b810495cb 0x27f607080ef13f9))) (q (q (w 0x2b3235ac6b514cd 0xc341cd4a6781d2 0xaac15283930f5a 0x3bc2e781ab1466) (w 0x1ee622787b88f5b 0x2402566c03706ed 0x115c4654901896e 0x2ba64e685269197)) (q (w 0x23d2575c44f1251 0x3bc54747ad8f5a 0x11a454e84b10d6a 0xa9235ac44f0b9e) (w 0x2b7a47ac1030656 0x1ac235ac6b50182 0x1a8c4f486ad0a82 0x1b0435d86b50d4e)))) (q (q (q (w 0xaaa351ca630f5a 0x22dc13e847b15ca 0x1fc03b865508ae 0x1a4c2e78101141a) (w 0x5540a989fd1046 0x2b7c06086a30d2e 0x1644fe810082a7 0x1a2c14380c11312)) (q (w 0x53c347815502a6 0xd1c27d414f82a2 0x54e1a3864e82a3 0x2a4a0aac3f3067d) (w 0x36c083433f889e 0x2f61f680bc820f 0xe521a3c5cf14bd 0x5449043958aba))) (q (q (w 0x193e2e78a3289f7 0x8f232ac00f1475 0x157432f423d826e 0x4b6302812c8cbf) (w 0x14e2345c5cd11c1 0x136229ac5350b62 0x114c4eb44d984f2 0xee401a89ee8a73)) (q (w 0x1a4e0b487d68d1f 0x20f234bc4f910a5 0x86c15980ab0086 0xa7c0e282870506) (w 0x53c0cb826b109e 0x7140fe82828157 0x1f2c0cb826b0156 0x71c14c803904d6))))))))) (q (q (q (q (q (q (q (q (w 0x5c60b882868157 0x18e21b1c14f06c5 0x9b42fb86190b12 0x140c14385a504de) (w 0xa6a351c14f0ae2 0x1492353c2b3056a 0x86e10f821b109a 0x1ab601b851306f1)) (q (w 0xac397806f0699 0x26aa358c1590b82 0x1c06f46b58f0a 0x15bc28246bb801e) (w 0x1cbe2d383550d83 0x28ba0bbc1fb02ed 0x34407f47ad81ae 0x183456b47cb81d2))) (q (q (w 0x524082460d81b6 0x220c0d38adc907b 0x270419683d703b6 0x1c005810514d6) (w 0xa5c17285b500ee 0x17043dd80db02fe 0xd2423640dd81ba 0x28b2236c3c907aa)) (q (w 0x1e843b0884d826a 0x36c358846c90a7 0x6940ed46b182b2 0x136626c85389107) (w 0x9e414882e50efd 0x3b408048e181b6 0x36c4c4c06f1243 0x238606e88e10d42)))) (q (q (q (w 0x3740ef8ab70d61 0x412358c18105ca 0x14e20e9c32d03a6 0x6040ef86b100fe) (w 0x7da0e9c0db03a6 0xf5c03782c51106 0x170413c89c108da 0xb8c17282dd02ba)) (q (w 0x37406d82970526 0x3a41a6846c8d63 0x56406e82e508db 0x1ac40e7810100a2) (w 0x29bc47d488381b6 0x40402888831357 0x220e35880db039e 0x23844ebc12f1351))) (q (q (w 0xd2452487c1093a 0xa4413c85c108d6 0x36c358815901ba 0x74c0eb892091c3) (w 0x36c358888311c2 0x74c0eb810108da 0x56444188e105ca 0x37606d80dd0d62)) (q (w 0x10cc3ad89490cf5 0x10bc3ae41d3885a 0x5c00c446d8866 0x19ee3418013001a) (w 0x1672358cae109dd 0x295a10cc2190446 0x7fc32f48838b46 0x1132470c5990b3a))))) (q (q (q (q (w 0x15423c444d890e 0x12c23c492180a2 0x15c43ef49e9808e 0x53c284850707ca) (w 0x172c1c688b493fb 0x28ce3d985f8945f 0x28ee21f84390019 0xf7e27083df09b9)) (q (w 0x2312457c14f115d 0x53c38b48c5829e 0x251e0a789468e2f 0x1842002c14f0009) (w 0x53c41d4611829e 0x186e0a7861a9077 0x1862309c14f0c25 0x53c31c4619829e))) (q (q (w 0x22e0a7808a8c73 0x18da31dc14f0c75 0x53c30b4637829e 0x78e0a781e28c2f) (w 0x27123efc14f0fbd 0x53c12a49c5829e 0x15ce0a7857284ab 0x14120a7c14f0b21)) (q (w 0x6821aac7df06aa 0x268a2c8c6190c62 0xbfc56949a38a7e 0x297e03d81da94af) (w 0x298e3b0842f0d11 0x18ae0ba86190c55 0x67e31b862f033d 0x1a82317c42d0b39)))) (q (q (q (w 0x1de400b800d0026 0x2ade30d83c49527 0xc6c19082f11389 0xa7c2d48524938b) (w 0x173c078847a95bb 0x5a41434adf88ae 0x2b960a484f495c3 0x16fc2da85470a65)) (q (w 0x21e60ad887895db 0x3b449089e90f85 0x16cc07782a895df 0x3bc5134af18b82) (w 0x5f41178478944f 0xa14011862a95e7 0x214051462b8506 0xbaa57ac0731292))) (q (q (w 0x14da57bc1e503de 0x2be62e581ad0732 0x41257dc353156d 0xddc0168afd806a) (w 0x2a1e2e68a8695ff 0x2c061b680d908dd 0xdb42378029076d 0x16dc2df82c888df)) (q (w 0x2c0e0d5853a8593 0x2c162b2856b0bd5 0xf3428b8acd0a31 0x40a566c5690aca) (w 0x2c143ce4b0781c2 0xc8e19183291613 0x72a094c5cd0251 0x75434d4b0b82d2)))))) (q (q (q (q (q (w 0x14c234dc5690ace 0x1a6c523853300aa 0x170413c846b134e 0x7ac14b82910b6a) (w 0x285a34dc5690ace 0x3bc1554a1791e2 0x9ac0cb829a948f 0x2c3e3db870c961b)) (q (w 0x2c4608180af0209 0x2c4e07380eb0ca5 0x211a58ac43309c5 0x3b43294847827e) (w 0x152258bcb110206 0x273429445498b8e 0x14741b58556939b 0x2c662b485650a32))) (q (q (w 0x2c5a58dc0d30ca5 0xa8258ec10501b2 0x3bc3868197060e 0x65c0e44b1f81c2) (w 0xa9450681b69643 0x7c402c8b210e1a 0x2c22591c6db0a42 0x2c8c0818333065a)) (q (w 0x1b6c58f8323046e 0x2c7e07782a49613 0x7c43ce89b11609 0x18363dd860c9647) (w 0x1672592c0d91079 0x2c9e3028a930866 0x206c594c0ef0e19 0x228403f80c10206)))) (q (q (q (w 0x1bd42ce84310eb6 0x17ac165832d1362 0x15940f8856b046e 0xf5c1e982610cf6) (w 0x1e643ce8581079a 0x19ec11b8b271612 0xf341eb83d304c2 0x1e7458487990b02)) (q (w 0x2af655e80dc9613 0x7d435c81d30f31 0x15a42b2851683a7 0x15942b585e8964f) (w 0x2cb650a879c9657 0x5840b485190f09 0x15a42b281cb165f 0x146431085169663))) (q (q (w 0x18862b4856503d6 0x6fc3eb80c10209 0x63c59781c49667 0x15a42b382c6965f) (w 0x146259acb090f1e 0xdfc29a81cd839a 0x2cd43ad84310742 0x15942b38b2706a2)) (q (w 0x19ec584878f0ad2 0xf341eb83d304c2 0x1dac06088a4964f 0x17403183510d46) (w 0xe9c1d088870bea 0xa6c2e5853106fe 0x63c0d5870d04d6 0x2c243c787430ab6))))) (q (q (q (q (w 0x167c2ce85670ad2 0x98433d875b0862 0x1e6459386b5046e 0xdec1e983cd07ae) (w 0x2c243c785690ace 0x15a4584878f058e 0x1594597405d8ace 0x207a031c5690db6)) (q (w 0x1c3435a86930182 0x18c29985cd0c42 0x1b6c13281451662 0x159c0f5823700ba) (w 0xf5c1e983cd03e2 0xa04584878f0ad2 0xa7c02c8b0680bb 0x2cca031c26b0392))) (q (q (w 0x9940a2806300b2 0x1b6c11b81f103d6 0x207e0708aba8d47 0xe9255dc26b0206) (w 0x11341c3865106a6 0x17ec2c385ad090e 0x192c18089bf0bba 0x186c00287ab02a2)) (q (w 0x194a002c6130c32 0x2a455d806b00e6 0x1e1429f875b000a 0x72c0b4816302ce) (w 0x8dc03181950d46 0x2c243c787430ab6 0x9940a2879904d6 0x7c40f5805d0db6)))) (q (q (q (w 0x113658f870c800b 0x1fca002c323000a 0x3ea243c6531626 0x1e1428e803501de) (w 0x5840b48059028a 0x7ac0e281c904ca 0x1b6c2b4856503e2 0x6cc2438237031e)) (q (w 0x2c243c780050a5a 0x18a296c32300ba 0x14b43868265028a 0x8dc36d8005031e) (w 0x136a002c1f103d6 0xa7454985f50242 0x3ec19b80e10c0a 0x1f5c14180c10596))) (q (q (w 0xdfc47f406384d6 0x159c03185030742 0x15a41eb83d3079a 0x18e3ce84310f1e) (w 0x2a4c2f8849d09c5 0x4bc0a48333065a 0x7640e8856500c6 0x10c42cf879d0b3a)) (q (w 0x98433d85470eb6 0x150435a8799046e 0xf341eb805d000a 0xc8c584878f07a6) (w 0x17400281d1089a 0x3bc15640058646 0x2c243c783230b9a 0x13ba02ec0050dea))))))) (q (q (q (q (q (q (w 0xb941978475097e 0x1f2c1a58a1711c6 0xf5c1e686b90292 0x3ea031c0050dea) (w 0xd2c0a280e901a2 0x14742a0818704ca 0xd441ab8785159a 0x74c1d383a100b2)) (q (w 0x7ac22c80630ef2 0x15a42b281f10d72 0x1d6c00286f506fe 0x18e584878f071a) (w 0x1dac08389b10d35 0x7c400286f500c6 0x1e3c1cc8b090f1e 0x1440da40639612))) (q (q (w 0x6d40288a2483a7 0x159c29d853103a2 0x2c243c7856903e2 0x1bd406d805d00c6) (w 0x26c4148405d800a 0x1bd406d805d0b6a 0x17ba02ec1f1000a 0x2c8c30280638976)) (q (w 0xf5c1e6856b0f3a 0x1437a805d0aca 0x1437a81f11362 0x17602888ce800b) (w 0x4020ecc133106d 0x40a191c0e901a6 0x2c41a5432f81de 0x7ac13143cd806a)))) (q (q (q (w 0x4a2131c00503e2 0xa6a094c5690ace 0xb5418c444d901e 0xbe411b8a7a897f) (w 0x1bd2296c0050e4a 0x113c53b469b85aa 0x12d42278a6a8d47 0x285e406847a919f)) (q (w 0x6ac50b852d1651 0x98c296870d0b9a 0xbbc25f86f4944b 0x78a53dc2a504ea) (w 0x6844fe862d0402 0x161c2c485a10bb6 0x267c2fe87d10082 0xbe42268833158a))) (q (q (w 0x148411b87430ab6 0x1e1451284c10376 0x1439287990a82 0x20d4392474384c6) (w 0x63c51284c1000a 0x172c2b385690a66 0x29ec3454abb8e86 0x2aec38681ab0252)) (q (w 0x1c9411b847508e2 0x4a65128263000a 0x15a42b385cd1605 0x159c3a1853488eb) (w 0x1a2e13184750e1a 0x1c34345818f1069 0x98c002872508ea 0x2c6a23aca250982))))) (q (q (q (q (w 0x4a423a468b81b2 0x80410285068253 0x1d0e03d868288eb 0x251a41ac19710bd) (w 0x208a137c26d04de 0x1a5a4c2c197130a 0x9d434d4a2586ae 0x18da34dc0050e4a)) (q (w 0x13042264a7b8c52 0x285e2e78a169577 0xc6434d830f054d 0x8dc0fa81f105fe) (w 0x1c342e780050e4a 0xbbc25f40058a5a 0x14b602a8ab2854f 0x15a42b281d10399))) (q (q (w 0x16043cc41cd800a 0x98c0e687851226 0x4a43c78005031e 0x4a602a822e800b) (w 0xa2a0e6c5850fbd 0x5a414141d182c2 0x194c0358b1684c7 0x1a6e0a287cb0f5a)) (q (w 0x263a489c6030f39 0x244c3928ab38282 0x1e643f086010ef2 0x1fbc36d854f0eb6) (w 0x5a45684acd8f3a 0x244c17f87249607 0x1e64566824d063e 0x1f7a566c9130e4a)))) (q (q (q (w 0x2b32583c5710ade 0x244e48987250282 0x1de2566c8e302f9 0x40a489c913165a) (w 0x171c4894b0980d6 0x23961a888e49227 0x1412589c35708bd 0x17da0b9c50902e6)) (q (w 0x142258dc4c70b16 0x138a0b5c16b06be 0xd7e21383a907c6 0x1672593c2f3137d) (w 0x2cb61fe8b298b0e 0x18dc597c1950c25 0x2cce12683189663 0xc62595c4b51655))) (q (q (w 0x12942714b35848e 0x2ce60f1862c966f 0x2cee1fe84010741 0x1eba59ecb390341) (w 0xc3c1564b3f91b2 0x7d40f885cf01de 0x1e743028b229683 0x1ec3d68b169647)) (q (w 0x93434186db028e 0x4cc18f8799118e 0x1c945a0870d05f2 0x94441b4b179646) (w 0x4bc0a386831647 0x9443a180fc9683 0x38440d8ac50182 0xb5413582f9053a)))))) (q (q (q (q (q (w 0x283418784868e87 0x7c45a0810311c6 0x3bc2e7872503ea 0x1d0c37a4b438f32) (w 0x2b123a1cb41162e 0x1d0c36d824d05aa 0x1bd45a1870d0e4a 0x1d0e3bc8799162e)) (q (w 0x22625a0c11d0635 0x238c07f80df08ae 0x15a42b585cf01de 0x18145958149162e) (w 0x2c5c40d86f49133 0xb2c18883389687 0x226438680cd1686 0x7c43028b2b0ed6))) (q (q (w 0x2c5c37a800503ea 0x1de43a1879d0292 0xce6126883883eb 0x1d0e270842f0d05) (w 0x22b43bcc5a10a49 0xffc3ef48998b02 0x47608e881a962f 0x88611082250a49)) (q (w 0x7d2595c0d90201 0xa0a5a1c72514ae 0x6f618c884f037a 0x1d0a1d5c3ab08f9) (w 0x1d6c07f812f028a 0x1e1428e85190756 0xa0c060816102d2 0x7d42b48565050a)))) (q (q (q (w 0xaa437a82691686 0x3bc2e78af1135e 0x4fc0fa43ab8db6 0x138421987988e87) (w 0xcd23a1c1f50e86 0x1d0c34181451362 0x1a0a4d8c00503e2 0x4bc0fa881d027e)) (q (w 0xdfc02c89d895e3 0x113c23e80fd0a3a 0x15a42b280cd0ed6 0x304578875b025e) (w 0x172c2ab862093b3 0x2bc437a891313b2 0x51440e46218182 0x10b4219875b0d06))) (q (q (w 0x7d431084e10f32 0x188606082ef1362 0x1e1240ec81f0e19 0xa0c0b081690c42) (w 0x1bd4135881b103a 0xbbc1d5870d1362 0x1a0a310c6db1686 0x2d0c34dc7430d36)) (q (w 0x1dc41482848e87 0xaa40d48269090e 0xbbc07785cf054a 0x121e3a186f50c42) (w 0x2a6a40fc0c11135 0x10bc414c683028a 0x207c2708a8d0eb6 0x76a217c0c103ea))))) (q (q (q (q (w 0xa7c329818f00ee 0x1407080ed01d2 0x206c1418161085e 0x1884243870d04d6) (w 0x121e3a186f51686 0x7d2310c87b0f31 0x18843ad43c38786 0x172c29d837f071a)) (q (w 0xa0c0c7878f037e 0x159c135884f161a 0x2c12310c1f50ad2 0x30407f83250656) (w 0xeac3ce880f050a 0x121c5a186210e1a 0xc963a186f50db6 0xc9407786210e19))) (q (q (w 0x1d0c37a84870db6 0xeae3a08828864b 0x227c08183c30ed5 0xbc465462180fe) (w 0x13c09480a30902 0x51403d81db0356 0x18843ad87410d06 0xf5c1e986b909aa)) (q (w 0x173c0fa84d7000a 0x2a341d5875a809f 0x10bc1448161009e 0x1a0a027c80f03ea) (w 0x76c3ad807b0e82 0x3040c78161151a 0x9ac40d884f0506 0x7d4002804f0e1a)))) (q (q (q (w 0xc943a186f5090e 0x3bc587404f9686 0x1bd4243804f01c2 0x172c4ab404f8e86) (w 0x159c0c781970f1e 0x224c0fa40a38ad2 0x2172144c1f50276 0xa243b58a75093a)) (q (w 0x2c32144c6f503ea 0xb54027432585f2 0x219a144c7250512 0xd6423143ab84d2) (w 0x121e34d8288885f 0xcd417787a910c9 0x13c16580050786 0x7d424386f50512))) (q (q (w 0xf0e216888c800b 0xf5c1e984d5144d 0x1e122b3c1f509ae 0x36434981891632) (w 0x1bd448981eb0182 0x13e405541eb8db6 0x7ac086878502d2 0x1e3c2b3870d0146)) (q (w 0x1dac227855b0f92 0x121c37a86db000a 0x127421684da8147 0x15942b585ef0f32) (w 0x2ae3ad879d03ea 0x28e02782cb0146 0x1c3413580ef1039 0x121c37a80a301de)))))))) (q (q (q (q (q (q (q (w 0x25426a8aee8147 0x2a3433b868b028a 0x135c1eb83d303e2 0x143b580ab03ea) (w 0xa24051804f0596 0x28b41b6875a809f 0x2c74097879908d6 0x143b5844f0d16)) (q (w 0x3b4074865300ee 0x160fa80a3009e 0x1f12027c3571285 0x50c54f40a386ae) (w 0x26c2d588648157 0x1426581f48137 0x7ae0678612800b 0x7c632681650c71))) (q (q (w 0x46e18f811b0631 0x7d622d83950a09 0xa261ae89a108b5 0xf4e2f785d90bed) (w 0x17e21ebc5990f2d 0x5dc0e3448785f2 0xd8a0bbc1971642 0x19a2010c021073e)) (q (w 0x205429a439f80e2 0xb94302833c8ab7 0x159e12689548acb 0x1fda001c0030c6d) (w 0x14da2b4c8991232 0x26cc154456b8366 0x7da310c5af0bb2 0xaac185830d02b6)))) (q (q (q (w 0x72a329c0050552 0x16b2011c01d0046 0x1662341c5630ac2 0x15921fdc3fb0806) (w 0x17744bb468b8292 0x1ae62c485fc8d37 0x1eaa36dc3011339 0x1bd60b4826b02c6)) (q (w 0x18da0a8c64d02a1 0xae2386c2430476 0x16b2091c1250246 0xa2a092c29b056e) (w 0x14a215bc16305b2 0x16dc28b4725832e 0x1d6e0908b408e87 0x19b20fbc00503ed))) (q (q (w 0x142c9466d800a 0x1dae002892a8b27 0x323c2c005107d 0x1449e400d800a) (w 0x1e6600287f48f1f 0x4a3cec0051291 0x1400b4013800a 0x1f1600289da802f)) (q (w 0x8723fac0051385 0x14096421d800a 0x1cd60028734825b 0xb1240ac005155d) (w 0x1439642c5800a 0x20760028a3a8e5b 0x21e240fc00515e9 0x9c40924005800a))))) (q (q (q (q (w 0x20a600686cc824b 0x18e241fc24d0b3d 0x165c1d4485d85ea 0xb944f1878e90cf) (w 0x3400b86788f1f 0x21ee00b866890f3 0x3400b80130d39 0x227e2a383b49137)) (q (w 0x20a600b80131051 0x1962041c08307d1 0x283a1f4c00d002e 0xb143cc8ac90bc2) (w 0xb942b2825705d2 0xcdc18582c49197 0xb144774913867a 0xb7e48982df0ed6))) (q (q (w 0x21ee006801310f5 0xa0c31581fb0631 0xb3416986388c57 0x244e03d810491df) (w 0x2a1a48cc445076d 0x4c1f4492b84fa 0x21e6009887887d3 0xc7a49ec30b03ed)) (q (w 0x1cda4a4c2f5047e 0x1cde2a38a870b7e 0x782465c6051195 0x604564854d058a) (w 0xd64065845e92ab 0x24f6186893c92af 0x76a4bbc9e31195 0x2bea4cec1a500de)))) (q (q (q (w 0x16242fc49a186b2 0x26ce2c4859a9363 0x14ca4e1c8c50bf9 0x201433449d98ff6) (w 0x1fea4edc0eb01ce 0x2a1c57682a5046a 0xeda39bc1ab0e6e 0x24721b4c43b06d2)) (q (w 0x194e13a820b0ca6 0x232a507c4f70a6d 0x160446c48cb8292 0x23f444881f69477) (w 0x78411387850456 0x1bc334422b83ba 0x2a5c28c4a8780ee 0x15c42854a9b8a36))) (q (q (w 0x604403822a955f 0x15162e285448457 0x146c28c8035152d 0x16140cd8524952f) (w 0x2bb60a386708b0b 0x19c2578c5a113f9 0x88c2fc4af584a2 0x2c16219868695f7)) (q (w 0x2a5a587c48b0975 0x20a2107c20f11fa 0x26ca58cc4af096e 0x16c428d4b1d847e) (w 0x2d06461834a8b63 0x1f7a0dcc2270371 0x39c15542278b0e 0x2d160b787de9687)))))) (q (q (q (q (q (w 0x5d25a3c5db1159 0xbc442e4a7b94f6 0x217617f87f685e3 0x15dc1b387430bd1) (w 0x1c2440287748e87 0x44d0845e9693 0x1bd60b386f49697 0x28523ccc2290f31)) (q (w 0x5a42834b4d8b8a 0x178413b88a88a0f 0x22a64f182e903ee 0x2ce25a7c0af0555) (w 0x26820b7c1a102de 0x96c45449a18682 0x52e172814b0aca 0x159614588090dfd))) (q (q (w 0x20260b4826b15b5 0x17ec2c4858715e1 0x14da454c69b0bfa 0xb140ef405180a2) (w 0x1603f8005100e 0x83a403c9d90a6d 0xd9c424420f8302 0xf861f0865e9093)) (q (w 0x15fc2c08a4f0e11 0x2b6e453896893b3 0x1862175c2bb05d5 0x17d42ce4af186b2) (w 0xd440e8851a9673 0x7362c181cc83a3 0x268a25fc2ff097d 0x9d448545838b96)))) (q (q (q (w 0x20ee1a2883a9217 0xd8a2b9c1ff0ae5 0x172c4f343638682 0x861a180209347) (w 0x207a002c5470009 0xd0432243438016 0x19162ae8b068683 0x86a0e6c55f0399)) (q (w 0x16ec310421b8336 0x22e098808a8c43 0x1cea40fc98313f9 0x119c1fa85d70a1e) (w 0x16bc25a85e90b66 0x822e9c6010ba6 0xb944bb4021807e 0xd0e0a283428baf))) (q (q (w 0x17f20a5c6050295 0x82419e4601914e 0xfcc2f442098bd6 0x25de102859a8e77) (w 0x279e21d84350019 0xecc1b787330205 0x17ac2db88910a3a 0xc2c49e85930af2)) (q (w 0x1f7a185c33d066e 0xb8445543b38bb6 0x224606686e08e67 0x762455c0cd0de1) (w 0x5243c749fd849a 0x2d463bc87ae960f 0x2d4e123823f0c75 0x25863c2896103ed))))) (q (q (q (q (w 0x15925aac0e114f1 0x12e41f4456582d2 0x56c1554b578962 0x6bc0fb4b5982ba) (w 0x12bc25b808e96b7 0x15dc1b8851c96bb 0xcdc3cc833c96bf 0xb3c16b86388f33)) (q (w 0xb4416c863896c3 0xb2c18a88888c73 0xa2c0fd8320862b 0xf6c3ef488985a6) (w 0x2d9616a881a96c7 0xf6400980170691 0x20a21b8c37506e2 0x26525b3c4b10972))) (q (q (w 0x26561ef84e1098a 0x2da61828191109d 0x1f7a4b6c24d12d9 0x9443374b6b8952) (w 0x39c4954b6d849a 0x14ec20c80569257 0x29f418c4397872e 0x2bd657a81d894fb)) (q (w 0x19e2133c8b104cd 0x18ec2c74b6f96ca 0x19b649e866c8b1f 0x2dc606180c90c31) (w 0x1d1a25fc24d097d 0x2dc431c4b73849a 0x22f62b688bc96e3 0x1daa131c26b04c5)))) (q (q (q (w 0x2dd619d833d045a 0x16ce2d985b50c19 0x119a064c0c902e1 0x19aa0b8c4b108a2) (w 0x7a4188460d81a6 0xb5437d4b7783ca 0x12c425c8a9296f3 0x574172828e96f7)) (q (w 0x10d42754b7d82b2 0x2e06033867e96ff 0x138a4e2cb611389 0x2e162138b838952) (w 0xbd45c3c239063d 0xbf45c342f5938a 0x2e1e03e83bc938b 0x226218bc1b3062d))) (q (q (w 0x278c3484b89832e 0x16040cb8adc93c7 0x2e2e1268ac295bb 0xc8418d824705e1) (w 0x2e0e2158b8285e3 0xd6e032835b127d 0xc822b3c5670f2d 0x155a120c2d70482)) (q (w 0x58428e851f09fa 0x167c0e583510ada 0xe741278067120e 0x222411c87168643) (w 0x47228fc2d50e8e 0x10b426d811d823e 0x8cc3b54717945a 0x514052833d0676))))))) (q (q (q (q (q (q (w 0x18323a3c26100f6 0x25f45b0460d81b2 0x22264cd8745106e 0x1934178894916c1) (w 0x56c52f801885e3 0x54005801102b2 0x15742af83d68033 0x297e322859e87af)) (q (w 0x8aa5c1cb8305e1 0x1534415422b8a9a 0x2e360a384ec9057 0x262a5becb7d0d21) (w 0x91c46b498b85aa 0x1bdc4658726971f 0xb3c18d48cb8d7a 0x247c4b04b9185e6))) (q (q (w 0xbcc3ef491f8f0a 0x50e0a189e085e7 0x24fc41f85030395 0x22a2281c42d049a) (w 0xbe4363480b9016 0x258616a8a569153 0x1e0a4f0c0ef0f91 0x10b41eb45078a0e)) (q (w 0x5a452d43d78f2e 0x295e09482a48f07 0x195a5c9c0791655 0x195e009800d002e) (w 0x225a5cac44f08ed 0x3bc2e782a90b82 0xbbc2fc4b979336 0x1c2c2af8563172e)))) (q (q (q (w 0xbbc26085fc972f 0x28825ccc2a5142e 0x12dc32b4b9b88ae 0x20b422e4657895e) (w 0x2cc60c88b30905b 0xaba5cec1090571 0x8b44764b9f81de 0x17b405b8ab491db)) (q (w 0xaf43d88100816f 0x2dc23c83af0bda 0x12bc27585df0e2a 0x13bc0a38442816f) (w 0xf2c25783d109d6 0x216437740b7816e 0x57c2e143af90de 0x134405b43cb82ba))) (q (q (w 0xcda275c605016f 0x265c1728185127a 0x21661c484768bdb 0x264a4cbc4d316fd) (w 0x1de42fc4ab586ae 0x2166269885896ff 0x13f429d815b16b5 0x284e2698a1296b7)) (q (w 0x246e3b580ef1235 0x249c0a486050616 0x2e8600b80de8617 0x3bc50980ff11c6) (w 0x13ac185878f0292 0x12d40a4860511b6 0x2c4400580de8617 0x1fc45082df0bae))))) (q (q (q (q (w 0x52430284b50616 0x2e8e2e789588617 0x5c006834b069a 0x236c18586b107b2) (w 0x52427586051572 0x110c48d89008617 0x52430286b109ea 0x13d6493812d0616)) (q (w 0x249c16f85ed160d 0x286a2f6c1490c0a 0xb7c09685ed01de 0xc2c27a84b5124e) (w 0x412096c6050292 0x74a16fc0df0102 0x16f429d41d391da 0x13d62e584770617))) (q (q (w 0x21ba2f6c44708b9 0x117423185ab050a 0x16bc2d882090596 0x8262ab85ed08ee) (w 0x146c2d885bd08ed 0x1d9c41a87028b63 0x1d9436889230dd6 0xcc2d882090bdb)) (q (w 0x1bda41ac5570182 0x22ac06686c515ba 0x16c42f682091122 0x155c41a81050056) (w 0x102420681d309ea 0xb7c00684d309e6 0x286c07080ed01d2 0x4b4302884515fe)))) (q (q (q (w 0x12bc25b849d0292 0x65c18382a28057 0xfa444d887904d6 0x38425784b71632) (w 0x826127859c83a7 0x1d9442181610395 0xfac03389231616 0x1b4433e86eb07de)) (q (w 0x1ac45728753011e 0x18140a484ef09a2 0xb7e066881a8547 0x240422143eb8596) (w 0x2b9430286b107d6 0xfae15186050292 0x22442b283210e0d 0x1c0436386730e1e))) (q (q (w 0x10743f0812d07d6 0xfae151860515ca 0x17ec2c382030765 0x2342fe81cb0d36) (w 0x1dac37b8217049e 0xf6c480830700ce 0x1b1437488290ce2 0x13441f586f30dc2)) (q (w 0xac27786b10982 0x18140a4812d0072 0x1a44414843f0767 0x13bc26886b115ca) (w 0x288a2abc6050292 0x113444d818f0b96 0xd2c1a78307161a 0x5c1f4887907b2)))))) (q (q (q (q (q (w 0xfac21f881d0026 0x1ac426084d10aae 0x5240968ae509de 0x74a1f5c4590c0a) (w 0xd3457984770b96 0x4c00b83d90696 0x12dc21c84e5103a 0xb443d541d3895e)) (q (w 0xa7440d819501c6 0x59c0b48163109e 0x9ac06683070c2a 0x134c32b83e910f2) (w 0x524096803909e6 0x12bc25b849d0c0a 0x4b40e9802a82c7 0x2c62015c3eb08b2))) (q (q (w 0xac279816309a6 0xae0a4860507d6 0x1aa42698a8b0765 0x52430284b516ba) (w 0xd2435141638056 0x23c009801707b2 0x110a047c43f103a 0x134404782a3017a)) (q (w 0x58c57284ef0d62 0xae0a486050056 0x226a047c4d31515 0x6d41bd81c5032e) (w 0x68c00983e910f2 0xa3c0b0850d011e 0xb0c13b814b0bd6 0x8a425781f704ca)))) (q (q (q (w 0xba419b89010f32 0x2c1c17289e3046e 0x4b401582810d16 0x222015c6050292) (w 0x2dd449c843f0e7a 0x414173876b0e8e 0x1ec19e833b0032 0x524302809904c2)) (q (w 0x12d42578ba08033 0x5242eb844315ca 0x266302802b0032 0x1c0438188710745) (w 0x1bac43783a28297 0x15040a5881b0dd2 0x175c09685b70a66 0x8d419e82cb11da))) (q (q (w 0x52430282570676 0x28841bf85e9083a 0x115c02c87bf08fa 0xfbc06f80e91622) (w 0x26425b8ae5017a 0xac30285d70182 0x1edc36640998292 0x292407080e90cf2)) (q (w 0x175c096809901fe 0x181412b833b05de 0x2b9a04cc1490056 0x95c47680990e7a) (w 0x26601581490c0a 0x2c006876b1201 0xb7c354414b8c0a 0x1dac05e86950d22))))) (q (q (q (q (w 0x12dc4808ae50596 0x5242eb8605025a 0x1304066895e817b 0x110c57284f3093a) (w 0xd241838a770cc6 0x5c0098879069a 0x52c05e83d91052 0x181405b812d0132)) (q (w 0xac00c81490bae 0x1c3c46e808c8133 0x3843db87010ce6 0x19c205ec2ef08f2) (w 0x2f437488cb011a 0x642eb812d0626 0xac19e8237066e 0x13cc20485eb0ada))) (q (q (w 0x181404c84d30292 0xcf419b82c50586 0x524302802b0ed6 0x2f618387b68033) (w 0x11e407086950d22 0x95c47681da8297 0x6403b8ae70066 0x3b4074814b079e)) (q (w 0x134c279840908f2 0x4b401585d70132 0x76a00cc6050292 0x13d2015c07f04ae) (w 0x167444d84c10afe 0xa741278197101e 0x1104183867b0542 0x40c1db80e1083a)))) (q (q (q (w 0x3400983490fea 0x20a204cc3d9002e 0x14fc3c786b502d2 0x72c44d85cb13e6) (w 0x1f433d824f1642 0xac1f4809900b2 0x21e41a787f511da 0x4c00b83d9025a)) (q (w 0x284c05b88db001a 0xae30281490032 0x16459088ff1135 0x1fd41f481b50132) (w 0x5c0968879069e 0xcf411b800d0026 0x284c46d83d90ed6 0x52430280b70032))) (q (q (w 0x22842eb80de8133 0x29dc1cd80990297 0x5c1ec834d0692 0x236c39c800d0026) (w 0x52400c8a13016e 0x5240a540998c0a 0xb942c983368297 0xac0a581890d16)) (q (w 0x29dc04c81e503de 0x5c1ec834d0692 0x2dc39c800d0026 0x181400c88db1426) (w 0x16bc4a740198292 0x11f424884d48057 0x161c2fe409988f2 0x8a4187414b898e)))))))))) (q (q (q (q (q (w 0xaac13d82c5054a 0x25620b809482c7 0x6262d785b912c9 0x115c13e80f1017d) (w 0x16d42e08476817f 0xd2c1a68476836b 0x19e43d3866683a7 0x996218832083df)) (q (w 0xa8e31d86610ae9 0x7741628ac90aa1 0x169c589432183b6 0x57c29b43378f06) (w 0x160434e433b82b6 0x79c00286bd067b 0x7cc008800b002a 0x57c0ad88fe800b))) (q (q (w 0xdee46f867883cf 0xe8e008800b002a 0x14cc29b81ed0ff5 0xece0ad815f0b96) (w 0x19e21f5c44f0795 0x105e1778b9f05f2 0x44005815d002a 0xece1d986b28923)) (q (w 0x206c33c80ef0311 0x29d406086cd05aa 0xfac4f884b9153a 0x2c331844f0d86) (w 0x2c3338011002a 0x57420b8011002a 0x2c00a866702b6 0x57420b44e58022)))) (q (q (q (w 0x1acc2e5866702b6 0x105e00a80110016 0x10b42cf88bd0741 0x150432c86bd049a) (w 0x564008800b002a 0x10b433544ef82be 0x13bc32d83570742 0x13be008800b002a)) (q (w 0x25fc0fe8b6307b1 0x7643d387151722 0x133c266810f0266 0x1adc34f81f3002a) (w 0x255c30c410f8726 0x10407181331112 0x43c3d4844d1066 0x19e436184ef0d56))) (q (q (w 0x56c0ae830f173e 0x199c34f81f303da 0x79c1c984e506fe 0x19741d986b30b96) (w 0x105c00a80110016 0x7ce26089fe821f 0x38420bc2f91465 0x7cc3ea84790cf2)) (q (w 0x14ac008800b002a 0x199c087857f0766 0x43e008800b002a 0x19e20f9c15b0921) (w 0x11e407080ef1466 0xe340f9839b082a 0x199c0f6857f0b96 0x1acc008800b002a))))) (w 0x3b3821e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,262474118076966323544475885574),(2,905329639316283503),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,16980385985),(16,3689691127350883926025),(17,26391030702085),(21,16845947030),(24,125355601207437),(28,1491011),(33,56631425687559),(39,6936790978778857381961),(40,74357498236005667501695111),(41,135254830104711),(46,11208491143),(49,626473226450000462390811525308),(58,923348437818286213),(65,3984911095072614285329),(69,262471700889463932931291660305),(70,508966136420106257),(71,1153045213557817489),(74,122607224619151),(76,1108008667461501078),(77,53332018733109),(81,454910297179234340),(85,436884902143926289),(91,140754468741339),(94,3691421718),(95,100615649919123),(100,55528894382085),(110,1008923427472842921),(131,99515802632276),(134,1031441426750709908),(135,109964049014886),(138,70126110207823587592184006),(141,35738289045525),(142,51130982113313),(145,4501275802401721557015),(146,441397847418920998),(148,1035941177416278183),(150,139103321989303),(161,436900845800923153),(165,62128917176382),(167,262470492037476332793527459884),(168,262474119626695511910847709250),(169,218259904036963),(170,125359158239381),(171,100616052588679),(177,74355690211860725858844822),(181,454917444138770437),(183,17614340000011127101951973209923690502),(184,139102919499972),(185,88255311515560969450618884),(186,10773348923201055662084),(187,722988116472113698553806782468),(190,1040453570586132612),(196,16845553726),(197,1026915284316102788),(198,1026919682631049348),(207,262460819745340580137078677510),(208,10847144907794660253702),(209,16040706225),(216,74357498236005669179801735),(218,14899790003),(219,1035923583082487942),(220,1035927981732978822),(222,19647332235249081842548777),(230,279808000370424893023302664236),(232,70126147164285704071454740),(233,9076797972452616487044),(236,532528),(241,1769972931565568044),(243,130857387475107),(245,119989023840511190087385094),(247,7084369459709991747644),(248,17614319690372888063741565640026431525),(249,135250869493823),(250,8275473211800005024569481281175618),(251,102266259734690),(259,1026918033095172228),(260,508967236401438737),(261,99517749108884),(262,16040902862),(263,70126147101307335890870441),(268,62127776063527),(269,56628540219439),(270,125909182521479),(272,56631426015279),(275,2292187139941215088357867306467372),(277,9335083936124767641736),(279,1035941177416278150),(286,4362461201),(288,35737148137504),(298,277330607695589446404865884176),(305,454896551404675113),(306,74961850181559632510918673),(307,105565935509648),(311,2150190453584401461496005454520324),(319,100067639189659),(324,454917444139106381),(337,32947139744644019507281964),(338,104465886920854),(339,105007722962992),(342,1107989974220185750),(347,29140078370836),(354,869296994543542434),(355,1071984270166999241),(356,1022421581635739802),(367,46733271162933),(372,1153060604975915181),(373,864796144500637868),(374,138551351550127),(376,2292174755704676234238833056997408),(377,2150158270771006118245676999884844),(378,14905446628855638204448),(381,3800484178484821090336),(389,9076870067984168173734),(394,626473225859204676597299257377),(395,1040435979809603719),(400,41210733318775585007646596844171313288),(401,14295392392),(402,463906499438485545),(407,12282232968),(411,3726625148993387438100),(412,62128917061673),(413,1108013067185733795),(414,8486159873128128192623),(415,136904097570966),(416,262473514794756239832910438404),(417,7121280977100065587333),(419,117111277412487),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,147019596829555599771721415410340885545004),(429,4169419077551936315397),(431,436891499951816712),(432,11953868503918762827780),(433,30225949719762040749342724),(434,990909029768831124),(436,8301958181607116439685),(440,1031444175731146949),(443,954875284611965060),(444,1026932878649892996),(445,734167012603887670),(446,1026937276964839556),(450,1468216364308684806),(451,1468229558850871302),(453,7674777890300112208007),(458,15053034108739421585474),(459,609136323133350497794323972231),(461,16040706222),(463,1135017616814973060),(465,1335350),(469,98417364082708),(470,127007888842902),(471,68916151226370659038167060),(473,131404525756518),(481,508960090515742793),(482,15053020595190753755202),(484,923326993851793540),(485,137455463973027),(486,7342691439533838475398),(487,932334193106534532),(489,9335115471767988977758),(490,986377388634980484),(491,7181443145),(492,119860593524899),(495,53332622811168),(496,32946918338681888840368172),(500,981897982156013608),(501,137455463997603),(507,130303671771268),(509,62129655373895),(515,463924644064911433),(523,60477502054422),(535,414377899861377029),(550,51681207705638),(560,125908377215123),(566,109957673000977),(567,8117526773515532419205),(570,55531914371117),(572,14899789974),(575,123708951306390),(579,67077591801911),(587,12147966099),(588,4362469393),(607,62126769479721),(610,6510305312),(620,959376683940782227),(627,9335178524913900683425),(629,139103322202305),(632,77379554490089513994952849),(634,1071983719806976166),(637,959377233696587923),(641,34155881083305463906639880),(643,8412201745201760739369),(655,262463238002839702564625350662),(662,135254024446087),(666,1071984270166769830),(668,1026937826452086931),(674,16711999657),(676,16711983305),(685,8560329690577946525758),(691,7181180969),(692,824241202765029470),(693,74357498236005667501957255),(697,4132561606655657517102),(701,130307430383788),(702,138554371571884),(705,130857387729097),(706,508963389318815791),(711,277332120402588641210264829996),(712,252559716987521837668862312452),(713,105015844151461),(729,9113718510239037694120),(745,139104932864213),(768,1035926876650455092),(769,16980582593),(774,117107988676720),(775,53332018872340),(776,1769950938648330244),(777,1787965337157812228),(778,414377898519330836),(779,1751958533056086060),(780,1823994134176776196),(781,1842008532686258180),(782,7748447747163028619411),(784,138000991436894),(785,4362412049),(787,3219749),(788,3252517),(789,16616688747296235092697038377055305734),(791,508967237542551600),(793,14352044320389790793794),(794,14499618272979467206722),(795,1783483730447679532),(796,1819512527668027438),(797,1842030525603495980),(798,127008492921033),(802,279807395833728110513388732462),(804,3252551),(806,14942340130748496445506),(807,13289054374),(808,14610298737421724516418),(809,1107986125795016852),(810,1121522764475449491),(812,756685010740740136),(813,1026900988382969956),(815,32946918338680239438708780),(817,954843394345042004),(818,262474119257666047147430658054),(819,864771401797632064),(820,138548264091780),(821,80273342496880),(822,8523265057398753345686),(827,110512261300374),(828,819735405523927094),(833,7181320242),(839,70126110207819738898407560),(841,454893802491289620),(843,463926291520200745),(845,770107),(846,1035908187637710950),(848,1008886589873487968),(849,139103322153156),(851,33539064520742),(854,1049450876786745509),(860,62128715710511),(861,116560313360519),(864,508962289807368260),(870,810728206269186100),(877,6308716599),(883,1035943375298511016),(890,2150098843603716500108249126813702),(894,15034212557),(895,486444288650321940),(902,14610330271413866733609),(906,139103322202266),(907,4169401061504159506485),(914,495452588557656105),(918,1013429776953188487),(919,508962288800735305),(921,1139536062601142440),(922,77380587633858430155210914),(923,1040442027123482774),(924,119860593524848),(925,9445872513899808006341),(926,792726454291046533),(927,99516809379987),(928,53332622778385),(929,77380587552798586611278025),(930,4362567712),(933,127007687491734),(934,1116972980930379896),(936,959359089606967336),(941,51131653275669),(956,67627347927078),(962,1139514621721690274),(974,869296994543485073),(978,13221675141),(979,4362567735),(980,6308913214),(982,99516540919941),(983,67077793439806),(984,12483518613),(985,67624126308374),(986,51681207705622),(987,34088551882774),(988,117111478452357),(989,959382182841196677),(990,141303955062848),(992,120960574963893),(993,7416338797642285908103),(994,8412697195593711812805),(995,9076843046387410608294),(996,127007687516310),(997,12148015251),(998,990909030104408265),(999,135254830178454),(1000,67076518060087),(1001,135802303979668),(1002,14899790007),(1003,30240126828564),(1004,35737819283488),(1005,756686656652083240),(1006,16712007863),(1007,262470492037476332793191841836),(1008,2097401),(1009,117110606307475),(1010,136905708085417),(1011,905332937381265540),(1012,1107986125593690175),(1013,9445872513898734166197),(1014,1004349450711711764),(1015,2040040),(1016,14765695124),(1017,1107989974219931795),(1018,8043699260975622668420),(1019,62129319952446),(1020,1044947826982305928),(1021,16040648878),(1022,954851638131720256),(1023,135253219238038),(1024,56631627382820),(1025,106113812144224),(1026,139104932864183),(1027,9076843046387410387110),(1028,454910295300022313),(1029,34156065568772144451010596),(1030,116010759012502),(1031,6308741171),(1032,1013427028241260745),(1033,382843355748802580),(1034,9187519004479583600808),(1035,100617260679318),(1036,8486452642841458180230),(1037,32989040254996),(1038,1013429776952729733),(1039,2292162378722577750530310229311524),(1040,110511657238673),(1041,35737819299878),(1042,869298093920936096),(1043,35737819324454),(1044,981897982156111924),(1045,8449626716386238996644),(1046,414377898989232148),(1047,136904701436071),(1048,108307264643142),(1049,51681409032214),(1051,4362469408),(1052,6510092336),(1053,32039670540121858879045636),(1054,123708011348104),(1055,508966136890007593),(1056,32989040255012),(1058,16980582625),(1059,53332018855953),(1060,9335097462319832735945),(1061,9335097462319832735908),(1062,62128917299273),(1063,34088551882790),(1064,53330676531248),(1065,138551887667294),(1066,8188076094),(1067,8188076097),(1068,1108009217485824201),(1069,486444291267928132),(1070,62129319952449),(1071,454892702644117542),(1072,532533),(1073,9335160511064878760114),(1074,53332018872373),(1075,4169464100353735008264),(1076,8412616123095850721344),(1077,454914145604223049),(1078,454910296508121096),(1079,8412616116498780954676),(1081,16711999689),(1082,103366375415972),(1083,508942496181854240),(1085,138553096519884),(1086,1031427681043259565),(1087,6510329941),(1088,67627213692996),(1089,62128715882575),(1090,508960090381426720),(1091,454910296977907782),(1093,508960089911664705),(1094,53332622876752),(1095,900799097895395409),(1097,53332622876704),(1098,8560320698775009263749),(1099,135254024306783),(1100,62129319952422),(1102,6510329948),(1103,8523332621290513662121),(1105,1044961022799618212),(1106,14295793812),(1107,126455917699124),(1108,819747495520755752),(1110,67077793439838),(1111,32039412254173030471008283),(1112,12886466733),(1113,1108009217485824198),(1114,135255031505094),(1115,13289054355),(1116,454910296507842580),(1117,869298644079460514),(1119,68916151280401209981665300),(1120,103366241173637),(1121,1107994922022486151),(1122,33551491928950896100589612),(1123,508942496181780497),(1124,794716),(1126,633901773896644841369205645522),(1127,139103322153093),(1128,99517749002373),(1129,56631627399206),(1130,62129320009798),(1131,62129655570480),(1132,67627347927110),(1136,279807698028289527123580387394),(1137,10738647173),(1138,117107921231941),(1139,136905708331237),(1140,16711999717),(1141,508946894631018513),(1143,14905446628856040955950),(1144,103366240837765),(1145,126458065182804),(1146,9482495749231247278216),(1147,9076843046387410083975),(1148,76472859994752709356159124),(1149,14295793845),(1150,124807187701924),(1153,123709756588182),(1154,1071983720276738214),(1155,360328106927792145),(1156,1040432131183132807),(1157,125906363785349),(1158,1031423832416747653),(1159,1108016912255041711),(1160,1107986125795221654),(1161,92919471177873),(1162,1040435979809628310),(1163,8560329696077853819015),(1164,554659404806737431020709216392),(1166,9076662876011016405140),(1167,77380587498728999716429986),(1168,14899536007),(1169,954842291477291049),(1170,6494006103054195196039),(1171,1499299),(1172,1139534415078768788),(1173,127005875314835),(1174,9076838540037124833391),(1175,959382179284066437),(1176,1135032463845400645),(1177,121502545199136),(1178,55314924080981030422544519),(1179,98410451886102),(1180,7047444454062500708488),(1181,122059281064071),(1182,869299743725289634),(1183,508960089106317320),(1184,90716488089668),(1185,6936790978778857381956),(1186,1108000970342842463),(1187,2150190453584585897409895756611588),(1188,508942495712141344),(1189,508963389520142377),(1190,6510305342),(1192,508958440375697457),(1193,495452590638030889),(1194,69218419633349396719222920),(1196,135254024700087),(1197,53332421550148),(1198,53332421550112),(1200,6510092341),(1201,14966276158),(1203,463924642386993193),(1204,7382769729),(1205,7382769719),(1206,508960088569323561),(1207,139102516781257),(1208,981897982156210240),(1209,67624126308390),(1210,508960089911697440),(1211,508967235126427693),(1212,8187682863),(1213,9076622340864584368191),(1214,6308634671),(1215,3691388975),(1216,103366375415956),(1217,7181475876),(1218,463909248888660009),(1219,247725470584791078),(1220,11342610567),(1221,4362584117),(1222,59380540940324),(1223,62128917127200),(1224,54429986775062),(1225,59380540940356),(1226,119687567288492760521785376),(1227,1153045214430617801),(1228,98531217794714170529218566),(1229,876638),(1230,792729753027379335),(1231,6308765755),(1232,262470492295739760873408970758),(1233,8560329703774234132630),(1234,56631627014151),(1235,108312969494662),(1236,6510313504),(1237,959370086870843526),(1238,794709),(1239,104465887043734),(1240,67077793103919),(1241,62129655119919),(1242,14899789847),(1243,13288783967),(1244,13288333335),(1245,10067107911),(1246,6375923735),(1247,7382483003),(1248,9298167939327208341652),(1249,255044061170305523542269575212),(1250,35737282355232),(1251,115462211297415),(1252,50583642480708),(1253,463901000940683272),(1254,999881588031152166),(1255,14898749463),(1256,139103322153141),(1257,1044962121103253640),(1258,8412674679794329354372),(1259,10805321820),(1260,9187509973085166886966),(1261,1121520014555537540),(1262,14942340134597927993410),(1263,14610298741271156064322),(1264,127007687516343),(1265,12617801780),(1266,1765467134257324038),(1267,1013429776953188485),(1268,14899290247),(1269,117111478722693),(1270,127008492822678),(1271,70126110207819738898301060),(1272,5132058759699407531524040141357188),(1273,609136625549358428175966994566),(1274,70125962606845551457730696),(1275,8560293666731079549064),(1276,1044949476249747589),(1277,9335178527112722751676),(1278,7583834153),(1279,7382745153),(1280,16040730798),(1281,1067478469435760772),(1282,1468216364308684839),(1283,463904850171019311),(1284,463906499438460975),(1285,463901001544548359),(1286,12282044551),(1287,9076843046385531273315),(1288,53332622876737),(1290,139104933036257),(1291,122058072965270),(1292,110513066606725),(1294,12282232980),(1295,1035941177416278153),(1297,74357461319984126634999870),(1298,3800484189480675614761),(1299,14899912887),(1300,130298906689604),(1301,135254830104759),(1302,508960090515644448),(1303,127008694296777),(1304,139104933036225),(1305,60477300727830),(1306,7785431311700773118084),(1307,1035950523265114246),(1308,74357424354439486904647814),(1309,67627549253702),(1310,62129319977022),(1311,62129319977025),(1312,82473305383045),(1313,10738532487),(1314,10738606215),(1315,135252212596902),(1316,10738630791),(1317,8412530547011919970436),(1318,9335178527112722612397),(1319,136905171460325),(1320,1062977070912282788),(1321,135254226026646),(1322,1139547609218130068),(1323,69520835587228885514117270),(1324,14765695172),(1325,454917444139032612),(1326,1031445275242807497),(1327,2292162376304357176419577688883246),(1328,454914145604149268),(1329,1135017066924613713),(1330,936859236700815493),(1331,15503794323),(1332,35737819299862),(1333,120960574963845),(1334,8449631216137508806790),(1335,887312492832915590),(1336,125908377215124),(1337,1153045214564843713),(1338,14765695157),(1340,35737819324438),(1341,262473513614020486333089488900),(1342,76473782525632612777050160),(1343,110511657238663),(1344,1139548159443050557),(1345,53330676514871),(1346,53330676473909),(1347,138549807693961),(1348,125908847075529),(1350,110512261218452),(1351,135254024773782),(1352,123708011364500),(1353,1008926177124515936),(1354,46733606707253),(1355,70126147164364328548991125),(1356,139102516781204),(1357,70126147164364328548991108),(1358,117112082899092),(1359,292768063391268881),(1360,11878801440),(1361,508967235931873297),(1362,454916894383292489),(1363,14899789959),(1364,14899863687),(1365,136904097570951),(1366,138554371571901),(1367,508962287793840164),(1368,574473397570472581674774593668),(1369,62128917127233),(1370,486445391383535689),(1371,262470492037476332790507159556),(1373,122599707697190),(1374,959377234502000809),(1375,16846143623),(1376,15101190279),(1377,4362526768),(1378,35738154885168),(1379,123160269398222),(1380,1031430430090764457),(1381,508967236401635369),(1382,1040453570586214550),(1383,16711753897),(1384,35737685082148),(1385,53330676531260),(1386,932355637073444999),(1387,117110136520868),(1388,905311496099233927),(1389,1035926876851806260),(1391,14899667091),(1392,454892702778335252),(1393,114905475432480),(1396,999881587561349158),(1397,139103322153108),(1398,1013408883009814544),(1399,122059280728199),(1400,122406875511274444941312006),(1402,810727105347723316),(1403,105565801316527),(1404,1044962122310951047),(1405,67074370428967),(1406,108312633868421),(1408,120960574890117),(1409,454899300049502249),(1410,9150233644884560715857),(1412,87970997739655),(1414,463904850171043881),(1415,1008928926910283980),(1416,10738622600),(1417,454910297112125460),(1418,508960090381090833),(1419,2251609936497483573855380341899308),(1420,9335065932723052249140),(1421,67077122302031),(1422,62129655259183),(1423,12752183462),(1424,463901001410486280),(1425,62126769307665),(1426,1013427027099844741),(1427,7382507579),(1428,62127776325680),(1429,117108055801989),(1430,62128782958640),(1431,119988322814690197361541124),(1432,2150098843603716459575852614696964),(1433,508942496182009897),(1434,508942496182009901),(1435,436895898468458528),(1436,508958990064410672),(1437,52232104517700),(1438,262474118076930293647676858374),(1439,508967237945180222),(1440,74356280534697629862477956),(1441,1107986125593821331),(1442,17614319690372888063741565640496234533),(1443,62129319952475),(1444,9335174024054931456054),(1445,2150158272886847717547753259286534),(1446,139104932913377),(1447,9076622340864584360083),(1448,508967237945114662),(1449,15089945617330784911409),(1450,83017490423861),(1451,9335047913926496157736),(1452,135252212474006),(1453,609138438938101360918879723692),(1455,9335083949870810767524),(1456,1819512527936528430),(1458,35737819324436),(1459,9335047913926496256052),(1460,30240126918697),(1461,2150175606465544500002193808932908),(1462,756683909819277361),(1463,55011511845290072835792916),(1464,32038969464754120205443078),(1465,508942495577874464),(1467,12819284141),(1468,864791188107345973),(1469,9335061429123894853728),(1470,139101174259764),(1471,60480052248614),(1472,8264789916149677891593),(1473,2292174757820739149429402396712992),(1474,53331481927712),(1475,1044949476249731217),(1476,508963389050380329),(1477,62126769496105),(1478,1013431976714698897),(1479,508966138433511469),(1481,117111478468741),(1482,135254830129350),(1483,876598),(1484,100616455241838),(1485,74357424421993478026846345),(1486,549473243426676786),(1487,1107989974220161190),(1489,14094483639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2685745,get4 s2685745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2685745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc248c38d03cd 0x2b5a087c10f0766 0x11f21d9c15902ba 0x173c0778a27146e) (w 0x3044ea44e5889e 0x139427f844f16de 0x540058663073a 0x2c33380110a42)) (q (w 0x13be0878011002a 0x113c49489610d55 0x173c40d867889e7 0x1436008800b002a) (w 0x2c00a838913e1 0x4ec355452b8022 0xf640f984d30636 0xfac2ef852b08ee))) (q (q (w 0xb5427980c10a1a 0x13bc35286c312de 0x2c331844f0cce 0x18aa0f9c011002a) (w 0x1a7c5b782d50186 0x44005867904d6 0xbe40208197002a 0x19e41358a791046)) (q (w 0xfae00a80110016 0x3044948a830d55 0x19e43618b6f05aa 0x2c331844f09ca) (w 0x2e7a277c011002a 0xfac12685cf054e 0x13bc41586590d7a 0x5640ae81f30d5e)))) (q (q (q (w 0x43c290815f02b6 0x2c00a86670cc6 0x2b5c34841f38022 0x5640ae866303e6) (w 0x576008800b002a 0x2c00a801103dd 0x7be49389e30596 0xf620f9c5770a39)) (q (w 0x33440942a788aa 0xc9432c43d985aa 0x249c33c8667021e 0xfae00a80110016) (w 0x54008800b16dd 0x18640ce882689df 0x13ce35b869f11de 0x5d40ce89a5053d))) (q (q (w 0x1a7c31b86290c26 0x177409141758d6e 0x2b1418d81fb02ea 0xfac0dd82f914f2) (w 0x31c06784f31082 0x43c1358a0909de 0x249c33c815d0cce 0x54008800b03de)) (q (w 0x43e06381ea819f 0x14a2091c3830c25 0x11720aec19d0706 0x1c5c33541758896) (w 0x5436180190d56 0x7ae06780110016 0x1aac117840914e5 0x7ac26084cb08f2))))) (q (q (q (q (w 0x7be0678011073a 0x1433b896b1005 0x1a3407081ef0d4a 0x33c1838b0d053a) (w 0x76a002c26b0a42 0x38403f86770666 0x564586829d0d1a 0xc1c13580cf02b6)) (q (w 0x6436141ef8d4a 0x7ac26583338d56 0x1600280cf03de 0xdea0f5c3071619) (w 0x440058015000a 0x145be86c2800b 0x5644514005819e 0x2cec3ef41ef82be))) (q (q (w 0xfae18980ce86f7 0x14ec1c982a713e1 0x56c008800b002a 0x1434e42a782be) (w 0x29d408e86cc8813 0x10b451684db093a 0x5400586630746 0x20c428e44ef8022)) (q (w 0x13ba279c57706fe 0x11da277c42d111a 0x7b42e582a70ff6 0x57c0ac8b5f0982) (w 0x1024277844f0d86 0x7b6008800b002a 0x1914286c301137d 0x13e42c085850b32)))) (q (q (q (w 0xe8c216869f0d3a 0x7b432d84c70986 0x44005801509de 0xc0418286448a57) (w 0x6822abc5f90b32 0x2df4318884f007a 0x15644ee83a70376 0x14ec29983db06fe)) (q (w 0x15fc2c485f5054e 0x57c0ad85d10aae 0xe8c21686b70d3e 0x7b432d84c70986) (w 0x172c1e585d90a42 0xfac34c844f0a56 0x5400584ef073a 0x1afa01ec6c30022))) (q (q (w 0x14ac2e5803d1462 0xf61f586990d86 0x112c397801d156d 0x1adc34f886b14c2) (w 0xfc2778b3b12b6 0x196c1ab83a9110e 0x1aa4008800b002a 0xe1a0f6c42d007a)) (q (w 0x12943288649000a 0x2cec1d4803f03da 0x196c1ab895b110e 0x1a7c008800b002a) (w 0x1aa4277842d0d6e 0x13cc15341ed807a 0x1acc2e582a78a76 0x131c470857f0b02)))))) (q (q (q (q (q (w 0x56424284a50d86 0x10b434f815f02b6 0x13fc01e86a909de 0x56415343a383da) (w 0x15fc19e815f02b6 0x13fc216869f11c2 0x4400a800b03da 0x144f2415f8d86)) (q (w 0xfc225801d0c22 0xd4c1d0845b08c6 0x10b41d1869f02be 0x130c263803d0d52) (w 0x172c204415f89de 0x4400a800b02be 0xa9e09a84e282bf 0x23842bf81e70811))) (q (q (w 0xd4c1bf84010986 0x10b434f83a9074e 0x13fc01e86a909de 0x54005815f03da) (w 0x2814291403d8022 0x25ac33c415f8a4a 0xe34248857f0c9e 0x1a940ad80050d66)) (q (w 0x4400a800b007a 0x440058408807b 0xf4199415b802a 0x26e4519403d819e) (w 0x19e20f3c5810fee 0x11f407080ef1066 0x130401e834d0696 0x172c3fb869c83db)))) (q (q (q (w 0xa720f6c4c103da 0x1ebc199c5a5136a 0x1a740f6803d0696 0x74c2e785cb0cf2) (w 0x7b617f803d03da 0x3bc19ec3070cf1 0x11f42e7833c8747 0xe8c01e834d0696)) (q (w 0x14c4118839a867b 0x19240af43a38a6e 0x25c430387e08797 0xf241ea83cf03da) (w 0x13040e943eb807a 0x7b400c897083a7 0xf41e483d5079e 0xcf442a44098cd2))) (q (q (w 0xf3c1e484091526 0x2a4a248c03d07aa 0xf3c1e484090996 0x19e21e4c03d07aa) (w 0x170c0c78275089a 0x1a742bf85cb0a76 0x17641e487f70bfa 0xd341a5834f0922)) (q (w 0x17e21e4c03d067a 0xd2c2e786790666 0xf42c087f70982 0xcce19e85cb0d3a) (w 0xf41a6834b12b1 0x17f4496869c87ab 0x38424084c10fee 0x9ac427829d031e))))) (q (q (q (q (w 0xf2436683d50cf2 0xf41a6834b069e 0x1562199c333067a 0xcf629d85310356) (w 0x14a1a7c4d300a5 0x36423543c989a2 0xfec01f866487ab 0x127c2168887127e)) (q (w 0xbea204c357094a 0x11aa110c4f90442 0xbee14b8a9d0d5a 0xdc2051c0a308b5) (w 0x5f423e848b0822 0x11e2248c5cb089e 0x27ca209c413082a 0xe4c459405180a2))) (q (q (w 0x13443e744ef8b96 0xf561b683d489e7 0x14ae0fe81fb0515 0xce01980b30695) (w 0x2a7a2abc0e10179 0x3a423e4565826e 0x111620584448aeb 0x16c63fa83890019)) (q (w 0x10fe21f84391051 0x1b322dbc8450df1 0xef22ebc0ed01d2 0x21cc56d43bd87da) (w 0x180c37c45eb8dd2 0x17b42f586e28bdb 0x18d44ef8b468bd7 0xaba2f6c6470c92)))) (q (q (q (w 0x148c0c7837f0ffe 0xf2c31b42af8a4a 0x1d603a86708797 0x17ac292c5b70dd9) (w 0x175c4998a6a8b6f 0x1be451886e30282 0x17ae265844f0b8e 0x28c437182ff0c01)) (q (w 0x1b341cc85c70df2 0x2d9c3f88a6b01a6 0x132c2f5847d151e 0x17ae2e386f9089e) (w 0x1bac25388850ded 0x28c437181410bd6 0x16de2e385b70df2 0x221c49f805f070d))) (q (q (w 0x16dc29245eb885a 0x16de00c86f88a4b 0x2632300c9971051 0x18ae2b888d703f6) (w 0x1bc21a3c399068d 0x18c61bf838d11aa 0x166232bc2711661 0x17b40af465b885a)) (q (w 0x11ec24985c28cbb 0x170a059c0af0166 0x11ac24684910172 0x172c22780b308d2) (w 0x11f2059c00909fa 0x172c36683990bae 0x123612884988173 0x10e43718af50ded))))))) (q (q (q (q (q (q (w 0x107415344398032 0x10e4248c6ed093a 0x10e458c84908873 0x12462e78a2a8873) (w 0x1be2330c5cb1729 0x171c5ca44398872 0x19962c08b3e8cc7 0x136c37586a30dd9)) (q (w 0x1be41f183dd06ba 0x10b437643dd86a2 0x1be437583610d46 0x18c444f436186a2) (w 0x167c20e836110de 0x190c0b281fb0d8a 0x9c1ee86330fbe 0x229c322850506a2))) (q (q (w 0x1b9440585890b0e 0x16842fe86db0de6 0x13fc18385fb0bb6 0x10c50543618dee) (w 0xf8e012834087bb 0x1bb42cfc4a7054d 0x1b8c2ef85e90c0a 0x2382319c439083a)) (q (w 0x138c252849f114e 0x160c33886ed0272 0xfe42068437086a 0x1bdc27f86e51052) (w 0x10e454486eb083a 0x1bb442386708273 0x18cc09c843b087a 0x10e454486eb083a)))) (q (q (q (w 0x15fc2c188a6886f 0x2a242cf86ea887b 0x127c27586ec893f 0x10e421b83ef0272) (w 0x180209cc6e3083a 0x10de30280b70e86 0x1baa21cc4cb1125 0x1bb4544849f935a)) (q (w 0xa9a21bc6e3086e 0x116a275c437093a 0xe8a1f1c60f07c6 0x1bc42e5838d09fa) (w 0xf441ce843d02be 0x1bcc24186350c8e 0x10941f185a70dca 0x12c437584eb0856))) (q (q (w 0x13fc1ce86f30906 0xf8e37b8437093a 0x13dc27e865d0de1 0x1b9422c84bb1092) (w 0x10f426b839d0de6 0x109637b84250856 0x25bc1b585b10769 0x4fc5c3867089d7)) (q (w 0x12ec212836709c6 0x13ac37584d7093a 0x10dc09c83e30d22 0xf8e00c86ec8273) (w 0x1b8a09cc6e30272 0x3bc15744258032 0x1b842d082ef0b9e 0x132c5c488ad0bfa))))) (q (q (q (q (w 0x14fc378854d0d8a 0x1bdc21286ed0272 0xdfc2914139887a 0x51c4638670855f) (w 0x8c429b4437825e 0x172c1c684fd0a7e 0xeda106c20d0736 0xbfc332423180e2)) (q (w 0x13ae1bf838d0de2 0x38420b87d50dc1 0x1304275859f88f2 0x1bdc09c843d13fe) (w 0x18c4260859e8273 0x10f64ff81390dde 0x1414362835d03e1 0x207c32285470dd6))) (q (q (w 0x16842ed8535075a 0x267c3e8818f01c2 0x1bcc372844d1066 0x161c2c4857f0dde) (w 0xbe421e88a7071a 0x229a0f8c1390dc2 0x7c4260843d13da 0xa840c784f489d7)) (q (w 0x130427580e109eb 0x15fc37082f903e2 0x7c621e88a7071a 0x11fc414849900e9) (w 0x1d441c86ec80eb 0x14ec12681b30666 0x1cdc2de84550d8a 0x172c2bf8a6713c2)))) (q (q (q (w 0x10f4453838d03e2 0xee203ac1f101de 0xfd439d41f1934e 0x28d221ec471076e) (w 0x304307447180f2 0x175c081449981fa 0x107457e83b689d7 0x13ac24c847309c6)) (q (w 0x115c2388135088e 0x113c37584a70d22 0x51458a867088e3 0x1d437184a708e2) (w 0xf8c09a844f0dd6 0x10921f1c0750dc6 0x2e8c370407580ea 0x4e4377863106c2))) (q (q (w 0x1d437684cb07c6 0x4e644085fa80eb 0x270a03ac0750ded 0x100c1d04361933e) (w 0xf8e263841f0bee 0xe841d4803f070d 0x131c20f84da884b 0x13f42a08af888e3)) (q (w 0x12661cc874a88e7 0x13ae2e7827d1685 0x24ba29ac0750df1 0x16dc371459f81b2) (w 0x180624e88c88b6f 0x1be44678a6b0dda 0x11ea2ebc5d7089e 0x132c426447b8b96)))))) (q (q (q (q (q (w 0x1b8c00c86ed0c63 0x1be403a86e90dee 0x1ba455986f68c67 0x190e31986f900ea) (w 0xbfc33289bb10b9 0x24a406980b90de2 0x18cc32186ed119e 0x175c22786f70df2)) (q (w 0xcfc057834a8173 0xde219fc6631556 0xf3424d45d78dfa 0x134c41443cd88ce) (w 0x7f418f463389a2 0x19764ef89948c87 0x113c535833f0fe1 0x2ae17c80aa867f))) (q (q (w 0x27ba1cdc2350735 0x19ee03f838d0a8e 0x7c6533838d03e1 0xd8416b82450639) (w 0x11f41d88a1e848b 0xe442b5431d951e 0x84443a43618b9a 0x14fc27e81850a32)) (q (w 0xe4627e81851536 0x24521d8c2bb1301 0x2d605a83b10176 0xb0c4c080af1229) (w 0x173405a85c3057e 0xe4205ac27509fa 0x1464108829501aa 0x13f40d781f7030a)))) (q (q (q (w 0x2d400a800904ea 0x2413a8b4e8013 0x84414a40bb8b9a 0x7da06ac1850a32) (w 0x14cc05d80d5121e 0x173400a80b50012 0x1af2004c27509fa 0xd841a4403d807a)) (q (w 0x35428d8035152e 0x2413a84fd030a 0x146c44a8348816b 0x356199866a8177) (w 0x2405d89a711f5 0x15aa05dc03d09fa 0x15f2108c5cd0732 0xdcc14a851905c2))) (q (q (w 0x13f41a48035134e 0x17640e985f6806b 0x146c0c3834d0b86 0x15fc05a81f7006a) (w 0x14dc298833b035e 0x2ec00482750b9a 0x15f201ac4fd0422 0x3422a85c30bc6)) (q (w 0x146454b8373052a 0x2d41a581870a36 0x2ec00482750b9a 0xe4c1c684fd0422) (w 0x7bc5584009806a 0xe34004800b02b2 0x13f410880bb006a 0xd622a88628013))))) (q (q (q (q (w 0x61c006837303e5 0x242c5a18b40816b 0x2401e852f04ea 0x243c5ad40098b9a) (w 0x82c16e88bb0177 0xf413a85cd1302 0xe6c29d41d38012 0x24f445d887c83df)) (q (w 0xa56075890883e7 0x9d418b890f03e5 0x17340d9853b007a 0x7ca15fc00909fa) (w 0xf42e689151222 0x22ec17180ba85c3 0x2bc06a88c105ba 0x17340e982bf05c2))) (q (q (w 0x26004803d04ea 0x242e680e71239 0x242c14a80d48013 0x2600480bb84ea) (w 0x2600480d10175 0x2ee25684b307d1 0x208a0e9c27b0b25 0x133417842bf8b4a)) (q (w 0x116c099883306a6 0x11e422386e101c2 0xfe41c984ef0faa 0x1bcc276849d1632) (w 0xb8605c86eb0dca 0x4e2171c57714f9 0xb8c43786ef0c8a 0x17642ed87df048e)))) (q (q (q (w 0x17f42fd85890b0e 0x267c58c83db05fe 0x1bcc26084d30c66 0x4e605c86eb0dca) (w 0xb84171c4f31039 0x1ba4348813902fa 0x12d45bd42e180ea 0xce0ac8032862f)) (q (w 0x247a0f4c1e90685 0x11541e4415982b2 0xd0e22b85748677 0xa8a0f9c30d03e5) (w 0x3ac0ab42a38aba 0x55e2af858e81d7 0x58a051c3570145 0x173419e416396b2))) (q (q (w 0xd862dc843c867b 0x2e0a1b9c9831015 0x6ec13243918282 0xec600680d484cb) (w 0x54634181510b59 0xd2c1a68ba30cf1 0xf262138b368697 0x1a8221ec9870389)) (q (w 0xa722b5c0e901da 0x1f1a15ac2b50566 0x15d62e584fd0a7e 0x244a2bec0d7052d) (w 0x2a8c344458f828e 0x135c3f087bd0b1e 0x16042e387e50ec2 0x1b7c3d085450f2a)))))))) (q (q (q (q (q (q (q (w 0x178e2c08aa28b27 0xfac3d68b650df1 0x2c4407780ed0e26 0x1a240a3807b0206) (w 0x1e542c980c10bc6 0x15143d087bd0ec2 0x135c2e387e10fca 0xb2c18d43eb8dbe)) (q (w 0x41434488f1026e 0x1f2c33480d70f5a 0x3b43f084d70f7a 0x276c13a88d08b27) (w 0xbe42c945e38a4a 0x135c3de85e30e26 0x1a222c9c5250fc2 0x164c0a385e38c46))) (q (q (w 0xfac26b87e10f7a 0x1ef425f87a08b27 0x12fe1f584d70fc2 0x159434445938b26) (w 0x24822b2c2f900d6 0x35c334805d09d2 0x9d448e82ab01a2 0x164c3f086070b92)) (q (w 0xc7a2e4c4bf0a4a 0x1e841268607825e 0x172438982f907d6 0x18ce3f084d70f7a) (w 0x238c06885650cd1 0x1c4c319810301fe 0x164c25f85250b92 0x1f8426b87bd07d6)))) (q (q (q (w 0x11442568a5c87d7 0x3dc3e58a86897f 0x5fc55081da8acb 0x164c0c782a08b27) (w 0x164e395871305ee 0x3bc2c986230dbd 0x51c344812f01c2 0x35c08281490e56)) (q (w 0x172625380a28b27 0x188e06b80d10cd1 0xe7a319cb311045 0xbb40fb439f80f2) (w 0x18743f1820b057a 0x2342105c45304f2 0x1f5a15ec59f0b82 0x19a2176c84116e2))) (q (q (w 0x19a2229c07300d6 0x1f0230ec0ed01d2 0x29d2228c451095a 0xaf430e466b8966) (w 0xaf606d80ff020a 0x5240a385e30e55 0x178e3bf86df057a 0x4c40a487450e55)) (q (w 0x1a0e165858f0d12 0x159607f85650209 0x134c5548a6f0d06 0x19ac43d85e311f6) (w 0x114606d877f08a2 0x40454684fb073d 0x114c0a645e381b6 0x135c36183130416))))) (q (q (q (q (w 0x36c08082bd08a2 0x20424589e88417 0x23ec227802d1382 0x114426b814514ea) (w 0xb606d8101057a 0x178c016820b0e55 0x13645438100805b 0xb62f1802d01b6)) (q (w 0x20601680ef0e25 0x23ec07682cb14dd 0x1cac17b80db0636 0x20415e802d025e) (w 0xdb453184e28103 0x29d447d861d093a 0x4bc2288081028a 0x2d02016c2bd005a))) (q (q (w 0x20613a80d701a2 0x284426483910f41 0x1d3c3cd813b12ba 0x1dc2105c02d0ee2) (w 0x132c395802d1422 0xa741398b30857b 0x1e9c12082cf0542 0xbdc3a7879b0dbe)) (q (w 0x132c50844518266 0x164c26cc77f0993 0xb43b8861d00f2 0x1a24591872a8bc7) (w 0x224c3bf81470292 0x130433b812f0f42 0x344334838f08f2 0x35c01687710c3a)))) (q (q (q (w 0x10cc0a286888cd7 0x1e8410584e30e56 0x1c4c3bf84a7025e 0x414077861d0b26) (w 0x1fc0168771151a 0x1cfc543420b8cd6 0x10e43bf466b8202 0x187407b85930d07)) (q (w 0xb43b8812f0cd6 0x26b43b840f78aca 0x10e43b84565805a 0x142c25585728873) (w 0x20dc463823d059e 0x1c4c17b87a70146 0x1a240e7812f09d6 0x163c08080ff0e56))) (q (q (w 0x24c42b2877f1522 0x60430e86690f16 0x1d8407b816102fe 0x262401687710416) (w 0x298c0a282bc8147 0x129c105812f09c6 0x20ea07bc02d0ee2 0xd4c1ac87a9099e)) (q (w 0x1e6c17f846308ba 0x82c3b0803b0182 0x344334802d0ee2 0x52439580a301ae) (w 0x1e9a0e7c0f70efe 0x19342c6871316c2 0x130426787950922 0x111c3d485f90932)))))) (q (q (q (q (q (w 0xbfc3a7879b0b46 0xdfc33287a0847b 0x1e5412284c108f2 0x8f4589878b08e6) (w 0x1874060874f05fe 0x19a41058761025e 0x52439580d701a2 0x3dc3bf81470d12)) (q (w 0x28c0e784a30956 0x268207bc02d0ee2 0x40a0e7c4490896 0x34430e8a8701ee) (w 0x1172051c0a301ae 0xe9a07bc463039e 0x168c21185ff0806 0x1a2422e80f7060e))) (q (q (w 0x114c06087130982 0x3fc02c8a0d13d2 0x3c3cd87610206 0xb43b880ed0076) (w 0x82e0768a7e839f 0xe1a11ec275102d 0xe9c1ab835902ee 0x10c43d04177920e)) (q (w 0x18a43248176848b 0x46409541778ca2 0xe9c0bb8405013e 0x12ac2518131048a) (w 0x1c4c4f484c1060e 0x114c0248689047a 0x1d840e7810300b2 0xa043a7879b0416)))) (q (q (q (w 0xec00780a30dbe 0x3e016877101da 0x22204fc9850f29 0xe34185408987e2) (w 0x15fc3ca87c90b96 0x11342fe818f032e 0xdfc1c6809e8233 0x178c08c84c108f2)) (q (w 0x27e17c80a30dbe 0x1cc1d382450d11 0x5f406b80fd00b2 0x11e41bf89850f2a) (w 0x46605186df0d86 0x1e8422984310d11 0xe941ff89a10152 0x2a63cd8059074e))) (q (q (w 0x4ae29d85bd08f9 0x172c07e80a906fe 0x63c0cb857f0f2a 0x11342fe85db0082) (w 0x46426085fb1066 0x28c36f800f0c46 0x1d8417c802d0ee2 0x6c228409f813e)) (q (w 0x28c04f80e10c3a 0x186c0fa878a813f 0x9cc0ca890d1342 0xa8413485a90b56) (w 0xc1c26784cd053a 0x18741cf801b0ec2 0x2a4408287cb01c2 0x1d3c3cd84cb0efe))))) (q (q (q (q (w 0x28c36f800f0c46 0x27c395802d0ee2 0x2a618387b4813f 0x129c3b8411981c2) (w 0x27c08c80fe8263 0x1c4a04fc00f0c46 0x3c311809f143a 0x27e53184e0801f)) (q (w 0x129c1f589a90efd 0xfac3bf800f025e 0x46601687710f46 0x92c344814709b1) (w 0x3c36f812f106e 0x28c395802d0ee2 0x28c0a486828147 0xb43b8800f025e))) (q (q (w 0xb659383ca801f 0x118c58983e71075 0x2e437540a386ae 0x73e0a2882082ef) (w 0x2c4c05185a307c5 0x51407d80c1075e 0x24fc02c805f01de 0x2e4375835706b6)) (q (w 0x13fc379812d0dda 0x7d637c80750dd2 0x221c201883b1549 0x17c2b780b90dd6) (w 0x140c1ad883f1596 0x1d437486f3085a 0x30405142458df2 0x164032805f01fa)))) (q (q (q (w 0x1d409c87d480cb 0x3041d7424b8df2 0x108402c806501fa 0x92c1bf83a110da) (w 0x1bcc1ab80ef028e 0x1be403a86e909fe 0x7d437182450dda 0xd5c475406582ee)) (q (w 0x19433880b90dd6 0x19637c80750dd2 0x1bc428485cb141d 0x6fe0c78197037e) (w 0x192409281cd0bd5 0x18bc20186511076 0x15c42e481c30a02 0x256c37286f30ade))) (q (q (w 0xdfc0df805f06b6 0x1bb449f842d0742 0x1b8437483570b6e 0x1be403a855900ca) (w 0x17e0dd852509fe 0x17c42d8ab50811 0x1b9437985b70dda 0x1be403a86e906ae)) (q (w 0x5dc03286e11716 0x19609d89a880bf 0x1f5202fc05f0ded 0x1bba092c39309a6) (w 0x51c170405f80be 0x1ba437b82650ce2 0x1b8c02f852500ea 0x1be42e6812d01de))))))) (q (q (q (q (q (q (w 0x17e05c849f0dda 0x1b3403b873d0201 0x3bc32781630732 0x1b140d5892b0b9a) (w 0x107c270405f80be 0xdfc26087d482c7 0x17c37886650fee 0x1bda0bbc6f705fe)) (q (w 0x17c37880ef0ad2 0x4b437c405f8996 0x5dc371805f0dda 0xc0413882b880bf) (w 0x10b415341778bba 0x14d437486f7037f 0x2e437584a70dda 0x84c1fb41c38dda))) (q (q (w 0x26144e782a083eb 0x231a109c2f9032e 0x1b8a09bc2f7026e 0x38400c84790272) (w 0x1be403a86f70386 0x15fc27a88a6848b 0x1b8c20b813905f2 0x1b8437b81c30032)) (q (w 0x1be4122807500be 0x10c457684ec848b 0x9141c98b19083a 0x1bdc00c86e30272) (w 0x70c37c80750dd2 0xbe421b86f68497 0x1be40e180190dc6 0x145a15cc05f0dc2)))) (q (q (q (w 0x9941f786c50a82 0x13f41a886710886 0xdfc12583a110de 0x1b8c09c82b909da) (w 0x1bdc05c86eb0032 0xe4c58c80750dd2 0x70c37c82450a4a 0x1c5413f8034857b)) (q (w 0xae427682bd087e 0x92c1d0886f09fa 0x2c6400c86e30272 0x2e42e583930dd6) (w 0x17c37c80750dd2 0x9141bf86f70386 0x168424385b680eb 0x1d437888a70a46))) (q (q (w 0x1b840e1824506fe 0x224052405f80be 0x1d60f2825b1272 0xf7c27081fd162d) (w 0x25a44be894d0d36 0xbfc09d831f0e8a 0x2960c8843c8113 0x17a05ccac900bd)) (q (w 0xafc2fc413985ca 0x214209dc2f9032e 0x70e17c8191849a 0x91619d834f0025) (w 0x53a125c35f0cb9 0x35212dc7a91106 0x28ec456427f8932 0xaf606980d48573))))) (q (q (q (q (w 0xafe2278929119e 0x195a170c0ed0931 0x34406a42f784e6 0x2b8c1db43019496) (w 0xd3e1828a068677 0xd6e23b844710c9 0x3521afca8d0db9 0x8c6533838d0462)) (q (w 0xe341ad84c11139 0x18621adc4a70b96 0x1e441a7863907ba 0x169c225835b004e) (w 0x21943eb881b08c6 0x1d243cb80cd094e 0x1ee406a435b84d6 0xe1e07680e90c1a))) (q (q (w 0x1e1c1a8869706bd 0xeb43c88a71114a 0x2a0440d435f870e 0xdac23287871326) (w 0xe7e060879106a2 0x5c41db840b0e71 0xe3c23c802b073e 0xeb41af860d00e2)) (q (w 0xd6c3b6896f070e 0x1e820b8c75d0f42 0xd7e3bd835b8032 0x12cc1b2417182e2) (w 0x1f2c10580d486cb 0x17c0a483879432 0x138a1cfc75d02e2 0xe1c3ae43af87fa)))) (q (q (q (w 0x2a321e5c17100be 0x224a1f1c0d101d2 0xe3c07684790982 0xa5c17287a087cf) (w 0xf9c06a80d702fe 0x1dec55e876d07c6 0x5c43ae805f025e 0x1db20b8c3cb073e)) (q (w 0xeb43c843e39126 0x224c0cb80e10eda 0x132c407829b053a 0x4bc0b886dd060e) (w 0x1d741cf877b0796 0xe7e03f895482e3 0x1b9c4e3827d01a9 0x3bc22783ad1726))) (q (q (w 0x1d7426583e30797 0x4bc3bd81710e1e 0x1dec25389d687c7 0x2e4c4e380d487cf) (w 0x1db4077844f0646 0x1d741f1807f07ce 0x1b9a1f1c1710e1e 0x35413e8a6708ae)) (q (w 0x3bc105867711c6 0x5c4387875d07cf 0x3c406a43e387c6 0x5241f343ef81e6) (w 0x5c438783e307e3 0x134c20d41718eba 0x13cc2d843f78712 0xff62e780f1116e)))))) (q (q (q (q (q (w 0x12021ffc00f00bd 0xa41e744058b62 0x106e1f5877e8813 0x1c4a031c57b00c5) (w 0x168c42b441f908a 0x1c4c30186fb154a 0x21cc380841f0e0a 0x17a20fc8e90e0e)) (q (w 0x295437d82fb12c2 0xd2c06c87130c06 0x1c1401e80ed01d2 0x113c2e285d510e6) (w 0xd2a17dc41f0e06 0x108e22789d501a6 0x108c3d280d91149 0x113c43988e90932))) (q (q (w 0x1c0c01e82fb0847 0x174c38942fb883e 0xbee20f870305f6 0xbea171c2e309d9) (w 0xfaa20fc3eb100a 0xb940074437900a 0x35c0778652801f 0x171413a82950602)) (q (w 0x9fe1f7827e85cb 0x1a12211c0ef0845 0x117c0a180c11482 0x6cc223834d0982) (w 0x22dc327847d08f2 0x50e0778357007a 0x14bc155826915a1 0x171407787dd0286)))) (q (q (q (w 0x50e439875d02d2 0xd3617d803d0845 0x1e1c39381430eda 0xb9402f86dd0ef6) (w 0x23a42a282fb083e 0x50c30187a08287 0xd0c41784ea8287 0x6cc40642e58b8a)) (q (w 0x18a0d9c27f0666 0x22c430486fd0576 0x1f84154832b061e 0xac23c85c108aa) (w 0x17140d7882f08fa 0x18e17281b311c6 0x122c2bd8af70bdd 0x182437e84d51162))) (q (q (w 0xe4c3f0832b061e 0xa9450b85bb04f6 0x18c11e82ab0c9e 0xd3417281b311c6) (w 0x50c20f82fb0b8a 0x18e17d80ef11d2 0x268a0a1c26b1605 0x29e441380e1031e)) (q (w 0x9fe07680d4835f 0xaee2e28a310835 0xe414e82f70541 0xc1c03142e58532) (w 0x6f613581bc85ef 0xa7402f82691181 0xbee070856b14f2 0x2b321a6c8c100bd))))) (q (q (q (q (w 0xd5220fc24d0c0e 0x16242c3864508ea 0x17ec2fe85a10bb6 0x1dcc20f84c10db6) (w 0xe42a1853d0eaa 0xb2c17d87770532 0x1dec2e285d500c6 0x93418c86d30e3a)) (q (w 0x1514369871d0ef6 0xaee17b82bb019e 0x34009801703d9 0x291406a400d896e) (w 0xbde13f817c83db 0xaee15d8b4d0835 0xbee260813509bd 0x29ac06982e10691))) (q (q (w 0xd5622787f114b2 0x2024031441f819e 0x108e38f85450d92 0xcca17dc2fb08ed) (w 0x4fc3e586750f5a 0x129c1cc8885025e 0x21cc38c842d05f6 0x1c9c2e2842300be)) (q (w 0x1c62211c2bb094e 0x108c2de8815037e 0xaec0318299094e 0x1c6c211c5450e4e) (w 0x26ac02f441f883e 0x113c1c982fa887b 0x1c6c25884b912e2 0x10b424e85c50846)))) (q (q (q (w 0x1c9c15d88730e32 0x25aa17dc72b083e 0x18c17d8a4f0afe 0x3a40be42fb8576) (w 0x250c02f42f785ee 0x12741aa8130883f 0x10b41538603007a 0x180c43987610f42)) (q (w 0x245a153c2fb0576 0x2ac33e42fb91ee 0x93441c82ba8157 0x1b5415387870847) (w 0x10fe2e288e70a8a 0x18c1358ad1054d 0x174408c805f02d2 0x4662a286df087e))) (q (q (w 0x110e36783570da1 0xa9c15d84c90ed9 0x114421182a688a3 0x108c44586d08847) (w 0xa9c15d84510a8a 0x9343ec80628847 0x50422885450d9e 0xaee21182bb054e)) (q (w 0x198c07084c11065 0x12c43e28393151e 0x113c45283551532 0xc4c06785c50576) (w 0x10fc27f8063054e 0xb8406a40638232 0x113c06c811981a6 0x18e43980630576))))))))) (q (q (q (q (q (q (q (q (w 0xec2153c9e713f1 0x104a15dc0170026 0x2502028c39300a2 0x6b457c81dd09ee) (w 0xec6236868486ab 0x104e25884b90575 0x63c59e8217100d 0x2c41a444238a42)) (q (w 0x2c62338a6b0936 0x11a221dc43b0575 0xf362ef84b1079a 0x296221fc58112d5) (w 0x1146209837186e2 0x1962229c6030dbd 0x11561d68a6701da 0x1b1a236c3db07d1))) (q (q (w 0x1d4407f447381d6 0x265c05b83e888eb 0x1b7c4b784b50c0a 0x11de3a887f0816f) (w 0x1fdc2c4816f0fb5 0xc1c4b5844d06e6 0x11dc01d89c70d8e 0x1b6436584cb0d36)) (q (w 0x1fc405b86d3089e 0x1b7422c8a890daa 0x2aa42a989f682df 0x114c1c4845500e2) (w 0x127e3fb86d688ef 0xdb4265830708aa 0xf2c3a886c708d6 0x2dc369844f0dba)))) (q (q (q (w 0x11561c48ad4816f 0x2dc003847706d6 0x2de36f816f16ae 0xfbc20284570cb1) (w 0x105420689f90d1a 0x14c410883c707a2 0x5be1c685cf0746 0x5be0b785bd13c1)) (q (w 0x17c3a8811d08e5 0x136c24e8a7508d2 0x1b3c21684cb145a 0x263a08ec44f016e) (w 0x2dc367811d025e 0x2262658088816f 0x4763a889290dbd 0x9ac14e80e10932))) (q (q (w 0x2ec3e0830700be 0x47205dc44f09de 0x132c3a0411d889e 0x11e402a8818880b) (w 0x11ce0778491142e 0x167213cc27900bd 0xc7a23bc58912f2 0x80c46b44d99672)) (q (w 0x83e2a0820e8407 0x17a26dc0ed0759 0xa3c02f417982f2 0xa4e149805e851f) (w 0x17a156c2ad00bd 0xb7402f42918522 0x36e06d805e85bb 0x37a14bc29700bd))))) (q (q (q (q (w 0x34402f40df8502 0x35e06b805e81a3 0x17a0bfc17f00bd 0xa3402f427584ea) (w 0x9de13b805e851b 0x17a0c0c18100bd 0x61c02f4185830a 0x636140818c830f)) (q (w 0x17a270c87500bd 0x23ec02f44f591e2 0xba6174805e8a03 0x17a281c78500bd) (w 0x244402f4509923a 0x1496486805e8a2f 0x17a297c8fd00bd 0x260402f4535935e))) (q (q (w 0x14e629c805e8a7b 0x17a27dc4fb00bd 0x29bc02f45438f76 0x15963f5805e8a8b) (w 0x17a24bc49700bd 0x41c02f457b93a2 0x163e56b805e820f 0x17a2c9c9eb00bd)) (q (w 0x37402f45b794ea 0x16ee14086ba81bb 0x17a2e2cabd00bd 0x194c02f45c99216) (w 0x174e47c805e8b9b 0x17a2f1c7d300bd 0xa0417545eb8e66 0xbae2d9805e8503)))) (q (q (q (w 0x17a115c22b00bd 0xc8402f415982b2 0xece1d9805e8643 0x17a0f9c1f300bd) (w 0x2402f40b5816a 0x8f611e805e8013 0x17a2bec57d00bd 0xe1c02f40818102)) (q (w 0xc06180805e870f 0x17a1cfc39f00bd 0x13c02f400f801e 0x17e107805e809f) (w 0x2d12107c9a110cd 0x16843d483730512 0x17f42c485870bf6 0x13e42c0815e8513))) (q (q (w 0x9962e882648b67 0x44a21dc4350875 0x2994118448f891e 0x113c3e64231871a) (w 0x11bc45a843a8bff 0xe3446a87948c0f 0x1e2c0b8860706fe 0x173c544839d0cd2)) (q (w 0x181e096844f138e 0x181c00a85ff07f9 0xff406983648bff 0x33c1a54015802a) (w 0x113c4e382991602 0x1e5200ac0150bfe 0x113c12288b5079a 0x33e51784d10d66)))))) (q (q (q (q (q (w 0x2a9a122c4cf0c89 0x16bc23480b1071e 0x28bc26886b3019e 0x643ca40b1889e) (w 0x15fc20b80cf8e42 0x2bc34e804d07ee 0x384237870908d2 0x11fc21a84ef0712)) (q (w 0xaea00ac015089e 0x113c40880150162 0x1362278810802b 0x15bc31a86470b65) (w 0x133c26689930aba 0x11fc4818012815f 0x119c1a480ed071e 0x113c58080d3000a))) (q (q (w 0x113c234804d002a 0x5c074847e800b 0x5600284b3095a 0x5e1db89e90811) (w 0x136227836b021a 0x1c9a00bc465002d 0x2bc3fb40b182e2 0x1c4c3c587a1060e)) (q (w 0xf40268039073a 0x1e54227846b06a2 0x13bc42c85cf002e 0xaec21d85b109a6) (w 0x12b425a844f007a 0x1600a80050966 0x5614d85a912cd 0x5e33d817f0af9)))) (q (q (q (w 0x162436d894d14bd 0x1b4449185fd0b0e 0x10cc3988765002e 0xe8a00bc76d0cfa) (w 0x14fc27e858300a2 0xe342e58017073e 0x51409c82990d52 0xe1c3fe84cb060e)) (q (w 0x1fdc3b340178626 0x1ff418384cb002e 0x5e3b68313070e 0xa4a026c20d0b05) (w 0x65c00a40518b6a 0x654072829e802b 0x43607680fc815f 0x1f5c136826f0005))) (q (q (w 0x18402d885f15c2 0xbca001c1690396 0x50456989c50482 0x88c112884e80c3) (w 0x89613c82908447 0x2daa120c3ed0979 0xe2c15d426f8942 0xdac25f84b30e5a)) (q (w 0x118406a807114ba 0x902179c44f07aa 0x11e41db84130916 0x1c4076838f08aa) (w 0xf5423080d505e6 0x9061b5844f14ba 0x47608e89e91485 0x130418380bb093d))))) (q (q (q (q (w 0x11d205dc6dd023a 0xdfc15c86d7068e 0x173c07784c114a6 0x1b7405d86c7144e) (w 0x19bc24686c88177 0x1b7405d81470292 0x47601f861a8177 0x222179c4cb0d35)) (q (w 0x1b4c1b2c6cb0db2 0x2dc36e436b8176 0x2ec369836b0d92 0x132c42e86dc816f) (w 0x114c36480630dae 0x10ac2f683848177 0x16042cc83fb085a 0x17bc432813886d7))) (q (q (w 0x64369836b0ada 0xae42ec85a3008a 0x1b2c36c8899115a 0x67a1b5c0b70da2) (w 0x81418c4045808a 0x1b220cfc2470b36 0x81636f836b10ba 0xdae05b8a110da1)) (q (w 0xfa2102c2050db9 0xbf435c43898aee 0xe2e00c86de85fb 0xf4c2ec858702a1) (w 0x7ec42041518bde 0x641e186d2873f 0x2dc36886cf0dba 0xdac36443a38dbe)))) (q (q (q (w 0x11b431a436b8746 0x13cc29d862d0726 0x15fc2c3818f0342 0x113407080410bb6) (w 0x20cc17e87d10bfa 0x1b241b586d31152 0x1b2c36c82990746 0x1b5c36e85cb09fa)) (q (w 0xb2c59a41a1840a 0x1ea42c381510fbe 0x176c17e85fd101e 0xf6c2bb82ff0bf6) (w 0x49427983e9133e 0x172c27f86cb0db2 0x1b1c07786df0dba 0x1b2410286d70342))) (q (q (w 0x49450886d2824b 0x49605b86d10d92 0x19b431082e71499 0x68436380ef024a) (w 0x81436b868d0dbe 0x27cc0d88aee824b 0xe340b7820d0832 0x14fc27e85cb0b06)) (q (w 0x49610286d7024a 0x19644f9836707f9 0x10ec15382fb076a 0x14fc27e868d145e) (w 0x1b4a0a8c38d0b96 0x4940a8816f8996 0x436035810c82a3 0xc640c483150dbd))))))) (q (q (q (q (q (q (w 0x2a8c26c85f501de 0x6863378b6d0862 0x3bc0a382e305ed 0x130434681a10b96) (w 0x1b740a886cf024a 0x26c36941518d92 0x2dc36886c902a2 0x4b436f41518012)) (q (w 0x546092815102de 0x181401a83890be1 0x14ec1c986df0272 0xa842bf8269031e) (w 0x1b4c3db8a33053a 0x13f409284cb060e 0x3840a886c70b96 0xd405a82f682df))) (q (q (w 0x63c29d83930dbe 0xa74150857f04d2 0x1b24454841714f2 0x130434680e102de) (w 0x1b1c2e584fd024a 0x131c1c8416f82a2 0x1b2c36c86d30986 0x68636486dd024a)) (q (w 0x5f427983930169 0x130434681a108f2 0x1b1c2e584fd024a 0x1b7c54a816f02a2) (w 0x1b2436380b70da2 0x6436940b582a2 0x2d409286df0996 0x7404e8068816b)))) (q (q (q (w 0xd4c30f8463127e 0x23840f184a50792 0x57432d862f03fe 0x1b5c2c086cb0db2) (w 0x1b1c05b86d1085a 0x130426184c708e6 0x1b2430284f080d3 0x10c45c6866e813b)) (q (w 0x7fc2ce8151883a 0x112c091415d8b02 0x116c1d483a1003a 0xe541a9842908c6) (w 0x57431b863b0546 0x1b4426086cb0db2 0x2e3c04e4123816e 0x10a421887df0cde))) (q (q (w 0x48c2cc86df083a 0x160426086cb0db2 0x13040a8409d8da6 0xa8a0a8c1250247) (w 0x16740aec59903fe 0x160404e83c102a2 0x13fc09280690da6 0x2cb2034c0b50dae)) (q (w 0x1a41df842102ba 0x1b5c2c0812509fe 0x16044df4069816a 0x1de204ec3030dae) (w 0x5462c084770432 0x49426581230da5 0x1b5c04e806902a2 0x190c18d4069816a))))) (q (q (q (q (w 0x1a603486dc813b 0x48e26684cf0789 0x78c2d0864702bd 0x2c720aec9bf0bf2) (w 0x67c0ae815107c2 0x1b220a8c58105fe 0x1b4c36e81510716 0x1b6426584cd099e)) (q (w 0x1b5c09284ff0d96 0x1b7a034c069016a 0x1b7205ac5c7142a 0x51c337883704a2) (w 0x63c4824125825e 0x105c15086d70afe 0x1b1c45480e103ce 0x22a20a8c7d508f2))) (q (q (w 0xe4c36b866508e6 0x1b2436e815106fe 0x12bc1f484d30032 0x54603486df096e) (w 0x10642780410f6d 0x544369860100d1 0x5461bf886c80d3 0x176c4e484850bed)) (q (w 0x16642ce823f0c8a 0x31c30d415d964e 0x141400f80a302e6 0x14c431384f714b6) (w 0x10942e586470c96 0x5742bf85810dae 0xea41d0803f06fe 0x2dc36886cb0db2)))) (q (q (q (w 0x200200fc0690daa 0x28a42f7403f82c2 0x1b4a051c5d90b42 0xa4205ac0b50176) (w 0x100401640bb926e 0x18ac11088d50b02 0x1b5436c84f910ba 0x912016c6dd00d2)) (q (w 0x216c3d482cf047e 0x1d140ec845b1392 0x10ec118835105fe 0x1b2c01686d7145e) (w 0x2dc36880690daa 0xd94369839d0dba 0xb436b40c78266 0x10ec3378a2f027a))) (q (q (w 0xd94369839d0882 0x127409284ec805b 0xb41b286d3018e 0x27411385fc805b) (w 0x267c17e813305fe 0x128c255802d0982 0x1b4436586d9018e 0x13a016c6dd016e)) (q (w 0x2e34047849d0bce 0x1074218866f028e 0x1b741fc84d3003e 0x110c1ec86df0ab2) (w 0x1a436a802d0d9e 0xd9436980b70da2 0x12bc006408f816a 0x2a8c2c3801e801b)))))) (q (q (q (q (q (w 0x1b5422186dd0862 0xb436780690ab2 0x27fa04ec0b5016e 0xe8400f84031676) (w 0x1b3c22185590dba 0x2dc03486d5005a 0x25440ec401f816a 0x10745c684c105fe)) (q (w 0x3404e866f003e 0xd9436986df011e 0x26b4369400d8dba 0x1b7c05b86d10032) (w 0xa42006c00d0d92 0xb613c801f8272 0x1642034c17f052d 0x9a4147408f8082))) (q (q (w 0xc1457d884e813b 0x2de2c08b50816b 0xea41d0801d0239 0x31e2538702803b) (w 0x4761e383d10975 0xd242b5838f14a5 0xbac27d8543000a 0x14041d985c50482)) (q (w 0x4e43bf4005889e 0x1c2cf8545107a 0x140422780db13aa 0x123c24b4005800a) (w 0xecc2a2834905ba 0x49606d85010b6e 0x122c2f181390979 0x52402589e914a6)))) (q (q (q (w 0x36c0768a490202 0x4f62db850107e6 0x4f409283750009 0x4e405d40058a02) (w 0x1c14070830707fe 0x2ee06b810101de 0x13d2092c1e10019 0xffa05dc0bb001e)) (q (w 0x35c05d81490ba6 0x641ff400b8016 0x9e400f83fe8177 0x2c05d86a101a2) (w 0x7e301841a8017 0xac37e8b0f0ac9 0x604190415d88f2 0xe9c3b98067001a))) (q (q (w 0xe640258055110e 0x1d54218801106fe 0x12ac1a9808282bf 0x162412485db0fbe) (w 0x166404685fb0b0e 0x17bc382856d060e 0xcac34d8b0f0a6a 0xac0ae84c10dfa)) (q (w 0x1dec218815f08f2 0x4e43b187770eaa 0x2641be84548107 0x1dd42bf85cb0b06) (w 0x130400387f70bfa 0x3b41c784790dfa 0xdf422a891882bf 0x1c41c780070456))))) (q (q (q (q (w 0x1c14183815e82df 0x574195877b0a6a 0x41ff8083071e 0x51433f801f01da) (w 0xa3a00fc0050016 0x12640e585c102c2 0x3b402c806f001a 0xe5c0d1853a8107)) (q (w 0x14bc1cc85cb02bf 0x7243ce8b80833f 0x67c147818f04ee 0x3411b87550022) (w 0x13f40c7815e833f 0x67c0b08207038a 0xe642e58007001a 0x7541aa419f846e))) (q (q (w 0x1dcc13b8357051e 0x20c0cf805f058a 0x1d540088335046e 0x3c07687630416) (w 0x67e13b828e8107 0x19c0b0867f0f3a 0x8dc0cb8b21038a 0x15bc25181cc8343)) (q (w 0x234027859d0ae2 0x2e433f87730862 0xb14130877b0562 0xcd411b81a1001a) (w 0x1c140418775001e 0x3b400880010a6a 0x20e3b1820b0eaa 0x1dcc1478357007d)))) (q (q (q (w 0x7da01fc0b904ee 0x1d54008803f16ee 0x8201fc2990416 0x2c4c22f81c70956) (w 0xa3c060816101ee 0x9a42d587770522 0xe04150829b015a 0xfc0068197002a)) (q (w 0xbbc10587550076 0x72c127877a8043 0x43407d867f00b2 0x24c0f7403f81da) (w 0x93c33f806b00ae 0x72c0e3818f0ef6 0x13f41cc85cb01da 0xfc06088b90ee6))) (q (q (w 0x24e105875502c2 0x144419489250a6d 0xffc2f7815903ea 0x19fc223845d093a) (w 0x24c16180670b86 0x1dcc27e818503ee 0xfc060828d1172 0x172c003801102c2)) (q (w 0xfe10587550732 0x172c07687ff051d 0x843ba803f0732 0x76a01fc7630106) (w 0x24e0d6852f02be 0x24c056c1611171 0x17c07d87730182 0xe6401f800d00de)))))))) (q (q (q (q (q (q (w 0x3b401087750b96 0x1d8c10587550106 0x172c1cc812a8043 0x272c006403f81da) (w 0x3202fc05900de 0x543b980938302 0x15c060837f1172 0x17e0b0805f01f6)) (q (w 0x340cb809d0535 0xfc3ba805f133a 0x209411a82330452 0x20c17780ed0042) (w 0x863b1820b0eaa 0x3ec06080ad09c1 0x8f40f980490ee6 0x3b400880210e0a))) (q (q (w 0x20c3b1820b0eaa 0x3c002800b003e 0x9e414940058176 0x223c1d8400b81a2) (w 0x14d4195815c801f 0x4e429e808101de 0x1200fc5cf16fa 0x3440164021935a)) (q (w 0x7b40c3857c805b 0xfe0a2802d0272 0xd3401889350601 0x1d2018c27509c2) (w 0x1c03583110122 0x2c844cc4049828a 0x92c5168649098e 0x28f43b3405f885a)))) (q (q (q (w 0x9d429a829505de 0x4fc033805f0e06 0x1da401d867d1246 0x7cc018405f8eda) (w 0xc63ce83350092 0xc201fc03f0bd5 0x1d4c02f803f028a 0x3400080ed027a)) (q (w 0xffc0108b7d0272 0x18c43b64031800a 0x15142808753007f 0x4e40028031020e) (w 0x10f2018c02107fe 0x1c0a024c0db027a 0x12426b801f002e 0x1401883870272))) (q (q (w 0xfa00bc02107fe 0x129c3a9401f894e 0xe1c00fc01f0043 0x7a018c4d701ba) (w 0x2a3200fc4d701ba 0x11e201fc06904fe 0x3543f3816f0dfa 0x7c01f80d701ea)) (q (w 0x4e40168031028a 0xf426b80dd0262 0x1600280171192 0x145a00bc0d10449) (w 0x3b43a6401f81de 0x514584402d81d2 0xfe12b899c8063 0xcca024c06f0019))))) (q (q (q (q (w 0x3bc075865511c6 0x103c04b405f80c6 0x79412f81e9014e 0x1c4a033c073028a) (w 0x1e541ce805f087e 0x17e301841b00c6 0x1e2c38989530019 0x1d842a483e7159e)) (q (w 0x180c3ca858100be 0x4bc21c405f80c6 0x180c20d845900be 0xc7202fc6030f42) (w 0x1a6227859f0c3a 0x3bc272852d11e9 0x25ac389406f889e 0x1f843d0858100de))) (q (q (w 0x1fbc034841b0f2a 0x171c301805f0ee2 0x7ac389406980c6 0x1f9400683cb00df) (w 0x180c3b8879500d2 0x17c03180050b8e 0x1a646685e880bf 0x1d638382410e01)) (q (w 0x1c1438086310e1d 0x1cd4429877e8107 0x20c47a82a5061a 0x124c081814902b6) (w 0x13043f384d5158e 0x14c2968a53151e 0xd2c07681030292 0x1c02029c32302b6)))) (q (q (q (w 0x22b42b940838e82 0xadc1f285a50006 0x3434b86ff15c2 0x79410b818d007e) (w 0xf8a001c0050002 0x2543e1818f1132 0x3045cb869b0006 0xe7403a87090202)) (q (w 0x20c3f384790482 0x1c1401886730996 0xd2c07681030292 0xfa001c32302b6) (w 0xfe00281e5031a 0xe02985cf0005 0x14e33c89270695 0xc8c02982e10005))) (q (q (w 0x17a419885ee8007 0x20e0ee800c80a7 0x1c9426f84a91189 0xac4007881b05b2) (w 0x126c0ee87b1001a 0x4c28785150906 0x4bc00083f51406 0x27c02980050182)) (q (w 0x32048c4cb025e 0x143c28a81dd161a 0xc1c3bf80531406 0x14e00281490122) (w 0x1a043ba84050ead 0x2aa423c837f00a6 0xc41708abf1242 0x3b408181490202)))))) (q (q (q (q (q (w 0x1d5a029c4670006 0x137a048c6810e82 0x2314254800f801e 0x4183896b129a) (w 0x206c3eb82010db6 0x13041708091000a 0x40c09780310006 0x14c07681010182)) (q (w 0xc1c3fb877a8123 0x40c0a482e10eea 0x3a04bc4c101da 0x1304081812f0062) (w 0x244076849d012e 0x27a007c003012e 0x12c400940918996 0x2443bf40978972))) (q (q (w 0x3c5548053012e 0x40c0a4812f0062 0xfc04a400f81da 0x63c37a8057001a) (w 0xc1c054844d01c6 0x130401d80050002 0x206c16887d71336 0x1412080c10062)) (q (w 0xc8c3f384790982 0x3c07681010022 0xc8c06a800f8006 0xc653380d48023) (w 0x26fa01fc0a505d9 0xc244d840538566 0x24642283ea80af 0x2d2204ac5cf12f5)))) (q (q (q (w 0xf417b409780c6 0x19e0038066813b 0x6ca04fc0630679 0xd1412d40ad87de) (w 0x2ee12e800c8173 0x3206ec17b0019 0x98400640f582f2 0x41e2a5800c81f7)) (q (w 0x32086c54f0019 0x1534006412b8a82 0x4e62a3800c8263 0x3209ec2590019) (w 0x1fc006407b80f6 0x1de03b800c80ff 0x32036c06d0019 0x694006413f82fe))) (q (q (w 0x56e0d3800c82b3 0x320aec1ad0019 0x60c006415f8356 0x5e60eb800c82df) (w 0x320bdc1a90019 0x77c006417f83b6 0x6060dd81b6801b 0x15520c1c1bb0315)) (q (w 0x6ec2a941858376 0x62e03f83b8830f 0x1c7c38c82410e35 0x1dc27580d4831b) (w 0x68e2e78a468343 0x1c820d2c23b1365 0x2c920d3c06300be 0x12406a41a980ee))))) (q (q (w 0x168415784788357 0x17e40d6c0e10982 0x160418387b70fee 0x6ce024800e8363) (w 0x113c5298a8f14ad 0xb4c59a41b78b9e 0x71603d81028377 0x103417d89f901a9)) (w 0x160c29f84fd041a 0xe5c38d0b96 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,7859258837434016759862),(2,1581108),(4,127008962437172),(5,11007057972),(6,1044931881714384936),(7,7859258837434016784516),(8,959382182303957124),(9,119860593524871),(10,463909248687333417),(11,12617670708),(12,16980385985),(14,123615616863447787264712722),(15,135252212572212),(16,954873078675644488),(17,26391030702085),(21,16845947030),(22,136349576364152),(24,127007082987652),(25,896314743211597958),(26,1139545960823349426),(28,1491011),(30,163),(31,262463237633904826038840754182),(32,34088551882759),(33,56631425687559),(34,262464748901864310168371920935),(36,9195020328),(38,127008962625737),(39,6936430685860395556916),(40,135800693096500),(41,7382474811),(43,8188207151),(46,11208491143),(47,2040001),(48,2150175605558407404426254113800233),(49,2040039),(50,6510313537),(51,869289845570240645),(52,77380587633862830148198610),(54,79723788034088),(55,1135007168568139817),(58,959366782899519542),(59,9195003944),(61,9731907624),(63,13490004008),(64,9076694401207132921908),(65,1044926384022028328),(68,58280626372673),(69,262471700889463932931291660305),(70,508966136420106257),(71,16948995738812707946740435164724346884),(72,2040033),(73,125905154768936),(74,824256599484973119),(75,1139547601768284214),(76,1108008667461501078),(77,53332018733109),(78,15503966340),(79,71939609689777462985670839),(81,9335043396577402855492),(82,247725470450524196),(84,6308683798),(85,64078381538763922316124201),(86,1040432129035501681),(87,30239925542919),(88,7516782656),(89,8523427206779299446931),(90,67073900716079),(91,62129319690278),(92,279806488881108985259024113708),(93,106114751766568),(94,3691421718),(95,100615649919123),(99,954863183070994486),(100,55528894382085),(103,126458937524288),(104,10000425012),(106,9798992004),(107,10000310324),(109,14295408692),(110,95118829854760),(111,954845044417790005),(117,12282232967),(122,95118829191208),(123,32039928803546089866297350),(125,106114751537192),(131,136904835899432),(134,136904835670056),(135,14647097636781151133702),(138,70126110207823587592184006),(140,1040448626005024900),(141,35738289045525),(142,123160135106767),(145,1837526928459399234),(146,1044931881580167208),(148,1035941177416278183),(149,128108608659496),(150,139103321989303),(152,128108474212392),(155,62126769496081),(156,128108608430120),(157,495452588222111785),(158,97318524297256),(159,90718635196456),(161,454899300183744553),(165,62128917176382),(167,262470492037476332793527459884),(168,896271856888782856),(169,218259904036963),(170,125359158239381),(171,33854018585804027250196524),(172,96218475716648),(173,127005338427432),(174,127004801294376),(175,127005875298344),(177,436900846203641888),(181,454917444138770437),(183,125905155432488),(184,12952928328),(185,88255311515560969450618884),(186,50583239294995),(187,32989308706842),(188,128104178720808),(189,100616522227752),(190,1040453570586132612),(191,792724804889280552),(192,1035923583015108649),(193,1026915284114505769),(194,1049465172316979241),(195,1117020816129425449),(196,16845553726),(197,1044945627757707304),(198,864746109674258496),(200,508960088569397289),(207,103366643712052),(208,824250000468918312),(209,12282380454),(210,62129655111721),(211,16710942784),(212,1013427027099820072),(213,80273543823400),(214,554003234219089943),(215,70126220933318519235731509),(216,62129319632949),(217,7859258837433949650984),(218,14899790003),(219,8486461650590938620054),(220,1035927981732978822),(221,508942496181952557),(222,2398355985748178935849),(223,62128917282889),(225,508960088569339945),(226,87970997739560),(229,127008962584722),(231,110513871831185),(232,70126147164285704071454740),(233,860288146155643045),(236,532528),(241,1769972931565568044),(245,56628540252201),(248,8560329692227147202694),(251,102266259734690),(257,508963385963290661),(260,508967236401438737),(263,153826075036863974079881983946091793547270),(264,1044962122311065735),(265,999855746487607337),(269,56628540219439),(270,125909182521479),(273,61026586763311),(279,1035941177416278150),(280,127007553298628),(286,100616455241780),(288,15369674953),(298,277330607695589446404865884176),(305,454896551404675113),(306,8449153783441192722449),(307,105565935509648),(311,262472608211071987804788867116),(314,12282388532),(316,12013690932),(320,864796144500572213),(324,18777495625972224795035747974415597621),(329,97867541938228),(331,103365100077108),(338,104465886920854),(342,1107989974219931700),(346,33539064520726),(347,29140078370836),(348,62129319952454),(349,14631420108),(350,117107988676740),(351,139103322153094),(355,1071984270166999241),(356,1022421581635739802),(367,46733271162933),(368,15503868039),(370,32038821863774984626946052),(372,1153060604707446836),(374,32038969437732522441342982),(376,2292174755704676234238833056997408),(377,794683),(378,14905446628855638204448),(382,62128715735087),(389,9076870067984168173734),(395,1139532216055480416),(401,14295392392),(402,463906499438485545),(407,12282232968),(411,3726625148993387438100),(412,62128917061673),(413,60755828229068605277061152),(415,1121518367771631778),(416,262473514794756239832910438404),(417,16510402707),(419,127007888695431),(422,103366039478324),(423,56628540227631),(429,15101075568),(431,12952928352),(432,633901772900403556802455216264),(433,30225949719762040749342724),(436,8301958181607116439685),(440,1031445275578376398),(441,4169419075902199283748),(443,954875284611965060),(444,1026932878649892996),(445,17614197995914661580137761797780652076),(446,1026937276964839556),(450,1468216364308684806),(451,13490192436),(461,16040706239),(463,270246217769164845),(469,98417364082708),(470,127007888842902),(471,436901396831920160),(478,8560284658432313163912),(482,15053020595190753755202),(487,932334193106534532),(490,117112082866309),(491,7181443145),(492,46733808115765),(494,463924641380319239),(495,53332622811168),(499,13490380960),(501,16913473761),(503,12282159236),(504,123708548587703),(511,2064436),(515,463924644064911433),(521,139103053717710),(523,60477502054422),(527,6936430685860395515956),(529,40878466961410816648955313014438158342),(530,12027736547206319644740),(535,414377899861377029),(539,16711950519),(541,123709689569481),(543,62129319977015),(546,1008928926104912016),(550,51681207705638),(552,1139536614437593294),(554,113812943962247),(568,53332488609865),(572,14899789974),(573,127008492896406),(575,123708951306390),(579,67077591801911),(584,14899888311),(587,10335969332),(610,6510305312),(612,6510256193),(621,127007888842887),(624,103366375276596),(626,1035945025706844294),(627,9335178524913900683425),(629,12282282131),(633,135255031505046),(640,14295793716),(641,1139514621251829812),(643,8412201745201760739369),(644,9076662876008936013876),(646,7382458423),(655,262463238002839702564625350662),(658,1031422181135917108),(661,29140346839060),(663,124807187562548),(668,1026937826451808308),(676,16711983305),(683,10133889077),(685,8560329690577946525758),(691,7181180969),(692,824241202765029470),(698,127008962584742),(701,139103322153012),(705,130857387729097),(706,508963389318815791),(711,117109935079476),(713,117111478329396),(731,14765695028),(733,116558232870965),(740,125906363392052),(742,1107986123714625588),(747,8412724226537056411780),(768,1810529),(775,53332018872340),(776,1769950938648330244),(777,1787965337157812228),(778,414377898519330836),(779,1751958533056086060),(784,138000991436894),(789,62129320009773),(791,508967237542551600),(793,17613609744133712887074324208645455876),(795,1783483730447679532),(797,1842030525603495980),(798,127008492921033),(802,279807395833728110513388732462),(806,14942340130748496445506),(807,13289054374),(808,14610298737421724516418),(815,32946918338680239438708780),(816,127008492921030),(818,62129319755838),(819,864771401797632064),(822,8523265057398753345686),(839,70126110207819738898407560),(841,454893802491289620),(843,463926291520200745),(845,770107),(849,139103322153156),(851,33539064520742),(864,508962289807368260),(877,6308716599),(890,2150098843603716500108249126813702),(894,15034212557),(902,14610330271413866733609),(919,508962288800735305),(929,77380587552798586611278025),(930,4362567712),(941,51131653275669),(956,67627347927078),(978,13221675141),(979,4362567735),(980,6308913214),(985,67624126308374),(987,34088551882774),(996,127007687516310),(1000,67076518060087),(1002,14899790007),(1003,30240126828564),(1007,262470492037476332793191841836),(1011,905332937381265540),(1012,1107986125593690175),(1014,1004349450711711764),(1015,2040040),(1016,14765695124),(1017,1107989974219931795),(1019,62129319952446),(1020,1044947826982305928),(1030,116010759012502),(1031,6308741171),(1037,32989040254996),(1041,35737819299878),(1043,35737819324454),(1046,414377898989232148),(1049,51681409032214),(1051,4362469408),(1052,6510092336),(1058,16980582625),(1061,9335097462319832735908),(1063,34088551882790),(1068,1108009217485824201),(1071,454892702644117542),(1072,532533),(1074,53332018872373),(1076,8412616123095850721344),(1083,508942496181854240),(1087,6510329941),(1088,67627213692996),(1089,62128715882575),(1090,508960090381426720),(1097,53332622876704),(1098,8560320698775009263749),(1099,135254024306783),(1106,14295793812),(1111,32039412254173030471008283),(1112,12886466733),(1115,13289054355),(1119,68916151280401209981665300),(1121,1107994922022486151),(1122,33551491928950896100589612),(1123,508942496181780497),(1124,794716),(1129,56631627399206),(1132,67627347927110),(1136,279807698028289527123580387394),(1137,10738647173),(1138,117107921231941),(1145,126458065182804),(1168,14899536007),(1181,122059281064071),(1186,1108000970342842463),(1187,2150190453584585897409895756611588),(1188,508942495712141344),(1189,508963389520142377),(1190,6510305342),(1197,53332421550148),(1198,53332421550112),(1200,6510092341),(1201,14966276158),(1205,7382769719),(1206,508960088569323561),(1209,67624126308390),(1210,508960089911697440),(1211,508967235126427693),(1215,3691388975),(1221,4362584117),(1223,62128917127200),(1224,54429986775062),(1229,876638),(1235,108312969494662),(1238,794709),(1243,13288783967),(1245,10067107911),(1246,6375923735),(1247,7382483003),(1250,35737282355232),(1251,115462211297415),(1254,999881588031152166),(1257,1044962121103253640),(1258,8412674679794329354372),(1260,9187509973085166886966),(1262,14942340134597927993410),(1264,127007687516343),(1270,127008492822678),(1271,70126110207819738898301060),(1274,70125962606845551457730696),(1277,9335178527112722751676),(1278,7583834153),(1280,16040730798),(1286,12282044551),(1288,53332622876737),(1290,139104933036257),(1297,74357461319984126634999870),(1298,3800484189480675614761),(1299,14899912887),(1303,127008694296777),(1305,60477300727830),(1308,74357424354439486904647814),(1311,62129319977025),(1320,1062977070912282788),(1321,135254226026646),(1324,14765695172),(1331,15503794323),(1332,35737819299862),(1333,120960574963845),(1334,8449631216137508806790),(1336,125908377215124),(1341,262473513614020486333089488900),(1345,53330676514871),(1346,53330676473909),(1351,135254024773782),(1355,70126147164364328548991125),(1366,138554371571901),(1367,508962287793840164),(1373,122599707697190),(1376,15101190279),(1377,4362526768),(1378,35738154885168),(1379,123160269398222),(1388,905311496099233927),(1391,14899667091),(1392,454892702778335252),(1396,999881587561349158),(1397,139103322153108),(1400,122406875511274444941312006),(1408,120960574890117),(1410,9150233644884560715857),(1417,454910297112125460),(1421,67077122302031),(1423,12752183462),(1427,7382507579),(1428,62127776325680),(1429,117108055801989),(1430,62128782958640),(1431,119988322814690197361541124),(1432,2150098843603716459575852614696964),(1433,508942496182009897),(1437,52232104517700),(1438,262474118076930293647676858374),(1440,74356280534697629862477956),(1445,2150158272886847717547753259286534),(1449,15089945617330784911409),(1450,83017490423861),(1456,1819512527936528430),(1460,30240126918697),(1464,32038969464754120205443078),(1465,508942495577874464),(1468,864791188107345973),(1471,60480052248614),(1474,53331481927712),(1476,508963389050380329),(1477,62126769496105),(1481,117111478468741),(1483,876598),(1484,100616455241838),(1485,74357424421993478026846345),(1486,549473243426676786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2685745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x38407780bd0e09 0x7560af81a2839b 0x6da083c1070fdd 0x1ec0a641b781de) (w 0x2caa0ebc10101fe 0x28e452941db80ee 0x13f40b7889483bb 0x4342ea416f8256)) (q (w 0x13040c789cc821b 0x77e2c085691732 0x113c0038a0d001d 0x1c22781b2801f) (w 0x27840af880c8367 0x26ec33241e181de 0x299c0e541e58fee 0x14020f4c77503cf))) (q (q (w 0x2aec10941ed86ea 0x35c29241ef832e 0x7d6208812883e7 0x4fe06b813f052d) (w 0x294a0eec44f03b9 0x682023c0470096 0x24c14941ff82be 0x602102c53904f2)) (q (w 0x3c427582a9045a 0x6e404140f184fa 0x74c0064181824a 0x19a0dcc2a50556) (w 0x943eb4067810a 0x2c06a4025804e 0x9e024807702f2 0x952042c1b90105)))) (q (q (q (w 0x2cc442f81c700b6 0xb6416882ed0186 0x98c0b48ae1014a 0x185202dc26b0192) (w 0x2960b480cd094e 0x191c29383bf0709 0x18442d3894706c6 0x59c432846302ea)) (q (w 0x20b416c82d10c2a 0x7d456f40c3819a 0x1dc0d080d5116e 0xf5400841678092) (w 0xaea008c44f00fe 0x1c6a0bcc4b7095e 0x5c33341a18032 0x1bc3ca41b9827e))) (q (q (w 0x12403b80d480df 0x39c0688508838f 0x5ec036817e81cf 0x74e1eb875880db) (w 0x3ce0bd80f30479 0x15420facb530789 0x360bf800d0126 0x602103c35d0d81)) (q (w 0x21202ac08300aa 0x8440af80ef03fe 0xc2105c12b09fa 0xe3409c818b06de) (w 0x7520aec57502ba 0x2ab414b41d584ea 0x146428d8a9707ea 0x83627e812b0126))))) (q (q (q (q (w 0x129c50883af05e1 0x8464ba82990072 0x10ba109c52f152d 0x112c2d640238046) (w 0x9ac01f421984e6 0x88600286fa807f 0x1c7a112c0ef0559 0x86c5b04227800a)) (q (w 0x11f419187e68437 0x113c077807f1726 0x4a4025800c8453 0x36406a400d845e) (w 0xfbc3f980d481b3 0x8ae4d6876c8253 0x16fc24084150a75 0x3bc0af81a3101a))) (q (q (w 0x8aa116c3930b96 0x84464422b931e 0x121c5cb40218456 0x17f2115c5630abe) (w 0x82111c3050446 0x2544074021826a 0xe0446c409584d2 0x55a117cb1b0b16)) (q (w 0x113c08c4157843e 0x87e08685d68233 0x792119c2b70fbd 0x77a11ac2f916aa) (w 0xa02122c70501de 0x51c0e242499162 0x92e253871a838b 0x93e26884d306e1)))) (q (q (q (w 0xaf212ac4cf0fbd 0x113c2348a6b0366 0x1ca424e84a70ede 0x1c4212bc77d10c2) (w 0x1e4c007825983d6 0x29ac069811901aa 0x12743b7844f08d2 0x95c25388610e52)) (q (w 0x1a4c38841198efa 0x6cc0d482bc84af 0x96e00c87a28353 0x46643087290232) (w 0xcfc52c8a6b043d 0x1274253871b089e 0x17c083871d0b8e 0x87e01e88610232))) (q (q (w 0x17bc37d8249036d 0x143c22885df03d6 0x69c03187ef030a 0xe3c547805f14b2) (w 0x3542e380ed14a6 0x1fc4069844f14d6 0x1274253871b0e56 0x46402f88610e3a)) (q (w 0x46608c8091043e 0x61623f84f30575 0x140a0fbc03d03ed 0xf41e7421f807a) (w 0x5f601e817c8493 0x2ca12ec03d0cd9 0xf45a040b3807a 0x20601e808084c3)))))) (q (q (q (q (q (w 0x8a2131c03d0fcd 0xb4453d403d807a 0xb7c14380b505b2 0x6fa05ac26b019a) (w 0x1df43cf82298232 0x34c0e342778ebe 0x132c08c84de84f3 0x414017802c84ff)) (q (w 0x51407d81cf014e 0x1fc20e84330d0e 0xd9c1de8742805f 0x4d4017827e814f) (w 0x9dc394877d0f3e 0x73c1048686805f 0x73c58280fb8b02 0xf5401687c90f26))) (q (q (w 0xb63cf876f089e 0x3ec104c0ef04b1 0x10cc0e7868681f7 0x1e7c3c9820901f6) (w 0x1df43948277005e 0x1e94205823081f7 0x3bc05689ed0132 0x2b6533838d0b96)) (q (w 0x1e7c0f3878904ae 0x1ca4017802d019a 0x258413b80fb0efa 0x4c4053402d8efa) (w 0x29e12d8728805f 0xe64080803302fd 0x29a019c1c704ce 0x203a016c02d10c2)))) (q (q (q (w 0x184a053c2690fd2 0x11207dc0e501c6 0x12cc15d4045964e 0x1c9a0e7c4d3049e) (w 0x17c08c822900ca 0x8d41224065805a 0x1943ba877b0e3a 0x196016805f00c6)) (q (w 0x19208cca1507d5 0x1d52032c02d0122 0x171c3b08a1512c2 0xb4032805f0e32) (w 0x9240768a8e80cb 0x8260e78a268123 0x432114c4370e1d 0x77c058410d8b8e))) (q (q (w 0x7ac37d80ef073a 0x8d602f810d034e 0x916016854900c9 0x50e11a81430219) (w 0x1e540a18961012d 0x18e11a80630f02 0x25e1f3812f16e5 0x50e11a8a3f00c5)) (q (w 0xc942e381190e09 0x50c086823500c6 0x25c0168065048a 0xb40328235021a) (w 0x4664b08234812f 0x4643bd83250451 0x43411a8063012e 0xb6122802d00ca))))) (q (q (q (q (w 0x362031c5bb0201 0x2dc4143406581a6 0x197c0d240978506 0x43600c872681b3) (w 0x35202fc05f0e4d 0x7f44bb41198076 0x109400e864a8287 0x121c00c8722803b)) (q (w 0x158c2af8b970f36 0x36606c87de834b 0x7f629582030515 0x7f20d0c1a10ee1) (w 0x66429441438286 0x16040a141fd8706 0x80e57581a08287 0x49e4a481270445))) (q (q (w 0x5dc40d81170635 0x1040938b3d059a 0x208c17c8a690376 0x1584283411784d6) (w 0x58c32641278aba 0x58e5c284c513ba 0x6ee40d82010fad 0x2b120b1c14102c5)) (q (w 0x213a100c2d3073e 0xb44142408f811e 0x6843b1422384da 0x1e0453887668453) (w 0x10ec4e942358eae 0x9260958a50848b 0x6bc0c784c10ab5 0x1d520d7c2f9104e)))) (q (q (q (w 0x1dda127c7190032 0xc245bf4257834a 0x17da12cc58d0326 0x64e2c681930ef2) (w 0x1340e5845710b1 0x13440e7404d8b96 0x14320e5c16f013a 0x63c21185330afe)) (q (w 0xbe410088270082 0x1c4c00c86fa839f 0xa94177898a84b7 0x912133c15f01de) (w 0xcba122c07f0272 0x1c9a0ffc0eb03fe 0x33a136c86106b6 0x9b43bd427790c2))) (q (q (w 0x193c01982a484db 0x3bc27581c50346 0x28bc122403382be 0xcc0a481fe848b) (w 0x113c17082be8067 0x23c59d814e83ff 0x168c22580b900ae 0x6ec45f84ab0946)) (q (w 0x406480cd08c6 0x21a438c871f04d6 0x91439581ff0342 0x682047c03304b6) (w 0x71c0d4834302a2 0x38408180ff00b2 0x1d843c583070f6e 0x69404780190292))))))) (q (q (q (q (q (q (w 0x9142e5886104b6 0x2184067826d0066 0x99c08b8704811f 0x3263ba877704da) (w 0x37406a40cf811e 0x2ec04f817f0732 0x9742df839b038e 0x8b40d18b1f09d6)) (q (w 0x27e0af80ef03c2 0x444ea81cd03b5 0x37622781b300ca 0x62c4f781cd0f49) (w 0x45e03f838d0272 0x112405c805706f5 0x88c58985a30e5e 0xd5c00080cd0376))) (q (q (w 0x3743b181170eaa 0x33c38e809f0e0a 0x23c3bb87750ee6 0x7441ec408f84da) (w 0x1c0c1898b79019a 0x72c27e80330256 0x172c095822b039e 0x108c427409f89fa)) (q (w 0xc1c16882d90082 0x96c0d281a105be 0xcc27e81cb013e 0x9dc047812b0b96) (w 0x135204fc0c90067 0x27406a8a8f0166 0x172c0b7844f0366 0x6c2d180b48167)))) (q (q (q (w 0x146c1a8837708be 0x3343eb81611096 0x2cc3b1877f09fe 0x1c140e6809f0e3a) (w 0x172c0ae84fd0416 0xcc3bb87750256 0x9e40814033811e 0x113c23d408f81fe)) (q (w 0x1943008468813f 0x2d622782e10167 0x2ca05cc5210066 0xa22059c44f0366) (w 0x256c18384cb05e6 0x1c6c39187270e3e 0xd441c68001035e 0x57409c838d0316))) (q (q (w 0x2e429080330042 0xf4408882c88193 0x28044fa81f7058e 0x56c19380bb065a) (w 0xdc0a28083024a 0x4540c589ef020a 0x299c1c687f90d1e 0x840ae807f0272)) (q (w 0x148401984d70192 0x33423140378172 0x1c0c0c58351018e 0x8409c81e1071a) (w 0x148401980b9006e 0x19440b68612806f 0x162c46280e305da 0x2a426283df0082))))) (q (q (q (q (w 0xc1c265896b05e6 0x1bec135834f026a 0xdc00087210e46 0x2e611580888083) (w 0x1c9a020c0010082 0xcc43086fb0362 0x6c405840418082 0x1d9a058c39d0626)) (q (w 0x4405dc4cb10fe 0x82008c0370162 0x10400880b18166 0xcc0d8835e8023) (w 0xa008c0410022 0x224c381844f07aa 0x10403f81350996 0x2c602080b10022))) (q (q (w 0x44058825b0e09 0x1db2008c0410626 0x3bc01b876703be 0xf600885cf007a) (w 0x130424884470c1d 0xcbc097803d1126 0x3bc03f81010182 0x77c393403d8022)) (q (w 0xcc020c0ef10c2 0x1b2058c011007a 0xde40a6813d0a26 0x9ec37e8467061e) (w 0x5ec4618ac7010a 0x294c0ed8a8f02ce 0x23c27281b7144e 0xdc26b8021089e)))) (q (q (q (w 0x1b600880ef0b9e 0x71a042c8610e39 0x3bc2e780371736 0x104008408f8022) (w 0x106058806d0066 0xf401081b309c9 0xde0208011006e 0xdc01981df0ef5)) (q (w 0x23a019c01101de 0x440a4832f00fe 0x632008c0330082 0x416a8b7900b6) (w 0x5a403a40338022 0x49c019881b0516 0xe7400884590482 0x2ac38d40338182))) (q (q (w 0x2a1438d40378e06 0x1a4395403d8e06 0xee4015896d02aa 0xc8c019818704c6) (w 0x40422782411726 0xce008802d0ba2 0x1c9c21580250681 0x118c26387230df6)) (q (w 0x224c04d895d09c6 0xcc01e80a5094e 0x40c097839d0c16 0xb42e881010182) (w 0x1e9419d40258022 0x40c097810101be 0x13041c68a67075a 0x2e2012c02513da)))))) (q (q (q (q (q (w 0x102c56340338002 0x18f41b68b01076e 0x2f437d403d871a 0x9601280e10066) (w 0x3a4069814d01fd 0x169c1ee80c28067 0x1c8439186fb0b56 0x26c30784a7014a)) (q (w 0x40198037019a 0x299c03e839d0022 0x9403c807101aa 0x18dc0878692804b) (w 0xeb416687730ec6 0x6543ba81bd0aea 0xc9417c81cd031e 0x1ddc100882716d2))) (q (q (w 0x401287050e3a 0x8ac28f40258022 0x1bea019c0110002 0x44430872103d6) (w 0x137447283a4806f 0x13041bf8059025e 0x27c529810101fe 0x113c17080650b96)) (q (w 0x218437d87190aae 0x940108025006e 0x2fc1314025810a 0x135456384951602) (w 0x294c4e38065144e 0x173c077844f151e 0x11a40608032806f 0xec2278ac70282)))) (q (q (q (w 0x3bc2278a8f03ba 0xce01b8a270b9e 0x19401bcac708d1 0xcc020c3470077) (w 0x3bc2278a8f144e 0x25a019c0250b9e 0x64c0c78199012a 0x634390816911a6)) (q (w 0x2e5c000839d075a 0x130422c80110532 0x173c529837f144e 0x8ca02dc02501de) (w 0x11a409a80c107be 0x135456382f30906 0x8bc26080110002 0xa645cb87210326))) (q (q (w 0x3bc2278a8f0022 0x9451384c10b9e 0x104019805b0e32 0x173c2278a27151e) (w 0x1c6a012c02501de 0x2140128861135a 0x134c53685c2804b 0x22dc56f827d08ae)) (q (w 0x178408940338b9e 0x10606a80bf0066 0x130439382b90e41 0x2e7202dca6706fe) (w 0x38c37a85dd05a2 0xc1c057829d007e 0xfe008800104d6 0x22fc034c2650e4d))))) (q (q (q (q (w 0x11f433a80cd088e 0x12c035871b0e32 0xb4008804715b2 0x3bc07e85cf10c2) (w 0x13b402d88b6808f 0x1e421d817901aa 0x3bc2e784f308fe 0x12e430872b004a)) (q (w 0x4403980690ce9 0x1c7c0208861005a 0x11c0258719066e 0x173c279801101fa) (w 0x1cac10180cd01de 0x94391803f0df6 0x13a41b0404190c2 0x11e21d893b138e))) (q (q (w 0x16e19b80690e3d 0x19d4066802d0022 0x1c4023406990c2 0x2b0400980690e32) (w 0x1cac07785cf09e6 0x4e012814710c2 0x18ec09182b90e4d 0xdfc1c6872104b2)) (q (w 0xadc111800106d2 0x173c0c283db0022 0x1c8c01f86fb01de 0x402023c02510c2) (w 0x1c8c01f86fb01de 0x299c078406990c2 0x173c008807901aa 0x16e02d871880d7)))) (q (q (q (w 0x19d4009806900d6 0x80c0668041028e 0x1bec39580250022 0x2184391802d007e) (w 0x1c7c34b87208027 0x1a8c104834706a2 0x173c27980110b76 0x1bec395802501de)) (q (w 0x4c4308723007e 0x128c22484888083 0x1c9c2c380d9115e 0x17ec2fb83db0612) (w 0x130426985d90576 0x13cc0008adf0066 0x88c01280ef0b9e 0x4419b871f056e))) (q (q (w 0x104032871b0e32 0xfc37d80130182 0x1bea019c8610e46 0x2184391803f065e) (w 0x37c01880f080d3 0x1bec2e78011008e 0x3044308723007e 0x16c009804100ca)) (q (w 0x4403481470cea 0x1c6c060802d004a 0x2184009804100ca 0x12c01980de804b) (w 0x194012802901f2 0xfc37d80130082 0xc2009c8610e46 0x904031402580f2)))))))) (q (q (q (q (q (q (q (w 0x1c12014c0ed00e2 0xc6008877503d6 0x1c1a019c03f0e11 0xcc00886971712) (w 0x5c40c383b906a2 0x11e4260899b0052 0x17440768071071e 0xb4008839d0026)) (q (w 0xce0f580108053 0xcc020c9ad0e05 0x19445240478482 0x1a5c1a880a50e06) (w 0x4402380330e0e 0x1c243c6803e8067 0xa601880290066 0x105422a858306f9))) (q (q (w 0x136c0be80990dfa 0xe342e5800701da 0x63c18587c8800f 0x2a4427857f01c2) (w 0x172c265830712d6 0x13041b94033871a 0x7340b4830713da 0x5c40f380330ee6)) (q (w 0x441ce80130002 0xcc02087048067 0x9453380d5007a 0x42012c029000e) (w 0x4c012801900de 0x13042de8a228053 0x63c07089ed0f92 0xe342e5884f0f6e)))) (q (q (q (w 0xc4c12d8029060e 0xa012c0250026 0x113c0078b9300d6 0xe07780130532) (w 0x5c40ef80bb0ee9 0xc0778013073a 0xfc40094003804a 0xe01280030053)) (q (w 0xa400180ad02e1 0xe1ce8013004a 0x6401881d3007d 0x44001801300de) (w 0x11a406082b6804b 0x113c464849d04de 0xa638580110002 0xa4019c0030041))) (q (q (w 0x8bc26582f30326 0x4c189825b0062 0x1c2400187010022 0xdc04f4025804a) (w 0xb8403285cb151e 0xc60128029889e 0x155c01881a5007d 0xfa018c0030042)) (q (w 0xca018c03104ae 0xc4c12d8705016a 0x9601880250026 0x289c0078a8f0075) (w 0x3e07785cf089e 0xc00984d70042 0x12ac06c4021804a 0x3340a1822301ee))))) (q (q (q (q (w 0x289426784cd03fa 0x43ba85690b02 0x9414c8b9701de 0x1dec00187550022) (w 0xc600983130452 0xaec28e83ab0069 0x952019c00306ee 0x169405384a300ae)) (q (w 0x8540b082870c2a 0x7e400083db010e 0x188201ac0cd0446 0x4742f785b9128a) (w 0x19c01a80330726 0x9942bc867f04be 0x33419b877309fa 0x1dec018825d05ce))) (q (q (w 0x1d543bf800f0452 0x2e5c07785cf0006 0xc4c01080250532 0x3e01680110026) (w 0xe9c2fe85970391 0xdfc260818f05de 0x2b7c27587a10252 0x1d8402c80d5116e)) (q (w 0x64471810301d6 0xc008800f0292 0x9407785cf0026 0x3e17c81ee8007) (w 0xbe40cb84cb0899 0x36c22c8075046a 0x2d8403040118006 0x271411584c502c6)))) (q (q (q (w 0x50400884e3084e 0x104c1fc849d0002 0x4600183ff0b6e 0x24c10280510121) (w 0x7b4227824101b6 0xd0c06a40138006 0x862e582e10726 0x4438c81bf0e4d)) (q (w 0xc00285b7093a 0x1dd42c0813a8023 0x4438e87050ef6 0x15ec120800509fe) (w 0x16dc20980210026 0xc22781ed07fe 0x4e07785cc8023 0xc06d80110b9e))) (q (q (w 0x105c07081e48023 0x4a010c58105f2 0x4e00185cf01b6 0x9606a80770301) (w 0x1112016c1410421 0xeec23c80318142 0x9402a812501da 0x4c403f8387005e)) (q (w 0xc049800b02ba 0x87c0cf81f6805f 0x49404182e902b2 0x87a019c0030092) (w 0x1dc09f808302b6 0x2c01980d5004a 0xb3c0fa40338006 0x18bc18d84c30952)))))) (q (q (q (q (q (w 0x5042fe814b09c6 0x1c0c479842d05f2 0xe43b487530eda 0xde016875c806b) (w 0x2a0c0b1821b063d 0xb417c87910282 0xb617c894d006e 0x13145c2842d11c1)) (q (w 0x1c3c23885810282 0xb406387090e02 0x4427f80350456 0xbc019812b0072) (w 0xc4c305809307fe 0xc2016c00309ae 0x15449083bb0ff2 0xe1c01281250106))) (q (q (w 0x2c0ae813100fe 0xffa017c0030126 0x58c17a40318006 0x1c2c04440358282) (w 0x3c0c887908077 0xf601681e705f2 0x442b380350ea5 0xfc01a8036807f)) (q (w 0xbe44a685670072 0xe401d802d007a 0x44002824a805b 0xa6a01ac8c90006) (w 0xde2d287790be6 0x35c068811901ed 0x7201dc0030182 0xd200ec463018a)))) (q (q (q (w 0x564041402d805a 0xf6008876c806b 0xb401e84c900bd 0x441098296807f) (w 0x21dc08340418006 0x504016803f05f2 0x12e21f81a6808f 0xa7c06a826903e5)) (q (w 0x14600180e101da 0xfc023804b0059 0x12e2a4802c808f 0x1c0421689d90b39) (w 0xb4083824d0096 0xc0238221007e 0xfe0018296805b 0x35a023c00301a1))) (q (q (w 0xc16d404b8006 0x166001827480ab 0x140202dc00309c1 0xc10f405f8006) (w 0x18e001841e80c3 0x125a032c0030699 0xc2c740678006 0x1ae001859280d3)) (q (w 0x1722036c0030b6d 0xc2e6406f8006 0x1ce001850880e3 0x36a03ac00302e5) (w 0xc00440778006 0x1e6001823c8013 0xe1a03ec0030101 0xc2bd407f8006))))) (q (q (q (q (w 0x13e001804e8103 0x12041c0030125 0xc00b40058006 0x21600180f4802f) (w 0x2a00fc003003d 0xc013400b8006 0x21e001813e804f 0x6e2047c00301cd)) (q (w 0xc07940918006 0x25600181f28127 0x89a04bc0030419 0xc00640998006) (w 0x26e0018220801b 0x89204fc00303a9 0x87401240038006 0x286041800b0262))) (q (q (w 0x9403080490069 0x96041800b0082 0xbe4562811f063d 0x101c0218b4a806b) (w 0x11342d485ab04e6 0x5fc0c782a10536 0x128c3ad8035046e 0x2bc4231404385f2)) (q (w 0x2b1408d8b6102ea 0x66c0ce817f046e 0x2ba2052c2f9031e 0x113402885a90982) (w 0xbe402180a50536 0x9c08680830016 0x1e5c050875d004a 0x148401680390ef6)))) (q (q (q (w 0x1c9a01ec03d0062 0xf43bd8019001e 0x1c7201ec031005a 0x1dea053c005001e) (w 0x179402040ab805a 0x20c124812b0066 0xaec2ec89fa8083 0x5e426084d10bf6)) (q (w 0x2c607d82e4815b 0x18dc056809d0036 0xb2c16b82cf0472 0x1e5c17c87a703b2) (w 0x105a059c0050e4e 0x38416b82cf02ae 0x134c23c87a703b2 0x10405983f90726))) (q (q (w 0x1c9c055804d0072 0xf601e8791000a 0xc204bc011012d 0x26f400a403d807a) (w 0x65c01b85fb0542 0xde01e870e802b 0x9c02180a5016d 0x1d5402080330eea)) (q (w 0x20c083802f0c16 0x1ddc00887630072 0x1438e82f9006e 0x29c0f4402f805a) (w 0x18ca019c02d0eaa 0x8c22e81750b56 0xd408d82d7059e 0xbc12680331666))))))) (q (q (q (q (q (q (w 0x443b180390062 0x1c7417c80370eee 0x1ea2011c02d000a 0x1d9a017c447112e) (w 0xce00880370042 0xcc01ec04d0081 0xc401180110342 0x10e05080228067)) (q (w 0x17f42fc81ad1465 0x29601b8581060e 0xd4165803b007d 0x1440e2403b958a) (w 0x9440bf8681031e 0x146041800b046e 0xec22e8b2d1105 0x9c02880350236))) (q (q (w 0x1c843ab802505f2 0xb40218257014a 0xc400c8083006e 0xc401e80330046) (w 0x25406a40258046 0xdfc23c81b501da 0x17e426085a10a46 0x1c82013c5810fee)) (q (w 0xdc18389fd002a 0x8c0188019004a 0x944fe8036802b 0xd608481768067) (w 0x15201dc24f0ec1 0x83a01ec6170c82 0x38c26684cf0382 0x1a6c3538053015e)))) (q (q (q (w 0x90c01e8271056a 0x1fb404e403d8476 0x10e00d80cb06b2 0xf405880350e19) (w 0x15a01ec3070486 0x38c31b8b3112e6 0x14618382e50162 0x1ecc1508219165d)) (q (w 0x1222029c15301f6 0x133425184490216 0x108459440558bb6 0xd4c255801c80af) (w 0x15402b86510852 0xc1c021803d00a6 0x95c290803909fe 0x54026803b004a))) (q (q (w 0xcc11480370046 0x282008c02d0022 0x4f40bf4015809a 0x54382401d80f6) (w 0x25a00ac011005a 0xbfc01340238082 0x2c00a80230e12 0x4404d80370106)) (q (w 0x444fe809a802b 0x2da008c015006e 0x562c08665008a 0x20c037800b01a9) (w 0x2e00880930022 0x4cc00182ef063d 0x2c12680110b9e 0x2e5c044877a8017))))) (q (q (q (q (w 0x8e00080110532 0x1843ea8ac10159 0x7c13082ef01aa 0x1640378003011e) (w 0x1e8400885cf0626 0x1c72005c00b0046 0x143934023935a 0x9a016c00b004b)) (q (w 0xc047872105de 0x173c0058009000a 0x26fa004c02d0022 0x1e5c044400b8606) (w 0x463bd80390e4e 0x2e5c00987310111 0x1d8a013c0110532 0x9e00880270026))) (q (q (w 0x4401380130e35 0x9a453487008023 0x269c06a806900d6 0x75c07080ed01d2) (w 0x4d4442805f00ee 0x4419c806d093a 0x91c0728b3c804f 0xbcc51f844d05fa)) (q (w 0x132c0e188390152 0x9c3b4870305f2 0x130433040278022 0xc5c07083931066) (w 0x843ba80310052 0x9c382876300da 0x165444040278022 0x25ac18385fb09be)))) (q (q (q (w 0x2438f81350996 0x17c1a8806d093a 0x9c38d871d0df6 0x4e00980278022) (w 0xc7c3b3824d013d 0xc1778133016e 0x16407782ab031e 0x44009871b0b9e)) (q (w 0xe405c4011804e 0x492013c77b0027 0x1c09c823703e2 0x840978775106e) (w 0x4dc33f807b00fe 0x28c09187d0800f 0x13c31d849d0956 0x91c11f82cb059e))) (q (q (w 0xd5c01881d90f4e 0x243b980070eaa 0x4c3828b8b0456 0x8c01380110072) (w 0x2140fb40078022 0x11c033803f0582 0xc2009c08701aa 0xc00f801300c2)) (q (w 0x11e2009c5cf0126 0x9e2e7807300fa 0x19402d88b10305 0xbbc009831b0596) (w 0x4cc2e780590006 0x4401180070012 0x8fc00a4003800a 0x460778070800f)))))) (q (q (q (q (q (w 0xc2009c0090f0d 0x3200ac0030102 0x40c2738479071e 0x2b0407680490312) (w 0xb2c043801701aa 0x174456187a7046e 0x6aa006c00305f2 0x94a011c10311c6)) (q (w 0x12ac07d84c10116 0x18c021809d0c7e 0xd5c043863703c6 0x25fc16582d7059e) (w 0x91456187a70eba 0x4c17c876d001a 0x95c00a80010006 0x36018800309ae))) (q (q (w 0x5ac04e85a112c5 0x2c431b401b8036 0x76416b82cf0472 0x1db400d82f90f4e) (w 0x4c17c800f0f22 0x54000800d04ae 0x352006c00309ae 0x18402584e700ba)) (q (w 0x1f401380790056 0x3bc00f8011011e 0xc387800f8b9e 0x36018800d0626) (w 0xc01888450f3d 0x1c8a006c025001a 0x5945574005800a 0x4e010800c8023)))) (q (q (q (w 0x40c34084e70139 0x3b402481c50312 0xb2c00b808701aa 0xbfc00688c70e8a) (w 0x4cc00980158006 0x116c090845e8027 0x76416b8006803f 0x4c5cb8745002a)) (q (w 0x21dc09982ff001a 0xc400682ff0266 0x3e0078002800f 0x952009c02b09cd) (w 0x18ac3fb800b040e 0x342c084f90b0a 0x3b4017400b860e 0x56165801f0122))) (q (q (w 0xe6404e80130045 0x24400b808701da 0x264403a40138006 0x185c31b862501f6) (w 0x15c40fd850a802f 0xc1c006897f002e 0x19d40b0801c802f 0x15c322808d0a16)) (q (w 0x1840ad8017042e 0x10c00a80350026 0x9142e5803b10d2 0xc1c02a800b0e42) (w 0x135c00c80810e36 0xc400280010006 0x60048099001a 0x26c002c12d001d))))) (q (q (q (w 0x600180310002 0x243c580190e3d 0x600380008017 0x34000894b04b5) (w 0x3e00180070016 0x14407089b70db5 0x8c41a8801105ca 0x34517838d0876)) (q (w 0x7a009c3070006 0x1440708035005e 0x4c434801105ca 0x2c00683070036) (w 0x2040d085cb0032 0x6439080090006 0x95c00180390062 0xc26b80070002))) (q (w 0x6003809b001e 0x400180050061 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2685745 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1081 21),(R u37 Z1969 37),Z3302⟩,⟨Z190,Z1288,(R u107 Z2222 107),Z3911⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u63 Z1566 63),Z2548,Z4053⟩,⟨Z924,Z1771,(R u63 Z2811 63),Z4141⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1140 21),Z2017,Z3357⟩,⟨Z399,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u14 Z2333 14),Z3992⟩,⟨(R u14 Z690 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z4072⟩,⟨Z959,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2923 57),(R (R Z4163 u62 62) u120 120)⟩⟩,⟨⟨(R u1 Z102 1),Z1193,Z2055,Z3598⟩,⟨Z459,(R u85 Z1487 85),Z2382,(R Z4013 u62 62)⟩,⟨(R u14 Z793 14),(R u37 (R u1 Z1666 1) 37),Z2677,Z4091⟩,⟨Z995,(R u37 Z1875 37),(R u121 Z2944 121),Z995⟩⟩,⟨⟨Z153,Z1225,(R (R Z2142 u58 58) u170 170),Z3817⟩,⟨Z512,Z1533,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4034⟩,⟨Z883,Z1734,(R u37 (R u21 Z2719 21) 37),(R Z4112 u62 62)⟩,⟨(R Z1041 u92 92),(R u37 Z1908 37),(R u121 Z3138 121),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1106 85),(R u101 Z1985 101),(R (R Z3314 u120 120) u127 127)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1313 u58 58) u154 154),(R Z2299 u173 173),(R Z3916 u62 62)⟩,⟨(R u15 (R u14 Z621 14) 15),(R u63 (R u15 Z1573 15) 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4058⟩,⟨Z930,(R u107 Z1796 107),(R u63 Z2815 63),Z4145⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),Z2023,Z3491⟩,⟨Z406,(R Z1390 u92 92),(R u14 Z2344 14),Z3996⟩,⟨(R (R u15 Z747 15) u143 143),Z1641,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4076⟩,⟨Z970,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2927 57),Z970⟩⟩,⟨⟨(R u65 Z117 65),Z1198,(R u57 Z2070 57),Z3645⟩,⟨(R u14 Z476 14),Z1496,(R u15 Z2391 15),Z4019⟩,⟨(R u76 Z822 76),(R u101 (R u65 Z1692 65) 101),Z2687,(R Z4095 u120 120)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R u121 Z3029 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z162 u12 12),Z1235,(R (R Z2166 u108 108) u122 122),Z3866⟩,⟨(R u107 (R u76 Z542 76) 107),Z1544,Z2471,Z4038⟩,⟨Z898,Z1751,(R u101 (R u85 Z2745 85) 101),Z4118⟩,⟨(R u85 Z1062 85),(R Z1931 u166 166),(R Z3205 u122 122),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1111 85),(R u101 Z1995 101),Z3319⟩,⟨Z332,(R (R Z1337 u92 92) u122 122),(R u101 Z2313 101),Z3984⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R (R Z1605 u79 79) u127 127),Z2580,Z4062⟩,⟨Z941,Z1801,(R (R Z2853 u120 120) u127 127),(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),Z2030,Z3505⟩,⟨(R u65 Z437 65),Z1447,Z2361,Z4003⟩,⟨(R u15 (R u14 Z779 14) 15),Z1648,Z2641,Z4081⟩,⟨Z981,Z1854,(R u121 Z2936 121),Z981⟩⟩,⟨⟨(R u65 Z128 65),Z1202,(R u121 Z2096 121),Z3665⟩,⟨(R u76 Z488 76),(R u14 Z1506 14),(R u107 Z2409 107),Z4023⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R Z2694 u120 120),(R Z4100 u62 62)⟩,⟨Z1022,(R u101 Z1895 101),Z3052,Z1022⟩⟩,⟨⟨(R u76 Z176 76),(R u57 Z1248 57),(R u107 Z2207 107),Z3901⟩,⟨(R u107 Z554 107),Z1554,Z2485,Z4043⟩,⟨Z903,Z1755,Z2766,(R Z4122 u62 62)⟩,⟨(R u85 Z1068 85),(R u101 Z1935 101),(R Z3210 u122 122),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1130 21),(R u101 Z2000 101),Z3325⟩,⟨Z353,Z1341,(R u101 Z2322 101),Z3988⟩,⟨(R u14 Z680 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z4067⟩,⟨Z946,(R u107 Z1811 107),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4155 u120 120)⟩⟩,⟨⟨Z87,Z1187,Z2046,Z3524⟩,⟨(R u65 Z446 65),(R Z1470 u157 157),Z2372,Z4008⟩,⟨(R u15 Z786 15),Z1656,Z2645,Z4087⟩,⟨Z988,(R Z1868 u108 108),(R u121 Z2940 121),Z988⟩⟩,⟨⟨Z141,Z1214,Z2117,Z3756⟩,⟨(R u76 Z500 76),(R u14 Z1517 14),Z2437,Z4028⟩,⟨(R u85 (R u65 Z862 65) 85),Z1727,(R Z2699 u120 120),Z4108⟩,⟨Z1034,(R u101 (R Z1904 u69 69) 101),Z3105,Z1034⟩⟩,⟨⟨(R u76 Z182 76),(R u121 Z1271 121),(R (R u107 Z2218 107) u108 108),Z3905⟩,⟨(R u76 Z602 76),(R u63 Z1560 63),(R u57 Z2490 57),(R Z4048 u62 62)⟩,⟨Z920,Z1761,Z2797,Z4136⟩,⟨Z1076,Z1958,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1083 21),(R u37 Z1970 37),Z3303⟩,⟨(R u14 Z262 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3913⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u63 (R u15 Z1569 15) 63),Z2560,Z4054⟩,⟨Z925,Z1775,Z2812,Z4142⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1142 21),Z2018,Z3384⟩,⟨Z400,(R (R Z1367 u59 59) u155 155),(R u14 Z2336 14),Z3993⟩,⟨(R u15 Z725 15),Z1634,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4073⟩,⟨Z962,(R (R Z1840 u44 44) u164 164),(R u57 Z2924 57),(R Z4165 u62 62)⟩⟩,⟨⟨(R u1 Z103 1),Z1195,(R Z2060 u120 120),Z3632⟩,⟨(R u14 Z465 14),(R u85 Z1488 85),(R u63 Z2385 63),(R Z4014 u62 62)⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),Z2681,Z4092⟩,⟨Z1001,(R u37 Z1878 37),(R (R u121 Z2945 121) u122 122),Z1001⟩⟩,⟨⟨Z154,(R Z1230 u120 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3823⟩,⟨(R u15 Z524 15),Z1537,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4035⟩,⟨Z894,Z1735,(R u37 (R u21 Z2720 21) 37),Z4115⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z3193,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1107 85),(R u101 Z1986 101),(R (R Z3315 u120 120) u127 127)⟩,⟨(R u15 Z308 15),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3981⟩,⟨(R u15 (R u14 Z622 14) 15),Z1580,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4059⟩,⟨Z932,Z1798,(R u63 Z2823 63),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),Z2025,Z3495⟩,⟨(R u1 Z408 1),(R Z1391 u92 92),(R u14 Z2347 14),Z4000⟩,⟨(R (R u15 Z748 15) u143 143),Z1642,Z2626,(R Z4077 u62 62)⟩,⟨Z971,Z1847,(R u57 Z2928 57),Z971⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R u57 Z2074 57),Z3651⟩,⟨(R u14 Z477 14),Z1500,(R u63 (R u15 Z2392 15) 63),Z4020⟩,⟨Z823,(R u101 (R u65 Z1698 65) 101),Z2688,(R Z4096 u120 120)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u121 (R u107 Z3039 107) 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1239 57),(R (R Z2167 u108 108) u122 122),Z3868⟩,⟨(R u76 Z546 76),(R Z1547 u78 78),(R Z2482 u108 108),Z4039⟩,⟨Z899,Z1752,(R u101 (R u85 Z2746 85) 101),Z4119⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R Z3206 u122 122),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1112 85),(R u101 Z1996 101),Z3321⟩,⟨Z333,(R (R Z1338 u92 92) u122 122),(R u101 Z2316 101),Z3985⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1606,Z2583,(R Z4063 u62 62)⟩,⟨Z943,(R u107 Z1808 107),(R (R Z2856 u120 120) u127 127),Z4151⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1169 85),Z2031,Z3517⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),Z2366,Z4004⟩,⟨(R u15 (R u14 Z780 14) 15),Z1652,Z2642,Z4082⟩,⟨Z982,Z1860,(R u121 Z2937 121),Z982⟩⟩,⟨⟨(R u65 Z129 65),Z1205,(R u121 Z2100 121),Z3668⟩,⟨(R u76 Z489 76),Z1511,(R u107 Z2413 107),Z4025⟩,⟨(R u21 (R u1 Z842 1) 21),Z1723,(R Z2695 u120 120),Z4103⟩,⟨Z1027,(R u101 Z1896 101),(R (R (R Z3101 u92 92) u108 108) u122 122),Z1027⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1251 57),(R u107 Z2211 107),Z3902⟩,⟨(R u107 Z558 107),(R u63 Z1557 63),(R Z2486 u108 108),Z4044⟩,⟨Z904,Z1757,(R Z2777 u62 62),Z4133⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R u63 Z3226 63),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1131 21),Z2009,Z3327⟩,⟨Z363,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,Z3989⟩,⟨(R u14 Z683 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z4068⟩,⟨Z954,Z1814,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4158 u62 62)⟩⟩,⟨⟨Z88,Z1189,Z2048,Z3525⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R Z2377 u78 78),(R Z4009 u120 120)⟩,⟨(R u15 Z787 15),(R Z1657 u92 92),Z2646,Z4088⟩,⟨Z989,(R Z1869 u108 108),(R u121 Z2941 121),Z989⟩⟩,⟨⟨Z147,Z1216,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3769⟩,⟨(R u76 Z501 76),(R Z1522 u62 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4029⟩,⟨(R u85 (R u65 Z868 65) 85),Z1728,Z2700,Z4109⟩,⟨(R Z1036 u92 92),Z1905,(R u63 (R u57 Z3117 57) 63),(R Z1036 u92 92)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1274 121),(R (R u107 Z2219 107) u108 108),Z3906⟩,⟨(R (R u76 Z612 76) u92 92),(R u15 Z1561 15),Z2511,Z4050⟩,⟨Z921,Z1762,(R Z2802 u120 120),(R Z4137 u120 120)⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1085 21),(R u37 Z1971 37),Z3306⟩,⟨Z285,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R Z3914 u120 120)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u63 Z1571 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4056⟩,⟨Z927,(R Z1787 u43 43),Z2813,Z4143⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1144 21),Z2019,Z3488⟩,⟨Z404,(R Z1388 u92 92),Z2340,Z3994⟩,⟨(R u15 Z730 15),Z1635,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4074⟩,⟨Z968,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2925 57),Z968⟩⟩,⟨⟨(R u1 Z104 1),Z1196,(R Z2061 u120 120),Z3635⟩,⟨(R u14 Z466 14),(R u85 Z1490 85),(R u15 Z2386 15),Z4017⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1677 1) 37),Z2682,Z4093⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,(R Z1231 u120 120),Z2161,Z3825⟩,⟨(R u15 Z529 15),Z1539,Z2463,Z4036⟩,⟨Z896,Z1749,(R u101 (R u85 Z2736 85) 101),Z4116⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),Z3199,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1108 85),(R u101 Z1987 101),Z3317⟩,⟨(R u15 Z309 15),Z1322,(R u101 Z2310 101),Z3982⟩,⟨Z663,Z1584,Z2574,Z4060⟩,⟨Z934,(R u107 Z1799 107),(R u63 Z2824 63),Z4148⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),Z2028,Z3500⟩,⟨(R u1 Z420 1),(R Z1392 u92 92),Z2356,Z4001⟩,⟨(R (R u15 Z749 15) u143 143),Z1646,Z2629,Z4079⟩,⟨Z972,Z1848,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z972⟩⟩,⟨⟨(R u65 Z125 65),Z1200,(R Z2086 u43 43),Z3661⟩,⟨(R u14 Z478 14),Z1501,(R u63 (R u15 Z2398 15) 63),Z4021⟩,⟨(R (R Z827 u78 78) u79 79),(R u101 (R u65 Z1703 65) 101),Z2689,Z4098⟩,⟨Z1016,(R u101 Z1892 101),(R u121 Z3040 121),Z1016⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R Z2168 u122 122),Z3899⟩,⟨(R u107 (R u76 Z547 76) 107),(R Z1550 u78 78),(R Z2483 u108 108),Z4041⟩,⟨Z900,Z1753,Z2753,(R Z4120 u120 120)⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R Z3207 u122 122),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1128,(R u101 Z1998 101),Z3322⟩,⟨(R (R Z350 u69 69) u79 79),(R Z1339 u122 122),(R u101 Z2317 101),Z3986⟩,⟨(R (R Z669 u69 69) u78 78),Z1620,Z2586,Z4065⟩,⟨Z944,(R u107 Z1809 107),Z2862,(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1170 85),Z2042,Z3519⟩,⟨(R u65 Z441 65),(R u21 Z1452 21),Z2367,Z4006⟩,⟨(R u15 (R u14 Z781 14) 15),(R Z1653 u92 92),Z2643,Z4085⟩,⟨Z983,(R Z1865 u108 108),(R u121 Z2938 121),Z983⟩⟩,⟨⟨(R u65 Z130 65),Z1206,(R u121 (R u107 Z2102 107) 121),Z3670⟩,⟨Z495,(R u14 Z1512 14),(R (R Z2432 u79 79) u127 127),Z4026⟩,⟨(R u21 (R u1 Z847 1) 21),Z1724,(R Z2696 u120 120),Z4105⟩,⟨Z1028,(R u101 Z1898 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z1028⟩⟩,⟨⟨Z180,(R u121 Z1265 121),(R u107 Z2214 107),Z3903⟩,⟨(R u76 Z592 76),Z1558,(R Z2487 u108 108),Z4045⟩,⟨Z906,Z1758,(R Z2778 u62 62),Z4134⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u63 Z3231 63),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1132 21),Z2011,Z3328⟩,⟨Z370,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3990⟩,⟨(R u14 Z684 14),(R (R Z1630 u64 64) u160 160),(R Z2592 u122 122),Z4070⟩,⟨Z956,Z1818,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4159 u62 62)⟩⟩,⟨⟨(R u1 Z91 1),Z1190,Z2050,Z3545⟩,⟨(R u65 Z449 65),(R u85 Z1481 85),(R Z2379 u78 78),(R Z4010 u120 120)⟩,⟨(R u14 Z791 14),(R Z1658 u92 92),Z2675,Z4089⟩,⟨Z990,(R Z1870 u108 108),(R u121 Z2942 121),Z990⟩⟩,⟨⟨Z148,Z1219,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3773⟩,⟨Z505,Z1527,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4030 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1729,(R u37 (R u21 Z2710 21) 37),(R Z4110 u120 120)⟩,⟨(R Z1039 u92 92),(R u37 Z1906 37),(R u63 (R u57 Z3118 57) 63),(R Z1039 u92 92)⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z1277 121),(R (R u107 Z2220 107) u108 108),Z3907⟩,⟨(R (R u76 Z613 76) u108 108),(R u63 Z1562 63),(R u121 Z2516 121),Z4051⟩,⟨Z922,Z1763,(R Z2803 u120 120),Z4138⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R u37 Z1972 37),Z3309⟩,⟨Z289,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3915⟩,⟨Z618,(R u63 (R u15 Z1572 15) 63),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4057⟩,⟨Z929,(R Z1791 u43 43),(R u63 Z2814 63),(R Z4144 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1156 85),Z2022,Z3489⟩,⟨Z405,(R Z1389 u92 92),(R u14 Z2342 14),Z3995⟩,⟨(R u15 Z731 15),Z1640,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4075 u120 120)⟩,⟨Z969,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2926 57),Z969⟩⟩,⟨⟨(R u65 Z116 65),Z1197,Z2064,Z3644⟩,⟨Z469,(R u85 Z1493 85),(R u63 Z2390 63),Z4018⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1678 1) 37),Z2683,Z4094⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u121 (R u107 Z3028 107) 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z160,(R Z1232 u120 120),(R (R Z2164 u108 108) u122 122),Z3854⟩,⟨(R u76 Z541 76),Z1541,Z2465,Z4037⟩,⟨Z897,Z1750,(R u101 (R u85 Z2742 85) 101),Z4117⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),Z3200,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),(R u101 Z1988 101),Z3318⟩,⟨(R Z323 u5 5),(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),Z3983⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R Z1603 u79 79) u127 127),Z2579,(R Z4061 u120 120)⟩,⟨Z936,(R u107 Z1800 107),Z2829,Z4149⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1167 85),Z2029,Z3501⟩,⟨(R u65 Z434 65),Z1393,Z2358,Z4002⟩,⟨Z777,Z1647,Z2630,Z4080⟩,⟨Z980,Z1851,(R u121 Z2935 121),Z980⟩⟩,⟨⟨(R u65 Z126 65),Z1201,(R u121 (R u107 Z2093 107) 121),Z3663⟩,⟨Z479,(R u14 Z1503 14),(R u63 (R u15 Z2402 15) 63),Z4022⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),Z2693,(R Z4099 u62 62)⟩,⟨Z1018,(R u101 Z1894 101),(R u121 (R u107 Z3041 107) 121),Z1018⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1245 57),(R (R Z2169 u108 108) u122 122),Z3900⟩,⟨(R u107 (R u76 Z548 76) 107),Z1553,(R Z2484 u108 108),Z4042⟩,⟨Z901,Z1754,Z2765,Z4121⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R Z3209 u122 122),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,(R u101 Z1999 101),Z3323⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),Z3987⟩,⟨(R u14 Z672 14),(R (R Z1627 u28 28) u160 160),(R Z2588 u122 122),Z4066⟩,⟨Z945,Z1810,Z2869,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z71 65),Z1182,Z2044,Z3521⟩,⟨(R u65 Z443 65),(R u21 Z1462 21),Z2369,Z4007⟩,⟨(R u15 Z785 15),(R Z1655 u92 92),Z2644,Z4086⟩,⟨Z985,(R Z1866 u108 108),(R u121 Z2939 121),Z985⟩⟩,⟨⟨Z139,Z1213,(R u121 (R u107 Z2106 107) 121),Z3703⟩,⟨(R u76 Z499 76),(R u14 Z1514 14),Z2435,Z4027⟩,⟨(R u21 (R u1 Z849 1) 21),Z1726,(R Z2698 u120 120),Z4107⟩,⟨Z1031,(R u101 Z1901 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z1031⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1268 121),(R (R u107 Z2217 107) u108 108),Z3904⟩,⟨(R u76 Z596 76),(R u15 Z1559 15),Z2488,(R Z4046 u120 120)⟩,⟨Z908,Z1760,Z2796,Z4135⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),Z2016,Z3352⟩,⟨(R Z375 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3991⟩,⟨(R u14 Z687 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z4071⟩,⟨Z957,Z1822,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z92 1),Z1191,Z2052,Z3546⟩,⟨Z455,(R u85 Z1482 85),(R Z2380 u78 78),Z4012⟩,⟨(R u14 Z792 14),Z1659,Z2676,Z4090⟩,⟨Z992,(R u37 Z1873 37),(R u121 Z2943 121),Z992⟩⟩,⟨⟨Z151,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3816⟩,⟨(R Z510 u78 78),Z1530,(R (R Z2459 u64 64) u176 176),(R Z4032 u62 62)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1732,(R u37 (R u21 Z2716 21) 37),Z4111⟩,⟨(R Z1040 u92 92),(R u37 Z1907 37),(R u121 Z3137 121),(R Z1040 u92 92)⟩⟩,⟨⟨(R u76 Z187 76),Z1282,(R (R u107 Z2221 107) u108 108),Z3909⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u63 (R u15 Z1563 15) 63),Z2541,Z4052⟩,⟨Z923,Z1765,Z2806,(R Z4139 u62 62)⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R (R u63 (R Z3237 u59 59) 63) u191 191),(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
