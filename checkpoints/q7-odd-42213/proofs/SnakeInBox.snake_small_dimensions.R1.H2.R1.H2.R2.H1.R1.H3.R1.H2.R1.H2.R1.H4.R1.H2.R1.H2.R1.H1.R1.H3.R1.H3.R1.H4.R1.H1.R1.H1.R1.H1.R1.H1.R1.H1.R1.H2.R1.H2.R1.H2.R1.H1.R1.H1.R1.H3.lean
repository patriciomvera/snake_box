import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2715289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356405981236) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 7449747535) (lf 62129856716849)) (node (node (lf 92918464454789) (lf 15301697636) (lf 92918464454789) (lf 92918464454789)) (lf 1482805) (lf 52232641470535) (lf 17249050865)) (node (lf 47832447000599) (lf 8389107765) (lf 6376054863) (lf 3162443)) (node (lf 123156108116112) (lf 98530627489893313900199942) (lf 16711999689) (lf 10940022812))) (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 1712209) (lf 811091)) (node (node (lf 918828892453707908) (lf 136355548954736) (lf 918828892453707908) (lf 918828892453707908)) (lf 34088551858214) (lf 6241869851) (lf 3293443)) (node (lf 963853893275631750) (lf 1135011022429847708) (lf 123710025212065) (lf 3309933)) (node (lf 95119098552453) (lf 44535120453641) (lf 1117019166727536808) (lf 1376291))) (node (node (node (lf 1543577607) (lf 1925315) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 123709085573321) (lf 8389615675)) (node (lf 7674566190327676371080) (lf 101717107875993) (lf 68725987057741) (lf 3293467)) (node (lf 101165808427144) (lf 491568) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 10847144907794593103878) (lf 1695949) (lf 68727060930605) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 6107619411) (lf 141304224522429)) (node (lf 29139004465171) (lf 12685107379) (lf 15101304989) (lf 3178801)) (node (lf 990895282853224602) (lf 13758963909) (lf 60480052543558) (lf 11275534360)) (node (lf 12416524425) (lf 7315628109) (lf 1957999) (lf 13423149128)))) (node (node (node (node (lf 548871) (lf 131953475846196) (lf 548871) (lf 548871)) (lf 3288702989) (lf 7449731087) (lf 62129789599792)) (node (node (lf 110512261111941) (lf 138553766936676) (lf 110512261111941) (lf 110512261111941)) (lf 32988906012692) (lf 47834259308566) (lf 17248952545)) (node (lf 3691175943) (lf 68723570810925) (lf 15101321431) (lf 3293515)) (node (lf 417827) (lf 113812943986823) (lf 16175112393) (lf 10469531676))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 62128917192783) (lf 2056419)) (node (lf 9961593105863934074886) (lf 105015777091763) (lf 14967087323) (lf 3211529)) (node (lf 13745371906056) (lf 4228309039) (lf 141302345474257) (lf 3285391)) (node (lf 125905424130181) (lf 43985364631560) (lf 909419) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 16644595832) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 123709085573265) (lf 2056411)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 12839366271999406604316) (lf 3309861)) (node (lf 10404369013426366930962) (lf 680003) (lf 59930162274341) (lf 117657408552976)) (node (lf 127005875364007) (lf 1695939) (lf 110016824881924623630434348) (lf 1925155))) (node (node (node (lf 40133315338245) (lf 15772336214) (lf 40133315338245) (lf 40133315338245)) (lf 1466419) (lf 1794259) (lf 1153060609606779068)) (node (lf 29139004465157) (lf 12819325083) (lf 16980353229) (lf 3277117)) (node (lf 6375858199) (lf 13758931077) (lf 15504007367) (lf 13087473688)) (node (lf 385059) (lf 15906513101) (lf 13503516619794991923246) (lf 15436415078)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 14027448463) (lf 17248952559)) (node (node (lf 7379454317793297612932) (lf 136354877866086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 846777897163571364) (lf 122060220809414) (lf 141303956250849)) (node (lf 100615582834835) (lf 139100906021045) (lf 1008928926708973774) (lf 3178845)) (node (lf 1466531) (lf 118211393151111) (lf 15369576617) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 44535388905489) (lf 1859763)) (node (lf 113261375774854) (lf 855785096552530086) (lf 14967070875) (lf 3162383)) (node (lf 1677885448) (lf 12819292335) (lf 1013431976714698912) (lf 3187075)) (node (lf 125906229436549) (lf 936859236700815496) (lf 1958123) (lf 1335363))) (node (node (node (lf 10134560903) (lf 123158724870216) (lf 10134560903) (lf 10134560903)) (lf 7583703085) (lf 123709085556881) (lf 68727732019261)) (node (lf 3025491222364862709779) (lf 1116994424628740264) (lf 15101305051) (lf 3309863)) (node (lf 981886983818403986) (lf 1728707) (lf 59380406452260) (lf 9664552976)) (node (lf 8486285992611741450374) (lf 1925339) (lf 139104396091565) (lf 16107462768))) (node (node (node (lf 9740205138888510980100) (lf 125359358771296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959873587) (lf 14698569875) (lf 16846282975)) (node (lf 1677910035) (lf 1548349) (lf 9298167940976811278492) (lf 3227973)) (node (lf 51681207468046) (lf 47834058006599) (lf 1071983720075411622) (lf 125354526933016)) (node (lf 1433773) (lf 13758931085) (lf 132507191861423) (lf 16644374648)))) (node (node (node (node (lf 1597575) (lf 125356540198966) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 95117487743109) (lf 16643981419) (lf 95117487743109) (lf 95117487743109)) (lf 103366442524836) (lf 999917328870719638) (lf 3195139)) (node (lf 118209782161559) (lf 139100905971869) (lf 6510329948) (lf 3293533)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 16711753897) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 53331750363153) (lf 17249018041)) (node (lf 44533509398537) (lf 855784546461073558) (lf 1810525) (lf 3178773)) (node (lf 87971199107208) (lf 4161241136) (lf 1153045214430625952) (lf 85771570872336)) (node (lf 1368103) (lf 647235) (lf 68727060930661) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 15772221512) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 132506252353681) (lf 68727664771132)) (node (lf 14161240211) (lf 4228358203) (lf 14832853149) (lf 3244331)) (node (lf 103914654638235) (lf 42336097181701) (lf 15369543845) (lf 138548129792016)) (node (lf 101716705222821) (lf 6241787981) (lf 130307497500845) (lf 12080971828))) (node (node (node (lf 92919001325703) (lf 131956428636256) (lf 92919001325703) (lf 92919001325703)) (lf 12148170899) (lf 1720516) (lf 140754267390142)) (node (lf 3691192343) (lf 68723570860085) (lf 53332690001999) (lf 3211591)) (node (lf 123705863938193) (lf 56629748359175) (lf 15504023721) (lf 131951596797976)) (node (lf 1433763) (lf 8707854109071898083468) (lf 8855513644349823500462) (lf 13087703092))))) (node (node (node (node (node (lf 155653) (lf 126455917625396) (lf 155653) (lf 155653)) (lf 1417261) (lf 6375989319) (lf 62129722499121)) (node (node (lf 110510650499205) (lf 15772450916) (lf 110510650499205) (lf 110510650499205)) (lf 33538661834789) (lf 52232641470487) (lf 17249050849)) (node (lf 3691175955) (lf 4094009373) (lf 123710025195735) (lf 3195211)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 16711999657) (lf 11275567132))) (node (node (node (lf 1409359877) (lf 136351656640566) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 53331750412361) (lf 811059)) (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 34088551858198) (lf 6376087635) (lf 3326211)) (node (lf 963870385950048390) (lf 1564735) (lf 141302345490641) (lf 3342701)) (node (lf 125905692598437) (lf 44535120437257) (lf 1117024664285675688) (lf 1376419))) (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 132505178595529) (lf 13946297033705294348346)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 53332555702301) (lf 3178789)) (node (lf 1269787) (lf 1597507) (lf 1876069) (lf 9664225296)) (node (lf 100617059377319) (lf 1679555) (lf 68726792429645) (lf 15302156388))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 5839151123) (lf 139104127525053)) (node (lf 15944596496389) (lf 12685107355) (lf 139103322218701) (lf 3211569)) (node (lf 990895282651873420) (lf 15369576645) (lf 60480052543526) (lf 98966247473176)) (node (lf 6789194545579406164104) (lf 3984911095072614285324) (lf 62129856897103) (lf 14362673238)))) (node (node (node (node (lf 9518817198302440767492) (lf 136351522422836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 14027448519) (lf 62129655382064)) (node (node (lf 92919001391241) (lf 15435915366) (lf 92919001391241) (lf 92919001391241)) (lf 29140413874196) (lf 51682885550102) (lf 141304224751857)) (node (lf 5838659591) (lf 68723570810909) (lf 15101321423) (lf 3342667)) (node (lf 811043) (lf 127008023060679) (lf 16175112361) (lf 13087506460))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (lf 3288719375) (lf 53331750412305) (lf 2056403)) (node (lf 96216999387271) (lf 105015777091735) (lf 14832853203) (lf 3227913)) (node (lf 1677901844) (lf 516151) (lf 123709890896033) (lf 3309935)) (node (lf 99517413499013) (lf 43985364615176) (lf 876643) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 7583703087) (lf 132505178595473) (lf 2056379)) (node (lf 1204243) (lf 136901614280857) (lf 12839492374438441861148) (lf 3326245)) (node (lf 120407060603027) (lf 811075) (lf 59380406698052) (lf 123154966773776)) (node (lf 127005338427527) (lf 1794255) (lf 110016824868412175078228012) (lf 1335403))) (node (node (node (lf 40133852209157) (lf 131955757547606) (lf 40133852209157) (lf 40133852209157)) (lf 3691421747) (lf 1728659) (lf 1139548160517701820)) (node (lf 10182728842672787832836) (lf 16845889723) (lf 14832738461) (lf 3350935)) (node (lf 34086605471758) (lf 15369543813) (lf 16040911047) (lf 109961363914776)) (node (lf 876591) (lf 14027432077) (lf 16175194343) (lf 1376363)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 14966972615) (lf 16175177905)) (node (node (lf 15944059559941) (lf 138553901154406) (lf 15944059559941) (lf 15944059559941)) (lf 103366442524850) (lf 122060220809366) (lf 1157563659344281824)) (node (lf 118207768879251) (lf 139100906021021) (lf 1843297) (lf 3195229)) (node (lf 1859747) (lf 127008023044231) (lf 16712081609) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 62128917192781) (lf 1728691)) (node (lf 1187857) (lf 855785096552530070) (lf 14698569883) (lf 3211535)) (node (lf 88520954929289) (lf 105015844192430) (lf 1153045214564941984) (lf 3219847)) (node (lf 6641602578041397330052) (lf 630851) (lf 1925347) (lf 1597603))) (node (node (node (lf 11208302727) (lf 125357748158536) (lf 11208302727) (lf 11208302727)) (lf 62125695672337) (lf 132505178579089) (lf 68726792364093)) (node (lf 10403111059) (lf 1116994424628641944) (lf 139103322218715) (lf 3326247)) (node (lf 119859250946194) (lf 1859779) (lf 15906676963) (lf 15771762704)) (node (lf 11342766245) (lf 1053962173398220994) (lf 132507057627309) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 126458870415456) (lf 84122371432583) (lf 84122371432583)) (lf 3691405331) (lf 14832787653) (lf 16040845503)) (node (lf 30238247673875) (lf 4094124085) (lf 1826911) (lf 3260741)) (node (lf 51681207435278) (lf 56630151028807) (lf 16175128805) (lf 126454038577176)) (node (lf 1417379) (lf 15906611405) (lf 16040911055) (lf 16912810108)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 14966972559) (lf 1007715)) (node (node (lf 95118293082253) (lf 16644923512) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 1794139) (lf 3227907)) (node (lf 118209782145171) (lf 139100905906333) (lf 53332622934096) (lf 3318163)) (node (lf 10773132750418740527108) (lf 1646665) (lf 1117024664420122824) (lf 131951865233436))) (node (node (node (lf 882795696314450053) (lf 876611) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040468655) (lf 62127843385361) (lf 17181909176)) (node (lf 360297316978098184) (lf 101717107974313) (lf 68725987057755) (lf 3227925)) (node (lf 101165808427158) (lf 507964) (lf 1859683) (lf 10939924496)) (node (lf 56628540203047) (lf 876623) (lf 62129722662989) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 131954818023496) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 8855446076609906966728) (lf 68726725247036)) (node (lf 945853788618670227) (lf 4094124083) (lf 139103053766813) (lf 3260715)) (node (lf 121508719763613) (lf 55530236715013) (lf 1062975421309026468) (lf 85772107743256)) (node (lf 12416524453) (lf 7315529805) (lf 8855504637150434525356) (lf 12215189558))) (node (node (node (lf 110511187370119) (lf 136354475212896) (lf 110511187370119) (lf 110511187370119)) (lf 12550856883) (lf 14765670596) (lf 140753462083774)) (node (lf 5838675991) (lf 68723570860061) (lf 6510338135) (lf 3227975)) (node (lf 123705863905425) (lf 56630687948871) (lf 16712081639) (lf 136349643374616)) (node (lf 1532079) (lf 1695823) (lf 1974385) (lf 109963242962996))))) (node (node (node (node (node (lf 548869) (lf 12080472116) (lf 548869) (lf 548869)) (lf 3288703013) (lf 7449731143) (lf 62129789829200)) (node (node (lf 92919001325701) (lf 131956697071716) (lf 92919001325701) (lf 92919001325701)) (lf 33538661720085) (lf 51682885648454) (lf 17249018097)) (node (lf 5838659603) (lf 8389107757) (lf 15101321435) (lf 3244363)) (node (lf 303139) (lf 98531217821735768159698950) (lf 15503794345) (lf 98966515908636))) (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 62127843434569) (lf 679987)) (node (node (lf 1140973575) (lf 138555109113976) (lf 1140973575) (lf 1140973575)) (lf 30239925518358) (lf 6376087579) (lf 3350935)) (node (lf 1253401) (lf 4228341815) (lf 123710025113761) (lf 3211631)) (node (lf 99517145063557) (lf 43985364631620) (lf 1925227) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 114912858284177) (lf 2072827)) (node (lf 7674638256168252850316) (lf 136901614297241) (lf 68725987057693) (lf 3195173)) (node (lf 3959660571) (lf 565315) (lf 59930162520101) (lf 13087408144)) (node (lf 100616656707719) (lf 1794253) (lf 68726792429613) (lf 15435874339))) (node (node (node (lf 13745036271623) (lf 126458199326806) (lf 13745036271623) (lf 13745036271623)) (lf 132503030800529) (lf 12470404365078690807826) (lf 1153060609606910172)) (node (lf 29139004497941) (lf 16845873339) (lf 123709890863261) (lf 3244337)) (node (lf 990895282853224588) (lf 13490495621) (lf 56631426072614) (lf 100065759117336)) (node (lf 483373) (lf 14027432133) (lf 62129856897071) (lf 15033761888)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 14966989007) (lf 16175194349)) (node (node (lf 110511187435657) (lf 15772467302) (lf 110511187435657) (lf 110511187435657)) (lf 32988905898004) (lf 423386199232135190) (lf 141304224751841)) (node (lf 5838921751) (lf 95509714816837451367415836) (lf 14967070935) (lf 3178833)) (node (lf 1351843) (lf 118210990497927) (lf 16711983305) (lf 109961632350236))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 53331750395977) (lf 2056371)) (node (lf 113809185431687) (lf 101717107859607) (lf 16846135515) (lf 3293449)) (node (lf 13745371906056) (lf 516143) (lf 141302345474209) (lf 3342703)) (node (lf 125906229502117) (lf 13490512069) (lf 1007723) (lf 548899))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 123709085556937) (lf 2072701)) (node (lf 1543675923) (lf 136901614182553) (lf 12839492372788972978204) (lf 3211559)) (node (lf 119857237680274) (lf 1614019) (lf 59380406698020) (lf 125353990062096)) (node (lf 127005875298439) (lf 1925327) (lf 139104396091621) (lf 1925283))) (node (node (node (lf 40133852274697) (lf 136353804124246) (lf 40133852274697) (lf 40133852274697)) (lf 3959857203) (lf 14698602707) (lf 1153060608667254972)) (node (lf 10182836931262867980292) (lf 12550824091) (lf 16980353181) (lf 3178821)) (node (lf 51678791516174) (lf 8412634141899923931268) (lf 16040911015) (lf 117657945423896)) (node (lf 876603) (lf 14832738501) (lf 16175194319) (lf 1925288)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 16040714439) (lf 17248952529)) (node (node (lf 42333143965709) (lf 16107044971) (lf 42333143965709) (lf 42333143965709)) (lf 101167217918116) (lf 118211594469526) (lf 3162371)) (node (lf 100615582834823) (lf 103915996946589) (lf 53332690051153) (lf 3244381)) (node (lf 1351717) (lf 7896134315035445444742) (lf 16712081577) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 53331750395921) (lf 137454121795762)) (node (lf 26939175854089) (lf 828762948696850582) (lf 16846119067) (lf 3293455)) (node (lf 101715631349911) (lf 4228358193) (lf 9445746397716005126304) (lf 3277179)) (node (lf 8412490009117514285188) (lf 745549) (lf 2056427) (lf 13422362659))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 132506252353737) (lf 68727664902236)) (node (lf 12013723795) (lf 1116994424494424216) (lf 123709890977949) (lf 3162411)) (node (lf 1286173) (lf 1613893) (lf 15906676933) (lf 131951059927056)) (node (lf 11879653543) (lf 1679437) (lf 139104127590605) (lf 16912449571))) (node (node (node (lf 92918464454791) (lf 15033262176) (lf 92918464454791) (lf 92918464454791)) (lf 12282405043) (lf 14765670596) (lf 140754267521246)) (node (lf 47830433718291) (lf 4094124061) (lf 53332690034775) (lf 3293509)) (node (lf 88521223381137) (lf 56630687899719) (lf 16711999717) (lf 10201423896)) (node (lf 1532077) (lf 14832738445) (lf 16040911023) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 12214689846) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 16040714383) (lf 1007699)) (node (node (lf 112710479126669) (lf 16912449643) (lf 112710479126669) (lf 112710479126669)) (lf 34638307680295) (lf 6376104027) (lf 3252619)) (node (lf 118209782145159) (lf 851282596235411612) (lf 6510329936) (lf 3178861)) (node (lf 10773348923200854310916) (lf 44535120453701) (lf 1117024664420122792) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 62128917192721) (lf 2056315)) (node (lf 360314359609671688) (lf 101717107974297) (lf 53332555816989) (lf 3277077)) (node (lf 101165338640520) (lf 4161241136) (lf 6913040483) (lf 11275468816)) (node (lf 56628540137479) (lf 876635) (lf 62129722662957) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 136352864600136) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 8265082710607389065360) (lf 139105067180253)) (node (lf 15944596496403) (lf 4094124059) (lf 15101305037) (lf 3309867)) (node (lf 846764701413228684) (lf 11953832472922519257092) (lf 1892455) (lf 10200834072)) (node (lf 11342749833) (lf 6241755205) (lf 9298240007368015970476) (lf 1376323))) (node (node (node (lf 110512261111943) (lf 138553498501216) (lf 110512261111943) (lf 110512261111943)) (lf 12282388627) (lf 1802436) (lf 137454927200446)) (node (lf 30238247673863) (lf 4094074925) (lf 6510338127) (lf 3293511)) (node (lf 88521156264080) (lf 47834057990151) (lf 16175128777) (lf 138548666662936)) (node (lf 1925295) (lf 5436465223) (lf 62129856946257) (lf 117659824472116))))) (node (node (node (node (node (lf 155655) (lf 15772057652) (lf 155655) (lf 155655)) (lf 4094042157) (lf 7449862223) (lf 62129789829168)) (node (node (lf 110511187370117) (lf 136354743648356) (lf 110511187370117) (lf 110511187370117)) (lf 32988906012708) (lf 51682885648406) (lf 17249018081)) (node (lf 47832446984211) (lf 8389107741) (lf 123710025162959) (lf 3260747)) (node (lf 319523) (lf 118211393167559) (lf 16712081637) (lf 100066027552796))) (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 44535523123217) (lf 67076786634802)) (node (lf 5301739535) (lf 34088551759894) (lf 4501428942933745877018) (lf 3178761)) (node (lf 13745439023113) (lf 516155) (lf 141302345490593) (lf 3244399)) (node (lf 125906229469349) (lf 40136872591368) (lf 893035) (lf 12080930868))) (node (node (node (lf 4764852231) (lf 16643981379) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 132506252353743) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 101716973658265) (lf 68725718491165) (lf 3227941)) (node (lf 6107144219) (lf 581699) (lf 55531981545509) (lf 109960827043856)) (node (lf 127005875314855) (lf 1925325) (lf 110016382146554406048989228) (lf 15436374118))) (node (node (node (lf 40133852209159) (lf 14362173526) (lf 40133852209159) (lf 40133852209159)) (lf 1080961229026328744) (lf 1761491) (lf 1153060609606910140)) (node (lf 29138736029701) (lf 12819325107) (lf 139103322218653) (lf 3326257)) (node (lf 4228046863) (lf 15369609413) (lf 60480052314150) (lf 10201096216)) (node (lf 876589) (lf 14832771277) (lf 13503521126143666798638) (lf 15302197348)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 16040730831) (lf 141303419363565)) (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 103916265447589) (lf 122609976533143) (lf 141304224686305)) (node (lf 47832446984199) (lf 103916399665309) (lf 14967038159) (lf 3277139)) (node (lf 1368227) (lf 127008023109831) (lf 16711983273) (lf 117658213859356))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 62127843418185) (lf 1859795)) (node (lf 113811198713999) (lf 105015642742935) (lf 14832853147) (lf 3326217)) (node (lf 1677901832) (lf 12819325111) (lf 1153045214564942032) (lf 3252619)) (node (lf 125905692565637) (lf 14027399367) (lf 1941739) (lf 1597475))) (node (node (node (lf 9597689991) (lf 117661166649416) (lf 9597689991) (lf 9597689991)) (lf 3288702993) (lf 132506252353741) (lf 68727732019293)) (node (lf 1812111379) (lf 833265998702641304) (lf 12839492374438441746460) (lf 3227943)) (node (lf 119859250954395) (lf 1630403) (lf 55531914428452) (lf 126453501706256)) (node (lf 6715398561535624495238) (lf 1794243) (lf 139104396091597) (lf 16107044899))) (node (node (node (lf 9739988966106397196292) (lf 138552827412566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3557187603) (lf 14430134419) (lf 17248805055)) (node (lf 1237015) (lf 16845856923) (lf 139103053652125) (lf 3195205)) (node (lf 51681207468054) (lf 1630279) (lf 15503777959) (lf 123155503644696)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 16175194287) (lf 16107503728)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 13893165199) (lf 17248952497)) (node (node (lf 86321394720901) (lf 16108052592) (lf 86321394720901) (lf 86321394720901)) (lf 103366241173668) (lf 122060220711062) (lf 3187075)) (node (lf 118207768879239) (lf 139100905971885) (lf 53332622934096) (lf 3277149)) (node (lf 55528894341157) (lf 8486430125394151096454) (lf 16174882985) (lf 10469859356))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 62128917192777) (lf 2039929)) (node (lf 44533509398543) (lf 855785096552431766) (lf 9224371956933029675162) (lf 3326223)) (node (lf 828750302635278472) (lf 4161241136) (lf 1153045214564843680) (lf 83572547584016)) (node (lf 8412526040113556504708) (lf 876621) (lf 1941613) (lf 13423108168))) (node (node (node (lf 10134610055) (lf 13422649416) (lf 10134610055) (lf 10134610055)) (lf 11216124826914795126800) (lf 123709085524113) (lf 68727664902204)) (node (lf 12013756563) (lf 1531963) (lf 16980353243) (lf 3195179)) (node (lf 88521223397517) (lf 55530505183301) (lf 15906676901) (lf 136349106503696)) (node (lf 12416524455) (lf 5436448837) (lf 139104127590573) (lf 16912769148))) (node (node (node (lf 110510650499207) (lf 15772418144) (lf 110510650499207) (lf 110510650499207)) (lf 12550840499) (lf 1802450) (lf 140754267521214)) (node (lf 1677910023) (lf 8389107771) (lf 6510338139) (lf 3342661)) (node (lf 123705863938201) (lf 47833655336967) (lf 15504023753) (lf 15771828248)) (node (lf 1925293) (lf 15906480269) (lf 16040714415) (lf 12080144436)))) (node (node (node (node (lf 873787397950718084) (lf 15772074038) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 918828891648401540) (lf 16913358972) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638307581975) (lf 8255152219) (lf 3260675)) (node (lf 819738705199775878) (lf 1135011022429913260) (lf 6510313552) (lf 3260781)) (node (lf 99517413531813) (lf 40136939708425) (lf 1080990369708572840) (lf 138548935098396))) (node (node (node (lf 1006706695) (lf 1597547) (lf 1006706695) (lf 1006706695)) (lf 16040452263) (lf 101553901283135817486237712) (lf 8389615707)) (node (lf 6493974569610265067656) (lf 136901614297269) (lf 68725718605853) (lf 3326229)) (node (lf 828750302635278472) (lf 507952) (lf 15504023779) (lf 98965710602256)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 68727060930637) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 138551887888456) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 1728595) (lf 139105067180221)) (node (lf 29138736029715) (lf 12819341499) (lf 16980386013) (lf 3326251)) (node (lf 990879889489084556) (lf 11953940561512599404548) (lf 61029808136231) (lf 10939990040)) (node (lf 12416589993) (lf 7315497029) (lf 9298226494919463764140) (lf 1597608))) (node (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 6863008549520194945170) (lf 1761367) (lf 17249050873)) (node (lf 47830433718279) (lf 4094074909) (lf 6376087639) (lf 3342663)) (node (lf 123156108116120) (lf 56630687883271) (lf 16175128745) (lf 10469269532)) (node (lf 1925307) (lf 6376005711) (lf 62129856946225) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcea321c5ad0c85 0xdd424248a78656 0xdec27c84849153 0x22b613a82b29157) (w 0x122a04fc3f1013d 0x143c24848af89f6 0x22ce1ba83a69163 0x22d62b286230549)) (q (w 0x176a45bc3750915 0xfbc14b81a7033e 0x18ac33a48b98c66 0x22f623484769177) (w 0x59445fc2e302a5 0x1b409748c182be 0x231630f82a29187 0x11da463c625090d))) (q (q (w 0x232e33288c98c56 0x434466c26b0545 0x23460868488919f 0xa22469c36508f1) (w 0x189446ac2ff01ca 0x236607d88ae91af 0x203446dc67f1195 0x14f42b048dd9016)) (q (w 0x2386399870291bf 0x19a238fc7290e3d 0xb2c3f848e38c8a 0xd8423a48e5858e) (w 0x1f64166880a91cf 0x191433348e591ca 0x23ae1c6849691d3 0x1e0a476c68311c5)))) (q (q (q (w 0x802477c79d059a 0xd8423e48f1833e 0x23d6135828a91e7 0x1c2228dc4f30a35) (w 0x7bc1df86dd0e36 0x23e631d885c91ef 0x7a47dc2790525 0x1a9436f48fd871a)) (q (w 0x119c23b46df83de 0x24060e282b691ff 0x19a2481c6230a9d 0xc8c19f49058632) (w 0x24262768476920f 0x1fd2485c2750525 0x1f6a486c7d90582 0x243648682c7057a))) (q (q (w 0x243e3c182c10f0d 0x21263e98849003d 0x24463f582c11039 0x244e27785cf0cd9) (w 0x24561b084eb08f9 0x241627686451209 0x11ea48bc32f0401 0x23f248cc2970c66)) (q (w 0x5dc09c48fd869e 0x247631982b49237 0x23b236ec6dd03dd 0x52c25b491f89be) (w 0xad43d5414b88e2 0xa22490c18f0322 0x2496135892385fe 0x11e2493c26b0511))))) (q (q (q (q (w 0x12b431a492987da 0x24b612383409257 0x11e2497c4b90cb1 0x119c249493186d6) (w 0x24d619583389267 0x196249bc2550681 0xc8c33e49398c3e 0x24f621b851c9277)) (q (w 0x23861df88e10e49 0x11d20b0c15302c1 0xc1c1a0493f8972 0x250e13582a09283) (w 0x1a6a4a2c6450ce9 0x251e00586d90e5e 0x252618883170401 0xe92478c8f10529))) (q (q (w 0x9ac143494b886e 0x253e30d854c929b 0xa4a4a8c2750529 0xc6c100495385e2) (w 0x1a9435149558626 0x1a9613c80da8d47 0x20824abc27b0401 0x21aa4acc8190b72)) (q (w 0x10dc28f495b8b72 0x257e325820092bb 0x195a4b0c3010681 0x3ec09749638b82) (w 0x259e077812e92cb 0x2a4b4c4210a3d 0x196234dc69d0d36 0x16e442d469d85e2)))) (q (q (q (w 0x1b7c396496b90a6 0x25be13a829092db 0x147a4a3c94703dd 0x1b640f749718872) (w 0x25ce31182a08db3 0xefa4bac61b0a95 0xc3c10047058e0a 0x16e432d4977862a)) (q (w 0x18b417288f092f3 0x1a1445148f18b6a 0xc4048497b8cfe 0x25f610d82928063) (w 0x5924bfc0d704fd 0x1b439e4981812e 0x1a5c34a800a9307 0x1a5e08084888d2b))) (q (q (w 0x257a4c2c0ef0915 0x13cc28c495f8b6a 0x262607e812e930f 0x4c24c5c6450ced) (w 0x1ac098498d81ce 0x264649e87e0931f 0x264e24486250549 0x189424449958202)) (q (w 0x8841728320932f 0x266e49c82889333 0xa224cec2690511 0x24e649c80e50602) (w 0x3bc152499f898a 0x37c09549a18926 0x26961b5847c9347 0xcea497c92f08ed)))))) (q (q (q (q (q (w 0x26a633e89a78646 0x26ae235827d0c69 0x3024d6c95d1011 0xfac22d49af80fe) (w 0x24224d8c0c7017e 0xcac19f49b388d6 0x250a4dbc255136b 0x16e432a49b98656)) (q (w 0xbbc17686349377 0x26be04b89ae937b 0x50218fc2e3063d 0x3bc24449bf811e) (w 0x270e12a833c9383 0xc824e2c63711c9 0xd5423e421b8436 0x27262338478938f))) (q (q (w 0x4824e5c6230a99 0x15824e6c01b002e 0x274624489cf8c42 0x23da4e9c43b0751) (w 0x4820a2c145028e 0x5924eac00f001a 0x17d410049d78136 0x276e283849093b3)) (q (w 0x277608d846f0929 0x158a4efc4670929 0x1ccc37749e18a7a 0x17c03082b48ddf) (w 0x2796310856493c7 0x2474159823d03a1 0x189424649e78c66 0x27a630d8560891b)))) (q (q (q (w 0x14da4f5c1191241 0x195a4f6c4470a0e 0xdbc2b849ef8b72 0x15424f9c5e113e3) (w 0xcc23c49f58746 0x27e625c847c93ef 0x86a4fdc03308f9 0x86e14a829305be)) (q (w 0xac24fec43b0755 0x279424449ff8392 0x280e1aa854e9403 0x216a502c5cd0ccd) (w 0x2a503c86b06ea 0x142424b46a38d46 0x282e10c855a9413 0x159a506c3750911))) (q (q (w 0xcc448b4a0f86ea 0x28460fd8320922f 0x19da509c1b10529 0x8fc1584a158bc2) (w 0x19141988677142f 0x25f64be82949433 0x48a50dc5090925 0x502091c00f001a)) (q (w 0x10ec3054a1d8a5a 0x22b648b88ac943f 0xdd4510c53d0ac9 0x9d450c89489447) (w 0x27ae14d89ea9433 0x19da512c4df08ed 0xdbc1d84a278c5a 0xc1c3c34a298912))))) (q (q (q (q (w 0x17bc4af4a2b904a 0x19e2516c67b0cf2 0x8740da4a2f8646 0xdc04f4a31806a) (w 0x28c60c68a30813f 0xe6213fc19104fd 0x16c42fc4399869e 0xe5e1a783968bf3)) (q (w 0xe522a0c3530a81 0xd341b64395869e 0x73e0c781ce86db 0x176a0e8c18f03a1) (w 0x16bc2ee45db8b5e 0x177e2d785de8bbb 0x6ca0dac18d0369 0x6340db41b3831a))) (q (q (w 0x25fe176897e836f 0x172a32fc65f1331 0x169c2e445cb8b4e 0x171e2d385c68b93) (w 0x7020dfc187037d 0xd2423241c1830e 0xd7e1a2835e88cb 0xe121c0c3470701)) (q (w 0xd1c1c14385868e 0x66e0c2819a8707 0xd722f3c5a90bcd 0x16a42f4435d868a) (w 0x6760c2819c8bd3 0x26ba4ccc2bf1215 0x16bc45c49af82ea 0x28ce26285189173)))) (q (q (q (w 0x2a350c6a10015 0x1a7c00546998d32 0x1a7e36a81ee8017 0x7ba36ac6d703dd) (w 0x1c041df41ef8db6 0x1b6e38183be8daf 0xefa380c707077d 0x1c2c1df47038e12)) (q (w 0x11963878464877f 0x1ac2321c7350c85 0x1cc434f46b18e62 0x1b5e39886d68d3f) (w 0x1c4a362c7330d89 0x1ccc34c47078e66 0x1b5639986d48d33 0x1aaa36dc7330db5))) (q (q (w 0x1cbc35d46ab8e5e 0x1b1e39786c68d77 0x1bc2367c72f0d9d 0x1cbc37d46f18e5e) (w 0x1bce39486f28df7 0x7ba005c7290015 0x1ca438041ef8e52 0x1ab638d86ac8e03)) (q (w 0x1b0235ac71b0d69 0x1c6c37a46c18e36 0x1bf638d86fc8deb 0x1a82384c71b0e31) (w 0x1c6c38146a18e36 0x1ade37586b68e07 0x1b4a365c6eb0d95 0x1bac35746d38dd6))))))) (q (q (q (q (q (q (w 0x1afe37586be8d5f 0x7a373c6eb0dcd 0xf2400f46eb9082 0xd461a8801e8793) (w 0x7a1a6c34d003d 0x20fc00f470b8f5e 0xd0e1a1801e8e1f 0x7a1a7c34f003d)) (q (w 0xf0c00f435386a6 0xf3e1e7801e8787 0x7a389c7df003d 0x20a400f4719906a) (w 0x1ca6426801e8e37 0x7a397c845003d 0x204400f4731905a 0x1cd641c801e8e67))) (q (q (w 0x7a3b4c769003d 0x1fe400f47af9062 0x1d163a2801e8fbf 0xf4a00fc78b003d) (w 0x1ecc1e9401d803a 0x4e00983d28f17 0x1e2a00cc01907a5 0x1f3437543d38f9a)) (q (w 0x15060c985408dd7 0x1c2a3c5c19112fd 0x1f2c387470b8306 0xd0e3d883428e1f) (w 0x1c4a1a9c19306a5 0x1f0c38c47138f46 0x1c6e3db871a8e33 0x1cba394c7d70e51)))) (q (q (q (w 0x1eec398472f8fa2 0x1cce3d587328e63 0x1da239ac7c70e69 0x1efc3d747698ebe) (w 0x1ece3d387de8f5f 0x7a39dc73b0e89 0x188c145401f8f02 0x6400983508e8b)) (q (w 0x11ac45d85ed0fbf 0x196c2db855a8ff3 0x11f423c84b90c5e 0x20a619588ce9023) (w 0x173c3fc850b0fbd 0x232c23584690b5e 0xd423efc4df08ee 0x11dc23e846b06ca))) (q (q (w 0xc043cf47f989be 0x9b44a3482d85fe 0x74424483184de 0x20d644d80130032) (w 0x20e608a81110699 0x20fe08a81111091 0x2106195810d0545 0x2116282850b0031)) (q (w 0x176c426c2210cd1 0x25fe1f7862b1137 0x28d6465847708fa 0xc841494a3789be) (w 0x28e6316864b12fa 0x28ee0d382790529 0xd0251ec9170565 0x16e450f4a3f85fe))))) (q (q (q (q (w 0x23da521c2551483 0x153c2d3820b07be 0xdd44014a458a9a 0x9041994a478ff6) (w 0x292632289450cf2 0x122c23183770d35 0x10c41f14a4b890e 0x170c2638357012a)) (q (w 0x140427f8702812b 0x293e4148820949b 0x95419f4a519012 0x29560d2829494a7) (w 0xc1c3c24a5784ea 0x7141a84a598602 0x226c3324a5b923a 0x142c223852e9137))) (q (q (w 0x297e235834c94bb 0x204a530c47d08ee 0xfbc44d4a638656 0x4443894a6588ea) (w 0xc1c4534a67822a 0x45408887b294d3 0x29b617f88a694d7 0xd02537c35508f5)) (q (w 0x186c32a4a7185e2 0x10dc1d54a738a9a 0x29de219851e94eb 0x1a6a53cc6450cf1) (w 0x10cc1df4a7b81e6 0x16ec3024a7d8852 0x2a0627b851894ff 0x2a0e2f084f30ce9)))) (q (q (q (w 0x172a542c0ad0031 0xa8a543c7030e42 0x2a2e0798a8984e6 0xa8a546c50d1069) (w 0x191c3344a8f8c4a 0xc340f786e89523 0x2e00586bc861b 0x4ba374c3f10141)) (q (w 0xfcc3344a9381f2 0x2a5e1c388b0952b 0x1a82473c4e911cd 0x15343e04a9981ba) (w 0x181254dc1850316 0x3f453d4a9d880e 0x29ee0ca896e81fb 0x119c0c381891341))) (q (q (w 0x2a7e07c82a29343 0x212c550c5b90a95 0x2a8e1a2834b1066 0x169c2d686571139) (w 0xfc401b836c954b 0x1952553c16508f6 0x190432c4aa98b5a 0xb4a17dc2fb1557)) (q (w 0x2ab614c829704ea 0x1c32557c69f0dc1 0x124221fc43f0dae 0x82c2e4470d8716) (w 0xd7435186f69563 0x2512559c3450056 0x16ac2a64ab58d02 0x2ae63408a78956f)))))) (q (q (q (q (q (w 0xa9a55dc6230ac9 0x2aa255ec229044e 0x81c32d4aa98b4e 0x2aaa560c5c5157f) (w 0x25d432a4ac385ee 0x189a562c5c307ae 0x2c07645458a8a 0x2b1e02585648017)) (q (w 0x2b26116822713c1 0x1582565c53d0a99 0x2b3e2018acd880e 0x1b92563c049158d) (w 0xf5c1ae46e58d36 0x2b4e29e854a95a3 0x1a6c38b80dd0999 0x1c8a56ac7050e02))) (q (q (w 0x2ac62d38ab10dbe 0x2b5e114822b02e5 0x2b1a56cc3e10a95 0x119c23d4adb8a7a) (w 0x2b7e16e817095bb 0xc8c570c2f10675 0x169c55b4ae38cd2 0x17141038656956f)) (q (w 0x2b9e2338a6e95cb 0x2ba60c2818b0a9e 0x195a2a2c64f0a89 0x108c1d4464f92ea) (w 0x2bb6066800a95d7 0xcea577c0390699 0xeaa578c2f7064e 0x253c5724af38872)))) (q (q (q (w 0x82c55f4ae58b8a 0x19f42f58692957f 0x6345774af58cf2 0xefc2e286de95df) (w 0x2be631e867c95ef 0x152a57dc32d067d 0x13c257ec5a70b56 0x251257fc47907da)) (q (w 0x17444744b018bda 0x1d62582c3171607 0x238a583c73909da 0x741a74b098d02) (w 0x1c0c39085c69617 0x2c3e1ed88f6961b 0x1cc2582c6811609 0x21a400e80130032))) (q (q (w 0x2c4e05880c29623 0x2c560a980150122 0x3b258bc4230a39 0x2b0c47b4b19819a) (w 0xbdc192833a9637 0x2c7e1aa83a6963b 0xe9a590c6b30151 0x14f42a74b2386b6)) (q (w 0x2c9e2748834964b 0x18ea386c4670e19 0xfb41b64b298d0a 0x3c595c47708f2) (w 0x2cbe1ff8518965b 0x8044a485d10ccd 0x2c7e58f84789663 0x11d4599c4b90a31))))) (q (q (q (q (w 0x2cde009836c966b 0x2ce623b847907da 0x147259dc67f11d1 0x105433e4b3d89e6) (w 0x2d06205845a967f 0x14725a1c4350a3d 0x16d433a4b458872 0x6440c68290968f)) (q (w 0x2d1e2d88b469693 0x12625a5c62d0529 0x19da5a6c0ef06de 0xe345854b4f8c7a) (w 0x643974b0b870e 0xcea5a8c897003a 0x119c4694b53860e 0x2d5e31f865496ab))) (q (q (w 0x15025acc3050681 0x10f43054b5b8b66 0x2d7e12085f896bb 0xd425b0ca951675) (w 0x2740b24b6388de 0x173c27488ca96cb 0x2da615f863a96cf 0x266615f8a191331)) (q (w 0x26625b5c9770525 0x1b457949998cfe 0xe94201851c95e7 0x1f9c15d881896db) (w 0x2dc625c88fe96df 0x196448b85ef15f1 0x2dce178831512ee 0xefc1ad86cb0335)))) (q (q (q (w 0x186c31f820d0a96 0x2dd632a8a730cb6 0x95a5b6c42316d9 0x194c1a0833b0452) (w 0xbc45564b778b8a 0x2ddc2a8864f032a 0x2bcc5b683bf0dce 0x130425d8add06aa)) (q (w 0x1f743f581250972 0xf041e28b1496f3 0x6d41b681f103ea 0x28c456e81630072) (w 0x4c458c812e962b 0x1c4a58cc35b0746 0x30c35180cb150a 0x1fb4031806b00ce))) (q (q (w 0xe12542c7dd0f42 0x2a1409783a701ee 0x14ec31a895f0356 0x1be41128b190a9e) (w 0xefc36d88f70d7e 0x2c5427584d909ee 0x119c55681951462 0x1fac3d18281024a)) (q (w 0x10b421187dd0f42 0x5543f084390e7a 0x2c56033812e950b 0x1e8c13a8b731509) (w 0x17142798ac30fda 0x108c216828116ea 0x17ec5bc85190a3e 0x2a163f587dd0fc2)))))))) (q (q (q (q (q (q (q (w 0xcec27b822911ed 0x2a143c18941060e 0x108c2168b750b8a 0x2de4561851f0a32) (w 0x1f743f085a10aba 0xa0415d87eb0f42 0x128c58d4a858bf6 0xcfc3288ac90c4e)) (q (w 0x18b433e83230676 0x1714279853d04d2 0xa5c31e869c8947 0x2dd423384a30c6a) (w 0x147c28c8423085a 0x1ea440e880f0502 0xefc3738b768947 0xd545798b6d0a96))) (q (q (w 0x12e426084bb15ba 0x2d6c40d853d0946 0x203c40e857f03b6 0x184454287db1026) (w 0x1a4c2fd86150c2e 0x2bea251cb6f0a26 0x10fc58d86158492 0x2b045ac465187fe)) (q (w 0x2b1427b8650950b 0x17ec542851f0a32 0x1e843f58afb8736 0x203c57d4b598fba) (w 0x2bee15d87a9103a 0x2d625bdc2f1052d 0x2dbc289869315f6 0xcfa251cb710946)))) (q (q (q (w 0x2dbe1958afb957a 0x13dc5becb1b01f2 0x147c1ff88370f8a 0xa925bfcaa90a32) (w 0x2df407c81870312 0x146428f83ff09ee 0x25b42f34b819552 0x15942b0896d8376)) (q (w 0x14f45c083470f5a 0xffc5428ac316fe 0x147c5628aa90a32 0xcac182833a96ff) (w 0x17ec5bf4b7d96fa 0xcfa5bfc5130d26 0x2e0e1948b819592 0x152a566c3731599))) (q (q (w 0x2dd25c2c3570b86 0x2dfa57bcaa915ee 0xb4c28986930afe 0x2dd609284a30536) (w 0xa8a5bec4f716f9 0x2e1e07c8b7f8656 0x1464216842316f9 0x20cc4298b7d8a3e)) (q (w 0x128c5ba88810f82 0xfc11880a896eb 0xcac0b9812f054e 0x222c36d86b301f2) (w 0x2c642a5403f906e 0x1c1437186bb16ee 0x12ec26084c50db6 0x2b9c57e46bb8872))))) (q (q (q (q (w 0xfe2bf803e9633 0xfa5c4c3ef06d9 0x10e428a84bb0982 0x2ddc373872c807f) (w 0xd142b0854b0bce 0x14f45c186bb068e 0x17ec1408439007e 0x2a01fc4b91632)) (q (w 0x4ac545806b00ce 0x1b9e07c832b025e 0x1b9c1a383450749 0x13145748281007e) (w 0xca436a403f8972 0x2ddc19d86e3064a 0x2db2574c5c50ca6 0xfe25c803f15ce))) (q (q (w 0x1a4a58cc3730749 0xa6c1698513007e 0xfe5ba81250946 0x21525bbc4fd0a39) (w 0x2b3c28e4b8b8afe 0xc9447b842b159f 0x17143298ae90676 0x2e2c29e8b830a96)) (q (w 0x1ed425d84c10bf6 0x2b741aa882710ae 0x8c0054ae98972 0x4ac1538a8b0086) (w 0x2e2e07c832b025e 0x144c349803f15d1 0x494251829b05a6 0x20cc5c5403f96ea)))) (q (q (q (w 0x2dd4262803f0f82 0x158201fc4a30502 0x1b7c1b7872d0bce 0x2e0c23389a10922) (w 0x13cc5618aa90a7a 0x29a43ca49a1950a 0x2dd6534879295d3 0x144c3498597007d)) (q (w 0x494251829b05a6 0x128e597851e807f 0xa82557caaf04ad 0xa92597c3290376) (w 0x1a8407e8b83837a 0x15825c5c6dd0db2 0x2b3c200c40107fa 0x2bdc1128b6a959f))) (q (q (w 0x1464216842309ee 0xa045bc8af10a3e 0x1f743d087ed0f46 0x1f845b88b58971b) (w 0x17ec3ed8275171a 0x1f845bc8b7c96b3 0x1f743d087eb0bf6 0x1a4c01f87e716b2)) (q (w 0x26843f44b798a26 0x17ec25185190afa 0x2d645bc8b710fce 0x1f9c01f85130d26) (w 0x170c2118af69343 0x196c28f82290c7e 0x250419d82fb0cb2 0x194257bc4c5060e)))))) (q (q (q (q (q (w 0x196c28f863f0b86 0x14644a08ac10cb2 0x1e0c18384c515ee 0x1e843ee87e71342) (w 0x1a4c2fd82810fd6 0xd2c2a546518a26 0x9d45b549a1868a 0x2d244f0881b111a)) (q (w 0xcfc178822d044e 0x2c6c112832d0676 0x179c4f04ac19552 0x2b040c381e90f8a) (w 0x7a655487030e56 0x203c2a78b7314f5 0x1ec441e83450696 0x2a1427b81e894f7))) (q (q (w 0x15fc53d8519158a 0xffc2fd851909e6 0x254a0f4c5190a3e 0x2e1c19d8a7b84d2) (w 0x1c942f34a858656 0x7a654281e89583 0x14642798b730525 0x2b1644187c304ea)) (q (w 0x7a45628a851031 0x70c19882b083d3 0x7a65b881e8958b 0xd1c1a283a5104d) (w 0x31c01780c49637 0x2dce127834096b3 0x18d25bcc1c30561 0x2d6c51c8b7d88ce)))) (q (q (q (w 0x1e1a5c6c2750afe 0x203c3d4881315ee 0x2a165428281171a 0x2afc114863f161d) (w 0x2b0c32c865b0a3e 0xc1c25183410676 0x22043e088330f26 0x14f43ca44a3950a)) (q (w 0x17ec21186bb0afe 0x1aee26287890f2e 0x150419d85eb1275 0x28e4485863505e2) (w 0x1b9c3c3454184ea 0x1aec28e84f30a82 0x1e243bf879308ce 0x128c262878d0f32))) (q (q (w 0xfc32881e90502 0x124201fc5130d26 0x165c01f41e98a1a 0xfe28986930ca2) (w 0x1962251c20f0335 0xc0432b45418c3a 0x1aee20a83968ca3 0x123c1ca46e78ad6)) (q (w 0x54a247c05f0826 0x13ec28c47c181a6 0x31c01780a0950b 0x1a3431d4af7818a) (w 0x2e36343863a961f 0x2e3e20d80570161 0x11f25c8c4f30909 0x17343324b9389be))))) (q (q (q (q (w 0x2e5e2aa889a972b 0x19d25ccc5b90c9d 0x14c09e4b9b8dce 0xc045cc4b9d856a) (w 0x2e7e18089789733 0x124a5d0c5b70a95 0x1fc0a04ba38232 0x2e9e48e8494974b)) (q (w 0x1ec1a84ba98232 0x2eb621e851e9757 0x124c5d7c413072d 0x15825d8c46f092a) (w 0x30a1b9c5e306e6 0x15640da4bb3888a 0x1440a04bb58072 0x25f40da4bb78276))) (q (q (w 0x175c33541b5852a 0x2eee27986789773 0x22a25dec4fb0a2d 0x13ec28e4bbf93ca) (w 0x285e1208a169783 0x7425e1c4190bf1 0x91c30341d180ba 0x3d407f86a2978b)) (q (w 0x2f1e38283bf1496 0x257a5e4c53d1541 0x245c33d8679142e 0x2f361b184749797) (w 0x274a5e7c06d13f9 0x4744ef4bd180da 0x12ec27a851897a7 0x2f5e260895c97ab)))) (q (q (q (w 0x2afe1828abf0681 0x2f660c381890541 0x2f6e1a483470d2d 0x1b9a5eec53f0c69) (w 0x9e45774bdf8b26 0x4aa5f0c2990526 0x2f6c4154be381ca 0xd24135862697cb)) (q (w 0x1a5c3b34be78696 0x2fae2b0883697d3 0x11f25f6c4550a5d 0xd1c4a54bef86ca) (w 0x12cc23b4bf1868a 0x20ca5fac4af17e7 0xd1c4684bf78a96 0x16e44d048d18692))) (q (q (w 0x1b5405a8b2097f3 0x2af4097816b060a 0xee419f833b15e2 0xcac004883b0f5a) (w 0x20aa05ac14301f2 0x26944194b2191a2 0x11ac1a885b71342 0x19143d884770cd6)) (q (w 0x2fee2a788329343 0xa4c13b827902a1 0xbfc3fb87dd058e 0xbc44d084ed0f12) (w 0x69c14c49a18676 0x17ac33a4bfd858e 0x3006180833a97ff 0x1e22601c8d1101d))))))) (q (q (q (q (q (q (w 0x31c36a815705ea 0x2a404586b30186 0x147421080b70e86 0x2441d87ad0772) (w 0x28c19d8207048e 0xcfc0a181710456 0x2cda051c7dd0656 0x1a4c2f6836906d6)) (q (w 0x19e433e89c911a6 0x1f041a182ef05d2 0x119c4d0849301a6 0x13cc1958637107a) (w 0x300c415882f0146 0x53205bcbf5101e 0x2c24421422b82ee 0xcfc18382551096))) (q (q (w 0x1d0c171832b114e 0x5dc0bd8789029e 0xd241a3848885d3 0x11f401981388d67) (w 0x301603183a69343 0x2682603c345068e 0x20ac17486b301de 0x2fd440780b711fe)) (q (w 0x19ea174c7b114c2 0x30262f689a18a16 0x302e00e80130685 0x212c606ca690f11) (w 0xba4607c4df09c2 0xe9a05bc80f016e 0x2042174c345068e 0x23c09e481186c6)))) (q (q (q (w 0xd2c1a2854e9823 0x30561b184789827 0x20da609cc131065 0x13b43354c179442) (w 0x306e363819c9833 0x2e1a60ec0b50ecd 0x30863fb8c1f84d6 0x212c40780b71839)) (q (w 0x6540d38c129847 0xc64149829705a6 0x2fea609c0d70c6e 0xa5c1698195034e) (w 0xd140a782e30526 0x304c06b86370696 0x30845fa8c23016e 0x2fee40780b70ece))) (q (q (w 0xb4a609c46717c9 0xb4e1498297034a 0x1fdc46ac26b11a9 0x54417682e305a6) (w 0x1d9c31b8bf502aa 0x203c05b8bfb0686 0xbb6609847685a7 0x308c169878909da)) (q (w 0x2de40780b70ece 0x19fc27688bf0cd1 0x211c5fa814d0c8a 0x112429b42d3816e) (w 0x124c2098494917f 0x304e26f882e97f7 0x11ea611c3f31675 0x308e611866b07de))))) (q (q (q (q (w 0x19d42a985f316b5 0x13cc33f8b3b0c6a 0x12e406b80d90a32 0x7406c84771826) (w 0x35e41e80d91846 0x742a9c4e911fd 0x35e32280d69827 0x1fda611c67f14f1)) (q (w 0xb8c0a783191052 0x12542098c12984b 0x20f4612882b0926 0xb4c06b80d301b2) (w 0x2dc4238bf5101e 0x366494847681af 0x2c82169caff08ed 0xc04143492988ce))) (q (q (w 0x304e1c788b095ff 0x20dc612c5e10ac1 0x30a626e847c984f 0x1f742ca8aa31085) (w 0x163c3ee4c2b8a86 0x211c06b8c2b1066 0x119c24840b7816e 0x124402f849281af)) (q (w 0x30b61f785da9857 0x532617c391092d 0x30aa618c01509ce 0x103400c4c3388ce) (w 0x30de5fc8832986b 0x121261ccc031055 0x2e4a61dc349068e 0xe9261ec8cb0aaa)))) (q (q (q (w 0x19e261fc5390842 0xa4a5afc67516be 0x11e423e86330cc2 0x12bc54b80189883) (w 0x119c41e80d908ee 0x300e601882b016e 0x1a7c3708bf104ad 0xa8c55e820704e2)) (q (w 0x1b4195833f0676 0x1eb40978c03104e 0x310e3b3880f1076 0x542622c46711cd) (w 0x310a323c647096a 0x2422621c76701f2 0x12c40a64c4788ce 0x124c27980a2829b))) (q (q (w 0x203c05b8467022e 0x18d2051c80f1642 0x76c14b4c4984d2 0x310a626c2931897) (w 0x542051c80f0146 0x191c33482e317e6 0x54600a868309be 0x191e051882f016e)) (q (w 0x14e429983ef1869 0x16dc60c4bf38cca 0x18ac3418bf2986b 0x5dc5fa84771726) (w 0x191c27380b7107a 0xd1c5f480a3105e 0x20ba323c80f0692 0x18ac6154be98d06)))))) (q (q (q (q (q (w 0x14cc0ac866897e7 0x5445f98be909ce 0x28c41786471056 0xcac0b74151816e) (w 0x1d9c0a884f301f2 0x5320a8c80f0286 0x14ca0a6c015188e 0x541158c310d06)) (q (w 0x20ac0a8814d17ea 0x28c41780b70c8e 0x2c8408b8492829b 0x212c60e84b10966) (w 0x12c6359882a82a3 0x4e2259c0ef022e 0x11da259c4b3180e 0x8ac259464789c2))) (q (q (w 0x209c05a8767002a 0x53442581511806 0x28c417880f016e 0x2d627085348147) (w 0x2de407892908ed 0x1f720a6c36308f9 0x11bc06d41518b16 0x14ba115c11304f2)) (q (w 0x11ac23b45358a12 0x203c60780b69253 0x20f400c8c0a97d3 0x300e11b861897eb) (w 0x1772603c117185d 0x11ac60a4c0b8446 0x30763418a36981f 0x20aa617c50b17e9)))) (q (q (q (w 0x192425b4c31890a 0x165c3ee4c438a0a 0x11d43158664989f 0x258a1f4c3e507d2) (w 0x8842ee4963860a 0x314e2368c2a98a3 0x20ba1f4c3e707d1 0x1f7262acbe917e2)) (q (w 0x315662a88270b32 0x209a62bc2cb0c75 0x147a62cc3491152 0x2dc432d4c5b8972) (w 0xa8a62ec5b90602 0x16543ee4c5f81de 0x32262acc551086 0x2aba229c453013a))) (q (q (w 0x309a557c83b0f5a 0x193401f86190afe 0x99436587230b92 0x10843a1820f0336) (w 0x2c6c579854f0b6e 0x141a388330a96 0x20bc1d9834b068a 0xa042fd8c5517d2)) (q (w 0x165c0a8882708fe 0x30844078be50fba 0x119c60a46cb901e 0x209c5ed882b17cb) (w 0x203c365884317e2 0x203a610cbe9105e 0x2a5c5fa42ed85da 0xbb4622846709ae))))) (q (q (q (q (w 0x30845ed8aa31056 0x1b2c4218bf1104e 0xbb64078be9105e 0x20bc5f88a97104d) (w 0x210a365c46717d2 0x135c5fa86cb02a2 0x10e4037415189d2 0x313c4138b1b05d2)) (q (w 0x83c2e487230d5e 0x544419854b0a9e 0x2400286cb1086 0x20bc1d9834b068a) (w 0x2fd432682ed17d2 0x54661c84e909ae 0xece08b81130685 0x28842b0819712d9))) (q (q (w 0xd1c313854f0c82 0x20ec3d683490772 0x9ac5fc834b068a 0xc8c60045c9901e) (w 0x13cc3d6c67d0d97 0x172441b85eb0c7a 0x203c5f38bf91086 0x12e45f4882f0a32)) (q (w 0x20ba2e4c1511096 0x12e44b6cbe90a32 0x124c49883b297b7 0x2f6c2798b2108ce) (w 0x20cc40782ed0ece 0x12cc1a145c98b92 0x119c60a836b104e 0x1d9c4e480a30456)))) (q (q (q (w 0x1ec09c44b385da 0x24c61d9836d0686 0xcc0a082c70fb9 0x28c11584b31262) (w 0x1d9c23380d91392 0x5d460644b385da 0x24c61768767101e 0x234c1d988eb0685)) (q (w 0x24c43a18439104e 0x119c11584b30a3e 0x1d9c5f4882f0146 0x2c844b684f305da) (w 0x12e42e487f7101e 0x1242051c1511096 0x28c05b4151872e 0x2de1b18adc8147))) (q (q (w 0x24ca115c46d0925 0xb043ee42ed8232 0xcea259c0a30767 0x138447645c985fe) (w 0x23ae08a8b9c901f 0x4f4235808514b5 0x1f7405187b108f2 0xd1c4e4882b1382)) (q (w 0x241c15c49318692 0x2706191833892db 0x24c605183b31261 0x12c607781190961) (w 0x6fc03786ad0da1 0xa6c00480050172 0x1a0433240058146 0x179a356c6450b9a))))))))) (q (q (q (q (q (q (q (q (w 0x19fc31d4b218466 0x6e40e38c16973b 0x119c08c8a1a97b7 0x2fa626f847497cf) (w 0x2fe626f86831195 0xd2c1a2854b0b6e 0x305e0e382b4981b 0x25f401c88391159)) (q (w 0x24c441e87b1052a 0xada610c0a304ea 0x296449b49c19382 0x30840bd81770e86) (w 0xba44178063027e 0x24c41b1882717e2 0x4fe61b80a30766 0x6e411980051381))) (q (q (w 0xba42b085651636 0x165c2bf8827106e 0x494051834b068e 0x28c1a38bda800b) (w 0x210c00287dc8767 0x22b2002c4b3027e 0x242c3fb413f92fa 0x1417880a30602)) (q (w 0x141461740058966 0x1a0c465867907de 0x88448b84df0c8a 0x137c34188ed1196) (w 0x24c4051883d0f62 0x30c2259c0051096 0x10641f78bf50a1a 0x29e433b866509e6)))) (q (q (q (w 0x19144988349068e 0xb041d982b68e87 0x209c1b188330fba 0x1d0c340884317e2) (w 0x1442589310146 0x16dc2eb8bf68767 0x245c19d82f10cd6 0x20f43d883b30646)) (q (w 0x20bc051834b068a 0x1442586450966 0x17842f98bea8767 0xcec27983230cfa) (w 0x2fd43c482ff0a32 0x12e427484d709da 0xd2c1a386450766 0x1442584b3105e))) (q (q (w 0x9d415e813e800b 0x20f43d880050fee 0x1605184b10146 0x2c0209fc5090ce9) (w 0x8740d943b38a16 0x12c615d8292843b 0x12ce15d81a712a1 0xa92041c0830761)) (q (w 0xe4c5b14743918e 0x251a485c4970926 0x2cbc1528325019a 0x12741df49318542) (w 0x8cc0df494787c2 0xa524e0c5610aca 0x1da2580c275057e 0x1ddc0098019003a))))) (q (q (q (q (w 0x2f6e23586a496c7 0x2fae220844d0031 0xa8a5fac9171315 0x30860808bf7918e) (w 0x199411082df0401 0x4c5a84c278cd2 0xbc0f14b51912e 0x20c4144402f806a)) (q (w 0x7a623681e89063 0x156a236c3090cb1 0x83c32d45d98bb2 0x90c20e85f8985f) (w 0xc2461782869863 0x30de1ba8564985f 0x1e940c2818915fd 0x24f434087ce9873))) (q (q (w 0x26cc38547cf89f6 0x234043807b0302 0x144c3e787b5027a 0x1a0c3de407b8faa) (w 0x2e3203dc7d500f6 0x91c19f49b3857e 0x62c0c38c36989f 0x30de21b8bc08317)) (q (w 0x25f40e989170561 0x9d43e48183052a 0x295a0c1c7a10576 0x44438541d38576) (w 0x280c23d470b822a 0x280e27984868f93 0x137c47f4a578cfa 0x3186319829498ab)))) (q (q (q (w 0x6240c3810d0549 0x318e2f5898a830f 0x60c3d4832b17b1 0x16dc178866a8307) (w 0x147c30583410972 0x11925ecc255087a 0x13cc33d44658e02 0x131428f4c658bc2)) (q (w 0x238647085e698cf 0x31a608a8079026d 0x181261cc1831871 0x9ec1584c6b8bc2) (w 0xfdc11185da98db 0x19a4276877e98df 0x60c3d282f105fe 0x1dfc315890898e3))) (q (q (w 0x30e43ea82ff18e2 0x62414381830f4a 0x31c60c187a5030a 0x1c2a639c40d0a71) (w 0xb040a0813b010a 0x1dfc17f828698eb 0x6243d08c7502ee 0x1d740c187a5030a)) (q (w 0x1c2a63ac1870f52 0x1f3c03d87b517de 0x13b40c387a90eba 0x1ef414382ff0efe) (w 0x60c3d28c7118ea 0x30e43ea8189030a 0x26fc3e787b480f7 0x1ef461c87d500f6)))))) (q (q (q (q (q (w 0x1d741608c7118ea 0x133203dc1870f52 0x1ec3d0418787b2 0x62c2c887b480f7) (w 0x1e8454d85790f8a 0xbc43bf8c190b6e 0x1914145828701ca 0x1f540c2818900f6)) (q (w 0x1ee0c187a51872 0x62e17f89090efd 0x19b2385cc390fa9 0x12e423b475d8ba2) (w 0x1e86042813c8eff 0x6140c4818b050d 0x1ee423381830f4a 0x1d9a03dc70b00f6))) (q (q (w 0xfdc6054005800a 0x6163408c628307 0x2fea0c4c68914b9 0x169c4a3418b88ce) (w 0x1d9e1608c688e17 0x28e23d2c4d71179 0x545d847a98c8a 0x1ee63228b608f6b)) (q (w 0x2a1a3dec6890fbd 0x81457247c58b4e 0x1f562358b2c8f9f 0x2a623dcc67f0f71) (w 0xd723efc07b01c6 0x1bc41ae494787be 0x6641454a398e0a 0x2a1e341894494bb)))) (q (q (q (w 0x2a6623180f50911 0x2abc3724a9b86ea 0xa82372c07b04ae 0x158a16dc2d905b6) (w 0x25ce116822912e6 0x2abe01c855906d9 0x14f4572c3750ac1 0xe9422f8a6e965b)) (q (w 0x4040964b61890a 0x302e32286349763 0x19b62e883170cd9 0x121a61cc043037d) (w 0x13d42308c6381ea 0xd7437686d70d2a 0x16ec2a54c6980f6 0xa92638c62106ae))) (q (q (w 0xe9263ac10704e6 0x13ec45b4c7786ea 0x31ee262865a98f3 0x16e45654c7d8b72) (w 0x320608887ae98ff 0x253e2dc894f13dd 0x2762641c5b90aa1 0x32162b889d98b62)) (q (w 0x321e21e843910b5 0x2512639cc730a65 0x8cc3044c898cfe 0x82c3e24c8b844e) (w 0x12c23e2c6050c12 0x28ec3ea44b184ea 0x20e1b280829477 0x323607d84ff090d))))) (q (q (q (q (w 0x1462647c6ff0705 0x512648c51d07b2 0x1ec522414580f6 0x1a5603d8694948b) (w 0x1a8a34cc07b0d31 0x1ec34d46a380f6 0x1a8603d86a08d37 0x1b7a36ec07b0db9)) (q (w 0x1ec36c46df80f6 0x1a7e03d869e8db3 0x7ba36ac07b0da9 0x1ec52541ef80f6) (w 0x23de03d88f69497 0x2aca186c07b0619 0x1ec56a4ab380f6 0x2e03d800a95ab))) (q (q (w 0x2ac2576c07b15d9 0x1ec07e4ab180f6 0x2e2e03d8b8a81fb 0x24c25e3c07b178d) (w 0x1ec418493180f6 0x20c621188f680f7 0x324e35086d10381 0x61c380c7010e2d)) (q (w 0x325e35086dc992b 0x326635086d1037d 0x5ba64dc0cd158e 0x23da64ec0cd019e) (w 0x78a64fc43f049e 0x1a543534ca18116 0x1a843644ca380e2 0x1b3c0df4ca5833a)))) (q (q (q (w 0x10dc3044ca78db2 0x4c00c87ae9953 0xefa655c877003a 0x170c47b4cad8d46) (w 0x196432d86410c7e 0x88c1108164995f 0x1b5c38884c89963 0xa240148ca48993)) (q (w 0x7ec18e4ca5850e 0x65c1434cb383e2 0x32de15d896e996b 0x32e627c84f50e09) (w 0xadc15981c312ad 0x284a65dc2c312af 0x245c33e4cbd857a 0x9ac08082a2997f))) (q (q (w 0x330e07d84869983 0x227c2d785b50ccd 0x44408a86ea8ccf 0x30cc2338150998b) (w 0x331e26f88ca9867 0x2aca2e0c5c111ed 0x7441594cc981be 0x164442c41d18562)) (q (w 0x144433e4ccb916e 0x16cc2da8b7c999b 0x1a8c3854b7d84ea 0x323e3518c8e999f) (w 0x15c415c836f1309 0x227c60c879899a3 0xa94312869699a7 0x16bc2da866499ab))))))) (q (q (q (q (q (q (w 0x33661b5855a99af 0xa5266dc1130279 0x6d266ec275057a 0x199a66fc275057a) (w 0x313a333c2f10602 0x2a3c34b4ce18646 0x16d449d4a8f8202 0xbfc669493b8b62)) (q (w 0xbc42d785b50602 0x2fa62338be899a7 0x19f2671c32b103d 0x33962d885b50a12) (w 0x3332673ccd30681 0x9a44204ccd8646 0x834108854c99d3 0x16c42da813e99d7))) (q (q (w 0x33b61808338827f 0x33be17982fd0dbd 0xae2678c30511ed 0x2efa679c32301de) (w 0x43c5004bbf86ea 0x338433b4a0186fe 0x201a67ac5b10b6a 0x91c158827519ce)) (q (w 0x99c0ef8c4f0646 0x33d430b81f703fa 0x1b62627cc4f19c6 0x19da671c19b0d8e) (w 0x339e2d885b50646 0xcca67ac10d116d 0x7f42848ce505da 0x7546274cf783fe)))) (q (q (q (w 0x338430b867683ab 0x7dc13385b10b6a 0x1b7c396461783fa 0x185a670c5e7189f) (w 0x1841cb41d583aa 0x185e0ca828680c3 0x18ea67cc5e511ed 0xb46344cfb858a)) (q (w 0x33f612888f698d3 0x33fe4e086a10da1 0x2162680c30113dd 0x30ca681c897186e) (w 0x10dc43b83cd167a 0x340c434885910ee 0x16642c1868710ee 0x1fb431d8595112e))) (q (q (w 0x341631288a89a07 0xa64319866108ed 0x34261aa89f89a0f 0xafc40386670675) (w 0xc8c0ff81fd0666 0x16d468186390cee 0x16c1cb46678b62 0xea41ba88689a07)) (q (w 0x1d4c22e806d027e 0x216421083cd078e 0xf1e06f8b8a827f 0x3cc095445d81ce) (w 0x153c251854a9a17 0x343613682868947 0x1eb2687c0ef090d 0x21a23d6c5b10b6a))))) (q (q (q (q (w 0xfe3268667007e 0x13cc3718b4504ad 0x32bc25d87ad0db6 0x14f43e78b85159e) (w 0x20f42d2858b1106 0xd0419d8229112e 0x1b6a3d6c7ed0602 0x8cc2f3872517aa)) (q (w 0x2b3c01f8a23165a 0x162c441853d170a 0x201c44b883d0b4a 0xfe3bb87ad0fda) (w 0xfc446857f0fd9 0x33464b403f912e 0x1a7c38e47ad8052 0xfc3448876995f))) (q (q (w 0x165c42c403f912e 0xfe01f88970fda 0x22342cb8459027d 0x75430c87ed0afe) (w 0x4fe44b85af0b62 0x21dc28e84f3168d 0xfc30c8421027e 0x225c0ea85af0b62)) (q (w 0x1a0444b403f8eee 0x227a09fc03f113e 0x16bc09f803f198e 0x147c25c8cd6968f) (w 0x18642108b4710ee 0x7542d785b1027e 0xfe01f889f112e 0x10b41ab8ad90a3d)))) (q (q (q (w 0x19c34c86e2827f 0x14c256cc25700d6 0x16bc5fc4b4788ae 0x147425d8a7c99af) (w 0x3fc3514d118a32 0x312454f4d1381ea 0x2a7e2d985b508ce 0x345632082f90cad)) (q (w 0x345e44f8cd710ed 0x2a68cc32319c9 0x1142318d1b8046 0x121c0958301060e) (w 0x259407d83410916 0x34763bb8d17107a 0x11423180230d35 0x1b6424584870256))) (q (q (w 0x16944b28af101f6 0x94468b8777107a 0x347668e803f0496 0x34744348d1910ed) (w 0xc0425888069a33 0x347e3f6833b05e2 0xa8a690cd191a2e 0x312649980ef1892)) (q (w 0x348e2d985b508ce 0x349618282510671 0x21a443b85091a45 0x3464690881f1a3a) (w 0x182410586049a33 0x15840268c689a3b 0x2b2c29e89e10a96 0x220c2d2c83d0b4a)))))) (q (q (q (q (q (w 0xd0430086030b22 0x16d4434866b05e2 0x146425c8c910b5e 0x10dc42c87ed0852) (w 0x346401f87770a3a 0x21642c2888d11fe 0x146428e84b9086e 0x227c68c803f0fda)) (q (w 0x31a634986768b5f 0x17ec2d885b50646 0x34642d7864d0a26 0x347c690c03f0cce) (w 0x13042d24d1f8b5e 0xdec44185b90caa 0x223449e8ccb0abe 0x6e41b7861d190a))) (q (q (w 0x4043a1848b090e 0x16cc0ff87cd03ee 0x34643bb85af0fda 0x169668f881f007e) (w 0x16944348d21153d 0x16963bb8d1f103e 0x23da2d7c3e10c09 0x10c66a47438496)) (q (w 0x169254fc101008a 0x3122665cd1709f6 0x13cc2d985b50656 0x2df440f84670b4a) (w 0x26a25becccb10d2 0x13cc2d885b519a6 0x2df44038c498b4a 0x220c0ca894e96fb)))) (q (q (q (w 0x12c4259829505e2 0x2df43f682bb04ea 0x1b543664ccb807e 0x24ee279893a99ab) (w 0xcec54583070015 0x4bc0118a9f1276 0x332c40f81010256 0x2df43bb85a5107a)) (q (w 0x18123bbc869100e 0x20f62df865507b2 0x78a3bbcc490eed 0x100c1d246178c2e) (w 0x31261aa893b87fe 0xc8c6658d23103d 0x21dc2d284f319ca 0x33540e04ccb8eee))) (q (q (w 0x201c3658ce499ab 0x2df443b87771996 0x16d434986748eef 0x169427985fb0b62) (w 0x2df43bb85130c9a 0x4e201fc667007e 0x4ec01f45a580e6 0x1dde0bb83208ccf)) (q (w 0x6e44468a2310b1 0x4f415a8c17011e 0x1ddc14c4859807e 0x331404281a50282) (w 0x1fb4259888310b2 0x7fc0fb82bd04ea 0x1e620fbccd7007e 0x1dde01f817714d2))))) (q (q (q (q (w 0x26fc0428a3b0dd5 0x1fb41638bb70282 0x227c0fb881f0eee 0x7de43b803f19ae) (w 0x33145c78b590ea5 0x148c44b866704aa 0x339c33e86890a4e 0xb0419d83410646)) (q (w 0x335c44f83010fda 0x7540fe85b10b6a 0x207a0eac807007e 0x201c43b81d51052) (w 0x33dc01f41d583ee 0x75643b81d510d2 0x33320fbc61b0ac5 0xf441e685b10b6a))) (q (q (w 0xf360ea851308fe 0x331431a846b14b5 0x16cc3e685b503a6 0x1fb413a803f0582) (w 0xf34669833a87a3 0x21021e6c3d1100e 0x13ec1e8c10d118e 0x16ce2608b428a47)) (q (w 0xf3440f852303a9 0x199e11a8608879b 0x3aa375c10f0d35 0x280235cc6950d72) (w 0x8d42b14753837a 0x6540f14777845e 0x1f3659988fe8f33 0x7560ea83cd10d2)))) (q (q (q (w 0x19f23f6c2110c15 0x75427985b10b6a 0xf3449988688b63 0x16c20eac1d509e6) (w 0x4640ff81fd0666 0xfc1e6886903aa 0x75607d812a807f 0x12220fec68314f1)) (q (w 0x344c35181ff86fe 0x16c62e28656879b 0x22522dac6410cad 0x95430548078c0a) (w 0xbf40cb828c903f 0x16c618285b090b3 0x16d2434c2bd0569 0xaf4412487785ee))) (q (q (w 0x9d443448838efa 0x16b42d5862690d3 0x10162028604911b 0x343244bc3e10b95) (w 0xcb436c489f85f2 0x8c40b848c7864e 0x198c2ad4171845e 0x175c48b8a788463)) (q (w 0x2e5433287d11042 0x21e2500c03f0c8a 0x8725a1c6830d02 0xac201ac55b006a) (w 0x122210ec191031e 0x4543d74b59820e 0x2e3e08a872896fb 0x2a22662c5f5150d)))))))) (q (q (q (q (q (q (q (w 0xfc1004a89820e 0x255601f89548403 0x245a4bbc03f12ed 0xfc4a44917807e) (w 0x286601f8a189293 0x28f2456c03f1159 0xfc0094a3d807e 0x6601f80188027)) (q (w 0x211200ec03f0039 0xfc5984845807e 0x2ce601f8b389663 0x2daa59bc03f166d) (w 0xfc4cc4b6b807e 0x2c2e01f8b0a9333 0x309a5e5c03f1795 0xfc5fa4c27807e))) (q (q (w 0x2fae01f8bea97eb 0x32fa65dc03f1975 0xfc4ab4cbf807e 0x182c11685e8807f) (w 0x2aa444e49578c0a 0x2df60888b7c9997 0x1eca666c0ef1419 0xca436e4cd38026)) (q (w 0xfdc65885da99af 0x743944cb18cd6 0x32c6658816499cb 0x339e00e801919a5) (w 0x33de009801d0e25 0x2922686ca190961 0x34341498d1784ee 0x347e56389c09a33)))) (q (q (q (w 0x3392690c61f050d 0xce2672c0130032 0x348e1438ca5040a 0x349e17982fd0db9) (w 0x1962694c3070f05 0x138c5b14d2b9a42 0x29e42fa85f3184e 0x17bc4a44d2d950e)) (q (w 0x19143af8d2c9a5f 0xddc2444d2d8d06 0x6440c682949a63 0x34d62f0867a9a67) (w 0xcea698c10f1a61 0x2df445642f785ee 0x2df63df819f034a 0xad25bcc91716f1))) (q (q (w 0x238a69bc18f139a 0x4ba471c68312aa 0xc9c47b406580ca 0x240608a89009a73) (w 0x34ee12d82610401 0x7269ec0fb17c5 0x69c65b4c439886 0x5b40a383be9a7f)) (q (w 0x19d2023c04706fa 0x10642884147882a 0xfa1beca791316 0x6400f403f922e) (w 0x21c26a0c013003a 0x228a6a1c7ff0966 0xa526a2c6830d12 0x2df6163827516fa))))) (q (q (q (q (w 0x19aa5c7cb8f1049 0x32d26a3c5d70636 0x2d0c5ca4cb585fa 0x305a6a4c64510f2) (w 0x5ec39c4d4b84fa 0x6467b473982ee 0x353613a8c1699ef 0x353e194824b067d)) (q (w 0x7026a8c255147d 0x71c1584d53845e 0x122402083a69aab 0x350c40b4d5786ee) (w 0x64460b87c69a87 0x71c4f08772982f 0x1b3c3824d598372 0x35761ec83a49ab7))) (q (q (w 0x6e40e385631115 0x245a6afc5ab0b52 0x358615881e3042a 0x22b26b1c0ff0d41) (w 0x67c48b48ad907e 0x359e080812a9acb 0x198c12d85f10c31 0x25d44dd45f19292)) (q (w 0x21403c872892eb 0xa641888a489ad3 0x1ee42ed8b3a9ad7 0x9dc0cf82009adb) (w 0x122a6b7c2930532 0x158a6b8c4f906f6 0x17026b9c5e50376 0x322c64945c18b7e)))) (q (q (q (w 0x7840ef80c69917 0x35de2f98a869aeb 0x35e6282850b1069 0x1cfa6bdcb8d10f1) (w 0x339a6bec12f00da 0x4b26bfc4d309c6 0x12126c0c0ff00ce 0xddc6564d8386de)) (q (w 0x36164f1834e86ef 0x231a657ccaf0b8d 0x1a6c4634c1b9836 0x362622785389b0f) (w 0x1c6a6c5c1110569 0x23da6c6c111022a 0xdec6564d8f832e 0xbf40ce4d9186fe))) (q (q (w 0x1aa2145c2890516 0x9545ae4d938d8a 0x335e1928cd696bb 0xa32471c4e711c5) (w 0x10e41d44d95804a 0x3666161863a9b2f 0x366e07f837f13a1 0x309a6cec9550cd1)) (q (w 0x29e46968cc509a6 0x1f42662c75f0c8a 0x106453c4d2d8b16 0x18d220cc6450cee) (w 0x10a456a42e785ce 0x368625488349b3f 0x7400980190e35 0xc6c2f78bf49b47)))))) (q (q (q (q (q (w 0x164c3fd4da592aa 0x17b46d086789b4f 0x17442e78bf5122e 0x19143e988e90cd2) (w 0x17d45fa4da18d02 0x36ae2fc898a9b53 0x36b62ea84ef0cc9 0x309a6d5c4191b55)) (q (w 0xb7c18e4daf8972 0x36ce0ba81369b63 0x33e26dac24b1a4d 0x17cc45d4cf98bc6) (w 0x1ba601b86e89b6f 0x240265ec2751979 0xaec6a649018582 0xece34183b29a9b))) (q (q (w 0x2ac26dcc17b168d 0x11846464ab18416 0x323e1a38c8e991b 0x35ba69bc1911a6d) (w 0x1a046d24b499692 0x345e13a8d169adf 0x1702686c2bb1a19 0xd1c6c845c18b4e)) (q (w 0x33e62d48cf89b23 0x34624b9c1bb12e5 0x18cc23b4d19858e 0x369618c84ed0526) (w 0x2e72662c6831989 0x18b415c4dbb857e 0x36846978bf49b7b 0x34be58286810fa6)))) (q (q (q (w 0x17a254aca9511d1 0x32e428c4c4f989e 0x25f44564dbf8d36 0x1f4c15e8275197a) (w 0x211400e8cd2915b 0x1b7a422c50b0a0a 0x2d22669c2510496 0x245c0c24b499292)) (q (w 0xb0401f4dc1960a 0x37166b787949b87 0x2a464a48a910401 0x216a5a8c50516a1) (w 0x4aa6e3c779011e 0x66403d4dc981ea 0x1fc242cc859051a 0x13a467b4dcb8cfe))) (q (q (w 0x21344654dcd89ae 0x63c15a484d8c8a 0x2ccc4264dcf8322 0x6145ff891709e6) (w 0x7241004b338c8a 0x374e0ea87609ba3 0x36d619d8db5067d 0x23b26eac403191d)) (q (w 0x135c5934dd785e2 0x8de11b8200964f 0x376626b84e91a81 0x26740958cf30675) (w 0x21346d4499d85fe 0x376e26f868311c6 0x297409580f51ac5 0xbd418186dc9ac7))))) (q (q (q (q (w 0xd5c21783e29bbb 0xd6c48143e38b76 0x1c12481c19914ba 0x121c525846118e2) (w 0x37861f2836c9bbf 0x12326f1c0270a9d 0x1b7c1448859008e 0x1dc41a082510496)) (q (w 0x2d8c16b83d50baa 0x1414178875b063a 0x21343bc84f30a16 0x33145fc88ed1bb6) (w 0x146e9857f0d06 0x1d8c3ba875f0eca 0xae2023c1d509be 0x213418e891704f6))) (q (q (w 0x3bc34188ed1bb6 0x71c3af84df008e 0x11e0ea8dd30eca 0x1dba246c26d0511) (w 0x15fc3bc8de5986e 0x37a62c2876a9bcf 0x7546e980471bce 0x118c44686d4808f)) (q (w 0xb640e08c930d9a 0x8bc0128a9f041a 0x33041528bb1124e 0xa6c051826b11ea) (w 0x8141a0488d8202 0x33025d8c2fd051a 0x20a40234dd38656 0x3672023c1d50ec6)))) (q (q (q (w 0x25fc4654d9d89da 0x25fe276890908fa 0xf4c00c801d0699 0x11ea6f3c36b06ce) (w 0x4c59b801d06a2 0x25fa6f5c3d30032 0xd5c1bb4ded8af2 0x1aca1abc3ab0752)) (q (w 0x122a174c2e9024e 0x12e45424377808a 0x37c6376835e9bdf 0x2c526f9c3d7074d) (w 0x15d451b4b1581fe 0x325a6fac57b0d1a 0xb5c128824b00ce 0xbc418e8341025e))) (q (q (w 0x137c34186690442 0x1e243c8864517f2 0x1e8c6ed4df78f2e 0x11a46f34ded9bda) (w 0x1064484847d12fe 0x37b43df884d122e 0x9444634ded89da 0x37ee1a08df98676)) (q (w 0x17d430289551869 0x1f940e385710bc2 0x1224097836f0742 0x1914484845f0c5e) (w 0x37dc6f686830f7e 0x11c06f80e701ca 0x17d44d386769bdb 0x203c471868305e2))))))) (q (q (q (q (q (q (w 0x1eac3c388170c8a 0x203e02380e51bda 0x1e6c43c8ddb1041 0x3ec4074ded8fa2) (w 0x203e02380e51bda 0x324a6f6c323119d 0x34c466082a50652 0x15746fb890908be)) (q (w 0x11c06f80e701ca 0xa6c051826b0202 0x203e407829b14a2 0x1a0c26f814d146d) (w 0x34c63c8878d14a3 0x25fe276814d12fd 0x25fc40987b71bb5 0x36a46ce4df78d06))) (q (q (w 0x36a632284ed109a 0x95430a8d270681 0x726fec6a11946 0x117c4844dff8296) (w 0x37f402284891c03 0x20bc06f80e7025e 0x203c6988df710ea 0x37de07d804701ca)) (q (w 0x37da701ca631981 0x2d0c4bf4df7983e 0x3946988df710b6 0x3502407c80f008e) (w 0x2ffc1d985cf0a0a 0x1a043c8864517f2 0x36a460f88169a63 0xf4c3fc4d418f7e)))) (q (q (q (w 0x173c28280191bd6 0x2fe45ff83b30d5a 0x34c42768d410c8a 0x203c340804701ca) (w 0x203e6b789128ff3 0x244e392870b12ad 0x23644abc0451bf9 0x1a8c4894d3192ca)) (q (w 0xd5422f8d570d32 0x24f427c847d08ee 0x1574698843712ba 0x1e243cb80df01ce) (w 0x244e6f780e50f36 0x117c07d84fb090d 0x11c3fc89131212 0x34c62f98de69227))) (q (q (w 0x147464880451b3d 0x23646468a85025e 0x309a6a0c0fb09f6 0xcc416a8d371bde) (w 0x191434081850afe 0x1fe648987f908fe 0x13b469bcae10cd1 0x6141918cc10f0e)) (q (w 0x3943fc86450d02 0x36a23fcc913008e 0x1efc6d449138f46 0x244c3c14d578f22) (w 0x244e33f858301ca 0x13ec3c6893d0f35 0x36a66f681849b3f 0x367e3c887871b3e))))) (q (q (q (q (w 0x37b61e083c50a21 0x37b42ba857b1135 0x13b433483131492 0x19fc2c089131b3e) (w 0x39423f8df50c8a 0x339a189c7f9008e 0xddc3ef47f989d2 0x19e436e878509e6)) (q (w 0xc9c19682511bb6 0xd044b287f50646 0x1fdc40288a70676 0xbc434180fb0c8a) (w 0xdde3d384df11da 0x11c1bb87bd1011 0xae2023c3130f4e 0xcac61041218242))) (q (q (w 0x244e2c287d886ef 0x1ffc27d893d0ff6 0x30861898809008e 0x34de34086451a6d) (w 0x37bc61081850646 0x11e18980470ffe 0x15c23fcc4d70ff1 0x121a610c62903ae)) (q (w 0x1435c4d9f88c2 0x1a6c0858a4a8d73 0x1d840e382b89bef 0x121c3b280ef122e) (w 0x11ec319845f114e 0x14141788b6307de 0x23b442684f30a16 0x2fe426f8683198a)))) (q (q (q (w 0x3794662c0470ebe 0x37a43b04de5808e 0x379602387791bca 0x1d7c6f286811665) (w 0x2cce0238cc50ede 0x1d92662c4c311ed 0x11c3b18b331052 0x2cce6f68a48808f)) (q (w 0x352a6f2c2550e79 0x1d2a6a5c2c10222 0x24040ba832314a6 0x38435047678ece) (w 0x38161358b7e9bd3 0x11d2703c0e914b9 0x2362704c4d708d2 0x38364488e0b86ea))) (q (q (w 0x190a707c0e51acd 0x103430c464383de 0x85459385ed128a 0x191448b8c270ba2) (w 0x36861988da10fa6 0x3846243845f08ed 0x326a709c6210909 0x43414382890052)) (q (w 0x22a424586250c42 0x1f2270ac375177e 0x302a3e4c45f0c42 0x21345ad831d05c2) (w 0x385e26b84690d5a 0x208a70cc1951595 0x202c6978e1b8a46 0x1d5c036885c9a5f)))))) (q (q (q (q (q (w 0x387e23486349c3b 0x38860c8819307a6 0x64524835105cd 0x3884288801d0026) (w 0x1f6a173c37d0c8a 0x1fd2288c5951052 0x14446d3880319ea 0xb9c2f68c8909e6)) (q (w 0x33ec2c387a516b6 0x2d9c289847f0af6 0x3c5c4847a99eb 0x232c31a82e104fe) (w 0x2d6c17384d708d2 0x19142bd85930b0e 0x9ec605427f96ce 0x61470b837c85c3))) (q (q (w 0x376469e8b6285cf 0x32cc1738c2709ae 0x144c23f827f1ade 0x19145b38e2119ea) (w 0x245c660873284ff 0x4c00c8b630646 0x174426b837d003a 0x388413f8b3b0cd2)) (q (w 0x2d9c322851308fe 0x85430c427f99ea 0x1e8c6b745d18ba2 0x174418e85110b2a) (w 0x3224206841905be 0xb9a13fc27f0bda 0x135c2f786691b3a 0xb9e322837d1316)))) (q (q (q (w 0xcca288c40d0ba1 0x35b22e8c1f103ea 0xb3431d4cf59b62 0x37663128a0c9b4f) (w 0x36ee2918dbb0fb5 0xb9a70bcded1135 0x38963df8e23922e 0x17b45fa85111289)) (q (w 0x2ffe2828bfe8a23 0x173c3d283b319ed 0x188c4204cc7998e 0x389e23d83550a96) (w 0x137c3de81891c41 0x2e4c465862b07de 0x1e42714c4df08ee 0x20a440b4e2b9a7a))) (q (q (w 0x11fc3ff8e251c5b 0x13cc45d4e2f909a 0x232c2db8e2717ee 0x21343df8a910bde) (w 0x2df440b810d0656 0x2c0a713c8711c5e 0x38be3df8e250a22 0x38b623f87ff1c5a)) (q (w 0x188c1388a45066d 0x35ac42082f1032a 0x2fdc27984ff1a32 0x4341638b49044a) (w 0x2df440b8d198656 0x135c65583fb1c5a 0x21c43df882f1c4e 0x2e1c3b74d6b96ce))))) (q (q (q (q (w 0x205c3ff8e2784d6 0x22ea712c84d1c4a 0x40423b845f1406 0x2a442f78bf5102e) (w 0x1efc23f884d1c4a 0x359c40b4e258ede 0x11fc3ff8e2f01ca 0x291410286dc9c5b)) (q (w 0x323419b862304e2 0x8946ee832b170e 0x29161fd8875105e 0x2d2459882771895) (w 0x2a7c3ef8a451292 0x1914417812b025e 0x2c145fa88170202 0x32aa522c5ed0f7e))) (q (q (w 0x37aa598c4d709d2 0x312e3d288cb0b9e 0x37c0738a9f0d41 0x38be03689649bd7) (w 0x1b72718c375151d 0x4bc19483251bd6 0x4046608cb50256 0x31944e84deb84d6)) (q (w 0x22f626f88bc98cb 0x14bc20788bb08ed 0x17844e84e338a16 0x117c5018a789c6b) (w 0x404660832308f6 0x38e615d8a189c6f 0x2a3c4e883231a69 0x11042974d358202)))) (q (q (q (w 0x38f641487fe9c77 0x33ec71fc5d119e9 0x2e72720c41918ae 0x1f9470787ff0592) (w 0x312a707c4ed0f22 0x30a1d9c4df0766 0x14bc0be80330836 0x31cc3098b890dd2)) (q (w 0x312c4658b93088e 0x30f2309c66d09be 0xf4c1a8466d89be 0x312e2858d768dd3) (w 0x2102501ca030cf1 0x37660868d779bb2 0x40469a84f30915 0x390e2f08bf49a6b))) (q (q (w 0x10b4722c4c30a3d 0x4e42358baa9c8f 0x337a724cbef08ee 0x36bc28c4cdf97de) (w 0x11fc17384fb0662 0x36be3ed86450f46 0x245c5ad8e1f06f9 0x191458282751b82)) (q (w 0x11fc3d187db1b5e 0x1e9c71187f4960b 0x2c162918b049b5f 0x14f45658acf1b1d) (w 0x1f0c23f82e69b1f 0x2c1658287e49b83 0x388e5828def0d59 0x205c725c2f1114d)))))))))) (q (q (q (q (q (w 0x23a459887bf0a22 0x2c142e685fb1a92 0x97410045cd9c46 0x117c6c183b084bb) (w 0x152a582c8e7011a 0xdfc29e88591992 0x1d8402387e911be 0x1f8444d83ef160a)) (q (w 0x379430086451196 0x1fbc3ec893d0c06 0x8a43ee87e70fd6 0x1084648833b0682) (w 0x19145dd46038a3a 0x180e19d83230c06 0x2eee21484bd1a71 0x1fac3f7878304a2))) (q (q (w 0x324448282290fba 0xd0419d85190a3a 0x13ec2e682f10c06 0x37bc33446039bde) (w 0x180e3018cc98c8a 0x379c00e83530461 0x13a426b80190026 0x99e10a82668463)) (q (w 0xd4e0ea80e31a81 0x1fba6a0c45f1a1d 0xe2467b4d838b9a 0x2c1470487130762) (w 0xd8c6078bef011a 0x14743f084b90842 0x379427d893d0a32 0x360c17886030682)))) (q (q (q (w 0x126c0aa8c94811b 0x10646d58cf71966 0x12e421488cb0baa 0x146428e8c910646) (w 0xbc432680470676 0x1e0a582c7eb0fba 0x1934582890506a6 0x13ec3b087eb0fba)) (q (w 0x360c30185cd011a 0x1472046c7e51992 0x1f7464885191776 0x92c12884fb0fd6) (w 0x1f6417f8a3f0676 0x144c04686810fde 0xcec1288cd68b9b 0x13ec4c846038682))) (q (q (w 0x173429187db19be 0x144c04686810fde 0x10cc72245cd9bde 0x1a041a987ee9323) (w 0x23432685cd0ec2 0xd4e3f587dd0a26 0x23628986810119 0x173672480ef1c21)) (q (w 0x13ec3d1893d0fc2 0x1e0c27681750fde 0x19145ec873d06a6 0x3252582c08d0fde) (w 0x14742148bbb991a 0x1f743268c910a32 0x1d8427d87ef0fd6 0x2361a9808d160a))))) (q (q (q (q (w 0xd4e52581051bed 0x32c2380c7010999 0xdec46f4a4b89da 0x5d42e64b058bc6) (w 0x292e0ba8a4a8b9b 0x1fba658c62f0ab5 0x2a1449e84b90d5a 0x347c2454cc989f6)) (q (w 0x337e45483750c42 0x1462664ccc90119 0x1f826c1c4f5097a 0x12e40a64cc99992) (w 0x23466484fb0a32 0x146425e8a7c811b 0x3a44814cc98a3a 0x3a607489249207))) (q (q (w 0x2d22492c0290d71 0xd4c3824df7858e 0x1f1c1734e099206 0x8a41918e15030a) (w 0x11fc17f8a3f0676 0x61a708c2810a26 0x337c23086cd0e0e 0x2b8c1734e159152)) (q (w 0x2b8e289847f0c8a 0x3854571857f0f8d 0x14046864d1c22 0x14741408523024a) (w 0x384634085190972 0x6143678cdf1035 0xcec40e83230e0a 0x36bc1788d331432)))) (q (w 0x11fc322884d0cd2 0x28664868125000a 0x36bc01f89050f0d 0x121c077884d1242) (w 0x11fc50c8461097a 0x1a0425c890d0a26 0x147428c8c910846 0x2866291808d1c22)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(5,19949194611137382822494212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,6789194545579405975685),(24,7379454324941129851014),(26,71335072983970160288530573),(31,6789226072426266509462),(35,1139537711398584407),(48,1035941177416278183),(50,13745371881479),(61,2150098844208105591415719610859524),(65,936859236700397701),(70,139099495997527),(74,4612140924325849178129),(79,108313439240333),(81,1491011),(90,9445746397715199426717),(91,125908847091913),(107,14899929286),(108,1720525),(116,30240126771205),(126,14647012062339038109700),(144,529895767542884515523658399878),(145,117659959222405),(159,454917444944371785),(162,262466865186185465618499870747),(163,1153058958460182727),(165,9224371956933029240979),(166,15369732297),(168,69521425950599287018160262),(176,66498963705999737239085202),(184,51680200941594),(193,138554573168781),(194,139104396042430),(195,12839492372788973019164),(196,132506252443855),(197,14430101654),(205,1315079681447600132),(206,1315106069726666756),(217,810742502202318980),(218,8412544059460740776068),(219,1026919682631049348),(223,1324087980348203014),(224,1324114368627269638),(231,819750800968704134),(232,69520245219352135872135336),(233,100617462030469),(234,5838675988),(244,14698602694),(247,1806001728584532012),(251,67627347927078),(254,139103322226878),(255,463918595878076423),(256,102266259734690),(269,9298019301845659697308),(270,104465954168995),(277,122060489285782),(280,9335083947121561804964),(283,860289795288826018),(302,8892168410377017901201),(307,1080967826297438376),(319,5192923331459230483883081545211957),(325,10773348928149528936452),(361,1135030266031128732),(365,33539064520742),(368,1139534964633067703),(371,633901773564544893548682969250),(372,391853304252145685),(374,122060220588185),(379,8389115963),(381,68725651234845),(390,307041168527758110209454997532),(393,76473081297118850762317849),(399,1135011022027194523),(417,80273342496835),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,14647138180724012105732),(427,144296506903556983148246651605430898327556),(430,1459208065542299652),(431,1459221259950268420),(438,1026932878649892996),(441,508963389319012425),(443,51682885427225),(446,9445872499604948959422),(448,12027664488512367419398),(449,12027736546106405347334),(450,12027736550504854511622),(458,963883583378350214),(459,1035941177416278150),(460,1035945575865442438),(473,9445872508951468974280),(479,15053020595190753755202),(481,923326993851793540),(483,1182079702824601934320332160512943456423944196),(484,932334193106534532),(486,1012666085185398941849200246788),(487,986377388634980484),(488,6308945975),(489,119860593524899),(497,4169419074803425943564),(500,140754468610253),(512,56631426162767),(514,508966136890122311),(524,140754468593854),(543,2271892346101135253292025345753104),(553,72845344589573134576918664),(558,144296838723706290810587421937615168020501),(562,262470492332655769768214151186),(566,563017029805056045),(582,32989308690452),(583,122608969900183),(593,10773353456489376153604),(600,103366375415977),(601,125906363785385),(612,262472305979671133941301526556),(648,77380587593318886549151906),(653,122602056810576),(657,6510272567),(666,1153045214430683344),(672,68725651431484),(674,37782953708079925550268453),(681,16980304077),(722,720660063086321799),(727,508967237274173517),(728,68727664844845),(729,68725986926609),(730,68726724984891),(736,309519165997544756919495245870),(739,13429734148748914294828),(740,4161183773),(741,13429788191944442740780),(742,544754371785455185217406615639),(744,12819284141),(748,8449626711987856973988),(749,1080994217999302828),(750,1135039063399170220),(751,1135037413527748780),(755,1648379043718479918),(756,1648378493358686254),(760,42540427911500931567403969048862859426),(764,1080995317645164718),(769,1819516378978680887),(777,42540427911503047814836145998513012888),(778,385041),(779,455615133428830154069354389554),(801,37481238784526679382802476),(803,15101214877),(807,563009333827764284),(808,68727664902197),(815,138004615635100),(819,508950742586228783),(822,140754468774113),(842,1751936540138848260),(843,391858252256043033),(844,1769950938648330244),(845,1787965337157812228),(846,103912238432348),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,945855437886111891),(853,3252489),(854,139104396026076),(855,3350793),(856,3186959),(857,5839020054),(858,3318031),(859,3350799),(860,1033125766064871882756),(861,1076486768202145926),(863,3350805),(864,3318043),(866,3219749),(867,3252517),(869,12818817077),(871,3252519),(873,3350823),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(882,2271773491464582780496249394085892),(883,131405062922374),(884,65894242622850078675615876),(885,119989097627488584571437060),(887,3219781),(888,3252549),(889,3285317),(890,3318085),(893,3252551),(894,3318087),(896,307041169708493860410606764060),(897,14942340130748496445506),(898,14610298737421724516418),(899,3219805),(900,3318109),(901,15053034108739421585474),(902,127008492937417),(903,80273342496875),(905,92368775725188),(908,1026900988382969956),(909,900800198816596040),(911,3285357),(916,1134987379439861884),(919,1080944183911415920),(920,963850593599782998),(921,819735405523927094),(922,1035908187637710950),(924,1013398437112283152),(925,657604719426961424),(929,2292174755704676234238832587186220),(930,54429382639636),(937,56630687752199),(942,9445872508950931800237),(947,554652452191804378616576221280),(948,684627416702812184),(955,56631426015279),(959,1720413),(965,100067639189659),(972,6789194545579405934629),(976,828755250437603461),(978,2072795),(980,138001058799772),(982,2150098843603384418180325745795078),(983,1008886589873487968),(985,810728206269186100),(986,1035946125218201747),(988,139104932700348),(990,139104395993250),(992,119859250946199),(994,2515298598550835422096582739853378),(996,120953057730596),(998,14429200478),(999,68726255132717),(1002,15302459539),(1007,14942159953224739758086),(1014,508950742452011053),(1020,1139532215585505332),(1027,1080924390957080656),(1031,77380587593317786634698909),(1032,1031434826593312828),(1039,62129655382033),(1044,5838921781),(1046,138548934582325),(1048,17614238560735380151456110419145769004),(1050,1117012568181407864),(1052,7268841412844082880644),(1054,563017031214809165),(1055,9150409303414520447096),(1056,5838921778),(1058,1013432525396541492),(1060,1116972980930379896),(1062,140754468700333),(1068,262473816140686350512724017158),(1076,824258248752439446),(1083,8389492795),(1089,9297992278594801811480),(1094,3763527634444456501268),(1099,13429788191944442880044),(1101,77380587633869427754893516),(1103,68723436593188),(1107,491575),(1108,463922444504809545),(1109,463924093772251215),(1110,9150616485492067344504),(1111,53332152991766),(1112,118211594543302),(1113,463918595274473480),(1114,463909248217432086),(1115,463922444504735766),(1116,72544293883936524698296489),(1117,140753462083795),(1118,16980386011),(1119,9445746397715132317841),(1120,8117549265122436989068),(1121,40133852315665),(1122,67624126308374),(1123,217710416355372),(1124,2056412),(1125,140754468831452),(1126,34088551882774),(1127,47832917008437),(1128,5839020087),(1129,14094508165),(1130,30240126771225),(1131,45633289560089),(1132,53332152991769),(1133,139104932954332),(1134,8707854093673298853940),(1135,60480052568134),(1136,277332120402534598015944507438),(1137,1139534412461129885),(1138,101715094208564),(1139,139102315454665),(1140,140754468831420),(1141,828762948696744071),(1142,139103322210492),(1143,833251703239147548),(1144,75867068878839691840135330),(1145,14765629641),(1146,30240126828564),(1147,262470492037476332793191841836),(1148,1153031468118638664),(1149,103366442524819),(1150,7933005284632488460420),(1151,1802455),(1152,855784545856987271),(1153,454903698095841285),(1154,140754468380829),(1155,1564720),(1156,16980263069),(1157,8523395679379461947524),(1158,101715093667892),(1159,833251703238606876),(1160,101715094102070),(1161,127007083364404),(1162,13758963869),(1163,105015642783906),(1164,990899682778980516),(1165,1013396238090027144),(1166,950360688727212182),(1167,16980385980),(1168,101166009729078),(1169,29140413816852),(1170,1365185175439622160390),(1171,32989040254996),(1172,1802387),(1173,1017935026519163058),(1174,1450044),(1175,115457110523964),(1176,17614360195764021198591594200123359236),(1177,14899929238),(1178,4026982448),(1179,7583793169),(1180,4612100382582011830297),(1181,52232104517700),(1182,62128917299273),(1183,14094467165),(1184,8389001245),(1185,34088551882790),(1186,140754468847838),(1187,1459226207484157956),(1188,1139514621721690274),(1189,508960089106333764),(1190,32989040255012),(1191,563012082606768164),(1192,101167352160420),(1193,101167217918013),(1194,1139514621251829917),(1195,2292174750264251746512823583318020),(1196,8855464076159572877366),(1197,8855400994427634491478),(1198,62128917282889),(1199,138000387637410),(1200,8389042224),(1201,68727664943149),(1202,5838675976),(1203,10133643272),(1204,14026547292),(1205,8855464086055177527368),(1206,824256599484973104),(1207,846777897297813668),(1208,53332488560657),(1209,56628540219439),(1210,4612194984565687418948),(1211,851279847053607069),(1212,563012082607030332),(1213,141303955292272),(1214,101167217918125),(1215,1153060608935534749),(1216,8117414157133615865989),(1217,756683907134595081),(1218,83019436843078),(1219,14966071388),(1220,30238247550983),(1221,140754468847806),(1222,29138735923205),(1223,40133852299269),(1224,62128917159965),(1225,391851654179504150),(1226,391851654179504153),(1227,47833453846550),(1228,1139547607204798626),(1229,563000534983155732),(1230,6752255957654843891732),(1231,4612122900580148682777),(1232,1153052361591742654),(1233,29138736037907),(1234,15369732229),(1235,1564732),(1236,137454927200316),(1237,137454121574547),(1238,8855247856646000025652),(1239,7674552683927042113669),(1240,4868332964281059952614886513688712),(1241,136904298651829),(1242,450608),(1243,7583752209),(1244,3691421734),(1245,563017031214735452),(1246,124258908332187),(1247,905324691513933977),(1248,10847149439983603335174),(1249,62126568210449),(1250,136901614051380),(1251,1802309),(1252,1761476),(1253,59380406312996),(1254,117658684162199),(1255,60480052420678),(1256,495452589698629654),(1257,508946894765039624),(1258,117657945956485),(1259,8117414164280642871441),(1260,1076487317018214562),(1261,1013428127752904902),(1262,118210789040275),(1263,14430027926),(1264,60480052568102),(1265,896317493198864519),(1266,56630419439654),(1267,569516195697485668369336287366),(1268,67627347927110),(1269,968375087236669593),(1270,9445818456958974943392),(1271,563017031214735420),(1272,1071983720075149383),(1273,1040455769877504071),(1274,3984951628018747736073),(1275,14093983877),(1276,1605725),(1277,14765072517),(1278,508946894630821896),(1279,8523251547150365376687),(1280,77380587539283939437707318),(1281,9445858970105576833046),(1282,9445872513900143747260),(1283,8855401035659521876039),(1284,123709488152726),(1285,8449626707038779580580),(1286,463918595878494230),(1287,495452589698654246),(1288,1135011021691650204),(1289,1031425481885761669),(1290,140754267127919),(1291,1076461478293684399),(1292,76473450110372898914623561),(1293,123709488251030),(1294,9482639885311252045960),(1295,508966136420106257),(1296,56631627399206),(1297,463926292795432998),(1298,16980386002),(1299,140753461821619),(1300,62871559093858647918919702),(1301,1135007172124975158),(1302,9445818455308029493410),(1303,140754267390015),(1304,125355601207437),(1305,68725987065885),(1306,1153060608935755996),(1307,1153060608935756001),(1308,262470492037476336092465086468),(1309,900821092691943571),(1310,6789226075725002719382),(1311,3557163037),(1312,4612194980715517313041),(1313,563012082606874641),(1314,2854839791214780897175291912343272134411526169),(1315,8486403092793753395252),(1316,1153060607727452342),(1317,626473226597592412882631598225),(1318,14942340133497879494722),(1319,1080963973643952181),(1320,139104328884425),(1321,7583809553),(1322,828761849185247365),(1323,9224443998025533767702),(1324,98966516506685),(1325,522466313918402277334697787524),(1326,454892702778163205),(1327,950367834143244420),(1328,120957151789188),(1329,109963377180735),(1330,633901773896658357116427010258),(1331,824251101054427268),(1332,8389058589),(1333,6752319063033396625460),(1334,3691421725),(1335,14765670469),(1336,1548336),(1337,563009333827960868),(1338,508960089106317320),(1339,62128917282893),(1340,140754468716734),(1341,101167216959539),(1342,123314603042287727034376258),(1343,508967237811044429),(1344,6510313563),(1345,140754266480735),(1346,6510313559),(1347,139104194666718),(1348,47832917008403),(1349,34088551653395),(1350,9150589481488167305336),(1351,391851654649405465),(1352,77380587498728999716487330),(1353,3691192328),(1354,1153060609606656188),(1355,118211594543305),(1356,47833453633555),(1357,463918595274121235),(1358,508966137896763471),(1359,391843405828792327),(1360,563012082607079492),(1361,138553766846531),(1362,16912310332),(1363,68916889231292180689322141),(1364,8389484636),(1365,68725651243067),(1366,9150431836806961201304),(1367,112163609419941),(1368,37480832969660160073408558),(1369,2804229396311583113222),(1370,139104396099806),(1371,7181475876),(1372,139104395968702),(1373,56629546868774),(1374,30239858483222),(1375,8389361709),(1376,1765472634030112814),(1377,8389361723),(1378,828762948696924329),(1379,56631425687559),(1380,56631627227183),(1381,59380540940324),(1382,463924644064911433),(1383,56631426293839),(1384,1459210814321369092),(1385,59380540940356),(1386,168797668150216573936684183442075429158916),(1387,51680335224854),(1388,18610672720312785016853349397329739785),(1389,56631627014151),(1390,14765711556),(1391,423372453927411726),(1392,1548350),(1393,633901773564526860456596086871),(1394,495452590436966473),(1395,14765711429),(1396,1035913684591624247),(1397,436892599463755784),(1398,19949194611138482535448580),(1399,108312969494662),(1400,1024059),(1401,436889300592959505),(1402,76171551124778208997392574),(1403,515044718053547161499015979150),(1404,130856783429755),(1405,34088551833622),(1406,7181475908),(1407,68723033915428),(1408,136901480063140),(1409,1153060609002537133),(1410,508963389520404559),(1411,995374690807808016),(1412,139104395952316),(1413,65894390187793823386845316),(1414,2271899778577775274351287710793772),(1415,139104932864184),(1416,981902380337037398),(1417,515045322516465967765447049350),(1418,47833654960135),(1419,53332622827593),(1420,463914747386470468),(1421,13422428227),(1422,8389091383),(1423,115453620437000),(1424,1648379043718479911),(1425,454903699236519941),(1426,56631627382820),(1427,1139547059999326328),(1428,16712081592),(1429,125358420066436),(1430,495452590638293065),(1431,56628540227631),(1432,1139533865859792992),(1433,77380587516761542248317110),(1434,115461875048542),(1435,8412697195593711812805),(1436,1026940575902449864),(1437,139104932954300),(1438,14966071376),(1439,1126021966526472382),(1440,8855446076609772716231),(1441,141304223629408),(1442,53332622778385),(1443,8302034753246343725201),(1444,9334881263145949929634),(1445,138001058799780),(1446,999917328869679127),(1447,140753461821563),(1448,8855450587906115731568),(1449,8389115933),(1450,14430052485),(1451,68726725247067),(1452,391858252256043027),(1453,15436906723),(1454,62129655521297),(1455,9445858997602965242062),(1456,8116990778631300653126),(1457,981897982155882520),(1458,8117490733720645378193),(1459,140754468872397),(1460,140754199961781),(1461,6789217068525882196125),(1462,53331616145476),(1463,3691372566),(1464,1761373),(1465,4026900497),(1466,1026906485336866871),(1467,6510215247),(1468,55617340012340872215863458),(1469,99517749035069),(1470,8264965603270832889952),(1471,3691397142),(1472,56631627333679),(1473,463901001544548359),(1474,563005485335814217),(1475,3691397145),(1476,1067478469435760772),(1477,144296838723706290810476723457673614475268),(1478,16711950520),(1479,76167972019532010070442038),(1480,122601385640006),(1481,16980385988),(1482,9445872513900143747292),(1483,633901773896658357115890008261),(1484,563012082606833717),(1485,9445858987705347137670),(1486,16980582584),(1487,563012082607030325),(1488,130298906689604),(1489,999917328870596761),(1490,828750302635237509),(1491,7932991765588678590614),(1492,7932991765588678590617),(1493,63778253305456582278062212),(1494,62128917282833),(1495,1035950523265114246),(1496,3557138452),(1497,62569327548887949571621000),(1498,108313439436965),(1499,101165808427143),(1500,9335178527112722612397),(1501,20605184100367327539455159656522154009),(1502,53332488675408),(1503,463922444504735782),(1504,6510272592),(1505,1080995317645303982),(1506,97314363261036),(1507,17614177713508382658974751463701684228),(1508,563012082741321796),(1509,77379443638467942919012514),(1510,125908847050953),(1511,508946894630887441),(1512,508946894765105169),(1513,118210789040263),(1514,68725987041367),(1515,563012082338472009),(1516,1139548152262303761),(1517,99516138307731),(1518,1126026915805282482),(1519,1121528814407049350),(1520,887312493034512518),(1521,29139004497942),(1522,15369691337),(1523,123709488029849),(1524,139103322169540),(1525,1013429776953188487),(1526,9445818456959444811977),(1527,14765596805),(1528,62128917127235),(1529,138003609215111),(1530,9445872507299181199522),(1531,423386197889835030),(1532,16980476129),(1533,118211594543254),(1534,1031427680908943513),(1535,9445858998152788189403),(1536,8389115957),(1537,77380144857966262831538351),(1538,75321446023236),(1539,999917328669024391),(1540,1153054010859184318),(1541,139103389237426),(1542,139103321235523),(1543,15369576595),(1544,905324691513876630),(1545,127008023134415),(1546,15369650377),(1547,6789226070776596316262),(1548,1139548160517439645),(1549,3911160138226731360260),(1550,139104328909025),(1551,3691421721),(1552,9261337508720391168169),(1553,139104932839614),(1554,131398552535110),(1555,77380587633858430155210914),(1556,15101173956),(1557,122060220809351),(1558,1080994217999245484),(1559,563000534513369133),(1560,131957436235919),(1561,1035949974515990728),(1562,1139548157295960173),(1563,62128917241929),(1564,1324087980348203017),(1565,6308945987),(1566,1153060608197533916),(1567,77379554481049320330674244),(1568,1157564205609975989),(1569,68010194866584508416868499),(1570,139102650998985),(1571,16980304029),(1572,108308271325257),(1573,139103724904655),(1574,103366241173673),(1575,33551602663459632861003820),(1576,1135039063399170237),(1577,122060489285767),(1578,16980386007),(1579,140754199945369),(1580,900776556631875651),(1581,14831853648),(1582,968342646945521717),(1583,83017289097266),(1584,116010826244260),(1585,423386199231766547),(1586,77378262682007271071334422),(1587,68725986951197),(1588,76171551124783157739258046),(1589,131399223705680),(1590,855786745887121574),(1591,131957302001805),(1592,508962288800735305),(1593,1153045214430617760),(1594,47832447107091),(1595,463918595744276548),(1596,463924093772177430),(1597,563009333559263261),(1598,4612194980717128024093),(1599,563012082741321764),(1600,67706598095883976588689504),(1601,563012082606833700),(1602,69823804902881143901438114),(1603,1080973868241920017),(1604,139104932970718),(1605,279805279438672425981776543748),(1606,6107619353),(1607,30830486416546749686530052),(1608,6510329933),(1609,30830043577577798159613956),(1610,2515281262251981717995589676318748),(1611,262463237744553761983627837444),(1612,19949268479188366558019588),(1613,2089330845373090467388814004494340),(1614,51681207427091),(1615,152464114477142015958780081212700852887598),(1616,55617081717386495296479377),(1617,21763099804354644795244548),(1618,247607957346947703477347958790),(1619,32038674285319895036256262),(1620,508967237542551600),(1621,1008926177124515936),(1622,262470492037476332790507159556),(1623,277331515939669825596911108140),(1624,1062975420302393508),(1625,103915929854108),(1626,55528894382125),(1627,846777347407683748),(1628,119687567288493311217205314),(1629,75262642858011976906588310),(1630,1031424932129742981),(1631,9224444015624163000482),(1632,391847256133115929),(1633,51682885648409),(1634,17614238568165740544017971682778382365),(1635,1153060609002840232),(1636,123314603042287727302688797),(1637,16912310364),(1638,680100174420918345),(1639,269899643983874462136911577092),(1640,4827785482278566801817606686490711),(1641,1842034377115516977),(1642,32040297616812779986280454),(1643,1819512527802261548),(1644,1062975421308764293),(1645,968375085223272584),(1646,100617461989529),(1647,10847149437785721086006),(1648,33854018603818425759678508),(1649,32038674276312695781498884),(1650,1135026966690889852),(1651,981897982156111924),(1652,12013199415),(1653,55531914371117),(1654,68723637919792),(1655,1842030525804879918),(1656,2535563670948496279326199804018734),(1657,824256599484260375),(1658,626472924366137510876149022876),(1659,119860593524904),(1660,279808000370424893023302664236),(1661,140754199961753),(1662,2292174755704676234238832587186222),(1663,255045269358210332626765529092),(1664,563017031214735413),(1665,1035941177416278159),(1666,463922444504735795),(1667,9482765965759652192420),(1668,761925),(1669,30238247649299),(1670,9445872477062477193378),(1671,83019436843090),(1672,123315045795675641727402050),(1673,15089828501747556081668),(1674,68726724976693),(1675,1153060607727411379),(1676,2854839781410852190559394354221579645013737527),(1677,19949194611137382822518790),(1678,62129789599789),(1679,10847149439983603335191),(1680,67623992074276),(1681,247607957420766206619247853574),(1682,68727060545581),(1683,1819512527668027438),(1684,92369446740029),(1685,563000534983155748),(1686,125905424113776),(1687,76473708761119342641995828),(1688,1076487319904272581),(1689,12349513891),(1690,9445196884334363467801),(1691,139104395952190),(1692,262470492037476332793527386156),(1693,1085469776657326242),(1694,47832312815641),(1695,1031427681043259561),(1696,116008610938967),(1697,8264902508340929019956),(1698,141302344679536),(1699,9335178527112722489501),(1700,9335083948771768139872),(1701,1040432130579177619),(1702,1040432131384615062),(1703,7583752239),(1704,62125963976721),(1705,1324114369768120326),(1706,8523251547150365376681),(1707,77380587548292235720917020),(1708,55314591999050906608640024),(1709,10884056434532395089986),(1710,418877101442646084),(1711,100616656707691),(1712,3833831032339546779526326211854472),(1713,1002761960408134027596234170388),(1714,7047480494406002581666),(1715,47832447000596),(1716,9297920205609078169724),(1717,5192923329040899386927850149642327),(1718,9335174029560946065580),(1719,9335137972723360481437),(1720,463924093772226582),(1721,508963389318815791),(1722,7674678793513708167310),(1723,463918595274366998),(1724,1117016417612955768),(1725,1121528260959535200),(1726,6641476425017444212758),(1727,9335065932723052249140),(1728,391853301433532423),(1729,53332421566493),(1730,60150848751903525773131908),(1731,32038969473756369778688004),(1732,9445818456959310471328),(1733,6789226075724599992467),(1734,7379521872338403491912),(1735,147019596870127848735323388234053750005806),(1736,262474421489161483201370275844),(1737,2400521),(1738,270245116042616837),(1739,436889300727111688),(1740,140754199961769),(1741,495452589698260999),(1742,9445872513895646904477),(1743,51683154124822),(1744,77380587624862775772635256),(1745,981897982156275784),(1746,139100570427549),(1747,140754199847065),(1748,9335137995806661337141),(1749,9445872508401847091374),(1750,9445872513899338244253),(1751,5192923329040751767945312788201524),(1752,860291444757594268),(1753,6789108968389319205000),(1754,1819516378978697269),(1755,1153048513099751631),(1756,8302034753246343667857),(1757,9335173997121325768791),(1758,1130507972356915350),(1759,2150175606163202355626892318523396),(1760,5192923329040899386939396833706071),(1761,6752283043033209053334),(1762,626470506145387755358886084636),(1763,8855198339041673674776),(1764,47830433693715),(1765,141304224088184),(1766,139103053660328),(1767,101167352012950),(1768,8523233532201361793186),(1769,47832447229977),(1770,30831113605845255811284996),(1771,139103322210365),(1772,56630687899703),(1773,9335092956518296076445),(1774,1819512527667970077),(1775,18777495625972224684323762183325532164),(1776,1026935627428962436),(1777,454917440850173957),(1778,92368641335345),(1779,125908712800453),(1780,122406174444905658178387972),(1781,32040260853940017615511577),(1782,123160269340877),(1783,14831853655),(1784,1747451636101980164),(1785,364833905914200072),(1786,139104932913377),(1787,9334867748498441519257),(1788,1783487581959716913),(1789,217710886469692),(1790,2292174750264067220506049274494980),(1791,75566055071188231870718099),(1792,16979828819),(1793,60453005987427042703351833),(1794,3691421718),(1795,454892702778236933),(1796,144296506984694051318709243423120748355613),(1797,463924093772177433),(1798,74961886858866202663002137),(1799,626472923775810123087007375385),(1801,54432134520902),(1802,2515273834914088168105286662799388),(1803,5192923331761425220963174599852246),(1804,90716957892709),(1805,1116992771199869015),(1806,9150485859658302169097),(1807,137454121869490),(1808,137452779569315),(1810,633901773564544896844667027543),(1811,1008889885857603637),(1812,140754468872417),(1813,8264843959346145959961),(1814,42540427911501838224753543549785710617),(1815,47833654960145),(1816,3800421132488084480025),(1817,140752589652175),(1818,1076416941629423638),(1819,633901772789655471835266326553),(1820,77380587359118511249367202),(1821,9445746397716005118153),(1822,1008905279020654647),(1823,626472924366137510876283306140),(1824,633901773859764864019795771545),(1825,9445872477061873156207),(1826,53331683287069),(1827,53331481927709),(1829,1548343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715289,get4 s2715289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c7859710ad 0x1a046e04e11824a 0x6144454dc18a26 0x2164559854a9c47) (w 0x1214082810b0c42 0x388c64f83fd0916 0xc9c5588dc11c22 0x494002808d0c9a)) (q (w 0x324428e82810bf6 0xc8c51f82291b06 0x41650c82ff0676 0x2adc57e819915a1) (w 0x2b4629e8acf0dae 0x3704340884d122d 0x2b426e0c7c31032 0x61c38887170de6))) (q (q (w 0x2b462cb88128de7 0xa0c5648ab11595 0xacc191833b067e 0x9a41368ad10582) (w 0x127c243862701de 0x193429e86f308c2 0x17ec0928005011a 0x1bce28e8c910a32)) (q (w 0x2b8e3d5868115c5 0x32d40cb820b1395 0x388c693869f0682 0x1c44191832d064e) (w 0x19340c38d370e12 0x12e46e086f30a3a 0x286408282810a32 0x371458441878a46)))) (q (q (q (w 0x121c0778c170afe 0x2b8c160818708c2 0x28640468dc10de6 0x146425c82810a46) (w 0x21346d74105820a 0x343456841878d02 0x12e40c38d330d02 0x2434289847f0a32)) (q (w 0x2864291808d020a 0x1f446fb8808820b 0x180c6a78ddc830f 0x360c70446f38e06) (w 0x118468781368e13 0x143cd870102ea 0x2b12388c895024a 0x1c24404818704ea))) (q (q (w 0x4940028c910582 0x1474211893d112a 0x1d54160808b0e22 0x108c21c88851042) (w 0x414046864d127a 0x148c28c851d1922 0x1cbc6a5888e830f 0x2ac44808bef1b1e)) (q (w 0x221444a882110b6 0x1e62384c125000a 0x2adc40e8d5f011e 0x23dc48888571102) (w 0xc9c384842904a2 0xcec12382290646 0x49400282ff147e 0x298408a813c8e13))))) (q (q (q (q (w 0x28f250ccbef0f33 0x74c13a81f11b1a 0x204c3db87fb1692 0x350409e4ab1921a) (w 0x2434558808f08ee 0x19346488d830e12 0x146425c8523030e 0x1c2628e808d020a)) (q (w 0x371c42d82c11431 0x286609287d11042 0x1e5c42b85cd0ea1 0x22c6d945cd8f96) (w 0x204c3a3878d0582 0x243c0ba87408ea3 0x23c09c813d0582 0x118424380ef0ea2))) (q (q (w 0x49400285cd0e02 0x10a421e85cd8972 0x12e4648851d1432 0x148c0c387090a32) (w 0x416082808d0c9a 0x1ab20c3c3711bbd 0x414384c5190972 0x337c2bc888e8ea3)) (q (w 0x12f444a83bf0da6 0x1464648893d0846 0x1d4409280050a3a 0x243e2918105011a) (w 0x1d54160808b0e21 0x24f421184391042 0x1d4428e85191922 0x2343268523121e)))) (q (q (q (w 0x1d462c8885a8e23 0x1d4466482510dbd 0x1419683270d5a 0x215c28c84b9024a) (w 0x28fc17f833b0b22 0x164440984b30ff6 0x23408287110a46 0x321c21485cc921f)) (q (w 0x243c38485910ea2 0x193428e85191922 0x148c3888105011a 0x63c650873a820b) (w 0x6c0088017031a 0x1c2625988128b9b 0x222a083c1070dd5 0x201a375c5a9165a))) (q (q (w 0x2b02388c5a70b52 0x2cb451186db0466 0x377430146eb8dd6 0xe94013835e8e77) (w 0xc9436a47518752 0x41627d8104900f 0x1bc63a886f11971 0x1d4c35c846316b1)) (q (w 0x2644379490f86ea 0x2ac61ba8d349433 0x2ade07380df0d45 0x32e428e83a10915) (w 0x12f456a4ac59c8e 0x1464648848b07fa 0x10d47224ad18a3a 0x2b140388ad11972)))))) (q (q (q (q (q (w 0x37434d86990d52 0x22e423e44358046 0x1b4245cc4ed1212 0x36c41734ac58dfa) (w 0x1a04584884d1ade 0xc9c36e4ad18ebe 0x1c0c128824b0676 0x360c571ca3f05fe)) (q (w 0x2b2a5a4c429000a 0x18042fe83410506 0x5c41018ca68507 0x35642b182b9122e) (w 0x189c134826d0506 0x12c2c887710a7a 0x127c243848501de 0x2d2464a84610942))) (q (q (w 0x1de449e84290ed6 0x144c23f864d15a2 0x1dd43af8005011a 0x11c3b985230eca) (w 0x147464881050502 0x296a025c5190972 0x26ac605845f1a1e 0x19143af808d16b6)) (q (w 0x5c629181050eca 0xaec18b8b791291 0x245c158428384ea 0x32dc0b8819f038e) (w 0xaec3af82831a7e 0x1d9413a808d03a6 0x12c3b18523020a 0x12042b0404b820a)))) (q (q (q (w 0x13ec02541718c42 0x118c0738ca28097 0x30ec243812b025e 0x3252240c48b06fe) (w 0x34f464688d906f6 0x128669e8bba893f 0xc8c20c8e2105cd 0x2d9c58482f10676)) (q (w 0x1914289847f0d02 0x22a446b8e1485cf 0xb9c44a849e91af 0x146425c8c911876) (w 0x127e326804b0a3a 0x127c5ec80fb0901 0x1474291864d11ae 0x1206322804b0a32))) (q (q (w 0x11421a84630015 0x4ac243848b0046 0x10d607d8c3b025e 0x12c240864d100a) (w 0x26340cc8de28903 0x223c21484a0893f 0x324461d864d05ce 0x12c28c84b90a3a)) (q (w 0x11c24088031116 0x10d2082c4fb020a 0x12c32681050502 0xac46b2896e8097) (w 0xa0c15d827505cf 0x12c3e5881d1abe 0x12e0828523011a 0x152c0ca83551231))))) (q (q (q (q (w 0x14f433585b71596 0x12e27d804a811b 0x41601280270aa1 0x251221ac0470ee5) (w 0x8c42f885ed081a 0x69c69686ad140a 0x8c634086450bf6 0x2672240c01306a1)) (q (w 0x20ec34f44a181ca 0x3fc0ce86c30d2a 0xa34114826d04de 0xcec144812b1762) (w 0x152e17f80e50682 0x152c2f8cd950261 0x331a2a5c2ff01ca 0x20ee02587e50d1e))) (q (q (w 0x38a246bca6d0f05 0x12c3f249198d1e 0x267441d8a36933b 0x38cc45e8cf69077) (w 0x20ec26f8bf90baa 0x20ee4ce8683133a 0x2b46340804b1ad5 0x2b445a4c6370b35)) (q (w 0x2d66025883b0ede 0x249c07086a10c05 0x25fc3c882ff01d2 0x1ffa074c87910ea) (w 0x1efc5ac80e91a32 0x1dbc5688879160a 0x1d4c14d883b000a 0x1e42074c04b10e2)))) (q (q (q (w 0xcc46ce8b598b92 0x1ffc3d2837d0646 0x1efc23f864516fa 0x1dbc074804b102e) (w 0xa52074c04b1076 0xd542a781951a0e 0x20a43ff82c71882 0x12c3b788710a7a)) (q (w 0x1e9627988b686fb 0x60422f84451451 0x3bc2768b3108f2 0x26fc09e8bef06ca) (w 0x23c160804b0f5e 0xc8c4848b58937f 0x34480811514b6 0x1ffc4d58b49137e))) (q (q (w 0xdf440b82c116fa 0x1efc5ad80e90c8a 0x20ec025876f15a2 0x1a840838b8281d3) (w 0x41e1928cd70db2 0x38821bec68f0765 0xece3de864516ce 0x3a24dfc91901d1)) (q (w 0x38b2074c9bf183a 0x13b45988791148a 0x21c409286811c4a 0x37c6e449bf8096) (w 0x27364e682b89453 0x29160c8818f0f56 0x20ec0748919137d 0x2b460358b229233))))))) (q (q (q (q (q (q (w 0x127c24580df12ad 0x255e07d81d512ca 0x278446f837f1931 0x3fc1bf848a9647) (w 0x2d262318c629663 0x20bc43a853d12ad 0x9bc06f8d6296b3 0x2de424f8b2296f3)) (q (w 0x237c1bf81bf0da2 0x1b4629e877713c2 0x337c2308c711ab5 0x19f42798b591152) (w 0x20bc6f586d10bc2 0xc8c3228b0510ea 0x4ac3ef873a96b3 0x13b418c808c96f3))) (q (q (w 0x4043a98b78811b 0xac40e287ae96fb 0xaec13a81d31356 0x2343c88b7d102e) (w 0xc8c3bb8b590ffe 0x191443a882f0a7a 0x2343c84b598096 0x35cc6608b7d0ffe)) (q (w 0x12c43a882f0a7a 0x1b3466f8956811b 0x20bc29e8b490d32 0x33fa5ddc87910ea) (w 0x2592605c3751536 0x190a60bc82f1946 0x189c14482dd094a 0x9bc06f80d1196a)))) (q (q (q (w 0x302c60b846301ea 0x20bc29e864d1776 0x127c43c8a5310ea 0x10c4b240d18a7a) (w 0x346068837f1442 0x17944aa8c350c0d 0x1e4406882250496 0x191404687bf0b92)) (q (w 0xa4a068c04b10f2 0x1ffc15d82750506 0x2d64046881701a2 0x12c3df88790c8a) (w 0x1b445a18a14811b 0x377c4ab40d18646 0x178433d84f301f6 0x2c14191853d0da2))) (q (q (w 0x16a45148b2284df 0x16dc565819904de 0x14f43bb8bf90d06 0x2464046832b01d2) (w 0x9be074883b16b6 0x12c137864501a1 0x2022068c32b01d2 0xd02137c8210506)) (q (w 0xb76646832719fa 0xb744028d0d1039 0xbc41ea826f160a 0x191434188ed1136) (w 0x14f43bb8c0d09be 0x11fc0928323148a 0x234606832b01a2 0x3a448c883b16b6))))) (q (q (q (q (w 0x137c57088ec81a3 0x246441d8b5b011a 0x2d1a046c0d101d2 0x36444e840d182f2) (w 0x2fd406f80e70bc2 0x206407d81d5191a 0x1a0c44087c31c6e 0x137c4768bf90442)) (q (w 0x2062137c04b10e2 0x38e43c9822516fa 0x9bc40089051522 0x8842ed83d507de) (w 0x137c5fc868311da 0x20cc3e18881110a 0x20ec025808d10e2 0x19f2046c0e91232))) (q (q (w 0x337c27981691c6a 0xd0412888c70d9e 0x2932074c32306ea 0x16dc66f860b085e) (w 0x1e444638c190d9e 0xcd417f82fd1a4e 0xcac19680e905e2 0x19140258875000a)) (q (w 0x4dc4c08c8081d3 0xbc43a5808b02ea 0x1e44276833b14a6 0x9be16089010b92) (w 0x17243c8831b1831 0x205c13789170bae 0x164442880e9119e 0x1efc3b788790c8a)))) (q (q (q (w 0x20ec046804b0b16 0x22f46f38b9281d3 0x137c3418c3c84df 0x3a6074808d05bb) (w 0xb1c14c8e4b1a85 0x150c3b787ff034e 0x12c41d808d01d2 0x34fa074c08d05ba)) (q (w 0x380450646438506 0x150c2a5879101f6 0x117c0ff46d18096 0x37c073847b1bfa) (w 0xd8c07d81d512ca 0x20bc6a486d110a2 0x152c3c884ed10ea 0x1e420ffc04b0a86))) (q (q (w 0x6ec22f8b791212 0x4043a989950d2e 0xdd40258875105e 0x152c2c888508a97) (w 0x8c443c8643102e 0x12c0ff87ff0f7e 0x17542858b5083ff 0x137c5fc86831402)) (q (w 0x152e3108c0a8463 0x259450680e700ce 0x3ec35980fb03aa 0x53453145d5983e) (w 0x190e26f829b1982 0x29145318e431b35 0x954191814d1946 0xcec35980df01ce)))))) (q (q (q (q (q (w 0x3ec0ea89650682 0x1a0c426812508fe 0x8c426f88ed05e2 0x7fc2c585d50c86) (w 0x8c6046883b01d2 0x152a2eac1011aed 0x2834033806b0692 0x17541a4c0fb12ca)) (q (w 0x137c6eb88a68a97 0x1fea368c1ff0c87 0x152c368814d0e12 0x23411881ff09be) (w 0x3072046c0e91076 0x1f1c02588730f7a 0xb7443940e9811a 0x23604680e90096))) (q (q (w 0x1ffa074c8a71035 0x185a0ffc04b14da 0x91c3d78269010a 0xc8c51f89010562) (w 0xb040e38d4b0b92 0x267417f81ff102e 0x12c3ff808d008e 0x8c60258e3c83ff)) (q (w 0x292c2db8a1f0e95 0x61c245454b9832 0x12c538854a830f 0x11ec23488c08a97) (w 0xbc3a58aef02ea 0x152c123825503c6 0x1ebc0428bef10a2 0x352c2bf8b430ece)))) (q (q (q (w 0x205c6ab82c1038e 0x7fc3c884ed0462 0x11c025899d0c8a 0x29ec453402f811a) (w 0x2de20ffc2c71082 0x21e40978d4f153e 0x7fc3b789bf0202 0xbc4ce8875105e)) (q (w 0xa0c17342318096 0x205c15d81c704ea 0x12c3df808d0462 0x19aa118c02f133a) (w 0x13b434086451172 0x8c43c889050632 0xbe025899d005e 0x30743418c4b0765))) (q (q (w 0x912017c02f011a 0x263c350404b848e 0x2f443a042318fbe 0xb9e1638d328507) (w 0x26721d9c0cd0d71 0x236046802f0af2 0xbe04682dd005d 0x1fc2046c1b119b1)) (q (w 0x37bc58442dd805e 0xb742cf87e504fe 0x9fe3ec802f1b96 0x152e12b869f0dc1) (w 0x9fe13f837d1839 0xdf6140802f1a5d 0x9fc16e8dbb0fc9 0x1b4661b88a08c2f))))) (q (q (q (q (w 0xb7462b8613146d 0x185c26f827f120a 0x208a13fc6170d06 0xbc0c28da11b52) (w 0xdf4017880b04fe 0x61401786d0830b 0x616017885d10f6 0x22840178c3710f5)) (q (w 0x614340802f10ba 0x6142bd827e830b 0xdf661b877885bb 0x2cca309c4b912b9) (w 0x185e44d86690622 0x1fbc4cc86450c26 0x184e023847f0f46 0x1f8230bc6450c2d))) (q (q (w 0x9fc16e81850c26 0x185c70788168c27 0x184c3df876f1332 0x9fc0c2847f008e) (w 0xb7451a461385ba 0x13b47208dcc8c2f 0x184c0c282dd0c2e 0x9fa0c2c1850cfe)) (q (w 0xbc3f881851bea 0x1b541798286830b 0x70464986cd0332 0x2a24151810f196a) (w 0x124213fc26b1286 0x358414c42dd8a12 0x9d40e381a50576 0x222c6a687ea8c27)))) (q (q (q (w 0x1c2628489328c2f 0x1d9e44a84370e21 0x46c08e8a130e1d 0x15e43f547bd84ea) (w 0x227241dc88b1102 0x16b42d3865117d2 0x215a44dcafd06aa 0x225438884370b0a)) (q (w 0x1fac44d88750afe 0x1c46445883b10ce 0x4bc03186130fd5 0x46c08e87750e1e) (w 0x201430b80ef0232 0x219c40e87cb0e22 0x21c09e46139116 0x16ac2d485608c2f))) (q (q (w 0x119c284849106de 0x169c328889c8e23 0x6e45d3483b8b5a 0x16a42b0856306de) (w 0x12e4665489b8b56 0x1e5c4d284671212 0x1ef440248b997c6 0x47438780ef1172)) (q (w 0x29543f547bd8236 0x46c08e870f04ea 0xe7c55948b990ce 0x4bc57e88df008a) (w 0x22e4402812b01be 0x226c07787bd1102 0x219c40e85a9076e 0x1d9c42b47bd8c26)))))))) (q (q (q (q (q (q (q (w 0x169c2d686509137 0x22e615d87ea8b5b 0x20743de883b100a 0x1b3438384cc919f) (w 0x22e440282ff037e 0x20741de83b703d6 0x281444043b78c9a 0x22541ce868115a6)) (q (w 0x169c1db895d0a3e 0x15841bc85630c8a 0x233c17885ab0b52 0xede30987750f7a) (w 0xe745ca8ad31101 0x13cc28c851d0972 0xc8c3b386811572 0x169c2b083b70676))) (q (q (w 0x233c32285ab0b52 0x6fa1dbc7750c26 0x1341c086ff0da6 0x7ac1dd85610ac6) (w 0xedc30985ab0b52 0xedc3888874876f 0x2ea21dbc61310ce 0x1fac2b08d5f06de)) (q (w 0x244440e85ab0b52 0xede4338613076e 0xae21ddc1690255 0xffc70943bd8232) (w 0x2d341d445ab8802 0x64c31a4613825e 0x155c0db47078322 0xe1c24841b783c6)))) (q (q (q (w 0x15a62b48b5a8aaf 0x155a388c4150c31 0x63c6e845578a0e 0xe5a3b3c53f0ae2) (w 0x22fa3dec40b0032 0x3408f48b98a0e 0x47408d834c917f 0x4bc011812a919f)) (q (w 0x6f41bf899491db 0x2afc56186d89223 0x7f628481fc9233 0x13c24abc6450cd5) (w 0x12ae23e84790956 0x11d66f384dd08e9 0x15924c0c63301b1 0x2b6c0978043008a))) (q (q (w 0x924125843e931f 0x9c40218c968493 0xa8c15388ed025e 0x124221fca8b15f6) (w 0x12424cac34f06a2 0x2bb4098499d97be 0x1b7c39185ca937f 0x1c8e2198a7e8b97)) (q (w 0x1702500c4fb1465 0x78a502c6410c7e 0x33e43024a138342 0x2744541848a942b) (w 0x28a65c288f6943f 0x2916287850d19cd 0x24d2525c02f0ff9 0x9542e649358602))))) (q (q (q (q (w 0x1e8c49a85cd848e 0x1ccc3eb8b290fa2 0x2e7469987b313d6 0x24d600b80110036) (w 0x295632284670e0d 0xb343894a718fae 0x4400d893514f7 0xb2c14a4935802e)) (q (w 0x2ca253fc18d0322 0x6c008801714f6 0x19fc6d54a7b8fa6 0x2a4633f8da69507) (w 0x17341958ced0fae 0x29fc3d987a3059a 0x6c3af8a7b0fa2 0x17363e98011002e))) (q (q (w 0x1e8a53dc2c51739 0x22dc3db8a7f8b32 0x33ec34387bf09f6 0x1ccc1628dcf01de) (w 0x1f4c49a87bb0b9a 0x1d7c00d8011002e 0x24d62c187128b9b 0x6c3e985cd0f8e)) (q (w 0x27aa2e6c0170022 0xcac39949eb8582 0xef619183bd153f 0xbc418082970f4d) (w 0x26a2559c18d0322 0xbc3eb86590c7a 0x118424e84849353 0x2bee1ee8d5c95db)))) (q (q (q (w 0x1c643e887cf0e85 0x6c3d185790afe 0x1f2c3d880170022 0x2c16559833a95fb) (w 0x2cce0178b238fae 0x2ccc1938afd0681 0x104c4d48aed15f6 0x64c0c7857106de)) (q (w 0xbc3eb8ab30f8e 0x4400d871b07f6 0xe542b849a9802e 0x64c0c787bb1352) (w 0x2c8a4d4c0170f8e 0x63c0c883bd14aa 0xef600b80110036 0x26a2591c509150d))) (q (q (w 0x142406b43bd877a 0x16e42bc87c29353 0x10dc5a1c6050f46 0x17ac4d487d10f7e) (w 0x4438d8a710bc2 0xef400b86e70036 0x192471049a98f8e 0x6c2bc8712968f)) (q (w 0x2bf25a6c0170022 0x27bc30385b50c7e 0x10945a687190b72 0x17ac3e88b43085e) (w 0x178400b80110036 0x1eec01787d71566 0x6c38d83bd1352 0xef63e380170022)))))) (q (q (q (q (q (w 0x4400d85850e25 0xef61de87c7002e 0x1f1e23e84b90cb5 0x27bc39785970e25) (w 0x196425c814d0e32 0x26a600b80110036 0xa5415e88410e65 0x6c00b818d0322)) (q (w 0x342432d4afd8022 0x165c3e885b91732 0x1ecc40887190f46 0x2acc4d4861f15fa) (w 0x6c01787d7031a 0x1c4a408c0170022 0x26a63d38295058e 0x179c3a886010681))) (q (q (w 0x1c0c36b872b0dda 0x15942428233080e 0x187431f8afb15ca 0x1ec432b865b0c36) (w 0xbc3eb83750f96 0x1cbc2c587128ddb 0x5a45a9472b8bfa 0x121457685150992)) (q (w 0x274430d86210cb2 0xf6c3e587b10ac2 0x156c1aa83a50b56 0x63455986ed0b6e) (w 0xbc3eb87c30326 0xd541d2872b06ea 0x1f0c37685b70ab6 0x2acc1ba8193031a)))) (q (q (q (w 0x204438d802f0fae 0x4400d85cd077a 0x1baa376c75f002e 0x1baa395c65915da) (w 0x16ac395855d0c7e 0x2acc1ba855d0f62 0xbc3eb853d170a 0x1a842da86dc8e57)) (q (w 0x25340708549032e 0x21641d28027121e 0x10c2d082e70f66 0x166c2fd872b0752) (w 0xdd42ae86370a86 0x8cc3d88ab30f96 0x1c6c3768b2d1446 0x1f5c3af83bd1022))) (q (q (w 0x5c008801b005e 0x118c34c490f8b9a 0x30e464d86cd0912 0xb9c3d98859121e) (w 0xea41d280270086 0x166c11985fb0e56 0x14f45968a230b42 0xdd455986ed0a86)) (q (w 0xbc3eb88110e36 0x4400d87cb0f62 0xef42ae8637002e 0x1252173c5cd0ebe) (w 0x119c08c82ed175e 0xd542a487c68ddb 0x1cae2008b188a93 0x150c3e3c4671655))))) (q (q (q (q (w 0x6c00887310736 0x165c3974811802e 0x25342a487a31732 0x5c00d80111566) (w 0x1ccc4f58712921f 0x6c0088731121e 0x20443db8a71002e 0x5c00d80110e62)) (q (w 0x196431e87069023 0x119c55984770972 0x311c536801e921f 0x1bb4399890f0fae) (w 0x243e00b801b0022 0x243c4f5c5910e25 0xef42ae88110f86 0x5c008801b0e62))) (q (q (w 0x6c0c681911352 0xf4a1dec0170022 0xef2408c50d0a1e 0xb9e3af85cd05ce) (w 0xe5a1dec3970931 0x13f428b45cd8816 0x26a61918b32921f 0xfec3e28af111ed)) (q (w 0x92c1f085790bf2 0x32a430287a304a2 0x7e44ae893d093a 0x150c2f087cb0f62) (w 0x19f23e2c7d1086e 0x29c633d86930c8a 0x2bf619184f30bc2 0xbc58cca550e61)))) (q (q (q (w 0x5c00d80111667 0x19ec3e287c29687 0x2d0c3eb86930b72 0x17ec1918afd0c0a) (w 0x24f427984370a26 0x5c00d80111092 0x194c54e88f68f8b 0x1f2c3d882f70982)) (q (w 0x92c128849d0676 0x2ccc3eb4a9d867e 0x24f44ae8a9d15fb 0x10dc00b80110036) (w 0x6c27d8b18953b 0x10dc28e80170022 0x2d3460087d6969b 0x2d461648712969b))) (q (q (w 0x445a687a71a66 0x2a743e980170036 0x8741618712953b 0x2a7c00b80110036) (w 0x1f1400b801b0022 0x15c23e2ca9d0646 0xf145a34a9d98d6 0x2ccc4244a9f8796)) (q (w 0x2cce00b801b0022 0x130436f86f706b9 0x944015865b0b6a 0xcec1a0864f0452) (w 0x1f5c2dc87c50f96 0x6443d38b7b1666 0x34242a845b5831a 0x15243274b4794e6))))))) (q (q (q (q (q (q (w 0x16e42da8b47050a 0x2d5a2dacb330fae 0xf341df8b478976 0xfcc5e6845f1156) (w 0x156c2db85dd07aa 0x15dc1b187bb0e6a 0x7cc07380df17ca 0x63400b80110036)) (q (w 0x1f5c3e587b10326 0x17e44d48c688f97 0x177432b83c10c7a 0xd8c3dd855b0b6e) (w 0x7e40c981f317ca 0x4442487d70a26 0xbc42bb80170036 0x1e9c0c68191052e))) (q (q (w 0xb9c2da87c30f96 0x2ccc3e287b70bf6 0x1f144f587b68327 0x1f0c00b801b0022) (w 0x6c008871283e7 0xaec49041f9802e 0x5c008801b0e66 0xae436587b28b6b)) (q (w 0x328c07987330b6a 0x3bc020810516ba 0x63c0c8812b0262 0x7cc2dc82e70f62) (w 0x4459987d70326 0x7e43e280170036 0x6644e58a5c820b 0x29fc082419381ce)))) (q (q (q (w 0x11f2082c7c50f6e 0x6c49a41f389c2 0x1e9a0fcc0170022 0x4400d8b511a66) (w 0x287a2dac281002e 0x1eec1ba87b18202 0x166438d870708ce 0x1cd45c682c30e66)) (q (w 0x1efc34382e703f2 0x5c00887a3020a 0x18f44f747078036 0x16d43d983010e0e) (w 0x5c008801b0fae 0x1f0c2c787128b6b 0x5c008801b0b6a 0x1a34336859e8b6b))) (q (q (w 0x1a343368a368e0f 0x28dc2c787068f87 0x1a340fc85fb0736 0x7e608287bf0b6a) (w 0x7e43db858d146d 0x1efc2da868d0bf6 0x134429941f9820a 0x33cc39945b58a06)) (q (w 0x1c1e453812b0676 0x1cca3dbc4e111fd 0xa5c17887c5914e 0x4400d818d0322) (w 0xaec389418d802e 0x4400d8d33031a 0xc043e2418d802e 0x6c00b802f0fae))))) (q (q (q (q (w 0x269c09047c58022 0x1f5c18087c50322 0x21240c687b3005e 0x6c0c7801103f2) (w 0x5c23f82e7024a 0x137426883d28243 0x64400d870683f3 0x1c1e0c780170022)) (q (w 0x1c1c07286470f01 0xb9c23381050f7e 0x1cc452a87d70602 0x5c0c687b30242) (w 0x2654082c01b0022 0xd3459a41218a12 0x1244279810506a2 0x4846558351069e))) (q (q (w 0x4141e783c30792 0xd441a684788243 0x18d21e1c105031b 0x84c505464784ea) (w 0x1c1e1a884788427 0x168a241c4830a39 0x145a2d1c571038e 0x122228bc43709ea)) (q (w 0x12d400e47818c3a 0x1f1629f838f0c6a 0x234556857318a1 0x1f2e29f84b30362) (w 0xa3e147865f0ab5 0x197e5ed846b1379 0x1cc2490c6491c3d 0x1cc24d4c111022a)))) (q (q (q (w 0x1a624dec079010a 0x2b2419b49cb81be 0x2a19bc53d0eee 0xa6c0518a891982) (w 0x14f43bb8b8093d7 0x66c6c980708eef 0x11e2001c0070006 0xa64505c0d9155e)) (q (w 0x18ac1f78b96946f 0xfbe23b847d1196 0x1cea52ac77711ed 0x302a39dc0f30462) (w 0x147a52ec06b00ce 0x2abe2168a7f8982 0x2fa599c03908f9 0x2532208c0c90822))) (q (q (w 0x13e42454b358602 0x134426e87bc969b 0x4a5a8c5330a6e 0x5725abc4eb09b2) (w 0xe3c4ed415d8f82 0x276e26884768f83 0x159446f823319c1 0x13746c44b598a7a)) (q (w 0x844105834096f7 0x262603389888423 0x95a5bec3231199 0x1a8437180ff00ca) (w 0xcec11486dd0daa 0x5e429840658682 0xc7c0b24b8189c2 0xf5c1af415f82be)))))) (q (q (q (q (q (w 0xd7e06f86a0863f 0xe621ebc4d908ed 0x21f25cac00d0aee 0x144c5cbcb9d171a) (w 0x2dfe0778b7e974f 0x50423b803314bd 0x5dc27081f3176e 0xaac2b58a0894bf)) (q (w 0x282628486790cea 0x1b9c5d4c2ab0cf5 0x18ac5f98a1b05ba 0x142434385811412) (w 0x296432d4a09971a 0x14bc2dc84b909ca 0xebc4048ce71002 0x1b9c4ce84150b1a))) (q (q (w 0xb7440682ab0cf6 0x2fcc32486451436 0x2e3428486870c56 0x19e41558932875f) (w 0x14243438b8d075e 0xf041e584f0875f 0x2c2c1c38012933b 0x10341f38ce6870f)) (q (w 0xd9c6144b0b8952 0x2ede2688ce6975f 0x2eee228844919cd 0x36da121c2430161) (w 0x296419d4bd18d0e 0x2fe626e8ce697bf 0x1e14605c2551281 0x27145c64c0d8e7e)))) (q (q (q (w 0x45c08987b2982f 0x30d65238a1e9853 0x1d8c16781010b32 0x19fc322829b138a) (w 0x20345ce855d101a 0x160c2c08184987b 0x150c61ecc3d1006 0x30dc3fd4c41901a)) (q (w 0x200460b87ff0b1a 0x30d44014c639882 0x318c3b1858d0202 0x191462088010aea) (w 0x1f6261ac80d0cfe 0x143c6734c418b1e 0x19a430684d71912 0x36c467a87b911d2))) (q (q (w 0x19141628c470ba2 0x3104406867f0c76 0x11dc2768e3e91d3 0x19fc31d82cf0b2a) (w 0x23a46208467101a 0x18d42b4849491d3 0x191447482a90556 0x119c406867f0c76)) (q (w 0x13a423b42a99882 0x308c20c850d19ce 0x203433f84670552 0x23743068a348553) (w 0x10643fc898b0c6e 0x1ff22b4c80d0cfe 0x12e4154860d950a 0x237640684df0ffe))))) (q (q (q (q (w 0x12e426f8a850ffd 0x245c61e87f491d3 0x1e9c2b488dd109a 0xaa43fe880d0cfe) (w 0x30d42c388088ad3 0x23762b482a90ffa 0x3ec45b858d0ff5 0x213448b8c2309e6)) (q (w 0x1fd467d876311d2 0x15a42ba880311ba 0x19fc3d382a90ffa 0x324c16d42a9901a) (w 0x111c2278ce68ad3 0x47408d87b291bb 0x14e42818bba91d3 0x13946734a358a66))) (q (q (w 0x5e451a84d51172 0x139652182a889ab 0x135445cca59114d 0x36643fa84e50e7e) (w 0x139640082a90fb2 0x13942c783af059d 0x165416744e5982e 0x23721d7cc17075e)) (q (w 0x140e29985390a06 0xebe27283af1011 0x134428189ed17f1 0x1b9c16e44e58a06) (w 0xd02281c62b17e6 0x11d46734a3594b2 0x30d606a863488eb 0x1f6261ecbef1851)))) (q (q (q (w 0x29142494c418af2 0x7a4629839698c7 0x90e20e824298d3 0x1ac638c0670d35) (w 0x25a625c89689903 0x325626f8c878ffe 0x110464ccbbd0ffd 0xf9c25c842119ce)) (q (w 0x326e585870d0ffa 0x1ff464d84d11931 0x2c2c25c84210e1a 0xa8c3668d529937) (w 0xf9c5db4ca1854a 0x9341298a28996f 0x182c30d863f0c82 0x2002126c5b91376))) (q (q (w 0x20143fb824d0af2 0x112439f83fb0842 0x202425c8cb70fb2 0x326c3fd8c95101a) (w 0x94e2108bbc849b 0x28a612687ff0972 0x28a45dec0d70ff9 0xf9c585824d1682)) (q (w 0x134446e424d9936 0x936643824d1453 0x2eda612cc250cf9 0xf9c4b487ff0882) (w 0x14a429584e4976f 0x22c2272c9690ffe 0x339c3de840f1176 0xf9c585852909a2))))))))) (q (q (q (q (q (q (q (q (w 0x22c2126c24d176e 0x93422d8b4108ce 0x9365db84e507ce 0x12e412682530ff9) (w 0x13445dd8c0c84a7 0x203412987ff09c2 0x28a464c4253992a 0x12e421082531012)) (q (w 0x1fd2126c24d0ffa 0x102c06b42538a46 0x14a643b8cf889cb 0x200439f85b9103d) (w 0x9342108bcd08ae 0x11a4126847688af 0x207e5638b828f7b 0x183e335860f0cd1))) (q (q (w 0x1fe24b4cc451489 0x292c23380b7152e 0x2de32682a91016 0x1fd20ebc1d705a9) (w 0x9cc64b4a298656 0xa9c15181bd04e2 0xcac19f82510496 0x46461487f50042)) (q (w 0x3bc52588050fee 0xaa440589131006 0x16ec1ae4a458c9a 0x1aa4565854f0dde) (w 0x263c65180710006 0x1fdc29e812f11da 0x200c40080ef0736 0x2dc52287631226)))) (q (q (q (w 0xc32001c25504a2 0xb6467586dd0fbe 0xd043bb812b131e 0x29143b18003067e) (w 0x3bc48988030a7a 0x2dc40088050fee 0x311463140038c9a 0xaa44058a4b08ce)) (q (w 0x2eaa001c0030c9a 0x1fe461340b7810e 0x2ad455c82410f4e 0xc40486810c8a) (w 0xaa44058a4b12d2 0x17b455a42d98c9a 0x143c001880905b2 0x1934154880b1496))) (q (q (w 0x143c55a400385b2 0x237429742d98bda 0x292c6bf8509117a 0x1a0432682a91016) (w 0x153e3408b6686bb 0xe941d580450709 0x14dc12685328d53 0x9f408d82b48ddf)) (q (w 0x203427088b89227 0x27ee4fd8c2892d3 0x27ec62a89690fe9 0x25a62338a1b0232) (w 0x12e439f89710ff5 0x30a44fd807f010e 0x119c4c38492810f 0x23fc04389fb8972))))) (q (q (q (q (w 0x21c4b487fe810f 0x3241268164810f 0x2964123809702ea 0xcac19d833f05e2) (w 0x12940a449698fea 0x1a84052817302d6 0xcec18286dd0d82 0x5544b4873f0c2a)) (q (w 0xa8c13882731172 0x8440287f70656 0x13dc47b40a58fea 0x30a408c80a48293) (w 0x2022052c08701de 0x1fe428f843705b2 0x315423b87ff0972 0x29623380a5101a))) (q (q (w 0x35cc3208ceb19c5 0x16e453989bb0cb6 0x14f43ec85971012 0x20041d8838b1006) (w 0xd9440684b9049a 0x1fec0018c3d17ca 0x46401087f5014a 0x21e04388051852)) (q (w 0x21c23380d918c5 0x29611185de810f 0xcfa0b9cc710e09 0x19245af438b840e) (w 0x1b06635867c894b 0x2b724b4cd1b025d 0x32040974a4586d6 0xcfc103843e9617)))) (q (q (q (w 0x84447b4b418676 0x33c25afcad30eee 0x2bc419f8341065a 0x309c120894496cf) (w 0x2dda5c1c6450cf2 0x1a045c14bab8846 0x30c0ab80c6976f 0x1d0e3a18b6682af)) (q (w 0x2825fcc4d117f1 0x303606180c702ea 0x14f4564898f192d 0x1fcc166877c9593) (w 0x272e07389ca9853 0x30f633e862d0561 0x8da2d5c3fd0b55 0x23d211bc2df042a))) (q (q (w 0x318e4c680e7004a 0x1e3a01ac03507f1 0x1baa1fcc76d01ca 0x188468f46eb8aba) (w 0x1fca635c48b090a 0x104c59f4c71805e 0x3dc6c34b3f872a 0x3dc34d4c8781e2)) (q (w 0xc9c34f4c9581e2 0xed42654c97865a 0xbc42543b5899e 0x11c6238892a8997) (w 0x1cba267c2410571 0x32660d8892b8786 0x1f82082c1050fa1 0x36123e8c12f1306)))))) (q (q (q (q (q (w 0x9d465e82bd1b16 0x15e42ba87f09937 0x15cc2bc87ee996f 0x331e0f889169983) (w 0xe5420b892d0489 0x9d466382b900be 0x4142b7856b0aee 0x30a663c2f10ae6)) (q (w 0xd041008de5043e 0xd3c04889ab05ca 0xf0420b840b0f96 0x14fc15c805f072a) (w 0x33042ba857704ea 0x15bc64d826705e2 0x41466389490af2 0x2d4c3c14ccb8ae6))) (q (q (w 0x252466583230fe6 0x4142bc8cc712ee 0x118c6404cc78ae6 0x1b6407d89650912) (w 0x1fac3ee836f05ee 0xbc3f98c9b0ec2 0x118c1fd8cce9997 0xe5432c865700ce)) (q (w 0x1e04097848911da 0xae466880ef00be 0x1fcc6658323066a 0x1fc43f08761005e) (w 0x14fc128824b0fba 0x15e42ba857704ea 0x15bc64d856b06de 0x326e6608573020a)))) (q (q (q (w 0x117c660ca0b052d 0xdbc13a80ef0912 0x9d44b68577198e 0x15e43f18c9b0ade) (w 0x12b41f980128adf 0x53a256ca45011a 0x12d41b3847b09d6 0x46c5ed865f0f8a)) (q (w 0x119c31a84ad069e 0x14fc2b78393071e 0x12b62b9810504ea 0x484397456f93ba) (w 0x19741f98c508e5f 0x29140d8808d052e 0x126433885708cbb 0x1cba338c11d039a))) (q (q (w 0x18d4338865d0ade 0x15cc13a853f08ce 0x724267456f895a 0x41413a82010ece) (w 0x53a0e4c4ad0ae6 0x7240d68297062a 0x9d45ed865f096a 0x4ba0e4c53f1356)) (q (w 0x1f443b044b59306 0x80450b8766899f 0x23ec4be865d85ca 0x12b42b9810504ea) (w 0x321232fc53f1356 0x72425682ad020a 0x14fc4d582e50ae6 0x14ac62146718cbe))))) (q (q (q (q (w 0x2fc1b3840f02fe 0x85410f828f0186 0x26ac2358671062a 0x90c007809101a6) (w 0x14fc32f82ad0ae2 0x4442678015095a 0x15dc2bc81c901de 0x15dc23582751982)) (q (w 0x2fe3258c848123 0x7342b886491a61 0x884147808d069a 0x14fc0d68297062a) (w 0x12b42b9810504ea 0x41405f40d38122 0x9d431a84ad0ae6 0x326414b41c98a7e))) (q (q (w 0x15b40e6876705ca 0x12b42b980d30392 0x14fc13a86350122 0x25f432e829281a7) (w 0x9d429f863501a6 0x34e2568573020a 0x15cc08289d90ecd 0x92c2e041c9895a)) (q (w 0x295c2f086050c12 0x122448b85010742 0x323407d87f3090e 0x1f843f1802f12ca) (w 0x15dc3b087ef0fba 0x15bc2b981050af2 0xb5c069845f0c56 0x1762110ccb70392)))) (q (q (q (w 0x45411041ad835a 0x9d40e689170572 0xd9c0d68573020a 0x32f4110428f8a7e) (w 0x414069828f06a2 0xd9c0d680910ae6 0x248400c40d38a7e 0x12b40e685710be6)) (q (w 0x6b629f827501a6 0xa5c2eb83110391 0x32f40d8808d0f96 0x14fc06981ad1256) (w 0x2442ba857304ea 0x9d44be8a3c8123 0x6b660088a281a7 0xd20e4c0c30301))) (q (q (w 0xfd41fb83f107d6 0x134426e8cf6806b 0x886180864e839b 0x196c11483db11ed) (w 0x2afc56183410676 0x1140218992851f 0xe0c5628d5285af 0x2024550880c85cb)) (q (w 0xe7454e43119002 0x188429d848906de 0x237a1a8c5510a9a 0x269a1ceca211642) (w 0xf6e5a187d71566 0xa9c476804d13d5 0xfae0808a8f1ace 0x146428e84bb1061))))))) (q (q (q (q (q (q (w 0x354c15243f59922 0x1a0c5c143f78546 0x159a267c4e7095b 0x186c61241bf837e) (w 0x14ec4f844e78c7a 0x15b62c481048a57 0x19b22b7c1191351 0x1a0458145d78d1a)) (q (w 0x19762858bd08bb3 0x172a288c6810a21 0x103427245cb8b4e 0x2fe31480be89cb) (w 0x2d32172c04d05c9 0x34cc069462986e2 0xd4e61d83528cbf 0x92664f81eb0491))) (q (q (w 0x61a336caa91231 0x2aa414741879876 0x30411c80b0851f 0x27c0af42398192) (w 0x1a243248bfe813f 0x19c6182843e82bf 0x31b2397c9171459 0xf6c48b4767922e)) (q (w 0x1f2e009892a8f8b 0x19623e8c1f11421 0x1532418c63f093a 0x46c1de4919840a) (w 0x94421f4015802a 0x44c08b87ae877b 0x25b62848c2a9243 0x264e26884dd1b45)))) (q (q (q (w 0x30624d3cc810db1 0x10f45e0495592aa 0x8bc11a8566887b 0xea418f83a6845f) (w 0xc7e2e88320846b 0x282c316864b052e 0xb2460f880c9353 0x2e9c16188251852)) (q (w 0x1a1c29949d98fe6 0x27ae2708bee93bb 0x1f224f8c36b1391 0x28ec6b447c98972) (w 0x2cfc6424a0b811e 0x41e59781069423 0x74c516c111171d 0x2a3e0ff8a57904a))) (q (q (w 0x25f417187d10401 0x11ac13c86a511f6 0x86c480872885c7 0x7fc412827503a6) (w 0xb1c54787d705c6 0xb8e516882483ff 0x332216bc04105ad 0x18cc0da46a59972)) (q (w 0x24062c085751656 0x276a516c2c70fe5 0xb1c63849db88d2 0x229426e88ff10de) (w 0x7fc0da4a8f93b2 0x21bc1b48a8f14be 0x26045d788ff08fa 0x1fca547c7d709ba))))) (q (q (q (q (w 0x21bc3eb8a5f03fe 0x2a7643e8a2d11fe 0x1f4447881471161 0x21bc28387d70a5a) (w 0x282c0a048f183fe 0x301c5f088f11417 0x21bc4e484670a0e 0x138451687f303fe)) (q (w 0x276c5478ce5153a 0xb1c50541ff90fa 0x27ec47f45078fe6 0x23c60ff852310de) (w 0x23c4412888301a5 0x30a069c1250fae 0x12ac05883e7125a 0x56c4ce81810fa2))) (q (q (w 0x2bbc1788a311666 0x45465e8293052a 0x295c17182750222 0x4d40ff8513104a) (w 0x4ce28380d30266 0x272408b82f117c1 0x7fc291886f0676 0x141c06981350656)) (q (w 0x9d415a40d38266 0x44c2378a1a8267 0xb8e3ef8d0a83ff 0xa52255c4ed15b9) (w 0x29fa283c5b91c32 0x13e427a83bf14fa 0x2d6440048839a22 0x1244401836f17ca)))) (q (q (q (w 0x146427983ff0e1a 0x119c28f8abf1586 0x23c63fd880516e2 0x23c3ec460d8c1a) (w 0x10b4470499d8ff6 0x8cc5b085ab086e 0x2efc310846115ca 0xdd43fb88051152)) (q (w 0x27ee705876291c3 0x1b6c6408df30751 0x282e2f387250e4e 0x1a245bd88450ddd) (w 0x16841308dc28ddf 0x15842db85e10c32 0x117c310865708ea 0x22dc45480ef0c3a))) (q (q (w 0x1a243d3855d06ea 0x18622d0cc170736 0x245c5a74845925a 0x21142db85d30cae) (w 0x1e9c2d088030bd6 0x339c29284f30d12 0x29643fe850b0a0a 0x20340bb88b90fea)) (q (w 0x305c40585091496 0x165c3ec45258ffe 0x149629285a18ff6 0x196c502824b1469) (w 0x2fb22e9c7f70cb2 0x1e044f748458d12 0x1f7c0a680451002 0x3ec0ea89650dba)))))) (q (q (q (q (q (w 0x2d4c1258251064e 0x1cfc6dc87631282 0x24b63fb88051816 0x29f250dc0870ec5) (w 0x122a516c5b9168e 0xdc45754a3581f6 0x404076812a86e3 0x7bc35e8001000e)) (q (w 0xcfc19d824b060e 0x702076c2f71a4a 0x1aac367807106ea 0xcfc12a824b0db2) (w 0x3b4476812f05ee 0xc143fa8101100a 0x265c15140ed8552 0xa9c3fa810101da))) (q (q (w 0x3b619d87f50202 0x5820e0c36908f9 0x230404f81f5043e 0x36643ec409f88fa) (w 0x305c3b180ed0d0e 0x1a1c6cc8a2881db 0x2022076c7d901da 0x972076c0ed0b2a)) (q (w 0x3b43ec416184c6 0x1fec1d7863a81db 0x164c07687fd0d22 0x95426a873e83df) (w 0x1fd4195833f17be 0x3b43fe82a91b32 0x1a1c3ec81ef1012 0x7be23380d881db)))) (q (q (q (w 0x26b210fc6391735 0x1fec07687ff0b2a 0x1ffa12ecb710b32 0x9743ec42638f9a) (w 0xa9e2cc87d884bb 0x1fec2ca8c371011 0x9743fe87d9054e 0x33ea076c0ed0ffe)) (q (w 0xc1c63e425d8d0a 0xaa628a83a8854f 0x19f21d7cb150d45 0x19cc24c44d592be) (w 0x13844eb46bd8b46 0x20343ff8a5902f2 0x202c3fe8a4b186e 0x284a3e6c2f101da))) (q (q (w 0x1af41c987b30102 0x91c12a873f0f9a 0xfc3fd833b067e 0x9f4318891d0f4e) (w 0x3b440482b70646 0x15e40e382b50afe 0x35f43b1403f8b0a 0xfc07780850102)) (q (w 0x290440646bd8ff6 0x230c3b181191496 0x2024123825f0e7e 0x3bc0e3857f03c6) (w 0x202c01f85791002 0x4bc3b1499781da 0x265c03186bd14d6 0x1af601f87fb01de))))) (q (q (q (q (w 0x20324cbc063025d 0x1ff452583510b72 0x4821a8c0ed1016 0x3bc1a88913023a) (w 0x6540d0857f1012 0x1fec40081c70d7a 0x19f2090c03f0af2 0x80464285f5091e)) (q (w 0x3554316863104f6 0x71c3d38121122e 0x1ffa01fc585007e 0x59c19f412192ba) (w 0x230c0368255017a 0x36f433e40bd8876 0x16f4212860a82cf 0x1c9c463832d0bd2))) (q (q (w 0x1fdc4028c95067e 0xa6c48687630aba 0x123e2c287fb007e 0x16e4406890703f9) (w 0x123c65486070ffe 0x3062247c5850ff6 0xe8c4df46bd8c8a 0x1af42db86050aa2)) (q (w 0x20341788ddd0f0a 0x1b0c578833b0336 0x1a5435086d9118e 0x1fdc07b80f1192a) (w 0x24343b185850ff6 0x92c12888050536 0xfc4008021091e 0x102456f46bd9012)))) (q (q (q (w 0x231c2f4833b080e 0x325435e87270db2 0x201424782510496 0x24343b1855d0fee) (w 0x2024010803f0536 0x1c2409044099002 0x16143fd812196e2 0x8344fa448f9012)) (q (w 0x9442de83410c16 0x5ac49d80a8841b 0xcfc0678c9d0496 0x5ae3588c970d2a) (w 0x24f45b684f715a9 0x7f43ff84370a3e 0x154464185bb101a 0x20140b586c30336))) (q (q (w 0x834033812b0fee 0x20320b5c801025e 0x32045f488c717be 0x1e144ae80dd0ffe) (w 0xd5401d809716e2 0x4ac097820d02d6 0x784204848f0556 0x1cfc3fb802103b6)) (q (w 0x1fec4008809017a 0xfc48687630b0a 0x4820b5c8050536 0x1fec404816b11d2) (w 0x486620857f0b0a 0x25920b5c06312c9 0x61c27986c10746 0x1d8c402831106b6)))))))) (q (q (q (q (q (q (w 0x203440088090b72 0x20f428984c883b7 0x168c05f85e115ea 0xc1c279893b06de) (w 0x27bc2438489093a 0x186c31085471376 0x2bc1ca420d922e 0x257c2b5805f048a)) (q (w 0x14ec10640bf817e 0x3bc1a880bf03b6 0x20343fe87f70572 0x1cfc0e381211496) (w 0x15e44008809017a 0x24343b185850ff6 0x2014076880b0536 0x1e9c48b803f03be))) (q (q (w 0x2ac2fa8244817f 0x18c413d8a110402 0x1e9c48b80bf0c5a 0x2f439f81c70242) (w 0x1d8c2c287fb1012 0xfc0ef829b121a 0x149c5dd8d748157 0x2cfc349805b0a0a)) (q (w 0x292c2b8867d0cee 0x23da05fc0ed1016 0x1094217824b191a 0x20142f086050c0e) (w 0x2caa0edc2030fee 0x18c431782b913aa 0x21dc05581db017e 0x20042dc80bd0e7e)))) (q (q (q (w 0x292c40688090af2 0x4843fe80ed1016 0x1d8c2c287fb038e 0x2fe14d803f121a) (w 0x26c20584170185 0x27bc02f8a59072a 0x2fc31e8dbd1842 0x77c0f080ab03b6)) (q (w 0x16e405e873f10ee 0x203440485791002 0x1ff4076880b1496 0x16143fd81c70242) (w 0xa6c01f890d0ec6 0xc8c3e6833a8137 0x2f439f80ab0136 0x24343b187fb1012))) (q (q (w 0xfc2c281210536 0x2e4433e403f8afe 0x1f6204dc62b08be 0x10dc633403f807e) (w 0x8b40fb86548157 0x1ddc19f85c7044e 0x2bc455f88f7065a 0x238205ec7030e42)) (q (w 0x21c25c87fd0a2a 0x21c3fe8a851782 0xd545788b5e817f 0x16ac5e6847d1002) (w 0x2f0464884b90976 0x20343fb8805150a 0x13ec076880b1496 0x2fc3fd80870ffa))))) (q (q (q (q (w 0x2fe01f88030ec6 0xdfc5a48a3312d1 0x236427d80fb03aa 0x13dc21987428243) (w 0x146428f8abf0852 0x4843fe8b7111e2 0x20343fb880515e2 0x48640187fb0006)) (q (w 0xc1c0edc28f0a3d 0xfc09041df898a 0x1ff2090c7ff017e 0x78628c8b7113f6) (w 0x7de5db82d90ff1 0x108c27b80bd101a 0x257428f8809085a 0x20143d387fd16e2))) (q (q (w 0x4840f084f30fee 0x200c3ff80bf024a 0x49409089fb007e 0xfc40187ff017e) (w 0x1ff414d8348817f 0x48601f880316e2 0x5ec1a080b90e7d 0x10842648531060e)) (q (w 0xd541d2893b074e 0x20140908763127e 0x13cc05f85130fee 0x292c406849d0972) (w 0x2dc43fe837515f6 0xfc40180ed1016 0x48653783a48173 0x2ef20f0c4df0959)))) (q (q (q (w 0x159a106c36f148e 0xcfc122c227045a 0xc8c2734349845e 0x1e1452c8b530cb2) (w 0x2e4106847709c2 0x203401f88030736 0x1e9c05f84f303c2 0x8360b4833a8173)) (q (w 0x29643fe86590f02 0x12e45fc84e10aae 0x78440680b90ff6 0xd463d380bf09e6) (w 0x202429e8a6f1541 0xd6e5e688451002 0x203405c87fb06a2 0x1e9c05f84f303c2))) (q (q (w 0x2a821a8c03f1006 0x1a2440443a3938e 0xc8c1148679140a 0x18f43fb83410676) (w 0x296432c865b0813 0x100c1ad84b909c2 0x200c05c87fb06a2 0x13cc0f0880d007e)) (q (w 0x174a05cc7a7017e 0x2fe427083fb14b2 0x243460843518972 0xa6c5f78a6b0fb2) (w 0x2fc40483510ff6 0x202c0438a4b101a 0x2fe447f435181da 0x33c0b6435b8aae)))))) (q (q (q (q (w 0x32041fd80a98152 0x1fec1cb88c300ce 0x19b436e86b506b6 0x4bc5788349157e) (w 0x7841b7880d0256 0x14244b6849101de 0x20143d38b710e12 0x2fc01f88030fee)) (q (w 0x22da067c7630172 0xfc401816d81f6 0x17840dc816683c3 0xec20b3c5610aca) (w 0x1fec51a836f02d6 0x33c05c87fd03c2 0x102432c416b8ec6 0x211425c84e114b2))) (q (q (w 0x14f4406831115a6 0x115c40443119002 0xc441aa816b08aa 0x1fec51a837b182a) (w 0x1d8c05c80bf03c2 0x33c525880d0ffa 0x3b4405803f1006 0x7864768d9082d7)) (q (w 0x3ec64683d50916 0x5ac282850b19ce 0x1d8c06787fd1692 0x2fc01f8803100a) (w 0x26741d840cf8172 0x291c1ba8361089a 0x2fc01f880306de 0x5ae06780870ffa)))) (q (q (w 0xd6e28985250ddd 0xd6c40485b90a51 0x237c30e84610b62 0xf54400816b090a) (w 0x14142858ce708ea 0x2e401f88030fee 0x292c40687fd017e 0x3b440580cf010e)) (w 0x2d7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139101711269940),(2,548888),(5,19949194611137382822494212),(9,119860593524869),(10,569519521387309359252769267859),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,16979533911),(24,7379454324941129851014),(26,8449626711986783191181),(31,127005875404852),(35,1139537711398584407),(37,8781505959233355628593),(48,1035941177416278183),(50,18611342091828325623268568280858771460),(61,2150098844208105591415719610859524),(65,936859236700397701),(67,118209580834868),(70,1062975421308903557),(72,127008962437301),(74,4612140924325849178129),(77,1071972722542305350),(79,623988278763501615195526152336),(81,1491011),(82,1135037413527748749),(84,5476483349289087347988227017539590),(85,563012082338439197),(90,9445746397715199426717),(91,7785431311701242953865),(92,945856539142119476),(94,2535578531065593391622490088374338),(95,1008921777534304308),(103,945856539142586420),(104,8302034753246343700625),(105,138550613057660),(107,14899929286),(108,1720525),(116,126456051843132),(118,16711581748),(126,14647012062339038109700),(130,1966243),(131,17614360247760827874246398087079804932),(144,990907372111732806),(145,117659959222405),(153,828762948898177174),(159,454917444944371785),(162,262466865186185465618499870747),(163,1153058958460182727),(164,2150175607069564678944540112306220),(165,9224371956933029240979),(166,15369732297),(168,69521425950599287018160262),(171,62870636581025026227159176),(174,65893393982526506971357324),(175,132506655138011),(176,1085469776657268881),(179,67102393575601130919706694),(181,1004418177906933812),(182,463922444504735769),(184,495452590235639891),(185,17614096554156082378927485722017472516),(193,138554573168781),(194,1139536063473451095),(195,279806489139381418888288976900),(196,132506252443855),(197,14430101654),(198,89070240841860),(201,486444288650190853),(205,1315079681447600132),(206,1315106069726666756),(214,1135039055009398837),(217,810742502202318980),(218,8412544059460740776068),(219,4807386692408058821700975837905028),(223,88860106489280708592648198),(224,14765629573),(228,554660008236449403129098764424),(230,123709890871464),(231,819750800968704134),(232,69520245219352135872135336),(233,100617462030469),(234,5838675988),(235,1116994424494416024),(237,37782510945688110338949180),(239,4612122917074501124125),(240,2150190460839210870385625769623570),(244,14698602694),(247,1761485),(249,15101100189),(251,76473450421186150161203252),(252,123709890871459),(254,139103322169534),(255,123709487784083),(256,102266259734690),(262,6375833623),(264,892973),(265,1031448572636569773),(269,9298019301845659697308),(270,104465954168995),(271,75567051204372112571048070),(272,563009333827764277),(277,122060489285782),(279,56629546967087),(280,122406432757869485536460806),(282,11953940559863398596612),(283,105016045478050),(284,62871743399174749788635270),(289,16040190086),(290,56629546852399),(292,18611342099260499994968271632409772081),(294,121510062096436),(297,819754094738202676),(302,136905372393625),(305,1008924526111342644),(307,1080967826297438376),(311,139103590686926),(319,2150187988283678258524364139307054),(321,55011437963705750565339161),(325,10773348928149528936452),(327,37782326469235226186367036),(339,563012082607071261),(340,3579096243396443422728),(361,1135030266031128732),(363,47832446869511),(364,139104395911375),(365,33539064520742),(366,123709488251078),(368,1139534964633067703),(369,122406174453912857701670918),(370,3763487111394867273767),(371,1335320),(372,391853304252145685),(374,122060220588185),(379,8389115963),(381,68725651234845),(390,307041168527758110209454997532),(392,41875306813754603055138140190176477236),(393,76473081297118850762317849),(399,9298019304594774343836),(411,56631627317295),(417,80273342496835),(420,6912786479),(422,887298196832829572),(423,896305396087570564),(424,72543297633646406617595956),(425,1787980734951661572),(427,144296506903556983148246651605430898327556),(430,9335137992516113432628),(431,122406174444903459155132420),(438,1026932878649892996),(440,436896997912944648),(441,508963389319012425),(443,51682885427225),(446,8855121755856098107416),(448,12027664488512367419398),(449,12027736546106405347334),(450,12027736550504854511622),(451,8043748802220925706402),(453,4161249325),(458,963883583378350214),(460,1035945575865442438),(462,13503521121745284743238),(465,990860645082374242),(471,123615875117863716935319556),(473,1033125767164584837124),(474,1567320846489067548),(475,7181353014),(477,52231030382612),(478,279806487847965200946747875350),(479,15053020595190753755202),(481,80273342496881),(483,1182079702824601934320332160512943456423944196),(484,932334193106534532),(486,1012666085185398941849200246788),(487,986377388634980484),(488,6308945975),(489,119860593524899),(491,14698561693),(493,12819128441),(497,4169419074803425943564),(500,140754468610253),(501,391847256132911129),(503,140754468864220),(506,2535563673064706745951360481869868),(507,10847144912743133528070),(508,7895909108658213396501),(512,56631426162767),(514,508966136890122311),(520,7637744768020833730696),(524,140754468593854),(538,9334863232799689334808),(542,62128917241873),(543,32038969469258819210256406),(553,72845344589573134576918664),(558,144296838723706290810587421937615168020501),(562,262470492332655769768214151186),(566,563017029805056045),(568,1017935026518900883),(576,65894242622850079749456006),(577,436896998181437463),(582,32989308690452),(591,454917441991155717),(592,824249994830913561),(593,10773353456489376153604),(594,9445813956108596502734),(597,139102650925213),(600,103366375415977),(601,125906363785385),(602,756683907134595094),(612,262472305979671133941301526556),(613,68177841807427),(615,1139534415682355357),(618,8781650082668305809570),(626,14430118095),(627,999903579136122950),(641,9261342009023094513864),(643,55617266225337085626998885),(648,9335137982619367956642),(651,4169401060405856100425),(653,122602056810576),(657,6510272567),(661,1071983716048068679),(666,1153045214430683344),(672,68725651431484),(674,37782953708079925550268453),(676,563005483389517861),(677,33853833920188962826453008),(679,16980517069),(681,16980304077),(692,2068969206095951766085968437755908),(694,15369576611),(695,824242854582845526),(720,132503231332404),(722,720660063086321799),(725,56630687965263),(726,8389484597),(727,508967237274173517),(728,68727664844845),(729,68725986926609),(730,1153045214363574432),(736,309519165997544756919495245870),(739,13429734148748914294828),(740,4161183773),(741,37480722248663321169739820),(742,1035942826683719814),(744,12819284141),(746,463918595274367001),(747,139104932896993),(748,139104395690157),(749,1080994217999302828),(750,1135039063399170220),(751,1135037413527748780),(755,1648379043718479918),(760,270245116378251269),(764,1080995317645164718),(769,1819516378978680887),(774,54406274073133231003729972),(775,9335178533711067709628),(777,67103316034363521415454728),(778,385041),(779,905324690440110213),(788,436896997912944662),(801,16980385847),(803,1126024165750923445),(807,563009333827764284),(808,68727664902197),(814,1121523315909484751),(815,101167352160406),(819,508950742586228783),(824,309517048790814330843264393238),(843,391858252256043033),(844,1769950938648330244),(845,1787965337157812228),(846,103912238432348),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,8276203600957061104902096953032733),(852,98531217821736868141146180),(853,3252489),(854,139104396026076),(855,3350793),(857,5839020054),(859,3350799),(860,1033125766064871882756),(861,1076486768202145926),(863,3350805),(866,3219749),(867,3252517),(869,12818817077),(871,3252519),(872,9150665990447714459721),(873,3350823),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(882,2271773491464582780496249394085892),(883,131405062922374),(884,65894242622850078675615876),(885,2271884921785777626877429379833922),(886,8486470657789723353222),(887,1085491217335320628),(888,17614299425299583302691257629165535298),(889,279806488733480985624857468957),(890,3318085),(893,3252551),(894,3318087),(896,307041169708493860410606764060),(897,14942340130748496445506),(898,14610298737421724516418),(899,882794597205459076),(900,15101255830),(901,15053034108739421585474),(902,127008492937417),(903,80273342496875),(904,77380144848943670346965168),(905,92368775725188),(908,1026900988382969956),(909,900800198816596040),(911,3285357),(913,508967237811183693),(916,1134987379439861884),(917,463924642991120452),(919,9445818455307559731362),(920,963850593599782998),(921,819735405523927094),(922,1035908187637710950),(924,1013398437112283152),(925,18777495556639118822869404287257206790),(930,54429382639636),(936,11953940563712092479558),(937,56630687752199),(942,9445872508950931800237),(947,6899911046515666501794),(948,684627416702812184),(955,6913040431),(959,1720413),(960,67625804152854),(965,100067639189659),(972,66497709304871532243255428),(976,828755250437603461),(978,1004359347591520278),(980,138001058799772),(982,2150098843603384418180325745795078),(983,1008886589873487968),(984,77380476291291717030043673),(985,810728206269186100),(986,1035946125218201747),(987,15101255837),(988,139104932700348),(990,120410550468660),(992,1040455223410835663),(993,139104932987105),(994,105015642783865),(995,125358755610756),(996,55531579007012),(997,8855419053362740609158),(999,68726255132717),(1000,138551150108828),(1002,15302459539),(1007,14942159953224739758086),(1014,508950742452011053),(1027,14499618258134516482092),(1031,77380587593317786634698909),(1032,122609976574115),(1039,463924641380319239),(1044,5838921781),(1046,138548934582325),(1048,68725852823612),(1050,1117012568181407864),(1052,7268841412844082880644),(1053,16912310325),(1055,9150409303414520447096),(1056,5838921778),(1058,1085491220154384585),(1060,1116972980930379896),(1062,140754468700333),(1068,262473816140686350512724017158),(1076,824258248752439446),(1083,8389492795),(1089,123315045795675641727344706),(1094,3763527634444456501268),(1099,13429788191944442880044),(1101,131954817982561),(1103,68723436593188),(1107,491575),(1108,463922444504809545),(1109,463924093772251215),(1110,9150616485492067344504),(1111,53332152991766),(1112,118211594543302),(1113,463918595274473480),(1114,463909248217432086),(1115,463922444504735766),(1116,98966516506679),(1117,140753462083795),(1118,16980386011),(1119,819738705199775877),(1120,8117549265122436989068),(1121,40133852315665),(1122,67624126308374),(1123,217710416355372),(1124,2056412),(1125,140754468831452),(1126,34088551882774),(1127,7932987261437885997188),(1128,5839020087),(1129,14094508165),(1130,30240126771225),(1131,92369446166581),(1132,53332152991769),(1133,139104932954332),(1134,8892344073304956895284),(1135,60480052568134),(1137,1139534412461129885),(1138,101715094208564),(1139,139102315454665),(1141,828762948696744071),(1142,1677901829),(1143,833251703239147548),(1145,14765629641),(1146,30240126828564),(1147,262470492037476332793191841836),(1148,1153031468118638664),(1149,103366442524819),(1150,7933005284632488460420),(1151,1802455),(1152,9187518981388497125508),(1153,454903698095841285),(1154,140754468380829),(1156,16980263069),(1157,8523395679379461947524),(1158,101715093667892),(1159,53332488618063),(1160,463918594066161671),(1161,968375087236694163),(1162,13758963869),(1163,105015642783906),(1164,486444291670286381),(1165,1013396238090027144),(1166,950360688727212182),(1167,16980385980),(1168,8265109703064537825376),(1169,29140413816852),(1170,1365185175439622160390),(1171,32989040254996),(1172,1802387),(1173,131951194325124),(1174,306291020768355467637944521104749826048029),(1175,115457110523964),(1176,17614360195764021198591594200123359236),(1177,14899929238),(1178,1121523310607253636),(1179,7583793169),(1180,4612100382582011830297),(1182,62128917299273),(1184,8389001245),(1185,34088551882790),(1186,140754468847838),(1187,1459226207484157956),(1188,1139514621721690274),(1189,508960089106333764),(1190,32989040255012),(1191,563012082606768164),(1192,101167352160420),(1193,101167217918013),(1194,9335178530957926088861),(1195,139104060407996),(1196,8855464076159572877366),(1197,8855400994427634491478),(1198,62128917282889),(1199,138000387637410),(1200,8389042224),(1201,68727664943149),(1202,5838675976),(1203,10133643272),(1205,8855464086055177527368),(1206,123709488251015),(1207,846777897297813668),(1208,53332488560657),(1209,56628540219439),(1210,4612194984565687418948),(1211,851279847053607069),(1212,563012082607030332),(1213,141303955292272),(1214,101167217918125),(1215,1153060608935534749),(1216,1679539),(1217,756683907134595081),(1218,83019436843078),(1219,14966071388),(1220,40135865606151),(1221,140754468847806),(1222,29138735923205),(1223,463926293533237255),(1224,62128917159965),(1225,1013431426019295304),(1226,8191322731717166416004),(1227,9194119190),(1228,1139547607204798626),(1229,563000534983155732),(1231,4612122900580148682777),(1232,1153052361591742654),(1233,29138736037907),(1234,15369732229),(1235,2150116177182228783602249391816713),(1236,623997647643545812428932948124),(1237,137454121574547),(1239,7674552683927042113669),(1240,4868332964281059952614886513688712),(1241,136904298651829),(1242,450608),(1243,7583752209),(1244,3691421734),(1246,7895967656007152246870),(1248,10847149439983603335174),(1249,62126568210449),(1250,136901614051380),(1252,1761476),(1253,14499438108649850052614),(1254,64684541936387269961474200),(1255,60480052420678),(1256,495452589698629654),(1257,508946894765039624),(1258,117657945956485),(1260,138555177050236),(1261,1843419),(1262,1121520017173348512),(1263,14430027926),(1264,60480052568102),(1265,896317493198864519),(1266,56630419439654),(1267,569516195697485668369336287366),(1268,67627347927110),(1269,123708548292741),(1270,9445818456958974943392),(1272,15369691269),(1273,1040455769877504071),(1275,14093983877),(1276,1605725),(1278,508946894630821896),(1279,8523251547150365376687),(1280,68725987008541),(1281,9445858970105576833046),(1283,8855401035659521876039),(1284,1121523315909517495),(1285,152464945569180218110223820248575415361554),(1286,463918595878494230),(1287,495452589698654246),(1290,2292179711394285029385142635282476),(1291,1076461478293684399),(1292,279806488991789446951831265309),(1293,118209580007448),(1294,9482639885311252045960),(1295,9445858922276820926486),(1296,56631627399206),(1297,463926292795432998),(1298,16980386002),(1299,140753461821619),(1301,1135007172124975158),(1302,1010196855158174859230102298690),(1303,140754267390015),(1304,125355601207437),(1305,68725987065885),(1306,51682885550105),(1307,945865885528555701),(1308,262470492037476336092465086468),(1309,900821092691943571),(1310,6789226075725002719382),(1311,3557163037),(1313,563012082606874641),(1314,125908847091845),(1315,8486403092793753395252),(1316,1153060607727452342),(1317,1139528365549494324),(1318,14942340133497879494722),(1319,1080963973643952181),(1320,139104328884425),(1321,7583809553),(1322,2150190464163867563800249042944044),(1324,98966516506685),(1325,522466313918402277334697787524),(1326,255045269985431162929767718921),(1327,1013411082101039257),(1328,120957151789188),(1329,109963377180735),(1330,633901773896658357116427010258),(1331,824251101054427268),(1332,8389058589),(1333,6752319063033396625460),(1334,3691421725),(1336,9150666055327424430270),(1337,563009333827960868),(1338,508960089106317320),(1339,62128917282893),(1340,140754468716734),(1341,139104932520089),(1342,123314603042287727034376258),(1344,6510313563),(1345,9335174029561080299694),(1346,6510313559),(1347,139104194666718),(1348,47832917008403),(1349,34088551653395),(1350,9150589481488167305336),(1352,139104932405401),(1353,3691192328),(1354,1153060609606656188),(1355,118211594543305),(1356,47833453633555),(1357,463918595274121235),(1359,1794211),(1360,563012082607079492),(1361,138553766846531),(1362,16912310332),(1363,68916889231292180689322141),(1364,8389484636),(1365,68725651243067),(1366,9150431836806961201304),(1367,68725986926665),(1368,9445196884334564794393),(1369,10939768893),(1370,139104396099806),(1371,15089733919008555704326),(1372,139104395968702),(1373,56629546868774),(1374,30239858483222),(1375,8389361709),(1376,1765472634030112814),(1377,8389361723),(1379,56631425687559),(1380,17614360282423148789742580149585592324),(1381,59380540940324),(1382,463924644064911433),(1383,56631426293839),(1384,454903699236659205),(1385,59380540940356),(1386,168797668150216573936684183442075429158916),(1387,51680335224854),(1388,18610672720312785016853349397329739785),(1389,56631627014151),(1390,14765711556),(1392,1548350),(1393,279806488733480985624857452573),(1394,495452590436966473),(1395,14765711429),(1396,1035913684591624247),(1398,51133398310982),(1399,108312969494662),(1400,1024059),(1401,436889300592959505),(1402,76171551124778208997392574),(1403,515044718053547161499015979150),(1404,130856783429755),(1405,51132458672198),(1406,6014296167251048366201),(1407,68723033915428),(1408,136901480063140),(1410,10939768894),(1411,995374690807808016),(1412,139104395952316),(1413,14647043593583743647762),(1414,2271899778577775274351287710793772),(1415,139104932864184),(1416,981902380337037398),(1417,515045322516465967765447049350),(1418,47833654960135),(1419,53332622827593),(1420,9334786668309637005398),(1421,13422428227),(1422,8389091383),(1423,115453620437000),(1425,139104194666711),(1426,56631627382820),(1427,1139547059999326328),(1428,16712081592),(1429,125358420066436),(1430,495452590638293065),(1431,56628540227631),(1432,463922444504342535),(1433,14765301893),(1434,68723168157732),(1435,8412697195593711812805),(1436,1026940575902449864),(1437,139104932954300),(1438,14966071376),(1440,3911007015290383048726),(1441,16979878009),(1442,53332622778385),(1444,51682885181459),(1445,138001058799780),(1448,77379738971042148947386528),(1449,8389115933),(1450,14430052485),(1451,121509860581509),(1452,277330609134629154882717171756),(1453,15436906723),(1454,62129655521297),(1455,2150190464163867563800249177227322),(1457,981897982155882520),(1458,8117490733720645378193),(1459,37782842978067640652152880),(1460,140754199961781),(1461,6789217068525882196125),(1463,3691372566),(1464,1761373),(1465,4026900497),(1466,1026906485336866871),(1467,6510215247),(1468,2292174748450272631195334898532358),(1469,1153054010859167904),(1470,105007051874326),(1471,10133889074),(1472,1013431975908974737),(1473,1153060607727730850),(1474,563005485335814217),(1475,3691397145),(1476,1067478469435760772),(1477,144296838723706290810476723457673614475268),(1478,16711950520),(1481,16980385988),(1482,8449572669342420099205),(1483,136901546704992),(1484,563012082606833717),(1486,16980582584),(1487,563012082607030325),(1488,130298906689604),(1489,999917328870596761),(1490,828750302635237509),(1492,9445804944508811927703),(1493,6510207049),(1494,62128917282833),(1496,3557138452),(1497,62569327548887949571621000),(1498,108313439436965),(1499,1139543211775852706),(1500,9335178527112722612397),(1501,8302016732799110881332),(1504,6510272592),(1505,1080995317645303982),(1506,97314363261036),(1507,17614177713508382658974751463701684228),(1508,563012082741321796),(1509,77379443638467942919012514),(1511,508946894630887441),(1513,118210789040263),(1514,68725987041367),(1515,563012082338472009),(1516,1139548152262303761),(1518,1126026915805282482),(1519,98966516506686),(1520,887312493034512518),(1521,29139004497942),(1522,15369691337),(1523,123709488029849),(1525,1013429776953188487),(1526,9445818456959444811977),(1527,14765596805),(1528,62128917127235),(1529,138003609215111),(1530,9445872507299181199522),(1531,423386197889835030),(1533,118211594543254),(1534,1031427680908943513),(1536,8389115957),(1537,77380144857966262831538351),(1538,75321446023236),(1540,1153054010859184318),(1541,68727060275217),(1542,4219246330294658315468693994274948),(1543,15369576595),(1545,127008023134415),(1546,15369650377),(1547,136904298405940),(1548,1139548160517439645),(1549,3911160138226731360260),(1550,139104328909025),(1551,3691421721),(1553,139104932839614),(1555,77380587633858430155210914),(1557,122060220809351),(1558,1080994217999245484),(1559,563000534513369133),(1560,131957436235919),(1561,1035949974515990728),(1562,1126024165750661267),(1563,62128917241929),(1564,1324087980348203017),(1566,8781650082668976988326),(1567,77379554481049320330674244),(1570,139102650998985),(1571,16980304029),(1572,108308271325257),(1573,139103724904655),(1574,103366241173673),(1575,33551602663459632861003820),(1577,122060489285767),(1578,16980386007),(1579,140754199945369),(1580,900776556631875651),(1581,14831853648),(1582,968342646945521717),(1583,83017289097266),(1584,116010826244260),(1585,30240126738437),(1586,77378262682007271071334422),(1588,8486502193434623328456),(1589,10847149437785721061430),(1591,131957302001805),(1592,92367299223639),(1593,1153045214430617760),(1594,47832447107091),(1595,463918595744276548),(1596,463924093772177430),(1597,563009333559263261),(1599,563012082741321764),(1600,14647043593583743614985),(1601,563012082606833700),(1602,69823804902881143901438114),(1603,32038969473756370248589316),(1604,139104932970718),(1605,279805279438672425981776543748),(1606,6107619353),(1607,30830486416546749686530052),(1608,6510329933),(1609,30830043577577798159613956),(1610,1787965337627713540),(1611,213862125658156),(1616,14462706751190205644806),(1617,21763099804354644795244548),(1618,247607957346947703477347958790),(1619,32038674285319895036256262),(1621,1008926177124515936),(1622,262470492037476332790507159556),(1623,277331515939669825596911108140),(1624,1062975420302393508),(1625,103915929854108),(1626,55528894382125),(1629,75262642858011976906588310),(1630,1031424932129742981),(1631,9224444015624163000482),(1632,945865885528531122),(1633,51682885648409),(1634,17614238568165740544017971682778382365),(1638,680100174420918345),(1641,1842034377115516977),(1642,32040297616812779986280454),(1643,1819512527802261548),(1645,968375085223272584),(1646,100617461989529),(1647,10847149437785721086006),(1651,981897982156111924),(1652,12013199415),(1654,68723637919792),(1655,1842030525804879918),(1659,119860593524904),(1661,140754199961753),(1664,563017031214735413),(1665,1035941177416278159),(1666,463922444504735795),(1668,761925),(1673,15089828501747556081668),(1674,68726724976693),(1675,1153060607727411379),(1677,19949194611137382822518790),(1678,62129789599789),(1679,10847149439983603335191),(1680,67623992074276),(1681,247607957420766206619247853574),(1682,68727060545581),(1683,1819512527668027438),(1684,92369446740029),(1685,563000534983155748),(1692,262470492037476332793527386156),(1693,1085469776657326242),(1694,47832312815641),(1698,141302344679536),(1699,9335178527112722489501),(1703,7583752239),(1704,62125963976721),(1709,10884056434532395089986),(1718,9335174029560946065580),(1719,9335137972723360481437),(1720,463924093772226582),(1724,1117016417612955768),(1725,1121528260959535200),(1728,391853301433532423),(1729,53332421566493),(1730,60150848751903525773131908),(1736,262474421489161483201370275844),(1739,436889300727111688),(1740,140754199961769),(1743,51683154124822),(1746,139100570427549),(1747,140754199847065),(1749,9445872508401847091374),(1750,9445872513899338244253),(1752,860291444757594268),(1754,1819516378978697269),(1758,1130507972356915350),(1759,2150175606163202355626892318523396),(1764,47830433693715),(1766,139103053660328),(1769,47832447229977),(1770,30831113605845255811284996),(1772,56630687899703),(1773,9335092956518296076445),(1774,1819512527667970077),(1776,1026935627428962436),(1778,92368641335345),(1779,125908712800453),(1780,122406174444905658178387972),(1782,123160269340877),(1784,1747451636101980164),(1786,139104932913377),(1788,1783487581959716913),(1789,217710886469692),(1791,75566055071188231870718099),(1793,60453005987427042703351833),(1794,3691421718),(1795,454892702778236933),(1797,463924093772177433),(1798,74961886858866202663002137),(1803,5192923331761425220963174599852246),(1805,1116992771199869015),(1806,9150485859658302169097),(1811,1008889885857603637),(1813,8264843959346145959961),(1815,47833654960145),(1816,3800421132488084480025),(1821,9445746397716005118153),(1827,53331481927709),(1829,1548343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17941adcaf1194d 0x2b1c4b18ae50aca 0x22a445b861d0c42 0x2014404835106ea) (w 0x200c3fe80b90536 0x21c525880d007e 0xd46076880b019e 0x3bc5a9832302cd)) (q (w 0x22a445b87850c42 0x1bbc2d0817706ea 0xfc401816b06a2 0x20343fe80bf0172) (w 0x202c06780871496 0x1e8452d40b981da 0xa6c3d387d9121a 0x3bc05fc0b908d6))) (q (q (w 0x119c3fe845f0912 0x9341d840cf8172 0x2fa0b3cbef06ca 0x291c05b816714d6) (w 0xfc3d380cf06de 0x2e423387fd08d6 0x184402b841e817f 0xd8429787b319ce)) (q (w 0x23741d8847306ca 0xc42067c46908d6 0x2fac1d8835506c6 0x12241bd836f08d2) (w 0x28343fd848709e6 0x119c3fe8a4b01de 0xfc40180b908be 0x24b20b3c0ed1016)))) (q (q (q (w 0xec43c28a59049a 0x59c3d9836513d6 0x13cc23580cf1012 0x1fec244836f090e) (w 0x292c40680ef141a 0x2e422f84670ffa 0xfc076880b1006 0x2fc3b180ef132e)) (q (w 0x22416a89e6819f 0xb5448e4089801a 0x2243d9807d00a6 0x11ac01f80ed0f4e) (w 0x22606780bf0172 0xd8c67381890b39 0x36141d8847306c2 0xfc31987a705aa))) (q (q (w 0x2fac04480ed017e 0x2e4234846b0f66 0x16441aa831082cf 0xdbc1bd84f30762) (w 0x59c07d8489090e 0x11ac22f87b317d6 0x200c3fe876308d2 0x2e42338a4b007e)) (q (w 0x224076880b017e 0xae40eb82b28113 0x2244f58bdf0646 0x119c525880d0c66) (w 0x3b440580bf0172 0x3ec5064089819e 0x1d8c22f80890ff6 0x119c01f88030ffa))))) (q (q (q (q (w 0x22a2044c0bf0172 0x117c01f880309f6 0x1ffc05c84670ffa 0x27e454240bf8112) (w 0xd8c5af8800819f 0x33c64884bb06aa 0x22ac27d8af1150a 0x2243ff80bf0ff6)) (q (w 0x119c3fe8a4b101a 0x1fdc40280b908be 0xfc40180ed1016 0x3ec5a481e0807f) (w 0x1a7a044c4fb11b2 0x7dc40440b98652 0x1ffc01f8252817f 0x33c13187fc819f))) (q (q (w 0x1fec4ae80be82cf 0x13cc3ff87a70006 0x33c3fe8b7102ce 0x3e455e8b668007) (w 0x13dc3ff40bf91ee 0x201421680bf02ce 0x147c1ff87f50fee 0x203455f8ac302ce)) (q (w 0x1ff45b887630006 0x2fe01f87ff019e 0x353c40086df1459 0x2fc3fd860d17ca) (w 0xc4068ac3157e 0x1fdc4028b710a3e 0xfc06787fd0fea 0x33c3fe80870ffe)))) (q (q (q (w 0xd72043c6ef0007 0x22e44068a4b05b2 0x3b4405808702ee 0x21e001803f0fea) (w 0x3b44058b231495 0x3e433840bf8006 0xdbc06b40cf914e 0x1f642c5880111be)) (q (w 0x200c00185090bc2 0x200c2ea87fa82cf 0x165c01f87fd0fea 0x21c3b1816702d7) (w 0x5ac3b141678fb2 0x1952043c7d9010e 0x237430c85b716e2 0x18f432586491a76))) (q (q (w 0x203404385090cea 0x1e9c3448167017e 0x1f642bf87d90006 0x24a40bb809e810f) (w 0x2eec39f8c0b0f0a 0x292c40680030f7a 0x3b440580871012 0x1ef4673409f849a)) (q (w 0x230c3fd844d0882 0x1d8c3fe81010006 0x27e01f87f5013e 0x27c39f87bd1775) (w 0x2e0445c409f8006 0x292c406803f0fea 0x3b4405809f0006 0x27c27983d0813f)))))) (q (q (q (q (q (w 0x27e3fe803f0fea 0x202401f89b70fe9 0x27e04f873f010e 0x3b61958d25087d) (w 0x3b20b3c3cb0949 0xfc3fa87f7100a 0x27c50d80871012 0xcec181843e810f)) (q (w 0xfc3fa87f7100a 0x7f419187851436 0xc04f8087101a 0x7f405f824111c6) (w 0xc3d38087101a 0x3bc384403f813e 0xe001809f007e 0x340a01fc27307ed))) (q (q (w 0x13a45884087882e 0x142c588409f8952 0x3cc5c540bf8a0a 0x3ce0158a3881db) (w 0x2c320b5c2bd0cbd 0x213a0ebc8f70496 0x25c06141e1805e 0x7f62878a8c83ef)) (q (w 0x9061d289f30c11 0xa126c4dd0381 0x315c00142538f52 0xb56286816684c7) (w 0x1924286814b11f9 0xd4617c8aaa8623 0x23ca115c50d0455 0x2f844e4435d89ba)))) (q (q (q (w 0x1140448c8e872f 0x236428e8c9107fa 0x23b409784fb17aa 0xff601788a287a3) (w 0x102608e811b1255 0xada219c3f30bbd 0xa32029c05300a2 0x13dc1df443f841e)) (q (w 0x11d6069877c88af 0x2182247c02f10c9 0xbc43144a5805e 0x149630f8650895b) (w 0x2062294c9d910f9 0x37c1d7453b973e 0xebe1df812b01ce 0x30dc40a45478c52))) (q (q (w 0x155e6c088588aa3 0x159e5f789290785 0x1f6a2d0c4510a71 0x16f64d985a38b06) (w 0x1d842e9c2c51719 0xa222efc5830b46 0x17a618085e58a4a 0x14e446181790e79)) (q (w 0x2cdc3f080fb07ca 0x1384343865d0b02 0x11dc23e87e308d2 0x160c2ba84e111fe) (w 0x1f040e646078bbe 0x155c3f1846711fe 0x1f743f589410496 0x1f822abc30b01ca))))) (q (q (q (q (w 0x1e0c2ab86098b02 0x177c2c185750fce 0x155e2de80030c0e 0x16040c28a090fc5) (w 0x168c2ba855713b2 0x155e2c187ef0b06 0x1fba2dec33113fd 0xdc41ab45df8b06)) (q (w 0x3d406f812886af 0x16e40c9843706ae 0x1c12094cb9f0976 0x37c0938c810c52) (w 0xd5e6898882824f 0x49c2dc81930256 0x2e7c5eb84bb0252 0x1f843f183130fe6))) (q (q (w 0x1fac3ee87e70ec2 0xb142ef85830aea 0x16042d182bf0006 0x4a63518882824f) (w 0x119c6098dcd08ed 0x1fca0c9c1270b06 0x64c189c7e718ba 0x177c15f8003024e)) (q (w 0x49e2ba85830b46 0x9d408285bd16d5 0xc4c00182a70f06 0x15d45ce87f30fce) (w 0x49c2ef85a30b06 0x2f0421b8608824f 0x160c09381938fc6 0x160c2ab87e50bbe)))) (q (q (q (w 0x217c023884e824f 0x49e2bd81268627 0x77a1b8cb5708ed 0x9e414b45579062) (w 0x16f618089268b47 0x177e1658c6108ed 0x31ea303c4f51b3d 0x1f0459c46098616)) (q (w 0x18462dc89748c1b 0x70232ac3711655 0x229a0e0c01316ae 0x16fc0eb466d8602) (w 0x94432d8ac30b72 0x9fe113827e83af 0x1a82338c66d024d 0x32d466b810f0052))) (q (q (w 0xa9463a82870512 0x9ac14d80a31286 0x1a5608b892a821f 0x2682358c5830ec1) (w 0xcac09346b58be6 0x1b065d289008d7b 0x1fba377c5830fc9 0x242a390c5830af6)) (q (w 0x1243d646958d2a 0xa8c14382890496 0x28c19c8d251286 0x1904180826b0536) (w 0x15d43f587e71a02 0x49c3438c570006 0x1af46fa85290e42 0x190635886ef0b06))))))) (q (q (q (q (q (q (w 0x5021cbc3970005 0xdc058845b0392 0x27dc3e88267001a 0x24041f68c130caa) (w 0x160c47f8467146e 0x99e2ba86410a26 0x1a5634a81131215 0x253a1ebc46907ad)) (q (w 0x1af62dc864f0a92 0x1f8a360c2cb0d81 0x64c32047218b06 0x5d436041938b06) (w 0x280421c879b0eaa 0xc2c0885b1782 0x1ac432085830cda 0x15ec0c981270e42))) (q (q (w 0x190660080028327 0xb2c2c082671391 0x49c195864084cf 0x193413381928597) (w 0x15ec2c187610596 0x15d42c187e68327 0xb2e3178b2a84cf 0x1fca320cc130ca9)) (q (w 0x32120c9c5830326 0x127438041cb8396 0x19fc5c146558a3a 0x135c6098b368d63) (w 0x119c4e488ff0aa6 0x154e0c982670a86 0x150c360c1850fc5 0x154c0c982670b06)))) (q (q (q (w 0x99e276878e8327 0x64a2a9c11f17f5 0x2fac24041938b02 0x1ba2240c44d0882) (w 0x34a43f946e98026 0xe54209821e8e7f 0x2ccc315846718c2 0xe56494893508ee)) (q (w 0x19dc2b8823d039d 0xda431c80130be6 0x18bc234847d18c2 0xa6c23b8b330c56) (w 0x24d41ca8583024e 0x3459541cf9252 0xe562ba81cf047b 0x25dc18a830f0395))) (q (q (w 0x7d40a941cb802e 0x72c0b18297176a 0x24a423e836d07e2 0xa9c3f94153801a) (w 0x72e3f387ef0f06 0x119c37781530d82 0x160c1ca863308d2 0xb2c2ba857b039e)) (q (w 0x54e0e7800d0aea 0x73c1c986970fc5 0x160c22f815306de 0x54e23b8193024e) (w 0x73e0a9865d08ed 0xa9e2ba87c70e41 0x15d42978de108f9 0xa9a165c1530d0e))))) (q (q (q (q (w 0x13cc093819306ee 0x93459b42a78596 0xa9c23b846908fa 0x16042ba8153039e) (w 0x2ccc63041538006 0x85c05041cf88ee 0x19d2060c0c70182 0xa6c32e86b51352)) (q (w 0x138428585f3024e 0x1f2a10bc68709be 0x1f5410b82a78032 0x1374268857b0aea) (w 0x72e0e587e4842f 0x119c5fd823d023d 0x135c27487e3054e 0x4943ea81cb030a))) (q (q (w 0xa6c2c18193042e 0x54c2bd8575024e 0x1f920e5c0030b02 0x11cc60987e30a46) (w 0x15d43ea82a7024e 0x1364275857b0b06 0x2a143f2423d842e 0x160c11e89c90fc6)) (q (w 0x330210bc4b9042e 0x8f633a88bb0c5a 0xc0a982170395 0x7415341538b02) (w 0x85e0bc85a08397 0x3202153c0190dd1 0x12a40e542cb81ba 0x191433f87b90cd2)))) (q (q (q (w 0xe561138cd486ef 0x11ce26d84ef0395 0xb3a277c2f319a9 0x49c14d863b0b06) (w 0x54c1408193024a 0x13a40e5457b8cfe 0x23540a945a189ae 0x258231cc193024e)) (q (w 0x11340e5465d84aa 0x1ad66ea8486889b 0x3c006855306e1 0x64c09281270536) (w 0x1604595455388ce 0x1e7c2ba855308ce 0x54c31c86710af6 0x272c65045538e42))) (q (q (w 0x28c097812b00ce 0x1574080826b0536 0x54c09381930aa6 0x49c2c187e0824f) (w 0x1b5c6f841278b02 0x31cc28281ca82a7 0x36620c9c2170a66 0x380c00145538d0e)) (q (w 0x369c31d876b0592 0x16642a988130d0e 0x19e4281867a8aeb 0x23e2281c5090d0e) (w 0x15ee31b80030592 0x14a452482df1ad9 0xc8c2bd85d11802 0x15d442785090a06)))))) (q (q (q (q (q (w 0x163c34385130aa6 0xa16fc5950b32 0xc9405c42c98592 0x1cf460587ee8173) (w 0x15d62768bee8aa7 0x365a2bdc4d708ed 0x33da2c0c73d1306 0x3c45f45838a1a)) (q (w 0x49c5a880d68c73 0x49c28281668ce3 0x1b5e6f38adc8d83 0x10544a246e98b42) (w 0x1f9a377c50f1162 0x2af4333472192f2 0x2d2407d83d08ccf 0x136454b8cf687a3))) (q (q (w 0xa3a1c46709d6 0x18ac23c47638526 0x1ac073812c8f0b 0x14e428581cc825b) (w 0x1f7c36e45398a6e 0x33dc28285328f43 0x2dec29c8447039a 0x14e607c88c28a67)) (q (w 0xcec19f82451bb9 0x4ac56b80a8848b 0x1ac0338c81192a 0x145457383a48153) (w 0xac64a47a78972 0x2a41d38131025e 0x1c145b386b70f4e 0x55457d8701077e)))) (q (q (q (w 0x2dc446c87e28153 0x28c406146b786de 0x1f6c55680910062 0x89406780030162) (w 0x91c19a82f10602 0x2afc5b3828f11ee 0x17ac55a87f31586 0x13dc3f1838f0726)) (q (w 0x108c21684f3150a 0x147c28c87ef0842 0x49c2c086b712ba 0xdbc09287eb0fba) (w 0x10b405e40318736 0x1e0c054895d0a3e 0x2cc01887e903be 0x23643f18bab0b02))) (q (q (w 0x2463ee87eb06de 0x13b44ae8bb70fdd 0x160405987a30152 0x1f8c3ee87eb1756) (w 0x1fba058c36f11b2 0x2ae447b80bd84a2 0x377419183270682 0x1e0c7238703048a)) (q (w 0x13dc04887f30162 0xc43f4834909e6 0x1f743f5836f1756 0x2edc2a785828063) (w 0x242058c7a305b2 0x12e405887f30976 0x1f8c49e85190fde 0xc6018836f11b2))))) (q (q (q (q (w 0x292048c4fb07a1 0x58430c80c30b0e 0x2a5c0f78cf6814b 0x229a0b0c1e908ce) (w 0x23fc27082458e7e 0x33a147c467144a 0x17543f440cf8656 0x20a44724581824e)) (q (w 0x18ec16287db0c6e 0x17bc60186768b07 0x141e28380028bdf 0x1f6a30cc4b91335) (w 0x161c0da46b7914e 0xafc13a865f13aa 0x10dc3f785230fb6 0x14743c189150fc2))) (q (q (w 0x1f8c09280031466 0x7bc3f187f309f6 0x1f440e886b68e07 0x2ed423e84eb0436) (w 0xa4c14a897d12a6 0x1c0c3b088e51302 0x74600181270c6e 0x1c1432c8c810551)) (q (w 0x1f74314848b0f02 0x2a6c1ba83d50fd6 0x344c640898c8437 0x1fac3ee83bf0e0a) (w 0x108c241429387aa 0xc0410d82931156 0x1fa448a87e11536 0x13e458b421b824e)))) (q (q (q (w 0x1e0c5ea821a8527 0x266a10dc301133e 0x1f6a154c301098a 0x2a8445387ef04ba) (w 0xd541b387e70a7a 0xaa43c184eb08fa 0x1d8418081270fd2 0x334457425d8436)) (q (w 0x1f8401e83750d72 0x5540e089150e26 0xf141e081270fd2 0x12220e0c0d908d6) (w 0x3846df837f0082 0x117c0e08783098a 0x1f7412e802301b2 0x49c3f483d50fd6))) (q (q (w 0xd5445940e18436 0x13ac48a847d0fc2 0x49c3f48a010f06 0x1fcc0e887e301c2) (w 0x16fc32d40e183de 0x8ac61a87128383 0x2d6c67b838d0c92 0x2f9454b836502c2)) (q (w 0x143463441d188ce 0x25743f7421b8796 0x1f1c2c3822b8fc2 0x294325867484bb) (w 0x1e8c11584b50d0a 0x105c20a80ef09ca 0x119c458825d0066 0x86c67b818b0a1e)))))))) (q (q (q (q (q (q (q (w 0x7443f088ff0972 0x29609380e11392 0x1fbc001868518ad 0x1f6c39e8a430cda) (w 0x2943b08119135e 0x105c12e836b0fce 0xb4c0c588b109ca 0x7443f0821b19ee)) (q (w 0x38428981270fe6 0x23fc25c89c908ce 0x38613c8002814b 0x18cc0dac5590369) (w 0x177c0e7847708fa 0x746001863711ca 0x11f40e781b518c1 0x23aa0dac4770c66))) (q (q (w 0x12ec28c422b858a 0x1f6c15f81b484bb 0xc54284b90a46 0x13046c8848a836b) (w 0x97409387e90fd6 0x2a1409580e701be 0x167a13cc4fb01f6 0x1c4c3428bef134a)) (q (w 0x11ac3ed822b19f6 0x12e423b88a70c66 0xc0413c8761150a 0xea20dac127036a) (w 0x1f8a115c3751306 0x6d63f980a5036a 0x2ec213cc02f1139 0x81469042a981ca)))) (q (q (q (w 0xbf410883410ca2 0xc5618a8002857f 0xa0d5c1ab0005 0xa44001419f833e) (w 0xa5614a80028523 0xa14bc2970005 0xb1c00142998532 0x6960d28002858f)) (q (w 0xa15dc2bb0005 0x9d400142bd857a 0xc76140831c84eb 0xa13bc2770005) (w 0x69c001430f861e 0x6c60d88002834f 0xb42167c281059d 0xa040d942d18502))) (q (q (w 0xc6618c80028367 0xa18bc3170005 0x25dc001437f92de 0xf56140878a871b) (w 0xa241c97d0005 0x74c00144899292 0x1566556800283a7 0xa2dfcb6b0005)) (q (w 0x2ff400145df9332 0x1ade5f080028c53 0xa259c4b30005 0x2c0400146b992a2) (w 0x12c625880028e07 0xa3c5c9050005 0x32f400147a79476 0x1eb61408cb28f53))))) (q (q (q (q (w 0xa3d9c8690005 0x369400147bd9a2e 0x1f2e45680028f8f 0xa3e6c2811b61) (w 0xa0421a47d1989a 0x2360468002886b 0xa3ecc9530005 0xa040db47f596d2)) (q (w 0x11e1408046836f 0xa323c6470005 0x23ec00147f7946e 0x1fee4d980028ff3) (w 0xd232fc65f0005 0xa0445c40358502 0x4ce09980028ffb 0xa069c0d30005))) (q (q (w 0x318400147ff9696 0x200e66e80029003 0xa23ac4750005 0x168c001416b82d6) (w 0xa0614083128b47 0xa0e7c1cf0005 0x13ac0e54003847a 0x1f0c4ec423d89b2)) (q (w 0xc4c52888a48627 0x20262c887f0900b 0xc1c35e480b8b1a 0x202c44388a10f3a) (w 0x24dc3ab480d900a 0x35e427080d1107b 0x2b2c44840d186ba 0x1f442ce48698be6)))) (q (q (q (w 0x21a420f80590ae2 0x6414b8389032a 0xf5c319862f0902 0xc0449484770ace) (w 0x203427080d105e2 0x16e41ae8d79020a 0x2014450880b110e 0x192c13b863480b3)) (q (w 0xec403b892a81a3 0x1de45d84150106 0x14da2b3cc0b0e99 0x38ec270844102fa) (w 0xd7436081cb0a16 0x2f243f3459d8d0e 0x1f461aa87ef0fd2 0x1f4423c846b00ed))) (q (q (w 0x72c28584410b3a 0x49c34382df0d82 0xe6c1ae880b00b2 0x11042264059900a) (w 0x9dc187829680ef 0xc3e257814e85bf 0xec23c81831961 0x70626081c08307)) (q (w 0x3722220c467152d 0x864589444d81ba 0x110400e421983e2 0x12be47f84dd09a2) (w 0x7e4009834f05b9 0x137425784410032 0x12be23388ff09a2 0x19d22cec20b1231)))))) (q (q (q (q (q (w 0x2982360c6490a1a 0x4d40ae45a58b4a 0xe414c82df17f6 0x27245958b39006e) (w 0x21ba0aec3d708ce 0x99e18082ff04ce 0x196432883e10b8d 0x48c59542df8602)) (q (w 0x171c31985068b8f 0x163c4de8863027a 0x16542cc886b0f4e 0x21b4166812710ca) (w 0x1af443145078536 0x21b42ca858f10d6 0x141e28385c78602 0x141c4368a9110dd))) (q (q (w 0x171c5ce886e8a0f 0x8e22e3c86d059a 0x23041e583c508b6 0x5d4007800d012e) (w 0x74c2b7865e801f 0xb3428388150b8e 0x17720e9c7e310da 0x392c40a45078cc6)) (q (w 0x12ce3f184b30c52 0x3061e084490181 0xb4609182d10279 0x6bc2ad82230075) (w 0xec65f82d08077 0xe24209834f0c5e 0xd8c1d8858d082a 0x119c60780b70b22)))) (q (q (q (w 0xa5a0d7c56d0c56 0x6bc0d8808d0a0e 0xe241a7814d0076 0xec431786330782) (w 0x303c2b680b70b12 0x13e42ab403b86c6 0x1f9439f87830a32 0x13ac27480d30fc6)) (q (w 0x140a6835d0972 0x11a41538591024a 0x23660784670076 0x156c0d982130391) (w 0x13ac26e83f30272 0xe6402d805f172a 0xd8c1d8857708ce 0x23401a856d016e))) (q (q (w 0x303c234803b054e 0xd60a685910c5e 0x228c3ac843d10f9 0x12f4662403b90de) (w 0x1a4c01787e280b7 0x103c20687f10cea 0xf9c2c682a70886 0xd42408591029a)) (q (w 0x15b4315846908ce 0xc044cd4035981e 0xd601a8c1480bf 0x1862046c4df0949) (w 0x205205bc30b01ca 0xa9a0d7c0fb01f2 0x21ea0d8c46b08d2 0x13ec43641b38a46))))) (q (q (q (q (w 0x19642fe89e88393 0x323404442138cb6 0xdec4e784848113 0x4a2111c4f90bc6) (w 0x177a094cb3111da 0x1e8c61183230b92 0x176a153c02f0fe2 0x2cec3dc85d10b1a)) (q (w 0x30dc17887e11846 0x1fc415387db114e 0x330a153c5fb005e 0x82e10586570c3a) (w 0x8c41058af10db9 0xc1c19d8b150452 0x2d243ee87eb1282 0x109c05d420b98e2))) (q (q (w 0x10c41d540a7814e 0x2ee3f0806906b2 0x118431f84bf094d 0x29c05d88f7028a) (w 0x1b641a980690126 0x1cf4114824f15e2 0x14cc0bd83410676 0xc1c51987e50d12)) (q (w 0x1fac638820b0ec2 0x1a63c187e10fba 0x24e1478be70fb5 0x2afc0978229134d) (w 0x12e45618b531282 0x1f743f580dd08ee 0x12bc3f080930ec2 0x29e2338a250fe6)))) (q (q (q (w 0x29c3c18b810969 0x1f84077812b088e 0x24e0498761095e 0x24c053c1cd11fd) (w 0x75a049c7090a12 0x1cfc4a086590c7e 0x1e0c3f987dd0fd6 0x11dc25c84e10177)) (q (w 0xfec04987ef144a 0xaf2049c467014e 0x1f8c638812312c2 0x31c0a082470126) (w 0x5ec22481390182 0x299c12287da814f 0x91c0fa8af68183 0xbfc06d8341029e))) (q (q (w 0x9143ed890d04fa 0x4ec3c183cb0782 0x1fc1e4846b0182 0xbc3d180a700e6) (w 0x5ec22480930fc6 0x7d41778cbe80e7 0x11ac13e80db029e 0xf2c3d183c90182)) (q (w 0x1f8c01782450fb6 0xbfc57c8658814f 0x4e40a082ab121a 0x9143ed80a700fe) (w 0x107405685310972 0xbc3c180730836 0x112404987e318e2 0x142c5c0407382f6))))))) (q (q (q (q (q (q (w 0x1ce224807300ff 0x19203fc44900fd 0x1fac39f80bb157e 0x29e3c182fb0fba) (w 0x8a447b81890179 0x2d4c57884b9098e 0x38c06e80a71282 0x1f743f581d5191a)) (q (w 0x1fc3c183fb005e 0x1f8c63880730ec2 0x1a2460440738126 0xcec3f7832300ff) (w 0xbc3c1873f1816 0x1cf404987e318e2 0xd8c3f040a780e6 0xd546418bcf0fce))) (q (q (w 0xbc42ac847d032a 0x18dc3b0893712c2 0x17453040bb98e2 0x269429f891b0482) (w 0x31dc3f380630fd2 0x182c3f085b913fa 0xd54298842100ee 0x379405d81f302ee)) (q (w 0x138428581890fde 0x1e8c039873d014e 0xf2c04987e318e2 0x1fa41ba812080e7) (w 0x113c67b81b102be 0x1f8c03981cd0842 0x38bc39e40a78126 0x1a40bb81790ec2)))) (q (q (q (w 0x1f84053852f09e6 0x1cc0e680930fc6 0x33da034c6890a66 0x1a4422850506ba) (w 0x11da034c073039a 0x7341ae80a78362 0xf9405340bb80e6 0x29e03981cd08fa)) (q (w 0x259458a8b991a35 0x14146f387e703aa 0x1cf45c084f31692 0x1f7423e8355179e) (w 0x1a43f78073039a 0x1f8c05d87e118e2 0x2f60aa80a70126 0x1f9c0b282f10d79))) (q (q (w 0x14140e58de707e2 0x1d840f981770a62 0x1fbc03981cd017a 0x24c3f18c7100d2) (w 0x3042d240bd814e 0x14c428281cb049a 0x1cc0e687a302f6 0x302c39e802f014e)) (q (w 0x1f8c63880bd0f06 0x1ce03487ef0126 0x7544b282cb118d 0x1d844a08b5304a2) (w 0x1f8405e878300e6 0x1fac03487ef0176 0x24c3f18c710fba 0x13e414983d080d3))))) (q (q (q (q (w 0x1a43f28c710fd6 0x24e02286a280e7 0x3ec24588ed025e 0x146464884bb077e) (w 0x31c43ee87eb1692 0x13ec03980690fca 0x28f2039c0690fca 0x243413a87a30906)) (q (w 0x29e3ed80730ec2 0x13ec28c87c9090d 0x3bc53387a90fce 0x1f6c4018195014e) (w 0x1a43f280730ec2 0x1ce03487e50a46 0x23dc215842904ad 0x2bc464b82290dc2))) (q (q (w 0x258419d8c9104ba 0x13ec1808bc1057e 0x1f9463887dd0fd6 0x33da039c07300d2) (w 0x2e8c287850d01b2 0x119c19d832b0fb6 0x1c2a053c0730fc6 0xc0432886591756)) (q (w 0x2ee11486df07ea 0x37c3f48ac90339 0x2bfc1448af501ce 0x1b1c05d861f0c7a) (w 0x1fac1fa86d909e6 0xc8c32686370fba 0x300418083410452 0x1f9a05dc7e5057e)))) (q (q (q (w 0x23b460a80cb1592 0x30ac3f480ef0e26 0x1fac3868b551266 0x1cc3f184670fba) (w 0x9242158256817b 0x97428e8c9114fa 0x1b843f080bd09e6 0x2bc434f86df0176)) (q (w 0x30041a08229057e 0x1fac18080a70ec2 0x29e03487e50fba 0x2ee15e81190cbd) (w 0x234c1958ae102b9 0x45c089871306d6 0x1cc3f189c908ce 0x33dc05d87db17f6))) (q (q (w 0x1f8c23380d907ae 0x1f6a05dc0a700e6 0x187c176849316fe 0x1cfc16986590952) (w 0x1dfc47f864d0176 0x1cc3f1846700d2 0x2f62758b648177 0x30603988ff0fc5)) (q (w 0x1f8408e80310931 0xc5448b8af481c7 0x2bbc522855916b6 0x37fc32380e3079e) (w 0xf2c1e286490a1a 0x1a43f286370f46 0x1f8c56e876108ce 0xab402540e380e6)))))) (q (q (q (q (q (w 0xd0448b80af0bee 0xbc418a838d0932 0x33dc2ac82950062 0x18dc3d183690072) (w 0x1a43f2876108ce 0x1f8c56e87e104ea 0x233c24c404b80e6 0x2b7423387a30096)) (q (w 0x1f9401880730fc6 0x12e3f0876100d2 0x8b407b89e10709 0x1bec36f812f044e) (w 0xefc3f383a10f9e 0x12ec0548b670e0a 0x1464648851d1bce 0x2eac02584f30a1e))) (q (q (w 0x1f8c56e80e315e2 0x1f6c053864d00e6 0x1f9405d8761019e 0x1f843f587dd00d2) (w 0x6ac26a404b8166 0xe342df85590556 0x46c08e80af0e26 0x17b40188499083e)) (q (w 0x33dc3f7850f0896 0x12e427584d912ba 0x119c31b87a30096 0x1f6c13a80730fc6) (w 0x2ec3b080a7019e 0x1fac3ee80690fca 0x316c3f2404b8fc2 0x1cf421c80c100d2)))) (q (q (q (w 0x1a43f287e10096 0x12c3a188fe8097 0x28ca025c0730fc6 0x18fc28f81df07fe) (w 0x1cfc053c4c50cb2 0x1f943ee804b0f06 0x1fca025c64d00d2 0x1cc3f1804b188e)) (q (w 0x2c416c8dcc8153 0x2b54624847a8163 0x3bc03580670256 0x12f427984970c26) (w 0x24f401884b90986 0x2c43f7843712ba 0x1f8c23387dd0fd6 0x1f8402587f300e6))) (q (q (w 0x1a43f280a90f06 0x1bcc17687da8063 0x24f427e84f309ee 0x1fac72380b10fde) (w 0x1fcc03987e30fba 0xc43b087e10096 0x2a43c180690fca 0x1a62bd83868063)) (q (w 0x2a647387a302c2 0x119c018804b0fe6 0x1ba2018c0730fc6 0x86c2cf804b8dde) (w 0x119c09380b10cfe 0x2a2039c0310fe2 0xa039c07308ce 0xbac2e882cf0642))))) (q (q (q (q (w 0x87c15584e1026a 0x140c47f86710dce 0xb745c686870e12 0x12bc233896d0a12) (w 0x1fc403980a50fca 0x112411540038062 0xfa403b8cf70fc2 0x1a3445e852f0842)) (q (w 0xc43f881270fd2 0x274a039c0030fc6 0x1f6a052c73d1306 0x1e0c5f187fb14d2) (w 0x1f841ba80a502f2 0xc43f881270fd2 0x1fbc00187e301f6 0x1dc29740a58fe6))) (q (q (w 0x1cc052868702ce 0x1ce01887f1024e 0x1f8421084590455 0x1cc3488bed0a5e) (w 0xc3f181270fd2 0x1f6a039c0310fe2 0x5dc3c18a6d0ba6 0x1fc4039876103a2)) (q (w 0xc43f889dd0062 0xb1433687da80e7 0xc43f88b8d182e 0x112429985528153) (w 0x1e0c34381cd0a6e 0x1fcc01887f109c2 0x1c82058c07309be 0x1d843f780a50b1a)))) (q (q (q (w 0x1fcc01887f10152 0x16043fd87da814b 0x2942c987e117c6 0x2a43b080fb0162) (w 0x13843f987830e7e 0x1fc403984b909be 0x1ce00187e30062 0x1fbc00182a70fc5)) (q (w 0x1e8c5c18dcd0bda 0x1f940da8c890cfe 0x29601887f100e6 0x2943c184ed0d61) (w 0x1e8c03987e5036a 0x1fc2039c0310fe2 0x1f0a052c0310b1a 0x2a601887f10bf6))) (q (q (w 0xfbc65184b91759 0x2444226812f11da 0x1e2c3b087830202 0xc3f187dd04c6) (w 0x49c3f4839b0bf6 0x19fc05487e50fb6 0x235a054c0310fe2 0x19fc05483ef09da)) (q (w 0xc43f885fb0fb6 0xc69e87e28153 0x29ec3b040b18f06 0x2a401887f10162) (w 0x191433f8e168163 0x1cc00180b109da 0xc43f880a50bf6 0x2a43d185df0a26))))))))) (q (q (q (q (q (q (q (q (w 0x1f92052c0310fe2 0xc43f880a50f86 0x30dc3f240a58bf6 0x17ec01887f10f86) (w 0xc3f180a50fc2 0x2942c387ee814b 0x612054c0310fe2 0x2943f780a90b26)) (q (w 0xc43f880030fc6 0xc2c187e2814b 0x1f82054c0310fe2 0x141467b835d0b02) (w 0xc3f187db0a16 0x2940da87e500e6 0x2a43b080310fe2 0x1e0c10b89828163))) (q (q (w 0x164c3f08d3d025e 0x33dc0e680b10fea 0x1f9407d850b0a0a 0xc43f880a5036a) (w 0x1d8400187e300e6 0x1642cf40038152 0x1f9405481270006 0x29401887f1036a)) (q (w 0x2a65448d228007 0x14140e68de708f9 0x1f9403980030a16 0xc43f880a5036a) (w 0x2940da87e50d0e 0x329a001c0310fe2 0xe841a44031809a 0x296212860480e7)))) (q (q (q (w 0x1262058c38b0675 0x2332059c46f0236 0x30ba024c9430092 0x2e8433540bb8c3e) (w 0x21b2060c63d0c36 0x1dea071c85d116e 0xca440341219ba6 0x3341fb88cd0d9a)) (q (w 0x2832003c26b000e 0x28c083829f08c6 0x20e40b541078536 0x4d64018b3308fa) (w 0x19146d587ad0cd1 0x20403a88488273 0x258445141458006 0xe342588002829f))) (q (q (w 0x1d6c1988c010ebe 0x5220aec32316a6 0x24a0a4c3f51756 0x24e1d583a50046) (w 0xa0afc5f50665 0x166400141618b2a 0x24ac02981b682cb 0xb0c50b89d501aa)) (q (w 0x11cc40a88db1976 0x8fc1bb831d0656 0x308c0f881fb0476 0xc8c54184190cee) (w 0x18dc0e981270f76 0x19fc322800302c2 0x308c570837680a7 0x14c33f81610832))))) (q (q (q (q (w 0x20540d788cc81ab 0x18dc0e9876d00a6 0xc1618b0e80a7 0x2574430416780a6) (w 0xcc461381670972 0x21ac3dd80d500a6 0x213c33f864502c2 0xb2431d405382ca)) (q (w 0x14e001867f00a6 0x2c242a785111621 0x35626f87bb117a 0x20520b3c6431029) (w 0xa06ac64301aa 0x18cc3b1416b834e 0x69e0708294830b 0x6ae08981171091))) (q (q (w 0x12520dac6bb0cf9 0x45c09e8055030a 0x6de2c78002830b 0xa0e6c501090d) (w 0x44c3da407980f2 0x299433241d1824e 0xd4507885083af 0xd440941df90e2)) (q (w 0x9fc4a141fb9032 0x119c62280688417 0xaa4114807a80d3 0x4ac1a080410676) (w 0x85e07282ff0262 0x12410fc0290765 0xbc3c7422b919a 0x8761ed821c847f)))) (q (q (q (w 0x2052120c6451529 0x143c0e54245805e 0xf6c03f427f8a1a 0x21241a68a9f1bce) (w 0x14d2147c92b0b0e 0xdb46f084dd0d12 0xa3e49584af051e 0x58442483db1399)) (q (w 0x494495818f0322 0xa7e147834d05ce 0xc2bf8ab10e69 0x1c6c173829f0e66) (w 0x1a24147873106c2 0x212214fc92b069a 0x7e42c9807f07b6 0xf4a0fcc34d1256))) (q (q (w 0x7e442281890a0a 0xdb414f834d1256 0x2a7c1e941f9853e 0x161c42483db00fe) (w 0xd34495829f03f2 0xd3458c87d683f3 0xa9e2bf8002853f 0x20c412e42a99256)) (q (w 0x95c37186db055b 0xf0c3bb8ab30682 0x83c1a683430e1e 0x1cac56985c3164a) (w 0xd5438d8af30a7a 0x7e43d787190e6a 0xeb440884908597 0xa7c15482cb06c2)))))) (q (q (q (q (q (w 0xb9c3988467069a 0xb9c1a6429f869a 0x32344768bc68597 0x1eaa167c0fb09f6) (w 0x64407781010572 0x1cac375418f831e 0x165c39a871b0a7a 0x170c0c786070afe)) (q (w 0x2acc582864f0646 0xf0c495802f0e52 0x1c641a683550686 0xa7c0fc87af0596) (w 0x1654495418f8006 0x63c3e981918006 0xb24001418f869a 0xa7e2c5800283f3))) (q (q (w 0x1f4a0c7c18f1256 0xc4958afd0b2a 0xb2e0c789c88593 0xa0c6c2c90319) (w 0x115403b42c98b2e 0x2fe28480be80ef 0x52168c1271865 0x41434a401588de)) (q (w 0xbae2d48c4e85bb 0x2bd2177c5a7195d 0xc043ec42fb824e 0xcce2d38b0c862b) (w 0x1ff2079c34501e5 0x5e40c9434582aa 0xd360938a708327 0xa1a7c53d131d)))) (q (q (q (w 0x97c00142cd859a 0x986130800284bf 0xa0d0c1a10005 0x15e4001419f833e) (w 0xd8e2c8800286b3 0xa1b6c5850005 0x99400142c38586 0x96e12d800284cb)) (q (w 0xa12cc2590005 0x23c001408b8116 0x2160428002811f 0xa040c0810005) (w 0x1f4001407580ea 0x6960d2800280fb 0xa160c2c10005 0x70c00142bb8576))) (q (q (w 0x71e0e380028387 0xa0d1c1a30005 0x76400141a98352 0x7760ee800283b3) (w 0xa0e2c1c50005 0x78c00142c7858e 0x78e2d48a0a8007 0x2bfa1bbc4bb1501)) (q (w 0x289c15843858a4a 0x49417387068713 0x1304656438b831e 0x127c42c81db01be) (w 0x1cd429e834f159e 0xcec11482ad0552 0xc0414f87190682 0x634495870f0686))))) (q (q (q (q (w 0x11f21c6c38b0ed2 0x63c0c6801f016e 0x63c0f9838b0ed2 0x2de5d582ce803f) (w 0x7e00f838d0f5d 0x26520c7c1911091 0x63c00f82bb043a 0x64406787328323)) (q (w 0x1da40c6870f0686 0x1baa0c8c5090716 0x1a5c2458461159a 0x87629e83750202) (w 0xe7423083cd0e59 0xb3e54d83750dd6 0x87452e83a90802 0xd0c1ba8b8515a2))) (q (q (w 0xaa439a853d0786 0x1cc40c6838b0ed2 0xb2438d418d8596 0xa7c38c818d1256) (w 0x4b4649418d9256 0x85a10ec04d06ea 0x85e07282ff0be2 0x802165c84b113a)) (q (w 0x203a12dc26104b6 0x293436e43438d02 0x2962f180a4871b 0x1d421ccc8a71045) (w 0x1a8c38286f7084a 0xeae03580671902 0x13e064804f0189 0x3161ba89e51419)))) (q (q (q (w 0x1df2064c0fb0ed5 0xa40ce43ad805e 0x9b444f83b18512 0xece36286d505f2) (w 0x4f21e1c1a10005 0x13745b143c5810a 0x13440e543cb89a2 0xf3e5ab8bee879b)) (q (w 0xc421e8c3d71955 0x11041e781e909b2 0x454088818c83d3 0x21cc45a88168623) (w 0x304c5d1836f01de 0x32ac28788b117f6 0xf3e23381b907ae 0x96c0018c01058d))) (q (q (w 0x192c4fb80390656 0x205c3df867d0f0a 0xa6201cc4671746 0xcec16381a505e2) (w 0x248401c83231802 0x119c2878bfb0bda 0x1dbc4308c4710fa 0x1dbc43083cf07a2)) (q (w 0xe6430846701b2 0x18415b866f0c75 0x4645d182c5092a 0x3646554061824e) (w 0x49c10d818b058b 0x143c16243cf88ce 0x2ea431d42c588ce 0x18e45cf88790d0a))))))) (q (q (q (q (q (q (w 0x205a1e8c5431656 0x161c1b584090cda 0xb4420a83d110e2 0x23fc25c80d708ce) (w 0x49c10d82c51392 0x18e459542c5879e 0xb4623383cf0a86 0xa6c16881b710e1)) (q (w 0x1c0a1e8c87b05a3 0x205a1e9c11b15de 0x22c41c883d307a2 0x11dc27589c91956) (w 0x119c093821b058a 0x1fda162c87b079e 0xe4617883150c66 0xd9e275836708f9))) (q (q (w 0x602025c4670095 0xf3e09e813b0116 0x277a1e8c1a50531 0xcc4e4405580aa) (w 0x156028805487a7 0x1f54070816b0529 0xc0435e43db858e 0xf941c886bc87cb)) (q (w 0x21e21c8c2cd172e 0x6dc438839102c2 0xfa604281408723 0x9ec15b81c30401) (w 0xe4213dca3d122e 0x5ac35c439182ca 0xfce163829887e3 0x80413b82c70ec5)))) (q (q (q (w 0x8943df83f3033e 0xfde153887287eb 0x89c12589e110f2 0xfc4438833d045a) (w 0xcb415e83f505e2 0x205c194833a857b 0xaf61fa82f1057a 0x2a24597820b1a45)) (q (w 0xca413580490672 0x278414f88708417 0x92c43c82a710e6 0xce219ec22d044e) (w 0xaf4180833d065a 0x21ec23f84a510fa 0x27840ef42bd8722 0xb401588f483bf))) (q (q (w 0xbe617c848c8057 0xa1a19cc7a51879 0x101c560433d9576 0x77c51188a90766) (w 0x129443e82bd10ea 0xfd61c8887b08fe 0xffe2fd827507ee 0x288c1fa83f110e1)) (q (w 0xffc15a81c710e6 0xb0413d82030bf6 0x42c10f43f58f7e 0x9a45a982870512) (w 0xadc15a83010646 0x129443e81250f66 0x3bc1c8887b08fe 0x6e44f283f48217))))) (q (q (q (q (w 0xa9c43983750216 0x21ca085c2c101de 0x3160dc81c7018a 0x1b6c36a8afb1585) (w 0x179c3e287250406 0x178423084070672 0xdd44e88a0d116e 0x20bc08580c507ee)) (q (w 0x21ec252887d10ea 0x17ec15e847f0722 0xb24428410b8582 0x69c0c6410b8216) (w 0x77603c808503ba 0x21ca083c29d020d 0xb2415388511bb2 0x22a2085c10b102e))) (q (q (w 0x21ca106ca0d041a 0xd44288ae506b2 0x258408588790bfe 0x21f457f83850c46) (w 0xe4443d847f094a 0x17fc30d8656853b 0x3141ba81df1a3e 0xd640dc885110e6)) (q (w 0x205c160800306c6 0xe4443d84a510fa 0x1d2c045824708fe 0x316085887904aa) (w 0x1b0c05c80490151 0x9ac2de8029033a 0x8141d986cd018a 0xc0415e8875105e)))) (q (q (q (w 0x21ec23f84a510fa 0x21c414e81950722 0x18740778a028153 0x80c4b1827b0c7a) (w 0x1ebc0108c1a8173 0x31643a81150222 0x71c33c8bc30ced 0xacc15b81f10c5a)) (q (w 0xb0405c80c504f6 0x33b41918829102e 0x21f43df829d0152 0x1294085869310f2) (w 0x21c41c8847f10f6 0xa5467488168153 0x2a40b582c70d72 0x21e435e80a990e2))) (q (q (w 0x11fc252887d0216 0x29ca05cc39110f6 0xfcc0ca8c831a12 0x16e405c82f10602) (w 0x21f408588790152 0xe4443d847f094a 0x2e63df85de8153 0x1e442768e170d61)) (q (w 0x19fc0db80fb17c6 0x2a43b787bf0c8a 0x2e605c847f02c2 0x3162e281970a99) (w 0x17ba085c40b0e21 0x904332848907ce 0xa08ac6450b9e 0x740c84197832a)))))) (q (q (q (q (q (w 0x138c26980130032 0x1d7439741919706 0x14244b6815083bf 0xea42d582ce82a3) (w 0xdd452e8b8515a2 0x10540a841f18a7a 0x142423380d70cf6 0x11dc06c83cc8483)) (q (w 0x64009818c853b 0x16d45bd8013803a 0x21400f401993da 0x67c1bf401d80f2) (w 0xace0d28294803f 0xaf60e280750005 0x321c167c6a11b69 0xf361b78afa8673))) (q (q (w 0xaec0e2811d0265 0xaec18b801e823b 0xa2e311828a803f 0xefa1f3c0a910c1) (w 0xfd65b383f399a6 0x1814380855f15f5 0xbfc677870b09ee 0x229c5d5893d0a3e)) (q (w 0x2cbc14d80a31372 0x1fb21fbc43704d6 0x1ffc33a4207840e 0x100656788f687ff) (w 0x28c19580f91681 0x3e41de44078536 0xa6c05189b50656 0x23dc20188de877b)))) (q (q (q (w 0x181468e83e10b96 0xc94194867d0bc2 0x13cc14d80a30646 0x1aec2484403893a) (w 0x19e433d862b17e6 0x3b65d880ec881b 0x2fa207c423121d 0x191434184cf1b5a)) (q (w 0x1df4165879e8837 0x27405681ca883b 0x72a027c04f018e 0x13e02784510892) (w 0x4ac128806b190d 0x2b619d83410262 0x39c36c8c871615 0xc9c19682bf01be))) (q (q (w 0xdcc2e040c7815a 0x187431084610ca2 0xdd4117820d064e 0x19442ff8ae4845f) (w 0x8bc30e862119da 0x19c372422f841a 0x14e44da81eb00d6 0xa6c05180cf1526)) (q (w 0x278401888de83d7 0x1c7431e85e105be 0xc8c64b86790cf6 0x2bc44b0833b0452) (w 0x14040f1441f8602 0x28d464689d10692 0x78e54d837501f6 0xde408481bd1169))))) (q (q (q (q (w 0x9401188f4837b 0x2852015c02b14ea 0x108e25d84c10ca6 0x2dda213c5e11a39) (w 0x136c0ef44318852 0xd0c6b780130a1a 0x1c20efc68105b2 0xa34095802501ee)) (q (w 0x11419e428d8262 0x2b24097819d1872 0x37c07386a1192a 0x1aac36386cf051a) (w 0x8a419388c70dba 0xcf63a289c0851b 0x1b3c37d80250702 0xd0e07b88c7190e))) (q (q (w 0x941c086cf0679 0x92c65186fd0db2 0xd0c19f8a531b6a 0x4c409580f101ee) (w 0xcf621882f305fa 0xf1a1a1c9370519 0xd04493832504a2 0x318c6a7826b0676)) (q (w 0xbe417785e8887b 0x1b1c0ce83848887 0xafc57888c705de 0x95c2d9844301ce) (w 0xcec11483b30dc6 0x67618082bf0682 0x5dc04782c10281 0x381c6f48cd685df)))) (q (q (q (w 0xe1617f833b1246 0x2f0454283d90111 0xf665b988c68113 0x2702221c6e104ad) (w 0xe0629e834f0702 0xac43b181c30911 0x9d415d801f0f8a 0x111e0bb8140803f)) (q (w 0xa224c08f058e 0x13ba11bc2af046e 0x229c11380490162 0x112e4dc832b136a) (w 0x322a226c3e70edd 0xa6c051802b086e 0x4543608012889f 0x64208ac2d90d02))) (q (q (w 0x14aa0c8c5090d06 0x1c8c57d813f0bc2 0x13f426083f288a3 0x147c1a08327093a) (w 0x115621b833b127a 0x118618080c70675 0x2bc455783050291 0x1df2237c8a71a9e)) (q (w 0x57c33a4473880e 0x57e316827705f6 0x18ac32487c10025 0x1206557814888f7) (w 0x1dca242c4c114ed 0x1e4a243c81b1746 0x522246c88903be 0x6141cb449f864e)))))))) (q (q (q (q (q (q (w 0x147a0c2c8ff0cc2 0x204c21b84a78efe 0x12c62338821102e 0x119c06b8c2b0369) (w 0x6d40778b7c836b 0x119c06c827f0926 0xb1c0c241b58c8a 0x18dc34984b1036a)) (q (w 0x10dc23384a6896b 0x6d419581ad094f 0x2cd410f88cc835b 0xcac2e481bd0b7a) (w 0x4940d6887310fa 0x8ac59a41ad836a 0x217c53185bd068a 0x12c40da8125035a))) (q (q (w 0x105457783fe835b 0x9fc0e580d71856 0x23fc16383ed07b6 0x86c25a81ad1392) (w 0x1a406b41ad88ce 0x1a60828c4504fe 0xb540e583611391 0x110403481b58d26)) (q (w 0x6b631b81ad0457 0x4ac19180df059d 0x125c2f080ef0cfa 0x2bec1f0836f0c0a) (w 0x119c309806b00ce 0x84438f8896859f 0xdcc05287170a7a 0x12741678701099a)))) (q (q (q (w 0x257410b893d09e6 0x206c4098765086e 0x11fc4108817076e 0xb3e322864d0146) (w 0x112c20383f70ef1 0x3b409542d58c9a 0xb52076c26b165e 0x3b216ace271136)) (q (w 0xbf41798c63078e 0x215c3b5843d165e 0xb54135885b10aa 0xf1e213867c85ab) (w 0x6b405182d5059d 0x2b542f085ae859f 0x193419183bb0cfa 0xb56279849d0c8a))) (q (q (w 0x325424c83cd0e09 0x155461643bb81de 0x178433e85d115ba 0xbc44ab85b70c0a) (w 0x28c5d582d50676 0x12e423f83b70c8a 0x13cc309806b00ce 0x208421b8467127a)) (q (w 0x1d944ae83cd902e 0x6b441088171026 0x2bec2af82da87ef 0x181450c8701061a) (w 0x92c4ab85b7014a 0xcec058833f05e2 0x147c25c849d0806 0x10dc322864d127a))))) (q (q (q (q (w 0x1b3c07e803e814b 0x347466b86d90d42 0xc94194867d0bc2 0x15a436e403f8646) (w 0xcfc05886a10496 0x1ac01f8a8b0676 0x10dc052861300ce 0x125a07ec64508ce)) (q (w 0xb6e1b783a112ce 0x1de2036c06d15b1 0x101c3b7430d880e 0x28c16780a48653) (w 0x1d943b987791136 0x20449540a5835a 0x11bc3be407580ea 0x28c3bc8765014a))) (q (q (w 0x1182052c1ad1136 0x81c21142cf8146 0x2094103c45515e2 0x226c051881b07ee) (w 0x226c203843712ba 0xc3441040a5814a 0x6b444d80a5061b 0x204c203876a814b)) (q (w 0x2960d6889b014a 0x29443a8329102d 0x101c40b40a5835a 0x18dc11580a4835b) (w 0x1abc3858ad2814b 0x84522806f0ee2 0xdbc1bc84990812 0x2b741aa8a75074a)))) (q (q (q (w 0x12e449e800508ce 0xbb43bc84370a3e 0x2f643b587730862 0x8632282ed0ef2) (w 0x1be3bc893d0ed5 0x1df421b82070a3d 0x843bc87730ed6 0x11fc14d83b705da)) (q (w 0x4f2010c0a5000a 0x1bb4160811900aa 0x84279806f00ab 0x29402a876f014a) (w 0x36d41af812a8043 0x19c03582d50776 0x257421b849d0c26 0x10c42338bf1127a))) (q (q (w 0x214c6a38cbe80ab 0xf843028ad30bc2 0x147c24e870107ba 0x209c322864d0a3a) (w 0xd02037c78d09da 0xcf45d8833b051a 0x2f140fb4207876e 0x255403a84090b6e)) (q (w 0x10542fb80b30932 0x1784322810508ce 0x27411d80c283ef 0x540e585f900ea) (w 0x2b2200acc3103ee 0xcec19f885305e6 0xc8c101831b1772 0x13b4322867d197e)))))) (q (q (q (q (w 0xedc41382170f1a 0x55a04ec47f0536 0x12dc2fc80750476 0x30c400a81f70296) (w 0x81c06f80e7013a 0x1e34276806f0842 0x21544138747042e 0xedc233843100aa)) (q (w 0x41400f847f0536 0x102202ac64517b2 0x2b4c24c8885148a 0xf7457d83e106de) (w 0x147428f849d0e02 0x11fc14d83b708ce 0x349c03d406f9086 0x3dc078806b0d42))) (q (q (w 0x1ee5d8812b0262 0x1c9c36685e7037d 0xe9c0338c811396 0x1ec06f8add06aa) (w 0x2eac03782db0692 0xa6c1db8843042e 0x85c3cd84ed08fe 0x154421888f10b6)) (q (w 0xedc082864d003e 0x84052847f0536 0x9444638db480ab 0x37c3058c810d42) (w 0xb2c380812b07c2 0xedc21884610776 0x12745f8847f0536 0x1ac033895d127a)))) (q (q (q (w 0x119c037c4370c26 0xafc1a18b66813b 0xddc18084851802 0x2154413885f0862) (w 0x11fc14d83b7013a 0xaec2418bca813b 0x27604e814b84ea 0x228c0a582bf083d)) (q (w 0x154349809d111e 0xa6c1db81050c6e 0x15601080a508fe 0x1ce098807300f5) (w 0x146204ecaf107e9 0x119c02a84f30efe 0x4ac078833880ab 0xf1c46341579762))) (q (q (w 0x32043508db50646 0x19c035815701be 0x19f20dfc4670c26 0x36d424d8323002a) (w 0x19c64086a10e0a 0x39c56e8355074e 0xb6c039874b01be 0x108421d842f084a)) (q (w 0x19144288879037e 0x7c10b879109da 0xedc439882f020a 0x52a00ac47f0536) (w 0x54349887d08c2 0xa6c1db81050c6e 0x20bc01080a508fe 0x5602a885110f2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,828759099600830600),(2,548888),(3,32040297603305829394718739),(5,19949194611137382822494212),(7,4868332968512300235693847414374533),(9,14631420108),(10,72544035688080033627832441),(12,1153054010859249824),(14,84122438541365),(21,4169401049958079438853),(23,16979533911),(24,32039153918684608174850087),(26,15369576601),(28,8892339536162640805912),(29,9298240000219847721084),(31,2787895339335649314491393008427501140863664132),(35,1139537709519003701),(36,34088551882759),(37,9445872508401780211927),(39,4868335443787030466444542472159367),(41,139104932773974),(44,1080987619117170808),(45,2150175606465101724096830399414301),(47,68725651185684),(48,75263565316831546101391513),(50,18611342091828325623268568280858771460),(52,139104328802505),(54,2271810634803806764752606127603721),(55,41875185094534552917564615993713926169),(58,131951194415241),(59,123709689569481),(60,10268778631),(61,32039227741689150276050964),(62,13490004103),(63,132506252337342),(64,9731907717),(65,936859236700397701),(66,10268778629),(67,126457260597391),(68,477438191860375577),(69,10268844169),(70,1139532216121892960),(71,13490135177),(72,4612163453320042184729),(73,123615616863447787264712722),(74,4612140924325849178129),(77,1071972722542305350),(78,37783101304548863827869762),(79,9335056925524334592086),(81,1491011),(83,563003284164935709),(84,123155570753623),(85,563012082338439197),(86,34156065442655961318891540),(88,507949),(89,999917328065290387),(90,9445746397715199426717),(91,32040113279992926705303577),(92,9335174020761832390743),(93,563017579560869933),(94,923341288442667153),(95,123710025072726),(96,9335043396577402855492),(98,563005485335617581),(99,2535581006944565040630182386769945),(100,900803494196871191),(103,563008231967219737),(104,124258908332084),(105,138548733771828),(106,1139543211977130070),(107,14899929286),(108,1720525),(112,12013690932),(113,74961296923356459604623382),(116,126456051843132),(118,2150190453584585946956087787945988),(121,32039854985043498058162197),(126,344402645761870627714509037394691594027033),(131,2150190459931999938285000047517700),(133,9445818463005751959728),(135,32040260853936719080628262),(138,9335137999663542845492),(142,118209782014004),(144,9150269673679834505269),(145,117659959222405),(147,2040039),(148,170159960956100156623481428655716446683154),(150,328791911534084101),(153,828762947891413044),(154,990892534208340020),(156,633901773527678430297562775605),(159,454917444944371785),(162,1116972981668618360),(163,1153058958460182727),(164,2535563673064042663164706938011692),(166,15369732297),(167,1135039055009325104),(168,8486515702034146640072),(169,262473514794756239832709087236),(171,279806487847924652055480811524),(174,860288144343277592),(175,633901470964155112814707892276),(176,2040049),(178,2040009),(179,1139534415145648214),(181,15369281588),(182,463922444504735769),(184,495452590235639891),(185,17614096554156082378927485722017472516),(193,76171182104309096405598341),(194,9482765982802283536436),(195,279806489139381418888288976900),(196,132506252443855),(197,14430101654),(198,9798992004),(199,80273342496888),(200,1139534415212953762),(201,9445813953359682707601),(203,828759099600601125),(205,1315079681447600132),(206,37783064411066215241785369),(207,11611185204),(208,11611185285),(209,15369347237),(210,11074052148),(211,101166076813364),(212,15369281669),(213,9150553418602596302968),(214,1008906379203444761),(215,117659958190103),(216,14161658060),(217,1117015860943970359),(218,623996742056120872012602785993),(219,2040037),(222,56629748228103),(224,563012082338471996),(225,12282355879),(226,12282290311),(227,15503646887),(228,1117010363385913439),(229,131956026753228),(230,47834259382294),(231,120958628175924),(232,1121514518138265747),(233,117658012811350),(234,5838675988),(235,77380587633869427754893522),(236,12416589989),(237,37782510945688110338949180),(238,101165338533940),(239,9335137987017011642525),(240,1139528366891671624),(241,4132534591106214019097),(244,986406529384333469),(245,309518862437780152121177612306),(247,1761485),(248,2535578530158825217407878577963033),(249,15101100189),(252,16711622708),(253,819739251532431414),(254,1117015317564457080),(255,123709487784083),(256,102266259734690),(261,32039744250527063038402607),(262,463918595878494268),(264,892973),(265,37783101291039164658663484),(267,477417847941996569),(268,586846450364727971847129333894),(269,126458535796936),(270,14456835245869461499879549185177075730),(271,1365185175439756402694),(272,563009333827764277),(273,508963389251969103),(279,309519165776170314487319461941),(280,122406432757869485536460806),(282,11953940559863398596612),(283,472950223541218124267720466568),(284,62871743399174749788635270),(286,131956228079773),(287,1139528363938881564),(288,9445768917363073810622),(289,16040190086),(290,1139528365683712054),(292,18611342099260499994968271632409772081),(294,15101173893),(297,138001058594868),(300,11879702673),(301,132503634845858),(302,68725987065947),(303,11879686289),(304,16174686381),(305,140754199715892),(306,16174686353),(307,995413171164913717),(311,139103590686926),(314,12282388532),(315,12550823988),(316,68177841971287),(317,828762948294164630),(319,131956362371276),(320,69823362190011879207272501),(321,55011437963705750565339161),(325,10773348953438497701892),(326,1182079703821685210245004674910080866208391184),(327,8302003215400877211780),(328,846777896962129972),(329,53332153065545),(330,101167016476724),(331,103366039732276),(332,103366442385460),(334,131956496548046),(335,1974501),(339,1974503),(340,127003392000132),(342,68725987041340),(345,101167016222772),(349,12416639028),(350,6789226074624954081415),(351,8389042221),(352,12416639129),(353,16711622839),(354,554662124742059427669539225696),(355,12416393268),(356,1974473),(357,1134975279375294489),(358,16711622809),(359,55010736987449091745554457),(360,75263897380739569253351479),(361,1135030266031128732),(362,2821198092858170094933264732940666852446617604),(363,47832446869511),(364,139104395911375),(365,8191322687182046027801),(366,8855477608954727702660),(367,110016861820450416187842604),(368,1139534964633067703),(369,122406174453912857701670918),(370,3763487111394867273767),(371,1335320),(372,391853304252145685),(373,4095636594410358423596),(374,122060220588185),(375,1013420429359161497),(379,8389115963),(380,68723436593172),(381,9298285040065083850942),(390,1080963976328511594),(391,121508518396059),(392,100615582834820),(393,136905305628796),(394,101167016157245),(395,139100905906228),(396,139100905775156),(398,851282595698409525),(399,9298019304594774343836),(409,277331515718263861816842534956),(411,56631627317295),(417,1260136400555825628054659318326862659568631833),(418,68723168157725),(420,6912786479),(422,8855509139100526166206),(423,56631627030535),(424,68725651234869),(425,1787980734951661572),(427,2535581006945450578922959538413572),(428,1892581),(429,37782842815920459733065734),(430,15101173961),(433,1876169),(435,15369609373),(438,1892553),(440,115462546628741),(441,508963389319012425),(443,8389402715),(446,8855121755856098107416),(447,846777897297674292),(448,6612793470667110846540488922021913),(449,12027736546106405347334),(450,2150185501824318115961698687098886),(451,8043748802220925706402),(452,9445804926916558774438),(453,84122438516868),(454,262472003526792244406432153644),(456,136904231297120),(458,32040297616814429253722118),(459,968377286326796340),(460,136351656640572),(462,13503521121745284743238),(465,990860645082374242),(469,153825244147672148165283821447890308579337),(470,684615321202122776),(471,17614096576439607659686150166775275542),(472,88255274450927789720043557),(473,118781573940592283442593836),(474,1567320846489067548),(475,7181353014),(478,62129520959513),(479,15053020595190753755202),(481,6789194547778429190277),(482,101165338640517),(484,932334193106534532),(485,1013431426018902040),(486,5132043908650508417867799417241625),(487,1008907482070982806),(488,103366442131508),(489,14429528197),(490,100067571884085),(491,1794205),(492,1783483730783338513),(493,109961431638068),(497,4169419074803425943564),(498,68727060865077),(499,123159664861280),(500,101165808427141),(501,391847256132911129),(503,140754468864220),(504,125906430910516),(505,279806488733480985624857493553),(506,309519165886864292477909090362),(508,7895909108658213396501),(510,1080932088410931287),(512,17614360275004878909845541880487854124),(514,508966136890122311),(515,7113990169),(516,1080982120351064196),(518,9445768915713806368958),(519,53332488609865),(520,7637744768020833730696),(524,140754468593854),(525,9335083949317632008278),(526,1134992878205894709),(536,7584096335),(537,1135037413527888044),(538,9334737104521325355032),(543,490925348289355796),(544,14430101705),(545,14315177831297999798288),(547,1013411081765462152),(548,1013420427614298164),(549,58280961826869),(550,123159664394264),(551,2292164854299797573498757078728710),(552,571978472740778771667424485449),(553,72845344589573134576918664),(554,37783101304552711782940732),(555,123314344747337198137344066),(558,144296838723706290810587421937615168020501),(560,37783101304539517173538841),(562,262470492332655769768214151186),(566,563017029805056045),(567,37783101304552711782940727),(568,1017935026518900883),(569,1134990677303443511),(570,138546787024920),(573,1130530515164258508),(576,309517049934562005758138236972),(578,68727060832333),(579,69521425950599280037642264),(580,1139514621251829812),(582,596756015640195525860016291868),(583,1139537163924217958),(591,2535563673064042663164707273556012),(592,824249994830913561),(593,10773353456489376153604),(594,1139533865389334624),(595,118205084082249),(597,139102650925213),(598,1139536064412590180),(599,15101255881),(601,1031441972680376372),(612,262472305979671133941301526556),(613,68177841807427),(626,14430118095),(627,999903579136122950),(648,9335137982619367956642),(651,4169401060405856100425),(653,122602056810576),(657,6510272567),(660,138555176222816),(668,40135865606161),(669,68915486895888775237779509),(672,68725651431484),(674,37782953708079925550268453),(675,17614238560737193540185532362572111894),(676,563005483389517861),(677,33853833920188962826453008),(679,16980517069),(680,7896026180808786649142),(691,8412363884684957745181),(695,824242854582845526),(698,139101711081605),(718,55531914272813),(720,139104328851662),(721,103365100068916),(725,56630687965263),(726,8389484597),(728,68727664844845),(729,68725986926609),(734,68723168157716),(735,6789203555527171481652),(736,309519165997544756919495245870),(740,4161183773),(742,1035942826683719814),(744,12819284141),(746,463918595274367001),(747,139104932896993),(748,139104395690157),(749,1080994217999302828),(754,563009331076177940),(755,1648379043718479918),(756,68726724927508),(769,1819516378978680887),(771,53332421566486),(772,563009333559205917),(774,69823878811472223750734024),(775,9335178533711067709628),(776,563012082607030340),(778,385041),(779,905324690440110213),(796,100065759912069),(800,8523422700980447805597),(801,16980385847),(807,563009333827764284),(808,68727664902197),(810,2515281263461018213571061480964124),(814,68727060471825),(815,101167351906356),(819,4169324483266855952406),(822,8389058613),(843,391858252256043033),(844,1769950938648330244),(845,1787965337157812228),(846,103912238432348),(847,1751958533056086060),(848,1823994134176776196),(849,1842008532686258180),(850,8276203600957061104902096953032733),(852,98531217821736868141146180),(854,139104396026076),(856,1139547609822363810),(857,5839020054),(858,2069021205924941992424633714917380),(859,887312493034127412),(862,68727060865084),(863,3350805),(867,3252517),(869,12818817077),(871,3252519),(872,9150665990447714459721),(873,3350823),(874,1769972931565568044),(875,1031445275578392782),(876,1783483730447679532),(878,1819512527466643500),(879,1842030525603495980),(882,2271773491464582780496249394085892),(885,2271884921785777626877429379833922),(886,8486470657789723353222),(887,1153060607257886927),(888,17614299425299583302691257629165535298),(889,279806488733480985624857468957),(890,3318085),(894,3318087),(896,307041169708493860410606764060),(898,14610298737421724516418),(900,15101255830),(902,127008492937417),(919,9445818455307559731362),(924,1013398437112283152),(925,18777495556639118822869404287257206790),(937,56630687752199),(945,103366442500148),(947,6899911046515666501794),(955,6913040431),(960,67625804152854),(962,2056388),(972,66497709304871532243255428),(976,2150098843603384418175927833501702),(984,77380476291291717030043673),(987,15101255837),(990,1153060607727394868),(992,1040455223410835663),(994,105015642783865),(995,139100570230836),(997,9150616485490188025908),(998,860291444220592181),(999,68726255132717),(1007,14942159953224739758086),(1020,103366442246196),(1024,116010826104884),(1025,100616321048628),(1028,136354811420792),(1039,463924641380319239),(1044,5838921781),(1046,138548934582325),(1050,1117012568181407864),(1053,16912310325),(1054,1116971880479072316),(1055,9150409303414520447096),(1056,5838921778),(1058,1085491220154384585),(1062,140754468700333),(1083,8389492795),(1094,3763527634444456501268),(1101,131954817982561),(1103,68723436593188),(1107,491575),(1108,463922444504809545),(1112,118211594543302),(1114,463909248217432086),(1115,463922444504735766),(1118,16980386011),(1121,40133852315665),(1122,67624126308374),(1123,217710416355372),(1124,2056412),(1125,140754468831452),(1126,34088551882774),(1128,5839020087),(1132,53332152991769),(1133,139104932954332),(1142,1677901829),(1143,833251703239147548),(1147,262470492037476332793191841836),(1150,7933005284632488460420),(1151,1802455),(1153,454903698095841285),(1156,16980263069),(1158,101715093667892),(1161,968375087236694163),(1162,13758963869),(1163,105015642783906),(1166,950360688727212182),(1167,16980385980),(1170,1365185175439622160390),(1171,32989040254996),(1172,1802387),(1175,115457110523964),(1176,17614360195764021198591594200123359236),(1179,7583793169),(1180,4612100382582011830297),(1182,62128917299273),(1184,8389001245),(1185,34088551882790),(1187,1459226207484157956),(1189,508960089106333764),(1190,32989040255012),(1191,563012082606768164),(1195,139104060407996),(1196,8855464076159572877366),(1197,8855400994427634491478),(1198,62128917282889),(1199,138000387637410),(1200,8389042224),(1202,5838675976),(1205,8855464086055177527368),(1206,123709488251015),(1208,53332488560657),(1209,56628540219439),(1213,141303955292272),(1215,1153060608935534749),(1216,1679539),(1218,83019436843078),(1219,14966071388),(1220,40135865606151),(1221,140754468847806),(1224,62128917159965),(1225,1013431426019295304),(1229,563000534983155732),(1233,29138736037907),(1234,15369732229),(1237,137454121574547),(1240,4868332964281059952614886513688712),(1242,450608),(1243,7583752209),(1249,62126568210449),(1250,136901614051380),(1252,1761476),(1253,14499438108649850052614),(1258,117657945956485),(1261,1843419),(1265,896317493198864519),(1272,15369691269),(1280,68725987008541),(1283,8855401035659521876039),(1286,463918595878494230),(1294,9482639885311252045960),(1295,9445858922276820926486),(1296,56631627399206),(1297,463926292795432998),(1298,16980386002),(1301,1135007172124975158),(1303,140754267390015),(1305,68725987065885),(1311,3557163037),(1313,563012082606874641),(1318,14942340133497879494722),(1319,1080963973643952181),(1322,2150190464163867563800249042944044),(1326,255045269985431162929767718921),(1327,1013411082101039257),(1329,109963377180735),(1332,8389058589),(1334,3691421725),(1340,140754468716734),(1342,123314603042287727034376258),(1346,6510313559),(1347,139104194666718),(1349,34088551653395),(1353,3691192328),(1355,118211594543305),(1356,47833453633555),(1360,563012082607079492),(1361,138553766846531),(1362,16912310332),(1363,68916889231292180689322141),(1364,8389484636),(1367,68725986926665),(1371,15089733919008555704326),(1374,30239858483222),(1377,8389361723),(1380,17614360282423148789742580149585592324),(1381,59380540940324),(1383,56631426293839),(1385,59380540940356),(1389,56631627014151),(1390,14765711556),(1393,279806488733480985624857452573),(1394,495452590436966473),(1396,1035913684591624247),(1398,51133398310982),(1400,1024059),(1401,436889300592959505),(1405,51132458672198),(1407,68723033915428),(1411,995374690807808016),(1412,139104395952316),(1413,14647043593583743647762),(1418,47833654960135),(1421,13422428227),(1422,8389091383),(1423,115453620437000),(1426,56631627382820),(1427,1139547059999326328),(1428,16712081592),(1429,125358420066436),(1430,495452590638293065),(1431,56628540227631),(1434,68723168157732),(1436,1026940575902449864),(1438,14966071376),(1441,16979878009),(1442,53332622778385),(1449,8389115933),(1450,14430052485),(1452,277330609134629154882717171756),(1453,15436906723),(1454,62129655521297),(1459,37782842978067640652152880),(1463,3691372566),(1464,1761373),(1466,1026906485336866871),(1468,2292174748450272631195334898532358),(1472,1013431975908974737),(1473,1153060607727730850),(1474,563005485335814217),(1475,3691397145),(1476,1067478469435760772),(1478,16711950520),(1481,16980385988),(1486,16980582584),(1487,563012082607030325),(1493,6510207049),(1496,3557138452),(1497,62569327548887949571621000),(1499,1139543211775852706),(1504,6510272592),(1508,563012082741321796),(1513,118210789040263),(1514,68725987041367),(1515,563012082338472009),(1516,1139548152262303761),(1518,1126026915805282482),(1521,29139004497942),(1527,14765596805),(1528,62128917127235),(1530,9445872507299181199522),(1531,423386197889835030),(1533,118211594543254),(1536,8389115957),(1538,75321446023236),(1542,4219246330294658315468693994274948),(1545,127008023134415),(1548,1139548160517439645),(1550,139104328909025),(1551,3691421721),(1557,122060220809351),(1558,1080994217999245484),(1563,62128917241929),(1566,8781650082668976988326),(1567,77379554481049320330674244),(1571,16980304029),(1573,139103724904655),(1577,122060489285767),(1578,16980386007),(1580,900776556631875651),(1583,83017289097266),(1585,30240126738437),(1586,77378262682007271071334422),(1589,10847149437785721061430),(1591,131957302001805),(1594,47832447107091),(1595,463918595744276548),(1596,463924093772177430),(1599,563012082741321764),(1600,14647043593583743614985),(1603,32038969473756370248589316),(1606,6107619353),(1608,6510329933),(1609,30830043577577798159613956),(1611,213862125658156),(1617,21763099804354644795244548),(1618,247607957346947703477347958790),(1626,55528894382125),(1631,9224444015624163000482),(1638,680100174420918345),(1645,968375085223272584),(1647,10847149437785721086006),(1666,463922444504735795),(1673,15089828501747556081668),(1674,68726724976693),(1679,10847149439983603335191),(1683,1819512527668027438),(1685,563000534983155748),(1692,262470492037476332793527386156),(1694,47832312815641),(1698,141302344679536),(1704,62125963976721),(1709,10884056434532395089986),(1719,9335137972723360481437),(1720,463924093772226582),(1724,1117016417612955768),(1725,1121528260959535200),(1729,53332421566493),(1754,1819516378978697269),(1758,1130507972356915350),(1769,47832447229977),(1772,56630687899703),(1773,9335092956518296076445),(1782,123160269340877),(1788,1783487581959716913),(1789,217710886469692),(1794,3691421718),(1797,463924093772177433),(1798,74961886858866202663002137),(1805,1116992771199869015),(1806,9150485859658302169097),(1813,8264843959346145959961),(1816,3800421132488084480025),(1827,53331481927709),(1829,1548343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715289 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c407b806b02ad 0x36413f401f8256 0x23f200ac467002a 0x23c30b849519b6) (w 0x8623382c10232 0x1a422086370369 0x135c0094015802a 0x153c16c8bb700ab)) (q (w 0x296702882480e7 0x298c1148aaf093d 0x28c4b082bf0676 0x124c07780a50602) (w 0xb9c039883b08ce 0xf4c0a040f7802a 0x13c41cb818d02b6 0x86c61583db07da))) (q (q (w 0x119c4e488ff058e 0x2c44b98480820b 0x52e19589b515e2 0x52a053c307014d) (w 0x1dcc03984750eea 0x3dc08287650ed6 0x5417380730146 0x52e1a2879081ef)) (q (w 0x1dbc43e81050072 0xb9c03980f7102e 0x209201cc01508fe 0xbcc07640f788e6) (w 0x1ca076cc63124e 0x227420341059686 0xe400a8105104a 0x1ddc3e78148836b)))) (q (q (q (w 0x20620a4caf1155e 0xddc5b38149053e 0x206c4098aaf1756 0x526051847f076e) (w 0x2a2c0f541bf880e 0x7b40f388570656 0x6d42fd8149037e 0x21f20a4c039002a)) (q (w 0x52443a8817019e 0x5401c81050146 0x4400b818c8073 0x27c440c40118036) (w 0x1d9435e81ff0716 0x5e233896d1042 0xc8c33e863d125d 0x119c1808017119a))) (q (q (w 0x35c20a870901de 0x2a1c38480ef014a 0x24ba00bc0d7082a 0x1df40ae830109ce) (w 0x5c14d82ed090e 0x1054543836f08ce 0x5e233815101ae 0x204c51582130749)) (q (w 0x84a00dc8211036 0x7fc2d1877905e2 0x27240b5836b051e 0x119c4b684770972) (w 0x2c941078b58814b 0x1daa082cbc915a6 0x29414783a503fe 0x1edc0828b7506d6))))) (q (q (q (q (w 0x2aa456189c906aa 0x119c4b684770972 0x119c0a883fb15d2 0x11d43db801b0f6e) (w 0x27241aa84770972 0xaec159401b88ce 0x6c052c40904ea 0x10541b78a87002e)) (q (w 0x54384815101ae 0x49407b401788ce 0x1054543883b059e 0x54233815101ae) (w 0x101c409401b802e 0x3dc00d830c81ef 0x2a1c00b883b024a 0x119c0a880d7082a))) (q (q (w 0x2e043ac401b802a 0x3de092841d1186 0x2e044d286bd0e99 0x1e24063410589c2) (w 0x414180833b17c6 0x3bc07b83011186 0x4143c640c79076 0x217c1808be3126e)) (q (w 0x1e6a063c0ef018e 0x230c5f187551702 0x6c20480c710b6 0x102c38480ef002e) (w 0x54406b8415150e 0x2de200dc01508ce 0x22743cf88b50376 0x31e05188251126)))) (q (q (q (w 0xeac14b863f0d39 0x2cac06580e102d6 0x2aa43088639023e 0xe9c2178067018e) (w 0x1edc0778125074a 0x11dc25c89c906aa 0x31e05280a308ce 0x32e40980cf10bd)) (q (w 0x29405180c710ae 0x31c44a830c818f 0x1054543801b014a 0x5444b680d706de) (w 0x49423380150e12 0x37c0b94017802e 0xddc218812f090a 0x5200dc12d0256))) (q (q (w 0x11da00ac017095e 0x542338c130b42 0x31e43a81ac802f 0x209407bc30108a9) (w 0xbea082c0a3076e 0x252c19183550f0a 0x2082082c105119a 0x157408288950896)) (q (w 0x204c53188cc820b 0xf944384105820a 0x3bc082887910fa 0x35c249836f06b2) (w 0x54386846708fe 0x11bc3b24105802e 0x124227411f8eea 0x2f72024ca8b1286)))))) (q (q (q (q (q (w 0x1b5c32484b707aa 0x88440c414988ce 0x19f20b9c82512b2 0x5cc46683230ad6) (w 0x72c268847d06aa 0xb74126835908f6 0x119c3e080d718aa 0x41438480ef002a)) (q (w 0x646008819082e7 0x209423f83b7059d 0x1d9423387c10322 0x5438688211026) (w 0x1dc20d6c173020a 0xc040a481b58d7a 0x6443be87790796 0x41400a84670f82))) (q (q (w 0x4160d68c1f02e6 0x147c24e84510e01 0x71c0aa8431127a 0x1423f829b076e) (w 0x1de41ac8771086e 0xbb400a870d0ed6 0x9f41544149820a 0x102424c82b90726)) (q (w 0x90c4d84173838e 0x5cc006808102fe 0xd041918247069a 0x5243ad82ff0676) (w 0x1df43228bd90e6e 0x54386877908ce 0x52608282ed0ede 0x11fc14d83b701ed)))) (q (q (q (w 0x5fe3b78779000a 0x97c03a83c30811 0x2cc24c87370556 0xe3c5ec834d197e) (w 0x1df40a486450be6 0x1dbc3b5877902fe 0x540e3870d08ce 0x1d6008810505da)) (q (w 0xbc44ab8b8915b9 0x119c0b983230676 0x168400a83590e1a 0x5262d088fe8167) (w 0x52443e806f10bd 0x41400a870d08ce 0x864616406f80ea 0x12dc11c815912ae))) (q (q (w 0x2bcc0e5845b0eaa 0xd541b480370066 0x16843cd800d15ba 0x1284059864506b2) (w 0x1bc43c885b1146 0x540e3870d08ce 0x25aa006c10500ea 0xd643288aa308aa)) (q (w 0xc0419182fb0c7a 0xedc00a870d1802 0x414326847f0536 0x2ce15f848080df) (w 0x53c600822915e2 0x1c34037884310b6 0x11fc14d83b7002a 0x1182037c1050c9a))))) (q (q (q (q (w 0x1bc43c8851105e 0xa6c1db80150e1a 0x1be03a847f020a 0x3203ac6550a3d) (w 0x54233806f1826 0x1be1e58476801b 0x102423383710f3d 0x214a0a4c1910e12)) (q (w 0xc0455184610d7a 0x53c1b8879a829f 0x71c38684a10292 0xd6423f829b076e) (w 0x1c24204819100de 0x414176800d0f82 0x1daa006c467002a 0x1be051876f023e))) (q (q (w 0x1bc16382b305b9 0x1a4c00a870d02be 0x5c00684750c6e 0xb740af82b280df) (w 0x1bc3bc4105858e 0x18dc00b8693020a 0xf3200bc00d002a 0x1c344ae889b01fa)) (q (w 0x5c051800d002a 0x1bc1de881280df 0x1c3400b80c71136 0x31c44d830d002a) (w 0x5c09280150e1a 0x2094242809c80df 0x24f424e83bd0862 0x32a04ec0a312ba)))) (q (q (q (w 0x27418640cb8146 0x494063889b0196 0x31e39d8b78813b 0x5c00a870d0139) (w 0x294099401780de 0xa72037c1c70576 0x1bc00b84670f82 0xe1a006c015001a)) (q (w 0x5600881e9122a 0x5e412882d114d 0x3a2037c66d0f0d 0xcec191865909ce) (w 0x1be03784c50616 0x5c037814b102d 0xe4248836f002a 0x44006807308ce))) (q (q (w 0xc9c19680b2802f 0x276180806f8676 0x5e00682a7002d 0x11dc070847105a5) (w 0x12445ad88fd002a 0x1cc233858916aa 0x3400b80390022 0x54153800c802b)) (q (w 0x5e1718230802b 0xe7201cc29f0019 0x1d44e582db0e4a 0xd3c3bb813f00f6) (w 0xb2c01c848d0a7a 0x11fc14d83b70bf6 0x1cc3be8bab1096 0x217c00882ed001a))))))) (q (q (q (q (q (q (w 0x4400680731126 0x10e458d849e8073 0x6743b540a58b66 0xecc3718257014a) (w 0x8a423f83b70a86 0xafc18083410676 0x20cc1ad8a20814b 0x2ce1a38009106e)) (q (w 0x11fc14d83b70139 0x14f42d98400813b 0x1dac429828d15e2 0x294059809d10aa) (w 0xcec11482bf055a 0x342fd83010682 0xbb423f829b076e 0x345201cc0150072))) (q (q (w 0x4ba04ec1e50666 0x39c06f8c8700da 0xcec114807b057e 0x1dbc036c30112c2) (w 0xe4428882f10fa 0xbb400680730bf6 0x11fc00a829b076e 0xa9c00682c90022)) (q (w 0xacc0c64039801a 0xaec08e865f0236 0x5600a803904ea 0x42c14f85d10865) (w 0x62433a864b04b6 0x119c0a882410bda 0x1a2406b84af00e6 0x20406140398022)))) (q (q (q (w 0xa7c0be8b2b0132 0xcbc48b82ed04b6 0x1a2412080190072 0x35c4b685cd010e) (w 0xa9c0a8818909c2 0x5400884af08ce 0x29c3ad400d801a 0x1afc37b4015800a)) (q (w 0x5e4c480168033 0x143c28681ef0025 0x2274239400d801a 0x10e02183a68073) (w 0x1ce16182c10ef5 0x445db854f03f9 0x1bb44f18bd28103 0x1dec336882300e6))) (q (q (w 0x7a448a883480e7 0x2960088467152e 0x2ce42f893d1145 0x300427e832707e9) (w 0x25c0c740e1927a 0x13e0bc8411009e 0x217204bc0850355 0x3f645080e992ba)) (q (w 0x41627584d90025 0x3f65b880fd10f5 0x221c0348b9f1149 0x3f44508b711012) (w 0xb64593808081fb 0x391c20784568217 0x1ac07886a30a32 0x2dc409581310082))))) (q (q (q (q (w 0x1e7407288471132 0x47e42e887b0ef6 0x2292040c4ed0101 0x20604081338cda) (w 0x2c2a02fcb7100bd 0xddc600870502d2 0x37c28c8aaf081e 0x2dc40ef88a500be)) (q (w 0x217443d88471132 0x47c00880811046 0x3f4164877b01fa 0x206008820080bf) (w 0x245a07ec01112bd 0x44244411f8022 0x52e00883c88293 0x2fd20a7c0110b7d))) (q (q (w 0x4465f41518022 0x57e0088d6e82b3 0x14420b4c0111bb5 0x443cc41738022) (w 0x5fe0088b8282fb 0x297a0c7c0110e5d 0x4435841918022 0x4d60088134835b)) (q (w 0x8da0ddc0110835 0x4413d41bf8022 0x77e00887668397 0x8208ac0110229) (w 0x29b43ce40118022 0x79662a805e8043 0x2dc40f2899b1149 0x1e7417f877b01ca)))) (q (q (q (w 0x7943db805e83cb 0x75c37785a080bf 0x97c0d182bc83af 0x1e40a081810b36) (w 0xb040e582c10dda 0x17c01088230232 0xe4c1e2818c8347 0x1264339857083cb)) (q (w 0xad448e863103ca 0xb040e38913056e 0x17c01088230232 0x208a0d1c1a303cb) (w 0x1e740d18a6d0022 0xbfc1cc401180be 0x1c2400841a38f3a 0x42c02f81a30232))) (q (q (w 0x4410d82d28023 0x46438481e508ce 0x46010882300be 0x17c5b8898705d9) (w 0x12bc43d80211046 0x7f417640118022 0x19b403988231302 0x17c0928c47114a)) (q (w 0x40c34d40218022 0x294010405f8212 0x304c11e40218022 0x84008846708ee) (w 0x119c2b9864080e7 0x4603980210022 0x84008857d00e5 0x191423381d68023)))))) (q (q (q (q (q (w 0x1ce33f81b70043 0x19b441040a58022 0x18e407e81588207 0x1d54061825f04b2) (w 0x21c20a80ef1186 0x9fc4588bfb09ca 0x2cac59c8033006e 0x6dc233847901b2)) (q (w 0x44093821b094e 0xde0db80108067 0x1df401b8b9f0ee1 0x2dc40198779014a) (w 0xde33f804a8067 0x216c0db8b9f10a5 0x445b8807310be 0xdc01040338066))) (q (q (w 0x44093821b0cfe 0xc0449c87908043 0x442948b71058a 0x1a1c365840c806f) (w 0x49c01b804b8a12 0x4401980210a52 0xdc025876e806f 0xcc0108529024e)) (q (w 0x19b444440218022 0x2e7c4db8b068067 0xb4c0a0815502ea 0x74233803308ee) (w 0x2092019c1b7059a 0x18201bc1b70a76 0x12e23381190316 0x86c0e88033006d)))) (q (q (q (w 0x12c1668b9d024e 0xcc08188a28067 0x2dc41668b9d0096 0x23fa019c0210022) (w 0x74166863b143a 0x84008803303a2 0x52c08b8bfa8043 0x440b280208067)) (q (w 0x2ce431c818a8043 0x49c10d84671656 0x440b08020806f 0x3a2010c1c90023) (w 0x37c094404b898a 0x181c38040618256 0x21e07d854680e7 0x21b444c88470976))) (q (q (w 0x25744508bd70022 0x11c45288a110ba 0x2963bd801110da 0x3662dc80f30c9d) (w 0x36421484050915 0xe6c44c812b0b72 0xc04404888717aa 0x2284008886d114a)) (q (w 0x1dec26081c901f6 0x444368047114a 0x16e432d8891014a 0xc040528809110e) (w 0x22844488047114a 0x21b2052c01110da 0x36642e80111c16 0x3a66408ab70261))))) (q (q (q (q (w 0x14645f18d7100e5 0x226442380211922 0x21b407d801110da 0x8403040738022) (w 0x444368899108e 0x1cc63f819906ae 0x211c06c8809110e 0x4443688a11132)) (q (w 0x208a010c77b014a 0x1ce008886d0242 0x122c1ba897f10b9 0x13cc09c801110da) (w 0x21340bf811f01f6 0x11c34184df1122 0x21ec3bd801110da 0xeba039c0730042))) (q (q (w 0x2582052c4ff0a02 0x39c06f869b1bf2 0x2264423812b162a 0x443bd88a110da) (w 0x217403988a50602 0x443bd886d01f6 0x86010887b00b2 0x1ce00881d510d9)) (q (w 0x3661d48c811bf5 0x4442e8e0d10d9 0x2a12079c77b10f6 0x13ec12e85470982) (w 0x3cc02388a501f6 0x21744368899108e 0x11e3bd887b0022 0x1ca079c15f1611)))) (q (q (q (w 0x1ce3bd879d01ca 0x21b207ec6491069 0x40e3bd801112ca 0x5e42298d790169) (w 0x1164132868900e6 0x11c08180631c3a 0x8416480210ef6 0x7d418784768043)) (q (w 0x18e0478140808f 0x1ce276857502f9 0x21b405ac6d110b9 0x3bc07141038022) (w 0x426340884d0396 0x5cc2f685d902a1 0x22943408109164e 0x40c15388911466))) (q (q (w 0x208c27d80210582 0x426008886d14da 0x4662768e4b1611 0x4243ce81030266) (w 0x13b407941219046 0x13ec5a2885c8253 0x4da099c01110da 0x1d5c0ba808b130a)) (q (w 0x22441ba84fb0266 0x21b442e82a70582 0x1e7409081030022 0x58a081c0210212) (w 0x50c276895718de 0xcec0b788a505e2 0xcac086866d0f3a 0x4443684fb14da)))))))) (q (q (q (q (q (q (q (w 0x42608188091046 0x19b43ce81191149 0x426411810914da 0x23c08ccbef02f9) (w 0xb041e741218582 0x97c04c80c28267 0x105420b841302b2 0x111409e883f0106)) (q (w 0xb040478121164e 0x1cc0c040838c8a 0x23c16081410106 0x1e740ba883c8107) (w 0x23c16081410c12 0x20c45285b90602 0x228401085130212 0xb240818809110e))) (q (q (w 0x20a443640838206 0x77a04cc0111046 0x4e4426831d038e 0x270c1918683123e) (w 0xbfc45082c109be 0x21ec04c80210f3a 0xb0409e40c38106 0xdac0d481828207)) (q (w 0x8404c8103107e 0x42452188868213 0x5ec3ab80c3114a 0x217445082c10282) (w 0x20c43d80990042 0x11e02381ca8187 0x11ac088827d01b6 0x26416080c3003a)))) (q (q (q (w 0x44400e40c38042 0x5dc084c13b0282 0x20c43d80c30243 0x30e01080990582) (w 0x50e160808f0279 0x14b43c28a2f1385 0x9345f783651af2 0xbfc3ab8143107e)) (q (w 0x2284160814102f6 0x30c177879d011e 0x8404c808310f6 0x8408180988187) (w 0x1fc07e86788207 0x9840d08003055e 0x9343448d79031e 0x30c1608103107e))) (q (q (w 0x84041887b0132 0x4ec0bb80468187 0x11ac088827d01b6 0x20c43d80c3003a) (w 0x8601080990582 0x840088bc100a5 0x34f43bc4047886e 0x440108053008e)) (q (w 0x191433f8a1e808f 0x1e543ad80fb06ea 0x840088053024e 0x3245f14047808e) (w 0x14c023876b0f1a 0x18ea023c0210022 0x11c041c67f059a 0x30dc3cd40478042))))) (q (q (q (q (w 0x191433f87b08133 0x30e093887306ea 0x214406180b9102d 0x440298047089a) (w 0x2ac43740478042 0x30dc055c01110d6 0x280445140b9808e 0x2ae02380ab0172)) (q (w 0x4405580990f1d 0x44500884e8133 0x11c04c885f0f1a 0x11347158860808f) (w 0x82023c0470022 0x11e023809982ca 0x2ae3be80351111 0x3d4689869b0d49))) (q (q (w 0x1db205cc99101fe 0x6bc5f140c383a6 0xb0c31d40db8022 0x3d601086870042) (w 0x36a07ec2c31719 0x2e3206dc04701ea 0x845368765059a 0x50206dc0db008e)) (q (w 0x36a07fc17b0116 0x35ea06dc04701ea 0x23bc5c640f58a26 0x3f43c38dd30eb6) (w 0x11c01080110f1e 0x14c437404781b6 0x10dc59e81ac80a7 0x36c0b2885481b7)))) (q (q (q (w 0x21cc44984ed024e 0x37b42ed40db824e 0x6b446d884d036e 0x11c00884ed0cfe) (w 0x31e406d41038042 0x217c023801100a6 0x3ec01081030a52 0x594010801100a6)) (q (w 0x13b40d640db8042 0x84041876a8207 0x2cf4081408381b6 0x5940414103886e) (w 0x113401080470206 0x217a041c01101b6 0x20c27d8165127a 0x8402980db089a))) (q (q (w 0x25ec1f740538022 0x8402388a309da 0xc4c010405380a6 0x1f3c175405380a6) (w 0x382041c60b045a 0x2f5c433882b09ee 0x36e0298011109e 0x2f5c06d825d01c1)) (q (w 0x14c4158867109e 0x38627d80db8022 0x20dc445808710a9 0x70406d8021024e) (w 0x14c18080e104ba 0x215c0648060810f 0x3840438c59127a 0x594029812501b6)))))) (q (q (q (q (q (w 0x3ec05240618042 0x20bc43a801110c2 0x268c06c408780c2 0xc04043842f01f6) (w 0xdd443a882f00a6 0x184439801110c2 0x1844288021024e 0x49c0b68872810f)) (q (w 0x21c00888610042 0x840b2806110a2 0x223c50388d880c3 0x444358021024e) (w 0x840b2806110f2 0x21e0db885280c3 0x4406184fb0899 0x1af404340a580c2))) (q (q (w 0x14c0108301127a 0x2940088061089a 0x1d92043c02102ca 0x261409e40a583f6) (w 0x146425c8929003a 0x281c3bc82cd09f6 0x21c0108127111e 0x44030844d0186)) (q (w 0x14a030c02102ca 0x3f440a40878cda 0x206a064c0210022 0xa0a06cc12701fa) (w 0x1a1c5c681930586 0x32406c84e106ea 0x840238061010e 0x32407e88128193)))) (q (q (q (w 0x21e0108061010e 0x1d92064c2cd0321 0x21c064866d01fa 0x18402980470042) (w 0x230c3aa40538132 0x138408086870326 0x21e064877910b6 0x21c41082c301e9)) (q (w 0x184029801110d6 0x840b28021008e 0x1bc2008c02102c2 0x13e437540218a2a) (w 0x19c1d4404789ea 0xfa030c37900a7 0x2fc449e898909e6 0x1240158645086e))) (q (q (w 0xfe008800d048a 0x199c227821d00a5 0x223408080df054a 0x2094437826b0092) (w 0x10dc5f8800d007e 0x24c37f403f8022 0x37c03a83dd0d52 0x2574250801f0862)) (q (w 0x34017848f038e 0x226c01f843717e2 0x2e2024c0110736 0x3945f1813100d6) (w 0xd64444405397e2 0xa4c029807508a2 0x71c21b8bf112ba 0xfc024889310de))))) (q (q (q (q (w 0x441cd889b001a 0x226c5f88460807f 0x2da01fc03f0736 0x21ac44a8843155e) (w 0xbc00888a3001a 0x44006803f10d6 0x1262478892807f 0x1d2043c23f0f3d)) (q (w 0xdd4111805315f6 0x14e4ae843717e2 0x37c35082d51b69 0x21bc00f843101ce) (w 0x3449e895d00a6 0x1845f8839b1136 0x14e008803f086e 0x3402983fd10d5))) (q (q (w 0x3a438240538022 0x6c21880f1077e 0x226c4ae84bb155e 0x20ac21b80610736) (w 0x340298e0b10d6 0x118200dc011007e 0x129443e882f10ea 0x6c0088879001a)) (q (w 0xdd463288b68037 0x341be876c807f 0x6e00d876f0022 0x158a029c4bb0a2d) (w 0xac2018c5610062 0x5a41fc40618386 0xbc44538815003e 0x20ac433886f123e)))) (q (q (q (w 0x118200fc011001a 0x1d6006882b10ce 0x219400f80938022 0x7e008800d0036) (w 0x21bc48f82f10159 0x44006882b10ce 0x218a049c01b0126 0xc9c1288ac90376)) (q (w 0x247c178833b0682 0x34415886710de 0xfe400880750022 0x7c04980e701be) (w 0x7e008801b001a 0x7a03ac62114b9 0x824305409383aa 0x10bc2dd83e3118e))) (q (q (w 0x1c541df8db5076a 0x32042808ab70d42 0x3ec4b2818700ce 0x144c1ac8889191a) (w 0x39c2658279005e 0x11fc02480e501be 0x6c00f80930022 0x259403a8a0c8037)) (q (w 0x132c2ea80fb00eb 0x6e00f801b0022 0x26640d83591031 0x24c17485ad08c1) (w 0x4200dc01b003e 0x210c036401f801a 0x21ac01788a3112a 0x6e008801b003e))))))) (q (q (q (q (q (q (w 0x1db2049c00d10d5 0x4400d80ad801a 0xc041ac81b4816f 0x1dcc05b84350efa) (w 0x4205cc01b0ef2 0xc0411740c9815a 0x2e43bc83ad000a 0x6e00d80b70022)) (q (w 0x205205bc00d10c9 0xa9c05b40b9801a 0x219a06cc01b0022 0x3443740db801a) (w 0x11fc153804881c3 0x366008801b01b2 0x2182074c4650a89 0x20ac03640f5801a))) (q (q (w 0x4400685fb10ce 0x1b9207ec0d90036 0xd0415f80df065a 0x230c0338af10676) (w 0x3ec4b281d5025a 0x36400d85fb0602 0x9ac22e40d981fa 0x12ec074809c81fb)) (q (w 0x9b444f8d1506a2 0xde41a78234813b 0x1b6437a86a11902 0x99c58440e98dba) (w 0x1b2414585628207 0xcfc3508227045a 0x1ec64380f10eee 0x4ac098806700d6)))) (q (q (q (w 0x4406d80d91762 0x1ee006882a80d7 0xcec114832701d1 0x7c08140e98682) (w 0x39c06f80e905e2 0x4406d807b01c2 0x7c14f84ac81d3 0x8441a082051596)) (q (w 0x4407080e905fa 0x36c03d806b00da 0x4406c801b0bf6 0x1b6122882480d7) (w 0x3a6184843f0bc9 0x179a078c5fb03c5 0x347c11986d30e5a 0x23443598ae50aca))) (q (q (w 0xdd407883b90696 0x36400d85fb00d6 0x36600880ad00d7 0x1ac00d82a70ee5) (w 0x24c40838c0081e3 0x1d4c2de8b350052 0x82014c00504d6 0x22dc506854115f6)) (q (w 0x84682410386ea 0xdd44cd82890043 0x32940108d2a820f 0x41c0668375043e) (w 0x2c7a088c0050206 0x17b4088809b0082 0xdd41b383d70026 0x196a04dc0050206))))) (q (q (q (q (w 0x10b426083a507be 0x57404d8770825b 0x6c3ba80290eca 0x4b400280a7002a) (w 0xdd403583ad0602 0x5600880f101b2 0x2b6c57f89250511 0x22a445b862508c6)) (q (w 0x29c0968015008e 0x441d6830106ea 0x1ac00280f101b2 0x19da00ac01b0bf6) (w 0x288c2f081b91b7a 0x3bc14f8771165a 0x543b78689007e 0x6c014876502ba))) (q (q (w 0x36403583ad0eea 0xeb415f801101e2 0x5600880d900d6 0x4c200dc4e900a9) (w 0x218a014c12b0082 0xdb41404047801a 0x4400f8049002a 0x1ae06d840680ab)) (q (w 0xeda04dc6f90701 0x2b3c1c040d984f2 0xbcc07e40f18a7a 0x2cbc14d80a305fa) (w 0xc9407e414384d6 0xd0419d894d040a 0xa6c05180ed0286 0x219a076c26b165e)))) (q (q (q (w 0x53402340fd84f2 0x55c0128027164a 0x13b442781310052 0x532012c011005e) (w 0x1b3404d402989da 0xa4431834f1396 0x213c07680250862 0x3cc4358011005e)) (q (w 0x1b4017808709da 0x4407e821701da 0x4400f802f1056 0x1532012c055002a) (w 0xa1437a8b25128e 0x4e2014c53d1a4e 0xd7405f409b8f9a 0x22f434180770a5e))) (q (q (w 0x12940f0802f011a 0x9403bc011001a 0xf6419d4025802a 0x1ddc014869b1946) (w 0x37c1b18889069e 0x3ec4b281d511da 0x2274425801510be 0x4402a802501c2)) (q (w 0xa6006884e804b 0xa202ac00d0f1d 0x4400a80b706da 0x2462d6809081e7) (w 0x3ce012801501e6 0x14f42dc8acf0139 0x37c2608363008e 0x1ec17c83511a2a)))))) (q (q (q (q (q (w 0x3c40ce409d8022 0x1b5437e86cd0686 0x1ec014809d0dba 0xd0415f80ed0452) (w 0x541808c010b5a 0x1ee00880f3004a 0x27627c85ab0a39 0x1ea05dc0bb08d9)) (q (w 0x1ee01280150122 0x1e0428085c10ca1 0x1c400480450916 0xcec1258c970d4e) (w 0x32340118961057e 0x259457881d501f6 0x2618089370b5a 0x3ec15f86b300c9))) (q (q (w 0x39c2d6830115e2 0x54012800901be 0x256c327400983aa 0x2fc0238355108a) (w 0x13841ae814d08fa 0x540148055001a 0x2401283010022 0x1ec00880f501ca)) (q (w 0x188c01840238012 0xc9c2f482890bfe 0xd0419d80e90496 0xb24435836d016e) (w 0x36c18084af124e 0x8c01480f50022 0x4400a807b0012 0x8e0648009804a)))) (q (q (q (w 0x2400a82c90ed5 0xd8c1f28770804b 0x8c00a876b075a 0x2401287790022) (w 0x561b1876a8013 0x8e1f380d510dd 0x7c43582a710c9 0x11605b8010804b)) (q (w 0x17ec1f28c1d10dd 0x9400483e710c6 0xd64022401f803e 0x740cb401f803e) (w 0xac4134827d050e 0xd0419d82470646 0x208418082c1038e 0x7600482a71146))) (q (q (w 0x7414d82a7149d 0x76008801f005e 0x11fc03683e51031 0x24dc3a640258022) (w 0x21a022c30107ca 0x1d6412a8a3f0322 0x11fc16080ff008a 0x1160088009005e)) (q (w 0x7402288290049 0xd64004801f0152 0xb2435e888e803b 0x7c23f80490602) (w 0x11600e887f0022 0x254032c38d06a5 0x2409280051206 0x1c4090879480e3))))) (q (q (q (q (w 0x185457882bf118e 0xb0407f874f1802 0x24054888b1036 0x11442a847f0092) (w 0x4400e887f003e 0x324c026804280e3 0x32d40cc8549000e 0x2534493810f0416)) (q (w 0x11442a807104d6 0x222c092800510fe 0x7402483010012 0x1e008801f08fe) (w 0xb7c30f83b115fd 0x231c64b86c70e3a 0x1d3c32e8c01057e 0xc0444582c101fe))) (q (q (w 0x11fc00385430092 0x7c00e80090152 0x20a440d40078022 0x1e00f801d000e) (w 0x24092800501ed 0x1c0200ec0110126 0x147c27b845115c6 0x1400e8bab0a3a)) (q (w 0x71c0048047024a 0x441538093086e 0x441b680b90052 0x15740038359076e) (w 0x1b7c53e885a803b 0xab419d8229093e 0xc045788961057e 0x2cc0048125000a)))) (q (q (q (w 0xa9c27d8bc11922 0xbc2ae80071076 0x110a00ec011003a 0xdb400e401f992e) (w 0x15742918006803b 0x36c2254043803a 0x4400e855d0086 0xa1c10f8288803b)) (q (w 0x2332021c009024a 0xac305833500be 0x19ac04985b7086e 0xbcc13386d91612) (w 0x24092800505e2 0x441358b2f10ce 0x19b443788a70c8a 0x44014801d016e))) (q (q (w 0xbf4453402b9052 0x10c151402b8056 0x9ac1a2832b037a 0x190c43740458602) (w 0xa4015804510c2 0x4400e8829016e 0xf9416480928057 0x240158035008e)) (q (w 0xe12022c0111052 0x32d40048125000a 0xbc4060404d84d6 0xd5419586270676) (w 0x13b4484847d08be 0x114437804d010e 0x11c29e881f10ce 0x9ac004802b006a))))))))) (q (q (q (q (q (q (q (q (w 0x4400e8829016e 0x11608480088057 0x6542a48c050005 0x1bc42a404d850e) (w 0x494002888b000e 0x17e180801d0012 0x324412e809d14a9 0x14f406284fb15e2)) (q (w 0x1c60048125000a 0x10411a801901d5 0x2ea000c0cd0002 0x408880430042) (w 0xdd4081812d020e 0x60048125000a 0x258404e83f30491 0x2f045788c9104ba))) (q (q (w 0xc04038800109f6 0x240928005014e 0x17c008802f1076 0x13841aa8c3e8003) (w 0x6600481f302ee 0x1724463832700c9 0x1a2400c87871206 0x2409280051042)) (q (w 0xadc3128ccc8033 0xcec1238323009a 0x8cc00c82c112c2 0x2cb45118b850372) (w 0xc0429e80c50d7a 0x5c200cc3750012 0x8bc10685010bce 0xc040048125000a)))) (q (q (q (w 0xecc366872519be 0xdd400c82bf0692 0x66008802f1076 0xb7a010c8c90ced) (w 0x1784018861b0a7a 0x1c744c980210083 0x216c64b868900fe 0xd041918255049e)) (q (w 0x1d1c30a8af10676 0x6440982c101fe 0xc04008802f1076 0x17c00083e70012) (w 0x356a000c02b0012 0x337c6488aed0526 0x49400284fb150a 0x441ba80d90012))) (q (q (w 0x1b3c68f803e8033 0xc8c31088c71a8a 0x1724106824f04aa 0x5dc3cf882d147e) (w 0xf9c07f80450eb2 0x217c16083750032 0x402480d900da 0xbc015801d0012)) (q (w 0xb2441040018022 0x401a802b004a 0x12e408c40198012 0x24092800503b6) (w 0x10ac00f40258602 0x9427c851d0852 0xcec15f883b0452 0x23c0178bd512c2))))) (q (q (q (q (w 0x2416083010022 0x954164879a803f 0x30f2012c2ef0e72 0x15940dc83890a4e) (w 0x178439685e706f6 0x93c29e80310dbe 0xfe3aa888515e2 0xb2401f83e50acd)) (q (w 0xc8c114883b004a 0xbc015833b0682 0x1c0228301006a 0x7c1f382c101fe) (w 0x2400c80110002 0x240ba803a800f 0x26442ce8d388033 0x20b46c18a3f0676))) (q (q (w 0x144c04e80190f3e 0x14f40048125000a 0x228c00e80490eee 0x1d6200cc011005e) (w 0xbbc07f879f1aa2 0xb24451801907ce 0x1b405582c1008a 0x494000800701b2)) (q (w 0x44017802b0012 0x494002806e8003 0x401488670012 0x82003c3010022) (w 0x1c74020867b0a42 0x93c0498c970d12 0xcec1a0832304aa 0x1143a4861515e2)))) (q (q (q (w 0xc04003886101fe 0xac40a82c110ce 0x7400080b70012 0x2d6c17040078022) (w 0x6c4356884d063a 0x262c20c809f0c1e 0xbfc19d832314f2 0x153c34081290f1e)) (q (w 0x3c2b740198c8a 0x3e2768175026e 0x92c24e8bab1a71 0x264449e851f04a2) (w 0x1e3c17f8a3f0676 0x2f643a4808b001e 0x144c00c8093086e 0xb044338125000a))) (q (q (w 0xa4004802b102a 0x21bc3228011003a 0x26a007c001000e 0x1a0c48f8191109a) (w 0x3c4308023011a 0x74008800710de 0x2401588150582 0x146c33e40078002)) (q (w 0x2fbc2f086010972 0x4cc193856f0062 0x28fc19d82510646 0x144c039878f05fe) (w 0x1ddc43780770c8a 0xb2429e809307ca 0xe6c01a808f008e 0x7405b8867000e)))))) (q (q (q (q (q (w 0x440a82c10022 0x4400680090056 0xd41ed80328003 0x1e00089f108ce) (w 0x413189c50309 0x27c40d58bfa8013 0x2423388ff0036 0x2600080d3001a)) (q (w 0x3e00083191831 0x24069802f0965 0x1a2c13140118002 0x1f2c70d40198002) (w 0x2d200cc0010032 0x660e98019006a 0x400c89c51739 0x283462588908033))) (q (q (w 0x217422f8823021a 0x175c1378a25026a 0xd400c83e709be 0x24008800103a6) (w 0xe4004c00101a6 0x6615d83f08023 0x38423f801100da 0xbc05640118002)) (q (w 0x1aa00ec0090022 0x7600e8011005e 0x2e200fc0010031 0x4400e801f005e) (w 0x240db877a8023 0x9a45c340098022 0x5ac00f8823052e 0x440048001036e)))) (q (q (q (w 0x4400f88231c96 0x12a46294009836e 0x27c40d38013031a 0x1e163800711fe) (w 0x4600084b30ed9 0x7bc000816b000d 0xc02e813c800f 0xdac10a818d00f2)) (q (w 0x69c23c82770642 0xa6440082950322 0x5ac004864d058e 0x148c25940038002) (w 0x4003800307ce 0x346ec876c803b 0x841ac87728043 0x5600e877b002a))) (q (q (w 0xfaa00ec10d18f1 0x8e53480218656 0x5414f8895080d 0x5e00b8602804b) (w 0x215c326829b0195 0xc6010806a8057 0xc41838aa5002d 0xa6c051864d0056)) (q (w 0x54012800906c6 0xae07c8014802f 0x19c0058273170d 0x28c097812b11da) (w 0xac404885d0536 0x12c0008017002a 0x21ec40480250012 0x29a40044025802e))))) (q (q (q (q (w 0x21b401287b70f3a 0x40d34025802e 0x94718885c8057 0x224419580151012) (w 0x1d9200ac359002e 0x292003c01f000e 0x5e00085430032 0x6600080190ec9)) (q (w 0x31dc096802702a5 0x88c02983750752 0xd64410881b086e 0xf9c178829f103a) (w 0x243400188030532 0x40b580090a86 0x4400b80050032 0x2e2001c015000e))) (q (q (w 0x6bc03a4005802a 0x150c04c847f0146 0x5400283631026 0x1e82001c01f0006) (w 0x208a002c1d515e2 0x6dc0018015003e 0x1e00082908007 0x1d8a004c0010529)) (q (w 0x414b40118002 0x5e0008298802b 0x9d200cc0010335 0x413b401f8002) (w 0x9e0008318804b 0xdfa018c001062d 0x40a440338002 0xe60008252806b)))) (q (q (q (w 0x53a005c0010015 0x435b403b8002 0x10600087bc807f 0x197a021c0010ff1) (w 0x425140458002 0x12e00084748093 0x73a026c0010f8d 0x406840538002)) (q (w 0x17e00081f880bb 0x692032c001058d 0x415d406f8002 0x1ce000819e80e3) (w 0xf4203ac00103b9 0x422440778002 0x1ee000811c80f3 0x61203fc0010229))) (q (q (w 0x89404040018002 0x22e07a887a810f 0x5dc22380970275 0x2a4045408d80ca) (w 0x1bc00440918ede 0x63408d804480df 0x7c038807b00de 0x1ee03283ce808b)) (q (w 0xfc0c6815b07d1 0x4145fd81170226 0x1944e488ff08ce 0x10c03b818c807f) (w 0x2561d6877a8087 0x2282036c06d1045 0x18cc595409787fa 0x221c25688888133))))))) (q (q (q (q (q (q (w 0x276c306409b8006 0x2760018467095e 0x64204fcc5502cd 0x6ac09e40a580ca) (w 0x14c1648b88814f 0x1a3c26f8b931196 0x42029c00300ca 0xfa40d540a985e2)) (q (w 0x1b0c00c40ab8276 0x1dea00cc02d0d3e 0x2dd2016c05f00ca 0x11c29188710322) (w 0x18a023c00300ca 0x11c3b8406380ca 0xc443800d0136 0xc44080ce808f))) (q (q (w 0x2064006809b008e 0x11e00180a3110e 0x26e03280ad0059 0xa44b88bab00b5) (w 0x1b5437182570592 0xbd418189b50eee 0x36c0498055114e 0x2282059c0a30172)) (q (w 0x3d205ac0c30216 0x13405a80b3013e 0x38a04fc0470136 0x43404884fb0592) (w 0xbc04b806d00a6 0x12c04f847f012a 0x9a462f813c80a7 0x1f4006876d0022)))) (q (q (q (w 0x1f604d80430172 0xdcc28f849d0de5 0xa421b893d027e 0x14f4051809100fa) (w 0x247c05c804701b6 0x15419588a705e2 0x25e04d804d0172 0x7f431a80010081)) (q (w 0x1dec23381ef0c8a 0x2d6c04d80970186 0x2eca000c0030aba 0x204050801b04b2) (w 0x944c0807308ee 0x4400b80570c66 0x23c032804d0086 0x11f41b081b0802f))) (q (q (w 0x303200dcb2708ee 0x6c1e08445015e 0x5c01a803104b2 0x50403d81810246) (w 0x24400e885d011e 0x134000802f08fe 0x2540368c1d00ca 0x14c2fd800108fe)) (q (w 0x262000c0030096 0xc032801100ee 0x6e03580b8802f 0xbc13c847300d9) (w 0x4092801b08fe 0x9a45c388228063 0x2d6c2338635006b 0x229432280010aba))))) (q (q (q (q (w 0x6001803110da 0x6ca020c05910f5 0x208c45280010c86 0xbc403e40018062) (w 0xc605c832b0676 0xbdc05889730801 0x2e1419589b506ee 0x14f405180310052)) (q (w 0x11c05c80db0002 0x64453480548063 0x2e401880f500a7 0xc604d8001015a) (w 0x26c0478b55014d 0x15e018886d0ef6 0xfc47f821b09e1 0x144c02b805983de))) (q (q (w 0x1dec000864d0aba 0x51a02bc03110da 0x35c01c80130a5a 0x86c28481ef11fe) (w 0x22c04680ab095e 0xc43bd886d00ae 0x33a018c55d0136 0x405180b901b6)) (q (w 0x41447f40578062 0x1ee534879c80d7 0x4436844100d6 0x1b6203ec0571046) (w 0x546408073010e 0xbc4182826904e6 0x2a4c58e833b170e 0x2d6c233805d0656)))) (q (q (q (w 0x226400080a30aba 0x15c42e886d1046 0xc6001803100fa 0xd540c48aa10ef1) (w 0x1e41eb847d0026 0x148c04884e106ba 0xc402380010a7a 0x176291809080af)) (q (w 0x15c3b580650322 0x15e0188dd90062 0xb2418a86bd0f35 0x2d4c134875b00ca) (w 0x1e3203ec32b1082 0x15c03e8dd914d2 0x15e02380310002 0x20844ac8b5d0e81))) (q (q (w 0xc03182c902ea 0xddc49e86ea80c7 0x204c5c284fb1756 0x28c0c8809100c6) (w 0x11c01880010a7a 0x18e02b876500ca 0x2e143668a4d18d5 0x167436a86dd06ea)) (q (w 0x1ddc1a08af114c6 0x1af44108b530592 0x207403187871456 0x193429e80a300ae) (w 0x15e01880470002 0x18e011881d0111 0xd741eb81890025 0x28c41081f11026)))))) (q (q (q (q (q (w 0x14f427083a309c2 0x4e0118063102e 0xcdc1a7859d0009 0x4c3c38a2b1282) (w 0x28c02b8023103a 0x11c000864d0a7a 0xe44d540018062 0xcc40304005831a)) (q (w 0xca009c071003e 0x14408f8073037e 0x140e282b50562 0x1c400f806f0076) (w 0x2d6c00080058026 0xe52000c0030aba 0x10c13482a1007a 0x2c417882f50022))) (q (q (w 0x15419588a7136a 0x406d8815009a 0x1d22009c00d0136 0xb240ba8093136e) (w 0x8c5a980548047 0x21bc047832b0282 0x11bc15380928047 0xa4029809101b6)) (q (w 0x26c009886f0046 0x440a80b70eda 0x1dca009c00d0146 0x1e402e402386da) (w 0x1e4a011c0010046 0xbc025802300fa 0x1f443f40238006 0xdb4001802f0096)))) (q (q (q (w 0x8e000802302aa 0x8c014c36d1035 0x4a011c0130002 0x170c26440318a46) (w 0x140427f86590cae 0x4341958bf7118a 0x5c3c9879705e2 0x28c0188091014a)) (q (w 0x8c009802f0096 0x2dbc47b40318006 0x140427f85b1170a 0x2fdc462862304e2) (w 0x12c086832b1082 0xc3ba8771005e 0x4c05180310ed6 0xa9c41040318046))) (q (q (w 0x24427d893d0067 0x1d944098787014a 0x4c00080311036 0x12c53480238046) (w 0xca018c013005e 0xc440c881b0d7a 0xbc0258023060e 0x4e00180010026)) (q (w 0x734172401b8036 0x2c2318a9918ea 0x4bc47683eb05ae 0xe6c05181010256) (w 0x189435a86968047 0x37416b8c93054a 0x4ac0978b6f11da 0xe6c05181010046))))) (q (q (q (q (w 0x4c00d80010052 0x4c010801a8047 0x31c15388848043 0xe7c024888110fe) (w 0x189434b81cd0706 0x1b2437c82a50c46 0xb5c3ef86991926 0x4bc5b788ed01ba)) (q (w 0x408080210256 0xc009801b0146 0xe8404186048043 0x2c0c38a990a02) (w 0x7544b288ed00ce 0x20844ac887701f6 0x4c00d80a3054e 0x440d8819103a))) (q (q (w 0x84409800d00da 0x193a005c0030046 0x25644a788770032 0x1f3c11482a71042) (w 0x2c4a0830716a6 0x207440c881b00da 0xc000800d0042 0x415388908017)) (q (w 0xbec012831e801b 0x7f401c806f164e 0x23fc00b8b2b1826 0x21b401f846703de) (w 0x144c001877b005a 0x2c000889106da 0x4c04e808a8027 0x2c43680011122)))) (q (q (q (w 0x66220806a8027 0x26d41828abd0a95 0xcac07c833b163a 0x2c44c88230a72) (w 0x17ac03f88a50bf6 0x2244436801910ba 0x1ec00980010016 0x17ac03f88a51046)) (q (w 0x4005889110da 0x1cc01a80148037 0x12ac0078027185a 0x6c43680130c8a) (w 0x2292007c0030016 0x22c42e800f08de 0x226405187b70032 0x6c450886d1046))) (q (q (w 0x1a4436400f8016 0x16a009c00b0036 0xbd4125895d0862 0x22c45389b50606) (w 0x208c44c80a318aa 0x6c007879d1142 0x21b4452801310ba 0x208c007807b0016)) (q (w 0x208c291800f8016 0x290c45240138016 0x217407f86430eae 0x1dec15388a106da) (w 0x22444118887005a 0x2c009887b0002 0x2c00640198006 0x4940098040801b)))))))) (q (q (q (q (w 0x6e005800d0032 0x2a40a281d9009d 0x11ac23481b1002a 0x5e405e8aa70c66) (w 0xcec46182f10eae 0x217400c800d0202 0x1384411800f0036 0xc005801310f6)) (q (w 0x1ec00588230656 0x4c43d8643114a 0x12005c00b1046 0x36001800596b6) (w 0xac43e280730011 0x1c400f800d038e 0x6fc03b40098016 0x360388311010a))) (q (q (w 0x1c0c68051037d 0x2754038801f0056 0x47c039800d008a 0x22440e382b50562) (w 0x2c00f80710012 0x16406140018002 0x5945c68637024e 0x214a003c05f173a)) (q (w 0x260018819003a 0x117c50686bd10b5 0x11fc07781231656 0xe4417880090006) (w 0x30dc42a4009971a 0x1c1c88009111e 0x59400b8b9d0096 0x17c5c68b29024e)))) (q (q (q (w 0x402f813d0002 0x1e000805f00ea 0xc31b80370185 0x1d940938773003a) (w 0x1c0b2876b0ede 0x402f8b8d0002 0x260018036800f 0x148c427400b824a)) (q (w 0x59400388130016 0x2e34428400b8002 0x402f81650016 0xbc413480108017) (w 0x1c195833b170e 0x1542006c00100be 0x49400688210012 0x402f8b29000e))) (q (w 0xb42004c00b0736 0x2182006cb8d024a 0x205c439800d0baa 0x1c0938009171a) (w 0x2c1cd800100be 0x40938004800f 0x3000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h15 h16 h20 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h116 h122 h123 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z2869⟩,⟨⟨Z179,Z4142,Z179,Z179⟩,Z1288,Z2181,(R u127 Z3292 127)⟩,⟨Z522,(R u32 Z1513 32),(R u15 Z2400 15),Z3661⟩,⟨(R (R Z827 u79 79) u96 96),Z1787,(R u116 Z2681 116),Z3942⟩⟩,⟨⟨⟨Z35,Z4061,Z35,Z35⟩,(R u85 Z1111 85),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R Z298 u69 69),Z4162,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3325⟩,⟨(R Z560 u79 79),(R Z1550 u96 96),Z2465,Z3816⟩,⟨Z921,Z1825,(R u116 Z2697 116),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),Z2042,(R u57 Z3112 57)⟩,⟨Z401,Z1428,Z2343,Z3447⟩,⟨(R (R Z617 u74 74) u108 108),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2537,Z3902⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),Z2768,Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R u57 Z2076 57),Z3200⟩,⟨Z465,(R u85 Z1478 85),(R u106 Z2368 106),Z3545⟩,⟨(R Z720 u74 74),(R u106 Z1749 106),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3922 u20 20)⟩,⟨(R u116 Z1035 116),(R u37 Z1913 37),Z2806,(R Z4022 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4046,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1079 21),(R u37 Z1974 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z183,Z4146,Z183,Z183⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3298 127)⟩,⟨(R u15 Z529 15),Z1518,(R u127 Z2414 127),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),Z1798,(R u116 Z2685 116),Z3947⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),Z2019,(R u121 Z2939 121)⟩,⟨(R Z323 u5 5),Z1368,(R u101 Z2304 101),Z3352⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u32 Z1558 32),Z2475,Z3823⟩,⟨Z925,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1190 32),Z2046,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z405,Z1435,(R Z2351 u42 42),Z3495⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1677 1) 37),Z2560,Z3908⟩,⟨Z980,(R u101 Z1894 101),Z2777,Z4006⟩⟩,⟨⟨⟨Z154,Z4128,Z154,Z154⟩,Z1235,(R u121 (R u106 Z2096 106) 121),(R Z3207 u122 122)⟩,⟨Z476,(R u85 Z1487 85),(R u106 Z2372 106),Z3602⟩,⟨(R u15 Z743 15),(R u106 Z1756 106),(R u116 Z2623 116),Z3927⟩,⟨(R u21 Z1049 21),(R u101 Z1934 101),(R Z2832 u63 63),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R u116 Z2890 116)⟩,⟨⟨Z191,Z4151,Z191,Z191⟩,(R Z1336 u122 122),(R (R Z2217 u108 108) u123 123),Z3307⟩,⟨Z541,Z1533,(R Z2430 u79 79),Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R u116 Z2689 116),Z3952⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),Z2024,(R u121 Z2943 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1389 u123 123),(R u101 Z2317 101),Z3382⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u127 Z1597 127),(R Z2483 u108 108),Z3866⟩,⟨Z929,(R Z1866 u108 108),(R u101 (R u85 Z2742 85) 101),Z3991⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4105,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1197 32),Z2052,Z3167⟩,⟨(R Z429 u137 137),(R Z1442 u96 96),(R u106 Z2356 106),Z3505⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3912⟩,⟨Z985,(R u101 Z1901 101),Z2794,Z4010⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4133,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1248 57),(R u121 Z2109 121),(R u127 Z3251 127)⟩,⟨(R u15 Z513 15),Z1500,Z2379,Z3635⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1770,(R Z2646 u123 123),Z3932⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),Z2842,(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z2909⟩,⟨⟨Z285,Z4156,Z285,Z285⟩,(R (R Z1340 u74 74) u122 122),(R Z2222 u123 123),Z3319⟩,⟨Z548,Z1545,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3747⟩,⟨Z903,Z1817,(R u116 Z2693 116),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),Z2029,(R u116 Z3096 116)⟩,⟨Z372,(R Z1393 u123 123),Z2329,Z3412⟩,⟨(R (R Z613 u74 74) u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2487 u108 108),Z3896⟩,⟨Z936,(R u37 Z1878 37),Z2764,Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),(R u106 Z2362 106),Z3521⟩,⟨Z700,Z1725,(R u116 Z2583 116),Z3916⟩,⟨Z1026,(R u37 Z1907 37),Z2798,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z175,Z4137,Z175,Z175⟩,(R u121 Z1271 121),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u15 Z518 15),Z1507,Z2387,Z3644⟩,⟨Z818,Z1775,(R u116 Z2677 116),Z3936⟩,⟨(R u85 Z1065 85),Z1957,Z2855,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R u37 Z1969 37),Z2875⟩,⟨⟨Z180,Z4143,Z180,Z180⟩,Z1293,Z2183,(R u127 Z3293 127)⟩,⟨(R u15 Z524 15),(R u32 Z1514 32),Z2409,Z3663⟩,⟨Z830,Z1788,(R u116 Z2682 116),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),Z2016,(R u57 Z2927 57)⟩,⟨⟨Z300,Z4163,Z300,Z300⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3327⟩,⟨(R Z564 u79 79),Z1553,Z2469,Z3817⟩,⟨Z922,Z1831,(R u116 Z2699 116),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),Z2043,(R Z3129 u63 63)⟩,⟨Z402,Z1429,Z2344,Z3488⟩,⟨Z618,Z1659,Z2541,Z3904⟩,⟨Z967,(R u101 Z1890 101),Z2770,Z4002⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,Z1224,(R u57 Z2080 57),Z3204⟩,⟨Z470,(R u85 Z1481 85),Z2369,Z3546⟩,⟨(R Z722 u74 74),(R u106 Z1752 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3923⟩,⟨Z1036,(R Z1931 u166 166),Z2812,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4047,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z184,Z4148,Z184,Z184⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3301⟩,⟨(R u15 Z530 15),Z1519,(R u127 Z2416 127),Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),Z1799,(R u116 Z2686 116),Z3948⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4083,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1132 21),Z2020,(R u121 Z2940 121)⟩,⟨Z332,Z1373,(R u101 Z2307 101),Z3353⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 (R u15 Z1559 15) 32),Z2476,Z3824⟩,⟨Z926,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37),Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1191 32),Z2047,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z406,Z1436,(R Z2352 u42 42),Z3496⟩,⟨Z651,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨Z981,(R u101 Z1895 101),Z2778,Z4007⟩⟩,⟨⟨⟨Z156,Z4129,Z156,Z156⟩,(R u57 Z1239 57),(R u121 (R u106 Z2100 106) 121),(R Z3209 u122 122)⟩,⟨(R Z481 u42 42),(R u85 Z1488 85),(R u106 Z2373 106),Z3613⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u106 Z1758 106),(R u116 Z2626 116),Z3928⟩,⟨(R u21 Z1052 21),(R u101 Z1935 101),(R u127 Z2837 127),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u116 Z2898 116)⟩,⟨⟨Z258,Z4152,Z258,Z258⟩,(R (R Z1337 u74 74) u122 122),(R (R Z2219 u108 108) u123 123),(R Z3316 u96 96)⟩,⟨Z542,Z1536,Z2435,Z3743⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R u116 Z2690 116),Z3953⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),Z2025,(R u121 Z2944 121)⟩,⟨Z353,(R Z1390 u123 123),(R u101 Z2320 101),Z3384⟩,⟨Z596,(R (R Z1600 u79 79) u96 96),(R Z2484 u108 108),Z3868⟩,⟨Z930,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101),Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1198,Z2053,Z3178⟩,⟨(R u65 Z443 65),(R Z1445 u96 96),Z2358,Z3506⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R u116 Z2568 116),Z3913⟩,⟨(R u116 Z1019 116),(R u101 (R Z1904 u69 69) 101),Z2795,Z4012⟩⟩,⟨⟨⟨Z172,Z4134,Z172,Z172⟩,(R u57 Z1251 57),(R u106 Z2148 106),(R u127 Z3257 127)⟩,⟨Z515,(R u32 Z1501 32),Z2382,Z3637⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1771,(R u116 Z2674 116),Z3933⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),(R u127 Z2849 127),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨Z287,Z4157,Z287,Z287⟩,Z1341,Z2276,Z3321⟩,⟨Z554,Z1546,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3756⟩,⟨(R Z904 u20 20),Z1818,(R u116 Z2694 116),Z3957⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4091,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1159 85),Z2030,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R (R Z375 u16 16) u136 136),Z1422,Z2332,Z3415⟩,⟨(R (R Z614 u74 74) u108 108),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2488,Z3899⟩,⟨Z954,(R u37 Z1880 37),Z2765,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,Z2058,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u74 74),(R u21 Z1452 21),Z2365,Z3522⟩,⟨Z713,Z1728,(R Z2592 u122 122),Z3918⟩,⟨(R u116 Z1030 116),(R u37 Z1908 37),Z2802,(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z176,Z4138,Z176,Z176⟩,(R u121 Z1274 121),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u15 Z519 15),Z1510,(R u15 Z2389 15),Z3645⟩,⟨Z821,Z1782,(R u116 Z2678 116),Z3937⟩,⟨(R u85 Z1066 85),Z1958,Z2859,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4044,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z181,Z4144,Z181,Z181⟩,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3295 127)⟩,⟨(R u15 Z525 15),(R u32 Z1515 32),(R u127 Z2411 127),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u116 Z2683 116),Z3944⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,Z2017,(R u57 Z2928 57)⟩,⟨⟨(R u15 Z305 15),Z4165,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3328⟩,⟨Z565,(R u32 Z1554 32),Z2470,Z3820⟩,⟨Z923,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2700,Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,Z2044,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z403,Z1430,Z2345,Z3489⟩,⟨(R u15 Z621 15),(R u37 (R u1 Z1666 1) 37),Z2548,Z3905⟩,⟨Z970,(R u101 Z1891 101),Z2771,Z4003⟩⟩,⟨⟨⟨Z146,Z4126,Z146,Z146⟩,Z1227,(R Z2086 u42 42),(R Z3205 u122 122)⟩,⟨Z471,(R u85 Z1482 85),Z2370,Z3547⟩,⟨(R Z723 u74 74),(R u106 Z1753 106),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3924⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),Z2813,(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R u116 Z2886 116)⟩,⟨⟨Z185,Z4149,Z185,Z185⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),Z3302⟩,⟨(R u15 Z531 15),Z1525,(R u127 Z2420 127),Z3689⟩,⟨(R u85 (R u65 Z862 65) 85),Z1800,(R u116 Z2687 116),Z3949⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2022,(R u121 Z2941 121)⟩,⟨Z333,Z1375,(R u101 Z2310 101),Z3357⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 (R u15 Z1561 15) 32),Z2477,Z3825⟩,⟨Z927,(R u116 Z1847 116),(R u37 (R u21 Z2720 21) 37),Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,Z2048,Z3158⟩,⟨(R u1 Z408 1),Z1440,(R Z2354 u42 42),Z3500⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨Z982,(R u101 Z1896 101),Z2790,Z4008⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨(R Z484 u42 42),(R u85 Z1490 85),(R u106 Z2374 106),Z3632⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1761,(R u116 Z2627 116),Z3930⟩,⟨(R u21 Z1057 21),(R u101 Z1936 101),(R u127 Z2840 127),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u116 Z2902 116)⟩,⟨⟨Z262,Z4154,Z262,Z262⟩,(R (R Z1338 u74 74) u122 122),(R (R Z2220 u108 108) u123 123),Z3317⟩,⟨Z546,Z1543,Z2437,Z3745⟩,⟨Z883,Z1813,(R u116 Z2691 116),Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),Z2026,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z359,(R Z1391 u123 123),(R u101 Z2322 101),Z3388⟩,⟨Z597,(R u32 Z1608 32),Z2485,Z3870⟩,⟨Z932,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101),Z3993⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1202 32),Z2054,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R Z1446 u96 96),Z2359,Z3517⟩,⟨Z671,Z1712,(R u116 Z2579 116),Z3914⟩,⟨(R u116 Z1022 116),Z1905,Z2796,Z4013⟩⟩,⟨⟨⟨Z173,Z4135,Z173,Z173⟩,(R u121 Z1265 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z516,(R u32 Z1503 32),Z2383,Z3639⟩,⟨Z814,Z1773,(R u116 Z2675 116),Z3934⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),(R u127 Z2850 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨Z288,Z4158,Z288,Z288⟩,Z1352,(R u37 Z2278 37),Z3322⟩,⟨Z558,(R Z1547 u96 96),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨(R Z906 u20 20),Z1819,(R u116 Z2695 116),Z3958⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u85 Z1166 85),Z2031,Z3105⟩,⟨(R (R Z378 u16 16) u136 136),Z1423,Z2333,Z3417⟩,⟨(R (R Z615 u74 74) u108 108),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u57 Z2490 57),(R Z3900 u20 20)⟩,⟨Z956,(R u37 Z1885 37),Z2766,Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4111,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2059,Z3192⟩,⟨Z460,(R u21 Z1455 21),(R u106 Z2366 106),Z3524⟩,⟨(R Z718 u74 74),(R Z1734 u42 42),Z2594,Z3920⟩,⟨(R u116 Z1031 116),(R u37 Z1910 37),Z2803,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z177,Z4139,Z177,Z177⟩,(R u121 Z1277 121),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z520,(R u32 Z1511 32),(R u15 Z2391 15),Z3649⟩,⟨(R (R Z824 u79 79) u96 96),Z1783,(R u116 Z2679 116),Z3938⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),Z2862,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4045,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z182,Z4145,Z182,Z182⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3296 127)⟩,⟨Z528,(R u32 Z1516 32),Z2413,Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,(R u116 Z2684 116),Z3945⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),Z2018,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z309 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3351⟩,⟨Z567,(R u32 (R u15 Z1556 15) 32),Z2471,Z3821⟩,⟨Z924,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4097,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,Z2045,(R u121 Z3138 121)⟩,⟨Z404,Z1434,Z2349,Z3491⟩,⟨(R u15 Z622 15),(R u37 (R u1 Z1672 1) 37),Z2551,Z3906⟩,⟨Z971,(R u101 Z1892 101),Z2776,Z4004⟩⟩,⟨⟨⟨Z150,Z4127,Z150,Z150⟩,(R Z1230 u96 96),(R u121 (R u106 Z2093 106) 121),(R Z3206 u122 122)⟩,⟨Z473,(R u85 Z1484 85),Z2371,Z3551⟩,⟨(R u15 Z741 15),(R u106 Z1755 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3926⟩,⟨(R u21 Z1048 21),(R u101 Z1933 101),(R Z2830 u63 63),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2887⟩,⟨⟨Z187,Z4150,Z187,Z187⟩,Z1325,Z2214,Z3304⟩,⟨Z532,Z1532,(R u127 Z2425 127),Z3703⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u116 Z2688 116),Z3951⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4085,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),Z2023,(R u121 Z2942 121)⟩,⟨Z336,Z1384,(R u101 Z2311 101),Z3359⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u127 Z1592 127),(R Z2482 u108 108),Z3854⟩,⟨Z928,(R u116 Z1850 116),(R u101 (R u85 Z2736 85) 101),Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1196 32),Z2051,Z3166⟩,⟨(R u1 Z411 1),(R Z1441 u96 96),(R Z2355 u42 42),Z3501⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨Z983,(R u101 Z1898 101),Z2793,Z4009⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4131,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u127 Z3247 127)⟩,⟨Z512,(R u85 Z1493 85),Z2375,Z3633⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1765,(R u116 Z2630 116),Z3931⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u127 Z2841 127),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R u116 Z2903 116)⟩,⟨⟨Z284,Z4155,Z284,Z284⟩,(R (R Z1339 u74 74) u122 122),(R (R Z2221 u108 108) u123 123),Z3318⟩,⟨Z547,Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z901,Z1814,(R u116 Z2692 116),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2028,Z3052⟩,⟨Z363,(R Z1392 u123 123),Z2325,Z3390⟩,⟨(R Z612 u74 74),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R Z2486 u108 108),Z3895⟩,⟨Z934,(R u37 Z1876 37),Z2753,Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4108,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1205 u20 20),Z2055,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1447,(R u106 Z2361 106),Z3519⟩,⟨Z699,Z1724,(R u116 Z2580 116),Z3915⟩,⟨(R u116 Z1024 116),(R u37 Z1906 37),Z2797,Z4014⟩⟩,⟨⟨⟨Z174,Z4136,Z174,Z174⟩,(R u121 Z1268 121),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u15 Z517 15),(R u32 Z1504 32),(R u15 Z2386 15),Z3641⟩,⟨Z816,Z1774,(R u116 Z2676 116),Z3935⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),(R u127 Z2852 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),Z2009,(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z4159,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1358,(R u37 Z2284 37),Z3323⟩,⟨(R Z559 u79 79),(R Z1548 u96 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3814⟩,⟨Z920,Z1822,(R u116 Z2696 116),Z3959⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4093,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1168 85),Z2034,(R u57 Z3111 57)⟩,⟨Z400,Z1424,Z2339,Z3420⟩,⟨(R Z616 u108 108),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3901⟩,⟨(R Z957 u20 20),(R u37 (R Z1888 u5 5) 37),Z2767,Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,Z2064,Z3193⟩,⟨Z462,(R u85 Z1475 85),(R u106 Z2367 106),Z3525⟩,⟨(R Z719 u74 74),(R Z1737 u42 42),Z2613,Z3921⟩,⟨(R u116 Z1033 116),(R u37 Z1911 37),Z2804,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z178,Z4141,Z178,Z178⟩,Z1282,Z2170,(R u127 Z3291 127)⟩,⟨Z521,(R u32 Z1512 32),(R u15 Z2395 15),Z3651⟩,⟨(R (R Z826 u79 79) u96 96),Z1785,(R u116 Z2680 116),Z3941⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),Z2863,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
