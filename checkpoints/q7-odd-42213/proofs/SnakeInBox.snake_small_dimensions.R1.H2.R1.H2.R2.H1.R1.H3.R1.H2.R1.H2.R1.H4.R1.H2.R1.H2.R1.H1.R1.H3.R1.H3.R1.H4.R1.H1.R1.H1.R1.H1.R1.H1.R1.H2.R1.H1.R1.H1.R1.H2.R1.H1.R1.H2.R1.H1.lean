import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2715289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548129792016) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 1044945627757707400) (lf 139104127590605)) (node (node (lf 110512261111943) (lf 12080971828) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 5436448785) (lf 1153060609606910172)) (node (node (lf 15944596496389) (lf 16644636744) (lf 15944596496389) (lf 15944596496389)) (lf 34638307581975) (lf 1810525) (lf 3309867)) (node (lf 828750302635278472) (lf 21475344432) (lf 1153045214564941984) (lf 3440993))) (node (node (node (lf 872488965) (lf 15771828248) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 5436448837) (lf 7449747505)) (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 1008921229322158224) (lf 3195139)) (node (node (lf 12147957909) (lf 138553498501216) (lf 12147957909) (lf 12147957909)) (lf 101717107875993) (lf 16980353243) (lf 3211583)) (node (lf 121506840682637) (lf 11953940561512599404548) (lf 128108474179749) (lf 3506535))) (node (node (node (lf 13221666949) (lf 16644276252) (lf 13221666949) (lf 13221666949)) (lf 128105521225897) (lf 14832738445) (lf 2056371)) (node (node (lf 13892706439) (lf 125356540198966) (lf 13892706439) (lf 13892706439)) (lf 3959857203) (lf 14094467220) (lf 3293449)) (node (node (lf 10256777044238822162438) (lf 16913358972) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16845873339) (lf 69825498701915) (lf 3375433)) (node (lf 999903581216882830) (lf 56630687948871) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 14966972615) (lf 8523833403)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 122060220711062) (lf 3293467)) (node (lf 118209782145159) (lf 1564735) (lf 1843297) (lf 3211601)) (node (lf 1351843) (lf 7896134315035445444742) (lf 909419) (lf 3473791)))) (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 745549) (lf 1135037413930401964)) (node (node (lf 92919001325701) (lf 13423149128) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 6510223377) (lf 1153060608667254972)) (node (node (lf 10182728842672787832836) (lf 125358687682646) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396149973036613654) (lf 68725987057741) (lf 3391797)) (node (lf 10537361555) (lf 581699) (lf 1859683) (lf 3539297))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (lf 8486285992611741450374) (lf 6241755205) (lf 1657385143260282928)) (node (node (lf 112710479126669) (lf 125356405981236) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 5839151123) (lf 3260675)) (node (node (lf 12147925125) (lf 15772450916) (lf 12147925125) (lf 12147925125)) (lf 136901614280873) (lf 16980386013) (lf 3408193)) (node (lf 8117414157133615939724) (lf 13490495621) (lf 1044961022799544484) (lf 3375473))) (node (node (node (lf 1543577607) (lf 1376419) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 5436465223) (lf 137454121795762)) (node (node (lf 10035389090457605750792) (lf 16644489270) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282405043) (lf 52232641470535) (lf 3211535)) (node (node (lf 10268893319) (lf 2031742) (lf 10268893319) (lf 10268893319)) (lf 16845856923) (lf 69825364451415) (lf 3490121)) (node (lf 10805780625) (lf 98531217821735768159698950) (lf 128108608659657) (lf 3219847))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 14966972559) (lf 2072701)) (node (node (lf 12013707411) (lf 2031683) (lf 12013707411) (lf 12013707411)) (lf 101716973740181) (lf 6241869907) (lf 3490077)) (node (lf 153933305790484) (lf 8523341879) (lf 1585320401457348688) (lf 3473751)) (node (lf 1351717) (lf 44535120453701) (lf 1958123) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 10846928735012479320070) (lf 1679555) (lf 7449927727)) (node (node (lf 110511187435657) (lf 15436415078) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 123709085573265) (lf 1720444884831944766)) (node (node (lf 10268876947) (lf 16644751446) (lf 10268876947) (lf 10268876947)) (lf 855785096552530086) (lf 12839492374438441861196) (lf 3522869)) (node (lf 981886983818403986) (lf 1630403) (lf 8634112179769926238370) (lf 3424613))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 14027432133) (lf 1007699)) (node (node (lf 1216014783430647814) (lf 16644472884) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 401453) (lf 14698602707) (lf 3416479)) (node (node (lf 47830433718291) (lf 15435915366) (lf 47830433718291) (lf 47830433718291)) (lf 1116994424628740264) (lf 139103322218653) (lf 3522881)) (node (lf 10403111055) (lf 15369543813) (lf 1612349146651181126) (lf 3482023))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 5302181903) (lf 17181909176)) (node (node (lf 6493974569610265067656) (lf 13423370312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 1540278906820018198) (lf 3211543)) (node (lf 118207768879239) (lf 139100906021021) (lf 123710025195735) (lf 3244363)) (node (lf 123705863938193) (lf 127008023060679) (lf 128108608430249) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 1335403) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 53331750412361) (lf 208915598770268)) (node (node (lf 14161207443) (lf 1032259) (lf 14161207443) (lf 14161207443)) (lf 103916265447573) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 101715094462613) (lf 11732696719070832541742) (lf 141302345490641) (lf 3178845)) (node (lf 99517413531813) (lf 1477220814650114056) (lf 8389501029) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1925327) (lf 69826438291503)) (node (node (lf 7379454317793767399558) (lf 16912810108) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11879702695) (lf 123709085524113) (lf 17249042656)) (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 855784546461073558) (lf 12839492374438441746460) (lf 3473719)) (node (lf 1279072873654419468) (lf 55530505183301) (lf 1603340847750594596) (lf 3359079))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 101716705222821) (lf 14832738501) (lf 679987)) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (lf 97318457409704) (lf 14161584277) (lf 3383707)) (node (node (lf 47832446984211) (lf 15436071014) (lf 47832446984211) (lf 47832446984211)) (lf 8254873627) (lf 139103053652125) (lf 3211591)) (node (lf 999887088542466190) (lf 56630151028807) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 14027448519) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 15033983072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140480991253) (lf 122609976533143) (lf 3473689)) (node (lf 118209782145171) (lf 139100905906333) (lf 15101321423) (lf 3490125)) (node (lf 303139) (lf 118211393151111) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 53331750395977) (lf 141304224653533)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 16846151899) (lf 3162411)) (node (lf 6789122479188201341064) (lf 21475344432) (lf 141302345474209) (lf 3293535)) (node (lf 125906229469349) (lf 128106595131529) (lf 8389500973) (lf 117657408552976))))) (node (node (node (node (node (lf 155653) (lf 9664708624) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 1044949476249747592) (lf 139104127590573)) (node (node (lf 84122371432581) (lf 12215189558) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 6510223433) (lf 1153060609606910140)) (node (node (lf 29139004497941) (lf 138551887888456) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036711974) (lf 68725987057755) (lf 3326251)) (node (lf 828750302635262088) (lf 2621488) (lf 9445746397716005126304) (lf 3473761))) (node (node (node (lf 1409359877) (lf 16644243480) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 6241787981) (lf 7315529777)) (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 1008921229187940496) (lf 3219847)) (node (node (lf 99516339626117) (lf 15033417824) (lf 99516339626117) (lf 99516339626117)) (lf 136901614297257) (lf 14832853149) (lf 3277119)) (node (lf 121506572181645) (lf 13758963909) (lf 130307497435301) (lf 3539303))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 128105521160329) (lf 15906480269) (lf 1859795)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 120960373522580) (lf 3326217)) (node (node (lf 10268893331) (lf 1032299) (lf 10268893331) (lf 10268893331)) (lf 12819325083) (lf 53332690001999) (lf 3408201)) (node (lf 10805813401) (lf 56630687883271) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 16040714439) (lf 16980599003)) (node (node (lf 3422773267) (lf 876611) (lf 3422773267) (lf 3422773267)) (lf 1387137825643986964) (lf 999917328870719638) (lf 3326235)) (node (lf 1253401) (lf 4228341815) (lf 53332690051153) (lf 3359063)) (node (lf 1368227) (lf 8486430125394151096454) (lf 876643) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 11275534360) (lf 1106053) (lf 1106053)) (lf 30239724199943) (lf 745551) (lf 1957999)) (node (node (lf 110511187370117) (lf 14362673238) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 101553310987325458780586000) (lf 69826438225983)) (node (node (lf 10182836931262867980292) (lf 126458199326806) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101717107957927) (lf 53332555702301) (lf 3424565)) (node (lf 12550643867) (lf 680003) (lf 6913040483) (lf 3228003))) (node (node (node (lf 2483200005) (lf 11275567132) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 7315497029) (lf 202317522141232)) (node (node (lf 95118293049477) (lf 126455917625396) (lf 95118293049477) (lf 95118293049477)) (lf 8781505959783715618958) (lf 1761491) (lf 3293443)) (node (node (lf 6641530511650192507012) (lf 16644866148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280857) (lf 15101304989) (lf 3440961)) (node (lf 8117414157133615890572) (lf 125907571875973) (lf 1062977070777794724) (lf 3408241))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 7449747535) (lf 141303956185273)) (node (node (lf 114908697059469) (lf 138550679928886) (lf 114908697059469) (lf 114908697059469)) (lf 12550840499) (lf 52232641470487) (lf 3457297)) (node (node (lf 12282175639) (lf 16912466044) (lf 12282175639) (lf 12282175639)) (lf 9224227824150620029082) (lf 69825364418639) (lf 3539273)) (node (lf 15100813465) (lf 118211393167559) (lf 128108608659625) (lf 3375485))) (node (node (node (lf 40133852209159) (lf 15435874339) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 16040714383) (lf 1711436586065690716)) (node (node (lf 14161191059) (lf 2031811) (lf 14161191059) (lf 14161191059)) (lf 103915996995749) (lf 8255152219) (lf 3522845)) (node (lf 1261021641035644936) (lf 8523341871) (lf 193520556818512) (lf 3490135)) (node (lf 55528894341157) (lf 1477224663142154308) (lf 1925347) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 10847144907794593103878) (lf 1794253) (lf 8523735119)) (node (node (lf 110512261177481) (lf 1376363) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 123709085556937) (lf 1720444884026638398)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530070) (lf 12839366271999406604316) (lf 3359031)) (node (lf 1286173) (lf 1728707) (lf 1876069) (lf 3457381))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 101716705222823) (lf 14832771277) (lf 1007667)) (node (node (lf 9731956871) (lf 138550545711156) (lf 9731956871) (lf 9731956871)) (lf 401425) (lf 14430134419) (lf 3449251)) (node (node (lf 30238247673863) (lf 15772467302) (lf 30238247673863) (lf 30238247673863)) (lf 1116994424628740248) (lf 16980353229) (lf 3547567)) (node (lf 14966546583) (lf 8412634141899923931268) (lf 1612349146651181094) (lf 3506545))) (node (node (node (lf 4764917767) (lf 548899) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 7449862223) (lf 16712007864)) (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 1540282755446259734) (lf 3375385)) (node (lf 118209782161559) (lf 103915996946589) (lf 15101321435) (lf 3260747)) (node (lf 123705863905425) (lf 118210990497927) (lf 136904835899593) (lf 3473789))) (node (node (node (lf 9739988966106397196292) (lf 1925283) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11068532859376786243596) (lf 5436465225) (lf 141304224768237)) (node (node (lf 12013756563) (lf 1597566) (lf 12013756563) (lf 12013756563)) (lf 101716973625493) (lf 14967087323) (lf 3227943)) (node (lf 101715094462601) (lf 12819325111) (lf 123710025113761) (lf 3277149)) (node (lf 95119098552453) (lf 1477224663142154248) (lf 7315693645) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 1794243) (lf 131407143362735)) (node (node (lf 7379454317793767399556) (lf 1376382) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12819243183) (lf 1008921229322191048) (lf 17249009888)) (node (node (lf 10537345173) (lf 15033262176) (lf 10537345173) (lf 10537345173)) (lf 101717107974313) (lf 15101305051) (lf 3506487)) (node (lf 103914386186389) (lf 42336097181701) (lf 1603336999258325028) (lf 3408231))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 15906480325) (lf 1666398938913718322)) (node (node (lf 13892722831) (lf 109963377180726) (lf 13892722831) (lf 13892722831)) (lf 97318457409680) (lf 14832672917) (lf 3178761)) (node (node (lf 47832446984199) (lf 2031723) (lf 47832446984199) (lf 47832446984199)) (lf 11585104751532957909018) (lf 9298167940976811278492) (lf 3227975)) (node (lf 999903581619568790) (lf 56630687899719) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 13355786375) (lf 13422362659) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 14966989007) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 15301640259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 122060220809414) (lf 3490073)) (node (lf 12282159239) (lf 851282596235411612) (lf 14967070935) (lf 3359055)) (node (lf 319523) (lf 127007486173319) (lf 1049465172316979368) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 5436448841) (lf 141304224653501)) (node (node (lf 15944596496403) (lf 126457259802696) (lf 15944596496403) (lf 15944596496403)) (lf 846776247694688404) (lf 14967070875) (lf 3195179)) (node (lf 720660063086346376) (lf 21475344432) (lf 141302345375905) (lf 3318163)) (node (lf 125905424130181) (lf 1044949476249747652) (lf 68726792429645) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (lf 8412526037914533249156) (lf 1044949476249731208) (lf 130307497500845)) (node (node (lf 92918464454789) (lf 1376323) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 53331750363153) (lf 1153060609606779068)) (node (node (lf 29138736029701) (lf 13422805064) (lf 29138736029701) (lf 29138736029701)) (lf 1396149973036711958) (lf 53332555816989) (lf 3440941)) (node (lf 1269787) (lf 1597507) (lf 1153045214564843680) (lf 3490145))) (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 7315529805) (lf 202317522370640)) (node (node (lf 95117487743109) (lf 117659824472116) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 1728595) (lf 3227907)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 136901614297241) (lf 139103053766813) (lf 3350935)) (node (lf 8117288054694580748428) (lf 125907840344261) (lf 1062977070778040516) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 10470015004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 26939175854089) (lf 12214689846) (lf 26939175854089) (lf 26939175854089)) (lf 3959873587) (lf 14765555860) (lf 3178765)) (node (node (lf 100615582834835) (lf 1925246) (lf 100615582834835) (lf 100615582834835)) (lf 16845889723) (lf 69825498701911) (lf 3424585)) (node (lf 10805813393) (lf 98530627489893313900199942) (lf 1071983720075411622) (lf 3449251))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 13893165199) (lf 16980598971)) (node (node (lf 10134659219) (lf 1925187) (lf 10134659219) (lf 10134659219)) (lf 169328347742228) (lf 1794139) (lf 3391773)) (node (lf 13745439023113) (lf 8523341883) (lf 1585320401457348688) (lf 3408215)) (node (lf 1466531) (lf 8486466157489704943750) (lf 1007723) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 12175328519692063703106) (lf 8523735143)) (node (node (lf 110512261111941) (lf 15033761888) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 123709085573321) (lf 1720444884832075870)) (node (node (lf 86321931657363) (lf 14362173526) (lf 86321931657363) (lf 86321931657363)) (lf 105015777091751) (lf 68725987057693) (lf 3473717)) (node (lf 14698127515) (lf 811075) (lf 106993846205060452603936802) (lf 3375461))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 7315628109) (lf 202317387923504)) (node (node (lf 112711552966797) (lf 12080472116) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 1794259) (lf 3326211)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 139103322218701) (lf 3473729)) (node (lf 12819112091) (lf 15369609413) (lf 1892455) (lf 3441009))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 6375989319) (lf 17181909224)) (node (node (lf 114910844559503) (lf 12214845494) (lf 114910844559503) (lf 114910844559503)) (lf 12148170899) (lf 1540282755446358086) (lf 3178773)) (node (lf 14429659287) (lf 103916399665309) (lf 12913288357932669026382) (lf 3162443)) (node (lf 15100813457) (lf 127007486189767) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 13745036271621) (lf 15436374118) (lf 13745036271621) (lf 13745036271621)) (lf 3288702989) (lf 8781650092566125265038) (lf 208915598884972)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 103915996995733) (lf 6241869851) (lf 3227941)) (node (lf 153933305790472) (lf 69823216705591) (lf 193520556802128) (lf 3539287)) (node (lf 55528894275589) (lf 12101424440460528091144) (lf 2056427) (lf 11275468816)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1695939) (lf 8523735087)) (node (node (lf 110512261243017) (lf 1925288) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 114912724066449) (lf 141304224751841)) (node (node (lf 10537312403) (lf 14362329174) (lf 10537312403) (lf 10537312403)) (lf 828762948696850582) (lf 12839492374438441861148) (lf 3408183)) (node (lf 1279038238836817932) (lf 1859779) (lf 59930162274341) (lf 3506533))) (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 15906513101) (lf 811091)) (node (node (lf 96216999387271) (lf 12080627764) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 14698569875) (lf 3514795)) (node (node (lf 47830433718279) (lf 16644882534) (lf 47830433718279) (lf 47830433718279)) (lf 1116994424494424216) (lf 14832738461) (lf 3227973)) (node (lf 14966841487) (lf 1630279) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 4765048839) (lf 1597475) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 7449731087) (lf 140754200363192)) (node (node (lf 7674638247921714299016) (lf 14362894422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 3408153)) (node (lf 12282159251) (lf 139100905971885) (lf 123710025162959) (lf 3293515)) (node (lf 1008894837687255184) (lf 127007083520135) (lf 136904835899561) (lf 3506557))) (node (node (node (lf 9740205138888510980100) (lf 2031651) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686309) (lf 6510223439) (lf 141304224768221)) (node (node (lf 14161240211) (lf 117661166649416) (lf 14161240211) (lf 14161240211)) (lf 846777897163571364) (lf 16846135515) (lf 3309863)) (node (lf 101715631349909) (lf 12819292335) (lf 141302345490593) (lf 3293533)) (node (lf 125905692598437) (lf 1477224663142137864) (lf 7315693613) (lf 13087408144)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1053962173398220994) (lf 131407344681134)) (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 941365585509941392) (lf 3162371)) (node (node (lf 99516071190661) (lf 15772418144) (lf 99516071190661) (lf 99516071190661)) (lf 101717107974297) (lf 139103322218715) (lf 3522871)) (node (lf 88521223348365) (lf 55530236715013) (lf 1603340847750348836) (lf 3424615))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 13758931085) (lf 2056419)) (node (node (lf 113811198713999) (lf 117659958689846) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 14765670596) (lf 3211529)) (node (node (lf 10256632912558071889926) (lf 2031851) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12819341499) (lf 1826911) (lf 3293511)) (node (lf 999903581619568782) (lf 47833655336967) (lf 1071984270166999238) (lf 3473779))) (node (node (node (lf 11208351879) (lf 13423108168) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 16040730831) (lf 8389615675)) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (lf 169328347856932) (lf 122060220809366) (lf 3522841)) (node (lf 14429642887) (lf 1135011022429913260) (lf 14967038159) (lf 3457359)) (node (lf 417827) (lf 127008023044231) (lf 1117020815994978472) (lf 3408255))) (node (node (node (lf 92919001325703) (lf 1032227) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 6510223437) (lf 141304224522429)) (node (node (lf 29138736029715) (lf 13422649416) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 14698569883) (lf 3244331)) (node (lf 828750302635278484) (lf 2621502) (lf 1153045214564942032) (lf 3375457)) (node (lf 125906229502117) (lf 936859236700815496) (lf 68726792429613) (lf 126453501706256))))) (node (node (node (node (node (lf 548871) (lf 10200834072) (lf 548871) (lf 548871)) (lf 8412526040113556504708) (lf 647245) (lf 1067481769849749676)) (node (node (lf 110510650499205) (lf 1597608) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 5436416017) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 1396146124410372118) (lf 68725718605853) (lf 3375413)) (node (lf 1270064576834265106) (lf 565315) (lf 1153045214430625952) (lf 3514795))) (node (node (node (lf 4630585349) (lf 10201579544) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 5436448781) (lf 202317522370608)) (node (node (lf 95118293082253) (lf 123157382692916) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 6107619411) (lf 3252619)) (node (node (lf 12147990677) (lf 15301697636) (lf 12147990677) (lf 12147990677)) (lf 101716973658265) (lf 15101305037) (lf 3375425)) (node (lf 8117414157133615939732) (lf 15369576645) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 1105927) (lf 1376291) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 1695823) (lf 1728691)) (node (node (lf 44533509398537) (lf 15772074038) (lf 44533509398537) (lf 44533509398537)) (lf 3691405331) (lf 1761367) (lf 3293453)) (node (node (lf 118207768879251) (lf 16913465468) (lf 118207768879251) (lf 118207768879251)) (lf 12550824091) (lf 69825498701903) (lf 3457353)) (node (lf 15100813469) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 16040845519) (lf 1135045110511911098)) (node (node (lf 10403094675) (lf 1597547) (lf 10403094675) (lf 10403094675)) (lf 101716973740197) (lf 6376104027) (lf 3440925)) (node (lf 1261021641035644936) (lf 4228309039) (lf 193520556818524) (lf 3424599)) (node (lf 1859747) (lf 1646665) (lf 1941739) (lf 83572547584016)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 56628540137479) (lf 1695949) (lf 7449927759)) (node (node (lf 92919001391241) (lf 15302197348) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 114912858284177) (lf 1720444884832075838)) (node (node (lf 99516071190675) (lf 15772336214) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 68725718491165) (lf 3506485)) (node (lf 14698111123) (lf 1614019) (lf 15504023779) (lf 3391845))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 100344827939109294114897932) (lf 1007715)) (node (node (lf 918828892453707908) (lf 15772057652) (lf 918828892453707908) (lf 918828892453707908)) (lf 401455) (lf 1728659) (lf 3350935)) (node (node (lf 30238247673875) (lf 15301853284) (lf 30238247673875) (lf 30238247673875)) (lf 833265998702641304) (lf 123709890863261) (lf 3506497)) (node (lf 14966841505) (lf 13758931077) (lf 61029808136231) (lf 3457393))) (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034107016) (lf 7449731143) (lf 140754200363192)) (node (node (lf 114910844690577) (lf 13422362691) (lf 114910844690577) (lf 114910844690577)) (lf 12550856883) (lf 1540282755446358038) (lf 3277077)) (node (lf 100615582834823) (lf 139100906021045) (lf 12913288357382577635406) (lf 3195211)) (node (lf 123705863938201) (lf 113812943986823) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 1925155) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 1712209) (lf 208915598884956)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (lf 99517816152213) (lf 8255135771) (lf 3309861)) (node (lf 153933305774088) (lf 69823216672815) (lf 141302345490653) (lf 3359067)) (node (lf 10773348923200854310916) (lf 12101424440460528091144) (lf 1941613) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 1794255) (lf 69826438291535)) (node (node (lf 6198790635083801870468) (lf 2031784) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 123709085556881) (lf 17249042680)) (node (node (lf 12147925139) (lf 125359358771296) (lf 12147925139) (lf 12147925139)) (lf 855785096552431766) (lf 12839492372788972978204) (lf 3424567)) (node (lf 1279072873654468628) (lf 1613893) (lf 1603340847750594628) (lf 3539301))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 128104447402121) (lf 14027432077) (lf 811059)) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 14832787653) (lf 3547567)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 4228341787) (lf 16980353181) (lf 3342661)) (node (lf 855771900466610318) (lf 47834058006599) (lf 1612349146650951718) (lf 3359091))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 100949364644900102929432590) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 15033172035) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 122609976631495) (lf 3424537)) (node (lf 14429642899) (lf 139100905971869) (lf 15101321431) (lf 3342667)) (node (lf 1335331) (lf 127008023109831) (lf 128108474212521) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 2031779) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 5436465169) (lf 141304224768189)) (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571348) (lf 14832853147) (lf 3326247)) (node (lf 101715094446217) (lf 105015844192430) (lf 141302345474257) (lf 3211615)) (node (lf 99517145063557) (lf 110514274869385) (lf 8389501005) (lf 109960827043856)))) (node (node (node (node (lf 1089541) (lf 10201423896) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 1679437) (lf 7449976881)) (node (node (lf 24740957888517) (lf 12080144436) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 1008921229322190992) (lf 3187075)) (node (node (lf 10268876933) (lf 16644833376) (lf 10268876933) (lf 10268876933)) (lf 136901614297269) (lf 123709890977949) (lf 3440955)) (node (lf 103914654638229) (lf 11953832472922519257092) (lf 130307766132933) (lf 3457383))) (node (node (node (lf 11074183301) (lf 15771861020) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 15906611405) (lf 2056403)) (node (node (lf 11745222791) (lf 123157516910646) (lf 11745222791) (lf 11745222791)) (lf 3691421747) (lf 14765670548) (lf 3227913)) (node (node (lf 10256777027746147745798) (lf 16912449643) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12685107355) (lf 53332690034775) (lf 3342663)) (node (lf 999903581619536014) (lf 56629748359175) (lf 1071984270166999206) (lf 3506547))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 14027448463) (lf 8523833435)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 169328347856916) (lf 118211594469526) (lf 3277083)) (node (lf 14429905047) (lf 1135011022429847708) (lf 1008928926708973774) (lf 3490127)) (node (lf 811043) (lf 8486466157489772093634) (lf 893035) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 1335422) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 53331750395921) (lf 139104127525053)) (node (node (lf 29139004465171) (lf 15772221512) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 9224371956933029675162) (lf 3260715)) (node (lf 828746454143238280) (lf 21475344432) (lf 1013431976714698912) (lf 3408225)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 110016824868412175078228012) (lf 16644177936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13324a6c3bb0999 0x1e024a7c3c10a86 0xc4a4a8c6d70f8a 0x7dc17e49538592) (w 0x196434849558246 0x2566318869092af 0x1eac3c7c7cf0f1d 0x1ae43b184d292b7)) (q (w 0x257e0b6895d8da6 0x1d044b0c7db0ec5 0x25963ed871292c7 0xafc0b483050da6) (w 0x25a63e787cc92cf 0x159c335896b8efe 0x30e15480c292db 0x1a3a4b7c6450b7d))) (q (q (w 0x258436949718c1a 0x5b44bac4cf12e7 0x18cc182497780e2 0x1c6c4bdc69112f3) (w 0x1dac35986b50fbe 0x154c20e497d8ece 0x18e4267497f8ab2 0x10408a801c9303)) (q (w 0x12fa4c1c4bd097e 0x261e34089858c7e 0x1f624c4c2bf0609 0x26363e5898b8fb6) (w 0x263e0a181490039 0x13824c8c97d099d 0x13024c9c5550796 0x265e09489958752)))) (q (q (q (w 0x19ac4ccc9690f55 0x40c16f499b8c4a 0x194a4cfc639133b 0x72c0c049a18652) (w 0x26962c585b09347 0x12fa4d3c7cf0dc9 0x1f1437349a98242 0x1b9e16d81990e16)) (q (w 0x1df24d5c7cf0e51 0x26be3ec89ad8fb6 0x1edc31d49b18ad6 0xcac44b47b78d72) (w 0x72c0bd49b3864e 0x1c2e3e2870a936b 0x26de3cf87b10ed1 0x22ec4dcc5d90ca9))) (q (q (w 0x16924ddc8831192 0x26b43b149bd8bae 0x1c1a4dfc4cd135b 0x1e1c3c249c18d72) (w 0x15ac4e2c72f1387 0x1c224e4c37f138f 0xde61bc89cb9356 0x270c2b449cd85b6)) (q (w 0x13bc19c8186939f 0x1ac438482e08673 0x27461e884de89df 0x1a324e9c55709b9) (w 0x275e26689d58c62 0x12f24ecc7cf0efd 0xcb445849db8746 0x13824d9c9b31102))))) (q (q (q (q (w 0xda434849dd87a6 0x278619489b893bf 0x19a4f1c5290af9 0x1f6c39349e5843e) (w 0x27a63ed87ca93cf 0x1c9a09ec6d10279 0xcb441549eb92ca 0x48441649ed9082)) (q (w 0x4fe368813e93df 0x6e24f8c3a30989 0xafc16d49f38386 0xb04346837085b7) (w 0x48444049f58c66 0x27e63ed87a893ef 0x48444e49fb8f32 0x27fe2ec865293fb))) (q (q (w 0x1ba2500c9eb0701 0x48445a46e98d6a 0x28164ad862c9407 0x1d52503c77d0ad5) (w 0x94c20687010ef6 0x282e10d83149413 0x283608b82cd05ed 0x275a507c1170039)) (q (w 0x72228c45108aa 0x1abc381445587a6 0x12ac25f470384a6 0x2846032824a93af) (w 0x166a509c9590999 0xd5c3424a158c6e 0x28663328266942f 0x12fa4f7c11b13dd)))) (q (q (q (w 0x14d420e4a1b8a6e 0x10c42014a1d8a46 0x1f3c3844a1f8802 0x21dc475801c9443) (w 0xc8419688c891d7 0x28963c3870e9447 0x1312513c3d309bd 0xaf41704a29822a)) (q (w 0x279e4f387d89457 0x272c1c14a2d8702 0x11561c88454945f 0x28c60f081e30495) (w 0x1e62519c1cf02f5 0xcb444d4a358fb6 0x28e632f8690946f 0x94a51dc6470629))) (q (q (w 0x27e43ec47018e02 0x28f6349862b13f3 0x93251fc9f90d1d 0x290e2e88a41843e) (w 0x291627984390839 0x133a523c9e712e1 0x1d8c3ec8a4992b2 0x23544c74a4b8d72)) (q (w 0x6624c7c14d10c2 0xc544284a4d8a1a 0xdf2527c1e303ca 0xda41838a5193d6) (w 0x13d432482bd120a 0x12fc2608439083a 0x22ec09688ff0412 0x1c4c1834a53861e)))))) (q (q (q (q (q (w 0xb7c3838a558d72 0x7409488a3057e 0x22ec52980f901ca 0x78c26e812d061e) (w 0x294e32984ab0412 0xb7c52bc70b0fa1 0x40c286866f14b3 0x287650e898294b7)) (q (w 0xafc52d86591209 0x297e3e287d094bb 0x2222530ca570cdd 0x297652e88bb0646) (w 0x228c507c129141d 0x10e448184c114ba 0x194c279841d0a66 0x23fc2558a1d106a))) (q (q (w 0xa241334a6383c6 0x222410c8233045a 0x297448186650cee 0x13e420e843b087a) (w 0x45c07488a30c92 0x12fc25e8041003a 0x294c50e883514c6 0xf8425586530c9a)) (q (w 0x1940f1839111fe 0x19c2119c5bb0b72 0xda448a4a538be2 0x1c24358872906fa) (w 0x87445e82bf05be 0x1964286866e94bb 0x40c52e888a94c7 0xd417d4a5d914a)))) (q (q (q (w 0x14cc219835f080a 0x107400e83a3098a 0x299632384ad095e 0xb34533c4f50c91) (w 0xea41d1801d083a 0x283c53284c1097e 0x89c12a825f14cb 0x64c52e8329063e)) (q (w 0x2976329890f03c6 0x14d41d181250989 0x12b4257841d003a 0x14d44f84a69943a) (w 0x29b6256841d14d7 0x29be08f81110039 0x1372538c9cb05bd 0x291425f4a738956))) (q (q (w 0x199a522ca6f0982 0x29be130825f09f2 0x1f2a53ac98d0cd9 0x291426e4a7792ca) (w 0x29dc1814a458956 0x29e632c83690cde 0x29ee406831f101d 0x29ec192832b1139)) (q (w 0xb5433a864894f7 0x29140b88147097e 0x97c13081718956 0xda41814261844e) (w 0x29f6393837c948b 0x29fe1b48a510605 0x203c40682bf104e 0x824405821d0652))))) (q (q (q (q (w 0x26ac3e64a818ca6 0xb72541c37d1357 0x13ec2af4a8594ae 0x6fc0db8461150f) (w 0x192433a84be9513 0x2a3653883829517 0x1072547c3a70b51 0x1adc3eb4a91895a)) (q (w 0x28740938a6c9527 0x89c12a825f14ca 0x194c0f18329063e 0x29b62dc8a8094cb) (w 0x1dfc540c4830ad9 0x287254ac7cd0d62 0x78c1c883e10956 0xcbc3294a1d80ca))) (q (q (w 0x1f7c3b58a12952f 0x1c5c38d86b30d6a 0x284e1b485450606 0x1d9a54cc5010979) (w 0x13343ef87678f8a 0x18cc31c89df1537 0x1d12509c5451426 0x2a7e3c08a9d8f8a)) (q (w 0x19b2550c56b07e6 0x1c5a549c71d1526 0x2a8e3ef87178f8a 0x1a92552c6910606) (w 0x2a9e00486fd0f86 0x16942d482810c11 0x9ec140824e9553 0xd541334aab8c12)))) (q (q (q (w 0x2abe17b8aad869e 0x15aa558c5ef0cd9 0x1f343374ab39386 0x25ac3374ab58d62) (w 0x2aa255cc56d156f 0xafc16e4abb8762 0x2afe3e18750957b 0xbe2560c62f0b31)) (q (w 0x15142664ac38592 0x63429284fe958b 0x2b2630085a4958f 0xc0a565c3690701) (w 0xd641334acd857e 0x26bc3484acf86a2 0x6e41a1837695a3 0x1abc3564377837e))) (q (q (w 0x1abe16680f68d5b 0xbdc1b9827d04cd 0x2b4e164895305f2 0x1daa56ac9610f95) (w 0x2b5e38d876b8f0e 0x2b3256cc2cf04cd 0x198c3244acd86d2 0x2b7632c866e95b7)) (q (w 0x15aa4ecc9d90e11 0x25ac2b64adf8906 0x27164e2837c95c3 0x26fc2b34ae38ace) (w 0x27664ec82de937f 0x19ba572c5f11181 0x272c1be4ae79506 0x159a575c2df15d3))))))) (q (q (q (q (q (q (w 0x26b42b34aed956e 0x2bc62dc864c95df 0xe0c579c9ab0cd9 0x2bde15f8a7e95eb) (w 0x134c56bcad7060d 0x19b257cc137057e 0x1e1c3a44afb8bf2 0x2bf630f866c8e93)) (q (w 0x5b236ec6b70db9 0x12242b54aff825a 0x1a9c35280089603 0x1a9e0c581ba8d4b) (w 0x5a2581c5f111f1 0x2b641894b05825a 0xbd2583c1e30442 0x1adc38e4b098592))) (q (q (w 0x2c2e166801c8e3b 0xfca586c21904cd 0x1adc3884b0f8906 0x2a9e55382528e23) (w 0x15b2588c31f1585 0x120c1f54b13953e 0x1bf637e8252962b 0x165a58bc6370605)) (q (w 0x1d442064b198c5e 0xd4c1a682668ea3 0xbdc0fb8b0a869b 0x26ac338435385fa) (w 0x1ebe3d887ae9357 0x15b43168b0b8f06 0x2c3e5898b0e9637 0x2a7c1f54b138906)))) (q (q (q (w 0x2c7e0c684fe963b 0x2c8638487cf0da9 0x1ed2591c78f0e85 0x1ade398862d0d6e) (w 0xbda592c03f05ed 0x19dc3244b2784fa 0xda45008a448cef 0x1d1e3d887469403)) (q (w 0x3cc16a4b298db2 0x2cae594816e81e7 0x1f64522863313bd 0x2cbe35c8b2d8e26) (w 0x1fda598c56b0efa 0x2c22599c4830912 0x1cac1c04b35863e 0x5bc4a8856c966f))) (q (q (w 0x2cee18f89529673 0x1a4259ec6030b4d 0x1a740044b3f8c66 0x2584383469d8d3e) (w 0x2b5e56b84d09683 0x134a5a1c137057e 0xd8459d4b45825a 0x63420e4b47825a)) (q (w 0x2d2e3e286d69693 0x2d3e0b48b4d8e56 0x284c4224b518702 0x2bbc5624b53905e) (w 0x1bc0b74b558a8a 0x25625acc10516af 0x1f6456284d3168e 0x5b25a3c5450ec6))))) (q (q (q (q (w 0x2bdc45e4b5b80d2 0x2d762a28209114a 0x2d7e16a82650839 0x12fc21c80ef0a42) (w 0x1922545c4c11516 0x19d4299852116be 0x39400e8041097a 0xf5c25584dd1516)) (q (w 0x16ec03281e30722 0x297652e88369517 0x2d7629e8a8b16b9 0x194c1878a731115) (w 0x2d745afc21d0b72 0x260a5aec53d0a8a 0x12944158b618a6e 0x1d8c3848ac5133e))) (q (q (w 0x1df43bf86b90d62 0x220444484830ad6 0x15aa5b1c391076a 0xe5c5b2c483163a) (w 0x8cc3248675097a 0x2d7c445846109ae 0x1940f183b516c6 0x29b45788b5d0b76)) (q (w 0x16e4329830b043a 0x19d44ed841c8467 0x101226bc6490cc6 0x1df4019856b08de) (w 0x14041d186b9098a 0x2d5420e801d0ec6 0x129425684af158a 0xed41c8889509ae)))) (q (q (q (w 0x135e54884d696bf 0xf441e68b5f1115 0x874329830b0466 0x16ec2dc806503c6) (w 0x243a119caf116ba 0x15aa548c8c71426 0x1dfc1c18b5f8c42 0x1a3438486b10e52)) (q (w 0x1f645628631133e 0xe8c2024b638ec6 0x15ac15e846f09ae 0x1ae4383877d05be) (w 0x284c44e810316c6 0x29741da839116a6 0xf441e68a9114d2 0x8240f183b50722))) (q (q (w 0x2d742dd85b900ca 0x29762418b3089af 0x29f2548c82f106a 0x2cb61b48b2d0d72) (w 0x2840a080e10329 0x1a8c20f86c50da2 0x1be437d841d0d3e 0xdac15882530ab6)) (q (w 0x94024807106ca 0x5a40b7837d0706 0x1c2436b872f05ca 0x1ac435986b50dca) (w 0x15ac3bf87810f0a 0xf5c54581030906 0x2314463889d1176 0xe4459688bd109e)))))) (q (q (q (q (q (w 0x5061048b5d1522 0x12ac47a8a5d1179 0xe440a085371306 0x2d74032820903c6) (w 0x16e4329823509ae 0x20bc2528b608283 0x1ae43b18b63158a 0x22ec241856b0efa)) (q (w 0x135c0a08a13113a 0xe44329832f046a 0x19410481e3076a 0x2bc41198b5d0b72) (w 0x1c2416f414194da 0x27642b542338d62 0x211408182bf0906 0xf441eb8905143a))) (q (q (w 0x8241da8af9122a 0x2d8442244d7928a 0x1c4c35c8707133e 0x4dc5a18307094a) (w 0x135c29e8a8b122a 0xed41c888cd057e 0x22d4032820903c6 0x135e5368af10282)) (q (w 0x50426b821d1135 0xca455683528283 0x29921a9c1e30432 0xd4c44d44d7879a) (w 0x78c0328a0f128a 0xe4426b43538722 0x135e2dd85b900ca 0x12fc21c85210839)))) (q (q (q (w 0xe441f084ab0982 0x89c1648aae8d3f 0xc7c32946a383c6 0x1df43ed8b468d67) (w 0x1514598856b1106 0x1a7c24183d71116 0xed444a84d71112 0x78c0328a0f0412)) (q (w 0x5041a989a10722 0x1df42b341418b72 0x135e31c830686a7 0x193234fc3b10b51) (w 0x18e426846b58d32 0xe0c5a6816c8d73 0x19641b48ae68d8b 0x1b5e082816e8da3))) (q (q (w 0x78c1c88a6907c1 0x6240d346e580ca 0x1d8e2b086988df3 0xacc36241418282) (w 0x29c06b478580e2 0xb7c319866e9307 0x1ac438487cd13b3 0x2baa3e6c77f0d63)) (q (w 0x287252ec2bd06c2 0xb7a372c6e507a2 0x15aa50ec6db144a 0x5b2512c4d3135a) (w 0xaf41894a659652 0x2a2e4d68ac494db 0x223a548c3b10989 0x120c4444aaf8be2))))) (q (q (q (q (w 0x2ca6280856d15f3 0x2cb644585451135 0x2cc625782d10c91 0x2d1e2a2865915d9) (w 0x4545a9c18901ed 0x2d8625782d116bb 0x27620a0c14115e1 0x5c24ecc7d50e1e)) (q (w 0x22d450988a507ae 0x22cc457822704be 0xc9453d832b065a 0x78c10486530c9a) (w 0x16e40328391076a 0x5c60a081630b76 0x194a578c08301a5 0x5042dc8b63864a))) (q (q (w 0x34421b849a96cf 0x12c420e443781b2 0x1934196826096d3 0xe440f183d70ca6) (w 0x5042dd85b900ca 0x5c65b3817105ae 0x9864418a131115 0x16e42ddc32d0ca5)) (q (w 0x8241308a138282 0x5c60b88b67076a 0x226a130c4af1435 0x22620b8c1711426) (w 0x16e40a08653065a 0xcb432a414182e2 0x284e07381b882e3 0x60c401808f1135)))) (q (q (q (w 0x2dae57482dc96cf 0x19aa5b6c5f10cd5 0x19a43b14b6f8a02 0xd1c32441418282) (w 0xcfc1ae43498692 0x1d8e159837e86bb 0xd7a5b8c32b0ca5 0x27e43134b7384fa)) (q (w 0x5043264b758d1a 0x27ac18441418b72 0x11945a449eb8702 0xe444bf81bf0376) (w 0x2dde2ab857e9693 0xb7c0818a691089 0xc1c38987db0e0e 0xf441e68915026e))) (q (q (w 0x1941c881e30412 0x87446682bf128a 0x2d0c48a47139136 0x1b9425f83d7094a) (w 0x3e408188450a56 0x25141da820905be 0x233415f81411246 0x1372372c89b043a)) (q (w 0x24544bf83d716d2 0x1c54183812d026e 0x82437287090f9e 0x50449189450722) (w 0x226c10e88cd057e 0x2da62ab8a7294d3 0x1f3c38a8307025a 0x1b94207870907c2)))))))) (q (q (q (q (q (q (q (w 0x233415f871314d2 0xe44104889b043a 0x1b960a0892300ca 0x1c262d4843b0b4d) (w 0x1c4e4138a370ca5 0x1312372c5b90dca 0x14042cb8a69872e 0x14ac4224b798c5e)) (q (w 0x194c194889a96f7 0x1b9637288b50b72 0x13025a7cb4f0705 0x52c1894b7d8956) (w 0x18dc2cc4b7f864a 0x28fe51f86269703 0x13445c1c6350b61 0x190413a82f4970b))) (q (q (w 0xfca5c3c27b0d06 0x2e406c4b89890e 0x2e36306868c9717 0x17025c7c7c50fbd) (w 0x1e425c8c5c70b1e 0x155426d4a5f94be 0xb245928b349727 0x12c42a884da964b)) (q (w 0x2e5e25984de972b 0x12ac26f4b9982b2 0x2e760ac88ea9737 0x1e625cfc6591291) (w 0x16cc3ccc66d13d2 0x194a4f4c58b0be2 0x118c30e4ba18ba6 0x2e9659183f09747)))) (q (q (q (w 0x2e9e30b86191411 0x283a5d4c6350b69 0x163c2df4a0f8722 0x2eb62e686529757) (w 0x18aa5d7c7c50f59 0x1640c04bb18f52 0x196430689e89767 0x60c01a82f8976b)) (q (w 0x256c3134bb7823a 0x2eee31785b09773 0x161a5dec12105f1 0x14b62968bbf8926) (w 0x1f623c8c7c50f21 0x2e3c3ce47d99382 0x2e3e3b484cc9383 0x25fe45088af12fd))) (q (q (w 0x16023cfc7b10f3d 0x19b25e0c5510a3e 0xed42e24bc38be2 0xc525e3c60b178b) (w 0x1e4a2dcc4df0b72 0xcc0be47938f62 0xdc2604bc98302 0x2f362e386529797)) (q (w 0xbe417b833d16e5 0x2f3e09082f696e7 0xc423a2cbaf0e89 0x2ea42684baf8442) (w 0xd2e0c5834a97a3 0x69a5e9c5290d11 0x16c2e04bd58316 0x2f6609084c097af))))) (q (q (q (q (w 0x2f6e33589990c59 0xbe25eec64505e9 0x12ac5ec4bdf8c8a 0x2f8e22180ae97c3) (w 0x1382356c6ad0011 0x19645ed4be58aa2 0x2f9e112831497b7 0x6fa5f4c3bb0b6d)) (q (w 0x2cc06c4beb8172 0x2fbe12f835e97db 0xc525f8c1ff05f1 0xa7e1648953053e) (w 0x2fce1bf89e70d25 0x1d141f94bf58c1a 0x2fde243860d0c56 0x100a5fcc58b0b65))) (q (q (w 0x2c9c17c4bfb87aa 0x2ff61b08316964f 0x15e40c14bff8412 0x1cc639987309803) (w 0xd841884c0386fe 0xc5c15081be980b 0x121c31642a186ea 0xeec2c585b4980f)) (q (w 0x17bc32b86869813 0x2b4e14f8ad29817 0xc42606c0eb0c91 0x27043494c0f80c2) (w 0x1e763e2879c9823 0x255a609c529097d 0x52c0be4a7594ea 0x305e2cf8680982b)))) (q (q (q (w 0x1cd260cc6590d1d 0x80a55fc40d157e 0x30a60dc03b04fe 0x78460d40c388d6) (w 0xb560f282d49837 0xf92333c5ed0ccd 0xe441ef43e58722 0xf8e1c883e287bf)) (q (w 0xf822c8c3950b21 0xe3c1d943e18722 0x89e0f182268767 0x8a2115c1e30455) (w 0x17a430e422983c6 0x181e2f386068c3b 0x80a304c5e70c11 0x784100420383c2))) (q (q (w 0x8160f082048403 0x3ca103c1e1040d 0x17a45d140f3868e 0x17fe2ef85fe9747) (w 0x84a108c1db0421 0xe1c1d0421383b6 0xf161c483c48743 0xf1a1e4c3890791)) (q (w 0xe1c1cf43c78712 0x16362f1858c873f 0x290a0f7c1d903dd 0xc7c5924a438102) (w 0x307619189fe964b 0x2e1a60fc6950ca1 0x179c5554b8786aa 0x2d260e38b489557)))))) (q (q (q (q (q (w 0x2e9a228c54b08a1 0xafc4fa4ba78bc2 0x1aae355800893eb 0x22350c6a10011) (w 0x1bec12940098d52 0x94e37f82528d53 0xcea139c70504e5 0x1d34206433b8e3e)) (q (w 0x1bfe3a7840c8df7 0x1032382c7530819 0x1d5c206471f8eaa 0x10be3ac842e881b) (w 0x115a3a6c75b08ad 0x1d7422b474f8ebe 0x13c63b784f088af 0x18ea2c6c78b0b19))) (q (q (w 0x1eec31d47538f72 0x1d5e3e0863a8eab 0x18ea3acc7bf0c75 0x1f6c3a6463b8f7a) (w 0x13c63ed84f08e9b 0x1b2a3a9c7cf0ea5 0x1ec422b46cb8f62 0x1d563e2875488af)) (q (w 0x10ba36dc7870db5 0x1e1c3a7442f8f0e 0x1bae39986ea8e9f 0x1a8237dc7c70df5) (w 0x1f2435446a18f92 0x1bfe3e486fe8d53 0x1bb235fc7c30d7d 0x1f0c37946ed8f86)))) (q (q (q (w 0x1cce3e187348de7 0x163239ac7c30e75 0x1e9c004458d8f86 0x94e3d382528013) (w 0x1b02382c7a70e09 0x1dec36346c18ef6 0x1b863bd86e08d8f 0x1dd239dc77b0e79)) (q (w 0x1dec3bc473d8ef6 0x1aae3bd86aa8eb7 0x1b8a38fc77b0e3d 0x1c9437b46e38e4a) (w 0x1b0e39286c28def 0x7220ac4150039 0xe3c00e43938726 0x1c9642a801c871f))) (q (q (w 0x723aec8e70039 0xe4400e4385870a 0xe561ca801c8723 0x72208c4110039) (w 0x221c00e441b8836 0x1dbe46e801c8ebf 0x723bac8d10039 0x23cc00e477991de)) (q (w 0x1e1e46a801c8ef7 0x723c5c8b90039 0x204c00e47a791c2 0x1ee646c801c8f63) (w 0x723ddc8a10039 0x20cc00e47bd8fea 0x6e00d841c803b 0x10723dfc8590839))))) (q (q (q (q (w 0x5c20e40118022 0x107643987be802f 0x3ca2c8c1e70b21 0x75c39240f383ca) (w 0x1d76438875c8e4b 0xe521c2c8570709 0x77c2c6439583ce 0x1d7e424875e8b1b)) (q (w 0x1dd23b7c8690edd 0x21ec3bc477590ba 0x1dee43f877a8ef3 0x1e2a3c3c8610f0d) (w 0x21b43d3478b90a2 0x1ec640487b08f4f 0x1eea3dcc8650f71 0x1fac3de47bb909a))) (q (q (w 0x76414801c8f7b 0xe4a3dfcb07062d 0x131425787c18752 0x2a9a3e1c529097e) (w 0x80a3e2c2c30582 0x1f1e17c8b27006a 0x4400b801b11d5 0x5141c747c9927a)) (q (w 0x51447547cf829e 0x8742e047db829e 0x1f9438e83048fd7 0x181c14286848feb) (w 0x20ce21d863f1027 0x14a44c384bf098a 0x92c13a820690ab 0x216610f85d11486)))) (q (q (q (w 0x7e4439c2cd05f1 0x12941cb84c0910f 0x1d7a450c4d107d6 0x301a45cc111023e) (w 0x22aa468c2b30be2 0x1a9246ac8a30776 0x133c26984a9077a 0x237630688aa91b3)) (q (w 0xb24470c1f705f1 0x28ec10d839291cf 0x204e409868091df 0x204a479c4af071d) (w 0x165a521c4bd0876 0x2de45e14aa7872e 0x1eac3c789690ce2 0x1d7a583c8d10be2))) (q (q (w 0x1eea5bcc14f028a 0x16fa603c14f028a 0x28bc16e4c21843a 0x309601f82f49847) (w 0x181a613c48307e9 0x9ec50c4c298502 0x1a9250cc6890d0a 0x150451c4c2b825e)) (q (w 0x11d423e840c9473 0x30be3208686985b 0x137a618c5f30c49 0x1a2c2b54c338c7e) (w 0x12c45634c358c56 0x3da563c6630ab6 0x62416684b302ae 0x1ed461a40f78226))))))) (q (q (q (q (q (q (w 0x1e942ff41138f12 0xb1c18245ff8e3e 0x159a61ac12f0f4b 0x2cc1c74c378a82) (w 0x1b3e00486ce9873 0x2ba61bc505186d 0x10c1d94c3b887a 0x30fe09384be987b)) (q (w 0x1cc41c14c418a6e 0x45c09483849887 0x311e1e783fc988b 0x12fa624c53313b5) (w 0x156c3e44c4b8252 0x313e26e8c4d8aba 0x31462558c4902be 0x16c2629c0fb0d55))) (q (q (w 0x1dea62ac58b0c1a 0x315e4a28011002e 0x21e051808701b5 0x3425f6c07b17d9) (w 0x189262cc0b3014e 0x219a62dc5df0bc2 0x31760ec81df0b32 0x20f2615c1331855)) (q (w 0x277262fc83507a2 0x262c4bd49dd82ba 0x1e243be871d12f7 0x318e2f8859698c3) (w 0xe1c1c688db11da 0x1794336893e98cb 0x19645e14c678bbe 0x31ae2f2866a98d3)))) (q (q (q (w 0x289a636c4ab187d 0x15742704a2782ba 0x31c632e866e98df 0x1f22639c0f90981) (w 0x5744754c758a6a 0x5845ce4c7782ae 0xa3c148868e973b 0x31ee07c816e98f3)) (q (w 0x136a63ec15f09bd 0x57c5394c7f87a2 0x178e2f185989903 0x42a635c5df18d5) (w 0x14c2da410b8d9e 0xa441468bf88d9f 0x113422985b08523 0x1b3e02886ce9907))) (q (q (w 0x165a642c421073d 0x11c43a84c878b16 0x1dcc07d85169913 0x322e3a887050d4a) (w 0x1a32646c15f0631 0x165a647c5e50bc2 0xf442de4c91885a 0x32562c586ce9927)) (q (w 0xdf264bc4ab0985 0x112c3464c9986c2 0x178a64dc5470ad6 0xd941be45e38bbe) (w 0x2c6658c866c993b 0xe3a64fc47107e5 0x5c3b74ca18086 0x19c2651c0110036))))) (q (q (q (q (w 0x12ac4e84ca584de 0x32a63178c9a994f 0x1382650c1e11941 0x1a3a655c3b50a7a) (w 0x10e429d4cad8cc2 0x6c1c84caf8982 0x32ce39a87509963 0x1e1a65ac46f0805)) (q (w 0x243c00d8011002e 0x15ac54f83f4996f 0x32e63988c9c953f 0x32ee393898b0d21) (w 0x32f629e8c811221 0x137265fc72306e1 0x58426f4b9d973a 0x1cc41be4cc187a6))) (q (q (w 0xed425584e29987 0x32ee65d837c998b 0xe5c36e8c7b192d 0x31ee2b58a9f0f12) (w 0x331e5a5872b06f9 0x1a4a5a6cb4d02dd 0x14943e44cc99316 0x199434345258a72)) (q (w 0x31dc62684e09997 0x25ee4b2897a999b 0xfd2667c6dd02d9 0x12f2668c6d90e8e) (w 0xe741f84cd38c7e 0x335e29987c899ab 0x19ac66cca5f0b2d 0x31fa210c5fb0842)))) (q (q (q (w 0xf2c26d4c7f8956 0x130421c83b299b7 0x3408b8cdd897e 0x2a0e5418adc801b) (w 0xeca66fc50d15d9 0x130421c8ce18022 0x1c743d14ce3897e 0x2b9e2868ae699cb)) (q (w 0x1c7a579caf306f9 0x1d42673c5470a82 0x1f92674c5470a82 0x139c2a74ceb9986) (w 0x251400d8c568a9f 0x3326664877c98af 0x1a4a573c65915cd 0x14042b34ced8fca))) (q (q (w 0x33c622c849a99df 0x159a23fc47f0ad9 0x78417a4cf38a1a 0x25442b54cf583ca) (w 0xf7426f4cf782de 0x32c267dc15d19f3 0xc12658c3cb07a6 0x33fe3938cfd92ca)) (q (w 0x15a2680c37d0c66 0x30b43154d039616 0x341e25589969a0b 0x17e44d5c9ab0705) (w 0x342e2ae84da9a13 0x1ec2014d0d8796 0x25ee1b4897a9a1f 0x17042de82a3044d)))))) (q (q (q (q (q (w 0x2cde5a58b369a23 0x14f40968c610ad5 0x1642689c4db09be 0xdc1fd4d158bd6) (w 0x1c9c1c04d178806 0x130268cc36912f6 0x309417b4d1b822e 0x34764c5868e984b)) (q (w 0x347e32c8a470701 0xe4a690c4f50ccd 0x26bc3464d238966 0x5743bd4d258ace) (w 0x34a632c868c9a4f 0xbda5d7c375175d 0x1942695c127069a 0x2cc0684d2d8d32))) (q (q (w 0x34c622e861c9a5f 0xe02699c06b02d9 0x17ec2cb42918522 0x1bcc1094d358732) (w 0x10ec1d94d378dfa 0x320e641856a9a73 0xc0a69dc0550789 0xc1a181c367041a)) (q (w 0x1aac6158d3d841e 0x16c269fc7010dfa 0x320c225c44b0892 0xe1c1f588ce9907) (w 0xc406b4d418712 0x10c43e4403181b2 0x1b9637285be9a87 0x441c84d458b7a)))) (q (q (q (w 0x1304293851b01ca 0xf826a3c063097a 0x1366031846109b2 0x80a6a4c3450ccd) (w 0x4b418b4d4b874e 0x353e08f81829a9b 0x35462ac848d0b09 0x354e30686591335)) (q (w 0x2dd26aac7530fb9 0x2f0a5bac60d0cb2 0x35663ee8d5792d2 0xe422081a3015d) (w 0x68e06980d904f2 0x28fa6adc46107c9 0x1d7a51fc5f10cb2 0x13126aec1430292))) (q (q (w 0x14a42624d5f8af2 0x358e2cf88129ac3 0xdc6b2c64717b1 0x17c458c4d67976e) (w 0x2fde1dd8bf69ad3 0x2f5a4e9c14d13a5 0xdc3af4bd780b2 0x35b631884ce9ad7)) (q (w 0x33662f88cd90ce1 0x133a6b7c5371055 0xc5a6b8c567135a 0x137c26e8065035e) (w 0x2ad43ee4d738956 0x14344ab8ab58cb2 0x35de3188aec9aeb 0x2de26bcc0830305))))) (q (q (q (q (w 0x16c3af4d7b8106 0x35fe244862c9afb 0x2c6a6c0c07f0725 0xf8a58dc2b30912) (w 0x360e26f84dd08c2 0x5240c04d858966 0x16c203bc0770392 0x1a4a6c3c60f0772)) (q (w 0x2c2c2b64d898c1a 0x5440c04d8b8c56 0x10c2d082029b1b 0x364652f86709b1f) (w 0x364e0be80570305 0x19c26a5c3a91a95 0x2c9c1014ae195c2 0x2ea44a64d9585f2))) (q (q (w 0x16f40a085be9753 0x36661ba8b7e9b2f 0x366e2e3858f0b49 0x36760aa815b0ebd) (w 0x367e328867d13ad 0x1d7a6a5cd4b0989 0x2e426d0c129022e 0x303c59d4da3844a)) (q (w 0x1841144c0f8592 0x394030875e9b4b 0x159a6d3c3130622 0x163c6cb4da995a2) (w 0x4d43564dab8b8e 0x1d4420688d90262 0xedc228874c9b5b 0x11464c589610c26)))) (q (q (q (w 0x318a3a6c9b70b61 0x26dc2da4c638b16 0x36c61e883fa9b5f 0x2e344fcc9f90c49) (w 0xe5c25e4db38c1a 0x36de25584bc9b6b 0x2fda6dcc3a70979 0x28d45c24bf780e2)) (q (w 0x27043474b8592c2 0x48e0918bf09b77 0x16626dec1611735 0x129c6b84dbf8b16) (w 0x140c6e1c53f1b83 0x2a044b586709b8b 0x372628485f71b8f 0x1342652cca50705))) (q (q (w 0x1c43f94dcb826e 0x163c3244dcd82da 0x12f402084be9b9f 0xbdc1668ca09ba3) (w 0x40c0b44dd385fa 0x375e19488849bab 0x374425f80e70709 0x25f227ec4f709fa)) (q (w 0x23c46ecc54506d2 0xe241c58dcb026e 0xe1c1c48b149bb7 0x2bf43474ddd8e8e) (w 0x1f743e5837b15fb 0xafc3a987b70e52 0xda432c838d0716 0x378615481be9bbf))))))))) (q (q (q (q (q (q (q (q (w 0x4946f1c3a90989 0x379e0e6857e9bcb 0x33826f4c2b10705 0x441c24deb8762) (w 0x117c0df4ded8036 0x37c614082009bdf 0x10026f9c3a70981 0x14dc3434df587a2)) (q (w 0x39c09283849bef 0x37ee38882de9bf3 0x4dc562854512f9 0x33f26fec38b0712) (w 0x5a444f86d3057e 0xec426080f9188a 0x136c09683d70b22 0x441a4855d09ba))) (q (q (w 0x374429b85330322 0x23946fe88d30956 0x31164788369070a 0x35842ac84351bd5) (w 0x37e42c085870f86 0x1a0419f8191038e 0x14a46e8863f0d0a 0xe1447288570d2a)) (q (w 0x37ae196888499fb 0x131401b81c30306 0x5fa6fcc11f0a6e 0xc140968885065a) (w 0xafc1be872712ca 0xdc65082fb113e 0x234a6fec385023e 0x1314255850116aa)))) (q (q (q (w 0x23c41b48dfd0982 0x47c6fc8191067e 0x33f446b8c451022 0xcfe1c2838b0712) (w 0x22da622c32d13fd 0xcfe47484fd067e 0xd5c6eb89551109 0xcfc07983470322)) (q (w 0xcfe1c288e909fa 0x19321a3c4910b09 0x25cc0b449558ba6 0x137a4b9c1371b96) (w 0x235a67ec4dd08c2 0x3d467e4df98a52 0x3b6472801b01da 0x3b429980e713ad))) (q (q (w 0x2d565aa88f081db 0x2d526fec32b05ed 0x37e4280838b0712 0x234c07380f5097e) (w 0x1c1c16f40ed81da 0x14cc4eb40f58f6e 0x37e629b89d696ab 0xcfa6ffc5cd0c99)) (q (w 0x1302076c4fd01da 0x12fa19fc4bf0872 0x377431d44fd995e 0x32be15682488c77) (w 0xe0c1048e0183d2 0x2d0e15f8b4305ba 0x2d0a701c5d91109 0x5b403487110e62))))) (q (q (q (q (w 0xe2c6e5876d0dba 0xdf25a1c1370712 0x19644ef4e0599fe 0x274e25589d29c0f) (w 0x16c2704c74707e1 0x18344b88e0b9382 0x2212706c38d0712 0x38463298e0f8b9e)) (q (w 0x19641b48e0d11be 0x18347058b8c9c27 0x382e32c838d0712 0x237a3acc76b0eb1) (w 0x384c4764e159c1e 0x385e1b4868e9c27 0x300a70cc5c70c99 0x375c44f4e1b86d2))) (q (q (w 0x23b47098ddf1c3b 0x3b645b88e901da 0x275a709c5270989 0x3e408188310a56) (w 0x387e6eb86509063 0x136a076c0ed11e1 0x18c26e4e218956 0x31544784e2389b6)) (q (w 0x1e34713ca351c4b 0x173c46d88df18ca 0x38a61c488850baa 0xafc32486570c75) (w 0x155c44f80f311ae 0x16441a481911882 0x4c45b838d0716 0x289c4678e2309f6)))) (q (q (q (w 0x23940768e290956 0x13ee2ea888481e7 0x6cc26f40f381e6 0x12ac71180f307ba) (w 0xf6427040f381da 0x12ac71141b382ba 0x164670588f087b3 0x18341b48c110b61)) (q (w 0x18ee1c6838911e2 0x38a645b8e0b8a7a 0xf62715c3691c19 0x5a714c0ed1c52) (w 0x137c270845b0962 0x1640308403143e 0x38be0ae84e29c5b 0x2e6a718c64319f5))) (q (q (w 0xf7471885c100c2 0x3b40798e2911be 0x38a603084de81e7 0x256e2cb895b0c49) (w 0x3192707ce0f0c99 0x802718c7650f1e 0x37745c746058c0a 0xe245c7c5cd119e)) (q (w 0x37ac4084ddd8716 0x194c1b4897d026e 0xe2456285451bba 0x34c42014e338716) (w 0x38466eb8e109c6b 0x1a544768ddf113e 0x38ce4788e3311ae 0x383a71bc71105b9)))))) (q (q (q (q (q (w 0x3cc46988b71c66 0x23b432c8e2a9c1f 0x387c715c69511e2 0x38ce29e857c9c3f) (w 0x235a71cc5590af9 0x195c3a94e1f9c3e 0x66c6e586850eca 0x194419688110256)) (q (w 0xe341c583890bb6 0xafc46f8e2b07ce 0x4c27d8529113e 0x237c46b8e1f0016) (w 0x235c46f8e2b0c9a 0x35842cf864c9c3f 0x387c42a8e3b930e 0x235c29488df1c56))) (q (q (w 0x72c0a481be9c3f 0x37360e68dcc9c7b 0x161471fc46f07d5 0x1da436e87471b9a) (w 0xe2c1c48dcb0eda 0x204409b8559070e 0x156406083431c7a 0x149c29580170322)) (q (w 0x38ac00988e509ee 0x38fc2c34e3d91ae 0x1da436e87471b9a 0xe2409b8dcb0eda) (w 0x16426e6c3870716 0x20440e585810a7a 0x387c4768e3d1b9a 0x234c46f88d71c56)))) (q (q (q (w 0x373632c8e0c8b23 0x38363d1871d1489 0x233c7158e030c99 0x3cc07688d70b22) (w 0x3b670788df116e 0x164644f8b431021 0x23c25a1c5451c0d 0xfac3a08961158a)) (q (w 0xe1c1c583890906 0x311419485909c1f 0x383c46785d90ca6 0x383e15f82de8b23) (w 0x221270fc0f905bd 0x3cc46980ed0b22 0x19f417b40ed916e 0x3ce5ec84c50c8e))) (q (q (w 0x286a2c8c4ab1891 0x38f62558e2b8236 0x388a71fc3d50801 0x155c4ee4e418c7e) (w 0x391629584be9c87 0x23a2723c52b0b05 0xe9c26240ed81da 0x392e25784be9c93)) (q (w 0x37b647280171bd9 0x37ca726c2870c11 0x163c2d44e4f895e 0x394e71183909ca3) (w 0x12f472ac63f0d01 0x161a72bc431086a 0x377c4764e598396 0x34da72dc69511e2))))) (q (q (q (q (w 0x1c47188530562 0x237c71288da800f 0xe2444285cf0baa 0xc12429ca3511d2) (w 0x34de15f88e386d2 0x214c3264e25826e 0x4dc471485391d2 0x23a272ec32d1022)) (q (w 0x20c416f4e5f8c9a 0xcb472e881111a6 0x1c7447488530e0e 0x23c430685b10f46) (w 0x22dc15f838d0712 0x20c64748e1d110a 0x214e15984870c55 0x385447488310ca1))) (q (q (w 0x1822418c8e91cbe 0x37344764e15850a 0x373470888de9b9b 0x396c478889f06d2) (w 0x23a445b88310d2a 0x37362588e229063 0x194a708c1110709 0x389c3a04e1d8b9e)) (q (w 0x1e843a48d409c4f 0x10cc72b4e5b8b62 0x397654e872a9caf 0x350272fc32b0ca1) (w 0x233c24183891c4e 0x236c41888d71c06 0x22142e788df0baa 0x18ec46f4e038c9a)))) (q (q (q (w 0x389e3d786288c77 0x376c4088deb0ca5 0x376e45b883111ae 0x15146ed8ddd0c75) (w 0x18ee45b883111ae 0x120c4a689631a81 0x23c24b1c38b119e 0x19a434c463b8c76)) (q (w 0x22126edce031062 0x1c746764ddd988a 0x3464182856b0c42 0x274429e812d18c2) (w 0x227c15f84ab18fe 0xda441888d71bae 0x234c5d688b711e2 0x12cc4e84ced8c76))) (q (q (w 0x344471685c09baf 0x136a6f5c5cd07a2 0x33b446f84ab1c16 0x380e31d88d3116e) (w 0x198c2908e0b09fd 0x12ac70183cb1bda 0x3b467688df0b22 0x376c476863b11a6)) (q (w 0x183472d40ed916e 0x291231dc38d0712 0x18ac31982af000e 0x22dc1b4868f195a) (w 0xe1c30f8596800f 0x14f42b54ced871a 0x236c6768e1a9bb7 0x1ecc003860b1b56))))))) (q (q (q (q (q (q (w 0x1c743a0898b0e92 0x35043a1878f0e96 0x233c241863b11be 0x22dc076883111ae) (w 0x26c4349400791e2 0x1ece08f8e1081db 0x29ca418c5d91341 0x46c4eb48b7829a)) (q (w 0x3506104824699db 0xfea003c00711d1 0x116c1fe4e03874e 0x544270807f1c17) (w 0x386e1f184da9c23 0x36da716c12113ad 0x12c426e4e5b874e 0x398e08f817e9cc3))) (q (q (w 0xc52732c15314e5 0x37c42d24e6785a2 0x23a26f8c6430b52 0x39ae0038e69864a) (w 0x602736c1111c9d 0x23a2737c14f00fe 0x258a738ce6b0ca6 0x307c46b88f10a8a)) (q (w 0x16c6b981809ce7 0x39c26b9c14f1b7a 0x258a27dc8e909f6 0x36f647885451bba) (w 0x15146de8b8f11bd 0xe2c1c4865311e2 0x2e3e0038e6911d2 0x12ac2608d730f65)))) (q (q (q (w 0x2e3c4698e6b000e 0x1e4c3e98bc2971f 0x236c478865918ca 0x235c60f88ed09f6) (w 0x236e0038325171e 0x12f25c7c0650f65 0x87418a4d738a52 0x236e46d88e89b7b)) (q (w 0x5fa6eec1cb02f9 0xcfa738c0370082 0xecc1c287b3095e 0x16d446f85cd044a) (w 0x1c1c683890412 0x137446947b391b6 0x1edc32c88f09ceb 0x28d43d98315057a))) (q (q (w 0x23a43298c650f1a 0x1c1c6838b1ce2 0x39a427d866911b6 0xaf416f44fb800e) (w 0x11842908dec98cb 0x137426f84bf067e 0x37b627d88ed0956 0xb441c2821b1109)) (q (w 0x1c19288db1ce2 0x14f42a28e749cd3 0x1fcc15984891392 0x39a418b836100ee) (w 0x39c432382d1070a 0x23c460f88d711b6 0x13ec4768007064a 0x1ecc5e688de8fe7))))) (q (q (q (q (w 0x2b143b4879f0b6a 0x194c1c6838b0712 0x1ece1048007064a 0x12ac26f8b8f1bd9) (w 0x236c73887b311a6 0x23b44788c1f11ae 0x1c474832509f6 0x13ec3f9831489f7)) (q (w 0x13ee00388e9064a 0x237c7398e3109a1 0x4b41c583890b9e 0xea41d8815311a6) (w 0x236c42b84fb0f9e 0x23a473580070ca6 0x174c5b144fb910a 0x1f3e04a81808f67))) (q (q (w 0x2b0a3f9c27f0401 0xc1a46dc31b03f2 0xf7469149c99302 0x27925c7c4e109ba) (w 0x6924f2c3dd0166 0x1872297c52f0152 0xb2c17a4d23853a 0x139c2064ded83f2)) (q (w 0x10c1004e31885a 0x16d414a82109cd3 0xc8c4dc4e6b8b62 0x39ce2c787ea9ce3) (w 0xb2418f812705f1 0x39de32c8d249ceb 0x332e1338acf1995 0x4400b801b0f61)))) (q (q (q (w 0x45c3574e799042 0x3945094e7b895e 0xd0e1a181909427 0x39f62468493002d) (w 0x259409b89810609 0xcf41334e7f92c2 0x3a417482d49d03 0x3a160a583169d07)) (q (w 0x3a1e01f80330489 0x6e23e2c7c505bd 0x172c73943438686 0x276e29389da9ce7) (w 0x2922744c449078d 0xb72745c3690a8a 0x2ba4746c1d903ba 0xcb44234ae99096))) (q (q (w 0x3a4615983829d1f 0x255a749cbb510f9 0x3943924e9599d6 0x8545568b2505ee) (w 0x75c59d8c0f0622 0x3a5e18f82c910de 0xbdc072815b0e49 0x2ab4592831f0592)) (q (w 0x3a660eb886f06ea 0x1c9468a83451819 0x7c410d821d04ce 0x3036164886f03ae) (w 0xbd474c8315108e 0xdd455682f7164a 0xc7c16481d710de 0x7f41b982669d33)))))) (q (q (q (q (q (w 0xdd455682f51d32 0xc7c164886f03ae 0x1c9609487249d33 0x3a5e74c8e97108d) (w 0x4b4663ccc702d1 0xc7c607836101f2 0x3a4a74cc0e50e4a 0x236c4234e9383b6)) (q (w 0x3a5c43c8e9310ce 0x3a4c5e6886a9d27 0x297c62e4e93863e 0x3a4c43385f11786) (w 0x3a5c43c887d0cb2 0x3a4e18f865094bf 0x2dca52fce9914bd 0x21bc59d834d022e))) (q (q (w 0x297c74b81d7053e 0x86c392831f0592 0xb241a68b73062a 0xa7c0eb8b3b1d2e) (w 0x211c437831f14be 0x1c96396837c83af 0x352437c1f91819 0x211a0cec0d9033a)) (q (w 0x2c9417a831510de 0xa7c16481d705ee 0x75e52f8b3b063e 0x1f84347836116fd) (w 0x76c30685b30f3e 0x211a437c65903be 0x21bc4354a5f8b9e 0x201c1648b7114be)))) (q (q (q (w 0x3a5c43c887d03ae 0x21be09488e083af 0x21d2470c1611415 0xdd418b41d783ae) (w 0xb244374a5f842a 0x8845d54b7f8636 0x27564ea84ce9757 0xbe2606c60d0b65)) (q (w 0x4dc1834e978c8e 0x3a6e0fe8b3c9d33 0x2a3a74ec4ab1be5 0x1e44f24e9f8c86) (w 0x21d4194884693cb 0x1c643cf8c0c9d43 0x77c0ee81db148a 0x21d470e8846981b))) (q (q (w 0x21f47508c0d10d6 0x16ca0ebc1d7109e 0x2a8c3474c0d9822 0x17543294c1186d2) (w 0x19642a2868c9d43 0x219c2f88c5c9d47 0x16fc23183e098bb 0x212c5108e8c9d4b)) (q (w 0x175462e4e8d83ae 0x3a9e1d384c298bb 0x1702754cea50fd5 0x211a755c21f07aa) (w 0x213a756c8750646 0x7740ed8ead1d32 0x21d2746ce8d0e2a 0x201e74688071d1e))))) (q (q (q (q (w 0x12fa746c4350b49 0x201c3294e8f894a 0x3a661918652900f 0x3ab622182870c0d) (w 0x1932757c325183d 0x18fc2614eb18d2a 0x29a607c8a689d67 0x21ac6048e370f45)) (q (w 0x17542e7885b10ce 0x7640ee81db0bb2 0x211c40381d71096 0x201e15a8b8a83bb) (w 0x161a425c09502f5 0x108c28b4b8b88b6 0x11243188ac49813 0xb3c1a54c9b9936))) (q (q (w 0x38de237856a8697 0x27520eec1dd10e9 0x2ba25e3c4d3178e 0x31ca0ebc36903ae) (w 0x75c4274ae9872e 0x75e43e88471d32 0x35cc2808a8110c5 0x166c43c8397097a)) (q (w 0x1e843c789c318ba 0x21f430685b30f36 0x173c433885b10d6 0x211c0eb85d50bb2) (w 0x12ac0ef81d903b6 0x375a0ebc1dd10be 0x12ac60941d9828e 0x7764e08b8c83b7)))) (q (q (q (w 0x20420ebc1d710e9 0xe342c641df89f6 0x13ee2218e4c871b 0x239a2c6c31f181d) (w 0x5744f248118636 0x14be0e8852e908f 0x3612427c5df1c61 0x2c42c485b8026)) (q (w 0x17fe2ef85fe90b3 0x3422210c4230841 0x152c228485f8562 0x264005809a88a3) (w 0x128c20784a08133 0x36257800c8137 0x1142250c08110b1 0x24c3ff445188e6))) (q (q (w 0x20447544a3912e 0x3945cb4859912e 0x75c0808c5290c7 0x49c4c28a1690cf) (w 0x3ab40d5486b8a6e 0xe7a43cc68910eb 0x239e3a8887d8e66 0x193a4f2c1ed05c1)) (q (w 0x10ec3444a178646 0x25944b089c8972f 0x12a409884d09393 0x17541234c0f8776) (w 0x2c5e58b85b298a7 0x317602185a10765 0x31ce24185f115c1 0x162c684c3bb0b61)))))))) (q (q (q (q (q (q (q (w 0x375e14e8d309b0b 0x133a651c9291945 0x51c3bd4e318262 0x1ddc2a64e4d82a2) (w 0xeec2684ead8dfe 0x228654e88a09d6b 0x18d41cc85f30b2d 0x3ae650784be9d6f)) (q (w 0x6fc0e081c30321 0x4e416383068323 0x35e608e8d78858f 0x36fa560cac11785) (w 0x17c46a94d919b22 0x2e2e5c585809d77 0x18aa75ec5310d0d 0x17fa75fc28d052a))) (q (q (w 0x17fe312862b04de 0xdea4d8c9b11719 0xda415f8cff99fe 0xa941418e809d83) (w 0x6ec4f981a5034e 0x45c443800c854b 0x15c02d84e0910f 0x10ac2fa8a0893e7)) (q (w 0x3a060eb859b0b32 0x1a325cac3d11729 0xf1a761c65f0a92 0x152c504473f8e7e) (w 0x42762c1d70a92 0x130a763c4970922 0x108c2b34ec98c86 0x75c5d34ecb8ad6)))) (q (q (q (w 0x1a760eb869c974f 0x1a82004c1d70011 0x75c35646a183ae 0x1a960eb86a48d5b) (w 0x1c02355c1d70d55 0x75c381470183ae 0x1bf60eb86fc8e07 0x94a354c1d70d51)) (q (w 0x75c46c425383ae 0x28260eb8a0891b3 0x42a645c1d71915 0x75c615410b83ae) (w 0x34fe0eb8d3e9857 0x1f126d6c1d71b59 0x11c450441d783ae 0x3b362ea8e988f8b))) (q (q (w 0x3b3e35586f50425 0x3024382c7050ee5 0x302635587008ee7 0x2eb2768c5cf1d31) (w 0x172c2df4ed3864a 0x91276ac58f043a 0x8241224ed7811e 0x162c3068c0c9db3)) (q (w 0x1d434e86ba981b 0x7bc35586ee8d77 0x3b6e04781808ddf 0x3b7637e86f30421) (w 0x18aa76fc4831479 0x15143494ee18906 0x4400b87b89dc7 0x1032772c91d0036))))) (q (q (q (q (w 0x18dc2d94ee78d5a 0x12cc0ac84dc9dd3 0x2e5e21c8b969dd7 0x6aa776c6410d01) (w 0x2c32777c287050a 0x2e942cb4b0d83c6 0x1bec3b88512974b 0xb7c01586ee8a27)) (q (w 0x1a8409e46ef85ba 0x95412f835a827b 0x1dc61298cbe8df7 0x170265fc31b1611) (w 0x1d42778c21f07ba 0x2b62779c5430a7e 0xc8c18b8313042a 0xea408f84c495b3))) (q (q (w 0x3bde01983fc9deb 0xc1277cc3a9098a 0x1a0a77dc2bf026e 0x3592341c5e70bda) (w 0x4846c982f71ba6 0x16fc03285bc9acb 0x38be1ee8e2e9dfb 0x3bfe0c080e50305)) (q (w 0x28fa780c65912e1 0x174c2d34a3f8c1a 0xf642558e1a9e07 0x331666285b69c37) (w 0x3422782c5f91411 0xed462a4f078c6e 0xc446d283129e13 0x231c0af83169b4b)))) (q (q (q (w 0x20fe081883e9e17 0x134a786c3bb07d5 0x1ab439f4f0f826e 0xc641da8b448e7f) (w 0x3c460f485a6968b 0x3c4e18386391b95 0x39a62d38e690b49 0x3c562f585e704b6)) (q (w 0x133a78bc4a90ea5 0x1845d94f198272 0x51c088817e9767 0x3c76295857e9e37) (w 0xe4278fc1530301 0x3462020c04101ce 0x134a68cc545026e 0x3082790c5451bb2))) (q (q (w 0x35ca610c5eb0bd2 0x12ac6e84f238956 0x28ec26e4f258a52 0x3a161908e849e4f) (w 0x2822794c36b12e1 0x14dc1ad4f2b86ce 0x262c4ac894c9e5b 0x4641af4f2f92c2)) (q (w 0x4fa08cc2f505f2 0x4b418c413f8d42 0xeec5d44f3186c2 0xf0c09d8bd09753) (w 0x3b8460187b497a3 0xd841b48f0a9807 0x35361b08d4c9e17 0x2ea2714c0651c51)))))) (q (q (q (q (q (w 0xf8a5d4c961146a 0x18445044f3380ca 0x3cde19286509e6b 0x3ce62f585e70b4d) (w 0x225279dca511df5 0x342279ec653065a 0x26c43be862f146a 0x151430684830ad6)) (q (w 0x26043fa86929e7f 0x151409b83691bb2 0x3d0e1588a089e83 0x231c7a2c3231129) (w 0x365c499860d1e82 0x20844a285eb0bd2 0x193434a891d1e7a 0xca444a4f478ca6))) (q (q (w 0x20fc5754f498ca6 0x231c74183691436 0x20847a282bd04ca 0x243c25586491e7a) (w 0x194c2f585ed1e8e 0x20867a488af128a 0xb7c18280df0ddd 0x2bec5e1820f057e)) (q (w 0x1c4438e8659159a 0x3c043ee89690fca 0x824566483f86d2 0x17a461085bf118e) (w 0x1aac37a4c218bd6 0x16bc5524f3d9cd6 0x15146ec8f211302 0x2a9609b83691e82)))) (q (q (q (w 0x2e9a7a2c483140d 0x20fc4994ba78a06 0x1c744638c211e8f 0x2f0c44a87d70646) (w 0x194c4728f49115e 0x20844a089450cb2 0x231c2df8f469843 0x22bc78a8323045a)) (q (w 0x30844948f391e92 0x20844a08653128a 0x17a647285eb0bd2 0x386a2f5c647097d) (w 0x18d468448218a7a 0x15142b24c21929a 0x355c3cd4f158906 0x2c8c1f54d578cb2))) (q (q (w 0x196c5044b238b2e 0x130408d853a9e73 0x8247854f47897a 0x28d44c58bf90d26) (w 0x1064410856b0efa 0x120c30685d51252 0x1a5448e8f3f121e 0x176447f8651128a)) (q (w 0x17a444a85cf1266 0x20861f486248833 0x1f843c787af0b2e 0x8247858f010fba) (w 0x31546c28bf9121e 0x10644a085f11aae 0x23fc2c589450c1a 0x17542ec89331252))))) (q (q (q (q (w 0x10662f488950b9e 0x23fe2fa85f31411 0x1fd2487cb4d0705 0x4dc703897d1302) (w 0x2a6c5c647f586d2 0x18d43ce8d08923b 0x18345c6891d0fbe 0x27142b5491d8776)) (q (w 0x96c1948f2c9253 0x17b42f3868104ca 0x17a420c864b0d06 0x20fc457425b912a) (w 0xc8c1948933118e 0x10642f488e50b9e 0x96e12d8941128a 0xe0c68f87310225))) (q (q (w 0x96c44a41138906 0x99602f83e284b7 0x3c3a20cc0fd1a7d 0xb0416e45e78a8a) (w 0x151c30b868c8bd3 0x185e2958b768bdb 0x12bc168815516b9 0x15242a587508d07)) (q (w 0xe64648856c912b 0xd9465648af88f2 0x239624c857e918f 0x159c2b585031859) (w 0x4c409a86ac9267 0x251632e866c9283 0x57c5b4497d9412 0x2d7632c8b8c9537)))) (q (q (q (w 0x1892648c2b106f5 0x1bf2785c62b04de 0x3c4a35fc0750d7e 0x3c3e09b804d0096) (w 0x3c4e1b583650e01 0x25c212dc25b1279 0x3cb6306893d9776 0x3b127a4c0370305)) (q (w 0x4945484f4b86ca 0xc5c10485b69523 0x3d3e31785b29e9b 0x11fa7a8c60d171a) (w 0x4ec352447f8a12 0x1a7436681089ea7 0x1a761078bd08213 0x1b3614982970b65))) (q (q (w 0x9225e8c4830ac9 0xf0c2684f55840e 0x161a7abc9410d5a 0x1b0c03a4f59839a) (w 0x3d76159862c9eb7 0x36227afc1eb05c9 0x17025ffcf5117fe 0x113c3124f61844a)) (q (w 0x185434944498892 0x3d8e0598066889f 0x1fca7b2c66318ad 0x78c188403b8076) (w 0x4e426847f383ca 0x3da605081949ecf 0x1e927b5c63d0b49 0x180c10047a58272))))))) (q (q (q (q (q (q (w 0x99e12d82669edb 0x1efa55dc25b1575 0x96c56947bf84b6 0x2b3e12d8ace95a7) (w 0x2aa21a6c25b0699 0x96c5a44aa984b6 0x1a8e12d86a29693 0x42556c25b1559)) (q (w 0x96c50c401184b6 0x5e12d80169433 0x338a00dc25b0035 0x96c6704ce384b6) (w 0x34ae12d8d2a99c3 0x32c26a3c25b1a8d 0x96c6f54cb184b6 0x39f612d8e7c9bd7))) (q (q (w 0x3b1a665c25b1995 0x96c1524ec784b6 0x2b6612d8ad8854b 0x4f212dc25b1619) (w 0x1de209ec1df01be 0x443dd4b0d8286 0x3dc60ad83169edf 0x181a7b9c3670e01)) (q (w 0x6ac34384431dde 0x4400d878a9eeb 0x3de600d87789eef 0x3dee249848d18ad) (w 0x4400d80170f4d 0x6c00b8f6e9efb 0x4400d875e9edf 0x3e0621586249eff)))) (q (q (q (w 0x5240608343037d 0x3e0e3678e6a8687 0xb727c2c0a30089 0x172c7284f878c66) (w 0x4400b8f789ca3 0x7940f082f89ef3 0x70c0e487e89f13 0x3e2e04781828fd3)) (q (w 0x16727c6c1c31055 0xad40684f8f8be2 0x6940d581b1159e 0x62c1334f918146) (w 0x6ac0d380a70317 0x7e465f41a7959e 0xdd41b98266997f 0x85c05f806686e7))) (q (q (w 0x3e5677786869f27 0x4400d80170039 0x3e6613e86889f2f 0xffa152c1890549) (w 0x7ac16e4f9b886a 0x3e7e157837a9f3b 0x3dda7bfc0171efd 0x2f541334f77802e)) (q (w 0xa4c1094bd5959e 0x3e8e16387a51f43 0x1eea7d2c6450621 0x86c7b84fa781ca) (w 0xa960a182a49ee3 0x3ea60aa815b0f71 0xa927d5c6150d1d 0x18bc4b842a58032))))) (q (q (q (q (w 0x39cc5d18ed49f5b 0xdcc35382669f5f 0x3d361b08f4c8d4f 0x189a7d8cc7906f5) (w 0x2b3c7ca4fb38c2a 0x191418c837506e6 0xdd46f04f958c7a 0x37863f585bf1746)) (q (w 0x37727dac42307d5 0x5544754fb78296 0x3a942e04fb982b6 0x16fa7ddc5cf1d4b) (w 0x13ec0224fbd9746 0x3efe585862a808b 0x309a7e0c1350d55 0x2cf27e1c023005a))) (q (q (w 0x26645e14fc583ea 0x3f2603887fe9f8f 0x50c7e5c14911d5 0x124424b87c89f9b) (w 0x36be6d78dca9f9f 0x1f227e8c13702d1 0x1e462c4fd38ab2 0x2eee3068bba98b3)) (q (w 0x99a7eac60304cd 0x2ab46f68bdd167a 0x2f76125824f0532 0x268a6f6c1430f15) (w 0x1dea7ebc07d0292 0x1f43bc4fd980fa 0x10ec3044fdb8112 0x39627efc5a71fbb)))) (q (q (q (w 0x39664098681086a 0x16fa7f0c7310f69 0x2a2c78a4fe38c16 0x7e45188bdc9517) (w 0x26de4db8d8497bb 0x120c78ac5f11645 0x3f9e13586269fcb 0x169c7eec2851fb9)) (q (w 0x17545ef82fd0b52 0x7a46a04fe983f2 0x3743c54d41855a 0xb146aa8cac9fd7) (w 0x7c41334d558cc2 0x3fb617b82fd0596 0xadc62c4fef869a 0x11d41e08a2498b3))) (q (q (w 0x8342d94ff18a86 0x17dc7824ff38c22 0x3fd60a187ba9e0b 0x1c41598b3702d9) (w 0x3346668816c966f 0xfca7fbc4931025 0x3c1c1824ff98e8e 0x1db43b4871d0f3e)) (q (w 0xdac7d84f079d6a 0x3ece1578fb29f63 0x4d47fdc06b02d5 0x3ffe1da84cc9ffb) (w 0xf92586c1491619 0x4006200840508b2 0x3152801c60b0b85 0x250420650058776)))))) (q (q (q (q (q (w 0x7ec1d585aaa00f 0x124c3e450098bae 0x40361de8ee6a017 0x7ec1d580452011) (w 0x2b661b98ad8808b 0x32ba807c36b1db9 0x5246f64caf8412 0x5240a1877a9bdb)) (q (w 0x404e5908168a023 0x36fa6ddcdbb17f1 0x26dc4a6501583d2 0x405e14c822a936f) (w 0x18aa80cc24f0496 0x1d3280dc46f055a 0x24741dd894d0c5e 0x407630685450e9b))) (q (q (w 0x2ffa80fc4890ad9 0x1da43b5879f0fc6 0x1c4159890ea043 0x40961ba8318a047) (w 0xdf2813c21d1f5e 0x6340d25029969a 0x40b60f98372a057 0x3bca817c32d1371)) (q (w 0x78c12350318de6 0xf04773503383c2 0x19142e250358786 0x40e64e08d88a06f) (w 0x18aa801c3b52005 0x1d14312503b8912 0xadc15a82668e8b 0x12244e38762a07b)))) (q (q (q (w 0x41063558f12a07f 0x182c49a8ed51191 0x197c7618b8d13be 0x83c1e18ad69dab) (w 0x21e65678878a087 0x3dca6bfc2b31afd 0xacc5fa4f7386c6 0x310e62187b497eb)) (q (w 0x18041d28f6b0d01 0x41162a289489ed7 0x12241598fbf1601 0x1d36306874ca08f) (w 0x3b72824c3230ca1 0x412e1b2836b0562 0x41363128b0b0ad5 0x1332821c13b2085))) (q (q (w 0xed456b504f8ed6 0x41462df85bd0412 0x186c233846b06ed 0x133c0968bfea0a7) (w 0x41564b08a351316 0x5aa82bc6370b61 0x3db42d450599642 0x1842e04f6d8b4a)) (q (w 0x417604a8a30a0b7 0x39461d581fb1ca1 0x3d4651a898b1ea1 0x1dd282fcfbd0b81) (w 0x418600d8011002e 0x2b22831cb2105c9 0xd2c1334ac9874a 0x2cfe4f38b3e8697))))) (q (q (q (q (w 0x400a832c00b0401 0x2ee46df50678412 0x38e62468e389773 0x6023dfc3730f7d) (w 0x41ae19290698296 0x3f5260ac3251829 0xdcc1a54fd58cca 0x1a021a5c6870c06)) (q (w 0x3c4a836c6010a72 0x36ac40e506f8e3e 0x3622838c60b0c1a 0x36ac45450739546) (w 0xb0450450758c16 0x41e621a8812a0ef 0x1a2283dc1d101b1 0x3f5656786851faa))) (q (q (w 0x1a0283ec33d06b5 0x8848125079a0f2 0x16f411283e0a04b 0x2cf283fc61d0b7e) (w 0xc259ec6031f32 0x184c5d84f999d8e 0x3f525d8c47308a2 0x183c79a50818a62)) (q (w 0x125405484449e6b 0x111630083a50a72 0x2baa29cc9c70705 0xde416f4b3f967e) (w 0x30ea1bcc2bf06d2 0x52c6f64c3b807a 0x185e0e386169bdb 0x1cfa3e7c32d0f9d)))) (q (q (q (w 0x3e247f7473f8712 0x11604680449fdf 0x3fb27f4c3291fd1 0x3e245694fed99ea) (w 0xd0e00983429f13 0x23fa782c5df1e09 0xe2481a48ff8bbe 0x3cd62f08f348713)) (q (w 0x3552002c0051f45 0x3c7c84d5586da 0x178e2f18e809f23 0x49c29b85eb05ed) (w 0x71462c45eb86ae 0xd0e20b834298b3 0xd2a152c10d0549 0x79c7ca434b959e))) (q (q (w 0x3e460e28f909d03 0x35427cac6951bfd 0x11642de4d518396 0x3ffe7ff85bc9f47) (w 0x40d61968323101d 0x3782841c07102dd 0x190418c4de1843a 0x3f4e2a98fd2a10b)) (q (w 0x100c2e1845f0c39 0xf5410f80671f26 0xdcc5f586a6a10f 0x2fae67285b48d4f) (w 0xdf252aca550da5 0xab476c4b3f967e 0x36bc31b8ad69db3 0x186c6a24daf826e)))))))))) (q (q (q (q (q (q (w 0x12442c14d4598ae 0x422e2bd8182a113 0x42360e38fd30b05 0x2d2c847cf0f02d9) (w 0x1cac848c96512c2 0x181c66550938e4e 0x425615787029997 0x2ab47f650978562)) (q (w 0x426630d83e09fdb 0xe4284dc6450625 0xd84349509d87aa 0x170c322860b0632) (w 0x133c1da812d0b82 0x15144b0898b158a 0x428614a8ecea13f 0x1a12851c15b0ef5))) (q (q (w 0x3fdc20250a58c7a 0x3fd60a48ff49fef 0x5a2853c12d1a6d 0x5ba798c37d1e62) (w 0x25d40b45063a0c6 0x2aca854c12d12eb 0x404c1704ab3985a 0x25d2809c2c30262)) (q (w 0x2d4a4bac4a90262 0x8943af8115095e 0x5a25a9cd9d0632 0x4d4026895d92ba) (w 0xb940f681d6a157 0x3b0c50450ad9ebe 0xe0c23a86210562 0x270c3948ecb0ad6)))) (q (q (q (w 0x1c1c3878a211316 0x2cfc1b2836b215a 0x226c44988852156 0x1332855c4c7165a) (w 0x1cec38f8e8909d2 0x13a409a84ce9d13 0x2cfa744c71f1d12 0x11d474490af9e26)) (q (w 0x3d7c2b38ecb0ad6 0x1b7451089610f12 0x42ac0b786d50da6 0x224c447889b165a) (w 0xf9c2d684c7110a 0x3c4c1be50ab9102 0x4d403786ab2163 0x1c440b4816f1ebe))) (q (q (w 0x15ac3c487310dba 0x131c44d8b2d12ea 0x22242418893110a 0x42ae8558881111e) (w 0x2232859c6331f55 0x42ac85ac8971d62 0xb7c78990b2a157 0x28843558f5f215a)) (q (w 0x1c9c39481311316 0x1bc0358383169e 0x22244478893110a 0x4c482050b3921e) (w 0x1b6c394816906fa 0x1ac856870f1442 0x4d435c50b780de 0x258485682df077a))))) (q (q (q (q (w 0x5bc36a86d31442 0x42cc15882af216e 0x22244478893110a 0x220444b85cd1136) (w 0x198c40950aba156 0x42ae855880aa167 0xa0433c803f1a95 0x2a3c32685a51eda)) (q (w 0x191c5d74d4b874e 0xec409284c317aa 0x3db643b87bf1f72 0xb7a85bc4910afd) (w 0x1c444c5868d0c66 0x2cb42b587890efa 0x3dfa85cc4c71136 0x42e285dc5210a66))) (q (q (w 0x365c444860b0906 0x225c2e390b51a96 0x42ae44090ab0b1e 0x9827dfcfbf0ad5) (w 0x25440b44261822a 0x42f601f84c4a173 0xc5285fc3b10d3e 0x29b2860c1e503c6)) (q (w 0x326c2b54a6d86c2 0x430e15e83189937 0x23927acc4991eb1 0xdac7d548e5838e) (w 0x1efe86087bea18b 0x6340d88ec701a5 0x2ec0df41b1834a 0x172454750c78ab2)))) (q (q (q (w 0x116c06c50c98b1e 0x430a865c0bb037e 0x173c50b50c386c2 0xb7c861837ca19b) (w 0x4112861c21d0e62 0x2cfc4a450cfa19a 0x36f41b0832321a3 0x190410e812d210a)) (q (w 0x25844c58bc68c83 0x43344a481690da6 0x429434290cf0c82 0xabc3b84641843a) (w 0x2f1e2908cd68ee3 0x42a418c836121a1 0x335e16f82bd0c72 0x335a14dc29b04cd))) (q (q (w 0x42ac768821d208a 0xd6c0e28806a14b 0xb3c776828504ce 0x31c1b087ff0632) (w 0x11bc320838306fa 0x15ac034812d0a02 0x21dc0b781690ace 0x190610e90cf219a)) (q (w 0x1ca43208ed10d35 0x1c3c51086db1386 0x247a320d0ab214a 0x190685586411da2) (w 0x42ac3208ed11161 0x42966f490b08c83 0x1bc39890a98d56 0x120c2b58cf70f12)))))) (q (q (q (q (q (w 0xe0c15790aca163 0x15ac3c487310e22 0x100c864846f1182 0x1c0a08235045a) (w 0x433e2e78653118a 0x23fc158809f04e5 0xdac1b28f130e16 0x1ab40f68b3f05ca)) (q (w 0x984206871f105e 0x3ddc460878b09ca 0xf341d383a30752 0x24c8438403080a) (w 0x2c0423784750fe2 0x23140038ecb0ad6 0x3804172409f919a 0x1c440b780690706))) (q (q (w 0x27c3c487310dba 0x4d485888bb219e 0x173c4628007025a 0x27e466854512ea) (w 0x28844b0898105bd 0x9ce0b486d50da6 0x22fc4668545013e 0x42ac32088c9113a)) (q (w 0x190634a90cc813f 0x18fc3318c490f91 0x31245a4835a9303 0x191432382cf0fd6) (w 0x1a0414283730632 0x87471c89810d0a 0x3806294864110ee 0x42c6320821d19ad)))) (q (q (q (w 0xdf403782b12081 0x1ca40b790418706 0x43363878a210db6 0x18f42c784971025) (w 0x160e0e68de10b06 0x23a449d90cd2161 0x19044a481350262 0x1ffc2c1853d2163)) (q (w 0x14a470089012046 0x433e320812d1162 0x18cc1c189e71f55 0x42b416f82af06d6) (w 0x23a449d90d1a19a 0x172c480892b1292 0x4c409a90cf0ba2 0x3fda867c6411162))) (q (q (w 0x26041d48e51011a 0x19047008e391f72 0x288466b4e018a52 0x14f466bc1690daa) (w 0x87481187ff0b06 0x3aa22c1c6410a52 0x3ecc7a54ea9843a 0x1ebc7af8cc719ae)) (q (w 0x5a436a86d91442 0x17bc20f88e91276 0x163c34088131256 0x160c0ad8ea90c7a) (w 0x131c4a48e011202 0x190429488b1043a 0x11ec3124583a19e 0x3b143d788ff1c03))))) (q (q (q (q (w 0xac42a4854b0d16 0x335c36c836b06ca 0x24ec0b48cc7169e 0x24044958ec591d2) (w 0x160c4a485d10b96 0x1904458821d219e 0x1fac6e8909c8b07 0x3d2e322864705a2)) (q (w 0x262c5108fab2159 0x2bac39387290c66 0xc64495836106fa 0x8740968135204e) (w 0x3d2c4a488e91276 0x3fde32088770a52 0x87418c8361198d 0x190443b85291e96))) (q (q (w 0x12b41e6900aa04f 0x2346e88401080a 0x3fdc8138fb90752 0x3aa27fbc6410a52) (w 0x87400581251d02 0x3d5612a8f549d03 0x201c83f500b9a46 0xc6486385710c8a)) (q (w 0x316403c83730d4e 0x8745b08e8111d6 0x2d860e6852910ee 0x42b41be8fe11f65) (w 0xc6449585ef06c2 0x18f4322858f0d0e 0x4334858853d1bc2 0x4d481187ff039a)))) (q (q (q (w 0x24ec10e812d0262 0x24044a4852911d2 0x316632088b11fee 0x14f418c86451bc1) (w 0x8746638cd706c2 0x240481187ff039a 0x190c6e84cd78c82 0x3a060ad8fb91d52)) (q (w 0x131c7fb8c5919ae 0x316632088b10a52 0x9241be80691699 0xd841b9827704fa) (w 0x2d3643b821d0632 0x190c37d8d310b7d 0x2346e88125080a 0x56c7dc87c30752))) (w 0x21dc10e8f4b169a 0x5a6c6410a52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,11438305440071300866067),(3,1491011),(4,1805979735667294212),(6,125357748822163),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,7674638256168252850309),(29,98967322140813),(32,7342691439533838475398),(34,9298190447976543060101),(59,101165338599559),(67,62871559003799854209179781),(76,900812294652559497),(77,123159329702032),(79,5132021625728509873826402933088276),(97,131401304367238),(118,4685968444013859700798),(121,77682818845547915690320020),(122,4501446951832146821140),(123,118209647976595),(132,19948309149407446254534660),(133,19949194611137382822494212),(137,4686036001307006410800),(140,623978001639660807331530440857),(145,8449437547608159789189),(158,1992356458997481521156),(159,25994340200031293565616132),(160,1121523314164293729),(184,1153058409375146137),(197,783720904035377307),(200,549711270910478341008260219022),(206,62870636581021727692275848),(209,66800826099900788803485832),(211,626464157218677832465591206033),(216,37388999907751830774237726857619374213),(217,122060220784775),(235,6247244621162274576897000062631940),(236,1040449724912705683),(237,139103322169492),(238,1616862093402497118),(239,548888),(247,1315106069726666756),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(264,1324087980348203014),(265,1324114368627269638),(275,819750800968704134),(276,1035923583082487942),(277,1035927981531652230),(281,229251731570708),(297,1806001728584532012),(301,1040433780048076967),(304,16979828883),(306,1035941177416278159),(307,102266259734690),(313,3468379728163712974868),(328,13209309965288424849455),(333,860289795288826018),(335,828762948898250902),(336,8191183131675536392342),(338,8191345248616529993875),(355,1396163716931960851),(362,837769598330101906),(365,1387138925356941332),(385,1396172513025081391),(412,155039394127890),(413,15495814495159382851610),(415,14094540948),(417,8191286701821307068551),(419,9445746397715132317841),(420,124258908332187),(421,626473226191728011716364353693),(422,851279847053607069),(425,226505905651804),(430,1135011022027194523),(441,105015642783906),(443,8191174119527472611470),(444,571987392802979860),(450,80273342496835),(452,262474421489161483201370275844),(454,218259904036963),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(463,1459208065542299652),(464,1459221259950268420),(473,1026932878649892996),(482,12027664488512367419398),(483,12027736546106405347334),(484,12027736550504854511622),(492,14899929223),(495,1035945575865450695),(496,963883583378350214),(497,1035941177416278150),(498,1035945575865442438),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,28317776302989068642130713966038496449290116964356),(525,986377388634980484),(526,119860593524899),(528,4612235513113841639501),(535,129661279064764051601522700),(539,554659404659050867546205044872),(546,9335083938325132976273),(548,202317387915335),(549,1612345298024800335),(551,1720444882952634415),(552,1860056470931497033),(554,7933005284632488460420),(555,128452427041132916653998094),(575,1585335794821341201),(592,69823878703367138647023751),(593,136352931848208),(619,1396161517908705302),(620,122608969900183),(631,1878030185027371028),(632,124826092304153396034289690),(637,16913375373),(638,9298167939327006572692),(649,262472305979671133941301526556),(658,1139547059999326365),(662,9445872500153832251552),(663,8301958157414907936913),(668,53332622835760),(679,12913288357382778961998),(705,42540427886743338785057166303212806164),(710,1121500773102297223),(712,139102650998985),(732,576949881706115761722038304918),(733,136904768299161),(753,7220787912409933663549492291813412),(755,103367843486942513972305945),(756,169328750534692),(757,139100570427549),(758,14093884496543895789647),(767,7464233776522707283905759834374210),(770,71637304344289428509073540),(771,130307430383788),(772,138554371571884),(779,123709488234653),(782,16040706222),(797,900789751375331395),(800,9335174024612942373033),(819,138555311210682),(827,9482765988851342614706),(833,12282208403),(846,13209409044479287418887),(847,1044961022799282309),(848,1769950938648330244),(849,626453277144609765429198618758),(850,1787965337157812228),(851,549700692145365843807141281937),(852,1769972931565568044),(853,1823994134176776196),(854,1842008532686258180),(855,7748447747163028619411),(856,1878069770264682516),(857,136904768413877),(858,138555177107680),(859,176478864670768),(860,1540278906014556182),(861,21763099804354644795244548),(863,2150113698883855842732078723547140),(864,3318025),(865,3350793),(866,26389956968456),(867,3318029),(869,3481873),(870,1612345298024652847),(871,1612345298024325127),(872,69827377725495),(875,1261037034399662085),(877,3514649),(878,3547417),(880,3318043),(881,3350811),(882,75264413966151874183225470),(883,27807249431208058754859020),(884,3514653),(885,3547421),(886,3252517),(887,762601289780493551067883257862),(889,3252519),(891,3350823),(892,8117414157133615890579),(893,103915929854108),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,12876304794493026664514),(900,1044961022799618212),(901,3449141),(904,3547445),(905,136904767946776),(907,3449143),(910,3547447),(911,14942340130748496445506),(914,3473470),(920,3547457),(921,3252549),(922,3252551),(925,3318087),(926,3318109),(927,30830486416546749686530052),(930,180877045629008),(931,3481929),(932,3514697),(934,4685936917166730920009),(935,129661352860747545828704270),(936,14610298737421724516418),(937,1878068121400131634),(938,1896082519909613618),(939,1945622115810689074),(940,1544801748974714930),(941,3318111),(942,80273342496875),(943,92368775725188),(945,21475344401),(947,3449175),(949,3514711),(951,1026900988382969956),(952,38085074311363111414013996),(953,2515281262251981717995589676318748),(954,900800198816596040),(956,1134987379439861884),(957,80273342496894),(962,40133852315665),(963,963850593599782998),(965,819735405523927094),(967,3416421),(968,3449189),(969,3481957),(972,197370726793324),(974,3449191),(975,3481959),(978,1396163717401862163),(979,1035908187637710950),(983,3481969),(984,684627416702812184),(985,1121522214787014809),(987,1860053722890649650),(988,1008886589873487968),(989,810728206269186100),(990,657604719426961424),(991,1040432681274671254),(992,7785431330943300419718),(993,9335065921724982919302),(994,17614238560735380151456110419145769004),(995,68915560935102388437680265),(996,136354073264332),(998,1589839394112970772),(999,9187383865151929393302),(1004,3137845),(1005,1116993323170717828),(1012,88520953921552),(1013,8560329705973257527465),(1017,104465954168995),(1018,4686035996358532849689),(1027,7674633757517434462344),(1032,824258248953725061),(1033,9445872513899271258316),(1040,13577299093587768172613),(1048,136902688022697),(1049,77380587575316034992365765),(1055,4686036001304925888565),(1059,1040449722765156487),(1061,7416352313939464470676),(1063,15053034108739421585474),(1065,202317522083857),(1066,1153060608130424980),(1068,1117003218305491076),(1069,1035946125218201747),(1071,8389361709),(1073,118210788761747),(1075,14942159953224739758086),(1077,140754468380829),(1079,828761849185247365),(1081,828761848245551251),(1082,71637267518359673010102420),(1084,5192923325111595100091296790061204),(1086,1787970838340345860),(1091,900821092691943571),(1098,119688342092276803664707650),(1104,1042448881696495345230473117718),(1111,107607384908447333017559113),(1115,14899929241),(1116,92369245610118),(1123,210015244632123),(1128,1657393389127671825),(1130,8486403092793753395252),(1132,983027757818548728225922727940),(1133,1031424932129874068),(1134,1035926878865449012),(1136,7932928714643804070023),(1137,1396185707164614678),(1138,8302034753246343700625),(1139,262470492037476336092465086468),(1141,136349240836228),(1143,522466313918402277334697787524),(1145,950367834143244420),(1151,32946955232168386186657838),(1159,26389956952072),(1166,4686022490507923087433),(1172,53332622835774),(1177,123323420671528301392281666),(1182,115465624213971494951764030),(1184,15089828501747556081668),(1186,208915598770235),(1190,12618036868861838114889),(1191,12618036870511105556559),(1192,2892057),(1193,855785096552554646),(1194,140754200338633),(1195,1720444885033271358),(1196,1720444882952806462),(1197,4058770140507771895876),(1198,3468379737509561810964),(1199,3468379737509561810952),(1200,3383639),(1201,7379161553578062700611),(1202,3383607),(1203,2287643992258225815572),(1204,3416445),(1205,3121505),(1206,4612235516962065334364),(1207,1071984270166614182),(1208,1720444884832018494),(1209,3210102802481504526356),(1210,423386195406520339),(1211,28412966863747914364272657),(1212,1396183508611162134),(1213,1860056471401062422),(1214,63140865368411048762361011645593272364),(1215,1013432525396541492),(1216,1139548711078707401),(1217,62870636653085369849487502),(1218,16846127252),(1219,1153060608667254932),(1220,1396149973036736534),(1221,3383679),(1222,3137917),(1223,84122774044758),(1224,38386863152508585411797014),(1225,1013428127551529110),(1226,115462211010693),(1227,115462211281029),(1228,3121521),(1229,4612235518062315143248),(1230,1387137825643929625),(1231,1387154318519672857),(1232,136904768397481),(1233,1013411081497002120),(1234,1612349146651205702),(1235,3416349),(1236,120960373399705),(1237,68726725247024),(1238,2892119),(1239,3137889),(1240,4686022490508124471376),(1241,12416393268),(1242,1013394038865428616),(1243,33249260523596731722121289),(1244,1153058407294894249),(1245,1153022671891005494),(1246,8707894651363880632489),(1247,3579091739247999860806),(1248,3137895),(1249,3514721),(1250,2891838),(1251,176478126587984),(1252,15237433991081509568534),(1253,2629941),(1254,2287634983411247251476),(1255,1932097572764876880),(1256,1040449725517078678),(1257,15101255833),(1258,115465033918161135642271766),(1259,14765711508),(1260,1927609366165757972),(1261,123709152665801),(1262,122060220735623),(1263,1720444884831944759),(1264,1153058407294869673),(1265,1153060607929073872),(1266,11363649242107861958661),(1267,3137857),(1268,4612235518061979672614),(1269,279253416688271382),(1270,101715295805468),(1271,84122639171612),(1272,120960038019220),(1273,122060220211335),(1274,945882303675396962261567692846),(1275,92369245610036),(1276,210563859578960),(1277,3023207),(1278,819739254820618292),(1279,136902688047273),(1280,571987392601653286),(1281,84122639777844),(1282,196270073970736),(1283,226505905651792),(1284,262470492037476332793191841836),(1285,6789226075724801294471),(1286,103366442524819),(1287,896315842521899142),(1288,70125040170545079710187655),(1289,999887088206897294),(1290,1603336997244919844),(1291,1153058409375260841),(1292,77380587498732848208527522),(1293,139102315061396),(1294,154484940881940),(1295,1044947826982305928),(1296,3416373),(1297,101716168220726),(1298,3579091736498750930966),(1299,118211594494087),(1300,120959433678995),(1301,1387207095077863444),(1302,25703202864),(1303,2531376),(1304,1044936279962443912),(1305,8301741982433502462088),(1306,3383655),(1307,136901614051454),(1308,1720444883154198590),(1309,950360688727212182),(1310,4685968442363652587568),(1311,4686036001307274756144),(1312,70126220762169645747732615),(1313,77380587633867778487451858),(1314,1396185707164614694),(1315,1445725307562418238),(1316,115465033918152339079282710),(1317,15237582613719651172374),(1318,10478313637148706897932),(1319,101166009729078),(1320,2547774),(1321,208915598712924),(1322,1265541735216627734),(1323,3121461),(1324,209460522270740),(1325,37783433305389451108917273),(1326,105015373373460),(1327,828762948495548566),(1328,169882936098908),(1329,1711437685778554909),(1330,180871340670984),(1331,1017935026519163058),(1332,14764515349),(1333,112713432014996),(1334,828762946816958515),(1335,138555311251631),(1336,176475173437460),(1337,14899929238),(1338,4686036011753105244222),(1339,3121463),(1340,4686035995256873697318),(1341,1121498015665127448),(1342,3375166),(1343,69822679760934),(1344,193520556802121),(1345,69827377725502),(1346,209460522270756),(1347,1008928926440472731),(1348,67707742001203571661652110),(1349,38386973855493775927353414),(1350,29140413972500),(1351,1044961022799585444),(1352,125908846616709),(1353,170982447726700),(1354,209463475404873),(1355,9187523483888545759384),(1356,14094467165),(1357,15101255863),(1358,3449161),(1359,3579091732649990455304),(1360,3579091732649990471688),(1361,3137847),(1362,38387896242242555199545369),(1363,1603389776487817314),(1364,9298203974172413624516),(1365,76171071437359852419358856),(1366,1139514621721690274),(1367,125355600879725),(1368,208923115102330),(1369,129672347174268019105546306),(1370,210565000568924),(1371,194072191909980),(1372,563017030140919888),(1373,9298203974172413624453),(1374,169328482099236),(1375,11990861078954968186946),(1376,14021128846213328445476),(1377,828762948898160788),(1378,12618144956902162448454),(1379,139102919516317),(1380,9335097462319832735945),(1381,175930383720496),(1382,1396185707164639270),(1383,1139514621251829917),(1384,1589840495638200382),(1385,6789226077373598974100),(1386,3121495),(1387,26297162157928486757777430),(1388,9187302802008508219542),(1389,1139534965237235890),(1390,208915733127260),(1391,193520556818505),(1392,563009333559525456),(1393,53332622934078),(1394,1026920778988101686),(1395,572025878662856733),(1396,14093426709),(1397,34088417640468),(1398,563017030140936284),(1399,188572754493532),(1400,62870046267194771252543621),(1401,68727664902206),(1402,68727664902192),(1403,69822679785510),(1404,109962437861457),(1405,208915598884909),(1406,115466435870718985784246321),(1407,153941761531912),(1408,193520556818449),(1409,1026930674592751688),(1410,153941761531924),(1411,666601471106162705),(1412,846777897297813668),(1413,3023201),(1414,1134991228871409788),(1415,3579082725450735730696),(1416,1121496924677243028),(1417,436899746289336328),(1418,1477234008990990404),(1419,108210298332287599078989862),(1420,14021128846213328445508),(1421,59380138213393),(1422,1589814653826416708),(1423,9224371956933029675165),(1424,2531609),(1425,32644723813294625893433412),(1426,1121499673590669445),(1427,828761849185280148),(1428,1585388578292432993),(1429,180871340654600),(1430,117659019255903),(1431,1860056471401062438),(1432,137454121574547),(1433,109960827248721),(1434,1121499673590669476),(1435,328796859336409105),(1436,3579082725447514095624),(1437,1121500773102297238),(1438,77380587552798587014054061),(1439,572008833883742228),(1440,2810165),(1441,14093884498192760496183),(1442,846811137941312940441556729943),(1443,572025878663102551),(1444,8301953676907440742550),(1445,3449113),(1446,344404307621661239801959731333894649356308),(1447,26389956968468),(1448,279249566853939220),(1449,69822476669749444088144004),(1450,139102650998932),(1451,1261048029516038149),(1452,1261048031395127301),(1453,153940822007830),(1454,1720444885033345118),(1455,1585328098240086065),(1456,23478191431493902530716566355973767317331517816977),(1457,136904768413849),(1458,436900845800964164),(1459,6789122479188066942992),(1460,15101255830),(1461,34088417640484),(1462,1711436586065633372),(1463,1711489362825265260),(1464,136904768397465),(1465,76169374120719644240347284),(1466,4686036004056188305456),(1467,1013430876867526816),(1468,824251101054427268),(1469,123709890215964),(1470,14430011540),(1471,100617462030469),(1472,1603340847750209572),(1473,1612349146651058246),(1474,15237506057473788264470),(1475,9445872477612233072813),(1476,1477220814649696264),(1477,1153045214430617760),(1478,1720444884832018526),(1479,8523395679379461947524),(1480,1121523316177813670),(1481,1013428127752904902),(1482,1040455223679312073),(1483,1153060606586691772),(1484,118210789040275),(1485,14430027926),(1486,9150584977888808198276),(1487,16644022395),(1488,136904567234744),(1489,16040648878),(1490,32644723813290777401393160),(1491,21104030009139818081447655068085469228),(1492,15237474527328594370598),(1493,8781695141208258961583),(1494,136904701452472),(1495,1040432681274720431),(1496,572004986734059568),(1497,828754151395762311),(1498,572025879065829414),(1499,6789217068524942598277),(1500,4058770141607484588068),(1501,1612358493842235462),(1502,828761849185206425),(1503,9445746396615486808224),(1504,9445746396066401747101),(1505,208915598884965),(1506,1071983720075149383),(1507,139104865722574),(1508,828750302635278469),(1509,115458654150789),(1510,136904701681848),(1511,846777897163571353),(1512,1585320401457348681),(1513,1153060608667295932),(1514,626464157218722869561577939092),(1515,1044962122310688903),(1516,115461875736729),(1517,4686036004055449993264),(1518,76473118411300978417803400),(1519,1022418282630906004),(1520,118210654806169),(1521,1067447680156934276),(1522,1013430327111630998),(1523,8523224525002509566087),(1524,13208364209365737611302),(1525,1400676115538296870),(1526,7674750854956036792455),(1527,1135011021691650204),(1528,8449437547608159715461),(1529,572017632124321840),(1530,572013783833624593),(1531,38387195193896963441631249),(1532,1612349146651205670),(1533,8560329696077853819015),(1534,828762947891413055),(1535,945894395664112099662886658142),(1536,77681785940469776760602760),(1537,495449290224156720),(1538,828762948696850495),(1539,6752319063033396625460),(1540,262463237744553761983627837444),(1541,1139531664621265005),(1542,4685936921015491215398),(1543,12618036865012607426579),(1544,1400689311288770615),(1545,139103322128532),(1546,1121496923267866772),(1547,77380587633865579531305157),(1548,1720444885033402430),(1549,125355601207437),(1550,136902688039081),(1551,139104932864184),(1552,108211478923908318638039113),(1553,29140413972516),(1554,846777897163571333),(1555,1477234008990973960),(1556,130307430383781),(1557,14647012062339038109700),(1558,15053020599039849799746),(1559,1139540462862303411),(1560,1657385142790520909),(1561,138003139313814),(1562,1396149973036507155),(1563,1585336894333083677),(1564,7268746828455278141572),(1565,108313439338637),(1566,1026932878649893029),(1567,120960373399709),(1568,139102315258013),(1569,3022896),(1570,136902687924377),(1571,7674777890300112208007),(1572,139102315454665),(1573,120960373399685),(1574,136354408882380),(1575,1117010919182401686),(1576,1139547059596632247),(1577,75264081708555524902273188),(1578,1612358492500041798),(1579,119860593524862),(1580,344404307621661235872729443140613617950740),(1581,24696938576),(1582,1049450876786745509),(1583,7932996253789706584092),(1584,13023973324872827199510),(1585,1603350193733673028),(1586,169336803598356),(1587,25503432811),(1588,208915733127269),(1589,208915598762076),(1590,120960708944029),(1591,118211393142934),(1592,208915598639163),(1593,563005485268828233),(1594,1117014218254172317),(1595,136353871487108),(1596,1720444884831576111),(1597,544758600627463339923745218568),(1598,118211594469559),(1599,127008492937417),(1600,14899929271),(1601,13209454080476299665487),(1602,1459210814321369092),(1603,1603340847884836932),(1604,980480551227314684194674253890),(1605,168797668150216573936684183442075429158916),(1606,968378385771675814),(1607,210015244607582),(1608,21475344429),(1609,8781695141208057897161),(1610,1612345298225651719),(1611,120960709066900),(1612,2621631),(1613,945892588104301574292937302095),(1614,21475876923),(1615,12101501004952929615880),(1616,108312969494662),(1617,1026940575633997924),(1618,1711543788650594349),(1619,127008023060630),(1620,14094897809208564785231),(1621,118207567093831),(1622,1720444884026376251),(1623,8560050448707338248231),(1624,65894390187793823386845316),(1625,12064648055249806393410),(1626,1044945627757215825),(1627,981902380337037398),(1628,29059178555),(1629,69827176415294),(1630,136351723544662),(1631,1031427681043259561),(1632,968389382095954055),(1633,3547198),(1634,108207052178234428816678950),(1635,34086538362900),(1636,1589840494832894014),(1637,626466576767606675387157069981),(1638,1117010918779699332),(1639,238045945315336),(1640,2951807851951399550984),(1641,16846127300),(1642,12101519016052702380037),(1643,23112581841196227575643833427092237051333489901588),(1644,563005485335937092),(1645,999917328870793417),(1646,1026936177184374916),(1647,563017030140936221),(1648,8412697195593711812805),(1649,8412697197792869286036),(1650,2941239),(1651,122408425186410819356295234),(1652,119688342092277903713206338),(1653,3137598),(1654,120960708747417),(1655,193528878342238),(1656,1008921229187940551),(1657,1585335794821480477),(1658,103366442524835),(1659,3579091732646768836616),(1660,1040449725516660871),(1661,127008023134343),(1662,118211594543254),(1663,279253416822571030),(1664,67624126308374),(1665,1661881595122647120),(1666,1010270297291035981310715248688),(1667,118210990350469),(1668,13208364209366475923529),(1669,118211594543302),(1670,118211594543305),(1671,8560226109437932347527),(1672,70126220951332925597876358),(1673,532377692803725949911637147703),(1674,15436906723),(1675,1044949476249747589),(1676,4685909891718528237593),(1677,115461875736723),(1678,1860056473280561214),(1679,572025879065509936),(1680,138555311235258),(1681,16040706225),(1682,4686022494356415168604),(1683,968356942811529342),(1684,1720444885033402462),(1685,6789217068525882196125),(1686,138555177042104),(1687,6493974569610130817159),(1688,16040730798),(1689,1261048029516054535),(1690,13134644785966536564809),(1691,1396185707164639254),(1692,1067478469435760772),(1693,12027664488512367419431),(1694,11437445226701466550279),(1695,3456759802610970293228846808983953707041439748),(1696,8560118005444689322021),(1697,1117012568382750917),(1698,616564265785070720821954470014),(1699,68009825913684786888851607),(1700,138555311210687),(1701,626472924070994128539286405288),(1702,828762947890700311),(1703,828750302635163781),(1704,1153045213558153369),(1705,4686036004056188289104),(1706,4685968444562810036279),(1707,197370861035621),(1708,210564866326629),(1709,1035950524204638342),(1710,92369245626500),(1711,1157548812446998676),(1712,139103322013844),(1713,633901773896644844117984641221),(1714,846777897163423897),(1715,6789217058628868055173),(1716,1711563579859968068),(1717,887301495367737478),(1718,1540298698834763798),(1719,139103053348892),(1720,3579091739247999860758),(1721,139103322128580),(1722,4686035998008270110749),(1723,563003286044246099),(1724,6789217058628868120709),(1725,6752265019837868286089),(1726,896308694622478468),(1727,202317388062737),(1728,63778253305456582278062212),(1729,8486470663288422318214),(1730,13208364209366677250121),(1731,1612345298024783945),(1732,1720444883556876350),(1733,495449291499372592),(1734,7932928701997742358663),(1735,1049447026616762533),(1736,4612172463818771496996),(1737,828750302635262087),(1738,68915560935102388437680260),(1739,9187550532977523703905),(1740,1121496924476006553),(1741,1121526065091354820),(1742,100616589467780),(1743,9335174015814433439892),(1744,99517077823622),(1745,9187519006128649724039),(1746,69520245219352135872135336),(1747,57430765657770610532720772),(1748,4686022487209388245054),(1749,1121527164602982497),(1750,465523892125557326400555437718122614956036),(1751,31133049957879182753316889),(1752,8560329699926614810820),(1753,4686022493257306194000),(1754,14765670469),(1755,14765711556),(1756,125908847050953),(1757,38387896273771052065603622),(1758,8523224525002509721750),(1759,1603340847884836900),(1760,3579091739248268337174),(1761,436899747497435158),(1762,563003285842878486),(1763,563009333559525449),(1764,68725986926665),(1765,12617964804669589348377),(1766,122060489285767),(1767,1126026915805282482),(1768,14765670533),(1769,7268863942938726662278),(1770,1261037034668236822),(1771,16040730801),(1772,12655038445049581330454),(1773,193529012559952),(1774,1013411081497002132),(1775,572025876649533493),(1776,574474002033427413438683152534),(1777,120959769149573),(1778,120959769223301),(1779,1013431976714698897),(1780,2621485),(1781,75264155684704446714396840),(1782,84122774044726),(1783,8191295734861366821014),(1784,70126147096801536703266948),(1785,125908175888532),(1786,8560329699926145007752),(1787,1139548160517439645),(1788,139102650605716),(1789,238047824592916),(1790,9187325324955051303060),(1791,140754200355017),(1792,1657385143260258377),(1793,1044961021591625926),(1794,34088551858198),(1795,1720444885033271351),(1796,1914069978505052168),(1797,8228180212511533465736),(1798,1616862088905768998),(1799,169328482099220),(1800,64987400661665223802036359),(1801,123708817047700),(1802,138554371571901),(1803,1720444884832075831),(1804,140754200355045),(1805,1035949974515990728),(1806,136904701313193),(1807,169334790332466),(1808,14899929286),(1809,122060220809351),(1810,11437553330685045284889),(1811,1914090322020401200),(1812,118211594215559),(1813,139102315061401),(1814,120960708944025),(1815,1040453574143393927),(1816,12617996332616565071891),(1817,1153045214430625887),(1818,8818588612860923199624),(1819,193528073035870),(1820,1153045214430617801),(1821,77380587629359780612243604),(1822,139102650605721),(1823,8560329692229227577479),(1824,138003609215111),(1825,123709488177287),(1826,123709152272532),(1827,9445746397715199426717),(1828,125908846977172),(1829,14765162643),(1830,968358042658701438),(1831,125907571474579),(1832,1040457421494231173),(1833,67103316034428948330987652),(1834,1153060608667254995),(1835,140754468610253),(1836,77380587633862830483800217),(1837,125908847091913),(1838,2695489),(1839,140754199945369),(1840,122060489285782),(1841,828746454143139973),(1842,122060220588185),(1843,828762947891413139),(1844,71335183677961894102401192),(1845,108209708004949294739537926),(1846,125907571515539),(1847,7416419880578728534151),(1848,1153058407294886057),(1849,1040457421293019305),(1850,1121496924677243037),(1851,4686036005155297280092),(1852,981897982155882520),(1853,99516138307731),(1854,1013429776953188487),(1855,15237433991081979469849),(1856,5030612055707426295604022256935063),(1857,837771247731761301),(1858,855784545857093785),(1859,6789194545579406041221),(1860,36998073766664101991788927009495294958802175541273),(1861,115465033918153988346667030),(1862,8560320698774741164228),(1863,14765162579),(1864,2621457),(1865,140754199961781),(1866,69827377741886),(1867,950360688592978068),(1868,136904768413865),(1869,9335097462319832539309),(1870,125908511432852),(1871,1044961021792952484),(1872,136904567095465),(1873,14093884498193632993367),(1874,70126220951341722898841734),(1875,1031445275041407124),(1876,574474002033391393988452622470),(1877,8560329705973458739335),(1878,311992929976338370547801489474),(1879,1139547610023387289),(1880,139104932921569),(1881,138003474841748),(1882,12618036865013211799574),(1883,1603336998251765833),(1884,8117513257767505510534),(1885,4686036001307275001936),(1886,9335178530961348853917),(1887,202315508604967),(1888,571987392802979862),(1889,1720444884026613847),(1890,337590517443168997211003069654009727074324),(1891,1013429776952729733),(1892,124809335308436),(1893,193520556818509),(1894,136904567087273),(1895,30830043577577798159613956),(1896,136904701305001),(1897,1121523314298642585),(1898,945861151864216600953060286551),(1899,55617081717386495296479377),(1900,6789163017631221293095),(1901,6789163015433339715729),(1902,32038674285319895036256262),(1903,38387453493361538199175216),(1904,1657385142522028080),(1905,14093884489946423287870),(1906,1008926177124515936),(1907,262470492037476332790507159556),(1908,1612349146650796070),(1909,122060220588179),(1910,1153060608667254963),(1911,8744747577974843482260),(1912,8560329705974398263431),(1913,119687567288493311217205314),(1914,120959769190533),(1915,7674750867053080649861),(1916,990906280721301637),(1917,11437373172956055117849),(1918,1071984270166999175),(1919,828750302635253896),(1920,1720444885033345086),(1921,9187541524128665772196),(1922,37782953658532082238308398),(1923,272377941692741541310297989142),(1924,1612398076529270885),(1925,202317522141229),(1926,12101528030949210136644),(1927,103374594950219900188172295),(1928,1062977070778040357),(1929,1819524075560099884),(1930,37782658546656799885934660),(1931,15385134050510213890067),(1932,12617996332616565317651),(1933,968375085223272584),(1934,1013431975908999325),(1935,7932928714642595979400),(1936,4685909891719534927894),(1937,139103322169540),(1938,139103322169477),(1939,8191322743814277611670),(1940,1720444884832018479),(1941,2150158270771006118244577152786476),(1942,14094924830806597222462),(1943,124826276812127629019258942),(1944,96724396570108210809348116),(1945,1035941177416278183),(1946,33551491928950896100589612),(1947,140754199961753),(1948,2535605765745535260714062871642156),(1949,391847256133115929),(1950,7261357683376656222105742725922820),(1951,572013784035156041),(1952,4685968444013389733913),(1953,262470492037476332793191866414),(1954,226505905651785),(1955,76170591758966841065111705),(1956,7268845915344198598789),(1958,886420685468218481171663208511),(1959,1612356293946564646),(1960,1860056472005361702),(1961,119989097627488584571437060),(1962,4706083583113257596556229586518148),(1963,8296352310013454361379438493581316),(1964,1153045214430568593),(1965,15089760920264280948740),(1966,202317387923473),(1967,1387164214124453908),(1968,8560329705973257527431),(1969,7305658333200229924999),(1970,1139548708260118654),(1971,12617964804669589348371),(1972,5760867886269345381003490242985988),(1973,77380587552798586611278025),(1974,42041865976277187365262817103829008541),(1975,981897982156111924),(1976,855785096552456327),(1977,1819512527802261548),(1978,626473226154834526316784754836),(1979,981897982156128310),(1980,1135026966690889852),(1981,1013429776953188478),(1982,1035947774888738918),(1983,119860593524904),(1984,1657385141381210181),(1985,108209708004949294739537943),(1986,59243416400319521383055493),(1987,169333045501988),(1988,828762948898046100),(1989,6789163015433339699345),(1990,92369782513692),(1991,1603350193599184932),(1992,5131994374424067021061754945863813),(1993,7305698876042572267655),(1994,1139547610426384585),(1995,981897982155915292),(1996,68010120926460533521105029),(1997,71637415024765417651994760),(1998,1387164214124494893),(1999,21475344431),(2000,1324114369768120326),(2001,8781695141208057848015),(2002,1022421581367271590),(2003,6641507992001781465140),(2004,1008906931979452512),(2005,1720444884831682607),(2006,1720444883556917310),(2007,1040457420286312617),(2008,1720550988039798831),(2009,202318663221295),(2010,12101482989454908506180),(2011,1013411083510292628),(2012,136351724003460),(2013,616563963369094323334083297414),(2014,8560329705973324562598),(2015,495449291633590320),(2016,122406949266701350246432772),(2017,1477234008990588933),(2018,9335097462319832473769),(2019,202868284932197),(2020,1116971877324234761),(2021,1116976830362042500),(2022,136349710737540),(2023,1117016417277452433),(2024,1261055728110739476),(2025,136354543165644),(2026,77380587539282836839481501),(2027,1013411082570768519),(2028,6235688627930359955582),(2029,9297920205609078169724),(2030,138554371514557),(2031,76170886956420411942076580),(2032,3023169),(2033,1044962122310926447),(2034,37782658546666145734770756),(2035,1657385143259996197),(2036,9298280535363058737300),(2037,819728808319303699),(2038,76471347307691621823561876),(2039,6789217066326523355284),(2040,463924093772226582),(2041,1612345298024587311),(2042,810732055700734004),(2044,1914073826997092360),(2045,10330505457795518857223),(2046,10330568534578782437383),(2047,846822926517796884433173405778),(2048,70126184003803232857030790),(2049,1044962118283944007),(2050,13208440770560342548553),(2051,2150158273491163044391430960373764),(2052,1062975419631083653),(2053,39715392457665333125999239834773815428),(2054,17614096576439607659686152916426702852),(2055,314468808837257369253065318406),(2056,84122774044798),(2057,3209972179398599802899),(2058,1603372184301789285),(2059,1035927981732978822),(2060,574473698252265855907775185030),(2061,202324166713454),(2062,4685936918815998361673),(2063,193520556802065),(2064,103672178258014780550602846),(2065,40133852299281),(2066,1040432131183337622),(2068,34086538346504),(2069,8117553768722064375948),(2070,7047480487808664354949),(2071,1153058407294771353),(2072,89162190343223924555874370),(2073,1044936280432255139),(2074,1121498023382663192),(2075,1071983718196207782),(2076,1616862092127354942),(2077,1657385142521823249),(2078,837766848812695697),(2079,53332622688273),(2080,6490685541977740763926700023160838),(2081,3800421137435417001991),(2082,136345952182359),(2083,60479649857553),(2084,140754199961769),(2085,38387305766264569348808710),(2086,495455339148984400),(2087,1932095923027591238),(2088,4827787959671130380271401805692950),(2089,8818584112558756855958),(2090,1022594089789506724770242814034),(2091,1612349146650951731),(2092,1391626030229389320),(2093,8560329705973257265287),(2094,8560194574892745908377),(2095,1044962122310992038),(2096,981897982156275784),(2097,238710573137821704),(2098,810742502202318983),(2099,1044962114592628775),(2100,828762947488784520),(2101,1121496923267866760),(2102,9445872513899338244253),(2103,314468809833471633322033012780),(2104,75264081564413394898657304),(2105,1400689310013571134),(2106,75264155477481682472017972),(2107,2150158270771006118239079124811820),(2108,9445872513899271258321),(2109,68009751991577410062631048),(2110,860291444757594268),(2112,77380587539285585618550941),(2113,1261048029516038161),(2114,1130507972356915350),(2115,70126220838726989847265415),(2116,77379554490089513927573649),(2117,77681785886426581232156808),(2118,77380403053827703516528797),(2119,846844688952788766475218501639),(2120,127254679916888010556358663),(2121,11843201538727361036295),(2122,1842030525603520556),(2123,224857241894961),(2124,72241841081616431777702022),(2125,1022421581367271574),(2126,8523301094991194112132),(2127,8377209640308586640280944152076370),(2128,33551454927356013437829124),(2129,824241754735673470),(2130,222122824687722),(2131,1396198906136027189),(2132,96718751519582901795602436),(2133,76473081297127651217694740),(2134,762603104460553606615871422470),(2135,122106193731505509976342548),(2137,9445872501804106473676),(2138,139103791546464),(2139,8302034753246746378385),(2140,194065480204308),(2141,139103053660328),(2142,120959433744517),(2143,1044961022799741061),(2144,101167352012950),(2145,1072149169832469658213514911764),(2146,210015244730415),(2147,8301967182756507205777),(2148,127008962584740),(2149,62568921720526574835605640),(2150,6267579036337572389263280393306118),(2152,21103644618589479826476580257797390342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715289,get4 s2715289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac31987e51f55 0x24ac85682df2186 0x4d437d8faf219a 0x131c66b8b610262) (w 0x1ffc4a488e91276 0x22c45a689012046 0x2d34740864118b2 0x190429484c718b2)) (q (w 0x2d867fc86d8969b 0x31668418071090e 0x3b14098813521a1 0x2524474893b043a) (w 0x172c49585d11202 0xf47594cd78c82 0x49443a81ab0d0e 0x2d32740c529038e))) (q (q (w 0x160c32088b119ae 0x23242e78eb08b07 0x27e855809f0b06 0x14dc29085331f2d) (w 0x19061588f128b07 0x3e425a6cc651e61 0x7ec34f4c65810a 0x25bc5a24cd78b1e)) (q (w 0x1a341b0860b0b86 0x151484f863112b2 0x1faa346c98b12c2 0x130a5a2c3950722) (w 0x2d240db843b0336 0x25bc77687eb0552 0xdcc81286450c8e 0x8740e38359159e)))) (q (q (q (w 0x11ec217419b8a52 0x3802217c5f30732 0x3806761840d0be6 0x7b44f2839d1429) (w 0x129c75b8750942b 0x1144762c4cf11b2 0xeca776c9610a8a 0x9c2cd4f318862)) (q (w 0x36e42578b449e97 0x39cc1ea85d119ae 0x3fde2a984fe9f23 0xb7a7fcc0791ec5) (w 0x3e942e250258582 0x25641da860b06c2 0x262c26784d313aa 0x2f142664fa592c2))) (q (q (w 0x2f1634989590c16 0x27c4078ed11045 0x1264202409fa156 0x275283fc3a7204f) (w 0x179e2f389c920ce 0x23aa37cc1150df1 0x10a41f649c9822a 0x11e4109856d077a)) (q (w 0x150c37e8a090de6 0x9ac1c143ed8a7e 0xfb446c506785ca 0x1bcc10980011e1e) (w 0x4dc17f80070dfa 0x1b545108e0e8003 0x27c46ccfd107db 0x25844c585e6a107))))) (q (q (q (q (w 0x1a422f3c545026e 0x6f284fc71d0fca 0x117422d82ab0316 0x1b4c2f388b48317) (w 0x173c75888a702d2 0x27c09b90831162 0x42ae69b89488557 0x22221f6c3ed02d1)) (q (w 0x420c44050b19bfe 0xac41bc42ab8556 0x430e1558822a107 0x3ac4866c5cf065d) (w 0x2b12867c2ff183e 0x3b3c1da89e51682 0x4ec10482950b86 0x16b469b8acd0f4a))) (q (q (w 0xda415f82ff000e 0x4e43554b418c16 0x1dac4f28e8b0276 0x2d0438a871b1442) (w 0x41c484187011036 0x256434986610c2a 0x207c17f800713be 0x173c1b48545057e)) (q (w 0x2b7e56f88189683 0x41c640f89e52151 0xe44841c4af0979 0x206c72883a71722) (w 0x421c677880920e2 0x82456f88150126 0x2b343d2812d0276 0x1c7438889c31a6e)))) (q (q (q (w 0x2d043f287e30e62 0xbfc003903f0fce 0xda440c8545057e 0x433c406880b0b9e) (w 0x209c155809f2186 0x5c1f0409f8556 0x20bc37d8fae8557 0x335c7dc819a95bf)) (q (w 0x2d0646488770b96 0x39cc75480631bc1 0xaaa677c5cb0b1e 0xeb42e085bf08c6) (w 0x199433184c304b6 0x96e2e5858f0c7e 0x22ec41a81c719dd 0xaae29488551c92))) (q (q (w 0x286c2628833130d 0x3e442a48338a6e 0x1b4c7e4816c9bc3 0x3e4412d86849ca3) (w 0x2cf4417882915be 0x20a62e585290b1e 0xf9c12d8b410d09 0x172c294858f167a)) (q (w 0x3e40818de11052 0x96a56fc4c7013e 0x96e294863f1b72 0x217473984d90335) (w 0x2b7c15585cb1176 0x96c34281031052 0x131c2e5858f167a 0x3e42948de11c92)))))) (q (q (q (q (q (w 0x21020cdc91f013e 0x6c1c7425b8206 0xec41d6841d002e 0x14a40e38f6c8557) (w 0x232443b908104aa 0x130a12dc25b1bc2 0x44670801b0726 0x96a26cc41d002e)) (q (w 0x66c48f809f066a 0x1a342e588328337 0x201c43c425b843a 0x1dac3f18ed5038a) (w 0x240438f8e890946 0x1ffc237848308ea 0x2c04765856b214a 0x96c393877d0ace))) (q (q (w 0x23a443b88410a6e 0x15142d688c91276 0x20a610e868c84b7 0x27c08180f904b5) (w 0x42a20cdc8970336 0x96e07e8105026a 0xfd41f983992019 0x3af41d98eb29067)) (q (w 0x3a0443a81ab015a 0x2b60e38acf17aa 0x286c1ea86430fd5 0x1f0a3f5c5d10f86) (w 0x3e62250ce490942 0x1a9c0de8fb9031a 0x71c43b80b9056a 0x5b243ac37504aa)))) (q (q (q (w 0x1d2c39886dd04b6 0x1ffc24380711066 0x33bc49580ad10ea 0x14f42a4854b038e) (w 0x14a407e8105098e 0x1fac48088e91276 0x3e4081884110ee 0x35c21e84c490f3)) (q (w 0xad443a85711fa6 0x36b243ac1c70172 0x33444b084a70732 0x25de0388e5112ee) (w 0x1b2436580b10191 0x4d412d86a10e5a 0x121c0388bb112ee 0xa2c43a87ff0566))) (q (q (w 0x41407c892b015a 0x23a449d852901fa 0x2404081884110ee 0x154c15584c48163) (w 0x39cc6778ea907b6 0x71c058858f0b96 0x21dc3f58529098e 0x21e407c81031082)) (q (w 0x1ac1de895e8163 0x27c05888c88193 0x1702058c19b0d36 0x19144b7815b2132) (w 0x1b261108baf0542 0x304112815b00cd 0xaac1c7809907b6 0x1be426180ab014e))))) (q (q (q (q (w 0x2f5431f86630356 0xe3a04cc34b159e 0xb440ad84c30762 0x2645d782a10c8e) (w 0x177436480ac8133 0x2b204cc1c70132 0x131432382ab175e 0x2642ac85531436)) (q (w 0x21dc29480f9098e 0x28ea04cc1031082 0x1f0c609822502b6 0xcd446488770132) (w 0x66c34d80f90162 0x13439f4099813e 0x2b609a80c88157 0x2c7a04cc0991161))) (q (q (w 0x2c629b8663095a 0x2c47e78b5b100d 0x71c0d386db0a7a 0x240459b87ff123e) (w 0x4dc69b871b06d2 0x292443b88410a6e 0x14dc43b891f0942 0x1c6c3b583691082)) (q (w 0x4dc69b871d0fca 0x1c743b587e51d16 0x225c09b8d370e36 0x3a2a064c10301f2) (w 0x324458419b826e 0x26417f809f0666 0x20bc41488388133 0x3ac476888be8193)))) (q (q (q (w 0x3a3c26743338b9e 0xcd64b083330a8a 0x69c40380931175 0x1fc42378483038a) (w 0x1cbc4e18b010ad6 0x231445f825b0a8a 0xcd4768800710a2 0x3ac408180f90192)) (q (w 0x1f0426243358b9e 0x22ec0238a1b04c2 0x15ac85284830d56 0x1c42888c5105e) (w 0x1df419985451da2 0x40c07c83350e4e 0x26404f80fd020a 0xcd62a283528667))) (q (q (w 0x140429b88390192 0x27c0818eb10666 0x2152064c0990b9e 0x2234199c6951c32) (w 0x32404c809f01f2 0x129450d882a8697 0x151408180f9099e 0x120c4e344a192c2)) (q (w 0x1514442888904b6 0x12842a2898b191e 0x2d4c29b8de28943 0x1a34185830d1056) (w 0x3e425085cd0ca6 0x10741c8430d8206 0xea41d184af095a 0x101425f83cd07aa))))))) (q (q (q (q (q (q (w 0x2224250c5cd0806 0x1a4241850108de 0x3e40b685670ad6 0xc342a2877d0da6) (w 0x23f4467825a8d93 0x2f5c0f1839284b7 0xfdc32184af0b82 0x128425f84c5006e)) (q (w 0x120c12d44a18b9a 0x15ac280846f0942 0x1c9c3be86c90ace 0x220c2a280f9061a) (w 0xd2c0648099013e 0x3241b48f3a8193 0x3d045af8d188193 0x2a8c524425b8a8a))) (q (q (w 0x15141b48d371bb2 0x12a47e1810a861b 0x227c51284cf077a 0x1e0454e877d12c2) (w 0xd2e2a284830ad6 0x3dba364ced11101 0x12b41d18d9708ba 0x13142e684a10c86)) (q (w 0xccc45388a31436 0x41d44ea46cb8a6e 0x151444f88ad1dda 0x1b2a37cc98b12c2) (w 0xccc453882d0696 0x1b2444e813701f2 0x1df43c786f88697 0x1514241856b0efe)))) (q (q (q (w 0x179c3be825a8d97 0x40436588a30b9a 0x1b2444e81370696 0x26407c8333114e) (w 0x252404cc0c9013e 0x96e0388cd08193 0x133c26885430155 0x324768889a8157)) (q (w 0x62c24d434b8132 0x34479d80a906c2 0x95415a88070432 0x200c0e281a70172) (w 0xf9c43f806900e2 0xd9c6f480008d93 0x1e2477d830706c6 0x25944b087470e5e))) (q (q (w 0x1b4c36c86db0dba 0x250c2d686c902da 0x649182bf026e 0xe8c8288d451a61) (w 0x13142528643095a 0x448284a11436 0x4dc29b83330b9e 0x3e4064889b057e)) (q (w 0x233404f8103108a 0x3dba000c0990696 0x22d2064c5210a66 0x133a04cc0990002) (w 0x1b262a4834b894e 0x1c7a084c1df0211 0x3b2c2b58c3708ea 0x12a478c46cba14a))))) (q (q (q (q (w 0x69e0e281a68df3 0x3b2c2b58c371911 0x1f0604c88228e7f 0x42409e84a9099d) (w 0x1f04768880a827b 0x400c56247eb8132 0x29144ac86930412 0x15144b289611316)) (q (w 0x8c1fa482986d2 0x1df43658109005a 0x37c41487270e82 0x77c2e7830d0276) (w 0x120c4138545103e 0xafc07c83331032 0x27c3f5880b101e 0x1fae3e08099101a))) (q (q (w 0x21d62e68e991015 0x286c130801f0725 0x24c4028109210e 0x1c9c3be87e70d96) (w 0x40fc096813b01be 0xafc1b4830d1052 0x194c43a880f065e 0x77c3f588150b9a)) (q (w 0x151440f8809101a 0x3e43e083331032 0x26604c8827013e 0x1f6c6de8a5d062d) (w 0x47c44b821d0642 0x18cc862409f81f2 0x27e04f80988d97 0x15fa3e0c3211f6d)))) (q (q (q (w 0x3b1c26c8af108d2 0x13141d7803d0762 0x1fb23edc4bf095a 0x1f0444b47eb8566) (w 0x27e04f8099123e 0x1f06088811f0f71 0x3fe204fc09f1161 0x2cc0694829876a)) (q (w 0x21e670788c890eb 0x61433184ad1fed 0x364330833b1f9e 0x1bc43ff86a90166) (w 0x84c15682b30562 0x1ca4566837b051a 0x1c1c510870b12ca 0x24ec29485ad10f2))) (q (q (w 0x23241b482bf008e 0x5dc0ba88eb1292 0x26407c8111023e 0x212c1218ea482ef) (w 0xe4c0f181cb02f6 0x26d2109c643098e 0x1f44da42438112 0x304c25782430426)) (q (w 0x27c19881770132 0x225c03e89a282ef 0x3774088811f11d6 0x5de458809902ee) (w 0x84e088811f1f95 0x25943ff87270ec5 0x42ac3e183690fb6 0x21dc4a488c911d6)))))) (q (q (q (q (q (w 0x12bc09685290396 0x84e04c82131826 0x90e218845d002d 0x26404f81490425) (w 0x27e48f88b102ee 0x18fc0bbc3b31ae5 0x171c2c38e591cae 0x1a547ca811f02ea)) (q (w 0xccc60f8eb10a52 0xcc61968e1c8427 0x26404f8213111a 0xcee1688318813f) (w 0x14841bdc4ad0979 0x1c2e01481ee8d53 0x5a23edc4ff0f91 0x21e6081884b943a))) (q (q (w 0x9ca4acc2bf026e 0x191c188495f8206 0x6dc54381be92ef 0x240205cc0b92196) (w 0x130a4dac7ff00e2 0x4400b83930256 0x1804155841d0036 0x297631c8ac49493)) (q (w 0xfca543cb6102dd 0xafc43c4a6594ca 0xc1c31a8bea90f3 0x2b166d7863915ae) (w 0x5de2948dd102ed 0x2b1256fc2c51811 0xe3c25e4ac5826e 0x2cf67b2881295e3)))) (q (q (q (w 0x303c6c384a71dcd 0x12342be4b419d6a 0x2d86072812a96a7 0x5da5d7c4930af9) (w 0x18fc6b941778c7e 0x2f4c3428d391763 0x2fae178812917ab 0x395c0bb4c098a52)) (q (w 0x38ea644c52920f2 0x305c3544cd18a52 0x167c5d84c178cc6 0x167e2948bd30d0a) (w 0xaac5248e551ae5 0x10741c94bb18a52 0x18fc8368017083b 0x2ec46b982611522))) (q (q (w 0x3ac25d8c5290556 0x1e3c80a4cef8b3e 0x142c2b64d45848a 0x36026d7c4791b5b) (w 0x3bd425f817b095e 0x5240a1838e82f7 0x5ee77a817b098a 0x2b426dec11b0a6e)) (q (w 0x322a568c56706c2 0x1be40844ddd8202 0xae613b82b89bc3 0x378e5c6863120a9) (w 0x1d3648e86310e99 0x213248eccd30d09 0xf3c2004cd399ea 0xc740a58ad299eb))))) (q (q (q (q (w 0xac47b94e3b8242 0x36b2728c38306fa 0x2fb43af4dad88fa 0x145a043c1c5010e) (w 0x14dc7ba4bed8e0a 0x183c1e089a49cab 0x262c4b08c9a9cb3 0x39ce08d84c49937)) (q (w 0x3a0624a848f1efd 0x1dd26dec1c31b79 0x14146164e898106 0x2852745c56b0ace) (w 0x18347614a15820e 0x3a9601581089d1f 0x42b2754c71f1ca1 0x175c2024c95992a))) (q (q (w 0x1ef2759c3a7012a 0x540f081e31dae 0x3d4a75ec019001e 0x9c1d04ec78272) (w 0x3d9a1d0c3f307d6 0x1cc35e86a10952 0x1a741f583f3004e 0x2b2235ec1df0776)) (q (w 0x36b47544ed58c86 0x375609b8dd49daf 0x3bb608280fd0d59 0xffa78cc73b0de9) (w 0x2f721ffc5d7074e 0x13242d84bdd8bae 0x262c6f144c98c6a 0x1b5c0f68f4a9bc7)))) (q (q (q (w 0x3d4e2eb8a8e9e97 0x165a7b2c1552145 0x9c2ce4f67805e 0x26440e459d804a) (w 0xe9c84e84009edb 0x3dd666b80951cda 0x3e4621a84310b49 0x3dd686481e11ee9)) (q (w 0xf9400b8ed51891 0x3acc354840108b2 0xe4a1f2c3a7012a 0x40c5a64ed58022) (w 0x426c1168318969b 0x47c6f84f998c8a 0x3f0e08d84be9f5f 0x1b2e85686cb05bd))) (q (q (w 0x3f26202805b07f5 0x34f27e5ca03104d 0x3dcc37e86ab1d8e 0x4a43d84ff786c6) (w 0x3f660888fd8a007 0x134a66ac06f19a9 0x38c2806c1350786 0x219c7284e318952)) (q (w 0x303c79e501582d2 0x29a46434f3d8776 0x4d41e18b8494d3 0x2e1418085b6a0ab) (w 0x3eb4684506d946a 0x3eb63068a351316 0x41c66dc86431ea5 0x1a841cd806f07e1)))))))) (q (q (q (q (q (q (q (w 0x114c2a68ead0eee 0x2e1426984a70bc2 0x4dc34e8dcb000e 0x303c1dd8a3505fe) (w 0x219c5ab43f192c2 0x1a7637886f50d42 0xf8283ad08f2029 0x42062de85bf00ca)) (q (w 0x223c45c80470d95 0x3e40b181df1126 0x40de30e90368d97 0x3aae32185d11d55) (w 0x30a63438c2905f5 0x2d5e4338b570d55 0x14b62968b8b1679 0x2cf609a813116ad))) (q (q (w 0x226a2d1c5a305f5 0x224459690878e9a 0x423e44484c7111a 0x42664b08a351e79) (w 0x15ac035806f0efa 0x42d284ec3bb1542 0x423e84785db0ac2 0x202a851c5db1d61)) (q (w 0x3c82854c8971cbe 0x339418250ab826e 0x3aa2672c6390992 0x37646b650b58e5e) (w 0x2a962a28137154a 0x3e436e8aff15a5 0x2b4e2b58cf70f12 0x215257fc3651411)))) (q (q (q (w 0xda44e24d6d9812 0x430e2418dd98ad6 0x26479b90b11106 0x226c2a2908f112e) (w 0x2b4c03590409e6f 0x38c40cd8883063e 0x1df439889611316 0x42a4241856b0f12)) (q (w 0x42c444988851092 0x225c44d8f370a8a 0x30f20cdc88d211e 0x37f43238bd9067e) (w 0x2ef2569c12105fa 0x26a426286471b1e 0x48456983550cfa 0x8846d086a295a7))) (q (q (w 0xc7c164858d0622 0xda444146a38132 0x10ec6144c3d9136 0x131431f86471bee) (w 0x14dc09383571882 0xd843518c3c86af 0x120c49446a3a11e 0x1a8c2638889165a)) (q (w 0x1fa63f481828d47 0x2b4e1958ad316e1 0x724614c32502f9 0x1b2c3f58c3d025a) (w 0xe0c1be8a151d8a 0x1e3c4b0898b08a2 0x1dfc3be87310e22 0x58c0ef856b0f12))))) (q (q (q (q (w 0x223c2638b2d1126 0x35aa365c89b0906 0x64250ac1831b26 0x186c186855f025a) (w 0x365c44182a70552 0xd44567864b064a 0x12b47c68e55142a 0x984262863f0c86)) (q (w 0x20ac29b811b1c56 0x2124440889b0d96 0x1a8c569908f098e 0x222444b819b111a) (w 0x302410980988323 0x423c34a8c1f0666 0x2e5c30341918322 0x6460c888968337))) (q (q (w 0xcce330836d0d21 0xb721a8c3991411 0x316a303cecf03da 0x4a45f846918906) (w 0x1b2e79983168d47 0x23f250ac08b1cc5 0x224a5f8cc5b0906 0x177c3364c098646)) (q (w 0x17644494c418bca 0x1a4a62dc69111fa 0xc5c79383610a7a 0x2314640890c9ad7) (w 0x32026fec90d0aae 0x2c2c3484c818a7a 0x23f464084830ad6 0x31544fd8c5a8d23)))) (q (q (q (w 0xed45d089270ca6 0x2c2e60483d11262 0x1f744b48b6f1ba1 0x136c3ae853d191e) (w 0x2e642f285df1982 0x3bda5b7c4ab1616 0x1aa400884c108b6 0x136c3ae85910752)) (q (w 0x2dbc49f84ab1982 0x24ec3488b0b1732 0x24344a18dfd1236 0x3c143364691918a) (w 0xcac19688809617 0x1d44283810896df 0x2bf2084c1df0d4a 0x1c1c388898b0fae))) (q (q (w 0x196415f82df06f2 0x2dac2c78f1095fb 0x19b45e185ef111e 0x1447674b998cb2) (w 0x262c69b8acd1f56 0x2e643eb87cb0e3a 0x224457e80ff020e 0x20ac44d8659107e)) (q (w 0xcb40b181df1132 0x2e665b782bf0c96 0x30262a9851b0afd 0x316e2628faf0979) (w 0x2e62640c559216d 0x2e66192832d187a 0x323e2ac8def0afd 0x12fc24e80e71871)))))) (q (q (q (q (q (w 0x12b42bf81bb037e 0xe9c64782ab0aa6 0x220a61cc3b1075a 0x2e66192832d1732) (w 0x31ca647c9690ce1 0x7ac79a4def8a1a 0x1e3c3cf8dbf1b0a 0x196c26887650ed2)) (q (w 0x17c433689450c62 0x1f2c3c68d350776 0x2bec0f58a848ed3 0xdbc1068dba950b) (w 0x104c20b849c86df 0x36ec6dc90789b77 0x15f4256851d0cc6 0x147628e8581039a))) (q (q (w 0x1922314cfe10c51 0x394a6ddc1e503ce 0x2ec42aa8e211dd6 0x321a6fec4ab1e4a) (w 0x155466d4e538f1e 0xd1e2aa834699b7 0x1a4a72ac5510a39 0x16aa762c5470c26)) (q (w 0xe3a775c3a70bae 0x5a277bc16102b2 0x2b12011c16d0046 0x1ab2788c20f0786) (w 0x25945a58c350046 0x3b9a793c7270e56 0x8c0b6847f0096 0x270c61a83090a86)))) (q (q (q (w 0x1cbc4b28e7f1696 0x37141be87270e56 0x3dcc67f4f33826e 0x163c2e385bc9e6f) (w 0x22c0a187bc9f5f 0x50c7444fe18122 0x5f46c98fe10fee 0x149c25e4e898306)) (q (w 0x191c19f4fe18556 0x4f66f0813ca083 0x37861c8839309b5 0x16a2618c47d1861) (w 0x196c782508f8b8e 0x162c3b450a98cba 0x39ae51a8e6a8ed3 0x42c63d0874919a9))) (q (q (w 0xeec2c589411f06 0x2ac42d546f78dee 0xb9416f81e90c66 0x25844cf8eb49563) (w 0x5a436a86d31442 0x79c2e050b78206 0x21841e890c583c6 0x64196875ea197)) (q (w 0x462867c015001e 0x98c0f081e504ae 0x64622875e8233 0xaea868c015001e) (w 0x95c1239019011e 0x9740f181e1002a 0xab41598ebca1a7 0x37c0158ece9d7b))))) (q (q (q (q (w 0xc9452740df80a2 0x5400780190f16 0x43562dd8848949f 0x643c58153149d) (w 0x20fa527c015001e 0x173c3af50d790ae 0x435c86dc86d21b3 0x435e00a800f0032)) (q (w 0x435c426832b0231 0x293c43f866921aa 0x7941958bbc8233 0x17543af50d583c2) (w 0x54007801921af 0x138451a8f08a1bb 0x3b8429e898f0f52 0x18342ed8ebd1dbe))) (q (q (w 0x1dbc3ba84c70b5a 0x436c00a800f0032 0x307c329886521ba 0x3c00a887f06d2) (w 0x21ec8678a4f0032 0x430208cd0d10232 0x643c583251bda 0x1dd2527c015001e)) (q (w 0x307c2ec88651e7e 0x21842d6832d21a6 0x20fc43d82ff0232 0x43543dd8857149e) (w 0x64007801510ee 0x6400780150ebe 0x37b632d8f34949f 0x289275ec9451e71)))) (q (q (q (w 0x1dea76fc3bb0906 0x640078015149e 0x173c82e4a4f9012 0x78c00a8fbb065a) (w 0x293c436875f03ce 0x6440488770232 0x3ed208cc015001e 0x10b428948098852)) (q (w 0x13142808670949f 0xeca2cac3970b2a 0x11641f14f09867e 0x2efe2938bbe9e73) (w 0x21a4547c5d3151d 0x3c046a68b849f6b 0x1c226a6c98b0c1a 0x376a384c1e703c2))) (q (q (w 0x27047624ddb9386 0xda439249c19b0e 0x169c2ea88768e4b 0x28e465688ff10d2) (w 0x183442b81e703c2 0x1ebc3128ceb0bde 0x183442483690e4a 0x18bc4d847258906)) (q (w 0xabc39285471382 0x120c1b4860d1806 0x169c38486088e4b 0x27066738f128e13) (w 0x5400c800f11d5 0x433e191875ea0bb 0x1c943c5815f2182 0x1c9600a800f0032))))))) (q (q (q (q (q (q (w 0x21fa860c54510fd 0x43043c387a70e4a 0x5400c800f10ee 0x6486c85be8e4b) (w 0x79c0f18015001e 0x3c00c90d8a183 0x2e8c86250d1802a 0x1c9486090d1218b)) (q (w 0x21fa392c87704ba 0x4306860860b0d26 0x43043d38d8910fd 0x1c942b5877d1316) (w 0x120c00a800f0032 0x49c1af472590ee 0x1d7a43bccd305f2 0x43146cb4cd38652))) (q (q (w 0x6486c825d03ce 0x43064368015001e 0x641b48c8d0f15 0x78c00a800f03ca) (w 0x430482e4c8d86c2 0x430479f887ea183 0x431686787f2a183 0x1e1c3928c8d10fd)) (q (w 0x5400c800f2182 0x78412b87088e4b 0xdb4656470983ce 0x215c65983c486db) (w 0x34ec2d843c590e2 0x1cdc1cf4c8d8b66 0x1c22659c5090e06 0x24c15d4d3b8ba6)))) (q (q (q (w 0xca4819c24b2066 0x78412b88490bb2 0x2174860c25d03c6 0x3ed2867d05d0e4a) (w 0x1c9442e81e703c2 0xafc3c54fb5a0ba 0x28c4388832313ca 0x1a42ce88490f2e)) (q (w 0x41400a800f0032 0x1e3c5c089e48b3b 0x2122518c1ed1442 0x1b540b7859d0bb2) (w 0x1c9442e8fb51462 0x2a3a2cec10520ba 0x194a547c1e703c2 0x5400c800f19a6))) (q (q (w 0x43044264b81a0ba 0x4174392885d0b3a 0x79c0f08f028b3b 0x34ec2f8876e9e07) (w 0x54007801910f6 0x3ed682e872510ba 0x78c0f082572065 0x432c436503384ba)) (q (w 0x5a47a581370b16 0x1c3438787930db6 0xc8c3c582bf13ca 0x5400780192066) (w 0x1dbc3af85d9020a 0x17bc86787bb1e06 0x5400780190b3a 0x167682e872510ba))))) (q (q (q (q (w 0x21b62e680992195 0x21242ec83232065 0x3c0e392885d20ba 0x1b746158b5b0491) (w 0xd8c3eb86fd055a 0x19b45428af506ce 0x215c0f181e115e6 0x1ef2542c2bf10e2)) (q (w 0xab415982490126 0x78400a800f0032 0x16bc3034b5b83c6 0x13440b686270096) (w 0x28845a587af060e 0x1cac396896512c2 0xe0c07e87270e52 0x3cec1b38b5b169e))) (q (q (w 0x36ec2558861026e 0xafc54286570c62 0x176481983290f76 0x21ec2ce88571092) (w 0x417469d876f1f6a 0x3c0c3c5872510ba 0x16be00c8015001e 0x2d6a303c36910fd)) (q (w 0x1c9442e88490bb2 0x33a443f4a85a0ba 0x1a940858dad1d16 0x33fc7938c35057e) (w 0xc240b4816d0096 0x1cbc4b28b4b1386 0x215c1c087270e56 0x21b2025ca8510e2)))) (q (q (q (w 0x1c9442e85cd1702 0x3412436c16320ba 0x21c442b8a390c1a 0x262c3d786ad10fe) (w 0x1c9c396812f0266 0x215c30383810096 0x21b43d38a850b3a 0x5400780190b5e)) (q (w 0x11f402a83c48097 0x3b8c31585b10b66 0x3b144b8860d0c5e 0x1e9c392887f1472) (w 0x262c51a85af10da 0xe0439687af0e4e 0x540078019150a 0xf141b090c4878b))) (q (q (w 0x3c00c804b0f16 0x12e08c905d002a 0x2e421e2c52b0989 0x417a2cec5c71f7a) (w 0x436412e81e703c6 0x78e00a800f0032 0x5400780190ebd 0x79412b887683cf)) (q (w 0x334c426826303c2 0xb5c00a800f0032 0x19647e3862683c3 0x32b20f2c5f10c1a) (w 0x1fcc76e898b06c2 0xac402a87cb0646 0x26945e1878b051a 0x196441f8bb503ca)))))) (q (q (q (q (q (w 0x21c442b8d570c1a 0x6442481e30f4e 0x1eec43f8015001e 0x3c00c887b03c2) (w 0x435c38441e1802a 0x3c00c81e110d2 0x67c5c541e1802a 0x305c6688bb106b6)) (q (w 0xc7c75885db0b3e 0x33ba12ec5290d2a 0x1a546b68cd105e2 0x16be2ea864c8b3f) (w 0x12c43281e10d2a 0x161c0cf8bd48bb7 0x14a442a8c890256 0x176c12e832e8c0f))) (q (q (w 0x95c1f3859f0c0e 0x58c131800f0032 0x1a5460f81e30232 0x78e025886503c2) (w 0x14a45e9819b1239 0x1e2c5ad83788337 0x67c19185d90a5a 0xbc41ad87bb03ce)) (q (w 0x2a3c42a80f90336 0x95c29481e310ba 0x54007801904c6 0x21940f08695183e) (w 0x146c2c0404b8096 0x7862958c6c8337 0x64007804b11d5 0x57c353400f802a)))) (q (q (q (w 0x8242e287a68097 0x79e049840083c7 0x19aa12bc2bf1c09 0x173c5a2425d8bee) (w 0xd6e1f4859684c7 0x3c1c9839118f9 0x362430581e28a5b 0xe441ca8bf3165e)) (q (w 0xe04393898b001e 0x14f46f041e386d2 0xc140358ade8b3f 0x1c5c0b68023186a) (w 0x3c2cf45db9696 0x1e9c2e785bc8b3f 0xe543498d890c16 0x176a315c00f0722))) (q (q (w 0x79a335c4df025a 0x1f7c33590610bb2 0xac415787bd0c56 0x1d7c2cf81e30566) (w 0x1d74296878b06d2 0xe441c7841b070a 0x3c1c98411082a 0x137a0f1c8eb0ef6)) (q (w 0x39e41c98391029a 0x106c20a841103c6 0x361c50441e3801e 0x16f4151861c83cf) (w 0x1734688452d8b82 0x18ae2e98aa88b3f 0x2822335c1310d75 0x1c2628485030a86))))) (q (q (q (q (w 0x1c9657d81eb1f0d 0x1d76007839315e1 0xfec2008093093d 0x1fce2ec88ea8f7b) (w 0x41841c8838f0f7a 0x3c20884150836 0x1fcc20048578ebe 0x215c295812b012a)) (q (w 0xe4c1c8838f0982 0x1d743af82d720c2 0x3c20d8411082a 0x1ef42bb84bc8ebb) (w 0xe441c789e107f6 0x106c83085d90726 0x1eec0078411082a 0x1d763af88eb0eba))) (q (q (w 0x2d023dec3291c39 0x2a023f9c961146a 0x4dc78887f30efa 0x120c591839d0732) (w 0x215e1dd85f10b16 0x328c434c5d51551 0x1f2c25e850116da 0x1dec32c860d170a)) (q (w 0x1e9c1dd83950ef2 0x1ec409b875d0f7a 0x32dc1c7839317b2 0x106c208841503c6) (w 0x3cfc3bd486d801e 0x21b460f8ee510e3 0x1d743de87a70652 0x104420a81e3196e)))) (q (q (q (w 0x1e9a436c00f0836 0x1d743de887190e2 0x104420a81e3196e 0x2ed243bc00f0836) (w 0x1754188876f0412 0x1de474c8d490ef6 0x192443b8ee5183e 0x1e9c436878b0592)) (q (w 0xe4c1ca83290f7a 0x3c20d8411082a 0x3c5243bc75f10db 0x1e648024a858b16) (w 0x35a23ccc5f10cb2 0x1e3c4b487af1042 0xc1c56b87150e32 0x182c2dd87b1026e))) (q (q (w 0x1e2c10485bd057e 0xe441318fbb0b9e 0x106c20a81e3196e 0x1d7443b87bb07ce) (w 0x19a4434876f0be2 0xe54007838f0822 0x1dbc3bd87990f4e 0xe3c1ca866910d2)) (q (w 0x104420a81e3196e 0x98e3ae800f0836 0x1dea3ccc3310131 0x208660f8ee5203a) (w 0x21dc3cc87a7065a 0x104420a81e3196e 0x2a3e3ae800f0836 0x21dc3cc88210f4d))))))))) (q (q (q (q (q (q (q (q (w 0x104420a81e3196e 0x20863ae800f0836 0x1db438e8e250ef5 0x2084191878b1b96) (w 0xeec3dd8a8f0f62 0x98c3bc87990f4e 0x78c65b875d10ee 0x3c20d8411082a)) (q (w 0x1e2e6b98ee484c7 0x1d3451a84cb0ed1 0x78c65b8385200a 0x3c20d8411082a) (w 0xe163ae88770f76 0x18d426581372139 0x1dbc1c2877a8ed3 0x98c3bc839510d2))) (q (q (w 0x98e0078411071e 0x98c3d385cf0a59 0x3c20a8391072a 0x98c3cc887084c7) (w 0x10540f18cb710ee 0x1d74007841b0822 0xe3c20d82630f16 0x3c1c98411082a)) (q (w 0x183468442638ebe 0x98e13188ea870b 0x17142de821d0bb9 0x15640e583428837) (w 0x17762aa8e228687 0x13423aec5511c45 0x1b7480a478b8c62 0x3a3455447a78e62)))) (q (q (q (w 0x3c4c22787008f63 0x208608f84c0889f 0x21a6087811d0f0d 0x53e0a2814f0f0d) (w 0x21c603e80890f0d 0xa42547c0fd0d41 0x21d2148c58b0d9a 0x31742604ad780f6)) (q (w 0x2bc617e8adf867e 0x315a597c62f0cdd 0x1c225a0c491092e 0x15b42b5828f06c6) (w 0x1be2384c38306fa 0x2152002c0052062 0x358c3264b4599a2 0x13144c3863f0876))) (q (q (w 0x40440bf4987897e 0x25245b8823f16b7 0x2d6a5c0c1f7064e 0x10c2d08ad307f2) (w 0x2e0472f8b7101e6 0x15e434c40f38656 0x2f3c32389a915a7 0x397c079832b1aca)) (q (w 0x36545698bb696b7 0xbac72f80f30656 0x2b4c6c942eb96b6 0x194a569c4af0ef6) (w 0x2b4c5ec8b819b1e 0x3cc19582eb03fe 0xbae5ad827d1cbe 0x9f41758b810989))))) (q (q (q (q (w 0x2f62175c32b16b6 0x74c4014ad39e12 0x1eac328869911a2 0x60c2f885990f1e) (w 0x2dc42ec823f120a 0x387449789390b16 0x3cc4a582eb03f2 0x22d40f48a030656)) (q (w 0xbae66a8f3c81e7 0x258451a87491b96 0xeec2c5878d0f2a 0x2a0437b884e9407) (w 0x372c268894d129e 0x1d043a389610f06 0x131424183971e1a 0x252c60f867d1246))) (q (q (w 0xeec50185990be2 0x129425582f7122a 0x19442c588f10c8e 0x221c3bd804719ba) (w 0x24e449785d9120a 0xca432983291c3a 0x1bde2878a0889a3 0x213e0978b571ca1)) (q (w 0x1e2439886dd02d2 0x1b4c03787f29407 0xeec09b8fd114ca 0x15ac29e83d9122a) (w 0x23c44a18a031b5a 0x280e24180470b16 0x23345adcf650629 0x252c60f89231406)))) (q (q (q (w 0x24541dd82ea9407 0x162c47888cd11c2 0x20243f942eb808e 0x4dc3c58cd516da) (w 0x1fce4b0858b0776 0x12ac32486570cd9 0x1f4c17587f3122a 0x1e4c4b08a350e92)) (q (w 0x17c42cc878d0f2a 0x176411889051406 0x7a447889430ca6 0x11c70e89390b16) (w 0x45c17788450ef6 0x345426880f9024e 0x7dc19481e91c3a 0x4262175c1f9125e))) (q (q (w 0x2b62177c06f00d6 0x2902268c87f1eca 0xbac45a47f380f2 0x3ce4a480f3104e) (w 0x15b2175c67d0d31 0x3cc44d48e18a12 0x3924021820481e7 0x37c46dc4a03898a)) (q (w 0xfc10285d3074e 0x10c85e42059406 0x29061d38df09407 0x2e0606d845f01a1) (w 0x4dc55e8b2102d9 0x29065208df29763 0x280a5dbc55b1cc1 0x2f4e08f80351802)))))) (q (q (q (q (q (w 0x40440c08fd902f9 0x47c01a818297ab 0x2f5619681cb17aa 0x3006196823f0ca5) (w 0x3a1415e83611399 0x28bc16d49cd96b6 0x200c15989cd119a 0x44408f877b00ee)) (q (w 0x26b42b642db81f2 0x245450185011d6a 0x1294255812d2022 0x120c16d8adf02fe) (w 0x16ec2ec8231120a 0xcb470e893903d2 0x25245ea89231802 0x40b418842db9136))) (q (q (w 0x19424d6c87f16b6 0x11c451249cd847a 0x29540b64a258a86 0x1932517c06b041e) (w 0x8c432949cd939a 0x125c5a44a558622 0x16747dd880700c6 0xfc449c858f1722)) (q (w 0xfc6263892307ce 0x3642bf8915036a 0x41fc482852b16ee 0x24520dac9230baa) (w 0x2d843bd83f10eba 0x12f425f8c3901ca 0x21fc2bb8b41095a 0xfc649181cd104e)))) (q (q (q (w 0x30ec3bd84412105 0x36c0da80b3015e 0x41fc48283f101b2 0x248c0e68827040e) (w 0x12b40c784fe836b 0x15c45a086570ef6 0x36c5e180b30aee 0x7d413f892f01a2)) (q (w 0x3a4440181cd036a 0xd843a387290fae 0x1c1c3868a210e22 0x233415f8abd16d6) (w 0xc8c116823b0472 0x252c16b81e9047a 0x6d64e689230d2a 0xb74103c6331785))) (q (q (w 0x1e5c3c987110fa6 0x24ba11cc5f11b7e 0x387449c82391d42 0x9fe3eb8670847b) (w 0x24bc28087110be2 0x23340fd8a03157a 0x252c11e8323036a 0x27340f489230d2a)) (q (w 0x361443e8ef2836b 0x17cc311861f0ad6 0x162c6df823d8b36 0x2df448a80991272) (w 0x250c00f8043007e 0x28d416b81e911e2 0x270c38687930e0e 0x6d42b086990e1e))))) (q (q (q (q (w 0x3cc44d82db139a 0x3d2c11e43f19292 0x26449c858b1b7e 0x209c16b88f11286) (w 0x1c343c98707146a 0x8f638789c30db6 0x188c1cb8a990ad9 0x1e4c2c58dbf0b36)) (q (w 0x110638789c30e1a 0x2114539853d1d15 0xd8c13081570e06 0x3b4442388cd0ef6) (w 0x23c44a184411272 0xac4157870f1386 0xfc411e89150956 0xe0c1be8e911006))) (q (q (w 0x1a64510872903d2 0xb6c4e681b50ac2 0x24bc4a480f31136 0x8f674c88cc836b) (w 0x13021f8c1571a4d 0x10e2558043007e 0x2b7c4d680f91455 0x7a474c85d90462)) (q (w 0x7a455e88cd0646 0xc8c7b288ee8883 0x2af4466459b90fe 0x7a422084af0b36) (w 0xb7415e8a548883 0x2af4466832306e6 0x21fc0da844103e6 0x2524079889b03d2)))) (q (q (q (w 0x3c3c3558e50836b 0x5a40b6802301fa 0x258436d872903e7 0x1c1c3878a2112ca) (w 0x4b41f88915157a 0x110641388f11286 0x25844b2813703e5 0x1ca438786db0e0e)) (q (w 0x157462b41f39442 0x275c539833f09e6 0x7cc55e459b8956 0x7ce41388f11286) (w 0x4ac2028d9b10b5 0x12f429a8433087e 0x15742ad8c570556 0x194c539859b0476))) (q (q (w 0x11040f989150956 0x175416d82d703d2 0x7ec0fa84d1119a 0x2524079889b036a) (w 0x6d670584e081e7 0x137c27984610555 0x136a0f9c4ab171e 0x138216dc5bd08ce)) (q (w 0x3442220c46308ce 0x148c00844d1a0b6 0xf5c5c9459b8a6a 0x149c28d801090fb) (w 0x40c17248ef9406 0x27362578d1a935b 0xa92515c52b1c91 0xd740d542a58386))))))) (q (q (q (q (q (q (w 0x1544730435d834a 0x2a662c7908e94ab 0xaaa558c9691561 0x81c1714b498ab6) (w 0x1e5c3c987110fa6 0x2082103c5f11b7e 0x46c42242e38752 0x2d6e29184be9043)) (q (w 0x174c6f986430b51 0x46c1e24b77874e 0x2e414c8f62878b 0x12fa05cc0b31512) (w 0xb9214cc4af022e 0x1b947d74b9384d6 0x40c57546e58b1e 0x114c3474bd5857e))) (q (q (w 0x1444c581091c0e 0x143c393802b01fe 0xdf45b58aeb1c0a 0x196415f8a7f0da2) (w 0x3d22084c36917aa 0x114e6e884c10af2 0x5f40888fdb1131 0x300660f81cb0302)) (q (w 0x47c08887790292 0x3f6c0c14149983e 0x52460081430396 0xdc4794149983e) (w 0xf146c98183097e 0x2262479c1cf0a56 0x60a0a4cc1f0292 0x2b7c5de4c018396)))) (q (q (q (w 0x60c1c783f901de 0x2f642bc817d1b26 0x363c6af43f9897e 0xe4c5938bbd1b26) (w 0xfe61fc8647095e 0xfe45e98e9708a5 0x16aa229c65307f3 0x110e0578c3b0886)) (q (w 0x14ea56fcce70e01 0x380a5e9c40f082e 0xf2c0084c178ba6 0x10cc7b74c399962) (w 0x384a61dc4f308b6 0x146c7b74c5d875a 0x2ad655a8e0698db 0x194263ecc8f0f55))) (q (q (w 0x12447b74c8f9366 0x26cc3294cb1892e 0x334e44085d519a3 0x60a67fc3311101) (w 0x93c3f7803f03a6 0x341604482ad0566 0x341412581e91771 0x2fe410488810112)) (q (w 0x26cc46e85f11aae 0x22ac66988a9116a 0x3ac44594d0599fe 0x642682cd051a13) (w 0xcb479288a51dea 0x14a44598cd30292 0x192c6474d1b9166 0xe406d4d279a0a))))) (q (q (q (q (w 0x74c6a740398306 0xacc44087ef0112 0x121c5ed88b49a77 0x34ec0c180830fde) (w 0x17c408f88a31a4e 0x334c68d85011152 0x1fbc63e88d08107 0x22a42f8808303a6)) (q (w 0x228c2808d1b19a6 0x20c2ec88808107 0x2292041cef51a0a 0x315480283b51c42) (w 0x22a404188a31aae 0x173c4558d1b19a6 0x31f644088b51a0a 0xab43f781d30071))) (q (q (w 0x36cc5ba846f090e 0x22d432c8c7d0a7a 0x26cc2e780891156 0x334c45485f11102) (w 0x20c4518d1b1a0a 0x20e6808af28073 0x255a4bfc52712fd 0x1eec4c58bb317fa)) (q (w 0x5f45e181110f96 0x29ec60386510aea 0x14f401c8163113a 0x22d466988a90cb2) (w 0x19646ac8e0694f7 0x14f466988a916eb 0x3dba53dca7b116a 0x2e2c83c8e570cc6)))) (q (q (q (w 0x334c5a281750b0e 0x22cc34a814912fe 0x51c3dd497f94f6 0x355c62a47bb82a2) (w 0x2e3c1da88ab14f7 0x2ff642687bb09c2 0x24404a87eb03c9 0x355c46e89a511aa)) (q (w 0x22cc5fe88a51156 0x25fc64788b50d2a 0x31f666988a90072 0x220415685d90499) (w 0x301c44e8369147e 0x8244d98c7d1346 0x355c4d28bf911aa 0x2ff445288ab11ba))) (q (q (w 0xe44bf86951166 0x323c45a8cd31152 0x25a458c403999fe 0x3114440497f8f1e) (w 0x60a58cc8a31347 0x27fc4404bfd8392 0x301c3a688a2980f 0xe445388b50a8a)) (q (w 0x31f61b48c0c980f 0x22aa603c9b3180d 0x1932603cc0719fe 0x16bc4404cd38bb2) (w 0x33a432f8b8c99ff 0x1cd639c87350dfe 0x29cc2ad8c3909bd 0x374239cc4ab0b22)))))) (q (q (q (q (q (w 0x34340ab81e30192 0x21342558739144e 0x342239cc8a31166 0x340645188810bb2) (w 0x34164d98aa51019 0x23747a08c071019 0x22943cc8d01114e 0x220460e889d0e72)) (q (w 0x1ce645a88b31146 0x22d479f8bcd1155 0x3cfc4554c078e72 0x22cc45a87390f32) (w 0x340460381909a03 0x301e459873907ce 0x1e6444e8d051155 0x22cc60388810646))) (q (q (w 0x1e9c3c44799916a 0x2994540882d00d6 0x374444e85010a6e 0x55c1da839102be) (w 0x388c53984db025a 0x227c42680ed0a7a 0x12ac45a88b3115a 0x1ce42418799114a)) (q (w 0x22de29e88b68f4f 0x140426f8dd10f75 0x270c62a8569076a 0x36243ef87e30f3a) (w 0x16ec2ea88a9116e 0x237425587a7101a 0x1ce424185ad116a 0x360a3ddc799114a)))) (q (q (q (w 0x2274191815f1ee2 0x12ac3dd836106d2 0x229439c83e7116a 0x342a3ddc5ad0f32) (w 0x22cc25e80c907ae 0x28e476b40c98956 0x1d1c398898b0f06 0xed41f5874b0e82)) (q (w 0x184c06483971a26 0x3b4444e83690f4e 0x22d4456889f0956 0x1e6445287bb1156) (w 0x203441687390906 0x3263dd88ab0662 0x3b4444e83691985 0x1d1e45a87bb1156))) (q (q (w 0x9841ec8dd103c5 0x55c6f047a78956 0x1e9a3ddcb8f02ba 0x15ac2b6853d0a02) (w 0x22cc06487470f12 0x1ce42418799114a 0x2c09540c99102 0x1e661b4889c8e8f)) (q (w 0x1e9e38e879d162d 0x22de0a6815f065d 0x2d14303811516c1 0x181e34a8f2516d2) (w 0x229c01c88b307ce 0x2c5e39c85930192 0x14a46448e330e99 0x22d42c98b17114a))))) (q (q (q (q (w 0x22cc34a873907ce 0x2fda58bc0c9114e 0x32c43f78b698566 0x1d3429e851d0afa) (w 0x1ce445a88a50a52 0xe440688b30d2a 0xcba5c7c0c9114e 0x19342ea8e551bfa)) (q (w 0x2c5c4548b8f183e 0xe44598695109a 0x161a58bc0c9114e 0x38643034b8f83a2) (w 0x2c5c4558099114a 0x32445380390d2a 0x326459873907ce 0x310a39cc65915e9))) (q (q (w 0x22d258bc8d10566 0x3af45e14c0783ca 0x1e3c4b48d871a6a 0x17c43938729146a) (w 0xda445a4cb18b16 0xac41578cb106fa 0x173c44e88ab180e 0x22b444f88812092)) (q (w 0x33fc32688a90192 0x276c66d8f6e980f 0x32c64518b950956 0x28d43c8835b1349) (w 0xd6e2c587cb0fa2 0x1f7a2b2cab70ac9 0x1e9e34787e50f4e 0x262c39ac7351919)))) (q (q (q (w 0x6340de4ab7946a 0x33fe7f08f6e99b7 0x3a426e84f90c91 0x3bc32444f981ca) (w 0x12fc26084f503e6 0x7ce2c784ab09f2 0x3e9a27ad0b90ad9 0x29543ae84bf1ba2)) (q (w 0x12ac43e8cff0a36 0x34160af84e29a03 0x3426037806b0d49 0x228a685c14d1cc1) (w 0x146c7b7848d180e 0x229c2bb88b10866 0x57c368889c9a27 0x22d461d85011cc2))) (q (q (w 0x2b7268dc8b10192 0x1dfc4b48d278a02 0x346c45285450ad2 0x22d4689850108de) (w 0x22c268dc8b10192 0x22a269dc80d191e 0x175444e88ab10ae 0x228c44090490b9e)) (q (w 0x2294456889f091e 0x30ec7b784591c42 0x346c3268d3b0a02 0x22c406484331a26) (w 0x344c2b0809a90af 0x22a42f88d7e8137 0x215c3f7809b0ba6 0x15b43c187af0c9a)))))))) (q (q (q (q (q (q (w 0x324689846f0a02 0x2cbc177409b9162 0x1df43bf8969161e 0x253c50447ef8ada) (w 0xe9c321862a90af 0x1a6404d462b9be6 0x3243348d130ac2 0x154470d409b9162)) (q (w 0x74c76d4b2f882e 0x28d44c5893c9877 0x1b3c69e493d8c1a 0x344e03f83fc8d9f) (w 0x36024bcc9791c2d 0xdac381408b8116 0xfd402683c89a37 0x714025404d87d6))) (q (q (w 0xa0e14180ae8097 0xf262c785cb1de1 0xfd616881590629 0x2f2a514c3a71451) (w 0x394c3d54bcb823e 0x189269dc8d10be2 0x25a42ca4d3d93f6 0x28ce08d8a329a93)) (q (w 0x301c4518cd31101 0x353e6ab89a4980f 0x19a460385570d31 0x3942084d598192) (w 0x12ac6e889d70766 0x357c21c8c6c9abf 0x136c1ec8a731a8e 0x340443e83e71ab2)))) (q (q (q (w 0x1a64255884d1962 0x21360648669180e 0x1c743ce90570609 0xda470b87e50fbe) (w 0x22a42ea8e99113a 0x22041da812d1a9e 0x196425584db14e6 0x213445588dd0192)) (q (w 0x31b63c78c6291bb 0x12f43ee88a9072e 0x15542b78b5d19fe 0x22ac46e853d0aa2) (w 0x19a42558699109a 0xe42426cc070192 0x38841ec8a7301ca 0x301e2558cfa91bb))) (q (q (w 0x2c7a658c6db02dd 0x4c3a34b1f8a46 0x12f402084fe8e8f 0x213642688b08083) (w 0x1cfa67fc5232055 0xebc64b4d0199d2 0x35e05980d69a9f 0x22d26acc3b1192d)) (q (w 0x23744eb484d909a 0x15fa6afc4ab1ba2 0x34243a84d6383a2 0x35a632c8cde9acb) (w 0x17c4312897f0f55 0x3606153861c9adb 0x364e1d48ef7194d 0x36ce2c785cb1f89))))) (q (q (q (q (w 0x36ee44c832d1049 0x8ec2e083f71531 0x37862c785d3046a 0x152c789842d0e3d) (w 0x34a4347866d0cde 0x1c444c587d71d86 0x2a3a6fec6590e0e 0x151464d4a8f820a)) (q (w 0xcf413b829a9937 0x2b5a19ec2450537 0x40c41b4495892a 0x9c1cf4ad7902e) (w 0x133431a8f82873f 0x18d651a896109a6 0x145628c84090a29 0x1aba25ac4b514cd))) (q (q (w 0xc3e16482f7061e 0x8845d582a70631 0x97c2c7905e854f 0x146408b830e8a33) (w 0x12bc32483490682 0xbea187c2c90b1e 0x169c1428341822e 0x163c110826703fa)) (q (w 0x88618780190592 0xb240728d810631 0x8842df85c108c6 0xa1417d43198b1e) (w 0x6a0fec1fd0b4e 0x3ae2142cac90cc6 0xf8432482851a42 0x99c153815901e2)))) (q (q (q (w 0x16fc231831903fa 0x6418782210b82 0x66164858f0026 0x3c62d4869f071d) (w 0x16f4112839103fe 0x3c00c858f0b7e 0x3c40ff82628443 0x18c1538ba281e3)) (q (w 0x163c07882250b82 0x88400780190592 0x7fe1ee8f608033 0x225a110c4b115b5) (w 0x64142c5cb0b8e 0x199c20b861c8033 0xc3e516868e854f 0xc6605d849101a9))) (q (q (w 0x2a6228cc2ab0b49 0x163c15585190c0a 0x47c20a46058b8e 0x149c7bf46af8222) (w 0x45c8014a2d8a36 0xa3c2128a0894cf 0x31c41c1837d0ce2 0x3c647d04425994a)) (q (w 0x104c2af43c7878e 0x171c372455f881e 0x15ac28187c48dcb 0x34a23e2cecb0ace) (w 0x36256dc957052e 0x72c8354baba07a 0x146c29387c898e3 0x172e2e58cd69a43)))))) (q (q (q (q (q (w 0x342a0a7c153029d 0x4845334cd78ab6 0x342e0e690c694cf 0x33ba5d7c527175d) (w 0x175c7ba4cef8d2a 0x12c6258875c9c07 0x2c7a3aec6951689 0x377c41f4b1f895a)) (q (w 0xb6e1eb82da907f 0x1a9a1e3c055078d 0x380c1f246a7838a 0x16762c7859c87cb) (w 0x2892569c12115a5 0x3f48094a25876e 0x1dce2118772968b 0x28ba0c5c45f0315))) (q (q (w 0xe2c3b4445f8266 0x109663584248717 0x6aa3b4c0950805 0xee01d835d04fa) (w 0x6ae27d8eef06b9 0x28be4a08c410819 0x624635c01104c5 0x9545f74ddf831a)) (q (w 0x196c273866e97df 0x23ec622881c9c07 0x384e32c8b6c9c17 0x38ce0a381510f71) (w 0x1252729c43f1551 0x125c83044958152 0x385c76e4e558922 0xac402a898b118e)))) (q (q (q (w 0x79453d87cb055e 0x3fa447c8c6913d2 0xcc447d860d0242 0x1a54481865911fa) (w 0x114a730c8a3120a 0x3984195885d0242 0x114e4518e5f1146 0x39861b48ceb1c2d)) (q (w 0xf1a725c1151c95 0x4dc6e584cf0a86 0x233453d88c0878f 0x342437e4e859196) (w 0x16042a98f7c9d1b 0x24d434a85311716 0x1d740cf8cee9d7b 0x14747be848d1912))) (q (q (w 0x1a5472b8ebd0ae6 0x71c2c34573926a 0x24d429886950ae6 0x976214825c8ae7) (w 0x7ec1d88ec90b51 0xa4c14b85b699df 0x66e2a9819a8527 0x244a14bc5571abd)) (q (w 0x21da75ece250aae 0x15bc20182990102 0xed44dc85d90ae2 0x21bc1c284d51206) (w 0xc1415e86370c72 0x3242ab8913026e 0x1c743b3879d1d7a 0x24dc6c487e50fbe))))) (q (q (q (q (w 0x135629e83691c3a 0x232a75ec12d1c09 0x52441281371d32 0x380276dc9131132) (w 0x33543a689410a96 0x1e7c3a487a90fc2 0x401430687a1146a 0x24fc0a488251296)) (q (w 0x240c1dd892d11da 0x3bde0a488249ddf 0x173c2ea8eef126d 0x244c44c8edb0bb2) (w 0xda46728f069db7 0x231c68d868e99cb 0x1dac3f0878b1c02 0x24b46c287a10f3e))) (q (q (w 0x2b6474c82690baa 0x1d342a58ce51196 0x24fc1dd8b850f52 0x1834489887b11da) (w 0x21ee70e89371296 0x1e7c38e87e112f1 0x91a476c3690f46 0x178c31381e9055a)) (q (w 0x21ec4ff8902848f 0x91a43dcedb1132 0x4940d8424791fe 0x42dc421852b0146) (w 0x7345bf80851166 0x56c0aa88010ef2 0x33943d488cb10a6 0x18341dd874d170a)))) (w 0x4b444c8e1d126e 0x240c489894b10f6 0x6c644c89ff1dee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473081297118850762317849),(2,56830784629256405100430172050558476307),(3,1491011),(4,1805979735667294212),(6,125357748822163),(7,163),(8,119860593524869),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,702641815212294172),(17,153933305790469),(24,7674638256168252850309),(28,1121520014354227252),(29,623988277361495025147052269716),(32,5071152112789361013403091452731526),(33,14429757573),(34,9298190447976543060101),(37,67103315912816914985099409),(38,812187196989031197201966637124),(59,101165338599559),(65,563009331210412054),(67,62871559003804252255699089),(69,7785431311701242953865),(76,1139537711398584407),(77,121510062096436),(79,1139537711398125655),(85,56826565865771390820551685318968942596),(86,423386198627786759),(88,139103120875677),(92,4543789646985221830500938738106503),(97,131401304367238),(100,136901278269492),(107,7674638256168252833927),(111,30830043577577799434821653),(118,4685968444013859700798),(120,70126147164347283568476294),(121,1351806),(122,4501446951832146821140),(123,118209647976595),(132,4686036002953455116317),(133,19949194611137382822494212),(137,4686036001307006410800),(140,1335320),(145,8449437547608159789189),(158,846779399837820634627183788036),(159,25994340200031293565616132),(160,1121523314164293729),(164,1121520014622662780),(167,824242854582845526),(184,1153058409375146137),(187,9335183030162929844424),(189,8117472705028484702356),(197,4239536171769933726358021562695837),(200,1139536063473451095),(205,140752589643936),(206,62870636581021727692275848),(209,66800826099900788803485832),(211,76472675441733133644497041),(213,76171071383303461140668564),(216,9298280533166250197116),(217,122060220784775),(218,64987400661665223802011784),(235,6247244621162274576897000062631940),(236,1040449724912705683),(237,139103322169492),(238,1616862093402497118),(239,548888),(240,123709488013469),(241,118207298977924),(242,572025879065829424),(243,487301963791058882442325576713708761366572),(247,1315106069726666756),(249,69823915677937120580886660),(254,70126147164347284642439316),(255,8560329705974398378119),(256,810742502202318980),(257,1026915284316102788),(258,9187469451138377777317),(259,4612149944717901332500),(264,1324087980348203014),(265,1139547610426384537),(272,1139534965237276850),(275,819750800968704134),(276,1035923583082487942),(277,1035927981531652230),(281,229251731570708),(284,563006585048571940),(286,1121523861906505782),(289,1076480171736342663),(291,275402813497906935761110171883743110146393802136829998),(297,1806001728584532012),(299,34088551882774),(301,2951807851951399550993),(302,1711436586065436741),(304,16979828883),(305,9798992004),(306,1035941177416278159),(307,102266259734690),(313,3468379728163712974868),(319,237502901092444),(321,918838238302544004),(322,15638257893),(328,1612464595372122159),(329,1612345296145604655),(331,123709823836322),(332,14765432979),(333,105016045478050),(335,828762948898250902),(336,8191183131675536392342),(338,999920074092650643),(339,1135045110847193262),(341,125908712800453),(348,103915728519336),(355,1396163716931960851),(362,837769598330101906),(365,8560329705974398599375),(369,115462211051653),(373,141302278365373),(375,8376890211578125316253144548843529),(385,1396172513025081391),(390,4685909891718528278550),(391,572024230267830320),(396,8301967175058919096456),(408,136904701190297),(409,1720444882952609847),(410,1855552871975321687),(412,155039394127890),(413,855784545655636115),(414,472950223541155074972583215240),(415,14094540948),(416,846776247694688403),(417,1013423726082072711),(419,9445746393866841620625),(420,124258908332187),(421,1540282755714834454),(422,851279847053607069),(424,17614319690372887953074616395503091756),(425,226505905651804),(427,139103523217565),(429,115154243088435036375621705),(430,623988277361513036796581281932),(438,1720444884026351671),(439,38387896273771052065546287),(441,105015642783906),(443,8191174119527472611470),(444,571987392802979860),(445,14765744324),(450,13208440770560141221961),(452,262474421489161483201370275844),(453,255044967754021302966604210199),(454,218259904036963),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(463,1459208065542299657),(464,99143871148963304418385990),(473,1026932878649892996),(482,123708212748441),(483,56826565865771390820551707861440585753),(484,1040457422433755271),(492,14899929223),(495,1035945575865450695),(496,963883583378350214),(497,1035941177416278150),(498,76473118411317472434397337),(502,247727118241415188),(504,118207634505854),(506,968375087236694163),(508,5213156216205652856548465168294036),(511,8449545644995675234440),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,28317776302989068642130713966038496449290116964356),(525,614090199095238393812951285943),(526,65894242622850078675615876),(528,4612235513113841639501),(530,940931148534558578333876600898),(535,15827761329387862564876),(539,554659404659050867546205044872),(544,131406069620886),(545,70126146921143557438939268),(546,9335083938325132976273),(548,202317387915335),(549,1612345298024800335),(551,122115601665565293843791916),(552,1860056470931497033),(553,9187491968584946090036),(554,7933005284632488460420),(555,128452427041132916653998094),(559,3800358072196891090951),(575,1585335794821341201),(586,7564070381717485133959),(592,9187519001181518635156),(593,136352931848208),(600,123709756727431),(602,1017935026518900883),(612,13208364209366274596947),(616,70126220951332925597876375),(618,41875732744356581344433121834947764249),(619,1396161517908705302),(620,68916889267324277317238932),(631,1878030185027371028),(632,124826092304153396034289690),(634,3579082725447514112020),(636,8338914727846705537171),(637,16913375373),(638,9298167939327006572692),(649,262472305979671133941301526556),(650,1567320846489067548),(652,8707908163813708087502),(654,1153060607929073883),(658,1139547059999326365),(662,1044962122311254214),(663,8301958157414907936913),(668,53332622835760),(679,12913288357382778961998),(687,123160269340877),(690,4612235510914550038608),(697,1139537164662710374),(705,139103053660188),(710,1121500773102297223),(712,139102650998985),(714,14020192097490365358117),(717,121509860581509),(718,1121523316177617062),(719,616563963369035775440288284806),(721,71637304308265030409142420),(727,140754200338601),(732,576949881706115761722038304918),(733,136904768299161),(741,127008962322565),(749,69952773394358380187960934883754450966),(750,1013428127752904839),(753,7220787912409933663549492291813412),(755,1022608598670229528097451335705),(756,169328750534692),(757,139100570427549),(758,14093884496543895789647),(767,7464233776522707283905759834374210),(770,5050891988826462662457761843183748),(771,626472923923402155503719448728),(772,138554371571884),(779,123709488234653),(782,16040706222),(788,1445715960773869616),(789,9298280535364602503316),(794,124832438024648248009474102),(797,900789751375331395),(800,1819524075560099889),(819,138555311210682),(821,1764747918831550886079651322576900),(827,9482765988851342614706),(833,12282208403),(838,1022608598670481767612419940439),(840,7181353014),(846,730469250679269274514310184966),(847,1044961022799282309),(848,1769950938648330244),(849,1031425481885761669),(850,1787965337157812228),(851,67102135271651103778979985),(852,16980336836),(853,1823994134176776196),(854,1842008532686258180),(855,932334193576419462),(856,1878069770264682516),(857,136904768413877),(858,138555177107680),(859,176478864670768),(860,1540278906014556182),(861,21763099804354644795244548),(862,59489890207579233004888689874076631056),(863,2150113698883855842732078723547140),(864,3318025),(865,3350793),(866,26389956968456),(867,3318029),(868,1540300897656692758),(869,569514685130579030131716055190),(870,1612345298024652847),(871,108210298300759652438523911),(872,69827377725495),(875,1261037034399662085),(877,3514649),(878,3547417),(880,3318043),(881,3350811),(882,1121527164602982526),(883,27807249431208058754859020),(884,3514653),(885,3547421),(886,3252517),(887,762601289780493551067883257862),(889,3252519),(891,20771337599841348607198328976205774877),(892,1540282755446136851),(893,103915929854108),(894,1783483730447679532),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,12876304794493026664514),(900,58492522495126516876928237622786449452),(901,1315106069726666765),(904,3547445),(905,136904767946776),(907,3449143),(910,3547447),(911,14942340130748496445506),(914,14020912673430744506413),(920,3547457),(921,3252549),(922,34897343597547565584624555564750278609618363547714),(924,69827377856560),(925,3318087),(926,3318109),(927,8032705751221024315005589015511069),(930,180877045629008),(931,810733705035423879),(932,3514697),(934,572013783833829449),(935,129661352860747545828704270),(936,14610298737421724516418),(937,1878068121400131634),(938,1896082519909613618),(939,1945622115810689074),(940,1544801748974714930),(941,3318111),(942,139104932864148),(943,92368775725188),(945,21475344401),(947,3449175),(948,8560226109437932544153),(949,3514711),(951,1026900988382969956),(952,38085074311363111414013996),(953,307041169708493862060008423452),(954,900800198816596040),(956,1134987379439861884),(957,80273342496894),(962,40133852315665),(963,963850593599782998),(965,1540298698364862486),(967,3416421),(968,3449189),(969,3481957),(972,819754096751271988),(974,3449191),(975,3481959),(978,1396163717401862163),(979,38387896273771049448300582),(983,3481969),(984,9298203974172413665476),(985,1121522214787014809),(987,1860053722890649650),(988,1008886589873487968),(989,1040453574143000708),(990,136904701288617),(991,1040432681274671254),(992,1008890439170834528),(993,9335065921724982919302),(994,58488567378209363114513462012817031212),(995,68915560935102388437680265),(996,136354073264332),(998,1589839394112970772),(999,9187383865151929393302),(1004,3137845),(1005,619044981234851520566003335322),(1012,6789090951241090170896),(1013,11275468849),(1015,170158299238536501342079865796488241528857),(1017,70126220762169645747806343),(1018,4686035996358532849689),(1027,7674633757517434462344),(1028,1477231810236194886),(1032,824258248953725061),(1033,9445872513899271258316),(1040,84122639777820),(1044,6235747176925075923015),(1048,136902688022697),(1049,3657466509065925752195006043365936717879115780),(1055,572025879065452597),(1059,1040449722765156487),(1061,238718269719232532),(1062,14429880372),(1063,53174799168551011043797504556389294086),(1065,202317522083857),(1066,1153060608130424980),(1067,3813571725788089097428966604677465285943738412),(1068,1117003218305491076),(1069,1035946125218201747),(1071,8389361709),(1073,118210788761747),(1075,14942159953224739758086),(1076,7896021699202881994838),(1077,140754468380829),(1078,9187293793158442303620),(1079,828761849185247365),(1080,7895967656007152246870),(1081,828761848245551251),(1082,7674566190327542120583),(1083,1121495822816559236),(1084,247727118509875222),(1086,1040455223410835663),(1091,900821092691943571),(1098,119688342092276803664707650),(1104,1042448881696495345230473117718),(1111,107607384908447333017559113),(1115,968375636791197847),(1116,92369245610118),(1123,210015244632123),(1128,1657393389127671825),(1130,8486403092793753395252),(1132,391843407707971604),(1133,1031424932129874068),(1134,999917325649092740),(1136,1585335794821365837),(1137,1396185707164614678),(1138,8302034753246343700625),(1139,262470492037476336092465086468),(1141,136349240836228),(1142,1616862092596797462),(1143,123708883902597),(1145,8301863584571713593492),(1151,32946955232168386186657838),(1159,26389956952072),(1166,1153060607593316540),(1172,53332622835774),(1177,123323420671528301392281666),(1182,1860056472005165118),(1184,15089828501747556081668),(1186,208915598770235),(1190,12618036868861838114889),(1191,12618036870511105556559),(1192,2892057),(1193,855785096552554646),(1194,140754200338633),(1195,1720444885033271358),(1196,391843407708004377),(1197,4058770140507771895876),(1198,3468379737509561810964),(1199,3468379728163981434902),(1200,3383639),(1201,7379161553578062700611),(1202,3383607),(1203,2287643992258225815572),(1204,3416445),(1205,3121505),(1206,4612235516962065334364),(1207,1071984270166614182),(1208,1720444884832018494),(1209,3210102802481504526356),(1210,423386195406520339),(1211,950363987329343654),(1213,1860056471401062422),(1214,63140865368411048762361011645593272364),(1215,1878069771338817604),(1216,1139548711078707401),(1217,62870636653085369849487502),(1218,16846127252),(1219,1153060609539670164),(1220,1396149973036736534),(1221,3383679),(1222,3137917),(1223,84122774044758),(1224,38386863152508585411797014),(1225,1013428127551529110),(1226,115462211010693),(1227,115462211281029),(1228,3121521),(1229,4612235518062315143248),(1230,1387137825643929625),(1231,1387154318519672857),(1232,136904768397481),(1233,1121506820214693940),(1234,1612349146651205702),(1235,3416349),(1236,120960373399705),(1237,68726725247024),(1238,1387137824704405529),(1239,3137889),(1240,4686022490508124471376),(1241,12416393268),(1242,1117002668414541833),(1243,33249260523596731722121289),(1244,1153058407294894249),(1245,1153022671891005494),(1246,8707894651363880632489),(1247,3579091739247999860806),(1248,314468810091802611547632033836),(1249,3514721),(1250,2891838),(1251,176478126587984),(1252,1116979029250982020),(1253,2629941),(1254,13154820243),(1255,1932097572764876880),(1256,1040449725517078678),(1257,15101255833),(1258,115465033918161135642271766),(1259,14765711508),(1260,1927609366165757972),(1261,123709152665801),(1262,122060220735623),(1263,1720444884831944759),(1264,1153058407294869673),(1265,1153060607929073872),(1266,11363649242107861958661),(1267,3137857),(1268,4612235518061979672614),(1269,279253416688271382),(1270,101715295805468),(1271,84122639171612),(1272,120960038019220),(1273,122060220211335),(1274,945882303675396962261567692846),(1275,92369245610036),(1276,210563859578960),(1277,3023207),(1278,819739254820618292),(1279,136902688047273),(1280,571987392601653286),(1281,14765301893),(1282,196270073970736),(1283,226505905651792),(1284,262470492037476332793191841836),(1285,6789226075724801294471),(1286,103366442524819),(1287,896315842521899142),(1288,70125040170545079710187655),(1289,999887088206897294),(1290,905324690440110213),(1291,1153058409375260841),(1292,77380587498732848208527522),(1293,139102315061396),(1294,154484940881940),(1295,1044947826982305928),(1296,3416373),(1297,101716168220726),(1298,436896997912944662),(1299,118211594494087),(1300,1031445274437066899),(1301,1031448023216136340),(1302,123709890871464),(1303,63140865323839464507713281792051175428),(1304,15385071001762416197637),(1305,1013396238090027144),(1306,3383655),(1307,136901614051454),(1308,1720444883154198590),(1309,950360688727212182),(1310,4685968442363652587568),(1311,4686036001307274756144),(1312,70126147051756743531069572),(1313,77380587633867778487451858),(1314,1396185707164614694),(1315,1445725307562418238),(1316,5132036482521614609736889760186520),(1317,15237582613719651172374),(1318,10478313637148706897932),(1319,269902968640626434001976442908),(1320,2547774),(1321,208915598712924),(1322,123709756727446),(1323,3121461),(1324,209460522270740),(1325,37783433305389451108917273),(1326,12618144956902162350131),(1327,828762948495548566),(1328,169882936098908),(1329,1711437685778554909),(1330,2951807853050911178760),(1331,99515802632216),(1332,13135072631779763200021),(1333,112713432014996),(1334,828762946816958515),(1335,138555311251631),(1336,176475173437460),(1337,14899929238),(1338,4686036011753105244222),(1339,3121463),(1340,4686035995256873697318),(1341,572025879065829446),(1342,3375166),(1343,69822679760934),(1344,193520556802121),(1345,69827377725502),(1346,37782732347143893606252612),(1347,2951807853050911162376),(1348,67707742001203571661652110),(1349,38386973855493775927353414),(1350,29140413972500),(1351,14499438108649850052614),(1352,125908846616709),(1353,170982447726700),(1354,209463475404873),(1355,9187523483888545759384),(1356,1121523316177797284),(1357,15101255863),(1358,3449161),(1359,3579091732649990455304),(1360,3579091732649990471688),(1361,3137847),(1362,4685936918815998140441),(1363,1603389776487817314),(1364,9298203974172413624516),(1365,76171071437359852419358856),(1366,1139514621721690274),(1367,125355600879725),(1368,1032535088612438157988750336020),(1369,129672347174268019105546306),(1370,572025878461775927),(1371,4605276765218004647972415901519345274388545602),(1372,563017030140919888),(1373,9298203974172413624453),(1374,169328482099236),(1375,11990861078954968186946),(1376,14021128846213328445476),(1377,828762948898160788),(1378,3800421130838347137049),(1379,139102919516317),(1380,9335097462319832735945),(1381,175930383720496),(1382,1396185707164639270),(1383,1139514621251829917),(1384,7047228260386444394588),(1385,8412661163496614076548),(1386,3121495),(1387,7895909108658213396501),(1388,9187302802008508219542),(1389,1720444885033271343),(1390,208915733127260),(1391,2576128492272046993798201285656620),(1392,563009333559525456),(1393,53332622934078),(1394,1026920778988101686),(1395,572025878662856733),(1396,14093426709),(1397,34088417640468),(1398,563017030140936284),(1399,188572754493532),(1400,70427677525886399354937492),(1401,68727664902206),(1402,68727664902192),(1403,69822679785510),(1404,109962437861457),(1405,208915598884909),(1406,4686035978764199305236),(1407,2576128490155799620174094440710188),(1408,193520556818449),(1409,1026930674592751688),(1410,153941761531924),(1411,666601471106162705),(1412,846777897297813668),(1413,940872213290162886922021060654),(1414,1134991228871409788),(1415,3579082725450735730696),(1416,1121496924677243028),(1417,436899746289336328),(1418,1477234008990990404),(1419,68726255329297),(1420,1121495273529999412),(1421,59380138213393),(1422,1589814653826416708),(1423,137453853434013),(1424,2531609),(1425,32644723813294625893433412),(1426,1121499673590669445),(1427,828761849185280148),(1428,1585388578292432993),(1429,180871340654600),(1430,117659019255903),(1431,1035951624051941576),(1432,137454121574547),(1433,109960827248721),(1434,1121499673590669476),(1435,328796859336409105),(1436,3579082725447514095624),(1437,1121500773102297238),(1438,1002816059838593314594610159639),(1439,572008833883742228),(1440,1013429776952729726),(1441,14093884498192760496183),(1442,391842307055493139),(1443,572025878663102551),(1444,1031446924644434117),(1445,3449113),(1446,792374722761754633654071697433),(1447,26389956968468),(1448,279249566853939220),(1449,9445746397716005118153),(1450,139102650998932),(1451,1002816059322052934992117514246),(1452,1261048031395127301),(1453,120410617389204),(1454,1720444885033345118),(1455,1585328098240086065),(1456,6641530511650326749316),(1457,136904768413849),(1458,436900845800964164),(1459,6789122479188066942992),(1460,4685936913317500231697),(1461,34088417640484),(1462,1711436586065633372),(1463,136901614051380),(1464,136904768397465),(1465,76169374120719644240347284),(1466,572025878931554359),(1467,1121522214786859156),(1468,824251101054427268),(1469,123709890215964),(1470,14430011540),(1471,100617462030469),(1472,7637744768020833730696),(1473,1612349146651058246),(1474,15237506057473788264470),(1475,9445872477612233072813),(1476,1477220814649696264),(1477,1153045214430617760),(1478,1720444884832018526),(1479,9445746396615687774353),(1480,1121523316177813670),(1481,1387137825576951828),(1482,1040455223679312073),(1483,1153060606586691772),(1484,9482761497894420971673),(1485,14430027926),(1486,9150584977888808198276),(1487,16644022395),(1488,136904567234744),(1489,16040648878),(1490,32644723813290777401393160),(1491,21104030009139818081447655068085469228),(1492,15237474527328594370598),(1493,515039277629059442638784151688),(1494,136904701452472),(1495,1153045214564819145),(1496,3209981195944441618440),(1497,828754151395762311),(1498,572025879065829414),(1499,14698602646),(1500,4058770141607484588068),(1501,1612358493842235462),(1502,828761849185206425),(1503,1153045213423935648),(1504,9445746396066401747101),(1505,208915598884965),(1506,7748727289405614060789395989651518),(1507,139104865722574),(1508,828750302635278469),(1509,115458989695109),(1510,136904701681848),(1511,846777897163571353),(1512,1585320401457348681),(1513,1135030266232430748),(1514,279253417023741977),(1515,1044962122310688903),(1516,115461875736729),(1517,4686036004055449993264),(1518,76473007604735746594119816),(1519,1022418282630906004),(1520,118210654806169),(1521,1067447680156934276),(1522,1013430327111630998),(1523,8523224525002509566087),(1524,13208364209365737611302),(1525,5192923325111779774718509143466133),(1526,307041169708493860410606764060),(1527,138551150108828),(1528,202323562160225),(1529,572017632124321840),(1530,572013783833624593),(1531,38387195193896963441631249),(1532,1612349146651205670),(1533,8560329696077853819015),(1534,828746454008995976),(1535,945894395664112099662886658142),(1536,1013411081496985736),(1537,495449290224156720),(1538,828762948696850495),(1539,15503908999),(1540,123709756670112),(1541,1139531664621265005),(1542,4685936921015491215398),(1543,12618036865012607426579),(1544,1400689311288770615),(1545,139103322128532),(1546,1121496923267866772),(1547,1121522215256924358),(1548,1720444885033402430),(1549,125355601207437),(1550,136902688039081),(1551,139104932864184),(1552,108211478923908318638039113),(1553,29140413972516),(1554,846777897163571333),(1555,1477234008990973960),(1556,9187302795410364612756),(1557,14647012062339038109700),(1558,15053020599039849799746),(1559,1139540462862303411),(1560,1657385142790660173),(1561,138003139313814),(1562,1396149973036507155),(1563,1585336894333083677),(1564,8043748802220925706402),(1565,8301863588419735830673),(1566,12215189567),(1567,120960373399709),(1568,25502392427),(1569,3022896),(1570,136902687924377),(1571,7674777890300112208007),(1572,139102315454665),(1573,120960373399685),(1574,136354408882380),(1575,1117010919182401686),(1576,1139547059596632247),(1577,75264081708555524902273188),(1578,1612358492500041798),(1579,119860593524862),(1580,328801257382903825),(1581,70126147137333933349601433),(1582,125909182554260),(1583,7932996253789706584092),(1584,13023973324872827199510),(1585,1603350193733673028),(1586,626464157034187868781952508037),(1587,25503432811),(1588,208915733127269),(1589,981897982155833478),(1590,1878069771003273284),(1591,118211393142934),(1592,1121520014555553928),(1593,563005485268828233),(1594,1117014218254172317),(1595,136353871487108),(1596,1720444884831576111),(1597,544758600627463339923745218568),(1598,4685936921015491158054),(1599,127008492937417),(1600,1013430876330262673),(1601,13209454080476299665487),(1602,1459210814321369092),(1603,1603340847884836932),(1604,9445872501804441936072),(1605,168797668150216573936684183442075429158916),(1606,886463599641378489965073776712),(1607,140754199715892),(1608,21475344429),(1609,8781695141208057897161),(1610,59489200056007331921831206285685743636),(1611,120960709066900),(1612,2621631),(1613,15238595941778422685775),(1614,21475876923),(1615,12101501004952929615880),(1616,108312969494662),(1617,1026940575633997924),(1618,1711543788650594349),(1619,127008023060630),(1620,14094897809208564785231),(1621,118207567093831),(1622,1720444884026376251),(1623,8560050448707338248231),(1624,235846922043400),(1625,20771337609745775394498664061647290372),(1626,1044945627757215825),(1627,981902380337037398),(1628,29059178555),(1629,69827176415294),(1630,136351723544662),(1631,1031427681043259561),(1632,968389382095954055),(1633,3547198),(1634,108207052178234428816678950),(1635,34086538362900),(1636,1589840494832894014),(1637,626466576767606675387157069981),(1638,1117010918779699332),(1639,238045945315336),(1640,136904768167988),(1641,140754200109225),(1642,12101519016052702519301),(1643,14698602649),(1644,563005485335937092),(1645,8191340761509778399374),(1646,1026936177184374916),(1647,563017030140936221),(1648,8412697195593711812805),(1649,8412697197792869286036),(1650,314470019238983161109105008662),(1651,122408425186410819356295234),(1652,119688342092277903713206338),(1653,3137598),(1654,120960708747417),(1655,8560320695473521459333),(1656,1008921229187940551),(1657,1585335794821480477),(1658,8560221605838170685575),(1659,3579091732646768836616),(1660,1040449725516660871),(1661,127008023134343),(1662,118211594543254),(1663,986376289861664908),(1664,8032705751221024314995693410861085),(1665,1661881595122647120),(1666,999917328870719671),(1667,118210990350469),(1668,14647043593583743614985),(1669,1013423728363749521),(1670,118211594543305),(1671,8560226109437932347527),(1672,70126220951332925597876358),(1673,7674750867053080682631),(1674,15436906723),(1675,1044949476249747589),(1676,4685909891718528237593),(1678,1860056473280561214),(1679,572025879065509936),(1680,136354543149262),(1681,16040706225),(1682,4686022494356415168604),(1683,208922041376893),(1684,1720444885033402462),(1685,6789217068525882196125),(1686,138555177042104),(1687,6493974569610130817159),(1688,16040730798),(1689,1261048029516054535),(1690,13134644785966536564809),(1691,1396185707164639254),(1692,1067478469435760772),(1693,4612149944719243771921),(1694,197369720045648),(1695,3456759802610970293228846808983953707041439748),(1696,8560118005444689322021),(1697,1117012568382750917),(1698,8458220419856175396940076362293349),(1699,68009825913684786888851607),(1700,15385251158944872177701),(1701,626472924070994128539286405288),(1702,8377090783557078043459013038497862),(1703,990910129280024709),(1704,1153045213558153369),(1705,4686036004056188289104),(1706,4685968444562810036279),(1707,197370861035621),(1708,1031445275376517253),(1709,1035950524204638342),(1710,92369245626500),(1711,122060556394658),(1712,139103322013844),(1713,8302034753246813462673),(1714,2150158270771006149771421596925961),(1715,6789217058628868055173),(1716,572025878663118877),(1717,945851176566060885467527635054),(1718,563010433339490372),(1719,139103053348892),(1720,3579091739247999860758),(1721,139103322128580),(1722,4686035998008270110749),(1723,563003286044246099),(1724,6789217058628868120709),(1725,6752265019837868286089),(1726,896308694622478468),(1727,202317388062737),(1728,16040706239),(1729,8486470663288422318214),(1730,13208364209366677250121),(1731,1612345298024783945),(1732,1720444883556876350),(1733,495449291499372592),(1734,7932928701997742358663),(1735,1049447026616762533),(1736,4612172463818771496996),(1737,8523364146487838040226),(1738,68915560935102388437680260),(1739,9187550532977523703905),(1740,1121496924476006553),(1741,1121526065091354820),(1742,100616589467780),(1743,9335174015814433439892),(1744,99517077823622),(1745,9187519006128649724039),(1746,69520245219352135872135336),(1747,57430765657770610532720772),(1748,4686022487209388245054),(1749,1121527164602982497),(1750,193520556679197),(1751,1585320400316342301),(1752,8560329699926614810820),(1753,1139537714687090857),(1754,14765670469),(1755,14765711556),(1756,125908847050953),(1757,1135044007711178776),(1758,1139521217516249241),(1759,1603340847884836900),(1760,3579091739248268337174),(1761,436899747497435158),(1762,563003285842878486),(1763,563009333559525449),(1764,68725986926665),(1765,12617964804669589348377),(1766,122060489285767),(1767,1126026915805282482),(1768,14765670533),(1769,7268863942938726662278),(1770,10330568524685056909337),(1771,16040730801),(1772,572010485298888759),(1773,235860210229328),(1774,168797668150216573936684183444274720972806),(1775,927853683961716870),(1776,75264155698207547941265545),(1777,124828380101258145113555031),(1778,120959769223301),(1779,1013431976714698897),(1780,2621485),(1781,75264155684704446714396840),(1782,309522188385939315482914406444),(1783,563005485268672541),(1784,70126147096801536703266948),(1785,125908175888532),(1786,8560329699926145007752),(1787,1139548160517439645),(1788,139102650605716),(1789,238047824592916),(1790,765085332285319247030309634092),(1791,140754200355017),(1792,555404300916011506268322922775512043036738),(1793,208915598663771),(1794,34088551858198),(1795,1720444885033271351),(1796,1914069978505052168),(1797,9187514469537230159896),(1798,1616862088905768998),(1799,169328482099220),(1800,64987400661665223802036359),(1801,1711437685778587740),(1802,138554371571901),(1803,1720444884832075831),(1804,140754200355045),(1805,1035949974515990728),(1806,136904701313193),(1807,169334790332466),(1808,14899929286),(1809,122060220809351),(1810,11437553330685045284889),(1811,1914090322020401200),(1812,118211594215559),(1813,139102315061401),(1814,120960708944025),(1815,1040453574143393927),(1816,1540282755445891091),(1817,8265109703064537825376),(1818,8818588612860923199624),(1819,193528073035870),(1820,1153045214430617801),(1821,100617461973145),(1822,139102650605721),(1823,8560329692229227577479),(1824,138003609215111),(1825,123709488177287),(1826,123709152272532),(1827,9445746397715199426717),(1828,125908846977172),(1829,14765236371),(1830,968358042658701438),(1831,125907571474579),(1832,222122824515639),(1833,76171071437373599133704388),(1834,8302016732800453058632),(1835,140754468610253),(1836,1612345298226176079),(1837,125908847091913),(1838,2695489),(1839,140754199945369),(1840,69827176546359),(1841,828746454143139973),(1842,122060220588185),(1843,828762947891413139),(1844,71335183677961894102401192),(1845,124832438024650445891747846),(1846,125907571515539),(1847,7416419880578728534151),(1848,1153058407294886057),(1849,120959433679001),(1850,1121496924677243037),(1851,4686036005155297280092),(1852,981897982155882520),(1853,99516138307731),(1854,1013429776953188487),(1855,15237433991081979469849),(1856,981899631222128785),(1857,837771247731761301),(1858,9298185933927125401654),(1859,6789194545579406041221),(1860,6789122479188066500624),(1861,123323420585954960468361245),(1862,2150116177182228783602249391816713),(1863,1720444883556851799),(1864,2621457),(1865,140754199961781),(1866,69827377741886),(1867,950360688592978068),(1868,136904768413865),(1869,9335097462319832539309),(1870,125908511432852),(1871,1044961021792952484),(1872,136904567095465),(1873,14093884498193632993367),(1874,1365185175439622160390),(1875,1031445275041407124),(1876,96717976684280812919078967),(1877,1040447525889581191),(1878,311992929976338370547801489474),(1879,1139547610023387289),(1880,139104932921569),(1881,1031438677367398553),(1882,12618036865013211799574),(1883,1603336998251765833),(1884,8117513257767505510534),(1885,4686036001307275001936),(1886,83017289097266),(1887,202315508604967),(1888,571987392802979862),(1889,1720444884026613847),(1890,1720444883154100286),(1891,14647106643980540108804),(1892,124809335308436),(1893,193520556818509),(1894,136904567087273),(1895,30830043577577798159613956),(1896,136904701305001),(1897,1121523314298642585),(1898,65894242622850079749456006),(1899,7140200494150643926110192521371677),(1900,6789163017631221293095),(1902,32038674285319895036256262),(1903,3800466180030908145686),(1904,1657385142522028080),(1905,14093884489946423287870),(1906,1008926177124515936),(1907,262470492037476332790507159556),(1908,1612349146650796070),(1909,1062975419631083684),(1910,15089733919008555704326),(1912,8560329705974398263431),(1913,119687567288493311217205314),(1914,120959769190533),(1915,9298280533164236439576),(1916,990906280721301637),(1917,11437373172956055117849),(1918,1071984270166999175),(1919,828750302635253896),(1920,1720444885033345086),(1922,37782953658532082238308398),(1925,202317522141229),(1926,12101528030949210136644),(1927,103374594950219900188172295),(1928,463918594066161671),(1929,1819524075560099884),(1931,15385134050510213890067),(1933,968375085223272584),(1934,1013431975908999325),(1935,7932928714642595979400),(1936,4685909891719534927894),(1937,139103322169540),(1938,139103322169477),(1939,1012731970867714610003559235590),(1940,1720444884832018479),(1941,2150158270771006118244577152786476),(1942,14094924830806597222462),(1943,124826276812127629019258942),(1944,1026935627428962436),(1945,2535563673064448460006931931799569),(1946,33551491928950896100589612),(1947,122105418738546643587923990),(1948,1035942826683719814),(1949,391847256133115929),(1951,572013784035156041),(1952,4685968444013389733913),(1953,262470492037476332793191866414),(1954,226505905651785),(1955,76170591758966841065111705),(1957,107604728577300715888910341),(1958,886420685468218481171663208511),(1959,1612356293946564646),(1960,1860056472005361702),(1961,1031448572972048548),(1962,4706083583113257596556229586518148),(1963,8296352310013454361379438493581316),(1964,1153045214430568593),(1965,15089760920264280948740),(1966,202317387923473),(1967,1387164214124453908),(1969,7305658333200229924999),(1970,100615448461438),(1971,13134568224772870938629),(1972,5760867886269345381003490242985988),(1973,77380587552798586611278025),(1974,9334863232799689334808),(1977,1819512527802261548),(1979,981897982156128310),(1980,1135026966690889852),(1981,1013429776953188478),(1983,119860593524904),(1984,1657385141381210181),(1985,108209708004949294739537943),(1986,59243416400319521383055493),(1988,828762948898046100),(1989,6789163015433339699345),(1990,92369782513692),(1991,1603350193599184932),(1992,1044961022799651021),(1993,7305698876042572267655),(1994,1139547610426384585),(1995,981897982155915292),(1996,8375677594009993519254),(1997,71637415024765417651994760),(1998,1387164214124494893),(1999,21475344431),(2001,8781695141208057848015),(2002,8377207150223629689048501349703702),(2004,1008906931979452512),(2005,1720444884831682607),(2006,15237582618667453587518),(2007,1121527164602982598),(2008,1720550988039798831),(2009,202318663221295),(2011,1013411083510292628),(2012,136351724003460),(2013,616563963369094323334083297414),(2015,495449291633590320),(2016,122406949266701350246432772),(2017,120960373203097),(2018,9335097462319832473769),(2020,1044949476249731207),(2021,81922072412184),(2022,136349710737540),(2023,1117016417277452433),(2024,1261055728110739476),(2025,136354543165644),(2026,77380587539282836839481501),(2027,1013411082570768519),(2030,138554371514557),(2031,76170886956420411942076580),(2033,1044962122310926447),(2034,37782658546666145734770756),(2035,1657385143259996197),(2037,819728808319303699),(2038,76471347307691621823561876),(2039,6789217066326523355284),(2040,463924093772226582),(2041,1612345298024587311),(2042,810732055700734004),(2043,3456759802611396243639982158753626492445540356),(2044,7305671852795540676743),(2045,10330505457795518857223),(2046,10330568534578782437383),(2047,846822926517796884433173405778),(2048,70126184003803232857030790),(2050,13208440770560342548553),(2051,2150158273491163044391430960373764),(2052,1062975419631083653),(2053,39715392457665333125999239834773815428),(2054,12618036868861837647879),(2055,314468808837257369253065318406),(2058,6491064351629503786336390813499398),(2059,1035927981732978822),(2060,574473698252265855907775185030),(2061,202324166713454),(2063,193520556802065),(2064,103672178258014780550602846),(2065,40133852299281),(2066,169328750534676),(2067,8560302670631463428232),(2068,34086538346504),(2071,1153058407294771353),(2074,1121498023382663192),(2075,8523323612440716230822),(2076,1616862092127354942),(2077,1657385142521823249),(2079,53332622688273),(2080,13758783636),(2081,3800421137435417001991),(2082,136345952182359),(2083,60479649857553),(2084,140754199961769),(2085,38387305766264569348808710),(2086,495455339148984400),(2087,1932095923027591238),(2088,4827787959671130380271401805692950),(2089,8818584112558756855958),(2090,15237506057473787895815),(2091,1612349146650951731),(2092,1391626030229389320),(2095,1044962122310992038),(2096,981897982156275784),(2097,238710573137821704),(2098,810742502202318983),(2099,1441321209106374676),(2100,828762947488784520),(2101,1121496923267866760),(2102,124825649622825273462874167),(2103,314468809833471633322033012780),(2104,1031445274437165220),(2105,1400689310013571134),(2106,465559453355915470246574510150974049558550),(2107,2150158270771006118239079124811820),(2109,68009751991577410062631048),(2110,860291444757594268),(2112,71939646596776410226475208),(2114,1130507972356915350),(2115,756661368556019785),(2116,77379554490089513927573649),(2117,77681785886426581232156808),(2118,77380403053827703516528797),(2120,127254679916888010556358663),(2121,11843201538727361036295),(2122,1842030525603520556),(2123,224857241894961),(2125,1022421581367271574),(2126,17115798362060730315556576780026822681),(2127,1400689311288639550),(2128,33551454927356013437829124),(2129,76473745605127276378783912),(2130,222122824687722),(2131,1396198906136027189),(2132,4612240021110173220910),(2133,4685909891719534927897),(2134,762603104460553606615871422470),(2135,122106193731505509976342548),(2136,13245217148622694719493),(2137,9445872501804106473676),(2138,129358973813875800636145719),(2139,31133049917337438513209366),(2141,139103053660328),(2143,1044961022799741061),(2145,572010485298831415),(2148,127008962584740),(2150,75264229494182245739954328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b41da88ed1349 0x135426e84db1003 0x1356255894b0c1a 0x232a43dc93d0e4d) (w 0x387449b84d51536 0x6c432985d5125a 0x74c7c541b19132 0x6c60d88ef689ab)) (q (w 0x155c15f8ebd14e5 0x252c1b483291166 0x22640d883231196 0x25e61598aca91db) (w 0x4dc19482571165 0x232c47689131b76 0xda444c81b10646 0x22640d883231196))) (q (q (w 0x56c5f341b19296 0x23b618f8f889167 0x13fa68dc52b1bc9 0x36e20c6c18d0a3e) (w 0x344228fc4ad0a36 0x344276dc6430b8e 0xc0c7fb4eef87c2 0x24dc79f89029def)) (q (w 0x240c79f894a9e07 0x387449b89ff1e0f 0x3c2619381b11242 0x3c564378647132d) (w 0x2c32784cf09128d 0x5f40c18b0d9ace 0xe947cd85a49acf 0x3c661958946874b)))) (q (q (q (w 0x72c6008b0d02f9 0x2c3678c89210242 0x359e78c81211acd 0x4845e580351d2d) (w 0x3c267848898806b 0x244c2558cd709f9 0x4846b381c31e12 0xc52586cb0d0ac2)) (q (w 0x329c41a4cd78592 0x3c261e784029acf 0x17c417c81e91b21 0x103461688e09b23) (w 0x238649985430a7e 0x3eaa499c4991bcd 0x25a457d8b0b1e26 0x429439387291316))) (q (q (w 0x141c28786590e3e 0x3c6674f8db89617 0x31a2509ca130255 0xf546874f3d92d2) (w 0x36c62e68db09a1f 0x34d2621cc430c59 0x34d62f8847b140a 0x381264fc3b7193d)) (q (w 0x3c9c47042c5858a 0x1cbc1058f499386 0x4dc157838113d6 0x4dc7a4872e8417) (w 0x1c9c39590910703 0x32444f88ad06fa 0x424a4f5c89d026e 0x3d861be8f49826e))))) (q (q (q (q (w 0x25944b086b90609 0x1134701840c8d73 0x39fc35c89690bee 0x1c9c3948f2715e6) (w 0x3d84702837d0c66 0x4dc064889f115a 0xebc262444d913a 0x235453d88a88d73)) (q (w 0x3a6476885d51156 0x113444080c9183a 0xe601c880d116a 0x3a64226c7991169) (w 0x29ec45a47998baa 0x1e6445480c911aa 0x11323ccc8ab0072 0x1e6601c8799183a))) (q (q (w 0x1e6401c8ed10899 0x11362438a648073 0x229201cc0391101 0x101201cc039109a) (w 0xeae1d58799811a 0x22d625588dd19b9 0x3a7a7b0c03316f9 0x1012102c4bd040a)) (q (w 0x3e403484c50136 0x229409b816902da 0x37a4381409b909a 0x1cbc3c488e11bd3) (w 0xd9c04d86db0dba 0x307444e89eb06c6 0x2294064889f115a 0xe5c01c88a7109a)))) (q (q (q (w 0x2d3a74fc8810bb2 0x131450480f90562 0x3c146e385010a12 0x37144f5836306ce) (w 0x22b444e8137144a 0xe445380c9113e 0x228c1cb884d114a 0x1a648244e9f9d3e)) (q (w 0x32433488811d3e 0x23545424e9f8072 0x3b3476888a91156 0x3a7c42688a50192) (w 0xe4453848307ce 0x3c146e34a859102 0x42a6e3c36706c6 0x371c284850d000a))) (q (q (w 0x5a40b6802300d6 0x22b43b38b4b0e2e 0x4dc6e28a25113e 0x1601c88a70192) (w 0x394454085090e3d 0x12085c72b0f02 0x37140858a9d1e1a 0x22744f58137144a)) (q (w 0x227c4568483150a 0x229401c88a70192 0x2aa002ce9f109a 0x1c5c3b38ecf09ae) (w 0x12a41e382c68157 0x22a42f88c870156 0x1764787809b074e 0x22041b3816d0046)))))) (q (q (q (q (q (w 0x227c44e89eb026e 0x229401c88a70192 0x144518e9f109a 0x1e4438b8b4b0ece) (w 0x220400288a3183a 0x2ae1b38de88137 0x251460e889d13d6 0x220400288a30be2)) (q (w 0x1e0447087d10e56 0x26c456889f0192 0xe4453884d114a 0x27ac1b180aa800b) (w 0x144548ecd113a 0x26c395878111c2 0x32444f88ad1102 0xe4453884d114a))) (q (q (w 0x1cbc4e18c9a800b 0x268c406409b8e4e 0x33ac5a140ab800a 0x70c0c142c786d2) (w 0x1a441689ef078f 0x37bc002880d1366 0x22042dd85d51152 0x229c002880d0192)) (q (w 0x2ae05588a30072 0x135e00289b31019 0x22760028b191019 0x1d0c3c78d490b31) (w 0x23542c583f3174a 0x17c444083311156 0x1440689ef0906 0x229444e83e70156)))) (q (q (q (w 0x32401c88a7109a 0x12945e548819152 0x5f40968ff51d6a 0x1d044b081c30306) (w 0x20b4055848307e6 0x23544558039114e 0x229426b8881179a 0x27bc44e83e7109a)) (q (w 0x2c3a26bc005101a 0x32426b850d0156 0x2f3446a8039114e 0xf9c2418def1152) (w 0x229401c88a70192 0xe644e84d7109a 0xe2055c36906f9 0x16002880d16de))) (q (q (w 0xe629f84a7137d 0x362a064c56314c9 0x394c2d244d78c22 0x20b6238856a901b) (w 0x15b2426cd270afd 0xe22212c50d084a 0x2f8a440c4d30046 0x4cc7fd4287850e)) (q (w 0x227e0e38f1c913b 0x22c2018c2ad0061 0x11941324005800a 0x1f3c0e487f884cb) (w 0x18cc182812d0ec6 0x1cb438c87e112e2 0x406c20147cf86d2 0x315410483b5049a))))) (q (q (q (q (w 0x1f3c3cf87af0b66 0x183444580950bb2 0x19420047cf8b16 0x229608b83949147) (w 0x12c625885dd002d 0x2822016c02d11cd 0x271454045dd855e 0x22a667c8262914f)) (q (w 0x98a455cbbb1719 0x12ac6098f250222 0x22c60a88cf8915b 0x98a46ac14304c5) (w 0x26524d1c125022a 0x196453a4995824a 0x27ae6158ce8938b 0x15146b886311b51))) (q (q (w 0x6362a9818c93df 0x98a53ac15714e5 0x12ac4ee8a75132a 0x4f6015813c950b) (w 0x264a4f8c52713e1 0x374c5be4b0f82ae 0x2e965bf80049633 0x6ee0dd8469036d)) (q (w 0x98a234c2c31e2d 0x98a5ddc16102b2 0x38ec0024bcb82aa 0x326e586882497c7) (w 0x2e9a674c0330829 0x357c1f04ba78a12 0x14b42b884990aee 0x1fc40e6831901b6)))) (q (q (q (w 0x8d43eb87311d22 0x19642ce866d043e 0x386442888cd0d32 0x9ec2f784fb04aa) (w 0x3f1446581f50b4e 0x349e5e685c70b1e 0x171c2c78fdf1531 0x2bec6fe88bc9a93)) (q (w 0x1c4453787d71abe 0x3e474182e51b9e 0x1c28d84ad097e 0x182c0f488c510a2) (w 0x171c2df8ba304be 0x1a641168b910b1e 0x2f3419480051c32 0x29be46688cb0cb2))) (q (q (w 0x3e43368a5705c9 0x3ddc28c8c5d0bde 0x232c34c865914de 0x233419480051c32) (w 0x16fc5c8846303d2 0x163c2e38bcd045a 0x146421f8a4894df 0x98c0f982611eee)) (q (w 0x29bc04c88bd1de2 0x8b45c885bf08c6 0xcb442885c70b1e 0x21462e58bcd0652) (w 0x275c13180e90c91 0x26445e8ef10956 0x169c6a486730cf2 0x171c2c785cb10a2))))))) (q (q (q (q (q (q (w 0x2f34194832d1c32 0x134467c40e99a4e 0x3a4441485187ba 0x187412a8e6881d3) (w 0x6fe03181be9493 0xb72314c6290705 0x1f7c388876714ba 0x366a52ecea30fca)) (q (w 0x42fc55d83b1087e 0x98c537c5c70b1e 0xb7c07e86ee9577 0x349e34c8e188ddf) (w 0x2cc455d4da98ac2 0x18247344abb8b1e 0x37a6766888a9b8f 0x19e459890bf04c5))) (q (q (w 0x187412a8e690ce6 0x19340ff84ab05b6 0x163c2e380191d9a 0x36a404c8de89c77) (w 0x365c5b18e3b0032 0x3a46d485c70b1e 0xb442598dce9b53 0x171c2c781ff1942)) (q (w 0xa04021820083ff 0x10e00c8d9b1532 0x328602183b11775 0xaac1108a550d31) (w 0x10c70c8bcd0616 0x16f41eb85bf1942 0x30ca185c58f0b8e 0x39a40ff82551746)))) (q (q (q (w 0x642e3858f0b4e 0x37a65db8ee483ff 0x371c29682551745 0x7fc21d8de90d2a) (w 0x32841858e190882 0x642e3858f0086 0x8ca021c0e91b52 0x7fe57a87290c66)) (q (w 0x2e8c1538da31575 0x371c119c25504b2 0x642e3858f0d2a 0x26434c42a79c32) (w 0xa9a220c9070617 0x8cc73442a78876 0x163c2208695054e 0x642e38b631c32))) (q (q (w 0xa9e319866c8467 0x366c1408a6f0401 0x241a100ca990032 0x2aea140c0990d2a) (w 0x105c6e382590cce 0x642c783e1081e 0x89410083a70b8e 0x80411985bf0b7a)) (q (w 0x163c5b18e190502 0x2482100c0190b8e 0x10c10042338362 0x19b2021c0e91b52) (w 0x71c1ae420194ae 0x3a4766804286bb 0x3a657784d28087 0x4145188743184d))))) (q (q (q (q (w 0x3fb2220c06f073a 0x229610c886f114a 0x1fcc2de85c30c8a 0x18b43f8860b055a) (w 0x1c0a3f9cd7f0c4a 0xabc30f8e01118e 0x87c4524a6f8bea 0x182c2de85c30c8a)) (q (w 0x1c3f98a6f1f7e 0x1df4228898b118a 0x15142b587830f5e 0x3adc6b247f38906) (w 0x1e3c5458b130072 0x258471884510efe 0x1514241856b0efa 0x10344a084d2914b))) (q (q (w 0xfac45283990a0a 0x2a743f983b519aa 0x1df43c0896108a2 0x233441785450ad6) (w 0x3c04c832906ae 0x230446280070b9e 0x3b4440784830086 0x229667390a48fe7)) (q (w 0x1aaa537c5cf0d69 0x1fc485288471fd6 0x1c4035806f0e62 0xe5c2b58a9f0f12) (w 0x357c25e8dd10a7a 0x16ec40788c5000e 0x233445f84830b9e 0x1b7458248478956)))) (q (q (q (w 0x1e2467e81031517 0x14845408f77105e 0x211c28085330a6e 0x29bc3f988bd0956) (w 0x173c2dd880f001e 0x38741948005117e 0x286c41747f39da2 0x1fc2423c0f90206)) (q (w 0x11bc24484030126 0x218c51381e294df 0x15a428089d71ba2 0x14f425586dd0f12) (w 0x78e1e88a6f18fe 0x100c22d855b1eed 0x211c0f1816700d2 0x12ac2c88c7f025a))) (q (q (w 0x26445e8ca707a2 0x22fc2e785bb101e 0x22ec70e8329000a 0x193434c8ed10fe6) (w 0x12bc1c841e38b9e 0x100c20280db007a 0xf675580930932 0x3804305868b1ffd)) (q (w 0x1a2e4c5896108a2 0x22ec34584ab1179 0xabc1588703007a 0x2bd45798c9d055a) (w 0x190c25288c5000e 0x7343e987af0f96 0x1f5c3988e910fe2 0x23042f886590cda)))))) (q (q (q (q (q (w 0x1a2e7fe90ac807b 0x1a54466803d1195 0x10c2e7800f0c9a 0x3dda01ec1e31da2) (w 0x100c1e689db1812 0x1fc40e680930932 0x31a43eb87311d22 0x10c460803d0b9e)) (q (w 0x3b440f18f951196 0x20ba3f9ced1119a 0xb7c4ce80f91c8a 0x22f443e8f76908f) (w 0x12f434585270a36 0x165c2cc839705b2 0x1ebc7d988470c6e 0x1f4c36e87110f22))) (q (q (w 0x17c433687d70fa2 0x1a5446688cb0cb2 0xca481a80050c9a 0xf43f988bb1c3a) (w 0x1c46288c103c6 0xf602185cf1da2 0x78e6f28e4b04c5 0x98a3f9c03d1105)) (q (w 0x5440b984010752 0x173465383d103b2 0x76624b858682e7 0x211e32d853f12d9) (w 0x202c1fcc12107f1 0x3c18f8e930ca6 0x23ca537c7f3007a 0x35ec0c148f38236)))) (q (q (q (w 0x42b254fc3251852 0x2a7c07c88b9008e 0x23447d987ed03a6 0x1f5c3e987110f5e) (w 0x3b4c444889b18d2 0x29bc00288931016 0x17c40ef803d0fe6 0x16c1a1903694df)) (q (w 0x4443b7822517ce 0x72c7db82551792 0x1fcc1928c710f7e 0x23cc3f9814b0086) (w 0x206c3f98325001e 0xb7a1a1c04314de 0x78c44442a7854e 0x2b6c355868b008e))) (q (q (w 0x3d7c4428893089e 0xb0416182e503da 0x3ecc345476f85be 0x14f42bf84991112) (w 0x221444985f10ede 0x222c44d81d10a56 0x1ebc74887ed1536 0x1cc436e87111316)) (q (w 0x1dbe3eb87cb0fa6 0x1dbc3dfcc691135 0x124424b8ce08edf 0x133c7e08f1294df) (w 0x29bc2bf853d12ae 0x22144498f8f03d6 0x1f2c4c58961072e 0x3a443f687d10f22))))) (q (q (q (q (w 0x29be63487d70e62 0x17340f184991a1d 0x1cc474887ed14de 0x226c63487d7038e) (w 0x131444584a5095a 0x41407e89d7097e 0x223c295876f01f2 0xd0c3f9803d0086)) (q (w 0x49c5018d948edf 0xb2418f8e750a56 0x1fcc021876f000a 0xc7c459476f807a) (w 0x1fac1c148b38592 0xae4398831914df 0x1f5c60d88ef17de 0x19b458882f70f8e))) (q (q (w 0x22cc32c8da10ebe 0x223c2f8800d1136 0x10c18f82c9175a 0x1dbc334803d0fe6) (w 0x1f1e157868a8573 0xabc3458a9b1115 0x1cc436e87110706 0x22ce08188851126)) (q (w 0x1efe45987d70f7d 0x10141e683a31efd 0x4d40b380690806 0x1264856888b1812) (w 0x2a6c0e686dd0e22 0x2bd43eb87eb055e 0x173444d865918d2 0x17c408187bf1112)))) (q (q (q (w 0x224c442888f1056 0xd0c01e87f30086 0xae615c80050ede 0x3a4c7ca8eaf0c0d) (w 0x3e540c8888b0d2a 0x1fcc02182b90362 0x3e466342b9807a 0x1dbe5dd88a88687)) (q (w 0x1efe29b82611ba2 0x2eec3b782d10b71 0x20ce64f88328b73 0x17a463487250ee1) (w 0x1c444b4838306fa 0x20cc3a587430e62 0x17c42208483168a 0x1dc2392cc730a06))) (q (q (w 0xe0c1be8c69128a 0x1d2c3a1873112d2 0x28740b348a98be2 0x4c416180fd1167) (w 0x1c940f588a91066 0x140c2f884410906 0x4254470472598e6 0x1ebc3c489450c5a)) (q (w 0x1b5436c86dd12d2 0x342451287509067 0xe0a0b2c0fd02ca 0x1e2439887110f8e) (w 0x11040b4894111c2 0x28847af44418be2 0x59422086d51066 0x31cc6e485030e4a)))))))) (q (q (q (q (q (q (q (w 0x120c00088990be2 0x223c40588891116 0xf40218893110a 0x1fcc18f8005064a) (w 0x2bcc3b88af48883 0xb7c7af86330582 0x270c47047258be2 0x251484b47718d5a)) (q (w 0x1ca43eb88e10706 0x1c3c51087111386 0x434c8dfe8f8f 0xae401e880b1116) (w 0x1fcc18f8005064a 0x1ab447044418882 0x1efe25587be9067 0x1fcc192803d1015))) (q (q (w 0xd8419d875e9153 0x50485d8b3f1ba2 0x137c67e8cf90a7a 0x226c08188b714e6) (w 0xc7c002803d1056 0x22a422087bf0956 0x37bc415433b8fe6 0x364c08a88890f7f)) (q (w 0x275c6e884bd0ede 0x2ca2454c4ab001e 0x1f546ff88a91386 0x226432c85f10cda) (w 0xcec34c888f1136 0x1fcc01e80430882 0x57c67e433b8572 0x5060a084de8883)))) (q (q (q (w 0x1dbc13182251475 0x89425985b8844b 0x33f42998010844b 0x194c11284ab1ba2) (w 0xae43f98bb71a5a 0x8963f9815f0676 0x226c2b5896b18d1 0x12ce44c8483165a)) (q (w 0x223c5d681911112 0x10c19d82251116 0x25a45604043807a 0x2742112c5f10f1e) (w 0x10c446433b8c86 0x41aa01ec03d0572 0x3742021c0910392 0x151474a40918b36))) (q (q (w 0x16e65eb877a8573 0x167c15180591c69 0x163c01e82ff1722 0x1dbe81188028547) (w 0xfc23f9c531171d 0x329c2e68df50752 0xcfc2798c5687e3 0x170c4318467097e)) (q (w 0x20404682350ef6 0x31fc25583d107e2 0x6f21f8c5cd0ca6 0x148c279851b03aa) (w 0x154c0ea81b6837b 0x12fc72584ff16c2 0x63e257818f037a 0x39c62b84670381))))) (q (q (q (q (w 0x12fc72583a316c2 0x26aa073c4af097a 0x39c28085f10566 0x170c31e80c3031e) (w 0x3cc864892f0b82 0x234040877b046a 0x24c4018f3b06c2 0x245404c894b104e)) (q (w 0x1ef400285bb07e2 0x30e01e85cd0ca6 0x14040b386db13b1 0xfdc26084bd01f2) (w 0x2343bd84af0186 0x209c09b80690102 0x245404c894b007a 0x142e685bb07e2))) (q (q (w 0x146c62b40c38f7a 0x37fc1e6869913b6 0x1ef41f889150132 0x39e25785cd0b76) (w 0x100c0c7c5770d31 0x2646ff80e7036f 0x17342dd83f1122a 0x1012073c0c30f7a)) (q (w 0xf5413183a9031e 0x2646ff80e7036e 0x16ec3de83f1122a 0x1a62073c0c30b9a) (w 0xea41bd84051ef6 0x2646ff83d504c6 0x16ec3de83f1122a 0x63e07380c30b9a)))) (q (q (q (w 0x87c1248dd70b85 0x100c20083a904c6 0x30c2e680f3031e 0x6de6578382831f) (w 0x28844b28729060e 0x392c422899d0e0e 0x4dc06180e7031e 0x209c15f83f1122a)) (q (w 0xf43de85bb000a 0x30e44d85cd01e6 0xcba073c2cd0681 0x63e77a84c50252) (w 0x9220dec3371411 0x4dc15689150282 0x5a41c18069025a 0x288436d872902de))) (q (q (w 0xf40798e0f0e1e 0x16ec41387bd000a 0x3e425c889b0b9e 0xc2c32641419246) (w 0x5044eb89150f7a 0x16e20a0c5cf0b76 0x37240b241d5806e 0x1c15686c5169e)) (q (w 0x4dc6e2894305fe 0x1c38b810a8617 0x4dc6e28a2505fe 0x5060a0889a8683) (w 0xfc61958e97097d 0x1b121a5c53f0695 0x1ef444d44ff826e 0xa5c7e889148b73)))))) (q (q (q (q (q (w 0x209c16f870f0db6 0x3e444d85cf0b76 0x1415f814110fe 0x187214bc03d0b72) (w 0x7342bf88070ab2 0x1e1440146c59682 0x209c09b90510d8a 0x24142e785bb03aa)) (q (w 0x245401e82bf0186 0x12bc32184a513ae 0x16e400284bf095a 0x50644d8141052e) (w 0x75628d887d19c5 0xa5e1eb855d1c41 0x75434c852119c6 0x50425b80c30976))) (q (q (w 0x17c452c867083ab 0x1404c82bf1296 0xf42e785bb0f7a 0x245444d81410a02) (w 0x1dba0eac92f03aa 0x16ec11a882701aa 0x18745c8846b1136 0x95413d8d311746)) (q (w 0x169c33c84fb0c12 0x163c2e386e5179a 0x30c48280f303aa 0x226a0eac1410872) (w 0x75421cc64d0b9e 0x30ac7b98e0483ab 0x17ec32d87510e3e 0x1c338866f0bfa)))) (q (q (q (w 0x209a235c2bf05fe 0x14ac2dd88450206 0x13ee33486991136 0x21140818a37104d) (w 0x50427d894b0a6e 0x120a0c64b03aa 0x226a0a0c1410b72 0x50621c81411c3a)) (q (w 0x1f1423585630e11 0x7ac4b4872f0f12 0x1b5436d86dd03da 0x924034816d1762) (w 0xc1c1b383630412 0x252c1a0830b1df6 0x7560028099057e 0x47c7268cf90ef5))) (q (q (w 0x2672185c4ab0222 0xafc2b387890e22 0x3408a8005108a 0x15bc4918c070ef6) (w 0x21fc01e88b50a7a 0x10e40798a990186 0xc2c4138db70a02 0x159a1a0c14116fa)) (q (w 0x248c299894b0f9a 0x14f4279856f18ae 0x14042558cfd14e6 0x11ac096887888d7) (w 0x140928845007a 0xc2c41383410252 0x5046db8b7d01f2 0xcc444d430b8872))))) (q (q (q (q (w 0x3f441a0c8270663 0x3e433887d70dba 0xf425e84c10a02 0x252c2f8830b122a) (w 0x2a6449784390d2a 0x1221cc0f30282 0x245444d87bd12b2 0xf419888270616)) (q (w 0x173c36285be88d7 0x226c4018079043e 0x3e409290230726 0x11ac422852b098a) (w 0x12bc2568331104e 0x241443f84390c86 0x752198c1410186 0xbfc00385cf0f7a))) (q (q (w 0x50454c892f1286 0x4dc512816301e6 0x248c0618905007a 0x226c18589150662) (w 0x166c35c40c38682 0x1c0c47041418022 0xb74633838304d6 0x28844b489c30e4e)) (q (w 0x75638a871b12ca 0x238438183670415 0x3292105c2ff000e 0x1b5436d89690e5e) (w 0x270c1b1820a8663 0x1c3978f490702 0xd8c162434185fe 0xd061a0837c858b)))) (q (q (q (w 0x5f21c0c50d114d 0xacc29c443991aa 0x4ec1de84d288d7 0x2bac0158ec6877b) (w 0xbfc0038b6b1c0a 0x17dc57044fb857e 0x140c32d85648a73 0x16e612184028acb)) (q (w 0x87c2fdc4010b86 0x1ae60f183d50102 0xb7416f813b0279 0x1c7438887671a6e) (w 0x2d0c6ba87e50fbe 0x9840928262827b 0x3fc09f46c59bf2 0x1445b58aeb0056))) (q (q (w 0x1b144028a7f1c0a 0xafc17f800719f6 0xf41b488170956 0x1b9667d86c4827f) (w 0x26440b813f0615 0x158435a413f800a 0xca42e7832d027e 0x16fc3058e16827f)) (q (w 0x29e43e582091316 0x2252185c65915ba 0x19b4703838d0bee 0x1f5c3f2875718d2) (w 0x1c2d684a51986 0xda432c82bf05fe 0x1edc2658d36871b 0x1f5c3e585890e3a))))))) (q (q (q (q (q (q (w 0x140456e830b156a 0x196415f838d097e 0x141b48afd01f2 0xcfc28d8e78871b) (w 0x205c255887d13ae 0xda457e80f9071a 0x193434a82330186 0x207c002813f1032)) (q (w 0x173c01e832d0652 0x2bec4be413f9c3a 0x132e52b8670871b 0x34da2dfc36915f9) (w 0x14f409686931546 0x173e1b484db09be 0x1ea4384c98b1c2d 0x1c5e4ad86250c5e))) (q (q (w 0x373a3abc60b0b9d 0x170a169c66505a6 0x199601e83d10eae 0x307c70c8beb065d) (w 0x1a547ca85290eba 0x202a3abc03d05fe 0xda40614785827e 0x4fc44647b7807a)) (q (w 0x14a464485868f8b 0x2dc41fc8e5e8f9b 0x2bca1fcc0050656 0x223c403c6590be2) (w 0x84c1198bcd10c7 0x4fc3c287b70f8a 0x2e640e7803a90ff 0x163c2e38e190b4e)))) (q (q (q (w 0x31a42f78501111e 0xcac32c866d0cde 0x3eac06f48958466 0x262c69b8acd05ba) (w 0x1f5c3e5871d0e22 0xafc57e80f9112a 0x196443f832b000a 0xf417f80070b5a)) (q (w 0x1edc3e282130466 0x37e061813f0f0a 0x374408888b1071d 0x84e25589d71b6e) (w 0x373a195cb190009 0x53463747c585aa 0xe3a44ac3d710ff 0x214416d82ab09f2))) (q (q (w 0x12ac6db89d7217e 0x163c09f803d05fe 0x12b45ad48518b8e 0x25fc2ca82249153) (w 0x223a112c9690be2 0x2f5c5fd4595827e 0x1dc6bc8438916f 0x48400244398392)) (q (w 0x1c44286827e91ab 0x38645578af284ff 0x30c34c83690cb2 0x19a401e813f0ac2) (w 0xcec6f548ef81be 0x2cb219dc03d05fe 0x7243f58bf310fe 0x37c061836920a6))))) (q (q (q (q (w 0x163c268860b0f0a 0x171c231803d05fe 0x2422268c13f111e 0x36ac4968191112a) (w 0x37c477813f09a2 0x14cc10944d18f0a 0x24b465181911212 0x1e144778119027e)) (q (w 0x10fc7a3487f89a2 0xaac28c84ab0cf2 0x46406f856110a2 0x1e1470c85c70b1e) (w 0x1812428c87f09a2 0x3bbc005801716e2 0x4fc01e82ff10a2 0x171c2c784d10f0a))) (q (q (w 0x2dc452444d190fe 0x3de2302c5c70b1e 0x2b2434c48519a96 0x3864151846310a2) (w 0x158409f858f1b56 0x223c2e688ef01be 0x13443c285cd16e2 0x352c55442a3827e)) (q (w 0x4fc5b88413074e 0x171c2c782a30f0a 0x97c3e244d18b2a 0xbfc331861d095a) (w 0x2dc434c8417007a 0x36ac3c285611c32 0x1344777801301be 0x105c2ca858f0b8e)))) (q (q (q (w 0xf417f813f0546 0x181433c821289a3 0x36ac15184170232 0x134470c813f01be) (w 0x386434c85950f0a 0xa8e06f85610b2a 0x134609f88ef1131 0x2d54290889519c1)) (q (w 0x164c08c8b7d0426 0x98a109c4d10546 0x47c2cac1111162 0x222a109c2130956) (w 0x134410986058322 0x1e141518593027e 0x5c22e8d968427 0x78c32183a30942))) (q (q (w 0x38ac739811b1152 0x84c2e680df0a6e 0xccc22744d18f0a 0x1c9c028898b0d56) (w 0x38140f681eb01fe 0x2dac59f837d14fe 0x224c268882b00a3 0xda409f82ff000e)) (q (w 0x1401e82bf0186 0x84c2e6878516e2 0x30c06f85450546 0x37c0b9888a81bf) (w 0x1734329813f0f0a 0x23bc09f88990426 0x3fe6308b5e81bf 0x5a09fc55718fd)))))) (q (q (q (q (q (w 0x15d414c82631812 0x265c4ed856f0ae2 0x100c2bd837682e7 0x18402c822300ba) (w 0x1cc4537421387aa 0x1264151ce170fca 0x1c2436943778cb2 0x4dc445444f8cb2)) (q (w 0x100c034844f02ce 0x84c2e1860b06ee 0x5c28d84bf01f2 0x5cc4ed82ff07aa) (w 0x6c406187bd027e 0x142e68dff1f2a 0x6a09fc03d01be 0x4fc13182990a36))) (q (q (w 0x4fe002899713b6 0x170c23680bd044d 0x5ce32c8e60817b 0x15bc05e82138c16) (w 0xbfc13180970532 0x1ef406f8163007a 0x30c7ca81b11bfe 0xf342e6848d0806)) (q (w 0x16410985c2812f 0x12341e68403012e 0x3e540d88997027e 0x1401e85cd0186) (w 0x1284094839280b3 0x12bc32185cd116e 0x123473e8ed4812f 0xf3400840bd8926)))) (q (q (q (w 0x25c1c9859f0a4e 0x12b425780bd116e 0xbfc00780590c86 0x173400287bd007a) (w 0x44299869880b3 0xbfc1c9859f079a 0x190c6ff87bd007a 0x25e00784af095a)) (q (w 0x4fe1ea8bd70801 0x25a1bbc0110839 0x173432184b7027e 0x13040078a0e812f) (w 0x10760078390827f 0x4b401e8f210185 0x39ec44687bd1116 0xe8c20e801b09ee))) (q (q (w 0xf341e883d5027e 0x25c4cb87bd076a 0xf363de888c827f 0x1ef444581570675) (w 0x11b61b489ee889f 0xf406f81370186 0x179c19a44d18a02 0xf34268844e866b)) (q (w 0xf419a80c2889f 0xcd62e6850101be 0x13cc2e185b91be9 0xcec63f8e2900ae) (w 0x265c3de888b0ebe 0x4fc04b83350b9a 0x22340028059089e 0x25e02c80050f7a))))) (q (q (q (q (w 0x4fe02b80610bf5 0x16f20c7c3a9031d 0x131432184ad0486 0x179c0614243897e) (w 0x37c01e8fd10da6 0x222c2558a26866b 0x1ef412180f9066a 0xcd4445444f8b9a)) (q (w 0x15c07c833b0f7a 0x1ef422784030942 0x167a19ac3cd0b9a 0x63c14c8335072a) (w 0xbfc3de85cd0ca6 0xf5420e4335807a 0x25c14c818f066a 0xbfc2e6865300b2))) (q (q (w 0x16600287bd007a 0x223406190ab1115 0xed41318c4b0956 0xa643de80df007a) (w 0x2224259888e812f 0x34443258987111a 0x190c2558edb1d2e 0xbfc62581291406)) (q (w 0x98c04b87bd007a 0x4dc4c840978532 0x22344458c3d165a 0x37c17f84a50956) (w 0x63e01e80c30f7a 0x18402e855f0381 0xd1430e85c51c52 0x2e5c333825f0692)))) (q (q (q (w 0xecc324840f0826 0x337425e82e905e2 0x171c04b800b031e 0x1efc44742f18ca2) (w 0x223419ac8991112 0x1ef430283348677 0x36521a2c5c7066b 0x22321a4ccdd0c8e)) (q (w 0x49c1a2c7bd068a 0xbc43258c070692 0x171c04b800b0f7a 0x49c67d834485e3) (w 0x2c178864319ba 0x3cca178c5c7012e 0xb145128dc51e56 0x224c44488990fda))) (q (q (w 0x35409b82ff000e 0xbec101827504d2 0x107c111805d069a 0xecc21e85c117ae) (w 0x131412186470c86 0x64419a812719ba 0x37c01e83cd1116 0x25c00580150f7a)) (q (w 0x80e04b8c0705e2 0x373c2d386730d31 0x193425f82e905e6 0x168a121c58f0ca6) (w 0x2a6213ac6470972 0x1a1a174c4c505e6 0x99c34c834f04ea 0x191c17484b903fa))))))))) (q (q (q (q (q (q (q (q (w 0x2e4411182430c7e 0x194c32682030b1e 0x5604b801505e2 0xf743de83351119) (w 0x12fc0938097002a 0x171c1214015831e 0x352200ac18f002a 0x12b412a84bf05e6)) (q (w 0xf6c03282ab0b3a 0x3c14c858f01e2 0x171c7588bcd05d2 0x25c1098fae812f) (w 0x171c75882330186 0x25e00a8561007a 0x25c01e836910c5 0x37c0b187570466))) (q (q (w 0x30c00a85610f7a 0x3a5a00ac00500b2 0x25e62581291406 0x30c28086d10079) (w 0x63e2b085290466 0x3640698279015d 0x34e00b8c6a815f 0x2bc4094855d11b9)) (q (w 0x14cc33e888b01a6 0x63c34c81910a42 0x19445e6800d0f7a 0x222a0fec653001e) (w 0x1a640fe81910956 0x16400a818f0f7a 0x7f60028651179a 0x14cc445829701a5)))) (q (q (q (w 0x3419d81910a42 0x373a101c7bd031e 0x366c2d384b705ce 0x171c2c786750cf2) (w 0x63c1018e190d32 0x1402c801503fa 0x223409b846c83fb 0xa5c06f803d1116)) (q (w 0x349c00680d30186 0x7f429b85230a6a 0x1ef400a8501031e 0x34a00ac059000a) (w 0x7440ec40598036 0x2f041a3805881a7 0x358a069c1d101a6 0x28c24e418f892e))) (q (q (w 0x6960058ddf034a 0xc120ecc61301d9 0xda431c86311822 0x80e699901483fb) (w 0xdda109c1270009 0x14146e04223802e 0x1cc464c42438a7e 0xb9e664856684f3)) (q (w 0x300a174c4f300b1 0x89a178c28d052a 0x186c5c8822d20ca 0xb5c01e82ff08c6) (w 0x198c6e74227802a 0x180465b422d895a 0x8b616a822d0a32 0x2792169c4af05a5))))) (q (q (q (q (w 0xcd603786d71642 0x34dc61a81331d9d 0xcd608283348677 0xbc61788a510675) (w 0xf415f8a7f0185 0x4334328433b802a 0x58c01e82ff0c9a 0xd1600a82d701be)) (q (w 0x3e41a3c36915d5 0xf415f84c50693 0x286a1a6c0c3002a 0x34e46fb863f0692) (w 0x5401e82bf069a 0xd262c980c30a6e 0x190c2558fbb1115 0xb5c000800b1ba2))) (q (q (w 0xd3606f8163002a 0x2bac09781051d9d 0xbfc00383691c0a 0x2b3c145834f857e) (w 0xd341318349008e 0x37c00a803d0b5a 0x30c29b8261001e 0x3d521a4c33b0412)) (q (w 0x100c2e18d31053a 0xcbc131808107aa 0xd242e68bad1bca 0xf417f833b0412) (w 0x5416b80df02c6 0xa762c9853704c2 0xcee290853300b1 0xd2641b836917a9)))) (q (q (q (w 0x1c19a82f115ed 0xbc61b482bf05fe 0x10042c4861f154d 0x8d4649878d1402) (w 0x14f4305897b0412 0x173c0968665065e 0x359c2e68bad18fe 0x2f54178883518be)) (q (w 0xafc17f85ad06d2 0xa7406183490956 0x540b182d70002 0x20e211ac03d01be) (w 0x12ac1b48bd50dca 0xd1434a82810186 0x37c0b1803d046a 0xaaa11ac01505ae))) (q (q (w 0x36dc3dc829d83e6 0xcbc19d83c90b96 0x163c2e38bcd05b6 0x1a5414089170956) (w 0x58c01e82ff068a 0x3c00a82d701be 0xda45ea80148503 0x259a178c0df007a)) (q (w 0x1b1407c8cf9025a 0x12ac178883b1bf2 0x5416b80011212 0xf41b480df02c6) (w 0x37d465b43358186 0x2b246f082270d52 0xb5c00090c9074e 0x163c06f8163002a)))))) (q (q (q (q (q (w 0x89e6d98bcd0b8e 0xf8412f80130459 0x4e2c7852d0c3a 0x99c10f82d30f0d) (w 0xbfc009861b20be 0x5416b8001007a 0x163c00780df02c6 0x89c2e58db30b8e)) (q (w 0x98c14e8db68027 0x12ac16d83c90676 0x36ac19785cb0026 0xcd42c785c7179a) (w 0x58c01e82ff0502 0x3c00a82d701be 0x132c4ce4013846a 0x244c48488370be2))) (q (q (w 0x37fc0098698844f 0x36dc2198db0845b 0x304469b42358746 0x402c30e42818cb2) (w 0x20420b851f0b86 0x78c35c83d5043e 0x20ea14ec52b1a36 0x27c431587151e7a)) (q (w 0x2bf441b80f91c4a 0xda45ea82d7053a 0x8b40d885cd0186 0xf406f80150026) (w 0xf417f8bad065e 0x5416b80df02c6 0x12ac6868058853b 0xa741168b95046a)))) (q (q (q (w 0x8d62498058845b 0x2436f833914b5 0x65c09781330042 0x1ba40b78169149a) (w 0x2674286870f0db6 0xf415f82ff000e 0x2606f80150206 0x146c29382ab19c1)) (q (w 0x38845398d5f1a8e 0x12ac43e800f045a 0x2434084429d8aae 0x30c00a803d053a) (w 0x246c08480c285a7 0x8cc00a803d05a6 0x244a542d38026 0x2616982f10026))) (q (q (w 0x24625582970121 0x337408a8cfb0ef1 0x2442558013045a 0x210c2b080131a4e) (w 0x14d400d42978026 0xb4e13181f31c96 0x3e5c28c843f1b6d 0xb4c00e81f30556)) (q (w 0x12ac2e582db001e 0x2a5c1e485c70b1e 0xb5c0b182ff0b8e 0x2406f803d002a) (w 0x1e4c3eb8ac0803b 0x7ce16e870d0e22 0x24433885f11075 0x25a44eb8cdd0a02))))) (q (q (q (q (w 0xdf4575872901f2 0xafc00e84ab0f6e 0x2414b822d007a 0x1f64707401d802a) (w 0x337429e80f913be 0xf42558091116a 0x30c32c8015045a 0x20e4009823310ca)) (q (w 0xf241c7422d853a 0x194c6db8e4b065e 0x30c18585010122 0x58c17f88651072) (w 0x37c01e82bf05ae 0x163c00a80130466 0x7414e822d0b8e 0xda457940098012))) (q (q (w 0xa54099834e803b 0x5cc57b83691c0a 0x542d68091857e 0x4c48980c3007a) (w 0x383a004c00901be 0x3942009c66d14ae 0x34240b641738e62 0x30c1b48e04845b)) (q (w 0x2409b8015057e 0x2a4a004c03d01be 0x3b0471282810c3e 0x239a00ac659026e) (w 0x141c287803d805e 0x384c72c8c870b32 0x3b3447c8b030b16 0x25a43c788fd119e)))) (q (q (q (w 0x2e343ef879d0fba 0x2447d89050cb2 0x20fc47d40c38a7a 0xa0648280df8012) (w 0x175414089a10009 0x22ec63488f90503 0x2e343ee89690186 0x2447d89050cb2)) (q (w 0xca400240c38a7a 0x141c224803c852b 0x384c62a8c870b32 0x233c47c8b030b16) (w 0xa0445d403d91fa 0x418420f803d1d9a 0x30c47a85510aaa 0x1e3c4b4879d0f5e))) (q (q (w 0x2e343ee87df0fc2 0x23ec48288350cb2 0x26f201ec53d0012 0x14041d38db90c86) (w 0x25a4336866f0bde 0x233432c8b8d0fba 0x30e0048ecd1186 0x176474c8c691181)) (q (w 0x200a140c5d9047a 0xe5c20280931d22 0x39c42f88571190e 0x2449c88cd125e) (w 0x3a6446142978bb2 0x262c3c8829716ba 0x1f5c3e587d10e62 0x30e06185d90502))))))) (q (q (q (q (q (q (w 0x2429e81b1007a 0xa5e4c68c688503 0x2f54705429d96ba 0x2441f8369107a) (w 0xf441881b1000a 0x100a169c2810362 0xa6443b80811422 0x15c42b780f31e2a)) (q (w 0xb6e2ec832913c2 0x200c4ce89cb1d21 0xbc604a8093104e 0xe8c230855300b1) (w 0x3dea185c4050806 0xafc178830b0aa6 0x21142ec82db000a 0xa040d8803d05a6))) (q (q (w 0xa064188004807b 0x3b72169c5571211 0x30a16dc055051a 0x30e0d8853d0012) (w 0x3b343ee8f3d11f1 0x23ec48288bb16ba 0x6c4061853d0012 0x36fc6a08a3e8187)) (q (w 0x1e3c1b485f118fa 0xb7a178cb5d0fba 0x1f44388879114d2 0x126483d430b8fae) (w 0xacc124880300ba 0x3cd202ec081055a 0xcd6313862d0846 0x1eac3888e1f0449)))) (q (q (q (w 0x196c02e83350f6a 0xc2c3368671128a 0x7a40f5852b03c6 0x17c45ba89390472) (w 0x176417f80070012 0x3cc838405d857e 0x17449789550ade 0x14f40d880c30502)) (q (w 0x3e4515430b807a 0x20fc1b48afd124a 0x24140805d0616 0x30c01e81b10a7a) (w 0x194c11f8baa80bb 0xe4c72a825f016a 0x22a404b8fef1d2e 0x221c2958127187e))) (q (q (w 0x143fb81d10652 0xf4007883f12f2 0x2d743f287310186 0x174482800911f6) (w 0x23d201ec53d0362 0x1f9438e8e250aae 0x205400283690d26 0xc8c19683291176)) (q (w 0x23ec482860d183e 0x17601e853d0012 0x2d61b490731c49 0xf434a8cd300b9) (w 0x1cec1358f12807b 0x32347808dbf0c4e 0x112c4c587910f5e 0x266c3e587d10fa6))))) (q (q (q (q (w 0x18346ab858b1c26 0x6c202ec6590be2 0xcb42298c1f107e 0x22ec482800911f6) (w 0x37c00240c39d9a 0x241419188bb0652 0x2594393897881bf 0x395447a87f71c4a)) (q (w 0x14a428e857d1abe 0x1406f82330d2a 0x158419183291176 0x37e482885d007a) (w 0x23ec140c60d1cc1 0x307c0d886590012 0x3512185c90501be 0x28fc02b87dd055a))) (q (q (w 0x86c1b083151e02 0x23e458187750b1a 0x22ec7668b7f0592 0x2447d88870616) (w 0x37c60f81b1120a 0x1c4416c81d68617 0x7b413582af0eaa 0xf0c26487d70fa2)) (q (w 0xa745e1823903ca 0x23e42c58d5714f6 0x233c00a88bb1d9a 0x2447d860d11fa) (w 0x2a6c45d40158cb2 0x1400a883f11ea 0x6c400488fb0616 0x5648280df183e)))) (q (q (q (w 0xac44c588c71db9 0x79402a87cb055e 0x20fc53d866d176a 0x23e458186590c1a) (w 0xcb422980c30292 0x23ec4828015102a 0x256a00ac00911fa 0x1da4200846f072e)) (q (w 0x355412340c3812a 0x162c17884c90a92 0x39641b78bf90412 0x1ebc3ee878f1aae) (w 0x19643068e170fc2 0x205c41f80050652 0xed471080c3101e 0x17642c585f114f6))) (q (q (w 0x30e3068c1d03be 0x382c0618c451035 0x30e01e80150012 0x145d0883f2069) (w 0x382c00a80c31062 0x2d4c73c40c38012 0x14a428e8171175e 0x158406182330d2a)) (q (w 0x30e00a85d9007a 0x2ecc032857b0ed1 0x2d8c079824b2032 0x25419685d90012) (w 0x162c66c40dfa05e 0x30c06f882682e3 0x146c1bd40c3802a 0x17642028f7b01bf)))))) (q (q (q (q (q (w 0x6dc2da4247802a 0x1e5c3c68731146a 0x6de2c585f1190e 0x6dc119869513c5) (w 0x17642b08403076a 0x6de07980091272 0x321a135c6950a39 0x9ac0d885f1140a)) (q (w 0x12647bd88030566 0xbc6004893908de 0xc2e6af851b1871 0xe9c49782f1036d) (w 0x5401e8247072e 0xca408b8872836f 0xbc62958e4a848f 0x4b409b8a731229))) (q (q (w 0xbc442281031166 0x3cc1238005057e 0x1a404680810ef6 0x54061803d036e) (w 0x6de00a85d9047a 0x8f6492883f1181 0xc2a19ac36904ad 0x12ac71089db001e)) (q (w 0x18ac1d58a128617 0x176400488c31d0a 0x2f5441b4339983a 0x1c7419c83691c4a) (w 0xc2c0b1884d0fae 0xed4246852b0cd2 0x149c28d805908ca 0x6dc01e80c3000a)))) (q (q (q (w 0xaec1264339802a 0x2fbc13e80af0456 0x13046e9824707ee 0xca478a8a0f082a) (w 0x30742ec80090672 0x1234295800f0cd2 0x1642328015079e 0x1932057c5270a36)) (q (w 0x542ec80af0af2 0x8ae74887f0815f 0x8ac15f8e25044d 0x2b743eb87310e3a) (w 0x364446042278cd2 0xca416686d11186 0x12ec20a8227000a 0x305c68b80930102))) (q (q (w 0x1764004840307f6 0x89e280800f183a 0x12bc25b879904c5 0x123411383cf015e) (w 0x14ac293851b00b2 0x176418581b70186 0xd1a057c03d002a 0xacc0f24227857e)) (q (w 0x8f411388c30fe2 0x1425f8db901f2 0x2041318299095e 0x412a11ec08d0126) (w 0x79457982478786 0x23045728e85176a 0xaee46286590cd2 0x36e420284af0179))))) (q (q (q (q (w 0x22f2194c3a70a3e 0xdf215dc8c30576 0x19641404339948e 0xa045e189248503) (w 0x19641be872912d2 0xca400482bb06d2 0xc2c60e8009047a 0x6dc057800f0bb2)) (q (w 0x162057c03d002a 0x14a41358baf16a6 0x158405782330d2a 0x256a00ac015007a) (w 0x2304572860d0b16 0x11f455b403d9186 0x17c45b6899b0f96 0x2be32c858b0c1a))) (q (q (w 0x14242b18d3d0e69 0x162c5ae85ed015e 0x2be30685f10cb2 0xac42fa81eb1771) (w 0x40040058a40836f 0x24260808b16e2 0x8f673683a70ba6 0x13cc27b8c990381)) (q (w 0x17c51080170e52 0xb7c219845900c6 0xafc62d84050802 0x22e44fb812100fe) (w 0xe9c441823d01f2 0x131c42485d30f66 0xc541ba82288243 0x36743af82d10626)))) (q (q (q (w 0xa0629b8de48383 0x198c2908041097d 0xaee0a6880a8083 0xb463f287a31e59) (w 0x12f2185cdd10ebd 0x104c85943458556 0x17c42fb83a0868f 0x2bc4c68e12869b)) (q (w 0xd1e2908346815f 0x344a1a7c2ab1b6d 0x12f445c843307a6 0xdbe1d184ab09fa) (w 0x3e44fb8fd11015 0xdee08d8a6a86ef 0x121cac1251a9d 0x55c27043ab984a))) (q (q (w 0xf361e58e108793 0x16621edc4671b01 0x3ce21fbc5f51fce 0x29c4c180d100b6) (w 0x33fc26c441784ca 0x28c64b8d59075e 0x217a1d7c1c50b36 0x3944105871f0a12)) (q (w 0x1b6c36e872f0f12 0x1d9c450420b86c6 0x22141dd84830216 0x4dc7f88dc51126) (w 0xac435b8e508217 0x2b842848a090e3e 0x10761b383631e0a 0x107461684891eb5)))))))) (q (q (q (q (q (w 0x5b40118f110216 0x3fc4105816901f2 0x4dc44288931b8a 0x42fc6be410b911a) (w 0x12bc32183fb080a 0x18d2105c3a7097a 0x1974234441d8776 0x7860f080048893)) (q (w 0x38402480210d75 0x29340cb816902de 0x273a225c6dd0dd6 0x143444489d90906) (w 0xf64415836f0a7a 0x15844fb88b90236 0x12ac19f80f90826 0xabc0eb436f9132))) (q (q (w 0x1cc438883831726 0x33dc3c4806f00d6 0x386c241853d0ad6 0x2444988851112) (w 0x296c4c589f4889f 0x19c4391865b0f96 0x188c31082531412 0xdf41c18337055e)) (q (w 0x14f42b4847510be 0x1b1c050801f11ba 0xe0c19b82af0e02 0x1ac4394837d1d22) (w 0x1ba44e18a4d032e 0x14d44ec885f1056 0x113c1d18db70a02 0x103c4248893110a)))) (q (q (q (w 0x12ac19f80f9083e 0xd842c68c3c8143 0x2d7444d425386fa 0x14f412987271316) (w 0x140948da111ba 0xcfc1b7880b0142 0x224444c88490956 0x2cb467940a18012)) (q (w 0x33ca129c72f1386 0xcc450487890a86 0xd8c1bb82430dba 0xa3c2c68883026e) (w 0x94c1be838306c2 0x3684405882b0a1a 0x224c44289f7024e 0x2be2129c0051116))) (q (q (w 0x33cc2b5882b14d6 0x220a198c41f04a6 0xdbe096813711da 0x1b744b08e311101) (w 0x224c19887890efa 0x107c129836f1b8a 0x222c0048891000a 0xcc60508899165a)) (q (w 0x26cc1c184390fd5 0x94c00283311016 0xcc644c841f0142 0x36944418b431135) (w 0x131429a8b7317de 0x2ef45938b711b1e 0x202c4d99041179e 0x94c002888b0012))))) (q (q (q (w 0x262c44c841f0142 0x19ba1bbc3310e4e 0x143407d83890f16 0x371420f88931056) (w 0x222c44c80091122 0x303c6b2444f8142 0x113c5358889144a 0x37140b4816d0046)) (q (w 0x25a45a5837706de 0x1c9c394872b12c2 0x221400282530662 0x222c20f88991126) (w 0xcc600488910142 0x1d443378d090191 0x221451284d30f16 0x303c1dd841f1126))) (w 0x193 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76473081297118850762317849),(2,1474612),(3,1491011),(4,2040039),(6,125357748822163),(7,163),(8,119860593524869),(9,4612235516959246426132),(10,136904298537032),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,572025880340955191),(17,153933305790469),(22,262470492037476336092465086485),(24,7674566190327676313649),(26,828761847507263621),(28,436899747497435206),(29,623988277361495025147052269716),(30,569521333558179829024354238518),(32,76472749431397802812129414),(33,1121506820416020625),(34,9298190447976543060101),(37,67103315912816914985099409),(38,812187196989031197201966637124),(40,21103644618595826687070105952500203549),(44,14631420108),(46,314474552821523216905643147336),(59,101165338599559),(65,563009331210412054),(67,62871559003804252255699089),(69,7785431311701242953865),(72,4686036000754431860761),(75,120958628569221),(76,1139537711398584407),(77,1445725305884565583),(79,1139537711398125655),(80,9298280527668087947361),(85,21475876919),(86,423386198627786759),(87,21104029996760417836185828104715436098),(88,139103120875677),(90,38387195225429857884610585),(92,4543789646985221830500938738106503),(94,68010121084113462272213138),(97,1121520013615366168),(100,4237607128063641387027830332331301928750489622),(105,9445746396616157536401),(107,7674638256168252833927),(111,15101288644),(115,103366241058963),(116,3579091739247999762454),(118,4685968444013859700798),(120,70126147164347283568476294),(121,1351806),(122,4501446951832146821140),(123,118209647976595),(127,314470321249072618537153339414),(132,4686036002953455116317),(133,554647917096424114602136494105),(137,4686036001307006410800),(140,1335320),(144,9187509983534218682455),(145,8449437547608159789189),(158,21104029974474776529288369846882811928),(159,70126220915305778919956615),(160,981897979001733253),(164,1121520014622662780),(167,824242854582845526),(178,144295842289559089481199881114190740627465),(184,563006585048891460),(185,238071380262967),(187,9335183030162929844424),(189,8117472705028484702356),(197,4239536171769933726358021562695837),(198,1126023616599310493),(199,8302034753246612136081),(200,1139536063473451095),(205,140752589643936),(206,62870636581021727692275848),(209,66800826099900788803485832),(210,4462647634006995664766676052902021),(211,76472675441733133644497041),(213,76171071383303461140668564),(216,138555177050236),(217,122060220784775),(218,64987400661665223802011784),(219,495452590638014509),(221,932349587209011350),(222,2150158270771006118244576347389979),(223,8191250689517230866567),(224,8486331036854419243140),(234,51678849812873054262583795948252971054),(235,6247244621162274576897000062631940),(236,4685909895568496910398),(237,139103322169492),(238,1616862093402497118),(239,548888),(240,123709487816756),(241,120959769223302),(242,572025879065829424),(243,487301963791058882442325576713708761366572),(247,1315106069726666756),(249,4612172462716038299684),(254,572017631386066966),(255,11843372704652138512404),(256,169882936098924),(257,6491064351629762090307312567918614),(258,616564265711256713582966374568),(259,4612149944717901332500),(261,8560320695476139139240),(264,1324087980348203014),(265,10537312308),(272,1139534965237276850),(273,981900731069595794),(274,229258107527269),(275,69822679785492),(276,1035923583082487942),(277,175934075437110),(278,119996218102232281298157586),(281,138555176222816),(282,1013429776953229513),(284,563006585048571940),(286,616563358463404093862654976148),(289,436899197472710678),(291,2576128494085140552795318022184999),(297,616558823294245873397485109300),(299,34088551882774),(301,2951807851951399550993),(302,1711436586065436741),(304,16979828883),(305,9798992004),(306,126457260597391),(307,102266259734690),(309,1139547610023706843),(313,3468379728163712974868),(314,8744788131264694026421),(316,3547327),(319,1391681011582771229),(320,139101711081605),(321,918838238302544004),(322,15638257893),(323,130302598029444),(328,1612464595372122159),(329,1612345296145604655),(330,136901614182452),(331,210565000568933),(332,14765432979),(333,105016045478050),(334,572025879065829470),(335,828762948898250902),(336,8191183131675536392342),(337,6198754596939927240759),(338,999920074092650643),(339,14020912673431214268436),(341,125908712800453),(348,572025878663061566),(349,118208775512088),(354,3959873558),(355,572025878663061559),(360,1945624864925204542),(361,1026944425064693846),(362,837769598330101906),(365,32039153918684608376176679),(369,115462211051653),(371,4685968444013859799102),(372,122610379243724),(373,141302278365373),(375,8376890211578125316253144548843529),(376,15100780691),(385,1396172513025081391),(389,990907378017910918),(390,4685909891718528278550),(391,572024230267830320),(396,8301967175058919096456),(404,70126147159865127035224200),(405,7932946729590055813172),(408,9298280522168046198836),(409,1720444882952609847),(410,69822679785494),(412,69827176489022),(413,16980353230),(414,472950223541155074972583215240),(415,14094540948),(416,309517049934625053953696825369),(417,81917777223702),(418,1031445275578351822),(419,140754468765915),(420,64683287305538093594353689),(421,1540284404982276118),(422,99143871261569238289686598),(423,1031445275578392782),(424,17614319690372887953074616395503091756),(425,226505905651804),(427,139103523217565),(429,115154243088435036375621705),(430,623989789994563116373902524556),(438,1720444884026351671),(441,105015642783906),(444,571987392802979860),(445,112713432015001),(448,563003284634714141),(450,13208440770560141221961),(452,262474421489161483201370275844),(453,255044967754021302966604210199),(454,63140865403073974915611321311773081646),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,990910129280098437),(463,1459208065542299657),(464,99143871148963304418385990),(466,70126147164360480325681288),(469,846777896961876020),(471,64987363763650933545902213),(473,1026932878649892996),(478,12617996332615961337863),(482,123708212748441),(483,828748653367820424),(484,122060220711059),(486,7933032307332046069895),(492,14899929223),(493,16040845503),(495,1035945575865450695),(496,963883583378350214),(497,1035941177416278150),(498,76473118411317472434397337),(502,247727118241415188),(504,9187469440142187634836),(506,968375087236694163),(507,13578406980197492211757),(508,9187491950993364688948),(511,8449545644995675234440),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(523,569512871704852527901645709457),(524,28317776302989068642130713966038496449290116964356),(525,614090199095238393812951285943),(526,124832438024648248009498678),(528,4612235513113841639501),(530,7708187255893969360900892949757981),(535,15827761329387862564876),(539,554659404659050867546205044872),(540,828761847507353745),(544,118211594543287),(545,70126146921143557438939268),(546,9335083938325132976273),(548,126035128822244115048996883),(549,71947000813247203651564860479711117328),(550,2693539900480882352136),(552,1860056470931497033),(553,9187491968584946090036),(554,7933005284632488460420),(555,128452427041132916653998094),(559,3800358072196891090951),(565,53332622835729),(575,1585335794821341201),(586,7564070381717485133959),(593,136352931848208),(600,1013428127752880263),(602,1017935026518900883),(618,8301863588419735814289),(619,3800466178930926551087),(631,1878030185027371028),(632,124826092304153396034289690),(634,3579082725447514112020),(636,8338914727846705537171),(637,1787976884983095349),(639,391843407372427272),(649,262472305979671133941301526556),(650,1567320846489067548),(655,125909182669001),(658,1139547059999326365),(662,1044962122311254214),(663,8301958157414907936913),(668,563003285909930061),(679,12913288357382778961998),(690,563003286044237904),(697,1139537164662710374),(705,139103053660188),(710,1121500773102297223),(712,139102650998985),(714,8523364151432687296644),(727,140754200338601),(733,136904768299161),(735,572025875844210708),(743,64987511328579828742283317),(749,69952773394358380187960934883754450966),(750,262470492037476332793191866412),(753,7220787912409933663549492291813412),(755,1022608598670229528097451335705),(756,169328750534692),(757,139100570427549),(767,7464233776522707283905759834374210),(771,626472923923402155503719448728),(772,138554371571884),(779,123709488234653),(782,16040706222),(788,60480387940400),(789,9298280535364602503316),(797,900789751375331395),(800,1819524075560099889),(821,1764747918831550886079651322576900),(827,9482765988851342614706),(833,12282208403),(837,419274401176634167214271959876648204181524),(838,1022608598670481767612419940439),(840,7181353014),(846,730469250679269274514310184966),(847,1044961022799282309),(848,1769950938648330244),(849,1031425481885761669),(850,1787965337157812228),(851,67102135271651103778979985),(852,16980336836),(853,1823994134176776196),(854,1842008532686258180),(855,932334193576419462),(856,1878069770264682516),(857,136904768413877),(858,138555177107680),(861,21763099804354644795244548),(862,59489890207579233004888689874076631056),(863,2150113698883855842732078723547140),(864,3318025),(865,3350793),(866,139102650605702),(867,3318029),(868,1540300897656692758),(869,569514685130579030131716055190),(870,1612345298024652847),(871,108210298300759652438523911),(872,69827377725495),(875,1261037034399662085),(877,3514649),(878,3547417),(880,3318043),(881,3350811),(883,27807249431208058754859020),(884,3514653),(885,3547421),(886,3252517),(887,762601289780493551067883315206),(889,3252519),(891,20771337599841348607198328976205774877),(892,1540282755446136851),(893,103915929854108),(894,1783483730447679532),(895,14499618272979467206722),(897,1842030525603495980),(898,12876304794493026664514),(901,1315106069726666765),(904,3547445),(905,136904767946776),(907,38387453542904982860759095),(910,3547447),(911,14942340130748496445506),(914,762609149975275565673714458644),(920,3547457),(921,3252549),(922,34897343597547565584624555564750278609618363547714),(924,69827377856560),(925,3318087),(926,3318109),(927,8032705751221024315005589015511069),(930,180877045629008),(931,810733705035423879),(932,3514697),(934,572013783833829449),(935,129661352860747545828704270),(936,14610298737421724516418),(937,1878068121400131634),(940,1544801748974714930),(941,3318111),(942,139104932864148),(943,92368775725188),(945,21475344401),(947,3449175),(949,3514711),(951,648587620473053204),(952,8701463237016501236929521038442500),(953,307041169708493862060008423452),(963,963850593599782998),(965,1540298698364862486),(967,3416421),(968,3449189),(969,3481957),(974,3449191),(975,3481959),(978,1396163717401862163),(979,38387896273771049448300582),(983,3481969),(984,9298203974172413665476),(988,1008886589873487968),(989,1040453574143000708),(992,1008890439170834528),(993,9335065921724982919302),(995,93394131737695571516514370),(996,136354073264332),(998,9445872501804441862304),(999,41376562302168200027302563253911732279),(1005,619044981234851520566003335322),(1012,6789090951241090170896),(1013,11275468849),(1015,170158299238536501342079865796488241528857),(1017,9445872500154033217681),(1018,4686035996358532849689),(1024,60149631014555694454841399),(1027,69827377799230),(1028,1477231810236194886),(1030,9298203974172413763780),(1032,824258248953725061),(1033,9445872513899271258316),(1040,84122639777820),(1044,6235747176925075923015),(1046,1585320401457242185),(1049,7139717697535322614285582689419268),(1055,572025879065452597),(1059,4612172460519632625751),(1061,238718269719232532),(1063,53174799168551011043797504556389294086),(1065,202317522083857),(1066,1153060608130424980),(1067,3813571725788089097428966604677465285943738412),(1068,1117003218305491076),(1069,1035946125218201747),(1071,8389361709),(1075,14942159953224739758086),(1076,7896021699202881994838),(1077,140754468380829),(1078,9187293793158442303620),(1079,828761849185247365),(1080,7895967656007152246870),(1082,7674566190327542120583),(1084,247727118509875222),(1085,1445725306287079486),(1086,1040455223410835663),(1091,900821092691943571),(1102,10330505474288394600455),(1103,123709957996701),(1105,8560194581489681236103),(1106,96718751519599949393788994),(1107,53332488560702),(1108,14698127508),(1109,14094924830806597419078),(1110,1139534415212519558),(1111,107607384908447333017559113),(1112,1040449725516685447),(1116,92369245610118),(1123,210015244632123),(1128,1657393389127671825),(1130,10268876852),(1132,391843407707971604),(1133,1031424932129874068),(1134,999917325649092740),(1136,123323420671528301392224322),(1137,1396185707164614678),(1138,8302034753246343700625),(1139,262470492037476336092465086468),(1141,136349240836228),(1145,1013411082101039257),(1151,32946955232168386186657838),(1159,26389956952072),(1166,1153060607593316540),(1172,53332622835774),(1177,1013431976714641553),(1182,1860056472005165118),(1184,15089828501747556081668),(1186,208915598770235),(1190,12618036868861838114889),(1191,12618036870511105556559),(1192,2892057),(1193,855785096552554646),(1194,140754200338633),(1195,1720444885033271358),(1196,391843407708004377),(1197,4058770140507771895876),(1198,3468379737509561810964),(1199,3468379728163981434902),(1200,3383639),(1201,7379161553578062700611),(1202,3383607),(1203,2287643992258225815572),(1204,3416445),(1205,3121505),(1206,4612235516962065334364),(1207,1071984270166614182),(1208,1720444884832018494),(1209,3210102802481504526356),(1210,423386195406520339),(1211,950363987329343654),(1212,175930383720465),(1213,1860056471401062422),(1214,63140865368411048762361011645593272364),(1216,1139548711078707401),(1218,16846127252),(1219,1153060609539670164),(1220,1396149973036736534),(1221,3383679),(1222,3137917),(1223,84122774044758),(1225,1013428127551529110),(1226,115462211084421),(1228,3121521),(1230,1387137825643929625),(1231,1387154318519672857),(1233,10537312390),(1234,1612349146651205702),(1235,3416349),(1236,120960373399705),(1238,1387137824704405529),(1239,3137889),(1240,4686022490508124471376),(1241,12416393268),(1242,1117002668414541833),(1243,33249260523596731722121289),(1244,1153058407294894249),(1245,1153022671891005494),(1246,8707894651363880632489),(1247,3579091739247999860806),(1248,314468810091802611547632033836),(1249,3514721),(1250,572025879401316414),(1251,176478126587984),(1252,1116979029250982020),(1253,2629941),(1254,13154820243),(1255,1932097572764876880),(1257,15101255833),(1258,115465033918161135642271766),(1259,14765711508),(1260,1927609366165757972),(1261,123709152665801),(1262,122060220735623),(1263,1720444884831944759),(1266,11363649242107861958661),(1267,3137857),(1268,4612235518061979672614),(1269,21103644608692608973194863281422131204),(1270,101715295805468),(1273,122060220211335),(1275,92369245610036),(1276,210563859578960),(1277,3023207),(1278,819739254820618292),(1279,136902688047273),(1280,571987392601653286),(1283,226505905651792),(1284,262470492037476332793191841836),(1285,6789226075724801294471),(1286,103366442524819),(1287,896315842521899142),(1290,905324690440110213),(1291,1153058409375260841),(1292,77380587498732848208527522),(1293,139102315061396),(1295,1044947826982305928),(1296,3416373),(1297,101716168220726),(1298,436896997912944662),(1299,118211594494087),(1300,1031445274437066899),(1302,123709890871464),(1303,63140865323839464507713281792051175428),(1304,15385071001762416197637),(1305,1013396238090027144),(1306,3383655),(1308,1720444883154198590),(1309,950360688727212182),(1310,4685968442363652587568),(1311,4686036001307274756144),(1313,77380587633867778487451858),(1314,1396185707164614694),(1317,15237582613719651172374),(1318,10478313637148706897932),(1319,269902968640626434001976442908),(1321,208915598712924),(1322,123709756727446),(1326,314474552969070140199497277476),(1327,828762948495548566),(1328,169882936098908),(1329,1711437685778554909),(1330,2951807853050911178760),(1331,99515802632216),(1333,112713432014996),(1334,828762946816958515),(1336,176475173437460),(1337,14899929238),(1338,14899929235),(1339,3121463),(1341,572025879065829446),(1342,3375166),(1343,69822679760934),(1344,193520556802121),(1345,69827377725502),(1346,122060220735645),(1347,2951807853050911162376),(1348,67707742001203571661652110),(1349,238054401056788),(1350,29140413972500),(1351,14499438108649850052614),(1352,125908846616709),(1354,209463475404873),(1357,15101255863),(1358,3449161),(1360,3579091732649990471688),(1361,3137847),(1362,4685936918815998140441),(1364,9298203974172413624516),(1365,76171071437359852419358856),(1366,1139514621721690274),(1368,1032535088612438157988750336020),(1369,129672347174268019105546306),(1372,563017030140919888),(1374,169328482099236),(1375,11990861078954968186946),(1377,828762948898160788),(1378,3800421130838347137049),(1379,139102919516317),(1380,9335097462319832735945),(1381,175930383720496),(1383,1139514621251829917),(1384,7047228260386444394588),(1385,8412661163496614076548),(1386,3121495),(1387,7895909108658213396501),(1388,9187302802008508219542),(1390,208915733127260),(1391,2576128492272046993798201285656620),(1392,563009333559525456),(1393,53332622934078),(1395,572025878662856733),(1396,14093426709),(1397,34088417640468),(1398,563017030140936284),(1401,68727664902206),(1402,68727664902192),(1405,208915598884909),(1407,2576128490155799620174094440710188),(1408,193520556818449),(1411,666601471106162705),(1412,846777897297813668),(1413,314474552821478168263240663069),(1414,138550613057660),(1415,1013428127551529107),(1416,1121496924677243028),(1417,436899746289336328),(1418,1477234008990990404),(1419,68726255329297),(1421,59380138213393),(1422,1589814653826416708),(1423,137453853434013),(1425,32644723813294625893433412),(1426,1121499673590669445),(1427,828761849185280148),(1429,180871340654600),(1430,117659019255903),(1431,1035951624051941576),(1432,137454121574547),(1433,109960827248721),(1434,1121499673590669476),(1435,328796859336409105),(1436,3579082725447514095624),(1437,1121500773102297238),(1438,1002816059838593314594610159639),(1440,1013429776952729726),(1442,391842307055493139),(1443,572025878663102551),(1444,1031446924644434117),(1445,3449113),(1446,792374722761754633654071697433),(1447,26389956968468),(1448,279249566853939220),(1451,1002816059322052934992117514246),(1452,1261048031395127301),(1454,1720444885033345118),(1456,6641530511650326749316),(1457,136904768413849),(1458,436900845800964164),(1459,6789122479188066942992),(1460,4685936913317500231697),(1462,1711436586065633372),(1463,136901614051380),(1466,572025878931554359),(1467,1121522214786859156),(1468,824251101054427268),(1469,123709890215964),(1470,14430011540),(1472,7637744768020833730696),(1473,1612349146651058246),(1474,15237506057473788264470),(1475,9445872477612233072813),(1476,1477220814649696264),(1477,1153045214430617760),(1478,1720444884832018526),(1481,1387137825576951828),(1483,1153060606586691772),(1485,14430027926),(1486,9150584977888808198276),(1487,16644022395),(1488,136904567234744),(1490,100616656429108),(1491,2576175538225075449395465035399212),(1492,15237474527328594370598),(1497,828754151395762311),(1498,572025879065829414),(1499,14698602646),(1500,4058770141607484588068),(1501,118209782145156),(1503,1153045213423935648),(1505,208915598884965),(1506,7748727289405614060789395989651518),(1507,139104865722574),(1509,100615448477828),(1512,1585320401457348681),(1513,1135030266232430748),(1514,279253417023741977),(1516,115461875736729),(1517,4686036004055449993264),(1518,76473007604735746594119816),(1519,1022418282630906004),(1520,118210654806169),(1521,100616186830900),(1522,1013430327111630998),(1524,13208364209365737611302),(1526,307041169708493860410606764060),(1527,138551150108828),(1528,202323562160225),(1530,572013783833624593),(1531,38387195193896963441631249),(1532,1612349146651205670),(1534,828746454008995976),(1535,945894395664112099662886658142),(1536,1013411081496985736),(1537,495449290224156720),(1538,828762948696850495),(1540,123709756670112),(1541,1139531664621265005),(1542,4685936921015491215398),(1543,12618036865012607426579),(1545,139103322128532),(1546,1121496923267866772),(1548,1720444885033402430),(1550,136902688039081),(1551,139104932864184),(1552,108211478923908318638039113),(1553,29140413972516),(1555,1477234008990973960),(1557,14647012062339038109700),(1558,15053020599039849799746),(1559,1139540462862303411),(1560,1657385142790660173),(1561,138003139313814),(1562,1396149973036507155),(1563,1585336894333083677),(1564,8043748802220925706402),(1565,8301863588419735830673),(1566,12215189567),(1567,120960373399709),(1568,25502392427),(1569,7248412720),(1570,136902687924377),(1571,7674777890300112208007),(1572,139102315454665),(1574,136354408882380),(1575,1117010919182401686),(1576,1139547059596632247),(1577,75264081708555524902273188),(1578,1612358492500041798),(1580,328801257382903825),(1582,125909182554260),(1585,1603350193733673028),(1586,626464157034187868781952508037),(1588,208915733127269),(1590,1878069771003273284),(1593,563005485268828233),(1594,1117014218254172317),(1595,136353871487108),(1596,1720444884831576111),(1597,544758600627463339923745218568),(1598,4685936921015491158054),(1599,127008492937417),(1600,1013430876330262673),(1601,13209454080476299665487),(1602,1459210814321369092),(1603,1603340847884836932),(1604,9445872501804441936072),(1605,168797668150216573936684183442075429158916),(1607,140754199715892),(1608,21475344429),(1610,59489200056007331921831206285685743636),(1611,120960709066900),(1613,138550612819992),(1619,127008023060630),(1620,14094897809208564785231),(1621,118207567093831),(1622,1720444884026376251),(1624,235846922043400),(1625,20771337609745775394498664061647290372),(1626,1044945627757215825),(1628,29059178555),(1629,69827176415294),(1630,136351723544662),(1631,1031427681043259561),(1632,968389382095954055),(1633,3547198),(1634,108207052178234428816678950),(1637,626466576767606675387157069981),(1638,1117010918779699332),(1639,238045945315336),(1640,136904768167988),(1641,140754200109225),(1643,828762948898177174),(1644,563005485335937092),(1645,8191340761509778399374),(1646,1026936177184374916),(1647,563017030140936221),(1649,8412697197792869286036),(1650,314470019238983161109105008662),(1651,122408425186410819356295234),(1652,7637681711578803675270),(1653,3137598),(1654,120960708747417),(1655,8560320695473521459333),(1656,1008921229187940551),(1657,1585335794821480477),(1658,8560221605838170685575),(1659,3579091732646768836616),(1661,127008023134343),(1662,118211594543254),(1664,8032705751221024314995693410861085),(1665,1661881595122647120),(1666,999917328870719671),(1667,118210990350469),(1668,14647043593583743614985),(1669,1013423728363749521),(1670,118211594543305),(1674,15436906723),(1676,4685909891718528237593),(1677,123708548292741),(1678,1860056473280561214),(1679,572025879065509936),(1680,136354543149262),(1681,16040706225),(1682,4686022494356415168604),(1684,1720444885033402462),(1685,6789217068525882196125),(1686,138555177042104),(1687,6493974569610130817159),(1690,4612140935870990065712),(1691,1396185707164639254),(1693,4612149944719243771921),(1695,3456759802610970293228846808983953707041439748),(1697,1117012568382750917),(1702,8377090783557078043459013038497862),(1704,1153045213558153369),(1705,4686036004056188289104),(1707,197370861035621),(1708,1031445275376517253),(1709,1035950524204638342),(1710,92369245626500),(1711,122060556394658),(1712,139103322013844),(1716,572025878663118877),(1717,945851176566060885467527635054),(1718,563010433339490372),(1719,139103053348892),(1720,3579091739247999860758),(1721,139103322128580),(1723,563003286044246099),(1727,202317388062737),(1728,16040706239),(1729,8486470663288422318214),(1730,13208364209366677250121),(1731,1612345298024783945),(1732,1720444883556876350),(1733,495449291499372592),(1734,7932928701997742358663),(1736,455616644918064994844874154076),(1738,68915560935102388437680260),(1740,1121496924476006553),(1742,100616589467780),(1743,9335174015814433439892),(1744,99517077823622),(1746,69520245219352135872135336),(1747,57430765657770610532720772),(1750,193520556679197),(1751,1585320400316342301),(1754,14765670469),(1755,14765711556),(1756,125908847050953),(1757,1135044007711178776),(1758,1139521217516249241),(1759,1603340847884836900),(1761,436899747497435158),(1764,68725986926665),(1765,12617964804669589348377),(1766,122060489285767),(1768,14765670533),(1770,10330568524685056909337),(1771,16040730801),(1772,572010485298888759),(1773,235860210229328),(1774,168797668150216573936684183444274720972806),(1777,124828380101258145113555031),(1778,120959769223301),(1779,1013431976714698897),(1782,309522188385939315482914406444),(1783,563005485268672541),(1784,70126147096801536703266948),(1785,125908175888532),(1788,139102650605716),(1789,238047824592916),(1790,765085332285319247030309634092),(1792,555404300916011506268322922775512043036738),(1793,208915598663771),(1794,34088551858198),(1796,1914069978505052168),(1798,1616862088905768998),(1799,169328482099220),(1801,1711437685778587740),(1802,138554371571901),(1803,1720444884832075831),(1805,1035949974515990728),(1808,14899929286),(1809,122060220809351),(1810,11437553330685045284889),(1811,1914090322020401200),(1812,118211594215559),(1814,120960708944025),(1815,1040453574143393927),(1816,1540282755445891091),(1817,8265109703064537825376),(1819,193528073035870),(1820,1153045214430617801),(1822,139102650605721),(1823,8560329692229227577479),(1824,138003609215111),(1825,123709488177287),(1827,9445746397715199426717),(1828,125908846977172),(1829,14765236371),(1831,125907571474579),(1832,222122824515639),(1835,140754468610253),(1836,1612345298226176079),(1837,125908847091913),(1838,2695489),(1840,69827176546359),(1841,828746454143139973),(1842,122060220588185),(1843,828762947891413139),(1845,124832438024650445891747846),(1846,125907571515539),(1847,7416419880578728534151),(1851,4686036005155297280092),(1854,1013429776953188487),(1855,15237433991081979469849),(1856,981899631222128785),(1858,9298185933927125401654),(1859,6789194545579406041221),(1860,6789122479188066500624),(1861,123323420585954960468361245),(1862,2150116177182228783602249391816713),(1863,1720444883556851799),(1864,2621457),(1866,69827377741886),(1867,950360688592978068),(1868,136904768413865),(1869,9335097462319832539309),(1870,125908511432852),(1872,136904567095465),(1874,1365185175439622160390),(1875,1031445275041407124),(1876,96717976684280812919078967),(1878,311992929976338370547801489474),(1879,1139547610023387289),(1880,139104932921569),(1881,1031438677367398553),(1882,12618036865013211799574),(1884,8117513257767505510534),(1885,4686036001307275001936),(1886,83017289097266),(1887,202315508604967),(1889,1720444884026613847),(1890,1720444883154100286),(1891,14647106643980540108804),(1892,124809335308436),(1893,193520556818509),(1894,136904567087273),(1899,7140200494150643926110192521371677),(1900,6789163017631221293095),(1902,32038674285319895036256262),(1903,3800466180030908145686),(1904,1657385142522028080),(1905,14093884489946423287870),(1907,262470492037476332790507159556),(1908,1612349146650796070),(1909,1062975419631083684),(1910,15089733919008555704326),(1913,119687567288493311217205314),(1914,120959769190533),(1915,421967749342211455522458759613479662010372),(1916,990906280721301637),(1918,1071984270166999175),(1919,828750302635253896),(1920,1720444885033345086),(1921,76170813038785297184989271),(1922,37782953658532082238308398),(1923,9298059801251722043479),(1924,8560226112736668483719),(1925,202317522141229),(1926,12101528030949210136644),(1928,463918594066161671),(1929,1819524075560099884),(1932,1044961022396932260),(1933,968375085223272584),(1935,7932928714642595979400),(1937,139103322169540),(1938,139103322169477),(1939,1012731970867714610003559235590),(1940,1720444884832018479),(1943,124826276812127629019258942),(1944,1026935627428962436),(1946,33551491928950896100589612),(1947,122105418738546643587923990),(1949,391847256133115929),(1951,572013784035156041),(1952,4685968444013389733913),(1953,262470492037476332793191866414),(1954,226505905651785),(1956,1445703312832929799),(1957,107604728577300715888910341),(1958,886420685468218481171663208511),(1959,1612356293946564646),(1960,1860056472005361702),(1961,1031448572972048548),(1963,8296352310013454361379438493581316),(1964,1153045214430568593),(1966,202317387923473),(1968,118210654445701),(1969,7305658333200229924999),(1970,100615448461438),(1971,13134568224772870938629),(1972,5760867886269345381003490242985988),(1973,77380587552798586611278025),(1974,9334863232799689334808),(1977,1819512527802261548),(1983,119860593524904),(1984,1657385141381210181),(1985,108209708004949294739537943),(1986,59243416400319521383055493),(1988,828762948898046100),(1990,92369782513692),(1992,1044961022799651021),(1993,7305698876042572267655),(1996,8375677594009993519254),(1998,1387164214124494893),(1999,21475344431),(2001,8781695141208057848015),(2002,8377207150223629689048501349703702),(2004,1008906931979452512),(2006,15237582618667453587518),(2008,1720550988039798831),(2011,1013411083510292628),(2012,136351724003460),(2015,495449291633590320),(2017,120960373203097),(2020,1044949476249731207),(2021,81922072412184),(2022,136349710737540),(2023,1117016417277452433),(2024,1261055728110739476),(2025,136354543165644),(2026,77380587539282836839481501),(2027,1013411082570768519),(2030,138554371514557),(2033,1044962122310926447),(2034,37782658546666145734770756),(2038,76471347307691621823561876),(2040,463924093772226582),(2041,1612345298024587311),(2044,7305671852795540676743),(2048,70126184003803232857030790),(2050,13208440770560342548553),(2051,2150158273491163044391430960373764),(2052,1062975419631083653),(2054,12618036868861837647879),(2055,314468808837257369253065318406),(2058,6491064351629503786336390813499398),(2059,1035927981732978822),(2063,193520556802065),(2064,103672178258014780550602846),(2065,40133852299281),(2066,169328750534676),(2067,8560302670631463428232),(2068,34086538346504),(2076,1616862092127354942),(2077,1657385142521823249),(2079,53332622688273),(2081,3800421137435417001991),(2082,136345952182359),(2083,60479649857553),(2086,495455339148984400),(2087,1932095923027591238),(2090,15237506057473787895815),(2091,1612349146650951731),(2092,1391626030229389320),(2097,238710573137821704),(2099,1441321209106374676),(2100,828762947488784520),(2102,124825649622825273462874167),(2103,314468809833471633322033012780),(2106,465559453355915470246574510150974049558550),(2107,2150158270771006118239079124811820),(2110,860291444757594268),(2112,71939646596776410226475208),(2114,1130507972356915350),(2115,756661368556019785),(2116,77379554490089513927573649),(2117,77681785886426581232156808),(2118,77380403053827703516528797),(2123,224857241894961),(2125,1022421581367271574),(2126,17115798362060730315556576780026822681),(2127,1400689311288639550),(2128,33551454927356013437829124),(2129,76473745605127276378783912),(2130,222122824687722),(2131,1396198906136027189),(2132,4612240021110173220910),(2134,762603104460553606615871422470),(2135,122106193731505509976342548),(2136,13245217148622694719493),(2138,129358973813875800636145719),(2139,31133049917337438513209366),(2141,139103053660328),(2145,572010485298831415),(2148,127008962584740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715289 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x418c36c802f1c11 0x250468481050dae 0x224c442840d0ea2 0x11c41c5436f883e) (w 0xeec064836f129e 0x22445358889181e 0x140c01c40c98012 0x250468486d68073)) (q (w 0x20b21bbc40d0ea2 0xddc116438b8a86 0x1b744e1838b0ea2 0x303c06487d70faa) (w 0xe420f8893110a 0x224453588890776 0x5940b640c98012 0x4c41b7416582d2))) (q (q (w 0x1b743be838b02ca 0xe4064876d12c2 0x221453588890776 0x24448841f1126) (w 0x3bcc01086a48193 0x33cc52681350262 0x1dfc374816902de 0x40c35889d90daa)) (q (w 0x3a0404341658a1a 0x1a94444806d0fda 0x21d2036c8851a12 0x31c3f680a9038a) (w 0x1b4779856b08de 0x107c4498885055a 0x1a409880470826 0x944a78a2e810f)))) (q (q (q (w 0xb7c17285030c72 0x258451089690d62 0x1bf2063c7270e52 0x1c4416f8b930582) (w 0xa3c043806d0f12 0x31c1be8383055a 0x20ac20980091122 0x2214449841f02ca)) (q (w 0x215a036c131008e 0xe0c31c82c1051e 0xb7c833850306fa 0x288435889610e5e) (w 0x21e36a86d30db6 0x21c0b4806d02dd 0x3e409281150ebe 0x22140b2882b0192))) (q (q (w 0x107c00488911126 0x150c13681bc80db 0x29340cb828f0a7e 0x1ba41be838319e6) (w 0x1ac44ec87290efe 0x2d1c44d40c98a1a 0x162c7f241bd8a1a 0xe5c1d683bb111e)) (q (w 0x14d453584c51112 0x3e40de882b045b 0x8b20dec0091122 0x6f4064882b0236) (w 0x224420f8893110a 0x222c036880b0012 0x1b605088990662 0x1ba42b684270331))))) (q (q (q (q (w 0x32435889d90efe 0x27dc08d882b0a1a 0x3e444c8893110a 0x33f42ad8f7e8143) (w 0x22e471181510193 0x1b4050888b0956 0x12ac0648a728143 0x220c19a80048193)) (q (w 0x4b40ae815f1b42 0x326036889b0192 0x1f5a0decb3b0009 0x10946d7847f0896) (w 0x1ac420487290efe 0x94a0b2c50d02ca 0x5940cc856d084e 0x222c44988850a1a))) (q (q (w 0x1e2436a89a701f2 0x142435841658dba 0x20aa116c6d5010e 0x94c093840702ca) (w 0x224c442822d000a 0x3e444580091122 0x2cec2848ad0824f 0x59632c800504a6)) (q (w 0x806137820120cd 0x1aac1e0802514b9 0x8047898a09174e 0x140c28480c70706) (w 0xae45a3836506d6 0x226c596865902ca 0x4dc09a81311106 0x49c0b4816f025a)))) (q (q (q (w 0x224444988851116 0x202c06480f90012 0x14e2050c8990142 0x120c58e40c788fa) (w 0x3261da88891502 0x13cc093c55d1efd 0x5940648e2082cb 0x14045be839700da)) (q (w 0x12d2064c0a113ae 0x38843af8c3901de 0x5944248a7307b2 0x32474e83a91a2a) (w 0x1b40048b7d13ae 0xb3400240c98142 0xeec6bb89be81df 0x24448888902cb))) (q (q (w 0x194c2d08d948403 0x26a4262864704a7 0x144d983f1012e 0x25c1298e9684db) (w 0x94e25f8647098a 0xb7a043c08702dd 0xe0c147906720ee 0x140c57642b986fa)) (q (w 0x3cfc44842cd8cb6 0x22a47bf43318012 0x2224198889a86df 0x25f2198c0c91116) (w 0xe0c14887d30562 0x321c394879b0f26 0x223c22385f1044a 0x22a41cb83a71efe)))))) (q (q (q (q (q (w 0x224c4428331098a 0x284004889100da 0x20ac28485030a02 0x223a198c8990a1a) (w 0x16346c881c10246 0x24448831f0592 0x484529888e8247 0x159c3bf89690402)) (q (w 0x5f401a8d5c8243 0xd600289b30306 0x1c7c27d885f1ee5 0x484063853f1de6) (w 0x111c4458893110a 0x3e3401a8c151106 0x217c77b41218326 0xd9c08280fd03aa))) (q (q (w 0xafc79d82c507da 0x22444498885026e 0xdbc090880b0012 0x32444580a100da) (w 0x1c920eac8990662 0x211c3e38cd9005a 0x18ac447858b0be2 0x2244449888507ce)) (q (w 0x75406384470012 0x284036836f168e 0x226419880c91116 0xeec24187ee8403) (w 0x22140ea82011112 0x48440580091122 0x284198806d06de 0x756064888b1132)))) (q (q (q (w 0xb240918b2706e5 0xd02091c849063e 0x217c09188830216 0x2444885611126) (w 0x48440581d5000a 0x2264198806d06de 0x1b6064888b0142 0x2cb45ae898d14c5)) (q (w 0x24448882b1136 0x1b644c80c900da 0x1bba050cb250009 0x419a085cedd1dd2) (w 0xbcc12641218206 0x7c400241238492 0x7c616b82d483ab 0x12100c2f50009))) (q (q (w 0x254c00242c585f2 0xbd617b800485ab 0x1217bc31f0009 0xbf400242f985f6) (w 0x4ae16b812a85f7 0x12087c10f0009 0x4740024117822e 0x4a60948004823b)) (q (w 0x12179c2f30009 0x7dc00242fd864e 0xc6e18d800483ef 0x1218ec31d0009) (w 0xbb400242c98592 0xb2e165800485db 0xcba0fcc1f90009 0xd54002431f85ae))))) (q (q (q (q (w 0xcbe4d48004864f 0x12198cb090009 0x3e240024341966a 0xdbe588800486ab) (w 0x121bbcbd90009 0x2e1c002438b97c2 0x101e556800487e3 0x1214fc29f0009)) (q (w 0x3dc002441397be 0x1096408800481ef 0x12006c00d0009 0x163400244279a56) (w 0x113e43780048897 0x12231c2d71be1 0x236c00244659a0e 0x11a6561800488cf))) (q (q (w 0x12236ce2d0009 0x21ac002447f9d72 0x128644380048927 0x1bea259ca0f0009) (w 0x32fc00244b585ae 0x12e62f58004896f 0x2264ce9b0009 0xb5c83e400185ae)) (q (w 0x13467f680048997 0x1204fc2d7013d 0xb5c7b644d997ba 0x26616b809889f7) (w 0x1227ec2d716c1 0x2b4c002435786ae 0xa6614c80048a33 0x1228ec86d0009)))) (q (q (q (w 0x28340024533939a 0x157e16b86068a73 0xea00cc0190009 0x3c4002403b85ae) (w 0x15ee533800481e3 0x122c4c2d70e8d 0xb5c0d5458d8d46 0x166e66b80048357)) (q (w 0x8122cecb0d0009 0x3a5c002420585ae 0x168635980048b3f 0x122d1cc9b0009) (w 0x39c00245ad90d2 0xb5e16b835c81cf 0x121aec4390009 0x25c002427584ea))) (q (q (w 0x10e661f8004812f 0x12129c2530009 0x5543c340058246 0x14d402c412382b6) (w 0x2cac61341558a46 0x8341578a008a47 0xe6439888a48b6b 0x120c312895b0f6a)) (q (w 0x17cc5f688a68b73 0x3b42a385410b72 0x17061b48bd50906 0x171e15984871479) (w 0x1fcc2be87f90a7a 0x170429b89071912 0x164c2c58bd5106e 0x18341f388d3121a))))))) (q (q (q (q (q (q (w 0x170641f891306d2 0xbfc60f85af063d 0x244441f891302c6 0x1a5448385c11212) (w 0x20fc48989071222 0x1bc1cd85228b5f 0xdb469f8a09020a 0xafc4b2898b186a)) (q (w 0x120c07685410a8e 0x300c1588a7d0c1a 0xafc1b4860d0b6a 0x2ecc11b822886db) (w 0x225a114c181062a 0x148e554839b8bae 0x123411a45cb8c86 0xacc0ff8e90846b))) (q (q (w 0x3c43218df283ff 0xfec202805b0966 0x15147a8448d8a66 0x17ae0f582388b9b) (w 0x2522063c509018d 0x267438887d714c6 0x15c5cd45ed857e 0x119447583d307fa)) (q (w 0x10cc4a385ed022e 0x12ec48889010b22 0x27222f6c911189a 0x1b7410145fb9bca) (w 0x80e54087890e62 0x3ec4ba4601826e 0x28844b482a681f7 0x16240198390854f)))) (q (q (q (w 0x392425780bd07f6 0x147c6dc83a70652 0x379408a84108723 0x181625589da8823) (w 0xf4c4c98be5002d 0x264c52a801a802f 0x98a303c60501ca 0x4aa30dce4308ca)) (q (w 0x12ac303861b1ba2 0xe3c0a880168c0f 0x3bd40888119097a 0x5e30284ab02c6) (w 0x37941c7ce4304c5 0x12fc00b8607022a 0x2c3c00d40178956 0x6e00b85270a36))) (q (q (w 0x12ec1fe89f319d1 0x13041d4838e8977 0x8d461c85550976 0x146c255800f00b2) (w 0x5e00d80170a4e 0xda470286331cc1 0xd0e1b483428037 0x34fc5bb8f9d1211)) (q (w 0xb7407c810503d2 0x243430688c7044e 0x4bc53f820d11a6 0x2448582bf1c0a) (w 0x2884393898b12ca 0x4be1b4837d0e52 0x218448a8dbd102e 0xe3e2ec8e99117a))))) (q (q (q (q (w 0x12ee48580091221 0x18162eb81f90b55 0x1fe2303c0891115 0x300226ac4d5160e) (w 0x181c445832d023e 0x234461d87f88c0f 0x135407c82a70f56 0x3abc0a789130be2)) (q (w 0xcb40b180c30c0e 0x186e41f89148c0f 0x22f4004861f9216 0x222c19681490c0e) (w 0x1352303c9111212 0x58c061814911aa 0x21841fc8b6f1212 0x3c020a4c9110c0e))) (q (q (w 0x38347a74297852e 0x3a821fcc7a70c66 0x24440a4888b065a 0xd7469d87f88293) (w 0x244858377072e 0xd7648488d511ea 0xd74323844f131d 0x12842ea887102fe)) (q (w 0xcb462288d50b76 0x3b64183435d9222 0x1ca438a812d0706 0x20da112c22502fe) (w 0x3e408d82df04fe 0x21c42578cdc889f 0x7a422782250112 0x175448485f10472)))) (q (q (q (w 0x242c19685bb13fe 0x52448389110012 0x1e1a112c35d057e 0x1dc77f8183023e) (w 0x300a1aec08f0392 0xd743fc444f8566 0x524483844f06bb 0xcb448a860d06d2)) (q (w 0x52648880091216 0x17641f287cf1211 0x244c48a814911ea 0xcb4004890b044a) (w 0x27fc47a41499222 0x1286488832d044b 0xefc76e86cd06fd 0x262c62a8bf9118e))) (q (q (w 0x1ed43d48731146a 0x162c48682b310a6 0x245430681b70942 0x3b3448480091216) (w 0xd740a488bd1222 0x282a1aec911065a 0xb2408e85ad029e 0x10940a7835486ff)) (q (w 0x52445e835d06fe 0x53e4458911065a 0x37ca1aec4070661 0x174c44b437f8236) (w 0xe9c212c405077f 0x3c736808b1d66 0x47c1df84628943 0x10cc29d44d5874e)))))) (q (q (q (q (q (w 0x14ec26a8e488a77 0x39b425684a1017a 0x10d430440bd801e 0xe9c7a989bd03ea) (w 0x225a26ac4a10c86 0x2f408d823d847a 0x2f626a84ab001e 0x88a008c4590021)) (q (w 0x26f4200843508b2 0x12b432183a70bae 0x1284736800f0116 0x118c564801089ab) (w 0x2f41df86430802 0x3c250808b074e 0x4626a8e6d095a 0x135400888d50479))) (q (q (w 0x162008c00f0956 0x147c2938e7d188e 0x98c03f8db9074e 0x22e00882e31cda) (w 0x38fa05ec48f188d 0x13cc29d423d8b92 0xf3427083fd0676 0xf3603f815107a6)) (q (w 0x33e0c080cf0499 0x25220bac1750371 0x288c49a8947107e 0x19424f80cf188a) (w 0x10045e9843300c6 0xddc2eb83e51d66 0x22c1e6807f047a 0x36e41718e6d04c6)))) (q (q (q (w 0x33e1d3801106fe 0x13cc27b817500ed 0x18c02f849f00b2 0x98c0458df308b2) (w 0x36e421982e31cda 0xefc200405f8022 0x39b4131807f00be 0x33c1d3801105c6)) (q (w 0x98c03f80cf084a 0x4417183a71cda 0x17e0cf8ea68023 0x22e25784ad0445) (w 0x119c5d2811711d5 0x19642a2896c819f 0x6e6012894082eb 0x2f2111c1151c9d))) (q (q (w 0x262c4ea40bd80f6 0x265442c423d92c2 0x148a171c6430446 0xb8c1d385350a6e) (w 0xb8c548885885c7 0x3a4425142e38446 0x40c0b786db0e5e 0x208c171884100d2)) (q (w 0x13fc464437f8022 0x128c04080cf0566 0x1a40088823112e 0x33f417440cf86fe) (w 0x396c775843f14e6 0x17b426e42e98956 0xdfe48884ab07ce 0xdfc11d83f51191))))) (q (q (q (q (w 0x216407282e9045e 0x21040088823112e 0x3a740198e5b05c6 0x2162067c0cf1222) (w 0x172c6f940e58066 0xe9c0728c5d1ac2 0x2762072c0cf123e 0x208c08180691962)) (q (w 0x251c25e85010022 0xb8c42084af1ae6 0x247c1d380e50a66 0x45c13140cf819e) (w 0x163c2e4880c81cb 0x25cc464422f926a 0x12f407c84a51476 0x1e2476b42e3898a))) (q (q (w 0x19417142e98e5e 0x396c48883a700c6 0x1961da80111046 0x3c03284b30989) (w 0xe6c2004065874e 0x33c1d3806505c7 0x136421f8aaa80cb 0x19444b85d70c0a)) (q (w 0x23aa032c0cf074e 0x39c00281291146 0x182470a827b05f2 0x33d44754005887e) (w 0x2f1c17c80e70252 0x3d4c32280050cfe 0xe9c2eb81f90c0a 0x39da002c897019e)))) (q (q (q (w 0xba217cc5450c1a 0x90c174c6db0dba 0x232409b8fd11fe2 0xdfe411893b11d2) (w 0x24d41bf831b112d 0x84c17988412192 0x2444008806501f2 0x3d4a032c0051cb6)) (q (w 0x194764889703f2 0xca2032c005074e 0x14032891f0736 0x1012002c0cf001e) (w 0x247c28f82350736 0x1002032c0cf074e 0x24d417c89110796 0x33c1d38aa90b1e))) (q (q (w 0x2524280894700ca 0x2a12194c53502aa 0x24d417c8911189a 0x19429a83290b92) (w 0xca64a48501128e 0x8bc17c8cbd16b9 0x1c444c58e0f1192 0x40c53187d70f96)) (q (w 0x14044a483291082 0x140088823074e 0x2522117c94700ca 0x225a0bac94702ea) (w 0x28a4131812519de 0xf540ba850d1082 0x2aa42d283a50bde 0x33c1d3858f0b92)))))))) (q (q (q (q (q (q (q (w 0x8bc72d8911128e 0x2e0c266417580ca 0x183c1e08961146a 0x288455842f98a86) (w 0x225c2eb8005128e 0x8bc1d38ec901f2 0x5a40dc88e08653 0xca436a877f02de)) (q (w 0x24444a3893b11d2 0x4441180651cb6 0x7a47a98ec901f2 0x6e611783a7112e) (w 0x7d47dc83731f31 0x3c4de8eeb2012 0x23aa194c897074e 0x210407c8a29008a))) (q (q (w 0x23a43e389ad05ca 0x1449d80111046 0x396c488894700ca 0x17bc0dc8897045e) (w 0x190457a40458652 0x18cc4a486ab15e6 0x1f1c17282dd020a 0xca42f78045008e)) (q (w 0x1945a2893b11d2 0x251c0dc80111046 0x141178e5b1222 0x1c3c0828770808b) (w 0xca65a28abd11b2 0x1b6c4e180231065 0x1c5407c84ee86ff 0x83c25283071d4e)))) (q (q (q (w 0xafc09b83292086 0x23a40dc80451192 0x19400289471276 0x5d449a80111046) (w 0x1161178e5b1222 0x5d63b5900d06fd 0x4214045805f0d09 0x2fc1ba83cf1512)) (q (w 0x1a6c7b58fd51f26 0x1942b080cf001e 0x86c2eb80450a6e 0x208c09681371192) (w 0xffa02fc4c70022 0x1b741da87891c6e 0x33c02f802312ba 0x444118005020a))) (q (q (w 0x14dc51488eb00ca 0x17e44b801f008a 0xffc1da899f0999 0x25843c4856b08de) (w 0x1b5436986dd1442 0x208c0028065019e 0xcdc1be40bf8022 0x3a2c27686e3030e)) (q (w 0x270c39481950332 0xb943878a210dd2 0x2fc0b780250042 0x414001893b11d2) (w 0x208c02f8841112e 0x17e008800500ca 0x28840ca802905c9 0x411402f4029934e))))) (q (q (q (q (w 0x13f40da405f80ca 0x396c5e385370796 0x7c02f89111d3a 0x140678011074e) (w 0xf2c171405f808a 0x33c1d38e5b178e 0x411407440bf808a 0xffc44b41b5876a)) (q (w 0x244428081b5019e 0x27520dac065017e 0x13d20dcc5450c1a 0x210408181b508de) (w 0x1403285010a6e 0x6d60088823008a 0x25844c581b91291 0x1940b486d30373))) (q (q (w 0x2fc4888001126a 0x444118045000a 0x3b0c5f6422f825a 0x1df43b58ecb0fc6) (w 0x183411e84cf1ae2 0x2524171cff10a8a 0x3e40818ea7094a 0x23a409681b5045e)) (q (w 0x24d403286691276 0x208c02280050002 0x6d605f89110022 0x232412a86a70ffd) (w 0x15145528fd51602 0x158400789490d36 0x2444000893500ca 0x444118005017e)))) (q (q (q (w 0x11429b877d036a 0x3a4409a866a836b 0x2104081816902de 0x1447483e7036a) (w 0x2444008882300be 0x6d63698727017e 0x8be2a2860d0479 0x449a81b900c9)) (q (w 0x6d405f8911008a 0x6e60088823000a 0x42947618ab30e5d 0x25242a283298c1a) (w 0x4d409889410d56 0x23a40da898b0372 0x24d4032805f1276 0x1405f89110002))) (q (q (w 0x6d60088823008a 0x262c49d83291291 0x17c71886ab0d5a 0x24d44b0900d11d2) (w 0x14f402280050002 0x19405f8911036a 0x162000c0111046 0x64c2228bed09ca)) (q (w 0x250474541b98cd2 0x6e4420810302d2 0x23a444b83ff08c2 0x1402f80cf1276) (w 0x3b2c2b386d3008a 0x11d42378b010ffe 0x208c000877d0ad6 0x14f405f89110022)))))) (q (q (q (q (q (w 0xdf2000c065036a 0x26740de405f987a 0x18cc388822f025a 0x34943c4877d06c2) (w 0x196306856705ce 0x2fe16a858d1b39 0x33e3f6846f1bcd 0x1314218808b097d)) (q (w 0x49e2ad8126836b 0x49c02c804109b5 0x21246248d0d144e 0x42ec18540418956) (w 0x137c2ae815d02ae 0x3520abc4ab1c42 0x214c77087ed055a 0x183462a8a350f52))) (q (q (w 0x10c444780091122 0x12f402d843d0556 0x223444d90bb07c6 0x155c2ad855d024e) (w 0x9941da88890956 0x10444b800902ae 0x2234101882a824f 0x140429485371106)) (q (w 0x357c09682bb02be 0x104444812709ba 0x12ac44288491126 0x49e24180ec8083) (w 0x22643688a9b1105 0x21246af85011136 0x10444b80c9111a 0x104064888d0aae)))) (q (q (q (w 0x38c0c34041912e 0x3a3c0cb86e105be 0x1ba47898dfd06ca 0x276442f8a830fba) (w 0x222c44288930d62 0x24448860d0082 0xb7a064c82b112e 0x1f7c388879d20ae)) (q (w 0x152c1e08b8d0fca 0x2672071c60d0cb2 0x2c2c12882c11bfa 0x168408180c901c6) (w 0x224c4158e611106 0x1964020888b110a 0x225c00488910c1a 0xdac1e1810a8193))) (q (q (w 0x1e741be8c690b62 0x1f743ef873112d2 0xb0431b860d0fca 0x2394444410b85be) (w 0x2bd43cd87eb070a 0x222c0048891054e 0x14ac32c88970082 0x42c747851282af)) (q (w 0x18dc0ab85f90bee 0x1584442889305be 0x10444580e30326 0x42e44b80091122) (w 0x1c446fe87d715f5 0x3a3c78241b98cb2 0xb043ee836b02ae 0xb7c3588a830c6e))))) (q (q (q (q (w 0x18340dc80e30216 0x10444580091122 0x38e4498885112e 0xe5c2d38d6d111d) (w 0x13140d5803b0c86 0x11bc2958669097e 0xec07c80e28077 0x224430682ff0b42)) (q (w 0x14ac0e3857f0012 0x22a01dc8970192 0xa8c21c818f1902 0x71c01d8883063e) (w 0x196432980c90a56 0x225c00488910c1a 0x235401a403b9016 0x2d8c0e58883107e))) (q (q (w 0xec44b80091122 0x202c46a826c806b 0xc1433781370a02 0x174c44483850c6e) (w 0x223c38e89690f3a 0xa5c3f287dd0fbe 0x220c61e883f1c2e 0x183432c80411116)) (q (w 0xee44b80091122 0x25c6d383610671 0xbdc004889104a6 0x223a064c2c9112e) (w 0xdf45b68361017e 0x1f943ee873112d2 0x2fe164889705ee 0x36946ce8bef0141)))) (q (q (q (w 0x2fc347836105aa 0xb2406485010a56 0x183432c866905ee 0x2fe44b80091122) (w 0x342c31380311b39 0x3c140e680bb0922 0x1a3c74787ed06c2 0x1ebc7488fb1118e)) (q (w 0x1f2c3e987311316 0x28b433784470fae 0x10444588850a02 0x24448860d0cb2) (w 0x33c3124031912e 0x1f4c39887af1d22 0xdac782866d0fae 0x231c3478e8f0a96))) (q (q (w 0x1044458885171a 0x24448860d0cb2 0xd401d8031112e 0x3e40da857e8177) (w 0x1fb416f81cd1902 0x22241c288530c6e 0x1ebc634888f0ba6 0x1f7c3f089690f3a)) (q (w 0x6e401880bb0fba 0x183401a803b017e 0x2444888851126 0x226c44b80411116) (w 0x22245fb889a8063 0x8d43f5880b0fda 0x16042be81cb039a 0x6c434a852904d6))))))) (q (q (q (q (q (q (w 0x222c00488910062 0x4292018c8970082 0x15ac23a80358e3e 0x429201dc7270efa) (w 0x6f438f810314e2 0x18cc3188361129e 0x8f45c68693025a 0x141401d89611316)) (q (w 0x220c30680650a16 0x22444428893154a 0x225c020888b0012 0x411c02187ec8077) (w 0x1834596803b1016 0x244488f3f1112 0x2234020888b112e 0x17a021c89b0062))) (q (q (w 0x22446c487e50e62 0x104596889b0012 0x17e61e8031111a 0x225a021c8970086) (w 0x29c43a405f80be 0x1ec0e28e810d4e 0x2c46ce90470fda 0x78c140860d165a)) (q (w 0x224402f8f3f1112 0x226c020888b0012 0x1b4021882b0a6e 0x225c4248031111a) (w 0x81401d8d6e8063 0x14f475885a1111a 0x4440583a70062 0x10e44b85d31136)))) (q (q (q (w 0x2d444682350919 0x226c0218883154a 0xe9c00886a91016 0x2444888490ba6) (w 0xc429e80411116 0x33ac6c44043912e 0x24448805f86d2 0x220c44b80310a7a)) (q (w 0xec44d40659136 0x2ee41580310a7a 0x8241c185cd0e4d 0x6bc0e483170fd6) (w 0x22e45bc8e6f1136 0x2ec4058325023e 0x224401880411116 0x2fe03288970012))) (q (q (w 0x1e348528f4b0d55 0x403a064c7270da6 0x262c2e68693118e 0x162c30681b70192) (w 0x11c40589751136 0x2fc29b81e30236 0x222c442889301f2 0x14f400488910082)) (q (w 0xbfc021888f0062 0x2e205fc89700ca 0x1ec0e281a706ea 0xa040f187ed1b3a) (w 0x212405d90470a6e 0x1042b080310a7a 0x19405f889b0c1a 0x1ee44b80091122))))) (q (q (q (q (w 0x5fc50a807f0381 0x1ec40583250296 0x225c0328009017e 0x2f8c01d880a80f7) (w 0xbdc25c889b1056 0xc429e884900f6 0xe4a01dc89700ca 0x31246ad84af1df2)) (q (w 0x38e40e38f7f0b12 0xc402080091092 0x14a444b86950b0e 0x3abc17b8347046a) (w 0x223460f86950eba 0x225c02180650076 0x2484388908077 0x2224018853d112e))) (q (q (w 0xee020888b0076 0x223c021c29d1135 0xc429e80091122 0x19644b803b1132) (w 0x1e744aa8c211111 0x2d7430687df0ece 0x10444580091122 0xec44c80310a7a)) (q (w 0x19644d8065112e 0x15bc2b885d30415 0xec036888d00ca 0x10a032c031112e) (w 0xec44c80310a7a 0xee44b80091122 0x223c032874d1111 0xc429e889b0076)))) (q (q (q (w 0x2444880411116 0x9c43134031912e 0x3b7201dc2b105ba 0x11cc312404180aa) (w 0x15675f8f4e8087 0x19663c828d1e9d 0x79a036c009165d 0x304033407b8d9a)) (q (w 0x1fe2ac908880cf 0x307a05cc45d1f45 0x8c85040bb852a 0x1ebc18487a51c02) (w 0x262c2288fad1696 0x1cb47a48f2712ca 0xbfc00387270e56 0x25240558369026e))) (q (q (w 0x2ec411893b1256 0x8c05d89108047 0xa647eb83928047 0xbf4294832f012e) (w 0x8e01181630232 0x25e29e874d104d 0xeec04b813712b9 0x4dc13940978a7a)) (q (w 0x15f429e809709f6 0xcb442a8c8901f2 0x14a41f38695183e 0x24d47d68a7c812f) (w 0x15844a4809f06d2 0x170448a4097812e 0x205c00486951216 0x25c48481491222)))))) (q (q (q (q (q (w 0x2e5c0bb40238046 0x25e294891d0d0a 0x64448880092145 0x1d32011c02307ce) (w 0x2ee09b860d19ca 0x1a1a05fc60d0b8d 0x3f3c14182870cc6 0x30606c80d1092e)) (q (w 0x3152064c2271291 0x1e447540cf83ba 0xab40688031010a 0x42e09283ae81c7) (w 0xc208cc33d0621 0x1d3449a4149896e 0x34020abc9111292 0x5a46d7806f1856))) (q (q (w 0x5de36d89c302de 0x307a0c7ccd30061 0x7e462941918646 0x3d3c47f82091212) (w 0x1a3c65680650c4a 0xab451a898b0f5e 0x362c2a0877d0f06 0x111c24180ed1502)) (q (w 0x26e419d890711ea 0x245430688d3183e 0xc414a80091216 0x6d61b080658a02) (w 0x120c3128cc30f69 0x307c4dc890711ea 0x18340da86810bde 0xa54004890b122a)))) (q (q (q (w 0x24520dac3610062 0xd84004890b0672 0xd720dac1b50cae 0xb2418882150462) (w 0x3d0a0e0c295142e 0x229c60185470a16 0xda4093865f0cc2 0x2434203828b1cc2)) (q (w 0x70445e860d11a6 0x20dc48a8861036a 0x23d4004890b0972 0xa5460f89071372) (w 0x27e434741dd8062 0x1a2432b85ef03cf 0x245430680650d0a 0x23d460f89070906))) (q (q (w 0x242c01882951372 0x22f41b481dd0012 0x245443081b50382 0x28409140658062) (w 0xd841b488bd037a 0x112c5e581bc836b 0x2840ea81bd86e6 0x28643088bd0682)) (q (w 0x32443498cad15bd 0x1ebc39387e51862 0xc1438c89650e3a 0xa2c0fc82bd1212) (w 0xd0c26882fb05ea 0x183443088d3121a 0x6d414a80091216 0x1a5448380a1122a))))) (q (q (q (q (w 0x1940a788170062 0x1eac6188a088383 0x178c5dc878f0562 0x28e46568ec511fe) (w 0x1fe20eec58b0c1a 0x1e744bc8c551052 0x14e413142038e62 0x8241da8e871ff2)) (q (w 0x2fe462a82ad0ff2 0x1cc43ce8acb12f2 0x81630687e50fbe 0xd42105c2951d41) (w 0x120c60187170562 0x16d4112822f91fe 0x28e46568ec50c66 0x234c48682050d1e))) (q (q (w 0x242c0da82950c1a 0x85c10142058012 0x77428e87e50fbe 0xa2c0f481f701de) (w 0x81426882fb05ea 0x704096820b1212 0x234c48681b50142 0x2454004890b10c2)) (q (w 0x1a544838031052a 0x279c0ee40a180ca 0xa7a0dac36906fa 0x24240da88bd0246) (w 0x234c48681e903f2 0xa5448a80091216 0x169a0dac28b120e 0x8bc39a41c18baa)))) (q (q (q (w 0x70448481dd9862 0x28d44c587af1d8a 0x197c33087270e5a 0xda4730837d0c5e) (w 0x24341b78413117a 0x24485860d11a6 0x7dc0da41c1852a 0x1ebc76281dc836b)) (q (w 0x1c9c3968a351316 0x39841be865f0cc2 0x7762c5860d06d2 0x24340ee8ea11211) (w 0xa54004890b11a6 0x28443084070516 0x24540328695120e 0xcc08c41dd8062))) (q (q (w 0x77445e8215037a 0xa2c0da81c105da 0x28433d8327080e 0xa540328695120e) (w 0xce48a803110c2 0x1cbc3c48daf1149 0x1b6c36e8f5100cb 0x4b410481690da6)) (q (w 0x132c56c82cf0622 0x64c25a810304ce 0x339c2b540a18646 0x1e3c4e190a5115e) (w 0x1e8c3cd87a10e62 0x1754484858b17f2 0x2434122824f0412 0x24485860d11a6))))))))) (q (q (q (q (q (q (q (q (w 0x1b7403241198906 0x1a467b816f0db6 0x1fe405082b70232 0x234c48684832046) (w 0x40c004890b10c2 0x9f4191814f102e 0x243460e88f50142 0x24485886111a6)) (q (w 0x22f2032c14f102e 0x205c0c980650692 0xe3c47a4065829e 0x242c469890d06da) (w 0xcc48a80310012 0xca050c14f102e 0x1fe208cc031071e 0x130c632839704b6))) (q (q (w 0x23d42418537024a 0x25dc09681230232 0xc8c10a837514be 0x20dc56780a1117a) (w 0x53c40b886100ca 0x19601989150062 0x2862d781911179 0x205c0328907002a)) (q (w 0x242c48a8031029e 0x23d200ac0330012 0xcc0a78817025e 0x307445e4065922a) (w 0x19601888f500ca 0x205c1b68ecd1179 0x234c004890b029e 0x24540198065121a)))) (q (q (q (w 0x32540b441198062 0xabc36e8711146a 0x2a046c587890efa 0x302c4d841238906) (w 0x3472097c60d209a 0x339c32b87271e26 0x17bc2f98687114a 0x162c241812f0b72)) (q (w 0x48a097c60d036e 0x4bc280853715ae 0x234c48681191212 0x2448589150c1a) (w 0x53c40b8033002a 0x284483401580ca 0x24540198065002a 0x242c0a788170062))) (q (q (w 0x121c7ae40158012 0x19600a89108067 0xc2050c24f0061 0x191c17a411983f2) (w 0x43c07782c48247 0x51c0a888ea821f 0x16c09184de825f 0xc2091c15102fe)) (q (w 0x1f401841919d42 0x240a3885a80fb 0x6d65218680828f 0x14f42a28e65029d) (w 0x30e0618030837b 0x1c7a0e0c24b0061 0x49c4a441dd8cb6 0x7e62868ab883d3))))) (q (q (q (q (w 0x251457d807b1e01 0x1ea44b48a351316 0x189428485030f56 0x19642f8858b1aa6) (w 0x262203dc60d0906 0xf5c02c4203a13e 0x6ce2ae81b2840b 0x1252105c0091c35)) (q (w 0x4940a04225838a 0x8be0e68c808283 0x106a03fc1cd00fd 0x3ac27c42318012) (w 0x3c600780f081d7 0xb211ec38711cd 0x41c014402d870e 0x92e32c8fb08053))) (q (q (w 0x157a127c48908d5 0x9bc2ee4251802e 0x96e15f8f3684a7 0x1954135c32d0061) (w 0x9be15b803084db 0xc20eac1d50061 0x176401842718baa 0x9f62e8803084e7)) (q (w 0xc2141c3230061 0x9040184287856a 0x23e04780308483 0xc2049c0930061) (w 0x2240184095812a 0x21604280308113 0xc203cc0790061 0x7dc01840818102)))) (q (q (q (w 0xa2e190803083ef 0xc2151c31b0061 0x8540184237846e 0x85e10b8030842b) (w 0xc210cc2190061 0x874018421f843e 0x7d60fa8030843b 0xc20fdc1fb0061)) (q (w 0x8fc018408d811a 0x8ee11d8030847f 0xc210dc21b0061 0x9140184295852a) (w 0x9361268030848b 0x16a2018c2490061 0x9ac32942498232 0xade14a8652856b))) (q (q (w 0x4140b5802505c1 0x98c09281a482d7 0xc6406d80b3092e 0x3e0a068c52b01a2) (w 0x21406d41a58d3a 0x98a052c0a504de 0x426c18b8b310436 0x53427042bb8506)) (q (w 0x1f8c3d088aa85bb 0x28d44c588aa85c3 0xfbc0628ee10f52 0x121417087490e9e) (w 0x3942062c60f0772 0x399c13142ed94e2 0xa2c044807d046e 0x286c66085fa846f)))))) (q (q (q (q (q (w 0xe5217ac4ab0a6e 0x2e2217bc40f0a4a 0xbf648087ff136a 0x1ffc17e8e5d1d21) (w 0x5a47e881a485fb 0x258451a8b4b181e 0x6961dd87270e56 0xc5a021c60f0085)) (q (w 0x2f12182c21b1f72 0xc5c18a83610c8a 0x258410e8fa5025a 0xac0f743099316) (w 0xc2e0448e6283df 0x12ac5cd8cfd0d95 0xc6e13586508633 0x237218fc2710569))) (q (q (w 0x9cc3294321824a 0x169a194c26b0647 0x6ae25f81ab0c86 0x2ff2196c1530631) (w 0x87c2e14339811e 0x7ec34f433d87aa 0x61a1a1c2850b1e 0x8437381950a0e)) (q (w 0x83c03a8003004a 0x1ca418381671d22 0x1b844b286db0dd2 0x1c1c3878a210d82) (w 0xafc707836305da 0xa0c45f8f3b026e 0x246448d82730ca6 0xe08188f70012)))) (q (q (q (w 0x2df2010c273056d 0x82466240758762 0x262c5ff8d6b0a7a 0x60a0cac60d146a) (w 0x32ac49e43078f82 0xe2a1a4c98b1b12 0x72418343518762 0x7dc17d430780ee)) (q (w 0x9c4668411d823a 0x14f481c8c5486bb 0xdd65cd8a73076a 0xc8a1bfc6990ca9) (w 0x6844eb43878506 0x35606c80d5033a 0x22fa0d0c4ab1b05 0x2e6a031c0630b9e))) (q (q (w 0xdc7b0438b80b6 0x15e02b838a806f 0x3407781190589 0x8dc5b1438b9366) (w 0x1f404487b9028a 0xc1c3b187fa828b 0xd8449182d10e62 0x5fc3e0821b062e)) (q (w 0x2448c83bb04d6 0x385a0a2c14b028a 0x1e7c3b587e10f16 0x248c1c2860d0f42) (w 0x23dc0a288bf0776 0x4b400489190b16 0x1f42578262860f 0xe3e185817f19ba))))) (q (q (q (q (w 0x51445f82271245 0x245c183838e828b 0x3e40c8830784d6 0x51647b826b028a) (w 0x51446a835d060d 0x28480b81c0828b 0xd7610a8266860f 0x6e20a2c3290289)) (q (w 0x3d3449e438f8c1a 0x11a21c9c60d146a 0x51448f439b8232 0x8fc0878262874b) (w 0xb5211fc07d0112 0x7dc0ea8fa906e6 0xa7c20342d590ca 0x219416a8fa90682))) (q (q (w 0xa7c094836e853f 0x1c9c852429f85aa 0x1aac49182d58726 0x42dc09681350262) (w 0x246c46b81251072 0x23dc1dd83a51032 0xa7c00489190646 0x1e2c7944341803e)) (q (w 0x380446389410e06 0x1e7c3b587a90fc2 0x40140db87a1146a 0x1d342a5860d0776) (w 0x16ac33c8ec886df 0x9c434f83b10c9e 0x248c1b7891703f6 0x246c46b801f0682)))) (q (q (q (w 0x2448c83a51032 0xd0614f832311ee 0x14dc0e282a1034d 0x42dc59e82d4875f) (w 0x214c3fd83af1072 0x3ea41c986d30f52 0x235c306874d0a7a 0xe9440c891b10ca)) (q (w 0x1e469743af8776 0x98c13780a70773 0xefe0e286830d4e 0xb5406e813516ad) (w 0xefc41c812b216e 0x3ea43fd83930da6 0xebc29e80f918b2 0xa7c1a089230e9a))) (q (q (w 0x235c19188f70776 0xe9440c891b10ca 0x306214fc0091232 0xa7a16ac36b0c32) (w 0xf4c3e0429f8506 0x12ac71989d709be 0x16620a2c145120e 0x40321a0c5fd03d6)) (q (w 0x156402c43938a8a 0x146c11a43af8336 0xa221dfc5850b02 0xf2e0fa80a704de) (w 0xf3630181f50b4d 0xf8e03e808904c5 0xf9614582370301 0x9120eac1d50661))))))) (q (q (q (q (q (q (w 0x166a198c21b00f2 0x586151821b02c2 0x756151832703a9 0x1032193c3a5120d) (w 0xa2c78f43efa12e 0x2a405b805887fb 0x16205bc0d701b2 0x2dc06bc4970922)) (q (w 0xffe1048be881b3 0xf2a207c2b32075 0x10d424d43cb8c06 0x29c06d8b810512) (w 0xc9e19388188513 0x50e0c1814307c5 0xc2209c2cb0401 0x9bc06d441b843e))) (q (q (w 0x3d8a212c1c5014e 0xf7410f807902ba 0x19f4091832a8863 0x98a091c46d11aa) (w 0xcb2042c079010a 0x3c6c22a432b8516 0x54c04a8a1509be 0xee2196c4ab0516)) (q (w 0x42c02c82630152 0x10d642790148217 0x341221fc1251ab1 0x105e02581c5082e) (w 0xc5a08fc11f04c5 0xa2c0a9832b043a 0x12ac46a833e888b 0x12fc20884fc867f)))) (q (q (q (w 0xfec09f808d0866 0x12ac1e88ca70802 0x16209fc00f0746 0xb3c1ae43fb958e) (w 0x9a6189831704d2 0x203a0ecc54703b1 0x419a1aec8bb0652 0x320a208c7310e22)) (q (w 0x1e243d187e51952 0x151c23889288867 0x31ea223c36917da 0x24043ff89b5090a) (w 0x116611388c88897 0x14f415684170ffd 0x24040938c03089e 0x49e00789350c1a))) (q (q (w 0x1cf420bc7312149 0x10ce5f685170866 0x1eb41da8a9d1011 0x10b462686251a0a) (w 0x18344648433083e 0x24ec0c9893506da 0x240424184ab11d2 0xf5c75e84e2889f)) (q (w 0x107c6268ac700b2 0x19a415f8369088e 0x12ac474893b0326 0x3412223c9011292) (w 0x10c42254205840a 0xbdc5f682630a8e 0x64c3348501083e 0x38f441188e91276))))) (q (q (q (q (w 0xbdc626820485ef 0x111c4648ac70d06 0x208c2558669089e 0x268a102c9491c7a) (w 0x1341cb8c970862 0x1cc454e90a50e76 0x26c43c48781126a 0x150432f856b0896)) (q (w 0x240424182050816 0x208c49d8501098e 0x80a026c9491c7a 0x39041b4812d0a7a) (w 0x115446486571866 0x78c17a8e4b036a 0x3c25580010502 0x252434d804d036b))) (q (q (w 0xc5a026c5610a02 0x2a7458a42038506 0x15ac26f8781076a 0x14f4482848302ba) (w 0x12ac6af8db7072e 0x8162558a27001e 0xd841b48203101d 0xeb440d815d06ea)) (q (w 0x2440e84ab1c52 0x1f9c15680d48407 0x2fc51e826519e2 0xa0c40783690b9e) (w 0x80c1d982710ca6 0x207440a860d0906 0x14f425580090ac2 0xaec45d40bf80ae)))) (q (q (q (w 0x33c1b083690cae 0x2d9447d88f906ea 0xeb40ae84df076a 0xe5c29e84ab0012) (w 0x1e245458b9a81ab 0x120c5b2856b076a 0x173c23083fa8407 0x80c47d88bb0c1a)) (q (w 0xecc13886530506 0x14f4255800901aa 0x35671e80bf072e 0x7c412c825f1995) (w 0x100c22d80590442 0xe1c13983d31a2a 0x81406a85911cb6 0x1b1472580f900ae))) (q (q (w 0x357c6db89d71ba2 0x140402680090956 0x5dc397404d801e 0x86c7b141f18156) (w 0x6bc1fe407980f2 0x89c4648445040b 0x1b743888b4c8443 0xfbc48742598e62)) (q (w 0x1d4416182c11a12 0x1b1c0708f6884bf 0x1044852816916ae 0x1bc39886dd0dd6) (w 0x15ac67b878900d6 0xa0624181032046 0xed4055836910f5 0xaee73284e11192)))))) (q (q (q (q (q (w 0xaec62685910441 0xf8c13188b1126a 0x3e463b84ab0222 0x14f45ce88c88443) (w 0x24ec480828103e2 0x30e466641f191d2 0x7c40008591068e 0x12fc07c82211046)) (q (w 0x15844a4869b1ba2 0x7c600784ab1082 0x7c2110c4ab0b29 0x13428088410a16) (w 0xda4195882e83e3 0x98c0a8837506c2 0x9ac088883b0646 0xaee004883d063e))) (q (q (w 0x3ae02c8d1501d5 0x68467e85911cb6 0x12ac27e85890256 0xaee15d88448587) (w 0x233415982bf1519 0x6dc83742f59006 0x1fc43068375018a 0x1a44461835d1182)) (q (w 0xaec28282f5044e 0x60403b81af0656 0x98c1d98151083e 0x4440ef832307c6) (w 0xb0c0b1831f04d6 0x374429e839701f2 0x12ac6af8db713ae 0x131c02681f10012)))) (q (q (q (w 0x208a026c00f0a02 0x27aa062c4ab1f86 0x89c19a8e95020a 0xe543e441f186d2) (w 0x1ffc21882628577 0x14f4626824f072a 0xf5c15d82628587 0xb0c6828e2f163e)) (q (w 0x57c34184ab210a 0xa142d342bb843a 0x24ac2c781f50587 0xdcc57985ef0be2) (w 0x7d600782bb06c2 0x26c41b2854707dd 0x7d449a81270226 0x252432c81f11192))) (q (q (w 0x24ec4808483018a 0x24d2089c4ab11d2 0x14f46538949053a 0x37944958a8518ee) (w 0x140c4208113008a 0x14044a3850d0a12 0x80c4134113809a 0xf2093c53d120a)) (q (w 0x6745998127044e 0x3cc413282410506 0xaac5cd864d0ca2 0x15742ad815d0d32) (w 0x158408d89a300ae 0x12ac6e88d5f0012 0x275c07c8db7072e 0xa7441d403d801e))))) (q (q (q (q (w 0x15742ad88450556 0x36dc004803d107a 0xf60078d5f0a7a 0xf202bc2730d69) (w 0x158428080570a1a 0x80c6dd8d2c807b 0x3e402b803d1206 0x36dc4eb853d072e)) (q (w 0x3c2b085011abe 0xac40158418807b 0xc0c55e8e0f06c6 0x1c74388837d0706) (w 0x193a015c2bf0e62 0x676141812784e2 0xf6089804d0079 0x3c1b082691e25))) (q (q (w 0x99c1678312809b 0x162089c00f06e6 0x46c40e41f18ab6 0x46c41d41f5907a) (w 0x208441342039036 0xaae2ae8b4884d3 0x245a15dc5731231 0x94448b42cf8556)) (q (w 0xdd45dd806285ef 0x246c30681b71e26 0xaac12882f71246 0x36dc4eb8dd11346) (w 0x2415d84ab1abe 0x145439e8ced001e 0x64c01e85010cd2 0x248c14e82ce80c7)))) (q (q (q (w 0x14f411980091232 0x3c6af8db70aae 0x18e01e850100c6 0xda44b290a70691) (w 0xb3e1ac83ca8577 0xbde3cd87dd17fd 0x214131803f0511 0x69c0d483b90312)) (q (w 0x9bc1ac8255038a 0x3aa01fc00f014e 0x68467e8e5b0746 0x37442c484fd0256) (w 0x242558db713ae 0xf3410a8112814f 0x29a075d09b062e 0xcaa031c0630a02))) (q (q (w 0x89c1ba88bf06c2 0xc7c48b80091232 0x3e40a28e331246 0x274c25589d71ba2) (w 0x15d41f18d8c8227 0x3744328811104c6 0x9ac2558d5f13ae 0x44c0314145801e)) (q (w 0x98a031c03d0a02 0x12ac792826119f6 0x44e01e8063123e 0x6a615d836914f9) (w 0x24d454d82559192 0xf448f89490226 0xeb4258411380c6 0x2a447258db704c6)))))))) (q (q (q (q (q (q (w 0xacc39c85f11256 0x140434b80d30ffe 0x251c01e891f0956 0x18c4a480630226) (w 0x36405182628227 0x28e04281d11702 0x28c06d80a900b1 0x28e04281d11f9e)) (q (w 0x208c0818a9b08b1 0x247c08980a99082 0x18c4a48063007a 0x23240d4893481b3) (w 0x12ac4568e651162 0x18c48f80d90aae 0x155c48f40db807a 0x232201ec063007a))) (q (q (w 0x24ec01e8e650212 0x210406d894701b2 0x18c4a480630226 0x18e30681e6807b) (w 0xb8206cc07b1035 0x17d41478f510082 0x3b43be89c30cc2 0x15ac4d8904d1f7e)) (q (w 0x277413140db8c1a 0x3424615816c8227 0x15442aa834e83a3 0xa2671189a283cf) (w 0xaee255843f1739 0xc4e758827104a1 0x33f219ac00f1abd 0x154504412f825e)))) (q (q (q (w 0x28d43d78d871e6a 0x18bc32d865d0bf2 0x2ae4570877d0f06 0x24042418a811b92) (w 0x252202ac8e91276 0xf9c000892b015e 0xf4263893500aa 0x4fa02ac8e91276)) (q (w 0x31fc13e8c4d0ab6 0x4fe5308e0e815f 0x1ffc4da84851671 0x40c06443479202) (w 0x2ac4a440c99046 0x240454087890e62 0x6d21a7c03d123e 0x6d629b89490d36))) (q (q (w 0x6d44a386d11291 0x324420834f007a 0xcdc0708e8c8193 0xe0c27a816f051e) (w 0x40c1be8121032e 0xa1c5678a1881c3 0xfc025855d0216 0x3c0e28537158e)) (q (w 0x12c56e89468097 0x429434d86ab01ba 0x1e2439888e91276 0x2404540877f12d2) (w 0x1bc4a4803d123e 0xd1c27a816f0092 0x1c4437580e11082 0x2a043c487310dba))))) (q (q (q (q (w 0x23a448f89010906 0x2c4a025c03d1276 0x14e035816d00a6 0x14c35590a51291) (w 0x2324025810501fa 0x2a043c487310dba 0x24ec474891f1202 0x1544a3404b807a)) (q (w 0x232402580af18a2 0x12e48f88230192 0xdf42b38daf1381 0x288439787890242) (w 0x14e36a86db0dba 0x15608190591c1d 0x2b3a057c00f04cd 0x3c20340c9801e))) (q (q (w 0x42e0078a1881bb 0x10520cbc00f0f85 0x3c21341b5801e 0xcde0078c3884cf) (w 0xdca1a3c00f08fd 0x3c353434f801e 0x69e00781a686b3 0x5ea0c5c00f0315)) (q (w 0x3c3dd417b801e 0xe5600788dc86e7 0xa6a1d1c00f0d5d 0x3c1c8429b801e) (w 0xeb600788f28723 0xcb2190c00f0641 0x2a4025400f801e 0x79c14440a99292)))) (q (q (q (w 0x12c29884ab03b6 0x3cc430b41db8152 0x2a40258f251e46 0x2e7c09f41db83b6) (w 0x12fc15d80f91192 0x14ac255803d03ce 0x1a5c06941e78096 0x1f5c3988e910ffe)) (q (w 0x79c49585f10ce2 0x2a40ed89470a56 0x5c2054c04b007a 0x5c05440d3872e) (w 0xcec1a2404b8096 0x2a62558cfd176e 0xcec6718dd10441 0x5342558cfd176e))) (q (q (w 0x79e08883e283b7 0x886025828b04a9 0x6543be81bd0ad1 0x53411081a91192) (w 0x24d4241804b007a 0x6f648f89011292 0x251c0a680a903b5 0x2524025893b0212)) (q (w 0x98a0edc1bd1082 0x1712110c3dd0616 0x191411084e307b6 0xfd418b83151476) (w 0x23240a9828b043a 0x6f60de804b03b6 0x76e49a81a91291 0x18340ca87a9081d)))))) (q (q (q (w 0x76c00788c8832b 0xb72007c04b037a 0x25413e8a1f189a 0x6f400783d10096) (w 0x3c4e9804a801f 0x12ac0a68c4e801f 0x5f408683e2837b 0x33f463a410d8302)) (q (w 0x58c5db84ab018a 0x3e025814d001e 0x384a025c34f01d5 0x24e449b8925152a) (w 0x1ec46040c58012 0x35425e41db919a 0x1b1407c8321024a 0x20f42558a1b0a6e))) (q (q (w 0x1b7446f873101c2 0x1e2438886eb0906 0x35600489311502 0x314070c2710c99) (w 0x2449c80d50d32 0x36d458a40c58ac2 0x2e6c67e83b50676 0x13d43c0812d153a)) (w 0x35625584831502 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644874441),(1,5050874626229339815598087878189081),(2,136354811420724),(3,1491011),(4,2040039),(6,125357748543540),(7,16644759605),(8,15369576601),(9,4612235516959246426132),(10,139104932773974),(11,15101255881),(12,127008962437172),(13,69826370789398),(14,572025880340955191),(16,16711753780),(17,9335079445721493610551),(20,1878030183618002949),(21,130870131146934283781185561),(22,32039854985043498058162197),(24,1044931881714614408),(25,202317387866129),(26,96718751519596099962241090),(27,14429528197),(28,563003285842878534),(29,13578190807412156809261),(30,14429167669),(31,76472823222872197974696081),(32,32039153918684608174850087),(33,1657384043413102665),(34,138555109974217),(37,76473118411300978552045718),(38,122108297007137875464896575),(40,21103644618595826687070105952500203549),(41,46691709480437441972046045952157655065),(42,2029380554832897818632),(43,138555177042121),(44,14631420108),(46,314474552821523216905643147336),(47,69825901346871),(49,4686022493257306079294),(50,16980295766),(51,7637843850511506276487),(54,1121520016971981000),(58,125908510998661),(59,101165338599559),(60,891813341600817287),(61,314474552821523216905978585154),(62,10268778631),(63,1153045214430617745),(64,13490004103),(65,563009331210412054),(66,9799082121),(67,170158797820741757707687475583432677031944),(68,10268778629),(69,14161658060),(70,13490004101),(71,10268844169),(72,4686036000754431860761),(73,13490069641),(74,13490135177),(75,9445872501804441862332),(76,1139537709519003701),(77,1445725305884565583),(79,1139537705760907317),(80,1044936280432214152),(81,74961702832821664457310353),(82,936843840987472005),(83,9187469458833348427829),(84,139103590604950),(85,21475876919),(86,423386198627786759),(87,12483674284),(88,139103120875677),(90,38387195225429857884610585),(91,539804727765020336780639010951),(92,1044962122311278799),(93,4685936913317500477465),(94,932355636938809479),(95,22747106056727883076950278952936356078244394868760),(96,344406965955945965054546257237442011660420),(97,136904297742360),(98,5050852365976213202503313966669849),(99,8389402701),(100,139100905914525),(103,4686022490508392906822),(104,4564037390035979725790777510559880),(105,887277852981764188),(106,76472490627476736696328212),(107,123709689569425),(108,37886081120604410253186155905529954328),(109,314468810313190573576662155318),(110,139100905914420),(111,15101288644),(112,17181909221),(113,74959304431815865608011825),(114,81922609938484),(115,103365100068916),(116,3579091739247999762454),(117,76473118411304277154128022),(118,4685968444013859700798),(119,12013690932),(120,8560320698770512724020),(121,1351806),(122,4501446951832146821140),(123,118208037281844),(125,423386195674996755),(127,314470321249072618537153339414),(132,4686036002953455116317),(133,9445872497403912134830),(134,828750302903738518),(135,828752501658509364),(137,999917328266313860),(139,10000425012),(140,15369281588),(142,846777895284154420),(143,84122639941766),(144,11807303344999421419545),(145,9482765982802283536436),(147,140754200338616),(148,10000310324),(149,5756068780064155664437),(151,9150553449942435963012),(158,21104029974474776529288369846882811928),(159,4612235508163153403924),(160,119860593139845),(161,828750302635286676),(162,1121520017039089817),(163,1121514518138265747),(164,125906699345972),(167,14362550358),(170,14832746653),(171,1117019165787144265),(176,118209782014004),(178,37782732329137192953372745),(181,93097618525725993520513029),(184,563006585048891460),(185,238071380262967),(186,583945312973955005568754307003337012330514),(187,71282427402458384919758670520064876564),(189,990902429678772372),(197,517521505343009488080813162653),(198,1126023616599310493),(199,17181909193),(200,16711983288),(202,532369834232599731896362737681),(203,1139534414272954502),(205,140752589643936),(206,140754200338615),(208,1035946125218201734),(209,66800826099900788803485832),(210,53337362661721470052351965207006969862),(211,9335043388883103547537),(212,968343745785684021),(213,5111741693517569842290523328643125),(216,138555177050236),(217,14430101639),(218,113809252466820),(219,495452590638014509),(220,93394205601235259647254594),(221,932349587209011350),(222,136353871921305),(223,8191250689517230866567),(224,1044936279761125512),(232,983009018693486864887382687748),(234,139100503253044),(235,6247244621162274576897000062631940),(236,572010484359356478),(237,4624840037589723771704917541535798),(238,122408351476000664844861506),(239,548888),(240,123709487816756),(241,120959769223302),(242,572025879065829424),(243,10268876937),(244,9150080509851571134526),(247,1315106069726666773),(248,122609976590540),(249,4612172462716038299684),(250,1035909834756816920),(251,11074052148),(252,563017030140821533),(253,15369281669),(254,572017631386066966),(255,563009330606145553),(256,846777896962129972),(257,1026902635367858200),(258,8228216235809987305608),(259,4612149944717901332500),(261,1121518367436030152),(264,1324087980348203014),(265,10537312308),(266,12282355879),(267,11745419399),(268,15503581351),(269,12282290311),(270,15503646887),(271,15503515783),(273,125907571548307),(274,923348435066822791),(275,69822679785492),(276,4726370945686250496046484801396886),(277,175934075437110),(278,5699666615676275420161756730138644),(279,123709823770769),(280,71939609689777462985670839),(281,138555176222816),(282,123709689569481),(283,1049439328760152201),(284,563006585048571940),(285,12416491657),(286,32039854985043498058162180),(287,1049439878515859508),(288,15637881009),(289,436899197472710678),(290,828759099600830600),(291,2576128494085140552795318022184999),(292,1044961022799544372),(293,1720550988039823407),(294,1044936280432230536),(295,6510329873),(296,76473745596118427185119285),(297,269902968419197943425664499761),(299,34088551882774),(300,15975704617827302613017),(301,122105418738548292855365654),(302,1711436586065436741),(303,17614096554156082378927501117394984980),(304,16979828883),(305,9798992004),(306,126457260597391),(307,828760199649271860),(308,81922072215576),(309,16711622809),(310,140754200363161),(311,11879686289),(312,16712016101),(313,16712016073),(314,8744788131264694026292),(316,3547327),(318,15638257865),(319,1391681011582771229),(320,21103644608692306741771490870713098265),(321,16711622839),(322,15638257893),(323,11879702673),(325,12416639129),(328,1612464595372122159),(329,1612345296145604655),(330,16711622708),(331,572025879065829438),(332,14765154356),(333,12819341489),(334,572025879065829470),(335,9335174020761832390743),(336,8191183131675536392342),(337,12416639028),(338,999920074092650643),(339,1878069771338424340),(341,125909048418501),(346,16712007833),(347,16712007732),(348,6491133676272589314955955927425044),(353,1062976521022226596),(354,828760198978109492),(355,572025878663061559),(356,12282388532),(357,12550823988),(358,68725987065947),(359,1139536611417235601),(360,1945624864925204542),(361,1026944425064693846),(362,1720444885033345071),(363,623989789994527079329942306869),(365,32039153918684608376176679),(368,1927610466415919174),(369,21104009714350814036896410072613355542),(371,4685968444013859799102),(372,695754342191677219317937004573),(373,141302278365373),(374,14905446623357945921556),(375,8376890211578125316253144548843529),(376,15100780691),(377,101715899752500),(378,819734305474781204),(379,125735074465981762988990558),(380,1860043277463117903),(381,846777896022474804),(382,1117002668414910489),(385,1396172513025081391),(386,9150440845656489779332),(387,70126183868684796527968390),(388,124830114099735461374967895),(390,4685909891718528278550),(391,572024230267830320),(393,9335174021313736146997),(396,69521167628617264081068182),(397,17181909145),(398,101717107744820),(399,16711983257),(400,122060220375189),(401,16711753912),(403,123159664394264),(404,16711753881),(405,8486470657790193361049),(407,120960373170228),(408,6789226074624954081415),(409,1720444882952609847),(410,14899970263),(411,981902929958609095),(412,101165338624145),(413,16980353230),(414,1071984270166794375),(415,118211258556468),(416,13134644785966536368173),(417,15504023685),(419,990907380098187316),(420,15237978961275870044222),(421,1540284404982276118),(422,99143871261569238289686598),(423,12819292332),(424,1031442522436575284),(425,226505905651804),(426,828762946817654836),(427,139103523020852),(428,8191178622027387027601),(429,115154243088435036375621705),(430,1121496367605661720),(438,2576128494085509496685640802541593),(439,21103644623549703239208749392168427524),(441,127008492937348),(442,7932775561465114173502),(443,115461875507252),(444,571987392802979860),(445,112713432015001),(447,1135044010866114744),(448,563003284634714141),(450,13208440770560141221961),(451,16711753911),(452,262474421489161483201370275844),(453,900804048046940212),(454,63140865403073974915611321311773081646),(455,93394205601233060422672450),(456,574473397533615120672154124341),(457,103367843513969610435272711),(458,122060220309636),(461,1031425482019733556),(463,1459208065542299657),(464,99143871148963304418385990),(465,113809722351750),(466,123155570753623),(469,846777896961876020),(470,123707407442073),(471,1153045214631919776),(478,12617996332615961337863),(479,1153045214564786336),(482,123708212748441),(483,828748653367820424),(484,122060220711059),(492,14899929223),(495,1035945575865450695),(496,963883583378350214),(497,10268852361),(498,1049439329229938838),(502,247727118241415188),(503,32039854985043497655418929),(504,9445872477611964604468),(507,13578406980197492211757),(508,4685968447310246895654),(510,968374535937269896),(511,13208620918393862283337),(518,15053020595190753755202),(519,202317522280465),(520,238047824551956),(521,846779546632224820),(523,238071380435050),(525,8560329678483184746631),(526,124832438024648248009498678),(528,4612235513113841639501),(530,936843840786145416),(535,15827761329387862564876),(537,21104009714350814036923436069095489564),(538,6491064351629762090307312567918598),(539,554659404659050867546205044872),(540,120960373202996),(544,118211594543287),(545,70126146921143557438939268),(548,126035128822244115048996883),(550,2693539900480882352136),(552,1860056470931497033),(553,9187491968584946090036),(555,128452427041132916653998094),(559,3800358072196891090951),(562,118210989957172),(564,828762947757178932),(566,120960708714548),(585,140754468184116),(604,139100570230836),(605,14362132566),(612,9335097462319832473652),(619,3800466178930926551087),(632,124826092304153396034289690),(634,3579082725447514112020),(637,9334737104521325355032),(649,262472305979671133941301526556),(652,8412661163494734856244),(655,125909182669001),(662,1044962122311254214),(663,8301958157414907936913),(668,103366442246196),(679,12913288357382778961998),(690,563003286044237904),(701,81922609283096),(705,139103053660188),(708,702645114753835061),(710,1031425481684066356),(712,139102650998985),(718,138548733771828),(719,950360687451996212),(720,136904768413748),(721,138546787024920),(735,572025875844210708),(743,64987511328579828742283317),(749,69952773394358380187960934883754450966),(753,7220787912409933663549492291813412),(755,1022608598670229528097451335705),(756,169328750534692),(757,563006585048571949),(767,7464233776522707283905759834374210),(768,2150175606163202342116095919628313),(772,138554371571884),(781,7895769470131730047029),(782,16040706222),(783,8486466112951899578421),(788,60480387940400),(789,9298280535364602503316),(797,900789751375331395),(827,9482765988851342614706),(833,12282208403),(837,419274401176634167214271959876648204181524),(838,1022608598670481767612419940439),(840,7181353014),(846,730469250679269274514310184966),(848,1769950938648330244),(850,1787965337157812228),(852,16980336836),(853,1823994134176776196),(856,1878069770264682516),(861,21763099804354644795244548),(862,59489890207579233004888689874076631056),(863,2150113698883855842732078723547140),(865,3350793),(866,139102650605702),(868,1540300897656692758),(871,108210298300759652438523911),(872,69827377725495),(875,1261037034399662085),(877,3514649),(878,3547417),(880,3318043),(885,3547421),(886,3252517),(887,762601289780493551067883315206),(889,3252519),(891,20771337599841348607198328976205774877),(892,1540282755446136851),(894,1783483730447679532),(895,14499618272979467206722),(898,12876304794493026664514),(901,1315106069726666765),(904,3547445),(905,136904767946776),(910,3547447),(911,14942340130748496445506),(920,3547457),(921,3252549),(924,69827377856560),(927,8032705751221024315005589015511069),(930,180877045629008),(932,3514697),(934,572013783833829449),(936,14610298737421724516418),(937,1878068121400131634),(940,1544801748974714930),(941,3318111),(942,139104932864148),(945,21475344401),(947,3449175),(949,3514711),(951,648587620473053204),(953,307041169708493862060008423452),(967,3416421),(968,3449189),(969,3481957),(974,3449191),(978,1396163717401862163),(983,3481969),(984,9298203974172413665476),(996,136354073264332),(998,9445872501804441862304),(1005,619044981234851520566003335322),(1012,6789090951241090170896),(1018,4686035996358532849689),(1024,60149631014555694454841399),(1027,69827377799230),(1028,1477231810236194886),(1033,9445872513899271258316),(1046,1585320401457242185),(1049,7139717697535322614285582689419268),(1055,572025879065452597),(1061,238718269719232532),(1075,14942159953224739758086),(1084,247727118509875222),(1086,1040455223410835663),(1102,10330505474288394600455),(1103,123709957996701),(1108,14698127508),(1111,107607384908447333017559113),(1123,210015244632123),(1130,10268876852),(1132,391843407707971604),(1137,1396185707164614678),(1141,136349240836228),(1151,32946955232168386186657838),(1177,1013431976714641553),(1184,15089828501747556081668),(1186,208915598770235),(1190,12618036868861838114889),(1192,2892057),(1195,1720444885033271358),(1196,391843407708004377),(1197,4058770140507771895876),(1199,3468379728163981434902),(1200,3383639),(1201,7379161553578062700611),(1202,3383607),(1203,2287643992258225815572),(1204,3416445),(1205,3121505),(1207,1071984270166614182),(1208,1720444884832018494),(1212,175930383720465),(1213,1860056471401062422),(1216,1139548711078707401),(1218,16846127252),(1219,1153060609539670164),(1221,3383679),(1228,3121521),(1230,1387137825643929625),(1231,1387154318519672857),(1233,10537312390),(1234,1612349146651205702),(1239,3137889),(1240,4686022490508124471376),(1241,12416393268),(1243,33249260523596731722121289),(1245,1153022671891005494),(1249,3514721),(1250,572025879401316414),(1251,176478126587984),(1253,2629941),(1255,1932097572764876880),(1257,15101255833),(1259,14765711508),(1260,1927609366165757972),(1263,1720444884831944759),(1266,11363649242107861958661),(1268,4612235518061979672614),(1270,101715295805468),(1277,3023207),(1278,819739254820618292),(1283,226505905651792),(1290,905324690440110213),(1295,1044947826982305928),(1296,3416373),(1298,436896997912944662),(1299,118211594494087),(1304,15385071001762416197637),(1305,1013396238090027144),(1306,3383655),(1308,1720444883154198590),(1309,950360688727212182),(1311,4686036001307274756144),(1314,1396185707164614694),(1317,15237582613719651172374),(1319,269902968640626434001976442908),(1329,1711437685778554909),(1330,2951807853050911178760),(1334,828762946816958515),(1337,14899929238),(1338,14899929235),(1339,3121463),(1341,572025879065829446),(1342,3375166),(1344,193520556802121),(1347,2951807853050911162376),(1351,14499438108649850052614),(1352,125908846616709),(1357,15101255863),(1358,3449161),(1360,3579091732649990471688),(1361,3137847),(1362,4685936918815998140441),(1374,169328482099236),(1375,11990861078954968186946),(1378,3800421130838347137049),(1381,175930383720496),(1386,3121495),(1387,7895909108658213396501),(1390,208915733127260),(1392,563009333559525456),(1393,53332622934078),(1395,572025878662856733),(1396,14093426709),(1397,34088417640468),(1401,68727664902206),(1402,68727664902192),(1405,208915598884909),(1407,2576128490155799620174094440710188),(1418,1477234008990990404),(1419,68726255329297),(1421,59380138213393),(1423,137453853434013),(1425,32644723813294625893433412),(1435,328796859336409105),(1440,1013429776952729726),(1443,572025878663102551),(1445,3449113),(1447,26389956968468),(1448,279249566853939220),(1451,1002816059322052934992117514246),(1452,1261048031395127301),(1454,1720444885033345118),(1457,136904768413849),(1459,6789122479188066942992),(1460,4685936913317500231697),(1463,136901614051380),(1466,572025878931554359),(1469,123709890215964),(1474,15237506057473788264470),(1477,1153045214430617760),(1485,14430027926),(1488,136904567234744),(1492,15237474527328594370598),(1497,828754151395762311),(1498,572025879065829414),(1503,1153045213423935648),(1505,208915598884965),(1507,139104865722574),(1512,1585320401457348681),(1517,4686036004055449993264),(1524,13208364209365737611302),(1526,307041169708493860410606764060),(1528,202323562160225),(1530,572013783833624593),(1531,38387195193896963441631249),(1532,1612349146651205670),(1538,828762948696850495),(1540,123709756670112),(1542,4685936921015491215398),(1545,139103322128532),(1551,139104932864184),(1553,29140413972516),(1558,15053020599039849799746),(1559,1139540462862303411),(1560,1657385142790660173),(1562,1396149973036507155),(1563,1585336894333083677),(1568,25502392427),(1569,7248412720),(1572,139102315454665),(1578,1612358492500041798),(1580,328801257382903825),(1585,1603350193733673028),(1588,208915733127269),(1590,1878069771003273284),(1593,563005485268828233),(1595,136353871487108),(1598,4685936921015491158054),(1602,1459210814321369092),(1603,1603340847884836932),(1605,168797668150216573936684183442075429158916),(1607,140754199715892),(1625,20771337609745775394498664061647290372),(1626,1044945627757215825),(1628,29059178555),(1629,69827176415294),(1639,238045945315336),(1644,563005485335937092),(1645,8191340761509778399374),(1646,1026936177184374916),(1647,563017030140936221),(1649,8412697197792869286036),(1651,122408425186410819356295234),(1662,118211594543254),(1664,8032705751221024314995693410861085),(1665,1661881595122647120),(1668,14647043593583743614985),(1670,118211594543305),(1674,15436906723),(1676,4685909891718528237593),(1677,123708548292741),(1679,572025879065509936),(1680,136354543149262),(1681,16040706225),(1682,4686022494356415168604),(1684,1720444885033402462),(1686,138555177042104),(1690,4612140935870990065712),(1691,1396185707164639254),(1695,3456759802610970293228846808983953707041439748),(1697,1117012568382750917),(1702,8377090783557078043459013038497862),(1704,1153045213558153369),(1705,4686036004056188289104),(1707,197370861035621),(1716,572025878663118877),(1720,3579091739247999860758),(1727,202317388062737),(1728,16040706239),(1730,13208364209366677250121),(1731,1612345298024783945),(1732,1720444883556876350),(1740,1121496924476006553),(1743,9335174015814433439892),(1750,193520556679197),(1751,1585320400316342301),(1757,1135044007711178776),(1759,1603340847884836900),(1761,436899747497435158),(1764,68725986926665),(1765,12617964804669589348377),(1766,122060489285767),(1768,14765670533),(1770,10330568524685056909337),(1771,16040730801),(1772,572010485298888759),(1773,235860210229328),(1774,168797668150216573936684183444274720972806),(1777,124828380101258145113555031),(1779,1013431976714698897),(1782,309522188385939315482914406444),(1783,563005485268672541),(1785,125908175888532),(1788,139102650605716),(1789,238047824592916),(1793,208915598663771),(1799,169328482099220),(1801,1711437685778587740),(1803,1720444884832075831),(1808,14899929286),(1810,11437553330685045284889),(1811,1914090322020401200),(1815,1040453574143393927),(1816,1540282755445891091),(1827,9445746397715199426717),(1829,14765236371),(1832,222122824515639),(1835,140754468610253),(1836,1612345298226176079),(1840,69827176546359),(1842,122060220588185),(1845,124832438024650445891747846),(1855,15237433991081979469849),(1858,9298185933927125401654),(1860,6789122479188066500624),(1861,123323420585954960468361245),(1863,1720444883556851799),(1864,2621457),(1874,1365185175439622160390),(1876,96717976684280812919078967),(1878,311992929976338370547801489474),(1880,139104932921569),(1882,12618036865013211799574),(1885,4686036001307275001936),(1887,202315508604967),(1891,14647106643980540108804),(1893,193520556818509),(1902,32038674285319895036256262),(1903,3800466180030908145686),(1905,14093884489946423287870),(1907,262470492037476332790507159556),(1910,15089733919008555704326),(1913,119687567288493311217205314),(1914,120959769190533),(1918,1071984270166999175),(1920,1720444885033345086),(1921,76170813038785297184989271),(1923,9298059801251722043479),(1924,8560226112736668483719),(1925,202317522141229),(1926,12101528030949210136644),(1928,463918594066161671),(1929,1819524075560099884),(1932,1044961022396932260),(1943,124826276812127629019258942),(1946,33551491928950896100589612),(1949,391847256133115929),(1951,572013784035156041),(1952,4685968444013389733913),(1954,226505905651785),(1956,1445703312832929799),(1963,8296352310013454361379438493581316),(1964,1153045214430568593),(1969,7305658333200229924999),(1970,100615448461438),(1971,13134568224772870938629),(1977,1819512527802261548),(1984,1657385141381210181),(1986,59243416400319521383055493),(1992,1044961022799651021),(1998,1387164214124494893),(1999,21475344431),(2006,15237582618667453587518),(2011,1013411083510292628),(2012,136351724003460),(2020,1044949476249731207),(2021,81922072412184),(2022,136349710737540),(2023,1117016417277452433),(2024,1261055728110739476),(2025,136354543165644),(2030,138554371514557),(2033,1044962122310926447),(2034,37782658546666145734770756),(2040,463924093772226582),(2041,1612345298024587311),(2048,70126184003803232857030790),(2050,13208440770560342548553),(2051,2150158273491163044391430960373764),(2054,12618036868861837647879),(2063,193520556802065),(2064,103672178258014780550602846),(2065,40133852299281),(2066,169328750534676),(2067,8560302670631463428232),(2068,34086538346504),(2079,53332622688273),(2083,60479649857553),(2087,1932095923027591238),(2090,15237506057473787895815),(2100,828762947488784520),(2102,124825649622825273462874167),(2106,465559453355915470246574510150974049558550),(2112,71939646596776410226475208),(2117,77681785886426581232156808),(2118,77380403053827703516528797),(2126,17115798362060730315556576780026822681),(2130,222122824687722),(2132,4612240021110173220910),(2134,762603104460553606615871422470),(2135,122106193731505509976342548),(2136,13245217148622694719493),(2138,129358973813875800636145719),(2139,31133049917337438513209366),(2145,572010485298831415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715289 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c417836d1089 0xda403142219bf2 0x177c2f286911286 0x35601e80d484ab) (w 0x12ac4eb84410b05 0x35407c81030442 0x3c062848304aa 0x232a06ac4c7007a)) (q (w 0xdb4328828303b6 0x131c24182550c76 0x252c639892e83b7 0x3842b0869903b6) (w 0xf406280d50d32 0x12f2062c561001e 0x14dc1908125017e 0x12ac0078df90d8a))) (q (q (w 0xcec220880e817f 0x12ac05f80a70352 0x209c0078009103a 0x38406c40bf818a) (w 0x209c05f8699104a 0x3140ef881f103a 0x2fe2b0800f0012 0x2a2062c1b30369)) (q (w 0x6a447d40d5825a 0xc6206cc00f0012 0x57c004837506c2 0xa0c0c888f9024b) (w 0x22ea0afc00911f6 0x2fc007815f01b2 0x34da05fc0bf120a 0xed4168871d01aa)))) (q (q (q (w 0x248c1b4860d0b9e 0xa0c75888bf1232 0x12ac004819104e2 0x173c400837481ab) (w 0x36630684ab06d2 0x36445f82830249 0x94448b89191246 0x230a06ac00901aa)) (q (w 0x3540074125844e 0x42a433840d5817e 0x1e6c3eb83031b0e 0x1ac4388862f0e2a) (w 0x4fe15f8e0f027e 0x3e40818b7b13ad 0x243688939027e 0xdc0d1807482bf))) (q (q (w 0x8ac2bc857704ca 0xcd471083d904c6 0x1f5c2ab8a750e62 0x57c46686590cde) (w 0x3841418699000e 0x354a01bc0090322 0x18342f88e1306b6 0x4fc574817082bf)) (q (w 0x1c3688939125e 0x5c6255800905fe 0x68e48c8a9b1185 0x22fc0edc2830ca1) (w 0x2a6c74242218d32 0x2d7429e8e21076a 0x94656e87cb1316 0x8841288a9b1199))))) (q (q (q (q (w 0x2401b81710346 0x2a6c40740378466 0x207440c8827107e 0x3541198009006e) (w 0xde007803d017e 0x22ec06ac2830321 0x240c02e883f11f2 0x23ec47e84c70626)) (q (w 0x22ea0b8c9050012 0x2447d8283107e 0xdc0b888f68347 0xde05f800f007a) (w 0x6bc07c832b0249 0x5340c0817f14e6 0xf8c13580091272 0x273c17040bf828e))) (q (q (w 0x29cc29e8b9b076a 0x1dc17a4125829a 0x5340bf81a101f2 0x51c1f1826b0012) (w 0x39920a6c00f006e 0x4920b8c32b040a 0x2fc0b8814d0906 0x51c1f18009007a)) (q (w 0x22fa05fc00f006e 0x51c1f1817101b2 0xc7c48b80091232 0x3c01b80bf1246) (w 0x82c1d18182817f 0x5142b7857907b2 0x51c1f1826b0ca2 0x2fe01b800f017e)))) (q (q (q (w 0xff40ca81c90fed 0x23dc0d488bb02a6 0x241402e8903183e 0x51c1f1826b098e) (w 0x23ec18f88f911fa 0x3c01e80bf0012 0x54467e4037806e 0xcec053403d836a)) (q (w 0x12ac5138d0d0d8a 0x24da02ec00f006e 0x24640e89390122 0x3c01b805d00ad) (w 0x176049902680af 0x15e01b801700ad 0x15a053c27f1339 0x3e00780370652))) (q (q (w 0x187415481bf07c1 0x2e4840852d1b02 0x16047c88fd2806f 0x62429740578b0e) (w 0x28e05187c9022a 0x183451a83ff1a99 0x1d1440440b98776 0x256a05fc42d0846)) (q (w 0x2fb43b9842d0852 0x415410885b281b3 0x1bcc1c687cb146a 0x108c4ad41158ea2) (w 0x152c06741258852 0x14420a2c6590782 0x139c2a581478e0a 0x3cfc1dd874d017e)))))) (q (q (q (q (q (w 0x244449d88e91202 0x10b4092414d8c1a 0x139c2a28146824b 0x1c7c08190ae828f) (w 0x3b7206cc12501b2 0x1e741608bf90522 0x1f7c1e187310ea6 0x3a3c06787e50fba)) (q (w 0x2d406c865f09d2 0x162c09281b7028e 0x18c482740d98c1a 0x152c0a3c0cf05c2) (w 0x24ac06c81518782 0x26449a814d0002 0x244449d88e9128e 0x5364a48823001e))) (q (q (w 0x54e081825f1339 0x1d3405f84e70a26 0x18341c78f3f0776 0x244449d88e9126a) (w 0x2fe411800f1202 0x54e0a989cb2149 0x8c20b8c71f0a26 0x18941f5860b076a)) (q (w 0x63431e8037050a 0x232403f8fcf0116 0x1ebc7488e250ffe 0x4234398871d153a) (w 0x1f5c3e887d3038e 0x143c211866d1082 0x5c420f842d0852 0x14f42738545123e)))) (q (q (q (w 0x1964280893b11d2 0x24444a486690d2e 0x42920c0c00f1202 0x1c7c0b88483138e) (w 0x33406580d082e3 0xd847e7808519b6 0x262c74889570ffe 0x71c341908d0e62)) (q (w 0x21043eb87cb1fa6 0x1424287866d123e 0x1964280841f085a 0x3c48887f51192) (w 0x163c14280568197 0x28c12085c280af 0x1ffc1da860b00fe 0xc2474884cd1a52))) (q (q (w 0x1f2c39889611316 0x15c4958c690fae 0x71c3348697043a 0x21044a487f51192) (w 0x140c28384e9123e 0x604065817109ca 0x2444280893b11d2 0x2fc411800f1202)) (q (w 0x25240a686690d2e 0x3a3c092811480af 0x23a449a860d0b16 0x196400789111276) (w 0x31a43e5898b0be2 0x3d6448f407f9292 0x1fc13e821d0d1a 0x389412587ff1192))))) (q (q (q (q (w 0x1cc438e898b1d22 0x24ac63487d70f96 0x25243348501008a 0x1a5c02b800f1222) (w 0x15e0a688230cd2 0x133402786390ddd 0xedc239845709a6 0x3c48888e91202)) (q (w 0x2bec5e1892b008a 0x1f7c3f089690ece 0x152c0dc8d290fba 0x19a432c80570c26) (w 0x208c49d88e9029a 0x13e00789111292 0x3bb435281ed05c9 0x1c443b383931c62))) (q (q (w 0x15e2a287e50fbe 0x1fe23e8d031861 0x3e12051c71f02a5 0x3ee44d183b103f6) (w 0x2fe341808502b6 0x2fe05f82cf06b1 0x2fdc3ff80a31082 0x14f430688c707de)) (q (w 0x1d342a580bb1192 0x26449a88231202 0x25240078911128e 0x1f92051c8e91276) (w 0x152c38f80a3082e 0x26449a89010e9a 0x25240078911128e 0x28e49588e91276)))) (q (q (q (w 0x1d243d48f811e19 0x32e23d87a1146a 0x1c3c10886db0d39 0x42dc16f81350262) (w 0x244447488410206 0x2baa066c823001e 0x2104066810306d6 0x2ec464853d017e)) (q (w 0x24045b487ff0e9a 0x24444118099126a 0x16dc2d88637001e 0x183449580a30196) (w 0x26449a89010776 0x3c4888949128e 0x3614858836e8147 0x23a448083bb0146))) (q (q (w 0x24d430688231276 0x3c48889470132 0x3bb457540a39292 0xc3c393863320aa) (w 0x2fe30682b31d22 0x151448f85291265 0x3bb485640cb8a7a 0x1ebc245900d1d7e)) (q (w 0x1f8402b87110ece 0x362460687e50fbe 0x3c4c05f87ff0196 0x1bfc38f840d0ec2) (w 0xf9c49d88e90ea2 0x1834000892b036e 0x54400789111292 0x24444a480011256))))))) (q (q (q (q (q (q (w 0x12043144057801e 0x32c3ff80bf8566 0x32e000892b0be6 0x1ffc24c8fd31bcd) (w 0x1fc48f8529017e 0x24ac2f9841f0196 0x183441180570002 0x244404c89351292)) (q (w 0x251c02780a3001e 0x3b741b58f9e80af 0x2fe43a983c30582 0x24ac2c581b7019e) (w 0x2404398879d0002 0x2d43f287dd0fbe 0x15242538e8f0e9a 0x24d430680570cbe))) (q (q (w 0x208c49d89470132 0x15e00789111292 0x36fc210802f0479 0x17c42c58ebb18c6) (w 0x19a449d80451256 0x2d742a583e70cb2 0x1f2c3e8898b0f22 0xd2022c00f1222)) (q (w 0x1f2c228893b11d2 0x2b743eb87311202 0xd64a4800f1222 0xab4217809d01a1) (w 0xdc1428bdb1256 0x21406b8b1f0c7a 0x96442086831c8e 0x23243348697043a)))) (q (q (q (w 0x247c0e6871d1c4a 0x1ffc3ea89c31502 0x2b743eb87311d22 0x17dc4a4800f1222) (w 0xd601a890108f6 0x3f3c01bcd210b0d 0x1a5c01a85530ab2 0x2a0448f81cd0cd2)) (q (w 0x1ffc3ea89c31202 0x2b743eb87311d22 0x6ec01b40359292 0x255c0c2812d06c2) (w 0x129c27886c91f9e 0x73401a84e50a92 0x19644808a81123e 0x262c4b086690d2e))) (q (q (w 0x1ffc3ea89c30f96 0x2b743eb87311d22 0xd600789111292 0x7345df8fd3077d) (w 0x9f410e868d123e 0x3b7201bc00f1222 0x41545f486370076 0x24d43068385118e)) (q (w 0x1c4449d8901006a 0x92c3e987af146a 0x389439887cb1316 0x13c56e87d70e3a) (w 0x24444a4882300ae 0x3a3c0224035801e 0x232401a8037126a 0x262c7488e250ffe))))) (q (q (q (q (w 0x1f5c3e587310e3a 0x15c3348add0d2e 0x3c4888949009e 0x8f463140359046) (w 0x5a436a878f1462 0x19741c640378be2 0x1e4c3088f350fa6 0x162c2f88c8712b6)) (q (w 0x28c436a86d68077 0xec016823d073e 0xda01dc5f10bd6 0x1e5464340379fe2) (w 0xdc07e802d02ea 0x1aea016cff10be2 0x5ac0b68d7f01fa 0x1b7438887ab02d2))) (q (q (w 0x10a464387970f1e 0xd2a01bc2bf085a 0x2fb427584e90eb2 0x162c78882bf006e) (w 0x333a01bc13710f2 0x2c6c3c480458d76 0x103461685f30ada 0xfb408280fd1dda)) (q (w 0xde01b8dc3009f 0x1df202bc58f0585 0x3bcc74586f5083a 0x1bc68489410d56) (w 0x142c09a8131150e 0xeec2418103216e 0x3bb411681688133 0x2894532840d00d6)))) (q (q (q (w 0x21a04ec3bb0072 0x3bcc2068d091dda 0x21e1dd80390a86 0x15ac6df86230705) (w 0x1d4c3be816905b2 0x258439886dd0f1e 0x13a41a5876d0eca 0x3fc42c58bed09d6)) (q (w 0x1c440b540a392be 0x12a43c483890dba 0x35c42b38639094e 0x281a051c0a301d2) (w 0x1db205fc2f908ea 0x3ad2065c6ab02e6 0x3362538e0315aa 0x4fc15387431011))) (q (q (w 0x3ab43bb85f7151e 0x3c4409b80cd0a9a 0x2e143e540cd8776 0x25844cf894c819f) (w 0x34636a86d31442 0x1df42088f131e5d 0x2d5c684873f0f12 0x40c2a280d102de)) (q (w 0x34685b8131026a 0x2b7412581210ded 0x262c4b485490a96 0x409436d872f0da6) (w 0x3a636a8a210206 0x196456e8a4f0cd9 0x42b41478382822b 0x1b5436d8a210e5e)))))) (q (q (q (q (q (w 0x486081816f2052 0x2f42033c3cf00cd 0x4962868a6312d6 0x240209fc3e302f1) (w 0x24444a485452186 0xafc028414d801e 0x2614409405186d2 0x210429b811b06f6)) (q (w 0x534000892b00a2 0xd449d88e90d36 0x251c4a485450ac2 0x3b9a000c00f1222) (w 0x26c23c81070cbe 0x2ac6ec82271976 0x4ec09c83690a8a 0x4f4000409b861a))) (q (q (w 0xd40b182bf06d2 0x3c48889490a8a 0x1df414583088003 0x24d424185450ad6) (w 0x23244a480351e7e 0x3c48889010002 0x47e088811e8273 0x52c0e18683027d)) (q (w 0x1f6a09dc11b0516 0x26040d781ad1892 0x19c5e383171476 0x35a447589470436) (w 0x41a40bf88410222 0x25242a2813b142a 0x254145800f1222 0x232401a814b0272)))) (q (q (q (w 0x3e747b940018002 0x1ca47638a2104ae 0xafc7548ef30e3e 0x662033c5430a7e) (w 0xb9438581870a0a 0x41c4f280290dda 0xd8c15886ab0dfa 0x1be41de86e106ce)) (q (w 0x2584728837d0706 0x1df439887110dd6 0x120c2b587890efe 0xef47524029857e) (w 0x36b403341398df2 0x308c39781ed1386 0xbb209dc2bf0706 0xafc033871f020e))) (q (q (w 0x95a033c5430a7e 0x60a083cf731d8e 0x91203bc077023e 0x44408f83e31766) (w 0x100c6eb824c8223 0x395c7e7849c827b 0x4fe29485871716 0x66c09f8109128d)) (q (w 0x247c42081cb1276 0x17fa09fc0350002 0x11bc78686250856 0x152c3a087a90afe) (w 0x18347d6853d0a92 0x27c2c9893502ae 0x1a5c33485290046 0x72c4748901027e))))) (q (q (q (q (w 0x247c01a800f1222 0x27e4a483690002 0x66c6a88bbf0f91 0x2cc060413f8396) (w 0xde415682b30ffe 0x5ec77a80f9023e 0x72c09f86970a52 0x2524000891f006a)) (q (w 0x232401a809f012a 0x161c5c58d42813f 0x3f3451940c18336 0x98454883e3027f) (w 0x3c06086970046 0xf1429581cf1192 0xd4000891f013e 0x346c09f40c19202))) (q (q (w 0x4fe000891f006a 0x5366348a7711c5 0x27c0608095027d 0x79c834409f806a) (w 0x30614581cb1f6e 0xd4000891f013e 0x211479f88348003 0x3cfc3fb4035907a)) (q (w 0x1fe43fe88030ff6 0x4fe79f8814813f 0x245441b812511e9 0x22ec06888c2824b) (w 0x1c0818227118a 0x205404d880e81a3 0x26e00380d1103e 0x24144668137216d)))) (q (q (q (w 0xd404d88271272 0x34605d88be8137 0xc9c47b89231232 0x2400780150136) (w 0x4fc40e409b8002 0x2b8c5ab804c827f 0xa04141850b00a6 0x3cfc00488df1262)) (q (w 0x257c09a8131025a 0x3641a9404d8a8a 0x3d5a029c0bf1bc6 0x267c0b78e8b004a) (w 0x2884369877d05ca 0x40c17b90211bc6 0x15144af8131025a 0x233c47e88fb0506))) (q (q (w 0x2409f8009009a 0x24e40b28904804b 0x49401a850d1ad2 0x1360008009001e) (w 0x20dc47a848303f1 0x162c17741258cb2 0x644540892f0efa 0x120c1418a870132)) (q (w 0x250c48281030776 0x94413893911e2 0x2401a809b05fe 0x96000800f002a) (w 0x54012829f0135 0x244a012c001001e 0x3c0a04cc915024a 0x40048545009a)))))))) (q (q (q (q (q (q (q (w 0x24ba04dc00f0132 0x252c34c8def01c2 0x26404d8035120a 0x2660008009001e) (w 0x20e408188d90441 0x9404c8327120e 0x27a012c001001e 0x242a281c9049e)) (q (w 0x94007814f074a 0xc7c49740998002 0x27c12782b30276 0x250c0b181df0392) (w 0x24007814f074a 0x270c80f41258002 0x9ec617872f0a02 0xd841a7829b0ec6))) (q (q (w 0x86c18a8317048a 0x52c11b817f023e 0x23345b18325013e 0xe9401a80f3024a) (w 0x3c04c8009029e 0x940e48001004a 0x17dc12984d68133 0x2b842a1865d2152)) (q (w 0x134286803903f2 0x24144a583bb0906 0xd404d89391286 0x77c04c80010012) (w 0x940b1814f074a 0x52c1f24039801e 0x3764461804d96c6 0x40048f3f0906)))) (q (q (q (w 0x266007814f0a8a 0x4ec04dc191125d 0x4445b3411f9286 0x9ac08f82ad0566) (w 0x77c014816303be 0x2332014c94302c6 0x2640798029009a 0x53c0008009006a)) (q (w 0x9ac7444029801e 0x89c1b480f917ea 0x3c0a785450002 0xd402688ba806b) (w 0x2401488fb120a 0x940a783a50002 0x22fa012c00f0072 0x9ac03b4029853e))) (q (q (w 0x37ca01ac1c9011e 0x8ec32190010b12 0x174c1d385ab0b4a 0x17bc2f889091742) (w 0x2445e82bf014e 0x54489814f102e 0x201cc001001e 0x9401c804d870e)) (q (w 0x1c1748dd48073 0x310a03bc8cd1286 0x11f42f980a1055a 0x19c1358273012a) (w 0x1dc4138011125e 0x15144a188cd01e6 0x19e003853f0a86 0x34943c486331bf5))))) (q (q (q (q (w 0x12bc09540778ace 0xe9c00f84bd098a 0x3643a888c10d4a 0x23140b18007017e) (w 0x141428080091186 0x3ec09a80770a16 0x2334461860d12be 0x4004810312b2)) (q (w 0x440288924803f 0x1c49884fb1272 0x200a028c0010012 0x17c03bc827006a) (w 0x1460288001049e 0x2094135827306fd 0x146000806700a2 0x183482380350fe1))) (q (q (w 0x14446688c3101e 0x7c00080670012 0x9401c800100ce 0x233200fc025009a) (w 0xd62868959168e 0x209c407881f0211 0x144139826c80a3 0x9433480350d32)) (q (w 0x7e0008039003e 0x7e00f804d0049 0x20f44178aa51089 0x201201ac3870012) (w 0x401a80010652 0x7c0078837004a 0x22fc14f8232803f 0xc9c483810311b2)))) (q (q (q (w 0x20e40018001001e 0xf9c00f8327120e 0xe000800f004a 0x205a00fc0e10045) (w 0x186c1194025829e 0x3c00a890b117a 0xd62b080010012 0x4dc12b83691271)) (q (w 0xe600080091186 0x16042c38e57075d 0x4dc3f881cd0a52 0x1a5408190b72046) (w 0xda4482404d8002 0x13445d813704ae 0xd42b082330072 0x230a01cc0010006))) (q (q (w 0x694852404d91b2 0x2674074863716ae 0x4c4081838f0e9a 0x231446690b7026a) (w 0x146003810311b2 0x13402888d91175 0x400480350072 0x2bfa01ac1030006)) (q (w 0x141c2878d87051a 0x355c14b81e50bd6 0xe60af858b176a 0x234c01c80d51211) (w 0x4004890b121a 0x23d41198915001e 0x1584000800f002a 0x8cc1418c1e8073)))))) (q (q (q (q (q (w 0x1a2a026c0010ac2 0x1f5c15786d50e22 0x17c46348739054e 0x24c406a89251272) (w 0x2672028c00911be 0x1c9c383837d14da 0x162c177812080bf 0x3544788943125e)) (q (w 0x2e485b813505fe 0x14485b812d00be 0xe400081030506 0x17ac16d8a7a80a3) (w 0x35447c8bb503ca 0xbfc081838f204a 0x2447d88fd119e 0x40288039120a))) (q (q (w 0xd60018035009a 0x307c135801f101d 0x158400082330d2a 0x42449c401f801e) (w 0x2401cc9311186 0x3a1418f880e80a3 0x1441dd8669107e 0x1dc58b809a80a3)) (q (w 0x7c028882704d6 0xd401280030002 0xc7c47c401f801e 0x400f80c280a3) (w 0x207200fc0350006 0x17e00080090182 0x19e0e9808f20d1 0x1de53d80c11035)))) (q (q (q (w 0x2f0c4a28ded1349 0x1e3c4b48a350682 0xcc69a87ab0f52 0x17c403388030566) (w 0x1dc413892f0b16 0xeec14181df01aa 0x94000805f0067 0x13400080c3001e)) (q (w 0x7e01a8003003e 0x8cc0008695031d 0x7c00080030ac2 0x22f42df8914806b) (w 0x136007814f15ae 0x1ca40b381370455 0x276435880690db6 0x8d4280805d080a))) (q (q (w 0x58c28f8391074e 0x230441f892e80bb 0x250c35f805480bf 0x20fc09b83630d9e) (w 0xf0c0eb4055857e 0x23144668e85071e 0x1e6c1be829100aa 0xa9c0f687290e2a)) (q (w 0x17c411c85eb03fe 0xe402e805f0b16 0x1c33483e70206 0xf9c004804d0186) (w 0x7c00082730006 0x400f8387006a 0x20dc05d8844803f 0xa0c4178009107a))))) (q (q (q (q (w 0x63c41a4035983e 0x1a544f68805006a 0x3c2b08233183e 0xe00f80030002) (w 0x211201ac83f1089 0x20f406a883b14f6 0xd441740398012 0x20dc1dd8039006b)) (q (w 0x4004883d001e 0x20d41c380348073 0x4004883d0072 0x244a001c01f0006) (w 0x2f402c401f802a 0x2d6435540358d52 0x1b744b090a51c62 0x15ac3c4877d0e62))) (q (q (w 0x24e42418545015a 0x2449888df0073 0x4dc1868938809b 0x13447d83871186) (w 0xf8c1e3404d8012 0x7d4135826100ab 0x246449b804d103a 0x12a026c1930012)) (q (w 0x10cc25382e3025a 0x1df416785671d96 0x64c8238de30fee 0x2a9445d85450c1a) (w 0x12e79f88fd119e 0x12a029c54500a5 0xa0c02988f904e2 0x3cfc45d88cf11fa)))) (q (q (q (w 0xa7c068404b954a 0x12e026804b11ee 0x2cc1b0818b086d 0x3e44d18967016e) (w 0xfc0e28241130e 0x32408540538a6e 0x14c018405d850e 0x14e29b805d048a)) (q (w 0x69c02ec0f9169d 0x4dc29b82ad050e 0x914325803080cf 0x2c404f805300ce) (w 0x14f4079806900e2 0x2b1476f8a650412 0xeec0258009026e 0xc007801f009a))) (q (q (w 0x12c46684830002 0x3c000801f0006 0x7c001804b120a 0x322a029c00f0002) (w 0x1e340b48a81115e 0x1bc17786d30efa 0x120c1dd8a6500d6 0x1bc473540678b16)) (q (w 0x31641f98a8f0e82 0xfc1ac406b80e2 0x4b409a806b013e 0x14f429f854300ce) (w 0xc004858b213a 0x400f83bb05fe 0x69a01fc483001e 0x27c10a821b1346))))))) (q (q (q (q (q (q (w 0x14dc03480710382 0x1d2c13c80ea80cf 0x19c53283f3025a 0x3cc01f892f04e2) (w 0x14dc00488f11286 0xeec02982830096 0xc007801f009a 0x12c48284830002)) (q (w 0x4001800f003e 0x7c001804b1246 0x8ca01fc00f0002 0xc026803f1e0e) (w 0xfe0078001003e 0x3494789865f0e3d 0x36403f81b705ce 0xd41d388c102a2))) (q (q (w 0x231412787f1044a 0x1c3068aa50a8a 0x14fc20480a28097 0x3c6401b892e80a7) (w 0x3cc46681371fe2 0x1c13983e71286 0x11c1c3804b070e 0x162025c53703c6)) (q (w 0x1fec2018a1f091e 0x1c9c6e58979076a 0x1c6c4b280b10ed6 0x4dc712853d03fa) (w 0x248c45f860d016a 0x14dc0f180810096 0xe1c139800f003e 0x190c3d8404b8002)))) (q (q (q (w 0x19e1d38405097a 0x20403380371259 0x9cc1f381e3008e 0x4dc7f8893f000e) (w 0xde11983871196 0x4dc7f88f11009d 0x13d42378fc8809f 0xe9c31580f91346)) (q (w 0x24b4029804e80df 0xdc280853500de 0x24fc11988cb026e 0x9cc1c380070096) (w 0x7c026803f07ce 0xde0008003001e 0x9a413582a500a9 0xfe29b8193104e))) (q (q (w 0x3cfc76f804b8a7a 0x9ac08d8054809f 0x4001881504c2 0x40fc35e4053806e) (w 0x28d45d48a9d0602 0x120c3be878112c2 0x3cfc01f853d0ad6 0x1a8201fc04f0906)) (q (w 0x1bc478684a9004e 0x258420e8a9d129a 0x15ac024877d0f02 0x12624183bb1542) (w 0x3cfc027803f0096 0x2a8c771403f83be 0x183415f836911c6 0xed462a881a8097))))) (q (q (q (q (w 0x89401a8f63074e 0x1d8c52287e70412 0x1f7c398871d0f3a 0x12c771812d0fca) (w 0xad4413860d06d2 0x78c040835d057e 0xfc0298273070e 0xc00f804d0a6e)) (q (w 0x3c01b83270002 0x70c0a1810c803f 0x20946dd811b006b 0x40018037003e) (w 0xde1358034803f 0x67c3e6403f8236 0x1a540c780e1012e 0xc00f81b10eba))) (q (q (w 0x97455f401f8002 0x19647868625069a 0x152c2a483bb0c1a 0x1ea43a087cb0e9a) (w 0x1260248ede8097 0x136046808104c5 0x100480083cf02a9 0xe9c111804d00ce)) (q (w 0x3c22027c2730012 0x14e1128059091e 0x1a6445e819d1211 0x7c334883f00f6) (w 0x24485890d11a6 0x23d448a800f0002 0x3d247764055801e 0x98a033c8d91ca2)))) (q (q (q (w 0x2449c406f82b6 0x1de02a85450002 0x2740988135010d 0x31044cc8bf080f7) (w 0x1fc478807a80ff 0x151400f84831b92 0x1ec2a2890480f7 0x23ea03bc05500ee)) (q (w 0x2446f89310072 0x12201cc0550002 0x23e2024cedf026e 0xa740d18699024e) (w 0x4034419407b8cd2 0x1db43c4810501fa 0x2412043c02b11b2 0xe44b1804900f6))) (q (q (w 0x7c000805500ee 0x318c7f98cb28073 0x1f5c4a2867103da 0x8e42f587970f46) (w 0x2424015858b0be2 0x3c486890b117a 0xae00380010012 0x58c33480911185)) (q (w 0x158c6428cd88093 0x162c11c803b03da 0x103439980671182 0x31c0038ef30e3e) (w 0x11201dc5430a7e 0x83c159810501fa 0x2bd400987d7026e 0x3104462892713d2)))))) (q (q (q (q (q (w 0x1c2ef85e50bc2 0xb40f690068027 0x21c4608239017e 0x124009803b059a) (w 0x13c003802b018e 0x3c01c83e7070e 0x19a400180010012 0x1c9c7284013803e)) (q (w 0x41407e906d0d56 0x236479d8f110c1e 0x246c46b883f019a 0xae00489190776) (w 0x152c05c87cb0229 0x27ec021402d8a92 0xb449140399cb2 0x64c01588bf0506))) (q (q (w 0x246c46b801f0006 0x4c48c800f120e 0x4c47b80010012 0x41407e80ca8057) (w 0x248a016c8d909a6 0x2448c802b0e9a 0x23dc00789070002 0x20fc491402b8026)) (q (w 0x24640158387117e 0x400f80090026 0x20740fa80368027 0x17a2015c1930012) (w 0xa4c1b882b103de 0xdf41c18e510572 0x1d043988711146a 0x1c7c1dd83a10e96)))) (q (q (q (w 0x205201bc6ff0e42 0x1ccc01b403b80a2 0x14fc0638ef30dda 0xec24185450a86) (w 0x129407a403783be 0x12f432e82c101f2 0xe5c28083ef098a 0x120c7f28c731886)) (q (w 0x31c2f8858b0776 0xfe01f88148077 0x14fc0ef803b006d 0x80c01a40378a86) (w 0xda01ac1931036 0x4015803f00fe 0x4c0078025064e 0xb7a01bc01f0006))) (q (q (w 0x1c444b08abd0272 0xee15f874b0e82 0x1cdc01386c300e5 0x11c58a83a107e6) (w 0x2a4440782630076 0x120c0c9881b01aa 0xf8c3f440279c96 0x93c013811b04d6)) (q (w 0x3cd2013ce4b0326 0x7ac35287650892 0x81c023894d136e 0x12f407c89a3094a) (w 0xe5c1ce8751098a 0x162c2f88fe50072 0x1404284807f004e 0x159401581650776))))) (q (q (q (q (w 0x401f81df0906 0xc9c00f80250006 0x9e01b800f0026 0xd601a826b1035) (w 0x14fc779871f020d 0x7cc0f685eb0a86 0x203c06385f1057e 0xd415a81df103e)) (q (w 0xe1c13983270056 0x9c0278013004a 0x3c001801f0cd2 0x140406940378002) (w 0x24c02981e32002 0x7c0018009001e 0x1c4a01dc00104e6 0x13c01a829d04e6))) (q (q (w 0x9c01580370cd2 0x40018013001e 0x3c30f4013803e 0x9e00f80010012) (w 0x152c7128a770229 0x24c449c87f50a92 0x1c2b081930012 0x3e40d5402b85fe)) (q (w 0x24bc07982711096 0x4dc15f8669038e 0xd6295802b107e 0xde2f080cf1881) (w 0xd406685f10071 0x20fc17f80070ac2 0x4dc01583bb006e 0xeec7888037005a)))) (q (q (q (w 0xac09b82ff000e 0x9c015883f120a 0x7c00080030026 0xdac1b280408057) (w 0x29ec14b8bb5005b 0x242448a80358bd6 0x243448588bd01aa 0xde0008009001e)) (q (w 0x16421e842505ad 0x3e445484c501ae 0x1ff4345822f010a 0x1c444c58e910496) (w 0x1f5c3e587310dba 0x354492893918d2 0x237c49888fb1186 0xbc429586690012))) (q (q (w 0x231c7858edc8073 0x41543d785b705aa 0x12c3e98a351316 0x152430683bb022a) (w 0x231201fc74d0a96 0x18ec01f892701aa 0x71c29e857f08de 0x15840c9874d14f6)) (q (w 0x354497403f8776 0x3e43b74043919a 0xe5c06f84c51682 0x1aa022c46f1646) (w 0x11c03c8803090e 0xf7c0a082631eca 0x240078c090ab2 0x23c4021858b05e2))))))))) (q (q (q (q (q (q (q (w 0x233414186510aea 0xeec022889f0002 0xfc02185f10b16 0xc29580370072) (w 0x7c00080130056 0x23e401a8904807f 0xfc47e88bb01aa 0xc01580370072)) (q (w 0xae0008013003e 0x209a01ac26b0759 0xde004881d107e 0x205401b8033101d) (w 0xac0128035103a 0xc0008009001e 0x24e2015c013003e 0x772019c925029a))) (q (q (w 0x2bd412d848108ee 0xea01ac2b31886 0xd440184991812 0x250c2f885eb038e) (w 0x4dc019883f00be 0x1c00482bf004e 0xe1c0078669009e 0x400180130056)) (q (w 0x17ac0164027803e 0x23347428297176a 0x9c46188c51182 0x240078387009e) (w 0x400f86690006 0x30c00940038056 0x4001802b07ce 0x52c6cc82288003)))) (q (q (q (w 0xe19280090396 0x3e17f800702ed 0x4e2d880410b65 0x244a00fce2f04c5) (w 0x20b438f402780ca 0xae6d78c3719ce 0x98a016c55d03e1 0xcdc2ae81b30792)) (q (w 0x1304290833b0752 0xce2c884ab13ae 0x4446a838b0079 0xd600083510956) (w 0x46478b6f0245 0xd4419d812f006f 0x42ce84ab08da 0x26cc0c889008073))) (q (q (w 0x8644b7403b8002 0x3b449a860b050a 0x120c2a28f3f06d2 0xf600080dd1292) (w 0xf448f8529065d 0xbec01d831f1192 0x26cc234859f058a 0x400888d50232)) (q (w 0x42ce8039029e 0xe6c2c680e48023 0x416482a302c2 0xec4155801e8073) (w 0xa540c8401f8956 0xf64a3803b8002 0x2a463b812900e9 0xf601e803b0002))))) (q (q (q (q (w 0x40028f3f1201 0x23242f38f44807f 0xfc49a8019050a 0x400289010a8a) (w 0x3747dc82a0807f 0xa8c0a481cd0b1a 0x1ffc29e88c90592 0x24d45b4874d0176)) (q (w 0x10600080051202 0x10e00082751825 0x37400d82191fc5 0x232408c80570086) (w 0x163c14282490032 0x2cc07140438002 0x45c5a8844311d6 0x46402180f90426))) (q (q (w 0x163c14284c90686 0xda459b87ff039a 0x1448080191192 0x6446481370002) (w 0x208c01f891f0082 0x251c01e89110022 0x142c85a40118002 0x4dc7e884f50db6)) (q (w 0xec0088948807b 0x8600080208023 0x16413184f31b99 0xd42368351021e) (w 0xcfc00081191366 0xd601288230002 0xfe01a82c70021 0x1f4122806102fd)))) (q (q (q (w 0xd7c1d8827704c6 0xeb408783770596 0x26cc17d859f058a 0x464008866911aa) (w 0xfc19388230002 0x16a201ac035098e 0x19a414280571fba 0xfe00081190022)) (q (w 0xb1201ac0351291 0xfba020c0ef022e 0x17dc2a087e51972 0x18c68f89b11e02) (w 0x76432c893b126a 0x7c12440438906 0x3dc021858f050a 0x1c1b483811082))) (q (q (w 0x14480801105fe 0x7e4a48001123e 0x3bf42de8d21068d 0x24d42c7828510fa) (w 0x1964730860b0c1a 0x252400080110956 0x10200fc911003e 0x4dc04140418002)) (q (w 0xd405d89488087 0x24d40028901003e 0x182c71340458002 0x170c36c84870566) (w 0x21402d816d0ffe 0x3c410f803100d2 0x10ec30480e704f6 0x15c01f82490bde)))))) (q (q (q (q (q (w 0x19a4022858f050a 0x4dc48081190022 0x400f8035000a 0x235418e839a8023) (w 0x208c00080111192 0xc1414d8330803f 0x244447583bb05fa 0xe40a480410b1a)) (q (w 0x1448081190546 0x232400c89350592 0xec000801f0022 0x3dc0628154800b) (w 0x4600084ab0872 0x301200cc001056d 0x224183401f8412 0x104c057403184c6))) (q (q (w 0x7041f8821701ba 0xd6000807d0142 0x4740e0821901b9 0xd413180310112) (w 0x802018c001021e 0x416240358002 0xee00082fa8073 0x4a201fc001022d)) (q (w 0x417940458002 0x12600082c8808f 0x27f2025c0010595 0x41aa404f8002) (w 0x14e00080dc80a3 0x99a006c0010019 0x41d540558002 0x166000846480af)))) (q (q (q (w 0x3f2a02dc0010925 0x40f0405f8002 0x196000835680c3 0xa62033c0010a31) (w 0x429c40698002 0x1ce000857a80d7 0x167a03ac00108a5 0x42d040778002)) (q (w 0x1ee00085a280f3 0x235203ec0010971 0x414a407f8002 0x21e00089b28107) (w 0xa8a044c00103ed 0x411f408d8002 0x24600081d4811f 0xcfa04bc00102c1))) (q (q (w 0x20c60f40018002 0x205403a89008133 0x26e119894680eb 0x98c02680470835) (w 0x44a023c069097e 0x164008404d80b2 0x208c00081bc8023 0xfc016804c8003)) (q (w 0x251a016c0330b22 0x44016884115ce 0x4040e88d008023 0x3e4e1800f1b5e) (w 0xb6035805704c5 0xce01f804504c5 0x13602280890071 0x85410d80530059))))) (q (q (q (q (w 0x124048834f062e 0x564028402d811a 0x25c0268263007e 0x10d201fc049011a) (w 0x15e39386d3041e 0xda4306834907f2 0x10d44a8802a80b3 0x30d400740699ca2)) (q (w 0x1cac39789651696 0x4cc2ed400f8e4e 0xabc01580690f02 0x3c5658e510562) (w 0x201c4a3400f86d2 0x2404007884100b6 0x24ac1b480010022 0x1c34d88c91276))) (q (q (w 0xfc48f8911000a 0x26bc19940019222 0x22401d40118ad6 0xae0358263008a) (w 0x14418a821b0065 0x16e041865080a3 0x16a034c48301b5 0x20ea02dc0010d32)) (q (w 0x249c46088f9001e 0x1ae00280071036 0xdd404bc12d0035 0x22ec47d83690c1a) (w 0xdc191806b0012 0x276041801500fa 0x1ce4eb815d00e5 0x19f419d81b30055)))) (q (q (q (w 0x20741ba8073013f 0x20c01b86510012 0xcc0ae837480e7 0x1942050c36913ae) (w 0x20f204fc083013e 0x27c0508931001e 0x1f4004836900e6 0x19f4015400f8106)) (q (w 0x20c32883d9066a 0x1a4403488c280e7 0x1c004809d001e 0x400a80730a7a) (w 0x1f401b832300d6 0x20c02d8015007e 0x14032400f8002 0x31f44bd805680cb))) (q (q (w 0x22fc02c853d025a 0x246c46b803f00e6 0x8447b80091232 0x19441c8819122e) (w 0x540078005006e 0x24aa000c00100b6 0x21c411400f800a 0x86c029802a802b)) (q (w 0xb2015c08d042a 0x234024804d1f72 0xd3c188402d9192 0xb60168946806f) (w 0x1240158091006d 0x103c19c87fe8057 0x18346c487e10f5e 0x3f3201bc3690a8a))))))) (q (q (q (q (q (q (w 0x24d413e80310112 0x240404a817f006e 0x1a6c411807f05fe 0xc6000807b002a) (w 0x18b42cb839907dd 0x277c51c862f11fe 0x1e0c3c7898b0f5e 0x4430a877f0efa)) (q (w 0x120c0f481d90ad6 0x1514007893b0062 0x41b482ff000e 0x346407f8f408023) (w 0xda40008545026e 0x4601680110063 0x42a28b75001d 0x30144e2402d8022))) (q (q (w 0x2344208055042a 0x17c44648cdf0092 0x42a2802d001e 0x23e2007c0110cb2) (w 0x46002881b0652 0xb613980950805 0xde004802111f5 0x244928f3f0021)) (q (w 0xce43fb4011800a 0x14e041807f0042 0x3b402ac0931969 0x14c40a87e704e6) (w 0x1f7c3ce8c55076a 0x3cfc3068d89208e 0x14e1b480010a8a 0x5fc3be812d1495)))) (q (q (q (w 0x64241808f0ad6 0x14c40e807f006e 0x24000854506d2 0x3c00080110106) (w 0x3cfc47c40118062 0x244608925070e 0x76c4654019800a 0x15406d40318d32)) (q (w 0x9cc1c388c50fe2 0xdc01588ba806f 0x183479f8083208e 0x151400c8147076a) (w 0x2401588c28033 0x4401880190106 0x26ea00cc001001e 0x240ed88c31e7e))) (q (q (w 0x19a434c80110106 0x3e000800f0032 0x6a008c32311f1 0x18342638327026e) (w 0x448f80091232 0x24840148019801e 0x60078001123e 0x3c02014c04900a1)) (q (w 0x28d44c58bf9003e 0x2448c860d0002 0x22fc1418049122e 0x14007891f0032) (w 0x643e58c688033 0x1400789170002 0x5f2007c0170003 0x21c0e580178286))))) (q (q (q (q (w 0x200cc07f0002 0xcc0cb401f9536 0x374428d8ce28057 0x38bc1b9887d0066) (w 0xc600284ab0aae 0x5e0e5807f002d 0x1ba00cc0191045 0xe1c0268029001a)) (q (w 0x2006c2830092 0x208c012c02513a6 0x1f741f48c6c8067 0x17c453d8f0100c6) (w 0x26440a81b10cb2 0x203c40e83690042 0xcc00480251036 0xa012c0050002))) (q (q (w 0xe00080790092 0x8241888361052d 0x20743068d5717f2 0x307c0d880031036) (w 0x2401280490506 0xe00280010066 0x2322012c0310001 0x3d9c69f40318156)) (q (w 0x197c1fb85e311fe 0x361c4b888c70c66 0x262c3c787af186a 0x1ca43968965146a) (w 0xfe410680310e4e 0x24ac003860d0b16 0x240446483691276 0x227421a4031800a)))) (q (q (q (w 0xc401289348067 0xe00f8003001e 0x3e00080990361 0x2494539860d012d) (w 0x1400088c105a6 0x162c1fb8012803f 0x28d43c887af0c1a 0x1f443e986911186)) (q (w 0xda41b583650f96 0x7c2f88af318d2 0xc00786590012 0x3e0138003807e) (w 0x242a009c0031221 0x3c0098009052e 0x141b480031212 0x2bca009c003117a))) (q (q (w 0x2fe4104831106c2 0x17c425d860d1aae 0x2424046800f0cb2 0x1400980490006) (w 0x404180168007 0x42007c0051256 0x4dc4718637070a 0x1c743ce800f1036)) (q (w 0x6c478087e50fbe 0xda44928083183e 0x449588c10012 0x52007c0050006) (w 0x5c41140118106 0x4e0008011183e 0x11740458d23008d 0xf5419e8403143e)))))) (q (q (q (q (q (w 0x2e040800b04fa 0x24d400ac60d0035 0x4dc480802b0016 0x131c04188c90046) (w 0x4c00085290006 0x4dc00a400b800a 0xcf200ac0031192 0x9f410f83d5027a)) (q (w 0x5449a401b8102 0x8c480802b0036 0x4c0058c1f1192 0x1400184c70002) (w 0x1d8401786a08017 0x122c3d28c630b32 0xacc210871d0f1e 0x28fc03187e50fba))) (q (q (w 0x42b083691c2e 0x18340a285f10cb2 0xf0c6ab90050b16 0xb2009c00314f6) (w 0x26ec02780952116 0x1d400988c9101e 0x29ec6ab9005076a 0x26c00780070006)) (q (w 0x4400085610016 0x2400b881c8027 0x6400980110002 0x196400e88c88023) (w 0x1584005809b0be2 0x10a009c00f0002 0x26c2f8800306d2 0xa5a00ac0010ac2)))) (q (q (q (w 0x2ed40f28a7b048e 0x2400a88c51186 0x2c04d80110026 0x3c00180010ac2) (w 0x1347dc80288003 0x34000808d0092 0x2524000c0050002 0x2a042a7856a8007)) (q (w 0x361c21a86dd0f12 0x4728875b0906 0x1e8c36e80328017 0x117c72888670016) (w 0xeec038844c8017 0x4673f8a7c801f 0x1c7436e896120e9 0x4dc3c4877d0e62))) (q (q (w 0x567a48ddc8027 0x11d41f78ea9169e 0x441b180130ad6 0x4628581370486) (w 0x150c75480150079 0x90c28580110ac6 0x15e41754011826e 0xc6c13980671ba2)) (q (w 0xad40c180770076 0xc04180f300be 0x4e0008005104e 0x209c009808f0569) (w 0x4e00080030106 0x367c48a80110c01 0x1f442289430076 0x44a58c1f1246))))) (q (q (q (q (w 0x1cc6ed872e802b 0x250c00389150016 0x2114241892f0b16 0x248c004893900fa) (w 0x23340018083183e 0x2e00280010026 0x4609b801109e9 0x194415e86770069)) (q (w 0x4448a800b0956 0x2414241801501f2 0x1f449188450042 0x3454041894b183e) (w 0x4c00380030012 0x140008943119a 0x2e0108002800f 0x19a404185611a59))) (q (q (w 0x2941af40118006 0x337425f804b0af2 0xc04180390076 0x155c1ca4015800a) (w 0x200c06b8015008a 0x184328806d162e 0x19a400180830956 0x140008905125e)) (q (w 0x12c02e8038802b 0xab4143826f015e 0x200c1048085048a 0x4dc1dd800f158a) (w 0x444918015122a 0x104003800b120a 0x24466893901e6 0x400980030106)))) (w 0x400680028003 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h20 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h96 h106 h108 h120 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3916,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,(R Z1868 u108 108),Z2796⟩,⟨⟨Z177,(R Z4017 u20 20),Z177,Z177⟩,(R u85 Z1109 85),(R u56 Z2027 56),(R Z3205 u122 122)⟩,⟨⟨Z470,(R Z4111 u60 60),Z470,Z470⟩,Z1358,Z2329,Z3524⟩,⟨(R Z616 u108 108),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2484 u108 108),Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,Z980,(R u37 Z1906 37),(R u56 Z2869 56)⟩,⟨⟨(R Z270 u5 5),Z4037,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),(R Z2062 u120 120),Z3319⟩,⟨⟨(R u106 Z501 106),Z4139,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1428,(R u106 Z2361 106),Z3608⟩,⟨Z712,(R Z1737 u42 42),Z2583,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3958 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1033,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z344 79),Z4057,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1242 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3357⟩,⟨⟨(R Z538 u15 15),Z4159,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u85 Z1482 85),Z2385,Z3652⟩,⟨(R u79 Z776 79),Z1782,(R Z2644 u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2221 u108 108) u123 123),Z3447⟩,⟨Z558,Z1553,Z2435,Z3690⟩,⟨(R u85 (R u65 Z862 65) 85),Z1813,(R u37 (R u21 Z2716 21) 37),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u37 Z1875 37),(R Z2803 u120 120)⟩,⟨⟨Z181,(R Z4022 u20 20),Z181,Z181⟩,Z1128,(R u56 Z2031 56),(R Z3210 u122 122)⟩,⟨⟨(R Z481 u42 42),Z4125,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1366 u28 28) u59 59),Z2343,Z3564⟩,⟨(R u79 Z645 79),(R u37 (R u1 Z1672 1) 37),Z2488,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3942,(R u1 Z41 1),(R u1 Z41 1)⟩,Z985,(R u37 Z1910 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z288,Z4042,Z288,Z288⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z3323⟩,⟨⟨(R u106 Z505 106),Z4143,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1435,(R u106 Z2367 106),Z3615⟩,⟨Z721,(R u106 Z1753 106),(R Z2591 u122 122),Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3982 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z378 u16 16),(R Z4062 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1265 121),Z2181,Z3384⟩,⟨⟨(R u79 Z543 79),(R (R Z4166 u60 60) u127 127),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1493 85),Z2394,Z3658⟩,⟨(R u79 Z808 79),Z1791,Z2676,Z3868⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z1076,(R u101 Z1999 101),Z3158⟩,⟨⟨(R u65 Z440 65),(R Z4097 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1317,(R u37 Z2281 37),Z3456⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1560 32),(R (R Z2459 u16 16) u64 64),Z3721⟩,⟨Z883,Z1819,(R u101 (R u85 Z2742 85) 101),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z957 u20 20),(R u101 Z1890 101),(R u56 Z2813 56)⟩,⟨⟨Z185,(R Z4027 u20 20),Z185,Z185⟩,(R u21 Z1133 21),Z2046,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 Z489 106),(R Z4130 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1389 u123 123),(R Z2350 u42 42),Z3570⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1698 65) 101),Z2537,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4047 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u56 (R u32 Z1197 32) 56),(R u121 Z2102 121),Z3331⟩,⟨⟨Z516,Z4148,Z516,Z516⟩,(R Z1442 u96 96),Z2371,Z3619⟩,⟨(R u79 Z761 79),(R u106 Z1758 106),(R (R Z2615 u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u37 Z1971 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z400,Z4080,Z400,Z400⟩,(R u121 Z1277 121),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨Z547,Z1536,Z2409,Z3665⟩,⟨Z818,Z1799,Z2683,Z3876⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,(R u21 Z1083 21),Z2016,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4101 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1326,Z2299,Z3500⟩,⟨Z594,(R Z1579 u15 15),Z2469,Z3742⟩,⟨Z920,(R (R Z1842 u44 44) u52 52),(R u56 Z2764 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1896 101),Z2824⟩,⟨⟨Z192,(R Z4032 u20 20),Z192,Z192⟩,(R u85 Z1156 85),Z2055,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,(R Z1393 u123 123),(R Z2355 u42 42),Z3577⟩,⟨(R (R Z697 u16 16) u30 30),Z1724,(R (R Z2563 u52 52) u58 58),Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1026,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z334 79),Z4052,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1230 u96 96) u120 120),(R u106 Z2152 106),Z3341⟩,⟨⟨Z528,(R Z4153 u127 127),Z528,Z528⟩,(R u21 Z1467 21),Z2375,Z3644⟩,⟨(R u79 Z772 79),Z1771,Z2630,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨⟨Z404,Z4086,Z404,Z404⟩,Z1296,Z2214,Z3436⟩,⟨Z554,Z1546,(R u79 Z2417 79),Z3677⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2693,Z3880⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,(R u85 Z1105 85),Z2022,Z3198⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,(R Z1338 u122 122),(R u101 Z2316 101),Z3517⟩,⟨Z612,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2477,Z3755⟩,⟨Z924,Z1860,(R u56 Z2768 56),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3917 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R Z1869 u108 108),Z2797⟩,⟨⟨Z178,(R Z4018 u20 20),Z178,Z178⟩,(R u85 Z1110 85),(R u56 Z2028 56),(R Z3206 u122 122)⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,(R (R Z1363 u28 28) u59 59),Z2332,Z3525⟩,⟨(R Z617 u108 108),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2485,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3937 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u37 Z1907 37),(R u56 Z2875 56)⟩,⟨⟨Z284,Z4038,Z284,Z284⟩,(R u85 Z1168 85),(R Z2063 u120 120),Z3320⟩,⟨⟨Z502,(R Z4140 u127 127),Z502,Z502⟩,Z1429,(R u106 Z2362 106),Z3610⟩,⟨Z715,(R u106 Z1749 106),Z2586,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1035,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4058,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R (R u106 Z2168 106) u122 122),Z3359⟩,⟨⟨(R u79 Z539 79),(R Z4160 u127 127),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1487 85),Z2387,Z3653⟩,⟨(R u79 Z804 79),Z1785,(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1313 u30 30) u58 58),(R Z2222 u123 123),Z3449⟩,⟨Z565,(R u32 Z1554 32),Z2437,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),Z1814,(R u37 (R u21 Z2719 21) 37),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3922 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z953,(R u37 Z1879 37),Z2806⟩,⟨⟨Z182,(R Z4024 u20 20),Z182,Z182⟩,Z1129,Z2033,Z3231⟩,⟨⟨(R Z484 u42 42),Z4126,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1369,Z2344,Z3566⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3943 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z988,(R u37 Z1911 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z290,Z4043,Z290,Z290⟩,Z1180,(R u121 (R u106 Z2093 106) 121),Z3325⟩,⟨⟨Z506,(R Z4145 u60 60),Z506,Z506⟩,Z1436,(R u106 Z2368 106),Z3616⟩,⟨Z723,Z1754,(R Z2593 u122 122),Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u37 Z1961 37),Z3096⟩,⟨⟨Z383,Z4063,Z383,Z383⟩,(R u121 Z1268 121),Z2183,Z3395⟩,⟨⟨(R u79 Z544 79),(R Z4167 u127 127),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1496,Z2399,Z3660⟩,⟨(R u79 Z810 79),Z1796,Z2677,Z3873⟩⟩,⟨⟨⟨Z150,Z4003,Z150,Z150⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4098 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1319,(R u37 Z2284 37),Z3458⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1562 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3722⟩,⟨Z901,(R (R Z1839 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u20 20),(R u101 Z1891 101),(R u56 Z2814 56)⟩,⟨⟨Z186,(R Z4028 u20 20),Z186,Z186⟩,(R u21 Z1140 21),Z2048,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,(R Z1390 u123 123),(R Z2351 u42 42),Z3572⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),Z2541,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1020,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z331 79),Z4048,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u56 (R u32 Z1202 32) 56),(R u121 Z2106 121),Z3333⟩,⟨⟨Z520,Z4149,Z520,Z520⟩,(R Z1443 u96 96),(R u106 Z2372 106),Z3620⟩,⟨(R u79 Z763 79),Z1761,(R (R Z2616 u52 52) u59 59),Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3989,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,(R u121 Z1280 121),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨Z548,Z1543,(R u79 Z2412 79),Z3666⟩,⟨Z821,Z1800,Z2687,Z3877⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4008,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1102 u30 30),(R u56 Z2017 56),Z3186⟩,⟨⟨(R u65 Z449 65),(R Z4102 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1328,(R u101 Z2304 101),Z3501⟩,⟨Z599,(R u79 Z1591 79),Z2470,Z3746⟩,⟨Z921,(R (R Z1843 u44 44) u52 52),(R u56 Z2765 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3932,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 Z1898 101),Z2851⟩,⟨⟨Z193,(R (R Z4033 u20 20) u127 127),Z193,Z193⟩,(R u85 Z1157 85),(R Z2058 u120 120),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u106 Z498 106),Z4135,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1422,(R u106 Z2356 106),Z3578⟩,⟨Z703,Z1725,(R (R Z2565 u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z335 79),Z4053,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1232 u96 96) u120 120),(R u106 Z2161 106),Z3351⟩,⟨⟨Z532,(R Z4156 u60 60),Z532,Z532⟩,(R Z1470 u30 30),Z2379,Z3645⟩,⟨(R u79 Z773 79),Z1773,Z2636,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4087,Z405,Z405⟩,(R (R Z1309 u28 28) u30 30),(R (R Z2217 u108 108) u123 123),Z3437⟩,⟨(R u79 Z555 79),(R Z1547 u96 96),(R u79 Z2421 79),Z3680⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R Z2696 u120 120),Z3881⟩⟩,⟨⟨⟨Z174,Z4014,Z174,Z174⟩,(R u85 Z1106 85),(R u56 Z2023 56),Z3199⟩,⟨⟨Z460,Z4107,Z460,Z460⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3519⟩,⟨(R Z613 u108 108),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2481,Z3756⟩,⟨Z925,(R Z1865 u108 108),Z2770,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3918,(R u1 Z9 1),(R u1 Z9 1)⟩,Z933,(R Z1870 u108 108),Z2798⟩,⟨⟨Z179,(R Z4020 u20 20),Z179,Z179⟩,(R u85 Z1111 85),Z2029,(R Z3207 u122 122)⟩,⟨⟨Z473,(R Z4113 u127 127),Z473,Z473⟩,(R (R Z1364 u28 28) u59 59),Z2333,Z3530⟩,⟨Z618,Z1659,(R Z2486 u108 108),Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u37 Z1908 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z285,Z4040,Z285,Z285⟩,(R u85 Z1169 85),Z2064,Z3321⟩,⟨⟨(R u106 Z503 106),Z4141,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1430,Z2365,Z3613⟩,⟨Z719,Z1750,(R Z2588 u122 122),Z3816⟩⟩,⟨⟨⟨Z87,(R Z3960 u127 127),Z87,Z87⟩,Z1036,Z1957,(R u121 Z2943 121)⟩,⟨⟨Z359,Z4059,Z359,Z359⟩,(R u57 Z1248 57),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3372⟩,⟨⟨Z541,(R Z4161 u127 127),Z541,Z541⟩,(R u85 Z1488 85),Z2388,Z3654⟩,⟨(R u79 Z805 79),Z1787,(R Z2646 u123 123),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2276,Z3452⟩,⟨Z567,(R u32 Z1557 32),(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),Z1817,(R u37 (R u21 Z2720 21) 37),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u37 (R Z1888 u5 5) 37),(R u56 Z2811 56)⟩,⟨⟨Z183,(R Z4025 u20 20),Z183,Z183⟩,(R u21 Z1130 21),Z2042,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,Z1372,Z2345,Z3568⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1678 1) 37),Z2511,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u37 Z1913 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z293,Z4044,Z293,Z293⟩,Z1182,(R u121 (R u106 Z2096 106) 121),Z3327⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1440,Z2369,Z3617⟩,⟨(R u79 Z753 79),(R u106 Z1755 106),Z2594,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,(R u37 Z1969 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z389,(R Z4064 u127 127),Z389,Z389⟩,(R u121 Z1271 121),(R (R Z2191 u44 44) u59 59),Z3412⟩,⟨(R u79 Z545 79),Z1532,(R Z2406 u15 15),Z3661⟩,⟨(R u79 Z812 79),Z1797,Z2681,Z3874⟩⟩,⟨⟨⟨Z152,Z4004,Z152,Z152⟩,(R u21 Z1079 21),Z2009,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1320,(R u37 Z2285 37),Z3491⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1566,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3724⟩,⟨Z903,(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u101 Z1894 101),(R u56 Z2815 56)⟩,⟨⟨Z187,(R Z4029 u20 20),Z187,Z187⟩,(R u21 Z1142 21),Z2050,Z3302⟩,⟨⟨(R u106 Z492 106),(R Z4132 u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1391 u123 123),(R Z2352 u42 42),Z3574⟩,⟨(R (R Z692 u16 16) u30 30),(R u101 (R u65 Z1704 65) 101),Z2560,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z332,(R Z4049 u127 127),Z332,Z332⟩,Z1214,(R u121 Z2109 121),Z3337⟩,⟨⟨Z521,(R Z4151 u60 60),Z521,Z521⟩,(R Z1446 u96 96),(R u106 Z2373 106),Z3635⟩,⟨(R u79 Z770 79),Z1765,(R (R Z2618 u52 52) u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u37 Z1974 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z402,Z4084,Z402,Z402⟩,Z1282,(R Z2196 u59 59),Z3433⟩,⟨(R u79 Z550 79),Z1544,Z2413,Z3668⟩,⟨(R Z829 u96 96),Z1801,Z2688,Z3878⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4011 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1103 85),(R u56 Z2019 56),Z3187⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1336 u122 122),(R u101 Z2310 101),Z3505⟩,⟨Z603,(R u79 Z1596 79),Z2471,Z3747⟩,⟨Z922,(R (R Z1844 u44 44) u52 52),(R u56 Z2766 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u101 (R Z1904 u69 69) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,(R u85 Z1159 85),(R Z2060 u120 120),Z3317⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,Z1423,Z2358,Z3579⟩,⟨Z708,Z1728,(R (R Z2567 u52 52) u58 58),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1030,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z336,Z4055,Z336,Z336⟩,Z1235,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3352⟩,⟨⟨(R Z533 u15 15),(R Z4157 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u85 Z1475 85),Z2382,Z3649⟩,⟨(R u79 Z774 79),Z1774,(R Z2641 u123 123),Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2219 u108 108) u123 123),Z3439⟩,⟨(R u79 Z556 79),(R Z1548 u96 96),(R u79 Z2426 79),Z3684⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R Z2699 u120 120),Z3882⟩⟩,⟨⟨⟨Z175,(R Z4015 u127 127),Z175,Z175⟩,(R u85 Z1107 85),(R u56 Z2025 56),Z3200⟩,⟨⟨Z462,Z4108,Z462,Z462⟩,(R Z1340 u122 122),(R u101 Z2320 101),Z3521⟩,⟨(R Z614 u108 108),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2482 u108 108),Z3758⟩,⟨Z927,(R Z1866 u108 108),Z2771,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3920,(R u1 Z11 1),(R u1 Z11 1)⟩,Z934,(R u37 Z1873 37),(R Z2802 u120 120)⟩,⟨⟨Z180,(R Z4021 u20 20),Z180,Z180⟩,(R u85 Z1112 85),(R u56 Z2030 56),(R Z3209 u122 122)⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3563⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,(R u37 Z1909 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z287,Z4041,Z287,Z287⟩,(R u85 Z1170 85),(R u57 Z2076 57),Z3322⟩,⟨⟨(R u106 Z504 106),Z4142,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1434,(R u106 Z2366 106),Z3614⟩,⟨Z720,(R u106 Z1752 106),(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨Z88,(R Z3981 u20 20),Z88,Z88⟩,Z1037,Z1958,(R u121 Z2944 121)⟩,⟨⟨Z372,Z4060,Z372,Z372⟩,(R u57 Z1251 57),Z2170,Z3378⟩,⟨⟨Z542,(R Z4165 u60 60),Z542,Z542⟩,(R u85 Z1490 85),Z2390,Z3656⟩,⟨(R u79 Z807 79),Z1788,Z2675,Z3866⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R Z3155 u127 127)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1316,(R u37 Z2278 37),Z3454⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1558 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),Z1818,(R u101 (R u85 Z2736 85) 101),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,(R u101 Z1889 101),(R u56 Z2812 56)⟩,⟨⟨Z184,(R Z4026 u20 20),Z184,Z184⟩,(R u21 Z1131 21),Z2044,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,Z1375,Z2349,Z3569⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,Z1931,(R u57 Z2923 57)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 (R u32 Z1191 32) 56),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨⟨Z515,(R Z4147 u127 127),Z515,Z515⟩,(R Z1441 u96 96),Z2370,Z3618⟩,⟨(R u79 Z760 79),(R u106 Z1756 106),Z2613,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1041,(R u37 Z1970 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z399,Z4079,Z399,Z399⟩,(R u121 Z1274 121),(R (R Z2193 u44 44) u59 59),Z3417⟩,⟨Z546,Z1533,(R Z2408 u15 15),Z3663⟩,⟨Z816,Z1798,Z2682,Z3875⟩⟩,⟨⟨⟨Z156,Z4006,Z156,Z156⟩,(R u21 Z1080 21),Z2011,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1322,(R u37 Z2296 37),Z3495⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1571,Z2464,Z3733⟩,⟨(R Z906 u20 20),(R Z1841 u52 52),Z2753,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u101 Z1895 101),Z2823⟩,⟨⟨Z188,(R (R Z4031 u20 20) u60 60),Z188,Z188⟩,(R u21 Z1144 21),Z2052,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u106 Z495 106),Z4133,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1392 u123 123),(R Z2354 u42 42),Z3575⟩,⟨(R (R Z694 u16 16) u30 30),Z1712,(R (R Z2562 u52 52) u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨Z333,Z4051,Z333,Z333⟩,Z1220,(R u106 Z2148 106),Z3339⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R u21 Z1461 21),(R u106 Z2374 106),Z3641⟩,⟨(R u79 Z771 79),Z1770,(R (R Z2619 u52 52) u59 59),Z3833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),Z1983,Z3105⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,Z1288,Z2207,Z3434⟩,⟨(R u79 Z551 79),Z1545,(R u79 Z2415 79),Z3670⟩,⟨Z830,Z1808,Z2689,Z3879⟩⟩,⟨⟨⟨Z172,(R Z4012 u60 60),Z172,Z172⟩,(R u85 Z1104 85),(R u56 Z2021 56),Z3188⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,(R Z1337 u122 122),(R u101 Z2311 101),Z3506⟩,⟨Z605,(R (R Z1601 u96 96) u127 127),Z2475,Z3752⟩,⟨Z923,Z1848,(R u56 Z2767 56),Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,Z972,Z1905,(R u56 Z2863 56)⟩,⟨⟨Z264,Z4036,Z264,Z264⟩,(R u85 Z1166 85),(R Z2061 u120 120),Z3318⟩,⟨⟨(R u106 Z500 106),(R Z4138 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1424,Z2359,Z3593⟩,⟨Z709,(R Z1734 u42 42),Z2579,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z343 79),Z4056,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1239 57),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3353⟩,⟨⟨(R Z534 u15 15),Z4158,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u85 Z1481 85),Z2383,Z3651⟩,⟨(R u79 Z775 79),Z1775,(R Z2642 u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z408 1),Z4089,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2220 u108 108) u123 123),Z3446⟩,⟨(R u79 Z557 79),(R Z1550 u96 96),(R Z2429 u127 127),Z3686⟩,⟨(R u21 (R u1 Z849 1) 21),Z1812,(R u37 (R u21 Z2710 21) 37),Z3883⟩⟩,⟨⟨⟨Z176,(R Z4016 u127 127),Z176,Z176⟩,(R u85 Z1108 85),Z2026,Z3204⟩,⟨⟨Z465,Z4109,Z465,Z465⟩,Z1341,Z2325,Z3522⟩,⟨(R Z615 u108 108),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z2483 u108 108),Z3759⟩,⟨Z929,Z1867,Z2778,(R Z3915 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
