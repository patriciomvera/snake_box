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
private def s2715289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (lf 15100813457) (lf 15369609413) (lf 1612345298024710182)) (node (node (lf 110511187370119) (lf 13087506460) (lf 110511187370119) (lf 110511187370119)) (lf 6789194545579406164104) (lf 6241755205) (lf 1657385143260282928)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (lf 97318457409680) (lf 1794259) (lf 3187075)) (node (lf 101715094446217) (lf 1531963) (lf 139103053652125) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 118210990497927) (lf 136904835915977)) (node (node (lf 86321394720901) (lf 1597475) (lf 86321394720901) (lf 86321394720901)) (lf 1532067) (lf 1695823) (lf 137454121795762)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 52232641372183) (lf 3326217)) (node (lf 14698111123) (lf 139100906021045) (lf 14967070935) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 100065222246416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 1477220814650114056) (lf 1958123)) (node (node (lf 13892706439) (lf 2031651) (lf 13892706439) (lf 13892706439)) (lf 15906218149) (lf 8781650092566125265038) (lf 2072701)) (node (node (lf 30238247673863) (lf 123159664394326) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163456660) (lf 6376087579) (lf 3490073)) (node (lf 103914386137229) (lf 12819325111) (lf 141302345490593) (lf 3244363))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 745549) (lf 1067481769849749676)) (node (node (lf 7674566190327676371080) (lf 16912810108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 123709085573321) (lf 17249034431)) (node (node (lf 14429642899) (lf 16644866148) (lf 14429642899) (lf 14429642899)) (lf 855785096552431766) (lf 68725718491165) (lf 3227943)) (node (lf 14966546583) (lf 1614019) (lf 1603340847750594596) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 1630279) (lf 128108608413863)) (node (node (lf 110510650499205) (lf 125354795368476) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123400) (lf 7315496973) (lf 1007699)) (node (node (lf 15944596496403) (lf 12214689846) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 14698569875) (lf 3260675)) (node (lf 828746454143238280) (lf 11585104751532957909018) (lf 53332690001999) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 10773348927598900822020) (lf 127007486173319) (lf 136904835899561)) (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 6375989319) (lf 17181909176)) (node (node (lf 10537345173) (lf 2031683) (lf 10537345173) (lf 10537345173)) (lf 169328347856916) (lf 1540282755446259734) (lf 3457297)) (node (lf 1279038238836817932) (lf 139100905971869) (lf 14967038159) (lf 3342661))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 10846928735012479320070) (lf 128106595147973) (lf 8389501029)) (node (node (lf 44533509398537) (lf 12080971828) (lf 44533509398537) (lf 44533509398537)) (lf 8707709976289488437388) (lf 6510223439) (lf 208915598770268)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711958) (lf 16846135515) (lf 3277083)) (node (lf 8117414157133615939732) (lf 1564855) (lf 1013431976714698912) (lf 3359063))) (node (node (node (lf 40133315338247) (lf 123155503644696) (lf 40133315338247) (lf 40133315338247)) (lf 97318121824421) (lf 1794253) (lf 7449927727)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 114912724066449) (lf 16846282943)) (node (node (lf 14429905047) (lf 16644882534) (lf 14429905047) (lf 14429905047)) (lf 136901614297269) (lf 139103322218715) (lf 3195179)) (node (lf 14966841495) (lf 1613893) (lf 130307766132933) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 319523) (lf 47833655336967) (lf 1071984270166999238)) (node (node (lf 92919001391241) (lf 16644276252) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318609442) (lf 14027432077) (lf 679987)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 14832672917) (lf 3416479)) (node (lf 1270064574820999186) (lf 16845873339) (lf 15101321435) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 8486430125394151096454) (lf 1117020816129425576)) (node (node (lf 112711552966797) (lf 15033720928) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 14966989007) (lf 8389615707)) (node (node (lf 99516339626117) (lf 117661166649416) (lf 99516339626117) (lf 99516339626117)) (lf 101716973740197) (lf 118211594469526) (lf 3227925)) (node (lf 121506840682651) (lf 1135011022429913244) (lf 53332690051153) (lf 3375433))) (node (node (node (lf 4765048839) (lf 16644177936) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 128107132035209) (lf 7315497005)) (node (node (lf 114908697059469) (lf 13423149128) (lf 114908697059469) (lf 114908697059469)) (lf 4228243495) (lf 5436448841) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 9224371956933029675162) (lf 3440925)) (node (lf 10805797015) (lf 21475344432) (lf 1153045214430625952) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 15771828248) (lf 40133852209157) (lf 40133852209157)) (lf 101716168335497) (lf 1925327) (lf 16040714415)) (node (node (lf 82814444134824463330082835) (lf 126455917625396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719377) (lf 941365585509941392) (lf 140753462083774)) (node (node (lf 13745439023113) (lf 16912449643) (lf 13745439023113) (lf 13745439023113)) (lf 101716973658265) (lf 15101305037) (lf 3326251)) (node (lf 999903581619568782) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 7379454317793297612932) (lf 12080021539) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925293) (lf 15906611405) (lf 2056371)) (node (node (lf 10182836931262867980292) (lf 15033172035) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550856883) (lf 120960373522580) (lf 3383707)) (node (lf 12550643867) (lf 12550824091) (lf 15101321431) (lf 3408193))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 44535120437257) (lf 893035)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 16040714439) (lf 16980598971)) (node (node (lf 6641530511650192507012) (lf 13422649416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163571364) (lf 6376104027) (lf 3375385)) (node (lf 121508719730843) (lf 4228341815) (lf 193520556818512) (lf 3490121))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 1044945627757707400) (lf 139104127590573)) (node (node (lf 114910844559501) (lf 15436415078) (lf 114910844559501) (lf 114910844559501)) (lf 11879702695) (lf 6510223433) (lf 1139548160517701820)) (node (node (lf 100615582834823) (lf 138553498501216) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 68725718605853) (lf 3227941)) (node (lf 12819112087) (lf 565315) (lf 8634112179769926238370) (lf 3211615))) (node (node (node (lf 84122371432583) (lf 11275567132) (lf 84122371432583) (lf 84122371432583)) (lf 101716168319113) (lf 5436448837) (lf 7449747505)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 401425) (lf 1728595) (lf 17249018081)) (node (lf 153933305790472) (lf 833265998702641304) (lf 139103322218653) (lf 3424565)) (node (lf 10805813393) (lf 112713432342661) (lf 1892455) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 13758931077) (lf 1612349146650951718)) (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123428) (lf 7315497029) (lf 202317522141232)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 97318457376912) (lf 1728659) (lf 3195139)) (node (lf 6789122479188201341064) (lf 4228341787) (lf 9298167940976811278492) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 127007083520135) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 1335363) (lf 95117487743109) (lf 95117487743109)) (lf 1925307) (lf 5436465223) (lf 141303956185273)) (node (node (lf 10537312403) (lf 15436636262) (lf 10537312403) (lf 10537312403)) (lf 29140480991253) (lf 1540282755446358086) (lf 3178765)) (node (lf 981886983818403986) (lf 139100906021021) (lf 14967070935) (lf 3547567))) (node (node (node (lf 1105927) (lf 9664225296) (lf 1105927) (lf 1105927)) (lf 30239724199943) (lf 1477224663142154248) (lf 1925347)) (node (node (lf 13892968591) (lf 2031779) (lf 13892968591) (lf 13892968591)) (lf 12684992653) (lf 1712209) (lf 1711436586065690716)) (node (node (lf 47830433718279) (lf 125358687682646) (lf 47830433718279) (lf 47830433718279)) (lf 1499191) (lf 8255135771) (lf 3522841)) (node (lf 121506572181645) (lf 1564859) (lf 141302345474257) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 13087473688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 1135037413930401964)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 114912858284177) (lf 17248936159)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 12839366271999406604316) (lf 3309863)) (node (lf 14966546575) (lf 1630403) (lf 1603336999258325028) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 1008894837687255184) (lf 47834058006599) (lf 131407143526599)) (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 14027432133) (lf 1007667)) (node (node (lf 29138736029715) (lf 15772074038) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 14832787653) (lf 3293443)) (node (lf 828750302635278472) (lf 12819341499) (lf 1576312652513886286) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 127008023044231) (lf 128108474212521)) (node (node (lf 112711552868493) (lf 14362001443) (lf 112711552868493) (lf 112711552868493)) (lf 3288702989) (lf 7449731143) (lf 16712007864)) (node (node (lf 99516071190661) (lf 2031811) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 122609976533143) (lf 3391763)) (node (lf 1279072873654468628) (lf 139100905906333) (lf 1827031) (lf 3227975))) (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (lf 10847144907794593103878) (lf 110514274869385) (lf 7315693645)) (node (node (lf 10035244958226898321416) (lf 12215189558) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3288719399) (lf 53331750412305) (lf 141304224768221)) (node (node (lf 10256777044238822162438) (lf 16644751446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1396146124410372118) (lf 14832853147) (lf 3293467)) (node (lf 8117414157133615939724) (lf 1564847) (lf 1153045214564941984) (lf 3408215))) (node (node (node (lf 40133852209159) (lf 125354526933016) (lf 40133852209159) (lf 40133852209159)) (lf 101716168335525) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 123709085556881) (lf 140754267521246)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 101717107875993) (lf 16980353243) (lf 3244331)) (node (lf 855771900466610318) (lf 55530505183301) (lf 128108474179749) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (lf 417827) (lf 56630687948871) (lf 1071984270166999206)) (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 1433773) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 29138736029701) (lf 13423370312) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 14765670596) (lf 3449251)) (node (lf 1270064576834273307) (lf 12819325107) (lf 15101321435) (lf 3326271))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 8486466157489704943750) (lf 1049465172316979368)) (node (node (lf 918828892453707908) (lf 15301640227) (lf 918828892453707908) (lf 918828892453707908)) (lf 11068532859376786243596) (lf 16040730831) (lf 8389615675)) (node (node (lf 10537312389) (lf 123158724870216) (lf 10537312389) (lf 10537312389)) (lf 101716973740181) (lf 122060220711062) (lf 3277077)) (node (lf 86322065875085) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3408201))) (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1044949476249747652) (lf 68726792429645)) (node (node (lf 114908697059465) (lf 14362673238) (lf 114908697059465) (lf 114908697059465)) (lf 7449468967) (lf 6510223437) (lf 1153060609606910172)) (node (node (lf 10268893319) (lf 15033262176) (lf 10268893319) (lf 10268893319)) (lf 105015777091751) (lf 1810525) (lf 3490077)) (node (lf 10805797007) (lf 21475344432) (lf 1859683) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 16644243480) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402121) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 401455) (lf 1008921229322190992) (lf 137454927200446)) (node (node (lf 1261021641035644936) (lf 16913358972) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 16980386013) (lf 3391789)) (node (lf 999903581619536014) (lf 11953940561512599404548) (lf 1044961022799544484) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (lf 1433763) (lf 14832738445) (lf 1859795)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 14765555860) (lf 3178761)) (node (lf 14698127515) (lf 16845856923) (lf 15101321423) (lf 3440961))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 1477224663142154308) (lf 909419)) (node (node (lf 11745239183) (lf 1925155) (lf 11745239183) (lf 11745239183)) (lf 15906250925) (lf 13893165199) (lf 2056411)) (node (node (lf 1237015) (lf 15772221512) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 6241869907) (lf 3408153)) (node (lf 88521223348365) (lf 4228309039) (lf 193520556802128) (lf 3539273))) (node (node (node (lf 13355835527) (lf 11275534360) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 1044949476249747592) (lf 130307497500845)) (node (node (lf 114909770817673) (lf 1376363) (lf 114909770817673) (lf 114909770817673)) (lf 12819243183) (lf 53331750363153) (lf 1153060608667254972)) (node (node (lf 118207768879239) (lf 126459138850916) (lf 118207768879239) (lf 118207768879239)) (lf 855785096552530086) (lf 68725987057741) (lf 3309861)) (node (lf 14966595735) (lf 581699) (lf 1876069) (lf 3293535))) (node (node (node (lf 92918464454791) (lf 98966515908636) (lf 92918464454791) (lf 92918464454791)) (lf 128104447385737) (lf 6241787981) (lf 7315529777)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 6107619411) (lf 141304224751841)) (node (lf 153933305774088) (lf 1116994424628740264) (lf 16980353229) (lf 3473717)) (node (lf 15100813469) (lf 15369576645) (lf 61029808136231) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 15369543813) (lf 128108608643271)) (node (node (lf 84122371432581) (lf 117658213859356) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 7315628109) (lf 202317387923504)) (node (node (lf 7748434236364146507923) (lf 125356540198966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318323159184) (lf 14698602707) (lf 3227907)) (node (lf 720660063086346376) (lf 8254906427) (lf 1826911) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 10773132750418740527108) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 112709673787525) (lf 1597603) (lf 112709673787525) (lf 112709673787525)) (lf 1053944579064430754) (lf 6376005711) (lf 17181909224)) (node (node (lf 12147925139) (lf 1925187) (lf 12147925139) (lf 12147925139)) (lf 1387137825643986964) (lf 1540282755446358038) (lf 3293453)) (node (lf 1286173) (lf 103915996946589) (lf 1827035) (lf 3227973))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 1477224663142137864) (lf 2056427)) (node (node (lf 927837190414786694) (lf 16912449571) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 53331750412361) (lf 208915598884972)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 14967087323) (lf 3162395)) (node (lf 6936696433977169445004) (lf 12819292335) (lf 141302345474209) (lf 3293515))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 8486322021408760414342) (lf 1695949) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 123709085573265) (lf 17248936127)) (node (node (lf 12282159239) (lf 15435915366) (lf 12282159239) (lf 12282159239)) (lf 101717107974313) (lf 12839492372788972978204) (lf 3326247)) (node (lf 12819030159) (lf 1728707) (lf 1603340847750348836) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 56630151028807) (lf 127008828350631)) (node (node (lf 110511187370117) (lf 10469859356) (lf 110511187370117) (lf 110511187370117)) (lf 483373) (lf 14832771277) (lf 811091)) (node (node (lf 29139004465171) (lf 16644489270) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 14832787605) (lf 3326211)) (node (lf 828750302635262088) (lf 12685107379) (lf 1576312102422495310) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 8486466157489772093634) (lf 136904835670185)) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (lf 7315267629) (lf 7449862223) (lf 140754200363192)) (node (node (lf 10268876933) (lf 16912449603) (lf 10268876933) (lf 10268876933)) (lf 1387137825643986964) (lf 122060220809414) (lf 3490067)) (node (lf 1279072873654419468) (lf 851282596235411612) (lf 1827023) (lf 3293511))) (node (node (node (lf 2617434119) (lf 125353990062096) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 128107132035271) (lf 8389501005)) (node (node (lf 10035389090457605750796) (lf 1376323) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4228259887) (lf 5436465169) (lf 141304224653533)) (node (node (lf 10268893331) (lf 138552827412566) (lf 10268893331) (lf 10268893331)) (lf 1396149973036613654) (lf 16846151899) (lf 3326235)) (node (lf 8117414155484147122316) (lf 21475344432) (lf 9445746397716005126304) (lf 3424599))) (node (node (node (lf 13745036271621) (lf 126454038577176) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402149) (lf 1695939) (lf 16040911055)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 123709085524113) (lf 140754267521214)) (node (node (lf 7896026202252887867526) (lf 2031723) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297257) (lf 14832853149) (lf 3260715)) (node (lf 999887088542466190) (lf 55530236715013) (lf 130307497435301) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (lf 811043) (lf 56630687883271) (lf 1044962122311188646)) (node (node (lf 110512261177481) (lf 1376291) (lf 110512261177481) (lf 110512261177481)) (lf 1417379) (lf 15906480325) (lf 2056419)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 14765670548) (lf 3514795)) (node (lf 1270064576834265106) (lf 12819325083) (lf 123710025162959) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 1646665) (lf 1117020816129196200)) (node (node (lf 1216014783430647814) (lf 15302156388) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879686309) (lf 14027448463) (lf 2072827)) (node (node (lf 12147990677) (lf 125357748158536) (lf 12147990677) (lf 12147990677)) (lf 103916265447573) (lf 999917328870719638) (lf 3326229)) (node (lf 103914386186381) (lf 1135011022027194524) (lf 193520556818524) (lf 3424585))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 936859236700815496) (lf 68726792429613)) (node (node (lf 114908697043081) (lf 15033761888) (lf 114908697043081) (lf 114908697043081)) (lf 4228243471) (lf 53331750395921) (lf 1153060609606910140)) (node (node (lf 12282175639) (lf 15772418144) (lf 12282175639) (lf 12282175639)) (lf 105015777091735) (lf 68725987057755) (lf 3522845)) (node (lf 12819112091) (lf 2621488) (lf 6913040483) (lf 3178845))) (node (node (node (lf 9739988966106397196292) (lf 138548666662936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 101716705222821) (lf 1053962173398220994) (lf 7449976913)) (node (node (lf 10403094675) (lf 15772057652) (lf 10403094675) (lf 10403094675)) (lf 3288702993) (lf 1008921229322158224) (lf 17249050873)) (node (node (lf 153933305790484) (lf 16913465468) (lf 153933305790484) (lf 153933305790484)) (lf 136901614280857) (lf 15101304989) (lf 3375413)) (node (lf 999903581216882830) (lf 13758963909) (lf 1062975421309026468) (lf 3506533)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 1859747) (lf 113812943986823) (lf 128108608659657)) (node (node (lf 9887797121270329483268) (lf 12214255651) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 15906480269) (lf 1859763)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1761367) (lf 3211529)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 15101321423) (lf 3473729))) (node (node (node (lf 13221666949) (lf 11275468816) (lf 13221666949) (lf 13221666949)) (lf 6641602578041397330052) (lf 12101424440460528091144) (lf 1007723)) (node (node (lf 13892722831) (lf 1335403) (lf 13892722831) (lf 13892722831)) (lf 12684992677) (lf 16040845519) (lf 2056379)) (node (node (lf 30238247673875) (lf 16644636744) (lf 30238247673875) (lf 30238247673875)) (lf 828761849185206420) (lf 8255152219) (lf 3424537)) (node (lf 103914654638229) (lf 1432179320012849198) (lf 141302345490653) (lf 3162443))) (node (node (node (lf 11208417415) (lf 98966247473176) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 1044949476249731208) (lf 139104127393965)) (node (node (lf 114910844690577) (lf 1925288) (lf 114910844690577) (lf 114910844690577)) (lf 11879702671) (lf 5436416017) (lf 17249034479)) (node (node (lf 118209782161559) (lf 15301697636) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 53332555702301) (lf 3326245)) (node (lf 10403111055) (lf 680003) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 100066027552796) (lf 110510650499207) (lf 110510650499207)) (lf 128105521225897) (lf 7315529805) (lf 202317522370640)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 5839151123) (lf 141304157634784)) (node (lf 101715094462613) (lf 1116994424628740248) (lf 14832738461) (lf 3506485)) (node (lf 10805780625) (lf 13490495621) (lf 1612349146651181126) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 8412634141899923931268) (lf 131407277777095)) (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 6241755149) (lf 1007715)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 14430134419) (lf 3252619)) (node (lf 828750302635278484) (lf 8254873627) (lf 53332690034775) (lf 3473719))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (lf 10773348923200854310916) (lf 118211393151111) (lf 136904835899593)) (node (node (lf 95118293082253) (lf 13422362659) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 7449747535) (lf 140754200363192)) (node (node (lf 99516339658901) (lf 1597547) (lf 99516339658901) (lf 99516339658901)) (lf 169328347856932) (lf 1540278906820018198) (lf 3293455)) (node (lf 51129237020685) (lf 139100905971885) (lf 14967038159) (lf 3293509))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 114912455614661) (lf 1941613)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 5436465225) (lf 208915598884956)) (node (node (lf 47832446984211) (lf 14362173526) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036711974) (lf 14832853203) (lf 3244315)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 1153045214564942032) (lf 3342667))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 8486322024707295297670) (lf 1679555) (lf 7449927759)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 123709085556937) (lf 17248805055)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 101717107974297) (lf 15101305051) (lf 3162411)) (node (lf 14966513807) (lf 1859779) (lf 128108474425541) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 303139) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 110512261111941) (lf 15771861020) (lf 110512261111941) (lf 110512261111941)) (lf 876591) (lf 15906513101) (lf 811059)) (node (node (lf 15944596496389) (lf 138550679928886) (lf 15944596496389) (lf 15944596496389)) (lf 3959873587) (lf 14161584277) (lf 3350935)) (node (lf 1269787) (lf 12685107355) (lf 123710025195735) (lf 3211583))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 7896134315035445444742) (lf 1117020816129425608)) (node (node (lf 112711552835717) (lf 15033172003) (lf 112711552835717) (lf 112711552835717)) (lf 7315234853) (lf 14027448519) (lf 2056315)) (node (node (lf 12147957909) (lf 16913031292) (lf 12147957909) (lf 12147957909)) (lf 169328347742228) (lf 122060220809366) (lf 3178773)) (node (lf 88521223397525) (lf 1135011022429913260) (lf 1843297) (lf 3342663))) (node (node (node (lf 4764917767) (lf 126453501706256) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 128107132035269) (lf 8389500973)) (node (node (lf 10035389090457605734408) (lf 1597608) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7449485359) (lf 53331750395977) (lf 141304224653501)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091763) (lf 14698569883) (lf 3391773)) (node (lf 8117414157133615890572) (lf 2621502) (lf 1153045214564843680) (lf 3473751))) (node (node (node (lf 40133315338245) (lf 10201423896) (lf 40133315338245) (lf 40133315338245)) (lf 101716705222823) (lf 1794255) (lf 16040911023)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 1008921229322191048) (lf 140754267390142)) (node (node (lf 1253401) (lf 2031851) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 139103053766813) (lf 3309867)) (node (lf 999903581619568790) (lf 11953832472922519257092) (lf 1062977070778040516) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 98531217785703672605851654) (lf 1071984270166769830)) (node (node (lf 110512261243017) (lf 1376419) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 13758931085) (lf 2056403)) (node (node (lf 10182728842672787832836) (lf 14362894422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12148170899) (lf 14094467220) (lf 3547567)) (node (lf 10537361555) (lf 16845889723) (lf 15101321431) (lf 3375425))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 44535120453701) (lf 1925227)) (node (node (lf 9731956871) (lf 15435874339) (lf 9731956871) (lf 9731956871)) (lf 12685025453) (lf 14966972615) (lf 16980599003)) (node (node (lf 12147925125) (lf 126457259802696) (lf 12147925125) (lf 12147925125)) (lf 101716973625493) (lf 1794139) (lf 3277079)) (node (lf 121506572230797) (lf 1564735) (lf 1585320401457348688) (lf 3457353))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 8560226109437932765320) (lf 139104127590605)) (node (node (lf 114909770817677) (lf 15302197348) (lf 114909770817677) (lf 114909770817677)) (lf 7449600047) (lf 5436448785) (lf 1153060609606779068)) (node (node (lf 14429659287) (lf 16644833376) (lf 14429659287) (lf 14429659287)) (lf 101717107859607) (lf 53332555816989) (lf 3178789)) (node (lf 14966595739) (lf 1597507) (lf 15504023779) (lf 3277149))) (node (node (node (lf 9740205138888510980100) (lf 10940022812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 128104984289445) (lf 1679437) (lf 7449976881)) (node (node (lf 12013707411) (lf 16644472884) (lf 12013707411) (lf 12013707411)) (lf 401453) (lf 1008921229187940496) (lf 17249050849)) (node (lf 1261021641035644936) (lf 136901614182553) (lf 139103322218701) (lf 3391797)) (node (lf 10805813401) (lf 125907840344261) (lf 1062977070777794724) (lf 3539301)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 127008023060679) (lf 128108608659625)) (node (node (lf 9887797121271134789636) (lf 12215148598) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925295) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 10268876947) (lf 15302418532) (lf 10268876947) (lf 10268876947)) (lf 6863008549520194945170) (lf 52232641470487) (lf 3293449)) (node (lf 12550627475) (lf 103916399665309) (lf 1843423) (lf 3506497))) (node (node (node (lf 13221798021) (lf 98965710602256) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 12101424440460528091144) (lf 1941739)) (node (node (lf 11745222791) (lf 1925283) (lf 11745222791) (lf 11745222791)) (lf 11611185293) (lf 16040714383) (lf 16846119099)) (node (node (lf 47830433718291) (lf 138551887888456) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 6241869851) (lf 3473689)) (node (lf 121508719763613) (lf 12819325111) (lf 141302345490641) (lf 3195211))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 647245) (lf 1135037413930598604)) (node (node (lf 6493974569610265067656) (lf 2031784) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 6510223377) (lf 17249034463)) (node (node (lf 12282159251) (lf 15772450916) (lf 12282159251) (lf 12282159251)) (lf 828762948696850582) (lf 68725987057693) (lf 3211559)) (node (lf 12819062935) (lf 811075) (lf 1603340847750594628) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 128105521160329) (lf 5436448781) (lf 202317522370608)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (lf 97318457409704) (lf 1761491) (lf 3162371)) (node (lf 101715631349909) (lf 1116994424494424216) (lf 16980353181) (lf 3522869)) (node (lf 15100813465) (lf 125907571875973) (lf 1612349146651181094) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148a4bbc40f0a45 0x1f8a4bcc4130b12 0xd024bdc73d1042 0x8de0988237074a) (w 0x6a4bec31306b9 0x1fba4bfc081011a 0x260640587ef9056 0x1ce438c87c90a51)) (q (w 0x14b24c2c1791307 0x20d43e449878b4e 0x1e024c5c7b11313 0x263e39c898d906a) (w 0x264618481750692 0x1f844c9c82b1051 0x16d44cbc6c3132b 0x266e17580c49333))) (q (q (w 0x1baa4cec69d0c25 0x262439c499f8d2e 0x11d24d1c5251343 0x14924d2c59d0b26) (w 0x48c00d49a78d22 0x26a62898515007a 0x1b4c4d5c6970a29 0x26be1848348935b)) (q (w 0x14ba4d8c6b50da5 0x54c00d49b382ae 0x106429949b5829a 0xff428b49b78b2a) (w 0x202a4ddc1371373 0x19f436189bd9326 0x27060888328937f 0xc640d149c38d22)))) (q (q (q (w 0x1bd44d849c58636 0x272647b88f9138f 0x62a4e5c3730d55 0x17542fe49cd83fe) (w 0x1d3e415874e939f 0x4bc28a49d18fc2 0x1de4410875093a7 0x1e62192c325035a)) (q (w 0x20943df47519056 0x275e35a86d693ab 0x1a4a4ecc8350fbd 0x237a40bc719102e) (w 0x1a924edc37106ea 0x20843bc49dd8dea 0x27862d5852e93bf 0x279647589e389fe))) (q (q (w 0x279e3fe88110f9d 0xd824f4c98d0ee9 0x18b435649eb8792 0x27be1e4835c93db) (w 0x1f224f8c62b0bdd 0x27ce29189d993b2 0x1e7c4fac7e90fcd 0x1dda4fcc5b913ef)) (q (w 0x27d42db49fb8ea2 0x150c1c3819493fb 0x1c443bb832a870f 0x27fe20f85308a87) (w 0x1f82500c5990a5d 0xfd42894a039056 0x23241bb88f6940b 0x1ad436a49db93b6))))) (q (q (q (q (w 0x282618989ee940f 0x16ac505c4210a65 0x27b61b989ec941b 0x209a507c6f713ad) (w 0x26343cb4a11906a 0x22441bb88789427 0x285e11582a4942b 0x146a50cc12f10f5)) (q (w 0x7dc0f64a1b87ea 0x287e18583bc943b 0x2022510c12f1191 0x1aaa511c7f9106a) (w 0x4bc47b4a258c5a 0x28a638a8752944f 0x16e2515c9810d09 0x1f743e24a2d8fbe))) (q (q (w 0x28be14884630ede 0xcea518c6a91279 0x6a519c125062e 0x108400d4a35824a) (w 0xa443878770946f 0x28e627f85148ee3 0x1b5a51dc25306c1 0x1ae41524a3d8752)) (q (w 0x26ce2d589b2947f 0x145250cc1291431 0x15f423a4a418afe 0xc4c19d4a438ada) (w 0x1164245845a948b 0x292615a82a4948f 0x6a525c82b0eed 0x2432495c8c31256)))) (q (q (q (w 0x1df2526c36b06ee 0x10842984a4f8fd2 0x294e091851a94a3 0xf521e0c3c10549) (w 0x1bd43534a5593f6 0x28de1f18a3694af 0x296610b8219050d 0x1fe252dc2050309)) (q (w 0x297e3f68a5d906a 0x1542530c69f06bd 0x28a40d44a638d6e 0xa42532c32f0efa) (w 0x15cc507476f8ede 0x7fc2cf85ce94cf 0x23541bb895694d3 0x29b62bc8a3c94d7))) (q (q (w 0x29be2a2849308e9 0x676284819d0aa1 0x29c60ad81510035 0x55c45689171369) (w 0x29ce2af81ac936b 0x86410d835f113d 0x109420d893094eb 0xc7c1c986f294ef)) (q (w 0x29ee50983ce94f3 0xdcc13082e10de5 0x152435080fd14f2 0x145428b849308ea) (w 0x29e61ab893b0432 0x29f638c87810695 0x23a418483290eea 0x41c079801b026e)))))) (q (q (q (q (q (w 0x4ec1ab88ff14f2 0x13fc12082190a5e 0x277c4164a798d56 0x157c363832913bf) (w 0x290c4d44a7f8222 0x2a06410882c9487 0xcbc541c9df0d8d 0x28d609b8a34950b)) (q (w 0xf8c21785ab14f1 0x1834307860900c2 0x2a1e32486c894f3 0xecc22e8031067d) (w 0xfd428d857b091a 0x140428184750036 0x15243504a898d3e 0x6c23a83171517))) (q (q (w 0x145c28a83fd07ea 0x146a544ca351512 0x6c2be83f50266 0x290c280850308ea) (w 0x2a3e2be8a1a951b 0x146a548c50108ea 0x25fc1fa845d091a 0x25fe280850308ea)) (q (w 0x1514549c5490de5 0x145c28a83f508ea 0x6a4bfc3e312fe 0x25fc54ac12d023e) (w 0x27ec194497f87c6 0x2a660498184952f 0x290c20185490b05 0x14ba54dc5170a2a)))) (q (q (q (w 0x29bc28a4a9d89fe 0x2a5654a8a6f8a2e 0x29c254fc4ff0a5e 0x29c627f817d1536) (w 0x2a8642e836910bd 0x2a841b7837511c5 0x2a8e3cb83ce9543 0x21aa552ca7b068d)) (q (w 0x2a9e32386490be2 0x1bcc0b08a9b0035 0xedc2c281070a5e 0x1de41e785b70652) (w 0x1c4438987990fc2 0x2a9c3648829105a 0x1bd443a855f09b2 0x215442f885d0612))) (q (q (w 0x290c12a837304d6 0x16bc438886510b6 0x2aa635584ff0432 0xf3c3a8c7511051) (w 0xc9a556c6c91557 0x12543314aaf93be 0x86420d897e9563 0x25fe307860900c2)) (q (w 0x41c559ca9707a9 0xfec2f94ab585f2 0x2ae635f86a0956f 0x123441b8ab50a35) (w 0x2ad61fa845d09d2 0x2a2452181351521 0x2a261308293053a 0x2ad2548ca83064d))))) (q (q (q (q (w 0x2174184885b04e2 0xdcc1b48a88956b 0x216a544c6ab0432 0x2ad442f8abb86da) (w 0xedc5524ab58d56 0x21c45378aa58de6 0x2af628086a1060e 0xe4c28985450de5)) (q (w 0x3dc00d831f07fa 0x1a841a8885f157a 0x2ad423a85010d76 0xf8c20d86ab1512) (w 0x182403082410432 0x2ad6438860d0c1e 0x1e041a383b70de5 0x1b2410f8aa6957b))) (q (q (w 0x1c643ba8827064e 0x1bd443a855f157a 0x2aec42f83090d4a 0x7d2553c6ab0482) (w 0xca4184885f06a6 0x1c4c07980f50ef2 0xf4083882d0036 0x157c28985150d8e)) (q (w 0x1abc4ee88750b06 0x12ec25b8aa70d2e 0xf8c28e842f08de 0x1aac03082190b5e) (w 0x3cc00d4aa7834a 0x144c28a852f007a 0x2aee27f85490a9a 0x2a9c43384251551)))) (q (q (q (w 0x1834307806107c6 0x217430486a5156a 0x1194554842e954f 0x183c03083e3154e) (w 0x18243528ab50c1a 0x2aa626c85ba954f 0x1b1c41487110fc2 0x154c2bf88750d5e)) (q (w 0x8641f186971352 0x215455a886500c2 0x13fc5214abd954e 0x18410c83e3085e) (w 0x2afe1bc86aa9487 0x2a92560c3e90875 0x216c12a885f0612 0x215455e8a43096e))) (q (q (w 0x183c120885d154e 0x1f32552cab510e2 0xdcc42d47cd9042 0x2a9630486ab154a) (w 0x1f8c553c8210f69 0x2af62dc8443156b 0x1e12561c6b50dd5 0x207c38247859042)) (q (w 0x198a562c0070ed6 0x2b1e2f785f30582 0x198c15d82c10515 0xe841d382a49593) (w 0x2b2e32386c48743 0x1bca4cbc9970b65 0x26543634acd8d32 0xcf2568c5bb159f))))))) (q (q (q (q (q (q (w 0x10145634a17942e 0x2b560af801a95a7 0x178256bc309064d 0xc4c19e4ad98d0e) (w 0x66c2b7855095b7 0x2b7e32b85ee95bb 0xa92570c309068d 0x1c321d1c3a30756)) (q (w 0xc5c082470d8e1e 0x17cc15d8ab08e1f 0xdcc11985f10516 0x2b8e35d86a09563) (w 0xcec1df82bd0549 0xefe189897d067a 0x209a572c7e10b69 0x1fa43e84ae79312))) (q (q (w 0xa92574c7890fa3 0x280c3bb4aeb8632 0x2bb626c85b89407 0x1b1a577c9950b75) (w 0x27dc1e74af1904e 0x16d257ac5b515e7 0x280c19449f393e6 0x2bde32489049407)) (q (w 0xf3a555caab0d8d 0x2be619489fb93f6 0x16d257dcacf0b69 0x7e40734afd93b2) (w 0x2c0630486a495ff 0x2c0e16c826f04c1 0x1b12582c6bd0549 0x2c261ea8b078ea2)))) (q (q (q (w 0x14a4574cae90695 0x1b12585c1450612 0x1fa43dc4b0d8c9e 0x2c4638b8742961f) (w 0x1a589c4df0b71 0x5ea58ac7070e0a 0x6640f74b178e76 0x2c6e32489349633)) (q (w 0x1e2a58ec3130671 0x944152478b8e2e 0x2c8626c8442963f 0xa423bfc7170efd) (w 0xda456d4ac5958a 0x2c9655a85ba9647 0xa42593c4d90875 0x1a1c2ef476b8ed6))) (q (q (w 0x2cae3e084629653 0x2cb61d2839f0549 0x2ab2597c7510d91 0x257c37983b70c92) (w 0x1a641c88a16955b 0x20444074a178c8a 0x1a14598c7e5101f 0x16143794b338b76)) (q (w 0x2c945904b35876e 0x10ea59bc4d91643 0x1bd44b14b39956a 0x2cf60cd85509677) (w 0x5ea59fc6bb0b4a 0x20ac39d4b4180ca 0x1fbc3d94b438eee 0x1a1438b8814968b))))) (q (q (q (q (w 0xec19d47178f42 0x2660188098968f 0x1eda5a4c2bd0675 0x2d2e39f87b79022) (w 0x211a080c101063d 0x20f25a6c4d909be 0x2c725a7c1f303f2 0x1e6c1e94b5186d2)) (q (w 0x2d56039883c96a7 0x5ec5abc97b0b75 0x2d6e1b4897c96b3 0x5e25aec6590be1) (w 0x1bfc0034b5f931e 0x1e641ea46ff8e02 0x3fe07f86a08e03 0xc24574cae90a4d))) (q (q (w 0x19145824b61828a 0x1aec2d286f2960b 0x1c442c28ae496c7 0x2d96410873c95cb) (w 0x2da60ba8b678f36 0x4ec5b5c10702e9 0x2dbe35a86ec96db 0x5ea581c2191605)) (q (w 0x2dce0898b7180e2 0x14525bac06502f1 0x16ec0838b778aa6 0x2de639c87df02ea) (w 0x2dee26c8b390b71 0xca25bec4c308b9 0x16e25bfc7110eee 0x280e18484d91406)))) (q (q (q (w 0x1bd45804b818222 0xf8c20d8a889707 0x2a26306860900c2 0x20f25c2c6091395) (w 0x1ce40bc807315fe 0x2bfe0a287c90e32 0xd2a5c3c6090d55 0x2e2e2938b898d22)) (q (w 0x26438c8aff0f02 0x145419f8b790b06 0x1bcc34b869909b2 0x119423784af096e) (w 0xf8c469842f028a 0x2bfe46885af0812 0x145c2498a9308e9 0x109427f8a6f0a2a))) (q (q (w 0x29be46e860f07c6 0x14540df81b903e1 0x12dc1d986f30d2e 0xb84537842f15fe) (w 0x232c149829d05c6 0x2e1c1b482611606 0x183c12088dd1512 0x8640308a35154a)) (q (w 0x29be5c18b8507c6 0x149a544c4050be5 0x1f245c54a938d22 0x2d9c0bc4aff8f02) (w 0x51457f4b8b87aa 0x2e3e1e486f2971b 0x2b825c8c11302f5 0x16142974b9394f6)))))) (q (q (q (q (q (w 0x2a342174b958276 0x2a36030821907c6 0x65c0e44b979292 0x7cc0fc88409733) (w 0xf3c1ea83b705f2 0x1f9c09d87150f3e 0x2c225cdc5b90a52 0x210456982f915ee)) (q (w 0x1abc0cb81f90036 0x243c37981f503e6 0x2dcc0034b9d9216 0x118c3e087070e0a) (w 0x1cf43f385bb0ab6 0x1e6c3cf87130e2a 0x50c5ce83b7079e 0x227447d813b027e))) (q (q (w 0x1c1626c890f1212 0x7e405382fd01d1 0x5e403280731082 0xa943cd87130e7a) (w 0x242c1db83c3079e 0x1cc17c8b8a8e0f 0x3ec0f881f91082 0x1c143838b9d02da)) (q (w 0x10241f18b9b0b0e 0x392382c4d91202 0x210458281f9014e 0xedc17782f90de6) (w 0x1c643cb83cf07aa 0x1b1a382c7050f92 0x20a4383c3290d16 0x1f8439ec7110eee)))) (q (q (q (w 0x1f262af87c18b76 0x944382887d0222 0x12dc47f84d91196 0x12ec25784250836) (w 0x18410c84650942 0x243c306860f0c12 0xc1c1db8af88e0b 0x140435d86a10de6)) (q (w 0xedc3cc83ce96e7 0x1abc3bb86f30e22 0x2e6e0888a7f0652 0x130c04d80e31081) (w 0x29cc03280c905de 0x1d4c0bd83d50b76 0x1c5439d87990fc2 0x157c41488310e22))) (q (q (w 0x2e6c5728776973b 0x2b962af81110652 0x65439188230e89 0xbdc2698541013a) (w 0xcbc53981ab0046 0x5ec1ea85bb0b6a 0x1f843bc8753018e 0xb8c062873b0f32)) (q (w 0x2e7438887130e2a 0x1b1c414882d1062 0x2b94345830d0616 0x290a062c1110abe) (w 0x21f42a0ca8d083e 0x243c4858705018a 0x2e0c552860f00c2 0x48c2038516818b))))) (q (q (q (q (w 0x9ac18f85f10016 0x10bc27f86ab0d42 0x1c16030821907c6 0x17c44d485531559) (w 0x2c2c13584f90b0a 0x107c5cb86ab16c2 0x18fc32282610e0a 0x150414f82a308d6)) (q (w 0x90410c840907c6 0x1834307860900c2 0x2e3426c8a768e0b 0x1c6438887e10b76) (w 0x102436388271052 0x1c4c2a989a88e27 0xedc37986970d5e 0x90410c83e31726))) (q (q (w 0x12dc552860f00c2 0x2a940628a6f0e0a 0x2bfc38c8b788e0b 0x2d840a284d909f2) (w 0x109420d88851106 0x1c4e55282410812 0x209c5bc85b10d8d 0x13e43448aff0e32)) (q (w 0x10245b08b0b028a 0x2de45ca85b88e2b 0x2782391c4ff0fbe 0x126428947458276) (w 0xec405784030592 0x1af4582801b08ea 0x14bc37981610d76 0x1d141a683b70b56)))) (q (q (q (w 0x9ac39187190f02 0x1364581837904a2 0x107c27f88830d56 0x223c3898715110a) (w 0x184120821907c6 0x29bc5c1860f0c12 0x2b943828aa5018a 0x2a9406283090c1e)) (q (w 0x1d0452783288e0b 0x14bc09d834a8e27 0x1c642c287810e2b 0x136444987231702) (w 0x109427f893f0a82 0x2a941848241083e 0x2de2391cb8312e6 0x150420d893f09b2))) (q (q (w 0x1c643ba89c31126 0x2d840a284f915fe 0x1c144b98723129a 0x2e0c55282410812) (w 0x27642dc40c5818a 0x5e238cc5290e0b 0x101428d47239696 0x9545c188e08ea7)) (q (w 0x157c43c4779818a 0x1914357854115f6 0xd4429786a10b0a 0x109427f86ab06ae) (w 0x31412a860d0c12 0x1c4458b43518ef2 0x1b1c22e882900ca 0x145c2a9848d020e)))))))) (q (q (q (q (q (q (q (w 0x1abc34b83f50a26 0x1e0435d84748f03 0x191403083e3085e 0x6c07a81f48f03) (w 0x8641f18515007a 0x3245a749a980c2 0x1f840bd83d50b76 0x20a4388873b0f32)) (q (w 0x16bc2a985830d8e 0x27844d4851293c3 0x26a6355835706a6 0x1b8634c86e106b9) (w 0x1b7c35786971351 0x1e0425d846f08ca 0x31412a877906a2 0x26a63048aa51706))) (q (q (w 0x2b524f0c43b11a1 0x235a521c3e3080a 0x1a5c28c8a430c92 0x1abc36386c50aa6) (w 0x293e26c88d09487 0x16ea4f0c3e913c2 0x278428c8553149e 0x20a438887b30fc2)) (q (w 0x1c4634b84091486 0x160c0fa81b103e5 0x1c4437083530a2a 0x12ec20d89a9020e) (w 0x1b7c3c0846508de 0x18410c85af0d2e 0x31412a8b830c12 0x2e3c1a88779154a)))) (q (q (q (w 0x6c606284b70c1e 0xd4e281831b0d41 0x48c36fc1970209 0x29bc0d888c88dc3) (w 0x1c461e186f28363 0x3840538b05054a 0x16ec2af887b03f2 0x194039883f09b2)) (q (w 0x20d439c87df02f2 0x23a4471814515fe 0x94406288eb11f2 0x86412081b104aa) (w 0x2e0c552860f0812 0x12bc25b847114de 0x2c0420d84250976 0x6c0838a9a8363))) (q (q (w 0x4ec0b086f302ea 0xf3c1db89e50b56 0x1fa43d1879f0e86 0x13642dd87e70fd6) (w 0x13fc28e85af0432 0x21ec47c855f11ea 0x29e41a888f50a82 0x2a9430783e3085e)) (q (w 0x1840d88a6f1706 0xfec54388ee86a3 0x16ec03284c308ba 0x209c39c87df02f2) (w 0x2bfc43d88350abe 0x23e447a81450a82 0x90406288e311d6 0x29bc5c18aa50812))))) (q (q (q (q (w 0x18241a8841f0362 0xdb453788c8818b 0x1d0e30486ab018a 0x1c1e418877d0e0d) (w 0x11741fa8b7308e9 0x16d403284c30b0a 0x1d043f3817b0b76 0x4442af87070fd2)) (q (w 0x2a94307860d07c6 0x1d0c30483510362 0x3141b6854110f2 0x237430486ab0362) (w 0x182435580c506da 0x3143bc88f8818b 0x1c12062cb8314de 0x21407041b189b2))) (q (q (w 0x1c161b786aa86a3 0x39c06f849109dd 0x1de61bb86aa8e87 0x7223c0c5031481) (w 0xddc47047e78336 0x2e0c30480c50d56 0x26a607a81ec9053 0x1b0a4f0c9fb064d)) (q (w 0x109454f49fb8c92 0xe643504a4387c6 0x27642d9439b8736 0x118c4ea87d894df) (w 0xe3c1d749d58b1a 0xebe35e8710871f 0x1452388c2f907a1 0x29de0fb817f0b06)))) (q (q (q (w 0x145441a855315e1 0x5f609d817d15fe 0x10bc2328a7703e5 0x1abc35d897f02fa) (w 0xb8c17086f30d2e 0x9041bb8261053e 0x1841f184090432 0x1b0406285af0c1e)) (q (w 0x182435583431052 0xdbc1bb88ca82fb 0x5f6062817d170e 0x5f4355837711a5) (w 0x25fa0bec0c50c12 0xdbc1bb8261053e 0x12dc21786e70432 0x31403083e302fa))) (q (q (w 0x1bca0bec6090d56 0xb845218a9514e2 0xdbc1bb8261053e 0xf8c10c86ab09fe) (w 0x16bc307860900c2 0x109406288290d82 0xdd435540c582fa 0xa7e15e83b282fb)) (q (w 0xb8e1d882970769 0x31630480c50d49 0x191c32485f1129d 0x2bfc41a88270d8a) (w 0x21a44818941028a 0xed64f483288763 0x20a61e98a130699 0x2a724bfc5990b91)))))) (q (q (q (q (q (w 0x12542f849e98b32 0x146a521c5f31427 0x1a1c2a985df07d2 0x28261b48a0894e3) (w 0x25540888541110d 0x2da41ea4541818a 0x29e627f851694ef 0x1824535ca6b0d55)) (q (w 0x2a360628b010df2 0xc9c344821f0761 0x1dd4476830916c2 0x21a40a28aff106a) (w 0x2a345c289031282 0x183430484090482 0x235412a86f512b2 0xec60628b010df2))) (q (q (w 0x2c0437c8b8511a9 0x1d140ba460d818a 0x1ddc415873b09fe 0x23b418485410652) (w 0x235412a89030c1a 0x2c0437c83b1084a 0x29ac43443b1818a 0x1be406286090762)) (q (w 0x5541ae43b19602 0x1a3c2f0454186de 0x183634685fc8c13 0x137422147458a4e) (w 0x30e06181f08eef 0x1852535c0bb01cd 0x2a5630d8a8d8bae 0xa9254dc0a7039d)))) (q (q (q (w 0x2a043f84a9f8cde 0x2a962ca852c9503 0x2ab61898b4716a1 0x2b56282858f0a59) (w 0x14c2572c5070a61 0x14040d14af189fe 0x2c062cf86ee95ff 0x17fc3628a110ff1)) (q (w 0x1aaa3fcc5d50c92 0x1841af4a118c4e 0x2d142204b0380be 0x2c5e15f81ce9617) (w 0x28d25a3c68d0c01 0x175c3094a3587c6 0x2d3e31086aa9697 0xcf2406c8211019))) (q (q (w 0x2da6095818d0062 0xcf252fca5f0bc1 0x139c2e84b73825e 0x1fc25c0c57716f3) (w 0x23d44d247f19042 0x20443fe482191ce 0x269632486c48ffb 0x1fca5c1c6650dd5)) (q (w 0xbc0c347f39022 0xcc28b4b858316 0x2e36019851a970f 0xa7a5cac61b0d55) (w 0xa7e19e833b0716 0x1ed25cbc12f0675 0x102430a47b5901a 0x96c1ad480d8482))))) (q (q (q (q (w 0x2e7627c85269737 0xe725cfcb470a4d 0x15cc36d439d8332 0x292616d8a489743) (w 0x110a5d1c0570c29 0x145a3dcc7e90f72 0x1a543764ba5825e 0x1a7419c4ba78c32)) (q (w 0x2eae26e84449753 0x2e925d6c69d0679 0x1c340034baf89fe 0x2ec62c785328e1b) (w 0x7ca5d9c5970a65 0x2dc0734bb58176 0x2ee61e383c0976f 0xcf25ddc29d0765))) (q (q (w 0xb941ad4bbd8476 0x2efe35a83c70dda 0xc4c4be82e106bd 0x2f062ea85fe92fb) (w 0xcf25e1c42308b5 0x19943794b499692 0x1e8c3d04bc5876e 0x1a125e3c3d10f43)) (q (w 0x17543004bc989ba 0xad417f4bcb881e 0xefe4be83be979b 0xe825e7c0bd0981) (w 0x1a825dfc313177e 0x1741ad4bd181f2 0x2f562b9851497a7 0xf425ebc61912d1)))) (q (q (q (w 0x61a1e8c649165e 0x17a43694bd982aa 0xd241db86ee97b7 0x27ba5eec68b0d5e) (w 0x1bba5efc31302aa 0x2f8658282a50786 0x9924cdc4bf1335 0x86c18f42658432)) (q (w 0x10ce1f18432863f 0x10b2339c6410ce5 0xf8c218442d87c6 0x17661f385d88863) (w 0x101a217c3e3085d 0x864130440787c2 0x99e10c826684c3 0x197a131c21904c5))) (q (q (w 0x18fc330465f8c7e 0x198e31f86628cc3 0x8f211fc217047d 0xe64080423d842e) (w 0xd9e1b38bde8203 0x9221ccc2171491 0x84412542498422 0xfce1ec83f28497)) (q (w 0x105a1f8c3d907e1 0x83c112441787b6 0xfbe1ec83ee844b 0x89a335c63b0cd5) (w 0x83c1144227841e 0x28360b38a0c8453 0x2892524c3691559 0x1bec3544aad86da))))))) (q (q (q (q (q (q (w 0x2b2631f8ac897bf 0x287a55dc4731575 0x1c2c0034a1f8612 0x1c0e38180068e17) (w 0x3c2003c709000d 0x1cb407847098e56 0x1cae3b3829081e3 0xa42396c7690521)) (q (w 0x1dcc15942918eda 0xe263c683888567 0x118a3b3c7bd08c5 0x1f0c23147698f7e) (w 0x1dce3e284628edb 0x1a4a231c7c708c5 0x2074349478d9032 0x1a4e40d86928f7b))) (q (q (w 0x1c221c4c8350711 0x20ac15947099056 0x1e36415878c8567 0x1d02394c8110e51) (w 0x1fa407847418fd2 0x1d563d1875481e3 0x1d9a395c8230e55 0x209438147679046)) (q (w 0x1cb6412872c8e07 0x1cc23b4c8250ed1 0x207c3ac4731903e 0x1d8640f87608eb3) (w 0x1eaa3d1c81f0f49 0x201400347a5903e 0xa464028290800f 0x1c7a3b6c8050ed9)))) (q (q (q (w 0x1f74392471f8fba 0x1c9e3ee87268e4b 0x1e9a3a5c7dd0e95 0x1f743d647a78fba) (w 0x1eb63ee87da8f57 0x1dca385c7dd0e15 0x1e543c947738fba 0x1d763ca875c8f27)) (q (w 0x1d923a6c7950e99 0x1e5439047658f2a 0x1cd63ca87348e43 0x6a236c46d0035) (w 0xf8400d43e587ca 0x1e56450801a87c3 0x6a3dfc9270035 0xf8c00d43d787ae))) (q (q (w 0xf9e1f3801a87c7 0x6a233c4670035 0x233c00d447388e6 0x1f1648f801a8f87) (w 0x6a3e3c9130035 0x245c00d47db925e 0x1fa647e801a8fbb 0x6a402c9230035)) (q (w 0x246c00d481190c6 0x206e473801a9033 0x6a40ec8450035 0x6423a401b9102) (w 0x207e45284748033 0x11d2007c00f08e9 0x22fc40f4015802a 0x176610e85d888eb))))) (q (q (q (q (w 0x1e52080c21b0201 0x22f43df4795841a 0xf5e45183d68f7f 0x1f0a1f3c21d07cd) (w 0x22d43e247c3912e 0x1f1e45487c68f8b 0x1f723edc8c70fb5 0x227c3f447dd915a)) (q (w 0x201645c88048fd3 0x2062408c8591021 0x226c40d48199162 0x207641d881c9037) (w 0x2ac200dc8770035 0xc2c562481f8c52 0x644954823861a 0x20964b7800f002a))) (q (q (w 0x20ae0ac814f07c1 0x1b5a41ac2550c29 0x2116330883b858a 0x145428d84950d2e) (w 0x22062b98863935a 0x1af45a483b30675 0xc5c19e48a18d32 0x2ee41ae48a58466)) (q (w 0x13e41f48516917f 0x1f0a467c5270876 0x2f22473c11f025a 0x23c247ec2f90c92) (w 0x2c52489c8e9081e 0x149429484fd0822 0x246e118833c922f 0xf82422c8450da5)))) (q (q (q (w 0x1254422491f8a06 0x26c435a89238a26 0x29c44d249278ae6 0x202c3f789930d92) (w 0x1f0a497c8fd0c92 0xc9a538c159029e 0xb9c06f4a5594aa 0x13642224ab185b6)) (q (w 0x2c965928444958b 0x1b6c36b82bb147d 0x2f2635a86ee947f 0x118a5f1c13d1629) (w 0x19f25f2c4c909a6 0xc541ce4be78c96 0x19942c286ea97d3 0x18e431d867e97d7))) (q (q (w 0x168c2828adc97db 0x2c4440a4add8d6e 0x141c0b0810497df 0x2fc60908197062e) (w 0x52e0a580070e6d 0x4f439bc3110691 0x2fd62d58bc897e7 0x20925fbc4990cc1)) (q (w 0x1a441a44bf98b42 0x2ff635c86d697f7 0x1cca5ffc0b703e5 0x125c0594733800e) (w 0x300e09a85149803 0x16ac2964c058afe 0x30263d083d4980f 0x302e092813707ad)))))) (q (q (q (q (q (w 0x1b5a606c41d08a9 0x10644c34c0f8932 0x304e2bd8a049823 0x14b407a8137146d) (w 0x15ac2d085510a2a 0x230c6088c13104a 0x111260ac6b509fe 0x4dc28a4c178f6a)) (q (w 0x2fe62d48bf89833 0x13fc60981690a5e 0x3076084870a9837 0x307e050808901d1) (w 0x2ffa5dbc07d176d 0x29c06f4bff82ce 0x308e26985ba9843 0x309631c863b0cf9))) (q (q (w 0x83c10a85e11165 0x2f8e0a08be2984f 0x13fc10882130e29 0x282e0b38a0a8e2b) (w 0x24b4614c6490bbd 0x30ae1ec83df123a 0x18e431e86c512e1 0x30be31e86c2985b)) (q (w 0x16ea601c4ff1805 0x59c5284c318cf6 0x30ce2d4853294a3 0x117261ac6b30d8d) (w 0x2edc4954c3787fa 0x59c4954c39983e 0x41c0bd4c3b82c2 0x30fe20f852c987b)))) (q (q (q (w 0xac1f7870d0f51 0xf245e44c4187b2 0x31160b48a9c9887 0x86432082e50741) (w 0x30be31c8c2e988f 0x180208cc7330231 0xb2c5e04733809e 0x12b42fe4c49859e)) (q (w 0x1cce02687329897 0x177a23cc47907dd 0x4242b24c4d8baa 0x2cac3b68b150fae) (w 0x314629c89d4989f 0x1462629c5ab0de5 0xedc1e74c5589fe 0x1ad432386d298af))) (q (q (w 0x316e32a86c498b3 0x110a62ecb290d89 0xfc1f04c5f898a 0x195456c8c5a98c3) (w 0x6400a87c498b7 0xab43644c63801e 0x319e37e86ee98cb 0x3112634c4ff13fd)) (q (w 0x4d428c4c458b56 0x85c6304c6b89fe 0x31b635786f298c3 0x31be28b84930b05) (w 0xf8a04fc09f0195 0x543ee40cb8032 0x31c64a48019001e 0x31ce2dc8ab50889))))) (q (q (q (q (w 0xef261cc1f91871 0x30243f54c758f22 0x1a543794c778b76 0x10840b5853098f3) (w 0x2c4461e8c5498f7 0x16e463987eb07d2 0x2d943cd83ce987b 0x2d9e5b3817a98e7)) (q (w 0x31f62c0856f1049 0x16ea63fcb1102f1 0x1edc2224c8193ea 0x1a5c2894c838e7e) (w 0x321e2bd8824990b 0x177a5afcb5f0699 0x13fc61f4c899502 0x145c2498406987f))) (q (q (w 0x2c0928c8b8a2a 0x323e0fc80e0991b 0xda458e8a49047d 0x324e00a8c609923) (w 0x101a64ac55f15f5 0x145c2498c97801e 0x1e2c4004c998a2a 0x32762af8aaa9937)) (q (w 0x1632583cb07079d 0x27dc2da458d8a72 0x281e37a8a06993f 0x13ba650c6490d09) (w 0x13542dd4ca3895e 0x329e2af85b4994b 0xce2654c6450dd5 0x32a2655c21b042e)))) (q (q (q (w 0x1a6419e4ca98c82 0x5ec4bd85b8995b 0x32c62158530995f 0x4dc00d4cb382ce) (w 0x1fbc2ef4cb5826a 0x106421080ca996f 0x1e5c4c683488197 0x32ee1e7868b1973)) (q (w 0x1b8c30b4cbd993a 0x26ea65fc41f187e 0xfe422e4cc189fe 0x1b0a662c4e91987) (w 0x2cbc1ea4cc78d62 0x116a664c64f165f 0x49465a4ccb80fa 0x18441728260996b))) (q (q (w 0x2d945a942618c2a 0x33160448cc496a7 0x333622d8a4709e5 0x145a667c6430bb1) (w 0x108422483e3024a 0x19ca224ccc109fe 0x303c5034cd185d2 0xfe42748454981f)) (q (w 0x141c1f243f98112 0x335605481ce99a7 0x324266bc0bb01c9 0xcea648c369177e) (w 0x37a66cc135165a 0xb045a84cdb816e 0x1ad45df8c910daa 0x5e25a8c3690dea))))))))) (q (q (q (q (q (q (q (q (w 0x11242964c9180d6 0x31241e9444989fe 0x312e2068c4a9893 0x33761f586530bbd) (w 0xd1a66fc495080d 0xd2a670c3bb048a 0x1c2c5f18ce3848e 0x17f2672c76f0ed6)) (q (w 0x2442253c4a70946 0x339e1ed83d90876 0x14b2674c2f507a9 0xec43094ceb8b42) (w 0x10c2677c61119db 0x33ce3038cf18972 0x159c079800f07c5 0x17c28985170ae2))) (q (q (w 0x12dc295842e99eb 0x13842e7452b80be 0x33e64c989a499ef 0x61a67dc6f90d51) (w 0x70c0594cfd823e 0x39c15c80350936 0x54c3e1403581c2 0x161429141c3829a)) (q (w 0x34062b9851a99ff 0x2e92681c5e91089 0x2da65b480330d3e 0x305e26e8c1711f9) (w 0x1baa682c64918b9 0x1545d14d0799e6 0xd7c02a81889747 0x342e2af88e09a13)))) (q (q (q (w 0x32263248c890d91 0x16d44ecc9d90a49 0x343e3448afa9a1b 0x29c2688c0850319) (w 0x137c3424a71810a 0x345604083e49a27 0x345e17c84df1665 0x14c429784b70861)) (q (w 0x7f40a9818a9a33 0x10342fe4d1b80f2 0x2cc42dd4d1d8cce 0x8fa690c6831a3f) (w 0x1b22691c03f0bd6 0x14c0c64a819502 0x1a246864d25830e 0x2fac2fe4d2795f6))) (q (q (w 0x2e9a694c40f12ee 0x2bbc3644ba78a56 0x8fa695c4df15df 0x25da696c33d1692) (w 0x3143094b47968e 0x262429240c58c22 0x186c2eb85ee9a5f 0x57c0b287c29a63)) (q (w 0x4dc09287c29a67 0x34de12f8a949a6b 0x2f4e1898bd316b5 0x1ad437a8bbf0dad) (w 0x34ee20785289a73 0x34f630d85d70189 0x245c09f81430e19 0x17f269fcb2b08c6))))) (q (q (q (q (w 0x30a26a0c52913ce 0x279c3004c298baa 0x351620f84529a87 0x144a6a3c4ff0a25) (w 0x29743a24d4987f6 0xb6413147459312 0x353603987769a97 0x17826a7c1311779)) (q (w 0x7840e34d518baa 0x13ec68641e183b6 0x15546aac5871aa7 0x2aa44ca86c89aaf) (w 0x35662ad864d132b 0xd1a632cc6507a9 0x149a1a3c2110426 0x175c3504d5b828a))) (q (q (w 0x144c01e85149abb 0x18b431184309abf 0xcec18b8c609ac3 0x4440ba4c618682) (w 0x35961b988cc9ac7 0x359e1ec83db164d 0x35a609983fd0a35 0x18426b5c2010b91)) (q (w 0xf526b6c66d0836 0x13fc4d94d6f85ee 0x35c62cd86f09367 0x35ce00c800f07ad) (w 0x18626bac2c10479 0xfec28b4d778cda 0x35ee2cf86f09af3 0x1b626bec41f08b1)))) (q (q (q (w 0x1d641134d7f8afe 0x360e3bf83289b03 0x28926c2c3771199 0x1dfc3fb4d8786ee) (w 0x362e31386a49b13 0x356c4d0c9a102e9 0x12dc2984d8d828a 0x26842934d8f8a5e)) (q (w 0x2a660fe8a989343 0x364640b87750651 0x2f226c9c57b1471 0x18843524d958dea) (w 0x145424985169b2f 0x31be63785149b33 0x90410f82ef0509 0xc245b0832707aa))) (q (q (w 0x366e31688cc96c3 0x2d826cec425130d 0x5e4032877f0f42 0xf746ad87d31622) (w 0xf3a5b0c14507b6 0x18845234d9f9972 0x19942fe4da1883e 0x11063db84409b47)) (q (w 0x1ef26d2c6231199 0x369449047bd8fa2 0x36a630d86a49b4f 0x1a926d5c5710a35) (w 0x186c6154dad8df2 0x1bb433285fd1242 0x1ff41a486af076e 0x1f3c3c587ef0f1a)))))) (q (q (q (q (q (w 0xf741ed87d30f96 0xf6c0a28d5b07be 0x1abc5c14daf87ba 0xf6c52e88170bfa) (w 0x33ea40bc3df07ba 0x1fb4615862906f2 0x36bc48a8597102e 0x218437c88e50612)) (q (w 0x35943544b8391f6 0x36ce10085ce9b63 0x14ba6dac4ff0a59 0x23326dbc52d00be) (w 0x12543304db98c52 0x36f627f8db69b77 0x14cc25885050029 0x17422d8a470a62))) (q (q (w 0x59c29a405580aa 0x370602e85309b7f 0x177c4c0c9810cf9 0x1f2c3f78c2a9b87) (w 0x371e32d823c9b8b 0xc9a6e4c98b1ab5 0x7ec2e54dcb8efe 0x373e3f98c2a9b9b)) (q (w 0xf6c21d8b451855 0x17a43524dd187b2 0x5e2680c9ad1a02 0x33443774dd380e6) (w 0xfec2f74cd18dd6 0xf741ed8d5a9bab 0x37661bb86a89baf 0xdcc4728b6110c1)))) (q (q (q (w 0x2d8631686ab1b0e 0xca26edc3090651 0x13fc6094ddd820e 0x109e21385349bbf) (w 0x378627f81291481 0x153e2a7854b0a29 0x36da6f1c42308b1 0x16645054de58d2e)) (q (w 0x37a61fd851a9bcf 0x35ca6f5c5030a29 0x198a6b9c925002a 0x140c6bc4ded858e) (w 0x37c62eb85f29bdf 0x37ce25884b30de1 0x144c6fac6970da5 0x17426fbc48b091e))) (q (q (w 0x15c437c8df983fe 0x37f62cf85c69bf7 0x37fe49486f90aee 0x165c48a8daf0d49) (w 0x23ec49486f90612 0x1be46ff85710b8e 0x36be4948dfb10c2 0x36bc47286f91b61)) (q (w 0x1a944944daf9252 0x36ce2cf8db29b63 0x2e0c35a85731089 0x359446683770c52) (w 0x24a46d88daf19f6 0x2e0e4948db11b4e 0x1aaa6d3c2c50cc5 0x1be45c14d659aca))))) (q (q (q (q (w 0x14146db4b839252 0x36c608f83d69b5f 0x1a4a6fdc46f19a1 0x37ec35786b71b9e) (w 0xc2435286230c52 0xf7c1ee837311ca 0x233447d89290b26 0x1aaa349c9290d52)) (q (w 0x1be43494dcf8c46 0x205c3d846939252 0x21841848073087e 0xf6c1b9837711ca) (w 0x1aa4311892107b2 0x210c37c843f8d4a 0x138425884e51222 0x24a447d86931ae6))) (q (q (w 0x1a4e4668b830986 0x1e6a40bc48d1bed 0x10fc4664df7954e 0x130c49488fb0b3e) (w 0x13ac42184e71222 0x24a437c8b830d26 0x10fc6b38918887f 0x366c48846938f6e)) (q (w 0xdd435446938d26 0x19942d58ac29707 0x1fbc52e8c2b0bfa 0xf6c67387b30f62) (w 0x366c48884d907be 0x2484314843f1232 0x34a26b3c8cd0c46 0x1fbc52e8c2b0d6a)))) (q (q (q (w 0x245467387b30f62 0x188c31489211ace 0x366c48884d9119a 0xf7c1ee86930f9e) (w 0x1a4e352843f1232 0x1aaa694c80f0d01 0x339a6b3c8611b0a 0x244426c89771316)) (q (w 0x2d84466498b87ba 0x36e46154b6191f6 0x361667387b30fde 0x13646c28dd71acd) (w 0x2d8421f89191222 0x23ee47d86930dea 0x23ec3e787b70875 0xf6c5b0891109b2))) (q (q (w 0x23ee21f891907b2 0x28e46af80f307ad 0x16142a9852f1b6e 0x2ce427f85b91552) (w 0x245448883d907b6 0x2d8621f891911f6 0x144c08385530f81 0x246427f83fb1af2)) (q (w 0x2d8447d8915087e 0x12642d08d728f83 0xcdc60585f71b6e 0xfec6088d790a26) (w 0x1f044724c0b89fe 0x23ec48a86ab1816 0x16846d747c196c2 0xfd40918d7307ae))))))) (q (q (q (q (q (q (w 0x28e42898d5f10fe 0x304457785530abe 0x1f0448e864909fe 0x23ec48a843f1232) (w 0x1f065b08d9b16c2 0x13644888d9b1ac9 0x2d8621f89190f82 0x168435080fd1539)) (q (w 0x35cc2ec83d71576 0xfd41fd83fd0842 0x13fc22e845b1822 0x228c0b78379012a) (w 0x137c42184c3124a 0x23ec48a8d9b0d56 0x24643e084d91222 0x23322eccb61087e))) (q (q (w 0x24442ec88611b0e 0x10fc48c87c109b2 0x116c04a88cc8bb3 0x24446cd85d9083e) (w 0x130c26f84d91086 0x245421f89190f82 0x15430a443f91f6 0x156310841f04c2)) (q (w 0x1a4c21f86f51259 0x17660968db0887f 0x114a21fc43f1251 0x106c22d469387f6) (w 0x210e25884548f83 0x23ee0ad85330102 0x28e255dc4310a59 0xfec6a34b61825e)))) (q (q (q (w 0x3596282852e9817 0xd7a6b3c12d0311 0x35d42f74d738636 0x24a26bac69b0be6) (w 0x366e21f8d8586de 0x24a26d8c11f1bdd 0x34226ebcd9b0d56 0x36e46eb4d0982b2)) (q (w 0xf241b14db99252 0x37ee37a86a89baf 0x10fc6ffc3c906b5 0x144c2a98c889c03) (w 0x18041208e010d3e 0x36943f6892114ba 0xf6c6fd892d1856 0x1aac48e83df07b2))) (q (q (w 0x10fc6c289291b72 0x36962b98512923b 0x15cc700c6f71361 0x38160ff81869c07) (w 0x381e019803d0311 0xf5c2ec85031b31 0x2484310825f080e 0xf7c1ed82410c02)) (q (w 0x29744f5891d087e 0x24a43558c2b0fda 0x1b0448e843f1c0e 0xf7e21f8d851b72) (w 0x24b22ecc3070651 0x24a41b783df1bf6 0x371429343df887e 0x4ec1ee83db0dea))))) (q (q (q (q (w 0x20ac202815d122a 0x1aa448e88a307be 0x5764948d9b087e 0x8f21efc6270e09) (w 0x8cc56d482b857e 0x2b346eb491d86ca 0x18042fe82410cca 0x30ae0448454959b)) (q (w 0x2fa26c2c9a70695 0x10ac6694be98786 0xce2669c5330a5e 0x118a6cdc233062a) (w 0x8f26dcc4850a72 0xb4c1244dc5807e 0x2f3a704c5fd0c02 0x644084bcf89c6))) (q (q (w 0x382e438800f002a 0x1c3e28181250e1d 0x68a4d4c0f31351 0x1bdc5804395872a) (w 0x139c00a4e0d8d2e 0x2ee45b74e0f89c2 0x5144d383489c23 0xa92709c989131a)) (q (w 0x1b4c1628e158716 0xccc18f4e178dae 0x208c1944e1981ee 0x33ae2828cea9047) (w 0xa121cac39503d9 0x386e043822d05fa 0x1daa502c5711409 0xabc3644e1d9b02)))) (q (q (q (w 0xbac25f8672855f 0x292c157832685d7 0x7f40c142af9326 0x83c10983269c3f) (w 0x22ec10683be9c43 0x38961bb88949c47 0x14a2713c2f907a9 0x38a62078bcb13ce)) (q (w 0x388a715ca251129 0x5ec0bc81070276 0x3cc3ca4e2386d2 0x9341d08a490676) (w 0x8345ad8bd306b6 0x38b61b483131176 0xcec07981650f29 0xe8452483690626))) (q (q (w 0x38be10688bb078a 0x1e54667839717a1 0x8ac1298255054a 0xe5e18988bb041a) (w 0xce4717835f112a 0xf141d0833b1492 0xda4189820d1176 0x2f4411c83c097a3)) (q (w 0x8341e283a10672 0xf061b483131176 0x22525e8c1370f29 0x5d21e0c3c11c5a) (w 0x41c09d8c7398e6 0x2f441b48bd3076e 0xda467d4e2d81e6 0x38c61b486a89c5f)))))) (q (q (q (q (q (w 0xd6a719c62d1129 0x22ec106826d1772 0x194711426d912a 0xe643cd828916ca) (w 0xd6c1db838b079e 0x388e1b483131176 0x1e5450b8ccf01fd 0x388c02e824d04aa)) (q (w 0x83444a891d0462 0x2c8c5a4833b04da 0x3fe18983691c5a 0x2d6c5968125053d) (w 0xf04106897d1176 0x2f441b4831301fe 0x2cb414f835f04a6 0x8345ad83c10626))) (q (q (w 0x22ec1b480ff12fa 0x8cc1cb420d912a 0x39c0dd80e284db 0xd7c13688948377) (w 0x83419d8a490672 0x2d6c1b4897d0626 0x103c30040ff81fe 0x215a106c2150422)) (q (w 0x246a07fc0ff06ce 0x3fc460426d826e 0x9341e2836081ff 0xd94189826c853f) (w 0xd9e12d8b4a8673 0xd2a1cbc69f0679 0x18a435643c1828a 0x22ee1b986a88d5b)))) (q (q (q (w 0x225248dc23916b9 0x13fc6bc48bb9176 0xd1c1db8bf492fb 0x8441a581451156) (w 0x22ec4604a178426 0x22ec37a88c09177 0x29261b988949177 0x26025a5c009080d)) (q (w 0x192445385e109b2 0x85410788b31c56 0x260652488bb118a 0x26045e8c6290d55) (w 0x14d24c0c8951492 0x1aaa5fac6f30d2e 0x16ac6364e239492 0x20bc1a383b70d8a))) (q (q (w 0x17843fb87f30f16 0x83c31488b30c92 0x231407f889d042a 0x388c4c086651176) (w 0x292467d88af112a 0x192452f820c81ff 0x18a431188b3116e 0x83c71988a7112a)) (q (w 0x22ac45d88c5042a 0x22541b986ab01fe 0x8362af85ba81ff 0x16ea07fc0ff1181) (w 0x1924613421589b6 0x12e421743479166 0x38824c0c6131177 0x292607f88991496))))) (q (q (q (q (w 0x226252fc629068d 0x1462613c0ff1c42 0xdb444a4c6d87f6 0xf0444e4e239182) (w 0x1e0c10982111c46 0x389446043c19492 0x11721e0c3c110ae 0x123c2f74e23891e)) (q (w 0xf061e086aa9c57 0x1982716c36d0d55 0x2f7a719c49d058e 0x1bec3524e3586de) (w 0x1e0c52583269c6f 0x2f2c6e588009c73 0x188c45388b3116e 0x84c108862d0c52))) (q (q (w 0xf0407f8899041e 0xbec5354211912a 0x22ce04b81848783 0x159245bc4b10ba1) (w 0xc641ce4dcb88f6 0x38f626185b89c77 0x1c52108c2111181 0xcbc3ba898d0b56)) (q (w 0x22641078d79020e 0x38b444e84ff01fe 0x229c44a82111156 0x154c6af87948e2b) (w 0x36f42978aa902c2 0x1fcc1a385ab0e2a 0x292471087e10ef6 0x1bd437c88c5115e)))) (q (q (q (w 0x13fc07f88990d4a 0x297a108c2111156 0x23141a3cc271b12 0x38e450b47158dea) (w 0xdb444e8347118a 0x83c10987150d52 0x3fc44c88950422 0x83e37a8dd881ff)) (q (w 0x84644a80ff10ae 0x1dec3f98a5f1129 0x84610888c5184e 0x215c1088e250d55) (w 0x218207fc8c101fe 0x12746f6415d82ba 0x84e1b48bd28423 0x36e21a3c4ff1b1d))) (q (q (w 0x1ad445047158c72 0x215e35a8c0e8f2b 0x34e2430c6f7124d 0xaa462d489586d2) (w 0x227617b8cc89133 0xc0e18182930609 0xc1627b846509e9 0x215a27ac5031919)) (q (w 0x25442844f78dea 0x20c495485791be 0x3cc57248a191be 0x3fc0878c1c914f) (w 0x22be00c8c929157 0x15fc09a89ab1479 0x231624e86609183 0x249e59587a307dd)))))))) (q (q (q (q (q (q (q (w 0x2b0a50bc2230655 0xdb43534a3d8dee 0x297e24a86da9493 0x2b964c689891b09) (w 0x103c27e813f0a4d 0xfc2f5840697a7 0x30763248aee981f 0x103c2fe4c2789b2)) (q (w 0x318a646c5d518b7 0x1ad43504c6392be 0x332602382489927 0xa1a69cc13f0a49) (w 0x162a6c2c07f04a6 0x149a6dcc7690fb2 0x372421d4ded881e 0x146c28a83e909f2))) (q (q (w 0x233e55388ce9b93 0x1a341f5864b0bbd 0x7d40fb81a29c43 0xc441a54e2583e6) (w 0x4ac6884e39828e 0x16b42d288249a23 0x10b621680629c7f 0x1bca720c6dd0d41)) (q (w 0x2b644d24e438cde 0x2a065408d5095b3 0x2a7a722c66505d9 0x172a30cc6190c82) (w 0x1bd456148b7916e 0xb2c1698682953f 0x30e1e580c28597 0x3852169ccb90799)))) (q (q (q (w 0x71c0e482e70586 0x13d2161c1ef143a 0x14ca173c125114a 0x30aa452c05300ae) (w 0x1ebc20b4a1d87fa 0x30ae37b8c428f5f 0x16d265cc69b0a31 0x1bfa70ac5b908f6)) (q (w 0x3fc00346ff81fe 0x1c0e07f8702800f 0x2c52386c0ff0e19 0x3fc3854b1581fe) (w 0x1dbe07f876e8e17 0x1daa3b8c0ff0ee1 0x3fc395476b81fe 0x1cb607f872c8e57))) (q (q (w 0x245a148c0ff0521 0x3fc0a5491781fe 0x28be07f8a2e8297 0x313a620c0ff1881) (w 0x3fc08c4c4f81fe 0x2f8e07f8be28233 0x34fa672c0ff19c9 0x3fc4114d3f81fe)) (q (w 0x3fe07f8e1c9047 0x116270ec6291c59 0x1d8c1254e4787fa 0x1db43eb4e498e16) (w 0x1dba3ebcdcb0edb 0x188c7164dcb8e16 0x107c1ab86169c97 0xd5e3108b4f18d2))))) (q (q (q (q (w 0xa02726c0910501 0x1bfc38d4e4f8482 0x1c2c3ad4e5180ee 0x13643414e53844e) (w 0x3c00a88189cab 0x118a72bc9550032 0x102c21d4e598e1a 0x75c0e74e5b898a)) (q (w 0x124c52f41d7839a 0xa2401882828927 0x397634c86d294bf 0xb1e16382c5039d) (w 0x177a58fc219163d 0x40c57f4b0b9616 0x1d9c3ea85628207 0x1d9e21885328ac7))) (q (q (w 0xc9c19480291ca5 0xa4c14e83ac8fab 0x31d61488c7495ff 0x1852729c3651639) (w 0x2caa72fc2570856 0x2baa730c5890b0e 0x2bae1b088bf049a 0x398e1fe812d0a35)) (q (w 0xd22732c36504d9 0x10ba733c309028a 0x1e9420b4e6980ae 0x10ac6df47a59656) (w 0x39ae094888e9b7f 0x39b60c580f30319 0x3756321863f1ba9 0x2aea737c6270be1)))) (q (q (q (w 0x28ba738cdbd09fe 0x1a3c62d4e738c9e 0x47c0a881869ceb 0x39e60858c409cef) (w 0x2b9273dc40f0875 0x1c343d74e7d828a 0xd2c3488d5a8f5f 0x17c46e285ee9cff)) (q (w 0x190c31f82991b8b 0x3a0627e878c8533 0x3a0e05084050081 0x1492742c4050be9) (w 0x1a446ee4e87828e 0x3a262ba85c89bbb 0x19043228585171d 0xf407a83e29d17))) (q (q (w 0x2fee5fd8d5a807b 0x3a362b984ff1abd 0x314a747c3bb145d 0x314e3208645076e) (w 0x3a461db813b06c5 0x25225a3c40f168d 0x5245cf4e938b56 0x19244b94b9f882a)) (q (w 0x3a5631486f512be 0x2f1e3428bc71029 0x1baa74bc3c91601 0x1846e04e998b3e) (w 0x262452e8b469b83 0x201e3b88806968f 0x28ba74dc0610861 0x18fc2f84e9d8cd2)))))) (q (q (q (q (q (w 0x29ec7334e9f8c86 0x19043228e9894f7 0x3a861bb88dc9d33 0xdcc46e4ea38d56) (w 0x26246f64ea58d56 0x382438587629d4f 0x177c1238e789d53 0x2c443f7834b02ea)) (q (w 0x1f4c3e5855b0f16 0xc242ea85251a1a 0x386428a4e79828a 0x13e44cc86a10aa6) (w 0x190c15186450d12 0x14940d88e788547 0xedc37985850546 0x1904322814514f6))) (q (q (w 0x33920d8c90b0c92 0x884085898d19c2 0x2be435987970446 0x314c58383cf13c2) (w 0x242c18481b11292 0x3a9447a88dd06da 0x25cc49286370c92 0x33bc4b386ab13ba)) (q (w 0x1be44aa86430c82 0xa8e75188710d4a 0x27d4379858515d9 0xc9c4f0877d076e) (w 0x242c6ea83091276 0x3a9447a829906da 0xa8c4af8e9f043e 0x190432286f912aa)))) (q (q (q (w 0x145214cc6a50d56 0x101c28942a38d3e 0x1ee43ff46439abe 0x19f45118c5a8f73) (w 0x101c732890a95db 0x145428d8dc90d3e 0x11ae49d846b026a 0x51453d8b350e31)) (q (w 0x2d1a59ac6410c8a 0x16e455e87df1992 0x23d459a890b1d16 0x1dcc447876308d6) (w 0x154c2aa855f0ab6 0x23744928637132a 0x2bb43348667081e 0x24ec4af85d509b2))) (q (q (w 0x177c5a2843a88d7 0x157c735851a911f 0x223c1f489950aa6 0x1754207846b10e2) (w 0x11ae4af893b09b2 0x30d4485c6b1145d 0xbdc2898553132e 0x1a141f486670cd2)) (q (w 0x203c66e85df0cfa 0x1f843f287ef1326 0x13fc73885850b72 0x1754492863708e2) (w 0x11c649d84d912ce 0x144c28b81290b05 0x11ac23889488c6f 0x37ec74a895512e6))))) (q (q (q (q (w 0x257c31189670df2 0x2374354862d0c52 0x10dc33e446b8532 0x11c664f83d4886f) (w 0xf52492c7450e71 0x1be474c493b96ce 0x161457a494992aa 0x190437683b71952)) (q (w 0x191431f86d30aa6 0x252414c846b0d46 0x257c0d88e928c7f 0xdcc314896711ea) (w 0x1a8c654862306da 0x18fc4b9829908d6 0x21c20d8c94911ba 0x6c623581b11d42))) (q (q (w 0x8f214cc10b19c9 0xc2c193446b8076 0xa40768dca8c7f 0xc6c0af86e08c83) (w 0x13b42e446458a06 0x1ac429c86c28dc3 0x16e42aa8be490e3 0x50c38648dd8b6a)) (q (w 0x1acc36248f5827e 0x27a24aaca2f1293 0xfac447495f82d2 0x25ce17b83cc92cf) (w 0x2c52576c2ad0cf9 0xbcc3b74af58822 0x1240238e7e966b 0x1cb43af4b45828a)))) (q (q (q (w 0x1294254843a8e5b 0x1cb41254b6787d2 0x6c60d8896e8e5b 0x17fa4b7c1330ea5) (w 0x156c6524c538d0e 0x32960a48b14993f 0x1cbe37f872f022d 0x17fa5cfc247173d)) (q (w 0x16ea654c2d105ae 0x12943414dc98aa6 0x167c6154dd5895a 0x1c3420a85269857) (w 0x1c8403b4e6591ea 0x39e6110832e9cd7 0x19f273fc25f0c29 0x18a251c4a30956))) (q (q (w 0xb5405a44ab816e 0xb562418684816b 0x20ae2fa80371055 0xb565f282d508c5) (w 0x3a2e10d821906b5 0x149a078c14701e1 0x19bc51e4e93828e 0x1cde0a38736947b)) (q (w 0x2b4a152c1b10549 0x6c41df4ad38362 0x207e0d8881e877f 0x2cb21d1c1b10745) (w 0x6c45634b2d8362 0xe660d88398958f 0xe825dcc1b11771 0x6c45f043a18362))))))) (q (q (q (q (q (q (w 0x2efe0d88bbe97c3 0x3a45fc1b1117d 0x6c451f400f8362 0x560d88014947f) (w 0x326200cc1b10031 0x6c464b4c998362 0x33660d88cd8992f 0x2d4267ac1b119e9)) (q (w 0x6c444a4b518362 0x32e0d880ca912b 0x15270bc1b11c2d 0x6c470840558362) (w 0x383e0d88e0e9c23 0x22ba161c1b10585 0x6c458f48af8362 0x6c60d88aea963f))) (q (q (w 0x206a575c14d0fb5 0xeec3b74e95801e 0x127416386609d33 0x1fa274fc1cf0db2) (w 0x1f6a750c00f0032 0x1ad474f4ea38032 0x18942294ea58752 0x6400a8e949d57)) (q (w 0x6c61e481b09d2b 0x3ab622f84610b15 0x3abe00780190f85 0xa92758c4830cf9) (w 0xe540f94eb38796 0x38221cac1530182 0x1a2c19347338e66 0x37c630f8df09c13)))) (q (q (q (w 0x3a8e00780151d45 0xcf275ace090d8d 0x178a75bc21b042e 0xf2c7214eb98baa) (w 0x3aee33286f09c87 0x3af60fb81fd1071 0xd6a75fc1f710f1 0xbec06f4ec184a6)) (q (w 0x71c0e781dd0746 0x2ec06f4ec38142 0x3b1e03381789d8b 0xa920acc1591475) (w 0x7240538a3b8332 0x3892764c3a3039e 0xbac712c67308de 0x3b363ab82269d97))) (q (q (w 0x1baa729c2331ca5 0x19944e74ecf8972 0x6400a801a9da3 0x65c1614ed3801e) (w 0x3b561d086d68587 0x2cb276bc48f08ad 0x8841934ed98796 0x390c34a86189db7)) (q (w 0x3aba76ec2a5163e 0x547504eaf802a 0x92e168824a9d43 0xb0a76fce390e6e) (w 0xa92161c017029a 0x10ea770cbb91632 0x5547024ee388f6 0x5940af892a9c0b))))) (q (q (q (q (w 0x26064c086149dcb 0xf1c70b4ee78c46 0x3bae10880409dd3 0x2cc43414eed8bee) (w 0x3bc617581f09ddf 0x2d72779c6f513ad 0x1cc4284ef5845e 0x5340a9892a9def)) (q (w 0x139427588249df3 0xa945828be89df7 0x3bf63a2880897d3 0x5d26a1cd431ab5) (w 0x16744124eff828a 0x1b4c24785cc9e03 0x1ad437b859f108a 0x3c0e3e58dec8b9b))) (q (q (w 0xa92782c6590549 0xbe41e84b5d96ba 0x366c5d48b5c87a3 0xa1c14582d90742) (w 0x1fc0a989cc96bb 0x27ee59489fa939b 0x1f6a594cb9f0e19 0x1f125d4c08b00fe)) (q (w 0x12543314d9b829a 0xd02784c5f11e0f 0x3982093c127165a 0xfa422e4f0b962a) (w 0x1b4c2478df89e1b 0x1e8440a4df9908a 0x13dc3308a069e1f 0x8cc52c8b5c9e23)))) (q (q (q (w 0x279e4f38c8c96bb 0x1364789c649111d 0x3c1e1628f069e2b 0x1c6278bc2471629) (w 0x16242648f198826 0x19a412285fe9e37 0x39ce3268e729e3b 0x5e278fc14d1035)) (q (w 0x2d4e03982f916a6 0x9fe13f827d01cd 0x16b4790c6710de5 0x3c8e34f8b3f104a) (w 0x110a641cc8302f1 0x19b44124f258f6e 0x3c062c88f009e4f 0x1e2c3fe8e750691))) (q (q (w 0x19946f687d30f9e 0x3ca66ca8a9f076e 0x50c795c06b02ed 0x2bae0a98aea9e5b) (w 0x116422e84af0865 0x3cc647a84629e5f 0x3cce0f982eb0de5 0x18ac11a83ff0bed)) (q (w 0x3cde2088e589e6b 0x8d41ff8eeb1e69 0x3ce65a181749dd7 0xf8a4f3c9e712ed) (w 0xb641334f3b9606 0xd2a79ec28b050e 0x5943ed4f3f8482 0x29bc4bb4f4182be)))))) (q (q (q (q (q (w 0x137c2dd4a6f89b2 0x2c661e18b189e87 0x24ee03982f91275 0x37327a2c5911049) (w 0x66c0e34dcd8b3e 0x15061e485409e8f 0xa0a7a4c7611cc1 0x39627a5c2170432)) (q (w 0x1a0a7a6c4150826 0x2f4073468389be 0x1ed63da867c9e9f 0xa927a8c80f0d09) (w 0x1c427a9c2fd05f6 0x20927aac4df13f2 0x2ba22bbc5690aee 0x24f27abc247082a))) (q (q (w 0x344a7acc9571702 0xee474c4f5b85f2 0x19bc1e58b6e9d33 0x302660488149ebb) (w 0x310a7afc023065d 0xdb43544f618b0a 0x3d961bb8cfa9ec7 0x3d9e2d285ad1d41)) (q (w 0x16e27b4c3a30dad 0x3d5a7b5c67d1662 0x1f442914f578292 0x9042048ae89edb) (w 0x2f227b7c6130c22 0x3dc635a86ed097a 0x395245dc8bb04c1 0x7440e64f73901e)))) (q (q (q (w 0xaf411e4f75839e 0x3de604b8a589eef 0x11527bdc66f0c25 0x106c30b4f7d8972) (w 0x3c00a87c69eff 0x2d0c1974f818032 0xa9458f8f7a9f07 0x2b7e1fb8ade9ef7)) (q (w 0x372a71dce3b0549 0x2411e4dcb8616 0x371415a85f09f0b 0x3ace1e18eb29f0f) (w 0x2dba708c66f1c21 0xb7417f4f898ce6 0x62a16ec0e901c2 0xdbc5ec42ff82aa))) (q (q (w 0x1ae635c8f0497b3 0x1b6432c8bb91c75 0x195c2c086d28cb3 0x3c162d28eae9c77) (w 0xe8a7c5c3b71601 0x28ba7c6c6d71eba 0x123c4224f8f8616 0x1b5c35c86da9f23)) (q (w 0x3dc47c446b98746 0x3e261c583ac8db7 0x1ae27c8cf910da5 0x19bc1b345798af2) (w 0x1ae63368b8e86cf 0x127a74ec6671d39 0x16042748f938152 0x172a7cac65707ee))))) (q (q (q (q (w 0x27e41ea4f459e8a 0x3e5e336899e93f3 0x562600c0391801 0xdac6c2415986d6) (w 0x30e2d680c29b0b 0x1eba7ccc2090dc1 0xc4407847af87b6 0xc465968be881e3)) (q (w 0xefa5f4c08f1dd5 0xf6c3d243bf9d6e 0xe5600883948f4b 0x3d32739c6391ce5) (w 0x18ec74e43db87b6 0x3ade0028ede9d3b 0xb5276fc6991e45 0x3476142d587b2))) (q (q (w 0x15fc151833a9d87 0x3c2151c3a9026a 0x11bc1ca40f189fa 0xb0e08d82c2872b) (w 0x196276fc3cb1dbd 0x2fb416a46598746 0x2fb60fc8ec285ab 0x385a761c6fb1b2d)) (q (w 0x632775cbc9147a 0x107422b4f238406 0xddc1b6885e9e9b 0x3e76039817a9f37) (w 0xd8a7cfc6711049 0x2ed47704fa18d32 0x326c3004bb59772 0x16b43368bce9937)))) (q (q (q (w 0x3b8653e8738979f 0x1dc2403c8070cd5 0x7ba7d1c3b90776 0x22dc7a24fa58336) (w 0x33de2cd8cf69e8b 0x24f47ac8f450aee 0x393a2bbc9570dee 0x1a3c5744e4f85de)) (q (w 0x3c826a1c1451a86 0x33ba790c5ad0796 0x3d162eb861b0cda 0x5e27acc80f0f0d) (w 0x26245b28fa7968a 0x1e5c3cd8fa9931a 0x3eb617987709f57 0x1a741ae4faf85ee))) (q (q (w 0x3ece21183e29f63 0xa920d8c36b0361 0xf9a5fec3a117fa 0x3ed600a8019001e) (w 0x3c7a146c28d0fa9 0x1e9c74c4f1f82a6 0xf3c74881749f6f 0x3e0e7c1817a9d23)) (q (w 0x5d27dcc6a511bd 0x3ce419549a39346 0x268a79cc30d027e 0x1b7a4d1c4fd027e) (w 0x260c0ba46df8a06 0xcbc11188229307 0x1bd446f4fbb9cf2 0x15ec62c4fb99f72)))))))))) (q (q (q (q (q (q (w 0x16943328eaf0cfa 0xf2462186ed1ee2 0x316635a87e5101e 0x1bd462c8f610b71) (w 0x255a62cc8d109b2 0x188462c4fbd9856 0x30ac46a4c5991be 0x382a62ccfb918b2)) (q (w 0x3e327dfc41b07ea 0x21127e0c6b50dea 0x31644654fc38d6e 0x15ac2bd8eae98b3) (w 0x3bbe77785b89f8b 0x12aa3c0c1230f01 0x108c0b284ab80fa 0x154c5544fc784be))) (q (q (w 0x25ee4bd81749f93 0x2a247e5c03b0a35 0x20ec4d84fcd880a 0x19b4379483b8d6a) (w 0x97c21184aa9f9f 0x15ac2bd8e0a8957 0x1b860fd86e09fa3 0x3f4e0508133039d)) (q (w 0x16747eac0bd03e5 0x175c30e8ab69faf 0x195c20085f49fb3 0x357c09c85149fb7) (w 0x1adc28083531fbb 0x29263118a489fbf 0x3c9a7e7cc571f9d 0x197471f86f3167e)))) (q (q (q (w 0x3f861798c749e4f 0x15ac6434fe38552 0x3f9616d82a4990f 0x4ec53b8fe318e5) (w 0xca4183830b1bae 0x392c4b6832f04aa 0x7e41e04fe398b2 0x397416282a5075a)) (q (w 0xedc42883630632 0x275c1ea83cf0192 0x19409d85530986 0x5ec0ba85b50b72) (w 0x9547b08a491186 0x16d42c28fce8783 0x275e2a986cb190e 0x12ac7bd8e1b1255))) (q (q (w 0x1364428893d0c4a 0x1a7418c831b09be 0x230c12a85b91bae 0x19747ef88248957) (w 0xeac7ee4e1b9e4e 0xa943368e1b0db2 0x1a7434f83190636 0xf246eb8e430de6)) (q (w 0x275c25585850d6a 0x392c46181750276 0x1d044fa87990782 0x9547f1877d1496) (w 0x392c4ab43c198b2 0x23da1e0cc590782 0xf0662c83c11c96 0xca2255c6230d49))))) (q (q (q (q (w 0x1ce45258989134e 0x12aa4d3c1750e76 0xf0448689d78dea 0x3c9439f43c198b2) (w 0x3e7403984dd1c37 0x24343118e369cbb 0xf0662c83c11856 0x30ae2b5857b1da5)) (q (w 0x2fb22ecc5d91d21 0x8d45444bed810e 0xf8c41a4e918bae 0x78c0704f2587ce) (w 0x3c9e245840683c7 0x3baa7e7c0250bc5 0x3bae35a86f70b3e 0xd8a178c2f107a5))) (q (q (w 0xca27eecbb90632 0x392c4394fdf8616 0xf0662c83c110be 0x117262cc5731dd5) (w 0x48c40d4fe389da 0x2e660918b989fcf 0x3baa7f4c1231255 0x15fc7e04eeb9186)) (q (w 0xcbc15483d49f83 0x1cec5258dda9fd7 0xf047f7ceff1fdb 0x3e362bf8f8c9fe3) (w 0x12c41768a3b03e1 0x275c47b4a3b8966 0x3fb40ba49d79fe2 0x3fce6cb88d09fdb)))) (q (q (q (w 0x275e4eb8ff11191 0x1dac38587611d6d 0x3fd64eb88729fe3 0x38dc7fbc62306f1) (w 0x385a7fcc34317be 0x2a7c1e5866d1fa2 0x1ad442c85851b2a 0x15fc7b44fd18dea)) (q (w 0x2194501885c9ed3 0x21a47e886f51b2e 0x275c7fa83c11ff2 0x275e77b81788783) (w 0xf82501c1111121 0x100423a80150032 0xf9428c4ef7880a 0x540078c970032))) (q (q (w 0xfac79b4ff588ea 0x1462222c4450886 0x10444c24b9d973a 0x1243d74f3780d6) (w 0x3fe60a18f368f5f 0x15fc35b85011679 0x1bec6d488809ff7 0x140423a83e29ffb)) (q (w 0x108c1fe83f50a06 0x116c22e85150836 0x8641f24fff8c42 0x1a6c28186151746) (w 0x145428d80330896 0x23227ffc6211ffe 0x15fc7755001955a 0x400e12a837e9dd7)))))) (q (q (q (q (w 0x316643b8c59110d 0x44462c8eeb12ad 0x37a44404c598782 0x3e32775c6f70ae6) (w 0x38447b44f8d8d6a 0x384635a857f1076 0x100c0f086b91fe9 0x146c772803912de)) (q (w 0x375c801835c83c3 0x1a7c35a83c903c2 0x41c21a8a410a02 0x7861e08a030afe) (w 0xbec05d83cb05d9 0x7e4764866f04a2 0xfa40398c828d73 0x214435c88dea007))) (q (q (w 0x243426c81452006 0x41c28d81e11186 0xf0462c8a030afe 0x149c2c487ae83c3) (w 0xe8c7ba46b98a4a 0x1b9433780ad06c6 0x184c21183e3104a 0x140c28088351ada)) (q (w 0x1894520869f0d36 0x230c708857f04aa 0x78449e810711be 0xa92056c3c11406) (w 0xe8c6bf839d0cba 0x35b4372866f104a 0x13e434d85011ede 0x1ad43128a410d3e)))) (q (q (q (w 0x41c46f88c31f1a 0x24341848145127a 0xf0450181e1015a 0x7860888878815b) (w 0x29240f088971c21 0x22c47c641e18dea 0x3924572439d910e 0x3cdc2dc83bb0fbe)) (q (w 0x20ec5f0858514f6 0x16b454f47af828a 0x30ac3d748358cda 0x21dc43e888309b2) (w 0x42c08981110bf2 0x225a3d7cf5d087e 0x4c10c821d1dce 0x365c28e87af1f1a))) (q (q (w 0x41c7fe86f5073a 0xf040f088350222 0x19945c740ad815a 0xe762bd8e9483c3) (w 0x3daa3d7c0ad11ed 0x2dbc2c28a038cca 0x20ec70b864717c2 0x1ad444d86c11392)) (q (w 0x15ac1ce49c989b2 0x23a441a8f5d1392 0x3ff447686f51b2e 0xf0408380ad0f5e) (w 0xe401980e0873b 0x272627d85248f5f 0x397c15d0e5d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(26,66800826099900788803485832),(30,7342691439533838475398),(42,75264155684704446714396840),(76,7379454324941129851014),(79,45199187730642313031055823870435065860),(86,76473081297118850762317849),(90,1216014784571498502),(97,113811198836890),(98,9187550532977523703905),(101,65894390187793823386845316),(120,15827698258648691277843),(127,32040223829836485148057604),(128,100067639189659),(129,116010960257179),(140,19949194611137382822494212),(147,55617266207344130883035289),(165,25994340335139282386731012),(172,855784545856987271),(174,548888),(190,136904768397465),(206,9224371956933029240979),(216,6752283043033209053334),(221,62870636581021727692275848),(225,92369245626500),(235,8228238752157111845004),(240,137453853139055),(241,67405289009711401925705864),(262,1585335794821365789),(263,139104932405401),(264,16913375373),(265,1121500773102297223),(266,1585320401322975249),(274,1315079681447600132),(275,1315106069726666756),(276,1315106070263537668),(283,828761848849604741),(286,810742502202318980),(287,1026915284316102788),(292,1324087980348203014),(293,1324114369768120326),(304,70126220951332925597876358),(305,1035923583082487942),(306,1035927981128999046),(307,1035927981531652230),(310,828761849185247365),(319,70427603671345663134802062),(326,762601289780520574315317575686),(328,1806001728584532012),(332,28317776302989068642130713966038496449290116964356),(335,828762948495548566),(337,139100570427549),(338,102266259734690),(343,15385147558008279416877),(345,15385070972624821321740),(353,8191345248616529993875),(355,8744747577974843482260),(357,202315508604967),(361,279253416822571030),(362,123324010841229073163264048),(366,62870489056614781230874760),(369,138551150149788),(371,900821092691943571),(373,16040902799),(376,175926021578769),(383,828762947488784520),(385,11879645328),(386,123159329702032),(392,815247201609728157),(399,837769598330101906),(402,27807249431208058754859020),(412,100617462030469),(419,14430101654),(424,62870046267194771252543621),(425,137454121574547),(427,9187550532426693943479),(435,1044962122512392367),(451,155039394127890),(452,15237560078127449128986),(455,1135011022027194523),(458,8191286701821307068551),(459,950360688592978068),(460,105015844151461),(461,124258908332187),(462,9335092931777203462169),(464,1139514621721690274),(465,1139514621251829917),(471,15973728443),(472,136904701436071),(474,170977615298580),(479,828762948898046100),(480,9335092931777203462164),(488,563005484933038097),(491,80273342496835),(493,262474421489161483201370275844),(495,1121522214787014809),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(503,1459208065542299652),(504,11953940561512800755716),(505,1459221259950268420),(508,923348437818286213),(515,1026932878649892996),(523,12027736546106405347334),(531,8191322758109539254407),(534,4665484109443757495728421985124487),(535,963883583378350214),(536,1035941177416278150),(537,1035945575865442438),(539,13577299093587768172613),(543,1491011),(544,1914069978505052168),(546,3657466509065925752195006043365936717879115780),(548,8597182655676917653666),(561,15053020595190753755202),(563,923326993851793540),(565,810742502202318997),(566,932334193106534532),(568,53332622934064),(569,986377388634980484),(570,119860593524899),(572,1459210814321369092),(585,1153060606586691772),(593,202317387915335),(595,1612345298024800335),(597,140754200354985),(634,125357748822163),(635,139104932700348),(661,122608969900183),(672,136901480038553),(673,1878030185027371028),(679,14698111124),(689,262472305979671133941301526556),(699,1139547055904784456),(700,77380587539285585618550941),(710,1576312102623821902),(742,1139536065151598752),(748,792374722761754633654071664660),(772,1603340847750209572),(774,1612349146651058246),(780,69823804902881143901438114),(795,76170591758966841065111705),(799,169328750534692),(800,2150098843603384418180325745795078),(801,1026941675414061256),(802,12282208403),(812,626473226191728011716364353693),(815,138554371768524),(816,130307430383788),(817,138554371571884),(821,1648378493358686254),(825,131407076245678),(833,1657385142521823249),(841,1044961021591625926),(854,1153058409173942441),(860,56826565865771390820551685318968942596),(877,1153060608264356014),(879,801727055402270867),(880,8302034753246343700625),(895,1751936540138848260),(896,3407920),(897,1769950938648330244),(898,136904768413849),(899,1927609366165757972),(900,126033542186047456325828627),(901,1823994134176776196),(902,1842008532686258180),(903,99516138307731),(904,21475344401),(905,154484940881940),(906,15053034108739421585474),(907,176478864670768),(908,3579091736498750930966),(911,3318025),(912,3350793),(913,180871340670984),(914,3318029),(915,3318031),(916,3481873),(917,1751958533056086060),(918,32040297616812779986280454),(919,1033125766064871882756),(920,3252501),(921,108209708004949294739537943),(922,3350805),(923,1396163717401862163),(926,1878069770264682516),(928,3514649),(929,554659404659050867546205044872),(930,15237506057473788264470),(933,3318043),(934,3350811),(935,3416349),(936,3121473),(937,125908846542981),(938,3547421),(940,3252517),(942,3350821),(944,3252519),(946,3350823),(947,69521425950597087591841926),(948,14499618272979467206722),(949,1783483730447679532),(950,12876304794493026664514),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(955,1477220814649696264),(956,136904768299161),(959,3547445),(960,16979828883),(962,3449143),(965,3547447),(966,1878068121400131634),(969,3350847),(970,1130504673687732372),(976,3547457),(977,3252549),(978,262474119257666047147497807878),(979,3318085),(981,3318087),(982,3318111),(983,7674732831760427630725),(986,180877045629008),(987,3481929),(988,1616836251590639624),(990,1544801748974714930),(991,80273342496875),(992,8560329696078257004680),(993,92368775725188),(994,1026900988382969956),(995,900800198816596040),(996,4612122911575264960532),(998,3449175),(1000,3514711),(1002,762601289780493551067883257862),(1003,2515281262251981717995589676318748),(1005,1134987379439861884),(1006,963850593599782998),(1011,8117553784115428565140),(1012,819735405523927094),(1015,3416421),(1016,3449189),(1017,3481957),(1020,4612235518061979672614),(1022,3481959),(1026,1035908187637710950),(1027,33551602663459632861003820),(1030,1044962122310148135),(1031,3481969),(1032,684627416702812184),(1035,140754468610253),(1036,1008886589873487968),(1037,810728206269186100),(1038,657604719426961424),(1039,76171514145718916993065096),(1040,1013432525396541492),(1041,6247244621162274576897000062631940),(1042,136354073264332),(1044,279253416688271382),(1045,71335072983970160288530573),(1050,139104932913359),(1053,140754468700333),(1057,8228180212511533465736),(1058,9445872513899271258316),(1067,136352931848208),(1072,139103523578066),(1073,1153060608130384020),(1080,1711436585126060123),(1088,1153060608130424980),(1095,32644723813294625893433412),(1098,9335174018562809831586),(1100,14021128846212858257453),(1102,8389361709),(1104,1117003218305491076),(1106,122060220211335),(1107,118210788761747),(1109,14942159953224739758086),(1111,981897982156251301),(1113,7416352313939464470676),(1115,1153045214430617760),(1117,4848070369274782622717381442863238),(1119,6789226075725002719382),(1120,140754468380829),(1122,130307430121613),(1127,1042448881696495345230473117718),(1134,123323420671528301392281666),(1139,92369245610118),(1146,15089828501747556081668),(1149,64987400661665223802036359),(1150,1657393389127671825),(1157,2535605765745535260714062871642156),(1161,8486403092793753395252),(1163,983027757818548728225922727940),(1165,9335097462319832539309),(1166,1031424932129874068),(1167,950367834143244420),(1169,77380587633867778487451858),(1170,10367565622014466637846),(1171,262470492037476336092465086468),(1173,136349240836228),(1175,666601471106162705),(1181,40133852299281),(1188,208915598770235),(1194,63140865368411048762361011645593272364),(1199,15101255863),(1203,32644723813294626161893446),(1207,125908846616709),(1209,21475344429),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,194065480204308),(1214,125908511432852),(1215,1013430876867526816),(1216,70126220951341722898841734),(1217,3468379737509561810964),(1218,3468379737509561810952),(1219,118211594543302),(1220,3383639),(1221,7379161553578062700611),(1222,3383607),(1223,2547993),(1224,2287643992258225815572),(1225,3416445),(1226,563009333559525449),(1227,37783433354953239219109968),(1228,4612235516962065334364),(1229,131401304367238),(1230,1071984270166614182),(1231,140753462083795),(1232,3210102802479491235860),(1233,423386195406520339),(1234,208915598884965),(1235,3468379728163712974868),(1236,999887088206897294),(1237,16846127252),(1238,1153060608667254932),(1239,1396149973036736534),(1240,140754468831452),(1241,1761433),(1242,84122774044758),(1243,1013428127551529110),(1244,115462211010693),(1245,115462211281029),(1246,3121521),(1247,4612235518062315143248),(1248,1387137825643929625),(1249,1387154318519672857),(1250,981885336094474395),(1251,139104932954332),(1252,1540282755714834454),(1253,136904768397481),(1254,1013411082570768519),(1255,1612349146651205702),(1256,2892061),(1257,120960373399705),(1258,32040039506532928642973762),(1259,10331293653154673139734),(1260,1589822351347433494),(1261,12416393268),(1262,16980582632),(1263,3121461),(1264,34088417640484),(1265,1761430),(1266,98966113534004),(1267,33249260523596731722121289),(1268,15101255830),(1269,101167352037526),(1270,1153058407294869673),(1271,101167352135830),(1272,8707894651363880632489),(1273,3579091739247999860806),(1274,3514721),(1275,2892097),(1276,53332622835760),(1277,114861087508179586625798212),(1278,1932097572764876880),(1279,1040449725517078678),(1280,123709488251030),(1281,1076419691079778384),(1282,123709152665801),(1283,139104932954300),(1284,136901480063126),(1285,122060220735623),(1286,14430052487),(1287,139103322210492),(1288,136904567234744),(1289,8560320698774472663204),(1290,101715295805468),(1291,11363649242107861958661),(1292,84122639171612),(1293,120960038019220),(1294,936859236700397701),(1295,1432179319677280302),(1296,92369245610036),(1297,3023207),(1298,136902688047273),(1299,136349710721076),(1300,3514653),(1301,196270073970736),(1302,226505905651792),(1303,262470492037476332793191841836),(1304,140750911635528),(1305,103366442524819),(1306,896315842521899142),(1307,7933005284632488460420),(1308,14765711508),(1309,34730280319139297086324912641604296846),(1310,1139537714419056815),(1311,77380587498732848208527522),(1312,139102315061396),(1313,1044961022799618212),(1314,846777897297813652),(1315,1044947826982305928),(1316,1153058409308151977),(1317,3416373),(1318,101716168220726),(1319,109962437861457),(1320,118211594494087),(1321,120959433678995),(1322,29140413972516),(1323,139104932921528),(1324,1044936279962443912),(1325,8301741982433502462088),(1326,3383655),(1327,8560118009301034123397),(1328,950360688727212182),(1329,9335052421375286984858),(1330,1955517017344461406220),(1331,16980385980),(1332,140752589553817),(1333,7674638264415596716168),(1334,9445872513899069612189),(1335,31133418946815949248544841),(1336,6752265019837868286089),(1337,10478313637148706897932),(1338,101166009729078),(1339,26389956968468),(1340,14430011540),(1341,391847256133115929),(1342,1860016886029533206),(1343,37783433305389451108917273),(1344,4612172463818771496996),(1345,169882936098908),(1346,4612235508163019046932),(1347,208915598712924),(1348,1044961022799282309),(1349,1017935026519163058),(1350,1044962122512515238),(1351,112713432014996),(1352,4612235508163019161636),(1353,1540278906014556182),(1354,1121523316177813670),(1355,176475173437460),(1356,905307647808536721),(1357,66497856833787026402869393),(1358,14899929238),(1359,139104932970718),(1360,1121498015665127448),(1361,3375166),(1362,1013428127752904902),(1363,3449161),(1364,193520556802121),(1365,68727664771134),(1366,136902688039081),(1367,209460522270756),(1368,7047444454062500708488),(1369,29140413972500),(1370,2892105),(1371,1044961022799585444),(1372,1017933926403367090),(1373,69521425950599287018160262),(1374,3579091732649990471688),(1375,9187523483888545759384),(1376,1477288985042165830),(1377,140754468847838),(1378,1477234008990973960),(1379,9298203974172413624516),(1380,76171071437359852419358856),(1381,208923115102330),(1382,886432170521907877958692651078),(1383,194072191909980),(1384,563017030140919888),(1385,9298203974172413624453),(1386,123709756727494),(1387,169328482099236),(1388,14021128846213328445476),(1389,828762948898160788),(1390,139102919516317),(1391,9335097462319832735945),(1392,1396149973036736550),(1393,124259512500402),(1395,3121495),(1396,26297162157928486757777430),(1397,1134991228871409788),(1398,1657385141380980781),(1399,563009333559525456),(1400,14430027926),(1401,2891838),(1402,119989097659022580941733892),(1403,1026920778988101686),(1404,34088417640468),(1405,563017030140936284),(1406,188572754493532),(1407,103915929854108),(1408,140754267414718),(1409,896317493198864519),(1410,138000387637410),(1411,68727664902206),(1412,68727664902192),(1413,32644723813290777401393160),(1414,208915598884909),(1415,3514697),(1416,3547417),(1417,193520556818449),(1418,1787965337157812228),(1419,66497856833789775383339156),(1420,999901932352151702),(1421,1026930674592751688),(1422,846777897297813668),(1423,1040433780048076967),(1424,3579082725450735730696),(1425,1121496924677243028),(1426,3579082725450735714312),(1427,1477234008990990404),(1428,8296391996328619533850687310020612),(1429,14610298737421724516418),(1430,851279847053607069),(1431,68726725247024),(1432,3023201),(1433,486442092244631600),(1434,1819512527466668076),(1435,436899746289336328),(1436,1589814653826416708),(1437,1157562008733712484),(1438,9224371956933029675165),(1439,120960977617053),(1440,153940822007828),(1441,2531609),(1442,103374594950219900188172295),(1443,15237474527328594370598),(1444,828761849185280148),(1445,1026932878649892999),(1446,109960827248721),(1447,136904701452472),(1448,76473745596095335159365794),(1449,328796859336409105),(1450,756683907134595081),(1451,154487894016080),(1452,3579082725447514095624),(1453,1121500773102297238),(1454,76473118411300978417803400),(1455,2287643984011888607240),(1456,120960708944025),(1457,15973703870),(1458,3449113),(1459,1477288986048847945),(1460,6789217058628868055173),(1461,153941627314198),(1462,153941762547737),(1463,140754468847806),(1464,1261048029516038149),(1465,828761849185206425),(1466,153940822007830),(1467,14094073949),(1468,9445746396615486808224),(1469,436900845800964164),(1470,1044945627622998097),(1471,229251731570708),(1472,9445872500153832251552),(1473,140754199945369),(1474,828750302635278469),(1475,115458654150789),(1476,1396161517908705302),(1477,26389956968456),(1478,120956212289669),(1479,137454927200439),(1480,1261037034399662085),(1481,34088551882790),(1482,136904701681848),(1483,846777897163571353),(1484,990895282853224595),(1485,8523251547150365376687),(1486,103371275027230123304206358),(1487,13209409044479287418887),(1488,1153060608667295932),(1489,1044962122310688903),(1490,115461875736729),(1491,633897239723781945918877909143),(1492,9297920205609078169724),(1493,1477220814515478536),(1494,1022418282630906004),(1495,118210654806169),(1496,1013430327111630998),(1497,123709488152726),(1498,549700692145365843807141281937),(1499,7674750854956036792455),(1500,105015642783906),(1501,1135011021691650204),(1502,8449437547608159715461),(1503,77380587359119061139497122),(1504,1612349146651205670),(1505,8560329696077853819015),(1506,137453852549183),(1507,59378997116976),(1508,140754468716734),(1509,13208332683068834390054),(1510,97318457376933),(1511,1040445326866563217),(1512,136904567095465),(1513,12618036865012607426579),(1514,139103322128532),(1515,9150657041529354633318),(1516,1121496923267866772),(1517,77380587633865579531305157),(1518,11438134369258574372886),(1519,139104932864184),(1520,1153043562075881634),(1521,14647012062339038109700),(1522,15053020599039849799746),(1523,1657385142790520909),(1524,9298190447976543060101),(1525,140754266480735),(1526,626464157034187868781952508037),(1527,3023129),(1528,118209647976595),(1529,1396149973036507155),(1530,8781650096413811916950),(1531,130307430523052),(1532,136354408882380),(1533,846844681832268996679970267158),(1534,77380587498728999716487330),(1535,8191322747111268819079),(1536,108313439338637),(1537,120960708944029),(1538,139102315258013),(1539,14430126278),(1540,3022896),(1541,125908847091913),(1542,7674777890300112208007),(1543,1049450876786745509),(1544,118211594543305),(1545,139102315454665),(1546,1139547059596632245),(1547,4612140922126490279944),(1548,120960373399685),(1549,1139547059596632247),(1550,563005485268828240),(1551,62871559003799854209179781),(1552,53199119357155448965939336),(1553,193520556802125),(1554,24696938576),(1555,563005485268828233),(1556,1603350193733673028),(1558,25503432811),(1559,208915598762076),(1560,1585326998728441905),(1561,118211393142934),(1562,208915598639163),(1563,1044949476249239685),(1564,74961075566961964667256977),(1565,136353871487108),(1566,544758600627463339923745218568),(1567,127008492937417),(1568,2804229396311583113222),(1569,140754468716727),(1570,1761463),(1571,1139542110049312935),(1572,13209309965288424849455),(1573,13208332681420103868489),(1574,1603340847884836932),(1575,168797668150216573936684183442075429158916),(1576,32040039520043727525085250),(1577,1612356293946564646),(1578,120960709066900),(1579,2621631),(1581,13208364209366475923529),(1582,14021128846213328445508),(1583,12101501004952929615880),(1584,7268863942938726662278),(1585,1026940575633997924),(1586,1711543788650594349),(1587,9298285049410932687038),(1588,127008023060630),(1589,990910128676315293),(1590,1031445275041407124),(1591,9298167939327006572692),(1592,981902380337037398),(1593,34086538362900),(1594,3910993502292410744876),(1595,53332488618032),(1596,130857119236286),(1597,968389382095954055),(1598,1139547059999326365),(1599,238045945315336),(1600,235851754471504),(1601,2951807851951399550984),(1602,16846127300),(1603,139104865722574),(1604,563005485335937092),(1605,1026936177184374916),(1606,13208364209366677250121),(1607,7674552679528794259592),(1608,1261048029516054535),(1609,139103389237426),(1610,563017030140936221),(1611,8412697195593711812805),(1612,8412697197792869286036),(1613,1400676115538296870),(1614,563017030140674077),(1615,1585335794821341201),(1616,1657393389127729200),(1617,1008921229187940551),(1618,119989097627488584571437060),(1619,1585335794821480477),(1620,1612345298024652847),(1621,103366442524835),(1622,1130504673687797908),(1623,3579091732646768836616),(1624,1040449725516660871),(1625,127008023134343),(1626,99515802632220),(1627,1878060425020194884),(1628,124809335308436),(1629,67624126308374),(1630,4612122901679794528278),(1631,9482671416008282546342),(1632,118210990350469),(1633,8560226111637156855941),(1634,1044947826981871749),(1635,1711436585126035547),(1636,1324087980348203017),(1637,8560226109437932347527),(1638,70125962606845551457730696),(1639,15436906723),(1640,1153058958997176526),(1641,8523395679379461947524),(1642,66498484090639526938181777),(1643,7674638264415596716172),(1644,6789217068525882196125),(1645,6493974569610130817159),(1646,13134644785966536564809),(1647,1067478469435760772),(1648,1396172513025081391),(1649,11437445226701466550279),(1650,3456759802610970293228846808983953707041439748),(1651,180333329383491),(1652,21475205137),(1653,14698602694),(1654,9187550532977523704007),(1655,1121527164670107874),(1656,1076486768202145926),(1657,1076488417469587590),(1658,68009825913684786888851607),(1659,1153045213558153376),(1660,229256563998821),(1661,16711950520),(1662,828750302635278483),(1663,1540353673946349638),(1664,77380587629359780612243604),(1665,633901773896644844117984641221),(1666,1711563579859968068),(1667,77380476876833894348415110),(1668,6789226075723727536263),(1669,1134999471584419869),(1670,3579091739247999860758),(1671,563003286044246099),(1672,6789217058628868120709),(1673,1657384043010195473),(1674,63778253305456582278062212),(1675,59380138213393),(1676,8486470663288422318214),(1677,101165338599559),(1678,1612345298024783945),(1679,202866405638224),(1680,495449291499372592),(1681,1049447026616762533),(1682,828750302635262087),(1683,4612122919274464075798),(1684,1914090322020401200),(1685,563009333559525393),(1686,68915560935102388437680260),(1687,1860038328989663254),(1688,1121526065091354820),(1689,100616589467780),(1690,99517077823622),(1691,9187519006128649724039),(1692,12617996332616565071891),(1693,12618036868861838041110),(1694,1121527164602982497),(1695,465523892125557326400555437718122614956036),(1696,33249260510085932839911446),(1697,31133049957879182753316889),(1698,8560329699926614810820),(1699,14765711556),(1700,125908847050953),(1701,1035925232349929606),(1702,1477220814649761809),(1703,8449437547608159789189),(1704,1603340847884836900),(1705,3579091739248268337174),(1706,436899747497435158),(1707,563003285842878486),(1708,68725986926665),(1709,12617964804669589348377),(1710,1126026915805282482),(1711,14765670533),(1712,9187528000683587739782),(1713,1261037034668236822),(1714,122060489285782),(1715,828746454143139973),(1716,120959769223301),(1717,1013431976714698897),(1718,1044962122311262409),(1719,2621485),(1720,1153052361591742654),(1721,828762947891413139),(1722,70126147096801536703266948),(1723,1040455772629680294),(1724,125908175888532),(1725,140753462108350),(1726,8560329699926145007752),(1727,1139548160517439645),(1728,1787984030600568836),(1729,238047824592916),(1730,8560113501852780404871),(1731,136902687924377),(1732,2924853),(1733,140754200338633),(1734,3210102802481504526356),(1735,118211594543254),(1736,4501446951832146821140),(1737,139102650998932),(1738,139104932839614),(1739,140754200355017),(1740,14094540948),(1741,8412404431376664789092),(1742,127008023134415),(1743,34088551858198),(1744,9187518998432538239112),(1745,1612420065151172678),(1746,139103322128580),(1747,138554371571901),(1748,140754200355045),(1749,123708817047700),(1750,16712007905),(1751,122060489285767),(1752,125907571515539),(1753,140752589553809),(1754,14899929286),(1755,122060220809351),(1756,32040076422541273222185026),(1757,130307430326444),(1758,14899929223),(1759,1040453574143393927),(1760,118211594215559),(1761,4058770140507771895876),(1762,71335183677961894102401192),(1763,71637304344289428509073540),(1764,193528878342224),(1765,2150098842092411620113823582699524),(1766,140752589652125),(1767,136904701313193),(1768,1135032455792238659),(1769,1261048029516054545),(1770,202316515500080),(1771,100617260679318),(1772,140754199847065),(1773,169328482099220),(1774,169334790578229),(1775,139102650998985),(1776,139102650605721),(1777,8560329692229227577479),(1778,138003609215111),(1779,123709488177287),(1780,125908846977172),(1781,14765162643),(1782,12618036865013211799574),(1783,125907571474579),(1784,1040457421158686884),(1785,140751515803838),(1786,1153060608667254995),(1787,2695489),(1788,77380587633862830483800217),(1789,16980582584),(1790,140752589652176),(1791,101167352135846),(1792,139104060448988),(1793,16980476129),(1794,1013411083510292628),(1795,887310291930628229),(1796,169333045501988),(1797,981897982155882520),(1798,139103322136766),(1799,1013429776953188487),(1801,15237433991081979469849),(1802,193520556818509),(1803,77380587633858430155210914),(1804,837771247731761301),(1805,1265555480655740936),(1806,136904567087273),(1807,6789090952341408063624),(1808,1603336998251765833),(1809,8744801638765309755528),(1810,39715351877986009869311786612503494798),(1811,2621457),(1812,31133566520765789206003734),(1813,8560320698774741164228),(1814,136904768413865),(1815,136904298651829),(1816,140754199961781),(1817,15906668685),(1818,1139547610023387289),(1819,139104932921569),(1820,1396163716931960851),(1821,9445872513899338244253),(1822,193528073035870),(1823,16644825292),(1824,1157556511042060466),(1825,137454457438383),(1826,7010555477762455486575),(1827,1044945627757215877),(1828,30830043577577798159613956),(1829,136904701305001),(1830,55617081717386495296479377),(1831,6789163017631221293095),(1832,21763099804354644795244548),(1833,1031427681043259561),(1834,1657385142522028080),(1835,1008926177124515936),(1836,262470492037476332790507159556),(1837,12101501009351378804804),(1838,328801257382903825),(1839,8560329705974398263431),(1840,119687567288493311217205314),(1841,120959769190533),(1842,8296352310013454361379438493581316),(1843,11437373172956055117849),(1844,963883583378350217),(1845,15089760920264280948740),(1846,828750302635253896),(1847,9187541524128665772196),(1848,1035949974515990728),(1849,37782953658532082238308398),(1850,13208364209365737611315),(1851,968375085693083795),(1852,1387164214124453908),(1853,12101528030949210136644),(1854,15237433991081509568537),(1855,8560329705973257527431),(1856,15385134050510213890067),(1857,69217054412140212074381445),(1858,1062975421308764293),(1859,12617996332616565317651),(1860,1013431975908999325),(1861,104465954168995),(1862,139103322169477),(1863,2150158270771006118244577152786476),(1864,1044962122512277637),(1865,12617964804669589348371),(1866,981897982156111924),(1867,140754267414711),(1868,1819512527802261548),(1869,1035941177416278183),(1870,33551491928950896100589612),(1871,626473226154834526316784754836),(1872,981897982156128310),(1873,1135026966690889852),(1874,76472970796814341418229908),(1875,15237474523479968129046),(1876,7261357683376656222105742725922820),(1877,8523332621290513662121),(1878,192420978090061),(1879,119860593524904),(1880,1657385141381210181),(1881,12819202210),(1882,14020912673430140526628),(1883,11438305440071300866067),(1884,1603338098971279396),(1885,140752388079727),(1886,88520953921552),(1887,92369782513692),(1888,7010591510958326489223),(1889,1139547610426384585),(1890,6494042131851214160008),(1891,1261021641035620359),(1892,626464157218677832465591206033),(1893,4848065414793214095374973951721618),(1894,1747451633954234372),(1895,1153058958460182727),(1896,1612420065151197254),(1897,981897982155915292),(1898,77380587633858429484122274),(1899,71637415024765417651994760),(1900,860291444824621213),(1901,1387164214124494893),(1902,69823657328928554225049762),(1903,9150575964640159064221),(1904,1265541735216627734),(1905,12101482989454908506180),(1906,136351724003460),(1907,616563963369094323334083297414),(1908,77380587633858430155284642),(1909,139103322054804),(1910,623991905946860888497117528197),(1911,495449291633590320),(1912,8818579617206003564698),(1913,139104932823228),(1914,9335097462319832473769),(1915,125908712800453),(1916,136349710737540),(1917,1117016417277452433),(1918,13614192578987347722262),(1919,1261055728110739476),(1920,136354543165644),(1921,15348154987922225438742),(1922,122609372594344),(1923,138554371514557),(1924,76170886956420411942076580),(1925,2150175607069896720337864199553028),(1926,1044949476249239621),(1927,3023169),(1928,1139547610224754860),(1929,37782658546656799885934660),(1930,37782658546666145734770756),(1931,119989687923298944350830596),(1932,31133418946813199999688726),(1933,463924093772226582),(1934,1612345298024587311),(1935,810732055700734004),(1936,16778911919),(1937,6789108968389184987272),(1938,574474000446768720772995268740),(1939,1026935627428962436),(1940,5132066190962620146384910160420886),(1941,10330505457795518857223),(1942,10330568534578782437383),(1943,70126184003803232857030790),(1944,2150158273491163044391430960373764),(1945,9224407986827613700246),(1946,1062975419631083653),(1948,3209972179398599802899),(1949,60150848751903525773131908),(1950,574473698252265855907775185030),(1951,1396207697397170198),(1952,1135007721545826428),(1953,193520556802065),(1954,136904701681871),(1955,8117553768722064375948),(1956,89162190343223924555874370),(1957,1044936280432255139),(1958,70125372315538792245166215),(1959,7674777876553801015432),(1960,233653469315120),(1961,837766848812695697),(1962,53332622688273),(1963,3800421137435417001991),(1964,3023159),(1965,202317388062737),(1966,140754468790447),(1967,1387137823630499845),(1968,140754468397151),(1969,140754199961769),(1970,136904298537113),(1971,122609238196278),(1972,9445872513895646904477),(1973,495455339148984400),(1974,1932095923027591238),(1976,140754468593854),(1977,1914090321282146352),(1979,851279296895164548),(1980,8560194574892745908377),(1981,70126220951326327857029282),(1982,8818480529768602697864),(1983,8781695141206782714022),(1984,981897982156275784),(1985,238710573137821704),(1986,810742502202318983),(1987,71335183677961894102442152),(1988,860291444757594268),(1989,140754267414591),(1991,2150158270771006118239079124811820),(1992,9445872513899271258321),(1993,71334740861516989099909265),(1994,9335083938325132976273),(1995,1153048513099751631),(1996,8302034753246343667857),(1997,1121498023382663192),(1998,1261048029516038161),(1999,1117024113858805935),(2000,1130507972356915350),(2001,1842030525939114028),(2002,8191340761509778399382),(2003,846844688952788766475218501639),(2004,127254679916888010556358663),(2005,11843201538727361036295),(2006,1842030525603520556),(2007,224857241894961),(2008,1022421581367271574),(2009,8523301094991194112132),(2010,124809201172684),(2011,1463728157239992364),(2012,16980443304),(2013,762603104460553606615871422470),(2014,139104865411168),(2015,69823509768493911933911064),(2016,1139547610425868445),(2017,9445872501804106473676),(2018,139103053660328),(2019,1040442027123286151),(2020,193528878342217),(2021,120959433744517),(2022,1044961022799741061),(2023,13134536697922050924549),(2024,9335174024608042704920),(2025,8117414157133615865989),(2026,8191286718314249896081),(2027,8301967182756507205777),(2028,127008962584740),(2029,1139536614974398628),(2030,6899906536868322492566),(2031,169328750534676),(2032,3910993502292410769452),(2033,8560302670631463428232),(2034,860289795288826018),(2035,6641535013599545688116),(2036,1116979029250982020),(2037,1441321209106374676),(2038,247727118241415188),(2039,391843407707971604),(2040,4516322870451773115206901572833039801252888580),(2041,1153058409308029000),(2042,68916889267324277317238932),(2043,75264229494182245739954328),(2044,423386198627786759),(2045,139103120875677),(2046,1139547610426384532),(2047,9187519001181518635156),(2048,1121506820416241716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715289,get4 s2715289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b22572c4fd1d0d 0xe744394c2b83f2 0x384677b886a98b3 0x292637a8a4910b5) (w 0x1dac58a8149122d 0xf541dc83bb05ee 0x1f7c3d08989079e 0x45408685b90fd6)) (q (w 0x21640ae8fc110aa 0x3f44524885f10de 0x3ff443484d910ba 0x365c43283c1020e) (w 0xe761ce8c590dea 0x20621e0c2f91079 0x382524c11f025a 0x12cc00a4c59816e))) (q (q (w 0x101c6d24e878916 0x37e440b86971d93 0x4b40bf861b0ba2 0x38dc2b986fb1d86) (w 0x373a6fccffd17be 0x45450b4f3786ee 0x3dd628085129edf 0x9c1134f8d8ad6)) (q (w 0x3f461f48c4c9f83 0x444801c71302e9 0x401e1848145200b 0xd6a804c111134d) (w 0x41c520500b8d3e 0x2144039893ca01b 0x404628086a0a01f 0x1462788cf891e21)))) (q (q (q (w 0x3c00a83e50272 0x195c77b84750032 0x146407b831ea027 0xf2c70b50158d42) (w 0x337c28950178d6a 0x5ea80cc6d31abe 0x4447c14e1b9c36 0x1c8e3918442a037)) (q (w 0x326a802c3092009 0x1a44574834b0d1a 0x11ac28c4c9b9a86 0x357c764446b8bea) (w 0x51464d4d438ae6 0x3b261f085129937 0x2f4c68e84fb1cb1 0xedc75d501d9bda))) (q (q (w 0x13842e34ebb8e8a 0x3e2433986f0a03f 0x3cc09c502195fe 0x409627385c6a047) (w 0x2ff21dac3b51ccd 0x20d43194bfd9eba 0x350a7aecdd90d4a 0x1a5c6d24d438d2e)) (q (w 0x2e8436b8cdf204f 0x15cc19a81372053 0x3e4440b8d42a057 0x15cc680502d8ae6) (w 0x1adc5ed8f8c9a03 0x1b5c2f4902697b7 0x36922f4c5731742 0x15cc77b90131bea))))) (q (q (q (q (w 0x11d623a83e49beb 0x25bc34b8e3b002a 0x3bdc6fa8da50f02 0x17a471b4df58ae6) (w 0x26242048bfaa027 0x90439c8617131a 0x2d7e0a28b5f02f2 0x133c5fdc55d0b75)) (q (w 0x6142818d14a04f 0xd2817ce630a2a 0x5341f04035817a 0x398c817851b02a6) (w 0x40c6621887ca05f 0x40ce094857f205d 0x31b2627c10f189d 0x42458a5035820e))) (q (q (w 0x321664286d6a06f 0x1462655ccab1135 0x107422c5039825e 0xf3c17b8e98a077) (w 0x134c5fd503d87aa 0x307c5db87c297f7 0x4d47524bb783f2 0x1db42b24c1f8afe)) (q (w 0x1db603c81828acb 0x273a74fc57f1d3d 0x149a752c6670826 0x40fe47a870d09fa) (w 0x3aba820c61d08b9 0x40ca821c4e909c6 0x155c5f2503383ee 0x1cba822c5b90b6a)))) (q (q (q (w 0x1dcc81e50478052 0x25c315845ca093 0x393440e504b87f6 0x3400982170432) (w 0x27642dc4e4d802e 0x32960a38ca493b3 0x110c21d802507e5 0xfcc3d18e6087e7)) (q (w 0x1c0c27e8e92a09b 0x110c01280750e3a 0x5742078b9f0876 0x3a4e27187c0973f) (w 0x4122827c69b15bd 0x5146b1505197f6 0x414e27d85649ac7 0x4156089810b0e19))) (q (q (w 0x1d8a7a7c4e31e9d 0xfec22b47ab8f56 0x18ac5ae44578c56 0x2e441118fce96bb) (w 0x415e3158ab69f9f 0x416601180250bc9 0x116282dc39d10d9 0x25c6d883fb1f66)) (q (w 0x122c2f74fb39d22 0x3eca82ec4ef091e 0x3cfa7d9cfd9042e 0x3cfe3b58285194a) (w 0x10cc00a904f1825 0x412c7c68459095e 0xf927c6c3fb012e 0x4442ec504f801e)))))) (q (q (q (q (q (w 0x3ec413583628bb3 0x40d4195505f8d3a 0x35d281ac3070d3e 0x405c7065061825a) (w 0x140459f4e0d8dee 0x117402b8452967f 0x418e0b28362a02f 0x338a832c1531491)) (q (w 0x3a643b5870b194a 0x11948104ce38772 0x17342cf884503f6 0x1ad437b8a0f1076) (w 0x4dc40845cd8ae6 0x50c20a8528941f 0x34e627e8d38a043 0x419e0ba88ab2079))) (q (q (w 0x3aa62078bd31d51 0x1d12834c3db0e89 0x180a835c143082a 0x41b652e8745068a) (w 0x2dc2146c30b0519 0x1d7c3b187031156 0x41c60a18fbaa0df 0x245a7d3cfa720cd)) (q (w 0xa841d64917994a 0x22ac5b8870aa0e7 0x2e0435a884496e3 0x418e12f90629703) (w 0x3a12397c0ed0e5d 0x18cc7dc4e858476 0x262452e8ea89f73 0x1ac03887df1d53)))) (q (q (q (w 0x41d62078abd0b72 0x419a83bc79f2091 0x220283cc7970e72 0x1614777507ba056) (w 0x1ad43768bc90cca 0x20d641a8fc49ddf 0x225c41a883b17f9 0x20d67dc88df073a)) (q (w 0x234426c83c11ddd 0x6041f28f1118b2 0x47c096812902fe 0x3e444319019118a) (w 0x1aa45c189b11076 0x231646a86b511be 0x41ca5fecf5d1f89 0x1b5c43188c50252))) (q (q (w 0x2e0c35a8bfd1076 0x63241ac83511be 0xdbc0c348639d7a 0x237c37a8834918b) (w 0x40ac6fc839c906b 0x3ee437d8bdf1ffa 0x124c3304835906a 0x20d641a88de8cc3)) (q (w 0x2ff67248223064d 0x2b8439b83490292 0x3bbe184878b0efe 0xb9430784b90ce5) (w 0x1bc434b8fa10a6a 0x189430a4f118dde 0x13646124f5d883e 0xd8437286a69f73))))) (q (q (q (q (w 0x4dc5de499d933a 0xd5c3718d96977b 0x2346b34357987e 0x309426c89389ffb) (w 0x236c4078aad184b 0x37ec4b886c5105e 0x254c484863d0c72 0x236a815c96d19f6)) (q (w 0x2424815896d06da 0x18f431c86c4a057 0x41f63108610a0e7 0x41fe1ba83771191) (w 0x418628d90610a25 0x420632489930d91 0x309a244c4890139 0x88474e50838abe))) (q (q (w 0x1fbc3fe8d51191a 0x1ac429387cb0f9e 0x192436289490d12 0x209c3f68cdd081e) (w 0x2c341108aaea10b 0x11a423784f0955f 0x421c6a48f90a10f 0x171c28085690d6e)) (q (w 0x15a62b485cb0402 0x1a82843cf0f0d01 0x3132844c21b043a 0x1814667508b8fde) (w 0x17c415f8dc48c0b 0x12bc00a8430857f 0x423625984ee9b8b 0x17da847c56d167d)))) (q (q (q (w 0xf82848c3fb0c56 0x1f52849c16b02c6 0x5d284ac64f0c92 0x326a84bc1790042) (w 0x1c3284cc247082a 0x26345b28bf3212e 0x396284dc7970f36 0x425c0bc8c9f008e)) (q (w 0x27d45f9834d0b12 0x1e7c4c68e1316ca 0x355c1e787970f36 0x3a64169509d828a) (w 0x175c30d8610a13f 0x428e34f8d98a143 0x14b2852c55508c5 0x2f9a853c3e307ca))) (q (q (w 0x186c2f94be789a6 0x42ae3588e72a153 0x42b62af8c350d8e 0x4212855c6b32155) (w 0x2fac29450858baa 0x17da5f5c9890e8a 0xca410f868b1596 0xc241da4acb865e)) (q (w 0x26244e18dec876b 0x5d439d87391496 0x87430a50af8222 0x42c6456841f0432) (w 0x42ce2d385a11d29 0xa0c79e80910601 0x86410b8013052a 0xbe472642838536))))))) (q (q (q (q (q (q (w 0x13fc8444e4d85de 0x42d631187c29e7b 0x85c10d837516e5 0x42e631487c2a16f) (w 0x33e285dc6f50db5 0x1a14293880b0d12 0x35ea67cc64909b2 0x199467c88b10df2)) (q (w 0x29745e58c8d068a 0x33e61db840f1312 0x337433f86b11d39 0x1fb440486c51db6) (w 0x192467c88270eea 0xedc1dc90bb118e 0xc242fc88a30536 0x252448547ed8baa))) (q (q (w 0x338476d86c51217 0x292c4c984d1098e 0x1e5c3cc8bc7131a 0x22f445183cd0c92) (w 0x83c4634bc78612 0x1f1c3e287ed178e 0x3934141862d0c52 0x22b41a1889706ee)) (q (w 0x17e485b881b1366 0x34009801710b2 0x136438c42839186 0x15043f447ed881e) (w 0x4c461821b0506 0xa0e42c8017001a 0x3b9c1bb86231ef1 0x1f0c10e82190026)))) (q (q (q (w 0x230c4d982831172 0x4c006801710b2 0x216635a8f3c8507 0x87410c80131301) (w 0x2f1e2408ee29303 0x177428d85530d91 0x106461945dd87d2 0x12ec25f8bf499f3)) (q (w 0x22cc1bd4bf583e6 0x1364106437b830e 0x393625784309167 0x2ada5bcc57116f1) (w 0x3b8e45a8ab78c4e 0x290e10e82171485 0xf3c74c87ad0b19 0x27d46468aa90b72))) (q (q (w 0x22f4404881314ba 0x3400b87c509b2 0x315c85d48138026 0x204c33e8649118e) (w 0x136414d83d505ee 0x3400b88050f8a 0x31442dc48138026 0x27d46468be71552)) (q (w 0x1e743cf8a5d101e 0x19cc25088130f2e 0x18a431187c5100a 0xa6c009800d002e) (w 0x136444b88bd1146 0x290c33148138cca 0x18a454f8a438be2 0x314610e8217052a))))) (q (q (q (q (w 0x1f143ce86491ea1 0x2964177862907a6 0x4ec39180650502 0x86410b836d14ea) (w 0x4c00687e90506 0x21643ee4a75802e 0x5c006892a90b3 0xdb43e14f3d8026)) (q (w 0x260479488049ea3 0x1fa427c8813028a 0x1bd454f8c432112 0x3400b851d0d6a) (w 0x161414184350026 0x3400b88c310b2 0x42d430948138026 0x864009800d002e))) (q (q (w 0x5c85a4c43843a 0x2774794c013001a 0x13e44bb88589ef3 0x3de440286b52112) (w 0x204c2dc87df1312 0x1364009800d002e 0x4d41d948139186 0xcf2655ccab067a)) (q (w 0x85c009821b196a 0x103c53a88969ef3 0x263446184d91cce 0x231c14183cf0f2e) (w 0x2db451c4a759026 0x2d9453a87dd153a 0x16142a983cf0f36 0x2bcc55484d90b72)))) (q (q (q (w 0x4c00b800d0506 0x2db61b987c294eb 0x157c53a889b1ef2 0x204c4638af31552) (w 0x230c0098017001a 0x1a9427f8e409027 0x22e46218f291302 0x87410d88c31026)) (q (w 0x39043524813886a 0x13fc10e821b018a 0x4c0068017216a 0x1f0a4c0cf3d1172) (w 0x5c45c89811dce 0x87410c8013001a 0x2f4a4c0cf3d086a 0x1c43cb8b151312))) (q (q (w 0x3c6c39190491cc2 0x51484c8d570e32 0x103c26c88bd1146 0x42ec46382831ab2) (w 0x17e440983b71e7a 0x3a2a53ac29b1302 0x225c53a87e906da 0xedc009800d002e)) (q (w 0x3a2a53ac8131e7a 0x4c00680171ea2 0x7c40d985169887 0x31440fc840701c2) (w 0x1940398897103a 0x393425c84bb0e46 0x14b409d84650812 0x16ac68c88771ce2)))))) (q (q (q (q (q (w 0x310c3f4830914fe 0x10d427f90890d5e 0x42ec463828309b2 0x5c0068a750fba) (w 0x204c1db8f3d0026 0x29d614d89810bf2 0x86c14a83731955 0xedc85d82a1042e)) (q (w 0x226c14d89810bf2 0x1f0c4098f3d14ea 0x204e0098017001a 0x87410b82951485) (w 0x290e09c85169303 0x1dc453ac7a907dd 0x15546634c438ab6 0x331e313898098a3))) (q (q (w 0xa1c7a580950601 0x225c3168373050f 0xa6c10c8217052a 0x3cf440988a90603) (w 0x87410b8ee29d17 0x3b8e79e88131152 0xdb450b83090fd1 0x225c3fb8a590efe)) (q (w 0x3400b806520b2 0x285a52cc1130026 0x88c52587ef0c12 0x296431688968c13) (w 0x3b8c304873b02f6 0x44c79e88131152 0x87410b8ab694b3 0x345b686aa956f)))) (q (q (q (w 0x3b8e79e8013002e 0x22a452c83011135 0x39ba180cf3d1026 0x1f1252cc21d042e) (w 0x5c4638cc70c92 0x204c4548013001a 0xa541434e6f9e7a 0xa1e14d8219042e)) (q (w 0x5142ea90b11171 0x1fcc3a081751f9e 0xc2450b877b0efa 0x5c143836d0fd2) (w 0x18b40898013001a 0x206c52c87c50f86 0x5c18086471d16 0x204c4548013001a))) (q (q (w 0xe7485843019e7a 0xdb414348b98c42 0x22a479e88970c5a 0x2dd41424a599026) (w 0x1dac1778b1117c6 0x2c241dd83b91066 0x85c58386c5155e 0xc2445e88a30432)) (q (w 0xa1404a881c955f 0x3400b82ef05f2 0x86610c82170026 0x19fc02385fb17f9) (w 0x203c1a5852702f2 0x26344c48a4b16ca 0x1e5c3cc879b0f3a 0x86453b83d50216))))) (q (q (q (q (w 0x22b40a28a7b0776 0x1abc344908909fe 0xdcc40d8309155e 0x228c44b862d050e) (w 0x1f1473788c70602 0x204c4548f3d198e 0x4c0068a590fd2 0xedc85d4287802e)) (q (w 0x18b410c45fb8536 0x3cf440988a9112e 0x411473088588433 0xc2458a811917f6) (w 0x11c169909b17e6 0x27d41a6817502f2 0x1e6c3cf898d16ca 0x3400b83d30f2e))) (q (q (w 0x86445e88a30026 0x188477188b88433 0x5bc79e88131152 0x16ac67c8cd085a7) (w 0x5143ee86f50d6a 0x22a42fd82190276 0xb4c1808f3d1026 0x4c0068017050e)) (q (w 0xa6c1e490ba8433 0x1fa414382d31e7a 0x4c00680170432 0x15d428d42198506) (w 0x41c0888877050f 0x8646d688b08537 0x4c0068017216a 0x86c14a8caa85a7)))) (q (q (q (w 0x2db444d82a1042e 0xc84009800d002e 0x5145f59084842f 0x422427f88ad081e) (w 0x1a9431687c71146 0x201467d836d0fd2 0x22c437c828305a6 0x4c00688970432)) (q (w 0xfa414d421b802e 0x1dfc3f88329189a 0x1abc4d28833105a 0xdb43f483090436) (w 0x201410c88b119f6 0x225c141864905a6 0x206c009800d002e 0x3400b88c7042e))) (q (q (w 0x15d46e642178026 0x42e44c0421b8df2 0x3400b8217116a 0x6f445b42178026) (w 0x2f6c6808df5075a 0xda471b86330bd2 0x404a14dc5730df6 0x1bec83d8d01066a)) (q (w 0xd3631486a48603 0x86445882170df6 0x17440de90288bd3 0x15cc440902d0272) (w 0x17a414d83788bf7 0xa5421a83010bf6 0x5bc150800d002e 0x1bec5ef82d30506)))))))) (q (q (q (q (q (q (q (w 0xa6e10c88b1042e 0x15cc5d086611909 0xeb40de8b8085a7 0x2adc44082d3066a) (w 0xa542b9829b1152 0x85c37d8bdf0542 0x172a10bc2191162 0x85c49542198ace)) (q (w 0x360098017001a 0x277210bc4ed12fd 0xc246cf42958c5a 0xf941f18c068537) (w 0x1b0a169c00d0543 0x188c79243018c9a 0x19862cb852c8bd3 0x7123e3c62104c1))) (q (q (w 0x189c5634813814e 0x21662ba8512903b 0x28ba43bc13f1ca1 0x228e2ad85550b12) (w 0x22a658682211c11 0x22e600683e51d91 0x114c22c809509e5 0x25fe316892a917b)) (q (w 0x3e041f183e1117a 0x34233846d08e6 0x25fc22c49818f86 0x26042ba8139012e) (w 0xf941f183e10a2e 0x22e43e183211f02 0x34239846708da 0x22f42e185129173)))) (q (q (q (w 0xf8c1f089ed08a6 0x11cc7c0862d07ca 0x206c006846708da 0x32d428c48b99172) (w 0x24aa45ec5530abe 0x373a45cc7c31172 0x297480e497f86e6 0x1f7c55449819312)) (q (w 0xfac0a290991302 0x175426c888f07da 0x27b645e840f0c92 0x27b452cccfb1cad) (w 0xf5c4e586290f8a 0x25fc40283731172 0xb4c6388ba51022 0x1efc239846708da))) (q (q (w 0x1f6c00683e107ca 0x27b63148ac69397 0x1ad437a858519a1 0x272c5ef8e570fda) (w 0x25fc4028373028a 0xf841f28ba51022 0x11b41698c711172 0x272e006847308ce)) (q (w 0x194840881f18c5 0x13645548b210fc2 0xf9c64987db117a 0xf944bf8805081e) (w 0xb4c63888b907c2 0x34239846708da 0x29644e587e90626 0x11cc233846d06e6))))) (q (q (q (q (w 0x2c5a40fc7c3001a 0x272e16385f5057a 0x341252cc5d51e25 0x1fbc4c9880f086e) (w 0xd2c57487830f0e 0x19943bc8811028a 0x1fa412086110612 0xf8c2f48ee70c46)) (q (w 0x11cc23682d318e2 0x22e440f881b086a 0x1b044f687c50c92 0xf9c00683e108ce) (w 0x2abe7539084886f 0x2f2c2c28f6d0ffd 0x1a6412086730de6 0xdb44f789eb053e))) (q (q (w 0x103c0a287e90792 0x18da14fc13b100a 0x2abc14f8e0b1eca 0xf941eb8437100a) (w 0x11cc23682d318e2 0x1b044f687c51172 0xf9c00683e108ce 0xe7214fc81f1036)) (q (w 0x154c53744379e6e 0x33443568585108a 0x2f7c72b86b50dea 0x31c440f8437100a) (w 0x11cc233846d05a6 0x405231bc8b9001a 0xedc85d86b5053a 0x1e2c7698e670afe)))) (q (q (q (w 0x356c0a287d3215e 0x204431b836d0fd2 0xf941f083e7041e 0x10dc402840f1036) (w 0x22e440f829f0fb6 0x119c23682d318e2 0x395a14fc00d08e6 0x216452146379b4a)) (q (w 0x1ac4c046ad9eca 0x147c4088aa7088a 0x4a4413882d0cce 0x160c36189bf132e) (w 0x1efc28985170aa6 0x1a241f283e107ae 0xfb41f584fb09fa 0x103c72b84d9111e))) (q (q (w 0x119c23682d318e2 0x1f6c324800d08e6 0x41d23dfc8b90d1a 0x147e346851f028a) (w 0x27b43e286ad0f7d 0xf9440f829f07ce 0x1efe006846707c2 0x13641a58f590cf9)) (q (w 0x1ab44088e57028a 0x90430887790cca 0x17a477386230fd2 0x1f1432487bf100a) (w 0xf841f387db13da 0xb4c63883e507c6 0x34239846708da 0x1a4440f88b9086a)))))) (q (q (q (q (q (w 0x147c3f645e9853e 0x376466888110b0a 0xf5c26c86b50dea 0x17a421b8805053e) (w 0x11b41698c71103e 0x22e4006847308ce 0xf8423985e90c6e 0x341f2846708da)) (q (w 0xf5e495829f8f86 0x17a627d88710a45 0x18de2ce81ff0729 0x149a356c5951b6d) (w 0x1aec80847bf8d12 0x1e8458890668fd3 0x207e7158ac6900b 0x4b428b485988a6))) (q (q (w 0x1fc04587dc90e3 0x260608587029173 0x10fc39b8e670231 0x32a462447378686) (w 0x3c14f49978baa 0x16442738e0f0032 0x1be42e588b70ba2 0x26fe03e8c58853f)) (q (w 0x290e6cc8c0f0a2d 0x264c75a4aaf8682 0x1a1c3634ab79496 0xb341dc88a2962f) (w 0xf541e785bb0b72 0x3adc7a48ae49147 0x2dd6680888096db 0x1a5c24a8d030d49)))) (q (q (q (w 0x26b628a851b135a 0x40f24b3c64b12cd 0x2e8609e8b8196e2 0x2f6e038806b1d51) (w 0x133c5f9c55b0b75 0x161c2c49048899f 0x1e7c3f585b517f6 0x3f2a5fec7411622)) (q (w 0xfec6ba4c07807e 0x3a425a80de981f 0x2aa455b87e09893 0x2b5c5a181789927) (w 0x303c6bc4ca9828a 0x32ae2d18d64981f 0x1c6265ac2f51d31 0x5e2663c589098a))) (q (q (w 0x33e603582471dc2 0xc9c680c68b1349 0x1fdc3f9877f105e 0x1b22681c6491aa2) (w 0x42c7244da59066 0xfc01d85169beb 0x1c2c81e4e0989fe 0x210e42185329c57)) (q (w 0x173c2b385711b89 0x12dc77b4dc58b96 0x13fc66985310a8a 0x184425e852c9c6f) (w 0x1ac0268178897b 0x15f42b6800e9caf 0x2a962128aa49cdf 0x3ee07980fb0389))))) (q (q (q (q (w 0x145a745c111065d 0x193c3644ea78a02 0xb0e0fb82c29d53 0xe3e0e3838f039d) (w 0x42a275ac58f1ac9 0x264c5654ec98bae 0x20bc680832c9597 0x35443fb87f30efe)) (q (w 0xff44384d018c92 0x3b862b6851490e3 0x1452143c129050d 0xcba771c503024a) (w 0x33b48504f138552 0x41042194ced8bae 0x2be2219c009011a 0x2562792c3090222))) (q (q (w 0x247a794cdfb19f6 0x34940c685150066 0xa1e1028575050e 0x2eca48fc1ff0319) (w 0x1bbc37583550c0e 0xd543784bb38b2e 0x3794500866119e6 0x1be46cb8bb30d2e)) (q (w 0x160a5d9ccfb0b2e 0x1a4a79ec46508de 0x25441f46938c4e 0x3d261ea88c905f2) (w 0x32e0658419001d 0x1514258848d1d29 0x3d4684888ee9e97 0x262473e880d0a51)))) (q (q (q (w 0x286428a480d828a 0x36aa73ec5530abe 0x276c3544dab8802 0x13ac2728e949eb3) (w 0x3de63328d7a9edb 0x23227c0c9db0d55 0x8240c64fcb9e6e 0x404e37c8f58a023)) (q (w 0x2c1a7cbc6f91f2d 0x1a6c5bb4cbb9976 0x4056336861696ef 0x317280ec48d08b9) (w 0x146a814c7ef1326 0x26241f487df1b92 0x103c26c8527111e 0x404c47688f10baa))) (q (q (w 0x361c464488f8c92 0x223c82cc8e92083 0x3f2c475813b09f2 0x23a41fe8f1ea0f7) (w 0x20bc3618689111e 0x39f41f48c4d0fe6 0x23ac09d907b0a2e 0x404c4768fcb11e2)) (q (w 0x7f40c6488f8c92 0x3f2e51288c89cfb 0x23a483dc62d0d49 0x365447685850fda) (w 0xedc1bc85cd0dea 0x23e41a185f90bb6 0x17364ed885d028a 0x41ec4898beb1545))))))) (q (q (q (q (q (q (w 0x173442e8379028a 0x1bd435a834313b6 0x23e46fd85f911f2 0x42066cb88348b9b) (w 0x176c2e688f1086e 0x232221bc8f90dea 0x10dc477834d869a 0xd3221bc8f90dea)) (q (w 0xc7a2e6c8f90dea 0x3a541c98d8f02c2 0x333c2bd856b0d42 0xde414a86232032) (w 0x1bd435486a50d6a 0x26cc2e684ff11f2 0x1a843028530852b 0x1ad414a834f06aa))) (q (q (w 0x23e437a86a90d4a 0x406214ac5cd09fe 0x168474a8ddf0af6 0x173414a8d951ee2) (w 0x23e437a86b509fe 0x3d8c21b88e2852b 0x23e414a88eb0dea 0xd3e1e488e2852b)) (q (w 0x1fd214ac2951191 0x2d5c7ce443793ea 0x584853453189b6 0x4e22e6ccd302ce) (w 0x5a41bc46058012 0x48c8114b5782ae 0x3a344f48b750bf6 0x39342e745fb8df6)))) (q (q (q (w 0x1ab62ca86ad0a5a 0x27a647e82f91811 0x4ec4f24e4d852a 0x1e5c4c6859717ba) (w 0x192428e8b0907aa 0x337448589a493cb 0x29743f789931a3a 0x175432487970f32)) (q (w 0x2c0435d8f6c9217 0x242c1e783b71b66 0x20fc4f282f705e6 0x188c47188f11c9a) (w 0x23cc47288c91ec6 0xd3435288ef052a 0x37946798660869b 0x27962cb890b8d2e))) (q (q (w 0x28622d9cacf0b65 0x15343504acf834a 0x153607980f70a5e 0x152471b80fd0d41) (w 0x13fc2a685150a2e 0x25ec2dd4e378bae 0x33ac6d7843092f7 0x3e760b0881a9c9b)) (q (w 0x4066038806b1629 0x7b40d081970b05 0x36c03c881b1e3e 0x12347a580d3010a) (w 0xa54360830501a7 0x8d482b40db91ee 0x3d4c6108edc9037 0x3b760ab8d649843))))) (q (q (q (q (w 0x3a52778cef10de5 0x267c4c350858ada 0x23bc1e8883ea113 0xa542a98d8b09da) (w 0x3d2c2a486ef076e 0x23b26c5c8f70b86 0x5141a750a98ace 0x20fc47483b716a6)) (q (w 0x3a547b684e11be6 0x21742e1848d2152 0xd3e47b88ed2026 0x2d4e25984af2111) (w 0x3db621a8cf31b59 0x1bac7b68d8b11d1 0x3a542a48daf19d6 0x170c1a788eb16a6))) (q (q (w 0x23dc2468f4b11da 0x34c4ed818c869f 0x2f6a069c1f70252 0x1f844c98b21162e) (w 0x244c58bc5bb0fbe 0x25e45174d8b91e2 0x23dc80088e29edb 0xdb46e78d8aa003)) (q (w 0x239480088e91192 0xa541a785530986 0xc126c5c8e311ee 0x4a455080db1e46) (w 0x1b041a785af1e7a 0x362c42e88f7052a 0x23bc447818881b7 0x1c1406d83df08a2)))) (q (q (q (w 0xa543608f3d0252 0x238c28e834f0b5e 0x23dc6c58aa110ba 0x12347e584ee81b7) (w 0x36c47b834f0b5e 0x36e47b8d8b1542 0x23ba228c48d2109 0x151c2a98d79183a)) (q (w 0x130c14a8e9509de 0xd3c2d7848d11ee 0x21745fe8efe911f 0x21ec44781072082) (w 0x23cc47284ef08a2 0xd3c2d7848d0aa6 0x389a228c0db11ee 0x2072447cf4313ee))) (q (q (w 0x20766bc83fb0d36 0x154c271888f107d 0x23c2447c34f08a2 0x7e41d78c2117a6) (w 0x19403588c90232 0x5140bc8175212e 0x27de0d2889b11ca 0x26244fb80d310b9)) (q (w 0x16ec3f587df1622 0x130c44788e9060a 0x12cc06d8f4b0aa6 0x114479e84b5095e) (w 0xa54360834f0b5e 0x328c6da40d391ee 0x12bc6da40db891a 0x34c06d88ea860b)))))) (q (q (q (q (q (w 0x36e1a785af1e96 0xd3e32386491ea1 0x203c1e78bc50cf9 0x1b24419882f0f42) (w 0x1aac7048b57069e 0x130c44d816108e6 0x35946d785490aa6 0x36c2a3852d089a)) (q (w 0x123414a83051d2a 0x3d2c47b80d311d6 0x16bc6a484ee81a7 0x1404234846f01a6) (w 0x11bc2c78e7081b7 0x23243518e2c860b 0x51410085cb11c6 0x1eec58881751042))) (q (q (w 0x41c18288eb0876 0x21747ba851507d2 0x17e426188f72026 0x23a4234846f09e2) (w 0x23bc06d88ed1a92 0xc1628080d30c92 0x36c4768cfb11ed 0xc16182864911de)) (q (w 0x10244898ad511d5 0x36c4768d49060a 0x1404069864911de 0x113c6d643058bf2) (w 0x11363148dac869f 0xd3c227c4071192 0x3dd42808d5f08d2 0x32043fa434f81a6)))) (q (q (q (w 0x144c47783e9189a 0x23dc1a788ed01b6 0x140406984c3060a 0xbdc4a48e9c81b7) (w 0x202c41786850cfa 0x192462687ef0fe6 0x144c1fd83e911de 0x239447684ef0ab6)) (q (w 0x14dc23780d30986 0x28aa182c50108d2 0x20fc3248c4d05f2 0x130c6a484ed11de) (w 0x357c234844f01a6 0x34c2808f7507d2 0x36e06d88f7060a 0x36c182c29511ed))) (q (q (w 0xd3e26f85b681b7 0x1152227c0d31815 0x13b46d944518102 0x2360468d1488e7) (w 0x3162182c6c10609 0x187c72f458f80f2 0xfec52948218bae 0x27de0968b86911f)) (q (w 0x202a529c12d1719 0x2a8647e86492116 0x177256ac6b3145d 0x4a452d4b579326) (w 0x2e1e0998fe694b7 0x36f454e80f307c5 0x13fc6594b8d9b6a 0x2ff60b38f9c978b))))) (q (q (q (q (w 0x181259ec56d1679 0xf42a846058022 0x15b47a3403d8a26 0x30862018c54983b) (w 0x1c8a640c0b701c9 0x1aec6684ca380e6 0x362e2028c549a2b 0x1bbc70b82e91585)) (q (w 0x2e3451c4e2d8d6a 0x16ac74ac4ff1abe 0x226c7a3c5531e47 0x59e0b384269e97) (w 0x3b42213d0191655 0x35844644f5194ba 0x3d2478685de9f3b 0x20cc41687a10fe2))) (q (q (w 0x23e42ea86490d92 0xbc22e4305860a 0x23bc4be83fb2046 0x30447a58f9d060a) (w 0xd32182c9b309fe 0x2b0453c434d8df2 0x2c445538175020e 0x2aa426c87eb0fc6)) (q (w 0x4ec7a589b310ba 0x2a74204834d11da 0x2b0647488f71b6a 0x192433e90291015) (w 0xff48498c689e1b 0x23841bb88749e93 0x18542258ec89f3b 0x175c313827104f2)))) (q (q (q (w 0x260608989809f97 0xe2e1c582b71fc9 0x127a4dfc4e9137d 0x444442482b9056) (w 0x941f74fe590ce 0x148c34687329fcf 0x1cce52e89890a52 0x400620180a5093d)) (q (w 0x2a2a73fc4231cfd 0x142455c50858a12 0x140c58286a09573 0xa7400b85d70626) (w 0x49419f4b05852e 0x8e42f882c52113 0xc4c2eb825b054a 0x1a8212dcb05002e))) (q (q (w 0x3cc07c83630dd2 0x175c12d86130626 0x17c4162833e84b7 0xd9c152508b8472) (w 0x5c582825b2116 0xf8212dc3130bae 0x8ec582c5f31512 0x184c308825f07c6)) (q (w 0x424e006825b0bae 0x8ee582823b07ad 0x8e4845850f0be5 0xd8c3748bb90d42) (w 0x8ec12f861500be 0x3412d83130bae 0x186c46f4239a126 0x8e611c825b8c3e))))))))) (q (q (q (q (q (q (q (q (w 0x31d2374c57b0db1 0x52582c2f305ee 0x1ba23f4c66d0fd2 0x17ba7bbcfdb1eee) (w 0x424e32d908b9dee 0x8bc7eecfdd0549 0x37c630f8df106ce 0xdbc30d899d1605)) (q (w 0x36124cec05f04be 0x6c630f81b1045e 0x175c1eb90930029 0x97c00683671fba) (w 0x11aa1b3c3d700be 0x16f4070849d092e 0x1bf2235c5c10b7e 0xbb4181846b1fb6))) (q (q (w 0x1bb434f8319054a 0x2ee47d083630de6 0x5411c85d7047a 0x6c44ce805b00ae) (w 0xf5c12f805f001a 0x3dda235c3670c0e 0x340d882390bae 0x3e8400a846b0cb6)) (q (w 0x17061eb805f04be 0x16fc2de84011055 0x1bcc37685c10dfa 0x6c411c85d71f42) (w 0x97c02f899d001a 0x11ac32d83670c0e 0x6c61e483d7002a 0x127424b84911055)))) (q (q (q (w 0x15f430243678936 0x11ae34f90a30a26 0x2ee41bf865b1a61 0x3bdc23583631e76) (w 0x5412f800d0472 0x6c60d883d700be 0x17c0d88ef71be1 0x6c61eb825f001a)) (q (w 0x97e12f84291aed 0x3bdc8458dc71d91 0x34c224dc61b0bae 0x3aba24ec49d092e) (w 0x283a2dec5670ae2 0x4b449545bf824a 0x10cc11e45c1823e 0xb3423e8a2e9057))) (q (q (w 0x30d41ea83cf0d92 0x1eac125447d98ca 0x1af47bd4417882e 0x186c67646bd8d2a) (w 0x1db60a9876c8f57 0x92e1a4824b0695 0x1abc3438da30de5 0x283e1f6843a933b)) (q (w 0x2c0e2b385711049 0x3a42676c19903e1 0xac4244461f8c3e 0x12262d18edc8563) (w 0x16fa5c3c135170d 0x8047eb45bf825e 0x36162b890249aef 0x85a6d1c62b1f65))))) (q (q (q (q (w 0x1bec5ba42178402 0x371e2cd8f9696eb 0x2cf25a9c5a716a5 0x16b45fa4b3d8a02) (w 0x37c60998e8297eb 0x105a25ec4250979 0x7e45da441780a2 0x368e6d18f8c976b)) (q (w 0x3ce2663c40b198d 0x11ec3eb4e838216 0x28ee25a8a3a8faf 0x147a67cc14119f1) (w 0x30bc23e43dd87ba 0x844163838e88fb 0x23d483984628a3f 0x3a4600783d6985f))) (q (q (w 0x2eea76ec19b032e 0x14e43634bbb8526 0xffc2f94f398d62 0x26fe05489be9e77) (w 0x37aa7bbc5971b6d 0x12a46dc4f8d8246 0x5144c48d5b0a4a 0x14942c484169f2f)) (q (w 0x1daa20bc1451ab6 0x12041804fb3a032 0x3f5e65c85f28603 0x35fa7eec235080a) (w 0xe2c0f850258746 0x42a64d48197038a 0x42c616882d70c05 0x86285ac4030081)))) (q (q (q (w 0x18b41bc42198b26 0x5bc1a18dad19f6 0x76435645938642 0x36dc6798d610de2) (w 0x165c37c8a010a5a 0xde427f8dad0c46 0x5bc190834319f6 0x28064d988748d5b)) (q (w 0x173a2c9c5930d59 0x7642e746ad96a6 0x33cc75186f116a6 0x36f422485710ace) (w 0x231c74a8db5153a 0x36b414a85970df2 0x2d4e2cb8db48893 0x1bac6d68dbd19e5))) (q (q (w 0x35865a986f90b2e 0x1be46b0841f19a1 0x35862328b530b2e 0x112650085930891) (w 0x164e2cb86f91b09 0x2ecc224c449121d 0x37946d685930862 0x165c2328b531ac2)) (q (w 0x2794065852c8b27 0x1bbc37886970d76 0x1be46d68cfb06aa 0x165c54e84490b2e) (w 0x12342e74355918e 0x164c1aa44498b96 0x164e2d78f2886ab 0x25ac857821b1125)))))) (q (q (q (q (q (w 0x41ec352893f0c46 0x5141b988f90df2 0x243c1aa894d1f3a 0xd56470859306da) (w 0x3a5a2c9c369077d 0x1be423948c78df2 0x23e62ba8d6888e7 0x279628085671a91)) (q (w 0x338a500c42f04c1 0x66c7784b5399c2 0x16943774bb38d76 0x154c6904ce38d76) (w 0x1a7c17c866513a6 0x76413688530de6 0x1fb42c28aeb03fa 0x6240c687950276))) (q (q (w 0x24fc17384d91752 0x25646e7896b144a 0xdc64ba837106aa 0x634575cb6915d5) (w 0x3b5c2f74b69830e 0x39848224ba987ee 0x46458a870d1ac3 0x3a5e1ba89749b0b)) (q (w 0x3a8e280856713a5 0x7fc48f8aeb030d 0x247e74b8959025e 0x2bae74b812f16d1) (w 0x4bc4fb8031072d 0x4bc1b888e096d3 0x31ba1b8caeb03ee 0xdc44a684ff0912)))) (q (q (q (w 0x16bc0978aeb03ee 0x7f43b64371923e 0x1db6189835e8913 0x116a48fc57f18d5) (w 0x87c5404aeb883a 0x2fca540c649067a 0x16242c3846317ca 0x108c66548dd91ba)) (q (w 0x31ae3108d4497e7 0x3372665cc090d09 0x28ae32484d11456 0x367a62fc40b18bd) (w 0x426c46e430f861e 0x1e7c1218d4593ea 0x51417983d31052 0x5146a2879e8487))) (q (q (w 0x1e5c3cd8fa91053 0xa5447288f3079e 0x3eaa6a2c8e3028a 0x3b5e1e78e97828a) (w 0x26344c48a930691 0x12a479c84629527 0x384c54989930c9a 0x1e5c3cc909b160e)) (q (w 0x3b5c6cf83cf0d16 0x51414a88e511e6 0x100c28d4ed791c6 0x1be47b188c89de3) (w 0x3b5e809885d1dae 0x21ec40288331349 0x42647c586af0436 0x1be47b188e3028a))))) (q (q (q (q (w 0xa54809885d11ca 0x23c476b844d11de 0x18b46d6444d91e6 0x3b5e3118dac900b) (w 0x1374391444d889a 0x113622688c89f17 0x23ac402834d11d1 0xc121a6c8c9089a)) (q (w 0x34c20f88f10842 0x32c6b28e950ada 0x42cc6da90b31136 0x17dc24c8c0a860b) (w 0xfdc227845d04f2 0xc163168a11060a 0x2ff416985070a5d 0x113e0478cc2889b))) (q (q (w 0x2bc421085ab0899 0x18b4227844d97fa 0x17f43339048900b 0x1e844c98a5d18a2) (w 0x344c40a880b1012 0x116447884090baa 0xbe4226808f1b42 0x2014274848b107e)) (q (w 0x23b447288f308ee 0x23bc324862d069a 0x23c2226c295060a 0x107c0658c3701b6) (w 0x23c226862d1136 0x2016859852c81b7 0x36c723483f8d36 0x201206dc62d011e)))) (q (q (q (w 0x20fc72f82d30a0e 0x2b8a283c62d083e 0xb4c2828d6501fa 0x42cc6da84210196) (w 0x113406d8507199e 0x341a06dc89b060a 0x16ac56043058d46 0x2ab447140db81b6)) (q (w 0x309c474444d81b6 0x238c70e88ef089a 0xa541a688ed01b6 0x117206dc8c91e96) (w 0x41c032851b01a6 0x23ac0a2817502f2 0x35bc3b840d381b6 0x1e7c3f588dd089b))) (q (q (w 0xeec06987411622 0x2ab44718d450772 0x23ac14a88e511e6 0xfa41a688ed01b6) (w 0x29da282c8c90c5a 0x146c517810705ee 0x39cc4ca85530ab6 0x355c6a283b90776)) (q (w 0x23cc4718145198e 0xd34476829511ca 0x23a41f480db11d6 0xf2476045078a0a) (w 0x146c43d869f170e 0x2c5c2a9855f0a26 0xdb4478891309b2 0x23a42838e4b0686))))))) (q (q (q (q (q (q (w 0x23941f488c90a0a 0x23b406d88eb052a 0x244c52c4505869a 0x387472588ef11e2) (w 0x141406d88eb052a 0xd3447684d9086a 0x39cc4ca45079192 0x462402c3bb0772)) (q (w 0x20142ad855f16da 0x5d40bc909700d6 0x23cc3e68b650f0a 0x5146ab8cc711ca) (w 0x4661a688ed052a 0x40f4554855b0ee5 0x462402c79b0fc6 0x355c4028aa71cf6))) (q (q (w 0x238c6a28145198e 0x239447984d90a0e 0x23ac1a688ed052a 0x1ae208cc50501b6) (w 0x1e143e68e491712 0x13f420b8e388a0f 0x23bc3248c4d0a0e 0x18b45a280d307f6)) (q (w 0x23241dd8179212e 0x23944718d45028a 0x23ac1a688ed052a 0x464474850501b6) (w 0x1fc43c28b650f9a 0x232408c88e9155a 0x105e1dd844c81a7 0x252455688e31a8a)))) (q (q (q (w 0x232408c88e90c92 0x1f8c46e882d0f36 0x34c47988e5052a 0xd3447680db11d6) (w 0x35141dc84168233 0x4644778e1d11c6 0x34c3cd87e311ba 0xa5447288f31192)) (q (w 0xd3447680db11d6 0x34c820885c81a7 0x105e0fb818c8233 0x276c032887b1432) (w 0x23bc84180d310ba 0xa5446487790c52 0xd3447680d310ba 0x31da08cc11911d2))) (q (q (w 0x123c415444d8abe 0x34c456388590582 0x276c42e45059d92 0x416442e450781a6) (w 0x2d5c2f046b981a6 0x110c58587b30fde 0x3cdc47889130baa 0x286426c86491192)) (q (w 0x10d408c80d310ba 0x23b406d88eb0d72 0x20ae4778295069a 0x3c7c6f684f913ed) (w 0x7dc0c681870276 0x136422187b11312 0xd34476887b0232 0x20ac5ca891311e2))))) (q (q (q (q (w 0x10d406d88eb0a0e 0x34c42e8a190d72 0x157c08c8b208a0f 0xd3447682950a0e) (w 0x420c4778b951226 0x23b414a843509b2 0x141c06d88eb069a 0x34c42e907f0d72)) (q (w 0x161c27d89f281a7 0x4662d8872281b7 0x23d438690191ff2 0xd363348d20852b) (w 0x1a5c27c8cff0de5 0x1ae635a86fc8a0f 0x16e2415c6651ca9 0x11f42dd483f898a))) (q (q (w 0x425c1ed48598abe 0x8d431a485d8a52 0x1caa31ac5ef0bea 0x504795487b8776) (w 0x167c0fd8e889137 0x238e2378d149193 0xe52069c0d311ed 0x37c24884ef0962)) (q (w 0x1e605b807901ce 0x1162254c4a90bf9 0xac49345fd80c2 0x23a635d86ee91cb) (w 0x412475c1531b35 0xa943e28501071a 0x2f405d80b718c6 0xa92082c8b503d6)))) (q (q (q (w 0x2ec6318b3d0722 0x29c45a80bd03ce 0x16b4631438d8152 0x7c4476d08f0723) (w 0x704082838d11df 0x6d40fc80a70142 0x29c45a8eb30152 0x35606a84c0820b)) (q (w 0x15b40db80c318c5 0xbb406c84c0836b 0x77c02f805d0ce2 0x6d45cc87c5002a) (w 0x28408281f90176 0x35206cc19b0152 0x12bc07340d580ae 0xba416d80d500c6))) (q (q (w 0x5406c81f305c2 0x2e640e487c50336 0x28405481f9036a 0x1f9a031c0bb020a) (w 0x23b403140d58ada 0x16b40f840638152 0x18c15281991d66 0x318c05e80a7116a)) (q (w 0x2a40fc810501aa 0x2a40fc88ee80c7 0x48c3e280b70366 0x22d475980a100c6) (w 0xbcc5174063814e 0x3668478c6281ab 0x2f409181c70afa 0x4160cb806303f2)))))) (q (q (q (q (q (w 0x39424684b118c5 0x7140e3838b0a8a 0x4140f68123116a 0x4160cb806303f2) (w 0x34a0d9caf31551 0x1ce41d2898d1cce 0x37c03281791d66 0x21ac85489051286)) (q (w 0x7a40af816101f6 0x41409d88eb03ca 0x18c0fc88b5076e 0x4162a2839081f7) (w 0x4140f880bd01b1 0x3cc0e3857d03f2 0x3ec0cb806303f2 0x15142be8c6281b3))) (q (q (w 0x65c0f580bd03de 0x48c0e3410583f2 0x18c0fc80d9020a 0x1162031c0fb032e) (w 0x32c41eb40d99e92 0x4162b88ef081f7 0x34a0dac15b1961 0x5341eb41c18f2a)) (q (w 0x77e2d088e28393 0x7a6099812307ad 0x2a720f5c1331371 0x7ac1eb42db82c2) (w 0xb8627f8a0b05b6 0x1aec2d0819d146d 0xba62b88a1a833b 0x34a1c6c161136d)))) (q (q (q (w 0x352c76243398672 0xc34740439184c6 0x5ac0b183d68983 0x1f161b8887482c7) (w 0x2bba3f3c02f08d9 0x386426c85150aa6 0x415c2808d5d11fe 0x33bc36e89031d42)) (q (w 0x191c24a8dad1e8a 0x3bd476485f1121e 0x186c2eb8297045e 0x3b2245acb951b52) (w 0x186c2eb88eb9e12 0x16c0dd884091db 0x41c217893b0c0a 0x117428d8e9511fe))) (q (q (w 0x17b4331848f0932 0x154c2a841bb913e 0x140447f839b1926 0x6ec2f7908b07f6) (w 0x9ac13c8275152a 0x240c48788ed043e 0x1af47bd8cef0dc6 0x175c6d689dd1e8a)) (q (w 0xddc6d4889f0c36 0x2e541b980d31f36 0x8f447641bb916a 0x6ee0dd88ca84eb) (w 0x621cdd08707a9 0x126469845ed9572 0x175c7e68ad3080a 0x42c3ea46bd8c36))))) (q (q (q (q (w 0x18142a7489f8652 0x17c0d8908f03ea 0xd4c1eb8d3700b6 0x1b8c11c87050d7a) (w 0x175c06286dd0dca 0x6c66d48f450c36 0x6ec0d8861b13b9 0x153e2d28fa48363)) (q (w 0x2c243cc868b16fd 0x23b634586c4916b 0x23be6d486f911a9 0x23a2478c35512b1) (w 0x6c447748e98b22 0x23be4ef86c48363 0x151e35f85471ab9 0x6c60dd8e1d0361))) (q (q (w 0xf5a0ddcafd0a51 0xa5235fcfd31732 0xa56089810b15ea 0x23ce39d89931291) (w 0x44c30487b31589 0x32da47bc07107da 0x33bc1f487e10ba6 0x161437185130b72)) (q (w 0x174e3528e9509fe 0x2104734805b191d 0x95c49d86650c2e 0x41c78684650916) (w 0xfa4203849707ae 0x10d42898d5f0a2a 0x420c43e8f8d09b2 0x41c40ba4913920a)))) (q (q (q (w 0x146c588877f020e 0xe6c1f4881505e6 0x3143328f0d0cfa 0x174c48089130d36) (w 0x243c3248c270aa6 0x34c484843f001a 0x1de442f8dcf06e6 0x13640d889050c46)) (q (w 0x188c4ee8e4b1206 0x444520887c8ba7 0x2544204913820e 0x256626184df08b6) (w 0x357c4538a5105a5 0x1fac2db85531472 0x30fc2c284ff1622 0x3a82453c41f12b2))) (q (q (w 0x19422d84b10b46 0x4ec48988a702e6 0x107c27f8ddf187e 0x217c1ce890118d2) (w 0x34c48186230ef2 0x174c47f8dcf06e6 0x368475048a79c96 0x13fc608827119d6)) (q (w 0x1a946e78cbf083e 0x423c74349138c46 0x20c30b845b08b2 0x35a47c683d704ae) (w 0x2bbc2a9855f10fa 0x2df4577495992b2 0x3d9c01e85530a22 0x23d24cac6bb08d2)))))))) (q (q (q (q (q (q (w 0x1dfc0ba832f0446 0x20cc5f281111622 0x15b43648aef10fa 0x14dc4ca85150aa6) (w 0x24143248909087e 0xfd480e8512932b 0x34aa4cac9951d42 0x25428988410aa6)) (q (w 0x241432489950896 0x26e617c839a932b 0x331433284c31082 0xf940628ea1089e) (w 0x265434d85030a02 0x24044ac84230836 0x229c48786491226 0xdcc06985d311fe))) (q (q (w 0x240c3bc8dcf10be 0x6c44828623001a 0x3cb47dd444f9c96 0x113e76b844e8ba7) (w 0xf5a453c4912119 0x232a489cd691f1a 0xff41eb4959889e 0x161c4cc499588b2)) (q (w 0x4a414349f78d62 0x2314538818c850f 0xdbc67d4a0b86de 0x2866227895910b6) (w 0x1a4434488ef0651 0x23b6476832891df 0x174a50dce2f12b1 0x257c4694a3785e6)))) (q (q (q (w 0x1dfc1ea82f30ba6 0x233446d87a11622 0x1abc46345d38222 0x19242e988330d8a) (w 0x231e3108dac8ba7 0x235c43c85d311a2 0x286422789590362 0x174e50d80d30436)) (q (w 0x17ea50cc4eb1d5d 0x1bec7188ec31c6a 0xd54761883511a6 0x113c4ac81b10ba6) (w 0x17ee1e38b9a8ba7 0x3ea50dcb4f1069 0x317c22240fb82c6 0x18fc4548fe094b3))) (q (q (w 0x1dfc4c983d5079e 0x29643dd87b30f42 0x192447b84d91d06 0x3f82538cc270aaa) (w 0x264c1ea83cf1292 0x19243dd87b30f42 0x42c3898172955b 0x2ab452c813f061a)) (q (w 0x23dc26c8a710442 0x1c4e61385550c92 0x25243428fad11b9 0x2c444c9880f0fd6) (w 0x2caa52cc73b0e7e 0x42c0b89019198e 0x1dfc51b83d494e3 0x23d446e87eb0f42))))) (q (q (q (q (w 0x28de32488f702ea 0x1cec52c8a4b1cf1 0x15543898a71146e 0x1c4e3248c271ab2) (w 0x234c26c80ad11c2 0x233446b885b11a2 0xdbc22781b111b6 0x28de4ac836901a6)) (q (w 0xc2c5838fe11611 0x19241948e790d16 0x3abc82187c094b3 0x394402189130ada) (w 0x1944668435107a 0x1c344fa88dc955b 0x389c033879f1573 0x44443c8a8f155a))) (q (q (w 0x236c08381130216 0x25247d74067919a 0x1e6441988dd07aa 0x1df4525877f13ea) (w 0x1dc44798178955b 0x252463a48f391ea 0x23cc46e87e11326 0xf541e782f305ee)) (q (w 0x5e447a88dc91e7 0x1e6c3cf8b6513ea 0x2964089806711e6 0x2b44708649155a) (w 0x233446b885b11a6 0xdbc22781b111b6 0x18844ac836901a6 0x1c3446e4067946e)))) (q (q (q (w 0x10942d4853491e7 0x144c66f89b08a6b 0x365c6ce8fc51abe 0x113c0d884ff0dea) (w 0x420c43c49b180ce 0x48c560c8d1146f 0x357c28980fb1e92 0x3ee27f800d1472)) (q (w 0x27d4554835711a1 0x3ec2a986c91062 0x26c446b88e10c92 0x6c4227895900ce) (w 0x3ee622895880cf 0x34940a7808507ad 0x4a410188c5031a 0xd5e50d88d28407))) (q (q (w 0x20f41e08c0911f9 0x231684188790406 0x231442d84d90e25 0x236c4ac8b4f11a2) (w 0xd5c47088d3119a 0x6c446b806701f6 0x336456040fb889e 0x2d442fd88e1169e)) (q (w 0x34c00688d70626 0x17ee841885486af 0x6c403380fb06ad 0x2b62033c959089e) (w 0x3ee32487ef1326 0x23520d8c69b13fd 0x19e22785d300ce 0x357a1abc0870509)))))) (q (q (q (q (q (w 0x41c5a0444f9cde 0xfd42468eaa8ba7 0x11c025809e8e27 0x427c72486530e4a) (w 0xd2c4e086c90446 0x264c55b82af0e52 0x1e643ce898d1496 0x29ec1ea83bb0f2e)) (q (w 0x5141848343087e 0x27e18b90888097 0x398c28d813706f1 0x25661c18a2e918b) (w 0x26c61ba83970a29 0x2e2a4e4c5871391 0x16a46da49ff828a 0x264c4fd4a1b884a))) (q (q (w 0x11124fdc6490fde 0x26344c487b716da 0x320c39c873f07d6 0x10fc6638d5702f2) (w 0x92a222c1450686 0x29c43b18175131e 0xc241a1843f0ee6 0x263e0358145198e)) (q (w 0x3bc2560c44f1915 0x2372569c00f1cde 0x30b41ea82a90ee2 0x264c4fa8797064e) (w 0x1e0c3c4898d1496 0x1b1438a86c695c7 0x262461687bf0ee2 0x1ce415485891326)))) (q (q (q (w 0x32a45c589850e76 0x3924023805102f2 0xeec1dc8ae30696 0x5141a1843f14f6) (w 0x1c56089810b0612 0x2546ad8e21127d 0x1fbc4c480ff050a 0x16242c388530ee6)) (q (w 0x1ce410f82a905de 0x2614713903d0e76 0x3a5c0bc8ca91716 0x904724804700a2) (w 0x42c0a28343087e 0xeec38a89710226 0x372207fca7b0772 0x24fc27d891317ca))) (q (q (w 0x10c024806b15d2 0x40f4154870b0ee2 0x1e5c193817907aa 0x2634525874113ea) (w 0x3fc1a587830f12 0x5143118343087e 0x25c4089810b0612 0x17e438a81111126)) (q (w 0xeec0b78321015a 0x3fe0338a7b0772 0x2c40e781d50399 0x3fc7f640b18afa) (w 0x90a07fc067028a 0x10fc46e87710776 0x1e7c63241cf8686 0x90e39d87411326))))) (q (q (q (q (w 0x20a44fa83b9039d 0xd0c21f879f1d2e 0xc3e1dc830e8e2b 0x3a6238ac715079d) (w 0x2d1438a83bb1fe2 0x2c444c48179212e 0x73c3f587df0f16 0x5141878343087e)) (q (w 0x2ba620887229053 0x2bce07f897f01a5 0x27e257ac1c9030d 0x245c3b549f985f2) (w 0xeec1dc82f70052 0xf3c1ea8329064e 0x1f7c3d0877f1312 0xd0c21f85b90fd6))) (q (q (w 0x14a248bc4d90612 0xe2257ec1490822 0x3520c8c1910d66 0xbdc3648c350c9a) (w 0x2be40148ca48713 0xd0c21f89e11b3e 0x1dcc74c8b0b8612 0xbdc1c4855b1cc2)) (q (w 0x161c2c48343087e 0x1cd475b81169683 0x193457747658eca 0x161c824855b168b) (w 0x1e841a1843f0b12 0x155435885b296af 0xf3c44e8fa28b67 0x1e2c3d087650abe)))) (q (q (q (w 0x1dfc19483270052 0x25479f47658612 0xeec1dc82ef05ee 0x245c1e783d510ca) (w 0x1e844378343087e 0xc9c014821f0f16 0x20dc184877f0652 0x21bc3118b5713f2)) (q (w 0x116a48bc06715e6 0x14dc04a845d1f7e 0x137c5f28865106e 0x1d9448b84c309b2) (w 0x19c1a1843f0bf2 0x1d96579886f0c46 0x1b2434485b10a45 0x10244358649134a))) (w 0x25422e845b07f6 0x136426f8865106e 0x9178986 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(6,163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(26,66800826311576018872311944),(30,5071152112789361013403091452731526),(37,1393940871581444121689400455577586399046680593),(42,75264155684704446714396840),(49,8412422443576889213028),(51,16711999542),(60,554657590384805670271860220039),(70,7785431311701242953865),(76,7379454324941129851014),(79,103366241058963),(86,76473081297118850762317849),(88,7564025361115448058004),(90,1216014784571498502),(97,113811198836890),(98,9187550532977523703905),(101,8043748802220925706402),(105,1474612),(106,262470492037476332793191866412),(108,574474001627504476472174985352),(109,436899747497435206),(120,15827698258648691277843),(125,229256563826724),(127,75264155427934389116772377),(128,100067639189659),(129,116010960257179),(130,123708816654469),(140,240189083041002819740688891912),(147,55617266207344130883035289),(165,25994340335139282386731012),(172,855784545856987271),(174,548888),(177,118209782145156),(179,999917328870793351),(190,136904768397465),(200,8377333402272549395711303161708562),(206,544759813907196506535418372228),(216,1040456322922389654),(217,53332488560702),(218,1040449725516685447),(221,3579091739247999762454),(224,1130504672009945140),(225,92369245626500),(228,84122774061188),(231,7139717697535322614281187126247449),(235,8228238752157111845004),(239,140752925188311),(240,137453853139055),(241,67405289009711401925705864),(244,10537312390),(245,115462211084421),(257,9187307311654644162705),(262,1585335794821365789),(263,139104932405401),(264,16913375373),(265,1121500773102297223),(266,1585320401322975249),(267,1013430876867469457),(268,140752589643936),(269,16711950493),(274,1315079681447600132),(275,1315106069726666756),(276,1315106070263537668),(283,828761848849604741),(284,127008962437301),(285,70126147164347283568476294),(286,810742502202318980),(287,1026915284316102788),(289,154489773064237),(292,1324087980348203014),(293,93702598165046504173256710),(301,15638257893),(303,1040455772629557383),(304,70126220951332925597876358),(305,1035923583082487942),(306,1035927981128999046),(307,1035927981531652230),(310,828761849185247365),(314,623997043955529854551355359364),(319,70427603671345663134802062),(321,1335320),(323,1013411082101039257),(326,93090977756411202919088134),(328,1806001728584532012),(330,67964833641304952072097524360035901461),(332,28317776302989068642130713966038496449290116964356),(333,34088551882774),(335,1121520017038975136),(336,968362990125498500),(337,139100570427549),(338,102266259734690),(343,15385147558008279416877),(344,1207024624592855044),(345,15385070972624821321740),(351,71335183677961894102368397),(353,999920074092650643),(355,8744747577974843482260),(357,202315508604967),(361,118207298977924),(362,123324010841229073163264048),(365,14899929235),(366,62870489056614781230874760),(368,122060220735645),(369,138551150149788),(371,900821092691943571),(372,123708817088660),(373,16040902799),(376,175926021578769),(383,828762947488784520),(384,1711436586065436741),(385,11879645328),(386,619045283872143795546133831814),(391,3959873558),(392,815247201609728157),(399,837769598330101906),(402,27807249431208058754859020),(412,100616656429108),(419,14430101654),(422,3800466178930926551087),(423,1585320401457348625),(424,62870046267194771252543621),(425,137454121574547),(426,138555177050236),(427,70124191552762045392887941),(435,8449626711986783191181),(440,138550613057660),(445,614079014723409830200397185172),(451,155039394127890),(452,940872212699876090360445288497),(453,105016045478050),(454,1013428127551529107),(455,623988277361513036796581281932),(456,569503199117631917162293690502),(458,8191286701821307068551),(459,950360688592978068),(460,105015844151461),(461,60480387940400),(462,1139537711398584407),(464,1139514621721690274),(465,1139514621251829917),(471,15973728443),(472,136904701436071),(474,3210012722242485690388),(479,828762948898046100),(480,11275468849),(488,563005484933038097),(491,9798992004),(493,262474421489161483201370275844),(494,255044967754021302966604210199),(495,1121522214787014809),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(503,1459208065542299652),(504,11953940561512800755716),(505,99143871148963304418385990),(508,923348437818286213),(515,1026932878649892996),(523,828748653367820424),(531,2150158270771006149771421596925961),(534,4665484109443757495728421985124487),(535,963883583378350214),(536,1035941177416278150),(537,4645201700444790253693602452676741),(539,2924897),(543,1491011),(544,1914069978505052168),(546,1393940871581444134068801770858668674353528836),(548,1153045214564819104),(550,563003285104361501),(551,115462546628741),(552,7674750867053080682631),(555,8449545644995675234440),(561,15053020595190753755202),(563,923326993851793540),(565,7564047874715941011591),(566,932334193106534532),(568,53332622934064),(569,136904298799249),(570,65894242622850078675615876),(572,1459210814321369092),(574,940931148534558578333876600898),(580,828746454008995975),(585,1153060606586691772),(589,5050891988826462662457761843183748),(590,1121523316177870989),(593,202317387915335),(595,1612345298024800335),(596,13208364209366475989071),(597,140754200354985),(606,8560329705974398599375),(608,15385134050510213914643),(615,1585335794821341257),(634,125357748822163),(635,139104932700348),(642,23021427546559360630529753671169967646628379951257),(643,12618644919139875610694),(655,76171071383303461140668564),(661,122608969900183),(664,3579082721599223398417),(666,1040449725517127830),(672,136901480038553),(673,1878030185027371028),(675,8523427207879213932722),(678,8338914727846705537171),(679,986392782737481878),(689,262472305979671133941301526556),(690,307041169708493860410606764060),(692,1153060607929073883),(699,1139547055904784456),(700,77380587539285585618550941),(710,1576312102623821902),(711,7674566194725924208775),(713,1121496924677128340),(729,563003286044237904),(734,123709890871464),(735,99515802632216),(736,136349710721158),(742,1040453574143000708),(745,153941628231705),(748,792374722761754633654071697433),(750,14020192097490365358117),(756,114860570999345522087223366),(758,8338856175002692501651),(765,47153715338174430785904664),(766,8560194581489681236103),(770,810733705035423879),(772,15385071001762416197637),(774,1612349146651058246),(780,69823804902881143901438114),(783,127008962322565),(794,614089594595439601950572183685),(795,1013423726082072711),(799,169328750534692),(800,2150098843603384418180325745795078),(801,1026941675414061256),(802,12282208403),(812,626473226191728011716364353693),(815,138554371768524),(816,123709488251078),(817,138554371571884),(821,1648378493358686254),(825,131407076245678),(833,1657385142521823249),(841,1121522215256924358),(854,9445746397715669573792),(860,141304090525920),(862,1135044010799046789),(863,8117414157133615865990),(877,1153060608264356014),(879,801727055402270867),(880,8302034753246343700625),(884,1139548160517578940),(895,1751936540138848260),(896,3407920),(897,1769950938648330244),(898,136904768413849),(899,1927609366165757972),(900,126033542186047456325828627),(901,1823994134176776196),(902,1842008532686258180),(903,99516138307731),(904,21475344401),(905,8523391170284894077097),(906,309517049934625053953696825369),(907,176478864670768),(908,3579091736498750930966),(911,3318025),(912,3350793),(913,2951807853050911178760),(914,3318029),(915,3318031),(916,3481873),(917,1751958533056086060),(918,32040297616812779986280454),(919,1033125767164584837124),(920,3252501),(921,124832438024648248009474102),(922,3350805),(923,6287762397439232959580875475959812),(926,1878069770264682516),(928,3514649),(929,554659404659050867546205044872),(930,15237506057473788264470),(933,3318043),(934,3350811),(935,3416349),(936,3121473),(937,125908846542981),(938,3547421),(940,3252517),(942,3350821),(944,3252519),(946,8782899922342439179803677585760309),(947,69521425950597087591841926),(948,14499618272979467206722),(949,1783483730447679532),(950,828762948898177174),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(955,1477220814649696264),(956,136904768299161),(959,3547445),(960,16979828883),(962,3449143),(965,3547447),(966,1878068121400131634),(969,3350847),(970,1130504673687732372),(976,3547457),(977,3252549),(978,262474119257666047147497807878),(979,3318085),(981,136905171460325),(982,3318111),(983,7674732831760427630725),(986,180877045629008),(987,3481929),(988,1616836251590639624),(990,1544801748974714930),(991,1540298698364862486),(992,8560329696078257004680),(993,92368775725188),(994,138550612819992),(995,616563963369035775440288284806),(996,4612122911575264960532),(998,3449175),(1000,3514711),(1002,762601289780493551067883257862),(1003,307041169708493862060008423452),(1005,1134987379439861884),(1006,963850593599782998),(1011,7637681711578803675270),(1012,8818584123005593862279),(1014,3800466180030908145686),(1015,3416421),(1016,3449189),(1017,3481957),(1020,4612235518061979672614),(1022,3481959),(1026,8518921550583636216631395420225591),(1027,33551602663459632861003820),(1030,1022608598670675382811293573145),(1031,3481969),(1032,684627416702812184),(1033,56825896815999337094086801),(1035,140754468610253),(1036,1008886589873487968),(1037,1031448572972048517),(1038,9298280535364602503316),(1039,9298203974172413665476),(1040,1040457422433755271),(1041,6247244621162274576897000062631940),(1042,136354073264332),(1044,309517050119137544430961393689),(1045,1657456061022019632),(1050,1139536063473451095),(1053,140754468700333),(1055,1585320401457242185),(1057,64987400661665223802011784),(1058,9445872513899271258316),(1067,136352931848208),(1068,7708187255893969360900892949757981),(1070,465552803077886752121695516220810607116306),(1072,139103523578066),(1073,6789090951241090170896),(1080,115462211051653),(1083,1764747918831550886079651322576900),(1085,14352044305545041469484),(1088,1153060608130424980),(1095,1031445274437066899),(1098,9335174018562809831586),(1100,14021128846212858257453),(1101,10330505474288394600455),(1102,8389361709),(1103,762601289780493551067883315206),(1104,1117003218305491076),(1105,58492522495126516876928237622786449452),(1106,122060220211335),(1107,1076483470271250573),(1108,14020912673430744506413),(1109,14942159953224739758086),(1111,981897982156251301),(1113,1585335794821308445),(1114,11843372704652138512404),(1115,1153045214430617760),(1116,7895967656007152246870),(1117,4848070369274782622717381442863238),(1118,63475837468670134038831197),(1119,6789226075725002719382),(1120,140754468380829),(1122,66498336552729479853965445),(1123,136904701649097),(1124,15101198493),(1127,1042448881696495345230473117718),(1134,123323420671528301392224322),(1137,140752925212891),(1138,262470492037476336092465086485),(1139,92369245610118),(1140,140752589643966),(1141,623997043992432376839687995556),(1142,14020912673431214268436),(1143,563009332619681812),(1144,138555176222816),(1145,7139717697535322614285582689419268),(1146,15089828501747556081668),(1147,32644723808787176632819717),(1148,123708548292741),(1149,64987400661665223802036359),(1150,1657393389127671825),(1157,75868913773947637013864648),(1161,120959769223302),(1163,63145266958323213786884192652359245848),(1165,9335097462319832539309),(1166,1031424932129874068),(1167,1139528916379541661),(1169,77380587633867778487451858),(1170,10367565622014466637846),(1171,262470492037476336092465086468),(1173,136349240836228),(1175,666601471106162705),(1181,40133852299281),(1188,208915598770235),(1194,63140865368411048762361011645593272364),(1196,2150158270771006118244576347389979),(1199,15101255863),(1203,3726683699638444826694),(1207,125908846616709),(1209,21475344429),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,3579082725447514112020),(1214,125908511432852),(1215,136904701288617),(1216,14499438108649850052614),(1217,3468379737509561810964),(1218,3468379737509561810952),(1219,118211594543302),(1220,3383639),(1221,7379161553578062700611),(1222,3383607),(1223,144296673199040753244074567173854839644169),(1224,2287643992258225815572),(1225,3416445),(1226,8560194582587783577734),(1227,1612464595372122159),(1228,4612235516962065334364),(1229,131401304367238),(1230,13208868660355175080006),(1231,140753462083795),(1232,3210102802479491235860),(1233,423386195406520339),(1234,208915598884965),(1235,3468379728163712974868),(1236,999887088206897294),(1237,16846127252),(1238,1153060609539670164),(1239,1396149973036736534),(1240,9187469440142187634836),(1241,1761433),(1242,84122774044758),(1243,1013428127551529110),(1244,60480387940369),(1245,115462211281029),(1246,3121521),(1247,7564070381717485133959),(1248,1387137825643929625),(1249,1387154318519672857),(1250,981885336094474395),(1251,139104932954332),(1252,1540284404982276118),(1253,567044850418962585529831628948),(1254,1013411082570768519),(1255,1612349146651205702),(1256,2892061),(1257,120960373399705),(1258,32040039506532928642973762),(1259,10331293653154673139734),(1260,3579091736498885230614),(1261,12416393268),(1262,16980582632),(1263,3121461),(1264,34088417640484),(1265,1761430),(1266,125909182669001),(1267,33249260523596731722121289),(1268,68726255329297),(1269,101167352037526),(1270,76171514145718918536790185),(1271,101167352135830),(1272,8707894651363880632489),(1273,3579091739247999860806),(1274,3514721),(1275,4612172460519632625751),(1276,53332622835729),(1277,1878069770868981828),(1278,1932097572764876880),(1279,391843407372427272),(1280,4706091024657542326584348369027206),(1281,1076419691079778384),(1282,123709152665801),(1283,139104932954300),(1284,136901480063126),(1285,75262384536034352418685073),(1286,14430052487),(1287,12101519019901194911749),(1288,136904567234744),(1289,8560320698774472663204),(1290,101715295805468),(1291,11363649242107861958661),(1292,8302016732800855900305),(1293,15503909071),(1294,936859236700397701),(1295,1432179319677280302),(1296,92369245610036),(1297,3023207),(1298,136902688047273),(1299,136349710721076),(1300,3514653),(1301,4612140935870990065712),(1302,226505905651792),(1303,262470492037476332793191841836),(1304,140750911635528),(1305,103366442524819),(1306,896315842521899142),(1307,6198808639034534666313),(1308,14765711508),(1309,4239536171769933726358021562695837),(1310,1139537714419056815),(1311,77380587498732848208527522),(1312,139102315061396),(1313,1049454175321366676),(1314,846777897297813652),(1315,1044947826982305928),(1316,1008890439170834528),(1317,3416373),(1318,101716168220726),(1319,109962437861457),(1320,118211594494087),(1321,120956547833989),(1322,29140413972516),(1323,139104932921528),(1324,93091900273781963303067668),(1325,1013396238090027144),(1326,3383655),(1327,8560118009301034123397),(1328,950360688727212182),(1329,9335052421375286984858),(1330,1955517017344461406220),(1331,16980385980),(1332,140752589553817),(1333,7674638264415596716168),(1334,9445872513899069612189),(1335,31133418946815949248544841),(1336,144295842289559089481199881114190740627465),(1337,10478313637148706897932),(1338,1837510434241421316),(1339,26389956968468),(1340,14430011540),(1341,391847256133115929),(1342,1860016886029533206),(1343,37783433305389451108917273),(1344,455616644918064994844874154076),(1345,169882936098908),(1346,4612235508163019046932),(1347,208915598712924),(1348,1044961022799282309),(1349,1017935026519163058),(1350,1044962122512515238),(1351,112713432014996),(1352,4612235508163019161636),(1353,15237402456538739040278),(1354,1121523316177813670),(1355,176475173437460),(1356,905307647808536721),(1357,66497856833787026402869393),(1358,14899929238),(1359,139104932970718),(1360,4612149944719243771921),(1361,3375166),(1362,1040455223410835663),(1363,3449161),(1364,193520556802121),(1365,68727664771134),(1366,93394131737695571516514370),(1367,70427677525886399354937492),(1368,7047444454062500708488),(1369,29140413972500),(1370,2892105),(1371,1878069770264682532),(1372,8701463237016501236929521038442500),(1373,69521425950599287018160262),(1374,3579091732649990471688),(1375,9187523483888545759384),(1376,8412661166796424061076),(1377,140754468847838),(1378,1477234008990973960),(1379,9298203974172413624516),(1380,76171071437359852419358856),(1381,1032535088612438157988750336020),(1382,886432170521907877958692651078),(1383,86321931657268),(1384,563017030140919888),(1385,981897979001733253),(1386,2535605765745977991584529250631724),(1387,169328482099236),(1388,14021128846213328445476),(1389,828762948898160788),(1390,139102919516317),(1391,9335097462319832735945),(1392,1396149973036736550),(1393,51678849812873054262583795948252971054),(1394,1540282755446136851),(1395,3121495),(1396,26297088384446496247971847),(1397,8560226112736668483719),(1398,1657385141380980781),(1399,563009333559525456),(1400,14430027926),(1401,9187518973136522108953),(1402,6789122479188067008644),(1403,1026920778988101686),(1404,34088417640468),(1405,563017030140936284),(1406,12617996332615961337863),(1407,103915929854108),(1408,140754267414718),(1409,136354543149262),(1410,477416199010304049),(1411,68727664902206),(1412,68727664902192),(1413,1787976884983095349),(1414,208915598884909),(1415,3514697),(1416,3547417),(1417,193520556818449),(1418,1787965337157812228),(1419,170158299238536501342079865796488241528857),(1420,999901932352151702),(1421,1026930674592751688),(1422,846777897297813668),(1423,1040433780048076967),(1424,3579082725450735730696),(1425,1121496924677243028),(1426,3579082725450735714312),(1427,1477234008990990404),(1428,8296391996328619533850687310020612),(1429,14610298737421724516418),(1430,851279847053607069),(1431,68726725247024),(1432,3023201),(1433,486442092244631600),(1434,1819512527466668076),(1435,436899746289336328),(1436,1589814653826416708),(1437,1157562008733712484),(1438,137453853434013),(1439,14765744285),(1440,7707625166437569422196450099896369),(1441,2531609),(1442,563003285909930061),(1443,15237474527328594370598),(1444,828761849185280148),(1445,1026932878649892999),(1446,109960827248721),(1447,136904701452472),(1448,76473745596095335159365794),(1449,421967749342211455522458759613479662010372),(1450,756683907134595081),(1452,3579082725447514095624),(1453,1121500773102297238),(1454,76473007604735746594119816),(1455,589329584920166268654061821960),(1456,120960708944025),(1457,15973703870),(1458,3449113),(1459,1477288986048847945),(1460,828761847507263621),(1461,153941627314198),(1463,140754468847806),(1464,1002816059322052934992117514246),(1465,828761849185206425),(1466,139104932864148),(1467,15234924637),(1468,1153045213423935648),(1469,436900845800964164),(1472,53174799168551011043797504556389253126),(1473,140754199945369),(1474,828750302635278469),(1477,26389956968456),(1478,999917325649092740),(1479,137454927200439),(1480,1261037034399662085),(1481,34088551882790),(1482,136904701681848),(1483,846777897163571353),(1486,103371275027230123304206358),(1487,59489890207579233004888689874076631056),(1488,53174799168551011043797504556389294086),(1489,1044962122310688903),(1490,115461875736729),(1491,633897239723781945918877909143),(1492,70126147164360480325681288),(1493,1477220814515478536),(1494,1022418282630906004),(1495,118210654806169),(1496,1013430327111630998),(1497,8486502193432945229981),(1498,67102135271651103778979985),(1499,62871559003804252255699089),(1500,105015642783906),(1501,138551150108828),(1502,1031425481885761669),(1503,77380587359119061139497122),(1504,1612349146651205670),(1505,8560329696077853819015),(1506,15503908999),(1507,1477231810236194886),(1508,140754468716734),(1509,13208332683068834390054),(1510,97318457376933),(1511,1040445326866563217),(1512,136904567095465),(1513,12618036865012607426579),(1514,139103322128532),(1515,9150657041529354633318),(1516,1121496923267866772),(1517,8376890211578125316253144548843529),(1518,11438134369258574372886),(1519,139104932864184),(1520,1153043562075881634),(1521,14647012062339038109700),(1522,15053020599039849799746),(1523,1657385142790660173),(1524,9298190447976543060101),(1525,124831036734132739109339158),(1526,626464157034187868781952508037),(1527,3023129),(1528,118209647976595),(1529,8560329696077853892743),(1530,968387732090126486),(1531,130307430523052),(1532,136354408882380),(1533,193520556679197),(1535,8191322747111268819079),(1536,108313439338637),(1537,120960708944029),(1538,139102315258013),(1539,14765301893),(1541,125908847091913),(1542,7674777890300112208007),(1543,70126147051756743531069572),(1544,118211594543305),(1545,139102315454665),(1546,1139547059596632245),(1547,4612140922126490279944),(1548,120960373399685),(1549,1139547059596632247),(1550,986376289861664908),(1551,1139536062198317213),(1552,990910129280024709),(1553,193520556802125),(1554,202323562160225),(1555,563005485268828233),(1556,1603350193733673028),(1557,76472675441733133644497041),(1558,25503432811),(1559,63140865323839464507713281792051175428),(1560,1585326998728441905),(1561,118211393142934),(1564,74961075566961964667256977),(1565,136353871487108),(1566,544758600627463339923745218568),(1567,127008492937417),(1568,2804229396311583113222),(1569,20771337609745775394498664061647290372),(1570,1761463),(1571,1139542110049312935),(1572,7637744768020833730696),(1573,13208332681420103868489),(1574,1603340847884836932),(1575,168797668150216573936684183444274720972806),(1576,1711436585126076507),(1577,1612356293946564646),(1578,120960709066900),(1579,2621631),(1580,7674566190327542120583),(1581,13208364209366475923529),(1582,14021128846213328445508),(1584,7268863942938726662278),(1587,9298285049410932687038),(1588,127008023060630),(1589,9187518998432739565764),(1590,1031445275041407124),(1591,9298167939327006572692),(1592,981902380337037398),(1593,34086538362900),(1594,3910993502292410744876),(1596,130857119236286),(1597,968389382095954055),(1598,1139547059999326365),(1599,238045945315336),(1600,7674638256168252833927),(1601,2951807851951399550984),(1602,1153060607593316540),(1603,139104865722574),(1604,563005485335937092),(1605,1026936177184374916),(1606,13208364209366677250121),(1608,1261048029516054535),(1609,4612122918173677101092),(1610,563017030140936221),(1611,8412697195593711812805),(1612,8412697197792869286036),(1613,3800421130838347137049),(1614,563017030140674077),(1615,1585335794821341201),(1616,1657393389127729200),(1617,2951807853050911178769),(1618,14647106643980540108804),(1619,1585335794821480477),(1621,14698602646),(1622,1130504673687797908),(1623,3579091732646768836616),(1625,127008023134343),(1626,14905446627756126642193),(1628,124809335308436),(1629,563009331210412054),(1630,4612122901679794528278),(1632,118210990350469),(1634,1044947826981871749),(1635,436896997912944662),(1636,1324087980348203017),(1637,7248412720),(1638,70125962606845551457730696),(1639,15436906723),(1640,1153058958997176526),(1641,8523395679379461947524),(1642,66498484090639526938181777),(1643,7674638264415596716172),(1644,6789217068525882196125),(1645,6493974569610130817159),(1646,13134644785966536564809),(1647,1067478469435760772),(1648,1396172513025081391),(1649,17181663422),(1650,3456759802610970293228846808983953707041439748),(1651,180333329383491),(1652,21475205137),(1653,14698602694),(1654,8191210155471317213326),(1655,1121527164670107874),(1656,1076486768202145926),(1657,1076488417469587590),(1658,68009825913684786888851607),(1659,1153045213558153376),(1660,3800358072196891090951),(1661,16711950520),(1662,828750302635278483),(1664,4612149944717901332500),(1665,563006585048571940),(1666,1711563579859968068),(1668,6789226075723727536263),(1669,1134999471584419869),(1670,3579091739247999860758),(1671,563003286044246099),(1672,6789217058628868120709),(1675,59380138213393),(1676,8486470663288422318214),(1677,101165338599559),(1678,1612345298024783945),(1679,202866405638224),(1680,495449291499372592),(1681,1049447026616762533),(1682,828750302635262087),(1683,4612122919274464075798),(1684,1914090322020401200),(1686,68915560935102388437680260),(1687,1860038328989663254),(1688,1121526065091354820),(1689,100616589467780),(1690,99517077823622),(1692,1540282755445891091),(1693,12618036868861838041110),(1694,1121527164602982497),(1695,465523892125557326400555437718122614956036),(1696,33249260510085932839911446),(1697,9335183030162929844424),(1699,14765711556),(1700,125908847050953),(1702,1477220814649761809),(1703,8449437547608159789189),(1704,1603340847884836900),(1705,3579091739248268337174),(1706,436899747497435158),(1707,563003285842878486),(1708,68725986926665),(1709,12617964804669589348377),(1710,1126026915805282482),(1711,14765670533),(1712,8276203673190378826876190141726749),(1713,10330568524685056909337),(1715,828746454143139973),(1716,120959769223301),(1717,1013431976714698897),(1718,1044962122311262409),(1720,1153052361591742654),(1721,828762947891413139),(1722,70126147096801536703266948),(1723,1013423728363749521),(1724,125908175888532),(1725,140753462108350),(1726,8560329699926145007752),(1727,1139548160517439645),(1728,1787984030600568836),(1729,238047824592916),(1730,479135186863234662784820887092604862251012),(1731,136902687924377),(1732,2924853),(1733,1031445275376517253),(1734,3210102802481504526356),(1735,118211594543254),(1736,4501446951832146821140),(1737,139102650998932),(1738,139104932839614),(1739,140754200355017),(1740,14094540948),(1742,127008023134415),(1743,34088551858198),(1744,9187518998432538239112),(1745,76473118411317472434397337),(1746,237502901092444),(1747,138554371571901),(1748,140754200355045),(1749,125909182554260),(1750,16712007905),(1751,122060489285767),(1752,125907571515539),(1753,140752589553809),(1754,14899929286),(1755,122060220809351),(1756,32040076422541273222185026),(1757,130307430326444),(1758,14899929223),(1759,1040453574143393927),(1760,118211594215559),(1761,4058770140507771895876),(1762,77379738971042148947386528),(1763,1121523315909484751),(1765,2150098842092411620113823582699524),(1766,140752589652125),(1767,136904701313193),(1768,1135032455792238659),(1769,1261048029516054545),(1770,202316515500080),(1771,100617260679318),(1772,140754199847065),(1773,169328482099220),(1774,169334790578229),(1775,139102650998985),(1776,139102650605721),(1777,8560329692229227577479),(1778,138003609215111),(1779,123709488177287),(1780,125908846977172),(1781,14765162643),(1782,12618036865013211799574),(1783,125907571474579),(1784,8449347462419258081413),(1785,140751515803838),(1786,2068969203677620439441654931308548),(1787,2695489),(1788,1139547610426384537),(1789,16980582584),(1790,140752589652176),(1791,101167352135846),(1792,139104060448988),(1793,16980476129),(1794,1013411083510292628),(1795,887310291930628229),(1796,14429757573),(1797,981897982155882520),(1798,1139534415548539042),(1799,1013429776953188487),(1800,8043708265972699529240),(1801,15237433991081979469849),(1802,193520556818509),(1803,77380587633858430155210914),(1805,2951807853050911162376),(1806,136904567087273),(1807,6789090952341408063624),(1809,8744801638765309755528),(1810,39715351877986009869311786612503494798),(1811,2621457),(1812,31133566520765789206003734),(1813,96717976576181773585661956),(1814,1153060607727730850),(1817,15906668685),(1819,69823915677937120580886660),(1820,1396163716931960851),(1821,9445872513899338244253),(1822,193528073035870),(1823,16644825292),(1824,1157556511042060466),(1825,137454457438383),(1826,7010555477762455486575),(1828,30830043577577798159613956),(1830,8486502193434623328456),(1831,6789163017631221293095),(1832,21763099804354644795244548),(1833,1031427681043259561),(1835,1261048030455603207),(1836,262470492037476332790507159556),(1837,12101501009351378804804),(1838,328801257382903825),(1840,119687567288493311217205314),(1841,120959769190533),(1842,8296352310013454361379438493581316),(1843,11437373172956055117849),(1845,15089760920264280948740),(1846,828750302635253896),(1847,121509860581509),(1848,1035949974515990728),(1849,37782953658532082238308398),(1850,13208364209365737611315),(1851,968375085693083795),(1853,12101528030949210136644),(1854,828746454008995976),(1855,8560329705973458854023),(1857,391842307055493139),(1858,1062975421308903557),(1859,1076480171736342663),(1861,1387137824704405529),(1862,139103322169477),(1863,2150158270771006118244577152786476),(1864,981897982155833478),(1865,8560329695528098078856),(1866,122060556394658),(1867,1445703312832929799),(1868,1819512527802261548),(1869,1035941177416278183),(1870,33551491928950896100589612),(1871,76473782489586229948162196),(1873,123709756448921),(1874,1612345298226176079),(1875,14698446996),(1876,208915598639149),(1878,192420978090061),(1879,119860593524904),(1880,1657385141381210181),(1881,12819202210),(1882,123709756727446),(1883,11438305440071300866067),(1884,1603338098971279396),(1885,1022615851892997730655971827734),(1886,88520953921552),(1887,92369782513692),(1890,6494042131851214160008),(1891,1261021641035620359),(1892,1121523316177797284),(1893,4848065414793214095374973951721618),(1894,1747451633954234372),(1895,1153058958460182727),(1896,1612420065151197254),(1897,981897982155915292),(1898,77380587633858429484122274),(1899,136904701649065),(1900,860291444824621213),(1901,1387164214124494893),(1902,927853683961716870),(1903,9150575964640159064221),(1904,120410617389204),(1905,14765432979),(1906,136351724003460),(1907,616563963369094323334083297414),(1908,77380587633858430155284642),(1909,139103322054804),(1910,623991905946860888497117528197),(1911,8782535928677774487155115309834286),(1913,139104932823228),(1915,125908712800453),(1916,136349710737540),(1917,1117016417277452433),(1918,13614192578987347722262),(1919,1261055728110739476),(1920,136354543165644),(1921,15348154987922225438742),(1922,122609372594344),(1923,138554371514557),(1925,2150175607069896720337864199553028),(1926,563010433339490372),(1927,3023169),(1928,9445732883066818846870),(1929,1387137825576951828),(1930,37782658546666145734770756),(1931,119989687923298944350830596),(1932,31133418946813199999688726),(1933,463924093772226582),(1934,1612345298024587311),(1936,16778911919),(1937,14765711522),(1938,279253417023741977),(1939,1026935627428962436),(1940,136901546704992),(1943,70126184003803232857030790),(1944,2150158273491163044391430960373764),(1945,9224407986827613700246),(1946,1062975419631083653),(1948,208915598663771),(1949,8560320698774203957381),(1950,1135030266232430748),(1952,1135007721545826428),(1953,193520556802065),(1954,136904701681871),(1955,14429732957),(1958,70125372315538792245166215),(1959,7637857366808617689224),(1960,1860118044656574534),(1961,837766848812695697),(1962,53332622688273),(1963,3800421137435417001991),(1964,140754199715892),(1965,202317388062737),(1966,8523413693780588830886),(1967,1387137823630499845),(1968,140754468397151),(1969,140754199961769),(1970,136904298537113),(1972,9445872513895646904477),(1973,495455339148984400),(1974,3813571725788089097428966604677465285943738412),(1975,11363649242107862032389),(1976,140754468593854),(1977,1914090321282146352),(1978,14765744324),(1979,123709488251015),(1980,140752589406319),(1982,8818480529768602697864),(1983,8781695141206782714022),(1984,136904768167988),(1985,238710573137821704),(1986,810742502202318983),(1987,71335183677961894102442152),(1988,860291444757594268),(1989,2693539900480882352136),(1990,14765236371),(1991,2150158270771006118239079124811820),(1992,9445872513899271258321),(1993,71334740861516989099909265),(1994,9335083938325132976273),(1995,68623545455525960599561125613449699353),(1996,8302034753246343667857),(1998,1135044007711178776),(1999,1117024113858805935),(2000,1130507972356915350),(2003,465559453355915470246574510150974049558550),(2007,224857241894961),(2008,1022421581367271574),(2009,2150116177182228783602249391816713),(2010,124809201172684),(2011,1463728157239992364),(2012,202317320953929),(2013,762603104460553606615871422470),(2014,139104865411168),(2016,1315106069726666765),(2017,9445872501804106473676),(2018,139103053660328),(2019,1040442027123286151),(2020,193528878342217),(2021,75264155698207547941265545),(2023,107604728577300715888910341),(2024,1603389776487833701),(2026,8191286718314249896081),(2027,8560320695475333529748),(2028,127008962584740),(2029,1139536614974398628),(2030,8560320695473521459333),(2031,169328750534676),(2033,8560302670631463428232),(2034,7895909108658213396501),(2035,1459208065542299657),(2036,1116979029250982020),(2037,1441321209106374676),(2038,247727118241415188),(2039,391843407707971604),(2041,1153058409308029000),(2042,68916889267324277317238932),(2043,75264229494182245739954328),(2044,423386198627786759),(2045,139103120875677),(2046,905324690440110213),(2047,9187519001181518635156),(2048,8707854109071897665669),(2049,238718269719232532),(2050,247727118509875222),(2051,391843407708004377),(2052,3468379728163981434902),(2053,950363987329343654),(2054,139102315061269),(2055,1117002668414541833),(2056,8301863579623307223176),(2057,136904298405940),(2058,1044962121036120230),(2059,1044949476249731207),(2060,14647043593583743614985),(2061,238710573406298120),(2063,9445746397716005118153),(2064,12618036868861837647879),(2065,6641530511650326749316),(2066,9335178530957926088861),(2067,1585320400316342301),(2068,1878069771338817604),(2069,876598),(2070,9445872501804441936072),(2071,8117472705028484702356),(2072,9445872498501275271196),(2073,1139521217516249241),(2074,93095737710014636380037156),(2075,119988322697587809748828164),(2076,990907379897245849),(2077,8560221605838170685575),(2078,222122824515639),(2079,1012738318503066872746860396548),(2081,981899631222128785),(2082,123323420585954960468361245),(2083,1365185175439622160390),(2084,96717976684280812919078967),(2085,1031438677367398553),(2086,446468079699696563647250176208109058965570),(2087,65894242622850079749456006),(2088,7140200494150643926110192521371677),(2089,2515281262251871046538346673750044),(2090,15089733919008555704326),(2091,1031448572972048548),(2093,9334863232799689334808),(2094,70126147164370926223081672),(2095,8375677594009993519254),(2096,70126147137333933349601433),(2097,1040435979809603719),(2098,1008890439305175136),(2099,6491064351629503786336390813499398),(2100,68623626609927105111567156882696192004),(2101,15237506057473787895815),(2102,124825649622825273462874167),(2103,730469250679269274514310184966),(2105,25502392427),(2106,17115798362060730315556576780026822681),(2107,129358973813875800636145719),(2108,1020094631340591065843770769414),(2109,140754200109225),(2110,9187550532427432140998),(2112,77380587629360880324771927),(2113,563005485268672541),(2114,1017935026518900883),(2117,8707908163813708087502),(2119,1794205),(2120,1062975419631083684),(2121,70126147164367627486863533),(2122,762608847153344681284072521734),(2123,153933305790469),(2124,463918594066161671),(2125,1012731970867714610003559235590),(2126,2535563673064448460006931931799569),(2127,122105418738546643587923990),(2128,1121527164602982598),(2129,13758783636),(2130,1010196854899879905402200621122),(2131,8191322731717166416004),(2133,4612240021110173220910),(2134,940872212810579066202964213789),(2135,31133049917337438513209366),(2136,1612345296145604655),(2138,7563903741933061734533),(2141,1139547610358988974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15442b6820d10a9 0x8cc2808d5d0202 0x17c484586e30dba 0x21ac2eb87ab1e8a) (w 0x19c1a186470c92 0x8362558af30c46 0x185c255ce8708b5 0x3c3470847ab88b2)) (q (w 0x2d5e1f486650cda 0x2d5c69e85df10d5 0x2d042914b5787d2 0x199430a86810812) (w 0x1a6c40880c504ae 0x2d5c28d85130266 0x83436286870d12 0x1fdc40a8833122e))) (q (q (w 0x34c3b287d30fd6 0x21bc033897f1f1a 0x2bcc2a9855f10aa 0x2cfc42a46818c46) (w 0x1b242a9855f0d02 0x1fac4198917041a 0x25fc06987650fa6 0x16ac2e6420d8c46)) (q (w 0x367442a844f0b9b 0xbbc1ab468189fe 0x1e8471383d5106e 0x21ac32486c91066) (w 0x14b430f8e090762 0x1a042af85ab0b9a 0x3e74141886709fe 0x834311837713ba)))) (q (q (q (w 0xddc31189dd1f3a 0x8346d68868841b 0x1c2a106c62306ee 0x3a640a483578052) (w 0x38e419383291db6 0x1e2c3bf8ae10696 0xec61848343087e 0x2552106c20d1b9d)) (q (w 0x277c3644681961a 0x245e0ad83d68ecb 0x201a59fc20d10b5 0x19b46b848078776) (w 0x7fc2248eae9683 0x1be44748b410b3e 0x83459f88d5076e 0x2d5e10688d491d3))) (q (q (w 0x2db62b9902d0ba1 0x2c1a48bc91719a5 0x1343204b7d8c92 0xd24193832905e6) (w 0x1dfc1e6897315c2 0xd0c21f87a10f16 0x164450c46418612 0x8242e585d1116e)) (q (w 0x20f447e8ff28413 0x20cc36485530412 0x2df43598641102a 0x36a446d88d70c92) (w 0x19c37c8b8301a6 0x8344748df911e2 0xf82104cb3f16ae 0x351c6af811f036a))))) (q (q (q (q (w 0x1412474c4ff1472 0xfec2eb862102fa 0xc7a4b9cf450a0b 0x196c7c24a19852e) (w 0x3b245638a0102fa 0x175c30d8f451a62 0x334a32dc0670686 0x1b8c35e891702a2)) (q (w 0x28060ab8c32922f 0x11a424d4425884a 0xde45ca449b8fd2 0x2df62808ee096af) (w 0x2f3a5bfcf211659 0x177407d4b838836 0x17764c986492052 0x1a7c677866d1581))) (q (q (w 0x7f42c74ac18d3a 0xb7415d8f868b1f 0x22ec049817d01d2 0xd0c2eb861b1a7a) (w 0xb76104820d00ce 0xb745c3c20d11ad 0xb7659f81fd0b1e 0x175c0be8211057d)) (q (w 0xb745c3820d0c36 0x1fa215fcb3f0d82 0x5f413a82dd9432 0x175c10680670686) (w 0x441048d3d0c36 0x28660be823c8b1f 0x28622c7c6c10b1d 0x175c849861b041a)))) (q (q (q (w 0x286623484650c36 0x2864509ca131d91 0x19c1a188bb0b1e 0x186c2eb8b3f041a) (w 0x2f0a2c7c2091a7a 0x1b940fa4a199746 0xfdc45781a10b4a 0x8f40a682c11a62)) (q (w 0x266c7ec841b07c6 0x365c0be8a1904c2 0x83403383430b1e 0x186c2eb8b3f0506) (w 0x10ca11ec2091a7a 0x98445d841b07fe 0x186c69e823d0012 0x83403383430bae))) (q (q (w 0x33ba11ecb3f0412 0xffe03383431176 0x83415f823d11ad 0x12cc282905c847b) (w 0x2e1c2eb861b1a7a 0x8242d7820d047a 0x234a11ecb3f0d82 0x344457a42bf841a)) (q (w 0x345a219c1fd1a36 0x214529883d0aa6 0x61c692814d0f86 0x19248418ebf031a) (w 0x8f4104820d11a2 0x21e2282cb3f169e 0x163e46890830252 0x1412457c12f01a5)))))) (q (q (q (q (q (w 0x8241068b4f0b1e 0x1b22282c23d167e 0x19944c98cef16ee 0x137c1ea839b0f32) (w 0x3a2c7c20905f2 0x1f0c66283fd1d4e 0x2e0c54c8153029a 0x1884106858f107a)) (q (w 0x1dfc2af8da48b1f 0x4a419488791433 0xbdc4514a53820e 0x1e643f0880b0d0a) (w 0x163c46884d90bba 0x10fc32488db14a6 0x8f4104820d0686 0x34c0338309057e))) (q (q (w 0x8f659f850506ea 0x8f215fc6bd0b99 0x8f6106885b1366 0x19c1a181b100a9) (w 0x36a44ee891680ab 0x8245c3861b1a7a 0x4416e41b18506 0x196c1ff82750802)) (q (w 0x5f44ee89730d7a 0x175c10680670686 0xb761048d3d0c36 0x258c4a18b3b2101) (w 0x8f410681b105ba 0xc542a38e0a8363 0xe8476a82a509ee 0x295c33783791236)))) (q (q (q (w 0x34f47a286b50dea 0x21ac43a85d70c36 0x83403383430362 0x6c611e82830412) (w 0x826106823d11c1 0x38b216ec25d0c31 0x109464b43758dea 0x29e44748d930ad6)) (q (w 0x8240d885db0506 0x47c0da83d687ff 0x6d61ff84ff025a 0x6d41ffc83511a5) (w 0x6c42ed820d0412 0x13a422e41b1967e 0x6c437a8d96836b 0x6c611e820d11c2))) (q (q (w 0x82605d83cb03e1 0x8241888b2d1025 0xc42090c121032e 0x71610481c5014e) (w 0x139c2708e0f209d 0x1b8c4cd81f2841b 0x33141058cef0dca 0x5b420d8ad3001e)) (q (w 0x19c1a183e50f8e 0x365c4bf81b102de 0x13fc280869b0c42 0x8f6006850d0a06) (w 0xf962118ba308b1 0x8f2212c00f08e9 0x188434d850b07ca 0x145c0068a34847b))))) (q (q (q (q (w 0xf8e00683e288eb 0xbbc06480e71079 0x1e5c3ef83d30b76 0x7640f28a9316be) (w 0x6c403386f3076e 0x18844bf88d30276 0x152c305870f11aa 0x6484285450a92)) (q (w 0x111c22583e3062e 0x107c211847507ea 0x154c4bf84090836 0x23520f2c23d1376) (w 0x58402a444792fe 0x40f2225c97f11a6 0x2274414447591b6 0x1bd42fc88db11c2))) (q (q (w 0x154c6cb80670362 0x111c225850592fe 0x141628280d28897 0x151430b84ab1af9) (w 0x15461f8dc100a6 0x26ec4bf88d30f86 0x79411e85050c42 0x235406988c70896)) (q (w 0x79646380d312fe 0x8f6029805d0f55 0x4142225c3fd1189 0x1842255c343087e) (w 0x146c34d85011d0e 0x1bd468545058a2a 0x3bfc58887eb0b76 0x234a286c1b100ce)))) (q (q (q (w 0x4d443c850d141a 0x25fc2618505020e 0x14322a3c6211b2e 0x20f443c88d309be) (w 0x41c09a805512fe 0x2fcc22d8fff00a6 0x18846cb897f0a8e 0xf9c3e34055888e)) (q (w 0x1aac2258ee300aa 0x19c1a1897f0c42 0x15421183e280ab 0x231c0f28ee30896) (w 0x19c1a186210d56 0x31202ac0d312fe 0x12dc25c88d5060a 0x1a6c27f8397085e))) (q (q (w 0x306409b8c070d2e 0x796771897f07ae 0x3c33685ad0dd5 0xe5c13084030d46) (w 0x1a5c34d85010a36 0xd0c60c8137180e 0xf5c0f2897f00ce 0x28dc46b41e59dc6)) (q (w 0x23541f3c8e111a2 0x4d420384f70897 0x25fc6458513066a 0x1aa430d81e50012) (w 0xe941cf82dc8a1b 0x1bba16ec013165a 0xcfc69180b103ae 0x146c203849705ba))))))) (q (q (q (q (q (q (w 0x2382058c009026a 0xb7646d88d31052 0x2c41cfc3ff07cd 0x1a5c34f84ff088e) (w 0x186c0f2897f0a1a 0xe964bf839e8163 0x1a7c69643e78c36 0xf9c46a43ff9916)) (q (w 0xffc09a83e792fe 0x25fc05886a3178a 0x2c630d81e50012 0x322c09a8cb307cd) (w 0x79400480b10d36 0x3a3c84e40b18c36 0x20f41878cc71aae 0x10fc46d88d111c2))) (q (q (w 0xa9c07181450686 0x8fe19f823f056a 0x11dc12e8059165a 0x101c24b86151746) (w 0x146c282869f0d36 0x20d41d281351916 0x6c4033844711a6 0x794004801312fe)) (q (w 0x1660f28bc50162 0x1a9428a83331c81 0x3b2212ec5d70d56 0x1fa215ac51b066e) (w 0x97434f82b50802 0x1aac02c85d72142 0xad202cc1e50162 0x2cb2058cb951dee)))) (q (q (q (w 0x184c1d2823f0cde 0x18402b805b0026 0x125c24584770d36 0x2434f850f002a) (w 0x2c446a88d3106a 0x79421584290a02 0x6c4033897f00b2 0x8fc76c86ec856b)) (q (w 0xad430386a3073e 0x235469688d3106a 0x19c287848b092e 0x24009897f0362) (w 0x1a5c215805700b6 0x2c400a84770d3e 0x79402c84290a02 0x8fe1d288d48027))) (q (q (w 0x2c4009851b026a 0x10ac214897f0a02 0x8fa009c1e500b2 0x79402c842b12fe) (w 0x2c60098515026a 0x175c30d825d0c25 0x16403080130162 0x186c6d6401383ca)) (q (w 0x371c32140598026 0x2c602c801308ca 0x123c18182c917c1 0xcd433784eb0922) (w 0x146c4cf8015066e 0x171c79385131eea 0x1be402c800d12fe 0x4c77183d70162))))) (q (q (q (q (w 0x325a0f2c0130b3e 0x4dc280851b020a 0x4c05881e51832 0x166069805500b2) (w 0x306409b8c07072d 0x4c02c8cfa8163 0x2aba009c05501a6 0x2ca02cc50b0a22)) (q (w 0x2ce07380e10572 0x1bac1db86af1555 0x19b42d788f11682 0x1be42b985530b3a) (w 0x79600a8e90820b 0x1be46d484f5020a 0x112a082c5710ace 0x4c082897f1bf6))) (q (q (w 0x8fe0698b9500aa 0x15ec4698a1b03c9 0x13d422588350ad6 0x357212ec97f020a) (w 0x34c42f8850b0662 0x186c2eb86cb0d9a 0xbdc2e682dc856b 0x238443c84d9089a)) (q (w 0xad435e88d511a2 0x17e4006825d1b52 0x19c4bf81b1020a 0x34c02a8013047e) (w 0x2b1c7a28ef6820b 0xcfa11fc5d70c36 0x322c28b803f16fe 0x19b467786950d36)))) (q (q (q (w 0x97600681351582 0xfc02c8cad16fd 0x97435183ff001a 0x25fc11f84f503ca) (w 0x15fc09a856d0afa 0x1a7c7908cd8807f 0x1a8c01f85170d2e 0x13d40f2825d001a)) (q (w 0x4d42b6857d047e 0x6fc061403f8afe 0x1a64521833f0372 0x79412e8f210d2e) (w 0x15f409a823f09ea 0xcfa02cc57f0ada 0x1bac4cf86991486 0x3402c8b2d0b5a))) (q (q (w 0x79401f866d04ba 0x15f409a823f09ea 0x4c082857f0ada 0x792009c05501a6) (w 0x128c21d403f8032 0x15640587b3098e 0x16630d85d71425 0x419a061c0fb129d)) (q (w 0x1e6439d81059922 0x34a0dcc343087e 0x5421241e5826a 0x1e7c46d84aa847f) (w 0x97658887eb0e82 0xad62c385571aa5 0x253444290831285 0x1b5c2a2803e8573)))))) (q (q (q (q (q (w 0xb7635a86f509ee 0xc0e2b78581007d 0x1c45c88b43142d 0x3fdc35443338226) (w 0x5bc03383430d4a 0x1bd400983210362 0x15ac2bd803e873f 0xe7c1fd89ec874b)) (q (w 0x19c1a183790bae 0x5bc5ca80130642 0x388c69843e78362 0xde47e583e707ee) (w 0x6c40b780670686 0x2e5431080130642 0xc7618e85ec87cf 0xb2406b80d103d9))) (q (q (w 0x3dc07e8b7d05c6 0x390422d8ccd0202 0x9ac138826f163e 0x41f430a82610dc6) (w 0x19c00983210686 0x365c31086ab073e 0x2702068c5090022 0x221406bc6490eca)) (q (w 0x221a130c94d1286 0x23c406bc94f01ae 0x2df42a9826115e6 0x1b8c08080f70aa2) (w 0xde467786dd1c82 0xc24190816f0686 0xe7c0d880670026 0x34420f85090d56)))) (q (q (q (w 0x18841f3839f0cbe 0x34600c831d1b2e 0x9be2808a8b1abd 0x13cc14280dd03dd) (w 0x151401d8cef0c1e 0x145c080831f0726 0x9bc22e85010a26 0xf8c047800f07fa)) (q (w 0x34420f842302da 0xc84033834306f2 0x5bc31086ab0026 0x9c44ca40dd8362) (w 0xde406e861504ae 0x5bc033834301a2 0x1aac00983210362 0x3463108d6d0c42))) (q (q (w 0x14b460885a31f69 0x185a06ec69b083e 0xd0c371837904ae 0xc840d8816f00ce) (w 0x18843558d970026 0x2bcc06b426f8846 0x154c1bc80d784c2 0x9bc59e81390a2a)) (q (w 0x5bc1a180110012 0x19c00983090642 0x1a6c34a839f0362 0xf9c06e86210d56) (w 0x35a130c0d11f6a 0x6c403380130612 0x3d41f040d7873e 0x144c28a8d5f0aa2))))) (q (q (q (q (w 0x169484780d70aa6 0x5bc033834306f2 0x1aac00983210362 0x1a543108fb504c2) (w 0x34406e869b043a 0xf4442440f587ce 0x4c0d880ff1286 0x212c17c804a84c3)) (q (w 0x9844a08953129e 0x3a4c25886f3076e 0x19b430b827108b6 0x244c075855306f2) (w 0x5bc1a185f908da 0x6c403380130642 0x1884355821d0d2a 0x3d420d83e701ba))) (q (q (w 0x12e068869b03d6 0x12c1bc82572029 0x6c40b780670686 0x188435580130642) (w 0x26a2025c0f50836 0x3a4c25884b50416 0x19b430b827108b6 0x1aac033834306f2)) (q (w 0x31bc09c841b0c42 0x357c0d8816f08de 0x3d41cf804b1e7a 0x4c19080d10d36) (w 0x253407f83788097 0x1aac06e804b11e2 0x5bc033834301a2 0xe7c00983210362)))) (q (q (q (w 0x3fc4a6404b8c42 0x144c389841f01a3 0xe7c47881b10026 0x34206ec04b07ea) (w 0x4c0d880dd09fe 0xd0c55f839f11e2 0xc840d8816f00ce 0x31aa068c6210026)) (q (w 0x3761fa8d47091a 0x3d67ae82711b41 0x140c6cc80f71c81 0x9c4047861507c6) (w 0xfd41f280c51b2e 0x3de310804b169e 0x82e17c86490735 0x130c27480ff1092))) (q (q (w 0x3d41fa80f708ba 0x6c400980c50cca 0x2d3c068804b0c42 0x154c2be80d6818b) (w 0x35e1fa80dd0a26 0x1a6c068804b07ce 0x31407f894281bb 0x6c45a780dd01ea)) (q (w 0x31602583e70026 0x28ba06ec0950369 0x133452589931152 0x2c241cd87990d62) (w 0x10fc32482f91c4e 0x4c4a980670686 0x3dc3328cee81ef 0x212c6cf830f0776)))))))) (q (q (q (q (q (q (q (w 0x4c18483f501ba 0x34402584770c42 0x25040a283e7129e 0x31603381b1018a) (w 0x12c06280f51b9d 0x31434d80d6818b 0x2afc068804b07ce 0x4c190816f0686)) (q (w 0x231c31081b100ce 0x316273803e8097 0x1c3a4838714fd 0x6ac09e8141003e) (w 0x28a40bd817514e6 0x27042af877d0e82 0x19c1848343087e 0x3460d880130222))) (q (q (w 0x159c2b88ef7192d 0x36d454e8e9519ea 0x13fc552800d0096 0x3fdc67d40d78b32) (w 0xc840b783431b5a 0x3760d880670026 0x31741f485531a8d 0x1dec3f986490d92)) (q (w 0x23c44e0877f1066 0x19c0098309073e 0xafc4a740f58362 0x2504458839f01ea) (w 0x3444a640dd81ba 0xb4a068c0dd073e 0x1b8c6de8a9d01fa 0x1af469e8da91c82)))) (q (q (q (w 0x37627f839f0bae 0x3d6802813b13c5 0x3440d8801300ce 0x13fc50d844e81a3) (w 0x48c65987da81ef 0x13fc1cf804b1916 0xe7c44980dd01ee 0x3e342be801881bb)) (q (w 0x351a0dac3d71c6e 0x3bdc769908b0932 0x340da801b1c6e 0x175c27f861f097a) (w 0x186c55f88210c36 0x4c190816f0686 0x6e06881b100ce 0x1dfc3f9883315b1))) (q (q (w 0x17320dac3270ef6 0x3d1c61340f781ee 0x3dc444421d801a 0x3dc4414261801a) (w 0x12c0068261043a 0x6e068801b01ba 0x35c45880f7110d 0x234a00dc0d10036)) (q (w 0x147a06bc01b1dae 0x1d040fc80e90ba6 0xbbc17c877d1092 0x191c10f839b064e) (w 0x422c02c849d0afa 0xc24190908f18e2 0x3d1482e80d1110a 0x199426c85d70c36))))) (q (q (q (q (w 0x6c4009839f1a7a 0x2504025893100ce 0x376a02cc01b01ae 0x29f2068c6c513be) (w 0x5e4391873900a2 0x2012028c14100d6 0x314433e85b9095a 0x1e144c9880f13ea)) (q (w 0xd2c3c187870f12 0x4c1848343087e 0x192426c894700ce 0xe7c4a680d71282) (w 0x12c49880591286 0xb3c3b740dd8036 0x22a44a4867d0d0a 0x1e1c5258993101e))) (q (q (w 0x40f207bc6490f06 0x16e43f5821d8f42 0x136416b866b095a 0xd0c21f8be31006) (w 0x2052130c64911ee 0x2b84130867d043a 0x37409e870b01ee 0x251c1a1843f0bf2)) (q (w 0xe7c4a6864911ee 0x136402c894300a2 0x6c49880d71282 0x6c400983090096) (w 0xb4432040dd80ce 0x205406e894700ce 0x192440589931292 0x253400980591286)))) (q (q (q (w 0x2524396839f0036 0x202c3bf89931152 0x19244a385f9102a 0x250c028839f129a) (w 0x35c4a084d900b2 0xc24025801b1262 0x37403381b10026 0x10fc6fa8dda84c3)) (q (w 0x9be18480510686 0x20cc4a488990e59 0x9bc3bd877f0fe6 0xb2c18480510c92) (w 0x17e406e82610d0a 0x192447b84d9128e 0x1644a1839f129a 0x35c4a0801300ce))) (q (q (w 0x12c00d89310362 0x14680c81788037 0xc24199898f0889 0x236a02cc1451aae) (w 0x35e00d81b115e6 0xfac55489fb0fc1 0x35c02c40dd8ab6 0x6c00980670bf2)) (q (w 0x1660d880dd09b2 0x2c441a58e571c91 0x344419810b0f16 0x17e431e828f185a) (w 0xe7c1848343087e 0x6c0098067028a 0x10e481440d78362 0x1d7c125878301ee)))))) (q (q (q (q (q (w 0x5d403589810e16 0x19241a1843f02f2 0x3e5a06ec3090666 0xfac34480f78d62) (w 0x1ce44c99029134a 0x19241a1843f0e76 0x5d408580dc84c3 0x16406b814504c2)) (q (w 0x6c18485f90666 0x192400980670362 0x24cc579801a80b3 0x16476b81b10096) (w 0x166025805911a2 0x5bc033834316ad 0x35e00983210362 0xc7c54a84b90935))) (q (q (w 0xe7c0048275052e 0x22ec00880130642 0x6c28e804b0c36 0x4603383430bae) (w 0x234476b8af31265 0x3760d8801b0096 0x98600d8af30361 0x5d4554855b14e1)) (q (w 0x1e243a089f502f2 0x34f400882410696 0x355c13088d711b6 0x4c1848343087e) (w 0x37402c8067028a 0x235a008c1b10036 0x26047f640d781ae 0x3b9c021824b0ebe)))) (q (q (q (w 0x10fc2fc834b0482 0x12c00983090686 0x6c400d81450a3a 0x23aa025c5d700ce) (w 0x1f5456b82a7043e 0x5e40ba806b0216 0x1e0c3c48a4b0e82 0xc241a1843f0096)) (q (w 0x3740338145073e 0x35c31181b10036 0x12e2eb801300b2 0x35c0258ed7129d) (w 0x1dd2008c0590022 0x23bc6ed80d101ee 0xfa025c343087e 0x3fc47040598b22))) (q (q (w 0x23c40d8801b0026 0x3d8a008c39f0022 0x26941aa40138df2 0x26344198d9517ba) (w 0xedc3ba877f0b3e 0x220c08883b50652 0x51406983090436 0x3764354886506e6)) (q (w 0x23fc31489350df2 0x6e6d6862d0026 0x1be4377890b0de1 0x86c44140678b2e) (w 0xdcc51840d79e4a 0x376443240dd81a6 0xedc00988ff01ae 0x6c49880dd00ce))))) (q (q (q (q (w 0x4e37c8dad0c5a 0x211200dc37301a5 0x35e2b98d491826 0x15a206ec5d51911) (w 0x140c10640f78df6 0xfec4f28d4908ba 0x6c66d688d481ff 0x1be414f8cf70b79)) (q (w 0x9be1dc887a84c3 0x1cac12380ed0519 0x26346708ae10692 0x1d5c13783cd0f2e) (w 0xc9c1948029044e 0x2460740ed8612 0x145c046817d1e5e 0x36c41fd86270022))) (q (q (w 0x152c62b81f484e3 0x292c00a87990a8a 0x1234257805f00b6 0x418422e84590652) (w 0x288409780810612 0x232c138810711ce 0x225c31383df07f6 0xe441ad412f8a3a)) (q (w 0x34cc5dc80990142 0x2c8c1df8b4902ca 0x2661898011112e 0xd741af83c504c5) (w 0x98e69987c30636 0x35a204cc1f90131 0xf428a42758afe 0x216a01ec6b70ad6)))) (q (q (q (w 0x174132428f82ae 0xa5e77b851284cb 0xa7e0088dc51b69 0x238a15fc4691f85) (w 0xfca167c0110b22 0xafa169c6490c9a 0x3bdc6a342bf8ad6 0x12e456142d7874a)) (q (w 0x114218ec5a7130e 0x144c473848d0842 0xc7e1fa84ff18de 0x41c5108eff10b5) (w 0x1a5c35d8c6e8693 0xe460948a8e86e7 0x34a1c9c1331841 0x16b4782439f917a))) (q (q (w 0xf162d68fd4877f 0x28021e8c6970a2d 0x106447d43df8832 0x100c60e8ff487c7) (w 0x39bc0508c551b16 0x3ce423e43e583f2 0xfde00888de87cf 0x73c3b9855b1139)) (q (w 0x2c443cf87eb207a 0x233a0e7c3b90e82 0x103c26c88050f9a 0x3c6c6ab88db119a) (w 0x1c5c81e43ff828a 0x156c517877305ee 0xeec1dc8e7315de 0x2f9426f8e6a880f))))))) (q (q (q (q (q (q (w 0x425c84c83ff080e 0x73c0ba810702f2 0x233446d8d571e36 0x23620e7c8d5028a) (w 0x1b0c008867520d6 0x1efc29485b111be 0x1cec39c89931312 0x35e44fd88d687ff)) (q (w 0x1a3430088e50ff6 0x14a473285b109f2 0x23d426c88d109a6 0x41c46688db17ca) (w 0xf4c4a483bc880f 0x180c33486790cea 0x1f3c3d089930ffa 0x2f943c987d30f96))) (q (q (w 0x11c0029099080e 0x23d402483ff02ea 0x11e46688db17ca 0x11c024c3f711b1) (w 0x10546ab83ff02f2 0x1240a180010992 0x1262078732808f 0x39421e9c6b30981)) (q (w 0x5ec0778045003e 0x1d5453981ab02ea 0x13644fe43f79622 0x16142af88d10e0e) (w 0x4a46de8879063e 0x11a42d78a2111ce 0x238427f8d99020e 0x3c4c1798822863f)))) (q (q (q (w 0x1ac3d0877f07aa 0x16e465787eb00e2 0x234473884d90b0a 0xffe00888db119a) (w 0x1e443588a1f14fd 0xe0c1798291145e 0x132444e83cf07aa 0x745c685850b6e)) (q (w 0xbcc3b78725013a 0xf3c71383d50706 0x29cc0d5873d0f32 0x227443c8a2913ea) (w 0x351c2a9857d0e0e 0x236c46683ff07ea 0x41c23b8465112e 0x2e3204ec4ff1b32))) (q (q (w 0x27406981370b56 0x13fc6cc831f10b6 0x282204ec8e1112e 0x3bfc0ba88cb0276) (w 0xa46469879b16ca 0x28bc3f58589194d 0xd2415a8b110486 0x84c46581450772)) (q (w 0xf3c1ea83b7059a 0x216c43c855f0522 0x41c51081351a6a 0x34c46988db119a) (w 0x21e45478a4e8487 0x11dc1218ca70b72 0x5142c988ca863f 0x34e442e43ff8276))))) (q (q (q (q (w 0x1fac3ef8b111312 0xffc6ab88db063e 0x236406984770486 0x34b218fc8d30022) (w 0x1a4c22986a307f2 0x389c2468cd1107a 0x2a3c851851b06e6 0x102420788d107ea)) (q (w 0xfe6232801111b2 0x40f45dd8a451195 0xf3c1db86f30ce6 0x101e00888db0f2a) (w 0x2d5404c903d1195 0x5bc46d84d90e46 0x11942038a8f11a2 0x236c46685890ee6))) (q (q (w 0x16141fc83ff1aae 0x238423b8243063e 0x16bc04e88d301a6 0xda423a88ca8133) (w 0xc7c2c487730132 0x236c46683ff1aae 0x27412180d311a6 0xf0204cc8e108ee)) (q (w 0x216c4ed83d50866 0x27412180d30132 0xd3a04cc8e108ee 0x19cc41e83af0b0a) (w 0x15f45dd83b30866 0x5f4691851b0aa6 0x428c5cb8b731692 0x1194008885b13b6)))) (q (q (q (w 0x11dc04e824301a6 0x2643cf89f511c2 0xf6c3df86c682fb 0x236c43c855f0212) (w 0x4446c8d5708ee 0xc7e04e88d311c2 0x331c1a7cbd3084d 0x425c18f8a8f11a2)) (q (w 0xffc6ab817502f2 0x26244c98b6502fa 0x2643cb87990f36 0x236c46680d30486) (w 0x274469847711c2 0x46204cc01111b2 0x1efc59586c72032 0x236c4668cc70a52))) (q (q (w 0x4665e9840f08ee 0x3e0c39f802d0881 0x23d480c81131722 0x236c46684631656) (w 0x13141ee417d88ee 0x103c08c817d12f2 0x236454788d117a6 0x155406d41198022)) (q (w 0x23d480c8b90863f 0x20fa1eec4631656 0xf7402843f98b12 0x2c444fa83f91656) (w 0x2f4c08c88331062 0xc7c23b88db119a 0x236454788d1081e 0x29c40bc40518022)))))) (q (q (q (q (q (w 0x4fc0be411982ea 0x2c443ef83f90232 0xc7c02887d31312 0x233454788d1081e) (w 0x4446c847711b6 0x398400f8b1480a3 0x329c5398143027e 0x1f84514817502f6)) (q (w 0x44439e87070e76 0x410c5db41198abe 0x2c54468806d107a 0x3162036c8cd2032) (w 0x32441e80a903f2 0x1b473085b90986 0x11dc46d88cd05de 0x19409f804308d2))) (q (q (w 0x8c4bc8c2e8193 0xca419785550d22 0x262452589930e7a 0x1daa0bec7970f32) (w 0x1dfc1948f130616 0xb34064806d0fd6 0x5f41e783d505de 0x21e4234801111b2)) (q (w 0x233446d84770232 0x3db2036c13f0086 0xf54348830b059a 0xca47f58555079e) (w 0x292c39e89890f3e 0x32639d87390e82 0x3240ba806d02f5 0x41c09981230f86)))) (q (q (q (w 0x233408c887900a2 0x11dc00888d911b6 0x1624155895880a3 0x29cc0d582cd0b0e) (w 0x28a41e783d5194e 0x1cf438387990fc2 0xc247ab406d8abe 0x398458a85411196)) (q (w 0x236446d88cd13e6 0x161c64a417d8022 0x4540be83db0d62 0x236446d855f021a) (w 0x175478a417d8022 0xfa4200840f11ae 0x15f4547851b11a2 0x13e40be88790557))) (q (q (w 0x11dc08390a31b32 0x14442d801111b2 0x21e409482aa82fb 0x236c466817d00da) (w 0x216c00888d908ee 0x238404c88d300a2 0x11fc0d64051813a 0x1c1c3f08a290b76)) (q (w 0x21e42af806d0e7a 0x236c4668a210252 0x3aba036c10711c2 0x36dc0ad8d8f0b46) (w 0x1b446984ff11ce 0x1fec4ce406d80a2 0x367c39e8a7f076e 0x232c06988790612))))) (q (q (q (q (w 0x154c69a84090266 0x36d45c6813b02d2 0x16ac54e8e951b7a 0x41c00888d9112e) (w 0x266470806d10b6 0x2d6c465825d0691 0x117c04ec3cf076e 0x234c06982430522)) (q (w 0x41c84788790a6e 0x327c1fb883282fb 0x1e643f08859204e 0x46439e845f0557) (w 0x423c43c855f02fa 0x234c46d88cd0a6e 0x1184155417d820e 0xaae2af81190e7a))) (q (q (w 0xf760fa81af03e5 0xedc1e48a7b1195 0x48c3e180c107ba 0x233415588790266) (w 0x16b4250810711b6 0x21e4148809c8183 0x34c121813508c2 0x5f475784a10182)) (q (w 0x90a04ec10711a6 0xaac0d685bb08fe 0x234c46d88cd0abe 0x1fac39d874f020e) (w 0x156c39e40c19622 0x21e20bec73b0192 0x90c09a845f0182 0x236c466817d01a6)))) (q (q (q (w 0x41c469801111b2 0x5d409d809c8183 0x216c04c81070182 0x1b602888e100da) (w 0x393204cc4d31689 0x2ce204ec46f0b42 0x10244688aa909b2 0x4d62d48eae8183)) (q (w 0x3046da42438a8a 0x29e41f480510486 0x3060368a390aa6 0x1f0c06580fd2109) (w 0x225c54e8dbd1b6a 0x25f41fe8ccf0486 0x4453c8a390182 0x34a060c06d00a2))) (q (q (w 0x16b475740fd862e 0xa4602885450487 0xc5e2078d0f13e5 0xfde00888d911a2) (w 0x1a7c35585eb1a59 0x26c405889d30a36 0x90a203c0d313b6 0x5ea121c5150a02)) (q (w 0x175426040c98192 0xaa451782270d66 0x1d7408b830d064e 0x3422154c4630e6a) (w 0x1f0c56b88cb06de 0x2334154801d0052 0x216c00888d911b6 0x3fac7c783288553))))))))) (q (q (q (q (q (q (q (q (w 0xc361e783d5059a 0xc9e358855515f5 0x1b402882910485 0x42c414a82a88487) (w 0x29741e783d5061a 0x1ecc3d887a10efe 0x1a7c1f4843b0f76 0x154c28a851b1f1a)) (q (w 0x2364207855f10f2 0x15542318b2b0022 0x136446d855b119a 0x423c75784a111a2) (w 0x3aba148c55f10f2 0xa44469429596fa 0x28ec69982648523 0x37c07380a1014e))) (q (q (w 0xf541db82ef078a 0x2f4c3e987a1079e 0x225c46680652032 0x1c8c05e801111b2) (w 0x4446c88d1081e 0x103c5aa872284cb 0x234c00888d911a2 0x7e413242a98182)) (q (w 0x3abc3f685b10552 0xffc6638b2b211e 0xa44069840710b6 0x236446d88cd11a2) (w 0x30446980510022 0x156c2aa855300da 0x996470855f10f2 0x265c41782f712a9)))) (q (q (q (w 0x1e643fd87f307aa 0x128432485dd189a 0xfa41fd8eaf11ae 0x2334132851b16fa) (w 0x4446c805111b6 0x156c2aa855300da 0x996470855f10f2 0xa4632984d515dd)) (q (w 0x2a041318d4f11ad 0x23641b483130426 0x134c57742138022 0x4bc54388d684c7) (w 0x16d43f0899307ee 0x61c5b481c28553 0x70e06989db031a 0x1dcc585889d1d31))) (q (q (w 0xaa404c85871cc2 0x128446988db119a 0x3afc0e18bd91196 0x22745a941c3834a) (w 0xeec089810b15c6 0xc2453d830f1fda 0x236446d88cd028a 0xa540e1885b0022)) (q (w 0x304469806d00a2 0x2962154c8e104ca 0x27dc5568c8911ca 0x207446b85d50c92) (w 0x236446d88cd086a 0xaa404c84a10022 0x234c0368051052a 0xfde47082650182))))) (q (q (q (q (w 0x234420784d9162d 0x236446682a907ee 0xa540e1885b0022 0x2384036826500a2) (w 0x2ee2154c0c111a6 0xda418982131692 0x73c38a4213912e 0x236c44e82131196)) (q (w 0x34c00888d90b5e 0xa540e1885b0552 0x1b4470826500a2 0x1e5a028c0c111a6) (w 0x23420e1c3cf1526 0x216c46b8a6f025e 0x1b1c08886490d12 0x23644c9873d0d92))) (q (q (w 0x1f84653412f8022 0x21e413288d3025e 0x4be47080c100a2 0x1dac08a810d1e2d) (w 0xee46ed813b0696 0xdcc4658f330612 0x21e444e85af1416 0xedc3c1801111b2)) (q (w 0x20cc3bf83cf059a 0x4bc2c485870712 0x234c0fe88cd11b6 0x1443cc83d50782) (w 0x1b4060824304ca 0x44415541cf91c2 0x89c3ac8e608427 0x1b2408a86490c9a)))) (q (q (q (w 0x73c4c9873d156e 0x4bc2c4821310b6 0x234c46d88cd113a 0x304132805110f2) (w 0x137c226412f91c2 0x276c219883d0782 0x30c436441cf81a6 0x1cec58889930fd6)) (q (w 0x3612109ca7702ea 0x23342dd8bfb008e 0x11e084810f11b6 0x1b24326867720d1) (w 0x1f7c3d0899307aa 0x42402387eb0fc2 0xffc6ab8213021e 0x4bc06981cf10b6))) (q (q (w 0x234c132805110f2 0x238446d806d0182 0x2be2023c01111b2 0x3faa028cc9d0d16) (w 0xcdc144406d8222 0x7c385412f850a 0x5ec0d68141027a 0x2c443aa903d02ea)) (q (w 0xe0c63a41cf8f42 0xf541e7821385e6 0x6ac3d0889d039e 0x8ac06941cf8eaa) (w 0x90e19e80d28457 0x34a11bc23701a5 0xcfc06942658676 0xaa61a080d2852b)))))) (q (q (q (q (q (w 0x34a09cc3210271 0x47406941318262 0x49609280d2823b 0x34a095c12b01a5) (w 0x4dc06942ab866a 0xcd619b80d2826f 0x34a118c23101a5 0xc4c069433786ca)) (q (w 0xcee19083ac8627 0x34a198c33101a5 0x8cc0694315862a 0xcf6190837e8467) (w 0xdf219fc32106f1 0xc8417143418642 0xd961d480d285c7 0x34a1b4c3a701a5))) (q (q (w 0x2cb40694373963a 0x406190810086f3 0x34a1becba501a5 0xe84069437f975e) (w 0xe865df80d28713 0x34a1d3cbad01a5 0x2fc406943a9980a 0xfde60a80d2875b)) (q (w 0x34a1ffc4f501a5 0x311c06944079376 0x109e66c80d2884b 0x34a214ca6d01a5) (w 0x2254069442b96a2 0x110660180d28877 0x34a222cc6101a5 0x2dcc069426d84da)))) (q (q (q (w 0x112e1908d74888f 0x34a227ccc101a5 0x2b6c0694451923a 0x11d65b080d288bf) (w 0x34a23ec8c101a5 0x28d406942e785ce 0x122e1908afe88ff 0x34a188c31101a5)) (q (w 0x49c06944919ca6 0xa8e15180d2824f 0x2b224bc91b01a5 0xc847c440ad8642) (w 0x12765ae80d28937 0x34a251c32120b5 0x3a1406944ab983e 0xe76190839c896b))) (q (q (w 0xdea25ec3212045 0x2e5c069437b8642 0xe3e190838e8983 0x34a262d03901a5) (w 0x8e406944cd9466 0x11ae190846a8473 0xd9a11dc23b01a5 0x16fc06943678642)) (q (w 0x139e190860489ab 0x147a27acbbd01a5 0x3a8c06943218642 0x14263b680d28a0b) (w 0x34a1b8c37101a5 0x247c069450b995a 0xe5e1cb80d28a1b 0x34a287c7c501a5))))) (q (q (q (q (w 0x10cc069409f813e 0x48609080d28867 0x34a0e2c1c501a5 0x4bc06940b18162) (w 0x5940af87dc81a7 0x15b42be803e825f 0x2543128e9282bf 0x1bcc35c86f08a3f)) (q (w 0x10d4009885a8a8f 0x2dd41aa454990e6 0x15a477589748ad3 0x15be31588de8ad3) (w 0x207434d8581958e 0x15a436083fb1af2 0xe5c203458f85d2 0x1174088863104fe))) (q (q (w 0x1ebc01b81ad0836 0x384059809b143a 0x25a47e884548137 0x258404d851f0976) (w 0x389c428409b9122 0x1fc446f809b0167 0x20cc41687a10eaa 0x17242a98b030d92)) (q (w 0x26e4b0864905d2 0x1774070c7991c4d 0x26c100827f90a2 0x25841748f010a92) (w 0x237a04dc5690b1e 0x101e4b0827f012a 0x9fa20dc6650735 0x2584203809b09da)))) (q (q (q (w 0x9fa04dc5690b1e 0xba478085750dc2 0x15a42c789610136 0x19241e08b2e8137) (w 0x154c21a801311ae 0xb3c01f859b203e 0x26c23986f905d2 0x31204dc5690b1e)) (q (w 0x2a6c18840c589c2 0x22d4713427f86f2 0x65c233440785f2 0x7cc0f78825016e) (w 0xf247728bb3078a 0x36dc8534473801a 0x13fc7468bd501e6 0xde225dc9e30b2e))) (q (q (w 0x340a0e2c1c50412 0x156c04c42098442 0x147e2d5894a89c3 0x15262a2848d1049) (w 0x144a2b4cd691fd1 0x116420c84ff0a92 0x1e8458881048a93 0x3042082caa90fd6)) (q (w 0x514082458f89fe 0x164e33685468b23 0x39ec2418f5b173d 0xf3c1db859312d2) (w 0x1364494896d2092 0x331c15a8a5d1312 0x1f7c64385ad12ae 0x1f8c55387eb0f42))))))) (q (q (q (q (q (q (w 0x13642dd87e5101e 0x154c4b689290b22 0x4b43a9448392ae 0x164e08489a28b23) (w 0x23b22ccc6891929 0x252a2ceca4b1326 0x183c52f404b8096 0x14b461d8cf30862)) (q (w 0x13fc4f182171eee 0xd0c25083410096 0xbdc4288c75145e 0x5bc37988df1c4e) (w 0xf5416682ef076e 0x4442ce8799079e 0x1acc358863d0d5e 0x167c49485610aa6))) (q (q (w 0x20cc364855f12ae 0x12e34589c10efe 0x85e6b4812308cd 0x52233c4ff1409) (w 0x5621089b71762 0x3cc4db8eb50031 0x113c1eb456188ce 0x357c09c45a99bce)) (q (w 0x158627f85610b52 0x144c1f0815b0029 0x5bc731811f0506 0xf5a00ac46709fe) (w 0x48c6b482839bce 0x13fc28a80150ac2 0x159c1c68018802b 0x1f9a00cc0150ae2)))) (q (q (q (w 0xe362888455114a 0xe3428b83fd0505 0xfc06280cb0b2a 0x15c42b384ff001a) (w 0x1ab200ac019002a 0x8cc2fb40198b2e 0x24bc42442838c56 0x252c7b288d2871b)) (q (w 0x119e550884887c3 0x25141be83e90866 0x250c45789310022 0x1a7c13689b48867) (w 0x18a445c81890866 0x361c457877905ce 0xd2a136c94b06ee 0x1e0c09d83d51c9e))) (q (q (w 0xb9e2ee81890f32 0x4a41948a191109 0x140c6454433820e 0x10cc173808b1172) (w 0x250c3248d03043e 0xddc3bc8a250c52 0x25044a58011128a 0x9b6136830907c2)) (q (w 0xe8a173c26f1d99 0x1b4c36a83031e42 0x4b43ee43038d6a 0x7f468d8e6d031a) (w 0x2532219c8490122 0x252c1bb826d1bf6 0xddc512893084db 0x23f421945119296))))) (q (q (q (q (w 0xddc364882f101e 0x240470e89430c92 0x10ce4a5851104da 0x221410181290719) (w 0xf844a084330abe 0x240470e894306ee 0x80e4a5851104da 0x252c101820f1299)) (q (w 0xbac1728e248407 0x1a6418c831b0de6 0x80c469420f93d6 0x9b607e86de8407) (w 0x35e21c6cacf0319 0x189c46f43e18252 0xfec288c45d0867 0x346d8808d2096))) (q (q (w 0x4b4219844a8ac3 0x12342c1459587f6 0x16a42ca8de88b53 0x36c42808561041a) (w 0x123c331420d801a 0xfec82b89f1045e 0x237a2cac5610d36 0x834094827184e2)) (q (w 0x8362ca84ff001a 0x1cf22cac4af001d 0x12bc11f45bf8abe 0x18ac4f88459091e) (w 0x234280869b07f6 0x17362b08db1001a 0x11642258adf0b29 0xfec10684330d36)))) (q (q (q (w 0x14040068561011a 0x9c2046c5cd1b62 0x13fc2e6808d115e 0x303401f408d801a) (w 0xfec4f285711c1e 0x36c41eb80811a92 0x3032106c08d10e2 0x18746f1427189c6)) (q (w 0xe942a285a88897 0x10841f1853308aa 0x7b21f1c08102b6 0x1bf4471453382fe) (w 0x16a42a28d870ac3 0x112c3158da32096 0xf5c10683e30102 0xf846a488711b62))) (q (q (w 0x346a1f0c3fb011a 0xfc2a2854b0a66 0x12bc02f805b09e6 0x36c41eb820d1af2) (w 0x2346a4848d10e2 0x16c219845880b7 0x21c46d883d70102 0x14441f083fb011a)) (q (w 0x36c41eb808107c2 0x16e046887107f6 0x2062818501047d 0x23623680831e99) (w 0x24aa11fc5ad18f1 0xce62288339024a 0x37ba1f0c02311e9 0x1f413843e38246)))))) (q (q (q (q (q (w 0xf8c0f588a080fb 0x15fc2c041eb8d36 0x7ae0f583fb0afa 0xf8c0f5896f1141) (w 0x1e7c713885683d7 0x194088817b0e82 0x16c43981eb1122 0xbe44ff890c83d7)) (q (w 0x237c42b80830672 0x7ac032805b10e6 0x13fc28f852e83d7 0xbc45080f31296) (w 0x3ce0f5894b12fa 0x24320f5c12507ad 0x41c27c8a611b1a 0x4142138c51b0a26))) (q (q (w 0x9c219cc79f0fd6 0x252c1fd805f00c2 0x102402d88731816 0x17c23f851a80bf) (w 0x116202fc3fb001a 0xfec02f80618ade 0x1264564405f81e6 0x237c3158283093a)) (q (w 0x17e07983fb00be 0x34c09b85fd1255 0x369c15d8295013e 0x24aa069c4990cc6) (w 0xa5404f81372076 0x1a7406986d1190e 0x18ac119828320ae 0x34e46f80f307f6)))) (q (q (q (w 0x9c63a08b110671 0x51477f8f1b056a 0x21cc4b68929121a 0xa0c19b88de8507) (w 0xcd44488fd912d2 0x16c02f810703ca 0x17e0698c0b1296 0x32e446f823320ad)) (q (w 0x17e06983fb00be 0x17c4ab856f01fd 0x17e079800d01a6 0x2794062856f08b9) (w 0x34e07983fb12ae 0x3fe22a8ceb0b51 0x11742a485610b51 0x16bc07983fb083e))) (q (q (w 0x462141c62b01a6 0xa0c07f41198132 0xfec46f81191296 0x25b402d88731252) (w 0x34c2d7805f01e6 0x3fe0d2855312ea 0xc3c1dd8d57145d 0x1bba08cca7b028a)) (q (w 0x2b52141c5850792 0x11c457d832705e6 0x227408c890d0506 0x18ac56386950dfa) (w 0x16bc4b6892907f6 0x17c02d88730132 0x252c46f80d312ea 0x57c2be84a10b1e))))) (q (q (q (q (w 0x2662a980ff1122 0x3fe4cc868913e5 0x1bf42a3866f17c1 0x16bc07f85851d66) (w 0x237a07fc40912ea 0x223c1eb81331fba 0x108c07f855f1122 0x17bc1608ba90c8e)) (q (w 0x175c30e8fd9158e 0x25d407983fb001a 0x34c04c8c0b1296 0x2974306852281ff) (w 0x162433384131312 0x155435886c68233 0x25d45258aca8507 0x41c46f862b00be))) (q (q (w 0xb0604c83fb1972 0x5ec0ba83e111b9 0x24a4160873b0fc2 0x302c4a5897512da) (w 0x41c02d887301a6 0x237c10f90571972 0x417a160c09907f6 0x3cd41178ee51772)) (q (w 0xfec00689f12122 0x2fa4495433591be 0xcbc4488107111e 0x21cc4948aad1d16) (w 0x34c02f896d00b6 0x264605894b12ea 0xcd432382c111be 0x2ab481a8dd68673)))) (q (q (q (w 0x191c19c825302ca 0x237c4b68929066a 0x252c4ba82c101a6 0xcd602f80991816) (w 0x3fbc3be81131571 0x23ca19cce8315ae 0xf863a089f5212e 0x31b43c181070a85)) (q (w 0x3d5c12384f90696 0x243418481450672 0x25b449482c1066a 0x21cc069805f12ea) (w 0x252c07f896900b6 0xf8204cc0991816 0x3b7a07fc7d12042 0x375c32c869d15be))) (q (q (w 0x51448682530d6a 0x16c439800d0276 0xb0631580990afe 0x10243f58e3d08ad) (w 0xb0484b89831622 0x21cc02f811301e6 0x223c49580d300b6 0x237c00e80990afe)) (q (w 0xcd64e185228583 0x16e426184570812 0x2c4452589890fd6 0x34c079873b0e72) (w 0xce602d887300be 0x1d340ca8383079d 0x6a40d690450a7e 0x292c51489f50f32)))))))) (q (q (q (q (q (w 0x8c00f832f0efa 0x25b4494833902f6 0x224446f81130006 0x17c06988730582) (w 0x27440d542c180b6 0x3bfa219c5b50673 0x9c197427184e2 0x112e3a78a4b0352)) (q (w 0x5ec011801f14c9 0x7d40c7844b0e76 0x3b945c783c905d6 0x25b44948271121a) (w 0x17c0568113003a 0x16242c2805b10e6 0x34c16086b50b0e 0x33442844518132))) (q (q (w 0x23424382ef09c6 0xfc2dd862b0512 0x11dc26988df016a 0x3a6482482410e4e) (w 0xc240a289910696 0xfec006890d0682 0x74079896d1252 0x223c2c385890002)) (q (w 0x26342c28ffb0afe 0x1fac39f87290e72 0x1cec5258feb1622 0x114444887410f3e) (w 0x44c06980990582 0x602f805b10e6 0x2366eb869f18d9 0x1964175825907ba)))) (q (q (q (w 0x347728b8f0792 0x15fc447892b0d6a 0x477f40b58132 0x114444880b5121a) (w 0x26405682c10b0a 0x16c4398113003a 0x12f4421400180be 0x302c643857f0832)) (q (w 0x74000894b12fa 0x17c079805b07f6 0x106403040018132 0x3cc1fd8c0b190e) (w 0x9c448640618132 0x24a425c86b5171e 0x237a066c11112da 0xad406680f308ae))) (q (q (w 0x3c6c643857f1122 0x1844a580ad12d2 0x21cc02f80d30132 0x130c4bd40cd80b6) (w 0x15fc4488111019a 0x26402f80d30aa6 0x64a066c05b10e6 0x3a6427e87090e96)) (q (w 0x264413883b916a6 0x27244c68f1b0612 0x1e7c7f587391312 0x5d439d8a4b0e82) (w 0x402c40d833c84e3 0x4cc1728c6d1972 0x3b9432c83c9171e 0x17c02d83fb001a))))) (q (q (q (w 0x26435a813b019a 0x9c448688910513 0x26405689690276 0x34c00080611296) (w 0x16c439896d00be 0x360419742c19252 0xb0420ccbfb1656 0x25b449485db1fd6)) (q (w 0x292c4b48f1b0002 0x1fac3a0879f0e76 0x1ce44c489c91622 0x2b409d80d302ea) (w 0x16c439809900be 0x38aa160c0611296 0xa24486816d0086 0x140c08580010f2e))) (w 0x4ec066810718da 0x2244494896d00c2 0x16c43982c10222 0x45180be)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354811420677),(3,1805979735667294212),(6,163),(7,119860593524869),(8,2040039),(9,136904298537032),(10,15101255881),(12,1153045214095073440),(13,136901614182452),(26,66800826311576018872311944),(30,76472749431397802812129414),(31,14631420108),(35,138555176583265),(36,124832438024648248009498678),(37,74958013056127567571165209),(40,4612122901679660310548),(42,1873556823916224580),(44,123710025089228),(45,15369576601),(47,136354811420724),(48,136354811535561),(49,8412422443576889213028),(51,9187528011130022199486),(54,11807303344999421419545),(60,554657590384805670271860220039),(62,932355636938809479),(64,14161658060),(70,69219120645654094011351188),(76,138555109974217),(77,123708548251796),(78,126458535796936),(79,103365100068916),(86,9335092916379678318617),(88,120958628175924),(89,21476868240),(90,614087781169785152916962910340),(96,1135044009724805217),(97,15385611501342498226212),(98,123709689569481),(100,170158797820741757707687475583432677031944),(101,8043748802220925706402),(102,9150616506935228833814),(104,4612235516959246426132),(105,136354811420768),(106,262470492037476332793191866412),(107,9445872513899069849801),(108,574474001627504476472174985352),(109,436899747497435206),(110,563006585048891460),(112,3407889),(118,6247244632346572492353290702815276),(120,15827698258648691277843),(121,136354811420809),(122,968304160011427865),(123,1139547610023706843),(125,229256563826724),(126,12013690932),(127,583945312973955005568754307003337012330514),(128,100067571884085),(129,116010960257179),(130,2150175606162685801750785601773590),(140,1860043277463117903),(142,84122639949876),(144,67101360454354062999167028),(146,10000425012),(147,55617007907890002828402740),(149,84122639835188),(151,963870935705747542),(152,86321663090740),(154,1004422578101125288),(155,10000310324),(156,5756068780064155664437),(165,25994340335139282386731012),(172,855784545856987271),(174,548888),(175,14832746653),(177,118209782145156),(179,999917328870793351),(190,5699666615676275420161756730138644),(200,8377333402272549395711303161708562),(206,544759813907196506535418372228),(216,136904768290912),(217,53332488560702),(218,4612172462716038299684),(220,125732196278458071908556822),(221,3579091739247999762454),(224,1130504672009945140),(225,391851654649405462),(226,549694344842068487937669079092),(228,84122774061188),(231,1072093856864126386302324252692),(235,8228238752157111845004),(239,140752925188311),(240,137453853139055),(241,67405289009711401925705864),(242,10537312308),(244,10537312390),(245,81922609938484),(257,14362550358),(260,563006585048571949),(261,563010433339490321),(262,125909182521497),(263,569519520464855049331186802838),(264,16913375373),(265,3910993500093051928603),(266,1585320401322975249),(267,66498484149187421605634182),(268,140752589643936),(269,16711950493),(270,238071380262967),(274,1315079681447600132),(275,1315106069726666756),(276,1315106070263537668),(277,95119098552372),(280,92919806599220),(281,125905424130100),(283,828757449729155124),(284,127008962437172),(285,70126147164336837134172212),(286,70126220915305778919956615),(287,130857119113406),(289,828760198978109492),(292,1324087980348203014),(293,93702598165046504173256710),(301,15638257893),(302,84933237370835113045581853),(303,1040455772629557383),(304,1121520015763636384),(305,563009333559525453),(306,846777896961998900),(307,1035927981531652230),(310,707147614802567220),(311,1751958533391704108),(312,144296839352532792370687561551701709324292),(314,139101711081605),(319,544746211536186299468584460340),(321,208915598680155),(323,1013411082101039257),(324,74961850424802398283473047),(326,93090977756411202919088134),(327,118208775512088),(328,4612140935322240917521),(330,846774597487591476),(331,1031445275578351822),(332,28317776302989068642130713966038496449290116964356),(333,34088551882774),(335,77380439947316950916989088),(336,968362990125498500),(337,139100570230836),(338,102266259734690),(340,846777896022474804),(341,103916265185332),(343,15385147558008279416877),(344,1207024624592855044),(345,15385070972624821321740),(346,436899197472710678),(348,76170739314875338236543049),(351,140754468765915),(352,9150616506933886246932),(353,999920074092650643),(355,8744747577974843482260),(357,202315508604967),(359,140754200305883),(361,99143871261569238289686598),(362,123324010841229073163264048),(363,1139536614437609678),(365,14899929235),(366,1139547609889358012),(368,122060220735645),(369,138551149953077),(371,32040223852359431087235076),(372,123708817088660),(373,16040902799),(376,175926021578769),(383,828762947488784520),(384,1711436586065436741),(385,1153060608666779805),(386,619045283872143795546133831814),(390,6491133676272589314955955927425044),(391,3959873558),(392,783720904035377204),(393,12282388532),(394,12550823988),(395,37782732329137192953372745),(398,1153060607257886927),(399,563003285842878534),(400,76171071383292465822990389),(402,27807249431208058754859020),(403,68725987065947),(408,101716839407668),(409,3726571094802541256709),(410,846844077627690171988894261273),(411,101717107875892),(412,1589821247943032852),(413,851282595698409525),(414,1116994423688986677),(415,833265997897203765),(416,1116994424628510773),(419,14430101654),(420,10330933367934202339380),(422,3800466178930926551087),(423,465523892308099012833420471533647876530185),(424,62870046267194771252543621),(425,137454121574547),(426,138555177050236),(427,14942159957622517809158),(434,139100905775156),(435,8449626711985977663541),(436,139100905906228),(440,138548733771828),(441,846777897297674292),(442,1139547609822363810),(444,851275997957562420),(445,614079014723319754359357734965),(446,115461875507252),(447,118210654576692),(451,155039394127890),(452,1139514621251829812),(453,105016045478050),(454,6789122481387425824820),(455,623988277066311086771828523061),(456,112713432015001),(457,990910129280098437),(458,8191286701821307068551),(459,950360687451996212),(460,105015844151461),(461,60480387940400),(462,1139537709519003701),(463,63475837256996001871011892),(464,77380587359119061139341364),(465,1139514621251829917),(466,16980353230),(467,1022418281489924148),(468,139102315061300),(470,118208037281844),(471,15973728443),(472,130870131137938629398536230),(474,3210012722242485690388),(479,14966948008),(480,11275468849),(482,932349587208978577),(488,16845930644),(489,126035128822244115048996883),(491,9798992004),(493,262474421489161483201370275844),(494,8191210138977971642510),(495,118211393167513),(496,71282386837639178132926640196285513734),(497,125907571548307),(498,64987363763650933545902213),(499,940931148534572090232270340162),(503,1459208065542299652),(504,11953940561512800755716),(505,99143871148963304418385990),(507,1139547059596632116),(508,1585320400987480137),(511,125357748543540),(515,563009330606145553),(523,828748653367820424),(524,32156470480336778808486667115026436409760900349956),(525,131398887931952),(530,1139542110049198132),(531,6789203555527171481652),(532,9445872513899069415476),(533,76473745596095334286901300),(534,4665484109443757495728421985124487),(535,963883583378350214),(536,1035941177416278150),(537,3579091739244107087892),(539,2924897),(541,9335174018562809675828),(543,1491011),(544,120960708747316),(546,7268863942936511954996),(547,828760198978150452),(548,1153045214564819104),(549,15384823264198680281093),(550,563003285104361501),(551,118210989957172),(552,15201234135353239609495),(555,8449545644995675234440),(559,828762947757178932),(561,15053020595190753755202),(563,529881862755798829027230818372),(565,7564047874164373119029),(566,932334193106534532),(568,53332622934064),(569,614087780911355072957828440196),(570,120960708714548),(572,1459210814321369092),(574,140754468184116),(575,896305396288897076),(577,5132063715691357917028121393209366),(580,828746454008995975),(581,103915594154037),(584,1031427681043161140),(585,1153060606586691772),(587,9335097462319832473652),(589,860291444220592181),(593,9334737104521325355032),(595,1612345298024800335),(596,13208364209366475989071),(597,1139536060789006388),(602,1062975421308510260),(605,139103322169506),(606,5756068781163868618805),(608,846777896962039860),(610,990907379897016372),(614,103366442246196),(615,1585335794821341257),(618,81922609283096),(624,8389402701),(627,702645114753835061),(634,1031425481684066356),(635,139104932700348),(642,123709756219444),(643,12618644919139875610694),(644,828762947891413044),(645,1130504672546816052),(646,1139528916379344948),(647,138546787024920),(661,122608969900183),(664,3579082721599223398417),(666,1040449725517127830),(672,136901480038553),(675,1117023564505792702),(678,8338914727846705537171),(679,986392782737481878),(689,262472305979671133941301526556),(690,307041169708493860410606764060),(692,9150575962989415014534),(699,1139547055904784456),(700,77380587539285585618550941),(710,1576312102623821902),(711,14430101705),(712,125908846583941),(713,423386195674996755),(716,563003286044172317),(718,1878069771338424340),(724,9298167940976811319452),(729,563003286044237904),(734,123709890871464),(735,15385147560757058314260),(736,136349710721158),(748,792374722761754633654071697433),(750,229258107527269),(756,114860570999345522087223366),(765,47153715338174430785904664),(772,15385071001762416197637),(794,614089594595439601950572183685),(795,1013423726082072711),(799,169328750534692),(802,12282208403),(812,626473226191728011716364353693),(815,138554371768524),(816,123709488251078),(817,138554371571884),(825,131407076245678),(832,63140865403073974915611321311773081646),(833,1657385142521823249),(863,8117414157133615865990),(877,1153060608264356014),(884,1139548160517578940),(895,1751936540138848260),(896,3407920),(897,1769950938648330244),(898,136904768413849),(899,1927609366165757972),(901,1823994134176776196),(902,1842008532686258180),(904,21475344401),(908,3579091736498750930966),(911,3318025),(912,3350793),(913,2951807853050911178760),(914,3318029),(916,3481873),(917,1751958533056086060),(919,1033125767164584837124),(920,3252501),(921,124832438024648248009474102),(923,6287762397439232959580875475959812),(926,1878069770264682516),(928,3514649),(929,554659404659050867546205044872),(930,15237506057473788264470),(933,3318043),(936,3121473),(938,3547421),(940,3252517),(944,3252519),(947,69521425950597087591841926),(948,14499618272979467206722),(949,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(955,1477220814649696264),(959,3547445),(960,16979828883),(965,3547447),(966,1878068121400131634),(976,3547457),(977,3252549),(978,262474119257666047147497807878),(979,3318085),(982,3318111),(983,7674732831760427630725),(986,180877045629008),(987,3481929),(988,1616836251590639624),(990,1544801748974714930),(991,1540298698364862486),(992,8560329696078257004680),(996,4612122911575264960532),(1000,3514711),(1003,307041169708493862060008423452),(1014,3800466180030908145686),(1015,3416421),(1016,3449189),(1017,3481957),(1020,4612235518061979672614),(1022,3481959),(1027,274854729019061315146927759404),(1030,1022608598670675382811293573145),(1031,3481969),(1032,684627416702812184),(1035,140754468610253),(1036,1008886589873487968),(1038,9298280535364602503316),(1039,9298203974172413665476),(1041,6247244621162274576897000062631940),(1042,136354073264332),(1045,1657456061022019632),(1050,1139536063473451095),(1053,140754468700333),(1058,9445872513899271258316),(1067,136352931848208),(1068,7708187255893969360900892949757981),(1072,139103523578066),(1073,6789090951241090170896),(1080,115462211051653),(1083,1764747918831550886079651322576900),(1088,1153060608130424980),(1100,14021128846212858257453),(1101,10330505474288394600455),(1102,8389361709),(1103,762601289780493551067883315206),(1107,1076483470271250573),(1109,14942159953224739758086),(1111,10268876852),(1113,1585335794821308445),(1115,1153045214430617760),(1119,6789226075725002719382),(1124,15101198493),(1134,123323420671528301392224322),(1137,140752925212891),(1138,262470492037476336092465086485),(1139,92369245610118),(1144,138555176222816),(1145,7139717697535322614285582689419268),(1146,15089828501747556081668),(1148,123708548292741),(1150,1657393389127671825),(1161,120959769223302),(1169,77380587633867778487451858),(1170,10367565622014466637846),(1171,262470492037476336092465086468),(1173,136349240836228),(1175,666601471106162705),(1181,40133852299281),(1188,208915598770235),(1199,15101255863),(1203,3726683699638444826694),(1207,125908846616709),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,3579082725447514112020),(1214,125908511432852),(1216,14499438108649850052614),(1218,3468379737509561810952),(1219,118211594543302),(1220,3383639),(1221,7379161553578062700611),(1222,3383607),(1224,2287643992258225815572),(1225,3416445),(1227,1612464595372122159),(1230,13208868660355175080006),(1232,3210102802479491235860),(1234,208915598884965),(1235,3468379728163712974868),(1237,16846127252),(1238,1153060609539670164),(1239,1396149973036736534),(1241,1761433),(1244,60480387940369),(1246,3121521),(1247,7564070381717485133959),(1248,1387137825643929625),(1250,981885336094474395),(1251,139104932954332),(1252,1540284404982276118),(1253,567044850418962585529831628948),(1254,1013411082570768519),(1255,1612349146651205702),(1258,32040039506532928642973762),(1259,10331293653154673139734),(1260,3579091736498885230614),(1261,12416393268),(1262,16980582632),(1264,34088417640484),(1265,1761430),(1267,33249260523596731722121289),(1268,68726255329297),(1269,101167352037526),(1271,101167352135830),(1273,3579091739247999860806),(1274,3514721),(1275,4612172460519632625751),(1276,53332622835729),(1281,1076419691079778384),(1283,139104932954300),(1286,14430052487),(1287,12101519019901194911749),(1288,136904567234744),(1290,101715295805468),(1291,11363649242107861958661),(1292,1391681011582771229),(1297,3023207),(1299,136349710721076),(1300,3514653),(1301,4612140935870990065712),(1302,226505905651792),(1303,262470492037476332793191841836),(1308,14765711508),(1310,1139537714419056815),(1311,77380587498732848208527522),(1312,139102315061396),(1313,1049454175321366676),(1315,1044947826982305928),(1316,1008890439170834528),(1317,3416373),(1318,101716168220726),(1320,118211594494087),(1322,29140413972516),(1325,1013396238090027144),(1326,3383655),(1329,9335052421375286984858),(1331,16980385980),(1332,140752589553817),(1333,7674638264415596716168),(1337,10478313637148706897932),(1338,1837510434241421316),(1339,26389956968468),(1340,14430011540),(1341,391847256133115929),(1345,169882936098908),(1346,4612235508163019046932),(1348,1044961022799282309),(1350,1044962122512515238),(1351,112713432014996),(1352,4612235508163019161636),(1353,15237402456538739040278),(1355,176475173437460),(1358,14899929238),(1359,139104932970718),(1361,3375166),(1362,1040455223410835663),(1363,3449161),(1364,193520556802121),(1368,7047444454062500708488),(1369,29140413972500),(1370,2892105),(1371,1878069770264682532),(1373,69521425950599287018160262),(1374,3579091732649990471688),(1378,1477234008990973960),(1382,886432170521907877958692651078),(1383,86321931657268),(1384,563017030140919888),(1387,169328482099236),(1390,139102919516317),(1392,1396149973036736550),(1394,1540282755446136851),(1395,3121495),(1396,26297088384446496247971847),(1397,8560226112736668483719),(1398,1657385141380980781),(1399,563009333559525456),(1400,14430027926),(1403,1026920778988101686),(1404,34088417640468),(1405,563017030140936284),(1406,12617996332615961337863),(1408,140754267414718),(1409,136354543149262),(1410,477416199010304049),(1411,68727664902206),(1412,68727664902192),(1414,208915598884909),(1415,3514697),(1416,3547417),(1417,193520556818449),(1418,1787965337157812228),(1420,999901932352151702),(1421,1026930674592751688),(1424,3579082725450735730696),(1426,3579082725450735714312),(1427,1477234008990990404),(1428,8296391996328619533850687310020612),(1429,14610298737421724516418),(1431,68726725247024),(1432,3023201),(1433,486442092244631600),(1434,1819512527466668076),(1435,436899746289336328),(1437,1157562008733712484),(1443,15237474527328594370598),(1445,1026932878649892999),(1446,109960827248721),(1449,421967749342211455522458759613479662010372),(1452,3579082725447514095624),(1457,15973703870),(1458,3449113),(1459,1477288986048847945),(1461,153941627314198),(1462,9445872501804441862304),(1463,140754468847806),(1464,1002816059322052934992117514246),(1466,139104932864148),(1468,1153045213423935648),(1469,436900845800964164),(1472,53174799168551011043797504556389253126),(1473,127007486189713),(1474,828750302635278469),(1477,26389956968456),(1478,999917325649092740),(1479,137454927200439),(1480,1261037034399662085),(1481,34088551882790),(1486,103371275027230123304206358),(1487,59489890207579233004888689874076631056),(1488,53174799168551011043797504556389294086),(1489,1044962122310688903),(1491,633897239723781945918877909143),(1493,1477220814515478536),(1498,67102135271651103778979985),(1500,105015642783906),(1501,138551150108828),(1504,1612349146651205670),(1507,1477231810236194886),(1508,140754468716734),(1509,13208332683068834390054),(1510,97318457376933),(1512,136904567095465),(1513,12618036865012607426579),(1515,9150657041529354633318),(1517,8376890211578125316253144548843529),(1519,139104932864184),(1520,1153043562075881634),(1521,14647012062339038109700),(1522,15053020599039849799746),(1523,1657385142790660173),(1525,124831036734132739109339158),(1526,626464157034187868781952508037),(1527,3023129),(1530,968387732090126486),(1531,130307430523052),(1532,136354408882380),(1533,193520556679197),(1535,8191322747111268819079),(1536,108313439338637),(1541,125908847091913),(1544,118211594543305),(1545,139102315454665),(1547,4612140922126490279944),(1549,1139547059596632247),(1553,193520556802125),(1554,202323562160225),(1555,563005485268828233),(1556,1603350193733673028),(1557,76472675441733133644497041),(1558,25503432811),(1564,74961075566961964667256977),(1565,136353871487108),(1566,544758600627463339923745218568),(1567,127008492937417),(1568,2804229396311583113222),(1569,20771337609745775394498664061647290372),(1570,1761463),(1572,7637744768020833730696),(1573,13208332681420103868489),(1574,1603340847884836932),(1575,168797668150216573936684183444274720972806),(1577,1612356293946564646),(1579,2621631),(1581,13208364209366475923529),(1587,9298285049410932687038),(1588,127008023060630),(1590,1031445275041407124),(1591,9298167939327006572692),(1593,34086538362900),(1594,3910993502292410744876),(1597,968389382095954055),(1598,1139547059999326365),(1599,238045945315336),(1600,7674638256168252833927),(1601,2951807851951399550984),(1602,1153060607593316540),(1603,139104865722574),(1604,563005485335937092),(1605,1026936177184374916),(1606,13208364209366677250121),(1609,4612122918173677101092),(1610,563017030140936221),(1612,8412697197792869286036),(1613,3800421130838347137049),(1614,563017030140674077),(1616,1657393389127729200),(1617,2951807853050911178769),(1618,14647106643980540108804),(1619,1585335794821480477),(1621,14698602646),(1623,3579091732646768836616),(1626,14905446627756126642193),(1628,124809335308436),(1629,563009331210412054),(1630,4612122901679794528278),(1635,436896997912944662),(1636,1324087980348203017),(1637,7248412720),(1639,15436906723),(1640,1153058958997176526),(1642,66498484090639526938181777),(1643,7674638264415596716172),(1645,6493974569610130817159),(1646,13134644785966536564809),(1647,1067478469435760772),(1648,1396172513025081391),(1649,17181663422),(1650,3456759802610970293228846808983953707041439748),(1651,180333329383491),(1652,21475205137),(1653,14698602694),(1654,8191210155471317213326),(1656,1076486768202145926),(1660,3800358072196891090951),(1661,16711950520),(1662,828750302635278483),(1664,4612149944717901332500),(1665,563006585048571940),(1666,1711563579859968068),(1670,3579091739247999860758),(1675,59380138213393),(1676,8486470663288422318214),(1677,101165338599559),(1678,1612345298024783945),(1679,202866405638224),(1680,495449291499372592),(1683,4612122919274464075798),(1684,1914090322020401200),(1687,1860038328989663254),(1689,100616589467780),(1692,1540282755445891091),(1693,12618036868861838041110),(1695,465523892125557326400555437718122614956036),(1696,33249260510085932839911446),(1697,9335183030162929844424),(1699,14765711556),(1702,1477220814649761809),(1704,1603340847884836900),(1706,436899747497435158),(1707,563003285842878486),(1708,68725986926665),(1709,12617964804669589348377),(1711,14765670533),(1712,8276203673190378826876190141726749),(1713,10330568524685056909337),(1715,828746454143139973),(1716,120959769223301),(1717,1013431976714698897),(1718,1044962122311262409),(1721,828762947891413139),(1723,1013423728363749521),(1724,125908175888532),(1725,140753462108350),(1727,1139548160517439645),(1729,238047824592916),(1730,479135186863234662784820887092604862251012),(1732,2924853),(1735,118211594543254),(1736,4501446951832146821140),(1738,139104932839614),(1740,14094540948),(1743,34088551858198),(1749,125909182554260),(1750,16712007905),(1751,122060489285767),(1753,140752589553809),(1754,14899929286),(1755,122060220809351),(1756,32040076422541273222185026),(1757,130307430326444),(1758,14899929223),(1759,1040453574143393927),(1761,4058770140507771895876),(1765,2150098842092411620113823582699524),(1766,140752589652125),(1768,1135032455792238659),(1769,1261048029516054545),(1770,202316515500080),(1771,100617260679318),(1773,169328482099220),(1774,169334790578229),(1775,139102650998985),(1776,139102650605721),(1778,138003609215111),(1781,14765162643),(1782,12618036865013211799574),(1784,8449347462419258081413),(1785,140751515803838),(1787,2695489),(1789,16980582584),(1790,140752589652176),(1791,101167352135846),(1792,139104060448988),(1793,16980476129),(1794,1013411083510292628),(1795,887310291930628229),(1796,14429757573),(1798,1139534415548539042),(1801,15237433991081979469849),(1802,193520556818509),(1803,77380587633858430155210914),(1805,2951807853050911162376),(1807,6789090952341408063624),(1811,2621457),(1812,31133566520765789206003734),(1813,96717976576181773585661956),(1814,1153060607727730850),(1817,15906668685),(1821,9445872513899338244253),(1823,16644825292),(1825,137454457438383),(1826,7010555477762455486575),(1832,21763099804354644795244548),(1836,262470492037476332790507159556),(1837,12101501009351378804804),(1838,328801257382903825),(1840,119687567288493311217205314),(1841,120959769190533),(1842,8296352310013454361379438493581316),(1843,11437373172956055117849),(1847,121509860581509),(1848,1035949974515990728),(1849,37782953658532082238308398),(1850,13208364209365737611315),(1851,968375085693083795),(1853,12101528030949210136644),(1854,828746454008995976),(1855,8560329705973458854023),(1865,8560329695528098078856),(1866,122060556394658),(1867,1445703312832929799),(1868,1819512527802261548),(1869,1035941177416278183),(1870,33551491928950896100589612),(1871,76473782489586229948162196),(1874,1612345298226176079),(1876,208915598639149),(1878,192420978090061),(1879,119860593524904),(1880,1657385141381210181),(1881,12819202210),(1883,11438305440071300866067),(1884,1603338098971279396),(1885,1022615851892997730655971827734),(1886,88520953921552),(1890,6494042131851214160008),(1891,1261021641035620359),(1893,4848065414793214095374973951721618),(1895,1153058958460182727),(1896,1612420065151197254),(1901,1387164214124494893),(1902,927853683961716870),(1906,136351724003460),(1908,77380587633858430155284642),(1910,623991905946860888497117528197),(1911,8782535928677774487155115309834286),(1913,139104932823228),(1915,125908712800453),(1916,136349710737540),(1917,1117016417277452433),(1918,13614192578987347722262),(1919,1261055728110739476),(1920,136354543165644),(1921,15348154987922225438742),(1923,138554371514557),(1925,2150175607069896720337864199553028),(1926,563010433339490372),(1927,3023169),(1928,9445732883066818846870),(1930,37782658546666145734770756),(1932,31133418946813199999688726),(1933,463924093772226582),(1934,1612345298024587311),(1936,16778911919),(1937,14765711522),(1939,1026935627428962436),(1940,136901546704992),(1943,70126184003803232857030790),(1944,2150158273491163044391430960373764),(1945,9224407986827613700246),(1948,208915598663771),(1949,8560320698774203957381),(1950,1135030266232430748),(1952,1135007721545826428),(1953,193520556802065),(1959,7637857366808617689224),(1960,1860118044656574534),(1961,837766848812695697),(1962,53332622688273),(1964,140754199715892),(1965,202317388062737),(1967,1387137823630499845),(1968,140754468397151),(1972,9445872513895646904477),(1973,495455339148984400),(1975,11363649242107862032389),(1976,140754468593854),(1977,1914090321282146352),(1979,123709488251015),(1980,140752589406319),(1982,8818480529768602697864),(1983,8781695141206782714022),(1984,136904768167988),(1989,2693539900480882352136),(1990,14765236371),(1992,9445872513899271258321),(1993,71334740861516989099909265),(1994,9335083938325132976273),(1996,8302034753246343667857),(1998,1135044007711178776),(1999,1117024113858805935),(2000,1130507972356915350),(2003,465559453355915470246574510150974049558550),(2007,224857241894961),(2008,1022421581367271574),(2009,2150116177182228783602249391816713),(2011,1463728157239992364),(2012,202317320953929),(2013,762603104460553606615871422470),(2014,139104865411168),(2016,1315106069726666765),(2018,139103053660328),(2019,1040442027123286151),(2020,193528878342217),(2023,107604728577300715888910341),(2026,8191286718314249896081),(2027,8560320695475333529748),(2029,1139536614974398628),(2031,169328750534676),(2033,8560302670631463428232),(2034,7895909108658213396501),(2035,1459208065542299657),(2037,1441321209106374676),(2038,247727118241415188),(2039,391843407707971604),(2044,423386198627786759),(2045,139103120875677),(2046,905324690440110213),(2048,8707854109071897665669),(2049,238718269719232532),(2050,247727118509875222),(2051,391843407708004377),(2052,3468379728163981434902),(2054,139102315061269),(2055,1117002668414541833),(2056,8301863579623307223176),(2057,136904298405940),(2059,1044949476249731207),(2060,14647043593583743614985),(2061,238710573406298120),(2064,12618036868861837647879),(2066,9335178530957926088861),(2067,1585320400316342301),(2068,1878069771338817604),(2069,876598),(2070,9445872501804441936072),(2071,8117472705028484702356),(2072,9445872498501275271196),(2073,1139521217516249241),(2075,119988322697587809748828164),(2078,222122824515639),(2079,1012738318503066872746860396548),(2082,123323420585954960468361245),(2083,1365185175439622160390),(2084,96717976684280812919078967),(2086,446468079699696563647250176208109058965570),(2089,2515281262251871046538346673750044),(2090,15089733919008555704326),(2091,1031448572972048548),(2097,1040435979809603719),(2098,1008890439305175136),(2099,6491064351629503786336390813499398),(2101,15237506057473787895815),(2102,124825649622825273462874167),(2103,730469250679269274514310184966),(2105,25502392427),(2106,17115798362060730315556576780026822681),(2107,129358973813875800636145719),(2108,1020094631340591065843770769414),(2109,140754200109225),(2113,563005485268672541),(2114,1017935026518900883),(2117,8707908163813708087502),(2119,1794205),(2122,762608847153344681284072521734),(2123,153933305790469),(2124,463918594066161671),(2125,1012731970867714610003559235590),(2126,2535563673064448460006931931799569),(2127,122105418738546643587923990),(2130,1010196854899879905402200621122),(2133,4612240021110173220910),(2134,940872212810579066202964213789),(2135,31133049917337438513209366),(2136,1612345296145604655),(2138,7563903741933061734533),(2141,1139547610358988974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715289 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ac32389b910a1 0x11dc01f8f21204a 0x149c73283db17ca 0x3422889891392) (w 0x140434b810b0002 0x3340838c6d09f2 0x252c05689690276 0x24a44b680d300c2)) (q (w 0x21cc16081111122 0x114604c805f00b6 0x263473382891219 0x199437983b71122) (w 0x21cc02f811108a2 0x1a5c030894b00b6 0x334160810718da 0x1bcc1db8aa30276))) (q (q (w 0x31b434b84510cca 0x4ec06682c1020e 0x3ccc0fc80b28513 0x2b435a83cf076e) (w 0x1e5c14480611296 0x26402d887300be 0x389c0a188768583 0x2244088817502f6)) (q (w 0x17c49484350582 0x252c02d88730002 0xb0639c879700c2 0xbdc52587eb0831) (w 0x5d453b873b1622 0xb9404644198222 0x2e3c05a86590266 0x1ad40668289001a)))) (q (q (q (w 0x26244e484191122 0x2b44b48f1b0582 0x4030894b0132 0x21cc4b6805f01a6) (w 0x2362ed892900b6 0xbdc328841b0de5 0x1c34672846317ca 0xee408583b7048e)) (q (w 0x9c44d7834b19c2 0x243205acf1b0612 0x272435a80b5011a 0x34c000896d1252) (w 0x252c04c80ad12d2 0xb044c4898d00c2 0x23602d887300be 0x2d62ae833917f5))) (q (q (w 0x10cc2ab811908c5 0x6bc44880b51cc2 0x63c4b68929020e 0xcf41359056816b) (w 0x32e434f8dd706ba 0xf2402d83fb18da 0x115c19e835c819b 0x15fc25984b9138a)) (q (w 0x2d40668c870ad6 0xf241758f3303ea 0x34c07986b5171e 0x26402f80ad12d2) (w 0x2c5447a82c10512 0x409f8145121a 0x252c04681431252 0x23602d887300c2))))) (q (q (q (q (w 0x118c0668ddd12f1 0x243471f84770af6 0x1fac3bf813b028a 0x34e43868be50b72) (w 0x2b44b490210002 0x25b4494809900be 0x1844a5805b10e6 0x2d6046858501a6)) (q (w 0x41c448857f18d9 0x14940ba841909f2 0x1fac58880b51e36 0x25b42ed8be50b72) (w 0x24a40008d390e1a 0x26405689692042 0x1844a5808d0b0a 0x16c439805f01a6))) (q (q (w 0x27e403b8cae816b 0xcf47d88366835f 0x6bc261849f08ae 0x15ec32b80cd020e) (w 0x10244868e3f0792 0x2724291813b028a 0xfec21a80b509f6 0x34e437f871b01e6)) (q (w 0x262481089290002 0x26402f80ad12d2 0x1844a5808d0b0a 0x2b602d887301a6) (w 0x2d635a86e71dd1 0x3e542b28537007d 0x4112066c6c1034a 0x2244088817511ea)))) (q (q (q (w 0x237c22b84b7019a 0x4079896d1252 0x16d439c809900be 0x130c58988511c2a) (w 0x2b43ef85b90992 0x1844a5805b10e6 0x6069808d0b0a 0x18646f8c571b29)) (q (w 0x15ec27b833b0875 0x42ec1df8293053a 0xf2444b88df1b2a 0x4d2046c8df0022) (w 0x15f466a40998b46 0x3365b38518815b 0x26401f803d0a59 0x225c6098c1114a2))) (q (q (w 0x41443c409989fe 0x15cc2bf88cb11aa 0x4ec14781690aa6 0x23442d5852f1d2a) (w 0x233444b88db0132 0xc7416b409989fe 0x19c0ec829e81a7 0x6c42cb86f913c6)) (q (w 0x26406088d5002a 0x37dc221406791be 0x2344713840f00e6 0x130c062885b107a) (w 0x171c47181ff0402 0x234c00888d90b96 0x26646f86f900ce 0x189c468840f1a99)))))) (q (q (q (q (q (w 0x1e6c3248aa711ae 0x23641e08e27165e 0x19c46988df0022 0x80442d80c1907a) (w 0x237c2d781b103fe 0x404c52580ec81e7 0x216c46582a70f32 0x176c1e48eb307aa)) (q (w 0x37cc27283c10182 0x3cc13085cf0c66 0x1be404c85530b7a 0x233444b88db0362) (w 0x237c2d7801111b2 0x3abc2598a9e8133 0x15cc07b85c7102e 0x237c04c83550df6))) (q (q (w 0x191c5f2867c8133 0x281c15a909b101e 0xda40a28e970f3a 0x3acc465833f00c2) (w 0x69446688db011a 0x225c3328d95076e 0x237c0238dfb153e 0x235403388d302de)) (q (w 0x179c66740618132 0x40447386a10a2e 0x440f683950206 0x38b47e284bf0d6a) (w 0x277454f86f5112e 0xf0c6fd89db06de 0x26446a80471b2a 0xf0434140c191be)))) (q (q (q (w 0x203c06081fd107a 0xa6c1e7813b0f3a 0x216c1b789db1196 0xedc0d28dfb00c2) (w 0x11c54f86651b2a 0x18646f809911aa 0x18443c857f06e9 0x225c04c88d5008e)) (q (w 0x189c4ee406191be 0xaac779409991be 0x3142e8817f067e 0x1bec2b98b75057e) (w 0x30604c88df17be 0x154c231864b1a2d 0x425c4d6870d1ca2 0xad412e834902f2))) (q (q (w 0x51478d90990b26 0x3d6423e885b10f2 0x19c46988cd11b6 0x235c21a80610b0a) (w 0x232c00888d90132 0x237c37a80c111aa 0x1842bd83be8183 0x122c24d90ba81db)) (q (w 0x3bcc41d89ad0252 0x37ec060833f01da 0x30646f80110dea 0x34cc1b140f3811a) (w 0x21146dd825908d6 0x2d44e3883b1ed2 0x244c09486b50dea 0x225c079857f04ea))))) (q (q (q (q (w 0x237c060809900c2 0x26b42bf808c816b 0x30405a86f511be 0x26444b842b11be) (w 0xefa046c8df0182 0x237c07689c70cae 0x234c046883500c2 0x167c030406780ce)) (q (w 0x237c033804711aa 0x186263867c808f 0x3752033c2cb18a5 0xf9a046c4a515da) (w 0x34ec4a54099894a 0x4f45b840b5927a 0x1bec8168dfc8183 0x2182076c573086a))) (q (q (w 0x3b446185731c1a 0xd1427e8dec81db 0x3ce1a1843f16a6 0x321436b84931a85) (w 0x3c0471640f78ae6 0x15cc37b8e030cae 0x4d637b8881020b 0x416461810501d9)) (q (w 0x214403cc1fd00f1 0xf540bfc2ef05f2 0x4141948a4b0f32 0x24ac08384350612) (w 0x289c094812d023e 0xedc0ac8046820b 0x20ac5c74159879e 0x13642dc858502fe)))) (q (q (q (w 0x1e7c40789f50d6a 0x24ac09484350f3a 0x4b4082890d023e 0x47c495815912ae) (w 0x5660968105121a 0x24ac0238a4d1399 0x564082812d023e 0x4144618134820b)) (q (w 0x15fc5f68046826b 0x1eba0accef9020a 0x1464237846909de 0x40e14e81030346) (w 0x2ac40bfcc010a35 0x3be404281fd03e2 0x2f5a0d1c0bb0526 0x37c3f682df05b2))) (q (q (w 0x38fc20180a51972 0x40c0d185850a56 0x53409d8105086a 0x4d44ab8ef9010a) (w 0x120c05d815903fa 0x4d40aa890d0276 0x120a052c1591122 0x28c0bf4103826a)) (q (w 0xebc7a9417f9df2 0x6be4618bcd0347 0x10420281a31069 0x12c425988c3035e) (w 0x7f405e835101be 0x79c53140df810a 0x3c277835103ba 0x3e0fe85190806))))))) (q (q (q (q (q (q (w 0x9dc13486150ce5 0x3dca0d1cbcd035e 0x412474c879d05ee 0xcec1d7829b0cca) (w 0x123c3748389057a 0x10446181a301d2 0x24a423b87730806 0x331c44882b512da)) (q (w 0x16144ec41a392ae 0x13e434d80810346 0x37c217800f0d2e 0x29408184d902fe) (w 0x4d44ab81591122 0x41421a81fd010a 0x14740a98ef90276 0x1b5a007c155121a))) (q (q (w 0x21635a86db0916 0x94325870d14e9 0x20d2052c5e30bc2 0x1b5a049c0910126) (w 0xf9206fc6d517ee 0x3c4a541038266 0x40cc49e400f82ae 0x11a082c8c3001e)) (q (w 0x9bc3ab41358922 0xfc71d833a82b3 0x338c149829d05ba 0x4485d8f711b2a) (w 0x11a0bfc6f50d6a 0x6be37a81a3a0f6 0xcec7b586470605 0x22b4580894109b2)))) (q (q (q (w 0xa7414981af1262 0x42ec35a86ed0cca 0x365416e85850022 0xedc0d8c6f51ee2) (w 0xf2c2b98e1683bb 0x1ad40d886f5115a 0x79c0d9894083cf 0x6c41e58e170aa6)) (q (w 0x24c437a86b5115a 0x1aa20d8c1dd035e 0x11c37a81b10036 0x6ce0fe8fd48363) (w 0x11a0eec28b008d 0x3f412141e78466 0x56c495411d823a 0x1a6413241ed82a2))) (q (q (w 0x8ce5e8804683eb 0x11a12cc00112c1 0x248c369407f80fe 0x4e009804684bb) (w 0x32a130c55f0d91 0x108427f8ddf007a 0x32e2af8ad0807b 0xfa134c0290e5d)) (q (w 0xb3a135c5a10b4e 0x5a4097426f8df2 0x9c60088e70825f 0x18a13ac1f9137d) (w 0x5414f400b8016 0x9de0088c6680c7 0x8ea07cc0f90a99 0xf64493423b801a))))) (q (q (q (q (w 0xa2e1ec88e48513 0x201a147c1f90d7d 0x5c090429d8c76 0x4860088546802f) (w 0x27da14fc1150895 0x137c4fc42ab8aaa 0x7160fc81c4857b 0x35213fc1f904fd)) (q (w 0xc2484f40d5855a 0xafe1bb8046855b 0x11a160c2fd008d 0x8ac023422d845a) (w 0xb3e31480468457 0x11a16bc62d008d 0xdb402342d98c4a 0xb9617d804685bb))) (q (q (w 0x11a13ec27d008d 0x25402340918122 0x25e04b8046812b 0x11a045c08b008d) (w 0x1ec0234087810e 0x20e041804680f7 0x11a118c231008d 0xcdc02342fb86d6)) (q (w 0x9ce139804685fb 0x11a126c24d008d 0x944023424f849e 0x95e12b804684a3) (w 0x11a12ac255008d 0x8d4023422f845e 0x23e0478046846b 0x11a13dc27b008d)))) (q (q (q (w 0x94c023427984f2 0x6e00d804684a7 0x11a140c281008d 0x79c2f94047850a) (w 0x99e1338046850b 0x18a181c2bf0d55 0x2c426406383b2 0x8c195400b9112)) (q (w 0x3a20bbc11302ee 0xcae05182c1010e 0x224219bc25307ad 0x48219cc873200a) (w 0xc4219dc3cb0cde 0x4c411b850b1e42 0x193432483f08263 0x3a6441987a70d92))) (q (q (w 0x376c44e8af90efe 0x2a5c81e42378612 0xcfe6b68f2e867b 0x1fc1398d7307ad) (w 0x15a2139c2fb0116 0x13fc2bf8a4118f6 0x119463e83928693 0x2144807877686a3)) (q (w 0xbc7eb4367927a 0x37dc713402f8062 0x182018c85106ce 0x4ec5da40618cce) (w 0x25dc6f6890d0b0a 0xd9e20788c31ab6 0xd821b5c2e519ad 0x14621b6c2531dca)))))) (q (q (q (q (q (w 0x1fc1eb4377872e 0x89e01482268727 0xfa1cac08b1acd 0x5ac1b043af8ace) (w 0x39bc6b443bf84a6 0x33ac2b6819c8783 0x7220cec58f0782 0x1b9c35441c982a6)) (q (w 0xafc35443c186c2 0xf6616783028787 0x2e32070c0e11095 0x3744a743e58266) (w 0xfa40b082a1080a 0x3a542a983e514f2 0x254445885ab1b6e 0x255c4f184ff0022))) (q (q (w 0x1d2c0c980f08543 0x3a643be822319ca 0x1e0c1c286b10776 0x3441da8ddb1a06) (w 0x240c104859d0612 0x192416b86ab05ba 0x444a889531232 0x1cf403e80e08327)) (q (w 0x1a6c289855302be 0x189c1fd9017103e 0x48c1eb8193129e 0x69408381e50266) (w 0x116203ec6c112ae 0xcfa070c41d0106 0x140c07083d7011e 0xb5c35540e18a2e)))) (q (q (q (w 0xab20c9c2bf0247 0x19345958773194a 0xab636386c90d62 0x39f2069c4ff01a5) (w 0x202c47e884b0122 0x95c30b433f8bba 0x8d454443858846 0x3621f2c25b0bae)) (q (w 0x10c206cc2d9083e 0xf9e2328d9909ce 0xc940d485590329 0x1dc0018023003e) (w 0xd2c0b98e27048e 0x26343a08a290f32 0x1df4525871f0e96 0x376c1dc833d0eea))) (q (q (w 0x240c53d81450612 0x254c16b86ab05ba 0x444499801112a2 0x5ce2028a788047) (w 0xaa20d4c40506fd 0x3e02192c12b0462 0xb74091434b859e 0x106627f8d1887e3)) (q (w 0xffc07e81e70485 0x9cc382441b93b6 0x1fc0458819029e 0x292412989ea829f) (w 0x5540a782bf0312 0xafc19f8f28829f 0xf5a139d0651266 0x624645807f0a06))))) (q (q (q (q (w 0x88c079433f872a 0x297468082091796 0x1dd457c898d1312 0xf64794894f1bb6) (w 0xafc008895112a6 0x3ce0a789030612 0xafc4a78273067d 0x3cc0838233029f)) (q (w 0x53a079c933057e 0x3ce07988af0696 0xa920a7c08b0319 0x2ee418c8361049a) (w 0xc6c19b4273917e 0x3ca19bc9ef13d6 0x79c22f40f38326 0x3ce0798956867f))) (q (q (w 0x22c13d811d07ad 0x96c546427b80fe 0x1b04794434b84aa 0x108603d8cda86c3) (w 0xf5c215c2c1014e 0x10c60fc8645176a 0x16002810b1045 0x19ca1b0c2dd06c1)) (q (w 0x3ddc55d443b8526 0x36641d7444b8b2e 0x3121d7c47f0a2a 0x11462e785cb0ace) (w 0x2de4228859b00b1 0x1fc04583d680b3 0x1156115837288a3 0x115e129807b0501)))) (q (q (q (w 0xbf4129816b0a11 0xbf41b4845482d7 0x3ce079894088ab 0xe8422a813501bd) (w 0xf240b48f1081bf 0x1ad406f43a18b56 0x118a06fc2fd001a 0xa417344559f5e)) (q (w 0x11ae115812688bf 0x1a5c6f28cf10a59 0xfa237c6ef0de2 0xfa23ecbf50a9e) (w 0x320407380a90172 0x13ac272803e8173 0x39ca241c0b908ff 0x11ac18844879a3a))) (q (q (w 0x3de4836446b93b6 0x1bc5d5448b876e 0x110c180834e80df 0x103c26c81191cf6) (w 0x90414043019312 0xedc7598ae10582 0x8141c6434f801a 0x10a635a8428871b)) (q (w 0xd661ac838b0501 0x3124164848f09dd 0x21a2248c0a701d2 0xb04248449381e6) (w 0x6340a684508937 0x29c16080e8829b 0xb94176449d83f2 0x9441e5849f8176)))))))) (q (q (q (q (q (q (q (w 0x195c70044a58cde 0x10a637b8428895f 0x414a258c55b1845 0x12ce4c489770232) (w 0x66e2d2819b0389 0x134c5f287a5207d 0xf46da41c58992 0xf60068ddf04d6)) (q (w 0x3c841d18167051d 0x59e2bf86b509fe 0xa3e03d808707ad 0x3acc1bc822b0935) (w 0xf4224dc00d0796 0x2a74668813b16d6 0x163c0ef803f07ea 0xa3c0508c4883bf))) (q (q (w 0x12de11a8df087a3 0x79c06144b9926a 0x49407e8243043e 0xa364d2828c8187) (w 0xabe2b182af145d 0x38e19581d301c5 0xeba0e9cba120cd 0x13fc7bb8db5154a)) (q (w 0x37544ea43af801a 0x12ee00684ba897f 0x3662272c12d07ad 0x12f2275c4ff115e) (w 0x23c2468515042e 0x31a422c8453047a 0x341fa84ff083e 0x21ca11ec2d9042f)))) (q (q (q (w 0x3faa20fc2dd05f6 0x20da229c7a10efe 0x136c61e448d812a 0x13ce49e8851201e) (w 0x1ec2108399069d 0x2a43b38f331632 0x7e4081803f1876 0x24341a085ab02ce)) (q (w 0x3401e86b51bc2 0x36fc0f48c2a80f7 0x3427f85ab094a 0xd06336812082cf) (w 0x1e84588877f0bb1 0x4f40a0870a869f 0xc24802833d0666 0x333c07c43338222))) (q (q (w 0xc2455940f9807e 0x3c344b0439985f2 0x96c2f844f787d2 0x14462d582e08a13) (w 0x58e16e81630781 0xf062a9800d1e45 0xee417b80290531 0xf546708ad71bb6)) (q (w 0x1e843c5877f079e 0xb3c35342998612 0x33943a381908a3f 0xa4122898d17c6) (w 0x2e4c57c8797027a 0xc241e7829b13c2 0x148e7ce81228323 0x1496445812910d9))))) (q (q (q (q (w 0x149e43581291111 0x1242295c5ab0675 0x65c14783d70076 0x7e461581cb0842) (w 0x29c16083ab0526 0x2ec1ee403b801a 0x2c641c782a51d66 0x3cea053c00d03f2)) (q (w 0x3e20cbc2cf046a 0x10646c78c0b07ea 0x357c27384bd0272 0x4427f8d471472) (w 0x4e64af890c81f3 0x13fc7bb81e90a29 0x120c05083d68397 0xeae14782071892))) (q (q (w 0xeac07480a9007d 0x81e14782071df6 0x3a521d5c2e51d89 0x22c0f643dd801a) (w 0x3a740338a2e8843 0x193c52e880f1a3a 0x1f9434386b10d66 0x35645688aef0fbe)) (q (w 0x25b449e84d91552 0x311448644839252 0x984419877f1bb6 0x120c00089610c92) (w 0x124608883c112d2 0x98449e864904b1 0x1dfc3f088331552 0x9660888ddb0e7a)))) (q (q (q (w 0xb645fc85a3042d 0x2a0c6ed4217987e 0x403c26d8b58897b 0x2e02296c93d10a2) (w 0x50409e87a11622 0x1364554897b0fd6 0x96401e89748a5f 0xf04088852f127a)) (q (w 0x966439892912da 0x226c09e80711c55 0x1e8426c897b02f6 0x4f655487eb1622) (w 0x2aa43f587a10165 0x59c03d40b3927a 0xd0c059857f15ba 0x24f455487eb0f16))) (q (q (w 0xf3a03dc3c112ae 0x309c44e8c9305ce 0x4f4089807b12ea 0x24f455487eb0f42) (w 0x255c494896d0782 0xa6411e896880f7 0x163c0ce8833007e 0xf44ba86490d92)) (q (w 0x25b41e0800112c2 0x1ec00688731252 0x255c43982591122 0xe0c0778fb280f7) (w 0xf544bd817b059a 0x4441e7806d0356 0x10c41a886fc80db 0x16ac0fc83a108fa)))))) (q (q (q (q (q (w 0x4ec059c00d0792 0x1b4448852d12f6 0x1e84588877f0eaa 0x24f426c8aa90fd6) (w 0xf044b6892912ae 0x5e40278b3681df 0x2cc4eb404f80d6 0x24a428e81690296)) (q (w 0x44c085804f121a 0x1b4448890d01de 0x1e84588877f0eaa 0x24f426c8aa90fd6) (w 0xf044b6892912ae 0x306c2488974809f 0x77a059c873042e 0x215c2da80d90b0a))) (q (q (w 0x20c426f8b1113ea 0x19243648aef1066 0x44ba86fd12c2 0x344ab83c10692) (w 0x243402780b31122 0x13e4ab887300f6 0x1fac2da80990b75 0x1d0458889930f3e)) (q (w 0x32ac01f407b8e76 0x2ce25e81388133 0xe8a06cc00d0549 0x341bc40ef801a) (w 0x52e0068bb88273 0x2f820b3c00d0711 0x3451f419d801a 0x85e006846c83bf)))) (q (q (q (w 0xc4211ec00d084d 0x340934259801a 0xa960068578824f 0x30aa188c00d1ed1) (w 0x348194349801a 0xde6006902e86a3 0x2e321c4c00d1c19 0x3475943a1801a)) (q (w 0xe2e006838a8747 0xa1a213c00d2049 0x3413f4287801a 0xdd6006837484ff) (w 0x11aa218c00d0861 0x341ac446b801a 0x4c6006813086b3 0x66a139c00d04e5))) (q (q (w 0x12ec027400d801a 0xac400183868337 0x1d647e08a850096 0x1dbc3b587250e96) (w 0xf541e782f30706 0x1e640d581ad1c4e 0x1c1c39e889d1452 0xf042ed819b12ea)) (q (w 0x2244439811112da 0x192402580b28007 0xc4b0819b12ea 0x13c1e088910222) (w 0x15d40e5400390e6 0xe001804f0097 0xa5a027c3e901b9 0x13fc6c78cab074a))))) (q (q (q (q (w 0x97418e83a48167 0x72e08f84508337 0x1142001c9b30005 0x46e0c581870236) (w 0x9763bf875500d9 0x1a920b4c1690831 0x13fc0cd4297859e 0x1bd414b819b8d6a)) (q (w 0x243a18ec0030563 0x1f8421f813d0e7a 0x10244c3413d9552 0xfa477b8383964e) (w 0x30b409e81070a2e 0x1f843f18993154e 0x8cc16e84ff1552 0xc008809d0782))) (q (q (w 0x240b14387863a 0x2a7420c813d1d36 0x25ec09d8af1068e 0xe0a09ec4d90022) (w 0x41c28b8c9907d2 0x264c5538c2d027a 0x13fc55487e10fc6 0xf041c38011013a)) (q (w 0xf3a09ec31d0006 0x1e8439e8ab708be 0x22742dd87eb0fc2 0x36d4204899c82c7) (w 0xedc41985ab0d8e 0x376c57c87fb0efe 0xc24008886d0e7a 0x36f40b088108707)))) (q (q (q (w 0x366477b826b1b1e 0xe0c08381730a2e 0x107c42f887509fe 0x4404e83c10466) (w 0x58609e831d0006 0x217c16e845702d1 0x376c10f82ef106e 0x41c6a88ca111fa)) (q (w 0x145c3bf87f1101e 0xfa4419882d105e 0x192427f80dd0d92 0xc7443a816110d6) (w 0xf0409e886d09b2 0x34a09ec0030022 0x1ec0bd40d38dea 0x351c2be83e680f7))) (q (q (w 0x2bc41a38ef7007e 0x586008809d09fe 0x1b1c13884a12155 0x20cc2d583bb0d92) (w 0x23fc18482991b3e 0x8cc0b082dd0276 0x4449b89391222 0x11dc2c1416190ca)) (q (w 0xefc3d481e907de 0xedc179877105ba 0xf3c1ea8fdf11fe 0x1e843bf8299020e) (w 0x88c4198d470a2e 0x37468186c907d2 0x22740b089351636 0x244443285af09fe))))))) (q (q (q (q (q (q (w 0x4404e89371272 0xc1e082b1127e 0x34c0cd413d827a 0xc008809d0dea) (w 0x347485586c881a7 0x1e0c3fd883319c2 0x12f439e877f0d0e 0x1aa20b0c3091bb6)) (q (w 0x4440b0416985ba 0xf044a882a1110e 0xd0c21f80030022 0x640ec846e8337) (w 0x278c22585970df2 0xc27f80110336 0x3cf42d582708033 0xc47882a101f2))) (q (q (w 0xedc3578b0681f3 0x11bc167830515ee 0x1be47bb866105ba 0x3e467d85971b5a) (w 0x13fc47880110032 0x66001813d01a6 0x11bc42f83b70535 0x165c37c82dd0276)) (q (w 0x644348cfb13c6 0x66001813d0022 0x278a069c2dd0465 0x165c37c846f00c6) (w 0xc00880191266 0x363a00cc9b3027a 0x3f8a031c21702b6 0x28644e040f9812a)))) (q (q (q (w 0x1bcc21d8662827b 0x117434a83b7091e 0x23c0cb829b0bee 0x2a741d0813b1c12) (w 0xfec4be80110b56 0x65e16b89dd0b1e 0x1dd42d48f5116c5 0xa6c194845d076e)) (q (w 0x4ec204808f07fa 0xf741708db507ae 0x16ac50682db153a 0x27744b583091b5a) (w 0x224c088801105ae 0x277428886a51676 0x12a44ad419b85ae 0x192473986770b6e))) (q (q (w 0xf543b886c917ca 0x1ac435983bb1066 0x1f843fd863d0d0e 0x12f457c877f0f32) (w 0x10fc1848ddb0e7a 0x222a10bc89d0686 0x44453c8889009e 0x65c0cd8217020e)) (q (w 0x21aa0cbc5110022 0x41c4be8a79009e 0x65c43688750706 0x65e16b89dd0022) (w 0x65c44380f510d1 0xf0416b8dad0a22 0x243a07ac0030032 0x65e16b89dd07e2))))) (q (q (q (q (w 0x28a41ea82130355 0x1442df87070f32 0xfc4288887d0222 0x65e0cb889d2056) (w 0x36b40cb83f11205 0xfc442f419785ae 0x641e080f5032e 0xc00c81930006)) (q (w 0x11ec3da8bc68007 0x12046e14019890a 0x3d62b287d7090a 0x1214240847b1b85) (w 0x272c01b838e832f 0xf5c19084050bea 0x3ac473d419b83d2 0x1ffc52e8b0f1012))) (q (q (w 0x3c046b541ab89a2 0x85e01682888427 0x42c82a901915d1 0x331c7308fef08c6) (w 0x161c2ad814509b2 0xac62af848284d7 0x1fbc30482891851 0xb6e32481750e76)) (q (w 0x3a7441786b30d01 0x31346e187f30cd2 0x2e42170c5d50c92 0xa247f386090e76) (w 0x192410482e10516 0xc160f48d9885c3 0x313216dcf1b05b5 0x42c14580ff0fea)))) (q (q (q (w 0x3fe78d864905b6 0x115459590191715 0xb6e0a28d59198e 0xcec51782a70339) (w 0x6762d785850b12 0xc8427483f51f25 0x21445c181f9104a 0x154c2ad819d057a)) (q (w 0xc4a5896d1252 0x423c4ba85af0dfa 0x2bbc269819c863b 0x2584324831d1a4e) (w 0x42c16d893d0002 0x355c7f683bb020e 0x1bf414d8339061e 0x25b4494839d12ea))) (q (q (w 0x21cc48681450b5e 0x5d216dc0031296 0x2c444c48507201a 0x643dd87b10cca) (w 0xc760a28565178e 0x1d141a48665093d 0x2aa44bd87df020e 0x15fc01d83a3063a)) (q (w 0x326c448900f0482 0x103c85787230b0e 0x24a449e84d90fda 0x25a478d85af12da) (w 0x252c439890d028a 0xc7616d800312ea 0x5e47ad810b1ca1 0x1dfc405817502ee)))))) (q (q (q (q (q (w 0x31343fb87ef1622 0xd1e18484850902 0x14f429d87bd1391 0x426418483470aca) (w 0xd1e0a290050baa 0x1fac1c1ce5118fd 0x2f9432585bb1a2e 0x44c085905508c6)) (q (w 0xd1c6aa83879fda 0x10d40008961068f 0x25b44949099063a 0x51416d89691e36) (w 0xc4a58873121a 0x42c59488dc863b 0x1f4c3f588010226 0x25a418e82991fda))) (q (q (w 0x24a4486814505b6 0x21cc001894b12da 0x26ac83181e885b7 0x16141e486ef0d32) (w 0x118c82a89a6863b 0x25221dfcff9198e 0xbdc1838c75212a 0xf3c1ea8dd7059a)) (q (w 0x4fc3d0877f1326 0xefc3f587e10276 0x95418e8ff90b72 0x154c2aa855f1122) (w 0xc4a5896d1252 0xc766ac84d90686 0x191c1e0c5d70a11 0x324c5778961043e)))) (q (q (q (w 0x24f426c831d184e 0x25d42d786fd05b6 0x21cc001894b073a 0x209473f8304863b) (w 0x1bbc33686950d2e 0x16141e4908f0242 0x13a480043058b5e 0x7e441283d70642)) (q (w 0x423c3228b831f8e 0xaf44288fc703d2 0x154c2af8891060a 0xb642d786fd05b6) (w 0xc4a5839d12ea 0x30e2182c969063a 0xf5444882ef0c8a 0x20cc42887a1069e))) (q (q (w 0x2bbc36484c309be 0x25843248255060a 0xe744ba831d0002 0x21cc001894b12d2) (w 0x1243ef430585b6 0x1c2c73090450ec6 0x386c038901911ea 0x42bc2ae8143027e)) (q (w 0xc7620784d90222 0x2e3c2b286650031 0x662c285870b12 0x2dec3ef84810965) (w 0x24a418e80190b72 0x103c26c834312da 0x25d435a80031296 0xd9c2bf803a8033))))) (q (q (q (q (w 0x2f6c036868d1122 0x2c443bf87551312 0x1fac3ef900f0f42 0x25d400c8aa91642) (w 0xd0c2d7896d1252 0xc4a5840f09b2 0x5f40ba4019927a 0x118c03590550077)) (q (w 0x103c18f8cc70e46 0x406482a80c880db 0xc7c2c48e6108c6 0x1a3c6c140c9881e) (w 0x2af483a87eb02e2 0x50c09f80c90b72 0x103c00c8d5900da 0x25b4494893d09b2))) (q (q (w 0x661a180031296 0x400c53b830b08a9 0x3d60cb80f50222 0x41ac3cf89971f75) (w 0x1ce43a08a4b14ba 0x2e720b8c1750e76 0xf5c3ff83fd0fa2 0xf6c021857f139e)) (q (w 0x44408590551122 0x118c0b881070226 0xc4a5896d1252 0x2f9a0b8c00112c2) (w 0x3d40b884d31a3e 0x16142c38b8f0cca 0x25842ea896d1252 0x333c4ba86b506a6)))) (q (q (q (w 0x3c6c2fc80190002 0xf5207ac0031296 0xc8c2dc8d510cf6 0x1fbc3c687df02ea) (w 0x1f2c4c487a11622 0x14f429d89c90fa6 0x402478d85d50aca 0x2c443bf817682e3)) (q (w 0x13ec27e87eb07b6 0x6ec68685b50d22 0x3d6c728417182e2 0x203c0bc90971a72) (w 0x1f9420a8b111312 0x385438c87eb0fbe 0x3d40b8864b09a6 0xc4a5896d1252))) (q (q (w 0x640008961086a 0x3f3c5f38f0a81eb 0x297458887ef1012 0x2b3433288010ff6) (w 0x17542c28521171e 0xf2409f81430276 0xcbc6c480a482ef 0x118c47a82232036)) (q (w 0x29609f81430aca 0x5f608c84c91459 0x2962b281110149 0x29744cb8fcf1b95) (w 0x2c4422987ef0f1a 0x1fac3f087df0f42 0x2240f141978baa 0x2a40f483d7038e))))))))) (q (q (q (q (q (q (q (q (w 0xf14799882504ea 0x2c4c261885103f2 0xc8c75c40898b72 0x65c3f7878d1882) (w 0x155c44880890fc2 0x29429b853d0a76 0x10d44b689290aa6 0x1ad400089610baa)) (q (w 0x4fc0a1813b12ea 0xc4a585f902fa 0x92433b8bc08113 0x1d8c1f784710bbe) (w 0x3f3c47a870b0f52 0x2c443f78a5d132e 0x1fac3f087df0f42 0x10d449480890b6a))) (q (q (w 0x50c00089610baa 0x226001894b027e 0x134c71f81e11ed5 0x5dc04484770c96) (w 0x1ad41a980f50792 0x252c4b6892912ea 0x333c4b083430006 0x2262fc80190002)) (q (w 0x1dfc835800507c1 0x20cc413883105a2 0x199436287f9160e 0xf2437786f10d5e) (w 0x252c4b689290b0a 0x88c10486490006 0x156c07f40059a06 0x25b449480051a4e)))) (q (q (q (w 0xc4a586490556 0x4642ad828a800b 0x1f7c57790290b3a 0x23d446e8be50fc2) (w 0x1bf41558223000a 0x22436086491a06 0x6421a800112c2 0x252c2d7896d1252)) (q (w 0x21cc16d83050006 0x2a4444e82e6800b 0x12846dc86b10a72 0x24a44b08dab104a) (w 0x66184895712da 0x264c15789890bd1 0x1c8c39d8739098e 0x1c2c80c841102f2))) (q (q (w 0x6d41108e990ed6 0x25b449480190c92 0x42c0898107061e 0xa6c1dd83092006) (w 0x2434001894b028a 0x260474b903c8033 0x62044c7d90f5a 0x51480180891d5a)) (q (w 0xc4a5890d0612 0x92a00cc92912da 0x1d8c81e8797131a 0x42c00c8ff90e16) (w 0x25b449490030226 0x252c48681450612 0x25d484781a50006 0x29606288c88113))))) (q (q (q (q (w 0xce48478089127a 0xe740a2800512ae 0x252c486887312d2 0x423c7cf40898006) (w 0x3b444882a5095e 0xc4a58145215e 0x15cc41d83a31af6 0x35c49e40a98dee)) (q (w 0x1bdc2b983890152 0x8743e940a98d6a 0x42c05a80d78e16 0x24a480180190226) (w 0x42640a2830912da 0x24f448680031296 0x3ce45738dec8033 0x1ecc5e340f589f6))) (q (q (w 0x19344c081610b3a 0x3d42c58db90fb2 0x4662079099028a 0x620b0c47f0b91) (w 0x423c0528975034a 0x22405481450672 0xc4a5890d10e6 0x3ef200cc00512ae)) (q (w 0x2c12044c019000a 0x400c6398a770616 0x66c12f8824814b 0x2a62ba85d71b56) (w 0xe6c80782ef040d 0x102c26384ad0e46 0x81c4284197927a 0x36e20cdc2ef05f2)))) (q (q (q (w 0x2c2434386b11456 0x258432481970336 0x19140fd908f0152 0x29408381111122) (w 0xc4a5896d1252 0x24f44ba834312ae 0x1a246978796832f 0x19240cd8b0907aa)) (q (w 0x7ec84780a912c2 0x41c08888910c8a 0x252c4b680a5032e 0x144ab800310e6) (w 0x2244ba80190686 0x10bc1a5419792d2 0x8046bb81f3016e 0xc439893b10a2))) (q (q (w 0x167c00c83c9127a 0x2a20ddc00512ae 0x224432281fb211e 0x21cc0dd81070222) (w 0x22400c800512ae 0x20cc21c8d048153 0x1dfc0bd867d0fe6 0xca439d880b0ef6)) (q (w 0x1c020bdc6490b3a 0xfa484790290336 0x41c08885191122 0x19943368b0302f6) (w 0xc1c34f831b171e 0x192412a83631f42 0xf242cf80a912c2 0x21cc49e81970276)))))) (q (q (q (q (q (w 0x25d400c800512ae 0x84a054c9690112 0x13b407c8b0307ea 0xb6442888571d26) (w 0x25840838649080e 0x25a405480010136 0x2244ba800512ae 0x3ce45e38db88153)) (q (w 0x2a9c05a87bf0d8e 0x1e643cd89891326 0x103c4b689290f2e 0xf5205ac94b127a) (w 0x209425080b50336 0x25b405281071b56 0x252c857889112ae 0x1914847893d0006))) (q (q (w 0xc4a590af1122 0x2d649e89750686 0x3ccc58186bb02c1 0x4ec2cf82011aee) (w 0xc400c83c9016a 0x17e44a5893d081e 0x21cc00180890152 0xe3a05ac00512ae)) (q (w 0x11fc09980a10656 0x167c2ba908f08e6 0x1fec56640f98402 0x444857859d0276) (w 0x175432480f91122 0x103c01880b512c2 0x2244ba8873127a 0x2a42fc80031296)))) (q (q (q (w 0x255c2cf80190792 0xd45814019800a 0x13b401ac2010b92 0x1924203885110ae) (w 0x404d8961020e 0x144ab859f0032 0xd2002c08912ea 0x157c03d40198b3e)) (q (w 0x262419a40358222 0x1ee39d87391496 0x60a044c55b0521 0x2a604880790b82) (w 0x139205ac4510305 0x191405a40f9823e 0x4a417d815503ee 0x47e2bf8348816b))) (q (q (w 0x2c520b0c3991219 0x69c73080cf00d2 0x1ca44fa8f43204e 0x43408a879d0f3e) (w 0x24a417c816107aa 0x136c001894b12da 0xb041d14069927a 0x7f405b807903e6)) (q (w 0x409c5988be680f3 0xa6c76d8e98819f 0x1dcc3cc8ca51496 0x161c18490491cc2) (w 0xedc77741618b12 0x1fac33282f30242 0x409c32580cf1666 0xf944b081610aba))))) (q (q (q (q (w 0x16bc4b6892912d2 0x1614001894b121a 0x33e00e893d09b2 0x13ba090c1fd1e65) (w 0x8b462480410806 0x5ee160832b0146 0x17e40bd83a30241 0x1ad404881fd019e)) (q (w 0x2144007807901f2 0x16bc0d2858500d2 0x3a2067c005127a 0x3bdc79382c10156) (w 0x68428c80d9104a 0x7bc64380bb033e 0x2440fe81b303e6 0x3d7c21e40ab8a06))) (q (q (w 0x146458a83e9022a 0x16ec81385531cc2 0x1e7c5258aa713ea 0x52429087990f36) (w 0x2ac1db8d9f079e 0x33c49580eb0a06 0x24a426c807901f2 0xc240d285af12da)) (q (w 0x2144002800f0b0a 0x252c49e890d00d2 0x420c0b1400f8006 0x2bba034c55f09b2) (w 0x1a44ba40798c8e 0x24f4486896d001e 0x6542ab81ac801f 0xa7c3ac832f1f82)))) (q (q (q (w 0x1c2c3b58115142e 0x1d2c1dd83b905ee 0xf3c1ea8ae515fa 0x1dfc3aa8989207a) (w 0x1fac3f087df0f42 0x2ae18484d90b72 0x24344b68929001e 0x3e001894b127a)) (q (w 0xc6434c8ecb171d 0x9541e4835d0636 0x55417d89eb049a 0x2bc09690b4819f) (w 0x22c11680cf1c7e 0x55417d833704e6 0x27ca007c005001e 0xf12057c55f0b32))) (q (q (w 0x11dc4288825020a 0x40f41ea877305f2 0x33e0fb896d1252 0x209473d834112d1) (w 0x16ec2b284770902 0x1e6c3cf8aa713ea 0x13642d7896d1252 0x33c2c485870b0a)) (q (w 0x3fec36085890b0e 0xc4a5893d0b0a 0x33e002800f1122 0xe8c1e582c7084d) (w 0x15fc35a8129019e 0x14007889103ee 0x1f7c2589048819f 0x7cc09d87450f2e))))))) (q (q (q (q (q (q (w 0x24a44b482eb081e 0x24f448681f712da 0x1614002800f1122 0xc4a585890b0e) (w 0x100427b40e98cca 0x4a40af88250a32 0x9dc3368697211e 0x14378866501d2)) (q (w 0x24f426c800f1122 0x25d42d786fd0b0a 0x2be4026826881d3 0xedc5c989e10536) (w 0x140b780cf01d2 0x1364868309001e 0x5ec05083ab01b1 0x2b5c1ab903c819f))) (q (q (w 0x26245728afd1bb6 0x1fac3ef87a10efe 0x252c4b689290b72 0x243449e84d90006) (w 0x2d4448404d809a 0x3e0268005001e 0x1361e78cb507a9 0x45c27e8ded1d6d)) (q (w 0x376c56b8029194a 0x1e644c689891496 0x1cc43b0804d0f2e 0x16242c38e610ee6) (w 0x2b9457e90468053 0x27d45fd8160809b 0xf5452a879f0446 0x45419e40b58612)))) (q (q (q (w 0x161c18481610ee6 0xb644b440e98b12 0x434082c04716a6 0xca47b78241043e) (w 0x1dfc1d883cf15ae 0x2fec3f587a10f16 0x2d417782f701d2 0xc4a5896d1252)) (q (w 0x3c04b890d0612 0x41c19e40b5800a 0x155c26483790ee6 0x16d45fd85b90aa6) (w 0x87c08241178612 0x3dbc1208ae505de 0xf3c1ea8ad71db6 0x1e2c3bf83b11312))) (q (q (w 0x24a43f587df0f42 0xc24001894b12da 0x45c002800f012e 0x2d415e885103fa) (w 0x2434002896d1252 0x6007800112c2 0xedc3788df31ef9 0x4ec77c829b07fa)) (q (w 0xdec37e8e3f104a 0xd441c881f7211e 0x25c00088910252 0x14007890d0b5e) (w 0x3a643598c9c8003 0x63205ac773145e 0xab2082cd1b01f2 0x1daa08bc3d50ea2))))) (q (q (q (q (w 0x349c35982f3194a 0x48644e8afb08e2 0x55417d8ffd066d 0x600780050002) (w 0x22dc40b8efb09e1 0x45a007c5730ba2 0xedc57c889d022a 0x21442508df305f2)) (q (w 0x3bec412855312ea 0x11242e58a69001e 0xc244b689290432 0xc4a5859f03fe) (w 0x3e002800112ae 0x8bc12085e7008d 0xe8c57086a10582 0x7cc2898101076e))) (q (q (w 0x2dc35d85010aa2 0x1e64713885108fe 0x376c3ba8a4b131a 0x24340c2810701f2) (w 0x3be40ff859f0b92 0x1400089570b22 0x11440c08dea8203 0x18d2096c0050202)) (q (w 0x10428b82110d36 0x3be41f28405046a 0x45439e4041830a 0x389c44e8799022e) (w 0x104048885105f2 0x2c0c250863701f2 0x25b4494812d0aa6 0x25d4002894b03fe)))) (q (q (q (w 0xc448800f0dee 0x45e0008957121a 0x1a1438589491669 0x1dfc40580f11066) (w 0x376c2ce80430efa 0x63c28a810701f2 0x11fc35d85010aa2 0x167c0ff85c90986)) (q (w 0x19240da82230442 0x2d4c14e40f18612 0xf3433f810d0772 0x1dfc40782ef1bb6) (w 0x20bc07387a10f16 0x1b2425080bd1066 0x3c42a98b030b86 0x214411082230122))) (q (q (w 0x258432489e9036a 0x7fc184896d1252 0x25d44a5893d000a 0xc448800f0dee) (w 0x39e0008957121a 0x40477c8cfd08a1 0x44ab81ff0b22 0x22c77c40f1800a)) (q (w 0x3e4020808b830e 0x45c0788b030c6e 0x7fc00786f701ce 0x255c002890d1122) (w 0x16743cc400f8002 0x21441bd8e27020e 0x7fc7318f991df2 0x255c10689610c92)))))) (q (q (q (q (q (w 0x1172073c0050002 0x21441fe8f4f04fa 0xdec0c68e271df2 0x18dc41980f90f42) (w 0x154c58185c30d92 0x8344b0864901ce 0x25d404b859f00b2 0x7fc00784350aee)) (q (w 0x3e002800112ae 0x258202ccef914b5 0x3bec0208851125e 0xb0c2e4897508a2) (w 0x423c6e6859f0dee 0x255c2ba893d040a 0x3c00281290002 0x1447c80588083))) (q (q (w 0x3dfa02cc00112ae 0x25c02c40e78cda 0x3e002800f0082 0x7fc70281cb05fd) (w 0x44ab800f05f6 0x11943394001800a 0x3e0a290ae800b 0x1fac3d08b1104b9)) (q (w 0x193406a834c8083 0x2bbc2c486b32156 0x10455440598196 0x5144924041863a) (w 0xedc0bf40d59ac6 0xccc0a2899112b6 0x10fc4b284a30222 0x2a9c5cf40f18022)))) (q (q (q (w 0x1f8c17c898914ba 0x3542dd8d210fbe 0x2a7c1ba86650aa6 0x2aa06ac40f09b2) (w 0x16143f6814510de 0x35621f80f101aa 0x242442f8041120d 0x10fc00884d901aa)) (q (w 0x35600180010362 0xf240428f710749 0x16b41d2808481e3 0x4407880d4810b) (w 0xdd206ac0010dea 0x2fac2c287df1f92 0x103c35a86f50fda 0x40c41e4808481f3))) (q (q (w 0x1bd407c814510fa 0x6c4008888b10aa 0x21606a80010006 0x220c80380f111fd) (w 0x1bd4008808510ca 0x21600080030362 0x404286f50785 0x440078950810b)) (q (w 0x3541b0890281ab 0x2142498933110e 0x21600080030362 0x2534078c4d90f91) (w 0x40600182031fca 0x21d208bd00710d9 0x45c007886f00d2 0x1a44b5400f8022))))) (q (q (q (q (w 0x259a08bc01112ca 0x25c44b180e90baa 0x1a2096c40f09b2 0x1a626c80cb0c7a) (w 0x25c405583d90259 0x3c000811700d2 0xafc082400f8002 0x10fc00740698122)) (q (w 0x162007c0850202 0x13642af83170b0e 0x3c4848907121e 0x4008843f0202) (w 0x3a74033400f810a 0x29744078d1d1ce6 0x1a1c35886b30c9e 0x2bbc6ac87df0fca))) (q (q (w 0x13642af85bb0196 0xc48a8945129a 0x3c202cc0010022 0x44436896b0222) (w 0x24b44b8804080cf 0xd0c08887c909b2 0xb2c2ff404189b2 0x39cc74e8a5d101e)) (q (w 0x19343ef87e50b12 0xc5c34386b30c9e 0x32c18f8aef0b76 0x1040ae88750abe) (w 0x426c8067081e 0x1060428059001e 0xdbc0aa8395066d 0x3e00780410002)))) (q (q (q (w 0x15041e48155041d 0x309c0b140418b0a 0x21fc3f6826b00b3 0x222c0a284d9111a) (w 0x5f472c40678022 0x50c19b80c9003a 0xb74036813b027e 0x223443f831f1ab2)) (q (w 0x44445840f09b2 0xc442806710fa 0x20e2033c8930002 0x156c0148ebd00d2) (w 0x2154446887f1126 0x16626c80588053 0x4ec0328ebd0315 0xa43f68abd057a))) (q (q (w 0x136444682bf00b2 0x224c008888b081e 0x44020402990aa 0x1d84664404186de) (w 0x2d1c4078b2b0596 0x2af42dc87df0fca 0x103c26c831f02fa 0x21f402083170ab6)) (q (w 0x223403388550052 0x2214445889310fe 0x40088003001e 0x401c432400f810a) (w 0x98c07440299262 0x24e448889351636 0x16fa033c3d90abe 0x329c09087e1022a)))))))) (q (q (q (q (q (w 0x24c449c891100ce 0x400180290abe 0x3c042893f1106 0x1f8441988588053) (w 0x16242df81cf0f32 0x157c49c89110b0e 0x9c00340678222 0x1d543a4832d035a)) (q (w 0x4fc0a181950efe 0x10cc3f5868b0d66 0x329c1938c951a4e 0x2444432811100ce) (w 0x1e2af80031262 0x264c13083d91635 0x42af85b50fc2 0x23fc00380010082))) (q (q (w 0x3c49f88830052 0x1432f4007810a 0x7741648b8f059e 0x8b404380a30d32) (w 0xcdc4f782930582 0x212c00882dd04e6 0xb8c8578e5d0276 0x254420781110b0a)) (q (w 0x21406a89030022 0x124c4998941110e 0x1600380010006 0x1dd41ae83071381) (w 0x41bc1e4873305ba 0x1ec7fc85930276 0x25442078919215e 0x1406a89030022)))) (q (q (q (w 0x124c4998941110e 0x1600380010006 0x1a6c79784e71af1 0xfec2fb85ef04f2) (w 0x19244a18a110c4e 0x2404184813d0c8e 0x253410188670022 0x1e00080030362)) (q (w 0x1c007c3f10001 0x6bc4874007800a 0x148a013c001200e 0x9c014c2d713ba) (w 0x9e00380050002 0x4fc47a8b151ac1 0x9a020cbfb0286 0x102013c005001e))) (q (q (w 0x24240528a73003e 0x401c01a87e11452 0x157c08885bf0e0e 0x123422e401f887e) (w 0x98201ac4c309be 0x16dc4198589215a 0x376c3f083bb0efe 0x1062af85bf00a2)) (q (w 0x11a424c869b2115 0x20746bc851b08ca 0xfec01a8041020e 0xf3a01ac2d70d82) (w 0x1e843c5810d16a6 0x9840168833046e 0x21ac32480dd1a06 0x21bc4368309006a))))) (q (q (w 0x48c15f889d10be 0x10fc2af84350022 0x9c002801f0002 0x3c0024007800e) (w 0x1a243624007800e 0xeec46e8e731cca 0x42c3e987eb1066 0xa6c6ab830f0226)) (q (w 0x6bc449803b0532 0x21fc43e81451e36 0xfc4008888b111a 0x40c98854801f) (w 0x22140028001001e 0x3c0070006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,1761333),(2,123158725361717),(3,123155772088373),(5,1026901535856230416),(6,986374639990218804),(8,2040039),(9,16711950408),(10,15101255881),(11,8191075030988949168180),(12,9150598484835305660552),(13,16711622708),(17,5050874626229339815598087878189081),(20,136902687555608),(23,8560320695475333308549),(24,1117002668414910489),(30,16980304073),(31,14631420108),(35,1044931881714614408),(36,124832438024648248009498678),(37,15101255837),(38,6936816843473086985452909469302805),(39,887277852981764188),(42,1873556823916224580),(44,37782843009600534423724085),(45,15369576601),(47,136354811420724),(48,1657384043413102665),(49,7933045821426577326212),(54,1393940871747516479142585094824071128361934870),(55,1477220814515478533),(60,1067421837673857104),(62,554657891915234742486033948697),(63,10268778631),(64,14161658060),(65,13490004103),(68,563005485268705297),(69,9150413810862572863625),(70,1657385142387859501),(71,13490004101),(72,10268844169),(73,9335079406134445023319),(74,13490069641),(75,13490135177),(76,118211326083222),(77,123708548251796),(78,126458535796936),(79,103365100068916),(83,5111716931994930121590337831010357),(84,41210611624315242830021941612982222993),(86,7564011834922329342097),(87,4612122919274128392221),(88,120958628175924),(89,139103590604950),(90,170158797699029966205144363584085859598365),(92,539804727765020336780639010951),(96,8215069157966257760551216481492998),(97,126038781664913267272450100),(98,123709689569481),(100,11419163621355655159412665086562149398967568449542),(102,99140034721629316512866377),(103,4543754983454642604404502707634309),(104,4612235516959246426132),(105,16711983287),(107,103669300038965891340222468),(108,12483674284),(109,436899747497435206),(110,563006585048891460),(111,140754468397108),(112,70126036429853942051537044),(113,515036255462052825211459403909),(115,1044962121036144806),(118,139103523577929),(119,139100905914525),(121,123159664861280),(122,37782732320128344095531030),(123,9445872501804441862332),(124,76473745033098096429047830),(125,229256563826724),(126,12013690932),(127,93545788386150971916228297884539781168751933594476566),(129,7933027803180045574277),(140,1393940871747496216542137765691033475525025817),(141,828750302903738518),(142,828752501658509364),(143,1139506373773656209),(145,16711753912),(146,10000425012),(147,6789185535630768283700),(149,84122639835188),(151,100615448461398),(152,7637780799017681199156),(154,125906699345972),(155,10000310324),(156,103915527053364),(165,12819292332),(166,828750302635286676),(167,828750302635262085),(172,1319612969164136492),(174,548888),(175,14832746653),(179,139100905914420),(180,17181909175),(181,118209782014004),(184,1382790499148332321973264274287579857200291862),(185,125908510998661),(187,2787842254123274302079739304368489105121812503),(189,554657590274125201431019454597),(190,463924094242054223),(191,1139547610291879989),(200,170158797820724420199760368909122428698649),(206,348487527335594883102333145786399381209134),(209,17181909193),(212,1031442522436575284),(213,13245257697513156747337),(215,16980582601),(216,139104932773974),(220,125732196278458071908556822),(224,1130504672009945140),(225,391851654649405462),(226,3813571725621935597955852083652986855265189892),(228,10268893316),(233,6491064351629762090307312567918598),(235,8228238752157111845004),(238,1044936280432214152),(239,9445872497403912134830),(242,10537312308),(243,15369281588),(244,10537312390),(245,81922609938484),(246,1117010915356762244),(250,1130506872912248884),(257,14362550358),(260,563006585048571949),(261,563010433339490321),(266,1585320401322975249),(267,32039854985043498058162213),(269,16711950493),(274,1315079681447600132),(275,1315106069726666773),(276,1315106070263537668),(277,11611185204),(280,11074052148),(281,16711983288),(282,15369281669),(284,127008962437172),(285,8560320698770512724020),(286,828760199649271860),(287,130857119113406),(289,828760198978109492),(293,93702598165046504173256710),(294,12282355879),(295,11745419399),(296,15503581351),(297,12282290311),(298,15503646887),(299,15503515783),(300,95669055627316),(301,15638257893),(306,846777896961998900),(307,574473698178451860763951825030),(310,707147614802567220),(311,16711950555),(312,1121518367436030152),(313,101167352086678),(314,923348435066822791),(317,1049439878515859508),(319,8117351105088961257524),(320,828759099600830600),(321,208915598680155),(322,1044961022799544372),(323,123707407442073),(324,32039854985043498058162180),(326,7708078258235267721130454745759750),(327,9799082121),(330,846774597487591476),(331,17181909221),(332,130870131146934283781185561),(336,1008924524568092768),(337,139100570230836),(340,846777896022474804),(341,563009333559517271),(344,9150485849211801444381),(345,15385070972624821321740),(346,436899197472710678),(348,76170739314875338236543049),(350,6510329873),(351,16711622809),(359,16712016101),(361,99143871261569238289686598),(362,123324010841229073163264048),(363,16712016073),(364,15638257865),(366,16711622839),(368,29596802096822531691240826502515749686992523665433),(370,11879702673),(372,123708817088660),(376,175926021578769),(382,12416639028),(384,37729248601662889456951355972673686707995960426521),(385,16712007833),(390,6491133676272589314955955927425044),(391,3959873558),(392,1153060609606402205),(393,12282388532),(394,12550823988),(395,37782732329137192953372745),(402,846777895284154420),(403,68725987065947),(408,101716839407668),(411,101167351906436),(413,127008627212463),(415,1031425482019733556),(419,92797499547837549621966004667868698885589191828357126),(425,137454121574547),(426,138555177050236),(428,57733181584621353059934344),(432,139104932520032),(434,139100905775156),(436,139100905906228),(437,936844940499099788),(438,9150440845656489779332),(440,138548733771828),(441,846777897297674292),(442,139104932839644),(443,8117450199125244149812),(446,115461875507252),(447,118210654576692),(449,8782461641695028848262900621557764),(450,1071984270166794375),(451,9683574666994603942453714664724713698505821175814),(452,139103322210515),(453,12819341489),(454,8301863581822665949236),(455,623988277066311086771828523061),(457,84122438541444),(459,950360687451996212),(463,63475837256996001871011892),(464,122060220309636),(465,1564844),(467,1022418281489924148),(468,139102315061300),(469,788217905451991176),(470,118208037281844),(471,1040455223880638516),(474,3210012722242485690388),(479,144295842370696158860698991028647724523542),(480,129757876101284),(482,932349587208978577),(488,62568405139633267394355333),(489,126035128822244115048996883),(491,9798992004),(492,16711983257),(494,14899970263),(495,118211393167513),(497,125907571548307),(498,15504023685),(504,16711753911),(505,99143871148963304418385990),(507,1139547059596632116),(508,1585320400987480137),(511,125357748543540),(523,828748653367820424),(525,900804048046940212),(528,1117010915356762249),(530,1139542110049198132),(532,139103321694260),(533,779210707002597511),(534,4665484109443757495728421985124487),(536,8191178613780580016260),(539,2924897),(543,1491011),(544,120960708747316),(546,7268863942936511954996),(547,828760198978150452),(550,563003285104361501),(551,118210989957172),(552,10268852361),(554,32039854985043497655418929),(555,6789226074624954081415),(561,15053020595190753755202),(563,529881862755798829027230818372),(565,95668048961588),(570,120960708714548),(572,1459210814321369092),(575,123709689569425),(579,59485488382477503791283538533353472046),(580,828746454008995975),(581,1022615852003678195098229137463),(585,123159664394264),(587,9335097462319832473652),(589,554657590938207993032365637684),(590,936843840786145416),(594,15503581329),(595,1612345298024800335),(597,1139536060789006388),(599,1139536614907412685),(602,1062975421308510260),(603,1031410636062523525),(604,60452083911467325220225096),(605,16980386007),(607,911155908953546415254264102960),(608,846777896962039860),(610,990907379897016372),(614,103366442246196),(615,1585335794821341257),(618,81922609283096),(624,8389402701),(629,118211258556468),(633,614084758338628171746503278617),(634,1031425481684066356),(642,123709756219444),(643,12618644919139875610694),(645,1130504672546816052),(646,1139528916379344948),(647,138546787024920),(648,14430052509),(655,140754200338616),(658,1035909834756816920),(659,1026902635367858200),(661,127008627155119),(664,3579082721599223398417),(666,1040449725517127830),(689,262472305979671133941301526556),(710,1576312102623821902),(711,14430101705),(729,563003286044237904),(750,229258107527269),(765,47153715338174430785904664),(799,169328750534692),(802,12282208403),(817,138554371571884),(825,131407076245678),(897,1769950938648330244),(901,1823994134176776196),(902,1842008532686258180),(904,21475344401),(912,3350793),(913,2951807853050911178760),(917,1751958533056086060),(923,6287762397439232959580875475959812),(928,3514649),(929,554659404659050867546205044872),(940,3252517),(948,14499618272979467206722),(949,1783483730447679532),(951,1819512527466643500),(952,1842030525603495980),(953,14942340130748496445506),(959,3547445),(960,16979828883),(965,3547447),(976,3547457),(977,3252549),(978,262474119257666047147497807878),(982,3318111),(987,3481929),(988,1616836251590639624),(991,1540298698364862486),(992,8560329696078257004680),(1014,3800466180030908145686),(1015,3416421),(1020,4612235518061979672614),(1022,3481959),(1030,1022608598670675382811293573145),(1031,3481969),(1038,9298280535364602503316),(1039,9298203974172413665476),(1042,136354073264332),(1053,140754468700333),(1067,136352931848208),(1072,139103523578066),(1073,6789090951241090170896),(1080,115462211051653),(1100,14021128846212858257453),(1101,10330505474288394600455),(1102,8389361709),(1103,762601289780493551067883315206),(1107,1076483470271250573),(1109,14942159953224739758086),(1111,10268876852),(1113,1585335794821308445),(1144,138555176222816),(1145,7139717697535322614285582689419268),(1146,15089828501747556081668),(1150,1657393389127671825),(1161,120959769223302),(1173,136349240836228),(1175,666601471106162705),(1181,40133852299281),(1188,208915598770235),(1207,125908846616709),(1211,12618036868861838114889),(1213,3579082725447514112020),(1218,3468379737509561810952),(1220,3383639),(1221,7379161553578062700611),(1222,3383607),(1225,3416445),(1232,3210102802479491235860),(1234,208915598884965),(1239,1396149973036736534),(1246,3121521),(1251,139104932954332),(1258,32040039506532928642973762),(1261,12416393268),(1265,1761430),(1267,33249260523596731722121289),(1268,68726255329297),(1271,101167352135830),(1274,3514721),(1281,1076419691079778384),(1286,14430052487),(1287,12101519019901194911749),(1290,101715295805468),(1297,3023207),(1299,136349710721076),(1303,262470492037476332793191841836),(1310,1139537714419056815),(1313,1049454175321366676),(1315,1044947826982305928),(1317,3416373),(1326,3383655),(1329,9335052421375286984858),(1331,16980385980),(1333,7674638264415596716168),(1339,26389956968468),(1340,14430011540),(1341,391847256133115929),(1351,112713432014996),(1353,15237402456538739040278),(1361,3375166),(1363,3449161),(1364,193520556802121),(1370,2892105),(1374,3579091732649990471688),(1378,1477234008990973960),(1382,886432170521907877958692651078),(1383,86321931657268),(1387,169328482099236),(1395,3121495),(1397,8560226112736668483719),(1403,1026920778988101686),(1411,68727664902206),(1412,68727664902192),(1414,208915598884909),(1416,3547417),(1417,193520556818449),(1418,1787965337157812228),(1421,1026930674592751688),(1426,3579082725450735714312),(1427,1477234008990990404),(1429,14610298737421724516418),(1431,68726725247024),(1435,436899746289336328),(1443,15237474527328594370598),(1445,1026932878649892999),(1446,109960827248721),(1449,421967749342211455522458759613479662010372),(1458,3449113),(1462,9445872501804441862304),(1463,140754468847806),(1466,139104932864148),(1469,436900845800964164),(1474,828750302635278469),(1477,26389956968456),(1487,59489890207579233004888689874076631056),(1489,1044962122310688903),(1491,633897239723781945918877909143),(1501,138551150108828),(1508,140754468716734),(1513,12618036865012607426579),(1521,14647012062339038109700),(1527,3023129),(1533,193520556679197),(1535,8191322747111268819079),(1547,4612140922126490279944),(1554,202323562160225),(1555,563005485268828233),(1556,1603350193733673028),(1565,136353871487108),(1567,127008492937417),(1569,20771337609745775394498664061647290372),(1572,7637744768020833730696),(1573,13208332681420103868489),(1575,168797668150216573936684183444274720972806),(1581,13208364209366475923529),(1591,9298167939327006572692),(1594,3910993502292410744876),(1601,2951807851951399550984),(1604,563005485335937092),(1605,1026936177184374916),(1606,13208364209366677250121),(1612,8412697197792869286036),(1613,3800421130838347137049),(1617,2951807853050911178769),(1628,124809335308436),(1629,563009331210412054),(1630,4612122901679794528278),(1635,436896997912944662),(1637,7248412720),(1639,15436906723),(1646,13134644785966536564809),(1647,1067478469435760772),(1651,180333329383491),(1652,21475205137),(1654,8191210155471317213326),(1660,3800358072196891090951),(1661,16711950520),(1664,4612149944717901332500),(1665,563006585048571940),(1675,59380138213393),(1678,1612345298024783945),(1683,4612122919274464075798),(1684,1914090322020401200),(1692,1540282755445891091),(1695,465523892125557326400555437718122614956036),(1696,33249260510085932839911446),(1707,563003285842878486),(1708,68725986926665),(1711,14765670533),(1718,1044962122311262409),(1727,1139548160517439645),(1730,479135186863234662784820887092604862251012),(1735,118211594543254),(1736,4501446951832146821140),(1743,34088551858198),(1750,16712007905),(1751,122060489285767),(1753,140752589553809),(1754,14899929286),(1756,32040076422541273222185026),(1757,130307430326444),(1759,1040453574143393927),(1768,1135032455792238659),(1769,1261048029516054545),(1773,169328482099220),(1789,16980582584),(1791,101167352135846),(1795,887310291930628229),(1801,15237433991081979469849),(1807,6789090952341408063624),(1811,2621457),(1812,31133566520765789206003734),(1817,15906668685),(1823,16644825292),(1825,137454457438383),(1826,7010555477762455486575),(1837,12101501009351378804804),(1840,119687567288493311217205314),(1850,13208364209365737611315),(1851,968375085693083795),(1853,12101528030949210136644),(1867,1445703312832929799),(1868,1819512527802261548),(1870,33551491928950896100589612),(1871,76473782489586229948162196),(1874,1612345298226176079),(1876,208915598639149),(1885,1022615851892997730655971827734),(1891,1261021641035620359),(1895,1153058958460182727),(1896,1612420065151197254),(1902,927853683961716870),(1910,623991905946860888497117528197),(1915,125908712800453),(1916,136349710737540),(1917,1117016417277452433),(1918,13614192578987347722262),(1919,1261055728110739476),(1920,136354543165644),(1921,15348154987922225438742),(1923,138554371514557),(1927,3023169),(1930,37782658546666145734770756),(1932,31133418946813199999688726),(1933,463924093772226582),(1934,1612345298024587311),(1936,16778911919),(1940,136901546704992),(1943,70126184003803232857030790),(1944,2150158273491163044391430960373764),(1948,208915598663771),(1950,1135030266232430748),(1952,1135007721545826428),(1962,53332622688273),(1965,202317388062737),(1968,140754468397151),(1979,123709488251015),(1989,2693539900480882352136),(1990,14765236371),(1992,9445872513899271258321),(1998,1135044007711178776),(2003,465559453355915470246574510150974049558550),(2008,1022421581367271574),(2011,1463728157239992364),(2012,202317320953929),(2020,193528878342217),(2029,1139536614974398628),(2035,1459208065542299657),(2039,391843407707971604),(2044,423386198627786759),(2055,1117002668414541833),(2056,8301863579623307223176),(2059,1044949476249731207),(2064,12618036868861837647879),(2067,1585320400316342301),(2068,1878069771338817604),(2075,119988322697587809748828164),(2078,222122824515639),(2084,96717976684280812919078967),(2086,446468079699696563647250176208109058965570),(2090,15089733919008555704326),(2102,124825649622825273462874167),(2105,25502392427),(2107,129358973813875800636145719),(2108,1020094631340591065843770769414),(2113,563005485268672541),(2114,1017935026518900883),(2119,1794205),(2123,153933305790469),(2124,463918594066161671),(2126,2535563673064448460006931931799569),(2130,1010196854899879905402200621122),(2136,1612345296145604655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715289 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fbc481836111e1 0xc24989410222 0x250444380230002 0x1421a80070926) (w 0x3b2002c0010006 0x11fc6d94007852e 0x7e37c826f001f 0x2122011c20310cd)) (q (w 0x1be41378e27001e 0x24046ed8a4b0f32 0x9e08880010006 0x3fbc49d801f1081) (w 0x23fa00fc0010222 0x14013801f1fde 0x5a4000401f8222 0x33ea013c0010df2))) (q (q (w 0x9c00f403585ba 0x1bec003401f800a 0x16bc00088f1000f 0x27a40078836804f) (w 0x1be4137829710d6 0x3c15f8cfa801f 0x7c0028001004e 0x7e1ec8934801f)) (q (w 0x14000800f0025 0xb5c6d68004801f 0x220a007c00f0002 0x23c437d80070346) (w 0x3c00280010b5e 0xed42458774800f 0x3a6439b40139bb6 0x42c2ee870b0f06)))) (q (q (q (w 0x340c1118013020e 0x1be414b88890412 0x103c446887f2132 0x33ea009c0111116) (w 0x21f40098855142a 0x40018885006a 0x220c16b8dac8027 0x1400380010026)) (q (w 0x6c44a64005801e 0x3e5018b6e800f 0x1fac3d083cf076e 0x271c2c286470b72) (w 0x4e26c86f506ea 0x4400981af126d 0x9e22884168027 0x25444b5857f0025))) (q (q (w 0x3bc0ef40138022 0xf2c007403585ca 0x271c18885850c8e 0x136435a86f506ea) (w 0x3e00080050afe 0x2ec7198f9101c9 0xedc0bf81f9006a 0x161415e8d9f108e)) (q (w 0x271c18481450622 0x23fc35a86f506ea 0x1c002857f001e 0x9ca007c0030002) (w 0x1bd441d80f90276 0x1c002857f0026 0x400782dd0006 0x76c1b58846806b))))) (q (q (q (q (w 0x38cc1398f91057a 0x20ec188851f1ec2 0x1ad437a8375138e 0x15fc00782dd006a) (w 0x253a007c001000a 0x5fc3fe8b6f1da2 0x51429487cf0746 0xdd441d89030b0a)) (q (w 0x24cc1b0840f0dea 0x14009857f001e 0x3e0018001000e 0xeac05c88a705d9) (w 0xe8c67680d905ca 0x7e421580b703f2 0xe40bd80a6806b 0x3e341eb816d0a36))) (q (q (w 0x214c01a81e903f2 0x16140328073211e 0x326c3f687230482 0x103c0b7890f028a) (w 0x1c009893f09b2 0x3c47880050006 0x3d0421840398002 0x2840bd838e8077)) (q (w 0x7e401d80418266 0x1614032807310a6 0x4c20787ed0e46 0x13640028003000e) (w 0x400788f1127e 0x5dc4b1403b8072 0x14641f4840516f6 0x27bc09986990d3e)))) (q (q (q (w 0xb7401d813b066e 0x103c4b8892d0072 0xc0038013127e 0x3c00088f1000a) (w 0x7c40db8c488073 0x2f40fc83b705de 0x1c341e782d50b5a 0x203c4298bd3164e)) (q (w 0x1cc3d08989154e 0x1f94032806b00e2 0x12843f587df0fc6 0x57c5548b3701b6) (w 0x24fc20780390aa6 0x4c007892d11e2 0xc0008007000a 0x161c2308170801f))) (q (q (w 0xee271803e8073 0x207a028c1af0001 0xfec22e85130d36 0x19c1a3896280cf) (w 0x10d448980430106 0x3c6c4b8843f05ae 0x23c41f8890f028a 0x3c6c84c838680d3)) (q (w 0x130c80b4071828a 0x207408381e912f6 0xe4038407b87f6 0x154c2be807b12c6) (w 0x23c4487814500d2 0xfc421f805112e2 0x4c007843505ae 0x40028003000e)))))) (q (q (q (q (q (w 0xe62bf8374801f 0x1a63f680518b0a 0x1e0415f8129004d 0x3c000800510ca) (w 0xd147aa8b9e804f 0x262452e8b47154e 0x16e426c87df0fc6 0x1a426c80390b0a)) (q (w 0x13f401287028073 0x2a9c4bb875f1cf6 0x1f7c3f189890092 0x103c55e85b9008a) (w 0xe4028804589b2 0x9a01cc15d00d2 0x1c00980390052 0x3c2498001000a))) (q (q (w 0x53408d40138006 0x3e74094802783ee 0x14007801310ea 0xafc013400f8002) (w 0x2db2014c1290027 0x68c14b80f7037a 0x3c1aa8b750df6 0x3bb2007c001000a)) (q (w 0x4cc11a8405005e 0xe602287ec805f 0xf5a022c13302f5 0x57a024c08f0106) (w 0x19c22c8f2f083a 0x441fd83e30092 0x138c575404985ae 0x642028c275007e)))) (q (q (q (w 0x18404682d31f6e 0x15544ea840d0cce 0xa6402c87bb102a 0x356426c8947122a) (w 0x203c14184be80b3 0x389c3cc879d1326 0x4bc19b406785f2 0xe3c2a98c2680d3)) (q (w 0x12dc0bd894300e3 0xa3c03481330142 0x1914033884903f2 0x35644a389150d82) (w 0x24c402c890105ba 0x6940078011128a 0x1660008003000a 0xa3c1c08133019d))) (q (q (w 0xb743228c7500d2 0xf5448082cd05ee 0x1e8414c81f9079e 0xaf42dc88490fd6) (w 0x251449884d900b2 0x40088915128e 0x415202cc003000a 0x19e7f7903d1d2e)) (q (w 0x1e6c47a8b651d8d 0x24ec713811320aa 0x1ee0b283d680d3 0x1c44ad4085866e) (w 0x4cc05084b702f6 0x213c0fc828f010a 0x241c16e864500d2 0x35643b9846300ce))))) (q (q (q (q (w 0x444908965126e 0x3c36080050002 0x1a602c85890b0e 0x1b409f81430191) (w 0x41cc4de8c2480db 0x1f947e4802e80e3 0x19143db82cf010a 0x10fc6738dd105ba)) (q (w 0x13646ac807100da 0x3c36080050002 0x154c03c85f680db 0xb3c0178235080a) (w 0x24e436082e1126a 0xa3c25c40799222 0x1e42d88b4d01ba 0x1914042801d0512))) (q (q (w 0x1e8c03388ff05ba 0x4730877308c6 0x16242c3800f000a 0x1a403689111272) (w 0x1a600784e100b2 0xcdc0fc828f0089 0x241c16e864504e6 0x213c1df813b028a)) (q (w 0x444908965126e 0x138402c80050002 0x3c0348327057a 0x1fb40a28038808b) (w 0x42c81088f28073 0x3fbc3e987eb0226 0x1acc146406d8532 0x34e416682f718ea)))) (q (q (q (w 0x26241e783d52042 0x1f7c3d0877f1326 0x1e603687eb0fc2 0x1914042828f0081) (w 0x3c360800503f2 0x16d42a9800105ba 0x211c03688ff00f2 0x1144c580391272)) (q (w 0x3c02c8069057a 0x30a478e8c428083 0x20cc4a486c90446 0x340c10487f71002) (w 0x250c14c85d50c92 0xc4a389451202 0x11621f80010022 0x12843b9806708c5))) (q (q (w 0x41c8478a8f007e 0x241c0a28fef1aae 0x166270843f12ca 0x88c2d884791911) (w 0x24142ea8d0305c2 0x1dcc23187a300ce 0x161c270843f1cc2 0x42c1c140678b12)) (q (w 0x51412382f90226 0x1fe458480d11066 0x18ec839890912ba 0x1a621f86390c7a) (w 0x5f407f82231e61 0xc9c03689051a06 0x138402c806900ce 0xfc4024843f008a))))))) (q (q (q (q (q (q (w 0x440018041086a 0x3c36080050002 0x1c2c3cb903c8083 0x199c089810b20da) (w 0x4647f78a7b2132 0x254420789531232 0x57c01740458022 0x36e432284a1010a)) (q (w 0x17ca017c9531232 0x4ec11a84051f62 0x19141e480f5010a 0xb7436082cf005e) (w 0xc4a080451206 0x3c000801112a2 0x182017c041000a 0x18675280599446))) (q (q (w 0x209c1db8a5d1599 0x3d479c8b070276 0x19240308db90d62 0x103c017894f0baa) (w 0x250402289030b0a 0x254448c89530006 0x10400780010022 0xfc1e88084805f)) (q (w 0x212c847864503f2 0x193466582ef05f2 0xbc033c47709a2 0x14022890305ba) (w 0x1040018941001e 0xbe02089330002 0x14a4089810b01ad 0x254c48c81451fde)))) (q (q (q (w 0x19409d8984808b 0x10142f98eed1f62 0x1a616e82cf046a 0x158c69f8ae70d91) (w 0x1a44a7864900c2 0xf24042801d0266 0x1b0400281a50c8a 0x240c16e89531232)) (q (w 0x103c0178ff9008a 0x250400889511266 0x4020800f0006 0x19dc73a889e80d3) (w 0xf5436289a5161a 0x1e843bf89930ffa 0x25dc3e987cb0f9e 0x1b67fc86b109f6))) (q (q (w 0xb74036806700d1 0x147fc80451206 0x2544017840f1232 0x250400780010022) (w 0xbe02089330006 0x3ac1eb809500a1 0x26bc5a983fd1096 0x1e643c180e11c4e)) (q (w 0x423c54785dd007e 0x340c104822300fa 0x333c4a78309028a 0xb5c1f880491206) (w 0x24644a98941005e 0x44001804112a2 0x400786c1000a 0x21b42928012805f))))) (q (q (q (q (w 0x18fa009c1a50022 0x42c41de82f7044e 0xf3c1ea903d061a 0x1ec43d0877f14ba) (w 0x1dcc20783f30f76 0x2192020c7690f1e 0x1e8c020401f803e 0x161c2708e610eb2)) (q (w 0x57400f84d90b12 0x41c27c8d90803f 0x146c28986b30616 0x332c1f4855308aa) (w 0x103c26c8f15184e 0x10627086490baa 0x7a014c02910c9 0x16242c3815d0082))) (q (q (w 0x21ac2938026803f 0x1c400f4027834a 0x124c00080130052 0x1401780030046) (w 0x134194401f801e 0x1ec43bf898915ae 0x1d2020c3090f76 0x110c3d480250e42)) (q (w 0x1040218b2707e6 0x34c4b7885f07ae 0x3e3426c81a510d6 0xafc2288862804b) (w 0x69415e80250252 0xf4c74e40259f1a 0x279c1108b150f96 0x13e4680804312ee)))) (q (q (q (w 0x146c289810703d2 0x1841f483ed1656 0x942ea86491e2a 0x103c2a9855b00e2) (w 0x13642d98013062e 0x14000802902ba 0xbc249800f0046 0x21aa00fc01f0006)) (q (w 0x13a012c027057e 0x244c79780278aa6 0x44001809500a2 0x416b800f000a) (w 0x137c17c8cca8053 0x423c01488370083 0x9432482d70606 0x7c00986c10092))) (q (q (w 0x1401780030926 0x2001c00f0002 0x600280030436 0x38a46a082411c89) (w 0x2a4a001c5d5081e 0x9341ad40059d76 0x19fc2638454801f 0x19b411f40138cfa)) (q (w 0x13a401d401f9ada 0xa61728a6a804b 0x423c0fc811f004a 0x423c01f402f812a) (w 0x156c852403b803e 0x55c1ef8098808b 0x22bc20d80628093 0x40d484ff00b6)))))) (q (q (q (q (q (w 0x41b28d7e809b 0x17c413d8280809f 0x1bcc367842505be 0x79c1d18e3f1792) (w 0x40b3836913b6 0xe9c2858fdb07b2 0x22bc0f389db0552 0x14600083710002)) (q (w 0x18e12b8ba3008d 0x5ac19f84f503d5 0x19e000831305fa 0xd941d4869f0529) (w 0x8ca034c00103ca 0x25d4036c0010036 0x1d609b817280e3 0x1b400080b31876))) (q (q (w 0x2ad473d407180e2 0x145c2a983e91552 0x59a03cc4d90a2a 0xa547ed88251e42) (w 0x1e434f869b0a02 0x435a805f127a 0x1d042ae907680f3 0x1f60a28eff12f6)) (q (w 0x1f448682fd0109 0x1e40838125026e 0x25b401c85890b0e 0x79c03488911252) (w 0x402f893d09b2 0x36418a829480f3 0x38fc083833b02ce 0x51466382b500fa)))) (q (q (q (w 0x96c7ed890d092e 0x1e44b485d70472 0x16bc034889109b2 0x17c49e892912da) (w 0x1c44a5805110e6 0x1a600081e712ea 0x103c84c800520f1 0x243451e814512d2)) (q (w 0x59c06f88911e02 0x299c37b8429095e 0x25b403489570ae6 0x21cc02f893d1252) (w 0x25d4038894b00a2 0x36ba028c06d0002 0x47401f83d70a8a 0x276c02684750352))) (q (q (w 0x4275800103ce 0xa0402e8188809b 0x101415b83d700fe 0x4741be83150766) (w 0xaa41cb8243050e 0x14436088af13b6 0x9b202ec00103ce 0x3c1c2f940698002)) (q (w 0x144360825b0782 0x1312038c00103ce 0x49c7908ef702be 0x22bc2858397211e) (w 0x7f405440798002 0xbe425a88511df2 0xecc22682b7058a 0x24f426c80791122))))) (q (q (q (q (w 0xe9c15480f3062a 0x13402e89db088e 0x22bc02886c103ce 0xa2026c00100b6) (w 0x15d400b827f051e 0x4100859f03ca 0x1dac3588b0c80b7 0x134439405d9656)) (q (w 0x3f40928242809b 0x2163df830080f3 0x16a03ac00100e9 0x30ec4f1408788fe) (w 0x413203ac94b00ea 0x143d887df099e 0x25a420787ed0b0a 0x13644b68343087e))) (q (q (w 0xaec031892a800b 0xa1424a8663013e 0x96c1e083e500e2 0x176c37e80050bae) (w 0x24f40f380510d82 0x13402f8075028a 0x1e2002c00112ae 0x5140e140638002)) (q (w 0x3bec02d4079881e 0x14448908f0062 0x24f403a804d081e 0x16000896900be) (w 0x13ec52e84870d89 0x268439c86890d1a 0xc3c1a1843f1dfe 0xaca02dc40f028a)))) (q (q (q (w 0xbdc754864f034e 0x22ac3ad876f0452 0x6e44c9805b021e 0x103c64d8245000a) (w 0x10fc2ed89692132 0x17c49e896d0686 0x1d40a28051061e 0x34a2002c001009a)) (q (w 0x1cfc26e82f90cca 0x15c0bc88510c2e 0x95c0238065051e 0x198c04f82bb0476) (w 0x1c41428647092a 0x142eb825b0782 0x24f40f380510d82 0x1d4026805f028a))) (q (q (w 0x2a9c04240058002 0x1f7c3f189931312 0x103c15a88b30fc2 0xdb41c58456808f) (w 0x252c495840f0062 0x19c09a806309ea 0x17c49e81e705fa 0x243411c89690626)) (q (w 0x1b4000804d000a 0xc62d88cca800b 0x992026c0010485 0x415440518002) (w 0x17e00081e480af 0x4aa031c0010249 0x409b40678002 0x1c600080fc80db)))))))) (q (q (q (q (q (q (q (w 0xc4a03ac0010449 0x419840858002 0x23e0008314811b 0x289a04cc00106c9) (w 0x41b9409f8002 0x28e00081388143 0x59a052c00106fd 0x41d640a78002)) (q (w 0x2ce00081c08157 0xffa05bc00107ed 0x411e40b98002 0x3260008440817b) (w 0x113a065c0010889 0x423a40cf8002 0x34e000825881a3 0x130206ac0010955))) (q (q (w 0x41cf40d78002 0x37600084cc81b7 0x361206fc00109a9 0x428540e18002) (w 0x3a6000850c81cb 0x143a075c001072d 0x415140ef8002 0x3ce000850481e3)) (q (w 0x2b3a07bc001115d 0x405840f98002 0x5e00080168163 0x6a07ec00104fd) (w 0x44ed401b8002 0x40600081f481ff 0xbf2082c0010461 0x4115410b8002)))) (q (q (q (w 0x446000827a821b 0xe32089c0010649 0x423541158002 0x4660008376822f) (w 0x126a08ec0010261 0x41d7411f8002 0x36000800c8243 0x13aa061c0010185)) (q (w 0x10840c340018002 0x3fc07c8205022a 0x381c0248c8a822b 0x3dc052800102ae) (w 0xf5a024c00509fe 0x132031c06300da 0x53a092c06d020a 0x54406583d7037e))) (q (q (w 0x13fc0af8d8f02b6 0x3fc05280d101ee 0x19470f8850814b 0x49e08280568197) (w 0x37e06e80df07ae 0x49e1eb806d024d 0x49a094c10507ad 0x10dc26740dd81ba)) (q (w 0x3cf4138412799ba 0x144b0412b87ba 0x4be07f8872825b 0x27ba098c69f1915) (w 0x5340c34133810a 0x62c5c28392826b 0x4e60f68188826f 0x4d60ff80f70269))))) (q (q (q (q (w 0x1ea045c08b0319 0xfc409281330172 0x53a03dc2dd010a 0x39dc09b81ed00ce) (w 0x2e644d81d280cf 0xb4395875700e9 0x4be00d812e8267 0x3a7a09bc7a51525)) (q (w 0x21c209ec0050132 0x21ca075c10501d6 0x12609780230092 0x25c0c480eb1df1) (w 0x4c2075c09f01fe 0x1407f80d70226 0x93c790842c8227 0x23c08680d9017e))) (q (q (w 0x35c02b815300fe 0x3be203fc0ff01ba 0x2a41d581dd006e 0xbe442881fd0126) (w 0x3fc078813505de 0x146201bc00501d6 0x19941f485530a0e 0x27d46468e7b0b76)) (q (w 0x1e7c4c48a5d154e 0x103c26c87970f36 0xdc054c3d50127 0x18bc03f80a70796) (w 0x2cc4ab80eb127a 0x3fc04f813501e2 0x17e4024851d10e6 0xde00280ef025a)))) (q (q (q (w 0xcc14982bb04cd 0x23466f8dbb0012 0x1407880e9009e 0x2aa42c685b880ff) (w 0x34740e98b110fd6 0x23681e87ad09b2 0x2344008b110171 0x23667c903d1156)) (q (w 0x16e45fd855713a9 0x29744fa8d1d1552 0x224404687970f3e 0x24f418384d900fe) (w 0x2dc350862f12ae 0x17e466784ff0976 0xdc09685d5087e 0x24344ba86b512da))) (q (q (w 0x10203fc0051296 0xbc02788510c8e 0x25d435a889100be 0x22ac269807c805f) (w 0x382020d03d2092 0x5d484b8bfb0212 0x1e6c3cf8b6513ea 0x426401782b50082)) (q (w 0x5144b6843f1e36 0xbe03f8037121a 0x255c2b9838910c1 0xbe0028975005e) (w 0x23600281f901a9 0x1f41db81070125 0x23444880790082 0x13642c38ca310a2)))))) (q (q (q (q (q (w 0x42644ab8cc70fda 0xbc49e80ed081e 0x24344ba807f028a 0x4b421f803712da) (w 0x33c09c402f800a 0x21cc097809701ee 0x2742c140379296 0xdc00080a501a2)) (q (w 0xbc36085f90b5e 0x3b3a01bc94b10e6 0x36d4059803f0b8a 0x165c07b800101a2) (w 0x4540338015013a 0x21cc4a5803712ae 0x322000c5f9025e 0x1c4842403782be))) (q (q (w 0x18c1eb851518de 0x13fc2c78037141a 0x252c3608015019e 0xde1dc83ce802b) (w 0x52033c3bb05e1 0x1401785f9199e 0x10343dc8c4a802b 0x25b42a9804509e6)) (q (w 0x2f8c6e94045927a 0x2c943f5802b1622 0x1dac02282150a62 0x136c67480670ee2) (w 0xdc49e896d018e 0x34a015c93d00e6 0xf5c081817b0ce2 0x7e408f8bff0de2)))) (q (q (q (w 0x2ac2d5805f051e 0x3d6c787802a808b 0x192437e804510a2 0xbc36085d5087e) (w 0x16bc096894b121a 0xac2000c001002a 0xbc0008891002a 0x357c0138a788003)) (q (w 0x278c7bb8c3b00c6 0x255c017812d09fe 0x255a000c94b0002 0x104c0574015826a) (w 0x7dc08d40278b12 0x3e40fb808a8057 0x21ca033c12f10e6 0x420c448407181d6))) (q (q (w 0x24f4096802f00ce 0x21cc097801500e2 0x19e02f809a802b 0x135c2538559042d) (w 0x2cbc52e80fb2052 0xbe43cb87991996 0x1fe32485d51c4e 0x1fc42884ed0031)) (q (w 0x6604d80630106 0x1fe2c484cb1e31 0x1e645c58fe72051 0x195467482f50f46) (w 0xeec0448a2f1656 0x1fe0a2909d00fe 0x9424e802901a5 0x1fc428885703f2))))) (q (q (q (q (w 0x255c6ab830f211e 0xbc096843f00ce 0x540a2816f12da 0xa621a8001121a) (w 0xeec270889d0169 0x157c0138d57197a 0x644ab4027828a 0x10fc0148891004e)) (q (w 0x5bc4b6802f025a 0x10d4000890d002a 0x103c0398f8a8033 0x28bc17b80a8804f) (w 0x17546ab8127198e 0xc3c2078c9b048a 0xbc4b68079076e 0x6449e805f087e))) (q (q (w 0x243400a8145025a 0x21c4ab40298002 0x9c428908f0052 0x24340a28019127a) (w 0x40da013c001002a 0x337402e805b005a 0x1fbc4c980fb2052 0x224432481b900c2)) (q (w 0x25b42ea830f004e 0x103c64d82452132 0x24340a28019127a 0x4b40178001002a) (w 0x2cc1a94001887e 0xf1c007401587ae 0x52007c10b010a 0xd64050401580c6)))) (q (q (q (w 0xd6c029814b021a 0x2f400a825306be 0x3c0858085024a 0x142fc8ccf0002) (w 0x129424e80d28003 0x1f02007c095004a 0xcea00ac03f018a 0xf2c3378251174e)) (q (w 0x6637e81170056 0x40a2012c4a501f9 0x226417980fb0266 0x1fbc1ea80370c92) (w 0x15d401240279326 0x74429a8edc8053 0x337c24a81cd0012 0x3a402780991c66))) (q (q (w 0x25a435a80d50afe 0x144402f84ff0002 0x36a004c0051296 0x403c68b8c1707d2) (w 0x16ac6df804510a2 0x244ba86fd0c92 0x12c2888957127a 0x44b4896109fe)) (q (w 0x2600280491296 0x1c42015c03d1295 0x1794428807502b2 0x13bc3f78a6301c6) (w 0xaec00e8033007e 0x12542508055054e 0x38cc1f48dbb19be 0x1b6428c90490c8e))))))) (q (q (q (q (q (q (w 0x25842a9855d0aae 0x18c29580a70d6a 0x255c2d584ff1b7e 0x25d4015893d0976) (w 0x25b448680091122 0x252c0008969087e 0x1ac455401d800a 0x302016c97b02f2)) (q (w 0x1fac588802d0282 0x10fc81e801d1552 0x24448890d12da 0x12ec4ab84d90092) (w 0x25d4015893d1296 0x155c06689d4803b 0x409c55485b90aa6 0x1e6c3cf8aa713ea))) (q (q (w 0x16ac6df8063003a 0x13fc25d895709b2 0x44b4896d087e 0xac49e80091122) (w 0x24f200ec94b12ea 0x16ac4fa8aa9187e 0x19242af86c91062 0xae002889112c2)) (q (w 0xac4ab85970241 0x25a44a58009003a 0x3c400c40098002 0x21cc097800112d2) (w 0x396a00cc0710b5e 0xfe41f687e3154e 0x52481e90490e16 0x762ab855d028e)))) (q (q (q (w 0x118c2908a0f0e19 0x2a9c4fa83f90b72 0x155c00e879b0f3e 0x51c0a484d90aba) (w 0x2b1403780ca803b 0x2a9c81e870b07da 0x16ec3f587e30f42 0x4ec0a48147003a)) (q (w 0x144b6896109b2 0x10c183824a803b 0x390c05380df01ae 0x26344fa85b90b0a) (w 0x1dcc3cb879f0ec6 0x122406f402ba092 0x345c7218851014e 0x11dc2ae864b1c7e))) (q (q (w 0x4bc000896912c2 0xb6002887301ee 0x7466382b50055 0xb426c800112d2) (w 0x25d421f896d121a 0x3dc05989612106 0x64448812f10e6 0x140048071127a)) (q (w 0x2c4c40687de8033 0x11dc1fa819d1972 0xeec00f803b02be 0xc3c6ab909d076e) (w 0x16bc4b689750dfa 0xea00ec05f028a 0x75419d80d90cba 0x38cc0e681d70332))))) (q (q (q (q (w 0x26409e804f0afe 0x3c428801d0d6a 0x642d7908f00be 0xb6421f890d0012) (w 0x3e002800112d2 0x138469383bb0339 0x1bf4187855f197a 0xad42d7896d12ea)) (q (w 0x7e7098aa2803b 0x1e2c58889891f4d 0x5143f587df0f42 0xb674b8c4e8057) (w 0x132422a904914ee 0x7c1dc802b0b72 0x7e2ae8145056a 0x1624824802d00f9))) (q (q (w 0xad42ae801f0b62 0xac2da401f828a 0xbe01585ba805b 0x41243cb8e97026d) (w 0x51415a802f09a6 0x712019c02d0b12 0x3a5c53b8989021e 0x16ec82484550f2e)) (q (w 0xcc1dc802b17f6 0x1b0400f802d0b12 0x3c44882b5003a 0x44b4896d127a) (w 0x24340048019028a 0x403c641400f887e 0x10d428d802507d2 0x15fc4ba401d80be)))) (q (q (q (w 0x258400e8553184e 0x24340a2800112d2 0x64004800f09b2 0x7c017401d800a) (w 0x136400e88912106 0x25844b6843f001e 0x140048019121a 0x25c1748014801f)) (q (w 0x5607980f705b2 0x25d200cc0912021 0x640768851125e 0x21cc07b8015127a) (w 0x44b48961025e 0x56002800f12ae 0x2184428820b12e9 0x199404084c309da))) (q (q (w 0xe140738a4708b6 0x18c12b84230106 0x25a44b082d90136 0x5bc00789570002) (w 0x374a00cc005002a 0xa200ec8fd17de 0x2144000896900be 0x255c0768975003a)) (q (w 0x51400c893d001e 0x258400a8009121a 0x19940094025800a 0x1564357880f0de6) (w 0x1b244d2879d07d6 0x264c01390290b3e 0x224465d83b70372 0x25b421f830f004a)))))) (q (q (q (q (q (w 0x25d43248015028a 0x2400c893d01da 0x2584486800f12ae 0x9546ff4009800a) (w 0x24042810b12d2 0x44418140018002 0x3e07b81888013 0x2c43798f3d0ce5)) (q (w 0x7640ed80b31776 0x63407b81f70392 0x3dc09181131bf6 0x400d8cfb0022) (w 0x24000801b001e 0x37ea004c0010036 0x3262007c0010036 0x290c6458c6f023a))) (q (q (w 0x4e27f86ab013a 0x5600280110046 0x146400ccf2102bd 0x43434f808f01b2) (w 0x6c080805700a2 0x39400c81188047 0x202c47e8b9e8033 0x3ec3d987cb0ff6)) (q (w 0x8c0518019043e 0x420c78a885507d2 0x21b42ea8015081e 0x3c077886b0022) (w 0x219443484d910be 0x400d80090246 0x17c2fd4015800a 0x48c4328869002a)))) (q (q (q (w 0x400d800f01de 0x33ec002800910d6 0x25ea004c0010036 0xc2007c145003e) (w 0x37ec49f401588aa 0x7e000801b0246 0x4e00280110025 0x4c03685ab0741)) (q (w 0x362013c5af004b 0xa0404782b705ca 0xa600d804d00ae 0x7e401a801707ad) (w 0x24c0208893001a 0xa408681050746 0x42644b889630b5e 0xe42c38585198e))) (q (q (w 0x9043918065087e 0x103c65188531936 0x1c0a2801112d6 0x48c26c890f004e) (w 0x1400480010036 0x17c0078892801b 0x9c003800d020e 0x136421f890f12e2)) (q (w 0x400d80090246 0x7c000801b1bf6 0x1e000801b1e52 0x16bc006c6c10049) (w 0x2b45a58022801f 0x17c00d812301ba 0x1da00bc00503f2 0x1c745c58a770042))))) (q (q (q (q (w 0x1fc270876908aa 0x5141558f1b061e 0x10fc00789312132 0x24dc49a8b1b1272) (w 0x48c00488ff0022 0x1400380010036 0x3c67d8932801f 0x3e000801b0246)) (q (w 0x1c2d784350019 0x3600780010036 0x8c00b83e908cd 0x400889451286) (w 0x1d0a00fc00500be 0x17c03483c5051e 0x16468e402183f2 0x8409d830f08aa))) (q (q (w 0xbbc17c88490176 0x309c66583cb0aaa 0x1754093801f0146 0x251c4a282b90c92) (w 0x10d4360843f1286 0x1c26c80110b5e 0x14006800f0002 0xa401a8128801b)) (q (w 0x904005884d00ca 0x326c65187230b0a 0x256c2078039211e 0x136400885af086a) (w 0x2e00281a5028a 0x19241878015184d 0x18ec77e8fb8802b 0x103c01c8127002a)))) (q (q (q (w 0x355c663843f0baa 0x24003800f028a 0x156c22a8cca802b 0x192400a8965184e) (w 0x426c80110016 0x3c6ab8cc7087e 0x1c0068145061e 0x11c444400b8012)) (q (w 0x7e002895d12b6 0x7c84180151115 0x1c21f80010022 0x560048145001e) (w 0x3400a805f0015 0x3ec27c8f028017 0x642a9821f0a32 0x23d401180a3184e))) (q (q (w 0x3c5423183e907da 0x240420782ab00c2 0x21f4093805f0026 0x241c57b90830baa) (w 0x16bc0058909120a 0x6c004843f0022 0x10d400386c10002 0x4aa005c005001e)) (q (w 0x33ec36082a10b56 0x316c0d58db8801b 0xbb4001866501ea 0x28c1e580bb05ca) (w 0x1842ea8953002e 0x253c00889510c92 0xe002801b19f6 0xa3c10f81070051))))))))) (q (q (w 0x264c06180fb00b6 0x91400188870372 0x7464d884b0482 0x344a08145081e) (w 0x240c4a8894f12a6 0x10fc008800b19f6 0x1c000801b0012 0xe002800f086a)) (w 0x14001807b0001 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u79 Z812 79),(R u106 Z1755 106),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z176,Z3948,Z176,Z176⟩,Z1036,(R u37 Z1910 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4055,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1232 u96 96) u120 120),(R u121 (R u106 Z2096 106) 121),Z3318⟩,⟨Z605,Z1447,Z2375,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1800,Z2681⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,(R u85 Z1069 85),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z491,Z4089,Z491,Z491⟩,Z1288,Z2188,Z3359⟩,⟨(R u79 Z657 79),Z1533,(R u127 Z2420 127),Z3619⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z936,(R (R Z1842 u44 44) u52 52),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z344 79),(R Z4011 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1109 85),Z2009,Z3158⟩,⟨⟨Z520,Z4124,Z520,Z520⟩,(R Z1340 u122 122),(R u37 Z2291 37),Z3437⟩,⟨Z714,(R u127 Z1592 127),Z2471,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3926,(R u65 Z130 65),(R u65 Z130 65)⟩,Z983,(R u37 Z1875 37),(R Z2802 u120 120)⟩,⟨⟨Z401,(R Z4032 u20 20),Z401,Z401⟩,(R u85 Z1166 85),Z2042,(R u127 Z3241 127)⟩,⟨⟨(R u79 Z551 79),(R Z4145 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1392 u123 123),Z2349,Z3501⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u52 52) u58 58),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1765,Z2630⟩,⟨⟨Z180,Z3953,Z180,Z180⟩,Z1040,(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,(R u57 Z1239 57),(R u121 Z2109 121),Z3323⟩,⟨(R Z615 u108 108),(R Z1470 u30 30),Z2387,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z907 u20 20),Z1810,Z2688⟩,⟨⟨Z288,Z3994,Z288,Z288⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z498 106),(R Z4097 u60 60),(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2195 u44 44) u59 59),Z3395⟩,⟨(R (R Z692 u16 16) u30 30),Z1545,(R u79 Z2426 79),Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z957 u20 20),Z1847,(R u56 Z2764 56)⟩,⟨⟨Z372,(R Z4017 u20 20),Z372,Z372⟩,Z1128,(R u56 Z2019 56),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2310 101),Z3446⟩,⟨Z720,(R u127 (R u79 Z1598 79) 127),(R Z2483 u108 108),Z3716⟩⟩,⟨⟨⟨Z148,Z3931,Z148,Z148⟩,Z1016,(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,(R u85 Z1170 85),Z2050,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z557 79),(R Z4151 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1424,Z2358,Z3519⟩,⟨(R u79 Z769 79),Z1712,Z2579,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z842 1) 21),Z1774,(R Z2641 u123 123)⟩,⟨⟨Z184,(R Z3958 u60 60),Z184,Z184⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨⟨Z471,Z4079,Z471,Z471⟩,(R u57 Z1251 57),(R u106 Z2161 106),Z3331⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1482 85),(R u127 Z2411 127),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1814,(R Z2695 u120 120)⟩,⟨⟨Z293,Z4000,Z293,Z293⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨⟨Z502,Z4104,Z502,Z502⟩,Z1316,(R (R Z2220 u108 108) u123 123),Z3415⟩,⟨Z701,(R Z1549 u96 96),Z2437,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3915 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1863,(R u56 Z2769 56)⟩,⟨⟨Z383,(R Z4022 u20 20),Z383,Z383⟩,(R u21 Z1140 21),(R u56 Z2023 56),Z3204⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,Z1369,Z2325,Z3454⟩,⟨(R u79 Z751 79),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z2487 u108 108),Z3722⟩⟩,⟨⟨⟨Z156,Z3935,Z156,Z156⟩,Z1023,(R u101 Z1896 101),(R u127 Z2852 127)⟩,⟨⟨Z429,Z4043,Z429,Z429⟩,(R u32 Z1190 32),(R Z2060 u120 120),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z567,Z4158,Z567,Z567⟩,Z1434,(R u106 Z2366 106),Z3525⟩,⟨(R u79 Z774 79),Z1735,(R Z2589 u122 122),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z868 65) 85),Z1796,(R Z2646 u123 123)⟩,⟨⟨Z191,Z3983,Z191,Z191⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R Z484 u42 42),Z4085,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1274 121),(R (R u106 Z2168 106) u122 122),Z3341⟩,⟨(R u79 Z647 79),(R u85 Z1490 85),(R u79 Z2415 79),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,Z1831,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,(R Z1336 u122 122),(R u37 Z2278 37),Z3432⟩,⟨Z707,(R u32 Z1554 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3921,(R u65 Z126 65),(R u65 Z126 65)⟩,Z979,(R Z1868 u108 108),Z2797⟩,⟨⟨Z395,(R Z4027 u20 20),Z395,Z395⟩,(R u85 Z1156 85),(R u56 Z2028 56),(R Z3209 u122 122)⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1384,Z2339,Z3491⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1666 1) 37),Z2537,Z3752⟩⟩,⟨⟨⟨Z172,(R Z3943 u20 20),Z172,Z172⟩,Z1029,(R u37 Z1906 37),(R u56 Z2869 56)⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2064,(R u127 Z3296 127)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1441 u96 96),Z2371,Z3566⟩,⟨(R u79 Z805 79),Z1751,Z2594,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,Z814,(R u106 Z1756 106),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z177,Z3949,Z177,Z177⟩,Z1037,(R u37 Z1911 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4056,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1233 u96 96) u120 120),(R u121 (R u106 Z2100 106) 121),Z3319⟩,⟨Z612,(R u21 Z1461 21),Z2379,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1801,Z2682⟩,⟨⟨Z285,Z3991,Z285,Z285⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z3096⟩,⟨⟨(R u106 Z492 106),Z4090,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1296,(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨(R Z669 u69 69),Z1536,(R u79 Z2421 79),Z3620⟩⟩,⟨⟨⟨Z88,Z3904,Z88,Z88⟩,Z953,(R (R Z1843 u44 44) u52 52),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z346 79),(R Z4012 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1110 85),Z2011,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z521,Z4125,Z521,Z521⟩,Z1341,(R u37 Z2296 37),Z3439⟩,⟨Z715,(R u127 (R u79 Z1595 79) 127),Z2475,Z3666⟩⟩,⟨⟨⟨Z139,Z3927,Z139,Z139⟩,Z985,(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u85 Z1167 85),Z2044,(R u127 Z3245 127)⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,(R Z1393 u123 123),(R Z2351 u42 42),Z3505⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u52 52) u58 58),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z829 u96 96),Z1770,Z2632⟩,⟨⟨Z181,Z3954,Z181,Z181⟩,Z1041,(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨Z462,Z4060,Z462,Z462⟩,(R u57 Z1242 57),(R u106 Z2148 106),Z3325⟩,⟨(R Z616 u108 108),(R u85 Z1475 85),(R (R Z2406 u15 15) u63 63),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,Z1811,Z2689⟩,⟨⟨Z289,Z3997,Z289,Z289⟩,(R u21 Z1079 21),(R u37 Z1970 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z499,(R Z4098 u60 60),Z499,Z499⟩,(R (R Z1312 u28 28) u58 58),Z2214,Z3403⟩,⟨(R (R Z694 u16 16) u30 30),Z1546,(R u127 (R u79 Z2427 79) 127),Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3909,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z959 u20 20),Z1848,(R u56 Z2765 56)⟩,⟨⟨(R Z374 u16 16),(R Z4018 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1130 21),Z2020,Z3187⟩,⟨⟨(R Z538 u15 15),(R Z4130 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2311 101),Z3447⟩,⟨Z721,(R u127 (R u79 Z1599 79) 127),(R Z2484 u108 108),Z3718⟩⟩,⟨⟨⟨Z150,Z3932,Z150,Z150⟩,Z1017,(R u101 Z1892 101),(R Z2832 u63 63)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,(R u85 Z1171 85),Z2052,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,Z1428,(R u106 Z2361 106),Z3521⟩,⟨(R u79 Z771 79),Z1724,Z2583,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z847 1) 21),Z1782,(R Z2642 u123 123)⟩,⟨⟨Z185,Z3959,Z185,Z185⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R u121 Z1265 121),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3333⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1484 85),(R u79 Z2412 79),Z3612⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1817,(R Z2696 u120 120)⟩,⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1102 u30 30),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z503 106),Z4105,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1317,(R (R Z2221 u108 108) u123 123),Z3417⟩,⟨Z702,(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3916,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R Z1865 u108 108),Z2770⟩,⟨⟨Z386,(R Z4024 u20 20),Z386,Z386⟩,(R u21 Z1142 21),(R u56 Z2025 56),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z543 79),Z4135,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1372,Z2329,Z3456⟩,⟨(R u79 Z752 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2488,Z3724⟩⟩,⟨⟨⟨Z159,(R Z3937 u60 60),Z159,Z159⟩,Z1025,(R u101 Z1898 101),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2061 u120 120),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4159,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1435,(R u106 Z2367 106),Z3528⟩,⟨(R u79 Z775 79),(R Z1737 u42 42),(R Z2591 u122 122),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z873 65) 85),Z1797,Z2675⟩,⟨⟨Z247,Z3984,Z247,Z247⟩,(R u85 Z1065 85),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,(R u121 Z1277 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3351⟩,⟨(R u79 Z648 79),(R u85 Z1493 85),(R u127 Z2416 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z334 79),Z4006,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R Z1337 u122 122),(R u37 Z2281 37),Z3433⟩,⟨Z708,(R u32 Z1558 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3922 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,(R Z1869 u108 108),Z2798⟩,⟨⟨Z397,(R Z4028 u20 20),Z397,Z397⟩,(R u85 Z1157 85),Z2029,(R Z3210 u122 122)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,(R Z1389 u123 123),Z2343,Z3495⟩,⟨(R u79 Z757 79),(R u37 (R u1 Z1672 1) 37),Z2541,Z3755⟩⟩,⟨⟨⟨Z173,Z3944,Z173,Z173⟩,Z1031,(R u37 Z1907 37),(R u56 Z2875 56)⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R u57 Z2076 57),Z3302⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1442 u96 96),(R u106 Z2372 106),Z3568⟩,⟨(R u79 Z807 79),(R u106 Z1752 106),Z2613,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,(R u106 Z1758 106),Z2623⟩,⟨⟨Z178,Z3951,Z178,Z178⟩,Z1038,(R u37 Z1913 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,(R (R Z1234 u96 96) u120 120),(R u121 Z2102 121),Z3321⟩,⟨(R Z613 u108 108),(R u21 Z1462 21),Z2382,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z904 u20 20),Z1808,Z2683⟩,⟨⟨Z286,Z3992,Z286,Z286⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z495 106),Z4092,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1309 u28 28) u30 30),(R (R Z2193 u44 44) u59 59),Z3378⟩,⟨Z671,Z1543,(R u127 (R u79 Z2424 79) 127),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3905,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4013,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),Z2016,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,Z1358,(R u101 Z2304 101),Z3441⟩,⟨Z718,(R u79 Z1596 79),Z2477,Z3668⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,Z986,(R u101 Z1889 101),Z2806⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,(R u85 Z1168 85),Z2046,(R u127 Z3246 127)⟩,⟨⟨(R u79 Z555 79),Z4148,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1422,(R Z2354 u42 42),Z3506⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u58 58),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z830,Z1771,Z2636⟩,⟨⟨Z182,Z3955,Z182,Z182⟩,(R u21 Z1046 21),(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨⟨Z465,(R Z4062 u60 60),Z465,Z465⟩,(R u57 Z1245 57),(R u106 Z2150 106),Z3327⟩,⟨(R Z617 u108 108),(R u85 Z1478 85),(R (R Z2408 u15 15) u63 63),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1812,Z2693⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u106 Z500 106),Z4099,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2217 u108 108) u123 123),Z3408⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1547 u96 96),(R u127 (R u79 Z2428 79) 127),Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3910,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,Z1850,(R u56 Z2767 56)⟩,⟨⟨(R Z377 u16 16),(R Z4020 u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u21 Z1131 21),(R u56 Z2021 56),Z3198⟩,⟨⟨(R u79 Z539 79),Z4131,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3449⟩,⟨Z722,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2485,Z3719⟩⟩,⟨⟨⟨Z152,Z3933,Z152,Z152⟩,Z1019,(R u101 Z1894 101),(R u127 Z2849 127)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,Z2055,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z562,(R Z4156 u60 60),Z562,Z562⟩,Z1429,(R u106 Z2362 106),Z3522⟩,⟨(R u79 Z772 79),Z1728,Z2586,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z849 1) 21),Z1785,(R Z2644 u123 123)⟩,⟨⟨Z186,(R Z3981 u20 20),Z186,Z186⟩,(R u85 Z1061 85),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u121 Z1268 121),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3337⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1487 85),Z2413,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,Z925,Z1818,(R Z2698 u120 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4002,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u106 Z504 106),Z4106,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1326,(R Z2222 u123 123),Z3420⟩,⟨Z705,(R Z1552 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,(R Z1866 u108 108),Z2771⟩,⟨⟨Z392,(R Z4025 u20 20),Z392,Z392⟩,(R u21 Z1143 21),Z2026,(R Z3206 u122 122)⟩,⟨⟨(R u79 Z544 79),Z4136,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1373,Z2332,Z3458⟩,⟨(R u79 Z753 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R u57 Z2490 57),Z3742⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3938,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1026,(R u101 (R Z1904 u69 69) 101),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1196 32),(R Z2062 u120 120),(R u127 Z3291 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4165 u60 60),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1436,(R u106 Z2368 106),Z3563⟩,⟨(R u79 Z776 79),(R u106 Z1749 106),(R Z2592 u122 122),Z3782⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,(R u85 (R u65 Z875 65) 85),Z1798,Z2676⟩,⟨⟨(R Z270 u5 5),Z3985,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,(R u121 Z1280 121),Z2170,Z3352⟩,⟨Z651,Z1496,(R u79 Z2417 79),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3900 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z930,(R Z1840 u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z335 79),Z4007,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z515,(R Z4111 u60 60),Z515,Z515⟩,(R Z1338 u122 122),(R u37 Z2284 37),Z3434⟩,⟨Z709,(R (R Z1579 u15 15) u63 63),Z2464,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,(R Z1870 u108 108),Z2799⟩,⟨⟨Z399,(R Z4029 u20 20),Z399,Z399⟩,(R u85 Z1158 85),(R u56 Z2030 56),(R u127 Z3239 127)⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,(R Z1390 u123 123),Z2344,Z3496⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1677 1) 37),Z2560,Z3756⟩⟩,⟨⟨⟨Z174,Z3945,Z174,Z174⟩,Z1033,(R u37 Z1908 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R u57 Z2080 57),(R (R Z3316 u96 96) u120 120)⟩,⟨Z594,(R Z1443 u96 96),(R u106 Z2373 106),Z3569⟩,⟨(R u79 Z808 79),(R u106 Z1753 106),(R (R Z2615 u52 52) u59 59),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z818,Z1761,Z2626⟩,⟨⟨Z179,Z3952,Z179,Z179⟩,Z1039,(R u37 Z1914 37),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,Z1235,(R u121 Z2106 121),Z3322⟩,⟨(R Z614 u108 108),(R u21 Z1467 21),Z2383,Z3577⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z906 u20 20),Z1809,Z2687⟩,⟨⟨Z287,Z3993,Z287,Z287⟩,Z1076,(R u37 Z1961 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2194 u44 44) u59 59),Z3388⟩,⟨Z689,Z1544,(R u127 Z2425 127),Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,Z1845,Z2753⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,(R u85 Z1112 85),(R u56 Z2017 56),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2307 101),Z3445⟩,⟨Z719,(R u127 Z1597 127),(R Z2482 u108 108),Z3670⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,Z988,(R u101 Z1890 101),(R u56 Z2812 56)⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u85 Z1169 85),Z2048,(R u127 Z3247 127)⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1423,(R u106 Z2356 106),Z3517⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1704 65) 101),Z2570,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z836 1) 21),Z1773,Z2639⟩,⟨⟨Z183,Z3956,Z183,Z183⟩,(R u21 Z1052 21),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z470,Z4063,Z470,Z470⟩,(R u57 Z1248 57),(R u106 Z2152 106),Z3328⟩,⟨Z618,(R u85 Z1481 85),Z2409,Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1813,(R Z2694 u120 120)⟩,⟨⟨Z292,Z3999,Z292,Z292⟩,(R u21 Z1083 21),(R u101 Z1985 101),Z3105⟩,⟨⟨(R u106 Z501 106),Z4100,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2219 u108 108) u123 123),Z3412⟩,⟨Z698,(R Z1548 u96 96),Z2435,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,Z1856,(R u56 Z2768 56)⟩,⟨⟨(R Z379 u16 16),(R Z4021 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1133 21),Z2022,Z3199⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1368,(R u101 Z2320 101),Z3452⟩,⟨Z723,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2486 u108 108),Z3721⟩⟩,⟨⟨⟨Z154,Z3934,Z154,Z154⟩,Z1020,(R u101 Z1895 101),(R u127 Z2850 127)⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R Z2058 u120 120),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z565,(R Z4157 u60 60),Z565,Z565⟩,Z1430,Z2365,Z3524⟩,⟨(R u79 Z773 79),(R Z1734 u42 42),(R Z2588 u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z862 65) 85),Z1788,(R Z2645 u123 123)⟩,⟨⟨Z187,(R Z3982 u20 20),Z187,Z187⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R Z481 u42 42),Z4084,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1271 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3339⟩,⟨(R u79 Z645 79),(R u85 Z1488 85),(R u127 Z2414 127),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,Z1819,Z2700⟩,⟨⟨(R u79 Z331 79),Z4003,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z505 106),Z4107,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1328,Z2276,Z3427⟩,⟨Z706,Z1553,(R (R Z2459 u16 16) u64 64),Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3920,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,Z1867,Z2796⟩,⟨⟨Z394,(R Z4026 u20 20),Z394,Z394⟩,(R u21 Z1144 21),(R u56 Z2027 56),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z545 79),(R Z4138 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1375,Z2333,Z3488⟩,⟨(R u79 Z754 79),Z1659,(R u121 Z2516 121),Z3746⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3942,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1028,Z1905,(R u56 Z2863 56)⟩,⟨⟨(R u65 Z440 65),(R Z4047 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u56 (R u32 Z1197 32) 56),(R Z2063 u120 120),(R u127 Z3293 127)⟩,⟨(R (R Z589 u28 28) u44 44),Z1440,Z2369,Z3564⟩,⟨(R u79 Z804 79),Z1750,(R Z2593 u122 122),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,Z1799,Z2677⟩,⟨⟨(R Z272 u5 5),Z3986,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1068 85),Z1957,(R u121 Z2944 121)⟩,⟨⟨(R u106 Z489 106),Z4088,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1282,Z2183,Z3357⟩,⟨(R u79 Z656 79),Z1532,(R u127 (R u79 Z2418 79) 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R Z1841 u52 52),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z516,Z4112,Z516,Z516⟩,(R Z1339 u122 122),(R u37 Z2285 37),Z3436⟩,⟨Z713,(R u79 Z1591 79),Z2469,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,(R u37 Z1873 37),(R Z2800 u120 120)⟩,⟨⟨Z400,(R (R Z4031 u20 20) u60 60),Z400,Z400⟩,(R u85 Z1159 85),(R u56 Z2031 56),(R u127 Z3240 127)⟩,⟨⟨(R u79 Z550 79),Z4143,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1391 u123 123),Z2345,Z3500⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u52 52) u58 58),Z3758⟩⟩,⟨⟨⟨Z175,Z3947,Z175,Z175⟩,Z1035,(R u37 Z1909 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1230 u96 96) u120 120),(R u121 (R u106 Z2093 106) 121),Z3317⟩,⟨Z603,(R Z1446 u96 96),(R u106 Z2374 106),Z3570⟩,⟨(R u79 Z810 79),Z1754,(R (R Z2616 u52 52) u59 59),Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
