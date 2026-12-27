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
private def s2739508 : Store4 := (node (node (node (node (node (lf 155655) (lf 136901614297241) (lf 141302345490653) (lf 15436374118)) (node (lf 12147957907) (lf 98531217785703672605851654) (lf 7315693645) (lf 14362173526)) (node (lf 14966841505) (lf 7449731087) (lf 8389607532) (lf 14966841505)) (node (lf 7315234853) (lf 14832853147) (lf 3211615) (lf 7315234853))) (node (node (lf 1351813) (lf 139100905906333) (lf 8634112179769926238370) (lf 12080472116)) (node (lf 30238247673863) (lf 360328107062231048) (lf 8523735087) (lf 138553766936676)) (node (lf 319523) (lf 5436448785) (lf 69827176546366) (lf 319523)) (node (lf 16040583343) (lf 139103322218715) (lf 117657408552976) (lf 16040583343))) (node (node (lf 40133852209159) (lf 17114325175) (lf 60480052543526) (lf 139650191573046)) (node (lf 118209782145171) (lf 1794253) (lf 1007667) (lf 118209782145171)) (node (lf 1026915284114751620) (lf 6107619411) (lf 141304359002337) (lf 1026915284114751620)) (node (lf 12282388627) (lf 53332690034775) (lf 123155503644696) (lf 12282388627))) (node (node (lf 95118293082253) (lf 125907840344261) (lf 136904835915977) (lf 16912449603)) (node (lf 1269787) (lf 14832771277) (lf 16712007864) (lf 1269787)) (node (lf 1035923583015338118) (lf 47834259308566) (lf 3309867) (lf 1035923583015338118)) (node (lf 34088551858214) (lf 17114603743) (lf 126454307012636) (lf 34088551858214)))) (node (node (node (lf 1597573) (lf 136351858458776) (lf 141302345474257) (lf 2031779)) (node (lf 12147990681) (lf 127008023060679) (lf 110016824868412175078228012) (lf 139652339056726)) (node (lf 999903581619568782) (lf 16040730831) (lf 141304224768221) (lf 999903581619568782)) (node (lf 12684992677) (lf 16846119067) (lf 3285391) (lf 12684992677))) (node (node (lf 4765048839) (lf 4228341815) (lf 59380406698020) (lf 139650057355316)) (node (lf 47832446984199) (lf 114912455614661) (lf 140203773452463) (lf 16644882534)) (node (lf 1859747) (lf 6510223377) (lf 141304358985951) (lf 1859747)) (node (lf 11879694480) (lf 15101305037) (lf 15771762704) (lf 11879694480))) (node (node (lf 1677860873) (lf 565315) (lf 128108608643271) (lf 14362894422)) (node (lf 118209782145159) (lf 1794243) (lf 67076786634802) (lf 118209782145159)) (node (lf 6912598055) (lf 1728659) (lf 141304291885280) (lf 6912598055)) (node (lf 434226) (lf 69825498701903) (lf 15771828248) (lf 434226))) (node (node (lf 11745239183) (lf 125907571875973) (lf 136355080077512) (lf 117661166649416)) (node (lf 1286173) (lf 15906480325) (lf 8389615675) (lf 1286173)) (node (lf 294920) (lf 122060220809414) (lf 3293509) (lf 294920)) (node (lf 105015777091763) (lf 140202699579599) (lf 138548935098396) (lf 105015777091763)))) (node (node (node (lf 1335443) (lf 12819325083) (lf 1013431976714698912) (lf 100067638165556)) (node (lf 1482905) (lf 127007486173319) (lf 139104127393965) (lf 15772418144)) (node (lf 10805813393) (lf 13893165199) (lf 1153060609606910140) (lf 10805813393)) (node (lf 15906218125) (lf 53332555816989) (lf 3219847) (lf 15906218125))) (node (node (lf 11208351879) (lf 8523341871) (lf 1062977070778040516) (lf 117659958689846)) (node (lf 10268893319) (lf 936859236700815496) (lf 1144045712696787118) (lf 2031851)) (node (lf 3557072901) (lf 123709085556937) (lf 141304358756543) (lf 3557072901)) (node (lf 3959857203) (lf 123709890863261) (lf 85772107743256) (lf 3959857203))) (node (node (lf 84122371432583) (lf 1614019) (lf 131407143297191) (lf 15302418532)) (node (lf 1677901832) (lf 5436448837) (lf 1859795) (lf 1677901832)) (node (lf 56628540203047) (lf 1810643) (lf 3187075) (lf 56628540203047)) (node (lf 12416622771) (lf 123710025195735) (lf 10940022812) (lf 12416622771))) (node (node (lf 7674566190327676371080) (lf 1630279) (lf 876643) (lf 13422649416)) (node (lf 10805813403) (lf 15906480269) (lf 16980599003) (lf 10805813403)) (node (lf 1532077) (lf 999917328870719638) (lf 3342663) (lf 1532077)) (node (lf 101717107859607) (lf 9371954918371161194702) (lf 1335363) (lf 101717107859607)))) (node (node (node (lf 4630814725) (lf 139100906021045) (lf 1153045214430625952) (lf 117659824472116)) (node (lf 810733705035399300) (lf 8486466157489704943750) (lf 8523735143) (lf 126459138850916)) (node (lf 15100813457) (lf 5436465225) (lf 2089087) (lf 15100813457)) (node (lf 11879702671) (lf 68725987057693) (lf 100065222246416) (lf 11879702671))) (node (node (lf 13356032135) (lf 140200551866551) (lf 1062977070777794724) (lf 12214689846)) (node (lf 118207768879239) (lf 1044949476249731208) (lf 901200) (lf 17047576702)) (node (lf 55528894275589) (lf 1008921229322191048) (lf 1153061709118423230) (lf 55528894275589)) (node (lf 12282405043) (lf 16980353181) (lf 10201096216) (lf 12282405043))) (node (node (lf 110511187370117) (lf 1613893) (lf 1071984270166769830) (lf 1597547)) (node (lf 101715094462601) (lf 6241755205) (lf 141303956185273) (lf 101715094462601)) (node (lf 127005338427527) (lf 1761367) (lf 3326211) (lf 127005338427527)) (node (lf 12685058213) (lf 140202833862871) (lf 13087506460) (lf 12685058213))) (node (node (lf 1269907) (lf 56629748359175) (lf 1925347) (lf 139651399532616)) (node (lf 14832378013) (lf 6376005711) (lf 16846119099) (lf 14832378013)) (node (lf 1925295) (lf 6376087579) (lf 3260747) (lf 1925295)) (node (lf 855785096552431766) (lf 6510329948) (lf 14362001443) (lf 855785096552431766))))) (node (node (node (node (lf 9518817198302440767492) (lf 136901614280857) (lf 141302345490641) (lf 1335403)) (node (lf 1253523) (lf 118211393167559) (lf 7315693613) (lf 15772336214)) (node (lf 855771900466610318) (lf 4058707078566841466894) (lf 8389607516) (lf 855771900466610318)) (node (lf 11879686309) (lf 16846151899) (lf 3318163) (lf 11879686309))) (node (node (lf 1613957) (lf 851282596235411612) (lf 1876069) (lf 15772057652)) (node (lf 47830433718279) (lf 40136872591368) (lf 69826438291535) (lf 139653278580836)) (node (lf 1351843) (lf 6510223433) (lf 69827176415294) (lf 1351843)) (node (lf 16040452239) (lf 123709890977949) (lf 123154966773776) (lf 16040452239))) (node (node (lf 1677795333) (lf 17114325167) (lf 56631426072614) (lf 13422362691)) (node (lf 12282159239) (lf 1695939) (lf 811091) (lf 12282159239)) (node (lf 1026919682161262724) (lf 5839151123) (lf 141304358969569) (lf 1026919682161262724)) (node (lf 6863008549520194945170) (lf 69825498701915) (lf 125354526933016) (lf 6863008549520194945170))) (node (node (lf 112710479126669) (lf 112713432342661) (lf 136904835899593) (lf 16913031292)) (node (lf 10537361555) (lf 15906513101) (lf 2056315) (lf 10537361555)) (node (lf 2617548809) (lf 51682885550102) (lf 3326251) (lf 2617548809)) (node (lf 34088551858198) (lf 140202699612375) (lf 10469859356) (lf 34088551858198)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 141302345474209) (lf 16912769148)) (node (lf 1286297) (lf 118210990497927) (lf 139104127590605) (lf 125359358771296)) (node (lf 999903581619536014) (lf 14027448463) (lf 141304224653533) (lf 999903581619536014)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 3342703) (lf 11611185293))) (node (node (lf 10134560903) (lf 8523341883) (lf 55531914428452) (lf 12214362166)) (node (lf 10268893331) (lf 114912455614601) (lf 131407143362735) (lf 138553901154406)) (node (lf 1351717) (lf 123709085573321) (lf 141304358985919) (lf 1351717)) (node (lf 11879678096) (lf 16980386013) (lf 16644177936) (lf 11879678096))) (node (node (lf 40133852274697) (lf 581699) (lf 131407277777095) (lf 15033172035)) (node (lf 1253401) (lf 1925339) (lf 2056419) (lf 1253401)) (node (lf 3691307015) (lf 14698602707) (lf 141304291852512) (lf 3691307015)) (node (lf 3557179428) (lf 69825364451415) (lf 16644243480) (lf 3557179428))) (node (node (lf 13892722831) (lf 15369609413) (lf 1925227) (lf 123158724870216)) (node (lf 6174253082) (lf 13758931085) (lf 8523833435) (lf 6174253082)) (node (lf 10994736881380318609442) (lf 122060220809366) (lf 3342661) (lf 10994736881380318609442)) (node (lf 101717107957927) (lf 14967038159) (lf 139648446742556) (lf 101717107957927)))) (node (node (node (lf 1597587) (lf 16845889723) (lf 1153045214564941984) (lf 12080144436)) (node (lf 1286277) (lf 127008023044231) (lf 1067481769849749676) (lf 16644833376)) (node (lf 15100813469) (lf 16040845519) (lf 1153060609606779068) (lf 15100813469)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 83572547584016) (lf 8707709976289488437388))) (node (node (lf 13355835527) (lf 69823216705591) (lf 1062977070778040484) (lf 123157516910646)) (node (lf 12282175639) (lf 8560226109437932765320) (lf 7382859856) (lf 16912449643)) (node (lf 6778429477) (lf 114912724066449) (lf 140204578824383) (lf 6778429477)) (node (lf 3557187603) (lf 139103322218653) (lf 10939990040) (lf 3557187603))) (node (node (lf 110510650499207) (lf 1630403) (lf 1071984270166999238) (lf 15435874371)) (node (lf 1677901832) (lf 6241787981) (lf 1859763) (lf 1677901832)) (node (lf 56628540137479) (lf 1728709) (lf 3227907) (lf 56628540137479)) (node (lf 103916265447589) (lf 140202833862875) (lf 98966515908636) (lf 103916265447589))) (node (node (lf 7674638256168252850312) (lf 47834058006599) (lf 1007723) (lf 15772221512)) (node (lf 10537361549) (lf 8707854109071898083468) (lf 16980598971) (lf 10537361549)) (node (lf 1925293) (lf 1794139) (lf 3162443) (lf 1925293)) (node (lf 855785096552530086) (lf 1843297) (lf 1597603) (lf 855785096552530086)))) (node (node (node (lf 1122437) (lf 139100906021021) (lf 1859683) (lf 123157382692916)) (node (lf 1237015) (lf 1646665) (lf 7449927759) (lf 15301697636)) (node (lf 123705863905425) (lf 6510223439) (lf 69827243663455) (lf 123705863905425)) (node (lf 12819226791) (lf 68725718491165) (lf 9664225296) (lf 12819226791))) (node (node (lf 7305658333200028598407) (lf 17114325179) (lf 1892455) (lf 15772074038)) (node (lf 118209782161559) (lf 12175328519692063703106) (lf 884816) (lf 16913465468)) (node (lf 125906229502117) (lf 941365585509941392) (lf 1153061708313116862) (lf 125906229502117)) (node (lf 12550840499) (lf 139103053652125) (lf 13087473688) (lf 12550840499))) (node (node (lf 110511187435657) (lf 11953832472922519257092) (lf 1071983720075411622) (lf 1925315)) (node (lf 12416458905) (lf 7315497029) (lf 17181909224) (lf 12416458905)) (node (lf 127005875298439) (lf 52232641372183) (lf 3350935) (lf 127005875298439)) (node (lf 846777897163571364) (lf 15101321431) (lf 109961632350236) (lf 846777897163571364))) (node (node (lf 1466515) (lf 56630687948871) (lf 2056427) (lf 123159664394326)) (node (lf 12819112091) (lf 7449747535) (lf 9372081034554964132026) (lf 12819112091)) (node (lf 1532067) (lf 14967087323) (lf 3293515) (lf 1532067)) (node (lf 855784546461073558) (lf 53332622934096) (lf 14362632278) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 101717040857240) (lf 123710025113761) (lf 1925283)) (node (lf 1286291) (lf 127007486189767) (lf 8389501005) (lf 16644751446)) (node (lf 999887088542466190) (lf 14027448519) (lf 8389492828) (lf 999887088542466190)) (node (lf 11879686285) (lf 14967070875) (lf 3309933) (lf 11879686285))) (node (node (lf 13221798021) (lf 1135011022429847708) (lf 59930162274341) (lf 16644472884)) (node (lf 47832447000599) (lf 43985364631560) (lf 110621361574202983892762670) (lf 15435915366)) (node (lf 1368227) (lf 53331750363153) (lf 69826371108926) (lf 1368227)) (node (lf 8781505959783715618958) (lf 16980353243) (lf 125353990062096) (lf 8781505959783715618958))) (node (node (lf 40133852209157) (lf 1144019321196298414) (lf 60480052314150) (lf 13423370312)) (node (lf 14429642887) (lf 1794255) (lf 811059) (lf 14429642887)) (node (lf 1368103) (lf 1761491) (lf 141304224751841) (lf 1368103)) (node (lf 1482805) (lf 53332690001999) (lf 126454038577176) (lf 1482805))) (node (node (lf 112711552966797) (lf 15369576645) (lf 136355080093924) (lf 17046683715)) (node (lf 14698127515) (lf 14027432077) (lf 8523849851) (lf 14698127515)) (node (lf 311332) (lf 423386199232135190) (lf 3178821) (lf 311332)) (node (lf 30239925518358) (lf 14967070935) (lf 15771861020) (lf 30239925518358)))) (node (node (node (lf 1335431) (lf 16845873339) (lf 141302345375905) (lf 17046683683)) (node (lf 12147957893) (lf 127007083520135) (lf 139104127590573) (lf 126458870415456)) (node (lf 999903581216882830) (lf 14966972615) (lf 141304224522429) (lf 999903581216882830)) (node (lf 15906218149) (lf 1810525) (lf 3252619) (lf 15906218149))) (node (node (lf 11208302727) (lf 4228309039) (lf 130307766132933) (lf 13087719478)) (node (lf 100615582834835) (lf 114912455598217) (lf 140203773255855) (lf 139653412798566)) (node (lf 3557138469) (lf 114912858284177) (lf 141304358887647) (lf 3557138469)) (node (lf 1466419) (lf 15101304989) (lf 138548129792016) (lf 1466419))) (node (node (lf 4899086345) (lf 680003) (lf 128108608413863) (lf 15033983072)) (node (lf 1677901832) (lf 1053962173398220994) (lf 2056403) (lf 1677901832)) (node (lf 6912663591) (lf 14430134419) (lf 141304157634784) (lf 6912663591)) (node (lf 434212) (lf 69825364418639) (lf 138548666662936) (lf 434212))) (node (node (lf 13892706439) (lf 15369543813) (lf 893035) (lf 125357748158536)) (node (lf 50579481247756) (lf 15906611405) (lf 8523833403) (lf 50579481247756)) (node (lf 1433773) (lf 118211594469526) (lf 3211591) (lf 1433773)) (node (lf 105015777091751) (lf 17114587351) (lf 12080930868) (lf 105015777091751)))) (node (node (node (lf 873787397950718084) (lf 12550824091) (lf 9445746397716005126304) (lf 13087703092)) (node (lf 1482909) (lf 7896134315035445444742) (lf 1135037413930401964) (lf 138553498501216)) (node (lf 10805780625) (lf 16040714383) (lf 1139548160517701820) (lf 10805780625)) (node (lf 7449468967) (lf 68725987057741) (lf 10939924496) (lf 7449468967))) (node (node (lf 11208417415) (lf 69823216672815) (lf 1044961022799544484) (lf 125356540198966)) (node (lf 14429659287) (lf 1044945627757707400) (lf 901228) (lf 16913358972)) (node (lf 6778298373) (lf 123709085556881) (lf 1153061709118554334) (lf 6778298373)) (node (lf 3959873587) (lf 16980353229) (lf 98966247473176) (lf 3959873587))) (node (node (lf 110511187370119) (lf 1728707) (lf 1071984270166999206) (lf 15436636262)) (node (lf 204808) (lf 7315529805) (lf 1728691) (lf 204808)) (node (lf 100617059360903) (lf 1810629) (lf 3252619) (lf 100617059360903)) (node (lf 12685090997) (lf 15101321435) (lf 100066027552796) (lf 12685090997))) (node (node (lf 7674638256168252833928) (lf 56630151028807) (lf 1941739) (lf 16644636744)) (node (lf 10805813389) (lf 1695823) (lf 17114816731) (lf 10805813389)) (node (lf 1433763) (lf 6376104027) (lf 3195211) (lf 1433763)) (node (lf 855785096552530070) (lf 53332690051153) (lf 13422362659) (lf 855785096552530070)))) (node (node (node (lf 11074084997) (lf 139100905971885) (lf 6913040483) (lf 125356405981236)) (node (lf 30238247673875) (lf 43985364631620) (lf 7449927727) (lf 15772450916)) (node (lf 1008894837687255184) (lf 53331750395977) (lf 69826438225983) (lf 1008894837687255184)) (node (lf 11745419407) (lf 12839492374438441861196) (lf 13087408144) (lf 11745419407))) (node (node (lf 1122313) (lf 12819292335) (lf 61029808136231) (lf 16644489270)) (node (lf 12282159251) (lf 1695949) (lf 1007715) (lf 17047683198)) (node (lf 125906229436549) (lf 1008921229322190992) (lf 1148555359906676926) (lf 125906229436549)) (node (lf 12148170899) (lf 9298167940976811278492) (lf 109961363914776) (lf 12148170899))) (node (node (lf 1155085) (lf 11953940561512599404548) (lf 136904835916005) (lf 2031683)) (node (lf 12416393353) (lf 7315628109) (lf 140754200363192) (lf 12416393353)) (node (lf 819750800901554310) (lf 51682885648454) (lf 3195179) (lf 819750800901554310)) (node (lf 1499191) (lf 140202833862863) (lf 117658213859356) (lf 1499191))) (node (node (lf 1728659) (lf 56630687883271) (lf 1941613) (lf 125358687682646)) (node (lf 12819112087) (lf 5302181903) (lf 2072701) (lf 12819112087)) (node (lf 1925307) (lf 14832853203) (lf 3342667) (lf 1925307)) (node (lf 101717107974297) (lf 6510329936) (lf 15033720928) (lf 101717107974297))))) (node (node (node (node (lf 1335429) (lf 136351858475160) (lf 141302345490593) (lf 2031651)) (node (lf 1482899) (lf 113812943986823) (lf 8389500973) (lf 138552827412566)) (node (lf 999903581619568790) (lf 14966989007) (lf 141304224768237) (lf 999903581619568790)) (node (lf 15906250925) (lf 14698569883) (lf 3211631) (lf 15906250925))) (node (node (lf 1105927) (lf 1564735) (lf 59380406698052) (lf 138550545711156)) (node (lf 47832446984211) (lf 43985364615176) (lf 140203773452495) (lf 15772467302)) (node (lf 1466531) (lf 5436416017) (lf 141304358985967) (lf 1466531)) (node (lf 11879694508) (lf 14832853149) (lf 126453501706256) (lf 11879694508))) (node (node (lf 4899020805) (lf 1597507) (lf 495452590436827174) (lf 14362001475)) (node (lf 14429905047) (lf 1925327) (lf 679987) (lf 14429905047)) (node (lf 3691372583) (lf 1794259) (lf 141304291885304) (lf 3691372583)) (node (lf 3557179428) (lf 69825498701911) (lf 10201423896) (lf 3557179428))) (node (node (lf 9731956871) (lf 13490495621) (lf 128108541542600) (lf 17047249022)) (node (lf 981886983818403986) (lf 14832738501) (lf 8389615707) (lf 981886983818403986)) (node (lf 311304) (lf 122609976631495) (lf 3227973) (lf 311304)) (node (lf 34088551759894) (lf 17114587355) (lf 16644276252) (lf 34088551759894)))) (node (node (node (lf 1597575) (lf 12819325107) (lf 1153045214564942032) (lf 17046986878)) (node (lf 1253509) (lf 127008023109831) (lf 130307497500845) (lf 15033262176)) (node (lf 10805813401) (lf 16040714439) (lf 1153060609606910172) (lf 10805813401)) (node (lf 15906349229) (lf 68725987057755) (lf 3187075) (lf 15906349229))) (node (node (lf 13355786375) (lf 8523341879) (lf 130307766132901) (lf 109963377180726)) (node (lf 118207768879251) (lf 1044949476249747652) (lf 1076488969238724782) (lf 2031723)) (node (lf 6778363941) (lf 123709085573265) (lf 141304358887615) (lf 6778363941)) (node (lf 3691421747) (lf 139103322218701) (lf 139647641436176) (lf 3691421747))) (node (node (lf 4899151881) (lf 811075) (lf 127008828350631) (lf 15301640259)) (node (lf 204822) (lf 1679437) (lf 2056371) (lf 204822)) (node (lf 6912532487) (lf 14832787653) (lf 3162371) (lf 6912532487)) (node (lf 101716973740197) (lf 12913153249393756520526) (lf 139648178307096) (lf 101716973740197))) (node (node (lf 927837190414786694) (lf 8412634141899923931268) (lf 909419) (lf 126457259802696)) (node (lf 6174253068) (lf 14832738445) (lf 17114833147) (lf 6174253068)) (node (lf 1417379) (lf 122060220711062) (lf 3227975) (lf 1417379)) (node (lf 105015777091735) (lf 17114587343) (lf 12215148598) (lf 105015777091735)))) (node (node (node (lf 4630585349) (lf 16845856923) (lf 1153045214564843680) (lf 109963242962996)) (node (lf 1482885) (lf 8486430125394151096454) (lf 1957999) (lf 139653010145376)) (node (lf 15100813465) (lf 1712209) (lf 1153060608667254972) (lf 15100813465)) (node (lf 7449600047) (lf 53332555702301) (lf 98965710602256) (lf 7449600047))) (node (node (lf 13355901063) (lf 12819325111) (lf 1062975421309026468) (lf 126456051843126)) (node (lf 100615582834823) (lf 1044949476249747592) (lf 7382859856) (lf 17046683755)) (node (lf 55528894341157) (lf 123709085524113) (lf 1153061709118554302) (lf 55528894341157)) (node (lf 3691405331) (lf 14832738461) (lf 100065759117336) (lf 3691405331))) (node (node (lf 110510650499205) (lf 1859779) (lf 1044962122311188646) (lf 1925187)) (node (lf 12416393367) (lf 5436448781) (lf 137454121795762) (lf 12416393367)) (node (lf 127005875364007) (lf 14765670596) (lf 3293443) (lf 127005875364007)) (node (lf 12416622757) (lf 123710025162959) (lf 10469531676) (lf 12416622757))) (node (node (lf 1237139) (lf 56630687899719) (lf 1958123) (lf 138551887888456)) (node (lf 12684894365) (lf 5436465223) (lf 17114816699) (lf 12684894365)) (node (lf 1532079) (lf 6241869907) (lf 3244363) (lf 1532079)) (node (lf 828762948696850582) (lf 53332622934096) (lf 13423108168) (lf 828762948696850582)))) (node (node (node (lf 11074117765) (lf 139100905971869) (lf 15504023779) (lf 126455917625396)) (node (lf 47830433718291) (lf 360328107062231048) (lf 8523735119) (lf 16644866148)) (node (lf 303139) (lf 6510223437) (lf 69827176546398) (lf 303139)) (node (lf 16040452263) (lf 15101305051) (lf 109960827043856) (lf 16040452263))) (node (node (lf 1677795335) (lf 140200551833775) (lf 60480052543558) (lf 138550679928886)) (node (lf 14429642899) (lf 1679555) (lf 1007699) (lf 139654889193596)) (node (lf 810742502000967812) (lf 1728595) (lf 141304359002361) (lf 810742502000967812)) (node (lf 12550856883) (lf 1826911) (lf 117657945423896) (lf 12550856883))) (node (node (lf 86321394720901) (lf 13758963909) (lf 128108608659657) (lf 2031811)) (node (lf 828750302635278472) (lf 14027432133) (lf 17181909176) (lf 828750302635278472)) (node (lf 1035927981531652258) (lf 51682885648406) (lf 3244331) (lf 1035927981531652258)) (node (lf 34638307581975) (lf 15101321423) (lf 125354795368476) (lf 34638307581975))) (node (node (lf 12013756563) (lf 98530627489893313900199942) (lf 8389501029) (lf 126458199326806)) (node (lf 14966595735) (lf 7449862223) (lf 68727664902236) (lf 14966595735)) (node (lf 1053944579064430754) (lf 16846135515) (lf 3277149) (lf 1053944579064430754)) (node (lf 136901614297269) (lf 6510313552) (lf 15302156388) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd72360c27706b9 0x7d2361c27b078a 0x139429146c58372 0x1b261f483688d8f) (w 0x1b2e01f80430005 0x1152366c14703c1 0x126429046cf89a6 0x1b4e26685348da3)) (q (w 0x148c36ac4c103c5 0xf7c1ea82cc8daf 0x1b6e263835e8db3 0xd5c01180850029) (w 0x1b7e0d781e28dbb 0xdaa370c4ef0a1d 0xa0c1b746e3816a 0x6fc07346e587ae))) (q (q (w 0x14fc37046e78382 0x189431386290dd3 0x1bb620e843e8dd7 0x144a377c5910ae9) (w 0x14fc26d46f189de 0xd141f6836a8de7 0x1bde12081f88deb 0x172a37cc24103e9)) (q (w 0x1bee2de85c308c6 0xdaa37ec28906d9 0x12fc28f46ff87b6 0xd5a381c35d0e03) (w 0x13bc288470584be 0x1c260dc86f88e0f 0xfb4385c28b06dd 0x1c3e11785228e1b)))) (q (q (q (w 0x174a388c5410de1 0x11f428a47138122 0x2443084715871a 0x1c6604886268e2f) (w 0x187238dc0910c51 0x160c2bd471d84ca 0x1c7e0b582bb0ac2 0x52390c07b0029)) (q (w 0xc043814723810e 0xa2c00a42fd85fa 0x5ac2ad85628603 0x1c0e262842a8ac7) (w 0x1c4a371c3ed0dc5 0xedc16647138116 0xb7c15b4725874e 0x197c00a4727856a))) (q (q (w 0xa2c1b6465f8c12 0x1cae11c817e8e53 0xc02396c53f09b9 0x11f428b430184a6) (w 0x1cc61f0810a8e5f 0x148a399c3db06dd 0x13540fb473589d6 0x1ce6278838a8e6f)) (q (w 0x5aa39dc1ad03ed 0xeac38845618ac2 0x45c1f084168e7b 0x49c0fb85ee8e7f) (w 0x6bc0e44741824a 0x5404b86170e87 0xdac0f8862f00ee 0x1d162708345024a))))) (q (q (q (q (w 0x1b723a3c3990a05 0xfb433c47258e4a 0x1d2e09981cc8e93 0x185c391c0970e45) (w 0xb9c218866d0e96 0x19cc1bd82cd05da 0x1d2c336474d824a 0xe0c166826b0e9f)) (q (w 0x21c03d861709ae 0x1d341ab8023002a 0x19cc14a83450e8a 0x113401c812504a6) (w 0x11fc2824745889e 0x1d4627287468e9b 0x10d40c68021027d 0x1d2c33e82650862))) (q (q (w 0x1c8c3a9c1250c32 0x24c00a4755824a 0x523abc7250692 0x94c3acc08f0106) (w 0x1d763a5867c8eb7 0x140a3afc22f03c1 0xd141b54761871a 0xe0c29484fa8ec7)) (q (w 0x14f23b2c17902ee 0x1d9e1f686e3099a 0x16da3b4c4e50a05 0x18423b5c5b503fe) (w 0x1dae3b582010406 0x15223acc1250eb1 0x7ac1b584d70a52 0xd143ac85b703e2)))) (q (q (q (w 0x142426b475987e6 0xdac1df870e8edb 0x79c0f0809b0982 0x9ac2e1476f845e) (w 0x170a3b8c3570e96 0x1dce23e847f0866 0xfc23bac133038d 0x42c081830d070a)) (q (w 0xe4092875a870b 0x1dde13284348eb7 0x1de609581330b86 0x8123bdc74b0b85) (w 0x1d7c2e7477d83ba 0x1dd42e1477f8a7e 0xf1c29e85ce8f03 0x72426085028f07))) (q (q (w 0x1c8a3c3c3990f0b 0x1de40e64789824a 0x1d1c2e647798b6a 0x14f411381e08f17) (w 0x94c3c487788f1b 0x1de6227844d0072 0xef41ab80230e41 0x6b40f585b70efe)) (q (w 0x51409283f309ae 0x89c3c1472181d2 0x1dca3c1c1e106ba 0xf1c1ae47738256) (w 0x7b429e85cf0f1f 0x16dc0d787828f23 0x94c390833f0f22 0x138401c814504e2)))))) (q (q (q (q (q (w 0x4ac0e6472189b6 0x1e4619183fc8f07 0x1e562e78793878e 0x136c2de87978a7e) (w 0xc3439084e30f16 0x94c1ac8295058a 0x1dc00a47218072 0xe0c1ab836b0046)) (q (w 0x8123c5c34506fe 0x1e2c26b879983d6 0x16fc1478345059a 0xe409282530e42) (w 0x1de42e4844f08a2 0x1c862da844d09c2 0x5740d7877f0ec9 0x1d960a281250b6e))) (q (q (w 0x7743ac83b50ee1 0xd1426d84e10eca 0xdac0f882048eb3 0xd143cc84d70eb2) (w 0x94c39082bd052a 0x13843bc844f0072 0xffa390c5b5089a 0x138c28147598646)) (q (w 0x12ea3b8c5cd0ecb 0x1dce19181650ee6 0x1b741c683b90ee1 0xe40928253099a) (w 0x59236ec7210b62 0xd1439247718256 0xe40928253052a 0x1dfe10284e08e4b)))) (q (q (q (w 0xcfc3c7478b889a 0x7ac29e84d70b9e 0x1144138878b03da 0x1b7422684e1089e) (w 0x1c9414785bf061a 0x17243bc87210b62 0x1c861c683568dbb 0x51429f87730b99)) (q (w 0x1dba392c4db0b7a 0x5141298295068a 0x1304387476f8072 0x1e661e387738ebe) (w 0x1e642df828f0edd 0x7143b587250b9e 0x11340a284e10dba 0x14d236ec779089e))) (q (q (w 0x16342a9472589de 0x1de6001855f0edf 0x10c421a818d0929 0x86410e817e8f37) (w 0x1dbe3b785768433 0x14f23cec47d0a01 0x16342bb479f899e 0x1dbe3b782ba8f43)) (q (w 0x10c23d1c4bd0851 0x122c21947a58916 0x1ea60d781e08f4f 0x86e10d822102fd) (w 0x9123d5c1330855 0x1eb608581050422 0x5922acc55b0ab1 0x6fc0bf455b8266))))) (q (q (q (q (w 0x1ec611787a88f5f 0x136a3d9c4f109ad 0x13dc0bf47b5889a 0x1ee605283628f6f) (w 0x14023ddc4870a01 0x26c06947bd88fe 0x1f0619483fc8f7f 0x154e2aa85530005)) (q (w 0x34a2aac04f02cd 0x9409f47c38092 0x1f1e02782a28f8b 0x4940ab87af03e9) (w 0x1f260dc81da8f5f 0x13c3e5c3230549 0x1de63bc816a8f9b 0x5aa3e7c3230539))) (q (q (w 0x89c29e455f8abe 0x1f4e25e84268fa3 0x14f22bbc5770575 0x14fc35147d5877e) (w 0x3941c547d78d42 0x4323ecc4f507ce 0x13cc26b8215041e 0x1fe03f81c2841f)) (q (w 0x1f6e19183290b3d 0x1b123eec1ff0f91 0x123421947df83fe 0x1f8e26085228fc3) (w 0x153e2a8854f0005 0x1eda2a8c0a506c1 0x138c3ea47b788f6 0xb323eac50307f2)))) (q (q (q (w 0x26c06747e581ca 0x1fa627785368fcf 0x18c23f5c1af03c9 0xf1c0a286190f62) (w 0x70c0be82cc8fdb 0x14241da83a509ae 0x1dc00a802306ae 0x94c147834506d6)) (q (w 0x1fbe2278039024a 0x19a23f6c3bf0fda 0x51412985550eaa 0x1d56227844d0072) (w 0x113427081f10ec6 0x1fce2aa86688fe3 0xefc1e387f10fd9 0x3c403c80e68fdb))) (q (q (w 0xcfc085810d041e 0xc4416282710f1e 0x94c1ac8295061a 0xc343c88744841f) (w 0x113c01c820f0fe2 0x7c436e87b50fda 0x83e22684e103da 0x13c428487050599)) (q (w 0xc5c15c47ed89ae 0x135c23d87ec8fe3 0xa143aa878f067e 0x13840f5820f0512) (w 0x113c226827104a6 0x83e3c586dd0f6a 0x1a2414487910cf1 0x7923aac2710f72))))))) (q (q (q (q (q (q (w 0xefc3f78689014a 0x51432081af0eaa 0x1ed4107853f0c52 0x843bb47558dba) (w 0xd243a580150fae 0xa1427081eb0fda 0x1ae43aa85550cf2 0x494129820f0c52)) (q (w 0x113c2268039028a 0x1ed429f84fd0dba 0x94c01c8788841f 0x1382107c20f0eab) (w 0x131c0f2478983fe 0x9b421a47ed86c2 0x1fd602780d28fdf 0x1d5a3fbc2410a79))) (q (q (w 0x1d5e01c812504a6 0x7223fcc39907fd 0x13d426b87fb835a 0x2943f647fd868e) (w 0x1e2e3aa878a8fdb 0x51414285550ced 0x1dda3ffc20f0dba 0xa543a586a10f06)) (q (w 0x113401c82530ffe 0x3523ffc20f089e 0xa2433b8801809e 0x1ffe36e820f0ffe) (w 0xa2414788010e89 0xe0c1f847458dba 0xd5a1f8c30d0a52 0x138c266825f0ec2)))) (q (q (q (w 0xb3427a85489007 0xfcc12982951006 0x432401c47b0072 0x94c011801500f2) (w 0x1d841ab8039024a 0x133427081f103da 0xc441f983f109c6 0x1e2c3ff87451006)) (q (w 0x15221f8c44d041e 0x11441f883f30fee 0x200e3c5830d041e 0x20161a481c109ad) (w 0x185a403c3c707f1 0x1b740a288030aaa 0x200e3da82850eaa 0x1d62404c3bf07f1))) (q (q (w 0x1d1414a480b8732 0x1d1601c880304a6 0xfe41e387d50c51 0x188c3ab85d30732) (w 0x200c3aa84510c32 0x13843c581ed0512 0x1b2a406c44d0e8a 0x1adc30686650ede)) (q (w 0xae412f82cd0ffa 0xde416b8317078a 0xffc1fc803d013e 0x35406780eb01de) (w 0x94c1cc87530ea2 0x1b741448755089e 0x203422687451006 0x3be3a585de81d7))))) (q (q (q (q (w 0x201400a80210eee 0x4943ab80eb07e2 0x136c3c5844f04a6 0x11343a280391006) (w 0x1f5435c40eb901a 0x24c2f242d78f1e 0x5419f82d70732 0x11ec341880509ae)) (q (w 0x94c138812501d6 0xa2401c8451089e 0x13843c581ed03d6 0x189a075c44d0e8a) (w 0x83c3aa80eb0ffe 0x1340b340eb8eb6 0x83e10084e083db 0x1e408242d7889a))) (q (q (w 0xfc623f84fe86f3 0x160615d86ef0b01 0x13dc0ae82390a79 0x138211cc12502ee) (w 0x7fc26e44f78406 0x41c18887e48c1b 0x1b2e12986d90216 0x19e236ec3db0821)) (q (w 0x4fa377c1450aaa 0x10c421a801d091e 0x1d1619882610572 0x1bbc3a282650f35) (w 0x4940a2855b0d46 0x71435c844f089a 0x1ed407586970a8a 0x1d161ed87628ddf)))) (q (q (q (w 0x10d43a9c2e90865 0x6bc0e3812b0eaf 0x1d6e27082010c82 0x12543cd87c50865) (w 0x156c351875b0edf 0x1384100815d02da 0x1ae401c8125028a 0x1bbc2e781c50a8a)) (q (w 0x3ac34b844f089a 0x1d5431446ef8f6a 0x11f425a46ef8dde 0xb8c02c82b88eb7) (w 0x98421a8431027e 0x1e2c3b382948f17 0x156c345876f057a 0x94c09281450c36))) (q (q (w 0x66c27b86910072 0x49416b815d02da 0x1144227844d0072 0x1bbc2a180eb0a7e) (w 0x155433542d78f6a 0xb5c2e08145050a 0x3ac3da86ef0a86 0x10c413082948edf)) (q (w 0x13d4166848f06d6 0x8e429e817f099a 0x113401c8253024a 0x150c3488451089e) (w 0x1dbc07587b50dde 0x7415c423982ae 0x10c4171848f027e 0xf9c1668261086a)))))) (q (q (q (q (q (w 0xe41298125052a 0x1dbc348844f089a 0x186c2ad868b0472 0x1ed43778543028a) (w 0x135a228c09b01d6 0x11441b384e103d6 0x113c22682390a52 0x186c2ad868b0136)) (q (w 0x1ed43778543028a 0x8e6377824101d6 0x26c11c81ff0e11 0x33c2e042398dde) (w 0x1ed4377854305ae 0x1dfa11cc23901d6 0xb5c2268367838a 0x1d5430d42398472))) (q (q (w 0x1ed437785430472 0x2cc0fa423981d6 0x131421442d78402 0x130c21f444f8396) (w 0x147a294c36108a3 0x107c22b46ef8932 0xf5c1b4470988ba 0x1dbe01087dc8eab)) (q (w 0x1dfe1a583d106d1 0x1e2e060834d06d9 0x197a3dac34506d9 0xf8429c47c58182) (w 0x1f9620e84408fab 0x76a3fec46309c1 0x1ffe0b881bb0282 0x200e01b803903ed)))) (q (q (q (w 0x110a406c30f0961 0x94c391480f8986 0x204620f84548e47 0x582409c46109c1) (w 0x135439b81f50336 0x205e0a68444902b 0xb406f48198932 0x207624c87e49037)) (q (w 0x106240fc4bd087d 0x208e1d788218662 0x1b62412c4e50a3d 0x105a36cc6150c46) (w 0xec420c482787b6 0xdb422681f69053 0x20ae00d80de889b 0xd82416c45d09c1))) (q (q (w 0xeac28b482f901e 0x20ce01784569063 0xa9a41ac4991049 0x1564001483784b2) (w 0x20e61e8836e8ab3 0x7da41dc3d906dd 0x8fc395483d82b6 0x20fe0bb82248e57)) (q (w 0x8fc29b819f03e5 0x66c0fb484189de 0x1492362c1b90d8a 0x126425c48438932) (w 0xada423c327108b 0xf641b54849851a 0x51411381f89097 0x213e24c84b4909b))))) (q (q (q (q (w 0x7ca428c40701bd 0xc9c25d4853844e 0x9dc20e844290ab 0x6e4420821890af) (w 0x216e01a81f290b3 0x143a42ec3270b25 0x1e842b3485f885a 0x2cc37c47a18576)) (q (w 0x132c21b48618372 0x5fc11d853890c7 0x4940af47b78f6e 0x70e09381c282bf) (w 0xa6227dc47b09f5 0x11dc257429984a6 0xa5e1298296895f 0xa52210c2570841))) (q (q (w 0x944137429584a6 0x576092815c84df 0x12c20b0c12502c1 0x11d424944b188ee) (w 0x125623a84948927 0x4fa0a0c1230281 0x48c0a1413f8246 0x1fe10a807e8287)) (q (w 0x203210ac1fd10c1 0x11b4244480d88ee 0x976124825c8913 0xa0213fc24b04fd) (w 0x92412d42818496 0x129623784a484b7 0x137a386c0c50e19 0x44c36548618a8a)))) (q (q (q (w 0x1ffe0bd87fe8d97 0xa17ec3cd05f9 0x15740b540038aae 0x155e2b982ba82d7) (w 0xaea2aec5750575 0x15ec15d45738af2 0xaee2be82ba8aeb 0x5aa2abc58f0aad)) (q (w 0x16442ae416b8b22 0x159e2c685668abb 0x15ca2b7c58d0add 0x160c2b445738b12) (w 0xe2c180028ad3 0x522bac5830ae9 0xb0c00a45798cb6 0x95612a80148587))) (q (q (w 0x52128c2510029 0x91c00a457b8cb2 0x94e1298014848f 0x5212bc2570029) (w 0xb2400a42bf857e 0x15f632880148593 0x522c1c6450029 0x199c00a45898cc6)) (q (w 0x163e32480148b1b 0x522c8c62d0029 0x16ec00a462d8caa 0x191632680148b77) (w 0x5230ac6150029 0x176400a459d8b3a 0x4e00982cc802b 0xb322ecc5f30599)))))))) (q (q (q (q (q (q (q (w 0x3c16640098012 0xb3630285d8801f 0x10822bcc6050af1 0x49c03f44218252) (w 0x15ee301857a80ff 0x95a123c5f1048d 0x17fc2be42578252 0x160e2fb85828afb)) (q (w 0x16322c4c60b0b11 0x17ec2c7458d8c1e 0x16462f785908b1f 0x16ea2ecc6010c59) (w 0x17f432245bb8b66 0x18562f686148be7 0x522cac5950b39 0x1ebc0fc40158ba2))) (q (q (w 0x113e099844e8b3b 0x17460998703038d 0x18b60d981b10ef1 0x19160e681c90262) (w 0x2400780130cbd 0x1e8c3de46498d62 0x1946099864d88fe 0x195605b80ad0cbd)) (q (w 0x19661e983dd001d 0x124c32dc18f0a25 0x199e23f88548cc7 0x1c0e30b82770c3d) (w 0x143a3d1c4990c3d 0xd5c17486638cc6 0x1b8442ac4ef0f5f 0x26c1b648658756)))) (q (q (q (w 0xa243e6867490cf 0x840ed486984e2 0x1ffe3ff81bb10d7 0x155c09a856504b5) (w 0xc8c18d8429084e 0x12ec25e84e7072a 0x155e23f87bd0a0a 0x1de2436c18d0925)) (q (w 0x14e23bcc149029e 0x6340a0486f89de 0x144c26781db0042 0x2742a948718a2e) (w 0x12640a6844090e7 0x4bc2b04875883a 0x8d40ef823302ca 0x1cd61e1873483bf))) (q (q (w 0x21de18d831f0575 0x12ec1e484810575 0x77c39a887707fa 0xfc04e85590006) (w 0x77e06a80cf0086 0xdb243cc4810965 0x5343f2487b899a 0xffc38a84ba90fb)) (q (w 0x125c1df85348e2b 0x11b423784b490ff 0x48408f81649103 0x15d42c28488823f) (w 0x10c01f85588243 0x6d404e81e28913 0x52c0a385630ab2 0x5a40b38135025e))))) (q (q (q (q (w 0x2740db81e28b0b 0x220c24485849107 0x16161e183f88913 0xffc25d838d0e5d) (w 0x221601e81688e5f 0x942443c4f30a25 0xe442c2488980ce 0x22361f683689117)) (q (w 0x91a447c14d0885 0xac2448c087012e 0x25c1284893850e 0xdb41ab80c5017e) (w 0x1aa41fc8289071a 0x120c25a84990a3a 0x182411a82330ac6 0x8d61a286af0c0e))) (q (q (w 0x181c445848910ed 0x21dc11a865d0d5e 0x19d432e86af1116 0x21a41b442358646) (w 0x1aa41a283fd077e 0x8d611a84b90932 0x2542f3451d8d3e 0x147635e851d0c0f)) (q (w 0x1b22445c2ed0a25 0xed438248958506 0x1e404b8300912f 0xe941f1838b06d2) (w 0x182444a88970c92 0x1c5244cc4ef068a 0x13bc44c86750646 0x25c12b451d8a3a)))) (q (q (q (w 0x21a43c5836d0192 0x21a61a286b10842 0x1e2c1b680c90cbd 0x13c404b86490506) (w 0x19d444b886909ae 0x18f40dc83450646 0xf94324451d8a3a 0x152c397486987d6)) (q (w 0x147634283f30a3a 0x2264397c8010ce9 0x10fa28ec6850a3a 0x227620e889b8932) (w 0x227e13882890d52 0xa9c0b484250975 0x228602784258646 0xdb406480970cbd))) (q (q (w 0x227c11a863d0f16 0x19d41a288990d7a 0x1a142f3869f1142 0x79210fc51d043e) (w 0x3c2c642358296 0x21ca28ec6b90012 0x314385478b8142 0x21ce23f84268e17)) (q (w 0x924127864f0cc2 0x227e27287bc9133 0xdba394c0c50e51 0x13a428148a387d6) (w 0x181e1cc8606914b 0x1a7a3e2c0c90f89 0x181c10f86bb0e9a 0xdb210fc21f0d76)))))) (q (q (q (q (q (w 0xa241b44607818e 0x22a6120886e914f 0x10a2455c0c70ec5 0xb4412d447188e2) (w 0x22be1f686be915b 0x7ea458c41d084d 0x11bc28f48b3818e 0x125c43e48b588e6)) (q (w 0x22e602782a4916f 0xf241fe82fb0a3d 0x11c623684709177 0x9423e9c7d30a01) (w 0x3c2be48bd804a 0x5a245fc0090026 0x1bf2460c1350086 0xfb445548c3868a))) (q (q (w 0x231604b85889157 0xdba45ec1231179 0x1482463c271077e 0x4c12948c989da) (w 0x23362b785769197 0x4c004800f0b1d 0x1f141b548cf8d06 0xa2c064836c91a3)) (q (w 0x9c41a2837091a7 0x235e266835691ab 0x229a46cc3b50c91 0xa0c1b448a7868a) (w 0x23762b8827e91b7 0x83627d820d0ffd 0x7fc3e4876f0281 0x237e12c82a28283)))) (q (q (q (w 0xfe2470c38d07f1 0x2413748e38732 0xf241e1857491cb 0xf241e1857691cf) (w 0x1ae4009851c8787 0x23a620e888e8a3b 0x324475c0970b05 0xd14043836b11db)) (q (w 0x23c629f870691df 0x23be02788ef0c5d 0x23ce1a287bf06d5 0x59c0a287bf03ed) (w 0x23de0dc81ff11eb 0x23bc47948f98c5e 0x119c476844c91df 0x6e41a284e1010e))) (q (q (w 0x23b6027862f03fe 0xefc476879111f1 0x23aa476c21f11de 0x13c1b4836b006e) (w 0x1d22475c345010e 0x190c33885f503be 0x354475804f0cda 0x23ae23f84ba8beb)) (q (w 0xc8c477c3bf07f9 0x17d62fa88ec91e7 0x1ae2476c30f0a79 0x76a47cc47b0a6a) (w 0x23e247dc1270246 0xa4c1b648f988ee 0x5247fc0c511fb 0x232a00ac095012e))))) (q (q (q (q (w 0x12e2465c2830516 0x155c2be490190ee 0x2fc123857b0b12 0x1fc2481c763012e) (w 0x121c28247f184b2 0x241e1cc8504920b 0x14fc481490988fe 0xa0c1f583689217)) (q (w 0x21c3948590921b 0xada487c345012e 0x21c00a491180a6 0x1b5e11786d6802b) (w 0xefc04d80bf0b1a 0x1622489c36906da 0x25c043858d0ea2 0x24561a28729002a))) (q (q (w 0x94c09387b30599 0x225c043891784ae 0x24343948913122a 0x572489c345012e) (w 0x246622b8453033e 0x246e15b87270679 0x246e48d8307056d 0x242a210c4790841)) (q (w 0x243c489872907da 0x17d40ff890b868a 0x21c1294913843e 0x31c1b68741123b) (w 0xd14489890b0e52 0x244e2fa821f012e 0x59a48fc14d03cd 0x7744854921829a)))) (q (q (q (w 0x242e2fa821f1226 0x137c27781d109ad 0x244e26d84610842 0x1c361f6870d1205) (w 0x240e04b828b1239 0x1c361a289130e19 0x23c2489c1a1095d 0xccc158488b9116)) (q (w 0x1c32131c05704c6 0x1c362fa821f1216 0x17d248ec4e50da1 0x243a48ac70d122a) (w 0x87c48584df03fe 0x2fc48b490b8bea 0x243444b876306d2 0x219a487c3450e52))) (q (q (w 0x147416686d71206 0x243448783bf07ca 0x242c1a28897012e 0x17d62fa870d122a) (w 0x502386c34d04a9 0x19a20a0c1ff10b2 0x17d4433c67d1142 0x1a0432385569217)) (q (w 0x243e2fa867d0d0e 0x1f7248ac54909bd 0x21640a08511031a 0x5060ff853f09de) (w 0x248e0fb81450fc9 0x12643f381ff0372 0x242c33e84610cfe 0x1a0c2fd81410d12))))))) (q (q (q (q (q (q (w 0x243c27085f5043e 0x87c2fa863103fe 0x243c379821e924b 0x249c0ef8688924f) (w 0x19f434086470bf2 0x23720efc9250bea 0x59c01f84430912 0x125c24d87e9044e)) (q (w 0x53420e853f10fa 0x122443a86888913 0x243c0ef84610cfe 0x87c485829b124a) (w 0x19f434086470bf2 0xc2425841df8bea 0xd144818368843f 0x17e6174826e8913))) (q (q (w 0x78246ec02904fd 0x792481c22d02a2 0xc3c5890b82a6 0x190a3c5c5610abe) (w 0x243e1258249053a 0xda2492c2df0c91 0x8e422a492787c6 0x24a628c84530473)) (q (w 0x112c495c30f052d 0x1dc0048252925b 0xdc1ab83a9073e 0x14ac10984fa925f) (w 0xf7c19584168427 0x24c62a184de8a57 0x12d2499c30d0531 0x24b429a493588fe)))) (q (q (q (w 0x24e605a86fe926f 0xdaa419c02d1065 0x1cdc1b6493b8176 0x15412a493d8176) (w 0x250619483fe927f 0xdb41b5830d052d 0x37a4a2c34d1287 0x251e02881150162)) (q (w 0x9d624d8275087d 0x1152407c80f0d81 0xb5a075c45301d6 0x107c2184949847a) (w 0x56c384494b88ba 0x6e442d87de929b 0x14fc42c851290b7 0xd40b0494f89de))) (q (q (w 0x117420f80ea92a3 0x9cc17e830292a7 0x10744394273893e 0xc0e14482ae85fb) (w 0xd5a439c34506ad 0x3243da495584ca 0x51406181f692af 0x256e20e842892b3)) (q (w 0x25761c783c107f1 0xd5a4afc41f09ad 0x9342a849618046 0x92c3e749638496) (w 0x6bc26447cf8492 0x1326272824f049a 0x190a4b2c1170825 0x464208496784ca))))) (q (q (q (q (w 0x129c142845292d3 0x1b8e1a286e292d7 0x25b60098009048d 0x4fa4b7c30b0215) (w 0x92c4474971831a 0xf8429d4973849e 0x934125878e92eb 0x25e63d5861292ef)) (q (w 0xdb24bdc46309b5 0x21ba4bec36b061a 0x25dc332497f8a7e 0x260e23084da9303) (w 0x184a4c2c9770c95 0x261e31587431122 0x1c9a4c4c9730ca5 0x14e24c5c28908c2))) (q (q (w 0x1c3a10bc2170422 0xd1449c498d89ca 0x26464168898931f 0x198427286d10ca6) (w 0x26561c687689327 0x136a4cbc22f0a41 0x117444c499988ba 0xd924cec4db1337)) (q (w 0x26343304365814a 0x9341258364933f 0x26861ed864686cb 0x136a4d1c3bf06ca) (w 0x46420b49a58a86 0x26a61a28368934f 0x26ae1b4803706d5 0x26ac1ed87cf0c95)))) (q (q (q (w 0x261c1a287290c86 0x26be1a289aa935b 0x226e29f889b0cc9 0x226a4d8c22f0da1) (w 0x18aa44dc24f0496 0xd2c00749b392e6 0x1c9c1b6836f060e 0x26d60168035056e)) (q (w 0x26721b8c0c506e1 0x39c08984130766 0x85e2a182170016 0xe0429c80fb0825) (w 0x261c2a182170712 0x92421340fb87c2 0xa8a10bc47f049e 0x123c09f499d807a))) (q (q (w 0x9ac2188435136f 0x1fc26b8387001e 0x149c4b185b909ee 0x226420f8953094e) (w 0x261c002862b0cae 0x3ec32589ad0c8e 0x85c327407f8a7e 0x198403f845d042f)) (q (w 0x1f3c321407f8a7e 0x136a3e7c461070f 0x3ec32587cf00fe 0x3ee10f82b680ff) (w 0x1c24419845302b2 0x11841468899083e 0x80c3e385b892c7 0x26444dcc2490496)))))) (q (q (q (q (q (w 0x132430989630c86 0x25dc32585450cc2 0x1eac32749918cca 0x93c12484db08ba) (w 0x26ee26f89b90c26 0x190a4dec1130825 0x1fc4c889831376 0x26b432389870c56)) (q (w 0x261e27289b080ff 0x103a4c8c4990cc9 0xf7c20749ad877e 0x14d448985389377) (w 0x92c24c8446937f 0x2262223c14d049e 0x262431549c188c6 0x10c203fc07f1313))) (q (q (w 0xf1c4c649c384ca 0x271e1a28896938b 0x39a4e4c4430ca5 0xad21c4c4f30712) (w 0x13344d544f3851a 0x27361ed870a9397 0x19724e7c3310821 0x3c4b6407f80fe)) (q (w 0x64424a496d8cae 0x27461ef84108323 0x274e1e883d712d9 0x275618383090a75) (w 0x94a4ebc3d512d9 0xd143aa49d99356 0x2776266850e93b7 0x277e16f82e306ae)))) (q (q (q (w 0x277c4b683470e71 0x184c10189928e73 0x1994330822f0992 0xea420785430a8a) (w 0x278608b84189327 0x19944c983bf133d 0x27842a282031262 0x132433049938752)) (q (w 0x13262a185450cca 0xea44c9861313c2 0x103c4d1862a9327 0x264c2dc84c90752) (w 0x16e24cfc62b0cba 0xefc4d0899306ca 0xec4089841086cb 0x22464d788909343))) (q (q (w 0x79c44880a50c8d 0x107c22e8455028a 0x1ef432984970c9e 0x8bc27286d10a42) (w 0x150c2a286650cc2 0x184c1b289930b72 0x2246315865d133e 0xd9444883a9081d)) (q (w 0x190a1b2c65d0c56 0x25cc32984611372 0x194c22e864f12f2 0x18ac127824912e6) (w 0x224632e84df0cba 0x6bc4b9c22f03c5 0x224644884da92f3 0xf844d349938cba))))) (q (q (q (q (w 0x268e19384b8933f 0x259a4f1c91d0cc1 0x195c20f879b1372 0x194c4cd84e11132) (w 0x1324309822f13c6 0x18ac1b285430cca 0xd9632e89930a8a 0xa7a4b3c39f0715)) (q (w 0xc5c02782490496 0xd2c4d5429f86ca 0x184c26489649327 0x1974315839f0122) (w 0x259604182468993 0x190c14f84c90b71 0x258c1548918853f 0x111c44c86530f36))) (q (q (w 0x270426d85430cca 0x19743158657053e 0xa8214fc4fd06ca 0x190c2cd82a9809a) (w 0x111e4b6832b065e 0xc5c124824b053e 0x92c223429f86ca 0x259a223c3170492)) (q (w 0x1fc14f84cb09a2 0x1ce214fc365088e 0x1fc1d58447058a 0xa7c330854506ca) (w 0xc1c4eb407f8cba 0x277a03fc36500fe 0x92c154429f85c2 0xcc432183170492)))) (q (q (q (w 0xd9403f83350b36 0xaa610184de80ff 0x26121b2c89b0ca5 0x20cc123444780fe) (w 0xd5c15c802100fa 0x252c3cd82ed05c6 0x107c32b82650eee 0x111c332853f1132)) (q (w 0x27044d986531122 0x111c33288910a7e 0x1326191890e888f 0xe1e03f83870c95) (w 0x1dc1234447888e 0xe341b589ab12c2 0xd141fe8759077e 0x192c22386470c86))) (q (q (w 0xe341ff473980fe 0x994487c3571137 0x191c03f864b068a 0x264a4b1c739088e) (w 0x2144b6824707c6 0xd5c4b085d704be 0x2254282838d0732 0x11fc27e8549068a)) (q (w 0x192c44889630c9e 0x1ce4223864700fe 0x246420f85f48e73 0x16c02985b9040a) (w 0x13844c48289056e 0xc8c2cd86431382 0x13f439c83170652 0x111c323807f0c96))))))))) (q (q (q (q (q (q (q (q (w 0xefc04d86d680ff 0x19941a288a70dfa 0x191c31588910a7e 0x111e03f8661088e) (w 0xa2448c89b508ad 0x111c1b245f588c2 0xe1c03f86611122 0xd96047896480ff)) (q (w 0x1e621c3c0b50ec5 0x1fc32e4447829a 0x18ae13282ae80ff 0x21ca39cc29706d1) (w 0xd2c1b5479984ca 0x258e05d87629123 0x10c24b2c1c103ed 0x259e268843512e2))) (q (q (w 0x1fc4b6c2010cb9 0x2dc02a80de92e3 0x25c4270865c930b 0x1cdc0a2844292e3) (w 0x1fc05b824f0496 0x1326264864a9313 0xa824cdc6430816 0xf4028859b064e)) (q (w 0x924125899b01be 0xd5c03f80b70c86 0x20c04782471312 0x20b4231865309be) (w 0x7ea150c65d12e2 0x25b415049718482 0xc5c20a42a180fe 0x266e29f84de9313)))) (q (q (q (w 0x92c44e49b39132 0xa844d986650c9e 0x26cc3e786529367 0x1fc4b6865d09c2) (w 0x218415088988f9f 0x1fc10087cf0c96 0x1f3e01c83648543 0x1b824d9c3ab06ad)) (q (w 0x19724dac3ab0a82 0xbc49e42a18542 0x92c4ce493d805a 0x45c325499d8492) (w 0x37c126824b0f1e 0x192a4cec643133a 0xdac1df89d311c6 0xd4c2eb899d0c8e))) (q (q (w 0xa84132826b0116 0x13224cec07f12da 0x190c4ce86651262 0x25b432e82a104ca) (w 0xdac32344c980fe 0x85e264821692db 0xff41df83c712d9 0x91c4a3859b0652)) (q (w 0xa8401184d50382 0x266c33288610c96 0x85c330807f0402 0xd143e7836c8543) (w 0x218432589770c8e 0x85c330899b0cca 0x85e03f865d0402 0x80410b82a103ed))))) (q (q (q (q (w 0xd9210bc07f0cba 0x85e03f8217016e 0x4fa150c463041d 0x1fdc33243658316) (w 0xefc03f84e30a36 0x1e7c4b844c9892e 0x110c21f8145092e 0x166e02b82b08a37)) (q (w 0x1c323cfc6db03c9 0x1c361b7836b0526 0x1f3e16e83750575 0x16ea012c025027d) (w 0x1724004800f0026 0xde603b837892db 0x1f52108c21101cd 0x3a4cec4cd0a82))) (q (q (w 0x1fa24dcc32b0662 0x1b6c0f149c18e56 0x82c0bf46db814a 0x63e289850f031e) (w 0x7224e9c0b303f1 0xd2c493462d8c5a 0x8461088104924f 0x1c124ebc48f086d)) (q (w 0x277e26887058752 0x158400180a90469 0x68c18a84ae846b 0x279623f842893c7) (w 0x3524f3c1ff09bd 0x2ec1b649e98092 0x20460ab881093d7 0xd7a4f6c0bb1185)))) (q (q (q (w 0xeac28747018e02 0x1f8609d87e093df 0x12e24f8c4d10eed 0xc3c14a49f38646) (w 0x27de171843093eb 0x136a4fcc20110c1 0x9dc3dc49fb8a8a 0x9044bf49fd878e)) (q (w 0xc1c20c49ff877e 0xbdc25f878e9403 0xed428742f79176 0x85e10b85b88f1f) (w 0x216a0c8c2f10321 0x11b43e745b983fe 0x216e00589448f9f 0x2192445c4ef1115))) (q (q (w 0x11b409048658a82 0x22ee0ff894e8243 0x6aa139c3cd04e5 0x222a0d4c1a902da) (w 0xc6413941ab8a7e 0x1eae20e87aa84e7 0x222e2bb856704b5 0xd824a2c2e90a2d)) (q (w 0x9dc4a7c343013e 0x281613b843e9407 0x2940684a07883a 0x22fe34e88be81a3) (w 0xd7a504c4ef09ad 0x2bc2c64a0b813e 0x9dc1b04a0d8172 0x43408780e686c3)))))) (q (q (q (q (q (w 0x6dc0f240e78216 0x6542524a0f814e 0xfbc1f386489423 0x285629384d69427) (w 0x104a50bc4a90a79 0x14fc3924a019402 0x6560ca84b89433 0x286e01a803906dd)) (q (w 0x2876015802f06dd 0x10a416d84830e3d 0x1dfa50fc11f0856 0x99c2cd477f8512) (w 0x13ac1e5851e8b37 0x288e08c81049443 0x1c7a2b8c5710501 0x289608f83cb079a))) (q (q (w 0xfe2513c5411151 0x1912514c3fd05a6 0x47c3bc4645823e 0x153e08f854e8ef3) (w 0x154a2acc11f0ab1 0x47c0014553823e 0x158608f85608007 0x157a2b1c11f0ac5)) (q (w 0x47c0b5455f823e 0x1c7e08f871e82d7 0x18b23c5c11f0f15 0x47c11a462d823e) (w 0x8d62b9857e823f 0x116213cc2790885 0x7c6461828903e2 0x204a2b9c1330cf9)))) (q (q (q (w 0x14920f8c46103e2 0xf1c292457f879a 0x2400785f29457 0xaea516c6910026) (w 0x13142204a2f8ab2 0xdaa519c1e51463 0x251251ac34d0182 0x133c287494585ce)) (q (w 0x217642e85bc946f 0x130427281c90c51 0x5dc1114a398a06 0xf042bb4a3b82da) (w 0x6c1584a3d878a 0x2940f14a3f84ce 0x11ec2884a41835e 0x4cc0b4451188ea))) (q (q (w 0x115401c84529487 0xa02522c47908ee 0xdc2140c5770ade 0x1dc06f43718526) (w 0x29260a687a8948f 0x270e23c84751385 0x10ca525c4991269 0x1554095867308c6)) (q (w 0x293623c847502ca 0x1ce64d783450e71 0x1c7a46ac8d50889 0x12642224a4f890e) (w 0x11ec23a89ee94a3 0x294e0b081f293df 0x25460f9895103e9 0x295631d80c703f1))))) (q (q (q (q (w 0x294e2dc81b914a5 0x188a52bc0a50f3d 0x15642b84a5983be 0x296e0268a428ae3) (w 0x9621980250861 0x297623c847502e6 0x94a40dc0351035 0x1b5a011c02300f2)) (q (w 0x1a0a52fc3c7014a 0xd144d94a61870e 0xeac1a2896094c7 0x299e39b836a94cb) (w 0x2260ed80890449 0xada534c14d0ab5 0x6cc3bc4a6b80b6 0x4cc34e4a6d8362))) (q (q (w 0x9dc4074a6f838e 0x9f4054882e901f 0x29c61f08534905f 0x2956113822f14a9) (w 0x5a24f7c54513dd 0x158c2c54a73809e 0x29d601c82968b17 0x137a53bc49d0e3d)) (q (w 0x11d42194a798402 0x29140ae4a7b88f2 0x11e40bc847708aa 0x2974328869c948b) (w 0x2940ef4a7d8c46 0x11dc23d8a7094ff 0x188c534869c94e3 0x804101863b14ba)))) (q (q (q (w 0x1a4407586a709c2 0x11e423b84db0a8a 0xf1c11785249503 0x188c3a5869c9507) (w 0x19cc0ff89c39386 0x126454187930c76 0x11e423b80eb0d4e 0x1514348853f0d72)) (q (w 0x77a542c4e109b6 0x151434881cf14f6 0xd1426b8a810b92 0x11e423d8a850d06) (w 0x270e4e184db09c2 0xefc53dc7910ce5 0x2a1434189c30e72 0x136c2a2869101d6))) (q (q (w 0x270e163847908ee 0x1ad4270820314f9 0x11ac2ab4a7d9386 0x150c3488a818cae) (w 0x2a164e186b509b6 0x2932543c6510c45 0x17240ff863b029a 0x24a435384e114fa)) (q (w 0x2a1434e847908ee 0x2936542869d14ba 0x7fc5228a4b0d4d 0x1ae427089c30d6a) (w 0x270c35a8a87149a 0x8bc48e86a694fb 0x1ad40ff863b148a 0x293435c84e11386))))))) (q (q (q (q (q (q (w 0x270e53e869d14ba 0x29164b0826f06ad 0x1792526c3bf0e71 0xef22f2c3990116) (w 0x295252ec3570116 0x29f63f28525028a 0x137c29f8a810d69 0x2a064e184630d3a)) (q (w 0x294c0d687750c45 0x149431d822712a2 0x118c34e81791506 0x270c23086a70932) (w 0x1a0c54086b9078e 0x1a743288a5894a7 0x2a0e1df852494b3 0x5140638a5514ce))) (q (q (w 0x188c534855b0c76 0x2a161ac869d03be 0x1ae424c8a7d0d39 0x118c23086a71502) (w 0x39a53eca531386 0x20ac122811500de 0xdac1a68255102a 0x29f41df80b50e16)) (q (w 0x1ae424c8a850b92 0x5e43028a531502 0x118c16582c702fa 0x1be4e184610d4e) (w 0x2862165c22713a5 0x10f44f9460591de 0x117435385551172 0x181435a88eb0d3a)))) (q (q (q (w 0x19cc19189c308ee 0x1e4c0ef443d80de 0x5a421181330c46 0x10da40ac673009e) (w 0x4ac40a869d106e 0x13c21e86b902d2 0x19cc191847908ea 0x11dc302443d80de)) (q (w 0x11e603786730646 0x11e435a85e507fd 0x172403786730646 0xf1c5304479887a) (w 0x10f42e483fd077e 0x19cc19184790d72 0x12644f9406f80de 0x120c240871e887b))) (q (q (w 0x1bc498869088f3 0x1ae444f86b48bcb 0x1bc34885e510c2 0x20d435a46058d3a) (w 0x1a4449886b910c2 0x181422e86a700de 0x150c4df48159386 0x1bc34882c708f6)) (q (w 0x89c3df81f8906f 0x18ec43086b5123a 0x9dc5288145029a 0x19cc027806f0d22) (w 0x1a9c41b86b908c6 0x20541df860508ba 0x286c0b047bf9386 0x1ad448e8a5513a7))))) (q (q (q (q (w 0x5e43df868310c2 0x1ae4353806f0d22 0x270c302845d106e 0x29c23dfc815077e) (w 0xecc28748378a86 0x15e250dc47508f6 0x16a44a3816112ca 0x45c059882b108e)) (q (w 0x5e413b88190c76 0x293440a41798d4e 0x181422e8463058e 0x5e433942c79386) (w 0x1a0c4e1845d08c6 0x1a443df85c9058e 0x18142f286b900de 0x5e641b869080df))) (q (q (w 0x143c1c6880911f1 0x1bc26c847b08ea 0xb1e35c81791386 0x1b6c2bcc1ff0c75) (w 0x1a7452c86510c46 0xb1c35a88f9077e 0x136435c8537044e 0x1bc23b847b1386)) (q (w 0xb1c2318a7a858f 0x1bc26c88f9077e 0x5e635c81791386 0x2924353845d14dd) (w 0x18ec31182c7835e 0x5e42e482010406 0x11ec35c8537044e 0x270c03784d908ee)))) (q (q (q (w 0x7fc3a5862282f3 0x118435388750c76 0xe340bc87590ce6 0x136423d84750a1e) (w 0x1a4223bc9c300de 0x18ea23bc47713de 0x286c11181ff1242 0x19cc02787590d22)) (q (w 0x1a7422e84630d4e 0x1444287838d08ee 0x11d40be847b02e6 0x17244e1806f09b2) (w 0x11743de869c82e7 0x5cc35a84e51386 0x15e4311417d82f2 0x5e4037865110ea))) (q (q (w 0x5f435381730d6a 0x12e418c87ce88eb 0x121c2b186ef0ed2 0x139432b846b0a02) (w 0x2474118822b0932 0x11d434e84630ce6 0x1ad40be86a71386 0xb1a0b9c17902e6)) (q (w 0x80c31d8623045e 0x1bc0bc81730402 0x4cc4f2406f9386 0x8409f4173883a) (w 0x5f61e387b882f3 0x147a163c1b1038d 0x1b7218cc3c90946 0x8ac464446b875a)))))) (q (q (q (q (q (w 0xa9e02782a688eb 0x52e2af814b0aa5 0xfe41fe838f10ed 0x27c051855888ef) (w 0x128e274850088f7 0x1582288c0c70e89 0x1ac228fc2310456 0x207c368406f80de)) (q (w 0x16a625e84408af3 0x154a2e4c4990dde 0x54c41745e58152 0x15d4097856082a7) (w 0xbfc17c84b88c0b 0xbfe1f08a2685f3 0x210a311c54110dd 0x115a31dc5c9109a))) (q (q (w 0x4b40e6465782b6 0x1a0e25085248ce7 0x13fa348c0670075 0xb6c25d469d8982) (w 0x10dc00f836485b7 0x21dc16d82ba803f 0x49c09281f285b7 0x1a9e246813e86cb)) (q (w 0x16720bfc06f02fd 0x1bc10d459d80de 0x1ac6037879a8437 0x1caa35ac06f0d95) (w 0x1bc10c46b980de 0x1b2e03787b68433 0x2236ec06f10b1 0x1bc007400980de)))) (q (q (q (w 0x4e0378012801f 0x239232cc06f0cb1 0x1bc497472b80de 0x50603781408f37) (w 0x232a3dbc06f1175 0x1bc0c747b980de 0x17d603785f4831f 0x26e23dfc06f1381)) (q (w 0x2430a406f80de 0x205611685608f9f 0x206600480130b21 0x24417c0130b11) (w 0x20de198832b00de 0x2136198832b0a39 0x24009800f0bb1 0x4c00787ce90b3))) (q (q (w 0x22ee121817e8f9f 0x2c403682110215 0x24007882e80db 0x20be4f1810a8423) (w 0x232619583310599 0x39a465c243142d 0x5fa472c4af058a 0x144a47cc23d046e)) (q (w 0x8b43d4492f8432 0x20624b2c4a51422 0x127425c4819801e 0x270603b86149373) (w 0x270e05e80c30be5 0x1b424f2c4a10a41 0x6340bf49ef897a 0x285e169829c9423))))) (q (q (q (q (w 0x197a50dc3d512d9 0x1152513c0c3017a 0x27e42c44a4d901a 0x422528c0b7015a) (w 0x14fc3784a5393c6 0x2ac058865e8de3 0x6740cd810a94ab 0xcbc19a864894b3)) (q (w 0x29be05280ce94c3 0x1052538c3df0c91 0xf84331850f05c6 0x207a20ac4ef0a82) (w 0x2ac2c8481f8932 0xaec0a985588157 0xba424a41538d86 0x29ee21a86c38866))) (q (q (w 0x198c28782e313c1 0x6ac24988f094fb 0xf1413d83629503 0x293e2428a4e950b) (w 0xbee25d82fb0969 0x14f2543c04b01a5 0xecc4de44ad895a 0x2a2e0dd817e9513)) (q (w 0x1f3a546c287001d 0xa62547c3a1075e 0x2a4615a82b9060a 0x2272549c49708b1) (w 0x11ec15d4a9584ee 0x42c4f1853c952f 0x2ae05880aa9533 0x162254dc80304a5)))) (q (q (q (w 0x14a254ec0bd0186 0x35254fc49904ee 0x8f40fd404b8096 0x26f61f089bc9543) (w 0x28ba551c24105ad 0x116a517c27d04f6 0x9c45494aa589a6 0x205611488149527)) (q (w 0x2a9e25482430fd1 0x1af2554c48d0e0d 0x2aae1df83c71152 0x144a556c80d12a5) (w 0xc543d6421b8436 0x1c22557c4ab0626 0x67c0d081a3070a 0x26c31d41a38962))) (q (q (w 0x260c3174ab186be 0x118c31a4ab38c6e 0x1343e54ab58c5e 0x2ade189886e809b) (w 0x68a55cc4ef0a6e 0x27d448c41a3955e 0x9c40a2870893eb 0x2af633986449577)) (q (w 0x10d20c4c189027d 0x115a353c4310d4e 0x293422b4abf806a 0x2b0e03580709583) (w 0x4c004800f0b05 0x1e9613087a4958b 0x4fa563c7e30395 0x60c2194ac9800a)))))))) (q (q (q (q (q (q (q (w 0x5145494183804a 0x22ee11d88ba9527 0x1fa2565c32d00e1 0xefc4544acd895e) (w 0x26ee19589ba959f 0x1d40388199034d 0x12c40308ac28333 0x69e088821f02fe)) (q (w 0x37a2cec8f90b39 0x2b461008ac38166 0xeee24583bb0a1d 0x2b4e1f383ef1589) (w 0x1712122c1710489 0x2b5624b849912a6 0x482322c2310c89 0xfc06942d585aa))) (q (q (w 0x104c41186d895af 0x198a295c52b151e 0x2ae45664a8f85c6 0x82e1058222959b) (w 0x12e2547ca8f0a1d 0x55c55042d585aa 0x114c0ad82949543 0x1b6256cc4b108aa)) (q (w 0x151420c8417075e 0x12a44084adb822e 0x29de24d8a7695bb 0x904059882f0fed) (w 0x2b7e3f181c8905f 0x2aa570c4a70da5 0x44c23540ab8166 0x15c6125857088d7)))) (q (q (q (w 0x1b2140c24b0501 0x129c557406d8016 0x293e2368a4e955f 0x28ba23cc46d08f1) (w 0x11bc53b4a2f8496 0xb6e12482da94ef 0x1b2238c471143d 0x220416d406d858a)) (q (w 0x287e2a2898285b7 0x2692571c04f01a1 0x1a8a572c5cf0df6 0x1152573c67908c6) (w 0x1ec404d81450346 0x68e20f851912f2 0x2a2450088231435 0x7ea411c3b30226))) (q (q (w 0xf545384a1b899e 0x39e12180e694e3 0x76c38387ff1421 0x1c1e0fe88410dba) (w 0x1c1a252c58b0949 0x564384458b8372 0x90c2564707851a 0x1ac56544ad87de)) (q (w 0x117425389288fff 0x16a43684841883e 0xe841ea84128b53 0x274619589d09423) (w 0x1632544c4d303e9 0x221c0bf4acb8186 0x132c28948878432 0x2bae04d897895d3))))) (q (q (q (q (w 0x1892576c4db0ce9 0x2bbe26d869f0e96 0x1a8a578c87707f9 0x6cc0e54af38e96) (w 0xc339851e8397 0xfc1e381cb158e 0x27c0674ac78086 0x2bde28f8ade95eb)) (q (w 0x10c563812d0006 0x3541e38af5007e 0x1d2c327869b158f 0xddc1ae4af995e6) (w 0x2be629f8af886ef 0x2be457dc74b0d3d 0x21dc2b8837695f3 0x23041fe847b0636))) (q (q (w 0x2bd406783f90146 0x184c29f8629078e 0x2be431286210c3a 0xdde577829b0876) (w 0x1d2c2b8c8010cd9 0x2be6400861695df 0x1a2a1bbc37715de 0x1a4a57ec69f143e)) (q (w 0x1d2c57e4aff85fe 0x19ac2a28aec95fb 0x1cbc580c80115db 0x27ec30d4b0395fa) (w 0xdde1bb8b030c4a 0x2c0e57d846115dd 0x2c0c312846115f1 0x104c14f86d89607)))) (q (q (q (w 0xdde58183768db3 0x16d2581c4f10cc5 0x1a9a1bbc3770ef6 0x2c1613287770042) (w 0x1552583c45d083e 0x1e9a55dc7cd1576 0x22a40e68ad30256 0x19c456386790a7e)) (q (w 0x2c1c55d862f0c86 0x237a3d3c45d083e 0x2c1c58048a984e2 0x1e9e1bb845d0f4e) (w 0x237e20f845f1609 0x1cba580c32f0821 0x1e9e1bb87a711be 0x27ec30b8abb0c35))) (q (q (w 0x1e9c312845d160a 0x12e23d3c377083e 0x2c1e1918abb892e 0x16f42e08b0992a6) (w 0x172c22e8b0513f6 0xdde1bb841f0f4e 0xa3406180530d21 0x843f7469182b6)) (q (w 0x13bc32d86e08f4f 0x49c09281f68cb7 0xbde17b83fc8dc3 0x2c2e1d283b512d9) (w 0x1cea2cec6e10b39 0x1ac085473b828a 0x1dda586c3df00d7 0x10da587c41f08be)))))) (q (q (q (q (q (w 0x262588c48b04d6 0x13c41a3880512c2 0x23661d288d89627 0x28da58ac3e70f9d) (w 0x2c5e26784d50f5e 0x7ea58cc2df04dd 0x72258dc6b9037e 0x2a4c3804b1d8362)) (q (w 0x197a0bec17d0f3e 0x29bc1bb4a93810a 0x2c8612f8a70963f 0x5f61e380a502f9) (w 0x19aa591c8130cd5 0x2c7c2e54b259306 0x7741028860964f 0x2cae14684589653))) (q (q (w 0x6bc2928ad50f01 0x17041e385b5045e 0x2c7c1bb8b271652 0x129c585818e8f03) (w 0xefc4bf8a190486 0x2b5629f84ef0b66 0x16f210dc3b90435 0x2b5429f89830f22)) (q (w 0x2ca42e087810b9e 0xdde58f8b2706ee 0x9423c0c4d503f5 0x9ac166800f0026) (w 0x9341ae4b0b84da 0x28c56b424d8496 0x2c7e052897895af 0x1fc0d7812d023d)))) (q (q (q (w 0xd6c1fe411f83ba 0x2c9e19187f50f9a 0x129c594c3ef1431 0x2cbe24b87f6965b) (w 0xe94598c3b50f9d 0xd061a0835e9667 0xd7e1918ad507f9 0x1916339864515bd)) (q (w 0x135c4d9841f04dd 0x29841c481e9068e 0x1044511810b066a 0x251c32f80670756) (w 0x45c03684110676 0x19541d5808b077e 0x191404780830cbe 0x107c0e6812b1622))) (q (q (w 0x197c013874b0d3e 0x32c10b86af0d7a 0xe26041808f0536 0xe2433a88df15f9) (w 0xea1c4c3770d26 0xc56148845b062a 0x1c21c4c3890c49 0x1d0c31e464580ce)) (q (w 0xe2631283890cab 0x237e16f8309001d 0x1334530c26f1365 0x117420c8a7d053e) (w 0x151450f808f01b6 0x29f643089fb0756 0x2cc442c88501bd 0x1174345813315ab))))) (q (q (q (q (w 0x68a57ec20f0402 0x6bc3ba868b08ba 0x68e1ac8afd0c66 0x117457ec74b0d15) (w 0x125c4d14b35841e 0x117458284550cd6 0x168c3ba868b083e 0x6bc3d88145022a)) (q (w 0x1a5c0d18b350c66 0xddc1c48a7d0c36 0xe260d787748347 0xe9459ac34706ad) (w 0x2ce605287c2966f 0xb3459dc34709ad 0x2a0259ec1270252 0x9040e14a818416))) (q (q (w 0x2404c423b8476 0x63a59fc48b0026 0xd5a5a0c4ef0486 0x2d0e28789610bf2) (w 0x170a5a2c8570cf1 0x18d433686a313fa 0x794263836093fb 0x89c0f34361829a)) (q (w 0x10da263c14d12fe 0x53442b4b4782f2 0xe941da8a2c90af 0xeac4b08a609693) (w 0x2d2e0a687ec94c3 0x1fb60a682770fd9 0x2625a6c32b081d 0x1fb433a4b4f80ee)))) (q (q (q (w 0x2d4e198840e96a3 0x2d56154874b0c35 0x2a9c4434b578d16 0x1a34521861b110f) (w 0x170402780a506c2 0x196c34585fd16ae 0x186c0278a4286c3 0x18cc53c87b70b82)) (q (w 0xd8634585fd06c2 0x1ede26d8b2d08cd 0x26ca553c4cd14c1 0x144c2fc8b2d899a) (w 0x75404b85f99062 0x2a9a5acc3ab16af 0x2d6e1d58a8f053e 0x217e278885f166d))) (q (q (w 0x20c4289842d1659 0x27744d9442d8756 0x27761d58b0b167e 0x3c596c2cd04a9) (w 0x21404984cd0776 0x277658589dd1366 0x2b3259fc42d13f5 0x196c07b820b1476)) (q (w 0x105a5aec3ab0e22 0xe5c1ff4b5f87ba 0xae218ec31d16c3 0x12fc5584b6380b6) (w 0x12fc3604ab18dde 0x235c28944bf8dde 0x23ee47d85ec91af 0x2d825b2c2870569))))))) (q (q (q (q (q (q (w 0x6c43ba4b61863e 0x2da6021847a96cf 0x1bb25b5c04301a9 0x11e25b6c49b04f6) (w 0x12ec2ad819516ce 0x2dbe22f82b8832b 0x14722a7c54f0ac9 0x282228ec333065a)) (q (w 0xe4443b45658372 0x28825b8c3fd07f2 0x29c2f24b738932 0xa7400b825c8bcb) (w 0x2f4565429d854a 0x2dd600c84269597 0xce417182df0861 0x2dde00482548673))) (q (q (w 0x16dc2e288570b85 0x9dc3e34b798b7a 0x2dee04789668f8f 0x2445478b5d0831) (w 0x2d761d584ef0a82 0x26762a08b411339 0xaba3ecc3470fb1 0x173a5bec2b9005e)) (q (w 0x30c0fd4b7f8e36 0xc2f2890a9703 0x157e11488150abe 0xd8a2f2c0970b75) (w 0x282a485c0a304fa 0x27bc50243438686 0x12c455249ef8932 0x2a960ad8b809417)))) (q (q (q (w 0x1aa25c1c4470c51 0x2e1633a869f10ae 0x19e45c3c22f1491 0x2e125c4c66f0c2e) (w 0x215c3514b8b89b6 0x111c2ad868a971b 0x1ab25c6c14d171a 0x2e343468b8f8f26)) (q (w 0x187c5c1861a971b 0x2e1429f8b89171a 0xf040ca4b839716 0x6561918791078a) (w 0x1a7c33a80cb042e 0x19025c5c6930c4a 0x1bcc319862f0f26 0x119c5c18b8b041e))) (q (q (w 0x2e2e3f686169707 0x1cb25c6c61f0b6a 0x2e140ee820508ce 0x2d144fe4b859706) (w 0x111e0ee814d088e 0x111c3568b1f0b89 0x1a343f685c0888f 0x2e0c5c28b89088e)) (q (w 0x1e42223cb83171a 0x1e424fec63d1556 0x27f43968205159e 0x27f62238b8308ce) (w 0x27f4567c8010b81 0x2c9c3ca49fd9706 0x2d1654a86968f2b 0x1e543468b858d16))))) (q (q (q (q (w 0x172a3cacb8313fa 0x2e0c59387978f2e 0x14fc5a249fd8f2a 0x27f4346868b0d26) (w 0x2bbc2de47958f2a 0x18a23cac7951706 0xc8c3c983fd13fe 0x189430d86170c22)) (q (w 0x2782223c4470f2a 0x1af23cac3ab16b6 0x27f634f89e1952a 0x27fe5ae87950a8a) (w 0x119c4ff89fb0b95 0x290c34f49ff888e 0x27f254ac4db009e 0x119c54a85450a82))) (q (q (w 0x27ea4fec44713fe 0x27f435489ff88ce 0x27fc33a49fd888e 0x18924fec44713fa) (w 0x111e22389fd13fe 0x18f24fec9e70c65 0x1af42c589ff90ae 0x162e34f86090f26)) (q (w 0x2d2c1fe8aab0c79 0x1a4c191858b0b96 0xaa45bc458b84ee 0x2a5623384470c1a) (w 0x2a545a587cd0c65 0x111c233858b0c1a 0x22e42e5458b84ee 0x152c19189ff042a)))) (q (q (q (w 0x9dc22386930d3e 0x1e5c2e042158b16 0x27fe13b87cc8f2f 0x14fc27b8797170a) (w 0x111c2c58467042a 0x18340688636842b 0xaa42e2804f08ce 0x162e10a86a9088e)) (q (w 0x1a342c5853f171d 0x1e7a10ac2150d52 0x297c33c84c7077e 0x1834317814d014a) (w 0x111c15485bd08ce 0x854337866b0cea 0x18bc0ff8ab08b17 0xf1c27b85bd14be))) (q (q (w 0x162c29f867908ce 0x85433a866f0cd6 0x4644c44215888e 0x211c1df85ab1172) (w 0x18f417f86bd097e 0x9dc04885cb16a2 0x8541d586750d52 0x2d6443042ff888e)) (q (w 0xbfe10a844705fe 0x19d434f89e10d51 0x85417f85450a82 0xbfe477886e842b) (w 0x182417f889b1681 0x111c3c986bc888f 0x111e33a86930646 0xefc46582190e29)))))) (q (q (q (q (q (w 0x13bc191860907fa 0x152a2c5c6930d7a 0x6522c5c58b0a32 0x8542c586250cba) (w 0x111c33a869f0d26 0x162e21286a2888f 0x13c57184250c69 0x10942ff81408f2f)) (q (w 0x109602787970b16 0xddc212835f0b9d 0x109632d888686bf 0x1c9411383bf0db5) (w 0xed456284a71572 0x5043178425074a 0xd7c2fb85bd0cf2 0xd7e10a8377088e))) (q (q (w 0x111c1af8acf1649 0x1edc5a4435f842a 0x111c10a8b2506c2 0xbfe19182fe86c3) (w 0xbfc336874b0c2d 0xaa432d808b1502 0x2b1217fc361088e 0x1edc45f87cf032a)) (q (w 0x85c15483a5076a 0x111c1b082ff0196 0x1a8c1c4864085ff 0x29e417f862906c3) (w 0xbfe223835f0552 0x1dd40d787931565 0xd7c3c9861686bf 0xd7c3c8866c86bf)))) (q (q (q (w 0x10ec1bb8a79078e 0xd7e17f8215088e 0x10962de8a5f0c5d 0x109236dc7930b79) (w 0x137c0ff84258f26 0x111c17f835f0552 0x13c06889fc85ff 0x2d5459283770b82)) (q (w 0x85422382ff0d16 0x85404881a285ff 0xd7e22382ff0a7e 0x18ca3cbc1b911e9) (w 0x17040278ae311ee 0x854335835f06ee 0x10942c5435f888e 0x109433c85cf009e))) (q (q (w 0xd0c2ac8b70884b 0xf1c47a8043007e 0x190c2ed85bd0cf2 0x13c47a403f8ce2) (w 0x173a3cfc6db0b17 0x7fc01f879f0b16 0xddc04a84250372 0x18a201fc53f042a)) (q (w 0x13f43c987d7032a 0x24406582170a7e 0x111c17f835f007e 0xb5c11387e2832b) (w 0x1dd40d681af0c5e 0x19b430b8679078e 0xd7c01f8091032a 0xfe22382ff0a7e))))) (q (q (q (q (w 0x21845ac8a7d06ed 0x65601f82150a8a 0x289c550831515b1 0x2ba4419820702b6) (w 0x7540e8865f0e22 0xeac1ac8087012e 0x251424942ff86ee 0x11a417f803e862b)) (q (w 0x18f217fc195042a 0x34c04d80a50b3a 0x13c17f8871043a 0xeac10a83770b96) (w 0x1e540ca8675007e 0x34431e40d3807e 0x19d440085ca85ff 0x68c048819506bf))) (q (q (w 0xfc1f980d30a82 0x8cc291403f842a 0x14bc26e40d389da 0x260a10ac6cf03f2) (w 0x7c645381f10a5a 0x212a119ca7503f1 0x10bc4364425818e 0x1b743ee88f10356)) (q (w 0x11b428044478c1a 0x89c541446988e6 0x1402239c1f914ce 0x13b60da8493949e) (w 0x293c43b82f907f5 0x188406582170ac6 0x148c11686cc8a47 0x141445284c109ce)))) (q (q (q (w 0x1dac1cc89050a06 0x2962291c2030196 0xe40f3815d0136 0x107c2298455028a) (w 0x1ef41df84970c3a 0x247430f898d0a42 0x45c31484e5045e 0x1dac291861b0a86)) (q (w 0x136406585d30c4e 0x52a291c2030402 0x1d0c291414b828e 0x183609581c68b17) (w 0x1b361ea839f0821 0x2c02367cb7b06ad 0x25bc20846dd87be 0x1e4444471187be))) (q (q (w 0x1044083810b0676 0x9943888b0b07aa 0x91203cc26d04d6 0x140423e802502da) (w 0x89c48e8637083e 0x194431a864109ca 0x45c03c86ce848b 0x1e413680aa80f3)) (q (w 0x18d42f789950d9e 0x1904122863f0ca2 0x162c31f86330a86 0x148c101820109b2) (w 0x114c01c815c80f3 0xb1419d415d88aa 0x255454742458582 0xd1c1d084f1048a)))))))))) (q (q (q (q (q (w 0xe842098119081e 0x49c09484d68743 0x17be01c81fa8b17 0x27623cac8610b95) (w 0x27741eb89a9146a 0x10823cfc34514ca 0xda426b84498892 0x10cc0c580248f6f)) (q (w 0x1f8e1eb88da8317 0x1492436c3d10741 0x1f621e4c3c9093e 0x30412843a7874e) (w 0xf6431147d98192 0x1454277854a8c47 0x117422945178a2e 0xea41ab454b883e))) (q (q (w 0x9541b4486f9616 0xc7c43c487184a6 0x221e22e843490f3 0x222627484e7149d) (w 0x14a6294887f06c5 0x4ac260879d0871 0x115a3cec1cd0392 0x17ec14481250252)) (q (w 0x10cc130849490ff 0x182c32885ff086a 0x4a4091816f0de6 0x49c0b78088914b) (w 0x1852044c17b0246 0x29242ec48b98ca2 0x236e1138a489197 0x29ea452c4631149)))) (q (q (q (w 0x13f432885ff08ba 0x23d6094812302de 0x442c882010e81 0x164405d800d000e) (w 0x1d0600680070022 0x23de4c388f50c01 0x23dc2f682030111 0x1d04371860f09fa)) (q (w 0x2441c486148113 0x4400680070e82 0x494556870891ef 0x1c00888cb02ea) (w 0x2416307822f001a 0x17f42a289991195 0x8bc47b85ff120a 0x1d0404886150c1e))) (q (q (w 0x182c008800d000e 0x1b82044c6e30112 0x442c882010156 0x1d7a055c00d000e) (w 0x2e1c05546e1829a 0x1c00680910c2a 0x203a055c6090022 0x292430a4741877e)) (q (w 0x3400380110122 0x232e29f8acc901f 0x111424b87410a75 0xe5427f474184ee) (w 0xf040238a4f02a6 0x130c2fe86c102ce 0x110c2a1849b097a 0x9dc3a08a0f088a))))) (q (w 0x19442ff88a50b06 0x8b411488cb0c16 0x5d40a6880f044e 0x17ec21d86030be2) (w 0x1854055858d0112 0x442d986090122 0x23c00d000e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,12147802140),(15,8707894651363544957069),(17,896324638614970502),(18,8707908163813707776172),(31,139103523373143),(35,89617110327320),(37,4899151889),(38,53331213467665),(53,8191286718314249896081),(54,8191286701821307068551),(55,1013429776953188487),(60,77682782190751096599945312),(63,1491011),(68,136903627399321),(85,89620466360423),(104,47832447000584),(105,69825297080375),(115,5172564160201938812955371760664718),(117,9187550532977523703905),(119,125354794983452),(125,76775608134141813517041800),(143,2150150837085366486082543669100548),(144,307042076661112988414421516332),(159,98967590576260),(160,77078356174455570743861410),(161,125356406513796),(165,262463237744594294381683556356),(174,8781695141208057626798),(175,126456052433063),(176,126455515504774),(181,1769972931565568044),(185,68726389776437),(188,12081004709),(190,70126220505421030774726681),(191,102266259734690),(193,8707908163813707776177),(196,103915929772164),(197,8707908163813707776141),(199,77380587633858430155210914),(200,16913375373),(202,1139547610224853079),(204,7674620241769743351944),(209,9372085527155850346583),(211,628945780137667664568038596744),(212,1450128),(213,1148557009912176828),(225,837769598330101906),(229,3557064723),(239,1026920227353051161),(246,4899258385),(248,9408961000907109638327),(261,860291444757594268),(262,76776087835070967634657461),(263,136904768413849),(264,1135026966690889852),(265,1157563659545428159),(266,5172631013196960839656943551561878),(267,548888),(268,1139514621721690274),(269,9445872513895646904477),(271,139654017458350),(281,569514685130579030131716055190),(282,12876304794493026664514),(284,75264413966151874183225470),(285,1148522920420991122),(290,120410550632592),(291,80273342496835),(294,6308945987),(296,887298196832829572),(297,896305396087570564),(298,950348591616016516),(299,124804368744580),(301,1459208065542299652),(302,1459221259950268420),(305,923348437818286213),(311,1026932878649892996),(313,69824827482185),(314,56631426146377),(316,463924642588180487),(319,12027664488512367419398),(320,262474119257666047147497807878),(330,963883583378350214),(331,1035941177416278150),(332,1035945575865442438),(334,11953940563712092479558),(335,140754468610253),(336,1121522214787014809),(339,43985364615193),(340,140754199945369),(349,15053020595190753755202),(351,923326993851793540),(353,932334193106534532),(355,3959857188),(356,986377388634980484),(357,828762947891437631),(358,119860593524899),(362,307042379224654327991964811308),(363,1121500773102272665),(365,1837521980321546309),(379,572010485298946127),(380,778319),(381,884815),(382,68726389776452),(383,1116992768984686600),(384,7933005284632488460420),(385,8560329699926614810820),(394,77380587575316033448673452),(396,572024229798355023),(398,53331481927709),(412,70126147164370926223081672),(416,51683154124822),(417,51682885181459),(431,16644636824),(432,1144039661892517941),(434,104465954168995),(435,1121523862779134005),(440,1040453574143393927),(443,1139537711398584407),(444,122056529305742),(450,628941247698974383220416757902),(451,14899929241),(452,6778445877),(464,1153060607929073883),(467,17114554525),(477,9445872513899338244253),(481,119688342092277903713206338),(484,69825498570814),(504,68727664844892),(522,9408979013657022922912),(528,15436906723),(530,1148541614467727543),(534,9445872504553489572028),(542,69825901371465),(547,633902378470289132129839653026),(548,128108407316679),(550,576949881706115761722038304918),(551,7248584757),(552,60480052420678),(564,1024107),(565,123709488234653),(568,250093509938992624270833991716),(569,64986552030355444596727918),(570,8523726907),(571,15053106172381042032706),(572,32946955232168386186657838),(573,15089828501747556081668),(580,999917328266600610),(585,37783433273877998686650414),(586,138554371571884),(593,8389492795),(594,311994441502579288907440308268),(598,140204511453359),(599,131407076245678),(600,139654017433774),(607,572013783833829449),(611,77078356174452266839236630),(612,67627414970435),(630,309521885379608565240838905902),(633,8560329692229227577479),(635,136904768397465),(637,1144052860663316666),(648,15101255863),(651,9335169523762027266236),(653,631416522429119541329473060934),(654,9371927889075674161278),(655,1819524075560099884),(657,77682782190751096599945268),(660,77380661420770396583018518),(661,77380587521257993372172340),(677,1121527164602982598),(679,1463706163987136516),(680,391858252256043033),(681,1787965337157812228),(682,4899258393),(683,563008234316374082),(684,1842008532686258180),(685,6778429478),(686,14499618272979467206722),(687,144296839149656701945826493130459018575876),(688,1819512527466643500),(689,1842030525603495980),(690,9408979012556504359093),(691,3252549),(692,3318085),(695,3252551),(696,125357748158489),(697,1026938368556441637),(698,14942340130748496445506),(699,14610298737421724516418),(700,572017632728367166),(701,80273342496875),(702,1026900988382969956),(703,572017631654699070),(704,12950091770787864870978),(705,900800198816596040),(706,69825498677339),(708,1134987379439861884),(709,16778936483),(710,1143994578694602878),(711,963850593599782998),(712,819735405523927094),(714,657604719426961424),(717,936859236700397701),(718,1040432681274671254),(724,572017632728301606),(732,1121500773102297223),(733,684627416702812184),(740,69825901346854),(744,6778552373),(748,1035908187637710950),(754,815235105236762648),(759,7342659925882862485639),(761,1008886589873487968),(762,9187519004480523280566),(764,633901773084934054531068035204),(770,2150185509078721687468452836917285),(771,118211594469559),(774,11073396786),(778,810728206269186100),(785,1148557008301646014),(789,1044961021591625926),(790,32038969428721474761441284),(797,6789226060328819548254),(802,7674566190327542120583),(804,136354073264332),(806,8389435428),(808,8389435445),(810,16644489269),(811,8560329705973257527431),(812,1148541615004549255),(813,1153061709319733421),(815,136349240836228),(817,9445872513899271258316),(819,68726255329297),(825,434221),(833,69825297104943),(840,1040442027123286151),(846,68726725247027),(851,76473118411324069168709764),(856,9298203974172413624516),(858,8301953676907440742550),(860,1148522920622260386),(865,76170886956420411942076580),(866,828762948898250902),(867,69827377741886),(868,1148536116574019782),(869,9445881505701738938530),(870,123709756670112),(871,8560320695475333660825),(872,69827176489022),(873,1153061708313116883),(874,67624126308374),(875,69825297047574),(876,633901772974231066042017513524),(877,7379382246452679598104),(878,1013430876330262673),(879,34088551882774),(880,69825901027378),(881,17114521753),(882,1013428127551529110),(883,981885336094474395),(884,1148557009912430812),(885,8707854093673433104436),(886,60480052568134),(887,69827176489054),(888,1148557009912299708),(889,140204713124072),(890,17114521750),(891,1148519072331514006),(892,1148519072331612310),(893,1049422282772512792),(894,1040449725517078678),(895,123709488251030),(896,572017632124526614),(897,8486403092793753395252),(898,123709152665801),(899,9187519006128850985095),(900,1121523316177813670),(901,122060220735623),(902,8523395679379461947524),(903,69827176415287),(904,8302025738899525206166),(905,10268082204),(906,1139548157295468624),(907,100065826226228),(908,138548733771828),(909,139648245415988),(910,905331839077220404),(911,262470492037476332793191841836),(912,14094467165),(913,109413554995334),(914,1153061709319880926),(915,1044947826982305928),(916,118211594494087),(917,8412697195593711812805),(918,1148557009912398008),(919,16644636697),(920,9408852891972372971662),(921,123709488152726),(922,69825498669118),(923,950360688727212182),(924,1035949974515990728),(925,828762946816860199),(926,140204712927420),(927,1153061707440586905),(929,450613),(930,15101255830),(931,68727664812061),(932,1004420927826411592),(933,827445),(934,8389435484),(935,125357747929141),(936,69827377766429),(937,8560320698774472663204),(938,1013428127752904902),(939,1044961022799618212),(940,6510313545),(941,1941614),(942,125358687567925),(943,69822679760934),(944,14832083066),(945,14899929238),(946,16845348956),(947,1148548761293144217),(948,8523849820),(949,1121498015665127448),(950,9482765988852080984242),(951,1121499673590669445),(952,1351718),(953,69825297047590),(954,6778429490),(955,1044961022799585444),(956,262474420603587145679784525828),(957,125354526547992),(958,101716906410039),(959,1040455223679312073),(960,950363987262095510),(961,1351733),(962,8389361717),(963,68725986730013),(964,136904768413877),(965,144296838723706290810476723457673614475268),(966,77078245444448225459585062),(967,1153060609606910157),(968,6510329929),(969,69825498636361),(970,1139534413132136472),(971,828762948897021960),(972,125908847091913),(973,68009825913684786888851607),(974,1044961020785696821),(975,42540427881791579919345364053066530968),(976,11990861078954968186946),(977,1035926878865449012),(978,9335097462319832735945),(979,127558718603397),(980,34088551882790),(981,56631627382837),(982,76774980719648480066453646),(983,77380587633867778487451858),(984,69822679785510),(985,1139534965237235890),(986,14430027926),(987,75566460935595447331471538),(988,65894390187793823386845316),(989,8389607469),(990,8389607525),(991,77380661434355418943291554),(992,6510329873),(993,1677901841),(994,1117010917370028164),(995,463918595274473497),(996,846777897297813668),(997,53331213467656),(998,53331213467673),(999,981897982156111924),(1000,1148555359906676799),(1001,68726725320772),(1002,1153061709118447806),(1003,9482747975546707083364),(1004,7932987261437885997188),(1005,109960827248721),(1006,1121499673590669476),(1007,1121500773102297238),(1008,9335097462319832539309),(1009,1013428127752904905),(1010,60480052568102),(1011,1237017),(1012,1153061709319880894),(1013,30240126844950),(1014,463918595274367001),(1015,1044961022799282309),(1016,1044945623596015685),(1017,963880277191737369),(1018,4899151894),(1019,1148555359906676919),(1020,68725986951197),(1021,1466421),(1022,136904567234744),(1023,7637857358011517993096),(1024,598041),(1025,896317493198864519),(1026,137454121574547),(1027,69825498677335),(1028,14966071388),(1029,68725986893853),(1030,139654017376430),(1032,8781695141208258961583),(1033,136904701452472),(1034,1819512527802261548),(1035,60480052314167),(1036,981897982156128310),(1037,828754151395762311),(1038,69825901404198),(1039,69827243597894),(1040,9445746396615486808224),(1041,77380587521257991828602904),(1042,69827377872990),(1043,1153045214095081632),(1044,9445746390018416705693),(1045,828750302635278469),(1046,136904701681848),(1047,77078245408419437031456921),(1048,1153060608667295932),(1049,1044962122310688903),(1050,69827377815646),(1051,9298172442926567202940),(1052,1013430327111630998),(1053,1148541614467629206),(1054,8523224525002509566087),(1055,1135011021691650204),(1056,1148554809681158351),(1057,69825901346878),(1058,8523669584),(1059,69825901174801),(1060,8560329696077853819015),(1061,1148541614467727510),(1062,9371959419221405409406),(1063,8523710567),(1064,77681785949476976015360136),(1065,828762948696850495),(1066,77380661434354872207769810),(1067,463926292795433015),(1068,1035947774888738918),(1069,1035946125218201747),(1070,900803498022150168),(1071,9445872504553489531099),(1072,139104932864184),(1073,1130533264211607716),(1074,1148557008503054546),(1075,8412679177889485864985),(1076,136354408882380),(1077,846777897163571333),(1078,1153060607929049303),(1079,8449622215535994978509),(1080,8191322731717166416004),(1081,14765711556),(1082,69825901404215),(1083,15053020599039849799746),(1084,60479918317645),(1085,138003139313814),(1086,60480052568119),(1087,1044962120633180246),(1088,107),(1089,34088551653395),(1090,828750302635278372),(1091,9187519006130528878756),(1092,4612240021110173220910),(1093,262470492037476336092465086468),(1094,140202162667718),(1095,56631426072631),(1096,122060489285782),(1097,7674777890300112208007),(1098,1148536116574019785),(1099,139102315454665),(1100,16913301571),(1101,14831853648),(1102,69825901404230),(1103,8523849829),(1104,55531847360537),(1105,118211393142934),(1107,127008492937417),(1108,109414628007944),(1109,17114521783),(1110,1459210814321369092),(1111,1135029716073300092),(1112,59380540940356),(1113,968378385771675814),(1114,8523702366),(1115,131398552559671),(1116,6641485465757173129317),(1117,140200551743650),(1118,108312969494662),(1119,1026940575633997924),(1120,6778200069),(1121,127008023060630),(1122,1135006621698670716),(1123,118207567093831),(1124,1013429776953188515),(1125,9408979025202230313134),(1126,12064648055249806393410),(1127,981902380337037398),(1128,9150584977888808198276),(1129,968389382095954055),(1130,8191322725117680476198),(1131,1153060607593316540),(1132,139104865722574),(1133,105010273116213),(1134,12027664488512367419431),(1135,1076480171736342663),(1136,14831853662),(1137,68725987065885),(1138,39715351877986009869311786612503494798),(1139,122408425186410819356295234),(1140,56631627399223),(1141,8389435472),(1142,9408965499558397796542),(1143,14966071376),(1144,1148557009912430780),(1145,14966071369),(1146,1121523311748030517),(1148,105015642783906),(1149,103366442377268),(1150,1040449725516660871),(1151,127008023134343),(1152,15053038618386631442498),(1153,56628540227631),(1155,68726725287965),(1156,68726255525917),(1157,463922444504342535),(1158,118211594543305),(1159,115461875048528),(1160,8560226109437932347527),(1161,131407076245695),(1162,1144052860529148088),(1163,626461136084909589234153734276),(1164,8560329705973257519238),(1165,70125962683406745123029128),(1166,69827377815614),(1167,56629010030614),(1168,6912663560),(1169,55617340012327124159225957),(1170,1117012568382750917),(1171,140202431144134),(1172,9408961004756541432034),(1173,1076486768202145926),(1174,1076488417469587590),(1175,77380587633858429484122274),(1176,140204444491960),(1177,1035950524204638342),(1178,8389509221),(1179,633902378359536630985406341254),(1180,123709488251033),(1181,999917328870596761),(1182,7932928714642126086279),(1183,63778253305456582278062212),(1184,6510313489),(1185,8486470663288422318214),(1186,1153060606586691772),(1187,101165338599559),(1188,1121496924476006553),(1189,1121526065091354820),(1190,9187519006128649724039),(1191,47833453633555),(1192,8486358059002946273454),(1193,1121527164602982497),(1194,125908847050953),(1195,118210789040263),(1196,828762948696596519),(1197,59380540940324),(1198,68725987041367),(1199,1126026915805282482),(1200,14765670533),(1201,122060220588185),(1202,110621361574200783258705973),(1203,8560320690527531335812),(1204,1013431976714698897),(1205,9408884439714182586569),(1206,981897982155882520),(1208,1148518522240155798),(1209,69822679760918),(1210,1153061708313141438),(1211,69825498636355),(1212,69822679785494),(1213,140754200338633),(1214,118211594543254),(1215,1148557009912316094),(1216,139644487000131),(1217,140754200355017),(1218,7416419880578728534151),(1219,69827377815607),(1221,9187518998432538239112),(1222,69827377741879),(1223,15101255833),(1224,139645426655299),(1225,122060489285767),(1226,14832099453),(1227,69827176546359),(1228,140754200355045),(1229,140204713124024),(1230,9408979012007419863202),(1231,1153061707440586897),(1232,1013431975909367965),(1233,7382573073),(1234,140204444549345),(1235,1153045214564843665),(1236,14899929286),(1237,122060220809351),(1238,1153045214430625887),(1239,14899929223),(1240,69827176489015),(1241,139103322128580),(1242,140204713017569),(1243,8744788127965018103940),(1244,6912868399),(1245,1153045214430617801),(1246,1153061707440685213),(1247,9445881521098660233422),(1248,810730955048255540),(1249,1008906931979452512),(1250,572025878663061559),(1251,139102650998985),(1252,1035881795063144486),(1253,138003609215111),(1254,123709488177287),(1255,8302034753246612496544),(1256,1013430876330598560),(1257,1035949974515728551),(1258,1153061706366836926),(1259,8449626711987856973988),(1261,123709488226502),(1262,633901773121827541579378098328),(1263,124809670926537),(1265,16040902799),(1266,69827176153135),(1267,140754199961781),(1268,204817),(1269,968389381894627481),(1270,1040449724912951449),(1271,572013783363952702),(1272,1044961021792952484),(1273,7382769737),(1274,591805464999363113124680351878),(1275,8560320698774741164228),(1276,1139547610023387289),(1277,139104932921569),(1279,463924093772177433),(1280,1153045214430617760),(1281,463918595274121235),(1282,495452590436966473),(1283,495452590638293065),(1284,1148557008368713906),(1285,76775312869141393310072998),(1286,9371914347487110922366),(1287,47832447107091),(1288,1153060607929049248),(1289,140204377366732),(1290,9482775003198496850098),(1291,418877101442646084),(1292,1148557009912447198),(1293,1130507972356915350),(1294,122060220211335),(1295,1139547610426384585),(1296,69826371084375),(1297,8302034716959037333646),(1298,2576128491667288936085707345477676),(1299,136351724003460),(1300,6510329933),(1301,572017632325853246),(1302,1008926177124515936),(1303,262474421489161483201370275844),(1304,60480052158502),(1305,495452587550883862),(1306,122060220588179),(1307,1153060608667254963),(1308,139650057347164),(1309,103915929854108),(1310,119687567288493311217205314),(1311,114362699792517),(1312,391847256133115929),(1313,6778429448),(1314,1026941675414061256),(1315,828750302635253896),(1316,56629010030645),(1317,69827377815653),(1318,76775349875234925918404774),(1319,37782953658532082238308398),(1320,75263934130086690006532220),(1321,8818579617206003564698),(1322,136349710737540),(1323,423386197419933721),(1325,55530236583953),(1326,76170591758966841065111705),(1327,572010484828921881),(1328,9335079445721226248392),(1329,139103322169540),(1330,139103322169477),(1332,56631627276341),(1333,8560226109437932413073),(1334,262474420603564631530274086916),(1335,5838921753),(1336,136354543165644),(1337,4899242009),(1338,1035941177416278183),(1339,33551491928950896100589612),(1340,140754199961753),(1343,8412530502474114736151),(1344,631425893781140039931692155036),(1345,122604070223934),(1346,463924093772226582),(1347,40133852315665),(1348,1022421581367271574),(1349,815249950523097250),(1350,981896882443313287),(1352,70126184003803232857030790),(1353,136349979033732),(1355,2150158273491163044391430960373764),(1356,77078245408419437501218966),(1357,60150848751903525773131908),(1358,1135007721545826428),(1359,572013783363952662),(1360,1040432131183337622),(1361,1148554806459515033),(1362,1040435979809603719),(1363,9335183030162929844424),(1364,9445881522747860287661),(1367,8818584112558756855958),(1368,6789226047682825142359),(1370,9187527987482803634230),(1371,9445881522748531531966),(1372,1153061709319626942),(1373,1957968),(1374,477417847942135814),(1375,8560329705973257265287),(1376,9371990951566763212966),(1377,828762947488784520),(1378,981897982156275784),(1379,38387305919405099762229273),(1380,98967590576263),(1381,1144014920800567422),(1382,9445881522747927412910),(1383,123155503644745),(1384,1121496923267866760),(1385,1148540514217820232),(1386,828762947488784420),(1387,5838675975),(1389,76473745582598280105369652),(1390,9408884439714383716527),(1391,69825297104949),(1392,9445881510652762808527),(1393,47833655205913),(1394,75263933990460254728028184),(1395,9372067513853228646472),(1397,83021651173429),(1398,9335174025161019752520),(1400,15053020599040118308930),(1401,139653278580789),(1402,5838675987),(1403,14905541226990418698284),(1404,109963242799129),(1405,16644866101),(1406,125359358738485),(1407,1148557009844887648),(1409,9445872501804106473676),(1410,9335097462319832703156),(1411,16039813193),(1412,1121523316176986185),(1413,125908712800453),(1414,8301967182756507205777),(1415,127008962584740),(1416,1139536614974398628),(1417,626465972304764427015319421080),(1418,9408843893572164288564),(1419,1153060608130384051),(1420,1026935627428962436),(1421,77075920906969478210011286),(1422,483381),(1423,572004985123282969),(1424,1117016417612931269),(1425,9187519003378930417736),(1427,53332153016345),(1428,1148557009912447183),(1429,8781695141206379774087),(1430,65894242622850078675615876),(1431,1148555358832615535),(1432,9335047916675275325492),(1433,1139532215585505332),(1434,14765744324),(1435,16980336836),(1436,47832447000593),(1437,137454121869490),(1438,137452779569315),(1439,9445872513349582594236),(1440,9445881522747256332450),(1441,77380587633862830148174024),(1443,8707894651363544957100),(1444,1139533865859792992),(1445,463918595073040409),(1446,9445746397716005118153),(1447,810733705035440260),(1449,9445746397716005101769),(1451,633901773084934054531068010677),(1452,77380587534781987736199349),(1453,9445872501804441936072),(1455,9445881507353288368288),(1456,6510190621),(1457,8560226109437798195345),(1458,8560221605838170685575),(1459,6778478645),(1460,15089828501747556081673),(1461,204805),(1462,56631627538511),(1463,8523427200731180466312),(1464,15053020599040118112285),(1465,69825901322327),(1466,486444291670188037),(1467,65894242622850079749456006),(1470,1044949476249731207),(1471,139646432870424),(1472,855784546461073543),(1475,69825901027381),(1477,60452932272516588240273433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739508,get4 s2739508 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739508 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16340238aa30b21 0x3430481270156 0x11e2d98011000e 0x260c230853f1581) (w 0x2ae0ba8129024a 0x117438486f31499 0x23d430580ab032a 0x24430a80470c02)) (q (w 0x49430480890bf6 0x442d981750252 0x2682023c00d000e 0xb6450b4089866a) (w 0x54e2c083ce8157 0xf3e20982e10599 0x1412261c4f51679 0xd2c16644ff871a))) (q (q (w 0x16ce14188a28b03 0x20821d8c3b1139d 0x118c3bb46018752 0x4a409187568c13) (w 0x197a360c433092a 0x1d060068011000e 0x116c1478581122d 0x49400680070022)) (q (w 0x9c43e645818252 0x23ec04a82248eaf 0x1dde5938046844b 0x1ddc2c787e70ec5) (w 0x11c19183fd077e 0x1dde0068011000e 0x4411788b30b21 0x4940068007024e)))) (q (q (q (w 0x5bc3604127844e 0x130a360c1290246 0x13ea261c2c50582 0x5ec39c858b058a) (w 0x233413f47cd868a 0x10fa407c6030be2 0x96a410c44111ba 0x118c360425b8ad6)) (q (w 0x180c2f885568ad7 0x22ce09c81cc914b 0x48e09481230c11 0x18263a087770bee) (w 0x183c0ff8a5f0b21 0x4400386f309c2 0x15f2466c741001a 0x1c00886091182))) (q (q (w 0xddc43f4609801a 0x229430548dd88c2 0x17dc3a0856b0afa 0x3400380110eee) (w 0x8bc465860e914b 0x21fa47ac175044e 0x17dc23088dd119a 0x21fe06587410eee)) (q (w 0x17c439a84991201 0x16cc4df48cd8c06 0x183c29f84ef07da 0x2842ac858f119a) (w 0x33c04d809d014a 0x1ddc2fb85f111ea 0x21fc2ec86090e82 0x340038011114a))))) (q (q (q (q (w 0x5d412088ca813b 0x203a050c87f0e82 0x10fc220831f0052 0x126425e8a2b0972) (w 0x183c39a83c90da2 0x21fc2ec87770142 0x4404e8591114a 0x17ea014c00d000e)) (q (w 0x183c30a8127158e 0x89c1b288cb03fe 0x21fc04e85910052 0x340038011114a) (w 0x1d0430185f102ea 0xf4427d4029808e 0xd142c5817b0f9a 0x2864d2880c813b))) (q (q (w 0x49e22e870908aa 0x49422a80a108ad 0xa42fe81750252 0xf2617084128143) (w 0x13d407e83cf104d 0x14ec369853506d6 0x183a1e7c54307b2 0xa42fe83cf113e)) (q (w 0x251407b8418879f 0x298c5ac8b5b0132 0x21842a28581075e 0x24b414783cf0c16) (w 0x28423080470196 0xa42fe81270afa 0x44092812902ea 0x12c2050c00d000e)))) (q (q (q (w 0x10521e7c17513b6 0x20ec16680fd075e 0x21b41e78623094e 0x116c0ba81270a8a) (w 0x24d2166c1250252 0xb3430583af892e 0x49c2be80a108b6 0x17f40ba8129024a)) (q (w 0x3400380110052 0x49c1d7857c8143 0x4a40ba80290bfa 0x340038011024a) (w 0x182c50f8194859b 0x4a40928127059a 0x17ec01485fd02ea 0x5bc11241758142))) (q (q (w 0x103a112c5ed02f6 0x194411284d909fe 0x654186860b08fe 0x118414a83050afa) (w 0x5d422a845b08ba 0x4a409280a10bf6 0x1c00880290bfa 0xf8420740a1801a)) (q (w 0x130c23384ff1192 0x20743078543134a 0x8940ff8591029a 0x2842ec80290bfa) (w 0x108c00680070022 0x22e40e2860b08fe 0x3400380110c16 0x4a61d689bc824b)))))) (q (q (q (q (q (w 0x5342aa41758a86 0x2644f38591044b 0x32c00680070022 0x176402385430252) (w 0x17f42b585830142 0x4409285ff0052 0x104a094c00d000e 0xd9408c84d909fe)) (q (w 0x9cc1df83cb149e 0x8ac11885910b2a 0x261c42384bf044e 0x27430785fb123a) (w 0x15ac36085830252 0x17c430581250bfe 0x2842ec80290bfa 0x27600680070022))) (q (q (w 0x277411180f71401 0x27ec233842d10be 0x4961d5854503fe 0x15145ac81d5167d) (w 0x106407b85f88253 0xb361d58b5b0132 0xa6c09481250409 0x11c065817b02de)) (q (w 0x17f404e88610142 0x1d2c30a40a18052 0x4400680070afa 0x49605085f70246) (w 0xeac418831511ad 0x4a40ea81248253 0x5bc05085f70246 0x17f404e854510c2)))) (q (q (q (w 0xe7c20940298052 0x1c014865e813b 0x1762003c00d0022 0x1cca006c14508b6) (w 0x94c4464011816a 0x181a014c00704aa 0x286003825504a6 0x1dcc42184970019)) (q (w 0x1c12982570a4a 0xefc438400d845e 0xa42c68007001a 0x12c2006c0a10b22) (w 0xa622b8453033e 0x2462050c3d906d1 0x118c358412388c2 0x4a61d68356824b))) (q (q (w 0x15f423f869d0ee9 0xafc12b84fd024a 0x94412a8357071a 0x1db453c416f800e) (w 0x95c0d681af0b22 0x22fc23186a682f7 0xee404c817b0eea 0x95c1ab816f0b12)) (q (w 0xb0c0e2825504a2 0x197c00382c9057e 0xafc16182c9158a 0xe6400a416f800e) (w 0xc6c1e08a96802b 0x1764230845682f7 0xc5612b8145029a 0x10a409781350abd))))) (q (q (q (q (w 0x15ec50781e1045a 0xc5400688cf048e 0x2b140ee81230bb2 0x94c15f82c30592) (w 0x130425e8257000e 0x13f4092857d08fe 0xb24562864904a2 0x95c00382bf0586)) (q (w 0x1924092857d07e2 0x95c1288ac509fa 0x1c16482bf0586 0x135c27183f0848f) (w 0x15f412385910372 0x94412b8649024a 0xb0c1648ac504aa 0x5bc30a8007057e))) (q (q (w 0x954128872109fa 0x1db44f34125800e 0x29bc2c842478372 0xd5c04885bb048e) (w 0x95c09285890c92 0x34467825504a2 0x1c15f82c30592 0x2542092c16f0c2a)) (q (w 0x135c10984fb02ee 0x7fc0dc89e71262 0x95c21d87ed0b22 0x24c410684d682df) (w 0x84e0ff81b9105a 0x17641098ae30b21 0x16ec12b89b302de 0x49412882550122)))) (q (q (q (w 0xafc161800d119e 0xef20b7c0070592 0x117401f8357012a 0xa6c12982571232) (w 0x233c092825104aa 0xafc161816f001a 0x1d62109c0070592 0x11740144015802a)) (q (w 0x1622123c03f0aca 0x95c1098247002a 0x49412a829b04a6 0x5bc516800d119e) (w 0x1c16482bf0586 0x176413b82a4802b 0x5bc5168323002a 0x233c04885bb009e))) (q (q (w 0xb2415f82c3001a 0x164200ac125000e 0x26449882010e86 0x95409480150c2a) (w 0x16320b7c00704a2 0xe342c4816f0ed2 0x95412883571366 0x1c841fb416f800e)) (q (w 0x954128858d078e 0x28b4191800d119e 0xb2415f82c302de 0x16ea109c125000e) (w 0x13f452e8247964e 0x5bc516825504a2 0xafc092800d119e 0xc5600382c90586))))))) (q (q (q (q (q (q (w 0x5dc0e18a79048d 0x135c22e823b1196 0xfc277853f0d4e 0x28b410983150b12) (w 0x94412b801502de 0xb0c00688cf04aa 0xa6c00382c9057e 0x12645024015824a)) (q (w 0x84e00a865e82df 0x1b61ef811700d9 0x26aa11dc3d71355 0x13d459d424787a2) (w 0xc562a083a084af 0xabc1b2c9f70d61 0x2b405b858e879f 0x4c0048014815b))) (q (q (w 0x10641e9833100de 0x562a184131402 0x7da20ac0530c89 0xe541ff442d9596) (w 0x1ab43f6867888b7 0x157e0a681648987 0x19e22b5c1d70c51 0x1ab4409857b8fea)) (q (w 0x160635e80a50abe 0x1384211880115cd 0x5140b2458b83be 0x19043b781b9085a) (w 0x4ac2c585810d7a 0x1c6c0ec856b0b9e 0x1ab20b2c6bd0c52 0x2b9c409847f12b6)))) (q (q (q (w 0x218435f8a730cf2 0x10b623f895a83b3 0x76609581d703b1 0x173c0ec81d709c1) (w 0x18a438d81650d2e 0x259c4aa41658d7a 0x50c23181d984ca 0x5343f541438042)) (q (w 0x160640085ce8ad7 0xf94448458b8cf2 0x7960a681e48b2b 0x5922d9c6510d7d) (w 0xc4c1b441658f06 0xc4c1b745bb88a6 0x2afc48c45d9861e 0x17de14787548be3))) (q (q (w 0x224212ec2d104b9 0x107c44342d187a2 0x180e1f28b0a8bf3 0x152a303c08b0bd5) (w 0xa6211cc41f0472 0x1826002805916de 0x188e4cd89310d29 0x188c34b88610d7d)) (q (w 0x1d8c49e88508d3b 0x49c4f786aa8d4f 0x89c3ba823d0d42 0x7e433b81ad09a6) (w 0x1a7440d898503ee 0x1a9c343871907e6 0x20c2c48a7914a2 0x8f608b8861011e))))) (q (q (q (q (w 0x20b4353ca490d55 0x8bc0d787750d42 0x1a7643083f30d3a 0x218434e823d0c7d) (w 0x20ea11ec8610e32 0x14e429a81ef0896 0x7bc29d469d87b2 0x272c42580a1125a)) (q (w 0x150c4c1869d099a 0x109234ec93107b2 0x7bc3b14425899a 0x150c49884250a72) (w 0xb141de442587b2 0x118c31546c1857a 0x1ee414180088c57 0xc1c17087ce8e33))) (q (q (w 0xe64389471b86f6 0xcbc0f685968e43 0x185c1d4839f0f9e 0xf8439f897b0826) (w 0x53408b89870c52 0x1d064cc861f0e67 0x1d023aac39f0f9d 0x2b6a3a0c4fd0a46)) (q (w 0x45c2a283ab0db2 0x1dac04587408db3 0x1d0636c86270196 0x18a439f83170975) (w 0x1d0430e847f113e 0x1d0626f86d90c4e 0x1db619a832f0f9d 0x187c53c87330c21)))) (q (q (q (w 0x1b6431347339332 0x28c43af46d98e66 0x1dde24c814d0e67 0x18a42a289870c4d) (w 0x24723dcc6d90a86 0x1c0c22281450596 0x24e2222c4990876 0x2ec11381f509aa)) (q (w 0xa842228619123a 0x32c3dc86110ed6 0x151431385430c52 0xefc4c644458db2) (w 0x20b404585228f73 0x1b642a284450c3e 0x148e44f8626888b 0x136c36cc6290a8a))) (q (q (w 0x150c57047cd934a 0x203e44f86288fd7 0x1f3a36ac6d50a01 0x21d43b5483b8752) (w 0x150c36c484b8196 0x11163a084450c3a 0x283c001827d11d1 0x53423f895b026a)) (q (w 0x125c40a87670c32 0x11fc4ad8441025e 0x18840a6841d042e 0x1dac113884b0c52) (w 0x88a09ac2030196 0x5b40bb81ab0116 0x2ae446583e70f9e 0x4d4313853f12fe)))))) (q (q (q (q (q (w 0x212c314843b044e 0xd4426b41358406 0x2a040f0865b035a 0x14fc43e84970fd2) (w 0x212c045862909de 0x189c211843b0842 0x1df409ac135029a 0xfa13ec6271336)) (q (w 0x9f430f86d99306 0x9f6313853f0846 0xf9c1f78b311681 0x27cc24b8a190fd2) (w 0x1bcc30d84630c2e 0x9f430e85ed088a 0x187a3a0c6270a7e 0x1d042da897b1716))) (q (q (w 0x14fc13e861d1332 0xed41ab427d8c4e 0x2ae41f18b0b0f9e 0xd14313853f12fe) (w 0x186c3ab836c8e83 0x16d4102842503de 0x118c30b87410dc6 0x14fc26f84db068a)) (q (w 0x81426f47418c4e 0x1d9e37186270a7e 0x7bc26b844906d9 0x136c277876703d2) (w 0xd14313853f09be 0xed45a141e98e82 0x2ae41f187cf138e 0xd143a081e912fe)))) (q (q (q (w 0x7a6313853f09de 0x14fc28c88550dd5 0x2e0430a44498c4e 0x28ec13e80930c22) (w 0x186423084af033e 0x1354277851303d2 0x1bcc3f484490692 0x189c29f8ab91666)) (q (w 0x189c0f48619032a 0x112613e8610832b 0x4d426380a50b69 0x90430841358c4e) (w 0x129c30f8135095f 0x18740f486190626 0x189c599899b032a 0x4d63138b331652))) (q (q (w 0x4d432d86b90891 0x189c29f85ed032a 0x186209ac1e90c32 0x2ae20cac1e904fa) (w 0x7a629f8b330482 0x1ae44bf8ab91629 0x7a4375865b0916 0x17b409a81950c22)) (q (w 0x4d6313853f0a32 0x15741e184eb0ddd 0x5820cac56d0ade 0x26451d81fb000a) (w 0xd2446b810101fe 0x1f3c382825f16a6 0x26ec58b81131626 0x189c2a283ab0a56))))) (q (q (q (q (w 0x172207fc4210c2e 0x89c58b81fb028a 0xefc080c8e10a4a 0x18641e3810083d3) (w 0x18a431381e90ec6 0x166c2cb4101826a 0xff43e08271062e 0x186409283c706c6)) (q (w 0x26c06380c3017a 0x15c54841258c2e 0x1bba0f4c00504ce 0x444589427d89c6) (w 0xe1412f8b330f9e 0x19c15b82b9050e 0x165c0f4861500a6 0x186c1fe87c1062e))) (q (q (w 0xf9438c836c83d3 0xd8e1a289c70ec6 0x89c13e880503d1 0xd8c30c83c70a4a) (w 0x186c092810109b2 0x189c2f6842101fe 0x18a43d182050c2e 0x2a4207fc61f026a)) (q (w 0x35404c803d0016 0xee41b184390042 0x186c1ab81250a16 0x2c1426d89fb09a2) (w 0x17b407f846304ca 0x185c09a86290c4e 0xd8a07fc2050b6a 0xddc30c8101818e)))) (q (q (q (w 0x185c10285ed01fe 0xe1c30c40ff8c4e 0x8bc42183bf078e 0x18a430f84450c36) (w 0x3fc065876b026a 0x109c06e87f083d3 0x187420d84790976 0x254c075873501a6)) (q (w 0x149424b84a1093e 0x1dac1178613078e 0x18a4222861b0196 0x37630b8461026a) (w 0x37430c80d71185 0x35e30b80ff03d2 0x172206ec22f1085 0x4940fc40ff878e))) (q (q (w 0x3fc0a28843044e 0x204c30f80dd0c22 0x4d431483c70c2e 0x189c06b88610c36) (w 0x4962f6810081ff 0x1874092887d0c21 0x1e8c07f86190ffa 0x189c06b88130c3e)) (q (w 0x35e30b81350c52 0x35c09a87930c51 0x31405f887081ff 0x9c415240c58e1a) (w 0xc8c477834506d2 0x186406b8125809e 0x1404c41e981fe 0x7a405a85b484fb)))))))) (q (q (q (q (q (q (q (w 0x13821b1c0ff0c32 0x2c2c30e84671096 0x1854149861f07ca 0x2ccc1ab89610106) (w 0xd8c3b1836d12fa 0x18a406b829b068a 0x189c0f485b5026a 0x81207fc0ff0c32)) (q (w 0x2d3a0f4c0b5018e 0x29943a282cd010a 0x189c14d82cd8a8a 0x108c07f861b088a) (w 0x26b425f436381ae 0xd8c30c83ab16b6 0xa6c09a86290846 0x186c313854501ae))) (q (q (w 0x211c2cb436381fe 0xefc1d0840f0eda 0x18a430c83ab097e 0x189c2a280d7026a) (w 0x81209ac0ff0c36 0x4d4430886d0f3e 0x15142f683630c3a 0x3fc30d84450c4e)) (q (w 0x18644cc82cc826b 0x151409a861f06ee 0xa6c07f861b088a 0x140206bc62701ae) (w 0x1a7431480ff89ca 0xa6c2228467040a 0x136c06b861d08fe 0xc5c4d38596826b)))) (q (q (q (w 0x1e8c25c89a307b6 0x266410284250c52 0x1f3a09ac445026a 0xd8e1a287050fc6) (w 0x35a1c2c6170efe 0xf0e30f8387906a 0xc440fd83b114e9 0xdbc08584d50d6a)) (q (w 0x8bc30880c706d6 0x35c48e8113044e 0xe4c3b443b18c3e 0x12d417c848502a6) (w 0x188430983b10ba6 0x1e8c1ac80d707e6 0x24b405041538786 0x2861ec84cd1396))) (q (q (w 0x20820a5c1b50295 0x21bc3e74195832a 0xdac1c184d68763 0xd141c1c07700f6) (w 0x2702212c41f0787 0xe7c168824712c2 0xec61a285f70762 0x11264938993052d)) (q (w 0x10602280410aa5 0x14f2022c0b51121 0x1b4c36444c794a6 0x26641f8861c8a57) (w 0x165c30b88470c3e 0xe343e7876d0656 0x35c272840905c2 0x18722b7c39f0c4a))))) (q (q (q (q (w 0x35c1c6897b0e9a 0x186a2cdc6250812 0x29425746b5873e 0x27542cb8617150e) (w 0x1ad43e7876d0656 0x11142da840905c2 0x189430d856f0c52 0xc24182852a895f)) (q (w 0xa6c49689a48d6b 0x1bac2cd86168dd7 0xdfc4c989270a6a 0x12bc30c86b50f9e) (w 0x186c204856f0c52 0xdfe31282e10e36 0xdfe1bf83171135 0xa72257c31707fd))) (q (q (w 0xf4439c45678ace 0x12642bc456f858a 0x166e06b86248af3 0xaba375c37f0f31) (w 0x1c6e4e382650e32 0x24fa3a0c337133d 0x13f42cd474580b2 0x1db602886448ecf)) (q (w 0x1df60e080c103ed 0x18423bfc6e30c51 0x13f42a48a79131a 0x111405a8763077e) (w 0x189406b877f0a32 0xd8c1e881528c23 0x137c09a86171306 0x1e8c376861c86c7)))) (q (q (q (w 0x1bb64c184630c3e 0x136c37687f50c2d 0x26a413886110b6a 0x185a376c7630136) (w 0xe1c30f84610f22 0xd8c30d86ed077e 0xf6c2a4436389b6 0x35c28c84fd06c6)) (q (w 0x9bc03b82be870f 0x1d5215fc34512c2 0x1d8c3cd82bf05ce 0xa6c1c38369135e) (w 0x17b41c283b10bee 0x13f41b18549068a 0x152215fc51901ae 0x35c27e836302a6))) (q (q (w 0x20d2173c2bf0a32 0xafc30f82e7077e 0x1dc12942bf81ae 0xb9e4d489af0ec6) (w 0x9f21b1c34511fd 0x8c1c5427d8016 0xafc312402386ae 0xe1627a89be857f)) (q (w 0xe1e15f83ed0c51 0x14e40c781a10e49 0x2584173418f89de 0xe341c383b1868a) (w 0xe7c41d46ed8bda 0x24c42a181348eab 0x186c3768758826b 0xafc3148625026a)))))) (q (q (q (q (q (w 0x1f6446146ed8c2e 0xf1c17b477f84ce 0x1056199841485ef 0x23b200fc01f05e5) (w 0x24823cdc295061a 0x4642e685ad0092 0x1aac4f3863f0552 0x189a3cfc40b1306)) (q (w 0x195a3cfc79f0e96 0x6840fd47a3851a 0x9420abc1571022 0x4f40d0c4350fde) (w 0x1154229815b04a6 0x1f8e0038087083e 0x4f60d0813d0425 0x135c09d83530869))) (q (q (w 0x7ec40685330d72 0x56c22b803702ae 0x21c0dc841f027a 0x195a0abc7e3000e) (w 0xd2c3d941a18526 0x3941ea8a2289af 0x13ec16284b08a67 0x1ece1da85148caf)) (q (w 0x1cba3f1c13b13ad 0x1fbe0ab845d08be 0x95e2538257001d 0x55c22e87ef0b95) (w 0x1fbe05b883c82af 0x55e0dc815703fa 0x55c0fec0970425 0x6243d94157810e)))) (q (q (q (w 0x2c2c21847b39622 0x5fa408c48f0fe3 0x85440148159636 0xdc0ad820108ba) (w 0x84c408800e842b 0x1c56e8815083e 0x200e109803702b6 0x1c417882eb168d)) (q (w 0x1532038c4070806 0x6940d480711622 0x14f429b81bf02fe 0x4fc35c8a1b03f6) (w 0xbc0078157083e 0xdc00382150066 0x200c225821302b6 0x55c20f87b280e3))) (q (q (w 0x286c0078071091e 0x696109803702b6 0x100c200826b003d 0x14f429b81a50a9a) (w 0x8540ab841f1436 0x200c225815b006e 0x84c0078071091e 0xb9400f40718482)) (q (w 0x69617782f105d6 0x13541ab83b704f9 0x824247894a842b 0x8540fd8a9b0d72) (w 0x56c00381571616 0x1c41098037001e 0x1fc44db85f880e3 0xbbe22e841f1616))))) (q (q (q (q (w 0xb0a178c54313cd 0x17921dbc083011e 0x182409f444b810e 0x2dac56b85528bcb) (w 0x8e622e82388f67 0x1922401c11715a1 0x2d2240ac39f0752 0x2ec05648218756)) (q (w 0xc561e98314815b 0x112a022c3e50089 0x464586444b8122 0x212e1d48b529077) (w 0x91a428c545167d 0xf743f542478696 0x1ad61f486b48697 0x111a3f5c3a510bd))) (q (q (w 0xa3c2dd44478a7e 0x14ae1f4852a8b77 0x172a093c41f024d 0x1c0d3485595ca) (w 0x217e0048212834f 0x20fa436c0e501c6 0x27ac2c8483f82da 0x22fa43fc25304aa)) (q (w 0x221e20c8a01066a 0xa14255821f055d 0xfc210fc46101d6 0xbb435843f189ca) (w 0x10560318414911b 0x209a448c0910c2d 0x21621e4c3db0792 0xecc500841307aa)))) (q (q (q (w 0x214244dc6a90a8a 0x21641958b5b01ee 0xa7c44d84050742 0x10621d0c6a90a8a) (w 0xecc2a283a10226 0x97415143a18d52 0xf5404e425d854a 0x1dd44a586a0813b)) (q (w 0xb8c16f80dd0d56 0xefc1f082110d7e 0xa8e0d784131402 0x844202c06d076d) (w 0x45c04e82a305c2 0x189c53c863f0c16 0xec2151c23d0406 0x814498489b87b6))) (q (q (w 0x229606581c503ba 0x105a45cc6e30b99 0x84429d86b501fa 0x12241d4839f125a) (w 0xec44d48763135e 0x35c1ec85430c16 0xf644d440fd934a 0x26944d7892c8913)) (q (w 0x12242a183d90a6a 0x1ad414489be8d6b 0xaf424483d90a86 0x22e445280fc8d6b) (w 0xf642a1884a81fb 0x3f607e863e914b 0x269445282970d3a 0xaf424486b51396))))))) (q (q (q (q (q (q (w 0x1c641b4429787b2 0x14ec26684f50142 0x269449881ef0a72 0x1d8c07e83d90a86) (w 0x105a050c60b07b2 0x28207ec41305c2 0x13044cb40a1852e 0x107c3d382ee852f)) (q (w 0x2b8c2e6448988ba 0x1a74101823c8d3b 0x1a844cc86a68d3b 0x8bc1f980790712) (w 0x1a9e04582030c4e 0x1a9c35ac69d0409 0x290431346a783ba 0x1a9c11e869d0b9a))) (q (q (w 0x5d4151469d845e 0xea410842a38e7e 0x209c18282108d4f 0x45c00880450792) (w 0x80434e863e8023 0x1afc41b8677047a 0x27400886870546 0xf7c3534011822e)) (q (w 0x4420c841707aa 0x36c20c4011822e 0x1e604580788547 0x461f98011047a) (w 0x106c0da816308e1 0x78c17c83cb019a 0x5140a386d708ae 0x2c3c14686a103ce)))) (q (q (q (w 0x21c04b81d70b12 0x774102866108c2 0x442e680a5045e 0x1aaa11ec69d0cee) (w 0x1734052823d123e 0x1bfa11ec22f0022 0xe7c35342f98136 0xbe436b83bf0762)) (q (w 0xd143bb86ab0bee 0x8f6305823d0d0e 0x28434381dd0d69 0xf26008823d0d7e) (w 0xea441b8b5f0421 0xf2433b8015073e 0xf2611e86bf0a86 0x126443e87fd0d41))) (q (q (w 0x24c435f88130d56 0x1edc1cf820c8b13 0xefc06b81ad0762 0x20b436b897903c6) (w 0xbe42aa814d0d56 0x1a74343834509c2 0x1afc11785890cee 0x173430583c91262)) (q (w 0x102c1d8420d8022 0x8f426f42f9880e 0x182c34e868705f2 0x1ad434342f9841a) (w 0xbe435f80a10c46 0xbe60ee801107e6 0x1f5442584f50421 0x79c11383e11376))))) (q (q (q (q (w 0x1a84355879f029a 0x1afc2a1897b1306 0x19dc2c4820d047a 0x442e680a505f2) (w 0x28411e86be841b 0x19dc2c4820d0d0e 0x1240b340a185f2 0x4440085cc841b)) (q (w 0xbe6061883c847b 0x27ba11ec23d0ced 0xf26033810b044e 0x1d0212ec54f04b9) (w 0x11f4427454f8a86 0x4ac58784390d56 0x269435f8265039a 0x1d2c350823d08c6))) (q (q (w 0x33c04d89228b13 0x204c35584990372 0x1afc0ff87fd0d42 0x442e680d705e2) (w 0x28431f823d0b12 0x8f612c87aa8023 0xe2e07283a30715 0xe8e1a3839f12a9)) (q (w 0x246216bc1c105ad 0x3942634589852a 0xf9c29c40e589ea 0x4c42ac44c789ea) (w 0x182e3c9867689eb 0x2dc234ec72302f1 0x2da406a46a7947a 0x21dc22d46b5819e)))) (q (q (q (w 0x11dc1e283c10576 0xafe15f862888b7 0x1eec249851f13c9 0xe4c1cd84e50aea) (w 0x118c4f8895488ef 0x13940a187bd0c3a 0x76237fc7670c4e 0x148a0ecc3ad0126)) (q (w 0x76430e85238ece 0x18944d286290ba6 0x841bc809883b3 0x99421c862b0622) (w 0x141423e847f0c3a 0xdfc3aa84010816 0x76407486ff071a 0x189c26d89a50c52))) (q (q (w 0x76631284450ece 0x1162313c80f0b35 0x1c84102815b075e 0x204c0428615051a) (w 0xe642e9809308c2 0xc8c25d43af8b36 0x11fc1d786170ba7 0x267c2cb43af8b36)) (q (w 0x185c25d8667062e 0xebc30d85431306 0x166c30f847f0c4e 0xa3448843af8c4a) (w 0x11fc1d785048c4f 0x118418143af8b36 0x24d424e85628607 0x140427484e705b6)))))) (q (q (q (q (q (w 0xebc310895b025e 0x166c23f84bb0636 0x22c431284450c36 0xb6e2cd847f075e) (w 0x128c2b085691159 0x12740a4844089d3 0x188427484ba8ac7 0x10742b1859b08fe)) (q (w 0x4bc21444e9875e 0xb6c2da88c109d2 0x166c23f83af083a 0x166c1d7847f1162) (w 0x166c23f85d289d3 0x1f34104456989d2 0x13a414d846705b6 0x186c21183af0876))) (q (q (w 0x24c431243af8ad2 0xebe2918629075e 0x18841d785570c35 0x18741d7c59b0c26) (w 0x1384291c46309d3 0x6d40f145698c2e 0x561d680148b37 0x20042e9c1d90c2d)) (q (w 0x247430e861f08ba 0x2be2310c0d7075e 0xebc30e866792f6 0x188631086290a86) (w 0x4ac38488a90bf1 0x13c0b38a73028a 0x111431085b48257 0x12fc1e584928c43)))) (q (q (q (w 0x35c272861304e6 0x9ce310822b0462 0x9cc30b846303b1 0x76630f83af0c3a) (w 0x76431485430ccd 0xebc30e84450b6a 0x111409585b483b3 0x11742e983af0c3a)) (q (w 0x7661d7861d03b2 0x54a139c1131051 0x185c09a862907b6 0xebc30e897b1332) (w 0xafa09ac1d90c32 0x76430c81350a86 0xda426883ce826b 0x76626c893682a7))) (q (q (w 0x9a41028a350c29 0xa2c1d7861d0ffa 0x13a215fc611070e 0x138410287d904d2) (w 0xe1c2f682bf06de 0x1bac30e42bf8c22 0x6c15c4445875e 0xa2c51a8615088a)) (q (w 0x18743fe8153040a 0xe1c06b84fd075e 0x1bb429182bf0c22 0xccc59a87ce82a7) (w 0xad42cb837f060a 0x148c01e80490572 0xd5c0a189f0857f 0xafe15f80d48287))))) (q (q (q (q (w 0xa9c12c88010c2e 0xa9e09a861b0646 0x185c1d7871d057d 0xdfc36742a7854e) (w 0x16d423182650572 0xafe01e84e9054e 0xc8c06b87f90e25 0xafc30b81350c36)) (q (w 0x187a15fc2a70b6a 0xdfe3b582bf1242 0x4d430d8b09054e 0xa9c2da82db0c3a) (w 0x16d416d871c870f 0xb8c2f243af854e 0x252c35883cf031a 0x129c1d783cf8bf2))) (q (q (w 0x266420f89530a92 0x4d430d80d709fa 0x148c16d861d02a6 0x185c1bf82a70b6a) (w 0x15a406bc2a7070e 0xa9c16d85b486ff 0xafc3e542a78c3a 0x20b438181350c36)) (q (w 0x54c30c80d7054e 0x246206bc37f0536 0x13bc2a641358f36 0xa9e24384ba82a7) (w 0x189215fc2c50709 0xf7446740d781ae 0xe2406b42db87a6 0xe1604388c486ff)))) (q (q (q (w 0x8ee123823b001d 0x60008281129d 0x91e04280c30af9 0xa061d383ef117d) (w 0xe1e1f583e5117d 0x91c35189790c69 0x42408182810136 0x35c07980630222)) (q (w 0x2142be8067012a 0x26c36f410980be 0x35c0798111020a 0x2142be8067012a) (w 0x23e431a822700be 0x3ce03085ff0212 0x3cc1c38b1f0cf9 0x23e445d86350d46))) (q (q (w 0x2542e180d70212 0x18c03085ff0116 0x3ce18388be80c3 0x84a084c34514c1) (w 0x207c377428191fa 0xebe05c88fc870f 0x84a0a5c1b70295 0x21410941b78102)) (q (w 0xf541c544458126 0x2fe05f87628717 0x32606480c10425 0x7e2249c0bd0425) (w 0x35a274c02d0056 0x2442e645238122 0xb0e00d82c28ad3 0x117420f86c30bf1))))))))) (q (q (q (q (q (q (q (q (w 0x12222dac13f0b2f 0x9424a82bd0582 0x174e40888188913 0x9940e1800b0269) (w 0xb041a386b1142a 0x149c20f81710ba6 0x152442084890a5e 0x117420f80eb1332)) (q (w 0x1e410241358c66 0x266409a83f300f3 0x75c5874135905a 0x4ac3b54489905a) (w 0x1224317882d038a 0x17c447e4135826a 0x21c177452f8526 0x16ec2c884251032))) (q (q (w 0x107c22e83450a5e 0x4d422e841f0f4e 0x87c59b8818826b 0x1bcc20f82650f4a) (w 0x4d42a2863308ba 0x2c24317421f9332 0x4d42a28633043e 0x5b401241359332)) (q (w 0xc8c25b421f8962 0x117420f87a6884b 0x9f22e9c2130b23 0x84c4a68071074e) (w 0x55c1078591100a 0x117420f80eb0a4e 0xfcc4cc85491082 0x107c40285d280e3)))) (q (q (q (w 0x125624a8024874f 0x19a22e9cb090ced 0x1e9c10945e59612 0x5b40128507100a) (w 0x6841a285bb0962 0x107c22e815709b6 0x1c41bb85e48bdb 0x1bcc2f645e582ae)) (q (w 0x55c1078b050bca 0x1c422e841f01d6 0xd344af4071826a 0x107c0d088bd0382) (w 0x149c2a441a188ba 0x107c3d18983074e 0x6340bc45e588ba 0x5e60ab894b0bf2))) (q (q (w 0x9b60bc826d0191 0x2c2c26b82d10a91 0x5e44cc882d03d6 0xa3c494845504da) (w 0x7ae20f845d08a6 0x5b443d85271019 0x107c21980250342 0x6864cc815708ba)) (q (w 0x203226bc5951459 0x269424a802902da 0x68417484d70a8a 0x9b40f589990bb2) (w 0x55c22e841f02f2 0x7220d0c13500e2 0x9b628081eb8982 0x203432b894d074d))))) (q (q (q (q (w 0x125426bc16d02e2 0x55c22e841f0a8a 0xddc2a445ed9332 0xba42f645f18cf6) (w 0xba426b802485d3 0x266420f85f10a8a 0x960ab845d041e 0x17042f2812b0cd5)) (q (w 0x83c01286f30a86 0x19ea012c99908ba 0xe9a095c3770a8a 0xb1424a817109f6) (w 0x55c20f8295057a 0x56c0bc826508ba 0x9422a84531252 0x83c4cc812b02f2))) (q (q (w 0x960ab845d083e 0x92095c0110d29 0x9609a80710342 0x1c627c837d12bd) (w 0x155a006c7290019 0x18d431c813580fe 0x227c3204179804a 0x5e431989a50343)) (q (w 0x18d4400862f08c2 0x43d94179804a 0xbdc1c883970aee 0x1eca000c3c707f2) (w 0x42ea42958686 0x1904102809503be 0x118450f86f30c66 0x18e403f843b0536)))) (q (q (q (w 0x5e431f80cb004a 0x298c0ea89448003 0x77c31985450212 0x401f82050c62) (w 0x5e431f80cb004a 0x943a586348003 0x129c147852a8213 0x4084876a82f3)) (q (w 0xdb406c891a8003 0x17d414484d106d2 0x23c041887e8213 0x1c05a834511fa) (w 0x18fc328871685d3 0x18d41748631007e 0xba60008813004a 0x16dc31788a10c69))) (q (q (w 0x4409863305d2 0x24c40d042e9804a 0x417488610c7e 0x112a000c0250c6a) (w 0x40ff81b905f2 0x68432880d68343 0x2b441e82128343 0x2060dc808d0102)) (q (w 0x20f4017806d1415 0x20ac041857d02b6 0x200c2ce811702da 0x9400082011262) (w 0x170c04580010166 0x3a0d0c0250342 0x277c089838b13a2 0x11143d184cb09a2)))))) (q (q (q (q (q (w 0x20ca174c3ad08c2 0x7e432284d309b2 0x12c11385a5154a 0x9cc35183bf15be) (w 0x44c0ba82471342 0xbac042821302b6 0x4a44b0826f05be 0x4a6174866d075a)) (q (w 0x136441981a708a9 0x2a9439b8aa1046e 0x134426a815b0186 0x69c049857c834f) (w 0x44c1d68085110e 0x12c1a385a502ea 0x1944174866d0252 0x4a60d08001004a))) (q (q (w 0x4a40d3c09501ad 0x6e40ff82f88253 0x91e000808703fa 0x20941e685110cf9) (w 0x28e40d88477093e 0x11844d286a30392 0x1944327869b0cda 0x19442ef426f81ae)) (q (w 0x200406b826f04e7 0x4a40d08001004a 0x27e41664129848e 0x1d742a289e7143e) (w 0x151401f89e701ae 0x940948011143e 0x32414041298002 0x6840e0844c8343)))) (q (q (q (w 0x2c9c33e42478192 0x19da137c6510cda 0x9be1378687164e 0x35c137837710cd) (w 0x19441bb85cc84df 0x1982140c5c30b7e 0x193c323865106ee 0x1d2c35042e981ae)) (q (w 0x80406b837705d7 0x1ad422d42f983fe 0xbe4328869b06fb 0x8040ff82e901ae) (w 0x7fc06b80250eba 0x80401282810002 0xa0600081ff01ae 0x35c10080250ef5))) (q (q (w 0x19b2174c00103fe 0x7a4080836d0eae 0x941a280d70e96 0x414081ff000e) (w 0x22842ed41e985d2 0x19b4328867685f3 0x7c41d3c8010717 0x35c14082e903d2)) (q (w 0x7c6012800103fe 0x35c0128983074d 0x7c42a482e903fe 0x7a600081e90252) (w 0x684109815b0e6d 0x6841a682468343 0x25f41da80088343 0x13840d0834512c2))))) (q (q (q (q (w 0x1d8c1f685488343 0x77c06b41f189be 0x16540d081f0848f 0x31c0f481290002) (w 0x32c13741a18002 0x7c601281c50342 0x9be334803f0715 0x221408a8a5b0b41)) (q (w 0xfc2df81330166 0xba632886868503 0x24543ba81ad1545 0x9bc14086510b9a) (w 0x9409481e90342 0x177a140c00103e2 0xe2e3fc834d8116 0x170c33e803f0d42))) (q (q (w 0x7c413783230502 0x7a440980250342 0x204c01f891483e3 0x77c04085be84df) (w 0x177a040c0d704de 0xbe2137c66d1016 0x16c2140c47f120e 0x9be13782811212)) (q (w 0xbe640980950122 0x15a440988a10ced 0x1c0a082f90d42 0x6840f880d70102) (w 0x4a4000802503d2 0x1fbc04681b68103 0x5065918acf0372 0x5040d0c74b01ad)))) (q (q (q (w 0x204012868b0002 0x134437e41418252 0x5040ff81a0836f 0x409480810d16) (w 0xb407d4001804a 0x7743848123033e 0x812012c41f0002 0x13840ee80870106)) (q (w 0x1632040c00108c2 0x77a07dc05700a6 0xe2406b8b7f14de 0x431383370d2e) (w 0x59458786a308c2 0xcdc59b85488247 0x84c13382b90a3a 0x2044c184610246))) (q (q (w 0x23c04b82048247 0xad414682130253 0xe241068b7e8283 0xcf41848459028a) (w 0x97c0b28b0f0d46 0x99c109828d056e 0x40ee84e10282 0x48c2d784610102)) (q (w 0x287c47580a08247 0xa3415b83170246 0x7740a082670426 0x1a8c23084e10002) (w 0x2860408165161e 0x48e2048b351099 0x4a4268883304a9 0x138400081dd06ae))))))) (q (q (q (q (q (q (w 0x6c2c6414188c2 0xcf41848459005a 0xab4091814105c2 0x11844c1860f0556) (w 0x48e04080a101f6 0x163402c8b390b9d 0xc0c1578689051a 0x3ec2d784610002)) (q (w 0x16609180810142 0x29407d87c30b5d 0x173c01588c30d12 0x164133858d00aa) (w 0x16600080a10102 0x19e40e2880116fd 0xe24000408180b2 0x125c23e84248143))) (q (q (w 0x107c22e82390866 0x20406b80a10d46 0x1a5c02c867902ca 0x2861e083408103) (w 0x16433c8ae30001 0x3ec44d868881f7 0x20430781c516fe 0x151415182cc81f7)) (q (w 0xb7c32886bf10c2 0xf44585872b0d46 0x16430783b10bee 0xd4c07d80d70102) (w 0x1a8c01f85b28247 0x26644fd80788283 0x1a240a0845d105a 0x16400081dd0246)))) (q (q (q (w 0x3ec06b808107e6 0xa3c1f589a880f3 0x1e61aa80788103 0x50406b82a90b01) (w 0x1e42fc80590cf2 0xea411d40fb82ca 0x21c04b86970b1a 0x774065820503be)) (q (w 0x1632091c689068a 0x20c0478a0d11fa 0x21cc09185cf0343 0x3ec344834509be) (w 0x59403c85f90002 0x48e1a281a081f7 0xefc20083f90d2d 0x173c3f3838d0ec6))) (q (q (w 0x3ec03c88730246 0x2440a080d681f7 0x59403c85f900b2 0x15ea03cc0fb0d12) (w 0x3ec34480a500b2 0x16600080790b9e 0x141203cc2290b35 0xe3c1fb40fb890a)) (q (w 0x116446f82b68247 0x2a0c1b44141856a 0x2e410941a1845e 0x26645ab820483d3) (w 0x151450f83ab10c2 0x21720f8c00103ba 0x8e623f84bb0232 0x16411c83e10825))))) (q (q (q (q (w 0x11fc27f85c3113e 0x227c02c42398b86 0x170c11c85430547 0x11844d282a28473) (w 0x165a11cc5c30472 0x11540b681450ee2 0x774290849702ba 0x1394000845d083e)) (q (w 0x11744d28059045e 0x40f885cd0472 0x78c0a581e682bb 0x17020a5c1dd00fe) (w 0x1dd4345415d82ba 0x2343864239835e 0xa8e1c48522811b 0x5720f4c1e90e19))) (q (q (w 0x1d0c06b40918122 0x246000809102bb 0x258404183af04a1 0xf3a155c34510e6) (w 0x99420f846109ee 0x70a16fc841055b 0x123c564417182e2 0x17e4358858909ee)) (q (w 0x107c22e88411296 0x1c3217cc00103ba 0x16440f4c1e9015e 0x3641b643038a5a) (w 0x17d4144898b09a2 0x257a06cc00103ba 0x2d445141c38386 0x25b2147c28f0683)))) (q (q (q (w 0xe9e1d283b50102 0x16ec585838304a1 0xd1443987a70a5e 0x117420f800103ba) (w 0x714102882c8707 0x16f21e7c00103ba 0x254c24b83f793e6 0xf3c06b84890122)) (q (w 0x170c0ee8134879f 0x42e38091079e 0xf3e08a876c826b 0x1d40cc81870305) (w 0x254c4fa805b09ee 0x40ee841f08ba 0x20c128405b8122 0x1d62308b6304ce))) (q (q (w 0x1d433683230715 0x16c03ac0470122 0x16e09a8115079e 0x107c27b81910315) (w 0x384076418388ba 0x1cc0c288bb0206 0x454058806700a2 0x1da402c807500ba)) (q (w 0x60c03085df0732 0x24427e804700b6 0x5c412b4051826a 0x136c2a485b500b7) (w 0xfcc00081dd09ee 0x2444a9845d083e 0x13dc09f405d8016 0x17627e805c80c3)))))) (q (q (q (q (q (w 0x1ce2548a8b1429 0x107c408845d00c1 0x18616082bd08ba 0x17403087530bf1) (w 0x4d400081dd13ea 0x2444a9845d083e 0x186419884880bb 0x35c0d7860d161d)) (q (w 0x4d4000805d09ee 0x9a4304405d88ba 0x1448c89f5050a 0x107c22e895300ba) (w 0x4d4048800103ba 0x7744fa892880bb 0x13dc0ae40758002 0x242058c00108c2))) (q (q (w 0x19b419280e18716 0x14402e85a50162 0x382028c1350122 0x17609a8051062e) (w 0x254c18482ad0671 0x14402e841f08ba 0x4d427e809107e6 0x17627b80d680a3)) (q (w 0x14409a86510a45 0x15241f6808c80a3 0x11c04883f30552 0x57402880b509fa) (w 0x17d2028c1350002 0x23600081dd036e 0x13bc25d847d0f1d 0xf8c4c981d88163)))) (q (q (q (w 0x2c445f40e1924e 0x19b419180e102f2 0x266c37984ef1306 0x14404886a10fae) (w 0xc0c4cc40b18a32 0x11c04880b112a6 0x9ac005805a8163 0x164417c80750b6a)) (q (w 0x77427b86f305be 0x254c22e841f0002 0x1f5c36c405b8122 0x2c402d86a10cfa) (w 0x25b202dc51900a2 0x5fc0d581bb00e2 0x8143f08219125e 0x13bc29f872d0952))) (q (q (w 0x107c22e89531082 0x77402d85c30b9a 0x14402380910002 0xb0424587f080b7) (w 0x173422e841f057a 0x9941fb407180a2 0x1d60488953092e 0x27cc2de87070d39)) (q (w 0x11c16284b10052 0x254c24b845d083e 0x252c24685f90122 0x2c602885cd00ea) (w 0x246401682b307ed 0x12ac18783091582 0x1c403a80b112da 0x107c22e8953092e))))) (q (q (q (q (w 0x16c04881dd0b86 0x27cc04840718002 0x3143344075892e 0x24640028525078e) (w 0x1d4336841f08ba 0x4117804703ba 0x125c048805b00b2 0x19f203ac30f0626)) (q (w 0x254c350803f051e 0x1c4048805100ea 0x19f41da82aa80eb 0x11c35088bf007e) (w 0x2c603a807100a2 0xd1428582ed14b9 0xfcc1c18b0b0fe2 0x117420f80470122))) (q (q (w 0x2c403a80711332 0x3c27b82ee818b 0x7740628589000a 0x107c03a80710002) (w 0x87a03ac0b108ba 0x2c622e841f09ee 0x1522062cb050421 0x9418780c50f4a)) (q (w 0xfcc20f89531332 0x9623080510122 0x13441428897117d 0x125c0a280eb08b2) (w 0x8bc1e385250ee6 0x1a8404880590002 0x118427b802500a2 0x31602d807500e2)))) (q (q (q (w 0x134453580f306d1 0x17d414480d90212 0x9440980c50cfa 0x77403a846109ee) (w 0x16c04883f30002 0x1c4022802580e2 0x125c0a28b2a80eb 0x20c29287730592)) (q (w 0xfc2308b3704ce 0x1a8403a867d078e 0x41178051008e 0x1c4048805b00b2) (w 0x2c143584075804a 0x1c427b82c104ca 0x1d422e841f004a 0xd1c0bb81c2818b))) (q (q (w 0x40ee84f10962 0x266427b8549058a 0x254c038805b07e6 0x3142c4800b0122) (w 0xb1403a841f08ba 0x31600081dd004a 0x11c058850b0555 0x254c01282c500b6)) (q (w 0x1c406289990122 0x1d44cc854900ea 0x9604883f300b6 0x63a02dc0010546) (w 0xc7c30240718a7e 0x11e425e84bb0852 0x127c39a870f01a6 0x1fc292846f0942)))))))) (q (q (q (q (q (q (w 0x84a03ac22f03ba 0x812058c083075e 0x40ee84df03aa 0xefc03a40c580b6) (w 0x143402c80d38762 0x402380c50a7e 0x108c01f80910b7e 0x16c02885cd004a)) (q (w 0x11c0698090818b 0x108c01f85bf0002 0x16c02885cd004a 0xfc2df83a700b2) (w 0x1442e680250846 0x3844b640d380b6 0x13bc29f81ab02f2 0x314069899b0de6))) (q (q (w 0x16c2e6803f0b7e 0x16e012842300a2 0xefc1e388a70b7d 0x94000809100ea) (w 0x16c4c1853f00b2 0x24427b837e8123 0x16c23080250002 0x16c15185cc80b7)) (q (w 0x9601280510002 0x1fc0f189e509d9 0x14611784e503ba 0x21c10986cd001d) (w 0x25c3828403080e 0x24611781e680b7 0xc415b840d0f59 0xa3401a802d02b2)))) (q (q (q (w 0x34e2728996818b 0x38622c80d9892e 0x16c0ee828d018a 0x287c00889a500b2) (w 0x406b84611306 0x316043821280b7 0x16e06b809700b6 0xadc062802d01c1)) (q (w 0x25c02d832b050a 0x269402c8a1f0022 0x16e06b800108c2 0x1184030809704a9) (w 0x2dda030c34909a2 0x316198832b00de 0x16c1a3834900c2 0x2cb202dc0d7000e))) (q (q (w 0x1c39140098012 0x386003825280c3 0x3ae095874d0d15 0x4aa030c28d00c1) (w 0x3b61c683a50e9a 0x26c052808d0cf5 0x1acc48385e2811b 0x12bc15b40f388da)) (q (w 0x4262538459005a 0xad417080530679 0x4241aa8135855e 0x40be80590426) (w 0x18404b838d004a 0x35c02d808708c2 0x9424481de8213 0x162084c0d70212))))) (q (q (q (q (w 0x2440acc1e70fa2 0x19ec2658145014a 0xc24453845308b2 0x4170800f060e) (w 0x2aba0aec461004a 0x15241dc8171823a 0xb40078459094e 0x189c15b825f0056)) (q (w 0x40ee815d055e 0x57623080250196 0x57407684890d15 0x18404381090be6) (w 0x16c06b8983012e 0x3b623f87d280c3 0x145420d847d084d 0x4ac37984f10052))) (q (q (w 0x754345828d01da 0x25c12c826504a2 0x17f404382c5166a 0x2014c46109c2) (w 0x502046c025011a 0x5c201ac02b006a 0x237c04a800f0c4e 0x1164268835704be)) (q (w 0x32c00081dd08ae 0x11840148035004a 0x2442658158806b 0x3c46f830708a6) (w 0xb415b8727056a 0x11840008035028a 0x17ca014c029011a 0xa340438029012e)))) (q (q (q (w 0x138409480870be6 0xa600081dd08c2 0x77c0128a6f0001 0x13840eb8b0f004a) (w 0x16c030802908c2 0x21c0fe402981ae 0x16e571867a806b 0x32c13740618cd6)) (q (w 0x2343fa8676811b 0x184000408d94fe 0xfc0ef4091804a 0x2360128001011a) (w 0x94000806108ba 0x3b601a8363012a 0xd8c04880950119 0x141c2a44091806a))) (q (q (w 0x75c50a895f0866 0x107c27084db03a2 0x4a60eb85f88213 0x2442a5810906a6) (w 0x4a2076c0ed09c2 0x182094c82d1616 0xd1c0948095011a 0xa4c14880250002)) (q (w 0x1152030c03501da 0x24420f845d0212 0xd4076803900c2 0x5b40eb8596806b) (w 0x107c09e8039024e 0x27ec4168007010e 0x3642a5406188ba 0x2694095805900c2)))))) (q (q (q (q (w 0xfcc000845d13f6 0x1ee40954061806a 0xfcc01280cb03e2 0x19f2046c00100b2) (w 0x13943de866d15c6 0x1c000808d05ce 0x32c0f8812b00c2 0x16401a83f3004a)) (q (w 0x1606b8029000a 0x7f2046c89f0cf9 0x1606b8087000a 0xd415e834b1489) (w 0x64c365409180c2 0xcd417282e30352 0x3c0eb81d50952 0x2c641ab8b350da6))) (q (q (w 0x150c0308007081e 0xd404382130122 0x1404b803507c2 0x142002c0d70052) (w 0x2944c683cb079a 0x2361a28051811a 0x16404688ff00a1 0x218449883f30256)) (q (w 0x25c1098001004a 0x21c01a8061000a 0x162002c02901ae 0xeac0958543132a) (w 0x34c02c403587e6 0x4ac0008497094e 0x1d9429a405187e6 0x14602883f30256)))) (q (q (w 0x4ac028876900b1 0xeac1c683df07e6 0x3c42f4035806a 0xe7c043803500a3) (w 0x77c33d40358752 0x25c1f582e680c3 0xe941da806100a2 0xd428c8549007e)) (w 0x137c4168087004a 0x8d800e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999542),(1,1823994134176776196),(2,136904701607988),(3,163),(4,8043730788922128744582),(6,968389382095650948),(7,119860593524871),(8,138555177050236),(9,119860593524883),(10,9408960997607634895005),(15,584376917884791654870345613492),(17,619037123143232545581432062086),(18,16711999512),(20,136904701452340),(26,1121523315909566645),(31,139103523373143),(32,14647043593583743614985),(34,14698602649),(35,1335320),(37,4899151889),(38,53331213467665),(40,119860593524882),(44,139654688727166),(45,8265105168123593941017),(46,136904768167988),(48,8412724221587978108953),(53,8191286718314249896081),(54,1013423726082072711),(55,1013429776953188487),(56,9408979025201693687970),(57,5213210689800355978559765790163106),(58,572012684523585591),(60,3959873558),(63,1491011),(64,15503909071),(68,1013431975707648145),(70,75264155662178201099477119),(78,140752589643936),(80,53332421566486),(85,51132458672198),(86,824242854582845526),(88,1040449725516685444),(95,14899929235),(98,68010121084113462272213138),(100,118209782145156),(104,47832447000584),(107,1474612),(110,69825901346871),(112,109411205955716),(114,77077507502626042832748701),(115,5172564160201938812955371760664718),(117,9298280534816188006492),(119,125354794983452),(121,138548934959201),(125,8389361741),(126,1153045214564819104),(127,8523849836),(128,1139528916715102370),(143,2150150837085366486082543669100548),(144,307042076661112988414421516332),(145,563003286044237904),(146,118204010143769),(149,138555176222816),(154,574471886228703599404045074567),(158,70126147164347283568476294),(159,98967590576260),(161,75264192591706141794795700),(165,3910988997042844647428),(169,1157565308813115616),(171,127008962437301),(175,126456052433063),(176,126455515504774),(178,17047003262),(181,1769972931565568044),(183,572013784102264905),(185,68726389776437),(186,140204444491933),(189,17614238573116594117520286645661917188),(191,102266259734690),(196,103915929772164),(199,9445881522747390787746),(202,172881721430969245290078217458623403589698),(208,7933045816477029875767),(209,9372085527155850346583),(210,1031448573240574093),(211,1286196),(213,1148557009912176828),(229,3557064723),(239,1026920227353051161),(242,56628540227606),(244,8523395679379461972100),(245,1007669),(246,4899258385),(261,860291444757594268),(262,2550341649),(263,136904768413849),(265,9798992004),(266,7564047874715941011591),(267,548888),(268,1139514621721690274),(269,9445872513895646904477),(274,56629748228121),(281,569514685130579030131716055190),(282,12876304794493026664514),(284,1026943866785685557),(285,1013428127752880263),(286,108308808376373),(290,120410550632592),(291,1026874047126208537),(294,6308945987),(296,887298196832829572),(297,896305396087570564),(298,950348591616016516),(299,77077839584555615481380999),(301,1837510434241421316),(302,247610073336125439753148481540),(305,923348437818286213),(310,8389492789),(313,1026906485336481820),(314,56631426146377),(316,463924642588180487),(318,98966516727943),(319,12027664488512367419398),(320,7379400259751945969689),(330,1787980734951604249),(331,69826370789427),(332,1035945575865442438),(334,11953940563712092479558),(335,140754468610253),(336,1121522214787014809),(339,8389263405),(349,15053020595190753755202),(351,1153061707776245979),(353,932334193106559110),(355,3959857188),(357,828762947891437631),(358,626472923923402155503719448728),(360,123709756727446),(362,307042379224654327991964811308),(363,1121500773102067859),(365,9408852910117939150934),(371,122060220416132),(372,1135024760620236853),(373,138553766936629),(376,1148554809278128309),(379,69825498636367),(381,884815),(382,68726389776452),(383,1116992768984686600),(384,7933005284632488460420),(394,140204712927451),(396,572024229798355023),(398,53331481927709),(416,118211393142937),(417,51682885181459),(422,125354594041884),(431,16644636824),(432,1144039661892517941),(434,9298203974172413665476),(435,1121523862779134005),(440,1040453574143393927),(443,1139537711398584407),(444,122056529305742),(446,4612163453320042135577),(450,138550612902012),(451,69825901346886),(452,6778445877),(464,1139537164662710374),(465,125909182669001),(472,122060556394658),(475,113810326364294),(477,9445872513899338244253),(481,124259512541331),(484,4503091118163310555190002923003977),(504,69827377799260),(514,1013423726484750489),(522,7564070381717485133959),(528,15436906723),(534,68726389776420),(542,69825901371465),(546,1286278),(547,77078356174431381488050338),(548,77077507502626044510847176),(551,7248584757),(552,60480052420678),(557,15053106172381041975362),(564,1024107),(565,123709488234653),(568,250093509938992624270833991716),(569,64986552030355444596727918),(570,8523726907),(572,32946955232168386186657838),(573,15089828501747556081668),(585,100615448477828),(593,8389492795),(594,311994441502579288907440308268),(598,140204511453359),(607,572013783833829449),(609,76775275948592059533156377),(611,140754602909886),(612,67627414970435),(628,855785096552194183),(633,8560329692229227577479),(634,15089733919009360986118),(648,15101255863),(651,9335169523762027266236),(653,631416522429119541329473060934),(654,9371927889075674161278),(655,1819524075560099884),(657,1253428),(660,77380661420770396583018518),(663,70126220951342273325875335),(665,8302021207809422663822),(679,1148554809278275729),(680,391858252256043033),(681,1787965337157812228),(682,4899258393),(684,1842008532686258180),(685,6778429478),(686,14499618272979467206722),(687,6912663588),(688,1819512527466643500),(689,6913015855),(690,9408979012556504359093),(691,14647165198473687015494),(692,138550612819992),(693,56628540252182),(695,1035951624051941576),(696,125357748158489),(697,1026938368556441637),(698,14942340130748496445506),(699,14610298737421724516418),(700,69825901150270),(703,572017631654699070),(705,900800198816596040),(706,69825498677339),(709,139651399745662),(711,963850593599782998),(712,136904701681797),(714,14698602646),(724,572017632728301606),(732,1121500773102297223),(733,8560329705974398599375),(740,69825901346854),(744,6778552373),(745,76171514154727766789947489),(748,131406069620886),(759,7342659925882862485639),(761,1008886589873487968),(768,1153045213423935648),(769,1031446924644434117),(771,139648245415964),(773,9298059802902398771287),(785,1148554806526181472),(789,1121522215256924358),(790,32038969428721474761441284),(797,6789226060328819548254),(802,7674566190327542120583),(804,136354073264332),(806,8389435428),(808,8389435445),(810,16644489269),(812,1148541615004549255),(813,1153061709319733421),(815,136349240836228),(817,9445872513899271258316),(825,434221),(833,69825297104943),(840,1040442027123286151),(851,1010278759624158793230117781533),(858,224855966892057),(860,1148522920622260386),(864,1135030266232430748),(866,828762948898250902),(867,69827377741886),(868,1148536116574019782),(871,8560320695475333660825),(872,69827176489022),(873,1153061708313116883),(874,563009331210412054),(875,69825297047574),(877,7379382246452679598104),(878,1013430876330262673),(880,69825901027378),(881,17114521753),(882,1013428127551529110),(883,981885336094474395),(884,1148557009912430812),(887,69827176489054),(888,1148557009912299708),(889,140204713124072),(890,17114521750),(891,1148519072331514006),(892,1148519072331612310),(893,1049422282772512792),(896,572017632124526614),(898,123709152665801),(901,122060220735623),(902,8523395679379461947524),(904,8302025738899525206166),(906,1139548157295468624),(908,8043748802220925706402),(909,626467786025530756280291500194),(911,262470492037476332793191841836),(912,689119468974743604),(913,109413554995334),(914,1153061709319880926),(916,118211594494087),(918,1148557009912398008),(919,16644636697),(920,9408852891972372971662),(921,572017632728244262),(922,69825498669118),(923,950360688727212182),(924,1035949974515990728),(925,828762946816860199),(926,140204712927420),(927,1153061707440586905),(929,450613),(930,7785431311701242953865),(931,68727664812061),(932,1004420927826411592),(933,827445),(934,8389435484),(935,125357747929141),(936,69827377766429),(940,6510313545),(941,1941614),(942,125358687567925),(943,69822679760934),(944,14832083066),(945,14899929238),(948,8523849820),(949,1121498015665127448),(951,1121499673590669445),(954,6778429490),(955,8523669559),(956,262474420603587145679784525828),(958,968375087236694163),(959,8523364146487838040226),(960,950363987262095510),(961,1351733),(962,8389361717),(963,68725986730013),(964,136904768413877),(965,144296838723706290810476723457673614475268),(966,77078245444448225459585062),(968,6510329929),(969,69825498636361),(970,1139534413132136472),(971,828762948897021960),(972,125908847091913),(974,1044961020785696821),(976,11990861078954968186946),(980,34088551882790),(981,56631627382837),(983,77380587633867778487451858),(984,69822679785510),(985,1787976885251285010),(986,14430027926),(990,8389607525),(991,77380661434355418943291554),(992,6510329873),(993,1677901841),(994,1117010917370028164),(995,463918595274473497),(996,846777897297813668),(1001,68726725320772),(1003,9482747975546707083364),(1005,109960827248721),(1006,1121499673590669476),(1007,1121500773102297238),(1009,8449626711987857039533),(1010,60480052568102),(1012,1153061709319880894),(1013,1153060608466002139),(1014,463918595274367001),(1016,8707908163813708087502),(1017,963880277191737369),(1018,4899151894),(1019,1148555359906676919),(1020,68725986951197),(1021,1466421),(1022,136904567234744),(1023,7637857358011517993096),(1024,598041),(1025,1121520014555553928),(1026,137454121574547),(1027,69825498677335),(1028,14966071388),(1029,68725986893853),(1034,136354543149262),(1035,60480052314167),(1037,828754151395762311),(1038,69825901404198),(1040,139103053660256),(1041,77380587521257991828602904),(1042,69827377872990),(1045,828750302635278469),(1046,136904701681848),(1047,77078245408419437031456921),(1048,1153060608667295932),(1050,69827377815646),(1052,1013430327111630998),(1053,1013423728363749521),(1055,138551150108828),(1057,69825901346878),(1058,8523669584),(1059,69825901174801),(1061,1153045214564819145),(1063,8523710567),(1064,1139547610292166844),(1065,828762948696850495),(1066,8301719449588602568728),(1067,463926292795433015),(1068,1035947774888738918),(1069,1035946125218201747),(1072,139104932864184),(1073,1130533264211607716),(1074,1148557008503054546),(1076,136354408882380),(1077,846777897163571333),(1078,927853683961716870),(1079,8449622215535994978509),(1080,8191322731717166416004),(1081,14765711556),(1082,69825901404215),(1084,60479918317645),(1088,107),(1089,34088551653395),(1092,4612240021110173220910),(1093,262470492037476336092465086468),(1094,76171071437373599133704388),(1095,56631426072631),(1096,109961431023668),(1097,7674777890300112208007),(1098,1148536116574019785),(1099,139102315454665),(1100,16913301571),(1102,69825901404230),(1103,8523849829),(1104,55531847360537),(1109,17114521783),(1111,1135029716073300092),(1113,6778429445),(1114,8523702366),(1115,131398552559671),(1117,140200551743650),(1120,6778200069),(1121,127008023060630),(1123,118207567093831),(1125,9408979025202230313134),(1127,981902380337037398),(1128,9150584977888808198276),(1129,968389382095954055),(1130,8191322725117680476198),(1131,1153060607593316540),(1132,139104865722574),(1133,105010273116213),(1137,68725987065885),(1138,39715351877986009869311786612503494798),(1139,122408425186410819356295234),(1141,8389435472),(1144,1148557009912430780),(1145,14966071369),(1148,105015642783906),(1153,56628540227631),(1155,68726725287965),(1157,463922444504342535),(1158,118211594543305),(1159,115461875048528),(1161,131407076245695),(1162,1144052860529148088),(1166,69827377815614),(1167,56629010030614),(1168,6912663560),(1170,1117012568382750917),(1171,140202431144134),(1172,9408961004756541432034),(1173,1076486768202145926),(1176,140204444491960),(1177,1035950524204638342),(1178,8389509221),(1181,999917328870596761),(1184,6510313489),(1185,8486470663288422318214),(1186,1153060606586691772),(1187,101165338599559),(1188,1121496924476006553),(1189,1121526065091354820),(1193,1121527164602982497),(1194,125908847050953),(1195,118210789040263),(1196,828762948696596519),(1197,59380540940324),(1198,68725987041367),(1199,1126026915805282482),(1200,14765670533),(1201,122060220588185),(1202,110621361574200783258705973),(1203,8560320690527531335812),(1204,1013431976714698897),(1205,9408884439714182586569),(1206,981897982155882520),(1208,1148518522240155798),(1209,69822679760918),(1210,1153061708313141438),(1211,69825498636355),(1212,69822679785494),(1213,140754200338633),(1214,118211594543254),(1215,1148557009912316094),(1216,139644487000131),(1219,69827377815607),(1222,69827377741879),(1223,15101255833),(1224,139645426655299),(1227,69827176546359),(1228,140754200355045),(1229,140204713124024),(1230,9408979012007419863202),(1231,1153061707440586897),(1233,7382573073),(1236,14899929286),(1237,122060220809351),(1239,14899929223),(1240,69827176489015),(1242,140204713017569),(1244,6912868399),(1245,1153045214430617801),(1247,9445881521098660233422),(1249,1008906931979452512),(1250,572025878663061559),(1251,139102650998985),(1252,1035881795063144486),(1253,138003609215111),(1254,123709488177287),(1257,1035949974515728551),(1258,1153061706366836926),(1262,633901773121827541579378098328),(1265,16040902799),(1267,140754199961781),(1268,204817),(1270,1040449724912951449),(1273,7382769737),(1274,591805464999363113124680351878),(1276,1139547610023387289),(1277,139104932921569),(1279,463924093772177433),(1280,1153045214430617760),(1281,463918595274121235),(1282,495452590436966473),(1283,495452590638293065),(1284,1148557008368713906),(1287,47832447107091),(1288,1153060607929049248),(1289,140204377366732),(1290,9482775003198496850098),(1292,1148557009912447198),(1293,1130507972356915350),(1294,122060220211335),(1296,69826371084375),(1298,2576128491667288936085707345477676),(1299,136351724003460),(1300,6510329933),(1302,1008926177124515936),(1303,262474421489161483201370275844),(1304,60480052158502),(1305,495452587550883862),(1307,1153060608667254963),(1309,103915929854108),(1310,119687567288493311217205314),(1311,114362699792517),(1313,6778429448),(1315,828750302635253896),(1317,69827377815653),(1319,37782953658532082238308398),(1322,136349710737540),(1323,423386197419933721),(1327,572010484828921881),(1329,139103322169540),(1330,139103322169477),(1332,56631627276341),(1334,262474420603564631530274086916),(1335,5838921753),(1336,136354543165644),(1338,1035941177416278183),(1339,33551491928950896100589612),(1340,140754199961753),(1346,463924093772226582),(1348,1022421581367271574),(1350,981896882443313287),(1353,136349979033732),(1356,77078245408419437501218966),(1357,60150848751903525773131908),(1358,1135007721545826428),(1359,572013783363952662),(1361,1148554806459515033),(1362,1040435979809603719),(1363,9335183030162929844424),(1364,9445881522747860287661),(1368,6789226047682825142359),(1370,9187527987482803634230),(1371,9445881522748531531966),(1372,1153061709319626942),(1373,1957968),(1374,477417847942135814),(1377,828762947488784520),(1382,9445881522747927412910),(1384,1121496923267866760),(1385,1148540514217820232),(1386,828762947488784420),(1391,69825297104949),(1393,47833655205913),(1395,9372067513853228646472),(1397,83021651173429),(1398,9335174025161019752520),(1400,15053020599040118308930),(1401,139653278580789),(1402,5838675987),(1403,14905541226990418698284),(1405,16644866101),(1406,125359358738485),(1407,1148557009844887648),(1409,9445872501804106473676),(1411,16039813193),(1412,1121523316176986185),(1413,125908712800453),(1420,1026935627428962436),(1422,483381),(1424,1117016417612931269),(1427,53332153016345),(1431,1148555358832615535),(1435,16980336836),(1445,463918595073040409),(1446,9445746397716005118153),(1447,810733705035440260),(1456,6510190621),(1458,8560221605838170685575),(1459,6778478645),(1461,204805),(1462,56631627538511),(1464,15053020599040118112285),(1465,69825901322327),(1466,486444291670188037),(1470,1044949476249731207),(1471,139646432870424),(1475,69825901027381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739508 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d64345874d0c45 0x1401a838d105a 0x23402c409181ae 0x35c01480050122) (w 0xa0401f867680b3 0x164335866d03be 0x1401a8025105a 0x19da02cc0d70052)) (q (w 0x236335866d0502 0x94046875901d5 0x1840408050811b 0x23401f83a5076a) (w 0x9401a838d010e 0x6f450a8928807f 0x14bc41085f30a92 0x40ee83450b76))) (q (q (w 0xd4335809700b6 0x117420f8001004a 0x257a012c03f1332 0x252c219834f039e) (w 0x117420f85090a16 0xd1c17687f080b7 0x4ec0e7807304ae 0x241c2ed4061883e)) (q (w 0x10cc23e8b090ba6 0x40ee89f500c2 0x16c22e841f000e 0x6f44af406192a6) (w 0x1844d783450426 0x944a9852d0a4e 0x164401a85490d82 0x16401f899900b6)))) (q (q (q (w 0x25406b8029000a 0x4c028400581ae 0x260078008804b 0x92014c49f149d) (w 0x14fc0d5851306f6 0x122c16d403589de 0x15142fd86e9031e 0xe941da8024807f)) (q (w 0x43a1800480a3 0x1619880248003 0x16604d88af0ec5 0x29da02dc3d30049) (w 0x18625a84bb05a6 0x1ce4aa88970cc5 0x312040c5110c5d 0xe8c4aa82b90692))) (q (q (w 0x2d34012408d84ca 0xe540ca40919096 0x139420e831907e2 0x4dc4ad40958932) (w 0xe9401140d38906 0x2c2c1ab402389e2 0x3ae1608b0281b3 0x3b600083d3057d)) (q (w 0x42623f84850539 0x21ca093c3a501d5 0x4de02881299616 0xfa4364830f0e49) (w 0x56643580d68283 0xd02035c3ef00d5 0x120c25a415d8506 0x5e63ef80d682e3))))) (q (q (q (q (w 0x5f616283e30891 0x1fe20c1c38f07f1 0x1dbc06b41858652 0x224033886c830f) (w 0x22641d81070216 0x35a0c5c20301ad 0x7fc06b418f83b6 0x2660e280988323)) (q (w 0x35a043c08701ad 0x25c06b419383aa 0x6560eb80d6812f 0x88a0ccc1b901ad) (w 0x4ec06b41a9838a 0x6ae0e282088277 0x4fa0dbc1c50409 0x74c06b413f838a))) (q (q (w 0x6ee10e80d68373 0x35a0dec7c901ad 0x86406b41c38fba 0x74636280d6839f) (w 0x259a0e9c5b901ad 0x1c8c06b41d5838a 0x7660e28a3a83af 0x82a0edc1c506ed)) (q (w 0x7140d141df838a 0x7c60e289dc8347 0x35a0fec1c50d9d 0x111c06b41ff8f2e) (w 0x8164f380d68407 0x622104c1c5169d 0x159406b4189838a 0x8460e282cc8417)))) (q (q (q (w 0x35a0abc15701ad 0x71410a421985e2 0x4f609e80d6842b 0x35a0d2c1c50349) (w 0x71400f421d8fc6 0x87e0e2827c803f 0x35a0a1c1c50285 0x15a406b41c58f12)) (q (w 0x35e1c280d68447 0x163a12bc97b0cd1 0x206c0b0426f9036 0x54c29d427d83ee) (w 0xcac00241538a7a 0xabc146813c800b 0x4f6043841f08be 0xabc15c802f03ad))) (q (q (w 0x21c04b865e805f 0x1dc4d588708503 0x1bd41ec834514ca 0x3ee1ca80fa850b) (w 0xac4015c02b0f69 0x21c04b865f0516 0x1a1433a82e10e86 0xa26342886906aa)) (q (w 0x2252146c0931525 0x62421b428f868a 0x6261ab84d1011e 0x122c32481df13a9) (w 0x26d418a840f0cb6 0x15da148c5410e7a 0xe5c1c883c7052a 0x6c129429385ee)))))) (q (q (q (q (q (w 0xd2406282af043e 0xe8c4aa8265011a 0x94e1a28704811b 0x3a14ac9610411) (w 0x3e14586e51072 0x1dc37282d10025 0x25c109401384a6 0x258404c4077939a)) (q (w 0x1de1a2801300ee 0xd5c12880b9001d 0x32c0478083008e 0x84a007c253068a) (w 0x1dc0428093139a 0x2874161400f801e 0x1c641eb83550562 0xe7c0038025000a))) (q (q (w 0x3e009800f0752 0x4e117829703c5 0x11e00086e10cfd 0x7f403bc38d0f09) (w 0x11c34486f30d0e 0x11e1328463035e 0x142c0f1c7850d0d 0xe3413284630872)) (q (w 0x9940a184db0f06 0x4342414388c6 0x126439941fd8cfe 0x18c40a689310d12) (w 0x946000867f14f2 0xf8407e8405119d 0x1a240768175022e 0x62c0d7875f0bf6)))) (q (q (q (w 0x29e4318814d04a2 0x9ba128c0010cfe 0x7d40fc81c1022e 0x2b4100891d044e) (w 0x139424c89970c62 0x15142a186870d12 0x23c000867f04a2 0x23cc50c40ad8d0a)) (q (w 0x278c0cf88e484a3 0x133c0df81c10a7a 0x6142ee419f8dee 0x19ec08a85a1021e) (w 0x7b4334410f815a 0x1a2433e853f12f6 0x5340d7875f0eea 0x62c31880010cfe))) (q (q (w 0x4542d086850402 0x1a220c2c10f0d0e 0xca442241bf9336 0x1a1c0c2899b0d12) (w 0x19fc08a85a1021e 0x2b433d86850002 0xa842b98ad4821f 0x1a14100810f0cd2)) (q (w 0x19ec000867f087a 0x1fa2087c685015a 0x6fa0c2c53f0482 0x43e3428201021e) (w 0x19f44f982570d09 0x19fc056867b14d2 0x14fc08786310002 0x1fa2129c6850d12))))) (q (q (q (q (w 0x19fc129849711b6 0x14fc08786310002 0x5343d886850d12 0x433f810f0c62) (w 0xba433e410f8d0a 0x22c2ee4253821e 0x95e33483230ff2 0x1a1c056867b008e)) (q (w 0x11e3428253021e 0x11c31882a104ad 0x1a14087868704a6 0x11e29180ad0cf6) (w 0x2b63548b870c79 0x1d141588287076d 0x43e1328083000e 0x122c129c26d0d75))) (q (q (w 0xd4400fc01f08fa 0x118c08780090a46 0xd1c26882650572 0x43e04180070e8a) (w 0x1aec34987870bcd 0x99404781d508c6 0xd1c003810f018a 0xb841de40c58106)) (q (w 0x31604580c484af 0x4c426285630c59 0x9be0e681c9025a 0x13341a881890a29) (w 0xa5e42286a88313 0x62414ec47d0975 0x43c18b8265018a 0x224c01240c58a46)))) (q (q (q (w 0x9941d183a900de 0x20c109805512aa 0x224a037c0c5011e 0x117c279410f865a) (w 0x251c06d81048313 0xcf4012837b0702 0x1bc18280370066 0xb8404780830426)) (q (w 0x1aea082c0c512aa 0x179c34980510f0e 0x57c0bb80e68547 0x13bc52a803b0fee) (w 0xc2418582970d7a 0xa8c16283070d82 0xc5c08282b508c6 0x1bc02a81890a46))) (q (q (w 0x255404780830426 0xee13280c50116 0xac423182870545 0x154037803b0572) (w 0x99429180830426 0x3144aa808f0116 0xd241a380088077 0x15601b85ee8013)) (q (w 0x43a062c1a70bcd 0x1e1435d40e780a6 0x172c01e80d4820b 0x21c109415f8076) (w 0xa1c1404189812e 0xe8c00282b1102a 0x1cc2140c15f04ca 0x89c11786bd0232))))))) (q (q (q (q (q (q (w 0x53402481e70b56 0xcc31e80d1014a 0x135412a8a9b006e 0x4f44aa80970d52) (w 0xa0404386850562 0x1c1d1800f000a 0x57c01d85cb04ca 0x1cdc2a8863c8067)) (q (w 0xdc01c8357067e 0x172c3cc868504ca 0x1c0eb82710076 0xfe4242817a8073) (w 0xe6448387f9019e 0x35428b80430d76 0x1a4c357865d085e 0x6b405281e481a3))) (q (q (w 0x3440de818f0c7a 0x5ee5b086a681a3 0x26c05281d10c79 0x1fe435d80cf039e) (w 0xc5c2f386a901a2 0xad415881a708be 0x1c3cc86850072 0x57c01d85cb04ca)) (q (w 0xd4401cc0330d26 0x1af451386f881a3 0x66404b83f9078e 0xffc18f8a2e831f) (w 0x5341fc83c1141e 0x2d2c0a681670086 0x10c4028888c8087 0x1af420f845f12d6)))) (q (q (q (w 0x18f40218a5f0d52 0xe343578265031e 0x172c01986930072 0xa2438540338076) (w 0x10e0c488d30c7a 0xe414d80330d0a 0x2d9432f403381a2 0xe646c8087012e)) (q (w 0x99401c85050d75 0xe623e838d02be 0x89c35c85790d79 0xe40ca843881a3) (w 0x197a01cc03304ca 0x654019418f821e 0x21c04b818e837b 0x241c062418f91b2))) (q (q (w 0x25042d5818f0d76 0x26fa062c38d08fa 0x1a4c1c686c11012 0x153440386bd034e) (w 0x16aa0c7c693071a 0x21c4f4865f021e 0x218c0c788d9012e 0x117c0af8265018a)) (q (w 0xec2e581bd0072 0x10a01cc2810d26 0xa6c01c8685068a 0x27c3d9817a8073) (w 0x69c2f380cf0d6a 0xec2e586af0cba 0x10e01c87990d0a 0x27c23d87b30d4d))))) (q (q (q (q (w 0x81c0688054818b 0xa1c3548009043a 0x1354268827103ae 0x144aa82b1027a) (w 0xe402186930746 0xec13280070066 0x213c35e403382be 0x10dc23e82530522)) (q (w 0xc3414682130042 0xd2400f8009050e 0xac4019895509a2 0x1415c845f0d52) (w 0x9940af86930746 0xe341d58104803f 0x7e0198693003e 0x861c681050065))) (q (q (w 0x1aec357865d06f9 0x7c01087990d0a 0xd72010c03b0b96 0xf1424d827b08a2) (w 0xec5b585ca8073 0x15618b82968087 0x1af415a82b108be 0x1e6446c828f0506)) (q (w 0x346010815f04ca 0xec087c0cf0b95 0x1c020afc09b027b 0xaea0bdc3c70932) (w 0x28f41fc83910072 0x197407885e716c2 0x278c54c810d0d5e 0x7c27787f70482)))) (q (q (q (w 0x8401981db0d52 0x18f42a9847b02be 0x1974021809f014a 0x344342813d0146) (w 0x2bc2078c03b0b96 0xf1c086c4991442 0x4f423d80f10d7a 0x7c02186af0cba)) (q (w 0x34434281db0d52 0xec2e580210066 0x15643578af081e3 0x242c32e80430686) (w 0xefc01081db0d52 0x7c068868501e2 0x4f601d85cb0066 0xbcc0d58a890349))) (q (q (w 0xed424583fd062e 0x29431e8a130482 0x1af409e80a10136 0x15643578265021a) (w 0x242c32e80430686 0x8401981db0d52 0x34434280f1077e 0x7e01d85cb003e)) (q (w 0x4da021c1910405 0x60425a40a18282 0x4ec0e140d1838e 0x6440e881cf02fe) (w 0x436118868281e3 0x24209bc0010add 0x542a180f901da 0x19240008858802b)))))) (q (q (q (q (q (w 0x144c4a28aa68123 0x12e207cc3ab11ae 0x12641df8411062e 0x144a09ec4bf0277) (w 0x5062778acd03b2 0x5c240855904b5 0x2ada00bc42b0852 0x16a20afc7bf0d72)) (q (w 0xc1c51f417f8932 0x9bc3bc82788303 0x13140d881b30262 0xdaa0c7c1c9039a) (w 0x24c41ec81ef0da6 0x176448941a58a86 0x449881a503de 0x1af425f86a8834b))) (q (q (w 0x5fc33f41b18d0a 0x1dd20dec22f0002 0x149411381f3035a 0x524240856111ce) (w 0x34c2ad895b028a 0x191c340849916ce 0x19f41238573037e 0x11c2df80010cfe)) (q (w 0x6fe5838250835b 0x6b439684630cd2 0x27cc3fe8668838f 0x6b40e386890932) (w 0x1c7a0d6c0010cfe 0x156c06981490b0a 0x19a40a1867d16ce 0x12e4191831f0636)))) (q (q (q (w 0x19fc24c86470d02 0x9fc44e41c78002 0x34c0a7816b0ada 0x19a40a1867d0ab6) (w 0x8ac11883230636 0x19fc24c852507fa 0x12e20b5c6810002 0x12640e3816b07ea)) (q (w 0x1d720b5c0010cfe 0x6120a1c6690286 0x1a240a183231576 0x50e0d6819102d6) (w 0x19fc01f884f0d11 0x50c33d83ab0002 0xfc227867c807f 0x51410481fa807f))) (q (q (w 0x14842aa80f7044e 0x25540f886691402 0x13c433e849912c2 0x1d2c34484cd09c6) (w 0x20c4374850f146e 0x19fc1d5803f08fa 0x151402385bf0002 0x218201fc1430cf6)) (q (w 0xfc0a1867b0322 0x17ec1f08070807f 0x19fc0a681bd0d12 0xeac01f86310002) (w 0x19f42ad82468287 0x19fc0a680470b7e 0x19ec01f86310002 0x118c3f941438286))))) (q (q (q (q (w 0x11c2df81b709ba 0x5340de86890a7e 0xfc31880010cfe 0x6e421c416b8286) (w 0x9401a848b04c2 0x137455c897f098e 0x2aa20c2c53f08c6 0x61412188bb039e)) (q (w 0x5ac2aa86690a7e 0x5340de86890286 0x19fc2fd803f0c62 0xfe02385bf0002) (w 0xd401283bb0351 0x25fc263816d02ee 0x13bc00088cb1572 0x124c0bc41438a7e))) (q (q (w 0xfc342416b83a6 0x5de23e82f282db 0x1a3433588470b45 0x2bc42d41858d2e) (w 0x1ebc28740af8002 0x18d401d862e8353 0x2464378090835b 0xd144e380230e31)) (q (w 0xfa401240238516 0x150c07641b987c6 0x6f6000873881db 0x1b720e3c1110829) (w 0x1c0f441d98232 0x7be23784a483d3 0x222a101c0070e35 0x40a9421d8492)))) (q (q (q (w 0xa6250802882a7 0x47a072c3e701c9 0x3c108411f8262 0x10d40c6813e8423) (w 0x12a40a9413f8862 0x2d41b741538486 0xd14469828c831b 0x53c00c825c8487)) (q (w 0x9dc501855502d2 0x84a124c7c7009e 0x2de52380df016e 0x2de05b84e90425) (w 0x37e1cf83a912d9 0xd143da897d0465 0x25c04385f28467 0x7e429884de84a3))) (q (q (w 0x24ec100836d14ea 0x94e4be80010176 0x956000846709b5 0x7d411f853113a5) (w 0x2ec1008a7903ee 0x24c173423f8002 0x1a2a12dc5fd07da 0x118c0d3847d089e)) (q (w 0x4ac37983b90dd2 0x134403b835684bb 0x118c1328b7d06ca 0x21410986510d16) (w 0x13f434981a70126 0x47e114811e84c3 0x2814137c4c50391 0x12740a78abc84f3)))))))) (q (q (q (q (q (q (q (w 0x53c1378442829f 0x8ca0a7c27704f2 0x53c33d42338176 0x1a34347864b0466) (w 0x1a2c01d866b0002 0x18cc10086230ca2 0x53e34986330482 0x283c481811f0abd)) (q (w 0x1d0c0a7411f83c2 0x50e46d8142829f 0x1e32050c3450141 0x205c4478497098a) (w 0x95c15841e1829a 0x28b44e3825f06ae 0x8ce1478345124e 0x17f4119828b03ad))) (q (q (w 0xae145802a83af 0x1e720ebc1d704a2 0x1944345826508c6 0x25ec57e42338cd6) (w 0x19ac11986950a7e 0x139c09780608467 0x1ef432685050946 0x51446a406188fe)) (q (w 0x126431d8473077e 0x210c463857884a3 0x2a6c4ab821284af 0x1ed4138889c84df) (w 0x644063825084f3 0xa061a2894284ff 0xde01b81a10c65 0x1df40fa819b02c1)))) (q (q (q (w 0x148a060c1c10182 0x1384231868b0e96 0x18cc01d82388337 0x66e0cd82010316) (w 0x1a5a0a7c14f0a45 0x53c000868d02de 0x724262819b0cd6 0xaea0a7c6930a46)) (q (w 0x293c24282c709ea 0x5fc23a877882df 0xc33984990a3e 0x7541ab400396d6) (w 0x18fa0cdc46304ca 0x920d0c6ab0fda 0x52a0eac09d07be 0xe7c002414b825e))) (q (q (w 0xf7401241f58826 0x7d60fa84168473 0x18040fa83dd00b5 0x7d60a7867a80b7) (w 0x13344e5892b06d1 0x92141c5390a76 0x1702143c335065e 0x1420c41f583ea)) (q (w 0xa361df8a988513 0x782034c06902c1 0xdac1b784cd04e2 0x6760ce816083c3) (w 0x40a05bc82b016d 0x704071897100d2 0x71c14c82630426 0x1a6072806b004a))))) (q (q (q (q (w 0x1ffc012829904c5 0x2f4109805700be 0x17e07280690186 0x20bc50d80310339) (w 0x18fa018c0b30216 0x8c4d440698482 0x8e00389c70372 0x84a071c0070509)) (q (w 0x10406a40e5811e 0x2c2020c5770366 0x12440ef40b1868a 0x1bc429f81b90282) (w 0x1c00086e900e2 0x9421083c28207 0x25f44e38799033b 0x82410f80990502))) (q (q (w 0x22c2e541c1868a 0x1754042800c83bf 0x1cbc0ef400d868a 0x84328869e84c7) (w 0x13f42f382630043 0x2004328866c84c7 0x21cc1f583e51616 0xa161c680070762)) (q (w 0x97c48683e50049 0x1c1a283b110e6 0x1712142c38d050a 0x170a147c5e10116) (w 0x181c2e74291869a 0xa661f58602852f 0x96414787ab0522 0x1c00083b110e6)))) (q (q (q (w 0xe341cc8263050a 0xa163c8867484c7 0x90c34f83890c79 0x179c3978243803e) (w 0x1cbc14a88c28547 0xa5607483450196 0x7c34f823d06ad 0xa8c14a86a90e5e)) (q (w 0x48211ec38d068a 0x19cc25d84b90936 0x19d432e82958646 0x9643d5869f003e) (w 0x2c41cb83910d52 0x22c4b085e706ae 0x172c131838d068a 0xa6434c40b1847a))) (q (q (w 0xec443982590ba2 0x6e211ec0070002 0x13bc038853f0776 0xe3411e41b9800e) (w 0x1de42ad423d8162 0x18fa151cb6701a6 0x1e6446986a114d2 0x22c2e688010cee)) (q (w 0x6a2154c345088a 0xd14277853f0372 0x1e6446983608353 0x6a414b88010cf2) (w 0x6e60748345088a 0x9c444e85710521 0x119c27081b712ae 0x32155c2990002)))))) (q (q (q (q (q (w 0xd145c382ab11a6 0x21cc4b0808b088a 0x6e407483450762 0x36003838d0552) (w 0x1a8414a82650ced 0x21cc1cb83910e96 0x341c686610bd2 0x1a8c13286788373)) (q (w 0xe44439874b052a 0xe342f58665072e 0x119c1078634852b 0x2e1c44e82990002) (w 0xa2c13888730762 0x20c10980b90f6a 0x1c1c6834512c2 0x41a289610382))) (q (q (w 0x6e41c68103052a 0x8f40588263001a 0x8fc26a8252801b 0xe8434640b18176) (w 0x40e14c868a8173 0xda0dcc2110d15 0x1a5c24c82790192 0x6a414c82110372)) (q (w 0xec44398961088a 0x1c00080b9068a 0xde006838d0116 0x32634687ab0205) (w 0x1a3412d88350d2d 0xf6c1df812b0002 0xe3401b80070762 0x2bac12b4037801a)))) (q (q (q (w 0x2c0604103845e 0x19cc0c7400b8002 0x1e6412f819c8183 0x82404c828112fa) (w 0xd144398961043e 0xdc1c6819d8002 0x96400080c8806f 0x32600383b110e6)) (q (w 0x3220d4cb870ba9 0x341c68037131e 0x84c135823a806f 0x326049808510e6) (w 0x1a4c0dcc5110ca9 0x1af2006c037001a 0x1dfc0e040378dc6 0x1c1a2835712c2))) (q (q (w 0xf441eb81288383 0xd1404988d08253 0x8f600383b08477 0xae400e875b0871) (w 0x1d6433a401d84d2 0x7c1c4869e847f 0xda40c087c484a7 0xe94028871912fa)) (q (w 0x271c129863d0382 0x7c34f86510d76 0xd14349800d047e 0x194435d4181800e) (w 0x90c0c041c18d3e 0x6060068693047e 0x1c620e7c007039d 0x1c386423f800e))))) (q (q (q (q (w 0x94e00387be8487 0x86a12bc00711f1 0x1c4ce421b800e 0x10e003804284c7) (w 0x22ea134c00705cd 0x1c080426b800e 0x236003808c8203 0x1c2017c007005d)) (q (w 0x1c0784071800e 0x9e6003830081e3 0x9ba0afc00702bd 0xd140644007800e) (w 0x11aa064c1810766 0x6045328a631632 0x4a411d865484df 0x2b211dc181075a))) (q (q (w 0x8241ed824311a2 0xd140718a650d7a 0x2b600681050302 0x326056826f0192) (w 0x2b4328823b0d3d 0x60400780c90d76 0x165402880d8815b 0x1a7a064c34512fa)) (q (w 0x10f401b40d98076 0x1a4c33a80ad0d52 0xefc04781e881c7 0x19d419180e307f6) (w 0x38e34980ad001a 0x1aa40568103006d 0x1d4408086ba806f 0x7c01181c08207)))) (q (q (q (w 0xdc31e81030d7a 0xde07186930bce 0x18f206cc38901b1 0x38c01b80d913da) (w 0x77a01bc1b9015a 0xde05680370196 0x282056c7850b99 0x3660be80a18a7e)) (q (w 0x16dc063c0c70191 0x38e00085c5170e 0x407180d90b9d 0x1bcc21e85ce81c7) (w 0x42e280e308ce 0x3409280ad024a 0xbd444440ad806e 0x32404d856a81c7))) (q (q (w 0x2b401b80010cde 0x40c063862e8207 0x31e056874f015a 0x5f437980a108cd) (w 0x31c3c286768143 0x6f2056c00d015a 0x96c0ce86c107da 0x4a413440c7806e)) (q (w 0x92081ca650756 0x4161eb81290752 0xeac094c7690255 0x5f62e08105047a) (w 0x170c10883f10255 0x17042e7813702fa 0xdc056800d1002 0x19ac5c3808082fb))))))) (q (q (q (q (q (q (w 0x5f4000866f0cf2 0x282040c037015a 0x2b404080c70002 0x6940db40a1806e) (w 0xf642a1828309be 0xdc04080a10002 0x190421e86368103 0x3242a440a18002)) (q (w 0x2ec1078a7908ce 0x28600087430142 0x18cc05d820104a1 0x2843468697170e) (w 0xdc040898f0002 0x160a050c0810dc6 0x1f6c08a89471056 0x2b44c7866a815b))) (q (q (w 0x18bc05d8201108a 0x19bc0578679170e 0x2d40f040ad8002 0x1464000866f0e92) (w 0x28405680b10c5e 0x18d2040c0370102 0x256440807f012a 0x80c11f83071351)) (q (w 0x9943cc8b3700a2 0x672050c345112e 0x1ca4486844500a2 0xdc04080ad868a) (w 0x2c60078696815f 0x1522063c7750d45 0xfcc4bd84630142 0x1d2c05686a08143)))) (q (q (q (w 0x20400680a10ed2 0x28457940ad806e 0x28601b8081015a 0xdc00680af0251) (w 0x20405080b10142 0x1aac02c856a8143 0x14643c280010c7e 0x28445581b71336)) (q (w 0xec02cc037001a 0x40431b40a18102 0x1a6432886ab0712 0x2e1c06340ad8002) (w 0x271c31f40af835e 0xd6414d8641012a 0x5cc4574095815e 0x9444b181010d46))) (q (q (w 0x11401280950402 0x11605680b502ba 0x1a8c3ba873b0ab5 0x3c319409584a2) (w 0x28402280ad015e 0x11601b808100b2 0x11405d82010129 0x20402c80a1015a)) (q (w 0x8c3554045806e 0x25600086990ca2 0x25405a83ed03c1 0x1944011863e812b) (w 0xbaa04ac0950c6a 0x254100899b0f0a 0x20402c80a1008a 0x109a006c037001a))))) (q (q (q (q (w 0xe7201bc2dd05b2 0xdd41e68045846a 0x1e4c13b84bf0156 0x1a14357865d0cea) (w 0xdd41e3804480b3 0xdc2ba8af6808b 0x25613d889c8103 0x2540228b730101)) (q (w 0x1a7c20e80d3006e 0x76c3548059003e 0x1a14357865d0d76 0x72201bc6bd001a) (w 0x2ac1ba80418082 0x19743548277097e 0x3433a86850d5e 0xb7428040458b96))) (q (q (w 0x19741ba804100b3 0x19d435e84e50d5e 0x16627280588103 0x30c0fc82270d8d) (w 0x179c0d5844502b6 0x18f402c80410726 0x1abc32e8081131a 0xdc02285cb0cea)) (q (w 0x13f401040418d7a 0x10601b80410043 0x10424f83cd1049 0x3434286bd006e) (w 0x19d432e8248806f 0x1aec0ed86a90b96 0x19d4503800d0d0a 0x1aec0ed86a90932)))) (q (q (q (w 0x10635e800d0d0a 0x147c24c81eb0a41 0x34c357865d0aea 0x25435e801f0d3e) (w 0x1a1435e801f0d3e 0xc8425b4045801a 0xcdc538896880b3 0x1a4c1d580590b56)) (q (w 0x1a7c24082cf10f2 0x1af424c8045003e 0x3434281db0d52 0x1aa45b986bb0082) (w 0x1a1435e86bb03b6 0x6410e4041801a 0xdc3b48040808b 0x123c17940378d7a))) (q (q (w 0x294087404180ca 0x3434285cb0c7a 0x1aec010835e80b3 0x1a1435481db0043) (w 0x2c9c33a4065801a 0x146a040c00d0d0a 0x26c20e83bf06b6 0x22cc23d40a18482)) (q (w 0x71c22240ab8576 0x16ac088806b0c92 0xdcc1c885e70f82 0x1a7c357865d0156) (w 0x1a1401c809b003e 0x12ca035c3f9001a 0x120418f8a13165e 0x904050806b059e)))))) (q (q (q (q (q (w 0x1a1435d84ef019e 0x20400f869f001a 0x33c23d845a80d7 0x1a7c035842d0272) (w 0x1abc32e8081003e 0x164032800d0d0a 0x16457f80370b96 0x1e82010c021006e)) (q (w 0x12ec25c81090936 0x1af41e38284806f 0x2b7a02cc00d0d0a 0x20c0724065845e) (w 0x7e00f8afa80d7 0x157c4b2405980b2 0x15740908587025a 0x1fe425d89f3063a))) (q (q (w 0xf140d783230eea 0x1abc32e80818782 0x19d431e80590a32 0x19d43c8800d0d0a) (w 0x27cc2778b2e8107 0x20c19187f90d76 0x19d4479867500b2 0x16404585e680b3)) (q (w 0x249202cc01f0042 0x20e04e84191402 0x82050c0e30a05 0x2ae02c8693022e) (w 0x68c354813b0361 0x2ac02c86930d0a 0x2b633a86bd001a 0xd5c0ad82270f01)))) (q (q (q (w 0xefc0d886c700d6 0x1aec2a384130106 0x1643498655015a 0x1af400680ab0042) (w 0x1da435d40838cea 0x1a4c041838d0756 0x8405986bd00b2 0x91437340838caa)) (q (w 0x10440358067154a 0x2cc08b81070216 0x2054036806a8157 0xf8412080310156) (w 0x1a4c0108083022e 0xa1a02cc65500b2 0x1b6209841907a6 0x7c010808b00b1))) (q (q (w 0x17ac3c985da803f 0x168c3c9859e8043 0x177202cc5a10b5e 0x1902041c6890ea2) (w 0xc33740ab94de 0x28c3c986430ce2 0x1b6c00080cf013e 0x20c4718020815b)) (q (w 0x2b42c540b1801a 0x2b600f800d007e 0x2d60fa88010cd5 0x1a1a056c00d015a) (w 0x2c430540838106 0x162c0068083078e 0x27c05180028107 0x19ec051c0cf0007))))) (q (q (q (q (w 0x1a5c346864b0d1e 0x34056808303ea 0x162041c01f0002 0x53c1e381150f82) (w 0x2b6041800d008e 0x1ab413b804d00b1 0x4023814f0cf2 0x7c041800d015a)) (q (w 0x11a02cc083022a 0x202056c00d0f26 0x1e4435b80cb042e 0x2b0c01e82a48163) (w 0xc8c05886410402 0x8405686ad04ee 0x34023801f0002 0x13a411388428043))) (q (q (w 0x18bc1008ad100d6 0x19bc33c83c7170e 0x400680470042 0x20c023814f003e) (w 0x7a010c00d00b2 0x2ae40284059837e 0x82041c2410282 0x14fc294405980b2)) (q (w 0x20c31740ad89de 0x402c85bd14de 0x3401f80210a7e 0x50c12a4083803e) (w 0x29e402c862f0cde 0x8429f80010106 0x16600680b5003e 0x20e006880b0d0d)))) (q (q (q (w 0x202058c7f90b99 0x8428c87911102 0x20602c808300fe 0x164040880b0c7d) (w 0x440586aa8103 0xc8c59380b08177 0x16b2058c0590106 0x1a4018804d022a)) (q (w 0x9dc0008791077e 0x16404180210176 0x7c04081dd0162 0x67a018c3230ff2) (w 0xefc55182410166 0x3459385dc809b 0xf14116816e8103 0x12ec3d480a70152))) (q (q (w 0x25740a681e50f22 0x178419185e30bae 0x20e0d785e90002 0x13610080010099) (w 0x1e42053c94700d5 0x16c404185d5009a 0x3401885dd0102 0x8602c8021003e)) (q (w 0x16433b87870bb5 0x3405a40218042 0xfc0f140218042 0x1a1c1cc801f001a) (w 0xc600f800d007e 0x1362e7803b015d 0xf1c35686410156 0x11ec5b840598002))))))))) (q (q (q (q (q (q (q (q (w 0x29bc31c80cf16d6 0x194356408180fe 0x132032c01f0002 0x7c02c8065170e) (w 0x16dc3a581ac809b 0x20414d804d00cb 0x84018801f00b2 0x1660db899a809b)) (q (w 0x32c00f8a6f0c7e 0x1a640a6811e8103 0x429f897b1102 0xec3504083835e) (w 0xe2404180a98b9a 0xa6c0408065003e 0x1360188021009a 0x2604032cb610189))) (q (q (w 0x2065b580cf1102 0x20e35182a10b9d 0x2ae2e2803b0d31 0x9ec18f80d10e3d) (w 0xe1c25c822b0982 0x210c24c8b730dde 0xf1c45a810d0156 0x85c000874b0106)) (q (w 0x2722040c01f0102 0x2204032824b049e 0x33c0e680d502c6 0x19600f800116d6) (w 0x14fc3798a790df5 0x1943a5829b0152 0x84026801f0102 0x28a018c7870062)))) (q (q (q (w 0x42f085e30bae 0x14fc4bd80ee809b 0xdf42f4804d0bd6 0x177a026c5e30bae) (w 0x6bc2d8803b0eea 0x14940a282ca8077 0x17ac1e384990ab6 0x42f085e91336)) (q (w 0x9cc15085df0402 0x16c401d85d50542 0x1774010801f009a 0x1a5a018c031001a) (w 0xa6c11980cf0006 0x4346868f0c96 0x7c00681f50cf6 0x752001c0210062))) (q (q (w 0xa1c20b84190752 0xa1c4cf4021813a 0xee2a180ed0063 0x18c2026c0470b7d) (w 0x752032c00d0e86 0x2062098419053e 0x190204eca6f0c6d 0x18e42cc80a30076)) (q (w 0x7c03f8a6f0096 0xec537862e8077 0x7c0008065013a 0x304334403b8006) (w 0x3432386810cfe 0x213a032c01f0002 0x27624c8b7305aa 0x19e4054c65b02bd))))) (q (q (q (q (w 0x1fac0f882f5013a 0x19bc576866d0756 0x1d2c33988010c86 0xfcc000812b0a8a) (w 0x196032801f0196 0x2c745368a771461 0xe4c1cd86730392 0x19bc057c78516d6)) (q (w 0x19440086430ce2 0xc01d801f0002 0xa7c143833a8077 0x36c50884191402) (w 0x42e283ab10c2 0x202032c01f0a8a 0xeac43081b701b6 0xfcc00f812b0a8a))) (q (q (w 0xc601885928103 0x4058c7430c6d 0x12145128386816b 0x8ac2728501090e) (w 0x8205dc91d0462 0x85c05d4021822e 0x293c11487a88183 0x127428185010726)) (q (w 0x223c40b84bd0936 0x26e405040c5829a 0xc5c19d838d0976 0x1cfc01080fd0826) (w 0x862a1811707c2 0x28619382a7031d 0xa1c1d48239082d 0x1b62a1811b00da)))) (q (q (q (w 0x3b403680a10b31 0x30406285b70c82 0x220410b80b504ee 0x134001801f0102) (w 0x19e2036c00d0076 0x16f404089870042 0x4036866f0c5e 0xec10b8003003e)) (q (w 0x27405485ce80db 0x108c0f882f50ce6 0xeac26d84670fd6 0x4ac2a289f900ca) (w 0x13410b83f30002 0x7da032c01f001a 0x2cc035802d0ff6 0x42e282011006))) (q (q (w 0x20613b80ba805b 0x150c07680a10061 0x7c44080810b9e 0x27610b800d009a) (w 0x24c405080a70b5d 0x2204040809d0402 0x340268217005a 0x2da016c065003e)) (q (w 0x20616b81170166 0x24c433c891d044e 0xb433785bd0402 0x7c000806d00ca) (w 0xa22016c03b0006 0x6dc23180db024e 0x15141d5886109b6 0x7c00183f30256)))))) (q (q (q (q (q (w 0x1bbc573403b805a 0x1f44028a0909c6 0x28fc34c809900f6 0x103c1df89330e96) (w 0xeac093821f000a 0x27ec4fc800d0536 0x42a2897b0842 0xec032c003003e)) (q (w 0xc00f83f30256 0x261c351403b805a 0xa4220406d8c6a 0x1904262813114da) (w 0x7343398b1d08d2 0x9b405887430392 0x6dc3c289310726 0xa603f80010196))) (q (q (w 0x1ee231806f06cd 0x170c2a1811700b5 0x194401480ab00da 0x7c03d801f0002) (w 0xa601d802d0006 0x118c3c2838d0119 0x34023867d00db 0x1b203ec651003e)) (q (w 0x405586990196 0x2644536406d8ca2 0x6cc5178443087e 0x7243398469098a) (w 0x2dac3c283930736 0xc441bc80e0813b 0x102c06f8b7d003a 0x23400282af0802)))) (q (q (q (w 0x118c1d1826512f6 0x20200ec4990542 0x89c00e85c30402 0x194404e8083123a) (w 0x2bc42a401d80da 0x25ec53c869b0c9e 0x1b400e85190a86 0x7c016829b00fa)) (q (w 0xec32880290006 0x6c1bc8098803b 0x18ac15c80250622 0x14200840b0752) (w 0xe8c132897b011a 0x108c124401b88c6 0x176c2eb89fb08ce 0x1962014c0010bc2))) (q (q (w 0x106420985eb053e 0x27e406d806b0352 0x21842a280010bc2 0x6dc0328028805b) (w 0x21841d5802d0b62 0x342ee83f30256 0xa600e8003003e 0x17ac4988021036d)) (q (w 0x42f081a900f6 0x7401482730bae 0x922010c01f0006 0xb600085e10bae) (w 0x80449880bb0bd5 0x175c13b802d0b62 0x42f086510bc6 0x176c037801a805b))))) (q (q (q (q (w 0x342ee8021005a 0x74014800304e6 0xfc3434003803e 0x2cdc07380248037) (w 0x9200ec259038e 0xc5c5be4021865a 0xa6132844507fe 0x1e4c35688f300e1)) (q (w 0x1d2c34c402d8002 0xb433780930336 0x28a016c0010772 0xee1e388b512ee) (w 0x11f401fc4970969 0x14fc37482410fd2 0x1ae33c862f00cb 0x1242d7801d0ba1))) (q (q (w 0x7601d86a31486 0x86c26a815512e1 0x13bc29f805900e6 0x24c222819b003a) (w 0x26c052803b00d6 0xee40168b27019e 0x7c006801b0006 0x5c0b4401d8196)) (q (w 0x1a8420e81330396 0x111404980270336 0x1aac59386770cc2 0x118c01440178002) (w 0x1a4088805e804f 0xc00f8001001a 0x1242d680298c7e 0x1a84099856b02d2)))) (q (q (q (w 0x1afc00b838d004e 0x2c9c33b800302f6 0x3400d80010d56 0x24c0cd4017803e) (w 0xa44f485ac804f 0x5c052803b0d7e 0x743558b270cee 0x3400f801b0002)) (q (w 0x2a7c0568696802f 0x76000868d04ee 0x256c0a48b7308f1 0x4cc5b380950ab6) (w 0x97401386970d16 0x6c325801d0cd6 0xee400680010d1a 0x111200ec01f0256))) (q (q (w 0x6141df81110792 0xa6c3468519097e 0xa403286968053 0xa609583b90002) (w 0x9c34588c10545 0x27c31980290cd6 0xee400e809b014a 0x1a34325868f0256)) (q (w 0x6c0018001002e 0xa3a00bc01f001a 0x3a414b401d8002 0xb604585bc8053) (w 0xb4013874b0521 0x5c00183b901d2 0xa74374402d803e 0xb43c983230052))))))) (q (q (q (q (q (q (w 0x7c00d80030772 0xa6006801703ea 0x5c014808b0b99 0xfc12940178006) (w 0x1bc4374822108fa 0x28040f840298a7e 0xecc42887eb01ee 0x213c579402d8a8a)) (q (w 0x3dc418847d0052 0x119c09380050832 0xecc0db89fb005a 0x151400083f30172) (w 0x5c00888610196 0x119a014c01f0006 0x22c4fd802d1046 0xa400885450002))) (q (q (w 0x5e001801f002e 0xa600688010cd1 0x19f4016c077004d 0x7c006802905d2) (w 0xee00b84fd0006 0x7c0008b270cdd 0x16635a82ba807f 0x17e1e083c501f6)) (q (w 0x19659386430ce2 0xe407d818300b1 0x2c9c338864300ca 0xe601d8017007e) (w 0x4352865300bd 0x1a641c68026807f 0x401f865107f2 0x9c2648760807f)))) (q (q (q (w 0x93c327824d087e 0x1944234837d0496 0x7c01d8039007e 0x92201cc0170006) (w 0x4346864b0ca2 0x3433d82610cd6 0x7c00180170072 0x3ec2b38a3c8073)) (q (w 0xee32882770646 0xe5413b8323006d 0x85c01d812307f2 0x7201bc5c70646) (w 0xdc2de401d81d2 0x22c00b800d009a 0xe400681f5003a 0x170a01bc003003e))) (q (q (w 0x6b42db402d805a 0x22c328802c8077 0x5c001801f006e 0x5d4344402d8072) (w 0x4006867f130e 0x5c001802d003e 0xe60ba85ce806f 0xfe00085c5130e)) (q (w 0x29449889790985 0x40ee8037036e 0xde065801f005a 0x2c2c0a2821503f5) (w 0xefc1ea85c9004a 0x95c26c84e880b3 0x18c020813f0c8a 0x9458584d10832))))) (q (q (q (q (w 0x19c2998091050e 0x30c02585a703b2 0x1a6404982130226 0x2141d6866f0c6e) (w 0x7c000802d0006 0x10600b8651006e 0x44c09e86650491 0x12e0ba83ad0ca2)) (q (w 0x22202fc9e90b3d 0xeb4061871100b2 0x89c02f80598226 0x194433680cb123a) (w 0x17c0ba867880bf 0x12c31780930426 0x5c01b80290082 0x7c0168003010a))) (q (q (w 0xde2a182548053 0x164a01fc08b007d 0x247411380591346 0xe432885c30932) (w 0x2142db80930426 0x7404585bd007e 0xb400f80170052 0x2dcc527401d8006)) (q (w 0x8c405d80ff04f6 0x193c34d891d0456 0x5dc13640298ca2 0x1432c80f504be) (w 0x150c076801500b6 0x19f434c80290d46 0x400680270ca2 0x7c00e8445002e)))) (q (q (q (w 0xe001802d075a 0x9f2006c8610255 0x408b80b31292 0x5b434340158402) (w 0x761998020802f 0x2a7200fc0030a45 0xc0cc86f9012e 0x9e00181a68043)) (q (w 0xa2c231802b0569 0xa600182650312 0x4ac00f81250b99 0xae35d80290cee) (w 0x64404b800b000d 0x406c402d8332 0x10f42e240398052 0x40c2e0403f8002))) (q (q (w 0x16f401c85cf007e 0xac00f85cb0052 0x106019872e807f 0x247a025c03f0006) (w 0x324317809b045e 0x433c866f04fe 0x49400180390052 0x248401686328073)) (q (w 0x40c335868d009e 0x12c00080290072 0xae001802b007e 0x108c0ab82490d51) (w 0x1a1417f80030cba 0xcc33a804f0056 0xb6001801f0b96 0x297c31f81911229)))))) (q (q (q (q (q (w 0x1734015801b0a32 0xb4008812b003e 0x1b0409a40338006 0xd5c13881a701ae) (w 0xd9431f84d11696 0x994231802f038a 0x7c2e680110cee 0x4355802b0036)) (q (w 0x8201cc003005a 0x6c01c81a10322 0x400f85cd0056 0x1afa010c003005a) (w 0xea010c0210066 0x1e4c06e86fb038a 0xc00085c5078e 0x21840c988508067))) (q (q (w 0x108c01940398006 0xe40fa801f0036 0xce0158021005a 0x9aa01dc6fb0de5) (w 0x125c1c685370cb6 0xec19189f307fe 0xcc2e7853f09de 0xac00f842303ea)) (q (w 0xce010802d0072 0x994017831707f9 0xf1c0e280030c5e 0x2ac201dc00314be) (w 0x297c01d8ab50322 0xee00183c70846 0x7405287c30b4d 0xbc0e28b370c6e)))) (q (q (q (w 0xec337826508c6 0x168a01dc0030002 0x18cc00e814d041a 0x118c01781c5166e) (w 0xec335868d04ca 0xee00180390002 0x270c0bc823701e1 0x1a343f68633012e)) (q (w 0xcc000803b0f26 0xb401c802b0036 0x16ba01dc0030042 0x2cdc379851d041a) (w 0xc1328463005e 0x14424586e8807f 0x89c4bf8ab915a6 0xfc33c853f123e))) (q (q (w 0x190201fc0a5029a 0xc23181c50de6 0x19e4021862e8097 0x25ea025c0030096) (w 0xfc33786ad0a7e 0x27fc01fc0010096 0x6c01080330076 0x18ca025c02d0056)) (q (w 0x12c34b80430fda 0xcc01d803f0072 0xb4015801b0042 0x2b8c31b40398006) (w 0xfc01c86ad0086 0x6c01080330076 0xc015802d0002 0x8600f85ca8037))))) (q (q (q (q (w 0x82015c003012d 0x16f2016c0030082 0xa4019c0031122 0xefc1fd4039805a) (w 0xee2d882690732 0xfe2db89b10b89 0x170419180270075 0xe4015801b003e)) (q (w 0x4dc08282688073 0xac01480390077 0x176a01cc02d009a 0x10633580270ea2) (w 0x89401387470bc1 0x2484346404b89ca 0x106020804f0096 0x402088010c5d))) (q (q (w 0xec00d802d0052 0x106016802b0052 0x155433c83ed04d1 0x494346404b829a) (w 0x49431940598cde 0x402c804b0c5e 0xa401580410076 0x11f42824029805a)) (q (w 0xd5c0ca838d0872 0x1ff4017836509a2 0x6c27e826508c6 0x1fcc01dc003005a) (w 0xa433f8631029a 0xa601680010072 0x1201cc0a5123d 0x994231802f0746)))) (q (q (q (w 0x6a002c003005a 0x148c2e24041930e 0xb400080410097 0x1fd433740418006) (w 0x16e346800500b3 0x29401680010072 0x104117801b138a 0x202c2d840418052)) (q (w 0xec0198027003e 0x224442a403b8036 0x7b4018405f8006 0x7c2e7854301da) (w 0xec0fa800500be 0xd640168423029a 0x402580410052 0x243a018c003005a))) (q (q (w 0xbc18b836509a2 0x6c27e826508c6 0x295a01dc003005a 0xfd425d404b829a) (w 0x8b4527804b0a0a 0x257403c8a85123e 0xc4052807f0036 0x9c409a404b8052)) (q (w 0x2d2c0d382130d82 0xd94268809706ae 0x118c0178005010e 0xb400d84fd04ca) (w 0x125c519405f8006 0x150c01c822712ea 0x12c02f84c30cd6 0x294020802d0002)))))))) (q (q (q (q (q (q (w 0x53401480310fda 0x29401d80588073 0x401c80290062 0xc4052805b005a) (w 0xb400080390052 0xc429185b68063 0x69c2ea40398006 0x99401783170ff2)) (q (w 0x6c211862f156a 0x27fc0018031005a 0xb400086370052 0x18ba017c0310072) (w 0xbc31980050492 0x108c01886370072 0xa403f802d0002 0xa63fe802c800b))) (q (q (w 0x1be405e81d30425 0xc0c881990482 0x2474113816a805f 0x433786790063) (w 0xc42e740398006 0xc600180010b8a 0x7fa01dc14510a5 0x25c01c8031009e)) (q (w 0xb400f81910052 0xbc00180050036 0xc0168005012e 0x131c55c8024800b) (w 0x15c109401b8a7e 0xc043402980a6 0xbe0018192805b 0x6ea018c0030331)))) (q (q (q (w 0xc0e140398006 0x12e00181788083 0x61a027c0030ed5 0xc02e40538006) (w 0x16600181ce80af 0x91a02dc00303a1 0xc0e9405d8006 0x18e001815880bf)) (q (w 0x10a032c00316fd 0xc10240438006 0x1ae001872080cf 0x862036c0030415) (w 0xc0e2406f8006 0x1ce001822280e3 0x62a03bc0030321 0xc0b5407b8006))) (q (q (w 0x206001827e80fb 0x1aea001c00303ad 0x20fc0b040838256 0xb40318212810b) (w 0xb4015821280c7 0x1a4c02e85ca805b 0x1a043c005003e 0x16a003c0310056)) (q (w 0x2c003405b8136 0x170c43a85c4800f 0x1c2db400b800a 0x2fc04782788113) (w 0x1a6403a83bf031a 0x2c02b84670eee 0x222045c0050002 0x21c045804f003e))))) (q (q (q (q (w 0x18ca044c00500ba 0x1a3434588750102 0x1404380010112 0x11c02e85be8103) (w 0x11e00280810cf6 0x16c2040c0050d3d 0x15da035c39900d6 0xfe2043ca290f66)) (q (w 0x21a044c3c70526 0xf1c57a82f70e6a 0x1abc32e8088810f 0x2364ff86368117) (w 0x84013808b0bcd 0x37434c408b808e 0x1d41e380050002 0x1d60458047078e))) (q (q (w 0x23e002801f0b85 0xc401689591039 0x400f85b70b8a 0x1f2047c08f009e) (w 0x18d4292802b044e 0x17c0164091800a 0x149411380890baa 0x92c01383c7116a)) (q (w 0xf1c24c8091113a 0x1f411380868113 0x18dc35286530056 0x1d404780010112) (w 0x4a03ac08b008e 0x12641ac81f5014a 0x11c34980010d1a 0x5140bf401380ea)))) (q (q (q (w 0x1f44e1822703ee 0x18cc03b80310056 0x1a4c000868d0026 0xec48e401380ea) (w 0x3c009402b8fca 0x11e28880128077 0xb203ac00f08cd 0x1f61a283db06e2)) (q (w 0x17c0f9808500c5 0x18e03b80310002 0x172c026898f0025 0x18d43bb8698810b) (w 0x444f8087800a 0x7c00585b68113 0x52045c0850002 0xaa00ac0130062))) (q (q (w 0x542e185c50932 0xc403b88610022 0x4c04280010116 0x1f40094015800a) (w 0x11e45ba878a8057 0x1304275817108e2 0x220c13a86d108ea 0x126420e85a902a2)) (q (w 0x8bc357869f00fe 0x1f600286750c7a 0xec03e802b0d51 0x27ea00ac047002a) (w 0x4c000801100ea 0xae00a8089000a 0x540158077000d 0x7f200ac017000f)))))) (q (q (q (q (q (w 0x1c33e80151496 0x127c2bf4007800a 0x40434015800e 0x13a00bc0050d3e) (w 0x2e000807b0016 0xfa015c89f0105 0x218404184e5003e 0xfcc01080010016)) (q (w 0x26ec012400b8026 0x3e4012c8d704be 0x81c2a2802f024e 0xee00280130756) (w 0x13140da814b08e1 0x25cc00a83cb1182 0x2940f381470dae 0x2184357863d045e))) (q (q (w 0x4c03f80070076 0x1e00580cb002e 0x5c00983f30055 0x2c845be4007800e) (w 0xeac232802d0822 0x1400983f30106 0x564f485aa8017 0x172c02a800b0232)) (q (w 0x52005c013003e 0x1c016800b0d22 0x172c397801f0b96 0x227c34f400b803e) (w 0x32005c0050016 0x2c03b801307e6 0x111441f400d800e 0x58405e821300a6)))) (q (q (q (w 0x89c025805f03e6 0x1dc0008031123a 0x1c00684fd0016 0x1c44f8698800f) (w 0x14006800b0002 0xeac1318864800f 0x3600386bc8017 0xbf45b6804512b5)) (q (w 0x2d34004401388fe 0x96416783570cb2 0x172004c2fd0026 0x172009c00515c6) (w 0x19200ac0050fda 0x1401b4017800e 0x14537805c8057 0x1a5c3208017006f))) (q (q (w 0x1ac3a6403b800e 0x1b8c00180730b86 0xcc00280270046 0x9c48385b08007) (w 0x142e1803f88fe 0x9ac01c8034808b 0x13bc50c853707de 0x1cc45b80358a7e)) (q (w 0x172c00085c5008a 0x140fa801f0b86 0xe400f85b68073 0xdc001c03b0006) (w 0x1160cb81ee8073 0x1702023c0430041 0xfe00f85c3007e 0x5c002804700e6))))) (q (w 0xbc3ca40038006 0x12e039873d003e 0x14141c683930011 0x9c01685430b62) (w 0x170c2e385cb08fe 0x13400b804b003e 0x140018033001e 0x7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,6912802840),(2,229),(3,127),(5,140204712952033),(6,2081016),(7,15101255881),(8,138555177050236),(9,53331213344793),(10,463924092832505881),(11,2080792),(13,1148557009912168638),(14,119860794826897),(15,153),(16,2031640),(17,140204712845513),(18,77380587521268441283109052),(19,157),(20,110510717673609),(21,140204444491976),(22,134),(23,1548473),(24,1499315),(26,140204713124078),(27,6510010393),(28,1008906378599268407),(29,17047486646),(31,125359358976024),(32,136901815623844),(33,140204713124023),(34,38085258954455229697310764),(35,140204712583192),(40,16980353230),(43,16712007833),(44,16980091054),(45,101167352111127),(46,125350835830809),(48,68726389776450),(49,1135044008047206556),(51,17181909175),(52,1148556456263385142),(54,1148557008368713911),(55,140204444491959),(56,16712007863),(57,16912449560),(59,16711622839),(60,3959873558),(63,1491011),(64,2031716),(65,16912449632),(70,69519949679581005332529177),(117,1153060608130384091),(121,138548934959201),(149,138555176222816),(169,1148544913606688943),(178,17047003262),(254,14362132566),(265,9798992004),(270,32039854985043498058162180),(326,77078245408401843301826655),(335,140754468610253),(381,884815),(446,4612163453320042135577),(528,15436906723),(598,140204511453359),(679,1148554809278275729),(806,8389435428),(874,563009331210412054),(881,17114521753),(888,1148557009912299708),(889,140204713124072),(906,1139548157295468624),(941,1941614),(968,6510329929),(992,6510329873),(993,1677901841),(1001,68726725320772),(1003,9482747975546707083364),(1024,598041),(1026,137454121574547),(1067,463926292795433015),(1072,139104932864184),(1100,16913301571),(1104,55531847360537),(1141,8389435472),(1144,1148557009912430780),(1167,56629010030614),(1178,8389509221),(1229,140204713124024),(1277,139104932921569),(1350,981896882443313287),(1362,1040435979809603719),(1393,47833655205913),(1445,463918595073040409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739508 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x7c2e580010b89 0x16c06740038006 0x19c020854900b2 0x59401d86bd00ee) (w 0x1a52004c0070006 0x174335867b0046 0xe431f401f800a 0x1a403140238d2a)) (q (w 0x1aec01181dd004e 0x1d6c47840238012 0x125c27784ad00b2 0xbc3784033806a) (w 0x18f44cd803300a2 0xce00480230072 0xf412f829f0561 0x89c0b382710036))) (q (q (w 0x1a3448f814d1696 0x18cc000853f014a 0x7c01180330d26 0x84a00dc0030012) (w 0xae4133825f151a 0xd1c014801d056e 0x1084232806d100a 0x76002804309de)) (q (w 0x1f0c3e0809b0519 0x10ec00e85ab023a 0x13bc01386930196 0xb200ec0430482) (w 0x90400e86a9154a 0x8c00d80430062 0x18ba00dc0030012 0x19d433b80370086)))) (q (q (q (w 0x24001801b0cd6 0x6e030868c8013 0xdf200ec6930002 0x17401380f31132) (w 0x1400484fd0006 0x1a2c325801c803f 0x260028009003e 0xfcc35e800b0105)) (q (w 0x92005c007000a 0x21842a280eb005e 0x1400580110756 0x19e401586748017) (w 0x24003800b0023 0x6417d821c8017 0xe4c1cd87d30c9a 0x11fc01385e70a0a))) (q (q (w 0x1400586af0d3e 0x7f4030867c8033 0x1ab2007c005001e 0x1fc00ec6a300c2) (w 0x18da00fc005000e 0x1403f863500c2 0x142a785a48047 0x1b540978044804b)) (q (w 0x184326893505f6 0x334024802508fe 0x7c01180a500f2 0x1fc00c8001001e) (w 0x1c00580090006 0x199403086a28007 0x64000806f0d5a 0x1c00580090006))))) (q (q (q (q (w 0x1c0048011000a 0x172c37186848007 0x54c02c87148013 0x215c3548791077e) (w 0x204005c4ef0646 0x1a4c00680090c7a 0x173a004c0730006 0x119c379800700ae)) (q (w 0xa6c03980090002 0x172004c0050006 0x1a7c35d863d0016 0x2e002800d0d26) (w 0x1a5c32080150d59 0x1bcc34a400d800e 0x18ca007c00500ba 0x340078ae3011a))) (q (q (w 0x24005800108ce 0x2600280030536 0x240398047002d 0x1a4c45080028017) (w 0x10c34a400d8102 0x13743eb88a10d2e 0x34000807708ce 0xc14d80090016)) (q (w 0x1a7a004c005000e 0x1a4c191800911d6 0x22005c0050006 0x232006c005007e) (w 0x3e002805d0026 0x1fc007801b0d15 0x119c03880050002 0x24006800b0002)))) (q (q (w 0x2600280030536 0x2e00188010041 0x361f989fb0255 0x119c006802b0039) (w 0x199400280070002 0x24001829b0056 0x70016 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h16 h20 h28 h30 h32 h44 h52 h56 h58 h59 h64 h74 h79 h96 h106 h108 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have good : Claims4 f s2739508 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1430,Z2464,Z4004⟩,⟨(R u74 Z488 74),Z1788,(R u56 Z2765 56),Z4127⟩,⟨(R u79 Z760 79),(R u37 Z1974 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u79 Z760 79)⟩,⟨(R u21 Z1083 21),(R u101 Z2311 101),Z3752,(R u21 Z1083 21)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1546,Z2537,Z4044⟩,⟨Z520,(R (R Z1841 u52 52) u164 164),(R u56 Z2815 56),Z4146⟩,⟨(R u21 (R u1 Z842 1) 21),(R u56 Z2027 56),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1170 85),Z2358,Z3908,(R u85 Z1170 85)⟩⟩,⟨⟨Z150,(R u79 Z1598 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4064⟩,⟨Z554,(R u101 Z1891 101),(R u57 Z2925 57),Z554⟩,⟨(R Z932 u84 84),(R u57 Z2076 57),Z3293,(R Z932 u84 84)⟩,⟨(R u121 Z1277 121),Z2383,Z3931,(R u121 Z1277 121)⟩⟩,⟨⟨Z287,Z1750,Z2681,Z4099⟩,⟨Z618,(R u101 Z1933 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z618⟩,⟨(R Z985 u84 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524,(R Z985 u84 84)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3954,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1446 u84 84) u96 96),Z2475,(R Z4012 u60 60)⟩,⟨(R u74 Z497 74),Z1799,Z2778,Z4132⟩,⟨(R u79 Z774 79),(R u101 Z1987 101),Z3187,(R u79 Z774 79)⟩,⟨(R u85 Z1107 85),(R u101 Z2322 101),Z3823,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1554 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4049⟩,⟨Z532,Z1845,Z2850,(R Z4151 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2031 56),Z3240,(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R u106 Z2366 106),Z3913,(R (R (R Z1233 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u20 Z158 20),(R u37 (R u1 Z1666 1) 37),Z2623,Z4084⟩,⟨Z558,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z558⟩,⟨(R u20 Z943 20),(R u121 (R u106 Z2100 106) 121),(R (R Z3314 u96 96) u120 120),(R u20 Z943 20)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z2390,Z3935,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),Z1754,(R (R Z2699 u84 84) u120 120),Z4104⟩,⟨Z671,(R u101 Z1937 101),(R u57 Z3112 57),Z671⟩,⟨(R (R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52) u148 148),(R (R Z2217 u108 108) u123 123),Z3639,(R (R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52) u148 148)⟩,⟨Z1368,Z2425,Z3959,Z1368⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1487 85),(R Z2483 u108 108),Z4034⟩,⟨(R u106 (R u74 Z501 74) 106),Z1810,Z2799,Z4136⟩,⟨(R u79 Z805 79),(R u101 Z1997 101),(R Z3206 u122 122),(R u79 Z805 79)⟩,⟨(R u85 Z1112 85),Z2333,Z3868,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1562 32),(R Z2588 u122 122),Z4055⟩,⟨(R u79 Z543 79),(R Z1866 u108 108),(R Z2856 u120 120),(R Z4157 u60 60)⟩,⟨(R u20 Z897 20),Z2048,Z3247,(R u20 Z897 20)⟩,⟨(R u57 Z1242 57),Z2370,Z3918,(R u57 Z1242 57)⟩⟩,⟨⟨Z172,(R u101 (R u65 Z1692 65) 101),Z2639,Z4088⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u37 Z1906 37),(R u121 Z2942 121),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z954,(R u106 (R u74 Z2150 74) 106),Z3318,Z954⟩,⟨(R u74 Z1317 74),Z2409,Z3942,(R u74 Z1317 74)⟩⟩,⟨⟨Z401,Z1765,(R u37 (R u21 Z2719 21) 37),Z4108⟩,⟨(R u74 Z698 74),(R u101 Z1941 101),(R u121 Z3137 121),(R u74 Z698 74)⟩,⟨(R u85 Z1062 85),(R Z2222 u123 123),Z3651,(R u85 Z1062 85)⟩,⟨Z1375,Z2429,Z3991,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1533,(R Z2487 u108 108),Z4040⟩,⟨(R u74 Z506 74),Z1817,(R u56 Z2811 56),Z4141⟩,⟨(R u79 Z812 79),(R u56 Z2017 56),Z3211,(R u79 Z812 79)⟩,⟨(R u85 Z1158 85),Z2345,Z3902,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1592,(R Z2593 u122 122),Z4059⟩,⟨Z547,(R Z1870 u108 108),(R (R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64) u184 184),Z4161⟩,⟨Z903,(R Z2058 u120 120),(R Z3260 u123 123),Z903⟩,⟨(R u121 Z1265 121),(R u106 Z2374 106),Z3926,(R u121 Z1265 121)⟩⟩,⟨⟨Z182,Z1712,(R Z2645 u123 123),Z4093⟩,⟨Z599,(R u37 Z1910 37),Z3096,Z599⟩,⟨Z981,Z2170,Z3327,Z981⟩,⟨(R u74 Z1331 74),Z2414,Z3948,(R u74 Z1331 74)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1775,(R u101 (R u85 Z2745 85) 101),Z4113⟩,⟨(R u74 Z710 74),(R u37 Z1960 37),(R u121 Z3150 121),(R u74 Z710 74)⟩,⟨(R u85 Z1068 85),(R u37 Z2291 37),Z3666,(R u85 Z1068 85)⟩,⟨(R Z1392 u123 123),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3997,(R Z1392 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1436,Z2469,Z4007⟩,⟨(R u106 (R u74 Z489 74) 106),Z1796,(R u56 Z2766 56),Z4128⟩,⟨(R u79 Z771 79),(R Z1983 u167 167),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u79 Z771 79)⟩,⟨(R u85 Z1103 85),(R u101 Z2316 101),Z3756,(R u85 Z1103 85)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R Z1547 u96 96),Z2541,Z4045⟩,⟨Z521,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2823,Z4147⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2028 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1171 85),Z2359,Z3909,(R u85 Z1171 85)⟩⟩,⟨⟨(R u20 Z155 20),(R u79 Z1599 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4079⟩,⟨(R u79 Z555 79),(R u101 Z1894 101),(R u57 Z2926 57),(R u79 Z555 79)⟩,⟨(R Z933 u84 84),(R u57 Z2080 57),Z3296,(R Z933 u84 84)⟩,⟨Z1282,Z2385,Z3932,Z1282⟩⟩,⟨⟨Z288,Z1751,Z2687,Z4100⟩,⟨(R u79 Z645 79),(R u101 Z1934 101),Z3105,(R u79 Z645 79)⟩,⟨(R u20 Z992 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525,(R u20 Z992 20)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2420,Z3955,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),Z2477,Z4014⟩,⟨(R u106 (R u74 Z498 74) 106),Z1800,Z2796,Z4133⟩,⟨(R u79 Z775 79),(R u101 Z1988 101),Z3198,(R u79 Z775 79)⟩,⟨(R u85 Z1108 85),Z2325,Z3825,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1557 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4051⟩,⟨(R u79 Z539 79),Z1851,Z2851,Z4152⟩,⟨Z883,Z2042,Z3241,Z883⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R u106 Z2367 106),(R Z3915 u60 60),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1672 1) 37),Z2626,Z4085⟩,⟨Z565,(R u101 Z1901 101),(R u121 Z2939 121),Z565⟩,⟨(R u20 Z944 20),(R u121 Z2102 121),(R (R Z3315 u96 96) u120 120),(R u20 Z944 20)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2394,(R Z3937 u60 60),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R u106 Z1755 106),Z2700,Z4105⟩,⟨(R (R (R (R Z694 u10 10) u16 16) u30 30) u142 142),(R u101 Z1938 101),(R u57 Z3117 57),(R (R (R (R Z694 u10 10) u16 16) u30 30) u142 142)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2219 u108 108) u123 123),Z3641,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1369,(R u79 Z2426 79),Z3960,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1488 85),(R Z2484 u108 108),Z4036⟩,⟨(R u106 (R u74 Z503 74) 106),Z1811,(R Z2802 u120 120),(R Z4138 u60 60)⟩,⟨(R u79 Z807 79),(R u101 Z1998 101),(R Z3207 u122 122),(R u79 Z807 79)⟩,⟨Z1128,Z2339,Z3895,Z1128⟩⟩,⟨⟨(R u65 Z127 65),Z1566,(R Z2589 u122 122),Z4056⟩,⟨(R u79 Z544 79),Z1867,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4158⟩,⟨(R u20 Z898 20),Z2050,Z3252,(R u20 Z898 20)⟩,⟨(R u57 Z1245 57),Z2371,Z3921,(R u57 Z1245 57)⟩⟩,⟨⟨Z174,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123),Z4089⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u121 Z2943 121),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z956,(R u106 (R u74 Z2152 74) 106),Z3321,Z956⟩,⟨Z1325,Z2411,Z3944,Z1325⟩⟩,⟨⟨Z404,Z1770,(R u37 (R u21 Z2720 21) 37),Z4109⟩,⟨(R u74 Z702 74),Z1957,(R u121 Z3138 121),(R u74 Z702 74)⟩,⟨(R u85 Z1064 85),Z2276,Z3661,(R u85 Z1064 85)⟩,⟨(R Z1389 u123 123),Z2435,Z3992,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1536,Z2488,Z4041⟩,⟨Z512,Z1818,(R u56 Z2812 56),Z4142⟩,⟨Z821,(R u56 Z2019 56),Z3225,Z821⟩,⟨(R u85 Z1166 85),Z2349,Z3904,(R u85 Z1166 85)⟩⟩,⟨⟨Z139,(R u79 Z1595 79),Z2594,Z4060⟩,⟨Z548,(R u37 (R Z1888 u5 5) 37),(R (R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64) u184 184),(R Z4165 u60 60)⟩,⟨Z927,(R Z2060 u120 120),(R Z3262 u123 123),Z927⟩,⟨(R u121 Z1268 121),Z2375,Z3927,(R u121 Z1268 121)⟩⟩,⟨⟨Z185,(R Z1734 u42 42),(R Z2646 u123 123),Z4094⟩,⟨(R u74 Z603 74),(R u37 Z1911 37),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u74 Z603 74)⟩,⟨Z982,Z2188,Z3328,Z982⟩,⟨(R Z1336 u122 122),(R u79 Z2415 79),Z3949,(R Z1336 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z1782,(R u101 (R u85 Z2746 85) 101),Z4124⟩,⟨(R u79 Z753 79),(R u37 Z1961 37),Z3155,(R u79 Z753 79)⟩,⟨(R u85 Z1069 85),(R u101 Z2304 101),Z3668,(R u85 Z1069 85)⟩,⟨(R Z1393 u123 123),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3998,(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1441 u84 84) u96 96),Z2470,Z4008⟩,⟨(R u106 (R u74 Z492 74) 106),Z1797,(R u56 Z2767 56),(R Z4130 u60 60)⟩,⟨(R u79 Z772 79),(R u101 Z1985 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u79 Z772 79)⟩,⟨(R u85 Z1105 85),(R u101 Z2317 101),Z3816,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1550 u96 96),Z2560,(R Z4047 u60 60)⟩,⟨Z522,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2832,Z4148⟩,⟨(R u85 (R u65 Z868 65) 85),Z2029,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1180,(R u106 Z2361 106),Z3910,Z1180⟩⟩,⟨⟨Z156,(R Z1601 u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4080⟩,⟨(R u79 Z556 79),(R u101 Z1895 101),(R u57 Z2927 57),(R u79 Z556 79)⟩,⟨Z936,(R u121 (R u106 Z2093 106) 121),Z3302,Z936⟩,⟨Z1288,Z2387,Z3933,Z1288⟩⟩,⟨⟨Z293,(R u106 Z1752 106),(R (R Z2695 u84 84) u120 120),Z4101⟩,⟨(R u79 Z648 79),(R u101 Z1935 101),(R u57 Z3106 57),(R u79 Z648 79)⟩,⟨(R (R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52) u148 148),(R (R Z2196 u59 59) u171 171),Z3632,(R (R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3956,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1482 85),Z2481,Z4015⟩,⟨(R u74 Z499 74),Z1801,Z2797,Z4134⟩,⟨(R u79 Z776 79),(R u101 Z1995 101),Z3200,(R u79 Z776 79)⟩,⟨(R u85 Z1109 85),Z2329,Z3854,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1558 32),Z2579,Z4052⟩,⟨Z541,Z1857,Z2852,Z4153⟩,⟨(R u20 Z894 20),Z2044,Z3245,(R u20 Z894 20)⟩,⟨Z1235,(R u106 Z2368 106),Z3916,Z1235⟩⟩,⟨⟨(R u20 Z160 20),(R u37 (R u1 Z1677 1) 37),Z2630,Z4086⟩,⟨(R (R (R (R Z586 u10 10) u16 16) u28 28) u140 140),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),(R (R (R (R Z586 u10 10) u16 16) u28 28) u140 140)⟩,⟨(R u20 Z945 20),(R u121 Z2106 121),(R (R Z3316 u96 96) u120 120),(R u20 Z945 20)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z2399,Z3938,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z344 79),(R u106 Z1758 106),(R u37 (R u21 Z2710 21) 37),Z4106⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),(R u101 Z1939 101),(R u57 Z3118 57),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨(R u85 Z1060 85),(R (R Z2220 u108 108) u123 123),Z3644,(R u85 Z1060 85)⟩,⟨Z1372,(R u79 Z2427 79),Z3984,Z1372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1490 85),Z2485,Z4037⟩,⟨(R u106 (R u74 Z504 74) 106),Z1813,(R Z2803 u120 120),Z4139⟩,⟨(R u79 Z808 79),(R u101 Z2000 101),(R Z3209 u122 122),(R u79 Z808 79)⟩,⟨(R u21 Z1142 21),Z2343,Z3899,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1571,(R Z2591 u122 122),Z4057⟩,⟨(R u79 Z545 79),(R Z1868 u108 108),(R (R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64) u184 184),Z4159⟩,⟨(R u20 Z899 20),Z2052,(R Z3258 u123 123),(R u20 Z899 20)⟩,⟨(R u57 Z1248 57),(R u106 Z2372 106),Z3923,(R u57 Z1248 57)⟩⟩,⟨⟨Z176,(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123),Z4090⟩,⟨(R (R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44) u140 140),(R u37 Z1908 37),(R u121 Z2944 121),(R (R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z979,(R u106 (R u74 Z2161 74) 106),Z3322,Z979⟩,⟨(R u74 Z1326 74),(R u79 Z2412 79),Z3945,(R u74 Z1326 74)⟩⟩,⟨⟨Z405,Z1771,(R u101 (R u85 Z2736 85) 101),(R Z4111 u60 60)⟩,⟨(R u74 Z708 74),Z1958,(R u121 Z3143 121),(R u74 Z708 74)⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),Z3663,(R u85 Z1065 85)⟩,⟨(R Z1390 u123 123),Z2437,Z3993,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1544,(R u57 Z2490 57),Z4042⟩,⟨Z515,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2813 56),Z4143⟩,⟨(R Z829 u96 96),Z2022,Z3231,(R Z829 u96 96)⟩,⟨(R u85 Z1167 85),(R Z2350 u42 42),Z3905,(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R u79 Z1596 79),Z2613,(R Z4062 u60 60)⟩,⟨(R u79 Z550 79),(R u101 Z1889 101),(R u57 Z2923 57),(R Z4166 u60 60)⟩,⟨Z929,(R Z2061 u120 120),(R Z3263 u123 123),Z929⟩,⟨(R u121 Z1271 121),Z2379,Z3928,(R u121 Z1271 121)⟩⟩,⟨⟨Z247,(R Z1737 u42 42),Z2675,(R Z4097 u60 60)⟩,⟨(R u74 Z605 74),(R u37 Z1913 37),(R (R Z3100 u122 122) u123 123),(R u74 Z605 74)⟩,⟨(R Z983 u84 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519,(R Z983 u84 84)⟩,⟨Z1341,Z2416,Z3951,Z1341⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z1785,Z2753,Z4125⟩,⟨(R u79 Z756 79),(R u37 Z1971 37),Z3158,(R u79 Z756 79)⟩,⟨(R u85 Z1073 85),(R u101 Z2307 101),Z3670,(R u85 Z1073 85)⟩,⟨Z1423,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4000,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1445 u84 84) u96 96),Z2471,(R Z4011 u60 60)⟩,⟨(R u106 (R u74 Z495 74) 106),Z1798,(R u56 Z2768 56),Z4131⟩,⟨(R u79 Z773 79),(R u101 Z1986 101),Z3186,(R u79 Z773 79)⟩,⟨(R u85 Z1106 85),(R u101 Z2320 101),Z3820,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4048⟩,⟨Z528,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2849,Z4149⟩,⟨(R u85 (R u65 Z873 65) 85),(R u56 Z2030 56),Z3239,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R u106 Z2362 106),Z3911,(R (R (R Z1230 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u20 Z157 20),Z1659,(R (R Z2620 u59 59) u179 179),Z4083⟩,⟨(R u79 Z557 79),(R u101 Z1896 101),(R u57 Z2928 57),(R u79 Z557 79)⟩,⟨(R u20 Z941 20),(R u121 (R u106 Z2096 106) 121),(R (R Z3312 u96 96) u120 120),(R u20 Z941 20)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2388,Z3934,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),(R u106 Z1753 106),(R (R Z2696 u84 84) u120 120),Z4102⟩,⟨(R Z669 u69 69),(R u101 Z1936 101),(R u57 Z3111 57),(R Z669 u69 69)⟩,⟨(R (R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52) u148 148),Z2207,Z3635,(R (R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2424 79),(R Z3958 u60 60),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1484 85),(R Z2482 u108 108),Z4016⟩,⟨(R u106 (R u74 Z500 74) 106),Z1808,Z2798,Z4135⟩,⟨(R u79 Z804 79),(R u101 Z1996 101),(R Z3205 u122 122),(R u79 Z804 79)⟩,⟨(R u85 Z1111 85),Z2332,Z3866,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1560 32),Z2580,Z4053⟩,⟨Z542,(R Z1865 u108 108),(R Z2855 u120 120),(R Z4156 u60 60)⟩,⟨(R u20 Z896 20),Z2046,Z3246,(R u20 Z896 20)⟩,⟨(R u57 Z1239 57),Z2369,Z3917,(R u57 Z1239 57)⟩⟩,⟨⟨(R u20 Z161 20),(R u37 (R u1 Z1678 1) 37),Z2636,Z4087⟩,⟨(R (R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44) u140 140),Z1905,(R u121 Z2941 121),(R (R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u20 Z946 20),(R u106 Z2148 106),Z3317,(R u20 Z946 20)⟩,⟨Z1316,(R Z2404 u15 15),Z3939,Z1316⟩⟩,⟨⟨(R Z349 u69 69),Z1761,(R u37 (R u21 Z2716 21) 37),Z4107⟩,⟨(R (R (R (R Z697 u10 10) u16 16) u30 30) u142 142),(R u101 Z1940 101),(R u121 Z3132 121),(R (R (R (R Z697 u10 10) u16 16) u30 30) u142 142)⟩,⟨(R u85 Z1061 85),(R (R Z2221 u108 108) u123 123),Z3645,(R u85 Z1061 85)⟩,⟨Z1373,(R u79 Z2428 79),Z3986,Z1373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1493 85),(R Z2486 u108 108),Z4038⟩,⟨(R u106 (R u74 Z505 74) 106),Z1814,Z2806,Z4140⟩,⟨(R u79 Z810 79),Z2011,(R Z3210 u122 122),(R u79 Z810 79)⟩,⟨(R u21 Z1144 21),Z2344,Z3901,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1591 79),(R Z2592 u122 122),Z4058⟩,⟨Z546,(R Z1869 u108 108),(R (R (R u56 (R Z2883 u24 24) 56) u64 64) u184 184),Z4160⟩,⟨Z901,Z2055,(R Z3259 u123 123),Z901⟩,⟨(R u57 Z1251 57),(R u106 Z2373 106),Z3924,(R u57 Z1251 57)⟩⟩,⟨⟨Z180,(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123),Z4092⟩,⟨(R u74 Z594 74),(R u37 Z1909 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u74 Z594 74)⟩,⟨Z980,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3325,Z980⟩,⟨(R u74 Z1328 74),Z2413,Z3947,(R u74 Z1328 74)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z1773,(R u101 (R u85 Z2742 85) 101),Z4112⟩,⟨(R u74 Z709 74),(R u37 Z1959 37),(R u121 Z3144 121),(R u74 Z709 74)⟩,⟨(R u85 Z1066 85),(R u37 Z2281 37),Z3665,(R u85 Z1066 85)⟩,⟨(R Z1391 u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3994,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1545,(R u121 Z2516 121),Z4043⟩,⟨Z516,(R (R Z1840 u44 44) u164 164),(R u56 Z2814 56),(R Z4145 u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u56 Z2025 56),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),(R u106 Z2356 106),Z3906,(R u85 Z1168 85)⟩⟩,⟨⟨(R u20 Z149 20),Z1597,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4063⟩,⟨(R u79 Z551 79),(R u101 Z1890 101),(R u57 Z2924 57),Z4167⟩,⟨(R Z930 u84 84),Z2064,Z3291,(R Z930 u84 84)⟩,⟨(R u121 Z1274 121),Z2382,Z3930,(R u121 Z1274 121)⟩⟩,⟨⟨Z284,(R u106 Z1749 106),Z2676,(R Z4098 u60 60)⟩,⟨(R Z616 u108 108),(R u101 Z1932 101),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z616 u108 108)⟩,⟨(R Z984 u84 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521,(R Z984 u84 84)⟩,⟨Z1358,(R u79 Z2417 79),Z3953,Z1358⟩⟩,⟨⟨(R u65 Z449 65),Z1787,(R u56 Z2764 56),Z4126⟩,⟨(R u79 Z757 79),(R u37 Z1972 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z757 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2310 101),Z3746,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1424,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4002,Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
