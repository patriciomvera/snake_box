import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956697071716) (lf 57349) (lf 57349)) (lf 22542538801160) (lf 16040714439) (lf 62129655382064)) (node (lf 756688309946753158) (lf 62125695672361) (lf 51682885550102) (lf 8255299679)) (node (lf 12282175639) (lf 136901614297257) (lf 15101305037) (lf 3309867)) (node (lf 15100813465) (lf 125358017388676) (lf 125909249589412) (lf 3252619))) (node (node (lf 11074084997) (lf 483375) (lf 7583965201) (lf 811059)) (node (lf 11745222791) (lf 3959873587) (lf 123709622509721) (lf 3187075)) (node (lf 18143619768329) (lf 4501284810151336230938) (lf 123710025195735) (lf 3326269)) (node (lf 10773348923201055662084) (lf 126457663250566) (lf 130857387475110) (lf 126454038577176))) (node (node (lf 9597689991) (lf 15906250925) (lf 5839167571) (lf 140754200232120)) (node (lf 679955) (lf 101716973740197) (lf 8255168603) (lf 3195157)) (node (lf 1532059) (lf 1423205656064114732) (lf 53332488618016) (lf 3162443)) (node (lf 1368103) (lf 6241787981) (lf 139104396091597) (lf 116560447045686))) (node (node (lf 22541666164741) (lf 7449600047) (lf 50583239802948) (lf 68727664902204)) (node (lf 1243039680132431876) (lf 101717107957927) (lf 68725987057749) (lf 3277089)) (node (lf 14966841499) (lf 105015844192430) (lf 1859683) (lf 3195235)) (node (lf 127005338443943) (lf 1695823) (lf 7449927727) (lf 117661971955796)))) (node (node (node (node (lf 1106053) (lf 136355548954736) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 8781650092566125265038) (lf 141303419363505)) (node (lf 11611021453) (lf 97318524493969) (lf 122609976631495) (lf 8188182590)) (node (lf 118209782161559) (lf 136901614280857) (lf 16980353237) (lf 3244337)) (node (lf 15100813457) (lf 5302181895) (lf 61029808365607) (lf 1179664))) (node (node (lf 13221798021) (lf 1532079) (lf 123709085573265) (lf 2056403)) (node (lf 1187857) (lf 12550840499) (lf 136903762026649) (lf 3260675)) (node (lf 119307817394327) (lf 16845873339) (lf 15101321423) (lf 3309887)) (node (lf 125905692598437) (lf 5369282628) (lf 62129722662989) (lf 1376296))) (node (node (lf 11208351879) (lf 12684992653) (lf 5839151123) (lf 8389615675)) (node (lf 12013756563) (lf 101167217918116) (lf 16846135515) (lf 3211543)) (node (lf 12684894363) (lf 16980091067) (lf 123709890961617) (lf 3293515)) (node (lf 30239321546759) (lf 7315628109) (lf 139104127590573) (lf 126456051843126))) (node (node (lf 1677860873) (lf 16040468655) (lf 990910679573217476) (lf 68726725247036)) (node (lf 30238247673863) (lf 105015642841255) (lf 12839492374438441861196) (lf 3227941)) (node (lf 999903581619568782) (lf 5167947781) (lf 1876069) (lf 3178861)) (node (lf 100617059360903) (lf 6375989319) (lf 132507191861423) (lf 138552693194836)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 62128917192783) (lf 1153054011731837104)) (node (lf 13758734477) (lf 132503030833321) (lf 999917878962176150) (lf 141304224751841)) (node (lf 12282159239) (lf 1116994424628641944) (lf 53332690034775) (lf 3162419)) (node (lf 24741763391493) (lf 56630687948871) (lf 60480052543526) (lf 138548129792016))) (node (node (lf 2617319431) (lf 4094042157) (lf 132505178579089) (lf 1728691)) (node (lf 2951695242168969052172) (lf 12550824083) (lf 1117012018962530456) (lf 3350935)) (node (lf 119309428007049) (lf 12550824091) (lf 1843297) (lf 3227973)) (node (lf 99517413499013) (lf 5369266184) (lf 68726792429645) (lf 125355600674856))) (node (node (lf 13356032135) (lf 1433647) (lf 14295916691) (lf 16980598971)) (node (lf 5704458259) (lf 34638307680295) (lf 14698569883) (lf 3326231)) (node (lf 120958896832666) (lf 16980091053) (lf 123709622460577) (lf 3277139)) (node (lf 56628540203047) (lf 15906513101) (lf 1135037413527748780) (lf 1736788))) (node (node (lf 84122371432583) (lf 12819226767) (lf 120960776315076) (lf 139105067180253)) (node (lf 47832446984199) (lf 855785096552530070) (lf 15101305051) (lf 3211559)) (node (lf 53328528744465) (lf 55531042086981) (lf 59930162274341) (lf 3342701)) (node (lf 819750800968704134) (lf 6375989263) (lf 1974385) (lf 136353804124246)))) (node (node (node (lf 303109) (lf 828759099802173576) (lf 5436448785) (lf 1007715)) (node (lf 96216999387271) (lf 1466419) (lf 123709622509781) (lf 141304157634784)) (node (lf 7896026202252887867526) (lf 8254890043) (lf 6510338127) (lf 3178813)) (node (lf 55528088969221) (lf 118211393151111) (lf 131407143297191) (lf 116558433779736))) (node (node (lf 2617434119) (lf 7315365933) (lf 1080978823360118928) (lf 17181909208)) (node (lf 7674638256168252850312) (lf 3557187621) (lf 6241869907) (lf 3326221)) (node (lf 972878684850667656) (lf 68723570860085) (lf 53332555735073) (lf 3211591)) (node (lf 810742502202318980) (lf 1794255) (lf 13429788191944442740780) (lf 123157382692916))) (node (node (lf 22541666164743) (lf 4228243495) (lf 1744981) (lf 68727732019293)) (node (lf 5704687641) (lf 34088551858214) (lf 53332555817045) (lf 3326235)) (node (lf 14966595735) (lf 4228309039) (lf 9445746397716005191840) (lf 3342685)) (node (lf 10847144907794660253702) (lf 13758931085) (lf 62129856897071) (lf 1884262))) (node (node (lf 92918464454789) (lf 1450033) (lf 52232641372183) (lf 1153060609606910140)) (node (lf 10268893331) (lf 101717107974313) (lf 123709890928845) (lf 3326247)) (node (lf 1319065) (lf 117111747289221) (lf 59380406452260) (lf 3260783)) (node (lf 22542605918217) (lf 14966989007) (lf 62129722499121) (lf 131956428636256))))) (node (node (node (node (node (lf 155653) (lf 138553766936676) (lf 155653) (lf 155653)) (lf 26391030841352) (lf 13893165199) (lf 141303419363565)) (node (lf 756688309946753156) (lf 62125695639569) (lf 119311441748167) (lf 8255168575)) (node (lf 14429659287) (lf 136901614297241) (lf 16980386013) (lf 3326251)) (node (lf 15100813457) (lf 1630279) (lf 1062975421309026468) (lf 3187075))) (node (node (lf 13221568645) (lf 163831125229612) (lf 62128917192721) (lf 679987)) (node (lf 13892706439) (lf 3691405331) (lf 136903762043033) (lf 3195139)) (node (lf 2214797321) (lf 12819341499) (lf 15101321435) (lf 3162431)) (node (lf 10773348927599370608644) (lf 5436399685) (lf 1071983720075411622) (lf 131951596797976))) (node (node (lf 10134560903) (lf 12684992677) (lf 6107603027) (lf 2056315)) (node (lf 1812127763) (lf 103916265447589) (lf 4501428942933745877018) (lf 3227925)) (node (lf 1794203) (lf 1423205656064065580) (lf 123710025212121) (lf 3195211)) (node (lf 30239724216359) (lf 7315529805) (lf 139104396091565) (lf 117659958689846))) (node (node (lf 1677795333) (lf 4058562945784431820814) (lf 121510599237843) (lf 68727664771132)) (node (lf 1237015) (lf 105015777091751) (lf 68725987057741) (lf 3293473)) (node (lf 855771900466610318) (lf 1613893) (lf 6913040483) (lf 3228003)) (node (lf 100616656707719) (lf 5436465223) (lf 13503521126143398363182) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 138554572243056) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 1712209) (lf 141303419347121)) (node (lf 13758505101) (lf 132503030849705) (lf 118211661586583) (lf 8188051518)) (node (lf 12282159251) (lf 136901614182553) (lf 16980353229) (lf 3260721)) (node (lf 123705863905425) (lf 6912925767) (lf 56631493189671) (lf 123154966773776))) (node (node (lf 882795696314450053) (lf 12483674284) (lf 132505178595473) (lf 2056371)) (node (lf 26940249612297) (lf 12148170899) (lf 136904298930329) (lf 3293443)) (node (lf 119307280507017) (lf 12819325107) (lf 14967070935) (lf 3326271)) (node (lf 99517145063557) (lf 43985163288584) (lf 62129722662957) (lf 116559507521576))) (node (node (lf 13355835527) (lf 15906349229) (lf 12470404365078758055954) (lf 1007707)) (node (lf 14161240211) (lf 103366241173668) (lf 14967070931) (lf 3227927)) (node (lf 12684845197) (lf 12685058221) (lf 141302345474265) (lf 3342667)) (node (lf 56628540153895) (lf 6241755149) (lf 139104127393965) (lf 131953610063926))) (node (node (lf 2751602697) (lf 12819226791) (lf 120960776315090) (lf 141304224768237)) (node (lf 47830433718279) (lf 100617327796375) (lf 12839492372788973043788) (lf 3260709)) (node (lf 999903581619536014) (lf 6778691653) (lf 59930162520133) (lf 3195245)) (node (lf 127005875364007) (lf 7449731143) (lf 131407143362735) (lf 123159664394326)))) (node (node (node (lf 73733) (lf 828759099802173604) (lf 53331750412305) (lf 1085498367919390896)) (node (lf 918828891648401540) (lf 132503030833297) (lf 972895731106496662) (lf 141304224686305)) (node (lf 14429642887) (lf 1116994424494424216) (lf 6510338139) (lf 3227955)) (node (lf 55528357437477) (lf 56630687883271) (lf 56631426072614) (lf 98966247473176))) (node (node (lf 4764803079) (lf 7315267629) (lf 132506252353681) (lf 137454121795762)) (node (lf 6493974569610265067656) (lf 837769598330101906) (lf 1117015867454570648) (lf 3178761)) (node (lf 828750302635278472) (lf 16845856923) (lf 53332690051153) (lf 3293509)) (node (lf 125906229502117) (lf 181425459019852) (lf 68726792429613) (lf 131952670539816))) (node (node (lf 7305658333200028598407) (lf 3288719399) (lf 14698602707) (lf 16846119099)) (node (lf 5704687635) (lf 34638307680279) (lf 16846119067) (lf 3162395)) (node (lf 120958896783500) (lf 1135011022429913260) (lf 141302345441441) (lf 3178845)) (node (lf 56628003266567) (lf 14027432077) (lf 1957999) (lf 1753174))) (node (node (lf 92918464454791) (lf 16040583343) (lf 1761367) (lf 139105067180221)) (node (lf 10256632912558071889926) (lf 828762948696850582) (lf 139103053766869) (lf 3227943)) (node (lf 158331889188880) (lf 55531042021381) (lf 59380406698052) (lf 3162479)) (node (lf 1035923583082487942) (lf 7449731087) (lf 62129856946257) (lf 138552827412566)))) (node (node (node (lf 565253) (lf 828759099802157192) (lf 62128917192781) (lf 1007699)) (node (lf 113809185431687) (lf 3691421747) (lf 136903762043093) (lf 141304157569248)) (node (lf 1253401) (lf 4228341811) (lf 6376087639) (lf 3195197)) (node (lf 29140078338053) (lf 127007486173319) (lf 130857387704518) (lf 117657945423896))) (node (node (lf 4764917767) (lf 3984766962290204639244) (lf 1080987069898670224) (lf 17181909176)) (node (lf 7674638256168252833928) (lf 4094074917) (lf 8255152219) (lf 3211535)) (node (lf 972878685320454280) (lf 68723570810925) (lf 53332622934096) (lf 3227975)) (node (lf 1026919682631073957) (lf 14631420108) (lf 139104396091621) (lf 125356405981236))) (node (node (lf 1677795335) (lf 3154436111) (lf 6241820755) (lf 68727731888189)) (node (lf 5704687621) (lf 34088551858198) (lf 68725987057755) (lf 3178785)) (node (lf 14966841505) (lf 1432179320012849198) (lf 9445746397716005126304) (lf 3211615)) (node (lf 10847144912193109417990) (lf 15906611405) (lf 7584211023) (lf 1966192))) (node (node (lf 92919001325701) (lf 26941189333009) (lf 51682885648454) (lf 1153060609606779068)) (node (lf 100615582834835) (lf 101717107974297) (lf 139103322218709) (lf 3162411)) (node (lf 1319057) (lf 125907840311429) (lf 130307497435301) (lf 3285391)) (node (lf 26940786663433) (lf 16040730831) (lf 62129789829200) (lf 136354475212896))))) (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 26391030824968) (lf 16040845519) (lf 132507192107217)) (node (lf 1207006484530044932) (lf 11215841098488869093392) (lf 122610110881991) (lf 7449862207)) (node (lf 100615582834823) (lf 101716973658265) (lf 139103053717709) (lf 3178801)) (node (lf 10805780625) (lf 5839118407) (lf 129757741613220) (lf 3219847))) (node (node (lf 11074117765) (lf 1433773) (lf 101553901350691461298487312) (lf 67076786634802)) (node (lf 13892968591) (lf 11289668611578937106450) (lf 136904298930389) (lf 3227907)) (node (lf 17593863946248) (lf 12685107379) (lf 123710025162959) (lf 3211583)) (node (lf 99517413531813) (lf 4765294601) (lf 1941613) (lf 138548666662936))) (node (node (lf 11208302727) (lf 11611185293) (lf 5704933395) (lf 1024123)) (node (lf 12013723795) (lf 846777897163571364) (lf 14967087323) (lf 3277077)) (node (lf 14698373275) (lf 12685107381) (lf 141302345490649) (lf 3244363)) (node (lf 25841275035655) (lf 6241755205) (lf 132507057627309) (lf 123157516910646))) (node (node (lf 2751537157) (lf 11879702695) (lf 119311307530437) (lf 563017030879117372)) (node (lf 30238247673875) (lf 105015777091735) (lf 68725718556749) (lf 3326241)) (node (lf 999887088542466190) (lf 5704884293) (lf 194620404039779) (lf 3309923)) (node (lf 127005875314855) (lf 6376005711) (lf 132507192058063) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 101716705222821) (lf 6510223439) (lf 132507057660081)) (node (lf 11610988677) (lf 132503030849681) (lf 122609976533143) (lf 7382745150)) (node (lf 14429642899) (lf 833265998702641304) (lf 9298167940976811344076) (lf 3309873)) (node (lf 1351717) (lf 5839052807) (lf 61029808136231) (lf 125353990062096))) (node (node (lf 1105927) (lf 1417261) (lf 132506252353741) (lf 1859795)) (node (lf 44533509529617) (lf 12550856883) (lf 1117015867454570708) (lf 3318163)) (node (lf 119309428007063) (lf 12819325083) (lf 14967038159) (lf 3350935)) (node (lf 125906229469349) (lf 4698177544) (lf 68727060930637) (lf 117659019165736))) (node (node (lf 11208417415) (lf 15906218125) (lf 14430150867) (lf 1007675)) (node (lf 945853788618670227) (lf 103366442524836) (lf 16846151899) (lf 3277079)) (node (lf 103364831690892) (lf 139100905971885) (lf 123709890961569) (lf 3178833)) (node (lf 56627600613383) (lf 14027432133) (lf 1080994217999302828) (lf 136351656640566))) (node (node (lf 2751668233) (lf 11745419407) (lf 118761551708356) (lf 141304224768221)) (node (lf 47832447000599) (lf 105015642742935) (lf 123709890978005) (lf 3309861)) (node (lf 999903581216882830) (lf 5704818693) (lf 59930162520101) (lf 3244397)) (node (lf 127005338427527) (lf 5302181903) (lf 131957436039342) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 792726454291169416) (lf 6510223437) (lf 1153054011731607728)) (node (lf 1216014783430647814) (lf 132503030800529) (lf 999917878962077846) (lf 141303956250849)) (node (lf 14429905047) (lf 4228358203) (lf 53332690001999) (lf 3277107)) (node (lf 29139809902597) (lf 12027736550504854511622) (lf 60480052314150) (lf 100065759117336))) (node (node (lf 1543626759) (lf 4094009381) (lf 1080987069898670284) (lf 2039929)) (node (lf 7674566190327676371080) (lf 1482805) (lf 1117015867454554264) (lf 3178765)) (node (lf 972865490711134344) (lf 9224227824150620029082) (lf 53332690051105) (lf 3342661)) (node (lf 125905692565637) (lf 1695949) (lf 13429734148748914294828) (lf 138549740404776))) (node (node (lf 1122313) (lf 4228259887) (lf 14430134419) (lf 138555311210682)) (node (lf 3556974597) (lf 30239992635415) (lf 9224371956933029675162) (lf 3244315)) (node (lf 120958896832652) (lf 1564735) (lf 9445746397716005191888) (lf 3277149)) (node (lf 56628540137479) (lf 14832738501) (lf 7584211047) (lf 1835104))) (node (node (lf 92919001325703) (lf 16040452239) (lf 52232641470487) (lf 141304224653501)) (node (lf 10256777027746147745798) (lf 855785096552431766) (lf 14832853205) (lf 3260711)) (node (lf 158336117121048) (lf 11953940565911115702276) (lf 59380406698020) (lf 3211631)) (node (lf 1384489) (lf 4058707078566841466894) (lf 62129856946225) (lf 125359358771296)))) (node (node (node (lf 4630814725) (lf 385069) (lf 7584096337) (lf 1007667)) (node (lf 11745239183) (lf 3959857203) (lf 119311441764505) (lf 141303889133792)) (node (lf 2214797335) (lf 4228341787) (lf 6376054863) (lf 3244349)) (node (lf 55528894341157) (lf 127008023044231) (lf 130857387704486) (lf 123155503644696))) (node (node (lf 4765048839) (lf 11879686309) (lf 1080987069898653840) (lf 140754200232120)) (node (lf 188435) (lf 32988906012708) (lf 6241869851) (lf 3244303)) (node (lf 155037179535378) (lf 1423171021246464044) (lf 53332622934048) (lf 3293511)) (node (lf 1026915284316102788) (lf 1679437) (lf 132507057823949) (lf 136351522422836))) (node (node (lf 2751537159) (lf 7449468967) (lf 5704933445) (lf 68726792364093)) (node (lf 1243022086067339268) (lf 30239925518358) (lf 68725718605909) (lf 3211553)) (node (lf 12819062935) (lf 12819325111) (lf 9445746397715736690848) (lf 3318163)) (node (lf 100617059377319) (lf 15906480269) (lf 7584210991) (lf 2031736))) (node (node (lf 92919001391241) (lf 62125695688745) (lf 51682885648406) (lf 1139548160517701820)) (node (lf 118207768879251) (lf 136901614297269) (lf 15101305045) (lf 3195179)) (node (lf 1843361) (lf 125908377182341) (lf 129757741859012) (lf 3309935)) (node (lf 26940786647049) (lf 14027448463) (lf 62129789829168) (lf 138553498501216))))) (node (node (node (node (node (lf 141838207991812) (lf 138553901154406) (lf 141838207991812) (lf 141838207991812)) (lf 101716168335525) (lf 16040714383) (lf 141303419363537)) (node (lf 9731940485) (lf 11216124826914795126800) (lf 119311441649815) (lf 8188182622)) (node (lf 118207768879239) (lf 136901614280873) (lf 14832804045) (lf 3211569)) (node (lf 15100813465) (lf 6912860231) (lf 1892455) (lf 100065222246416))) (node (node (lf 13221601413) (lf 1532077) (lf 132506252353743) (lf 2056419)) (node (lf 927837190414786694) (lf 12282405043) (lf 123709622493337) (lf 3252619)) (node (lf 101715631349911) (lf 12685107355) (lf 15101321431) (lf 3277119)) (node (lf 95119098552453) (lf 5436399625) (lf 68727060930661) (lf 100066832859176))) (node (node (lf 13355786375) (lf 15906218149) (lf 6107619411) (lf 8389615707)) (node (lf 14161207443) (lf 103366442524850) (lf 14832853203) (lf 3326229)) (node (lf 12550627475) (lf 139100906021045) (lf 123710025179297) (lf 3260747)) (node (lf 56628003282983) (lf 7315497029) (lf 139104127590605) (lf 125356540198966))) (node (node (lf 22541666230281) (lf 12819243183) (lf 121510599237829) (lf 563017030879117372)) (node (lf 47830433718291) (lf 101717107859607) (lf 12839366271999406669900) (lf 3178789)) (node (lf 999903581619568790) (lf 6778626117) (lf 15504023779) (lf 3342691)) (node (lf 127004935774343) (lf 7449747535) (lf 132507192058031) (lf 136353669906516)))) (node (node (node (lf 9798992004) (lf 101716168319113) (lf 7583965263) (lf 1153054011731837136)) (node (lf 13758472325) (lf 97318390276241) (lf 999917878962176198) (lf 141304224751857)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 1826911) (lf 3326257)) (node (lf 29140078370853) (lf 6912794631) (lf 60480052543558) (lf 126453501706256))) (node (node (lf 1543577607) (lf 3288703013) (lf 123709085556881) (lf 1859763)) (node (lf 2951623176328392572936) (lf 12282388627) (lf 1008925627905638552) (lf 3326211)) (node (lf 119309428072601) (lf 16845889723) (lf 1008928926708973774) (lf 3178821)) (node (lf 125905424130181) (lf 5369282568) (lf 68727060930605) (lf 123156577386536))) (node (node (lf 13355901063) (lf 8707709976289488437388) (lf 14698586323) (lf 16980599003)) (node (lf 3556974611) (lf 1499191) (lf 14967070875) (lf 3293463)) (node (lf 120957017735308) (lf 16980091061) (lf 141302345441489) (lf 3162451)) (node (lf 30239724199943) (lf 14832771277) (lf 1135039063399170220) (lf 138550679928886))) (node (node (lf 79790579942186610048679940) (lf 16040452263) (lf 120960574963908) (lf 141304224768189)) (node (lf 47832446984211) (lf 855785096552530086) (lf 139103322218715) (lf 3326245)) (node (lf 1318945) (lf 6778560517) (lf 55531981545509) (lf 3309933)) (node (lf 127005875298439) (lf 7449862223) (lf 131407076245678) (lf 131955757547606)))) (node (node (node (lf 106501) (lf 828755251310133384) (lf 7583965261) (lf 1153054011597390000)) (node (lf 9731956871) (lf 1080961229026328744) (lf 999917328870719638) (lf 141304157634800)) (node (lf 118209782145159) (lf 4094124083) (lf 6510338135) (lf 3309875)) (node (lf 55528894308389) (lf 127008023109831) (lf 127008828350631) (lf 1245208))) (node (node (lf 4764852231) (lf 7315234853) (lf 1008921229322190992) (lf 141303956054201)) (node (lf 7674638256168252850316) (lf 4094074931) (lf 6376104027) (lf 3260685)) (node (lf 972878685320454294) (lf 1548349) (lf 53332689952801) (lf 3162439)) (node (lf 125906229436549) (lf 1794253) (lf 13429788193594314162220) (lf 1474612))) (node (node (lf 1140924423) (lf 7449485359) (lf 981902380739747986) (lf 2072701)) (node (lf 5704458245) (lf 34638307581975) (lf 1810525) (lf 3277083)) (node (lf 12819112087) (lf 4228341815) (lf 8302034753247350751392) (lf 3293533)) (node (lf 10846928735012546469894) (lf 15906480325) (lf 62129856897103) (lf 1867876))) (node (node (lf 84122371432581) (lf 8781505959783715618958) (lf 47834326425623) (lf 1153060609606910172)) (node (lf 10256777044238822162438) (lf 855784546461073558) (lf 16980353243) (lf 3309863)) (node (lf 158336117121040) (lf 125908377247941) (lf 55531914428452) (lf 3244399)) (node (lf 26940786663461) (lf 14027448519) (lf 62129856716849) (lf 126458870415456)))) (node (node (node (lf 9463472261) (lf 483373) (lf 6510223377) (lf 811091)) (node (lf 13892722831) (lf 3557187603) (lf 136904298930391) (lf 3162371)) (node (lf 1677910025) (lf 3959840795) (lf 12913153249393756520526) (lf 3309885)) (node (lf 10773132750418941878276) (lf 117661570228358) (lf 127008761233574) (lf 125354526933016))) (node (node (lf 2582715319200744800263) (lf 12685025453) (lf 1728595) (lf 16711876792)) (node (lf 417811) (lf 103916265447603) (lf 6376087635) (lf 3178773)) (node (lf 1269907) (lf 1423205656064114740) (lf 53332622835744) (lf 3342663)) (node (lf 1026919682631049348) (lf 5436448837) (lf 132507057823917) (lf 1490998))) (node (node (lf 1140924421) (lf 4228243471) (lf 6241820741) (lf 68727664902236)) (node (lf 1243039678253383684) (lf 34088551759894) (lf 53332555767885) (lf 3244321)) (node (lf 14966546583) (lf 12819292335) (lf 9445746396616225063072) (lf 3162467)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 7449927759) (lf 2064508))) (node (node (lf 684626317392527492) (lf 26941055115281) (lf 47834259308566) (lf 1153060608667254972)) (node (lf 10268893319) (lf 101717107875993) (lf 139103322218701) (lf 3244331)) (node (lf 10805780625) (lf 116561924366468) (lf 129757741858980) (lf 3342703)) (node (lf 26391030841380) (lf 14966972615) (lf 62129789599792) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea407c38b08f5 0x19f2408c3910a2a 0x1dc00748138a12 0xd2c166481580e2) (w 0xa9c17841b18362 0x20660d582cc902f 0x11f240dc6450d15 0x186c230481d8882)) (q (w 0xdac2bc481f8cbe 0x186c34548218b4e 0x164c31082dc9047 0x209e1c58480904b) (w 0x20a61ec83d502a5 0x88c1ac81c305b1 0x1a9c37386ff0342 0x1c34f86a50d42))) (q (q (w 0x20b6317859c9057 0x11aa417c5d50d11 0x148c1dd4831889e 0x11f241ac5291067) (w 0x18a423548378c46 0xa6c16d48398cee 0xb2c10782c69077 0x3e407f800e841f)) (q (w 0x1bd63bd86f4907b 0x1f7441fc30b0f51 0x210e34887d49083 0xc143d448458fbe) (w 0x21262b1858e908f 0x1d0a425c8410c81 0x6043ea484d8f0a 0x214630f8576909f)))) (q (q (q (w 0x214e3d482ff0f7d 0x21043cb48558f2e 0x2166322868690af 0x1a1a42dc5270921) (w 0x217e23d885d8c36 0x1a22430c8470f2d 0x1b2407948638c8a 0x219e0bc816290cb)) (q (w 0xb62434c6c901e9 0x59212dc25f04b6 0xf7433e486b82f2 0x135c2d2867c90db) (w 0x21c62dd867e90df 0x19e2356c6ad0d9d 0x211c3db46cf8c56 0x1c043ae8748908f))) (q (q (w 0xbca439c2230766 0xaac163487583c6 0xfb41f9885e90ef 0x88c358870287db) (w 0x1c0e226846a87e7 0x19ea43cc6210aed 0x5e409a487b869e 0x1b2e3c086ca90fb)) (q (w 0x11aa43fc5d50d19 0x141c1dd48818a12 0x1ac4368488389ea 0x221611e822a8da3) (w 0x221e28585c10cfd 0x1682444c13f001d 0xd3c163488b83ca 0xc1c31d488d854e))))) (q (q (q (q (w 0x22462d2867e911f 0x1252449c1870269 0x192c34548958a4e 0x226631882f2912f) (w 0x155244dc61d0d15 0x13dc1dd489d89fe 0x1c063808222913f 0xeea450c50310f5)) (q (w 0x229626288a387aa 0x229e2e182910c2d 0x22a608280fb001d 0x1982455c88308d5) (w 0x40c0b548ad8c8a 0x11b4452846a915f 0x8a42668654914b 0x113445284909163))) (q (q (w 0x22ce22688aa914b 0x11ac159866d0c65 0x22d622688a501fa 0x14ba45bc3d70b9d) (w 0x58c1ff84cf899e 0x194c31948b982d6 0x22f628b847a9177 0x1dd245fc2290ca9)) (q (w 0x23062f183b3109a 0x5aa461c3630751 0x1e0435248c582f6 0x232600386ff118f) (w 0x15f42c082470b9d 0x904123821a9197 0x195431948cd8b9e 0x23461a6822a919f)))) (q (q (q (w 0x2342469c4d708dd 0x231c3a248d1868e 0x1952463c3b3000e 0xabc31982f1065e) (w 0x235e1be88ca91ab 0x15d246cc29b0579 0xcdc33048db8c32 0x237e15382c891bb)) (q (w 0x1352470c4f709a9 0x50c47044d58286 0x238e2e3857e91c3 0x239615886510c65) (w 0xb62473c62105b1 0xd4411548e98536 0x142c44f48eb8692 0x23b64758154913f))) (q (q (w 0xd82477c1970aed 0xd860b58165065a 0x332357c6b10d5d 0x1e0c3a046b18556) (w 0x23c604283b30d6a 0x1604120860b116d 0xc1c0d6857f0436 0x118430f85728c17)) (q (w 0xd74121822a916f 0xa9c40b82c9058e 0x23d6156863291e7 0x23de16082e10619) (w 0x8aa47cc19703fd 0x191432f48fb855a 0x23fe327863291fb 0x19441dd85cb0455)))))) (q (q (q (q (q (w 0x23ac33f867b0c9e 0x65c2bc4901913e 0x24161b587d69207 0x1502483c44108f5) (w 0x17141dd4909883a 0x171630a861107ee 0x183e30a82410c1d 0x7c2485c49b0c71)) (q (w 0x22e2486c2650416 0x1b41d7490f82de 0xe0c489c41d1223 0x245e0768480922b) (w 0x18543ed49198a2e 0x1ea248dc39f07ee 0x246e48d8915922a 0x247602881f104ca))) (q (q (w 0x5b2487c531121d 0xffc307822b0282 0x1f6c1cf840307ee 0x7ac17182e7122a) (w 0x247e2cc8051123a 0x145c48bc9170f7d 0x1f4c48f81e51243 0x242c3e8491f8706)) (q (w 0x247e31d8797123e 0x1eda491c36b08c1 0x169432f4925860e 0x1f6a494c57f124f) (w 0x197c2d285a70c22 0x166432289290fae 0x82c10384e10b2e 0x1a94003492b8c76)))) (q (q (q (w 0x232411146a58d4e 0x23260e082008d4f 0x134c066492d80da 0x6dc319800f0caa) (w 0x7c418682290582 0x1eda269c63b0cae 0xf442e8492f85fa 0xeb2498c6110c2a)) (q (w 0x1b41d6493386d6 0xdac49bc7a9126b 0x89c32a49398fae 0x18cc0dc83b71277) (w 0xa417082fd06fe 0x16942bf857d09a6 0x116432b86450cbe 0x5040b344d389c2))) (q (q (w 0x120c24384d2927b 0x14c422c8639095e 0x1e5c49583831272 0x18ec0288597123e) (w 0x247e1e6837e89a7 0xeec45dc4531175 0x24fe01481b89257 0x197a4a0c3f30efd)) (q (w 0x23ec1784943878e 0x23524a2c1eb11f7 0xa4007837f076e 0xb1246ac57d0afe) (w 0xcbc3194947854e 0x8ac4a282ad1293 0xaac007494b83d6 0x253e1638819129b))))) (q (q (q (q (w 0x1eda4a8c1e10455 0x120c46a495381b2 0x1a2246ac63f090e 0x10741d7495586aa) (w 0x25664a9879692af 0xdfa4adc1b3128d 0xbf446a495d87ae 0x18cc32a822903e2)) (q (w 0xdfc22a82ab076e 0x15f42bf8029001e 0xbf446f48d580a2 0x1914270892692bf) (w 0x15fc0d688d492c3 0x11642cb895912c2 0x1bfc11148d58cae 0x258630c85728dff))) (q (q (w 0x24da3a2c7450765 0x258e48289378706 0x25961a583450455 0x258c0f08307129e) (w 0x1e5c46a805112b2 0x118430d866291ab 0x258e1b583a892b3 0x8ac0f8865111e9)) (q (w 0x185430782650416 0x259e31582ca8c1f 0x1154472496990f6 0x6bc0d4800f0456) (w 0x25ae014837e91cb 0x19fc16182430371 0x15f4014837f07aa 0x23de10388f692db)))) (q (q (q (w 0x6ee16182430375 0x25b40dd889f0cfd 0x24e20ddc20708b2 0x23dc3194207840e) (w 0x81c2e383bb0c9e 0x120c31d83830376 0x1e5c1cb85970c72 0x1ea448987da8377)) (q (w 0x6ec103c68f0706 0x90c16348f78f2e 0x1f5c1b589349273 0x10744b187d692db) (w 0x1441c187db11ca 0x1a3c47b81e10b2e 0x1a3c3ed41bb8376 0xb14337863291cb))) (q (q (w 0x3c0d8822a8cdf 0x14433782ab0552 0x32606482b28363 0x18fc24181b112a5) (w 0x258a0d8c1e10b2e 0xc1c4a9466f883a 0x24043cb81bb0362 0x5520d8c39703c2)) (q (w 0xa6416548f7810e 0x251e17e894692df 0x24560d889150f2d 0x15fa4b8c2fd102d) (w 0x8fc33f49738b92 0x14430783cf0b8a 0x25b43d945c58b96 0xeec11588e30b8a))))))) (q (q (q (q (q (q (w 0xb84319864f0ca2 0x25b22e2c3830c6e 0x1a3c3d9894b12e6 0xe0c24885c50c76) (w 0x7ac1cb85970b32 0xeec471896c8b8b 0x120c31c868f0f66 0x25b22e5c38308a6)) (q (w 0x1ecc319866b0afe 0x18e431f868f05c2 0x121424385c48cd7 0x165c1c185cb0cd6) (w 0x239431d4485872e 0xafc44f867a8b8b 0xeec3278633061a 0x18dc3ed86110b82))) (q (q (w 0x7c413283970b32 0x245424285c500a2 0x165c3cb81bb0362 0x6ee47286388363) (w 0x6ea0d8c9150362 0x6c648a81b10906 0x1a0ddc4df08c1 0x80215fc6a10d3e)) (q (w 0x6c43ef448580da 0x110445e41b191aa 0x172e07184808b8b 0x1f4c22083831179) (w 0x4920d8c1b10cd7 0x17143e9469f81d2 0x2356392835a8d43 0x14f2472c1430775)))) (q (q (q (w 0x126c48e49158a2e 0x16640f081eb0fa2 0x247631c81b10f2e 0x118c4b6c8eb0cf5) (w 0x11cc48d879688c7 0x19fa48dc59900a2 0x8fc12089758a12 0x18a42314241852e)) (q (w 0xe7c1fb82410c1e 0x1442398531095e 0x18ec48e86390b2e 0xe7a120c91b0b32) (w 0xe0c490429787ee 0x9063cb824103ca 0x14c425783971201 0x1f4a231c639123a))) (q (q (w 0x18e412084630936 0x118e14d82dc8483 0x1f4a0d8c1b10fa1 0x135c23549018a2e) (w 0x247627983ba9237 0x2486236846b07aa 0x2482282c5051239 0x24041cb849b089a)) (q (w 0x1e5c10382409203 0x107429f420783ca 0x11ac22687d28483 0x24041c189170a12) (w 0x24063cb82070362 0x245e3df89190fa5 0xe0c10389010936 0xb72103c1b10f2e))))) (q (q (q (q (w 0x22ca480c47f0c46 0xdf42c0491d872e 0x5260a4816c92ef 0xe5c0b6c49b1165) (w 0x25e6014800e9167 0x12ba4bdc06d0249 0x65c100497d88e6 0x260645981b092ff)) (q (w 0x5424c1c051073d 0x260448b4985827e 0x2da48bc7970706 0x1e0c36949818112) (w 0x5b60b689828da7 0x2344c1c293016d 0xd7409f822b001e 0x5ec462898782ca))) (q (q (w 0x38c29f841f0f12 0x100c1fb83ff024a 0x1e5c028839f00da 0x245c0f287a903d6) (w 0x145c29882070d36 0x107c29f48c58fa6 0x1444c3890e9313 0x243e0b8878902de)) (q (w 0x50404389830455 0xbb40858169001e 0x100c1fb83ff121e 0x5bc0b8878902da) (w 0x144298869b118a 0x7ac0d882070f2e 0x5b60d888b3122e 0x6c6314893b1295)))) (q (q (q (w 0x1eb2176c06d12fd 0xabc31948b38a2e 0x136c48a48c588a2 0x245609f80cc921f) (w 0x1ea248bc451055e 0x261e3df894b83ca 0x81c0b684d30fbd 0x81e485839e82db)) (q (w 0x1eda269c6450cc9 0x262e31f86658612 0x5b24c6c16d0952 0x1a843e8498f8cca) (w 0x18fc25183831323 0x26364c6898f02da 0x5424c9c0cb08ad 0x194419483330a1a))) (q (q (w 0x128c31f49958a62 0x5b44ccc303132f 0x266c2e287f29337 0x115c319499d8706) (w 0x26860bc816c933f 0x18cc4ca808d0455 0xc0c00f813305d6 0xba417588b8932b)) (q (w 0x23ac0aa866d0c66 0x2c22b89a1132a 0x26741da84030a62 0x266c028839f0772) (w 0x19b62cb81eb02da 0x22a4007813f10d5 0xe7c20183ff0cda 0x1f440b6899b00a2)))))) (q (q (q (q (q (w 0x19b60b683030c76 0x19b44cac4a90c7d 0x1f6a336c16d0606 0x24fc2be466f8cde) (w 0x26762e388e31337 0x2c0dc837f0b01 0xeec32786330566 0x19bc3eb89a1933a)) (q (w 0x89415a83830912 0x19be02881f10452 0x26744d084530775 0x26860818490933b) (w 0x19bc4d0848b02d5 0xad411488b504d6 0x1a3c02881f104da 0x128c31f830b0c72))) (q (q (w 0x18e445a87d102f2 0xc2c02881f10452 0xe5c15a84a30c7e 0x19b44c6816d0b2e) (w 0x22d634786148cdf 0x2e440a84511101 0x205620183f702fe 0x1e2403582830405)) (q (w 0x1f6c4c884a9102a 0x9941cf83830382 0x22d402881f503e2 0xfdc0fa81f104ca) (w 0x264240ac051073e 0x18d440a8841132a 0x19b40b685990706 0x50c0a8466d8cde)))) (q (q (q (w 0x205609f81628cdf 0x4da336c66d0fbd 0x197a4c6c10302f2 0xba44cf49918b4e) (w 0x5e443588b9027e 0xee40d8c4030362 0xc0c31f84a3073e 0x5b4298859700a2)) (q (w 0x268633684590cae 0x32432a89930c65 0xcb645c8165065a 0x5aa4c9c4a30fa5) (w 0x7c4136826b02f2 0x264c31f89a38616 0x324433499380a2 0x264c24488b10c66))) (q (q (w 0x7c4114826d04d6 0x144251863f0616 0xe7a4d2c2b50cae 0x26944c989a787fe) (w 0x25042f1499380a2 0xffc251839e9283 0x264c18189a10c7e 0x165c02883830b8a)) (q (w 0x6c24c9c66d02da 0x128c1cf83b907fe 0x14418189950c7e 0x195c0b685310b2e) (w 0x5e419641b18cda 0x128c1cf83b90806 0x14c402889950c7e 0xcb602889a3056a))))) (q (q (q (q (w 0xe7c25188a50fa1 0x2652452c3ff00a2 0x229419649a18616 0x195c0b685970362) (w 0x12420d8c9930cda 0xacc467432d889a 0xe0c28b8480914b 0x12a448e87d301c6)) (q (w 0x267a48ec1b102da 0x5a415981430caa 0x9b4135810301f2 0xc2c09381f10452) (w 0x49e15a86570606 0xcce19983310c65 0xccc0b4832b1291 0x40407c8457114a))) (q (q (w 0x4a41cf83b90806 0x2474093863f0946 0x195c0b6859700a2 0x49e0d882b50cda) (w 0x49c028848d134d 0xcec33041278362 0x22c431941298b5e 0x58c0b580c90912)) (q (w 0x1d6a0d8c2290206 0xd4a195c3b3109a 0xc2431f4327864e 0x9ac0bc81b0891b) (w 0xc0c18581f104da 0x12344c6865700a2 0x19b40b685970946 0x49e093898e8363)))) (q (q (q (w 0x26543e881b10cd5 0x1a1a093c16d024e 0x404178416d8bba 0x165e25486388363) (w 0x15fa335c2fd0c75 0x12ac246466d87ae 0x22960368202909b 0x155a48ec36308e1)) (q (w 0x16942bf494987ee 0x263e226846c931b 0x15d20d8c3030361 0x126c31f49938c42) (w 0x268e1cb84ae933f 0x269623f861f0b1d 0x1a1a4d3c09d0171 0x129431e49a98baa))) (q (q (w 0x26b634a863a9357 0x123a4d7c5670b3d 0xa9c16349b18a4a 0x26d630c865e9367) (w 0x17542ca49b78ae6 0x13c02882f29373 0x26f620085ec9377 0x21ca4dfc24502a9)) (q (w 0x164a4e0c5df0bc2 0x159c2ce49c38c3e 0x271e0e58594938b 0x17542c749c98baa) (w 0x27362ea85fc9397 0x19824e7c5270ab9 0xe0c2d149d18b4e 0x15e24eac5d313a7)))))))) (q (q (q (q (q (q (q (w 0x1a5432049d78b4e 0x276e21083b093b3 0x27413b49dd80d6 0x7041c1859e93bf) (w 0x278e0f582ee93c3 0x11fa4f2c6450cc5 0x50419a49e79386 0x27ae24c832c93d3)) (q (w 0x5424f6c3630aed 0x16ec33c49ef8282 0x27ce1c5847e93e3 0x167a442c2671109) (w 0x18bc16249f5808e 0x27e61b183b093ef 0x1a4fdc62f0591 0x1ac1d846af8d5e))) (q (q (w 0x27fe04e816a93fb 0xbca500c1b70591 0x9ae153881704d6 0xb22501c5630b21) (w 0xd5417a49399272 0x1e22503c1c1140b 0xca43194a098316 0x28361c587d89417)) (q (w 0xd7c17a826d02d5 0x284621980ba941f 0x164a509c02502a9 0x285e1c58a158ac6) (w 0xeb2479c26b11e5 0xe2c2ca4a198716 0x1341774a1b8baa 0x287e27d846a943b)))) (q (q (q (w 0x1f6a510c5670b35 0x160a511c7890506 0xdac4014a258c4e 0x9412281bc944f) (w 0x32619880c89453 0x26ca198c49d131d 0x18d442549b385fa 0xfb628e83ec9097)) (q (w 0x1a355c6ab000d 0x1aa400346a38d46 0x1aa637d8222800f 0xa92111c6fd0445) (w 0x1c5415246fb8e26 0x1c4e38b82a48dfb 0xeca152c7110549 0x1d0c1d947118e82))) (q (q (w 0x1c5e3a383b28e2b 0xeca3a0c7490765 0x1d4422543b38e96 0x112e3a7844a8e87) (w 0x15923a3c7630ac9 0x1d842b247498ece 0x1d3e3b285648e97 0x1c8a2b2c75f0ac9)) (q (w 0x1e0c39b47238f06 0x1d463c187728e6f 0xa92354c7830d51 0x1e0c38842a58f06) (w 0x112e3c1844a8e23 0x1b022b2c7830ac9 0x1e1438d46c18f0a 0x1d7e3c2876a8e37))))) (q (q (q (q (w 0x88a351c7850d45 0x1e1438a42238f0a 0x1d2e3c2874a8e2b 0x1ba2361c7810d85) (w 0x1e0437946e98f02 0x1cc63c087308de7 0x1bea39dc7810e75 0x1e043a346fb8f02)) (q (w 0x1bae3bd86ea8e8f 0x1ada3b0c77b0ef1 0x1dec38546b78ef6 0x1e3bd80068e17) (w 0x1b8a38bc77b0e2d 0x1d7439946e38eba 0x1cf63ae873c8e67 0x1aaa3abc75d0ead))) (q (q (w 0x1d743a046ab8eba 0x1cae396872a8e83 0x1b62377c72d0ddd 0x1cb437c46d98e5a) (w 0x1b1e39686c68df3 0x1ae2390c72d0e41 0x1cb437246b98e5a 0x1c3e396870e8dcb)) (q (w 0x160a396c94505e9 0x135c31686690b4a 0xaf23aec47108da 0x6f23b1c19710f2) (w 0x1d9616489390042 0x167a3b3c9930579 0x92c33d476b83ca 0xf5c31487738b9a)))) (q (q (q (w 0x1de641c846b08e2 0xf1c439477b89f6 0x1e062ba85770466 0x11243c1c38d0d49) (w 0xb223c2c47d0902 0x1dcc33b48798356 0x251621385548ee7 0x18024c9c451001d)) (q (w 0x65c15e4a2b8842 0x28be1b1846e945b 0x28c64e8861d1459 0x552519c5d30d11) (w 0x28de1668a359452 0x231a4dac9b50ae9 0xec251cc4450886 0x6342bb4a3b883a))) (q (q (w 0x28f6230861f059a 0x18f251fc2470b99 0x7343534a418936 0x18ac1634a43838e) (w 0xaa41634a458cf6 0x81402a80ba948f 0x29260fa818d1452 0x1642525c0e50d49)) (q (w 0x29362b185d50396 0xeca44bc513112d 0x4f2208c4110836 0x18ac33e40c38186) (w 0x29462d485fa949f 0x1a32529c6290925 0x3944634a558bee 0x296615086a694af)))))) (q (q (q (q (q (w 0x193c295845311c1 0x115408680cc91c3 0x297609f82ab14b7 0x3dc52fc0070d99) (w 0x1d043b785b894c3 0x299651c846094c7 0x35c06880e90d5d 0x1643574a67824a)) (q (w 0x29a60688a6700c2 0x394535c2a305b5 0x29be26c846094db 0x29c626c85130a79) (w 0x2242539c1db03fd 0x188c16d489189ae 0x29de328867a94eb 0x13aa53cc0070d89))) (q (q (w 0x12dc53dc7110ea6 0x29fe0bd878894fb 0xf5c16580290701 0x19ec33f846f0c56) (w 0x14c434e844d0a12 0x72c2c94a818be2 0x2a1603682049507 0x18024e5c5631395)) (q (w 0x10741d882050ae2 0x187416c4a8780da 0x1b41b583b09513 0x2a360e482dc9517) (w 0xb6c06b81c914b1 0xd6a52cca6d05be 0x2a2c3eb4a8f8c9a 0x2a4e3e88a91883a)))) (q (q (q (w 0xb74525c0e91495 0x2a5415180e0952b 0x2a5e36182010332 0xec42a0836311a5) (w 0x17ea469c06d083a 0x2a043e94a998baa 0xe52540c34f1526 0x138447e4a938392)) (q (w 0x2a762d385729537 0x2a6a54fc64513a1 0x1f5c3e88a9b8b4e 0x1c6419e4aa18fbe) (w 0xc64552c6a91547 0x35c06886a4954f 0x2a865408aa09553 0x2a9e3348aa70cbd))) (q (q (w 0xd8c2bc81fd0761 0x2aae2d3844d08de 0x2ab61ec80270701 0x2aaa557c15508de) (w 0x169c55384d70a72 0x1f7c15a827d0502 0x2a043eb844d11a6 0x192433148d39542)) (q (w 0x234c54387d69503 0x2a1e3188aae91a7 0x2a860aa8a290596 0x23f2469c8d30fa5) (w 0xd5c1114aa78b4e 0x8cc1438a590e0e 0x95412b868894b3 0x95412b868c9557))))) (q (q (q (q (w 0xc42559c2871563 0x2ad616682cb054e 0x16409280390401 0x16dc3af8706956f) (w 0x8cc1e1875f850e 0x2aee1b588b69573 0x14dc0b88ab11572 0x1da42db4abd9516)) (q (w 0x8cc1e18abf8e22 0x2b0422189229583 0x2aec2a0853d07ca 0x2aba55ec8d3157a) (w 0x1f442268509069e 0x8cc55f4ac182de 0x94c5448aaa9587 0xf41ca4a8984aa))) (q (q (w 0x8bc3c082010ac6 0x1ce45448287043e 0xfa428987150e0e 0x2b1e2f18686958b) (w 0x8bc3c086190ac6 0x1c1c3ba8287043e 0x1aa43824ac98e2a 0x15e2566c2871597)) (q (w 0x2b043ef4acf8036 0x1c443a64abd957a 0x2b061ab82d88e9b 0x2b02568c2330b6d) (w 0xd7c4ef4ac18542 0x4940fd82dc93bf 0x1abc1b7893495a7 0x2f407483b3158a)))) (q (q (q (w 0x144c1f2806d024a 0x25be0c6896e958b 0x2adc07b86d10765 0x1c14128828695ab) (w 0xd341a387110456 0x2b540c6822f156a 0x1b420a8125017a 0xf9446981f50236)) (q (w 0x10545624ad78a26 0x1bfa562c8d315ae 0x2b1237dc31b0df6 0x2af42a0853d083e) (w 0x2b162f18688957b 0xeca55ecabd0fbd 0x16c41438ad78e1e 0x146432f8aab0462))) (q (q (w 0x2b6632289e50a26 0x2b6e12a825305bd 0x2b6256ec25505b1 0x107c56c4adf82e2) (w 0x19a256cc54111a6 0x22da570c5b30462 0x26da571c5b106e2 0x1c324dbc5b1077e)) (q (w 0x29e40704ae58e66 0x234c56f8ad894f3 0xc545664ad9957a 0x5c44f2881b1562) (w 0x2af45708ad90a7a 0xec2c94abd91a6 0x2b7e2b1857495b3 0xfa4570c3ef0b1d))))))) (q (q (q (q (q (q (w 0x2b6601c8ad895cf 0x7f43108ab90ae9 0x2b6e0928ad315b6 0x15ca568c3c315a1) (w 0x76c2424ae98ac6 0x2b3e0cc8ace95d7 0x23463ef88d10595 0x137c0704aed854e)) (q (w 0xa1c38386c10e2a 0x2bb40928251017a 0x63411781fd0332 0xf2455f46c1856a) (w 0x1e063c08575043e 0x2bb61e283c90af1 0x1a943aa80d109d5 0x1a22577c7450e2e))) (q (q (w 0x178c10f8af186b6 0x1c3c3be8aab050e 0xecc3a086190e4e 0x2b0c56f85750e2e) (w 0x12dc29a86c115da 0xf2c47846c18a32 0x6645308035015e 0x2bb456a48f1817a)) (q (w 0x9fc09280bd11e2 0x12dc28c86c100ce 0x112a13fc5350a66 0x30622d84b90182) (w 0x1f7c22dc34f1569 0x7d408d818d0d83 0x1d7e119875e91e3 0x24b4153811505ed)))) (q (q (q (w 0x15d430c868b06aa 0x5c44788aed0ebe 0x178a478cab111a6 0x1bec1f386250ac6) (w 0x1d44060868b0d0e 0x494382864d017a 0x8bc0fe8287159a 0x2baa37dcab1056a)) (q (w 0xf9c2f1877f0df2 0x2b7c2ba86190d0e 0x2ac455c86fb156e 0x46c36046fb8a7e) (w 0x18643c046c183ea 0xbdc1aa88970d16 0x1b040c682010382 0x19c209812501c6))) (q (q (w 0x2ac4478853f0df6 0x2af43df82a704fe 0x394351427f91a6 0x49438386c181d2) (w 0x8bc0fe8199050e 0x6c52b8ad28df7 0x2b0c2ba85790c42 0x2123c0cab715da)) (q (w 0x1ad404a80af0796 0x39435182bf0d76 0x66437d812501d2 0x14643c0822f03fa) (w 0x1ad629a8533096e 0x188422f8a590ae5 0x7dc0fe82dd152e 0x1b0411782870e12))))) (q (q (q (q (w 0x8bc0cc82870e0e 0x1cf41ca83ae8d77 0xeba360c5e30efa 0x7ec0e486c107d6) (w 0xb5c10046c185ba 0x1a2c34386c10242 0x2b7c2ba86210c32 0x14e435d8aed0ebe)) (q (w 0x178a35dca8902e2 0x1a94343877707ce 0x2adc07286190036 0x2b6c56f85750af2) (w 0x107c5448ab90df6 0x2a2435a86bb0a7e 0x2af446982b504fe 0x1ad6326868a84ff))) (q (q (w 0x2b6235dc3c90ae5 0x113423746c18ac6 0x1d7e2d286768df7 0x19842b680c10c49) (w 0x1c14566831b062a 0x5c429a82871036 0x30611786451556 0x2bc2998413158d)) (q (w 0x1adc3858085050e 0x1b0435f86c50ea2 0x2f453c80e1006a 0x7f40cc80c1024a) (w 0x2aac27184e1045e 0xfac48840358c8a 0x14e429a86871592 0x2aac26d84e302e2)))) (q (q (q (w 0x1ab407b40c18c8a 0x15dc2b181db0dee 0x49405e8a790036 0x2adc3228aab0402) (w 0x3de2d9857881c3 0x146429f83e70d0d 0x16cc11886608827 0x72c16b8ac48d6f)) (q (w 0x19c100812501c2 0x1c543828775050e 0xd406084130e22 0x136c27184e1056a) (w 0xd632286b71556 0x1892060c44d145d 0x1982070c6590ada 0x10341d7456d92c2))) (q (q (w 0x1e0605e8a788ea3 0x1892478c65d0af1 0x107c1d8492d8ac6 0x16cc46d86b694af) (w 0x2af401a827e8d6f 0x7ac17b403591a6 0x296602c869e84ff 0x80201ac0350fad)) (q (w 0x10541d94a798032 0x6640308204952f 0x49401c878080c3 0x6341024ab78406) (w 0x1f7c1a78ab9956a 0x1b455b4abd83ea 0x2ade01a82b500c2 0x1f7c1a7806d1571)))))) (q (q (q (q (q (w 0x138401a81f50236 0x3041d84ab9956e 0x135c3e8806d0183 0x2ad2561cab90a72) (w 0xd543454a35946a 0x14e45458ac2958b 0x6342bc4ab99572 0x2b1e19b89e49587)) (q (w 0x2b261df83c3116d 0x80c23080391471 0xec4564840d024a 0x2adc036836b01ae) (w 0x28d255bcab9006a 0x7d408d8abd158e 0x178a55ec16f00da 0x2af455b47778eee))) (q (q (w 0x231a55ec0351572 0x1114564840d007a 0x118454583ad0886 0x2b1e1b5806d0406) (w 0x1a22569c5190d15 0x22145244ad58c9a 0xcdc0b58ab506ba 0x2794296809f0856)) (q (w 0x13d428387df0776 0x2b6e08a81f50a12 0x2b6c563cac70fa1 0x1e243ed816f0236) (w 0x8aa56dc06102e2 0x292411e8aeb851a 0x10ac19b8a47156a 0x141c3ef83bb13ca)))) (q (q (q (w 0x2b1c0fa850909ea 0x46c0308adb0622 0x2af455c803503ea 0x1e2446987db02de) (w 0x2da01acab702e2 0x2552030c09f0856 0xe5c20448d38ba6 0x14b404f842b0bca)) (q (w 0x38c0e082f68813 0xd601a87d692ab 0x291e3a0876f0b69 0x170c1274a498472) (w 0x2ade32889e8956b 0x2ae62f381eb0b39 0xcf201ac0350fa5 0x110c2304abd86ae))) (q (q (w 0x2b6e1ae822a958f 0x15da579c6510cf9 0x193c1dd4af58ac6 0x2be621f846095ef) (w 0x125257dc5d30d0d 0x9bc1154afd8706 0x189c328859f0b36 0x2bfe33f867b0b86)) (q (w 0xe02580c087016d 0x2c0e235846d07aa 0x29a41d94b058016 0x2c262f385a0960f) (w 0x492585c3630759 0x113424d849101c6 0x2c3e4288460961b 0x2c4617e811511e5))))) (q (q (q (q (w 0x11b2589c0350f7e 0x1d02451c46b1146 0x1d1258ac5190a26 0x1f4258bc5190a26) (w 0x2c660368035161a 0x25a2537c44314dd 0x10545834b1b869e 0x2c1e44b83b1081a)) (q (w 0x105406b8a5914c9 0x296627083b1081a 0x2c762048a570f11 0x64c37f8a4b0249) (w 0x2c743ec8af50332 0xd3c47088870776 0xd6452c87df0d1e 0x24143eb8b0706ae))) (q (q (w 0x2c4c03680351632 0x113424d846a94b3 0x14ac29688a2960f 0x1f44226849b1147) (w 0x221a589ca59006a 0x14f258cc68f069e 0x2c643ef8b1d89c2 0x143c295852d0776)) (q (w 0x14ac29683ba963f 0x296458f8b129643 0x25941634a59806a 0x1f444828a3a9627) (w 0xd40368b0d0fb6 0x29643ed4b0d94b2 0x2966586850f0482 0x38c586c383092d)))) (q (q (q (w 0x125c316859e963f 0x27c1fb80b49647 0xeec24780870046 0xf5427a8b210702) (w 0x113424d846d160e 0x1b429b83b0964b 0x28f419b8958964f 0x1a2a595c4e11653)) (q (w 0x110c1d98721157a 0x22dc20684610b66 0x28ec3ed48b792b2 0x5bc5928788957b) (w 0x2b8c45b4b2582e2 0x13843228b270a76 0x14e454548b786d6 0x10541c78a64964f))) (q (q (w 0x6645938a8b126a 0xf8420487d915ea 0x1f7c4708b190776 0x5c43c482b5116e) (w 0x107454548b786d6 0x2c443df88b70fb6 0x296459287d70fa2 0x191c32f4035806a)) (q (w 0x166c13781f0916f 0xd3c1654a598b3e 0x2c9626486549623 0x15d450181f70bf9) (w 0x2cb622a800e964f 0x2da597c08b02a9 0x278a598c28d013a 0xd43e949e386be))))))))) (q (q (q (q (q (q (q (q (w 0x2cce04b80b2806b 0x2c9e2b185d5164d 0x14fa52bc06914ad 0x2cd620683a907d2) (w 0xe0259bc383091d 0x2b9c29f4b3987ae 0x2cee0ea82dc95cf 0x1c0437f86ab1496)) (q (w 0xf9c1f1858e967b 0x3a573cae7167f 0x2e405d8097010e 0x1cc03c800e9683) (w 0x2d160ee82ee9687 0x2d1e27c84ed0775 0xbd24c4c1711311 0x9c40534b4981c6))) (q (q (w 0x18f2053c16702ca 0x1a4c33b4b4b8d22 0x2d2e2558b4a969b 0x19da5a7c4fb08e1) (w 0xdac5944b518b76 0x1284081885a9653 0x27d602289f490b7 0x4e25a9c5bd0b09)) (q (w 0x15ca5aac2f3008a 0x4242484b578b4a 0x2d6e03b813a96b3 0x2d7624883ff0741) (w 0xe1c2c74b5f8926 0x10c09d45d78bae 0x24e40de4b61826e 0x113c2374b638592)))) (q (q (q (w 0x270e4e1880e96cb 0xd5407182f50382 0xe2c40d8b67904e 0x16fc0d9857e96d3) (w 0x166c093859c96d7 0x2dbe2b3857e96db 0x15f25b8c0770265 0x4440074b738ace)) (q (w 0x124a5bbc10b16eb 0x7bc4d74b79889a 0xa9c50e897096f7 0x2df6347863a943b) (w 0x1a1a5bfc56716d9 0x8dc55f4b818bb6 0x39c07586ae9707 0x1d141d98785170b))) (q (q (w 0xfb61f683f4970f 0x11a21fac5db070a 0xdac2bb4b8986c6 0x1c0a5c6c5631717) (w 0x1a44ed4b8f8932 0x2e4627d867e93b7 0x2de24adc34b12b5 0x57c0a74b93822e)) (q (w 0x3b423f415982b2 0x2e562b3863282bf 0x4ea5cbc6450c49 0xaac4bc4b9980f6) (w 0x2e6e23782cd058e 0x11aa5cec27502d5 0x6242ab4b9f894e 0x2e8e052816a9743))))) (q (q (q (q (w 0xc145d2c1ad0599 0x2ea6287881a974f 0xeb24a4c5251291 0xff40b54bab80aa) (w 0x2ebe2bd846e975b 0x4d25d1c5291745 0x124a5d8c155003e 0x12425d9c49107fe)) (q (w 0x5bc0aa4bb58936 0x5fc03e8132976f 0x11ac1ea846c9773 0x2ef614d86249777) (w 0x12425dfc4f908e1 0x12525e0c48f009e 0x2f025e1c1130732 0x17b25e2c44d0936))) (q (q (w 0x167c2cd81ed080a 0x2f260898496978f 0x127c5e5c6950c71 0x127c24a8bc7179b) (w 0x2f3e1ce859f009a 0x15625e8c5bb0afd 0xb0c2bf4bd382fa 0x2f5e034812497ab)) (q (w 0x125a5ecc61d05b5 0x127444043998732 0x18a433d4bdb889a 0x2f7e27e846a97bb) (w 0xb225f0c5d510c5 0x11442354be3835a 0x2f9e12685ce97cb 0x155a5f4c5670b01)))) (q (q (q (w 0x92c2e74beb82fa 0x2fbe2298bc097db 0x6b42bf86750599 0x22c05d4bf1860e) (w 0xd3c4384bf38862 0x2fde2f4861097eb 0x1c0a5fcc3a1091d 0xc0c31f4703893a)) (q (w 0x2ff6229849097f7 0x2d525ffc1e5042d 0x61c09b4b55820a 0x300e34988709803) (w 0xbca602c0510741 0x8c09c4c0783ca 0x302e18189949813 0x6e2606c6f303b5))) (q (q (w 0x6b446f4c0f848a 0x20dc16e4c1185f2 0x12441ce8b2c9827 0x9a42f64b2d892a) (w 0x6b415482c4982b 0x179c1458610982f 0x86260cc67f11d6 0xeca60dc1e10516)) (q (w 0x21ca60ec3c9096e 0x18e260fc35706b2 0x90c49f4c21894a 0x189c2bf893f8afa) (w 0x1a3c2dd88710cee 0x164c12e81d69847 0x159c3b54c258b1e 0x8ac4758af2984f)))))) (q (q (q (q (q (w 0x34c06d86ae9853 0x256627089589857 0x30b6076883705b5 0x3072617c3230455) (w 0x198c33080190d5e 0x3fc43e4c31857a 0x30d619d86629867 0x682256c4ad026d)) (q (w 0x1aac37480f1151a 0x19a261bc7010dfe 0x30e619d82bd046e 0x3c416e803d08fd) (w 0x30f622089f29877 0x27925b4c51716d1 0x45c43a4c3f89ae 0x310617c888c90eb))) (q (q (w 0x27124f6c9ed08dd 0x16942ba49c583d6 0x217642e847c9887 0xb22622c4fb0e05) (w 0x6dc1bf4c478c62 0x312e0d989729893 0x1d0a626c3c70751 0x145c4d44c4f8e2e)) (q (w 0x145c3434c518c8a 0x16f41bf4c538c8a 0x2c260f08b0898ab 0x167462bc401073d) (w 0x41403a813298b3 0x3176255864098b7 0x173262fc3010c7d 0x14ea630c3dd049a)))) (q (q (q (w 0x12bc62f4c638a2e 0x319e1818b4a98cb 0x269a634c62908dd 0x31b603e8c6b8512) (w 0x1892637c3f90abd 0xf042754c718c96 0x2641af816a98e7 0xf8c30d88bc8133)) (q (w 0xf043004c758826 0xab44f44c778792 0x12044ea885c98f3 0xbd417780e30c5e) (w 0xcdc44849d58a2e 0x15f4285896a9123 0x27c4313867f0afe 0x1704216861698f7))) (q (q (w 0x113424c8a1e98fb 0x233e0a188ce98ff 0x2b425f3c3dd17cd 0xbf450e4ad18bf2) (w 0x2ed62268bb4943b 0x316a640c30517c5 0x13cc4184c5b85fe 0x2b8e2728ae289e7)) (q (w 0x2d0235bc22f0d6d 0x14741fa4b4182f6 0x204004808287eb 0x10f41da843a8103) (w 0x10ee1558c808107 0x2b2221ec4511609 0xf044db4ac98782 0xfd620783f4936f))))) (q (q (q (q (w 0x2c1626c84df0765 0x2fd2640c56311dd 0x18a45d74bf58a06 0x2ebe33d867f12d2) (w 0x2ce2641c34f0a12 0x19fc314846f0052 0x14241a7887b12d2 0x321e08a87be990b)) (q (w 0x1d8c49188911205 0x318663081549123 0x2b643534c898cfe 0xaf412a8315017a) (w 0xa6c47482dd03fe 0x8c415e4c8b8396 0x72c14d8c8b03fe 0x1d243124c8b8026))) (q (q (w 0x3bc16986af191b 0x11f440d838d0716 0x11041b5836d08f6 0x802647c44108c2) (w 0x18ea648c1cd00b2 0x3b440e4c938602 0x28a40be8154992b 0xeec2f28b6c992f)) (q (w 0x193c27b887a9933 0x19fc2d28ae89937 0x183a64ec7d7120a 0x2bfc2ce83f70736) (w 0x1a3c4388c9d0fb2 0x8ac3e88b7d0bd2 0x18a43288c850b86 0x21ec438867f0c4e)))) (q (q (q (w 0x31ea307c34f0d1e 0xd3c01a887b8b76 0xc243cb83070f52 0x140c3ea850916fa) (w 0x326c58c83bb0c1e 0x1a3c43d4c7b8d1e 0x31ec28b8c9490f7 0xc243cb82fd0f7e)) (q (w 0x1f5428487d116fa 0x2c641dd860f0a06 0x209a307c68f1936 0x248a58cc51701da) (w 0x102c1d74c7b8882 0x327e1ea896a993b 0x32864918c2b1609 0xe2c22480e708fd))) (q (q (w 0x329625885589947 0x329e18a831705b1 0x95c12a88e70b21 0x32a61c5858e91cf) (w 0x10fc5174cab8ac6 0x32be23d83a9195b 0x32c62e1834d0cfd 0x175423f80390b29)) (q (w 0x1d04357874f071a 0x32ce30f83f50766 0x231a65ac305058d 0x207423d80e70722) (w 0xd9c2d48572996f 0xa8c16e4cb98c3e 0x118265ec0ef1977 0x37265fc4e51286))))))) (q (q (q (q (q (q (w 0x12b2660c2bf0d7e 0x8bc0d144ad860a 0x236e46d89d09987 0x3302637cc6f0ab1) (w 0x331607680ef01e2 0x156a663c5030cf9 0x14ea664c42d0a02 0x17fa665c4b9097e)) (q (w 0x2e02666c25304ba 0x8cc5314b818c36 0x1d0a667c5fb0bfe 0x92461744bf897e) (w 0x21ac0a7815104e2 0xe407a427182ce 0x12523a1c2db05b2 0x2cb2617c043008e))) (q (q (w 0x33460058527021a 0x334e325851b0d0d 0x21ca5eccbd90d11 0xeea66ac51b0a3a) (w 0x19da66bc42f0852 0x11ba66cc7730b92 0xf0429e4cdb8c5a 0x1a3c31c4cdd8a7e)) (q (w 0x3386206887299bf 0x338e3d0807d0f1d 0x762672c68f1925 0x1d52673c6ab0dee) (w 0xbca639cc730e2e 0x7942ce4ce9905a 0x8f43094ceb8ace 0x1aac3764ced848e)))) (q (q (q (w 0x10742ff4cef8342 0x10341c283a899e3 0xb74310859099e7 0x7441ac88e899eb) (w 0x1154087849099ef 0x864010821299f3 0x33f6315867699f7 0x33fe126824b02a9)) (q (w 0x9aa680c9510b41 0x30bc09a4d0385f6 0x4241964c2f820e 0x1c443a984e69a0b) (w 0x125225ec4bd1a0f 0x33ba684cb2d0742 0x17ea677c2bd0032 0x342e2ed868707ca))) (q (q (w 0x34361b582bb0af1 0xe340e985e10b29 0xecc3a28c2b0e8e 0xe1423d41d390e6) (w 0x30ac3a44d0f8a3a 0x2192688c38b071a 0x67415e48658d46 0x79c1ce859e9a27)) (q (w 0x345e05e8cc09a2b 0x346628a85110e89 0x280268dc2570bc5 0xf442ab4d1d85f6) (w 0xd944634d1f87b6 0x348e0cb88209a43 0xb6a692c1c113a5 0x206a693c29b01da))))) (q (q (q (q (w 0x11c1cf4d298a2e 0x34b60cb82049a57 0x34be2ce80510b35 0x168a5e4c39d1791) (w 0x162416c4d31873e 0x191428b8c8e8b13 0x34ce0e588e8991f 0x2f165e2844d17f1)) (q (w 0x21ca57ecafd0b29 0x72c1014bf98b5e 0x34de19c87009a6b 0x168269cc1cb142d) (w 0x3b46094d3b8706 0x34fe03382029a7b 0x172a4fcc06d13f1 0x168c6a0c2f70706))) (q (q (w 0x35162d385fc9a87 0x351e16e862302bd 0x18924cdc99b0afd 0x3bc23e4d498892) (w 0x3536432847e9a97 0xb626a7c4fd0ab5 0x29d40af489b9136 0x127c1cf4d5181da)) (q (w 0x124644c84909aa7 0x175441786191951 0xbfc08082f4905f 0x355e15382ee9aab) (w 0x15d26acc0e313e5 0x203a6adc2350472 0x72c47c4d5d9046 0x3586357873e9abf)))) (q (q (q (w 0x21a26b1c36b1901 0xe2c4e148698d46 0xe4c07889e69387 0x359637486fe93cf) (w 0x359e32384dd0cbd 0x28160718a051045 0x226608a8899092d 0x2d226b4c0d310c9)) (q (w 0x145c1204b4986aa 0x35b626d89c09ad7 0x286a4e5c38b1395 0x187c6544a1b8396) (w 0x10746314d6f901e 0x60408181369ae3 0x35d602583a09ae7 0x35de06a80cf1679))) (q (q (w 0x231a594c4e11651 0xa7415e4d79819e 0x35f639d83949af7 0x1a1a560cac11599) (w 0x1e026bfc5190bbe 0x1adc35347818036 0x2b1e26e8ac69b03 0x146c23d4d8386d6)) (q (w 0x1da26c2c38b088e 0x1d342124d878d52 0xabc0858914884b 0xdcc2bb474d88a2) (w 0xe4c50a4d898332 0x14741d94a15839a 0xec41e285409b17 0x1aec2a04d8d882a)))))) (q (q (q (q (q (w 0x5da6c7c41506ce 0x1b940bb4d918dc6 0x139432f4d938766 0x12160e584849b2b) (w 0xf946cbc5db0bfd 0x366e03683b09b33 0x107429d4d9d8782 0x368612c82029b3f)) (q (w 0x368e37f81c90d49 0x197a6d2c64d10e5 0x19826d3c647096e 0x21cc6d4c6490672) (w 0x36b617c88169b57 0xe7a6d7c23110e5 0x19144d44db1809e 0x36d62d78c1e9b67))) (q (q (w 0x36de2ff82330bf5 0x1c5e38b875509d1 0x351a3aac4df0a81 0x36e607680330062) (w 0x17ea6ddc2230de1 0x36f62d6865f0782 0x32fa6ddcdbb03b1 0x70416f4dbf8882)) (q (w 0x370e11782bc9b83 0x4ca6e2c4d71ae1 0x18642c847658eca 0x37262ea89a91b8f) (w 0x372e35487190681 0x4ca6e6c1cb1385 0x3c43524dcf80f6 0x374e0ea89e69ba3)))) (q (q (q (w 0x375612c82610b21 0x180252fca5f0e85 0x322c1004dd78472 0x28f2645c1970ac6) (w 0xdac4284dd986d6 0x376e06d86a490a3 0x345a6eec03d0405 0x207423d8ddf8076)) (q (w 0x6641024de18882 0xfa423f4de38026 0x1abc1c9847e9bcb 0x1a4c4504de7970a) (w 0xc7e18f84c29bd3 0x1aee1b886bb08c1 0x2c6e34985031635 0x2b826f5c4bb0c49))) (q (q (w 0x2162570ccb70722 0x147423d8cb787d6 0x1a9457087449bdb 0xfa465b4ae18882) (w 0x11fc02c8ddc9bdf 0x1a226eecb850d5e 0xecc68d86bb0c32 0x1aec38a4df18efe)) (q (w 0x178c19087750c42 0xfcc09e8ad50c9a 0x198a36ccdf10db2 0x37ce26e8df18c8e) (w 0xe3456484b715dd 0x35c2208a8b1246 0x360c1d94aef87d2 0x16cc3304df58d5e))))) (q (q (q (q (w 0x37e61b884609bef 0x2a2c5778ac91be9 0x2b2606880d707d2 0x12ec2bb896f0c49) (w 0xc7c389496f88be 0x25bc638831f8c3a 0x25be22082b5069e 0x1374323831f0c49)) (q (w 0x1aac570896f0fbe 0x11042b18d890d76 0x207407580e7056a 0xc6e18d8712863f) (w 0x804102825303b5 0x46c31a845a8e27 0x1a8c3788713031a 0xc7c08f80e701ae))) (q (q (w 0xeea18fc81d01d6 0x37d24b7c4f10a02 0xc7c3ef8ae3196e 0x11ec07380eb01ae) (w 0x81218fc441103a 0x146c5704aef80ce 0x28546c486bb01a2 0x2b8618f84410ac6)) (q (w 0x80265bc3e90e21 0x16423f8df5807a 0x47c3894dfb81d6 0x2b24351847f0de2) (w 0x34406b84411bf6 0xc5c1528aa29bfb 0x15c42b786670c4a 0xa9625b84c108c2)))) (q (q (q (w 0x199e22f857111f9 0xc6c18a80e10cc1 0xa0c38085e315aa 0x64c32281771556) (w 0x7f4092866708c2 0x1b945c28ddd0eea 0x35c1d987150e82 0x37f40c982a515c6)) (q (w 0x147422082b501a2 0x18d422d87df0a2e 0x2b846fe818d0236 0x1aec66a42a5863e) (w 0xa84101819304aa 0x1646fd82df0c42 0x57c56481c91876 0xa94076881d0882))) (q (q (w 0x307c6ad8df6854b 0xa943d4431b8a36 0x19f43218686854b 0x199e3498bf4863f) (w 0x203a551c38b0e25 0x8740ed4ac98882 0x1c4c66181a30406 0x1aac3768ac915c3)) (q (w 0x47c15a86a30de2 0x39c07682a501ae 0x1c4a073c81d01d6 0xeca5fac3b30df2) (w 0x11e45c2891107ca 0x47c22f83ac9bef 0x2640494dfd88f2 0x4fc0a0800f0456)))))))) (q (q (q (q (q (q (q (w 0x116c0a88025048a 0x1f7c0be834f02aa 0x39a04cc7bf0faa 0x146c6fb445b9bfa) (w 0x26428187de9bef 0x46c31a88fd0faa 0x145c07680e30a1e 0x11846fb83bd078e)) (q (w 0x35c073844108b6 0x1abc6618dfa8133 0xeca22dc6ef1bba 0x35c068845b1b3a) (w 0x11fc1f482b5054a 0x39c25b84410132 0x1bb457046ef88be 0x367635186ab0de2))) (q (q (w 0x146c6eec3650765 0x116c073847f07d2 0xa9406b80d10132 0x11043778461056a) (w 0x80466182028133 0x26604c87a881cf 0xa961d9838d0d5d 0x254a22dc2311b95)) (q (w 0x163438940998132 0x254e28d8d8a8ddf 0x14743228dbf0765 0xa843804cc38a36) (w 0x37de17d888c9b17 0x1d2437386f915c1 0xe144634dfb8aca 0x37dc3df4dfd86da)))) (q (q (q (w 0x303437f4df78fbe 0x3724503887e981b 0x37fe6fb8796940f 0xbc2700c1ef0b3d) (w 0x2b0a701c643158a 0x2b0e33f89690b4a 0x2b3c6f185f90761 0x26422f8de10026)) (q (w 0x135c56186930fb6 0x2b0e1a787d508be 0x81416b8a550761 0x117c00980190402) (w 0x11ec01d8d17103a 0x1f6a52ac81d0882 0x2b0c3eb8a550cce 0x29e252ac7d50132))) (q (q (w 0x641024a798026 0x195c6ff4ac38026 0x1bba52ac09914aa 0x1d0410086f705ae) (w 0x37841f580130032 0x139426e88591036 0xec04c8a550fbe 0x1bbe40e844108f6)) (q (w 0x1f542ad840b0761 0x3816378871294ab 0x17ea377c2b50ddd 0x377a703c3e307d6) (w 0x2074230847b0036 0x1bbc15a80990882 0x35a606d8d688ddf 0x1eda6efc0990f2d))))) (q (q (q (q (w 0x192c1d94e098dde 0x1a3434583eb1c17 0x383e11982049c1b 0x1cb456dc35f15b5) (w 0x37f46888c709c23 0x34c220836b06ca 0x15e456882049c27 0x12ec3128d11032e)) (q (w 0x11841d883c109d2 0x213c09980551c26 0x30ac3b887590882 0x18d4167829b061e) (w 0x11ec01d80e30dde 0x35a4704881d0882 0xec04c8ddf1c12 0x12ee40e844108f6))) (q (q (w 0x1bbe00d836b1b39 0x2242551c3a51545 0xd5c35a489186d6 0xa6c0c7882a95a3) (w 0xec6b4482b832e 0x2074220847b1a23 0xcec1ac86fe9b3b 0x25c0294e159036)) (q (w 0xaf470a84ba9c2f 0x36c3528ad11056 0x38246ce829b01de 0x110440e847b0076) (w 0x37fc3db44bb8132 0x1bd440887129bff 0x3cc36486cd0e2a 0x642308a6f09be)))) (q (q (q (w 0xec6f080130036 0x207405e844108f6 0xa043be8d1a8d93 0xfac32683f30e82) (w 0x137c346868b1c1a 0x29bc55882d70396 0x64561820108c2 0x1b246f080130036)) (q (w 0x110423d881d0132 0xc5434546c98976 0x8c40ff48118c9a 0x35c26f0c2d70682) (w 0x70c1f585e309be 0x34cc474868d1c1a 0x20ac15e8e151bc2 0x1a943bf871d15a2))) (q (q (w 0xa6c07780db1856 0xec04c86c91b3a 0x12ec40e844108f6 0x1b263a0874e8977) (w 0x189438ec3850716 0x37863a786249b3b 0x3826140827d0dfd 0x385627284dd0e89)) (q (w 0x35ea70cc5030fa9 0x24b40ed4d7b8672 0x1bba18cc2210632 0x76a377c38b074a) (w 0xe141c583b30df2 0x25612f809483b7 0x37f2468c8d10f6d 0x37d2496c365071a)))))) (q (q (q (q (q (w 0xbc1004df58066 0x37d66fa847f0072 0x37f61d98aed1bf1 0x2bda70dc6930fa9) (w 0x156c5a8842d084e 0x1f543cb81810fae 0x1f7c3ed8e1b1c32 0x37f270ec50f0a2e)) (q (w 0x37d4615851b0a3a 0x2642208e1d032e 0xf1c3004dfd8976 0x31de63b87169c3b) (w 0x31da607c025181d 0xeca63bcd99096e 0x298a6ccc4111c3a 0x193466a4e1d878e))) (q (q (w 0xae4101862504fa 0x37d402e8039031e 0xecc4968c2b08fe 0x147428d84411966) (w 0x387e1b280d301b6 0x2c04710c071001d 0x1e24214809f1682 0xef413c82830776)) (q (w 0x387c230871718ee 0x4041388143027e 0x1efc3cb8e190302 0x145c28784410faa) (w 0x12ec04c851d0a36 0x1aba13cc7df1bfa 0xfa46a64b01853e 0x12dc68c84e89a9b)))) (q (q (q (w 0x1d641b5846115da 0x36c0698c2b0d4a 0x110413c81971bea 0x1a142ca42798976) (w 0x37726fec1cb1a66 0x3776615851b0a3a 0xb6c0e586831919 0x11e41d44c8d85ba)) (q (w 0x12dc27483c1191a 0x30ac3ac8ddd08c2 0x110414d8c3b0976 0x377625d851704f2) (w 0x13a657684b709d1 0x13a4230837112a5 0x30ac3ac81970882 0x34645828df889d3))) (q (q (w 0x30ac35284e90a2a 0x36c61d8ddd01a6 0x12ec22082790536 0xf9401783ae84f3) (w 0x2a8c23f44e988fe 0x37d435186f110ca 0x34c06d84410572 0x1a946a68e1492a7)) (q (w 0x34c06d84411bea 0xae44a984611547 0x30ac66149538882 0x37d415d89e49a33) (w 0x9e4220845f1a32 0x3cc23f4d4d8976 0xecc36680f387d2 0x36c2208c2b000e))))) (q (q (q (q (w 0x1741d64ddd81a6 0xe4c4dc4df9871a 0x19843a385b5039a 0x1d043b786450c4a) (w 0x139425b84411c2a 0x63c15d8ddd0a3a 0x118425b84e51546 0x12ec04c89531a9a)) (q (w 0x248a4a9c44104f2 0x11044a981971546 0x254e13c84bb0132 0x30ec13c8d190975) (w 0x9e64a984410536 0x11fc4f983a515c1 0x26e6652879c92a7 0x3782551c5170975))) (q (q (w 0x1bb2340c6810baa 0xfa42744ae18e66 0x39c01c847e89d3 0x1bb41c68ca580ba) (w 0x346600084e90e82 0x2f437686f712a5 0x2194377847e8ddb 0x1bb4377c01b0882)) (q (w 0x6c1b28d190e82 0x189c2be46ed8882 0x1f1434987ca92a7 0x9e404c8dfe9a9b) (w 0x387e34186249bc3 0x387c535c0ef14d5 0x4c1d84e1f8546 0x38962e481b89c47)))) (q (q (q (w 0x1d02713c1c90d5d 0x24b470f874f06ca 0x38a628e851b0882 0xea2711c3c11c45) (w 0x146c38b8e2b8782 0x195c23084bb0a3a 0x1892716c44103ea 0x388c6604e2f8542)) (q (w 0x147428d8df90e2e 0x9e432b844108c2 0x37e60fa80990976 0xec40fd81f90475) (w 0xf0439083f3067e 0x70c1ab83cb0792 0x32f45358717191a 0x146c13c8df9017e))) (q (q (w 0x195c6f084610a3a 0x12ec71684790882 0x331423f41f983ea 0x11040fc801b1c52) (w 0x12ec32b82791bc2 0x29e466041f983ea 0x7e40e58cbd13ce 0x195c6f0809904f2)) (q (w 0x29e406e41f983ea 0x145c0fc423b997a 0x2a8a0fcc1f50976 0x8dc0d14aa383ea) (w 0x189418b86fc8347 0x68c37386eb0aca 0x1bb42608da71be6 0x1400d8de10132))))))) (q (q (q (q (q (q (w 0x12ec13c84e91bea 0x37ea0d1c44103ea 0x2fc23f8625074a 0x26422086ef017a) (w 0x130400d81f504f2 0x26413c84bb0dda 0x2192260c1a303ea 0x13046f284e9817a)) (q (w 0x26400d84bb0346 0x32920d1c44103ea 0x1b1438886eb07d2 0x1400080dd0d7e) (w 0x2fc38e8b968983 0x1b162748cc108fe 0x1bdc38a86ad01e5 0x4c00c87130de2))) (q (q (w 0x139426086c50006 0x37840d18461096e 0x12ec04c82790882 0xe3423f400383ea) (w 0x1abc66140f381e2 0x1abc3a38e1e8347 0x147468c83b30e8a 0x12ec13c84410a36)) (q (w 0x130600d800303ea 0x1302356c0f9001d 0xa0468d44c186ca 0xb445618cd50d12) (w 0x387c3128cc10542 0x1d1c0e481c30efa 0x3854363823b0e82 0x1104661864509ca)))) (q (q (q (w 0x12ec25b809904f2 0x11840fc87df03ea 0x147422080030982 0x38ba001c1f50976) (w 0x15450c423b8c92 0xbec08081810266 0xb463df87970faa 0x146c28e86ed0f6e)) (q (w 0x7d425d82790132 0x4ca260caa30006 0x29e40d146c59ab2 0x13040e58cbd13ce) (w 0x1f7c00181f50976 0x7e663d800383f2 0x15ac06e80bf0c49 0x191466188fd0d8e))) (q (q (w 0x12ec220846106e6 0xc0fa809904f2 0x1bae1438a728983 0x1bb612e825910c5) (w 0x1bac3228aab03fe 0x16cc070871300d6 0x1bae322856d13a2 0x1bbe10183a70c01)) (q (w 0x1bbc0fe85f70761 0xc5418c86890bc6 0x15e40c9833d0442 0x18942b186eb0cba) (w 0x1405e80bf08fe 0x2fe3a0877d0c8a 0x646c485630e25 0x2fc06e80010026))))) (q (q (q (q (w 0x1be436387210e1e 0x12dc220851d1986 0x9e400184e50976 0x130422f81f50132) (w 0x307c0c980f68003 0x29ac23f83e906d6 0x4571844101de 0x7d425d84b70006)) (q (w 0x11046fa81a2817f 0x130405f81f50976 0x12ea07bc00306e6 0x130405f81f50346) (w 0xc6a0d1c00306e6 0x11fc30e82df07d2 0x68c0788c3b0392 0x2b8c22080f70ade))) (q (q (w 0x7d425d80030002 0x110460f86d881ef 0x68e001800115c6 0x1b8c0fec175015d) (w 0xa1a18cc701159a 0x1b4c38586db03fa 0xc6419080c30dae 0xf941f8847f05ae)) (q (w 0x29e40e181a307d2 0x330400980171bc6 0x169c32e86210ac6 0x15dc6fa86590b66) (w 0x138404c82790af2 0x2fc0fa84bb096e 0x422080f70982 0x32dc35f40178006)))) (q (q (q (w 0x6466280dd08fe 0x130425b80bf002e 0x26413c84bb0882 0xc0008ae303ea) (w 0x4040c087648003 0x1efc3ea82a705f6 0x26428b87b70f2e 0x15a40fa84bb04f2)) (q (w 0x438b40178006 0x147455181f9096e 0x31da05fc1f50976 0x331416e87db03ee) (w 0x63400c86211636 0x1f5405f8aed0d76 0x5c55187b70fbe 0x9e425d844103f2))) (q (q (w 0x6000800303ea 0x7ac14685e713bd 0x5e14d8c3a8007 0x16fc2bf40bf9856) (w 0x15c1d740c38352 0x6a42df858480af 0x2fe22080be81ef 0xaa0d1cad91849)) (q (w 0xbe46ef41f7810e 0x162c0ec41f985f6 0x1e7406c87b883fb 0x1eec06c879e84f3) (w 0x22404585cc8633 0x3a1b9c1550cfa 0x50409f822b011a 0x57a1f8c15502a2)))))) (q (q (q (q (q (w 0x6344eb44bb8882 0x17360d68be88983 0x2ca2fbc363120a 0xa441154659813a) (w 0x23ac1f846bb8516 0x2240a0822a87e3 0x1b1e475815502a2 0xdca0fec1fd0c49)) (q (w 0xb1c166862b035a 0x7e43df4373869e 0x108c3c441f98f6e 0x1b4e0b781850a7e) (w 0x19f2256c1790959 0x90c33f46d799fe 0x1bae071881c8db3 0x118423d85f71419))) (q (q (w 0x4fc13846ef8882 0x17662ec85fe84e3 0x8aa37bc2a7180d 0x1c7647586fd93de) (w 0x29ac390c25903b1 0xdb41d64765997a 0x279e00087a88f77 0x33745c283e30765)) (q (w 0x47406b853f14e2 0x20743cb89ef8a2e 0x283622088bd0a2e 0x28663df888d0fbd) (w 0x694049862b10d9 0xb340aa82c706e6 0x2e1466143739032 0x259440c800e90db)))) (q (q (q (w 0xb437b89e30216 0xa9c6f386af0fb2 0x1efc66180d101ae 0x20664f384410f2e) (w 0x34406b80f30d5d 0xc6c5f187d694e7 0xf414c862105be 0x34406b86af1876)) (q (w 0x330c3cb80ed02be 0x14744f384411032 0xc6e3db86451b7e 0x42208a7310c1) (w 0x29cc3c948199986 0xc6c0fc8cc31032 0x37a41b9431b8882 0x3864163817d0c56))) (q (q (w 0x279c3ea87df069e 0xdce3db831b141a 0x83404984290171 0xd640fe4093834a) (w 0x7f616d82dd0d06 0xa64165820f0125 0xef41dd80a303fa 0x1abc35183b30de2)) (q (w 0x5aa049c00f005a 0xa6405282db06aa 0x46416583bb0456 0x240d5808f011a) (w 0x5040a1813f0126 0x38640be815502a2 0x1f7c06880d7069e 0x218407684bb0faa))))) (q (q (q (q (w 0x143c000844108e6 0x1edc167851d0a36 0x279c18d837303f2 0x38c6d6408f941a) (w 0x286440d881d06aa 0x32540fc8c950f7e 0x1edc04789e70f2e 0x24e3a7823a811f)) (q (w 0x1f64608890505a1 0x46c3df81010dee 0x174c4a8859c8233 0x1f640a886890282) (w 0x16cc2b08563183e 0x248c2bc857709ae 0x6340d287d7120a 0x7e632282cd174e))) (q (q (w 0x15466a86c50125 0x1f6c52a85a70b5e 0x1f540c0850f0d2e 0x146c3a086570a2e) (w 0x3fc09940938a3a 0x3e4138420d80ea 0x17dc60d8092841f 0x3c03d86c50fb2)) (q (w 0x135c128820d041e 0xcdc4f2866112ca 0x143c31a844103f2 0x1f540c0851d0a36) (w 0x145c08c86451b7e 0x8341a7894e8127 0x1f7c28b87d50302 0x442389e70126)))) (q (q (q (w 0x12b2049c7b7011e 0x11cc22c881d01c6 0x23c4f381810c6a 0x10842f141198126) (w 0x9843be83b10f12 0x1d0402a807d0716 0x4cc23d8d0f10b2 0x38c6df84dd08be)) (q (w 0x191440d881d0dde 0x442380930882 0x7e608c89e7011e 0x253c03a86eb0265) (w 0x211c0fc87df069e 0x23c04981190002 0x1aba047c7b713ce 0x9740ec40938022))) (q (q (w 0xdb400983ac8233 0x604281820e83f3 0xb461b68d2084e3 0xc6e06880d70d5d) (w 0xeb21b9c5dd0d11 0x12b61c6847f005e 0x367225dc3c10761 0x17de220864509ba)) (q (w 0x33aa362c74918e1 0x4ca375cc27137a 0xf041d880550202 0x11042568ddd02f2) (w 0x46c17f851b011e 0x1e4e06c87968ddf 0x5f44dc4819811e 0xad422c80d904f2)))))))))) (q (q (q (q (w 0x7840f383f09373 0x279e30285a087e3 0x118440c86ef0f7d 0x5e409946ef8882) (w 0x283611b82bc9033 0x3643d186931371 0x1a4c213855a8f47 0x15442981329373)) (q (w 0x12b46ee83c10762 0x1ebc080818108c2 0x1bbc04c8ddf0f4e 0x145c04780010882) (w 0x24f411540998a36 0x1a4c3ef46ef95b6 0x286622f8098927b 0x23f40e9c56b03a5))) (q (q (w 0xcec19c86251b7e 0x110432289e5056e 0x83c007456b811e 0x2b6c0b34a558302) (w 0x289c00780f7027e 0x4041b18a550a06 0x3a07bc18118b6 0x316c07b880b04e2)) (q (w 0x338a07bc07b0302 0x108456c878d0dd6 0xebc07b85f11966 0x2ee4496805508fe) (w 0x110406988191856 0x404507811b011e 0xd941b682ff0302 0x143c1b283b306d6)))) (w 0x147404c8a190ad6 0x3de28b87d50a36 0xdac496829f0bed 0x4e3)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66526292647977),(1,1085494516071653521),(3,220453289377796),(11,391858251249393671),(26,8412530502476195242009),(43,43985162870791),(48,8892262985418631422092),(64,92369178460297),(65,131956429430928),(71,66526292647988),(73,224859053506566),(74,1216014784571498502),(76,4464539955636772306998),(83,67102983767830900373586054),(95,1842020082055045173),(96,990910129816338440),(97,1085493419445690537),(100,100067639189659),(112,37782953708079925550268453),(115,88255274414892394825711620),(121,47834259185671),(123,453137137139576573038386913334),(140,10847185470977632165894),(147,1121523314164293729),(148,563017031214342189),(164,8191210156570895892622),(172,122610311684236),(175,391858252256043033),(182,67077793366063),(209,88859848212345678522023959),(216,1121500773102272665),(221,436895898602676292),(233,148379562999609299991996208973584349437996),(237,222855504012169952133688647686),(251,882795696649994373),(252,5704826885),(254,5963263656866654314376557530103814),(259,9445854479158320095366),(262,828755250907390087),(263,999920074293977235),(273,216057927548972),(285,563003834994483255),(288,62128917299232),(301,30239925592079),(309,828762948898250902),(312,2535531484507806941370274074370101),(316,1008905282778824789),(319,8523251546600273993878),(331,117661771554950),(338,27204041026120539034501124),(351,213856219611140),(360,3320796782121629925382),(374,454892702174330905),(396,1026919681288339541),(397,224855832338438),(399,9335115471767988977758),(403,1135011022027194523),(405,192970331111500),(406,999917878962200726),(408,118211795779737),(409,124258908332187),(432,8191174119527472611470),(441,67077793103919),(460,8191322758109539254407),(473,224306412503116),(502,4058707082415199346758),(504,9335092953768577523872),(505,224854020571180),(506,7584014415),(516,1085494518219399313),(520,1837530776884428881),(521,67076719501344),(530,33853465129440271045066768),(541,1031423831812808851),(542,125358822826131),(549,14351972260597132320786),(557,558479892791304238),(561,30240126844950),(578,463901000940683289),(582,136903694655641),(584,67103352950426848959185046),(598,47834259292167),(605,51132458631176),(606,3542193743102302847003),(607,14757823148216879308818),(608,743162665576996932),(615,1008928926440472731),(617,68726725247036),(618,1126021967399051474),(628,243207575561093124),(633,139102919524565),(642,139103053717710),(690,213861857525859),(694,563009333827764284),(708,4095641109555126394930),(715,140754200207513),(738,53332153114694),(741,83019436843078),(742,1040457421158785193),(747,62129319985231),(748,508963388110798895),(773,636377351706831180215142916232),(775,139104932995253),(812,6494042131851214160008),(818,136901614051380),(819,1139543212245655733),(821,140754199961781),(822,1031448573240713380),(823,120960977436832),(832,122105677245192745599516722),(847,247715573369208839),(848,117654254428230),(849,216055242866692),(850,218254266122244),(851,2140029502323630850052),(852,213858904293420),(853,222652312633348),(854,84122774061188),(855,224851335888900),(856,945855437886111891),(858,6308741179),(859,68726255132717),(860,3350797),(861,132503634845865),(864,56631627014151),(865,3252501),(866,15053002586290674876466),(867,1139531663682044049),(868,3763586205431351590988),(869,3252503),(871,1153060608666992819),(872,3350807),(873,725163660230271070),(875,9335178522162772680864),(876,9445872506202152607909),(881,3318049),(882,3350817),(884,3252517),(885,8855477612800871088297),(886,8388993063),(887,8191178623127905370262),(889,3252519),(890,3285287),(891,8523224525002711048342),(892,3350823),(893,120960709206212),(894,990895283792871584),(895,217707194990636),(896,222105241501740),(897,120960709206169),(901,3285297),(903,3350833),(904,213861052039244),(905,88859811120683203371794438),(906,216060075294796),(907,4575224926977527496780),(909,3219773),(910,1139531663682142368),(912,10847144917140509089798),(913,3187007),(917,3350847),(918,8523251547150365327510),(920,3252549),(921,3318085),(923,3187015),(925,3252551),(926,3318087),(928,222657145061452),(929,84023517582450822507331602),(930,217709342736460),(931,218259904036963),(932,224307217989731),(933,216060880781411),(934,14295687315),(935,222108194734179),(936,53331616120840),(938,436895898468458528),(939,3318109),(942,69218973125751846554542140),(943,1153060609606778989),(944,3285359),(945,454900949786730537),(946,88859811269309687924940806),(947,486444289120182308),(949,1040455772025577641),(953,77380587633869427754893516),(955,14610325770565971460142),(956,77380587588826833874518229),(957,77380587588826834210062549),(960,378340305340129286),(961,1787976885586771972),(962,1787980734951243780),(969,10201243701),(977,344406965955950930114879644846879622733877),(989,46733941866501),(1031,56631157776466),(1032,6308732987),(1033,1139548160517644476),(1034,855771900198150286),(1035,855785096552554646),(1037,8389378110),(1038,51682885672982),(1039,563009333223923780),(1040,563012082606972964),(1041,6308913214),(1042,463909248217432086),(1043,56631157776406),(1044,112713163833498),(1045,143617669242663352779558404100),(1046,130857387319462),(1047,62129319895102),(1048,120960977666261),(1049,123710025089228),(1050,15101321420),(1051,51682885394454),(1052,9445872506202152960213),(1053,34088551882774),(1054,10268893316),(1055,136901614051368),(1056,101715094208552),(1057,141304224751712),(1058,141303955292256),(1059,101715093651496),(1060,60480052568134),(1061,1153058408301273128),(1062,136904298635417),(1063,10805780576),(1064,55531042136100),(1065,101715093667880),(1066,101708449775640),(1067,101712878960664),(1068,8389509214),(1069,123709488251033),(1070,60479448473622),(1071,60479448473670),(1072,101716972601368),(1073,8389509182),(1074,1992356458997280194564),(1075,855768601864618126),(1076,3172948079714691497988),(1077,999883789940473998),(1078,37782437136191065027698692),(1079,1139548157295566941),(1080,9445872508951536042172),(1081,3320765255823988736044),(1082,7932928714643804070023),(1083,103366442524819),(1084,828761849185247365),(1085,9335174030110769184956),(1086,118757524684936),(1087,62129319952446),(1088,139102718173394),(1089,14832804046),(1090,105015844151461),(1091,1153060609002676412),(1092,10402971780),(1093,1071983718196240553),(1094,139100570443957),(1095,140754199945385),(1096,77380586962747861326274601),(1097,1013428673683046536),(1098,1013428677844189334),(1099,6510305342),(1100,8191322751510926254246),(1101,51681207705638),(1102,77380587521269540660576461),(1103,16980353230),(1104,1153060609606820021),(1105,1004421478589571282),(1106,26391030841369),(1107,9445872508950126370985),(1108,100615582834820),(1109,118761551708366),(1110,8389492796),(1111,8191322747111268884622),(1112,138555311251631),(1113,963862685744357416),(1114,9335174030111373131952),(1115,68726725247067),(1116,67707742001203571661652110),(1117,1017933926738911410),(1118,53332153090118),(1119,138555311210671),(1120,33854018585810625662386222),(1121,13221101638),(1122,1126024165952250003),(1123,3320765255821304053764),(1124,91811972677640),(1125,9298240002969432588484),(1126,76171182140342292813521032),(1127,9298176942126604370075),(1128,801736402190434356),(1129,16040583290),(1130,1765445692438265902),(1131,76171182104325592368906373),(1132,32989040255012),(1133,4612194984565687156772),(1134,103912238432364),(1135,101167352160420),(1136,16980336855),(1137,1139536614974398628),(1138,13826097307),(1139,463901001477644326),(1140,34088551882790),(1141,16980091054),(1142,1139531663682044044),(1143,454917442998018089),(1144,4612140933121606918180),(1145,101167352160406),(1146,1126024165750956215),(1147,990895282853126277),(1148,454892702644117542),(1149,7010591510958058078358),(1150,8389492828),(1151,1139534965237235890),(1152,391851654179504150),(1153,486444289657053225),(1154,15301517381),(1155,51682885673030),(1156,62128917282848),(1157,140754200223957),(1158,833265998501306502),(1159,563003285842878496),(1160,43985163067417),(1161,508960088904769561),(1162,115460667523219),(1163,117110270509203),(1164,436896997308817433),(1165,118761551708253),(1166,120960776314949),(1167,116562259910788),(1168,1139529467276443854),(1169,55531511914578),(1170,136901614182452),(1171,130300517498972),(1172,8449626689443103457372),(1173,8338896708499991388338),(1174,3320805793169309999122),(1175,136901614297140),(1176,77380550699847784177467564),(1177,55531042029576),(1178,38487470710809),(1179,109412681809945),(1180,101167217918125),(1181,138555311210669),(1182,141303419248764),(1183,71335072983966311997833381),(1184,33854018585804027250196524),(1185,563017029805252677),(1186,77380144799411771899838671),(1187,1121499673590669476),(1188,68010194893611054185111712),(1189,127005875298344),(1190,99517815898244),(1191,846777897163497606),(1192,1040433780048076967),(1193,138004548853956),(1194,855784546460033047),(1195,62128917102600),(1196,563003285440069692),(1197,1031425482020004013),(1198,130306356584580),(1199,136901480063140),(1200,67627213692996),(1201,55531042111558),(1202,12685058222),(1203,138001327235236),(1204,9445872497403912167588),(1205,116561924366501),(1206,1153060609606779054),(1207,15101305038),(1208,1121500773102297238),(1209,1139536614974136484),(1210,1153060608667197628),(1211,1031448573777313925),(1212,108312969494662),(1213,22542136057878),(1214,1008925627770929239),(1215,454892702174330888),(1216,7674638263316085088398),(1217,72845455256526777146785932),(1218,120958896832659),(1219,127004800630824),(1220,53332622385169),(1221,136903694426164),(1222,125909249327213),(1223,118761685950660),(1224,563017031214735452),(1225,117112149426308),(1226,136903493353625),(1227,136903627571353),(1228,136903627563161),(1229,8707894651362471149736),(1230,344403809059726016964636539431648293650600),(1231,136903627808952),(1232,136903493230745),(1233,69823731201487537983512728),(1234,495452589698629654),(1235,7674638264415596716168),(1236,67077793439838),(1237,1153058408905744568),(1238,136905372737720),(1239,127008962560166),(1240,8302007728900404797638),(1241,136901815623861),(1242,563009333827960868),(1243,68726255394893),(1244,76473450434700800018735264),(1245,896317493198864519),(1246,131957435981998),(1247,990895283725705376),(1248,4095641104608263618604),(1249,56631157776422),(1250,1071983720276615343),(1251,495452588557656105),(1252,508963387439767593),(1253,62129320009815),(1254,62129655570480),(1255,9445746394417134698656),(1256,563017031214735420),(1257,1071983720075149383),(1258,69822476674255792359874647),(1259,563012082606833700),(1260,1121528813467664568),(1261,62126970576913),(1262,62126970707985),(1263,8781474434586324025489),(1264,127008760193063),(1265,1040432681274720431),(1266,8389361724),(1267,8892398123647311069350),(1268,1126004373065261234),(1269,1013431976379195542),(1270,8117526774608332341284),(1271,3579060210201243361303),(1272,9445872513900143747260),(1273,56630687973398),(1274,127008760733831),(1275,1022420481855627428),(1276,108307264380953),(1277,124806919266468),(1278,43985028849681),(1279,8191210148874247389329),(1280,1031425481885761669),(1281,60480052568102),(1282,6789226069122697814039),(1283,6789226060327880024158),(1284,123705863905296),(1285,1017928977191755954),(1286,490925348289396781),(1287,8191183131675536392342),(1288,72846082459336082153635976),(1289,990895283188793477),(1290,463926292795170823),(1291,56631627538470),(1293,508963388580618281),(1294,1121500773102297223),(1295,1139534415280120018),(1296,130857387729094),(1297,131951059410985),(1298,1130533264211607716),(1299,1135032458745126981),(1300,125355601207437),(1301,62129655119889),(1302,454896551270432809),(1303,120960574963781),(1304,4612194980714644938793),(1305,16040017982),(1306,614087176374680818892150145176),(1307,68916889132204192324452512),(1308,3136320334185749331972),(1309,62128917086216),(1310,56826302738913760392159300),(1311,1080994217999302821),(1312,1153058408234655928),(1313,31131979875570177766735876),(1314,9445872497403912192181),(1315,33853944789827131569438764),(1316,33853944789827131569438781),(1317,1787959290313760772),(1318,508963389520142377),(1319,1139540462862303411),(1320,508967237811044429),(1321,1130522268155822230),(1323,53330877554705),(1324,8523413684433464918150),(1325,118209446625427),(1326,14429888659),(1327,212944427136656475319624056836),(1328,3173083187703512612868),(1329,37480722248671019093557292),(1330,27808430148951558582222852),(1331,15089819488501457166344),(1332,15089819488502061203481),(1333,47832917008403),(1334,34088551653395),(1335,53332421550148),(1336,53332421550112),(1338,45633893752854),(1339,1153060607593251003),(1340,2751774725),(1341,4575211414528975290444),(1342,4575220423377497473100),(1343,1318928),(1344,68725651243067),(1345,463924642386993193),(1346,26391030824985),(1347,8412706206640183337120),(1348,3691388975),(1349,454910296977645593),(1350,247725470047715335),(1351,1432212305697226798),(1352,8412224257701466939417),(1353,807167736395659412763515887655),(1354,14646962519995230396420),(1355,1837521980321570894),(1356,62129655570512),(1357,563012082607071317),(1358,563012082607079492),(1359,68727060865084),(1360,68916889244796382031970464),(1362,274751466596843564),(1363,68727060865116),(1364,218258762571782),(1365,8187682863),(1366,15302434957),(1367,8412706206641659805856),(1368,6308634671),(1369,11216124851654008078352),(1370,76473450268042321884119180),(1371,1139515171947372722),(1372,1085494518957400239),(1373,59380406648917),(1374,131947905449992),(1375,37480832969667857997201452),(1376,33851952311759398404145168),(1377,3221561349),(1378,12818792542),(1379,68725584339012),(1380,56631157776469),(1381,167679415926828),(1382,4132331908230449299472),(1383,59380406231045),(1384,6308716599),(1385,67076719501374),(1386,7382483003),(1387,167681563672652),(1388,56631425687559),(1389,12819292332),(1390,247725470584791078),(1391,59380540940324),(1392,2662693),(1393,68726255427661),(1394,2662705),(1395,463924644199129120),(1396,59380540940356),(1397,1085469776657350801),(1398,55531578957860),(1399,216195324518277137),(1400,11732678730510846312494),(1401,1139540462862303419),(1402,56631627382820),(1403,139105066926284),(1404,116004651442244),(1405,16040018014),(1406,67103352950408152362049574),(1407,77380587593332082769182908),(1408,1842001388075270148),(1409,1026939476592181380),(1410,1837521980522930254),(1411,136903963369685),(1412,1085494517078286505),(1413,13221019656),(1414,999917328870326343),(1415,454914145604108324),(1416,139100369076388),(1417,101167217918126),(1418,222657614962764),(1419,217709812637772),(1420,463924093772029977),(1422,563003286044188704),(1423,999917328869679127),(1424,14967038156),(1425,8523395679381877997718),(1426,138555311235258),(1427,508966138433806377),(1428,6789217039383924580437),(1429,55617265986633110162939972),(1430,8523395679932774531204),(1431,990904630581133457),(1432,8892267488468502978700),(1433,6493974569610130817159),(1434,53331616104480),(1435,999917878962176071),(1436,130307430326404),(1437,463901001544548359),(1438,2089231806845254059076751080964100),(1439,56631426162767),(1440,936845489315389576),(1441,92918531629193),(1442,7010591510958326538409),(1443,123709890928846),(1444,828762947890700311),(1445,1139547610023395481),(1446,9335178533710866424028),(1447,1139534415280120004),(1448,9445872513900143747292),(1449,1085493418036592804),(1450,7969822202791223042183),(1451,130298906689604),(1452,8191327264458147291289),(1453,7969822190145161535621),(1454,69521204589670402033369222),(1455,8486475169637499846790),(1456,972878685320454279),(1457,8412544059460740776068),(1458,120960977641668),(1459,55617339674526364237086783),(1460,6789226046583313539159),(1461,1085493419445756077),(1462,1121527164602957921),(1463,129757876101284),(1464,6789122479188201316485),(1465,129757876101316),(1466,100615448576132),(1467,12282159236),(1468,972895731307823254),(1469,1040457421293019271),(1470,139104932995256),(1471,1121527164602982497),(1472,62128715882575),(1473,37480832969667857997201445),(1474,1842020078028251140),(1475,28413077566733106960080900),(1476,990910679573217349),(1477,55531914567716),(1478,56631627522084),(1479,123709823836373),(1480,9445872506202488479932),(1481,7969961830873688367239),(1482,1126026915805282482),(1484,7969822195093433688197),(1485,66498779337639293068157062),(1486,8818543570815791923350),(1487,1013430876733325465),(1488,8302034753247350751377),(1489,8301967182757513920662),(1490,1031427681110368425),(1491,1031427680908943513),(1492,14966300734),(1493,9194487876),(1494,8191295734861366821014),(1495,77380587539282839456940213),(1496,66498889919009148279898245),(1497,972895731106570390),(1498,1121518367436087446),(1499,120958896668705),(1501,118761551708365),(1502,549493036112338997),(1503,1013428677710028996),(1504,999917878962176135),(1505,999917878962151559),(1506,75264118773202451481403598),(1507,8855477611154288197767),(1508,1040453574143393927),(1509,136905372737752),(1510,136905372737751),(1511,9187519004481194483847),(1512,1139543212245663908),(1513,1153045214564942040),(1514,8707894651363075236021),(1515,17593863946257),(1516,60477300727830),(1517,139102651064473),(1518,1153060607593439420),(1519,123709555384530),(1520,68727060881470),(1522,120960776315027),(1523,138554573168781),(1524,127008962543780),(1525,1013431976714764496),(1526,1135039063399170237),(1527,999919528296767623),(1528,77682819084263437972709545),(1529,8892253978219376681096),(1530,2069028632356399382493496514510854),(1531,9445818463005751771311),(1532,309519165997544756920166334510),(1533,136903694672025),(1534,999919528296767638),(1535,8523224525001905701000),(1536,1013428675763445910),(1537,9335137994716412084412),(1538,126457663250599),(1539,8523224525002509721750),(1540,7969880750134456926341),(1541,136903493345433),(1542,30829748465705265861550086),(1543,98967322140813),(1544,125906363785385),(1545,423386197419933718),(1546,131957436039345),(1547,8449455565305607004329),(1548,77380587593334832286630057),(1549,8892371076208741654664),(1550,1837528577726980174),(1551,3320765255824324354092),(1552,140754200305877),(1553,76473745654667421699965096),(1555,1040457421293019305),(1556,1139540462862188716),(1557,224855832567814),(1558,423386197889835033),(1559,8191327264454791602311),(1560,2535603286540910613948541442342918),(1561,118757524570247),(1562,563017029805056045),(1563,16617114660564635238629881849370001412),(1564,563000534513369133),(1565,391858251249369095),(1566,56630687997974),(1567,14832083004),(1568,139100503318697),(1569,130298906689572),(1570,1139534415213011097),(1571,116010826244260),(1572,8449563661043385147557),(1573,1139536614974202029),(1574,59928753053766),(1575,27204004159657838140555282),(1576,563012082741289047),(1577,68726859505751),(1578,8892398122548000759940),(1579,131406002446470),(1580,8523413693230698774662),(1581,824251651280019591),(1582,1153058408905506969),(1583,136903694672041),(1584,8855504633851362640032),(1585,53332488675408),(1586,75263897376242568776720536),(1587,1139547610023387289),(1588,138003474981060),(1589,7674633757517434462344),(1590,7674633757517434527889),(1591,9445746396616225054880),(1593,37480131907821365780660300),(1594,436896998047211552),(1596,1126004373065261239),(1597,55531511930965),(1598,9445872508951267483824),(1599,139103322169557),(1600,463926291520200745),(1601,1153060608197435573),(1602,1153060608130326709),(1603,14429642806),(1604,77380587588826833874288800),(1605,3800484172986658922534),(1607,4612122918174616887351),(1608,463893304023654407),(1609,140754199961769),(1610,423386199433338905),(1611,8412728728486610796709),(1612,75264524642109967497265249),(1613,140754468692149),(1614,14026326024),(1615,121510263562405),(1616,30528955996470739852500998),(1617,56630687506451),(1619,33539064520742),(1620,60480052543575),(1621,60480052568151),(1622,120960573923397),(1623,8117526710835718258758),(1624,9445872508950931742893),(1626,846776247694729369),(1628,62129185644621),(1629,30239120080915),(1631,563017029335531597),(1632,234200375970807812),(1635,1139548160517742780),(1636,9445818456959444689056),(1637,53332421533776),(1638,62127776063527),(1639,307043285955912527111399260236),(1640,1040455223477985427),(1641,7382720599),(1642,3505273228957730586668),(1643,123709689569425),(1644,77380587633869427217891501),(1645,124809335447748),(1646,53332622811168),(1647,139104932995288),(1648,29319771904421380357472300),(1650,1139547611097129129),(1651,30829305680793252013326340),(1652,8781690611767021191318),(1653,1071983720276615337),(1654,1085498366040055973),(1655,247606143699950350403966746630),(1656,62129789739056),(1657,53332153065540),(1658,495452587550883862),(1659,56628540252207),(1660,999917878961954963),(1661,828759099802173573),(1662,1153060608667254963),(1663,130306893258912),(1664,8781690619463803961513),(1665,824258249356419222),(1666,8191327264458348617881),(1667,3542193746401240399948),(1668,67103352950438941372235908),(1669,67077793480783),(1670,486444290797969461),(1671,5839142991),(1672,3136266277794537996311),(1673,454896551270432813),(1674,1040455773166313607),(1675,234200376306352132),(1678,8449433044008532385925),(1679,8744770122914773704864),(1681,4612194980716322660393),(1682,1071983720074371111),(1683,391847256133115929),(1684,68725987008574),(1685,117661570228361),(1686,454892702644117512),(1687,130857387704455),(1688,71939609680763667063554182),(1689,463904850171043881),(1690,463901001410486280),(1691,14905532195049400811564),(1692,463926292795285545),(1693,130857387212871),(1694,423386197419933721),(1695,216195324652494865),(1696,60151070112832410555760727),(1697,4827785482278566801817606686490711),(1698,563012083211083824),(1699,3210048751038498021398),(1700,549493036447842323),(1701,423386199232012307),(1702,9482765964655509372982),(1703,9445746397715535364256),(1704,391851654649405465),(1705,9187491977934352736390),(1706,855784545857093785),(1707,855785096552554662),(1709,55531914371117),(1710,56631157776446),(1711,3800484172986658979881),(1712,179771359150084),(1713,463926292661051433),(1714,161082346160172),(1715,68726725238869),(1716,3136189716049170718726),(1717,62128917241888),(1718,309518561313305554164793163820),(1719,60480052510807),(1720,62128917282903),(1721,1013428677844074649),(1722,126457663250575),(1723,255033179546553315131432206361),(1724,27203708975707365537005572),(1725,68723436593188),(1726,14647174208971610841094),(1727,67077122302031),(1728,309515537338333352333466976260),(1729,68726255476821),(1730,6912958551),(1731,200664764760108),(1733,1819484489450373164),(1734,53331481591816),(1735,454917444944371744),(1736,222657547345936),(1737,3542180229004751282192),(1738,563017030879060045),(1739,62127776325680),(1740,123314603001751481291939888),(1741,43985028849689),(1743,62128917299292),(1744,283753167957860360),(1745,143617668984422448746939432964),(1746,4538304408985067175980),(1747,68726725271643),(1748,68726724976693),(1749,309517654139239919536151314476),(1750,855784546662424726),(1751,27203708975711765798461486),(1752,117661570228375),(1753,68727060881502),(1754,309519165997544756920166375479),(1755,62129789599789),(1756,391843405828792327),(1757,30829748429675369062522886),(1758,563017031214809165),(1759,563017029469773901),(1760,91813382119446),(1761,270245118056210477),(1762,121503618965591),(1763,67627347927078),(1764,62129319952422),(1765,558479892791279660),(1766,463922444504588329),(1767,6789163015433339715717),(1768,14647106637931078631428),(1769,56630687752199),(1770,56631426015279),(1771,508950742452011053),(1772,6936804533558808641621),(1773,1787975784867184646),(1774,1927051767851252924138447939239942),(1779,123616465476733266517180420),(1781,441403896880578610),(1782,68725315878991),(1783,8389255239),(1784,68725651497020),(1785,68725584339004),(1786,391858250309730311),(1787,99516070985782),(1790,3800457159635366223913),(1791,68173345226776),(1792,1040455772025577607),(1793,9261094287950891630686),(1794,118478493701241618152095750),(1795,62129655373895),(1796,1783487578738401321),(1797,224308627095628),(1798,1837520330114523198),(1799,490917101146767368),(1800,1040432681274671254),(1801,26297272842904225425276934),(1802,1783494178157273166),(1803,7305658333200229924999),(1804,16980353120),(1805,141304224686176),(1806,37480722248671019093499948),(1808,689131017068421252),(1810,76473302878739515617616004),(1811,15089684372816524361732),(1813,51132458647620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189207bc0f70f7d 0x30d415b833903a6 0x1e5a0e9c9e511fa 0xdb4138847f10da) (w 0x11043228dbf0a36 0x15ae2ee85fc856f 0x23c04c80f7056d 0x26428e851b03a6)) (q (w 0x110404786451b7e 0x155c0178c9c83a7 0x116449684b108fe 0x377431a844108e6) (w 0x5f406980990a36 0x3643ce87a50a06 0x143c28b80f703a6 0x33ac3d042b7811e))) (q (q (w 0xc642fd85d30baa 0xadc1b883bf078e 0x18d423985030f46 0x1e7404c850f056a) (w 0x23c06c87a50a2e 0x1b5a04cc1d301ee 0xbdc1af8adb11d6 0x2e7207bc6270c5e)) (q (w 0x1dac2ce89bd06be 0x1ea404c87be83a7 0x1a9470a40998002 0xade23080d301b6) (w 0x344218cc03b09d1 0x110440e847b01b2 0x254a04cc099011e 0x9c21b8cb510b76)))) (q (q (q (w 0x19146df82b709ba 0x344a138c4411a1e 0x307431287491a1a 0x96434183570446) (w 0xb7416d86f10df2 0x110423c838b03fa 0xeca0fec51d0536 0x3bc35782d11c56)) (q (w 0x40fe847f03f2 0x23c04c8441002e 0x15e20fcc51d0a36 0x1bfc3a485ab033a) (w 0xd641ab86250bc6 0x1c5c706864b19a6 0x1a320fec77f0536 0x370a08cc8e90232))) (q (q (w 0x25437f80b10462 0x1bc08c835906ae 0x7f41e083cb0762 0x1b7c35986f102ea) (w 0x1a9415f86a30d7a 0xa6c00080db017e 0x241c138838b1a1e 0x20740778441002e)) (q (w 0x1b12000c099011e 0xdb41b582d10d5e 0xa6c687838b0002 0x3bc4838441002e) (w 0x604c808f103a 0x343c00080bf1609 0x2640478c950882 0x1474168400183f2))))) (q (q (q (q (w 0x34c00b84610a36 0x23c04c84410002 0x1bc709890680df 0x5c14d800108c2) (w 0x604c808f0882 0x2d12037c1011801 0xb1c49c896515b6 0x42c007408f854e)) (q (w 0x26662c859e812b 0x4da058c9bd0b39 0x28ea05fc1870956 0x11ea08cc0130036) (w 0x5d6220881d13de 0x9840fcc2391549 0x9c600087dc83fb 0x316a15bc28b19f5))) (q (q (w 0x34ac10c43c182f2 0x26f4200822b0522 0xbd4416876b04e6 0xf2e17982ad0c5e) (w 0x25ca047c08f0f6d 0xbe43de45f78352 0x23e000808f0602 0x86a359c5e70b39)) (q (w 0x14a44dc46bd8516 0x1b5e1e183a88d8b 0xb323c6c69316a1 0x172411547a3869e) (w 0x2066133816a8f7b 0xdfa436c9730455 0x27dc436490787aa 0x86c132834f182e)))) (q (q (q (w 0x834356486d842e 0x6045cc8181017e 0x254e138892d8956 0x31ea4b0c9611321) (w 0x1f3c3e289ef89c2 0x1fe24fbc953011e 0x3c03d86bd13a2 0x198c2708179041a)) (q (w 0xaac1668965066e 0x203a35ec6450592 0x135c3fb820f0a1e 0x82431686630d66) (w 0x4cc358833712ca 0x3c07c813f10ee 0x6ac2208179041a 0x83e2708c8e8413))) (q (q (w 0x83c41082090ff1 0x254c35e818d0c8a 0x1d4007420993ee 0xaa465a46bd80f6) (w 0x1f7a4a9c9650456 0x169433442098412 0xcdc3e2857f09c2 0x6b45d3892d13f6)) (q (w 0x2e6435646698f8e 0x1ec305863a8d5b 0x10ec10689fb001e 0x83c3fa8179035a) (w 0x9c40478669125a 0x25742bf408f8412 0xb32496c5810cd3 0x85c132895d92ca)))))) (q (q (q (q (q (w 0x6b421d86bd0436 0x23e104808f1006 0x862104c4151705 0x167404c826900ea) (w 0x254c65a81e10c5e 0x16ac2bc4953869e 0x6345c687d893ef 0x254a50cc08f0f46)) (q (w 0x1e8c2398a19034a 0x5bc1064953811e 0x32d4155800f1ad6 0x2d2c3fa81ab069e) (w 0x1e8c4a98b7d1002 0x15fa106c08f04e2 0x254e16689fb0cea 0x10ec35e81ad10d9))) (q (q (w 0x2112047c08f041a 0xb3419b87db153e 0x9c431d89ad0a62 0x12bc31f420d8fae) (w 0x9c42398459041a 0x2aac2b5420d811e 0x15ae18d83b28877 0x1af61b589d70fb5)) (q (w 0x9c435e88450c75 0x1f5c298820d031a 0x30f2106c271135a 0x18fc13846bd81da) (w 0x1164239820d095e 0x145c40e420d811e 0xf5c4d685ce90db 0xb342c0857f0496)))) (q (q (q (w 0x12bc34881ad13f6 0x1164106863f111e 0x23e047827108e6 0xb3415481a50455) (w 0x28664b2820d858e 0x6fa52ac5ad17f1 0x23c3db41bf8012 0x29ce12e8688811f)) (q (w 0x1f72551cccd19cd 0x23e000808f060e 0x1eda58dc37f1195 0x12ac4ec408f811e) (w 0x8ac4a886b293b3 0x13bc27f83ba968b 0x2e362e985a09697 0x2621e5c1e50795))) (q (q (w 0x26ec0074b9783ca 0x2e7622b8b949733 0x1ab25d3c1c105b9 0x1f54255818101fe) (w 0x40fa884104e2 0x1ab405f87d48d5b 0x40fa884104e2 0x1ab63c9808e817f)) (q (w 0x210627284dd10e5 0x16d205fc0bf0d59 0xec2e246ad9b0e 0x171604782cf1ad2) (w 0x21b42e2820f0f7d 0x2fc3ef808f01b2 0x171628b880e817f 0x2ee60b884230a81))))) (q (q (q (q (w 0xbda5f1c42d06fd 0x10b42af4bf986be 0x30760888b96982f 0x17ba612c143029d) (w 0xe0c5c64c3d884e 0x108e21185fe971b 0x1a7262cc4170765 0x35940d04c5b8be2)) (q (w 0x31de4758c8898e3 0x18bc15686b30455 0x9c2646cadb05ee 0x145c647c0bf1086) (w 0xf2a40ec81d193b 0x203c3ec43cb8602 0x207407187bf0796 0x3274138844108e6))) (q (q (w 0xfd45828d70993b 0x3c40478c8f1856 0x327440e868f0fb6 0x2bfa05fc271017e) (w 0x18ea40ecb0911d6 0x2fc31a81f510ae 0x323e57d8b6c95ff 0x23e04780d915fd)) (q (w 0x11ea415c1951055 0x10541d84aff9bfa 0xffc1fb855a993b 0x32ce26b8922994b) (w 0x189c32788871931 0x1d8a64cc67b1912 0x32cc64c8cb5866e 0x11042b4836b02f2)))) (q (q (q (w 0x32663ec808f0f52 0x17ac202840706c1 0x9d445c89ae9967 0x32de2f6826f04e6) (w 0x4bc659889f1846 0x1f5c5bf8639025a 0xad423985311932 0x4be3ec808f059e)) (q (w 0x1f5464cc4ab0c71 0x2bfa097c63b025e 0x1e5c3d4812f0716 0x281a097c08f0882) (w 0x328257fc47d01c6 0x11041fa88bd071a 0x32f620f89fc9943 0x1e5c3df83030c75))) (q (q (w 0x15d2097c12f1987 0x18ea662c563032e 0x286c3df4ce38612 0x1e5c67187b69a1b) (w 0x32cc65b412f825e 0x338e62b8a58996f 0x2dfc688ccb701fe 0x1f6465087d70ace)) (q (w 0x11cc1818179101e 0x1a3c3ed86910882 0x210c28b808f0f2e 0x32843eb4d13825e) (w 0x11cc0bc8d109943 0x15f2688cb7f0ace 0x4fc2e4897312f2 0x101c202886b0dde))))))) (q (q (q (q (q (q (w 0x21ae08085670bd6 0x17b41cf826f135d 0xd7c4de486b90d6 0x21ac0f78b7b05ea) (w 0x344468984730202 0x1f646508b7f0d22 0x1f6c4218517101e 0x1a3c3cb87b70882)) (q (w 0x1f6c369808f025e 0x210c28b87970d1e 0x5bc29f46d3825e 0x135c1a78a3710d7) (w 0x107428b87d718f6 0x20f40db8952946f 0x1a443478473196e 0x254e4218b7f0612))) (q (q (w 0xa9c68e88a911e5 0x21ac4a94c7b8612 0x1f6c20e8a3718f6 0xc2442185170d1e) (w 0x21ac2e287d890d7 0x23c3cb84410da6 0x1f62097c12f1086 0x94447545c59352)) (q (w 0x21ae06c812e8da7 0x4bc0bac51702e9 0x28de0be8c8892a7 0x1f642f588c90b39) (w 0x171c1dd806d1436 0x8ac17e87bf146e 0x19440c68247058e 0x25a433f86270c56)))) (q (q (q (w 0x1ea43ea8e191142 0xd3c30787db011e 0x21ac3db812f1936 0x28a44b3408f92a6) (w 0x23c43688429143 0x1efc17e888c811f 0x1edc097808f01da 0x183c3db408f90d6)) (q (w 0x21ae13a88b8825f 0x21b62be8e250b01 0x167a026c04d0b3d 0x21ac2cf48c98162) (w 0xab4170882d0456 0x25442f5859c90d7 0x193c32883bb0456 0x23e047827092a7))) (q (q (w 0x19fc138c5c30455 0x19ec31386511572 0x269e14689a692cf 0x3234514c111073d) (w 0x5f40f586c50b42 0x189c55c4c7b91d6 0x1842650c67d1852 0x31e41154cb784ca)) (q (w 0x32de1378cb698f3 0x266c2bf823d0c2d 0x266c11e857e8c2f 0x2e360e08b8c847b) (w 0x189c3288ab90455 0xd442f38c7a9a23 0x2b6c0b54c7b91d6 0x346663d89669a27))))) (q (q (q (q (w 0x18f268dc1010269 0x2b6c13f4d218606 0x189c3218c8e9ab3 0x359619b82bc991f) (w 0x384456d862f10d5 0x1ef632887bc90d7 0x19f42e48adb18f1 0x171c285867698f3)) (q (w 0x361e41582bc9ad3 0x338a02cc0590249 0xf443b94d898012 0x19ec3de867e9b3b) (w 0x367433b47bd91d6 0x36fe0f58bf89b3b 0x246e1c37f10d9 0x172436c89729bbb))) (q (q (w 0x377e02e89568db3 0x1ef24b9c1b512e5 0x63c15e4de18a06 0x1ef44358d589bc7) (w 0x30a2435c5670db2 0x115a13fcadb04fe 0x36fa065c0cb09a2 0x32c19a44d18c56)) (q (w 0x80a6acc2ad11ea 0x9d46984de580ba 0x3412050c0a50142 0xa9c68e4d05893a) (w 0x1bde17c86f69a3b 0x2f1263ec69318f9 0x9b40504bc58936 0x239e0e888e68143)))) (q (q (q (w 0x1d92698c62b1c05 0xd5c56a4005800a 0x254e31389528ecb 0x21da0edc38d03b5) (w 0x2459c4877869e 0x18c4237857b1736 0x1424163862b0cfa 0x26aa59cc34f059a)) (q (w 0x320c6424b9b8d22 0x32162508d729907 0x291263cc8eb18f1 0x1c5a522c34f0a06) (w 0x1944634717896e 0xbf45224d73882e 0x19fc3288270948b 0x3172138c8eb0cf6))) (q (q (w 0x7940e9430b8616 0x317631582f683a7 0x1bba6f4c2390bf9 0xeb24ffcadb13fe) (w 0x59a6b9c3a91ae6 0x1dc09a4df98286 0xd3c64b89689bf7 0x5f42ad4c978a06)) (q (w 0x5544508cc69bfb 0x1a4c1a7850318c2 0x20641b048a1992e 0x8361a7820c9033) (w 0x1a3264bc5eb073d 0x145c45e889b171a 0x159c49f8b6e9137 0xbdc1aa868c927f)))))) (q (q (q (q (q (w 0x167c2d0862f0ba6 0x22f423e838301c6 0x140c60c4e038a2e 0x8aa709c6930b76) (w 0x340253bc34f14ee 0x8a42f38c1b1a56 0x387e313867a9a03 0x2452711c2730dd5)) (q (w 0x3ac23e491588a2 0x38a63488c209c4b 0x300a716c3831615 0x167a601c5bb127e) (w 0x27142f58e111452 0x159c6f086d903d6 0x38be2f386149453 0x14fa718c37d08e1))) (q (q (w 0x278c4754e3398ea 0x14a404f816a9c6b 0x5ac1fc80b89c6f 0xddc2c14e39813e) (w 0x8bc3004e3b8b8e 0x99c1154e3d846e 0x1dac6df89bc84cf 0x19ec70f862b0b3a)) (q (w 0x105c2fd4e1f83ca 0x19f40138c689c7f 0x13ec0be8c6102aa 0x3174469859c9c83) (w 0x170c33e86270c86 0x6bc4bb48d3991a 0x20b46a04e438ace 0x1a1c1aa85d30b42)))) (q (q (q (w 0x145c701861b1046 0x2b6c0d38bfe9a83 0x444085800f05ca 0x2ffe7118cea85cb) (w 0x334c1d985a91c7d 0x111c65c87449c07 0xfd465cc47d0f0a 0x168c31782ee9c47)) (q (w 0x208c1c185d306aa 0x38fe23e848110ba 0x174c4e9c9d308f5 0x3542722c68d1046) (w 0x3b45ec85d31a76 0x339a5ecc0ed1b82 0x2e3442e4d3b8892 0x391e48c8c131b83))) (q (q (w 0x34ea058c0b1135d 0x30b4609847d06b2 0x3b47234d3b81da 0x2e6c3e84e478a2e) (w 0x145c411889a9c93 0x392e01e84809137 0x25b2726c0f105ba 0x335c21c496d8a12)) (q (w 0x168a727c3cd07ee 0xf3472783bb0bd6 0x189c314864f08de 0x32242ad88eb1b3a) (w 0x143c0fa898702fa 0x9c2728c56909f6 0x34ac2d04e5383c2 0x26e43068605042a))))) (q (q (q (q (w 0x1aec63e460d8ab6 0x16742f283bb18fb 0x395631386510c9e 0xaf40c6817d0c19) (w 0x395433d8677066e 0x143c2398e511ca6 0x18a44f64e5189f6 0xfec2d14e5789f6)) (q (w 0x393c4a883bb1cb3 0x32242ad8351079a 0x37f66ce8dfc9c9f 0x15a427d850f1cae) (w 0x18340df839e9caf 0x6fe2ad89e71372 0x19ec33b824b02fa 0xae472b8e531caa))) (q (q (w 0x143c2398e510c42 0x11ba306c56909f6 0x189c314864f1c9e 0x156c6448d9d0692) (w 0xeea4f3c17d09f6 0xddc2cf8d9d87ee 0x1944327846f12a2 0x74a727c5670c52)) (q (w 0x159c6138b97009e 0x1672728c7cb03a7 0x254472885fb0ba6 0x19ec33b85a50692) (w 0x1b642ad840b1c9e 0xeea727c4fb0ace 0xddc2cf859d0802 0x1944327846f12a2)))) (q (q (q (w 0x393a728c5670c52 0x1f1a727c9e702fa 0x393c7098d199a32 0x183427d850f08e6) (w 0x1de628487788c1b 0x396e2398e578966 0x323430a8111052d 0x9c41a8828b0bce)) (q (w 0x14240f28967103a 0x387c0a4886a852f 0x1bac5ff8b7704ea 0xa5c72d8e4319d6) (w 0x143c30687c50a12 0x2bec6a1414988e6 0x2b14313862b0c86 0xde45bb460d8c86))) (q (q (w 0x18ac27d883504fe 0x174c22389d28dd7 0xfd41de8687170e 0x1bac3e585290776) (w 0x190c327867308de 0xd4427d86270c52 0x58417b87be8dd7 0x11bc0ac814f0c62)) (q (w 0x19dc3b983d707ba 0xd441a489510dd6 0x3544f385471912 0x217a0b0c77b09f6) (w 0x309c67583830ba6 0x39446b488348693 0x13ec2b386d91c9e 0x6fa0b0c47302c2)))))))) (q (q (q (q (q (q (q (w 0xd440be86c51066 0x395433b85c10cf6 0x394c709847309f6 0x396a0b0c4fb02c2) (w 0x5843e282970692 0x28da0a4c14908e6 0x38d43d3416189f6 0x5860b083370ec6)) (q (w 0x1f1c4f1817d18ed 0x18ac237836302c2 0xa5e27d8dfd0c52 0x1b663d389e31bc1) (w 0x5f42ad840b1b36 0x18a4315846f06c6 0x1b4c37f46eb89f6 0xae40c786250c9a))) (q (q (w 0x1a94378874f0e26 0x1b41c686a30d56 0x18c421f86d91222 0x15a406780d50b0e) (w 0x366c51487a68da7 0x11cc369846f06c6 0x156c20586eb0cf6 0xa5c27d850f02fa)) (q (w 0x31ec3d346d38a1e 0x1d9e0cb87668db3 0xcdc2d28d190db2 0x1b1457b867b0cee) (w 0x300c27d817d1992 0x143c36986d989f6 0x38fa369c31308e6 0x23ac70881eb01c6)))) (q (q (q (w 0x1f1a419c3510f4e 0xf640b0815904fe 0x2bdc339846f06c6 0x32241a886290c56) (w 0x14a427d877b0a8e 0x9fe70887be82c3 0x19dc3b983dd02b2 0x151c644835102c2)) (q (w 0x58614b84fb0ef6 0x10fc23e80e304fd 0x102c6cd836308de 0x13ec0be88330ab6) (w 0x1bac33d8d6919b2 0xddc1dd427f89f6 0x18a46b483ba852f 0x14a4291829708de))) (q (q (w 0x5860b0827f09f6 0x9fe1dd8833110d 0x34c423783d902b1 0x1d8a0acc62915ee) (w 0x56423787c706c6 0x221c33b83370c52 0x148c13f83bb0b82 0x11cc36c84fb0a52)) (q (w 0x9c20acc4fb1806 0x5640b0427f83d6 0x5243ea83130da6 0x35020a4c08f0fa2) (w 0x5863df815983ca 0xd7c4b645478292 0x1b4e28b860d13aa 0x1b4c0f587bd1cad))))) (q (q (q (q (w 0x1efc284853108e6 0x38c1a88e108da7 0x9fc3068e3f0cf6 0x240c3e3427f8a2e) (w 0x20e41b185a50b76 0x9fc3d384b308e2 0x1b4c29884730a12 0x1f440a485470626)) (q (w 0x336c3b54149811e 0xec41d783630706 0xeb41b18cda84ff 0x1abc016838d172e) (w 0x11cc13f84170766 0xebc1b382a484ff 0x32b41d642a58762 0x331c1c08c688a8f))) (q (q (w 0x390463081550122 0x2460be88eb0e3a 0x33c06a812304fd 0x174c701427f8a06) (w 0x1e24357828913be 0x3162369c06900b6 0x1b4c09282a5170a 0x1f6c3eb809104fe)) (q (w 0x33c06a847303a6 0x143c0be81e50a06 0x1dda0e9c51d0a36 0x120442e878507d6) (w 0x5ac2a28a1e84ff 0x3dc6df80a10c62 0x1f5c1af8cb901c6 0x1f6c1fa83490122)))) (q (q (q (w 0x140c06a847303a6 0x1a743df817d03ca 0x325c2cf41d38292 0x283c317882d0222) (w 0x14a152c1eb13c6 0xe6c05181ef0222 0x22414b800f0102 0x5544c2846f011a)) (q (w 0x23ac38e86290c9e 0xdf4007405398f2 0x18c4157811108de 0x14e02989e3141e) (w 0x5f402982a50121 0xa5c4f1809080a7 0x148c44084710c62 0x11cc02985450a52))) (q (q (w 0x1efc189869d0a06 0x23c3e881d30292 0x23ac08888d280a7 0x220431686b3172e) (w 0x11cc0f285090966 0x1c4a0e9c08f0fc6 0x31e437887f5032e 0x10fc25689e30d46)) (q (w 0x22041b186290c62 0x11cc259806d08e2 0x23c3f185090b0e 0x35340e983130f5e) (w 0x35402985f10d26 0x19f2029c149019e 0x1acc2ce88eb0c06 0x22020e9c6290c5a)))))) (q (q (q (q (q (w 0x79428481d30966 0xfc2152c53108e6 0x26240e9878702f6 0x142429884b31102) (w 0x145c23982a503a7 0x1f02152c5310d3a 0xa9604782a502b2 0xbc466e83551c19)) (q (w 0x11f4071811d170a 0x2204318843f117a 0x14c406a84730966 0xc4c3e887bf0a2e) (w 0x23c0a48053054a 0x11bc20b89f880a7 0x1e1421f84470e8a 0x1a8c702414988fa))) (q (q (w 0xd2609183b0854b 0x2472256c72f06e9 0x1b4e0368a3b0966 0x16236cc6311b7d) (w 0x14c3db405981d6 0x18360f5860c80a7 0x217423e82611045 0xf42a346eb84fe)) (q (w 0x339c2848db91876 0x349c16e83590fa2 0x151e14d80ed011e 0x1424327844f09a9) (w 0x814091897a8e3b 0x72441586a51c12 0x349c16e83570fb6 0x35414d80ed0a8e)))) (q (q (q (w 0x6fa2a3c587019e 0x9c460c850f044a 0x386c2408e1302fa 0x339c723803d0faa) (w 0x3b42c3847303ea 0x23c3e885090382 0x221c3628af6837f 0x1f5470d817d0cf6)) (q (w 0x145c13f46c58a12 0x20ac15e83370d8a 0x1f440df87a90392 0x349c16e835906ae) (w 0xa6c0768587011e 0x35406785470be2 0x30da029c0530f6e 0x24620dfc197031e))) (q (q (w 0x3b46098d3b007a 0x392c69d45478a2e 0xb92362c0ed1826 0x18bc66d82ef0046) (w 0x7945bb81110132 0x11cc3e283cb0602 0x58602981611c52 0xfdc1c08009040d)) (q (w 0x17042dd88b519b6 0x5823b9c28b0d66 0x58604787d10a12 0x14c3bbce290fa9) (w 0x1f6c28481488f0b 0x21741f580d50f52 0x1f6a0a4c5170902 0x52408e85170482))))) (q (q (q (q (w 0x25b23c3c78502c2 0x145c6a08c8f03d6 0x1e1c5be868f061a 0x1f440b080530f0a) (w 0x7d42a34161811e 0x5222a3c0d50b0e 0x5843c2854701da 0x20740f087728293)) (q (w 0x142413885e71832 0x5245be830d0d1e 0x14e0b082cf00a6 0x14c0a4c08f0fa1) (w 0xe0423840538f6e 0x2cc2a7842f010e 0x244144809d18d6 0x6fa048c1890a12))) (q (q (w 0x8c05a41618536 0xc361c081bf804e 0x11f202bc42100ad 0x153e28d8547888e) (w 0x11ea3b9c0530f2d 0x146c22386eb0632 0xafc35f80de8633 0x37c00c82bc81bf)) (q (w 0x1e162248d4a8d7f 0x11f23c3c17b0d8d 0x13a606f84e90892 0x23a23d3c0bd01bd) (w 0x4d23e3c3590386 0x416253810513ea 0x317240ec0231a35 0x322433d87bd06be)))) (q (q (q (w 0x50c202852e9067 0x22e4433816b0b46 0xd444758adb0142 0x412050c0f71066) (w 0x214c3ed89dd1412 0x3de25382cf16aa 0x1f6c082c9dd0f11 0x302409a88530316)) (q (w 0xb3c07b800f0046 0x287c228862d0c62 0x4042538b4f06c6 0x2d207bc7d50ee6) (w 0x1ec44940b5812e 0x1d443e452f894e 0x287c228852f001e 0x3dc1878773094e))) (q (q (w 0x14be3b984a71802 0xb741dd81c11cb1 0x155c3df83cd0536 0x11f423f850f0706) (w 0x2d3c27d818101c6 0x287c227862d087e 0x14bc3b980f7094e 0x3c454640f78f6e)) (q (w 0x1a2c23a868081e3 0xd5c3268ad505b6 0xa6c078882b0d56 0x3de07b87d48a5f) (w 0x31bc279842d0775 0x1a4c25384fb0abe 0x1dcc07b818709e7 0x19ec268827081ef))))))) (q (q (q (q (q (q (w 0x1fd42d2876689a3 0x1d8a2afcb510cee 0x37d44634681945e 0x6c1b383191a1e) (w 0x28b43b18623053e 0x3dc3ea4319832e 0x3de04787d10eee 0x28b2050c1eb0141)) (q (w 0x72c16e47778536 0x16ec49f48338536 0x217e31882ee9073 0x240a433c61f08f5) (w 0x187c4f6486b945e 0x133c0b5487d887e 0x133e04e8e3902c6 0x221e17781c1142d))) (q (q (w 0x19ea45ac62713e1 0xbdc62e82991aca 0x234e233857c9173 0x2d441b8864f052d) (w 0xa5c3278b5086e3 0x2dfc5b985e508ce 0x1fda48eccdf0b76 0x1ee43d787f5198a)) (q (w 0x1a04314855e92cf 0x25b61b189028abf 0x274e31485a510d5 0x157c19b867b0cfe) (w 0x18846218b4c8abf 0x13ec3408a2d0c52 0x274c33d49d5832e 0x13ec4ea83371722)))) (q (q (q (w 0x6641b7857693a7 0x1aec5fb822a93ab 0x16ec31386510bee 0x148e291871c93cf) (w 0x17045a6865118f9 0x148e27d85230776 0x2d3c31888790701 0x13ec2538b9f060a)) (q (w 0x14a40be89b8860b 0x279c1b8471d89f6 0xe2c0768d4686e3 0xe6c2d148798396) (w 0x34822d1c5eb03da 0x189c5ea49e78952 0x2d445be88711846 0x274c3db49ed8b76))) (q (q (w 0x279e4f387be93a7 0x2afa4f8c43f101d 0x28b456f83671ab6 0x27e62b181971902) (w 0x322a504ccb114ed 0xd5c3804a0f8396 0x203c16b88229453 0x22cc517c9c3104e)) (q (w 0x22ce50787af08e6 0x28de06f845b1585 0x145c3e388110f0a 0x28b4546c29b01e2) (w 0x1f643b9811b0f52 0xa6c15a808f0cae 0x2b1407b87f6958b 0x27e2459c2b51166))))) (q (q (q (q (w 0x32ac31184470bbe 0x195c28b8ac5901e 0x134257dc7a90be2 0x40418c83370a12) (w 0x1f643df87730236 0x2bec15a87a90be2 0xecc58089f88633 0x2b141e3836f0a36)) (q (w 0x1fdc4b38c81142a 0x157c28280f707c2 0x195c45983190f5e 0xc663eb82b50be2) (w 0xc641b7cc830f6d 0x134664187b88633 0x3c43c283571b0d 0x255441345058536))) (q (q (w 0x14143df87d91386 0x16ec67e82b51072 0x1a2c1aa8871066e 0x157e28b8b510c86) (w 0x157c3dcc34f0f6d 0x1ad4415455f90e2 0x1e1428282bd01e2 0x14242af45058536)) (q (w 0x2baa2afc3190f52 0x27c0bf80b9047e 0x1b4035879d0f16 0xea41d6840b00aa) (w 0x11bc1b182970716 0x1ebc15a88390fee 0x193c32886290abe 0x157c268831916a2)))) (q (q (q (w 0x1424438455f8a12 0x1f5a18cc3190abe 0x1ea43db83370ece 0x1a043eb455f8b4a) (w 0x18a43d487b7066e 0x157e1a7855f0cee 0x47400d8df510c9 0x28b4311829f106e)) (q (w 0x193e2828763032e 0xdba2afc5090abd 0x19ec2d2862910d6 0x1ea428487d70cfe) (w 0x1e1406f455f8abe 0x21fc54789a88cef 0x1ad6321875e8d03 0x1f644d4861b15fd))) (q (q (w 0x14143df87730626 0x1f623afc635056a 0x1074657838b0142 0x4043ed84730a12) (w 0x14143af87bf11d6 0x35ac0b783370a2e 0x1ee418c87a90fb6 0x26a430d880e8143)) (q (w 0x145c54685048ebf 0x1d9e0e58dc88a0b 0x18343df850506dd 0x19444d4822b0fb2) (w 0x19fc33d85c90c86 0x46c28b808f0cae 0x190c2e2460d8a12 0x1424641867b0ee6)))))) (q (q (q (q (q (w 0x1ea43ed85170c1a 0x2862af83190142 0x273218cc1cb19e9 0x1f522afc9a90d6a) (w 0x175418c40a18142 0x1ee455087b68633 0x1e243b181850b8b 0x14243eb841f0746)) (q (w 0x67428287128747 0x1c6c11186f9067e 0xe9c2f187750efe 0x11f445e803b101e) (w 0x9841d185171022 0x111c44b8cd3117a 0x14f429f8c7518e6 0x17c428b808f19ba))) (q (q (w 0x46c3eb87a90cae 0xe8e28485c4867f 0x178c1ad872b0efd 0x171644b8cd304c2) (w 0x2fd2306caed14f5 0x183429d8415074e 0x22f44078d0f0b8a 0x193c43e8df51022)) (q (w 0x5bc1d181970a0a 0x23c08d8509067e 0x1ea432b85f10a2e 0x1b64363433f8fae) (w 0x1e2453f87d91102 0x11cc4c4880f0966 0x38c28485310c6a 0x1e5c23e80ed0f7e)))) (q (q (q (w 0x14fc63a8a7b088e 0x145c0478cdd0a7a 0x1eda1d1c657067e 0x141628487b9146a) (w 0x16940888d311025 0x283c56f800f0f7e 0xcdc3ec898511ee 0x65c32780530626)) (q (w 0x5c43c48505056a 0x1e5c28483a302de 0x18d43eb8517067e 0x1c4099433f8f52) (w 0x141663088128747 0x2842e2c6350d39 0x141219fc33f0a62 0x1dcc3ec45058a12))) (q (q (w 0xd3c2848aa08c1b 0x14241a78a348c9f 0x21fc12c86808ca3 0x174c30946819b92) (w 0x159c41c823d063e 0xa34614423d8b76 0x1f645b7861319da 0x174c20f880f0f12)) (q (w 0x23c639844719a6 0x135c719833f0b76 0x145c29f840b0a7a 0x9842f146b58cae) (w 0x186c41186d98d0e 0x28435a85c48df3 0x145c66e46b58a62 0x1b7c0b946b58d6a))))) (q (q (q (q (w 0x6342c247138d4a 0x180410283630b4a 0x1616141806b13fa 0x1be63a0877d0df1) (w 0x1941c5847704fd 0x1a1c13083b1195e 0x11bc1b188230c36 0x1b6c0b9427f887e)) (q (w 0x9fc20a871b8e22 0x11bc1b18cf3197a 0x1b7a13fc43f088e 0x1e14389478b8d4a) (w 0x8f4303859a8e27 0x159c3ed86571bee 0x1c4c0328200847b 0x32f411e889b05ae))) (q (q (w 0x2dbc2be818d06c6 0xe0c1c687d90ace 0x9fc23d880f08fa 0x2843ed85bb0a12) (w 0x46c35a833f0a62 0x28431a8c5b0f52 0xeb211ec5170a62 0x203c1c5843f1712)) (q (w 0xd3c65087be84ff 0x159c3b98e471896 0x145c2dd827f0fb2 0x1b4c28487970fb6) (w 0x1ea43cb806d0a12 0x18d4239823d0966 0x120211ec33f0a62 0x203c1c5861f0346)))) (q (q (q (w 0xcfe14684ce8347 0x1b1a267c2fb11e5 0x135c0bc878918da 0x102c29e823d083e) (w 0x29421b46078a7e 0x170413b8615013a 0x306414581e10bce 0x226c1aa850904e2)) (q (w 0x28bc11e85310fb2 0xfc628483f0886f 0x180c2f388eb063d 0x111c37c46b58ba6) (w 0x32bc23d8415081a 0xfc435a85a10706 0x28bc3ec84370a12 0x181c0b785f1047a))) (q (q (w 0x10de59c87b687e3 0x203c41381c11409 0x1efc0ac87d91386 0x1d1235ac1f510a6) (w 0x186c22386f31afe 0x8f20d1c80f0346 0x37a1f8c3f10d6a 0x23c657838d0232)) (q (w 0x14ec26b87850236 0xfc61f887db083a 0x4046e78917001d 0x7d442987bf0782) (w 0x181c0b7823d07e2 0xfc60778dd08783 0xebc1d4801506e9 0xf0628b83c08c0f))))))))) (q (q (q (q (q (q (q (q (w 0x1ad606a80cf0d5d 0x1bc438a801b1939 0xe1467381d900c6 0x1afa0ecc03d0716) (w 0xf043cb46bf8536 0x96422381d88da7 0x304c3c2848108fa 0x3b411e81f5185a)) (q (w 0x68a0ecc5170da6 0x33740ec823d03ea 0x68c1e0860c8347 0x145c0d1460d8a2e) (w 0x1f2c0e98c828347 0xf0411e863508e6 0x7640d187c90c1a 0x1a7464141a38da6))) (q (q (w 0x14c431a81a30be2 0x14243c341a38c1a 0x310428b81a283a7 0x1efa0d1c23d0c1a) (w 0x48413f460d83b2 0x277c2e984b310ba 0x1b1c14a847303ba 0x18d43c487db0a12)) (q (w 0x5bc1e0823d0a62 0x183436981a302e2 0xe437a81d68243 0x372442e8ab10e4e) (w 0x14242ea855f0d02 0x18d409085f10d3a 0x76411e81f50a62 0xf043b985170fb2)))) (q (q (q (w 0x48611e860d1882 0x10d41e883cd0af9 0x28241458e2e8347 0x8f64e987d683b3) (w 0x320a13fc8790fb1 0x386c05043c18d26 0x21e43cb455f8242 0xe2c49a460d8fb2)) (q (w 0x13ce42784f28d03 0x157c3d486930479 0x1b4585846e847b 0x8f43c686290716) (w 0x48427987970f52 0x157c1e0855f09f6 0x4843ea423d8fb2 0x8f434e80a089e7))) (q (q (w 0x272c3eb40a18c6a 0x24c436455f8fb6 0x16542b081cd0766 0xd8c1df83f51952) (w 0xe2c3408ca31222 0x21b2049c5d519a6 0x155c718840b1186 0x24c3cb84a70302)) (q (w 0x272c65487d70ac2 0x17541c5875f0a1e 0x8f43d487d90fb6 0xbda049c0a109f6) (w 0x18640e0868906aa 0x2694654859501c6 0xe2c4e387bf054e 0x1ea43ec87db0baa))))) (q (q (q (q (w 0x1cd2049c23d0126 0x11417b40a1970a 0x24c38e8522847b 0x27ca2afc55f09e6) (w 0x8bc4e646c794ea 0x3ac1c984808da7 0x3ac1c989a48deb 0x13ec1b8878c8727)) (q (w 0x269416b859486e3 0x1c4e70d83708df3 0xe2c3ed85d50df1 0x484049855f0e26) (w 0x7046aa471d89e6 0x1f6c3df85d50b2a 0x24c2af87130716 0xd5438e87970242))) (q (q (w 0x20bc3ed471d89e6 0x484049855f0e26 0xdc2389c4f30e3a 0x1a144d243718d26) (w 0x3b4693871d904e 0x18c1d747278716 0x1bc438a86a3082e 0x1864344825903ae)) (q (w 0xe4c6698ca90b2a 0x1c9c3ed85d507ea 0xdc40fa838b1946 0x1c746a841d789e6) (w 0x30443df437181da 0x75c1c583710f6e 0x1f64049855f0e26 0x14143148aae8127)))) (q (q (q (w 0x157e1418aee83af 0x3de09080f70125 0x48607b81790c9d 0x193e33e8a3f0595) (w 0xf0607b83c109e5 0x1942389c3111671 0x3dc31a8c830aa6 0x19f2090c4f30242)) (q (w 0x18c41a7864f07ae 0x13ec50f8b4f0c52 0x13cc1e0812101ee 0x3c0c08b608243) (w 0xc1421e8b4f06f2 0x3dc43084f3094e 0xc163cb812103ea 0x13ec291842703b1))) (q (q (w 0x1a4c049812101ee 0x2443c441d989e6 0x3b4092805500d2 0x48418281d91906) (w 0x75a048c4f301ee 0x13ec6418553069e 0x75e0ec84f301ee 0x1412182cc410f7d)) (q (w 0x5bc50f834f0c52 0x13cc182809103ae 0x2460ec812101ee 0x4860f282f91aad) (w 0x19f40ebc57b0595 0x23442bd867c83b3 0x3c1dd85a3069e 0x1144227837706fa)))))) (q (q (q (q (q (w 0x2e7c5a786290c62 0x13ec2b38657094e 0x18d43894305856a 0x24427980f7060a) (w 0x2eba1e0c2cf0126 0x3dc04884fb069e 0x2dd46df452389e6 0x1e240c481d3130a)) (q (w 0xb2c0c681b70abe 0x1efc3ed82a7069e 0x1e5c29186930f52 0x13cc07b830509f6) (w 0x74e1e080930122 0x8520ecc34f03b1 0x8ac4fa882d04d2 0xaac154800f12a2))) (q (q (w 0xc140ec85cc860b 0x13ec2fb8e4312a6 0x3dc2b381ad1c76 0x24c04884f303a6) (w 0x24e34787dc8123 0x1f7207bc75f0fb5 0x34e43eb41d38122 0x74c254884b0fb2)) (q (w 0x145c07b87d883b3 0x24c3ee884301ef 0x76604881d90127 0x24c0ec89e70fb9) (w 0x18343d441d98122 0x172c45c41d983b2 0x704284827106be 0x1efc0cb8517142e)))) (q (q (q (w 0x1d7a182c38b0fae 0x24c18287db0a2e 0x1f540ec87a90122 0x74a0ecc7b70fb2) (w 0x76404880931842 0x24e04880931906 0x1e1a0ecc4a90919 0x12a43bc40038006)) (q (w 0x193a182cc830ee6 0x18a4318881307ae 0xd3c31b888108e2 0xf063b985091672) (w 0xd8c0bc8cb50a09 0x142444084710c52 0x7643db84a90fae 0x24c1e081d30f52))) (q (q (w 0x24c0e9830503a6 0x320c2cb877283b3 0x24c0e981d90d1e 0x74e0b788a08127) (w 0xbd20ecc1890ab5 0x143c3464305980a 0xf0617a849106aa 0x12d2279c5e51441)) (q (w 0x1a3c48e4505889a 0x15ee06a86a48a47 0x37a2d1c1c31b45 0x155a2e5c6a51c2a) (w 0x219a2fbc529175a 0xe7a306cb3f07ca 0xbcc2f284871376 0x2a52327c59d0b3e))))) (q (q (q (q (w 0xa6c06780d50b46 0x1c4e0e88a028ca3 0x7c238ec20f0fa5 0x1c9e2ce859b00a2) (w 0x1f4a3bcc4ef17a5 0x1f263e8878d8122 0x1f2e0928b1f075d 0x812411c05105ed)) (q (w 0x65c036897f04a6 0x20de1b58ae8905f 0x1a323bcc5210ef1 0x3a425c5190bb6) (w 0x219608b8853821e 0x45417b820b05e1 0x1a7433f420b95b6 0x1604011821490cf))) (q (q (w 0xcec6f1486b835e 0x13a633b84e890db 0x19de0db89fb12ed 0x164a438c4db0765) (w 0x1b0409280310066 0x1f0c04787c08d83 0x21fe00087d290fb 0x10842c2489b8f92)) (q (w 0xfcc3b885b89143 0x106e20d8a508b73 0x7ac396827319d1 0x1a54690472d844a) (w 0x8c46648b38956 0x23c04887e29173 0x23362e886129187 0x2dba3d6c0350f59)))) (q (q (q (w 0x13f42ab49178b76 0x254627e8468923b 0x341a4a9c3c51c55 0xcac28f49558792) (w 0x11c426b84d28657 0xea2269c3630ae2 0x160a4b3cb3f070e 0x36c52f497f8b8e)) (q (w 0x21ca4c2c29b01a6 0x34c6ed49c387d2 0x7541c7859493a7 0x29c201816493cf) (w 0x100c0b540a7892a 0x15420f83ae93f3 0x28162878b3693fb 0x2692504c3f70741))) (q (q (w 0x287e2ea8be11692 0x302517c337187d 0x2b2c14240c18246 0xd942d6881e946b) (w 0x22de26d88b6947f 0x11c2528c69b0c71 0xf3c2ac4a5f89fa 0x2a361da85ec94eb)) (q (w 0x3892547c4fd171d 0x139c35584470a36 0x1d5c06a80d9019e 0x2a86652839e952b) (w 0x27fa3bdc4990ef5 0x40c44a4ac5822a 0x139451f48958942 0x34406b86aa947f))))))) (q (q (q (q (q (q (w 0x166c13785ec9597 0x126c236426f8b3e 0x2bbe270853a95d7 0x33fc2c18243137d) (w 0x2bee2558d20937f 0xdac2bc82bb0ad9 0x2546252895095ff 0x11ee2238da708f5)) (q (w 0x2c0620e85110a75 0x11fa52fc4a714bd 0x33c3514b0b8c36 0x2cfe1c28740966f) (w 0x2d2620a84e30a81 0x11c25a6c39709e5 0xff40594b4f8052 0x16f42be43fd8176))) (q (q (w 0x2dd62958bfc96ab 0x2baa5c4c44d15d5 0xa5a575c44d0052 0x2cb424984c507fe) (w 0x10142474b8f889a 0x101424a4b918b36 0xe40924b978802 0x33c2bd4bad80b6)) (q (w 0x143c03687ca8af7 0x1360268a58975f 0x305a4d8c3971361 0x16c34f4bd389f2) (w 0x168e19c85a28d3f 0x2f5643680cf01aa 0x2fd614d82dd11b2 0xc9e0a7832702a9)))) (q (q (q (w 0x2ff25fbc3bf06e9 0x128c2464c018a42 0x301627a846a9807 0x4ec23580231325) (w 0x61c27e8a5f16c2 0x302607e84929327 0x3b469e89e10901 0x2efe1bb8bbe93c3)) (q (w 0x17ba598c4311661 0x26f4674406180c2 0x3a2f7c4870e5a 0x2cb4396c113021a) (w 0x1dee348877a9823 0x287a60bc40b1221 0x197a50fc5950382 0x27aa60cca5509ce))) (q (q (w 0x100c6ba49eb822a 0x27341178ade9853 0xf5c45c49cd8b56 0x22e60d7857f0b02) (w 0x2e4a61bc0630761 0x32c1994b93873a 0x30ee1418d3e8197 0x31061ab83591549)) (q (w 0x17ea621c5b3183d 0x179c4984c59883a 0x316e14086009263 0x28842ce80511541) (w 0x1444864aa18ace 0x233a028c59b0b3a 0x5040a648cf8666 0x2e3c0628632921b))))) (q (q (q (q (w 0x1134235846d0992 0x16f45b940c58ace 0x3125c7c2970993 0x45424b4c5d8016) (w 0x18c02d86a498c3 0xb6c378872098d3 0x40c5fe4c6b85ba 0x11342474bfd8946)) (q (w 0xfdc2868c6d8936 0x181a1e7c3cf0772 0x2b6459d450d8e62 0x19f4301867a95b3) (w 0x6ee1b281ba9677 0xea236cc6d90d15 0x1464206868707d6 0x31ce03880b498df))) (q (q (w 0xea41d880330729 0x2b160bd8ac498eb 0x31de28c840d0a75 0xc5432f81fd10b1) (w 0x7f6322881b13ca 0x299263cc5671a29 0xe742494a6581ae 0xabc08782f298f7)) (q (w 0x32061bb8b2098fb 0x322e226811318f5 0x15e20a3c14714b5 0x20441ad4c8f846a) (w 0x1914345885904c2 0x1352345c7410e52 0x13d461244d589ea 0x2f5e0b88bd68e53)))) (q (q (q (w 0x5ca612c37d0df5 0x9cc2f64c9780d6 0x9c1ec837e993b 0x2cde06a8b369943) (w 0x99a306c3e30c19 0x341a11fc323047e 0xfdc466426788f6 0xa2c5848d01076a)) (q (w 0x267c5b6862f1626 0xb9c358447b860e 0xbda358c2a7058e 0x23360f589c504e6) (w 0x342b38c570b3d 0xb8c1634c5788aa 0x24b2171c2a70646 0x159c6ac88170586))) (q (q (w 0x115422886290016 0x315c2ce40c7818e 0x31e2b380c705c6 0x1004171c10f073d) (w 0x342cf859d05ee 0xa9c0638633065e 0xccc19486b10ace 0xa9c2b380c70c66)) (q (w 0x15fc12582ca818f 0x7ac115824b8366 0xc8e06382a70ace 0x92c11582e31199) (w 0xc8c2cf859d0802 0xa9c2b3800d018e 0x8ac22b8a0a818f 0xe7c2df83b90596)))))) (q (q (q (q (q (w 0xb8e00481b70afe 0x344459d89070af9 0x23342f6834f0b76 0x167c2ce804f0736) (w 0x159c62582a703de 0x2c42191c0c7001e 0xc8e1538323036e 0x1f7462980010fc5)) (q (w 0xc8c3ef46b18fa6 0xd1c11546b18d62 0xdec12582cb0b9e 0x6dc17185810afe) (w 0x166c4e281ef001e 0x31c15385670b3a 0xa9c2b3824a85c7 0x180c3028554902f))) (q (q (w 0x131c1db837f0afa 0xcbc31984570996 0xbec17b84b10d62 0x26ec02789bd05fa) (w 0xa9c2b381ef0b3e 0x3c17185d3018e 0x241e40b822b018e 0xeec26584c70aa9)) (q (w 0x179430186050c66 0x1ac425885cf0652 0x15fc17e837b0596 0x34740db8a010b02) (w 0xa9c2b3822b120e 0x205c19182e30ba6 0x23346d8859e8647 0x159c19181eb0bd6)))) (q (q (q (w 0xeea171c2e3054e 0x18cc227829716aa 0xe7c02782f7065e 0x2dac11582a70b32) (w 0x179417185671572 0xcbe0db800e8647 0x25dc00744b183de 0x12c60f784b10997)) (q (w 0x159c06383230b3e 0x6dc265432385c6 0x12c42ce44cb801e 0x12c617180c70ace) (w 0x167c02788cd1379 0xa9c2b384cb03de 0xc8c25882e3018e 0xe7470042e38962))) (q (q (w 0xd1c2f285ce8647 0xdec165857f0776 0x12c62b3800f12f2 0x22ec258832f0b01) (w 0x166c0f588170456 0xc8c06382a70b3e 0x173a197c56705c6 0x18cc0f586b30ce6)) (q (w 0xeec45d84530456 0x16042bf837b0596 0xa9c40b800f036e 0xe5c2b38323018e) (w 0x23fa063c2e3065e 0xdec4bf42e388a6 0x3a197c1b70776 0xd3416544b198fa))))) (q (q (q (q (w 0xee42f6434d8366 0xa5c2be45558caa 0x1f9c04787f08b33 0xf741ec8b728c0b) (w 0x1ac645f89bc8ce7 0x7e23f8c2ad1109 0xc448041f9862a 0x327c48b48178066)) (q (w 0xe8a442c5bb16e6 0x253416343a381fe 0x3ca45fc2cd036e 0x136c67048cd8c46) (w 0x23fe66e853d0a7e 0x1c8616d872105b9 0x385239fc31b0e7d 0x300466b49019552))) (q (q (w 0x23f41b486d6920f 0x270438089530d56 0x162411d43698bc2 0x146c1b484750542) (w 0xe2c40d8a6b0d8e 0x111c1b4423b9ba6 0xd5c3428785101e 0x8ee1c58dd30476)) (q (w 0x254c47e83c31899 0x11d6130885886d3 0x5040b445899036 0x1b1e29389ea82d3) (w 0x51a36bc52b17f9 0x61447b41478562 0x24b60c18e368563 0x224a4a6c4551811)))) (q (q (q (w 0x113c26a4893894e 0x25fe1cb8b9089ab 0x27fa1e7c3f9079d 0x159c05843f982f6) (w 0x26ee1b58b0e8163 0x303c193824302a9 0x167413287268487 0x1b2431242658c26)) (q (w 0x17340d686688d93 0x146c36c46698ace 0x2716705877f0766 0xcec456823711b1) (w 0x1d4c3228c1893d7 0x138433149ff8e22 0x191c25b86629417 0x1d5620a8754896f))) (q (q (w 0xc6e533805b0635 0x299e281834f02a9 0x1f7443fc87f0fa1 0x2aa656e81fe94d7) (w 0xc5e18b831505b5 0x2fa43f588790fed 0x2b760db837d1712 0x2d541dd839b09e5)) (q (w 0x247c1324b0f8ace 0x2dbc2b381b7035a 0xc1c31f426596e6 0x149c53a89ce9623) (w 0x23c04887e494eb 0x2ff629385569723 0x302621485250aad 0xf961f383e510b1)))))))) (q (q (q (q (q (q (q (w 0x18bc15680c30455 0x96413085948187 0xebc5fb83ac87cf 0x30660bc8df88b2b) (w 0xc263db83090c79 0x273a31ec4fd160d 0x32ca53aca751b3a 0x1cfc1ca4c4d809a)) (q (w 0x6fe04f81be8e7f 0x217262bc39f04dd 0x18b452c4c9f8b1a 0x193e0f2864e994b) (w 0x29641da80091635 0x2962655c56704de 0xbf431f4cad873e 0x168402582769963))) (q (q (w 0xbc40b4cb383da 0x113c2768b9e805f 0x145c5b38d5c89db 0x5fc1d148178716) (w 0x2d9e15382f28747 0x1d0a65ac5090df5 0x11141d98c1f0da2 0x1742221c6230886)) (q (w 0x22b2126c24d07ba 0x16221eec5b31ab6 0x26dc1d845d18a2e 0xe143a846d186ce) (w 0x26de1bc84708ea3 0x1c0241acbd31069 0x18845414bd39596 0x34ac4fa8a588c43)))) (q (q (q (w 0x32e618d83b29507 0x198a663c40d0a7d 0x7e632288fd03f2 0x260a66cc82d05ed) (w 0x255445649838112 0x14ec1e1865e99c3 0xd946cd4ced89c6 0x2c7c2c94cf3882a)) (q (w 0x188c21f861f05ba 0x5400e82048b27 0x2c7e2d78c5a802b 0x144c52a4c5b983e) (w 0x340627e8ba099ff 0x3044187807b0269 0x28d2688cc850206 0x28d62fd85ff0466))) (q (q (w 0x27e608189f91695 0x2aa219ac6530669 0xf144a14aa98386 0xdc61c58370878b) (w 0x2daa4a1c64b0db1 0xd5c1904d198ace 0x3c268dc64d0542 0x1a4c44e48cd919a)) (q (w 0x4dc03e830e913b 0x39342744d1d826a 0x19be27a866e9a43 0x3c157810f05ed) (w 0x2e3c1dd4c7998f2 0x34c627c89b6971f 0xb2263dc10718f5 0x246269dc2a705f6))))) (q (q (q (q (w 0x19c5664d3f8b1a 0x80411987c7194e 0x65c6628d5f0eee 0x292c58b40678396) (w 0x30f661e8610998b 0x3a4415811f0401 0x23a4419835701ca 0x33b460f4d438396)) (q (w 0x351e32289eb1036 0x17840e888e704c5 0x2a0212dc35904b6 0x65c5fa42638672) (w 0x19744b6847091cf 0xa7c6a4496d89ae 0x2e465c887ec9503 0x35b25fac8c30fd5))) (q (q (w 0x88c46a4d4989c6 0x15fc1bb85ce91ab 0x352e0dc856717d2 0x159c39389bd1955) (w 0x1c9a6a6c6390d2a 0x173c6a8c2250bda 0x14602886149aab 0x14230ac02917c5)) (q (w 0x6dc4cd45518aa2 0x232c2e7837f0afe 0x8940f6839f076a 0x159c393859d0b36) (w 0x355e027816a97c7 0x26f464e8d5304ea 0x3546bc44018802 0xc04061864e9ab3)))) (q (q (q (w 0x2dca061c5671572 0x38c446b837d07b6 0x33c677464f8ace 0x2314327800e91af) (w 0x1a6c31d48c58ace 0xf2e60e83ca99df 0xf2a60ec5cf1335 0x79462f8c270bde)) (q (w 0x21ea2f7c5670602 0x20e60638ce51072 0x8ac2de82ad1255 0x247c30b492b9336) (w 0x24ac2df81b50afa 0x18e418184af1252 0x191455c80c70c76 0x247e2b388390fbe))) (q (q (w 0x25e415784551729 0x1f4a495c5670646 0x19544958c2798a6 0xa41bf8227076e) (w 0x180c2be857f1336 0x17942e98531123e 0x1384063856716da 0x247e3e888390fbe)) (q (w 0x309a061c0c318bd 0x1f7c5b685d30936 0x25e2613c5670a46 0x314c3e98323018a) (w 0x180c2be857f06fa 0x2e3c3ef8c270c72 0x17942e9891f0a46 0x1efc2b38b6d0186)))))) (q (q (q (q (q (w 0xb9e1738492818b 0x2db4291c5d318a5 0x46c3b987df0ace 0x23c34d491f818e) (w 0xc0c60587d10c76 0x247e298891f0f2e 0x25e62b38a8d16d9 0x6d4230861b1251)) (q (w 0x232c58d84e106c6 0x370a0dac7d10fbe 0x17ea0dac1b512e6 0x6d4494c99b0b4a) (w 0x159c5b685d312f2 0x17bc3ed80c7083a 0x6d41128928836b 0x174c06385ef083a))) (q (q (w 0x6d63ed856716da 0x8944cd85a518b1 0x24a63ed85d30ace 0x6d63df80c50369) (w 0x317c4bf89290bd9 0x1f4c0da849b089a 0x2db43df80c7123e 0x315a062c0c50ace)) (q (w 0x91c0dc83b50012 0x159c5b98be91196 0x232e24f87d4836b 0x1edc48fc0d90fa1) (w 0x2bac4b9c7971253 0x2dcc5f482470372 0x1a6a123c0c71332 0xeea171c2e31802)))) (q (q (q (w 0x210c32a437b86f6 0xf5c319899b044e 0xdec007837f08aa 0x18fc17082e3052e) (w 0x91c06383230c72 0x166c1cb859d022a 0x294a171c8cb0ace 0x266c4958225137a)) (q (w 0x24ae06385670afe 0x24ac1eb8b750775 0x45417188cb172e 0x91e3df80c5048e) (w 0x18cc22b800b1635 0xb841dc82e3918a 0x2c42f6855516f6 0x30741128227137a))) (q (q (w 0x31c31f85670d22 0x1dcc34d492b8c72 0xf5c49549798fd6 0xed44628b1a9257) (w 0x26f42f6855516f6 0x266c0148225044e 0x25e4348892b0afe 0x31c5fd86390ace)) (q (w 0x24ae06381b4918b 0x25e63b986910fd5 0x3074113865505c5 0xb841cf83b50772) (w 0x23142ce859b03de 0x18e431f89791256 0xb8e063856717f6 0xba431d855302d5))))) (q (q (q (q (w 0x18cc174c2e105d6 0x2c11384570caa 0x100c1ff837f183a 0x354c0da83b50772) (w 0x7bc2cd80c7094a 0x2e52175c5670b3a 0xee42328c1d1276 0x159c10381b5076a)) (q (w 0x1a6c31d82e1095e 0x166c06382e305d6 0x81e2b3859d03de 0x155422b82e91729) (w 0x307458d82270016 0xed41dc8405080e 0x159c2cf826f03d6 0x30720f5c4a5018e))) (q (q (w 0x26f4112899b07ae 0x31c2b381b503d6 0x30741eb81b483d7 0x1f520dac2251336) (w 0x91c171820703d6 0x33ba0f5c7bf018a 0xb8c0f583030956 0x7ae3df80c5048e)) (q (w 0x302c3e8808f0fd5 0x1dcc3e942078956 0xb8c0f5820705c3 0x1efc06280c7048e) (w 0x27b4469883883d7 0x159c34785bb19be 0x91e25287d4840f 0x5a41dd840309e5)))) (q (q (q (w 0x5a62a6854309e2 0x2b6c0b4817d064d 0x16fc607822b0faa 0x31c5b98be916aa) (w 0x5a610385671572 0xb8e2bf86150c2d 0x81c0be80c7064d 0x1a5417185bf1942)) (q (w 0x2e52103c567018e 0x532174c653098e 0xba422b88f50652 0x2c06582070a9a) (w 0x16f4115837f055a 0x1a5465082e30b7e 0x159c55c80c7093e 0x2e12381690faa))) (q (q (w 0x2c0b4cbcb0fa9 0x2e06287bf03d6 0x1efc00580c30bdd 0x1dac24383ca8017) (w 0xc0417782f50c5e 0x2262061cc5f03ca 0x26f464e840503ca 0x31618080c304e6)) (q (w 0x1a6c10682e10d35 0x2fe05f87d283d7 0x18bc603815d02a1 0x154c061823f0602) (w 0x7ac6498c5f0a96 0x26f43b58c930602 0x31606280c304e6 0x33ec10c80430129))))))) (q (q (q (q (q (w 0x18bc60381e5018a 0x30c13989bd0ed6 0x18bc60381010602 0xc0413989bd0ed6) (w 0x7c0a640c58186 0x5740ab82e51732 0xc04061823f0216 0x30c67d80948187)) (q (w 0x20b402781e50602 0x794062888b19d2 0x26d204ac7bf0602 0x21ca061c19712da) (w 0x3161fa851702da 0x624217850117f9 0x1254316804c829b 0x55e1cb85251362))) (q (q (w 0x1e5a0aec9930f2d 0x1efc0ae816d8606 0x1ea4482810482bb 0x4dc07d800f00ee) (w 0x1f440c3813b16c2 0x1efc0ae80950016 0x1de3df816d0f2e 0x1de03b84ab0f2d)) (q (w 0x149c08a89070aad 0x1de06c807681f7 0x1f5c2d380c31461 0x2c03b87d1094a) (w 0x30e2af878880ef 0x1de04a80770f51 0x257c27e8b4f16c5 0x57615382fd094a)))) (q (q (q (w 0x6343eb88210fa1 0x1dc3db815d12be 0x1de04a87bf0016 0x1f7c3df8c6712e5) (w 0x1a443df8a4500ee 0x1f4a0aec0770fbe 0x1f7c0ae80930ef6 0x1de04a800b00ee)) (q (w 0x26ca0aecaed1a0d 0xbf415389e312ca 0x1de03b87da83d7 0x2202103c69b1481) (w 0xb8e24d820d889a 0x22dc271865b0189 0x169c19c833b136a 0x65c02987df1462))) (q (q (w 0xc0c3ed87d70fa6 0x2c3df82fd0f6e 0x2543d487bf02da 0xb960b687be818b) (w 0xb943df82fd1251 0x26d2175c0c505c6 0x1f5c3ef81970b4e 0x14fc50283ae85df)) (q (w 0x135c583432780da 0x1f6c005891f05de 0xb9406282fd0f6e 0x2543d487bf05d6) (w 0x18c40938492818b 0x42425181b105ea 0xb9604a87a88363 0x128c24881270929))))) (q (w 0x56c0d842eb8212 0x128c084813705d6 0x6c63cb87bf018a 0x1eda175c2e30fa1) (w 0x81c48f82ef806a 0x1dc54882eb08e6 0x2c06281b10fb6 0x1b185ca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,9335137995815587864721),(2,10847144930335655264275),(3,220453289377796),(5,136904701681718),(10,37936372719621),(11,391858251249393671),(23,47832446869511),(26,8412530502476195242009),(38,8523413684433464918167),(40,633898146676437117014570901686),(41,9335092931777203462169),(43,62127104729095),(44,391835709717291015),(48,596759340739570269703627743372),(51,33853723433382603550695449),(55,1013428675763691673),(59,1121528264114577462),(64,92369178460297),(65,131956429430928),(71,16979255381),(72,139102516093015),(73,1139536064345866327),(74,1121528264114118710),(76,1040455773099180166),(80,1463717709329129476),(83,549710667369788644338594611334),(88,1080990919531282598),(90,7674566190327542120583),(95,141301606850645),(96,8117535783455444705305),(97,648580471500079129),(98,9187559539623934566454),(99,127008962437301),(100,100067639189659),(101,1017931177758515355),(111,378315564046663684),(112,37782953708079925550268453),(115,88255274414892394825711620),(120,391843407506776071),(121,47834259185671),(123,131956831166551),(125,68010194893611052574179473),(130,79172421058601),(140,7584096261),(144,1040435979809628329),(147,1121523314164293729),(148,563017031214342189),(151,139104932995124),(163,14429937811),(164,16980279383),(166,1013428677844246673),(171,69823768090473735042547880),(172,1040432130578718807),(174,30528919139015787901730852),(175,391858252256043033),(176,1764713253186938012756388855562244),(180,136905372663904),(182,136901614297112),(186,53332153114649),(209,8855468603955100655822),(216,9187559539625947832374),(218,5111761501162993638828428328558760),(221,53332018872397),(223,7674777888098673107077),(233,9335079445719279796257),(235,8744788123567508594866),(236,9445746397716005126289),(237,27204041017110589860069415),(245,136904701305013),(251,882795696649994373),(252,563000535184474158),(254,68725785722932),(260,307042983687550624507871477797),(261,7932924208295330545833),(262,139102718189781),(263,563003285574426679),(273,216057927548972),(285,4612185974616713781292),(286,7010587004608040738951),(287,12819341489),(288,62128917299232),(289,9298149904034957664416),(291,136903762026592),(293,1031448571629945005),(294,138554371768461),(301,56628540227631),(305,68725651234869),(306,596759038729724023150413791413),(307,2535568624522595602140947095846982),(309,828762948898250902),(311,1080990919330218182),(312,1153060609002799278),(316,1008905282778824789),(319,1035875746742345753),(331,1031444175731146949),(338,252556090025577527100190015492),(344,990895282383364229),(347,8892159402078050238597),(351,213856219611140),(360,3320796782121629925382),(368,1139537713680515224),(369,139104932782293),(371,65289927305006456356921511),(372,8523427207879213932722),(373,139104932782164),(374,454892702174330905),(375,8412152194057900466201),(386,69520835582720337681768598),(388,1153058408301273140),(389,1153058408905384089),(390,68916446482411162749247630),(395,33539064520726),(396,508963386433019926),(397,1842018980529963033),(399,9335115471767988977758),(401,1040455773166428295),(403,534855084482157969179645575193),(405,3542202753600629358668),(406,999917878962200726),(407,76473007717344430653874309),(408,118211795779737),(409,124258908332187),(410,8080529691580627828890),(415,4888615376302194322883018631553160),(420,43985028784153),(422,1139536611954278573),(432,8191174119527472611470),(436,8389238854),(439,140754468642868),(440,56630687752217),(441,67077793103919),(445,1031444175261311109),(457,495452589698260999),(460,8191322758109539254407),(465,101165338599559),(473,224306412503116),(480,65289927187904618432741486),(482,68727664648261),(487,76171514123198172359172303),(494,68726255534125),(498,8389271631),(499,56629546967087),(502,4058707082415199346758),(504,1787976884513071108),(505,224854020571180),(506,7584014415),(508,999899734134145169),(510,7637744768020833730696),(512,616566683931853353859925205152),(516,1085494518219399313),(520,1837530776884428881),(521,67076719501344),(525,508967237811183693),(529,508967237542346769),(530,33853465129440271045066768),(539,139102516609076),(541,67077793480751),(542,125358822826131),(545,212951379493263056944465543192),(549,14351972260597132320786),(557,558479892791304238),(561,30240126844950),(570,68725785485359),(573,343046002966324820440256905876797497090145),(578,463901000940683289),(582,136903694655641),(598,14315123807345938309124),(600,7932928714642998476932),(603,68725852823612),(605,51132458631176),(606,3542193743102302847003),(607,14757823148216879308818),(608,743162665576996932),(612,1085494519158907076),(613,8449626716384896630918),(615,100617461899414),(616,9445872499604612448308),(617,65289853135170859092639781),(618,137453853434069),(628,3468379745206075965444),(630,123709756711065),(642,9150593986187910340760),(646,14647165200672978731078),(657,131400028921943),(663,2292159899516661791140634542882820),(675,51683154124822),(679,6107619350),(680,42540184515161070490359503445657305249),(690,213861857525859),(693,3320796782122099744774),(694,563009333827764284),(701,218256615088134),(706,1031386442443857937),(708,8389378095),(713,8191322699277344890918),(714,11953940565910712549380),(715,140754200207513),(716,8707894651365021622478),(721,2535452245765937192140834678652932),(732,37480722248663321169739820),(738,141303352131705),(741,37782363308648837968609284),(742,1040457421158785193),(744,68725987008559),(747,62129319985231),(748,508963388110798895),(763,68010194893606654997430422),(770,1139547059529613432),(771,11953940565911384195142),(773,636377351706831180215142916232),(774,56630687965263),(775,139104932995253),(784,463909248217538601),(798,136904298914005),(807,76171182113334441092489349),(808,119988027666791615414214681),(812,6494042131851214160008),(818,136901614051380),(819,1139543212245655733),(820,8523427202928861323396),(821,140754199961781),(822,1031448573240713380),(823,120410818969760),(825,127008962617485),(827,1031441425005715589),(832,463918594938707993),(837,37782400256209871622873142),(847,30238717452295),(848,117654254428230),(849,216055242866692),(850,218254266122244),(851,2140029502323630850052),(852,213858904293420),(853,222652312633348),(854,33853944789819433645621292),(855,224851335888900),(856,9298289548613520146631),(857,1085494518957334694),(858,224853684854790),(859,68726255132717),(860,3350797),(861,132503634845865),(862,463918596079673369),(863,25389656068923175989297158),(864,3800484196624749502471),(865,3252501),(866,30831076779902308186267652),(867,123709488275639),(868,302088200883787143912926838834),(869,3252503),(871,1153060608666992819),(872,68726255362056),(873,508966138433347621),(875,136903896260761),(876,13503566162689428013134),(881,3318049),(882,3350817),(884,3252517),(885,4132530091355816509444),(886,8388993063),(887,8191178623127905370262),(889,3252519),(890,463922444504342535),(891,1040432131384615062),(892,4058747614811174461495),(893,120960709206212),(894,990895283792871584),(895,217707194990636),(896,222105241501740),(897,120960709206169),(901,3285297),(903,3350833),(904,213861052039244),(905,495452590638030895),(906,216060075294796),(907,4575224928077240451148),(909,3320765255822310834192),(910,963839046244278327),(912,88859811125191751070040070),(913,3187007),(915,8781690634856698331304),(916,120410818740364),(917,3350847),(918,14429642884),(920,3252549),(921,3318085),(923,3187015),(925,3252551),(926,3318087),(927,30830781623002576042795014),(928,222657145061452),(929,84023517582450822507331602),(930,217709342736460),(931,218259904036963),(932,224307217989731),(933,216060880781411),(934,14295687315),(935,222108194734179),(936,53332153065480),(938,53332018831392),(939,3318109),(942,69218973125751846554542140),(943,62129319952471),(944,3285359),(945,454900949786730537),(946,7382458423),(947,508963389050380329),(953,1139537711398584407),(955,454896551404675113),(956,9445872500154771898583),(960,378340305340129286),(961,1787976885586771972),(962,51682885427219),(963,139102986289297),(965,158880638222340),(966,139102583955577),(969,10201243701),(977,139100570427556),(979,378315564382208004),(982,68916667739741308687400985),(988,16980090932),(989,46733941866501),(990,1153060608197492910),(995,30240126918697),(996,139102583201876),(997,67103316034363518663991304),(1016,860288146155643045),(1031,56631157776466),(1032,6308732987),(1033,1139548160517644476),(1034,855771900198150286),(1035,828762943663120471),(1036,8191174121176740053134),(1037,8389378110),(1038,7969880749585170899077),(1039,563009333223923780),(1040,563012082606972964),(1041,7342659925882862485639),(1042,463909248217432086),(1043,56631157776406),(1044,112713163833498),(1045,17531453764973553806098438),(1047,454892702577008665),(1048,120960977666261),(1049,463901001746030614),(1050,77380144799412321387192480),(1051,59380540940373),(1053,34088551882774),(1054,10268893316),(1055,136901614051368),(1056,37782363340203724858834988),(1057,141304224751712),(1058,141303955292256),(1059,101715093651496),(1060,60480052568134),(1061,62128917176382),(1062,136904298635417),(1063,10805780576),(1064,55531042136100),(1065,968374535333134468),(1066,101708449775640),(1067,101712878960664),(1068,8389509214),(1069,123709488251033),(1070,60479448473622),(1071,950363987329343654),(1072,101716972601368),(1073,8389509182),(1074,118209782145156),(1075,76473708756679523212951740),(1076,3172948079714691497988),(1077,8449626696043126374533),(1078,562979093835259945),(1079,1139548157295566941),(1080,15053106167432971141196),(1081,3320765255823988736044),(1082,7932928714643804070023),(1083,139100570427539),(1084,463918594066292761),(1085,9335174030110769184956),(1086,1139528367697477686),(1087,14363033721),(1088,139102718173394),(1089,14832804046),(1090,9335137995816192155860),(1091,57430765657770606170251351),(1092,10402971780),(1093,1071983718196240553),(1094,139100570443957),(1095,140754199945385),(1096,77380586962747861326274601),(1097,1013427024415604872),(1098,123709488152729),(1099,6510305342),(1101,16980295801),(1102,76473450434700799750308045),(1103,16980353230),(1104,125901665017873),(1105,1004421478589571282),(1106,26391030841369),(1107,9445872508950126370985),(1108,100615582834820),(1109,118761551708366),(1110,8389492796),(1111,8191322747111268884622),(1112,138555311251631),(1113,1121528813467394201),(1114,9445872508951536099516),(1115,68726725288027),(1116,76171182104325590422462597),(1117,1017933926738911410),(1118,53332153090118),(1119,1031427681110368390),(1120,33854018585810625662386222),(1121,1139533859148005463),(1123,3320765255821304053764),(1124,1080990919329956006),(1125,136903762042976),(1126,47832447131655),(1127,1135031365005623451),(1128,801736402190434356),(1130,283758665985802284),(1131,247606143699950350403966803974),(1132,32989040255012),(1133,4612194984565687156772),(1134,103912238432364),(1135,101167352160420),(1136,16980336855),(1137,1139536614974398628),(1138,13826097307),(1139,37782658352987170354176022),(1140,34088551882790),(1141,16980091054),(1142,1139531663682044044),(1143,454917442998018089),(1144,4612140933121606918180),(1145,101167352160406),(1147,990895282853126277),(1148,454892702644117542),(1149,7010591510958058078358),(1150,8389492828),(1151,37782510954677715259981856),(1152,4612104899927212236806),(1153,486444289657053225),(1154,15301517381),(1155,8302007728900337221777),(1156,62128917282848),(1157,140754200223957),(1158,103366643679372),(1159,563003285842878496),(1160,43985163067417),(1161,508960088904769561),(1162,117109934964883),(1163,1139543212379906212),(1164,436896997308817433),(1165,118761551708253),(1166,8302034751048126169248),(1167,14227513369),(1168,1139529467276443854),(1169,55531511914578),(1170,136901614182452),(1171,130300517498972),(1174,1013423728363749521),(1175,136901614297140),(1176,633901471333121522784422715564),(1177,55531042029576),(1178,38487470710809),(1179,109412681809945),(1180,101167217918125),(1182,141303419248764),(1183,8707903660211597377704),(1184,33854018585804027250196524),(1185,13503521121195059273806),(1186,77380144799411771899838671),(1187,1121499673590669476),(1188,68010194893611054185111712),(1189,127005875298344),(1190,972895730300821651),(1191,846777897163497606),(1192,1121520016569286852),(1193,6241755206),(1194,4021822604766240997454),(1195,62128917102600),(1196,563003285440069692),(1197,1031425482020004013),(1198,101167217885348),(1199,136901480063140),(1200,4612194984565687418948),(1201,55531042111558),(1202,12685058222),(1203,56631426146372),(1204,9445872497403912167588),(1205,116561924366501),(1207,15101305038),(1208,1121500773102297238),(1210,1153060608667197628),(1211,1031448573777313925),(1213,22542136057878),(1214,1008925627770929239),(1215,8523413694331284504783),(1216,7674638263316085088398),(1217,8892267487368991350926),(1218,25995041347460474903658502),(1219,127004800630824),(1220,53332622385169),(1221,136903694426164),(1222,125909249327213),(1223,118761685950660),(1224,563017031214735452),(1225,1013428677709856921),(1226,136903493353625),(1227,136903627571353),(1228,136903627563161),(1229,8707894651362471149736),(1230,344403809059726016964636539431648293650600),(1231,136903627808952),(1232,136903493230745),(1233,69823731201487537983512728),(1234,495452589698629654),(1235,8892267488468502978696),(1236,67077793439838),(1237,1153058408905744568),(1238,136905372737720),(1239,127008962560166),(1240,8523409190731657134287),(1243,990910679573176453),(1244,76473450434700800018735264),(1245,55531511914532),(1246,131957435981998),(1247,8449626720234194182304),(1248,4095641104608263618604),(1249,28715308972093318854197292),(1250,15053047623386191741004),(1251,495452588557656105),(1252,508963387439767593),(1253,62129320009815),(1254,62129320009773),(1255,9445746394417134698656),(1256,563017031214735420),(1257,218258762801158),(1258,55531914207237),(1259,563012082606833700),(1260,1121528813467402393),(1261,62126970576913),(1262,62126970707985),(1263,8781474434586324025489),(1264,8523413627252484005913),(1266,8389361724),(1267,60480052191239),(1268,1126004373065261234),(1269,68723168157741),(1271,563005485268787285),(1272,116005389713495),(1273,56630687973398),(1274,127008760733831),(1275,508962287793840164),(1276,5132006769845088456258192042885273),(1277,124806919266468),(1278,75323056635921),(1279,2535581003922877761965156278419502),(1280,1031425481885761669),(1281,60480052568102),(1283,6789226060327880024158),(1284,126457864577158),(1285,563017030140862524),(1286,490925348289396781),(1287,463926290647785513),(1288,72846082459336082153635976),(1289,990895283188793477),(1290,463926292795170823),(1291,56631627538470),(1292,101167217885353),(1293,508963388580618281),(1294,1121500773102297223),(1295,455617247425462296112953745478),(1296,130857387729094),(1297,131951059410985),(1298,1130533264211607716),(1299,1135032458745126981),(1300,1819488887765319724),(1301,62129655119889),(1302,454896551270432809),(1303,14832607357),(1304,4612194980714644938793),(1305,16040017982),(1306,34156213048129349400985616),(1307,2515226783217665855079411892764678),(1308,3136320334185749331972),(1309,62128917086216),(1310,56826302738913760392159300),(1311,68727060734029),(1313,31131979875570177766735876),(1315,33853944789827131569438764),(1316,33853944789827131569438781),(1317,1787959290313760772),(1318,508963389520142377),(1319,1139540462862303411),(1320,1135044011402985688),(1322,37783101318059662709833774),(1323,53330877554705),(1324,8523413684433464918150),(1325,118209446625427),(1326,14429888659),(1327,123709353918617),(1328,3173083187703512612868),(1329,37480722248671019093557292),(1330,27808430148951558582378502),(1331,1139534412930875532),(1332,15089819488502061203481),(1333,16644751572),(1334,34088551653395),(1335,53332421550148),(1336,53332421550112),(1337,67074370428967),(1338,77379554472072916932026528),(1339,9445872497403442348204),(1340,2751774725),(1341,4575211414528975290444),(1342,4575220423377497473100),(1343,1318928),(1344,549493036447866899),(1345,69823804974949733726748809),(1346,26391030824985),(1347,8412706206640183337120),(1348,3691388975),(1349,454910296977645593),(1351,15101255893),(1353,807167736395659412763515887655),(1354,122407281429725955374882841),(1355,1837521980321570894),(1356,62129655570512),(1357,563012082607071317),(1358,563012082607079492),(1359,68727060865084),(1360,633897239723808981262551138464),(1361,279805279438555332391464910852),(1362,274751466596843564),(1363,68727060865116),(1364,247725470450524196),(1365,8187682863),(1366,15302434957),(1367,8412706206641659805856),(1368,6308634671),(1369,11216124851654008078352),(1370,76473450268042321884119180),(1371,1139515171947372722),(1372,1085494518957400239),(1373,59380406648917),(1374,131947905449992),(1375,37480832969667857997201452),(1376,33851952311759398404145168),(1377,3221561349),(1378,999917327058567313),(1379,68725584339012),(1380,56631157776469),(1381,222656809082886),(1382,4132331908230449299472),(1383,59380406231045),(1384,6308716599),(1385,67076719501374),(1386,7382483003),(1387,167681563672652),(1388,463924641380319239),(1389,12819292332),(1390,41376866595266262354723307043678396441),(1391,59380540940324),(1392,2662693),(1393,68726255427661),(1394,2662705),(1395,463924644199129120),(1396,59380540940356),(1398,55531578957860),(1399,563003286044188752),(1400,11732678730510846312494),(1401,1139540462862303419),(1402,56631627382820),(1403,139105066926284),(1404,116004651442244),(1405,1153058408905498777),(1406,67103352950408152362049574),(1407,563009333827903541),(1408,508960090381574231),(1409,1026939476592181380),(1410,1837521980522930254),(1411,136903963369685),(1412,1085494517078286505),(1413,67625804152854),(1414,999917328870326343),(1415,8892371100950639181959),(1416,136903694655657),(1417,101167217918126),(1418,222657614962764),(1419,217709812637772),(1420,463924093772029977),(1421,76171182104325592301797508),(1422,563003286044188704),(1423,563012081197359145),(1424,14967038156),(1425,8523395679381877997718),(1426,138555311235258),(1427,508966138433806377),(1428,6789217039383924580437),(1429,55617265986633110162939972),(1430,8523395679932774531204),(1431,990904630581133457),(1432,8892253977669620867212),(1433,6493974569610130817159),(1434,53331616104480),(1435,216057591832582),(1436,139102516609205),(1437,9335178533711067709628),(1438,2089231806845254059076751080964100),(1439,1824007332947394631),(1440,936845489315389576),(1441,92918531629193),(1442,8892371099299224060073),(1443,123709890928846),(1444,68725986926624),(1445,139103322218702),(1446,1085494519158989007),(1447,990910679572848773),(1448,9445872513900143747292),(1449,1085493418036592804),(1451,130298906689604),(1452,8191327264458147291289),(1453,7969822190145161535621),(1454,69521204589670402033369222),(1455,8486475169637499846790),(1456,972878685320454279),(1458,120960977641668),(1459,828762948898177174),(1460,6789226046583313539159),(1461,1085493419445756077),(1462,1121527164602957921),(1463,129757876101284),(1464,6789122479188201316485),(1465,129757876101316),(1466,120411020517526),(1467,12282159236),(1468,972895731307823254),(1470,139104932995256),(1471,1121527164602982497),(1472,62128715882575),(1473,37480832969667857997201445),(1474,1842020078028251140),(1475,28413077566733106960080900),(1476,136903627808964),(1477,55531914567716),(1478,127001042673703),(1479,8892371100950639321294),(1480,1139537163924217958),(1481,8523368657785120546951),(1482,1126026915805282482),(1483,1076479072627450006),(1485,1139547610023633080),(1486,619039843558363570424115511442),(1487,1013430876733325465),(1488,8302034753247350751377),(1489,8301967182757513920662),(1490,1031427681110368425),(1491,91812912316438),(1492,14966300734),(1493,9194487876),(1494,21442624430087),(1495,64987510864683223969169433),(1496,66498889919009148279898245),(1497,972895731106570390),(1498,1121518367436087446),(1499,120958896668705),(1500,508960090381033489),(1501,118761551708365),(1502,549493036112338997),(1503,1031448024223228109),(1504,999917878962176135),(1505,999917878962151559),(1506,9187514498681872752846),(1507,8855477611154288197767),(1508,1040453574143393927),(1509,136905372737752),(1510,136905372737751),(1511,9187519004481194483847),(1512,1139543212245663908),(1513,3136207726600731697158),(1514,309503447969474758198539116569),(1515,53327991848977),(1516,1040379346839592985),(1517,139102651064473),(1518,1153060607593439420),(1519,123709555384530),(1520,68727060881470),(1521,5111761503278687623641125252153512),(1522,120960776315027),(1523,138554573168781),(1524,127008962543780),(1525,1013431976714764496),(1526,1135039063399170237),(1527,999919528296767623),(1528,77682819084263437972709545),(1529,8892253978219376681096),(1530,1139533865389334624),(1531,11953940565911451246596),(1532,824256600089084054),(1533,136903694672025),(1535,8855477612801408032937),(1536,1013430327178879126),(1537,136903627546777),(1538,120411020501202),(1539,8523224525002509721750),(1540,68010194893611054184792209),(1542,30829748465705265861550086),(1544,1040453574210543748),(1545,423386197419933718),(1546,131957436039345),(1547,114903663058969),(1548,999919526551429270),(1549,8892371076208741654664),(1550,623994323798635247736668389544),(1551,3320765255824324354092),(1552,140754200305877),(1553,76473745654667421699965096),(1554,1031445275377049733),(1556,15436669071),(1557,224855832567814),(1558,423386197889835033),(1559,8191327264454791602311),(1560,2535603286540910613948541442342918),(1561,118757524570247),(1562,563017029805056045),(1563,43985028718597),(1564,563000534513369133),(1565,508929300431577105),(1566,633898146602645636570416545966),(1567,14832083004),(1568,283760315320401964),(1569,309517956776577237111638843447),(1570,1139534415213011097),(1571,116010826244260),(1572,8449563661043385147557),(1573,1139536614974202029),(1574,591805162583355191540070023328),(1575,27204004159657838140555282),(1576,563012082741289047),(1577,68726859505751),(1578,8892398122548000759940),(1580,62129789829217),(1581,2535581002109120070639040177037353),(1582,69823915677937673894011027),(1583,136903694672041),(1584,999917328870719671),(1585,53332488675408),(1586,75263897376242568776720536),(1588,218254735982601),(1589,118478493705750165850341382),(1590,1121518367436087494),(1591,67076719501380),(1592,30225285519868054475153412),(1593,7674566194725924208775),(1594,12027736550504988786756),(1595,6510313551),(1596,571997517085974360764611608708),(1597,8523368657784918974599),(1598,968375087236694163),(1599,139103322169557),(1600,1031446924644491461),(1601,140754468642997),(1602,123709488038041),(1603,14429642806),(1604,77380587588826833874288800),(1605,1040450275608535175),(1606,8892371075658784489622),(1607,486444289657118765),(1608,463893304023654407),(1609,140754199961769),(1610,423386199433338905),(1611,1297059234885861385),(1612,140754200305817),(1613,140754468692149),(1615,3800452665382661316630),(1616,14228693133),(1617,56630687506451),(1618,8523346130439054360710),(1619,33539064520742),(1620,60480052543575),(1621,623994323872435739229643260072),(1622,69823804974949733726748806),(1623,8117526710835718258758),(1624,136903694672053),(1625,8781690615065086386311),(1626,139102651064516),(1627,1153054011597119655),(1628,27203967239144243122667545),(1629,30239120080915),(1630,53330877685777),(1631,563017029335531597),(1632,234200375970807812),(1633,140754198904856),(1634,29319956349332572229263364),(1635,53332622827552),(1636,9445818456959444689056),(1637,53332421533776),(1638,62127776063527),(1639,307043285955912527111399260236),(1640,1040455223477985427),(1641,7382720599),(1642,3505273228957730586668),(1643,123709689569425),(1644,8781690615065556074646),(1645,124809335447748),(1646,53332622811168),(1647,139104932995288),(1648,37782474056703562949967932),(1649,72241841135667322746634374),(1651,30829305680793252013326340),(1653,1071983720276615337),(1654,563017030140936269),(1656,62129789739056),(1657,436895898266837017),(1658,495452587550883862),(1659,56628540252207),(1660,999917878961954963),(1661,828759099802173573),(1662,1153060608667254963),(1663,309519165997576291463540981806),(1664,8302034751048126169233),(1665,824258249356419222),(1666,999917329071923353),(1667,3542193746401240399948),(1668,67103352950438941372235908),(1669,67077793480783),(1670,819717261501325353),(1671,5839142991),(1672,41210753663090956627257500137589833881),(1673,8191178622027588354190),(1674,1040455773166313607),(1675,234200376306352132),(1676,1085494519158710445),(1677,32989308706842),(1678,614083548195233385059802333329),(1679,8744770122914773704864),(1680,28412966872745219692101636),(1681,4612194980716322660393),(1682,1071983720074371111),(1683,391847256133115929),(1684,68725987008574),(1685,117661570228361),(1686,454892702644117512),(1687,130857387704455),(1688,1013428677710028933),(1689,463904850171043881),(1690,463901001410486280),(1691,14905532195049400811564),(1692,463926292795285545),(1693,100617461989529),(1694,423386197419933721),(1695,33551491960482140067782681),(1696,1040432130377392215),(1697,463901001746030617),(1698,563012083211083824),(1699,37782510954695309593600053),(1700,37783027504065619404734508),(1701,5111761501162993580262940938141828),(1702,41875732759213676717431837037306429608),(1703,9445746397715535364256),(1704,72544072590566581993840808),(1706,5111761502976456155222270492983464),(1707,8191250689517230866567),(1708,3320765255823653019654),(1709,55531914371117),(1712,179771359150084),(1713,463926292661051433),(1715,68726725238869),(1719,60480052510807),(1720,62128917282903),(1721,279801652587444636142385905670),(1723,255033179546553315131432206361),(1725,68723436593188),(1726,14647174208971610841094),(1727,67077122302031),(1728,309515537338333352333466976260),(1729,68726255476821),(1730,6912958551),(1732,72241841135667322746634373),(1733,1819484489450373164),(1734,53331481591816),(1735,454917444944371744),(1736,222657547345936),(1737,3542180229004751282192),(1738,563017030879060045),(1739,62127776325680),(1740,123314603001751481291939888),(1741,43985028849689),(1743,62128917299292),(1744,283753167957860360),(1746,4538304408985067175980),(1747,68726725271643),(1748,68726724976693),(1749,309517654139239919536151314476),(1750,855784546662424726),(1751,27203708975711765798461486),(1753,68727060881502),(1754,309519165997544756920166375479),(1755,62129789599789),(1757,30829748429675369062522886),(1758,563017031214809165),(1759,1040432131183337622),(1760,8522819148252306530326),(1762,121503618965591),(1763,67627347927078),(1765,558479892791279660),(1766,463922444504588329),(1769,56630687752199),(1770,56631426015279),(1771,508950742452011053),(1772,6936804533558808641621),(1774,626466879220458553219195666567),(1775,508960088904769543),(1778,26391030841351),(1779,123616465476733266517180420),(1780,508967235126427693),(1781,441403896880578610),(1782,68725315878991),(1783,8389255239),(1784,68725651497020),(1785,68725584339004),(1786,391858250309730311),(1789,7969714099905612619909),(1791,68173345226776),(1795,62129655373895),(1798,1837520330114523198),(1799,490917101146767368),(1800,1040432681274671254),(1802,1783494178157273166),(1803,7305658333200229924999),(1804,16980353120),(1806,37480722248671019093499948),(1808,689131017068421252),(1809,4169419075903608242180),(1811,15089684372816524361732),(1812,139104932864213),(1814,13356277768),(1822,62127776047141),(1823,69822255308813957537128470),(1826,8523413666835372630078),(1827,1040384846075453465),(1828,1139547610023395412),(1830,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x814129803d1819 0x107403683af05da 0x2c3eb4207832e 0xce419d820685cb) (w 0x81e3ed85871462 0x46c15a80530fbd 0x6c417282070fa6 0x24e04987d2840f)) (q (w 0x314172c9950f2d 0x1f4a062c2070fa2 0x348c103c7df011e 0x1f6c0d880c50fae) (w 0xd8c4eb40c58016 0x25406287a88363 0x2540f587b6812b 0x169c46d40958f7e))) (q (q (w 0x25403b87d4818b 0x25648f879680ef 0x19ac3db8c211166 0x1efc03b87d50d2a) (w 0xca62f3847a83d7 0xb9a1cfcc930f7d 0x49e3df81eb024e 0x18e4173c49b0129)) (q (w 0x19ac3db863b0606 0x19ac17043b98f7e 0x1f7c3df863b0606 0x2eb415242e18772) (w 0x18e417387d2854b 0x19ac3db863b0606 0x2e1437543b98f7e 0x7bc3bf800f0022)))) (q (q (q (w 0x145c2c38d410db2 0xf2e3a6875103df 0x19142f887d100da 0xb841dc8cc301b2) (w 0x7ac3df866b0f6e 0xe7c3d442e180ee 0x1d340f742e185c2 0x17941cb85a083df)) (q (w 0x25431b88aa873f 0x1efc17e87b70236 0x148c3e943b985c2 0x1f7c316844d16da) (w 0x1edc04a81eb0d1e 0x1dc17087bf05fa 0x49c1cf43ff8236 0xee41f081ef0fa6))) (q (q (w 0x18dc3db809507fe 0x19143df85f105fa 0x1dc170868f0fbe 0x1f4a093c1eb0236) (w 0x1efc2f8899f0796 0x7ac34787df0c8a 0x49c03b82e100da 0xd44be863e83df)) (q (w 0x49c0f780950f6e 0x46c0f585310016 0x267c0ac87d2824f 0x49c3d4830103d6) (w 0x14c463241598f7e 0x3a0f7c7bf03d6 0x2db4191860919f6 0x31f417081eb00ee))))) (q (q (q (q (w 0x33ea17ec7bf0602 0x121c007888b0c12 0x18bc62f8c0710ea 0x5640f78c7d05fa) (w 0x49c3d489870602 0x46c03b82e10f7e 0x27bc4cc87d2824f 0x5b43cb89950fa2)) (q (w 0x2c3eb87df024e 0xb8434787bf03d6 0x20a4624400b80ee 0x25942be857f0196) (w 0x2dac2f386030456 0x2f2c0da40778ace 0x2c16784ab1a9a 0xed46ee41278ace))) (q (q (w 0x159c4de85ed14b2 0x6d6348863882b3 0x17345f880230c15 0x7ae2b3888f0cd2) (w 0x38820f7c2ab0595 0x151a170c1351bf6 0x169c4b042fd8a22 0xeec44189b68647)) (q (w 0x159c45c8668873f 0xf2e26d853a8773 0x176c1ffc1291b55 0x136c2718c530bba) (w 0x145c322841d0a76 0x26843cb44078b4e 0x83c00544658fa2 0x2fc185447b88ca)))) (q (q (q (w 0xc2e23287d50f2e 0xc2a248c71d0fbd 0x2612185c7d308f6 0xc2c103447b8072) (w 0x11ec16c430b88ca 0x1e5a232c29b05b6 0x18d442b830b132e 0x169c57f430b83ea)) (q (w 0x131e083800e88f7 0xb3c02885491541 0x18e431d85670016 0x13c6421863880a3) (w 0x297a279c7d50956 0x262a0d8c1970362 0x17dc6a845018956 0x159c327883d1a96))) (q (q (w 0x2c16781b10fae 0x1ea415a81810956 0x140427e86950fb6 0x49e42681268a47) (w 0x1e245ad883d026d 0x241469189dd0cca 0x148c3e881270fae 0x1ea464c86950fb6)) (q (w 0x2dca093c1810956 0x348c68f87d706f6 0x2f2c3e883bb0fb6 0x11341ce8397001e) (w 0x225466885270cca 0x49c642885b0dae 0x12ac0c084f30fbe 0xc2c1aa87a90faa)))))) (q (q (q (q (q (w 0x131c59641278f2e 0x1ea469187d0898f 0x1f5418587a90362 0x2f2c3ed41b18f2e) (w 0x1e5c3ea84ab0362 0x2fa40c382428363 0x266c60e83d707b6 0xb3c22c8d4d044a)) (q (w 0x159c00582b50cae 0x23a21edc4ab1796 0x352c11280b10382 0x2f2c1ed87d10c9e) (w 0x49c00581b10fae 0xc2c15a86570956 0x12ac4c587970faa 0x18e2058c7970faa))) (q (q (w 0x1f5425580b1108a 0x2c1c04940b18f2e 0x40c24940938616 0x8c00f83de824f) (w 0x4d433a80830776 0x12545d88dfb072e 0x14b4137401f898e 0x14c40bc801f0912)) (q (w 0x1f4c22984550c5a 0x2c408187df011e 0x24c3e8808f0fa6 0x258a00fc7df0c72) (w 0x107408184930706 0x1f4404787d30fae 0x2c4049801f0fbe 0x49a00fc7df0fb6)))) (q (q (q (w 0x1f4c1cb8461087e 0x227c3e8808f120a 0x1f7c00f84d70a12 0x8a42f5899c803f) (w 0xb3c5ed8159044a 0x30ca041c5670016 0x20c671809393ea 0x159c185800b059e)) (q (w 0x12343ef80b116fe 0x195c528401f803e 0x7e058801f0a62 0xaf4041c33b0b45) (w 0x131c07e8b2c824f 0x23c10787de82b3 0x1f4c1edc7d10363 0x2c00f84a30952))) (q (q (w 0x300c248401f8162 0x61412143df8c1e 0x15fc1ea83df1846 0x2e3c2de84c90fa2) (w 0x2c4185800b0ace 0x90e00f83b7076a 0x337c3ef84e11375 0x1f7a244c1970946)) (q (w 0x12243e9808f13de 0xc2c00f87a90162 0x2f94639800e8913 0x12a40c285070116) (w 0x7c21884890fa2 0x1f42248c2430fae 0x26543ef87d313de 0x1edc332860f1806))))) (q (q (q (q (w 0x32b2249c01f0162 0x12a42368b890c5a 0x12443e8800906f2 0x90c3eb84930912) (w 0xed4185800b059e 0x3c31680928487 0x141c5f2846b073e 0x24e1db83b50952)) (q (w 0x90c3c489051979 0x15a405880930fa2 0x14ea244c30b0f52 0x128c60884918a1e) (w 0x1f7c270820f0fa6 0xdec49f841f10f6 0x12243eb85bd0992 0xedc1da800b056a))) (q (q (w 0x24c3e882430f12 0x83e058830b003e 0x1f4410783df0f6d 0x7c058800b0126) (w 0x83e0d8800a8127 0x145c66f881b0fbd 0x1f4c10787d10952 0x2e52121c01f0162)) (q (w 0x133422782270566 0x180c1dd800d1336 0x159c5bf85e519c6 0x2c4185800b059e) (w 0x338c5418c32844f 0x2c1678b6d0bca 0x23ba159c0b10616 0x15841efc46d06c6)))) (q (q (q (w 0x89c3eb82b30c5a 0x12342cb830b0f52 0x1f444ca84a90cca 0x2c404987d3041e) (w 0xf7c3eb4227803e 0xace31685610ace 0x338c1dd80ff1831 0x89c1598b6d0bca)) (q (w 0x2654332824306aa 0xb3c10787d10952 0xc2c3d480b10016 0x3fe3e98093003e) (w 0xeea107cb21091d 0x83c1cb82278dae 0x3fc25180930c5a 0x2db42f28226841f))) (q (q (w 0x7c04980ff041e 0x14b4636401f8162 0x7c3cb4093872e 0x2c62278c04803f) (w 0x169c2b684d30189 0x3fe3368be8818b 0x2da107ca7d0a7d 0x89e60a85ed04ea)) (q (w 0x1eb2121c9350f5d 0xd8c1be82431232 0x3c235844d08e2 0x2c4400f800b0706) (w 0x3294235427597ca 0x9d4588800b059e 0x1f5472387ac84eb 0x2c4400f800b0567))))))) (q (q (q (q (q (q (w 0x2c3a185c2751916 0x75a1efc5e5052e 0x1a6c1a3867d0c62 0xf7c238824b0456) (w 0x11ac3148631089e 0x159c51089af03da 0x75e13a86390616 0x1eb20f6c29708e1)) (q (w 0x7b41b1824302be 0x9d41ce839b089e 0x2c4421f81d70706 0x11ac238801f0016) (w 0xe6c418829682bf 0x11c45f285670996 0x2f1c1fd8bea83af 0x132c0eb826f1442))) (q (q (w 0x57c5e58be50ace 0x7c49b826e83af 0x18b41b18381076a 0x75c5e58b0308e2) (w 0x75e004815f1622 0x1eda0f6c39d0b41 0xfec2cd41d783ae 0x60c0df424387ee)) (q (w 0x1ea43ed89dd0f12 0x34c41b183bb0486 0x11ac316844f08e2 0x2f2c5f281d7001e) (w 0x57e3db815f1622 0x166411582c105d1 0x159c2f3860316de 0x391c01a41bf9a32)))) (q (q (q (w 0x2c588801f0f52 0x2e520ebc4fd0faa 0x8a41558451164a 0x17946978727001e) (w 0xb3c3d78add0776 0x90e2b3801f0016 0x90c5bf85e5037d 0x2c4431c863f03ae)) (q (w 0x13d42838a5109fa 0x1edc0af84fd0a12 0x1ed454d87b282bf 0x11cc01a87ab0f62) (w 0x75e01a87a8837f 0x11cc3db82438faa 0x1a9470a892284eb 0x3441d68385071a))) (q (q (w 0x1104036836b01ae 0x10bc5d042e98fae 0x1f6c4ed87888617 0x362458d4347803e) (w 0x1f4a1cdc56717c6 0x57c52883b58292 0xfee0af87d087ef 0x115c5f482c11729)) (q (w 0xeb400686b106c6 0xe6c1c18ce3076e 0xba42b38cab17c6 0x1f7c31f800b059e) (w 0x1ea403683f7036a 0x7c3db8b1102be 0x2fa20dac7d307f6 0x1c9a174c1b706f6))))) (q (q (q (q (w 0x11545ca88b10d62 0xba40078d090556 0x2c16781571802 0xfde2b38bcf1622) (w 0x1ac432a82290e4d 0x2c6c15583b7172a 0xb3c6558567001e 0xedc6aa42298016)) (q (w 0x8a40db82e90afe 0x55c5e783f70916 0xb3c2b3869b1956 0x8a631c8b110016) (w 0x23940a780870871 0x554161802a87ef 0xc2c1e683d30102 0x25bc0be855707ee))) (q (q (w 0x2c16781570a4e 0x18fc588801f0236 0x1f546688113001e 0x7c5888229037e) (w 0xae3db815f036a 0x30041a3814d0775 0x1f543e8890502ae 0x7c00582cf037e)) (q (w 0x57c0158b110452 0x7a015c1b50f6e 0x1a440da8b1104ea 0x20601587b70c72) (w 0x68c1dd8673044d 0x1345cb414d8ace 0x4fc52d404d872e 0xe74471800f0582)))) (q (q (q (w 0x134197826f0776 0x159c3ea8b7f11c2 0x6d401586910102 0x2c167863f0c72) (w 0x1eda015c7b71622 0xfbc195404d8566 0x13423982428103 0xac588801f1796)) (q (w 0x3042026c00b0f6e 0x2dfc3018b6f036e 0x2f2c3ea850f0c72 0x1f7c5db8b1c82af) (w 0xdfc1ea8ca10fa2 0x2dcc5b781b70586 0x55c0b48b7f0c06 0x55e31c863f19be))) (q (q (w 0x55c31c807716fd 0xac0af87b7009a 0xae0158bcb0faa 0x32c4b7817d02a1) (w 0x34642f285e70456 0xac00f811b095e 0x142026c7b70ace 0x159c00582cf0aa2)) (q (w 0x31545f440518d2a 0x13400482c30afe 0x26b4183805119c6 0x159c3db800b059e) (w 0xac00f811b095e 0x1462b380fe809b 0xb045ca86b11955 0xe6c1db845700a2)))))) (q (q (q (q (q (w 0x159c1838ce3001a 0x19fa028c00b059e 0x238c2e384ff0586 0x19ec2f58af680ef) (w 0x19c45ce40cb94ee 0xb0416180cb09de 0x1dc1bf8be916e6 0x3400480511896)) (q (w 0x159c00582cf19c6 0xed45f14009860e 0x46c25786370012 0xb3c183802b003e) (w 0x2f8a004c7b70016 0x15141dc8cab0802 0x2431d86910aa6 0x2c16784af009a))) (q (q (w 0xac3db801f0236 0xaa004c02b1196 0x2404491400d9196 0x1361c683850882) (w 0x1463db80bf111d 0x1ea4036804d0759 0x1f4c00f890500a2 0x3400487d7040e)) (q (w 0x10641d940098fa2 0x1f5424f87d2801b 0x2d1419282c8809b 0x159c68c8ba5035a) (w 0x1de4b287b680a3 0x2205fc6371905 0x2a004c02b048e 0x7c00480cb9c8e)))) (q (q (q (w 0x2fe05f8b3881ff 0x89434d80510651 0x2fc183888f1432 0x7c08d8473095e) (w 0x1edc01580090a62 0xaa4199833480a3 0xf7c4b2822b089e 0x34645bf8ce30bce)) (q (w 0xb3c24d87ad0ace 0xac3db801f0016 0xccc41441578012 0x2d341dd8b0f12ca) (w 0x346411582a91176 0x12bc5bf85e70f6e 0x14c4015801f0236 0x27a20afc5670012))) (q (q (w 0xaa44b2815f0c52 0x346411580ff02ae 0x245bf85e70f6e 0x3c19980cc82bf) (w 0x57c52c8483090e 0x8ac15488bb05d2 0x34642b3800b059e 0x55c2578b4d0f6e)) (q (w 0xac00f811b01fe 0x245bf85e70a62 0x7c00487b703ae 0x174c67840cd81fe) (w 0x31320abc00916fe 0x29fc3c4814d1346 0x2dfc47081570506 0x1ea43ed80350ace))))) (q (q (q (q (w 0x1edc08d80bf095e 0xb3c00f85310056 0x2c520a6c0090016 0x1d942fd87010b5a) (w 0x174c13e828110b2 0xd420e8b7f02ae 0x1edc3d487df0fb6 0x534004800b003e)) (q (w 0x33607f80cd029b 0xe7413b809d00fd 0xa2c2f38c1b056e 0x1f4c50c81e11612) (w 0xc1c07f801f0236 0x7b203fc0cd0f6e 0x1a6a0abc00f03ce 0x14c43db82cd069e))) (q (q (w 0x21dc007415f8012 0x864695869b073a 0x9a42f58cfb0b3e 0x34520b4ca1903c2) (w 0xd3c4a782c70c5e 0x57c0c688210fbe 0x3343db888f060e 0x126c3e8807f0fb6)) (q (w 0x1f5c01580ff0fa6 0x159c0b48b7e81ff 0x223c18380090a62 0x3fc03f80cd0f6e) (w 0x1ee441087de80ff 0x18bc0af82c7031a 0x1f5c3e8888f060e 0x1edc015849b03d6)))) (q (q (q (w 0x3363ed80510fa6 0x14c4066816916d9 0x1edc44783070012 0x9cc15b8156819b) (w 0x33452e8a1903c2 0x144183807f0fa6 0x11cc0eb40518f6e 0xac3db811b095e)) (q (w 0x7c02880090a62 0x1eb469487de819b 0x2dfc066849b017e 0xd54004802b0f6e) (w 0x3fe00f805100fe 0x1f7c20e85a70bf5 0x33405f87db0fae 0x1edc2e980090056))) (q (q (w 0xb7c076814c8057 0xac2b388c90382 0x1fc1aa80ff04e6 0xae005801f00a2) (w 0x1f7c5bf86451465 0x1edc3d4860f006a 0xac00f83550012 0x30b2015c07f00a2)) (q (w 0x1fc1aa802b0a2e 0x26004801f0016 0x14ea015c5db14a9 0xb8c3e940358a32) (w 0x46c00482b500a6 0x2406c87d1003e 0x9444644051803e 0x14e2c381c11b76)))))))) (q (q (q (q (q (q (q (w 0x1fe14d812705b9 0x22aa05fc4f90775 0x24e226849b0126 0x33600480d9003d) (w 0x1f4c06680930fa1 0xbb406780828127 0x31aa066c0d51462 0x49402d80ff966e)) (q (w 0x334093c0ed0536 0x2c00f80930b0e 0x32c00f40cd8012 0xb407f40cb8126) (w 0x161c16e81c10132 0x3b423980090536 0x159c005801f0126 0x1bfa066c0cd0fae))) (q (q (w 0xb740e180ff8ca2 0x3320a6c29b01da 0x7c04980ed12f6 0x1c4425640cd8016) (w 0xb6016809882af 0x9cc0b5850f13c1 0x167404c804f0096 0xa6c5d389af1192)) (q (w 0x2400580ed08e6 0x1f5c2b3801f0126 0x12e066816f0be2 0x26604984070011) (w 0x14a066ca9f0095 0x24c23981c1005a 0x33419d833905ba 0x2c07680090536)))) (q (q (q (w 0xb600f80930be2 0x12c54e836312a1 0x1f4401685610c5a 0x1f5400f800901b2) (w 0xbb2016c04b0132 0x12c0168a3117aa 0x24005801f0536 0x1982005c0510fbe)) (q (w 0x22016c33b141a 0x1a54610801f123e 0xa6c436814c8013 0xa6c43680fe803f) (w 0x32c00487d48097 0x2f92004c00b0fb6 0xa5c234400b89fa 0x169c2d6860680a3))) (q (q (w 0x24e282849480a7 0x1eda04cc49d026d 0x7545e940cb858e 0x21843db40cd83a2) (w 0xd61f2803481ff 0x27fa0a6cd07154d 0x1d946de851d06b2 0x1914669885910c6)) (q (w 0x177455885fe82bf 0x2cc0238a0882d3 0x2ce61480891302 0xda45058a4911f9) (w 0x1464289864509c2 0x1c543ba86d88347 0xeea0dac40d0a66 0x21c37d83790e52))))) (q (q (q (q (w 0x2a020dfc17b1106 0x10b444e41d18c92 0x7ae4b887b683af 0x1eda0f6c0971031) (w 0x188c01642278556 0x177455585fe8453 0xa7454f88d68487 0x9a632281290672)) (q (w 0xec2139c41d163d 0x1eda13ac3c5082e 0x6943db42778696 0xaae16287b6834b) (w 0x1eda159c2c90f6d 0xb343db42b78596 0x6ae0d587b68583 0x1eda162c2f90f6d))) (q (q (w 0xa9c3db42c785f6 0xaa615487b6854f 0x1eda164c3450f6d 0x6cc3db41ad835a) (w 0x6de0db87b68367 0xc3a165c2b50625 0xad40dc42cd856a 0xb8e15a83528373)) (q (w 0x1eda161c2c30f6d 0x22343db42e9928e 0xbee4af87b685f3 0x1eda064c2b50191) (w 0x24e43db43078cd6 0xc3e47987b68617 0x1eda135c26b0f6d 0x29743db431393f6)))) (q (q (q (w 0xca651e87b6864b 0x1eda197c9690f6d 0x28743db43339626 0xd164ad87b6866b) (w 0x1eda1a3ca010f6d 0x199c3db434b91be 0xd4e64d87b6869f 0x1eda1bccd030f6d)) (q (w 0x36b43db439b9652 0x9e615a8278876f 0x1eda1dcc6f70f6d 0x1e8c3db43cd92ba) (w 0x48609087b687a7 0x1dca1eac6770f6d 0x300c3db43df856a 0x92e12587b687ef))) (q (q (w 0x1eda1a6c34d0f6d 0x31c3db43fb917e 0x99613287b6818f 0x1eda200ca670f6d) (w 0x311c3db440796ce 0x10be69d87b6885b 0x344221cccb10f6d 0x133c3db444f856a)) (q (w 0xad615a8d1c88af 0x1eda0f7c1ef0f6d 0x37643db44699a32 0x121e59587b68907) (w 0x1f920e9c1d30f6d 0x206a244c7e70012 0x20632286890102 0x122e1f28def075d)))))) (q (q (q (q (q (w 0xeba07ac6cd01e9 0x20aa246c2031a4a 0x2aac6d7449386ae 0x342c2fe8da7062a) (w 0x36f442c8863115a 0x23c3f6449f8c8a 0xb2415b44898912 0x113402844ad8552)) (q (w 0xc4c2c040518932 0x132e2538992898f 0x1202266c17d1991 0x1a14267cc131b82) (w 0x57a269c0ed17b2 0x188416c415f98a6 0x13ce60f886289df 0xcec0ff82331159))) (q (q (w 0x33743a24233831e 0x13d606a811d0d4a 0x1f3a27cc4730f91 0x1fa43fe87f30d8e) (w 0x1f4436387c889ff 0x141627f87d50f7e 0x141427cc4f90fbd 0x148e04787de8a0b)) (q (w 0x156c3c4892d1695 0x1f6c2ff840b0842 0x1aec156820a8a87 0x454377420b8522) (w 0x229a156c3b50a4e 0x1efc17b8987187a 0x2d2a2a2c5c303ea 0x18c467e84970806)))) (q (q (q (w 0x82c15685c30a8a 0x454293816b0a86 0x1e4a105c7bf076a 0x24b45a585570942) (w 0x17fc20584210f12 0x149c105893d0fb6 0xed408a83b70faa 0x5f43df84590fbe)) (q (w 0x27e407d420b8faa 0x1e240c088950942 0x80c036806b0f2e 0x1f54293820b0f52) (w 0x1efc22c87df076a 0x95412c82610a0a 0x3ee1aa825106b2 0x11aa105cc170aad))) (q (q (w 0x113424c89b1168e 0xf42fc88a484ab 0x103c2b0873f0ae6 0x2414545893304de) (w 0x1b43ed85870fae 0x364063426f8f52 0x1f44239826f055b 0xab43eb426f84aa)) (q (w 0x1b413783831266 0x9be12a87d10f52 0x2ffc60a886b18f1 0xab60f2856719d6) (w 0x6ac108823f0195 0xb1408788651686 0x36415381210772 0xab448289db0f12))))) (q (q (q (q (w 0x9543e8826f03ca 0x1ee406541218fb6 0x4920f2c2a7058a 0x7943d4806d03a6) (w 0x135c0ec41d3818e 0x1f6c3ef8697154e 0x1cfc01d81d283b3 0x11cc0f287a9126a)) (q (w 0x1f4406389050b0e 0x1e2421481d904aa 0x31c3eb890513b6 0x1f6c12a87d10a4e) (w 0x36409083e10012 0x113a090c2550fa2 0x74e25080090a4e 0x26ea0ecc1cb09dd))) (q (q (w 0x63c70741e5832e 0xdac47889ba8423 0x9be1e485b4847f 0x33fa156cb1511fd) (w 0x114458143b78486 0x97413088e88773 0x113e13e85ff0807 0x9ba228c2271229)) (q (w 0x87c6bd8da9032e 0x13be13e85d884df 0x1b12027c04f1045 0x3b469e8919193e) (w 0x150e06a85058a2e 0x1ad22a2cced0d15 0x145c42e405980b2 0x11f4076835a8a8f)))) (q (q (q (w 0x23044e284470e56 0x152601986ae88fb 0x225a2a5c1b3056d 0x291c3548b1508ea) (w 0x16d463b87690ede 0x42418744758cba 0x143c3e5454d858e 0x6cc17445519312)) (q (w 0x24bc13587b90456 0xc5411c84748367 0x282c27088fd19da 0x37c2135c6451036) (w 0x22b42d788731082 0x154e20e8aee88eb 0x23ac6df869d19f9 0x2d622aac00910ce))) (q (q (w 0x41c099455b8942 0x364232407180e2 0x90c6668dc68abf 0x10541d445978baa) (w 0x34dc660459986ca 0x111400981230d56 0x105465f87550762 0xe3c11c8a4706ca)) (q (w 0x138450581a311fa 0x167e32285130a32 0x371a2d1c03b08c5 0x125a129caab04a6) (w 0x2a9222ac455021e 0x3a418b82df039e 0x23a401c883a839f 0xcc06d8d608b6b))))))) (q (q (q (q (q (q (w 0x166451d8c75088a 0x173620e83650376 0x190c30c8b570cf9 0x17ae11c8c8e8bb3) (w 0x15dc55f861918dd 0x6d463a45778af2 0x20dc2b987390c32 0x6d626f8abf0e2a)) (q (w 0xe242db89d30ed9 0x103430c83a90ae6 0x6d626f81b518de 0x16de1d883e31265) (w 0x17b66f783e50751 0x24ca2f7c5210775 0x1f22018c031007a 0x22a422b45f7811e))) (q (q (w 0x125a22bc42f169e 0x23a2096c48f025a 0x1432247c35914e6 0xfb2212c745084a) (w 0xfb61f285df0a3a 0x7a608b81e917f1 0x198a286c3691629 0x4c2a445f99236)) (q (w 0x33022a4c3b10752 0xec41d480130066 0x39407482be8067 0xd644f58a288bfb) (w 0x1f0400087c28c07 0xeec1bd8b528c13 0x182e01d8a6086f7 0x1ea2307c68f06dd)))) (q (q (q (w 0x21bc2bc421b8436 0x6b60d687a88c2b 0x110a30bc2270565 0x18ac0654035806a) (w 0x4ec010800e8887 0xf94657462196c2 0x1d43d4462b8a3a 0x3f607e813680eb)) (q (w 0x35ca10bc2170f51 0x118c2078bf708ee 0xafc041844f0e5e 0x3c40ca819702c2) (w 0xce422384490536 0x9d459f83ac889f 0x37c38080650036 0x1afc19c844f1552))) (q (q (w 0x3c430d8449088e 0x1d02227c29b10da 0xe1420b86250c8e 0xeb41d889d70e92) (w 0x19453c801b0396 0x26446d3815c88ef 0x191431287490b4e 0x1e1423f89f307d2)) (q (w 0xfcc23b86a507e2 0x2aa46bd86ff0e02 0x57614d886d01e2 0x2b521f4c5b11205) (w 0xfbc4a04477862a 0x3ee07d837288ff 0x1e9a319c5ad1531 0x2d231bc5b50032))))) (q (q (q (q (w 0xd8c56340b58116 0xe161c2862a8c87 0x18ae3e1809110f9 0x762323ca250cf9) (w 0x14b45e141d98706 0x12265c884888c9f 0x2dc2328c0091789 0x179c6594655830a)) (q (w 0x19762f087128cb7 0x94a28ac515198d 0x1774015425384ae 0x95e0c282e08057) (w 0x5821c8c39107d9 0x158c3604161832a 0xa3e14787a887db 0x1ea2148c2910f51))) (q (q (w 0x6943d441a7834e 0xc0618087a8834b 0x1ea214ac2950f51 0xa243d4428b8516) (w 0x1f603e87a88513 0x1ea203dc07b0f51 0x1cc3d4407980f2 0x6ae0d587a880e7)) (q (w 0x1ea217fc2ff0f51 0x7743d442c5858a 0x77e0ef87a883bb 0x1ea20f0c1e10f51) (w 0x6a43d441e783ce 0x6be0d787a88353 0x1ea20f1c1e30f51 0x84c3d44661924a)))) (q (q (q (w 0x86610c87a88427 0x7c210ac2150f51 0x7d40f941f183ea 0x6f60fa81bc83e7) (w 0xc420dcc1f50371 0x7d4165431183ea 0x7d60fa82cc8597 0x22b20afc00102bd)) (q (w 0x1602166c33b0422 0x20fc31f4667835a 0x37d406f46698946 0x1d8c311829f0036) (w 0xa7e08d8197145a 0x19ae15382c70195 0x13844dd82bb12b1 0x20fc4ec466d86d6))) (q (q (w 0x35ec01c8d808ce3 0x65c176882f1a5a 0x474473403980da 0x19d634a89aa8ce7) (w 0x19de6c289d5118d 0x33b456883eb08f9 0x34a42e88c531232 0x17da1f5c6450a2e)) (q (w 0x624508447d88e6 0x35467345f7852a 0x85233fc03d0716 0x1ec258468b9296) (w 0x78c00744b185fe 0x1ac600487d88d23 0x1aee148828b0455 0x181a35fc7350b29)))))) (q (q (q (q (q (w 0x1abc3a28735081e 0x181e031805b18d2 0x10605d8041016d 0x1f42012c0250371) (w 0x15a43a340b78002 0x9c21f83810c4a 0x55423586ff07b2 0x1222013c3370672)) (q (w 0xe0623983df0122 0xbcc1aa862f1c89 0x252c71f80e305ea 0xf7e03a800e87b3) (w 0x11345bc8bb30609 0x12260848136860b 0xc12360c2550fb1 0x2d745bc43058212))) (q (q (w 0x159c0d789768d8b 0x1b361be898e835f 0xf0428781c115f9 0x5aa1e0c5d5140e) (w 0xcc237bc4951852 0xf2466a471386fa 0x2d621880b48e3b 0x2de2218c44d0d89)) (q (w 0x11345af8047808e 0x8c4c746c58012 0x10e02180468e4f 0xaca023c94b0961) (w 0x211c21e8227035a 0xbcc3f88218844f 0xa4410d443d85ea 0xd2e0d6834a8963)))) (q (q (q (w 0x9f46a2825d11f1 0x576227815c84bb 0x2cca227c3c90d59 0x10f410b46ad80e6) (w 0x1cae6518c68842f 0x212442c8dd51385 0x19142b189c10d12 0x16cc0ce85748e7f)) (q (w 0x1bd628b86f48aeb 0x20dc57a89671705 0x69410d476b8ac6 0x1160ef80450456) (w 0x1db614b85070df5 0x1dce0cb88511121 0x2512359c1e10d65 0x22d45e8477b8a4a))) (q (q (w 0x6e23d1c1ad0f72 0x31c13241b98052 0x11410947a78b76 0x84e06a8b86808b) (w 0x2dba3d4c80f088e 0x15fa3d5c1a90b7e 0x3a0d4c5c90352 0x1ebe03a87ad80f6)) (q (w 0x10f621e81a70d21 0x101a348c2af0f5d 0x45e16281e3022e 0x78e069845f0a91) (w 0x37aa203c2311bad 0x1eb410d44b98972 0xf34256828b008a 0xf360d688470c2e))))) (q (q (q (q (w 0x2e4045809b0775 0x27c1dd40418082 0x6960d284b08137 0x12c62bf862f056d) (w 0x15844c647ad8b4a 0x1eb619b87ac8f63 0xff412783d10869 0x1f7a127c0890176)) (q (w 0x1e5a1e8c7d70cda 0x107455141218242 0x3e43d743fd8232 0x2fb416040f98276) (w 0x6b42bf858107ae 0xd8c40f44358ace 0x6b42bf85810b4a 0xaa415547b38ace))) (q (q (w 0x22414780ba8557 0x78410c40bb82f6 0x44c70b42198516 0x79e1ce81e700e6) (w 0x1637980050d49 0x37921cec3d717d9 0xe3c6ef46f3839a 0x1ed408c88688f6b)) (q (w 0x9b40f947b79066 0x6160c28b2e83e7 0x192619c86491415 0x34c35282630dfd) (w 0x330468b8cba8f83 0x1f2e50982b68f87 0x1f9600784b51781 0x152a3f3c05d0401)))) (q (q (q (w 0x4843df427784ee 0x152e15488ba8243 0x22944888b8d0bfd 0x39a3f8c2830842) (w 0x29e42fe811f0dce 0x169c70383fe8fe7 0x14441e5481984ba 0x144620e8ccd03b6)) (q (w 0x1aa42b281d1057d 0x9f40ca83750e5e 0x144417688a50402 0xe2c20e8b1f00da) (w 0x3c406f41d1871a 0x1240f940df8536 0x7ce02e82d08093 0x197a288c29b10d9))) (q (q (w 0xe6232fc6630472 0x1e400743998226 0xbfc182481f80e6 0x22240a74305893a) (w 0x141c045807300f2 0x1ab20a7c29517e6 0x6fc1dd800f0116 0x6fe0d682148117)) (q (w 0xe82045c17b0115 0xff210acc291aae 0xe8653688e90b6a 0x15021fecc690759) (w 0x291c6d4420f841e 0x321c24b4507843e 0x31822dac9130706 0xa5c37d40b38166))))))))) (q (q (q (q (q (q (q (q (w 0x113424e8bba8d5b 0x208e47087de9043 0x1f443ed84e11211 0x30d452348239046) (w 0xe0c22a482991fa 0x115602a87af075e 0x15041f081e31609 0xeec3ed87d1083a)) (q (w 0x78c2a043e19046 0xef428983b3083a 0x1f441f082410a32 0x78c1d943e18fb6) (w 0x150428c875514e2 0xbfc08481329047 0x269c0a3822a9057 0x1f414a80bb1682))) (q (q (w 0x102c03ec1790f12 0x208c0a3c41f0177 0x14fa411c3e10f2e 0x14fc20f87970176) (w 0x2e205dc3e11046 0x2ec3e8409b8136 0x5ec5f9809a8173 0x2e648f80b88137)) (q (w 0x1464322866d1051 0x10ac1dd40bb8a26 0xa545f9809b07c3 0xabc3d7882a8137) (w 0x1a32157c2ff05e2 0xea2178c3590806 0x78c22f83551c1a 0x5bc08187bf055e)))) (q (q (q (w 0x137c05c85350a72 0x1c07a8462855f 0xea41c3838919ce 0xbc406980db08be) (w 0x14d415781e3160a 0x3d605c84730a72 0x14dc3df84551055 0x1f6a157c16f0a1e)) (q (w 0x102c20f841d00fa 0x28ea03ec2af0a76 0x28d460f80ab06ca 0xd5c1ac8db70bfe) (w 0x144c23286850fb6 0x2ae63b84730a6e 0x2ac29d841d0fb5 0x117436440ab80fa))) (q (q (w 0x15244f3836506d6 0x2ad2157c29b1856 0x23ac115808d034e 0xeec05180a5001e) (w 0x1f7c15783b3077a 0x1cf463a408d8d76 0x19b4301859f06ca 0x28e1ac8c770176)) (q (w 0x5ac0a0813f0119 0x28c0818c1902ce 0x11941aa86830d0a 0x11cc28785370a26) (w 0x17c463b80d302de 0x2340a3853a811b 0x2e407a807d0156 0x1f63e880d90f2e))))) (q (q (q (q (w 0xd5c046c5d50741 0x1a1404640a38eca 0x17fc5448a34811b 0x2b12046c0a3011a) (w 0x78c23040a58a5a 0xe1c0328a390766 0x29bc1d483b1077a 0x15f4014836306fe)) (q (w 0x136426140ab8afe 0x193456a831d0a26 0xdb42dc8a631472 0x16440fd83b106ca) (w 0x169405585610bae 0x13bc6788c591b6e 0x10742b487b50baa 0xeea055c07d0fb2))) (q (q (w 0x171c2e488e1014a 0x2ae05587da814b 0x191420e83b70aa5 0x23f463b87db0173) (w 0x2ac07ac4e10c92 0x51e6b187d68157 0x51c3ff869d0ee5 0x200a0a3c5310c6a)) (q (w 0x51c07a88071ac6 0x1552055c07d0156 0x14c426b8789014a 0x1734289871a828f) (w 0x161c63b85410a76 0x16140a341fb883a 0x3640fd4147883a 0x16142398115028e)))) (q (q (q (w 0x2ac3df807d083a 0x2ac07a87de8157 0x31bc58240ab8fb6 0x23bc4dd81e30c32) (w 0x1dcc3eb4147832e 0x2ac29886350d3a 0x289c0a341fb80fa 0x10740fd80f51006)) (q (w 0x15da0a3c0ab00fa 0x15e453787630472 0x65c1b589bb15da 0x1f40a388010cda) (w 0x2cc41dd40ab8156 0x2b140b1852d0296 0x23ac1a8835f013a 0x51e470817b022a))) (q (q (w 0x27c4c1852d1a25 0x52e0bd81150856 0x32844df80250c8d 0x9633e81550c4e) (w 0x58e1d481f3075d 0x6120f9c2d115f1 0x51c47083bb0a16 0x7ee403878f0296)) (q (w 0x2dcc55c8ca111d9 0x2dca11cc5c10ace 0x245c2dd823912d6 0xe26b80028473) (w 0x163a11cc8850471 0x35fc2ef83870c32 0x1740e6820085e3 0x78e20f81e2863b)))))) (q (q (q (q (q (w 0x88414386f313a5 0x51c0124221843e 0x1e243ef81790b76 0x138458287d703c6) (w 0x358c3df80ab09ae 0x125a012c07d05e2 0x78e1c1838f03e6 0xc741178253050d)) (q (w 0x107c38689d30de6 0x16640b18b15162e 0xbc4287851303c6 0xf9c1ad41e381a6) (w 0x274c44b8221071e 0x1b7c38a87230e16 0x5cc36e86db0dc2 0x14ec29e841f082a))) (q (q (w 0x1f4178802503c6 0x42408d80ab0be2 0x63c04240258f7e 0xf401b8201015e) (w 0xde03583af072a 0x1e240fd80030fbd 0x14d463a836d006e 0x2c1435c84e10a66)) (q (w 0x136426f87150e72 0x63c559400388e6 0xf465e82010406 0x117c615805d075a) (w 0x17c4582870f0006 0x1f7c11c87d88007 0x6d42f58762806f 0x21626c84e106d6)))) (q (q (q (w 0x21401bc0370fad 0x1464206853f02de 0x11cc03e84e10006 0x943df80ab0be2) (w 0x9ec6d286c88007 0x804101818f0572 0xe9436d803d02e6 0x6ec230871105a2)) (q (w 0x58c1c18497087e 0x143c0f28c770a82 0x2ec01b40858a26 0x17c40bc8085082a) (w 0x1efc084811b0156 0xc0f280d3004a 0x5bc01b408580fa 0x794042826b0a7a))) (q (q (w 0x17c403e80250006 0xe3c987bf0156 0x195404e8815001d 0x7d403881030f0e) (w 0x1f9a012c1790f12 0x2c140c786af0392 0xde26f84d9183e 0x5cc02e89d30dbd)) (q (w 0xdc2068b350762 0x34c2af845f197a 0x1f423980db01b2 0x1edc2e640378006) (w 0x3642af8685199e 0x144c63b81e501a6 0x2e202ec41d0a76 0x31dc02e88fd04c6))))) (q (q (q (q (w 0x1a0c15783b280bb 0x31dc29d85130d0a 0x11cc02e87da80e3 0x1f0404185a280bb) (w 0x27944f5826b0346 0x2c8404f88ae8107 0x13dc1dd80858f12 0x1e5c0bc80250a16)) (q (w 0x107c1b28070804b 0x943ef4071997a 0x3642af835500e2 0x34c16784730c6a) (w 0x79406980db0106 0xdc02e85f10f8e 0x33c2001c00300fa 0x31ba012c5dd04fa))) (q (q (w 0x654523873306ea 0x9bc6bd8a2d0ede 0x87c14e8da90672 0xde26d84e30c8a) (w 0x26a02ec0030fa1 0x52c045407182f6 0x1ce2041c74d052a 0x23ea045c395166e)) (q (w 0x1954007409d95b6 0xc0c24440ab8746 0x6e42be40af8946 0x16ec5a8862717a2) (w 0x2cc56240b98d1e 0x2ce0bd84530a56 0x5f426689b90775 0xeea05dc6930a4e)))) (q (q (q (w 0x1a4c0eb87790ef6 0x1f5427087de81a7 0x2520d1c7d102c7 0x19620dac4d7160e) (w 0xe3c6ac41b98512 0x741ba41bb870e 0x6d60da87dc83af 0x1420f1c0d506e9)) (q (w 0x125a028c5210a4a 0x114c0a181651852 0x7ce2ea8c7483cb 0x4b20fdc36d186d) (w 0x4b61cb859b080a 0x128c09a80551579 0x135c58387d108be 0x68c66f81790206))) (q (q (w 0x128c26b87d5160e 0x852110c1b50fba 0xd5429388951292 0x213c05787bf1a66) (w 0x1ac411085310cd2 0x6d43ee80090946 0xcec37f41b589ae 0x105458b42158672)) (q (w 0x1a7c352853d0a82 0x20e47080828443 0xeea11ccacd0405 0xf41d7427b8eda) (w 0x18c402482f68513 0x34a024cc2918c2 0x34e24c84fb00a2 0x5aa157c5d519e1))))))) (q (q (q (q (q (q (w 0xe0c44a40498092 0xa0e14182ae86db 0x14ec58a83651979 0x24341154389883e) (w 0x93a1d1c1b911d6 0xe8c475828f034e 0x1f72127c0870372 0x454024428f85ce)) (q (w 0x71c12982028093 0x36417587dc838f 0x14c414787dd14a2 0x193c00742538f2e) (w 0xa3c12984f085cf 0x18f434d42538fba 0x94c14787dd0c72 0x149405f805084a7))) (q (q (w 0x1e5c129891e817f 0xa3e3ee866904a7 0x40c0bf84910ded 0x34cc14183550f12) (w 0x128c18187bf0507 0xbae00487d9083a 0x41e00781071765 0xa0e3ec841d0505)) (q (w 0xa0c3df81090781 0x2425187d905d6 0x60437b42838faa 0x34cc1aa81030a4e) (w 0x61c05742eb8fb2 0x2425182eb0f7e 0x60453a8894815f 0xa3c057828285d7)))) (q (q (q (w 0x1f6c0da87dd04a6 0x2c542088632815f 0x288c21142538a26 0x32045da42838f12) (w 0x126c3668b890e5a 0xc0e3cb891f051f 0x5bc0b8809b0f11 0x2c0c05882210e4e)) (q (w 0x26e22680cf01aa 0xf3c04f830d1711 0x8865908651160e 0x3643e8849b0135) (w 0x1f7405781b510ae 0x26c4cf80948137 0x2df204dc7dd0606 0xc363ef87bf0602))) (q (q (w 0xc044cf83d10fa1 0x26c18686570f7e 0x26e3ee80af0606 0x1f5434a890b123d) (w 0x1f74057809b0f2e 0x88436280b48137 0x5c4643878916be 0x1134298800902de)) (q (w 0x52c3c440b58936 0x2d4193841f1156 0x1f5c03387bf19be 0x243ec80af0be2) (w 0x126c22687970136 0x2543ee828f0fba 0x19c5e687d480cf 0xfe2033c0af0fba))))) (q (q (q (q (w 0x25629580b30526 0x128c22688a31769 0x5cc58e409b8206 0x1c0428786e30712) (w 0x34cc1aa83570dee 0x1f7c4368cf702f2 0x46c251829b19be 0x40c00487d90cd2)) (q (w 0x1efa04dc09b0fa2 0xbaa04dc09b1332 0x1f5436b84a30d2a 0x1f7405780670136) (w 0x3244674067836a 0xe2c2ea8a1e8137 0x206c2c488d4815f 0x16945b740b38a36))) (q (q (w 0x32620a8d58816b 0x19bc329824905c5 0x21620dac4d50e52 0x252c64642219182) (w 0xb8e3d781328493 0xbae23584d70a75 0x85a181c4071b95 0xbfc4a582f30d22)) (q (w 0x5e43a682e2842f 0xcfa080c2ff0202 0xbfc03742e386be 0x3614168406f894e) (w 0x95a168c44108c2 0x61c40e88a90016 0x18fa12bca5f094e 0xc363ee8301094a)))) (q (q (q (w 0xc9e2ea86f917c1 0x2419fc0f70fa9 0x19c3ee87d30713 0x3e607c81368747) (w 0x38a43ef43a982f2 0x1f4c29183a30fa2 0x14a1dbc7dd00ce 0x2c5c0dd8a990e62)) (q (w 0x36cc20e86330a26 0xf0603387d280a7 0xc9a1e7c6b10fb9 0x144c0dd43278716) (w 0x243c02c8a9687a3 0xc9c3ec43f98a7e 0xedc00480670fa6 0xe8c18687bf0fba))) (q (q (w 0x143c0be820a861b 0xe2c25284fd0ebe 0xe8c03387d30d62 0x1ac2105c7dd061a) (w 0x5b426543279436 0x1f4c19387bf0f2e 0x1f74033830d0416 0x82e3e887db0746)) (q (w 0x1ac4186c6bd0f7d 0x100e10583c10fba 0x1ac42018301015d 0x100e3ee83b70782) (w 0x215c3cb84ab0751 0xe8e20187dd0746 0x1ac2105c0d90415 0x2bc35844039a1a)))))) (q (q (q (q (q (w 0x82c3e9840302da 0xe8c1db87dd00ce 0x1ca403840af8fb6 0x304a043c079010e) (w 0x5b628b85471a7e 0x15403480710f11 0xb8c21e809c8417 0xb8e40f82950436)) (q (w 0xb8c0888087001d 0x21e3a6878914fe 0xc0404385171311 0x19c1c589190f7e) (w 0x1f7400487d9015e 0x21e3e887d50782 0x5f427e88350ab1 0x1a543e882e3894a))) (q (q (w 0x3643ee80af010e 0x46008800e810f 0x21c1e788790f7d 0x1a5417143018782) (w 0x25d41a880b885c7 0x16ec3ee868f0a12 0x32205cc087015e 0x145c28a853f1b0a)) (q (w 0x277c2e988488193 0x3240b88789051a 0x14240e081cd04e2 0x1a3c05c87d7142e) (w 0xe2c3ee8301015e 0x2e61e783c1010e 0x314c2ef811d07f1 0x145c1c584810a2e)))) (q (q (q (w 0xf0404380b90fbe 0xb8c3ea4087879e 0x21e3ee80af010e 0x16fc04480610c21) (w 0x247a030c2250526 0x12a41d44087810e 0x21c42b87dd0f2e 0x373435840b98fa2)) (q (w 0x19c3e985170fba 0x73604387968193 0x12a40648bfb0f7d 0x2e43e881cd0fba) (w 0x3261dc800e8173 0x1f743ea82e3015d 0x1a8205cc7d10172 0x1ac41c580b900ce))) (q (q (w 0x73603387d30fba 0x1f54138c6710f2d 0x21c3ee80af039a 0xa4e28e880e851b) (w 0x148c1498e1505a1 0x1ac441980ef07e2 0x110407980db0fba 0xa3403387d30172)) (q (w 0x1e5c57d87be80cf 0x7343ea869500ce 0x19e05787dd010e 0x1cb41cb81e11645) (w 0x238464083bb0fb2 0x30941bb85090f7a 0x1f7c226850908de 0x19c31a84b30fae))))) (q (q (q (q (w 0x28ec0918908810f 0xd8c26b820d1016 0x2be226898f08d6 0x2bc23585090ff9) (w 0x25fc49040af889a 0x1e843cf87a50ace 0x21c3e9844d015e 0x2340608240810f)) (q (w 0xd8c4028a57083a 0x19a046c44d08de 0x30fc04640af8b8a 0x2f9c5f68152811b) (w 0x16042bf846706ee 0x26e22685670136 0xb3c04d808d0fed 0x12cc32b88d9031a))) (q (q (w 0x31c204dc0670c6a 0x28c1d089eb06b2 0x26c05cc8010fea 0x22b204dc8d90032) (w 0x1e843cf80db816a 0x54e2b3897e81e7 0x235a046c44d011a 0x1fbc51d89eb00b6)) (q (w 0x6343ae8363011a 0x54a046c29b11b2 0x2343f587f7089a 0x26c3ae80b1052e) (w 0x21c46c818d01e6 0x21c07980b9015e 0x23640c68019015e 0x202c6e287fc810f)))) (q (q (q (w 0x2c2c21f85f908d6 0x964673803d002e 0x3b469384b305ba 0x15a404384730702) (w 0x33c46c80190c6a 0x1fd200bc0670536 0x236400c80870a0a 0xa2416e4017802e)) (q (w 0x1bfc5258c690d4a 0x28c20e83a106b2 0x643ed80878536 0x23640ce80cf11b2) (w 0x5e3cb87d5002e 0x35420e8407010d 0x2363ed8087819e 0x1f5204dc03d0b29))) (q (q (w 0x342c3a0408d811a 0x169c38084e309b6 0x2be3228339154e 0x5e00b808d0f2d) (w 0x23643f080190a09 0x21c3f7408d81b2 0x1f4046807d0a86 0x9e43f14087802e)) (q (w 0x1e6a043c017010e 0x1e743cc80010006 0xe0338017010e 0x28c2ea8db71679) (w 0x236400c825b083a 0x1b5200bc29b019e 0x144c41d813d1496 0x193456883570642)))))))) (q (q (q (q (q (q (q (w 0xa6c06788d90032 0x5e00b87da810f 0x14c20e80a30605 0x2c5a029c29b04b6) (w 0x1f6a046ca4b1b1a 0x5e00b845900a6 0x5c029c07d10fd 0x8dc369401780ce)) (q (w 0x236400c80cf167a 0x15ec37f40a38536 0x1d944f3829b04b6 0x8c46f440b98baa) (w 0x96c3b280a30172 0xa6c00b87f90baa 0x94c6d940038006 0xe0018796802f))) (q (q (w 0x28ec0b882851b31 0x1d040678c691b1a 0x235438288971096 0x1bfc38083f30d52) (w 0x2f5c14286008147 0x107463a8a610ae2 0x3ce35187390e0e 0x19c0a9c3810fbd)) (q (w 0x6407988d6839b 0x112a079c0cf057a 0x1b9c2b286251996 0x332c56b41a18342) (w 0x15bc3008625050a 0xec5eb83670ae2 0x3cc02d8a3b075e 0xaf400c80cf0342)))) (q (q (q (w 0x28c326829d01b2 0x146434340f3883a 0x138c10941a18bb6 0x145c6b881cd0796) (w 0x28c32681a101e6 0x106c1d940f3883a 0xaf400c86af11ae 0x15c470e41e1819e)) (q (w 0xaf40f0805b1476 0x144c28c861d0c8a 0x17740b4824318b2 0x2422079c41d01e6) (w 0xebc1d9812312a6 0x1ce41ad8395112e 0x107435186af0e4a 0x83628480c08247))) (q (q (w 0x84e3e9807d0fbe 0x16c1d7803b024a 0x35409481cd0246 0x38f406782bd0c3a) (w 0x87c10e8db70bb6 0x28ea079c41d01e6 0x2352031c063003a 0x48e32288630486)) (q (w 0x31a430087090509 0x83c6c683c900d2 0x734109841d1212 0x33c06c841d080e) (w 0x84e2ed85dd01e6 0x31a444b827510e5 0x191419c821511aa 0x101c2ee85db0426))))) (q (q (q (q (w 0x84e067841d01e6 0x2c5439b83c718e9 0x5a438c871f0a32 0x101c0e68dcb0682) (w 0x316423b8123083a 0x107407984070426 0xeba079c0030fb6 0x782091c38f00b6)) (q (w 0xa744d48d7f0a26 0x36dc2cb80a30c9a 0x28e20e81230baa 0x11dc6e588d517c1) (w 0x17542cb8db70146 0xc07987db083a 0x902001c7970faa 0x236036897b011a))) (q (q (w 0x902025c0870095 0x29ea051c41d175e 0x363406c85130a32 0x3ce03682411212) (w 0x24e08a809318c1 0x14b444f80c100b9 0x244c1c186350126 0x30603380f3083a)) (q (w 0x136c40c80d502ad 0x1b413a8a3b1b3e 0x3ce4898def0c8a 0x1f7c44d820d00b9) (w 0x19c08c808d083a 0x36439881e282d3 0x9d4339804b042a 0x46404681690c8a)))) (q (q (q (w 0x12e012806d1476 0x1efc3ef80c11135 0x1f4a046c0670096 0x3cc0e8850f0126) (w 0x23432280f504ea 0x28ec31a804b0f7e 0xc489838300da 0x10344a1400380ce)) (q (w 0x2c5c29e853f09d6 0x1ad452587590efe 0x25ec34f8d8d01b2 0x22a025c0d500da) (w 0xc3ed403b8076 0x366c1f1803a8007 0x142437d8363126a 0x1b409280d90fc6))) (q (q (w 0xee0338bf51186 0x802001c0030fa9 0xaec39986ab0136 0x22e13186630e02) (w 0x23613e8da106e5 0x1e5a049c52d0731 0x169c0eb40038006 0x1c041ff8c751af6)) (q (w 0x145c27087310e76 0x150458b8b150a26 0x191420e8b490482 0x3063c581768137) (w 0xa079c4db1601 0x4843ec40f58d82 0x1f4c07a891e8233 0x486360891e81eb)))))) (q (q (q (q (q (w 0x180c01e80571b21 0x47423182db19ce 0x191424780d5019e 0x1b043e940578536) (w 0x73654787d082d3 0xb6c03f81c90925 0x354067811d08c6 0xae425c407f8536)) (q (w 0x165401e84e70402 0x1cc43a386a50eae 0x33c03686ff0e02 0x1b413a81290116) (w 0x14468041d1819e 0x31fc401879109fa 0x36dc4e6840b0842 0x13fa028c4990baa))) (q (q (w 0x14c405c87d118fe 0x14448f41d781b2 0x3d400187d303ae 0xf9430383ae80a3) (w 0x36f46d9832b0376 0x175424f85a70c8a 0x4920ebc0cf01b2 0xf9c1c783a714c2)) (q (w 0x12dc19c88d50b2e 0x35406780b903ae 0x19140948db317c2 0x10841c780c083c3) (w 0xce446a859707ce 0x35406781d7096e 0x191409481e10172 0x14c40288be11b66)))) (q (q (q (w 0x1f42028c0f50006 0x14205cc7d318fe 0x1afa060c06702a6 0xe4c4d286b5023e) (w 0x3041c585d51396 0x35403380510002 0x15e02b81268183 0x55c3a287830759)) (q (w 0x2cc075826881eb 0x2ce32281290a9e 0x19c000827501e9 0x1bfc2d6843a81d7) (w 0x16c63482690e8a 0x3aa093c6450252 0x2cc0938275029a 0xfd4322800100ae))) (q (q (w 0x1d3c25c405780ce 0x3ac0e88a95053a 0x33c06a80010116 0x9d4046812907ea) (w 0x2ce033864500da 0xe47118da707fd 0x23413a80b30b4e 0x33c06a805700da)) (q (w 0xc29883f50c8a 0x3aa001c0510182 0x272c6c283690c0e 0xe2c000864507ea) (w 0x2842ca405780ce 0x30402b80028143 0xe02880d5019e 0x1f6a028c11f0141))))) (q (q (q (q (w 0x2f2400740038006 0x206c23f886280af 0x10641d540a191aa 0x9ba059c3c502ee) (w 0x7c35a82630ee2 0x714618401f919a 0x2a1410182bb0572 0x1b42c48aab0a3a)) (q (w 0x1dba060c645019e 0x36a413783c9152a 0x7c036808b0142 0x30432280cf01aa) (w 0x35ec66a86ea8117 0x22c0cb80390da2 0x35403680c1059a 0x30e439f4039819e))) (q (q (w 0x341c07a862304c6 0xecc06a872b1bce 0xe446c283690e8a 0x1e5a045cca30716) (w 0x153c36440038006 0x654297844901de 0xa6c45688d90b5a 0xaec0ae40c18c8a)) (q (w 0x3ac51880c081d7 0x107c2a840c187ea 0x1f4c22680eb82e2 0xeea07ac0690faa) (w 0x102453f88e1029e 0x3d43c487d30fbe 0x1f8208fc0030fb2 0x49e06c87e300fa)))) (q (q (q (w 0x5360b4811f823e 0x2ee28188e10175 0x1f4c0a680d90fd2 0x1e2208fc11f0006) (w 0x182c1d640838106 0x54c08f414d824a 0xe0c4d7411f80ce 0xd8c10089350382)) (q (w 0x16ec48b8b73031a 0xc5c22d414f80da 0x1f5c3bb8d2d023a 0x1f1c03685f10096) (w 0x8c4353404b8f7e 0x33c06a811d062e 0x20bc3bb8d2d0392 0xec3fa87c505da))) (q (q (w 0x47c03680030096 0x1b406a82a48077 0x12e0cb80cf05da 0xbcc0a385c3149d) (w 0x321c3c485091c22 0x70402581710596 0x53c31a87d705da 0x17416780670006)) (q (w 0x53c01d87d500ce 0x1f4c3ec811f0006 0x12e63f891e8077 0xee3ef803b0fa6) (w 0xea08fc0d50dd5 0x13ca01dc06702a6 0x104c36c85e30a26 0x1dd20a3c6451692))))))) (q (q (w 0x27ac0a3869f166e 0x1b620a3c645091e 0xda41d78b1507ca 0xfcc02d803d0efe) (w 0x118c1ab86031b76 0x27ac0a3811d1076 0xec3ea8645091e 0x38201ec0030be2)) (q (w 0x16cc45640e1989e 0xf43df41538676 0x69c03c868a807b 0x1e2414881e7001e) (w 0x321c07a82490e9a 0x1f6409387d3059e 0x1ec003007a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,16107372597),(2,119989651124386389173518340),(3,220453289377796),(4,2040039),(5,123709555384467),(6,1837518131426869265),(8,9798991877),(10,37936372719621),(11,15054367190723140051041),(15,37783064325473080357232665),(18,62128916914217),(19,20098056283734668534130785201677281010266885439532),(21,4612194986215491715130),(22,563017027187785773),(23,47832446869511),(24,55531041775623),(25,360325357074841618),(26,20771155055677826996105126393778896920),(27,309518863323381509590119522345),(28,2535578529856409295069530630201369),(29,684615319926775833),(30,67705454168032086036119577),(32,65894131807253458274287751),(33,972895731307323527),(34,56221839806623085169639464),(35,69823399006939383589814312),(36,69521425950588290358050857),(37,1139534415211700249),(38,136903761068118),(39,896320791733747847),(40,30226355602175408113639428),(41,954829647966019624),(43,8523395679382683140228),(44,15089828494601804316697),(46,968390476238168117),(48,77380144821933615172812945),(49,508960086690045957),(51,983093),(55,1013427026428895272),(56,1085487366695616552),(57,79723788034088),(58,84121834545192),(59,12685000756),(60,79723788017704),(61,84121834528808),(62,968390474627194920),(63,4611933745546703151129),(64,4612118413475410706494),(65,76473450389659853458309136),(66,64987400675171622221717520),(67,3578938598716579684377),(69,37782732324629744498155545),(70,549501280100622344),(71,16979255381),(72,139102516093015),(73,118211594543239),(74,72846267120461842346066065),(76,7933059319581545537686),(77,2535581005736524718768788301250592),(78,828762948428464278),(80,37783064393028724102381612),(81,64987510945757363110674457),(82,9335119980317231210641),(83,549710667369788644338594611334),(85,828746454143221905),(87,309519165702428367590812663852),(88,14698610901),(89,713091246061679937388858843144),(90,127008962281581),(91,14228070487),(92,139103321112660),(93,139104395993303),(95,8449622218285310992597),(96,20771479598993308596880019970177966104),(97,648580471500079129),(98,7969952775290217078844),(99,127008962437172),(100,1026939476591558788),(101,103366442500148),(102,31132976062808249782820889),(105,9335137994716412043477),(109,1040457419010842684),(111,215426956307248636475016888324),(112,1393944954803531409248957000023845023508635666),(115,88255274414892394825711620),(117,7933045760944846807048),(120,391843407506776071),(121,563012082338586711),(122,1008923420290916369),(123,131956831166551),(124,972878685320454184),(125,4575342035962545569839),(126,7969961814928219381907),(127,101708315557912),(128,117110270533672),(130,79172421058601),(131,65289927305011402011459716),(139,968374534258720808),(140,8855450583504444506166),(143,33853686508386850925912086),(144,1013428120503885849),(145,56630217744391),(148,563017031214342189),(150,69823804979455534055235737),(151,139104932995124),(163,309518863507866948782403092505),(164,16980279383),(165,1085485721589309585),(166,212946240488411344872430174212),(167,9335137995816190681113),(169,68726255165485),(171,30226466282644251840389124),(172,8523395679932774555780),(175,4612231016112089391159),(176,215419098289421144135301373970),(177,138553498247253),(180,123709353148502),(182,3800466176180469571606),(186,53332153114649),(194,990904630581076113),(208,67077793390671),(209,138553499222109),(210,8892159400976323084328),(212,1139536614974136360),(213,90718635196456),(214,125905154768936),(215,1040457422299242536),(216,53332153114679),(217,76473745600600584188248116),(218,9298158932677709004853),(219,125905155432500),(220,6457081081462711713832),(221,3800434644936837996569),(222,1026915284114505769),(223,8449401510561984184360),(227,56628003282952),(230,15101255764),(231,18740600954530314533937159),(233,69823768085951990318964789),(236,896272954856759337),(237,27204041017110589860069415),(238,100617059360808),(239,96218475716648),(241,97926681115943859833446425),(242,8486502193434622951574),(244,968374537145409671),(245,1121500773102043188),(246,67102098400679854515298439),(247,103365100068916),(248,819750800901324841),(249,98531623762699779104686148),(250,1116994424627699753),(251,882795696649994373),(252,563000535184474158),(253,46734613094405),(254,68725785722932),(259,14362312789),(260,307042983687550624507871477797),(261,1085487359648276489),(263,37480279454750158468251680),(264,490921499461754888),(266,1783494176009527342),(267,1040432129505411112),(268,8892371076208741384232),(269,828759099466383400),(272,309518863507853457226652549166),(273,216057927548972),(275,7969952790685661167656),(276,563017029201076269),(281,562979093499682854),(284,277316099921608229407858753544),(285,4612185974616713781292),(286,7010587004608040738951),(287,563005484463267876),(288,62128917299232),(289,67077793251375),(291,136903762026592),(293,1031448571428577332),(294,138554371768461),(295,626470203692441297535418540072),(298,127008694264021),(299,1013427026428895377),(301,56628540227631),(302,4612194980714175127593),(305,68725651234869),(306,596759038729724023150413791284),(307,2535568624522595602140947095846982),(309,4612190476567745118293),(311,110016861775403971802210345),(312,1121528813466222616),(313,563012082338209833),(314,563017031214538760),(315,125906028175412),(317,1031444175865422030),(319,1035875746742345753),(321,8855085735856715866153),(325,132503030849576),(327,136904567349461),(330,132503030603816),(331,1031444175731146949),(335,46245139234421806358503465),(339,12282388532),(340,12550823988),(341,846779546632224820),(342,1002769214332031635590257934368),(343,62129319977008),(344,990895282383364229),(345,101167016476724),(346,614083548195143309218762858549),(347,103366039732276),(351,213856219611140),(352,103366442385460),(353,103916265316404),(354,101717106917416),(355,101717107744820),(356,12685107252),(358,562979093499682824),(368,7969714099905612628113),(370,136903493353496),(371,972895730904744068),(372,1121499673590530100),(373,7969952822018387460176),(374,454892702174330905),(375,8412152194057900466201),(376,6913007695),(380,139100570443828),(381,136901479923764),(382,53332421566486),(383,101717107744808),(386,69521167687164059169529896),(387,140754199961652),(388,1153058408301273140),(389,101167016550452),(390,819711762869428249),(391,101167351906356),(392,1116994424628510761),(393,124806919127092),(395,33539064520726),(396,508963386433019926),(397,1842018980529963033),(398,56627600588807),(399,9335115471767988977758),(401,563012082607030340),(402,14429610036),(403,1121458435461144617),(404,56826302378620841930293300),(405,3542202753600629358668),(406,999917878962200726),(407,9445872497403912028212),(408,118211795779737),(409,101167016558644),(410,1121500773101920308),(415,131956832206935),(418,1031425482019938356),(419,1031425481684066356),(420,43985028784153),(421,1031425482018947112),(422,1139536611752910900),(423,1139543212245655604),(425,140754468692020),(432,8191174119527472611470),(436,8389238854),(438,123709487784007),(439,140754468642868),(440,56630687752217),(444,824254949345116212),(445,8892362087703264919685),(450,990909024399188047),(452,136905305620567),(456,68726389661775),(460,999917328870793351),(461,6788964824610383765556),(462,1135039063399112893),(463,981903480318443653),(473,224306412503116),(474,16980295892),(482,68727664648261),(486,1085493414545752104),(488,31133418951310751708913689),(489,139100570288180),(490,1031441425005322292),(492,8523224524996871905320),(493,116554742816823),(494,68726255534125),(495,689131016531509288),(496,1085487370991141009),(498,8389271631),(499,56629546967087),(500,4612140924325513830441),(501,37783064393050166793789465),(502,463926289104052231),(504,1787976884513071108),(505,224854020571180),(507,136903627317300),(509,1031427681109983284),(510,1787967539536666642),(512,1139534411521425460),(515,62127776178221),(521,67076719501344),(530,2271877492634384626566694634569744),(534,116010826104884),(535,100616321048628),(536,8486475169637701173382),(538,76171182113334438943686696),(539,139102516609076),(540,136903694671924),(541,67077793480751),(545,138001327259700),(551,33853944789828779494457388),(552,117108055892020),(555,8117540287061985271860),(561,30240126844950),(564,1085494519158644788),(570,309519165112046997085994041390),(573,563012082606972981),(574,16979533911),(577,6936804489577739493428),(578,463901000940683289),(579,55615199843208263807565876),(581,8389255176),(582,71939609680689989180268552),(583,67073900716079),(591,68727060938860),(598,12550701108),(600,1062975418758627380),(603,68725852823612),(604,53882311630898),(605,51132458631176),(606,3542193743102302847003),(607,14757823148216879308818),(608,743162665576996932),(611,1031432079156740148),(612,1085494519158907076),(613,123709353820313),(615,1040383196808011798),(616,9445872499604612448308),(617,1040392542656847897),(628,3468379745206075965444),(630,123709756711065),(631,508963388110790697),(633,37782990552020230328475692),(634,1967626491485306554723745220673542),(636,68177841807444),(639,9297717512285738139702),(640,136904298405940),(643,309518863434048459936100737077),(646,1824026575072124998),(648,562980193548214313),(657,8322211925),(673,3579060193707361107993),(674,309521885637935053062493675574),(677,1017933926738911284),(678,118209782161460),(679,6107619350),(681,563012082338611285),(685,8302034750498168823961),(687,387356301359243317),(693,3320796782122099744774),(694,563009333827764284),(698,563005485335617581),(713,8191322699277344890918),(714,11953940565910712549380),(730,549710364953654599419194318873),(731,454910296910757896),(741,37782363308648837968609284),(744,68725987008559),(748,9335043396577402855492),(757,55529901105197),(758,8389255236),(759,1013432526134952140),(763,8892344033168151609384),(766,1751930493294796804),(769,1819522973162725429),(770,1139547059529613432),(772,963886880704634934),(774,56630687965263),(775,1139547611097374772),(778,76473782309394411600511012),(779,101166076813364),(784,7969822192894410432658),(789,1139528365683712054),(793,563012082741149773),(795,25389729855899471699968023),(801,108310284689493),(804,563003285439995957),(807,118761685901447),(813,8892371079507343696007),(814,56631627276335),(815,68727664771117),(816,136901613223976),(818,136901614051380),(819,1031448572635545640),(821,103366375186484),(826,1121528813467639992),(827,2089338282685950365831891876200454),(831,215423027224516386889220169746),(832,463918594938707993),(847,30238717452295),(850,218254266122244),(852,213858904293420),(853,222652312633348),(854,8449599697538193727694),(856,2039910),(857,1085494518957334568),(858,224853684854790),(859,68726255132717),(861,132503634845736),(865,3252501),(867,123709488275639),(869,3252503),(871,1153060608666992819),(872,68726255362056),(876,13503566162689428013134),(881,3318049),(882,3350817),(884,3252517),(886,8388993063),(887,8191178623127905370262),(889,56628070391815),(890,463924093771784199),(891,69521425955105634350530710),(893,120960709206212),(894,990895283792871584),(895,217707194990636),(896,222105241501740),(897,120960709206169),(903,3350833),(905,1031442526463271045),(906,216060075294796),(907,4575224928077240451148),(909,3320765255822310834192),(910,32946733884755247819505708),(912,88859811125191751070040070),(921,3318085),(923,3187015),(925,3252551),(927,37782732347149391365619756),(928,222657145061452),(929,84023517582450822507331602),(930,217709342736460),(931,218259904036963),(932,224307217989731),(933,216060880781411),(934,14295687315),(935,222108194734179),(936,53332153065480),(938,53332018831392),(944,3285359),(946,7382458423),(947,508963389050380329),(949,307042983466207710022134759492),(960,378340305340129286),(962,51682885427219),(963,139102986289297),(966,139102583955577),(977,9445872508951534665768),(979,76473450493252543580897332),(980,31133308234818612279812121),(981,1085494519158644776),(982,1031414481936687156),(983,84122438541352),(984,125905088127075),(985,69823915254531130474790952),(988,16980090932),(989,46733941866501),(993,2029376056181005533188),(995,30240126918697),(996,139102583201876),(997,8117414167029421744180),(1010,5030592245946530158944267355177092),(1016,1040393639081222161),(1017,30225174866423560580309015),(1031,56631157776466),(1032,6308732987),(1033,1139548160517644476),(1035,828762943663120471),(1037,8389378110),(1039,80274080735272),(1040,118211795853465),(1042,463909248217432086),(1043,56631157776406),(1047,454892702577008665),(1053,34088551882774),(1054,10268893316),(1056,37782363340203724858834988),(1057,141304224751712),(1059,101715093651496),(1063,10805780576),(1065,968374535333134468),(1066,101708449775640),(1068,8389509214),(1071,950363987329343654),(1073,8389509182),(1075,76473708756679523212951740),(1078,562979093835259945),(1080,15053106167432971141196),(1081,3320765255823988736044),(1084,463918594066292761),(1087,14363033721),(1088,139102718173394),(1089,14832804046),(1090,9335137995816192155860),(1091,57430765657770606170251351),(1097,1013427024415604872),(1098,123709488152729),(1099,6510305342),(1101,16980295801),(1103,16980353230),(1104,125901665017873),(1106,26391030841369),(1108,100615582834820),(1110,8389492796),(1113,1121528813467394201),(1115,68726725288027),(1118,53332153090118),(1120,33854018585810625662386222),(1121,1139533859148005463),(1124,1080990919329956006),(1128,801736402190434356),(1130,283758665985802284),(1132,32989040255012),(1134,103912238432364),(1136,16980336855),(1147,990895282853126277),(1150,8389492828),(1151,37782510954677715259981856),(1154,15301517381),(1155,8302007728900337221777),(1156,62128917282848),(1160,43985163067417),(1161,508960088904769561),(1163,1139543212379906212),(1166,8302034751048126169248),(1169,55531511914578),(1171,130300517498972),(1175,136901614297140),(1176,633901471333121522784422715564),(1178,38487470710809),(1182,141303419248764),(1184,33854018585804027250196524),(1190,972895730300821651),(1194,4021822604766240997454),(1195,62128917102600),(1213,22542136057878),(1219,127004800630824),(1227,136903627571353),(1231,136903627808952),(1235,8892267488468502978696),(1245,55531511914532),(1251,495452588557656105),(1252,508963387439767593),(1254,62129320009773),(1255,9445746394417134698656),(1256,563017031214735420),(1260,1121528813467402393),(1261,62126970576913),(1266,8389361724),(1267,60480052191239),(1269,68723168157741),(1272,116005389713495),(1273,56630687973398),(1275,508962287793840164),(1278,75323056635921),(1279,2535581003922877761965156278419502),(1281,60480052568102),(1285,563017030140862524),(1287,463926290647785513),(1290,463926292795170823),(1301,62129655119889),(1302,454896551270432809),(1303,14832607357),(1304,4612194980714644938793),(1306,34156213048129349400985616),(1307,2515226783217665855079411892764678),(1308,3136320334185749331972),(1311,68727060734029),(1313,31131979875570177766735876),(1315,33853944789827131569438764),(1318,508963389520142377),(1319,1139540462862303411),(1323,53330877554705),(1327,123709353918617),(1328,3173083187703512612868),(1330,27808430148951558582378502),(1332,15089819488502061203481),(1333,16644751572),(1334,34088551653395),(1335,53332421550148),(1336,53332421550112),(1340,2751774725),(1343,1318928),(1344,549493036447866899),(1346,26391030824985),(1347,8412706206640183337120),(1351,15101255893),(1353,807167736395659412763515887655),(1359,68727060865084),(1362,274751466596843564),(1363,68727060865116),(1365,8187682863),(1366,15302434957),(1367,8412706206641659805856),(1371,1139515171947372722),(1373,59380406648917),(1376,33851952311759398404145168),(1377,3221561349),(1380,56631157776469),(1381,222656809082886),(1382,4132331908230449299472),(1383,59380406231045),(1384,6308716599),(1385,67076719501374),(1386,7382483003),(1388,463924641380319239),(1389,12819292332),(1391,59380540940324),(1392,2662693),(1393,68726255427661),(1394,2662705),(1395,463924644199129120),(1396,59380540940356),(1398,55531578957860),(1400,11732678730510846312494),(1401,1139540462862303419),(1402,56631627382820),(1413,67625804152854),(1414,999917328870326343),(1418,222657614962764),(1419,217709812637772),(1420,463924093772029977),(1423,563012081197359145),(1424,14967038156),(1427,508966138433806377),(1434,53331616104480),(1435,216057591832582),(1437,9335178533711067709628),(1438,2089231806845254059076751080964100),(1444,68725986926624),(1446,1085494519158989007),(1458,120960977641668),(1460,6789226046583313539159),(1463,129757876101284),(1466,120411020517526),(1467,12282159236),(1468,972895731307823254),(1470,139104932995256),(1472,62128715882575),(1474,1842020078028251140),(1475,28413077566733106960080900),(1477,55531914567716),(1479,8892371100950639321294),(1481,8523368657785120546951),(1485,1139547610023633080),(1487,1013430876733325465),(1489,8301967182757513920662),(1492,14966300734),(1493,9194487876),(1494,21442624430087),(1497,972895731106570390),(1500,508960090381033489),(1502,549493036112338997),(1503,1031448024223228109),(1508,1040453574143393927),(1512,1139543212245663908),(1515,53327991848977),(1516,1040379346839592985),(1517,139102651064473),(1518,1153060607593439420),(1519,123709555384530),(1520,68727060881470),(1526,1135039063399170237),(1527,999919528296767623),(1529,8892253978219376681096),(1540,68010194893611054184792209),(1544,1040453574210543748),(1551,3320765255824324354092),(1559,8191327264454791602311),(1561,118757524570247),(1562,563017029805056045),(1564,563000534513369133),(1565,508929300431577105),(1568,283760315320401964),(1569,309517956776577237111638843447),(1570,1139534415213011097),(1576,563012082741289047),(1577,68726859505751),(1581,2535581002109120070639040177037353),(1582,69823915677937673894011027),(1584,999917328870719671),(1585,53332488675408),(1588,218254735982601),(1595,6510313551),(1597,8523368657784918974599),(1600,1031446924644491461),(1602,123709488038041),(1604,77380587588826833874288800),(1608,463893304023654407),(1610,423386199433338905),(1611,1297059234885861385),(1616,14228693133),(1617,56630687506451),(1619,33539064520742),(1620,60480052543575),(1626,139102651064516),(1627,1153054011597119655),(1628,27203967239144243122667545),(1630,53330877685777),(1631,563017029335531597),(1634,29319956349332572229263364),(1642,3505273228957730586668),(1643,123709689569425),(1644,8781690615065556074646),(1645,124809335447748),(1648,37782474056703562949967932),(1654,563017030140936269),(1657,436895898266837017),(1658,495452587550883862),(1660,999917878961954963),(1666,999917329071923353),(1667,3542193746401240399948),(1669,67077793480783),(1671,5839142991),(1677,32989308706842),(1680,28412966872745219692101636),(1683,391847256133115929),(1684,68725987008574),(1687,130857387704455),(1690,463901001410486280),(1692,463926292795285545),(1696,1040432130377392215),(1697,463901001746030617),(1699,37782510954695309593600053),(1700,37783027504065619404734508),(1703,9445746397715535364256),(1709,55531914371117),(1715,68726725238869),(1719,60480052510807),(1723,255033179546553315131432206361),(1725,68723436593188),(1726,14647174208971610841094),(1727,67077122302031),(1729,68726255476821),(1730,6912958551),(1733,1819484489450373164),(1734,53331481591816),(1735,454917444944371744),(1737,3542180229004751282192),(1738,563017030879060045),(1739,62127776325680),(1741,43985028849689),(1743,62128917299292),(1747,68726725271643),(1748,68726724976693),(1753,68727060881502),(1754,309519165997544756920166375479),(1758,563017031214809165),(1759,1040432131183337622),(1766,463922444504588329),(1769,56630687752199),(1782,68725315878991),(1783,8389255239),(1785,68725584339004),(1791,68173345226776),(1802,1783494178157273166),(1804,16980353120),(1811,15089684372816524361732),(1812,139104932864213),(1814,13356277768),(1822,62127776047141),(1827,1040384846075453465),(1828,1139547610023395412),(1830,423386197420032007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28203fc07f028d 0xb340cb882f1af6 0x1fc3df412780da 0xf401d80030be2) (w 0x1bb4101407f8faa 0xda0a3c6451556 0xb3405082630c92 0x2d20aec06d028e)) (q (w 0x1fd46bd8da9031a 0x51c16681270142 0x17c40ae87f700da 0xc01d82cf0143) (w 0x1f4c090803d00fe 0x1b8c02d80b2807b 0x2eb433f851d183e 0x118c08f86030d56))) (q (q (w 0x123c06a80cf0a9e 0x150c4f580ed1a4e 0xc2f887bf0c8a 0x350202dc03d0076) (w 0xb3c3ec87d5130e 0x98a03fc05b007a 0x218a059cda912aa 0x197a05ac8d51282)) (q (w 0x2cc05a833b19c2 0x2ce322851b0a3a 0x174c1aa80e319b1 0x2d642c881b023e) (w 0x16742d08e2d19b5 0xe345c2803e823f 0x97c1de83b30d6a 0x179443183bb04b2)))) (q (q (q (w 0x82c08f80d50ba6 0x146c28e80b3036a 0x5f427e80b50a1e 0x43ec898714d6) (w 0x16c167807f0a62 0x19c01d86570c6a 0xc2f8803d08e6 0x17c400f80a0807f)) (q (w 0x19c0008038803f 0xec01f801f0a62 0x7e00185f1007a 0x14f201cc06901d5) (w 0x1a941d98b170972 0x2b9c6c780cf0d6a 0xa6c2b18ad901aa 0x6746ad88d88077))) (q (q (w 0x47441d8357167a 0x158c01d80d5019e 0x184a01dc29b04b6 0x102c14a87870bd2) (w 0xd8c52b83b10f12 0x16ec105846f0d5a 0x1f7c3eb88e10a12 0xc03e844d0076)) (q (w 0xee3ea87d3003e 0x1f422680390105 0xc3e987df0f7e 0x1f7a01dc7d50076) (w 0xee01d87d30096 0x35da01ec339010d 0xa6c12d803f8536 0x12f201ec03d13d6))))) (q (q (q (q (w 0x1d9468d83c90bbe 0xfc19c8da904c6 0xe3c286403f81b2 0x1c0446a86ab1036) (w 0x2d241e283488097 0xf441f3405b882a 0x16c2f0886310b2 0x384283407f8c8a)) (q (w 0x35ec6d4826309b6 0x55c1fe4083853a 0x30d426d81bb0e8a 0x35406c8d7f02a6) (w 0x12c322805b019e 0x3646bf807f0106 0x191402d80cf01aa 0x27ac01e803e8097))) (q (q (w 0x1f5201ec29b04b6 0x36402587d10d8e 0x17c43e9803d0f7e 0xee01d801f0006) (w 0x1aac01ec38f0b29 0x230c3fe403f8e66 0x1fe04887de80b7 0x35bc41385df09e9)) (q (w 0x361465185170dea 0x22c27c80668107 0x20e03380010106 0x1f7a043c62b0f9d) (w 0x20c01d40a18f92 0x149c024403b803e 0x78c57282868107 0x53420f86f307da)))) (q (q (q (w 0x25ec6c6820f14c2 0xbc46a1806d038e 0x2d652182388167 0x1a1c070c4bf0c49) (w 0xa1c101858d0b16 0xe3c59b80070e0e 0x2d4326829d01b2 0x1b406a80cf038e)) (q (w 0x1c3c14386f2800f 0x16543978735057e 0x244429b8811145a 0x5c405a829d000e) (w 0x35406c804b0166 0x350c03681c7019e 0x1c04176803e800f 0x35406c806d1486))) (q (q (w 0x2e43ea403f819e 0x17c400380d909fe 0x1ccc01e40079a86 0x9bc3b4876f057e) (w 0x1c19c8263145a 0x3642f8803f053a 0x1b40e380cf01aa 0x16542c68af0800f)) (q (w 0xaf439a87250c3a 0x2b7c11886b5166e 0x8445428c910402 0x364003821f031e) (w 0x1b40e38d4301aa 0x1e01d801f0006 0x5bc49e8d4f0fa1 0xecc045805900b6)))))) (q (q (q (q (q (w 0x102c0008d850a2e 0x1a041df87a90a1e 0x19c1c589110c1a 0xc00f803b000e) (w 0x4c1d540038f2e 0xfc46f783e50036 0x2b4426786d90dfe 0xb6a003c645091e)) (q (w 0xa6c1ab8d7b0c6e 0x7e2b185748027 0xda41c8823b09e5 0x203a01dcd850716) (w 0x186c2e58ca907de 0x30e4016819b0c32 0xa6c6e988d901de 0x8a445e403d8676))) (q (q (w 0x2c2c016403f8c8a 0xb61c5829b007a 0x325a01bc03704c5 0x250411187510dba) (w 0x145c629803711fe 0xf603380010ba2 0x42e880370e01 0x71c439403780ce)) (q (w 0xda4212850700d6 0x65c6bd873e8097 0xda43a080370096 0x19c0008d850722) (w 0x1ac21240378716 0xdc00f82cd007e 0x46c2839106d2 0x3a00fc38b00ce)))) (q (q (q (w 0x138c43840378732 0xf142d88ae88097 0x28c412e80ae80b3 0x37b202dc6450252) (w 0x4a2035c51d1702 0x29a045c86d0c3a 0x74a053c13f021a 0xbfc64240af830e)) (q (w 0x1f4c00180af0006 0x4ea057c7d50fb2 0xbfc09b88a900f6 0x213c09d40b38006) (w 0x215410b88a900f6 0xc3ea84a70236 0x11cc31a8a6b0f7e 0x1c8205ac067015e))) (q (q (w 0x1b441b4802f08f2 0x1bc43ba800719aa 0x1914247829b0446 0x46c3eb801313d6) (w 0x2d405780030002 0x2bc04887df00ce 0x11cc31a8a6b00ce 0xa003c067015e)) (q (w 0xbe3ea87bf00de 0x13f452f848f004d 0x1f7c4f580c50c8a 0x60414d84a70fae) (w 0x1f5403380910006 0x1f44003802f015e 0x1e03380af0002 0x1eba013caad02a9))))) (q (q (q (q (w 0x60441e81350016 0x1f542538007035e 0x4dc00140078006 0x400387d0805f) (w 0x1e3ec8067015e 0xbfc08480470271 0xcb2023c49d1726 0x46c690406f893a)) (q (w 0xa6c15e80190006 0xeac6f7804a8033 0x5cc20f805f18c6 0xfcc001811b11fe) (w 0x27ac2e887010dc6 0x17e00d851715a2 0x174400c8215000a 0x393404884590fbe))) (q (q (w 0x19c00385170536 0xf643df40058b0e 0x21542c380070a2e 0x16001811b000a) (w 0x4d41c189fd0f11 0x5e40818b79056a 0x18d400187d3093a 0xb3c0028587000e)) (q (w 0x11c3df401980ce 0xc00280190fa6 0x661da87de800b 0x1f4033800510fd) (w 0x160028587000e 0x8ea023c1010005 0x314c3ec87bf13d6 0xb401d40af800a)))) (q (q (q (w 0x1c001811b0f7e 0x19c04887df015e 0x1f7a003c7d3008e 0x11e033802d88fa) (w 0x1e003887f00cd 0x107c053850f05d5 0x4d43c487af00ea 0x18d40bc8103056a)) (q (w 0x1134001849d00ce 0x12745ef40a7800e 0x29c3ea844d0006 0x14c03340a7800e) (w 0xd542af4053814e 0x40c0c085270dee 0x1f443df87d50942 0x14c05380050006))) (q (q (w 0x3412029c00708e6 0x1274017830502b6 0x42417f800500fa 0x16003800300a6) (w 0x5e405984a10fa9 0x1c002800300a6 0x1e0818002800b 0x262017c05d00cd)) (q (w 0xc003802f02f2 0x19c002863503ea 0x10c61940078faa 0xbe00181090862) (w 0x2dd43a6839f001d 0xbe01780068087 0x2ecc0178b930085 0xc0038109089a))))))) (q (q (q (q (q (q (w 0x1e3ea806700ba 0x1c001849d00b9 0x4da003c7d500ce 0x2412017c1030942) (w 0xeb401080230b02 0x4d46178055001e 0x40c25085270706 0x18b444a8531109e)) (q (w 0x1b1c67c855b0fa2 0x213c293802f03ea 0x1c25085310c6a 0x1e03380050006) (w 0x116400380a100cd 0x58451b88d88043 0x3c428b8ad10f0a 0x1f1c14d80030236))) (q (q (w 0x1c3e9402f800a 0x1e1402f80de8087 0xc08d80430a2e 0x14e010800508b2) (w 0x176002829f0005 0xa029c0530f7d 0x1431a81f50996 0x14e02987d500ce)) (q (w 0x4e001811b0025 0xbf42408def1a8d 0x1bfc3528a7905ae 0x34a428b80130f0a) (w 0xa6c07885110f8e 0x34566405f800a 0x194561848b0762 0x189406f84470036)))) (q (q (q (w 0x1bfc1f987471502 0x19143e3829b0026 0x46c00285110076 0x136c0ed400d8006) (w 0xf401f8233186a 0x14001811b003e 0x145c67685d10c8a 0x33b438d809a8027)) (q (w 0x174428b8c510342 0x22c001811b0c8a 0x228400fc00501e6 0x14c00380188077) (w 0x19c44d87de8033 0x4006403d800e 0x1c01e86090086 0x122a006c06700a6))) (q (q (w 0x46c27486d900ca 0x432280050006 0xd9c1f4403f80ce 0x88c3ba803f19aa) (w 0x340cb8a0f1af6 0xf4288804301e2 0x182414d80050f8e 0x36033800700a6)) (q (w 0x1d242d680351779 0x1c041f988fd002e 0x1914270864908f6 0x1f843e380190a22) (w 0x3430480050236 0x1c02980030faa 0x17c017401780ce 0x18243ea80170002))))) (q (q (q (q (w 0x5e033800700a6 0x11c0af85d50181 0x5c29880430002 0x46c0298609001a) (w 0x1c03380050006 0x5e0588296801b 0x3c318823d1125 0xdf4005846b1152)) (q (w 0x13f40018a5f094e 0xb3c32280128017 0x1f540108043001a 0x1445087908027) (w 0xec03380430122 0x8200cc0050086 0x4c00c80a9003e 0x1200cc0430faa))) (q (q (w 0x4c3ef87d700b6 0x10c3ea80910032 0x2ea42ab401380ce 0x2c00b8355084e) (w 0x13f452f8187094e 0x4c00680030fbe 0x2e03380430122 0x1f5c02e8337004d)) (q (w 0x6602180670002 0x95c3ed88a10f11 0x297c27e80190016 0x4c0c3800d000a) (w 0x1c033887f0006 0x165ed87de8007 0x113424e8227020d 0x3a003c0030e26)))) (q (q (q (w 0x2e63d8397129a 0x14006c78d0fbd 0x14c434e836e8027 0x204a00fc0030033) (w 0x7a010c0030f72 0x38a41c4401f8c6a 0x4c3e987dd025e 0x4e00187df000a)) (q (w 0x8ac013c0030a95 0x2d343598667052e 0xbe001856708d2 0x31c0a5809504f5) (w 0x14201dc003022a 0x1a041c581250036 0x189c010401b80da 0x6b4010c5bb17a2))) (q (q (w 0x4c3cb403d8006 0xc34e84d0807f 0x18d400f8043951e 0x6fa01ec7df007a) (w 0xc14581df00e6 0x24401e87d2808f 0xc4421b403d8fbe 0xc167863500a3)) (q (w 0xc64662876680a7 0xdf4640805680b7 0xc940074057889a 0xdf46408c61009e) (w 0xc1538adb089a 0x1e22027c34d196a 0x1efc01dc0390076 0xfc0098053089a)))))) (q (q (q (q (q (w 0x1f7c00f87df007a 0x7c06987d4803f 0x18d4021403d8fbe 0x24d40868b0c8087) (w 0x11341b18c8100ae 0x7c02187de80a7 0xb3c028401f807a 0x3600f800c807b)) (q (w 0x7e00186610c7d 0xc0d680211011 0x10e24d801e8043 0xc1b740218042) (w 0x842f8801880a3 0xc00687df0086 0x6454787fa8033 0xf200cc00d0086))) (q (q (w 0xc00c87df0026 0xa9c02787de8027 0xc00680130f9a 0x4c24d88808027) (w 0x1f72009c7df089a 0x198421b400d801a 0x6600187df001a 0x3da010c0030c1d)) (q (w 0xd740d9403d8012 0x24bc1a38b7703d6 0x1fdc43c87c5054e 0x2400c8021007a) (w 0x38a400987d3007e 0x3600187df001a 0x4e00186610c75 0xeec00784c517dd)))) (q (q (q (w 0x127438187130c2e 0xc0d68847000e 0x1e3e987971042 0x3da00cc0030799) (w 0xb0419b801901b6 0xc0d6800d108e 0x132a003c0070f2e 0x1f543cb8003108e)) (q (w 0xd540ec4007800e 0x1bdc24a87d90043 0x1e24590817f1822 0x1c4c1b18cbd0206) (w 0x1f4c24e83311042 0x2a3c3fb403d800e 0x31740058296807f 0x12742268c7b001e))) (q (q (w 0x1bda005c7130662 0x1254010c1810042 0x13b405f87d90206 0x1f4c3ea849d0016) (w 0x1142005c007007a 0x9cc460403d8006 0x135c26d838510e6 0xd5c1ac8ced03f2)) (q (w 0x145c69488591b9a 0x10e001800d0c8a 0x14a40c084271239 0x129c5df84ed0776) (w 0x22842148788809f 0x13c34b87db0aba 0x2efc1dd81810a52 0x10c3ea84a709da))))) (q (q (q (q (w 0x1c00686570016 0xe14460400b8f2e 0x2dbc1ce85808087 0xc0d6800d0cae) (w 0xb6c0e18d8a809f 0x7bc02b405d85be 0xdf403c81f680af 0x1841158047001e)) (q (w 0x6b419284ad02f6 0x113401c87890006 0x2c00686570d32 0x1f4c3ea85870fb6) (w 0xe401787d88073 0x2f5a017c7d30fb6 0xe60018a570f02 0x17540918357146a))) (q (q (w 0x191420e824317c2 0x13c02b8666808f 0x116402387d90ace 0xc2f8800d035a) (w 0x2c01787d30faa 0x3b40b683ea805f 0x2c00687d5008f 0x391c19f404f805e)) (q (w 0x13c2f8802f0016 0x2a3c3e9402f8faa 0x8aa02bc02f009f 0xada02fc6bb0cb6) (w 0x7bc007805f0552 0x16941aa88ad066e 0x2dbc0d787ab17b2 0x6b400683710fb2)))) (q (q (q (w 0x2c02b87db0006 0x1f64269815e80af 0x15c0278371001a 0x185a017c00b005e) (w 0xbc3ee404f8006 0x1d843a580e0805f 0x218c40d85e30eea 0x72c0e186450916)) (q (w 0x2f43f982d705aa 0x15e001806d024a 0x34d40e3822f1581 0x17e03681cb090a) (w 0x15c0b880618fb2 0x19e2b48459001a 0xf140738ae106e9 0x17c0568d9b003a))) (q (q (w 0x1b40e584851a6a 0x1fb200ec0030c8a 0x19c3ea801d151e 0x15a422c800d00ae) (w 0x14c4418b64803b 0x14e3e98b4d171e 0x7202bc2550fa9 0x16a00ec7db00a6)) (q (w 0x1f64029c48500c6 0x74036864504ea 0x1ec42c8405b801a 0x12142ea818d093e) (w 0x16c01f405f8396 0x1fb4006801d00be 0xbc00e800d00be 0x35f458b403f8016)))))))) (q (q (q (q (q (q (q (w 0x27940fe81f9039e 0x2b441f9405b8006 0x2c7c02d85350096 0x122c051841d1226) (w 0x1b43228275011a 0x3400e844d00ae 0xbc01f87d30b0e 0xf1425d401d8016)) (q (w 0xd640fc803f9a0e 0x34322845917b2 0xf146cd404b8006 0x23f432f8a470786) (w 0x12c3ec40578c8a 0x21e4036848b008e 0x12e00680ed0a9e 0x364c694841d18b5))) (q (q (w 0x1b4450812504ea 0x19142a7804b00d6 0x2c00e80ed005e 0x307c02e400b801a) (w 0xc94173401d8e82 0xcc4389849d002e 0x5e00187d30f2a 0x1e5c017c0030a99)) (q (w 0x2c3e980170097 0x16e00587be802f 0x1f6202fca2f08ad 0x31c00182c7102e) (w 0x16c3ea87970006 0x129c02f4017802e 0x5c3cb80030cd6 0x15a00bc00d00b6)))) (q (q (q (w 0x1b424581fd0a26 0xb141a540578006 0xec3ea405f8006 0x16c3e9844d151e) (w 0x143c2da403b802e 0x11345478db30faa 0xec3e987d90fb6 0x16c02f80c7001a)) (q (w 0x2e001800b002e 0xee4f2844f1159 0xd8c29b89f108d9 0x6c1c586811222) (w 0x31c22c85690fb2 0x46c29884b30006 0x16c02f800b08e6 0x9b417b4063802e))) (q (q (w 0x38c56d86ef02d6 0x10fc40789f30a1e 0x13f40b7836308de 0x1f643ea801b0d02) (w 0x31c22c856904ee 0x2c0318003054e 0x2e00b805b00be 0x2fb42bf4017803e)) (q (w 0x195c263831306ee 0x2a006c003001a 0x11200dc7d3051e 0xc03b82c90516) (w 0x1c28b8dcc80b7 0x1e00586b10036 0xf54007805b0581 0x2c0d68661009e))))) (q (q (q (q (w 0x2c004827f0006 0xb02027c01b000e 0x6b4330804f001a 0x1a006c0030016) (w 0x1f64006801b10f2 0x5a003c00b0012 0x1e5a006c00b048e 0x1f5425286950612)) (q (w 0x3413f80030016 0x1f6a006c00b0012 0x2c358838b1392 0x2c3ea84a5002e) (w 0x1efc003801b001a 0x3c56d8334800f 0xa9c1a3874d068a 0xc0058007125e))) (q (q (w 0x1ee400184b0800f 0x1114019400b8b76 0x6141f089a6801b 0xc3dc817f0f0e) (w 0xb0c579822a802f 0x1e9c48b84690bce 0xc2dd8007110a 0xce00183d28037)) (q (w 0x6145ee812d0775 0xc2b383530f72 0x14b40db8036809f 0x19e444f82b70c52) (w 0x1ee419288670d9e 0x1eb447e40378006 0x643cb405b9416 0x10540068cbe8033)))) (q (q (q (w 0x197c2898a4706ca 0x68c1358c7711fa 0x191429885690fa2 0x3600180070fbe) (w 0xd8c0bc8cbd0109 0x160c44f850b06aa 0x18bc52781cb05b2 0x2dbc15b87d90532)) (q (w 0x18e00187b90b76 0xc7410080650f85 0x2cea032c0030396 0x6c13288850886) (w 0x18c0c680650fb2 0x1efc00385bb0f72 0x17c400c800d0006 0x7e45f0400d8f2e))) (q (q (w 0x10d432287d90486 0x3fc29887df0346 0xc00387db083a 0xc0d680ff07a6) (w 0x2f415087428037 0x21cc60f805d0d96 0x31dc58a8b170a26 0x68c51f8553163e)) (q (w 0x9420e85310fbe 0x17543ec40258fa2 0x169422185fb009e 0x135c3dc88670cf6) (w 0xc298869d0fb6 0x17ec1b281f2809f 0x1b6c2d287150e6e 0x1f4c0b980370dba)))))) (q (q (q (q (q (w 0x1c34e87db0fa2 0x31dc2a08d9f0a26 0x22843c48025009e 0x14c43ed801b083a) (w 0x1f4c00680070f7e 0x1c05b400d8f2e 0x2a006c7dd001a 0xcba005c003035a)) (q (w 0x1f4200dc0030f72 0x2c3ef4025800e 0xde01284e10017 0x2c001864500b5) (w 0xc01281ad006e 0x1c29881a28017 0x293c18880ca806f 0x135c01b85bb0f72))) (q (q (w 0xc005800d0236 0x15a402b87de806f 0x3400580370be2 0x3c1cc889e809f) (w 0x32c0db8631149e 0xc9429e850f0582 0x53c030405b8006 0xc443dc805b02e2)) (q (w 0x5d42f8811b0fa6 0xdc005800d004a 0x1efc001804f0b76 0x1a9400a87b28017) (w 0x1d143ec85f514ca 0x225c5f08863039e 0x16b40d08c4114da 0x279447e86450b5e)))) (q (q (q (w 0x14c40b187df0fb6 0x3400580250006 0x6e34e801a802b 0xc0d6853109ae) (w 0x193c127800e806f 0x227c192881f096a 0x2ee400d878914fe 0x46c29883b50fb6)) (q (w 0xdc00181ad000e 0xc9459087e4806f 0x6c5ee85c7036e 0x1c1da869d10ce) (w 0x135c00dc0030f72 0x32e2027c5310236 0x33cc01b405b94e2 0x340058025002a))) (q (q (w 0x1cec54980e680c3 0x14c0fd8b170dd2 0x10746cf895718ee 0x23c2b4806100da) (w 0x5401b804f0fb6 0xc006800b004a 0x249c258400b8f7e 0x6c4012400d8006)) (q (w 0xc00583f70fa6 0xaaa00ac7970f7e 0x131a01bc0030592 0x11410d800f0046) (w 0x6b419280370d76 0x4bc3ef40378006 0x1e22022c00b0006 0xdc257404f852a))))) (q (q (q (q (w 0x2c08d86610c7e 0xde00180070a62 0x1914006c3370019 0x14c0c6848480a7) (w 0x198a030c6450cc6 0x182029c64500a6 0x1c32b85310346 0x11400487d9006e)) (q (w 0x1f6c3df800b002a 0x11600182c0806f 0x18600181ad0cc2 0x17c429887b90d35) (w 0x1984030863b0006 0x18600180370016 0x137c60f8ad510e5 0x4f468d406389b2))) (q (q (w 0x1c7c38086d50686 0x35c0688acb0d4a 0xa04031853b0a26 0x13bc1578387071e) (w 0xc2ea841d1226 0x144c6da4063804a 0x35fc6d986330bf6 0x1a2432285d5083a)) (q (w 0x1f642ea80630c8a 0xdc00580610012 0xaca005c7bf002a 0xc06540158006) (w 0x18600182b6806f 0xcf2031c00301b9 0xc0cf40658006 0x1ae00182a680cf)))) (q (q (q (w 0x6da03cc0030551 0xc3dc407d8006 0x22e00180fe810b 0x7aa046c00305d1) (w 0xc03b408f8006 0x24600182f880ef 0x140204ac00305f5 0xc18340998006)) (q (w 0x28e001830a8137 0xca2053c0030649 0xc17740a98006 0x2be0018332815b) (w 0xd1a058c0030689 0xc1a740b38006 0x2de0018378816b 0x37fa05fc0030735))) (q (q (w 0xc46840c18006 0x32e001830e818b 0x3102067c0031549 0xc12540d38006) (w 0x36600181fc81ab 0x31a06dc0030699 0xc13240c78006 0x37e001840081bb)) (q (w 0x10b2070c00303f1 0xc21740e78006 0x3be001846881d7 0x120a078c003086d) (w 0xc24340f38006 0x3fe00182c681ef 0x1992080c003125d 0xc0e741078006))))))) (q (q (q (q (q (q (w 0x43600186668213 0x6b208ec0030cc1 0xc423411f8006 0x48e00184428243) (w 0xb12093c0030355 0xc21c41298006 0x4be001866a825b 0x1e8a09bc0030349)) (q (w 0xc08b41398006 0x4ee00183fa822f 0x1f2a09ec00304ed 0xc3f9413f8006) (w 0xe00181be828f 0x1f7c00580b50fa9 0x4e34a8012816b 0x820a5c00b0fa9))) (q (q (w 0x161c44a81030a4e 0x41c4ec40218942 0x52c0108a6b029b 0x1f6c3cb8019000e) (w 0x304403e837a8033 0x1284081852716ea 0x52c00c87d9169a 0x6601280010fa6)) (q (w 0x52c00c814d0fb9 0x17bc0ac40198f2e 0x302425082b1030a 0x6600c87da8043) (w 0xee1ab80d30075 0x33a0a6c14705bd 0x8041288ca7046a 0x16940e081f1115a)))) (q (q (q (w 0x1c06e8d2f0b3a 0x1a4c09c40dd8ace 0x1aac63487ba8273 0x210438086ff070e) (w 0x13740068df2829f 0x54e245856a801b 0x154034804f0005 0x340e081d502a6)) (q (w 0x47c02984e50c8a 0x2e8c2de83ba8007 0x8b42b0822b0afe 0x7940a786250282) (w 0x39407482d302ce 0x149c2c3811f01c6 0x54a027c17d06aa 0xe3c1518e1518d2))) (q (q (w 0x33d441282dd0bbe 0x340018593009e 0x47c02984e50c8a 0x149c09c87df004a) (w 0x2c040835906ae 0x1394322800d08e6 0x1f7c012811f00a6 0xe00c814b0272)) (q (w 0x3bc35980770df9 0xc0be87d90ace 0x1f7c08f805309ae 0x532001c14b0272) (w 0x34d40e3822f0076 0x15a40e5806d090a 0x3605a80190006 0xef426486430655))))) (q (q (q (q (w 0x216411580270776 0x122c06e85d30bce 0x159c0778b4d00da 0x94239800b0fb2) (w 0x6400180b5001a 0x1f4c43c80128007 0x52c001800714d6 0x24535400d8032)) (q (w 0x1c00680138fb2 0x18bc08640038006 0x1c06f80611942 0x882006c085023e) (w 0x38427284dd0656 0x1efc00187da8033 0x72c0a383188007 0x52c0908c84804f))) (q (q (w 0x5f4006403b8f2e 0x139a006c14b0fbe 0x34c0708753096e 0x2c24f85af0d52) (w 0x19146de88590eca 0xc5f083590baa 0x1c044f38aca809f 0x17543b2849f0b5e)) (q (w 0x340278be106b2 0x5da006c03b0006 0x8c4372831b1456 0xac60f83b308ea) (w 0xae1ac83570bb6 0x312006c00d0fb1 0x6a40dc822b00f2 0x276c3ef87890306)))) (q (q (q (w 0x8c65083630076 0x47c2bf83d706fe 0x434001814b000e 0x8aa011c00d0ace) (w 0x307c16c403b80f2 0x1f4427284dd1a16 0xc322800711fa 0x35446482990382)) (q (w 0x195c2e78225045a 0x4342d283d70046 0x47c00685670afe 0x271a006c0030be2) (w 0x1e5c3ec85d506da 0x8e00680030296 0x15a401180270fb1 0xda011c00d0006))) (q (q (w 0x149c09d8bc90c62 0x21470c8020804f 0x365a027c18b0942 0x13c3c44053881e) (w 0x3445087df0f2e 0x2c001814b0046 0x5dc34f8aca809f 0x9f438040798dc6)) (q (w 0xb5409240b58502 0x1b7c32581770c4a 0x105c3528a390e8a 0x70c3808e3d0322) (w 0x14c54288a50392 0x14e03c806d016a 0x1f7c0428311004d 0x8c027811b0012)))))) (q (q (q (q (q (w 0x14a013c14b001a 0x1232027c0790e9e 0x174c6d385f30bea 0x9d4431881b0102) (w 0x40c48340538c8a 0x60434b8789139e 0x195c31a87970942 0x34402740b58be2)) (q (w 0x19638f8064809f 0x1b40298357009d 0x159c01288a1016a 0x2c2b480230b0e) (w 0x9c0a5800d08e6 0x243ee400d8006 0x29aa006c00d0046 0x4a011c00d000e))) (q (q (w 0x3b43e8844113e6 0x7c04c8797009a 0x52c00580070046 0xc9c3e9400b801a) (w 0xc006800b0046 0x62c25080208007 0x44c0f680408017 0x140c66b88f7001e)) (q (w 0x29c40f88e1010a 0x1efa006c1830a4e 0x7e02f80038006 0x3c0f48ab70455) (w 0x182010c06b014e 0x2c456d402380fa 0x960018101011e 0x8e001806b0045)))) (q (q (q (w 0x44408580b3001d 0x11cc5354025804a 0x2c404e4027800e 0x4543cb80b701fe) (w 0x10600180270fa6 0x36c0428adb0041 0xc03580850046 0x1f7c0d180568043)) (q (w 0x10400385690042 0x863ea801f0fa6 0x227c00786290125 0x29400d80230cf2) (w 0x10408d80a7010a 0x19200dc69d0006 0x197c6de8315162a 0x19145f08db313ca))) (q (q (w 0xa0c00d87df0346 0x1f5401085f10baa 0x31c3ec87d3000e 0x2b6a003c01f0006) (w 0x1ac0be8083027a 0x31c3e98007003e 0x92003c0270006 0xc003810100d6)) (q (w 0x5940a180708007 0x5ec089809700e6 0x49c1ef8132800f 0x40c01980a702f2) (w 0x2c84037401b8242 0x1f4c3cb88210206 0xab4380401f8fa2 0x29fc55740219692))))) (q (q (q (q (w 0x21401c85090047 0x113434f80030fa2 0x1c00840258fa2 0x206c3a2850f0d4a) (w 0x1e0538a6d112e 0x135c2d988dd155d 0xd5c1ac80e10042 0xe43c48a7f000e)) (q (w 0x1f44226869f1692 0x943ef86450826 0x2aba008c0030fae 0x8600180850a12) (w 0x27942d88109000d 0x2b4c29a865f11fa 0x15b2003c6451036 0xd8c19b85ed1886))) (q (q (w 0x138c26d86fb155e 0x1c1ac80e109ae 0x5c43c480210fbe 0x2b4226801102de) (w 0x1efc3e887d30fb6 0x1f54001801f0fae 0x460938014800f 0x44007810f0195)) (q (w 0x560358129022e 0x5400fc0ad0f2d 0x1c3ea87d3005e 0xc8c00240078006) (w 0xd8c38184d70fae 0x1600187970662 0x135c19b80f50045 0x1f5c3228aa713a2)))) (q (q (q (w 0xc3e987d1089a 0x8402887de8043 0x1a743e887d3000a 0xd82002c0070be2) (w 0x10ac296809f134e 0x48c0c68614800f 0x1f7c04280330152 0x360c57180808043)) (q (w 0x241405f80208047 0xc3eb87d50116 0x1df42ec86d88043 0x68c3a0876b010a) (w 0x14f459a84d709c2 0x1f5422c82410eaa 0xd2012c0030fae 0x191457184610cbe))) (q (q (w 0x1f5422c87df0346 0x3222013c0030fae 0xc04280170d3a 0x1a743678060802f) (w 0x26ec00385a5031a 0x5c26b889f1576 0x4c4013808511c2 0x32f43c480ab05c2)) (q (w 0x5e408180a7120a 0x1f543df87d70042 0x1e0018797000a 0x24143ea85390691) (w 0x36410440178006 0x2aec4dd8c771b3e 0x29bc01280170a76 0xc3eb87d5120a))))))))) (q (q (q (q (q (q (q (w 0x137c29a805a802f 0xc416e40218a32 0x111437385fd057e 0x248c11b80670c46) (w 0x8406b8abb1376 0x1f5400380ad002e 0xc00287d70f7e 0x1f5c05f80c0800f)) (q (w 0xb3c3cb80ff0006 0x5c0568014802f 0xc00380050faa 0xd644a040058fa6) (w 0x389a003c81b10b2 0x29a40bb8c3b01a2 0x176200bc3b30dca 0xc3eb402186d6))) (q (q (w 0x1f4448280f6804b 0x4744cf80250fbe 0x214a013c003000a 0x45c04a80cb024e) (w 0x9c3e9402f823a 0x47407880278faa 0x843444031800a 0x862ea890909ae)) (q (w 0xd643808b150a7d 0x16ac2d4802106ae 0x862b1841d0ae6 0x3cc26b8535063d) (w 0x17542b985a50042 0x24143df87db0ac6 0xbc04287d90fa2 0x9408e8b7d0012)))) (q (q (q (w 0x1401387d30062 0x7a010c7d50006 0xc0108005020e 0x7c4cb8004804f) (w 0x1f5400180270042 0x22c07840058fa6 0x7c0a48004803f 0x3524070401f8fbe)) (q (w 0x216432e835707ba 0x158c00285171036 0x7e012801f0043 0x1f740108c950141) (w 0x145c239801f0fae 0x2ba00fc003000a 0x9e10c81370076 0x324007812b0079))) (q (q (w 0xc013807b00ea 0xf6c002400f8fb2 0x1e5c3ed800f004f 0xb2007c01f0116) (w 0x1400787dd008e 0x7e1aa881a801f 0x4a40ee835f05e9 0x2443ef402f815e)) (q (w 0x11cc04380318252 0x181409480f08067 0x20343e6800508e6 0xce002800f0066) (w 0x24c201ac12916d1 0x1f6405780a30516 0x1ac32b8005006a 0x1efc3ed80030252))))) (q (q (q (q (w 0xcc32b8699001e 0x47407887de801f 0x11cc10387d1001e 0x4741724033800a) (w 0x2c643ec4035801e 0x3c0048005006a 0x7c4434027804e 0x1f5c3df87d900d6)) (q (w 0x47400480050a2e 0x9c019800f0006 0x7e0c68060801f 0x14013c07f0fb9) (w 0xce00285230fa2 0x191467680210085 0x98407084db09ae 0x1f5c28b88591036))) (q (q (w 0x860018033000a 0x11bc2d28cb710bd 0xcdc0de88ad0052 0x4bc07580a3015e) (w 0x843df806b01fe 0xd5413080e109ae 0x1f6c3cb881b10b2 0x1a64002800f0a2e)) (q (w 0x8600180330cae 0xd8c460819915e9 0x12cc2388385170e 0x135c26d84e304c2) (w 0x1f5c06c881b10b2 0x145c23980210236 0xc0198005001e 0x86002847314d6)))) (q (q (q (w 0x12a469c812d0f7d 0xc3eb80090fb2 0x221c1af80ae8053 0x21e43df806b0202) (w 0x1f5c3ec80290f2e 0x84004800f000a 0x2b243ec400f8006 0x84004800f0fa2)) (q (w 0x101a007c0050a2e 0x22dc2a24021883a 0x191428b8d0b153e 0x8406940298b4e) (w 0x169c28b881b115a 0x3c0198005004a 0x8401480248043 0x86019800f000a))) (q (q (w 0x84004833f0009 0xba002c00f0be2 0x1f52007c01116ee 0x328c33b4005800a) (w 0x33a008ca150ac6 0x864ff83c50bd6 0x1902007c06b001d 0x4a401b4029823a)) (q (w 0x2ec3ef402f80d6 0xd5c39f4033800a 0x16400285310102 0xd62b183dd0c8a) (w 0x1f4201bc1cd0009 0xd400c403982d2 0xdac6c183590bda 0x9400285310046)))))) (q (q (q (q (q (w 0x1efa00cc033006e 0x12200ac019002a 0x1b6429383550b0e 0x1dd428f817d0046) (w 0x360c2f687150eb6 0x14c43df8015120a 0x2b8c3228019000a 0xc01b80250066)) (q (w 0x54200ac7db0fa6 0x1dc11583bb028a 0x22430985e70bca 0x10cc2fb8bf3049a) (w 0x660018189052a 0x3e2019c5b11b29 0x145358181094e 0x5401ac79708e6))) (q (q (w 0x643c440378116 0x38401f805500d2 0xe143ec8bd906b2 0x1f2429884fd06e2) (w 0x1914002800108e6 0x9c00cc0ed0a9e 0x542398a6b0f7e 0x1f4201dc0370252)) (q (w 0x52013c001004e 0x3c3df40198032 0xec01387d10032 0x1f7401b80150002) (w 0x660138014801f 0x9e00a8d390049 0x1c4f2871d1159 0x2302003c015019e)))) (q (q (q (w 0xb6c28d847906d2 0xd5c1508ad10eca 0x7fa003c015000e 0x70c5558077003e) (w 0x2e7c318800704a2 0x1427e83850f2e 0x1e01380150c8a 0x187c1d28d0f04cd)) (q (w 0xf742bc8aed040a 0x16cc0c9865f0d6e 0x429887bf000e 0x54012800f000a) (w 0x132a003c0190c8a 0x14003879701fe 0x1e00a847314d6 0x4fc03082450379))) (q (q (w 0xe14368801c803f 0x153c00284fd00da 0x7600a802501da 0x2bb4683861f1bd9) (w 0x740c9865f07ba 0x191400280010a62 0x5401280ed0a9e 0x540088024803b)) (q (w 0x7600e87be8023 0x7e001801f02a9 0x36fc68380e30a9d 0x7c19b807713ca) (w 0x5f400884fd0fb2 0x1ac00280010a62 0x54036848b0da2 0x1c535801d004a))))) (q (q (q (q (w 0x3c00a84730032 0x9c400240078fba 0xc343e8400f800e 0x26c252800f0026) (w 0x1a5400a84730052 0x1efa007c005000e 0x5401286b11a72 0x52008c00f000e)) (q (w 0x1f64012836b0d02 0x22cc33a87d10f2e 0x2400780110202 0x1e3ed8005000e) (w 0x1e5a007c19313ed 0x732008c7df0036 0x27343e98011019a 0x1d940028025000e))) (q (q (w 0x1c2ea80251406 0x343c440158f7e 0x1f7c01c890513b6 0x1400387d30022) (w 0x3601880150006 0x1c0068a4d0f7d 0x2eac09a4011804a 0x40c44a89050706)) (q (w 0x128462287d10302 0xc00287df0f2e 0x176407d8700802b 0x14c40428e1900f2) (w 0x14012800f0fbe 0x1c5c568400f800e 0x105c042800f0152 0x1b46cd87f10b6e)))) (q (q (q (w 0x1f6401c8311120a 0x5408d86350fbe 0x14c401280070022 0xc00287d3001a) (w 0x13431c400d8f7e 0x343ef87dd1086 0x182006c0050a62 0x2e45c5818d010a)) (q (w 0x942b1806b0fbe 0x17c408c800d000a 0x12c08d82cf000e 0x3600287d3001a) (w 0x61c07e86210089 0x1404587970942 0x3c0158022801f 0xcdc0e68d670066))) (q (q (w 0x1efc2d3849f115a 0x191400285310fae 0x46001800d000e 0x1e5c482800b0209) (w 0x2a3c3e880070fb2 0x172005c003000a 0x64c0318c1f017a 0x1d04361823f159e)) (q (w 0x1f440198d671c2a 0x342c00287bf151e 0x2a9c54f86450b4e 0x1c0068011004a) (w 0x359c06b8016802b 0x14c43df80390066 0x169c6858b27000a 0x54003800d0c8a))))))) (q (q (q (q (w 0x3a008c011004a 0x17c400281190236 0x22b419b82cf000e 0x2a007c0070b4e) (w 0x17c400281190236 0x175400782cf000e 0x22b424f84d7066e 0x3401285a711fa)) (q (w 0x7a005c011000e 0x2c3e9400d950e 0xd2007c02d0017 0x4600586350116) (w 0x1400085310041 0x169c322843b1a16 0xc5c003800b001e 0x169c45680ed0a9e))) (q (q (w 0x1efc005800f000e 0x32008c0250022 0x1400087d102fa 0x135c54f83370016) (w 0xc003800f154e 0xba000c011004a 0x942d388ad066e 0x36000800f000e)) (q (w 0x30a008c12f0f2d 0x7c0308189031a 0x440358007000a 0x135c54f83370002) (w 0x3c0068025154e 0xd8c2604001800e 0x13f45ef847101ce 0x3600284a5000e)))) (q (q (q (w 0x1f743e8811d1735 0x2c00285230fbe 0x43ee400f8002 0x4654f80068003) (w 0x474007800d0fad 0x2b7a006c0030002 0x19743b280cf046a 0x4c2d380110baa)) (q (w 0x1c00584730fae 0x343df800f0006 0x1f5c52686b0801b 0xc0008007001a) (w 0x39243ef400d8f7e 0x40400580050a46 0x2b7a002c00d0002 0x2a7c19b808d031a))) (w 0x1f5c2d3800d0002 0x1f640018005000e 0x10012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h116 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4144,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z192 u100 100),Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 Z3225 63)⟩,⟨(R u79 Z544 79),Z1429,(R u78 Z2370 78),Z3524⟩,⟨(R u79 Z810 79),(R (R Z1761 u97 97) u100 100),(R (R Z2591 u116 116) u122 122),Z3854⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1050 21),(R u36 Z2030 36),(R u57 Z2927 57)⟩,⟨(R u79 Z343 79),(R u57 Z1248 57),Z2256,Z3318⟩,⟨Z570,(R Z1470 u157 157),Z2409,Z3604⟩,⟨(R Z906 u17 17),(R (R Z1814 u97 97) u100 100),(R (R Z2645 u116 116) u123 123),Z3933⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),(R u57 Z2067 57),(R (R Z3104 u116 116) u122 122)⟩,⟨(R u10 (R u1 Z415 1) 10),Z1316,(R u37 Z2290 37),Z3413⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1524 u14 14) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨Z936,(R u37 Z1907 37),Z2793,Z4054⟩⟩,⟨⟨Z155,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u10 Z484 10) u14 14),Z1369,Z2341,Z3472⟩,⟨(R u79 Z766 79),(R (R Z1601 u96 96) u127 127),Z2488,Z3767⟩,⟨Z969,Z1958,(R u63 Z2824 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,Z2009,Z2894⟩,⟨(R u78 Z287 78),Z1214,Z2207,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z548,Z1436,(R u78 Z2374 78),Z3547⟩,⟨(R u78 Z818 78),(R u36 Z1772 36),Z2607,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1066 85),Z2046,(R u121 Z2940 121)⟩,⟨Z353,(R u121 Z1268 121),Z2265,Z3323⟩,⟨Z598,(R u85 Z1482 85),(R u79 Z2417 79),Z3611⟩,⟨Z922,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2765,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1110 85),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R u65 Z449 65),(R (R Z1338 u74 74) u122 122),(R u101 Z2310 101),Z3424⟩,⟨(R u78 Z700 78),(R u78 Z1536 78),Z2472,Z3668⟩,⟨Z944,(R u37 Z1913 37),Z2797,Z4058⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1159 85),(R Z2164 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z520,Z1378,(R Z2353 u14 14),Z3491⟩,⟨(R u79 Z774 79),(R u36 Z1725 36),Z2541,Z3810⟩,⟨Z979,(R u37 Z1969 37),Z2842,Z4122⟩⟩⟩,⟨⟨⟨Z35,Z1036,Z2019,(R Z2907 u116 116)⟩,⟨(R u78 Z293 78),Z1221,(R Z2219 u123 123),Z3302⟩,⟨(R u79 Z555 79),(R Z1445 u96 96),Z2383,Z3553⟩,⟨Z895,Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1078 21),Z2053,(R u121 Z2944 121)⟩,⟨(R Z377 u136 136),(R u121 Z1280 121),(R Z2273 u100 100),Z3328⟩,⟨Z611,(R u85 Z1490 85),Z2435,Z3635⟩,⟨Z926,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2770,Z4026⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨(R u10 Z463 10),Z1352,(R u101 Z2320 101),Z3430⟩,⟨(R u78 (R Z720 u74 74) 78),(R u78 Z1546 78),Z2479,Z3703⟩,⟨Z954,(R u101 Z1934 101),(R Z2804 u117 117),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z172,(R u85 Z1169 85),(R (R Z2169 u74 74) u122 122),Z3192⟩,⟨Z532,(R Z1390 u123 123),(R u78 Z2359 78),Z3500⟩,⟨Z795,Z1729,Z2560,Z3817⟩,⟨(R Z983 u81 81),(R u37 Z1973 37),Z2859,Z4130⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z1040 u116 116),(R u36 Z2024 36),(R u57 Z2923 57)⟩,⟨Z332,Z1235,Z2250,(R (R Z3313 u96 96) u127 127)⟩,⟨Z562,(R u21 Z1456 21),(R u63 Z2390 63),Z3598⟩,⟨Z899,Z1809,Z2639,Z3929⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1085 21),(R Z2060 u100 100),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z404,(R u10 Z1296 10),(R u37 Z2281 37),Z3380⟩,⟨(R Z615 u74 74),Z1507,Z2450,Z3644⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),(R Z2778 u53 53),Z4041⟩⟩,⟨⟨Z149,(R u21 Z1140 21),Z2117,Z3166⟩,⟨(R u10 Z475 10),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3449⟩,⟨(R u79 Z757 79),(R u63 Z1571 63),Z2484,Z3749⟩,⟨(R Z959 u17 17),(R u101 Z1938 101),Z2813,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨Z179,Z1182,Z2188,(R Z3206 u122 122)⟩,⟨(R u79 Z539 79),Z1422,Z2366,Z3506⟩,⟨(R u79 (R u78 Z804 78) 79),Z1756,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3822⟩,⟨Z992,(R u101 Z1986 101),Z2875,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4146,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z2887⟩,⟨(R Z193 u100 100),Z1201,Z2198,(R u63 Z3227 63)⟩,⟨(R u79 Z545 79),Z1430,(R u78 Z2371 78),Z3525⟩,⟨(R u79 Z812 79),Z1765,(R Z2592 u122 122),Z3866⟩⟩,⟨⟨(R u65 Z65 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2031,(R u57 Z2928 57)⟩,⟨(R u79 Z344 79),(R u57 Z1251 57),Z2259,Z3319⟩,⟨(R u10 Z576 10),(R u85 Z1475 85),(R u79 Z2412 79),Z3606⟩,⟨(R Z908 u17 17),(R u36 Z1819 36),(R Z2646 u123 123),Z3936⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),(R u57 Z2070 57),Z3105⟩,⟨(R u1 Z417 1),Z1325,(R Z2299 u173 173),Z3415⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1526 u14 14) u32 32),Z2462,Z3663⟩,⟨Z941,(R u37 Z1908 37),Z2794,Z4055⟩⟩,⟨⟨(R u36 Z156 36),(R Z1154 u151 151),Z2144,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z512,Z1372,Z2343,Z3473⟩,⟨(R u79 Z771 79),Z1712,(R u57 Z2490 57),Z3769⟩,⟨Z970,(R u37 Z1959 37),(R Z2829 u53 53),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4163,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z2011,Z2900⟩,⟨(R u78 Z288 78),Z1215,Z2211,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z550 79),Z1440,(R u78 Z2375 78),Z3548⟩,⟨Z821,(R u36 Z1773 36),Z2610,Z3909⟩⟩,⟨⟨(R Z87 u74 74),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2047,(R u121 Z2941 121)⟩,⟨Z370,(R u121 Z1271 121),Z2268,Z3325⟩,⟨Z600,(R u85 Z1484 85),(R u79 Z2421 79),Z3612⟩,⟨Z923,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2766,Z4023⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1111 85),(R Z2086 u33 33),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z450 65),(R (R Z1339 u74 74) u122 122),(R u101 Z2313 101),Z3425⟩,⟨(R u78 Z705 78),(R u78 Z1543 78),Z2473,Z3670⟩,⟨Z945,(R u37 Z1914 37),Z2799,Z4061⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1166 85),(R (R Z2166 u74 74) u122 122),Z3186⟩,⟨Z521,Z1381,(R Z2354 u14 14),Z3493⟩,⟨(R u79 Z775 79),(R u36 Z1726 36),Z2547,Z3811⟩,⟨Z980,(R u37 Z1970 37),Z2851,Z4124⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1037 u116 116),Z2020,(R Z2908 u116 116)⟩,⟨(R Z296 u69 69),Z1224,(R Z2220 u123 123),Z3304⟩,⟨(R u79 Z556 79),(R Z1446 u96 96),(R u63 Z2385 63),Z3557⟩,⟨Z896,Z1785,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3923⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1080 21),Z2057,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z400,(R Z1282 u81 81),(R Z2274 u100 100),Z3351⟩,⟨(R Z612 u74 74),(R u85 Z1493 85),Z2437,Z3639⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z4030⟩⟩,⟨⟨Z139,(R u21 Z1130 21),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨(R u10 Z469 10),Z1353,(R u101 Z2322 101),Z3441⟩,⟨(R u78 (R Z722 u74 74) 78),(R Z1548 u96 96),Z2480,Z3742⟩,⟨Z955,(R u101 Z1935 101),Z2806,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z173,(R u85 Z1170 85),Z2170,Z3193⟩,⟨(R Z533 u15 15),(R Z1391 u123 123),Z2361,Z3501⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1732,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3818⟩,⟨(R Z985 u81 81),(R u37 Z1974 37),Z2862,Z4131⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1041 u116 116),Z2025,(R u57 Z2924 57)⟩,⟨Z333,(R u57 Z1239 57),Z2252,(R (R Z3314 u96 96) u127 127)⟩,⟨Z565,(R u21 Z1458 21),(R u63 Z2394 63),Z3599⟩,⟨Z900,Z1810,(R (R Z2641 u116 116) u123 123),Z3930⟩⟩,⟨⟨(R u1 Z103 1),(R Z1102 u150 150),(R Z2062 u100 100),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z405,(R u10 Z1305 10),(R u37 Z2284 37),Z3384⟩,⟨(R Z617 u74 74),Z1518,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R Z931 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2790,Z4042⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1141 21),(R u10 Z2124 10),Z3168⟩,⟨(R u10 Z479 10),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3469⟩,⟨(R u79 Z760 79),(R (R Z1574 u15 15) u32 32),Z2485,Z3752⟩,⟨(R Z962 u17 17),(R u101 Z1939 101),(R u63 Z2814 63),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z181,Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨Z541,Z1423,Z2367,Z3517⟩,⟨(R u79 (R u78 Z805 78) 79),Z1757,Z2586,Z3823⟩,⟨Z995,(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z2888⟩,⟨(R (R Z272 u5 5) u14 14),(R Z1203 u32 32),Z2201,(R u63 Z3231 63)⟩,⟨Z546,Z1434,Z2372,Z3545⟩,⟨(R u78 Z814 78),(R u36 Z1770 36),(R (R Z2593 u116 116) u122 122),Z3868⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1060 85),Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z346 79),(R Z1256 u17 17),Z2261,Z3321⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1478 85),Z2413,Z3608⟩,⟨Z920,(R u36 Z1822 36),Z2753,Z3938⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z446 65),(R Z1336 u122 122),(R u101 Z2304 101),Z3417⟩,⟨(R u78 Z654 78),(R u78 Z1532 78),Z2467,Z3665⟩,⟨Z942,(R u37 Z1910 37),Z2795,Z4056⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1156 85),Z2145,(R (R Z3182 u64 64) u190 190)⟩,⟨Z515,Z1373,Z2346,Z3475⟩,⟨(R u79 Z772 79),(R u36 Z1723 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773⟩,⟨Z971,(R u37 Z1960 37),Z2838,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1026,(R u36 Z2016 36),Z2901⟩,⟨(R u78 Z290 78),Z1218,Z2214,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R Z1441 u96 96),Z2376,Z3550⟩,⟨Z883,(R u36 Z1774 36),Z2613,Z3910⟩⟩,⟨⟨Z88,Z1076,Z2051,(R u121 Z2942 121)⟩,⟨Z373,(R u121 Z1274 121),(R Z2270 u100 100),Z3326⟩,⟨Z601,(R u85 Z1487 85),(R u79 Z2426 79),Z3613⟩,⟨Z924,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2767,Z4024⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1112 85),(R u121 Z2093 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z455 u74 74),(R (R Z1340 u74 74) u122 122),(R u101 Z2316 101),Z3427⟩,⟨(R u78 (R Z718 u74 74) 78),Z1544,Z2474,Z3689⟩,⟨Z946,(R u101 Z1932 101),(R Z2802 u117 117),Z4062⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1167 85),(R (R Z2167 u74 74) u122 122),Z3187⟩,⟨Z522,Z1384,Z2356,Z3495⟩,⟨(R u79 Z776 79),(R u36 Z1727 36),Z2548,Z3813⟩,⟨Z981,(R u37 Z1971 37),(R (R Z2856 u117 117) u127 127),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1038 u116 116),(R u36 Z2022 36),(R Z2910 u116 116)⟩,⟨(R (R Z326 u5 5) u15 15),Z1227,(R Z2221 u123 123),Z3307⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),Z2387,Z3559⟩,⟨Z897,(R Z1791 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3924⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1081 21),(R Z2058 u100 100),Z3052⟩,⟨Z401,Z1288,(R Z2275 u100 100),Z3372⟩,⟨(R Z613 u74 74),Z1496,Z2439,Z3641⟩,⟨Z928,(R u101 Z1889 101),(R Z2776 u53 53),Z4032⟩⟩,⟨⟨Z141,(R u21 Z1131 21),(R u121 Z2106 121),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u10 Z473 10),Z1355,Z2325,Z3445⟩,⟨(R u78 (R Z723 u74 74) 78),Z1553,Z2482,Z3746⟩,⟨Z956,(R u101 Z1936 101),(R u63 Z2811 63),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z175,(R u85 Z1171 85),Z2183,Z3199⟩,⟨(R Z534 u15 15),(R Z1392 u123 123),(R u78 Z2362 78),Z3503⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R Z1737 u33 33),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩,⟨Z989,(R Z1983 u167 167),Z2863,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1044 21),(R u36 Z2028 36),(R u57 Z2925 57)⟩,⟨(R u79 Z334 79),(R u57 Z1242 57),Z2253,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u10 Z566 10),(R u21 Z1461 21),(R u63 Z2399 63),Z3601⟩,⟨Z901,Z1811,(R (R Z2642 u116 116) u123 123),Z3931⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1103 85),(R Z2063 u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3385⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1521 u14 14) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649⟩,⟨(R Z932 u81 81),Z1905,Z2791,Z4047⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1142 21),(R u10 Z2126 10),Z3178⟩,⟨(R (R u10 Z480 10) u14 14),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2335,Z3470⟩,⟨(R u79 Z762 79),(R u79 Z1591 79),Z2486,Z3756⟩,⟨Z967,(R u101 Z1941 101),(R u63 Z2815 63),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z184,Z1189,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z542,Z1424,(R u78 Z2368 78),Z3519⟩,⟨(R u79 (R u78 Z807 78) 79),Z1758,(R (R Z2588 u116 116) u122 122),Z3824⟩,⟨Z1001,(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4152,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1017,(R u101 Z2000 101),Z2893⟩,⟨(R u78 Z284 78),(R Z1206 u32 32),Z2205,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z547,Z1435,(R u78 Z2373 78),Z3546⟩,⟨(R u78 Z816 78),(R u36 Z1771 36),Z2594,Z3902⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1062 85),Z2045,(R u121 Z2939 121)⟩,⟨(R Z349 u69 69),(R u121 Z1265 121),Z2262,Z3322⟩,⟨Z597,(R u85 Z1481 85),(R u79 Z2415 79),Z3610⟩,⟨Z921,(R u36 Z1825 36),Z2764,Z4018⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1109 85),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),(R (R Z1337 u74 74) u122 122),(R u101 Z2307 101),Z3420⟩,⟨(R u79 Z656 79),Z1533,Z2468,Z3666⟩,⟨Z943,(R u37 Z1911 37),Z2796,Z4057⟩⟩,⟨⟨Z158,(R u85 Z1157 85),Z2154,(R (R Z3183 u58 58) u190 190)⟩,⟨Z516,Z1375,(R Z2351 u14 14),Z3488⟩,⟨(R u79 Z773 79),(R u36 Z1724 36),(R u121 Z2516 121),Z3774⟩,⟨Z972,(R u37 Z1961 37),Z2839,Z4121⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1029,(R u36 Z2017 36),(R Z2906 u116 116)⟩,⟨(R u78 Z291 78),Z1220,(R Z2217 u123 123),Z3301⟩,⟨Z554,(R Z1442 u96 96),Z2382,Z3551⟩,⟨Z894,(R u36 Z1775 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1077 21),Z2052,(R u121 Z2943 121)⟩,⟨(R Z375 u136 136),(R u121 Z1277 121),(R Z2271 u100 100),Z3327⟩,⟨Z610,(R u85 Z1488 85),(R Z2429 u127 127),Z3632⟩,⟨Z925,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2768,Z4025⟩⟩,⟨⟨(R u65 Z129 65),Z1128,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨(R u10 Z462 10),Z1341,(R u101 Z2317 101),Z3428⟩,⟨(R u78 (R Z719 u74 74) 78),(R u78 Z1545 78),Z2478,Z3697⟩,⟨Z953,(R u101 Z1933 101),(R Z2803 u117 117),Z4063⟩⟩,⟨⟨Z162,(R u85 Z1168 85),(R (R Z2168 u74 74) u122 122),Z3188⟩,⟨Z528,(R Z1389 u123 123),Z2358,Z3496⟩,⟨Z777,(R u36 Z1728 36),Z2551,Z3816⟩,⟨Z982,(R u37 Z1972 37),(R (R Z2858 u117 117) u127 127),Z4129⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z1039 u116 116),(R u36 Z2023 36),(R Z2911 u116 116)⟩,⟨(R u79 Z331 79),(R Z1230 u96 96),(R Z2222 u123 123),(R (R Z3312 u96 96) u127 127)⟩,⟨Z558,(R u21 Z1452 21),(R u63 Z2388 63),Z3560⟩,⟨Z898,Z1808,Z2636,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1083 21),(R Z2059 u100 100),Z3097⟩,⟨Z403,(R u10 Z1294 10),(R u37 Z2278 37),Z3376⟩,⟨(R Z614 u74 74),Z1500,Z2444,Z3642⟩,⟨Z929,(R u101 Z1891 101),(R Z2777 u53 53),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1133 21),(R Z2112 u97 97),Z3158⟩,⟨(R u10 Z474 10),Z1358,Z2329,Z3446⟩,⟨(R u79 Z756 79),(R u63 Z1566 63),Z2483,Z3747⟩,⟨(R Z957 u17 17),(R u101 Z1937 101),Z2812,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨Z178,Z1180,Z2185,(R Z3205 u122 122)⟩,⟨(R Z538 u15 15),(R Z1393 u123 123),(R u78 Z2365 78),Z3505⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩,⟨Z990,(R u101 Z1985 101),Z2869,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1046 21),(R u36 Z2029 36),(R u57 Z2926 57)⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),Z2255,Z3317⟩,⟨(R u10 Z567 10),(R u21 Z1464 21),(R Z2404 u15 15),Z3603⟩,⟨(R Z904 u17 17),(R (R Z1813 u97 97) u100 100),(R (R Z2644 u116 116) u123 123),Z3932⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1104 85),Z2064,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1315,(R u37 Z2287 37),Z3412⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1523 u14 14) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z934 u81 81),(R u37 Z1906 37),Z2792,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1143 21),(R u10 Z2135 10),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u10 Z481 10) u14 14),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2340,Z3471⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),Z2487,Z3765⟩,⟨Z968,Z1957,(R u63 Z2823 63),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R Z189 u100 100),Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨(R u79 Z543 79),Z1428,Z2369,Z3521⟩,⟨(R u79 Z808 79),(R (R Z1760 u97 97) u100 100),(R (R Z2589 u116 116) u122 122),Z3825⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
