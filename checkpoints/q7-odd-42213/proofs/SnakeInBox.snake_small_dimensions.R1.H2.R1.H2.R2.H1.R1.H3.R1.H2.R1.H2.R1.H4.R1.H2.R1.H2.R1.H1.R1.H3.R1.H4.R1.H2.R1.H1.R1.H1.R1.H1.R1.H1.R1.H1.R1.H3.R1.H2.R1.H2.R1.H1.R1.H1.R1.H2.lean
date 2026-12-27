import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2691381 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040583343) (lf 53332555817045) (lf 3195163)) (node (lf 1216014781417381894) (lf 101717107974313) (lf 15436906723) (lf 3375445)) (node (lf 990895282853200020) (lf 12027736550504854511622) (lf 1080994217999302828) (lf 3408255)) (node (lf 127005875314855) (lf 7584096337) (lf 138555311210682) (lf 127005875314855))) (node (node (lf 10000343173) (lf 132503030833321) (lf 123709890928845) (lf 3522857)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 1892455) (lf 3440993)) (node (lf 999903581216882830) (lf 181425459019852) (lf 1974385) (lf 1884262)) (node (lf 1333091880732491784) (lf 712789) (lf 1153060609606779068) (lf 1333091880732491784))) (node (node (lf 4765048839) (lf 169328817643556) (lf 6376054863) (lf 3473719)) (node (lf 14295408787) (lf 1135011022429913260) (lf 136904835916005) (lf 3178861)) (node (lf 10773132750418941878276) (lf 14027432077) (lf 2023651) (lf 123159664394326)) (node (lf 1532077) (lf 120960776315028) (lf 3187075) (lf 1532077))) (node (node (lf 9740061023700435124228) (lf 20804198438) (lf 1585320401457250336) (lf 3342663)) (node (lf 14429642887) (lf 11953940565911115702276) (lf 68727060930605) (lf 3424633)) (node (lf 1368103) (lf 14966989007) (lf 3080313) (lf 1368103)) (node (lf 15906349229) (lf 136904298930391) (lf 3178761) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 68725987057749) (lf 3293473)) (node (lf 927837190414786694) (lf 101717040857256) (lf 195719848296484) (lf 3539285)) (node (lf 12819112091) (lf 127008023044231) (lf 7584211047) (lf 3539327)) (node (lf 127005338427527) (lf 101553901350691461298487312) (lf 208915598770236) (lf 127005338427527))) (node (node (lf 11074117765) (lf 1080961229026328744) (lf 15101305037) (lf 3309867)) (node (lf 188435) (lf 68723570860085) (lf 1612349146650951718) (lf 3539297)) (node (lf 1319057) (lf 14631420108) (lf 1657386792661942320) (lf 100066832859176)) (node (lf 128105521160357) (lf 712723) (lf 3129454) (lf 128105521160357))) (node (node (lf 11208351879) (lf 103916265447603) (lf 123710025162959) (lf 3350935)) (node (lf 14295670933) (lf 4094042145) (lf 136904835915945) (lf 3285391)) (node (lf 125905692598437) (lf 15906611405) (lf 1859763) (lf 126458870415456)) (node (lf 3288703013) (lf 1761367) (lf 3252619) (lf 3288703013))) (node (node (lf 92368171745412) (lf 101717107957927) (lf 123709890961617) (lf 3457353)) (node (lf 1269907) (lf 125908377182341) (lf 13429788193594314162220) (lf 3539321)) (node (lf 56628540153895) (lf 13893165199) (lf 136905775325369) (lf 56628540153895)) (node (lf 3288719399) (lf 136354476007638) (lf 3440913) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 3288670225) (lf 12839492374438441861196) (lf 3227943)) (node (lf 114910844559503) (lf 172627352576026) (lf 130307766132901) (lf 3473751)) (node (lf 12819062935) (lf 4765294601) (lf 7449927727) (lf 136349106503696)) (node (lf 1035927981531652230) (lf 132506252353741) (lf 141304224768237) (lf 1035927981531652230))) (node (node (lf 13221798021) (lf 12550840499) (lf 16980353237) (lf 3375413)) (node (lf 12013756563) (lf 68723570810925) (lf 131407143297191) (lf 3457381)) (node (lf 1351717) (lf 7315529805) (lf 141303419363505) (lf 116560447045686)) (node (lf 8560081976655523119240) (lf 6241820693) (lf 141304224751841) (lf 8560081976655523119240))) (node (node (lf 13356032135) (lf 103916265447573) (lf 14967038159) (lf 3473729)) (node (lf 47832446984211) (lf 175925887369248) (lf 136905372803241) (lf 3441009)) (node (lf 99517413499013) (lf 5436465223) (lf 16712130743) (lf 136355548954736)) (node (lf 7315234853) (lf 119311441649815) (lf 3326211) (lf 7315234853))) (node (node (lf 11611021453) (lf 105015642841255) (lf 141302345474209) (lf 3195211)) (node (lf 14698111123) (lf 1630279) (lf 132507057823917) (lf 3391869)) (node (lf 10846928735012546469894) (lf 1712209) (lf 1153058410315186392) (lf 10846928735012546469894)) (node (lf 11142328842871013425166) (lf 6376087579) (lf 3293461) (lf 11142328842871013425166)))) (node (node (node (lf 2483200005) (lf 97318524493969) (lf 15101305051) (lf 3408169)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 1062977070778040484) (lf 3318163)) (node (lf 999887088542466190) (lf 180324605132808) (lf 132507191861423) (lf 1736788)) (node (lf 1333091880732508196) (lf 1080987069898670284) (lf 141304224653501) (lf 1333091880732508196))) (node (node (lf 2617319431) (lf 12550824083) (lf 6510338139) (lf 3522869)) (node (lf 46732801122309) (lf 12685058221) (lf 9076843046387410583718) (lf 3408231)) (node (lf 55528894308389) (lf 7315496973) (lf 8892402629997261095088) (lf 125358553464916)) (node (lf 385069) (lf 121510599237829) (lf 141304157634784) (lf 385069))) (node (node (lf 2751537159) (lf 828761849185206420) (lf 53332690051105) (lf 3227973)) (node (lf 12282159251) (lf 6778691653) (lf 1941613) (lf 3539313)) (node (lf 810742502202318980) (lf 7449862223) (lf 2039929) (lf 810742502202318980)) (node (lf 15906250925) (lf 1108004270018969750) (lf 3482023) (lf 15906250925))) (node (node (lf 13758472325) (lf 9076653869361651925142) (lf 9445746397716005126304) (lf 3342667)) (node (lf 12684894357) (lf 5839052807) (lf 139104127590605) (lf 3506557)) (node (lf 100617059377319) (lf 6510223437) (lf 1153058409375531192) (lf 100617059377319)) (node (lf 16040468655) (lf 14967070875) (lf 3227927) (lf 16040468655))))) (node (node (node (node (lf 155653) (lf 16040452239) (lf 68725987057755) (lf 3211553)) (node (lf 9731956871) (lf 136901614297269) (lf 1876069) (lf 3391829)) (node (lf 990895282853200012) (lf 127008023109831) (lf 1135039063399170220) (lf 3441023)) (node (lf 127004935774343) (lf 6510223377) (lf 2072701) (lf 127004935774343))) (node (node (lf 11074084997) (lf 132503030833297) (lf 139103322218709) (lf 3162411)) (node (lf 1812111379) (lf 1548349) (lf 196819964190790) (lf 3473761)) (node (lf 1318945) (lf 1695949) (lf 62129856946225) (lf 1966192)) (node (lf 101716705222823) (lf 745557) (lf 1139548160517701820) (lf 101716705222823))) (node (node (lf 10134560903) (lf 169328817643540) (lf 12913153249393756520526) (lf 3506487)) (node (lf 117110136283283) (lf 12819325111) (lf 128108608659625) (lf 3309933)) (node (lf 10773348923201055662084) (lf 14832738501) (lf 2023603) (lf 125358687682646)) (node (lf 1532079) (lf 118761551593620) (lf 3195139) (lf 1532079))) (node (node (lf 92918464454791) (lf 20804198422) (lf 1585320401323032608) (lf 3375433)) (node (lf 14429905047) (lf 125908377247941) (lf 68726792429645) (lf 3449251)) (node (lf 30239724216359) (lf 14027448463) (lf 3080313) (lf 30239724216359)) (node (lf 15906218125) (lf 136904298930389) (lf 3211529) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 7583703087) (lf 68725987057741) (lf 3178789)) (node (lf 18143082831881) (lf 136351858475188) (lf 1603340847750348836) (lf 3359063)) (node (lf 12819112087) (lf 117661570228358) (lf 7584211023) (lf 1179664)) (node (lf 127005875298439) (lf 132506252353743) (lf 208915598639164) (lf 127005875298439))) (node (node (lf 13221601413) (lf 1080961229026295952) (lf 16980386013) (lf 3326251)) (node (lf 10134659219) (lf 4094074925) (lf 128108608413863) (lf 3375461)) (node (lf 1843361) (lf 1679437) (lf 1657386792527724592) (lf 117659019165736)) (node (lf 128105521225897) (lf 1522266157846528018) (lf 3129438) (lf 128105521225897))) (node (node (lf 13355835527) (lf 101716973740197) (lf 15101321431) (lf 3375425)) (node (lf 117110136283269) (lf 21475328048) (lf 136905372803301) (lf 3342703)) (node (lf 99517145063557) (lf 15906480269) (lf 137455464104114) (lf 131956428636256)) (node (lf 4094042157) (lf 6376054807) (lf 3260675) (lf 4094042157))) (node (node (lf 1155085) (lf 105015777091751) (lf 141302345474265) (lf 3490121)) (node (lf 1532059) (lf 116561924366468) (lf 13429788191944442740780) (lf 3187075)) (node (lf 56627600613383) (lf 16040845519) (lf 141303956185273) (lf 56627600613383)) (node (lf 7449485359) (lf 136354476007636) (lf 3457297) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 7583703081) (lf 12839492372788973043788) (lf 3309863)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 128108474179749) (lf 3178845)) (node (lf 12819062927) (lf 5436383241) (lf 13503521126143398363182) (lf 1376296)) (node (lf 1384489) (lf 123709085556881) (lf 139105067180253) (lf 1384489))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 16980353229) (lf 3391797)) (node (lf 801725406134829203) (lf 12685107381) (lf 9076870068535266394310) (lf 3506533)) (node (lf 29140078370853) (lf 6241755205) (lf 141303419347121) (lf 136351656640566)) (node (lf 8560118005452542083208) (lf 5704818709) (lf 141304224686305) (lf 8560118005452542083208))) (node (node (lf 7305658333200028598407) (lf 101716973625493) (lf 1008928926708973774) (lf 3506497)) (node (lf 47832446984199) (lf 1613893) (lf 1080992019110461608) (lf 3457393)) (node (lf 125906229502117) (lf 6376005711) (lf 16577781975) (lf 138554572243056)) (node (lf 7315365933) (lf 1108007568621101254) (lf 3350935) (lf 7315365933))) (node (node (lf 13758505101) (lf 100617327796375) (lf 141302345441441) (lf 3244363)) (node (lf 14698373275) (lf 5839118407) (lf 139104396091597) (lf 3416479)) (node (lf 10847144907794660253702) (lf 6510223439) (lf 1153058410315186360) (lf 10847144907794660253702)) (node (lf 11879702695) (lf 16846135515) (lf 3326229) (lf 11879702695)))) (node (node (node (lf 4630683653) (lf 132503030849705) (lf 139103053766869) (lf 3424553)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 1044961022799544484) (lf 3342687)) (node (lf 999903581619568790) (lf 180325276237832) (lf 131407143362735) (lf 1753174)) (node (lf 10920688686960707141640) (lf 1008921229322190992) (lf 141304224522429) (lf 10920688686960707141640))) (node (node (lf 4764803079) (lf 837769598330101906) (lf 6510338135) (lf 3359031)) (node (lf 1243022085866012676) (lf 139100905971885) (lf 9076870068535266164902) (lf 3424615)) (node (lf 55528088969221) (lf 14027432133) (lf 9445818464106941382832) (lf 126458065109076)) (node (lf 483373) (lf 121510599237781) (lf 141304157569248) (lf 483373))) (node (node (lf 1140924421) (lf 846776247694688404) (lf 53332689952801) (lf 3211591)) (node (lf 14429642899) (lf 5704818693) (lf 68727060930661) (lf 3252619)) (node (lf 1026915284316102788) (lf 7449731087) (lf 3080313) (lf 1026915284316102788)) (node (lf 12684992677) (lf 1108007568553853078) (lf 3514795) (lf 12684992677))) (node (node (lf 112711552835717) (lf 9076626847213796245654) (lf 9445746397715736690848) (lf 3359055)) (node (lf 14832378005) (lf 6912794631) (lf 139104127590573) (lf 3539325)) (node (lf 96218610196615) (lf 7583965261) (lf 16980599003) (lf 96218610196615)) (node (lf 12819226791) (lf 16846119067) (lf 3277079) (lf 12819226791))))) (node (node (node (node (lf 141838207991812) (lf 8781505959783715618958) (lf 68725718605909) (lf 3244321)) (node (lf 11745239183) (lf 136901614297257) (lf 195720318328900) (lf 3424597)) (node (lf 990895282450497676) (lf 118211393151111) (lf 1135037413527748780) (lf 3473791)) (node (lf 100617059360903) (lf 7583965201) (lf 68726792364093) (lf 100617059360903))) (node (node (lf 13221568645) (lf 132503030800529) (lf 15101305045) (lf 3195179)) (node (lf 172051) (lf 4094124085) (lf 196819964190758) (lf 3490145)) (node (lf 6509830161) (lf 1794253) (lf 1657386792662171728) (lf 2031736)) (node (lf 101716705222821) (lf 696339) (lf 1153060608667254972) (lf 101716705222821))) (node (node (lf 11208302727) (lf 169328347742228) (lf 123710025195735) (lf 3522871)) (node (lf 12147925125) (lf 12819292335) (lf 136905372803303) (lf 3342701)) (node (lf 99517413531813) (lf 15906480325) (lf 2056419) (lf 126458199326806)) (node (lf 12483674284) (lf 120960574849172) (lf 3219847) (lf 12483674284))) (node (node (lf 92918464454789) (lf 170427993604118) (lf 123710025212121) (lf 3408201)) (node (lf 118209782145159) (lf 117111747289221) (lf 68726792429613) (lf 3473785)) (node (lf 56628003282983) (lf 14966972615) (lf 3080313) (lf 56628003282983)) (node (lf 8707709976289488437388) (lf 123159866687700) (lf 3178765) (lf 8707709976289488437388)))) (node (node (node (lf 9798992004) (lf 3288703017) (lf 68725718556749) (lf 3309861)) (node (lf 82209907429036952849055752) (lf 136351858475176) (lf 1603340847750348836) (lf 3408215)) (node (lf 14966595727) (lf 126457663250566) (lf 7584210991) (lf 117657408552976)) (node (lf 819750800968704134) (lf 123709085573265) (lf 1711436585126035516) (lf 819750800968704134))) (node (node (lf 11074183301) (lf 1080961228892078224) (lf 139103053717709) (lf 3440943)) (node (lf 10403094675) (lf 8389107765) (lf 131407143526599) (lf 3391845)) (node (lf 15100813457) (lf 5436448837) (lf 141303419363565) (lf 136350717116456)) (node (lf 128105521160329) (lf 1744981) (lf 25636487262) (lf 128105521160329))) (node (node (lf 11208417415) (lf 103915996995749) (lf 15101321423) (lf 3408193)) (node (lf 954862087049461892) (lf 21475328032) (lf 132506789388457) (lf 3375473)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 16712130791) (lf 136354475212896)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3293443) (lf 7315267629))) (node (node (lf 1207006484530044932) (lf 105015777091735) (lf 123709890961569) (lf 3539273)) (node (lf 1794203) (lf 125358017388676) (lf 139104396091621) (lf 3219847)) (node (lf 56628540203047) (lf 16040714383) (lf 141303956054201) (lf 56628540203047)) (node (lf 3154436111) (lf 6376104027) (lf 3178773) (lf 3154436111)))) (node (node (node (lf 4630585349) (lf 62125695639569) (lf 123709890978005) (lf 3326247)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 130307497435301) (lf 3277149)) (node (lf 14966841499) (lf 180325276237892) (lf 132507192058063) (lf 1474612)) (node (lf 26940786663461) (lf 132505178579089) (lf 139105067180221) (lf 26940786663461))) (node (node (lf 1105927) (lf 12550856883) (lf 9298167940976811344076) (lf 3424565)) (node (lf 1220629) (lf 139100906021045) (lf 9076870068535266394278) (lf 3539301)) (node (lf 55528357437477) (lf 7315497029) (lf 9445818464107210014928) (lf 117661971955796)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 141303956250849) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 846777897163571364) (lf 1843297) (lf 3522881)) (node (lf 1252030384766599174) (lf 5704884293) (lf 1117020816129425576) (lf 3482023)) (node (lf 125905692565637) (lf 7449747535) (lf 16577781943) (lf 125905692565637)) (node (lf 11879686309) (lf 999917878962077846) (lf 3416479) (lf 11879686309))) (node (node (lf 112711552868493) (lf 7010591510958326464662) (lf 9445746397716005191888) (lf 3260747)) (node (lf 14832328853) (lf 6912860231) (lf 139104396091565) (lf 3441021)) (node (lf 10847144912192706764806) (lf 7583965263) (lf 1153058410315055288) (lf 10847144912192706764806)) (node (lf 12819243183) (lf 14832853147) (lf 3162391) (lf 12819243183)))) (node (node (node (lf 4630814725) (lf 132503030849681) (lf 14832853205) (lf 3457321)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 1062975421309026468) (lf 3375457)) (node (lf 999903581619568782) (lf 180325276221448) (lf 131957436039342) (lf 1835104)) (node (lf 1333088032240467976) (lf 1080978823360118928) (lf 1153060609606910172) (lf 1333088032240467976))) (node (node (lf 2617434119) (lf 1482805) (lf 6510338127) (lf 3408183)) (node (lf 1243039678052057092) (lf 16980091061) (lf 9076870067985174806694) (lf 3457383)) (node (lf 55528894341157) (lf 14832771277) (lf 9445818463007429755056) (lf 131955623329876)) (node (lf 163831125229612) (lf 119311307415701) (lf 141303889133792) (lf 163831125229612))) (node (node (lf 2751537157) (lf 846777897163456660) (lf 1585320401457348688) (lf 3227975)) (node (lf 118209782145171) (lf 6778560517) (lf 62129722662989) (lf 3375481)) (node (lf 1026919682362613892) (lf 100949364644900102929432590) (lf 3080313) (lf 1026919682362613892)) (node (lf 11611185293) (lf 123709622509781) (lf 3547567) (lf 11611185293))) (node (node (lf 13758734477) (lf 9076653869361651826838) (lf 9445746396616225063072) (lf 3178833)) (node (lf 846764701211852940) (lf 56630687948871) (lf 130307497500845) (lf 3359103)) (node (lf 127005338443943) (lf 62128917192781) (lf 16980598971) (lf 127005338443943)) (node (lf 11745419407) (lf 1126021967399051418) (lf 3293463) (lf 11745419407))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 53332555767885) (lf 3277089)) (node (lf 13892722831) (lf 136901614280873) (lf 195720318328868) (lf 3473749)) (node (lf 990895282853150860) (lf 127007486173319) (lf 1957999) (lf 3506559)) (node (lf 127005875364007) (lf 62128917192721) (lf 208915598770268) (lf 127005875364007))) (node (node (lf 10000375941) (lf 797232803100295312) (lf 139103322218701) (lf 3244331)) (node (lf 1812127763) (lf 8389107771) (lf 196819494158374) (lf 3514795)) (node (lf 158336117121040) (lf 1794255) (lf 1657386792662171696) (lf 2064508)) (node (lf 101716168319113) (lf 745559) (lf 25636487262) (lf 101716168319113))) (node (node (lf 13355786375) (lf 1387141674136010772) (lf 15101321435) (lf 3391803)) (node (lf 14295408773) (lf 105015844192430) (lf 132506789404841) (lf 3211631)) (node (lf 95119098552453) (lf 13758931085) (lf 2056371) (lf 125359358771296)) (node (lf 1417261) (lf 990910679573102740) (lf 3227907) (lf 1417261))) (node (node (lf 79174032212100) (lf 170427993604118) (lf 141302345490649) (lf 3424585)) (node (lf 155037179535378) (lf 125907840311429) (lf 13429734148748914294828) (lf 3506553)) (node (lf 30239321546759) (lf 16040714439) (lf 141303956299961) (lf 30239321546759)) (node (lf 1433647) (lf 136354006221012) (lf 3244303) (lf 1433647)))) (node (node (node (lf 1089541) (lf 7583703085) (lf 12839366271999406669900) (lf 3211559)) (node (lf 97316511015049) (lf 136351858458792) (lf 130307766132933) (lf 3424599)) (node (lf 10403111055) (lf 5436399685) (lf 7449927759) (lf 131951059927056)) (node (lf 1035923583082487942) (lf 132505178595473) (lf 1711436585126035516) (lf 1035923583082487942))) (node (node (lf 13221666949) (lf 12282405043) (lf 14832804045) (lf 3457327)) (node (lf 12013723795) (lf 8389107757) (lf 127008828350631) (lf 3424613)) (node (lf 15100813457) (lf 6241787981) (lf 132507192107185) (lf 136351522422836)) (node (lf 8560118009301034123428) (lf 6241820741) (lf 141304224751857) (lf 8560118009301034123428))) (node (node (lf 13355901063) (lf 103916265447589) (lf 14967070935) (lf 3440961)) (node (lf 1237015) (lf 21475229728) (lf 136904835899561) (lf 3408241)) (node (lf 125905424130181) (lf 1695823) (lf 16712130775) (lf 136354877866086)) (node (lf 3020201997) (lf 122610110881991) (lf 3318163) (lf 3020201997))) (node (node (lf 9731940485) (lf 101717107859607) (lf 141302345474257) (lf 3162443)) (node (lf 12550627475) (lf 125358554259588) (lf 132507057823949) (lf 3375485)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 136904835801273) (lf 56628540137479)) (node (lf 7449468967) (lf 778331) (lf 3227925) (lf 7449468967)))) (node (node (node (lf 2483134469) (lf 7583703057) (lf 139103322218715) (lf 3375401)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 1062977070778040516) (lf 3211615)) (node (lf 855771900466610318) (lf 1477224662940811272) (lf 132507192058031) (lf 1490998)) (node (lf 10920688686960707141640) (lf 132506252353681) (lf 141304224653533) (lf 10920688686960707141640))) (node (node (lf 1543577607) (lf 12282388627) (lf 1826911) (lf 3473717)) (node (lf 46732801122323) (lf 16980091067) (lf 8781695141208057757862) (lf 3359079)) (node (lf 29139809902597) (lf 7315628109) (lf 9445818464107210014896) (lf 123159530176596)) (node (lf 8560118009301034107016) (lf 1531274456545656852) (lf 141304157634800) (lf 8560118009301034107016))) (node (node (lf 1140924423) (lf 846777897163571348) (lf 53332690051153) (lf 3547567)) (node (lf 1252047976952643590) (lf 6778626117) (lf 1117024664621465768) (lf 3506545)) (node (lf 125906229436549) (lf 6375989319) (lf 16577650871) (lf 125906229436549)) (node (lf 12685025453) (lf 1108007568621101206) (lf 3449251) (lf 12685025453))) (node (node (lf 11610988677) (lf 9076653869361651925158) (lf 9445746397716005191840) (lf 3293515)) (node (lf 12684845197) (lf 6912925767) (lf 132507057627309) (lf 3473789)) (node (lf 10847144912193109417990) (lf 62128917192783) (lf 1121531562716496056) (lf 10847144912193109417990)) (node (lf 11879702671) (lf 16846151899) (lf 3211543) (lf 11879702671)))) (node (node (node (lf 9463472261) (lf 97318390276241) (lf 16980353243) (lf 3506473)) (node (lf 1204243) (lf 16845856923) (lf 1062977070777794724) (lf 3408225)) (node (lf 999903581619536014) (lf 745549) (lf 131407076245678) (lf 1867876)) (node (lf 1333091880732508168) (lf 1080987069898670224) (lf 1153060609606910140) (lf 1333091880732508168))) (node (node (lf 4764917767) (lf 33538661720085) (lf 6376087639) (lf 3424567)) (node (lf 12147925139) (lf 16980091053) (lf 132506789404901) (lf 3539303)) (node (lf 55528894275589) (lf 15906513101) (lf 2056439) (lf 136353669906516)) (node (lf 1433773) (lf 120960776315076) (lf 3162371) (lf 1433773))) (node (node (lf 2751602697) (lf 1499191) (lf 1585320401457348640) (lf 3293511)) (node (lf 12282159239) (lf 55531042086981) (lf 68727060930637) (lf 3408249)) (node (lf 1026919682631049348) (lf 14027448519) (lf 3080313) (lf 1026919682631049348)) (node (lf 15906218149) (lf 136903762043093) (lf 3383707) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 9076653868811560468630) (lf 15504023779) (lf 3277139)) (node (lf 990879889287708812) (lf 56630687883271) (lf 139104127393965) (lf 3383707)) (node (lf 100616656707719) (lf 53331750395921) (lf 16846119099) (lf 100616656707719)) (node (lf 16040452263) (lf 1810525) (lf 3326231) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5606880d30009 0x9f23abc4310b45 0x1a8213ac2750a86 0xae412e427d8dc6) (w 0x9e23acc0c502a2 0x52c12e475b845e 0x1bcc356475d818a 0x1a2a3b0c6cf0ebf)) (q (w 0x1bfc31d47638dfe 0x1d9e37986f08ecb 0x58c13047698d3e 0x189c0a181bd0ed7) (w 0x171c2e085c90c16 0x12d23b6c0050b7e 0x16a23b7c5430a92 0x1c0c2d547718a12))) (q (q (w 0x1a3c3bac5d70ee7 0x1de6060800c8eef 0x1dee1df83c1005e 0xf541eb85530619) (w 0x1dfe37f86fc8efb 0x69c12b47818dde 0x2fc07e41a784b6 0x1d9c367478381d2)) (q (w 0x1e1e29285870f0b 0x1b723c4c53f0b39 0x1e2e2af86fd0dfe 0x1e362eb86e10ac1) (w 0x1bcc326478f8d42 0x1e4e37686708f23 0x1bf43cac6ff0d39 0x16aa3ccc4610f2f)))) (q (q (q (w 0x18d23cdc5df0dfa 0x1b5434846358dc6 0x1bcc34146918d7a 0x1a2a3cfc69f0f3b) (w 0x1a9c352468b8f2a 0x18ca3d0c6530f2b 0x1b8c34247a38f22 0x1e9e22583d68f4b)) (q (w 0x118a3d4c14d0935 0x1a0e34185d50d3e 0x1eae2ea86df0ac1 0x14a3d6c64d05a1) (w 0x1bfc32547af8306 0x1e363c6864e8f63 0x1bb430047b3859e 0x177c32582ce8c03))) (q (q (w 0x1d9432547b58dfa 0x1ee62fb80d68f6f 0x1eae12287ab0c65 0x9823ddc0130022) (w 0x1bfc36641ed83da 0x1efe27685a48f7b 0x11822e7c5cf0bf9 0x1a6433b45fd8f1e)) (q (w 0x1f060de83210c52 0x15d23e1c17f04f5 0x8cc12b47c58aa2 0x1f26061800c8f8f) (w 0x18aa1adc35b0b4d 0x1b7a315c1bd0ba6 0x16823e5c6330de6 0x15f40e247cd857a))))) (q (q (q (q (w 0x17e636d85f88f9f 0xf023e8c5090b59 0x10bc19447d38862 0x17fa3ebc41d0fab) (w 0x7540e245ff8ba6 0x1f6e37986328fb3 0x10cc3eec4f30b49 0x6042aa84ba8fbf)) (q (w 0x1f8e15e82568fc3 0x1f8a3f2c17904e9 0x136c38f47e3845e 0x1ec63d886fc8fcf) (w 0xeda3dac7b50b59 0x102439346838d06 0x1fae14385728fd3 0x1b823f6c4d90b49))) (q (q (w 0x1fc632787ef8dc6 0xca23f9c6ff0d6d 0x18a40de47f5883e 0x1ef63de86fc8c53) (w 0x16a23fbc5ad0a52 0x3c41fe47f98f7a 0x1fee2ab827a81e3 0x1bd23fec7b70599)) (q (w 0x1f5c3bd46358c6a 0x200637186f48fff 0x91c31ac6350b15 0x1f2606587c89007) (w 0x18cc2ea864d0599 0x1622403c243100b 0x1d9437748098f02 0x20362c5880b84c2)))) (q (q (q (w 0xa0c38b480f855a 0x10dc2d548118e2a 0x177c31d82609027 0x205e32582cc902b) (w 0x1c7a3fec7fd04c1 0x136426d88198932 0x1e463c886f09037 0x207630d86e30c9d)) (q (w 0x114a40fc3450a05 0x45c1b283f987f2 0x15fc2a54821823e 0x209631a82409047) (w 0x209e0678123023d 0x1c9c0b0880f0e2d 0x4c440d48298e2a 0xe0410981990a56))) (q (q (w 0x160414f81209057 0x10c4414826f04d6 0xc9c1b4836507fe 0x15dc02887ff0ef6) (w 0x1b1a3bdc4ab0a9a 0x144c414c3210f26 0x20be0988198905b 0x15da3ffc0510ffd)) (q (w 0x64c255854d0512 0x20ce134854a9063 0x15342bb84af1062 0x18fa3bdc77b0956) (w 0x10ec3bac2610eea 0x20d604d870a9063 0x20de0c088310e2d 0xc0c38d877b0e26)))))) (q (q (q (q (q (w 0x20aa3bdc1610ffe 0x175c2ec861b0da6 0x1a3a41cc64f0ca2 0xc0c3ff483b8dc6) (w 0x8f440888310e36 0x5842a685770ef6 0x4a408f477b8956 0x14d40ec82270fff)) (q (w 0x136440c42278a76 0x66429581310272 0x175c2ec861b0da6 0x199a40cc64f0ca2) (w 0x20fe350883d8dc6 0x210e23088418636 0x1c2c422c12500be 0x89c39183810ffe))) (q (q (w 0xa140c3826b0e26 0x20c421d871704de 0x1b8c31f422782c2 0x89a423c2610e06) (w 0x17c38542278ada 0x212e36d85c69093 0x1c7a426c4970fcd 0x77c281484f892e)) (q (w 0x152a428c4970936 0x166c1e248538b02 0x58441b459b84ba 0x1754319824490ab) (w 0x18ce09c81990c32 0x126c27d802d02b1 0x1c54319871f092e 0x18ce38980b50f92)))) (q (q (q (w 0x1b4442bc6e30c35 0x1364098852b0332 0xf1242cc4970936 0x175c350845d07fe) (w 0x1c5242dc43b0c36 0x1c7c09881390b36 0x18cc42d88590332 0x12bc255805102c2)) (q (w 0x84c22a85210b76 0x1e6c331459b8e26 0x166c1698633862a 0x89c2b9838110aa) (w 0xc2c1b4835f06ca 0x153417880510962 0xf7c38d843b0956 0xbc4319459b8ef6))) (q (q (w 0x1dca319c71b0876 0x212c33947738876 0x2a4425c321000a 0xf3402c805d074e) (w 0x175c333868f0632 0xbc431983790ee6 0x214a319c71b0876 0x1c5c3ff82710586)) (q (w 0x6723aac0cf0eaa 0x17242e38755003a 0xf341d383210ce6 0x1c2c2eb861b0d1e) (w 0xde41c183130ee6 0x1dca189c43b02c2 0x1ffe00a831b107a 0xcd42ef86ef0b0d))))) (q (q (q (q (w 0x16ac19086fd0666 0x1d542e385c90ce6 0x1dca3aac727074e 0x1c2a347c68f0bae) (w 0x1a3c42283cd0eaa 0xbc431983130ffe 0xc9c389871b0876 0xc2c1b28369069e)) (q (w 0x1c8c2d7883700a2 0x89c2b981610b36 0xc2c1b4835f06ca 0x12bc3bd83df0e36) (w 0x153417880510962 0x1bc42c542278956 0xba442843138baa 0x18ce11782588b37))) (q (q (w 0xb4c16c84d9109d 0x1dce1d087188eab 0x107c1fe477b844e 0x20de07683fc8fff) (w 0x14aa3ffc0ed0ffd 0x1d5610983150eaa 0xb6438f84f9092d 0x13e424c484f85a6)) (q (w 0x49402a883490ab 0xb3c0cf81f30246 0x1c4c0b0825f031a 0xadc15f81c4906b) (w 0x1fd621987f4856f 0x3427f802f0699 0x3ac0568329038a 0xadc083810301da)))) (q (q (q (w 0x15ec07848598fea 0x1cc0378329001a 0x792078c7f510b2 0x2b40e2800d005a) (w 0x168c08381030afa 0xe6419f83410122 0x7f404482b701e2 0x4e424440898fea)) (q (w 0x87c35687130123 0x19940f287150baa 0x3418a802d018a 0x1c7c2be80ad038a) (w 0x125c2d181070206 0xcec19f8341109e 0x1fd4178839f0732 0x1e5c2d540ad856e))) (q (q (w 0x17143dc82668683 0x140c085c30e2e 0x17c02d80570e26 0x176431d85eb011a) (w 0x58434e86a30bbe 0x46414c82c6873f 0x99c0678299823e 0x1ec00645eb8e2e)) (q (w 0x3b407481c50652 0x38c08f81190586 0x16c02b800480f7 0x216e3b286628f73) (w 0x1ec3dc83170bd6 0xc8433985c90b8e 0x118420383af087a 0x2164035839f08c6))))))) (q (q (q (q (q (q (w 0x3c43858217024a 0x12ac0b082f1015a 0xe8c3918381095e 0x1c6c1818089074a) (w 0xe62035c45500a2 0x198c41a8315109e 0x18ec2ef86170c96 0x1c4c38b821304c2)) (q (w 0x224035817d030e 0x1440b0845505e2 0x1c6c18184af0956 0x1742035c7230702) (w 0x19e43dc807b8ba6 0xebc21e8321062e 0x1a742318461080e 0x2261d283a30cc6))) (q (q (w 0x19ba078c2330165 0x1b419085e50dd6 0x66c00b81cf0672 0x1b4430f808d0a56) (w 0x19ac2eb85db0bd2 0x1c4c02f831b0cce 0x142c13087170302 0x85c0b082f10b52)) (q (w 0x2242ef863b0dfa 0x1ac09181290e16 0x1c8c1c0877b05e2 0x89c38c83a30b5e) (w 0xb643d4871e802f 0x14cc40f406b85a6 0x12640db849b03b2 0x16ea036c287029a)))) (q (q (q (w 0x2054331408988aa 0x203c38a806b062a 0x1c9c204816105e2 0x1212046c7170e32) (w 0x2ea0cdc5d50d5a 0x17b42fb80d70002 0x19bc33885c10b8a 0x10e41d2832104ce)) (q (w 0x1bf434285ab076e 0x1bd42ef85d70c76 0x1ac26c85870dde 0x203c11287150a72) (w 0xe041c187230e16 0x2341b8837906e6 0x12ac0b081810e2e 0x1c9c20484af0962))) (q (q (w 0x712000c2270e32 0x96412b82c303b6 0xb32035c22f0eb6 0x15b40358715055a) (w 0x16ac22d80e30efa 0x10242a683b7016a 0x32046c7010c9a 0x95c0e7c0c5017e)) (q (w 0xab438a8811045e 0x152a133c25f0546 0x7142bf8317846a 0x125c27784f10652) (w 0xce616982d90e3e 0x1a1437885d50119 0x99c2c586f50bae 0x199419c83150812))))) (q (q (q (q (w 0x99c2c586f10baa 0x1442a682f1031a 0x1c6c18184af0956 0x411387190812) (w 0x23600b87270ef6 0x1a7c132882708c5 0x144c2d443398c7a 0x10f431f85d70e06)) (q (w 0x1b1c1cfc77504c2 0xa9c0de86250b8a 0x1bc42c3858b03a6 0x10e441643af8812) (w 0x16ac2d4837906e6 0xebc2ea87010672 0x7f40fd81870e2e 0x1284290808d03ce))) (q (q (w 0x1c64393840902c2 0x41a046c017044e 0x264006833d0042 0x1c2c03987830126) (w 0xab409181250e2a 0xebe16582cf0546 0x5e00b808d0111 0x1f1a044c4d91099)) (q (w 0x4e40cc408d817e 0x174611a81c48a67 0x6322e9c0c50fc5 0x136429c81f304ce) (w 0x11742c5858706e2 0x204a2f2c69d0dde 0x42f285df0dfa 0x16bc39384090742)))) (q (q (q (w 0x1c6425884ab00a2 0x600b8437044e 0x1c4c0c082610e2d 0x18ec33386d30eaa) (w 0x1a8c2ef85d70bb2 0xe0422e869d0d42 0x12bc255816105e2 0x5c21b82270e32)) (q (w 0x1dd22ecc0010e46 0x21622f2c43702c2 0x1c2c0398129015a 0x152c2bd88450652) (w 0x6040c382690e26 0x15dc1c085e50e2e 0x10dc02882f1079e 0x1c9c000872306ca))) (q (q (w 0x12bc00b85d90812 0x1c642a684550956 0x5c1b2830b044e 0x15ec2a5400180a2) (w 0xca427f81c4802f 0x16942d0857b0afa 0xa22056c7f5056e 0x8f4056817d030e)) (q (w 0xc41d782ea8bb3 0x84c044881b1072 0x22626c85370e46 0x20ac1b8853b0e45) (w 0x175430c86cf0672 0x102404485870de2 0xfd409040898e32 0x15ec2a582490b42)))))) (q (q (q (q (q (w 0x1b1c109839e8493 0x19c409185c5059e 0x177c190864b023e 0x1dd431d8439087a) (w 0x924194832b04c2 0x7ec0f980890e4e 0x1c4c0c681e703fa 0x1c544088283050e)) (q (w 0x12c402881610942 0xf441818227095e 0x1dec38d8571079e 0x4255854d0ae6) (w 0xab405687268113 0x1c9c204880c8493 0xa240be8249015a 0xc0c12f823d02c2))) (q (q (w 0x15342b9877b0e36 0x1c6404480010956 0x20641684339844e 0x118a1cfc2130702) (w 0x1c9c20485870ed2 0xcfc26c83290af6 0xebe29d853706e2 0x118c20485d90e4d)) (q (w 0x7142be87268b8b 0x14d426c81d90b12 0x1bc435285c506e2 0x193432985d50bb6) (w 0x1c8c1d7820705a2 0x1c642588161073e 0x9240c08713044e 0x152c1818089030e)))) (q (q (q (w 0x1534000857304d2 0x12bc3bd871b0956 0x3b407585808113 0x224091811b015a) (w 0x61c13582690a96 0xf441e783390e2e 0x12ac2a685710ae6 0x1c6c1818001095e)) (q (w 0x1e8416640018ef6 0x14ec0ec85348113 0x89e1ef8570815b 0x2b629a80ad0a09) (w 0x9260f981a30319 0xab416887910b11 0x187c109819e84d7 0xe0418d866b0bb6))) (q (q (w 0xe7e27085888673 0x187c1d7c6a70cd5 0x12be2918588879f 0x15ca1c3c38708c1) (w 0xb641db45c58a9a 0xedc3d286f48bb3 0x126c26c82d30b0e 0x171c00245db8932)) (q (w 0x18d412145c78b92 0x46a2efc2ad0b93 0x33c13245e581d6 0x17ae19a85868bd3) (w 0x61c2e8c5d104f1 0x175c33383148c3f 0xeda2ebc4630d42 0x8bc12a4635816a))))) (q (q (q (q (w 0x9f613e861a8c7f 0x191230dc5dd0c41 0x5f40e246218bba 0x194e1c0831a8c8b) (w 0x18fa2eec5dd0c71 0xa0c319463982a6 0x1a1641f84628cd7 0xc82313c6270379)) (q (w 0xacc0e246738ce6 0x1b5436946a18572 0x14ac351c6a30d4b 0xb642eb46a788c6) (w 0xb6418a46ad8702 0x1b4e2a3825a8d8f 0x1d7c33246fd8f9a 0x1da610985328eab))) (q (q (w 0x1a23bdc02d04ad 0x76c12b477d8046 0x19a636a86688f07 0x792058c0b10475) (w 0xa0c31f423b80e2 0x1ee6141875a8f53 0x123e3c4fb0931 0x18722dfc5c10b7e)) (q (w 0x3b419445c18daa 0x203e21885a48c3b 0x205605a83ff0781 0x161a40cc2e90935) (w 0x6722eac5d50de2 0x3a408046f18272 0x207e03880989037 0x1a2e1e6868b08c1)))) (q (q (q (w 0x152a413c2230131 0x3a4059482b846e 0x8dc41cc0c1106b 0x2116113830a907f) (w 0x185a3d0c7a108c5 0x18ee31d884d8dfe 0x402427c5af0a75 0x2014120485981da)) (q (w 0x217626d8586900b 0xa7e14f829d0a95 0x1a5e19087930d2d 0xb4214ac2950581) (w 0x10ec2d542c18422 0x217e14185728f27 0x149a430c3df0aed 0x75412a47f98ff2))) (q (q (w 0x218e0ec859f0a8e 0x15d2432c6e30e05 0x11fc25c486787c6 0x1aba434c54d0982) (w 0x21b62c4886b9002 0x1dec3d4486f891a 0x11141e9477b845e 0x155c06e83d890e3)) (q (w 0x21d616c848890e7 0x21de027805104f5 0x41a43cc3670a39 0x14443e0487b83ba) (w 0x11fc25a487d8a1e 0x220637186d090ff 0x128a441c6cd0a51 0x1b8c35748858a12)))))))) (q (q (q (q (q (q (q (w 0x219643286ba8d5f 0x11ea35ec6d50d79 0x11f2443c38b0892 0x213435b48898852) (w 0x213626d85888d6f 0x141c445c2f10979 0x21ba447c161111b 0x1632437c2d909b6)) (q (w 0x9ea2c6c48d10d6 0x1ac2448c3d90956 0x13042bb46b18daa 0x220433348938a9a) (w 0x225604282048ccf 0x1b8244bc18704ed 0x20062ad858b1002 0x156c1e687630db9))) (q (q (w 0x10ac2d0489985ee 0xa8607582a09137 0xf5a44ec78b0b55 0xb4c244489f87ba) (w 0x84011825c9143 0x2296276859e9147 0x229e39e85090e75 0x12e23ecc1f50fb1)) (q (w 0x1e1429548a9808e 0x152412a47858b0e 0x22b61c2831c9157 0x12457c54904b1) (w 0x17c18e407b80f6 0x22ce0c5827a9163 0x96245ac085023d 0x7ec13d48b782ae)))) (q (q (q (w 0x71445cc22f0eb6 0x1d6a45dc53f0afa 0x1e0c12c48bd8aaa 0x1b8644086e08f07) (w 0x1c3e10982110e1d 0x1952440c2970a95 0xe1429546558cae 0x22fe17b84a68caf)) (q (w 0x1aa460c1d50451 0x124049406b9172 0x1b8c35d48c3808a 0x1b8e1c2870a8d77) (w 0x12ca462c4230781 0x20242d548c788fe 0x23262a2849c9013 0x232e01481dd02b5))) (q (q (w 0x89a3dcc5510f71 0xa7405842278a9e 0xa762a8885e8163 0x1dea42fc54f10c1) (w 0xaec431477b8506 0x187e2aa861e90c3 0x121adc44106b5 0x170c00245cd8b9a)) (q (w 0x162e580048b87 0x6f22e5c6230379 0x18bc0f841bd8c4a 0x7c631681f08c47) (w 0xc82148c6470521 0x19c419046258cde 0x18be33a83208c5b 0xc82323c6770641))))) (q (q (q (q (w 0x19ec1ae43218cf2 0xeae33f83aa86bb 0xa421aec6ff06b9 0x1b5431142918de6) (w 0x17d637585f48c47 0x18922e5c6eb0b95 0x1bb42e146258dd6 0x6f637681bc8b87)) (q (w 0x17ba316c6ed0c59 0x1b6c30845ef8db6 0x196636d86588c23 0x1232ec6db0cb9) (w 0x1b2431740058d92 0x17c634c85f08c5f 0x197a304c6990c11 0x1a642e6465f8d32))) (q (q (w 0x191e34c86468b9b 0x17ca30ac6490c29 0x187c13a45f38c92 0x1b6267806c8c3f) (w 0xb42324c1390489 0x4e4120466f8f1a 0x1e0c011815a8ce3 0x1f6c338467584b2)) (q (w 0x19e62ee82408cef 0x4e426d85890df6 0x19fe2aa84b88cf7 0x188413146998302) (w 0x7842d046c98e12 0x1f2c12146d58a02 0xb32375c55d0db7 0x195a376c55f0fe2)))) (q (q (q (w 0x1eca32bc21709b6 0x52c12c46f3842e 0x1b5636a859c8dff 0xe142ad86e10a55) (w 0x394461827a8dc3 0x141c2d4478d8aae 0x218e2a287cb897a 0x41a466c02d04a9)) (q (w 0xe8c42548cf9196 0xe0418e48d1874a 0x1a16342831c91a7 0x2d412e81310911) (w 0x77c28048d5876e 0x1e743af88d491af 0x236e3ed824291b3 0x16942d081d90f9d))) (q (q (w 0x237628385268f9f 0x95c01681df02b5 0x16942d0854704aa 0x238621c85aa91bf) (w 0xdde1bb837d0641 0x12921bec5470b45 0x84c16848e382d2 0x15ec22787fe91cb)) (q (w 0x8cc06d80b28fff 0x13aa473c0bf01d2 0x1b92275c6470d86 0x117a2b2c5650b82) (w 0x96a474c4010872 0x7e446048eb8262 0x23b62be85a09183 0x104a477c1d502b5)))))) (q (q (q (q (q (w 0xf5a209c6250d26 0x3241e048139026 0x24a479c43111e3 0xbb247ac08300e2) (w 0x41c1e283470056 0x7ac2d448f78192 0x96c117828c91f3 0x1b0427448fb84ba)) (q (w 0x23f60e684e98c4a 0x225233ec6250cf9 0x72c2c74895858a 0x138c16f819a91ff) (w 0x240e153858a9203 0x128a482c03f094d 0x2412483c35706b2 0xcdc47e4905807a))) (q (q (w 0x11841aa85a691fb 0xc40064909887a 0x39e30080e69217 0x23fa300c4e70b0d) (w 0x15940cf48ff839a 0x24360c5827e8acb 0x23ea487c0c90789 0x38c13f48cf919e)) (q (w 0xcb4198819a9223 0x244e21e85aa865b 0x24562b086bd0dc9 0xe3c28a830306dd) (w 0x161a48bc451010e 0x1b0c27349198662 0x24760e9891b8c8e 0xb32365c6cb0a25)))) (q (q (q (w 0x61c25a491f854e 0x20740cf49218a2e 0x2104231481d859e 0x248e2be85a29083) (w 0x1212492c6b7033d 0x141c2d3486b90d6 0x12cc0ff81c4924f 0x13d42a2857d0972)) (q (w 0x262494c5a50b42 0xd0c176492b80de 0x252496c3c10786 0x24be043838f0252) (w 0x12ea498c57d0b3d 0x13942c649338a2e 0xca209ac135055e 0x16361e083c30686))) (q (q (w 0x24d621e84390c8d 0x24de21e84390ce5 0x16b249cc3df0781 0xaf43ef493b8e12) (w 0x2494253493d8b5e 0x58413d492582d2 0x25061af8398927f 0x66a1bfc37f08c5)) (q (w 0x87404c494389b6 0x1e463c882d0928b 0x6324a3c45107a5 0x252625c84b303fe) (w 0x95a3cfc79f076d 0x1cc08348cd919a 0x87404280989297 0x225e16288968133))))) (q (q (q (q (w 0x253606486a104ad 0x11824a7c0830125 0x25461b9831506ae 0x254e16b84e30909) (w 0x9824aac34505d9 0xd44251495782da 0xab42c4435186aa 0x256e3ca86e692b3)) (q (w 0x257600285fb01a9 0x5ca4afc38308c1 0x14243c3496181a6 0x25962d8857492c7) (w 0x16723fcc4db0ff1 0x136437049678b66 0x13b42ce4969842e 0x22ce2aa88b292d7))) (q (q (w 0x22a24b6c35f0615 0xbdc42148a9808a 0x136c435858e9087 0x61413a458f855a) (w 0x25c6189870092df 0x1440ff84b1031d 0x17f61c085fc92e7 0xc324bac5af0ae9)) (q (w 0x25de1ec83d706ca 0x1a8c23149798a9e 0x1e0c0ad497b8a52 0x54c24c497d84b2) (w 0x425a497f89e2 0x11fc24c49818966 0xdcc2f983209307 0x261626585728be7)))) (q (q (q (w 0x261e260847f092d 0x262604281f30125 0x3644c5c0df0019 0x263e0c58868931b) (w 0x117a4c8c5af1309 0x11fc4c043418682 0x15ca4c9c54d0982 0x169a4cac54d0982)) (q (w 0x74427449978a16 0xd6e1ad835c9333 0xbce3bf850b05e6 0xd761e686910945) (w 0x1e2627687891321 0xf023dec7bd0a49 0x1fcc251499b87ba 0x267e21185a4933b))) (q (q (w 0x18e24d0c8650b51 0x3941ec46398572 0x39422583d49347 0x1544117887707c2) (w 0x269e3c585a8934b 0x26a62af87650db9 0x19ea4d5c47f0a95 0xbc1e0467b855a)) (q (w 0x8cc48549ad877e 0x26be1e2825d04ae 0x12be16584af0b51 0x5624d8c55307b1) (w 0x12541e249b383be 0x11ee1c6847a936b 0xf624dbc5dd0d69 0xf5a4dcc3d706ca))))))) (q (q (q (q (q (q (w 0x1e9a4ddc54f07be 0x15342b847a787c2 0x26fe1f188c4937b 0x27061e083430785) (w 0x15c24e1c211059d 0x26f24e2c54d098a 0x13c1eb49c78982 0x10a423b49c987a6)) (q (w 0x153c1ef89c89397 0x6241b5851c939b 0xf6a4e7c4b90966 0x16d42b849d181c2) (w 0x12624e9c54f07c2 0x1341ec49d589da 0x1d863b0852493af 0x4ac23b49d9890a))) (q (q (w 0x2776127849893b7 0x277e27684f305d9 0xf6a418c1691061 0x6a412d49e1860a) (w 0x10941e041a984ae 0x279628489a693c7 0x140a498c4ed1261 0x11fc24d49e783c6)) (q (w 0x27ae19d83be93d3 0x14a21cfc2af073d 0x140a4f6c217070a 0x10641fe49ef83c2) (w 0x27ce264857693e3 0x24ea4fac2130a51 0xbc12e493b8c42 0x126442a82eb0b32)))) (q (q (q (w 0xa1c0a6885f0936 0x1e663cc85ac93ef 0x27e61ca80730139 0xefa4fdc2bd0f7d) (w 0x26cc24b49fd8862 0x6040d949b38936 0x27fe26c852a8367 0x9fa500c5b30f7d)) (q (w 0x16bc2b94a038aae 0x281e21183be940b 0x2812504c18104f5 0xffc2d14a0b898a) (w 0x18463088176941b 0x95a507c1dd02b1 0x5343194a118502 0xef424d4a138502))) (q (q (w 0x285e2a983d6942b 0x1ebe18480830f5d 0x1ff440684590ee9 0x28660fc851c8ffb) (w 0xadc28b821b0a6d 0x86c0da4a1b8b4a 0xfb41904a1d82fa 0x155418b4a1f866e)) (q (w 0x28861f18570862f 0x76c511c03102b1 0x151424c8a25892e 0x16bc27687bf0b3a) (w 0x129c0f78170944f 0x11fc34c41718946 0x2dc05c807a9453 0x28b620483129457))))) (q (q (q (q (w 0x1272517c0c301e1 0x130c51444fd89fa 0x22fc34883cc9453 0xffc400469185ee) (w 0x28ce06586fe9463 0xf123e1c0e50f85 0x61c43f4a359142 0x28de0a987c690ff)) (q (w 0xc523d7c0630f5d 0x18bc1d54a39866a 0x28ee1a282ea8757 0x169a2edc0b50bb5) (w 0xe0c2314a3d8876 0x24ce0be8932947f 0x12d4520c3670615 0x15da522c6991487))) (q (q (w 0x1fb2523c551050a 0x78c28047ed8546 0x10ec22e4a498696 0xa8c21885a09497) (w 0x293e1dc8986949b 0x11f2528c6b7117d 0x155443f4a5386c2 0xa8611a82a090ff)) (q (w 0xbaa4d4c9a904c1 0x125c2198a558062 0x22942a285a50932 0x13cc1c8853c94af) (w 0x296e1ee88c494b3 0x297628382070a6d 0x26024f3c34b13cd 0x155444b49818a9a)))) (q (q (q (w 0x27ae19e89ea912f 0x26aa3d3c54f0f4d 0x155c4d14a5f8a9a 0x1e262d787889347) (w 0x1eba3e1c5570f85 0x131c50e47af81c2 0x24ce2638932943b 0x218a4bcc00b12f1)) (q (w 0x155444848638a7e 0xbce22082f29123 0x286a4fbc4cf13ed 0x6fc1164a1b898e) (w 0x150425d422b8456 0x132c513422d896e 0x12ee2068918896f 0x2692179c37505e5))) (q (q (w 0x4e43d549a58506 0x10042038320944f 0x27ee21589fa94c3 0x10c42d289b50df9) (w 0x2552531c0c9057a 0x1bf42d283c50062 0x299621880c9057a 0x982524ca49020d)) (q (w 0x29a60b48a678c42 0x29a435a83110911 0xc460b484a7033a 0x15ca535c13f0489) (w 0x41a536c551050a 0x2602537c8cb0256 0x107c3e64a718a2a 0x13b452b441f8af6)))))) (q (q (q (q (q (w 0x12042a54a578b5e 0x29ce1a285a48903 0x29523e2c2830f89 0x29de24c8a758686) (w 0x29b2515ca2b14c1 0x26dc2444a7989a2 0xf9c23b49b7848a 0xc424982ec87cf)) (q (w 0x29f617b84a294f7 0x29fe27a82bb0b49 0x256e2ad895b08c5 0xb5e16b84dd0909) (w 0x2a062df85ed0175 0x1ff2541c5070409 0x294c23b47fd855a 0x2a1621585a294a7))) (q (q (w 0x2a1e0f481ef0a51 0x13aa544c3dd140d 0x2a2e2928529039a 0x162a508c22f1421) (w 0xf406b4a8d855e 0x1f02547c26304c2 0xb2a548c43f0882 0xca2549c6fb0caa)) (q (w 0x117a54ac393071a 0x15c254bc461065e 0x1f0254cc54f0b5e 0x133c5234a9b86e6) (w 0x25d62a78974953b 0x2a7e39283df0e35 0x5ca53cc5af14f1 0x1c62550c5cd0c26)))) (q (q (q (w 0x9ea551c559153e 0x130c25a4aa58ede 0x14e2553c47f0302 0x16fc2f04aa98a3e) (w 0x50c2e6860c8bc3 0x2aae1f089648c1b 0x14a2556c3810fed 0x3741eb4aaf8702)) (q (w 0xd0c5394ab18aae 0x2ace358809094e7 0x2ad60da8023035d 0x1c8a55bc5470b39) (w 0x78408346e38dc6 0x191411641e383c6 0x1894349840e9573 0x90c00c860c881f))) (q (q (w 0xd4c292460d8482 0x1b743bf850b0b4e 0x18fa349c6e50d4a 0xc2425c4abb8502) (w 0x2a0255ec5530306 0x7ac2894abf8142 0x2b0616a884a8a27 0x28ca504c5551411)) (q (w 0x5844454a338502 0x2b0e023830a9117 0x12f24e8c30913a1 0x5a41304ac58616) (w 0x2b262848aae958f 0x1f02565c4e10f81 0xbc1754acd87da 0x12645118496959f))))) (q (q (q (q (w 0x2b46026818c9447 0x26b2569c3e10615 0x69412d4ad58846 0x640a041a584ae) (w 0xa94155862a8283 0x1e8e3d182ca95af 0x1982534ca690dd1 0xb64048466180f6)) (q (w 0xbfe17f84a695b3 0xf6a253c4050b0d 0x29a42b14adb81c6 0x275e02889d695bb) (w 0xb4256fc7f3117d 0x5a43fe42d1847e 0x98c050860c95c3 0x21340b78ac70486))) (q (q (w 0x18841568261073e 0x1c043b387090bba 0x100c43e4ae38ee2 0x136c1c0896295cb) (w 0x21be151886e95cf 0x2ba638186bb14f9 0xe045254aeb947a 0x1af438287709497)) (q (w 0x12143aa831495db 0x199e3338aae8eab 0x2212577c6c90b55 0x2ba43e84af195da) (w 0x2a4c4264ae98a12 0x1dc43d882ca9527 0x12e025830c95e7 0x2bd621e850f0b4d)))) (q (q (q (w 0xe22360c5cb0d81 0x36441c43898cfa 0x10941e2467d846e 0xd4c28585289073) (w 0x189c0b385c695ef 0x2bee109852a95f3 0x171a57ec2130595 0xfb42c34aff8752)) (q (w 0x2c0e15485889603 0xc2a582c0110b8d 0x44c0494b07809e 0x2c2e10782ca9613) (w 0x1a542084b0d855e 0x101c23144118c5e 0x2c3e0de860e8d2b 0xd5e1a983570629))) (q (q (w 0xbaa587cb0f02e5 0x23a42744b118012 0xdfe205837e9627 0x90217fc16f05fd) (w 0x17741658261032a 0x17ea0cac6550c42 0xbaa002ca8f000a 0xb6c1db45fb804a)) (q (w 0x2c5e0e9852a962b 0x20d258cc2d911b1 0x4944e14835846e 0x2c6e20488009387) (w 0x2afa58ec0b90b8d 0x10a40834b1f807e 0x2c8e27285889643 0x91a4fdc5b313f5))))))))) (q (q (q (q (q (q (q (q (w 0x2c8a592c2ab027a 0xa9c2c44b23855e 0x18463088626964f 0x682594c18b0971) (w 0x91a595c0110032 0x1db2596c1330556 0x9023b6c1390266 0xa45074b2f8552)) (q (w 0x2cc625f8496941f 0xc72599c0d104c5 0x13ec0ac4b358022 0x2cc623f8b30966f) (w 0x9d2197c32f0629 0x145c44a4b3981be 0x126259dc187043a 0x2cf6266814909e2))) (q (q (w 0x27a259fc0570635 0x72416549e98986 0x18a25a0c2410c1a 0x27a25a1c2a50556) (w 0x21404949e9829a 0x2d1e07581c4968b 0xadc083810100e2 0x2d2e05b860c9693)) (q (w 0x71255dc14d1575 0x168a5a6c2c50586 0x76c2d24b4f83c6 0x2d4e27f85a296a3) (w 0x2d56155813d0481 0x28425abc22f1411 0x5fc59c4b59857a 0xb6e16d8ac09673)))) (q (q (q (w 0x1c9a560c0d90019 0xb2a5acc71716b2 0x73416545138a26 0x16a20e6c2af0b12) (w 0xb143f24b5b8a1a 0x28a443c8aa68fcb 0x7441204aa78aaa 0x2d7e15684ae96bb)) (q (w 0x11e2289c5130b51 0x7125b0c5b30716 0xb2a2f2cb4d0bca 0x14342934b6391f2) (w 0x2d3415b8b4e96cb 0x15142a4827f058a 0x2d9e3bf85a8969f 0x290e2648a430971))) (q (q (w 0x14a25b4c8790969 0x16c444d46a38d46 0x88456181b49137 0x80443c8367038a) (w 0x9d4264876f0d32 0x154413d82350a92 0x2db600785cc96d7 0x1f1a2e2c4c90b89)) (q (w 0x145c25a4b6f8292 0x2dce1c9832896e3 0xca251fc125147d 0x11345b04b75889a) (w 0x23d603188f4889b 0x12625b0c4fb0389 0x195436c4b779476 0x2dee28384b496f3))))) (q (q (q (q (w 0x8640d74b7d8b52 0x14245754b7f82fa 0x27ce2a689f29703 0x126c24c802f1475) (w 0x14245768a7c9477 0x150c51d82589707 0x79c0e24b858a82 0x8c40a281c4970f)) (q (w 0x1a845c4c25704ba 0x23d610f88f49717 0xca2565c4df1595 0xb3a5c6c4190852) (w 0x2a1c5504b7996f2 0x14ac1aa8526971f 0x2e4e17588509723 0xca25cac42b13b5))) (q (q (w 0x2d925cbc417084e 0x237425a4b658416 0x2dae0c08b6a91bb 0x2d025ccc52312b1) (w 0x290a5a0c6550bba 0xab45164b9b8302 0x2e7e4d084a4973b 0x1c225d0c8770019)) (q (w 0x10143e04ba39682 0x133c2bb4ba5881a 0x1b0636084e6974f 0x1e4a5d4c39105d5) (w 0x2eb62c58bab8f02 0x11f25d7c2c504fd 0x15445cd4bb18722 0x2ece07680fe9737)))) (q (q (q (w 0x57a5dac2850b89 0x15345214bb7956a 0x219643287d09487 0xb3a009c0130631) (w 0x16aa5dcc125042e 0x2e8e3df82a31746 0x152411a8b710389 0x2eee2aa8b4d04fe)) (q (w 0xe1a5dec5b10e39 0xa145b54387824a 0x24cc15b892896d7 0x2efe164852a9253) (w 0x1d1a3b6c1370ed9 0xc725e0c749132a 0x9f40d04bc386f2 0x71428d832884fb))) (q (q (w 0xdac1b68298978b 0x208443442998a36 0x14740ff82010406 0x2f1e3bf87d09043) (w 0x20825e4c3831161 0x29044a448218532 0x2f2e3ed86489483 0x1682369c8cb0da5)) (q (w 0x2cdc24d4bcd8af6 0x13425c4b37892e 0x2f3e34f845c809b 0x19042e086bd0621) (w 0x2da425c43118272 0x140628085a28d7b 0x29c25e8c4f30a79 0x29c62cf87f50a8a)))))) (q (q (q (q (q (w 0x26045e9c5170389 0x2f5627a85450afa 0x16945ebc4f50389 0x16842a2857d1242) (w 0x2eec06f830a97b3 0x4ac0c3844d045a 0x15545524bdb856e 0x2f760f98536954b)) (q (w 0x2b1a150c2a10389 0x7fc5ee43118622 0x2f7e0ea853c97bb 0x132c23f8a77130d) (w 0x288c5ef849894ef 0x288c0ea849897bf 0x1364178875497c3 0x145c5ed4be386e2))) (q (q (w 0xafc15b842b0792 0x295e2658a5697b7 0x260a5f2cb4d023d 0x7dc1144be7897e) (w 0x187a0fbc09d012a 0x17345a14229969a 0x1da431d826097d3 0x1934165463b82c6)) (q (w 0x2d862be8b6097d7 0x168c27d8b4d0541 0x14244c987208543 0x20844c94bed8a0e) (w 0x20404582ce9043 0x1704311864b032e 0x58c13086410eca 0x171c5a185e70a1a)))) (q (q (q (w 0x1692045c2130b9a 0x65e15b85a116c2 0xadc0e284ff0b49 0x17060c38bae89ff) (w 0x1f1a59bc2eb166d 0x2faa3e3c4fb16a2 0x1643294b518cee 0xbcc285888296c3)) (q (w 0x82c5a1488386ea 0xf3e1e788d2975f 0x9025f5c0111656 0x44c04a41338266) (w 0x1e8e3d1824697df 0x19322e0c5550b81 0x28ca5f8c2cb11b6 0x153c5554a33845e))) (q (q (w 0x2b561ee8ad49557 0x29625abc28116ad 0x15544904a598b66 0x2fce2a983da9243) (w 0xf5a56dc55715b5 0x13145ea4bf58aae 0x2d3e2a08b4e97ab 0x232494c4c71251)) (q (w 0x1c4aa4bf7857a 0xf1424a89af17f3 0x10c412b85470b46 0x26be15e80c904ba) (w 0x15e424789ad05d9 0x16741f183bf068a 0x16c4433853f0846 0x298e5318a6497f7))))) (q (q (q (q (w 0xa8247ac12911e9 0x153450542a1856e 0xaf421588de9417 0x13b44ee88a491bf) (w 0xdec02e884a914b 0x237e14188de9097 0x16842d2857d17ad 0xa1438b4a65856e)) (q (w 0x14fc2a3827e97af 0x2d3445a85e497fb 0xc544258318916b 0x2ffe3cd86169097) (w 0x1bf21e7c3cf0341 0x1bf621582bd14de 0x292408386d31509 0x1bf42d982bd0856))) (q (q (w 0x144449d89568da7 0x24ee2d789c48dfb 0x29be107820b0c55 0xbaa5c4c2bd1711) (w 0x152413c4c018676 0x28945f34c038a82 0x3cc1fe4a2588fe 0xff60e787e281e7)) (q (w 0x23b615e88ed0389 0x145c50e8ac31571 0x15142d04a1d8386 0x2b0e06782629573) (w 0x9142ee87090b55 0x288438e843b0272 0x1c7c38c84c50b5e 0x155439287150e26)))) (q (q (q (w 0xa245054c058742 0x682602cc050e66 0x16c45104c0797fe 0xe601c81769813) (w 0x2ffc28686110ed1 0x84c15282ab155a 0x84c09c80590f46 0x84c09c843b180e)) (q (w 0x84c16746118942 0xca42bd86d48f47 0x48c23e8a5313d6 0x108c5e5864d0f46) (w 0x184438e83e30b62 0x1c4c38f87230e32 0x30141d087250e2a 0x12dc52783e48c23))) (q (q (w 0x29da36ac93b09da 0x13b425b86d51442 0x1b56260854d0b5e 0x12fc2768a251401) (w 0x294e2168328949f 0x141c51e4a778836 0x1304604871d1326 0x1dfc1d087190a9a)) (q (w 0xe0428385290d9a 0x1c7439189930426 0x15342608c090daa 0x184439287130e32) (w 0x1182308c3a10792 0x3043e946a38d46 0xf1e01683c6980b 0x1e4a603c2e91032))))))) (q (q (q (q (q (q (w 0x157c36e8c0b8efe 0x303e0c381c4981b 0xb3a608cc0d0c21 0x19225d7c2cd175e) (w 0x31c0834c138bba 0x2a5404a4c1580de 0x26a60bc0ed021e 0xd86043811f06c2)) (q (w 0x306627c82e30939 0x2d0c02f8609024d 0xb2c1678b5b033e 0x168c2a3827b02c2) (w 0x84c2aa822909f6 0x306e15182ca8c13 0x1c7c27d88970389 0x16842a3857d0c92))) (q (q (w 0x1c642118713133e 0x2bf43914c1d8742 0x91c09c871f149e 0x19541d087190846) (w 0x1c742af86e90bba 0x1c4c38a86111822 0x304c304871e949f 0x186c32a87130e2a)) (q (w 0x812304c71d0846 0x8ac0e2851b030e 0x1bc03c80770652 0x3b40758111021e) (w 0x340638101020e 0x108c30480df01b2 0x16cc09587230e3a 0xa3c52782a3183a)))) (q (q (q (w 0x1c6438a87170ab2 0x1dfc37485dd0742 0x304438e855f0dba 0x13c34c40798c22) (w 0x6c2087c4c91736 0x7d40e242059432 0x8b43bf892683eb 0x1a2c23082f10d3a)) (q (w 0x16c45da422b8876 0x6042aa8a448c13 0x1a2e2e082b68c23 0x2d0c0758077170d) (w 0x31c2e68101020e 0x2d345fe4927801e 0x292408385a300ee 0x53c40c4077818e))) (q (q (w 0xd9c1024a1988fe 0x1dbc12286990262 0x1842522c1810a92 0x15542a48a451152) (w 0x2d340a381b2948b 0x37c06c800d04da 0x293e4aa85a29493 0xadc0388b090205)) (q (w 0x17045a681ab035a 0x6042aa827f04f6 0x1bc0958c168357 0x2c265a18242835b) (w 0x2c24105850d03e1 0x184c2f381750102 0x17743f785cd0b8e 0x1284040c3a90dd2))))) (q (q (q (q (w 0x191a0bac6dd05e6 0x82e1bd81f1874e 0x143426e8a910b55 0x5d42f3c9ed0dc2) (w 0x29ac12182a50592 0x1a9437485dd164a 0x156c36e877f0dca 0x1fbe06f85c082eb)) (q (w 0x130c5538611148a 0x181c093461188fe 0x10fc16b86078c5e 0x5d417c8057079a) (w 0x1d8c17986df0ebe 0x20202bc55b0dba 0x90c15282c90bce 0x1dfc17986e50d4a))) (q (q (w 0x17745358b250dba 0x181a040c55b0dd2 0xc6c21f82d7070a 0x15c04082f9079a) (w 0xf2417986110e3e 0x115438b81930942 0x1b7c3af86e90bba 0x1b9c1d786dd0ec6)) (q (w 0x2f6202bc7230ab6 0x15c2d984c717b6 0x1c6421187170aaa 0xea42e640578742) (w 0x156c37485dd14d6 0x10fc16b86468103 0x1c7c04082f9079a 0x1d8c1798baf0c22)))) (q (q (q (w 0x1b7432a85dd0ebe 0xf242ad86e90dbe 0x1c5402b87170e46 0xa8c376408180f2) (w 0x2042d984c717b2 0x1c6421187170aaa 0x1e438a80570742 0x8d45c381bc80af)) (q (w 0x340d5860311ea 0x20fc03b870b024e 0xa8c15282c90bce 0x48c1d087190302) (w 0x1b9435286dd0efe 0xf24308871f164a 0x1c8c2ad86e90bba 0x3447a8b4c8103))) (q (q (w 0x20fc03b870b04fe 0xb2404085e7148a 0x2c9437582a3054a 0x15541e486110e3e) (w 0x33c1d087190302 0x1dfc37485dd0246 0x156c37286a50dba 0x1c6421184550e46)) (q (w 0xea406a40818742 0x20fc03b800d006a 0x184437582a30256 0x1c6421181810792) (w 0x173c2ee80cf0742 0x156c3748655175e 0x1e438b80810e46 0xa8c36d40778e2a)))))) (q (q (q (q (q (w 0x16cc2638bd90abe 0x1e438b855500ee 0xe8438c84230e2a 0x303438e405780ae) (w 0x3202bc05700ef 0x37c06c870b00ca 0x8ac13b81251492 0x43c06783810a92)) (q (w 0x18243918b6b0e3a 0x1c942648bd714f2 0x1c5c2aa818100ae 0x206a02bc3c900f2) (w 0x2da443440798182 0xca419587c08103 0xc1c21f844103de 0x15ec43185ab0b52))) (q (q (w 0x2d94587417582c2 0x2a142d984d90e46 0x1db400681750b42 0x98406980d1124e) (w 0x1284095807904c6 0x10c415582a50546 0x1c920bac3a10e32 0x1a94121817500ee)) (q (w 0x1b9431085dd0efe 0x1eac2af86e90dba 0x5d638a80570e4a 0x2fec60484c90511) (w 0x15341d0871904be 0x48c14c851c8357 0x2ae41678bd51302 0x79c0f485a10b4a)))) (q (q (q (w 0x29ac1218aa10546 0x4c410245e78942 0xd9c45482451746 0x11fc4c988691486) (w 0x97c1e485e70e3e 0x13240c9843b0a9a 0x33c59985dd0caa 0x9840b0826301a6)) (q (w 0x10c43c987090c42 0x22a102c3a10e32 0x59c02e87651666 0x2fc43b481a10c62) (w 0x220c5ff81390c92 0x1c8c26082130e3e 0x1c4c1448a0b0ae6 0x10ec2a6825f040a))) (q (q (w 0x1c540ba81ab0e3a 0x29ac5c7408b80ae 0x118409188210e3e 0x1c8c38e84a10702) (w 0x98459980cf01a6 0x1774352879504c6 0x1c2438287070c42 0x10ec12f83c90f26)) (q (w 0x9820b3c1930e3a 0x1c7a102c26312c2 0x192409180cf1042 0x18842ee82cf04c6) (w 0x84c2d587090caa 0x16bc39181670e26 0x1c5412f83c90116 0x5d40d5871d0876))))) (q (q (q (q (w 0x15145be405780ae 0xd9c194408b8a7e 0x191417184b9096a 0x14fc2be857b078a) (w 0x25b20b3c4c308fe 0x145c5dd853b01be 0x24a453282bf0436 0x6042aa84c717b2)) (q (w 0x15ec19441758862 0x179e10881a08357 0x2b12303c2e30651 0x8a4226854901be) (w 0x6fc2aa812b112e 0xf12304c517030e 0xa3c304461185da 0x20da0baca6502ea))) (q (q (w 0x6aa304c4310af6 0x21120d5c7df089a 0xf141af82ed000e 0x86c27984ed109e) (w 0xb4616881a08c5f 0x24a2324c43b15dd 0x13142a68a1b0c5e 0x16bc2188a650a2e)) (q (w 0x1cc308462f8512 0x18462188107182a 0x2d220bac43102e9 0x186c16846db912e) (w 0x18bc50542d18caa 0xac01280948c5f 0xe1459f476d85da 0x16fc30282f9024e)))) (q (q (q (w 0x17be05e85ed0bde 0x49c30183a70c59 0x4418e88ad06f6 0xe841d485ef0036) (w 0xbcc37383af00ae 0x1c942af86dd0e46 0x17c41d480bc8bdf 0x1ba432a8723175e)) (q (w 0xe8439285ef0abe 0xc722f8c0570e2a 0x17c400d80110416 0xbcc37383af00ae) (w 0x17bc3918baf0dba 0x1c942af86e90caa 0xf240ba420b8e2a 0x5d62d983a10e32))) (q (q (w 0x2f62df85ed0179 0xa8c526812b0355 0x34405e80190482 0x5d438b826301a6) (w 0xe8438c842300ae 0x157c37485dd0c42 0x82c2d987150e4a 0x6412041758e3a)) (q (w 0x4a45a441ab817a 0xe843e987188417 0x11541e483e9016a 0x1b6a0bac05702ea) (w 0x292c091870b07fe 0x1a741158549070e 0x60460580cf021e 0xf242648bd716d6)))))))) (q (q (q (q (q (q (q (w 0x26fc38e83810876 0x8ae12f83a10e32 0x1641e6803d0671 0xea405e42f385f2) (w 0xce600d8bea85f3 0x10ec3b182f305f1 0x1842179c2130672 0x1c2c0918bed1836)) (q (w 0x1b341c3846113ea 0x84c179864b0d3a 0x10ec1d08719016a 0x8ac38987230702) (w 0xe8438c89bf0e3a 0x15c0ba8723016a 0x2f400d8b348457 0x34c0508c0b0cc6))) (q (q (w 0x26fc38e83810c92 0x1c8c05a83a10e32 0x28405e42f38e2e 0x15c11582f28673) (w 0x1aac450422b82ea 0x4e42188c0b078a 0x29e438986d50e3e 0x26fc38e87150792)) (q (w 0xe8438c8057016a 0x8ac31781750456 0x2d41d0871902ea 0xdc457d405780ae) (w 0x8ae02c85cc82eb 0xc1c25e836d00a5 0xbce05a8bca80a7 0x90a183c62b0d95)))) (q (q (q (w 0xbb450341ab8356 0x16fe25f8a24870f 0xfe408f45ef89da 0xd860428361022e) (w 0x16744d68955077d 0x22fc35b86f087f3 0x18161dc84968be3 0xfe2317c4ed0f12)) (q (w 0x25aa1fcc53f0ad2 0x14541dc86070af6 0x24ec2768993130e 0x1ade0b488be8ad3) (w 0x1b2e09d82dd0911 0xe1a36aca7d0e41 0x27721c3c423135a 0x1e243df84b70a8a))) (q (q (w 0x12de26584ed12d6 0x1b6e4cf8955140d 0xa22378c2510196 0xe1a3b1cbfb04be) (w 0xb4c559478989e6 0xa8c12183bf0c6e 0x21240d047d3933e 0xe1a410c70f1037)) (q (w 0x14fc604438793d6 0x108c265896b107f 0x267c2478a069107 0xf8c21185a1107e) (w 0x20fe53f88ec891f 0x1c52450c209059d 0x17c2f348ad94c6 0x2f2c05a83c48bcf))))) (q (q (q (q (w 0x249e064871491db 0x233a494c21d0389 0x233e21880c9057a 0x127424f847f09ad) (w 0x68416984d90262 0x85402f88b10a56 0xd8610e836089af 0xc6c18a801505c1)) (q (w 0xb8602b8720802b 0x22c619f833b092d 0xe4419449558732 0xea44ae496188f2) (w 0x277606f827e92db 0x1c8c28489150da9 0x245622689608dab 0x108c304812b0b66))) (q (q (w 0x156c36e879b086e 0x1b5636a896180ee 0x1dc24f5c7710e45 0x290e36e8a258efe) (w 0x15c36ac6d50e41 0x168c46b825a948b 0x292e4c685c091af 0x15645318473119d)) (q (w 0x1dc4628077148a 0x2772526ca450192 0xd2c04e49dd8316 0x235c2d181a7067e) (w 0x18420d3c08b0ede 0xaf4379870b025a 0x1dc52289610e46 0x1bce5b386dc8c23)))) (q (q (q (w 0x141c0d3876f0349 0x69636e877f0de6 0x340698b6d0c25 0x12841198263040a) (w 0x13645b28bf91666 0x1b9435286e90c42 0x108c36a83c506fa 0x29340c98a4500ee)) (q (w 0x168c4b4870a834f 0x69c0d4808b034a 0x1b743bf84230daa 0x258439182bd0ac6) (w 0x48c03b8a45149a 0x58413041a58c22 0x1ba431081a5034f 0x69652280c90ac6))) (q (q (w 0x2934522858316b1 0x37c5ab41a9834a 0x30c0658717001a 0x291436a81a50352) (w 0x26d42d141a5949a 0x125412d41a98a8e 0x6a412b42058b46 0xba424e41a991f6)) (q (w 0x81615e8204892b 0x6a4308c2bd1489 0x108c2ac825f051a 0x6a60d28077148a) (w 0x292a24ac1570929 0x3246bc729045e 0xb0c4c6882b121a 0x155411781c50afa)))))) (q (q (q (q (q (w 0x69423f872911ae 0x1fbc00647298daa 0xe430785c3013e 0xe638b84a103ce) (w 0x168c26c849111b9 0x58401c81c50afa 0x6840cc805d00b2 0x1c5c1098555045e)) (q (w 0x280436a847f0e46 0x1ba430d81310846 0x1ca42b186e50d4a 0x29140d2815302ae) (w 0x15640d4861111f6 0x29140648077148a 0x6a60fc81b08073 0x19140e288a90ede))) (q (q (w 0x150c1198231001a 0x108c0b382048c23 0x5344f4861100ee 0x130c50c8b6f148a) (w 0x1b540d2847f0072 0x25b201cca450192 0x1a3435c83cd120a 0x1aaa03bc2f711da)) (q (w 0x1da0b3c43b0f36 0x24436582d30862 0x1c8203bc43b02ce 0x1c7438981679062) (w 0x1c8403b871e834b 0x2e0439140778e26 0x69403b871c840b 0x1c942d7820480ef)))) (q (q (q (w 0x1de03b8714834b 0x26fc05a87890fa5 0x1c94389871f07c6 0x184621180390b66) (w 0xf8c5fd83f90ae1 0x184426987250b62 0x134e03b84230072 0x1cbc5fd87631021)) (q (w 0x298c01c807709a6 0x1dc0d2871c80ef 0x1d420d2c7210072 0x16c42d9874f1706) (w 0x1de01c81a500ee 0x69602f827d08c1 0x9f6531805700ed 0x692269cb3b0415))) (q (q (w 0x69609282110706 0x1dc308c23d00ad 0x69409888fa8d1b 0xaf447b81290e22) (w 0xe439684310192 0x1d34346872f0876 0x15b447941a58072 0x1ae602b868d935e)) (q (w 0x223c55746d580ee 0x19943678533062a 0x1eb2299c3810c32 0x1b5413e47118cee) (w 0x233a0d2c1a504fb 0x15c0d2827d0256 0xa94120407780ee 0x2a84307813f037a))))) (q (q (q (q (w 0x98c0698b5502e6 0x18842ee82611666 0x9f616c8942834b 0x11a421ac3f50869) (w 0x27408380fd067a 0x4e416c89b688d3 0x1ca606588b68dab 0x2fd4396c4370b59)) (q (w 0x1d3e28a88c68e5f 0x2be22b4c5af0ad1 0x2e642d4476382c6 0x18c42ee877f0df6) (w 0x139a3c4c24317e2 0x21dc18547ad866a 0x12e413d851507a2 0x1440c647d3896a))) (q (q (w 0x276a0c6c4b50966 0xe8438d47ef882e 0x4ac3ff83e690ef 0xf9e30484170ab2) (w 0x9fa163c201058d 0x19c0da441780a2 0xb642424067956a 0x12640ee8a228c13)) (q (w 0x404013807e83bb 0x303c25e40278206 0x112423d407f88fe 0x1fbe22287ee88f7) (w 0xf62447c44b1729 0x10f44cb48a98a7e 0x233e06e800c918f 0x136c30648d781ca)))) (q (q (q (w 0xa9c54844e189c2 0x16f42d248dd855e 0x126c01281b091db 0xac4099490d829e) (w 0x204e29f88128267 0x25860ab88af1031 0x2ca4b4c0c91335 0x23e2059c23701ba)) (q (w 0x16d44e2478b8f16 0xe161c284d692db 0x126a1f3c44707cd 0x804552499b8982) (w 0x187e0df81870c3e 0x6ce14284c90365 0x26d655a82211699 0x276e191833b1551))) (q (q (w 0x26ca500c5050a71 0x130404049b38996 0x28662768be68103 0x103a197c333065d) (w 0x1a5c2214a45866e 0x103a525c3a30d2f 0x1d9c2c44a4d8876 0xc52531c55b0dbe)) (q (w 0xd461a88a8585ea 0x2c6a550c4f90939 0x2e40024aa7855a 0x2dc58e4005816e) (w 0x2ace1af830c9553 0x2f3a562cb79155d 0x9f61c0840904fa 0x161a3cfc79f08b9))))))) (q (q (q (q (q (q (w 0x175436f4af98806 0x153404045d58ac6 0x11f407c86da8103 0x1b6e21188c5070e) (w 0x11da462c3230a39 0x2c262228415882a 0x20da4b4c42512d1 0xf7436d48378a7e)) (q (w 0x2c7607188b48db7 0x1a2e55b868b0b49 0x121259ac4050b15 0x7fc28e4b3b861e) (w 0xf0a0ffc4b90966 0x10245734b3f87be 0x12740ed887a95cf 0x11144e4487b83c6))) (q (q (w 0x152c1fd83289693 0x27ba5aac47f0606 0x125447d849b097e 0x11fc50982e902ae) (w 0x2d6614f8a2e9427 0xf0a57bcaf7132d 0xb0253dc9c114f6 0x1d7c24442c1824a)) (q (w 0xde4205846296d3 0x2de6181874e96db 0x24a1e3c031078d 0x125a1b1c09d06c6) (w 0xf5a5cac4cb09de 0x84c5624b99889e 0xe0c3d082c09737 0xc40168b3e8f43)))) (q (q (q (w 0x12cc1b583d29747 0xdac1ea4bd58aa6 0x1344a44bd786ce 0x25c086809c809b) (w 0x10862108bb0821b 0x5c60b88615143d 0xa5607f8295020d 0xf5a30ac139136d)) (q (w 0x16d423a49b7888a 0x11fc4cd438b8716 0x287e22786069337 0x256a5d8c41d0781) (w 0x49a4adc4090976 0x238a093c1bd0c06 0xabc5d246039342 0x1fe4549850b054e))) (q (q (w 0x1d942f448e38426 0x67c178861707aa 0x136c3c345e9924a 0x1e1e1ca80988c2f) (w 0x2a92492c39517a1 0x187e1e8861f10f2 0x285c07080db0019 0x285e22c82ce9343)) (q (w 0x1b1c46980590601 0x18b432d8bd18702 0x16c456a86da97b3 0x223e2d8888e8db7) (w 0x28c423c4bdb87c2 0x155c071889e88f3 0x12e1b4804a913f 0x1fcc3578b3b0945))))) (q (q (q (q (w 0x268a251c6ef0dea 0x1b2c4684a318612 0x2cee076811c8d97 0x6325f5c3950651) (w 0xfec2c04bed90f2 0x3f25fcc29f0a96 0x154c5bc4bff81d6 0x181c2778b3096f3)) (q (w 0x20de41b83da9813 0x18200ac6590029 0x9cc1ed45e18bc2 0x2de625f8b788cb3) (w 0xc5418e803b0601 0x2c760948b1c981f 0x304621e837308b9 0x304e23f84c31579))) (q (q (w 0xeae1f780a50755 0x9ea4d8c3091361 0x305e2ab823701ba 0x2bfe2878aff0ce5) (w 0x3260dc19b0d9d 0x30764e689bb0156 0xf125d9c41d1765 0x307449c4c1f85d2)) (q (w 0xf0260ec3df135a 0x80428e4c21953e 0x11fc2618b6e9847 0xac1a382ea96df) (w 0x309e5b38630984b 0x75e14981d703e9 0x67c293816116f5 0xc8c1af8a0083eb)))) (q (q (q (w 0x253410d8933143a 0x134442f89810a92 0x2bfa149c54d050e 0xf3416e83a7120a) (w 0x20ec35d89530912 0x10ec38087030ebe 0x4a1afcaeb05ee 0xf41d38aff05ba)) (q (w 0x22fc53e83cd12a6 0x1d7c21d82f706be 0x1aec41e883b0e02 0x38c50440138e06) (w 0x95c13780f086bf 0x80413f46bb845e 0x15540c3887f1077 0x241606e830a917f))) (q (q (w 0x19fc25a827f06ce 0x8bc2a5829b0016 0x28ea499c55508fe 0x30c05588bd04a6) (w 0xa5c14d89330d76 0x11fc2aa854b053e 0x2fc12d46bb845e 0x7140a9849903c2)) (q (w 0x1aec117847f030e 0x12642788c22917b 0x9fc13d81c504a6 0x1aec11780ab117e) (w 0x22f425a867f06ce 0x96a055c55508fe 0x7860a9849903c2 0x7840e28905117d)))))) (q (q (q (q (q (w 0x19fc25a83670156 0x155400586bb117a 0x712055c22f08fe 0x28ec278825b1102) (w 0x71235dc1570932 0x78412d8503056a 0x126c24c8a3b05ce 0x62c00681570d76)) (q (w 0x11fc2aa84b510fe 0x78235dc0ab045e 0x8bc23f81531476 0x9fc14d854a83c3) (w 0x62c33f829b809e 0x34117847f0aaa 0x21fe0f081c50156 0x55c51d888104b5))) (q (q (w 0x11fc2aa81c510fe 0x19fa43fc1e1045e 0x61c28d88bf160e 0x1aec117847f10fe) (w 0x12c414d830a8d77 0x24844bf81c5045e 0xa6e28a855508fe 0x62c258c1570019)) (q (w 0x220640c800c90ff 0x12e443fc18b10fe 0x1aec23f80ab0536 0x55c440429b8aaa) (w 0x21fc25a4881801a 0x155435d80ab08fe 0x13c45f887890ff 0x11fc440818b0cfe)))) (q (q (q (w 0x21fc35d80ab045e 0x220214dc87f0536 0x2ca233fc47f0156 0x140a35dc5550612) (w 0x126419482b50a2a 0xbc48582e704b6 0x126a43fc47f001a 0x714411887f0962)) (q (w 0x12e4259818703c2 0x19fc055822f0aaa 0x12c623f829b0d76 0x61c5b885950a05) (w 0xca441181c50a96 0x126451d82e704b6 0x78400681570936 0x19fc055822f0aaa))) (q (q (w 0x12c4181847f0d76 0x94c05940ab8536 0x2ac25f872283c3 0xca41738aa08537) (w 0xe8c42544b182ae 0xc541ba871300b2 0x158c37383af0632 0x27e04f82d30e4a)) (q (w 0x27c24e81531699 0x3741948a0309f2 0x155400b84b1001a 0x130c260822f08fe) (w 0xc2405584ab05e2 0xca04fc29b0606 0x3bc2c04033818a 0x37405f80f10a96))))) (q (q (q (q (w 0x2fe117847f0aaa 0x96c15c8b4d1221 0x2fc0068157018a 0x2ac255822f0aaa) (w 0x2fe04f83250612 0xbc077c9ef0939 0x2e840ab88b7119a 0x8bc23f8555182e)) (q (w 0x3c605584ab097e 0x1c721bac2b91699 0xc541b8838108ea 0x1c942b186e7075e) (w 0x16dc1ba827f07a2 0x152c12d83f307ee 0xca424e82d3005e 0x8bc23f855502ae))) (q (q (w 0x12ac17884c1097e 0x2fc14d83030156 0x78424e402f813e 0xbc00682eb16aa) (w 0xc24117847f0aaa 0xbe04f80bf01e2 0x27bc078c1cf04b5 0x8bc05f802f0922)) (q (w 0x27c18480ab097e 0xaf4077402f8e32 0x21dc38c409f849e 0x2b02017c02f017f) (w 0x54c5a6827f009e 0x27a077c22f02ae 0xc8c06c800d05d2 0x9dc13f804f0616)))) (q (q (q (w 0xbc117847f058a 0x2ac25f84ab0aaa 0x20e41f4409f8d42 0x78612d8a7b0926) (w 0x8bc06480ef04b5 0xbc2aa80ab0956 0xd24194409f813e 0x3be60f849507e6)) (q (w 0xb8c1bac42f0789 0x3406e8a2f16aa 0xc0c3e4854b01de 0x1554017809f0612) (w 0x1602017c22f08fe 0xfec17183c5085a 0x13ec21888ec813f 0xdac03f8581057e))) (q (q (w 0xfec1ee809f0652 0x28bc5ac887307b6 0x2ac26084bf01ba 0x11fc117854b005e) (w 0xd244f7409f8aaa 0x55c24a825b0b26 0xdac61140ef983e 0x62c1ed84bd1406)) (q (w 0x3ba1f4c55501ca 0x30c04f40ef8196 0x152c1f480ef001a 0x12fc117847f0aaa) (w 0x96a04fc02f0156 0x20ea077c1530576 0x15540e2807f030e 0x16021f4c02f045e)))))))))) (q (q (q (q (w 0x2d641fd83e901de 0x20ac061822f145e 0xfce06c847f0aaa 0xfde2c083270a39) (w 0x8bc0a982b904b5 0xc94509898a87f7 0x152c1f983e90b02 0x13042aa847f045e)) (q (w 0xa5c0f044918156 0x27c05584c10922 0x155423f822f0a96 0x10b41e2409f87f6) (w 0x71428d86070652 0x15ec2be80ef00fe 0x8bc2a5802f013e 0x168a03fc55508fe))) (q (q (w 0x15544ee409f885a 0xfee0a984fc83c3 0x2ac26089a70e49 0xbc0c584bd0a0e) (w 0x1fa248c55508fe 0xfcc248800d0196 0xfce07288b280ff 0x2ca248c507134d)) (q (w 0x155438d80b397f2 0x125623f83a1045e 0x22dc00680e510ed 0xae40fb44ab845e) (w 0x239409180e30e1a 0x12741518c25004a 0x784006815704b6 0x27d4293837109b2)))) (q (q (q (w 0x9bc13684bd0a0e 0x8bc23f85550956 0x84c1d0807f005e 0x1ba430d83850caa) (w 0x1a9437383af0982 0xa6c25f855b0dca 0x78624a80ab0986 0x9fe25e8c2304fd)) (q (w 0x3402a816100a6 0x4c40ab81a10332 0x12fc117847f0aaa 0xfa2029c02f0156) (w 0x96c24ec2b30572 0x186c24a81e100a6 0x84c117855b0dd2 0x155405940538536))) (q (w 0x1f2a059c22f08fe 0x96c0ab800d0316 0x8bc23f8555093a 0x130c39580b3005e) (w 0x1dfc07180ab0742 0x14c395855b0dba 0x1c6405584c30742 0x5380fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121523314164293729),(2,93694924242950647535804422),(9,14130768967046565470295),(10,119997989111270446650196038),(11,1139545960823349426),(19,66498447197157976790220944),(23,1040457421360128181),(25,7231938918596048126085),(28,139102516093015),(37,15436669071),(38,609136625549358428175966994583),(41,76170850062908623949037689),(43,139103724535895),(51,70124486732194071538958470),(53,9076626847213997441172),(54,636377351706831180215142916232),(59,1139536064345866327),(60,990909028627644563),(61,224851335888900),(63,1040457422299652277),(64,75264487748623469882228902),(68,23689920544),(69,1720513061935964326),(70,103366442524819),(72,1603336997244936233),(76,8892267488468502978700),(79,9335178530960543686844),(85,1044962122512392373),(86,633901471333153050184327495884),(88,100067639189659),(94,378313914779222020),(95,1753300),(115,216060074876946),(119,9335083925129450070164),(120,846776247694688390),(121,1126021967399051451),(134,8228184702363708260488),(135,75264155684703895750516887),(147,3542036096222341898256),(153,1387177408263987241),(154,4612140932571850973225),(160,10773132750418941878293),(179,1035881246448082985),(184,59485163849066146856971477237497135110),(186,1657439569421631529),(198,609138438975003871658447847592),(202,1950091627691679785),(203,1153060608197492910),(205,229255422976068),(210,1072086905356173637403634155560),(211,20805115959),(212,72241877799447149084442760),(213,11363572684762688667654),(214,8301732974134400450693),(217,9187518980837935972488),(222,216057927548972),(230,208928685137965),(231,12147925126),(235,12819341489),(238,71335183677961894102368397),(241,1067474069577007252),(246,170427993677839),(248,222656943734860),(250,500944830533512696605728723771656488951816),(251,594274089346039146732810502280),(255,74357793388417197140459718),(258,131948308340823),(261,1139531663681945745),(275,1153058409375523029),(276,1040432681274671254),(277,1823980390281453572),(278,1071984270166769830),(285,8707709976289488437393),(292,833265998501306502),(307,1121496921522806845),(309,563009330606374944),(314,855785096552431766),(318,4612194980717128302677),(319,40878629220687649552298099707510833302),(328,229252201406490),(329,343046002966324820440256905876797497090145),(330,76170444013856571874508940),(332,8818584112558756855958),(334,1153058409375260853),(335,135255098351771),(336,9335178527112722571438),(347,16980091054),(352,1441205211099373585),(355,131404458836150),(360,130868175544350745624223752),(363,195720653873229),(365,3320796782121629925382),(368,139100301344855),(377,1878082965008195625),(380,391859348478935044),(383,1612345297286389767),(387,33854018585804027250196524),(392,463926290647785513),(393,229256563753020),(395,1126026915603767479),(400,224306412503116),(406,229254953050189),(407,180326148710470),(412,378315014492176388),(416,53332622934048),(424,1612468993418453060),(427,180326282944580),(429,1022653928924204386568060395590),(430,4058747618660606066710),(431,8523364137141049639081),(432,4888615376302194322883018631553160),(433,7637744768020833730696),(442,117111747281044),(443,1837530776884428881),(446,1139540462862303411),(447,12987070831176427241489),(450,61151141169391593414703981282243977233),(451,9335079445721628975313),(452,33853465129440271045066768),(453,75264524615086170844102863),(463,208915598811181),(469,3505268729757492150293),(471,3514697),(483,990910679572848773),(487,34155733378734739530481672),(499,1153060607929049209),(500,69823915529300741966889110),(505,8523364137141049639047),(507,9298289548613519884462),(508,633901773859796389218060247225),(509,8449626711987857039533),(510,1139511873076895878),(519,3542193746401240399948),(520,4575224926977527496780),(521,4575211414528975290444),(522,77379554490088964776173728),(523,74356280566225577106915463),(527,140754468692149),(528,77380144799408472895103136),(538,9298167940976408625307),(550,9335137992517053178016),(564,41875083675052245073449614340533616776),(572,633893310382759229058282627132),(573,77379554463065167384281233),(576,1126035162209747122),(583,77380587629359780612186300),(584,1958009),(593,14056914439506230026321),(595,1711436585126027349),(599,14095024016102748201020),(600,76473007717344430653874309),(603,77380587629366377950445736),(605,1711436583582441549),(617,76473450461721295787819153),(619,500950148459655933253255014664145278935057),(624,6247291677090711900210938429718534),(628,37480832969667857997201452),(629,37480722248671019093557292),(639,9445872497405053059246),(640,626473226597592430477972045996),(649,115465920231072501831680060),(665,566270737003108190863321081952349697998889),(690,544961945942671368),(692,76473745654668521815842913),(710,981903480318443668),(711,4612194980716792545333),(717,623994323909329235074650570885),(735,72846488535441619373424808),(736,1040432131183337622),(737,216055242866692),(738,1153058409308160169),(739,218254266122244),(740,563000534983155732),(741,213858904293420),(742,222652312633348),(743,3318039),(744,74355948497810652302508182),(745,1139511873076895877),(746,68727597793372),(747,3579082725450534387744),(748,1531279404817883156),(749,574473397570256378651057291349),(750,3547445),(751,68725651185684),(752,1475820599486753849348),(754,8191178623127905370262),(755,162730472669201),(756,4503229787091205199684919051468808),(757,1711436584052170821),(759,76473450461726243993059496),(760,31133566489221897969254408),(761,1247550429136035916),(762,3186967),(764,3252503),(765,116561924366473),(766,544997683829129248),(767,3350807),(768,940944446718664416745642098732),(769,60480052191273),(770,71335183677961896854233301),(771,1031444175731146949),(772,195720318328917),(774,762601289559132618884565319686),(776,139103723774005),(778,454900949316870164),(779,4612194985665199046736),(781,3547433),(782,13826097307),(783,4868352778878102256251051928117414),(784,3547447),(785,15680227885003563122702),(786,213861052039244),(787,217707194990636),(788,222105241501740),(789,224854020571180),(790,216060075294796),(791,5132066196709777689115737393373368),(793,828762948898160788),(794,1531305793096949828),(796,1031425482020004013),(797,4169419054460850004009),(799,846777897297813668),(802,1040433780048076967),(803,222657145061452),(804,53332152868886),(809,1477242806694625288),(810,3547457),(811,1657393389933207569),(812,74357129229051205103542439),(814,3252551),(815,3318087),(816,179771359150084),(819,1481746407194632240),(820,3481929),(821,1121496924677243028),(823,66524480405536),(824,1387164214594281513),(825,217709342736460),(826,68915560935102388437680265),(827,1878056573977665577),(828,238048294379556),(829,563012082606710825),(830,14295687315),(833,29319845709414273399390228),(834,3579082725450399875080),(837,77380587570814084632207510),(838,1157564209166983349),(839,23019135063),(840,463922444504449046),(841,207265526022223),(842,12986944723789992796192),(843,3542202753600629358668),(844,8560329705973257527465),(848,12685058222),(849,34156213124710336557350944),(850,3481969),(851,34156139337732942207516704),(854,34155881083315910609518624),(855,3449189),(856,3481957),(859,1612345297286389801),(860,9482766001497135816791),(861,8560329705974398378119),(862,74357793388417197140197542),(864,33853944789819433645621292),(867,1477236208819634246),(868,25703145494),(869,107598124570853740258861062),(873,76472970819332340091977876),(874,454910295165706260),(877,9335174022963675193557),(880,544997684566949905),(881,16107307089),(885,66524480446484),(886,8120664096),(888,5192923325111779756711257459564693),(889,3088494),(894,56631157514287),(895,6789217068525546537093),(903,131951059410985),(904,3726512548007251353632),(916,8449568153646822473861),(918,25637412974),(919,14094285368043391598702),(935,74357830281905344760897734),(938,486444290462498884),(939,1139548160517644476),(940,101167217877125),(941,9076653869361651949718),(942,846777897163497605),(943,3416421),(944,1607847196761096272),(945,17531453724441157293981700),(946,3383607),(947,3416445),(948,10920981453922841731110),(949,170427993677865),(950,68916446482411162749247630),(951,1071984270166614182),(952,25636511847),(953,1736791),(954,6308683814),(955,2809950),(956,117107988676740),(957,1121499673590669445),(958,92370050818182),(959,3383679),(960,3137917),(961,828761849185280148),(962,4612194984565083340848),(963,8892253977669620867212),(964,563012079855247380),(965,8120573999),(966,4361173682034490242070852326752391),(967,2891897),(968,209460992016416),(969,25636380759),(970,3514721),(971,3137889),(972,495449291633590304),(973,3383390),(974,3416405),(975,29319919527918515213860884),(976,3579082714453471658001),(977,175929444081696),(978,3449173),(979,136904298913942),(980,1121499673590669476),(981,66524010545172),(982,13429734148748914237484),(983,1040449722765156487),(984,3137857),(985,8120565792),(986,60479448154144),(987,2629943),(988,1121500773102297238),(989,66524010323973),(990,1724940787072729168),(991,9445872508951536042172),(992,3320765255823988736044),(993,7932928714643804070023),(994,1153058408301519029),(995,77380587552798587014054061),(996,117110136283270),(998,1153060609606779061),(999,9445872497403912134830),(1000,210014305050718),(1001,40878649505574645177769134382422311078),(1002,121510666346702),(1003,14832804046),(1004,105015844151461),(1005,3416373),(1006,9445872508950931939516),(1007,1153060609002676412),(1008,8781695141206178586793),(1009,1139511873076895892),(1010,828762948495548566),(1011,125352715100269),(1012,138544975421525),(1013,9445854497302006636713),(1014,1153060607592603709),(1015,9445872500154771898583),(1016,3088705),(1017,3383655),(1018,16980353230),(1019,508967237341282352),(1020,563012083211083824),(1021,7932928714643804045462),(1022,563003283426680870),(1023,16980336855),(1024,68727597662268),(1025,4612100382582011887636),(1026,32988905898016),(1027,32988905865236),(1028,68726725263420),(1029,25568927782),(1030,563000534983172134),(1031,1153060608667197628),(1032,136901613240372),(1033,1720513060862091414),(1034,118761550749717),(1035,27649343520),(1036,8560320698775009263749),(1037,1333144657760428068),(1038,216195324652552200),(1039,7674638263316085088398),(1040,1333197440761012260),(1041,1108009767845454002),(1042,563000534983155748),(1043,72845455256526777146785932),(1044,201766424133708),(1045,1126035161940942995),(1046,33854018585810625662386222),(1047,1333156202632519718),(1048,463924093772029993),(1049,9224480046620339527847),(1050,100615381483667),(1051,8191345281056015696022),(1054,3449161),(1055,9445872508950931742894),(1056,3579082725450534092808),(1057,31133418946813199999303688),(1058,633900564823228747904940826758),(1059,25703145510),(1060,9664012297),(1062,1711436585461653564),(1063,76473745654672370307825840),(1064,76171182117838041390874820),(1065,9298267022917392351410),(1066,9335097462319832735908),(1067,3449129),(1068,990912327162527892),(1069,2695479),(1070,1711436585461653596),(1071,1121523864994226360),(1072,9445872477612233072813),(1073,1720513061868585126),(1074,197369921331294),(1075,9445854497301537136824),(1076,1121523316177813670),(1077,209464213676100),(1078,196271215050812),(1079,6973432271944817483812),(1080,9076811514592278274246),(1081,972895730301067411),(1082,195719848435748),(1083,1753173),(1084,131957435981998),(1085,69219342092158518741434516),(1086,4095641104608263618604),(1088,70126147164364877029589126),(1089,77380587629366377950486741),(1090,196820165517382),(1091,77380144799408473029337248),(1092,9445746394416664912032),(1093,9076870067985173766183),(1094,9076838540034976899143),(1095,1139547610023657687),(1096,576949881743031767867594260630),(1097,1121523316177961144),(1098,8781474434586324025489),(1099,1040432681274720431),(1100,544992186069606422),(1101,1139548161390158012),(1102,991326),(1103,1013431976379195575),(1104,175925014896672),(1105,846777897163235461),(1106,5192923331761462132468469508546741),(1107,1080990368634101844),(1108,1130522268155822230),(1109,1022420481855627428),(1110,140754468642868),(1111,1022418282630906004),(1112,1044961022799651021),(1113,8523224525002509566087),(1114,8191178622027588354193),(1115,8449437547608159715461),(1116,9076626847213997645974),(1117,76473819184913246393303190),(1119,70126220964835477874401430),(1120,1080995314088083621),(1121,6494006103054195196039),(1122,131957436031150),(1123,210014305001551),(1124,1130533264211607716),(1125,125355601207437),(1126,846777897163571333),(1127,968374535333134468),(1128,382848854380298244),(1129,1477242806694608904),(1130,7221379674953011468425913254453316),(1131,118209782145156),(1132,1032498819066746063026261762116),(1133,229252201357332),(1134,4612113908225844682798),(1135,633901773859710819173389476008),(1136,25636380763),(1137,37783101282032515427975209),(1139,14429888659),(1140,1585320401255964704),(1141,846776247694557221),(1142,76473708756679523212951740),(1143,1026918033095172228),(1144,120960776315061),(1145,139102718173365),(1146,95119098388615),(1147,8412706206640183353504),(1148,25635987503),(1149,9150431836806961201300),(1150,37480832969669508069965873),(1151,1711436584051941421),(1152,1878069770868924493),(1153,208915598639163),(1155,196819494363215),(1156,1720568578212225056),(1157,108312969494662),(1158,70126147164344535259332741),(1159,120960574849205),(1160,9076766462650871070886),(1161,25636380751),(1162,633901773564549401548370428064),(1163,1085494518219399313),(1164,1711436584052203597),(1165,33853944789827131569438764),(1166,33853944789827131569438781),(1167,175930249535520),(1168,8892375605650314944687),(1169,1139540462862303419),(1170,77380587593332631518183569),(1171,14295408692),(1172,1085469776657350801),(1173,7674638256168252850309),(1174,1026939476591673476),(1175,1085481319381696648),(1176,9445872508951535780027),(1178,222657614962764),(1179,217709812637772),(1180,1121517267924459668),(1181,1139547611097522392),(1182,1139547611097309365),(1183,9076626847213796114471),(1184,1080987069898653895),(1185,1878069771674361924),(1186,72845455265533976401526924),(1187,1108004270019043526),(1188,609136625549358428175966994566),(1189,8117490733720645304465),(1190,959367887847833774),(1191,6493974569610130817159),(1192,12987985061900917964832),(1193,195721459179597),(1194,72544109497576526230200526),(1195,170431214968879),(1196,208915598770229),(1197,114852565094397085915652128),(1198,243207025469734916),(1199,1585320401456857105),(1200,70126147105802138955186309),(1201,4612194984565821636688),(1202,9335174032859279851704),(1203,9335178533710866424028),(1204,123709488275637),(1205,9445872513900143747292),(1206,1121528813870391512),(1207,7010591510958125006983),(1208,210564866080828),(1209,131404995559591),(1210,9335174030109896794296),(1211,9076834030941080043654),(1212,9187514495383337353363),(1213,34156213124709237045723168),(1214,68915560935102388437680260),(1215,8892375604550803300525),(1216,9187550532977523703905),(1217,1062977070912282788),(1218,9445854497302611009720),(1219,1121526065091354820),(1220,6457112614906776092808),(1221,100615448576132),(1222,12282159236),(1223,9187519006128649724039),(1224,9335174032860353700024),(1225,1121527164602982497),(1226,1153058409308528824),(1227,210014304976975),(1228,37480832969667857997201445),(1229,1121523316177797284),(1230,227056533954630),(1231,9445872506202488479932),(1232,1040453574210543748),(1233,972895730301067399),(1234,9187491976833297457287),(1235,991342),(1236,8120623142),(1237,1126035162276864178),(1238,120960776315013),(1239,139102516609205),(1240,1040450275608019079),(1241,616566985794377865346520776836),(1242,596757223680575940098652422277),(1243,9076811514592278274198),(1244,1108004270019043478),(1245,1121518367436087446),(1246,1153058409375654104),(1247,1139547610023633044),(1248,118761551667348),(1249,175928370339857),(1250,1153058409979633880),(1251,1153058409308528856),(1252,1108007568621101191),(1253,9445746397715736666272),(1254,1121518367436087431),(1255,609139043437913678975786860679),(1256,1108012516826079367),(1257,1121528813937500375),(1258,9335137996365948010660),(1259,1108004270018715783),(1260,4169459615997775970372),(1261,596758434119235746451376439470),(1263,1139543212782297220),(1264,9076798001593768394887),(1265,123709555384468),(1266,8121098343),(1267,138554573168781),(1268,1040457421158785193),(1269,25637552231),(1270,202317723713553),(1271,1135039063399170237),(1272,1126023616800710810),(1273,1121523315305283753),(1274,1657386792661942313),(1275,636377653938286083874718392489),(1276,8892253978219376681096),(1277,1139543212245655733),(1278,139102718173380),(1279,1657454962584191024),(1281,7932955736241568268438),(1282,9335174032860353724600),(1283,1139534415280120004),(1284,8523224525002509721750),(1285,1139547611097522360),(1286,1139548160517439581),(1287,98967322140813),(1288,846777347407683732),(1290,70126147164367078200475797),(1291,1441205213448609840),(1292,1139543212379906212),(1293,77380587593334832286630057),(1295,8449613206687674122437),(1296,9445854497302006997205),(1297,71335183677961894102401192),(1298,27716886631),(1299,544991083806138388),(1300,1040457421293019305),(1301,29319882602901320300142598),(1302,1878069770600489020),(1304,1040450275608289415),(1305,959367338091946117),(1306,13135072689507143557156),(1307,9335097462319832539309),(1308,1477240606530576454),(1309,8560320698774942154901),(1310,210014103674967),(1311,193520556802065),(1312,4990064567963310287404147288637574),(1313,25300967527),(1314,4021822604766240997454),(1315,1121523865061089449),(1316,70126220793698691430146184),(1317,3542202751401538994252),(1318,28715419715616953732808780),(1319,76473782489603824617488516),(1320,163284389650470),(1321,1139532216391082190),(1322,116561924366501),(1323,9335174030110769184956),(1324,9335137996365679403184),(1325,1139534415213011092),(1326,9445818463007428960305),(1327,1126036811544305842),(1328,1837521980522930254),(1329,68727597793340),(1330,1153060609002799278),(1331,29058588710),(1332,207264854499369),(1333,1387164214124249093),(1334,1153058409375260841),(1335,224857711657009),(1336,42540427931314017858198407803970224225),(1337,1153060606586691772),(1338,121510263562405),(1339,139103053717710),(1340,1139547611097129129),(1342,196819964190807),(1343,9445872508950931742893),(1344,234198726703366148),(1345,7010555477762455486575),(1346,1477237307995709508),(1347,1657386790648406055),(1348,1139534415213011140),(1349,7464233777429770628539699872514124),(1350,208915598639149),(1351,1396268722372927506),(1352,3505273228957730586668),(1353,563012082606768176),(1354,123709689569425),(1355,1585320401457225760),(1356,9335174030110970544343),(1357,29319771904421380357472300),(1358,1121522215793647785),(1359,119311306784854),(1361,136903760986196),(1362,71939646596753318401589398),(1363,563016480385048629),(1364,1787975784867209222),(1365,1139547610023649464),(1366,508967237542723632),(1367,1657386792662081584),(1368,999917878961954963),(1369,126457864577158),(1370,8560118009301034123397),(1371,1153060608667254963),(1372,1153060608063275196),(1373,1031427681043259561),(1374,8560329705974398263431),(1375,234199826416320516),(1376,100615448477828),(1377,20804984887),(1378,508967237542346784),(1379,170431214968873),(1380,1657386792192319536),(1381,37783101318059662709833774),(1382,28715419661567709145317420),(1383,116561924366485),(1384,819750800968704151),(1385,9187491977934352736390),(1386,1139534415213011077),(1387,224854221955118),(1388,1603336998385786921),(1389,122060220711095),(1390,66527366144041),(1391,227056064061478),(1392,4612149942519012433961),(1393,563012082740944949),(1394,309518561313305554164793163820),(1395,4612194981816908390485),(1396,62129319952471),(1397,60480052535383),(1398,24093007975),(1399,6308683798),(1400,7584145478),(1401,62129319673904),(1402,210013633912911),(1403,1720577375378989104),(1404,1711436585126076507),(1405,1657386792527724585),(1406,175929444237353),(1408,1711436585126060123),(1409,1711436585125765173),(1410,1787940598146211846),(1412,77379554476576516559511712),(1413,175929444237357),(1414,175930249977901),(1415,30829748429675369062522886),(1416,116561924366483),(1417,58488547110658666822460959487942819872),(1418,1531274456545263621),(1419,13577312588992682000429),(1420,126037453499358650271760469),(1421,563016480385048636),(1422,999917327058567313),(1423,319784162389303300),(1424,8301958174457740820620),(1425,208915598712877),(1426,1387164214124453908),(1427,208915598770235),(1429,1333091880732368901),(1430,1387137825308483604),(1431,1387177408666705956),(1432,1085497268072390852),(1433,170430141227027),(1434,1711436583985127484),(1435,5132024103121443089840328007811204),(1436,855785096552456327),(1437,999919526551486606),(1438,1085493419445690537),(1439,1121514519011033236),(1440,130869909592343467457134598),(1441,222105442885678),(1442,6494042131851214160008),(1443,11678351515),(1444,9076811514592278274183),(1445,6247229771624459081445420520611846),(1446,12819292332),(1447,626466274536057191738836697236),(1448,454896551270416425),(1449,9335178522163913654445),(1451,1040432131384615062),(1453,25636511791),(1454,1387168612640792621),(1455,14095024016102748201013),(1456,12101573072442370629639),(1457,210028196233263),(1458,202317723697199),(1459,3383406),(1460,229254952943652),(1461,9187518997881305768086),(1462,1585335794821341216),(1463,1139537714687090857),(1464,74357830281905344559308966),(1465,1013429776953229457),(1466,123710025187532),(1467,70126147164364328347664516),(1468,1085494519158989007),(1470,14094420485381283397798),(1471,70126220762169095992148113),(1472,62129319977047),(1473,7584145495),(1474,74659729681894428019957924),(1475,12483657775),(1476,9334881263145949929620),(1477,828761848916811924),(1478,15101305038),(1479,7464206539423253271344979938164740),(1480,1657386792527716400),(1481,623994323909329235074583462020),(1482,9187564042126802657476),(1483,139103322218702),(1484,1108005919353659542),(1485,508967237542289440),(1486,1878069770600489013),(1487,7382818854),(1488,74356280539203979342659716),(1489,1121514519010779269),(1490,37782363340203724858834988),(1491,9187586560124268249257),(1492,8892344070006422151300),(1493,25569271895),(1494,563003285909987388),(1495,1819630178901860384),(1496,120411020501140),(1497,986405427121127564),(1498,1153058409308151977),(1499,4706083584322330994628697534021797),(1500,175929444540433),(1501,72846340961463739788607638),(1502,141304224751712),(1503,13577312604387119964193),(1504,77380439942792452984569952),(1505,1477234009259409416),(1506,8818584118607547416748),(1507,227056735281246),(1508,1477234008655208465),(1509,1878056573507805204),(1510,1153060607593504956),(1511,1873550777609060432),(1512,446504633733264354895377291546293881569321),(1513,1085498917339480236),(1514,70126220951342823417438406),(1515,1076479072627450006),(1516,3657476037138576169212561065801181156451319849),(1517,139104932864215),(1518,9445818463007429484711),(1519,5192893616968946859784893688610984),(1520,71335183677961894102442152),(1521,1067468024007401540),(1522,8191178622027588354190),(1523,1085497268072390820),(1524,2250741493062791380996),(1525,1085487370991157393),(1526,4990067043843388858156450749726888),(1527,62871189996858036395802760),(1528,32988905996308),(1529,1040453574143295638),(1530,999917878961954966),(1531,139100570427539),(1533,1139547610023633080),(1534,1130507972356915350),(1535,846779545021481100),(1536,116562259910788),(1537,1022421581367271574),(1538,139102718173331),(1539,70126147164368727669645445),(1540,72846304058987637320040653),(1541,27716755543),(1542,8120967255),(1543,99143944944950097314693188),(1544,193520556802127),(1545,1040457422433755271),(1546,8117526762517664243845),(1547,968375087236694163),(1548,9335083949870810767524),(1549,202867143909444),(1550,1121518367771648213),(1551,1031445275242299525),(1552,990909025942962262),(1553,131957436039359),(1554,14228693133),(1555,2531438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691381,get4 s2691381 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691381 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c0c584910979 0x14c017847f0aaa 0x14e05584c10e4a 0x340ab82bd01e1) (w 0x14c11780e50167 0x2fa078c07f017e 0x3c603f80f101ba 0xca415d8a7307f5)) (q (w 0x15f4233844907d2 0x21cc2a583db07d6 0x1fc07880bf002e 0x14c05584c1005e) (w 0x7862aa847f045e 0x12c4006818b04fd 0x12fc01780f1002e 0x11fc11780530156))) (q (q (w 0xf6a13fc1e10aaa 0x2fc13f84490aaa 0xa6e017807f01e2 0xfa6424870f033d) (w 0x2f5c25e818b0165 0x2fc13f829b07d6 0x1304017807f01e2 0x11fc11780530156)) (q (w 0x261a017c1e10aaa 0x194a029c34b068e 0x1c8c424870f0cce 0x1fc460809680ff) (w 0x20b203fc5070e26 0x7ac291835907da 0x195416585ab0b52 0xcdc36e877f0dd2)))) (q (q (q (w 0x1d9c156858b12b2 0x8d43ec40ab8dbe 0xc8c19284528167 0x2cc453a8a1881e3) (w 0xcdc41441e189da 0xfb440085890a26 0x1d9c37486550b16 0x157436e877f0dbe)) (q (w 0x9fe4d3889d06b2 0x55c12b82330019 0x100c54d429b84ba 0xc9654b845f08c2) (w 0x188444e83cb04c5 0x28e21a3c55d0dd2 0x1d9c19785870662 0x156c37383af0dbe))) (q (q (w 0x476075811c8697 0x123a1e5c44b113d 0x32c4b043fb8b62 0x118625f874e88a7) (w 0x13fa247c5571221 0xc0c5ea44338866 0x125609488b48923 0x2021fcc56707f1)) (q (w 0xd144ed408188fe 0x12ae16c8b68893b 0x1e82258c5550fa5 0x64c1c244bd824a) (w 0xa540ed8106870b 0x136459841db941e 0x12d40f9818c89fb 0x5345bb44ff8a72))))) (q (q (q (q (w 0x162a289c47f13d2 0x734300455587da 0x1d9c38486550812 0xde434a45678e02) (w 0x1f427b834c8b27 0x16561538ba489ef 0xf02300c5b3133d 0x300427f40c18182)) (q (w 0x11fc2a98157029a 0x13fe25f8b3117ce 0x27ca329c4cb13a5 0x238c42e4667850e) (w 0xe5e1cb89448cff 0x1a561d080390e75 0xd4e1aa83530b4d 0x280a1aacb3d0389))) (q (q (w 0x8d41aa470d81ca 0xadc3ab42358a92 0x1056223841486ab 0x180a387c4d113a5) (w 0xc2c0ff472b8a12 0x8bc14086fe8e9f 0x1e8607689f08dff 0x270a3e5c6551385)) (q (w 0x12c23e9c55d0fe2 0x1c5c944b18302 0x11fc0ff89490646 0x18ee31d8b428fb3) (w 0x21d23f8c2111039 0x20a6343881d8d62 0xb6a41ccb2d09d5 0x20ee1db83a3074a)))) (q (q (q (w 0x243a3fdc22f0ff5 0xcdc468484b8862 0x1b2a43fc2d9076e 0x17fc54746cb92a6) (w 0x17fe1d183a50642 0xdde26d8af906ed 0x222244fc2231251 0x2e942c348898256)) (q (w 0x22f621b8340916b 0x2c8a3e5c7cb0e11 0x1e46157820d0f22 0x1ec645087b10f25) (w 0x1e4a460c5bb138d 0x1b0c2b347cb8f96 0xdcc17a85d68acf 0xc8427384a68baf))) (q (q (w 0x1c441348e38d8a 0x2396092895e904f 0x1ecc0f481eb0951 0x7ae2b186dd0fe6) (w 0x12a6205891908b9 0x2faa482c40b0c59 0x1140c84911871e 0x137c5df85888323)) (q (w 0x1564610437b86f6 0x17ae19985ea89bf 0x25fa16ec2dd0909 0x2c2248cc47f097e) (w 0x285412e492987ba 0x1341ed49339156 0x220418489cf128b 0x1ce2440c47f0aa6)))))) (q (q (q (q (q (w 0x216239cc0390742 0x304441d441d883a 0xe54279834c90b3 0xc5444685289293) (w 0x257e4d8800c911b 0x2f823bcc0c70ef1 0x111c3d0452f8a5e 0x188e47c8622888f)) (q (w 0x141217cc01905f1 0x7441234505837e 0x1d123d0c2b10b12 0x1ce43a146958d2a) (w 0x1d0e2058ae48e73 0x266c129824f020d 0x279c2818349068a 0x258611e82888e8b))) (q (q (w 0x2ea24cfc1e1096d 0x55c51149cf8062 0x214428182eb0932 0x6fc0c4830b0646) (w 0x11fc0c684b50966 0x636027811e8313 0x12c22b4c569133d 0x13044908285046a)) (q (w 0xef40ed423588fe 0xffc09484970932 0x25642c5870b09b2 0x1c0432a87670582) (w 0xab43898a3d0e12 0x76e55187190e2a 0x260428389711479 0x1c54156847f0982)))) (q (q (q (w 0x11a21dec409005e 0x12642df81dd0efa 0x113c19441dd88fe 0x77427884ef163a) (w 0x1aec25e870b0252 0x14bc28a87130e36 0x10242e480b5075a 0x76c1de8715055a)) (q (w 0x260411a802f0a0e 0x77639384c108fe 0x28f438d872d1341 0xef615683130e02) (w 0xf0405a8c27048d 0xef41ff84090e32 0x4c40178715055a 0x125c23f84990062))) (q (q (w 0x1c9c0ee89c70a5a 0x130423f89810a0e 0xba41a4898683bb 0x130423f8c070b36) (w 0x11fc2a6882b001a 0x2abc18986ce877b 0x1c642048213055a 0x77422a88c08783)) (q (w 0xbc1d681da88d3 0x130423f89810a0e 0x11a422a83e508d2 0x43e0878b6a83b7) (w 0x11fc08781db0e4d 0x12c62818a2283b7 0x8dc45f88c51725 0xf7c35d88d7001a))))) (q (q (q (q (w 0x130423f898103b6 0x1fa0edc46903ba 0x14740ff820305e2 0x255402989810a9a) (w 0x11fc26084550646 0x266c0a7802303ba 0x1c4a234c1db05ce 0x141c39187270782)) (q (w 0x940d9859b1302 0x11fc23488511216 0x1c00481dd0982 0x6ce017871503b6) (w 0x2a74514861f021d 0x130423f82850302 0x7764b9861e83b7 0x1264234c59114bd))) (q (q (w 0xf9435d89951216 0x2cdc00484551126 0x13040d981db005e 0x11a44c344bd88fe) (w 0xc8c1b58659097a 0xf940ee84b903fe 0x11542a68893132a 0x6cc260847f1302)) (q (w 0xdac1ed41dd83b6 0x153425c81ff04de 0x130423f81dd1302 0x11a63ff832883bb) (w 0x21e40df8a2309f2 0x11fc4c081dd0606 0xbc0ed81b30982 0x9bc5eb41dd817e)))) (q (q (q (w 0x7760ee8716897b 0x165c4158c070019 0x14740df8a230b22 0xf7c11386bb0922) (w 0x11fc260802f03b6 0x15c38d44918a9a 0x124401781b30a5f 0x130423f898103ba)) (q (w 0x15a20eec7170366 0x6cc0ee85af14f2 0x17bc52b41b38e2e 0x297a0eec02f14f2) (w 0x11fc35d890b046e 0x8d454e44918982 0x9be13783d8846b 0x56419180070e9d))) (q (q (w 0x261c4cd885103be 0x15a6260847f0a9a 0x20822c8c3e10e39 0x1bec091861b03ee) (w 0x99c109858904d6 0x214419f8a0f0d76 0x8c393872308fe 0x266c09881df02b2)) (q (w 0x130438a898709b2 0x1fba0efc713005e 0x1c74135c5b107c2 0xc0c4c384f90652) (w 0x12f444941df83be 0x12e425981ff0b22 0x130423f854d03be 0x5c4db85ba83bf))))))) (q (q (q (q (q (q (w 0x165e1738328897b 0x288c0e08bbd0b01 0x165c17583450a96 0x224c13484bd0c0e) (w 0x38c0ef802f138e 0x15342598303096a 0x12f62c8847f0982 0x12440df88791151)) (q (w 0x130423f84991446 0x2e641944491805e 0x16445eb8491068a 0x15340ef80e3097a) (w 0x20ca0efc7170366 0x6fc0e0808107ee 0x11fc2a685b10962 0x271c01784c11126))) (q (q (w 0x1d0402b85ba8103 0x2061a280808923 0x263c19183bd1725 0x70443c851d07ee) (w 0x12645118031037e 0x11fc24885b10102 0x20601784c1138e 0x1d021dec02f0ad1)) (q (w 0x214a248c0570b62 0xc8c19384b10382 0x12cc0c582690616 0x12441de8081096a) (w 0x11fc2a689c71126 0x47a040c02f0982 0x9cc138899508e6 0x16042a5827184d2)))) (q (q (q (w 0xda41b284b10382 0xbc5698323064e 0x130425a818b0966 0x1602139c47f0a9a) (w 0xc9c2588a5f0382 0x11fc2a688450646 0x2f0413483e50982 0x120c25082730b76)) (q (w 0x62c259802f0102 0x11fc2a684c1096a 0xfdc1388a5e84d3 0xdac1b684b10382) (w 0x12e40ff81870646 0xbc260847f0a9a 0x288c1a284b084e3 0x15a41388879037e))) (q (q (w 0x1c7401784c108fe 0x6cc0ef808104d2 0xbc0ef852f0e2e 0x18140ee40818e2e) (w 0x16bc276893b096e 0x1c720eec4c108fe 0xda423041df87c6 0x119420c811d0652)) (q (w 0x4ac14a411d88da 0x1c745a6811d04d3 0x13c4507802d038a 0x261c4cd89b3172a) (w 0x1304490802f0a9a 0x2f7a08ec1dd08fe 0xa52138c499139e 0x30940ee812b005e))))) (q (q (q (q (w 0x9c427884ef159e 0x11fc260802f0b6a 0xc5c14b80fc83bb 0x2b3c14f81dd08da) (w 0x9c427884ef038a 0xbc2a685b5184a 0x1c7423f84c11242 0x1c7208ec11d03be)) (q (w 0x1c5c040811d12da 0x8d40ed40818366 0x43a040c7170102 0x9d42a4869907a2) (w 0x604142854d04ee 0x2b6a087c4c9148e 0x80443c8c2306d6 0x14bc2dd411d821e))) (q (q (w 0xeec0ea85008367 0x16ec0d98b8904aa 0x8408041b387ca 0x3640888a49001a) (w 0xa142a48a0901be 0x11ac239810f03ae 0x6cc2648a6d148e 0x291c536828503ae)) (q (w 0x15242a28c230646 0x43c10088790d32 0x40608e84c90102 0x2ad40da80431581) (w 0x152450481810202 0x43c10088790d32 0x3f2080c2850992 0x29245d08021003e)))) (q (q (q (w 0x75c06c81110216 0x15342648285021e 0x7c55a8ac0803f 0x13c2648181050a) (w 0x4043f08aa50ede 0x7e26482850302 0x1e660a80790019 0x3200fc01f0e2d)) (q (w 0xa1c5fb82bd0eba 0x42e49a8bae8203 0x26c2088c39308f9 0x7dc371411d81c2) (w 0xffc23784710f0a 0x19d44be88cb078e 0xa0c26d866b0f06 0x84c06487c5045e))) (q (q (w 0x1c5c00f80810e26 0x75633d87128367 0x6ce00f81b30e2a 0x21ba0eac01f03a9) (w 0x1c6433582570262 0x73a0ebc715045e 0x18aa0edc71b134a 0xe840ed41dd855e)) (q (w 0x75438a881103ae 0x1c7c38b81b30e32 0x4c433541b38102 0xf8c1f080be83ab) (w 0x2dcc23e41b38366 0x12320ebc12f08f6 0x18643af86770fda 0xb6421581d71042)))))) (q (q (q (q (q (w 0x1c641f0826b0272 0x1c5405f87130e3e 0x1c9c2d8801f0102 0x7c04088df0366) (w 0x6cc39385b10e2e 0x1dc36d871a83b7 0x2040d9872703b6 0x37c45941b3803e)) (q (w 0x1a843bd808d001a 0x76e141822f112e 0x18da0d9c1b30e45 0x235c4af41df903a) (w 0x10c460289ad046b 0x8dc448426b87be 0x1c9a11ac8d7046a 0x1c7c38d867b00ae))) (q (q (w 0xa0c38a87230102 0x9c600f87130e2e 0x9ce109864d059d 0x1c6414fc4311271) (w 0xc5e05a80b70617 0xc2e05a80b90615 0x1ed21b2c2130e21 0xda626e850d126e)) (q (w 0x2d0c1b482d90919 0x17342e380bd06ca 0xc2c18b82130272 0x1c621b2c67b0e4e) (w 0xda61698b3f05b2 0x84c09c8059079d 0xda438f436b8e3e 0x5dc0f78aae86d3)))) (q (q (q (w 0x1d7c30d86cf0ed2 0x173430984890d6a 0x4e4250836906d6 0xc2c18b80b50426) (w 0x20438f867b0e4e 0x9c400f87130e46 0x5de38b82830e2a 0x1fd4181845107b5)) (q (w 0x15242e0820b0617 0x1c7c36a8718862f 0x19ec393817704d6 0x7c04087130e3e) (w 0x1c5c14187150e46 0x7c389417784e2 0x161c16c886a84e3 0xda638f84db0812))) (q (q (w 0x1c521b2c05906c9 0xd941e7436b87fa 0x84c09c82d90daa 0x26b44dc8a5286cb) (w 0x1c9c3af83650e32 0x1c54138867b04e6 0x1c8c040871f03b6 0x153438b80e31732)) (q (w 0xc5c255853284e7 0xb6436a80b5062f 0x494135870b0e32 0x1c9c2bb823504e6) (w 0x4e42a682130cf6 0x2040ed87150e3e 0x1c5c071872304e2 0xc5c424417782ee))))) (q (q (q (q (w 0x84c36a83cf016a 0xb6407187150272 0x5dc55183690e4e 0x2042a681db0e3e) (w 0x9c41e487230e2e 0x1c6403b871a82ef 0x8d433d8726846b 0x1c8c040801f02ee)) (q (w 0x5dc43b80810e3e 0x8d62558bce82ef 0x7e00f81770e25 0x1c5c00f81db0e29) (w 0x1a200fc1b30e3a 0x1d41ca810d0042 0x43c4da898c80eb 0x274c05f410d96d6))) (q (q (w 0x5de4e98876821f 0x16d42a68a21021d 0x7c087c4c50e3a 0xc7402c86ca8367) (w 0x76e16c86690d62 0x2e2c0df85170525 0x141429c426b8192 0x9ce5da871684e3)) (q (w 0x6cc2a6800104dd 0x245c3fa40018e2e 0xebc5e4870b09a6 0x1b5404880b50d66) (w 0x1c4c38f82d90e2a 0x1c5c14e82730366 0x1c64040801f098a 0x7c4e283df0e4e)))) (q (q (q (w 0x131414e852e84df 0x9bc3938717003e 0xab40ef867084df 0x1c7c55181df8272) (w 0x271413980810e26 0x1c5c14e871504de 0x19c2149c01f098a 0x131414e8715055a)) (q (w 0x1c4c040871f04de 0x9be00f871704e6 0xa4c1378c0b0c61 0x1f5c4d6426f8366) (w 0x1454181822c84e7 0x8bc44b894c8527 0x14c455a800c853b 0x7c26289810d76))) (q (q (w 0xa1460b826f0366 0x77c38a43178e2e 0x2d40ea848883bf 0x1bd43d286af0bb2) (w 0x8bc1f982670b16 0x102438b81df0506 0x75638982d90366 0x77e1af8549062d)) (q (w 0xc5e38b82850302 0x1c6c18b81d50e3d 0x88c03a41d58102 0x26ec194858d0e16) (w 0x38c5cc8bbb0582 0x204414986770c9a 0x28c442f82670002 0x1c7c55187130e32)))))))) (q (q (q (q (q (q (q (w 0x6cc26280810a9a 0x1c6c0ea801f0e2e 0x7c262810c8003 0x77c38b8181050a) (w 0x1d638b82850302 0x16bc39340018002 0x75600f826f021b 0x19dc38040018002)) (q (w 0x20438f81df8b56 0x6cc000843b055a 0x1d603a871303aa 0x6cc22a829d07c9) (w 0x153438b82830aee 0x1d438a801f098a 0x1f02000c0010792 0x10d407e401f8976))) (q (q (w 0x2062d889bc80eb 0x27a44fb802500d9 0x11fc2a687eb0a26 0x1d9c42e406d8982) (w 0x7561ef83be8367 0x5f45bf8219176d 0x9cc496426f837e 0x41c0848104853b)) (q (w 0x202203ec42f00fa 0x34c06885dd09c2 0x1c545778709055a 0x15342dd87eb0f26) (w 0x160c29084550002 0x41621d84c90326 0x1c6a084c14d1265 0x1c74264885f020a)))) (q (q (q (w 0xb0638c89f307c6 0x1714160868d0e4d 0x281413543178e32 0x153424183170e46) (w 0x27cc1f1871d0992 0x16644f7426b8e32 0x42417184990a5a 0x11fc4c989e9029a)) (q (w 0x1714264826b0e3e 0x1c644f983e30e3a 0xb2c0f481a48213 0xf406886551682) (w 0x1e4c3fe86490e12 0x42438a80570e4e 0x27cc38d83e30e3a 0x64c00084a110be))) (q (q (w 0xbe2084c7190992 0x98c120824301a6 0x1e4c38486210bba 0xa1c38a82ad0002) (w 0x113c3ea80c084d7 0xa4c13989a1001a 0x2a8c3fe8161023a 0x1324000826b0e36)) (q (w 0x30614387150e32 0x1c9c49d8057153d 0xa1c38c85590182 0x3014063800c8183) (w 0x9ce08e826b853e 0x1c6402b871b1546 0x1c6c2dd822680af 0x30402b84550e32))))) (q (q (q (q (w 0x1c9c08282870992 0xa1c060872300ae 0x5843bf8b7c80af 0x3062c5880d0dde) (w 0xab43c480b513c5 0x16c439187270e2a 0x1c741f1896d1442 0x1534143871900ae)) (q (w 0xab408440578992 0x15245b8410580ae 0x3245c5825702fa 0x42416082a30e46) (w 0x153408287150e32 0x1c6a082c0570992 0x217c2e287270d72 0x1c6408280570992))) (q (q (w 0x41638d83a100af 0x16c084c03b11a1 0x25ec34284dd0a16 0xb641c086ad0d4e) (w 0x1202dc217024a 0x9841228005807a 0x89e31085dd04c6 0x97445782a30181)) (q (w 0x42a6848b0262 0x138c60885fe853f 0x1e542ec80b5053e 0x1be431087a50d5e) (w 0xf2400086fb0dea 0x1b438f82d9050e 0x1c7402b8409075a 0x414264866707c2)))) (q (q (q (w 0x2fcc09288bc853f 0xc243d780e10e16 0xa8c473875d001a 0xa1c204829f0b16) (w 0x41433383e10e3a 0x1ebc080429f80ae 0x282c391805b0e16 0x1c7c143829f0e4e)) (q (w 0xf8438e83ad00da 0x16e08280570cce 0x4c426c876110e9 0x151445585070b46) (w 0xc240c18abd045a 0x16c1ff82bd0202 0x1c9c50587230702 0x1b438e871f053e))) (q (q (w 0x1324333828707c2 0x16e0828057075a 0x6c42b680431361 0x7e40af81af0b3a) (w 0x13642d182b7057e 0x8b42a2850713b2 0x1c1848183157a 0x16b2021c4830992)) (q (w 0xf6421b80cf0d92 0x9bc033406d87a6 0x12b40fc806d0ada 0x5f426480010a9a) (w 0x1b622c85ac80cf 0x198c32a877f059a 0x8b417883150cda 0x19e0be84c900ce)))))) (q (q (q (q (q (w 0x19c29183b117e1 0x16742d182a3056e 0xe041ff87150a8a 0xfc5c7406789b2) (w 0x98409f83a50d8e 0x89c41e86a504c6 0x1c2438187050c42 0xe040c984a10b52)) (q (w 0x57e11387088203 0x19c4c085070201 0x120c00083c90992 0x1c9c16c83810086) (w 0x15c38a83ff0812 0x98a021c10500b6 0x1ad41808621007e 0x18b432d84850eaa))) (q (q (w 0x425089d90a16 0xf2416c80430702 0x41402b8401080e 0x5f41498468807f) (w 0x16bc50d8a6509e6 0x2012021c1050992 0x215408b81310246 0x3419480db01d2)) (q (w 0x80c28d890d0ffe 0xadc0be81f90402 0x19e609847f0546 0x168c098815f0115) (w 0x11a423f84f910aa 0x19c1e4851d02fa 0x1c240368bae80cf 0x9843b286210c96)))) (q (q (q (w 0xc0c323886902c2 0x264c2838067069e 0x10c391803f0e3e 0x102420384010e4e) (w 0x1c5408280570992 0xfe1ff800100b6 0x1c3c39183b10f11 0x1c54156810500ae)) (q (w 0x4141f080810e4e 0x16c01f871d0992 0x1c8c1d9858e807f 0x30423f896d0e3e) (w 0x414264854d07c2 0x1c5415680570b92 0x19e01f800100b6 0x1bec310800504c5))) (q (q (w 0x1b615687fd0b16 0x16131800504c1 0x260c38f40c18c42 0x1c72080c4d909b6) (w 0xab42e4806700da 0x1c5402b81050792 0x19e01f800100b6 0x57e2be823914bd)) (q (w 0x141c11387090b51 0x242c0af8645096a 0x13e442a89870262 0xf2426480010a9a) (w 0x11fc02b805b0e2a 0x1c9c5b781051826 0x10dc090418380ce 0x5c2d680b1015e))))) (q (q (q (q (w 0x141c11383290e12 0x12d410082030a36 0x340af8645038a 0x97c2a68131029e) (w 0x1c541e480570992 0x2dbc0828c1308fe 0x6a425a40178002 0x1c72057c645038a)) (q (w 0x16a444d85071326 0x9843108709056e 0x70c2be86bd02c2 0x2c440068025015e) (w 0x2dbc0c180171336 0x13242a6847f1826 0x16c02b8105075a 0x5e03387270002))) (q (q (w 0x1762040c3e10101 0x1994310879d000a 0x2be1c086c70cda 0x11743cf80c10d51) (w 0x33c5f940b185b2 0x424469415f84c6 0x12ac33482d7027e 0x57c31e86410ebe)) (q (w 0xbc40588437087a 0xf2416c8381015e 0x15c29080170e3e 0xfc000805b0e2a) (w 0x19c39380810e3a 0x1c2a00bc4c9020a 0x190c1c78795147e 0x5840d18261109e)))) (q (q (q (w 0xfc00082930a2a 0x5c391854d140a 0x19c39380810e3a 0x10a01fc4c9020a) (w 0x19c393803f0fea 0xa2200bc0170e46 0x26fc5fd89c70de2 0xf8c000825f0b62)) (q (w 0x109409588f6807f 0x1c541098a930546 0x25b4391871f0cf6 0x10e00b871307c6) (w 0x224c144842511e1 0xf8c01f87270086 0xfe00b800104be 0x55c1298b211725))) (q (q (w 0x11fc4c38499184a 0x6fc5f640438982 0x15343ec80430e8a 0x130423f800104be) (w 0x224c29080170087 0x80c233818c80af 0x265452088790402 0xf843ec80430312)) (q (w 0x97c2a6812b00ae 0x1c7401f80170002 0xa8c29084c108fe 0x10e39382ad0e2a) (w 0x20840fa81310201 0x130423f854d1092 0x5c38982130a42 0x1944352864f10ae))))))) (q (q (q (q (q (q (w 0x68402a81f680af 0x54c61282eb0676 0x4044c3813102ae 0x84c29084c109b2) (w 0x193c42b80170e26 0x19343b3858900ae 0x1c4c109803f0596 0x15e393812b002e)) (q (w 0x21e405a81bf04d1 0x1f640c48789184a 0x224c23583e10ad2 0x15c38a8289132a) (w 0x5c000825f0a9a 0x14842608727007e 0x1c8a021c71d0086 0x1c64260804302ee))) (q (q (w 0x2a4a021c71d007e 0x5c38987230426 0x195c5b2812680af 0xa9c36784db059e) (w 0x10c38f8057055e 0x43c39182130e4e 0x15e00b87130c9a 0x84c3fc850d0cfd)) (q (w 0x43c39180570ece 0x1c4c39380430e3e 0x1c7401f8719002e 0xfc5ed80be8087) (w 0x139a01fc71d0086 0x1b0c0dc820916a2 0xcdc1ac8647105a 0x16242d585a907da)))) (q (q (q (w 0x65437d87090b16 0x235438a4043855a 0xd640ed86f680af 0x136c13e86170b0e) (w 0x137a02dc3810812 0x8d2033c3ff0192 0x1fd418183d3086e 0xfc1c0854d07fe)) (q (w 0x2be1c7884e8103 0x2abc058cc0b0d99 0x5c38982130e36 0x41601f89930a0e) (w 0x136c1c080b115f5 0x1c4c01f81050e3e 0x95a058c71b002e 0x1db42a483c30ada))) (q (q (w 0xe3c0438981015a 0x107421783290a2a 0x1c2c26280c911ee 0x1c54056c03f024a) (w 0x10ec40480430546 0x160c25083a10e32 0x400b8713007e 0xc92082c4830e46)) (q (w 0x1e443838b270f2a 0x1e4c21d87b11756 0x5c389803f020a 0x1f2c094870a820b) (w 0x1c4c01f81050213 0x416058871b002e 0x5c3898109007d 0xb342c28340821f))))) (q (q (q (q (w 0x1bc5d941278876 0xe3c1ca82ed0652 0x8741ff8539078a 0xa8c3508bad0a2e) (w 0x13140648127015a 0x19543e5870b0e46 0x10c38a87930e12 0x43c25085830e26)) (q (w 0x400b803f09b2 0x1c6c24181050ee6 0x302419440ad8162 0x324084841d020b) (w 0x5c35085150e26 0x1dcc01f89930a2e 0x2b438f80430e2a 0x1c4c38d80b10e46))) (q (q (w 0x2b600b80010942 0xf02058c1e90595 0x13044c9885f0a0e 0x1c4c144867b0e3e) (w 0x400b825f0e2a 0x161a084c0ad007e 0x1b3c3b384c10202 0x84c4c98507155e)) (q (w 0x1c6420480170e26 0x3845f94101807e 0x55c006810f8612 0x102422e84370202) (w 0x1b5c3ca83810e32 0x84c4c98507155e 0x5c38980ad007e 0x412f84c11102)))) (q (q (q (w 0x1b3a080c0ad002e 0x1c6457d80670366 0x1c7c26d805b0702 0x5c38988e70202) (w 0x42405683c9007e 0x19c38c405b8e46 0xddc57d40678812 0xa8c516410189b6)) (q (w 0xc1a084c40911b2 0x1982093c91f1142 0x16402e8301074a 0x49c22d831d062a) (w 0x16ac2d48913026a 0x1284380866505b2 0x19c00b87130a42 0xfc05683c900b6))) (q (q (w 0x18943ca8c1080bb 0x2ec13085ed0c86 0x2c8c00c83a50ec6 0x24042ec83a31206) (w 0x1743ce87670956 0x5c389823d0002 0xfc05683c900ce 0x49e3b5830680bb)) (q (w 0x12842d489131646 0x5c38985210002 0x240c325877f0eca 0x16c033864d0ece) (w 0x55e01f80ad0792 0x9c4568405d80ba 0xe3c4dc89d70492 0x2ec419485150526)))))) (q (q (q (q (q (w 0x270c38580c91382 0x2a8c38c857702ae 0x97c2a6871300ba 0xfc2c18001002e) (w 0x16c26280ad0792 0x10c389405d8906 0x17438a85210942 0x176000801700b6)) (q (w 0x159c60883a30c8d 0x1e541958c090e32 0x8c441187070652 0x145c03381c50b52) (w 0x2de438a897f0a0e 0x1c7c021847f1326 0x5c2a684a10e26 0x2b41e4803f0002))) (q (q (w 0x17402d84c50a42 0xfd41e881208087 0xca40ff80bf089e 0x266c28d82030772) (w 0x8c412582c7038a 0x28dc4e3854d14be 0x97c144847f114a 0x13040218727132a)) (q (w 0xfc4c98001002e 0xa2402187270f9a 0x5c000825f132a 0x15ec2be8bc480b7) (w 0x28dc01f899300b6 0x412f89950512 0x13040218727002e 0x93c539405b88fe)))) (q (q (q (w 0x16c27c8855130e 0x412f89950512 0x11fc0218727002e 0x15403f405b8982) (w 0x80c17882d3079e 0x7fc4c389550262 0x13e442a80530a3a 0x11fc22a854d0646)) (q (w 0x84c01f89930982 0x1c9c02d85af0e46 0x14e00b87130086 0x106c4d5824d0b45) (w 0x48c5cd405d8af6 0x1361b3804d0532 0x1fdc09184371675 0x80c10983811736))) (q (q (w 0x1c8c193851d1846 0x141c00b87130b5e 0x1c9c02d803f1326 0x13419440678086) (w 0x16bc391805300ce 0x13044c9850700b6 0x1c4c38f872708fe 0x5c01f825f0a9a)) (q (w 0x18ea026c0010086 0xf3c05b80b90456 0xb6409c86d516a2 0x195450b8b1880a7) (w 0x19745e8866d0cca 0x84c16c843d126e 0x19e31085fe80b7 0x2ab428585ab0e12))))) (q (q (q (q (w 0x84c38a84dd00b6 0x101c5ec405b8942 0x142c58c883d0746 0x2bec4ec86cf0da2) (w 0x1c5416c84a100b6 0x306c57d405b8702 0xb6400b871300ff 0x2b601f8381009a)) (q (w 0x151418184511289 0x13642d2859f0fea 0x15342b6856f015a 0x1c9c38c80bf04be) (w 0x2b600080170086 0x2ab436c843d00cd 0x19e26e8213155e 0x16943fa8303128d))) (q (q (w 0x2040e788ea8193 0x15142a485a3023a 0x141c064856b1302 0x2fc2a684d900ce) (w 0x1c6415e80ad0742 0x5c389803f009a 0x1fc02187270002 0x41c082bd00b6)) (q (w 0xb6401f80170e26 0x1c9c38c83a1009a 0x1c2a02dc7150086 0x66c32689171386) (w 0xfc05f80170e26 0x19e026871905b2 0x141c4c087f51571 0x1c9c2d784c50b52)))) (q (q (q (w 0xfc38080670086 0x1c6416c819a80cf 0xaf4033407f809a 0x16c391871500fe) (w 0xe6a033c0430e4e 0x151410e859d067a 0x260429a85370526 0x131422a851717ba)) (q (w 0x29c441f407f8b5e 0x19c26c807f057a 0x16c39184c50b5e 0x1c9c01f80bf0e2a) (w 0x84c029405b8086 0x8f41448a0b0e46 0xfc12f871900b6 0x1c4c02187270002))) (q (q (w 0x1c6a000c04d002e 0x1dc2ac8a9f04e6 0x5c02684830002 0x442000c0430e4e) (w 0x1bc1ce4017825e 0x1e6201fc61d01fe 0xd6434b40438a16 0x14e3508714809b)) (q (w 0x117202dc50b1595 0x1e7441d4067887a 0x206152880680ff 0x2b61588b5d0b11) (w 0x2132064c2870e29 0x4463e880ff8f02 0x217206dc0db07ad 0x21c208ec767174a))))))))) (q (q (q (q (q (q (q (q (w 0x10a400b41218a9e 0x55e44f892a802f 0x3ca0afc7090ee1 0x221c19440f3889e) (w 0x60e30383be82ef 0x1c520c4c42f03a9 0xd4c033418d919a 0x24c0238ab280cf)) (q (w 0x11e0258071103e 0xd2c58d891d0ba9 0x24e21e84390812 0xf141728bb30651) (w 0x68609487d700de 0xe2a0d1c9690e29 0x181c59841a98892 0x1ee438a41b389da))) (q (q (w 0x70e11987148373 0x14a20edc79b102d 0x1c520f4c50d11f2 0x54438a41f58572) (w 0x5160a2871482a3 0x1c520fbc2550e29 0x1d6438a41f984b2 0x8063ad871483ff)) (q (w 0x1c52101c2570e29 0x96c38a42278506 0x8ce12e87148457 0x1c52066c23d0199) (w 0x30c38a40c5818a 0x8d612887148187 0x1c52065c0cb0e29 0x52c38a423984a6)))) (q (q (q (w 0x92614087148297 0x1c52117c22f0e29 0xacc38a42318462 0x93615a87148497) (w 0x1c520a6c14d0e29 0x8f4147415382a6 0x94611e828a849f 0x5720acc23d02b1)) (q (w 0xaf438a415d847a 0x95615d871484a7 0x1c5212bc7e30e29 0x18fc38a42598f9a) (w 0x9763d4871484b7 0x1c52134c5d30e29 0x228c38a426f8cd6 0x9ce430871484e3))) (q (q (w 0x1c5213ec7830e29 0x22e438a406b80d6 0xa0e45b87148503 0x1c52143c8ab0e29) (w 0x239c38a428991e6 0xa3e46c87148517 0x1c5214fc6750e29 0x23ec38a42b3921e)) (q (w 0xae647b8714856b 0x1c5215dc93d0e29 0x73c38a42bd934a 0xb0631c8714839f) (w 0x1c52163c6330e29 0x284438a42e394fe 0xbae4fd871485cb 0x1c5217cc41f0e29))))) (q (q (q (q (w 0x22ec38a43019466 0xc8e5ab8714862f 0x1c52046c08d0e29 0x2e1438a433b9576) (w 0xd7e4d78714867b 0xb821b2c6d30e29 0x114c38a42e1847a 0xda63e2871486cf)) (q (w 0xa521b6c68d0e29 0xcc38a423d847a 0x3be07787148067 0x1c5214ac7c90e29) (w 0x1ca438a429b8536 0xbe017871486ef 0x1c521c5c4ff0e29 0x212c38a439b8ff6))) (q (q (w 0xece37f8714873b 0x1c521dcc9330e29 0x2c6438a43bb9232 0x4260848714877b) (w 0x1c5202ec05d0e29 0x439d43c191e2 0x1342d543c78e7e 0x1dfc57b43cf8b52)) (q (w 0xf4637286a50dba 0xf4e05c81370f55 0x186c29085590709 0x1a9437383af0dd2) (w 0xc6a1c2c55b0dca 0x15e21f9c19f1116 0x42a1fac57107f2 0x2c453343f78caa)))) (q (q (q (w 0x92c11540b18caa 0xf740c143f98462 0x77615381dc87fb 0x10662d581cd1521) (w 0x2a2220dc0ab0abd 0x107e3008ad513be 0x2a244dc89b70c0d 0x150c0fc442987ba)) (q (w 0x114e09c84aa886b 0x11861db83350bfd 0x2b22192c9350649 0x289435544658426) (w 0x3fc3b844678c12 0x11a62848b9e81ff 0x1b6204806d0bbd 0x105a235c1ef1351))) (q (q (w 0xec03d404f809e 0x10e4201845e80f7 0x10be217894a882f 0x83c12081d10a4d) (w 0xa94121446d8556 0x149c0e982ca88df 0x31408341d3841e 0x724120420f80de)) (q (w 0x4845a4830c8393 0xc52090c54f07c2 0x2c12186c2d506f2 0xd2c1d2831d05f6) (w 0x1eb427383b70976 0x1b7c3b3879d0baa 0x11c62ad86e7075e 0x11ce48d83590b51)))))) (q (q (q (q (q (w 0x48600083270241 0xc9e3148511134d 0x11ee130803d04c5 0x1d6612834300e9) (w 0xe9401d80b90cc1 0xc341db88d3181e 0x20ea23ec38105aa 0x94c52b448b9552)) (q (w 0x124631a822a891b 0x2c9c5b286930239 0x1b7c3b384db073e 0x18208ec6e50d4a) (w 0x19cc2f1835711ca 0x18605b8aa90b86 0x1821cfc0b914d5 0x234c20383150076))) (q (q (w 0x13a2030c3810746 0x12b646d82ad0746 0xe8c1d8880109d1 0x158c36f84ad047e) (w 0x94c2d243b183a2 0xd5c4cb44ad8b66 0x109e21387dc86af 0x12c60648bfb017d)) (q (w 0x2fc38d80390e49 0x2ba439144b18962 0xe1c23a8721086e 0x16c41f183f509a2) (w 0x22221c3c4230002 0x1c921c8c3290722 0xe1e05f871b070e 0x2f21fac0a104c5)))) (q (q (q (w 0xbfe3f982ff1666 0x4fc17f80b10349 0x188436e82430482 0xe842b086e90bba) (w 0x1f7c1f383288163 0x29f445385b3089a 0x10ac09586110d2a 0xe8401c80b10546)) (q (w 0x158436e87f30e36 0x64c25883870e72 0x1c6c03b80be8163 0xe405f40778162) (w 0x2fe41485d88163 0x14c046818d0019 0x92459c822f0fca 0x263406283b2811b))) (q (q (w 0x31c0d0408d811a 0x64c2ac84d6827f 0x6963e188ce8343 0x41c080812b0e39) (w 0x8ac17288cb0e26 0xa8c0ee83ff124e 0x136c426885d16ca 0x290c390802f0e3e)) (q (w 0x1b9438c87670d4a 0x8bc2ae83a10dbe 0x1d7c1ff8a348203 0x106217fc55d0dbe) (w 0x4c417f858709c6 0x8bc15182a70456 0x1b743bf86e90caa 0x9fc2ae86df0ece))))) (q (q (q (q (w 0xe8438c84a1124e 0xae217fc02f0e3e 0xb3c1518123084a 0x1e4c47c8b630e3a) (w 0x1c6432a877f05fe 0x15741d086e90dba 0x82420c42ff805e 0x1b7c3b386e90caa)) (q (w 0xe1e15386dd0efe 0x29f42878a4d0b55 0xd2c1f3c801074e 0x1b743bf87f305ee) (w 0x106617f87210ab6 0x4c438983871035 0x1064151822b05ca 0x186c17b834b045e))) (q (q (w 0xbfc390855b0dd2 0xca41a781f085cb 0xabc20e842f064e 0xbdc1a582a3054e) (w 0x16aa0f8c129124e 0x7c41f3432788e6 0xd2c1d6892705ca 0x1b743bf87f305ee)) (q (w 0x7c617f87210ab6 0x5633983890029 0xd4c287844106b5 0x7c439342e58efe) (w 0x2c439381010ee6 0xc040d240b18792 0x40611782490646 0x94c27a809f0651)))) (q (q (q (w 0x1c2c48b8b4d089e 0xf6c431871d1386 0x28c4386830907ba 0x155c117818b01ca) (w 0x1b743bf86e90caa 0x62e08087130aba 0x1c8c0c5867d0019 0x7c6485839c834b)) (q (w 0xa5400482530456 0x1c8c117818b034a 0x8ac33e81f08013 0x62e129822f052a) (w 0x3940c282c51405 0xf1424984d4830b 0xe54279842d0a72 0x81c424851f0652))) (q (q (w 0x6640ce8451089e 0x123c027816107b6 0x4c438980e50aae 0x2bd427441a5830a) (w 0x1c7c2438489066a 0x2d3447081c701de 0x94c1158131034a 0x1b7430d875f0efe)) (q (w 0x15642b186e90dbe 0x1c843918583045e 0x92452d871d0012 0x62c072855700d6) (w 0x2649380b10e36 0x296c0c5c5bd1159 0x15640048521124e 0x2fca004c0b10e36))))))) (q (q (q (q (q (q (w 0xd940e780e50612 0x1dc439041a5805e 0x48c2d58437034a 0x6960c98213059e) (w 0x292a0f8c0210785 0x269c2ea835909c6 0x227c11d42ff8742 0x270c0cc870b0262)) (q (w 0x1dfc38988f903de 0xc8c18386550c36 0x38c37486dd09b2 0x269c15182ad054e) (w 0x10f438d855f0baa 0x1c8c17f843b1636 0xb0c44e81c70942 0xfbc43e42ff969a))) (q (q (w 0x200427184e5054e 0x1c8444e89a70baa 0x1344d342ff85fe 0x103420283a1113a) (w 0xba026c2ff0812 0x22d217fc4a10836 0x1b142384301964e 0xa9c2c281dd0c4e)) (q (w 0x1554206891a8613 0x144418083091002 0x7342d585a90a1e 0x1b7432a87670efe) (w 0x1c842af86e90dbe 0x136026871f05fe 0x1c74178834b1269 0x68c21b826d07b6)))) (q (q (q (w 0x1c6c44e82030aae 0xab411780b1124e 0x240c2c586290546 0x1c72136c04d0e32) (w 0x1d0c38d82ff8346 0xc0615682a70162 0x298c19b8459081d 0x9b41f683010dda)) (q (w 0x269c28881cd0a1e 0x1ba436f86550ece 0x13438c889d0aba 0xad4417871284db) (w 0x249c47c81ef0202 0x1dfc05883070e36 0xa8c15382af0c36 0xd6437486dd0156))) (q (q (w 0x22744d3855d04fe 0x1c6413687210ab2 0x102c38e404d809a 0x2c0438c81a30f82) (w 0x136c08e885d164e 0xbc586871b0e3e 0x1c8432a87670162 0x143437486df0156)) (q (w 0x269c2ae83590a12 0x162a026c04d113a 0xcec3894101902a 0x7be02f87f0823b) (w 0xc7418a801100f5 0x4401d8a8080f7 0x41a008c31d062a 0x16bc456403b80ea))))) (q (q (q (q (w 0x1a8c1fb86d880eb 0x16a2136c21313ea 0x10418c43018f7a 0x77447c82ce8083) (w 0xdfc20b83210dda 0x1dfc3748655024a 0x157c37387950dba 0x6de0db871283bb)) (q (w 0x17fa0a6c14d0e25 0x1dfc374862100ce 0x15a033c55f0dba 0x1b3202bc7a50d5e) (w 0x2e9c3894309944a 0x1d9c0808242863b 0x2b5c16641018fb6 0xd6418343239142))) (q (q (w 0x136c1848524860f 0xce219ac5090702 0x154403540198032 0x2c6058871a8673) (w 0x6b407e433b8aae 0x2b6a07ec06f04e2 0x8045a681ff1742 0x2c4071844b0516)) (q (w 0x1c720d6c22f0676 0x16f41394271824a 0x1343c687270446 0x1c42ac822f001a) (w 0xa2c1008b4d03fe 0x1c2c091855701c6 0x6b605881ad04e2 0x23d446188ef04b9)))) (q (q (q (w 0x73c02982c100e2 0x9ec1408b4d018a 0x1c942a881b90672 0x1c2c0d68123045e) (w 0x262413b420184e2 0x1bc5a680530046 0x154413e820303f2 0x8bc39281cf001a)) (q (w 0x1c2c10080df01b2 0x8e0d6812304e2 0xe341c98b8d007d 0x314037892b072e) (w 0x37c0f9800d010a 0xa7c04a403f81b2 0x234062828300de 0x14fc223898d152a))) (q (q (w 0xb14042803f04ee 0x31407e403f845e 0x48c01f8053131a 0x29440cc403f8046) (w 0x1c4c13b821102c2 0x9bc1d98b4d0262 0x1c6c0e7800d04fa 0x1c8407180df01b2)) (q (w 0x1c9438580010aa2 0xfe01f81ad045e 0x73c38c82bd10ed 0x6b43928339124e) (w 0x8aa011c03f0046 0x3402985e502a2 0x47c02481fd039e 0x8bc501828b0896)))))) (q (q (q (q (q (w 0x23c019403f81c6 0x5441a4834303ca 0x73c0068329020e 0x21c07681f500e2) (w 0x47c08d8b1d0092 0x38c1178a030516 0xcc21b889c8067 0x13401f82710e16)) (q (w 0x89c39280b10246 0x22a45a9408d8046 0x4541f581c5009e 0x34081818501d6) (w 0x1fd4194820f00e6 0x38c2ab822f08a2 0x23e3ff82530516 0x256476822303c9))) (q (q (w 0x7643918175103d 0x44c04a84d909ea 0x1c4c10581030472 0x31603881bf04a6) (w 0xad438f81310955 0x21c08c80f501de 0x2c7401980c50fea 0x1b7c37286a5011e)) (q (w 0x8bc138870b0abe 0x2c407182490246 0x1c9c004871904a6 0x8c1138725011a) (w 0x10ac27a84ac8013 0x19543bf81a48067 0x1c8c2ae86e90dba 0x2401f8b4d0066)))) (q (q (q (w 0x1c94058808d0e4e 0x92438982270246 0xbbc4a440098046 0xce2d984268047) (w 0x20ea01fc8c90b45 0x14d2046c00508f6 0x15fc079408f8a3e 0x316138870a8163)) (q (w 0x20d206fc00112f1 0xdb445640d981b2 0x1e6094807881d7 0xb9202dc50d00b5) (w 0x134438940f385fa 0x3f610f871281eb 0x1c4a089c2210e25 0x5143894115828e))) (q (q (w 0x51e2678712828b 0x1c4a0a8c4cd0e25 0x131c38941758986 0x69614287128333) (w 0x1c4a0d6c2250e25 0x86438941d98436 0x196032871283e7 0x1c4a031c0630e25)) (q (w 0x924389414b8296 0x5e60bc871283eb 0x1c4a0bdc17b0e25 0x604389417d82fa) (w 0x5260a487128303 0x1c4a0a7c14f0e25 0x324389417f82fe 0x6be0d787128193))))) (q (q (q (q (w 0x1c4a0dac1b50e25 0x64c0c741b18362 0x56e0c9815a831f 0x5720acc19302b1) (w 0x64c146415d8326 0x1a60c9806883fb 0x2582100c193049d 0x14840d041938326)) (q (w 0x80e0a6849a8343 0x4210cc6790dd1 0x4ec05280bb0be6 0xb6425583a30bb2) (w 0x2ee480879d0812 0x1d4a10dc5b510cd 0x5fc006421f93ea 0x115c0f487c08443))) (q (q (w 0x7120f4c40b087a 0x672112c11303b2 0x199430c80590082 0x182c00181428083) (w 0xaac2e785cb01ae 0x90c1228b43054a 0x984002826302de 0x90a001c5dd0c42)) (q (w 0x3d44e940d7855a 0x221c09083288287 0x8ae1f085b51396 0x1cd20d4c3e10351) (w 0xa40ac42398896 0x8601080688053 0x92639380390e31 0x6da127c2ab1615)))) (q (q (q (w 0x53c40c425d835a 0xf0a0a7c17508fe 0x1dfc397427185d2 0x268c00642738a12) (w 0x2e8c13742779742 0x219444240cb8196 0xf644dd82f1086e 0x64c07a426f8a9e)) (q (w 0x61213eca9912ea 0xd0c1a28a65156e 0x132c00389fd05da 0x7c2003c5af1532) (w 0x7ec0c74025804a 0x8dc06e8c1704f2 0x9ec05981b4830b 0x53416340b384ea))) (q (q (w 0x7400d8244836b 0x7607a8a048037 0x9720f8c063129d 0x14442d441fb80ca) (w 0x97643e85a8846f 0x21b4272813d090d 0x2662141c2b109ca 0xa16304848906a2)) (q (w 0x1582146c60706e9 0xc0c25942198432 0x6640be8b70853f 0x275452c8a54856b) (w 0xa5c2a28225092e 0x54427687bf12d6 0x14dc5f1853a852f 0x5f428b81d9045a)))))))) (q (q (q (q (q (q (w 0x5bc41d417d8332 0xc60188158845b 0xbc1c541598f8e 0x108419442bd89da) (w 0xb1e1ee88871252 0x2f9a172c41516e9 0x792177c14909e2 0xbf60a4807101fa)) (q (w 0xc0e27d81490931 0x2ce05981150441 0xcba0a2c14504b5 0xe6a110c41305e2) (w 0xcbe0fa817f01ca 0x5160fa82550289 0x18212aca6f0641 0xed403d4061876a))) (q (q (w 0x72c58b4339816e 0xcee00487168397 0xedc15180b50075 0x1e741698c25145a) (w 0x21c194403b8812 0x6c3dd88d28693 0xbf627d82fc8037 0x129c5c8801f0a55)) (q (w 0xb4c2a48490803f 0x13641a9c49f0932 0xcfc1cc435b8546 0x1c404e836303ca) (w 0x6c1c08b8e83cb 0x1b9c1d786e90bba 0xcfe2af86e50d4a 0x53424c84d90ba9)))) (q (q (q (w 0x8c40fb436588fe 0x1c407e809c86db 0x5d41b2409d8252 0xdd617d8b6086cb) (w 0x28ea1bfc0e30e2d 0x73c14d4387850e 0x8c611888228537 0x85437083850fcd)) (q (w 0x54c27d823a842b 0x2cac58a415384a6 0xb6e02c82da8477 0x256c231837311c5) (w 0x240c3158a2d0592 0x8243c787670812 0x8263b3840911fe 0x1b7c37383af0176))) (q (q (w 0xab441240bb8abe 0x834157866e8713 0x90c151809e841b 0x27041df80b5068a) (w 0x3844f0438d885a 0x18c032800c8727 0x3403981f0872f 0x6c21ccc13f0652)) (q (w 0xe620d8c14d02a2 0x1bc1b143b38252 0xd3c194436380ca 0xefe0638c1e869f) (w 0x6ee0dd891b1605 0x2b5a023c04715b5 0x195416687b311f2 0xc8436e877f0dd2))))) (q (q (q (q (w 0x1b9c3ca859311d2 0xf0e44e843d0ab6 0x1c6204dc3490135 0x27e404d43498786) (w 0xe3c194409b8252 0x26e0d689f90136 0xa8c16489ff0b49 0x1dfc22c85aa8787)) (q (w 0xfb62b083e78dba 0x70404e84331281 0x2c741ea8397037e 0xe0422e84371562) (w 0x11542ac87230b7a 0x2eec16984f6813b 0x6640c08319072a 0x25dc17887f50652))) (q (q (w 0x19400688731372 0x27404d805500c6 0x23438b837f0aae 0x1c9c3ff83ed1822) (w 0x156455383eb018a 0x188409184550792 0xebc36f879d0dd2 0xd242b086e70f2a)) (q (w 0x7061278b0e813b 0xa443b880a7067d 0x1b743bf86df054a 0x18841318261007a) (w 0x1c6201ec55b0dd2 0xaac121409d813a 0xc662288b1c814f 0x1a9439184650e41)))) (q (q (q (w 0xcfe04e85630dca 0x13ec3ff83190651 0xed441c431989f2 0x2bec4fa888d0a16) (w 0x61c23f84830426 0xffc2008407032e 0x61e2c183810aa6 0x141c02c821307e5)) (q (w 0x10e449b8a8b0916 0x1284608845d08fa 0x65e1c0847f0906 0x11542ac85bd030d) (w 0x1ba437286a50bba 0x65c2b186e7075e 0xf243ca86df0f3a 0x1a9438b85830aa6))) (q (q (w 0xebc374861b0dca 0xcfc04e85630dce 0x101c19c8838830f 0x142c0cb8a610802) (w 0x1e742ee821f15f6 0xe0424187950dbe 0x1ba430d86e50d4a 0x2a9c2b186e7075e)) (q (w 0x154c1e4809d030e 0x1c7a0c3c723067e 0x158c36f875f15b2 0xca20c3c09d030e) (w 0x45c22880f70f0e 0xafc1628085163a 0x1ffc09480e3056e 0x209c2288be481ef)))))) (q (q (q (q (q (w 0x4a4071838f010e 0x63c0288ada832f 0x9e413d8437058a 0x87e2ab85470b56) (w 0x10f422c832314c1 0x158c3748655113a 0x21ec014803e8647 0x168c0838545184a)) (q (w 0xc5416d831a8053 0x1640b5819c807f 0x67617883da820f 0x3dc10f87f50b45) (w 0x1c9c38f84ed032e 0x2a9c4e182010e16 0x1b743bf86550ab2 0xb6e2b186e901c6))) (q (q (w 0x1aec0aa806913f1 0x4a43ff82230652 0x11fc5bc84bf1432 0x1c9c38f870b0452) (w 0x270c10080e305b6 0x1ba432a8559154e 0x1b7c38b84530ac6 0x1a60c3809d0ac6)) (q (w 0x2320aac3230139 0x1ba431083c91822 0x1b9c3ca86df0f3a 0x1a603481550ac6) (w 0x1dac0ca847b17d1 0x19c4360408d8c42 0x69439241558266 0x1f6c05387c0830f)))) (q (q (q (w 0x2ebc562864d0a1a 0x10a053c64704aa 0x2040534043887a 0x2ebc327883d0672) (w 0x10040218a610c8e 0x1c82021c381080e 0x2e403040a78002 0x177441e87950486)) (q (w 0x1c2438187070592 0x29c28487d1155a 0x1c8c392804308b2 0x1f7c1a787c08087) (w 0x26a030c2a30556 0x2f3403041958252 0x20440382a300c3 0x12040ca6503ce))) (q (q (w 0xb3616682558f6e 0x79c15182a500c1 0xb34040406194ca 0x1464057406180c2) (w 0x18406289250652 0x299422a83c90ffe 0x6940ec87170b5e 0x3d42d78a0514ca)) (q (w 0x101c02187250a9e 0x1e62021c3ff0802 0x18621e83730a1e 0xca2040c2cd100d) (w 0x14dc2a285191162 0x65c1d940af8a7a 0x15c2166c67d035a 0xf242d780f51546))))) (q (w 0xb6e392854f0086 0x9ba021c0430e31 0x439083df01c2 0xf7c135872304df) (w 0x10e39282db0086 0x15ca16dc0f51531 0xc560d282f1828e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,8782538404255584795088404890370088),(2,11437368682000811466773),(3,626472924402976969024393896071),(4,12281348129),(8,12101424437710540677138),(9,14130768967046565470295),(10,54500619704674185173682656166128697360),(11,1153045214162165905),(12,378322711207911430),(13,99143280947746681238495237),(14,9335174032860353331240),(15,63145794036036813738275587729404575788),(16,81922811281449),(17,5132046385739697410853281790525572),(18,118761551110277),(19,66498447197157976790220944),(20,42041622582407463009852172294735437865),(23,127008962437172),(24,887303695665373225),(25,1139543211977056444),(28,139102516093015),(29,8458388794210214603648135489921109),(30,36574175444384794032906280),(31,812115869738457612876721233938),(32,1873534831133229063),(33,76472490731062278247325736),(35,569519521387187745568343720081),(37,15436669071),(38,105015642398841),(39,9076694405056833142919),(41,12685000756),(43,1042402339380668812306992889908),(45,4612194986215491715130),(46,5132058767558347808823805551616052),(48,56631359037472),(49,79723788034088),(50,79723788017704),(51,871546361242033784811594285111),(52,7933054781343073476661),(53,9076626847211917049908),(54,4612122914875947540533),(58,1139547611097374772),(59,1139536065151549495),(60,990909028627521670),(61,15090913876957219430418),(62,7859236318339858276500),(63,15384998935373962969094),(64,3173222819635409625120),(68,23689920544),(69,1720513061935964326),(70,15975128094951786823684),(71,633898146602654646518383493294),(72,1603336997244936233),(73,309521583959909497063682515014),(74,42041865988655076600860110466766217356),(76,8892267488468502978700),(77,8892312516217432768552),(78,7933054781343073214504),(79,9335178530960543686844),(83,2039910),(85,207266331279413),(86,1711537191580508205),(87,5192918377281037429373716636500143),(88,120960977658043),(89,40878466845031459475914359228731555880),(93,309521583959895979664844660777),(94,378313914779222020),(95,454914145603846164),(96,15975267724133361164309),(97,117107988783156),(98,15033565217),(100,136901613223976),(101,9187446939737511731252),(102,954845044417790005),(107,169333179719700),(108,12282134675),(109,1108007568621101203),(111,1121515068900688019),(115,216060074876946),(117,139104932765748),(119,9335083923479846879284),(120,123160269340877),(121,227056064061519),(122,136905372803112),(123,9335137987017414467729),(126,97318390079528),(127,563012082741321788),(128,15385557452099655532597),(130,8892371100950639321294),(131,1333122117302255623),(132,1032497607963850357529677168692),(133,96718234970232388093124640),(134,141303956250748),(135,127008492937351),(136,4612194981816908365884),(137,132503030833192),(138,95118829854760),(142,1031427681042202664),(144,136904298946775),(147,6287824309252272738014882112569385),(153,1387177408263987241),(154,4612140932571850973225),(159,117111813972101),(160,10773132750418941878293),(161,1121528813467656232),(162,1139511322648936488),(163,136904835899432),(164,125905692565544),(165,90718635196456),(166,125905154768936),(167,1040457422299242536),(168,132506789388328),(169,9335083922380335226932),(170,51177813416251232398284592520507015209),(171,72845455315073572302602373),(172,42540427889220429376047691204699529257),(173,1026915284114505769),(174,1026911433608568873),(175,28991955047),(179,1035881246448082985),(184,59485163849066146856971477237497135110),(186,128108608659496),(187,633898146196763218805878522016),(188,100617059360808),(189,96218475716648),(190,77380144826407523153641512),(191,100616522227752),(192,127005875298344),(193,8449599697538260836558),(194,609136020495963651069638131753),(195,101717107474472),(196,1121514519011107012),(197,9335169525961050464308),(198,846777896961876020),(199,1035923583015108649),(200,1035927981531652233),(201,101717039816745),(202,1085487366695616552),(203,1085485721589309585),(204,132506789404712),(205,229255422976068),(206,1108007568553459783),(208,7464738912278545730738922889486353),(209,123709488275508),(210,136901614297128),(211,20805115959),(212,9187564039927376830671),(213,11363572684762688667654),(214,132503030603816),(215,8560118009300832780328),(216,72846230033291969760231464),(217,76473450461726245939486926),(218,8449437548705657290792),(219,8560118009300698333224),(220,1121500773102043188),(221,7707625168251068809559891589423157),(222,216057927548972),(224,6490650878447161492806913579343878),(225,12013690932),(228,1387141674136117293),(229,1657386790648520749),(230,208928685137965),(231,10000318516),(233,1657500592316989485),(234,1121517267924459716),(235,77379554481081215765635217),(236,132503030849576),(237,6308724768),(238,563016480384991249),(239,454915243437891625),(240,9335137995816192155860),(241,1067474069577007252),(242,4868332958840008307124918316834952),(244,63478101034983042300718225113410388012),(245,544992184458666016),(246,170427993677839),(247,22542538768401),(248,6493974569610130808872),(249,97318524297256),(250,101717106917416),(251,846777896962129972),(252,828760198978109492),(253,72846340749784110129520680),(254,136351858475049),(255,101166680678452),(256,136351857418281),(257,8560320698773867495464),(258,131948308340823),(260,8458074326306706476283066797400105),(261,1139531663681945745),(262,563016476895027232),(263,8117414157132810461236),(266,563016481458429969),(268,66524480446500),(269,9187586566721942233272),(271,945862058595681996997274026025),(272,99139259571038415852568654),(274,132503634845736),(275,136901614297140),(276,1040432681274671254),(277,9187564039927511048352),(278,841830359948497422048181936148),(279,12282388532),(280,1108009767845453876),(281,846777896022474804),(282,103916265185332),(283,25636429871),(284,1013432525932642388),(285,102769615554113014088409093),(286,76170443977821176980406325),(292,68177841807444),(293,12685107252),(294,139100906020916),(295,175929444180013),(296,136351858475061),(297,16980090932),(298,11843197051622421602325),(299,1139511873076625460),(300,1153060609606778932),(301,846777897297674292),(302,14093776392558840594476),(307,1121496921522806845),(308,1139511873076502580),(309,9335174016365934321798),(310,279807697917564024484348108832),(311,1121514519010533489),(312,1031443076219043973),(313,124829560837024840080564327),(314,855785096552431766),(315,609131789255594999869607133316),(318,76473745654660274538856501),(319,563016481391820860),(320,9076626847213594787892),(321,68726255165485),(322,487343506729533701417110764021195110711364),(323,1022420481855488052),(324,139102718173236),(325,14429610036),(326,8449590687589555871892),(327,1032498819066385770107799896116),(328,229252201406490),(329,8892375605649576943782),(330,117107988676660),(331,633901773564567417596147302440),(332,8818584112558756855958),(333,1031427681109983284),(334,1026939476592148628),(335,74357719601440902302326991),(336,9335178527112722571438),(345,120960574849076),(346,9076883578784056729640),(347,16980091054),(348,8412706206640183181364),(349,1139547611097309236),(350,626470506440724837014913581108),(352,1031425482019938356),(355,9445818456958974992544),(358,72845824380588575295676456),(360,130868175544350745624223752),(363,195720653873229),(365,9335174030109896794152),(366,195720318328837),(368,139095066730549),(369,9445872508950931677236),(370,77379554494590914934702240),(373,1139543212245655604),(375,1085494519158644776),(376,9445854497301805334568),(377,1878082965008195625),(380,140754468692020),(382,9335083928977404993576),(383,118211794960436),(384,62129789829200),(385,9335097462319832473640),(387,33854018585813373099032620),(388,24764096615),(389,9335160513813792088214),(390,1477234009796354118),(392,463926290647785513),(393,229256563753020),(394,9445854497301805326376),(395,76473819184913245789143092),(396,9335119980317231210641),(398,9187586560124268249128),(400,224306412503116),(402,8215247437049094303025087721603104),(403,115456548334816938129195052),(406,229254953050189),(407,968374534258720808),(410,563012082741321825),(413,3624304673),(414,74659729681894428019818548),(416,53332622934048),(419,8120885303),(421,68727597539398),(424,1612468993418453060),(425,6896603643066257636832965005320244),(426,1139548160517644462),(427,1720555385146433604),(429,6896593738636850556526258238758964),(430,4058747618660606066710),(431,139102516609076),(432,4888615376302194322883018631553160),(433,7637744768020833673256),(434,69823915254547073863155752),(435,8560320691626237272116),(436,1153058408301518900),(437,1139511873076510772),(438,846779546632224820),(442,12101573075742717452295),(443,8449568153646620778548),(445,14021182889409192239137),(446,1139540462862303411),(450,1031390842704961553),(451,574473397053855650222317936692),(452,68725651185700),(453,4888650045273899197649841059971124),(454,93096623288846411879784501),(456,9445818456959176343758),(457,1108007568553926791),(459,80274080735272),(460,539806240029171558733053042728),(461,7932928714642998607924),(462,139102516707380),(463,1387164216272003077),(469,3505268729757492150293),(471,3514697),(472,299615343451784293065542770725),(476,574473397238435683150463270964),(477,1085494519158644788),(478,126037453499314669202612276),(479,125908847075461),(480,120960776314932),(481,911201249501538573935767429153),(483,116556286443604),(485,123709488275639),(487,1720427840254165068),(488,207265525784624),(489,544982287713116165),(499,207264452157473),(500,1333197440761012262),(506,170427993464851),(508,102815344263220),(509,9335174023513430991036),(510,69219305198682468769243342),(520,4575224926977527496780),(525,68727597744181),(526,986405429000274068),(527,9335137992516717682876),(528,77380144799408472895103136),(532,76473634920157584555679894),(535,7859236316688711581841),(538,1112490274037334068),(560,6896786821012548052677012895490068),(562,1657386792192319529),(563,508966138433806421),(564,7584145446),(565,66527903014959),(566,13578190809065249480749),(567,169328750534676),(569,945820043958820359904084721708),(572,633893310382759229058282627132),(573,20804198407),(576,1126035162209747122),(582,9335174030110769184820),(586,999899734134145169),(590,72846340956972236466946222),(593,14056914439506230026321),(595,1711436585126027349),(596,14021110831814080708685),(597,229254953082916),(599,14095024016102748201020),(629,37480722248671019093557292),(638,1085494519158833261),(690,544961945942671368),(710,981903480318443668),(713,1585320400853245984),(714,37782363340203725060161580),(742,222652312633348),(744,74355948497810652302508182),(746,68727597793372),(747,3800466178930859606048),(748,1531279404817883156),(749,574473397570256378651057291349),(750,3547445),(752,1475820599486753849348),(755,162730472669201),(756,4503229787091205199684919051468808),(757,208915598516293),(760,31133566489221897969254408),(762,3186967),(764,3252503),(765,116561924366473),(766,544997683829129248),(769,60480052191273),(772,195720318328917),(774,762601289559132618884565319686),(776,139103723774005),(778,454900949316870164),(781,3547433),(784,3547447),(785,15681452898187068358670),(787,217707194990636),(788,222105241501740),(791,5132066196709777689115737393373368),(804,53332152868886),(809,1121528813736173783),(810,3547457),(815,3318087),(820,3481929),(824,1387164214594281513),(825,217709342736460),(830,14295687315),(833,29319845709414273399390228),(834,3579082725450399875080),(837,77380587570814084632207510),(839,23019135063),(840,463922444504449046),(841,207265526022223),(843,3542202753600629358668),(850,3481969),(854,34155881083315910609518624),(855,3449189),(856,3481957),(859,1612345297286389801),(861,8560329705974398378119),(864,33853944789819433645621292),(867,1477236208819634246),(874,454910295165706260),(881,16107307089),(885,66524480446484),(889,3088494),(894,56631157514287),(917,62129319632937),(939,1139548160517644476),(943,3416421),(945,17531453724441157293981700),(947,3416445),(949,170427993677865),(952,25636511847),(953,1736791),(954,6308683814),(955,2809950),(956,14295408774),(959,3383679),(965,8120573999),(968,563005481778749472),(970,3514721),(971,3137889),(973,3383390),(974,3416405),(976,14020912673427523215380),(977,175929444081696),(978,3449173),(979,136904298913942),(985,8120565792),(992,3320765255823988736044),(999,9445872497403912134830),(1001,66526963376145),(1003,14832804046),(1005,3416373),(1012,138544975421525),(1014,1153060607592603709),(1017,3383655),(1018,16980353230),(1022,563003283426680870),(1023,16980336855),(1024,68727597662268),(1025,4612100382582011887636),(1029,25568927782),(1031,1153060608667197628),(1032,136901613240372),(1033,1720513060862091414),(1043,8892267487368991350926),(1046,33854018585810625662386222),(1048,463924093772029993),(1051,8191345281056015696022),(1054,3449161),(1056,3579082725450534092808),(1057,31133418946813199999303688),(1059,25703145510),(1060,9664012297),(1068,106398016348957236963475462),(1069,2695479),(1070,1711436585461653596),(1071,1121523864994226360),(1082,195719848435748),(1083,1753173),(1087,841832173669268237316366843908),(1089,77380587629366377950486741),(1094,61151141045592451034640000539163131952),(1095,1139547610023657687),(1098,8781474434586324025489),(1100,544992186069606422),(1102,991326),(1103,132503634845841),(1104,175925014896672),(1123,210014305001551),(1128,382848854380298244),(1129,1477242806694608904),(1133,229252201357332),(1134,4612113908225844682798),(1136,25636380763),(1138,193520556818449),(1140,1585320401255964704),(1148,25635987503),(1150,37480832969669508069965873),(1152,1878069770868924493),(1153,208915598639163),(1154,14499703845221684691022),(1155,196819494363215),(1156,1720568578212225056),(1160,132505782591633),(1161,25636380751),(1162,633901773564549401548370428064),(1163,1085494518219399313),(1165,33853944789827131569438764),(1167,175930249535520),(1169,1139540462862303419),(1171,14295408692),(1174,1026939476591673476),(1175,1085481319381696648),(1176,9445872508951535780027),(1178,222657614962764),(1180,1121517267924459668),(1183,9076626847213796114471),(1185,1878069771674361924),(1192,12987985061900917964832),(1193,195721459179597),(1195,170431214968879),(1196,208915598770229),(1198,243207025469734916),(1201,4612194984565821636688),(1202,9335174032859279851704),(1203,9335178533710866424028),(1205,9445872513900143747292),(1207,7010591510958125006983),(1211,9076834030941080043654),(1213,34156213124709237045723168),(1218,9445854497302611009720),(1221,100615448576132),(1224,9335174032860353700024),(1230,227056533954630),(1235,991342),(1244,1108004270019043478),(1245,1121518367436087446),(1247,1139547610023633044),(1249,175928370339857),(1252,1108007568621101191),(1254,1121518367436087431),(1256,1108012516826079367),(1257,1121528813937500375),(1258,9335137996365948010660),(1260,4169459615997775970372),(1266,8121098343),(1269,25637552231),(1270,202317723713553),(1283,1139534415280120004),(1286,1139548160517439581),(1292,1139543212379906212),(1295,8449613206687674122437),(1298,27716886631),(1299,544991083806138388),(1301,29319882602901320300142598),(1304,1040450275608289415),(1311,193520556802065),(1313,25300967527),(1314,4021822604766240997454),(1319,76473782489603824617488516),(1323,9335174030110769184956),(1325,1139534415213011092),(1326,9445818463007428960305),(1329,68727597793340),(1330,1153060609002799278),(1331,29058588710),(1332,207264854499369),(1339,139103053717710),(1345,7010555477762455486575),(1346,1477237307995709508),(1347,1657386790648406055),(1350,208915598639149),(1351,1396268722372927506),(1352,3505273228957730586668),(1354,123709689569425),(1355,1585320401457225760),(1361,136903760986196),(1364,1787975784867209222),(1365,1139547610023649464),(1375,234199826416320516),(1377,20804984887),(1379,170431214968873),(1381,37783101318059662709833774),(1382,28715419661567709145317420),(1386,1139534415213011077),(1388,1603336998385786921),(1389,122060220711095),(1390,66527366144041),(1391,227056064061478),(1392,4612149942519012433961),(1393,563012082740944949),(1395,4612194981816908390485),(1397,60480052535383),(1398,24093007975),(1400,7584145478),(1401,62129319673904),(1402,210013633912911),(1405,1657386792527724585),(1406,175929444237353),(1414,175930249977901),(1415,30829748429675369062522886),(1417,58488547110658666822460959487942819872),(1422,999917327058567313),(1423,319784162389303300),(1426,1387164214124453908),(1427,208915598770235),(1429,1333091880732368901),(1431,1387177408666705956),(1432,1085497268072390852),(1434,1711436583985127484),(1439,1121514519011033236),(1440,130869909592343467457134598),(1441,222105442885678),(1442,6494042131851214160008),(1443,11678351515),(1445,6247229771624459081445420520611846),(1446,12819292332),(1447,626466274536057191738836697236),(1453,25636511791),(1455,14095024016102748201013),(1459,3383406),(1462,1585335794821341216),(1468,1085494519158989007),(1472,62129319977047),(1473,7584145495),(1475,12483657775),(1482,9187564042126802657476),(1483,139103322218702),(1484,1108005919353659542),(1485,508967237542289440),(1486,1878069770600489013),(1487,7382818854),(1490,37782363340203724858834988),(1495,1819630178901860384),(1500,175929444540433),(1501,72846340961463739788607638),(1505,1477234009259409416),(1507,227056735281246),(1508,1477234008655208465),(1509,1878056573507805204),(1513,1085498917339480236),(1517,139104932864215),(1527,62871189996858036395802760),(1528,32988905996308),(1530,999917878961954966),(1533,1139547610023633080),(1534,1130507972356915350),(1535,846779545021481100),(1537,1022421581367271574),(1542,8120967255),(1543,99143944944950097314693188),(1544,193520556802127),(1547,968375087236694163),(1548,9335083949870810767524),(1550,1121518367771648213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691381 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc2d581010e01 0xc6e1568c1d07be 0x102439283ff0e32 0xcae19583288647) (w 0x1c9a19ccb4d0ba1 0x287a021c0430646 0x29c392433f88a2 0x275401884968693)) (q (w 0xc6276896b0a8a 0xffc05a89390e31 0x185438f434f8e4a 0x30740ea82d3067e) (w 0x10c1a7871907fe 0x11645e3434f8e4a 0xe04232826d0d9a 0xd3c3918509080e))) (q (q (w 0x9f2136c3490086 0xc2003c26b000e 0x1c7c018c5af0996 0xffc2d78a65037e) (w 0xd44515427d8e4e 0x1d7c3f983af0082 0xed404886ab0d66 0xd3c13e81390daa)) (q (w 0xc8c392834904da 0xcfc3a340418086 0x16d409083908087 0x1cdc0d4c3e10352) (w 0x444021426d8636 0xab400087490e96 0x75422584370e4e 0x38c5fa4043983a)))) (q (q (q (w 0xf2457187310472 0xf1c39e873707c2 0x10e393826d0086 0x792088c2bf05f9) (w 0x3a41cb800d005a 0x4a4105810303e2 0x1c407e82bf037e 0x106020871c805b)) (q (w 0x33411e40e997b6 0xd3424e82e70446 0x13bc1ca80730132 0x2e640cb81290652) (w 0x153c00080e301be 0x26404740cd8996 0x4a41ca807309de 0x40058184811f))) (q (q (w 0x11c58e400b8a9e 0x1e9a023c129089e 0x2b8c38b40df81c6 0x37c0d48723030b) (w 0x1c9c02080010e42 0xce2020c3ff01d2 0x300c13a830302f2 0x16cc07c82c681bf)) (q (w 0x1c92074ca5b083e 0x4ac48a40418082 0x2ba07cc5b30896 0x9d2057c96b09da) (w 0x7cc5a2417982f2 0x75628483008353 0x1cf20f8c3350e3d 0x1c6211cc7530812))))) (q (q (q (q (w 0x15ec057423d8fd2 0x27440a7800c84db 0x11241fe414f8aa6 0x2a1c311427d888a) (w 0x2d1c01341ed83da 0xaa41588626804f 0x7cc15b87ce8553 0xb458e84510732)) (q (w 0xb609484310ffe 0xca2158c7ff0599 0xb5448d428d851a 0x1d9c1db85870746) (w 0x12c56d42c78f3a 0xb362258b1c8097 0x10ac07485b3052d 0x2e6453b818285cf))) (q (q (w 0x12c08f41839372 0xde458984848097 0x1a0c2eb86b10d3e 0xb6409e86870f3a) (w 0x2a1208fc0bf0bb2 0x1e5c608413d86e6 0x1411642fd95ea 0x1fa030c26100c2)) (q (w 0x1a7c17d82f505a2 0x49451f88410d52 0x1fe02f83830422 0x6a415b8bff0389) (w 0x3f408a81e4845b 0x1bc0d4822d056e 0xc64185868a81fb 0xf7c38c41158aa6)))) (q (q (q (w 0x38c06f41e58e4a 0x1c5c06fcb4d034a 0x1e7438580610222 0x1aa434f82170c42) (w 0x153c1e4846312f6 0x439085090702 0x1aa442c4061828e 0x5bc0b680030d12)) (q (w 0x153c06f400388d2 0x11b430640df828e 0x17343ed86a51686 0x2e405b863d0c82) (w 0xc002816f02da 0x44406f871708d2 0xf2438f8061018a 0x4390850907c2))) (q (q (w 0x2e405b85e080c3 0x1a0c342821705f6 0xb641c0897b0d5a 0x17645b3868081bf) (w 0x18840af41118a12 0x3f4006415f800a 0x3644688397006a 0x57c38b83e105fa)) (q (w 0x31408880b50172 0x276426e80df0246 0x1c84284806105b2 0xf8400083c90702) (w 0x1c9402081e50e46 0x18639283e10e3a 0x2b8c38f83150e2d 0x43908727066a)))))) (q (q (q (q (q (w 0xf842a787230b76 0xf8438e80610e4a 0xb5446840618e4a 0x8ec1db88c706ea) (w 0x186c3ce877f107a 0x1b6436786cd0da2 0x4390821308ca 0x67401f40b98e32)) (q (w 0x304422e84370872 0x1b5c071883d0f2a 0x1cac23287170da2 0x153c05c80b70702) (w 0x439083df0e32 0x12e071804a807f 0x2de0b288f9033d 0xf8438e803f0e45))) (q (q (w 0xfe392804100c2 0x60a030c1470ae1 0x2e62a7826b01c2 0x118c00182c91695) (w 0x74c29480b90e32 0x18c434e86cd02de 0x1c5c51284690c96 0xf24241831d030e)) (q (w 0xe04284803f0a9e 0x1c9400087210e46 0x9bc13540038082 0x2e63928723007e) (w 0x117436384370339 0x38c13986630d3a 0x1c64088815f0e2e 0xf24001871f0172)))) (q (q (q (w 0x1c8c1c0803f0a9e 0x10439280010e42 0x1c9c03081f08007 0x1c8439180030b76) (w 0xfc392854f0002 0x31c138400388aa 0x2e6184846480c3 0x36639180010e42)) (q (w 0xca206fc2ad15e5 0x36400140fd8312 0x10ac0eb40038e4a 0x289436689ed0e16) (w 0x1c7409085b10a12 0xfc00180010e42 0x223c3a540d98e4a 0xc01f872501b2))) (q (q (w 0x217425189628007 0x61206cc50909b6 0x36438f831d034a 0x153c00080410e42) (w 0x1c940018727007e 0x37c393403f8e46 0x1c8439182130006 0xe3928001007e)) (q (w 0xb2a01fc0db0019 0x17ea06ccbf104aa 0x5240db849f093a 0x36e0df811309e2) (w 0x37e0d78191036d 0x35a088c0f714ad 0x17745a082630142 0x5bc08086fb0c7a))))) (q (q (q (q (w 0x1c5c15687fd0b16 0x217c16d81a50e4e 0x1c84265848307be 0x286329871d0002) (w 0x31429e838f0fe9 0xadc04081d9015e 0x16bc52b84ed0546 0xf2403687270ffe)) (q (w 0x1c64329871d0996 0xce45a6817880db 0x1c5c0d280e301b6 0x153c00080a100da) (w 0xcfc07e406d8996 0x38c4dd8b991372 0x153c1ef885f0326 0x4440c940818996))) (q (q (w 0x1252050c54f1322 0x11e22780470446 0x15241ec804f12ed 0x153c0668343172a) (w 0x147c29c889f0586 0x13bc09480730132 0x40238329072a 0xce2057c4cb032e)) (q (w 0x14e411180af0ada 0x1cc1ca80990a3e 0x11c19484ef011e 0x2b8438b80e3032e) (w 0x1c2c09480a10e4e 0x1c74040871900fe 0x194c265806d0e42 0x1f02036c54f0002)))) (q (q (q (w 0x254c1d5407f8872 0x1abc2d5824315ea 0x1bec37a87010bba 0x1c9c156858b0202) (w 0xf241d683df05b6 0xa12040c0010e42 0x26c47080551786 0x1fcc3bf86690d62)) (q (w 0x1a043438123018a 0x115429085d9023e 0x29742d4408f85b2 0x1c2411f84d901b2) (w 0x18f431084ab0336 0x1c5c3ff808f000a 0x160c00e85af034a 0xb6407a854f0792))) (q (q (w 0x439080810e32 0x247c22d807a811f 0x254c12e85ab0642 0x1c043d286af076e) (w 0xe8c1d2864d0cca 0xa0c5ce82fd0dea 0x23c39382ad0b16 0x1c84040871905b2)) (q (w 0x50c38e40818002 0x206036871f0102 0x1c941ef80070005 0x1c942128042800f) (w 0x26e42c64043875a 0x200c07180b51732 0x1c9c1568ae10e2e 0x4390854f000e))))))) (q (q (q (q (q (q (w 0x1b438f80810272 0x1c941ef80410006 0x1c740748042800f 0x19ca003c003000e) (w 0x38c0cb80470656 0x2fc09e83a31552 0x10e38c82d90e42 0x16d400b812f02ed)) (q (w 0x10c38e83e10242 0xebc2f381070e16 0x1c5c35a86b30c36 0x1c38c831115b2) (w 0x204390871f0272 0x1c94000804100da 0x5d425a40038006 0x1622003c47f0302))) (q (q (w 0x2eea00bc58b148a 0x12a40aa40418302 0x1bbc318869d0b12 0x49404488e48087) (w 0x17c1c1884280db 0x22616283608103 0x712040c1250101 0x64120408f8352)) (q (w 0x2865c080a68137 0xc38d8b830e41 0x2be39187250002 0x15ca066c42105c9) (w 0xce206cc551034a 0x6b40db80890166 0x33423b40b3872e 0x9b44b540cd884a)))) (q (q (q (w 0x4ac1f180cc81b7 0x203c15f8030819b 0x13b439285af0862 0x1ddc1e64031815e) (w 0x16d406640fd85ee 0x15043178578819b 0x136416e4101930a 0xa8c5a1880f0b9a)) (q (w 0x76406d871f0356 0x2bc07a843114ca 0xab40d540db8e4a 0x18c435580db0e4e) (w 0x1bf43cd80d101a6 0x36438b843b0c92 0xd2439280af01ea 0x1c9206cc0030e36))) (q (q (w 0x6aa06dc0af021a 0x1e6c06880d30c62 0x1c6c21d82ad0c92 0x36406d87170006) (w 0xc347871a81a3 0x48c05980c481a7 0x11541e680cf03b6 0x19f4069843b05ee)) (q (w 0xab40688551034a 0x2bc07a80d901b6 0xc38d83490e4a 0x58454140b38e32) (w 0x34617b869106ba 0x17c428c81611129 0x3c402a80ed0652 0x33c24a8089022e))))) (q (q (q (q (w 0xb1410e808501a2 0x10c40948a65037e 0x2bc2d780310e3e 0x1c2c418871708aa) (w 0x1c9400087210102 0xc6001871b0876 0xc38d843b03bd 0x10ec07e4055855a)) (q (w 0xe22040c0030e36 0x35409b85f7120a 0x12a40dd408592ba 0x2b7c377869d0086) (w 0xe9c1d4808502d6 0x20c421d80af0a42 0x1542878511055a 0x204001871b15d6))) (q (q (w 0x1c6439080310e4e 0xc605987250002 0x1c9438e80cd015d 0x1562da88828087) (w 0xc638c80310085 0xe018800310ed 0x1ba4310846b03d9 0x1b9435286dd0efe)) (q (w 0x702018c0030abe 0xf4130803108f6 0x1954391871d0702 0xc2af86e90c42) (w 0x157c36e877f13d6 0xccc60740318006 0xf6085843d0cbe 0x452016c67d0059)))) (q (q (q (w 0x10ec01e404381c6 0xe042fe8baf08c6 0xb404e403d8006 0x1c7400186110e36) (w 0x2060558726805b 0x16f401e80c5005a 0x1c7439185590e42 0x1ba432a80310e2e)) (q (w 0x15843738795075e 0x1b743bf87710006 0xb600187230ac2 0xc600180690e31) (w 0xca403c84510725 0x306438587ff0862 0xa8c098847f0342 0x289c37582450e3e))) (q (q (w 0xebc37485dd0c36 0x158437286a50dce 0xc439085530702 0x1c9c170871b0006) (w 0x1641fa80bc807b 0x10c41e282d311a6 0xeb4310803d016a 0x1c9c170871b0062)) (q (w 0x1b9c1d787170036 0xc2b086e90bba 0x1c2c2de80428037 0x1ba430d85590342) (w 0x1b9435286e7075e 0x1c7439183810ac2 0x1c7a01ec003005a 0x158436f803d1796)))))) (q (q (q (q (q (w 0x10e001802d0e4e 0xf1438f82d30121 0x10c05a8431007a 0x1c9c2b086df0ebe) (w 0xc016871d0062 0x1c9c170871b0036 0x1c84391802d0e3a 0x119400185610156)) (q (w 0x1c742b086e50d4a 0x6e3918003005a 0xb652d8a310ef1 0xf636e877f16b5) (w 0x156a016c3dd0059 0x39a01ec003007a 0x183c37580a307e2 0x5cc15282910b56))) (q (q (w 0x93c23d803d161e 0x188432a86df04c2 0x156c36e877f0dd2 0xb34385403d8006) (w 0x1c181850713da 0x1b94352847f02ea 0xc2a987230ab6 0x6c3908727000f)) (q (w 0xedc1ab84108087 0x1c7c16c82d70746 0x1d7c3ce84550086 0xebc36e877f0dbe) (w 0xc391855b0dce 0x1c84393802d0e32 0x1c39040438036 0x6fc16640078036)))) (q (q (q (w 0x223202cc42b0416 0x164371870b042e 0x1c8c09580e3169e 0x1c7c16c842b0aa6) (w 0x1c6402180b5000e 0xf438b8181005a 0xebc390801b0e4e 0x156c37286a50dce)) (q (w 0x2ac001871b0e46 0xa003c0030ab6 0x1c17087270836 0x1c8c4f28002800f) (w 0xe341764007800e 0x281c56a84291026 0x2ac1318727019e 0x177431087210aa6))) (q (q (w 0x157436e877f0dd2 0x23201ec3dd0006 0xf438c83d3074a 0x6c00185610dd2) (w 0x195457e4043800e 0x2a540108bee80d3 0x151c2bd810f04f2 0x168c096844b0aa6)) (q (w 0x10ac01480710206 0x1c2c09680690546 0x1b5438f838509f6 0x1c2b086e90e46) (w 0x6c01687190006 0xfa2010c0e30452 0x1640f1837d127e 0x2d4095842b057e))))) (q (q (q (q (w 0x186c07182290042 0x8042a985610dd2 0x6c0018559000e 0x1c8439380430e2e) (w 0x17e41d28a8e8043 0x1dac2ee82430552 0xc2b086e90c42 0x6c01e8719000a)) (q (w 0x1c6c01086e90c42 0x1600180070ac2 0x3b41568a9508f1 0x38c225811b0b6e) (w 0x1438b804d025e 0x842c182150e16 0x1c8c00d85590e36 0x2d7a002c0070006))) (q (q (w 0x195436e87230efe 0x158436f87670dd2 0xc00282e10e4e 0x1c8c00185611486) (w 0x1e1d08248800b 0x6e21587ff01f1 0xd54194807d17f9 0x6fc07187ff057e)) (q (w 0xa607480048043 0x1f5c0e280b10209 0x78414b402d856a 0xbbc016403d8b66) (w 0xb62a98b7908fe 0x1c9a021c44b0095 0x9a025c1311432 0xb3c09180c50066)))) (q (q (q (w 0x23e43fa8113035a 0x2c3c14981af03ce 0xa8c15281610262 0x914128872708f6) (w 0x97c05586eb04c2 0x1439081990ab2 0x1ba42ee86210caa 0xc2ae86dd0efe)) (q (w 0x151435d800c804f 0x19f40108355018e 0x38c02084f5037e 0x6640c082930062) (w 0x1fb42424033800a 0xf438f82d911b6 0x16cc5cb80290e32 0xc2ae86df0ebe))) (q (q (w 0x140cc81810526 0xa4019871c8053 0x1ba42ee80d68053 0xcc01487268067) (w 0x1c842ae80270e2e 0x1c7a013c71b0006 0x2c9412387a10096 0x1ba436f85dd0ece)) (q (w 0x9c2af82ab000a 0xf12013c0030e42 0xb400782a3149e 0x6ac149808b0fea) (w 0xfd423d8161017a 0x14390819904c2 0x1dfc37485dd0c42 0x2d438d83ad0dba)))))))) (q (q (q (q (q (q (q (w 0x13d4010400f804e 0x60407182930082 0x1c840cc800f0e2e 0x9c05a871b000a) (w 0x157406086e8801f 0x5f453240218006 0x16cc215871f05b2 0x1c6404e871d007a)) (q (w 0x15743908005001e 0x157404080030e36 0x724165400f8006 0xb8404040278556) (w 0xc00780298abe 0x17dc0548a8e801f 0x18841318957037a 0xc007855d0dd2))) (q (q (w 0xa9404d846e8067 0x11ec13185dd0066 0xc2ae86e90c42 0x8443f4033875a) (w 0x18241cf82d906a2 0x27438e82e70e3e 0x1423d80330e32 0x1ba42ee86210e36)) (q (w 0x1fcc36f875f0f3a 0x157437383af0dba 0x2b6a019c003001e 0x10dc21c843d0442) (w 0xac438588e5147e 0x1e541d780050e3a 0x1c9c001855d0dce 0x1c9c00280e9075a)))) (q (q (q (w 0x1a6c22185aa807b 0xcb446d80a500f6 0x16941d882a3063e 0xb6443a84d906a2) (w 0xb9c215871f0c12 0x1c6404e871d0b66 0x1c9c0198717007a 0x1d7c38d80050a42)) (q (w 0x1b743bf87f30dbe 0x3c2ae86e7075e 0x8400c40338006 0x98c06b824108f6) (w 0x116448f4019855a 0x2bd420185ab0f82 0xf61e5871c8043 0x11cc43a89070761))) (q (q (w 0xf438c8b350b56 0xcdc00c87170042 0x8dc156880112b2 0x1d9c3f9877f0066) (w 0x195431085dd0ebe 0x157437486df0dba 0x1c6c00780050a42 0x177401340338006)) (q (w 0x157437486550066 0x8400b40278006 0xd2c1d38801046e 0x19541d082f701e6) (w 0x1dfc36f87670dd2 0xab4001855b0dba 0x3c01383a10492 0x1b7c3b380ad0006))))) (q (q (q (q (w 0x9242ad86e90bba 0x3e00180270742 0x19c40988a190e3d 0xc00780050432) (w 0xc2ae86e90bba 0xce5bc81b2804f 0x15f404a80990389 0x13cc1ca809f00e6)) (q (w 0x4fc094832902ba 0x4e42f3870b122e 0x10c43ff80330e3e 0x115401880270546) (w 0x1ba430d80050ab2 0x9e001800f0aba 0x13b45988b9702b1 0x2de423f84bf1432))) (q (q (w 0xbcc52d40418b66 0x10438f8ad90e32 0x157436f875f000a 0x1c72020c003001e) (w 0x106c3938041004e 0x25ba013c0030e42 0xefc150800d058a 0x168a020c67d0862)) (q (w 0x121c38584d901ee 0x10438f81390bce 0xc40718431043e 0x1b7c3af861b000a) (w 0x1c5c25086dd0efe 0x1ba43108027158e 0xc600780030aba 0x10ac4b3857b01f1)))) (q (q (q (w 0x1c6456c871f09da 0x14018871d01d2 0xc2ae86df0ebe 0x15643938201001e) (w 0xc638d8003001e 0x1c6456c8b35064d 0x1c5c19b8021007a 0x8dc00c89591002)) (q (w 0x19540028521055a 0x1d7c37485dd0c42 0x1b743bf86df0ece 0xc4013800f0aba) (w 0xc200cc0030e36 0x1ba42ee80190266 0x66001800f0aba 0xa010c0030052))) (q (q (w 0x2dc3e04027981a 0xd2c00a81bb00be 0x2cbc12e40158006 0xd2c01380150272) (w 0x186c1d083a701e6 0x1b7c3b386e90bba 0x1b9c1d786dd0efe 0x2b417b80030ab6)) (q (w 0x1b7c3b386e90bba 0x92401080030ab6 0x148400780190742 0x1752001c003000a) (w 0x16ac470805b03d2 0x1a9436e877f0b52 0xca2002c55f0dca 0x62a007c41d085e)))))) (q (q (q (q (q (w 0x94c3ab401588aa 0xc11840198006 0x65c023828c8043 0x9e00180e3005e) (w 0x5444ea85450031 0xc0a6801989da 0xc2ac818a8053 0x27242a987208063)) (q (w 0xf7414a827d1486 0x1c6c0188a5b0846 0xc391855b0072 0xa63938029007b) (w 0x7d419782950369 0x5ec03181b08083 0x102023c00303b2 0x17450c40418006))) (q (q (w 0xc27685530066 0x12e0fe835e8067 0x13c02cc28b0019 0x155c174833f15b6) (w 0xe74001822f169a 0xc117804f81de 0xcc56e872080bb 0x249c02e4033807a)) (q (w 0x1c9c00180330e2e 0x249c01340298052 0x97c02540278006 0xe4014871a8067) (w 0x32418e40298e4e 0xf62a780398006 0xc0a680190ea1 0xf61ef803c8033)))) (q (q (q (w 0x148400a40198032 0xa4393803d0032 0x68c3a640158006 0xc014803d002a) (w 0x662848b9a802b 0xc00a80330e4d 0x1c9c493804e802b 0xa400a8733045e)) (q (w 0xf7c14440158006 0x560018727002a 0x402014c0290e49 0xc0a380c90b5e) (w 0x3245fd871d040a 0xce00180010e42 0x40438e88311021 0x1c842d784cb00aa))) (q (q (w 0xce00180330002 0x26fc5fd823507f5 0x284391404b8006 0x12c38e871b0066) (w 0x5600a87270052 0xa6001824d1261 0xbc2019c00300e9 0x3a025c0030192)) (q (w 0x13641c785890546 0x1c2c29b853b0252 0x249c1fc81dd044a 0x1b7c283850f0ece) (w 0x1c94390855d134e 0x5401681510006 0x53a007c003029a 0x227439084370516))))) (q (q (q (q (w 0xc392872313ca 0x160c22a85b9001e 0xc38d82ff002a 0xb66068724801f) (w 0x3e00783470e49 0x9fc0e682a7024d 0x29a432a86210ece 0x269c2ae86e90dbe)) (q (w 0x43c09f800c809f 0x1c84385828b122e 0x10dc38d8add0fa6 0xbfc02ac003113a) (w 0x1c7202ec0030e36 0xdec31481a3126a 0x73457e82cf054e 0x143432a87670d4a))) (q (q (w 0x269c37486df0dca 0x1c8c2b08213113a 0xc00a871b00ba 0x2274220804e80bb) (w 0x13e02e80150a42 0x2bf4167837b11b9 0x19543b386a50a1a 0x1b7c372889d134e)) (q (w 0x1c8c2b082130dd2 0x54392805d009e 0x30c0fc400f801e 0x246a027c0030386) (w 0x10438b405d8662 0x9d40bf82948083 0x1c5c0fa81b5009a 0x162202fc003002a)))) (q (q (q (w 0x2674400835902e2 0xa5444c82f7006a 0x6d406787210546 0x17c01781f5023a) (w 0x1b743b387f30e2e 0x10438d80150dbe 0x1c2a01ac55f0006 0x2bd439181dd004e)) (q (w 0x54390871d08ca 0x1b9435286dd0efe 0xbc38d80350ac2 0x1c6c0d180030e2e) (w 0x1c5a013c00f0006 0x247c3e04041801e 0x195407983a70696 0x7ac2af86dd0dd2))) (q (q (w 0xc004820d05ee 0x54020802f0e42 0xc013800f006a 0x273401f400f8e4a) (w 0x211c2a785ab086e 0x217c408872102d2 0x18426580030002 0x1c8a00ac00f007a)) (q (w 0x5438b87210e56 0x1c6c007803d0002 0x5600783ad1546 0x32401c89270869) (w 0x9e001800f029a 0x1c8c385804700a5 0x345c0843b00da 0xee41518367009e))))))) (q (q (q (q (q (q (w 0x1c840648147029a 0x3c1f1871d0002 0x9e01380150006 0xf0201ac00102cd) (w 0xd438e8003084a 0xd600a800f004e 0xf8c39088310e39 0x540078001006a)) (q (w 0x1aa00ac717004e 0xddc493867d1316 0x3c2a88227045e 0xd4a007c003002a) (w 0x15141298003141a 0x5600184ed13aa 0x9e400835b0b0d 0x1d9c00a8727047a))) (q (q (w 0x1c642af86df0f3a 0x5440a6800f0e4a 0xa6414f40158006 0x1fd423f81750aa6) (w 0x204c52185a10e42 0x1c8c1298ac307d6 0x188438b800f0b7a 0x4a436e877f0dd2)) (q (w 0x279439040358006 0xd4393823d06ca 0x1ba432a8bb90e16 0xd639287230abe) (w 0x8e2013c003004d 0xf62c18801095e 0x3c38d80150069 0x98a00ac00308aa)))) (q (q (q (w 0x216c0084035963e 0xb5416383a504c2 0x18f413040118006 0x161c36083790022) (w 0x14444058903151a 0x120c0b482fd0c06 0x712008c7270812 0x4940f7403f9246)) (q (w 0x145c129803e8083 0x13f42c3403f857a 0x3c393803b0812 0xfa01dc76708aa) (w 0xeec01d87f509da 0x4a4534872116f2 0x1b7c32a89c30e16 0x1c6438d855f0dd2))) (q (q (w 0x5400787250e2e 0x240c02d403b8006 0xfe2048587134e 0x8ec0498035058d) (w 0x1439e82390412 0xf448981cd054e 0x188432a84830b56 0x1d9c3ce86e90c36)) (q (w 0x1c9c36e877f0dbe 0xd6001800f0ac6 0x98c11d8b1f08c1 0xf0c27583ff061a) (w 0x160c1c08afb0396 0x231c3d980030426 0x1c64391821315fa 0x11542de848311c2))))) (q (q (q (q (w 0x1ba430d86210caa 0x1b743bf86df0f3a 0x1b9435286e7075e 0xec01a800f0ac6) (w 0x563928717002a 0xe8439f4035981a 0x5600a800f006a 0x117c231843900b9)) (q (w 0xa1c2ed40359212 0x1c6201dc0030466 0x3c246403d801e 0x5439387230006) (w 0x37c0238058809f 0x28fc38581ad03f6 0xa8c2c586f90f2a 0x1c6c0a680c90076))) (q (q (w 0x426587190742 0x160c007823d002a 0x1c8438b80110006 0x1c642c180150002) (w 0x46391804f001e 0xee001824b06d9 0xc00783870465 0x3240a38253008f)) (q (w 0x13e0018727029a 0x13c00cc0190e41 0x13e00a80110002 0x1c6c2a780190095) (w 0x422a85bb0742 0xf402785830a42 0x11a00cc0150022 0xc0a680c9028e)))) (q (q (q (w 0xa2c1cb81b6808f 0x15dc02983e503e6 0x3240a38047067a 0x2e4001800f029a) (w 0x115400c8721018a 0x4600880150002 0x7fa00ac00303ed 0xc49340198006)) (q (w 0x12e001822e808f 0x95a027c00304a5 0xc12c40538006 0x16e001825a80b3) (w 0x204202ec0030371 0xc134405f8006 0x1a6001828080c3 0xa3a036c0030515))) (q (q (w 0xc15940758006 0x1ee00182b880f3 0x63203ec0030575 0xc16040818006) (w 0x22600182e2810b 0xbe2045c00305d5 0xc55f408d8006 0x24e00183168123)) (q (w 0x73a035c00300d5 0xc1b540958006 0x26e00181a28133 0x3aa04ec00306d1) (w 0xc017409f8006 0x28e001838a805f 0xe72052c0030735 0xc1dd40a98006)))))) (q (q (q (q (q (w 0x2b6001835e8157 0x422057c0030779 0xc11340b18006 0x2de001820e8167) (w 0x32205cc0030405 0xc0a640bd8006 0x15e00180568183 0x22061c0030295)) (q (w 0xc0fa40098006 0x32600181b4818f 0x502066c0030289 0xc19740cf8006) (w 0x32e00180ca81a3 0xa6a069c0030675 0xc0a940d58006 0xe00180ba81af))) (q (q (w 0x1c9c008808b0e39 0x246c59340bb8e46 0x9c2068405174a 0x19543ce8767039a) (w 0x1ba436f85110a1e 0x304241855b134e 0x4438e89d30e4a 0x21dc01e80bb02a2)) (q (w 0x2b743924027807a 0x9c008871d0ca6 0x9e391803d10ee 0x1c72010c021170d) (w 0x2f4c05140118022 0xa4390800f0156 0xe8427685b30e36 0xabc18340298e4e)))) (q (q (q (w 0x9fc44e89a7054e 0x103401087c08177 0x161c2538b270652 0x16ac26c84ef06b2) (w 0x1d9c3bf80a3039a 0x1b7c36e85070caa 0x3c2af89a70dd2 0x154c5bc80ab08fe)) (q (w 0x439283a10e36 0x9c01e80290e42 0xe2010c7230022 0x1c5a013c54f07c2) (w 0x1c844f280218042 0x141c0d384b48053 0x157437486f30c42 0xa423f855302ea))) (q (q (w 0x28e05e8aaa8073 0x4439380390e4a 0x9c01487248073 0x14342ca40298022) (w 0x17545318693038e 0xd142818561134e 0x126438c872509b2 0xa423f81750172)) (q (w 0x148400780390b06 0x4401380c10042 0x9c3958020804f 0x43c06a40298e42) (w 0x195457e82a30896 0x40fe85610dd2 0x9c01080110052 0x4601480010e4a))))) (q (q (q (q (w 0x1dca010c72b0e41 0x4438d800f801e 0x34404a40118e2e 0x21dc00880c70192) (w 0xd42ea4027807a 0x35c21b84948053 0x270c10385ab0e16 0x9c0088009059e)) (q (w 0x1ba432a80e30e3a 0x442af86dd0efe 0x1c9a01ac7250e4e 0xd601a87230116) (w 0x84c00880090f65 0xd601a8725004e 0xa201cc12b0085 0x1e5436e877f0812))) (q (q (w 0x120c38e855f0dce 0x44004803d041a 0x23a438e4029804e 0x84c1e8801f1596) (w 0x1b7c3b3820d0052 0x1b9435286e70f2a 0x1ba432a88a1123e 0x44004803d0abe)) (q (w 0x13401c401f804e 0xd400f8011005e 0x244404b401f8e4a 0x440428b4c804f) (w 0x7c05980e300ba 0x3e007871b0022 0x18c08c80ed0329 0x4609480e10106)))) (q (q (q (w 0x440068363027d 0x77438581ad0252 0x1dfc2d58913086e 0x1c8c036855f0dba) (w 0x121200fc1fd0e4e 0x1ecc3858a3f11fa 0xb4c091812912a2 0x10c402780a900f6)) (q (w 0x1dfc1d7879511c2 0x1b7c36e86e70ebe 0x7c2c1871f0aba 0xec047401f801e) (w 0x30c00c806500de 0x1c2c0948011001a 0x15421b843d03ba 0x2b4393806d113a))) (q (q (w 0x1c6438b801f0e46 0x18a200cc71b0e4a 0x1ea00fcb6d064a 0xa6007804f0862) (w 0x1aa00cc0190e39 0x155c06380d10ef2 0x4a45e4870a805f 0x10c403c802905a6)) (q (w 0xa62ae86e7075e 0x1c9c3c8891f003d 0x19543ca88a10052 0xbc2ae86e90dce) (w 0x3c07180090e3e 0x1c6c00c87250e32 0x2c9c00240198e3a 0x1c9a002c4db161a))))))))) (q (q (q (q (q (q (w 0x19543b380050062 0x1c7c2ae86e90dbe 0x1c9400c800f0a42 0x16a2002c71d0e32) (w 0x25443c58285105a 0x1b7c3af87b30b26 0x1e5447083af0fe6 0x157c36e877f0dce)) (q (w 0x2404033401985b2 0x1b7c1d68727047a 0x157c38f86e70f2a 0xe5c0ca401f801e) (w 0x160c3ff8019018a 0x1c8c38f806d003e 0x6638b800f000a 0x9942b280370121))) (q (q (w 0x244c23081631656 0x10242c380030176 0x1e74374861b0c42 0x1b743bf86df0ece) (w 0x8a001cadd0abe 0xca43fa8073016e 0x13c3ff8129122e 0x1c9c391870b0e42)) (q (w 0xeb44e18add0006 0x142af86e90caa 0xe38b800f0032 0x33c54785f50c15) (w 0x66c25583a503a2 0x6616c879d076e 0x7e1d18901079d 0x162001c0030e39)))) (q (q (q (w 0xfac409801907fe 0x188436f83ad1586 0x157c36e877f0dd2 0x2ba00cc00f0e3e) (w 0x84c0fe82cf07ce 0xfc393804f0032 0x14842de88e10e3e 0x1d9c37486550006)) (q (w 0x157c36e877f0dbe 0x1c7438b800f000a 0x6615180748007 0x4ec1d287630ee9) (w 0x1c043b384ab1206 0xc39240238b56 0x38c02682788007 0x155c02580990e4e))) (q (q (w 0x169a014c0d1018e 0x17f44a88285105a 0x2a5c204871f05b2 0x1fcc36f875f08be) (w 0x23a41d786dd0efe 0x242af86e70f2a 0xfac1eb402f801e 0x155c1d6802f086e)) (q (w 0x1ba432a88a101c6 0x1401480090abe 0x1c6c392871d0006 0xb7c26e819a8007) (w 0x3406181fa800b 0x16ac38584370022 0x1b434f8701147e 0x1c9c11e82d90162))))) (q (q (q (q (w 0x15dc42f8aa30e3e 0x3c07a80bd0a9e 0x1c8a008c71b0006 0x2a8c38f872115ce) (w 0x15d4393800f0002 0x16ec38d80bd0a9e 0xc4a008c0030022 0x4438e40198032)) (q (w 0xc05e80ad0023 0xbe007871e8053 0x1dc409884ab0e01 0xc61be8015802a) (w 0xffc02b87030b51 0x2764018c4d90062 0x1c8c16c83810a12 0x74017804f0e32))) (q (q (w 0x4438d80bd0a9e 0x439080290006 0xc423340298006 0x27c027873705b2) (w 0x43a485090e8e 0x2f42a7801d0e96 0x4438d8029001e 0x11c49640118006)) (q (w 0x1c2a00ec00f07be 0x24bc0b480c503de 0x439087230e2e 0x9401580110006) (w 0x7459f829d0196 0x3c00183df008e 0x12c0658276803b 0x1fa012c3df0a9e)))) (q (q (q (w 0x161c481802309c6 0x8f4393880b026a 0x2e7c287851105b2 0x8e007871f02d2) (w 0x340378bff02ad 0xdbc1828129012a 0xe3c0368451010e 0x13c03e808d0652)) (q (w 0x1043858b9f0a0e 0x44000872102d2 0x1c8401180030b5e 0x1c5c38c87230047) (w 0x4400180010166 0x40114029803a 0x8e00887190006 0x209c07d8837004d))) (q (q (w 0x1c2c1b8889f00e2 0x63c02280510092 0x2f2423182c3169a 0x174052806b00d2) (w 0x38c332869f086e 0x8f439380190682 0x1c6438f82d90a9e 0x22200cc00f0002)) (q (w 0x4c40ad80bf07fe 0x14c030805b016a 0x1c5c00c804f0b5e 0x1c8c38f802301a6) (w 0xa400880030e32 0x6638e800f003a 0xc00880010041 0x13c00a401d8032)))))) (q (q (q (q (q (w 0x9438c8ae70e4e 0x1c8438b804b0016 0x400e805f0e3e 0x3c00c80110006) (w 0xb4001c71b0e3a 0x1c7c00987208017 0x4001843b0b56 0x1c9c01987228023)) (q (w 0x4400540138016 0xa008c00f0026 0xa008c0110ee6 0x1c74008800b0142) (w 0x2f407a85788007 0xc04d871a8017 0x1c9c00d87228023 0x7a009c0030e36))) (q (q (w 0x1dfc38c800308aa 0xbc2ae86df0dba 0x17a2008c0110026 0x4b438588490422) (w 0x1c840b4844b0456 0x2c04e87170002 0x1c8c39283e10b6a 0x4600180110e36)) (q (w 0x1754206809b0e31 0x1202009c00309c6 0x37460b80930302 0x3440668081001a) (w 0x3c0258557018e 0xa8c03d400d809e 0x1154212812b002e 0x1c00183a10e32)))) (q (q (q (w 0x110421f8767001e 0x442ae889d0dbe 0x1dcc00840158e4a 0x16d400583e3002f) (w 0x1afa005c0150006 0x1c5c35b816914ce 0x5400080110e42 0x86c00b400b8016)) (q (w 0x542a880030166 0x1da005c7230016 0x1434b4011801e 0x16a42d5850b0746) (w 0x1b7c36e87190efe 0x1c7c392855d0136 0x2c00184550022 0x1638b800f0e4e))) (q (q (w 0x142c15382af1599 0x298c009889d0a1a 0x1c9426d85d5134e 0x14008c71b0e3e) (w 0x32002c00f0016 0x157437486550f46 0x24005871b0e4a 0x443934005800a)) (q (w 0x16007800b000a 0x754380830f1285 0x1c9c26d8af10ee2 0x1c5c39080210146) (w 0x1c6c000800b0e3e 0x260078003000a 0x9ec072826701fd 0x142457684a502c2))))) (q (q (w 0x2594393871f0e42 0xf84004804b0166 0x14000871b0a9e 0x6007800b0006) (w 0x17ac2424003800e 0x1434548875f0ece 0x227415382af0dbe 0x136c531855d134e)) (q (w 0xbc001800b0002 0x45c1800a8007 0xe00187248003 0x18001014d) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h36 h41 h44 h52 h58 h59 h63 h64 h76 h78 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3919 u12 12) u15 15) u76 76)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2691381 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1170 85),Z2330,Z3443⟩,⟨(R (R Z322 u5 5) u15 15),Z1422,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3707⟩,⟨(R u78 Z720 78),(R Z1791 u33 33),(R Z2802 u117 117),Z3882⟩,⟨Z971,(R u36 Z2028 36),(R (R Z3155 u117 117) u127 127),Z971⟩⟩,⟨⟨(R u65 Z63 65),Z1221,Z2366,Z3515⟩,⟨(R u1 Z408 1),Z1496,Z2594,Z3760⟩,⟨(R u79 Z776 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,(R (R Z3933 u12 12) u76 76)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 (R u41 Z2067 41) 57),(R Z3207 u122 122),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u25 25) u28 28) u58 58),(R u63 Z2399 63),Z3577⟩,⟨(R u78 Z492 78),(R Z1548 u96 96),Z2675,Z3810⟩,⟨(R Z904 u17 17),(R u101 Z1935 101),(R u121 Z2936 121),Z4124⟩,⟨(R u85 Z1062 85),(R (R Z2166 u105 105) u122 122),Z3318,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59),(R (R Z2460 u44 44) u64 64),Z3651⟩,⟨(R u79 Z556 79),(R Z1737 u33 33),Z2768,Z3860⟩,⟨Z936,(R u101 Z1986 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z936⟩,⟨(R u85 Z1111 85),Z2255,Z3351,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1187 32),Z2341,Z3473⟩,⟨(R Z349 u69 69),(R (R Z1441 u76 76) u96 96),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3715⟩,⟨(R u79 Z753 79),Z1811,(R u63 Z2811 63),Z3886⟩,⟨Z981,Z2035,(R (R (R Z3180 u58 58) u61 61) u64 64),Z981⟩⟩,⟨⟨(R u65 Z67 65),(R Z1230 u96 96),(R u78 Z2370 78),Z3524⟩,⟨(R u41 (R u1 Z421 1) 41),Z1507,(R (R Z2619 u52 52) u59 59),Z3764⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2884 u52 52) u64 64),Z4018⟩,⟨Z1030,(R u57 (R u41 Z2080 41) 57),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z1030⟩⟩,⟨⟨(R u65 Z126 65),Z1315,Z2413,Z3613⟩,⟨(R u78 Z504 78),(R u32 Z1620 32),Z2682,Z3823⟩,⟨Z922,(R u101 Z1939 101),(R u121 Z2943 121),Z4134⟩,⟨(R u21 Z1077 21),Z2170,Z3322,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1369,Z2472,Z3656⟩,⟨(R u79 (R u78 Z645 78) 79),Z1758,(R Z2777 u53 53),Z3864⟩,⟨Z945,(R u101 Z1997 101),Z3088,Z945⟩,⟨(R u21 Z1130 21),(R (R Z2274 u76 76) u100 100),Z3394,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1199 32),(R Z2353 u14 14),Z3501⟩,⟨Z389,(R (R (R Z1470 u25 25) u31 31) u61 61),Z2580,Z3721⟩,⟨(R u79 Z762 79),(R u36 Z1822 36),(R u63 Z2824 63),Z3915⟩,⟨(R Z988 u81 81),Z2051,Z3186,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R u78 Z2374 78),Z3563⟩,⟨(R u65 Z449 65),Z1518,Z2639,Z3780⟩,⟨Z883,(R u37 Z1908 37),Z2894,Z4054⟩,⟨Z1038,(R u41 Z2124 41),Z3302,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1326,(R u79 Z2426 79),Z3617⟩,⟨Z528,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2691,Z3828⟩,⟨Z926,(R u37 Z1959 37),(R u121 Z3029 121),Z4162⟩,⟨(R u21 Z1083 21),Z2205,Z3327,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1378,Z2477,Z3663⟩,⟨(R u78 Z651 78),Z1765,Z2792,Z3874⟩,⟨(R Z957 u17 17),Z2011,(R Z3099 u122 122),(R Z957 u17 17)⟩,⟨(R Z1154 u31 31),(R u37 Z2291 37),Z3418,(R Z1154 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1214,(R u78 Z2359 78),Z3509⟩,⟨Z403,(R u85 Z1487 85),(R Z2589 u122 122),Z3756⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2842,(R (R Z3929 u12 12) u76 76)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2058 u100 100),Z3199,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1280 121),(R u63 Z2385 63),Z3570⟩,⟨Z479,(R u78 Z1543 78),Z2644,Z3786⟩,⟨Z898,(R u37 Z1915 37),Z2908,Z4116⟩,⟨(R u21 Z1044 21),Z2154,(R (R Z3313 u96 96) u127 127),(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1338 u122 122),Z2439,Z3635⟩,⟨(R u79 Z550 79),(R u36 Z1726 36),Z2753,Z3832⟩,⟨(R Z930 u81 81),(R u37 Z1972 37),Z3052,(R Z930 u81 81)⟩,⟨(R u85 Z1106 85),(R Z2220 u105 105),Z3335,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1390,Z2485,Z3670⟩,⟨(R u78 Z709 78),(R u36 Z1774 36),Z2796,Z3878⟩,⟨Z967,(R u36 Z2022 36),(R Z3104 u122 122),Z967⟩,⟨(R u85 Z1159 85),(R u101 Z2317 101),Z3425,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1171 85),Z2332,Z3470⟩,⟨(R u79 Z331 79),Z1424,Z2541,Z3708⟩,⟨(R u78 Z721 78),Z1808,(R Z2803 u117 117),Z3883⟩,⟨Z972,(R u36 Z2029 36),Z3158,Z972⟩⟩,⟨⟨(R u65 Z64 65),Z1224,Z2367,Z3517⟩,⟨(R u1 Z411 1),Z1500,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3761⟩,⟨Z777,(R u101 Z1889 101),Z2863,(R (R Z3936 u12 12) u76 76)⟩,⟨Z1020,(R u57 (R u41 Z2070 41) 57),(R Z3209 u122 122),Z1020⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2404 u15 15),Z3578⟩,⟨Z495,(R u79 Z1591 79),Z2677,Z3816⟩,⟨(R Z906 u17 17),(R u101 Z1936 101),(R u121 Z2938 121),Z4125⟩,⟨(R u85 Z1066 85),(R (R Z2167 u105 105) u122 122),Z3319,(R u85 Z1066 85)⟩⟩,⟨⟨Z173,(R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59),(R (R Z2461 u44 44) u64 64),Z3652⟩,⟨(R u79 Z557 79),Z1755,Z2770,Z3861⟩,⟨Z941,(R u101 Z1988 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z941⟩,⟨(R u85 Z1112 85),Z2261,Z3352,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1191 32),Z2343,Z3488⟩,⟨Z358,(R (R Z1443 u76 76) u96 96),(R (R Z2566 u49 49) u58 58),Z3716⟩,⟨(R u79 Z756 79),(R (R Z1813 u97 97) u100 100),(R u63 Z2814 63),(R (R Z3895 u12 12) u76 76)⟩,⟨Z982,Z2045,(R (R (R Z3181 u58 58) u61 61) u64 64),Z982⟩⟩,⟨⟨(R u65 Z68 65),(R Z1233 u96 96),(R u78 Z2371 78),Z3525⟩,⟨(R u65 Z434 65),(R u32 Z1511 32),Z2630,Z3775⟩,⟨(R u79 (R u78 Z807 78) 79),Z1905,(R (R Z2885 u52 52) u64 64),Z4024⟩,⟨Z1033,(R u41 (R Z2086 u33 33) 41),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z1033⟩⟩,⟨⟨(R u65 Z127 65),Z1316,(R u79 Z2415 79),Z3614⟩,⟨Z505,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2684,Z3825⟩,⟨Z923,(R u101 Z1941 101),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4137⟩,⟨(R u21 Z1078 21),(R u41 Z2183 41),Z3323,(R u21 Z1078 21)⟩⟩,⟨⟨Z247,Z1372,Z2473,Z3658⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1760 u97 97) u100 100),(R Z2778 u53 53),Z3866⟩,⟨Z946,(R u101 Z1998 101),Z3096,Z946⟩,⟨(R u21 Z1133 21),(R (R Z2275 u76 76) u100 100),Z3395,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1200 32),(R Z2354 u14 14),Z3505⟩,⟨Z400,(R u85 Z1475 85),Z2583,Z3742⟩,⟨(R u79 Z764 79),(R u36 Z1831 36),(R Z2829 u53 53),(R (R Z3922 u12 12) u76 76)⟩,⟨Z989,Z2052,Z3192,Z989⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R u78 Z2375 78),Z3564⟩,⟨(R Z455 u105 105),(R u78 Z1532 78),Z2641,Z3782⟩,⟨Z894,(R u37 Z1910 37),Z2900,Z4062⟩,⟨Z1039,(R u41 Z2126 41),Z3304,Z1039⟩⟩,⟨⟨Z139,Z1328,(R Z2429 u127 127),Z3618⟩,⟨Z532,Z1712,(R Z2696 u100 100),Z3829⟩,⟨Z927,(R u37 Z1960 37),(R u121 Z3039 121),Z4163⟩,⟨(R u21 Z1085 21),(R Z2217 u105 105),Z3328,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1381,Z2480,Z3665⟩,⟨(R u79 Z660 79),(R u36 Z1770 36),Z2793,Z3875⟩,⟨(R Z959 u17 17),(R u36 Z2016 36),(R Z3100 u122 122),(R Z959 u17 17)⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3420,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1215,Z2361,Z3510⟩,⟨Z404,(R u85 Z1488 85),(R Z2591 u122 122),Z3757⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2851,(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z1012 u52 52),(R Z2059 u100 100),Z3200,(R Z1012 u52 52)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1282 u81 81),(R u63 Z2388 63),Z3572⟩,⟨(R (R Z480 u12 12) u14 14),Z1544,Z2645,Z3787⟩,⟨Z899,(R u101 Z1932 101),Z2910,Z4117⟩,⟨(R u21 Z1046 21),Z2156,(R (R Z3314 u96 96) u127 127),(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1339 u122 122),Z2444,Z3644⟩,⟨(R u79 Z551 79),(R u36 Z1727 36),Z2764,Z3854⟩,⟨(R Z932 u81 81),(R u37 Z1974 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z932 u81 81)⟩,⟨(R u85 Z1107 85),(R Z2222 u105 105),Z3337,(R u85 Z1107 85)⟩⟩,⟨⟨Z292,Z1391,Z2486,Z3680⟩,⟨(R u78 Z710 78),(R u36 Z1775 36),Z2797,Z3879⟩,⟨Z968,(R u36 Z2023 36),(R u121 Z3137 121),Z968⟩,⟨(R u85 Z1166 85),(R u101 Z2322 101),Z3427,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1180,Z2335,Z3471⟩,⟨(R u79 Z334 79),Z1429,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3710⟩,⟨(R u78 Z722 78),Z1809,(R Z2804 u117 117),Z3884⟩,⟨Z979,(R u36 Z2030 36),Z3178,Z979⟩⟩,⟨⟨(R u65 Z65 65),Z1227,(R u78 Z2368 78),Z3519⟩,⟨(R u41 (R u1 Z415 1) 41),(R u32 Z1501 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3762⟩,⟨(R u32 Z797 32),(R u101 Z1891 101),(R (R Z2880 u52 52) u64 64),(R (R Z3937 u12 12) u76 76)⟩,⟨Z1026,(R u57 (R u41 Z2074 41) 57),(R Z3210 u122 122),Z1026⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2409,Z3579⟩,⟨(R u78 Z502 78),(R u79 Z1596 79),Z2678,Z3817⟩,⟨Z920,(R u101 Z1937 101),(R u121 Z2939 121),Z4126⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2168 u105 105) u122 122),Z3320,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z179,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2462,Z3653⟩,⟨Z558,Z1756,Z2771,Z3862⟩,⟨Z943,(R u101 Z1995 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z943⟩,⟨Z1128,(R (R Z2271 u76 76) u100 100),Z3372,Z1128⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1193 32),Z2346,Z3495⟩,⟨Z379,(R (R Z1445 u76 76) u96 96),(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨(R u79 Z759 79),(R (R Z1814 u97 97) u100 100),(R u63 Z2815 63),Z3908⟩,⟨(R Z983 u81 81),Z2046,(R (R Z3183 u58 58) u61 61),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1234 u96 96),Z2372,Z3539⟩,⟨(R u65 Z437 65),(R u32 Z1513 32),Z2632,Z3776⟩,⟨(R u79 Z812 79),(R u37 Z1906 37),Z2887,Z4031⟩,⟨Z1035,Z2117,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z1035⟩⟩,⟨⟨(R u65 Z128 65),Z1319,(R u79 Z2417 79),Z3615⟩,⟨(R Z509 u76 76),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2686,Z3826⟩,⟨Z924,Z1957,(R u121 Z3027 121),Z4138⟩,⟨(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3325,(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1373,Z2474,Z3660⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1761 u97 97) u100 100),Z2790,Z3868⟩,⟨Z954,(R u101 Z2000 101),Z3097,Z954⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),Z3412,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1201,Z2356,Z3506⟩,⟨Z401,(R u85 Z1481 85),Z2586,Z3746⟩,⟨(R u79 Z766 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2838,(R (R Z3923 u12 12) u76 76)⟩,⟨Z990,Z2053,Z3193,Z990⟩⟩,⟨⟨Z88,(R u121 Z1274 121),Z2376,Z3566⟩,⟨Z459,Z1533,Z2642,Z3783⟩,⟨Z896,(R u37 Z1911 37),Z2906,Z4114⟩,⟨Z1040,Z2135,Z3307,Z1040⟩⟩,⟨⟨Z141,(R Z1336 u122 122),Z2435,Z3619⟩,⟨(R (R Z533 u12 12) u15 15),(R u36 Z1723 36),(R Z2697 u100 100),Z3830⟩,⟨Z928,(R u37 Z1961 37),(R u121 Z3040 121),Z928⟩,⟨(R u85 Z1103 85),(R Z2218 u105 105),Z3331,(R u85 Z1103 85)⟩⟩,⟨⟨Z289,Z1388,Z2482,Z3666⟩,⟨(R u78 Z704 78),(R u36 Z1771 36),Z2794,Z3876⟩,⟨(R Z960 u17 17),(R u36 Z2017 36),(R Z3101 u122 122),(R Z960 u17 17)⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3422,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1218,(R u78 Z2362 78),Z3512⟩,⟨Z405,(R u85 Z1490 85),(R Z2592 u122 122),Z3758⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2856 u117 117) u127 127),(R (R Z3931 u12 12) u76 76)⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2060 u100 100),(R Z3205 u122 122),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R u63 Z2390 63),Z3574⟩,⟨(R (R Z481 u12 12) u14 14),(R u78 Z1545 78),Z2646,Z3789⟩,⟨Z901,(R u101 Z1933 101),Z2911,Z4120⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2158,(R (R Z3315 u96 96) u127 127),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1340 u122 122),(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨Z554,(R u36 Z1728 36),Z2765,Z3858⟩,⟨(R Z933 u81 81),Z1983,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z933 u81 81)⟩,⟨(R u85 Z1108 85),Z2250,Z3339,(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1392,Z2487,Z3689⟩,⟨(R u78 Z718 78),Z1782,Z2798,Z3880⟩,⟨Z969,Z2025,(R u121 Z3138 121),Z969⟩,⟨(R u85 Z1167 85),(R Z2325 u105 105),Z3428,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,Z2340,Z3472⟩,⟨(R u79 Z335 79),Z1435,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3712⟩,⟨(R u78 Z723 78),Z1810,Z2806,Z3885⟩,⟨Z980,Z2031,(R (R (R Z3179 u58 58) u61 61) u64 64),Z980⟩⟩,⟨⟨(R u65 Z66 65),(R Z1229 u96 96),Z2369,Z3521⟩,⟨(R u1 Z417 1),(R u32 Z1504 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3763⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1895 101),(R (R Z2881 u52 52) u64 64),(R (R Z3938 u12 12) u76 76)⟩,⟨Z1029,(R u57 (R u41 Z2076 41) 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1029⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1314 u28 28) u58 58),(R u79 Z2412 79),Z3591⟩,⟨(R u78 Z503 78),(R (R Z1601 u96 96) u127 127),Z2680,Z3820⟩,⟨Z921,(R u101 Z1938 101),(R u121 Z2941 121),Z4133⟩,⟨Z1076,(R Z2169 u122 122),Z3321,Z1076⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1367 u25 25) u31 31) u59 59),Z2467,Z3654⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1757,(R Z2776 u53 53),Z3863⟩,⟨Z944,(R u101 Z1996 101),Z3085,Z944⟩,⟨Z1129,(R (R Z2273 u76 76) u100 100),Z3385,Z1129⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1197 32),(R Z2351 u14 14),Z3500⟩,⟨Z385,(R (R Z1446 u76 76) u96 96),Z2579,Z3719⟩,⟨(R u79 Z761 79),(R u36 Z1819 36),(R u63 Z2823 63),Z3914⟩,⟨(R Z985 u81 81),Z2047,(R (R Z3184 u58 58) u64 64),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1265 121),(R u78 Z2373 78),Z3540⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),Z2636,Z3778⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),Z2889,Z4047⟩,⟨Z1037,(R u41 Z2122 41),Z3301,Z1037⟩⟩,⟨⟨(R u65 Z129 65),Z1325,(R u79 Z2421 79),Z3616⟩,⟨Z512,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2688,Z3827⟩,⟨Z925,Z1958,(R u121 Z3028 121),Z4151⟩,⟨(R u21 Z1082 21),Z2201,Z3326,(R u21 Z1082 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1375,Z2475,Z3661⟩,⟨(R u78 Z650 78),(R (R Z1762 u97 97) u100 100),Z2791,Z3873⟩,⟨Z956,Z2009,Z3098,Z956⟩,⟨(R u21 Z1142 21),(R u41 (R u37 Z2287 37) 41),Z3415,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1202 32),Z2358,Z3508⟩,⟨Z402,(R u85 Z1482 85),(R Z2588 u122 122),Z3752⟩,⟨(R u79 Z771 79),(R (R u36 Z1840 36) u44 44),Z2839,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z1010 u28 28),Z2057,Z3198,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),Z2382,Z3568⟩,⟨Z469,(R u78 Z1536 78),Z2643,Z3784⟩,⟨Z897,(R u37 Z1913 37),Z2907,Z4115⟩,⟨Z1041,(R (R Z2143 u44 44) u58 58),(R (R Z3312 u96 96) u127 127),Z1041⟩⟩,⟨⟨(R u36 Z148 36),(R Z1337 u122 122),Z2437,Z3620⟩,⟨(R (R Z534 u12 12) u15 15),(R u36 Z1724 36),(R Z2698 u100 100),Z3831⟩,⟨Z929,(R u37 Z1969 37),(R u121 Z3041 121),Z929⟩,⟨(R u85 Z1104 85),(R Z2219 u105 105),Z3333,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1389,Z2484,Z3668⟩,⟨(R u78 Z705 78),(R u36 Z1773 36),Z2795,Z3877⟩,⟨(R Z962 u17 17),Z2019,(R Z3102 u122 122),(R Z962 u17 17)⟩,⟨(R u85 Z1158 85),(R u101 Z2316 101),Z3424,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1220,(R u78 Z2365 78),Z3514⟩,⟨Z406,(R u85 Z1493 85),(R Z2593 u122 122),Z3759⟩,⟨(R u79 Z775 79),(R u37 Z1875 37),(R (R Z2858 u117 117) u127 127),(R (R Z3932 u12 12) u76 76)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2062 u100 100),(R Z3206 u122 122),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z103 1),Z1305,(R u63 Z2394 63),Z3575⟩,⟨(R u78 Z491 78),(R u78 Z1546 78),Z2674,Z3792⟩,⟨Z903,(R u101 Z1934 101),(R u121 Z2935 121),Z4121⟩,⟨(R u85 Z1060 85),(R (R Z2164 u105 105) u122 122),Z3317,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1341,(R (R Z2458 u44 44) u64 64),Z3649⟩,⟨(R u79 Z555 79),Z1729,Z2767,Z3859⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z934 u81 81)⟩,⟨(R u85 Z1109 85),Z2252,Z3341,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1393,(R u121 Z2516 121),Z3703⟩,⟨(R u78 Z719 78),Z1785,Z2799,Z3881⟩,⟨Z970,Z2026,(R u121 Z3150 121),Z970⟩,⟨(R u85 Z1168 85),Z2329,Z3430,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
