import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275624488) (lf 57349) (lf 57349)) (lf 8412490009117514285188) (lf 14966989007) (lf 1728691)) (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 136903762043033) (lf 3227907)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 15101321423) (lf 3359035)) (node (lf 1279072873654419468) (lf 13758931077) (lf 1621361843396968488) (lf 3539321))) (node (node (node (lf 872488965) (lf 15436374118) (lf 872488965) (lf 872488965)) (lf 1035923583082487970) (lf 6510223377) (lf 114248139091603012690067514)) (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 14967070875) (lf 3178773)) (node (lf 47830433718291) (lf 12685107355) (lf 141302345490653) (lf 3490121)) (node (lf 12819112087) (lf 127008023044231) (lf 15906676909) (lf 3539327))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 828759099802173576) (lf 14430134419) (lf 141304224653501)) (node (node (lf 114908697059465) (lf 136354743648356) (lf 114908697059465) (lf 114908697059465)) (lf 3959857203) (lf 123709890977949) (lf 3490077)) (node (lf 1253401) (lf 1135011022429913260) (lf 1876069) (lf 3539287)) (node (lf 15100813465) (lf 1794253) (lf 17114718415) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 1540282755446358086) (lf 1153061708313116862)) (node (node (lf 14161240211) (lf 139654889193596) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 53332690034775) (lf 3326251)) (node (lf 7969822186296669536392) (lf 21475344432) (lf 131407143297191) (lf 3178861)) (node (lf 29140078370853) (lf 15906513101) (lf 140753462198448) (lf 139648178307096)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335350) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 16040714439) (lf 141303956054201)) (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 136904298930329) (lf 3326211)) (node (lf 99516339658901) (lf 136901614280857) (lf 17114587355) (lf 3408193)) (node (lf 121508719730843) (lf 5839118407) (lf 1007723) (lf 3277179))) (node (node (node (lf 2483134469) (lf 16644333688) (lf 2483134469) (lf 2483134469)) (lf 3288670247) (lf 15101206733) (lf 17114816731)) (node (node (lf 9731956871) (lf 138552827412566) (lf 9731956871) (lf 9731956871)) (lf 3288670225) (lf 1810525) (lf 3211543)) (node (lf 47832446984211) (lf 16845889723) (lf 123709890896033) (lf 3244363)) (node (lf 14966546583) (lf 663623) (lf 139104127590605) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 138549740404776) (lf 1543577607) (lf 1543577607)) (lf 876589) (lf 14161584277) (lf 1139548160517701820)) (node (node (lf 7674638256168252850316) (lf 15772467302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 15101305037) (lf 3227941)) (node (lf 153933305790472) (lf 1564735) (lf 129757741859012) (lf 3318163)) (node (lf 123705863938193) (lf 1925327) (lf 140203773452463) (lf 98966247473176))) (node (node (node (lf 22541666164743) (lf 14362001462) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 122610110881991) (lf 141304359002337)) (node (lf 29138736029715) (lf 846777897163571364) (lf 69825498701903) (lf 3326257)) (node (lf 1270064576834265106) (lf 565315) (lf 130857387475110) (lf 3285391)) (node (lf 55528894275589) (lf 15906611405) (lf 140753327751344) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 16040714383) (lf 16711876792)) (node (node (lf 9887797121270329483268) (lf 16643981379) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 6376087635) (lf 3457285)) (node (lf 12147957909) (lf 136351858458776) (lf 17114587343) (lf 3522881)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 2056427) (lf 3441021))) (node (node (node (lf 78582687194285503361908741) (lf 17046986878) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 101716705222823) (lf 1728595) (lf 2072701)) (node (node (lf 11745222791) (lf 15033262176) (lf 11745222791) (lf 11745222791)) (lf 11879702673) (lf 68725987057741) (lf 3424537)) (node (lf 10256777044238822162438) (lf 103916399665309) (lf 9445746397716005191840) (lf 3391821)) (node (lf 999903581619568790) (lf 663561) (lf 1957999) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 14832672917) (lf 1720444884832075838)) (node (node (lf 1543675923) (lf 16643981419) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 123709890863261) (lf 3309863)) (node (lf 119307280507017) (lf 8523341879) (lf 129757741613220) (lf 3473761)) (node (lf 319523) (lf 6241787981) (lf 17248936173) (lf 117657945423896))) (node (node (node (lf 1677795333) (lf 876598) (lf 1677795333) (lf 1677795333)) (lf 15906250925) (lf 972895731106496662) (lf 17249050873)) (node (lf 29138736029701) (lf 846777897163456660) (lf 12913288357382577635406) (lf 3506485)) (node (lf 12550627475) (lf 1614019) (lf 6913040425) (lf 3359091)) (node (lf 125905692598437) (lf 5436465223) (lf 811059) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 53331750412305) (lf 8389615707)) (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 14832853203) (lf 3178765)) (node (lf 12147925125) (lf 8254873627) (lf 1585320401457348688) (lf 3211591)) (node (lf 8117414157133615890572) (lf 98531217821735768159698950) (lf 68726792233005) (lf 3383707))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 1761491) (lf 208915598884956)) (node (node (lf 927837190414786694) (lf 139653010145376) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 12839366271999406604316) (lf 3244315)) (node (lf 14429659287) (lf 139100905971885) (lf 1859683) (lf 3408215)) (node (lf 10805813401) (lf 745539) (lf 13503584176538449985582) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 120960373522580) (lf 141304358985919)) (node (node (lf 12013707411) (lf 17046683755) (lf 12013707411) (lf 12013707411)) (lf 169328347742228) (lf 16980353181) (lf 3195179)) (node (lf 119309428072601) (lf 17114325167) (lf 6912794663) (lf 3391845)) (node (lf 1368227) (lf 7315628109) (lf 17248936113) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 17046683702) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 16711885015) (lf 1157564759124410592)) (node (lf 10182836931262867980292) (lf 11437260579116744491030) (lf 123710025162959) (lf 3424567)) (node (lf 1286173) (lf 1613893) (lf 991333) (lf 3408249)) (node (lf 99517413499013) (lf 7449731143) (lf 2056403) (lf 136349911810076))))) (node (node (node (node (node (lf 548869) (lf 12080021539) (lf 548869) (lf 548869)) (lf 8412526037914533249156) (lf 16040730831) (lf 137454121795762)) (node (node (lf 92919001325701) (lf 15301640259) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 16711950553) (lf 3252619)) (node (lf 10537312403) (lf 11437260579116744491030) (lf 17114603743) (lf 3277119)) (node (lf 121506840682651) (lf 15369543813) (lf 893035) (lf 3162491))) (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 1035923583015338118) (lf 15101206735) (lf 17114833147)) (node (node (lf 918828892453707908) (lf 14362173526) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719377) (lf 14698569883) (lf 3227925)) (node (lf 30238247673863) (lf 16845873339) (lf 141302345490649) (lf 3539273)) (node (lf 14966595727) (lf 963883583311200390) (lf 16980484301) (lf 83572547584016))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 828759099802157192) (lf 14698569875) (lf 1153060609606910172)) (node (node (lf 6493974569610265067656) (lf 138553766936676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 16980353243) (lf 3522845)) (node (lf 13745439023113) (lf 1135011022429913244) (lf 13134568224772871192612) (lf 3277149)) (node (lf 15100813457) (lf 1925325) (lf 17114718383) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 1540282755446358038) (lf 1148555359906676926)) (node (lf 7748434236364146507923) (lf 103916265447589) (lf 69825498701915) (lf 3178801)) (node (lf 7969822190145161576584) (lf 21475344432) (lf 130857387704518) (lf 3244397)) (node (lf 29139809902597) (lf 14832738501) (lf 130857723101360) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 548899) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 13893165199) (lf 17181909208)) (node (node (lf 24740957921293) (lf 876611) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 1117015867454570648) (lf 3350935)) (node (lf 10537345173) (lf 136901614182553) (lf 140202699579599) (lf 3440961)) (node (lf 103914654638229) (lf 6912860231) (lf 1941739) (lf 3375485))) (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 3288670217) (lf 14027432081) (lf 17114816699)) (node (node (lf 113809185431687) (lf 139652339056726) (lf 113809185431687) (lf 113809185431687)) (lf 11215841098488869093392) (lf 68725987057755) (lf 3277079)) (node (lf 47832446984199) (lf 12550824091) (lf 141302345474209) (lf 3260747)) (node (lf 14966546575) (lf 5436399625) (lf 139104127590573) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 139649252048936) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 14832836805) (lf 1153060608667254972)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 16980386013) (lf 3309861)) (node (lf 153933305774088) (lf 4228341815) (lf 129757741858980) (lf 3375457)) (node (lf 1008894837687255184) (lf 1794243) (lf 131407143362735) (lf 10200989720))) (node (node (node (lf 1677795335) (lf 15033172022) (lf 1677795335) (lf 1677795335)) (lf 7315234829) (lf 122609976631495) (lf 17249067257)) (node (lf 29139004465171) (lf 846777897163571348) (lf 69825364451415) (lf 3375413)) (node (lf 10537361555) (lf 581699) (lf 1071983720075411622) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 1007699) (lf 10469425180)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 8781650092566125265038) (lf 140754200232120)) (node (node (lf 86321394720901) (lf 16644595832) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 6376087579) (lf 3514795)) (node (lf 99516339626117) (lf 136351858360472) (lf 9371954918371161194702) (lf 3547567)) (node (lf 8117414157133615939732) (lf 6912794631) (lf 1941613) (lf 3506557))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 6107619411) (lf 68727732019293)) (node (node (lf 13892706439) (lf 15772418144) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 53332555702301) (lf 3473689)) (node (lf 10268893331) (lf 139100906021045) (lf 9445746397716005126304) (lf 3457359)) (node (lf 999903581619568782) (lf 1477224662940811272) (lf 69826438291535) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 120960776290500) (lf 1720444884831944766)) (node (node (lf 1812127763) (lf 16644923512) (lf 1812127763) (lf 1812127763)) (lf 169328347856932) (lf 139103322218653) (lf 3326247)) (node (lf 119309428007063) (lf 8523341871) (lf 1892455) (lf 3490145)) (node (lf 417827) (lf 7315529805) (lf 16040960209) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 1925174) (lf 22541666230281) (lf 22541666230281)) (lf 12684992677) (lf 999917878962077846) (lf 141304224751841)) (node (lf 29139004465157) (lf 34638307680295) (lf 123710025195735) (lf 3522869)) (node (lf 14698111123) (lf 1630403) (lf 991335) (lf 3391859)) (node (lf 99517145063557) (lf 6376005711) (lf 679987) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 6510223437) (lf 8389615675)) (node (node (lf 112710479126669) (lf 17047249022) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 16846135515) (lf 3211535)) (node (lf 6641530511650192507012) (lf 11585104751532957909018) (lf 193520556818524) (lf 3375433)) (node (lf 10805797015) (lf 127008023109831) (lf 13429720636300764741676) (lf 3408255))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 828759099802173604) (lf 1794259) (lf 208915598770268)) (node (node (lf 44533509398541) (lf 126459138850916) (lf 44533509398541) (lf 44533509398541)) (lf 797232803100295312) (lf 12839492372788972978204) (lf 3277083)) (node (lf 118207768879239) (lf 139100905971869) (lf 6913040483) (lf 3424599)) (node (lf 10805813393) (lf 12175328519692063703106) (lf 17114718439) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 120960776175764) (lf 1153061709118554334)) (node (node (lf 10403111059) (lf 17047576702) (lf 10403111059) (lf 10403111059)) (lf 103916265447603) (lf 139103053652125) (lf 3244331)) (node (lf 6789122479188201341064) (lf 139650796044462) (lf 61029808136231) (lf 3359079)) (node (lf 1466531) (lf 100344827939109294114897932) (lf 17248919761) (lf 15771828248))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 14564384921) (lf 3162371)) (node (lf 86321931657363) (lf 1396149973036711974) (lf 140202833862871) (lf 3473719)) (node (lf 1279038238836817932) (lf 6778626117) (lf 8120999977) (lf 3424633)) (node (lf 125906229502117) (lf 7449862223) (lf 2056371) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 12080930868) (lf 155655) (lf 155655)) (lf 8412526040113556504708) (lf 14027448463) (lf 2039929)) (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 15101272217) (lf 3260675)) (node (lf 12147925139) (lf 101716973658265) (lf 140202699612375) (lf 3350935)) (node (lf 103914386186389) (lf 1026932878448541828) (lf 909419) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1925283) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 123709085573265) (lf 16980599003)) (node (node (lf 1215997189231337478) (lf 15772336214) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3288703017) (lf 16846119067) (lf 3277077)) (node (lf 47830433718279) (lf 12819325107) (lf 123709890961617) (lf 3162443)) (node (lf 10403111055) (lf 1035941177349128326) (lf 16980484269) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 14564352197) (lf 1153060609606910140)) (node (node (lf 7674566190327676371080) (lf 139653278580836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 14832853149) (lf 3178789)) (node (lf 153933305790484) (lf 1135011022429847708) (lf 125909316706469) (lf 3293533)) (node (lf 88521223381137) (lf 1695939) (lf 16040714415) (lf 10939990040))) (node (node (node (lf 1122313) (lf 548918) (lf 1122313) (lf 1122313)) (lf 3288702989) (lf 1540278906820018198) (lf 141304359002361)) (node (lf 1220629) (lf 101716973625493) (lf 53332690001999) (lf 3211569)) (node (lf 7969822190145161560200) (lf 2621488) (lf 130857387704486) (lf 3309933)) (node (lf 55528894308389) (lf 15906480325) (lf 1153052362329948336) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 1597475) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 16040845519) (lf 17181909176)) (node (node (lf 42333143965709) (lf 1925187) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 1794139) (lf 3416479)) (node (lf 99516071190661) (lf 101716906541208) (lf 14967038159) (lf 3473729)) (node (lf 121508719763613) (lf 5302181895) (lf 1958123) (lf 3391869))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 15101206673) (lf 16846119099)) (node (node (lf 11745239183) (lf 125359358771296) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 53332555816989) (lf 3375385)) (node (lf 10256632912558071889926) (lf 16845856923) (lf 9445746397716005191888) (lf 3293515)) (node (lf 855771900466610318) (lf 581641) (lf 130307497500845) (lf 98965710602256))) (node (node (node (lf 4764803079) (lf 12080037940) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 14832836757) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 15101304989) (lf 3211559)) (node (lf 101715094462613) (lf 8523341883) (lf 125909249589412) (lf 3408225)) (node (lf 1335331) (lf 1053962173398220994) (lf 140203773255855) (lf 10201096216))) (node (node (node (lf 13745036271621) (lf 15301640246) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 999917878962176198) (lf 141304358969569)) (node (lf 15944596496389) (lf 828761849185206420) (lf 69825364418639) (lf 3391797)) (node (lf 12550643867) (lf 680003) (lf 8121016421) (lf 3342703)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 1007667) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 1712209) (lf 2056315)) (node (node (lf 95117487743109) (lf 16912449603) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 8255135771) (lf 3547567)) (node (lf 10537312389) (lf 1531963) (lf 1843297) (lf 3178821)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 10000343173) (lf 11274731560) (lf 10000343173) (lf 10000343173)) (lf 101716705222821) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 113811198697607) (lf 136354475212896) (lf 113811198697607) (lf 113811198697607)) (lf 11879686313) (lf 68725987057693) (lf 3490073)) (node (lf 118207768879251) (lf 139100906021021) (lf 9445746397715736690848) (lf 3277139)) (node (lf 999903581619536014) (lf 630851) (lf 69826438291503) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 120960776290452) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 169328347856916) (lf 16980353229) (lf 3522857)) (node (lf 101715094446217) (lf 11732696719070832541742) (lf 7449927751) (lf 3514795)) (node (lf 811043) (lf 5436448781) (lf 16040960177) (lf 125354526933016))) (node (node (node (lf 1677860873) (lf 16643981366) (lf 1677860873) (lf 1677860873)) (lf 11611185293) (lf 999917328870719638) (lf 17249050849)) (node (lf 10182728842672787832836) (lf 34638307680279) (lf 140202833862875) (lf 3359031)) (node (lf 14698373275) (lf 1728707) (lf 8121016361) (lf 3252619)) (node (lf 125906229469349) (lf 7449747535) (lf 1666398938913718322) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427527) (lf 5436448785) (lf 8523833435)) (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 14832853147) (lf 3244303)) (node (lf 1237015) (lf 12819341499) (lf 193520556818512) (lf 3424585)) (node (lf 12819112091) (lf 118211393151111) (lf 16980484325) (lf 3441023))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 1728659) (lf 141304224768221)) (node (node (lf 44533509398537) (lf 15301697636) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 15101305051) (lf 3391773)) (node (lf 14429642899) (lf 139100905906333) (lf 15504023779) (lf 3473751)) (node (lf 15100813469) (lf 1695949) (lf 16040911055) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 1761367) (lf 1153061709118554302)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 101716973740197) (lf 9298167940976811278492) (lf 3260715)) (node (lf 7969714099905612644488) (lf 21475344432) (lf 13208364209366475784230) (lf 3457383)) (node (lf 1859747) (lf 14027432133) (lf 17248919729) (lf 136349643374616))) (node (node (node (lf 92919001325703) (lf 14362894422) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 136904298930391) (lf 3187075)) (node (lf 99516071190675) (lf 1396149973036711958) (lf 15101321431) (lf 3506487)) (node (lf 1279072873654468628) (lf 11953940561512599404548) (lf 827433) (lf 3449251)) (node (lf 125906229436549) (lf 100949364644900102929432590) (lf 1859795) (lf 139648446742556))))) (node (node (node (node (node (lf 548883) (lf 442403) (lf 548883) (lf 548883)) (lf 1368103) (lf 14966972615) (lf 3080313)) (node (node (lf 756688309476966532) (lf 15435874371) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228243495) (lf 16711884953) (lf 3293443)) (node (lf 86321931657349) (lf 136901614280873) (lf 14967070935) (lf 3375425)) (node (lf 121506572230797) (lf 1630279) (lf 876643) (lf 3219847))) (node (node (node (lf 1409392645) (lf 16643981347) (lf 1409392645) (lf 1409392645)) (lf 26940786663461) (lf 14027448465) (lf 16980598971)) (node (node (lf 1216014783430647814) (lf 136353804124246) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288702993) (lf 9224371956933029675162) (lf 3293461)) (node (lf 47832447000599) (lf 12819325083) (lf 141302345474257) (lf 3195211)) (node (lf 12819062935) (lf 1035945575395639430) (lf 15906480301) (lf 9663963152))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (lf 483373) (lf 14832787653) (lf 1153060609606779068)) (node (node (lf 7674638247921714299016) (lf 15435915366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 139103053766813) (lf 3195173)) (node (lf 1261021641035644936) (lf 1135011022027194524) (lf 130307497435301) (lf 3211615)) (node (lf 123705863938201) (lf 1794255) (lf 140203773452495) (lf 92369177608216))) (node (node (node (lf 13745036271623) (lf 1597494) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 1540282755446259734) (lf 17249067261)) (node (lf 15944596496403) (lf 103915996881045) (lf 69825498701911) (lf 3244337)) (node (lf 1269787) (lf 1597507) (lf 127008761233574) (lf 3211631)) (node (lf 55528894341157) (lf 13758931085) (lf 140753461969072) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 14966972559) (lf 140754200232120)) (node (node (lf 42334217805837) (lf 1597547) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 6376104027) (lf 3449251)) (node (lf 10268876933) (lf 136351858458792) (lf 17114587351) (lf 3506497)) (node (lf 6936696433977169445004) (lf 6912925767) (lf 1925347) (lf 3416479))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 101716168335525) (lf 1008921229322190992) (lf 9372081034554964132026)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 11879702697) (lf 68725718605853) (lf 3408153)) (node (lf 10256777027746147745798) (lf 9224227824150620029082) (lf 8302034753247350751392) (lf 3342667)) (node (lf 999887088542466190) (lf 663621) (lf 9298226494919463764140) (lf 9664118800))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 14564237461) (lf 1720444884832075870)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 837768498751226002) (lf 139103322218701) (lf 3227943)) (node (lf 101715094462601) (lf 4228309039) (lf 1062975421309026468) (lf 3440993)) (node (lf 303139) (lf 1679437) (lf 9372022478413690945710) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 15435874358) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 999917878962176150) (lf 17249067233)) (node (lf 29139004497941) (lf 846776247694688404) (lf 12913153249393756520526) (lf 3424565)) (node (lf 14698127515) (lf 811075) (lf 843877) (lf 3482023)) (node (lf 95119098552453) (lf 1695823) (lf 811091) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 6510223439) (lf 8523849851)) (node (node (lf 112709673787525) (lf 16913031292) (lf 112709673787525) (lf 112709673787525)) (lf 12819226767) (lf 14967087323) (lf 3383707)) (node (lf 12147990677) (lf 4228341787) (lf 53332690051153) (lf 3342661)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 12470404365078690807826) (lf 208915598884972)) (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (lf 11879686289) (lf 68725718491165) (lf 3522841)) (node (lf 10268893319) (lf 103915996946589) (lf 9445746396616225063072) (lf 3359063)) (node (lf 999903581216882830) (lf 647235) (lf 13503516619794991923246) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 118761350267028) (lf 141304358985951)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 14832738461) (lf 3162411)) (node (lf 101715631349897) (lf 17114325179) (lf 7449927719) (lf 3539297)) (node (lf 1351843) (lf 6241755205) (lf 17248936145) (lf 126454038577176))) (node (node (node (lf 2751668233) (lf 16912449590) (lf 2751668233) (lf 2751668233)) (lf 15906218149) (lf 15101272279) (lf 17249018081)) (node (lf 10182836929063844724740) (lf 34638307581975) (lf 15101321435) (lf 3408183)) (node (lf 981886983818403986) (lf 1859779) (lf 843817) (lf 3375481)) (node (lf 125905424130181) (lf 6375989319) (lf 2056419) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 783718705347707014) (lf 53331750395921) (lf 8523833403)) (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 16846151899) (lf 3522833)) (node (lf 30238247673875) (lf 12685107379) (lf 193520556802128) (lf 3457353)) (node (lf 14966595739) (lf 127007486173319) (lf 15906676941) (lf 3506559))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 828755251310133384) (lf 14698602707) (lf 141304224653533)) (node (node (lf 10035389073414974177288) (lf 15772450916) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3691421747) (lf 139103322218715) (lf 3440925)) (node (lf 14429642887) (lf 851282596235411612) (lf 8634112179769926238370) (lf 3490135)) (node (lf 10805780625) (lf 1679555) (lf 16040911023) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 52232641372183) (lf 1153061709118423230)) (node (node (lf 12013756563) (lf 139654620758136) (lf 12013756563) (lf 12013756563)) (lf 101716973740181) (lf 1826911) (lf 3309867)) (node (lf 7969822190145161576596) (lf 2621502) (lf 127008828350631) (lf 3342697)) (node (lf 1351717) (lf 14832771277) (lf 140753462198480) (lf 138548666662936))) (node (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (lf 1433647) (lf 123709622509721) (lf 3195139)) (node (lf 10268876947) (lf 1396146124410372118) (lf 140202833862863) (lf 3522871)) (node (lf 1279072873654468620) (lf 15369609413) (lf 991273) (lf 3506553)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 1859763) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1182310c5890c41 0x139423048e3871e 0x1df43a748e5872a 0x23a628d88e78d62) (w 0x44c0fc833705e1 0x44c0f982f091d7 0x23be30b865291db 0x63e1398275031d)) (q (w 0x1d62478c5eb0ca5 0x1cdc23347598f1e 0x524479c6ad0d2e 0x23de3cc873691eb) (w 0x1ab447cc7990de9 0xafc0a282fd11f7 0x23fe3c7878c91fb 0x240e31a89018e9a))) (q (q (w 0x24162ca84b10a36 0x241e1f383e3032d 0x1592484c29b0171 0x49c0a2490b8bfe) (w 0x28c05580c6921b 0x17e432d40ab879a 0x16740208384818f 0x1894321845308aa)) (q (w 0x23dc356490f8876 0x17b417e491188c6 0x1e7437e89138ca6 0x1cec39f868f0d26) (w 0x140427b83cc922b 0x24662f98462922f 0x115402081030039 0x17e422a491b88a6)))) (q (q (q (w 0xbf248fc643123b 0x188c3214921857e 0x249609c846e9247 0x1e2c493c7990f2d) (w 0x4cc09b801c9253 0x24b607782d49257 0x167442b492f8be6 0xc1c308493190c2)) (q (w 0x24d60e081629267 0x1d3449bc78f0d79 0x1e5c3cc87769273 0x44422a493b8c0e) (w 0x1bbc3be86be927b 0x24fe3c787088d7f 0x1e1c39346bd8d7a 0x250e242883c9283))) (q (q (w 0x1d2a4a2c6230c8d 0x25263cb89478f32 0x1dc42fa494b8a3a 0xc2442347718d2e) (w 0xd6412f494d860a 0x2546332860a929f 0x1b62377c77d0ddd 0x23e437549538f0e)) (q (w 0x255e2ce854892ab 0x2566347877b0c0d 0x11844a3c9470e6d 0x257634b86ea92b7) (w 0x1c3c4afc7550ea5 0xd844b1c51d12c3 0x259649f86ec86c3 0xc6624a831902d1))))) (q (q (q (q (w 0x193a24ac4fd08dd 0x1a4c3cf49678bd6 0x25ae3c7874c92d3 0x2534419830b10bd) (w 0x25b63118644929b 0x7b40fa88bf04bd 0xd44329496f83ae 0x25ce10b825e92e3)) (q (w 0x25124bac7990e0d 0x1aa409649778cd2 0x25e647c8706825b 0x1fa24bdc1ed04bd) (w 0x1aa4097497d8222 0x25fe0dc81ae8d53 0x20ca4c0c2bf05ad 0x167432549838222))) (q (q (w 0x1b0634986c0930b 0x1dfa4c3c1f50485 0x26263a986070d26 0xeec36f87490e59) (w 0xb2c175498b849a 0x41400e498d820a 0x16742e185e0931f 0x93434586e09323)) (q (w 0x1bb43c787788dc3 0x26564c089938c0e 0x11824cbc43908a9 0xcec323499991e2) (w 0x249628789249337 0x11524bec10b12f9 0x135c1e6499d89b2 0x1e3c376499f898a)))) (q (q (q (w 0x20a4449801c9343 0x268e3aa86f09127 0x14724d2c16b0039 0x25d43cb49a789ce) (w 0x26a64b2836492eb 0x18324d5c6650c19 0x76411f49ad860e 0x1df43bd49af83ae)) (q (w 0x71c0ae49b18e16 0x26d627e84729367 0x194a3adc7990eb5 0x16742ef49b78c3a) (w 0x26ee267852c9373 0x14d236fc6df0499 0x9024dec1c10a06 0x134c4cd49bf8436))) (q (q (w 0x125c1f183cc9383 0x271647884629387 0x271e09d81350039 0xd7a4e4c4b50301) (w 0x1bd417f497992f2 0x1bbc3c849cb8d2e 0x12d431c82d50ddf 0x267c48d49cd81de)) (q (w 0x267e3be87909237 0x263a377c6ef0c71 0x12d431c498f8232 0x27462d785e2939f) (w 0x274e08780ff0039 0x246c1c0849b09b9 0x180c4eac45708aa 0x53409a89c7059e)))))) (q (q (q (q (q (w 0x115c4e18454938f 0x18ba4e9c9d31387 0x96412b849f0cae 0xe0c1c089d08caf) (w 0x4f400e811908ae 0x180a4ebc43906e6 0x96432b89c305be 0x276e47c878a93b3)) (q (w 0x185c1a8863905f2 0x4644ea86630fc2 0x12d408e813d003a 0x246c4ec87c108de) (w 0x145418687df0872 0x274c23742f984b2 0x276c17d49d38872 0x275630b83510c72))) (q (q (w 0x21324ecc66b0fc1 0x180a4edc7cb0612 0x4d422a82cf0c7a 0x277621c89d3029a) (w 0xd7a4efc35105f5 0x25e417d49e18e0e 0xafc4ec89e386a2 0x1f1c18387cb0f92)) (q (w 0x1e324f2c611040e 0x279e1af893f927e 0x101c289c4a10a25 0x11524f4c1b5035a) (w 0x1b5a31ec6030c7a 0x24412686990f0a 0x1a6631686028123 0x724f5c6710c15)))) (q (q (q (w 0x1154237804101aa 0x10e424d849f08a6 0x2794112830c93db 0x1d9a4f2c60b0c22) (w 0x27be2db83bb1282 0x10e448d49f186a6 0x1840ec83730746 0x1e7439f899893e7)) (q (w 0x1be437e868f0d26 0x1a4e1a884e705f6 0x1cea4fac66b0c15 0x27e63ce89f78efa) (w 0x17cc4b889fb88c2 0x1a4e27386930bda 0xaf430189ed0c5d 0xe6c21c867105f2))) (q (q (w 0x27d43f086930fa2 0x276c10f82570522 0x182c4f282d1060e 0x7641c383730c22) (w 0x157c2b08061040e 0x1df438e42f98fb6 0x1f2a4f2c74f0e3b 0x27f610389ed8d26)) (q (w 0xa4410f82310bcd 0x7644fe87e10cc2 0x27fe311865a93fb 0x1be63ce877d0df1) (w 0x27f2500c65305f6 0x1dd434049fd8c12 0x180a501c0090db6 0xce412f4a058c5e))))) (q (q (q (q (w 0x28262548458940f 0x146a503c333140d 0x164c31b4a0b8956 0x81c1c389ec941b) (w 0x27b617c84790fa2 0x283e346878d0c71 0x147c508c9010c71 0x25ee4bd82ec9427)) (q (w 0x276250ac2bf05a5 0x101c4fe860d13da 0x11e43e883a307fe 0x1841c3837305f2) (w 0x139c23042f98ac2 0x5bc26384a693b3 0x27b6164825e898f 0x152a4fec35106c5))) (q (q (w 0xafc17d4a178b52 0xcd419e825e9433 0x194a50ec1991437 0xc9c1ad4a1f9292) (w 0x1a22510c1b5035e 0xb2c07146898d16 0x288e3a6851a8d17 0x1bf439fc7550e7d)) (q (w 0x289e2518602944b 0x2862514c6170c69 0x25ac3764a2b86a2 0x2406480851e92d7) (w 0xd7a516c78b0c71 0x28c628d8a2f92c2 0x18e24adc95b0a35 0x25941af4a3393ce)))) (q (q (q (w 0xf3251bc2d5146b 0x179c2f083ff0b4e 0x284428d4a3986e6 0x179c13885de9423) (w 0x28ee4a3851a84e3 0x28f633084690c15 0x32a51fc4790c15 0x101c1d14a418376)) (q (w 0xa34118821e9487 0x290e5218660948b 0x18da523c62b04bd 0xafc4f1493f927e) (w 0x292e51282fe9493 0x293609382bf08ce 0xffc2f34a4f89ce 0xdcc529c3a314a3))) (q (q (w 0x76410f828d14ab 0x6ec3f64a5780c2 0xa7c1b24a598f62 0x295e2b08a5694b7) (w 0x2952390c7550e41 0x15840308a570462 0x1ade34a86b694ab 0x11ba52aca3f14a9)) (q (w 0x29543064a578a0e 0x1a0c340800894ab 0x1a0e474814a8d03 0x6c2474c57d10ad) (w 0x10fc34c4a5d82da 0x2986370876c94bf 0x1054531c5930bc5 0x1b5634a86d494cb))))))) (q (q (q (q (q (q (w 0xeca37fc6950dfd 0x724f2c51f13ca 0xbac4768a678596 0x29ae10c825e94d3) (w 0x93234ac6950de5 0x10844f246f39406 0x280e166860293cb 0x19ac4314a6d8c56)) (q (w 0x1b6e36d824c94df 0x97a394c7290775 0x29a4538c3370662 0x7cc5334a69860e) (w 0x236a533c2f105d6 0x19ac3fe4a738cd6 0x17ec191897a94eb 0x10843df43238b22))) (q (q (w 0x29de2be884a92f7 0x19c44704a79918a 0x5bc2534a7b8cd6 0x29fe314850914fb) (w 0x1aba540c59d0a95 0x332541c6ed0f1e 0xdc0434a858376 0x2a2613982ea950f)) (q (w 0x1acc38fc76f0e3d 0x2a3606f82ce9517 0xcba547c70b06c5 0x1d43d54a9182da) (w 0x239c28f4a9380ee 0x2a5e2d5854a952b 0x194a54cc6710c19 0x2a764ef8a9b8bda)))) (q (q (q (w 0x23ee18088fb0291 0x19ee33e867b0011 0x119233ec8f70dd5 0x49c15f8a4b9496) (w 0x291e2c88a46953f 0x2a8631485090cc5 0x288e34684df1445 0x29a60ec8a69043d)) (q (w 0x1c2c3bec77d0d61 0x139c51d89d89547 0x2a9e311865c954b 0xe8a522c1d91489) (w 0x2aae51f8aa986e6 0xa2c2db834d14c1 0x52a530c64f0ca6 0xafc17f4aad80e2))) (q (q (w 0x2ac62548454955f 0x19c452a4ab381ca 0x116401c801c956b 0xbb412186010596) (w 0x263c53381ed04de 0x7cc21e801c956f 0x27b44c782ed0c06 0xf2453484dd156e)) (q (w 0x11e41d183bd078e 0xc1c53386110646 0x1844c7855f0432 0x87a191c37303b2) (w 0x299e03089ed83b2 0x1cec347879d12e1 0x1d452087aa8e77 0x290634b86ad0292))))) (q (q (q (q (w 0x1bd2534c1270e6e 0x11942f982ff1482 0xbb4543834514d2 0x49c1b9898f070e) (w 0x1cec2334a41906a 0x198c425861709ce 0x21241c38a410bf6 0xe8c20383ff0816)) (q (w 0x20ec41a812706e6 0x29063a5851a8e77 0x116423384a91475 0x74425804309ce) (w 0x17ec30082cb0cc6 0x49c39d82eb05e2 0x95c148828d106a 0xe8c2038a67049e))) (q (q (w 0xe1c30884791076 0x263c17c8561040e 0xc8c1b981d900c2 0xbfa39dcab50a2a) (w 0x2a1e2328a698be6 0x20ec349866b1095 0x278c4254ab7870e 0x126c3018663057a)) (q (w 0x115422b83e3079a 0xdcc1cd84391386 0x21142af8561040e 0x6340c481b29573) (w 0x2ae455b418d88aa 0x182410f88350522 0x263c1038a550e76 0xc8c1b981d900c2)))) (q (q (q (w 0x63239dc515156a 0x17e431786610c12 0x101c1e38ab50ac2 0x63603083730746) (w 0x274455bc3830a99 0x180c21e8ab9803a 0xb6c1718345031a 0x7644c7855f0ac2)) (q (w 0xa4c12b824f156a 0xffc1de828d0522 0x18412c83730746 0xb6e1658ab8831b) (w 0xffc1de898f05da 0x274255cc3730746 0x2aee00e89d183fa 0xffc1de8603087a))) (q (q (w 0x2ae417083730746 0x93c12c828d031a 0x1842b0855f156a 0x17cc2324ab983b2) (w 0x1bd439b8a86957b 0x2afe03b8148950f 0x19ac3174ac18d5a 0x2ad40c6860d1572)) (q (w 0xdcc1d183c704ae 0xd120c6c06104b2 0xe6c23c84391236 0x1840ec8373031a) (w 0x96412b824f156a 0x147c20a89d6831b 0x524358868f0e9e 0x11bc03b84a9023a)))))) (q (q (q (q (q (w 0x11e421c89c308aa 0x2ad417c85610736 0xdcc0ec8061131e 0x964146824f0e76) (w 0x15843048a508d1f 0x1ac603083730746 0xbac17882cb1575 0xb6e16e82da8e77)) (q (w 0x115c4e1c5470bc5 0x274400e8201087a 0x1cec35882db05de 0x7644c7855f0ac2) (w 0x93c28a8ab50646 0xffc1de818d051a 0x9641b9868f0746 0x2a8c0a4418d80c2))) (q (q (w 0x63410f42db86ca 0x1840ec85150646 0xd44519418d956a 0x3c40a543238c2e) (w 0x18dc14f8a648d1f 0x1d2c3c583650a3a 0x25e450c46b18e0e 0x9344a987468e77)) (q (w 0x47426f846e92a7 0x1d340a2898f8a36 0x18e43c6868d0d5e 0x246c3f580ef096a) (w 0x292421c887710e6 0x18410381d906e6 0x278c43b491b88f2 0xe6c48d85ed0c2e)))) (q (q (q (w 0x246e55a82f9040e 0x27464548a4f10ed 0x29224ebc16b0325 0x1845544a4f840e) (w 0x18bc546860294a3 0x102c20381b702da 0x27343f58a51078e 0x10c42f9811d0692)) (q (w 0x1e5c4ec846711de 0x139c35886970e6e 0x185c527887310d2 0xe1c326891b13a2) (w 0x157c2b0820703b2 0x1ac60c68ab505f2 0x18e248dc0990191 0x299616a89d18bda))) (q (q (w 0x1e3634686ed0f1a 0x1c241af4ab98e9a 0x1bb4331868d0692 0x3bc4e682d50c2a) (w 0x2aec51186ec9577 0x288e25a80ef05aa 0x27ce528847913e5 0x2aee358866b10f1)) (q (w 0x34081838508ad 0x180c11782cf0a96 0xe8c23c84390c22 0x87c03081d906e6) (w 0x9741e1858b0b22 0x1840ec89f304b2 0xa7c53143c38abe 0x1c1c3c583650c6e))))) (q (q (q (q (w 0x49c2f58a870d2e 0xe6c33588ab153e 0x81c1c383c307fe 0x2aec358818d0ac2) (w 0x1ac453a43c385f2 0x263c17f43c38786 0x1bd43a684790872 0x2a7c34b868d1156)) (q (w 0xb542f586eb0dda 0x3bc25a8a23139a 0x158410383870786 0xbe455d82bf0d62) (w 0x1ad44d182d485f3 0x29ea346c1450787 0x269217cc6b105f2 0x112c0cc81930126))) (q (q (w 0x251c28e4697889e 0xadc06446b188ce 0x1bd61c1845a8ddb 0x227a4c7c0e508b1) (w 0x139c42549a38afa 0x15f446249a59076 0x139c30b8a109447 0x29d60b580e294c7)) (q (w 0x19ac43186931099 0xe1c10382f910a6 0x198a543c39b031a 0x1a4c5374abb86ae) (w 0x29565438a549587 0x218425a832314dd 0x21744f987e9109a 0x2aac0c68ab505f2)))) (q (q (q (w 0x29920c6c06114aa 0x277217cc7930de2 0x218c34988530736 0x217410f866504ae) (w 0x276c184830b10c2 0x81c24386110c16 0x1841b9838703b2 0x27760c681410abe)) (q (w 0x18424f9c07f0189 0x12044f54a55890e 0x2a62537c18d14cb 0x179a543c18d0616) (w 0x87c1468ab58ce2 0xffc2b081d9150e 0x1841b98a6f0746 0x2a1e0b7819294df))) (q (q (w 0x180a527ca4f10ed 0x29ea562c17701c2 0x277653789dd149e 0xa4c14884070369) (w 0x5640a9821f0746 0x1834305830b0902 0x1841b981d913ba 0x15f44244153831a)) (q (w 0x28d651a82d293bb 0x289a527c62f1589 0x2a340dc8a4f094a 0xa4c14881b7036a) (w 0xc2c10f825704b2 0xb4403081d914aa 0x76424089d2944f 0x101c03083730746)))))))) (q (q (q (q (q (q (q (w 0x29be1858a54949f 0x289c5278259043e 0x6342af806103b2 0x11ba513c1530c62) (w 0xe6c4e94a4f8872 0xb3c50249d386e6 0x116c2548634940b 0x24ac3cc83830f16)) (q (w 0x76427384670e6e 0x47430b8373070e 0x1cdc52488688e6f 0xffc2f185930b5e) (w 0xdcc10383a3077a 0x5340308a450c62 0xe6c21c89c6829b 0x87c1278257029a))) (q (q (w 0x7642438a550616 0x15842af806106e6 0x54c318818d0a2a 0x180a0a6ca2705a2) (w 0xe8a196c32d0656 0x289c0a683c90272 0x5360c6806106e6 0x1d5421087530a3d)) (q (w 0xaa41b287378e1e 0x1ff43df84b51257 0x292a4e3c1b9037e 0xe1c45589e9023a) (w 0x11ac32b8602944f 0x4e40d681b5151a 0xf1c1d1446b84ae 0x289c0998431140a)))) (q (q (q (w 0x764103846b13d2 0x14542af806106e6 0x21e415f88db05a2 0x271c148829304ae) (w 0x764185821f1096 0x54c318818d00c2 0x5360c68a55029a 0x54e1dd89410e8d)) (q (w 0x24c4f9429389e2 0x11ae19083408747 0xd922afc62b1575 0x147c3a987550e1e) (w 0x1d1e15483648caf 0x11920a6c66b0299 0x1182181c303144a 0xc2430847538bd6))) (q (q (w 0x217409c89d29283 0x1840ec84811282 0x214a4e3c14d031a 0x81c4ed83091586) (w 0x5340c68141070e 0x5360c68a55138e 0xd0e1a18251068d 0x87c1a3c30b0c19)) (q (w 0x63403081d9138f 0x185c4b849d3829a 0x182a502c4e713e7 0x28f45214a25890e) (w 0x294a51ec373144f 0x18430583730902 0x6340a689d3051a 0x1224305414d8ac2))))) (q (q (q (q (w 0xa444e3418d9172 0x1840ec818d147a 0x87c1488a26831b 0x87e030837303b2) (w 0x16443148a39148d 0xb524e9c1d9138f 0x140c32d495592aa 0x291410f821913a6)) (q (w 0x2152513c0610ac2 0x1f4c435889d149a 0x274c32d84df144e 0x1845228387040e) (w 0x53410f8219135a 0x271c32d49d38ac2 0x8644e981d90a1e 0x15840308a45043e))) (q (q (w 0x120c305421f8c1a 0x63410f88b9138f 0x152a0c6c561029a 0x15862a6821f87ca) (w 0x5344e9c6771171 0x6360c6866b031a 0x1782513c43908ad 0x184251ec5e707c2)) (q (w 0x2b40654a4388f2 0x1ad44b488ee948b 0x293629e856692d3 0x11b2529c0990331) (w 0x13cc2364abb89f2 0x140c32f4ac3887e 0x2b1e29e8564958b 0x4340b2803705d9)))) (q (q (q (w 0x1e5e4ae87969593 0x245e428885d122d 0x14d23aec76f0eb9 0x13f429a495d8846) (w 0x108c27c85349597 0x2b3e2688536959b 0x18e43bdc99f0ef5 0x2b4647b8776933f)) (q (w 0x1912569c477149d 0x1642b34ad58b3a 0x2b6605881b495af 0x197256dc11108ad) (w 0x17fc1744add8bee 0x2b862ff82ec95bf 0x22571c43915b5 0xec06646898d12))) (q (q (w 0x2b9e12b834495cb 0xbb2574c9750ca9 0x13ec2374a899512 0x1c46389871095d7) (w 0x104a576c6170c71 0x132c22a4aef815e 0x2bce29e856295e3 0x194257ac03908ad)) (q (w 0x26c41b14af78c2e 0x170c5234af98c0e 0x197a57dc6610cbe 0x17b430a82fd0692) (w 0x157c4a78afa95fb 0x17dc2a7494f8b76 0xd5c32f4aff8c86 0x802580ca4704be)))))) (q (q (q (q (q (w 0x2422581c03b04ea 0x75c58149098822 0x8860ec82209607 0x18ba167c1db059d) (w 0x16342e7462f8b22 0xe961b983a48b9f 0xe1229fc3770a7d 0x764111438586e2)) (q (w 0xe9e1b983a68447 0x8022d7c58b0b5d 0x75c0ff420183ae 0x80e0eb820283ff) (w 0x2a32102c1d70409 0x11ec5714a8d8656 0x166e2c1859a95c7 0x84a10ac1d10429))) (q (q (w 0xdb421b421383a2 0xdf61b4837c886f 0x16e21ccc36b0731 0x16142db45b98b0a) (w 0x7ae0e781ea8b6f 0x28e21d1c1c50745 0xf2c4874a3984a6 0x1a5e1b88696921f)) (q (w 0x22055c0170155 0x19fc00446878d0e 0x2634280088cff 0x932018c6910061) (w 0x1b6412646858dae 0x93636e824c8d23 0xeea18dc7010635 0x1c9c1dd46d78e4a)))) (q (q (q (w 0x1b7639583ba8db3 0xeea380c72d0775 0x1cc41ed43bb8e5e 0xff639983fc87b7) (w 0x17d221bc735086d 0x1e2431045f58ee6 0x18863c186208e4b 0xf6a18dc7990635)) (q (w 0x1e3c2fa43db8f1e 0xc63b780308beb 0x1ad21fec76f07f9 0x1c4c36146b58eaa) (w 0x1a7e389869e8d87 0x1b5a342c7850d09 0x1e1431046d78f0a 0x1b1e3c386c68c43))) (q (q (w 0x1a4233fc7870cfd 0x1e1c36c46918f0e 0x1a8e3ba86a28db3 0x1b3a364c7750d91) (w 0x1da400446cf8eea 0x9363b4824c8013 0x1a9a36ec7690db9 0x1d243a246a78e92)) (q (w 0x1a1e3a486868e27 0x1b4a380c7490e01 0x1c1437446d38e0a 0xf161e2801c8dd3) (w 0x721bac3750039 0x203400e437186e2 0x1c9e447801c8e0b 0x721b3c3670039))))) (q (q (q (q (w 0xddc00e437386e6 0xefe1df801c86ef 0x721e5c3cb0039 0x221400e472b9072) (w 0x1cbe44b801c8e5b 0x72398c89b0039 0x219c00e473390fa 0x1d16444801c8e6b)) (q (w 0x723a4c7cf0039 0x214400e47559102 0x1dbe3d9801c8ed3 0xf3200ec7ef0039) (w 0x20441e6401b8036 0x4600883cc8ee7 0x1dca00bc0170799 0x77429f43cd904a))) (q (q (w 0x1dce0ed8a8c8a7f 0x1c9a382c1cd0e09 0x203c1b347279046 0xdde0ee837686cf) (w 0x1cb2395c8010e55 0x20b4397472d903a 0x1cc641887308e5f 0x1cd2399c8150e65)) (q (w 0x20843a247359012 0x1d263e287488e8b 0x1da23aac8190ea9 0x1ea43b74769900a) (w 0x763f2801c8edf 0x1a5a3bac3c1121d 0x2c05546978376 0x18ec2c9854e8157)))) (q (q (q (w 0x116c22b84a90bfa 0xb0c16086f28f07 0x5c00d88928de7 0xbf23c2c8d30022) (w 0xcfa3c3c7a10dfe 0x190c2f48627056a 0xd123c4c59d0c96 0xbb42a582c90b42)) (q (w 0x1e3e0fa8ae105e2 0x1e662cf84290bbd 0x1ea627a84ff002d 0xbaa3d9c27b0c8d) (w 0x17ec3158a89068a 0x7d416582ec8f9f 0x181c4d8835e8fcb 0x3fc087872a8fdf))) (q (q (w 0x20461c78858901b 0x119c21a83910d01 0x10741ed482388c6 0x165425b837b011a) (w 0xdee0f982ec811b 0x21b21edc5791189 0x108c296441d8af2 0xdc241cc4ff104b)) (q (w 0x116c49e8851887a 0x21f62bc885690cf 0x242a440c5791185 0x26c430348858b76) (w 0x223e26c864a9113 0x146a44bc9a905a5 0x187c4b8489b8952 0x243e28789fe9217))))))) (q (q (q (q (q (q (w 0x26a61788b030331 0x197a4d8c4df08e9 0x47c3404a8d8c46 0x2c1620a80c89607) (w 0x52a4dbc4e3136d 0x1aac0984b0781da 0xb2454841318012 0x141c21f84c69523)) (q (w 0x4f407144c78c4a 0xb2c585c4411613 0xbf2080c10102d6 0x2c3e08f8b0d858e) (w 0x1e12588c4e30a35 0x17cc17e4b138a0a 0x2c5e2878662962b 0x1a9258cc6270c8d))) (q (q (w 0x12b45884b1b8012 0x2c761f380a29623 0x2c7e1f280430709 0x2c86082811906cd) (w 0x1364591c11708a9 0x2c9e1f48646964b 0x1e12594c11908a9 0x1a1a595c50d0a0e)) (q (w 0x17b417d4b2d81ce 0x2cc610582fe965f 0x236c00880170e61 0x2c0e0918b029667) (w 0x244a504c0e51411 0x1d2c37f8913924e 0x18dc46a4b358eae 0xe1259bc5830b12)))) (q (q (q (w 0x66422c83e7007a 0x162431a4b39822e 0x2cf628684729677 0x1e1259fc61b0c71) (w 0x4fc4494b4189ae 0xa143284b43827a 0xa1432a4b458506 0x3940a54b478506)) (q (w 0xa045978b449693 0x1a143714b2f8506 0x2d3633389fe9697 0xc025a7c6671519) (w 0x2cea5a8c2830502 0x165c31d4b3b8b06 0x2c6e58d80f896a7 0x1b9a5aac6b70f01))) (q (q (w 0x143c47046e78d02 0x2d662dd85e696af 0x12ea5adc4170e51 0x1b74340874301ce) (w 0x17ec3234b5d8e52 0x16143274b5f85de 0x187c3294b618b12 0x16ec3304b63869a)) (q (w 0x2d9e21c845896cb 0x13a428e83f50c9d 0x2da62cb863687eb 0x2c6a5b5c34d06bd) (w 0x10c1b84b6d81a2 0x6c00b872c96df 0x99c31d4b718022 0x2dd62dd866296e7))))) (q (q (q (q (w 0x1dfa5bbc6b50289 0x16ec2b44b798e42 0x10e408b845896f7 0x2dbe0eb8b6e96fb) (w 0x19425bfc4e90ca5 0xf8c26e4b818c3e 0x17044ff4b8388ae 0x2e1e2d2896c970b)) (q (w 0x109c0644b898672 0xe6c2094b8b815e 0x143405784270b7a 0x251633389448827) (w 0x2e3638087650b35 0x1cb25c7c76d0b6d 0x164c2f44b918022 0x2e561e9898a9727))) (q (q (w 0x1b7a5cbc8e70291 0x2e225ccc2a1054a 0x5c3994b9b8cce 0x2e76452801b0022) (w 0x2e7e38389270ca5 0x198a1aac70306a9 0x15f446047038bee 0xd7a5d1c57f1743)) (q (w 0x2e7c1af4ba58e22 0x2d8e5b1898a973f 0x2e9e3be870b06bd 0xd8a5d4caa30295) (w 0x189c3244ae995d2 0x244e47c89129757 0x97a5d6c3630e0e 0x189c2b38563052a)))) (q (q (q (w 0x192c32385a50bee 0x2ec61a488f0975f 0x115422b83e30709 0x2ed600681051767) (w 0x109c26e81bb0189 0x2bb25dbc3c7015e 0x189c32249e793ce 0x2eee1f9851a9773)) (q (w 0x2a344ff82991601 0x16fc2b44b899712 0x281c2d28644977b 0x15f44364bbf84be) (w 0x2f0e00b8b6e9783 0xf8c5e2c0110709 0x28fa5e3c45508ae 0x8a41b14bc98cd6))) (q (q (w 0x15f446283510602 0x1df438586ad11f2 0x11e4237811d0292 0x15925e5cbc90872) (w 0x19ac2dd865b0bee 0x196c2fb8562979b 0x2f342dd814d179f 0xd6457d4bcd8cd6)) (q (w 0x2f4e19b8a7117a3 0xd7a519c4b51465 0x138c380493f927e 0x138c3944bd589d2) (w 0x2f2c5d14bd789d2 0x2cca5e5cbc100ee 0x15a2599c8db0036 0x2e425ecc5bd0736)))))) (q (q (q (q (q (w 0x2a725c8c8bf002e 0x11e422a4a9d924e 0x143c4624bdb8872 0x23125eec57d06a2) (w 0x230a5efc57d1792 0x394338814b12d2 0x10e423c8bc70c16 0x15f445f85070a1a)) (q (w 0x2e8c5ee84df17be 0x25a65e58bc100ee 0x22625d1c9610a35 0x7c1c24bcb8a1e) (w 0x2f7e332896c97bb 0x147a5f0c4090cc5 0x12d428d441f883e 0x76c0eb82e897c7))) (q (q (w 0x2f9e1c3847497cb 0x2fa60a588e70a39 0x2fae08b81190039 0x1c1c5f6c8f905f9) (w 0x2fc61af85ed17df 0x4141b94bf39466 0x2fae0828bea97eb 0x1ab4489c3511225)) (q (w 0x158c14a89ec97ef 0x1df45474bf98ace 0x2fee2c7853e951f 0x115a5d6c3511759) (w 0x2c9c5ef4bfd820a 0x300624d862e97ff 0x193a601c44106e9 0x193a602c51b1292)))) (q (q (q (w 0xd5c32e4c078c2e 0xadc1588a4704be 0x302e04d81989813 0x30362d184d51245) (w 0xac4607c0ad0191 0x170c1ac865c9823 0x45c53882ea9827 0x305e4b489a2982b)) (q (w 0x179a60cc0a90185 0x107443a4c099812 0x30764c4851a9837 0x97a60fc9890a3d) (w 0x157c610c2b5055e 0xe844494c238bc6 0x309611781f316f6 0x309e14986190c71))) (q (q (w 0x30a644888d10c9a 0x198c615c34906bd 0x30b621587850c52 0xd7c30a8349162d) (w 0x86c4494c2f9422 0x164c31d4885910a 0x1eec15c85e31863 0x232c2dd84150842)) (q (w 0x30ce47f85790ade 0x1c442dd8c29185d 0x15bc465851f0eae 0x3945b34c298af2) (w 0x1d41ef83dd0296 0x178c61687bb085e 0x16ec28a84df1862 0x1d5c35b87111196))))) (q (q (q (q (w 0x30bc618c3ef0a3e 0x1d5c3888a5b0b76 0x18ea61ac8cb0a3e 0x30d46148c378b2a) (w 0x15e42b788ff1866 0xfa41f28b669853 0x123407284130f0a 0xa4c2f187bb0296)) (q (w 0x106c21084170762 0x296c28f851b082a 0x30a438486af0e9a 0x234444888cb0b76) (w 0xc4c32685790ade 0x30a628a86790282 0x146c20d8417184d 0x1dfc47f895f0a3e))) (q (q (w 0x22f444186070ef2 0x193461488c1184f 0xe12614c5150cf2 0x30b42174c3587ca) (w 0x234c4148c2307ba 0x30e63148a7c985b 0x30ee61683e50f0a 0x16bc005827b0d2d)) (q (w 0xae42f183e5070a 0x20a420a84210f76 0x30fe1c383b2987b 0x2344448864d0525) (w 0x86c53886969883 0x1d411e87bb0432 0x1a5e469882900ca 0x5241d981230731)))) (q (q (q (w 0x296c0808c250d2e 0x1d3c38886b70e3a 0x1c64620851d0eae 0x23440a083130db2) (w 0xde43fc88cb1122 0x48c5ee8b6c8733 0x30b40a4814b07ca 0xecc39187110d6e)) (q (w 0x224441382d10d2e 0x30841bc85bb0ff2 0xfdc2af8101184a 0x234c414851509be) (w 0xfde1f785bb0ff2 0x1d5c388850f1875 0xe641f783f70a3a 0x45c2dd8455187a))) (q (q (w 0x1fe4465843916fa 0x145433c85790ade 0x12a40a08c1b0626 0x30a425584b1096a) (w 0xa7411980ca8733 0x29c42e180ad06b2 0x1ee415c81bb1672 0x22fc40e84150842)) (q (w 0xfde2dd8c228467 0x15cc1ee83e51176 0x147414983ef1722 0x143c0808c390466) (w 0x2df4303877f12be 0x22f444187f50872 0xe6440e88c1117e 0x12a425a84b10956))))))))) (q (q (q (q (q (q (q (q (w 0x145433c864d1852 0x262a119c1410626 0x18ec1a78b530b2a 0x186c38888ff06be) (w 0x28443ab874d0c32 0x2eec28f43998a36 0x1a5e303877f12be 0xbea38ccb4b0555)) (q (w 0xbfa5a5c34f041e 0x1a1c5818bbb8422 0x20fa5eec6df0db6 0x30864238c1b8af2) (w 0x15e46134c23982e 0xf941fb4c258c9a 0x104c5c84c2787ba 0x10841fb87b907ca))) (q (q (w 0x143c45f881d082a 0xfbc6138b909853 0x30e4614851d0526 0x22ec4af850f0202) (w 0x2df430385730efe 0x22fc45e88830872 0x12c42558579103a 0x2e463268c250952)) (q (w 0x309606580330191 0x2216476888505d5 0x1e1453883eb181d 0x6ec209848d110a) (w 0xae414985e30202 0x52c3dd851b01ca 0x108420b86af0e9a 0x1054619841b0762)))) (q (q (q (w 0x234c46888290c9a 0x15bc46585bb1122 0x1654618829287d7 0x18ec61782af0c32) (w 0x20a43268a710c72 0x16ec44888d311a2 0x23fc3ab87111196 0x2dea246c51f0e9a)) (q (w 0x23b4449821b0742 0x232c1f58101091a 0x16ba1f5c8c10ade 0x12361f2838511d6) (w 0x1e1410c839b16f5 0x30e444283dd14e2 0x20a4287810107ee 0x12342b788cb11a6))) (q (q (w 0x12a421c811716fa 0xfae5c888c107d6 0x2e521fbc2a706c9 0x147c5b982830c32) (w 0xd7c59f86390c76 0x1c4447f895f06ca 0x181c3c087790efe 0x22f440d88830d2e)) (q (w 0x15e43fa448d8af2 0x123624684b50d2f 0xaf407287cf0c05 0x1e2c361877102fa) (w 0x124424986390f2a 0x232c29d82930c32 0x2244468864d17f6 0x12463fc84b51182))))) (q (q (q (q (w 0x3941a487cf0cc5 0x1c24357814b06be 0x12442dd8c330762 0x105c43a839909be) (w 0x224446888270836 0x12343fc84b51182 0x19e41198c2307d6 0x2c0c43a43998a2a)) (q (w 0x1d40a5814901da 0x1a4436d86e50556 0xd7c59f8b530506 0x1c4435b88ff06ca) (w 0x234441387570e9a 0x10e41cc44919122 0x1fe425a84910a3e 0xfac60b848d1182))) (q (q (w 0x145433c82331846 0xe66282846c8467 0x15921f5c7790c0d 0x19342b1818d831a) (w 0x1964194862e891b 0x19664af877e8923 0x28a442c4210a39 0xce06480cb0066)) (q (w 0x6c40d782970171 0x2e62fa879a8147 0x23ae09981370e55 0x116a5a9c6750c85) (w 0x16743214b918996 0x2b5e02b8ad6972b 0x118a607c5eb08c5 0x256a4a3c51b128e)))) (q (q (q (w 0x196428e4c23871e 0x185c507879a8cb3 0x30a625a88ef184f 0xe92616c5eb1421) (w 0x30be238846f080e 0x15cc4204c318882 0x57c02a81649867 0x28442f589469873)) (q (w 0x30f6570854c9877 0x1162480c9010c75 0x7ec2a54c418876 0x5342b24c438b42) (w 0x14f42a54c458ac6 0x3126335860c988f 0x41e083807f02b5 0x11c2625c53d0a91))) (q (q (w 0x4143954c4d8872 0x287c28d4c4f8232 0x314629e8c44943f 0x208c09081250d11) (w 0x265a629c7290776 0x132c3254c5588ee 0x3166219894698af 0xd9262dc4ab09c2)) (q (w 0x24ec3284c5d96e6 0x74c17d4c5f8c2e 0x49c2324c6183a2 0x319603a87b098c7) (w 0xdac20a842d0766 0x31940a44c6786d2 0x31a6568860698cb 0x31ae1b6836b18c6)))))) (q (q (q (q (q (w 0x181c636c8f90eed 0xafc638c2fd18df 0x31d629e860298e7 0x226263bc2bf05a9) (w 0x2ddc3784c7986a2 0x31ee29e888696ef 0x31f6229804108a9 0xd9a63fc16f0fd9)) (q (w 0x128423780db18fa 0x320623c84a3093a 0xbc417582cb16dd 0x343f283849907) (w 0x31fe0778c7e990b 0x512643c0ef0289 0x1d0435b812718fe 0x32261b5836d18c6))) (q (q (w 0x20da641cc8308b1 0xc1c645c14900ee 0x292c103823e991b 0x32145b782ed057a) (w 0x5240328077106e 0x1d0435b8c8d1642 0x49c1b5836d18c6 0x32244278b2108b2)) (q (w 0x21ec24e84a30782 0x322606b8366990b 0x323e27383511229 0x318c09386651132) (w 0x2262648c36b06da 0x31f46444c938cd6 0x1274251848708aa 0x21946408c850f9a)))) (q (q (q (w 0x32162d88c509903 0x318a64ac6711129 0x198264bc36d06d6 0x43c6444c998b86) (w 0x326e47b89d89913 0x1dc464ec7770c0d 0x24f6242893c993f 0x46a650c5791105)) (q (w 0x115422980d70082 0x21ea651c49d0946 0x31ac43d4ca598c6 0x328a654c477194f) (w 0x31dc4274ca382de 0x98c12687249957 0xd941a783510696 0x222c405835f05a6))) (q (q (w 0xafc34a87110772 0x199c63c835e995b 0x16746504c798c86 0x32bc4448c78995f) (w 0x225424e84a51963 0x22644a78886894b 0x1c441af83510ada 0x223440786070f02)) (q (w 0x9ec659c59d1106 0x322422a4cb58c86 0x32e624e84a3196f 0x219265dc42d0a65) (w 0x12966408891094a 0xd4465ec77113c1 0x14b433788990c2e 0x32fe15f836f06da))))) (q (q (q (q (w 0x1f346548b291945 0x2244432849d0946 0x128e0b983671902 0x128e25184851971) (w 0xd3c048c0bb0121 0x2cfc62e835f06ca 0x1fb425a851f02fe 0x1b0c47f895f02de)) (q (w 0x1e043bc877f0e22 0x1294251887f0c0e 0x222c4058c811122 0x59c43283b50006) (w 0x317404883648177 0x202c25a851f02fe 0x2461da80031116 0x16e42ae8b75110d))) (q (q (w 0x22641b783b706d6 0x1ec21dac6e10eda 0x984153825f015a 0xd941da888d101e) (w 0x1fb40b681b9036a 0x137c2fa86150122 0x118408e82f505ee 0x23dc3ad895f08ca)) (q (w 0x1dfc38886c311fe 0x181c3c087790eee 0x222c405836d06d6 0xd3c1a4816706de) (w 0x2872251c34b06a2 0x22344078093015a 0x16e63338660894b 0x1192252c4a51211)))) (q (q (q (w 0x6d43b6c11d18d2 0x13641b385b9094a 0xdb41b581b902d6 0xd4444c8c890692) (w 0xdb41b5876c894b 0x3dc045817a8b73 0x188439286a1049a 0x119417a85f5195a)) (q (w 0x1de43bb86c311ee 0xdb41b586070f02 0x1c001888b1016 0xd3c0b383b906de) (w 0xed2001c34b06a2 0x1e445880b054e 0x203c3338c99177d 0xa045c623111a))) (q (q (w 0x225425287ed0282 0x135465840038946 0x191a07bc88d0036 0x4419084d50cce) (w 0x2bc07b836702ee 0xc3d881bf036a 0x22643118349111a 0x225425285b906a2)) (q (w 0x31a423040038946 0xdb41b5800309be 0x3de3118cb08007 0xed618281f505e1) (w 0x2762251c5bb0cb5 0x12961b6836b18d2 0x219405d80030fdd 0x16e62bf88368007))))))) (q (q (q (q (q (q (w 0x2f12310c7810c0d 0x11ec49247258706 0xd4444c876d8872 0x28b2484c87b0fde) (w 0xdbc1b682bf0ee2 0x21fc0018908924b 0x10e465b400390ca 0x2de4303490988fe)) (q (w 0xdb41b58464943b 0x116c01c815c945b 0x28b408e84851912 0xc484887b0382) (w 0x38424284549213 0xc484836701ae 0x13fc330490998d2 0xd9a634c5c116f3))) (q (q (w 0x108c640c01b0022 0x32c644683df1947 0x225265bc66f1379 0xd4425484cb13ce) (w 0x12146588cb71132 0x219405d80031212 0x242620281b48007 0xd9a4f3c4291945)) (q (w 0xbc417581fd0596 0x32c62a384589947 0x32e62e085110cc1 0xd9a660c4d90c91) (w 0xb52661c0d7022a 0x331615f80ef1326 0xd9a663c7ed0f9a 0x2bac22b80db0706)))) (q (q (q (w 0x24421c887f1952 0xd3c1a8834b1132 0x1b0c47f895f06be 0x1e043bc877f0e22) (w 0x331c4278b210c0e 0x31ac43d81670fda 0x17fc55b40918f9a 0xe0c5b3818905de)) (q (w 0x15cc63d4aeb83fa 0x5ac575836698f7 0x2443e68c6b10f6 0x35c089836695d7) (w 0x1542575c09115d6 0x2d9c254863b0b26 0xd9c169838303be 0x1de40b5869511fe))) (q (q (w 0xafc66186070f02 0x21ec0488aeb109e 0xc65087cd18d6 0x22a048c89510ca) (w 0x22344078bbf06b2 0x2f2c0454aeb8c46 0xd7c1a483511132 0x181c43d87810e22)) (q (w 0x22e3e6886518d6 0x331e048800302e2 0x1e043bc8cad0be9 0xafc1b7836d0c0e) (w 0x18c44328cc7109e 0x7cc18945f58122 0x1fba663c2eb05de 0x2c846634cc986a2))))) (q (q (q (q (w 0x331c662884e998f 0x5e40bb832b0642 0xd9c3e686050176 0xe43280030bea) (w 0x332426c80f71131 0x219404880030fda 0x191c6098a1a8007 0x1994446880f09b2)) (q (w 0x144400840918c46 0x95c1908b0117fe 0x2234407817704a2 0x24407bc6230cca) (w 0x139c48a409186ce 0xdb41b5812713b2 0x1ab415f8bec8beb 0x3945908145109e))) (q (q (w 0xe6c29f838308ae 0x1434237846d023a 0x13540bb8011065a 0x11e421c8c7d09b2) (w 0xd9c44685f510f6 0x246048889906a2 0x2e4428083e10e49 0x6f466185310a6e)) (q (w 0x191c321832102ee 0x120c2658c7d0bf2 0x14fe1b3888d0ce6 0xc2c2fac57d106d) (w 0x220c0dc872582ca 0x136422d83830072 0x5825f6c487021e 0x15f408e88370616)))) (q (q (q (w 0xd7c38388f905fa 0x220c177884f057e 0x43c1c1803916de 0x21ea662c48706ce) (w 0x116c21c84a9154a 0x22641a88cc508ae 0x2fb40bb80f70642 0x2443e6810f090e)) (q (w 0xdb41b5853f10fe 0x188c609409186ce 0x2ec048886481ef 0x2702048c0031122) (w 0x1d44f2453f8ce6 0x2c124e0c36906d6 0x1d441b1851f053e 0x2c16391871f0e22))) (q (q (w 0x105406482b1177d 0x20da5f6c88d101e 0x2fb41d98077135a 0x27043d880af160a) (w 0x2c161a8836906d6 0x2c1444c851115d5 0x2c16184860c95d7 0x445758bed8f9a)) (q (w 0x12a426d81870306 0x14fc43f888d1336 0x23b44b4883689b7 0x25a643d81131946) (w 0x14340cc819b08dd 0x16a42a68011007a 0x18241838837182e 0x324443d896905ba)))))) (q (q (q (q (q (w 0x21fc08985ff111a 0x180419584db0a7e 0x17ec19d84d90c92 0x328c47689a88337) (w 0x66c3e683090372 0x5dc19d811309b2 0x219404887730656 0xd9c00188910176)) (q (w 0x11bc20384708123 0xcae23c846e8337 0x6c06d80e10a1a 0x19c432344db911a) (w 0x136e26d84d50a7f 0x21fc5ef8aa51131 0xdac25484cf07d2 0xbaa3b9c53f06da))) (q (q (w 0x144432f49698612 0xd241a888990cca 0x2a944a888989353 0x2bae254836d06d6) (w 0x1afe16a86bf02f9 0x14fc57584cb10fd 0x25a464687cc8a7f 0xbf415f884f05d6)) (q (w 0x1f32575c6b70dfe 0x2bac0938bdf890e 0x318c5ef4aeb8e82 0x26a41b6836b15d6) (w 0x37c3b9801b0a7e 0x136c43d888d01ae 0x136e2418af081bf 0x1e8229fc0d701c2)))) (q (q (q (w 0x137c5cf4773974a 0x26a61a8887b0656 0x26a427389fb0ca5 0xdac1a8853f10fe) (w 0x226406d80e106da 0x26a623e84948a7f 0x14fa4fdc4d517b5 0x37e06f86150c46)) (q (w 0x14fe0df808502b5 0x2a961b6836b1549 0x2a92575c6651519 0x2bc422a887f0952) (w 0x2a9607080d7090e 0x2a9444c86651449 0x101c4fd801a954b 0x12044fdc46f08e2))) (q (q (w 0x35c4468aa510f6 0x27ea552c0db01c2 0x36c07080d7111a 0x3dc44c40db88f2) (w 0x27ee648835f06a2 0x3bc4fd8a07109d 0x203c38886b7028a 0x318c3a08127111a)) (q (w 0xdac3f684db10fe 0x36c43d816b06da 0x2a943e680e101ae 0x2ec432809101be) (w 0x1afa048c0031122 0x115a06dc2bf01de 0x11e45c140df87c6 0x115226dc43917b6))))) (q (q (q (q (w 0x296c12040df81be 0x1946468077106e 0x2e0c22a49fb8292 0x1c4410389fa94b7) (w 0x318c3a081270d6e 0x136c43d836b06da 0x59c06d884f1642 0x1fb443f8895096a)) (q (w 0x27ec4e88a4a93f7 0x318c39c88ff024e 0x136c43d836b06da 0x12d406d884f1642) (w 0x59c44a87ed10fe 0x1fc4f287b081b7 0x136e1b4836b00ca 0x197c0d4819f02b9))) (q (q (w 0x185c44c84db0cd6 0xc9c4b4884f124a 0x3841ba81770642 0x121c52d85f90c02) (w 0x12d406d87cd1912 0x21fc44a880f0fda 0x6a40d3865e81b7 0x249430b88990cd6)) (q (w 0x5940ae8309109e 0x24444a84db0372 0x224424383671986 0x38643285f90006) (w 0xe0c01c87251105 0x384254845b09b7 0x121c1b38cc30372 0x136a070c0031122)))) (q (q (q (w 0x38422a84570306 0x330c0018891090e 0x27d444c40e186ce 0xb4c34a879515da) (w 0x105415c80cc89b7 0x1c964e087b10a3e 0xd9459f834f0e31 0x1d3438888ff06be)) (q (w 0x136c0f387250eae 0xb4415f830d044a 0x2704432888b1016 0xc1c2fa49698f9a) (w 0x60c0c38969109e 0x12a41c188830072 0x115c070889508aa 0x2ec04880db1986))) (q (q (w 0xd9c001889110ca 0xa7c12145f590fe 0x1c943ab871106ca 0xafc26d81e5106e) (w 0x220c2fa82f1109e 0x60c1c1803916de 0x115c2548189030e 0x22541b38cc308aa)) (q (w 0x24406d80e10f9a 0x219405d80031122 0xa7c11e418390fe 0xb4c1b2820703be) (w 0x213c0c3c2bf153e 0x1dc3088837191a 0x52403286950e22 0xdb463187410d6e)))))))) (q (q (q (q (q (q (q (w 0x10e443d812706d6 0x36c07087cd0306 0x2ec00188910122 0x61a0c1c87f10ca) (w 0x52403286950e22 0xdb463187410d6e 0x29c20c3c12706d6 0x23b411f8243051a)) (q (w 0x22344078c8d03e6 0x6240c3884e8313 0x5240328077106e 0x49c63187410d6e) (w 0x1f340c1847910f6 0xdb41b5836701c2 0x224404880db10fe 0x5ac43280bb0006))) (q (q (w 0x224405d886501b6 0xd7a06dc0910006 0xad451e40e197de 0x62615483628307) (w 0x15dc41b830b1891 0x17d644689e689b7 0x1c9639f879f13e5 0x249425485f5197d)) (q (w 0x185c2448309109e 0x25a6336860a91db 0x2e44f949c19132 0x140c44c80b98c2e) (w 0xafc1b7836d09be 0x274447689c093a3 0x23b62448309109e 0x23b44e8c4890c21)))) (q (q (q (w 0x2244048889501b6 0x23b643280bb0006 0x19dc29684a90645 0x279e1a8865093cb) (w 0xdb41b5847d1949 0x137c33b87250c16 0x120c2fa89e48e4b 0x132422d47258e4a)) (q (w 0x244392889493cb 0x36c47687cd0176 0x2704001889110ca 0x120c001889101b6) (w 0xe001889101b6 0x11ba048c66d138d 0x11c205dc46d00be 0xe7423940db8352))) (q (q (w 0x28ac427466d827e 0x10e423c80ba8e4b 0xafc05c8bca91db 0x2e626f836f06da) (w 0x2e442783071485 0x27061858a428173 0x23b42bb80b9106d 0x27ee23c89ea8173)) (q (w 0xc43280b9112a 0x97c21c832c8173 0x28ac427854b03f6 0x174432887a10dfe) (w 0xd4430b8c510b62 0x19ac33b889910fe 0x28fc29e888d101e 0x86c41b857d1106))))) (q (q (q (q (w 0x27ec44a8207043a 0x2e0e09f8474954b 0x11f45efc6770c15 0x11e406d88ec9913) (w 0xe8455285670bfa 0xc43280b9110e 0x36e02e84708173 0x3252552c5ad03fd)) (q (w 0x139c39f879f13e6 0x32461b6836b13b2 0x324464ac67710fd 0x21944fa860b1132) (w 0xbf2651c0b910f6 0x32fe15f8ca586a2 0x1bfc35b8c8d109e 0x276409387410c1a))) (q (q (w 0x120c243887f0f9a 0x330e43d836d06d6 0x1d0435b81271919 0x18341b5836d18c6) (w 0x31425f6cbed10f6 0x20dc2be88830b76 0x122443f860d0616 0x19742fb848c998b)) (q (w 0x33361a48ccb8b76 0x318c3a086ff05fa 0xafc66287cd024e 0x330c44c8bed109e) (w 0x2fb643d836d06d6 0x21ec648cc911925 0x219405c8bed1927 0x328c5f68c951946)))) (q (q (q (w 0x21fa5f6c8650172 0xb8c2a54c958906 0x330e280852c9947 0x33162ce85a30709) (w 0x12842008429002d 0x6d2667c5310a6e 0x522668c1c1026e 0x70c6324cd380ea)) (q (w 0x1d0435b895d18cb 0x14041b6836b18c6 0xc9c66887cd024e 0x5c0bb85010166) (w 0x223424e84c9099a 0x21fc33b8c950026 0x1adc6328cce92bb 0xdac0938c630e82))) (q (q (w 0x333a632c36d111a 0x223463287cd0382 0x325443f867712ba 0x219405c800310f6) (w 0x1a4e106869292bb 0xd1e64b83470f99 0xc2c3e681270291 0x16c42ae82070482)) (q (w 0x1ec415c807b0bce 0xdac20a83b10842 0x1d743a086b706de 0x1f32632c3470e7a) (w 0xc1c185884f030e 0x16c42ae82070482 0x61e1b7836b0bce 0x1f3426d89a71131)))))) (q (q (q (q (q (w 0x269e15c87b100ea 0x226410381f50e49 0xc2c26d82410486 0x261a26dc56f1106) (w 0x51463f884f191a 0x1ec42158427002e 0x136c3e6812700ea 0xecc03289a7030e)) (q (w 0x1d2c2b7888318ca 0x1bfc35b871f0eba 0xd1c3a0873d11ee 0x22341b58577106e) (w 0x2e443d800306d2 0x25745f6888710ca 0x77c0728782830f 0x61a1a3c2d305aa))) (q (q (w 0x2e443d895d1922 0x86c56340b990ca 0x20dc44388830b76 0x61e2bf85730af2) (w 0x61e0c384a51131 0xda605c88910006 0x5fc278826512a5 0x225425a8365183a)) (q (w 0x2a40da8a590cce 0xd3c44c8bcb027e 0xedc1a4834b06a2 0x21ec1dc888b1016) (w 0x52403a835f0f62 0x59c38886b70d86 0x224443283690006 0x224431087cd0172)))) (q (q (q (w 0x17b463843b78172 0x12961ce84748773 0x11d41d08573110d 0xedc08e84db8872) (w 0x2e4448836910f6 0x33245e543b78006 0x219405c8891076e 0x26721dbc36910f6)) (q (w 0x10e423d84f18216 0x226466488908c43 0xdb415f8c9e8e4b 0x1db4392473d86de) (w 0xda443d83b70e4b 0x1c921b4c8650172 0x21ea1dbc8650172 0x224400183b7030e))) (q (q (w 0x136c43d41878172 0x27cc5e543b798d6 0x249c1db84db89be 0x181c43d8777027e) (w 0x1f34001889518d6 0x219405c8891030e 0x188c6648898876f 0xf9400b47259122)) (q (w 0x190c0c2850d16ce 0x128444684d90c8e 0x5c26a8646830b 0x6140bb850d0642) (w 0x616009888d0942 0x1ec15c84270155 0x6d40e5857f106e 0x4fc12883270166))))) (q (q (q (q (w 0x12741f48177002e 0x4c44686470c8a 0x127465a40ab8a2a 0x4c055832102ee) (w 0x61c1db8725030a 0x2e4448886506d2 0xcf465940ab8006 0x2ac26c86470c86)) (q (w 0xda40018725030a 0xedc43280b91122 0x22440c387cd194e 0x2932055c8650172) (w 0x221c0c2c3a10436 0x61e2bc88830ae6 0x31ac43d857f106e 0x181c5688a2c8397))) (q (q (w 0xda608e813b10f6 0x57407281111955 0xede30387810d2a 0xda41db807d0b71) (w 0x72c3e681c106d3 0x22440e587cd090a 0x21fc43280030172 0x28b443d40038156)) (q (w 0x2e665488648157 0x2e605c84850f99 0x10e435b8b4908a9 0x31ac303887b0f02) (w 0x1f340e187b100ea 0x72e43280b90382 0xede30b893b12e1 0x19d433788951132)))) (q (q (q (w 0x1276297853709be 0x181a250c0170be9 0x287463345f58efe 0x13dc2504645893a) (w 0x14dc29884290846 0x4144334725911a 0x15241b481fd16de 0x203c24e85db0a96)) (q (w 0x72c32287cd0e4a 0x72e63d80b910ca 0x11521b4c4fb0a59 0x72c65045db887a) (w 0x2e4a322c4cb0397 0x23fc1b2863b053e 0x181c3c087790e22 0x14a42548645112a))) (q (q (w 0x3202294c1cb0a56 0x22241b2452b802e 0x1c962ce8bb88c8b 0x1286211888d0941) (w 0x185c507478387be 0x181c44a88990ef2 0x222625486750cde 0x132c43d84db1129)) (q (w 0x1ddc47b892708c2 0x24ee26f836d06d6 0x181a4a9c5bb0bbd 0x1e0c44485351276) (w 0x72c05c8865097a 0x223429541cb8a52 0x14ae14785e48a53 0x15322f2c11d02b9))))))) (q (q (q (q (q (q (w 0x4e405548898a7a 0x134424e40ab823a 0x118443d493b8852 0x23dc26f84f312bb) (w 0x181c30a8777094e 0xc1b6836b0e7a 0x133424e84a10876 0x72c42781bd1276)) (q (w 0x129a24ec8650172 0x1982250c4f50c52 0x257249dc4010806 0xdb41b584df09fa) (w 0x101406080a292bb 0x2ac0d7815d00a6 0x1f340e0895d0a5e 0xc16a80e501de))) (q (q (w 0x12743f682bf0172 0x1ddc47b87810d2a 0x21940e5884f0c0e 0x1e0c337853480a7) (w 0x3bc27f87cd0382 0x14a430b82d51132 0x132c25e84c9112a 0x181c3c0869500a6)) (q (w 0x2e424e87ed0e7a 0x72c4278865057e 0x28e30b892480a7 0xf8422985f90c85) (w 0x19dc44840ab87ba 0x14c448860b00a6 0x3060938cbe8173 0xc2c3e681271949)))) (q (q (q (w 0x28e05188988397 0x2e2202c43f0175 0x14e02988910906 0x28a05cc94b0ca9) (w 0x42c5ed40a38cd6 0x28c25484b50fda 0x21fc4328941109e 0x324c338889500a6)) (q (w 0x182c029887f10ca 0x113c17640a3890e 0x21fc648860c893b 0x3323c1c86500a6) (w 0x14a4492c42b0136 0x63c57d85110a12 0x1ec452c82b9047a 0x3bc03280750fda))) (q (q (w 0x22640a2814901ca 0x81c1a487830396 0x213c15f8a9f05fa 0xdb4407836b135a) (w 0x1bfc0938c910006 0x1f3464b87410d6e 0x2194029887f0146 0x49c3a086b71916)) (q (w 0x28c3e68865192e 0x63c51f887a831f 0x14a61868a428397 0x15dc3288c85110d) (w 0x225430b83510f42 0x305c33588990ce2 0x63c029887f0396 0x2e9443280a30f9a))))) (q (q (q (q (w 0x72c335889906a2 0xafc65e40a390ca 0x226442783510c2e 0x19c43358307112a) (w 0xdbc1b68a3f1486 0x20dc0c7887b10ca 0x100c2f040a38146 0x99c38c418f8bd2)) (q (w 0x1d45a788950c6e 0xd440a488991796 0xd941a4834f05ea 0x1c4435b88ff06be) (w 0xb1430387810ef2 0x15fc445880b0bda 0x72e051889110ca 0x8cc2e883830aa1))) (q (q (w 0xd7c1a4865f0cc6 0x185430b87111132 0x136c30387710f02 0x11741b7836d0c62) (w 0x15fc41b81f3124e 0x2244432805310fe 0x199c07b42f58146 0x2254199808a81ef)) (q (w 0x72c0a08cc705ea 0x2242045c0a31122 0x1c623c1c0a30c0e 0xd7a38cc88b1016) (w 0x1fb643287b186a2 0x1fb444c86671711 0x31e4254851b09be 0x21fc446880f195e)))) (q (q (q (w 0x28c448886500a6 0xbd444a40538bf6 0x1dfc388895f00a6 0x72c04587830f02) (w 0x14e0518891193a 0x14c1b382cb1611 0xe21c80031642 0xc05181871121)) (q (w 0x329c05188910b72 0xe051889110ca 0x14e43286311959 0x8ec38c8207000d) (w 0xd3c14f81df04c6 0xd7c1b282d30692 0x225430b861b09b6 0x18540a0831100a6))) (q (q (w 0x1c44635887b0e7a 0x1ddc493875b0d2a 0x213c15f86070f02 0x219405188910006) (w 0x28c44885b9044a 0x1e2e285e08007 0x1e043188cad0e79 0x219405188910c0e)) (q (w 0x28c2bc889080a7 0x7d4029884e8117 0x20dc443853d0a96 0x220c2ce857f0ae6) (w 0x14e05188910116 0x221c1af82f70ab9 0xdac33185b10b76 0x61e26f886506de)))))) (q (q (q (w 0x72e03e808306cd 0x8fa17ac3a508d9 0x1f940e544db8436 0x1e0e18281f50486) (w 0xb2411f897306cd 0xbb413781cb156e 0xed43c187e515c2 0x444045888303ea)) (q (w 0x1f34446880f060a 0x28c44885b90006 0x11845e5887a8007 0xbfc1a481870cc6) (w 0x16ec2b282071432 0x1c4437f88f70eb6 0x1e043bb853d1132 0x221c44186150c2e))) (w 0x15cc2bc873d0c0e 0x213c15f836d06d6 0x224444a88650006 0x38146))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2064451),(3,1153051260871901359),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(24,128450877253388956818538501),(25,515044718053547161499015979150),(41,2072643),(70,15385147562957692182545),(72,17114800353),(85,9445872497405791445197),(92,4685968444013859700798),(93,999917878962176135),(96,11437553330685045284889),(99,1153061708313116883),(109,7969961829224420794503),(111,118761350340756),(112,34088551858198),(123,17114833071),(128,118209647976595),(131,55616491367525793297211525),(150,14462490561363849658374),(152,212945636025510543657585917956),(166,1121523314164293729),(169,12950091770787864870978),(193,1153052360249286825),(194,1040457422433755271),(196,175926021529617),(198,9187550532427432124542),(199,140753327743152),(205,972895731106570390),(245,10773348923201055662084),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(265,10847144907794660253702),(266,10847144912193109417990),(271,1031448573240713380),(272,126455515512999),(273,126455515504774),(281,42706561145897718828163458685402267673),(294,14794766160564486242338),(312,140753461969069),(329,311992929939422362203222278210),(359,102266662445202),(365,26389956968456),(378,69521425955105635693084806),(380,1927609366165757972),(385,215426352397781691466688806934),(396,155039394127890),(397,15237560078127449128986),(401,69827377725495),(405,1121518367436062870),(406,124258908332187),(417,138551150149788),(419,940927525594581006408802017330),(426,14757962747159199006766),(432,436900846270660656),(435,80273342496835),(436,77380661308244735987212496),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,6789217068525546537093),(446,1459221259950268420),(450,125358017388676),(460,9408825884671951388870),(465,7674552683927042113669),(466,126457663250566),(467,126458200121478),(475,572025880273731639),(476,554009278781251606),(477,15053020595190753755202),(479,923326993851793540),(481,154484940881940),(482,932334193106534532),(485,986377388634980484),(486,119860593524899),(493,139653278580857),(501,3407993),(506,14094897809210108289103),(507,21475205137),(510,128452427041132916653998094),(514,999919528296767623),(521,127008023109777),(526,15301812278),(527,1585320401323008017),(539,1801489334743490578),(565,1135011022027194523),(582,1148554810150936802),(584,1157563659545428159),(586,1013428677844287638),(590,8006774238283755307172),(592,9408852908469007302810),(593,1153061709118496990),(594,8191322758109539254407),(611,139102919516317),(621,8523224517304988532871),(632,1139529467074683033),(649,9371954918370892693659),(660,1121514516796211352),(661,9445804952206936891567),(671,6789163011584847675537),(687,140203706269883),(688,125909249663140),(717,1639370194458083372),(727,1135037413527748780),(731,1648378493358686254),(743,1144045712428351662),(749,120960775782547),(754,7969714099905478328343),(762,3506297),(784,139102650605721),(791,1144052860663316666),(798,77682818980673498643841172),(802,991280),(811,53332488618032),(812,207264452165712),(822,999917878962151559),(829,14351864145614343290884),(830,2810165),(831,14499438098204019703812),(832,14647012050793696116740),(833,3579091739243838603272),(834,14352044302795457003554),(835,14942159955973048942596),(836,15089733908562725355524),(837,7748447747163028619411),(838,238718269719232532),(839,1261037034399662085),(840,14499618255385133416482),(841,38387195238940657773371433),(842,3547445),(843,125354795540508),(844,1017933926403367090),(847,3547409),(849,3252501),(851,3318037),(852,14462634676551925514246),(856,3579091736498750930966),(858,3514649),(859,3547417),(862,2629917),(863,3394439627832545198100),(864,3514653),(865,3547421),(867,3219749),(868,3252517),(871,3252519),(873,3350823),(874,3547433),(875,14352044320389790793794),(876,14499618272979467206722),(877,14610298719827390726178),(878,14794766178158820032578),(879,14905446625006743552034),(880,15089914065743839068194),(883,11252811141231138619396),(884,3350833),(886,7674624745369370738828),(887,169882936098908),(889,2150098842092411620113824656441348),(890,1031445275443626117),(892,3137847),(895,3547447),(896,14942340130748496445506),(897,1148548762098712766),(898,80273342496803),(904,3547457),(905,3318109),(908,20251647521559262446026768),(910,3449161),(911,3481929),(912,3514697),(914,1153060608197230779),(915,80273342496875),(916,14610298737421724516418),(917,756685010740740136),(918,1026900988382969956),(919,1134987379439861884),(920,1143994578694602878),(921,963850593599782998),(922,80273342496822),(923,176478126571537),(925,34088551882790),(927,3514711),(930,1035908187637710950),(931,21475172369),(932,684627416702812184),(937,1540298698834763846),(938,1008886589873487968),(940,3416421),(941,3383655),(942,3481959),(948,810728206269186100),(950,17114521753),(951,657604719426961424),(952,1860053722890649650),(953,3137598),(954,1153060607593504984),(957,3121529),(958,3449113),(962,1117012568181407864),(963,1724912745834758166),(964,633901773121805018081938186396),(966,1878069770264682516),(967,76170776073269245562290324),(971,3137845),(972,1153052361860325581),(980,9408893443614701092999),(984,21475876919),(985,9445872513899875238061),(999,77078319289950433189265556),(1010,8449437547607555735699),(1015,991294),(1030,756688860038086696),(1032,1035926876180766772),(1041,983027757818548724375484547076),(1042,9445746397716005191887),(1052,9445881507354093748431),(1064,950367834143244420),(1075,544758905958277532876113232004),(1086,125356406153268),(1088,138553766936697),(1090,193520556818449),(1092,127008962543780),(1095,1153060608666992797),(1097,1116972980930379896),(1099,29140413972516),(1101,193528878342238),(1137,1540287703718486098),(1138,12618036870511105556559),(1139,2892057),(1140,125356405588009),(1141,756688860172288040),(1142,136904097587335),(1143,1720444885033271358),(1144,1720444882952806462),(1145,1265563178176659478),(1146,3468379737509561810952),(1147,3383639),(1148,3383607),(1149,2287643984011888607240),(1150,2287643992258225815572),(1151,3416445),(1152,563009333559525456),(1153,1589839396126687324),(1154,4612235513113774637133),(1155,7564052382712138514580),(1156,8191295734861366821014),(1157,1720444882952609847),(1158,1261055728110739476),(1159,1153061709319880919),(1160,1265563178176757782),(1161,1860056471401062422),(1162,12655038443398636167190),(1163,1013432525396541492),(1164,1540282755446104086),(1165,62870636653085369849487502),(1166,138003475005588),(1167,9445872506202152960148),(1168,1396149973036736534),(1169,1153061709319864540),(1170,7563957791726800871560),(1171,3383679),(1172,3137917),(1173,53332488298513),(1174,1387137825643929625),(1175,1387154318519672857),(1176,1067452076055625780),(1177,136903694655657),(1178,8302007711854148894856),(1179,3416349),(1180,2892061),(1181,1153061706366836926),(1182,1013430876531761305),(1183,68727664902206),(1184,136903694655641),(1185,977373488384573480),(1186,140204712886460),(1187,3579091739247999860758),(1188,3137889),(1189,210562987049040),(1190,833250051756556328),(1191,77380661348783180349800610),(1192,140204713124056),(1193,1153061708178972880),(1194,170977615298580),(1195,139103590695108),(1196,3448953),(1197,3579091739247999860806),(1199,3514721),(1200,2892097),(1201,176478126587984),(1202,2629941),(1203,1720444884026638419),(1204,140204444491992),(1205,2892085),(1206,1153061709319864508),(1207,6863004042621361627236),(1208,1720444884831944759),(1210,3137857),(1211,1148557008301686972),(1212,2547774),(1213,1143993478645817425),(1214,84122639171612),(1215,8191061518541202309262),(1216,1387138925356941332),(1217,756688860037414952),(1218,1153060608197492924),(1220,2891897),(1221,2150158270771006118241827568320546),(1222,103366442524819),(1223,120960373522453),(1224,9445881522747860189359),(1225,2531449),(1226,544965795038658580),(1227,120960776331412),(1228,115465033918152339079348286),(1229,9445872513898734067869),(1230,1139529467074683028),(1231,207266331443292),(1232,3416373),(1233,125358687567913),(1234,9371909852130196578344),(1236,1121520016703504534),(1237,140204713124024),(1238,140754199945385),(1239,101166412488840),(1240,968389381894357087),(1241,68010047053911997807755400),(1242,1013428677844189334),(1243,1720444883154198590),(1244,1153060608801546448),(1245,77380587521269540660576461),(1246,9445881507353825247385),(1247,8523224521153614774407),(1248,136903627448473),(1249,8781681617762845589669),(1250,115465033918152339079282710),(1251,17181909217),(1252,10478313637148706897932),(1253,1860016886029533206),(1254,37783433305389451108917273),(1255,1711436586065600541),(1256,136904298659993),(1257,1157564758922084448),(1258,4686035995256873697318),(1259,8117414157133615890579),(1260,12618144956902162448454),(1261,1121498015665127448),(1262,138549740404837),(1263,1396185707164614694),(1264,3375166),(1265,69822679760934),(1266,1013428677173084308),(1267,1720444884832075831),(1268,628941247698974383220416757902),(1269,16980582616),(1270,95668787273862),(1271,274854729019115366590001463342),(1272,2576140874392781259207890914787391),(1273,1720444885033271351),(1274,17114800344),(1275,3449175),(1276,3137879),(1277,16980582615),(1278,175930383720496),(1279,1153061709319880926),(1280,38387896201690914952200230),(1281,1126024165750956179),(1282,14093884498192760496183),(1283,9335106447525834768546),(1284,115461875015701),(1285,1585335794821480539),(1286,208923115102330),(1288,563017030140936284),(1289,563017030140919888),(1290,169328482099236),(1291,1139536614974398628),(1292,1396149973036736550),(1293,9335106447525364908189),(1295,4686022487209388245054),(1296,9371945884229978734734),(1297,139653278580777),(1298,17181909145),(1299,118761685811348),(1300,1711437685778645084),(1301,1396185707164639270),(1303,2891838),(1304,53332622934078),(1305,563017030140674077),(1306,34088417640484),(1307,34088417640468),(1308,9445804942310728138925),(1309,188572754493532),(1310,140753461944496),(1311,17181909207),(1312,226505905651804),(1313,16711868600),(1314,7674638264415596716168),(1315,1148555905367113890),(1316,69822679785510),(1317,26297162157928486757777430),(1318,127008962560166),(1319,122060287959190),(1320,117661570228391),(1321,66497856833787026402869393),(1322,16711614617),(1323,986407080080064662),(1325,76170591758970140002320532),(1326,8191210155471317213334),(1327,1017933926738911410),(1328,7748194942241065255946334895439906),(1329,572025878663102551),(1330,139104932782233),(1331,109413085282471),(1332,1396161517908705302),(1333,70730683680981960566825122),(1334,1148542163887808659),(1335,16711491737),(1336,8633927506343123763357),(1337,141303956201598),(1338,7748434238013413949587),(1339,139649252048997),(1340,139653278924926),(1341,141303955308668),(1342,9224371956933029675165),(1343,1148538865957093533),(1344,139103590695076),(1345,2531609),(1346,7674638254518985392264),(1347,8117553784115428565140),(1348,828761849185280148),(1349,2695449),(1350,1153061709319749822),(1351,18858098736),(1352,9224227824150620053661),(1353,92368640614409),(1354,154487894016080),(1355,1139536614974136484),(1356,16980582584),(1357,1720444882952634419),(1358,124833028428544996094173222),(1360,140203706245310),(1361,2629913),(1362,71637304344289428509073540),(1363,1153061709319880894),(1364,117661570228358),(1365,1153058407630561414),(1366,153933305774085),(1367,1396146124611698710),(1368,118761349873757),(1369,118761349423125),(1370,1139547610896007344),(1371,125909249327237),(1372,1589839394112970772),(1373,8302007728900404797638),(1374,1540278906014556182),(1375,153934379556886),(1376,226502146990102),(1377,1013430327178879174),(1378,1153061709118447806),(1380,65288783476258500376731781),(1381,9445746394417134698656),(1382,9445746394417134690464),(1383,77379554463061318959366301),(1385,123709958054038),(1386,1153060609606852796),(1387,127008760733831),(1388,8191210148874247389319),(1389,972892981387763865),(1390,1153061708313157822),(1391,1022420481855627428),(1392,1022418282630906004),(1393,118210654806169),(1394,62870636617056572025143429),(1395,1135011021691650204),(1396,572017632124321840),(1397,1148557009912316094),(1398,208915733127260),(1399,8781650092566125265041),(1400,1139534415280095380),(1401,130857387729094),(1402,972892978166177925),(1403,1720444885033402430),(1404,8120680496),(1405,9445881505702812680354),(1406,93701196901639459355156502),(1407,77380587570812985120686244),(1408,77380661348778229326250146),(1409,119988322814686348131360772),(1410,140754199945369),(1411,1261023840260128773),(1413,968371786755506323),(1414,1396149973036482579),(1415,1396149973036507155),(1416,1585336894333083677),(1417,77078171589914098054824056),(1418,1396161518378606614),(1419,1148555359906619582),(1420,1153060607593251003),(1421,163423802475829895813851561988),(1422,887303695062114436),(1423,130307430326437),(1425,990910679371653277),(1426,1139529467074879645),(1427,9445872513899875115196),(1428,990910679371653253),(1429,1117015317564457080),(1430,1002751380351690879196421210116),(1431,14094708658021262041135),(1432,11437229051169969717255),(1433,1144034165945630846),(1434,13023973324872827199510),(1435,25503432811),(1436,68916889231285583149793437),(1437,208915598762076),(1438,972895730905170070),(1439,208915598639163),(1440,9150580475938179620984),(1441,1117010915222388856),(1442,1720444884831576111),(1443,1720444882952527919),(1445,1396172513025081391),(1446,140204713033950),(1447,140204712902846),(1448,1396146124343336982),(1449,1139548160517742812),(1450,3088665),(1451,1135029716073300092),(1452,1153061707843240112),(1453,119687567288490562035482690),(1454,1382790497486574173689316830798016512346079236),(1455,77380587498732848476881044),(1456,210015244607582),(1457,519972560299795235629690440237427221430306),(1458,1153061707843354814),(1459,120960709066900),(1460,1711436586065633325),(1461,21475876923),(1462,163423802475829896913564516356),(1463,108312969494662),(1464,8634103167071704154212),(1465,1711436584051941421),(1466,1148555359436914878),(1467,169876224393236),(1468,9445881514501254799550),(1469,140203236311206),(1470,990910128676315293),(1471,14093884496543492988990),(1472,1720444884026376251),(1473,999917328870719623),(1474,1153061709319749839),(1475,1153061709319471277),(1477,932341890627543180),(1478,269902968788186869195566759980),(1479,1837529677708247086),(1480,1139534415279980692),(1482,1153060609606852828),(1483,194065480204296),(1484,14905446625006944854050),(1485,140204712566957),(1486,981902380337037398),(1487,69827176415294),(1488,136354743648297),(1489,176478126587996),(1491,2302014),(1492,176473294143496),(1493,1139540462862303419),(1494,572008833413939222),(1495,633901773306322005013212659874),(1496,1720480069539577939),(1497,1026939476390346884),(1498,1026939476390617235),(1499,623989487800123315645347627144),(1501,11437445226701466550279),(1502,127006881996966),(1503,633901773896631307477961785506),(1504,15301263401),(1505,70730204155725630730969234),(1506,8634103167071704154309),(1507,70730573144656898392965268),(1508,17114800343),(1510,1148554809681100897),(1511,9445881514501657575622),(1512,9445881505701806047394),(1513,633902377769191262887582384285),(1514,122408425186410819356295234),(1515,119688342092277903713206338),(1516,127008023109798),(1517,136903963369620),(1518,28317776302989068642130713059196548773031746617348),(1519,16711950552),(1520,9408965499558397796542),(1521,1585335794821480477),(1522,103366442524835),(1523,999917328870326343),(1524,3579091732646768836616),(1525,99515802632220),(1527,1445689568937787414),(1528,67624126308374),(1529,4612122901679794528278),(1530,7342619381939397771396),(1531,1265581320588156950),(1532,1040455772025454726),(1533,15436906723),(1534,972892981387763859),(1535,77380661434362020442513596),(1536,1144052860663341242),(1537,968389929234120836),(1538,4686022494356415168604),(1539,1720444885033402462),(1540,77380661366799227187118225),(1541,66498484090639526938181777),(1542,140754603188429),(1543,1540298698834763798),(1544,936844940499099788),(1545,140754603163823),(1546,70728949664524332602507421),(1547,125350097264665),(1548,6493974569610130817159),(1549,125355600846888),(1551,66526963794000),(1552,136354744041512),(1553,3800466180031243804754),(1554,7674638256168252850309),(1555,210565000568924),(1556,4686035998008270110749),(1557,2621631),(1558,563003286044246099),(1559,8486475169637499846790),(1560,8486475169633473290374),(1561,126455112474664),(1562,130307430326404),(1563,1711436584656273485),(1564,7969822190145161560199),(1565,4612122919274464075798),(1566,8449491592453157060756),(1567,1477290084553752584),(1568,120960977502356),(1569,125909249466541),(1570,1121527164602957921),(1571,129757876101284),(1572,17114800312),(1573,129757876101316),(1574,118761685827734),(1575,815243901531111464),(1576,1121527164602982497),(1577,465523892125557326400555437714272176775172),(1578,123709823836308),(1579,1153060608667295932),(1580,3579091739248268337174),(1581,563003285842878486),(1582,1711543788650594349),(1583,572025880273862718),(1584,170428463505443),(1585,12617964804669589348377),(1588,1153061707440578750),(1590,3088695),(1591,2547833),(1593,544969643463712790),(1594,1126026915805282482),(1595,169328482099220),(1598,120960776290437),(1601,66498668558093459783843974),(1603,1261037034668236822),(1604,16711950551),(1607,12655038445049581330454),(1612,1153061707239112879),(1613,15237582615368918777926),(1614,3375225),(1617,8707894651363075236021),(1618,1396185707164614678),(1624,8744788136213368578196),(1627,1148541614534819993),(1628,140754602811582),(1629,9445746397716004733073),(1631,1396185707164639254),(1632,1139548160517439645),(1633,9445746396616225063119),(1634,139104127328388),(1636,8523817015),(1637,1153061709051388094),(1638,1153061709051387967),(1641,153933305790481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e088847b132d 0x295a001c0530005 0x10fc2374053887e 0x61e32c86068147) (w 0x190a0e5c6751309 0xed6311859d0cce 0x114a2dcc4870c1d 0x19a4491460f8996)) (q (w 0x44417646598996 0xe402081608e7b 0x1e0e2e8854a8083 0x1f360fa80fd05d9) (w 0x7fa3f6c4ff1709 0x16842a5480b84ea 0x1532445c53d10cb 0x246417f488d889e))) (q (q (w 0x25761ab8a90912b 0xac412f8a4714e2 0xe846014973856e 0xba2239c47308de) (w 0x1782174c1f50592 0x192c50d85bf055e 0x8641578240930f 0xf6424783ba932f)) (q (w 0x283e02181fe934f 0x152c50ec54904e6 0x261432185f7145b 0x2eaa52bc6710b3a) (w 0x1d2252cc25f1436 0x1f6c00880170036 0x10f4082868a9523 0x5de1938176953f)))) (q (q (q (w 0x23e4093891905f9 0xc7412f4ac791ee 0x191c321827b15a3 0x36416f82ce9613) (w 0x1bce37982d485bf 0x6ba1ccc43f0731 0x185c4e7417782ee 0x4ac59881ea939f)) (q (w 0x1b7c36d86870d92 0xb4c134863a9643 0x11925a4c8ff1342 0x1bfc47b82ff00a2) (w 0x2e1609587810eee 0x2e261a884e71389 0x2e4e0e781d305a5 0x23ba5d2c4b51421))) (q (q (w 0x2e9c0a24bab8ee6 0xdee08c837a9773 0x1c125e5c34915f1 0x52a086c0fd021a) (w 0x17d25aac60716aa 0x2fb60a285f58d6a 0x118a601c57f0ffd 0x1674623496792ce)) (q (w 0x207c632c1f5183b 0x300c2bc85731036 0x319e30082ec9037 0x57a635c11d1269) (w 0x31ac03e81c1021a 0x206c413410d823a 0x31ae09382fe9037 0x204a638c1fb152d))))) (q (q (q (q (w 0x1ad455f4c79947e 0x31e409382ff0dfa 0x74430683090f86 0x26b43ff880703a6) (w 0xc4e112831298f3 0x2a9a63dcc6f05fd 0x181c4134c7f8b76 0x74c0e889de9903)) (q (w 0x206e63c881a990b 0x23e43bb86711901 0x206c0e981d113be 0x206c333882f100e) (w 0xc1c2bb87fe9037 0xd4437c865098f3 0x74430b89df1917 0x206c415880703a6))) (q (q (w 0x32342dd882e991b 0x31e440f8c510b62 0x1f0c6448817182e 0x117418383090ffe) (w 0x26c263cc4790c22 0x19dc4e349b1870e 0x74c0e88c6a991b 0x185c273864e9923)) (q (w 0x32561848a549927 0x20bc3ff866b1359 0x1e840a48b8900ee 0x1bf437f86b50e7e) (w 0x32543e181271922 0x31e44098c8d102e 0x12d428f4c79900e 0x1e9c3f18421192f)))) (q (q (q (w 0x327e0ad853f0372 0x1f8c21e816b0d15 0x20c03e84b50e0a 0x1e9c2108c9f0a3e) (w 0x1dfc4af83050a7e 0x1e0437f82ff023a 0x209c40d882b0c0e 0x74c0e8880718f2)) (q (w 0x32443e181111806 0x209c30387810dfe 0x31ea29fc80718f2 0x74c0e88305021a) (w 0x12144038c79104e 0x3202086c53f102e 0x2d9440f470598f2 0x15d428187a78cde))) (q (q (w 0x3214630882f0692 0x1ffc38287810dfe 0x201c63c8827021a 0x3242086c53f102e) (w 0x209c08687c318de 0x1572086c80718f2 0x2b142d885f917ce 0x143c0ea81d10cc2)) (q (w 0x204c28787a70cde 0x168452341d5821a 0x17dc0fa82190a96 0x17dc11985651806) (w 0x7342dd86630cc2 0x204c287881b1056 0xd240ea8817021a 0x74417f811d18c2)))))) (q (q (q (q (q (w 0x1bfc642882f03a6 0x1d6c4038c79104e 0x7363e187810eee 0x75663c8573104d) (w 0x181c0ea81cd103d 0x20ba0e6cc79104e 0x1e0437f8c850eda 0x201c63c88270c0e)) (q (w 0x4360868813039a 0x2ef20e6c4210a3d 0x47423a41d58432 0x14fe2048aa88467) (w 0x26845c947058aca 0x201a3adc10d1006 0x1bdc0e981d118d6 0x121c4fa47a78eb6))) (q (q (w 0x28ac4178c810fc7 0x1f0c3bc810d1006 0x1d6c37b88070f4e 0x16ec246475b83a2) (w 0x271a3e1c53d0f4f 0x268416947ff8ce6 0x112c62548178dee 0x207e52b859d1037)) (q (w 0xb4a415c5f908b1 0x73e0e789939326 0x12ea5b2c4010a6d 0x74c0e74b9387a2) (w 0xfc42f589d8839f 0x105428e4bbd87ea 0x201a601c4df17cf 0x744335882f13c6)))) (q (q (q (w 0x1d6c4098a3f03a6 0x7440e7882683a3 0x150a086c10d1006 0x10a42f441cf86f2) (w 0x11dc57841d18b46 0x10e419541d38872 0x1d6e3338c7e8657 0x2aa401c66f1071)) (q (w 0x160c4d340ab87be 0x1f3618287cc900f 0x1f3a3bac4c30ee9 0x4c61847cf8c46) (w 0x209e3118bfe9027 0x2eda417c11110cd 0xb2c3e64839877a 0x219e21e8bb48f9b))) (q (q (w 0x652413c665104d 0x2cb21f3c3e307ce 0x32c24d3c10d01da 0x191c3258b5f0bf2) (w 0x2cb608b833b09b2 0x11625dac01b1785 0x2d7c32585f9163e 0x136408b833b1336)) (q (w 0x2c7e2bf8c329337 0x27fa5afc1e905ad 0x19bc65d4bb78cd2 0x2ffe5fd86029787) (w 0x2252618c3e50c95 0x1192619c8f911ee 0xe3c630c4350242 0xaac38c86e698d7))))) (q (q (q (q (w 0x22fc5b846e7821a 0x169419c864a8e33 0x2dc609084628673 0x31be09d81350e61) (w 0x2fd263cc38f08c9 0xb1c17f4bf58232 0xe1422c4c7b8252 0x32062e4866298ff)) (q (w 0x321609b81330ea9 0x27fa5b2cb650a61 0x13442994c918cca 0x11dc30744d18852) (w 0x267e4cf8606993f 0xafc5f7cbef06b9 0x9e45684ca186a2 0x25fc0c88193052e))) (q (q (w 0x13c09742978362 0x219a097c2fd05f6 0x11ca17dc1050fca 0x6400684fd027a) (w 0x1874275864e95a3 0xee61dc8650994f 0x43427584ed1315 0x32ae2fe84589953)) (q (w 0xf4628e83d10a35 0x19ea530c10d14c1 0x434004467b821a 0x19fe086867e8013) (w 0x1a02344c10d0d11 0x4343434681821a 0x1b7e08686de8d0f 0x1b6a370c10d0dc1)))) (q (q (q (w 0x43434246db821a 0x1a4608686908d0b 0x208a126c10d0499 0x4340984823821a) (w 0x2d8e0868b628263 0x2e624c5c10d1315 0x4345ae4b99821a 0x2c6e0868b1a96bb)) (q (w 0x2c0a5b6c10d16d9 0x4345ee4b03821a 0x314e0868c5297bb 0x2c82379c10d0de5) (w 0x10542f4410d821a 0x262a656c29f1643 0x11ec4534caf882e 0x121c3e84cb18fba))) (q (q (w 0x32c66588cb388f2 0x32d634386d10425 0x2e4c3a1c6dd0e85 0x32ee34386de9727) (w 0x32f613b826d0bc5 0x331e0f586870d95 0x333e43c8c9110ed 0x1d52668c4e70ca9)) (q (w 0x22cc00d8011002e 0x335e34483ba99ab 0xd7c1b2834b1731 0xf8e1f18c3099b3) (w 0x30c612080370475 0x15a4535c1d914d5 0xb540158cc699b7 0x19fc0964cc785a6))))))) (q (q (q (q (q (q (w 0x93c12b833e825b 0x936126835499bb 0xd5610d83a10acd 0x337e27284e10e51) (w 0x338615f812705f9 0x2aa2671c2070ac9 0x1842b14ce580b2 0x163c2c68ce78aca)) (q (w 0x2e0e1d08b8299d3 0x33ae476843905e9 0x30ca676c3870ad1 0x49c2334cef824e) (w 0xbfc2f98c6299e3 0x152c507854899e7 0x33d60948462941f 0x22cc33b842d0bbd))) (q (q (w 0x163c2c5858d188a 0x234c2bf884499ef 0x96412982bb19ee 0x139c0938bac84a7) (w 0x139c6478466975b 0x21cc1a88af899ef 0x163462288d3053e 0x2f2c3314cf98b1e)) (q (w 0xa7c2c88cf911b6 0x163c2c68c4511a6 0x25bc2a54bcb9166 0x162c12e8259117e) (w 0x1bfc54e42598b1e 0x181c4b7c7810eee 0x33e658a8c62953b 0x23dc3c086ff024e)))) (q (q (q (w 0xa7c1ae4cfb8eee 0x198c46d4cfd8e22 0x16342c8834906a2 0x181c67e878099ff) (w 0x11f45544cfd99fe 0x33a42b182310c22 0x163467e88d30aca 0x2f2c129858f0792)) (q (w 0x327e21c8c9e9797 0x33f6265843918f9 0x15925e5cbcb10e5 0x33fe2c7858d00c2) (w 0x2a72680c50f1795 0x137c68088db06a2 0x163c2b282071796 0x18444694a9d8b1a))) (q (q (w 0x16342b28231153a 0x2f2c23482530b1e 0xf2467f8aa910e6 0x163c2c6856284a7) (w 0x15b412c425384a6 0x15b4464446990ba 0xafc4394a9d84a6 0x162c2a581df05a6)) (q (w 0x181c3c086950b1e 0x33fe1a7898a9797 0x2a765e58a9d117d 0x2c5e1a88b1711b5) (w 0x2c5a5e5c43308c1 0x2c5e2c685910692 0x94c4648a9d08d1 0x1f6c670887288d3))))) (q (q (q (q (w 0x23e451f8a25114a 0x21741a4835d0e0e 0x16342c889ad0cba 0x11a4469866b053e) (w 0x11a424188d2953b 0x340e2b788c89a03 0x23dc49388f111c5 0x1f6c5d688729a0b)) (q (w 0x22cc23c8487114a 0x11a4469829f1a02 0xd72680ca9d11b6 0x19dc459496592ca) (w 0x2eb64528bad1a0f 0x364459889b17b5 0x180c4d484df059e 0x257c45284390656))) (q (q (w 0x3284387811d024e 0x9742c8885d06ba 0x21cc1a8829f0b1e 0x184c5218bac9137) (w 0xa7c439889b060e 0x234c54e88db1a02 0xc2c308489b88d2 0x340444d87db1353)) (q (w 0x2322234c46911a6 0x2114129889b8aee 0x19fc354425388d2 0x36e03080da88d3) (w 0x1aa62c7858b0a95 0x162c2c682530bc1 0x25e64bc8ce0953b 0x19525d6c6170c6d)))) (q (q (q (w 0xd4464789190f0e 0x2a72680c4e7024e 0x19ac54e4d098ce2 0x8345248a729a17) (w 0xc24439884510ba 0x31144648a550616 0x341c54e858f0b1a 0x31146814a73953a)) (q (w 0x163c2c684831166 0x226a686c6111a07 0x163424188b3188a 0x343412c88450b1e) (w 0x25ac16942598c22 0x139c15e84150a3a 0x22cc45286030bc6 0x16442418a43088a))) (q (q (w 0x152446d82530b1a 0x1aa40ef858b0b1e 0x96442e8d03117e 0x2802129cd0b0c22) (w 0x323c67b89190ab6 0x49c1a88d0109ce 0x1f6c30b887304b3 0x163c62288c914e6)) (q (w 0x235c2c68d0b11b6 0x2ac4191458b9a12 0x180c12e887305be 0x16442c588a50872) (w 0x163c46b82530c12 0x2a746858d0911b6 0x1372129ca9d1a0e 0x97622984570216)))))) (q (q (q (q (q (w 0x1e1a16fcba306c9 0x162e4f989151232 0x1aa61a88591824e 0xe923c3c1e505a5) (w 0x139c67847db80b6 0x21760748cd6908b 0x193a44dc2c105a5 0x234a452c4e90b66)) (q (w 0x1fba459c2530ae6 0x33a44398aa9162e 0x163c1e4858d0ac6 0x22cc464825311a6) (w 0x13f423b852e84a7 0x1a143b043c9899a 0x1ac33f86e48b1b 0x2e022c7c2ab00e2))) (q (q (w 0x82c3404761869a 0x10d434047ef8db6 0x484092868890e7 0x22fe30d86369167) (w 0x49c026804b19e5 0x84c34886cc9193 0xd4c1a686de91a7 0x116a46dcbd511af)) (q (w 0x81c1804a018072 0x2a762558cae94e7 0x147a558c4a90325 0x2e062588b178836) (w 0x1a0220fc4b1083d 0xd2c36d4ba38256 0xd741138a1897ab 0x4bc00486aa995f)))) (q (q (q (w 0x11841fc8c06825f 0x140c5e143f989da 0x33a62ad83008d57 0x162431b4cf18772) (w 0x79c16c4d038b06 0x17241ac8aa69a0f 0x16242c387709a13 0x4b6001812c8b0f)) (q (w 0x4b2685c5bb15e5 0x17b431a412d81a2 0x343e1da88609a1b 0x1dc2405c03b1015) (w 0x16ec2b24d118582 0x152268ac53d1a27 0x19d44354d178bee 0x2c360948b0c9a33))) (q (q (w 0x215c42c89311895 0x97e129825e9263 0x29c250dc2531435 0x94c4a74a7184a6) (w 0x281e1298a06929f 0x42580c2531601 0x94c00b401184a6 0x6e129801a802f)) (q (w 0x2eba3d4c2530f51 0x94c5df4baf84a6 0x2f1e1298bc6977f 0x2f125e9c25317a5) (w 0x94c60a4bc584a6 0x30261298c08982b 0x261a584c2531611 0x94c4b9498784a6))))) (q (q (q (q (w 0x29661298a5892e7 0x2ed214bc253052d 0x94c66d4bb584a6 0x94e1298a6a99b7) (w 0x20744188d151041 0x4cc3974a6b83b2 0x347600887689a37 0x1cd268fc34f0dbd)) (q (w 0x1cba690c0110036 0x5c3a24d238036 0x30f2692c0110036 0x5c68e4c3d83ea) (w 0x7c44324d278036 0x76c0eb82ec90cb 0x7c42d085509a53 0x4400d872a9a57))) (q (q (w 0x34be6098b009a5b 0x281c64cc3591931 0x34ce1ac825e9a63 0x4dc05981770369) (w 0x11604980448167 0x348a0bbc5ed05a5 0xd72691c011002e 0x34d61698cc704c6)) (q (w 0x119269bc1770c71 0x14ca69cc12b0722 0xd646404d3b837a 0x6400787349903) (w 0x97c04f87349a7b 0x6640c9816d02d6 0x6fc3d24d3f9a7a 0x6e43f347a58372)))) (q (q (q (w 0x199c69889449a83 0x34c60fa8888928b 0x5226a1c0ad0185 0xad412f406780ce) (w 0x286c69f4d45855e 0x5b412f4d3f9012 0x286c0cc81930132 0x1b1636281ea9a8f)) (q (w 0x4400d80170039 0xa5e0b582969a93 0x128a6a5ca070c8d 0x144466a4d4d8cde) (w 0x79c1694d4f8a12 0x34b600b8d2c9aa3 0x84a690c0171a41 0x31ec5868d53850e))) (q (q (w 0xa5e09982969aab 0xa5a6abc38f115d 0x86c69f42978032 0x108c2994d3f8432) (w 0x356e5a2835c9ab3 0x345e5ca859d1a2d 0x159a6aec92713cd 0x7c454b4d5f8e0a)) (q (w 0x358e03a87ba9ac3 0x359609981371125 0x25726b3c5bf0ac9 0x1e124aec25f148e) (w 0x15bc4654d698a02 0x35b628487849ad7 0x6d26b7c6751729 0x2a5c12f4d71851e)))))))) (q (q (q (q (q (q (q (w 0xa3450382e915be 0x1cd2174c23f0486 0x4dc49a4a978266 0x29c44ae493580fa) (w 0x20c03e872e92bb 0x42453882f09ae7 0x35de0e081649aeb 0xba60fa89af05d1)) (q (w 0x97a4d7c35311dd 0xbac17882c903da 0x5226bdca711af3 0x4cc3b44d7d9192) (w 0x36062b488ca9aff 0x198a547ca8f0291 0x2f4458045cd8b9a 0x20c03e837697a3))) (q (q (w 0x7d43e682e91502 0x2ede2e38bb685d3 0x359a6b6c5111ad9 0x189c6c1c25f04a6) (w 0x133c6934d858bee 0xd4c6ad4d87897e 0x49403581469ab7 0x346e09b8d1a828f)) (q (w 0xb526c4c5b10ad1 0x1a5469a4d8b9232 0xc2c4e84d8d8e22 0x2a5e09b8a969b1f) (w 0x364609b81330e61 0xbfa6c9c28d0445 0x16342cd4d95840e 0x29761ab8a5c8b1b)))) (q (q (q (w 0x28126cbc4230f09 0x14da6cccaed1252 0x2ea41af4d9b8852 0x36760b781909753) (w 0x337a6cfcc4910f1 0xe5466b4da18d9e 0xe1c6c44395872e 0x368e20187849b13)) (q (w 0x369610883971495 0x2a0268fc34b1a3d 0x36a66b78da78bee 0xcd450d8d45000d) (w 0x1c946a2818e866b 0x2ed20c7c59d066a 0x345c31284230852 0xcd66b78da90f12))) (q (q (w 0x2eba5dac6ff197d 0x14d25d7c1d51436 0x14446904dab8912 0x286c3234dad8a12) (w 0x36c60eb8a809b5f 0x292a6d2c12b1b49 0x292a105c20b0722 0x15942b18207070e)) (q (w 0x97c2e58a909497 0x101c1ff85329b67 0x16e02d8aa89b6b 0x172c20684111441) (w 0x19742068a8c8823 0x14fc5fc45cb8c46 0xe1c1038a4c9b6f 0x36ee34a82d89b73))))) (q (q (q (q (w 0x159a058c0b104bd 0x2a0440e4dbd80ba 0x75c0ee88010af6 0x36fe2e485648af7) (w 0x264641f89911095 0x36fa6e0ca8305b1 0x2cca6dfc25f04a6 0x97a6e1c5bb0b7a)) (q (w 0xd5c12f4dc58b4a 0x169413785e09b8f 0x29161588a449b93 0x178264dc3871935) (w 0x37366b38dcb851a 0x372a6e7c5a31665 0x25d454d4295852a 0xd444f1835f1b97))) (q (q (w 0x283c136854a9ba3 0x37561038d889ba7 0x34ca6ebcdc31889 0x15dc45d4d3386ae) (w 0xe3c3494dd98afa 0x376e2bb88ae8d27 0x232a6eec57710b1 0x14246964ddf8aee)) (q (w 0x1a603481489bc3 0x2fa26f1c1410619 0x2c6db4be980ee 0x379e2848d249bcb) (w 0xb044c54de98b96 0x37b62be88ac9bd7 0x245a6f7c31d067d 0x19cc29b8dab099e)))) (q (q (q (w 0xb4a6f8c1c10912 0x372c51b4df383c2 0x37d603c88929b97 0x2c72105c12b0415) (w 0x11dc67e4b1d807a 0x1fb633487ec99fb 0x1aaa0e8c67503a1 0x6f41e446ab8386)) (q (w 0x36c60ee8db08793 0x24c2675c47919d5 0x34a46bd49318c62 0xba618282e89a53) (w 0x2ca5f2cbe51af1 0x171c20840b38026 0xe561b583948823 0x29826aac0051aa9))) (q (q (w 0x2c61a4a6196c2 0x11642a38c831af3 0xbac2fd86490c02 0xcec08b82f109b2) (w 0x19cc24186129907 0x266e596899a8ce7 0xa5a059c3c70165 0x15f43ea429781f6)) (q (w 0x137c56387c6965b 0x1d6c25183090692 0x35ee33286231892 0x34ba6fbc5771095) (w 0xd5c5df4d2f9b5a 0x37ee2bb886e9bf3 0x37f62ce8ca315a9 0x37fe3eb856f0fa9)))))) (q (q (q (q (q (w 0x3712700c5770fad 0x286c323864b0c4e 0x380e1d68c629b8b 0x35a2702c0750295) (w 0x32646e24d6989ee 0x38262be88469c0f 0x1d6a705c5031289 0x199c3118d091bf2)) (q (w 0x38362b788c09bf3 0x1ab24b6cb2712d9 0x372c1af4b279396 0x1ce0398a8e9b97) (w 0x233a547c56f115d 0x15bc41f4e0f8aee 0x8b2709c8411c23 0x3824460422d9732))) (q (q (w 0x170c1e68b009c13 0x385633289ff0b82 0xd642e64e1789be 0xa4468a45cd8a22) (w 0x123270ccddf0eb6 0x14ca246c53d0b8e 0x35c45104425884a 0x6f46b485329ae3)) (q (w 0xd8c56387069c37 0x23dc3be8d7c9c3b 0x387e383870b11f2 0x13d43d4801b1a39) (w 0x15bc42b47a989fe 0x306e2bf8c1a9a3b 0x27644b78dd50ca9 0x1ddc49388f709ce)))) (q (q (q (w 0xa546b3496f86a2 0x38862bf883c852b 0x311a711c57f1069 0x2c7c50ec53d143a) (w 0x28e46df4e258b3a 0x158c2848e279a8a 0x1d6c2dd84a306ae 0x129a714c6230cce)) (q (w 0x15cc45d4e2b82ea 0x167426989869c5b 0x22ba269c6751b62 0x15cc42c4e2f8ae6) (w 0x38ce2b9886e9c63 0x97a71ac5791159 0x208258cca071632 0x38b271bc81d0ada))) (q (q (w 0x344c4184e2d8af2 0x1f52689c1d903ba 0x339466d4e398af2 0x336e12b85bf132e) (w 0xdda71dc5791039 0x38f600b801b0022 0x35fa71fc5f70c8d 0xfd44f84d7f826e)) (q (w 0xf445b088f10c9e 0xdb42f587570f42 0x22e43ff88de93e3 0x39066f6883c96c3) (w 0x21d4721c30d1531 0x244648881449c8b 0x244216bcb7705ad 0x29d2488c4350242))))) (q (q (q (q (w 0x23cc0a24a75887a 0xb640f486f291e7 0x4942314b779a0e 0x207e40f89ea9a0f) (w 0x391e2ce8a1d0395 0x392626184d51a59 0x116a725c5bf0bcd 0xe0c55b8e4d807e)) (q (w 0x188c3d989229c9f 0x314c21989d88f67 0x394603884170756 0x2a42722ce231c89) (w 0x20ca729c4c309aa 0x4540cc4e558afe 0x2bc0da4e578126 0x396e20080ca9cb3))) (q (q (w 0x81272ec0af036a 0x30c611d8c3104ee 0x139c231843313e1 0x130c26a878493e3) (w 0x3986147825e9cbf 0x1e2434481e910d9 0x105420b84a90776 0xf4428e851b1622)) (q (w 0x1fac438884d0006 0xd3403886e68f13 0x38140a58b4704c6 0x1adc493836506be) (w 0x1e243ab874b0e22 0x135469046e7844a 0x2a342e38b090986 0x188c4048631199e)))) (q (q (q (w 0x168c321478990f2 0x34243c48dad09aa 0x21b2546c8790c46 0x37142ce827f16ee) (w 0xb6437384d9130e 0xc42688711012 0xeac5e58c528dcf 0xf4428e8071082e)) (q (w 0x23dc35a895f0296 0x139c37386eb0de2 0xc0908125151a 0x2c243ad46e790e2) (w 0x2d1e28d84a9151b 0x21e43c4862309be 0x27c443c8d091012 0x1ab435b88f70eae))) (q (q (w 0x1b9e2a986e7028a 0x1ab435b88f713e1 0x21ac33886e68f13 0x21d2373ce4510ea) (w 0x3522373c6e70ffe 0x2ada4f8c4c309aa 0x2c225e5c53d03ee 0xb52667c5f703ba)) (q (w 0xf741c24d498586 0x399626a8dac9cc7 0x107433a84d30669 0xf4472843358996) (w 0x21c400184e70a3a 0x1dfc4af877711ee 0x181c3c086b70296 0x128c7328cce9ccf))))))) (q (q (q (q (q (q (w 0x199c714875b1826 0x21ac73388790c46 0x39143738809066a 0x1b9e16082d4866b) (w 0x1e0219ac3350f95 0x2ed60938607176a 0x181c2d88ced19f5 0x29cc09389270772)) (q (w 0x31da539c12711f2 0x181c3c08ccf8d2a 0x38a62fa890c99db 0xcd2722ca731939) (w 0x37544b34e299c52 0x1da2422c8451866 0x40c4eb49678206 0xb64131836493af))) (q (q (w 0x1abc4d08c769ccb 0xcd4734c90d1ccf 0x23dc49388449cd7 0x2ee2422c4e7024e) (w 0xd243ad4e6d824e 0x1ab442288631cda 0x217c3ff8855028a 0x38a419a81271cd6)) (q (w 0x39ae1e7898a9c53 0x1f724b7c8f112dd 0x38a43e4833519da 0x1ddc493896e9cdb) (w 0x144233496f89ce 0x2762028c12b05fe 0x32d41c38b5f0cfa 0x4ac10382890ad2)))) (q (q (q (w 0x154c65f8a2b161a 0x16c41a882bf0006 0x16c462887d512aa 0x139c15f88f10caa) (w 0x1e8233ec22506a2 0x19f633e8955999e 0x1f4c33e830d0c19 0x38a43e48e6d0ffe)) (q (w 0x19f67368671066a 0xd642e38e531611 0x1f1426f8aeb1922 0x36ba667c6650c46) (w 0x34245a34daf89b2 0x188c3e286f112be 0x19943e482bf05aa 0x1f4c33e87e1199e))) (q (q (w 0x38a473683350ffe 0x8646e287ea866b 0x6c1b8467d83b2 0xe0c1bf83cd002e) (w 0x6c1ba8458968f 0xf3400b8011178a 0x30c61578c30978b 0x261c6e2867d0b3a)) (q (w 0x20243f5831109b2 0x21d2714c33501de 0x38a67148e239c46 0x394e1b5836d08c1) (w 0x39b6035839111e9 0x192268ccd191c51 0x359c2b28a1b0ba2 0x34fa737c5f90bfa))))) (q (q (q (q (w 0x221473787af0376 0x202428a848b133a 0x181c3bf895f09b2 0x39422e88750fd6) (w 0x346471184e701de 0x1a24cec3351c52 0x4947364069824a 0x26764ce884c9a33)) (q (w 0x1364312843b14f9 0x261c10c8c309a7f 0x134e33a84d31b8a 0x386a618c1271711) (w 0x1e1c4604e239b2e 0x22d426988471c8e 0x268439f87a11862 0x32fc37b86fd0dfe))) (q (q (w 0x2ed441487f909b2 0x134e09382bf01de 0x134c42f83511c89 0x134e4ce83350622) (w 0x26760f281e10219 0x1faa520c4e71481 0x2c5554bb589b2 0x2ad465583ff070a)) (q (w 0xabc6b385a30b3a 0x261c5d785bf1557 0x19f440487eb1b8a 0x3bc0728bb50ce2) (w 0x276233ec4d3066a 0x134a1b5c36b06da 0x271233ec67d1c86 0xd4465f8c8f0df2)))) (q (q (q (w 0x86455546f989ce 0x37142df8987175e 0xc344c3c67109b2 0x2a643f98819138b) (w 0x39437c89eb0906 0x49c19a80ef09a6 0x207c474467d8cfa 0x39440289871066)) (q (w 0x207e33e84d3066a 0xd941af834d1731 0x2aae33e884c930f 0xf44588841716b9) (w 0x39b43a5851d0a36 0x3b45558127108a 0x216c318881f0fd2 0x1ffc42a84e7109e))) (q (q (w 0x134e33e833509a6 0x267233ec43b168d 0x36ba40fc003057e 0x35f24cec6231a12) (w 0x23dc3c086b70dfe 0x32d2555c1270eee 0xa1c555868719b2 0x49c15f8ce105fe)) (q (w 0x134c2a988d910f2 0x1c4419a80e901e2 0xc30387810dfe 0x20244ce87ea850f) (w 0x199c3ad834919c2 0x1bfc19a80ef050e 0x2672143c6070f02 0x20a446f87f90cce)))))) (q (q (q (q (q (w 0xcd407784d3050e 0x27164e28a98850f 0x3bc26988310ffa 0x2aae19a80e5050e) (w 0x171c5aec5111921 0x2c244ce89f09733 0x34245cc875b1a26 0x2aac332862301de)) (q (w 0xa1e143833509a6 0x14444cec4d51a4d 0x128c6098b090a12 0x188c40286670eb6) (w 0x134e14384d310c6 0x27c63038ac70eed 0xcfa4cec4c31339 0x10cc231433f8642))) (q (q (w 0x2cbc11382129557 0x19fc366835d05a6 0x249c34a87110006 0x28ac1a882bf0eee) (w 0x2cbe30387810dfe 0x2cbe597802b05a5 0xafc65f812b0252 0x1bfc19a85530f96)) (q (w 0x1f7430387810d2a 0x134c3f084d30f92 0x19ec35080f49733 0x2ed60118baf8006) (w 0x351a609c43519e9 0x2c445ad4cf58376 0x1f725adc3d10a3a 0x10d42314d478afe)))) (q (q (q (w 0x2762096cbaf025a 0x23c432a82071b12 0x23e447b892713be 0x278432ac35109ce) (w 0x1f243e582bf06a2 0x1f845cc87ff0fa6 0x30ac3ad4b9989a6 0x1f7430387810e22)) (q (w 0x2c226c4cb9909a6 0x28c4254864719ba 0x1f143ad89c50692 0x1f4c66786650c46) (w 0x362419a80e50ffe 0x31219ac4d31732 0x100c2b140c58152 0x2cc60958b30938b))) (q (q (w 0xf341ba83710c1d 0x10a400b80110036 0x132c29b8b650eea 0x7045ccc675090a) (w 0x2e3a6c4c335199f 0x2cbc63b4b8f8dc2 0xafc30387810d2a 0xd4465f8b0d0256)) (q (w 0x181c3c086ff0aa6 0x362445c88b510d6 0x2cbc6c48854965f 0x362624389ea965f) (w 0x1e1a597c335165e 0x804177496592ca 0x390e73381449c53 0x1a32723cdb11c6d))))) (q (q (q (q (w 0x23dc6c5468d81de 0x51435786ad1342 0x399e2ce8a1c9b17 0x39740d685130369) (w 0xd5c65c4513815a 0x39b621d86029cbb 0x39be0ed81dd079a 0x97c1ba831f0c05)) (q (w 0xf3400d8011002e 0x1d6c65c850917f6 0x39c607b862315d6 0x39bc1e385111c29) (w 0x1ecc3238e711612 0x3dc6068623076a 0x2d762e08b5c9c2b 0x180c22c80d9059d))) (q (q (w 0x27662f989d89ce3 0x3bc6e0cdc10295 0x1a3615f868c9ce7 0x2e5468b8625168d) (w 0x2e520c7c18f1a2f 0x16f42258b470c4a 0x27ac2ce8c511896 0x159e6ca85669ceb)) (q (w 0x2a426cac0750f7d 0x303470a8b5d0986 0x11340058e289c2b 0xa445038b1913da) (w 0x1f845828e14889b 0xa3c4c84e15960a 0x2b547248a070b96 0x20047088541076a)))) (q (q (q (w 0x11624c8c6230aee 0x392455489231af2 0x5145bd80e5080e 0x17fc2fe86ad089a) (w 0x1e9c4f5875b1af6 0x2e6c22e8841179a 0x1d6c6f4444d824e 0x10ec5ff492395d6)) (q (w 0x137c70b82bd179a 0x248c1a48ac705fa 0x1dc0a486ad11f2 0x2e6c6068623089a) (w 0x112c2a8444d824e 0x167456a89f505c6 0x2082491c623076a 0x11345ffc1dd0f4e))) (q (q (w 0x248e4918c48889b 0x248c70a89910899 0x188c4048d2e889b 0x1136606844d1736) (w 0x3262491c4f50945 0x132c70549918a22 0x130c26a8cd49a5f 0x3514003825e9af3)) (q (w 0x16742fb86271ac2 0x25dc6e78c56800f 0x188c5464d7b8996 0x35ec66e83db1c5a) (w 0x12145cc8775038e 0x326412f4a8d8996 0x10ec27a84a10642 0x30344bb87b31522))))))))) (q (q (q (q (q (q (q (q (w 0x1ece2658a8d0fc2 0xf6a546cd2f07b5 0xdec1c247ed8fda 0x4441828b910c02) (w 0x33762658485127a 0x183a697c0071a2d 0x13c419f460f86ea 0x25dc21d84a1127a)) (q (w 0x37ba19fc4850996 0x100c49d80c7127a 0x12145b2852d038e 0x35408d40c789fe) (w 0x13c60f28e728943 0x261452b85f71945 0x2d962ce8b951532 0xdd2651c4231985))) (q (q (w 0x13fc5db4cc3879a 0x23dc1c38cf8976f 0x81c356856911f2 0x33e609388fb0292) (w 0x9026bdc3391631 0x26446e34dcf8572 0x154c58f4dc79972 0x379e2888de69bd3)) (q (w 0x130c5df8e5d1a49 0x21646f389451932 0x251660686231042 0x2efe12782b10065) (w 0x12b470bc70119b1 0x147428d83d1082e 0x106c259851e9c53 0x39de15083629cbb)))) (q (q (q (w 0x13942708e5d1c2d 0x38a646c87fd1c52 0x39da73cc0af0065 0x9e40194e7786a6) (w 0xb4471240338192 0xb9c22c4279930a 0x373458f42e795fe 0x35ec1738b470b8a)) (q (w 0x17dc2ce88011066 0x26145ca86250bf2 0x15d442c4aff84f2 0x2bfc13c89851cce) (w 0x35ec2de8dcc84f3 0xb9c5a3857b163e 0x17dc2fc862504f2 0x9e62ce8b95130a))) (q (q (w 0x15d61b28cad0a3d 0x257c3c087110b3a 0x9e425486070efe 0x261620d898a84f3) (w 0x97a13cc2791835 0x9e471042b18562 0x2bfe6098bae84f3 0x1162656c0af0365)) (q (w 0x2c1c6294dcd8222 0xf4428e8bbd1ca2 0x199c42589a51622 0x1adc421883708ba) (w 0x1ddc49388f70f02 0x12ea712c77f12be 0x1e40ad44bb8e86 0x394603788b28e87))))) (q (q (q (q (w 0x1472037c06f160d 0x2c1e49388f7177a 0x2ef63bf895f0eee 0x181a733c4170a39) (w 0xd925dec4e7177a 0xa2c2db4e7b854a 0x1dac2f588f10c9e 0x25c441a428b8e02)) (q (w 0x10ec715464f9096 0x2c942fc8cc091e3 0x338c6e84e7d8676 0x287450385bf106a) (w 0x97a50ec59d0a7a 0x109c2de8bbf197a 0x189c3128b47015e 0x311c0df8a1d0c92))) (q (q (w 0x167429e854906fe 0x147425484210f56 0x15ec58f89890a36 0x9e4333884b1836) (w 0x193a50ec57f0a2a 0x10cc30e846113f2 0x14741e88b930752 0xc3188bbd0a36)) (q (w 0x199c4c4884b1086 0x28740bc851504f2 0x3894303464f8afe 0x9e432787c70fce) (w 0xcd24c4c57f0a2a 0x117458f848b1cfa 0x14542ce89890c0a 0x2692327c64f1836)))) (q (q (q (w 0x117432786670afe 0xeea13cc51504f2 0xac5d7464f8836 0xa2e219828a9313) (w 0x1a424fcc1291745 0x12c5344a1d8696 0x117c2b34a699a72 0x17dc2b5445f870e)) (q (w 0x15ae0938c868acf 0x2e4e07880e90d11 0x337c28e83ab08cd 0x39c3408ba39cba) (w 0x199c7034bbf8046 0x2efc21a8b1a990f 0x118c2338023009a 0x118e7298149028a))) (q (q (w 0x1f5a5dfc0a90e61 0x154c7164cbd866a 0xed4254857499c7 0x1e0438886670b3a) (w 0x181c716877f12be 0x2f9e5f385e68aeb 0x2be43bf829f12be 0x128c1a484df0c0e)) (q (w 0x199c2ba85bb0eb6 0xf742a445758c46 0x19541ed43e187c2 0x10743038777057e) (w 0x266232ac5751c5a 0x139c1a8851d0752 0x249c47b886f119e 0x26663bf895f0eee)))))) (q (q (q (q (q (w 0x1e04703c6951429 0xa2c2304e258c0e 0x2ef428e83d10752 0x3894438887909ce) (w 0x16744cc8c4703be 0x23dc493895f0caa 0xc30387770efe 0x181a145c5730aea)) (q (w 0x21641d4c35112de 0x15d4145884d10c6 0x199c4a2428b8ae6 0x15d46898df88aeb) (w 0x181a32ac2d10c9a 0xea41ed49459332 0x9e432a894518ca 0x10721d4c5730516))) (q (q (w 0x9e41d487cb05d2 0xb442ba42e98516 0x245435684628753 0x139c1a88913166a) (w 0xb4446383a9119e 0x137c4f843a9824e 0x199c3ad84a30692 0x161423145758c46)) (q (w 0x340459a89150d5a 0x49c2738351108a 0x15e463288c488c7 0x9e41d4857508c6) (w 0x319443643a985a2 0xba41d4886f0af2 0x9e614582790ae6 0x23dc619855908cd)))) (q (q (q (w 0x35ec1578e4a8517 0xea62b988ce85d3 0x29fa2bac5730fad 0x2c5463c46558876) (w 0x1a1c4fc8bba922b 0x25161a58d1f0db6 0x2a3433a87ed0f65 0x1fb608c87488f67)) (q (w 0x119a4b7ccf119f5 0x2dc24ccc125072e 0x34bc6b749f1886a 0x37ba53fcdb10996) (w 0x2e42546c5c11b92 0x1214063833f168e 0x16ac26589770cd2 0xf343074b358cb2))) (q (q (w 0x3fc0878017168e 0x121459a80c7067e 0x16a426589770cd2 0x29fa063c6590b56) (w 0x269c556433f8cea 0x183e36686d10cfe 0x15cc457833f1c59 0x159232cc279163e)) (q (w 0x29ca33fc56314a2 0x9e471a46d186a2 0x1ecc3ba83cc92ef 0x19343348bb7181a) (w 0x25dc24281410cb2 0x196419a8279165e 0x269c55686868cd3 0x96c12b8d7a8f67))))) (q (q (q (q (w 0x3394171823c94a3 0x16fc211856919b6 0xba66bd82e91a8a 0x191c2d18cdd0f8a) (w 0xce4528825316a6 0x2c62539c6750996 0x17e46b3893d0f8a 0x29441298a730bee)) (q (w 0x29ce33a84cb0672 0xce4528825305d1 0x38fc2b242e98cea 0xba66bd82e90b7e) (w 0x196422e8a730cd1 0xba2334cc1b12ee 0xce452882531c76 0x306c334814109a6))) (q (q (w 0x132c32c845d0cea 0x190451642e992ee 0x19060688bae89a7 0xbba334c2791c41) (w 0x23c466a45478a8e 0x2c04331863f0b8e 0x14f450b854b1a9e 0xd5c12b86231032)) (q (w 0x23c40ef82d291e3 0x9e41748659057e 0x36fc3c0869510d6 0x206442a8b2f0c0e) (w 0xba429e8d6104f2 0xba43348c650cb2 0x31c59746698cb2 0xba432c8279066a)))) (q (q (q (w 0x14f42ce8294818f 0xba432c8a070cea 0x132c0e58669018e 0xcfc2bd82e90cd2) (w 0x20ca063c2e90cd2 0x49c37c41cb8aee 0xa5634286e284f3 0x376470942e98556)) (q (w 0x211c58287c68af7 0x19a6226884a8cb3 0x1132478c12719ed 0x323c607444d8c9a) (w 0x25de273812704b2 0x3822516c34d1315 0x1e240a44a51818e 0x29ce0638ba08f13))) (q (q (w 0x1e2659680770f11 0x1e2459681271781 0x118c41a47898aa6 0x31c3c482d10cb2) (w 0x19c42bd8a25066a 0x16fc6bc8d7a88c7 0x1dc1a88cf90b7a 0x206441e87d310d6)) (q (w 0x15ec512833508c6 0x33e2231ca510ce2 0x16ec3ad80770692 0x20f45b087d310d6) (w 0x1c3c3ab8e288cb3 0x49c0a486b50d6e 0x3854334887900ee 0xc2318659089a))))))) (q (q (q (q (q (q (w 0x19c451283351336 0x11362bd8a51018e 0x118e42583511069 0x113652887ff0899) (w 0x4ac65a81e905a5 0x1a5450c8b0d05fa 0x347a2bdc2bf0dfe 0x1c243c9835f18ba)) (q (w 0x18da32cc9370d82 0x11b2334c77911fe 0x1e423adc43908ee 0x16f4579478992b2) (w 0x24a649486368f23 0x1fba4acc6711ce9 0x16c457442098412 0x1ca42578bae8fdf))) (q (q (w 0x22da528c0030d02 0x207c1694a7f8cee 0x207e15f86ff0d2a 0x2ab627b84bd0a5d) (w 0x242628089090a5d 0x299e2b28a670ac5 0x2ba6450856f113d 0xd6a58cc579113d)) (q (w 0x774301435b8532 0x9d450741db83b6 0x5c1d24b2d8a96 0x1dc5cb4b3587fe) (w 0x131432a4b619cba 0x171c1cd85628cab 0x524011814496e3 0x1df458786890047)))) (q (q (q (w 0x2e5e383870b11f2 0x52420f804b19ad 0x2c3c18084e50046 0x23e4563877d12be) (w 0xd7c383870b0e1e 0x1b6a5dbc12718b6 0x2fba5ddcc5d167e 0x18468a4bbd9a3e)) (q (w 0x13242294c0f9a16 0x2bfc0964c33968e 0x7f45708ab6825b 0x31960b8834495ff) (w 0xeea190c3210689 0x45c62a4cdd8956 0x181c6368b5098ab 0x12c65d4af995f2))) (q (q (w 0xc040118149058a 0x2c3c35b8af905fa 0x12e30387810dfe 0x31b61b9837508d9) (w 0x16c42dd86510e61 0x17b450685509977 0x283616c82d503be 0x268447b892f18f1)) (q (w 0x3bc0a286af0d5a 0x34062d785e299e3 0x214a697cc171075 0x12044fa4d61818e) (w 0x3440158cb49af3 0xb541138281009e 0x1a541ae8cbf142a 0x32ec3d087110dfe))))) (q (q (q (q (w 0x641a882bf1492 0x185c4078015001e 0x5469e480f9042 0x208440785649977) (w 0x203e41881dd03b2 0x292410689c11001 0x25043b48cbb101e 0x120400a800f0032)) (q (w 0x20b2407cd791062 0x203e240880f13d6 0x7642b78d5f1041 0x54414880f03ba) (w 0x543828a4c9383 0x2062382c1dd03b2 0x1cd4418872b0d26 0x28944fa830b0cee))) (q (q (w 0x3c00c848714aa 0x20743828745002a 0x20a440788151382 0x1f1400c800f002a) (w 0x75c60e8e3a8e0b 0xd44689480f905a 0x5400780190e6a 0x16c462f8d12903b)) (q (w 0x20740ec81dd0aca 0x357a407c821101e 0x20760ee81d9002a 0xee20a9c15309dd) (w 0x18a473744ef86a2 0x7740eb854a9043 0x1c142b9880e9383 0x188c3338ad48e0b)))) (q (q (q (w 0x75c2ce854e901f 0xffc1d24c5f83ba 0x7740eb85609977 0xf1c1e088208ac3) (w 0x34f6266845a9043 0x14c26e4c4fb15a5 0x140c2964def87be 0x382625e85309bf3)) (q (w 0x38143b74e1389e6 0x31562668c549c2b 0x1a1c21984eb1a0d 0x3c407780e90972) (w 0x36d455444b98e26 0x11fc09c89b48e27 0x341e3328a3e936b 0x115a6dac2bf01c1))) (q (q (w 0x11e422b4e2188ee 0x38fe23b84529c53 0x262a725c4cd08a5 0x39be25884ab09ca) (w 0x12a425a8beb08b1 0x39d62b7874497d7 0x97273eca6f0669 0x121469e425d890e)) (q (w 0x14040e080b29a7b 0x39fe27980ba8167 0x18a43158e270ac5 0x19bc25185bb0bee) (w 0x3a062f584649c4f 0x3362736c6291cd9 0x49c0a486b50e1e 0x26b4425887900ee)))))) (q (q (q (q (q (w 0x3a1608882ea9d07 0x3a1e03e80830e65 0xc5868ce11635 0x34de47f8d369d13) (w 0x3a2e3ab874d0d2a 0x39ba69bc9a11a6d 0x147c28e82830696 0x304a737c36506be)) (q (w 0x22526d0cd551b42 0x12044a04e8d89ca 0x3a4664a88629d1f 0x373a749c56f1189) (w 0x73c5f54dcf860e 0x1d5c737851f0b2e 0x1ad435b87590e1e 0x236453d81490d5e))) (q (q (w 0x49c45c88df1132 0x165c1d78542839f 0x1d6447c8b510556 0x1ba40a486af0d5a) (w 0x29ec62d83bb05b6 0x23640e784170836 0x49c45c88df1132 0xbfc1038d5e839f)) (q (w 0x8940e785f10a72 0x18340a486ad11f2 0x22ac09388df060e 0xebe03d89be839f) (w 0x17b40478cdf1421 0x12d418082ff1a3e 0x1cfc4af8ba2811f 0x5a40bf808f0dfa)))) (q (q (q (w 0xc543fe84b50cb2 0x81c1298c150d72 0x9044cb86810d0e 0x73c032806b00e2) (w 0xebc39880cf087a 0x20c453d82b918b6 0x22ac093889911b2 0x237c183860d0f7e)) (q (w 0x77c17087e11172 0x7d446281ed03e6 0x237c49984790906 0x1ec10d8dce811f) (w 0x1efc047898d0e62 0x23e46f830703e6 0x1adc38787571cdd 0xa9c0a48a7b0d6a))) (q (q (w 0x23c210807505b6 0x233c3068879024e 0x11e445c88ab1d26 0xc1c0fa89330906) (w 0x1f84431889911b2 0x29ea047c8df1d22 0x236416d82a51cde 0x1ad438788df1132)) (q (w 0x49c0a486b70eae 0x29ec62d8e1682d3 0x1c3c0b484170836 0x1dc09381490d6a) (w 0x120c23c88b91156 0x226446c86110c1a 0x21e442582e311be 0x185451941698fc2))))) (q (q (q (q (w 0x31442e88c4a839f 0xb942be860d118a 0x120c45c884b089e 0x8a47468700862b) (w 0x316c74188f911ee 0x52435682db16c2 0x21e4392812711c2 0x97c16482eb0c12)) (q (w 0x23140fd8c510b7e 0x226446c88310afa 0x11e445584831172 0x233c18a884b00ee) (w 0x23d2114c7e11bee 0x1c021d7c4e50712 0x316c3ab83af1702 0x23840a48e830d6e))) (q (q (w 0x182443c899b024e 0x120c45c889911b2 0x288a29cc4791156 0x31142df825f03f6) (w 0x14e417585ff0592 0x20c418a82290ffa 0x212c03b84831172 0x8a63f08df7119e)) (q (w 0x1cc218ac39b0f21 0x2d1c080850d11da 0x180c31e849b14b6 0x7f422b85450c16) (w 0x22ac60b8bdb0872 0x32b229cc5151096 0x108426f87bf0376 0x5b43ab851f0a36)))) (q (q (q (w 0x296c2488b470d6e 0x1dc24d81490c5e 0x212c2a284470c06 0x383a248c4a90a2a) (w 0x17f42a485d1188a 0x49c425849108ae 0x233c6e18c508923 0x52435688f718f2)) (q (w 0x10c421d837f00ee 0x212c248845508b6 0x21e453c8539024e 0x124630582dd05ca) (w 0x14e63188a7b0c15 0x3a4411487e10922 0x184446f449190c6 0x23c0b484910452))) (q (q (w 0x23e46f88631d22 0x237c0478c8d1171 0x136469b88e0811f 0x5a62548e730ffa) (w 0xc32114c0431c99 0x3946e0449185a2 0x237c24886108a87 0x1dc0ef85428be3)) (q (w 0x383a2a1c84b0fc2 0x370a317c2771896 0x15dc4678c4502de 0x1dc73987fd1172) (w 0x15141bf81970fc2 0x9cc13a862f0896 0x150c64682d103fe 0x1dc0ef8e730ffa)))))))) (q (q (q (q (q (q (q (w 0x383a2a2c84b0fc2 0x10ec2a4859f1bae 0x18be1c184591956 0x443a388390f7d) (w 0x5a426284d70e12 0x1ff445c86310c5e 0x5a63f080771ce6 0x5a447084d914ad)) (q (w 0xb442a280370076 0x39cc3fe8543191a 0x212c3f0807703be 0x52201dc84b1446) (w 0x5a60938a151506 0x17c22a1c59f0a91 0x285201dc8df0076 0x3fc5df45459342))) (q (q (w 0x17c60df815d0186 0x2fe45a3805319c9 0x14f40ab8ad70822 0x1d1c2a2870882af) (w 0x212c0ab85f10f7e 0x36446288879090e 0x9d46fb88cf1896 0x80c0ff826d04ee)) (q (w 0x80e52a82d103be 0x9de0df892b0f7d 0x119463c845f119d 0x285222fc8f911ee) (w 0xafc4a3845f0dd6 0x117c13b85e488bf 0x17f421884a910f2 0x121c22b84391156)))) (q (q (q (w 0x10c114884b021e 0x121c0ef8203006e 0x9de33b8a248407 0x237c01d82031172) (w 0x80e1538d1e8077 0x117e01d8a6f11bd 0x28fc455812705ad 0xb5e3f081df057e)) (q (w 0x151627284170d61 0x8442f2cb270291 0x63c47045f180d6 0x63e41884a90962) (w 0x63c28f8e070ead 0x5a41d886b119be 0xe3c46c856f118a 0xafc09385f10d02))) (q (q (w 0xa142ae418f9132 0x1bec5f785ef0eba 0x83c5a5834f0606 0x32d44e5420f824e) (w 0x28541a7806b0dd6 0x49c0c78a3502d2 0x271c51f88b91156 0x3a407780f10ffa)) (q (w 0x226443c82bf05ae 0x63e3f0822503be 0x10e471442d793a6 0x23240748cb48607) (w 0x5a40a282ff0046 0x15bc43c82bf024e 0x23e411288991156 0x4fc398455d91ee))))) (q (q (q (q (w 0x137c44245ef827a 0x1b9415585ef0656 0x236410282610d22 0x10c01f8e28840b) (w 0xd2c102803f8872 0xb440ef855d10f2 0xd9414188c5044a 0x1ad44af870906be)) (q (w 0x1f8437586f11342 0x23c01d845f05ae 0x285443c420591be 0x816047820503be) (w 0x29ec31b85eb18f1 0x232465a894504ce 0x8c1b282d781d2 0x1e5417f81450292))) (q (q (w 0x23e447b86b50e12 0x1bac37889a10d2a 0x22ac4bc834f142a 0x226446c811d0bde) (w 0xb5a2aec2bf0fc2 0xbfc0a281490046 0x23dc47c82bf024e 0x1e5437886b50dd6)) (q (w 0xd7c1b282830d2a 0x2cca16bc9a10e12 0xcac06f84970a1a 0x18be23c843917b6) (w 0x226446c82d71429 0x312c40942d78fc2 0x114c26b83e90236 0x14342838b33168e)))) (q (q (q (w 0x11e421c832b0c5e 0x77c2ae82d71156 0x117c0c7822505a2 0xec10281f710f2) (w 0x15fc01dc8df011e 0x125c2038b46811f 0x63e21c847308e2 0x8162b1840d08d9)) (q (w 0x2fe2071c5fb01c5 0x131400842d79b7a 0xe6c55d445f89ae 0x18be2648d9a8abb) (w 0x2ff231ec2670c89 0xd2c14a4659887a 0x7d41ed42958556 0x77c01d8e2510c6))) (q (q (w 0x354a01dc08f1096 0xbfc34886cd1afa 0x49c17e834f0696 0x49403382aa811f) (w 0x1b7c34886870dca 0x19e1b2835f0506 0x64201dc03b10f1 0x6e414b46b982d6)) (q (w 0x6442358198852f 0x1b7e27980a288d7 0x1ba621186770a59 0x1de434a88ff1419) (w 0x141c5a346fb8f02 0x1d6626284548e4b 0x34f23aec3830089 0x41422a48138216)))))) (q (q (q (q (q (w 0x98c16c4899887a 0x14f40c68af29193 0xafc0778a36831b 0x27cc1fd8650932f) (w 0x3ac027892714a2 0x38425b87070056 0xc8c1af8a35146e 0x265c30b82bf13c6)) (q (w 0x15bc46649bf86a2 0xe442849cb9186 0x204c61c816508aa 0x2d62428c1c7099a) (w 0x4d423849d38cde 0xef41e384dc94a3 0x10041ef8d2694af 0x25f422a4abb892e))) (q (q (w 0x2792593c4a9096a 0x10a448b49e586fe 0x377248bc5310a6e 0x276c19188630946) (w 0x349c430849b13a2 0x10a455d84231b0e 0x12a46c788330282 0x2d4624481c1122e)) (q (w 0x5044ed8c2713e5 0x218426f886313a2 0x2d446f88dab137a 0x70424489170952) (w 0x2aa45fc44898cee 0x26f65f8893e922f 0x20cc22b838311d1 0x23a62438d7f1352)))) (q (q (q (w 0x10e416b853f1889 0x122442a88e90bfa 0x35fc00584871352 0x14fe51283348913) (w 0x2182474cd0710c1 0x15bc42c495192a2 0x21844a88487066a 0x23a642b88e910a6)) (q (w 0x2a3456a49519a1e 0x254426c899d0b96 0x23a443086650c46 0x23a6240830c8b97) (w 0x1f224a8c29904bd 0x894302894d12ee 0x2b5654c8860951b 0x72c42c86710a7d))) (q (q (w 0x2a3442c41cb90c2 0x2b540e58e7d109a 0x72e2e5886310c2 0x21840e589fb10a5) (w 0x26c2158c108397 0x1acc38f83b28a7f 0x1ace5c585ce8b97 0x1c7e2108a951c09)) (q (w 0x11cc09f813d18d9 0x2a36005811a88e7 0x218254ac4a11765 0x72e0e588550ffe) (w 0x17a42f3827b12a1 0x2b7462245e7863a 0x2b562158d2692a3 0x349a2c8c4e70b21))))) (q (q (q (q (w 0x35422a4add9866 0x1da456e84bd0dbe 0x157441983551796 0x38c443e857f0a7a) (w 0x180a56ec43908ee 0x35406c846f093e 0x63c06e860281b3 0x36422a84570936)) (q (w 0x312a06ec53d0872 0x349c0c7cb470b3e 0x2f2c3b480dd062a 0x15fc29e883306aa) (w 0x52224fc8051c62 0x127c43e45f58bea 0x5cc07184a6893f 0x113c2258b470a0e))) (q (q (w 0x40c3f440e38872 0x18d425484b508b2 0x181c30b877911fe 0x24c42a488610b26) (w 0x15cc2bc843901c6 0x2f2c3b4813d062a 0x14f42bf883306aa 0x38e24f887d1c62)) (q (w 0x218a24fca6d1b7d 0x1da4432849f01c6 0x14f441983551796 0x2014718887d0afe) (w 0x2b7442a40e38872 0x3406e40e381c6 0xe6420283a486ab 0x1c403586808733)))) (q (q (q (w 0x38c4579887c893f 0x100e4ce840307fe 0x21f66858c0f1551 0x218c498c617133d) (w 0x20142bf88331c4e 0x100c4308abb0952 0x105460f44039c62 0x100e20188550952)) (q (w 0x6ba051c1390145 0x149c30548338152 0x100c42f88550a4a 0x12a4517851e8a4b) (w 0x2aec24d865f0692 0x213224dc525082a 0x218c293c4a90646 0x100c42f81cb0936))) (q (q (w 0x2fc013814a8937 0x276c306402780da 0x1d2c49381cb140a 0x28e24080a280db) (w 0xf7c24d84271a4d 0xd240c4894c817f 0x1c44431893b0b72 0x126c693875700da)) (q (w 0x100c42f83df0a4a 0x12a420a851f0f92 0x2fc3d6406d8a4a 0x10e4236406d80da) (w 0x121c0368853017f 0x100c42f8abb0f92 0xf7c24d8d2707fe 0x2fe23c80be80db))))))) (q (q (q (q (q (q (w 0x24ec03583491d11 0x218c0a281490046 0x13740bc8c31024e 0x23dc3ab86b70dfe) (w 0x12a428f874b124e 0x2fc429806d082a 0x126c55d8d2707fe 0x18c41ef85250a2a)) (q (w 0x2134201885f0396 0x11b6472898a80db 0x72a24dcd1d10b1 0x19ac43185258a4e) (w 0x1b6201885f00da 0x100e283850d1a4d 0x2d322dcc0af1a4d 0x31249dc5c10a16))) (q (q (w 0x1b4298499d80f2 0xe84238406d8a6a 0x238c439872894db 0x2bd2439c4e70b66) (w 0x43c5004abb821e 0x26ce08589b29403 0xdca4b3c11512cd 0x2fc476832b01aa)) (q (w 0x249c4b8884c95bb 0x72c30b851b0e96 0x33ac4b38a5695eb 0x18c457a84df11da) (w 0x28fc33b88550396 0x4f41b94b4d8952 0x201405f88ed0656 0x37c22b83830806)))) (q (q (q (w 0x2d3624d8439169a 0x114c56e837f0805 0x126c5a68c7d17b6 0x29b2201c439100a) (w 0x2d4621c8b4d827e 0x259c3f484b515e9 0x19dc42a81cb16a2 0x100e26f8403147e)) (q (w 0x100c56e852718f9 0x100e0e58439100a 0x10e4201852508a9 0x14962628a7c8807) (w 0x217a293c0131519 0x100e201896781c6 0x2d6a53ec4c51b39 0x5cc5854a8d97ae))) (q (q (w 0x100c23c896695eb 0x259e1c18b668807 0x27fa585c6671819 0x188c32f8b090532) (w 0x31f456e8bda93ff 0x27fa5acc43908f2 0x4fc2524b618cce 0x2e8e24f8728894b)) (q (w 0x100c5dfc9f510c5 0xd440c44beb88f2 0x2fc6658845497df 0x2ff6424830b0fbd) (w 0x13b446b83d90e01 0x301c32886370c72 0x1a544938795194e 0x2c1a603c6170dd6))))) (q (q (q (q (w 0x9bc7304b0789ce 0x944ca4c0d863a 0x1fc2613c68f01e2 0x3402619c7d101de) (w 0x75466d83bd07fe 0x31142ff8c15055e 0x2f8261cc3071486 0xfb25f0caa9080e)) (q (w 0x1a62653c381012e 0x41417744438886 0x17442e9852c8d33 0x181c3bd8a28995b) (w 0x171c73680169453 0x34065a3854899cb 0x2d1c6808aa51111 0xdbc6884aa58a7a))) (q (q (w 0x1d9c36c869106da 0xa141ec82670b6e 0x18dc59b83fb091e 0x194c328835d15da) (w 0x1a5449387090f2a 0x185c31886eb1342 0xfec24789ee86db 0xd743298651050a)) (q (w 0x1ddc49387810e22 0x18dc1ec8631166e 0x1de447f8aed0c2e 0x12f42648d2c86df) (w 0x1b6608287ec8ca7 0x18ec14183d31315 0x317459f836506be 0x1e0437f8a688ecf)))) (q (q (q (w 0x1a023f6c77711ee 0x1d0a534c06f00d2 0x344c7234743826e 0x15cc5354d078c9a) (w 0x2f0a687c57914d7 0x193468741c98392 0x146c54e851c9787 0x354c17f4a9d87a2)) (q (w 0xe6c4da4d1185fa 0xd7413386369a3b 0x353e2818d4e9a7b 0x1b62051c5070145) (w 0x46457f46d98222 0x2e1e3338b8695ff 0x29426a9c43f1cfd 0x10e47104a518882))) (q (q (w 0x26ce24289b29afb 0x1a292c43b0a49 0x4543ae40079b62 0x8161cd82048ebb) (w 0x2e3a2f3cc0d0bcd 0xe242a24b8f8b0a 0x151672988228713 0x336a039c2a900e5)) (q (w 0xb9c3254823849e 0x192e1a78af885cf 0x2eea2f8c1230be1 0x2cec3b34af99676) (w 0x2cee2b988cc8ecf 0x202c23582730331 0x49c15f8a4a84e7 0x19bc314892288d7)))))) (q (q (q (q (q (w 0x130427b8d3a9247 0x2eee2c98bac8983 0x336e4598d030775 0x159269dc5031c4d) (w 0xa362fb8a47051a 0x21226bfc5730fed 0x93c5734d878afe 0x1864247863895cf)) (q (w 0xe0c4448dda9b1f 0xe7c3c84d9b83fa 0x1e4629e8543002e 0x315a6cec4fb0175) (w 0x108c2974c578cea 0xd443b989e69b57 0x176e08185da9b63 0x36f627e8def1595))) (q (q (w 0x23726e7c0c71091 0x13dc7044dd79b0e 0x37762b788c289ef 0x29fe28a8a7f138d) (w 0x279a6f7c5771199 0x21f26f8c5650b62 0xd2c0254df7891a 0x35da025c24b048e)) (q (w 0x1c446574247890a 0x1d5c583424b8dfe 0x2512657c6ad0d6e 0x16ec4a849459696) (w 0x142432f49518cd6 0x31244704d778c52 0xc143c788809c13 0x2b223c7ca6f11ba)))) (q (q (q (w 0x2b2668d8abb0c02 0x361a710c15f02ca 0x1f344404e278f1e 0x1fb2714cd871ae6) (w 0xb5c23a47ed8092 0x361a723c43f0a0e 0x361e18488dd060a 0x393621d84bd1279)) (q (w 0x57a147c28f0575 0x4440e082471592 0x91e6c388b7090a 0xc140b282fb1ae5) (w 0x44471042bb8222 0x2b261848dd685f7 0x389a15dc2bb05f6 0xbee08882bb0372))) (q (q (w 0x44455d803718cd 0xbec30888dc806f 0x6e4088878f1592 0x38a40ad42bb8576) (w 0xaec2438dd685f7 0x237408882fa8f1f 0x6e46c382bb090e 0xe043008dcc85f7)) (q (w 0x346c17d4abb86f6 0x361c26b878f1576 0x121c46e81111c4e 0x4447134abb8576) (w 0x2b2615d848711ba 0x17ec32a85cd1a45 0x346c5c4837b11c2 0x23dc49382fb023a))))) (q (q (q (w 0xaec23d88a9048e 0x4443c78d291576 0x237464e8d871592 0x91e43b82bb090e) (w 0x1d0a0c4c7110311 0x13645be42bb837e 0x173603b868285f7 0x1a0e0a28e510295)) (q (w 0x1b23a1c4e7135d 0x1b6337862f0f52 0x3823c7c4e70d51 0x49c70f47a9858a) (w 0x2aee2a98810935f 0x23e447b8abd05f9 0x2b261c0845a957b 0x2b3a158c2b70561))) (w 0x2b745d94acf837a 0xadd8872 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,9445872514449094074537),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,153933305790469),(19,84634842762101855451463685),(24,128450877253388956818538501),(25,515044718533180521813973803150),(27,7969822201690033561733),(29,17047003262),(31,136903627415685),(32,7969880750134456926341),(34,59243416400319521383055493),(37,4464409335852402155542),(40,103374594981762691779411975),(41,120411020517526),(45,117661570228367),(51,435607954788804544791999896000321412022276),(52,1261055727171215367),(54,9408852906267366391860),(55,1261030437598470149),(57,279245718563242001),(69,120960708944025),(70,15385147562957692182545),(71,465557791212017646649586086181093417222169),(72,17114800353),(81,136903896260761),(85,1153060607324987597),(88,837764099563708551),(89,1013423726082072711),(92,4685968444013859700798),(93,999917878962176135),(95,136904097587398),(96,11437553330685045284889),(98,7674566190327542120583),(99,16979533911),(108,68312389455026564260602003),(109,972895731106242695),(110,571997517233665424536315781252),(111,118761350340756),(112,34088551858198),(113,118209580572724),(123,17114833071),(128,118209647976595),(131,55616491367525793297211525),(134,28317776298909169624835092882556359134184931999748),(150,846779399837820634627183788036),(151,51509329287318229683920247373133037572),(152,25994340335139282386731012),(163,1261055726097432583),(166,1121523314164293729),(169,262472306053458114634320543810),(171,39715372177734632494682946962027888777),(180,3209981195944441618440),(187,169333045501988),(193,1153052360249286825),(194,1040457422433755271),(195,66526963810384),(196,238048428498961),(198,1121527164602982526),(199,1040457422635385037),(205,972895731106570390),(228,9408852909568585605265),(229,136901278269492),(230,193520556802065),(231,1130472232456798237),(232,139103322087600),(233,139103322169492),(234,127006881996969),(237,16778936483),(245,10773348923201055662084),(255,810742502202318980),(256,1026915284316102788),(257,14905446627756126642193),(258,8523413694331284504783),(260,2150098843603716459575852614696964),(261,3210102794234831904775),(263,31133049903827740552192025),(265,10847144907794660253702),(266,10847144912193109417990),(271,1031448573240713380),(272,126455515512999),(273,126455515504774),(276,120960775921797),(278,1000345016164209719624771862536),(281,999917328870719511),(291,138550613057660),(293,15975159621249495539749),(294,38085074311363111413989420),(297,1040433780048076967),(300,38387896242242555199545369),(302,623997043697225914418342690969),(303,102266259734690),(312,140753461969069),(313,623988277361495025147052269716),(315,16711950489),(316,4685909891718528278553),(323,76473081297118850762317849),(325,15237474527328594223126),(326,77078282337941328869294242),(327,860284847150923920),(329,311992929939422362203222278210),(330,262462330939522098469628346384),(331,999920074092650643),(344,102266460979345),(349,828746454008995975),(359,102266662445202),(363,1040455772025454743),(365,26389956968456),(367,53332622934064),(371,633901773380099974109601497269),(372,32038674262801896899411984),(378,69521425955105635693084806),(380,1927609366165757972),(381,1139528916379541661),(385,136903627669652),(393,136351858229289),(394,127008962699471),(396,155039394127890),(397,15237560078127449128986),(400,1135011021490192539),(401,69827377725495),(405,136904097587350),(406,124258908332187),(410,1139537711398584407),(412,1153060607593193645),(415,139103590686889),(417,138551150149788),(419,940927525594581006408802017330),(426,69823915677937673893593235),(429,139654017310906),(432,436900846270660656),(435,80273342496835),(436,77380661308244735987212496),(437,1540300898059345987),(438,11400659863431501299765),(439,13909417057456000352318),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,828761849185247365),(446,1459221259950268420),(450,125358017388676),(452,53332153065494),(458,262474421489161483201370275844),(460,77077507502626044578029774),(465,7674552683927042113669),(466,126457663250566),(467,126458200121478),(468,139653412798585),(471,3579060206899621445640),(474,140204712960220),(475,572025880273731639),(476,115457101791187840623108118),(477,15053020595190753755202),(479,923326993851793540),(481,154484940881940),(482,932334193106534532),(484,123709488234653),(485,986377388634980484),(486,119860593524899),(488,193520556818509),(493,139653278580857),(496,125909249695949),(497,1153060606586691772),(499,7564052382712339865754),(501,3407993),(506,14094897809210108289103),(507,21475205137),(508,115465033918169381509677135),(510,128452427041132916653998094),(513,118209580621876),(514,999919528296767623),(520,1076487318427402390),(521,127008023109777),(526,15301812278),(527,1585335794821341201),(530,77379554490089513927573649),(539,1801489334743490578),(545,1017933924859789459),(550,139103523110999),(559,121509860581509),(561,139649251532840),(564,25994340200031293565616132),(565,589329282504243935254789136409),(566,3813571725788089097428966604677465285943738412),(569,8523395679932774629508),(580,75264155477504775639171124),(582,1148554809681158351),(584,101716101103669),(586,1013428677844287638),(589,126459139489844),(590,8006774238283755307172),(591,1787965337627672585),(592,6641530511650326749316),(593,1153061709118496990),(594,999917328870793351),(604,551314261484843848226273820464185927213077),(605,307041169708493860410606764060),(608,1153045214363517085),(611,139102919516317),(616,9445746397714998100125),(617,77682818994189793674821800),(621,8523224517304988532871),(631,14093884495994609393686),(632,3726481016211514793992),(635,1153045214363582624),(649,42207532655818064223487422742362464392),(658,137453853434013),(659,810733705035423879),(660,1121514516796211352),(661,9445804952206936891567),(668,139104932790398),(671,923334141617086609),(673,125909249663172),(674,14648255077280829849604),(675,71637304308265030409142420),(686,8523409190731657134287),(687,140203706269883),(688,15369609379),(691,1130534363857469606),(693,10330568524685056909337),(698,126454038732824),(701,71946534327728328598774704618162470952),(707,227056332455986),(709,38388006882169101574660118),(710,32947139744644019507281964),(711,1338760365869130634451910846971913),(712,38388006895679900456771609),(717,1639370194458083372),(727,1135037413527748780),(731,1648378493358686254),(732,8043699249427126542388),(741,1265555480454397960),(742,3579091739244912386068),(743,1144045712428351662),(749,120960775856275),(754,2029367048981818032136),(755,1153035866635477154),(759,1144032512986611838),(760,463901001544572935),(762,66522131382280),(775,89168609670513698986409990),(784,139102650605721),(791,1153045214162165920),(798,8121065517),(800,1033125767164584837124),(802,991280),(805,66524144853014),(807,123314344747334449559617602),(809,1013431426019033128),(810,17114554525),(811,53332488618032),(812,118760410620051),(820,207266331443308),(822,999917878962151559),(825,139104932864184),(829,1751936540138848260),(830,125908243038405),(831,1071983720075542734),(832,1787965337157812228),(833,123622995624126564679229460),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(837,7748447747163028619411),(838,247727118509875222),(839,1261037034399662085),(840,1769972931565568044),(841,4685936918815998140457),(842,3547445),(843,125354795540508),(844,846776247694688403),(847,3547409),(849,3252501),(851,3318037),(852,4686035996358532849689),(853,140202833838225),(856,3579091736498750930966),(857,628945781760990156851004973196),(858,3514649),(859,3547417),(860,8117288054694178087052),(862,2629917),(863,3394439627832545198100),(864,3514653),(865,3547421),(866,14315123785353289572356),(867,3219749),(868,3252517),(871,3252519),(872,124830113842996195069714457),(873,3350823),(874,3547433),(875,14352044320389790793794),(876,99515802632216),(877,1783483730447679532),(878,14794766178158820032578),(879,1013430327178879126),(880,1842030525603495980),(883,169328750534676),(884,9187491980684071469263),(886,7674624745369370738828),(887,169882936098908),(889,6247244621162274576897000062631940),(890,1031445275443626117),(892,4685909891718528278550),(893,13909876463652198326292),(895,3547447),(896,14942340130748496445506),(897,1148548762098712766),(898,1335320),(904,3547457),(905,77379554481079015601078406),(908,1026940575633997924),(910,3449161),(911,436899743067701265),(912,3514697),(914,1031446924644434117),(915,80273342496875),(916,14610298737421724516418),(917,756685010740740136),(918,1026900988382969956),(919,1134987379439861884),(920,1143994578694602878),(921,963850593599782998),(922,80273342496822),(923,176478126571537),(925,34088551882790),(926,828761849185206425),(927,3514711),(929,14093884498192760496175),(930,1035908187637710950),(931,21475172369),(932,684627416702812184),(937,1540298698834763846),(938,1008886589873487968),(940,986407079744086164),(941,123709958054086),(942,8449347462419258081413),(944,210015244632123),(947,940931148534558578333876600898),(948,810728206269186100),(950,17114521753),(951,657604719426961424),(952,1860053722890649650),(953,3137598),(954,140754468692184),(957,3121529),(958,3449113),(961,1157556511243518116),(962,1117012568181407864),(963,1387164214124494889),(964,3121273),(966,1878069770264682516),(967,4686035998007800291353),(968,1040457422635303047),(971,3137845),(972,1153052361860325581),(978,88520953921552),(979,140204444541154),(980,34088820334614),(984,21475876919),(985,122414069709916001290829830),(993,140204444541157),(998,1031423831812808851),(999,9408969982265559056532),(1005,126457663250575),(1009,17114800281),(1010,8449437547607555735699),(1014,1697904891965546503),(1015,1076430136238653488),(1023,16980582625),(1025,1148541614803321039),(1027,15053034108739421585474),(1029,98967322140813),(1030,756688860038086696),(1031,140204712960188),(1032,1035926876180766772),(1033,123708212748441),(1035,170977615298596),(1037,1062976521022185689),(1038,15503900835),(1039,71946615422695656987404639681611186180),(1040,17114554531),(1041,8523359645636117258409),(1042,9445746397716005191887),(1043,1148557009912176828),(1045,138003474841748),(1047,66498889887485050399801476),(1049,8191075029339883053191),(1052,76170591772475986719899784),(1058,124830113842983000930181145),(1064,68010047175514136018886804),(1070,17614096554156082120614521895129235460),(1074,125909249401001),(1075,125358822563987),(1081,3813600310836321025920709897248486133677998084),(1086,1148544913942167758),(1088,138553766936697),(1090,193520556818449),(1092,127008962543780),(1093,127008962355364),(1094,1031448574045749397),(1095,1153060608666992797),(1097,1116972980930379896),(1098,103374594981762691779313686),(1099,29140413972516),(1100,120960776052883),(1101,169328750534692),(1106,14093884496543895789647),(1113,15089828501747556081668),(1119,208915598770235),(1124,1387137825576951828),(1129,262474118076930293647676858374),(1131,1819524075560099884),(1133,314468810091802611547632033836),(1137,1540287703718486098),(1138,12618036870511105556559),(1139,2892057),(1140,9187455948036412702888),(1141,756688860172288040),(1142,136904097587335),(1143,1720444885033271358),(1144,4685909891719534927897),(1145,3468379737509561810964),(1146,3468379737509561810952),(1147,3383639),(1148,3383607),(1149,2287643984011888607240),(1150,2287643992258225815572),(1151,3416445),(1152,563009333559525456),(1153,1589839396126687324),(1154,4612235513113774637133),(1155,7564052382712138514580),(1156,68010194893606654997430422),(1157,1720444882952609847),(1158,1261055728110739476),(1159,1153061709319880919),(1160,423386195406520339),(1161,1860056471401062422),(1162,103374595022295088895549462),(1163,8523413693231168553094),(1164,1540282755446104086),(1165,62870636653085369849487502),(1166,138003475005588),(1167,9445872506202152960148),(1168,1396149973036736534),(1169,140203236532443),(1170,7563957791726800871560),(1171,3383679),(1172,210564866326636),(1173,53332488298513),(1174,1387137825643929625),(1175,1387154318519672857),(1176,69827377963100),(1177,136903694655657),(1178,8302007711855222661255),(1179,3416349),(1180,2892061),(1181,140204712845519),(1182,1013430876531761305),(1183,68727664902206),(1184,136903694655641),(1185,977373488384573480),(1186,421967749342211455522458759613479662010372),(1187,3579091739247999860758),(1188,3137889),(1189,210562987049040),(1190,833250051756556328),(1191,9445881510652762488994),(1192,1148554809680838753),(1193,1153061708178972880),(1194,210560168140820),(1195,139103590695108),(1196,1139547610426417249),(1197,3579091739247999860806),(1198,9408654724793481052317),(1199,3514721),(1200,2892097),(1201,176478126587984),(1202,3726521555206640369705),(1203,1031445275376517253),(1204,140204444491992),(1205,2892085),(1206,9445881522749269713084),(1207,520014102812356786808349774545902649942038),(1208,1720444884831944759),(1209,9408654726442077364369),(1210,3137857),(1211,4685936918815998140441),(1212,391847256133115929),(1213,1143993478645817425),(1214,84122639171612),(1215,8191061518541202309262),(1216,1387138925356941332),(1217,756688860037414952),(1218,2150175605558518093897895155974188),(1219,1819630179841818665),(1220,1365185175439622160390),(1221,262470492037476332793191841836),(1222,103366442524819),(1223,120960373522453),(1224,140754602811567),(1225,66524010659876),(1226,544965795038658580),(1227,279253417023741977),(1228,12618036868861837647879),(1229,140754468380829),(1230,7674566194725924208775),(1231,68727665008732),(1232,3416373),(1233,125358687567913),(1234,9371909852130196578344),(1235,14942159953224739758086),(1236,136903694557337),(1237,140204713124024),(1238,140754199945385),(1239,1445703312832929799),(1240,968389378672681031),(1241,1013396238090027144),(1242,123709488152729),(1243,1720444883154198590),(1244,1153060608801546448),(1245,77380587521269540660576461),(1246,563009331210412054),(1247,4686036002953455116317),(1248,15839568035),(1249,8781681617762845589669),(1250,1040455772763971782),(1251,17181909217),(1252,10478313637148706897932),(1253,138553902006396),(1254,37783433305389451108917273),(1255,1711437685778554909),(1256,136904298659993),(1257,1148544913673683120),(1258,4686035995256873697318),(1259,990895282853224595),(1260,12618144956902162350131),(1261,1121498015665127448),(1262,138549740404837),(1263,1396185707164614694),(1264,3375166),(1265,69822679760934),(1266,1031448024223162516),(1267,1720444884832075831),(1268,628941247698974383220416757902),(1269,16980582616),(1270,95668787273862),(1271,274854729019115366590001463342),(1272,1540282755445891091),(1273,1720444885033271351),(1274,17114800344),(1275,3449175),(1276,14647106643980540108804),(1277,16980582615),(1278,175930383720496),(1279,9445881522747390787746),(1280,990910675546087557),(1281,1126024165750956179),(1282,14093884498192760496183),(1283,1139514621721690274),(1284,115461875015701),(1285,1585335794821480539),(1286,114859317089171251877290004),(1287,8707894651362471149736),(1288,563017030140936284),(1289,563017030140919888),(1290,169328482099236),(1291,1139536614974398628),(1292,1396149973036736550),(1293,1139514621251829917),(1294,14499618258134516482092),(1295,4686022487209388245054),(1296,9371945884229978734734),(1297,139653278580777),(1298,17181909145),(1299,118761685811348),(1300,572025880273846364),(1301,1396185707164639270),(1302,2576128490155799620174094440710188),(1303,2891838),(1304,53332622934078),(1305,563017030140674077),(1306,34088417640484),(1307,34088417640468),(1308,9445804942310728138925),(1309,188572754493532),(1310,140753461944496),(1311,17181909207),(1312,1855552871975321687),(1313,16711868600),(1314,936844940499099784),(1315,1148555905367113890),(1316,69822679785510),(1317,589329282504243935254789111830),(1318,127008962560166),(1319,122060287959190),(1320,972895730300821651),(1321,66497856833787026402869393),(1322,16711614617),(1323,1135030266232430748),(1324,76473265944715673285705885),(1325,76170591758970140002320532),(1326,9408839379524223475862),(1327,1017933926738911410),(1328,115457101795687044351639596),(1329,572025878663102551),(1330,139104932782233),(1331,1071983720075215016),(1332,983009019209995691254937231378),(1333,89618654371940),(1334,8523368657784918950023),(1335,16711491737),(1336,851279847053607069),(1337,1139547060468113449),(1338,801727055402270867),(1339,139649252048997),(1340,139653278924926),(1341,141303955308668),(1342,986376289861664908),(1343,138555177050236),(1344,139103590695076),(1345,2531609),(1346,7674638254518985392264),(1347,8117553784115428565140),(1348,828761849185280148),(1349,2695449),(1350,980554901272097694701622673437),(1351,126458870407264),(1352,981897982155882520),(1353,92368640614409),(1354,564565947656835839992481898628),(1355,84122774044726),(1356,16980582584),(1357,1720444882952634419),(1358,7139717697535322645810782765695020),(1359,99516138307731),(1360,140203706245310),(1361,2629913),(1362,571997517196726894896272965764),(1363,1153061709319880894),(1364,117661570228358),(1365,1540282755714834454),(1366,1013430327178821792),(1367,1396146124611698710),(1368,6936696433977169444957),(1369,118761349423125),(1370,1139547610896007344),(1371,125909249327237),(1372,1589839394112970772),(1373,810704563614572596),(1374,15237402456538739040278),(1375,153934379556886),(1376,226502146990102),(1377,1013430327178879174),(1378,1153061709118447806),(1379,15237433991081979469849),(1380,990910679035838597),(1381,9445746394417134698656),(1382,9445746394417134690464),(1383,9445746394416664912029),(1384,1040455223477985427),(1385,123709958054038),(1386,8043721781721263382580),(1387,127008760733831),(1388,8191210148874247389319),(1389,972892981387763865),(1390,75264044986226156642779268),(1391,1022420481855627428),(1392,1022418282630906004),(1393,118210654806169),(1394,62870636617056572025143429),(1395,138551150108828),(1396,126459139768406),(1397,1148557009912316094),(1398,208915733127260),(1399,8781650092566125265041),(1400,1139534415280095380),(1401,130857387729094),(1402,986406527840714899),(1403,1720444885033402430),(1404,14611532850166615474222),(1405,9445881505702812680354),(1406,93701196901639459355156502),(1407,125906430894213),(1408,9445881505701738938530),(1409,14647012062339038109700),(1410,140754199945369),(1411,15238595941778422685775),(1412,77380587633858430155210914),(1413,17114833101),(1414,1396163717401862163),(1415,1396149973036507155),(1416,1585336894333083677),(1417,77078171589914098054824056),(1418,1396161518378606614),(1419,193520556802125),(1420,125358687854678),(1421,19949194611137382822494212),(1422,108313439338637),(1423,15436415097),(1424,140753327489105),(1425,990910679371653277),(1426,1139529467074879645),(1427,65289742580820402420555828),(1428,990910679371653253),(1429,1117015317564457080),(1430,8707894651362471116941),(1431,9372085527155850346583),(1432,11437373169107428777991),(1433,1144034165945630846),(1434,1035947775090065607),(1435,25503432811),(1436,68916889231285583149793437),(1437,138553901154425),(1438,972895730905170070),(1439,208915598639163),(1440,9150580475938179620984),(1441,1117010915222388856),(1442,1720444884831576111),(1443,125908712800453),(1444,15385147558008279416877),(1445,1396172513025081391),(1446,1040450275608510599),(1447,140204712902846),(1448,127008090284167),(1449,1139548160517742812),(1450,66522131365896),(1451,1135029716073300092),(1452,1121518367771648162),(1453,980554901272097694702830632989),(1454,140204713124047),(1455,11363649242107861958661),(1456,1148557008100360354),(1457,63473212927221098099327446318045315116),(1458,9445872513349582553256),(1459,120960709066900),(1460,1711436586065633325),(1461,21475876923),(1462,19949194611138482535448580),(1463,108312969494662),(1464,1148544913740849359),(1465,1711436584051941421),(1466,1148555359436914878),(1467,762603104460553606615871422470),(1468,9445881514501254799550),(1469,140203236311206),(1471,14093884496543492988990),(1472,193522435891277),(1473,1040453574143393927),(1474,13909236889828251287559),(1475,140204712624301),(1477,932341890627543180),(1478,269902968788186869195566759980),(1479,4095636594410358423596),(1480,1139534415279980692),(1481,15089733919008555704326),(1482,1153060609606852828),(1483,1012731970867714610003559235590),(1484,139103321718937),(1485,140204712566957),(1486,981902380337037398),(1487,69827176415294),(1488,136354743648297),(1489,262470492037476332790977019913),(1490,563017030140936221),(1491,2302014),(1492,34086538346504),(1493,69827377741886),(1494,208915733127276),(1495,1033125766064871882756),(1496,1720480069539577939),(1497,1026939476390346884),(1498,1033125766064871907334),(1499,2535563673064448460006931931799569),(1500,34086538362900),(1501,208923115118717),(1502,122105418738546643587923990),(1503,1121515066551681076),(1504,15301263401),(1505,17114095737),(1506,8412706209390170570900),(1507,8412697201091672653972),(1508,17114800343),(1509,127008962322565),(1510,1148554809681100897),(1511,9445881514501657575622),(1512,1153061707238965410),(1513,77380661294716892325626013),(1514,14610298722576773791788),(1515,119688342092277903713206338),(1516,127008023109798),(1517,136903963369620),(1518,3456759802610970293228846808983953707041439748),(1519,16711950552),(1520,9408965495159814340742),(1521,1585335794821480477),(1522,6936804533563708219540),(1523,12987660880249826844766),(1524,3579091732647842619412),(1525,136903627538484),(1526,66522131382292),(1527,1441221703438245905),(1528,8117513229725864738840),(1529,4612122901679794528278),(1530,896315842521899142),(1531,1265581320588156950),(1532,1040455772025454726),(1533,15436906723),(1534,9298280511169976664088),(1535,140204443983974),(1536,1144052860663341242),(1537,193529013477473),(1538,4686022494356415168604),(1539,765085332285319247030309634092),(1540,9445881514500113580177),(1541,66498484090639526938181777),(1542,105016045478050),(1543,140203236565127),(1544,936844940499099788),(1545,1540282755446136851),(1546,6789217068525882196125),(1547,125350097264665),(1548,6493974569610130817159),(1549,15302197369),(1550,139103724937380),(1551,66526963794000),(1552,136354744041512),(1553,3800466180031243804754),(1554,7674638256168252850309),(1555,10330721647072387473413),(1556,4686035998008270110749),(1557,2621631),(1558,563003286044246099),(1559,8486475169637499846790),(1560,115465033918153988346667033),(1561,7895909108658213396501),(1562,130307430326404),(1563,1711436584656273485),(1564,343046002905460259560323355973024113467489),(1565,4612122919274464075798),(1566,8449491592453157101716),(1567,1477290084553752584),(1568,120960977502356),(1569,125909249466541),(1570,1121527164602957921),(1571,129757876101284),(1572,17114800312),(1573,129757876101316),(1574,118761685827734),(1575,815243901531111464),(1576,1121527164602982497),(1577,56826646987983072070380302455355416580),(1578,123709488013469),(1579,139104060448956),(1580,3579091739248268337174),(1581,563003285842878486),(1582,1711543788650594349),(1583,139103590449315),(1584,1540278906014343187),(1585,12617964804669589348377),(1586,9298010288047657279635),(1587,950360688592978068),(1588,1153061707440578750),(1589,1540287703248216083),(1590,67103352950414751847989380),(1591,9371914347487110922366),(1592,1139536614974202029),(1593,544969643463712790),(1594,1126026915805282482),(1595,169328482099220),(1596,1540287703248683030),(1597,1396163716931960851),(1598,120960776290437),(1599,8412706204991989383300),(1600,1148555359436914863),(1601,139100570427549),(1602,1008890439305035872),(1603,9408979010358152020125),(1604,16711950551),(1605,1400689311288770615),(1606,2040033),(1607,12655038445049581330454),(1608,1148557009912447198),(1609,14093884498193632993367),(1610,16711590041),(1611,1585335794821365789),(1612,140754602934447),(1613,15237906891035434999890),(1615,139103322169540),(1616,571987392802979862),(1617,1153045214430691535),(1618,1396185707164614678),(1619,8707854109071897665669),(1620,2576128491667288936085707345477676),(1621,124809335308436),(1622,8818611144054810575064),(1623,1265581320789745743),(1624,119305065381912),(1625,136903760986136),(1626,252559716987521837668862312452),(1627,1148541614534819993),(1628,140754602811582),(1629,126457864577158),(1630,9334863232799689334808),(1631,1396185707164639254),(1632,1139548160517439645),(1633,65894242622850078675615876),(1634,139104127328388),(1635,6247229765881803170348101124898822),(1636,8523817015),(1637,1153061709051388094),(1638,1153061709051387967),(1639,16980385945),(1640,14093884489946423287870),(1641,153933305790481),(1642,1008926177124515936),(1643,262470492037476332790507159556),(1644,1819630178432114729),(1645,63140865323839464507713281792051175428),(1646,1010196854899879905402200621122),(1647,119687567288493311217205314),(1648,11437373172956055117849),(1649,15301812327),(1650,77077839584555615481380999),(1651,130857387704455),(1652,93695846661227923003334678),(1653,1121522765952377038),(1654,66524144902164),(1655,15237433991081509568537),(1656,3800421121490753363990),(1657,846844681832268992830538719254),(1658,76472675441733133644497041),(1659,4685909891719534927894),(1660,71939609054679745840750600),(1661,13909236883231651323929),(1662,139103322169477),(1663,2150158270771006118244577152786476),(1664,1062975421309206734),(1665,25502392427),(1666,15237582618667923464254),(1667,140204712419449),(1668,1153061709319823535),(1669,140203236565190),(1670,1711436585126035507),(1671,10939777145),(1672,767611684168060962188527058950),(1673,15503483006),(1674,140203236565158),(1675,1153060608197492942),(1676,51682885181447),(1678,1040455223410811033),(1679,1819512527802261548),(1680,119860593524790),(1682,1035947774888738918),(1683,981897982156111924),(1684,6789217066326523355284),(1685,125907236135081),(1686,981897982156013608),(1687,1026938374059638809),(1688,1040457421158785193),(1689,140200551743650),(1690,53175367061162517051377537936527605766),(1691,1878069770264682532),(1692,1540278906819895303),(1693,1148544913673363618),(1694,14020966716627682312237),(1695,139103120875677),(1696,756693258352263196),(1697,6494042131851214160008),(1698,102266461036706),(1699,136349642727448),(1700,169328347611155),(1701,77380587633858429484122274),(1702,1148555359436939486),(1703,140202699489376),(1704,1387164214124494893),(1705,1013430327178879111),(1706,93702598165064096694992915),(1707,1035951066040688711),(1708,9445746397716005118112),(1709,1720550988039798831),(1710,1860056473280561207),(1711,1040455773099180166),(1712,1139528365549494324),(1713,1116971880478351369),(1714,1116976830361927800),(1715,127008761045158),(1716,1117016417612955768),(1717,136354877866085),(1718,1148554259388268664),(1719,1139548160047980764),(1720,9371945885879246176398),(1722,55617266207344130883035289),(1723,140754602909886),(1724,140204444410009),(1725,9445872497403442348194),(1726,123709488136340),(1727,126454307168284),(1728,9150657026134043983974),(1729,8523413677835724071074),(1730,9335183031808640229538),(1732,16980582553),(1733,3468379728163712974868),(1734,8782530966338594028248931724574726),(1735,208915598663771),(1736,1143998428126150782),(1737,126455716831366),(1738,1143993478645227529),(1739,9150598490336890814584),(1740,4686035998008136097847),(1741,8449617691590234210345),(1742,9408852906269715611783),(1743,136901546721334),(1744,465557787682868470582723969438175038078995),(1745,9150661540731674001528),(1746,3800421137435417001991),(1747,139105067114660),(1748,1139536614907412644),(1749,8302034753247350743200),(1750,140202699489334),(1751,9445872513895646904477),(1752,69827176546359),(1753,4848067889464883355353859535077400),(1754,34088551882774),(1755,8818584123006264868998),(1756,127008961519655),(1757,238047824478228),(1758,9445746394417134674080),(1759,77077544414110445611589794),(1760,238710573137821704),(1761,1076487319165960318),(1762,9445872497402972487837),(1763,1153061706232332450),(1764,140202833797270),(1765,572008833883742228),(1766,990907379897245849),(1767,756672915240050728),(1768,69825297047590),(1769,8707894651362471190696),(1770,127001042673703),(1772,15436906537),(1773,126458870366249),(1774,138553766936679),(1775,136354877866025),(1776,9408843893572164190248),(1777,101716906541081),(1778,8818584123006264868997),(1779,1148544363783618662),(1780,11275280487),(1781,2150158270771006118239079124811820),(1782,125359358738473),(1783,138553901154345),(1784,115460939186863923771949111),(1785,1387137825644060713),(1786,74959046177398833338679416),(1787,1148554809681158358),(1788,9445881507354093748432),(1789,15435481129),(1790,77380587633863380306436277),(1791,126459139260440),(1792,126454038077464),(1793,12617964804668582469641),(1794,153933305774097),(1795,238047958835236),(1796,1135044007644086396),(1797,9408979012007419617442),(1798,136354743648359),(1799,139653412798505),(1800,125355600699432),(1801,9445746396066469306528),(1802,84630194470885587897491476),(1803,792313664997628419433094897705),(1804,77078356169952520334934057),(1805,633900261816956547207403905144),(1806,3468379733113528778777),(1809,633900261816956552704962044024),(1810,66524144902180),(1813,9224371956933029675195),(1814,15436906617),(1815,126458870571104),(1816,126455917781044),(1817,15436030006),(1818,125359358943328),(1819,126459139350649),(1820,125354527105048),(1821,15302156409),(1822,124809201172684),(1823,1013430876867543236),(1824,125359359328352),(1825,247727118241415188),(1826,69820152100722944894230553),(1827,8523413695980551848104),(1828,1139532215585407016),(1829,1013428677508628637),(1830,123709756448921),(1831,1031448574247501957),(1834,98967321780276),(1835,8117414157133615865989),(1836,8191286718314249896081),(1837,67405252188283597323616392),(1838,193520556679197),(1839,1139547059999326328),(1841,125358352932996),(1842,1441321209106374676),(1843,193520556818511),(1844,391843407707971604),(1845,507587455961990950708201242668),(1847,58492522495126516876928237622786449452),(1848,75566202645143020033753268),(1850,1035908187637710949),(1851,175930383654953),(1852,515045625780947561594479673489),(1853,21475205161),(1856,1540298698364862486),(1858,846777897163571353),(1859,7895967656007152246870),(1860,6287762397439232959580875475959812),(1861,1589839394112970788),(1863,136903627546777),(1865,139653278580839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df63d0871117dd 0x218a0c4c1890ead 0x72c4fa884d0f1e 0x2fac4298c8d10aa) (w 0x39dc4ba87429713 0x1c3c4af8b0692eb 0x12d432b4b078e0e 0x2df65be8a048caf)) (q (w 0x57264ec5a10bc1 0x25f442c87a50912 0x27d4431869316fa 0x214c0e58c8d10aa) (w 0x18143e4894d17d6 0x3142244cb8913b6 0x10f45d9845702ae 0x1eb403f80790ed2))) (q (q (w 0x21543498b7d10b2 0x2fac42981cb191a 0x276c302894d0616 0x2e243e48155029e) (w 0x1e63088489177e 0x1e425a8a63177d 0x323442a8beb10a6 0x53e24380798396)) (q (w 0x2dac01582150459 0x1b4c3c7868312ea 0x1d2c5f341558002 0xd2470e8ac7053e) (w 0x2f342dd895109be 0x1e3c43181578cd6 0x1f240e58853109a 0x1e423c8c8d10aa)))) (q (q (q (w 0x10cc4ad4215829e 0x85424d422d89c2 0x8d459086b08867 0x167c57d855109be) (w 0x35dc5a38d271a56 0x323442a88051972 0x278211ac66b1892 0x8d41a48457957a)) (q (w 0x8d6624884d061a 0x1f2411a81271099 0x185c12c884c846b 0x72c408823510c6) (w 0x323442a814f0f92 0x53e219821510b2 0x1e40a7847910a5 0x53e31e8bac80f3))) (q (q (w 0x72e03c8e5510bd 0x217a10ac0990dd9 0x147a11ac0791c62 0x10ce25a82598ece) (w 0x122623380230729 0x12c428c83d30c69 0x126e1a7868487a7 0x21841dbc4e7076d)) (q (w 0x1a0e2138ad48c6b 0x100c4298d610c69 0x1e442f8855109a 0x257c73388548c6b) (w 0x1e442f86070efe 0x3182376c85509ca 0x1ddc47b8689075a 0x1fb43c086b70046))))) (q (q (q (q (w 0x193c30381270bea 0x316c376884f10b6 0x213442a87c9024e 0x217c22e8d6110c2) (w 0x1dfc4af851f00f2 0x1e442f88550c0e 0x368455d8c609023 0x51401187ed1636)) (q (w 0x204425884b50bea 0x1ddc37f86b711ee 0x1f2409386070f02 0x894426884f10b6) (w 0x11746b088610396 0x204642a807910be 0x1a2421a8c791b41 0x303c718485993f2))) (q (q (w 0x7c3b4857910ae 0x12c439483bb10b2 0x1bb4255885b109e 0x18d443181cb044a) (w 0x1ddc47b87810dfe 0x11746b088610c0e 0x2154426807910be 0xecc2bc837c8ed3)) (q (w 0x1da400083910fda 0xa5c303877f0e42 0x204442684df0a2e 0x1c5425a87e90952) (w 0x216c42784b10dae 0x358443088550956 0x1bb403c885f08ba 0x32c04d85b88003)))) (q (q (q (w 0x6e415c8085019a 0x105421087ad0b73 0x40c381cb10aa 0x204431a88630caa) (w 0x218442a84b50fd2 0x1e442f845d1ac2 0x195434185b88003 0x61e31a88630396)) (q (w 0x1fa45f184e10865 0x257c0e687ad030e 0x1de43bf871111fe 0x218442786070f02) (w 0x1e442f845d1ac2 0x440886ed10aa 0x407188528003 0x1b2000c07910be))) (q (q (w 0x40e08001090a 0x218c664884c80db 0x1b603c885f00da 0x214a071c0570445) (w 0x21341a88e450806 0x1b43e4807910be 0x34ec431406d846a 0x20140e5823500da)) (q (w 0x21946c140018002 0x1f6a036c53d0c5a 0x18b419740798816 0x72e33a89b8830f) (w 0x2e7211ac4ff1ab1 0x310a197c4f509fe 0x11dc70944038a7a 0x2b7c44682f08b73)))))) (q (q (q (q (q (w 0x1a0e33a89ba8c6b 0x3d4586834f17a9 0x7ac36586c90d4e 0x14409646a78056) (w 0x139c48c80e080a3 0x131454346cb991e 0x1a541258a148daf 0x142e2858b128497)) (q (w 0x29b2376c4c91591 0x1f3c00047698276 0x17562ea8dd28f5b 0x2f5a3e4c5bb0319) (w 0x1bbc6f947cf9606 0x4b6015812c8fb7 0x2c522b3c5670cc5 0x9a416c47e98dfe))) (q (q (w 0x1f7a408cbad100b 0xf4425d484d848e 0x214e06388a0909f 0x227a42ac0c71139) (w 0x113c2a44857818e 0x19dc4358c450ba2 0x216e30686110a7a 0x21a242fc53d10c9)) (q (w 0x1bac1d089271926 0xaf416682d30e6a 0x1b421d8a4d0c06 0x34045e581df045e) (w 0x16c42e885bd0a96 0x21e443b886b188a 0x19ac33886771b06 0x14f4183800110be)))) (q (q (q (w 0x217e308860b1012 0x218642f8de30c21 0x1fac3d28a7d1a01 0x1c4407284b50e8e) (w 0x1e6c60382d91a6e 0x324c13081df0f42 0x21e45968a0f0a96 0x1f2c33585d10b7a)) (q (w 0x21ac62285b110c2 0x182c43880030a7a 0x4434885f106a 0x2186305867710ee) (w 0xb9422a843b1a01 0x16f4602854b0952 0x139c62285b10ba2 0x19dc43c886b0c2e))) (q (q (w 0x14f443488610cd6 0x218643b860b0c22 0xb5e1d082d714d9 0x34845a386591549) (w 0x814404873501ba 0x14f442f843905ae 0x217c01f8ab690bf 0x217e4f588610a7a)) (q (w 0x2564430c48310d5 0x218442f486390be 0x415e82d290c3 0x77c0fa806d18ea) (w 0x152c6808695088a 0x16f42e887a10a92 0x21dc40488791926 0x218462285b110c6))))) (q (q (q (q (w 0x217c23c88690a7a 0x1b642f86091892 0x324a42ec0f110b9 0x1e9c43c86171252) (w 0xb4a432c8770b26 0x1e7434a89f713b2 0x35da446cc930f42 0x21e46df8ce5064a)) (q (w 0xe1c2048017111a 0x7c41178a4d1abe 0x15242a5837f03be 0x18344d6800110ca) (w 0x202423c886900da 0x16c4431887710be 0x1b629e8861188a 0x12a43d781bb04e5))) (q (q (w 0x216c31c87470a96 0x185c03688350ba2 0x273c3f587a10e22 0x16c4649879b11fe) (w 0x1f0c43c853d188a 0x1824430886310ee 0x2894186432590be 0xc9603683250c1a)) (q (w 0xc9442dc47910d1 0x11e442f432590be 0x21e42738c0490cb 0x218462285b10f4e) (w 0x219643288690a7a 0x219430b87c910f1 0xeea432c86310ee 0x105c58d870102aa)))) (q (q (q (w 0x245c023851d0296 0x27dc4af89f10b7a 0x1e7c38886b70daa 0x324c27387a10f3a) (w 0x21a403b87c310f2 0x12c424384790f96 0x154c43284b50956 0x21dc42f88710006)) (q (w 0x218462285b110c6 0xb4403688350a7a 0x110c00d406d864a 0xb540748cc682ab) (w 0x110e745851a864b 0x22da36ac5ed0c6d 0x126463a485f94fe 0x28ec23344998c5a))) (q (q (w 0x51e0a38b7690c3 0x2f02431c9f114d1 0x1b5416a486580da 0x17ac5d28b1a8dab) (w 0x1adc4a38023028a 0x1d2c47b89f10eae 0xe24394488d8a36 0x24660748143093e)) (q (w 0x21aa238c14d08e1 0x29bc3e54929991a 0x2a724a3c865106a 0xd4c1a68b7712d6) (w 0x2c1c1af496b9b96 0x1a2434383bb11ae 0x24144b580f101d2 0x12ac2738d190c2e))))))) (q (q (q (q (q (q (w 0xfd44f7496b94c6 0x1e4c493895f1926 0x25ac1228b690f16 0x139c53189050956) (w 0xc5218869120b 0x30e24b5c61710e2 0x34a412789758b7e 0x2e943f5897d822e)) (q (w 0x4521886909ce 0x154c6cf861712d6 0x1b443686311012 0x24a44a38865106a) (w 0x147420a895292d7 0x24fc387859312be 0x254426f834906be 0x241443c8bcd0cd6))) (q (q (w 0x21b443880030aa6 0x4494894700da 0x219441a896b060e 0x257c7338c52920b) (w 0x1c3c25881e911ee 0xd7c5188a350e0e 0x2f344a884df0692 0x17b430b861910f2)) (q (w 0x21b44388003120a 0x4494894700da 0x219441a896b060e 0x40c5d287ea920b) (w 0x11cc5d9873509be 0x251e21c8b4d1012 0x53415c80810479 0x137c21080bf0f5e)))) (q (q (q (w 0xfc2548a111426 0x21e430b894718fa 0x21a423c843913ea 0x24a44328835120a) (w 0xc1c19a403f80da 0x2a64036844d090e 0x1b601f887713d6 0x8c62b482311479)) (q (w 0x21dc4f5806d10b5 0x15f43e3403f807e 0x216e22f8c7c80db 0xfa432cad70e61) (w 0x8646b3490598ee 0x251e2e8818c9253 0x16ba4a9cd8f0865 0xb2c34c45af84f6))) (q (q (w 0xc5e18b898a8d33 0x14f40c687830c15 0x63601d857d118a 0xa7c45584710479) (w 0xd94032811d024e 0x1ad4384814b028a 0xec63b86f11342 0x1f844998001007e)) (q (w 0x634425847194de 0x22e4072844f0892 0x86c56b823c831b 0x17646e1838106ea) (w 0x10f421d800108d6 0x24cc30584310bfa 0x22ac01d883108aa 0x29bc3f0818d17b6))))) (q (q (q (q (w 0x365416d446b807e 0x17924b5c29f0572 0x90c11d8065040e 0x49c15f896b0bcb) (w 0xe443249b98fc2 0x90c137825290cb 0xb241658865047e 0x457082ed05e2)) (q (w 0xec01f86091372 0x49c4b5425394de 0x3a413180669377 0x31dc169802306ca) (w 0x23e44d086b50e0e 0xd2c00186f70dfa 0x276615f812701c2 0x1d5c4c5841b1cdd))) (q (q (w 0x1ad435b82630e1e 0x1940a482db02d2 0x276417f8207047a 0x3841a7834b1376) (w 0xcd415f88e118b6 0x11ac12989ad0002 0x29bc3f081270712 0xec46c80031096)) (q (w 0x6345ed88ab007e 0x89c17f42539172 0x1ab40b482db11f2 0x1f8403b81270292) (w 0x292a113c001057e 0xa944c583cf1b86 0x11ae01f88d90006 0x81c1c38a4d1189)))) (q (q (q (w 0x268417f84650f0e 0x1c1c38488f911ee 0xd3c1a5846b06ca 0xafc1c480e118b6) (w 0x337c5f1446b807e 0xac5d786811cba 0x26844af890505a6 0x236400187090e1e)) (q (w 0x5723c3c03f057e 0x1d1c3df81bf10ca 0x11ac08e81290f0e 0xafc10584870282) (w 0x10c400088e1007e 0x115421d843d0bfa 0x22ac1298227090e 0x63401f88b917b6))) (q (q (w 0xfc11384870a72 0x94c0c68bdb1156 0xc2463384548417 0xf3c3804227890e) (w 0x311462d8dc319b2 0x182c2fe843b14f6 0xebc46c800308aa 0x1dc0a486b50e1e)) (q (w 0xec11387e1024e 0x89e01f8bdb1156 0x11ae2de8b471445 0x97c164862d18e9) (w 0x11ac1e08c7f0806 0x31146db85bf0016 0x11145ed82251062 0x14f45114227844e)))))) (q (q (q (q (q (w 0x13845554227844e 0x94c113820a88d7 0x63664688b9031a 0x82e1cd850d017d) (w 0x89e29e89470a95 0x22e4238884b1446 0x112c01d8bdf0c16 0x89a129c18d088e)) (q (w 0x347c07042278076 0x1ca43808b0308e3 0x18e42cb85950c32 0x14e615f80030c76) (w 0x35440e6834f0529 0x1a544af835f06ca 0x14e43ca87930e22 0xafc3fe845f07de))) (q (q (w 0x24cc3f0800101de 0x7c511884b14de 0x29ec11388c51766 0xfc5ef860b1172) (w 0x111c22584a911b2 0x636129818d08a2 0x89e21c847908a5 0x2a7429c85171cdd)) (q (w 0x79c47f870f0eae 0x1abc35a86b703d2 0x8f4032814902d2 0xbfc1a7834b040e) (w 0x23844ec89bb19c2 0x5a60008335057e 0x2364001884b135a 0xec0c68889118a)))) (q (q (q (w 0x28943f081270712 0x22ac4e388b9007e 0x2224462857d147e 0x1cc2129c03b031a) (w 0x3fc0878c6f14da 0x11e45a842958872 0x1d5c34a892c888f 0x43fe82bf0a36)) (q (w 0x111c39888670206 0x2b7426f85211172 0xec4448831007e 0x1f8411384a904a6) (w 0x11e40c68303052a 0x238455c851a888f 0x148459988b909aa 0x66c19584df092e))) (q (q (w 0x114625484790872 0xfc228811d0d19 0x46400081150ffa 0x11e414a87e1088e) (w 0x634113830301ca 0x3bc1e1429584a6 0x5a21e1c2bf0ad6 0x236400182251266)) (q (w 0xec0c68889118a 0xfc09383890282 0xa544558bdf1172 0xec0c6888914f2) (w 0x1f844d48a7682d3 0x63444488c502d2 0x222453c41698076 0x17920c6c03b031a))))) (q (q (q (q (w 0xaf615e82c91a8a 0x1cc44b5821b0475 0xaf4176837b020a 0xec4dc80011062) (w 0x1f8409382530c12 0xa544558169090e 0x65a0b4c18d007e 0x135c0508199033a)) (q (w 0x23fc3878c5c8143 0x334a0c6c6af0d6a 0x1ea20cbc3f71546 0x351451e42538696) (w 0x142428883571522 0x31245e689510616 0x154c5ff866b0b76 0xd5e29e8d00857b))) (q (q (w 0xdee095839108cd 0x38451b802b13f1 0x111e15f8003146a 0x1f02228c1f50c69) (w 0x139c30b8ba512fa 0x19ac54c8169109a 0x1f4430687c50a82 0x184424187d31486)) (q (w 0x31440fa87828a2f 0x145c3ea85218a7a 0x184424187d30c1a 0xa06140857a8a2f) (w 0x1c446c6853986ba 0x1be43d0804f0252 0x5a41a88a051492 0xcd415f87df057a)))) (q (q (q (w 0x120c3e985170002 0x154c52186110fa2 0x145e112803f0006 0xb4c16a812b0259) (w 0x1bfc34a89f7197e 0x281461487a10f3a 0x5a42738351025b 0x401f82bf057a)) (q (w 0x135c54842bd860e 0x11cc3a485070bb6 0x1f045a68bd910b6 0xd445248a33040e) (w 0x10e44fa82950c2e 0xfc15e87d11966 0xa5618380010f8a 0x2ff44f583351961))) (q (q (w 0xc1c1128605052a 0xac0758468852b 0x3840278a35146e 0x143c23942bd93c6) (w 0xa56185829488d3 0x1e2c10389271be1 0x15ae30b8aed13aa 0xa542bdcc8d0fa5)) (q (w 0x29bc28b42958616 0xac3434295852a 0xb546a88d1f0256 0x286417f8c7b05a6) (w 0xafc00186ff0d2a 0x165e14a806c8a2f 0x179601f835102d1 0x17923c3c5c716f1)))))))) (q (q (q (q (q (q (q (w 0x1ea6335878b999a 0x1f246f645e58bca 0x1f1614a864d107a 0x166a432c4870af5) (w 0x1d9412282a112ca 0xf641fd870113de 0x18dc4f98651091e 0x1e543d08aed048b)) (q (w 0x250400082bf0496 0x15ec001855310ca 0xa5441e88b10bca 0x1f140b48617007e) (w 0x123e64a80008543 0x12041848b2f1139 0xa8442f89eb1532 0x912150c57b0f8a))) (q (q (w 0x1e543d08aed166e 0xafc00186170496 0x27bc249831a848b 0xa8218dc3fb171e) (w 0x2cf213bc57b04ee 0x3641b842a18272 0x393c16b8205168e 0x32c421c822717b6)) (q (w 0x36629e82950c0a 0x1e8a249c43b0eb1 0x1f022bdcb7d0376 0xd4430b857b1466) (w 0x17960c78a908af7 0x1f1c08b857b0dae 0x28cc3e08a710b7a 0x1e9c0b483510c2e)))) (q (q (q (w 0x1c1414a803f0a7a 0x413b8c510b7e 0x1e9c0b48351048a 0x1f442cb87d50a7a) (w 0xa5401f85530f8e 0x6fc4ce457b8c62 0x1f161a882448eb3 0x27d44a081690002)) (q (w 0xa5401f8553107e 0x1752432c4870c62 0x2a406585d9160a 0x14f46288db715ae) (w 0x17560df8277052a 0x21922ecc16702fd 0x28922eac57b0baa 0x314429e854b0ba2))) (q (q (w 0x249c502486584ee 0xafc16981690dd6 0x7ec167800119ca 0x314429e803f04a2) (w 0x4e0ef801304ee 0x4c128cc9503fd 0x942009c29510ca 0x16b46804251852a)) (q (w 0xf041de853d04a2 0x94410f888884a3 0x15ec14a8db70026 0x4e13b8c510a7a) (w 0xa5429e8c511bca 0x1f8c0b4421f84ee 0x20fc3dc825196fa 0xa5401f85d5043e))))) (q (q (q (q (w 0x20fa10fc57b04ee 0x9dc01f829504a2 0x16b62848bcc84a3 0x5a41a88245091d) (w 0x109c21587190b5a 0x154c41f82510f72 0x18c413b8295007e 0x4a128c21f0af6)) (q (w 0x174c625854b0086 0x94413b8c510a7a 0x32542bd4013843e 0x1e9c3e28168843f) (w 0x4318803f0aa6 0x20ec44f853d043e 0x5a2009c2950026 0xd241a8821f92a2))) (q (q (w 0x174e13b803f04a3 0x20ec00985411345 0x121c2bd45d5852a 0x1e8438885388e33) (w 0xc5028a49048a 0x1c644fa45398c62 0xfc2a9853902d2 0x174c2ea801304ee)) (q (w 0x1f12009c57b091e 0x3a3c2cb45398c62 0x174c1af457b8026 0x27d44748c488b2f) (w 0xc6a2eac013052a 0x19446a883cf0512 0x249c4d08d2d11de 0x1c1c3848bd90146)))) (q (q (q (w 0x165c10388430f8e 0x5a430b8a49048a 0x15ec00082bf0baa 0xfc14a80030aa6) (w 0xc6e2e980130c62 0x182c05185d11a01 0x20fc5ec853d18a2 0x45248245040e)) (q (w 0xa542a984811d1e 0x4c13b8631007e 0x1792051c31b0ba6 0x16fc12f82c914be) (w 0x314418a80011886 0x1f1c3ea82450a7a 0xa5438285530146 0x4c13b8631007e))) (q (q (w 0x1f52051c31b0ba6 0x5a43e489f50902 0x4e009831b0146 0x1f0c461844d113d) (w 0x28e00982951af2 0x209c16484991521 0x31c45038d4b04be 0x19944d585c9061a)) (q (w 0x14f4628848d0c46 0xa5405187d50fbe 0x28e009870504ee 0x14f40098dfd0fbd) (w 0x91614a860d061a 0x91431286271b65 0x31c413b8c510e0a 0x1f7c14a860d061a)))))) (q (q (q (q (q (w 0xf8a122c53d0026 0x16a450b8c4b05c6 0xa54306830d048a 0x19c429e80130fbe) (w 0xb8432442458fbe 0x1894261843b18ea 0x4c12287d485c3 0x227c1cd82a0848b)) (q (w 0x31444618487089a 0x9dc00982950b7a 0x362412242a1848a 0x97218dc0131186) (w 0x340421c863f07d2 0x9dc28a80d9168e 0x182c22e853d0e0a 0xc6c15082450902))) (q (q (w 0x121c4a08aa481b3 0x36448b800b002e 0x14f41508245052a 0x1d643de40d98636) (w 0x202c3d0871117de 0x21244328cd10bae 0x182c4a089eb1152 0x28c0b483510026)) (q (w 0x9dc62885b1048a 0xf1c18d853d122e 0x121c01f829501b2 0x3745b740a3848a) (w 0x17442a58c4b0086 0x120421f860b05ae 0xc6c29e8c510146 0x9dc14a824501b2)))) (q (q (q (w 0xa544ee40a38e0a 0x27fa009c0a30026 0x27ac00940d98cca 0x28c14a806d090e) (w 0x2b41ac81b28027 0x28e0088cc280db 0x344a0d9c32310bd 0xdcc3aa873311e2)) (q (w 0x21145204245870e 0x17444e08c1684ef 0x182c40e856508ba 0x1cac1bb8373029a) (w 0x53649980130eaa 0xe0c2048c451c81 0x17f421c845b1552 0x24cc0a68b290232))) (q (q (w 0x17f45fc414d9132 0xa560a689331652 0x53414a837717f1 0x36c20a6c8991266) (w 0x24cc72042958b62 0x49c4228ac08543 0xc6e4fa816885af 0x24cc01f8d2f05ae)) (q (w 0x19ac0b442d78026 0x182c16b88490f1e 0xfc0098d2f089a 0x33fc5db42d79266) (w 0x1eac129838918b6 0x49c00188431092 0x2d4416b82a087c7 0xb943c142a1829a))))) (q (q (q (q (w 0x14f4308860b08aa 0x16f45a3879087d3 0x18042248546891b 0x116c17288888893) (w 0xfa421d848c85cb 0x151e0a682a115e6 0xb963088b4705c9 0x10ec17282d71c81)) (q (w 0x151c0a683a1073e 0xfa42b242d79266 0x18416b82a10a7a 0x36c20a6c14d0a8e) (w 0x2f7c0a642a18c2e 0xb5e1ff89c4829b 0x319a0a6c14d0001 0x8a659481190452))) (q (q (w 0x340412f82dd0931 0x16fc2e889c1188e 0x6ca16ec4030a7a 0x12a401f82dd18a2) (w 0xb96335816914ae 0x21221d0c1b3007d 0xe8413b8c170646 0x182c335816905ca)) (q (w 0x2f7c254861113d6 0x44998013029a 0x137c05f42e5807e 0x34b430b839b143e) (w 0x9dc6978c171092 0x24cc01f801306a2 0x6cc305866b02d2 0x19ac0b4803f0952)))) (q (q (q (w 0x300463a40bf8c16 0x1d5412b82cb087a 0x33542de8ce714ce 0x6ce29e883d1b36) (w 0x6cc62885bd05b9 0x182c3358611017e 0x131426b8bdf1266 0x40a682e509b2)) (q (w 0x29e34d80a6817f 0x318a0a6c3fb02a5 0x1bfc4fb83011b72 0xd444f387a10f3a) (w 0x54e01f8013024e 0x279c0a987e90f41 0xfc009812706a2 0x8cc47d41538c2e))) (q (q (w 0x1dc2dd8cf88367 0x11e444e883d0f16 0x2fc2418013007e 0x1e2c03b8cf88467) (w 0x4c23c889d107a 0x9de05f8483007e 0x16c40a9c1531bd9 0x2274119816904ee)) (q (w 0x2fc241883d08f2 0xb1c69c8b1a8467 0x33e213bc0030be6 0x5a41a881530b62) (w 0x20f403b82330cd6 0xfc0098479113a 0x12720a9c0bf0906 0x34c40fa8d83063e))))))) (q (q (q (q (q (q (w 0x8ce29e840308a2 0xeec1af89af172d 0x29c41d087f3096e 0x22c440c80010006) (w 0x13b41a88631024e 0xfc00986a909d6 0x2fc2418479113a 0x1d5414a8ce685bb)) (q (w 0xb744c68be50232 0x5a430b803f1252 0x2fc24183071892 0x3945dc42958002) (w 0xffc2d785e285cb 0xabc2df8823077a 0xb9417582dd03aa 0xd4411982950bfe))) (q (q (w 0x54c1838c4902d2 0x49c40c80010c62 0xfc0098479113a 0x2d920a9c0bf0906) (w 0xc1c226859d1036 0x54c42f8a990ce2 0x120c23c889d0002 0x1e3c10f4153817e)) (q (w 0x7563568abf1092 0xfc009812702a6 0x25446188168843f 0x87c14ac8f7124e) (w 0x54c009803f1336 0xa5401f421f8002 0x320c0ea81530026 0x49c000821f0c12)))) (q (q (q (w 0x54c05f8013007e 0x320c304899a83ab 0x93c1198974843f 0x45c1838d29103a) (w 0x2fc0a9845d043e 0x61a0eac1d50002 0x97c21d82c9065a 0x36dc2df848d14e2)) (q (w 0x34bc29e840318a2 0x40098479102a 0x61e0ea8153017e 0x2a64127825512e9) (w 0x54c0c38001060e 0x8ce08b8d2883ab 0x61c000830703aa 0x26b4290815283ab))) (q (q (w 0x61c0ea82958002 0x75608b8000830f 0x17fc0ee8a891871 0x2a640a98c4503aa) (w 0x77614a8001060e 0xc1c0ee85bf0465 0x1cfc60941dd8002 0x5147448b1b0dfa)) (q (w 0x33e468c86ad00e2 0x8ce0018127158e 0x5e4119850f1a5d 0x4c0ee81870692) (w 0x16ec32687c9007e 0x8ce0a98bcd09be 0x28a14ac9070a85 0xb760aa80a3802e))))) (q (q (q (q (w 0x3940dd8a930295 0xb742a1829507ce 0x4c29e8c750876 0xc7400082c903ba) (w 0xa560c383270652 0xa54172c4791a5d 0xd6c4f387a10d6e 0x4c05f85b10b7a)) (q (w 0x185c0c381dd007e 0xb9214ac23302d2 0x4c05f829518a2 0x22a214ac15303ba) (w 0x87c14a80bf08f2 0x212214ac0bf0002 0x2b1c10f86ad157e 0xa5409384e70b22))) (q (q (w 0xd240ee823302d2 0x4009803f030e 0x5a20c3c153017e 0x33e456385bb09ce) (w 0x7760a98013007e 0x2afc356807704a2 0xfc009812702a6 0x5a43d481dc843f)) (q (w 0x249c6aa8c31093e 0xc2a988f911ee 0x1b3c01f801302a6 0x524073849e83bb) (w 0x1ca40ee86ad121a 0xfc00981270006 0x7760c387e71086 0x8ce27084ad18b1)))) (q (q (q (w 0x3444128c5f31c05 0x524073806b0c1e 0x1bfc35b88f7121a 0x77472e87570e96) (w 0x87c3f383890466 0xfc0018553024e 0x7760a98013030e 0x25640b482a11151)) (q (w 0x87e62885b11bee 0x4c01f81dd1a5e 0x77605f847902a6 0x1fc41a886171465) (w 0xeac67b42959152 0x1ab43a581490a3a 0xa54093884509ce 0x312454c816908f2))) (q (q (w 0x4c0c380bf007e 0x774000830702a6 0x54e3888c2a817f 0x61e05f8cbf007d) (w 0x1c407881e91b81 0x8946e2827f196a 0x154c54c8671061a 0x2fc16881410006)) (q (w 0x265c3f884d90026 0x47c091835113be 0x227c40a82bf030e 0x2fc1688287007e) (w 0xfa0c3c0130282 0x61c47c87070f62 0x13545ae8b9c830f 0x2c244a841dd8986)))))) (q (q (q (q (q (w 0x199440a8d0903ba 0x22740c381690c46 0x2fc16882870906 0x22720c3c0130282) (w 0xa1c0c3848312b2 0x4c0a080bf05a2 0x1a3c5418b5e830f 0x11e40c341dd80e2)) (q (w 0x77607881dc830f 0x47c07881e51969 0xd440708a37146a 0xcaa143c2bf0006) (w 0x265c05f429589be 0xb96009803f06a2 0x5520c3c18713d5 0x12d43f84155859a))) (q (q (w 0x185c6458cbe859b 0x1aec18c89cc85d7 0x47c09180210012 0x52c0a289c902fa) (w 0x12d437886b50d82 0xfc15f8003125a 0xc6600980bf01de 0x22c44fa89bf02d1)) (q (w 0x217c05f803f17be 0x11e444e431d830e 0x22a218ec31d0906 0xc9e18e81870632) (w 0x1a3408e8b570655 0x61c18c80bf007e 0xc7419382e50026 0x174406e8d0085cb)))) (q (q (q (w 0x314418a81850e5e 0x61c416853d1796 0x2fc168830d0c16 0x4c0a084790c22) (w 0x11e4105885a81bb 0x2d34397420b8872 0x11e40c38bb30206 0x1fec06e820b0872)) (q (w 0x3a424f40dd830e 0x82c23443198292 0xd445e48168863b 0xc8c18d4327807e) (w 0x28dc0728bdb0952 0xfc15f8479064e 0x37605f82e501ba 0x137c072895512e1))) (q (q (w 0x10e41058add1766 0x185c05f803f08f2 0x61c42f881902d2 0xc6c23c831c8637) (w 0xc6e64488190fe6 0x6141b8431d8f86 0x290c11385db061a 0x15ac25484790416)) (q (w 0x20643f9831d02d2 0xfc15f82d10282 0x2fc0c3885f0026 0x374644831b0a7a) (w 0x87c01f40dd85ca 0x61606e8c8d113a 0x34cc18681831c79 0x254433585ad0a22))))) (q (q (q (q (w 0x1e9c62485bb179a 0x2fc16880130282 0x374646889d102a 0xa2409182868307) (w 0xa84524835101c2 0x154c0c18169057e 0x61c454803f017e 0x3740c2889f0026)) (q (w 0x60e24f814881bb 0x3740abc157007d 0x6160c3801310be 0x217c0c286f902d1) (w 0x3740938187017e 0xfa0c2c03f0026 0x61406e80130f1e 0x82e64688b0830f))) (q (q (w 0x27bc31b83d915d9 0x13ac276828511fe 0x30435482eb0dee 0x185c09380031942) (w 0x4c01f80bf0aa6 0x6140b481870416 0x3740ab816981ba 0x8c46a741578026)) (q (w 0xe1c2dd8c4902ae 0x338437e873f08ce 0x137c05f8ccb0692 0x19ac3d385f70946) (w 0x4c06e803f024e 0x504624830d02d2 0x4c0b480bf05a2 0xfe18380008027)))) (q (q (q (w 0x11ba05fc4cd0bb5 0x36d206ec441027a 0xd4451b415786a2 0x25a44254169857e) (w 0xd2c24d4185907a 0x82e3388848830f 0x87e21f85071c55 0x34b2118c3dd0bd1)) (q (w 0x187c36d42878a0a 0x137c5ac89a48543 0x212c30b88011422 0xc1e5a3845285cb) (w 0x1a0466385950e51 0x186407580f3170a 0x267c63b863b0bd6 0x1e0434a82bf1692))) (q (q (w 0x1f1a186c77911fe 0xc6e0728983121a 0xc344cf83f10ea5 0x216218ec77711ee) (w 0x49c01181490fda 0x23dc3c086b70dfe 0x14446f043278eee 0xcb62888e588653)) (q (w 0x14d429b84ff0ca5 0x34b427a853086b7 0x18bc1ad84230ca6 0xe860768b0286b7) (w 0xeae58f83151835 0x32ec0658c25010d 0x275c39543e780f2 0x53c46b43e99cae))))))))) (q (q (q (q (q (q (q (q (w 0x32c60181b4829f 0x17e054805900be 0x259c1c08a7d1789 0x6ec22f809316ce) (w 0x10fe6c7876687e3 0x24ec5b08b0b050d 0x17c1f342879002 0xd941a4829f0376)) (q (w 0x1f9c009814106be 0x17e21087ab096a 0x32a21f3ce810c6d 0x11061ec8b6b0c7a) (w 0xd6a228cc550001 0x2e2c696435b8382 0x1236214868288d3 0x19721abc59d06ad))) (q (q (w 0x1b6a24cc5c30a56 0x143c5e8449b9696 0x4c2878cea893b 0x5a441a44eb877a) (w 0x37c07284eb1096 0x287a27ac4790872 0x45c3f384b508c6 0x10e467580df09be)) (q (w 0x212c30b8013077a 0x13d423c800109d6 0x243441a44eb9092 0x20ec385877d09eb) (w 0x1d5c2728be28a43 0x8cc35b818d1316 0x20d4093834b0636 0x14841af83650506)))) (q (q (q (w 0x45c3e387e7096a 0x210c41b80e51306 0x2a12119c0011076 0x212c47a806512e6) (w 0x2104400812712ee 0x20d43f380010026 0xe3c44287ab0136 0x2f8c28e87e7082a)) (q (w 0xc6e41d80131082 0x1222290c1271069 0x1d2c35b88f713e2 0x316c421831b0eae) (w 0x4c42083cf0a42 0x98457d431b9076 0xd7c1a48d1f0cd6 0x26942728701106a))) (q (q (w 0x148462d831b09be 0x20ec4008843106e 0xc6e42483cf09d6 0xc6c244cc950f8d) (w 0x1224000431b8002 0xe246358ba28a57 0x14ac2908c5b0292 0x1c1c38588f70efa)) (q (w 0x212442188370636 0x2104275883b079e 0xdfc708431b8026 0x14d621884590a57) (w 0xdfc506454798f2 0x1abc0f489a1107e 0x127c078868f1b82 0x20dc1dd87291166))))) (q (q (q (q (w 0x23920f4c3cf1086 0x135c2a381e90a6a 0x14d6009884118d6 0x1a3a116c4ab0459) (w 0xeec39488b3093e 0x15ae2728e668a8f 0x15ac39485470305 0x1e543c986b712be)) (q (w 0x210c41b8c6b0a6a 0x21041c7822d079e 0x24640a445358026 0x4840f44547828a) (w 0x23fc3a5856b0a8e 0x1d0439c88f70d6e 0x20dc1c7822d0a6a 0x4c42083cf1086))) (q (q (w 0x337c010868083d3 0x2f8c4e481250242 0x1d3436081450296 0x3bc3c682f90d5e) (w 0x20dc24f4021896a 0x26c0dd80c48a6b 0x147420a80bd0f56 0x210c41b853519be)) (q (w 0x2f60328121079e 0x17cc01288e519b5 0x1e3416a82d90956 0x1c2447b89a111fe) (w 0xb0436d45478e0e 0x1d5c34a82d51192 0xd9414180bd0a6a 0x4c420854706be)))) (q (q (q (w 0x210c1e780210fce 0x11b205ec121106e 0xd942f982c10506 0xb5473284ab06be) (w 0x26843c688f70e1e 0x11b635786ad0d6a 0x11b40a280bd0295 0x39408a81030e56)) (q (w 0x20dc01087e703d2 0xf3c00988411086 0x13941328316817b 0x27240be828309c2) (w 0x1b041af836517c6 0x1e3417c87090e9a 0xafc6d241e9896a 0x256c66f8681106a))) (q (q (w 0x4c4208843106e 0x18642708ba4862f 0x3ac0798317072a 0x4c4208843096a) (w 0x135c295845a862f 0x10c418b87e7072b 0x21041e780e501be 0x2f43e384870026)) (q (w 0x1f9c0858394862f 0x210c41b831703d2 0x121c0098841079e 0xc6c41d80bd0f8e) (w 0x205ec4eb1092 0xf540c041098212 0xbe43a686c10a3e 0x12d40f483178f1a)))))) (q (q (q (q (q (w 0x20dc4c1810b0fce 0x7a607288491086 0xc6e0cd85071a59 0x10e440680bb0276) (w 0x2f40f4883b0902 0x10e418d832a83d3 0x20d40ab80008637 0xc6c08e813f189e)) (q (w 0x23b462785288637 0x2f418d884b0a1e 0xc5c010431b83d2 0xf541194021896a) (w 0x12d401081810a3e 0x39441d8843106e 0x1adc3ab86af126e 0x11b4258878c8043))) (q (q (w 0x843f341818d5e 0x20dc0c08001022e 0x20ec00988411086 0x39441d84f501ca) (w 0x8423c831a8043 0x8642481e90f8e 0x45e65c8d771a59 0x7a61e385050731)) (q (w 0x34b2119c3831c21 0x1caa18bc4970a1a 0xcac476813d0466 0x2f40098841062e) (w 0x4f60108bdb0606 0x2119ca631095 0x30b44ad42cb8596 0x21842908488862f)))) (q (q (q (w 0x40098841071e 0x21041c783168637 0x137c18b43958026 0x20ec42484a9071e) (w 0xe660098841027a 0xf56302894d14a9 0x17c0d481ab00c5 0x884538819307d2)) (q (w 0x4c40081bb148a 0x105425a87e70f8e 0x1d0447b87110e96 0x23d423380651526) (w 0x148418d838f0d62 0x210400083d50f8e 0x23d202fc4df0026 0x52a0c9cd8b1232))) (q (q (w 0xdf41d941a988da 0x15ac3a7856f0e3a 0x1c540d5c3bb082e 0x6a4078867b0d12) (w 0x12c40c981211a32 0x8861c7822d062e 0x142447b88731095 0x34b43a5875107fa)) (q (w 0xfbc20b856b014a 0xd9434e87290506 0x151c03a849f06be 0x48411080710286) (w 0xc5c68c84b10326 0x121c3e3838f045a 0x4c4208843106e 0x37ac16a40a589be))))) (q (q (q (q (w 0xd7c1b282831cca 0x18642558a108327 0x21042588c228443 0x1444231431b8026) (w 0xc6c3948835088e 0x137c42188370442 0x20ec22a843107de 0x29422a843b1a5a)) (q (w 0x2f4424839900be 0x17e09e883b0042 0x29643083971119 0x19841a484471069) (w 0xfbc394866b0b82 0x210c41b86551a5a 0x12d43f384b10956 0xe5e68289e08637))) (q (q (w 0xc6c42589a508c6 0xc6e41d80131082 0x212c4d286a91069 0x30221ccc7c71076) (w 0x200433585c1084e 0x65c1f1883487d3 0xfa409e883b0f56 0x14841cc86551a5a)) (q (w 0x2f418d83d50f8e 0x12c409e883b00be 0x65e42484b50fce 0x34b432a84c505c9) (w 0x57c01b88ea85cb 0xde000894d02ca 0x18ec62e85950d4d 0x1bfc47f878d1a6e)))) (q (q (q (w 0x147c3ab874d0e22 0x504421841b0637 0x35042438037106a 0x19ac65c43998c0a) (w 0x111c1f1c34907ab 0xe544d2839919be 0x20d441d8843106e 0x18146a08487006e)) (q (w 0xf8c4bc403782f2 0xdc3e38a631096 0x20ec01080bd05ca 0x20d44248197027a) (w 0x9d40dd8b8a872b 0x2edc17787ab04da 0xd2469988350bf6 0x19ac1ea865b17a6))) (q (q (w 0x200442188370b82 0x9b44d280a484db 0x1f1c1ca80010a42 0x2f441b82e5006e) (w 0x20ec02f80131082 0x65c4248021027a 0x196c1a481ce8043 0x26942e0866b07aa)) (q (w 0x115a01bc83b1876 0x197c41a8349071e 0x4c42086290cd6 0x148401b8d2d0466) (w 0x118c61440379076 0x2534624884b134a 0xde30280370f8e 0x186c22388f90935))))))) (q (q (q (q (q (q (w 0x20d413087070bda 0xd24699835f1466 0x2004421866b022e 0xdc11980131082) (w 0x65c01087e71076 0x212405e813d00be 0x329c054872a8043 0xd04137827b1236)) (q (w 0x66467a816b02da 0xde04d88010322 0x5b40ca8c0d0359 0x31406480550562) (w 0x454081872b0152 0x26c4008c11006e 0x28cc2f68a36806f 0x121408786ec80bf))) (q (q (w 0x1abc4d08b76814b 0x3160778e64817b 0xd9431b826302ed 0xcdc00040c98c7a) (w 0x45e0fc8000822b 0xb3a0bbc1ed0001 0xc24000419585a2 0x6661768000832f)) (q (w 0x2088c1110001 0xbc400041ad85de 0x46e168811a839f 0x2089c1130001) (w 0x41400040fd81fa 0x46608c8000820b 0x20f6c3050001 0xb2400041f383e6)))) (q (q (q (w 0x8ce198800083f3 0x2136c3330001 0x7ec00041f583ea 0x7f60fe800083f7) (w 0xc3a13ac2d10621 0xb440ff427b85a2 0xb26168834283ff 0x2167c2e30001)) (q (w 0x26b400042e38676 0xbb6538800085cb 0x2177cadb0001 0x2a2400042f195c6) (w 0xc265038000860b 0x2187cae10001 0x4040004311964a 0xcc641780008203))) (q (q (w 0x2199c7e50001 0x2ce400043379736 0xd0643380008677 0x21a1cc150001) (w 0x2ca40004395927a 0xfa639e80008733 0x21fec68b0001 0x22c0004447953e)) (q (w 0x11b63e680008117 0x2244c9730001 0x2fd400043398672 0x13ae61e80008937) (w 0x227ac95d0001 0x382c00045299aea 0x14d61688e708a57 0x32f22a3c2d1165d))))) (q (q (q (q (w 0xb9c000457b85a2 0x134e16884d285cf 0x22cbcd7b0001 0xb4419a45a995fe) (w 0x128616884a0866b 0x22d6ce8f0001 0x226400045af9d0a 0x174e6e680008b93)) (q (w 0x22eac6590001 0xb4454a45db931a 0x9ce16882728bcb 0x2304cc430001) (w 0xb44293460f8db2 0x18fe72680008a4f 0x2123c2470001 0x319c00042fb85f6))) (q (q (w 0x196642680008ca3 0x231ac6350001 0x100c000465d8d32 0xb8617080008807) (w 0x2224c4490001 0x2c8c00042298452 0xde16880368003 0x332168c6fb0c0d)) (q (w 0xc34303467b8856 0xc7428c430d896a 0x16244af830d09ca 0x12d4303899f0efe) (w 0x7e4301430d8006 0x294c27a431d8c56 0x8cc0d6451985da 0x10e4183462b83f2)))) (q (q (q (w 0x1214428430788ee 0x1a2e08786f48d07 0x1c2c47b877d10c5 0x1ca44c386998e0e) (w 0x12cc25684e70e02 0x1a044d38910895b 0xd3446b86db00d2 0xd7c73d8e7700de)) (q (w 0x139c2568b07195e 0x2c441e88b6280d3 0x1adc65789270eae 0x1be73b8e7b0d5a) (w 0x1132256c0e71221 0x146c2548225076a 0x1d5c46f8be311ba 0x1a6453486b700de))) (q (q (w 0x1be256889111a2 0x1b52259c5eb1749 0x2b1234cc9a111fe 0x1c241af83490cde) (w 0x237c30a80ef0d32 0x18ec25a88b50c2e 0x17b449686950f2a 0x3bc34c87790c0e)) (q (w 0x1a763c687788d37 0x196a268c1bd09a1 0x327a282c6290a0a 0x196e62b8cfd198a) (w 0xd4407085ed1b61 0x18dc1ec859a8d77 0xfd44c546d98c72 0x1bd60098ae88ddb)))))) (q (q (q (q (q (w 0x1bee009856f1141 0xc2c0a08cb30c21 0x1bec45346fd914e 0x1c6621e8bb28e2b) (w 0x2282362c1870d89 0x229c39cc0130aee 0x178237ec6fd1076 0x28b239ecaa7181a)) (q (w 0x1cfe1af8e771cf6 0x1bf23a7c2cb14e9 0xe0c27547518afe 0x1d4e2b988a089d7) (w 0x3a1c275873309b6 0x1d4441d81f508da 0x254a236c1110dfa 0x20f43f3851b09ca))) (q (q (w 0x12d43c644db9076 0x10f421d80a289d7 0x16840fd85508147 0x81c1068d8083f7) (w 0x1d664978460841b 0x26840bd802905b1 0x257c26d4029926e 0x1de43bf871111fe)) (q (w 0x8442386070f02 0x12d441e88371092 0x5ee28a81791092 0x363c5c6826706c9) (w 0x1c4441b884309da 0x23fc5d683d90f02 0x185c4cf86070ef2 0x1ddc368883489b7)))) (q (q (q (w 0x15e426d47678c0e 0x23fc0a744db9b9e 0x1e04388835f0ef2 0x1aac3d5414f8c0e) (w 0x347c41a478387ee 0x19bc63486530f06 0xd243d9814f1096 0x20dc421835f1a32)) (q (w 0x27c43c086b70e22 0x2f8c41e877711ee 0x373c303877f12be 0x193423188ee8f07) (w 0x373c3038777124e 0x212c337835a88c7 0x2f8c41e894308c6 0x1dfc4af87830f8e))) (q (q (w 0xd6e3f38dcf0c0e 0x306c1d5818f1a59 0x3546364463963e 0x354c2798c7d08aa) (w 0xeac23186530dbe 0x35623b84391002 0x36aa1d5c66f18d1 0x1b7e2668501037a)) (q (w 0x53c25b84af0e01 0x185c41b8843133e 0x20ec401884b1b9e 0x1b7c3f383ef01aa) (w 0x18546a6884a8f07 0x1de447f899f15da 0x2c7c1ad84df0c0e 0x373c36f87830952))))) (q (q (q (q (w 0x306a36fc0d51076 0x34b46f48841031e 0x38143e347838dbe 0x124c3d580e50216) (w 0x6f43c18aad085a 0x1e0e30387810d6e 0x249c5d68d5b0881 0x1de43bb871111fe)) (q (w 0xd6c303899f0f02 0x20dc42186170f06 0x110606a883b1b9e 0x10a46968923163d) (w 0x37e4220884b0dbe 0x212c33786df0ca6 0x16ec58f44418882 0x136c425866f0cc2))) (q (q (w 0xd7c1a4835b09be 0x20ec30387810e22 0x1d9c3e3435b81aa 0x2c7c06a883b090a) (w 0x9c414744418882 0xffc1d581c913a6 0x342c43e85bb080e 0x306c220884b0cde)) (q (w 0xd6c26680d5163e 0x1dfc4af856a81ab 0x72606a883d0c0e 0x8c0a4804d0d11) (w 0x12ac1dd852108ce 0x210c4f8851b07a2 0x1e0435b8dcf106e 0x1dfc4af877711ee)))) (q (q (q (w 0x72406a883d0c0e 0x45408b81ac809b 0x3a45ee88d2822b 0x12c15f8aaf0192) (w 0xe3c047404b8c96 0x337c19383ba811f 0x31840478c5d0962 0x20d40258b1b058e)) (q (w 0x514011814900d6 0x1c446e788371086 0x1e0434a86b70dfe 0x1ddc47b877911fe) (w 0x31c22e817b0c0e 0x20f402684e10392 0x11a2025c52101aa 0x122428c809909ae))) (q (q (w 0x13640084f50caa 0x181c3bf895f1109 0x34b2047c0d5107a 0x225408e832d0a7e) (w 0x170c056829d040e 0x2004244804d06b2 0x350404787ab0caa 0x44422e817b0fce)) (q (w 0x1bfc47b804b0f8e 0xedc42580c70f02 0x20d430387771b9e 0x34e2047c0d5107a) (w 0xe0442c85d30862 0x2b6208bc3cf003e 0xa5c08b872b11d6 0xf3c26b8cdf0776)))))))) (q (q (q (q (q (w 0x139426f88371086 0x24c5c5411789c2 0xfdc37041c98912 0x1eac20f82530776) (w 0x6d408e88eb0392 0xd6408b8d2d016e 0x20dc400884304fe 0x138427284df0caa)) (q (w 0x1c0468f835e816f 0x13413087ab083e 0x139427080b709ea 0x212c3f38d41011e) (w 0x44441a83b702f6 0x117441b88011086 0x1bfc3888dcf018e 0x257c3bb88f70f02))) (q (q (w 0x35441e86070efe 0x11aa026c04b0f8e 0x106436d870113f2 0x39bc1a58d1f0056) (w 0xa0c20f8e2518ee 0x2e32047c35f0c8a 0x12ac2b58c210a82 0x23c1268b3f117e)) (q (w 0x324322835f0506 0x181441b8843083e 0x23fc3c086950e22 0x257c3bb88f70ef2) (w 0x35441e86070efe 0x23e6e7804d0c9a 0xde26b842b006d 0x297469982b11235)))) (q (q (q (w 0x109c1d188eb065a 0xdc6968329015e 0x134400808f0f56 0x195402587c70372) (w 0x15cc4f740378fce 0x1dfc4af83d31086 0x1de447f8aed0956 0x249c64987430c2e)) (q (w 0x35441e86070eee 0x306a047c8371b9e 0x23c4528841188e 0x18dc254859304e6) (w 0x212c4d2861715da 0x31c22e81b9006e 0x249c3bc88ff1b9e 0x35441e86070eee))) (q (q (w 0x1f1c3f3810b009a 0x1174063817b0096 0x20ea01bc0d5107a 0x334a025c0370eda) (w 0x93461382ab1606 0xa0c34286e30db6 0xd7c1b288371086 0xd2c41a404d8192)) (q (w 0x12c3e3835f009a 0x181c3c087110d6e 0x12e42583eb1342 0x12ac1338b6b0dd9) (w 0x18dc6ad86450962 0x1e04388861715da 0x1dfc4af8777124e 0x138c505404d8c0e))))) (q (q (q (q (w 0x20dc421804c811f 0x12e02580d5107a 0x2c9c576876d1095 0x35441e804b08f6) (w 0x2de01b883b0872 0x20ea08bc4d71815 0x391a0bdc03708c6 0x10841d98b1f070e)) (q (w 0xdc41d87ab1526 0x20ca0e4c0d5107a 0x6ec1f8872b027e 0x181c3bf87210392) (w 0x310429283790bee 0xf1c262850702de 0xdc41d810102f6 0x12c0ea80b70f8e))) (q (q (w 0x10cc1f98be28097 0x1e043bf871112be 0x18e430c8607183e 0x20dc02587e7096a) (w 0x12e3c480d5107a 0x12c42484c702f5 0x392205bc0371076 0x4c206ac2871276)) (q (w 0x1c403586951a92 0x5a45aa8bed0f02 0x212a09fc0ef0c0e 0x20ec41b813f01aa) (w 0x1f9c0258849006e 0xb8460e40b7816e 0x2c7c0bd859d01ab 0x2dc02588491836)))) (q (q (q (w 0x192426982e0816f 0x14f426186250eea 0x2c7c0bd859d183a 0x11ec02588491836) (w 0xdc41d80b70f8e 0x11e4105860a806f 0x12e3188037108e 0x12c09e84790309)) (q (w 0x20d205bc037108e 0x2dc424813f8646 0x211c4008b590952 0x20f427e804b006e) (w 0xdc423804b027a 0xecc5458e048097 0x114c22a837901ca 0x1eac54980a3071e))) (q (w 0x70c20a84290f8e 0x1ba4298852d0382 0x12c41d80131082 0xdc42386770906) (w 0x16f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990910679371456564),(1,67),(3,9445872514449094074537),(4,1805979735667294212),(8,119860593524869),(9,2040039),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1135044006570106920),(17,153933305790469),(19,84634842762101855451463685),(20,15384823264198680281093),(24,128450877253388956818538501),(25,515044718533180521813973803150),(27,11275280424),(29,17047003262),(31,136901614182452),(32,7969880750134456926341),(34,59243416400319521383055493),(37,14429782056),(38,114852638899400974812323906),(40,56830784599541309136064328824661385220),(41,120411020517526),(45,117661570228367),(47,4612122901679660310548),(51,435607954788804544791999896000321412022276),(52,2576128492271973256361501207535641),(54,9408839372927153684625),(55,8052730667180552387098780100698137),(57,279245718563242001),(60,15436669071),(69,120960708714548),(70,15385147562957692182545),(71,1585336896212181083),(72,17114800353),(80,7564025361115448058004),(81,14161658060),(82,123708816695429),(83,1765453937969848326),(85,1153060607324987597),(88,837764099563708551),(89,1013423726082072711),(91,1013431976714371112),(92,4685968444013859700798),(93,999917878962176135),(94,695754342339143071771318714374),(95,123709554925715),(96,11437553330685045284889),(98,11807303344999421419545),(99,16979533911),(100,114859760166774358537576493),(106,9335115477818055286836),(108,9408979025201693687970),(109,972895731106242695),(110,122060287959187),(111,118761350340756),(112,34088551858198),(113,126455515504777),(123,17114833071),(126,84122639949876),(128,118208037281844),(130,10000425012),(131,55616491367525793297211525),(132,86321931657268),(134,28317776298909169624835092882556359134184931999748),(136,10268876852),(137,86321663090740),(138,6567820099297731452980),(139,7564011834922329342097),(140,10000310324),(141,5756068780064155664437),(150,21104029974474776529288369846882811928),(151,51509329287318229683920247373133037572),(152,25994340335139282386731012),(159,756674564775968808),(163,51180957174882100489991900257442799636),(166,274854728797776962301364633666),(167,1819524076835643498),(169,3547327),(170,1017926779175133331),(171,69822679785494),(180,69822679785492),(187,95119098552372),(192,5699666615676275420161756730138644),(193,14647975838706609340434),(194,9187451418594301968424),(195,1751958533391704108),(196,194067963387921),(198,154489773064237),(199,1040457422635385037),(201,6491133676272589314955955927425044),(202,102266595065909),(203,136901614051380),(204,828760198978109492),(205,972895731106570390),(212,170158797820741757707687475583432677031944),(213,4549793044062136929648818161521490805758427140),(214,846774597487591476),(217,4503227309703474267309133080502280),(229,1139541562978214096),(230,193520556802065),(231,846777896022474804),(232,139103322087600),(233,139103322169492),(234,10537312308),(237,16778936483),(238,454892702778204165),(244,1148544363515281623),(245,10773348923201055662084),(246,101716168220724),(249,92919806599220),(250,125905424130100),(252,12550823988),(253,125907236134964),(254,125905155432500),(255,774711505958502453),(256,1026915284316102788),(257,14905446627756126642193),(258,8523413694331284504783),(260,2150098843603716459575852614696964),(262,74962182358064795186700327),(263,31133049903827740552192025),(265,10847144907794660253702),(266,7674624745370176069774),(271,1126020867820282043),(272,68725987065947),(273,126455515504774),(275,136903963369668),(276,990910677626429492),(278,563003285842878534),(280,1153051260737855664),(281,103916399468596),(282,9445881507354093674656),(290,4685791280266009529418188837019673),(291,138548733771828),(293,1950092727203307561),(294,38085074311363111413989420),(296,12617964789824907059209),(297,3959873558),(300,7708187255893969360901993266790466),(302,623997043697225914418342690969),(303,102266259734690),(310,139100906020916),(312,140753461969069),(314,136351858229301),(315,846777283037152789543650500612),(316,4685909891718528278553),(317,136351858360373),(320,589386009212750467881162380231987163365415),(325,15237474527328594223126),(326,77078282337941328869294242),(329,311992929939422362203222278210),(330,136903627292767),(336,14610393331157719957548),(344,102266460979345),(349,828746454008995975),(350,2576078965300082896882224848936984),(356,138551149953077),(357,12013690932),(358,7895909093815544946774),(359,103916265316404),(360,8449491560013536600084),(363,127008761323727),(365,26389956968456),(366,68312352539015470499979442),(367,53332622934064),(369,139100905775156),(370,140754199846964),(371,633901773380099974109601497140),(372,32038674262801896899411984),(373,4686036005152478371862),(374,851275997957562420),(375,972892981387534388),(376,118210654576692),(378,69521425955105635693084806),(380,1927609366165757972),(381,1139528916379344948),(385,136903627669652),(386,828760199582089268),(387,8449622216636043550926),(388,1139514621251829812),(390,309521583406448604964677025821),(391,1022418281489924148),(392,1139529467074682932),(393,136351858229289),(394,127008962699471),(395,4612122919274464075846),(396,119996218070699937080983573),(397,1393940870750494070255879968606512303323709464),(398,1148542163887808564),(400,1135011021490192539),(401,69827377725495),(402,6247229765881803170348101124956166),(405,136904097587350),(407,9408852910117939150934),(408,66498889801911708402352180),(409,8449437541009076674612),(410,1139537709519003701),(411,140204712501300),(412,1153060607593127988),(413,68916889231285581740482612),(415,139103590686889),(416,125358822285364),(417,6789203555527171481652),(419,940927525594581006408802017330),(426,69823915677937673893593235),(427,1139537714687459534),(432,436900846270660656),(435,80273342496835),(436,77380661308244735987212496),(437,1540300898059345987),(438,11400659863431501299765),(439,13909417057456000352318),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,1540282755446136839),(446,1459221259950268420),(450,125358017388676),(452,53332153065494),(458,1013430876531531828),(459,572013783833829438),(460,990910679371259956),(464,119988322814683599352291349),(465,7674552683927042113669),(466,126457663250566),(467,126458200121478),(468,139653412798585),(469,140202833731774),(471,3579060206899621445640),(474,140204712960220),(475,4686036011202611175479),(476,115457101791187840623108118),(477,15053020595190753755202),(479,923326993851793540),(481,391843407708004377),(482,932334193106534532),(484,123709488234653),(485,986377388634980484),(486,119860593524899),(488,193520556818509),(489,114860939934234693262360653),(490,140204444344510),(493,139653278580857),(496,125909249695949),(497,140204444344383),(499,114860570999345521818648598),(500,828760198978150452),(506,14094897809210108289103),(507,21475205137),(508,115465033918169381509677135),(510,7748326147773932134452),(513,127008962355252),(514,999919528296767623),(520,1076487318427402390),(521,127008023109777),(526,15301812278),(527,1585335794821341201),(530,77379554490089513927573649),(539,1801489334743490578),(543,940931148534572090232270340162),(545,4612122919274463797284),(547,84672462872628),(548,8744788131264694026292),(550,139103523110999),(552,123709487816756),(555,391851654649405462),(559,121509860581509),(565,1540284404982276118),(566,8449572657244570042420),(568,14905446623357744545814),(569,8523395679932774629508),(582,1139534415682797773),(583,16711360564),(584,101716101103669),(585,120411020042388),(586,1013428677844287638),(588,9445881521099062771887),(589,896305396288897076),(590,1153061706769203362),(591,1787965337627672585),(592,5756068781163868618805),(593,1153061709118496990),(594,999917328870793351),(598,423386195674996755),(601,563003286044172317),(604,551314261484843848226273820464185927213077),(605,307041169708493860410606764060),(608,1153045214363517085),(611,139102919516317),(616,1153045214564819101),(629,15385147560757058314260),(631,14093884495994609393686),(632,3726481016211514793992),(634,9408623198495906701364),(635,1153045214363582624),(642,1153061708313092311),(645,9408956492909435781240),(649,42207532655818064223487422742362464392),(651,130870131137938629398536230),(659,702645114753835061),(660,55617007907890002828402740),(661,9408979012007419461684),(666,75566202645143020033753141),(668,4686036000754431860777),(673,125909249663172),(674,14648255077280829849604),(675,9372085527150213128245),(686,8523409190731657134287),(687,140203706269883),(688,15369609379),(691,77077802691065268636467366),(693,193520556761167),(698,126454038732824),(701,9334737104521325355032),(707,227056332455986),(709,38388006882169101574660118),(710,32947139744644019507281964),(711,1338760365869130634451910846971913),(712,38388006895679900456771609),(715,9445872497402972487732),(717,1639370194458083372),(724,125906430500916),(726,136903627317300),(727,846777896962039860),(731,1648378493358686254),(732,1153045214363574432),(740,120960775774260),(741,1265555480454397960),(742,3579091739244912386068),(743,1144045712428351662),(745,990907379897016372),(746,118760410341428),(748,1279107512498626572),(749,103366442246196),(754,564565947656727751402334486581),(755,1153035866635477154),(759,1144032512986611838),(760,463901001544572935),(762,66522131382280),(772,125909249400884),(775,81922609283096),(784,139102650605721),(789,842263300809064500),(791,1153045214162165920),(794,8449586170244556423220),(798,8121065517),(799,123709756219444),(800,1033125767164584837124),(802,991280),(805,66524144853014),(807,123314344747334449559617602),(808,950360687451996212),(810,17114554525),(811,563003285104361501),(812,138546787024920),(813,139103322169532),(814,103365100068916),(820,207266331443308),(822,999917878962151559),(825,139104932864184),(829,7563957791725995524232),(830,125908243038405),(831,1071983720075542734),(832,1787965337157812228),(833,8301863584571713593492),(835,1823994134176776196),(836,1842008532686258180),(837,1031445275443667077),(838,247727118509875222),(839,1261037034399662085),(840,1769972931565568044),(841,4685936918815998140457),(842,3547445),(843,125354795540508),(844,1878069771338424340),(845,74958013056127567571165209),(846,1697925785169862676),(847,3547409),(849,3252501),(851,421967749281364223386256700565464404918293),(852,4686035996358532849689),(853,140202833838225),(856,3579091736498750930966),(857,628945781760990156851004973196),(858,3514649),(859,3547417),(860,8117288054694178087052),(861,69826370789398),(862,2629917),(863,3394439627832545198100),(864,3514653),(865,3547421),(866,262473513798528459466831339524),(867,3219749),(868,3252517),(869,4685909891718998056982),(871,3252519),(872,124830113842996195069714457),(873,3350823),(874,14020912673431214268436),(875,986391683225854100),(876,14021164875011286925356),(877,1783483730447679532),(878,14794766178158820032578),(880,1842030525603495980),(883,169328750534676),(887,169882936098908),(889,6247244621162274576897000062631940),(890,136904500232278),(892,4685909891718528278550),(893,136903559782486),(894,117658012811350),(895,3547447),(896,14942340130748496445506),(897,1148548762098712766),(898,1335320),(904,3547457),(905,77379554481079015601078406),(906,117655798063190),(908,1026939472229589124),(910,3449161),(911,436899743067701265),(914,1031446924644434117),(915,80273342496875),(916,14610298737421724516418),(918,1026900988382969956),(919,1134987379439861884),(920,1143994578694602878),(921,963850593599782998),(922,80273342496822),(923,176478126571537),(924,136903559659561),(925,34088551882790),(926,77380661434355422500200610),(927,792320012448531250890679009321),(929,14093884498192760496175),(930,1035908187637710950),(931,21475172369),(932,684627416702812184),(935,707147614802567220),(936,117658012532777),(937,126458199482454),(938,1008886589873487968),(940,846844077627690171988894261273),(941,123709958054086),(942,8449347462419258081413),(944,210015244632123),(948,8523368657784918974599),(950,17114521753),(951,657604719426961424),(952,1860053722890649650),(953,3137598),(954,140754468692184),(957,3121529),(958,3449113),(962,1117012568181407864),(963,9445881510652964102334),(966,1878069770264682516),(967,4686035998007800291353),(971,3137845),(972,1153052361860325581),(978,88520953921552),(982,9408969982263881269300),(984,21475876919),(985,122414069709916001290829830),(999,21103644608692608973194863281422131204),(1005,37783433282871452972195881),(1014,1697904891965546503),(1015,1076430136238653488),(1023,16980582625),(1025,1148541614803321039),(1026,1387168612170965012),(1027,15053034108739421585474),(1031,140204712960188),(1032,114859316629765052390809620),(1033,123708212748441),(1035,170977615298596),(1039,71946615422695656987404639681611186180),(1040,17114554531),(1042,9445746397716005191887),(1045,138003474841748),(1052,76170591772475986719899784),(1058,124830113842983000930181145),(1063,58488547095799759462933123253595029532),(1065,1139537163924217958),(1066,1139533865389334624),(1067,1139536064412590180),(1070,2150158270771006118239077379776518),(1071,138555176222816),(1086,1148544913942167758),(1088,138553766936697),(1090,193520556818449),(1093,127008962355364),(1095,1153060608666992797),(1097,1116972980930379896),(1099,29140413972516),(1101,169328750534692),(1106,14093884496543895789647),(1113,15089828501747556081668),(1119,208915598770235),(1129,262474118076930293647676858374),(1131,1819524075560099884),(1133,314468810091802611547632033836),(1137,1540287703718486098),(1139,2892057),(1142,136904097587335),(1145,3468379737509561810964),(1146,3468379737509561810952),(1147,3383639),(1148,3383607),(1150,2287643992258225815572),(1151,3416445),(1152,563009333559525456),(1153,1589839396126687324),(1156,68010194893606654997430422),(1157,1720444882952609847),(1158,1261055728110739476),(1159,1153061709319880919),(1161,1860056471401062422),(1162,103374595022295088895549462),(1166,138003475005588),(1167,9445872506202152960148),(1168,1396149973036736534),(1169,140203236532443),(1170,7563957791726800871560),(1171,3383679),(1173,53332488298513),(1175,1387154318519672857),(1176,69827377963100),(1178,8302007711855222661255),(1180,2892061),(1181,140204712845519),(1183,68727664902206),(1186,421967749342211455522458759613479662010372),(1188,3137889),(1189,210562987049040),(1191,9445881510652762488994),(1195,139103590695108),(1197,3579091739247999860806),(1199,3514721),(1200,2892097),(1201,176478126587984),(1206,9445881522749269713084),(1207,520014102812356786808349774545902649942038),(1208,1720444884831944759),(1211,4685936918815998140441),(1212,391847256133115929),(1213,1143993478645817425),(1215,8191061518541202309262),(1216,1387138925356941332),(1218,2150175605558518093897895155974188),(1220,1365185175439622160390),(1221,262470492037476332793191841836),(1223,120960373522453),(1224,140754602811567),(1225,66524010659876),(1226,544965795038658580),(1228,12618036868861837647879),(1231,68727665008732),(1232,3416373),(1235,14942159953224739758086),(1239,1445703312832929799),(1240,968389378672681031),(1241,1013396238090027144),(1242,123709488152729),(1243,1720444883154198590),(1246,563009331210412054),(1247,4686036002953455116317),(1248,15839568035),(1249,8781681617762845589669),(1251,17181909217),(1253,138553902006396),(1255,1711437685778554909),(1256,136904298659993),(1257,1148544913673683120),(1261,1121498015665127448),(1263,1396185707164614694),(1264,3375166),(1265,69822679760934),(1266,1031448024223162516),(1267,1720444884832075831),(1268,628941247698974383220416757902),(1269,16980582616),(1270,95668787273862),(1271,274854729019115366590001463342),(1273,1720444885033271351),(1274,17114800344),(1276,14647106643980540108804),(1277,16980582615),(1278,175930383720496),(1279,9445881522747390787746),(1280,990910675546087557),(1281,1126024165750956179),(1282,14093884498192760496183),(1284,115461875015701),(1288,563017030140936284),(1289,563017030140919888),(1290,169328482099236),(1292,1396149973036736550),(1293,1139514621251829917),(1294,14499618258134516482092),(1296,9371945884229978734734),(1298,17181909145),(1299,118761685811348),(1300,572025880273846364),(1301,1396185707164639270),(1303,2891838),(1304,53332622934078),(1305,563017030140674077),(1306,34088417640484),(1307,34088417640468),(1308,9445804942310728138925),(1311,17181909207),(1313,16711868600),(1314,936844940499099784),(1315,1148555905367113890),(1316,69822679785510),(1318,127008962560166),(1319,122060287959190),(1320,972895730300821651),(1322,16711614617),(1324,76473265944715673285705885),(1325,76170591758970140002320532),(1326,9408839379524223475862),(1327,1017933926738911410),(1328,115457101795687044351639596),(1329,572025878663102551),(1330,139104932782233),(1332,983009019209995691254937231378),(1333,89618654371940),(1337,1139547060468113449),(1341,141303955308668),(1342,986376289861664908),(1343,138555177050236),(1344,139103590695076),(1345,2531609),(1350,980554901272097694701622673437),(1351,126458870407264),(1355,84122774044726),(1356,16980582584),(1357,1720444882952634419),(1360,140203706245310),(1364,117661570228358),(1367,1396146124611698710),(1368,6936696433977169444957),(1369,118761349423125),(1370,1139547610896007344),(1371,125909249327237),(1372,1589839394112970772),(1374,15237402456538739040278),(1375,153934379556886),(1377,1013430327178879174),(1381,9445746394417134698656),(1382,9445746394417134690464),(1383,9445746394416664912029),(1384,1040455223477985427),(1385,123709958054038),(1394,62870636617056572025143429),(1395,138551150108828),(1397,1148557009912316094),(1398,208915733127260),(1399,8781650092566125265041),(1400,1139534415280095380),(1402,986406527840714899),(1403,1720444885033402430),(1404,14611532850166615474222),(1405,9445881505702812680354),(1406,93701196901639459355156502),(1408,9445881505701738938530),(1409,14647012062339038109700),(1411,1445725305884565583),(1413,17114833101),(1414,1396163717401862163),(1415,1396149973036507155),(1419,193520556802125),(1420,125358687854678),(1421,19949194611137382822494212),(1422,108313439338637),(1429,1117015317564457080),(1432,11437373169107428777991),(1434,1035947775090065607),(1435,25503432811),(1437,138553901154425),(1439,208915598639163),(1440,9150580475938179620984),(1441,1117010915222388856),(1442,1720444884831576111),(1443,125908712800453),(1444,15385147558008279416877),(1445,1396172513025081391),(1447,140204712902846),(1449,1139548160517742812),(1450,66522131365896),(1452,1121518367771648162),(1453,980554901272097694702830632989),(1454,140204713124047),(1455,11363649242107861958661),(1456,1148557008100360354),(1457,63473212927221098099327446318045315116),(1458,9445872513349582553256),(1459,120960709066900),(1460,1711436586065633325),(1461,21475876923),(1462,19949194611138482535448580),(1463,108312969494662),(1464,1148544913740849359),(1465,1711436584051941421),(1466,1148555359436914878),(1467,762603104460553606615871422470),(1469,140203236311206),(1470,38388006895679899986894865),(1471,14093884496543492988990),(1472,193522435891277),(1473,1040453574143393927),(1475,140204712624301),(1477,932341890627543180),(1478,269902968788186869195566759980),(1479,4095636594410358423596),(1480,1139534415279980692),(1481,15089733919008555704326),(1482,1153060609606852828),(1484,139103321718937),(1486,981902380337037398),(1487,69827176415294),(1488,136354743648297),(1490,563017030140936221),(1491,2302014),(1492,34086538346504),(1493,69827377741886),(1494,208915733127276),(1496,1720480069539577939),(1497,1026939476390346884),(1498,1033125766064871907334),(1500,34086538362900),(1501,208923115118717),(1502,122105418738546643587923990),(1505,17114095737),(1507,8412697201091672653972),(1508,17114800343),(1511,9445881514501657575622),(1515,119688342092277903713206338),(1516,127008023109798),(1517,136903963369620),(1518,3456759802610970293228846808983953707041439748),(1519,16711950552),(1520,9408965495159814340742),(1521,1585335794821480477),(1524,3579091732647842619412),(1526,66522131382292),(1528,8117513229725864738840),(1529,4612122901679794528278),(1531,1265581320588156950),(1533,15436906723),(1534,9298280511169976664088),(1535,140204443983974),(1536,1144052860663341242),(1543,140203236565127),(1545,1540282755446136851),(1547,125350097264665),(1548,6493974569610130817159),(1550,139103724937380),(1554,7674638256168252850309),(1555,10330721647072387473413),(1557,2621631),(1559,8486475169637499846790),(1561,7895909108658213396501),(1562,130307430326404),(1563,1711436584656273485),(1565,4612122919274464075798),(1567,1477290084553752584),(1571,129757876101284),(1572,17114800312),(1573,129757876101316),(1574,118761685827734),(1581,563003285842878486),(1582,1711543788650594349),(1583,139103590449315),(1586,9298010288047657279635),(1590,67103352950414751847989380),(1593,544969643463712790),(1595,169328482099220),(1596,1540287703248683030),(1597,1396163716931960851),(1598,120960776290437),(1600,1148555359436914863),(1602,1008890439305035872),(1603,9408979010358152020125),(1604,16711950551),(1606,2040033),(1608,1148557009912447198),(1609,14093884498193632993367),(1611,1585335794821365789),(1612,140754602934447),(1613,15237906891035434999890),(1614,1153052361859924141),(1615,139103322169540),(1617,1153045214430691535),(1618,1396185707164614678),(1620,2576128491667288936085707345477676),(1621,124809335308436),(1622,8818611144054810575064),(1624,119305065381912),(1626,252559716987521837668862312452),(1627,1148541614534819993),(1628,140754602811582),(1629,126457864577158),(1631,1396185707164639254),(1632,1139548160517439645),(1635,6247229765881803170348101124898822),(1636,8523817015),(1639,16980385945),(1641,153933305790481),(1643,262470492037476332790507159556),(1644,1819630178432114729),(1646,1010196854899879905402200621122),(1647,119687567288493311217205314),(1649,15301812327),(1651,130857387704455),(1652,93695846661227923003334678),(1654,66524144902164),(1655,15237433991081509568537),(1656,3800421121490753363990),(1657,846844681832268992830538719254),(1658,76472675441733133644497041),(1660,71939609054679745840750600),(1661,13909236883231651323929),(1662,139103322169477),(1664,1062975421309206734),(1665,25502392427),(1666,15237582618667923464254),(1667,140204712419449),(1669,140203236565190),(1670,1711436585126035507),(1671,10939777145),(1672,767611684168060962188527058950),(1673,15503483006),(1674,140203236565158),(1675,1153060608197492942),(1676,51682885181447),(1678,1040455223410811033),(1679,1819512527802261548),(1680,119860593524790),(1682,1035947774888738918),(1689,140200551743650),(1690,53175367061162517051377537936527605766),(1691,1878069770264682532),(1694,14020966716627682312237),(1695,139103120875677),(1697,6494042131851214160008),(1699,136349642727448),(1704,1387164214124494893),(1705,1013430327178879111),(1706,93702598165064096694992915),(1707,1035951066040688711),(1709,1720550988039798831),(1710,1860056473280561207),(1713,1116971880478351369),(1714,1116976830361927800),(1715,127008761045158),(1716,1117016417612955768),(1717,136354877866085),(1718,1148554259388268664),(1719,1139548160047980764),(1720,9371945885879246176398),(1723,140754602909886),(1726,123709488136340),(1727,126454307168284),(1730,9335183031808640229538),(1732,16980582553),(1733,3468379728163712974868),(1734,8782530966338594028248931724574726),(1735,208915598663771),(1736,1143998428126150782),(1737,126455716831366),(1739,9150598490336890814584),(1740,4686035998008136097847),(1742,9408852906269715611783),(1745,9150661540731674001528),(1747,139105067114660),(1748,1139536614907412644),(1750,140202699489334),(1751,9445872513895646904477),(1752,69827176546359),(1754,34088551882774),(1757,238047824478228),(1758,9445746394417134674080),(1760,238710573137821704),(1762,9445872497402972487837),(1763,1153061706232332450),(1764,140202833797270),(1765,572008833883742228),(1768,69825297047590),(1770,127001042673703),(1772,15436906537),(1773,126458870366249),(1774,138553766936679),(1775,136354877866025),(1779,1148544363783618662),(1783,138553901154345),(1785,1387137825644060713),(1786,74959046177398833338679416),(1789,15435481129),(1791,126459139260440),(1792,126454038077464),(1794,153933305774097),(1795,238047958835236),(1796,1135044007644086396),(1798,136354743648359),(1799,139653412798505),(1802,84630194470885587897491476),(1803,792313664997628419433094897705),(1804,77078356169952520334934057),(1805,633900261816956547207403905144),(1809,633900261816956552704962044024),(1810,66524144902180),(1814,15436906617),(1815,126458870571104),(1817,15436030006),(1818,125359358943328),(1819,126459139350649),(1820,125354527105048),(1821,15302156409),(1823,1013430876867543236),(1825,247727118241415188),(1826,69820152100722944894230553),(1828,1139532215585407016),(1829,1013428677508628637),(1836,8191286718314249896081),(1837,67405252188283597323616392),(1838,193520556679197),(1839,1139547059999326328),(1841,125358352932996),(1842,1441321209106374676),(1844,391843407707971604),(1845,507587455961990950708201242668),(1850,1035908187637710949),(1851,175930383654953),(1852,515045625780947561594479673489),(1853,21475205161),(1865,139653278580839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61405b84a9027d 0xdc42384830a2a 0x29fc26580b6827b 0x2de01b8847027a) (w 0x32444ff85c11c91 0x20f401088010cca 0x4f601b8847016e 0x121c3e389771069)) (q (w 0x211c41d80131082 0x12c09e884b006e 0x844f580b7107a 0x2dc41e8037108e) (w 0x100420685de816f 0x2dc2ce8b651c92 0x113401b88470ce2 0x20f2025c04b1076))) (q (q (w 0x211c0258021191a 0x98c50a4021806e 0x2b0c6a983a4806f 0x1d8205bc47d0097) (w 0x4f65c6858d07f6 0x2de00983c7016d 0x13e50c804f1241 0x109209fc3f3087d)) (q (w 0x4c692417b8a02 0x13cc3c241858f0a 0x82e01f86728393 0x15bc46583391b09) (w 0x191c06388291182 0xa1e2bc88a684e7 0x82c2658273113e 0x14ac46f42738cea)))) (q (q (q (w 0xd44265820b1052 0x82c3ee428f86be 0x20a4265852a852f 0x245427685b6858f) (w 0x237c1a889130d76 0x20a4184827f058e 0x23dc47c81270416 0x1df448689a70ed6)) (q (w 0xa3c383870b135e 0x82c3fc428f8006 0x82c14782968417 0x82e13982e3018e) (w 0x82c44f86fb050d 0x172449a83748417 0x132c24283950452 0x82c0a0870503da))) (q (q (w 0x8a62bc88568417 0x1e12139c12711e5 0xa1e2658b0b1006 0x2b3c0938cf10ff1) (w 0x333c3c287dd0852 0xa1c2a388cb1946 0x132c28a86750eea 0x121419a8d6a850f)) (q (w 0xa1e3ff88c1050e 0xa1c147c7ff114d 0xd3c50e420b8416 0x34468889210d9a) (w 0x31e2002c2bf000a 0xc4a282f7086a 0x82e114820a850f 0x8a6105844d051d))))) (q (q (q (q (w 0x82c147c57f0041 0x214226420b8452 0xd601a8a268453 0xdba14bcab30c71) (w 0xb8630382c786a2 0x2a32168c0e505a1 0x51472e80711606 0xc9e35a895f0296)) (q (w 0x1e5ca80071a2d 0x1c245ae87b11155 0xb54194c8691342 0x1bf443482bf1866) (w 0x13545ce84d90c0a 0x8433882e50986 0x19c4172432d8e72 0x79c150877085cb))) (q (q (w 0xd7c51a8b030e0e 0x36445582a181c2 0xa7455a83490802 0x28c10b80b50b8a) (w 0x14d4218843d06ea 0x228c12b827f055e 0x14ec5fd881510f6 0x227c0ee80131142)) (q (w 0x1f441728869057e 0x30d42d186050dfa 0x19c432187390042 0x10ec16e40b5865a) (w 0xc7c16a86030652 0x205450d825f1866 0x21a415f86050dfa 0x84172801317f6)))) (q (q (q (w 0x16942d186470e72 0xb7619686710c86 0x36445583510541 0x28c2e28ab50802) (w 0x340ca86030862 0x95c13f82af016a 0x228c32185a305ba 0x14ec5fd881510f6)) (q (w 0x227c0ee80131142 0xb9443482bf0ce2 0x1f4439c8021065a 0x10da006c6050dfa) (w 0x244938771136e 0x3841af811f0e0e 0x185431188ab06a2 0x227c29d81dd001a))) (q (q (w 0x4c45085f110f6 0x227430286fd0fa2 0x21a417282bf0ffe 0xcb400387390042) (w 0x1e39c80210ce2 0x1c453833f051d 0x3637e80099632 0x96205ac1bf1cb1)) (q (w 0x1de447f87810e22 0x53a06cc77f12be 0x257c20f808f0e02 0x820a7c6070efe) (w 0xccc45641958486 0x90e2bf85790042 0x6620fac1f50041 0x224a07ec0fd0596)))))) (q (q (q (q (q (w 0x1e1209ac1350276 0x1f40104257884e 0x23fc14b8c7680fb 0x42c34142599342) (w 0x8fe11f8020851f 0xa5e103838716f5 0x33ca150ccef08ce 0x158c2b28387040e)) (q (w 0xa5c18042dd824e 0xb74381834919f6 0x1e0437f85bb024e 0x286214bc77711ee) (w 0x2e3a140c6ff0502 0x17b454d89e707f6 0x31414186f285cb 0x124388869506be))) (q (q (w 0x2d545f686450f02 0x190218fc0ef0c0e 0x31cc02783298056 0x90e1218754865b) (w 0x21a2199c62312d9 0x13e41e64339818e 0x15cc3a2433f89e6 0xdc21accc891126)) (q (w 0xd6e64488931786 0x28a42b284a91959 0x1cbc0ec873106b2 0x164c64488931502) (w 0xcfc5b783770a96 0xd6c1b8856108ee 0xd663378368867f 0x32241adc5791125)))) (q (q (q (w 0x177a19fc33f0e5a 0x95400986770b9e 0xf741de835b06e2 0x19341bf872d07ca) (w 0xd6e0098e7484ab 0x15bc5ff43699052 0xe045e188928703 0x954418837f0e5a)) (q (w 0x2eea12ac38506e2 0x181c3bc89c111fe 0xe061b880c70e5e 0x1ccc1c08c8d1051) (w 0x95612a8371067e 0x20c40488d0f1125 0xdc212ac37104aa 0x363c110433f9c76))) (q (q (w 0x115407281688703 0x27d401f87311802 0x11e412d87351486 0x841b8843903b6) (w 0x11e43a2857113d6 0xdc419f88290026 0xdc212dc7330e5a 0x23c5b1433f8e0a)) (q (w 0x344c73a408f87ea 0xd6c39643958e5a 0x1ddc422880886b7 0xd6c4498e370c0e) (w 0xdc412d833f072a 0x24fa12ac2550eaa 0x164c404861706a2 0x2a0439783711382))))) (q (q (q (q (w 0x96e1bb8b6f04aa 0x96c12a854114d5 0xf8c49f433f86e2 0x11145a381db0c2a) (w 0x182c2a585931042 0x20c419f88290cd6 0xddc540872f04b6 0x76e12a837116de)) (q (w 0x95600985770e89 0x1cbc0ed8c5f1c75 0x76c62f872d06d2 0x15e4396425b8e5e) (w 0x76c1bb8956867f 0x6121adc72f067e 0xefc1e5835b0ade 0x255c396825b078a))) (q (q (w 0x96e39781db06ee 0x87a197c4fb065d 0x1434336421f8c5a 0x41e0e2810686b7) (w 0x63a11ac66f0469 0x70c0bd418f877a 0xda62c1858c82f7 0x2e321b8c58513dd)) (q (w 0xd4436543958b06 0xa60798028874b 0x1cf21e6c6171ab5 0xafc5de43e38cce) (w 0xc2e185802087cb 0xacc01043eb8c26 0xad615a80208567 0x820f7c1ef0041)))) (q (q (q (w 0xae4010417782ee 0xabe15780208573 0x82156c2ad0041 0x20c0104085810a) (w 0x20604080208107 0x8203dc07b0041 0x85c01041f383e6 0x86610c8020842f)) (q (w 0x8210dc21b0041 0x7dc01041f183e2 0x8be117802083ef 0x8211bc2370041) (w 0xfc01041ed83da 0x8ee11d8020807f 0x8211cc2390041 0x8f401042418482))) (q (q (w 0x8f611289ec8043 0x7fa100c2250401 0x89404341ff844a 0xfc61128490810f) (w 0x46a112c22504f5 0x9ee6be84771c96 0x26521ffc1f50a99 0x28a439a84a9131e)) (q (w 0x15cc3a28d0b0e62 0x34042a6859303be 0xf141e5837506e6 0xddc0ed83ff04b6) (w 0x285439a44018afe 0x185c31b87950d2a 0x28fc12d866b0e62 0x77c2a4859307fe))))))) (q (q (q (q (q (q (w 0xddc20088930a9a 0x10040c2857703b6 0x6161e283cb077e 0x1006240830b0c21) (w 0x137220cc56f0e59 0x38942e981f90686 0xbba212c631090a 0x76c12d84251c4a)) (q (w 0xf2c1df837503be 0x19a2212c1d704be 0x164c4c986070bda 0x1de42548d368857) (w 0x614245860708a6 0xdd40ef81db067e 0x6160eb889304b6 0xb620ebc3ff0e59))) (q (q (w 0x10aa219cd371412 0x76c2a6854903be 0x10ae19f825b06ee 0x164c31d8a090d31) (w 0x23fc21981df0a9e 0x10de148823c8867 0xddc0ed857903ad 0x27420ebc42b0afe)) (q (w 0x18c40ed825d0616 0xf2c1df837504b6 0x5040eb88930e0a 0x75c12a889284bb) (w 0xdcc2b1425d84ba 0x1cc41bb85bb1a26 0x1cc41918734877f 0x89c254825b1792)))) (q (q (q (w 0x1dec02643cb83b6 0x153419f442b8c0e 0xddc0ed8515030a 0x10fe12e83cb1126) (w 0x97421c81db04f5 0x181a13dc43f0eaa 0x2f7c449443f8d3a 0x116c07784a9087e)) (q (w 0x76c12d811b003a 0x3852220c25d0e92 0x9743a48537085a 0x11360ed845b01ca) (w 0xda45bb899914c1 0x1cc41e683f91952 0xb040de844d0cde 0x9a431983d90be6))) (q (q (w 0x23dc49382d505b2 0x1c4435b86950d32 0x181c3c087790eee 0x3945ef8893087e) (w 0xd9c22084cd08b6 0x9743a481db0e4e 0xfe613d873304b6 0x1cc41e6814706d1)) (q (w 0xf643b782c10d56 0x381416a82d904d2 0x1adc34a8699124e 0x1e043bc87770e22) (w 0x1c9c1b3843f0c0e 0x1ccc12e874904b6 0xfe4241889304f6 0x7645268744828f))))) (q (q (q (q (w 0x10cc218837511c6 0x1a543bc837703b6 0x181c3bb88f70f02 0x1ccc241889304b6) (w 0x137c19f83f904f6 0x120c44987130a66 0xcfa0ecc3f904f6 0x108c21480a30866)) (q (w 0x1e0434a837703b6 0x224c12d86070ef2 0x1b6219fc3f90906 0x1de447f86170af2) (w 0x152439643758eca 0xf6425c837516d2 0x185c5768bad0b26 0xcfc0ec866f0e62))) (q (q (w 0x1ddc47f88f7037a 0x3bc00e86070ef2 0xddc0ed8367028e 0x9743a4851504b6) (w 0x1ccc1fc84831126 0x3bc21f414784f6 0x51c25484cd003a 0x1d241fc84831126)) (q (w 0x240200ec25b04ba 0x51e20d84b10b32 0x1a2434383bb1a3e 0x3c407485f10712) (w 0x3847348c5b03b3 0xd9c39a82bf024e 0x1d5412e87490e4e 0x4c3a2825b003a)))) (q (q (q (w 0x1d1213dc27b0e66 0x1534396856d077e 0x9ec449842b030a 0x76c12d872706ce) (w 0x97400e875506ee 0x9541ff8418803b 0x1d1400e837703b6 0x75c0c2c8930026)) (q (w 0x76e5a282e883af 0xc04162828905c9 0x363c06c425585fa 0x147c1f9877911fe) (w 0x2bf206cc77f12be 0x2da412a425b8dfe 0x95630b835113ce 0x25415980810199))) (q (q (w 0x1e040128dba819b 0x3bc303831f16aa 0x9ee2bf88dc804b 0x1fe2159c2b90cf5) (w 0x452172c7dd0d1a 0x231a089c5fb0226 0x97a08ac8d10026 0x72218fc2b5055e)) (q (w 0xdfc2a841c989f2 0x17f42a1433f8b3e 0x1324453848308a6 0x10e471f436786fe) (w 0x15cc43e88a086eb 0xdfc1ba83bd06ce 0xb4465543678992 0x7d44298b3b1a02)))))) (q (q (q (q (q (w 0xef419f818f0b3e 0x13241bf83750782 0x63a168c57f0ae6 0xa640db43778782) (w 0x173c06b85230536 0x46c25085e30bd2 0x1eec04d82b90d56 0xb6437886b51c0a)) (q (w 0x39421487dd077a 0x7dc0fa8d011956 0xcfc2cf83ed03be 0xddc46585770852) (w 0xdfc1e083bd05a2 0x35e24184850992 0x75a08dc0c70fbd 0xac0f5429980fa))) (q (q (w 0x1a44160889b05aa 0x4cc0eb429b8d8e 0x4c54742c1826e 0x1c044fc83e485a3) (w 0x135c1bf845a85b3 0xefe14f802086ef 0x7de29e81f7156d 0xbc21e0c383144d)) (q (w 0xa2446943e58706 0x23fc493825487db 0x1e043bc87770dfe 0x65e0cb861284ab) (w 0x31321f9c439185d 0xe401a405980b2 0xe602a8058806b 0xd0416581f50331)))) (q (q (q (w 0xb44456405983da 0xfe61858a5485a3 0x8fe0ca8d93047d 0x61220cc2b50329) (w 0x6d40b5816d0162 0x15dc1fc40b18362 0x22d2219c013115e 0xb1a21fc4330ae6)) (q (w 0x22dc435860710fe 0x10cc45a845d10aa 0xa0469a443f887e 0x13c1ae8b0d1696) (w 0x1c441a782bf0496 0x22b2140c6950dfe 0x15cc2bc88af1a2a 0x10fc45c8433116a))) (q (q (w 0xa1e17982868883 0x22d403e80830485 0xff2121c1110866 0x2dd4212819f087a) (w 0x15bc45782190436 0x7d445681f3190a 0x1eb440c81771a66 0x77c71281110372)) (q (w 0x10fc45c8433116a 0x4440f98c8502b6 0x22d40ca81df1c4a 0xfdc663419f8866) (w 0xafc55785170256 0x67c04282430f6e 0x1a5438888b110fe 0x1e0437f820718f6))))) (q (q (q (q (w 0x67e21988b50c0e 0x145c09580c9198d 0x67c0f682bf155e 0x23fc220820718f6) (w 0x1de438886ff0d2a 0x21fc43586070f02 0x22d442a88b71162 0x22d20cfc45d0866)) (q (w 0x67c14f84330c8a 0x67e21988b50afe 0x3062121c3d906d1 0xf7c24c42f380f6) (w 0x168c19986430612 0x5dc0ca43338c46 0xff610b805704be 0x10965a384d716cd))) (q (q (w 0x75a219c2191acd 0x4600880170036 0x209200bc4cf097e 0x10c0ff401b89f2) (w 0x168415a85e88883 0x114e0fa8550889b 0xbd627d8d9d05e9 0x118e5a3859f08a5)) (q (w 0x16ec4e982710519 0x198420482f484e3 0x13ec21c84770eb6 0xff61fe823a8813) (w 0x6400780150039 0x16e4317801088d3 0x222a23ec477159a 0x7c42a5448983e2)))) (q (q (q (w 0x20c00e44918b56 0x67c44e449980fa 0x7ac3648762897f 0x34cc2e8866283d7) (w 0x114c0fd85f7093a 0x75a0fdc50f07fe 0xabc1fe81950106 0x3f408485290c56)) (q (w 0x11b2229c1f503da 0x7ac36c446d83da 0x12766bb801083d7 0x42267c66f0756) (w 0x540eb44d3815e 0x1a62007c019001e 0x226a00ac6e706d2 0x3c4126861b03d6))) (q (q (w 0x1b94155841f002a 0x19141af82830536 0x1a54064877f12be 0x1e04388877911fe) (w 0x1c4406440198c0e 0x1de447f87810d2a 0x31dc71286ff0d4e 0x7ae30387810d2a)) (q (w 0x1f4a126c1770831 0x199c487429b897e 0x107e28480108833 0x9c45b884290021) (w 0x19bc27d84a30bee 0x4cc24c44db9246 0x141400844dd82ca 0xcce49d86670666)))))))) (q (q (q (q (q (q (q (w 0x140621985f71901 0x90615782190481 0x3d419681870d41 0xac30387810dfe) (w 0x7ac0f38505800a 0x1b3c6aa86808a33 0x389428c8c768a43 0xc7c51c4519861a)) (q (w 0x140c2af894f179e 0x148e33789230b76 0x4218ec31d04bd 0x14962fc86290aba) (w 0x10da294c1f914bd 0x37ca21bcd15181e 0x18a4008452b857e 0x13ec33783ab0cbe))) (q (q (w 0xccc2e183088757 0xa943224333901e 0x248c3cc801089f7 0x3892296c5bb0cde) (w 0x1d42c7432d865a 0xcb61968c768a63 0x2d84261c4c30021 0x72299cb0b1276)) (q (w 0x1ec040819102d6 0xae449284d70136 0x5ae3b68574803b 0x257c5f184b501b1) (w 0x15e436240d98efe 0x38cc6138e250323 0x1c4459d835f0192 0x2cdc3c086950d6e)))) (q (q (q (w 0x14cc303877911fe 0x14ca0b5c16b08d2 0xe0c0fd44699a0e 0x11a62348b3a8a6b) (w 0x15429bc1f50041 0x1561ce847500ba 0x195400884631c59 0x14d4716439d8fee)) (q (w 0x4041ce84a503ae 0x181c06c85730fee 0x5ac001843908d2 0x943f5416b9c5e) (w 0x81c2b3439d8006 0x4744908aaf0692 0x10e42e3839b08ea 0x5ae007816a88c7))) (q (q (w 0x31da234c09b0565 0x1bfc71280d90a0a 0x2a82252c7810d2a 0x20ac5ba45059856) (w 0x291a29dc0e50692 0x16ec5ba87030866 0x284008453f801e 0x44c2ff8b7516e2)) (q (w 0x195417681d7035a 0x3c21c8b830202 0x14ec1af40a183aa 0x178c1ef83dd18ee) (w 0x118c28280110b4e 0x1e0438886ff0d2a 0x122420e831f0c0e 0x14042dd855f04be))))) (q (q (q (q (w 0xc72089c00f02d6 0x345429e84030432 0x36471a431d801e 0x5dc30380a10d2e) (w 0x2204280855f04be 0x5ac2dd8113063a 0x3c29984390006 0x37240d084088143)) (q (w 0x136a089c66f08fa 0x44e089816b801e 0x286287857f0142 0x2d9a0bbc10f04b9) (w 0x71449241a1968e 0x11ec08880de838b 0x53c0ed425d8872 0x134c06541db96d6))) (q (q (w 0xae4065c1bb124a 0x109c00843dd810a 0xf7e15c89250196 0x1cfa204c49114b1) (w 0x2c2231c4e30836 0x3c04980991a66 0x1c4434a8e6489a7 0xf7e0dd83de89b7)) (q (w 0x52c3d784e380ca 0x14f420445059c0a 0x1eea204c00f0b3a 0x138e702814b09c6) (w 0x13a420b85b30171 0x10841ee87ba8a77 0x17dc24843dd882a 0x23042ce864914b2)))) (q (q (q (w 0x42248c00f1436 0x17842fb85c507c2 0x2c2c28543e18bd2 0x14722a1c00f16c2) (w 0x12ec2748417145e 0x1dcc4db44bb86a2 0xa145c7454786a2 0x234425d8874850b)) (q (w 0x1c741d944bb9122 0x278c1af85590e16 0x178c2138d6306a2 0x12442ce82af0b8a) (w 0x1f74465856f1182 0xafc2a188df0c42 0x6ca248c4c70f0a 0xe6c5ec8d63040e))) (q (q (w 0x2cac3c284910826 0x237c21c8351098e 0x21d431087dd0a86 0x12a41e783d70836) (w 0x12ec2a388748367 0x12a42a188df0366 0x6ce4fd81790c62 0xf5e3d883270e1d)) (q (w 0x104e072816910e9 0x21d2014c0290e11 0x117465880ef07ae 0x150c46f889111a2) (w 0x104c22a44918ff2 0x10e42a188df0922 0x3fc3b481848827 0x12a420944918872)))))) (q (q (q (q (q (w 0x149c1f944138366 0x2f6c63e83f90942 0x104c009843908f2 0x1f720d9c4a90366) (w 0x2a0c27144138eda 0x68470644a198ee 0x3c4340872907de 0x195425080e901ca)) (q (w 0x234443a82bf0be2 0x1fe425584b11122 0x237425a84131196 0x2ee20d0c4a90366) (w 0x68446f43198632 0x8ec103873a8343 0x12ee15f8a3503be 0xe341bc85cb0291))) (q (q (w 0x20ac581849f082e 0x2dd436d898b0d0e 0xd241a7834b1a3e 0x77407280e90976) (w 0x21d413a82bf0942 0x19540a0889111a2 0x97c13084891182 0x143c2af8501063e)) (q (w 0x237c20981a10b76 0x1fe425584b10952 0x3c0d988dd096a 0x32c408584548343) (w 0x77621c845d0fba 0x55c5d580f10f9d 0x21d41c6c35102d2 0x224446881dd0827)))) (q (q (q (w 0x1fe425884a90342 0x6860d988dd096a 0xe406d83bf06c9 0x40c4d083cb0e12) (w 0x1ff401d887918ee 0x2f6c63e8bc901ca 0x684254843908f2 0x2f44364039896a)) (q (w 0xf2c5a38505008e 0x1fac081850d0a0e 0x372c0b4835310e2 0x11e00180e509be) (w 0x2f64b882590f35 0x137c18580470f96 0x11e45ed8c7d1486 0x185c21c8b59044e))) (q (q (w 0x6842548039001e 0x29ec51f4039896a 0x3940b48876808f 0xe402384a917b6) (w 0x1e1201cc1b30342 0x377c023c315031e 0x36e32a857d1182 0x234406d841311bd)) (q (w 0x36e3fc81dd1122 0x1c3c45e88830325 0x1abc35a81e51342 0x2fa40a58dc1082e) (w 0x141c0728b4700ee 0x89c5ed84df0a1a 0x12ac06d800f16b2 0x12a401c84b50962))))) (q (q (q (q (w 0x1fdc08587d68207 0x1f5408587f48343 0x79628687248367 0x2f6c0d085710366) (w 0x3c0098b59044e 0x12d425880db0206 0x230206dc0390952 0x1fe4263857d008e)) (q (w 0xe406d88dd1196 0x6ce2bb80388207 0x307446041038206 0x1dc6e084f103be) (w 0xe40818ddf01de 0x377a081c0db11ba 0x32c45f88c7d0922 0xe4254845d0872))) (q (q (w 0x152201cc1030fba 0x2e542fb8a810882 0x27ec46641038b3a 0x6cc01c801301b6) (w 0x36e33881028073 0x22e443586170179 0x11e45e484df1912 0x217c007843916b2)) (q (w 0x2f601c84a913f6 0x196c33a818b08f9 0x1494251410383a6 0xd6433782f50852) (w 0x12c3c2418b9006 0x154c1e484290846 0x2f401c88b508ee 0x13f463e84728097)))) (q (q (q (w 0x10e4254804b1196 0x2f401c88b508ee 0x44c46f404b801e 0x6ce03d81d68227) (w 0x8d433784d10021 0x21423441d3837a 0x23444df8874844f 0x2f402582358ff2)) (q (w 0x1dd400d80108097 0x237a00dc675091a 0x237421c804b0316 0xe445a84fd0036) (w 0x22d423b84a9017a 0x7a201cc0bd0072 0x200c21480111246 0x1db446f404b86b2))) (q (q (w 0x2e542ce83e0817b 0x7a611b85508317 0x217211bc2ad1a85 0x62a156c38b0726) (w 0xbc1be42f58c4a 0x2e0c0fb81d6805f 0x252c45243598872 0x2c0c0a4437d882e)) (q (w 0x103c72d438b893e 0x13cc27c83068727 0xefe3778c76860f 0xf2e26b84c50021) (w 0x1ecc1b282671a3d 0x47c38486af0d36 0x17c27583bf0246 0x143c29988dd05ca))))))) (q (q (q (q (q (q (w 0x234401c83d711be 0x1f743fc80ef1122 0x397c2a1405f801e 0x397446d42679276) (w 0x1d5c062835f0a36 0x1ad435b89a10e1e 0x34c35f40c58d5e 0x12403881310586)) (q (w 0x3bc06281450296 0x146c26f8532818b 0x1adc275875711ba 0xb0e00780390d5e) (w 0x5f446e86c105f1 0x4c428780d30a66 0x3c448803908ba 0x5140a5804900e2))) (q (q (w 0x117406288df0586 0x3bc44888d10072 0x22d43ee87f900be 0x17e1a88ba68093) (w 0x1c3c5eb895f162d 0x3841af8a311606 0x138c07880c586a2 0x17c19188dd098e)) (q (w 0xafc44888d10072 0x38626c854281a7 0x1e34357865509c5 0x146c09f851e8263) (w 0x1adc47f870f0eae 0x2e2a09fc6af0d6a 0x2040088b4309a6 0x19540dd80cb003a)))) (q (q (q (w 0x1eec26f84150572 0xe40e6851b0a3e 0x143c5ba88ca8197 0xd241a7861517ba) (w 0x2d241af8b3f0c72 0x1d3438886ff11fe 0x3c407480cb0eae 0x38446e813101ca)) (q (w 0x234401c80d311be 0x21d415f88b51122 0x237a065c7dd0092 0x147c070841708c6) (w 0x4fc387875711ba 0x17340a586b50d6e 0x2244468803900ee 0x12406588b50fba))) (q (q (w 0x234415f80c481a7 0x38446f88751122 0x1c4423140e18072 0x284c5088795082e) (w 0x42098c61715da 0x15f45c588c1084a 0x143c2698a5d0562 0x6ec09888df0caa)) (q (w 0x2afc495811d0f76 0xe407088dd027e 0x3c4007889111a2 0x1f7402480d301ca) (w 0x42024c0cb116a 0x3c12f40cb80a6 0x3860078a4681a7 0xc22098c00f05d9))))) (q (q (q (q (w 0x3c580417d801e 0xb0e0078afa84bf 0xf12172c00f06e5 0x3c1a142ed801e) (w 0xc26007849a85f3 0x37121a1c00f09e9 0x3c6d74373801e 0xf160078cf4877f)) (q (w 0x31b21f0c00f0b2d 0x3c239440f801e 0x109600785e68827 0x34ca1aac00f06a9) (w 0x3c5b04441801e 0x11a600789fe88c7 0xac2146c00f0519 0x3c19842b1801e))) (q (q (w 0xa3e007828e8663 0x321a1f1c00f07c5 0x3c6e34473801e 0x2c600780b088fb) (w 0xc7a229c00f08a5 0x3c1fe431f801e 0x7ee00781fa87fb 0x148a138c00f04e1)) (q (w 0x3c199448d801e 0x3e00785348667 0x11dc67e85e50929 0x6a24ac0490872) (w 0x126e23b84cb060e 0x8d408944bb8092 0x12ec089c8dd0092 0x8d424a8112846b)))) (q (q (q (w 0x40e08180488227 0x12c46f832310e9 0x12401c8477099a 0x126089810311ba) (w 0x1242025c3550309 0xf02081cbc718fa 0x1db4024410f821e 0x10e472f81028227)) (q (w 0x40e22e81411962 0x1da4023810f0095 0x10e422e81411962 0x3ac079812e8097) (w 0x84447c8169057e 0xd443d889e30e0e 0x224422e826711be 0x1fe415f80490282))) (q (q (w 0x23444df80bc81d7 0x3ac46e40bd8092 0x21d446587f9017a 0x2f640298102817b) (w 0x81c09c847b0096 0xafc02488df13c6 0x237a05ec0bd04ce 0x234446e89bf0226)) (q (w 0x2f643a80bd0ff2 0x58c0af80fb0931 0xaec083889281d7 0x7740cd8b4081f7) (w 0x50423d80530872 0x12605e80490272 0x23b406e83c1081d 0x47414a851a80a7)))))) (q (q (q (q (q (w 0x2f63c681450e9a 0x374081c35b05d9 0x1324008410f83ca 0x66a089c4f9060e) (w 0x2cd2097c2ed0276 0x7044da8acb1b7a 0x58e0f2832a8277 0x38e11d80e30329)) (q (w 0x233c43783231199 0x52c03880c4830b 0xafc47088d500be 0x17c09f80bc80bf) (w 0x124c0878b4680bf 0x58a062c3c10ff6 0xc0c06283230bde 0x17c07280ef0782))) (q (q (w 0x39402940c588f2 0x4fc50880bd09be 0x31443c88770c2e 0x21aa029c4790006) (w 0x2f645c885f0646 0x322423c89eb00a6 0x32fc0688c7680a7 0x1e5437b86951b1a)) (q (w 0xd44576821104b2 0x1f2c5248617057e 0x11e452189eb17fa 0x1f5c00185410872) (w 0x14e02987e10026 0x14e02983f11485 0x3160098ddd0309 0x314191856f10d9)))) (q (q (q (w 0x1efa062c013030a 0xfcc41c811d19a6 0xf4005803508be 0xc0c5ed8bb30ffa) (w 0x4fc02f80e501de 0xc06288e110f2 0x4c21c847913d6 0x2f201ac0530a2a)) (q (w 0xd423c89eb1912 0x4c2b787d6806b 0x12402980350faa 0xd60248bc90072) (w 0x15dc01cc5391199 0x4c4f58e0f1bf6 0x21ba029c4010902 0x27d402940398072))) (q (q (w 0xd602480350902 0x362a024c18319bd 0x34641c483bb1726 0x17e0c0814480a7) (w 0xeec24f8b930351 0xe3c11684e519be 0xef42118e1a817b 0x334c4738884818b)) (q (w 0x17a40558da281a3 0x238a055c7750bc2 0x1ab44d088f7125e 0x235c682410f8d5e) (w 0x2d6c3ab874b09b6 0x43c0a587b3093e 0x48409280ef09ce 0x49c43a410f99e2))))) (q (q (q (q (w 0x229c3ee816399e2 0x2e0466f4183806a 0x6564bb8874830b 0x35b423941a9914e) (w 0x6a446f81dd9616 0x1a3a0d4c8dd09b2 0x22cc5c980710302 0x346425883bb00a6)) (q (w 0x185c2738a6306fa 0x49c0ec8db480e3 0x237c32a82bf0942 0x229c1c7822d00e2) (w 0x1f7444888d1006a 0x76646581830ff2 0x8d603283df1ac5 0x1fe40d481d910e9))) (q (q (w 0x232c3ee88b50306 0xf0c43a4183806a 0xd445387dd0353 0x1f743c7887483b3) (w 0xd4453833511ba 0x1c04258813e84cf 0x49c6da8d1f0292 0x229c468889110ea)) (q (w 0x98409fc7dd006a 0x1394280855f01a6 0xcd446e84df09c2 0xa562dd8035114e) (w 0x49c61d84b100a5 0x229c468889110ea 0xaee3ee80350442 0x237c32a8235052a)))) (q (q (q (w 0x229c19a88dd04ce 0x7643fc87dd006a 0x377a0c1c8b50306 0xd445388dd066a) (w 0xa9416d41d98306 0x1f7443a813f024e 0xd445384e509c2 0x22d40c1807703b2)) (q (w 0x22d40ec82bb0fba 0xcd40b188ca827f 0x60e3ee8035114e 0x1fe469f84d11c45) (w 0x4fc33a84cb0306 0x1d620c1c8dd09be 0x1abc35689a111ee 0x1f740b187f883b3))) (q (q (w 0x229c46e83351196 0x34fc3c24163806a 0xabc0e882679ad2 0x132c0b18373018a) (w 0x58e46e813f0cea 0x1fe407781d90295 0x7663ee8035114e 0x99c31780d71c19)) (q (w 0x19d426581bd018a 0x60c0b1807703b2 0x237419a88cb071e 0x4fc3ee8035114e) (w 0x229c0d487f8818b 0x74a06bc7dd006a 0x237c0b1c4cd0caa 0x229c43a812702ae))))))))) (q (q (q (q (q (q (q (q (w 0x60e09f87dd006a 0x90a0d4c0d709be 0x1a643878e6516ee 0x1abc35a89a10f1a) (w 0x1aa443a41d38296 0x229c3ee80c50352 0x140c0c140c5806a 0x35c09f80c511be)) (q (w 0x35e26c81dc818b 0x16e4f4840b00b5 0x2c209fc5130789 0x258c3d840b19aca) (w 0x3cc30e8cd68307 0x5a45cf8b070836 0xd4427387b10306 0x5a637c812b0252))) (q (q (w 0xeca0c1ca2f1109 0x1bac38d8981176a 0x6a61a8838f1a0a 0x76615f88171455) (w 0x84c369875f0b01 0x840ef81a903b2 0x11641bc83850a82 0xa4404984150876)) (q (w 0x9fc11b8a4507be 0xf141138085027e 0x5040c187bb0572 0x4a408e835109ce) (w 0x42c26c86f90256 0x5a43fc81b911ba 0x229c28a889111a2 0x24e06288df006a)))) (q (q (q (w 0x8a412781ff1839 0x56c26c83c5020e 0x2212083c1b90216 0x232c08387bb0312) (w 0x1fe40498693044a 0x224437c811d02d2 0x229c27380c511a2 0xd446e88df06a2)) (q (w 0x50415f8351025a 0x229c46f84e7018a 0x139c1cb4093806a 0x3fe07f8176820f) (w 0x1d1a049c09310e9 0x1182096c88512c2 0x23dc1c3805b1762 0x1fc6fa405b924e))) (q (q (w 0x32e40a9875680ff 0x118c2548e5f039a 0x137c049813f8cce 0xd7c07986c482a7) (w 0x1c443c68d37011a 0x1d5c3a6861b1316 0x73450982a70546 0x54c46e84b50cae)) (q (w 0x138443a88d11122 0x108401a88a709ca 0xce0198b86811b 0x397c23e8427015e) (w 0xae43338b0b08c6 0x6fc26f81790126 0x3ce062808d0f76 0x240204bc0970565))))) (q (q (q (q (w 0x7bc20a827d0b26 0x34a04ac0cd012a 0x6c43c280ad02ea 0x3360df80b5036a) (w 0x5fa0a9c4271cf1 0x1054044851f1272 0x59c0d28c250186 0x175c57280208187)) (q (w 0x1b411182c30cc6 0x1e143148b750186 0x25422080cd02a6 0x6fc0bc800b012e) (w 0xae446e84b5010a 0x5fc35e835e8017 0x6bc044834902ce 0x1b605482f3036a))) (q (q (w 0x34c3c2809d0565 0x6c4056817102e6 0x2140df80b5036a 0x77c10380208113) (w 0x2241a48a350e76 0x2c6b2806d03ae 0x237416484b50572 0x1eec0df808501e6)) (q (w 0x24c06284df011a 0x2e43a82bf02f2 0x397c51883491971 0x2c2c6b684630952) (w 0x145c66340218cce 0x4ac17b82630d2a 0xb7c22187570252 0x12d45f18c3b1462)))) (q (q (q (w 0x2244005802111ba 0x21d415f809311a2 0xca005c035114e 0x11f421380af056e) (w 0x118c3dd8e5f037e 0xce3338b0b027e 0x185450987db1309 0x232c1a4834f16ea)) (q (w 0x22442bb8db504a6 0x12d415f809311a2 0xa466c408991ba 0xf3c66f870113f2) (w 0x56c03f81730f0a 0x6c4054816701fe 0x234444880b5036a 0x229c27284e109be))) (q (q (w 0x47406281bf006a 0x186c0f182088053 0x28cc51a873b04c2 0x4a401483490882) (w 0x12d449587bb0112 0x1384272803311ba 0x314468889109be 0x21d415f81790126)) (q (w 0x2c1128035114e 0xd3c0f1881e8053 0x110c30d87570252 0x2e945f18c3b1462) (w 0xa401088dd096a 0x24c46888750016 0x256a005c035114e 0xd92010c4b50966)))))) (q (q (q (q (q (w 0x3552014c35f0406 0x27e407a843518f2 0x268463b8a150056 0x1c1c38488f911ee) (w 0x1c0435186cf0052 0xce27284e119be 0xf7a044c4b10635 0xdec4c4408d810a)) (q (w 0x23dc63b8a151826 0x14743ab874b0d2a 0x22404687bb0066 0x2344448865507ba) (w 0x1fe404980c50282 0xce01a88a70016 0x7840f182d919bd 0xaa449588970962))) (q (q (w 0x22627284e1057e 0x31dc50a832908e1 0x23e44d08b310a56 0xafc66c87070e12) (w 0x8541a480b0811b 0x109c057824b0746 0xf3c5c087850eae 0x139404487bb0e02)) (q (w 0x6e444884df09c2 0x2374019808d0caa 0x21d404987f901ae 0x229c06281410016) (w 0x3ea044c8d1006a 0xf2c08e809b0d72 0x6e41f783890f0a 0xca43c640958216)))) (q (q (q (w 0x30ec221874d0256 0x25438084b11702 0x22409682210f76 0x23444488655011a) (w 0xcc11280c50282 0x2c3fc80d711ba 0x21d401a8093114e 0x18bc27b8d968017)) (q (w 0x704242866f196e 0xcc4df88de8067 0x21d44688ccf11ba 0x226062800b116a) (w 0x35a453e8d970a5d 0x71c24280a5007a 0xf60858813099a 0x35944d980bf0931))) (q (q (w 0x2c45a8485007a 0xf604487f9018a 0x2c45a81c10189 0x2e644df88dc8113) (w 0x31446887f90112 0xa3a044c00b116a 0x21d401e8089044a 0xf6062800b116a)) (q (w 0x31400580331169 0x1152005c03d11be 0x1bf43e8403d8146 0x23600388a88113) (w 0x24e0dc84dd01d5 0x24a04ac84f0a35 0x26e08580978616 0xe243588b930c9d))))) (q (q (q (q (w 0xafc09382730be2 0x2f40a386da813b 0x94c07880e90d02 0x49c73485f1041e) (w 0x121c04b40a3857e 0x5e400987d70342 0x2960938156812f 0x2be1c684b10645)) (q (w 0x21a2058c4e906f9 0x21ec451808d015e 0x2272057c00b006a 0xd400580af191a) (w 0x2be41ef82cc815f 0x3814032849f0f6a 0x1c243ca8d7703a6 0xd241a5834f0d6a))) (q (q (w 0x47c37889a10d2a 0x21ec7218c77146e 0xafc2f8866b1146 0x2c00988a1011a) (w 0x15bc01740b5806a 0x268438e8a150766 0x1d401487090e16 0x1ed40dd801c805f)) (q (w 0xfbc20b8011005e 0x12c425582ad0776 0x30cc32a80e51146 0x3c4343808d0282) (w 0x2d45c9871701d2 0x19ac4e3889d0be2 0x21a415f80131142 0x21ec00580af1156)))) (q (q (q (w 0x1cdc014402f806a 0x109c2888aee8053 0x741d380110b82 0x1ed41ef81bb00f6) (w 0x1954343802f0052 0x39461980f101d2 0x21a415f85f1016a 0x22ac33589c7113a)) (q (w 0x228c43d8141015e 0x2c01a80131142 0x7601a800b0e72 0x1d5a014c12711f9) (w 0x2e0426f8a1304b6 0xeec04e84b10836 0x49c1c7838918b6 0x2be04081b2805f))) (q (q (w 0x2d3a05ac0a50039 0x2c2c4bc83491bce 0x2c00988cd119e 0x2d7c46240bf803a) (w 0x399417f818b050e 0x23dc38782af1a7e 0xdcc26f89a111f2 0x23cc35786ad0d6a)) (q (w 0x1ff40a284d90052 0xe3c15f88e111b2 0x7409380bf19e2 0x18a473580108187) (w 0x197c2e0826111aa 0x139433082c315d6 0xd2c1a784df09c2 0xc01488f30692))))))) (q (q (q (q (q (q (w 0xa600e81270016 0x1fcc31180f7077d 0xe3c061802910be 0x7409380bf19e2) (w 0x369c5ca40298016 0xec3fe84d91d26 0x740938cf111c2 0xd245ae849c8187)) (q (w 0x2c2c005801d12f2 0x170464e847c818b 0xf7c3de40cd968e 0xa1a06bc06500ea) (w 0x2af412f82ff04c2 0x1ab464c88f911ee 0x35c47a814909be 0x23541c781270caa))) (q (q (w 0x3c406180c50ff6 0x2fc67882bf0052 0xa600e8127016a 0xe3c0518c5b0139) (w 0xc46788d91172 0x984161409d824e 0xf3c029898b09be 0x1fdc32a83d50022)) (q (w 0xe240058013118e 0x1a5419240a3803a 0x92468187950ade 0x28c2f88b93005e) (w 0x36d41298349069e 0x49c15f800318b6 0x331a017c0ef003a 0x347c55e86eb0ade)))) (q (q (q (w 0xafc2f8838f024e 0x1d41ef87b68147 0xb0c26f88f500ca 0x28c13086550882) (w 0x49c15f85f10d0e 0x1fcc45880e901e2 0xbc457838f01de 0x74001809d1cd2)) (q (w 0x2d4014800b0026 0x21b417a8b948053 0x13641b982af0ade 0x21bc001810f0fd6) (w 0x21ac00588710026 0x1704261402f803a 0x1d65858c9108d2 0xbc43c8b0b1b5a))) (q (q (w 0xbe014800b10ee 0x1c6273822100e1 0x4c437801d0006 0x2e02051c00b10e2) (w 0x49405e84b11572 0x61202fc05f0242 0x1c3c3be895f0632 0x8c205ac35f0e16)) (q (w 0xf2c008882b0b4e 0x326412f83d50cbe 0x2e0405e40bf8caa 0x2d4387812512be) (w 0x1fac05f834906be 0x17c07280ef01d2 0x137c64c825f056a 0x4c4378003003a))))) (q (q (q (q (w 0x2c051887910e2 0xc0c0850480bf 0x1c5c0d540b590e2 0x2d40788b930286) (w 0x12c43f580530caa 0x17c18b8d190042 0x28c43c838f045a 0x21ac4378871005e)) (q (w 0x4c00e80030052 0x271c00540298016 0x9e442f40298052 0x294437402f90ee) (w 0x14e005801d0026 0x294438807110d5 0x19c433b802f0006 0x14c005801d0052))) (q (q (w 0x29ec04e8878805f 0x19dc3358013005e 0x7600e800b0052 0xa600e857700a5) (w 0x2c0098c49119d 0x50400e83f10052 0x36a00ec01d0aee 0x19c426c888f067a)) (q (w 0x1782014c59d0016 0xadc2d080990d66 0x1384110402f849e 0x21bc0b487f680a7) (w 0x4c46388cf012e 0xd400e80890006 0x42c049405f8016 0x24e24383ea80e3)))) (q (q (q (w 0xafc16a89891429 0x4a409586eb012f 0x1be40b480999a0a 0x1f843e584e706a2) (w 0x2c00180930fb2 0xd400e808900be 0x1c40b487fa813b 0x2ff446a848710ee)) (q (w 0x2240018a7b0fbe 0x2c3388035003a 0xd4404c86f880e3 0x2241c784e70042) (w 0x26a04cc035003a 0x2643e587eb090e 0xe3c00584e70042 0x26601a801d0112))) (q (q (w 0x2c04c83f90fc1 0x7402f809d00e2 0x1c604987ca80bf 0x17c00580131c01) (w 0x280461a4099803a 0x6e40ae891f08b6 0x1fdc0d0802909b2 0x21bc37c8169023a)) (q (w 0x22402f80030ce2 0x2642438035003a 0xe40058013118e 0x15dc005805f0026) (w 0x4c02f8e0f00be 0xfe43eb40298016 0x2d7420f40398026 0x2c3358b0b00ea)))))) (q (q (q (q (q (w 0x12d403681d680bf 0x1f040ce81a702e6 0x19546bb84a7085e 0x33422285f70b82) (w 0x152c2f0844b0706 0x7c42d0833f0aa2 0xad42b787d5089a 0x27d426f8c9904be)) (q (w 0xe428a805f0fbe 0x74014866b0126 0xf54008406d8016 0xbf40ef8349067e) (w 0x1d0437586ff142a 0x22400584670516 0x26615f8035003a 0xf7c2c980cd03d1))) (q (q (w 0x17ac3d186370572 0x257c3ca88e3110a 0x1bac378869511ee 0x264094812b012e) (w 0x1f0432a856f0faa 0x1f7c624806d0042 0xe41c7807100be 0x19ac04980350112)) (q (w 0xe6005801d0052 0x1f5a02fc71903ad 0x19ac00e8013144a 0xe42bb800b0052) (w 0x74646829a8053 0x2e014800b006a 0xc9a00ec003064d 0x181c3bf800301de)))) (q (q (q (w 0x15fc00540298016 0xe642988cc806b 0x21b2036c0c711c1 0x2a038c86f188e) (w 0x940054093873a 0x25e2bc800a804b 0x228204cc2b90475 0x21e204dc8cf0142)) (q (w 0x363204ec8690142 0xafc1a88b0f009e 0x15e443780a38dfe 0x221c00586070f02) (w 0x181c0518780814b 0x10cc20440b58016 0x10743f5853d09b2 0x1e042bc80250146))) (q (q (w 0xc052800b0c0e 0x2f60c780108147 0x10cc1e580d3043e 0x14f424487fb017f) (w 0x21dc4408029062a 0x29400580a3116e 0x21a443d80b48053 0xa600585790052)) (q (w 0x2d4c2f48627063d 0x33f424d8c351cc6 0x2433a8c9f0996 0x13f456883588013) (w 0x24454888108ee 0xa605280290016 0x28e1ed803b1839 0x29643e84071a15))))) (q (q (q (q (w 0x188c333889f0946 0x22a2051c0a30142 0x28c05ac8e10142 0x2c04d800b0af2) (w 0x16146ae88708147 0x181c01487770b12 0x21da014c00b0146 0x181c3c086ff0182)) (q (w 0x2c01480c70016 0x14f416e88768147 0x23dc47085bb1102 0x181c3c086ff0eee) (w 0x28c005845d0072 0x15fc0058029018e 0x130405e40298016 0x28e21684cd02f6))) (q (q (w 0xc5429e8489017d 0xc170800a817b 0x21aa061c029017f 0xc06188710856) (w 0xda2061c0290016 0xb1c01440c58af2 0x1eba066c00b0c0e 0x2b4c216811d19a6)) (q (w 0x1adc04984fd0792 0x21a400586070f02 0x30c00180cd10e2 0x1a5440880c48127) (w 0x249c3c08711079a 0x185c31b83d90eee 0x24c4303877911fe 0x324c45840c38016)))) (q (q (q (w 0x13443540c58b0a 0x1de447f8d030006 0x1bfc060800b0c0e 0x13600586070f02) (w 0x235a060c36b10fd 0xd3406184b90192 0x1e0434a871106de 0xf64681877711ee)) (q (w 0x23fc30b86371262 0xc00586070ef2 0xa4049804d0a2a 0x309c6818190809b) (w 0x1c4435b88ff06be 0x19143c0877904c6 0x24e00586071c4a 0x22e2061c00b013a))) (q (q (w 0x30a064c89d0142 0x2c02680290afe 0x17f429e8bc68187 0xb7407285110a12) (w 0x1e0437f8ced052e 0x2c303877711ee 0x1242a240cd8b76 0x1ca407880e91166)) (q (w 0x15ac5c081930776 0x1c4444388af00a6 0x23dc3c086950d6e 0x340c3bf895f0eee) (w 0x2c303877911fe 0x14e04988788093 0x340c04985790031 0x2c303877911fe)))))))) (q (q (q (q (q (q (w 0x64066886a8033 0x1814245804900a6 0x117402680290016 0x58c3fb40198186) (w 0x233c44380250a06 0x81c04c87be804b 0x49c557827519a6 0x1adc37f804d0c0a)) (q (w 0x2c06186070f02 0x1234026803b10f2 0x340c0268019004a 0xa4303877911fe) (w 0x66005857f0016 0x21da012c0c7116d 0x201436a40298672 0x2c2b980188093))) (q (q (w 0x1e0438887b08033 0x2c3e880a10fc2 0x13600c87cb0032 0x181a01bc03713f9) (w 0x1f2a026c00b009a 0x15ec3ef8003058e 0x2c02686070032 0x129424687d280a7)) (q (w 0x1f7c3eb87d90006 0x1f8402686070af6 0x24e005801900a6 0x1f5422080a50a7d) (w 0x389404981e704c2 0x117402987e10f96 0x6400587d7009a 0xd5a00cc00b0ae6)))) (q (q (q (w 0x1354261404d862a 0x21f421b878680a7 0x15fc00c40938cde 0x28444f40198016) (w 0x2843f84099918a 0x12c466e40a58ffa 0x1e0434a80488187 0x1fda024c77911fe)) (q (w 0x58a066c7fd091a 0x12400a40d78a06 0x563c086950ef2 0x12606482e110d5) (w 0x3625f800d1151 0xf6c20e800305c1 0x1fba06dc00b0142 0x74426f85df053e))) (q (q (w 0x4400d84290b46 0x1dd41a88d1d002e 0x11fc06d88810cea 0x2841ed841d0032) (w 0x2c71a800b1632 0x363200bc00b1c5a 0x1bfc01b804f000a 0x164c5d687950e22)) (q (w 0xb4c16a81df188e 0x1504001835106da 0x9c42514005857e 0xd9c19784230037) (w 0x14455887d0cde 0x12fc434800d1146 0x552002c0170032 0x1da407f81d713ca))))) (q (q (q (q (w 0x7dc244843901a6 0x14f4219831508fe 0xc024800d8032 0xde0058005002e) (w 0x30743c081df1c0d 0x21ac45b80498c0e 0x2c0028037001a 0x1dd409d4005802e)) (q (w 0x11fc05f88cd0cea 0x22bc04d88a110de 0x1600c800b000a 0x3621184ff0035) (w 0x220200bc41d0015 0x1400580c7017e 0x12341ed401b802e 0x640cf801b0016))) (q (q (w 0x39401e401b800a 0x312c00a890906fe 0x164c1ec81c1152e 0x23fc1a483530c6e) (w 0x24c43bc836f0952 0xc01486170c0e 0x64242854108ba 0x2c346c640158016)) (q (w 0x181c3c086ff009e 0xc00a82bf06a2 0x640028541033e 0x56005801b03ee) (w 0x36337800d0a59 0x11540ae843d0931 0x39425481c11b22 0x1de447f86990c76)))) (q (q (q (w 0xec62385930c0e 0x12140fb800d00da 0x67c00a800b0032 0x5600c80050036) (w 0x43200dc00b1c5a 0x964254861b18ba 0x1264067843d08aa 0xe0c0e082c102ba)) (q (w 0x31dc1a3802b01ca 0x21bc15f8e250502 0x1c4437f869511fe 0x150430387810ef2) (w 0xe446380030036 0x11740058015090a 0x1600c8005033e 0x3fc1aa80df1a41))) (q (q (w 0x10e410287690e6a 0x7dc29e886908f6 0x280a00ac019002e 0xb9406980e1087a) (w 0x342c60784330912 0x5e29e81f710f2 0x56c2b4822f0a95 0x21402d85930216)) (q (w 0x1e945d687eb0b62 0x22144e78c930f5e 0x19342738029152e 0x640fb853d002e) (w 0x1ddc493845d0a2a 0x1de447f877f12be 0x542a980050c0e 0x56005841d0016)))))) (q (q (w 0x640a0830d03d5 0x110429f40178016 0x342c43e8489080e 0x150400b88e10037) (w 0x23fc59b801508ba 0x154c00286070ef2 0x146200bc00b018e 0x1a5437f80190282)) (q (w 0x2c00286070f02 0x2cdc00b8881006f 0x181c063877911fe 0x5e00a800b0aa6) (w 0x29405e801b1155 0x5c303800301b2 0xf60058553000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990910679371456564),(1,67),(2,56081535901736),(3,139104932773974),(4,1139534408903737384),(5,983093),(6,140203236565217),(7,9408870920112965058600),(8,14631420108),(9,2040039),(10,126997217321000),(11,1040400788994039848),(12,1245237),(13,1148544913942167592),(14,1062190941012775663368541511700),(16,4612122919274128392221),(17,153933305790469),(18,1008874494372872279),(19,84634842762101855451463685),(20,117656066662454),(23,633902075390193923040501538961),(24,128450877253388956818538501),(25,1148554259522068600),(26,434217),(27,37782843032115782573531176),(28,1035945570361876582),(29,17047003262),(30,8523427155646102282280),(31,136901613223976),(32,7969880750134456926341),(34,59243416400319521383055493),(35,9150625517982573060216),(36,9335092958713157705781),(37,9150625517982371225720),(38,1139537714687459543),(40,56830784599541309136064328824661385220),(41,16980353230),(42,4645221509601186605065140856848424),(44,7969682571959239868456),(47,1026939472229482628),(51,435607954788804544791999896000321412022276),(52,2576128492271973256361501207535641),(55,8052730667180552387098780100698137),(56,1062939678858838070),(57,279245718563242001),(58,1153061709319971038),(60,15436669071),(61,79723788034088),(62,84121834545192),(63,9150274191577006022776),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,684622468900487209),(68,117655797940248),(69,120960708714548),(70,136903559970902),(71,4259921471596003737765284261618336664658493484),(72,17114800353),(73,9408879935014976536617),(74,7139715221655244075063428449320988),(75,827445),(76,1026889992394014806),(77,1035897191648772182),(78,69277353426998),(80,17114521721),(81,9445773423162395173009),(82,702630819223224348),(83,1765453937969848326),(85,77380587624860028671230072),(87,80274080735272),(88,572024229798355023),(89,1013423726082072711),(90,1134976383652405334),(91,136904298946775),(92,4685968444013859700798),(93,999917878962176135),(96,1540354226386559043),(97,123315045764145496264917058),(98,14094321348458006274135),(99,16979533911),(100,1008875593884500054),(101,972895730838110358),(102,8301737463987246006300),(104,436900842579345425),(105,12483674284),(106,9335115477818055286836),(107,17114603677),(108,1697925785505513501),(110,122060287959187),(113,8486331033006531444776),(125,5030493191096055084262149191770232),(126,828752501658509364),(128,118208037281844),(129,972895730904744068),(130,10000425012),(131,572013784035156030),(132,86321931657268),(136,10268876852),(137,1031448024693031127),(138,8053940326),(139,7564011834922329342097),(140,10000310324),(141,684615321202122776),(151,65289927305011402011459716),(152,103915527053364),(154,9150553418602596302968),(158,519972560360672178024530102026839299309612),(166,274854728797776962301364633666),(167,314474553374939047715848863761),(181,140203236532439),(190,139100905914420),(195,1751958533391704108),(198,154489773064237),(202,74958086829590317701455897),(203,1153058408301273140),(204,828760198978109492),(205,972895731106570390),(207,123155570753623),(214,846774597487591476),(226,7563957790077264994440),(228,9150598493086072537208),(229,1139541562978214096),(230,193520556802065),(231,846777896022474804),(234,10537312308),(235,9798992004),(237,34896919883391286129840085021057396595902613127208),(242,125909048418501),(245,20771641868174867050215462886978060312),(246,101715093651496),(249,90718635196456),(250,125905154768936),(251,127008962027560),(252,12550823988),(253,9408870920117192917032),(254,125905155432500),(256,1026915284114505769),(261,1139536065151549495),(262,74962182358064795186700327),(267,96218475716648),(268,127005338427432),(269,127004801294376),(273,126455515504774),(276,9335079406134445023319),(281,103916399468596),(282,74961444303654261075681289),(284,6789194543930004275240),(286,95668719894569),(287,8486331026406911295528),(288,1040432680737505320),(290,4685791280266009529418188837019673),(291,138548733771828),(294,828757448319205416),(296,12617964789824907059209),(297,3959873558),(298,113945944534679557234941974),(299,9150566960191360868472),(302,118211258556468),(310,139100906020916),(315,846777283037152789543650500612),(317,138555109113897),(322,4095636594410358448172),(326,9408970011955728621740),(327,123707407442073),(329,311992929939422362203222278210),(331,113950667378609957139570713),(332,689131016531509288),(333,123159664394264),(336,8377481994372554904779106902286358),(343,11879702568),(344,12483698833),(348,11879456808),(350,2576078965300082896882224848936984),(352,10268893316),(355,13909417057456000352311),(357,12013690932),(359,103916265316404),(360,136904500314208),(363,127008761323727),(365,26389956968456),(367,53332622934064),(369,139100905775156),(371,633901773380099974109601497140),(372,32038674262801896899411984),(373,4686036005152478371862),(375,972892981387534388),(376,118210654576692),(377,6493974569610130808872),(380,828760199649271860),(381,1139528916379344948),(386,828760199582089268),(388,109411407282228),(390,309521583406448604964677025821),(391,1022418281489924148),(392,1139529467074682932),(393,136351858229289),(394,127008962699471),(398,9408879935013968576552),(399,12483698728),(400,1135011021490192539),(401,69827377725495),(404,1365185175439756402694),(406,767615916109437416138644619288),(408,8117540254073347932212),(409,1148557008570081332),(411,140204712501300),(413,68916889231285581740482612),(415,15369609380),(416,125358822285364),(417,1148513574035103796),(432,436900846270660656),(436,4021840609816753848364),(440,33551455035463848864268334),(442,123709823836356),(443,1031443075682246804),(448,208915598680155),(452,53332153065494),(453,119996218070701036592578564),(457,8228180198765087563912),(458,32946918338680239438708780),(460,990910679371259956),(464,119988322814683599352291349),(466,572010484828921878),(468,139653412798585),(469,1148541614467678398),(471,3579060206899621445640),(474,140204712960220),(475,4686036011202611175479),(476,115457101791187840623108118),(480,1031443076353261701),(485,14832746653),(488,193520556818509),(489,114860939934234693262360653),(491,314468810091671995611082858516),(493,139653278580857),(495,981871040161447976),(496,1153060607593136180),(497,1148557009174233277),(498,1031442522436575284),(499,114860570999345521818648598),(500,828760198978150452),(502,274854729018971232707811794950),(506,14094897809210108289103),(507,21475205137),(510,56221839806623085169639464),(511,1031448572635545640),(513,127008962355252),(514,999919528296767623),(520,1076487318427402390),(521,1040453574210543748),(524,140204713033943),(526,15301812278),(530,140751448563901),(537,127008761045032),(539,1148544913941979177),(543,1008890437694128215),(544,17114325164),(547,84672462872628),(548,8744788131264694026292),(552,123709487816756),(553,1031410636598706216),(555,391851654649405462),(561,140204712902876),(565,1540284404982276118),(566,8449572640197643239464),(574,140754602811564),(580,127008962355240),(582,140203236532264),(583,16711360564),(585,120411020042388),(589,139103590686935),(591,1787965337627672585),(598,423386195674996755),(607,123159664861280),(611,139102919516317),(615,140202833707198),(631,14093884495994609393686),(637,8120541225),(640,1148544913472086056),(645,9408956492909435781240),(656,8052884166304888524987180295176196),(660,1017933926738911284),(664,163422896224259110650868023305),(667,8449401510561984184360),(669,572013784035090494),(671,9408879931164336685096),(686,8523409190731657134287),(687,140203706269883),(693,193520556761167),(698,126454038732824),(707,227056332455986),(709,38388006882169101574660118),(712,38388006895679900456771609),(717,1639370194458083372),(724,125906430500916),(726,136903627317300),(727,846777896962039860),(740,120960775774260),(746,118760410341428),(748,1279107512498626572),(749,103366442246196),(759,1144032512986611838),(762,66522131382280),(772,125909249400884),(775,81922609283096),(784,139102650605721),(789,842263300809064500),(794,8449586170244556423220),(798,8121065517),(799,123709756219444),(805,66524144853014),(808,950360687451996212),(810,17114554525),(811,563003285104361501),(812,138546787024920),(814,103365100068916),(825,139104932864184),(830,125908243038405),(831,1071983720075542734),(836,1842008532686258180),(837,1031445275443667077),(840,1769972931565568044),(841,4685936918815998140457),(842,3547445),(843,125354795540508),(847,3547409),(852,4686035996358532849689),(853,140202833838225),(858,3514649),(859,3547417),(865,3547421),(872,124830113842996195069714457),(875,986391683225854100),(877,1783483730447679532),(878,14794766178158820032578),(880,1842030525603495980),(890,136904500232278),(894,117658012811350),(895,3547447),(896,14942340130748496445506),(904,3547457),(906,117655798063190),(910,3449161),(911,436899743067701265),(916,14610298737421724516418),(924,136903559659561),(929,14093884498192760496175),(935,707147614802567220),(936,117658012532777),(937,126458199482454),(941,123709958054086),(942,8449347462419258081413),(948,8523368657784918974599),(958,3449113),(962,1117012568181407864),(967,4686035998007800291353),(971,3137845),(982,9408969982263881269300),(984,21475876919),(985,122414069709916001290829830),(1014,1697904891965546503),(1023,16980582625),(1027,15053034108739421585474),(1031,140204712960188),(1067,1139536064412590180),(1071,138555176222816),(1086,1148544913942167758),(1090,193520556818449),(1097,1116972980930379896),(1119,208915598770235),(1131,1819524075560099884),(1142,136904097587335),(1147,3383639),(1148,3383607),(1151,3416445),(1153,1589839396126687324),(1157,1720444882952609847),(1158,1261055728110739476),(1166,138003475005588),(1171,3383679),(1188,3137889),(1199,3514721),(1207,520014102812356786808349774545902649942038),(1211,4685936918815998140441),(1213,1143993478645817425),(1215,8191061518541202309262),(1221,262470492037476332793191841836),(1224,140754602811567),(1231,68727665008732),(1240,968389378672681031),(1243,1720444883154198590),(1246,563009331210412054),(1249,8781681617762845589669),(1253,138553902006396),(1261,1121498015665127448),(1263,1396185707164614694),(1264,3375166),(1266,1031448024223162516),(1267,1720444884832075831),(1273,1720444885033271351),(1274,17114800344),(1277,16980582615),(1278,175930383720496),(1282,14093884498192760496183),(1296,9371945884229978734734),(1304,53332622934078),(1305,563017030140674077),(1314,936844940499099784),(1316,69822679785510),(1319,122060287959190),(1320,972895730300821651),(1325,76170591758970140002320532),(1330,139104932782233),(1332,983009019209995691254937231378),(1337,1139547060468113449),(1344,139103590695076),(1350,980554901272097694701622673437),(1356,16980582584),(1364,117661570228358),(1368,6936696433977169444957),(1371,125909249327237),(1374,15237402456538739040278),(1375,153934379556886),(1385,123709958054038),(1395,138551150108828),(1400,1139534415280095380),(1402,986406527840714899),(1403,1720444885033402430),(1404,14611532850166615474222),(1411,1445725305884565583),(1413,17114833101),(1415,1396149973036507155),(1420,125358687854678),(1421,19949194611137382822494212),(1422,108313439338637),(1429,1117015317564457080),(1435,25503432811),(1437,138553901154425),(1441,1117010915222388856),(1443,125908712800453),(1445,1396172513025081391),(1453,980554901272097694702830632989),(1461,21475876923),(1462,19949194611138482535448580),(1464,1148544913740849359),(1465,1711436584051941421),(1466,1148555359436914878),(1470,38388006895679899986894865),(1471,14093884496543492988990),(1472,193522435891277),(1473,1040453574143393927),(1479,4095636594410358423596),(1480,1139534415279980692),(1487,69827176415294),(1488,136354743648297),(1491,2302014),(1492,34086538346504),(1494,208915733127276),(1497,1026939476390346884),(1501,208923115118717),(1507,8412697201091672653972),(1515,119688342092277903713206338),(1520,9408965495159814340742),(1521,1585335794821480477),(1529,4612122901679794528278),(1531,1265581320588156950),(1543,140203236565127),(1547,125350097264665),(1550,139103724937380),(1563,1711436584656273485),(1565,4612122919274464075798),(1567,1477290084553752584),(1571,129757876101284),(1572,17114800312),(1581,563003285842878486),(1582,1711543788650594349),(1586,9298010288047657279635),(1598,120960776290437),(1604,16711950551),(1609,14093884498193632993367),(1611,1585335794821365789),(1613,15237906891035434999890),(1618,1396185707164614678),(1624,119305065381912),(1626,252559716987521837668862312452),(1629,126457864577158),(1632,1139548160517439645),(1636,8523817015),(1641,153933305790481),(1649,15301812327),(1651,130857387704455),(1652,93695846661227923003334678),(1660,71939609054679745840750600),(1661,13909236883231651323929),(1669,140203236565190),(1670,1711436585126035507),(1676,51682885181447),(1679,1819512527802261548),(1694,14020966716627682312237),(1699,136349642727448),(1704,1387164214124494893),(1707,1035951066040688711),(1710,1860056473280561207),(1713,1116971880478351369),(1714,1116976830361927800),(1716,1117016417612955768),(1719,1139548160047980764),(1720,9371945885879246176398),(1727,126454307168284),(1732,16980582553),(1740,4686035998008136097847),(1742,9408852906269715611783),(1748,1139536614907412644),(1752,69827176546359),(1768,69825297047590),(1770,127001042673703),(1772,15436906537),(1773,126458870366249),(1775,136354877866025),(1783,138553901154345),(1789,15435481129),(1791,126459139260440),(1792,126454038077464),(1794,153933305774097),(1796,1135044007644086396),(1799,139653412798505),(1803,792313664997628419433094897705),(1804,77078356169952520334934057),(1815,126458870571104),(1817,15436030006),(1818,125359358943328),(1820,125354527105048),(1826,69820152100722944894230553),(1838,193520556679197),(1851,175930383654953),(1853,21475205161),(1865,139653278580839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730338 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2d400a80490015 0xf60058017007a 0x5c01e80970131 0xca416a40178016) (w 0xf600c814105a6 0x2a024c47b149d 0x5600b80151992 0x640a080030579)) (q (w 0x14200bc351057e 0x23dc37f80190282 0xb54169802b0eee 0x181c3c08695057e) (w 0x30c61b402b8016 0x139427086e10e02 0xcb4015834b1a3e 0xc5a581eb1aa2))) (q (q (w 0x1bfc15f80190282 0x1de447f87810d2a 0xdc005830d0c0e 0x181c3bc88ff166e) (w 0x5459d800b018e 0x2a015c00b018e 0x1600280378ae6 0x15cc04d402b8056)) (q (w 0xae00580150056 0x2c2b9801510dd 0xedc719402b8056 0x14015800b002a) (w 0x2c06380151676 0x1600580150ea6 0x21ba015c5730071 0x1fda027c003058e)))) (q (q (q (w 0x5c01b88cd0c42 0x1422e80150032 0x6600a800b1c66 0xbac57b87970079) (w 0xd4415f82110aae 0xdc0278606806f 0x1422e8a49002e 0x38cc00c800b002a)) (q (w 0x541d4800b002a 0x1600580050142 0x2e5c8867d15e1 0x5636b81170021) (w 0x5e4628c47119d 0x2a02002c0350009 0x140fa81ed061e 0x44402c812e8033))) (q (q (w 0x141f2843908f6 0x22c029857f006b 0x75a01bc005048e 0xf63b4839b14a2) (w 0xf446585770069 0x10e4045805307ca 0xdc0028a6508f6 0x11b201bc005048e)) (q (w 0xdc12380c70afe 0x2644029403d800a 0x199c40783b502fa 0x141718cc0809f) (w 0x144171844880a3 0x123a02cc0b3000a 0x44400c405b800a 0x12a45184019800a))))) (q (q (q (q (w 0x8342f58c9a80db 0x37445cf85bf0e0e 0xd44273817d0f62 0x18545cf4097800a) (w 0x232c03680970c92 0x1a4c1a8859d09ce 0x666c488750032 0x646c4804f11bd)) (q (w 0xcc200cc6fd000a 0x2bc448e868b00b2 0x1214265800b1722 0x140888019097e) (w 0x141238037007a 0x34c00285288017 0xc5421983ff168e 0x66002853d0806))) (q (q (w 0xde2bf88a91676 0xa401ec1270749 0xdc22e800b0fbe 0xc7421e8244809f) (w 0x146078d0b03ee 0x15cc01c857f00b3 0x117400587df0a2a 0xa402788e1006e)) (q (w 0xe2027c03708ba 0xd4422e85731c8a 0x1b600587df006e 0x13c45b800d1675) (w 0x1174014806d11c2 0x33241d44037806e 0x14da027c0a10032 0x14157821700f6)))) (q (q (q (w 0x13c00c8e3280db 0x7d460e802a809f 0xae0028037009e 0xb8c18886010359) (w 0x13201bc00503aa 0x136002859d01aa 0x10e422781e50175 0x14082811903ae)) (q (w 0xae2bf802a809f 0x1ee26c891d00a1 0x25e002803f0c21 0x25c059c0131bdd) (w 0x2d601588dd08f2 0x2c3ee8cb1012d 0x1ca205dc45d0056 0x257c4db8e5d0716))) (q (q (w 0x39c07689270efa 0xf5c383870b0e1e 0x14ec02887f906be 0x6454088cb0bee) (w 0x7d446883510b3a 0x25a028c0050006 0x14446f40bd88f2 0x1405e88750666)) (q (w 0x2fe08c83c080a3 0xac05a80510175 0x14424d88b480a3 0x14605a802b017a) (w 0xac05a804d1bbd 0x13605a89fb00a2 0x7d40ca8c1d1195 0x7d46d44051800a)))))) (q (q (q (q (q (w 0x14445a84cb000a 0x134453800b0fba 0xc7a028c02b11ba 0x199c40780ab04da) (w 0x145424580050b3a 0x237c46e804d0016 0xed2055c02b00a2 0x237c05588b50996)) (q (w 0x14601588dd00a2 0x1ee00281d500f5 0x235c055c61f173d 0x39ec73b87b30db6) (w 0x2d6c3ab87110d6e 0x139c68c806f095a 0x5f205ac89111a2 0x2d446f880f1c32))) (q (q (w 0x142ce807b0ff2 0x2c3ee85150916 0xac46e804d114e 0x17140e5405180a2) (w 0x18941738b470846 0x19d46b783e10bf2 0x14445a84cb0b3a 0xae002802b11ba)) (q (w 0x4c46689771c11 0x21dc002803f10be 0x2c3ef804d011a 0x2cc01540518056) (w 0xfc54c405180a2 0x1a4c4ed40b3800a 0x19c43ff860d0536 0x1405980130fae)))) (q (q (q (w 0x144015800b011a 0x103402940b5809a 0x203c1da807507c6 0x1f8403ac6650b3a) (w 0x144015800b016a 0x144059802a8017 0x49c5fb8abe816b 0x139c2bb886f0177)) (q (w 0x2d43ff80131bb6 0xac026808d0016 0x1d4707400b80a2 0x1832026c0130166) (w 0x13203ac005007e 0x2e01580510016 0x1012015c5750fb9 0x3f400881d7092e))) (q (q (w 0xd423d808b07ca 0x6419f802b03da 0x11b43e8402b83ea 0xae002802b000a) (w 0x1422986090689 0x185c1a88b9e806b 0x146005804d89ce 0xaa045c3b70fb9)) (q (w 0x1740b0405180a2 0x9bc0eb807d0472 0xbbc0fc83450706 0x19440cc828f01fa) (w 0x4440f68485039e 0x140fa800b0c62 0x1f5c5dd8c4680bb 0x181c3bc88ff0ae6))))) (q (q (q (q (w 0x1f74002800b03ea 0x1174028829b00ba 0x12c6ef402b8056 0x12e01587510afe) (w 0x95a028c0050e9d 0x35c40b78a45038a 0x1760df897f1442 0x23600281fd0eb9)) (q (w 0x5b44ef8ab11a19 0x177c158820d0b26 0x109c2088393073e 0x193428a8679002a) (w 0x105461f40b38c62 0x291411583790ad2 0xd742a685bf043a 0x17405982cf0262))) (q (q (w 0x6fc1a8800b0c9a 0x75c05480fb0a7a 0x444028807f011a 0x2f8c46587f9000a) (w 0x23fc38e895f0d26 0x1eec08e87110dfe 0x1e843cd879d0f3e 0x28141db8b7d0b16)) (q (w 0x17600584e706a2 0x14bc25483230015 0x4421181c11ad2 0x121408889e50c7e) (w 0x142bf805d087e 0xac6a3802b0096 0x12e1658af48057 0xc3c0e781f90069)))) (q (q (q (w 0x18c40fa81ed07d2 0xd600281110016 0x4d4237405d8afe 0x10e412e83e50a16) (w 0x1fe00280891962 0x23600281fd156d 0x1443d6815914b5 0x2346b28893036a)) (q (w 0x102c5f083c70bf2 0x303c21b887d080e 0x15dc465853d1a16 0x237c088800b0c62) (w 0x1fc019800508ba 0xac01a805d11be 0x28400d85748067 0xcc3ee802b0fc2))) (q (q (w 0xae01987dd0afe 0x75c1c180810089 0x6ec01780d300da 0x7d40ea81010c56) (w 0x4140cc402f800a 0x6445740338596 0x2dfc0ed8362806b 0x1c4400183511a7a)) (q (w 0x249c3bc88ff0f02 0x11630b86070eee 0x15cc0058019118e 0x227201ac573006a) (w 0x2c01a88a3008a 0x6402c88aa806b 0xac01a85730136 0x15cc36888ae806b))))))) (q (q (q (q (q (q (w 0x2c30387770f1e 0x10d42c38728808b 0x1ac13b8b1b0a42 0x2e042b585f50046) (w 0xc2b980d9028a 0x257c3c086b70dfe 0x1ddc47b846b0efe 0x17600281270c0e)) (q (w 0x1ae01580350016 0x1ac45c80591c5d 0xd422e802b008a 0x114406b88aa806b) (w 0x2e3a022c005014a 0x164c06988bf04fe 0x18ac4508c470912 0x7d4005845103aa))) (q (q (w 0x646bf406b800a 0xfec2b9806b0fe2 0xd444f989e71a7a 0x1e0438880450c2e) (w 0x1ddc493877911fe 0x75a022c00b0c0e 0xe6458e81c305e6 0x11dc1ba87bf0b92)) (q (w 0x1ae00284390142 0x1ac45586ab0f69 0x9841fb8c5d0952 0x334c1d08e0480d7) (w 0x61c36d86e30556 0xa0c1a8834b00d6 0xd9459b835f053e 0xc318804502f2)))) (q (q (q (w 0x23fc3c086b70e22 0xd400586070ef2 0x1405f40458056 0xb141c883ec80d7) (w 0x2af469e83010b0a 0x15cc1a889e7194a 0x1bfc38881270c2e 0x249c3bc88ff0f02)) (q (w 0x33ea036c6070eee 0x15a414e83870692 0x17440698219015a 0x5c46780a30b42) (w 0x18ac06b831f0f7e 0x140fa854103aa 0xeb431e83e6802f 0x39c2fa864b0a62))) (q (q (w 0x5c066890d06ca 0x1de447f87110006 0x49c35b8cd311ee 0x1ddc3c0806d0ae6) (w 0xac022800b0c0e 0xbc6b14017806a 0xa8c34880a6806b 0x27f45b583f7004e)) (q (w 0x279a013c7110d3e 0x1c8c3d083b30aaa 0x38145b6802d004e 0xbc3dd8d630842) (w 0x193446880030246 0x6446586170162 0x5c3fc802b0016 0xd40154027800a))))) (q (q (q (q (w 0xb63268019002e 0xb401580270291 0x2e9c51980170ff2 0x193431883510cf2) (w 0x5c45a800b0c2e 0x224c02a8784804f 0xc7c080800f0caa 0x10e43fc81d50c56)) (q (w 0x5c0fa833f0a16 0x9942ec402d800a 0xd941a48d1f036e 0x12d438886c306be) (w 0x6b419081b6806b 0x152c13085ff0882 0x2e0431d85930b36 0x13c01a87570f2a))) (q (q (w 0x1ecc03c81fb0eca 0x47408f812308ea 0x234400186310a82 0xcfc28580190872) (w 0x12d40bc802b03ea 0x140058017005a 0x88c573865c806b 0x2d0c23a80611126)) (q (w 0x6421c8631001e 0x5c0fa833f0a16 0x3e002800b02f2 0x1946b182b90a6d) (w 0xd40a44045800a 0x5c016800f008a 0xd3c1b4400f8056 0x18ec1af8b810696)))) (q (q (q (w 0x63447f870f0eae 0x3c35786b50d6e 0x2c2a0802d096a 0x5c45a802711be) (w 0x9e08e8ad2801f 0x394134826b0061 0x4f4344804506f2 0x81c108837508aa)) (q (w 0x12a425784b7100e 0x9c19189bd0602 0x1c3447c8927161e 0x2e7c2d985b50e0e) (w 0x185c1a88db106be 0x10e446880030a82 0x7d419f81c908ee 0x11443fc800b0056))) (q (q (w 0x229c00c88cb001e 0x1972013c005002e 0x1d6c4498cbb084a 0x237c33783ab1b3a) (w 0xcfc00c81c9004e 0x11dc035843903ea 0x1400b88a7001e 0x4254818c801f)) (q (w 0xd3c5c084311316 0x23dc55e875708ca 0x8d40a486ad0d6e 0xc3fc81d50926) (w 0x50422e848b11a2 0x49c1c48c5b04a6 0x19a013c005116a 0x1d3438888ff16e6)))))) (q (q (q (q (q (w 0x39c64b86570eae 0x52401181450762 0x12d409382530006 0x18ec5c08394805b) (w 0x1adc0c688ff0eae 0x9c25a802d0d5e 0x150402c88cb071e 0x237c22e88d10006)) (q (w 0x2c1c48c5b0f1e 0x22d4015800f024e 0x14019402d802e 0xd4426788de8063) (w 0x49c22b40338692 0xcc015800f071e 0x5c01681f5067e 0x49c4de4035800a))) (q (q (w 0xd44658c470b26 0x7d4005833f0066 0xb40158017001e 0x5e2bf800f800a) (w 0xb630b84b5133d 0x75a019c577001d 0x2e0c23a83090096 0x11c04685071686)) (q (w 0x232c002853d0872 0xce00b88a70066 0x21c02b839f0ad1 0x175414689c2806b) (w 0xb5c1228be10062 0x303c68584370626 0x16f4046878f11be 0x232c29e800b0806)))) (q (q (q (w 0x124c008800f0aee 0x117428a848b06ee 0x5c01581410066 0x3572022c00503aa) (w 0x52467c86ad0b62 0x8f2023c351024e 0x339c01a8565148a 0x4c400a40358cfe)) (q (w 0x10b401a85bf0b7a 0xd4403981bd0f76 0x2340ea81270282 0x117404988df0a7a) (w 0x15dc4658045116a 0x5c007802b0066 0x185c0234015800a 0x15dc46580770016))) (q (q (w 0x5c007802b0066 0xc243d68be0806b 0x303c68584370626 0x11740a0803511be) (w 0xac01985771196 0x1400a8017001e 0x12ac2b98370801f 0xf4c28d856b0e86)) (q (w 0x1de447f84e71926 0x1dfc4af8777124e 0x6401740158c2e 0x19e41fa814f0f5e) (w 0x21ac43880030c62 0x249c43486170c9a 0x181c3bf895f0eee 0x5e005800f013a))))) (q (q (q (q (w 0x27400b802d0fd5 0x5e007886b0016 0x5443c801b1c65 0x2c303845d0006) (w 0x15fc007801710d6 0x164c5d68878802b 0x15cc7198071001a 0x7d4303877911fe)) (q (w 0x54005800f0a82 0x21d2006c57f000a 0x3802006c00d001e 0x2f400280130b5a) (w 0x3740eb400f801a 0x5605b811311da 0x34302800f0111 0x40408183ca801f))) (q (q (w 0x600284390002 0x15dc0008a330fed 0x37ec6ed83510c2e 0x11e403580bd0026) (w 0x1ac00a800b001a 0x32a000c00d08f2 0xec19f85ef0336 0x11e4035843913ea)) (q (w 0x32000c001001a 0x1ce40064015812e 0xff200bc001002a 0x1d42a581f90bba) (w 0x2ea4072830f0332 0x2c3c5c08bd7093e 0x1c1c38788f912be 0x185c1a88b9f06be)))) (q (q (q (w 0x2c4518c491156 0xfc01885a903ae 0xc00281f5001a 0x5c241889d10d2) (w 0x15dc0078001001a 0x3400980011142 0x1f5c1a881068003 0x117414d805b0026)) (q (w 0x1f82007c00d0906 0x43e5800f1892 0x3400a803f00b6 0x355c22b400f800a) (w 0x5e0938351074a 0x4c411982af07f9 0x25ec32b4019800a 0x2b9c071829f0572))) (q (q (w 0x312445c80190ffa 0x18d4009800b0c62 0xc40eb80150906 0x3401f85a903ea) (w 0x4c00b801b800a 0x54241800f0002 0x643f5400f801a 0x6c1c784e70042)) (q (w 0x75c007886f10d6 0xc431a85a90906 0x2c0fa803f002a 0x1400680130002) (w 0x19dc0cb8e00801f 0x1174009804d0536 0xa941424015800a 0xb6c2c5825307f6)))))))) (q (q (q (q (q (q (q (w 0x49c2bb80771b62 0x185c0078001002a 0x5600683510016 0x11743eb86930535) (w 0x5c2c88dda802f 0x2c00a84870906 0x3c000800d0026 0x123c3f0401586a2)) (q (w 0x54002800d13ea 0x5c2438e00802f 0x5e007800d0026 0x385a00cc577001d) (w 0x1adc38787571702 0xebc0a48c5b0d6a 0x6408a88af00ee 0x18140058e0f0122))) (q (q (w 0x3c00680130006 0x400b8127002a 0x2e0098dfa8003 0x60078001001a) (w 0x360eb8083047d 0x662007c3b70235 0x140d64015800a 0x6600281ce802f)) (q (w 0x41200dc00503a9 0x1408c402b800a 0xbe00282ca805b 0x7e2018c00501f1) (w 0x141714033800a 0xee0028130806b 0xc12022c00505e1 0x140be4047800a)))) (q (q (q (w 0x13e00281008097 0xcea02ac005066d 0x141a04057800a 0x16e00282f880b3) (w 0xd0a030c005088d 0x142284065800a 0x1ae00285ac80cf 0x176a036c0050b5d)) (q (w 0x143074071800a 0x1de00282fa80e7 0x42203cc0050cb1 0x14088407f800a) (w 0xfe002803e8103 0x7ca043c00503d9 0x14126408d800a 0x16002825c8123))) (q (q (w 0x34a03ac67700e9 0x217c46e40938066 0x27606488b48137 0x21a051c7d3033e) (w 0x2960008e390afe 0x11ec09c80411765 0x421c8081008a 0x40528e390083)) (q (w 0x4e45958048808b 0x1602287dd000a 0x1404480011631 0x4664841c800b) (w 0x75c00f8030808b 0x1a9424f8b830296 0x2e0436e872909be 0x2c3c4db89f316fe))))) (q (q (q (q (w 0x23e4493877d12be 0x1ec4383870b0e1e 0x1fe4027856f1196 0x234421c86171466) (w 0x7e00083511182 0x3974076838b1519 0xeca00ec95f003a 0x47421088851362)) (q (w 0xde40dd81490f76 0x131c03b8057046a 0x743fc84d9006a 0x1c743be895f161e) (w 0x1c1c385870f11f2 0xd4400f88dd0f62 0x10e4022887511a2 0x40028c170006))) (q (q (w 0x21a466488a6800b 0x471a4005800a 0x75a002c005116a 0x5200ec02b005a) (w 0xf7a00ac02d011a 0x20c14c401f815e 0x2524485402b82b6 0x23400c40318a3a)) (q (w 0x1c403981d70033 0x75c0168018806b 0x10c100401980e2 0x16544818b80805b) (w 0x12605e80048087 0x1bd202bc56f10dd 0x12602480050002 0x1c600080131395)))) (q (q (q (w 0x305c3ea85710fad 0x124009806b0002 0x305c3e8406b800a 0x1814024806b0dfa) (w 0x1e2002c001000a 0x446080c7076e 0x21c00787dc8093 0x1fe425a8d98801f)) (q (w 0x142b7804880d7 0x1b2024c00512ee 0x24402580d30066 0xfbc554406d8482) (w 0x16fc1538569171e 0x2e41b0827f0432 0xd4210804b0062 0x1b4114807d0f76))) (q (q (w 0x117406388cb06a2 0x14007804909ce 0x1e406387dd0002 0x24c02d4031800a) (w 0x1eea01ac2410122 0x1ac01a8085110a 0x232c4f9879f12be 0x22c00284e7076e)) (q (w 0x124002800f0062 0x21b2007c005007a 0x21d42bc80318002 0x2a64038400f801e) (w 0x37fa01ec00f007e 0x40098097090e 0xf4002878f001e 0x4c02b8030807b)))))) (q (q (q (q (q (w 0xb2007c03d001e 0x1ec01b845b0b4a 0x12016c00109b2 0x3c03c800114e6) (w 0x2545348728806f 0x1a416f403d87a2 0x1b6a024c4e7054a 0xf2025c353069a)) (q (w 0x249c3be895f136e 0x1c1c385870f160e 0x12b405586db1cee 0x124025804909ce) (w 0x234444884e700de 0x6c245802c807b 0x9ec063803d0ff2 0xdc002814108ba))) (q (q (w 0x13ec047402d801e 0xf4c3bb89270e86 0x23fc30b877f12be 0x31427386070ef2) (w 0x1ddc47b89270182 0x45d080050c0e 0x37fa016c02d001e 0xb400980791b12)) (q (w 0x139c05d40378002 0x3c01b800b000a 0x1340024037805a 0xdc016800f0016) (w 0x230442b88c28017 0xb4445a400f8002 0x40058005004a 0x2af46748254804b)))) (q (q (q (w 0x22b4093835109de 0x1e0437f845d0536 0x2c3038777124e 0x944358001000a) (w 0x2c16840058016 0x2c00288b50002 0x2e0008ce2800b 0x2c012cc891181)) (q (w 0x2e0008005113e 0x2304002857f0011 0x400588bb0026 0xfa004c0011186) (w 0x4c33988bb0aee 0x230c004845d001e 0x2302004c001000a 0x3324012400b99c6))) (q (q (w 0x21b4000889f000a 0x20c160400f8002 0x704012c15f02ca 0x2040028485010e) (w 0x15fc00087d5005b 0x156c1628b8e806f 0xc0465284ed0512 0x1aa467d89e71a7a)) (q (w 0x1c4430b8351024e 0x1de447f87810dfe 0xdc3038777124e 0x260188009001e) (w 0x120c2bb803f0c25 0x4c45d80050cee 0x400488c10002 0x3e0008e388013))))) (q (q (q (q (w 0x2f1a018c57d0011 0x157400e8c7d097a 0x10e427e8b830826 0x229a01bc00108ee) (w 0xdc4654007800e 0x1c0028c890ade 0x2400285150136 0x19c0024007808a)) (q (w 0x12dc257814c806f 0xd441918db1173e 0x234430b80050a2a 0xdc43a87f91122) (w 0x146448007008a 0x1e02280090e2a 0xde00080871c71 0x70424280810049))) (q (q (w 0xdc0078005004b 0x3c01687dc801f 0x156c3688038801f 0xd441dc830119f6) (w 0x1bfc22e8029024e 0xa63bb89270f02 0x49c1a8896f04a9 0x1ddc49387810dfe)) (q (w 0x107400480070c0e 0x400386070052 0x82c43a4029801e 0x375457b402d8002) (w 0x23e44938abd0602 0x2201bc8cb13c2 0xd4409380370ade 0x1c22e802d11ba)))) (q (q (q (w 0x3c0148875000a 0x11c6328060800f 0x5400c801d03ae 0x1d401880068013) (w 0x92002c031000a 0x21c3ee4007810e 0x4005400f807e 0x1424231400b8ade)) (q (w 0x15423e80530022 0xd7a00ccb0b0cce 0x144015401d8696 0x262012c1b900fe) (w 0xa600080050af2 0xae000800507b5 0x32016c0d90c0d 0xb0409b8133011a))) (q (q (w 0x92006c087004a 0x20c03e805f02a2 0x2040438025806a 0x22006c00d0002) (w 0x1f416081d7005e 0x1a5a017c0870106 0x471c8001001a 0x28c0038e38801b)) (q (w 0x1e40068003005a 0x140008029018e 0x17406b88ae800f 0x3605080390fee) (w 0x23dc14b84df0541 0x2c00681270eee 0x1c014802b0c0e 0x32d412882fe801b))))))) (q (q (q (q (w 0x192c01180e70fda 0x49c00681450292 0x1adc37f80030016 0x181c3bb88f70f02) (w 0x420e80070052 0x229c0078040800f 0x42006c0070fba 0x9f42ff85a716e2)) (q (w 0xc7c046809f002e 0x157c0eb80650076 0x19540278b830a02 0x232c2dd801b0a1e) (w 0x229c21c88df0016 0x2be2008c005000e 0x1c4435b88ff0716 0x39c3ab874d0546))) (q (q (w 0x1c7c0e6865701da 0xba200bc4b50842 0xd7c00e8365069e 0x147c20b82928037) (w 0x257c1c08be31cba 0x6c384870f11fe 0x157c0698261002e 0x1fe425a850f0a02)) (q (w 0x21d446880030022 0x16ec20c88dd001a 0x237c453816b013a 0x1400580071196) (w 0x2040078024801b 0x1c00588cb0fba 0x86c03140118002 0x56c00483870346)))) (q (q (q (w 0x5426f8d650042 0x24406980330abe 0x6446e802f0482 0x16ec3ee8081001e) (w 0x3400588cb11be 0x1400380110ff2 0x34426f8b748013 0x33e43dd85f70692)) (q (w 0xe1c11a801f0ac6 0x49c3fc80270caa 0x232c2dd801911ba 0x1c46f88750016) (w 0x3422e848b00b2 0x400481410a2a 0x10c4c5400f800a 0x2dd429f861504c2))) (q (q (w 0x30ec1a4834f09be 0xe2400784b517e6 0x6446e825318b6 0x232c46088d10006) (w 0x21d409388df0016 0x140068009000e 0x123446540038002 0xc45a88df0016)) (q (w 0x3a4a001c005000e 0x4c4678001000a 0x3122002c0050006 0xe0018005007e) (w 0x376400140058afe 0xa003c0130002 0x1400380011742 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h16 h28 h30 h32 h36 h44 h52 h58 h59 h64 h79 h91 h100 h106 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3982,(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨⟨Z179,Z4086,Z179,Z179⟩,(R u21 Z1130 21),Z2259,Z3321⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),(R u79 Z2417 79),Z3589⟩,⟨(R (R Z697 u16 16) u30 30),(R u106 Z1756 106),(R (R u52 Z2669 52) u56 56),Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4004,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z984 u91 91),(R u36 Z2029 36),Z3129⟩,⟨⟨Z293,Z4126,Z293,Z293⟩,(R u32 Z1187 32),(R u101 Z2317 101),Z3412⟩,⟨Z516,(R u85 Z1481 85),Z2464,Z3658⟩,⟨(R u79 Z756 79),Z1811,(R u120 Z2792 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u116 116),(R u121 Z2106 121),Z3199⟩,⟨⟨Z386,Z4145,Z386,Z386⟩,(R u57 Z1242 57),Z2359,Z3456⟩,⟨Z565,(R Z1548 u96 96),Z2541,Z3724⟩,⟨(R u79 Z810 79),(R u101 Z1891 101),(R u120 Z2840 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R (R Z2191 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1319,Z2383,Z3525⟩,⟨Z615,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2639,Z3810⟩,⟨Z894,(R u101 Z1934 101),(R u120 (R Z2907 u116 116) 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3986 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z941,(R u101 Z1996 101),Z3097⟩,⟨⟨Z247,Z4090,Z247,Z247⟩,(R u21 Z1142 21),Z2268,Z3327⟩,⟨Z497,Z1436,(R u79 Z2424 79),Z3615⟩,⟨Z707,(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z3870⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u52 Z996 52),(R u120 Z2051 120),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1199 32),Z2329,Z3424⟩,⟨Z528,(R u85 Z1488 85),Z2476,Z3665⟩,⟨(R u79 Z763 79),(R u52 (R u36 Z1824 36) 52),Z2796,Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1048 21),(R u106 Z2152 106),(R Z3209 u122 122)⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,(R u121 Z1268 121),(R u106 Z2366 106),Z3491⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1553,(R (R Z2588 u116 116) u122 122),Z3756⟩,⟨Z818,(R u101 Z1896 101),Z2850,Z3923⟩⟩,⟨⟨⟨Z149,(R Z4055 u91 91),Z149,Z149⟩,(R u21 Z1083 21),Z2201,Z3293⟩,⟨Z462,(R Z1336 u122 122),Z2390,Z3551⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R (R Z2645 u116 116) u123 123),Z3823⟩,⟨Z903,(R u101 Z1939 101),(R u120 (R Z2911 u116 116) 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,(R u101 Z2000 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4097,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),(R u37 Z2287 37),Z3334⟩,⟨(R u106 Z501 106),(R (R Z1443 u91 91) u96 96),(R u79 Z2428 79),Z3619⟩,⟨Z719,(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩,⟨⟨⟨Z61,Z4016,Z61,Z61⟩,Z1020,Z2064,Z3158⟩,⟨⟨(R u79 Z343 79),Z4135,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1218 120),Z2343,Z3434⟩,⟨(R Z538 u15 15),Z1532,Z2484,Z3672⟩,⟨(R u79 Z773 79),(R u52 (R u36 Z1837 36) 52),Z2806,Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u106 Z2161 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,Z2370,Z3505⟩,⟨Z600,(R u32 Z1560 32),(R (R Z2593 u116 116) u122 122),Z3761⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),(R u120 Z2887 120),Z3930⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4059 u91 91),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1106 85),(R Z2220 u123 123),(R u120 Z3301 120)⟩,⟨Z473,(R Z1340 u122 122),(R Z2408 u15 15),Z3569⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1692 65) 101),(R u52 Z2651 52),Z3833⟩,⟨Z922,(R u37 Z1959 37),(R u57 Z2927 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z2020,(R u57 Z3111 57)⟩,⟨⟨Z287,Z4101,Z287,Z287⟩,(R u85 Z1170 85),(R u101 Z2307 101),Z3372⟩,⟨(R u106 Z505 106),(R u21 Z1467 21),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z723,Z1791,Z2773,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4140,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),(R Z2351 u42 42),Z3445⟩,⟨(R u79 Z545 79),Z1544,Z2488,Z3718⟩,⟨(R u79 Z804 79),(R u37 Z1882 37),(R Z2830 u56 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R (R u106 Z2168 106) u122 122),Z3241⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2374 106),Z3519⟩,⟨Z610,(R u79 Z1599 79),(R u52 Z2604 52),Z3776⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),(R u120 Z2894 120),Z3934⟩⟩,⟨⟨⟨Z172,(R Z4064 u91 91),Z172,Z172⟩,(R u85 Z1110 85),(R u106 Z2252 106),(R Z3313 u96 96)⟩,⟨(R Z484 u42 42),(R Z1362 u28 28),Z2413,Z3575⟩,⟨Z671,Z1712,(R u52 (R u36 Z2661 36) 52),Z3859⟩,⟨Z926,(R u37 Z1970 37),(R u121 Z2940 121),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3983,(R u1 Z7 1),(R u1 Z7 1)⟩,Z933,(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z181,Z4087,Z181,Z181⟩,(R u21 Z1131 21),(R u106 Z2261 106),Z3322⟩,⟨(R u106 Z492 106),(R Z1367 u59 59),(R u79 Z2418 79),Z3610⟩,⟨Z701,(R u106 Z1758 106),(R u37 (R u21 Z2710 21) 37),Z3865⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z988 u91 91),(R u120 Z2045 120),(R u121 Z3132 121)⟩,⟨⟨(R Z298 u69 69),Z4127,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1190 32),(R u101 Z2320 101),Z3415⟩,⟨Z520,(R u85 Z1482 85),Z2467,Z3660⟩,⟨(R u79 Z759 79),(R Z1813 u100 100),(R u120 Z2793 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u116 116),(R u121 Z2109 121),(R Z3205 u122 122)⟩,⟨⟨Z400,Z4146,Z400,Z400⟩,(R u57 Z1245 57),(R u106 Z2361 106),Z3458⟩,⟨Z567,(R Z1549 u96 96),(R Z2566 u58 58),Z3746⟩,⟨(R u79 Z812 79),(R u101 Z1892 101),(R u120 Z2841 120),Z3920⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨Z455,Z1325,Z2385,Z3545⟩,⟨Z616,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3813⟩,⟨Z897,(R u101 Z1936 101),(R u120 (R Z2908 u116 116) 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u101 Z1997 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z261,Z4091,Z261,Z261⟩,(R u21 Z1144 21),(R Z2274 u100 100),Z3328⟩,⟨(R u106 Z498 106),Z1440,Z2425,Z3616⟩,⟨Z709,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u52 Z1008 52),(R u120 Z2053 120),(R u121 Z3144 121)⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,(R Z1205 u56 56),Z2332,Z3427⟩,⟨Z532,(R u85 Z1490 85),Z2477,Z3666⟩,⟨(R u79 Z765 79),(R u36 Z1825 36),Z2797,Z3900⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4033,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u106 Z2154 106),(R Z3210 u122 122)⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,(R u121 Z1271 121),(R u106 Z2367 106),Z3495⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1554 32),(R (R Z2589 u116 116) u122 122),Z3758⟩,⟨(R Z829 u96 96),(R u101 Z1898 101),Z2851,(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4056 u91 91),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1086 21),Z2207,(R u120 Z3295 120)⟩,⟨Z465,(R Z1337 u122 122),Z2394,Z3563⟩,⟨(R u79 Z645 79),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3824⟩,⟨Z906,(R u101 Z1941 101),(R u57 Z2924 57),(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,Z2009,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z284,Z4098,Z284,Z284⟩,(R u85 Z1167 85),(R u37 Z2291 37),Z3337⟩,⟨Z502,(R (R Z1445 u91 91) u96 96),Z2429,Z3620⟩,⟨Z720,(R u36 Z1775 36),Z2753,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,(R u57 Z2076 57),Z3166⟩,⟨⟨(R u79 Z344 79),Z4136,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,Z2344,Z3436⟩,⟨(R u79 Z539 79),Z1533,Z2485,Z3684⟩,⟨(R u79 Z774 79),(R (R u36 Z1840 36) u44 44),Z2823,Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),(R (R u106 Z2164 106) u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4157,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3506⟩,⟨Z601,(R u32 Z1562 32),Z2594,Z3762⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R u120 Z2888 120),Z3931⟩⟩,⟨⟨⟨Z158,(R Z4060 u91 91),Z158,Z158⟩,(R u85 Z1107 85),(R Z2221 u123 123),Z3302⟩,⟨Z476,Z1352,Z2409,Z3570⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1698 65) 101),(R u52 (R u36 Z2655 36) 52),Z3835⟩,⟨Z923,(R u37 Z1960 37),(R u57 Z2928 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u36 Z2022 36),(R u57 Z3112 57)⟩,⟨⟨Z288,Z4102,Z288,Z288⟩,(R u85 Z1171 85),(R u101 Z2310 101),Z3384⟩,⟨Z506,(R Z1470 u30 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3652⟩,⟨(R u79 Z751 79),Z1808,(R Z2776 u56 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u116 116),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z369,Z4141,Z369,Z369⟩,(R Z1229 u96 96),(R Z2354 u42 42),Z3446⟩,⟨Z547,Z1545,(R u57 Z2490 57),Z3719⟩,⟨(R u79 Z805 79),(R u37 (R Z1888 u5 5) 37),(R u120 Z2837 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R (R u106 Z2169 106) u122 122),(R Z3258 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1315,Z2375,Z3521⟩,⟨Z612,(R (R Z1601 u91 91) u96 96),Z2613,Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),Z1931,(R u120 Z2899 120),Z3935⟩⟩,⟨⟨⟨Z173,Z4083,Z173,Z173⟩,(R u85 Z1111 85),(R u106 Z2253 106),Z3317⟩,⟨Z486,(R (R Z1363 u28 28) u59 59),Z2414,Z3577⟩,⟨(R (R Z692 u16 16) u30 30),(R u36 Z1724 36),(R u52 Z2662 52),Z3860⟩,⟨Z927,(R u37 Z1972 37),(R u121 Z2941 121),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,(R u1 Z9 1),(R u1 Z9 1)⟩,Z934,(R u101 Z1988 101),Z3052⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,(R u21 Z1133 21),(R u106 Z2262 106),Z3323⟩,⟨(R u106 Z495 106),Z1434,Z2420,Z3613⟩,⟨Z703,(R Z1761 u100 100),(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,Z2046,(R u121 Z3137 121)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4128,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u32 Z1193 32),(R u101 Z2322 101),Z3417⟩,⟨Z521,(R u85 Z1484 85),Z2472,Z3661⟩,⟨(R u79 Z761 79),(R Z1814 u100 100),(R u120 Z2794 120),Z3896⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,(R u21 Z1044 21),(R u106 Z2145 106),(R Z3206 u122 122)⟩,⟨⟨Z401,Z4147,Z401,Z401⟩,(R u57 Z1248 57),(R u106 Z2362 106),Z3488⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1550 u96 96),Z2577,Z3747⟩,⟨Z814,(R u101 Z1894 101),(R u120 Z2842 120),Z3921⟩⟩,⟨⟨⟨Z141,(R Z4051 u91 91),Z141,Z141⟩,(R u21 Z1079 21),(R (R Z2194 u44 44) u59 59),Z3291⟩,⟨Z459,Z1328,Z2387,Z3546⟩,⟨Z617,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2642 u116 116) u123 123),Z3816⟩,⟨Z898,(R u101 Z1937 101),(R u120 Z2909 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u101 Z1998 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z262,Z4092,Z262,Z262⟩,(R u85 Z1156 85),Z2276,Z3331⟩,⟨Z499,(R (R Z1441 u91 91) u96 96),(R u79 Z2426 79),Z3617⟩,⟨Z713,(R u36 Z1772 36),(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,Z2333,Z3432⟩,⟨(R Z533 u15 15),(R u85 Z1493 85),Z2482,Z3668⟩,⟨(R u79 Z771 79),(R u52 (R u36 Z1828 36) 52),Z2798,Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4034 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u106 Z2156 106),Z3211⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R u121 Z1280 121),(R u106 Z2368 106),Z3500⟩,⟨Z594,(R u32 Z1557 32),(R (R Z2591 u116 116) u122 122),Z3759⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z2852,Z3926⟩⟩,⟨⟨⟨Z152,(R Z4057 u91 91),Z152,Z152⟩,(R u85 Z1103 85),(R Z2217 u123 123),Z3296⟩,⟨Z470,(R Z1338 u122 122),Z2399,Z3564⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1677 1) 37),(R u52 Z2649 52),Z3825⟩,⟨Z920,Z1957,(R u57 Z2925 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z2011,Z3105⟩,⟨⟨Z285,Z4099,Z285,Z285⟩,(R u85 Z1168 85),(R u37 Z2296 37),Z3339⟩,⟨(R u106 Z503 106),Z1447,Z2435,Z3632⟩,⟨Z721,Z1782,Z2770,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4018 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1026,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z345,Z4138,Z345,Z345⟩,(R u120 Z1221 120),Z2345,Z3437⟩,⟨Z542,Z1536,Z2486,Z3703⟩,⟨(R u79 Z775 79),(R u37 Z1874 37),Z2824,Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R (R u106 Z2166 106) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u106 Z2372 106),Z3515⟩,⟨Z605,(R Z1579 u15 15),(R u52 Z2600 52),Z3763⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1909 37),(R u120 Z2889 120),Z3932⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4062 u91 91),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1108 85),(R Z2222 u123 123),(R u120 Z3304 120)⟩,⟨(R Z481 u42 42),Z1353,Z2411,Z3572⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1703 65) 101),(R u52 Z2656 52),Z3854⟩,⟨Z924,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R u36 Z2024 36),(R u57 Z3117 57)⟩,⟨⟨Z289,Z4124,Z289,Z289⟩,Z1180,(R u101 Z2311 101),Z3385⟩,⟨Z512,(R u85 Z1475 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u79 Z753 79),Z1809,(R u120 Z2790 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1038 u116 116),(R u121 (R u106 Z2100 106) 121),Z3187⟩,⟨⟨Z372,Z4142,Z372,Z372⟩,Z1235,(R u106 Z2356 106),Z3452⟩,⟨(R u79 Z551 79),Z1546,(R u121 Z2516 121),Z3721⟩,⟨(R u79 Z807 79),(R u101 Z1889 101),(R u120 Z2838 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),Z2170,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1316,Z2379,Z3522⟩,⟨Z613,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2620 u59 59),Z3789⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u120 Z2900 120),Z3937⟩⟩,⟨⟨⟨Z175,Z4084,Z175,Z175⟩,Z1128,Z2255,Z3318⟩,⟨Z488,(R (R Z1364 u28 28) u59 59),(R u79 Z2415 79),Z3578⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1737 u42 42),(R u52 (R u36 Z2663 36) 52),Z3861⟩,⟨Z929,Z1983,(R u121 Z2942 121),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3985 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,Z936,(R u101 Z1995 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z191 u100 100),Z4089,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1140 21),(R u106 Z2265 106),Z3325⟩,⟨Z496,Z1435,(R u79 Z2421 79),Z3614⟩,⟨Z706,Z1765,(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4011,(R u1 Z40 1),(R u1 Z40 1)⟩,Z990,(R u120 Z2047 120),(R u121 Z3138 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4130,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1196 32),Z2325,Z3418⟩,⟨Z522,(R u85 Z1487 85),Z2475,Z3663⟩,⟨(R u79 Z762 79),(R Z1815 u100 100),(R u120 Z2795 120),Z3898⟩⟩,⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R u21 Z1046 21),(R u106 Z2148 106),(R Z3207 u122 122)⟩,⟨⟨Z402,Z4148,Z402,Z402⟩,(R u57 Z1251 57),Z2365,Z3489⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1552 u96 96),Z2586,Z3752⟩,⟨Z816,(R u101 Z1895 101),Z2849,Z3922⟩⟩,⟨⟨⟨Z146,(R Z4052 u91 91),Z146,Z146⟩,(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),(R u120 Z3292 120)⟩,⟨Z460,Z1331,Z2388,Z3547⟩,⟨Z618,Z1659,(R (R Z2644 u116 116) u123 123),Z3820⟩,⟨Z901,(R u101 Z1938 101),(R u120 (R Z2910 u116 116) 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,(R u101 Z1999 101),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z267,Z4093,Z267,Z267⟩,(R u85 Z1157 85),(R u37 Z2278 37),Z3333⟩,⟨(R u106 Z500 106),(R (R Z1442 u91 91) u96 96),(R u79 Z2427 79),Z3618⟩,⟨Z718,(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1017,(R Z2059 u100 100),Z3155⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1215 120),Z2339,Z3433⟩,⟨(R Z534 u15 15),Z1496,Z2483,Z3670⟩,⟨(R u79 Z772 79),(R u52 (R u36 Z1830 36) 52),Z2804,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u106 Z2158 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R Z1282 u91 91),Z2369,Z3501⟩,⟨Z599,(R u32 Z1558 32),(R Z2592 u122 122),Z3760⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2858,Z3927⟩⟩,⟨⟨⟨Z155,(R Z4058 u91 91),Z155,Z155⟩,(R u85 Z1104 85),(R Z2219 u123 123),(R u120 Z3298 120)⟩,⟨Z471,(R Z1339 u122 122),(R Z2404 u15 15),Z3566⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1678 1) 37),(R u52 (R u36 Z2650 36) 52),Z3830⟩,⟨Z921,Z1958,(R u57 Z2926 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u36 Z2016 36),(R u57 Z3106 57)⟩,⟨⟨Z286,Z4100,Z286,Z286⟩,(R u85 Z1169 85),(R u101 Z2304 101),Z3341⟩,⟨(R u106 Z504 106),(R u21 Z1461 21),Z2437,Z3641⟩,⟨Z722,Z1785,Z2771,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1029,(R Z2086 u42 42),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4139,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1224 120),Z2349,Z3439⟩,⟨(R u79 Z543 79),Z1543,Z2487,Z3716⟩,⟨(R u79 Z776 79),(R u37 Z1878 37),(R Z2829 u56 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R (R u106 Z2167 106) u122 122),Z3240⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2373 106),Z3517⟩,⟨Z608,(R u79 Z1595 79),(R u52 Z2601 52),Z3764⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u120 Z2893 120),Z3933⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4063 u91 91),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1109 85),(R u106 Z2250 106),(R u120 Z3307 120)⟩,⟨(R Z483 u42 42),Z1358,(R u79 Z2412 79),Z3574⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),(R u52 (R u36 Z2657 36) 52),Z3858⟩,⟨Z925,(R u37 Z1969 37),(R u121 Z2939 121),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R Z983 u91 91),Z2026,(R u57 Z3118 57)⟩,⟨⟨Z290,Z4125,Z290,Z290⟩,Z1182,(R u101 Z2316 101),Z3399⟩,⟨Z515,(R u85 Z1478 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3656⟩,⟨(R u79 Z754 79),Z1810,(R u120 Z2791 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u116 116),(R u121 Z2102 121),Z3198⟩,⟨⟨(R Z375 u16 16),Z4143,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u57 Z1239 57),Z2358,Z3454⟩,⟨(R u79 Z556 79),(R Z1547 u96 96),Z2537,Z3722⟩,⟨(R u79 Z808 79),(R u101 Z1890 101),(R u120 Z2839 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2188,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1317,Z2382,Z3524⟩,⟨Z614,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2636,Z3800⟩,⟨Z883,(R u101 Z1933 101),(R u120 (R Z2906 u116 116) 120),Z3938⟩⟩,⟨⟨⟨Z178,Z4085,Z178,Z178⟩,Z1129,Z2256,Z3319⟩,⟨(R u106 Z489 106),(R (R Z1365 u28 28) u59 59),Z2416,Z3579⟩,⟨(R (R Z695 u16 16) u30 30),(R u106 Z1755 106),(R u52 (R u36 Z2667 36) 52),Z3863⟩,⟨Z930,(R u101 Z1985 101),(R u121 Z2943 121),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
