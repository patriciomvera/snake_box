import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 8560118005452542083208) (lf 1794253) (lf 909419)) (node (node (lf 11342585993) (lf 17047249022) (lf 11342585993) (lf 11342585993)) (lf 3288670225) (lf 102157552558725185994768402) (lf 141303956185273)) (node (lf 10805764233) (lf 4228358203) (lf 8389369941) (lf 3252619)) (node (lf 55528088969221) (lf 680003) (lf 15504023779) (lf 3342667))) (node (node (node (lf 873787397950718084) (lf 15771959336) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 14027432133) (lf 110016824868412175078228012)) (node (node (lf 114908697059465) (lf 138552827412566) (lf 114908697059465) (lf 114908697059465)) (lf 12550840499) (lf 14765695186) (lf 17114816731)) (node (lf 4093911067) (lf 8389107771) (lf 53332690001999) (lf 3326229)) (node (lf 8412526040113757855906) (lf 15369543813) (lf 130307497435301) (lf 3342703))) (node (node (node (lf 1543577607) (lf 139650057355316) (lf 1543577607) (lf 1543577607)) (lf 12684992653) (lf 7449862223) (lf 140203773452495)) (node (node (lf 14161207443) (lf 15772467302) (lf 14161207443) (lf 14161207443)) (lf 101167217918116) (lf 122060220711062) (lf 1153060609606779068)) (node (lf 12819112079) (lf 103916332548268) (lf 140202699612375) (lf 3260711)) (node (lf 96218610196615) (lf 14430036103) (lf 128108608413863) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 6510223377) (lf 59380607877168)) (node (lf 1252047976952643590) (lf 855785096552530086) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (lf 15100813457) (lf 17114325175) (lf 53332488618016) (lf 3178821)) (node (lf 468400752277356552) (lf 1044949476048404616) (lf 7047258153) (lf 548899)))) (node (node (node (node (lf 548871) (lf 17046683683) (lf 548871) (lf 548871)) (lf 483373) (lf 1925327) (lf 1958123)) (node (node (lf 112161729937549) (lf 126458065109076) (lf 112161729937549) (lf 112161729937549)) (lf 97318524493969) (lf 14698602707) (lf 16712007864)) (node (lf 101165808402568) (lf 4228341787) (lf 139103053766869) (lf 3326211)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 59930162520101) (lf 3162463))) (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 14832738501) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 1761367) (lf 68727731888189)) (node (lf 6241394709) (lf 4094074925) (lf 69825364418639) (lf 3293463)) (node (lf 1368103) (lf 125908377182341) (lf 1062975421309026468) (lf 3195259))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 14027448463) (lf 1144045712696983758)) (node (node (lf 3556941843) (lf 16643981419) (lf 3556941843) (lf 3556941843)) (lf 34638307680295) (lf 6241869907) (lf 69827243532351)) (node (lf 999887088542466190) (lf 8523341883) (lf 14967038159) (lf 3195179)) (node (lf 127004935774343) (lf 127008023044231) (lf 1071984270166999206) (lf 126453501706256))) (node (node (node (lf 9731907719) (lf 15302418532) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 123709085573265) (lf 811091)) (node (lf 1237127) (lf 855784546461073558) (lf 6510321755) (lf 141304359002337)) (node (lf 319523) (lf 4228358177) (lf 123709890896033) (lf 3342661)) (node (lf 128104984289447) (lf 647245) (lf 15638257893) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 1679437) (lf 8389501029)) (node (node (lf 9731956871) (lf 138552693194836) (lf 9731956871) (lf 9731956871)) (lf 1466419) (lf 1744981) (lf 8389615707)) (node (lf 101165808402568) (lf 16845873339) (lf 139103053717709) (lf 3326217)) (node (lf 125905692598437) (lf 55531042021381) (lf 486445941139456068) (lf 3318163))) (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 15906480269) (lf 8523735143)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 32988906012708) (lf 51682885648454) (lf 68726725247036)) (node (lf 270233571573268492) (lf 8389107757) (lf 140202833862875) (lf 3178789)) (node (lf 56628540153895) (lf 56630151012359) (lf 61029808365639) (lf 3342715))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 16040845519) (lf 7449976881)) (node (node (lf 5704425477) (lf 17046683755) (lf 5704425477) (lf 5704425477)) (lf 34088551858214) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 999903581216882830) (lf 69823216705591) (lf 1843297) (lf 3326251)) (node (lf 6715398561535624495238) (lf 13356277897) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 11342520455) (lf 1925187) (lf 11342520455) (lf 11342520455)) (lf 3288719401) (lf 15101206673) (lf 2056419)) (node (lf 14429642887) (lf 12416639145) (lf 53332555767885) (lf 141304291885280)) (node (lf 1368227) (lf 4161241136) (lf 1013431976714698912) (lf 3260743)) (node (lf 128104984289445) (lf 647235) (lf 15638257833) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 6241755205) (lf 8389500973)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 46734747664404) (lf 114248139091603012690067514)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 1135030266232471756) (lf 3211535)) (node (lf 125906229502117) (lf 15369609413) (lf 130307766132963) (lf 3342691))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 6376005711) (lf 8523735087)) (node (node (lf 3422740499) (lf 136354743648356) (lf 3422740499) (lf 3422740499)) (lf 103915996995749) (lf 122609976631495) (lf 141304224522429)) (node (lf 12819112091) (lf 8389107765) (lf 15101321431) (lf 3326245)) (node (lf 88858040197222780681601030) (lf 14430101703) (lf 468430992672604198) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 6510223439) (lf 60480388137040)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 14832853147) (lf 141304358887615)) (node (lf 794657) (lf 140200551866551) (lf 53332622934096) (lf 3162431)) (node (lf 26940786663461) (lf 15637979273) (lf 8121032807) (lf 12080021539))) (node (node (node (lf 1122437) (lf 16644595832) (lf 1122437) (lf 1122437)) (lf 3288703017) (lf 6107603027) (lf 1859763)) (node (lf 118209782145171) (lf 136901614280873) (lf 6510321741) (lf 3187075)) (node (lf 29140078370853) (lf 4026925088) (lf 1153045214430625952) (lf 3195211)) (node (lf 128104984289417) (lf 876635) (lf 16712016041) (lf 15435874339))))) (node (node (node (node (node (lf 155653) (lf 16643981347) (lf 155653) (lf 155653)) (lf 8560118009301034123400) (lf 1925325) (lf 876643)) (node (node (lf 1384585) (lf 117661971955796) (lf 1384585) (lf 1384585)) (lf 401449) (lf 14430150867) (lf 17181909224)) (node (lf 12416458903) (lf 4094124083) (lf 8389369933) (lf 3260675)) (node (lf 29140078338053) (lf 811075) (lf 8634112179769926238370) (lf 3178833))) (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 14832771277) (lf 139104127590605)) (node (node (lf 114910844690577) (lf 139652339056726) (lf 114910844690577) (lf 114910844690577)) (lf 12148170899) (lf 14295908548) (lf 17114816699)) (node (lf 4093861909) (lf 4094124085) (lf 69825498701911) (lf 3211543)) (node (lf 8412490009117514285188) (lf 125908377247941) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 14027448519) (lf 140203773452463)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 103366241173668) (lf 999917328870719638) (lf 1139548160517701820)) (node (lf 14966841505) (lf 138551150198956) (lf 14967070935) (lf 3309863)) (node (lf 127005338443943) (lf 15503777927) (lf 127008828350631) (lf 117657408552976))) (node (node (node (lf 22541129293831) (lf 15033172035) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 12396644407632502292496) (lf 1007715)) (node (lf 1237139) (lf 855785096552530070) (lf 1810525) (lf 1153061708313116862)) (node (lf 15100813457) (lf 17114325167) (lf 141302345490653) (lf 3195205)) (node (lf 97318121824421) (lf 127556637982856) (lf 66527500738601) (lf 1597475)))) (node (node (node (node (lf 548883) (lf 17046986878) (lf 548883) (lf 548883)) (lf 483375) (lf 1794243) (lf 1925347)) (node (node (lf 112161729912964) (lf 14227955796) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 14430134419) (lf 140754200363192)) (node (lf 10738647176) (lf 8254906427) (lf 123709890928845) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 55531981545509) (lf 3211615))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 15906480325) (lf 1067481769849749676)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 52232641470535) (lf 68727664902236)) (node (lf 6241624097) (lf 499765) (lf 12913288357932669026382) (lf 3326231)) (node (lf 30239724216359) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 14966972615) (lf 1076488969238724782)) (node (node (lf 5704425491) (lf 16644923512) (lf 5704425491) (lf 5704425491)) (lf 34638307680279) (lf 8255152219) (lf 69826438225983)) (node (lf 999903581619568790) (lf 4228309039) (lf 17114587351) (lf 3244331)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 1044962122311188646) (lf 9664552976))) (node (node (node (lf 9731907719) (lf 15435874371) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 15101206733) (lf 811059)) (node (lf 1499287) (lf 101717107974313) (lf 68725718605909) (lf 141304358969569)) (node (lf 417827) (lf 4228259873) (lf 141302345474209) (lf 3162439)) (node (lf 128105521160359) (lf 630851) (lf 128108608659625) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 5436448837) (lf 7315693645)) (node (node (lf 11745239183) (lf 139652204838996) (lf 11745239183) (lf 11745239183)) (lf 3691421747) (lf 51132995510293) (lf 8389615675)) (node (lf 12349341832) (lf 12819325083) (lf 1008927827197329612) (lf 3178765)) (node (lf 99517145063557) (lf 11953868503918561476612) (lf 486445941139456036) (lf 3162467))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 8707854109071898083468) (lf 7449927759)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 51682885648406) (lf 141304224768221)) (node (lf 414348759649124364) (lf 1024061) (lf 15101321435) (lf 3195173)) (node (lf 56627600613383) (lf 56630687883271) (lf 61029808136231) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 16040714383) (lf 7449747505)) (node (node (lf 5704687637) (lf 17047576702) (lf 5704687637) (lf 5704687637)) (lf 34088551858198) (lf 14967087323) (lf 69826371108926)) (node (lf 1318945) (lf 69823216672815) (lf 53332690051153) (lf 3227955)) (node (lf 8486285992611741450374) (lf 15637995657) (lf 7047274597) (lf 139647641436176))) (node (node (node (lf 9731907717) (lf 1597547) (lf 9731907717) (lf 9731907717)) (lf 26941189333009) (lf 1008921229322190992) (lf 2056403)) (node (lf 14429905047) (lf 136901614297257) (lf 68725987057749) (lf 141304291852512)) (node (lf 1466531) (lf 4161241120) (lf 1153045214564941984) (lf 3293511)) (node (lf 128104447385737) (lf 745551) (lf 16712016101) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 7315497029) (lf 7315497005)) (node (node (lf 1187857) (lf 14362173526) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 414377900465750036) (lf 17114833147)) (node (lf 14698111123) (lf 1548349) (lf 1826911) (lf 3244303)) (node (lf 125905692565637) (lf 13758931077) (lf 128108474425541) (lf 3309933))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 7449747535) (lf 69826438291535)) (node (node (lf 3025491222364862709779) (lf 138553766936676) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 103916265447589) (lf 122060220809414) (lf 139104127525053)) (node (lf 14966595739) (lf 8389107757) (lf 140202833862863) (lf 3162407)) (node (lf 88859811084653856798556166) (lf 15503843527) (lf 495453140528185382) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 53331750412305) (lf 60480388137008)) (node (lf 47832446984211) (lf 101717107859607) (lf 14967070875) (lf 140203773386943)) (node (lf 6509830161) (lf 17114325179) (lf 53332622934048) (lf 3277119)) (node (lf 468400752277372964) (lf 15638077577) (lf 7047274537) (lf 12080930868))) (node (node (node (lf 11342520453) (lf 16912449603) (lf 11342520453) (lf 11342520453)) (lf 26941055115281) (lf 5704933395) (lf 1728691)) (node (lf 14429642887) (lf 16711622837) (lf 8389402717) (lf 3195139)) (node (lf 55528357437477) (lf 1597507) (lf 1859683) (lf 3244363)) (node (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 1117020816129425576) (lf 15436374118))))) (node (node (node (node (node (lf 548869) (lf 16644333688) (lf 548869) (lf 548869)) (lf 8560118009301034107016) (lf 1695939) (lf 1007723)) (node (node (lf 3020038157) (lf 123159530176596) (lf 3020038157) (lf 3020038157)) (lf 3288670225) (lf 14698586323) (lf 140754200363192)) (node (lf 12416376969) (lf 8254890043) (lf 123709890978005) (lf 3293443)) (node (lf 55528894341157) (lf 1614019) (lf 1876069) (lf 3211601))) (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 15906513101) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 120960574963908) (lf 2072701)) (node (lf 6241624091) (lf 68723570860085) (lf 69825498701903) (lf 3227927)) (node (lf 8412526037914533249156) (lf 117111747289221) (lf 1062977070778040484) (lf 3162491))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 14966989007) (lf 131407143362735)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 103366442524836) (lf 1794139) (lf 1153060608667254972)) (node (lf 14966546583) (lf 1564735) (lf 17114587355) (lf 3326247)) (node (lf 100616656707719) (lf 127008023109831) (lf 131407143297191) (lf 123154966773776))) (node (node (node (lf 1188959098322862084) (lf 15033983072) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11745419407) (lf 15101206735) (lf 1007699)) (node (lf 12282159251) (lf 828762948696850582) (lf 53332555817045) (lf 1148555359906676926)) (node (lf 1335331) (lf 1144019321196298414) (lf 141302345490593) (lf 3227973)) (node (lf 101716705222823) (lf 127557309087880) (lf 8121032745) (lf 1335363)))) (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 1925339) (lf 2056427)) (node (node (lf 1216014781417381894) (lf 15772319828) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 97318457409704) (lf 14698569875) (lf 2056315)) (node (lf 12349341846) (lf 12819341499) (lf 139103322218709) (lf 3178761)) (node (lf 99517413531813) (lf 1613893) (lf 57731139018789) (lf 3277151))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 15906611405) (lf 1135037413930401964)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 52232641470487) (lf 68727664902204)) (node (lf 4093812749) (lf 8389107765) (lf 12913288357382577635406) (lf 3244315)) (node (lf 56628003282983) (lf 1630279) (lf 1892455) (lf 3277179))) (node (node (node (lf 9597689991) (lf 125356540198966) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 16040714439) (lf 1144045712696787118)) (node (node (lf 46732801122323) (lf 16912449643) (lf 46732801122323) (lf 46732801122323)) (lf 30239992635415) (lf 6376087635) (lf 69827176546398)) (node (lf 999903581619568782) (lf 8523341879) (lf 17114587343) (lf 3260715)) (node (lf 127005338427527) (lf 14027382981) (lf 1071984270166769830) (lf 15771762704))) (node (node (node (lf 11342520455) (lf 15436636262) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 14027432081) (lf 679987)) (node (lf 1761431) (lf 12416639157) (lf 6241869909) (lf 141304224751841)) (node (lf 811043) (lf 4094042145) (lf 141302345375905) (lf 3211591)) (node (lf 101716705222821) (lf 745549) (lf 16712016103) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 6241787981) (lf 7315693613)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 3959857203) (lf 50583239802948) (lf 8523833435)) (node (lf 1269787) (lf 12550824091) (lf 1135030266232520916) (lf 3293453)) (node (lf 125906229469349) (lf 11953940561512599404548) (lf 468429893160960036) (lf 3195235))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 1695823) (lf 7449927727)) (node (node (lf 3422724115) (lf 15301697636) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 47834259308566) (lf 141304224653533)) (node (lf 414364153214615564) (lf 4094074925) (lf 123710025162959) (lf 3227941)) (node (lf 56628540203047) (lf 12027664488512300269574) (lf 495453140528414790) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 8781650092566125265038) (lf 7315726385)) (node (node (lf 46732801122309) (lf 138555109113976) (lf 46732801122309) (lf 46732801122309)) (lf 30239925518358) (lf 14832853203) (lf 141304358985967)) (node (lf 270353) (lf 11732696719070832541742) (lf 53332690051105) (lf 3277107)) (node (lf 8486322024707295297670) (lf 15638077637) (lf 66527500755045) (lf 11274616867))) (node (node (node (lf 9731907717) (lf 1925315) (lf 9731907717) (lf 9731907717)) (lf 3288719401) (lf 1728595) (lf 2056371)) (node (lf 12282159251) (lf 16711622839) (lf 6510321749) (lf 141304157634784)) (node (lf 1859747) (lf 34088887386144) (lf 9445746397716005126304) (lf 3342663)) (node (lf 101716705222793) (lf 876623) (lf 136904835899561) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 5167947789) (lf 68726792429645)) (node (node (lf 44533509398541) (lf 15772336214) (lf 44533509398541) (lf 44533509398541)) (lf 92484965266054652776169490) (lf 50583239688212) (lf 16980599003)) (node (lf 14698373275) (lf 4094124085) (lf 53332690034775) (lf 3178773)) (node (lf 125906229436549) (lf 15369674949) (lf 130307766132933) (lf 3342701))) (node (node (node (lf 882795696314450053) (lf 136351522422836) (lf 882795696314450053) (lf 882795696314450053)) (lf 11611185293) (lf 6375989319) (lf 69826438291503)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 122060220809366) (lf 1153060609606910172)) (node (lf 12819112087) (lf 139100906021045) (lf 15101321423) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 13893165191) (lf 495452590436827174) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 6510223437) (lf 60480387940400)) (node (lf 47832446984199) (lf 100617327796375) (lf 14698569883) (lf 1153061709118554334)) (node (lf 1319057) (lf 12819292335) (lf 436900847076114464) (lf 3326271)) (node (lf 468396903785332744) (lf 127557309087940) (lf 66527500754985) (lf 12214255651))) (node (node (node (lf 11342585993) (lf 16913031292) (lf 11342585993) (lf 11342585993)) (lf 3288702993) (lf 6107619411) (lf 137454121795762)) (node (lf 14429905047) (lf 16711622825) (lf 68725718556749) (lf 3219847)) (node (lf 29139809902597) (lf 565315) (lf 6913040483) (lf 3260747)) (node (lf 8560118009301034123428) (lf 1695949) (lf 1925227) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (lf 385069) (lf 1794255) (lf 1941739)) (node (node (lf 9887797121270329483268) (lf 125358553464916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 401425) (lf 14295916691) (lf 17181909176)) (node (lf 12416458889) (lf 4228341811) (lf 139103322218715) (lf 3318163)) (node (lf 55528894275589) (lf 1630403) (lf 59930162520133) (lf 3277139))) (node (node (node (lf 2483101701) (lf 139649252048936) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 14027432077) (lf 130307497500845)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 14765695172) (lf 68727732019293)) (node (lf 4093911061) (lf 8389107771) (lf 69825364451415) (lf 3277079)) (node (lf 8412526040113556504708) (lf 125907840311429) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 16040730831) (lf 140203773255855)) (node (node (lf 945853788618670227) (lf 139653412798566) (lf 945853788618670227) (lf 945853788618670227)) (lf 1499191) (lf 6376104027) (lf 2089087)) (node (lf 14966841495) (lf 4228341815) (lf 140202699579599) (lf 3162411)) (node (lf 127005875314855) (lf 127007486173319) (lf 1071984270166999238) (lf 125353990062096))) (node (node (node (lf 1188972292462395396) (lf 15301640259) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 16040452263) (lf 14027448465) (lf 1007667)) (node (lf 14429642899) (lf 855785096552431766) (lf 68725987057755) (lf 141304359002361)) (node (lf 303139) (lf 4228358193) (lf 141302345474257) (lf 3293509)) (node (lf 97318121824393) (lf 127557309071496) (lf 136904835916005) (lf 1597603)))) (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 1216014783430647814) (lf 136353669906516) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 97318457409680) (lf 8043744303020015894674) (lf 8523849851)) (node (lf 12349259912) (lf 12685107355) (lf 139103322218701) (lf 3293449)) (node (lf 95119098552453) (lf 55531042086981) (lf 59930162274341) (lf 3293535))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 14832738445) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 52232641372183) (lf 68727664771132)) (node (lf 6241624085) (lf 499757) (lf 123710025195735) (lf 3326235)) (node (lf 30239321546759) (lf 56630687948871) (lf 57731273252903) (lf 3309947))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 13893165199) (lf 7449976913)) (node (node (lf 3556941829) (lf 16913358972) (lf 3556941829) (lf 3556941829)) (lf 34638307581975) (lf 8255168603) (lf 69827176546366)) (node (lf 999903581619536014) (lf 8523341871) (lf 9371954918371161194702) (lf 3309867)) (node (lf 127005875298439) (lf 15637995717) (lf 1071983720075411622) (lf 136349106503696))) (node (node (node (lf 1122439) (lf 876611) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 123709085556881) (lf 67076786634802)) (node (lf 12282159239) (lf 136901614297269) (lf 8389369947) (lf 141304291885304)) (node (lf 1351843) (lf 34088887386144) (lf 1153045214564942032) (lf 3227975)) (node (lf 97318121808009) (lf 876621) (lf 136904835915945) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 7315529805) (lf 8389501005)) (node (node (lf 13892968591) (lf 125358687682646) (lf 13892968591) (lf 13892968591)) (lf 3557187603) (lf 50583239802900) (lf 8523833403)) (node (lf 1270064576834265106) (lf 16845856923) (lf 1135030266232520908) (lf 3326221)) (node (lf 125905424130181) (lf 14295867589) (lf 486445941139210276) (lf 3309923))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 5436465223) (lf 8523735119)) (node (node (lf 5570207763) (lf 15772450916) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 51682885550102) (lf 141304224653501)) (node (lf 10805797015) (lf 68723570810925) (lf 140202833862871) (lf 3309861)) (node (lf 56628540137479) (lf 12027736546106338197510) (lf 495453140528414758) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 1712209) (lf 7315529777)) (node (node (lf 10182981059645083369476) (lf 139654620758136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 34088551759894) (lf 16846135515) (lf 141304358887647)) (node (lf 6509830161) (lf 12819325111) (lf 53332689952801) (lf 3309875)) (node (lf 1384489) (lf 14027366537) (lf 57731273498665) (lf 11275624488))) (node (node (node (lf 11342520453) (lf 16643981379) (lf 11342520453) (lf 11342520453)) (lf 401455) (lf 5839167571) (lf 1859795)) (node (lf 14429642899) (lf 12416622761) (lf 68725987057741) (lf 3162371)) (node (lf 1351717) (lf 4161142816) (lf 1153045214564843680) (lf 3162443)) (node (lf 128105521225897) (lf 745539) (lf 15638241449) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 11275165736) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 7315628109) (lf 68726792429613)) (node (node (lf 1771031555610981269512) (lf 136353804124246) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12282405043) (lf 120960574963908) (lf 16980598971)) (node (lf 119859250946194) (lf 499771) (lf 69825498701915) (lf 3293461)) (node (lf 6641602578041397330052) (lf 14295801989) (lf 128108474179749) (lf 3285391))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 7449731143) (lf 110621361574202983892762670)) (node (node (lf 12013723795) (lf 15435915366) (lf 12013723795) (lf 12013723795)) (lf 103366442524850) (lf 118211594469526) (lf 1153060609606910140)) (node (lf 14966595735) (lf 139100905971885) (lf 17114603743) (lf 3227943)) (node (lf 100617059377319) (lf 15503909063) (lf 131407277777095) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 53331750395921) (lf 60480119504944)) (node (lf 1252030384766599174) (lf 105015642742935) (lf 16846119067) (lf 1153061709118554302)) (node (lf 1843361) (lf 140200551833775) (lf 53332622835744) (lf 3350935)) (node (lf 468400752277372936) (lf 114362498449544) (lf 8121032805) (lf 12215148598))) (node (node (node (lf 1187977) (lf 17046683715) (lf 1187977) (lf 1187977)) (lf 401453) (lf 5839151123) (lf 2039929)) (node (lf 118209782145159) (lf 1116994424628740264) (lf 6241820749) (lf 3227907)) (node (lf 55528894308389) (lf 581699) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 8560081976655523119240) (lf 1679555) (lf 893035) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213a34cc6050d31 0xa7c17148db8bb2 0x237e34786d091bb 0x1252470c4770965) (w 0x1b42471c6ab0cca 0x17c41f048e58cca 0x1bc03c802091cf 0x23ae2a384ba91d3)) (q (w 0x23b62dc866b05a9 0x83c1a981ab05a1 0x1c04398874b0312 0x3437b86ff0df2) (w 0x23c6136809891df 0x1b3a479c6790b91 0x19cc36e48f58c62 0x23e633382d291ef))) (q (q (w 0x14cc20748fb8da2 0x19b425948fd8a7a 0x1af433984a091ff 0x240e14982d29203) (w 0x125a482c69b0d79 0x3b425e490788ee 0x38c07480209213 0x14d41dc84c09217)) (q (w 0x243e1cf84a2921b 0x4423a0c79f0e81 0x15f42da491182be 0x24562fc868a9227) (w 0x1b0248bc7ab0ef1 0xbec41149198d36 0x57c085491b85ee 0x1a6c19f86c0923b)))) (q (q (q (w 0x152c25e491f8dd2 0x20c441788410906 0x248e2ec865e9243 0xb8a492c36105cd) (w 0x17dc2d1492786c2 0x24ae0e385ca9253 0xefc2e5492d877e 0x24c61df84be925f)) (q (w 0x1b32499c5390979 0xe5c24f49358cca 0x203417e883c926f 0x1a6c35f49399236) (w 0x65445b82229277 0x130249ec16f031a 0xd34368493f8782 0x246637489189283))) (q (q (w 0x37a4a1c5d51149 0x94416849458e46 0xe5c253425184aa 0x252614982b4928f) (w 0x252e271860f0d85 0x1a224a6c54b0981 0x1c1c394494f8bf2 0x1ca631889228e0f)) (q (w 0xfec3a787910efd 0x7141724951841e 0x255615182be92a7 0x1d424abc3c10041) (w 0x12823a8c20f0e16 0x71417349598906 0x2576335859492b7 0x24224afc34506ed))))) (q (q (q (q (w 0xbdc41849618a96 0x1e8c3924963902e 0x203417888288e4b 0xbdc176880e92cb) (w 0x10841f2496592ca 0x1c2c395496787c6 0x25a611982228e57 0x21e640288790041)) (q (w 0x25ae40f82f110a1 0x88a4b6c2a70041 0xe1c4ab435986b2 0x25be33d84be92af) (w 0x25c60b781710401 0x12624b9c60f0d89 0x14bc49f497588ee 0x25e629c84c092ef))) (q (q (w 0xb924bdc6950da1 0x1a74270497d8cf6 0x2606336849892ff 0x15da3a7c74f041d) (w 0x22b24c1c15f0a7e 0x80a4c2c81905fa 0xb924c3c5f10392 0x25b60e383c312da)) (q (w 0x242a4c4c8e50965 0x262e07687ef10c2 0x242e42e87eb1215 0x5c40b982e50fbd) (w 0x3bc0728020931b 0xada4c7c88110b2 0x1844358499182fe 0x265627d86ae9327)))) (q (q (q (w 0xe5c1f38423094d 0x1214243840f11d2 0x135c37286f091d3 0xe5c20784d30a12) (w 0xe1c47484a30942 0x23a603f810a89af 0xdda4cbc28306f1 0x266e1a689998506)) (q (w 0x265a4cec6e71146 0x2674450899f865a 0x55e0ab855c933b 0x128a2aec07f0221) (w 0x19cc37249a18752 0x1aba4d1c54b12c2 0xbec41749a58d1e 0xbd417d8828934f))) (q (q (w 0x26ae17a88469353 0xac24d6c34d05a1 0x54c08549af82fe 0x26ce14982b09363) (w 0x26d633e86b30941 0x17040b883bb09ad 0x1e9c3a344d78b8a 0x26e61ce85a6936f)) (q (w 0x21c10789b70e25 0x26b433389408e27 0x1a6c36e49b78a46 0x26f63d186fe9377) (w 0x18b24dfc00d0e96 0x27062d185a7047e 0x270e19e833f0445 0xfec00689bd0ef5)))))) (q (q (q (q (q (w 0x271601781dc937b 0x3437d86fd1289 0x271e1d489c08dfb 0x164a4e4c7a30ef5) (w 0xa7c16049cb8cc6 0x273e29184b0939b 0x19f24e8c6230b45 0xafa4e9c2a90d3e)) (q (w 0x19ac16849d58636 0x276614982d093af 0xd924edc17f0b29 0x27760a781490626) (w 0x31a384c70b0e11 0x19a42c8470b8546 0x8ec11149df892a 0x237416082bf06ae))) (q (q (w 0xa9433e49e1853e 0x12541c685a293c7 0x279e0bf81da93cb 0xa9411149e98bc2) (w 0x27b623b84b093d7 0x27624f7c68f0d55 0x1a7433e49f1869a 0x27d6069849693e7)) (q (w 0x184442649f789ea 0x27ee1df883093f3 0x88a4fec3610dbd 0xcb41bc49ff8d46) (w 0x280e14181de9403 0xcb4502c6190d59 0x282632886ac940f 0x157a505c5430979)))) (q (q (q (w 0x18443554a0d88c2 0x1c0437f800c941f 0x1c0621685a28dff 0x67a508c52313d9) (w 0x106c3554a138076 0x72c4f582e2942b 0xa7c15e4a1782e2 0x286e0e182229433)) (q (w 0x27324dfc9bf041d 0xe342d34a1d85de 0x199c1594a1f82ee 0x1d2e3a5820e9443) (w 0xfea511c6630b21 0x1994357477b8ef6 0x1b92513c495144b 0x122c4e94a298a36))) (q (q (w 0x28ae27a849c93a7 0x68615d823b0341 0xafa516c28313d1 0x30c1554a2f8476) (w 0x28c631285a48557 0x26b4519c6670da1 0x1be437b800c946b 0x1be627a84968def)) (q (w 0x12da51bc4f50ab5 0xd843724a3981b2 0x27fe30689fe9477 0x1a8451ec5450dc9) (w 0x2906246867c947f 0x1252521c5510de1 0x19944f24a45871a 0x1ac435788970c1e))))) (q (q (q (q (w 0x194c2b04a479326 0x1a6c36f4a4986ee 0x29361a282d69497 0x1282527c29305a9) (w 0xea42d34a5189c6 0x295619686ac94a7 0xacc52bc6670d5d 0x296e1d484a694b3)) (q (w 0x297640b8523104d 0x27ea52fc35b0dc9 0x20fc3738841136e 0x1a240d489a905f6) (w 0x27ee2e086830b82 0x34c530c4f5120d 0x2996075810894c7 0x1704533c2f50d11))) (q (q (w 0x203c4db881694d3 0x228c531889294d7 0x26dc508884694db 0x21240ac899c94df) (w 0x1a0c53483bf13f6 0xeb45358a6f0b82 0x154410e84d714da 0x1740b881d104c6)) (q (w 0x1a0c34482fd0dce 0x27ec53483bf0b82 0xa043e8499d8352 0x29b60d489f094d7) (w 0x1a2417e89971049 0x27ec4ce81590656 0xbf4344499d8b82 0x29be0ae811093f7)))) (q (q (q (w 0x34c1594a7180fe 0x290a53ac33914e7 0x12f2521c99d0d4a 0x98c26b4a778906) (w 0xc5433e4a7983a2 0x245c3c54a7b862e 0x291a48bc52d07f6 0x297a523c4f3065a)) (q (w 0x99404c4a5f8d46 0x29fe041811294fb 0x28fc2074a8185fa 0x99413180ad08da) (w 0x28fe03f821d04b6 0x291a541c28106f1 0x17042e1899d14c6 0xa0c0ac8a00948f))) (q (q (w 0x87413184d7102a 0x1740b882fd03a2 0xb1c4ce8a470aa2 0x1a22542c5c10d12) (w 0x214c53c4a878b82 0x2a1c17a82fd1356 0x154402e8171150a 0x98c4d14a47948e)) (q (w 0x1a2417a82fd03a2 0x290c523805d02e2 0x1a224d1c5c50b82 0x154426b4a4385f6) (w 0xccc1bc44d79076 0x56c2b04a4782a6 0x13cc542c46114f3 0x2a1c51f87b8950f))))))) (q (q (q (q (q (q (w 0x135c41783bb148e 0x98c4db88410506 0xbf449c883103a2 0x6a417a89a905f6) (w 0x1741c3867f02e2 0xefc4d1899d0b8a 0xd0a26bc5c10d12 0x3ac171499d8476)) (q (w 0x26de34789409347 0x135c3414a3f8a46 0x170434144d78b82 0x2a1e29c8570948f) (w 0x169c0198627033d 0x11ac1cc83e70b46 0x2a2634482fd055a 0x18b44e08a130b49))) (q (q (w 0x28b445e8a891427 0xbf40e888270422 0x5c40d4868905ea 0xab437688d300ba) (w 0x135c45885c30b82 0xe342534a89948e 0x2a36307865a9517 0x17045448a431081)) (q (w 0x109403c83e69513 0xe642d385a3033e 0x20cc51688a51426 0x75c45581710352) (w 0x29a40e882111486 0x170c2e0805d02e2 0x1bac26b81d70dce 0x128a2e1ca471512)))) (q (q (q (w 0x26143444a138906 0x1bac26b85c10cfe 0x17062e18a471512 0x1aba2e1c2f51345) (w 0x268e19c89858a02 0xad4523c66b0b25 0x2a2633485b494d3 0xaf2547c501120d)) (q (w 0x8e435f86750466 0x2a4e31886cc9523 0x172a54ac501092d 0x2a662f38a978b02) (w 0xafa54dc6430445 0x14bc25d4a9d853e 0x122c25f4a9f8912 0x14fc3704aa181f2))) (q (q (w 0x1d8e3d587629547 0xb92552c5f30d11 0xb12553c05b00ba 0x11343264aa982ee) (w 0x18ec31e89509557 0x2ab633485b88c77 0x1a22557c5810b91 0x98c0e94ab18bda)) (q (w 0x2ace33d897d05c6 0x16da55ac0510221 0x2ae62be8ab78c62 0x2aee08980330581) (w 0x15e255ec6630b69 0x2b062878abf88d6 0x23f2561c60f0d7d 0x15da47ec82d1076))))) (q (q (q (q (w 0x3cc4c64ac58a72 0x2b1e03c8112931b 0x173a564c6110d59 0x129a565c62f075a) (w 0x179c3444acd89c6 0xafc186899c959f 0x72c170499d8582 0x2ab655684b495a3)) (q (w 0x742569c0330589 0xb7e13182df00b2 0x222256ac6bf119d 0x9744b44ad78c62) (w 0x2b6602985ca92d3 0xb0256dc6790579 0x1c240064add8cf2 0x2b7e29b84c08e13))) (q (q (w 0xd0a1acc35f06b1 0x6741604ae18436 0xd1431786de95c7 0x2b9e13382e095cb) (w 0x2ba634d835f0dbe 0xa7c46e826305c9 0x2bb62be85b695d7 0xb02577c3c307c9)) (q (w 0x14dc25e4a2f945e 0x2bce141837495e3 0x2bd60d4834505cd 0x2aa257bc6310cb5) (w 0x18bc3724aa98636 0x15ac0894af9868a 0x2bf61ac88dc95f7 0x278257fc57d0b71)))) (q (q (q (w 0x25422a49e195d6 0xa7c57489c29603 0x128c1ce81a295d3 0xb1c4c64b038582) (w 0x2c1628684a0931b 0x2a52583c51b0ae5 0xd42514b0981a6 0x2c36075810c9617)) (q (w 0x2312587c33310ad 0x27243b24b118666 0x249a4e4c39507f6 0x16a2589c29f01d6) (w 0xd6c3704b158ce2 0x23c258bc9ff0446 0x15453e48f188a6 0xb7e0b882de94fb))) (q (q (w 0xf2a324c6090c91 0x182432543cb870e 0x160e1c585828c97 0xeaa247c389091d) (w 0x5c40e843ab870a 0x7560b881d483a3 0x19320e9c17103a5 0x181c315464d8c12)) (q (w 0x18b6303862c8c57 0x67a0d1c16f0345 0x5bc0d2419f82de 0x69e0b781a6834b) (w 0xaaa0d0c16f0341 0xbb458942ab862a 0x25a60b789689627 0x1882555c6091555)))))) (q (q (q (q (q (w 0x5a40dc46218bfe 0x6f60b481bc8373 0xa720ddc1690375 0xe04240429d82d6) (w 0xe561be83948903 0xeda1dac37f0769 0xdf41c943b786fe 0x18fe300863e8727)) (q (w 0x6222bfc6030afd 0x59c0c5418982ce 0x261e03889868317 0x2a724c7c80b131d) (w 0xbcc4a74a9d85de 0x2a4619f8a909633 0x25b258dc5d31571 0x180431d496d870e))) (q (q (w 0x23be0b388ee8c77 0x32382c7050019 0x1c0c00646fb8df6 0x1c0e3a3820e801b) (w 0x83a3a3c749041d 0x1d4c14e420f8e9a 0x1d363aa829c8e93 0xfea14ec7570539)) (q (w 0x1de41fd47538eee 0x1d5e3be83fa8eab 0xfea3bbc77f07f5 0x1e1c24043fb8f02) (w 0x1de63cc857e8903 0x15fa3bec7950afd 0x1e4c2bf477f8f2e 0x1e063d686988aff)))) (q (q (q (w 0x1a623c3c7b10d31 0x1ebc34c47938f52 0x1a663d286988f2b 0x1cea3acc7a70eb1) (w 0x1e9c3b5473b8f4e 0x1e263d387888ed7 0x1d4a381c7a70e05 0x1e9c2bf47538f4e)) (q (w 0x1a663d386988aff 0x1bea399c7ab0e65 0x1eac3a346fb8f56 0x1d563d587548e8f) (w 0x1e4a3bec7ab0ef9 0x1e8c39a47938f56 0x1cfe3d1873e8e6b 0x1dba3b2c7a30ec9))) (q (q (w 0x1e8c3a4476f8f46 0x1dc63cf87708e93 0x83a006c79f0019 0x1e7c3ab420f8f3e) (w 0x1c3e3c8870e8eaf 0x1c7a38ac7910e29 0x1e443b3471f8f22 0x1dce3c887728ecf)) (q (w 0x1c123c7c7910f1d 0x1e443bb47058f22 0x1d763af875c8eef 0x1cba39cc75f0e71) (w 0x1d7c3a2472f8ebe 0x1c463af87108e8b 0x1c5a390c75f0e41 0x21d401047178ebe))))) (q (q (q (q (w 0x101620280208ebf 0x821c4c3890041 0x1f8c0104385870a 0x1e5e43980208f23) (w 0x821bdc37b0041 0xe2c0104387870e 0xffe1ff80208717 0x82205c40b0041)) (q (w 0x21a401047999026 0x1e8e42e80208f3f 0x823d2c87d0041 0x218401047a79102) (w 0x1eae42280208f53 0x823d6c86d0041 0x20b401047af90ca 0x863df80208f63))) (q (q (w 0x103a00fc01f081d 0x5420747bf8fce 0x6e00d840e802b 0x1d7a207c8010f7d) (w 0x5d42c1475f9002 0xaae0b982aa8b07 0x1e5a3c8c1650f21 0x1f941bd47978ffe)) (q (w 0xe2e0ba838a86f7 0x1dfa3bcc16d0ef1 0x5b42bf477f82da 0x1df60b6877c8aff) (w 0x1e7a3ccc7d70f31 0x1fac3d1479f8fee 0x1e9640387a48f47 0x1ea23d3c80b0f4d)))) (q (q (q (w 0x1f7c3d547a98fde 0x1eb63fd87ac8f57 0x1ec23d7c7f30f5d 0x1ed401047b18fb6) (w 0x1ed650b82e68043 0x16a23dfc17f14d1 0x19dc3f1c6b10c1e 0x1f9e25384a309c6)) (q (w 0x204e0bf895d0561 0x129c243839f0711 0x68a416c50d0942 0x21161608a2f0066) (w 0x5400d801f10f1 0x3941c2485d9196 0xcac1bc486181de 0x3bc072887890cb))) (q (q (w 0x18ac12186c090d3 0x129c215867310db 0x21ce28689010942 0x261c1008233034d) (w 0xafa0d3c1c90be2 0x19d43518a2f0686 0x21f614982b290eb 0x22060ca82a30581)) (q (w 0x128a4aec35905c5 0x12624c3c475071a 0x106c4a84a1781a6 0x164c2ca85ff0456) (w 0x2c76318883694d3 0xb0258fc28706ed 0x177c41a4b218326 0x2c962ef88bc9647)))))))) (q (q (q (q (q (q (q (w 0x22ea593c5df1099 0x7141c44b298bbe 0x21b435e4b2b92fa 0x1284243838490db) (w 0x1e62597c4a7165b 0x1ec2598c0ef01ca 0x1722599c0ef01ca 0x138c2ad4b35838e)) (q (w 0x2b2433389ae966f 0x2cee34b89409673 0x29612e82690149 0x2cf62c986630d55) (w 0x26f623d84791379 0x26fa59fc23f0c55 0x1b825a0c1ad0366 0x18bc32d4b438d36))) (q (q (w 0xafa5a3c60f168b 0x76a5a4c6c10cea 0x16da5a5c1770352 0x2d362be86310362) (w 0xfea4bdc51f12f5 0x2bb25a7c45908ba 0x252c3304b518362 0x180432d494b8ac2)) (q (w 0x59c0ed4b538bfe 0x3dc0634b5582d2 0x173a5abc2a30916 0x1e6c3104b59877e) (w 0xa6c169479b8eee 0x17942f088b896b7 0x2d7e272849496bb 0x13945b0c51f0ab5)))) (q (q (q (w 0x2d960de81da96c7 0x152c5a14b678b16 0x25ce271897296d3 0x21fc2c8860f1275) (w 0x2dae1be838310ce 0x7825b6c54b0dc9 0x2aa5b7c17700c2 0x13a45b04b71812a)) (q (w 0x2dce28d86d096c3 0x16e25bac54b0975 0x2de62be8b778362 0x1b025bdc3bd07bd) (w 0xee44754b7d885a 0x24de288893691d7 0x2dfe2a4854310b9 0x15f45c0c6310b69))) (q (q (w 0x2e1633382d09707 0x1e9a5c3c1af05a9 0x2e2646980150036 0x19625c5c4e3092d) (w 0x11742b04b8d8c1e 0x17fc3008658971f 0x2e4e07d893e9723 0x21ec5cac6110b21)) (q (w 0x2e5e1be838310ce 0x17fc30286ad1199 0x2e6e3478ac89733 0x15825cec6050d55) (w 0xa6433746578cae 0x2e862a484c0973f 0x2e8e19386930d5d 0x2e96125824d0d9d))))) (q (q (q (q (w 0x2e9e1c0837d0929 0x2ea630286010d9d 0x92c1248b851749 0x2eae3a98782970b) (w 0xb41c987090ed1 0xd845a14bad86fa 0x2ec63018592975f 0xb5a5d9c66b0b71)) (q (w 0x2e725dac24b0492 0x8a43584b9d8bfe 0x18741c789de976f 0x104c51186aa9773) (w 0x1242dc4bbb8c3a 0x9341248aec977b 0x2efe2be8592849b 0x125c24e838f1379))) (q (q (w 0x11042da49bd974e 0x11c5de4bc1887a 0xe4e2098392977b 0x16425e1c34505a1) (w 0x19d43604bc58afa 0x18043664bc78586 0x1a5c3684bc98c0a 0x124c5d64bcb8692)) (q (w 0x2f3e1df85c6979b 0x1b325e8c57d1779 0x2f4e292855f0876 0x1ab25d8c5ff1761) (w 0x19ba5eac61f0452 0x1a9e35385898b12 0x2162511ca230d59 0xec1c24bd78a96)))) (q (q (q (w 0x187c4e58bd497b3 0x2f6e01581dc97ab 0x5400f801b0f3d 0x2f7e20d83fa97bb) (w 0x1b825dbc22b176d 0x120c4984be18dea 0x2f660b78bd897c7 0xba25f2c31b06f1)) (q (w 0x146c2604be781fa 0x2fae0bb859697d3 0x277a5f6c67b0979 0x2fa25f7c413082e) (w 0x180c2c84be9875a 0x1a5c3674bf18bfe 0x2fd653b885a97e7 0x2fde25184290a2d))) (q (q (w 0xe1a5fcc1a905d1 0x105c4714bfb803e 0x9e43a74bfd8826 0x6c3d44bff84e2) (w 0x300644e801f002a 0x1b923adc75b06a9 0x28bc5814c038ce2 0x1252581c90f0546)) (q (w 0x10fc2dc4c0588f2 0x6c42be85d716a2 0x30261d684c0980f 0xefc1f24c0b81b2) (w 0x303e33885c8981b 0x304627d83330d5d 0x304e292851f0eed 0x3056292851f0ef5)))))) (q (q (q (q (q (w 0x2e225afc47916bd 0x224a5c4c8d3003e 0x18bc3694c178a96 0x306e2a5887e9833) (w 0x156a60ec6e71275 0x13ec2ad4c1f89e6 0x5cc0b782bc9843 0x309633a82c09847)) (q (w 0x309e26186770b95 0x2fee1dc83c117f5 0x30a6236839b07cd 0x1302615c33106f1) (w 0x152425d4c2d877e 0x1ac1f24c2f8772 0x5cc4f9840e9863 0x23ea4f9c38b070e))) (q (q (w 0x99c0e848fb869a 0x30a2619c5cb0b8e 0x182c2c14c2980ea 0xf9401a83dc8b07) (w 0x30de1d583dc986b 0x1b0a61cc1b103b5 0x192a61dc4250846 0x2d0c4dd8c3d84d6)) (q (w 0x2df65be8c1c987f 0x1d41cd846d07bd 0x2b0e18d8ac28737 0x31061e080ff0981) (w 0x1b32621c48b0711 0xd745684c458d1e 0x311e223864c95a3 0x216a126c24d06ed)))) (q (q (q (w 0x2f042af4c49974e 0x312e02583b49783 0x313630e838f11c5 0x313e1a581b505a1) (w 0x16d2628c1b705a9 0x2f04629c43b086e 0x31560bb82c09783 0xec61d881b70b71)) (q (w 0x12ea62bc60f0d61 0x18bc2db4c598a82 0x1a3433186e518b7 0x17042e44c5d8d5e) (w 0x14522e0c6c70b8e 0x68a28ac5190802 0xc40454519873a 0x28da018c0ab015a))) (q (q (w 0x3641734c5f82b2 0x318e232857698c3 0x18c432c4c658a7a 0x524134809898cf) (w 0x7c29982698296 0x3112634c46508d6 0x192c36f4c6b8c62 0x31be376868698db)) (q (w 0x1a1a638c07f0225 0x184432d4c738dd6 0x38c074879898eb 0x31e6563810d18ef) (w 0x21b263dc50d094d 0x18445114c7d8b3a 0x3206271857298ff 0x2b62641c0ed1265))))) (q (q (q (q (w 0x1440874ad980a2 0xcb463f4c8585ca 0x321e07984bc98ff 0x44a644c5df1035) (w 0x25f425f4c8b80e6 0x1bc1c44c8d81e6 0x32462308560991f 0x574649c0e90221)) (q (w 0x18c43694c9580d2 0x326628d8b92992f 0x326e01d859f0345 0x3276086804f0225) (w 0x146264fc0ed0219 0x2b742d34519873e 0x1bdc3b083949943 0x329647886e49947))) (q (q (w 0x329e1608a2f0345 0x1722652c6751949 0x170a26bc5c709ae 0x16042d14ca986ba) (w 0x9ac5734cab8bce 0x32b624184be95cf 0x135a657c519094d 0x1b32658c5e70b02)) (q (w 0xff42894cb38c6e 0x32d6241849e8a27 0x1b8c3708ae713fd 0xe7424f4cb786b2) (w 0x15f42e985929973 0x139c28e855a9977 0xcc45db8378997b 0x32fe34786ce976f)))) (q (q (q (w 0x330626384cd092d 0x330e0b4816b05a1 0x331643385df172d 0x2ce2663c34d10fd) (w 0x1dc0894cc9865a 0x33362798ba69997 0xb1415f82a317b1 0x15cc3758cc6999f)) (q (w 0x136426e84a099a3 0x33562f9886c99a7 0x1b3a66bc15f0ae5 0xa4c3374a099412) (w 0x336e1c1838119b3 0x273c43f4cdd8d1e 0x33862918c5e99bf 0x53a671c501174d))) (q (q (w 0x3312672c6e304da 0x177c4334ce78d4a 0x33ae1cf84a699d3 0x216c676c4f51891) (w 0x33c61ce886699df 0x136426e84a119dd 0x33d6107878099e7 0xd2c1a68347044e)) (q (w 0x5641b982b106f2 0xfdc43787e10656 0x331c1b94cf78526 0xdf42ef8590998f) (w 0x1ba46634cf98706 0x331e36186bd0636 0xd141a68b4310fd 0x33ee18d86b706e6))))))) (q (q (q (q (q (q (w 0x11c467ec1610ae1 0xddc14387bd19ff 0x33ec48c887f069a 0x136426d84df198e) (w 0x137e43d8cf310c6 0x1ef4663c4710ae1 0x54c26c84db02aa 0x210c679886309be)) (q (w 0x136e3088cf889b3 0x13646698ce310b5 0xde404e871289b3 0xccc2b08135176e) (w 0x21bc3f084fb02b2 0x1ef204ec3eb000a 0x1cc08544df80fe 0xd2c08a809c8e27))) (q (q (w 0x1a6c372409d868e 0xdfc06c84b499a7 0xcbc0984cf38702 0x1c7410780d7010a) (w 0x19bc67b86990f02 0xe041bf84b50596 0x2c002886f0fc2 0x454042c3f70706)) (q (w 0x4c61a3834d0696 0xd1c1a6834b0109 0x19041dd85c6810b 0x4c604e81308e3b) (w 0x21c40628937003d 0x33ec389837a99f7 0x1ef40ae814f012a 0x21ec67983450262)))) (q (q (q (w 0x2760ac885b013a 0xdfc04e851b0961 0x1244676409d8702 0x219a04ec09d0263) (w 0xe243078cf914b6 0x1f9425086c3090e 0x178c2ca4ced8d36 0x35e06b813299f7)) (q (w 0xa0438a871f010e 0x1443787e117fe 0x47a002c3eb0016 0xbdc15f82a10546) (w 0xc7c41580051022 0x8a467684e30656 0x4541b983770636 0x65416241338922))) (q (q (w 0xdfc4e743eb85ee 0x4cc67747158702 0x56404e871510fe 0xdca38fc84309b2) (w 0x34061968ced82b2 0x340e0ac833306e5 0x136404e871f10f6 0xfac433409d9086)) (q (w 0x183c1418cf91022 0x33d238fc69b0d86 0x276418e866f0492 0x138c38f882b0526) (w 0xe0436381331892 0xfdc1c1886f0fc2 0xddc1b982290636 0x1c943a5413390f6))))) (q (q (q (q (w 0x1f84481831d01c2 0x1c96005800910de 0x138c27a895910b5 0x341617b82be99eb) (w 0x33d424a80051022 0x1c9c07082d30522 0x21bc3f08381041e 0x4541be800b0012)) (q (w 0x1c94415831b10be 0xdcc1bb8229170a 0x261828b9e800b 0xdcc00283830702) (w 0x2e2418960800b 0x4cc392cccd10b6 0x1642f800510fe 0x306c076813117e9))) (q (q (w 0x218c0ac8005069a 0x210c431809d10be 0x115c2b8400589b2 0x15c42358014813b) (w 0x4ce0768539121a 0x1f8629a84650ae1 0x4ce438813306f5 0x4cc00f846b150d)) (q (w 0x219a099c8710fc2 0x57c09947e199f2 0xe041bf84b48267 0x2fd603c810a973f) (w 0x217c0af8b9f01b2 0x306e26c80050266 0x14ac337878f0f29 0xdcc1a683470596)))) (q (q (q (w 0x3124671812f0252 0xdf41c083f112ea 0x12c442d83f70706 0xfc62a8838106fe) (w 0x42c086808305fd 0x306c59783f087ef 0x4cc42f87e5173e 0x4ce42184d9000a)) (q (w 0xdea1f8c53b0dc5 0x2e9a60dc01f002a 0xbfc0894ce389c6 0xcc0cb819d19eb) (w 0x128c31686770b52 0x57c08f83a9042a 0x128a67cc4d906f6 0x33e40628d07873a))) (q (q (w 0x142c43d84db10ce 0x19fc671885b0a1a 0x33ea002c0050266 0x4ce1c1837d02fe) (w 0x1f9a671c23f033d 0x20c0874cf9873a 0xe0c1bf8b7699f7 0x12962d084a49a13)) (q (w 0x21aa2d0c5e91865 0x14fc3714d0b95fe 0x30de61a8c369a1b 0x2c5c5be854d0029) (w 0x47c10a821b061e 0x1a6c37388710fca 0x343e3f2882c96fb 0x217a688c39f06f5)))))) (q (q (q (q (q (w 0x34442518483139e 0x343c4318b7d10fe 0x2df61bd838106fe 0xf8c2218c3b0029) (w 0x34c24d4c3b87ce 0xafa24dc37d0702 0x34464158d0f85f6 0x47c27a830f0936)) (q (w 0x345617e894e9a27 0xdc268bc5ed10d5 0x344c42d4d19869a 0x1364002887716fa) (w 0x344e187811e96fb 0x5468dc15f18c9 0x47c18b86c10a1e 0x2df443186ed1a26))) (q (q (w 0x1443b84d910e2 0xc5408f431786f6 0x12fa18ac4d9062e 0x7c05e80c50772) (w 0x24c42c1431790e2 0x30c33e86c30c46 0x20aa5bec0bd018a 0x4ec24d810d05f6)) (q (w 0x2df4271851110b6 0xc5c05e80c5097a 0x218c60e8cde862f 0xe041bf850f085a) (w 0x1b9c66f886296fb 0xe041bf86c10dda 0x5744744b7d96fa 0x1664320858299bf)))) (q (q (q (w 0x307433e86830dba 0x273c28d887f0dce 0x5641c0837f0ab6 0x166627180c3018a) (w 0xa4c60ec32b14e5 0x216c687882b1a27 0x30c2cc88630a1a 0x218c508887e8b33)) (q (w 0x128437686e710b6 0x3141bf85990d82 0xc5c42f8b7d003e 0x336c688431790e2) (w 0x2dcc25e45998186 0x2dce28889589423 0x1a342cc4b7d90b6 0x1f40844317862e))) (q (q (w 0x1b9c5a1459982ba 0x347638a887e9a23 0x4ec09c88631a22 0x347e05e810d02be) (w 0x218a690c5ed0d05 0x3145828d238e2a 0x3494539885a9a4b 0xbec41582930636)) (q (w 0x166c2f685829a4b 0x29cc42d86830946 0x21fc373869b0cfa 0xbec41582931a4a) (w 0xc6c06180c51a3e 0xbec24d882a8187 0x4ec431810d09ea 0x2f406284bd1266))))) (q (q (q (q (w 0x12fc225801f16fa 0x21c4061885f097a 0xc5418b80bd018a 0x1443b84d91086) (w 0x128421484a2817b 0xc565fb84a08187 0xc5e08781370225 0xc5a24dc2fd00ee)) (q (w 0x1c04253431780f2 0x26bc43389c70752 0x42a2cdc8710d02 0x166c37081450276) (w 0x336c347887f00f2 0xce424d8811062e 0xc4c687882b0526 0x3141c4811f061e))) (q (q (w 0xc54339867b0cee 0x1364421887b0fca 0x4ee05e800510ee 0x218a0a2c32d06e5) (w 0x4ec42d8313999a 0xdda09dc0bd10f6 0x337441543178502 0xc3c1a1449b85f6)) (q (w 0x3374521882a861f 0x1a0a26cc5d110f6 0x136443f859b8dd6 0x17cc34144d98ba2) (w 0x1bac59c88670e03 0x20ac196849b10fe 0x126e17e82fb1022 0x2f409d887b18e6)))) (q (q (q (w 0x24ce421800510ee 0x23d44358acf172d 0x24cc43f868f069a 0x21ec09d849b09b2) (w 0x210c0028877017a 0x2f61968ac8800b 0x1a0a09dc34d0d9d 0x138c2b8449b8bce)) (q (w 0x17445cb44d988ae 0x18aa4e3c5f31267 0xd3464b4b7d8856 0x343e684881097ef) (w 0x17b443585f90ba2 0x122400d4d1f9086 0x259c25f84c1088a 0x172c028805907ca))) (q (q (w 0x17442f38b969a4b 0x2044664882a9a4f 0x219c17e8a431a53 0x17b45214d2b90f6) (w 0xa4c1a682d29a5b 0x31ec2ce86829a5f 0x30f4370459d9202 0xd3447a4d318dba)) (q (w 0x16f269ac68f1a67 0x6c41c1837f0c62 0x34c269cc8111a6f 0xe742d14d3b98ca) (w 0x34fe2918bf69a7b 0x350615881770fcd 0x342640885db1a11 0x129c33d86b9057d))))))))) (q (q (q (q (q (q (q (q (w 0xccc0424d438946 0x1ef4143837906ee 0x3640858cdf02a6 0xaca042c491173e) (w 0x351e1498d458656 0x210c08a808519dd 0x156a042c00500de 0x120c25084e31932)) (q (w 0x45642f813110b6 0x56c3de80690215 0x217c078811502a6 0xdda042c005010a) (w 0x4c6143811582aa 0x172a6a4c1291891 0x352e1e185810392 0x3a46a6c06f0215))) (q (q (w 0x183c31187e09a9f 0x218c0af8d4e9aa3 0x217a002c005010a 0x3640788085973e) (w 0x11ac1cc83de9a9f 0x35560ca82c09aa7 0x21aa6abc39d094d 0x25dc00d4d0f9a1e)) (q (w 0x121c2504977921a 0x306e00d8c1a9ab3 0x306a6adc15506f1 0x354c4bb4c1b90e2) (w 0x25de03780f10782 0x17442f485f71a1d 0x57c6a7810a9a1f 0x9143164d4f80de)))) (q (q (q (w 0x354c68785aa9aa7 0x357e68783e69abb 0x343c4214d6188ca 0x19c428384e09ac7) (w 0x67401e85a71aba 0x2d5c244852f06f6 0x353c6b08c1b000a 0x13826aecd631086)) (q (w 0x1a741bd848d0a66 0x169c4e0819d0a0e 0xf8c6ae83cb0b02 0x144388c1b1ac6) (w 0x12364218d4f1ac2 0x210c246846b1abd 0x57c679810a891b 0xe841bd8b5710be))) (q (q (w 0x12366a78005091a 0x15c2270c4871a0d 0x138c28d80d918d2 0x31240af89ed173e) (w 0x2d5c42f84e110b6 0x123403f807906f6 0x14438837f1a9e 0x27b62c085a6891b)) (q (w 0x57c624c53d0ae1 0x20b41cb801b08ca 0x136c43d850d18f6 0x219c43887e5090a) (w 0x2c1426d887a98d3 0x25fa634c86718d2 0x1234634497f8a5e 0x364076808498d3))))) (q (q (q (q (w 0xde26a7c10b010b 0x217c18d89751a92 0xa141518b570586 0x1e440887bd06f6) (w 0x353c041807f00de 0xe0c1be859502ee 0x57c42d85df000a 0x1236634848d10ce)) (q (w 0x306a634c0610215 0x285a6a4c52f0a6a 0x20ac6a7c37d0702 0x357e246885b1abb) (w 0x306a6b0c4b110bd 0x14e46b04d638a66 0x35861c0837f0a36 0x13422480a104d1))) (q (q (w 0x15c404281490216 0x286002815f1ac2 0xac40bb8cf91989 0x284286887b0672) (w 0x20ac42182931abe 0x19cc35e40a1891a 0x11262108425093e 0x15c2246c07907bd)) (q (w 0x337443d4d5f82be 0x337637586ed10fe 0x35962f688f510d5 0x21da502c3311409) (w 0x21fa6b3c0a10d06 0xbf443b4d699306 0x210c6b48d390142 0x34dc48a88109a73)))) (q (q (q (w 0x21dc4218d691a72 0x21dc6b38d170142 0x1a3c47a49158142 0x290a6b3c87b1a73) (w 0xd346b3886b1a4e 0x1bac43f8cdd1056 0x21dc48a86ed1086 0x359452149158142)) (q (w 0x21fc668882b0d1e 0x159c375856d19ba 0x210c35289c70d06 0x334648a80a110ee) (w 0x141c66ec4651835 0x337434e8cd49a4f 0x1bb448a86831a4e 0x28443b8cd110f6))) (q (q (w 0x2842228d628143 0x17bc34440a1922a 0x245423580a099a3 0x245668f86828143) (w 0x1ac266ac2830cbd 0x2846914cdd865a 0x8fc2168cae9a3f 0xe744dc8cab1382)) (q (w 0x21c46668d1510b6 0x1a24695858110f6 0x21fc37380a110c6 0xac2657c9151a3e) (w 0x34546844ccd865a 0x32bc4354d099086 0x245437389c71a12 0x218a4e3cd1f10fe)))))) (q (q (q (q (q (w 0x1bc44e3885f0e4a 0x1c9648a80a10d4a 0x24c2657c07f07c9 0x34946194d098916) (w 0x23ea68fc5ed077e 0x24c425d80d90a36 0xefc68a8d1f0cee 0x1b9c43f884310e2)) (q (w 0x217c48a872510f6 0x345440849c7938e 0x21fc4e3886b1a6e 0x1c9443d89150dce) (w 0x36416947259086 0x271e2c08d1e922b 0x30ba691c0831089 0x5dc2d54d258906))) (q (q (w 0x34ae0ac88649a4f 0x14442848d251835 0x34de1dd83e49a4b 0x15842308cdf0f79) (w 0x217c5cf80d902b2 0x138c05088631a4a 0x358e03784049a4b 0x359607880e706f5)) (q (w 0x136e39284db10ed 0x21ea680c3451a01 0x359226dcd2509b6 0x268624184bd1342) (w 0x34060508d0110c5 0x5742b084610f79 0x364680814b02a6 0x146c4d0885f173e)))) (q (q (q (w 0x26860508863000a 0x115c23084df07cd 0x343c1ce89a10ab2 0x28443184db10ce) (w 0x210c692887b09c6 0x137e076810a89b7 0x137c01a806f06f5 0x217c0a98b571426)) (q (w 0xe041bf84b10ab6 0x26860508863000a 0x243c6b2893f06f5 0x146c002848316ae) (w 0xa1c1bc493f9342 0x5743de833316af 0x121c3854d0182a6 0x13403c837b1a1f))) (q (q (w 0x36468081490216 0x1449f885f173e 0x136c41589a10a36 0x136692887b09c6) (w 0x138c026849510b5 0x355c026c37d0702 0x136e27984948293 0x171a189c0a10625)) (q (w 0x331443b493f8786 0xc4c42d81490e4a 0x33dc66d414990f6 0x218c0a486a51086) (w 0x118432e43138142 0x270c361871f0c1e 0x1f94669862f04da 0x21dc050886310e2))))) (q (q (q (q (w 0x1340a4869b0e4a 0x5440a5815d0f7a 0x18943f04005800a 0x270c11186c30c1e) (w 0x146c002836306b6 0x21c43f2837f0962 0x1c9443b804d0702 0x52434d83131056)) (q (w 0x2844318d1d19e6 0x52606c82d4800b 0x284431895919dd 0x16002885f009a) (w 0x216a026c39d1969 0x358c1f140a19a9e 0x1f945fd8c1b1542 0x282a189c00510e2))) (q (q (w 0x3cc189865d8912 0x50c0884313800a 0x1407984bd05c6 0x1c961a282e88e3f) (w 0x56c1088b1f03a6 0x1c7c17682f1033e 0x16ac1bd82a70916 0xf041df87bd10c6)) (q (w 0xf8c236846b084a 0xc4c00280f307ce 0xba40d481de8627 0xa040ad8377068a) (w 0xf0464188628783 0x122c498886b0bba 0x20443de837b054e 0x184041807f00de)))) (q (q (q (w 0x299c43b80f30626 0x122425e4313800a 0x11ac60d8d490783 0x1f860ad8b1e8e3f) (w 0x21ea421cc290f7a 0xc6c19686751876 0xd140ad837905d2 0x30a442187bd0506)) (q (w 0x16e40d4865d1836 0xbc441588110bba 0xe0c438837f05da 0x1c7c43183bf10d6) (w 0x1e41f383e30886 0x1e4087800501e6 0x299c43b80f30626 0xcc1bd4313800a))) (q (q (w 0x19e415380510b4e 0x1c7e00282e305ce 0x19dc2d38ce30b45 0x353c251885a9087) (w 0x268600282ed1056 0x138c2868cdd10f5 0x1b8435a85169417 0x218c4e7887f06b2)) (q (w 0x10b4258851b1416 0x168c0cd860f094e 0x19dc24288430b4e 0x353c42d89a10ce6) (w 0xdfc17682f11056 0x141c088710fca 0x43a4d0c31310be 0x36443f83610e3e))))))) (q (q (q (q (q (q (w 0xe041bf84b5139e 0xc4c42f89a1000a 0x148c589887e8e3f 0x1c7c4314a0b800a) (w 0x268467989108e3f 0xc4e38f831310be 0x1c7c61dc15f0219 0x1e41bd471f9342)) (q (w 0xc4c38f804f01ca 0x71c1004313800a 0x3bc03781108e3f 0x32160778c849343) (w 0x6a408783d31919 0x17441c1837f0b72 0x17a4435800501e6 0x2c7c3de4c8d8626))) (q (q (w 0xb9c0a9807f068a 0x3640d4810d021e 0x17a443584b50b72 0x141c1838106fe) (w 0x323442f83130ba2 0x3cc25a885e8f7b 0x32361c0837f01b2 0x357265ac28306e1)) (q (w 0xd841744cd385da 0x21fc25180050cf6 0x16e42da81a90c62 0xe0c1bf85e910d6) (w 0xdc2189c3130ba2 0x56c1bc4cdb868a 0xc4c50b885a99c7 0xbb4415837d0702)))) (q (q (q (w 0x1464680050f7a 0x1ef637386868627 0xb82646c5d10d11 0x1ef45cb4cf786c2) (w 0xdfc5c14d018ba2 0x340443f85d110ce 0x1a2468b83130d12 0x6a40e38d0a9a03)) (q (w 0x4cc49288111a17 0x21fc50580d91056 0x177c4e784b1096a 0xe041bf8d0110ee) (w 0x282e1898867000a 0x21dc680c1331021 0xbb417a82f11056 0xc4c43380051416))) (q (q (w 0x282c509885e9417 0x34060418d009417 0x178c43581c71021 0x33ba68bc0050baa) (w 0xf4c0874a0b9416 0x34960758c3a9a3b 0x1417a8a0b10c6 0x353e04189109a93)) (q (w 0x33a26aec08307cd 0x33a66a488770626 0x219c6a48d0110ed 0xc4c6734d018626) (w 0x1af2673cd4910ee 0x113460d850f0c52 0x1ba45a189bb06b2 0x19cc00288710fca))))) (q (q (q (q (w 0x25f2314c4b90912 0x2e0c178886b038e 0x1b0c18d88131022 0xdf41bf85df1aa2) (w 0x19cc1898867000a 0x352443b8ce710f6 0x358e4868c1a9aa3 0x122400280f31aa2)) (q (w 0x339c43d862910fe 0x358a314ca0b10c6 0x21ec50588630a1e 0x122400280f319ce) (w 0x15962b2810c9aa3 0x204430782f10d7a 0xe0c1be81330b22 0x21dc5058863000a))) (q (q (w 0x21ec18988671a92 0x18a4260867319ce 0x140798ce91aa2 0x18a650588631906) (w 0x339e28686e91209 0x4cc40882f11221 0x282c43180051a02 0xc4c4338d4910ee)) (q (w 0x18a6314885f19e6 0x1652505c1c705c9 0x219c1c1837d18aa 0x20ac176829f0626) (w 0xc4e67480050c52 0xec314c8611875 0xa7c18987e50582 0xd40874c55800a)))) (q (q (q (w 0x33ce1ce831299d3 0x331443b89330d11 0x34a2499ccf30d4a 0x219c49982ed05e2) (w 0x342a499c00519e6 0xdc2662c00506fe 0x2042679c34504de 0x219c088813305e2)) (q (w 0x57c2b8839d07ae 0x35842868313000a 0x3152680c93310f6 0x20aa62ac00505da) (w 0xb9a62acc551a02 0x4cc40882f1198a 0xc4c002839d10ce 0x306a099c00506c2))) (q (q (w 0x12f42a18549072e 0x21fc4e7885f0906 0xc4c1c0837f0266 0x2782099cc5510c6) (w 0x1f94099882b05da 0x306a099c00510e2 0x1284061844b0a12 0x21ec24184bd097e)) (q (w 0xa1c1ba4c1b9266 0x1c5460d885e98ab 0x1ef443f8c6f10c6 0x21dc17a893310f6) (w 0x172a099c0050266 0x21ac408867912da 0x345c2ea85e305ca 0x21dc1ce839f10ce)))))) (q (q (q (q (q (w 0xc4c00287e50d12 0x33c2499c1330ba2 0xbc443b88110bc6 0x14099893305ea) (w 0xe7c43041338626 0xc4c00287e50266 0x21862f98a668267 0x442499c13319dd)) (q (w 0x1f94314496d8106 0x24cc4318313000a 0x18a41d083128c53 0x18a6691810e8627) (w 0x1414f8313010a 0x20ac09980a0810b 0x14dc36e4085810a 0xc4e18583708143))) (q (q (w 0x216c0028cd30109 0x8f40cf40858266 0x24ce18583728267 0x273260dc2eb057d) (w 0x802662c2eb032a 0xb52669c5f100f6 0x7c3d148ff91fe 0x33be446801b002a)) (q (w 0x130425e83c91885 0xd1c05989be9887 0x33c61688c4f05aa 0xaf2680c2610c99) (w 0x12d2685c1950542 0x131c1fd4d1788ee 0xd4c4a84d23883e 0xec0cf435186a2)))) (q (q (q (w 0x35262c0892a9a53 0x1c22580c4671601 0x289a6a8c0cd01aa 0x12244bf4d6189e6) (w 0x11ac00d497f8a0e 0xc341114d6388ca 0x359636086bd0486 0x265262cc48918b1)) (q (w 0x1aba4cac68f0672 0xbc37e4d67866e 0xacc15b8293052e 0x3cc26046fd8926) (w 0x35262f58d489ad3 0x1cd406e8b870311 0x35ae3a7874b0e0a 0x192a6b6c22f0d61))) (q (q (w 0xac2136c26d08a6 0x12d26b6c3371ada 0x35be06e82d50096 0x26226b8c437076d) (w 0x1e524c4c34d0a46 0xa0c5aa4d738eee 0x35d61d684b696ab 0x2ade0b68169156d)) (q (w 0x17bc6bbcb550fa9 0x2adc3fc4d798ba2 0x202452185d11af2 0x3cc25f4ab79626) (w 0x35ee27189a49af3 0x35a24a9c0ff12a5 0x3f41724d7d8a6e 0x3bc07287909aff))))) (q (q (q (q (w 0xbac14f86288f23 0x2c843c84d81998a 0x1e46175829f1b02 0x2d52557c1cb155d) (w 0x360e4018d818bca 0x1e463c887d5156e 0x12ca55bc5e50fa9 0x19ec1604935926a)) (q (w 0x361e06c89109b0b 0x36260b5816905a9 0x35dc0418d8705a9 0x1e443ee816b02d2) (w 0x30ea6c3c5d11aef 0x270c6674d8b81b2 0x31bc2ef88029b1b 0x7246c64d8f9aee))) (q (q (w 0x160410085a70386 0x17643fc80831b1b 0x5946c787f5032a 0x361c63788030ffa) (w 0x200c6bb8ab71aee 0x36043ea4ab798de 0x361e17b88031aef 0x28c255bcab705f6)) (q (w 0xbec3434d8f8332 0x364e2418d069b23 0x26b26c3cd911b0d 0x36326cac16b02d2) (w 0x1fe43fa8083032a 0x17942ec85df0faa 0x200c3fe81650ba2 0x360a6c6cd871b22)))) (q (q (q (w 0x36543ee4d979b22 0x195c1bc4d998f22 0xc6c27181590caf 0x164c307893b0d7a) (w 0x2adc3f8816d02ce 0x3664404869b1b1a 0xa1c2cc87b29b1b 0x1fc418d815906f2)) (q (w 0xb5406c8d87156e 0x365c3ea816b02d2 0x1f541f587910fba 0x361e6c687f51b2e) (w 0x138c307831b0d85 0x36362b0866106f2 0x365e143846102b6 0x1f546c480d90b31))) (q (q (w 0x1f746cb87b31b02 0x1a6c37388030f22 0xbdc55b87f11b0e 0x1b9c4018d810faa) (w 0x16045e74ab79b0e 0x36266cc8808979f 0x1d5c2404ab7956e 0x190c0e188f29b33)) (q (w 0x59468582bd0446 0x1adc17b81950ffa 0x16040ca85a51462 0x177c3ea87f90fea) (w 0x1b9c40185e50bb2 0x361c55b85d11b12 0x18bc28d86e282cb 0x2d5468a87d48feb)))))))) (q (q (q (q (q (q (q (w 0x1ff417d8c8c8ffb 0x1b9433984c28ffb 0x19ba5aac3ad156f 0x32360b6816b08ee) (w 0x361e34785230d99 0x12826c4c4f3120d 0x1fa423a84ad166e 0xb540b68c8d0cde)) (q (w 0x1e443ee816b02d2 0x1fa617b8598895b 0x360423087d50f66 0x5a40b582d501b2) (w 0x1e443ee87fd1006 0x157c28d8be0966f 0x1544256868d166e 0x330c1a28d951012))) (q (q (w 0x1e443ee87fd02ca 0x42417b8d7682cb 0x54c0ad87b300fe 0x5ac16a80d902ca) (w 0x1f743fe880302d2 0x1ff46c141658f22 0x1f5417b8d8a895b 0x5ac0b482d5095a)) (q (w 0x5943f887910fba 0x16e43178b5482cb 0x5b40b485d90b6e 0x5b62a587fd1006) (w 0x5b43fc854b1859 0x330c1a281650fda 0x5ac0b482d501b2 0x1e443ee8d951012)))) (q (q (q (w 0x5a62438b0282cb 0x5b6077806d0211 0x12b60e483c30b95 0x168c3c8c42507cd) (w 0x1f5621285a28f67 0x1a223eec2f50d0d 0xcac15847ed85e6 0x1fe63b683b68fe3)) (q (w 0x31ba3fec4f1171d 0x14fc2b9480385ea 0x2c0e041810a9013 0x1f640b3816b0fe1) (w 0x11142bc416582ca 0x10dc33289ce82cf 0xeb41f1416b97a6 0x24b62c0892c8fb3))) (q (q (w 0x43a59bc0e71a11 0x1dfa595cb2b00ee 0xe0c3bc477f8706 0x15fe1c1857e8ef3) (w 0x354a1c1c3830ef9 0x175457f477d8862 0x2d562ea8aec95ff 0x11225c7c5d517a1)) (q (w 0x17fc69144498846 0x323617b8d5497c3 0x24b20b6c2f102d9 0x176c5a6492d8bd6) (w 0x2e0e2e98b82969b 0x2efa43ac69b10e9 0x740b44cc38baa 0x313627e8c4c82d3))))) (q (q (q (q (w 0x1e6a0d3c00f034d 0x177c5ca479b8bfe 0x2d462eb8b50972b 0x30aa5eac22717a9) (w 0xa8c6464c2b84fe 0x69e03881a6991b 0x2fba684c4fd1771 0x10545dd4bef882a)) (q (w 0x2ff627e8bfc9777 0xfea691c17f1291 0x276a6a9c4e509e2 0x19cc25249db8afa) (w 0x129636086c5178e 0xc040598bbd137d 0x76c15a82b10496 0x6c414989d905aa))) (q (q (w 0x8a415849bf82ca 0x6c414989bf03b6 0x26fc01282b4937f 0x26fe16380050526) (w 0x59430086150e95 0x36063bc866e9aef 0x328a6c1c1870569 0x1ba44dd4ca382ca)) (q (w 0x36560d882d49b17 0x16da6cdc2ef0d0d 0x22dc5ee49d793ae 0x367634d867c97bb) (w 0x215c6cfcb1311b1 0x7141004da1907e 0x1e2c2954da380da 0x184c2c84da58eaa)))) (q (q (q (w 0x36a624484c29b4f 0xb526d5c11f02a1 0x12526d6c0db0536 0x25b250ac4fd142a) (w 0x89c0c54daf85ee 0x36ce398818a9b63 0x17326dac0e70219 0x190c3724db78c86)) (q (w 0x18444e58ac89b73 0x3a407187ae9397 0x2a6e3048a9a9b77 0x59c2b94dbd8b9e) (w 0x36fe37389ba82cf 0x370612482530cbd 0x1e6a659c6651965 0x370e32c865f0456))) (q (q (w 0x1aba60dc29f1835 0x11c0704dc58662 0x13026e3c2d305a2 0x13026e4c05900ba) (w 0x310a6e5c04f00a6 0x74008853901ee 0x106c30a89508023 0x37360b285950b26)) (q (w 0x1b3254fc3bf153d 0x1b3a6e7c6950a4e 0x1dd41db4dd191f2 0x149c29489509ba7) (w 0x1ba45d74dd582ca 0x157c20a855a9baf 0x18ee0b2863a9bb3 0x29a25a0c1651681)))))) (q (q (q (q (q (w 0x59437b4a6982ca 0x360b2800c8def 0x1c2237dc1650df5 0x59437f470982ca) (w 0x1c160b287048dff 0x1d423a7c1650e9d 0x5943a5475182ca 0x1c0e0b287028e97)) (q (w 0x83a3a3c1650e8d 0x5944de420f82ca 0x25460b28950937b 0x2f325ffc16517fd) (w 0x5945d64bcd82ca 0x33c60b28cf0975b 0x1bf21a8c16506a1 0x5946a846fd82ca))) (q (q (w 0x5960b28d6a9aa3 0x12ca6b5c32d1349 0x1d0c0dd4ddb81b2 0xbc442b4ddd8e0a) (w 0x2f3e2f48bce9bbf 0x25426f0c7050e9d 0xbd4558427d84fa 0x71c2f585c89bc7)) (q (w 0x6a455c4de58b02 0x37a637b870c9bcf 0x37ae0c487050e6d 0x37b63a5873f0371) (w 0x35ca6f7c5290da5 0x26f633789bd0996 0x7c00a801b0f5d 0x1c241fd4d739156)))) (q (q (q (w 0xde41a38bfe9be3 0x5646104df386e6 0xb5433585b69843 0x122c07c84bc9beb) (w 0x37e60bf82b49bef 0x25426fdc42307bd 0x1ac434986910c3a 0x17c42e44dfd8d5e)) (q (w 0x5c450d4dff8cf2 0x2baa700c5cd1437 0x137408f4aeb85da 0x372c085411f818a) (w 0xac6f54e0381e2 0x19626f5c2b10566 0x381631b86cd0872 0xd024a2c6fb1289))) (q (q (w 0x1d6a703c2110436 0xf242e5475b841e 0x14743bd4e098392 0x6fc4f54e0b8a42) (w 0x29624f5c2e712ba 0x2b8a706c50101a6 0xd643724e0f85da 0x384e0e385ce9c23)) (q (w 0x3856303860d0d7d 0x182c30385e91a79 0xb4c06c81089c2f 0x128a70cc0610526) (w 0x327415f8ccf0cf6 0x182c304893e999f 0x1dec3b783b6927f 0x38760d889d89c37))))) (q (q (q (q (w 0x34f270fc0dd1be1 0x31d269ec60b0c0e 0xb844294e218c62 0x105c5d584629c47) (w 0x197c6e785230a52 0x17f43188af7126a 0x30242dd4bab90e2 0x389630c89509813)) (q (w 0x77a713c5f30d15 0x14344464e298362 0x38b62fb8d3c9c57 0x2232717c8e1111a) (w 0x5fc0f04e3189e6 0x374e3848dd29c67 0x28e617483ad1471 0x5dc2d24e358b9e))) (q (q (w 0x181c30686bc9c6f 0x169469485a29c73 0x182c30382171a53 0x38f6066888c9c77) (w 0x36aa71fc0db0965 0x390600b805b00ae 0x5c02c80551b55 0x391602c81d09c87)) (q (w 0xa3255ac0591569 0x391e10e82170be2 0x39261f28471051d 0x2772725c0f30221) (w 0xa3202bc05b00ae 0x393e10e8e4d842e 0x394614f82ed194d 0xdda729c9450969)))) (q (q (q (w 0x257c3724e55869a 0x22dc49e85a49caf 0x182c3038221043a 0x182c3048b34927b) (w 0x39660ac8376966b 0xb1441d4e5b869a 0xdc418d82c49cbb 0x183437283451cbf)) (q (w 0x78c0f2826f0c12 0xa4415e4e619c9e 0x234c68c89ad0636 0x6a40f281e31cc2) (w 0x29fa730ce4f04de 0x39842e44e6385ee 0xdc2730c60b0c12 0x399e1378e658656))) (q (q (w 0xd141a686e511a5 0x20ea734c6090c1a 0x391c7348e611cce 0x39ae195883a9cc3) (w 0x2cd2736c97d0979 0x393c73088531c8e 0x1cf411687469cc3 0x198c34a81bb1b9a)) (q (w 0x250402386370c72 0x23ec68c8bcb0da6 0x21c42fe834d146a 0x146c0eb85ad04de) (w 0x17ac45b85d11cc2 0x18247094e6f9c9e 0x39bc4694e138c16 0x182410b85cd1b7a))))))) (q (q (q (q (q (q (w 0x214c30582211002 0x171a737ce4f1c26 0x182c3048e6f03d2 0x3640874e6f9c9e) (w 0x79c44e851b11fe 0x39841df81a903ca 0x39bc7238b3510a6 0x182472385c91c9e)) (q (w 0x3ac4884e478c16 0x2542737c0831cc3 0x105c1188c53189e 0x2fcc33386630d2a) (w 0x18c447a8af70cbe 0x9bc43885fd0bb2 0x34641a68e471182 0x12bc5d54e7184de))) (q (q (w 0x23d436986630b6a 0x230413785d90c62 0x3ac1734e739c8e 0x2eaa73bc2f11ceb) (w 0x391c46085d904de 0x341618d8d049757 0x1e0429585551bf9 0x12cc33783af099e)) (q (w 0x6dc37f847f096a 0x1d2c2be887105aa 0x17f43a3878b041e 0x3741678cf0841f) (w 0xd1c0c28187041e 0xdc41bc82b10566 0x313c13788710bfa 0x83e72388c10526)))) (q (q (q (w 0xac414882931c45 0xd142d2817703da 0x182c303832b06e2 0x2db446941ed84de) (w 0x39dc4298781869a 0x2db61a286090c1a 0x182430685370dc9 0xcac5b683709bfb)) (q (w 0x39dc4294b6d84de 0x39e61a2834d1c47 0x388a73dc53f0dc9 0xd1473c832b041e) (w 0x22dc5b6889d1cce 0x64c3af41ed83da 0x3a45b6c0e3041f 0x1f3403e87e90402))) (q (q (w 0x9bc17b837902b6 0x1834372853f1156 0x336c0f6883b0c12 0xa7c1704cdb84de) (w 0x33cc68c885305d6 0x20ec1378cdb11a6 0x12bc16b4cdb83da 0x5dc17b820099e7)) (q (w 0x157c4554e239076 0x234c372851b0a7e 0x18341a2834d06d2 0xbdc0844e678c12) (w 0xb4c0a980d91cf3 0x3414148826f06ee 0x336c18d8c1b10a6 0x12c273ec1ed1076))))) (q (q (q (q (w 0x1ddc28d83ad08fa 0x115c62986e507c2 0xd34733874f11a6 0x8c473e8345068e) (w 0x16542c9838d0836 0x17f4304860d1c46 0xa44627857d10e2 0xc6c60d88531a0a)) (q (w 0x230449e85d519b6 0x22740f6883b1c8e 0x2b4c038875e87c3 0x341415183e103ea) (w 0x7b441d8cdb0636 0x18341a2878087c3 0x8c42c947818c12 0x54c73c4cdb845a))) (q (q (w 0x1e041bb883b01da 0x83c1004d0584de 0x3e4175829f12a6 0x214c175829f05ca) (w 0xf840f6883b1a0a 0x254e14f8d7e841f 0x397a682c07d0f99 0x7bc4a988530f02)) (q (w 0x20ec1f0820f03ea 0x22da0f6c26f03da 0x2820f7c5d51a7a 0x2542050c6090c1a) (w 0x3f417341f584ae 0xf862e98e20841f 0x1f44a9c15d0225 0x87410b828f1a7b)))) (q (q (q (w 0x7b4710c8cb05fa 0x388e07582e483db 0x397e03b81930401 0x399e2eb81b113cd) (w 0x39e614a82971681 0x2ece0d88bb31359 0x1dd273ec4831905 0x14e46fb4e7f8e12)) (q (w 0x100c2d283aa9d03 0x22da1d5c60b0c0e 0x37a4032440382fe 0xecc06e8aac9bd3) (w 0x85c0f6828c955b 0x75c14641ed843a 0x3a1610e82171d07 0x183436e81470b31))) (q (q (w 0x85c14781f70c12 0x3a1441081ed043a 0x3a1e304860d0dbe 0x44a744c26f06ed) (w 0x28a42ad4e8b82a6 0xc6c3618a2989c6 0xd142fc86f506f2 0x7e40fb8e8b1d12)) (q (w 0x85c2a88e87051a 0x181c10e86090c1a 0x1d2a0fcc1ed04de 0x13ac3554e878e6a) (w 0x1d541c98e8d8d22 0x314c23187850ec6 0x1644330802f0826 0x9bc43885fd0b26)))))) (q (q (q (q (q (w 0x184472388c10afa 0x26c2e885f7116e 0xd1473d4393919e 0xa3c1c9828c8ec7) (w 0x7b410e82170dd2 0x34321c9c1f91156 0x39723c2c609068a 0x9bc1b8831b065a)) (q (w 0x393c0fb81f10f0a 0x7e4455839303da 0x314e18d86be83e3 0x9bc303860d06e2) (w 0x7e445583930f0a 0x393a0f8c1f1119e 0x214a0fcc1ed0bf2 0x83e1a2834d041e))) (q (q (w 0x4421c9c0ed0981 0x39c44654d0d82a6 0x7c44698e7183f2 0x3a4628d8a349d1f) (w 0x183418d832d15a9 0xa7c7354ad58c0e 0x7dc10783711afe 0x234c0f6826f1c9e)) (q (w 0x35fe747885303e2 0x2512735cb4103b5 0xd146304e8f819a 0x26c0fb8e731756) (w 0x87410b828f051a 0x234c0fc88cb03da 0x26e6bf889d03e2 0x234c04d8e7110a5)))) (q (q (q (w 0x33cc51a409b83e2 0x7b60d8834d1766 0x79e02881e703a5 0x181c0f481e30b49) (w 0x39220f8c09b0c16 0x6a410b8aff075a 0x26c0f4821d03ce 0x7c445b8e471182)) (q (w 0x1d443d041f79c9e 0x14b4255866e83f3 0xdd43c5830b060e 0x131c18d875512a2) (w 0x18342b0855f1296 0x10fc13788710bfa 0xf9422b8aed0c6a 0x233c2c886130c2a))) (q (q (w 0x79c1f1838d172a 0x22ac57f83ad043a 0x6a40f481ef03ee 0x7c445b857d0136) (w 0x7de72388c11c9e 0x343402c80eb03a9 0x87472381e703ee 0x2ae404d8e4f03ca)) (q (w 0x7a40f881ef116e 0x230404d81a91c9e 0x78c2d541ef9c8e 0xe841d541f783d2) (w 0x20820fbc1e303ee 0x7c645b8e8503e2 0xa3423881e907c9 0x8740f38217051e))))) (q (q (q (q (w 0x391c4608aff075a 0x7da1bac09b0352 0xa340f7809b0c0e 0xa320f7c21d042e) (w 0x26c10e821703d2 0xdd445541e983de 0x18d44a841ef83e2 0x9bc745837883e3)) (q (w 0x794723821d03ce 0x279c410832b0136 0x175404d81a904de 0x391c46081e9116e) (w 0x26c0f281e31cba 0x78e0ac83788137 0x7bc137809b0636 0x388410e8217051a))) (q (q (w 0x74204dc21d1c9a 0xd020f2c5c9127e 0x3854110821705f6 0x5fc65d41e7919e) (w 0x87430481e483d3 0x18440f441e58c16 0x208441d8e3b116e 0x79446081ef85f6)) (q (w 0x79617a81e705fa 0x1a2a0f3c68f0d59 0xd3436941e583ca 0xa0c73388b683ef) (w 0x214c4108e3b1076 0x1a2417a82fd05f6 0x1bb445584d71182 0xdd6305860903ca)))) (q (q (q (w 0x230434482fd03dd 0x233c305860909ae 0x29b442941ef86ea 0x182c3048b350b92) (w 0x1bac5cd88d28757 0x22ac521883b065a 0x7941ba88cf03de 0x22dc4fd8e3a83cb)) (q (w 0x22320f2ca4303ca 0x17455941ef92b2 0xdd673684bd0982 0x44a255c5230ab1) (w 0x54c0ad87cd00fa 0x1b4c0d4820e8a5b 0x17e4410420f95da 0xe342c847a183ca))) (q (q (w 0x138c71885d1094e 0x56c63887cc927f 0x24fc2ad49fb82a6 0x395a49fc6110afa) (w 0x27ec49f8a6d8a36 0x182430686e7119e 0x17cc45b87a10506 0x79434385ed1182)) (q (w 0x2ae6291855a927f 0x3ac1738e4303a5 0x2bcc1a2834d10a6 0x2ae427186c30636) (w 0x234c378854f13f6 0x183444e8687127e 0x10342048221043a 0x15443d081d70c0e)))))))))) (q (q (q (q (q (w 0x22da4fdc1e50bda 0x24fc4698631041e 0x17442f985ed1182 0x36aa107c9fb03ca) (w 0x4341b2815d0132 0x2e4c25e848b1566 0x24fc107851b01da 0x88410e880113f6)) (q (w 0x1e840eb840d0812 0x1282107c1e50bda 0xd96162867b0d72 0x254249fc3451ce9) (w 0x22aa4fdc6150c26 0x792559c20f18e6 0xf844604af38bda 0x22dc3d0828315e6))) (q (q (w 0x83c4558c6f119e 0x327a107cab311a6 0x17cc10747a182be 0xe34566420f83ca) (w 0xa0c56a83709567 0xbec410883b15ab 0x234c36f834505fa 0x83c34086090c1a)) (q (w 0xd3456a4af383ca 0xbec42988211076 0x1a0457982f505fa 0x20820f2c1e5041e) (w 0xa54158420f927a 0x2bce14c82d095ab 0x2e560bd827903c1 0x2eae0d983b315fd)))) (q (q (q (w 0x76a630c34917e5 0x32cc2584c718b1e 0x6bc37f4cb3886e 0xa0c3304cf38e96) (w 0x35fe1b08e7a9a1b 0x1aaa70ac1b11181 0x1ab2710c691098e 0x2542718c693064a)) (q (w 0x17c459a4e3b89ee 0x23041d68e129c87 0x1e1637487849c27 0x1b1271cc50d1c71) (w 0xacc723c4e30636 0x1ba40504e49892e 0x393611489508143 0x35fe304860d1afd))) (q (q (w 0x393e198827f06e1 0x27f272bc22b0cb1 0x27f646986090c1a 0x16a272ec27712a1) (w 0x1582738c60b0c0e 0x1cf2739c45d09f2 0x10543304e7b8e8e 0x3a4e1a283729d0b)) (q (w 0x185c35584150cb1 0x3a5e30886589d2b 0x1d3a73dce7b0375 0x43274cc34f0692) (w 0x3ac0af8e9b85da 0x3a7e55e88f49d3b 0x4ac36189071c55 0xddc1b8831b024e))))) (q (q (q (w 0x2442715c6070c1a 0x2c82750c07d05ee 0x3a4169875f0522 0xbdc75080d901c6) (w 0xa0c14388210f9a 0x214c1a688cf1c56 0x5541b94e2b9d3a 0x15c47480989d43)) (q (w 0x57c29c89dd0982 0x227410e840901da 0x38ae3638e9d1c56 0x3a8e07582ed11b9) (w 0x1aaa752cb8f1a2d 0xc846ea86171d0a 0x281443885fd06e2 0x3a1634786cf0c72))) (q (q (w 0x3a143288c810d55 0x1b3c35286c70dde 0x320628d81e50d1e 0x320250ac4771429) (w 0x214c1a689b702be 0x262640ce2b1d3a 0x8743f4810900da 0x8744ee82f70812)) (q (w 0x42c0398c429d0b 0x15c5d980991182 0x3a142608821075a 0x2004076815f13ba) (w 0x146c3638409043a 0x38ac74e8853136e 0x2bcc81113a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,441397847553171511),(5,17114521813),(6,1805979735667294212),(8,127008694263955),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,62871669684270893737582734),(38,125908847091925),(43,1058469619637936232),(66,67),(77,1925297),(78,1013431976714305617),(80,1148557008972816599),(82,7047444454062500708488),(94,68727664844853),(97,14295908557),(107,5598172856964450364400384191070212),(138,4161142801),(143,14161494171),(152,507921),(153,810740302977540228),(157,69827176546359),(162,68723637919776),(164,83016819294246),(171,436900847076114449),(178,1182075622925584638699248678375628351238979588),(179,1153045214430617760),(180,959367887847751827),(181,4685909891720273322016),(182,100616656650375),(196,10773348923201055662084),(197,10773348927599370608644),(207,810742502202318980),(208,1026924631305814181),(209,1026915284316102788),(210,1026919682362613892),(211,8523422683936004055175),(220,10846928735012546469894),(221,10847144907794660253702),(222,10847144912193109417990),(232,819750800968704134),(233,1035923583082487942),(234,1035927981531652230),(241,6510051376),(242,2040043),(243,69827377856572),(244,486445391383273513),(246,4685941425714160394281),(247,129207381975124),(248,2251609940426824538008949281472556),(250,2251609936497372893390938420232236),(251,69826371108919),(252,1652879341253935148),(263,1058473467928412200),(294,3837386693622704234528),(296,30239925592079),(308,67102983767830900373586054),(310,16040902799),(318,2150158270771006118241827769663505),(334,14905230450026009223186),(341,100067639189659),(367,105014636109975),(391,138551150084251),(393,67623992123440),(394,1135030266031153362),(395,34087612186641),(424,2576128490155799620174094440783916),(428,9408893424920318804130),(434,77682818922109109355831460),(442,569519521387192253015926259862),(445,80273342496835),(449,216060880781411),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,14899929286),(458,1459221259950268420),(461,112713230590085),(469,8671014676761974661173),(472,3837386691974577709063),(474,1468220762757849094),(475,1468229558850871302),(480,122060489285782),(485,1035945575865442438),(496,572025879065829424),(501,125906699329705),(504,9445881514501254799550),(507,1116992775226917014),(509,15053020595190753755202),(511,923326993851793540),(513,1058471260314738725),(514,932334193106534532),(517,986377388634980484),(519,119860593524899),(548,1153060607123661005),(576,14757800630218742456338),(582,114362498449541),(583,981902380739747986),(589,140754200355045),(594,77380587539282839456940213),(597,572010485164728400),(598,1044962122310951047),(619,9187550532977523703905),(620,1013431972687224913),(621,563003285440184388),(623,14429716616),(624,15369674899),(649,1008927827197329615),(650,138553499295956),(652,959375034069352613),(662,1058447078844014625),(686,101165808402577),(690,1157548814259126422),(703,213861857525859),(705,15436906723),(708,4501496501875354517541),(716,101166412382353),(717,140204444549345),(718,77380587629359780612243669),(720,69823915709452973465993350),(736,9408961004756541432034),(737,136901949841586),(784,13429788191944442740780),(788,1026921882258391190),(789,130307430383788),(790,138554371571884),(797,314470321470415540720478142508),(799,13503584176538181550126),(804,139654017630414),(805,131407076245678),(806,139654017433774),(811,490945691871838240),(814,14698602646),(844,14352134411077055889466),(851,37782953708079925550268453),(891,1751936540138848260),(892,53332018872340),(893,1769950938648330244),(894,230282539526695494737429979142),(895,1787965337157812228),(896,17181909221),(897,1751958533056086060),(898,1823994134176776196),(899,3318039),(900,1842008532686258180),(901,945855437886111891),(903,3318025),(904,3350793),(905,87970997739653),(906,69825498636355),(907,3350797),(910,1148545463832297679),(911,70126220762173494038659208),(912,3350805),(914,824256599484973119),(916,572023680042401840),(917,3350807),(919,3350811),(921,3219749),(922,3252517),(924,3350821),(925,3186983),(927,3252519),(928,3285287),(930,3350823),(931,1769972931565568044),(932,14646976032994075500562),(933,1783483730447679532),(934,14757656497436332810258),(935,1819512527466643500),(936,1842030525603495980),(937,14352044320389790793794),(938,14499618272979467206722),(939,14794766178158820032578),(940,3187007),(941,38085074311363111413989420),(942,3350847),(943,129202415255684),(945,1148555359906701375),(946,3252549),(947,3318085),(949,3187015),(951,3252551),(952,3285319),(953,3318087),(955,14942340130748496445506),(956,224307217989731),(957,14610298737421724516418),(958,16913375373),(959,222108194734179),(960,129207045185591),(962,1148557008972816447),(963,15053110685878018850874),(964,3187039),(967,3318111),(968,1067480668794552456),(969,14499708363666732302394),(970,14905536733288342437946),(971,80273342496875),(972,756685010740740136),(973,307042076661112988414421516332),(975,1026900988382969956),(976,15101255864),(977,954843394345042004),(978,1134987379439861884),(979,1143994578694602878),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,1008886589873487968),(984,810728206269186100),(985,8560320698774472654984),(986,70730683699002957085638806),(990,140204713124024),(991,3984965149811403989012),(1002,8560320698774741164228),(1004,127556503273543),(1006,17181909175),(1008,6510067729),(1009,69219341984054532276715580),(1011,8449568160242750955580),(1012,99517144940689),(1014,136904768413865),(1016,3557179428),(1018,1153061705090981983),(1020,1765467134257324038),(1022,53332018831392),(1025,139104932864183),(1028,1153061707440685216),(1033,3837377668281373466665),(1046,1139534415078375558),(1057,70126147096801536703266948),(1058,8412544059460740776073),(1070,1117012568181407864),(1072,16711983287),(1074,3557163040),(1076,1116993323036344440),(1078,9445872513899271258316),(1081,1153060608130425045),(1082,140204578373813),(1084,1116972980930379896),(1086,32989040254996),(1088,1031425481885687955),(1133,1035927977974374454),(1134,855785096552554646),(1135,69827377741886),(1136,51682885672982),(1137,563009333223923780),(1138,69825297276990),(1139,8523332619641111781512),(1140,10738647185),(1141,140202162667727),(1142,3837386676579804168214),(1143,1416241616446957777358985134688689933623803908),(1144,131401304367238),(1145,1071984270166614182),(1146,69827176489022),(1147,1153061708313116883),(1148,67624126308374),(1149,69825297047574),(1150,1013432525396541492),(1151,423386197419933718),(1152,1153060608667254997),(1153,34088551882774),(1154,1153061709319864540),(1155,50583374045204),(1156,14899929298),(1157,116558367064148),(1158,123709488226454),(1159,14295908485),(1160,123707407384712),(1161,495453140528439366),(1162,83017289097266),(1163,311992929939422362203222278210),(1164,1148557008301686972),(1165,101716973256744),(1166,15100723336),(1167,9408979012007419617453),(1168,6641503475754548756532),(1169,544996034964226096),(1170,1148519072331514006),(1171,1148519072331612310),(1172,1062975421309026473),(1173,8560329705973257527465),(1174,1040457422433869993),(1175,1044962122311327910),(1176,127008023134358),(1177,67623992123424),(1178,572017632124526614),(1179,139102516822221),(1180,101712879058984),(1181,1153061709319864508),(1182,1058473467928977508),(1183,101167352037439),(1184,69827176415287),(1185,8412724170455587283040),(1186,2435213424755130548228),(1187,14765695181),(1188,30240126828564),(1189,626473224678572532830096982048),(1190,140202162569366),(1191,16711614633),(1192,262470492037476332793191841836),(1193,12349218952),(1194,103366442524819),(1195,968383332164452484),(1196,14765711573),(1197,7010591510957722353799),(1198,631420148985217471730276384918),(1199,12818186272),(1200,17114521810),(1201,963872030854643752),(1202,101708449873960),(1203,127557107761288),(1204,1053947328648847525),(1205,101712006660136),(1206,101166412464278),(1207,118210789007510),(1208,1044936279962443912),(1209,1153060605445120093),(1210,47834460618772),(1211,1053968221987332231),(1212,123709488152726),(1213,69825498669118),(1214,950360688727212182),(1215,1139534415481462938),(1216,46733808001044),(1217,140754602959056),(1218,68727664713788),(1219,14294868037),(1220,572010484828921878),(1221,10134519894),(1222,118209849516195),(1223,1143997327339405366),(1224,454896551270359060),(1225,68726255484988),(1226,69827377766453),(1227,4026867744),(1228,4161085472),(1229,69822679687200),(1230,1135012121807331506),(1231,68723033841696),(1232,101167351988359),(1233,68727664713781),(1234,69827377725500),(1235,1121512867863625780),(1236,136901613240372),(1237,1121512867863625782),(1238,69822679760934),(1239,454896551270432809),(1240,10067443745),(1241,32989040255012),(1242,9482765988851544113330),(1243,69827377741879),(1244,1044961022799683748),(1245,1153061709319880926),(1246,772470550095933517331647990608296416822087462681416089604),(1247,2150192940648704088677855290228745),(1248,76170960756909156876255428),(1249,9335106447525834768546),(1250,3837233538248413872133),(1251,75264266387694584629477544),(1252,262473514794756239832709087236),(1253,563007134804443172),(1254,101167352160420),(1255,572010484829143110),(1256,9335097462319832735940),(1257,1139534964968611987),(1258,101167217918013),(1259,4058752127206357917734),(1260,34088551882790),(1261,3837386693623106936873),(1263,3984965149814021595204),(1264,8633904989444968300694),(1265,1126024165750956215),(1266,71335183677961888196108370),(1267,3837377660034230853670),(1268,454892702644117542),(1269,5172593862300327173842513933123734),(1270,1044962122512498852),(1271,69827377856604),(1272,69822679785510),(1273,626461136084909589234153734276),(1274,50583239802933),(1275,53332018872373),(1276,1026920778988101686),(1277,269902968825080357342314709038),(1278,140753260437630),(1279,1148555905367113890),(1280,68723033899040),(1281,57177356419080),(1282,8389607469),(1283,68727664451629),(1284,4686036011750017957937),(1285,8523224525002509721750),(1286,53332622442513),(1287,68727664844892),(1288,7933045790088750907454),(1289,14430150852),(1290,563017029469773901),(1291,46734747664437),(1292,846777897297813668),(1293,8634116660276118233255),(1294,136901480063140),(1295,1044961022798503973),(1296,67623992074260),(1297,4612172464368527114300),(1298,68725651431484),(1299,563000536661000252),(1300,77078245444447684763852832),(1301,53332018757652),(1302,55528894308390),(1303,101167217918125),(1304,9335097462319832473764),(1305,69825297104947),(1306,572008833883758630),(1307,53332622876704),(1308,60151070112832410555760727),(1309,1148555359906676919),(1310,1148555359906652350),(1311,572025878663061559),(1312,1126024166354862227),(1313,16712007861),(1314,108308070047826),(1315,486445941139071012),(1316,499952891126595616),(1317,1153061709319880894),(1318,105007051751446),(1319,30240126844950),(1320,14295908445),(1321,8560320698775009263749),(1322,68727664902197),(1323,68725651243059),(1324,563000534983155732),(1325,125908847075461),(1326,9371909852130196578344),(1327,140203706269883),(1328,53332153114644),(1329,53332153114677),(1330,101167351988360),(1331,16712007863),(1332,17282012711237326575327518455906025508),(1333,1134986279256465449),(1334,9408965508346973388832),(1335,101165137272968),(1336,12349259921),(1337,46733271146546),(1338,68725181423666),(1339,122060220833942),(1340,53332488618001),(1341,124258908332187),(1342,113260906021007),(1343,12349415584),(1344,16711491744),(1345,32988100558865),(1346,6510313489),(1347,1013430876867526816),(1348,495453140528291910),(1349,14765695045),(1350,130299510718512),(1351,68725315903508),(1352,9445872477612233072813),(1353,69827176489054),(1354,68725181661204),(1355,1044962122512515238),(1356,1121523316177813670),(1357,9408915964908889538722),(1358,136901815623861),(1359,127008694296791),(1360,118210789040275),(1361,1153061709118447806),(1362,16711983288),(1363,896317493198864519),(1364,101167216959525),(1365,139654017376430),(1366,3837386685925653004295),(1367,8781695141208258961583),(1368,16711999672),(1369,14294949957),(1370,101166278246535),(1371,77077802650529023699435670),(1372,572010485164728352),(1373,828761849185173637),(1374,554003234286264390),(1375,1153045214430601376),(1376,1153060607928934560),(1377,1153060609605869629),(1378,1153045214095081632),(1379,12349341829),(1380,68727664844860),(1381,1040455769877504071),(1382,14295793757),(1383,136904701681848),(1384,1040432681274720431),(1385,846777897163235461),(1386,32989308690468),(1387,1035944471051493460),(1388,1044962122310688903),(1389,1022420481855627428),(1390,124806919266468),(1391,1148541614467629206),(1392,138551150108844),(1393,1031425481885761669),(1394,1153061709117513791),(1395,1076461478293684399),(1396,5192928284428055190603983178080418),(1397,100617462079638),(1398,495453140528439334),(1399,1044962121102721159),(1400,1148541614467727510),(1401,34088820334630),(1402,828762946816958503),(1403,572016533284118576),(1404,1148555358832025663),(1405,1157548814124908680),(1406,631420148985217473379543826582),(1407,544992186539229222),(1408,1071978770998018193),(1409,11342708886),(1410,139103322153170),(1411,1153045214430232671),(1412,68725181661237),(1413,117112082342021),(1414,12349530272),(1415,138550679412790),(1416,138553900974141),(1417,17114259637),(1418,1130533264211607716),(1419,77380661348778229326250146),(1420,16711606441),(1421,69825901404198),(1422,1035926878865449012),(1423,4161011729),(1424,828761849185247365),(1425,1026919679208005684),(1426,1144039658134380649),(1427,1026920778719633462),(1428,1135032458745421929),(1429,63777626210742465494958226),(1430,8117526767465600696452),(1431,990909026882601092),(1432,824251100920053800),(1433,824257697989820468),(1434,1058473471284535465),(1435,15503909011),(1436,563005482785480745),(1437,69825297080375),(1438,4612172464368527310884),(1439,130307430383781),(1440,2150190453584585897409895756611588),(1441,1153061709319749822),(1442,131398888128560),(1443,131407545172016),(1444,9445872497403912192181),(1445,752191854459879465),(1446,572013784303329321),(1447,15053020599039849799746),(1448,495452590638030889),(1449,7181500464),(1450,544996034964398118),(1451,4026794001),(1452,1071983720075550886),(1453,34088551628819),(1454,136354743525417),(1455,53332421550148),(1456,69825498669088),(1457,572010485097603104),(1458,5963285945831363328468749115490310),(1459,400189345532024710323142247254707551936518),(1460,1153061709319692478),(1461,77380587534761641804365891),(1462,8670784959095850066054),(1463,743169262042349609),(1464,7674777876553801015436),(1465,139102651064525),(1466,140202162667718),(1467,3837386691973973729321),(1468,3837386693623241170985),(1469,936862535100989575),(1470,130307430326444),(1471,1117015317564457080),(1472,572014334193713222),(1473,69825901404230),(1474,69822679752751),(1475,247725470047715335),(1476,1144034165945630846),(1477,121501739794452),(1478,130299510718544),(1479,544992186538844167),(1480,7181500496),(1481,14899929223),(1482,468429889603969032),(1483,138553766772803),(1484,16912310332),(1485,69827377799228),(1486,8389484636),(1487,5839020054),(1488,118211393142934),(1489,8389361723),(1490,69827176046639),(1491,6174711875),(1492,8523702334),(1493,4464575992130506661895),(1494,3099395315889445421062),(1495,1153061709319749815),(1496,58830852235300),(1497,4685941425713019543593),(1498,30239858483222),(1499,68725651120160),(1500,4612154448320146350157),(1501,563007134804615245),(1502,468430992672219143),(1503,486445941273698340),(1504,3837386691975785865248),(1505,105007051849766),(1506,486445941273698372),(1507,9445872497403912167588),(1508,8523702366),(1509,8523595835),(1510,3431436709216217350150),(1511,130857387729111),(1512,468430992873545735),(1513,572024229395554336),(1514,563007134804353069),(1515,1004420926618452022),(1516,108312969494662),(1517,3837107435808439205893),(1518,1026940575633997924),(1519,123314455468331288261861442),(1520,15053034108739421585474),(1521,127008023158934),(1522,12683968544),(1523,968378385771675814),(1524,118207567093831),(1525,743153319124181060),(1526,122060220555414),(1527,468429892288651341),(1528,58830852235332),(1529,69826370846779),(1530,10738647173),(1531,69825901346871),(1532,855784546460942375),(1533,70730204196258027511496836),(1534,68725181653069),(1535,1819512527466668073),(1536,981902380337037398),(1537,1148548762098712766),(1538,50583642480708),(1539,463926292258414633),(1540,67103315764164038528655398),(1541,122060219670551),(1542,1044962121573073032),(1543,1130534363924848806),(1544,8389607521),(1545,122408425186410819356295234),(1546,119688342092277903713206338),(1547,1004420928631717972),(1548,131400163115070),(1549,103366375415977),(1550,5704687666),(1551,563003286044188704),(1552,8389402718),(1553,103366442524835),(1554,138001058799780),(1555,70126220933327874010955926),(1556,127557107327109),(1557,8388976672),(1558,127008492937366),(1559,14430126287),(1560,1044949476047986823),(1561,70126220951332925597876358),(1562,127557309087877),(1563,8560316187478465282246),(1564,3837386668332997222436),(1565,15101001878),(1566,131407076245695),(1567,9445881522747927675086),(1568,122060220588167),(1569,8523395679379461947524),(1570,69827377872990),(1571,139654017458350),(1572,1013430876397756576),(1573,1468220762757849127),(1574,68726255427661),(1575,56628540227631),(1576,463901001544548359),(1577,1153060609606910013),(1578,34088887255057),(1579,130300517253180),(1580,140202431144134),(1581,1076417492459208742),(1582,5172564151737207253092909745405990),(1583,6510329941),(1584,8523726907),(1585,1153045214564835488),(1586,140752589545632),(1587,572016533284118608),(1588,10738647049),(1589,69827377815646),(1590,77380661420840223558320302),(1591,139104932864184),(1592,32947065962167475334619174),(1593,140204444491960),(1594,563010433540988976),(1595,92369111253032),(1596,101166345355304),(1597,139103322153156),(1598,633901773896644844117984641221),(1599,563007134804508725),(1601,15101255890),(1602,101167352135815),(1603,122060220809399),(1604,1026913082138239016),(1605,101165808361605),(1606,125906229469331),(1607,950348591616041092),(1608,53332488224785),(1609,101165808287879),(1610,12349218951),(1611,69825901346878),(1612,14429511775),(1613,1049447026616762533),(1614,12349341831),(1615,14429913248),(1616,8560320682280388829348),(1617,30225949706249592599789572),(1618,77077212210583682084364422),(1619,8412544059460740776068),(1620,136901480038575),(1621,1121526065091354820),(1622,118211795796118),(1623,127557309087889),(1624,1121527164602982497),(1625,572008835561693263),(1626,4161241129),(1627,5192928278685214803058177340702882),(1628,125908847075538),(1629,59380540940324),(1630,563003285842878496),(1631,69827377872958),(1632,52232909922324),(1633,544994935452770340),(1634,125906363785385),(1635,1013431976714305681),(1636,68726255165481),(1637,101166412464261),(1638,68723033915428),(1639,959370087072440480),(1640,136904701313193),(1641,8523224517305122979973),(1642,60480119504937),(1643,140752589668572),(1644,549493036112338997),(1645,468429893160902701),(1646,68726725247029),(1647,1228945),(1648,69825498636373),(1649,53330340872209),(1650,77380661294717441678770326),(1651,1148557009039925461),(1652,108314244595845),(1653,14765695109),(1654,6510067772),(1655,981901280825409620),(1656,17614360195764021198591594200123359236),(1657,17613609726801645310645872814238875652),(1658,9150404814659441131656),(1659,1148519072331612326),(1660,1031441423663079484),(1661,12349415574),(1662,1013431976714698897),(1663,123709958094993),(1664,139654017433777),(1665,8389402686),(1666,129203958784016),(1667,15369674962),(1668,563007134804648013),(1669,8449455565305607004329),(1670,59380607877161),(1671,959366236768223379),(1672,1148557009912316094),(1673,5704704053),(1674,2039977),(1675,47834460635158),(1676,69823015346224),(1677,17181712591),(1678,128106460807318),(1679,75264266387692935362035880),(1680,17181909223),(1681,454893802491289620),(1682,15101001911),(1683,1062977070777794597),(1684,71335183677961894102401192),(1685,6509994032),(1686,16711999669),(1687,69822679785494),(1688,9445881521098660233422),(1689,69827176489015),(1690,69827377815607),(1691,1044962121103302792),(1692,69827377815614),(1693,77380661420840224833650848),(1694,12349415569),(1695,572013784035156023),(1696,69218862368687170989236274),(1697,9482765981703577469109),(1698,3557179412),(1699,3691421716),(1700,1040457421293019305),(1701,1044962122512277639),(1702,10738647175),(1703,123707407540374),(1704,15089819494550180372486),(1705,123314344747336099095494722),(1706,1031425481885761705),(1707,15369732309),(1708,14765695123),(1709,4026925073),(1710,127557309071529),(1711,123709958095056),(1712,563003285440069692),(1713,1053966022494265479),(1714,633901773896631326170330546338),(1715,563017029805056045),(1716,122060220711095),(1717,69827377725493),(1718,563000534513369133),(1719,391858251249369095),(1720,1468229559052197894),(1721,1008926177124515936),(1722,109407715909654),(1723,14610321265866765189166),(1724,118211594469559),(1725,121504558719036),(1726,1148541614467629239),(1727,140203504967863),(1728,15053092659383337893938),(1729,454892702778163205),(1730,116010826244260),(1731,572025879535558743),(1732,563003285574426644),(1733,1148557009174143198),(1734,76473781931089843005554720),(1735,9335097462319832539309),(1736,17181909173),(1737,15369691349),(1738,463901001544704022),(1739,1139548151658323985),(1740,2150158273189152981948456065581074),(1741,140754199961781),(1742,1148557008368713906),(1743,1135007723559043196),(1744,1134976383651856436),(1745,8560118013149324804231),(1746,311992929976338370547801489474),(1747,468429893161033796),(1748,999919528229519510),(1749,67103426624814250410000526),(1750,47832447107091),(1751,99517145022614),(1752,10773348927599706152964),(1753,14315123789751604518916),(1754,118209849327763),(1755,9408884439712303276198),(1756,9408965504507206680751),(1757,123155436830816),(1758,631419243840446821342454792354),(1759,1148557009912447198),(1760,57179973738535),(1761,2515291169097210980392989583048770),(1762,68727664771117),(1763,10256777048639016419346),(1764,122060220457095),(1765,122060220211335),(1766,17614380564842425028692158333682303012),(1767,69826371084375),(1768,572017629976780822),(1769,30830486412040401280090116),(1770,2576128491667288936085707345477676),(1771,1148557008301703351),(1772,53332622811168),(1773,83019436843090),(1774,252559716987521837668862312452),(1775,1135008822265348150),(1776,262463237744553761983627837444),(1777,16711999671),(1778,1071983720276615337),(1779,752170963739402341),(1780,2435051291319650533380),(1781,2028404386586195586886435954900998),(1782,262460819745340580137078677510),(1783,572017631654699070),(1784,262470492037476332790507159556),(1785,14905446626106859135008),(1786,4058752127205888016406),(1787,122060220588179),(1788,454892702778335252),(1789,995408230879887496),(1790,1148547112696996030),(1791,1071983716921057446),(1792,589330189420618157237992784041),(1793,122060220399751),(1794,572024230133956687),(1795,12685050031),(1796,8560329705974398263431),(1797,119687567288493311217205314),(1798,68725181481013),(1799,1031424932129947781),(1800,631424986680973997978596769954),(1801,1058446529088241735),(1802,1058472359960584231),(1803,129208120287445),(1804,6789122429154046156809),(1805,262474119257666047147430658054),(1806,463904850171043881),(1807,17614096576439607659654618920056406020),(1808,68726725271643),(1809,101167352135846),(1810,2535571103424878000936832075251758),(1811,140754200338616),(1812,3837386668332997222408),(1814,129207985938601),(1815,8671001131873198596118),(1816,68726724976693),(1817,3837377660034230853640),(1818,4827785482278566801817606686490711),(1819,1062977070778040357),(1820,1153060608600187093),(1821,20771337609745776058621987510689316908),(1822,1058462464221552659),(1823,423386199232012307),(1824,8191336262859966857351),(1825,129208119910569),(1826,819750800968704151),(1827,1153060608666214461),(1828,633901773379451379886420541460),(1829,968375087236645000),(1830,2150158270771006118243477641109550),(1831,8389115949),(1832,1026921332502495364),(1833,215426352397799705313294729220),(1834,69822679744544),(1835,495453138984509485),(1836,6510067760),(1837,69825498374192),(1838,262470492037476332793191866412),(1839,8560118012049813192837),(1840,123707407655048),(1841,12148088992),(1842,4161183792),(1843,3800484172986658979881),(1844,129207514947639),(1845,144297005627674727207321776929832091926532),(1846,8191322743814277611670),(1847,123707407655081),(1848,129207985799332),(1849,6510190624),(1850,104465954168998),(1851,104465886945446),(1852,2150190453584401461496005454520324),(1853,262474118076930293647676858374),(1854,15101255893),(1855,1472713363241877508),(1856,123709488029843),(1857,97318457409577),(1858,628944572540049662489136464022),(1859,1319612968828518444),(1860,11878776864),(1861,12349145121),(1862,68726725238869),(1863,210469755947025351500909035524),(1864,1004372540053184550),(1865,12818284576),(1866,563017031013433421),(1867,563010433540989008),(1868,1819524075560099884),(1869,100617461956758),(1870,15100993717),(1871,4685968447862754295870),(1872,4161241105),(1873,12752183477),(1874,36573806527533113527549959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba40d48c6903bd 0x100a04cc2a70506 0xcc01a81e11ce2 0x2643af810b00c2) (w 0xbc4410883b0506 0x22ac02b83451a9a 0xbc441082831cca 0x3ac45580571076)) (q (w 0x100e01a81128133 0x42a04cc0991619 0x36468c82871a0a 0xcac149834d05a6) (w 0x277602b883b02be 0x5fc4774c699156 0x784197831d02fa 0xbfc1418e191a32))) (q (q (w 0x37406d8c691042 0x214c149834d05a6 0x21c42fe815f0132 0x79445580571076) (w 0x31a65fa875e8133 0xd1429c8e411ad1 0x31a4732840d0442 0xbc441082831d02)) (q (w 0x57c07980571076 0x31a6079815f021a 0x38745accb591181 0x182c30489dd1042) (w 0x214c1a689f10352 0x227402b883b18d2 0xdca02bc8ab0132 0x10fc1fd40998252)))) (q (q (q (w 0x181c23b8e4893bb 0xf442d54c698526 0x6a42dd43d187a6 0x6a40308a029903) (w 0x4c43e64a039042 0x1ba43c2898308e2 0x36f41e985c88f0b 0x1f341408e291182)) (q (w 0x2004304821700fe 0x280c030860b0442 0x2c4c48e882110a6 0xb5c2e78e1487a7) (w 0x1834372834505be 0x364410860b0c12 0x238468b851b075a 0x280e06c805711a6))) (q (q (w 0x138c682c3330d61 0xf3c45b84a70c22 0x18242e785c91c2e 0x1d8c16b4e158c16) (w 0x183470a88c10362 0x223472280d90c12 0x87441083d31406 0x2c4c4298785119e)) (q (w 0x398c455805711a6 0x31a210ec8ab02be 0x1ba471c888d01a6 0xa0c734837087a7) (w 0x19823b1c8531042 0x8bc6b6822709b2 0x1d2c3498ac889b3 0x21c42fe84d91bd6))))) (q (q (q (q (w 0xcb470644d98562 0x11c37f84d88f0b 0xdc44ec82d30492 0xac4015815f10e2) (w 0x1366196887d0526 0x183426c83450dc9 0xf4c467853f0c12 0x14fc3b181d70192)) (q (w 0xf4c467832d10fa 0x234c4558d7f10a6 0x87610e883b00ae 0x42c16180330ebd) (w 0xa0c1b8831b1c06 0x122c08682f71042 0x3b40af89610cf6 0xf4e6fe83450a6e))) (q (q (w 0x1f323afc32d1969 0x4340a98163163e 0x1d7c41080f305e2 0x37f41a283d31076) (w 0x13623b1c0a1119e 0x1d8c429887d019a 0xf4c41d832d0ebe 0xd1405088cf0a6e)) (q (w 0x2274005888d1bfa 0x22ac02b88d3043a 0x177c2f2820e80af 0x15c2e881e51196) (w 0x7942f288ca8143 0x232a10ec057041f 0xf4e02b81e50bb2 0x20841e983ab1181)))) (q (q (q (w 0x20ec02b85d1043a 0x39a44ec43ab8142 0x28441d88ab0a7e 0x8744108b3510a6) (w 0xeac46985c90352 0x18241e988c10c16 0x233a02bc0570ba2 0x18344db8d1918a6)) (q (w 0xd1475140a18c0e 0x214c0ac8377043b 0x154414186f30142 0x148c0f2805711a6) (w 0x286410805711a6 0x282c460821d192d 0x234c291829f01d6 0x87605082f700ae))) (q (q (w 0x37641bb827d0f99 0x273c0a9815d087e 0x1b4c4bd8e8504a6 0xd3406c8a3511ca) (w 0x2f2c10e885311f6 0x15442a788710bfa 0x148c254840d0812 0x286050805711a6)) (q (w 0xde210ec15900ad 0x15c303855b1c8e 0x18dc71d427d843a 0x361c4d284e7140e) (w 0x9f4467868f065a 0xa0c3798e65069e 0x20ec2a888710bfa 0x148c0f28bcb0142)))))) (q (q (q (q (q (w 0x9f6410805711a6 0x1f341d5c28110c9 0x16da1e9c15302ba 0x18c454984098cc6) (w 0x390c0d488c1081b 0x136602b85231cee 0x239464b8e13139d 0x15c29184d9068a)) (q (w 0xca40c182b089b3 0x6ec39e87470df6 0x1b4c4e782530b66 0xd3406d80dd11ca) (w 0x17f414988fb13e2 0x15c2918bcb10e2 0x60c26c88528307 0x20ec469827d03ae))) (q (q (w 0x385c71e40a18142 0x5fc0bc88b702ca 0x17f443e82b10056 0x36b20c1c29310e2) (w 0x5e446081650362 0xac40c1802b02fe 0xa4c43885fd10fa 0x9f647487cc8307)) (q (w 0x136602b860d1b2e 0x1362273cd2b00ad 0x20ec41083d301d6 0x27f437a80a11626) (w 0x15c2a880a10d8e 0x16643e644d983ca 0x136417886f51b2e 0x27f40f2860d01d6)))) (q (q (q (w 0x15c2a880a10d8e 0x153e28d8e6889b3 0xc6c36184e30ab6 0x181c306821d06f2) (w 0xa0c02b84d910a6 0x1d8e02b82831cb2 0x284304860d0dbd 0x234e19983709157)) (q (w 0x1bd414188ab068a 0x15c0f288cf0aa2 0xb3c6ba8dbc9157 0x88440082170352) (w 0x13a44a842178c16 0x17f42af855b08b2 0x88602b8e7310e2 0x884290851d12a1))) (q (q (w 0xdcc125827f068e 0x39cc43885fd06f2 0x88602b84d910a6 0x2443f48b6d0589) (w 0x138c2b08457015a 0x874110831b0d86 0x1f3417b815d00fa 0x18343b18d971042)) (q (w 0x15c41d809b0c0e 0xbdc29680568137 0xdcc1a286de8443 0xccc05086090c1a) (w 0x22ac37a88210442 0x20ec2a8809b119e 0x60a04dc05703ca 0x214c1b883470696))))) (q (q (q (q (w 0x15720c1c09b09b2 0x1f341498369122a 0xbfc0c1805702b6 0x136442983d3055a) (w 0x79404d88210506 0x208404d828310ca 0x88606e86fe8307 0x27621e9cdad11fe)) (q (w 0x1d3a296c37103b2 0x38bc38288b7030a 0x12dc460847f0766 0x17f416782170966) (w 0xac0c180a110e2 0x214c14982b30562 0x139a050c09b09b2 0x2841e9874b04fe))) (q (q (w 0x21c42fe83470696 0xa4c15982b10056 0x33b404d84d910a6 0x28604d832b00ae) (w 0x2820c1c1b71559 0x33b426c88530a9e 0x26e04d832b00ae 0x28612782570b6d)) (q (w 0x23a210bc29117f1 0x3439343d381da 0x6bc38244d99b8e 0x6a40d88b5889cf) (w 0x15a2a7c60b0c12 0x56c13e45fd946e 0x7ba13ec05702a6 0x9f42ad85fd09c6)))) (q (q (q (w 0x3b404d889d00ae 0x7720f7c09b113a 0x9f60bf857d137e 0x23741a2821d1331) (w 0x230210ec82105da 0xeb41df866b0b72 0x22742a784c105a2 0x1e040f7851b0136)) (q (w 0x227441d821d10a6 0xc5a10ec8210136 0x19b44fb454f82b6 0x15c10e85fd983a) (w 0x181e27989a4843b 0x874304ca771119 0x7bc28d809b113a 0x182e17b8cfa843b))) (q (q (w 0x17f441d421d843a 0x22743048057043a 0x3b40f7851b0136 0x208204dc09b113a) (w 0x794465809b0bca 0x20ec2ef893c83df 0x232c04d85d10bfa 0x15e0f7805703ca)) (q (w 0x26a0f7c0d50dfd 0x177c45b420f841e 0x26c02b888d1c5a 0x794465820f1042) (w 0x26e21f865e80af 0x1ddc0f2c17b0e9d 0x11402581de841f 0x2fe40ed421d876e))))))) (q (q (q (q (q (q (w 0x183610e84b48c13 0x1d8e22084390cbd 0x1e061bc832f1d31 0x196c5f786151ba9) (w 0xd241a786cb0cbe 0x18e45b347cd96a6 0x2e434a8dcf0cde 0x1dd437d87550e8a)) (q (w 0x1241be821d0eda 0x1d14659809a8e8b 0x375a04dc4b116a6 0x49c1b847458a7e) (w 0xccc4c2412786ee 0x20863748b429003 0xfec1ca84c71809 0x1d34337483b8ed2))) (q (q (w 0x31123a6c605041a 0x214e29484b1087e 0x12c2438c3b31d49 0x1a44357488d9ae2) (w 0x2fbc2b0489d89d6 0x36b43008df09157 0xa7245bc1b116a2 0x9240de4307860e)) (q (w 0x772460c1dd03c2 0x82414e48cb8096 0x1a3436648cf8316 0xa0c0f048ff8d86) (w 0x1ab248ac029005e 0x81c0de493d8d26 0x23046d8818b03be 0x8b41aa836e930b)))) (q (q (q (w 0x36c40c58209040e 0x26661be8ca28413 0x1a5e34b85b30d9d 0x7b416b81af1ba5) (w 0x12d421e8b9f069a 0x36c40ee49bf88ee 0x374c39b81b11c52 0x36c40ef49fd8e0a)) (q (w 0x10646514a0383ba 0x2d660148ca2966b 0xecc40e85810b41 0x206c4088ca3007e) (w 0x181452a403f875a 0x1e041bb45a18bfe 0x2d9e5e58bff0f03 0x2db641987451081))) (q (q (w 0xada5cfc829107e 0xa725f7c17f0656 0x61415b4bf98e0a 0x132c4ee4c538652) (w 0x1c1474c86d10da6 0x1dcc5ff809a93bb 0x2e4337857d076e 0x2145e58941128a)) (q (w 0x132c1f984b10092 0xe4420c88e108ee 0xdc45ca8e9898d3 0x2d9c0aa812b00ca) (w 0xfec3bb871117fe 0x76a659cbcb010a 0xa0c04d4d7582f6 0x10fc1d78def069a))))) (q (q (q (q (w 0x125c20c8c691966 0xe4447084b10092 0x22c204dc4770932 0x32d2634c84b1626) (w 0x19bc4de831f0616 0x1dbc05c83b70afa 0x2141fd877b0e12 0xe4402484970832)) (q (w 0x3352659c4770932 0x32cc6bfc43f086e 0x238404d849709da 0x2bb2659c4770962) (w 0xdc41aa81ad04ae 0x19bc34986a917fe 0x1ddc3ae87090172 0x1242be83af07f6))) (q (q (w 0x35fe6bf8e1a8ebb 0x361e21b843f1d2d 0x36c60a7826d0dc9 0x22dc3ae4dbd86c2) (w 0x386a3aec049075e 0x13b4659875d1b0e 0x125c20c80850136 0xe4447084b10092)) (q (w 0x1e9204dc4770932 0x22dc6e9475d80de 0x19bc05c800d0e9a 0x18141fa83f90c06) (w 0x106404283910136 0x12c402484970932 0x19ba04dc8e108ee 0x132c6e783b70b62)))) (q (q (q (w 0x55403245b187e6 0x27241d78b67130a 0x1dac39c87110b62 0x1d843b487670e76) (w 0x21465183950172 0x16c625880490832 0x2142d880db1945 0x11dc25880490832)) (q (w 0x17322d8c91511c2 0x13b44e4474d9832 0x2d925b3c419075e 0x55434c82090416) (w 0xfcc032866f0502 0x2d9c1db89850efe 0x36c3b380b908ee 0x1d6404280491946))) (q (q (w 0x1ce43b0876b0e76 0x10641ca87690e22 0x82e589884a8413 0x82234cc70701bd) (w 0x11dc25888e1122a 0x62c0ed42098b62 0xdc41aa8207049e 0x19bc34986a917fe)) (q (w 0x1d9c3ac857f0e72 0xebc05c87610ed2 0x10644e48ca3072a 0xc8449e42078092) (w 0x11dc48a820686ab 0x2714651420789d6 0x35fc2bfcb590362 0x824275820701b6)))))) (q (q (q (q (q (w 0x126420c80850b62 0x11dc2588049092e 0x2d4a04dc09b11c2 0x26e04d82078506) (w 0x2542104c70913b9 0x1d2a2d8c3af035a 0xc1418946a99aea 0xc06f43138f2a)) (q (w 0x2146a989c90e56 0x325a39dc4e50832 0x172a3acc40d15ea 0x183c5f54769839e) (w 0x37c24c2c6c5178e 0x271606884ed09fe 0x7824eec02517b5 0x2712012c0250056))) (q (q (w 0x2141a686d3087e 0x11dc25880490166 0x215a57acbc911c2 0x1a645ff4b5985da) (w 0x12405980250d33 0x2f2c57a8b65928a 0x26c05980851792 0x238423b84b10092)) (q (w 0x214068894496cf 0x12c40248bc78166 0x19ba5edc8e108ee 0x1de260cc6050c06) (w 0x27143a5817b075e 0x1e5460c81db0cde 0xd1c1a582cb059e 0x4bc094847706de)))) (q (q (q (w 0x1bfc384850109da 0x12405980d10e0a 0x2d9c5ed8283138b 0x12c4470809b010a) (w 0x25125b3c2ad08ee 0x32ce04284b10092 0x2f2c1a68bff024d 0x2cc3828cb31792)) (q (w 0x2145b38495005a 0x238423b84b10092 0x1d2a5b3c2ad0136 0xca415b427384e6) (w 0xd9c5194d7582f2 0xbc15a82b703c2 0x3547474d7f8052 0x8226ebc0851b0f))) (q (q (w 0x12646ba84191afe 0x2ffc1948d188413 0x35fe37f87050e96 0x2cc024808516c9) (w 0xb46e94b659796 0x2bd43698495087e 0x2cc5b2834d03da 0x2d9c042809b1072)) (q (w 0x238423b84b10092 0x2d963b3839495eb 0x36c4a4817f1945 0x106447084b10092) (w 0x2d9e23b84970932 0x2f2c4f881ab1afd 0x11dc2588049010a 0x33406a8bc911c2))))) (q (q (q (q (w 0x5f45b34d7f95ea 0x2144a24b679292 0x32ca706c0491bfb 0x23ba659c8e108ee) (w 0x16a2477c29302f2 0x5fc4774e138c4a 0x385614b8c1c91df 0x822659c17d1966)) (q (w 0x2f2465982b5052e 0x23842588049010a 0x361a104c477092e 0x361e0428cb38092) (w 0x238423b84b10412 0x8246bf8b668413 0x2512104c08515ea 0x2bd6024808502fa))) (q (q (w 0x3834014869903c1 0x12457a82b5052a 0x238423b84b10932 0x2bd63bb877e8d33) (w 0x233234cce150d31 0x1a625b3cb99065a 0x9ca34cc09b040e 0xc74735427384f6)) (q (w 0x37a40ee427b8652 0x1bfc3a582730492 0xc9456a4273810a 0x2e6618f837295ab) (w 0x1a626bfc0b31bf9 0x6ac3a5469997b6 0x2cd424c4bdb83b6 0x6c46784b35892e)))) (q (q (q (w 0x132c18287869bfb 0x3540be8948860b 0x11dc6918b348997 0x2ffc5ed4e0d8996) (w 0xa4c1588329063a 0x23e12a808e9c2b 0x36c04280d31c19 0x271424a425581ba)) (q (w 0x37a40aa81349c1b 0xfa41f689fd022e 0x11dc4e284951946 0x37406d86ff0e5a) (w 0x48c1b7472d810a 0x55433382cb09a2 0x337c3e841239bfa 0x19ba4fec0d906df))) (q (q (w 0x1cb2185c2d10616 0x30643a5841d045a 0xd2c1a38ca303b6 0x49c24a82cf0596) (w 0x36c37f8477138a 0x11dc258808501ba 0x95404d828311c2 0xb2e104869911c2)) (q (w 0x18046f4817b0245 0x2d4471488b703b6 0x36c06e8dd30362 0x95404d8493010a) (w 0x1a6447084770962 0x1aa2091c2cb071e 0x49c167834b068e 0x1bfc09183f5083b)))))))) (q (q (q (q (q (q (q (w 0x37412a809b0596 0x21434c88e101b6 0x82412a809b1c1a 0x1a6447084770962) (w 0x26c0688283010a 0x26e34c88e104aa 0x232a091c29517fd 0x1040ee4209808a)) (q (w 0x82610484b5008e 0xcac60e812306e1 0x154c29587771d32 0x1e6c3aa86610f16) (w 0x12646608d750832 0xa0c3b18207092e 0x104c20d86608247 0xdc09942559392))) (q (q (w 0x1e43d341338b52 0x11dc06981228597 0x1c22091c09b010a 0xad41c88be1052e) (w 0x5fc24b84990f7e 0xa5c21e8e528d33 0x126415a86990722 0x34c0bf808508ee)) (q (w 0x11dc091817f0412 0x36c05d46998136 0x6c43648d808177 0x3852354c2d505a6) (w 0x252406687050dfe 0x30646b7812302fe 0x11dc34c82930996 0x110466a4123810a)))) (q (q (q (w 0x11dc58444cb8872 0x1b260d885ba8d33 0x12d2091c6990245 0x1c8c06f852b0d2e) (w 0x1d0c46087550f16 0x1a5e0ee80850eee 0xc0c34b855506e5 0xbc014829d060e)) (q (w 0x1d4c3b083950006 0x106466080850eee 0xc0e23b84970932 0xbc01487411181) (w 0x2e406f89450e4e 0x10f422084b50b6a 0x126433580850606 0x1cdc46740b988ee))) (q (q (w 0x1c000820916ca 0x125c24c84190172 0x3bc3d740b988ee 0x48c05c809a8607) (w 0x10646d240b9840e 0x1e0234bc0850996 0x2fca34cc28102aa 0x9e45ff85b31d32)) (q (w 0x23040f081dd096a 0xc017802901be 0x1d5439189c90e86 0x21434b85290eee) (w 0x26c66080b91832 0x11dc24b84990832 0xe543b3873681bf 0x1040238a030d2f))))) (q (q (q (q (w 0x106000843d096a 0x37c000c0011392 0x125c24c8cc10832 0x26c04284771832) (w 0x363205cc0b90246 0x298405c40df8506 0x4bc09483788173 0x39407787a48e4f)) (q (w 0x2b8c517816f15fa 0x23645ac829f139a 0x15c41f88bb10ae 0x49c1a28aa28e5b) (w 0x1a6c10586e90e6f 0x27345b781088417 0x22c4176815f01d6 0x2e7c141820b10b2))) (q (q (w 0x21412a420b8e5a 0x1c9c24a4255804a 0x2722393c28304aa 0x1d06016872d810a) (w 0x2fe44e681770411 0x83460c82ed016a 0x81c393420d810a 0x82c294852708ee)) (q (w 0x22bc5ac8d248417 0x26a393c83f10ae 0x82e05c81230416 0xa0c2a982550929) (w 0xd84372862f19aa 0x210441c88290d36 0x148c290851b08ee 0xa0c12a47818a3a)))) (q (q (q (w 0x148423b820d04ab 0x952460c02d0a3a 0x147429088c110a2 0x230627a849484ab) (w 0x36843c0847704aa 0x26c05c820b0a46 0x4ac1bb40b98246 0x9563218d8a8417)) (q (w 0x1e0626582071b49 0x1c22465c0db16b5 0x14a400083fb122a 0x1e041a688cb1752) (w 0xbc01481dc8f03 0x1e02467cdad0e12 0x125c24c84191982 0x36923c0c08508ee))) (q (q (w 0x251646689158996 0x280a4e2c283024d 0x2a8e0d78a03808a 0x3740d78a030969) (w 0x67a399c7330df6 0x6c41db4a038c4a 0x2a8c467876b15c7 0x20ec1ca87390ec2)) (q (w 0xb404283ed07f2 0x2cc06e8ca28e73 0x11dc1f68739096a 0xb4091809b010a) (w 0x36b457184b48e73 0x1ccc3b8800701b6 0x1ce4295878b0f1a 0x48c04d808508ee)))))) (q (q (q (q (q (w 0x2cc6514739805a 0xfa421e8041096a 0x21423b802d0e72 0x26c09180b90f02) (w 0x81c27f8da48083 0x11dc0428495098e 0x10604d80410996 0x132e1a688cb137d)) (q (w 0x26239cc34d1389 0x1ce43c04099825e 0x26c09180b90082 0x4be02b82228083) (w 0x2782111c0570f69 0x15c4e0476b80ae 0x1e0602b89688ee3 0x270a1acc05706b1))) (q (q (w 0x15c58b478d80ae 0x20ee02b8ae88f6b 0x25724b4c05715f9 0x15c00a495d80ae) (w 0x6e02b801a802b 0x2fea00fc057003d 0x15c65b49bf80ae 0x25de02b89769383)) (q (w 0x347a4e1c0571ac9 0x15c4e349c580ae 0x278602b8d62938f 0x3802551c0571c21) (w 0x15c50d4ae380ae 0x15e02b89ea9437 0xc2a4f5c6a50081 0x104c2b0430b8532)))) (q (q (q (w 0x214384815907f6 0xdac10e4ae9805a 0x12d416b84130ac2 0x2ba406e81af0002) (w 0x48c23b87330eda 0x148435280b9010a 0x124c4f5809b0a3a 0x1e4c3374afd805a)) (q (w 0x12d41a387f90706 0x1c06d80b51196 0x1a9405c847715fa 0x27ac28e85230a42) (w 0xb2433743838136 0x245ff879506ee 0x11dc1c188c08013 0x233a164c9eb040e))) (q (q (w 0x43bf8df30012 0x15542788d530eee 0x81c16484970932 0x2e4042812308ee) (w 0x147429185210d4a 0x328a004c9eb0136 0x56424a85610826 0xb2604289dd09ea)) (q (w 0x125c24c84f10afd 0x6c46d68aad0592 0x1a9405c89eb0012 0x2332004c08508ee) (w 0x8bc0c540b9973a 0xb2607283028317 0x83641c820d10a1 0x1e92181c3b70969))))) (q (q (q (q (w 0x15fe086838381c6 0x1ec23c9cc691065 0x5642b047f9802a 0x1d04467c4131183) (w 0x26c4eec51d0a42 0x136c27980090172 0x465144db88ee 0x125444e86b10836)) (q (w 0x3442808333041a 0x48c04d84770196 0xbb415f420d810a 0x76a4f5c84b053e) (w 0x2ffc0c58127059e 0x1bdc38284b50e62 0x199c2958d6f087a 0x227435786b10f16))) (q (q (w 0x14045d183330e66 0x26c23b80cb01a2 0x83426d80850246 0x140424a44db840e) (w 0x136c39c820c8e67 0x136e0428914841b 0x2a3a3c5c34b0e9d 0x4574420d841a)) (q (w 0x125c24a84130196 0x11dc0ac84f50ac2 0x148446680850246 0x834020809b0a3a) (w 0x2aa435840018012 0x2146d24009967a 0x76c127874a8083 0x82413986ff024e)))) (q (q (q (w 0x32c068858f0c3e 0x2e8c54784950d62 0x21423b85010666 0xd446d2420d8002) (w 0x1bfc1398bda9553 0x81c1064273810a 0x36c45b8302841b 0x92c3a74303800e)) (q (w 0xa6416b817b043a 0x6bc1048bab096a 0xc0c37f80dd1ade 0x147470587770ede) (w 0xc4c33743038a42 0x2d41418e1b0afa 0x1ddc6bf8ae9096a 0xc7c4994313810a))) (q (q (w 0xc1c5cc47958f2a 0x5643ca866f0e92 0xc4c00382090b16 0xe441c78e0b0eee) (w 0x48c23b8497092a 0x14841068001010a 0x13d404d851d0a46 0xe441c78302860f)) (q (w 0x21404d8477092a 0xc0e27a83070002 0xc1e10681231b41 0x15bc35e846b0c55) (w 0xc4e374869b123e 0xa7c17680eb0c51 0x1eaa3cac8590e93 0x278445bc015003e))))))) (q (q (q (q (q (q (w 0x24ce0af898318ca 0xafc160816f1075 0x143c499829f05da 0x1e5437483130a0e) (w 0x2b9c3c647958f26 0x1a6c51782bf1546 0x1fcc458829f05da 0x48c3ca483b9096)) (q (w 0xc0c2c2809b0a36 0x48c5cf83070002 0x3432091c303041a 0x1bfc23182090b1e) (w 0x3352183c0cb0d32 0xe4418346998c62 0x1d4c3c187770ef6 0x149c24a838f0a52))) (q (q (w 0x11dc24b8123010a 0xc1e04d83030002 0x27043cac16f0581 0xbb414f86e9123e) (w 0x1f3410583709267 0x4042809b0506 0xa7c4228a648f9b 0x1f34183484585da)) (q (w 0xc0c02041238246 0x423b8495071e 0x1e92020c09b087a 0x278400a8307803e) (w 0x39fa3e6c46b08ca 0x1e9410e81af0162 0x1fc5358e2903be 0xf7c030806f00f2)))) (q (q (q (w 0x10f402084c50f9a 0x48c042809b075a 0x11dc24a8391071a 0xc0c10688af0002) (w 0x1bfc140841c8083 0x12d406d80dd13fa 0x125c24a83910082 0x48c000808508ee)) (q (w 0x13fc4a24041841a 0x21404d8041098e 0x26a020c303041a 0x11dc24a838f09b6) (w 0x792106c3030002 0x6c45d581db0e0a 0x1854104827283cb 0x1b94317865b0b1e))) (q (q (w 0xa0c0938345068e 0x146c458869b0196 0x10409183030136 0x11dc24a8391092e) (w 0x11945c4421d8002 0x6c3d6427388d6 0x15ca20ec015003e 0xa0c39b44db8dd2)) (q (w 0x77a39bc69b0dd2 0xf7c0308b9519e6 0x15c42878b890776 0xd1c0f288c704e6) (w 0x57c14181270696 0x21410684c50e6e 0x104091809b0a36 0x424a8391071a))))) (q (q (q (q (w 0x11dc24b80cb043a 0x79627f89148083 0x792106c42510d9 0x1042638303010a) (w 0x387c26540418136 0x40428391071e 0x232c04d85290a4e 0x60918041069a)) (q (w 0x10400087390931 0x610384770246 0x1bfa020c5f107b9 0x12d406880cb0766) (w 0x11dc68484970ef6 0x48e1d684b48137 0x35ba004c6110011 0x37425a41e58526))) (q (q (w 0xc0e0f28d50843b 0x132e1be87fd1391 0x1cde00f801b0ff1 0x1f8a39cc1730f29) (w 0x6541628add0636 0x15e1b080568f2b 0x19d437047e381d6 0x24560758361124e)) (q (w 0x249c2cc8ca5029d 0x25160b680eb06c2 0xfb61f483ed0a55 0x270600a801f0f31) (w 0xd8c09749fd93c2 0xc0e23b830294d7 0xddc37f80dd1769 0x1d3a556c34b1196)))) (q (q (q (w 0x2ab457ecba3176e 0x2d6e412880f162f 0x35b439a858f0311 0x106c3338e0b0562) (w 0x203419686b10d5e 0x92c1b94735904a 0xcb45b2cafd06f2 0x2e56414885716df)) (q (w 0xc0c5568afd107d 0x12540168ba7172a 0x20da57ec90708ee 0xccc0d481c718ba) (w 0x20fc0758361124a 0x1ddc57e85fd172b 0x104c2ab8e0b07f6 0x1cd428e85210a36))) (q (q (w 0x12545d38907005a 0x215a5ccc00108ee 0x23e25cfc82919ba 0x23e650a86b106d2) (w 0x382c3bb815916b5 0x233c016851d0a42 0x2e9c17b82ed16b7 0x1bd25d4c477092a)) (q (w 0x2d6a5edc5510cfe 0x2e9c28d8001122a 0x2f6c4838477092a 0x2f6e0ac8b1696b7) (w 0x125401680090995 0x56442b890708ee 0x21c4065870897c3 0x12d41d688e7118a)))))) (q (q (q (q (q (w 0x1f4403e87e901b2 0x2c5c22b84610996 0xb41c68ba70ac2 0x5644838477092a) (w 0x382c1fd877717c2 0x2d6c5d3851d0a42 0x215c3ca884c8997 0x125420d88f8962f)) (q (w 0x17dc65048f988ee 0x2fe645d8be1832a 0x36bc06c8b1711f2 0xe3c209856102a6) (w 0x11dc24a838d0996 0xac2265cb1316b6 0x2e6446048f98cce 0x45d444cb8996))) (q (q (w 0x56457e4b5b920e 0x148470583fb0eee 0x233c5ad8ba70a3a 0x233e2658477092a) (w 0x1484705877717b5 0x22f257ec02d0a3a 0x2ea457e838f0f2a 0x11dc24a838d174e)) (q (w 0x33723cac8d9104e 0x1e54420830317be 0x446788d910b2 0x2e9c23b8495120e) (w 0x2ba23cac5210a3a 0x231c065809b171e 0x331407588bd1416 0xbb46d084cb104e)))) (q (q (q (w 0x241c00082ad053e 0x14745d38477092a 0x26e3ca82c70a42 0x1664467c15b0fa5) (w 0x236442080eb16de 0x26c39a87950996 0x12545d38907005a 0x337257ec00108ee)) (q (w 0x236442087770836 0x1cd417884cb15fa 0x2e9c01687950136 0x148428e8907092a) (w 0x2c5a04dc00108ee 0xe34000880f0012 0x2062265c477092a 0x36ba39ac0011876))) (q (q (w 0x2d9439a879582a6 0x2cc06e83330e0a 0xb421e84b501b2 0x1cd64838477092a) (w 0x2bf66d283331139 0x1404d84cb0e6a 0x1cd60af8a7e8997 0x22ba58bc001104a)) (q (w 0x426588250e6a 0x106c68244cb8136 0x2fe45adc477092a 0x11dc24a838f071a) (w 0x2dbc5ad882496df 0x1eda265c0010996 0x1c145b2815519be 0x36405980dd0666))))) (q (q (q (q (w 0xb4000843d096a 0x2bf44838477092a 0x26c000896505ee 0x2d6c26582ad000a) (w 0x2e3e2f589ec96df 0x132c5b782f71049 0x6c18344cb8002 0x17ac4274307802a)) (q (w 0x10f422085ab0b6a 0x5dc2c78da5109a 0x227433386630562 0x2e7c196860f0d5e) (w 0x26c000880f1052 0x132c24a838d000a 0x163c6f54b6f88ee 0x33741968d6d0562))) (q (q (w 0x125c06681e50526 0x42a5ccc477092a 0x2d940aa87b900fa 0x3740af83330e0a) (w 0x10f425a80d90166 0x2bf4000880d08ee 0x45b78b991066 0x125401680050136)) (q (w 0x2d6c2658477092e 0x37ac113837095fb 0x3645814b5b8562 0xc74194874e96cb) (w 0x2bf4069883e96df 0x132e23b84cb092e 0x457ecb13104d 0xbb40044b998996)))) (q (q (q (w 0x2c4c45e4b9f8996 0x132c5cc8cc5173e 0x2e7e47c86ae9733 0x20724c9c3331325) (w 0x5dc2da85ab0bd2 0x3694158843d0882 0x1abc44e86670cc6 0x3374196860f0836)) (q (w 0xe345d3880d1036 0x11dc24a8b991326 0x210244ec0010136 0xbc45cc851b172a) (w 0x62244ec4cb113a 0x199c6b682b10d2e 0x3374196841b0d5e 0x12540168993113a))) (q (q (w 0x1a5e0008477120e 0x2b9c1fe81c70c95 0xd64551808905c2 0x64c01e82c50482) (w 0x39443a87a50026 0x29fc642810f02c6 0x20941c68083053e 0x11dc24a82ed0002)) (q (w 0x1a5c45788d90a36 0x20fa04dc4cb0136 0x11dc34b809b13ea 0x164c30a874a8137) (w 0xb043c68177048e 0x1bfc1488299057e 0x11dc2be88710cde 0xde41138a688997))))))))) (q (q (q (q (q (q (q (q (w 0x19ac14c895119b6 0x32c5568ae91ade 0xb4000880f02b2 0x382c28e8521120e) (w 0x21423b8495071e 0xecc473884e8d2f 0x11843dd4875875a 0x21d425a80d90fd2)) (q (w 0x32c2b08ae908ae 0x12541c6808302b2 0xde243ac477120e 0xb0418d817714d2) (w 0xa443358299057e 0x32c5568ae91ade 0x1484483802d02b2 0x12541c78e0b0a3a))) (q (q (w 0xbdc43a808508ee 0x1a5e28e85210d2e 0x5642b084131391 0x11dc4ee849490eb) (w 0x27f234bc697120e 0x143c0af898318ca 0x1ba4189889d8a0e 0x146c00088271032)) (q (w 0xf7a4eec6970136 0x43c2b480d90246 0x21640418a7f0626 0xbdc1c684771076) (w 0x1d8c14387c48627 0xbdc39a45698fd2 0x22c24fec5691077 0x3644fe4aad9a9e)))) (q (q (q (w 0x27f623b843d096a 0xcf43c68a1b1b6d 0x17c414882bf145e 0xeb46e988a71ade) (w 0x1fcc06584cb0fe6 0x1cd417b808508ee 0x1cd445844cb85ee 0xde4096809e95cf)) (q (w 0x1f1458f8287011e 0x20ec6d787e902a6 0x1bdc38d870d00ce 0x36405980dd0dfe) (w 0x423b84cb096a 0x36942678ae7010a 0x26c28d831313fa 0x277417b8697010a))) (q (q (w 0x241c2c2838f0722 0x23e2be859480cf 0x19e23b80670929 0xfac3c683631685) (w 0x2134374809f8e72 0x2164407884b12ca 0x328a096c2ad0002 0x15da01fc03f043a)) (q (w 0xa1c3db816308e2 0xfc209841b0cc2 0xfe37480850a36 0x339210ec26d029d) (w 0xd8c371431386c6 0x2064065803e8997 0xb40008477104e 0x2b7435b85a8807f))))) (q (q (q (q (w 0xbdc0ca83eb013e 0xfac39a88a487d7 0x2f8445e43eb85ee 0x146c01f82f707d6) (w 0x4b424b8495071a 0x146c23b869700ce 0xd7473b403f8136 0x1ce43c68afd037e)) (q (w 0xbb414f8001057e 0x12d201fc09b007e 0x36e2033c0d90fb2 0x297c535412d86c6) (w 0x17f441443eb8dca 0x20dc1d688e68d2f 0x3744388457096a 0x203457485610106))) (q (q (w 0xfec18181590196 0xe340028001071e 0x11dc01f8497092a 0x20d2181c51d0a42) (w 0xfc34b83030bfa 0x161401688748607 0x14290851d0606 0xc0e23b8497092a)) (q (w 0x141c07180e90ff1 0x31942b98b031582 0x203441986e902be 0x26c00080d30a36) (w 0xc0c23b803f092e 0x1a5e18987b48607 0x125c386c0d31081 0xc0c23b803f0e37)))) (q (q (q (w 0x54c64887b88607 0x20344b2894502ba 0x448380d3058e 0xfc1818b6d0a36) (w 0x1c6c48380d30136 0x13d401fc477007e 0xc0e18d83728137 0x206468b80d90ad1)) (q (w 0x1e322b4c43d0002 0x247c34b43138626 0x1c6e3eb88250dd2 0x1ba448c87390625) (w 0x36438d82f7162e 0x146c23b843d096a 0x36942b4815f0002 0x131c271850109fe))) (q (q (w 0xc4e002809b007e 0x229a2b4c6110b2d 0xb840d481c70b76 0x36941b0843d0882) (w 0xfc26384ff10c6 0x206418982ed053e 0x345a3fcc09b0002 0x140401f487181b2)) (q (w 0x21d44998da090eb 0x146c01f84e30ff2 0x20ca189c313058e 0x1fe6189803f09ea) (w 0x335a473c4c71b49 0x20fc3fc89198dd2 0xfc271851b10ea 0x3bc4ad43138626)))))) (q (q (q (q (q (w 0xacc18e89bc8ff3 0xe442be86ff052e 0x101c6d549338932 0x71c153826d0c96) (w 0x249c3728211042a 0x3ac1b087e3124a 0x212c178869b0fe6 0x22bc00088190a36)) (q (w 0xc4c68988750136 0x256e398818890eb 0x1eda26dc4db10ad 0x57c43a49bd998e) (w 0x20943a2880e93bb 0xbc44a249fd8002 0x14044ee89fd09b6 0x21d401f84e30a36))) (q (q (w 0x19bc2c5818889b7 0x1c2437b87870e62 0xc8c09283350176 0x25241598499005e) (w 0xa4c00280d30a02 0xc4c26d82c703ca 0xfc263800108ee 0xd741ab812e8177)) (q (w 0x20c4c78110824b 0x22c2189c2f11996 0xc8e05d809b02be 0x216219ac87f11cd) (w 0x2ec00088270626 0x13fc19a43138646 0xfe05d809b007e 0x10f425a80d91559)))) (q (q (q (w 0x209c23b82f7007e 0xfe04d80bb0002 0xc4c01f8d131081 0x375c6c4403f8176) (w 0x238423b84b10092 0x162c182866e8137 0xad41598d830e12 0xfc62f40bb8932)) (q (w 0xc4e2a68c6c860b 0x249448a8675038e 0x2832191c361124e 0x361c258433582b6) (w 0x1dec499873a86af 0x13fe0bb859289b7 0x162e23b8bc7092d 0xd2c093824905a1))) (q (q (w 0x328c30f874b0b16 0x1ac4357841b0cce 0x2cc06883330dfe 0x21424b84951746) (w 0x238423b84b10092 0x162e30588188167 0x2ca39dc0d919f5 0x259467d40b38a02)) (q (w 0x3642c54875901a 0x1c6a2c5c00111c2 0x1ba429f815f113a 0x238406c860b104a) (w 0xc1405980010b16 0x57c58140b3807e 0x238438dc0d90b17 0x4059880d1066))))) (q (q (q (q (w 0x2cd2059c03f060a 0x125c15a80bb005e 0x61415840bb8932 0xa9c50543058652) (w 0x239e06980b2913b 0x124042832b0df9 0x11dc24c84970dfb 0x24ce00d89c0922b)) (q (w 0x6c45b49459582 0x238448a84b0916f 0x2cc23b88e7007e 0x209c62f8aac8167) (w 0xfc47080d90002 0x441382f70166 0x2cc38688e78166 0xd2c13b8376922b))) (q (q (w 0x21fc1d784da9383 0x139424c84190092 0x24aa26dc477092e 0x27762f88a0b0cf2) (w 0x231c48a809b09b5 0xeb442c82f113ba 0x238406c84770962 0x209c01f88e71082)) (q (w 0x219204dc0b30002 0x58c3e984db850e 0x26c458896d02a6 0x4413885905e2) (w 0x239c42088e101b2 0x2ea04dc0b3007e 0xa4c06d82b3065a 0x12c4024887f0136)))) (q (q (q (w 0x239c42088e108ee 0xfe48a803f0166 0x4ba04dc24f0375 0x1b464940b38632) (w 0x239e0af8c788177 0x401f85231032 0x1d0c3b983b6922b 0x94c02589fd8376)) (q (w 0x12d46e882d70b66 0xfc1a6852908ee 0x4c43db4a0d8002 0x283406c800119be) (w 0xfc48a8965069a 0x338401f49158002 0x239e4b288e694bf 0x10fc2d9825313f9))) (q (q (w 0x41a686d3146a 0x238423b84b10092 0x206447385b3807e 0x239e000891514be) (w 0x161c33780b50539 0x124c4e48ba313de 0x2d63bb868f005a 0x2d214ec6390d9d)) (q (w 0x1ccc3478a1508ee 0x214294852708ee 0x212a05aca8f007e 0x49473b45878e6a) (w 0x28bc3c681bf122b 0xbdc39c829f1836 0x148c05a87270b0e 0x2d647382f7007e))))))) (q (q (q (q (q (q (w 0x161e0e485eb0401 0x239a393c0d90c15 0x2d450680d90c16 0x2d439388e0816b) (w 0x6544f640b591ce 0x239e34a8a928e4f 0x27b66a48aab1bc9 0x440689651cdd)) (q (w 0xfc29188331052 0x443a49fd816a 0x2d44fe88e101b2 0x283438d883293fb) (w 0x20344fe85b30a46 0x2d601f8001016a 0x16ce05a8477142d 0xdc2117c22f0561))) (q (q (w 0x39ba328c6cf0ca2 0x2e941b849fd85e2 0x314c74c8dd5141b 0x297e0aa84da942f) (w 0xe52547c6390cb5 0x199c14a802f142e 0x2d41958c1d056e 0x1d4c3b087770926)) (q (w 0xfc29385290832 0x11dc2d989f506fa 0x282c3fd403f816a 0x32cc25845b382e6) (w 0x11dc04288e10932 0x2d23b0c03f016a 0x238423b84b10dfa 0x1dea37ec761007e)))) (q (q (q (w 0x23820dcc1b90e7e 0x11dc24b803f06ae 0x2d201fc0b50dfa 0x4ea01fc03f1a26) (w 0x2d601f86010c0a 0x1b342918e6f1151 0x440f86010c0a 0x20e405a885105da)) (q (w 0x16dc45f40b5807e 0x180c30081a9038e 0x440f8cf706af 0xbb414f80b511a2) (w 0x1bf601f883910a2 0x238406c835705c9 0x1d86000803f103e 0x27d65f88d551169))) (q (q (w 0xb416084ff1945 0x14ac3c4878289ff 0x1964143855308c6 0xfbc1fa85ff16a6) (w 0x13fc483860107f2 0x21bc1f785ff13ea 0x2d441c8001103e 0x1814337829b0522)) (q (w 0x11dc37e803f0c06 0x1ab41b38b528537 0xfbe01f86050bfe 0x1a6c096878d057d) (w 0x22fc16b83ef119a 0x37425a83b30096 0x2d446887ff0536 0x19bc148851b0dfa))))) (q (q (q (q (w 0x20e423b86030c0a 0x207c41c82f7007e 0x22d205ac03f0002 0x374c2f883910e4e) (w 0x27d42db838d117e 0x19bc14882cd0962 0x11dc47080db01ba 0x180c30083f50c0a)) (q (w 0x1bf405a82f710de 0x401f881f1072 0x207c7378850816b 0x148c67b88d08537) (w 0xb3414d88a8859b 0x2144000881f06ae 0x181433782910526 0xfc23b80b50c06))) (q (q (w 0xa4c42882910ec2 0x180c23b86050cde 0x44b5803f016a 0x11dc302866f0526) (w 0x601f80b50c06 0x1daa01fc2931831 0x2aac2e440b581d6 0xb363be803c8537)) (q (w 0x9ac55543578b56 0x27745058dff05ce 0x21a44b443ef838e 0xfe62fc820287eb) (w 0x21e227fc1911461 0x238237ec0e301d2 0x1cd445647278a46 0x4b43218c0e8e6b)))) (q (q (q (w 0x1bf23b0c1c30be2 0x43c4c15f158e 0x1404682486f9a9e 0x353a4b4c611120f) (w 0x439a47898f12 0xb140c986fc8e6b 0x53c64586fc93bb 0xd8c64887cf0126)) (q (w 0x1f3a4fac8050f1a 0x27d450bc15d1922 0x285c4ee8dae93eb 0x146c29188d713ea) (w 0x40ac84f50ab6 0x27d62a2885c93bb 0x446a89dd0e69 0x17dc2d2473592d2))) (q (q (w 0xa841a1824313bb 0x1a940ca82c115ba 0x1cd445c8195058a 0x18c455e4a178002) (w 0x27c35b89dc955b 0x235c0ca82c515ba 0x5642ad851b0a46 0x22e443788ad09ea)) (q (w 0x4ba04fc00111aa 0x285c04f486f9462 0x2b6c437409f8e6a 0x81412d878d1a16) (w 0x20c2fb87358402 0x38c3d5486f832a 0x57c05d857e93bb 0x15fe071879e8177)))))) (q (q (q (q (q (w 0x169c2d2842b0c59 0x27e68a809e942f 0x229a518c15f0225 0x1adc2d24abd99c2) (w 0x1cd235bc2c515ba 0x2a3a39ac19512e2 0xecc25a4adb974a 0xa840c6812e95cf)) (q (w 0x16da574c2bf058a 0x389257ec635036a 0x58c3dc4b178c2e 0x2e5607187b096db) (w 0x20f2540c15f1501 0x27e04f80011a2a 0x2e66330843b0cb5 0x75c0008939013d))) (q (q (w 0xebc29484b0813f 0x2ea63208d8a974f 0x1cda4fac54d13e9 0x28325e3c5070a1e) (w 0x124c1594a0d869e 0x2a3a5edcc7f19ba 0x332c05d4bdf84ee 0xeb425840bb82be)) (q (w 0x2fee074838297f3 0xf8c1f384430795 0x314e31785cc981f 0x17dc0cb83a10b55) (w 0x31a60cb83a1059a 0x2772636c32d10f9 0x38c3d349dd81d2 0x1b644794c8b81d2)))) (q (q (q (w 0x324e0e38a0b05ce 0x324a553caa7070d 0x96c0ea4c938bde 0x3286102820104b7) (w 0x1252651c1a905a9 0x17ac38f4ca59aa6 0x13f427589509967 0xbc473788ac89fb)) (q (w 0xa4c5394cb78002 0x15c108832294e7 0x22342ac432385e2 0x3316298885c911b) (w 0x34ea663c0e505c9 0xd842e14ccb8a7e 0xecc1d78df08b87 0x33960db8de099b7))) (q (q (w 0x1bca629c3ad18a5 0x118432f4d098d8e 0x2cd401784989a17 0x2a6c4794b35856a) (w 0x22b254dc2e1054a 0x17dc6a54d1f93ee 0x352e04a80ac9a77 0xa261458289025d)) (q (w 0x622145ca63013d 0x344c42a4d559d0e 0x404f8cb71ac7 0x141c287885c996f) (w 0x3194283885c9acb 0x35be0af8ac10ae6 0x21726bfcac11159 0x235a6c0cc650a66))))) (q (q (q (q (w 0x18dc6f74d8799c2 0x1e2e1a3878a9b13 0x22b2145c28b196d 0x35fc6c04cb79ade) (w 0x32de456815f196e 0xc8a6b7c6251275 0x193c489432381d6 0x23be0be88ee9b03)) (q (w 0x3872573c0dd15cd 0x3643ac4d8d869a 0x11445a14dab8966 0xb9a6d7c69b0dbe) (w 0x35bc3da4db784ce 0x1ed65a183630f1a 0x280e2d18a030b4d 0x169a6b7c06f10f1))) (q (q (w 0x172a6dcc3a1033a 0x35443ba4dd380b2 0x223623b8497111a 0x209a644c5e51911) (w 0x17943eb4de58bca 0x37c62ef88a49bdf 0x17224b8c08312e1 0x17944064dfd8c86)) (q (w 0x38362f2881c9c03 0x2e3e1d08197171d 0x1efe24b89730f7d 0x25d214dc29b0b95) (w 0x25ce00089490b1a 0x37f2708c5d91165 0x27426fec12f1436 0x1e46b749d18732)))) (q (q (q (w 0x2efe2eb8bbe9adf 0x19270ac34d06e5 0x8cc2d24e1782b6 0x6a46294e199a52) (w 0x29ae1ad8a6a98a7 0x42a70fc1531d25 0x3ac66f4e2581d6 0x38b614989ae9c57)) (q (w 0x183c34d8bbf118d 0x38be0bf86c50d82 0x2646717831b1321 0x1efe23b85e10f7d) (w 0x5fc3df831b056d 0x38be06c8cde8f7f 0x148c19a87c70e4e 0x27dc4524e39914a))) (q (q (w 0x38ec27189909c77 0x38e24c8c477092e 0x34c69089910f7e 0x38ee3258a4a9323) (w 0xcac43e88031099 0x1efe06989910f7e 0x332a4c8c4590abd 0x332e690869b02be)) (q (w 0x20644018d13101d 0xa323dfc7bf14c6 0x97e05780a704be 0x43271ec2f51619) (w 0xbd45324e4185ea 0x390e3828b6e94cb 0x2292722c9f71161 0x11dc7228ce117de)))))))) (q (q (q (q (q (q (w 0x39163df86e70dda 0x3912723c1ab1459 0x33844134e4581a6 0x1bb43738e451032) (w 0x391638087bf8f7e 0x1bb43738a631161 0x5e41584e499c8a 0x15162a289329ca7)) (q (w 0x17cc732c6e70d05 0x39ae02489ce9cd3 0x2cd2737cbf71039 0x26c2738c0dd01b6) (w 0x39c469749b181b2 0x218c430884b0526 0x1bb42c2847719c2 0x18c4658884e9ce3))) (q (q (w 0x34c7384e7f8c5e 0x3a060d589f09ce3 0x1efc7248e711c89 0x36fc0a38cde8f7f) (w 0x16dc3dc862f1496 0x1a6c36084e3150a 0x292a0a3cd21106e 0xc6c65a834518b6)) (q (w 0x20a42be81b1028e 0x178469087dd106e 0x316e3808834828f 0x1efc4068841028e) (w 0x51c6658832828f 0x1ee20a3c7bf1082 0xcd406c8ccb99be 0x23f2722c5230e4e)))) (q (q (q (w 0x31945e385731582 0x51c722883302be 0x391441941478f7e 0x51c37388410dda) (w 0x36bc71d41478f7e 0xd0618683408f7f 0x23f2106c20d0d79 0x1bb42bc85770a1e)) (q (w 0x27dc41e4e3b82be 0x7c2722c14708ee 0x87451d41f18c66 0x32da10ec36101d6) (w 0x15ca51dc8ad0dd2 0x391451d4cc5998a 0x9ea722c14711ae 0x2fbc411427b855e))) (q (q (w 0x1932724c147107a 0x172c0e58c471892 0x14cc2b84e718b8e 0x21e41cc83cd003e) (w 0xf0c1dd8bf51406 0x17a42c080eb1ce2 0x11dc5c58d6302be 0x391467088ad0d8e)) (q (w 0x51c72488b9107a 0xadc0be89c8879b 0x125c20c84ed174e 0x21dc46484770932) (w 0xf344618e490656 0x51c722883d1046 0x12661b4855a879b 0x51c41e80d30799))))) (q (q (q (q (w 0x31426e848e879b 0xa944f18319018b 0x13b62a08da889bb 0x1fe24e4c29f1c1d) (w 0x3ac4ee47f985e2 0x278e20c8bcc93bb 0x276a501c2f11b45 0xbdc72f4b8b8bae)) (q (w 0x2f362f28206974f 0x38a26b1c5d915ed 0x2146f44da38bba 0x1f8e17887e29b53) (w 0x21ba649c2f31925 0x1ec634486f85ee 0x2ba66118ae898d3 0x386a3b5c7390ed5))) (q (q (w 0xbdc3c44c2386fe 0x2c5e2ff8b168f13 0x336a4fdc5ff13f5 0x18040f84cdb86fe) (w 0x37a62eb89e683e3 0x19a1bfc37f0b61 0x2ec46e64067820a 0x9ee012827a8b63)) (q (w 0x2217cc2f9129d 0x1bb469040098bbe 0x383e2a689ba9b9b 0x9565a182551385) (w 0x22c270dc17703b5 0x38a617d8a6118de 0x26a2722c5f31485 0xbec3de4e49855a)))) (q (q (q (w 0x38a60a38e291cbf 0x1e323dac53f0f69 0x31bc3f98a9d1952 0x51c177829f19c2) (w 0x26a46374a9d9c52 0x32a61568ce11096 0x38e2583c153160d 0x36443768abd169a)) (q (w 0x2a746548d2d1c8a 0x206254ec1471c52 0x2af6407880319c2 0x1f8406c8a710f6d) (w 0x364437688190e4e 0x2a7417d8abd069a 0x3342393ce29028e 0x34543934a7185fa))) (q (q (w 0x2a7604187348e4f 0x251255ec5f31179 0x1af24a2c15f18ca 0x19d417444298852) (w 0x230c2e988b89953 0x249433c81c709fe 0x338446b87e3124e 0xa2c2e88805115a)) (q (w 0x3ac1e682f10e4e 0x20f23f1c3cd13fa 0x334623b87271a3e 0x235c1e6871b1a5d) (w 0x1f8c42a883d19a2 0x33442a88a3b0e4e 0x1c9c6c3471b8e4e 0xf923f1c727115a)))))) (q (q (q (q (q (w 0x1a7c26e4cd180de 0x347e3c68125025e 0x230a714c2310cb5 0x3a7438d4ad195a2) (w 0x1f8e3f1872710aa 0x38e646b8ce11159 0x391623584650029 0xddc1b8812b092d)) (q (w 0xd3423b88230506 0x1f8e39388d70fc6 0x1f8c67087891159 0x1c6e39388d70e36) (w 0x1f8e2a686411601 0xd6c150811d0631 0x27443c6812f10ba 0x1604096871d1b1e))) (q (q (w 0x47634d88050bd2 0x28ea096c5db03b5 0xc66393871b14c2 0x1d841adc78d15d1) (w 0x18fa38dc55b0a36 0x59c66241f983f2 0x1c9e29d8c628c7f 0x1ba46bf863f1aca)) (q (w 0x3ac3b5463f915a 0x16e23b0c2f5028e 0x15f424a838f19b6 0x28ee2ed81b108ee) (w 0x2af47138e1b0d6d 0x156c28e8a3b117a 0x344065815909ea 0x231c14181b10bb6)))) (q (q (q (w 0xbec41388d110b2 0x54c4cd46b79a5a 0x1ade67086b69337 0x2ba608681531ca9) (w 0x33161d085f307c5 0x1ebc1d688a500f2 0x3a407184b5169a 0x229c1418ae901b2)) (q (w 0x1adc40c88b11096 0x11dc0a382fb1a5a 0x2dba35bc7610632 0x139e7238a2d09ce) (w 0xf3235bc6b71c71 0xf323b0c6b71cbe 0x386c1614a2d9626 0x1bfc705855a95d3))) (q (q (w 0x382c3b7860c99b7 0x116466d80dd0ab6 0x1836141865f08ba 0x156a6bfc78b06ed) (w 0x16b4306862f14da 0x336a306c4770506 0x147451d4a6d82b2 0x56406580d10ab6)) (q (w 0x18344614a3b89ea 0x56427a8b5d1476 0x28b442a80d10196 0x1adc34d83191172) (w 0x1d8441188771192 0x272451783f48c1b 0xfd640282ed053e 0x4742f489d113e9))))) (q (q (q (q (w 0x1ff4536411d8b02 0x13d40ac80cb01a2 0x215408e88c315ce 0x232443b860d07ea) (w 0xc6423b83cd0ec2 0x397c456411d8d6e 0x47635b83cd023a 0x16042f386410b81)) (q (w 0x47417d8c6e87eb 0x34c41b4147828e 0x4742a88cb68b83 0xd34093460d828e) (w 0x1ade1418e9d10aa 0x23d212ec25d0dc5 0x1adc41147618812 0x47430686e911ae))) (q (q (w 0x47618c8147079a 0xe120a3c3bb0fc5 0x220439a83a100e2 0x345408e407197c2) (w 0x1f3c1a287e0879b 0x34c41e460d8dca 0x246a18cc3cd0632 0x361a35bc11d03ae)) (q (w 0x230c0ac84f50e36 0x1adc03888b90ba6 0xa2c2e888050632 0x1e241e688ad023a) (w 0x1c61e68319023a 0x288208ec5e51031 0x1b343698dd706d2 0x12421b843f0abe)))) (q (q (q (w 0x11dc29184b3139e 0x13c42728c228517 0x11dc2598049111a 0x11dc29189cf0516) (w 0x28d462986d28093 0x122145c523139e 0xada024c5231792 0x34c1958975143e)) (q (w 0x380418cc0010ba2 0x1764706858105da 0xf3603880011912 0x1cb221bc5e5103d) (w 0xb421c84130a3a 0x125424b8561146e 0x161423b84f502b2 0x1c400084371912))) (q (w 0x1c6e2f2880e8d6f 0x1adc08e86e90f69 0x1cd66448def1bca 0x41e6867f05fe) (w 0x78980e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,1491011),(4,6789217039385266790492),(5,17114521813),(6,1805979735667294212),(8,127008694263955),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,468400752277233669),(24,62871669684270893737582734),(31,58829375463477),(32,1040445876421034153),(36,314467601165946973069240614965),(38,125908847091925),(43,77075810226505036154028182),(51,8560172057443156287570),(56,139096274690133),(66,67),(71,468430992873914404),(76,6241632277),(77,10847144917140509089798),(78,1013431976714305617),(79,761165517469425716),(80,468430992672546863),(82,7047444454062500708488),(89,619027450555899340452879679642),(90,101167352160418),(92,16912310364),(93,1135030813504905340),(94,68727664844853),(97,14295908557),(98,117661972979867),(107,5598172856964450364400384191070212),(111,76473781931089843005497376),(138,4161142801),(142,1008898683628757088),(143,14161494171),(145,109407246106646),(146,105015642783906),(147,4161142805),(150,463897152650002468),(151,102266259734690),(152,507921),(153,71335072983970160288530573),(157,69827176546359),(162,68723637919776),(163,140203236384913),(164,83016819294246),(171,436900847076114449),(178,1182075622925584638699248678375628351238979588),(179,1153045214430617760),(180,959367887847751827),(181,4685909891720273322016),(182,100616656650375),(193,468430991934283783),(196,10773348923201055662084),(197,10773389486384832880644),(207,810742502202318980),(208,1026924631305814181),(209,1026915284316102788),(210,1026919682362613892),(211,8523422683936004055175),(220,17614096554156082120619037040904036358),(221,10847144907794660253702),(222,10847144912193109417990),(232,819750800968704134),(233,1035923583082487942),(234,1035927981531652230),(241,6510051376),(242,391858251249393671),(243,69827377856572),(244,486445391383273513),(246,4685941425714160394281),(247,119989023840511190087385094),(248,33551491928950896100589612),(250,2251609936497372893390938420232236),(251,69826371108919),(252,311994441502579288907440308268),(259,7181500457),(260,3837314625581896466439),(261,51131451940912),(262,9445872513899271258321),(263,17614319690372888063741565640026431525),(267,855784544581083175),(270,9408965503957450809504),(272,119989097627488584571437060),(273,8523251547150365327510),(279,490925348289396781),(294,3837386693622704234528),(296,30239925592079),(298,5192928284428645675588068839227554),(301,1035927981732978822),(302,9445881514501053227183),(303,62870489056614781230874760),(308,67102983767830900373586054),(310,16040902799),(313,1144038015041675390),(317,17614380569784512709253006237297188882),(318,262474724200294771623815618598),(324,837766848812695697),(325,574473998380409084108373213239),(333,9371990951566763212966),(334,69827176153135),(341,100067639189659),(356,1008906931979452512),(357,1143994578895945854),(358,9298226474024447312005),(367,105014636109975),(380,16711590057),(385,12684083232),(386,55528894382125),(387,1135026966690889852),(389,441397847418920998),(391,138551150084251),(393,77380661420840224699170990),(394,1135030266031153362),(395,34087612186641),(396,8449626665801053020213),(401,1153061704621695138),(410,6510329873),(416,105016045502636),(424,2576128490155799620174094440783916),(426,8389492795),(427,76170886956403917052772485),(428,1148522920622260386),(429,9334881263145949929634),(434,77682818922109109355831460),(439,138548532445200),(442,569519521387192253015926259862),(445,80273342496835),(447,17614360255194815450199064448174727207),(449,1134990128218931324),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,14899929286),(458,1459221259950268420),(461,112713230590085),(469,29139809861649),(472,3837386691974577709063),(474,1468220762757849094),(475,1468229558850871302),(480,122060489285782),(485,1035945575865442438),(486,9334885767844685602901),(488,1062975419496824969),(489,14429716625),(496,572025879065829424),(501,9408965508355497230498),(502,1576329145255452749),(503,9371986422125726867606),(504,9445881514501254799550),(506,1148554809681158351),(507,1116992775226917014),(508,9187307307807158878344),(509,15053020595190753755202),(511,923326993851793540),(513,108314244677765),(514,932334193106534532),(516,554003234286264358),(517,986377388634980484),(518,572014334193680422),(519,119860593524899),(526,1035947774888738918),(532,9445872513899808006341),(539,92367097782377),(548,1153060607123661005),(576,14757800630218742456338),(582,114362498449541),(583,981902380739747986),(588,436900847075975229),(589,140754200355045),(594,77380587539282839456940213),(597,572010485164728400),(598,1044962122310951047),(613,1153061708313116847),(619,9187550532977523703905),(620,212945636320753039272520499204),(621,3557031953),(622,619038331847659695132846284983),(623,14429716616),(624,15369674899),(627,2150185501824539485899431522484228),(630,1148538315932745878),(638,2535563671855448907461402672087084),(639,9335097462319832473769),(649,1008927827197329615),(650,138553499295956),(652,959375034069352613),(662,2287666511357753499685),(674,9408843893572164190248),(679,53330475032593),(686,101165808402577),(690,1157548814259126422),(692,563007134804508708),(703,1026903737162039396),(705,15436906723),(707,69823915520285844989608071),(708,4501496501875354517541),(709,15100878998),(716,101166412382353),(717,140204444549345),(718,77380587629359780612243669),(720,8389484597),(728,2109620692289712716714784967737380),(729,6789226070776596316262),(736,1035926877187514389),(737,140204444147890),(766,6510256181),(771,572025878663045180),(772,470472529852408361108942168100),(773,12148088982),(774,631424987049926893848679612513),(784,13429788191944442740780),(788,1026921882258391190),(789,130307430383788),(790,138554371571884),(797,314470321470415540720478142508),(799,9408979024647776305248),(804,139654017630414),(805,131407076245678),(806,139654017433774),(808,572024230200721468),(811,490945691871838240),(814,14698602646),(843,77380661294707545201705110),(844,572014334193565737),(851,37782953708079925550268453),(852,8275537585286510760625446454632470),(859,1139503071211741269),(868,4058752127206894788649),(891,1751936540138848260),(892,53332018872340),(893,1769950938648330244),(894,136349576364152),(895,1787965337157812228),(896,17181909221),(897,1751958533056086060),(898,1823994134176776196),(899,3318039),(900,1842008532686258180),(901,945855437886111891),(902,1144013269855019029),(903,3318025),(904,3350793),(905,87970997739653),(906,69825498636355),(907,3350797),(909,819747499279196214),(910,1148545463832297679),(911,70126220762173494038659208),(912,3350805),(914,824256599484973119),(915,1153061707440578720),(916,572023680042401840),(917,3350807),(918,32040223973969267557703684),(919,3350811),(921,68725181661252),(922,626452369970413509916070961237),(923,981897982156111924),(924,12349513891),(925,12349415447),(927,3252519),(928,32040223973969267557703701),(930,140204712927415),(931,1769972931565568044),(932,15302320309),(933,1783483730447679532),(934,70126220825214540153864254),(935,1819512527466643500),(936,1842030525603495980),(937,14352044320389790793794),(938,14499618272979467206722),(939,14794766178158820032578),(940,55617339886213689806479454),(941,38085074311363111413989420),(942,1134987379641188476),(943,68723637919785),(944,4685968447862754230310),(945,57180980633648),(946,3252549),(947,3318085),(948,8560329705973257527431),(949,101167352160406),(951,3252551),(952,9298203974172413624516),(953,3318087),(955,14942340130748496445506),(956,224307217989731),(957,14610298737421724516418),(958,16913375373),(959,222108194734179),(960,105015844151461),(962,8389304373),(963,15053110685878018850874),(964,9334885759595529822293),(965,1819512527802261548),(966,1139514621721690274),(967,3318111),(968,1067480668794552456),(969,1008875592206434356),(970,99517144940577),(971,80273342496875),(972,756685010740740136),(973,307042076661112988414421516332),(975,1026900988382969956),(976,15101255864),(977,954843394345042004),(978,1134987379439861884),(979,1143994578694602878),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(983,1008886589873487968),(984,810728206269186100),(985,8560320698774472654984),(990,140204713124024),(991,9445881522747927412910),(998,1135030815786934396),(1002,8560320698774741164228),(1004,127556503273543),(1006,17181909175),(1008,6510067729),(1011,8449568160242750955580),(1012,99517144940689),(1014,136904768413865),(1016,3557179428),(1018,1153061705090981983),(1020,104465886945415),(1022,53332018831392),(1024,8389607509),(1025,139104932864183),(1028,1153061707440685216),(1033,3837377668281373466665),(1040,1148557008301703358),(1046,1139534415078375558),(1053,15100977321),(1057,70126147096801536703266948),(1058,1026921332502495392),(1065,572025877991931983),(1070,1117012568181407864),(1072,16711983287),(1074,3557163040),(1076,1116993323036344440),(1078,9445872513899271258316),(1079,1139536611954204834),(1080,83018967064646),(1081,1153060608130425045),(1082,810730399923077160),(1084,1116972980930379896),(1086,32989040254996),(1102,8523224525001905586323),(1109,31435797989182994966487072),(1115,981897982156128310),(1120,6510313552),(1125,47832917008403),(1127,1143993478645817377),(1129,8389115952),(1133,1035927977974374454),(1134,855785096552554646),(1135,69827377741886),(1136,51682885672982),(1137,563009333223923780),(1138,69825297276990),(1139,69825901346907),(1140,10738647185),(1141,140202162667727),(1142,3837386676579804168214),(1143,21103644531929143198848045331077283846),(1144,131401304367238),(1145,1071984270166614182),(1147,1153061708313116883),(1148,67623992074276),(1149,69825297047574),(1150,1013432525396541492),(1151,76473265944723366846775390),(1152,1153060608667254997),(1153,34088551882774),(1154,1153061709319864540),(1155,8389492821),(1156,14899929298),(1157,116558367064148),(1158,123709488226454),(1159,14295908485),(1160,123707407384712),(1161,495453140528439366),(1162,824253301151547554),(1163,311992929939422362203222278210),(1164,1148557008301703388),(1166,15100723336),(1167,9408979012007419617453),(1168,6641503475754548756532),(1169,544996034964226096),(1170,1148519072331514006),(1171,1148519072331612310),(1172,1062975421309026473),(1173,8560329705973257527465),(1174,1040457422433869993),(1175,1044962122311327910),(1176,127008023134358),(1177,981897982156013608),(1178,572017632124526614),(1179,139102516822221),(1180,101712879058984),(1181,1153061709319864508),(1182,68726724984891),(1183,101167352037439),(1184,69827176415287),(1185,8412724170455587283040),(1186,9445872500154704396328),(1187,14765695181),(1188,30240126828564),(1189,626473224678572532830096982048),(1190,140202162569366),(1191,16711614633),(1192,262470492037476332793191841836),(1193,12349218952),(1194,103366442524819),(1195,968383332164452484),(1196,14765711573),(1197,14315123785353289572356),(1198,77075810226508334890238102),(1199,12818186272),(1200,17114521810),(1201,963872030854643752),(1202,101708449873960),(1203,127557107761288),(1204,8389435477),(1205,101712006660136),(1206,101166412464278),(1207,118210789007510),(1208,127555698237603),(1209,36573732677505322381123604),(1210,47834460618772),(1211,125909182636167),(1212,123709488152726),(1213,69825498669118),(1214,950360688727212182),(1215,1139534415481462938),(1216,46733808001044),(1217,140754602959056),(1218,633901772789619494718582595652),(1219,14294868037),(1220,572010484828921878),(1221,10134519894),(1222,118209849516195),(1223,1143997327339405366),(1224,53332622827552),(1225,8389435484),(1226,69827377766453),(1227,4026867744),(1228,3689691126247949647876),(1229,88519209312297),(1230,1135012121807331506),(1231,68723033841696),(1232,101167351988359),(1233,68727664713781),(1234,69827377725500),(1235,1121512867863625780),(1236,136901613240372),(1237,1121512867863625782),(1238,69822679760934),(1239,454896551270432809),(1240,9127075863),(1241,32989040255012),(1242,9482765988851544113330),(1243,69827377741879),(1244,1044961022799683748),(1245,1153061709319880926),(1246,68010268698575905854128144),(1247,8043748802220791185540),(1248,3691372576),(1249,77380587633858430155210914),(1250,9187519004480523124904),(1251,9187519006129790566568),(1252,125906363785349),(1253,563007134804443172),(1254,101167352160420),(1255,572010484829143110),(1256,1139538264443338957),(1257,1139534964968611987),(1258,101167217918013),(1259,4058752127206357917734),(1260,34088551882790),(1261,3837386693623106936873),(1262,10134519862),(1263,3984965149814021595204),(1264,123709689569415),(1265,418872699906048006),(1266,71335183677961888196108370),(1267,3837377660034230853670),(1268,454892702644117542),(1269,1008909682771492918),(1270,9371986446864738533545),(1271,69827377856604),(1272,69822679785510),(1273,626461136084909589234153734276),(1275,53332018872373),(1276,1026920778988101686),(1277,32946955232168386186657838),(1278,15100993705),(1279,1148555905367113890),(1280,68723033899040),(1281,1044935730206638215),(1282,8389607469),(1283,68727664451629),(1284,4686036011750017957937),(1285,8523224525002509721750),(1286,69827176136751),(1287,68727664844892),(1288,7933045790088750907454),(1289,14430150852),(1290,563017029469773901),(1291,9298203974172413362340),(1292,846777897297813668),(1293,1040433780048076967),(1294,136901480063140),(1297,4612172464368527114300),(1298,68725651431484),(1299,563000536661000252),(1300,77078245444447684763852832),(1301,53332018757652),(1303,101167217918125),(1304,15101001864),(1305,69825297104947),(1306,572008833883758630),(1307,53332622876704),(1308,60151070112832410555760727),(1310,1148555359906652350),(1311,572025878663061559),(1312,1126024166354862227),(1313,16712007861),(1314,108308070047826),(1315,486445941139071012),(1316,499952891126595616),(1317,1153061709319880894),(1318,105007051751446),(1319,30240126844950),(1320,14295908445),(1321,8560320698775009263749),(1322,68727664902197),(1323,68725651243059),(1324,563000534983155732),(1325,125908847075461),(1326,9371909852130196578344),(1327,434193),(1328,53332153114644),(1329,53332153114677),(1330,136901479891080),(1331,16712007863),(1332,17282012711237326575327518455906025508),(1333,140200551743650),(1335,101165137272968),(1336,16711999657),(1337,46733271162933),(1338,68725181423666),(1339,122060220833942),(1340,53332488618001),(1341,124258908332187),(1342,113260906021007),(1343,12349415584),(1344,16711950505),(1345,32988100558865),(1346,6510313489),(1347,1013430876867526816),(1348,495453140528291910),(1349,14765695045),(1350,130299510718512),(1351,572016533283668015),(1352,9445872477612233072813),(1353,69827176489054),(1354,68725181661204),(1355,1044962122512515238),(1356,1121523316177813670),(1357,5172588922931881048809895034667170),(1358,9335097462317013967017),(1359,127008694296791),(1360,118210789040275),(1361,77078245444448234050519202),(1362,16711983288),(1363,60150848751903525773131908),(1364,17614218290707897049534109230584750124),(1365,139654017376430),(1366,572024779621326918),(1367,8781695141208258961583),(1368,16711999672),(1369,14294949957),(1370,101166278246535),(1371,77077802650529023699435670),(1372,572010485164728352),(1373,828761849185173637),(1374,1144051210187161700),(1375,1153045214430601376),(1376,1153060607928934560),(1377,1153060609605869629),(1378,1153045214095081632),(1379,12349341829),(1380,68727664844860),(1381,1040455769877504071),(1382,14295793757),(1383,136904701681848),(1384,74960190042182734035484774),(1385,846777897163235461),(1386,68723436593188),(1387,1035944471051493460),(1388,1044962122310688903),(1389,572024230133956655),(1390,124806919266468),(1391,1148541614467629206),(1392,138551150108844),(1393,71939646596761015184359593),(1394,1153061709117513791),(1395,463918595878346759),(1396,56826192044940165567029286),(1397,100617462079638),(1398,495453140528439334),(1399,1044962121102721159),(1400,1148541614467727510),(1401,34088820334630),(1402,262474119626695511910847709250),(1403,572016533284118576),(1404,1148555358832025663),(1405,1157548814124908680),(1406,468430992672481327),(1407,544992186539229222),(1408,1071978770998018193),(1409,11342708886),(1410,139103322153170),(1411,1153045214429700129),(1412,68725181661237),(1413,117112082342021),(1414,12349530272),(1415,138550679412790),(1416,138553900974141),(1417,17114259637),(1418,1130533264211607716),(1419,37782953658532082238308398),(1420,16711606441),(1421,69825901404198),(1422,1035926878865449012),(1423,4161011729),(1424,828761849185247365),(1425,1026919679208005684),(1426,1144039658134380649),(1427,1026920778719633462),(1428,1135032458745421929),(1429,63777626210742465494958226),(1430,8117526767465600696452),(1431,990909026882601092),(1432,824251100920053800),(1433,824257697989820468),(1434,2028451434957260068077355105665030),(1435,15503909011),(1436,563005482785480745),(1437,69825297080375),(1438,4612172464368527310884),(1439,130307430383781),(1440,2150190453584585897409895756611588),(1441,1153061709319749822),(1442,131398888128560),(1443,131407545172016),(1444,9445872497403912192181),(1445,752191854459879465),(1446,572013784303329321),(1447,15053020599039849799746),(1448,495452590638030889),(1449,7181500464),(1450,544996034964398118),(1451,4026794001),(1452,1135008823070654518),(1453,2028404387190916764624879892971526),(1454,136354743525417),(1455,53332421550148),(1456,69825498669088),(1457,572010485097603104),(1458,11342708759),(1459,16912310325),(1460,1153061709319692478),(1461,77380587534761641804365891),(1462,1013408883009814544),(1463,1819512527668027438),(1464,7674777876553801015436),(1465,139102651064525),(1466,140202162667718),(1467,3837386691973973729321),(1468,3837386693623241170985),(1469,936862535100989575),(1470,130307430326444),(1471,1117015317564457080),(1472,572014334193713222),(1473,69825901404230),(1474,69822679752751),(1475,247725470047715335),(1476,1144034165945630846),(1477,463926291520200745),(1478,130299510718544),(1479,127008962322565),(1480,7181500496),(1481,14899929223),(1482,810730955048255540),(1483,138553766772803),(1484,59380607868976),(1485,69827377799228),(1486,8389484636),(1487,563000534983155748),(1488,118211393142934),(1489,8389361723),(1490,69827176046639),(1491,1044934630695026821),(1492,9408979015306290381007),(1493,4464575992130506661895),(1494,3099395315889445421062),(1495,1153061709319749815),(1496,58830852235300),(1497,4685941425713019543593),(1498,30239858483222),(1499,68725651120160),(1500,4612154448320146350157),(1501,563007134804615245),(1502,468430992672219143),(1503,486445391383175204),(1504,3837386691975785865248),(1505,105007051849766),(1506,486445941273698372),(1507,9335065932723052249140),(1508,8523702366),(1509,8523595835),(1510,8121049129),(1511,130857387729111),(1512,468430992873545735),(1513,572024229395554336),(1514,563007134804353069),(1515,1004420926618452022),(1516,108312969494662),(1517,309517654655852341339720425522),(1518,1026940575633997924),(1519,69826236973103),(1521,127008023158934),(1522,12683968544),(1523,968378385771675814),(1524,118207567093831),(1525,743153319124181060),(1526,122060220555414),(1527,55528894308372),(1528,58830852235332),(1529,69826370846779),(1530,10738647173),(1531,69825901346871),(1532,109407715909714),(1533,138548599619708),(1534,68725181653069),(1535,1819512527466668073),(1536,981902380337037398),(1537,1148548762098712766),(1538,50583642480708),(1539,463926292258414633),(1540,67103315764164038528655398),(1541,122060219670551),(1542,1044962121573073032),(1543,8560325195776425787526),(1544,8389607521),(1545,122408425186410819356295234),(1546,119688342092277903713206338),(1547,1004420928631717972),(1548,7181320242),(1549,103366375415977),(1550,5704687666),(1551,563003286044188704),(1552,8389402718),(1554,138001058799780),(1555,70126220933327874010955926),(1556,127557107327109),(1557,8388976672),(1558,127008492937366),(1559,14430126287),(1560,1044949476047986823),(1561,70126220951332925597876358),(1562,127557309087877),(1563,8560316187478465282246),(1564,3837386668332997222436),(1565,15101001878),(1566,131407076245695),(1567,9445881522747927675086),(1568,122060220588167),(1569,8523395679379461947524),(1570,69827377872990),(1571,139654017458350),(1572,1013430876397756576),(1573,1468220762757849127),(1574,68726255427661),(1575,56628540227631),(1576,463901001544548359),(1578,34088887255057),(1579,130300517253180),(1580,140202431144134),(1581,1153058405884919860),(1582,5172564151737207253092909745405990),(1583,6510329941),(1584,8523726907),(1585,1153045214564835488),(1586,140752589545632),(1587,572016533284118608),(1588,138553834414213),(1589,69827377815646),(1590,68723168157716),(1591,139104932864184),(1592,32947065962167475334619174),(1593,140204444491960),(1594,563010433540988976),(1595,92369111253032),(1596,101166345355304),(1597,139103322153156),(1598,633901773896644844117984641221),(1599,563007134804508725),(1600,752161617890566214),(1601,15101255890),(1602,101167352135815),(1603,122060220809399),(1604,125355600846953),(1605,139648111247486),(1606,125906229469331),(1607,950348591616041092),(1608,53332488224785),(1609,77682892871240829436764310),(1610,12349218951),(1611,69825901346878),(1612,14429511775),(1613,1049447026616762533),(1614,12349341831),(1615,14429913248),(1616,574473698252265855907775185030),(1617,91812912316438),(1618,1010191112170141293344006373442),(1619,8412544059460740776068),(1620,1130507972356915350),(1621,1121526065091354820),(1622,118211795796118),(1623,127557309087889),(1624,1121527164602982497),(1625,69823915520293541906776200),(1626,4161241129),(1628,125908847075538),(1629,59380540940324),(1630,563003285842878496),(1631,69827377872958),(1632,52232909922324),(1633,544994935452770340),(1634,1121522214585303173),(1635,828762948696850579),(1636,68726255165481),(1637,98966113255440),(1638,68723033915428),(1639,959370087072440480),(1640,127557309087879),(1641,8523224517305122979973),(1642,60480119504937),(1643,140752589668572),(1644,549493036112338997),(1646,68726725247029),(1647,1228945),(1648,69825498636373),(1649,53330340872209),(1650,17614360195764928077432756408097587204),(1651,1148557009039925461),(1652,108314244595845),(1653,14765695109),(1654,6510067772),(1655,981901280825409620),(1656,17614360195764021198591594200123359236),(1657,17613609726801645310645872814238875652),(1658,9150404814659441131656),(1659,1148519072331612326),(1660,1031441423663079484),(1661,12349415574),(1662,1013431976714698897),(1663,123709958094993),(1664,139654017433777),(1665,8389402686),(1666,8389492828),(1667,15369674962),(1668,141303889002623),(1669,495453140125351953),(1670,59380607877161),(1671,959366236768223379),(1672,1148557009912316094),(1673,5704704053),(1674,2039977),(1675,47834460635158),(1676,69823015346224),(1677,17181712591),(1678,128106460807318),(1679,5132009243306983202271071965642914),(1680,17181909223),(1681,454893802491289620),(1682,15101001911),(1683,1062977070777794597),(1684,71335183677961894102401192),(1685,6509994032),(1686,16711999669),(1687,69822679785494),(1688,9445881521098660233422),(1689,69827176489015),(1690,69827377815607),(1691,1044962121103302792),(1692,69827377815614),(1693,127008962322567),(1694,12349415569),(1695,572013784035156023),(1696,69218862368687170989236274),(1697,9482765981703577469109),(1698,3557179412),(1699,3691421716),(1700,1040457421293019305),(1701,7674777876553801015432),(1702,10738647175),(1703,123707407540374),(1704,15089819494550180372486),(1705,123314344747336099095494722),(1706,262473513614020486333089488900),(1707,15369732309),(1708,14765695123),(1709,4026925073),(1710,127557309071529),(1711,123709958095056),(1712,563003285440069692),(1713,572023680378134576),(1714,9335169517714511872120),(1715,563017029805056045),(1716,122060220711095),(1717,69827377725493),(1718,563000534513369133),(1719,136349240860792),(1720,1468229559052197894),(1721,1008926177124515936),(1722,29140078370836),(1723,14610321265866765189166),(1724,118211594469559),(1725,121504558719036),(1726,1148541614467629239),(1727,14905446623357610328096),(1728,4021858639061556273222),(1729,454892702778163205),(1730,116010826244260),(1732,69824827482174),(1733,1148557009174143198),(1734,572013781216305193),(1735,9335097462319832539309),(1736,17181909173),(1737,15369691349),(1738,463901001544704022),(1739,1139548151658323985),(1740,2150158273189152981948456065581074),(1741,140754199961781),(1742,1148557008368713906),(1743,1135007723559043196),(1744,1134976383651856436),(1745,4464575966839121977352),(1746,311992929976338370547801489474),(1747,468429893161033796),(1748,81073589989720068),(1749,455617247499208736162250940498),(1750,47832447107091),(1751,1153061709319626942),(1752,77078245408419437501218966),(1753,14315123789751604518916),(1754,118209849327763),(1755,8818399452329718177942),(1756,1044961022799421573),(1757,123155436830816),(1758,77078245408419437031456918),(1759,1148557009912447198),(1760,57179973738535),(1761,2515291169097210980392989583048770),(1762,68727664771117),(1763,10256777048639016419346),(1764,122060220457095),(1765,122060220211335),(1766,139104932913377),(1767,69826371084375),(1768,572017629976780822),(1769,8560329705973257265287),(1770,2576128491667288936085707345477676),(1772,53332622811168),(1773,83019436843090),(1774,252559716987521837668862312452),(1775,1135008822265348150),(1776,262463237744553761983627837444),(1777,16711999671),(1778,1144006672785547369),(1779,752170963739402341),(1780,3800484171886811750438),(1781,2028404386586195586886435954900998),(1782,262460819745340580137078677510),(1783,92369916469353),(1784,1026943868463816800),(1785,14905446626106859135008),(1786,4058752127205888016406),(1787,122060220588179),(1788,454892702778335252),(1789,995408230879887496),(1790,631419546256495266526410383522),(1791,1071983716921057446),(1792,810740300024455220),(1793,122060220399751),(1794,572024230133956687),(1795,12685050031),(1796,8560329705974398263431),(1797,119687567288493311217205314),(1798,1035920281392980070),(1799,1153061709319880911),(1800,1035953266741813348),(1801,9335083949869669654692),(1802,69823015346208),(1803,9740317738225044078596),(1804,71335183677961894102442152),(1806,463904850171043881),(1807,12819111996),(1808,68726725271643),(1809,101167352135846),(1810,12282232968),(1811,140754200338616),(1812,495453137709432877),(1813,1499281),(1814,454896551404675113),(1815,1187863),(1816,68726724976693),(1817,3837377660034230853640),(1818,4827785482278566801817606686490711),(1819,1062977070778040357),(1821,9335174021313266614324),(1822,16711606432),(1823,423386199232012307),(1824,136901479891094),(1825,262463237855265752722788368388),(1826,123709689569413),(1827,454893802491338793),(1828,136901614280758),(1829,968375087236645000),(1830,2150158270771006118243477641109550),(1831,8389115949),(1832,1026921332502495364),(1833,270245118056177705),(1834,69822679744544),(1835,495453138984509485),(1836,6510067760),(1837,69825498374192),(1838,262470492037476332793191866412),(1840,123707407655048),(1841,12148088992),(1842,140204713124072),(1843,3800484172986658979881),(1844,140204713124069),(1845,4685909891720339972103),(1846,8191322743814277611670),(1847,8486258948469089034280),(1849,6510190624),(1850,104465954168998),(1851,104465886945446),(1852,2150190453584401461496005454520324),(1853,262474118076930293647676858374),(1854,15101255893),(1855,75264081699521383719772214),(1856,571987392802971689),(1857,97318457409577),(1859,1319612968828518444),(1860,11878776864),(1861,12349145121),(1862,68726725238869),(1864,1004372540053184550),(1865,12818284576),(1866,563017031013433421),(1868,1819524075560099884),(1869,100617461956758),(1871,4685968447862754295870),(1872,4161241105),(1873,12752183477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed628385330ae5 0x57c3da85e51289 0x138c35a89e48fc7 0x22362328c489103) (w 0x24cc29981311379 0x1f8c44085e5111a 0xa2c08e87e382be 0xf3438d8789069a)) (q (w 0x1764706858113a2 0x42e884771912 0xd3414543cd80e2 0x220633c82e28f13) (w 0x322447ac5810631 0x1c400085d91c1a 0x246e03880011c02 0x9ac1d688710445))) (q (q (w 0x17440e58aaf0b96 0xe1a111c5810002 0x1cd400048718786 0x347a39ac91b00e2) (w 0x37bc24884a90446 0x160448d8d8f079a 0x174464485d91c1a 0x1f8a48dc0710002)) (q (w 0x47448d871b069a 0x16044e887350d6e 0x11dc64485d91c1a 0x1ade03880010ba2) (w 0x1cd645e85d5118d 0x1b4a3f1c943114d 0x19e431782e9068a 0xeb406c85cb0b9a)))) (q (q (q (w 0x246e29189cf0966 0x1e2641487891065 0x250e3fb85d50ff5 0x38424dec5d112e1) (w 0x19c436049cf8bbe 0x80c119891493cb 0x71c04185d10e3e 0x417889bd139e)) (q (w 0x48a48ac6b700e2 0xe3459a83e301b6 0x11dc4ba897303ca 0x2c8c14980010ba2) (w 0x2c9c04286b70106 0x48e0388001122a 0x1f6248ac0d91a9d 0x17444ba8d17071a))) (q (q (w 0x37c448a87d98002 0x20c09182f714c2 0x48e35b80710002 0xb8433c82a51bf9) (w 0x1fda48ac1c706b2 0x34c59149738bbe 0x48e09180710002 0x345c1bc80d90f29)) (q (w 0x37fc1d682bf0636 0x80c137826115c6 0xd6c108821b0386 0x20c4b9812305ee) (w 0x1c400085d1139e 0x12446341238d6e 0x20da024c0010bb2 0x16cc48a47958bb2))))) (q (q (q (q (w 0x88c68b89ed01b2 0xeb42d680010ba2 0x17442c084ff1a92 0xbc409180710002) (w 0xd1474442238d6e 0x6440a98881040a 0xbc402b896d09fe 0x25c4091808301d6)) (q (w 0xbc403880010ba2 0x21416380490d6e 0x1c400082230f2a 0x15e2ec88a68093) (w 0x1c400082230092 0xaa4520801e8093 0x274438e8d3b0f62 0x210434d8dfd171e))) (q (q (w 0x12423b87db0f12 0x48c35b858109fe 0xc6403880010ba2 0x12603881230b02) (w 0x1243ca8a6300ad 0x1f62024c0710002 0x1adc17880830e76 0x17642e0405780e2)) (q (w 0x1c4000822300ae 0x1c447a812280af 0xaa60748b948447 0x88c5c7815f1606) (w 0x12602481230d6e 0x236a111c0d91a5d 0x402487951a26 0x21ba024c07100ae)))) (q (q (q (w 0xbdc54e405782ea 0x1adc03880010ba2 0xdda024c0490246 0x132425840719d32) (w 0x48e3b987771ae2 0xc662b9844911f9 0x31ea0dec0430379 0x11a42b84449873a)) (q (w 0x142428889328b67 0x5cc0b882e48b83 0x239421f81f48d6f 0x12cc25b893508fa) (w 0x7d62918bcb1bb2 0x10fe307864f11fd 0x1cee29e8095029d 0x1e26283850f19dd))) (q (q (w 0x1f662c085e91371 0x21be284851110b9 0x294a440c27f1d31 0x28e247ac581032e) (w 0xd1431785cd11e6 0x246c33288e50d9a 0xe1c49548f38a46 0xcbc3a748fd8716)) (q (w 0x22041bc48ff863e 0x1a54268488186e6 0x952268c52708fa 0x95634d86e90a7e) (w 0xb8248dc2950565 0x18bc1a285cf0cf2 0x12dc49a88e5075a 0x11c41f3492b8966)))))) (q (q (q (q (q (w 0x10444a84935873a 0x148c472828a92db 0xb5402584b68517 0x7c1c244b781ba) (w 0xea41d1840f0036 0x23ce0e388f2937b 0x27b60bf817902c9 0x2204141832f00e1)) (q (w 0xc0e1a2830280e3 0xb1c002829313d9 0x27d612b8a8c93db 0x2541dd846708a9) (w 0x1424288873688ab 0xe401a80a6943f 0xa0c13b8ddc8073 0x34bc68c89f101ba))) (q (q (w 0x173c0f585c69443 0x2e140ec81ba83d7 0x1cf419581270562 0xd3414980850df6) (w 0x11fc71f412793e2 0x28e61418d2a945b 0x12c251dc4571a19 0xbc41f74a419596)) (q (w 0xdc4075872487df 0x1e641c4828302e2 0x1eda392c32b0cf6 0x2272530c283050e) (w 0x1f1244ec2f101ca 0x3243824a63963e 0x1c940af8d4c94db 0x143407589fd19d6)))) (q (q (q (w 0x1f12392cb05090e 0xa0c432815519be 0x3ac1f78819151b 0x290436943ef8e4a) (w 0xd448e472591ca 0x31ec58284870f62 0x29060a98d4c91cb 0x25941a2828306ee)) (q (w 0x23940e78c8505d2 0x20cc1638b050cf6 0x1eaa1f7c0eb07de 0x162c17f48e59a8e) (w 0x1e9a2c5cc3b07de 0xbfa54ec7ab1a5e 0x54089844703d6 0x15c42108a9d006a))) (q (q (w 0x12cc25a851b075a 0x31ec06c850d02be 0x1214243867708ea 0x111c00d4035960a) (w 0x3a401a41eb8842 0x1ec201ac58b07de 0x143407180e919d6 0x288201ac58b006a)) (q (w 0x36c195887d019e 0x2142d6858b9a5e 0x93c3a84a219162 0x36b44658a2d0d52) (w 0x348c477847f01b6 0x252443e822d0526 0x8b406e8b86845b 0x2884425422d8526))))) (q (q (q (q (w 0xd61f780351066 0xfbe0bf8a47135d 0x39da23fca8b1025 0xac09346a9838e) (w 0x23be149887d0562 0x288606480cf0e09 0xcac71e8d191095 0x291e53888190506)) (q (w 0x2064545c28310c9 0x22c4523815314e2 0xd601a8dcd1066 0x5b408480770f45) (w 0x27a20b6c2f1113a 0xba210bc9af042e 0x77c3d181a9054e 0x42c030807300d2))) (q (q (w 0x17941bc81550f82 0x20541418371068a 0x20bc075832b02da 0x1a60248035111e) (w 0x224c6978b651029 0x94093416d8092 0x5b42f28283045a 0x23bc18e888b010a)) (q (w 0xd344658d2f01ba 0x211c02485ad1126 0xd4447882f00d2 0xd4442815f0092) (w 0xcac4d740698092 0x20541498887024f 0x1bb453889ab0936 0x20bc442806918de)))) (q (q (q (w 0x360a034c049006a 0xa5c5d6416d819e 0x121424f422d856e 0x24924d5c50911df) (w 0x11d42504a4781d6 0x121433e4a9d8966 0x2b2e0b98175081e 0xa4c0f48ac3135d)) (q (w 0x21b421584a683d3 0x127a561c69b120a 0xec1604ae38ce6 0xa7c1768e5118f6) (w 0x14242888d7296cb 0x7341e385ce970f 0x8344c141cd8c8a 0x2e56232856e878f))) (q (q (w 0x16725d6c46b0add 0x103c1c4459d8a1a 0x2ea629d8ba897c3 0x1c1213ec1b104f9) (w 0xa5c0168bff0412 0x204c15b866d052a 0x178c0bf8bb1135e 0x5fc5d8827c9847)) (q (w 0xcac611886484fb 0x91c47f4bb182b2 0x308e47f8df2848f 0xd2c624c27106ed) (w 0x5744224c539846 0x32de47f8378908b 0x12840858487191d 0x38c1c24cdb99d6))))))) (q (q (q (q (q (q (w 0x33ac66d84a701d2 0x34ee6758e509a3f 0x7665df81d916a9 0x31225aacbff196d) (w 0x9040184c49869e 0x6f40ed40ab8156 0x358c31881d8837b 0x11d45fc83de83b3)) (q (w 0x10ac5fcc93700fe 0x298434d890510da 0x157c22b8379104e 0x32de28d86e090db) (w 0xa0c413886d0d36 0xc6c1b9834506f2 0xd1c407486d82b2 0x9fc22e8baf12a2))) (q (q (w 0x92c408881f104e 0x146c290851d0506 0xde41b9855b0ac2 0x21b427181590636) (w 0x194c6e7877690db 0x37640b583791102 0x148c5e487150abe 0x21b618d886d02b2)) (q (w 0xddc1b9827711fd 0x117440787770f16 0x156c2b08baf0a3a 0x10d411281590a9a) (w 0x10b427185c10c56 0x204434d893b0d82 0x11f47354881903e 0x7d474c89510246)))) (q (q (q (w 0x38d40e5812f044a 0xd14317881d101e 0x1b443668a931282 0x2f7c33a868d0d3e) (w 0x10fc0b586c113ca 0x156c2af8dd909c6 0x2f2c40f87d71022 0x22044138a5d02b2)) (q (w 0x23fa091cc890952 0x21fc12b84e90eee 0x1b04307869b0cb6 0x376427184590d8a) (w 0xde45e6855b0abe 0x2d520fac28306ee 0x21fc22e82570eee 0x183c34d8d0d0cb6))) (q (q (w 0xa0c5e686c50d82 0x1ddc3c58828887f 0x11f6420882b175e 0x24ec3e9884510b1) (w 0x1e2c12b865b0c1e 0xa0c5b5877712a2 0x117451c847d08c2 0x2f3428d85210a3a)) (q (w 0x1b4612b865a88fb 0x11f243fc79b12a2 0x138c2b08301065e 0x7d4290851d087e) (w 0xa0c1bc83770602 0x7d60ac81231912 0x37640388b610eed 0x48c2af816b00e3))))) (q (q (q (q (w 0x7d42918bc90e2a 0xa32091c86d02b2 0x1fc1ef41f5846a 0x11f603f83e6887f) (w 0x36aa021c0431b51 0x376a38aca930cca 0x2b8c360486d88ea 0x148c1ce855b09c6)) (q (w 0x27960e6801a9103 0x37d2571c1b10819 0xef44994b558362 0x2fe44d5879907be) (w 0xe742708ceb00fe 0x156c2af84e308ae 0xdcc1a28cb716d7 0x209c34d837914c2))) (q (q (w 0x29825d7c31b0246 0x148c4cb837916d6 0x48c4cb8baf0636 0x202c68f4b6b8636) (w 0x2fe60d4840c975f 0x9725b5c15916d5 0xc212ec28d04c2 0x158422b825d02ba)) (q (w 0x1edc0ac854d012a 0x189431184e30b82 0x1a6c49d86c11b2e 0x1fd42ad4031904e) (w 0x1b0430784e30cb6 0x21fa12ec69b1276 0x1584290851d08ba 0x210425284e30ab6)))) (q (q (q (w 0x16143528a39065e 0xd1412e8301179a 0x265c1bb80850506 0x48c01881590506) (w 0x1c742e0403196d6 0x1a6c70686c10b02 0x17442f28de50bb2 0xc65b581230062)) (q (w 0x2dac01881591101 0x18bc52540318246 0xa0c482860f0cb6 0x48c6d78b868247) (w 0x20641418371068a 0x22c418d8031023a 0x6cc38441238062 0x35d40ed80c9019e))) (q (q (w 0x105c1fd879b02f2 0x18c46b18dcf0cbe 0x211410b883284bb 0xdc4425834501d6) (w 0xde40aa87c51a32 0xa3640c8283114a 0xc4091831b1aae 0x11140fa80aa8c4b)) (q (w 0x3ac422814f1c0e 0x34641b8884b068a 0x54c0aa87c5012a 0x2064141831b06f2) (w 0x7d601a88a68157 0x218c352883304ba 0xa0c363811d1152 0x2ac2c284351032)))))) (q (q (q (q (q (w 0x48c3128511170e 0x3ac74d40ab8062 0x34641bc884b02a6 0xc6c09182830156) (w 0x1f12055c0311032 0x48e0a9815516e2 0x18961bb83451b5d 0xa0c32d862f1c1d)) (q (w 0x24ec307811d1032 0x22c434d86c1170e 0x7d23fac0310156 0xa5414b802d1682) (w 0x26bc40982b70c2a 0xab4454886307de 0x173a14bc17f13d2 0xd21f7c6710776))) (q (q (w 0x21163fa86c70062 0x1fd4363832b052d 0xc408e88190506 0x37542098984852f) (w 0x21fe360868d1282 0x343443f82ed1095 0x183c197831f17be 0x218c362828d1692)) (q (w 0x20643fa80ab1152 0x229414b8833023a 0x115c091428d8062 0x18ac6868239048a) (w 0x6a41f741238c1e 0x1b3c0bb862f03b6 0x1afc33a868d0586 0x2d341bb88a70246)))) (q (q (q (w 0x229440c8283069a 0xfbe17680b48247 0x14445c381231096 0x229414b8833051a) (w 0x1fd4055811d0fe6 0x358c0fa41238062 0xa0c3fa86c70c1e 0x7d601882ad1032)) (q (w 0x10d4422825d114d 0xab40fa86c5170e 0x47445488630d4a 0x206414187f50156) (w 0x7d609185850062 0x1f141ce83bb087d 0x229c22b837702aa 0xd341418d0d1ac6))) (q (q (w 0x53a12ec9eb0c1e 0x1f14052809701c6 0x554030851b080a 0x7844a081cd02a6) (w 0x1fcc0f688a706ee 0xb243044097869a 0x22c04b884b024a 0x5dc0cc819d025e)) (q (w 0x19d4346869f0586 0x2e1c12e86bf0ce2 0x7d441984a50a22 0x1fd4055811d0fe6) (w 0x48c01888190506 0x1f5c0ae8d1e8063 0x25e34d8d970f6e 0xde41b9827f0f15))))) (q (q (q (q (w 0x209c6448096814b 0x1544018867f1a12 0x203c1a588fe812f 0x9bc075837906ee) (w 0x1fc04a80ad0216 0x11743db877702ba 0x147422b8c891b2e 0x17042ad8561086a)) (q (w 0xc404b84e30d66 0x56440f88110aa2 0x12844368cda812f 0x26bc11688128157) (w 0xebc489411d82fe 0x5ac2af41238c66 0x1b0c4fa895082d7 0xcbc18f83770d36))) (q (q (w 0x2f3422c86f30636 0x138c27489970506 0x5646ec855b0abe 0x178c2a880310cfe) (w 0x347a0e6c085012e 0x2f2446841f582a6 0x5642f180de845b 0x45c06b40df8d36)) (q (w 0x6040328087000e 0x23fc12781db03be 0x1c8438b832f063e 0xddc3bb872f0e22) (w 0x118422e8b4f132e 0x2f3406f85530506 0x1240ac8bb10de6 0x178c2a880310cfe)))) (q (q (q (w 0x14742908085012e 0x9e41bc4007839a 0x1e2c42640d7865e 0x13a469d80df8eee) (w 0x45e43388b509c6 0x156c28e8b1301bd 0x56443388b5022e 0xc6c197894b08b2)) (q (w 0x28e44cb8377106a 0x19fc379869b02b2 0x1c14185510062 0x2302003cc89012e) (w 0x1c22e8d0d083e 0xf9a003c0971912 0x1ad46ab40978bd2 0x38341ce85810b46))) (q (q (w 0x119c49940df8ba2 0x119c5c4411788da 0x13a42ad41cd88da 0x1e6c368425d8a3a) (w 0x1bc2308020851b 0x12c41d683df00fe 0x115c6758cb908ea 0xe742ad855f09c6)) (q (w 0x6d412c429789c2 0x23fc3c581f104ee 0x294046832f063e 0x87440e880f0306) (w 0x45c38c83e70bd2 0x1ddc3aa807f02ba 0x236042881f0f6e 0xddc197828d11fd)))))))) (q (q (q (q (q (q (q (w 0x2f3414189970eee 0x1a6c7398d97011a 0xa5c28d85210de6 0x1a9412e839d1356) (w 0x16142a880310cfe 0x17a046c085000e 0x564046405f839e 0xa360d48a4c811b)) (q (w 0x37a14bc2ed0ed5 0x1c2a880310bb2 0x4a443e4007811a 0x18c46e7408d8256) (w 0x37ac5f8874e81bf 0x92c11383470e0a 0xde41b989e30056 0xcac149887d0562))) (q (q (w 0x1c0eb8293096e 0x4ae516855b010a 0x91e1ad82470149 0x2ac53f82f70fb5) (w 0x2944e088fe8157 0x91a21fc7770593 0x1f2c17b87770e72 0x57422c84610f72)) (q (w 0x214003825d0156 0x156c2718dd90abe 0x5743dd40ab8256 0x364085810f05e2) (w 0x2ac2308083153a 0x1c2af855b09c6 0x33c43e40ab82b2 0x17dc1f3412b8656)))) (q (q (q (w 0x882123c39d0106 0x23fc052422181b6 0x12de1b086a8894b 0x2742274c4671a6d) (w 0x89c3a846098cee 0xac41fd834b068e 0x219419584f906e6 0x14840428b910526)) (q (w 0x18ae2b080ab0a3a 0x22d401f898717e1 0xd1c113845d12a2 0xcac1b982b10696) (w 0xfe149808510ca 0x19c63bb8b6f0149 0x18ac22b8247007d 0x2ac28e8521000e))) (q (q (w 0xbdc69e403f82b2 0x10fa315c8390f96 0x365c315869f9ce6 0x14742908085000e) (w 0x56401f869b0156 0x18ae0ac869e807f 0x148c042803f11a2 0xfe055851d0a42)) (q (w 0x1aa617880eb021d 0x347c04384e30269 0xc2415982b10056 0x25440ae8717052a) (w 0x39cc13f87bb07f6 0x1aa442887df1b2e 0x219419583730496 0x1484041869b010a))))) (q (q (q (q (w 0x1c055803f0a3a 0x128c33d8b20810f 0x2774075839f1052 0x21c4b28083021e) (w 0xfc00381d702b2 0x4d604186a8810f 0x148c01f808710b2 0x352a01fc0070156)) (q (w 0x97434f408788ce 0x1d0a055c2c7000a 0x17dc4dc43098ee6 0xe7443883e28d3f) (w 0x1aa647a808309c2 0x19c2368c5d9007d 0x1074290851d0822 0xf8c4d584430abe))) (q (q (w 0x91c1ce89c108ae 0x20dc45f89cf0106 0xfc2e88007109e 0xf0c5964671800a) (w 0x20c67583e507ce 0x138c12385d112e6 0x1c2af855b08ae 0x22d40554717807e)) (q (w 0x2ae01f8b270bbe 0x1aa63ec816f0d51 0x1c38b85210156 0x1b44338803f0ba2) (w 0xf0c07183868157 0x2e9c10182610b9a 0x20c1ad810f0386 0x273c4b9867185ee)))) (q (q (q (w 0x1b4601f85d1000e 0x1b440ca80570d3d 0x24da02bc0ab000e 0x110c1e5801b0c12) (w 0x20c12389ab07c6 0x17444e780ab873a 0x15e0ac80568c13 0x1822368c0150711)) (q (w 0x182601f80070952 0x63c48a88f31649 0x20c0d3871f11fa 0x1c178889d0ce2) (w 0x25cc30480570ba2 0x174430486a9007e 0x1462003c007007e 0xbb41608d43145e))) (q (q (w 0x1ba4561403f853e 0x57c68f40578a1a 0x1c40c850d0fae 0x2efc20d811c8a33) (w 0x18260bf8b8b0656 0x36a438281551845 0x2bf46d681db004e 0xfc42581b11b46)) (q (w 0x2eac14186091066 0x176402488a50afa 0x146401888a910c6 0x87467a403f800e) (w 0x5543e2854d00fe 0x19fc419886502a6 0x6c433d8ae88c13 0x1bcc30489eb0946)))))) (q (q (q (q (q (w 0x2e1c35c86b30506 0x19fc01f839d1aae 0x1c01885190bb2 0x18264f08cd0807f) (w 0xdfa359c873007d 0x2e0c1a48aed1b9e 0xdc40a98baf0c62 0x184c361831b06f2)) (q (w 0xe345e2860f0c2a 0x14342508c7b0ce6 0x17645e682830dd2 0x2f721bfc519007e) (w 0x27841cb8cd1077a 0x12845978c7b090a 0x1acc1bf87f719d6 0x19fc2fd803f0a1a))) (q (q (w 0xf9c02983dc86ff 0xfc224837e80a7 0x33441de841c807f 0x20b4242839713c2) (w 0x17ec3fd8b0518f6 0x1c01f88a70cfe 0xfc00388a70892 0x370430981b8807f)) (q (w 0x26c416941b98cb2 0x324382878b014a 0xdfe195812b10fa 0x14664548293060a) (w 0x2e1c323854d0995 0x20cc17b835b1586 0x2143f980830a32 0x1f8c4528183007e)))) (q (q (q (w 0x12bc6e8435b800e 0x2e0c1a686d30997 0x22941ad88b10c62 0x1fcc191435b800e) (w 0x387a191c0071096 0x44441985198656 0x6a404187491cee 0x22c431880eb15da)) (q (w 0xd6c42582f10646 0x1c3f188a5007e 0xc14041837e8647 0x60c04288a90526) (w 0xb021adc007114a 0xe342ca817706ca 0xd6c41982f71a86 0xd6e00388a50afa))) (q (q (w 0xc8c1ad81351095 0x4d601f80070fc6 0x1d2c382822118a1 0x325a191c3470f16) (w 0xd346978b83095e 0xd6e286815f175e 0xd965c184cb192d 0xdfe1a6883b1081)) (q (w 0x54c0b18b1f0fa5 0xd92265c8411cc6 0xdfc265883b163a 0x4d401f805706b6) (w 0x198c25785b486b7 0xd346e886cf0da6 0x15c45e863106cb 0x21621adc13506b6))))) (q (q (q (q (w 0x4d401f805713fa 0x89c6b1437f86b6 0xecc4fd85b11bda 0x2e0c0918aed1b9e) (w 0x27f42be88510c62 0x132e0eb8349069e 0xecc28d809d0371 0x48c0af8aed1b9e)) (q (w 0x21443188b83192e 0x14340eb84cb13fa 0x2744fe884c813b 0x6e613f8d62813b) (w 0xfc1ad809d06fd 0x2764e78135010a 0x12a409ac5f70155 0x358a04ec03f013a))) (q (q (w 0x8be13f8329045e 0x1c4538057118d 0x21ac2c5435b813a 0x27f4427437f813a) (w 0x1c453835b06fe 0x20da1adc09d007e 0x229c01f835b1076 0xfc09a8007013a)) (q (w 0x19e4619403f8952 0x5fc14987f0813b 0xd6e00388a5026b 0xc6c35c81f506f1) (w 0xe345f582c283eb 0x1284253860f0cf6 0x4543e2437f8d86 0x15343728b01068a)))) (q (q (q (w 0xdfc5c386410776 0xa0c01f87f303ea 0x22c434d835b1066 0x1c40c88a50062) (w 0x3ac1958216822b 0x212c14188a506c2 0x206445881150f26 0x34240184115800e)) (q (w 0x1a208ac1150cfe 0x13a45c341f58d8e 0x54c0aa8d1f0f8a 0x37465142178fe6) (w 0x294137870503fe 0x17c4041821710ca 0xfc08a88a910c6 0x5dc43e80c90256))) (q (q (w 0x20cc19582930562 0x12dc42540a5800e 0x22c401f8115014a 0x1c01f81f5000e) (w 0x1fcc2f88670814b 0x29408a803f000e 0xf1a052c0071be2 0x1c01a869b0dd2)) (q (w 0x1e052803f0a1a 0xd633b85f10959 0x2b2a08ac3c30c11 0x4545978c330776) (w 0x128424286770ce6 0x2cfc161411599d6 0x27943c6412b8d86 0x54c2b841f5905a))))))) (q (q (q (q (q (q (w 0x173c141845106f2 0x7d40b887d71596 0xf3c1ea812b0636 0x19dc2428397022a) (w 0x2d9463d86730cf6 0x1c286803f0942 0x13444a84115814a 0x7d617b87388257)) (q (w 0x4545828035105a 0x1e052803f000e 0xd60ce83a90b51 0x11246ab86b50061) (w 0x1aa42c0839d0b46 0x1e003803f0bd2 0x203a018c34912a1 0xac201fc827069a))) (q (q (w 0x1cf40c38747063a 0x37418281bb1bba 0xa4c4ec88cb05a6 0x456226864a814b) (w 0x32a426182670b8a 0x6ee37086e30ce6 0x12ea10bc0f31261 0x24b445a435b8a6e)) (q (w 0x172a1bfc4370bbe 0x1a121e3c3bf0be2 0xbce2f782f31926 0x2b3c4668cc91169) (w 0xbcc40f82f50f7a 0x214407e88d110a2 0x20e41778ab085e7 0xbce44d885105e6)))) (q (q (q (w 0xdfc103892d103d 0x22fc17988c9116a 0x1021bfc8511136 0x22fc5c88457077e) (w 0x81c40f8bf1071a 0x2322020c37f1136 0xdfc45f82f30bbe 0x1e408740418082)) (q (w 0xdfe0d485bc85e7 0x16d21eac4f30d5d 0x177410344378bba 0x214417a896b1192) (w 0x39b41d6837e840f 0x3cc30186010982 0x234402082070a96 0x12f2020c89b10a2))) (q (q (w 0x3cc171867b0a36 0x1b3a103c6c7045a 0x18043028207068a 0x8b60ad8a82840f) (w 0x21441038bcd12d5 0xa0c2fc881e840f 0x1b4a1bfc5d116a6 0xb9c73683450a36)) (q (w 0xdfe1bf8a668893 0x21441bf82071191 0x171a020c89b0082 0xa0c0f142078bda) (w 0xdfe01381da83c7 0x12b626083bf106d 0x203425bc33303c5 0x32d2265c2fb05fa))))) (q (q (q (q (w 0x20cc3758841069a 0x20344d483330996 0x132e17d82fd107e 0x32d2268c1ab19e5) (w 0x162e26584e98656 0x206c15885811c6d 0x1a3c52a8ac90c1e 0x1bac4138d35103a)) (q (w 0xbf42c588251032 0x132c149832b0d02 0xfc2cd88188b17 0xa4c4f682b08b7b) (w 0xd1c06480cf0c07 0x180c44a46098696 0x32406788850016 0x22a41a3834b01a6))) (q (q (w 0x191e1ce8caa8c07 0xcac2cd86030565 0x162c2de84cb0526 0x180e17e868105ea) (w 0x19c624285050941 0x228a342c1770561 0xacc44986091cfa 0xd344688293183a)) (q (w 0x16ce29e85b28d53 0x16f430186a91161 0x1a0417e858b069a 0x162e265832b05ea) (w 0x1e144238d7b1aad 0x215c664884d0656 0x212c3758859101e 0x132c17a82fd0b16)))) (q (q (q (w 0x18442f0865a8b17 0x76c73c82b08b7b 0x1a7465c820c8c07 0x4dc1e046a98a0e) (w 0x1ace283857312fe 0x1aa644784850d51 0x1aa402486b3113d 0x832354c5070ade)) (q (w 0x1aa434e85070e02 0x1b02354c5070ade 0x1c3e0828717ca 0x1ace283869d0092) (w 0xf0438bcb570f85 0x5840a986a90d66 0x1b042b981370636 0x1c5a09bc69d0a0e))) (q (q (w 0x1b0418d813712fe 0x54c35486b30d3a 0x4de283857302c2 0xba2354c1550755) (w 0x12441846b380ba 0x1243d14717905e 0x8f46944719800e 0x30d41c4423d8b4a)) (q (w 0x1c8629a8c628e3f 0x1cbe600804919dd 0x12ec39cc6770b9d 0x169c33b84ba8e7b) (w 0x1d2629781368e87 0x1dae29286370da5 0x1f2e07f80f90709 0x1f7e19883211ba9)))))) (q (q (q (q (q (w 0x1f8e5db8ba30e95 0x1bca3f8c5371041 0x1b1636286c30d36 0x129c25184d50a2d) (w 0x1fd603f87b889ab 0x2842409c3371ca5 0x30a410c6730d1a 0x4641a1483b8cf6)) (q (w 0x8208cc0e31a1e 0x5641bc88e90502 0x82422c0ed0636 0x54c0ae88519506) (w 0x1e643d4831b108a 0x21240248846908b 0x1d443ce862090cf 0xbd43f580b48c43))) (q (q (w 0x1e762f385a6816b 0x2c5a435c861110d 0x220a436c6930d22 0xcb41b8437586ea) (w 0xd145fc82e690e3 0xdd243fc5db0da6 0x2b5c43f851b0a46 0x200c3de88851126)) (q (w 0x222417a87eb1122 0xdd658c88151bc6 0x20541ba8cc910d5 0x3ac05a882f1632) (w 0x280c03b88fc816b 0x227417881c70402 0x124003888486eb 0x5c40ba85ca90d7)))) (q (q (q (w 0x22063f783bf10ff 0x22762a385410e6d 0x23ce41880070e2d 0x5ec5df822b03b5) (w 0x5d40b885ce91eb 0x332450b87f691fb 0x5bc1098e65100e 0xa3a482c5f302ea)) (q (w 0x84c0fe8ca100fa 0x8640b8816f0032 0x1fdc2f38a16925b 0x5bc10986a51992) (w 0x277435b493b82ea 0x4c00e87ab05ea 0xbec16046b78032 0x24b24a5c16f02e6))) (q (q (w 0x16b4496c2fd0bf2 0x25ae40286b7058e 0xd344b58e1d0f31 0x644a587b10d6e) (w 0x1ade402801d0026 0x1ec2482c9050fed 0x74402894b1c3a 0x1efa4b5c0190026)) (q (w 0x332448247bf8dce 0x25ac1a287bf100e 0x1adc3d385ad0432 0x74402894b0f62) (w 0x1f5a3dfc0190026 0x16b416387bf125a 0x170c3d547bf900a 0x5cc35b87a70f7e))))) (q (q (q (q (w 0x740098019100a 0xbf42f789708d6f 0x17b4373829a8bdf 0x8640ba81711a42) (w 0x17bc3cc893b100e 0x252c3d886b70ff6 0x64009801d100a 0x1ade176898c8bdf)) (q (w 0x1f6a3dfc2f11319 0x5cc18d832d0586 0x2c3d3480582de 0x24b629b8d8a920b) (w 0xd141a68be70f55 0x252e1a68dd09277 0x4c0b9801d1275 0x103a49dc1710032))) (q (q (w 0x1d242bb85730846 0x16f24b5c6e902c6 0x1e7c3cc89718506 0x4c00e85e90be2) (w 0x35743eb497f8032 0x19641c6828308ae 0x1e7c3088a230cb6 0x43d188050fb2)) (q (w 0x4c00e897f1102 0x25ca4bfc16f0032 0x4c00e87a30fb2 0x25ce4bf816f0032) (w 0xeb41478e2f0969 0x37bc04185cb03fe 0x1744440897308ee 0x5c40b7821312fe)))) (q (q (q (w 0xa3e3fd821902ea 0x1e9c440c98b1299 0x7400987a91276 0x22043d4493b8032) (w 0x220600c801d0026 0x64009801d0e32 0x3cc6e887aa929b 0x193422884c101b2)) (q (w 0xefc49d894d1016 0xa3c40387190f52 0x4c00e82190c5e 0x23f210cc7fb0032) (w 0x36448e428f877e 0x129c27186b091fb 0x1e8c40286111277 0x17a41e780010f3e))) (q (q (w 0x201c2e485cf0ba2 0x86414787ef0e32 0x740ba81710ff6 0xb0a10cc0190026) (w 0x5bc0b982130686 0x7400c8719043e 0x2acc358428f8026 0x33e43cf861118fe)) (q (w 0x1e8c402828f0f62 0x201c0b785d10002 0x64009801d0e32 0xa3c4d787b0879f) (w 0x138c3cc86af0cce 0x12a460784a70106 0x5bc4dc879f100a 0x201c10c85ad02ea))))))))) (q (q (q (q (q (q (q (q (w 0x4c00e80190e32 0xe343088bc4851f 0x26e43cf8943051e 0x8642d6817502de) (w 0x4c00e8719100e 0x2147c3cf0032 0xa3c3f583cf8bb2 0x24ea147c5ef0432)) (q (w 0x1d5a2c7c38d0b1e 0x2dc240800d0762 0x1ffc3f286a70992 0x2694482400d8afa) (w 0x163c511861d001a 0x1e8c14989b3030e 0x4c3d485d5100a 0x39e2006c019003a))) (q (q (w 0x26bc5ea8aff005a 0x1e641b883ad1716 0x3cc3df8345097e 0x5cc00687ab17ce) (w 0x120c3ff87e502e2 0x1ea42ea88050f46 0x3600c801d0026 0x1eac0bf87bf0fad)) (q (w 0x4c00e887d056e 0x1ea4402800d0032 0x3600c801d0026 0x103c1dc898b1741) (w 0x1ea45b989590a12 0x61e009801d0032 0x4c00e83b913e5 0x152420743b18032)))) (q (q (q (w 0x340c388068903 0x7400987a30432 0x364c3fb400d8032 0x743d487a3001a) (w 0xd0a006c0190026 0xb0c42287f30a1a 0x343ed895903ea 0x5bc0b982130f46)) (q (w 0x4c00e87a9043e 0x17745d9400d8032 0x47c4b58268830f 0x1e9c4968961089a) (w 0x57c26083ad030e 0x1eac10f80ed0a72 0x4c00e80190432 0x47c0f187f2823f))) (q (q (w 0xc6c10f82130686 0xb0c16082f70f32 0xa3c3d4816f02e6 0x6400987db0bde) (w 0x1ea43ed86b7003a 0x6400e8013051e 0x2f9c1a2875e823f 0x1efc3cc817302e2)) (q (w 0x61e00e80190026 0xe640fac6230b51 0x103a0b7c17502de 0x5bc1dc83b10912) (w 0x1304244848082eb 0x5be0b78175097e 0x18ea0bac3b91741 0x2f2c369897b060a))))) (q (q (q (q (w 0x202c29c87f31466 0x220428d83450fca 0x201c0b7879f0982 0x2f9c0798219030e) (w 0x4c3d4817302e2 0x10da109c01d0032 0xeb41b0880b0c62 0x1efc3cc84110426)) (q (w 0x201c0b7879f0afa 0x2f9c0798219030e 0x4c3d4817302e2 0x103a0b7c019003a) (w 0x3cc0ba816f0cba 0x6400e80130f52 0x5ce196860682df 0xa4c06680d509b1))) (q (q (w 0x7406988e482eb 0x5bc00680190026 0x362f7828f023e 0x2ada009c43d12a1) (w 0x660a7844f08a6 0x125a08fc0cd03dd 0x142c55f416f88f6 0x16dc62585b4830f)) (q (w 0x84e29b8a7683df 0x15ca10cc5d315ed 0x289454a421f8a0a 0x282468c42698a02) (w 0x2a1a147c68f069a 0x3b44bc434388e2 0x103e2a58dbe8763 0x17e473244378c5e)))) (q (q (q (w 0x114e30b86aa889f 0x12fa240c29f1b39 0xe241c384c981da 0x99c32645ef801a) (w 0x7ba303c5cb0b8e 0x1ade3bd86a78ede 0x17442ef877117b9 0x1efe2f68c328eaf)) (q (w 0x2cf23f2cd070f45 0x1e7c308817f159a 0x179400087a30fca 0x17bc6008389070a) (w 0x3420583ff080a 0x1fae2f987708fcb 0x19823fbccc90f3d 0x1fda3fdc461050a))) (q (q (w 0xe2c39787a50fd6 0xffc20285ef070a 0x128a3fbc00d0816 0x343ffc3850712) (w 0x1e923fbc7f7100b 0x1fdc43c87190fca 0xffc20285ef1802 0x23e23f2c00d0816)) (q (w 0xcde5038337030a 0x17443fbc08307c5 0x30041c383850002 0xffc202840b0bde) (w 0x1e8c3f28799001a 0x17e43fb4805900a 0x1f943cc880510ba 0x10142058387070a)))))) (q (q (q (q (q (w 0x1ec23f2c00d07fe 0x1e8a3fbc7e505f2 0x1c643ab809f0946 0xe141c587f710f2) (w 0x102c2f78c010712 0x1f9400683ff080a 0x43ff87a2813f 0xffc20285ef1802)) (q (w 0x172a38cc00d0816 0x6a40d887ad0bda 0x60419147578716 0xb441a5859302f6) (w 0x30041bd87971b5a 0x1eb43cc87570bde 0x102c04f82c70f7e 0x341c383ff080a))) (q (q (w 0x184433386630716 0xe1435287eb0f3e 0x1014205871910ba 0x283c1c5800d07fe) (w 0x1c6442e87eb0f3e 0x10141c583850d4a 0x606006840b07fe 0x283a1bdc68f141d)) (q (w 0x1eac14f867d0d1a 0x21743f5879f0302 0xe241c2838b0e32 0x341ff84050816) (w 0x60635287e50f62 0xe1424f85010f45 0x604271800d0712 0x1e94251872e8303)))) (q (q (q (w 0x17bc1c483850302 0x341ff84050816 0x30cc24086068303 0x21745ee87ad0fd6) (w 0x17442f285e10bb6 0x1ec404f87990302 0xe14205838b0fca 0xe241ff8405070e)) (q (w 0x18b42d4409f801a 0xcec56d89508303 0xc9e28184ef064e 0x1dc21c5c6e9026d) (w 0x3112240c3dd0faa 0x2b2238cc7630c6e 0x1a3c4f78e05064e 0x3bc3d443278c22))) (q (q (w 0x1dc3d4475781ca 0x34c4c0479780da 0x284126479f983a 0x5404f424d8afa) (w 0x11ac4f0801f0f4b 0x1efe37588088f5b 0x30da3eaccc91579 0x26ba3f2c5ed0776)) (q (w 0x11bc5c447eb94ae 0x13cc46c47f788d2 0x167443947ff8092 0x10ac63e86828b3b) (w 0x128425389010ce6 0xf64645810e900b 0x36445218d430076 0x15ac378480985f6))))) (q (q (q (q (w 0xafc33d84a1108b 0x364440482fb199e 0x329c4228aba90e7 0xae46c8880905f6) (w 0x211464e42b990e6 0x67468384870f4e 0x364440482fb0572 0x129c64d86888573)) (q (w 0xbec439823b0572 0xae66458cfa8477 0x224c11d819305f6 0x1dda11dc8d71082) (w 0x6c452747778a42 0x211601d84a69013 0x2a2a439c39d1085 0xcc089887982a6))) (q (q (w 0x21ce4398d069103 0x22040d28585157a 0x26ca440c2ad104e 0x4b2472c32b02ee) (w 0x209c096c1b10506 0x23e432388c691f3 0x5dc0d2819f047e 0x220417a8859055a)) (q (w 0x7342118472834b 0xf8c60783e70776 0x121400785510d02 0x2362323c4a30906) (w 0x2af43ea88c703d2 0x209c32386831a42 0x128c33982f510b2 0x694019803b108a)))) (q (q (q (w 0x2bec42241a59102 0x263c61d46478066 0x21643ee82f50c8e 0x235c47281a51162) (w 0x69468a88d6834b 0x1a063338ac8834b 0x3de07b80fb0f4d 0x8ea07dc42307cd)) (q (w 0x224a0d2c893034a 0x114425d423b9b26 0x114426047d58b8e 0x374c6194451889a) (w 0x231c39a808e9103 0x22f424181771262 0x8ec01d80f7071a 0x224c50981a51126))) (q (q (w 0x8c41158378811f 0x8c624284a281ef 0x8ee19d86190d61 0x1e9a19dc2931999) (w 0x6340c98c1b0232 0x23c45180071082 0x1ab208cc1a51126 0xa54333875b01ee)) (q (w 0x5dc4688119199a 0x21643fc83790496 0x1c46c8373068a 0x694449808f1146) (w 0x224c00388d90666 0x4660d2808f1146 0x210417b81930571 0x1c46c81770676))))))) (q (q (q (q (q (q (w 0x694449808f1146 0x265c41341198232 0x1cd603787a68573 0x1c46c83330571) (w 0x224c04788a30232 0x322c085408f834a 0x8cc01b808a8233 0x1fdc04a80ad014e)) (q (w 0x69628585051712 0x1fc0d288450231 0x5540ac87d31162 0x23e04781531126) (w 0xf0208cc3331ab5 0x16043ce41a58a5e 0x1e404b83ca8573 0xccc70a4097801e))) (q (q (w 0x1ef463988ae8a5f 0x22c463788d88f3b 0x15ac201479d8f3a 0x2ea201c4a10946) (w 0x13a441240bb98de 0x15443ce834d0176 0x349442b479d98de 0x44a3cecc6f0f3a)) (q (w 0x1284251856b07b2 0x326c2b584a687b3 0xe2451782c1193a 0xf661ec867b090e) (w 0xf643238d850805 0x20fc05d8d910d12 0x2ee63788070f3a 0xf661fe84070a2d)))) (q (q (q (w 0x52201c44508e5 0x286a323c9bf0772 0x13fc1e387b113a6 0x1e542c08b8f1c12) (w 0xf1e2e88b231c02 0x111c02c80c10e3d 0x2a6430384510faa 0x13fe1df8cb10b02)) (q (w 0x181c1fe84470fc9 0x178449c4207840e 0x17443ed84ff106a 0x176c49c471f907a) (w 0x1bb4419871f106e 0x20f434486831cca 0x1c7e2e88717078e 0x134c22284230e6d))) (q (q (w 0x1a9426587008f3b 0x143418c8e3a8fab 0x26a218cc15f0dda 0x1f5441f47e5936e) (w 0x28ec4c147d58632 0x18442f0837b1082 0xc6441f87d5106a 0xc6633f86871272)) (q (w 0x1cda1bdc9931069 0x13023eac46f08d2 0x59c2b781030886 0x34d442041678a6a) (w 0x1c04376883f0dd6 0xb8c33d8c828fef 0x20a23fcc0f3068a 0x2b3a3fbc7f710c2))))) (q (q (q (q (w 0x1bb43fb88370996 0x3ac41444cb8e02 0x239667587168fef 0x10942bc81070079) (w 0x1af40d0842b0862 0x19cc64141078d82 0x59c3a48737020e 0x1bb434382fd11ca)) (q (w 0x2432083c83f0996 0x1c5c0b3c7210206 0x1a1c083850d178e 0xdea083c83f0dda) (w 0x68608384e30996 0x41c6758969105d 0x41e0d084cb106a 0x1a1a0d0c53f1081))) (q (q (w 0x41c4148b330aca 0x26dc28d81a10fca 0x13f20d0c1a10a36 0x1bb42ce44318c6e) (w 0x16760d0883f0acb 0x20fc2ce85390e2d 0x40c25e41a18342 0x1c5c10686870ce6)) (q (w 0x6842b785730996 0x167408c883e8b3b 0x15cc0b187b9050e 0xdec41f459d8342) (w 0xdee2ce84e30996 0x2f1c38b81670d0d 0xc621bdc59d06f6 0xdec0d08cd709c6)))) (q (q (q (w 0x24e45a689a88343 0x29841f043198cfe 0x20fc41b807f0106 0x68437588410dda) (w 0xfe21bdc4cb106a 0x6c41f0880d04de 0xdec4888b331052 0x174c57681a90632)) (q (w 0x1bb441f8837163a 0x21042658835020e 0x462083c1a10dd6 0x2ac4083431994c2) (w 0x68437685510b16 0x68648782a8820f 0x1cdc1d280fb19d5 0x121444084d7089a))) (q (q (w 0x299c08281a10cee 0x29c408388330d12 0x37ea07dc5ed0552 0x1fc4a941a18796) (w 0x1b4c1a687f68553 0x26d21bdc6310a46 0x1ec44148487054e 0x54c03c806f1caa)) (q (w 0xa0c1bd810d021e 0x16b42c181071066 0xdee3de88410b0a 0x1f741d2cb511051) (w 0x1ef4420863106f6 0xdec4a7880c86f7 0x564312437b907e 0x201428885090e6e)))))) (q (q (q (q (q (w 0x2c6c42043e18dce 0x26a414181b107c2 0x20cc33f837b1272 0x1ee21bdc83f020e) (w 0x21041a68cdf0fc2 0x378c2f688291cca 0x20cc1bd883701f6 0x2d4207dc83f020e)) (q (w 0x1c5a1bdc841086e 0x316c254883f01f6 0x2c418883f0dce 0xfe6734883e87c3) (w 0x103a21bc44f107d 0x16fc1c9440f8db6 0x2034414837b106e 0x20d437387170d06))) (q (q (w 0x36fc36383e107f2 0x1c5c1b0840f107e 0x2da441f843707c2 0x20fc37383e10e2e) (w 0x271433b84c886f7 0x395442043e1877e 0x239a1fcc28306f6 0x1db43b78755182a)) (q (w 0xf044e88646881f 0x20d428d85f30982 0x198c2bd857d1526 0x20fc1bd88410fb6) (w 0xeb44b782e8886f 0x113e2db85b50352 0x1c7c1bb8345086e 0x2c7441f87170506)))) (q (q (q (w 0x20a407e8841106e 0x124438b837b07f2 0x19dc1034437907e 0x17b41df893109fe) (w 0xfe441480fd086e 0x124438b837b0fb6 0x2f0435b4207907e 0x1a9c3a543f98ffa)) (q (w 0x81c68a880c886f 0x56c1e987b8840f 0x124438b820702a6 0x41c4194207907e) (w 0x191c25f4207840e 0x120c5b98a770a86 0x3ec41a43d381fa 0x20cc72d89a881f7))) (q (q (w 0xa0c1bd8841020e 0x148c20644c9901a 0x6a449f86d28997 0x148c5fb88290996) (w 0x2ac441b86310bb6 0x20fc2648c6f1066 0x132e1bd8841101a 0x20d41d287db07a5)) (q (w 0x2c742658831154a 0x20342648ab1106e 0x20bc1bd8841107e 0x287c250437b840e) (w 0x20bc41f8483185e 0x2ac07d43a5840e 0x17e41d2883114e2 0x20fc103882f06f6))))) (q (q (q (q (w 0x3ee07e88288157 0x81e369855506ed 0x3fe07f80f90f61 0x32ea1bdcd7b0ae9) (w 0xe9630a8d63044e 0x20da264cdcb0711 0x132e1d683bf1706 0x7ba27fc02f0e09)) (q (w 0x5dc0f0440f881e 0x160e44e84bc8aab 0x128a2cec0fd0985 0x1e741c945bf8cee) (w 0x2302312c44311e6 0x1a1e271868388ae 0x18963128bc71066 0x1e521e3c3c711e5))) (q (q (w 0x189428a46a7877e 0x1b0614381188d6f 0x1adc23886db8f72 0x1cda35bc625107e) (w 0x1dc238bc465153e 0x1744591839d0b02 0x1e5435b86250846 0x1c7e07683c08d6f)) (q (w 0x1e7421187db0c8e 0x1b6a3aac79d0726 0x1a1c41985050faa 0x44178625107e) (w 0x189635b87551062 0x20cc31281071079 0x1ade3088d0c8d0f 0x56468a89971019)))) (q (q (q (w 0x2ac34387558666 0x3a7a343c625107a 0x1fd41ef476f8c62 0xe342b0845708c2) (w 0xccc0ac8a25092a 0x8741fb479d8a02 0x57c4b080ed0ce6 0x4418867f0a6e)) (q (w 0x1f544d288408fab 0x34c23eac5010666 0x1e741dc86af0d1a 0x156c4d2851b1082) (w 0x1f5441986f502b2 0x441886a50cfe 0x1e723eac3330a02 0x441887d5077e))) (q (q (w 0x1e741d888328f3b 0x441887d5077e 0xccc32b86b08f3b 0xe4a32bc15909f6) (w 0x11840ab47d58a36 0x1f965de8c5082af 0x15262a185490e6d 0x1a9405583c71079)) (q (w 0x18bc5e78b1c878f 0x12543a084968fef 0xd1407e844e9183 0x2a4c36988290cc6) (w 0x20f41e388f315c6 0x132472c6a50156 0x2ac41e88f3143e 0x154c46048e78d4a)))))))) (q (q (q (q (q (q (w 0x1ff41fc8dc30cd2 0x23e60768cde9183 0x198c5e988c10d99 0x27a1fccb6307f2) (w 0x2fc16e809d171e 0x1224276867d00b2 0x172c32089d10e6e 0xefc5e785810bd2)) (q (w 0x1a94055883d11e6 0xb74261409d8d36 0x3f447940bf8cf6 0xb7635280ab107a) (w 0x15843fe84e5122d 0x134329882f0abe 0x26ec1a286b506ee 0x20ac311889d0dca))) (q (q (w 0x20cc31984a91072 0x1fdc420869b125a 0x23cc3178bcf106e 0x139635280ab107a) (w 0x138c37283030d85 0x1a6c2af85610a36 0xd1451486c48607 0x194c1bc83770636)) (q (w 0x20cc34d84e50606 0x18bc3fb8841125a 0x1a94055883d11e6 0x2104496883302b2) (w 0x20f4479862f0fee 0x287a181c6a50156 0x23cc241804d11d6 0x13635280ab107a)))) (q (q (q (w 0x28dc2b084591181 0x20e441584c502b2 0xc0c2c288f30952 0x27441b804d105e) (w 0xf1c35280ab107a 0x146c48444e589c6 0x20bc0ac8a3709db 0x2ac41e88f3009a)) (q (w 0xd0437246b58d4a 0x56451b82410a36 0xe6423686c30866 0x134417869b0c46) (w 0x1cdc3238b008683 0x365c3dc87db113a 0x1ad424483c70d36 0x1a94055883d11e6))) (q (q (w 0xb406580428d8b 0x125414181e103b6 0x138c40681770df2 0xe641a089290b52) (w 0x11d433b86c50c46 0x365c3dc882f0d6a 0x10e1e3804d0d36 0x192c13087f50151)) (q (w 0x9b43dc83fd085e 0x2ac41e8625013a 0x1d426440a98d4a 0x2a444e864707be) (w 0x11d42458495071a 0x138c31284e50d6a 0x1ee441788f30fb6 0x20f4026869b1b2e))))) (q (q (q (q (w 0x10c1e386a50156 0x1a6c6cb87f48153 0x3dc3cd4341878e 0x196c22e845902a6) (w 0x9841418cd5015a 0x17dc32584c5101a 0xf7c1f383b90c8e 0xc0c2c287db1056)) (q (w 0xf1c34d8d970f72 0xd0404e804304da 0x1a94055883d11e6 0x20bc24a838d0d06) (w 0xeb42da40f7809a 0x11d433484bb0683 0x117427a80f688bb 0x20bc4798303113a))) (q (q (w 0x20f404e8837009a 0x1361e386a50156 0x188c3258e070d85 0x10c054804d07fa) (w 0x2db2021c09d0d36 0x30f43908153163e 0x24b43f886e9068a 0x27447980431066)) (q (w 0x10e35280ab107a 0x16042f482670b95 0x136324864d077e 0x17dc41b88e51019) (w 0xcd43dc8caf0bd2 0x2ac41e88f30faa 0x10c42083030d4a 0x198c2ab8a92813b)))) (q (q (q (w 0x16d41fc836b0cbe 0x239c41b882f0ede 0x20ac1d683b9077e 0xf1c47984a91072) (w 0x10c42083030b0a 0x2a635280ab107a 0x1cdc34e8b8d0d79 0x1a1c3dc846708da)) (q (w 0x1f5404e833508ae 0x20f418183c711e6 0x10c35280ab0de6 0x12b204ec8330152) (w 0x20a429c80fd089e 0x1b341a2834d0cc6 0x2fb45f340a98da6 0xd340d4882901fa))) (q (q (w 0x20dc3b785bb068a 0x3ea07bc3ad077e 0x3dc26080d91296 0x210404e80a90a36) (w 0x20f447983030086 0x10e1e386a50156 0x2ac41e8d6911e5 0x252c414409d8d4a)) (q (w 0x23cc26080d9013a 0x27635280ab107a 0x20d447984cb0a36 0x1a94055883d0086) (w 0x20d426588f28153 0x1a94055883d0086 0x1ee41cd809e81ef 0x19ec5f38335039e)))))) (q (q (q (w 0x12fc4198549106e 0xec404e8aa1089e 0x3f43668663068a 0x2a41e380f70da6) (w 0x1a94055883d11e6 0x2740fb8828813b 0xe3c107409d8152 0x17c44178591101a)) (q (w 0x17345f185b113f6 0x6a406c86630d2a 0x28d447d8bcb1282 0x18bc41a88391056) (w 0x2c741df86370c72 0x20a41a688f3013a 0x2ac41e8043078e 0x30b458e40a98d4a))) (q (q (w 0x2ac41e88f3013a 0x3de054851b0d4a 0x36416b81a90e79 0xd34054851b01ee) (w 0x2c741df862f1052 0x2ac41e88f3013a 0x130416e80a98d4a 0x27458e83bf0a36)) (q (w 0x1a94055883d11e6 0x20f41d888f281ef 0x332a07dc6a50156 0x3dc07d8833066a) (w 0x23cc04e8b1d077e 0x3f435280ab107a 0x2ac41e88f30152 0x9d8d4a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(2,1491011),(3,139102516093015),(4,6789217039385266790492),(5,17114521813),(6,163),(8,127008694263955),(9,2150170653798176453410861072367660),(10,119860593524869),(12,77077212323189069018562710),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,468400752277233669),(24,2576128490155799620174094440710188),(26,8707894651364685815941),(28,7674732831760427630725),(31,1144014372185038888),(32,7181353014),(33,139103590318132),(36,16979255381),(38,1144045712361316558),(41,127557309071495),(43,1148557008503054549),(47,69822771817639228533178503),(51,8560172057443156287570),(52,9372085527155850346583),(56,314468810091798109047516110880),(66,67),(67,932341890627543176),(70,51130982113313),(71,139649050722388),(75,69218899316263053487014021),(76,6241632277),(77,10847144917140509089798),(78,139100301549620),(79,9798992004),(80,468430992672546863),(82,17614340000019892293831591029203386408),(85,136901278269492),(89,619027450555899340452879679642),(90,136903426236500),(92,16912310364),(93,1121520016569073788),(94,68727664844853),(95,8191322751510859112615),(97,14295908557),(98,117661972979867),(107,3020234784),(111,69825901322327),(127,7932924209393097015348),(131,136904298627124),(138,131407076188334),(139,981899629007347752),(140,8389001233),(142,257522056647699677509469937670),(143,14647097636781151133702),(145,468430992874070095),(146,105015642783906),(147,55528894382121),(149,172881056532977998254357296043803621556250),(150,56628540153892),(151,102266259734690),(152,507921),(153,71335072983970160288530573),(154,55529028624425),(155,1153060607929073883),(157,69827176546359),(162,68723637919776),(163,140203236384913),(164,83016819294246),(171,53332622934033),(178,1182075622925584638699248678375628351238979588),(179,1153045214095073465),(180,959367887847751827),(181,4685909895568966672416),(182,55528894382085),(183,50583239294995),(185,572025878663045173),(186,212951378866001689299296362502),(192,76170776262433076107640996),(193,468430991934283783),(195,1153045213960839328),(196,10773348923201055662084),(197,10773389486384832880644),(207,810742502202318980),(208,569519219118942952499522371718),(209,1026915284316102788),(210,123709756727446),(211,8523422683936004055175),(220,572023680378134573),(221,77380661294731186580938902),(222,5963285945831363328468749115490313),(230,1144034166146474110),(232,819750800968704134),(233,1035923583082487942),(234,1035927981531652230),(236,4686017989657678880809),(241,6510051369),(242,391858251249393671),(243,69827377856572),(244,633901773896041289189075361833),(245,1076480171736342663),(246,4685941425714160394281),(247,98531513050719486512644174),(248,33551491928950896100589612),(250,9335083949870273822884),(252,311994441502579288907440308268),(259,4685968444013792444464),(260,3837314625581896466439),(261,51131451940912),(262,9445872513899271258321),(263,17614319690372888063741565640026431525),(265,1148541614467752086),(267,127008023134391),(268,572016533216993328),(270,9408965503957450809504),(271,9445746397715938058400),(272,14647106643980540108804),(273,83021651173429),(278,53330340814865),(279,4686017986905543950381),(280,14698586308),(285,8389361709),(286,71335183677961894102368397),(291,125908377272489),(294,468430992873742368),(296,30239925592079),(298,9408979015306290364578),(301,1035927981732978822),(302,53332421566496),(303,62870489056614781230874760),(308,68725181480980),(310,16040902799),(313,1144038015041675390),(317,17614380569784512709253006237297188882),(318,3837386693622234521641),(324,837766848812695697),(325,70126220505421030774784055),(326,105014568083478),(327,69827377463351),(331,12282405014),(333,9371990951566763212966),(334,69827176153135),(340,1507473),(341,100067639189659),(348,1121523316177797284),(356,222108462800928),(357,1143994578895945854),(358,9298226474024447312005),(367,105014636109975),(377,12349259909),(380,16711590057),(386,55528894382125),(387,1135026966690889852),(388,2679079),(389,441397847418920998),(391,138551150084251),(393,77380661420840224699170990),(394,1135030266031153362),(395,34087612186641),(396,92368641433617),(401,144296839149656701945826493130459018575876),(403,4686036002956743843906),(410,6510329873),(411,68726255165485),(413,68723168157732),(416,896276805966422114),(417,1013430876867133585),(424,2576128490155799620174094440783916),(426,8389492795),(427,76170886956403917052772485),(428,1148522920622260386),(429,1148541614467727558),(434,4685968447862754435127),(439,138548532445200),(442,8560329682331811217570),(445,633893310382759229058416877628),(447,3837138962656239099909),(449,1134990128218931324),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,1148557008301703387),(457,14899929286),(458,1459221259950268420),(466,572023680042573869),(469,29139809861649),(472,15101255878),(474,1468220762757849094),(475,1468229558850871302),(480,122060489285782),(483,139100301369396),(485,1035945575865442438),(486,1139512421825306709),(487,66527366406229),(488,1062975419496824969),(489,1139528917520408738),(490,563017030140862524),(492,138553499295951),(496,1121523315238158504),(501,9408965508355497230498),(502,1576329145255452749),(503,12282405026),(504,9445881514501254799550),(506,1148554809681158351),(507,1116992775226917014),(509,15053020595190753755202),(511,923326993851793540),(513,1008928926104912016),(514,932334193106534532),(516,554003234286264358),(517,986377388634980484),(518,572014334193680422),(519,172881721430971722681351005769601171161154),(526,1035947774888738918),(532,9445872513899808006341),(536,21104030009140724628202379155176013868),(539,18279035134983241956655650267629731884),(543,32039854985043497655394336),(548,64986552030355444596727918),(552,131406069620886),(553,68727664771149),(554,1071983719807049873),(574,127557309071505),(575,66498778860209895488528425),(576,9298203974172413575364),(582,114362498449541),(583,981902380739747986),(588,436900847075975229),(589,140754200355045),(594,1819512527265316896),(597,572010485164728400),(603,8389402665),(616,2150098843603716459575852614696964),(618,1135030265695535300),(619,9187550532977523703905),(620,212945636320753039272520499204),(621,3557031953),(622,619038331847659695132846284983),(623,14429716616),(624,15369674899),(627,2150185501824539485899431522484228),(628,4161183785),(630,14430126175),(638,2535563671855448907461402672087084),(639,14942173484365392265222),(649,1008927827197329615),(650,138553499295956),(652,12819111989),(662,2287666511357753499685),(663,69827377422368),(674,9408843893572164190248),(679,53330475032593),(682,743151116342337544),(686,101165808402577),(690,139104932864213),(692,563007134804508708),(703,1026903737162039396),(705,77076954046252389009375284),(707,69823915520285844989608071),(708,4501496501875354517541),(709,1157563659410940000),(711,7858875980883658506277),(716,101166412382353),(717,140204444549345),(718,999917328870719671),(720,8389484597),(729,1013430876330262673),(734,563010433339228201),(735,15235457220),(736,9335047913926496157736),(737,140204444147890),(759,118207298977924),(766,6510256181),(769,144297005627674727811969172193931887411204),(771,9371990951566763475142),(772,262469584789637235968336797717),(773,12148088982),(774,631424987049926893848679612513),(784,307042076882518952194490089516),(788,1026921882258391190),(789,3911146642273538162743),(790,138554371571884),(797,314470321470415540720478142508),(799,9408979024647776305248),(803,981902929958592674),(804,139654017630414),(805,131407076245678),(806,139654017433774),(808,572024230200721468),(811,1024097),(814,14698602646),(824,15101288661),(832,68726255222835),(834,90713736257586),(835,121510062096436),(843,77380661294707545201705110),(844,572014334193565737),(847,1031448573777354916),(851,7932996266985121456180),(852,3557105681),(857,7342659925882862485639),(859,563007134804607017),(864,1024017),(868,4058752127206894788649),(872,65894242622850079749456006),(877,98965711200308),(891,1751936540138848260),(892,53332018872340),(893,1769950938648330244),(894,136349576364152),(895,1787965337157812228),(896,17181909221),(897,1751958533056086060),(898,1823994134176776196),(899,3318039),(900,1842008532686258180),(901,945855437886111891),(902,1144013269855019029),(903,3318025),(904,3350793),(905,87970997739653),(906,55617339782618253926056023),(907,69823768085966836678950964),(908,572025879132758064),(909,819747499279196214),(910,1148545463832297679),(911,14899962071),(914,69823804758733514997424190),(915,1153061707440578720),(916,572023680042401840),(917,3350807),(918,32040223973969267557703684),(919,9335034403677772824780),(921,68725181661252),(922,1143994578895929470),(923,981897982156111924),(924,1071983719068778662),(925,8301967182756507205777),(926,8781690632659889864870),(927,3252519),(928,32040223973969267557703701),(929,70126147146351579172995236),(930,140204712927415),(931,1769972931565568044),(932,1153060607929049303),(933,1783483730447679532),(934,70126220825214540153864254),(935,1819512527466643500),(936,1842030525603495980),(937,14352044320389790793794),(938,1121495271651156020),(939,963870935705747542),(940,55617339886213689806479454),(941,38085074311363111413989420),(942,1134987379641188476),(943,68723637919785),(944,4685968447862754230310),(945,57180980633648),(946,3252549),(947,3318085),(948,8560329705973257527431),(949,69825498570814),(951,572014334193483838),(952,9298203974172413624516),(953,3318087),(955,1002763471934474052089535889474),(956,224307217989731),(957,14610298737421724516418),(958,16913375373),(959,222108194734179),(960,105015844151461),(962,8389304373),(963,15053110685878018850874),(964,9335065932723455115348),(965,1819512527802261548),(966,1139514621721690274),(967,3318111),(968,1067480668794552456),(969,1008875592206434356),(970,1035926878462746676),(971,963863238788849750),(972,756685010740740136),(973,307042076661112988414421516332),(974,6641390883016293392436),(975,5704810549),(976,15101255864),(977,954843394345042004),(978,981897982155833478),(979,1143994578694602878),(980,963850593599782998),(981,819735405523927094),(982,123709689569486),(983,1008886589873487968),(984,810728206269186100),(985,8560320698774472654984),(986,1153060607929049248),(990,140204713124024),(991,1148554809278431392),(997,7932987261437885997188),(998,1135030815786934396),(1004,127008962683044),(1006,17181909175),(1007,2576175536713622981926657091674158),(1008,6510067729),(1009,14610384314611676856352),(1010,3837386691972967055367),(1011,8449568160242750955580),(1012,99517144940689),(1013,4612140932571314167849),(1014,136904768413865),(1016,1148557008301646014),(1018,98965240840208),(1020,1013428126007877695),(1021,486445940870553617),(1022,53332018831392),(1023,9371513496330056687701),(1024,8389607509),(1025,139104932864183),(1026,1153060609539670229),(1028,463901001746030614),(1033,562979093835259945),(1040,1130521714037350462),(1046,1139534415078375558),(1053,14295867571),(1057,70126147096801536703266948),(1058,120960574595205),(1064,44131105681782115089588256),(1065,572025877991931983),(1070,1117012568181407864),(1072,16711983287),(1074,3557163040),(1075,1139528367697477686),(1076,1116993323036344440),(1077,1139533859148005463),(1078,4612240021110173220910),(1079,9335169515514951745656),(1080,68723637919792),(1081,8560320691625969123460),(1082,810730399923077160),(1084,10804961321),(1086,32989040254996),(1087,127558852591779),(1088,70126220951332925597876375),(1094,123709823770784),(1109,31435797989182994966487072),(1115,981897982156128310),(1125,47832917008403),(1127,1143993478645817377),(1129,8389115952),(1133,1035927977974374454),(1134,855785096552554646),(1135,69827377741886),(1136,51682885672982),(1137,563009333223923780),(1140,10738647185),(1141,140202162667727),(1142,3837386676579804168214),(1143,120960977641668),(1144,131401304367238),(1145,1139528365549494324),(1146,3837386693621563334694),(1147,1153061708313116883),(1148,1761425),(1149,69825297047574),(1150,15100608535),(1151,222108462850094),(1153,34088551882774),(1155,8389492821),(1156,14899929298),(1157,116558367064148),(1158,123709488226454),(1159,14295908485),(1161,495453140528439366),(1162,631419546256306113692793381026),(1164,1148557008301703388),(1165,32989308690452),(1166,15100723336),(1167,9408979012007419617453),(1168,6641503475754548756532),(1169,544996034964226096),(1170,1148519072331514006),(1171,1148519072331612310),(1172,1062975421309026473),(1173,571983915489803958286568579094),(1174,1148557009174143191),(1175,1044962122311327910),(1176,127008023134358),(1177,981897982156013608),(1178,8560320698225253294216),(1179,139102516822221),(1180,101712879058984),(1182,68726724984891),(1183,101167352037439),(1184,69827176415287),(1186,9445872500154704396328),(1187,14765695181),(1188,30240126828564),(1192,262470492037476332793191841836),(1193,12349218952),(1194,103366442524819),(1195,968383332164452484),(1196,14765711573),(1197,14315123785353289572356),(1198,77075810226508334890238102),(1199,12818186272),(1200,17114521810),(1201,963872030854643752),(1202,101708449873960),(1203,127557107761288),(1204,8389435477),(1206,507587455961990950708201242668),(1208,68726859538473),(1210,47834460618772),(1211,125909182636167),(1213,69825498669118),(1214,950360688727212182),(1217,140754602959056),(1220,572010484828921878),(1221,10134519894),(1224,53332622827552),(1226,69827377766453),(1227,4026867744),(1228,3689691126247949647876),(1229,88519209312297),(1230,1135012121807331506),(1231,68723033841696),(1232,101167351988359),(1233,68727664713781),(1234,69827377725500),(1235,1121512867863625780),(1236,136901613240372),(1237,139102919499972),(1238,69822679760934),(1239,454896551270432809),(1241,32989040255012),(1243,69827377741879),(1245,1153061709319880926),(1246,1031444175731146949),(1248,3691372576),(1249,77380587633858430155210914),(1250,9187519004480523124904),(1251,9187519006129790566568),(1252,125906363785349),(1253,563007134804443172),(1254,101167352160420),(1255,126459139006569),(1256,1139538264443338957),(1258,101167217918013),(1259,4058752127206357917734),(1260,34088551882790),(1261,3837386693623106936873),(1262,10134519862),(1263,3984965149814021595204),(1264,123709689569415),(1267,3837377660034230853670),(1270,17614035657403322253988199937570127876),(1271,69827377856604),(1272,69822679785510),(1275,53332018872373),(1276,1026920778988101686),(1277,32946955232168386186657838),(1279,1148555905367113890),(1280,68723033899040),(1282,8389607469),(1283,68727664451629),(1285,8523224525002509721750),(1286,69827176136751),(1287,68727664844892),(1289,14430150852),(1290,563017029469773901),(1291,9298203974172413362340),(1292,846777897297813668),(1294,136901480063140),(1296,1823994136525709318),(1297,4612172464368527114300),(1298,68725651431484),(1299,563000536661000252),(1301,53332018757652),(1302,51682885427219),(1303,101167217918125),(1304,15101001864),(1306,572008833883758630),(1307,53332622876704),(1308,6509994025),(1310,1148555359906652350),(1311,572025878663061559),(1312,10067435553),(1313,16712007861),(1314,108308070047826),(1315,140200082071718),(1316,499952891126595616),(1320,14295908445),(1321,8560320698775009263749),(1322,68727664902197),(1324,563000534983155732),(1325,125908847075461),(1326,9371909852130196578344),(1327,434193),(1328,11275468849),(1329,1008885487811149856),(1330,136901479891080),(1331,16712007863),(1332,17282012711237326575327518455906025508),(1333,140200551743650),(1334,14942159966418610733060),(1335,101165137272968),(1336,16711999657),(1337,46733271162933),(1338,68725181423666),(1339,122060220833942),(1340,53332488618001),(1341,124258908332187),(1342,113260906021007),(1343,12349415584),(1344,16711950505),(1346,6510313489),(1347,1013430876867526816),(1348,495453140528291910),(1349,3557105696),(1350,1008888786345959465),(1351,572016533283668015),(1352,9445872477612233072813),(1353,69827176489054),(1354,68725181661204),(1355,1044962122512515238),(1357,5172588922931881048809895034667170),(1359,127008694296791),(1360,118210789040275),(1361,77078245444448234050519202),(1362,16711983288),(1363,60150848751903525773131908),(1364,17614218290707897049534109230584750124),(1365,139654017376430),(1366,572024779621326918),(1367,8781695141208258961583),(1368,16711999672),(1369,14294949957),(1370,101166278246535),(1372,572010485164728352),(1373,828761849185173637),(1376,1153060607928934560),(1378,1153045214095081632),(1379,12349341829),(1380,68727664844860),(1383,136904701681848),(1384,74960190042182734035484774),(1385,846777897163235461),(1386,68723436593188),(1387,1035944471051493460),(1388,1044962122310688903),(1389,572024230133956655),(1390,124806919266468),(1391,1148541614467629206),(1392,138551150108844),(1394,1153061709117513791),(1395,463918595878346759),(1397,100617462079638),(1399,1044962121102721159),(1400,1148541614467727510),(1401,34088820334630),(1402,262474119626695511910847709250),(1403,572016533284118576),(1404,1148555358832025663),(1406,468430992672481327),(1407,544992186539229222),(1408,1071978770998018193),(1409,11342708886),(1411,1153045214429700129),(1412,68725181661237),(1413,117112082342021),(1414,12349530272),(1415,138550679412790),(1416,138553900974141),(1417,17114259637),(1418,1130533264211607716),(1419,37782953658532082238308398),(1421,69825901404198),(1422,1035926878865449012),(1423,4161011729),(1424,828761849185247365),(1425,1026919679208005684),(1426,1144039658134380649),(1427,1026920778719633462),(1428,1135032458745421929),(1429,63777626210742465494958226),(1432,824251100920053800),(1433,824257697989820468),(1434,2028451434957260068077355105665030),(1435,15503909011),(1436,563005482785480745),(1437,69825297080375),(1438,4612172464368527310884),(1441,1153061709319749822),(1442,131398888128560),(1443,131407545172016),(1445,752191854459879465),(1446,572013784303329321),(1447,15053020599039849799746),(1450,4058752127205888040982),(1451,4026794001),(1452,1135008823070654518),(1453,2028404387190916764624879892971526),(1454,136354743525417),(1455,53332421550148),(1456,69825498669088),(1457,572010485097603104),(1459,16912310325),(1463,1819512527668027438),(1465,139102651064525),(1466,140202162667718),(1467,3837386691973973729321),(1468,3837386693623241170985),(1469,936862535100989575),(1470,130307430326444),(1471,1117015317564457080),(1472,572014334193713222),(1473,69825901404230),(1474,69822679752751),(1476,1144034165945630846),(1481,14899929223),(1482,1153045214564942031),(1483,138553766772803),(1484,59380607868976),(1485,69827377799228),(1486,8389484636),(1487,563000534983155748),(1488,118211393142934),(1489,8389361723),(1490,69827176046639),(1492,1148557008704381135),(1494,1153045214564942029),(1497,4685941425713019543593),(1498,30239858483222),(1499,68725651120160),(1500,4612154448320146350157),(1501,563007134804615245),(1503,486445391383175204),(1504,3837386691975785865248),(1505,105007051849766),(1506,486445941273698372),(1507,9335065932723052249140),(1509,8523595835),(1510,8121049129),(1511,130857387729111),(1512,468430992873545735),(1515,1004420926618452022),(1516,108312969494662),(1517,309517654655852341339720425522),(1518,1026940575633997924),(1519,69826236973103),(1520,65894242622850078675615876),(1521,127008023158934),(1522,12683968544),(1523,968378385771675814),(1524,118207567093831),(1527,55528894308372),(1529,69826370846779),(1530,10738647173),(1531,69825901346871),(1533,138548599619708),(1534,68725181653069),(1535,1819512527466668073),(1536,981902380337037398),(1537,1148548762098712766),(1538,50583642480708),(1539,463926292258414633),(1540,67103315764164038528655398),(1541,122060219670551),(1542,1044962121573073032),(1543,8560325195776425787526),(1544,8389607521),(1545,122408425186410819356295234),(1546,119688342092277903713206338),(1547,1004420928631717972),(1548,7181320242),(1550,5704687666),(1551,563003286044188704),(1552,8389402718),(1554,138001058799780),(1555,70126220933327874010955926),(1556,127557107327109),(1557,8388976672),(1558,127008492937366),(1559,14430126287),(1560,1044949476047986823),(1561,70126220951332925597876358),(1562,127557309087877),(1563,8560316187478465282246),(1564,3837386668332997222436),(1565,15101001878),(1567,9445881522747927675086),(1568,122060220588167),(1569,8523395679379461947524),(1570,69827377872990),(1571,139654017458350),(1572,69822142816288),(1573,1468220762757849127),(1574,68726255427661),(1575,56628540227631),(1577,1819512527265275936),(1578,34088887255057),(1579,130300517253180),(1580,140202431144134),(1582,5172564151737207253092909745405990),(1583,6510329941),(1584,8523726907),(1586,140752589545632),(1587,572016533284118608),(1588,138553834414213),(1589,69827377815646),(1590,68723168157716),(1591,139104932864184),(1592,32947065962167475334619174),(1593,140204444491960),(1594,563010433540988976),(1595,92369111253032),(1596,101166345355304),(1597,139103322153156),(1599,563007134804508725),(1600,752161617890566214),(1601,15101255890),(1602,101167352135815),(1603,122060220809399),(1604,125355600846953),(1606,125906229469331),(1607,950348591616041092),(1608,53332488224785),(1610,12349218951),(1611,69825901346878),(1612,14429511775),(1614,12349341831),(1615,14429913248),(1617,91812912316438),(1618,1010191112170141293344006373442),(1619,8412544059460740776068),(1620,1130507972356915350),(1621,1121526065091354820),(1622,118211795796118),(1623,127557309087889),(1624,1121527164602982497),(1625,69823915520293541906776200),(1626,4161241129),(1628,125908847075538),(1629,59380540940324),(1630,563003285842878496),(1631,69827377872958),(1632,52232909922324),(1633,544994935452770340),(1634,1121522214585303173),(1635,828762948696850579),(1636,68726255165481),(1638,68723033915428),(1640,127557309087879),(1641,8523224517305122979973),(1642,60480119504937),(1644,549493036112338997),(1646,68726725247029),(1647,1228945),(1648,69825498636373),(1649,53330340872209),(1650,17614360195764928077432756408097587204),(1651,1148557009039925461),(1652,108314244595845),(1653,14765695109),(1654,6510067772),(1656,17614360195764021198591594200123359236),(1659,1148519072331612326),(1661,12349415574),(1662,1013431976714698897),(1663,123709958094993),(1664,139654017433777),(1665,8389402686),(1666,8389492828),(1667,15369674962),(1669,495453140125351953),(1670,59380607877161),(1672,1148557009912316094),(1673,5704704053),(1674,2039977),(1675,47834460635158),(1676,69823015346224),(1677,17181712591),(1678,128106460807318),(1679,120960574570656),(1680,17181909223),(1681,454893802491289620),(1682,15101001911),(1683,1062977070777794597),(1684,71335183677961894102401192),(1685,6509994032),(1686,16711999669),(1687,69822679785494),(1688,9445881521098660233422),(1689,69827176489015),(1690,69827377815607),(1692,69827377815614),(1695,572013784035156023),(1696,69218862368687170989236274),(1698,3557179412),(1700,1040457421293019305),(1704,15089819494550180372486),(1705,123314344747336099095494722),(1706,262473513614020486333089488900),(1707,15369732309),(1708,14765695123),(1709,4026925073),(1711,123709958095056),(1712,563003285440069692),(1713,572023680378134576),(1714,9335169517714511872120),(1715,563017029805056045),(1716,122060220711095),(1717,69827377725493),(1718,563000534513369133),(1719,136349240860792),(1723,14610321265866765189166),(1724,118211594469559),(1725,121504558719036),(1726,1148541614467629239),(1727,14905446623357610328096),(1728,4021858639061556273222),(1730,116010826244260),(1732,69824827482174),(1734,572013781216305193),(1735,9335097462319832539309),(1736,17181909173),(1738,463901001544704022),(1739,1139548151658323985),(1740,2150158273189152981948456065581074),(1741,140754199961781),(1742,1148557008368713906),(1743,1135007723559043196),(1744,1134976383651856436),(1745,4464575966839121977352),(1746,311992929976338370547801489474),(1747,468429893161033796),(1748,81073589989720068),(1750,47832447107091),(1752,77078245408419437501218966),(1753,14315123789751604518916),(1754,118209849327763),(1755,8818399452329718177942),(1756,1044961022799421573),(1757,123155436830816),(1758,77078245408419437031456918),(1760,57179973738535),(1762,68727664771117),(1763,10256777048639016419346),(1764,122060220457095),(1766,139104932913377),(1770,2576128491667288936085707345477676),(1775,1135008822265348150),(1776,262463237744553761983627837444),(1777,16711999671),(1779,752170963739402341),(1780,3800484171886811750438),(1782,262460819745340580137078677510),(1784,1026943868463816800),(1787,122060220588179),(1788,454892702778335252),(1792,810740300024455220),(1793,122060220399751),(1794,572024230133956687),(1797,119687567288493311217205314),(1798,1035920281392980070),(1801,9335083949869669654692),(1803,9740317738225044078596),(1804,71335183677961894102442152),(1808,68726725271643),(1809,101167352135846),(1810,12282232968),(1811,140754200338616),(1812,495453137709432877),(1813,1499281),(1814,454896551404675113),(1816,68726724976693),(1817,3837377660034230853640),(1824,136901479891094),(1825,262463237855265752722788368388),(1826,123709689569413),(1827,454893802491338793),(1828,136901614280758),(1829,968375087236645000),(1830,2150158270771006118243477641109550),(1831,8389115949),(1835,495453138984509485),(1836,6510067760),(1838,262470492037476332793191866412),(1840,123707407655048),(1841,12148088992),(1842,140204713124072),(1843,3800484172986658979881),(1847,8486258948469089034280),(1849,6510190624),(1850,104465954168998),(1852,2150190453584401461496005454520324),(1853,262474118076930293647676858374),(1854,15101255893),(1855,75264081699521383719772214),(1856,571987392802971689),(1857,97318457409577),(1859,1319612968828518444),(1861,12349145121),(1862,68726725238869),(1864,1004372540053184550),(1865,12818284576),(1866,563017031013433421),(1868,1819524075560099884),(1872,4161241105),(1873,12752183477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac41e80ed11e5 0x2dcc2c140a98d4a 0x2ac41e88f30906 0x10ac21440f78d4a) (w 0x244a07dc4b907be 0x24c425f8837075a 0x23cc0218835078e 0x1a94055883d0152)) (q (w 0xb76343820c83ef 0x3ea181c079191d 0x20f447986d705ba 0x1a6c02186a50156) (w 0xefc489883681f7 0xc0c07d84c1075a 0x7dc24584890e6e 0xf1c3ed862f08a2))) (q (q (w 0x2a44798043106a 0x2ac41e809d1082 0x13d452440fb8d4a 0xeb41df88371226) (w 0xf1c37284c1068a 0x23cc34d8043106a 0x210405480f7105e 0x1a94055883d013a)) (q (w 0x152c420404381f6 0x20f44798043013a 0x270a021c6a50156 0x1ba44868bc704d6) (w 0x10c419892d0fe2 0x2ac41e88f30fb6 0x274420869b0d4a 0xc0c08540438152)))) (q (q (q (w 0x10c0a989610916 0x1f6c04e88410152 0x1a94055883d11e6 0x15dc34385728087) (w 0x133405b8d98813b 0xa9c07c82e48153 0x3de0058840816f 0x248207dc2810231)) (q (w 0x3b424884a90d8e 0xb76021883e83ef 0x20cc29c815f0139 0x7dc33f86ef0cae) (w 0x20a20fbc2dd0d4a 0x1a9437887dd136e 0x41c0768a770a36 0x20f405580f70d8e))) (q (q (w 0x142c39b40f783ee 0xe6e3508d3083ef 0x1b844e1826b1375 0x14140fb43c78d36) (w 0x109c217857083ef 0x109e1a6854e87f3 0x17a214c26b0c99 0x209202fc06f0786)) (q (w 0x148c0b5442f85fa 0x3bc07287a282d7 0x2814333881281df 0x4ce0998432889f) (w 0x19ec1d68c8117cd 0x10ce07e84bd0982 0x117643d800710b5 0x1722236c3c30ed1))))) (q (q (q (q (w 0xafc16c83590852 0x1c2a214c29f09ba 0xb6e14f82bf05b6 0x72c557826b05d1) (w 0x1134186842884d7 0xa7c2c085cb05d2 0x121c3398215003a 0xafa214c0c10916)) (q (w 0xb6614f830d05b2 0x237419e82bb142d 0x19cc10a858109ba 0x306060848b090e) (w 0x30416c84290b91 0x27fc14d40c18b02 0x160414f80c10cfa 0xb6c10a821b003a))) (q (q (w 0x30433e8a7b0622 0xb0a060c29f0b02 0x8560cc85a50486 0x85409780f504d5) (w 0xa7c2c0801d0182 0x181c0e78404803b 0x16046dc8aa70b96 0x11b2060c01d053e)) (q (w 0xf343d4421b8b02 0xbac00e821b0f46 0x3062c080c11b72 0x73c14dcdb9070d) (w 0x16042e485c702e2 0x1e340594171803a 0x1a6c3218359018a 0x16046c780c11b3a)))) (q (q (q (w 0x2f62059c171053e 0x18b43b885a508da 0x27fc33e848f0802 0x2cc00e829f0b02) (w 0xa7c2c082148167 0xe1c20286068183 0x2cc00e85810436 0x2ce2c08db90182)) (q (w 0x9ac2e5805b0535 0xa7c2c080b30396 0xe12059c00d003a 0x6740b8c5a714a6) (w 0x17242e381cf070e 0x2cc006801d0b02 0x5c40ce809e8437 0x2aac10a835882e3))) (q (q (w 0x172c02d826b05d2 0xa7c2c08171039e 0x86c059800d003a 0x5c61e487688167) (w 0xb0c2d2833d0c59 0x16041c28bd9074e 0x169c0ce85ee842b 0x72c060812f042a)) (q (w 0x7414f85cb10fe 0xefc2c080b302e2 0xe9c0fa401d8166 0x72059c19d002a) (w 0x331c553401d8bd2 0x30614f89c905da 0x205a0e5c5110d85 0x384a0fac8150092)))))) (q (q (q (q (q (w 0x26f42d141998332 0x20f453a88d4842b 0x4418421b911e 0x227a135c82f107a) (w 0x295214dc88f0092 0xaee196868f0ca2 0x337c16cc3190f6d 0x2f8c40b8007104a)) (q (w 0x24ca16dcde31046 0x2052186c5050a16 0xa943c042db85b6 0x282c17382030623) (w 0x17c41ba82f10106 0x18e45dd87de8633 0xcf634786b71592 0x17c4d0814105cd))) (q (q (w 0x4e4171405f839e 0x31e24382a7018e 0x54c0ae832d10a1 0xffc1f7810d0e6e) (w 0x4e617984050816 0x4e2063c0c70219 0x265a02fc0c700be 0x332445c40c79482)) (q (w 0x31e19980c68273 0x820a0c097033d 0x2645f7402182aa 0x5fc0f0836b0fd6) (w 0x5543e387f50bc6 0x1e403f802109c2 0x54c08582ed00c2 0x17c0638333132e)))) (q (q (q (w 0x1dc2010c00d01d6 0xe7425385a3085a 0x20f202fc5810bd2 0x1a9402f80210272) (w 0x8600683ef1bc6 0xb6c02fc1c70631 0x3407584910042 0x92c20b89508043)) (q (w 0x2e8c1bc83730d62 0xc2404d4099976e 0x199c4d6409b876e 0xdc411586ac818f) (w 0x57c53241398662 0x92e2ec8e0c839f 0x1d5a16dc50d0f11 0x14c41c5430981e6))) (q (q (w 0xdae2a1871e8633 0x2eb21c5c1610e75 0x5841a143a78a16 0x662a680188687) (w 0x1c5a1dbc5ff0c41 0x12c04d43c988d6 0xf3600686968137 0x9f2202c5d711e9)) (q (w 0x177c193427d8bae 0x102e5ce87e2864f 0x2620bac08502e9 0x5640384099973a) (w 0x228c68c884880e3 0x11b61cc83e68853 0x2312247c5e51049 0xa743a744ad8bb2))))) (q (q (q (q (w 0x12041c687328973 0x11dc0248d17075a 0x2662264c0010ba2 0x140424a86b10836) (w 0x36c06e833301a2 0x12424784770992 0x7438d85810b0a 0x41258c891c02)) (q (w 0x1242478477152a 0x183c693441b8002 0xe342498cdd173e 0x2c2420d4493865a) (w 0x1240008477091e 0x2c2473187948837 0x12423b8001095a 0xe3403344ad8836))) (q (q (w 0x125453f8b0300cf 0x42e884770a02 0x161c04f44c98836 0xbdc0ca8c8d1b72) (w 0x174402484c9107e 0x160420d80830002 0x5dc1ba44cb895a 0x34c43e82b710ae)) (q (w 0x174426587850656 0x106c024800d0002 0x132459442b7895a 0x57c0248001056e) (w 0x125c5ce8740856f 0x341ac4375892a 0xdd650a83748837 0x12b645d85e31049)))) (q (q (q (w 0x132660c8af50cdd 0x1eaa265c21115c1 0x13361c383891af2 0x137634884c70d5d) (w 0x225c272c049110d 0x191462383dc8a93 0x155e2f684d70776 0x160e2f483a10b4d)) (q (w 0x161e2c085e9125d 0x222218bc155062d 0x114a2c8c049000e 0x10e462244538832) (w 0x1c40a45b18876 0x364405545c7904a 0x87e299821e8b97 0x181e2b984230aed))) (q (q (w 0xbe4310cd13107d 0x1fb442b80bb1122 0x2ee21788250bf2 0xbd442b82fb0c41) (w 0xc1c285857885f3 0xbe4448821f0f9a 0x44a17cc15f18ca 0x57c17c868b07b6)) (q (w 0x188617a8d2487b7 0x2ec7138d231175 0x142c448883f01a6 0x15dc299853d060e) (w 0x215c0af83db0af2 0xab42e543db8fba 0x346217cc2f907b6 0x2b1c1c143db8656))))))) (q (q (q (q (q (q (w 0x22821c1c2fb01d2 0xe0c055457981da 0x34bc42b438382be 0x1bac46c838301d6) (w 0x22ea1c1c2f901b2 0x2ee14980bb024e 0xbe405d858b1549 0x57c72040bb8aa2)) (q (w 0x2ee1c180bb10ae 0x2ec05582fb1875 0x19d449340bb8706 0xbe62ed8af6824f) (w 0xe0e2ee81b111d9 0x172e24285051971 0xafc312c67b121d 0x19360768c2c8c8b))) (q (q (w 0x445086518a96 0x6c446286451122 0xc6c21381db11b2 0x254c3e8828106f2) (w 0x5dc4128a31115e 0x3a2c41f819d095a 0x8b44a987d0895b 0x209425682c50636)) (q (w 0xc6c11644ad855a 0x12b40398ad30fa2 0xadc46a44ad904a 0x338445746458176) (w 0x2cd2341c8d90c8a 0x11dc4a489750b1a 0xdba34bc2930002 0x624113837902b6)))) (q (q (q (w 0x21ec37b873103ae 0x2a5a157c83f055e 0x313c4ec88c50352 0x26cc1948b6f0f16) (w 0x1c142ef88bb055e 0xeb406c869701aa 0x233425888e1145a 0x79400085d110f6)) (q (w 0x191445788d508ee 0x377c17b883f0526 0x3364627877e8d2f 0x1e1c3a58495071e) (w 0x1bfc3828d5307f6 0x3546a8831d0652 0x23344a489b3019a 0xaba34ec29310f6))) (q (q (w 0x354c24b849500ce 0x174443d88cd0e12 0x148428e869d0002 0xbdc41f81e50d2e) (w 0x235434186c71bbe 0x19e23b8645115e 0xabe06a802f12e9 0x232c68b85af0135)) (q (w 0x26e00080db1b5a 0x19c384858d1949 0x147434e82af0136 0x20fc0f286970a42) (w 0x21ec4668ddf05ee 0x432288af08ee 0x75c34186c711aa 0x2354594800080cf))))) (q (q (q (q (w 0x191462f88ae8137 0x344209872c855f 0x13d437c849514f2 0x11dc46685990fa2) (w 0x26c2c2851d00ce 0x191445782af0a42 0x19c6348bfa80cf 0x2354000848f0136)) (q (w 0x290c4fb883e80cf 0x19c32288af08ee 0x26a157c5d10137 0x139a04dc0670bce) (w 0x354066887b119a 0x22ec14989af1bf2 0x20fc41288c50136 0x76c1428da88137))) (q (q (w 0x252406a80cd03ba 0x2b9c41281b1055e 0x77623b883f0136 0xa4c466878b05a1) (w 0x21ec0be870502f2 0x11dc57381b101b6 0xa4c0d882d5104a 0x20fc04d81dd104a)) (q (w 0x36e62783228137 0x23140338d2d0135 0x35dc0bd8bbe82f3 0x1c1437f80a10e9e) (w 0xc2c6d682d70b6e 0x1d720eec57d0362 0x43c151830b80f2 0xecc2dc43238c52)))) (q (q (q (w 0x233401181dc8767 0x22ec2be83b310f6 0x26c17d86890be6 0x5e441281b100ce) (w 0x3645fd8477055e 0xbec34485f30646 0x37a2011c0670136 0x2efc30a8df91cf2)) (q (w 0x9ec301409b82fe 0x2efc30a809b019a 0xa0c4ed839102fe 0x233445d85ed118a) (w 0x2094157806710f6 0x3684033809b8be6 0x366c05541798046 0x1bc4011885700ce))) (q (q (w 0x26c32281790d8e 0xbbc344409b80ce 0x215c533806682f3 0x19c68a809b0046) (w 0x2fec3128b208047 0xbdc011889119f6 0x2c2c33d8aba80cf 0x434089809b97f6)) (q (w 0x130c2ce888083bb 0x160413dc4890a86 0xa8c2aa82c2855f 0x5544cb831b0616) (w 0x57c08580610506 0x209417d88d5091e 0xd2191c36f05ee 0xeec2fd819d059a)))))) (q (q (q (q (q (w 0xc1c3e683df07ce 0x243c28585050cee 0xbdc4038d1f073e 0x4145fd815f05f6) (w 0x432166c8af0646 0x22bc0af8a310136 0x46c18a409b859a 0x42c18584870e16)) (q (w 0x23da08dc09b0aa2 0x108c37a8307088e 0x23641d6851b07be 0x12144c484b50966) (w 0xe7c48788a108ea 0x3640828bfb01da 0x15444038d1f0236 0x7745ac82fb0136))) (q (q (w 0x33ec0b4830a820b 0x68426a411b821e 0x33ac1cf8ab107b2 0x40c074809b0aa2) (w 0x4140768bfb0202 0x40425688d48203 0x3ac450885700ce 0x26c0818bfb01da)) (q (w 0x13e43bb4101820a 0x40e2b0855f098e 0x117c22d825d12a1 0x153c629834b0206) (w 0x23341bc832f063e 0xa040a9809b10f6 0x5743e88067104a 0x2d6408d4067820a)))) (q (q (q (w 0xc52033c10100ce 0x19c45084830cba 0x19e04d85510202 0xde204dc6c71b3d) (w 0x8c2bc410182a6 0x182a081c0671122 0x224401188a101da 0xa7c172410580ce)) (q (w 0x5a65d988c48237 0x231449883bf0e71 0x1b4c0d481b10c5e 0xefc0b441a1946a) (w 0x68428d84c1075a 0x123c01188a10206 0x19c4488105104a 0x4320b4c8d9069a))) (q (q (w 0x215c5ac81a181e6 0x224401188a102d2 0x26c42b416980ce 0x2cdc6d188c48137) (w 0x1f44030830b0502 0x26c08188e90216 0x224441280231142 0x26e0b4810500ce)) (q (w 0x40e073848b15e1 0xbec6da830b0221 0x8c450809b11aa 0x228407680671122) (w 0x26e03388910046 0x26c0a984f50ac1 0x19c44880bb115e 0x5743e8410591aa))))) (q (q (q (q (w 0x26c082846102d3 0x41646a80bb115e 0x22bc3e884f51921 0x26c0a9815f02ba) (w 0xf9204dc0671122 0x318421b41dd877a 0xc1e2ea8bc4859b 0xfec1a8872b1b8d)) (q (w 0xc2e336847908f6 0x16043ec8b4b0b91 0x14fc04e43158bd2 0x95c1b8409d82be) (w 0x1e0c08c84630cbe 0x185c436875304ee 0x20e435786b10d22 0x138c0fb84351056))) (q (q (w 0x41c41e879d105e 0x33fc3dc41f79066 0x83c2c943238d82 0xdc4331869104ae) (w 0x16f421d893d1592 0x18446868bbb0506 0x20e416e83330bc2 0x1bac690420f9056)) (q (w 0xd461e18c3084af 0xdbe30885e11a19 0xf9a1c8c6eb0e01 0x16aa03dc3a100f6) (w 0xaac33e43b3884a 0x56427d85608557 0x8fc212814087b3 0xae465587710902)))) (q (q (q (w 0x104e1a68cec8283 0x2ac08387551065 0x31606282aa8157 0x3d43d8818f19a5) (w 0xf1429a8d6881eb 0x20bc700879c820f 0x75c055883d01ee 0x20fa0c7c043107e)) (q (w 0x20bc02182ab8042 0x20c4055883d056e 0x237a0c7c833031e 0x3a6425c43c58932) (w 0x20e430b83c51826 0x37145d183d51056 0x1a3c41784f313de 0x63e16e818f1082))) (q (q (w 0x63c07b88f30555 0x17a0c7c0ab107a 0x3ac0c7880d0fb6 0x63e0e3892500bf) (w 0x7f4659823907a1 0x35242f589150322 0x3d448a42ab838e 0x63c15585f1034e)) (q (w 0x25940e3805f0fb6 0x203207ac1d7058e 0x20f20c7c0f5041e 0x69e07a80ab1c02) (w 0xe7418a8b470b45 0x69c13582830bd2 0x160405580f5101a 0x8520c7c18f106a)))))))) (q (q (q (q (q (q (q (w 0xefc24041a78c4e 0x20d41d085e90b02 0x3d44068043041e 0x85634d86f481eb) (w 0x1bd207ac0f5031d 0x1f6c62142ab8086 0x152c0c780f501fe 0x10ca02fc18f00be)) (q (w 0x210458e876f068a 0xec433983ad043a 0x1764641853902be 0x17c41b80ab107a) (w 0x19ec28d8c8681eb 0x6a433182e91526 0x176407585bb0b6a 0x2c7441b80ab107a))) (q (q (w 0x31ac16e40ff80be 0x63e02f88370a36 0x12442ec8d6904d5 0x2ac41e805f106e) (w 0xd1407f418f831e 0x9ac0c783ad0ede 0x17c41b883d0bb2 0x6ea07fc0ab0922)) (q (w 0x21041b0854b0556 0x176413580f501fe 0x17c41b80ab107a 0x20fa07ac0eb0922) (w 0x20bc07b88f30cae 0x3fe055883d01ea 0xccc04cc0990ac1 0x3fc419418f89f6)))) (q (q (q (w 0x9ae19981f681ff 0x83c43a42ab8aa2 0x33ac65c8b33106a 0x9ac07a882f058e) (w 0x3fc2a8805f0f2a 0x20bc07b88f3107e 0x83e055883d01ea 0x1f6c40689651655)) (q (w 0x20bc1078487058e 0xaac191426b81ea 0x20c423a84b10a36 0x83c24188f3107e) (w 0x17c3ca80f5105e 0xf7a155c0ab107a 0xc56675839f0d0e 0x75c1ef839d0bf5))) (q (q (w 0x1ec413589e119a2 0xeb418183151666 0x17c05587db0556 0x20bc1078485090e) (w 0x1c0a02fc0ff01ea 0xb41ca40f58696 0x2d3c6028cc101ff 0x30ac20587510eca)) (q (w 0x27043fe855b0ac2 0xa401781e0841f 0x20fc32b88328053 0x302c16b426b8086) (w 0xd340d885dd1766 0xc5629f826a8557 0x380459180811269 0x9ac055883d0ba2))))) (q (q (q (q (w 0x2040fb83228103 0x20bc2a883150666 0x20fc1358831056e 0x206055883d11e6) (w 0x20f447986c1107d 0x210404087b90156 0x9ac04e88408103 0x2041e4826a813b)) (q (w 0xc56238826a83ef 0x29ac40681910b51 0x1cdc6d881b10842 0xf04339867711da) (w 0x320c41a83ad0886 0x183c30883b101da 0xc543dc82870cc2 0x14dc3ed809d0ada))) (q (q (w 0x115c420808104d6 0x20a40fb8795106e 0x276055883d00be 0x2c8a0fbc4070735) (w 0x1ec42e88e0100f6 0x2ac41e8e030f3a 0x9ac42081030a6e 0x58c04080f7105e)) (q (w 0xb7436d809d04d6 0x20fc353879c80f7 0x20bc055883d0086 0x20403d80d90426) (w 0x364260826b1082 0x2104040853700f6 0xccc147404384d6 0x10c02f882905ba)))) (q (q (q (w 0x17e0af84de8087 0x225203dc0cb1bc1 0x1ed4600408198be 0x10f42da409d9582) (w 0x141c2878c008157 0x14c429d8c0081ef 0x6c406386ce8427 0x5743e1426b869a)) (q (w 0x2dbc3878e1685bb 0x7847238293135e 0x178414181db035e 0xc6e3431582fe) (w 0x26bc5b78707062a 0x391c44d834d0526 0xc561a6828306ee 0x2242191c6a10dc1))) (q (q (w 0x1f417f439b89ea 0x13921e2c10b021a 0x3a42bf43c9800e 0x101e29689b287a3) (w 0xb02205caad1525 0x27a210c29f05da 0x10ee64e843781c6 0x116e45080231121)) (q (w 0x307a22fc54103ed 0x2e1412c44638a46 0xd4c128863d036a 0xb541278ce4836b) (w 0x27a128c2931206 0x9665fa810b00de 0x251a1a9c5410781 0x10e42b043c18a16)))))) (q (q (q (q (q (w 0x17402883de88f7 0x123e19c81e68903 0x126645182b71125 0x146028804f05cd) (w 0x3e455081a50c8d 0x226415b888881f3 0x12e67188950895b 0x2252261c5911131)) (q (w 0xf2444b44c790d6 0x135617e8ace8793 0xae42d283a30c59 0x67e0cf85e70b02) (w 0x10c1d1c785108d 0x69c45b44df90ae 0x10041ce8770834f 0x296a0d3c581034e))) (q (q (w 0x34a40cf862d085a 0x1bc41fa84df034e 0x179c2c084d50936 0x69e2a8858a833f) (w 0x3924567849b033e 0x271c433419f959e 0x10060cf84d50922 0x27442ab89ab116d)) (q (w 0x179c7328581073a 0x126c0cf86ed1096 0x67e4308401108e 0x2952200c6ed0e91) (w 0x2ec45744d58cce 0xc8e298832289bf 0x212a272cd59013d 0x215c1418dcd1a56)))) (q (q (q (w 0x2134538880f1992 0x10a0cfc9a9033e 0x67c55844e79992 0x138c3f5419f9bc6) (w 0xc744d7447f88fe 0x332445044f9852a 0x1fc0ae8a648a5b 0x15065fe89508a6b)) (q (w 0x1240118c6d033d 0x1c3469680431146 0x13740c745439a5a 0xb1c53883e0831f) (w 0x1bc21f0c543033e 0x4d402145438ace 0x14143784555904e 0x150c1f283bb1712))) (q (q (w 0xa8c16180c30d72 0x29c46ac84870aaa 0x17b404787d9117a 0x67c1f088931a42) (w 0x236469684e68aab 0x29c44138d590d72 0x348404787d9117a 0xb0a273c3e11126)) (q (w 0x1784719455f8546 0x22f403f87d30502 0x18453888270fb2 0x139c2af80430aaa) (w 0x139e1f08893011e 0x1ae03a806b0f4d 0x1bc403ac5090941 0xd440e68471090a))))) (q (q (q (q (w 0xf8444985ed1a42 0x11c44d586f086a3 0x27c1cf83e7039a 0x224c69085ed06a2) (w 0x22c20e6c4e707c2 0x23642b3845707b2 0x33ac2118b891356 0xf8c1e183bb013e)) (q (w 0x28e4021435187ce 0x135c33c82c30aab 0x150c28486b903d6 0x209c04785671162) (w 0xe7c04f83c307ca 0x139c6908a7106a2 0x150e1f088930bda 0x111c26b86770941))) (q (q (w 0xf0c1f2839708e6 0x34841a8839f013e 0xf8444985ed09ce 0x7360e688b10a86) (w 0x7346e6836f0175 0x27c1e183e508ae 0x34842f68351073e 0x224c04787d9117a)) (q (w 0x139c538882707c2 0x159c4778272839b 0x19dc56c838884e7 0xd462f6849f19d6) (w 0x108c23985bf0aad 0xf5c13988b106a2 0xf844498d211016 0x1ae27381cd00d6)))) (q (q (q (w 0x17b41ee83c30595 0x1ae03584e7039a 0x734035839f0e69 0x1ae1f0889309ce) (w 0x73617d8d850941 0x3972139c28719c5 0x9fc3588ba30c2e 0x17340f583e484ff)) (q (w 0x92405242cb87c6 0x3740158704814b 0xac415983050f16 0x144ec82d51b5a) (w 0x12e206ec293058e 0x3a421b4351940e 0x5d6023817486df 0xd3469789f1056a))) (q (q (w 0x5d416843d78526 0x309a0bac29305a6 0x34bc4f880d90352 0xd341a581f887c3) (w 0x67c1a6806a886f 0xfc632083f0893f 0x181c4998cc917b9 0x14fc68884df02be)) (q (w 0x126c1f88d910086 0xc8e1a286eb0646 0x2ce4452858b159d 0x1b9c26f8819065a) (w 0x12e6696804287e3 0x127c1918d2107e2 0xcac021432394e2 0xa0c1b885ed1486))))))) (q (q (q (q (q (q (w 0xfc61918a711032 0x6c00f85ef0e5d 0x127e287850d002a 0x2e6c40d858b0935) (w 0x137c17d8043065a 0x2ac417d80430ebe 0xc8c1f88dcd09be 0x95c035432394e2)) (q (w 0x50212bc3f10646 0x5062c085ed1486 0x2e82191c3f5073a 0x163c4e543f181da) (w 0x206a24dc6111446 0x8e470c44d7896e 0x1fc52180af04be 0x135c53885810bce))) (q (q (w 0x2be0ae825714e2 0x1fc1cf83d10215 0x97e0ae85ed08fa 0x1604521877d0479) (w 0x12e211eca710bce 0x97c44384771612 0x2be35280af047a 0x54211ecad915dd)) (q (w 0x1b64062838501c6 0x1f6437886d70daa 0x15440cf82c70572 0x95c6588581001a) (w 0x1a142f38a431a42 0xa4c196823d11e2 0x1a940cf8a430086 0x95c65885e70b02)))) (q (q (q (w 0xeec1d0809682a3 0x179c0a8800f1866 0x29c40cf82c70b02 0x10c196822c812f) (w 0x29c440d85ed1486 0x2bc04b87c704ae 0x115c1ec8256812f 0x54c4324097812e)) (q (w 0xe844c5814b015f 0xc8c36c80c50282 0x1bc436b86d507ea 0x154416382831a42) (w 0x67c53888170d4a 0x95c44b8cb10b02 0x25e04b8d2d0086 0x184412b84f319b9))) (q (q (w 0xcb45ab40c5812e 0xe7c11880148283 0x3a407187991852 0x5043db814719be) (w 0x10c12b8a7102b2 0x348437885ed05f6 0x205435282570aa2 0x25c5388cc9018a)) (q (w 0x25e55882fb0086 0x348433b8b750de1 0x67c16389c5077e 0x1a9412b855114e2) (w 0xa0c72c4097812e 0xf1a071c34d018b 0xcac1b940e98dce 0xd3412b81590283))))) (q (q (q (q (w 0x67c69086e700d6 0x1ae2f68a430086 0x1ac41281050aa9 0x25c12b8a710cfe) (w 0x25e00d87a480d7 0x1b42082ce451869 0x52e235846513c2 0x5461e18ad907c5)) (q (w 0x20920cfc01517c1 0x16416542318666 0x21146c2404f809e 0x8dc04540598942) (w 0x25a045c0ad014e 0x6c0cf401f803e 0x25e3478c108037 0x67e5d480f704a9))) (q (q (w 0x8de2848511003d 0xaca12ac531003d 0xa4c29789a50252 0x10540f842578666) (w 0x4da0f8c65b0cc2 0x1a045ed41378dda 0x2e5400f425f8c22 0x1bb42868137074e)) (q (w 0x7c4f081dc826f 0x18540c28cba83bb 0x20642cd88268573 0x1efc393830c8597) (w 0x20540af83238dd6 0x3d21c2c8191a26 0x3c43940f5868e 0x128c1818a43181e)))) (q (q (q (w 0x13841ce85f300d6 0x12a440a87d7074f 0xb941ae81d28787 0x2cc43cc82a705c6) (w 0xf461cf8c0e86bb 0x15121facd910085 0xafc021447d8a9a 0xfc61dc83f0857f)) (q (w 0x128e2d885250ab1 0x14aa25cc0010b8d 0x1ac41144d789ba 0x120c06144e7903a) (w 0x23ac47d88268a13 0x203c24180c31266 0x134c509839f0f96 0x120c25d851b0fae))) (q (q (w 0x120c2508cad01b2 0x14ae3758d9089a7 0x1bbc318806b1039 0x1e14021452f904e) (w 0x154436386f11b22 0xc0c0874531904a 0x258424580ed0fae 0x150c3c289388a87)) (q (w 0x205433f8531104e 0x2982298c509104a 0x27540ac83790552 0x10c33f89391076) (w 0xcb427d8a588a87 0x170c573880e8a8b 0x20442ad8e0b0dfe 0x209c035881d103e)))))) (q (q (q (q (q (w 0x13ec06480cf1572 0x104441d80c308ea 0x150c0ac88170a8a 0x1eda061c531104a) (w 0x13cc63c815d150a 0x24e40618815104a 0x205441287850cfe 0xcb452c40c38186)) (q (w 0xdac1f889328823 0x14c630b86b088eb 0x1c4a061c0c308e9 0xa8c021447582ba) (w 0x1a242cf8ca68547 0x16425084a70cf6 0x10c33f8939039a 0x206c2e9849a839b))) (q (q (w 0x1ac40e84a7073a 0x2094279881509c6 0x138c19681cc8a87 0x20942a184f3102a) (w 0x18441e1881a839b 0x73440b878519ba 0xf620e6c8250186 0xaa43db83c388c2)) (q (w 0x20940e6867f1272 0x18e45d2865e839b 0x2334003888a8a87 0x3c60788be28a8b) (w 0x10a0c6c18d0085 0xaf402142fb85f6 0xb061608042857b 0x10a2aac8dd0085)))) (q (q (q (w 0xb0c02142ef85de 0xb1616280428587 0x10a17bc2f70085 0xbac02141938326) (w 0xbb6176804285d7 0x10a14fc29f0085 0x65402142a18542 0x6760ce8042832b)) (q (w 0x10a17fc2ad05fd 0x247c021433f867e 0x156650c80428aaf 0x10a2afca1d0085) (w 0x2c4c021456d9486 0x15fe54880428af3 0x10a2c6ca2f0085 0x1e34021458f933a))) (q (q (w 0x166e56e80428b33 0x10a2cec2ad1085 0x3234021459f939a 0x16c63f480428b5f) (w 0x10a2dccaeb0085 0x2402145bb9392 0x16f66dc80428013 0x10a034c2ad00d1)) (q (w 0x27540214035806a 0x170e75180428b7f 0x10a1fbc2ad07ed 0xab410d45cd92aa) (w 0xfbe1f780428437 0x4ca059c0b30085 0x3040214133855a 0x6660cc80428183))))) (q (q (q (q (w 0x10a00ec01d0085 0x26c021411b8236 0x19e03380428137 0x10a2f3cc250085) (w 0x108402145ed9b0a 0x5e60bc80428843 0xf1214bc2970085 0x16402142ad855a)) (q (w 0x10e295804280b3 0xf16447806b1111 0xd42295c5810b05 0x18447028e8d15b6) (w 0xd462ef8c4d0d1e 0x38841808ba51c99 0x32fc0f38e050cb6 0xc063478e95188a))) (q (q (w 0x1b8a2c1cab50f51 0x226210ac6e5042a 0x19f22f7c3c50092 0x1eb2301c6a30542) (w 0x2ee44a8460788ca 0x13f63088e8d09fa 0x15dc3038a9f03ed 0x152c1c941f78a6e)) (q (w 0x1cf416f86e48c17 0x130438e86410be2 0xefc25d86770ce6 0x9b4187814c85bf) (w 0xb0c1208a6b0dca 0x1df458a85a90cf2 0xe840ce852b007a 0x1864743818a829b)))) (q (q (q (w 0x13dc298418b8c22 0xc3e176855484db 0x191a266c00d0999 0x375227bc5070a1e) (w 0x14c634788df0272 0x1556168866b16ed 0x10ee563843b0219 0xa5a011c0490045)) (q (w 0x6c42aa429781e6 0x1fbc68a83a68aab 0x23f416a46259106 0xbec51842d58526) (w 0x21240d882d48c4f 0x2a0440b806b1132 0x14b20e7c1cf0c4e 0x73a16ac8491006))) (q (q (w 0x4d416a41cf80f2 0x227c5408897102e 0x2a045a6881685ab 0x228c44b806b1132) (w 0x379a313c2fb18e6 0xa7c0bc82e50ba2 0x228c31388490612 0x226416a82fb18e6)) (q (w 0x225c44f81cf00d6 0x189e2718b0685ab 0xb9c153815f0b05 0xbd469c834505c6) (w 0x18c409d88490612 0x1bac45088a30d1e 0x1ac44c87010dda 0x73e44f82d5039e))))))))) (q (q (q (q (q (q (q (q (w 0x256a16acd15113d 0x262c086458381ea 0x57407d87c28c53 0x34aa31ec2d5102e) (w 0x227c17d86458502 0x5743e181cf112a 0x1a6233ec2d5102e 0x225453385d108c2)) (q (w 0x1f0c16a8817039e 0x19f43de88a302ba 0x1ac44c863d1142 0x109c4244681913e) (w 0x1f0c0e788950d02 0x228c16a881702ba 0x18f4450867d0f7a 0xbd45868427913e))) (q (q (w 0x1c0444f463d913e 0x1ac44c8e67112e 0x228c373863d1092 0xb5440b8283113e) (w 0x18f442481b113e2 0x205c44f806b1132 0x14b444b463d85aa 0xb5616a863d102e)) (q (w 0x104419684931ac1 0x22842f9841189e6 0xb540e788950c7a 0x227c16a8625113e) (w 0x312406b8030839f 0x2122018c15919da 0x205c148829f1b2a 0x434563898a85ab)))) (q (q (q (w 0x227c0e782fb084e 0x1a4c3088d54839f 0x109e3578d6d0d62 0x124e15f867b1a0d) (w 0x57444a822d0f85 0x124c18d810d02be 0x341a249c19d1316 0x18b2249c4930bda)) (q (w 0x166c34f452d8d76 0x124e2498817032a 0x262c3d4806f021d 0xb1415f819d0546) (w 0x6744c546258636 0x6a40a485b08c7b 0x9bc14381fb0f86 0x167c42485af0f2e))) (q (q (w 0x5260ca82c10522 0xa261448ca303f5 0x3641448d5b0f85 0x16bc3cb86250fde) (w 0xa84148859f1092 0xa260a481950582 0x52414481010211 0x5262d787970c4a)) (q (w 0x2262144c00f1315 0x3643d482d50a56 0xa8c0a482890582 0x265a144c63d0582) (w 0x5260a488170c4a 0xa240a481530219 0xff4234808a8293 0xa2617f810e8117))))) (q (q (q (q (w 0xa2409e82ff0225 0x16a4122803c8513 0x2a8c144419b8336 0x31ec37742458dca) (w 0x35ac25c42898de6 0x2e0216ac817104e 0x2e7c15888c50cd6 0x1c31685a902ee)) (q (w 0x105c11783b68973 0x31843358d63069e 0xa0c65a89a519aa 0x12e444c86310b6a) (w 0x12e6271832b0b0a 0x228c04780070301 0x138c24882d50972 0xff468d85168303))) (q (q (w 0x20b451c88ac85ab 0xa240c0882305aa 0xff41d685d1090a 0x19dc0cd82451aae) (w 0x11341de844b070e 0xf7c1f385f30bd2 0x13841818247073a 0x60600686730906)) (q (w 0x67401a852d0585 0xe1c6ab819b0302 0x19dc33d83fd077a 0x1384006830307be) (w 0x2c3c4cb4035873a 0x14840c74181825a 0x205c40c82310ab6 0x6045888996831f)))) (q (q (q (w 0x16a40a98177031e 0x1444216810b00ce 0x3046ab83c109c6 0x6c1238677010a) (w 0xf2c02d8481090a 0xf9c2f48483006a 0x34181839d07be 0x3a4c174406789c2)) (q (w 0x43c0a9832b05fe 0x12042f9867b0216 0x17a424183cb00b6 0xc0c1ce83df07ce) (w 0x138401a8067001a 0x108c28b4035848e 0x56221801480cf 0x3401a814b00cd))) (q (q (w 0x19e6ab84e1090a 0xf8c21284430035 0x19dc1ce85f71252 0x13840068303090a) (w 0x274400a40c1806a 0x5633b83e30b3a 0x1f0a0c0c237094d 0x1c26388170c8a)) (q (w 0x916318865e8337 0x208c45686450f9d 0x9120cdc4830336 0x208c46187cf050a) (w 0x604233819a848f 0xe7403380150be6 0x3401a814b0606 0x5606084e1090a)))))) (q (q (q (q (q (w 0x66412383eb11ad 0x1b7412288d680cf 0x230c22b80670dea 0x19e41187cf050a) (w 0x229c45882830e51 0x12ac46741819032 0x138c22b81810ac2 0x18c413588488303)) (q (w 0x205c44c88a305da 0x1f0a0c0c1810926 0x1c26388170a9e 0x1b7437283450dea) (w 0x17442f480670302 0x119c221844507c6 0x108c1d3801b088e 0x52c06080151aae))) (q (q (w 0x12142418303006a 0xe7400686730cee 0x2dec00f401589c2 0xe742e5850b13c2) (w 0x138404f806f1972 0x341a01ac015121e 0x14342634015802a 0x121c242801a80cf)) (q (w 0x16e02d86b28037 0x16aa060c54d1805 0x2a24258414b98ae 0x6062908633075e) (w 0x564408818f1049 0x154441284fb1032 0x66601185c6831f 0x66e357869104fd)))) (q (q (q (w 0x12cc30f861d1551 0x1ac41b8881b0d22 0x8c43f386af144a 0x204440f80eb101e) (w 0x66421a80070aa2 0x9bc06c8e7d102e 0xe401b84a709c6 0x42c04580a7015a)) (q (w 0xdc201bc16308d2 0x138c1a282310336 0x1cc63b85b30716 0x1c408881f006e) (w 0x39f440b8199086a 0x66201bc09502c6 0x1edc73e88170d82 0x6c2504037806e))) (q (q (w 0xde01b830d0782 0x63a053c5211321 0xdc40c84a9000e 0x26940058826806f) (w 0x120c52886a50462 0x134a056c037102e 0x2b441285c10772 0x205c4ac8037102e)) (q (w 0x1d400f4037806e 0x120c03ac937185e 0x30c73e8818815b 0x30e01b8823015a) (w 0x1ac40e8d35101d 0x208a0ccc0371046 0x6660cc80370c42 0x209c191816105b1))))) (q (q (q (q (w 0x58601b88230332 0x2ea0ccc6070add 0xdc4118161026e 0x1ef40a08938826f) (w 0x734688834502b2 0xdc41181371032 0xcd429a87b68283 0x30c01b882314ba)) (q (w 0x5860a081371032 0x209c0358c971039 0x4dc40c80c314ba 0x208c0a08161007e) (w 0x1ac73740c3806e 0xdc41180c30a36 0x144423e4137901e 0x209c37388050186))) (q (q (w 0x4de01b8823026e 0x43c179806f06b9 0x50603582f501d6 0x4de01b8823026e) (w 0x146c413803f11bd 0xe1409b88250186 0x7343ee83f5101e 0x58601b8823026e)) (q (w 0x31120cdc8cb16b5 0x58437588270a5e 0x30c28d81cd1032 0xdc4118137104a) (w 0x37b4117829e806f 0xfc1a6804b17ce 0x6a41278667068a 0x2f2c54986d30816)))) (q (q (q (w 0x1b1c40f85d9081a 0x218441140c38c62 0x12e0258dec826f 0x1c020b0c31d1235) (w 0xfc64b422f8dda 0x30c4118aa505ea 0x20546358023102e 0x2052123c6c7006e)) (q (w 0xf1a13fc03718be 0x1f5c0fa86e90a6e 0x14dc67f4285806e 0xa2641286c10f6e) (w 0x209c13f8819050a 0xe444114285848e 0x20641428817056e 0x2054123882704fe))) (q (q (w 0x89c4d94247806e 0xadc0c7881884ff 0x208c0c7c81703ea 0xa1601b881500d6) (w 0x1e64619839901f1 0x181c082823d07ba 0x17a42c087d7153e 0x2a8461940f9877e)) (q (w 0xecc2394017802e 0xf8c08b84470066 0x8f216ac3a1186a 0xb543cc815103d6) (w 0x2f3c2f48581002e 0xa1400bc0f9077e 0xefc13d8247103a 0x20742c085e9050a))))))) (q (q (q (q (q (q (w 0x17a415740f9848e 0xfa00bc017077e 0x91e1a281eb8866 0x9ee31886c70ede) (w 0x18c42a18dc10811 0xd1428d81ea850b 0x7ae36386311a72 0x3e2157c8f90f6d)) (q (w 0x7ae00b881d03d6 0x19cc25d83ad04f5 0x312c204427b8d86 0x1d1c367876f0eda) (w 0x6e41b3843905ab 0x183c6b1865917be 0x146c40f8c6104f6 0x9ee318831b0952))) (q (q (w 0x102216acbf305a9 0x3e2124cba50492 0x209400b881d04f6 0x91c16a427b83d6) (w 0x1b1c254851b103e 0xd0c53042478c62 0x91c29287631032 0x10e472b8762848f)) (q (w 0x125407f849685b3 0x305420787650cd2 0x2a1a07fc6310aa6 0x115c07f88190202) (w 0x207c30d822b1246 0x18c416c84a91022 0x3fe0dc8037102a 0x1e6c267834f0d9d)))) (q (q (q (w 0x92421c8d63082e 0x18c407f8247050a 0x3e42c2827b1022 0x92c0f58017103a) (w 0x19dc48440ff802e 0x3e2080c0f90a36 0xcc3a141b989da 0x7ae1d085f3198a)) (q (w 0x169c32380330f21 0xe241d085a303d6 0x6e424584891932 0x3fc41185f30202) (w 0x3fe07c851b0fae 0x3a42f981cd0595 0x209c07c851b0fae 0x248c57c83768203))) (q (q (w 0x1edc530881902b6 0x45e22b81170c0e 0x2ce31181330165 0x34c405982890de9) (w 0xe8433b83b90c8e 0x40441187d7022e 0x3fc41386730912 0x3e428d8017103a)) (q (w 0x146c1d08117091a 0x1224339882701f2 0x207407f81011046 0x2e4c1c44017802e) (w 0x146c3eb848b002e 0x3fc413896101f2 0xdc40a818f002f 0x7341c888188167))))) (q (q (q (q (w 0x5c0fa80b31046 0x34d401140f9806e 0x208c035881d102a 0x3e441380370166) (w 0x4da00bc017102e 0x5e00b880f0166 0x11e4ec80471205 0x15b2059c6671ad9)) (q (w 0x18ac40740f98be6 0x14945b08811103e 0x56401b8815146e 0x158423082ae81ff) (w 0x138c28a815903ea 0x40601b8551002e 0x1a3c0358a931039 0xadc41185f30596))) (q (q (w 0x205401181011032 0x11dc1ba4117806e 0x5c27185850046 0x14a429380230d1e) (w 0x208c2f982cb022e 0x206401b8815056e 0x162c38041178202 0x40440c8aa5045e)) (q (w 0x4de6bd80168267 0x40c3cc80790299 0x1f5c17f8137104e 0x4cc08b881712ee) (w 0x15ac2b18231104a 0x4ce00b81011032 0x3cc6fb8bf50711 0x158c2b58133190e)))) (q (q (q (w 0x205c4bb80170fae 0x4ce0808819022e 0x4dc413815f03ed 0x45c40b81011032) (w 0x4cc09bc231104a 0x4dc2b58c9e8267 0x45c40b80170266 0x1232099c1011032)) (q (w 0x243407387990742 0x141c27b893308ca 0x25dc00b87d70a1e 0x45c40b81011032) (w 0x17ec61b40178266 0xff400b803705be 0x174c27340e78772 0x40600b881b1912))) (q (q (w 0x45e30882310d61 0x206c02480230a02 0x4ce01b8815002e 0x5c40d81171049) (w 0x1bb42008944822f 0x45a09bc133102e 0x205409b88250a02 0x144c0744137806e)) (q (w 0x1ac373845f187e 0x4cc40b87d70a96 0x3a640c8037039a 0x298417d815d18f1) (w 0x56401f8d1306ee 0x206401b8815101e 0x3a60a0813701d2 0xe341d68d8113bd)))))) (q (q (q (q (q (w 0x20742fd83e7195e 0x5c40d8037102a 0x1fc08080e908ae 0x209c07980fe826f) (w 0x4dc1df86510982 0x11843db8c5f0a36 0x205427a81590ac2 0x3fe0998817006e)) (q (w 0x2e0c318843d0599 0x15f406183a5049a 0x205c00b881b103e 0x3a441181010266) (w 0x4061df83b08187 0x3fc40c80c3103a 0xd0a09bc133102e 0x5543db83b109ee))) (q (q (w 0x4cc40b87d7026e 0xc9c41280ff1032 0x207c40880171036 0x39a00bc0e91046) (w 0x3a40998817088e 0x181c24f856e81cf 0x24b4374831901ce 0x5c4138537022e)) (q (w 0x4cc40b80ff1032 0x39e29b8918802f 0x2a7c0aa80c31039 0x209c23886070f6e) (w 0x2054280882501ce 0x206400b84e3006e 0x3a6099881701fe 0x1edc58f80fd007d)))) (q (q (q (w 0x13040b18133102e 0x54c061881d077e 0x209407388270ae2 0x138c01b88150a02) (w 0x205c07f8819002e 0x205c29c80e90266 0x5e07f88190266 0x33f201bc507093d)) (q (w 0x1ac20e403f88de 0x11c73d40c390ba 0x31841a78dd481d3 0x18c469c8c6b1d2a) (w 0x1d8207fc68f140a 0x6a458d41178c62 0x4de196825e8267 0xe6a0a0ca510d5d))) (q (q (w 0x13d4423414d89f6 0x224c02488a282b7 0x211c15b8848831f 0xefc1ad41b99096) (w 0x1f0402487c2839b 0x7d61da8b8283d7 0x3002115c67f039d 0x8c651e86e50a9a)) (q (w 0x91e0a482ed1091 0xf7a102c205002d 0x5a124c42b084a 0xa8c1604195832a) (w 0x214251830a8497 0xa1607985b884f7 0x1ee11d8ba300f5 0x22e2144c5e50001))))) (q (q (q (q (w 0x177400042a3802a 0x1b60368016855f 0x5a160c68f1345 0x2cdc04f42018402) (w 0x29605289d88597 0x782166c417076d 0x185c63341bd837a 0xb66035889883c3)) (q (w 0x1f0c3e782b70f81 0xc361768d248617 0x5543e282ed0ab9 0x564186815301d6) (w 0x27bc3278cbe861b 0x15d41bd84e306d2 0x219a191c15308ae 0x11721a7c849000e))) (q (q (w 0x8c2a2435d8046 0x84e29b821286cf 0x48a1bac4c30bdd 0x151c16f41238ba6) (w 0xdee0358d3085bf 0x7e21c2ca150045 0xe0405441f98c02 0xe0630084368153)) (q (w 0x62a10ac06b0429 0x319404e418b8bfe 0xe1e3478a0c813b 0x1c520bec17d13d9) (w 0xbf400b438b8bb2 0x5a1c8c68b05fb 0x17d400b418d831a 0xe762fc80168737)))) (q (q (q (w 0x5a1d3c5eb002d 0x17c400b43af8bee 0x1f603e80168767 0x5a041c083002d) (w 0x64c00b407780ee 0xbc617880168327 0x5a175c2eb002d 0x70400b41bf837e)) (q (w 0x70e0e180168383 0x5a0e4c1c9002d 0x64400b41c7838e 0x65e0cb80168323) (w 0x5a0f9c1f3002d 0xbdc00b41c5838a 0x7f60fe801685ef 0x5a0fdc1fb002d))) (q (q (w 0x7fc00b42038406 0x7460eb81d0802f 0x68a0e9c1d703a5 0x75c2fd41a383ae) (w 0x75e0eb82fe83ff 0x1a2217fc1770585 0x20c1f143b785fa 0xef626a8ccc8773)) (q (w 0xafa1e5c32d08fd 0x8221eec29f05da 0x476158811d0cda 0x158421c84dd0131) (w 0x1dc05b809e8133 0x3ac179420985e2 0x20c10143e385e2 0xbc4041820087d7)))))))) (q (q (q (q (q (q (w 0x10260e2809e87fb 0x102e37285c51ad1 0x8561b186430429 0xd8e464806b117d) (w 0x38439880030311 0xc7419487070e06 0x6dc15982b516de 0xa4c168817505a6)) (q (w 0x20c079810e8007 0xe841ab40e185e2 0x3c1e841b7832e 0x24604881d28567) (w 0x1c9215ac4ef162d 0xb9c17283450cf2 0xb460e3892b01b2 0x27a169c07d0221))) (q (q (w 0x134223823d186a 0xefc5e785e90b02 0x8f62f183ca809b 0x54c2a580ed0799) (w 0x74a1abc28306f2 0xa9c05b82e306be 0x20c037809f166e 0x2de079810f00f2)) (q (w 0x1b721cdc39b076d 0x152c076837b08a2 0xf2e62081d286f7 0x163c26581d305c1) (w 0xbb414f83dd190a 0xf463638792879b 0x2a2c0a9854b0439 0xf443c288af0d36)))) (q (q (q (w 0x39942c543d19096 0x10362f98aa50e02 0x18bc3358bc30dc9 0x103e0d886c916ee) (w 0x112428d81a91811 0x25f220bc6310eb2 0xbc40798217038e 0x325c5f4876e842f)) (q (w 0x108e59b804c883b 0xbdc1624425914e 0x10b60c982c48857 0x174417780fd082d) (w 0xe74344417982f2 0x10d624589568867 0x74a104c1c70411 0x77a131c2e304c6))) (q (q (w 0xb9221bc2830bb6 0x1ebc07282a704c6 0xbd4035806f00f2 0x81412d820084c7) (w 0xb94188820284b7 0x6fc09742e585ce 0x25741ac82a505ce 0x249415384088623)) (q (w 0x10546d24359924e 0xec075825a8813 0x12a40078c0f19d2 0xe7404182fd00d6) (w 0xee1ce8a66801f 0x20c17e8dbb021d 0x179c372400f801e 0x36ec563813f027a))))) (q (q (q (q (w 0x2efc2db81770c5e 0x1ef44578cc90c22 0x17440d88b4d1162 0x17cc452857d001e) (w 0x212a09fc06b114e 0x43c344813f01d6 0x212c0d88436827f 0x229c09f806104c6)) (q (w 0xbea09fc00f00d6 0xbd442581b113e2 0x1ac453800f027e 0x2b9c06a8cf084c7) (w 0x22bc23b8c6d1026 0x17cc00a8e65110a 0xbec14988a910c6 0x4fc17a884b0362))) (q (q (w 0x22c403588a7001e 0x1b9c0f440d584c6 0x229466488af0d36 0x212c13188b101aa) (w 0x229c09f82f505f6 0x3fa007c00f00d6 0x131c45788a910c6 0x176400788ad0952)) (q (w 0x167a06ac00f115a 0x24fc15d413f832a 0x7a645381c705e2 0x71c178829f1c45) (w 0x3540f480d5114e 0x22b425484c7115e 0x1fcc1f741e9801e 0x543c2888484c7)))) (q (q (q (w 0x12a426388af04c6 0x4721f7c00f115a 0x107c2f1817f0002 0x1a3c19686af14aa) (w 0x107c1f788a4883f 0x131c45781e904c6 0x7a6254800f115a 0x22bc0f482571095)) (q (w 0x3c45684a9098e 0xfbe00a888484c7 0xa643a88333070d 0x4e429384c907f6) (w 0x22a4431834d1282 0x1a3c1c280d50b0a 0x212c1f7847710a6 0x22b426388af03d2))) (q (q (w 0xa3a06ac4a9001e 0x5dc21541398642 0x114c2ef8597067a 0x18e434785310c22) (w 0x4ec09c828f0636 0x2294131834d1282 0x1a3c0f4884b01aa 0x131c45788a910c6)) (q (w 0x35600788ad0952 0x1f1406c82f705a5 0x54c0aa8bb504e2 0xccc09cc37306e2) (w 0x22bc1ee884b0696 0x12a400788ad098e 0x354163879283d3 0x212c1a5813884c7)))))) (q (q (q (q (q (w 0x4e60f4831b04c6 0x232c62780a516b5 0xa4c203804706e2 0x1dc08440a58696) (w 0x249c0e282a7013e 0x54c1a280eb05ce 0xbc413b8a0106e2 0x41f741e9865a)) (q (w 0x22b413bc5e504c7 0x279a147c8a5001e 0xdc4127828f0bc6 0x29442581e904e2) (w 0x22a44318139065a 0x22b425484c7115e 0x4e606a88b1001e 0xb6017802d1291))) (q (q (w 0xbe25a843d0965 0x221400a823d1149 0x35449288b083d3 0x92c04f428f81b2) (w 0x7ce036807703e6 0x2bca14cc0d50f25 0x9e613c8bff0f16 0x131c457828903d1)) (q (w 0x7a600788ad0952 0x2b5419d875b10e1 0x2a5a153c3bd0c32 0x22b219ec1c7074e) (w 0xa9c32a800f04c6 0x4e406a88a9077a 0x22b425484c7115e 0xebc1024263801e)))) (q (q (q (w 0x1f4137884b05e2 0x66a153c2870f8a 0x62439880f5008e 0xa9c1498c6d0056) (w 0xcb44548863044e 0x22b425484c7115e 0x7a41318177001e 0x4a42134189914a)) (q (w 0x22a41498c6d0056 0x7a4131832d0272 0x22bc0c48a01114a 0x12a400788ad098e) (w 0x71c18986e08253 0xb8c17382110cea 0x212c17880eb0622 0x62443883450252))) (q (q (w 0x35445887f303d2 0x22b426386f5115e 0x752094c00f0952 0x7cc3e281fb192a) (w 0x90c2d286c1074e 0x166c2cf8211046a 0x6260ca82f7058a 0x99c0fd81f303f9)) (q (w 0x29ac09786df04c2 0x179c2cd86030312 0x1fcc0ca82f70bda 0x1bd445780d51162) (w 0x3c25488ad098e 0x229413b88a50252 0x330a094c00f115a 0x7e40c1830709fe))))) (q (q (q (q (w 0x1d3c465865b1732 0xd54198836906da 0x22120c4c6110bbe 0x4a42ef80010936) (w 0x22b425484c7115e 0x2b941bb419b801e 0xbdc33a828312e2 0x2cf20eac2c50586)) (q (w 0x7540bb85691566 0x66c18d832d0312 0x35445888a910c6 0x444286f50272) (w 0x22bc09486110bbe 0x3c45684a9098e 0xa3a0c4c29901ab 0x48c01788a7038e))) (q (q (w 0x1064332869112a2 0x337452a833705e2 0x218c0c48cc918fe 0x177c1aa81391152) (w 0x131c45781290c22 0x212c00788ad0952 0xb94100400f81aa 0x31140508012805f)) (q (w 0x15f431d86cf1226 0x6142c940138d1e 0x6c44eb40a18c3e 0x4a61408da281ab) (w 0x2b7a09cc037078d 0x3407384f7027a 0x242073c1f70fe2 0x14f400f40918126)))) (q (q (q (w 0x14143034093843e 0x95209ec5770ae6 0x6160c3813d0a76 0x6260368077013d) (w 0x66e11c823f0409 0x36f20c6c18d0ab1 0xcfc0c641d58a96 0x3c44a418d85d6)) (q (w 0x211c000884883d3 0xd8407e81ba83e7 0x2642ad41bb8a96 0xb8a04cc4fb0666) (w 0x3cc33d81110a32 0x14dc42b8c8705e2 0x392a088c1030312 0x97c42641f785e2))) (q (q (w 0x874075812683f3 0x522093c2f10a7e 0x1f9403d414985ee 0x3443338663189e) (w 0x54c74982e280f7 0x3cc64381f70cf6 0x62402f40d185e2 0x57c09341fb8206)) (w 0x40c0c480d0824f 0xd18a6e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,17614360279953314336452625570325708840),(2,1491011),(3,139102516093015),(4,6788964835605768536116),(5,17114521813),(6,163),(7,15033172055),(8,127008694263955),(9,172884213733463819398723349341585698930732),(10,1876181),(11,8560081975006121230376),(12,9408807865323961450646),(13,117112150016204),(14,127008962437172),(15,14631420108),(16,127007888695421),(17,8322211925),(18,468400752277233669),(20,468412297619251205),(22,37936842579973),(23,70124486763717618589302824),(24,2576128492271862535370161540005929),(26,15369773269),(27,139103322218702),(28,7674732831760427630725),(29,16711606312),(31,1013431976714674321),(32,7181353014),(33,140204444491828),(35,34088551882759),(36,16979255381),(37,262464748901864310168371920935),(38,1144041314314805394),(39,8560329701575210754183),(40,855785096552194183),(41,127557309071495),(43,1148557008503054549),(44,990909028358987828),(45,896320791733747847),(47,15101255816),(51,9335047914476721348704),(52,9372085527150213128245),(53,2040039),(54,9195020328),(56,38387305919408948858339369),(58,139102651064530),(59,9195003944),(61,20771682432995283869838386549504794645),(62,9731907624),(64,1008923970584100949),(65,1122344),(66,67),(67,932341890627543176),(69,68009715026025071334457476),(70,51130982113313),(71,139649050722388),(72,1035919733248090153),(73,9445746398265291145376),(75,8523849825),(76,68725986836512),(77,16912449588),(78,9445872500154435895382),(79,9798992004),(80,4612154448320548741165),(82,32039744250527063038402607),(83,53332153065504),(84,262472003489934794403223273493),(85,4058752127208774164559),(86,16980304085),(87,10804961328),(89,563017579560869933),(90,136903426236500),(91,140202162454711),(92,16912310364),(93,138555177050236),(94,68727664844853),(95,8191322751510859112615),(96,1148548762098589886),(97,981897982155620454),(98,6510067753),(99,69827243204646),(104,9408852905717811085352),(106,4058752127206357917737),(107,3020234784),(109,17614360247760827874246398087079804932),(110,32040260853936719080628262),(111,69825901322327),(112,14429904936),(113,69825498374185),(115,1153061709319774423),(116,17614339903451804111510816558892253223),(119,954863736451006548),(120,127008023158919),(122,1751958533391704108),(123,9335065932723589333078),(124,16711983156),(125,8388943889),(127,38388006936221645703667778),(128,15503990999),(129,140202833797267),(130,1044958823239434373),(131,1040455223410811063),(136,631425590664182837099087962152),(138,131407076188334),(139,572014334193418278),(140,8389001233),(141,828762947891413044),(142,2109620688964945342835172097466404),(143,14647097636781151133702),(145,56631627538511),(146,105015642783906),(147,1148544363917664296),(148,4464575966838652018696),(149,172881056532977998254357296043803621556250),(150,56628540153892),(151,102266259734690),(152,507921),(153,91817744588901),(154,55529028624425),(155,563007134804647989),(156,77380661434348274735235234),(157,69827176546359),(158,1153045214564884640),(159,1031425482018947112),(160,959382177740439612),(162,68723637919776),(163,140203236384913),(164,1031441968183803944),(165,70126147029229946415054908),(166,138552692973661),(168,1044962122311172231),(171,53332622934033),(173,954863183070994486),(176,3959857172),(178,1182075622925584638699248678375628351238979588),(179,1153045214095073465),(180,138549270642704),(181,572010484829118496),(182,55528894382085),(183,50583239294995),(184,8560329705974398378119),(185,572025878663045173),(186,3173222820734921252885),(188,9187446923241078972468),(190,2150150837085366486082543937691666),(192,468430992605634639),(193,468430991934283783),(194,1153061707440627872),(195,1153045213960839328),(196,9799016488),(197,37782953514402599168942084),(198,1139511322648936488),(199,1144053407936053374),(200,125905692565544),(201,90718635196456),(202,125905154768936),(203,125905155432488),(204,1153045214564942042),(205,8744801627218558124072),(206,125905155432500),(207,77078356093389130263969878),(208,118209849516192),(209,1026915284114505769),(210,123709756727446),(211,1157563659411267769),(218,572013781216280623),(219,9298203974166373244968),(220,7896161326732369723446),(221,140754602877111),(222,727940178934492593807220351012),(223,100617059360808),(224,96218475716648),(225,127005338427432),(226,100616522227752),(227,127005875298344),(228,127004801294376),(229,9335178530960543686844),(230,1148544913673740498),(231,14362280022),(232,819750800901324841),(233,1035923583015108649),(234,77078245408415588740759702),(235,1116994424627699753),(236,4686017989657678880809),(238,8560302679977849061511),(240,4686036001857164935245),(241,6510051369),(242,391858251249393671),(243,69827377856572),(244,15034138720),(245,1139528367697166352),(246,4685941425714160394281),(247,98531513050719486512644174),(248,2190757759855823119718147621781548),(249,7896161326732369788982),(250,98532140235513292693028870),(251,968374535937130536),(252,564555668651080310503355367477),(253,140202833797160),(255,1117020816129425449),(256,8560118003803140194344),(257,8560118009300832550952),(258,8560118009300698333224),(259,4685968444013792444464),(260,8523364136588206456872),(261,51131451940912),(262,9445872513899271258321),(263,20771337617174625293972385281488642080),(265,1148541615004549206),(266,1148544913606688943),(267,127008022913064),(268,572016533216993328),(269,9298276022413487939634),(270,9408965503957450809504),(271,1153045214363558048),(272,14647106643980540108804),(273,83021651173429),(277,16711860310),(278,53330340814865),(279,139104932896993),(280,77078245444443837413441622),(283,139103053717710),(285,8389361709),(286,7858875991880922210345),(290,572014334193565744),(291,1031441968183820340),(292,130305886830728),(293,101166076813364),(294,468430992873742368),(296,17614360195764928077464281604348329988),(299,69827377422389),(300,10738647186),(301,574473698252265853157117050920),(302,53332421566496),(308,68725181480980),(309,572017632728244265),(310,68725986926652),(313,6510051345),(316,14905446623357677412390),(317,172884213733446484913073925241146419109932),(318,463926290647785513),(319,270246217769164845),(322,118209782341684),(324,66526292647977),(325,70126220505421030774784055),(326,105014568083478),(331,14429904948),(333,1139547059529613432),(334,69827176153135),(335,12282388532),(336,12550823988),(337,136353737015396),(340,1507473),(341,67103315660587294345584681),(342,9150404803663116771381),(343,544992185599828009),(345,8560325195777566638213),(346,37782953672042881120419886),(347,123703179010133),(348,56631627259949),(349,69827377479733),(350,846777896962129972),(351,103366442500148),(352,69827377668149),(353,103366039732276),(354,103366442385460),(356,222108462800928),(357,127008022511748),(358,37480722248666069948809260),(360,69822255308792517060386856),(361,828750302433910824),(362,21103725760616665366321801553984733228),(364,136903559790678),(365,1139534415615606868),(366,117658549403664),(367,140203236450511),(373,101717106917416),(374,12416639028),(375,136901614297140),(376,12416639016),(377,12349259909),(379,12415565864),(380,572016533216559145),(381,16711622708),(382,16711622696),(383,103366038814757),(384,38388006954238243437871170),(385,116009349562505),(386,55528894382125),(388,100615448461398),(389,9150598488138068394000),(390,12281348129),(391,104465886789684),(392,77075810226505035684167720),(394,529876723935594721468997869609),(395,4161085457),(396,140204712927451),(401,77379554490038381133307937),(403,4686036011203215269954),(410,6510329873),(411,68726255165485),(413,68723168157732),(414,1040457421293019176),(416,896276805966422114),(417,123709823836305),(423,1139528365683712054),(424,314474553374939049915341881397),(425,140202431144086),(426,8389492795),(427,9445881501853313105961),(428,9408668240538688847912),(429,1148541614467727558),(430,68177841807427),(433,8053940326),(434,4685968447862754435127),(435,68177841971287),(437,1794263),(439,1237124),(442,1139537163924963430),(445,1153061709118644439),(447,3837138962656239099909),(448,33551454981412405790564396),(449,4464575975085928947734),(451,69827377463343),(452,950348591616016516),(453,55617339782627599774892119),(456,140754200363048),(457,14899929286),(458,1459221259950268420),(461,16711983144),(462,16712015912),(465,954863184949723189),(466,572023680042573869),(467,128108608659496),(469,29139809861649),(471,15638241320),(472,15101255878),(473,15638257704),(474,1468220762757849094),(475,16712007720),(476,127556637982760),(480,15101239501),(481,8389402641),(482,116556286443604),(484,1139536064412590180),(485,69521425950584441463431209),(486,1135033562215907369),(487,66527366406229),(488,631418941535281453100125569065),(489,1139528917520408738),(490,563017030140862524),(491,4685860351023115575332),(492,8389402704),(493,69822679785520),(494,12617965620),(496,574474001885821943895132921909),(497,12282011688),(501,1044936280432230440),(502,1576329145255452749),(504,1761487),(506,17181909044),(507,1116992773884657717),(508,1013431975707672717),(510,1044935730005311528),(511,923326993851793540),(512,1139547610023682263),(513,1008928926104912016),(514,463926289976598566),(515,279256165937225769),(516,2555846082366163945044986089291842),(517,631424986422665533903313756327),(518,140204444524640),(519,631424986090092654239806840873),(520,8560320643241886785589),(521,69825498415159),(523,64986552030346646960013415),(525,140200551833772),(526,7932775561465181298750),(528,12282265652),(529,139653480751319),(530,9371977436918851616864),(531,20771337597356400662571190830609244164),(532,9371909859826039488560),(534,846777893941313576),(535,1135044007711178792),(536,21104030009140724628202379155176013868),(537,16711614504),(538,968389931717378180),(541,1507488),(543,32039854985043497655394336),(551,68723033874473),(552,131406069620886),(554,1071983719807049873),(557,138552828133500),(561,4686035998007800537120),(566,1044961021591658632),(570,10067517573),(573,436901396831920160),(575,64379912048927321551708201),(583,69827377856565),(588,9371959417022582866041),(589,959335447086800956),(594,1819512527265316896),(598,8486515701484524347494),(603,8389402665),(609,1139537163924217958),(611,1139533865389334624),(613,16912982191),(614,968354193227153462),(616,2150098843603716459575852614696964),(619,105785658358789363949223996),(620,212945636320753039272520499204),(621,3557031953),(622,68725852823612),(623,138555176222816),(626,120960574341252),(628,4161183785),(635,9335065932723656384674),(636,55529297059881),(638,20771337627079354275789099880530952236),(644,14430150861),(672,20771337592412197324946041076980236332),(676,1139536064413335652),(679,53330475032593),(682,3837386676580274069545),(683,9408979012007419551796),(684,846777897297674292),(687,136901479923764),(690,139104932864213),(694,16712007732),(700,17114259508),(703,9445872477611964604468),(705,262473513798528459466831339524),(707,127008962699430),(708,4501496501875354517541),(710,101167016550452),(712,1139537157682937943),(716,1139514621251829812),(720,8389484597),(733,125906363392052),(734,1044961022799028276),(735,101167015632948),(737,12752183348),(742,103366442246196),(758,116010826104884),(766,6510256181),(771,15101280465),(772,262469584789637235968336797717),(773,17114521798),(774,631424987049926893848679612513),(784,16711950519),(787,1153045206041075745),(788,101165808255062),(799,9408979024647776305248),(802,53329871052817),(804,139654017630414),(805,131407076245678),(806,15503966423),(808,17114652887),(811,1024097),(814,14698602646),(824,15101288661),(852,3557105681),(864,1024017),(893,1769950938648330244),(894,136349576364152),(896,17181909221),(898,1823994134176776196),(903,3318025),(904,3350793),(906,55617339782618253926056023),(908,572025879132758064),(910,1148545463832297679),(916,572023680042401840),(927,3252519),(930,140204712927415),(933,1783483730447679532),(934,70126220825214540153864254),(935,1819512527466643500),(936,1842030525603495980),(941,38085074311363111413989420),(943,68723637919785),(945,57180980633648),(947,3318085),(949,69825498570814),(951,572014334193483838),(953,3318087),(956,224307217989731),(957,14610298737421724516418),(958,16913375373),(962,8389304373),(965,1819512527802261548),(967,3318111),(973,307042076661112988414421516332),(975,5704810549),(976,15101255864),(985,8560320698774472654984),(990,140204713124024),(1004,127008962683044),(1006,17181909175),(1008,6510067729),(1010,3837386691972967055367),(1016,1148557008301646014),(1020,1013428126007877695),(1021,486445940870553617),(1022,53332018831392),(1023,9371513496330056687701),(1024,8389607509),(1025,139104932864183),(1028,463901001746030614),(1033,562979093835259945),(1040,1130521714037350462),(1046,1139534415078375558),(1070,1117012568181407864),(1072,16711983287),(1074,3557163040),(1075,1139528367697477686),(1076,1116993323036344440),(1079,9335169515514951745656),(1084,10804961321),(1086,32989040254996),(1094,123709823770784),(1109,31435797989182994966487072),(1129,8389115952),(1133,1035927977974374454),(1135,69827377741886),(1137,563009333223923780),(1148,1761425),(1151,222108462850094),(1153,34088551882774),(1155,8389492821),(1157,116558367064148),(1158,123709488226454),(1159,14295908485),(1166,15100723336),(1169,544996034964226096),(1174,1148557009174143191),(1176,127008023134358),(1184,69827176415287),(1188,30240126828564),(1192,262470492037476332793191841836),(1199,12818186272),(1200,17114521810),(1201,963872030854643752),(1203,127557107761288),(1204,8389435477),(1206,507587455961990950708201242668),(1211,125909182636167),(1213,69825498669118),(1217,140754602959056),(1221,10134519894),(1226,69827377766453),(1227,4026867744),(1229,88519209312297),(1231,68723033841696),(1234,69827377725500),(1235,1121512867863625780),(1236,136901613240372),(1238,69822679760934),(1239,454896551270432809),(1241,32989040255012),(1248,3691372576),(1255,126459139006569),(1256,1139538264443338957),(1262,10134519862),(1271,69827377856604),(1272,69822679785510),(1276,1026920778988101686),(1277,32946955232168386186657838),(1282,8389607469),(1287,68727664844892),(1296,1823994136525709318),(1298,68725651431484),(1299,563000536661000252),(1301,53332018757652),(1302,51682885427219),(1304,15101001864),(1308,6509994025),(1311,572025878663061559),(1314,108308070047826),(1315,140200082071718),(1327,434193),(1329,1008885487811149856),(1332,17282012711237326575327518455906025508),(1333,140200551743650),(1334,14942159966418610733060),(1335,101165137272968),(1337,46733271162933),(1342,113260906021007),(1346,6510313489),(1347,1013430876867526816),(1349,3557105696),(1350,1008888786345959465),(1351,572016533283668015),(1357,5172588922931881048809895034667170),(1359,127008694296791),(1361,77078245444448234050519202),(1362,16711983288),(1364,17614218290707897049534109230584750124),(1378,1153045214095081632),(1380,68727664844860),(1384,74960190042182734035484774),(1387,1035944471051493460),(1391,1148541614467629206),(1400,1148541614467727510),(1404,1148555358832025663),(1406,468430992672481327),(1407,544992186539229222),(1408,1071978770998018193),(1415,138550679412790),(1416,138553900974141),(1419,37782953658532082238308398),(1426,1144039658134380649),(1427,1026920778719633462),(1435,15503909011),(1436,563005482785480745),(1437,69825297080375),(1441,1153061709319749822),(1442,131398888128560),(1446,572013784303329321),(1447,15053020599039849799746),(1450,4058752127205888040982),(1454,136354743525417),(1455,53332421550148),(1457,572010485097603104),(1459,16912310325),(1468,3837386693623241170985),(1470,130307430326444),(1471,1117015317564457080),(1473,69825901404230),(1481,14899929223),(1483,138553766772803),(1484,59380607868976),(1485,69827377799228),(1486,8389484636),(1489,8389361723),(1492,1148557008704381135),(1499,68725651120160),(1503,486445391383175204),(1504,3837386691975785865248),(1510,8121049129),(1511,130857387729111),(1512,468430992873545735),(1515,1004420926618452022),(1521,127008023158934),(1522,12683968544),(1523,968378385771675814),(1527,55528894308372),(1531,69825901346871),(1537,1148548762098712766),(1539,463926292258414633),(1542,1044962121573073032),(1544,8389607521),(1545,122408425186410819356295234),(1547,1004420928631717972),(1550,5704687666),(1552,8389402718),(1557,8388976672),(1558,127008492937366),(1564,3837386668332997222436),(1572,69822142816288),(1575,56628540227631),(1577,1819512527265275936),(1578,34088887255057),(1580,140202431144134),(1582,5172564151737207253092909745405990),(1583,6510329941),(1584,8523726907),(1589,69827377815646),(1590,68723168157716),(1591,139104932864184),(1592,32947065962167475334619174),(1594,563010433540988976),(1603,122060220809399),(1610,12349218951),(1611,69825901346878),(1615,14429913248),(1620,1130507972356915350),(1626,4161241129),(1629,59380540940324),(1630,563003285842878496),(1631,69827377872958),(1632,52232909922324),(1636,68726255165481),(1642,60480119504937),(1644,549493036112338997),(1646,68726725247029),(1647,1228945),(1651,1148557009039925461),(1653,14765695109),(1654,6510067772),(1659,1148519072331612326),(1663,123709958094993),(1664,139654017433777),(1665,8389402686),(1666,8389492828),(1669,495453140125351953),(1670,59380607877161),(1673,5704704053),(1676,69823015346224),(1677,17181712591),(1678,128106460807318),(1679,120960574570656),(1681,454893802491289620),(1682,15101001911),(1687,69822679785494),(1689,69827176489015),(1690,69827377815607),(1695,572013784035156023),(1696,69218862368687170989236274),(1698,3557179412),(1709,4026925073),(1711,123709958095056),(1714,9335169517714511872120),(1715,563017029805056045),(1719,136349240860792),(1726,1148541614467629239),(1727,14905446623357610328096),(1732,69824827482174),(1734,572013781216305193),(1739,1139548151658323985),(1745,4464575966839121977352),(1747,468429893161033796),(1750,47832447107091),(1752,77078245408419437501218966),(1753,14315123789751604518916),(1755,8818399452329718177942),(1763,10256777048639016419346),(1764,122060220457095),(1780,3800484171886811750438),(1784,1026943868463816800),(1787,122060220588179),(1803,9740317738225044078596),(1810,12282232968),(1812,495453137709432877),(1813,1499281),(1814,454896551404675113),(1816,68726724976693),(1825,262463237855265752722788368388),(1831,8389115949),(1836,6510067760),(1840,123707407655048),(1842,140204713124072),(1849,6510190624),(1850,104465954168998),(1853,262474118076930293647676858374),(1854,15101255893),(1855,75264081699521383719772214),(1856,571987392802971689),(1857,97318457409577),(1862,68726725238869),(1864,1004372540053184550),(1872,4161241105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da0fec5fd1095 0x7f668981fd05e2 0xfc40768353003d 0x8e606c8250846b) (w 0x39a11fc2871a15 0x6dc26640e78dd2 0x20c0fc8977075e 0x39c088832d01a2)) (q (w 0x6dc04f40d18206 0x34668980d08223 0x39c4e789770221 0x3442e881030106) (w 0x337c3e040d183fa 0x3b40ac8865050e 0x3460fd80d1110a 0x4088c5fd1129))) (q (q (w 0xdd420888c483f3 0x17444e785d9114e 0x1e7a0fcc0d103f2 0xc6430383e7071a) (w 0x7f63c2845a83f7 0x225c1d7808303f6 0x181c4c141fb856e 0x116c121c6e90632)) (q (w 0x12b42ec81fb026e 0xc4209bc0d103f2 0x8140c8819701de 0x564195837904de) (w 0xebc041800d05e2 0x12945108d4481df 0xa4c627818302b2 0x216c44580ef108e)))) (q (q (q (w 0x29ba077c8871112 0xde414387c101d6 0x211c17881590656 0x29b20cbc083110a) (w 0x5642528d4502da 0x65c1498c4f0306 0x60e442885b1116 0x35140b68a6d0f15)) (q (w 0x3ba0cbc32b19da 0x220c44288890306 0x2c5a077c13701a2 0xa1c32f86610c66) (w 0x115c303830b098a 0x138c1a3857119fe 0xfdc06c84271206 0x313c015815f0a7e))) (q (q (w 0x211c149833b18da 0x90c448832d024e 0x222442d888b0cfe 0x176407780d1026e) (w 0x10d2068c1371112 0x3b4305896105e6 0x3be00680d105ee 0x2e41638005041d)) (q (w 0x49e2798ba30d4a 0x15e209bc38f1b4d 0x16fc1bc418381a2 0x7bc33786530522) (w 0x15843b98479099e 0x20427a84a5087e 0xbdc42f889b1782 0x15f409b81f315fa))))) (q (q (q (q (w 0x444a8149112e 0x60c000889502b2 0x3bc000889901a2 0x60e17b87a0826f) (w 0x2004199807b04d1 0x60c09b407b8a02 0x1504330418381a2 0x116a0f7ce8d1732)) (q (w 0x52444b824312d2 0x4dc0c181f98002 0x9bc5f2413781a2 0x327c1028153058a) (w 0x6542e8808305ee 0x60e0688137139e 0x52a0fdc5d90985 0x14041998a27071a))) (q (q (w 0x273c0ca81fb08b6 0x60c09b85d101a2 0x52e0ac825c826f 0x52c21f8579108d) (w 0x22140ac81811ce6 0x220c42d888b01a2 0x4dc44485d901de 0x34404182f71462)) (q (w 0x80402e825a81a3 0x3be46d81f280bb 0x4de45383cf1129 0x3cc1788209005d) (w 0xe9c2c08171038e 0x6061788a4682e3 0xecc1dc83a10595 0x60e2c381c9077e)))) (q (q (q (w 0x316416f8967003d 0x3441df83b30106 0x7242fe81e88393 0x8cc20d8a9a83f7) (w 0x20c17883fd0406 0xe22104c1c70766 0x2b7c082848b009e 0x13e54f83bf039a)) (q (w 0x15441048d130371 0x3441d981fb009e 0xecc0274105801a 0x183c1c688e283f7) (w 0x16040ca85a50b4e 0x83e15082bc8413 0x13d462f847b087d 0x8ce3fe82c7000a))) (q (q (w 0xb82104c3a70411 0xbac0e3818d0836 0x17341ff4255853e 0x32542cc801f085a) (w 0x1f0c2628215028e 0x564542851b0466 0x226c17b808109ea 0x8c22d8255069e)) (q (w 0x72408280d1001a 0x95659381f2842b 0xa7c17581c719ed 0x956104825484bb) (w 0x225c0ac814b0465 0xbdc279800884bf 0x1a9410480b904be 0x13cc12e825509e6)))))) (q (q (q (q (q (w 0x72408280d1042a 0x4e2004c1c903d2 0x4e205cc5370dd2 0x4e629b86e91752) (w 0x3440fdc00d03f5 0x340cf42158012 0x67e00482b701a2 0x41406885010411)) (q (w 0x7e20cfc19f08b6 0x67c44b85df020a 0x2600482b7042a 0x41606881c70301) (w 0x52c73980a7087d 0x60642380a782b2 0x220c42d888b020a 0x67e00488850392))) (q (q (w 0x79473d41f98486 0x2b2406e8e310cca 0x3761968611066e 0x20c08581b71215) (w 0x57c06e8887074e 0x222c2d6832d014a 0x724441889110b6 0x414423819f01a2)) (q (w 0x29a004c00903f2 0x20c51840dd9116 0x67c00482f7020b 0xd7c6db8aa28013) (w 0x45405f419f8422 0x67c17382e30dca 0x242fe83d0817f 0x4da08ac0490222)))) (q (q (q (w 0x1bd42fe884b0376 0x456689867f022a 0x29f205fc675017d 0x640a78ca90122) (w 0x103a00cc0fd03aa 0x12f42608673075a 0x336066816e8123 0x215c0af83610031)) (q (w 0x45400480e70a6e 0xba413381d28033 0x6202dc05b0dca 0x36404840198f0a) (w 0x45429b80191012 0x13a200cc0090bba 0x19ec02d80fd868a 0x35f464380f30ce6))) (q (q (w 0x344c42741378a6e 0x2400c813702df 0x3f45a14019822a 0x9940e940fd8dd2) (w 0x4543a281fc826f 0x344c00c80ef0032 0x3be33d805a8033 0x152c0768c2d0031)) (q (w 0xc9434983d48033 0x67e2058be6822b 0x2414480190221 0x2429f80fc8223) (w 0x6600c811103fa 0x5746d883451cb1 0x365c3dd8bd701da 0x26c34d86c71096))))) (q (q (q (q (w 0x242f282830032 0x3cc4af82e281fb 0x44614f82ed061a 0x122c1c484750f91) (w 0x3b44b08b930122 0x1a6c0068d970a96 0xa0c08880fd0136 0x6de00480190bca)) (q (w 0x6ee2a580ed0121 0x44407e81b7114e 0x6400485e50506 0x1344638865a81fb) (w 0x3f632880fc836f 0x6c416b8af916a9 0x93c17f81da8393 0x1a3450781270eb6))) (q (q (w 0xd1428d86e10cea 0x265c1bb855b0636 0x2e7414186c71856 0x49e27985e51746) (w 0x9c0eac18b03dd 0x3540968da30c6a 0x76e2f28e4f0506 0x19fc37a8159024d)) (q (w 0x2400c80fd0d4a 0xcc419081d4824f 0xa0c2f289971382 0x32d419081da83ab) (w 0x317427581f083b7 0xd2c1ab818b044a 0x76c1a28369068e 0x4b46d1802703aa)))) (q (q (q (w 0xa0c088884b0362 0x218c352867f0dea 0x6445385e51152 0x193409380fd0012) (w 0x1b9414685ce81fb 0x3f2093c6770ce6 0x3b412c40fd8a96 0x3f607e810302be)) (q (w 0x7241d6867306b5 0x24406c85370706 0x19cc02d40918a6e 0x16e29b8af115be) (w 0x2414485791091 0x1ac20e4c0fd0032 0x2e8c1b4834b0316 0x9c27981d503b6))) (q (q (w 0x62e09682831b46 0x1941ca804515fd 0x314c5af870f0ece 0x6c40ac8e730466) (w 0x4b41418da3004e 0x179434d8d971136 0x62c22d8289112a 0x225444d885f0032)) (q (w 0x240e4828901fa 0x2414480fd1132 0x16f44c58cde80cb 0x62e14485810bd2) (w 0xa406581b70729 0x33043b3831f0702 0x314c4cb837716be 0x564739823301ae))))))) (q (q (q (q (q (q (w 0x226c42f80810ec6 0xa0c2f28289112a 0x16b400481c901fa 0x1ba404e402980ca) (w 0xa24014815f08b6 0x225a032c00901fa 0x2264308830b0316 0x19403d89070d82)) (q (w 0x226c42f80190cfe 0x3f401485e50392 0x221200cc0090512 0xcac004801903c6) (w 0xa0c42381110053 0x1302032c0190012 0x1ee0798c8701de 0x27649684510171))) (q (q (w 0x1d7c1a2819f00b5 0x19cc33d809d1122 0x3414b80f3190e 0x2442380650a6e) (w 0x30b46d8405b8032 0x1b1c60b8377068a 0x365c3e0815d01da 0x2414185e50d36)) (q (w 0x221444881590032 0x12dc00440658032 0x19600c888500ca 0x16040a8864303a1) (w 0xe645e785870bd2 0xd1406a8888813b 0x24b43f881390c5e 0x642f2800d1122)))) (q (q (q (w 0x2e6032800900b6 0x49c30882831689 0x2b7c2f480d9110e 0x22241df804f039a) (w 0x14dc2f2800d0122 0x6402d80b900ca 0xa42bc404f8012 0x220c42d888b0302)) (q (w 0xa600c804f110a 0x16e00c88910486 0x8746548055026d 0x1f0202ac0eb029e) (w 0x211c02d86c11c56 0x1d8c55440658032 0x1e3c51683ed09ba 0x2941a3878b02fa))) (q (q (w 0x1794196875f0676 0x1b1c03282931026 0x16c2a8885b1116 0x6402788830052) (w 0x15e400482830012 0x1ac420484b280cb 0x19943488d0d1732 0xa0c1988a050c32)) (q (w 0x2407d805a8123 0x8841bf81de8173 0x1d8c26b40cb859e 0x28942718cfe81ab) (w 0x32c19980d50966 0x222c3c5874b0f1e 0x14fc14185510bca 0x216c027888300b6))))) (q (q (q (q (w 0x1f0401486c70012 0x211c1a583470172 0x1dea05cc01900ca 0x2e6435880cb082a) (w 0x186404886911a1a 0x222c05c8331140a 0x211c14185510bca 0x220c014805b00ca)) (q (w 0x2400c885b009e 0x16c14188d30d8e 0xc344cb40098012 0xc3a00cc44f0662) (w 0x3d46d9402981e6 0x16e1498812809f 0x472032c2791afd 0xcb4203409182fe))) (q (q (w 0x32e00580088173 0x2fe00680bf05c5 0xb9a04cc1590131 0x13d444940d5838e) (w 0x180409d804081df 0xb437d40f58c0a 0x371c0ba8723093a 0x3341498085008e)) (q (w 0x153c365823e805b 0x11c72140cd866a 0x3ee740834d080e 0x1f3a07ec39d076d) (w 0x4461a687e111f2 0x47646185d30545 0x49409782a505c5 0x2d3c66a4127801a)))) (q (q (q (w 0x4dc1be8594826f 0xae46f481ad0ea2 0x176c0bf857d09f2 0x107209bc2830c62) (w 0x66209cc34d0446 0x53e37684010a72 0x2fa0a8c16305a5 0x18e421840d581aa)) (q (w 0x62e32e801e8303 0x7a0ccc56707cd 0x4ba0cfc90d034a 0x342cc412f801a) (w 0x726006882c836f 0x347a092c00d0249 0x3453541cd801a 0x756006830283a3))) (q (q (w 0x13da0edc00d07a5 0x1e1446a400d801a 0x4e400588d683c7 0x223a08ec8c3023a) (w 0x16aa08ec11d1a26 0xe64093819b0322 0x174c01788b9037e 0x197442e84170ba2)) (q (w 0xbc404180f307e2 0x152c1b080be824f 0x230c178812711ae 0x2fe08e885501e6) (w 0xd844b0867300f5 0x265c05f407b8a96 0x2fe456832b02b2 0xecc4b38b7f0725)))))) (q (q (q (q (q (w 0x2fc4cb83bf0106 0x2fe45681590656 0x359401f8d5b0f9d 0x7c141832b0a72) (w 0x78c07981a5020e 0x223a01fce7d111e 0x2fc1958e7d14e6 0x14e46b28d5e820f)) (q (w 0x47416088d4823b 0x1f3c1a28c54823b 0xbc40a9816301aa 0x2bc40ea853703ee) (w 0x235c03d80f30206 0xcac73e888f023a 0x3cc0cf846b121a 0x1ec01f821680f7))) (q (q (w 0xfe05f810710aa 0xa4c06480cf09b1 0x2fe149821a80f7 0x28aa067c6ef1589) (w 0xd3405c40d581a6 0x4761958412820f 0x49e34d86e706f5 0x147c6098b4f03c1)) (q (w 0x66e13e88bc8323 0x4de09b83f303e9 0x122c0ea83990f65 0x7864b082350cee) (w 0x231c427828307b5 0x78e43080fd00d6 0x188c2d581770259 0xfc41b5801f0732)))) (q (q (q (w 0xd0425f41e58be6 0x7c4e886770af6 0x39fc07683f106d6 0x17cc43081e510b2) (w 0x1c042a886f10bb6 0x22c46c6884a83cb 0x21840f284df045e 0x1a940d386f083cb)) (q (w 0x78c552870103ca 0xfc2f981e101fa 0x78609a80fc834f 0x76c05a80d317dd) (w 0x332446281e1109e 0x2d607e806b1166 0x4da069cd8d0335 0x6b40d987510eea))) (q (q (w 0x213415c84f91bd2 0x12a4020828310b2 0x2bc0d0413781a6 0x2d4141813705ea) (w 0xdc0a740af81fa 0x2ec63786ed02ce 0x34c426884b1992 0x69c05780fd016a)) (q (w 0x21e40d04037807e 0xfc07e803705ea 0x332409388c4806f 0x6ea057c06b1166) (w 0x2be05780b58bb6 0x2134664812710ad 0xbd405b40af815e 0x69c01b80fd015e))))) (q (q (q (q (w 0xe9c2e44037807e 0x235a01fc581038e 0xbc416840af823a 0x20c178810e816f) (w 0x2bc42a812781d6 0x191466f87ce826f 0x2bc42a80eb026e 0x14740ac843e815f)) (q (w 0x232443b8e730a42 0x4de42a8037113e 0x5742ad84e30399 0xcac09b82730f9e) (w 0x25443498c10826f 0x4de0ac8136829f 0x4dc42a829b017d 0xbcc1ac40bf806e))) (q (q (w 0xcac4cb80eb05e2 0x2be05f80af02b2 0x87c68d818710b9 0x14340e640bf82be) (w 0x57c05f86ef026f 0x8a05fc0af115a 0x235c05f888f0582 0xfda05fc037113e)) (q (w 0x22b40af8ceb0dfa 0x138c66e4167815e 0xd445c861102ce 0x22b40af863f11aa) (w 0x223a0b3c0af017e 0x21541498167183a 0x66e1788d2482cf 0x3982072c0e50311)))) (q (q (q (w 0x66c0b341a18106 0x223a0b3c0af115a 0x2ce445c80350f0a 0x1aa40b341a78672) (w 0x69c0b341ad8f9e 0x6b40b1863f11aa 0x2be05780bf115a 0x57403e82fd0225)) (q (w 0x2fe01b81ce80fb 0x2bc035811d118d 0x1f603e87d282cf 0x363406980151125) (w 0x104c26d807c81a7 0x59c06980af0656 0x43a03ec0bf0046 0xbf404182b313ba))) (q (q (w 0x1f44238a39073a 0x2fc011806b006e 0x10ca03ec159015e 0x2fe1ce8e65085e) (w 0x2fa069c0151175 0x1f603e80af1472 0x2fe3cd8275151d 0xea0b3c0151165)) (q (w 0x1f40ac80af1516 0x1f61ce83908077 0x69e06480db19d9 0x267c0d6c0fd015d) (w 0xdc0f481590076 0x2bc376807c8077 0x63c206854880fb 0xdd41498d8d135e)))))))) (q (q (q (q (q (q (q (w 0xdc03e856510ce 0xec2a884df00d6 0x2ba01bc32b015e 0x137c01b803b1006) (w 0xde01d80af0aa2 0x1f64268d351179 0x1f4375815f0309 0x2bc0358cc902ce)) (q (w 0x6b401b803b006a 0x213c08388c680fb 0x34d46898892820f 0x2132083c1070746) (w 0x1bac38088871a26 0x2bc0358cc9020e 0x6b401b803b00fa 0xec31080ae806f))) (q (q (w 0x8a47144037806e 0x1f60c88c6a8077 0x2542057c4c31189 0x12c2db40bf817e) (w 0x32c44c404b8b6a 0x32c42c4107918e 0x32c45841679092 0x32c4684185912a)) (q (w 0xd3c42b41919136 0xca413f8d18835b 0x2862be80a08367 0x1f0c3e48bcf0f8d) (w 0x7862c482b08377 0x3a61a680e913e1 0x78e54f86071819 0x79645e80cb112d)))) (q (q (q (w 0x7be443833d108d 0xf840d4851b0e99 0x3020f8c34d13e2 0x22ea060c71d0c82) (w 0x26cc71681770fb2 0x7de1b3889a83eb 0x2aa0fcc009031d 0x4ec16a86d30cc6)) (q (w 0x6cc318834d01ea 0x22c473e88928157 0xf04109413b8196 0xc6437486070ade) (w 0x131c00380671146 0x19e01b813b03f2 0x24e09e81870125 0x24449413d8dde))) (q (q (w 0xdc2ec807c830f 0x2ce0598d6680fb 0x1320fec351006d 0x39f4423404d8022) (w 0xd2400942119092 0xdcc05084ef0a06 0xdc19685d5134a 0xecc1df81f08027)) (q (w 0x7c6196849a8143 0x20c01783e30611 0x225a109c1c705e2 0xdc2ef89cf042e) (w 0x246808202842b 0x11340f480350106 0x71c01f833d02e2 0x11b201ac2f1006e))))) (q (q (q (q (w 0x20c0d2819f0c0e 0xd4453889901e6 0x42a0b8c5d1042a 0x3b40af80110312) (w 0x225c04181e28023 0xdc2ef85d11be2 0x34bc06c83f6833f 0x220a0d2c0370cfe)) (q (w 0x5c442480151a26 0x67e0cf8183033e 0x54444817102dd 0x67c01b85df1166) (w 0x21403d8d4482df 0x11e1a680470526 0x1f243fc832b1d41 0x1ee17880f302a2))) (q (q (w 0x41c03d8047109d 0x1a3c05e407b806e 0x5460cd81e8817b 0x5440b8c0471091) (w 0x7c402b88a0833f 0x67c4518009112e 0x5be0b781e9006e 0x5bc008c01100f5)) (q (w 0x85c050884a80f7 0x1ec0c288a702de 0x71c73a407b806e 0xaec424834505e2) (w 0xd2050c89904ae 0x1ec44c8171074e 0x228c00a8008806b 0x4403d8037006a)))) (q (q (q (w 0x7a40c188a68023 0x4f2008c01100f6 0x57c01b86c70cfe 0xdc008800f000e) (w 0x2f4034845a806b 0x221c00886c70952 0x4400782b7006a 0xe7c0cc4035806e)) (q (w 0x2c9c0f8407b99d6 0xdc25481ad109a 0x1ec1b7810a817b 0x57c04183b30126) (w 0x3c15b8035030e 0x5401ac0370022 0x113468083ea80f7 0x7bc17881c7007e))) (q (q (w 0x241d385850372 0xaec22d403f806e 0x24449834d00d2 0xadc01a807b007e) (w 0x44254800f006e 0x440cd800e806b 0x12b44e7849a807f 0x12a4057832d001e)) (q (w 0xd445980370022 0x5545db816480d3 0x12840a084e30d26 0x6243e480b1090e) (w 0x57c1b7810b055a 0x31b46a0802b0752 0x213c149833b014a 0xcb40348585007e)))))) (q (q (q (q (q (w 0x2bc45f80850cfe 0x12a401b8035095a 0xba01ac011001e 0x84c424402f81d6) (w 0xe7c165403f8766 0xecc1df80f10772 0x5405e803f00d3 0x54c1378864807f)) (q (w 0xbc40e381130406 0xfe1d98083007e 0x1ee2d6811d0069 0x337c3e14093807e) (w 0x33ac4c58865050e 0x29645180c1046e 0x564052834519d9 0xecc2d680350656))) (q (q (w 0x177c24d40a580d2 0x225c05288a1065a 0x1a60348015006e 0xd45b38085014d) (w 0x1c01f85ad014b 0xfe049803700d2 0x228c00084111649 0x95c01b80091126)) (q (w 0x9bc129820680d3 0x5dc0b0801701d2 0x220c1eb8175005a 0x6cc4d6828b0352) (w 0x116c0fb818f069a 0xd404183b300d2 0xa4c01f80090b5a 0x3544494017806e)))) (q (q (q (w 0xefc1dc838d0012 0xd401f80170766 0x5e03d80370b5a 0x5c05b8173108d) (w 0x16b401a8523007e 0xbc40e3802e80d3 0x5c0048859005f 0xecc0418037007e)) (q (w 0xfc034845a80f7 0x16b422d80a100f6 0x219a034c07b007e 0x20c1d98069005e) (w 0x62a00bc03f002e 0x259c017c0ed07e2 0x5c04183b3077e 0x2cc5d18238802f))) (q (q (w 0x19fc0a9808d07ee 0x21f406482c7010a 0x36a01fc32d006e 0xfc1bc8145044e) (w 0x26cc5b3802b0192 0xcb4149808510fa 0xfe01b8007014a 0xcac6a2816d034d)) (q (w 0x1a61498305010a 0x5b406480db1205 0xcac1fb887d01b2 0xc1403481e902be) (w 0x29401f81f701a6 0xa4c16380850cfe 0x7c201fc037000e 0x41c00a81e50baa))))) (q (q (q (q (w 0x1ee01b8017007e 0xa4c1828085032d 0x124403d88a100ce 0x17542be87e51136) (w 0x41c149801503ca 0xfe01b8017007e 0x19e08980e50219 0x1ee00a803f0179)) (q (w 0x1ec046c65702a1 0x2194143816880f7 0x19c01b800702a6 0x1ec0d682f10127) (w 0xb7203dc037007e 0x19c0a98865050e 0x1ec42482f10143 0x2f412b803f807e))) (q (q (w 0x57c1fb407b802a 0x34bc03480d903d2 0x6b406981f70cfe 0x1ec0578037000e) (w 0x1a601b803f002e 0x1a41788093011a 0x78422080a880d3 0x21f446f8cbf0c3a)) (q (w 0xd3400a889703ce 0x1a3c44d84910526 0x54c009407b865a 0xbc400a8067112e) (w 0xfc042807b1092 0x5c03488991136 0x6d42ea80aa8027 0x225c44c803f0526)))) (q (q (q (w 0x5c01b8069002a 0xfc09381ac807f 0x231a009c0370026 0x4c0688893079e) (w 0x265401fc037002e 0xd469a81b880cf 0xdc01f801300ce 0x325c257876e806b)) (q (w 0x6b42ec834d1a5e 0xdc00b8035015e 0x6840f44035807e 0x19e01a82f100ce) (w 0xd417885230715 0x19c00b80af007e 0x684263403f806e 0xdc033845b007e))) (q (q (w 0xd601a82f10026 0xd400987851105 0xa4c0da80aa807f 0x5c06888a31132) (w 0x19e0098035006e 0x6d403385d50005 0xa4c44c889b1106 0x34401a88a3069a)) (q (w 0xe01b80170026 0x6b417880350141 0xe01b803f0006 0x9442c18bd10e09) (w 0xde41a382270e9e 0x2140ac8ced0192 0x231c1498c4f11a2 0xcac4d9887d0056))))))) (q (q (q (q (q (q (w 0x12a40b380170196 0x124409d80370006 0x11c009c0370006 0x215a015c0030952) (w 0x120c32b802b00ea 0x844425402b8006 0xc2548046806b 0x12a40158035007f)) (q (w 0x4e00984910006 0x4c01f85fd108d 0x224c68981668057 0x32c254802b006b) (w 0xae01b80130006 0x12a401581390021 0xa1c394403f8006 0x33fc2b887bb08ae))) (q (q (w 0xec40af8539001a 0x212c2548011006e 0xac01f88570006 0x4c01b80cb006a) (w 0xe8a015c0030952 0xd4015801304ae 0xc06584a90026 0x17640084013806e)) (q (w 0xc25480370026 0x5c01b88db023a 0x176446340118026 0x32c00b80130022) (w 0x43a008c0370006 0x38400840138106 0x75c08740038006 0x3b400180370cfe)))) (q (q (q (w 0xcac11687ba8023 0x4403f8003023a 0x59c09487d2802f 0x27c59b8017118e) (w 0x18403f807900de 0xc06584a90022 0x47c6914011806e 0xc7445288850e96)) (q (w 0x229c203858717c6 0xd3407681a9035e 0x6cc4f88e811b1a 0x4442581851152) (w 0xdc00184a9010a 0x1f1c11e87d08023 0x76c47c832b045a 0x4401b8003002a))) (q (q (w 0xc1d587c0802f 0x3cc66f81590bfa 0xa00bc0170022 0x5c00880f3151a) (w 0x19fc0eb810c8023 0xc008815f01da 0x7540854017806e 0x321c0768df702be)) (q (w 0x4400b802b8a72 0x231413e88ba8023 0x9f41e440178006 0xdc0018017015e) (w 0x4d444b40178022 0xd600a80110006 0xd4003832b03e9 0xdc0018015002e))))) (q (q (q (q (w 0x5e01b8011035a 0xea431440358cae 0x8f444b8d4102be 0xdc0018011065a) (w 0x1824636403f8526 0xfc00180b9065a 0xc33f85a103ae 0xd40f48037002e)) (q (w 0x1cc1b740178022 0x1eec0b182ad0226 0xd40f4801714be 0xc008867f03ae) (w 0x5445e4017806e 0xc7427880be806b 0x101c4bd876b005a 0x2140d9834d062a))) (q (q (w 0x226c0f481f30006 0x5c00488a31106 0x3362016c011006e 0x1f43bc861704f6) (w 0x7f43a7875113de 0x16c34784f3022a 0x220c4518e81005a 0x2400180851136)) (q (w 0x4400b81e903e6 0x944a4402d806e 0x28b40be828301f6 0x222c74085231676) (w 0x7a401682891126 0x7cc0048003010a 0x9601b8011002e 0x2424c815f0349)))) (q (q (q (w 0x7cc01280370022 0x5e01b8011002e 0x5c52f8e2b0f85 0x337c0f540258022) (w 0x19ac14a8a68805b 0x5fc04889af07d2 0x26443280d304e2 0x2140a5832b02b2)) (q (w 0x9400380030002 0xfe00881e9006e 0x1f440b1807f1c49 0xdc012800714be) (w 0xad2023c03f002e 0x26941c387190692 0x1d7c19c8085091e 0x15202dc0030506))) (q (q (w 0x16c01a853f0042 0x1d7c4cb834502a6 0xce401f847f002e 0x7aa010c003008e) (w 0x5c0088a5f1c56 0x9400080211122 0x24449805b006e 0xdc01280010042)) (q (w 0xe00180370bca 0x522008c8ff0061 0xc12540178006 0x9600182468043) (w 0x3432018c003052d 0x1bc41fa4035962e 0x1dc12d40378006 0xc17b403f813e)))))) (q (q (q (q (q (w 0x1560518402808f 0x7040db820f025d 0x1b410282010afe 0x70c0db405b8006) (w 0xfc03b842d0402 0xc125805b013e 0xf944b3805480b7 0x814100805d1b92)) (q (w 0xebc0418c9f007e 0xc0ca824b0306 0x5c023855100ab 0x19e2ee8c3880bb) (w 0xd340d88e910555 0x35c027837680d3 0x4b46d1802702b2 0x2f3407181070506))) (q (q (w 0x5400485850846 0x228a036c05d0006 0x2402e806d01c6 0x23e43dd406d802a) (w 0x942f2806f819a 0x1b602e806d02ce 0x2741df8c590185 0x9aa039c8c305be)) (q (w 0x108c46180758c62 0x2d403940778d8e 0x215402e807711ae 0x308202ec06d113e) (w 0xa2c2c8406d8a46 0x16a039c34d03da 0x12a400a845b075e 0x1b400182f7032a)))) (q (q (q (w 0xf3c10488c680f7 0x7e444987ff0136 0x5400484a900f6 0x17a4039407b8006) (w 0x116c5fb85e50b22 0x148c2548015147e 0x1f6144884680e7 0x1f403982891125)) (q (w 0x1742a886f300f6 0x53a039c0150012 0xf64615834b08b2 0x9b465e81591a06) (w 0x8c03dc1590666 0x1cc44788c910aa 0x17602e8005002a 0x3e2039c7fd087d))) (q (q (w 0x17602e807d8006 0x2361a681b1022d 0x8aa048c00305f5 0xc15f40938046) (w 0x28600182c2813b 0xa7a051c0030589 0xc0ce40a58006 0x2ae00185568153)) (q (w 0x1562058c00312c5 0xc4d340b38006 0x2de00189a8816b 0x15b205cc0030abd) (w 0xc2bc40bd8006 0x306001858c817f 0x16ea061c003036d 0xc2de40c98006))))) (q (q (q (q (w 0x34600185c2819b 0x72069c0030b99 0xc08d401d8006 0x35e00185ec81ab) (w 0x26a06cc0030841 0xc1fa409b8006 0x38600182ec81b7 0x10a072c00305dd)) (q (w 0xc02c40438006 0x3a6001819480b3 0xc32078c0030325 0xc14240f98006) (w 0x42e001813e81f7 0x10b2086c00307b9 0xc0c641138006 0x45e00183cc822b))) (q (q (w 0x13a08dc00302f1 0xc014404f8006 0xebc4bb803e8007 0x8607480470042) (w 0xa61a6820b1a31 0x31ba01fc0691159 0xfc0c240e98122 0x10ea01fc07d115a)) (q (w 0x47e048811d82be 0x109202ac04700a9 0x154254805d007e 0x1740f4403f8d8e) (w 0x134010803f807e 0x9aa02ac03f0d8e 0x6ea094c88915ae 0x3432483170686)))) (q (q (q (w 0xd3403483b107e2 0x15425486c70b0a 0x1da034c03f0136 0x26c02a803f045e) (w 0x137c46a406980d2 0x6ac063829c80ef 0x13403440c7869a 0x2c42034c03f0d8e)) (q (w 0xfc3638cb5009a 0x154699834d0d4a 0x41202ac0690d1e 0x41601f8069808e) (w 0x4be22d80930535 0x242c66f83170615 0x4a42c085e9019a 0x41433f803f069a))) (q (q (w 0x32d2094c01500aa 0xb209ac34d0666 0x3341a6898b062e 0x16042f4801508b6) (w 0x4142f2808d1132 0x15401f8129056e 0x168c23c8a44805b 0x604355860f162e)) (q (w 0x32fc38c8e4f0642 0x16042f4802d0d1e 0x2340638cb51132 0xadc44d834d0506) (w 0xfc00285e50252 0xf12016c10500aa 0x227a01fc01500ea 0x4d4097407585b2))))))))) (q (q (q (q (q (q (q (w 0xb400a8105007e 0x14f422a402d80aa 0x1560c3888e807f 0x416004804d0041) (w 0x22b2094c017002a 0x7ec0104135830a 0x4d400b812911ae 0x228a00bc02d00ba)) (q (w 0x22c2010c89f0012 0x22b2094c009056e 0x17400b812900d2 0xe6c00a802d00aa) (w 0x4e60078134802f 0x368c07680611239 0xb4004804d020e 0x4f600b8283002a))) (q (q (w 0x1df42d4867712c1 0x27c05483a1007a 0x40c07389771ade 0x4e4016813d11ae) (w 0x1262073c05d005a 0x4e4073889f0012 0x39e00a802d00ba 0xdbc66f86c10615)) (q (w 0x4f600a84a90046 0x3a0c60180870c95 0x90426581d10112 0xfe42d486790142) (w 0x1e41d0803d0efa 0x14fc0af813d0152 0xc2a01ec0490b5a 0xdbc66f80150232)))) (q (q (q (w 0x230c2c085e9019a 0x4a446b8023007a 0x39c254828300aa 0x5402e802d0272) (w 0x215200bc07d002e 0x174425839b020a 0x33a016c015002e 0xec40af8a87001a)) (q (w 0x213c3188cd508ae 0x240b385e5009a 0x12a400a807d10aa 0x17400b884b005a) (w 0xf605b811c805b 0x5401681b910aa 0x5e02e80171096 0xb600b82f10215))) (q (q (w 0x248c17c803b0599 0x16144cb8c4918c2 0x5c2ed828301f2 0xa01dc631005a) (w 0x5c07c8377068a 0x235a026c02d0506 0x5c00e88c7055e 0x17600a8055005a)) (q (w 0x1e622d81f9025d 0x74a03ec4630045 0x49402882e70996 0x57c04e80c10212) (w 0x1f40f482b710d2 0x3e4016801d014a 0x3840648049009a 0xb1c0124049802e))))) (q (q (q (q (w 0xea012c04d002e 0x15401685db01fe 0x222c42d8889111e 0x9400b801d002a) (w 0x17200ac0250092 0x9400b8015017e 0xba00ac01710c2 0x57464f40178a12)) (q (w 0x6fc061809c803b 0x9608a812505ce 0x26a016c2f1014a 0x1f0201dc0ad012e) (w 0x211c1a687e111f2 0x38c058403b8076 0x1f843e1815d0876 0xee01d8849069a))) (q (q (w 0xec44280171129 0xb201dc031002f 0x2e6c1f1809b0612 0x3e4086831b132e) (w 0x5c01d8015112e 0xb604c809a802f 0x11c64f815300e5 0xd344bd876b01ea)) (q (w 0x5c1a68005018a 0x2a1400e87ba8077 0x2c9c037804702b6 0x5400b84910076) (w 0x54c0ae8a62803b 0xee1a68047193e 0x92419386bf0135 0x24c4017882103aa)))) (q (q (q (w 0x3b44528b37077e 0x32d4453831b002a 0x37c41a6803b011a 0x1407a801d1096) (w 0x7600a86c70de6 0x22b2017c4f11155 0x7600e88550222 0x3ec61683cb01a9)) (q (w 0xc400e403b81c2 0x226c0ac8232803b 0x225400b834d12f6 0x9404d4049803a) (w 0x3ac07080a50132 0x304c008402590be 0x312401780810a4a 0x225c42f80250bc6))) (q (q (w 0x225407c8b631136 0x227c0248849002a 0x27a008c017003a 0x4200bc0d30226) (w 0x50c01d401d81fa 0xe4a001c0f30006 0x327a012c0ed1a3a 0x2132017c0911336)) (q (w 0xbc05b8c9f0006 0xe00a8011003a 0x126079813301a9 0x176c0ae823f0f75) (w 0x327c00180490c62 0x4400e802f016e 0xc018884e8007 0x4400e806b005e)))))) (q (q (q (q (q (w 0x2d3408d884a8007 0xc45388a5003a 0x73c00a801100d6 0x5a001c0110cfe) (w 0xbc40df81c50186 0x5e09282e08023 0x19ec06b80c10345 0x1ae400a8ceb0942)) (q (w 0x68c35c8058803b 0x29405c80c1013a 0xbe00a87dd01ca 0x1bf2018c1ad10a9) (w 0x230c1d9805b01e2 0xb1c041810f1a7e 0x1c02386c70de6 0x37407180030136))) (q (q (w 0xc01182c7000a 0x22e41e488ba8093 0xb44057404d802a 0x12a446a80518716) (w 0x45400b405985e2 0x148c17880590022 0x12a40248031014a 0x7fc15940118006)) (q (w 0x2b4400a84a90b5a 0x30406181a30066 0x43406c80e1000e 0x4400a80a50136) (w 0xc25480490062 0x12a417880508023 0x216c07c816b00e2 0xc4008888f1116)))) (q (q (q (w 0x148c25480230092 0x1b400140118006 0x38c07e80118022 0x43400e87dc802f) (w 0x7600a80b7109a 0x91423082a90f75 0x1ac017884f0506 0x3f400e80b70bc2)) (q (w 0x5e00880170136 0x1a9437880db0021 0x1c5200bc6c7002e 0x174c5fb884701ca) (w 0x12a40498887078a 0x4433f80030a46 0xda00bc015002e 0x1b1c00880170d4a))) (q (q (w 0x4400780028023 0x1e82008c0690007 0x38408e40178122 0x4c43e4401d8006) (w 0xec4080800d0686 0x57c09b400d8006 0x1a5431b896c805f 0x14cc4a086d3003e)) (q (w 0xc2b8888d0a36 0xe40454031869a 0x3dc1dd809507be 0x1f0c03f84710062) (w 0x10a418b832f063e 0x3444d8899018e 0x11c5ae8283011a 0x214363815f0876))))) (q (q (q (q (w 0x54001834d0136 0x2e0c080884e801b 0x213442483b1075a 0x3600a8003001a) (w 0x237c4d2862706e5 0x1a9437783330006 0xce006834d0d8e 0x18dc190833109f9)) (q (w 0x177c18081e70c72 0x213442a89f90422 0xcc00a80030082 0x3600e800d010a) (w 0x54426808d1165 0x73c00b80028067 0x12a006c00d0cfe 0x15f412683a518c2))) (q (q (w 0x2341e240178c62 0xd940064039908e 0x12a402686310bbe 0x762020c67f001a) (w 0x48c06f8c6113f6 0xd7407c824d002e 0x19fc02685df06ce 0x12a402081ad0c62)) (q (w 0xfc16d4017801a 0xcbc18f81eb0062 0x196c22b862f062e 0x2bc1b3835d1a1a) (w 0x31c1418007002e 0xadc21d8047196a 0x177c001809b02be 0x19fc00684a9009a)))) (q (q (q (w 0x36240064017869a 0xc7c090812a8063 0x5c30a86130052 0xa0c0638cb506ee) (w 0xd741a680310022 0x34254804d06ce 0xd1406840178cfe 0x6b407c828306ee)) (q (w 0x4400684a9002e 0xc841918034802f 0x146c2938cb506ee 0x32fc46f87190c72) (w 0xd3400885e50506 0x1a94377800d0006 0xa6363867f002e 0xa44fc8b0f03cd))) (q (q (w 0x5400b86a5000a 0x5dc07080b28053 0x3fc3a5873f037a 0xc846248b97179a) (w 0xa0c00c83790636 0xb1c07c80110bca 0x5c352800d0052 0x176c0194017802a)) (q (w 0x5c45c806b1166 0xa60088019802a 0x2e6a017c02f0005 0x154401780770666) (w 0xe0018029002e 0x13f2014c219109d 0xbe19886390c6e 0x144648b9b18ea))))))) (q (q (q (q (q (q (w 0x8c308828306aa 0x5c00185e10072 0xc60088019001a 0x8c30882830051) (w 0x5c00185e10072 0x1ac0088019001a 0xd8c01740298062 0xa45a68b9b18ea)) (q (w 0xe4011861106aa 0x4414180190bc2 0x1400b800d0006 0xe5c00d4003803a) (w 0x3643784a1094e 0x4607880d7121d 0x11c041810f1316 0x43c00886fc802f))) (q (q (w 0x5c00380470106 0x3b400940118136 0x44023805500f2 0x1a409c40118006) (w 0xc00880050132 0x28a008c0fd024e 0x126c65d831b02ee 0x18c38240138c22)) (q (w 0xc0218054802f 0xc04780d88033 0x26c36087d28037 0x7600180ad11f2) (w 0x234400e80a71145 0x1445888590006 0x385c032401d8006 0xed43ba87730e22)))) (q (q (q (w 0x2de46038027008a 0x6c403384051b46 0xc00881e50322 0x72c1184029802a) (w 0x1fec11f860f0c5e 0x732017c0110d36 0x1f0c0a3815d046e 0xddc18d8345005e)) (q (w 0xa0c04d815906f2 0xbe00880cb0bca 0xbc018c3330935 0x59c0f28029020e) (w 0xc00885e50506 0xacc1b7402f802a 0xbc003802c8067 0x74002867f0272))) (q (q (w 0x9c00b402d8006 0xb246d6812d03be 0x5e00881b10506 0xbe03f803319bd) (w 0x56401780170f9d 0x23245ae88c303fe 0x183200bc0150022 0x5c32081470a9a)) (q (w 0x3412006c69b001a 0x3404d861109f6 0x540e781e91172 0x541e187c6801b) (w 0x4643e440178026 0x174404d82a9002e 0x36c05e80910dce 0x7a4141800d00d6))))) (q (q (q (q (w 0x4c04d400d8022 0x178403587bd109e 0x344268855016e 0x54008800b000a) (w 0x22ca005c01d005a 0x2d742f085db00d6 0x42006c0150022 0x2fc00d4013822e)) (q (w 0x534682400b8016 0x2d43de88910c22 0x1544498887110a 0x2e00180150016) (w 0x1c00f86ef1a35 0x19fc45186710782 0xc00585510276 0x8345be8052800f))) (q (q (w 0x339c0e4869b0156 0x5e00a86e90a1a 0x1554271823b009d 0x7741d684e515fe) (w 0x18401382b307ca 0x340d88da3025a 0x19fc2d681ff0506 0x19c430383c1179a)) (q (w 0x126a00dc0150022 0x3400d884d161e 0x19fc2d681ff002e 0x5c04d8011002a) (w 0x4433f85ad03fe 0x1c00b8013002a 0x4ec33f85ad03fe 0x54008800b0aa2)))) (q (q (q (w 0x5402b40138006 0x1b0458087c6802f 0x5445983bb0c82 0xf0400f853b0062) (w 0x5c04d800d0ce2 0x1e00380130016 0x4e001811f11ad 0x5e00a80570135)) (q (w 0x3402180311171 0x1c0098017002a 0x6444940078016 0x1e001800b000e) (w 0x146c62f400b8922 0x41c0768c2d0027 0x40b382830052 0xc00388bd0bc6))) (q (q (w 0xea00bc0150022 0x1c00b80f30026 0x401081350022 0x1c46b88bd0bc6) (w 0x5400880030016 0xeb45bc88c68027 0x4445e83b10202 0x59c01080150006)) (q (w 0x22f446b85e30002 0x1c00a80110006 0x4010802b0016 0x4c46b88bd0bc6) (w 0x1c00580110006 0x103c4614001802a 0x182c3398c2d075a 0x21542a5896101da)))))) (q (q (q (q (w 0x440008009113e 0x1ea009c00d0016 0x4c01188771192 0x40048855115a) (w 0x405f80070016 0x40c6b7805e8027 0x4009800b0012 0x2efc0bd84fc8027)) (q (w 0x6c42db86350c66 0x4400686110afa 0x363088355000e 0x22e40098969025d) (w 0x2c00380010012 0x146c0ab4001802a 0x57407787d3004a 0x22c404880bd193e))) (q (q (w 0x26000800b0006 0x22f407489690175 0x2400a8003000e 0x9405e40098002) (w 0x242a580010122 0x229403d88968013 0x240008093116a 0x1c00a82c7000a)) (q (w 0xb1c002800c8017 0x73c00784f3173a 0x2400080930cfe 0x10ea005c0070016) (w 0x1ec03a40138122 0x1400588a706c6 0x24c33f806b058e 0x2e00380010012)))) (q (q (w 0x1c2798a850f75 0x5c05f8036802f 0x73c007801302ba 0x2404986a50cfe) (w 0x2e003800b0002 0x2c00080431179 0x16da007c003002a 0xb1c002800d0c02)) (q (w 0x24c2be85d70362 0x1c00780010012 0x10c46340058022 0x2c000806b000a) (w 0xf400040038006 0x30016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h28 h32 h44 h56 h58 h59 h64 h74 h76 h79 h100 h108 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1039,(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4102,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 Z1199 32),Z2086,Z3096⟩,⟨(R u76 Z596 76),(R u21 Z1449 21),(R u14 Z2348 14),Z3322⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u101 Z1932 101),Z2778⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R u121 Z1268 121),(R (R (R Z2166 u74 74) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨(R u14 Z674 14),(R u32 Z1504 32),Z2387,Z3420⟩,⟨Z931,(R u100 Z1754 100),Z2586,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4049,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2849⟩,⟨⟨(R u65 Z447 65),Z4149,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1338 u74 74) u122 122),(R (R Z2221 u108 108) u123 123),(R Z3207 u122 122)⟩,⟨(R u79 Z758 79),(R (R Z1547 u78 78) u96 96),Z2420,Z3503⟩,⟨Z968,(R u100 Z1800 100),Z2630,Z3907⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u85 Z1159 85),(R u56 Z2031 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1389 u123 123),Z2325,(R Z3260 u123 123)⟩,⟨(R u79 Z812 79),(R u79 Z1598 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1867 100),(R u56 Z2660 56),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4015,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1046 21),(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4117,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1214,(R u121 Z2102 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u76 (R Z612 u74 74) 76),(R u21 Z1461 21),Z2361,Z3327⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),Z2548,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z2799⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,(R u121 Z1280 121),Z2170,Z3168⟩,⟨(R u14 Z684 14),(R u32 Z1511 32),Z2399,Z3428⟩,⟨Z936,Z1758,(R Z2592 u122 122),Z3867⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R Z2853 u120 120)⟩,⟨⟨(R u14 Z465 14),Z4156,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1352,(R u37 Z2281 37),Z3227⟩,⟨(R u79 Z772 79),(R u32 Z1557 32),(R u79 Z2426 79),Z3519⟩,⟨Z972,Z1811,(R Z2642 u123 123),Z3911⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4088,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1169 85),Z2046,(R u57 Z2926 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1393 u123 123),(R u14 Z2333 14),Z3293⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1609 32),Z2476,Z3641⟩,⟨Z1022,(R u37 Z1873 37),(R u100 Z2676 100),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z1905,(R u56 Z2764 56)⟩,⟨⟨(R u79 Z331 79),Z4122,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1235,Z2117,(R u57 Z3111 57)⟩,⟨(R (R u76 Z616 76) u108 108),(R u85 Z1482 85),Z2372,Z3359⟩,⟨Z922,Z1732,(R (R Z2562 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R u56 Z2811 56)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z692 14) u142 142),(R u32 Z1515 32),Z2411,Z3488⟩,⟨Z945,Z1784,Z2606,Z3872⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u56 Z2863 56)⟩,⟨⟨(R u14 Z477 14),Z4160,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z776 79),Z1566,Z2435,Z3525⟩,⟨Z983,(R u100 Z1848 100),Z2647,Z3916⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4092,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u32 Z1187 32),(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨(R u76 Z547 76),(R u76 Z1428 76),Z2340,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2483 u108 108),Z3647⟩,⟨Z1028,(R u37 Z1878 37),(R u100 Z2683 100),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u56 Z2768 56)⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3129⟩,⟨(R u79 Z656 79),Z1496,(R Z2381 u78 78),Z3384⟩,⟨Z927,(R u100 Z1750 100),Z2568,Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1319,Z2207,Z3200⟩,⟨(R u79 Z753 79),(R u14 Z1519 14),(R u79 Z2415 79),Z3496⟩,⟨Z957,(R u100 Z1796 100),(R (R Z2618 u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),(R u56 Z2019 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1372,(R u101 Z2311 101),Z3246⟩,⟨(R u32 (R u14 Z793 14) 32),Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3606⟩,⟨Z990,(R u100 Z1860 100),(R u56 Z2652 56),Z3983⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4098,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u32 Z1193 32),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨Z554,Z1435,(R u14 Z2344 14),Z3318⟩,⟨Z894,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2487 u108 108),Z3663⟩,⟨Z1034,(R u37 Z1885 37),(R u100 Z2693 100),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4011,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1040,(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4114,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u56 (R u32 Z1200 32) 56),(R u121 Z2093 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u76 Z597 76),(R u21 Z1452 21),(R u14 Z2349 14),Z3323⟩,⟨Z900,(R u37 (R u1 Z1678 1) 37),Z2537,Z3689⟩⟩,⟨⟨⟨Z35,Z4031,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),Z2796⟩,⟨⟨Z399,Z4132,Z399,Z399⟩,(R u121 Z1271 121),(R (R (R Z2167 u74 74) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R u14 Z677 14),(R u14 Z1506 14),Z2388,Z3424⟩,⟨Z932,Z1755,(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2850⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1339 u74 74) u122 122),(R Z2222 u123 123),(R Z3209 u122 122)⟩,⟨(R u79 Z760 79),(R (R Z1550 u78 78) u96 96),(R u79 Z2421 79),Z3505⟩,⟨Z969,(R u100 Z1801 100),Z2636,Z3908⟩⟩,⟨⟨⟨Z147,Z4085,Z147,Z147⟩,(R u85 Z1166 85),(R Z2033 u36 36),(R u57 Z2923 57)⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1390 u123 123),Z2329,(R Z3262 u123 123)⟩,⟨(R u76 Z821 76),(R u79 Z1599 79),Z2464,Z3633⟩,⟨Z1016,(R (R u100 Z1868 100) u108 108),Z2662,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4016,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4118,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,(R u121 Z2106 121),(R (R Z3104 u108 108) u122 122)⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R u21 Z1462 21),Z2366,Z3328⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),Z2551,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R Z2802 u120 120)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,Z1282,Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z687 14),(R u32 (R u14 Z1512 14) 32),(R Z2406 u15 15),Z3430⟩,⟨Z941,Z1763,(R Z2593 u122 122),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R Z2855 u120 120)⟩,⟨⟨(R u14 Z466 14),Z4157,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1353,(R u37 Z2284 37),Z3231⟩,⟨(R u79 Z773 79),(R u32 Z1558 32),(R u79 Z2427 79),Z3521⟩,⟨Z980,Z1817,(R Z2644 u123 123),Z3912⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4089,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1170 85),(R u100 Z2048 100),(R u57 Z2927 57)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1422,Z2335,Z3296⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 Z1614 32),Z2477,Z3642⟩,⟨Z1024,(R u37 Z1874 37),Z2677,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R u56 Z2765 56)⟩,⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1239 57),Z2135,(R u57 Z3112 57)⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u85 Z1487 85),(R Z2377 u78 78),Z3372⟩,⟨Z923,(R Z1734 u36 36),(R (R Z2563 u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),Z1957,(R u56 Z2812 56)⟩,⟨⟨(R u1 Z408 1),Z4141,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3187⟩,⟨(R (R u14 Z693 14) u142 142),(R u32 (R u14 Z1516 14) 32),(R u79 Z2412 79),Z3489⟩,⟨Z946,Z1785,Z2613,Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u56 Z2869 56)⟩,⟨⟨(R u14 Z478 14),Z4161,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1571,Z2437,Z3557⟩,⟨Z985,(R u100 Z1854 100),(R u56 Z2648 56),Z3917⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4093,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1188,(R Z2061 u120 120),(R u121 Z2940 121)⟩,⟨(R u76 Z548 76),Z1429,Z2341,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2484 u108 108),Z3649⟩,⟨Z1031,(R u37 Z1879 37),(R u100 Z2687 100),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u56 Z2769 56)⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,(R u57 Z1251 57),(R (R Z2142 u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u79 Z657 79),Z1500,Z2382,Z3385⟩,⟨Z928,(R u100 Z1751 100),Z2570,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),Z2823⟩,⟨⟨(R Z429 u137 137),Z4146,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1325,(R (R Z2217 u108 108) u123 123),Z3204⟩,⟨(R u79 Z754 79),(R u14 Z1520 14),Z2416,Z3498⟩,⟨Z959,(R u100 Z1797 100),(R (R Z2619 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2020,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z528,Z1375,(R u101 Z2317 101),Z3257⟩,⟨(R u32 Z797 32),(R u79 Z1595 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1863 100),(R u56 Z2654 56),Z3984⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4099,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1194,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R u79 Z556 79),(R u76 Z1436 76),(R u14 Z2345 14),Z3319⟩,⟨Z896,Z1659,Z2488,Z3665⟩,⟨Z1036,(R u37 (R Z1888 u5 5) 37),(R Z2695 u120 120),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4012,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1041,(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u14 Z261 14),Z4115,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u56 Z1201 56),(R u121 Z2096 121),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u76 Z599 76),(R u21 Z1456 21),Z2356,Z3325⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),Z2541,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u101 Z1934 101),Z2797⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u121 Z1274 121),(R (R Z2168 u74 74) u122 122),Z3158⟩,⟨(R u14 Z681 14),Z1507,Z2390,Z3425⟩,⟨Z933,Z1756,(R Z2589 u122 122),Z3865⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2851⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1340 u74 74) u122 122),Z2276,(R Z3210 u122 122)⟩,⟨(R u79 Z763 79),Z1553,(R u79 Z2424 79),Z3506⟩,⟨Z970,Z1808,Z2639,Z3909⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4086,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R u57 Z2924 57)⟩,⟨(R u76 Z541 76),(R Z1391 u123 123),Z2330,(R Z3263 u123 123)⟩,⟨Z830,(R Z1601 u96 96),Z2471,Z3635⟩,⟨Z1020,(R (R u100 Z1869 100) u108 108),(R u56 Z2665 56),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4119,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R Z1230 u96 96) u120 120),(R u121 Z2109 121),Z3105⟩,⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R u85 Z1475 85),Z2367,Z3351⟩,⟨Z920,Z1712,Z2557,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R Z2803 u120 120)⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,Z1288,Z2183,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z688 14),(R u32 Z1513 32),(R Z2408 u15 15),Z3445⟩,⟨Z943,Z1765,Z2594,Z3870⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R Z2856 u120 120)⟩,⟨⟨Z469,Z4158,Z469,Z469⟩,Z1355,(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z774 79),(R u32 Z1560 32),(R u79 Z2428 79),Z3522⟩,⟨Z981,(R u100 Z1845 100),(R Z2645 u123 123),Z3913⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4090,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1171 85),(R u100 Z2050 100),(R u57 Z2928 57)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u76 Z1423 76),(R u14 Z2336 14),Z3302⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 Z1620 32),Z2481,Z3644⟩,⟨Z1026,(R u37 Z1875 37),(R u100 Z2681 100),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u56 Z2766 56)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1242 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z618,(R u85 Z1490 85),(R Z2378 u78 78),Z3378⟩,⟨Z924,(R Z1735 u36 36),(R (R Z2565 u58 58) u178 178),Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z1958,(R u56 Z2813 56)⟩,⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3198⟩,⟨(R (R u14 Z695 14) u142 142),(R u14 Z1517 14),Z2413,Z3491⟩,⟨Z954,(R Z1787 u36 36),(R (R Z2615 u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),Z2009,(R u56 Z2872 56)⟩,⟨⟨Z479,Z4165,Z479,Z479⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3239⟩,⟨(R u32 (R u14 Z791 14) 32),(R Z1579 u15 15),Z2439,Z3559⟩,⟨Z988,(R u100 Z1856 100),Z2649,Z3981⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4094,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u56 Z1189 56),Z2064,(R u121 Z2941 121)⟩,⟨(R u79 Z550 79),(R u76 Z1430 76),(R u14 Z2342 14),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2485,Z3651⟩,⟨Z1032,(R u37 Z1880 37),Z2688,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u37 Z1912 37),Z2770⟩,⟨⟨Z369,Z4128,Z369,Z369⟩,Z1256,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u79 Z660 79),(R u32 Z1501 32),Z2383,Z3412⟩,⟨Z929,(R u100 Z1752 100),Z2579,Z3817⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4047,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2824⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1336 u122 122),(R (R Z2219 u108 108) u123 123),(R Z3205 u122 122)⟩,⟨(R u79 Z756 79),Z1533,(R u79 Z2417 79),Z3500⟩,⟨Z962,(R u100 Z1798 100),(R (R Z2620 u59 59) u179 179),Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R u56 Z2025 56),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z532,Z1381,(R u101 Z2320 101),(R Z3258 u123 123)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1596 79),(R (R Z2459 u64 64) u176 176),Z3612⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u100 Z1865 100) u108 108),Z2656,Z3985⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4100,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1196 32),(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z557 79),(R u76 Z1440 76),Z2346,Z3320⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3666⟩,⟨Z1037,(R u101 Z1889 101),Z2700,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 (R u32 Z1202 32) 56),(R u121 Z2100 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u76 Z608 76),(R u21 Z1458 21),Z2358,Z3326⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),Z2547,Z3703⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u101 Z1935 101),Z2798⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u121 Z1277 121),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3166⟩,⟨(R u14 Z683 14),(R u14 Z1510 14),Z2394,Z3427⟩,⟨Z934,Z1757,(R Z2591 u122 122),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u101 Z1987 101),Z2852⟩,⟨⟨(R Z455 u74 74),Z4153,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1341,(R u37 Z2278 37),Z3211⟩,⟨(R u79 Z769 79),(R u32 Z1554 32),Z2425,Z3517⟩,⟨Z971,Z1810,(R Z2641 u123 123),Z3910⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4087,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u57 Z2925 57)⟩,⟨(R u76 Z542 76),(R Z1392 u123 123),Z2332,Z3291⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1608 32),Z2475,Z3639⟩,⟨Z1021,(R (R u100 Z1870 100) u108 108),Z2675,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4121,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1232 u96 96) u120 120),Z2112,(R u57 Z3106 57)⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R u85 Z1481 85),Z2369,Z3357⟩,⟨Z921,Z1729,Z2560,Z3755⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2806⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,Z1305,Z2188,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z690 14),(R u32 (R u14 Z1514 14) 32),Z2409,Z3449⟩,⟨Z944,Z1782,Z2604,Z3871⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u56 Z2862 56)⟩,⟨⟨(R u14 Z476 14),Z4159,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1358,(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z775 79),(R u32 Z1562 32),Z2429,Z3524⟩,⟨Z982,(R u100 Z1847 100),(R Z2646 u123 123),Z3915⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4091,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1182,Z2052,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z546 76),Z1424,(R u14 Z2339 14),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2482 u108 108),Z3645⟩,⟨Z1027,(R u37 Z1876 37),Z2682,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u56 Z2767 56)⟩,⟨⟨(R u79 Z346 79),Z4125,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1245 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1493 85),(R Z2379 u78 78),Z3380⟩,⟨Z925,(R u100 Z1749 100),(R (R Z2567 u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z415 1),Z4143,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3199⟩,⟨(R u79 Z751 79),Z1518,Z2414,Z3495⟩,⟨Z956,(R Z1788 u36 36),(R (R Z2616 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2011,(R u56 Z2875 56)⟩,⟨⟨(R Z483 u12 12),Z4166,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3245⟩,⟨(R u14 Z792 14),(R u79 Z1591 79),Z2444,Z3560⟩,⟨Z989,(R u100 Z1857 100),Z2651,Z3982⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4097,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u56 (R u32 Z1191 32) 56),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨(R u79 Z551 79),(R u76 Z1434 76),Z2343,Z3317⟩,⟨Z883,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2486 u108 108),Z3661⟩,⟨Z1033,(R u37 Z1882 37),(R u100 Z2689 100),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u37 Z1913 37),Z2771⟩,⟨⟨(R Z374 u136 136),Z4130,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1265 121),(R (R Z2164 u108 108) u122 122),(R u121 Z3138 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 (R u14 Z1503 14) 32),Z2385,Z3418⟩,⟨Z930,(R u100 Z1753 100),Z2583,Z3823⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2832⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1337 u74 74) u122 122),(R (R Z2220 u108 108) u123 123),(R Z3206 u122 122)⟩,⟨(R u79 Z757 79),Z1544,(R u79 Z2418 79),Z3501⟩,⟨Z967,(R u100 Z1799 100),Z2626,Z3905⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R u85 Z1158 85),Z2026,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R (R Z533 u12 12) u15 15),Z1384,(R u101 Z2322 101),(R Z3259 u123 123)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u100 Z1866 100) u108 108),(R u56 Z2658 56),Z3986⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4101,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u56 (R u32 Z1197 32) 56),(R u57 Z2080 57),Z3052⟩,⟨Z558,(R Z1442 u96 96),(R u14 Z2347 14),Z3321⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),Z2511,Z3668⟩,⟨Z1038,(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
