import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2690513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951596797976) (lf 57349) (lf 57349)) (lf 1384489) (lf 128107132035271) (lf 68726792429613)) (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 2023651)) (node (lf 47832447000599) (lf 3691397142) (lf 123709622509721) (lf 3227913)) (node (lf 1297089473536073744) (lf 1153027620231151776) (lf 1153045214430691488) (lf 3260747))) (node (node (node (lf 10000375941) (lf 105564391079976) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 5436448837) (lf 1135039063399170220)) (node (lf 9731956871) (lf 106114751783081) (lf 132505178546321) (lf 8389615707)) (node (lf 14429642899) (lf 16845873339) (lf 14832853147) (lf 3244321)) (node (lf 55528894308389) (lf 11953940565911115702276) (lf 55531914428452) (lf 3244383))) (node (node (node (lf 11208302727) (lf 131953475846196) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 15906480269) (lf 131957436039342)) (node (lf 7674638247921714299016) (lf 8855301943827497320616) (lf 14430134419) (lf 141304224768237)) (node (lf 119307280490633) (lf 11658900734477227950124) (lf 12839492374438441812044) (lf 3260715)) (node (lf 125905692565637) (lf 56630151028807) (lf 60480052314150) (lf 3244399))) (node (node (node (lf 40133852209157) (lf 126456722931776) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 1712209) (lf 132507057660081)) (node (lf 7748434236364146507923) (lf 1482805) (lf 990910679573102740) (lf 141303419248833)) (node (lf 10805764239) (lf 12819325111) (lf 794703) (lf 3350935)) (node (lf 10847144907794660253702) (lf 118211393151111) (lf 132506789388489) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 1490998) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 8560262138234951729288) (lf 13429788191944442740780)) (node (node (lf 110512261111941) (lf 138552827412566) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446959) (lf 114912858284177) (lf 2056403)) (node (lf 10256777027746147745798) (lf 1107989974220161190) (lf 119311307448473) (lf 3244301)) (node (lf 12953329809) (lf 1613893) (lf 1859683) (lf 3211601))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 7315497029) (lf 62129856897071)) (node (lf 13892706439) (lf 132504104607919) (lf 8855446076609906966672) (lf 16980599003)) (node (lf 14429905047) (lf 16845856923) (lf 1810525) (lf 3227941)) (node (lf 55528894275589) (lf 125908377215173) (lf 1062977070778040516) (lf 3342687))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 663631) (lf 62129856946225)) (node (lf 1204243) (lf 3959857203) (lf 6174711890) (lf 141304224522429)) (node (lf 972865490711134356) (lf 139100906021045) (lf 123709890928845) (lf 3211569)) (node (lf 1026919682631049348) (lf 56630687948871) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 117661166649416) (lf 40134926016521) (lf 40134926016521)) (lf 495422350444249102) (lf 62127843434513) (lf 8892402629997261095088)) (node (lf 99516071190661) (lf 3557179428) (lf 5839052823) (lf 141303352131776)) (node (lf 104464343318678) (lf 4362567728) (lf 1843297) (lf 3260741)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 1080992019110461640) (lf 138548129792016)))) (node (node (node (node (lf 1089541) (lf 1753174) (lf 1089541) (lf 1089541)) (lf 26391030824968) (lf 745549) (lf 139104396091597)) (node (node (lf 110512261243017) (lf 138553498501216) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446957) (lf 123709085556937) (lf 1728691)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 1008925627771322520) (lf 3277079)) (node (lf 123705863905425) (lf 55531042054213) (lf 15436906723) (lf 3293523))) (node (node (node (lf 1543577607) (lf 138549740404776) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 14832771277) (lf 7449927727)) (node (lf 26940249612297) (lf 132503030833321) (lf 5704933395) (lf 2072701)) (node (lf 2147688470) (lf 68723839311931) (lf 53332555767885) (lf 3211559)) (node (lf 99517413531813) (lf 117111747289221) (lf 1062977070777794724) (lf 3309923))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 909391) (lf 62129789829168)) (node (lf 369322658980085779) (lf 3959840787) (lf 117112149942421) (lf 1153060609606779068)) (node (lf 155037179535378) (lf 139100905971885) (lf 1008927827197329612) (lf 3326257)) (node (lf 56628003282983) (lf 12027736550504854511622) (lf 9076870068535266164902) (lf 1179664))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 62128917192781) (lf 1007715)) (node (lf 810731505810817156) (lf 103366241173668) (lf 1108004270019068054) (lf 3227907)) (node (lf 1318945) (lf 35738154827808) (lf 53332555735073) (lf 3211591)) (node (lf 127004935774343) (lf 44535120453641) (lf 1941613) (lf 100065759117336)))) (node (node (node (node (lf 4630814725) (lf 1966192) (lf 4630814725) (lf 4630814725)) (lf 128104984289445) (lf 1794253) (lf 139104127590573)) (node (node (lf 1206988890464952324) (lf 131956831289446) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 62126769446929) (lf 123709085556881) (lf 16577650871)) (node (lf 100615582834823) (lf 8254890043) (lf 8255152219) (lf 3277083)) (node (lf 1351717) (lf 46734412128261) (lf 55531981545509) (lf 3277149))) (node (node (node (lf 4764917767) (lf 116560312827956) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 15906480325) (lf 132507191861423)) (node (lf 2951695242168969052172) (lf 106114751733905) (lf 14430150867) (lf 68727664902236)) (node (lf 88520954929301) (lf 68723839311917) (lf 12839366271999406669900) (lf 3326247)) (node (lf 125906229469349) (lf 1026932878649892996) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 116561118134336) (lf 40134925950983) (lf 40134925950983)) (lf 15906349229) (lf 16040714439) (lf 141303419363565)) (node (lf 14161191059) (lf 12148170899) (lf 990910679573217476) (lf 999534)) (node (lf 119859250946194) (lf 12953575611) (lf 6510305367) (lf 3178813)) (node (lf 30239724199943) (lf 127008023060679) (lf 128108608659625) (lf 105562780467216))) (node (node (node (lf 92919001325703) (lf 125358553464916) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 62127843385361) (lf 811059)) (node (lf 30238247673875) (lf 103366241058964) (lf 123709622509781) (lf 3318163)) (node (lf 53330676293649) (lf 106115557105825) (lf 141302345474209) (lf 3342663)) (node (lf 127005875298439) (lf 43985364631560) (lf 68727060930637) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 8560262142083443769540) (lf 13429788193594314358828)) (node (node (lf 110510650499205) (lf 125358687682646) (lf 110510650499205) (lf 110510650499205)) (lf 26941189333009) (lf 101553901350691461298454544) (lf 2023635)) (node (lf 47832446984211) (lf 30239925518358) (lf 119311441666201) (lf 3293449)) (node (lf 10805780625) (lf 9445602264933595480224) (lf 1153045214430625952) (lf 3293515))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 6241787981) (lf 1957999)) (node (lf 11745239183) (lf 97318524493969) (lf 132506252353681) (lf 8389615675)) (node (lf 118209782145171) (lf 12819325083) (lf 14698569883) (lf 3293473)) (node (lf 55528088969221) (lf 117111747322053) (lf 59380406452260) (lf 3277151))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 7315234853) (lf 8707854109071898083468) (lf 131407076245678)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 1744981) (lf 139105067180253)) (node (lf 119307817394313) (lf 11658900736126696718380) (lf 123709890978005) (lf 3309867)) (node (lf 125906229436549) (lf 56630687899719) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 131954281152576) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 53331750412361) (lf 141303419314385)) (node (lf 99516071190675) (lf 33538661834789) (lf 1761367) (lf 141304157569248)) (node (lf 10403111055) (lf 12819292335) (lf 745559) (lf 3178821)) (node (lf 10847144912192706764806) (lf 127007486173319) (lf 132506789388457) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 1572928) (lf 1204357) (lf 1204357)) (lf 26391030841380) (lf 8560262142083443769480) (lf 139104396091621)) (node (node (lf 92919001391241) (lf 125359358771296) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605737) (lf 132506252353743) (lf 2056371)) (node (lf 10256777044238822162438) (lf 1107989974220161174) (lf 123709622395033) (lf 3244303)) (node (lf 15100813457) (lf 46734412161093) (lf 6913040483) (lf 3293521))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 7315628109) (lf 7584211023)) (node (lf 13892968591) (lf 132503030849681) (lf 1728595) (lf 16980598971)) (node (lf 118209782145159) (lf 9224227824150620029082) (lf 53332555817045) (lf 3309861)) (node (lf 10773132750418941878276) (lf 117111478853765) (lf 1062977070778040484) (lf 3162467))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 7449747535) (lf 62129856716849)) (node (lf 1812127763) (lf 3557187603) (lf 5704925252) (lf 139104127525053)) (node (lf 972861642219094152) (lf 106115557138605) (lf 139103322218709) (lf 3244337)) (node (lf 1368103) (lf 56630687883271) (lf 9076870068535266394278) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 53331750395977) (lf 9445818464107209818288)) (node (lf 117108257235077) (lf 4026966052) (lf 47834259308566) (lf 3162371)) (node (lf 104464343318670) (lf 4362567712) (lf 6510321745) (lf 3293509)) (node (lf 127005338443943) (lf 1035945575865442438) (lf 1049465172316979368) (lf 1245208)))) (node (node (node (node (lf 2483101701) (lf 1835104) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 745551) (lf 139104396091565)) (node (node (lf 6198790635083801870468) (lf 126459138850916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416572945) (lf 132505178579145) (lf 1126035161941164210)) (node (lf 10268893319) (lf 1531963) (lf 1794139) (lf 3293463)) (node (lf 123708011454617) (lf 46734143692805) (lf 1876069) (lf 3342675))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 15906513101) (lf 13503521126143398363182)) (node (lf 44532435656713) (lf 106114751766673) (lf 6107619411) (lf 68727732019293)) (node (lf 1677901832) (lf 68723570860085) (lf 68725987057749) (lf 3227943)) (node (lf 95119098552453) (lf 125907840311429) (lf 1892455) (lf 3342691))) (node (node (node (lf 40133315338247) (lf 131953610063926) (lf 40133315338247) (lf 40133315338247)) (lf 11611185293) (lf 647183) (lf 62129789599792)) (node (lf 10134659219) (lf 11289668611578937106450) (lf 121510599237781) (lf 1139548160517701820)) (node (lf 12550627475) (lf 864795044787683500) (lf 1135030266232520916) (lf 3227955)) (node (lf 30239321546759) (lf 118211393167559) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 84122371432583) (lf 138551887888456) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 53331750395921) (lf 1007699)) (node (lf 954846693886673028) (lf 103366241173652) (lf 9076770979996205891734) (lf 3252619)) (node (lf 35736342700049) (lf 106115691421857) (lf 53332488618016) (lf 3227975)) (node (lf 100617059360903) (lf 43985364631620) (lf 68727060930661) (lf 105563317338136)))) (node (node (node (node (lf 10000343173) (lf 2064508) (lf 10000343173) (lf 10000343173)) (lf 128104447385737) (lf 1794255) (lf 130307497500845)) (node (node (lf 1207006484530044932) (lf 138553901154406) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 91880723694654925561987088) (lf 132505178579089) (lf 135805122822326)) (node (lf 118207768879239) (lf 549472143847866394) (lf 745555) (lf 3326235)) (node (lf 29140078370853) (lf 55531042021381) (lf 59930162274341) (lf 3293533))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 13758931085) (lf 131407143362735)) (node (lf 114910844690577) (lf 132504104607913) (lf 14698586323) (lf 68727664902204)) (node (lf 88520954929289) (lf 68723570810925) (lf 12839492374438441861204) (lf 3162411)) (node (lf 125905424130181) (lf 1026937276964839556) (lf 60480052543558) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 117660629778496) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 13893165199) (lf 132507192107217)) (node (lf 12013723795) (lf 12550856883) (lf 990910679573217428) (lf 141304224686305)) (node (lf 10805797015) (lf 106115691372719) (lf 794715) (lf 3244349)) (node (lf 56628540203047) (lf 118210990497927) (lf 132506789404873) (lf 109960827043856))) (node (node (node (lf 110511187370119) (lf 126458065109076) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 62128917192721) (lf 679987)) (node (lf 47830433718291) (lf 1499191) (lf 119311441764553) (lf 3326211)) (node (lf 1297071879269580816) (lf 141300197728433) (lf 141302345441489) (lf 3162443)) (node (lf 819750800968704134) (lf 43985364615176) (lf 68727060930605) (lf 123155503644696))))) (node (node (node (node (node (lf 155655) (lf 1376296) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 7969930299079227113608) (lf 13429734148748914294828)) (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688745) (lf 123709085573321) (lf 2023603)) (node (lf 47832446984199) (lf 3691298838) (lf 123709622493385) (lf 3326217)) (node (lf 12953329817) (lf 1153027620231053472) (lf 1153045214162190496) (lf 3342667))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 7315529805) (lf 7584211047)) (node (lf 13892722831) (lf 132503030849705) (lf 8855446076609906966728) (lf 1007707)) (node (lf 12282159239) (lf 16845889723) (lf 16846119067) (lf 3326241)) (node (lf 29140078338053) (lf 125907840344261) (lf 130307766132901) (lf 3293535))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 1695823) (lf 1974385)) (node (lf 7674638256168252850312) (lf 1466419) (lf 51132995625029) (lf 139105067180221)) (node (lf 720660063086346376) (lf 106115557187765) (lf 139103322218715) (lf 3326251)) (node (lf 810742502202318980) (lf 47833655336967) (lf 128108608413863) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 138551351017536) (lf 22541666230281) (lf 22541666230281)) (lf 3154436111) (lf 62127843434569) (lf 9445818464107210014928)) (node (lf 117108257235091) (lf 32988906012708) (lf 5839151127) (lf 141304157569216)) (node (lf 855771900466610318) (lf 1581121) (lf 712783) (lf 3195205)) (node (lf 10847144912193109417990) (lf 127008023044231) (lf 128108474212521) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 1638472) (lf 1204359) (lf 1204359)) (lf 22542538801160) (lf 8560262142083443753096) (lf 132507057823949)) (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 26941055115281) (lf 123709085573265) (lf 1859795)) (node (lf 10268893331) (lf 1107986125593821334) (lf 1008925627905638600) (lf 3211543)) (node (lf 15101075617) (lf 55530505183301) (lf 194620404039779) (lf 3162451))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 3984911095072614285324) (lf 7584210991)) (node (lf 927837190414786694) (lf 106114751766697) (lf 5839167571) (lf 16846119099)) (node (lf 1253401) (lf 1548349) (lf 68725987057755) (lf 3326245)) (node (lf 10773348923201055662084) (lf 125907571875973) (lf 1044961022799544484) (lf 3195235))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 647239) (lf 62129722499121)) (node (lf 3422740499) (lf 3959873587) (lf 6174711876) (lf 1153060609606910172)) (node (lf 972865490711134344) (lf 139101174472885) (lf 139103322218701) (lf 3260721)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 8781695141208057757862) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 125357748158536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 62127843418185) (lf 9445818464106941382832)) (node (lf 117110136316053) (lf 103915996995733) (lf 1108004270019068102) (lf 3187075)) (node (lf 104464343285902) (lf 35738154827808) (lf 6510321697) (lf 3342661)) (node (lf 100616656707719) (lf 1646665) (lf 1080992019110232232) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 1867876) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 181425459019852) (lf 132507057627309)) (node (node (lf 7379382255801213173892) (lf 131956697071716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446953) (lf 114912724066449) (lf 16577781975)) (node (lf 12282175639) (lf 4094124083) (lf 761947) (lf 3326231)) (node (lf 123708011454609) (lf 55530236715013) (lf 59930162520133) (lf 3178845))) (node (node (node (lf 4764803079) (lf 105565196386356) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 14027432077) (lf 132507192058063)) (node (lf 44533509529617) (lf 132504104607917) (lf 5839151123) (lf 68727731888189)) (node (lf 17593863946248) (lf 35738221977645) (lf 68725987057741) (lf 3260711)) (node (lf 125905692598437) (lf 125908377182341) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 22541666164743) (lf 138550679928886) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 14027448519) (lf 62129655382064)) (node (lf 10403094675) (lf 12282405043) (lf 119311307415701) (lf 1153060608667254972)) (node (lf 14698111123) (lf 1135012671898730668) (lf 1135030266232520908) (lf 3309875)) (node (lf 56628540153895) (lf 127007486189767) (lf 132506789404901) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 117661971955796) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 62128917192777) (lf 1007667)) (node (lf 954862087049461892) (lf 99517749035156) (lf 1108004270018969750) (lf 3260675)) (node (lf 53328528744465) (lf 141300197744829) (lf 141302345474265) (lf 3260743)) (node (lf 127005875364007) (lf 360328107062231048) (lf 62129722662989) (lf 109961363914776)))) (node (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 14631420108) (lf 139104127393965)) (node (node (lf 112161729912964) (lf 138554572243056) (lf 112161729912964) (lf 112161729912964)) (lf 91882494582086001678942224) (lf 132506252353737) (lf 2056315)) (node (lf 118209782161559) (lf 12819341499) (lf 1007707) (lf 3178785)) (node (lf 55528357437477) (lf 11953868503918762827780) (lf 59380406698052) (lf 3342685))) (node (node (node (lf 9597689991) (lf 125356405981236) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 15906611405) (lf 131957436235982)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 14295916691) (lf 68727664771132)) (node (lf 119307280507017) (lf 11658630518499585720364) (lf 12839492374438441861196) (lf 3195179)) (node (lf 99517413499013) (lf 1630279) (lf 60480052543526) (lf 3162479))) (node (node (node (lf 40133315338245) (lf 123158187999296) (lf 40133315338245) (lf 40133315338245)) (lf 8707709976289488437388) (lf 16040714383) (lf 132507191877809)) (node (lf 14161207443) (lf 12282388627) (lf 972894631594852500) (lf 141304224686273)) (node (lf 10805797007) (lf 12953575607) (lf 6510272591) (lf 3309885)) (node (lf 56628540137479) (lf 127007083520135) (lf 132506789404841) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 131955623329876) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 101553310987325458780586000) (lf 67076786634802)) (node (lf 30238247673863) (lf 30239992635415) (lf 119311441764505) (lf 3350935)) (node (lf 1297089471455625232) (lf 869299194305052832) (lf 1153045214430691536) (lf 3195211)) (node (lf 1035923583082487942) (lf 114912455614661) (lf 62129722466349) (lf 125354526933016))))) (node (node (node (node (node (lf 141838207991812) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 26940786663433) (lf 8560226109437932765320) (lf 13429788193594314162220)) (node (node (lf 110511187370117) (lf 131955757547606) (lf 110511187370117) (lf 110511187370117)) (lf 35737416622097) (lf 132505178595529) (lf 2056419)) (node (lf 10256632912558071889926) (lf 855784546461073558) (lf 123709622493337) (lf 3195149)) (node (lf 15100813465) (lf 1153027620096835744) (lf 9445746396616225063072) (lf 3178833))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 6241755205) (lf 62129856897103)) (node (lf 11745222791) (lf 106114751783057) (lf 8855378520966094717072) (lf 1007675)) (node (lf 14429642887) (lf 12550824091) (lf 1126020867820241050) (lf 3178789)) (node (lf 55528894341157) (lf 112713432342661) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 13355835527) (lf 109963377180726) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 5436465223) (lf 62129856946257)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 50583239802948) (lf 141304224653501)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 139103053766869) (lf 3178801)) (node (lf 1026915284316102788) (lf 56629748359175) (lf 131407143297191) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 62128917192783) (lf 9445818464107210014896)) (node (lf 117110136283283) (lf 4026966066) (lf 47834326425623) (lf 141304157438144)) (node (lf 87971266216078) (lf 35738221944865) (lf 1576312652178309198) (lf 3227973)) (node (lf 100617059377319) (lf 963883583378350214) (lf 132506789159081) (lf 131951059927056)))) (node (node (node (node (lf 9798992004) (lf 1736788) (lf 9798992004) (lf 9798992004)) (lf 26391030841352) (lf 647245) (lf 132507057823917)) (node (node (lf 110512261177481) (lf 131956428636256) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672361) (lf 132505178595473) (lf 1859763)) (node (lf 100615582834835) (lf 1107989974220062870) (lf 1008925627905638552) (lf 3227927)) (node (lf 106113677861009) (lf 42336097181701) (lf 15504023779) (lf 3277139))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 163831125229612) (lf 14027432133) (lf 7449927759)) (node (lf 1187857) (lf 97318390276241) (lf 6107603027) (lf 138555311210682)) (node (lf 18143619768329) (lf 35738222026805) (lf 68725718605909) (lf 3162407)) (node (lf 10773348927599370608644) (lf 125908377247941) (lf 1062975421309026468) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 7449731143) (lf 62129789829200)) (node (lf 5570224147) (lf 3691405331) (lf 121510330785941) (lf 1153060609606910140)) (node (lf 972865490711117960) (lf 139101174472877) (lf 139103053717709) (lf 3309873)) (node (lf 25841275035655) (lf 12027736546106405347334) (lf 9076843046387410583718) (lf 83572547584016))) (node (node (node (lf 79791760533807327459983364) (lf 126457259802696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 44535388905489) (lf 9445818463007429755056)) (node (lf 117110136283269) (lf 103915996881045) (lf 972895731106496662) (lf 3195139)) (node (lf 104463940632718) (lf 4362469408) (lf 6510223393) (lf 3162439)) (node (lf 127005875314855) (lf 40136939708425) (lf 1080992018976014504) (lf 98966247473176)))) (node (node (node (node (lf 2483134469) (lf 1884262) (lf 2483134469) (lf 2483134469)) (lf 97318121808009) (lf 1695949) (lf 139104127590605)) (node (node (lf 7379454313395251101828) (lf 138553766936676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695639569) (lf 132506252353741) (lf 16577781943)) (node (lf 14429659287) (lf 4094124059) (lf 6241869907) (lf 3244315)) (node (lf 1008911880453030032) (lf 55531042086981) (lf 59930162520101) (lf 3244381))) (node (node (node (lf 2617434119) (lf 109963242962996) (lf 2617434119) (lf 2617434119)) (lf 12483674284) (lf 14832738501) (lf 132507192058031)) (node (lf 2951623176328392572936) (lf 132503030833297) (lf 12470404365078758055954) (lf 68726792364093)) (node (lf 2147688456) (lf 68723839311925) (lf 68725718556749) (lf 3309863)) (node (lf 99517145063557) (lf 954875284611965060) (lf 61029808365607) (lf 3195245))) (node (node (node (lf 40133852209159) (lf 109964048269376) (lf 40133852209159) (lf 40133852209159)) (lf 12684992653) (lf 16040730831) (lf 132507192107241)) (node (lf 12013707411) (lf 12550840499) (lf 121510330671253) (lf 1007727)) (node (lf 14698373275) (lf 106115691405495) (lf 1135030266232471756) (lf 3326259)) (node (lf 56627600613383) (lf 113812943986823) (lf 128108608659657) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 123159530176596) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 53331750363153) (lf 811091)) (node (lf 1237015) (lf 846776247694688404) (lf 1108003719927611542) (lf 3293443)) (node (lf 53330676293657) (lf 141300197744817) (lf 123709890961569) (lf 3293511)) (node (lf 127005338427527) (lf 40136872591368) (lf 62129722662957) (lf 116558433779736)))) (node (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957412) (lf 1679437) (lf 1080994217999302828)) (node (lf 1216014781417381894) (lf 91882494649641645491191824) (lf 123709085524113) (lf 1024123)) (node (lf 12282159251) (lf 12685107355) (lf 16846135515) (lf 3211553)) (node (lf 29139809902597) (lf 11953940561512800755716) (lf 59380406698020) (lf 3211615))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 14832738445) (lf 131957436235950)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 14698602707) (lf 68726725247036)) (node (lf 119307817394325) (lf 11658900736126696767532) (lf 12839492372788973043788) (lf 3244331)) (node (lf 125906229502117) (lf 47834058006599) (lf 56631426072614) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 125357211287616) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 1071971074416623758) (lf 141303419347153)) (node (lf 14161240211) (lf 12550824083) (lf 990909030104334484) (lf 141304224555201)) (node (lf 12819112091) (lf 12953575599) (lf 794711) (lf 3326269)) (node (lf 10846928735012546469894) (lf 127008023109831) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 101553901283135817486237712) (lf 2056439)) (node (lf 47830433718279) (lf 3691397158) (lf 123709622509769) (lf 3178761)) (node (lf 1297089473536073752) (lf 1153027620231151792) (lf 1013430876934635680) (lf 3244363)) (node (lf 1035927981531652230) (lf 119311039013063) (lf 68726792429645) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1e1838685061d 0x131a187c2d50615 0xb9a44fc6b90ce6 0x17c00348a1858e) (w 0x1a3c2e548a380aa 0x40409848a58d0a 0x22a631286d8914f 0x136c30580290771)) (q (w 0x12ec35486cd09b2 0x22b633a83009157 0x22be366868909b5 0x1322458c2c70601) (w 0x1a7c35e48b3895a 0x22de089800e916b 0x1a0c27a48b9821a 0x13d61e984ef89de))) (q (q (w 0x22ee07783ab09b9 0x22f616e82db02b1 0x219239ac7c30e69 0x53245fc891031a) (w 0xd7c11b48c1830e 0x6140a648c386b2 0x231e2c585ba918b 0x1df2464c0ed09b5)) (q (w 0x61c0a348cb8f9a 0x21ac2848876919b 0x142c2838866919f 0x140c44048cf919e) (w 0x142c43448d190d6 0x2172468c8d10a02 0x234e0a68187118a 0x16a246ac6770b41)))) (q (q (q (w 0xf642e748d78bca 0x236e34c830a91b3 0xba246ec3d909e5 0xe8c26c48df858e) (w 0x238e34f86d891c3 0xcaa472c3db09dd 0x3b440748e78d56 0x1a1417948e9900e)) (q (w 0x23b6386810891d7 0x237a477c2ad046d 0x99417f48f18026 0x23ce15d838684cb) (w 0x204a47ac49d0b0d 0x1b4a47bc80d0a16 0x20da47cc5290be2 0x1b5247dc86701da))) (q (q (w 0x1be438948fd8c16 0x1c4e34586ce8df3 0x23fe42080ed10f9 0x1e0a480c6250ca5) (w 0x8bc20a87430f4e 0x39c16c82f29207 0x241e15d837e920b 0x1b42484c3db001d)) (q (w 0x1bf43a2490b869a 0x237c4044745845e 0x243e25c84da921b 0xd74488c1ed060d) (w 0x245625684ca9227 0x168248bc2dd0615 0x1aac11b49198cf2 0x1c3e3e4870e9237))))) (q (q (q (q (w 0x2476204842f0815 0x8da38ac6fd0e29 0x184436a491f8492 0x248e1ed84f29243) (w 0x200a492c1e7060d 0xd7418549278a66 0x20d2495c2dd1253 0x2162496c83b0326)) (q (w 0x89a497c8770326 0x162c2d049318576 0x24d62f886d49267 0xc3249bc60b0cc9) (w 0x149a49cc6830d22 0x3540b2493b8d52 0x24f60c2814482cb 0x132a49fc54d0af9))) (q (q (w 0x1d0c11749418cf6 0x177c0f882248e87 0x251631285ba9287 0x6c411349478b16) (w 0xaec1c24949855a 0x253634c830c9297 0x253e08c810f001d 0x25461ef83d510d1)) (q (w 0x1af24a9c08d0299 0xa641b849558a52 0x25661d485ac92af 0xb9a4adc6ad0d25) (w 0x232c3df495d8cf6 0x2586319895f882a 0x1f3a4b1c38907e5 0x1f24378496580d2)))) (q (q (q (w 0x25a6003873f12cf 0x16a42d682550c41 0xd241a8823692d7 0x1c4b3877e92db) (w 0x17c435d4967882a 0x25c616382e492df 0x167a4b9c7c90efd 0x185c2d449758ce2)) (q (w 0x25e616382fe92ef 0x38237dc6fd0df5 0x19dc2ce46fd85b2 0x8da4bec4c712f7) (w 0xbd4179836104a2 0x82a4bfc2d5061e 0xb6c11b49818342 0x261634f86b89307))) (q (q (w 0x1a4a4c3c6770995 0x6842d049898d52 0x263633d84c69317 0x263e42f839110ad) (w 0x264642785f310a5 0x1aea4c9c4750ae5 0x9fc1b849958bf6 0x83a4ccc66d132f)) (q (w 0x19cc264499b852a 0x1bcc3788006933b 0x9c4135837e933f 0xba433d84c89343) (w 0x9c413583829347 0x269e230866c934b 0xfda4adc4bf12b5 0xe4441e49a980d6)))))) (q (q (q (q (q (w 0xcdc35e49ab906e 0x26be3a287c6935b 0x1bba4d8c0f70261 0x18cc00387bf0f9a) (w 0xe4442349b38ac2 0x10a435c49b5909e 0x2014035880c936f 0x260e4c1830a9373)) (q (w 0xb5417849bb83ea 0xb6c1928692937b 0x26fe0fa82371376 0xfe24e0c1eb046d) (w 0x271603589c388ea 0x271e1cd839310d9 0x15ca4b4c969045d 0x19d417349c988ee))) (q (q (w 0x26b64d683371397 0xbfa39fc73f045d 0x19cc35c49cd8cf2 0x19c42ce49cf8992) (w 0x274e0b8813693a3 0x8da3bfc77f0829 0x19cc35e49d5868a 0xe441f949d7898e)) (q (w 0x276e4a082e893b3 0x1f6a4eec25105e5 0x1f4a4efc47508f6 0x228a4f0c06b00ce) (w 0x16aa378c6f30de2 0x5dc40546f38c32 0x278e29884c69147 0x1bae37686eb000d)))) (q (q (q (w 0x4d2376c35d06f9 0xb6c19549e581fa 0x27a60c487de93cf 0x16b24f5c2c70605) (w 0x19ec27549ed876a 0x27c62f986b893df 0x27ce03581a10419 0x27d625e82dd0d25)) (q (w 0x12924fbc2951031 0x27e606280bd086a 0x27ee04681830299 0x13c24fec0d502cd) (w 0xc9c34949ff8972 0xcec35d43278652 0x232c3cf43298bf6 0x9cc05648cb882a))) (q (q (w 0x280e048814e9403 0xd524eac34b13a9 0x11542bf4a0584a2 0x282625c84dc940f) (w 0x167a505c17106d5 0x283e1748a0d8cf2 0x16ea508c06b041d 0x2752509c4eb0cee)) (q (w 0x28561c28381054e 0x1b3c345824905e1 0x11e41fc4a17849e 0x286e05180c49433) (w 0x13ca50ec4bf09d9 0x287e34c81230982 0x28861c888d50995 0x288e03580650fb5))))) (q (q (q (q (w 0x16f2512c3890b5d 0x1f343b24a278b16 0xbc2514c7890ecb 0x28ae11982d7038e) (w 0x28b6025804d0619 0x240a517c4590c81 0x16fa518c62f0c62 0x163c2e54a338cee)) (q (w 0xc2c13881fc946b 0x53251bc6911272 0x7417a4a398082 0x16ea51dc0e9029e) (w 0x12442c34a3d8ce2 0xbbc2d74a3f8a9a 0xe1c15a88c29483 0x122c2c24a438702))) (q (q (w 0x291e2f986ba948b 0x522524c3bd0ba5 0x2812525c14d0036 0x281617a82f3063a) (w 0x1a4526c47907f5 0x230c1358384949f 0x230a528c34b13aa 0x294e1c083870566)) (q (w 0x230c15380a304f9 0x294c1a589d514a2 0xd6c15a823694a3 0x29561c0838706ae) (w 0x16fa52bc1f50611 0x13aa52cc58b0786 0x14a445a4a339466 0x29761de85be94b7)))) (q (q (q (w 0x1b7c368854b01e5 0x29861ab823694bf 0xbe2531c4f913fd 0x1b3a532c01b003a) (w 0x189443d4a678c16 0xf0c2754a6990fa 0x247e136891e94d7 0x247a536c0430b9d)) (q (w 0xe1c17982f905ae 0x29c61de83f894df 0x286a539c0ed09b9 0x1a3c1784a7586f6) (w 0x29e634782f494ef 0x1a53dc4b914e5 0x1a542e746fb8df6 0xfea53ec58f0baa))) (q (q (w 0xaa44ea4a7f80d2 0x2a0e0fc830c9503 0xe1c1c2835b13a9 0x2a1e05080c4950b) (w 0xbd2544c23506a9 0x9d41844a8b8386 0xc3c138830c951b 0x1aac11b827185aa)) (q (w 0x11e44804a8f8cfe 0x2a4634b830e9203 0xbd2549c3dd0815 0x189432849dd93ba) (w 0xa5414987e6952b 0xc1c139816c952f 0x9ac1834a9986c6 0x2a762c585be9537))))))) (q (q (q (q (q (q (w 0x2a7e2f8869d0d9d 0x25fa550c69d0da5 0x95436a497f84e2 0x2a961d481c69547) (w 0x2a9e3ee829710f9 0x2aa624e85db0815 0x2aae02080450179 0x2ab60c688c30709)) (q (w 0x1702557c0490611 0x136a558c3c30c4a 0xd1c11b4ab38a96 0x163c2e44ab5869e) (w 0xd6c54d8384956f 0x2ae600f84dc9537 0x218a55dc35d060d 0x2aa255ec7d9052e))) (q (q (w 0x25cc3b34aa987ba 0x2afe1cf8973882a 0x2a165428a8114a9 0x2b061a582b5070d) (w 0x1b34561c6870b5d 0xd345378380958b 0x21cc1c8889694df 0x8c12981c6958f)) (q (w 0x28060228a009593 0x29ea27ac4ff09e9 0x4944894a7b89fa 0x250e03e89429227) (w 0x26ea50bc351142d 0x62452949bb8d2e 0x28de3418a3694a7 0x26fa528c18914a1)))) (q (q (q (w 0x1bdc00349bf8d2e 0x1bbe37780068def 0x8ba003c6f5000d 0x1cf411746f58e76) (w 0x8be3a0822e8e77 0xb4a39ec75305a5 0x1d5c16947418eaa 0x1d4e3bd841485a7)) (q (w 0x10523aac77d0829 0x1e0c20a47578f02 0x10563c284148ef7 0x12da3bec791096d) (w 0x1e4c25b47818f1e 0x12de3c684b68f07 0x16323c2c7af0b19 0x1eb42c6478d8f66))) (q (q (w 0x1e463d8858c8f1f 0x1cba2c6c7ab0b19 0x1f2c3b7472f8f96 0x1e4e3e587bc8edf) (w 0x1d4a37ac7cb0de9 0x1f2c25b47538f96 0x16363e5858c896f 0x1eda383c7cd0e0d)) (q (w 0x1f3437747ab8f9a 0x1cee3e6873a8ddf 0x1e3a3aac7cd0ea9 0x1f24380478f8f9a) (w 0x1ca63e487288e03 0x1d9a399c7c90e65 0x1f243b947678f92 0x1cf63e4873c8ee7))))) (q (q (q (q (w 0x1da23c2c7c90f09 0x1f0c3a647698f86 0x1dd63e187748e9b 0x8ba003c7c3000d) (w 0x1f0c3ab422f8f86 0x1c0e3d387028eaf 0x1daa391c7a70e45 0x1e9c3bb476b8f4e)) (q (w 0x1e2e3d3878a8eef 0x1e923cdc7a70f35 0x1e9c37b47a58f4e 0x1dee3d3877a8def) (w 0x1cb23bec7a70ef9 0x1d8438d472d8ec2 0x1ce63b087388e37 0x1d7a382c7610e09))) (q (q (w 0x1d84392475f8ec2 0x1d463b087508e4b 0xc1a169c76105a5 0x106445547619376) (w 0x1eb633c82e88f4f 0x168a3d7c1a1141d 0x1ec55447b18342 0x1ede1d5800e8f67)) (q (w 0x152c26d84e1097a 0x1f0e19b881a8f7b 0x1f2616582c912d1 0x1f2e17582e7033e) (w 0x12742f083a90819 0x277400e81c68f9b 0xeb420648ab85ea 0x173a4ddc5e1093a)))) (q (q (q (w 0x2b2e0f78a0f8d2e 0x2b3630f82590da1 0x2b3e0dc82d905e9 0x2b4607280eb001d) (w 0x8fc569c4291205 0x20fa56ac59f0b42 0x20fa56bc8370786 0xdba56cc8410c4a)) (q (w 0x6dc17a4adb8532 0x2b3656686cc95bb 0xb9256fc48b0af9 0xacc5304ae18342) (w 0x29861c38381054e 0xa9c571c35b0709 0xc32530ca61156a 0x2aae34c812b1556))) (q (q (w 0x174c572c6230db1 0x264a573c6870d3a 0x9dc05e4ae982ee 0x9c1784aeb84da) (w 0x28ae51582d715db 0xe0450b826d046e 0x1ae2577ca6f070e 0x259a578c59f0ce2)) (q (w 0xfea579c4b1095e 0x26e41c88af588ea 0x15ca57bc80f101a 0x95430f4af988e2) (w 0x1b44178843d15f7 0x2bf633f86850d9e 0x246a57fc94105cd 0x246e36a86d1049e)))))) (q (q (q (q (q (w 0x25a2580c9cb0d79 0x1942581c1d103ae 0xd345774b058c46 0x9c12a81c695df) (w 0x1b4434582f105e6 0x72c1054b078daa 0xb544de83090332 0x1bd43ac83409613)) (q (w 0xb5c51582f28683 0xacc15382369457 0x84402880c69617 0x2c3610081991592) (w 0x2b52587c0f9133d 0x16f2588c679059a 0x2c4e2c5862503aa 0x2c562e983d90bdd))) (q (q (w 0x2c5e23384710829 0x158458cc5f50829 0x2c6e2ad8b170caa 0x17c02a80f90df6) (w 0x54258ec1370262 0x1a2c3694b1f8196 0x2c8e2fa864e9643 0xc12592c68909e5)) (q (w 0x1d12593c133040e 0x192c58b86d90d4e 0x1c440854b298ab6 0x23e432a4b2b800e) (w 0x2c542e548f98ae6 0x72c101859f0b12 0xb344b44b158402 0x25a610682ff0346)))) (q (q (q (w 0x191431186491629 0x193c54f86d8962b 0x2c5634a8b14953f 0x2cb643c81d510f6) (w 0x19e44b482090b3d 0xc1417f80fd01f2 0xa1443c8649165a 0xa541b84969851e)) (q (w 0x2cbe57984c8965b 0x1542b8846708e2 0x2c7440a4b3180be 0x2cce5158b0a963b) (w 0x2caa59ac1890fc5 0x1a645844b37806e 0x68c2fa89669613 0x1dec3dc86089673))) (q (q (w 0x2cf621484cc9677 0x3e459c8b3b0a62 0x83c12181d30266 0x132259cc6b10422) (w 0xc0433d8b3f8ada 0x194c3158b39025e 0x2ce62ad856f0caa 0x14ac5a0c4af0991)) (q (w 0xd0c353831b02a2 0x1c3ae87430e32 0x4cc07c82fd0dee 0x6740d181d3039a) (w 0x1ac41708211041e 0x17c02a8b2e8e33 0x2d0e07c8130965f 0x2d1602f80550df5))))) (q (q (q (q (w 0x10525a3cb43026e 0x2c5c2b985310ac2 0x2d2e2ad8b471693 0x1bec16680f90601) (w 0x6740e981cd0e8a 0x2d36108820f0346 0x3e45a7c2cf0601 0x2d445a28b4c96a3)) (q (w 0x2ce659c8b4a968b 0x5442b6898d0635 0x7941a186a7000a 0x1c6c39c875f0e8a) (w 0x156c2fa859b082a 0xd74584498d8486 0x83a5a6c84f1613 0x2cbc4c6c211131a))) (q (q (w 0x18b45a685f50ada 0x195432986250c56 0xd9435882e10ade 0xb540948928965f) (w 0x15ac26449298d32 0x119c2388b5395e6 0x2d5e2ca867c96ab 0x2d3432a86530dae)) (q (w 0x3345aa80cf0996 0x17c02a86fb0262 0x2cbc2ad8b49026e 0xc6a597c80f1672) (w 0x1cfa1a1c34302a2 0x5c44d84b49839a 0x2d660b886ec969b 0x2d54186867f11f1)))) (q (q (q (w 0x72c5ac813101ee 0x82c124805f00aa 0x66401381c70422 0x212c16a89bd05e6) (w 0x203c1008b2f1672 0x2cbe29584c691f3 0x4dc02f805516a5 0x24d25a9c47108ce)) (q (w 0x2d562b986550a52 0xc025acc5990cf9 0x14a42644b5b8cf6 0x2bcc2654b5d8da6) (w 0x17d42cd862b16bf 0x15459886550ca6 0x2cc6105820f0026 0x263439c805503c9))) (q (q (w 0x189431685f5082a 0x15bc54f86550ac2 0x217c59c8b310ab6 0x263635882e102ee) (w 0x1ba44c68b5316a9 0x23e440786450ad2 0x263635586d091f3 0x3a54fc53115f1)) (q (w 0x4840074af98142 0x31259cc1271663 0x2c6a57cc0e715f2 0x202258dc815168a) (w 0x20444518b1b1612 0x13c4093800e9637 0x2d4e34282d9168b 0x2c325aac249038d)))))))) (q (q (q (q (q (q (q (w 0x202451589bd1616 0xe725b0c2010fa2 0x2d8e2ce859f0346 0x2c74230847b16c1) (w 0x1e5429f4b619636 0x114429fc5150ea6 0x15cc32a86530856 0x1f5a5b2c4c30d62)) (q (w 0x11ec5b081891612 0x23e458d8b1d16ca 0x2c261b7880a91f3 0x2c2258ec02b0771) (w 0x23e640888f91636 0x238258dc3d70809 0x166c32a4b618a9e 0x11d41fd821116cb))) (q (q (w 0xdc44054b6780d6 0x23e41a688a3065a 0x2da633a82fe91f3 0xc1418082031621) (w 0x2c462b084f701ee 0x2c445b5c3d9102d 0x2db62ad8b13050a 0x2c4c5b68695102d)) (q (w 0x2dc60e986fa96df 0x12ac59f4b73860a 0xe441fd4b3f96de 0x2cfc57b4b6f80d6) (w 0x74c1814af78402 0x2bde57b8814967f 0x193a543c077150d 0x24a44044b758be2)))) (q (q (q (w 0x2bdc5bcc8a316ef 0xe5c1cd8af295ef 0x2dee07e84c9099a 0x203c47c8af71021) (w 0x9fc376880895ef 0x2dfe14a880b16fb 0x2e060c489290fad 0xa544054b83852e)) (q (w 0x23e45a58b7f1706 0x212a5bfcaf7101e 0x216c5a5827f0dda 0x216c3ef8189052a) (w 0x23e414a829716fe 0x202a57bcaf7101e 0xa5457b8b7f869a 0x27144064af791f2))) (q (q (w 0x156c5888b6d077a 0x2c4c40b8695050a 0x2c3e07e8b0e96db 0x12e43768b6d1011) (w 0x5c445188151022 0x2db657b88f904fe 0x215a5c1c06b0269 0x13c41de84fb138a)) (q (w 0xa5409484b909ee 0x1ac09b4b858d32 0x2dae5b5880c970f 0x14541428b131622) (w 0x3bc4844b898ae6 0x13ec26d84ed01ce 0x12e45c38b8910da 0x168a5c4c5730a52))))) (q (q (q (q (w 0xe245c5c1370412 0x224c43784fb09b2 0x1b4c2f8864f0c4a 0x2e2425c867f0d2a) (w 0x2ca45c385730a52 0x23925c4c28f050a 0x3bc098800f01ee 0x2df25c6c4db01ce)) (q (w 0x2e144224b7d9712 0x13c25c7c295170b 0x2e4e25c8b919362 0x2df65be8b89171d) (w 0x20425cac6250c9d 0x2db457b88f916fa 0xa5c5c08b8e96fb 0x4ac0074b899712))) (q (q (w 0x2e244f4885a972f 0xa5414b8b6d16fa 0x21824f4caf711f2 0xa545898b930d2a) (w 0x2e3c5c3885709f6 0xd3442f885b1146 0x23e414a8af713d2 0x27a609388e491f3)) (q (w 0x264457bc5331309 0x2dea589c84910aa 0x2c9e593856d0ac2 0x1a7c35c86490db1) (w 0x2c9e59388970a66 0x1b8c13f8171070d 0xe1a5b6c5690c8a 0x193a5bdc27f1702)))) (q (q (q (w 0x21e42f98b2912d2 0x2db45bd8b4b10fe 0x1b8c1478285052e 0xe124b4c5690c8a) (w 0xa5c5c0827f06ba 0x291e34f8a4696db 0x2c4a5bdc87f10f2 0x2d2a589c64516da)) (q (w 0xcb45bd8b13164e 0x15a432286e312d2 0x21642f98af692d3 0xa544b4886510be) (w 0x2c4e3ac833c92d3 0x1ae418c8b278dea 0x1d1458b4b4b8d7e 0x1ae42b986a10632))) (q (q (w 0x14cc5784b6d8d7e 0x80c17f4af18be6 0x25a647c896896f7 0x1a8418c87531625) (w 0x1afc35c846708e2 0x2bc42f9819d0caa 0x206c40a8af18a66 0x1d0a589c36505c2)) (q (w 0x2c4a5bec1cd059a 0x2d8a589c96911f2 0x25ce33886a112e6 0x11c44b9856b0d71) (w 0x17cc5b3865508ce 0x2c4c43f887912e7 0x217a589c96911f2 0x2bc25b3c17715e2)))))) (q (q (q (q (q (w 0x206c5b3881506de 0x5dc1b74af185c2 0x2c4c578885916cf 0x2d2a4b4c8f912d2) (w 0xa1414785f30ada 0x2bc640d82e1052a 0x2c4e14a8b771709 0x205a5c2c4fb09b5)) (q (w 0xb342c582ff162a 0x1dec3b1874316c6 0x130c32784510ea6 0x17cc5b6852d0a6a) (w 0x2ca258ac285051e 0x2c4c58a828f050a 0x205440d8af1170e 0x248a578c96911f2))) (q (q (w 0xb3433e4923824e 0x2c5635186bc9627 0x2052594c6f70e55 0x130c578881b12e6) (w 0x23e640888f912d2 0x25a631481d10b79 0x2b924b9c2630db1 0x2b96367866b0d3a)) (q (w 0x1b741a68af18942 0x5d440c88a30fa2 0x1d4a5b6c5f104fe 0x112430387b51682) (w 0x206a5c4c573084a 0x2db611f8b8916da 0x2e3e36c86230cd5 0xe0c461899d0c26)))) (q (q (q (w 0x1f4436e834d0942 0x5c40ba88191146 0x10545a38b769727 0x1e225a3c4490ab6) (w 0x2e6e23f8b998eaa 0x156c5cd82931015 0x2e4c2b98449168e 0x25f41cb83ed04fe)) (q (w 0x2d1e40d88f916da 0xa7c30387ab0e91 0x2dba5b6c23f084a 0x181a5c9c80d0ade) (w 0x10945cec7530f6a 0x8fc5c44b9f847e 0x2e861c8880c9713 0x2d1c5c98b8912fa))) (q (q (w 0x1b745784b4791f2 0xd340ba88190fa2 0x184c461838295e3 0xd3457888190dba) (w 0x206c578c8a302e2 0x15bc5388b109713 0x1b3c33f869d12e6 0xe0c461855b0c26)) (q (w 0x26e440c84b90dba 0xd345bc880f101a 0x228c0b8827f0402 0x2c4611f8b9c94e3) (w 0x2e4e1308b6912e5 0xa7c5d1c6f50e8d 0x2e24538881a974b 0x29c65a3827f11f2))))) (q (q (q (q (w 0xe0c461861315c9 0x2dea5c4c8530dba 0x2dee2ce85a30cf2 0x2ea65cd8ba78842) (w 0x2e245b6cb9316da 0x2eae1b2846104fe 0x24a45d58b6d1701 0x13b25b6c34d06ca)) (q (w 0x181a5d5c69507b2 0xf4c20e4bad847e 0x2ec616682fe975f 0x4da5d9c2d505e5) (w 0x13ec2784bb580ca 0x82409b4bb78972 0x10842128b8a9773 0x156c5da83ed1736))) (q (q (w 0x81c1814b8b8892 0x17c09b4bbb826a 0x3e407e86ef177b 0x2eb45b186791776) (w 0x11fc3c487650f56 0x15cc47c8b8a8ecb 0x2e045c44b6394e2 0x2e1c5cd4b81869a)) (q (w 0x2db25c4c55b0892 0x156c2248b8908d6 0x2e1c3b24b6d976a 0x2db65b685728ecb) (w 0x21bc35483df0839 0x13dc2c4858b0d26 0x108434c82d50b3a 0x2e7c25c8129083e)))) (q (q (q (w 0x2e1c4338b9b108e 0x2e2e2ad844911f2 0x2e1c5cd8b9f174d 0x156c22488f91716) (w 0xa4c23b88569717 0x23e45b18b6d1716 0x2d8e5388573168e 0x156c2248bb51751)) (q (w 0x11dc2358b8896db 0x2e7c494885516da 0x1b625b6c4490ab6 0x2e1c4394b898c66) (w 0x1a640948bb71717 0x10843b24b9b90aa 0x21941498b9b16f6 0x11242ad8b9f16da))) (q (q (w 0x19e42df476590fe 0x4ac091800e96db 0x15cc5b1876496f7 0x1d9647c8b4714e2) (w 0x17fc14f87510829 0x158435c8973047a 0x29c634f88b50ab6 0x240a5a3c17702ea)) (q (w 0x8f44b98a710662 0x156c2b98449116a 0x2ed434f86b90bfe 0x8f435f4a7191f2) (w 0x17fc1cb897c96c7 0x2e7e1988b149737 0x1ae25d3c2fd0cf9 0x2ea62ff842113a2))))))) (q (q (q (q (q (q (w 0x29c2514ca2908fd 0x1d963b288f9168e 0x289a538c0390b7d 0x167a5a3c26304c2) (w 0xe5c5794bbb8b16 0x16ea5dfc4c9099a 0x2f0e2268bc188a2 0x2eca5e2c34d1035)) (q (w 0xdc5384bc7869a 0x2f26210839c94e3 0xbda5e5c58b0b39 0x26f25e6c86512da) (w 0x10ac2d14bcf869a 0x25cc5c44bd1884e 0x167c3bd86710f8a 0x2ee45e88b111776))) (q (q (w 0x2f4e2b085150ada 0x2f5634c81290621 0x1d925c2c4b91709 0x230a5e9c8f917a6) (w 0x1a2c3684bd78c26 0xd345edc2f717b3 0x1d543df8b8897bb 0x2f442cf8bbb0ce2)) (q (w 0x2e26215859c8f7f 0x29c25efc3d90b91 0x12e426f4be18b16 0x2f96196836a97c7) (w 0x1aea5f3c06b07f1 0xa7a5f4c601047a 0x15843a98747176a 0x25cc29685350ada)))) (q (q (q (w 0xdaa5f5c69f17d2 0x15845dc87bf0d6e 0x25cc2968beb02ee 0x165c33e47bf8d3e) (w 0x2fae015800e9773 0xfea5bbcb771015 0x25d45f44bed88ee 0x1efc5e949758c02)) (q (w 0x1d9640a88f90eca 0x27923dfc0e7001d 0x8fc5b14bd380aa 0x2fa62b0890296c7) (w 0x2fbe0d1805f0421 0x2fc625c84fb11b9 0xc3a5f9c76506dd 0x3bc0074bf58d32))) (q (q (w 0x2dde5f98b7697ef 0x203c27d84b91719 0x2e3609b806b101a 0x15843bf4bf38a52) (w 0x2fee0fc831097f3 0x2d0c5e9899f17f1 0x14c42958b77177a 0x2be426d4b4397e6)) (q (w 0x128415f84b91176 0x20343e8880f09f6 0x1efc26d4af99032 0x13ec04180770972) (w 0x2be440687d1101e 0x2be62b68b428f7f 0x1d525a1c9e9001d 0x6642d14b778ab6))))) (q (q (q (q (w 0x2fe634884f097e7 0x25f25fec055177d 0x4da5ffc421084a 0x15cc2248bbd17fa) (w 0x30061de84ee97fb 0x2e345fecaf917f9 0x1efe3df880a971b 0x1ae42cd856f07f5)) (q (w 0x300e03582110d3e 0x73407c89b30db1 0x1b4434e8b7903aa 0x206436e8133006e) (w 0x300c1078bc51036 0x5d43df806b17de 0x2e34451817102ee 0x1efe47c876515f2))) (q (q (w 0x132433d830116f1 0x166c26649b3825e 0x83c0e68b4b180b 0x2de45a5c211033a) (w 0x301e0bb82e11366 0x302602a8561177d 0x206c604871916f1 0x1efc0bb8bef180e)) (q (w 0x1c6657c8765171a 0x28a23dfc7651611 0x1e22514cbc90842 0x194584c47f16ee) (w 0x4dc2b98ba90892 0x2c262248b0896ef 0x168c33c820505fd 0x28a458484250b3a)))) (q (q (q (w 0x28a65f7844900ca 0x214c3eb82bf1701 0x1942308a2910aa 0x1a9c36c4a299252) (w 0x2ddc51481369613 0x23e43df8b870ae6 0x1efe5fe8af90eca 0x2d4c17b4a299146)) (q (w 0x1dc2024b538972 0x39c26b800f07b6 0x128445d8b0d16a6 0x20343e88b3309f6) (w 0x2c3625c82010dc6 0x1f4425082bf171d 0x17c45868819101a 0x2c36358869f0d72))) (q (q (w 0x20343e882bf15e1 0x2c34578c81b1032 0x2c360ba81710ad2 0x2cce19688b51789) (w 0x2de440789b31695 0x2c34578817705c2 0x117a4d9cb3302ea 0x294247863507be)) (q (w 0xbf434e834288bf 0x1b3c3ac87170e7e 0x184c375899f0266 0xe0c4618b510ab6) (w 0xb8415f881b0dba 0x5d43e8817702e2 0x20240e981cd1032 0x300c0cc819d137a)))))) (q (q (q (q (q (w 0x26cc0358211041e 0x1efc5148bef1666 0x1d9447c8af90e32 0x109444f4343902a) (w 0x1ee430247178842 0x1d9621287198ef6 0x1af23dfc7c70c65 0xcc41b548f98d42)) (q (w 0xa0414587429367 0x18dc0fa85ca9453 0xd0e1a1881095e3 0x131a57cc35b06fd) (w 0xd8411b4b0d895e 0x2d2e35586d29667 0x8325a9c39507ed 0x6241c14b7783aa))) (q (q (w 0x12e45d54b79857e 0x5840604b8189f6 0x3dc6004161818e 0x2f261ec840a971b) (w 0x136c26e84370771 0x300e00580e717fb 0x1b3a603c41b0aa9 0x184c3674c098d56)) (q (w 0x303611b896d1817 0x1dea607c38907ed 0x1dfa608c5610ab6 0x2cba609c5610ab6) (w 0x9e44ea4b2f895e 0x6245298a51142a 0x11ce2398572942b 0xaa411b4a518a62)))) (q (q (q (w 0xef427b4c15856a 0x173a60cc0f7182f 0x2fda60dc4f70d1a 0x28543ee4c1d824e) (w 0x3086210859c983f 0xdc2611c4b91175 0xf642774c258672 0x24741dd8408984f)) (q (w 0x2fde0738bf69853 0x173c2e4827503f5 0x102c00f84029857 0xeee1dd8402985b) (w 0xbca617c0e709b9 0x7541054aed95da 0x13bc07b83049863 0xe9c24a84049867))) (q (q (w 0x4ac27740838106 0x130400743a787b6 0x295e1b18a56892b 0xbda61ac0a10179) (w 0x115c3204c3789ae 0x2fb60338bec9873 0x30ee231844d07e5 0x19f261ec3c11781)) (q (w 0xa9411b4c3f8a36 0x10e41dc4c418562 0x311601d83cc9887 0x311e1cf876b0f71) (w 0x1441104c498c0a 0x31360ed82fe9897 0x2c3c627c1dd0605 0x31463a1873f0dee))))) (q (q (q (q (w 0x314e22584470b75 0x6aa62ac3bd07e5 0xe6c2664c578486 0x316e19b86ba98b3) (w 0x152462ec5430839 0x155c20c855298bf 0x1bd43da86048aa7 0x1c38881068aaf)) (q (w 0x31862428584800f 0x5a40b382770159 0x8421f809c84ef 0x10fe05f80c5049a) (w 0x53a631c07b001d 0x29ba632c08701d2 0x1b6c3664a6f8dbe 0x31a62a584e098cf))) (q (q (w 0x25a635c60b0d99 0x31b60a680f5001a 0xd1c55a8c1515c5 0xe442664a5594aa) (w 0x2a0e34b8a8298df 0xfda4aac32d12a9 0x45c2784c718722 0x29b263ac50118e7)) (q (w 0x1040a54a6d8082 0x17c42ce4c77861a 0x31ee08e84f098f3 0x53a52ac6dd14a9) (w 0x11ec2b94c7d80fe 0x3206089814c98ff 0x3a641c0730306 0xfc0a74c85821a)))) (q (q (q (w 0xeac5524c878292 0x322653c85ac954b 0x322e3758763073d 0x7f2646c9dd038d) (w 0x1b4a647c2730d2e 0x17c454a4c918c32 0x2b6056816c9927 0x22d2159c2b306f9)) (q (w 0x6fc2d54c95865a 0x14cc45a4c978c1e 0x326e25584f69933 0x2a3264ec58f0b55) (w 0x4940074a8d84f2 0x12e42794c9f823e 0x2a9655284e09943 0xc1a651c04903f9))) (q (q (w 0x1240074ca58396 0x329e185830901a6 0x1bea654c2431739 0x1362655c0fb01fe) (w 0x2c2c1be4cad8972 0x8c05e4caf8312 0x14141d484d89963 0x2a962828aa49967)) (q (w 0xbd265ac0671499 0x152c36a4cb7954a 0x32ee24e866e9973 0x298250cc0671431) (w 0x25ec2654a61832a 0x32fe24e8584997b 0x14545a04cc189fe 0x330e08084ea9683))))))))) (q (q (q (q (q (q (q (q (w 0x19f2662c58f0d25 0xa426d4cc78d3e 0xb645f54cc989b2 0x4c2665c2f905e6) (w 0x332c26f4ccd82ee 0x3346163867c999f 0x5b2669c1870b01 0x141c4644cd584f6)) (q (w 0x127427f857c99af 0x1b6c251858299b3 0x33761ea85c899b7 0x15fa66fc3191625) (w 0x1a545ef4ce188c2 0x3396245841c99c7 0x712673c69509e5 0x6140a44ce984aa))) (q (q (w 0x33b60c2814e99d7 0x2372677c0910295 0x169c26f48dd8d2a 0x33ce1d484dc99e3) (w 0x18441ddcc2d0775 0x33d665d849d09fe 0x51267bc48d0b09 0x137267cc1830116)) (q (w 0xdba67dc4db086e 0x15242704cfd8526 0x13b402584f099ff 0x49c1f084ee9a03) (w 0x341619b88a09a07 0x16aa683c12709ed 0x18441dc4d098c16 0x19c09a4d0b8c16)))) (q (q (q (w 0x343e03c82249a1b 0x344625c84fb16c1 0x13da689c1cb0609 0x230c1be43e187c2) (w 0x345e1ee84089a2b 0x340268cc6890da1 0x238a68dc67f0d12 0xea42704d1d8c4a)) (q (w 0x382690c0ed1a3f 0x44407182d90982 0x30263058c089a47 0x23924ddc0871375) (w 0x96c31048e58236 0x349e25e8cf29a4b 0x242a694c58f0b59 0xf642e84d2b8dbe))) (q (q (w 0x64c2c24d2d8d2a 0x265619c89949a5f 0x34c614c84790ca5 0x194a699c2590c41) (w 0x130446e4d35852a 0x34e604888aa9a6f 0x121c2f083a90805 0x6642d84d3b87a6)) (q (w 0x34fe31c86669a7b 0x51a6a0c11b09dd 0xfa42764d43822e 0x351667d85550836) (w 0x243a690c5091a41 0x32b2487c0ed09fa 0x12fc2784cad8752 0x35260bc8ada9a8f))))) (q (q (q (q (w 0x16a26a5c68d0b51 0x33a634685ad19d2 0x88a6a6c49d0819 0x3946934d4f83de) (w 0x354e03d814c9aa3 0x46463b4d558232 0x355e2f8865498ef 0x11842c14d598da6)) (q (w 0x357636d88fc9ab7 0x13626afc6990621 0x7bc1864d618a96 0x359607682f49ac7) (w 0x359e00f80290295 0x1b4a4ffc69913fd 0xb5417a4d698a52 0x6e407182f49ad7))) (q (q (w 0x35be048814c9adb 0x34e40a54d718a16 0x35ce12981c49a73 0x35aa6bac1530655) (w 0x3a40074d778372 0xf9424a4d7981c6 0x125634a84ef09e2 0xbc26bdc26f0c81)) (q (w 0x23ba6bec1b905ae 0xa9411248ef8542 0x1a5c1844d7f83d6 0x116402183ea9b03) (w 0x10526c1c403081a 0x2fc26c2c42b0a2a 0xac0e24bf18d2a 0x16fc13381de9b0f)))) (q (q (q (w 0x163c5654d898b76 0x363629989d69b17 0x1bf625e80e70df9 0x24ea4fec0d313f9) (w 0x8da6c7c545097e 0xd8c1b0896d1922 0x364e19181589b23 0x365624284910839)) (q (w 0x1a343448a410da5 0x96418e82369483 0xc1a6cbc6d10d9a 0x366e5008d99822a) (w 0x3676013801b0439 0x59a3e4c7c905cd 0xcec35e4d9f9b26 0x6cc15782209b43))) (q (q (w 0x14042774da38102 0x17646c54da5823a 0x23862a488e09b17 0x1ca40828b3f0359) (w 0x369e3a1873f0dee 0x414181803b09d5 0x36ae0778adc9b53 0x295a611c4fb1845)) (q (w 0xd8c1834a578d2e 0x22ea6d7c1e71b5b 0x7d451a4db18a12 0x36ce34882f4946b) (w 0x36d62a6861f0d9d 0x33ca6dbc1850701 0x1b4a6dcc4b909f6 0x2f7a6ddc5f1065a)))))) (q (q (q (q (q (w 0x10a41f94bdf8b1e 0x36fe21c83b69b7b 0x1aea6e0c5331165 0x61468a4dc38c0a) (w 0x37161a28d7c9a2b 0x371e2e5845907cd 0x4646e4c0790289 0x371e6e38aca9b97)) (q (w 0x37360f883dd0b9d 0xc226e7c4330b51 0x142c47a4dd185b6 0x24d6196893491eb) (w 0x512501c50b1405 0x2442864dd3822a 0x3826eac149028a 0x3464559415382a6))) (q (q (w 0x161a68cc5070a96 0x28d26ebc49d0a0a 0x44469b4a358d2e 0x376601583b69a6f) (w 0x376e30884970cdd 0x2aca6eec50311b9 0x34926efc4b909f2 0x13fc4f44d258882)) (q (w 0x32b627d8cac9bc3 0x34da6a8c5091aa1 0x14143e64d378a06 0x1ece28587b28f9b) (w 0x35fa4ddc50b1375 0x13ec69d4d7f8bba 0x1e9e2a387a69a77 0x2e6a3dec5050f79)))) (q (q (q (w 0x34c60e4b9b8a6e 0x378e28188e4983b 0x2b9a530c6df14c1 0x8ec4ba4ae78cfe) (w 0x301e20b8c0692eb 0x33d265bc9dd196d 0x1a042e84cf58db6 0xb646b645cd8b9a)) (q (w 0x300e25e8c028ba3 0x2ea25ffc42317fd 0x14dc38b4ba98846 0x35b60d088de8e2f) (w 0x10526f2c1b1179d 0x262a6f3c52b0a62 0x1a246784de98b16 0x2f6e36886d517b6))) (q (q (w 0x259651189650fe9 0xba26f5cb470415 0x1541064ded8352 0xadc3374def83ae) (w 0x37c60ea8302856f 0x1b526f9c5910d25 0x188c4d34df58872 0x37de24f8586934f)) (q (w 0x13aa6fcc4371bb1 0xf0c6fdc4b501f6 0x37fe18a82fe9bfb 0x273613189cd0b79) (w 0x16ea700c079001d 0x38162c58e038786 0x30e2703c1010265 0xd4436a4e0984de))))) (q (q (q (q (w 0x153420e4e0b8c26 0x14142be4e0d8a8a 0x19dc2644e0f893a 0x3400480f49c23) (w 0x38562fa859c9c27 0xc0a70bc677071a 0x131a70cc103059e 0x6ba70dc537136e)) (q (w 0x3a463e4e1d8476 0x444071814898fb 0x3b46468d649c3f 0x388652c8880991b) (w 0x3b448784fd1a89 0x72c0f5888d1c42 0x21ac4ea88ef043a 0xb5c34280851116))) (q (q (w 0x3b40db82f9069a 0x35166d586911b62 0x38862838193029d 0x388e076808519d9) (w 0x205a712c8ef0709 0x389e406881114b2 0x1774713855f1105 0x87411381cb0dc6)) (q (w 0xd340db8e2506f6 0xd2c6d588c305ae 0x34921bdc1b705f2 0x27b42d7802d0bc6) (w 0x6141bd4d25876a 0x388c27e8d251a8a 0x29e4348834d1b62 0x2140db8dab05f2)))) (q (q (q (w 0x137a1bdc0ed0012 0xdec45c4d258aaa 0x3c03c893c9a8b 0x35141bd80ed0ba2) (w 0x8740f489d49b63 0x3c03c814506f2 0xdec07682f505b2 0x3514076893c9c47)) (q (w 0x34961dc8d249c4f 0x19a2714c34d0dc5 0x10c466ace2919aa 0x3352714c385087a) (w 0x38a426f8439085e 0x55446183851a4a 0x1e400784bd0dfa 0x23bc71381430436))) (q (q (w 0x35146d88e2313aa 0x3b41a5834d068a 0x34520a1c50906f6 0x50c17c81b10542) (w 0x44c0a24cd581da 0xb5c66a82369a4b 0x50c17c81b105e6 0x7a410e414381da)) (q (w 0xdec687800e99ab 0xde410b814e9a1f 0x343c0488c0286f3 0x50c1bc81b9044a) (w 0x335411b437981da 0xb64007807911de 0xbe417a834b068a 0x33b266ac37b01da))))))) (q (q (q (q (q (q (w 0x33540a180ed042a 0x3c0c28c86842b 0xdec07682f305b2 0x86c676437b8286) (w 0x335410a837b06f2 0x21c20a1c0ed0286 0x2bca10ac47b08ee 0x17e426484cd0726)) (q (w 0x99c32943798d6e 0x13e46b0437b84c2 0x194c11f8b3a99ab 0x146c3c04ced8c9e) (w 0xbfc01b81089a1f 0x2b3c6014d458602 0x1342774acf81ce 0x10c2774db18092))) (q (q (w 0x48424a4e23807e 0x17dc4814e278016 0x38a62d0859f0852 0x287634a83d91439) (w 0xf3a715c8ad0db1 0xe642654e2d8ef2 0x158c2b289029c5f 0x38ce16482e69c63)) (q (w 0x126624c848d0839 0x38d656686190d99 0x38de315862f1131 0x38e637b873703c1) (w 0x172a5efc5d717bd 0x38ee2c781ef0bb2 0xc3471ec1e7046d 0x38fe33f868b0d56)))) (q (q (q (w 0x1c4720c6eb0dfd 0x2ca659481ac9c87 0x391639f873303bd 0x16f2723c4750ca5) (w 0x754724c3030cf2 0x39360ed89789c97 0x130434c812309e1 0x37d621b8df49c9f)) (q (w 0x87a728c1a105d1 0x1732729c225003a 0x148c0ac4e559382 0x388c0a340df81be) (w 0x47418545238236 0x27fa72bc6910d06 0x1e5429c49ff823a 0xfa42774e598ea6))) (q (q (w 0x93c1c14e5b892a 0x7042d84e5d84b2 0x398613389789cbf 0x398e31584490c9d) (w 0xd4a732c3910995 0xb92733c231046a 0x15643bf4e69834e 0x98c3194e6b8aba)) (q (w 0x39be0748a8a9cdb 0x358a738c38b12cd 0x14242704d638d2e 0x39d61d580eb1ce7) (w 0xc02524c1cb1491 0x174a73bc2c70202 0x14cc2644e798396 0x39f602183e69cf7))))) (q (q (q (q (w 0x332c73fc69114e5 0x332e0768c8705e6 0xf3a740c06b1c0d 0x341a741c77f0ee6) (w 0x75452c4d0787ca 0x3a1e08e830c9d0b 0xbfa744c5b705fd 0x7541074e8b83aa)) (q (w 0x3a2e1638e8a9d1b 0x15ca63fc17518fd 0x30042e04e8f82ea 0x3a4e2fd89029d23) (w 0x328e1848ca30615 0x388274ac065041d 0x3a660438e9781d6 0x280a74dc3331141))) (q (q (w 0xef42e64e9d81da 0x38b637d8e2c9d3f 0x330a750c029076d 0x404181c3030cf6) (w 0x16ac6c385a89d47 0x3a9625a867c9b0f 0x83a753c7850cf9 0x12451c4ea980d2)) (q (w 0x3aae08e814c9473 0x3ab601480d5001d 0x13aa646c2d51919 0x2d6c6614007800e) (w 0x12e466a4eaf8202 0x152c25c8cc899ab 0x3ace49c84f09d63 0xc22734c3351cd1)))) (q (q (q (w 0x13a41824eb585aa 0x904123859e9d6f 0x3aee08b81449d73 0x3af619783350e89) (w 0x2342054ebf9bce 0xb241658b02811b 0x7545b682fe9607 0xcc419c890296db)) (q (w 0x236281808c9d83 0x23b2761c3911bd1 0x842476c2cf0dde 0x39040374ec5833e) (w 0xf2c0828a329c83 0x3b1e394873e9467 0x3b26350852f0d71 0x13ba765c11d060d))) (q (q (w 0x1a141784ecd822e 0x3b4603582109d9f 0x3ade0ea8eb716d9 0x1aea769c04d07d1) (w 0x1bdc39b4ed58d3e 0x3b662968a309daf 0x240a76dc19905d5 0x125276ec5f70bea)) (q (w 0x3b7e0c381171496 0xfa2770c4ab0991 0x2c3c39f4ee3808e 0x3b9e01381c49dcb) (w 0x1e0a774c53318dd 0x315c2ce4eeb8df6 0xb241724c578b42 0x3bbe3b983d09ddb)))))) (q (q (q (q (q (w 0xe82778cbb11749 0x2bfa779c6fb0eda 0x13e42bf4ef58722 0xe442978b0c9def) (w 0x3bee1658b2a9df3 0x4ca5cccb990901 0xe6c2d04efd81f6 0xf2c54e41a38346)) (q (w 0x109c2b94eff83ae 0x15ca780c46b07f6 0x3c0e235838d1712 0x1d22782cb0f0261) (w 0xa7403080570dde 0x3c2627f857e9e0f 0x602785c64711c5 0x38ca786c4150e4a))) (q (q (w 0x1ac0994f0f8666 0x3c4e167867c9e23 0x11f278ac5370d71 0x1ac1fd4f1780ca) (w 0x3c6e24f857e9e33 0x3c7639f81d3133d 0xda278fc42b0ae5 0x145435c4f21852a)) (q (w 0xccc35d46a18d42 0x18b439f4f238d46 0x3c9e14883689e4b 0x8fc3274f298672) (w 0x1e6429e4f2b8ca6 0x3cbe2b28f2d8eae 0x3cb2798c38d07e5 0x14c42b94f33884e)))) (q (q (q (w 0xd401983029e6b 0x2d4437d43038202 0x1cec3984f37882a 0x3cee21186549e73) (w 0x193a79ec5f91cb1 0x3cfe2fc86b90846 0x7827a0c12914c5 0x1a647a04f399e72)) (q (w 0x28f651e88a89e83 0x12b470d4f438c4a 0x3d1e23c837a9e8b 0x298a7a4c6a71151) (w 0x19c42de4f4b8d2a 0x1bd43ac833e9e9b 0x11ce29a84729e9f 0xb92519c1dd1465))) (q (q (w 0xb1c1b489790406 0x33be2818cee9ea3 0x6841c887ad1315 0x3d4e12386549317) (w 0x33f246ac39111a9 0x11c0b34cfd82f2 0x3d5e0e589789eab 0x3d6602a80ff0265)) (q (w 0xf3c01a803b041d 0x10543b88cab09d6 0x11243294f5b8eaa 0x18b47184f5d88a2) (w 0x1e5429e88e30662 0x109c5a08f5d0ea6 0xda425684c90996 0x5cc56d4f5f852a))))) (q (q (q (q (w 0x14f47948f5e9ec3 0xa547ae87530f2a 0x13245a084cb084e 0x3a0c2754f5f895a) (w 0x3d9600c82109ec7 0x3d7e40c8f5f1009 0x32ac37d83cb09d5 0x1d0418a83689ecf)) (q (w 0xe5c5c484c68e83 0x3da62b184149713 0x2eec1018a270c5e 0x2eb67b387bb175a) (w 0x14f428cc5190cf9 0x3d9c37b879d0e82 0x2d042268f2c8e83 0xb843a080fb09d6))) (q (q (w 0x132c1cd84c9084e 0x1d0677f858b095a 0x3d9c20a83c91781 0x18045dd4bc1895a) (w 0x3d9e0e882051206 0x289c105819d1461 0x1a7c33e82d11ece 0x3bf4275844d0b16)) (q (w 0x12b42978bc101f6 0x132421387410b16 0x1d0625684cb0736 0x2eea7b3c17300e1) (w 0x8245a0844d1622 0x2eb407d8efd09d6 0x132c1cd84c9084e 0xb4433e4bad895a)))) (q (q (q (w 0x11345dd8ad50d66 0x3ec77e84eb0412 0x162c5d6852f1782 0x132c1cd84c9084e) (w 0x205a5d6c281095a 0x2eb440b47418e82 0x14f23a0c741052a 0x13ac6558b410f3a)) (q (w 0x12b426484cb084e 0x101c24e850e975b 0x104c29e450f8812 0x2d042268f5a9ed7) (w 0x13242658427175a 0x15947ad4f6d895a 0x13242138f6d0a5e 0x12b4265839b0722))) (q (q (w 0x104c1e74f5b8b66 0x32ac3bc879d0a7a 0x143c028813301fe 0x2eb409684e3077a) (w 0x132421383890986 0x12b4265839b0722 0x1aea209c5db0b66 0x794351820d0b36)) (q (w 0x1bbc37b87310e86 0x4cc09b80ff06ce 0xa04145839b1dfa 0x1bdc4d987429edb) (w 0xef427580fb025e 0x3db402880550a1e 0x138c26185db0826 0x132c1cd8389025a)))))))) (q (q (q (q (q (q (q (w 0xa0414585b3095a 0x104e3a08f5b1ebe 0x104c2568ba10995 0x13242138e6a8827) (w 0x4c407f80fb133e 0x12b4265839b02ee 0x1d0622687528a1f 0x104e402850f0825)) (q (w 0x1aea287c52f11f1 0x38644b34ba18c02 0xe6c1818e8303aa 0x381c5a084270722) (w 0x330c22684c90996 0x104e2098805095a 0x792735c6df160d 0x3d6e106821104c2))) (q (q (w 0x2f1c5e7802701e5 0x11342b68f0c81e7 0x3bf4275813100ca 0x13245a08bc101f6) (w 0x162c5c481a30826 0x1d043ca4413895a 0x109c5a0853d175a 0x1d0625684c90996)) (q (w 0x15740988cab1bcd 0x2e2625684c90ada 0x1bec5d6c0550265 0x141e74bc19956) (w 0x32ac5e0877109d6 0xe6c2b284150eaa 0x132c5a084270722 0x8325e0c4ad0992)))) (q (q (q (w 0x104c5e04efd8076 0xd347354413900a 0xe6c1818f369783 0x132c7038b41084e) (w 0x12b4661844d0992 0x330e3ca853c8607 0x1ed4735c6a31b85 0x3cde29787531206)) (q (w 0x7927afc6a30d75 0x38740d7820f0452 0xd343764f6d9eb6 0x3dc655d88549edf) (w 0x322c5f384490829 0x3dce27480fb1956 0x19f2797c6b11e5d 0x3cdc6614f758b6e))) (q (q (w 0xa2c2b28cc38ea6 0x15b44058367052a 0x64108820d04c2 0x109c7b98bbd002a) (w 0x104c2658b411eb2 0x238a7bbc4ad0992 0x240c66183151eea 0x60414b828d0d3e)) (q (w 0x105439c87251eb6 0x834130856d095a 0x3cbc7b885650422 0xd9410681cb0ada) (w 0x5400c8bbd1eee 0x104c07b81011ee6 0x132c2138f591682 0x2afa797c4ad0992))))) (q (q (q (q (w 0x4cc226806b00be 0x2d042138f2f09d6 0x104c25684c90996 0x39ae1988e6a8827) (w 0x38b2797c1c3001d 0xc140e984150716 0x13ac22685631d6e 0x38741074f75895a)) (q (w 0x104c4024e1d841a 0x541f78abe8827 0x3dde2758133089a 0x2e242b68015026d) (w 0x2e2625684cb0992 0x132c2138b411eed 0xc127bcc4ad0992 0x3df67158f7b8b72))) (q (q (w 0x68435bc6b705d5 0x3dda7bfc8070f5e 0x13227b9cf591ee6 0x104c3a084ad1efe) (w 0x109c5a08f729eff 0x3dce25684c90996 0x3dca7c0c2851eb9 0x3d1420a4f739efe)) (q (w 0x3dfe2b185650d3e 0x3d6a209c413100d 0x1cec22887310b76 0x83410882611206) (w 0x19e4164823d1f07 0x84420982e905d6 0x4cc213801909d2 0x13242658b411c0e)))) (q (q (q (w 0x12b47b9800100be 0x69c17544139712 0x104c4024b89866a 0x246c4d283109ee7) (w 0x1b7c36883830cfe 0x4c401a8f66934b 0x1c1465584eb0266 0x162c66387409ecf)) (q (w 0xd437d83cf0596 0x32ac3b984eb0266 0x109c2b284150efe 0xe441cd8b410992) (w 0x2e823a0c4ad0996 0x1b6c47a4ba18672 0x2eec1018a2691eb 0x132c79984c89f0b))) (q (q (w 0x100a7c4c4ad1f0f 0x19ba7c5c5db093a 0x330a7c6c60b0bc2 0x330e29789030662) (w 0x1cea7afc3311ebd 0x1cc43d5c7ab1cd6 0xa5466183c91eb6 0x84410682610516)) (q (w 0x39ae21380150032 0x3e3e1c983bf12cd 0x3e461a686df070d 0x3e4e1e481d11205) (w 0x3d927cac3190cf9 0x7e42e74f65802a 0xd5c1ad82369f2f 0x3d6a7cdc30b1f33)))))) (q (q (q (q (q (w 0x113c3274f9d8e62 0xa0c39f4f9f888e 0x66c19a82ea9f43 0x3e9611f82109f47) (w 0x1d84599c3631665 0x3ea631b85d29f4f 0x26927d5c5450839 0xd741c049a597b2)) (q (w 0x84405c8e4097b3 0x91611e82450173 0x13a7d6c6190b5d 0x2f1c3f84faf8142) (w 0x1ccc7ad4fb18fde 0x3ece106873f1f26 0x122c7dac4970839 0x1da41df839e9f6f))) (q (q (w 0x14f43ca87990ea6 0x1dec3c84769884e 0xefe1df83c30f33 0x2afc3b183c90b19) (w 0x1ad433e83bf073e 0x5223b4c4270ed2 0xa1439f4fb98a16 0x10ac3044fbb851e)) (q (w 0x14dc297877e9f7b 0xa361468fa09f7f 0x3e8630585e10b61 0xa341308e410419) (w 0x3bb2146c99f0e7e 0x103c7b54e418666 0x2de05b829e9ddb 0x322a5a4cb490415)))) (q (q (q (w 0x3dae26484cb084e 0x2da7e0c19f11bd 0x1cfa05bc0b9040e 0x2e616682fd04d2) (w 0x20d27e1c6750d71 0x3b6c5624bcd979a 0x3f1630588fd065a 0x3f1e1c583c51f1d)) (q (w 0x83277ec0351df9 0x3bf427580370062 0x1b6c36e885c9dfb 0x3f2e21486549f93) (w 0x3cee796842b1e75 0x35ce2d780231ae5 0x3cee7ae85151e75 0x3f2e58b8fcb0829))) (q (q (w 0x3e227e6c33506d1 0x3e262af85630aca 0x1bea7e7c6191641 0xba41cd8d850596) (w 0x68426484cb0f5e 0xb2c22680069fa3 0x132c1748fd10736 0x68477e81a1095a)) (q (w 0x322c7c780069fa3 0x1702003c4ad0596 0x240c3c281d11462 0x8141fc4c8b8efe) (w 0x1db43c6839f0b82 0x19f42b28c8a9f1f 0x66c19986b50ed2 0x14cc00382e905ce))))) (q (q (q (q (w 0x132c5a084c90a6e 0xa0c2404007895a 0x73c1fc820f050a 0x240c1e280590f12) (w 0x370a0e7cabf0eaa 0x1dac3b387b91f76 0xdc1fc820f073e 0x113422484eb0062)) (q (w 0x19d416482e3039e 0x1e42141cefd0336 0xfe42e0839f0ed6 0x11242288031006e) (w 0x1da40e7867d09d6 0xa0c17383330d6a 0x14cc0038efd0336 0x132c5a084c90a6e))) (q (q (w 0x3ecc7c14007895a 0x19e4164833b04c2 0xba4175820d0422 0x1c000819f002a) (w 0x13242658b410a6e 0xa5479b4007895a 0x73e1b485370502 0x3f447c48f73000d)) (q (w 0x3e3a003cf73095a 0x40c22484510df6 0x1da433e84eb1916 0x14dc0cd83330d6a) (w 0x237c5a082e70a66 0x36a47e084c90996 0x1702141c4ad058e 0xa0c7c446b583aa)))) (q (q (q (w 0x1e0038d6d000e 0x13ac53583ef1ed9 0xa0e1cf86fb019a 0x213442e8bcf1075) (w 0x1b6c42047699122 0x1dac39547b99076 0xfe470e839f1b87 0x11242758031006e)) (q (w 0x13aa79bc001089a 0xf1402c8e1d006e 0x3cdc3bd8abf0e56 0x1146474f378002) (w 0x3db634385a8991f 0x3dce08a81871f71 0x3e0e42686db10a5 0x2d3a7c7c5d50b51))) (q (q (w 0xbf42754b4f8206 0xe4c00a820d079e 0x2d3c33e86fb0032 0x3ece2b284ad0f22) (w 0x1bec00c80150419 0x18640e24e199c32 0x3f4614a86549f73 0x2dce5a78b731ee9)) (q (w 0x5227bac58f1f1d 0x1a8c5894f8f990a 0x6140c687fa9627 0x2a163708a849fa7) (w 0x3dc5354fd59032 0x3296652820c9faf 0x38643b981d51f65 0xc2c647816c9c33))))))) (q (q (q (q (q (q (w 0xb5408a835d060e 0x4941834c8f9012 0x80464787ea9f67 0x3862647c8071fa6) (w 0x3dfc7df877b1e6e 0x15942b18007095a 0x386629b869f0402 0x12b445984cb191e)) (q (w 0x157c40580070826 0x1c32647cf890402 0xdc2083c1070f56 0xa5408347ab82fa) (w 0x84427582810516 0xc00c80151cd6 0x14dc2658f371b82 0x1c6478b410992))) (q (q (w 0x41e25682010826 0x322e19883391915 0xdc4108806902f9 0x73c35d828b0486) (w 0xa0c33e83bf1916 0x1cb439c87250ece 0x1a7c7bf877f157e 0x1c79b81070aca)) (q (w 0x37045a084cb0826 0x323c25684c90a6e 0x386426541078402 0x3e2408384ad0992) (w 0x73e75c833c820f 0x238a141cf931bd5 0x25cc1058c8b84ce 0xa0c3a14c8f8d3e)))) (q (q (q (w 0x1acc300867d05a2 0x2d5a141c58b0b3e 0x166c14146b38d66 0x3340e784eb0d76) (w 0x2d5e2c5867d05a2 0x82c14b8e6d11c5 0x323c7ad81e500de 0x13ac066867d0b32)) (q (w 0x1a7c0028b571d06 0xb4a037c77b0f8a 0x166c33e86bb062a 0x1bc37d8efd0b32) (w 0x3dfc39c87050ebe 0xe6c1c885650d3e 0x22cc28a85370996 0x8042098007095a))) (q (q (w 0xa0c741406f820e 0x1aea141c0050ef6 0x13ac06686b31d82 0xa0e34f8c8f0506) (w 0xb440668a311ec5 0x6742cc867d0db2 0x1a7c25683910506 0x14540838b9b0aca)) (q (w 0x22cc25684cb000a 0xcc439e428380de 0x16642cd867d0d76 0x132c1cd899f1dfa) (w 0x159434f877f0506 0x1c25688b30a2a 0x80403781071736 0x2e2141cb4f00df))))) (q (q (q (q (w 0x18043598b13051a 0x37fa05cc99f0b2a 0xcf404d822d016e 0x1c2432786bb048a) (w 0x19c44cf875b0e96 0x13ac0bf80b90b3e 0x1134224845308a2 0x3bf44cf87211f7e)) (q (w 0x14cc0378b9b095a 0xa0c1008413000e 0x41c1c8839b1166 0xbfc33a86ba8137) (w 0x1d6c39f81cf039a 0xa0c1008007133e 0x2c4c2cd819d0736 0x1bc083809b0b32))) (q (q (w 0x74c1824007895a 0x132c0378007020a 0xa345a44007895a 0x16543008b130137) (w 0x267c04d40b7933e 0x166c77e80b68137 0xcc419c809a816f 0x3bf42cf86710d76)) (q (w 0x11440e682688137 0x3efc39f8a2908a6 0x2dca05cc99f0dee 0x166458980b9020a) (w 0xe4405b809b033a 0x1bc20984ad0736 0xa0c1008007020e 0x1e25684cb1166)))) (q (q (q (w 0x21544488f7310e5 0xe5c265406f9006 0x22ac6e9409b9e5a 0x12b404d40b785aa) (w 0x14542af8007020e 0x1f42003c5651166 0x201204dc80b0312 0xb1c6d440b9800e)) (q (w 0xaec5608aac820f 0x178c644417f8dc2 0x63440941cf8372 0xa0e042800e848b) (w 0x246c6e286ab1b69 0x23cc1508a1711de 0x23ba146c34d1f22 0xb461c3838106ae))) (q (q (w 0xd1c55a88ef15c5 0x367c0b642d185a2 0xb92054c1130152 0x176469442d38cea) (w 0xcbc19a8742867b 0x114e08f800e8827 0x1f42169c2d30d79 0x182c2d8459582e6)) (q (w 0x61c50146b38bc6 0x28fc7d54709901a 0x1d6e630873d8b02 0x1f42479c1871025) (w 0x2b6c3e84ae38306 0x3a56dc1710322 0xc0c7bc4b498022 0x2d5e21384ca8607)))))) (q (q (q (q (q (w 0x52a5b9c1b90679 0xc0a644c0910a16 0x28c05e43038202 0x244608c8910991f) (w 0x20c44328913001d 0x36a60c9880a9a53 0x26f26dac50b1e35 0x162c6c44dc18372)) (q (w 0x37ae12886d49ba7 0x386641d8d771115 0x3a735c96d0da1 0x22c04287e30ba2) (w 0x73c4da408b80f2 0x19b20e7c38910a6 0x21ca741c49d0bce 0x18a43294d719ae2))) (q (q (w 0x3bf616a8d629d83 0x3cde3f98fb11005 0x205c1ae81ef1b01 0x3dce6558f7e9ec7) (w 0xb5440c8d1d1ec5 0x9144098809150a 0x1faa7b1c55f0172 0x201c4058f630606)) (q (w 0x16ac196896e9ec7 0x3e260c6884c92df 0x22fc5e38fab914e 0xa327d8c1711fa6) (w 0x1fec401828d8dbe 0x21345e388909f7f 0x3e6c08f8d289fb3 0x6dc537885505aa)))) (q (q (q (w 0x29be17c88eb0362 0x3dc408f8add1a51 0x275442a81e705aa 0xc0c7ec8a6f069a) (w 0x29be0038fb11f7e 0x230c55d832b1c79 0x179c6c18e8295bb 0x38fc56e4e3d8576)) (q (w 0x379407980d301aa 0x3eac1a684c305aa 0x2b760b88fd3117e 0x3c47780d511cd) (w 0xb547b7834d036e 0x22443b4891306ba 0xa3442a4769909a 0x22cc13f8f3a91cf))) (q (q (w 0xa34542889d0dda 0x36740698d289c7f 0x275447781e71ee2 0x239c1468e3f068a) (w 0x29bc56e80070ed2 0xc0c05c855f1ec6 0x3d8c5378add1f7e 0x3eca3b4c0b90abe)) (q (w 0x1da440548e783da 0xc0c16888328ed3 0x1fbc42186df031a 0x2e43b4883b106a) (w 0x8723b4cf630abe 0x634168484380a2 0x4547cd4a6f8dbe 0xb5417c88eb0362))))) (q (q (q (q (w 0x20542f98fd495bb 0x2b7419686bb1026 0x1a7c2af81851aee 0x85c45c893c95bb) (w 0xbe40db81b11a2a 0x34743c88b12927b 0x20642f985fb1c62 0x1aec12f881302fe)) (q (w 0x12b449e832d13aa 0x1a7c7a2877b030a 0x2b7440485650ac6 0xa3440d493d8abe) (w 0xefe1df867c95bb 0x1bec08182cf09d6 0x202447b83930722 0x44c48984cb11a6))) (q (q (w 0x3c7bf802f00f2 0x22cc07180e90a6e 0x157c256869f127a 0x23bc11349138ac6) (w 0x24f60dc8dc50bca 0x2b72694c55f1025 0x2e46948913030a 0x1e469247698ed2)) (q (w 0x201c3b4880a9227 0xe1c15688c28ed3 0x23bc5564add9b6e 0x1b7c56e834f068e) (w 0x367600886fa9a4b 0x3cea6dbc50b1aa9 0xe6431984c70522 0x1bbc39d87c71efe)))) (q (q (q (w 0x78439887390eaa 0x16e413382cd0076 0x13ac7158301060a 0x15942b1855f095a) (w 0x39c21ccc007169e 0x38bc3774e3f8726 0x12b41cd8f669c5f 0x3dfc2b18f77000e)) (q (w 0x39c634f8f45095a 0x3a0e47384531249 0x21427b1c23b06e1 0x16b42c4858f1b12) (w 0x211c42781b90bca 0x132c1c48e3f0736 0x12b47bf8f730e72 0x13a42b28563000e))) (q (q (w 0x20527b3c0ff01f6 0x29e44b74f6f9aee 0x18c4661496f85f2 0xfbc0994cc39a3a) (w 0x12b426584eb1ce2 0x39c61cd881487df 0x17942c48d8910dd 0x1aec2f885b10b5e)) (q (w 0x39c40dc8dc1065a 0x32ac71f82d51ac6 0x13a407d80ff1ece 0x1a7c3f583ef01ee) (w 0x1cdc20a8389000e 0x158c45984270ef6 0x3cb425684cb0aca 0x158c45984270abe)))))))))) (q (q (q (q (q (w 0xfbe25684cb0aca 0x16ec2df86d7174d 0x16b42c4858f0ffe 0x1fd43fe85e50372) (w 0x41437d8e3f0736 0xe641818b4f09d2 0xe24213841507de 0x1da425688b30996)) (q (w 0xc0e2b285630172 0x211a1f7c62d0db1 0x3bf25d3c84d1406 0x17644b74e71822a) (w 0x3dbc4da88510372 0x12b41f6839114d6 0x2234501886e92df 0x512501c8f31ce2))) (q (q (w 0x1bec06481150506 0x3dbc1cd8a030796 0x13ac4b78ba71b96 0x73a141c8f3095a) (w 0xfe47b7808b08f2 0x51438480510722 0x3dc2748dd51912 0x3dfc26588f30506)) (q (w 0x12b427184c30d3e 0x22e18180b90abe 0x73e4268187174d 0x61c54c896d1765) (w 0x4546bb8e19158e 0x2142141c39107da 0x2142ec81451fae 0x174453c800f0b5a)))) (q (q (q (w 0x26d40c389130372 0x12b41f68283109a 0x2ccc6cc42838712 0x2ecc4ee896d03ce) (w 0xa0c03781cf05aa 0x157c256808b0996 0x1be05c8303025a 0x1b6411c83911985)) (q (w 0x3bf4599880d102e 0x3c08a89111b6e 0x1a7c47988131012 0x22cc25684cb084e) (w 0x8741258b328117 0x370403c891103da 0x73e44b800f0372 0x24444de81b11665))) (q (q (w 0x38c007828392da 0x19c4454470981d2 0x3a438481ce92df 0x73e08a8daf01c6) (w 0x1c260f885d90445 0x21441e1896f1b11 0x1e435988530e12 0x215400781b9005e)) (q (w 0xfb41c881cf136a 0xe2407480e3000e 0x35c20e7c4ad0996 0xa0a359c891030e) (w 0x1acc007891106c6 0x142c6404283822a 0x211c00781870122 0x22c0e78283109a))))) (q (q (q (q (w 0x132c213877b0e6e 0x1bc07180e91166 0x158c2af8769095a 0x1be18180b90aca) (w 0x2d3c2568e3f0995 0x23dc6b7408b820a 0x22c0e7c8f3101a 0xc0c037839901ee)) (q (w 0x1da42af85630aca 0x108c1fd406f8172 0x1a7c29783be8117 0x1bc40340b9895a) (w 0x362c5178e3a80df 0x16242e942838d2e 0xe660c28a548607 0xda21dfc1871a49))) (q (q (w 0x1ace35d86d90c92 0xda2384c69f066e 0x160a3b4c6d91cda 0x6b247bc6db0916) (w 0xcdc17586bb0486 0xb146b188169223 0x252a3c8c7910cfa 0x252e405835d0dc2)) (q (w 0x72c0f78ab1102d 0x252c40c880b1576 0x1bc003869f1222 0xe441c98187022a) (w 0x1b8436d88649223 0x157c4888f2c9297 0x158c21384150e5a 0x73a488c9150aca)))) (q (q (q (w 0x73e2af8911022a 0x22ca488c97306d1 0x73e2af8813039e 0x157c2b285631e65) (w 0x3f1c16580b89407 0x73c40440b98722 0x13ac7b987ea839f 0x3d142b183930172)) (q (w 0x1ba05cc4ad0d3e 0x2a663f5855f0e82 0x47c54c8b49073d 0x3d143a98763024a) (w 0x2e42b185650d3e 0x18b43284a9980de 0x19e46c487909563 0x400c84e905d2))) (q (w 0x1fac3a0839f1ef2 0x1dec256855f1532 0x3d143a987630e72 0x1a7c7bf85630aca) (w 0x1bc48a81cf0172 0x2e625684c9000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,5839167529),(55,5839167540),(65,7969916788280344584325),(69,418877101442629640),(70,70125630574459423940616337),(77,10805051408),(84,8043712749231429271687),(86,62266690256615718287179910),(91,68915524041608742923608212),(92,6752269508040037408822),(111,14161494171),(121,76472380379407893694447762),(131,391858251249393671),(161,8265100717857529208985),(169,7748474781954932375699),(176,7674638251220450508936),(178,7010483406423381401742),(191,8892344059559182409888),(209,454917444138770437),(266,1080973868241920017),(279,220455974060076),(290,12953329760),(306,30239925592079),(312,1107986125795221654),(315,7600779218981177393286),(321,8855477612800871088297),(326,9335065917328211648672),(345,7121298999746791473297),(347,77380144848956864553394321),(360,9445872482560169549984),(361,563000534983155748),(385,9076870067983295496291),(387,104465886920854),(391,1107989974220185750),(403,1108009767241474203),(404,563017031214342189),(414,1040457421158686884),(416,4575067281746565644332),(417,8412530502476195242009),(444,309519165997522238921828179974),(445,62127776063527),(460,1139543209829392537),(467,972895730502393991),(477,574473094970082798742581878982),(479,1139534413736255641),(496,9076766473647597731975),(503,8188207151),(521,1819489987679658030),(522,224306412503116),(543,66800826099900788803485832),(553,100615448477828),(559,1085494518219399313),(569,563003284902903825),(586,1040450275608019076),(588,123709689569425),(603,14351972260597132320786),(631,118761685827734),(634,1013428127551529110),(647,68725584339004),(652,441403896880578610),(657,7969961801733610045575),(671,558497486722416716),(681,138553499295956),(683,33853944789819433645621292),(710,213861857525859),(714,79169199546393),(742,1071984270166769830),(744,1031423831812808851),(848,8389492827),(857,563017031214440508),(858,495452588557656105),(859,563009883046584356),(885,213856219611140),(886,869298094457880736),(887,216055242866692),(888,1787951593732325385),(889,9335097462319832473764),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,959366236768223379),(896,3252489),(897,3318025),(898,3350793),(899,3219725),(900,68727060570165),(903,3252503),(905,1153060608666992819),(906,3350807),(907,68725181653069),(908,33853944789827131569438764),(909,3350811),(913,3318049),(914,3350817),(916,3252517),(918,3350821),(919,3186983),(921,3252519),(922,3285287),(924,3350823),(925,216057927548972),(926,77380587521266241454547104),(927,217707194990636),(929,222105241501740),(930,224854020571180),(934,3285297),(936,3350833),(937,213861052039244),(938,216060075294796),(939,220458121805900),(941,9445872500154570449056),(943,3350845),(944,1040435979809554582),(946,33853944789827131770781740),(947,3252549),(948,110621214004751793209745468),(949,3318085),(951,3187015),(953,3252551),(954,3285319),(955,3318087),(957,222657145061452),(958,14942268070955837972498),(959,217709342736460),(960,14757800630218742456338),(961,15052948535398095282194),(962,218259904036963),(965,3318097),(966,224307217989731),(967,216060880781411),(969,3187055),(972,3763586205431351590988),(973,3318109),(978,3318111),(979,77380587593325485431103688),(981,87046201079882417162092560),(982,6644211748),(983,59380406329385),(984,486444289657053225),(985,8892371098750474723463),(987,959377234770149510),(988,9482765963555997745204),(990,9335065928324669931654),(991,15053047628335000698926),(993,138542827675701),(996,2213848004917117108228),(997,2213848004917117394950),(998,8892362091552025682056),(1057,792726454291169289),(1103,563009333223923780),(1104,4026982453),(1105,105559626096665),(1106,1071984270166614182),(1107,47832447057945),(1108,8188207207),(1109,8412530547011919970441),(1110,8254840854),(1111,77380587570808037050065044),(1112,3691421718),(1113,6174728277),(1114,8389361724),(1115,84122774159492),(1116,10268893316),(1117,7969952822025367494789),(1118,119859049816219),(1119,1134995625105686592),(1120,1013428673683046536),(1121,12953575596),(1122,972883632652992648),(1123,60480052568134),(1124,8117540287063797440665),(1125,192970331111500),(1126,8302007694811517321352),(1127,977365238222061640),(1128,977365238222078024),(1129,7969682573058013659200),(1130,454910297179234340),(1131,8707894651363880632489),(1132,74357498236005668642955430),(1133,968378385771675798),(1134,8523368657784919367830),(1135,3691421732),(1136,8302007727800893153481),(1137,1024110),(1138,972895730502148231),(1139,104465886945415),(1140,84122639433780),(1141,135802303979668),(1142,25993934493259411985842180),(1143,106115355779241),(1144,30240126607365),(1145,10805780576),(1146,76473450434699699231654041),(1147,9335137992517053178016),(1148,68725651497020),(1149,7379386762146062336052),(1150,9445872508951536042172),(1151,8855126288044705611828),(1152,508963387641036817),(1153,3320765255823988736044),(1154,117110606307475),(1155,9445818439365111021737),(1156,968384434159108228),(1157,9445872513898734166197),(1158,12214247460),(1159,990910129817165977),(1160,67074571862063),(1161,761196308224704647),(1162,5839167556),(1163,1107989974219931795),(1164,55529901023268),(1165,9445872497403912134830),(1166,8560262140434176327816),(1167,105015844151461),(1168,9445872508950931939516),(1169,9076770979996205916295),(1170,855784546259771542),(1171,9297843613625530097688),(1172,118210453495989),(1173,1107991623487373459),(1174,6641553030194527731764),(1175,7822144650911939199040),(1176,8892375584755768656008),(1177,56631627382820),(1178,1153060607592603709),(1179,77380587593335931865440464),(1180,116010759012502),(1181,1139531666702352538),(1182,8449514115399096279176),(1183,9445872500154570506445),(1184,5704810547),(1185,1040442026653720711),(1186,62129319985222),(1187,62129320009798),(1188,8560158544446727987336),(1189,1157557610485874752),(1190,968374537145335958),(1191,100615582834820),(1192,1040445326731427912),(1193,7969898751338826875025),(1194,121508719468666),(1195,508942496047562769),(1196,8560320698775009566884),(1197,9076816018191838306482),(1198,5570527285),(1199,201766424133708),(1200,33854018585810625662386222),(1201,108307264643142),(1202,900803498021822473),(1203,3320765255821304053764),(1204,508963389318750249),(1205,76171182117838041390874820),(1206,139100905971886),(1207,7584145507),(1208,32989040255012),(1209,8187682863),(1210,68726255132717),(1211,9335097462319832735940),(1212,3691421734),(1213,59380406575172),(1214,486444291267928132),(1215,1107986125795016852),(1216,454892702644117542),(1217,9076653868811292082326),(1218,8389492828),(1219,6644473924),(1220,9335160511064878760114),(1221,454910296507981865),(1222,1153060607593251003),(1223,8412616123095850721344),(1224,8855464076159572877366),(1225,508960090381426720),(1226,563017031214440493),(1227,97311141625888),(1228,633898146676441610708996030496),(1229,508942494772543496),(1230,8255144021),(1231,218254266122244),(1232,1153027620096827559),(1233,50583239565348),(1234,42540427871886547525338012640223690902),(1235,9445818460804647608401),(1236,328801260268757017),(1237,8412616116498780954676),(1238,68725651284021),(1239,201764276387884),(1240,10133700633),(1241,68723839295520),(1242,8412616117598292582454),(1243,563017029805252677),(1244,109962437271561),(1245,8892362091551219982469),(1246,103366375415972),(1247,69823804956922690162450582),(1248,1040433780048076967),(1249,508960089106333704),(1250,4169401049959085973529),(1251,1026930671908069381),(1252,436899746289025041),(1253,8254881845),(1254,463901001477644326),(1255,68726725247061),(1256,67627213692996),(1257,10804731912),(1258,106115557138606),(1259,563000536661000252),(1260,454910296977907782),(1261,46733808017444),(1262,99517749108884),(1263,900799097895395409),(1264,756683907134595081),(1265,436895898602676292),(1266,247715573369208839),(1267,9224227824150620070042),(1268,118761685852295),(1269,30240126844950),(1270,8560320698775009263749),(1271,47833453846550),(1272,563017031214735452),(1273,3726571094801937383449),(1274,9224480046622218576019),(1275,131945757810729),(1276,4868332964281059952614886513688712),(1277,972888030699503761),(1278,87970930647182),(1279,972895731307700377),(1280,113260906021007),(1281,68175962759237),(1282,9298023809293577765012),(1283,8302025743848468701344),(1284,972895731307806868),(1285,10805059644),(1286,59380406312996),(1287,8560329705973257527462),(1288,328789163828887577),(1289,495452589698629654),(1290,140750441848977),(1291,1153060604975915181),(1292,508946894765105169),(1293,7674638264415596716168),(1294,1040451924943102153),(1295,972895730301067411),(1296,55531042054180),(1297,900799093062967305),(1298,1062975421308764229),(1299,60480052568102),(1300,1819489987478298665),(1301,1026924081684324520),(1302,1107994922022486151),(1303,131957435981998),(1304,4095641104608263618604),(1305,56630687752199),(1306,8781695141208258961583),(1307,8486452634044358377606),(1308,972869339471618183),(1309,7969808689242353901701),(1310,62129789788230),(1311,77380587521266241387438240),(1312,626468994951359375908892221589),(1313,1153054008711544992),(1314,9445818456959042052256),(1315,68727060865084),(1316,9076870067985173766183),(1317,972865490711134341),(1318,508946894630821896),(1319,508946894631018513),(1320,436895898266763281),(1321,140750441906321),(1322,1139543209829392544),(1323,127005875388591),(1324,463926292795432998),(1325,14832083004),(1326,109408319979558),(1327,5132068667752713950691749931401348),(1328,1139534413736370321),(1329,1108009217821417622),(1330,103366240837765),(1331,9445872513900143747260),(1332,1080990368634101844),(1333,463918595878494230),(1334,9076843046387410083975),(1335,1139534413736370345),(1336,56631425687559),(1337,7969952822025031950489),(1338,636364051456599911014700556424),(1339,124807187701924),(1340,124806717800596),(1341,968391031027835033),(1342,8892371100950437871782),(1343,360328106927792145),(1344,1085473625753428145),(1345,1040432131183132807),(1346,8892344059559316725920),(1347,7674750854956036792455),(1348,1135012671898640556),(1349,1031423832416747653),(1350,1108016912255041711),(1351,9335183005420965167254),(1352,1040435979809628310),(1353,70126220906302428157116551),(1354,62129655570480),(1355,1080943079768596521),(1357,9445602261084432236694),(1358,56631627399206),(1359,508960089911697440),(1360,1139540462862303355),(1361,9445872497403912102053),(1362,557139516457718221803860828308),(1363,8855391997672062066729),(1364,72846304040972138493051015),(1365,532369531816794499237045960839),(1366,1153045212618424492),(1367,9076653868811560345735),(1368,62129655119919),(1369,9335065929974743187604),(1370,139101174472878),(1371,9076870068535266418886),(1372,7969952822021810364549),(1373,106115154362518),(1374,8855301925678172479529),(1375,30226466255621554296102916),(1376,9445818439364506919072),(1377,1130533264211607716),(1378,77380587570812985120686244),(1379,9298185943824139460677),(1380,125355601207437),(1381,8560329705973257527465),(1382,77380587633869427754893516),(1383,7969952816526467080339),(1384,117108257235078),(1385,32946549349750620708782124),(1386,250093509938992619872183500836),(1387,8486403092793753395252),(1388,1080990366486618164),(1389,1013398437112979521),(1390,9445602263832808652953),(1391,9445818456959310561487),(1392,454896551270432809),(1393,10805780496),(1394,77380587593334830742864048),(1395,138004213055654),(1396,4169401060404647960601),(1397,7047444454062500708488),(1398,103366241173637),(1399,77380587534764394274947232),(1400,74357830281905344559374511),(1401,3136320334185749331972),(1402,508960089106317320),(1403,68726725288021),(1404,9445602263833748308143),(1405,1080994217999302821),(1406,77380587620358628872519861),(1407,46733808074805),(1408,68725651243061),(1409,31131795439656287464644612),(1410,131399223705648),(1411,77380587534779238151790760),(1412,901179),(1413,106115355779217),(1414,50583642480708),(1415,1787959290313760772),(1416,37480832969667857997201457),(1417,563003834994483255),(1418,68725651243067),(1419,1837530776884428881),(1420,15053052130835049431118),(1421,65289669037080275546341511),(1422,1026932878649893029),(1423,155037179535383),(1424,1139540462862303411),(1425,508967237811044429),(1426,9261373529272213880982),(1427,2361457992901419450412),(1428,30224768984008543076139012),(1429,3173083187703512612868),(1430,508942496047636512),(1431,53332421550148),(1432,118207634522244),(1433,12819292332),(1434,1026926828717899792),(1435,3173083196499941277700),(1436,14429642884),(1437,37480722248671019093557292),(1438,59929558425677),(1439,247725470047715335),(1440,745557),(1441,972895730502090884),(1442,9076770979996205465732),(1443,56631627227183),(1445,1139540462862303419),(1446,10805764121),(1447,5838921747),(1448,3691192339),(1449,454903699236519941),(1450,1026918033095172228),(1451,51132995616845),(1452,4501460462632102674469),(1453,5570486294),(1454,9335178530958864982098),(1455,3136297815087563980804),(1456,9335025395928628043977),(1457,68725651152941),(1458,4169419068205819101221),(1459,53330676416537),(1460,8254840870),(1461,118210855485512),(1462,56629546901545),(1463,3726625152843020312601),(1464,15089684372816524361732),(1465,1040457421158785193),(1466,130299712094288),(1467,463901000940683272),(1468,9445818439365111021713),(1469,118209782145156),(1470,14905216937577322717223),(1471,139100905971776),(1472,127008023158985),(1473,328785314934104086),(1474,990910129817329812),(1475,40134926139417),(1476,55529699713069),(1477,9298059801247560761369),(1478,118761684787223),(1479,9445818463005818880122),(1480,9076770979996204531737),(1481,3691388975),(1482,62129655570512),(1483,968374535333232772),(1484,33853465129440271045066768),(1485,68726255427661),(1486,37480832969667857997201452),(1487,68725651284027),(1488,563017030409134125),(1489,167679415926828),(1490,33852284393686771224117264),(1492,68726255394893),(1493,1040450275608510665),(1494,22541666271239),(1495,981902929958609095),(1496,3959873574),(1497,103366375415956),(1498,22542136057873),(1499,1108003720128962710),(1500,4501496501875354517541),(1501,59380540940324),(1502,22542136057861),(1503,3726656680789526233092),(1504,76472970819353782246613160),(1505,6913015887),(1506,106115557138556),(1507,1139516820879220884),(1508,70126220906306276918108296),(1509,59380540940356),(1510,475422778704764485921533329460),(1511,1139516820879220900),(1512,55531578957860),(1513,247720521641435143),(1514,968378385771675814),(1515,1139543212782264511),(1516,1153027620096893088),(1517,633901773121805020831254225044),(1518,77380587498735597255950484),(1519,9076870067985376272585),(1520,56631627014151),(1521,990910129817288852),(1522,12684107808),(1523,360328107062009881),(1524,3579073716051450904620),(1525,108312969494662),(1526,436889300592959505),(1527,454889953395154949),(1528,1040449725718405270),(1529,90716957876292),(1530,968378385771700374),(1531,117110136283270),(1532,1108004270018814102),(1533,74357461157846294518218887),(1534,68916741670855888258367620),(1535,55531042119757),(1536,118761685434439),(1537,8412688192242479177875),(1538,490947890895298597),(1539,138553499295951),(1540,9445872508951535780027),(1541,9445872513900143411373),(1542,77380587633869974691815598),(1543,108306794856456),(1544,27179884620),(1545,26575904844),(1546,132504104681649),(1547,1108003719927218247),(1548,1108003719926571031),(1549,74357498235999620187865238),(1550,968391030020956309),(1551,9445687834975312445456),(1552,486444291670548557),(1553,968391031363379333),(1554,562985690770808864),(1555,1040450275608436886),(1556,574473094970082794893887996036),(1557,609136625549358428175966994566),(1558,8560262142083443769477),(1559,7969952822025031950483),(1560,463901001410486308),(1561,972895730300018726),(1562,6493974569610130817159),(1563,66801010733996155004666020),(1564,131957436063918),(1565,53331616145476),(1566,56631426146377),(1567,67076786708530),(1568,132503634845865),(1569,1067478469435760772),(1570,12027664488512367419431),(1571,13466573575556983988228),(1572,277331515718200808123054522372),(1573,8560081976655523119113),(1574,56628540227631),(1575,463901001544548359),(1576,2089231806845254059076751080964100),(1577,56631426162767),(1578,109406776270916),(1579,88255311515560969450618884),(1580,55531511914501),(1581,563017030878896181),(1582,1013431426489106636),(1583,123709890928846),(1584,9445746394416597770400),(1585,905307647540011140),(1586,7969898762884168753285),(1587,9335178533710866424028),(1588,9335065929974743072916),(1589,9445872513900143747292),(1590,294039193618506762628252504447787860099204),(1591,55531511914569),(1592,454910296508121096),(1593,1108004270019068057),(1594,1108009217821393049),(1595,74356907723996135383269511),(1596,130298906689604),(1597,9076770979996205768857),(1598,7969808679346279424133),(1599,508960090381033489),(1600,972865490711019655),(1601,118757524643975),(1602,84122774061188),(1603,972865490711117959),(1605,8388993063),(1606,68916630855267512113897604),(1607,6494042131851214160008),(1608,9335178527112722612397),(1609,130299712036912),(1610,12684599388),(1611,8892375604550803300525),(1612,68725986992188),(1613,1108003719121911891),(1614,1062977070912282788),(1615,12282159236),(1616,9076770979996407218326),(1617,74357424264358147099312296),(1618,7010586989207562256392),(1619,9076653868811560329348),(1620,37480832969667857997201445),(1621,1842020078028251140),(1622,1031445275377049801),(1623,869299194305134737),(1624,53198824209243672341971077),(1625,8449622216635707965641),(1626,508946894630887441),(1627,557139516457718226752334266516),(1628,9445872506202488479932),(1629,77380144848956865694474416),(1630,59380406591556),(1631,9445818456959042003104),(1632,9445818456958974894240),(1634,9224480049372071608498),(1635,68726054076466),(1636,990910679573217413),(1637,7969952809929397239961),(1638,53330676228118),(1639,66498779337639292866560134),(1640,549493036112338997),(1641,1153045214430691481),(1642,1139534415213011140),(1643,8302025742199402438809),(1644,9445818456959310553289),(1645,9335137992517052792977),(1646,74357719601440902302261449),(1647,441397847553171511),(1648,1013430876934242385),(1649,8781695141208057897161),(1650,1085491219885859020),(1651,8523368657784919343254),(1652,70126147096801536703266948),(1653,972883632652992660),(1654,307043285955912527111399260236),(1655,7933005268139210096788),(1656,71637304411861567680061588),(1657,8449581680390569533588),(1658,42041724001885539835292774635983650992),(1659,9445746394416597434513),(1660,761192459732680849),(1661,972894631594926228),(1662,53330676359185),(1663,8302007727800557535380),(1664,1108004270019068039),(1665,118761685901447),(1666,68723839262773),(1667,1108012516356276359),(1668,9335137996365948010660),(1669,9335137999112780685444),(1670,328780366661992465),(1671,1801487135586017298),(1672,1139528917520589001),(1673,11207630870),(1674,869298093988085913),(1675,70126220906298579530875015),(1676,77380587521264590978752660),(1677,138003206561927),(1678,8389533799),(1679,8449599696438547783828),(1680,8449599694788474871961),(1681,968373436022988947),(1683,8449581680389965119635),(1684,1835095),(1685,9335178524913699397813),(1686,8781695141207319584934),(1687,9445746394416664813721),(1688,508967235931873297),(1689,1135039063399170237),(1690,508967236401635369),(1691,1040449724912705683),(1692,564565947324798962360032346260),(1693,8892362086054467592393),(1694,1062977070777794597),(1695,77380144848956864486310063),(1696,972895730300821639),(1697,7969961801733610045576),(1698,10256777044790389964818),(1699,1108005919353659542),(1700,62128917061649),(1701,1062977070777917636),(1702,72846340934460285912645768),(1703,8560329682331811217544),(1704,1031441426146336915),(1705,7969898751338826875015),(1706,7969898763983680381063),(1707,130299711848496),(1708,76473782453557429774450736),(1709,1153045214430232657),(1710,9335137994716412084412),(1711,7932955736241568268438),(1712,9335065929974743187652),(1714,959366238378950809),(1715,972885831676248197),(1716,1139548160517439581),(1717,100617461989524),(1718,55529028624425),(1721,71335072983970160288530573),(1722,9224227824150620029075),(1723,1031424932129874068),(1724,99516071190662),(1725,131957436039345),(1726,1031427681311695017),(1727,1085494515534733448),(1728,1040435979809603750),(1729,591805464962424588981524570308),(1730,224307687694414),(1731,71335183677961894102401192),(1732,88859848212345678522023942),(1734,563003285440069692),(1735,1139534415481462938),(1736,76473782494107423842164917),(1737,119859586490514),(1738,123709689569481),(1739,9445872513898734149806),(1741,7600914342913118437519),(1742,224859053506566),(1743,8043640691637190017166),(1744,563017029805056045),(1745,8560068465856640852101),(1746,1013428126947401881),(1747,16617114660564635238629881849370001412),(1748,123705863905344),(1749,959366238378991749),(1750,100617059352726),(1752,118761685573767),(1753,116010624778388),(1754,8302025735598976999569),(1755,8301940157310452310151),(1756,1031442526463664276),(1757,1139548159443050557),(1758,490936345016475718),(1759,1067469673342738564),(1760,1031427681043259561),(1761,2662693),(1762,1031430430090764457),(1763,40878466961410820634091620507504132230),(1764,6235720156976914792583),(1766,74357498236005667703169159),(1767,8560320698774741164228),(1768,1107989974488637606),(1769,88859848225856477404135430),(1770,554661822953380429376729038996),(1771,77380144799410671918325920),(1772,954875284611965093),(1773,77380587593332632860598448),(1774,8523364151435908554902),(1775,1139534415213011092),(1776,123709488177287),(1777,118210990121095),(1778,9334921796642577686697),(1779,1837521980522930254),(1780,463926291520200745),(1781,9445872506202152607909),(1782,55528894382085),(1783,463893304023654407),(1784,463901001544704022),(1785,9224480048822248685746),(1786,1153060606586691772),(1787,77379554481080115246923921),(1788,995412079304810661),(1789,47833453633555),(1790,463918595274121235),(1791,33539064520742),(1792,761192459464155268),(1793,495452590436966473),(1794,495452590638293065),(1795,47832447000584),(1796,131957436063921),(1797,9445872508950931742893),(1798,139103322218702),(1799,9445818456959310536905),(1800,6644531285),(1801,116560313360519),(1802,508962289807368260),(1803,508962288800735305),(1805,563017029335531597),(1806,88255274414892394825711620),(1807,7969961813278951940243),(1808,8301994206003069091976),(1809,118761685328007),(1810,9445602264933461205152),(1811,127008090284179),(1812,279804977871408416812245041188),(1813,7382425622),(1814,30830486416546749686530052),(1815,14499523692989178331142),(1816,391854952915779628),(1817,4027015221),(1818,77380587633869427217891501),(1819,131956831281231),(1820,30829305680793252013326340),(1822,348489191385925354324619846342153684394153),(1823,27203967239142594794635270),(1824,68723436593188),(1825,21762140573662811898560516),(1826,17531416839961858464342022),(1827,508967237542551600),(1828,495452587550883862),(1829,495452587550908438),(1830,56628540252207),(1831,118761685704851),(1832,55528894382121),(1833,1044931881915957381),(1834,71939646596761015184359593),(1835,968389931113570457),(1836,3542193746401240399948),(1837,65289927286993155009855620),(1838,9445800424966601416864),(1839,8707908163811694452869),(1840,61026586763311),(1841,7584186447),(1842,55531042127945),(1843,105565801316527),(1844,454899300049502253),(1845,9445872513898734067886),(1846,13503521126143398363185),(1847,1031423832416788613),(1849,8117526769666905809044),(1850,990909029500002437),(1851,47832447229977),(1852,9076870067985174806567),(1853,68725986992210),(1854,963883583378350217),(1855,7969952814327443906713),(1856,391853303446970393),(1857,855784546259771524),(1858,3800484190580187258921),(1859,9076766458802244731033),(1860,499956190131183666),(1861,56628540252201),(1862,463901001410486280),(1863,436899746758729745),(1864,7969961796233165856806),(1865,309519165997544756920166334510),(1866,216195324652494865),(1867,8301994206003068993669),(1868,8301994210403799998597),(1869,68723436609589),(1870,68009936571621333592703129),(1871,1071984270166507591),(1872,954875284611965077),(1873,391851654179504153),(1874,549493036447842323),(1875,14647264289761727758386),(1876,328789163828887569),(1877,7969961814378463568008),(1878,108312298430598),(1879,47833453879321),(1880,9335065929974877429893),(1881,9076770979994393690262),(1882,1107989974220185766),(1883,56630687752233),(1884,55531914371117),(1885,968361891083747464),(1886,1842007985816510510),(1887,240188478282967622498522669102),(1888,508963388110798895),(1889,3800484189480675614761),(1890,238717171281231877),(1891,161082346160172),(1892,68726725238869),(1893,968378385771577497),(1894,118761685827737),(1895,135802303979684),(1896,328789163828871193),(1897,1035941177416278183),(1898,8389492796),(1899,162179173105668),(1900,309518561313305554164793163820),(1901,11073454133),(1902,34156176249234388490338350),(1903,1040455223477985433),(1904,14160724053),(1905,1035941177416278159),(1906,17531453733450004876681220),(1907,810742502202318997),(1908,563005485268770889),(1909,27204004159657834113449988),(1910,1567320846489067599),(1911,14647174208971610841094),(1912,277317913642401565425711497232),(1913,30226244885681618611650564),(1914,454910296508039221),(1915,8302025743299115614368),(1916,563005484866117705),(1917,25993897608793307228454916),(1918,1040432131384615062),(1919,463926292795170823),(1920,436891499951816712),(1921,3726683708984293662752),(1922,1787959290783539204),(1923,18610672678221916912980718385530798089),(1924,8302025743298780012704),(1925,68727060930641),(1926,29017540436006924584230928),(1927,8389091381),(1928,40134926082070),(1929,549493036112338963),(1930,563017030879060045),(1931,6815127335798129937043953392230409),(1932,360328106927792153),(1933,8302025743848065728657),(1934,143617668984422448746939432964),(1935,490945691066671136),(1936,62126769537065),(1937,68726724976693),(1938,1783487582295244844),(1939,62126769537069),(1940,68727060570157),(1941,62129789599789),(1942,4575224926977527496780),(1943,1031423831544316038),(1944,454907547997511750),(1945,4575224926977527496773),(1946,436895898468458528),(1947,45944641940083268456448024),(1948,30829748429675369062522886),(1949,558508482644123696),(1950,309519165997571786765207502926),(1951,563017031214809165),(1952,123709488275639),(1953,7584145478),(1955,508946893221715985),(1956,7584145467),(1957,1040455223410860182),(1958,67627347927078),(1959,4575080794195117850668),(1960,292766964819337257),(1961,508950742452011053),(1962,896304297112944775),(1963,11207630901),(1964,47831507476487),(1965,88859811120683203371794438),(1966,7583948848),(1967,68726725025851),(1968,62126769250321),(1969,292766964148117536),(1970,37936372719621),(1972,224306211176524),(1973,30226281806193013062418436),(1974,1130533264413204676),(1978,1085497268072390852),(1981,499956188252135446),(1982,56629614010390),(1984,62127708954665),(1985,9482765964655509372982),(1986,4058770141607484596265),(1987,4575224925327924543566),(1988,869294794445946934),(1989,72846304040972138493558980),(1990,77380587593330982452273328),(1991,7969714099905478312068),(1992,9335065917328211706016),(1993,2089311044680134223620899460161575),(1994,441397847553171506),(1995,74357498236005667501957255),(1996,106115691372716),(1997,9076667379610442629270),(1998,118478493701241618152095750),(1999,62129655373895),(2000,9335137994714801275044),(2001,35737685041193),(2002,490917101146767368),(2003,127005875339414),(2004,74357830277398994273820838),(2006,9335083949869669654692),(2007,7305658333200229924999),(2010,1085491219885859022),(2011,132506252427473),(2012,76473302878739515617616004),(2013,1783487578738401321),(2014,13429788191944442880044),(2016,30240126869509),(2017,68726725247027),(2018,77380587593330983257538613),(2020,1157564208629153856),(2021,123314603001751481291939888),(2022,35737685065773),(2023,9335083946570597949613),(2024,508966136890007593),(2025,106113677393944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690513,get4 s2690513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc05c8a031229 0x1e00388051012 0x31ac2f1860b1ed9 0xb2c0d682e88173) (w 0x1d0636e837e839f 0x1e460ef87330efd 0xb9c459c2410359 0x280e2748300922b)) (q (w 0x259a211c42307e5 0x132c17484270032 0x159450184eb0206 0x12b408382c70ac6) (w 0x12b4264800700de 0x1be0c38148800f 0x28bc2e54103822a 0xbcc4b68a04820f))) (q (q (w 0x280e0da86f2895b 0x272254cc6370b95 0x18e433549c982f2 0x2e9e21283f29693) (w 0x8da644c6db18d5 0x25b46be8a770de6 0x330e111822704d6 0x3802692c9d113e1)) (q (w 0x36fc2d54d63810a 0x188c2e54d6f8b5a 0x6e46614d718db2 0x35f64b98ab09987) (w 0x1b64030862d1c71 0x16ac0148dbe9b17 0x1a1417a8d998b5a 0x97c11b4daf8d02)))) (q (q (q (w 0x18a40ed85bc9b7f 0x372e2fc8e928c53 0x6345568251070d 0x38ee0258f549c33) (w 0x1942738c37b1c71 0x3152225c6550896 0x358c6614c5588c2 0x16c22e8c5d10bc6)) (q (w 0x1072661c60d074a 0xa245584d6387ae 0x3d1602b81329d27 0x251a582cb050b95) (w 0x6457f4f558786 0x3db634085ac9ecf 0x7fa7b7ca2d001d 0x14bc4814f7184d6))) (q (q (w 0x16642654f738a6e 0x23bc1bb8dd09eef 0x3de61b183109ba3 0x161a141c1ef0506) (w 0x124c3374f7f892e 0x3ec6087830c9f57 0xb9c17483350359 0x3b1e76381ac9f67)) (q (w 0xfca141c6970505 0xf9c2e94fbf88c2 0xd1c4618e249f8f 0x38960c28add069e) (w 0x8da7eac05b026d 0xc4434782db1532 0x3d3a7ebc6971666 0x11b47964fd98482))))) (q (q (q (q (w 0x3fc1e58a129fb7 0x3f7e1488e449fbb 0x29fa7f0c26d1235 0x15dc5834fe388ee) (w 0x230a2bbc34d15de 0x3e467c88381142e 0x3eea7f2c1751769 0x3f9e7ad82110e66)) (q (w 0x328a7f4cf890eb5 0x1eba7f5c3091342 0x30a49ac2eb126a 0x2f5c1bf4fed84a6) (w 0x9440e24bd78d9e 0x2f660c28bd89fdf 0x16b27f8c07b0289 0x16b27dcc5a91f72))) (q (q (w 0x19ba7f9c3ad0386 0x30541d2841d090e 0x8927fac5a90d52 0x1a1c7fa4ff791de) (w 0x3fd63058a671812 0x173a7fcc26f1469 0x3e646c04107820e 0xb540f78de51ff7)) (q (w 0x3fd62f08ff49ffb 0x3e327ffcde51f31 0xb2c7b54f8d893a 0x400e308841ca003) (w 0x2282802c1011f11 0x222a803c8df1166 0x29bc419500994de 0x40366048c14a017)))) (q (q (q (w 0x8da4bbc3a512ed 0x2bc436a900f8c26 0x404636886870d56 0x337250dc2ab1435) (w 0x9ac3334cdd8c6a 0x199631c8664a027 0x8da809c2752025 0x405634386ab15e2)) (q (w 0x53264ec5d51939 0x5cc09b5017822a 0x1bdc209501980ca 0x1b343438d86a037) (w 0x407e2128b3aa03b 0x2b32810c0550269 0x3de2811c6cd0866 0x37ac3794f7983ea))) (q (q (w 0x9442d746f38c32 0x409602c89c29bd7 0xb92813c2890825 0x9c2d650298336) (w 0x40ae04383ad028e 0x83a7bcc6971ef1 0xf8c2e7502d80b2 0x29c13d8fc6a05f)) (q (w 0x13fc50e40a78156 0x9ee16a8daa8157 0x27fa50ec69517bd 0xb5473749ff89fa) (w 0x39be27c8eb097bf 0x376a661c5e11985 0x6446da4ddb8db6 0x36d636d8f8c8323)))))) (q (q (q (q (q (w 0x3372578c69715e1 0x1a5460d4cdd8bb6 0x3ac634c8eb29837 0x2b72054c00d0151) (w 0x9cc0534add830a 0x33d66da8cf4814f 0x15da4e6c1db1399 0x15a47f445778dbe)) (q (w 0x3b7e2808ede9d67 0x5fa054c41b0151 0x1b7c759417f831a 0x3e360b885809d67) (w 0x1f927f4c5450af9 0x11542e449fb93f6 0x11b40318966a063 0x407e80f865292cf))) (q (q (w 0x403a819cb330611 0x403e36886d50d56 0x5cc81ac067026d 0x19fc3458310a06f) (w 0x18ac3128e2ca073 0x40f61238650a077 0x259e1f9896707ed 0x1faa81fc19f05d1)) (q (w 0xd24515504182ee 0x411603f8146a087 0x2da823c2cd0e7d 0x64c57740b7830e) (w 0x3fa67f4841c95df 0xeda824ccdd0839 0x2a62825c3fd085e 0x9446c3504d8cfe)))) (q (q (q (w 0x3a827c58f193a 0x55c293505187ba 0x25b44c68236a0a7 0x35fc73e8e54931b) (w 0x1b426bfc2350c6e 0x2ccc1884e558d0e 0x415e19782e6a0ab 0x24d282cc0f71161)) (q (w 0xb2c17449358342 0xbac0d487c8a0b7 0x409c1b7505d9712 0x417e01981e4a04f) (w 0x14147dc802718d1 0x163c2eb83a912b2 0x182c8278d5ca0c3 0x153c20e50638baa))) (q (q (w 0x1dc7d750658a8e 0x7e41ee812500ef 0x41a631b866ca0cf 0x27b4835c02709c1) (w 0xa9c48d506d876a 0x82417542a78706 0x175c379506f86e2 0x24d442f8fa70b1e)) (q (w 0x20d442b813101ee 0x1ebc44a5071970e 0xb2417450739082 0xf7403b4fe79fce) (w 0xb14188407783f2 0x2ad41738f9903ea 0x41d634b832d069e 0xdba83bc1f5046d))))) (q (q (q (q (w 0x41bc20990798502 0x41f642c907b8dee 0x41ca83fc54b1025 0xdbc3098619052a) (w 0x1a2c2f8830d137e 0x395436886d50d12 0x41c4837832d0d2e 0x1c02f907d20fe)) (q (w 0x4dc07f80fb01ee 0x41ec7e45071900a 0x206437b9026a0f7 0x62c2bf506fa0de) (w 0x215c3ec8505093e 0x41fc83d86e920de 0x19402f800720fa 0x4dc07f80fb170e))) (q (q (w 0x409c1b5506fa0e2 0x41842d0882aa04f 0x5400988230f5a 0x20bc81386f700c2) (w 0x209441088290db6 0x1c09b907120de 0x41be07f80fb0abe 0x1d6c1b782950f71)) (q (w 0x4dc03287d50316 0x20ec5c388370a0a 0x41bc41c881d106a 0x4c4404855f000e) (w 0x11847e890728f73 0x26fc2c186130c32 0x17c4344868b061a 0x1a5c65c8e550da2)))) (q (q (q (w 0xa043e449bf8a96 0xcb4175819f06d2 0x5c47d18813137e 0x1a741f787ca937f) (w 0x218c65c86cd065a 0x8e442f90630c32 0x21742a58fa7126a 0xc324dfc80f137e)) (q (w 0x6840e588151f9e 0x206414a8211041e 0x1f22831c6971f4e 0x206433a819f07de) (w 0x418c19682e705d6 0x3e8c409854b0db6 0x41be0cf8f5aa0c7 0x215c1c484e907ed))) (q (q (w 0x163c83086190b5e 0x3f9c0cc81a110be 0x21747e48fa710c6 0x157c4df880f20c6) (w 0x4bc00385b31eb2 0x26fe40380f70f72 0x37da7f3c007101d 0x11347164df78a0a)) (q (w 0x418e33d82cb09d6 0x68440690611029 0x3f9c409906305d2 0x17c0358f590abe) (w 0x41c62d989bf0266 0x1f542a585051e35 0x41c441c883b106e 0x26fc099806b00ca))))))) (q (q (q (q (q (q (w 0x1ee40b880070abe 0x5b23dcc809100a 0x175c4ac4839814a 0xebc2d749bf8b1e) (w 0x7d481c50718c2e 0x246e1c186d11236 0x152c07b835d20ea 0x152c15350738dbe)) (q (w 0x41843f142a78dbe 0x18647cc506192ca 0x41846fb82a710da 0xb9c0d0832d1972) (w 0x19402f906305d2 0x16cc839813300d6 0xa9e7ac86df0a96 0x5b405385050eb5))) (q (q (w 0x246c55a8f790d1e 0x1a5c27180f706ba 0x1f5248dc6df0a96 0x1ac03288371bee) (w 0x152c153891b0266 0x8ec32a42a78dbe 0xa9c402491b8486 0x1ee47f38d29031a)) (q (w 0xe047f08386854f 0x1fac15388088f73 0x394c12a81c8854f 0x35ec11041c9843e) (w 0x9b613682369bef 0x10327f0c28920b9 0x1a5c6e350618922 0x11b43274dc783de)))) (q (q (q (w 0x30e661c85caa0c7 0xdc409b827f1895 0x41ce34e8d709897 0x312a83ac17706d5) (w 0x6ec4f64c4b9db6 0x152c8084edb8b1e 0x203a808c697101e 0x4044517507b8a96)) (q (w 0x40e42e58acb04f2 0x7bc34b86d11caa 0x11646fb5011a0f6 0x22941748acb0332) (w 0x37de0f782c50d1e 0x4c00a87ad0b41 0x205440c90270dee 0x1b6c0288df70506))) (q (q (w 0x3fc625832d2022 0x4c409b80f701f6 0x160a3d6c1ef000e 0x12c6e3858107fe) (w 0x138c8088e551596 0x365a1ffc00720f6 0xc447bc8d710d0e 0x3822565c1ef0d2e)) (q (w 0x8842c185cd0cba 0x4cc2758051077a 0x3dc565465d8cf6 0xb1433a81990cba) (w 0xffc19682e705d6 0xffe00381ef20f6 0x16842cf84291c61 0x19d433c82e307de))))) (q (q (q (q (w 0x15942b18b188cbb 0x32ac4cf873f1d26 0x2e24197865d1bda 0xda2565c0ff01f6) (w 0x2b2e07f8acb1fc2 0x1b4c06386871871 0x1a5c110825504a6 0x2052063c2af03de)) (q (w 0xa0c58cc8191596 0x2ccc06387d09873 0x3de461c813300a2 0x1a5c0f7907b0622) (w 0x22400740c7800e 0xb746fb8a6d1b8e 0x4ca61cc6970d1e 0x9fc11080511632))) (q (q (w 0xcb417583690332 0x30e40f78283018e 0x110405f40c789c6 0x55c0b1861f0932) (w 0x58e355832b0da6 0xa8c0518cb10441 0x1f446d18163046e 0x4940f7800f1db6)) (q (w 0x6cc6a74163823e 0x49408f800f1666 0x41ec0b1880e8367 0x194c40c41638366) (w 0xfc413f85cd0c46 0xef422680351c5a 0xb2c0cc84eb0442 0xcb417382eb0cf6)))) (q (q (q (w 0x144007801102c6 0x3dc092811f0266 0x7bc2d98007018e 0xffc36d84e31872) (w 0x201c3d6817102e6 0xba4164865c818f 0x31c405416385d6 0x21c2063cd29054e)) (q (w 0x41720d9d0371ec2 0x18b413442838826 0x78c04f82830512 0x1bdc4cf87370e16) (w 0x2b9c6dd8654813f 0xb9c1de83f106ce 0x27c25a82cb09d6 0x4cc009809f80ae))) (q (q (w 0x159456581630262 0x6cc40c8815101a 0x16cc1888b330472 0x17642ef85dd0402) (w 0x1c34b81ef20f6 0xabc421813282c7 0x3f1a0d9cb331596 0x5b405180a10c82)) (q (w 0x1f440c581b31072 0x206440a880d206e 0x1a3c0f7869709c6 0x58c16282e90332) (w 0x58e2ec85df0bba 0x20342b28061013d 0x4cc2d98819102a 0x58c07b813102e6)))))) (q (q (q (q (q (w 0x41ec2ef85dd0402 0x1c15381ef0bb2 0x27e0638d29100e 0x158c20a85f520c5) (w 0x37b41ca8918818f 0x27c40541638352 0xbac19686ec813f 0xb446e8821d0332)) (q (w 0x4c4099817100a2 0x6cc07b8aba8367 0x20ea0d9c1ef0d2e 0x27c53781b30abe) (w 0x1a24633409f854e 0x38c20d9c61116c2 0x17c4749865508da 0xcd419783670da6))) (q (q (w 0x27c40441e3865a 0xa9e0928f78813f 0x356204fc09f0fd5 0x381a195c32d06ce) (w 0xf141828b4f1b16 0xfc608088ad1d5e 0x38ac3118e9f1d5d 0xffe0808d130202)) (q (w 0x27e04f8e77100d 0x32cc27084bd01e1 0x11061d485050a96 0x197619a8f6305d5) (w 0x1d6a04fc09f0fd5 0x1c2e36f85691fa6 0x152c2b48fd30b01 0x1bce379901c8eb7)))) (q (q (q (w 0x10bc22a8499094d 0x19fc34390728f5b 0x22b622a841c9087 0x336a48cc5051a3d) (w 0xebc20e4acb8316 0x30e63778f9c9633 0x369a625c0ff2041 0x2ab2658c1a10336)) (q (w 0x344e1a78347182a 0x32c24ccc32d1331 0x17f47924cb1858e 0x3eec23686550ca6) (w 0x7344bc4d1f8efe 0x1e456d814c9a9f 0x107c20e4adb8232 0x104c195877b0d52))) (q (q (w 0x34d4316836906de 0x23cc2bf80a908c2 0x2b6c40282950ac6 0x141c00788190aca) (w 0x204c07580e50a96 0x12642bf432b813e 0x2b6e28384db0976 0x1f4a6acc5070205)) (q (w 0x204a6b8c2950532 0xcae195809f1ab2 0x1ee2027c45d009d 0x46436f8a9b156a) (w 0x35666d4800f1016 0x2b9c2f783e31631 0x174a421c6a91086 0x3562027c3e3009e))))) (q (q (q (q (w 0x27c2a580e501d6 0x1a5c63b4d598656 0x359c0074d8b8a0e 0x2acc25e86911b16) (w 0x356408a850718d2 0x1a5c4954d59813e 0x83c14b87e09257 0x365e028807f1b17)) (q (w 0x63c3f082971d51 0x24ac0078d97028a 0x2b440f788290396 0x362a495cabb03f2) (w 0x5240a5818f00a2 0x20a4568892b119e 0x2aec0e581ef03f2 0x356442e8115111e))) (q (q (w 0xcae04f80070656 0x24ae04f800711d1 0x12f4007801f1199 0x27c2838c691566) (w 0x24ac559869118ee 0x20ec04f85070d2e 0xcae04f81150656 0x228457381e306dd)) (q (w 0x10c6b8880d1012 0x230451c807900f6 0x206400781871906 0x141c2a580e501d6) (w 0x27c283832b00de 0x233636f87b883c7 0x2024450832d1016 0x78c2a5832b030e)))) (q (q (q (w 0x141c0a441e3813e 0x78c495432b830e 0x22da0f1c09f0656 0x53a195c0e501d6) (w 0x31a40c3800f003e 0x141c1958ab3097a 0x115c20e48b7813e 0x61c2bf492b885e)) (q (w 0x12c02485d31256 0x1a0c34684bb116e 0x152c1958ab318d2 0x78e0f1809f0a0e) (w 0x204a195c105167d 0x152c2c041e383c6 0x61c45bc6db0a0e 0x78e04f81e31257))) (q (q (w 0xbaa51ccf79046d 0x1d143df4abb8342 0x2cfe7cc87608f7f 0x1c40781e31025) (w 0x28962f88a2498ef 0x186434586ab1471 0x407251cc6d50da2 0x352c6794d59869e)) (q (w 0x352e30583a90bc2 0x35c62a384bb09b1 0x37c26c5c0e5001d 0x17548274d97858e) (w 0x4046cb4da38c16 0x371e2358f309b4f 0x39544c6867f1f51 0x37461a6890b1c16)))))))) (q (q (q (q (q (q (q (w 0x16ba6f8c1b105e1 0x1a2c6f84c37986e 0xaec4838bd71186 0x1a1c5334bd7869a) (w 0x38261308ba49bef 0x31ac05c86a91631 0x38b60c988b68173 0x205474fc54b1269)) (q (w 0x38144d38be69d53 0x20742f5883f15ae 0x1ee24d3c837107a 0x1ee62a58d13031a) (w 0x2b5e2d78ee709bd 0x2d22689c18d11ed 0x3c961a38ab5182a 0x3cc656b8d131631))) (q (q (w 0xb545e78aed038d 0x3b41794f63869a 0x1aa4689841c9f3b 0x3f4c47b4d139216) (w 0x3f1e0b881309f53 0x344a7f0c54b1bae 0x152c1a68cb90c22 0x31a40158d649a27)) (q (w 0x3b428382d5191a 0x32dc58e82f4991b 0x22bc63486910c22 0x403a58ec54b1566) (w 0x34fc11b500f956a 0x1a1c3558a031882 0xb9a620c5e30c16 0x1aa43688d3f865a)))) (q (q (q (w 0x125c33550118a96 0xaec808841d0c22 0x319c32b81c8a023 0x1fd20e4c54b0d52) (w 0x32e232bc7ff1c0a 0x72420e86111a7e 0xaec163901104ea 0x2024403854b201e)) (q (w 0x3e2447b41c994de 0x1e9c80188ae9f13 0x1e9e2a5850701da 0x239e59988e7001d) (w 0xee23e0c7330f81 0x3b463486911b56 0x36ae2a5850719ae 0x1b4418f861306a5))) (q (q (w 0x1aa425d852718ce 0x310405c431f8a96 0x2d862848b608173 0x31060ea83c31d45) (w 0x3a8e28381930b01 0x18ec0fb83e30ba5 0xf8e537885283ef 0xbc27e3cfc70519)) (q (w 0xd3448581b90d16 0x400e242857c9217 0x3a8a808c0d301e1 0x187c65c4ea38a96) (w 0x2b34345834d1be2 0x38b44304acd8a96 0x64c52a4df18ffe 0x4076705898c94ab))))) (q (q (q (q (w 0x2b82810c2a91569 0x2022570c32d058a 0xf0c7df504f8732 0xea458c88231e4a) (w 0x368c56b882d0712 0x1a24354834f069a 0x182c63588fd0d0e 0x2b1417784de9b47)) (q (w 0x84482f820a9e4b 0x2a543128f849f7f 0x397672e861e9f0b 0x418e4028f211031) (w 0x39fa5bfcb7f100d 0x136273fcf9d0a12 0x3602839c3a90a12 0x7dc20e507b83f2))) (q (q (w 0x3bc83fc00f20fb 0x358c202508181ce 0x19fc35490809ac7 0x163c3688bdb131a) (w 0x420e14a836ea103 0x162c0e885631c51 0x392e3128e4a9c53 0x32ba842c6dd1015)) (q (w 0xe5457a4caf8466 0x17c655508780c6 0x189c1e488c6a113 0x422e0bb8b868c4f) (w 0x32be1ae8caf0ec1 0x16bc2d8858f0bd9 0x8441c485f10332 0xa5c0348a7f0caa)))) (q (q (q (w 0xea47394a7f87da 0x19fc5578a8e9ce7 0x45467c4aaf85aa 0x103267cc8090fa2) (w 0xea428480910bca 0x423e244841ca11b 0x214c42088ff1aed 0xfcc00a83a0a123)) (q (w 0x1a344bb509387f2 0x2f5e36e8bd6a12b 0x101e2f283a9080d 0x107284bc5e512b1) (w 0x414420450999ae2 0x14240488d510752 0x10bc2d450519db6 0x42545b0509b8866))) (q (q (w 0x35c42048455083a 0xea42848091211a 0x4074152906896c3 0x41440dc809ea0d3) (w 0x3a7c42f5051937e 0x22dc716892d1042 0x3a7c3f750959f92 0x3f2484a87ed0ffa)) (q (w 0x427668987f2a12b 0x3f2469490951256 0x1ee4694509f8abe 0x20d23dcc55f1f92) (w 0x2084850c85f1d3e 0x157c7e48d290f72 0x218462088568f73 0x1ee46898821108a)))))) (q (q (q (q (q (w 0x157c7e48d29213e 0x222c6b6883a8f73 0x20da851c829109a 0x20cc41f883d1d0a) (w 0x3a7c3fe50a5903a 0x21b2853c6db0fda 0x42a636d88231d3e 0x213a855ce77103d)) (q (w 0x42ac74f88931b4e 0x1b6c852892b214e 0x2db26d3c55f2146 0x20a4426886b0786) (w 0x2662852c55f111a 0x122c31c8d1902e2 0x1b6c3d380ed116e 0x1ffc74287fc8f4f))) (q (q (w 0x26663fa87ed0fe2 0x208c68cc3c31d5d 0x205a855c82d103e 0x266485588091d6e) (w 0x40746d390a50f4e 0x369c852854b0db6 0x40442247a78f72 0x375c84a8fe1200a)) (q (w 0x157c7e48d290a96 0x34a42a58e0e8f73 0x26663d3855f1f92 0x207c4278e9f1065) (w 0x61c6eb48338db6 0x3f826d3c54b0db6 0x1fba7f0c6db0202 0x369c7f09005a14e)))) (q (q (q (w 0x20ce2af90a31066 0x22344148eb71099 0x134434948298abe 0x19b43628d830d36) (w 0x127436d85051976 0x2c7419682ed132e 0x1b6c6eb8171160e 0x20cc414854b0a0a)) (q (w 0x164427187a71332 0x17ac6d3882885db 0x1b6c84e459185da 0x1b6c68988448d37) (w 0x1ee42c8869b1fc2 0x164641482ed0bd6 0x375c0b88be5160d 0x17ac2c888330a96))) (q (q (w 0xbb641486db05da 0x24b46f88e8b1041 0x157c0968e2d116e 0x3a2c3f645919052) (w 0x20a42c887ef1be2 0x17ae6d188208b23 0x1a6e4308d971069 0x1a6c3d3c34f1e61)) (q (w 0x32e42c881010bd6 0x319c34486a90d0e 0x1b6c176854b0c16 0x1e9c42245919052) (w 0x1a1c36d8cb90b22 0x182c63386890d52 0x1646414854b05da 0x218442b8c410fe5))))) (q (q (q (q (w 0xd3466b8821108a 0x32cc36d8cb90b22 0xbb43058c670d12 0x160a2c8c8290a96) (w 0xdac0b888f71f6a 0x1aa436d8cb9065a 0x1a6e2a5860b18ce 0xbb23d3c3891351)) (q (w 0xbb62c888290d36 0x3a2c8c3c31351 0xa4c762469b8192 0x1e243b384810742) (w 0xfe421087550efe 0x1ee62b2856307ee 0x1a1c34486a91e61 0x182c6ae8c89069e))) (q (q (w 0x157c84a87f31053 0x30544d348338a96 0x1b6c1a388b79d52 0x265e36d90a0925b) (w 0x24b436886ab116d 0x201436d854b132e 0x22de694892b1066 0x3f12414c54b1051)) (q (w 0x20d41e1806b181e 0x201445b882910ae 0x1b6c2a5892b1066 0x169c45748339a52) (w 0x141c6b28c69163a 0xb5436d854b01da 0x382c7b1880a915f 0xbb4419854b0db6)))) (q (q (q (w 0xf0c3d3492d9a52 0x1a2442b87f31e4a 0x357464485eb069a 0x20cc457892d0c16) (w 0x34a436d854b05da 0x218441488b68bd7 0x2be23d3cd290bd6 0x403c15487a7069a)) (q (w 0x152c17685eb10c2 0x1ee22f5cd290db6 0x3a7c85483c300d6 0x1b6c322855f000e) (w 0x20a613f83688f4f 0x201436d87a7134e 0x34a42f5892b200a 0x3a7c4494833865a))) (q (q (w 0x40ca41fc6db107e 0x1e9c4d3823704d6 0x184c33f868b0d56 0x20fc4198cb90da2) (w 0x1b6c2a58805200a 0x34a417685eb1256 0x19c0c587d28f4f 0xe2458c83f711ee)) (q (w 0x1fb440e83c31f8a 0x1aa436d882d1046 0x2592419c54b1912 0x1ee458c88f70316) (w 0x1fd43ff8fc50786 0x19142af80070fde 0x322435485930db6 0xa4c3ed47b98a96))))))) (q (q (q (q (q (q (w 0x23dc0b8818b06e2 0xcb41c48b190b22 0x152c64486a91aba 0x22de6f58ad6907f) (w 0x1ee445b883f102d 0x322434386891066 0x24ac3d3860b1aba 0x17ae2f58d290a96)) (q (w 0xbb42f588af0fd5 0x1bec7b447a79a52 0x162c77f839518a6 0x2f9c40a83958842) (w 0x1ee61e18dfd0b22 0x20143d38817101a 0x18e4135866a8f4f 0x327c80e8b332072))) (q (q (w 0xed458c848b1c16 0x322434486a91e4a 0x17ac3d3860b1aba 0x34a436d854b05da) (w 0x17ae0c6882085db 0x6ce282854b0365 0x12740d98adf1fd1 0x1b6c17681b38a0a)) (q (w 0x20aa176cd290a96 0x1bca3d3c82f1eaa 0x160c2c4846116ea 0x1e9c3128e030bd6) (w 0x208c410882f0dbe 0x152c17685ed105a 0x3d543fe46f39a52 0x217a3d3cea31002)))) (q (q (q (w 0x160a419c8631eaa 0x206423c8f55166a 0x20cc3d38be708c2 0x205c406854b0786) (w 0x1e9e3798d2905da 0x75c20a8d9d1f71 0x159470185c10b12 0x37f45f383890842)) (q (w 0x18942b183c30b22 0x17c46ac8cb89067 0x6342c184610c9e 0x20fe2a588190c4a) (w 0x22be2a5850719a5 0x215c45788330fe5 0x1e9c40b883f10c6 0x1bcc69482ed0bda))) (q (q (w 0x11844b18fb88f4f 0x141c0c3857f20da 0x217c2c488330fe6 0x18941e18f551c06) (w 0x1b7c430886310ae 0xbb42f686f30f4e 0x2062379cd290a96 0x152c695869d1152)) (q (w 0x1e9e1768d290de6 0x34a42a5834d160d 0x3dc7cc830e9067 0x1864740813310a2) (w 0x21bc3ff806b1066 0x1a2466b87a7105a 0xd346958cb90cfe 0x1bce3798d290a96))))) (q (q (q (q (w 0x11e43ec818b0b05 0x1fcc5f387a788c2 0x218c42b83c3115e 0xbb4379882110c2) (w 0x1b62379cd290a96 0x20b63128e030ce2 0x1b7c430886310ae 0x1bce69482ed0de6)) (q (w 0x20ce41789471055 0x158c5888fcd1739 0x38145dd838d1c6e 0x210444a81a11bd2) (w 0x1184283857e907f 0x3d5469a87fd030e 0x152c358883f0c4a 0x1bcc1e188330f72))) (q (q (w 0x38a23dccd2905da 0x26040d086271e92 0x21c441b886d052a 0x1bcc17687b91046) (w 0x2de07680b68f73 0x37f42c8839517cd 0x3a1442980b71002 0x2de1e18833112a)) (q (w 0x32341218ed10ff9 0x158c42784251676 0x3d542b28a951a6a 0x2dc14a8eb70c4a) (w 0xbb435883c31066 0x2de3dc8d290de6 0x16f42b18b091f25 0x3e142fb85f5128e)))) (q (q (q (w 0x21b41cac58b0c4a 0xbb405b882310e2 0x1ee64b78e02816f 0x3bca417c82d105d) (w 0x84423681d70032 0x1ac2c88be71422 0x33a22c8c3c31bfa 0x91c3d5483381d6)) (q (w 0x109420a8b3b0e4a 0x164469885631a6a 0xa542b28625152a 0x1c358882f1032) (w 0x8422c8c5930abe 0x90c23e83710166 0x1d5459d8789048e 0x2a5469a84250892))) (q (q (w 0x21c431282950ac6 0x2dc2c985911046 0x1bcc176855f0d62 0x8c0e240b3902e) (w 0x1e247b0847c816f 0x194432985f50eaa 0x1e2478b82108b23 0x112459d87550486)) (q (w 0x158c54a8653084a 0x1b7c75146f38c4a 0x1eae43188010f13 0x206440a83951009) (w 0x10c201439585da 0x11842be482f881a 0x1b342f886250c9e 0x152c65986890a0a)))))) (q (q (q (q (q (w 0x1b7c405483f9032 0x3b9a41fc83f115f 0x17c42d786d304a2 0xa541d482e1152a) (w 0x41c47f786d284a3 0x10141eb841d0c2e 0x3484007807b1b2a 0x14141d48d711cea)) (q (w 0x32cc25e868d0d12 0x324c52048b78a96 0xa5412888b70fde 0x1a241d489191032) (w 0x20fc2a58cb30d1a 0x22de092831084a3 0x94440c82950de5 0x34a41ca8593107e))) (q (q (w 0xbb42af86b1100a 0x2ce40b80b307da 0x152c2af8fa90391 0x1fcc2af8fc902fe) (w 0x6346eb42519256 0x34a412880b285db 0x34a43c4880a84a3 0x195c282870a872b)) (q (w 0x1ff440087f30c4a 0x9466948251072a 0x157c0e48a6f1f11 0x72673b82e10a96) (w 0x2cc0e4817f100d 0x157c7e48d2904a2 0x3d54429417f9016 0x39dc53781c9908e)))) (q (q (q (w 0x20dc7aa8840872b 0x20fe0808fc70de7 0x34ac0738aaf001d 0x2f1c7ff827b1bca) (w 0xe5441f81c90de6 0x284a0e4cd290a96 0xf0c804884f0202 0x72444a886d0c4a)) (q (w 0x6342c041c98abe 0x152c36f8505072b 0x2cc0e48d290de7 0x1e420bfc17f04a2) (w 0x726327837b0bea 0x19f20bfc17f1015 0x162c70286d709ca 0x1e465ad8a6a84a3))) (q (q (w 0x29643c882fd04a1 0x20fe2748e2a84a3 0x251a496c1cb14b9 0x24ac458881909d2) (w 0x20fe41f8946932f 0x94443889998c4a 0x29060c38e9c934f 0x29044208ad9107d)) (q (w 0x2cc4958997134e 0x13a42dd483f9a52 0x38ac36c84e98ce2 0x20fc49588950c4a) (w 0x6cc3fa483f9a52 0x1ff42a586db04a2 0x6cc4cc88008367 0x6ce694883f0ffa))))) (q (q (q (q (w 0x1faa128c6db063d 0x380218fcd291256 0x40c525814d01ca 0x21060c3883f822a) (w 0x362c0a449978a0e 0x33840e449999496 0x61c51385630796 0x214c31289470c4e)) (q (w 0x152c2838201132e 0x265c420884e932f 0x36ec54a48418a0e 0x62c3e7829906da) (w 0x22a434e857f02e2 0x158c1e581c908c2 0x8044a38627144e 0x195c28286250a96))) (q (q (w 0x21043fe88010c4a 0x5fc05981b3063e 0x3df475741b39a52 0x124c20e41c98202) (w 0x1394098431f890e 0x2b5434e82e30cfa 0x2d1c196832f0da2 0xb8e2c5836f06d6)) (q (w 0x160c24b82510839 0x158c171817111ee 0x1b6c2a583650aca 0x3a0c4c6425185c2) (w 0x2d4a171c84704f6 0x40dc3ea436d80c2 0xb8a32bc8371596 0x1f42171c8471666)))) (q (q (q (w 0x382c1718acb206e 0x9442a586db0cae 0x6cc0bf8d290392 0x1b6c2a58e0f0166) (w 0x3f7a128c8151a52 0x2c241e58591168e 0x251c7aa8563144e 0x157c40c86250c4e)) (q (w 0x2cc40a81c90402 0x5fe0d9825102fe 0x2e62a580b91911 0x223a0d9c5e516c1) (w 0x389436e81c9905a 0x21743fd81b310d6 0x9460bf80b30abe 0x215a171cfc90171))) (q (q (w 0x1e2443143bf877e 0x19c470183be8797 0x6cc1e586250db2 0x157c059817f05c6) (w 0x380c28287f4877f 0x1b7c36c86710eb6 0xefc3f988010c4a 0x2cc2af825105c6)) (q (w 0x1b6c05c425182fe 0xfcc1c786f68173 0x15fc23084131c62 0x28cc1638c4d0786) (w 0x22a2171c335169e 0x21c431283bf89d2 0x61c173905705c6 0x532171c8b1058e))))))))) (q (q (q (q (q (q (q (q (w 0x35842558a6b01ee 0xfe41f980510712 0x152c1e1857f08c2 0x20fc42343cb8a0e) (w 0x152c17181870796 0x2e412881b30a0e 0x946059817f1a52 0xa443aa85fd1529)) (q (w 0x77e0ef8e450e62 0x1a3425e906d01e1 0x14142f28cb31232 0x1ee43fa42e38a96) (w 0x944400862505c6 0x5fc0598d290172 0x724435425185c2 0x1fec41d81b30ba2))) (q (q (w 0x157c059817f04a2 0x20b447f806e8393 0x335a037c79101ee 0x20dc47d81b91b66) (w 0x1bc416909085c7 0x1c28381b305c6 0x72405c854b04a2 0x242a037c0b302fe)) (q (w 0x1a3484b41b38dbe 0x20b440042e39966 0x39c1a888e68797 0x13a66bb827b1b82) (w 0x6e417183cb0fe9 0x152c05c806f0fde 0x5fc05982510392 0x20b41f1886280df)))) (q (q (q (w 0x72669480b91cee 0x94622081bb05c5 0x29bc42385051d65 0x2ccc0f688b68797) (w 0x12f40da81bb001e 0x32cc17186830d22 0x39dc1e58857108a 0x726694854b0392)) (q (w 0x21121e5c1b32015 0x3abc1e5883509d2 0x724694854b0786 0x215c0dc82e28797) (w 0x94441b43e3906a 0x7241e583e30366 0x1bc694854b025a 0x415a0d9c0b302fe))) (q (q (w 0x25bc2de41c98592 0x77e31281c903be 0x8a4144901f1d25 0x158c1e481df04a3) (w 0x18947ee8a3d0c4a 0x8043588e771032 0x5fc69480b90b26 0x77e03781b30166)) (q (w 0x20dc3ea849f080d 0x6e4171880c8793 0xef402881730792 0xefc50981330262) (w 0x77c40c8625105a 0x5fc69480b90a96 0x1be03781b30166 0xb1418040b3902e))))) (q (q (q (q (w 0x5fe1ab89e68173 0x1a441c48bf305ed 0x1b4c46484e10be2 0x157c0f141b381da) (w 0x37320efcd290166 0x78e34686830bbe 0x293c3ec818715b5 0x4b442b909f0f56)) (q (w 0x141c0768c690712 0x335c3448d2b1042 0xb8e69481df0a96 0xb8c1d1907d0f79) (w 0x2cc42f81b312da 0x1a0c28380ed18d2 0x1a2469584bb0d1a 0x34a40ef854b19ae))) (q (q (w 0xb8e4958d288367 0xd5e1968a0b0afd 0xac61582f70f5a 0x1a0c07685070012) (w 0x335c25d868d0d22 0x10bc1ab43bf8bde 0xefc62183b90da6 0x3b46348c8d0166)) (q (w 0x152c66b86890a0e 0xb8c0d98d2903be 0xb8e19683688367 0xd5e3698afb05ed) (w 0xd5c3de907d12d9 0x6cc1d1892b06af 0x1a24348868d0976 0x3b466b8c690d06)))) (q (q (q (w 0x77c2a580b30a0e 0xefe3f581b39a52 0xf263f589b91c0d 0x327c7bc43cb8366) (w 0x101e16a8a5687c7 0x1b6c1e58809203a 0x34a40ef854b0166 0x187c6fa84de8797)) (q (w 0x34ac36a82550d12 0x152c36f834d17ba 0x2a8c4c6442f9016 0x152c5e0880a8883) (w 0x1102274cd2903be 0x3a04406444192da 0x31c13381e48b23 0x284437b86fb0e6e))) (q (q (w 0x206414a856517de 0x1ac09980fb102a 0x20142c8880d1eb2 0x16cc1e584e90fd6) (w 0xd5a063c1b30166 0x1a4434684bb0746 0x2acc63486830d12 0x2c721abc5050a96)) (q (w 0x2fda1d1c6db0a0a 0xe8c09b80511552 0x1b6c6eb8171077e 0x14140ef854b0166) (w 0x1f421d1cd29018e 0x229c0b881731e36 0x202403b87d0877f 0x4c403280f717ee)))))) (q (q (q (q (q (w 0x419c3e84077826e 0x1dc0b98bf71012 0x1fac1ab83bf100a 0x77c2a580b30746) (w 0x34a406385050366 0x61c643407789d2 0x300c63483b1001e 0x34a428380ed1b56)) (q (w 0xa32063c07703be 0x157c06387f31fa6 0x31e03b81df1a52 0x2520d9c2352039) (w 0x37440ca8e530086 0x202c14682bb1fee 0x1b6c70581b31382 0x34a42a580b30bba))) (q (q (w 0x31c096807703be 0x34a40ef842f012b 0x214c50c87d68367 0x174c1de8eaf108e) (w 0x23bc4c6837f04f2 0x654355861d1382 0x2b3436a8e5515fa 0x3ff41a6828d1a56)) (q (w 0x34a42a580b30dbe 0x3bf211ac07703be 0xfc4422828d824a 0x8d442b8863001e) (w 0x2540d980e701de 0x77c05985b3018e 0x41a204ac0770402 0x31e2ef86db093a)))) (q (q (q (w 0x102c2428d7b1285 0xf740f8807d0b9a 0x39c077800f0367 0x177c28280c706ae) (w 0x34a42a580b3012a 0x35fa04ac07703be 0x177480e90690916 0x138c36d854b1c16)) (q (w 0x1dc0ef8d290166 0xd5e1968a0a846b 0xec400782f3190e 0x36ac6018c690d22) (w 0x1fac2a5850719ae 0x34a40ef8077012a 0xe8c07687ea8747 0xa4431943a383be))) (q (q (w 0x1ce41b4873b0f8e 0xbcc0f0832d0e62 0xec16282cd04ce 0xc141808e2b0aca) (w 0x2cc2d981011d5e 0x25403b820103be 0x1a5c75a40958746 0x27044048b330763)) (q (w 0x20221dfc3510692 0x2cc04a83bf1766 0x203204ac07703be 0xefe2d9881907e2) (w 0xefc5fb828d1011 0x2cc11a83a3012a 0x25603b820103be 0x141455981e30f79))))) (q (q (q (q (w 0x3c06381b283c7 0x152c0f180e701de 0x1dc04a85050bbe 0x1de69480b303be) (w 0x1a2c3488cf10da5 0xd347ce82f9012b 0x1b4c2d382f6818f 0x2f342d386d28367)) (q (w 0x3c20e81f712da 0x12f425d83af076a 0x31a434186890d22 0x141c0768cd7018e) (w 0xb842a5858f0d62 0xbe404a82f2818f 0x208474087f2812b 0x185c30c908083c7))) (q (q (w 0x78c36f834d0daa 0x34a40ef80c70a96 0x5aa0f1c0b300ee 0x5c41da84df01be) (w 0x47c0928135001e 0x29c7bc836301ee 0x2114035869705aa 0xd341a4896d1042)) (q (w 0x152c2c784e317b6 0x2cc03b80c71e6e 0x77c17081e30d62 0xed42d740a79a52) (w 0x34a445780a682d7 0x329c1ad8440814f 0x207c34b82d5179e 0x41fc11b42359042)))) (q (q (q (w 0x1aac35486170c32 0xd3469586d50cfe 0x25b451c428d8b1e 0xb5409980f71ef2) (w 0xa343f9884500d6 0x1b042d74235846a 0xc32146cd911086 0x1a5c16a81f9024a)) (q (w 0x8d436f8845001e 0x152c05380e701de 0x1dc69481df018e 0x2632053c1e30166) (w 0x1864007841d03ee 0x1aa407380ef0c2e 0x34ac5ed86d50cfe 0x29c42b86df069a))) (q (q (w 0x2cc03b858f03be 0x25b2053cd290a96 0x2c640d9800f03ee 0x1a4425e84bb076a) (w 0x335c63486830d12 0x152c2c7850701da 0x182c809904c818f 0x6ce2c78c890baa)) (q (w 0x6ca0f1d063014d 0xcb44b681e30db6 0x77c2a580770166 0x77c2a580951a52) (w 0x4ca04ac0771a52 0x70c0b541b381ee 0x207c16a83e282d7 0x7de153800e83c7))))))) (q (q (q (q (q (q (w 0x327c4fa8bfb001d 0xb5411b86ab06c2 0x163c40f81e30d2e 0x7da0f1c0b300ee) (w 0x417c39886ef0192 0x7de3f885b304be 0x1b4c2f885a51609 0x72c0fb82370d56)) (q (w 0x844105806300b2 0x1fc414a869705aa 0x3574059858f1002 0x70c0f181990a96) (w 0x78e0ef8077037e 0x2cc03b80c70791 0x20220fbcd2903be 0x77c059896d080e))) (q (q (w 0x28e41468310846b 0x1a5c16a81f9024a 0x163c3f881e3001e 0x8d46ae80ef01ce) (w 0x77c063809503ee 0x1dc2a580a70166 0xb5418640a79a52 0x2fdc40481f90d2e)) (q (w 0x2014035813301ee 0x77c04a81f7014e 0x40ba04ac80d0166 0x12ec0078b1903e2) (w 0x2acc6348683097a 0x3b42ec8edb0b1e 0x9bc11040a78a0e 0x270411b8a6d114a)))) (q (q (q (w 0x1a1416c82d7001e 0x17641ff87ea818f 0x29c6bb81e39012 0x1dc04a81df1a52) (w 0x1a5c34941f78166 0x31c2d586c503c6 0x163c2ec8a030372 0x31c6e081e2818f)) (q (w 0x2dcc76d81f709a2 0x2540ef80a70bb2 0x25605980771a52 0x3c6ca83dd0805) (w 0x14145528d7101ce 0x77c0e18d290a96 0x175c2d490510c32 0x163c04a89bf0752))) (q (q (w 0xa7203bc0b300ee 0x62c6ad40959746 0x3f442cd8210814f 0x2ce23a829515ea) (w 0xb92063c1790fa1 0x1cc40d4873b065e 0x41473481e11c72 0xb1c4bc8b4f0602)) (q (w 0x77e0778a8a820b 0x2caa0f1c5330d79 0x13e427641f7819e 0x130427842358972) (w 0x6ce0d984f6851b 0x3a153c635156d 0x257426443a3985a 0xf26009820a877f))))) (q (q (q (q (w 0x316a1e5c1cd1e39 0x150c2bf43e38be2 0x138441984d887e3 0x225c3e68872880f) (w 0x1812217c89110fe 0x1340fd44418852 0x2ab2268c5cb0b92 0x137e5608a431502)) (q (w 0x1c274c077101d 0x16964ab88868b23 0x10046a38f2f1ed9 0xff66f084ef07fa) (w 0xff442d85a50fbd 0x5c42c8849d2046 0x554196857d0316 0x6340ab835302b6))) (q (q (w 0x1b4436682590b02 0x8da1a9c6a90a8a 0x13bc34a8ed304fa 0x196c408841b1a8e) (w 0x5741a984a70cc2 0x106c0ab815b02be 0x16040c585910832 0x1b3436882590afa)) (q (w 0x20420adc6a90a8a 0x56e2c8815b1b1e 0x57642c807710b5 0x57e09a8c1907f1) (w 0xc403082c71df5 0x9f6098813705ce 0x203a1a9c4e91021 0xff60ad835309f2)))) (q (q (q (w 0x1c0ad85011021 0x1c408457d87fa 0x169e01881368b4b 0x39722e8c5a507f9) (w 0xfca2f7c18d06ba 0x215c4c788630f4e 0x2bfa2f7c6130bde 0xcb41a78835131e)) (q (w 0xfca2f7c5ef0daa 0x29e57f87d5014e 0x40dc05383911029 0x1fbc77a87fc814f) (w 0x29e1de880d014e 0x27642328bff1205 0xcbc40c88151d26 0x26ac65e883c8bfb))) (q (q (w 0x18742fe880c8c3b 0xcb436a85f10c26 0x106428985ef014e 0xef40ad84ff0a8a) (w 0x1a6425f812909ee 0x29e11c857d07fa 0x8dc0538c6b1c69 0x151435484191cd6)) (q (w 0x29e2e88d8f02ae 0x20420abc3630615 0x9c42bec0070252 0x2a6a2e8c3fd014e) (w 0x1b442e88e67031a 0x15141fe80a70afa 0x1a6440840a78d52 0x29e1fe8007014e)))))) (q (q (q (q (q (w 0xff6309834f0da9 0xe02053c6df014d 0x2f3c1a681bf1f32 0x19fc0698a5e8ba3) (w 0xb0c4d08309060e 0x6fc7cc837f201a 0x9c16a834d0dbe 0xb0e5308bc7179e)) (q (w 0x13b2079ce4f01e5 0xd3c05b45ef87a6 0x185c22186d5158a 0x2de36f8491074a) (w 0x13e47378e4f1689 0x2044248c6990972 0x2ad2274c4e9101e 0x2f2a1b9c373124a))) (q (q (w 0x3d3436c45fd8722 0x187e22c866a8c3b 0x13a2313c8390839 0x13fc2f746578b4a) (w 0xe9c72783a28bdf 0xe9e27f848507a6 0x13a4261857701e5 0x268a079c65714de)) (q (w 0x13344d585778342 0x13a40798805102a 0x1fba079c52914de 0x196e3f687fd126a) (w 0x20dc5b7818d1ab5 0x3cc5e0865b126a 0x205436f8a6f09d2 0x132c2f8897a8cb7)))) (q (q (q (w 0xe4457f832d0daa 0x2074411882b0d83 0x2f0427486df0cb6 0x174a079ca6f01e6) (w 0x208a32dc58f20ee 0x1b3609b89e112ca 0x269445e81571569 0x6341ae812902d2)) (q (w 0x195c34c80a70dbe 0x3cc161880682af 0x2cdc10740f394de 0x5a613f82fb0266) (w 0xe0c0b4862712c9 0x19ec25882e7065a 0xd744d1819f0992 0x29c36f88050252))) (q (q (w 0x55c2a685290cae 0x3cc274800714de 0x5c40ca86cc81e7 0x3ce53787eb01e6) (w 0x3b8205bc54d016d 0x13fc80185ef0a52 0xb0c05b8169883a 0x1a6453780a70dbe)) (q (w 0x2de27480f30cae 0x2ed43f189350fa9 0x5a42a68bc10bd6 0xd940b88195016e) (w 0x1a6453780a70dbe 0x2de274865701e6 0x10740b4c4ff18c1 0x29c36f80b7147e))))) (q (q (q (q (w 0x1c2c32b80f309fe 0x2de32b80f309fe 0x28fc2858c610839 0x64c36f80a70a16) (w 0x29fc44140a7816e 0x11e40348a4d0722 0x209c44387df10d2 0x298452a80a7000e)) (q (w 0x2dc0c986df05a2 0xb442e88aee81e7 0xb0e05b81930dbe 0x1f7463b890110f5) (w 0x219c43e8825154e 0x3cc43a44e9800e 0xb4453082c309d2 0x55c2a58a550dbe))) (q (q (w 0x15a405b8193014e 0x5245258c6c81e7 0xb0c0798501023a 0x55c2a582d114c2) (w 0x1b7c05b8193014e 0x13b434685d2814f 0x1a3427640b78d2a 0x16144568ecc81e7)) (q (w 0x15342a281930dbe 0x14040c985810a02 0x56c20e41578dbe 0x2c92161c6df09fe) (w 0x2d3427a44e98cfe 0xcc471845d182d2 0xd3c46145eb8672 0x189e1ae88da8bdf)))) (q (q (q (w 0x195e35583471ae9 0x13c2355c33b2051 0x27b2366c67f0d12 0x1afa385c1c314f2) (w 0x54579475b8be2 0x4dc26684c90062 0xd42df47898262 0x1e9e5f081350066)) (q (w 0x130416e812301c1 0x1a1434884ec81c3 0x1eb62b28e588f57 0x1c42447b98ac6) (w 0x1c42d47bd9096 0x29fa3f1c15d0fab 0x1eec30447ef88f2 0x11c459147f18e8a))) (q (q (w 0x207e16d8c14903b 0x66433a83e30b61 0xf8e19b82eb05ce 0x20ae003807710ed) (w 0x20ce1e687730e7d 0x6745dd823f0415 0x20de19b8368906b 0x108a41dc60b1939)) (q (w 0x232c2b34423884e 0x314c1e083f2907b 0x210630b85ae907f 0x1322421c3371931) (w 0x1d7c19f48a58962 0x116c0b348a79bce 0x59a457c4ef04ee 0x2e8c14d415982b2)))))))) (q (q (q (q (q (q (q (w 0xe2c2fc889e916f 0x16f462285ba913f 0x6a45068dec917b 0x232e0c685849193) (w 0x160246dc4310b01 0x17c44c248e78a86 0x1ace34f86b291ef 0xc4247fc0330265)) (q (w 0x240634c812906ba 0x227a485c5011d99 0x13e426e489f8a6e 0x172413a86409233) (w 0x1a7c4f849258b9e 0x250e3b988bc9257 0x13e426c49578efe 0x25be2f987ae92bb))) (q (q (w 0x10724c6c1870151 0x163c1ef86930a4a 0x268616a8a8a932f 0x269637e84bd064d) (w 0x13724b5cdcf12d5 0x1cc00749a781d6 0x235426349ab80fe 0xa9e1ef82a691ab)) (q (w 0x33a24dcc02b20d5 0x18342d449c18752 0x27064e08cf293c3 0x13ba4f3c295106d) (w 0x1ac5bb49f188b2 0x15c01b81349407 0x2836035815e9417 0x284e34a83df09d9)))) (q (q (q (w 0x3dfa513cc5f1371 0x239c20e4a398a92 0x2792473ca451472 0x163c50749e580ae) (w 0x28fe25e8c2e947b 0x11fa520c3330795 0x1b8a23fc5730892 0x10841d04a45982a)) (q (w 0x295e2328fda94ab 0x269a52cc3d91f15 0x39c26d49a78756 0xd346994a5f897a) (w 0x8f411d82ea94c3 0x9c06b800e94d7 0x14cc38b8572804f 0x1c5e30a8faa81af))) (q (q (w 0x33fa537c11109e5 0x18ac7b94a81875e 0x2a7c5e189569537 0x250e4a1873e92af) (w 0x1252551c129176d 0x240784aa59672 0x2ab62b6836e954f 0x239a557c53115e5)) (q (w 0x8ec5dd48e789f2 0xf2a559c5f7152a 0x207c1bf4ab7859a 0x2b0614b8e94903f) (w 0x4032562c28f0ca9 0x13c2566c2a9156a 0x36c3494ad581a6 0x2b5426d851f092a))))) (q (q (q (q (w 0x36e2c786950972 0x3dd2153c695054d 0x2c06d4ad58c1a 0x4a434c84f681b7) (w 0x18402b899e95af 0x2b6e34c8c7a95b3 0x1552577c4310aa9 0x1216218841d090a)) (q (w 0x424a57dc0a102cd 0x29c46274afd8ece 0x1b4c32c86d0960b 0x19663468ce30d12) (w 0x16ea566c6dd1599 0x12ac33b84ed077a 0x175c13a85ce960f 0x190434a83d90b1e))) (q (q (w 0x21c631463d8c7a 0xc6e166831a9623 0x1d824abc55b12ad 0xe2c4f142b38566) (w 0xa9e2ea82a693c7 0xfcc1fd803507a1 0x4c2b08af2963b 0x2c961f28ce69647)) (q (w 0x1a6416e81230619 0x2ae60758ab8966b 0x19a259bc69509e1 0x152420e4b398bc6) (w 0x168e12085a2968b 0x149a553c00d154d 0xdba293c4d91d5a 0x5d46864b47847a)))) (q (q (q (w 0x2d4e1da8be2969b 0x18721f0c12707c1 0x9e43204b5b8c4a 0x2dd60c28dd496e7) (w 0x96012843b076d 0xe442f9897b1cc9 0x6c01f800e8877 0x45c462497b81a6)) (q (w 0xc74125826c96ef 0x2e76478813684db 0x34d410786231cf1 0x35cc2214ba3852a) (w 0xe7600a839c8887 0x180e37a87b50c05 0x14ea217c42f1139 0x3e5a29dc5410822))) (q (q (w 0x26f21eec69707ba 0x163c0df85ab04b2 0x163c0df8d6f0bae 0x2ed613c83108a83) (w 0x28d634b81f5146a 0x2a4218ec31d1765 0x36606c831d01ba 0xc945d980d31521)) (q (w 0x1a5c06c86930642 0x150206cc2d50b1e 0x16ac12c82f701ce 0x163c0fa8237037e) (w 0x2e06c800b05aa 0x2c16a80d30619 0x96417b400b8d2e 0x28d206ec1bf0b56)))))) (q (q (q (q (q (w 0x2c06e8237023e 0x2e16a858f01b2 0x70c7f98d991515 0xf747f9800e81b3) (w 0xc7606b890284b3 0x150400781251f4d 0x2c16a858f01b2 0x36641ee800e81b3)) (q (w 0x6fc06e85ad0052 0xf7600582d50b1e 0x12ec58c89e10839 0x12c18883250d26) (w 0x8dc16a85c707ce 0x3642c78af1192e 0x3cba2a0c6350d2e 0x27b400745c783f2))) (q (q (w 0x171e0fc85c713c3 0x163c00585410b9e 0x27822a0c69701b2 0x172a4f0c00f0386) (w 0x364005858f0b8e 0x28d451745c78d2e 0x27840fc8a0f0096 0x36400582d50b1e)) (q (w 0x9642a040d98b8e 0x2c2c785c701b2 0x163c00589e081b3 0x1a5c1f28f9684b3) (w 0xd2431a86208a83 0xecc17b85ab083a 0x163c007802917d6 0x171c79785ac8b8f)))) (q (q (q (w 0x7d41ee823712b6 0xb5434b85cf0b92 0x3642a082590016 0x1b1431045c78b1e) (w 0x8dc34981f51532 0xbdc20e895b097e 0x16b42d58d990766 0x1a5c1ee800f0386)) (q (w 0x150412c800b05aa 0x171c1ef83d90b1e 0x175440c400b81b2 0x185c35740d98016) (w 0x262212cc419064a 0xecc42043dd897e 0x3a2e3c1c3083a 0xf742e38617966a))) (q (q (w 0x171416a858f0d2e 0x1b161ef83e50016 0xec600585c50761 0x21061d8861b1665) (w 0xece0e183b30b5d 0x130434983250d5d 0x1a5c42083b3001e 0x10641f282d50b1e)) (q (w 0x16ba192c3b10d8a 0x2a2c57680291a66 0x1a5c59a8f6f0386 0x17142ea82d50b1e) (w 0xc9636283250016 0xec616a835d1b01 0x1d4c65584b309d5 0x11b423287630eda))))) (q (q (q (q (w 0x3b445f3801914aa 0x21621d9c2951352 0xef43fb83b30762 0x253c18646c590ea) (w 0x209443386c517be 0x175c16a86970b26 0xc9400585c50bb2 0x2f7c7d88f6e8d8b)) (q (w 0xc942d2484185aa 0x26a443446c58d8a 0x221a4c4c8270ff2 0xc94362887d000e) (w 0x114a192c00b0baa 0x6fc59983110096 0x1faa362c2d50386 0x164c402880d0766))) (q (q (w 0x21041de85d90bae 0x130c34b800b0b8a 0x4ca1d9c0d9064a 0x194413381e5006e) (w 0x16bc3b185f10e5e 0x2f9c0cc801914aa 0x1ac1c48a111da2 0x1fe44348989052a)) (q (w 0x164c17d83b3104e 0x17642eb858f0b66 0x210419284c3077a 0x36400585c50d2e) (w 0x400c8f5a8767 0x1d4c39887630742 0x1b142d7472f8eaa 0x1cbc35085f10d8b)))) (q (q (q (w 0xe245f3846d08ca 0x215c432806b1352 0xecc3f9882102ba 0x164c17d83b101b2) (w 0x17642eb858f0b66 0x2c2e28841077a 0x57619284c30d2e 0x5ac28f843d0839)) (q (w 0x96436243b196a6 0x1bf46af8997075e 0x1a4c1d8800f0246 0xf941ef84b917ee) (w 0x1a5c2e2832502ba 0x57600582d50b1e 0x57412cc12309ed 0x34ca192c6970972))) (q (q (w 0x5ac17b86c3087a 0x13da1d7cb530386 0xeba1d8c6970256 0xc9400743af81de) (w 0x12e434983b1075e 0x175416a858f0d2e 0xbda192c15d0016 0x2ed21d7c1bf06a2)) (q (w 0x1a5c11b865b03ea 0x1aba1d8c15d05aa 0x269429283b1075e 0x27d407382d50dfa) (w 0x196a1d7c58f0d2e 0xd144ea83b1951a 0xb5434b8bb313ba 0x47c1d743b382ba))))))) (q (q (q (q (w 0x10f62a786d2875f 0x1716413899b110d 0x3e644ea81bf1379 0x1f8c47188648cb7) (w 0x238c40d46c38c46 0x1ccc0f285c48d8b 0x221c68f806b04a2 0x1b1403b882710d2)) (q (w 0x238c58486d90d4a 0x196c3618b73088a 0x16cc2c982fb04f2 0x188c01785d50bb2) (w 0x163c34b81f90ba6 0x2c2eb832502ba 0x200a0f2c2d520f6 0x7943fc807711c6))) (q (q (w 0x7e42e98623064a 0x79634b858f02ba 0x794128c1191505 0x3bc4d041e585aa) (w 0x7961d781e5001e 0xb5483d8a8d0cb5 0x163c34b81f90ba6 0x9c432d427982ba)) (q (w 0xec2192c6971522 0x2bb41a289d50696 0x9e419280d3001e 0x57416a86970766) (w 0xc960958a8284f3 0x1a4c19385250d5d 0x1a5c40884c101c2 0x3862c7800705aa)))) (w 0xb545ef8251001d 0xb5417182f684a3 0x2e3852a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(5,1044962122512392373),(18,116561655931021),(19,98417364869254),(39,609136323133350497794323972231),(55,1139537163856961623),(59,16980287575),(65,7969916788280344584325),(69,418877101442629640),(70,70125630574459423940616337),(74,33852062992223840661471248),(77,10805051408),(79,1139537711398584407),(83,139103321989303),(84,113810192146567),(85,1040455223679312073),(86,62266690256615718287179910),(89,34155881083305463906639880),(91,8781690629361354981542),(92,12012937238),(99,79171347292193),(107,563003285440143392),(108,1040457420286369904),(109,69823915677937673894011027),(110,70126147164347284642439316),(111,14161494171),(112,623991603715347447390516961365),(121,1108010317400170694),(129,1013428675696337044),(130,252570296601189078507450646568),(131,74357793388417197140197542),(161,8265100717857529208985),(169,7748474781954932375699),(171,1139534415212847257),(172,8043618173639053164686),(173,1153060607929049304),(174,1040457421360128181),(175,609131486839204220631032995848),(176,7674638251220450508936),(177,55530236583941),(178,7010483406423381401742),(180,9445746393866841956512),(181,8707894651364685815941),(191,9224241334949502181530),(200,1013430875927552145),(209,454917444138770437),(217,9076766473646992728072),(228,4362559541),(231,88255274419397643854831620),(239,1031441424804364421),(241,563017030140862524),(242,1040457422299652277),(251,3173213809135472132100),(266,1080973868241920017),(279,220455974060076),(282,1108009217821417670),(290,12953329760),(296,8523427186985942589586),(300,9076766473646994022547),(306,30239925592079),(310,12819341489),(312,1107986125795221654),(315,7600779218981177393286),(316,1040457420957474997),(317,959367338091946117),(318,3173168776439746789401),(321,14905424110857367175174),(326,1108004270018576531),(339,1085494519158989007),(345,571986635831251618216702820497),(347,77380144848956864553394321),(353,76472860093845647872565441),(360,9445872482560169549984),(361,563000534983155748),(369,55315034707395677933543465),(374,77380144799410671918325953),(385,9076870067983295496291),(387,104465886920854),(391,1107989974220185750),(397,549472143847907354),(398,2535541388028047405901083754987552),(399,132505782591689),(402,1040449723704950919),(404,563017031214342189),(405,391843407506776071),(414,1040457421158686884),(416,4575067281746565644332),(417,8412530502476195242009),(425,16980295764),(427,12684894273),(438,454903699236659205),(441,76471679385118693416771734),(444,309519165997522238921828179974),(445,62127776063527),(458,1153045214430691521),(460,1139543209829392537),(462,11953868503918762827785),(465,70125667467947571359662214),(467,8560302678328783478967),(477,574473094970082798742581878982),(479,50583239622709),(484,216195324652363781),(485,17531453724441157293981700),(494,9335160511064878801074),(496,1108003719927685255),(497,8560320682276428455989),(503,8188207151),(504,8302021240249244057760),(510,9445872508950931841197),(511,1044962112981884953),(515,4706086071084070274140598082797721),(521,1819489987679658030),(522,224306412503116),(529,51132458672198),(535,623962887852995544361357443144),(541,563012082606973001),(542,9335178530960543686844),(543,66800826099900788803485832),(544,13429734148748914237484),(545,4787215711312213236697871265726632),(549,62129655373872),(553,100615448477828),(559,1085494518219399313),(569,563003284902903825),(575,831929559901807477600748306448),(578,1135028616763678921),(584,1139534415213011127),(586,1040450275608019076),(588,123709689569425),(598,7084410011351044702356),(603,14351972260597132320786),(616,609138438975003871658447847592),(623,9445818456957498335392),(628,1130522268155822230),(631,118761685827734),(634,1013428127551529110),(647,68725584339004),(652,441403896880578610),(657,7969961801733610045575),(659,619036518643415740970549026950),(669,1567320846489067604),(671,558497486722416716),(672,8560329705974398378119),(681,138553499295956),(683,33853944789819433645621292),(699,454914145603985449),(702,12282159189),(710,213861857525859),(712,2072663),(714,79169199546393),(721,486444289657118765),(722,1753173),(723,17593863954439),(739,76473007717344430653874309),(742,1071984270166769830),(744,9445746393866841956377),(757,4612077873380773568558),(759,139101174489277),(766,486445391383535689),(769,37480832969673354212917292),(779,968374536339767428),(782,7382818854),(783,77380144848943670346965168),(787,968380035039117462),(788,508963389318815791),(798,8855513641600037798089),(811,9334921800491271078035),(812,5132046386949029094871831582154940),(813,8449478085502700003502),(814,35737685041184),(818,77380144848956864553672879),(845,8993669139),(848,8389492827),(853,562979093835259945),(857,68727060570172),(858,495452588557656105),(859,563009883046584356),(864,77380587498685013277876277),(870,138003206561942),(885,213856219611140),(886,869298094457880736),(887,216055242866692),(888,1787951593732325385),(889,1139534415078695105),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(896,3252489),(897,3318025),(898,3350793),(899,3219725),(900,68727060570165),(901,8560320691626036068485),(903,3252503),(905,1153060608666992819),(906,3350807),(907,77380144830927622167199917),(908,33853944789827131569438764),(909,3350811),(913,3318049),(914,3350817),(916,3252517),(918,3350821),(921,3252519),(922,3285287),(924,3350823),(925,216057927548972),(926,77380587521266241454547104),(927,217707194990636),(928,9335137974922853712048),(929,222105241501740),(930,224854020571180),(934,3285297),(936,3350833),(937,213861052039244),(938,216060075294796),(939,220458121805900),(941,130300517253180),(943,3350845),(944,1040435979809554582),(946,33853944789827131770781740),(947,3252549),(948,110621214004751793209745468),(949,3318085),(951,3187015),(953,3252551),(954,3285319),(955,3318087),(957,222657145061452),(958,14942268070955837972498),(959,217709342736460),(960,14757800630218742456338),(961,15052948535398095282194),(962,218259904036963),(964,3394583758416938008601),(965,3318097),(966,224307217989731),(967,216060880781411),(968,463918595274366998),(969,3187055),(972,3763586205431351590988),(973,3318109),(978,3318111),(979,3800484196624749502471),(981,118761685827763),(982,3542193746401441775692),(983,59380406329385),(984,486444289657053225),(985,8892371098750474723463),(987,959377234770149510),(988,432396697357418572),(990,117661972742198),(991,33854018585804027250196524),(992,3006759),(993,138542827675701),(996,2213848004917117108228),(997,2213848004917117394950),(998,8892362091552025682056),(1002,117660629770304),(1015,72543998542330374161506321),(1016,37480722248663321169739820),(1038,508967237811183693),(1039,77380144655278989490184371),(1044,11878801468),(1045,139103254085719),(1046,62129319895113),(1047,8560262142083443753095),(1049,212949263467218826628199448582),(1050,463926289976598566),(1051,68723839246384),(1052,932349587208978577),(1053,1139543212379906212),(1054,432395048022818892),(1055,463924642991120452),(1057,563003285440045109),(1103,563012081533165641),(1104,4026982453),(1105,105559626096665),(1106,6174711827),(1107,2515258979331090100191407926362156),(1108,8188207207),(1109,8412530547011919970441),(1110,119860794851527),(1111,65289927079802283383455878),(1112,3691421718),(1113,10773348932546904498180),(1114,8389361724),(1115,19344953156848290564997136),(1116,10268893316),(1117,7969952822025367494789),(1118,98531513046213137300832328),(1119,1134995625105686592),(1120,1013428673683046536),(1121,12953575596),(1122,972883632652992648),(1123,60480052568134),(1124,59380406329349),(1125,1153045214162190529),(1126,9335065932172424085664),(1127,977365238222061640),(1128,977365238222078024),(1129,7969682573058013659200),(1130,3726656680789191196708),(1131,8707894651363880632489),(1132,74357498236005668642955430),(1133,9445746394416732020896),(1134,8523368657784919367830),(1135,3691421732),(1136,8302007727800893153481),(1137,1024110),(1138,972895730502148231),(1139,9445818456958974992544),(1140,84122639433780),(1141,135802303979668),(1142,25993934493259411985842180),(1143,106115355779241),(1144,30240126607365),(1145,10805780576),(1146,76473450434699699231654041),(1147,15905824860),(1148,68725651497020),(1149,7379386762146062336052),(1150,9445872508951536042172),(1151,21442154643463),(1152,968380035039117478),(1153,3320765255823988736044),(1154,117110606307475),(1155,9445818439365111021737),(1156,968384434159108228),(1157,123709488152729),(1158,12214247460),(1159,990910129817165977),(1160,67074571862063),(1161,761196308224704647),(1162,88255274419400942389862404),(1163,1107989974219931795),(1164,8302003224201265709204),(1165,62127776047141),(1166,8560262140434176327816),(1167,105015844151461),(1168,9445872508950931939516),(1169,9076770979996205916295),(1170,74357793388417197140459718),(1171,9297843613625530097688),(1172,118210453495989),(1173,68727060865116),(1174,109412614987874),(1175,7822144650911939199040),(1176,8892375584755768656008),(1177,56631627382820),(1178,9445872497398072647721),(1179,77380587593335931865440464),(1180,116010759012502),(1181,1139531666702352538),(1182,8449514115399096279176),(1183,9445872500154570506445),(1184,5704810547),(1185,2231320101671632306830276930420780),(1186,62129319985222),(1187,62129320009798),(1188,8560158544446727987336),(1189,1157557610485874752),(1190,968374537145335958),(1191,100615582834820),(1192,1040445326731427912),(1193,7969898751338826875025),(1194,121508719468666),(1195,2292184663154737395378114083225632),(1196,8560320698775009566884),(1197,9076816018191838306482),(1198,8302025743299115630788),(1199,201766424133708),(1200,33854018585810625662386222),(1201,108307264643142),(1202,900803498021822473),(1203,2292135137996457148764911801876486),(1204,508963389318750249),(1205,76171182117838041390915780),(1206,139100905971886),(1207,563012082606710825),(1208,32989040255012),(1209,8187682863),(1210,68726255132717),(1211,9335097462319832735945),(1212,3691421734),(1213,10134659209),(1214,486444291267928132),(1215,1107986125795016852),(1216,454892702644117542),(1217,9076653868811292082326),(1218,8389492828),(1219,6644473924),(1221,454910296507981865),(1222,123708950913159),(1223,8412616123095850721344),(1224,8855464076159572877366),(1225,508960090381426720),(1226,563017031214440493),(1228,7969952794534355320966),(1230,8255144021),(1231,218254266122244),(1233,50583239565348),(1235,7969952822025367265413),(1236,328801260268757017),(1237,84122438606985),(1238,68725651284021),(1239,201764276387884),(1240,10133700633),(1241,68723839295520),(1242,8412616117598292582454),(1243,563017029805252677),(1244,990910679572848773),(1245,8892362091551219982469),(1246,103366375415972),(1247,1040457422299799716),(1248,4706086069875033720009534223843460),(1249,508960089106333704),(1250,4169401049959085973529),(1251,1026930671908069381),(1252,436899746289295377),(1253,8254881845),(1254,56628540219439),(1255,68726725247061),(1256,67627213692996),(1257,10804731912),(1258,106115557138606),(1259,563000536661000252),(1260,454910296977907782),(1261,46733808017444),(1262,99517749108884),(1263,900799097895395409),(1264,70126147164364877029589126),(1265,436895898602676297),(1266,328793011515498503),(1267,563012080190791721),(1268,118761685852295),(1269,30240126844950),(1270,8560320698775009263749),(1271,47833453846550),(1272,1076479072627450006),(1273,3726571094801937383449),(1275,131945757810729),(1276,4868332964281059952614886513688712),(1277,69521204526588667880062992),(1278,87970930647182),(1279,118211795673241),(1280,113260906021007),(1281,3800358072196287201305),(1282,9298023809293577765012),(1283,8302025743848468701344),(1284,972895731307806868),(1285,328784215422476295),(1286,609131486839204220631637032985),(1288,328789163828887577),(1289,1040450275608510671),(1290,140750441848977),(1291,1153060604975915181),(1292,508946894765105169),(1293,8892267488468502978696),(1294,1071983720276877513),(1295,972895730301067411),(1296,55531042054180),(1297,900799093062967305),(1298,1031448570488528965),(1299,8302007727800624390277),(1300,1819489987478298665),(1301,1026924081684324520),(1302,1107994922022486151),(1303,131957435981998),(1304,4095641104608263618604),(1305,56630687752199),(1307,8486452634044358377606),(1308,77380144799408472895103136),(1309,7969808689242353901701),(1310,8560329707622524969126),(1311,972894630655205523),(1312,2535452245765937192140834678652932),(1313,1153054008711544992),(1314,9482761484151062741169),(1315,68727060865084),(1316,9076870067985173766183),(1317,972865490711134341),(1318,508946894630821896),(1319,508946894631018513),(1320,436895898266763281),(1321,140750441906321),(1322,11953940565911451246596),(1323,37480869804610860333277257),(1324,72846304040972139433107652),(1325,14832083004),(1326,109408319979558),(1327,990910679572979859),(1328,8855504620655411175605),(1329,1108009217821417622),(1330,103366240837765),(1331,9445872513900143747260),(1332,1080990368634101844),(1333,3557171245),(1334,9076843046387410083975),(1335,74356907868128918665109651),(1336,56631425687559),(1337,7969952822025031950489),(1338,636364051456599911014700556424),(1339,124807187701924),(1340,124806717800596),(1341,968391031027835033),(1342,8892371100950437871782),(1343,594280436058770428981498159121),(1344,8449622214436684669076),(1345,1040432131183132807),(1346,8892344059559316725920),(1347,7674750854956036792455),(1348,1135012671898640556),(1349,1031423832416747653),(1351,9335183005420965167254),(1352,1040435979809628310),(1353,70126220906302428157116551),(1354,62129655570480),(1355,1080943079768596521),(1356,74357830281905344559308966),(1357,309519166071345247860969291820),(1358,56631627399206),(1359,508960089911697440),(1360,1139540462862303355),(1361,1108003720128962743),(1362,127008090284164),(1363,98966248267911),(1364,72846304040972138493051015),(1365,532369531816794499237045960839),(1366,53332555604016),(1367,29319882602904070756810756),(1368,62129655119919),(1369,62129320009773),(1370,139101174472878),(1371,16624611785777595736539140),(1372,7969952822022145908869),(1373,55529364168745),(1374,8855301925678172479529),(1375,30226466255621554296102916),(1376,508929300431577105),(1377,1130533264211607716),(1378,508966136889843753),(1379,9298185943824139460677),(1380,125355601207437),(1381,1139543211977179281),(1382,1139543212245393585),(1383,7969952816526467080339),(1384,117108257235078),(1385,32946549349750620708782124),(1386,1085494519158907076),(1387,118211594469559),(1388,1787969185918369801),(1389,972895731106373785),(1390,1153027620096778393),(1391,9445818456959310561487),(1392,851278742642139177),(1393,10805780496),(1394,77380587593334830742864048),(1395,138004213055654),(1396,4169401060404647960601),(1397,7047444454062500708488),(1398,103366241173637),(1399,1135030266232520913),(1401,3136320334185749331972),(1402,508960089106317320),(1403,68726725288021),(1404,9445602263833748308143),(1405,720660612842135687),(1406,119989577323913041765015622),(1407,46733808074805),(1408,68725651243061),(1409,31131795439656287464644612),(1410,463924641380319239),(1411,9076770979989494227027),(1412,901179),(1413,106115355779217),(1414,50583642480708),(1415,1787959290313760772),(1416,110511187443849),(1417,563003834994483255),(1418,68725651243067),(1419,1837530776884428881),(1420,1031444175731146949),(1421,65289669037080275546341511),(1422,98531217821736868141146180),(1423,155037179535383),(1424,1139540462862303411),(1425,29319587445987841107107846),(1426,8523368657784918950023),(1427,2361457992901419450412),(1428,30224768984008543076139012),(1429,3173083187703512612868),(1430,508942496047636512),(1431,53332421550148),(1432,118207634522244),(1433,12819292332),(1434,118209782268051),(1435,1040450275608510614),(1436,72846562344935913623519401),(1437,37480722248671019093557292),(1438,59929558425677),(1439,1040437629076996246),(1440,745557),(1441,972895730502090884),(1442,1013431426824708302),(1443,35738221912096),(1444,77380144848943670346776751),(1445,1139540462862303419),(1446,436889297707253777),(1447,5838921747),(1448,3691192339),(1450,1026918033095172228),(1451,51132995616845),(1452,4501460462632102674469),(1453,7584145446),(1454,9335178530958864982098),(1455,3136297815087563980804),(1456,76473118411316922678583449),(1457,68725651152941),(1458,4169419068205819101221),(1459,53330676416537),(1460,8254840870),(1461,118210855485512),(1462,56629546901545),(1463,3726625152843020312601),(1464,15089684372816524361732),(1465,131957436039359),(1466,554661822953488520715588255892),(1467,972895729965277320),(1468,9445818439365111021713),(1469,118209782145156),(1470,14905216937577322717223),(1471,139100905013300),(1472,127008023158985),(1473,328785314934104086),(1474,990910129817329812),(1475,40134926139417),(1476,55529699713069),(1477,9298059801247560761369),(1478,118761684787223),(1479,9445818463005818880122),(1480,9076770979996204531737),(1481,3691388975),(1482,62129655570512),(1483,968374535333232772),(1484,33853465129440271045066768),(1485,68726255427661),(1486,247727118711201797),(1487,68725651284027),(1488,563017030409134125),(1489,4990044759108074997808507285479432),(1490,33852284393686771224117264),(1491,490934695480574020),(1492,68726255394893),(1493,1040450275608510665),(1494,22541666271239),(1495,981902929958609095),(1496,3959873574),(1500,4501496501875354517541),(1501,59380540940324),(1502,22542136057861),(1503,3726656680789526233092),(1505,6913015887),(1506,106115557138556),(1508,70126220906306276918108296),(1509,59380540940356),(1510,475422778704764485921533329460),(1512,55531578957860),(1513,247720521641435143),(1514,968378385771675814),(1515,1139543209829376169),(1516,1153027620096893081),(1519,1031424932129742981),(1520,56631627014151),(1521,990910129817288852),(1522,12684107808),(1523,360328107062009881),(1524,3579073716051450904620),(1526,436889300592959505),(1528,1040449725718405270),(1530,968378385771700374),(1531,117110136283270),(1532,1108004270018814102),(1534,68916741670855888258367620),(1535,55531042119757),(1536,118761685434439),(1537,8412688192242479177875),(1538,490947890895298597),(1539,138553499295951),(1540,9445872508951535780027),(1541,9445872513900143411373),(1542,77380587633869974691815598),(1544,27179884620),(1545,26575904844),(1546,132504104681649),(1547,1108003719927218247),(1549,8560329699925943435414),(1550,968391030020956309),(1551,9445687834975312445456),(1552,486444291670548557),(1553,968391031363379333),(1554,562985690770808864),(1555,1040450275608436886),(1556,574473094970082794893887996036),(1558,8560262142083443769477),(1560,463901001410486308),(1561,972895730300018726),(1562,6493974569610130817159),(1563,4787215711312250152694669966196900),(1564,252556090025577527100190015492),(1565,53331616145476),(1566,56631426146377),(1567,67076786708530),(1568,3800421132487614603289),(1571,13466573575556983988228),(1572,277331515718200808123054522372),(1573,391835709717291015),(1574,56628540227631),(1576,2089231806845254059076751080964100),(1577,56631426162767),(1578,114912320364612),(1579,88255311515560969450618884),(1580,55531511914501),(1581,563017030878896181),(1582,1013431426489106636),(1584,9445746394416597770400),(1585,905307647540011140),(1586,7969898762884168753285),(1589,9445872513900143747292),(1591,55531511914569),(1592,454910296508121096),(1593,1108004270019068057),(1594,1108009217821393049),(1595,1139537711398125655),(1596,130298906689604),(1598,7969808679346279424133),(1599,508960090381033489),(1600,972865490711019655),(1601,118757524643975),(1602,84122774061188),(1603,972865490711117959),(1605,8388993063),(1607,6494042131851214160008),(1608,9335178527112722612397),(1610,12684599388),(1611,8892375604550803300525),(1613,1108003719121911891),(1614,1085497268072390820),(1615,12282159236),(1616,9076770979996407218326),(1617,74357424264358147099312296),(1618,7010586989207562256392),(1620,37480832969667857997201445),(1622,1031445275377049801),(1623,8523265060148270514321),(1624,1764713253186938012756388855562244),(1625,8449622216635707965641),(1626,508946894630887441),(1627,557139516457718226752334266516),(1628,9445872506202488479932),(1631,9445818456959042003104),(1632,9445818456958974894240),(1633,1085493418036633764),(1634,9224480049372071608498),(1635,68726054076466),(1636,990910679573217413),(1637,7969952809929397239961),(1638,53330676228118),(1639,66498779337639292866560134),(1640,549493036112338997),(1641,1153045214430691481),(1642,1139534415213011140),(1643,8302025742199402438809),(1644,9445818456959310553289),(1645,9335137992517052792977),(1646,9076883578784056991945),(1647,441397847553171511),(1649,8781695141208057897161),(1650,1085491219885859020),(1652,70126147096801536703266948),(1653,972883632652992660),(1654,307043285955912527111399260236),(1655,7933005268139210096788),(1657,8449581680390569533588),(1658,5132046386948807711423298992128176),(1659,9445746394416597434513),(1660,761192459597692944),(1661,972894631594926228),(1662,53330676359185),(1664,1108004270019068039),(1665,118761685901447),(1666,68723839262773),(1667,1108012516356276359),(1668,9335137996365948010660),(1669,9335137999112780685444),(1671,1801487135586017298),(1672,1139528917520589001),(1674,869298093988085913),(1675,70126220906298579530875015),(1676,463918595274367001),(1677,138003206561927),(1678,8389533799),(1679,119687825511375798970826793),(1680,8449599694788474871961),(1681,968373436022988947),(1682,4612194984565687418948),(1683,8449581680389965119635),(1684,1835095),(1686,8781695141207319584934),(1687,9445746394416664813721),(1689,1135039063399170237),(1690,508967236401635369),(1691,1040449724912705683),(1692,564565947324798962360032346260),(1693,8892362086054467592393),(1694,1062977070777794597),(1695,12684009522),(1696,972895730300821639),(1697,7969961801733610045576),(1698,10256777044790389964818),(1699,1108005919353659542),(1700,62128917061649),(1701,76473450452711899523522708),(1702,72846340934460285912645768),(1703,30240126918697),(1704,1031441426146336915),(1705,7969898751338826875015),(1706,7969898763983680381063),(1707,130299711848496),(1710,9335137994716412084412),(1711,7932955736241568268438),(1713,539807146797449369332682391687),(1714,959366238378950809),(1715,972885831676248197),(1716,1139548160517439581),(1717,100617461989524),(1718,55529028624425),(1724,99516071190662),(1725,131957436039345),(1726,67077793480751),(1730,224307687694414),(1731,71335183677961894102401192),(1732,88859848212345678522023942),(1734,563003285440069692),(1737,119859586490514),(1738,123709689569481),(1740,70126147164364328548991125),(1741,7600914342913118437519),(1743,8043640691637190017166),(1744,563017029805056045),(1746,1013428126947401881),(1748,123705863905344),(1750,100617059352726),(1751,74659729681894429093699748),(1752,118761685573767),(1753,116010624778388),(1754,9335137994716411928752),(1755,8301940157310452310151),(1756,1031442526463664276),(1758,490936345016475718),(1759,12483657775),(1760,1031427681043259561),(1761,2662693),(1762,1031430430090764457),(1763,454916893846347846),(1764,6235720156976914792583),(1765,37783101318059662709833774),(1769,88859848225856477404135430),(1772,954875284611965093),(1773,9335137996365679403184),(1774,8523364151435908554902),(1775,1139534415213011092),(1776,123709488177287),(1777,118210990121095),(1779,1837521980522930254),(1780,463926291520200745),(1782,55528894382085),(1783,463893304023654407),(1785,9224480048822248685746),(1787,9445872508951536099516),(1788,995412079304810661),(1789,47833453633555),(1791,33539064520742),(1792,761192459464155268),(1795,47832447000584),(1796,33852284393686771089858576),(1798,139103322218702),(1800,6644531285),(1801,116560313360519),(1802,508962289807368260),(1803,508962288800735305),(1804,1153045212618424485),(1805,563017029335531597),(1806,88255274414892394825711620),(1807,7969961813278951940243),(1808,8301994206003069091976),(1809,118761685328007),(1811,127008090284179),(1813,7382425622),(1815,14499523692989178331142),(1816,391854952915779628),(1817,4027015221),(1820,30829305680793252013326340),(1821,109412145643655),(1822,348489191385925354324619846342153684394153),(1823,27203967239142594794635270),(1824,68723436593188),(1825,21762140573662811898560516),(1826,17531416839961858464342022),(1827,508967237542551600),(1828,495452587550883862),(1829,508963386433019926),(1830,56628540252207),(1831,118761685704851),(1832,55528894382121),(1833,1044931881915957381),(1835,968389931113570457),(1836,3542193746401240399948),(1837,65289927286993155009855620),(1839,8707908163811694452869),(1840,61026586763311),(1841,7584186447),(1842,55531042127945),(1845,9445872513898734067886),(1846,13503521126143398363185),(1847,1139534415213011077),(1848,279805279438555332391464910852),(1849,8449599694788474642580),(1850,990909029500002437),(1851,47832447229977),(1853,68725986992210),(1854,963883583378350217),(1855,7859218306690127929497),(1856,391853303446970393),(1858,3800484190580187258921),(1859,9076766458802244731033),(1860,499956190131183666),(1861,56628540252201),(1862,463901001410486280),(1863,436899746758729745),(1864,7969961796233165856806),(1865,62129655259183),(1867,8301994206003068993669),(1868,8301994210403799998597),(1869,68723436609589),(1872,954875284611965077),(1874,549493036447842323),(1875,14647264289761727758386),(1877,7969961814378463568008),(1879,47833453879321),(1880,972895729294295190),(1883,56630687752233),(1884,55531914371117),(1885,968361891083747464),(1886,1842007985816510510),(1887,240188478282967622498522669102),(1888,508963388110798895),(1889,3800484189480675614761),(1891,30225285519868054475153412),(1892,68726725238869),(1893,968378385771577497),(1894,118761685827737),(1895,135802303979684),(1896,328789163828871193),(1897,1035941177416278183),(1898,8389492796),(1899,162179173105668),(1900,309518561313305554164793163820),(1902,34156176249234388490338350),(1903,127008694263961),(1904,14160724053),(1905,1035941177416278159),(1906,17531453733450004876681220),(1908,563005485268770889),(1909,27204004159657834113449988),(1910,1567320846489067599),(1911,14647174208971610841094),(1912,277317913642401565425711497232),(1915,8302025743299115614368),(1916,563005484866117705),(1918,1040432131384615062),(1920,436891499951816712),(1921,3726683708984293662752),(1922,1787959290783539204),(1923,18610672678221916912980718385530798089),(1924,8302025743298780012704),(1925,68727060930641),(1926,29017540436006924584230928),(1927,8389091381),(1928,40134926082070),(1929,549493036112338963),(1930,563017030879060045),(1932,360328106927792153),(1935,490945691066671136),(1936,62126769537065),(1937,68726724976693),(1939,62126769537069),(1940,68727060570157),(1941,62129789599789),(1942,4575224926977527496780),(1945,4575224926977527496773),(1946,436895898468458528),(1948,30829748429675369062522886),(1949,558508482644123696),(1950,309519165997571786765207502926),(1951,563017031214809165),(1952,123709488275639),(1953,7584145478),(1954,40133852315655),(1955,508946893221715985),(1956,7584145467),(1957,1040455223410860182),(1958,67627347927078),(1959,4575080794195117850668),(1960,292766964819337257),(1961,508950742452011053),(1963,11207630901),(1964,47831507476487),(1966,7583948848),(1967,68726725025851),(1968,62126769250321),(1970,37936372719621),(1971,382838957232398341),(1973,30226281806193013062418436),(1974,1112516666678870180),(1975,9076694401208206639236),(1976,1035927981732978822),(1977,37782363340203724858834988),(1978,1085497268072390852),(1979,454917993894920229),(1980,1040432131183337622),(1981,499956188252135446),(1984,62127708954665),(1985,9482765964655509372982),(1986,508966138433806377),(1987,4575224925327924543566),(1989,72846304040972138493558980),(1990,1153045214430691361),(1991,7969714099905478312068),(1992,77380587521253595862704288),(1994,441397847553171506),(1996,106115691372716),(1997,9076667379610442629270),(1998,959370086871089305),(1999,62129655373895),(2000,9335137994714801275044),(2001,35737685041193),(2002,490917101146767368),(2006,9335083949869669654692),(2007,7305658333200229924999),(2009,88255274473445787856863236),(2011,132506252427473),(2012,626467786025566774630070681732),(2013,1783487578738401321),(2014,13429788191944442880044),(2015,88859811120687052333850660),(2016,30240126869509),(2017,68726725247027),(2018,77380587593330983257538613),(2020,1157564208629153856),(2021,123314603001751481291939888),(2023,9335083946570597949613),(2024,508966136890007593),(2026,17593863905285),(2027,72846340961463739788607638),(2028,4575080794195117850661),(2033,436889300593090577),(2034,53329065615377),(2035,1736791),(2037,5192905994554511962466671706652840),(2038,62870636653088118829883534),(2040,7416311777694326096007),(2041,8560320698774204096645),(2042,77380587593330981982445756),(2043,8560158547195238596744),(2044,8560329707621518287023),(2045,8523265057399156080806),(2048,247613700556333182251805229060),(2051,10773348929249242054660),(2055,9445872508950931841198),(2056,810731505945059460),(2057,9445818463007429484711),(2058,626473529050466816413817823404),(2059,972878135564640392),(2060,35736879570961),(2061,19647295310230786880356356),(2064,1139543209829441713),(2066,4169401049959085973511),(2067,1819516376227160096),(2069,4706086072897458949499553295024261),(2070,328789163828887559),(2072,74357719601440902302277839),(2074,40134322102289),(2075,40136536694801),(2077,34156249905595844747378692),(2078,508967235126427693),(2079,29140413915141),(2080,83569393803297),(2081,1139536062601142440),(2082,65287897906426778783719557),(2083,1783455692431409196),(2084,74357830277398995616235721),(2085,954878033323925636),(2087,1139543209829146678),(2089,1126020867820241083),(2090,9076622340864987152534),(2092,10133889077),(2093,3557064723),(2094,3726535069854014488582),(2096,70125999545371894375547016),(2098,139103053717710),(2102,70126147164368727669645445),(2103,727939572700690847966047551493),(2105,8449599694789079015577),(2106,53330676514841),(2108,35737282355232),(2113,62126769381408),(2114,141304224686144),(2115,4169419077551936315397),(2116,15089828488003660734473),(2117,436889300391763993),(2118,8449568166842304110745),(2119,981899631423725713),(2124,9335025395928359600324),(2125,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9e2e98b730621 0x3c02881cb009e 0x6640e182110416 0x175416a858f0d2e) (w 0x15f4171815d0016 0x13e06c829501c2 0x2c070c5d91009 0x13e0f2880f009e)) (q (w 0x72c2e9862311c5 0x219c43f87f71422 0x2cea171c2950d2e 0xda412183791682) (w 0x11b42e986230ca2 0x2e8c01b81cb08ca 0x1ac0998a111da2 0x20343f582950d2e))) (q (q (w 0x38c12842e385c6 0x164c171880484a3 0x7940ae85d70b1e 0x94400585d901b2) (w 0x9e4405404f809e 0x9444bf404f809e 0x94601285ae81b3 0x4a4171c5a5101d)) (q (w 0x1a5c06c437983ca 0x130427b40d986f2 0x5740f2837905c6 0x7e419343af8d2e) (w 0xb8c1ee85c7001e 0x17540ae81e506f2 0x163c16a804f0016 0x3eb2193c3af0d2e)))) (q (q (q (w 0x15d436943b1837e 0x186459943b38d9e 0x18ec188896d0766 0x13dc34482d50b86) (w 0xb8c19384ef0d2e 0x5740f2804f06f2 0x2a5c55e43118016 0x302292c965041e)) (q (w 0x1f4a060c0a5091a 0x208c41087ed206e 0x8400d80c10a4a 0x70c30c82f70582) (w 0x7e44b6800f0766 0xc442e981cb03ea 0xb8c27b84ef0d12 0x79413c837901b2))) (q (q (w 0x175c2ea85d902ba 0x163c16a804f0016 0x8619383af0d2e 0x174c0fa85511cd5) (w 0x1ba428884e913e2 0xf7419384170042 0x9e41bc80d905c6 0x175c2ea815d03ca)) (q (w 0x163c16a804f0016 0x1f0c405400b8d2e 0x12ec55384dc8043 0x3061c8897c809f) (w 0x1924228851512c1 0x10ac1b486d904c6 0xcdc45a869f18b6 0x57616d891e81b3))))) (q (q (q (q (w 0x3e420f2c19519ed 0x7d60c6834d0dbe 0x182c7ba8df91075 0x1da4215895e84f3) (w 0x145434f88b50d76 0x238c228869f0d7a 0x182c2f085aa8583 0x1bac2588e648623)) (q (w 0xc9e02b80610e4e 0xde67ae846d1079 0x193a1d7cd470931 0x2e4c4d743b38fe2) (w 0xe3c5d343dd9cda 0x1d0c21186f7130a 0x1aea1c7c6311462 0x149619c8369047e))) (q (q (w 0x13941668e891625 0x2d3c3c88563071e 0x36f21c7ca330786 0x13962118985084a) (w 0x244a037c5b300dd 0x3bc3854575830a 0x170e28288e08afb 0x195a2e2c1290c4d)) (q (w 0x1304537435986b2 0x189e27f8a588bb3 0x196a32bc4b91231 0x1b747fa435b86b6) (w 0x1a4e36e900e8cb7 0x32ba357c67f2029 0x1b8426f46c3822a 0x1b161c888d489bf)))) (q (q (q (w 0x1fba37ec5030291 0xe9456a470b8402 0x172c13584d08e5f 0x1e6433e426b8cd2) (w 0x3b54121897089a3 0x14e44c247698676 0x14e63a987951b96 0xa9c05583a50839)) (q (w 0x8c454446278c4e 0x1e666ca88ca8f2b 0x3cd23e9c00710f1 0x3e6418447e388d6) (w 0x1f563ea88588fdb 0x1fbe2eb83ad0b59 0xc02411c11b001d 0x175c46c4841862a))) (q (q (w 0xbe246ac6950b1e 0x2b0c53348d981d2 0x32e2470c6dd0c16 0x412c13549138db6) (w 0x1a542e481c30372 0x17547ba8c9d0b1e 0x236e46d858484d7 0x292c0a680431cb5)) (q (w 0x45c4858501030e 0x1c03b887a9233 0x259634c885092bf 0x22124becb411079) (w 0x1bc40d495f92be 0x1dc412406f901e 0x29541fb48259062 0x7545ad483187f2)))))) (q (q (q (q (q (w 0x100c21b83ba9313 0x12ec2a18cb2932f 0x26862818c269337 0x28ea4d2cfa31675) (w 0x2324d7cab90d22 0x3654616408d87b2 0x12ec2a18cd693e3 0x2db41de8c3293eb)) (q (w 0x2ae400e8db2941f 0x38c7b74a3381da 0x38fa51ac2d501d2 0x133426484af0962) (w 0x1404711814c9477 0x46c2818d5294b3 0x253616a894c94df 0x31945378e1f001d))) (q (q (w 0x406a546c5031513 0x254420e4a97973a 0x108c36886a915ce 0x2c5c37485730a52) (w 0x107c1e88e6d0c8a 0x1ce43aa87770f8e 0x72c0f087310e6e 0xd046ff8b090ac2)) (q (w 0xcb41b285691036 0x2a5c11e855b0abe 0xdbc5c98ccd01fa 0x16cc0bb907516a2) (w 0x372c29a86b88f8f 0xcc42b083dd1206 0x16cc3e3869f11c6 0xdbc11e855b1726)))) (q (q (q (w 0xf7640b907502ee 0x1334732842b15e5 0x1c546a247c78722 0x19ec25784b1082a) (w 0x4c4844813692a3 0x2ae61458c24952f 0x232e24e84ff1195 0x63c4a94abd8dc2)) (q (w 0x2a5c3b6839c92a7 0x2ea41fd439d826e 0x27bc180438d871a 0x2a5e7b986b893df) (w 0x1a34674801d12b1 0xade30782b69587 0x1eec20a86051d91 0xbb637082ec95ab))) (q (q (w 0x83c2b780b50901 0xf4401c803b026a 0x1dfc3a987730f0e 0x2dbc77c89a9088e) (w 0x1e1e5cd839100d6 0x2ce2573c3df1b49 0x14a447b4af18c1e 0xafc2508a869627)) (q (w 0x2a1e3a28ad4857f 0x2ce6235838b1e31 0x2b1218dc6a70635 0x140c5bb4b538bf6) (w 0x278e33989e296e7 0x326a5bbc55b1b95 0x2e8e4ec8e65077a 0x338a507c1d5141d))))) (q (q (q (q (w 0x1040ff40f381e6 0x2ece03083fa974f 0x2da5dac0fd1e89 0x8fc45b40b78396) (w 0xc1245bc64f0ca6 0x116c7714bb78202 0x29d653a89d49783 0x2f421a80a90949)) (q (w 0x2f60508073018a 0xd345668a2b1829 0x1b6c49b44358576 0x102421988ac894b) (w 0x201a219c5e511ae 0x11342dd48d793aa 0x2f1e6e28806926f 0x201a5e7c49d1c79))) (q (q (w 0x109c4db4bdb869a 0x2f762a18ce4936f 0x2da60ea8b690db1 0xbe25f5c0771035) (w 0xd7c46189d5037e 0x2fbe07c8c5093ab 0x16842cf84290739 0x16864cf8d1e873b)) (q (w 0x2fce2c785d5192d 0x1a541ec84ff01e5 0x24fe36d893e81e7 0x1f4a5fdc68312fd) (w 0x26dc48147d380ee 0x240c1f78718981f 0x3a60cc6d908a2 0x46c5924c25964a)))) (q (q (q (w 0x4f409d89ae984f 0x26be1678ab68277 0x3a55bc2d51ac9 0x1ec6404c2b9992) (w 0xe1a619cc85185f 0x304a1a6c34d086a 0x37840074435961e 0x31165ce8b0e9887)) (q (w 0x2c52134cb9304d1 0x12ac73d4b158666 0x10a46244c4f89ee 0x642cd8c4898bf) (w 0x312646f89cf099a 0x13d246ec11711b9 0xf5c2014c678242 0x2dd42ba8c8498d3))) (q (q (w 0x2a222bac2f9036e 0x33ba544c503030a 0x3a925bac0e30222 0x1042024c6d8596) (w 0x2fe42e24c7b809a 0x207e40f8fea97f3 0xb8a38bc2b50e2d 0x6345424c81957a)) (q (w 0x15241764c85900e 0xf547c54c819902 0x32261c48d3c87ab 0x318628286e118c1) (w 0x3236020803f060d 0xb8c20e818d18c1 0x31842a182ec98c3 0x1072176c81905c6))))))) (q (q (q (q (q (q (w 0x2af41764c619a8e 0x203440c8c811032 0x26dc257871885db 0x6842648c81899a) (w 0x273c35e89a3048e 0x24a44034c938d3e 0x32667918902992f 0x13c2606cc0d100d)) (q (w 0x90c1754ca79dc2 0x2042655c33b1daa 0x24a6403855f1252 0x203a0dec1bd11b1) (w 0x32ce45a8caf8a66 0x24a617689291025 0x220265cc01b001d 0x3f943ef482b9056))) (q (q (w 0xe7265dc8270ff2 0x1f742c581a102ea 0x1c3e988250fee 0x257c4158cbb00ee) (w 0x1a64551439d8d62 0x302e60582369547 0x2de41ce8699103d 0xd74483892905da)) (q (w 0x2064406865b0dba 0x2f621ccc8190732 0x14842a8439d8dba 0x1b7455186cf0c22) (w 0x27c0bf86931022 0x1b7460582e1073a 0x337438b841c82ff 0x5fc34386a90d5e)))) (q (q (q (w 0xbb41cc85db0d2e 0x206440686dd1252 0x5fc154837e82ff 0x5fe40c86dd06ba) (w 0xcb440a8abb1009 0xe763e988828733 0xe66494839902fd 0x2f542a8c5911021)) (q (w 0x182c6c390130d1e 0xb8440683990bc2 0xd3c1ae86dd1252 0xe6640c817f156a) (w 0x3fdc729807d08a5 0x179c168837303ce 0x2ad41a382a90732 0x206436e880d02fe))) (q (q (w 0xaa629a8ed882ff 0xb4683c841306d5 0x409a1b9c67518b5 0x49c59243999822) (w 0x184619c874488a7 0x15fa1b9c37305cd 0x215a349c129075e 0x1abe42f88591316)) (q (w 0x2052367cb7b1849 0x7e449c47179316 0x201a367c6cf001e 0x282c61c43438686) (w 0x18d41ef85cc8fa7 0x207e07b83008c6b 0x241e16c80e705ed 0x3262494c5f31a49))))) (q (q (q (q (w 0x72c60d4a0b8652 0xc044d78304964b 0xfd61e883f4935f 0x29025ecc8230929) (w 0x44424a4a418676 0x29b4549411197b2 0x320c63e8f8e892b 0x93404e4a938306)) (q (w 0x20f205fc0c5017e 0x8543f3424d8d4a 0x26bc2fd8fc2842b 0x18ac6e549af8602) (w 0x302e5de8f0497b3 0x79424c8e0d0b0d 0x158451d41e5832a 0x4dc033809a8b0f))) (q (q (w 0x30961be836502e2 0x31f6260812109e1 0x414a641c24f1cbd 0x38ec1f54c99897e) (w 0x6fc1a582f09977 0x332e6658806997b 0x201a66ec11719d5 0x1840994aed95da)) (q (w 0xf4c2818ecc99c3 0x339e59884ee99cb 0x33a61c290210701 0x266c2828d950afd) (w 0x19dc7bb82e899d7 0x1c4124cf18cf2 0x14241d48406904b 0x24fe24b893e880f)))) (q (q (q (w 0x201a67bc1832089 0x25cc32942d985b2 0x1b741fe4cff8c5a 0x90e1218a9487fb) (w 0x240c29c847516a5 0x26dc23683fa9a1b 0x349634f83ee9a27 0x1d143d8878d18d9)) (q (w 0x18945628fd1164e 0x267c4db8f3f08da 0x372c76a8d1f1a1a 0x1642b2869f1a4a) (w 0x201a3d8c56300c6 0xbc440341b18362 0xbd617a880685e3 0x201a187c30f100d))) (q (q (w 0xd1440342f385e6 0xd2e1a58806868b 0x201a076c0ed100d 0xbe440342f785ee) (w 0x3c617080f085f3 0x201a07ac2e101e9 0x39c40340e381c6 0x3a6074880681cf)) (q (w 0x201a077c0ef100d 0xb5440341b7836e 0xb5e16b880685ab 0x201a1a4c349100d) (w 0x6fc40341b98372 0x70e0e18806837f 0x201a0e2c2e10389 0xd4440342ef85de)))))) (q (q (q (q (q (w 0x25264a4880686a3 0x201a4dec9bd100d 0x2994403497f92fe 0x29ce539880694cb) (w 0x201a53dca7b100d 0x27744034a17942e 0x2816502880693bb 0x201a4b6c96d100d)) (q (w 0x2a2c403427184e2 0x29de53b88069517 0x201a53cca79100d 0x22ac4034a2b9456) (w 0x2b165fa88069157 0x201a5facc03100d 0x2f1440348bb9176 0x2fde5fb8806978b))) (q (q (w 0x201a601cc1f100d 0x31944034a15942a 0x307660e8806983f 0x201a632cd21100d) (w 0x32dc4034ccf999e 0x335e66b8806996f 0x201a686cd23100d 0x34e44034d1f9af2)) (q (w 0x308e61188069a43 0x201a691cd6b100d 0x50c403490f921e 0x349670f88068287) (w 0x384a567cacf100d 0x9ec4034d2b85c2 0x34c6767880684f7 0x201a5efcbdf100d)))) (q (q (q (w 0x2a444034a8f951e 0x24f649e88069523 0x201a69ccefd100d 0x370440344ad895a) (w 0x2a1654288069a7b 0x201a475c8eb100d 0xb847dc4d539b5e 0x356e82188069ab3)) (q (w 0x201a6b0cff3100d 0x30dc4034d659f3a 0x31de1708c76986f 0x201a5ebcbd7100d) (w 0x5ac4034d6b9cfe 0x15f62be880682d7 0x27a26fc4df100d 0xb84808409f85c2))) (q (q (w 0x297e52f88069adf 0x201a530ca61100d 0x24144034a3f947e 0xd6e1ad8806920b) (w 0x201a0fac1f5100d 0x171c40349e193c2 0x37606e88068b8f 0x13a221c2e10885)) (q (w 0xb84553404f85c2 0x77e0ef8806954f 0x201a1d8c3b1100d 0x27d4403400b8016) (w 0x9ae135880693eb 0x2b0a4a6c94d100d 0x36cc4034ac385c2 0x236646c88069ae3))))) (q (q (q (q (w 0x201a51aca35100d 0x2adc4034a339466 0x15d62ba8806956f 0x201a546ca8d100d) (w 0x2a24403434d869a 0x29d653a88069513 0x201a5fdcbfb100d 0x241c40349d593aa)) (q (w 0x6f60de8806920f 0x270209dc13b100d 0x2dd440349c185c2 0x2fce5f9880696eb) (w 0x201a549ca93100d 0xb842034807997a 0xe6c4a08dec85c3 0x5400989da880f))) (q (q (w 0x2eb607e8bac802b 0x175c6ac858f0fdd 0x282a19ec33d0b1e 0x17cc7318ec91afa) (w 0x20f23f7cb9b0d3e 0x32f634f86d908a2 0x3566224844d07f1 0xbaa6b9cb0f0265)) (q (w 0x19143854d759ece 0x83c52483f88e17 0x35de0cd82ea9493 0x3dcc48183971251) (w 0x2f22494c5f31d92 0x1a346794bc989fe 0x10340218bf713c2 0x18426bcca3f0806)))) (q (q (q (w 0x40b437b46118662 0x64c60f43cb8796 0x170e25c85c29aff 0x35bc27a85270839) (w 0x12e427f867f1992 0x13fc27745278b86 0x149c6a34d8187b6 0x297c06984f5083a)) (q (w 0x149e2e184ff001a 0x378425c84ff1855 0x46c6c045278a4e 0x149c73a80e5001e) (w 0x149e25c84ff09b6 0x15242a18c670839 0x388c65c45c38a4e 0x310a52fc4d7080a))) (q (q (w 0x2ebc52f84dd0756 0x150c25c84ff1b2a 0x149e2e185270a92 0x170e2a2854d175d) (w 0x1ed437b836d0c09 0x28c437a87430d42 0x16e40ee82cd09ca 0x238c31883050602)) (q (w 0x7545db436d96a2 0x297e0c2834c8c0b 0x10dc3458ea105ed 0x23f4533865b11c2) (w 0x335221bcbdb0dba 0x149c4898e6f1a16 0x22247a088549227 0x1cf25dbc87f1122)))))))) (q (q (q (q (q (q (q (w 0x28720b4c4ff02d2 0x1a1417a473d8c7a 0x13344db8c489857 0x3e92621c69f0a66) (w 0x11542c24c498336 0x18342f085a898cf 0x1d7c3dd43a5874a 0x2542303c607067e)) (q (w 0x1d7e26484cd0852 0x8423ddcfd50539 0x33fc5bb405580aa 0x33a42f78a4296ef) (w 0x14a47c645ef8dba 0x32e625e8bfc9487 0x33a61428e610ca5 0xbca685c6cb0c41))) (q (q (w 0xb3c0844d8185b2 0x2db417f83050072 0x1cfc3df870f03aa 0x361e5798e649b07) (w 0xb226fc18d09bd 0xb60e085af04b6 0x20920e0c0771021 0x96e4138821135a)) (q (w 0x10bc44d86791289 0x16bc0cc82d305ca 0x164c03b855f0c42 0x3c8442d42d38986) (w 0x82169c2d3110e 0x14a4169881100ee 0x17841f6852904b6 0xb47398417077a)))) (q (q (q (w 0xf5c568800f0d1a 0xea4202840d0bae 0x12e46a88b11211a 0x1dc60340218a12) (w 0x12e401088111d32 0xf5c568800f1ce6 0x35445888509080a 0x342c17b40218752)) (q (w 0xb401081c302d6 0xf5c568800f1ce6 0x10143468691082e 0x2c44284840d0bc2) (w 0x52a010c3a91aa2 0x841f5804b01da 0x101420685d70972 0x354458885090752))) (q (q (w 0x1424267814a805b 0x175c25c83eb0096 0x14241d48405081a 0x5ae6a880211622) (w 0x20244028b6d102d 0x186c348868320aa 0x12c016816b0886 0x8420e83eb18f6)) (q (w 0x103420285d7077a 0x1a3428483a9211a 0x354458884b90976 0xb625d84850043) (w 0x67c33c89690f91 0x5ae17582e70336 0x372a12dc2851d81 0x107c84742d38ab2))))) (q (q (q (q (w 0x156414b89030fa2 0x157412d82d30caa 0x5ac199833b1022 0x205c402881908c2) (w 0x175c017881b1026 0x39d4170800f0bc2 0x846ca84b9005a 0x10ca016cd510976)) (q (w 0x12ec34685090752 0x5ae0108d511622 0x5ac01684b90381 0x204403b8aee805b) (w 0x846ca802d18ca 0x301a010c4bb0972 0xb621884a90382 0xa5c12d82d30ca9))) (q (q (w 0x20643e8855d08f6 0x2c041998817100a 0x419440888131036 0x14a4016840507ae) (w 0x15246ca8d62805b 0x1ec83983a91336 0x844d38d51001e 0x122458d416b8a12)) (q (w 0x1014023843e852f 0x14840898afa85a7 0x41940c182d315de 0x1ec284802d052e) (w 0xa5e2eb8d16805b 0xb6016850911c9 0x12a40a680bb0449 0x301c218804b009a)))) (q (q (q (w 0x17945b0908d0812 0xa5c6798a73005a 0x3544007816b00f6 0x848398509134e) (w 0x318c206402d8752 0x15cc0b88cba8177 0x14841ed816b9026 0x1ec20e82970812)) (q (w 0x41cc21884610a52 0x178405d8487093a 0x840168d51134e 0x269c00783a90a12) (w 0x866a885090042 0x204c3f58e8f0fa1 0x100c230849d0942 0x14a42f080210752))) (q (q (w 0x331434b890c805b 0x12ec28f8cf3004e 0x26fc39781990aaa 0x138c03b8c0707d6) (w 0x2022013c569005a 0x1a3c0cc88df0b8a 0x26142f885a90b62 0x17841f1880b0a52)) (q (w 0xea469d90651036 0x20aa013c0271022 0x9c40940bb8a96 0xb4e2bc8166852f) (w 0x85c22d84590cda 0x35bc0e280d5083a 0x33cc00e825501e2 0x1a043418f6d0b52)))))) (q (q (q (q (q (w 0x12742f080210752 0x7163e685491336 0x24a10bc6e1179d 0x2b0c0ca8cf30036) (w 0x841d482170b0a 0x1b843e6849d0bc2 0x85e2c790488127 0x127416989d30b09)) (q (w 0x349c06a80d300a2 0x85c1f5845b001e 0x1f344cd8549038a 0x33ca016c02d052e) (w 0xea4044801b1586 0x24c1f187f281a7 0xb420e880307aa 0x1f344cd854901a6))) (q (q (w 0x841d480bb052e 0x204a016c0270bc2 0x9c01680938a4e 0xe943e68554804f) (w 0x352c4e0868d00fa 0x24553804f19e6 0x178401083a9004e 0x12f483680f0804f)) (q (w 0x9c26c84e10d1a 0x9e2f080210752 0xb620e848718d1 0xea40138a3f001d) (w 0xb4249882e809f 0x358434688ba805b 0xea4016804e81a7 0xb62f0802701a6)))) (q (q (q (w 0x266c20d846102d5 0x163c41785210a52 0x34c00786811a02 0x9c26c8a3f0bc2) (w 0x13e01684bb0752 0x1fac09b817102cd 0x12ec26c85210042 0x102401e803f00a2)) (q (w 0x34c016800f009e 0xea40138a3f0bc2 0x5c41c388a2807b 0x197c3f588130ae6) (w 0x25642d482ef0cc2 0x14a44178461007a 0x12ec0078cf309b2 0x28fc069802d1336))) (q (q (w 0x178401083a9004e 0x13ec2af8810804f 0x5d43ef402d804e 0x14140168812807b) (w 0x1d6c2d84027804e 0x1b24332896c805b 0x34e1ad8306809f 0x3a078cb7b1589)) (q (w 0x59e6dc8c2301ce 0x14b411f89b317d1 0x5dc48883710a6a 0x1a7c19b88b518b6) (w 0x71673086d882d7 0x391210bc5f11729 0x91c1b4423f8076 0x23e214bc2910ca2))))) (q (q (q (q (w 0x3b542fd89031ee6 0xb8611d897085a7 0x2b6a177c4750c9d 0x1adc4d143718a02) (w 0xe240cc89da87ab 0x13321ebc5a90b56 0x12c478943db944a 0xfae3b88b1c87c7)) (q (w 0x189467f837b1e99 0x10165a3836a8807 0x1cec33887711179 0x3d32206cb090db2) (w 0x3362130c97304c2 0x70c17b44178db6 0x10be31888e28837 0x96634c84c104b1))) (q (q (w 0x210418281d9164d 0x7644bc443181fa 0x25e401b88b083b3 0x110e1c584cc8867) (w 0x121626684210f11 0x255a244c625160d 0x398c49444a98c4a 0x12ee4ca8f5f1d26)) (q (w 0x31c225ec5f30d3e 0x1d541f544cf877a 0x138623a8a5687d7 0x1a743388c790da5) (w 0x148612385a28a3f 0x111e1fd844718e1 0x151451d84450839 0x5a22a2c5290a9a)))) (q (q (q (w 0x153449045498dbe 0x13fc0ad87988a9b 0x155637982e30dbe 0xe5636f854b0729) (w 0xe561ca84f90381 0x1fac1ca815705c5 0x15765c685c08ab3 0x23321cac395101d)) (q (w 0xb9c1968bb50a8a 0x6342ac8395058e 0x7d41cac555101a 0x155622b90308a8b) (w 0x1d0a2acc1b705f1 0x280c40b43cb8796 0x26e44a78bfa8af3 0x168e55b80ed19ae))) (q (q (w 0xb465de86f705a1 0x2bf22d7c20114fd 0x357a2e0c77f1732 0x7ce09581f306c6) (w 0x2a5a079c5db01e5 0x34f440245fb9ebe 0x1b6433984ca8c37 0x3e407e86ea8cbf)) (q (w 0x1c9c332c3010cc3 0x32bc40d469da00e 0x1b265998bd48d6f 0xb42379c2c70d39) (w 0x6241c2472f9bde 0x29c42543859616 0xc03847558a8a 0x60c41c475b8216))))))) (q (q (q (q (q (q (w 0x18444b9836e8307 0x11cc2ad841506d6 0x52a239c69f02f2 0x13f4076811b1c46) (w 0x89e11388048f13 0x3a4409850119b9 0x349400747999022 0x208628081930f9b)) (q (w 0x204a412cbdb05e5 0x1e6640887991042 0x2a1a078c35b01e1 0x1a3c17948219c36) (w 0x20be0dc8804904f 0x46c409819314b1 0x33723ccc8110f32 0x3494711800f01d2))) (q (q (w 0x23361968cb29177 0x1e4c31948e594ca 0x83414f81d50e8e 0x1b8c0cc86d90c8a) (w 0x1584196838705f2 0x15a41b28b63116a 0x2e4c34f827f0d62 0x14404b80af195e)) (q (w 0x22ec27e88e50282 0x1a44179429f900a 0x22d419688eb09ee 0xa7c02186b10d6e) (w 0x22ec27e8141027a 0x6143e6429f830a 0xa7c043850300f6 0xbd203dc7991022)))) (q (q (q (w 0x18ce071829f85b2 0x29ec47247938332 0x325417c47cd803e 0x22ec0a084ee9177) (w 0x25c3c48043195e 0x3a0a0c7cd022e 0x1f340a080730f26 0x1ec10881991512)) (q (w 0x201402887991022 0x1ee69b800e80e7 0x20440398c971011 0x5061a581bc80e7) (w 0x313a0dec90909dd 0x202408d8699146a 0x1e4e68f87991022 0x10a4096856112a1))) (q (q (w 0x1e644e784c9099a 0x1e640768caf0f26 0x2f41bb816c8f27 0x1e4c47447cd8142) (w 0x8564ef82148f27 0x1e4c45dc1851d75 0x1f42039c81100e6 0x203440a83911fc6)) (q (w 0x20623c9c799100a 0x201440687d10b5e 0x16be3cc82150f26 0x297a3c9cf991589) (w 0x1cc40d85af0dba 0xd3636e834c8b5f 0x20923e6c18f0f99 0x2362412c0e305b2))))) (q (q (q (q (w 0x45c3e648e58386 0x2f6c472800f0ad2 0x28540c7834d104a 0x1e64039881b0b5e) (w 0x63c05e47cd9022 0x8c5758236817b 0x3c532814111b2 0x356c585837d017a)) (q (w 0x2f6c3cc85690f9a 0x16bc0c7834d104a 0x22ea011c0731036 0x1e2440740bd94ca) (w 0x3a011c8110046 0x20440118d1f017a 0x1cc40d882517b6 0x15ca011c8111512))) (q (q (w 0x4e40de4073842a 0x2f62818b7501d2 0x6dc09cc9091851 0x2442f38931127a) (w 0x15620decb750a06 0x15a40a180e9119a 0x203c6378814842b 0x271c57945af995e)) (q (w 0x13345cd8561005e 0x23ec436800f0992 0xcb417c80e30b5e 0x85449885e3116a) (w 0x50c6578811037a 0x6f63cc85690046 0x32bc45a832d1a29 0x6f42d7c1b1042b)))) (q (q (q (w 0x8c2b481430576 0x2f5c40d41bd8f32 0xbe20dec023037a 0x15a40a182bb0b5e) (w 0xd2c10a45af81c6 0x15a40a182bb0b5e 0x1e43cc800f1036 0xd3401181bd010a)) (q (w 0x46c6e441bd830a 0x20945ed8559001e 0x39945918af4842b 0x34521a6c3911442) (w 0x6e447782f11f9e 0xd320dccbdb178e 0x203c40c88150a62 0x8740f885e8869b))) (q (q (w 0x1e468a81b11292 0x20340dc834c8b5f 0x854074800f005e 0x1adc4128529151a) (w 0x33ba0dcc5690286 0x6e21a6c5591046 0x2445b941b9830a 0x5c40c780728ab3)) (q (w 0x63e2ac81b900e7 0x186453b825104b9 0x2f6c68a85af0362 0x21f45348e4684a3) (w 0x11c2e6880d0b0e 0x864054816d0c82 0xa8416b82f10426 0x94413f837711de)))))) (q (q (q (q (q (w 0x3c017811b15ba 0x15640c7821501d2 0x15a40a18bdb104a 0xd1456e40478372) (w 0x15a402386e311de 0x325403983868153 0x15a437181b90152 0xd32039c0471036)) (q (w 0x2dd454680bd192a 0x6e4023881b00e6 0x1e644088023037a 0x11e0718d808047) (w 0x3fc2039c11d04e1 0x321c28680a98226 0x223205ec4e3001e 0x188c0e580430ba6))) (q (q (w 0x238c17f81451d0a 0x2134445800f0226 0x130c665855f119e 0x23ac16282d9017a) (w 0x5043768023104e 0x6c44028185037e 0x1dc40d82f91a2a 0x6145aa80bd1aca)) (q (w 0x15d205ec2f90046 0x44e01184e30286 0x3c03b850d190d 0xe0416b8c150dc6) (w 0x6fc4ea82f31a2a 0x8c2718185017a 0x3a05ec11305f2 0x11c0c280bd0152)))) (q (q (q (w 0x2f67f380228153 0x50e0118d6b1fcd 0x143403b8a2b1489 0x34540a783810286) (w 0x2394532802b1186 0x138c0c280a90282 0x2a617c81130046 0x61405e85071995)) (q (w 0x30cc0a440a98152 0x2f628581931afe 0x141c05780071805 0x25a089c0231526) (w 0x38842838a33190e 0x44c04bc2e30326 0x44e01184e3017a 0x2f401184e3012d))) (q (q (w 0x5b409e8a74812f 0x64c54980a30af6 0x25c05488d706ea 0x28cc70040978226) (w 0xb8c7108507159e 0x25c05e802309c6 0x2a60038022812f 0x25c409855f0045)) (q (w 0x25e0c28c2e8047 0x23a203cc0791009 0x2012011c0230152 0x139c4b340a98446) (w 0x1d8c4f5846514aa 0x32c43758a4119d2 0xb1c195819f0342 0x237c19984b3096a))))) (q (q (q (q (w 0x1e1466340bd9142 0x44e0d082c70e7e 0x3d3c17486791d71 0x3af41b5413d9fb2) (w 0xad412e4141a0f2 0x63e22887be8287 0x6f633a81b98db2 0x84e5b384250499)) (q (w 0xa24749837b0db2 0x856226803b1c8a 0x32f210cc5f91729 0x94629782238a6e) (w 0xb5457687951945 0x9c6820881284bb 0x12b415ac0ed05c5 0x246416a8c8d06c6))) (q (q (w 0x26341b281711b6e 0xcac15a81448657 0x5c44c68db71232 0x2ccc65242b5822a) (w 0xb5469189dd0332 0x141c28082e28657 0xad615a8d1f0206 0x51403f80c71025)) (q (w 0x45415a817101d2 0x94e1298aaa80ff 0x94a15ac2b51025 0x2ccc1b089bd123e) (w 0x1a640f9830f12da 0x20320f9c2d505c6 0x23a40178a6f0b0e 0x7cc35b88e90b4a)))) (q (q (q (w 0x3b407180c7001e 0xbe03f811502e2 0xbec67c832b1009 0x5c40a2805102f2) (w 0xbe08a82b5005e 0x284092800d1b3d 0x34c41248fec801b 0x106405f8041061a)) (q (w 0x49400482d5001a 0x852006c0a11666 0x3d0c5ad8b091a6a 0x20644068625105a) (w 0x1fe23084a3093e 0x3412582570185 0x165440b80a100fe 0x8e4138817105f6))) (q (q (w 0x49416a8a831666 0x3601787eb005e 0x34183804502d9 0x333a006c171024a) (w 0x7f4171879517ee 0xc3c1838a370d32 0x20340cc8ed08187 0x2fdc65b825d1856)) (q (w 0x4a408f82e3001e 0x80445a85290186 0x30e358836505aa 0x47c171827b001d) (w 0x54c1aa41258252 0x9ec4ee88eb001e 0x1a0c34c82e317ee 0x49616a8125061e))))))))) (q (q (q (q (q (q (q (q (w 0xb8c3ca8bf711d5 0xc3c183869903fa 0x58413f80c282a7 0x22ac564832d0946) (w 0x2bb440c825d1856 0x3c68e8bf71516 0x54c094811f05c6 0x49440282d5102e)) (q (w 0xb02061c3650d62 0x3c576832d148e 0x2c5488815023e 0x9c416a80c30b66) (w 0x30e2ca800d005e 0x154434c8129061d 0x2032061c0c31036 0x393c40a84ff1442))) (q (q (w 0x26f40078199037e 0x47e16a896d15da 0x20643c380f31019 0x16cc0058815097a) (w 0x3ce271880503fa 0x179c41e8ef91019 0x17c440a86691736 0x18c440c85fb15e2)) (q (w 0xabc40b807f1a3a 0x188c22880f31a72 0x47c40d869f11c6 0x138c7a0894d101e) (w 0x2ccc11c836305f6 0x15445fb8a0480ff 0x4a403f40f385c6 0xb542ca80c301e6)))) (q (q (q (w 0xbc138904106ca 0x3601787eb001a 0x2c017cd1d102d 0x30e287822280ff) (w 0x32f2079c4110acd 0x26dc5e5411f9682 0x3c2c4c241258bfe 0x5c423085830a52)) (q (w 0x5865a0856682a7 0x5e624e85e10949 0x1ef20f9c6db0a99 0x28ea10ac84b00ee) (w 0x1f1c2fe42238866 0x9262f388048473 0xd62129c0230fd5 0x2fdc407425785be))) (q (q (w 0x9ee3568c9884bb 0xafa037c00700dd 0xb543f642af8312 0xafe2938cf4856b) (w 0x9820f2c15b03c9 0x18b45ec426184c6 0xcae19b837285bf 0x1b3a1a2c2470c0d)) (q (w 0x1a7c488434d96f6 0xd8634c869286b3 0x1e9a027c6cb009d 0xab440243638b16) (w 0xac61588804855b 0x20120d8c1b11009 0xae440242a18542 0xaee15d88048573))))) (q (q (q (q (w 0x20121b9c5e31009 0x177440243758bca 0xe062ef880486ef 0x201215ec2bd1009) (w 0xa8c40242a5854a 0x23e04788048547 0x2012048c0911009 0x2044024085810a)) (q (w 0x1d603a88048103 0x201203ec07d1009 0x79c40241b7836e 0x7a60f4880483cf) (w 0x20120f5c1eb1009 0x7bc40241f183e2 0x6d60da880483df 0x20120ddc1bb1009))) (q (q (w 0x86c40240898112 0x7b60f688048437 0x201210fc21f1009 0x894402421d843a) (w 0x8861108804844b 0x7f20fdc20103f5 0x8040e341fd8402 0x80610085ec838f)) (q (w 0x3b521adc35b061d 0x16b220cc33b1892 0xaec112449f905e 0x12b60f785ce894b) (w 0x102628180910811 0x2162259c6310db1 0x12f642f88570042 0x127a286c2d51ac9)))) (q (q (q (w 0x1a5c256450f86e6 0xd740f78306895b 0x8344ba8e088a9b 0x25cc04a45598422) (w 0xb3413381bc812b 0x1b645d08301060a 0x4c17441bd8d3e 0xddc11045758266)) (q (w 0x7430b457b83de 0x161e04286168b07 0xe7a2d7c67b2001 0x8922e6c4cb084e) (w 0x12745e445cf8122 0x17765f088fe8ba7 0x8e22efc6991d0d 0x7bc10e42398782))) (q (q (w 0x179645286f68bc7 0x179e2b985611bcd 0x15842b58cff1205 0x231a2f6c69f0a6a) (w 0xa9411b45fb8c5e 0xc0d646078562 0x1be437a81090e4e 0xba4209832f066a)) (q (w 0xbfc18081dd05ce 0x92420541dd858e 0x12e44ae46178122 0xf9c02587608d07) (w 0x2222025c4ad1f32 0x3940a444ad9daa 0x1a4e0428e9681cb 0x3a072c10f01c9)))))) (q (q (q (q (q (w 0x257a356d017191a 0x3a367c4e3013e 0x1d8e80b86ed80f2 0x1e1e0f6812b060d) (w 0xe8a3c4c3351e4d 0x163c31e8457092a 0xf6434a8a1d0bae 0x2c0c01b8c388747)) (q (w 0x39440b181330596 0x12564f9806b0342 0xe601a80390265 0x177a31ec3371575) (w 0x36c40fe479583de 0x1e9e0db8ab68f33 0x3842c781bb13d9 0x1fb61da8a088f9b))) (q (q (w 0xbce26d895505e5 0x234a402c07911a5 0x72c74848238122 0x181a412c6251d62) (w 0x177e2ef822505b6 0xe8a413cc011e85 0xed453d48ab9a6e 0x23361338f38918f)) (q (w 0x233e07481b705f1 0x236601f80431941 0xbd22c3c1ef0b0d 0x23965fa82d9105e) (w 0x534474c07915a1 0x3dc405448eb8292 0x57411248ef844e 0x89a0aec307061a)))) (q (q (q (w 0xe3c47148f98562 0x23ee4178d22871f 0x8da486c6b30581 0xddc11249118542) (w 0x6446f491f83de 0x13ae22684ea9243 0x21410d8633001d 0x2ec4514421b80f2)) (q (w 0x24f621585569263 0x5f639d871f02f9 0x25160f780e11479 0x30d20bec33102f9) (w 0x574054494980ea 0x254600287c882bb 0x255634f8a310db1 0x69e30081a70b3d))) (q (q (w 0xad222ac4550c3d 0xad61a588d703ce 0x17f4499883f1951 0xe4c594434b8b16) (w 0x8dc0d882268bfb 0x2dca30fc1e90082 0x236410e483f8122 0x1b4460681e909a6)) (q (w 0x3bc34582d7001e 0x241c69882f905e2 0x13da269c2bb17b6 0x7ac54c445588aa) (w 0x376c6ec46d186ee 0x1a1c30385a91a12 0x182c47e8c6b0642 0x29c423432186e6))))) (q (q (q (q (w 0x29c42448d98a8a 0x2bfa499c8590a8a 0x23f47e2832d0712 0x25666fb8d0892af) (w 0x2576305800b04d5 0x259e1b9882f0b61 0x87a4b4ccfb18b9 0x141c697461f8c3e)) (q (w 0x28e45ee858092e3 0x25c6283819312e2 0x64c07286930ec5 0x150c6ca47638a0e) (w 0x150e28285850b02 0x186630c81b50b55 0x25d603c8085001d 0x9561278255044d))) (q (q (w 0x26f24c6c2dd12e9 0x38c4bf49a78362 0x1bdc81349bf821e 0x7b4095894c9383) (w 0x269e1a889a6938f 0x3d4a4e7c6791f65 0x13841fd49d3847a 0x13342658013095e)) (q (w 0x17a2270c92111be 0x275610e8225105e 0x27024edccaf0ae5 0x19745f749c196a2) (w 0x145e28b851893bb 0x1bca28cc1711a85 0xab448849df89c2 0x17602e8a4c93db)))) (q (q (q (w 0x23c649088f115e9 0x4c22ecc5d9001d 0x1f0c4504a05988a 0x28966ca8f089413) (w 0x28ae78785570655 0x162c1b183cd1b11 0x23e60d888f89467 0x133251bc3971c29)) (q (w 0x28f62d88a398712 0xe240164a3f8be2 0x134477402d93ae 0x23c113404d8152) (w 0xcec76349d78572 0x291645088df1e1e 0x29362858193197d 0x7bc08e858702b9))) (q (q (w 0x161e070858f0a82 0xe0420483ad00f5 0x1ee46a81f107b2 0x102647884751ce1) (w 0x5240a7810d12e9 0x119440f8ba294af 0x132c6f68e1715e6 0x21cc1638ac7112e)) (q (w 0x207c2c989de903f 0x200c44e8873176a 0x1e5616a87949007 0x366421c8d3305f1) (w 0x38441785ab0b5a 0xb5c17a481f8b1e 0x20bc3688d99046e 0x277e1bb858f17e6))))))) (q (q (q (q (q (q (w 0x25b411b82d705e1 0x1f4044800e94b3 0x10e453082f880fb 0x20bc2d585ad1b32) (w 0x3eba52fc58f01c2 0xf940f88075024e 0x29965a7899e94c3 0x40b2534c4391a65)) (q (w 0x322426641d783ae 0xf1c8124a6f85d2 0x7f613981fc94eb 0x78a53fc20511bd) (w 0x1cfa351c3330d46 0x2a0e452899f162a 0x3c4450880f91481 0x29045878fba9483))) (q (q (w 0x175c4bb4a419e22 0x112c23e49778b1e 0x18246238b2e8897 0x194423382471676) (w 0x2bda233c6531c8e 0x26d21edc53307b6 0x11f64238a4f0e16 0x256a304ca771b31)) (q (w 0x2e1c406495b85ae 0x293e08b8cf6936b 0x11941fc844f1a69 0x97420d4a8780d6) (w 0x4ae16a812b16f6 0x7f220dca4b0d59 0x396435c41fd808a 0xf2410746ad9f3e)))) (q (q (q (w 0x2a2602f8e068793 0x279e4f3800d06dd 0xc3a545c39f0995 0x110435f430f823a) (w 0x2bda220c5331b1a 0x1aaa35fc533180a 0x91c35c46ab858e 0x118c56a4a8d8d7a)) (q (w 0xd9c06b857308fe 0x1d143c587b50882 0x14cc5cf87430dea 0x1bdc07c8ccc81af) (w 0xa4c14080d68883 0x1cfa06bc53316c6 0x128404644639ae6 0x2284196843c811b))) (q (q (w 0x10f62a784d90872 0xb1c62689dd1999 0x5dc1978b9d02ee 0x19c783447f9142) (w 0x1d4040800e89b3 0x3b4c02189d48103 0x6ec113404387d2 0x40d2044c08906ea)) (q (w 0x10cc204454f82ea 0x15ca4eacb5112f2 0x3414405453f8a7e 0x2a4658789ea93bb) (w 0x8ae11587191e45 0x3a549c00d170d 0x33ea48bcb7b122e 0x2a5e25c84fd01da))))) (q (q (q (q (w 0x1c6254cc3371015 0x202a553c9851b42 0x203c555c7e30732 0x1741e38238956f) (w 0x33b414d8391128e 0x18942018e471e56 0x1f8c6f388170ea2 0xd942b0880f08ea)) (q (w 0x2ade23a8573156e 0x144c40c847513b6 0x163c0dd8d9893b7 0x276440a88bb01c2) (w 0x3b2a45dc4751556 0x203a561c1ef06ba 0x25d400783bd1176 0x45c683815509ee))) (q (q (w 0x15cc29486b71276 0x276c34a84bf08ea 0x9620aac7eb1032 0x1444ba83f9077a) (w 0x7bc49c84f684b3 0x22ee1ef8695023a 0x33442e480e1109d 0x12ac34686230dae)) (q (w 0x2e8c27b8ced0f0a 0x14cc2988c13022e 0x145434a85b308ea 0xdbc1308ebc9273) (w 0xe4c459493b86d6 0x2c7446f88a11cca 0x22ec49c880e93b7 0xf7c23a8573088a)))) (q (q (q (w 0x14546578ab70fd6 0x107440c84750ae6 0x73a0aac80d02aa 0x15c4e98ad91b0e) (w 0x9f4609872d002a 0x11d454f85e7026e 0x22cc82d41cf8ac2 0x304c6c3872915b2)) (q (w 0x179e02b80150ac2 0x2c3c404869917f1 0x14441cc8c1310ae 0x3dc4388569025a) (w 0x4c454f8137002a 0x3182459c86710e2 0x2adc277869507be 0x3dc4c98caf0a2a))) (q (q (w 0x144445988190262 0x5562b48155025a 0xf8a3c3c35d0f0d 0x2b0c40448b38b6e) (w 0x2aac26287eb13b6 0x11d42d98b1d0ae6 0x2adc407856109c6 0x156c65787290ee6)) (q (w 0x206423a85731826 0x203a0aac155083e 0x20640aa84e3039e 0x19d404a4155901a) (w 0xe441b782871f66 0x2c7419784130726 0x105449d865d06d6 0x782143c7e30ab6)))))) (q (q (q (q (q (w 0x2c246a284331166 0xcfc11686a71bfe 0xb1c46f88a10482 0x19740d689a2898b) (w 0x4740a248b398de 0x237c7ec88a0828b 0x26cc23980949177 0x138c2f3827c812b)) (q (w 0x1faa13ec1370fc6 0x32bc40584c5209e 0x19142b982870d6e 0x1dec3ae87370e56) (w 0x156c2b087570e22 0xa1e3f18c130ee6 0x156c3bd872b1165 0x15843f18a3b0002))) (q (q (w 0x2b8c2f7880a88e7 0x1a7c7748aa6898b 0x206a2f3c55b0ac2 0x11cc2f387eb098a) (w 0x138c14384770ad6 0x9f40aa87e30c8a 0x1b520aac80d101e 0x9f619683671aae)) (q (w 0x1bba0a2c2590289 0x351438684cd1242 0x96645282c70866 0xfec1c983910de5) (w 0xb1c2b88301025e 0x133463785fc850f 0x1e2479c4473914a 0x22a40658408898b)))) (q (q (q (w 0xdc353832f0636 0x32e163830112f2 0x1ddc3c685991639 0x1cdc39c867d05d2) (w 0x189420481e1019e 0xdec16386a71612 0x2c2431289d48813 0x17f60f38ab48bcf)) (q (w 0x161c36c8a31102d 0x90419786730716 0x132426689a3102a 0x15b42ad8c6f077e) (w 0x20242b482710d32 0x161c4304711901a 0xfa22c3c699131e 0x2b0c1ae87e50306))) (q (q (w 0x14c01985bf0b0e 0x12ac56b83bd07f2 0x384426484cd1476 0x14e09481451a56) (w 0x4a40298511194d 0x1a642b081710ad2 0x1c442b6856f1012 0x552029c80d02aa)) (q (w 0x138c02982590ada 0x2ed41208472828b 0x2284174880d050e 0x55402982c7028a) (w 0x942d84053901e 0x50e30781b50286 0x107c1e0806316bd 0xe241db83f307f6))))) (q (q (q (q (w 0x5162d585a90056 0xfec1c58b090fe1 0x5142c485bd040e 0x391c1778f2b0be2) (w 0x164c53a862504b6 0x11d45bb414588ea 0x158464981558d3e 0x60e29986a3130a)) (q (w 0x5120dacb091e9d 0x60c40d41458d62 0x20641008817028a 0x20520a2c053101a) (w 0x51440b880d1d86 0xa54524414580a6 0x188c38e805902f6 0x156c67687531476))) (q (q (w 0x164c2b085730886 0x269202cc4750b1e 0x18ac02c852b0a62 0x164c23a8fd11a6a) (w 0x228c5c340598e16 0x202c0c1805902f7 0xd3c36140598d2a 0x80608e8b3f1036)) (q (w 0x1fac4e281291801 0x1f4402c82010a22 0x60c40485690e16 0x14c38b8053028a) (w 0x379a02cc80d1032 0x5162b0856d0282 0xefc51d836703ad 0x50420a41838ae6)))) (q (q (q (w 0x60c2ad846b0ade 0x1b120a0c1450ac2 0x1b744ab41838342 0x262c40a81451016) (w 0x16402985290d6e 0x205c51c8f748403 0x206c40a860b0282 0x80402c81831086)) (q (w 0x2384405414180a6 0x664196881b102a 0x268c1df8c930712 0x60c2b08141099a) (w 0x14c02c86450402 0x113c59d4059901a 0x80c4e18e470caa 0x22ec4e98dff040a))) (q (q (w 0x11d467488a111be 0x10cc57984d08283 0x22ec35385611d16 0x14ac2998fc1058e) (w 0x502100cd4f0a62 0x60c2668b410716 0x261458a81548283 0x8020a0c5610282)) (q (w 0x10cc80d41559ada 0x5520c1cd4f1ea2 0x5560298059028a 0x22940c181411031) (w 0x158411141419f82 0x166406805902aa 0x55631682851c8d 0x10720c1ca710215)))))))) (q (q (q (q (q (q (q (w 0x199c34386392136 0x98c3df42018cde 0x81e07085aa8407 0xf5a111cb331305) (w 0x98e2c785d50c16 0x209a143c5db0cb1 0x2b7c20e4443a0b2 0x113e36d893f02b6)) (q (w 0x806635860b0401 0x21f2151c2a3191d 0x1fda239c89d0a66 0xcec6bb44d1924e) (w 0x16a61af83828b0f 0x3242100c6a90401 0xb6c0f38237156a 0x4a42e283070d16))) (q (q (w 0x7c5f1460f86ba 0x88c59082550036 0x7bc0f385e9156a 0x17143c38307122e) (w 0x95634c835d0252 0x1a5468387cd001d 0x1a5468346598972 0xe4e1c98bb28d47)) (q (w 0x2a6a354c3c10acd 0x28c4fc46c38c5a 0x230c12b8839046e 0x163c3e68619001e) (w 0x9a2362c2b901c2 0x952132c26506f6 0x18a44a142558c1e 0xc1c2fe837e84d3)))) (q (q (q (w 0x1cfa1bfc12906ba 0x27022fec3330676 0x1c62307c8b101fa 0x133435c84af0716) (w 0x40fc62f47118992 0x132426686b90cf6 0x7f46af46b9933a 0x7f65e08ad70d22)) (q (w 0x13d627f84f518c1 0x2242d88c830c41 0x152c22745b186ea 0x2ebc15f471789f2) (w 0x13fc36d815b1bb6 0x1ce62e18996857f 0x33720fec1fd02d9 0x1e1e08b88c511d2))) (q (q (w 0x351c0c38d9f03f9 0x14047278699023a 0x19a23f2cda51782 0x88c32186150562) (w 0x92404885df03ce 0x177e34c8ce5022e 0x140c24383d30c2d 0x121e1998dca87a7)) (q (w 0x314230acb09116d 0x185e1638b510392 0x83a0fec12903f9 0x21da421c1d104c2) (w 0x46c27848b398de 0x236c45648c5801e 0x22b60c3890b0b0a 0x156c6088b170431))))) (q (q (q (q (w 0x209608b882491c3 0x245e10f8ba7044d 0x249e4468f4110a1 0x172c118863b0095) (w 0x38434b81ef020e 0x163c103404b8b1e 0x7bc07085ca840f 0x7bc7eb49398b1e)) (q (w 0x250e02d86f69277 0x5724abc9d31e9d 0xddc0f7830d131a 0x2b440a7415d8d2e) (w 0x201640289989307 0x61c08188e9202d 0x43c4ba41038a0e 0x6ec83085b0821f))) (q (q (w 0x29320ddc375075a 0x59420d45b18dc2 0x4541ae81491b36 0x16ac156862082cb) (w 0x1a943bd42ad844e 0x282c24388a091d3 0x11d410c855b0ac2 0x7fa10cc69f1c9a)) (q (w 0x34220ffc2211436 0x31aa243cc6b0d0e 0x32e400742018402 0x14409086c4931b) (w 0x1964351809b0fa2 0x16b41c48bed15ea 0x202c40b80e10b1e 0x1b1625c83ed1032)))) (q (q (q (w 0x6240b680a3046d 0x19643f3812104ae 0x18641c488c317da 0x218c070858f0b5a) (w 0x6644ea8899110e 0x2272051c2c705d2 0x19f2051c0a313aa 0x29143c280031a1e)) (q (w 0x1da473b873f045e 0x130c163869f038a 0x28e73b80a30666 0x204c05189d51129) (w 0x8b40f08dfe8147 0x1d64377833f0e62 0x904180866101f2 0x196679c8a9084af))) (q (q (w 0x1a7c19981c50bfa 0xba46f6824104ae 0x28c330c2c7176a 0x196632c873e8147) (w 0x9961638e6104c9 0x14d42968e630ef5 0xccc49585f30e86 0x228405187ea8eb3)) (q (w 0x39dc4ea88868147 0x1f9e05183ed00a6 0x220437980111549 0x223400388a10cc2) (w 0x28c28887e710ee 0x1643fc47e787da 0x1f9c3fd87f7000e 0x3ce2051c3ed0146)))))) (q (q (q (q (q (w 0xdbc5c987e78866 0xcd4197817712f2 0xde244ac17706d6 0xfbc5c9837b0a3a) (w 0x1e24173832f1e72 0x223c73b89790866 0x13121bcc2c7112a 0x32c4bc82650866)) (q (w 0xde440087fb08ea 0x179c4ab40a38146 0xb1c626821908ea 0x2c3c7808c128197) (w 0x228406588188433 0x313445d40cb88fe 0xde63128b09058e 0x204a262c23d2079))) (q (q (w 0x28e3f580a30196 0x4cc1fc80390215 0xb9c1658ad90abe 0x3f2a065c70f08ea) (w 0x32c39f451d8536 0x2d3414d86548197 0x11d458e8b2b0b36 0x179e37787710e92)) (q (w 0x163433e851b096d 0x32a2c6c1ad0e4e 0x272c67f40cb9c66 0x24e23b8c4750196) (w 0x205440487898d2e 0x12c44147fb902e 0x12e42d88851096 0x19e43fd85f70b3d)))) (q (q (q (w 0x3cac311891b05ca 0x1c9a172c4750ee2 0x108c0d683d10ede 0x4dc4c9853f00c2) (w 0x6457a442388ea 0x147458e45f780c2 0x108c3b7874b02ea 0x14393872d0e52)) (q (w 0x14c261858d035a 0x18b423a83ed0096 0x12e17485f70c56 0xf4414d87510ef1) (w 0x14fc2fa8dc70caa 0x18b423a81cf206a 0x33c5ac41cf8c56 0x2c721e8c13315ea))) (q (q (w 0x1d3c3b9829b16ca 0x34470b877b0efe 0x73c0ba83d1025e 0x18ac31684750bce) (w 0xfe2068c2e90bee 0x12a0e7c0570072 0xc5418b855b01a2 0x274c2af8f4f0d4e)) (q (w 0x18b423a81cf05ca 0x157c6078b1c8097 0xccc2fe87730ab6 0x18b4315804b0d3e) (w 0x12e23a82e513a6 0x10a4393876f1639 0xfaa068cb3b035a 0x17dc068881d0b36))))) (q (q (q (q (w 0x156c2b0867505d2 0x274c2af8f4f19fe 0x238c58482ef08ea 0x1532025c2e50096) (w 0x12c40c40d18252 0x109c58e404b8146 0x409c1cc85610eee 0x5dc23a8ae90abe)) (q (w 0xfe2025c04b1032 0x32a172c3c700ae 0x11d43128f2b0806 0x2c2468e8f4e8197) (w 0x18942018f2b0196 0xe62065c81908ea 0x189457482ef0856 0x12c065881902ee))) (q (q (w 0x12e3f588130146 0x28e03582191705 0xd1c1a788c30709 0x12e40d940cb94a6) (w 0x1ac2b68141101e 0x23c405189c5077a 0x164440888170d2a 0x29020a0c04b1036)) (q (w 0x23c40a088a10666 0x11d450641418096 0x5060a088088367 0xaca10cc059101d) (w 0xd740948761069e 0x5d40b888170fa2 0x206c3678811170e 0x240a0a0c1410096)))) (q (q (q (w 0x344c226855b1e1e 0x27140a0869f16a6 0x12c0aa806b08ea 0x12c84588191016) (w 0x156c58489028283 0x18941778f2b0852 0x1ac23a825b15ea 0x12c0a089c50782)) (q (w 0x3f04332404b9032 0x12c4094141858e 0x2a1c19b82d28097 0x3c3c39d871f0302) (w 0x1a7c1f78d130652 0x12c3f5415580d6 0x96e2f988148097 0x206a159c95f1135))) (q (q (w 0x42c67041c18382 0x26c453142d38006 0xc562a2889b0d2a 0x328218bc69512c9) (w 0x8721a3c4f91362 0xae459a834d144e 0x21543f48a1303de 0x1441c48cd51136)) (q (w 0xef450c83f907e6 0x13e418a8317068e 0xfc45a243158972 0x1fa450981951dee) (w 0x12e427c85451136 0x29c0f287d6832b 0x2e420f2c4f90dbe 0x118423c8195062e))))))) (q (q (q (q (q (q (w 0x65625c84f9062a 0xc564058b9d0c1d 0x249c59583e50d35 0x4dc098805700c2) (w 0xd1c5db85691cde 0x130c2b48315062e 0xe2465a4195832a 0x22c20f2ccd503ca)) (q (w 0x33541c483fb025e 0x8d218ac04b1036 0xe241f98235877a 0xc5418b8bb719aa) (w 0xc5602584c30ad2 0x118440d854b1ded 0x6540b8804b062a 0x198445041958096))) (q (q (w 0xc5649984e10de6 0x226c43f86951005 0xc5602583ed062a 0x21521a3c0a71011) (w 0x202c1a3889b01a2 0x361a18ac04b062a 0x33c451b837b08ca 0xcd432c869d12f2)) (q (w 0xb1c45084e1176a 0xe16404834f8392 0x38432785f107ad 0x1fec40a86230b1e) (w 0x2b5a1e8c8170722 0x132c1f984ab077a 0xd3e1c2834f07a2 0xd3c232846d12f9)))) (q (q (q (w 0x65418a8569101e 0x7920cac8110096 0x6020f2c80b0a8a 0x504357871d0e16) (w 0x2e1c1f685690a8a 0x11f406587d68283 0x50440580a70dbe 0xfb402581e51266)) (q (w 0x7963aa885a8283 0x50602581950282 0x26a407b83bd1941 0x13e466a83890266) (w 0x3cec51d431580d6 0x203c7888037069f 0xa545088a870ad2 0xc5634a8314806f))) (q (q (w 0x50440b80371022 0xde40d804b032a 0x2e740e28f0f0cb1 0x50634f832913ca) (w 0x2ac432085f30ff5 0x65634f825f12e6 0x5041c2cf411011 0x248402e818087a3)) (q (w 0x2ed43a186590e46 0x1a7c0e287691e1e 0x28621f5c56900bb 0x1d0c3918181046a) (w 0xca40ca8f0f0ad2 0x249c50983170d3e 0x12e42b483d107d6 0x14a42c0419589f2))))) (q (q (q (q (w 0xd9419b86e5116a 0x5c427c86b1032a 0x1720cac81107a2 0x344404405d81b2) (w 0x8d640580d1902e 0xdc38480370282 0x11347b98a828283 0x28641c98cff039e)) (q (w 0x3c3c34f832908f2 0x202c02e80d0839f 0xdc02585690282 0x654171803701b2) (w 0x118a02ec0370096 0xb1c81f80d19e1e 0x1a7c1f78329070a 0xdc02e804b00d6))) (q (q (w 0x203c0e781548283 0x2e1c0a0804b0ad2 0xde408805d006e 0xfbc232846d0499) (w 0x1843e4405d8806 0xbaa0a0c13700ae 0x5562628a6b0486 0x24cc43f41958c4a)) (q (w 0x38cc76382ea839f 0xb9c33a86d88487 0x1a94354424d836a 0xf4631286d91e86) (w 0x8fe2dd823f0b79 0x2c243a187a507a1 0x5542b4805d0c4a 0xde01b804b0c4a)))) (q (q (q (w 0xb9c33c82c9047d 0x794444405d836a 0x6b616981ac82ab 0x206a0f2c1b50f95) (w 0xf4601b82d38d9e 0xfae399906f133d 0xf4601b882d07a1 0x1c45a8f3d1da9)) (q (w 0x372c35643f18aca 0x19c50c8cff1a26 0x27b21fcc69f08f2 0xd74184837d05b6) (w 0x1a5c0f7880b05b7 0xcb41fc88090136 0x15a42b2856307e2 0x39dc40b8f0f000e))) (q (q (w 0x3d1c50843098e12 0x1c8439f8fbb0302 0x3ec1f58fbb106e 0x161c7408f590266) (w 0x15a4184806b170e 0x12c1e88d1d1e1e 0x19cc7324037806e 0xde01b88188097)) (q (w 0x238a184c6a3001d 0x32ac4aa43d1831e 0x3c3c1e1856309ca 0xde01b87ea87e3) (w 0x19f418084e707ed 0x29143c289210026 0x22842fe88df058e 0x3c3c05e811287f3)))))) (q (q (q (q (w 0x2f66a786ab11be 0x1ec468983ef1c61 0x222a089c69f0652 0x5d46f688911076) (w 0xb1c033813704ae 0x237c0cc8bb51142 0x5d423b815e8847 0x204c25c869508c7)) (q (w 0x32a232c0671022 0x11943e8881b0dba 0x108a065c037102e 0xf743f04423a06e) (w 0x3d5c10f44658fb2 0x108c23282bd08ef 0x11961bb88df0332 0x32c40583dd1025))) (q (q (w 0x223402988848197 0x21dc029887488f3 0x1f8402987de88fb 0x222441d8882898b) (w 0x13861f680530cc2 0x230c459852907f9 0x3f2441d8b791116 0xdc1b284e11122)) (q (w 0x119419683ed08f2 0x237c2118199098a 0xfb406584791142 0x206a065c809006e) (w 0x22221fec0371226 0x34fc1fe44238aa2 0xff60658423058e 0x88460d8051099d)))) (q (w 0x50c07b81cb112e 0xe0c461830112f2 0x228446f832d0332 0xaec1ca81cf117e) (w 0x15a41f683650dc2 0xa1c377058e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,712789),(5,127008962437172),(6,100609676443681),(10,46732801024005),(16,125908377215129),(17,12953264180),(18,116561655931021),(19,132506520821961),(22,70126146885093315647807548),(23,15436062833),(27,131951596478517),(28,4764934151),(30,7895855035226115022873),(33,594280739692569760836153147432),(35,103364361871412),(37,67626743799881),(38,70126183936238790938525736),(39,626470506219318860588716105780),(41,7933054824773782511656),(42,216195324518277127),(44,7933054824773782773813),(46,2515291168793651197771593061597224),(55,8322342999),(57,9076766458802043297844),(58,79723788034088),(59,16980287575),(60,84121834545192),(61,8523427204579470811176),(62,110510717607976),(63,1031424928371318836),(64,80274080735272),(65,7969916788280344584325),(66,84121834528808),(68,1031434827398684712),(69,418877101442629640),(70,72846340961481333920702609),(71,110510650499112),(72,110511187370024),(73,118211795820640),(74,20771662165438844146949379631884861472),(75,972888033383882887),(77,10805051408),(79,1139537709519003701),(81,29319144598010040722595844),(83,139103321989303),(84,1044926384022028328),(85,1040455223679312073),(86,62266690256615718287179910),(89,34155881083305463906639880),(91,8781690629361354981415),(92,12012937238),(93,1139532216122646624),(94,2535581005736155810919907594772521),(95,62871669612198455084646532),(96,486444291267928137),(97,4612118415124678221884),(99,79171347292193),(101,37222075656896761452010553901767262233),(104,309501634506926831462938378244),(105,8449478081103512387636),(107,309518863434079988981044748329),(108,68726322372661),(109,69823915677937673894011027),(110,70126147164345635039248436),(111,14161494171),(112,128108608659496),(113,84122639949876),(114,7969952807179208827027),(115,117107988783156),(116,84122639835188),(118,117108257234996),(119,117107988668468),(120,8449577165794013380660),(121,1576312651909808205),(122,954845044417790005),(129,1013427026428895272),(130,252570296601189078507450646568),(131,74357793388417197140197542),(135,824242854582886440),(136,1040450275608043652),(137,309519165185860993329194770473),(143,563002735751503948),(146,563017030543646797),(149,69218936119666560752844852),(156,4706083593995028985776418560475268),(157,7859002109165579575348),(158,37480426938620308894425134),(160,22065110055971899555708953),(161,328070587734237507343231219173716119691304),(162,3579087231798605160489),(169,9445746344382509490209),(170,1013427572224737344),(171,1139534415212847257),(172,8043618173639053164686),(173,1153060607929049304),(174,8892371075657509290024),(175,609131486839204220631032995848),(176,1576312651909865550),(177,55530236583941),(178,65289595187043687904518288),(179,8449577176790337634356),(180,9445872500154503340192),(181,563003284097769497),(188,9335137999664482885833),(189,864744459668365337),(190,2535538904591296874710678026518544),(191,1139516820878655560),(193,84024144933895957916082194),(199,4132570628148563394604),(200,1013430875927552145),(202,62129319616557),(209,454917444138770437),(211,563005485335617581),(214,397495997264963559268617731084977180975110),(216,95118829191208),(217,4990005140187978568627219251593241),(218,4575287961427445661740),(219,90718635196456),(220,4501510013222381797420),(221,5111761500558383110025378012373032),(222,37783064393052364340650006),(223,125905692565556),(224,14363041916),(225,125905155432500),(226,67073900716079),(227,1026915284114505769),(228,4362559541),(231,1013426472713093184),(235,463910897015136263),(236,30240126918663),(238,2089335803178282575892775856046104),(239,1031441424602669108),(241,563017030140862524),(242,307042377564235667984081035270),(243,100617059360808),(244,96218475716648),(245,127005338427432),(246,100616522227752),(247,127005875298344),(248,127004801294376),(249,1139543211977056444),(250,139103321989172),(251,3173213809135472132100),(253,819750800901324841),(254,69521167628617264013770793),(255,2687555616678966790126412044116633841499684904),(256,633901773564580930594052374703),(257,33854018585804027250221100),(259,1062976521021718568),(265,304566196065992861403371143193),(266,139102583701558),(267,130299712036944),(268,968390481539768373),(269,1049422835011190824),(270,792724804889280552),(271,1044931881714614312),(272,8560081975006121230376),(273,1107986125325435030),(274,1044931881714384936),(275,1044931881580167208),(277,309518863434048459936100737077),(279,220455974060076),(282,968329999273082920),(284,31133566480225695843794948),(287,272377942098461814094416937000),(289,30225359338370646485041156),(290,12953329760),(292,132506789158952),(294,4575287961426908790828),(296,563002736221274197),(297,12952436760),(298,5132043907441582737923590617227304),(299,168797002947956995498287926625187227811844),(300,3394588265863446962200),(301,125352715100269),(302,81922609545268),(304,6912614447),(305,9335137995816191041589),(306,508950742049398831),(308,18777576760563608337073105003390361644),(309,4888650045273899197649841059971124),(310,12819341489),(312,123155503390753),(315,7600779218981177393286),(316,76473450461726246140805320),(317,120960977658043),(318,633901772789281669218575032353),(321,14905424110857367175174),(323,626470506182420872690228863164),(326,1108004270018576531),(331,62129789476909),(335,90169886793780),(336,106114751782952),(337,6457081081462711713832),(338,132503030849576),(339,1085494519158989007),(340,37783027504065619404734508),(342,41875550220003123967808216567165026344),(343,1085478024068079751),(344,132503030833192),(345,126458199507046),(346,9076667382909312073768),(347,77380144830940816776470673),(348,106114751537192),(349,132504104607784),(350,132503030603816),(351,76473450466227646342176944),(352,563011532918104124),(353,76472860093845647872565441),(360,19647000108274715887550470),(361,684615319927054389),(362,12282388532),(363,12550823988),(364,12013690932),(365,74356059196289492532330536),(367,4612194986215491715130),(368,270246217769164845),(369,1753300),(370,463914746983424007),(374,123708011053128),(375,508967238280945737),(376,103366039732276),(377,534854480019612990823908458548),(378,97867541938228),(379,846774597487591476),(380,103365100077108),(385,9076870067983295496291),(387,104465886920854),(388,1040449725516628100),(391,9076766462650870865972),(392,9335137994716479037604),(394,626467483646488388125866663961),(395,135804115271734),(397,32989308706842),(398,2535541388028047405901083754987552),(399,132505782591689),(400,5192923329040936284947638702899240),(402,1040449723704950919),(403,10810246937490304999433),(404,563017031214342189),(405,68726725025845),(414,76473081517822177854128181),(416,4575067281746565644332),(417,8412152194057900466201),(418,37480832969660160476160058),(419,139103321989174),(420,139100906020916),(421,2515296120555173560501327949799492),(422,8523368657783106977924),(423,307043285439336132455581483014),(424,139100905906228),(425,16980295764),(427,12684894273),(428,68723839303727),(429,9076829514694921470004),(432,68010194893611052574179473),(433,463926289104052231),(438,309518863544652350538161266710),(440,1013428127752708249),(441,132506789388328),(442,128108474212392),(443,132506789404712),(444,4575301493667005915189),(445,62127776063527),(447,77380587476217599253413928),(448,128108608430120),(450,123709488275510),(454,563005483926495240),(455,4612149937022662271020),(457,382849953690755077),(458,1139534413735321653),(460,4169401051608017969184),(462,139103523487844),(465,72544072604082880648913042),(466,1085493419445952713),(467,8560302678328783478967),(471,74357239914028594581651601),(472,9335083949869669654580),(473,2515298598550835377058386100469804),(477,574473094970082798742581878982),(479,50583239622709),(484,26391030841349),(485,1480759518735630159382039777918980),(488,4612190477664639107116),(489,8892299031260832145448),(490,563009882509713444),(491,8707908163813706997813),(493,8449626689443103252565),(494,3763572675938422685721),(496,1108003719927685255),(497,549493036313665555),(501,982955220793479184595938246662),(503,8188207151),(504,563006584109211701),(506,6612318096553315727870111797805062),(508,20771662140680950387683910528713211944),(510,289950819636776977422481974837379995074585),(511,1044962112981884953),(513,62129319837743),(514,4362444832),(515,55531041890309),(516,10322937016862058678005275367776053763666482487302),(518,33249260456033940211613740),(521,1819489987679658030),(522,224306412503116),(523,9335137992517053243593),(524,562979093499682824),(525,65289004846184688071655570),(529,14362312790),(535,8389451823),(536,19345063864337629121290247),(537,3691421703),(538,3579010654109580845060),(539,76473450452709699157786676),(541,563012082606973001),(542,626473225712081155448010891317),(543,66800826099900788803485832),(544,122407318197095717618630660),(545,7969961775891730587701),(547,3726625152293264719880),(549,6815169433920379027678899676250128),(551,1139543211977179352),(553,1040450275608510599),(554,5192905997880644498999327881298070),(559,1085494518219399313),(561,609131486839280781824228466696),(563,20605326119328444036092139734431039492),(569,9298239993615932465245),(571,8560081973899294056488),(574,67707668218673696745103400),(575,3800466164085841895449),(578,3394583760066339667993),(579,77380587593332633129156772),(580,9076770979989695553619),(584,1139534415213011127),(586,30528070413127668145135641),(588,123709689569425),(591,8560320698773867495464),(594,8892375584755567099944),(596,279805582334349753724082651168),(598,1135024761089998908),(601,8188125231),(603,14351972260597132320786),(605,37783433377477285139619905),(606,7084238830028674629696),(616,9298113859840010592280),(617,5192923329040419722055532677595176),(620,2271810629665761341916591599796233),(623,132506252222516),(626,68724644716614),(628,1130522268155822230),(629,47834259382294),(631,118761685827734),(634,9076811512392449597590),(646,959370087005102132),(647,8892362092100639424552),(651,53882311630898),(652,7969961797884983705633),(655,9335043396577402855492),(656,55529901105197),(657,7969961801733610045575),(658,68727664549933),(659,123709488275657),(668,2535581003922877761965156278419502),(669,1567320846489067604),(671,37480279454750158468251680),(672,8560329705974398378119),(673,1153045213960806560),(674,139103321989175),(676,9335065929424181928096),(679,53331213099025),(680,2072790),(681,138553499295956),(682,9076843046387410673871),(683,33853944789819433645621292),(684,2535578529552997117917126090424328),(686,7969961774242463006743),(698,238718269719232517),(699,454914145603985449),(700,8485831066918513311769),(701,72846303851798961427906600),(702,1044961021926613044),(705,7932924201697455186054),(707,68723033874473),(712,2072663),(714,79169199546393),(720,2292135137996457094706871322853380),(721,68010194893609953062494260),(722,1753173),(723,17593863954439),(724,9445602263833278537888),(727,30226281761146573642842116),(728,1085491218744877209),(736,18611220419660878860834362446597111824),(737,9335065932723656401095),(738,118210453495986),(739,76473007717344430653481012),(742,97926681156481205154676740),(743,8560194570494497988648),(744,9445746393866841956377),(745,72846340961486832418758792),(748,74356907868122318575288452),(750,463926289573814279),(751,4888630231885561420267159282720808),(753,8523220017553651859496),(754,1824008432324231172),(757,4612077873380773568558),(758,37783101264018117254135852),(759,139104395731104),(763,4169401049956871249925),(765,56631627472966),(766,1783494176009527342),(769,37480832969673354212917292),(770,463918594066292761),(771,132503634845736),(772,574473397053909695616869638196),(776,1842040971433844782),(778,34156213048132647935868944),(779,255035295166737638533330313220),(780,9335097462319832473640),(781,1031427681042202664),(782,7382818854),(783,70124560519167615516966952),(787,8892371100951109099721),(788,508963389318815791),(793,90170222338100),(794,8892375605649576943782),(798,563005483121025065),(811,1013428127954141332),(812,16948833462204113462208488191410880516),(813,9335137994714801250492),(814,35737685041184),(815,7382671428),(833,1013430876867567812),(841,8301994206003068969000),(848,8389492827),(849,127008023134343),(853,562980193548214313),(857,68727060570172),(858,495452588557656105),(859,138552692973661),(860,2535578529251798802295830041952297),(863,563005485268770853),(864,77380587498685013277876277),(865,37783101327068511701778476),(866,23112671041454596913579837691978280082776971870233),(868,968374537145385126),(870,138003206561942),(872,9076883578784056729640),(885,213856219611140),(886,689131016531509288),(887,216055242866692),(888,1787951593732325385),(889,3689596541861158395908),(890,213858904293420),(891,222652312633348),(892,3318039),(893,224851335888900),(894,7933005263191407771796),(896,3252489),(897,3318025),(898,3350793),(899,3219725),(900,68727060570165),(901,1031386441974095889),(903,3252503),(904,2535603291679657148182740796514348),(905,1153060608666992819),(906,3350807),(907,1139543211977138389),(908,33853944789827131569438764),(909,3350811),(913,3318049),(914,3350817),(916,3252517),(919,255035295092896613544600215570),(921,3252519),(922,3285287),(924,42041541450294679814041758599604732105),(925,216057927548972),(926,8855477612803018834121),(927,217707194990636),(928,9335137974922853712048),(929,222105241501740),(930,224854020571180),(934,3285297),(937,213861052039244),(939,220458121805900),(940,309519165702428367590812663852),(941,46196027622608640038666204618059489286),(943,32946623172764510001225752),(945,8301994206005082398760),(946,33853944789827131770781740),(947,3252549),(948,68723168157741),(949,3318085),(953,3252551),(954,3285319),(955,3318087),(957,222657145061452),(958,14942268070955837972498),(959,217709342736460),(960,14757800630218742456338),(961,15052948535398095282194),(963,7969961830873352577064),(964,1071983720276615208),(965,3318097),(966,224307217989731),(967,216060880781411),(968,463918595274366998),(969,7932969247040047595572),(970,8523364136589279526952),(972,8486475169635084066857),(973,3318109),(978,3318111),(979,7859137218253643218984),(981,118761685827763),(982,3542193746401441775692),(983,59380406329385),(985,8892371098750474723463),(987,959377234770149510),(988,432396697357418572),(989,6166129832889946322975906448220165),(990,117661972742198),(991,33854018585804027250196524),(992,3006759),(993,138542827675701),(995,32946955209650388519141380),(997,2213848004917117394950),(998,1040457422299242536),(1001,138847336004556071919163742092154506379268),(1002,117661972824128),(1009,436895898267099168),(1010,69521536631058230173442089),(1011,252557299467982552382476451879),(1014,8449581681490282053765),(1015,563012082606972981),(1016,37480722248663321169739820),(1021,1071912793118523432),(1026,534854478174825994559834030120),(1027,1031430429486719028),(1038,508967237811183693),(1039,623994323872435739229776412712),(1040,20771662165439751099645084773223088172),(1041,65289410539440819476627496),(1042,7969961814377993478247),(1043,972895727079268455),(1044,11878801468),(1045,139103255052384),(1047,125905154768936),(1048,97926681115942210632744964),(1049,212949263467218826628199448582),(1050,463926289976598566),(1052,932349587208978577),(1053,1139543212379906212),(1054,432395048022818892),(1055,968384433756512296),(1056,33539064520726),(1057,56628003282952),(1103,563012081533165641),(1104,4026982453),(1105,105559626096665),(1106,6174711827),(1107,2515258979331090100191407926362156),(1108,8188207207),(1109,72544072604082880648913049),(1110,9445746395516713492633),(1111,65289927079802283383455878),(1112,3691421718),(1114,8389361724),(1115,279807697290302658488111005712),(1116,10268893316),(1117,4575080792545649139758),(1118,98531513046213137300832328),(1119,1134995625105686592),(1120,1013428673683046536),(1121,12953575596),(1122,74356907868128915645153412),(1123,8449577176787116400692),(1124,59380406329349),(1125,9445818456958974894273),(1126,33551454891329966674599942),(1127,846760851511083048),(1128,977365238222078024),(1129,7969682573058013659200),(1130,1040457422434017446),(1131,106115557081140),(1132,1139534414206214216),(1133,1153045214162165920),(1134,8523368657784919367833),(1135,3691421732),(1136,15054367190723140051041),(1137,1024110),(1138,65289853472966674903105576),(1139,9445818456958974992544),(1140,222659359653964),(1141,7969952794534355320872),(1142,25993934493259411985842180),(1143,70126183859667699789512744),(1145,10805780576),(1146,76473450434699699231654041),(1147,15905824860),(1148,8892375573758436868136),(1149,1031424929914322984),(1150,9445872508951536042172),(1151,21442154643463),(1152,968380035039117478),(1153,3320765255823988736044),(1154,117110606028852),(1155,959370085729984564),(1156,968384434159108228),(1157,123709488152729),(1158,68726322372668),(1159,990910129816936500),(1160,869296994543566888),(1161,9335137992516717682876),(1162,88255274419400942389862404),(1163,70126183859674299409661992),(1164,1013428127484412057),(1166,8560262140434176327816),(1167,8892371075659052679208),(1168,37936842579973),(1169,9076770979996205916295),(1170,74357793388417197140459718),(1171,8486470664931112648758),(1172,309519165702374333741468598316),(1173,68727060865116),(1174,109412614987874),(1175,7822144650911939199040),(1176,14905261975772955222054),(1177,1139534415010627648),(1178,9445872497398072647721),(1179,60480052543567),(1181,72846340961463739788476456),(1182,33853944789828779494457388),(1183,1139543211977146573),(1184,5704810547),(1185,14941975299592166645766),(1186,1040457421293019176),(1187,62129320009798),(1188,6493974569610130808872),(1189,1157557610485874752),(1190,968374536339898420),(1191,100615582834820),(1192,2213848004917117214724),(1193,7969898769480768733329),(1194,4612149938672131063852),(1196,77380587593332633128894628),(1197,9076816018191838306356),(1198,626470506440724837014913581108),(1200,33854018585810625662386222),(1201,108307264643142),(1203,8892393618947298459688),(1204,68010231787098102293971092),(1205,76171182117838041390915780),(1206,139100905914420),(1207,563012082606710825),(1208,9445818456958840610969),(1209,8187682863),(1210,84122438541352),(1211,1139537714687353033),(1212,3691421734),(1213,10134659209),(1214,432392848932454476),(1215,1107986123714625588),(1216,454892702644117542),(1217,7969952794534355206278),(1218,8389492828),(1219,6644473924),(1220,62129319632937),(1221,454910296507981865),(1222,68916741670850387210453124),(1224,8855464076159572877366),(1226,563017031214440493),(1229,1031448024424554697),(1231,218254266122244),(1232,1040449724912705686),(1233,50583239565348),(1235,1139511322648936488),(1236,328801260268757017),(1237,84122438606985),(1238,68725651284021),(1239,37783101241479225107726340),(1240,10133700633),(1241,68723839295520),(1242,109953914503193),(1243,68727664648261),(1244,990910679572848773),(1245,8892362091551219982469),(1246,103366375276596),(1247,1107986123915943988),(1249,508960089106333704),(1250,4169401049959085973529),(1251,968374534258720808),(1252,436899746289295377),(1254,56628540219439),(1255,88255274626574772458553348),(1256,67627213692996),(1259,8560194579840212541480),(1260,454910296977907782),(1262,105561505325109),(1263,609139345632466079588280598568),(1264,70126147164364874680680500),(1265,553996086185402441),(1267,6752071343057886642217),(1268,118761685852295),(1269,30240126844950),(1271,47833453879318),(1272,70125999554385140944257157),(1273,3726571094801937383449),(1274,1013430326977044532),(1275,131945757810729),(1277,69521204526588667880062992),(1278,87970930647182),(1279,118211795673241),(1280,113260906021007),(1281,3800358072196287201305),(1282,1787959292192882713),(1283,8302025743848468701344),(1284,138542827626549),(1287,972895723924676649),(1288,328789163828887577),(1289,1040450275608510671),(1290,140750441553972),(1291,1153060604707446836),(1294,1071983720276877513),(1295,972895730301067411),(1296,55531042054180),(1297,900799093062967305),(1298,8302025744948517216416),(1300,1819489987478298665),(1301,309518863433985402392948359212),(1302,1107994922022486151),(1303,131957435981998),(1305,443777057683087131073410541561476171431961),(1306,9076694401206528942132),(1307,508962289807433805),(1310,8707908163809546305621),(1311,8560320664683168890965),(1313,1153045214161248289),(1315,68727060865084),(1316,4990062091780815136696132941717512),(1317,972865490711134341),(1319,7969961797884983779461),(1320,436895898266763281),(1321,140750441906321),(1322,11953940565911451246596),(1323,972865490711117864),(1324,1139506374780420148),(1325,14832083004),(1326,109408319979558),(1327,594281042772628935630511308840),(1328,1040449721154461736),(1329,1108009217821417622),(1330,1787976884512931844),(1331,9445872513900143747260),(1332,1135039063399112893),(1333,3557171245),(1334,9076843046387410083975),(1335,71335183677888220447023154),(1336,56631425687559),(1337,7969952822025031721012),(1339,124807187562548),(1340,124805576818740),(1341,968391031027605556),(1342,8892371100950437871782),(1343,247727119315296265),(1344,8449622214436684669076),(1346,8892344059559316553780),(1347,4169319985165457760281),(1348,391843406902665221),(1349,97926681120450758465617924),(1350,68727664771117),(1351,9335183005420361007156),(1353,6751837129488111837209),(1354,62129655570480),(1355,968391031631585332),(1356,105561505374261),(1358,56631627399206),(1359,508960089911697440),(1360,1139540462862303355),(1361,118211795820727),(1362,127008090284164),(1364,72846304040972138493051015),(1366,53332555604016),(1367,29319882602904070756810756),(1368,62129655119919),(1369,62129320009773),(1372,562985690569449504),(1373,55529364168745),(1374,1085491219684466881),(1375,30226466255621554296102916),(1376,508929300431577105),(1379,9298185943824139460677),(1381,1139543211977179281),(1382,1139543212245393585),(1384,117108257235078),(1385,32946549349750620708782124),(1388,1787969185918369801),(1389,972895731106373785),(1392,851278742642139177),(1393,10805780496),(1394,77380587593334830742864048),(1395,8523409190181364228249),(1398,103366039478324),(1402,508960089106317320),(1403,68726725288021),(1404,9445602263833748308143),(1407,46733808074805),(1408,68725651243061),(1410,463924641380319239),(1412,901179),(1414,50583642480708),(1415,1787959290313760772),(1416,110511187443849),(1417,15906611325),(1419,1837530776884428881),(1420,1031444175731146949),(1422,98531217821736868141146180),(1423,155037179535383),(1426,8560329699925943304231),(1427,2361457992901419450412),(1429,3173083187703512612868),(1430,508942496047636512),(1432,118207634522244),(1433,12819292332),(1434,118209782268051),(1435,1040450275608510614),(1436,3579051198604076458009),(1437,37480722248671019093557292),(1438,59929558425677),(1440,745557),(1441,972895730502090884),(1444,77380144848943670346776751),(1445,1139540462862303419),(1448,3691192339),(1449,563012081197359145),(1451,51132995616845),(1453,7584145446),(1454,9335178530958864982098),(1459,53330676416537),(1460,60480052191273),(1461,118210855485512),(1462,56629546901545),(1463,3726625152843020312601),(1464,15089684372816524361732),(1470,14905216937577322717223),(1471,139100905013300),(1472,127008023158985),(1474,990910129817329812),(1475,40134926139417),(1476,55529699713069),(1477,9298059801247560761369),(1479,9445818463005818880122),(1481,3691388975),(1483,968374535333232772),(1484,33853465129440271045066768),(1485,68726255427661),(1486,247727118711201797),(1487,68725651284027),(1488,563017030409134125),(1490,33852284393686771224117264),(1492,68726255394893),(1493,1040450275608510665),(1494,30239321432071),(1495,981902929958609095),(1498,40135865606151),(1499,9297717512285738139702),(1500,4501496501875354517541),(1501,59380540940324),(1502,22542136057861),(1503,3726656680789526233092),(1504,126457260597391),(1505,6913015887),(1506,106115556671540),(1508,70126220946838673564442760),(1510,475422778704764485921533329460),(1512,55531578957860),(1513,247720521641435143),(1514,968378385771675814),(1517,139101174472756),(1519,1031424930250530868),(1520,56631627014151),(1521,990910129817288852),(1522,12684107808),(1523,360328107062009881),(1525,14295203927),(1528,1040449725718405270),(1529,1085494519158644788),(1531,117107988676660),(1534,68916741670855888258367620),(1535,55531042119757),(1539,138553499295951),(1540,9445872508951535780027),(1541,1787959291387576345),(1542,77380587633869974691758132),(1544,27179884620),(1545,26575904844),(1547,1108003719927218247),(1548,36876259338863704371839020),(1549,8560329699925943435414),(1550,968391028007673908),(1551,7969898751338826735668),(1552,486444291670548557),(1553,968391031362986036),(1554,7121298999746992087065),(1555,8523368657784918974599),(1557,135800693096500),(1558,8560262142083443769477),(1559,972888031169290375),(1560,463901001410486308),(1561,7969898751338826883204),(1563,4787215711312250152694669764755508),(1565,53331616145476),(1566,56631426146377),(1567,67076786708530),(1568,3800421132487614603289),(1569,309518863323345474195762356268),(1573,391835709717291015),(1574,56628540227631),(1576,2089231806845254059076751080964100),(1577,56631426162767),(1578,114912320364612),(1579,88255311515560969450618884),(1580,55531511914501),(1581,563017030878896181),(1584,9076770979995937505430),(1587,9445746394416597754016),(1590,549493036447866899),(1591,55531511914569),(1593,1108004270019068057),(1594,1108009217821393049),(1595,1139537705760907317),(1598,135254427492499),(1599,508960090381033489),(1600,20771662165442471736186579746395111468),(1602,1085491218207924276),(1603,972865490711117959),(1605,8388993063),(1606,104465886683271),(1608,9335178527112722612397),(1611,118210453495860),(1613,1108003719121911891),(1614,1085497268072390820),(1615,12282159236),(1616,9076770979996407218326),(1621,8389042221),(1622,1031445275377049801),(1623,116556621946973),(1626,508946894630887441),(1630,563002736019947596),(1632,9445818456958974894240),(1633,1085493418036633764),(1636,990910679573217413),(1637,7969952809927987896372),(1641,1153045214430691481),(1642,1139534415213011140),(1644,9445818456959310553289),(1645,9335137992517052792977),(1646,972895729965277332),(1647,441397847553171511),(1649,8781695141208057897161),(1650,118211393167513),(1651,972895730300665988),(1653,8449622216635707891872),(1654,307043285955912527111399260236),(1656,55531981676597),(1662,53330676359185),(1664,1108004270019068039),(1665,118761685901447),(1666,68723839262773),(1668,9335137996365948010660),(1670,968358592548855860),(1671,1801487135586017298),(1672,1139528917520589001),(1673,4612235519709502054408),(1676,463918595274367001),(1677,138003206561927),(1678,8389533799),(1680,564565947324785437817053544500),(1682,7969961801733610037300),(1684,1835095),(1685,116558232870965),(1686,8781695141207319584934),(1688,135802303840308),(1689,1135039063399170237),(1696,972895730300821639),(1698,10256777044790389964818),(1699,1108005919353659542),(1700,62128917061649),(1702,72846340934460285912645768),(1705,74659729681894429093560372),(1706,7969898763983680381063),(1708,5302198280),(1710,9335137994716412084412),(1712,8560320698774203703348),(1715,972885831676248197),(1716,1139548160517439581),(1718,55529028624425),(1720,116009483796532),(1722,46733271146501),(1724,574473397201542205999301558324),(1725,131957436039345),(1726,67077793480751),(1729,18611443501404090506708285361907638296),(1730,224307687694414),(1732,88859848212345678522023942),(1737,119859586490514),(1738,123709689569481),(1740,70126147164364328548991125),(1746,1013428126947401881),(1748,123705863905344),(1750,100617059352726),(1752,118761685573767),(1754,9335137994716411928752),(1759,12483657775),(1761,2662693),(1765,37783101318059662709833774),(1769,88859848225856477404135430),(1773,9335137996365679403184),(1774,8523364151435908554902),(1775,1139534415213011092),(1776,123709488177287),(1777,118210990121095),(1779,1837521980522930254),(1780,463926291520200745),(1782,55528894382085),(1783,463893304023654407),(1785,9224480048822248685746),(1789,47833453633555),(1791,33539064520742),(1795,47832447000584),(1798,139103322218702),(1800,6644531285),(1804,1153045212618424485),(1806,88255274414892394825711620),(1809,118761685328007),(1811,127008090284179),(1813,7382425622),(1815,14499523692989178331142),(1816,391854952915779628),(1817,4027015221),(1820,30829305680793252013326340),(1824,68723436593188),(1825,21762140573662811898560516),(1828,495452587550883862),(1829,508963386433019926),(1831,118761685704851),(1832,55528894382121),(1835,968389931113570457),(1836,3542193746401240399948),(1841,7584186447),(1842,55531042127945),(1846,13503521126143398363185),(1851,47832447229977),(1853,68725986992210),(1854,963883583378350217),(1861,56628540252201),(1862,463901001410486280),(1865,62129655259183),(1869,68723436609589),(1875,14647264289761727758386),(1877,7969961814378463568008),(1879,47833453879321),(1883,56630687752233),(1886,1842007985816510510),(1887,240188478282967622498522669102),(1892,68726725238869),(1894,118761685827737),(1896,328789163828871193),(1898,8389492796),(1899,162179173105668),(1902,34156176249234388490338350),(1903,127008694263961),(1906,17531453733450004876681220),(1909,27204004159657834113449988),(1910,1567320846489067599),(1911,14647174208971610841094),(1912,277317913642401565425711497232),(1915,8302025743299115614368),(1916,563005484866117705),(1921,3726683708984293662752),(1922,1787959290783539204),(1924,8302025743298780012704),(1926,29017540436006924584230928),(1927,8389091381),(1930,563017030879060045),(1932,360328106927792153),(1935,490945691066671136),(1936,62126769537065),(1940,68727060570157),(1942,4575224926977527496780),(1945,4575224926977527496773),(1948,30829748429675369062522886),(1951,563017031214809165),(1952,123709488275639),(1953,7584145478),(1956,7584145467),(1957,1040455223410860182),(1958,67627347927078),(1959,4575080794195117850668),(1963,11207630901),(1964,47831507476487),(1966,7583948848),(1967,68726725025851),(1968,62126769250321),(1970,37936372719621),(1973,30226281806193013062418436),(1974,1112516666678870180),(1975,9076694401208206639236),(1977,37782363340203724858834988),(1978,1085497268072390852),(1980,1040432131183337622),(1981,499956188252135446),(1984,62127708954665),(1985,9482765964655509372982),(1986,508966138433806377),(1987,4575224925327924543566),(1994,441397847553171506),(1997,9076667379610442629270),(2000,9335137994714801275044),(2001,35737685041193),(2009,88255274473445787856863236),(2011,132506252427473),(2014,13429788191944442880044),(2015,88859811120687052333850660),(2016,30240126869509),(2020,1157564208629153856),(2024,508966136890007593),(2028,4575080794195117850661),(2034,53329065615377),(2035,1736791),(2044,8560329707621518287023),(2045,8523265057399156080806),(2059,972878135564640392),(2060,35736879570961),(2069,4706086072897458949499553295024261),(2075,40136536694801),(2077,34156249905595844747378692),(2079,29140413915141),(2080,83569393803297),(2083,1783455692431409196),(2093,3557064723),(2094,3726535069854014488582),(2098,139103053717710),(2106,53330676514841),(2108,35737282355232),(2113,62126769381408),(2114,141304224686144),(2115,4169419077551936315397),(2117,436889300391763993),(2124,9335025395928359600324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ee20e827b0c0d 0x72c31a821f1c1a 0xddc16381f305fe 0x237c0cc88a1065a) (w 0x72c15e821e8707 0x219481b82ff0fd2 0xb1c46f81990706 0xff440b814306ee)) (q (w 0x202406580370846 0x150434783248197 0xaec252821f0b06 0x202c0a1c1ef06ee) (w 0x15ec158893a864b 0x2cac82d82b18332 0x14402b806101ee 0xddc17d81370262))) (q (q (w 0x205c192881302ee 0x15e40880cb006e 0x1b6c40786c11029 0x38341f686db0642) (w 0xdc1bb81ef0c6a 0x15c40b8f411036 0x15e16988110196 0x26a40e583bd14f9)) (q (w 0x3dd40cc8389041a 0x186035860b1076 0x5c42f78d6d10bd 0x204c4048b872116) (w 0x1f4a065c057006e 0x416c4f9806b177a 0x2b84529420d8342 0x228c36e87d11202)))) (q (q (q (w 0x27cc0e5820d02ea 0xbec01b8061102a 0xdc03080cb1026 0x32e408881700ae) (w 0x18440a898b101d 0x205c0658811062a 0xb4c40d8057006e 0xcec3008ed480af)) (q (w 0x205c19288108197 0x25cc645820e841b 0x3c3c1e843218d3e 0x191403583210832) (w 0xc9601b80570643 0x239a19dcf3912f1 0x15a440586e1048a 0x3c3c5da833a8707))) (q (q (w 0x15c34f81c50ed2 0x83401b433b9012 0xe41fb420d8676 0xb2c2cd8ad920ba) (w 0xb9c175873f0aae 0x316c21583591956 0xcee19b88b50d3e 0xc9402b80d90419)) (q (w 0xc966828808841b 0xff61068e771011 0x87a106cd290419 0x205c1bb81ef1c32) (w 0x83440586e10576 0x15c190803707fa 0x3c3c19d420d806e 0xdc10686450643))))) (q (q (q (q (w 0x19c231405780ae 0x4194100864280cf 0x182c333866f08ae 0x3bac66f420186e6) (w 0x58c106cb510ab6 0x2c1416388bb05ce 0x1b7410088150b16 0xb1c62685b31036)) (q (w 0x14c40582bb0986 0x204402b803707da 0xdfc40441639026 0x204440d82bb0dba) (w 0xdcc4ac4201806e 0x58c100880a8677 0x2284196838682c7 0x252c2b48395117e))) (q (q (w 0xd1c40d42018576 0x202c0b180370402 0x15c42ab898482c7 0x24846f683fb08d6) (w 0x28144588b0f025e 0x1da41638c4d0e7e 0x155c35042019d36 0xf04237877b068f)) (q (w 0x24846f683f707f6 0x2814587812f0302 0x1d0c39f88b10e46 0x1da41638c4d1e1e) (w 0xb940d642018402 0x30444c2846b0bfe 0x1be439488e30552 0x32ac78787430e7e)))) (q (q (q (w 0x2b640c18132835b 0x12cc3a1873f0df2 0x60e82d82e90cf2 0x1a7c0c184b30359) (w 0x3c3c01b86450402 0x204c0b180571956 0x17c47db8b8e8307 0x18bc2b385130d42)) (q (w 0x1a7c3a188e30f4a 0x3c3c370842f0ad2 0xdc0c182bb1956 0x5820b1c16300ae) (w 0x1d0c47187a50c5e 0x58e0b1880a82c3 0xfdc1e080f30901 0x1e9456c892107f6))) (q (q (w 0x11fc39f8c510f16 0x2d44120832f0826 0xb1c62688df1142 0xa745b34183a06e) (w 0x2d9a0d6c73b0e92 0xcbc0d6420184c2 0x5dc32e90370282 0x273c53841418402)) (q (w 0x4cc085800117c2 0x203a0d6c72915b2 0xaa65db88131226 0x3ecc1968dd30472) (w 0xc00282cb12a2 0x1be43948733035a 0x15c01b87430e7e 0x3e1c15441ad82c6)))))) (q (q (q (q (q (w 0x19cc352832d187a 0x98436c83690ce2 0x19140a081830c62 0x6b40b18057006e) (w 0xdc32281410306 0x204402b81630392 0x1654565881a835b 0x203c26485290473)) (q (w 0x58c01b8813070a 0x197440882e70cf6 0x5040c181ad066a 0xdc322805702c6) (w 0xdc32281630642 0x58e10a88548283 0x5040c1c3f100dd 0x29ac7a7414180ae))) (q (q (w 0x3b4417582c904c2 0x2e1c0bb819f207e 0x3d3c2da8f94835b 0xb9c0cd8215836a) (w 0x2cac165905b019e 0x210c7458133035a 0xf1c5c3817700d6 0x83c2dc88e2835b)) (q (w 0x6b47878587174a 0x5dc2a7806b1086 0x29ac76841ad970e 0x15bc5f342a98336) (w 0x159a0d6cb87035a 0x7dc10a42e58d4a 0x4cc7a782c9207e 0x210c15483c70f96)))) (q (q (q (w 0x1b620fbce8b00d6 0x1e9450885b905ca 0x1f2c0fb841306ce 0xaa45c383c70782) (w 0x7de0d6806b1086 0x1f2c173867914e1 0x60405a820e842b 0x1db433e87250b6e)) (q (w 0x25f441e8a550a36 0x18bc1648319207e 0x12545c381b51e9e 0x3a2c4218215035a) (w 0x108403581330552 0xb960fb89a917ce 0x20c42408eed1149 0x1e6c0eb8f65133e))) (q (q (w 0xd9c39f876b0f16 0xb9481b81c90826 0x7dc5f389a90842 0x8540d68495170e) (w 0x4cc1548e8b1086 0x10441a341d780d6 0x1b643d2862f0ace 0x75c199869f0e86)) (q (w 0x210c24a81ad042a 0xaa403581331d16 0x50402b80370c8a 0xde3f580570306) (w 0x15e450824111bd 0x50619a82e106d1 0x6a439f843314c9 0x71446f8f0f07f2))))) (q (q (q (q (w 0xb747cd41838d3e 0x69a0d6c6990246 0x322c4c041a78b16 0x240a0ebc69f12e6) (w 0x170411580691086 0x39044aa41f789ca 0x13942af81f70342 0xf0c00385630aca)) (q (w 0x157c03485c083ef 0x13940fb81a70832 0xf0c00385630aca 0x212c50e884e80d3) (w 0x22820d3c84710a2 0x30443a141f79e9e 0x193c6c28c7e842b 0x188c3fd422b916e))) (q (q (w 0x3d3c450822b0483 0x1d1410a840f08e2 0x13343be8cde842b 0x1cc439b856d0f1e) (w 0x38e40f08b9d1242 0x156c5a889790866 0x9040da422b9142 0x85610a822b1c66)) (q (w 0xaa63f8844b0ca9 0xb8644580a7112d 0x11a448186a50db1 0x1fc432786510536) (w 0x2232172c73b0e92 0xb843c4889b014e 0x103c07941a7834e 0x7dc0d3862305ca)))) (q (q (q (w 0x3ce10a87450f52 0x19f42b384af1a1d 0x1cdc39a878f0f4a 0x25e421981e10e62) (w 0xb24584845116a2 0x188c58441f78d4e 0x85407981f7034e 0x19442388b3a81e7)) (q (w 0x2e4c13286a50ac2 0x20520fbc62d038a 0x1fec5178809128a 0x97c32281f7102e) (w 0x109441e41f781e6 0x2e4c13286511eba 0x251417042158c5a 0x69c31f8a2f1012))) (q (q (w 0x7dc1f786a5042a 0x3ce32280f304be 0x22846f6843304ad 0x19520d3c2c711be) (w 0x31fa0fbcedd162e 0x7dc2ce829b084e 0x1d243a289031dba 0xb9c33c855b0e76)) (q (w 0x33c433e41f79e9e 0x42c23d80cf0a7e 0x4c409b803100e2 0x1c409942e19bda) (w 0x19f43c08005019e 0x166c2cb84cd000b 0x15b42b7829b0caa 0x1c3c3a382e102ea))))))) (q (q (q (q (q (q (w 0x1dfc3a987570e02 0x338a170c2e91bda 0x178c423884b0702 0x144213859d0b12) (w 0x12172c1370ae6 0x26421683970b32 0x1d3c3a687070e06 0x5d42b6829b0e92)) (q (w 0x17d432a827f05ca 0x6642ad82e108e2 0x1a9c6f682e9102e 0x3cc0d381f70592) (w 0x1601b862b0c46 0xb9c164856103ed 0xdc0798005036a 0x2665dc82e8800b))) (q (q (w 0x34b20fbc5a70261 0x21ac44082e18702 0x20240f7881b014e 0x7bc34b82da85cb) (w 0xb9631182e485b7 0x205a18cc1551101 0xdc07981a705ca 0x73c43b4005800a)) (q (w 0x16002824c85cb 0x19d43ae833f05cd 0x15841f7855b0ef6 0x18b440e822d845a) (w 0x419412a8846849b 0xb945db89271702 0x1124327859b0996 0x95618c8645088a)))) (q (q (q (w 0xc862fa8c210c9d 0x3cc17482551079 0x19cc35282150642 0x9341f786750ce2) (w 0xdc07980050c5a 0x102c260807c800b 0x13fc0558d9509da 0x3ce1ec83810d2a)) (q (w 0x1d6a002c0051015 0x856098813703ee 0xe642388f1f0c9d 0x7bc40442418482) (w 0x2044170880c849b 0x9363118817049a 0x904126881d0731 0x25e2120c17707ba))) (q (q (w 0x36545e442558fce 0x26423488e885c3 0x19443298fb30bea 0xa6402d82cb019e) (w 0x1be438182150216 0x1ca40fb81370262 0xa665c0880c8133 0x220c44080bb19d5)) (q (w 0x2edc407829910d2 0x103c22483b28177 0x2ee05d8b410ace 0xa6640782991021) (w 0x14f47ae8367077d 0x33c451b8b410ef6 0x2640b880bb0532 0x1e743d48255049a))))) (q (q (q (q (w 0x7243a287430e7e 0xfba04cc241102e 0x18b43298f5d0426 0x1404c82891d26) (w 0x8ac45d4005806e 0x6a440a4099834e 0x20ec04c81d904ae 0xb1c46f88a10332)) (q (w 0x215c0a188468133 0x3dc59289788177 0x21cc444830107b2 0x2661bb82c70132) (w 0x69e404817f1015 0x21520ecc8190132 0x76444488650286 0xdc40c88170132))) (q (q (w 0x2af44464099800a 0x204a0ecc86f10c2 0xe5444542138706 0x3f412b840710be) (w 0x228446f82630602 0x764163821305ca 0x21944a588ca83b3 0x7660ec88731122)) (q (w 0x226c430817f10a1 0x21740a1884c8427 0x76410980bb01e6 0xdc40c80990632) (w 0x4a460d4099800a 0xe041ec80bb83de 0x21c444c888710a6 0x7664d88bf08287)))) (q (q (q (w 0x14a4196828709ed 0x2cac16588a505ce 0x4c40fb801501ee 0xf640ec880f026e) (w 0x76405d885483b3 0xddc18b880d07b2 0xf740a188171022 0x3cc447414382ee)) (q (w 0x5a20ecc871110e 0x1fa43ef87e10db6 0x66410f82bd0fb6 0xdbc0b8817311be) (w 0x72c19782551726 0xdc163897905ce 0x416c158884c82d3 0x14400a8b2b0ba6))) (q (q (w 0x4c409b81f701ee 0x3e0c660421386ee 0x84c0b880bb109a 0x2e0440783d906ee) (w 0x20440ec880d1036 0x205c0ec837702d2 0x26400280370286 0x21c4293887c800b)) (q (w 0x2e742b684cc8133 0x212205dc6f31242 0x5fc4244143928a 0x50c43c416990b2) (w 0x1616980048287 0x120ecc0371019 0x29c405421380ae 0x1d9c3cb40a79026)))))) (q (q (q (q (q (w 0x109c1cf8b410a7a 0x50c0d283bf15fe 0x19745c482eb02ee 0x2e0411a8335102e) (w 0x1440b81d907b2 0x2042002c213006e 0x1404fc2b3013e 0x3d5c46a40059036)) (q (w 0x3e464d8f6a8427 0x84c43c830101ee 0x1a5401b8d6d175a 0x2e04163903f07b2) (w 0x84e0ec8005102e 0x202202cc05910cd 0xe2419e422b9546 0x268c266884f0332))) (q (q (w 0x158445342418aee 0x15dc126c2eb0592 0x1cf440a81a11ca2 0x4a41ae81891072) (w 0x3f94322880f0fa2 0x2024405803702fe 0x25dc49a884e84af 0x1b7c29485d10586)) (q (w 0x29c422884d0482 0x29e5c0825705ca 0xb4482d820916cd 0x5dc09881370062) (w 0x205c0ec8005014e 0x4a427a42418426 0x13fc50f834d0106 0x406440987d107b2)))) (q (q (q (w 0x29c1208809062e 0x84c002881703b2 0x15402f8ed68107 0x8a414782111f7e) (w 0x5fc42f40a78336 0x91c3d78211909e 0x20640b4826305d6 0x66c82d8b81014e)) (q (w 0xdc40b81d91f46 0x206c0418213000a 0x9344d14005813e 0x1440d408385d2) (w 0x27ac53f8e06800b 0x83445d409f8202 0x2c1446f81a91142 0x20541638c4d0b16))) (q (q (w 0xde440c80270986 0x8ac40640a7901a 0xdc00280a70337 0x101c5578bbe814f) (w 0x196c2db867d102a 0x1a9c6ff84330ac2 0x15c45d832d036a 0x313440782e71016)) (q (w 0xde440c8005058e 0x1401b880d014e 0x18940ca805c814f 0x100c238822c80bb) (w 0x6a6002819500ba 0xb9c537832d1ad1 0x35d20ecc3d70d0e 0x14ac55f86d3065a))))) (q (q (q (q (w 0x132c26484270a52 0x1a1c0ec867b0ac2 0x2064108860b07ae 0xdc0d481a6841b) (w 0x29e2c88811014e 0x140538e8b0335 0x69e03b8811006e 0x119c17341a9901e)) (q (w 0x2a7c09b86790412 0x67c0d086250952 0x100c23884668413 0x84e31281b5050a) (w 0x824109856d077d 0x65404181a1033e 0x29c27181a90107 0x8420cfc037000a))) (q (q (w 0x6a640c820d0bc2 0xbac1cb82c90689 0x6846f48e510f5e 0x1640cf81690352) (w 0x1405381a71d16 0x20c43a4169806e 0x1f540b1817f0abe 0x29c0d38e8b02d2)) (q (w 0x28ca041c005006e 0xb2c7d9858b1786 0x1ccc10a810b00b6 0x1c0c37c87770e52) (w 0x4dc0fb87430e7e 0x5dc0e4865d0262 0x20c23f84e30402 0x219a053c037000a)))) (q (q (q (w 0x15420b4c869000e 0x11c41cc40a7814e 0x67e14a86250ca6 0x1cba0cdc0370335) (w 0x16bc0ec41a7a0b6 0x20542f0860b03ee 0x16401b880f1032 0x67c0d381a10336)) (q (w 0x3a2c0bb8bbd006e 0x1660538083000a 0x21d41c4894103b1 0x9c7d085e10c16) (w 0x221c0cc81a1073a 0x157c0cf81a710d2 0x1401b805902ee 0x21aa02cc0a70106))) (q (q (w 0x24c041c85711b2 0x1bbc203888a8127 0x92415f879f0676 0x181c5a085671f92) (w 0x189431783131032 0x6d47ec80fd01f2 0x313419681990602 0xb1c45088df00ae)) (q (w 0x24c17284e30106 0x16bc48a82e8814f 0x21142a4884c8337 0x3f24660885c833f) (w 0x20c0cf881902fe 0x179406785cc82ff 0x1c9c39586eb0ed6 0x11342fd419b8336)))))))) (q (q (q (q (q (q (q (w 0x229426585171e66 0x2cac2c582cb019e 0x4dc0fb80150336 0x10944be40158262) (w 0x100c558867118a6 0x5fc02e826107de 0x177454e405d89c6 0x5c402e419b8072)) (q (w 0xb9427180a7002a 0x1dc0e740158126 0x1764158319000e 0x2a8c4264015802a) (w 0x20e04185271d16 0x1dac206840f073d 0x3d341f740938e86 0x3bb44be40a783a2))) (q (q (w 0x109c1cf87670f2e 0x2cac06788a50996 0x3a2c09881f7177a 0x17c42181e4833f) (w 0x69e0ca86250002 0x24e0da809315fd 0x24a053c625014d 0x69c05381b51c66)) (q (w 0x3a2c0bf8625032a 0x20c172819f02e2 0x20e02e84e3002a 0x24e31881d10c39) (w 0x394417582c90279 0x5404980830342 0x10543528c3e802b 0x18bc2db8483085a)))) (q (q (q (w 0x24da041c979058e 0x29e36c840d0ce2 0x180c04181731739 0x5c29d80a70c4a) (w 0x1e2c3cd89211bda 0x7242098ebd0dee 0x22846268b510866 0x138c163814111be)) (q (w 0x18bc1e64017802a 0x19e4041c23f1b12 0xc000810b0aea 0x1cc43a187770df2) (w 0x16fa085c1c90e76 0xe601c8a7111fe 0x3ecc33c82cb0dee 0x1d0c37a87270216))) (q (q (w 0x390c099410b8392 0xb2c0d280391656 0x5cc17382eb0cf2 0xe6085865d066a) (w 0x1cc43a187770105 0x5c01c40838e76 0x20a085c01509c6 0x72409ecb890336)) (q (w 0x42c2c5801509c6 0xdc0028059002e 0x159c3b987a0802f 0x1a942dd844d117a) (w 0x42e31886d90ce2 0x1e9426584af0acd 0x29c3a180190c5e 0x42c0a088df0c2e))))) (q (q (q (q (w 0x2e2404141738392 0xe42c5813c8107 0x42c00b81c902e6 0xdc02c801509c6) (w 0x7240414017800a 0x3ec4a140838b16 0x4f6098813703ee 0x42c01c819b0105)) (q (w 0x5c1a9800702e6 0xdc0028059002a 0x219c2488846802f 0x20e293880e8073) (w 0xe674588130072 0x2a5432984250551 0x105a085c2950c4a 0x206436d85d11c1a))) (q (q (w 0x1d0c3c5880d0216 0x40640e48fa31026 0x1bda085c0150126 0x162c0d1819b20b6) (w 0x3e8c3a1810b0342 0x5404980390392 0x1402c80170aa2 0x27aa002c81b006e)) (q (w 0x19640688b0f0066 0x5645085fd1e1e 0xc6f68d0f1d4d 0x3c3c2fe822f002a) (w 0x71445082c71956 0x1d6405d40178d3e 0x7144508cab002e 0x32ac00b8c430d3e)))) (q (q (q (w 0x261200bc005006e 0x238c2ad82df0bda 0xe66558f0f0067 0x5c02cc2351021) (w 0x5e002816b0abe 0x37b4582807101a1 0x1da41638c4d0b16 0xabc25081fe80e3)) (q (w 0x21643ee82bb011e 0x9240388815004e 0x5c40ba88191886 0x1bfc50288e10332) (w 0x1cfc3a2874311be 0x313417d85b30dea 0x203474d8769058e 0xc1c4968ca080e3))) (q (q (w 0x13ec34c835d0b16 0x202440588150252 0xe440c80271022 0x1400b880d00e2) (w 0x1afc6404017806e 0x32bc73d8af707aa 0x15846558039101e 0x5ac00b80050d3e)) (q (w 0x5200bc55f000a 0x56655869f038a 0x2a92038c18d0a85 0x7844bc408f93e2) (w 0x5439f80010e66 0x3c3c655869f038a 0xe8a00ac00500b2 0x2af442c40599c4e)))))) (q (q (q (q (q (w 0x2ee409880d0a4e 0x3c3c05d842f02c1 0x347440c88111956 0x5c0028037002a) (w 0x17e434f8c18802b 0x2ee7878cab1daa 0x2ec19682db1011 0x2ee73b8817048a)) (q (w 0x4cc07f80fb133d 0x195414d813d0162 0x1cfc37a8ba90e8e 0x398c6be8e590e86) (w 0x32ac2f9892b1192 0x158c05d869f1e1e 0x215a058c80b000e 0xbb440540bb85da))) (q (q (w 0x540588d2901ff 0x5601b8005002e 0x2c668e80ff1025 0x5205dc0bb10d5) (w 0x5c00280370162 0x212c2938848802b 0x1406c80148163 0x32ac2b1890281ff)) (q (w 0x10ac2b2842f0392 0x3fc19b88b51daa 0x204207fc005002a 0x4f6407810b8a4e) (w 0xbac2cd83590485 0x35d4655832b15fe 0x22844234173866e 0x4f443488671e82)))) (q (q (q (w 0xdc07f8173066e 0x5c4098005002a 0xdc085880c802b 0x3dcc14a8f5c802f) (w 0xbac1ac81a11456 0x26b429b8cab0392 0x30c58040ff866e 0xdc1768a988187)) (q (w 0xf64017410b800a 0x5ce27f812909de 0x58479f8f8112f9 0x3c3c655869f0c4a) (w 0x213c02c885082c3 0x19143f7816102e6 0x13fc2b480c30216 0x5400b880f05c6))) (q (q (w 0x8144bc40c3800a 0x3f040e288df01a2 0x5434f8cab0186 0x18ac2b340c3800a) (w 0x1d0c47187a51682 0x3d7479f897c81a3 0x2ec06882850c5a 0x3fc7878cab0d3e)) (q (w 0x15a400b80c310ce 0x5e0028015006e 0x17f205dc16b1025 0x2aec82d85590de2) (w 0x3f9440a81a103ae 0x2ec40c80271026 0xe440940bb9e1e 0x156c56940bb8176))))) (q (q (q (q (w 0xf442b08de91776 0x6840eb80cb1c82 0x14cc65586b88187 0x204c01c80c3101e) (w 0x1401b80150176 0x5e01b880d002e 0xf442b185ff12a9 0x75c06587af1c82)) (q (w 0xbb442f40398342 0x28aa05dc819004e 0x316c1ac842b1956 0xe405d8337116a) (w 0x17c1f540398d3e 0x34743c68c6d0dee 0x3c3c3a187450e7e 0xfbc34f83291eb2))) (q (q (w 0x27c01c896f0d3e 0x5400b880d1fce 0x5c6948037000a 0x340c67340058fd6) (w 0x151c83283ab175e 0x12e427d8b8509ba 0x4a434c84f4802b 0x2ac1ec808e802f)) (q (w 0x30b42aa8924806f 0x1a545d58aa50d1a 0x504053403987b2 0x353455487b680bf) (w 0x23e282824900fa 0x27e1d3826f0c85 0x5202cc4ff00b1 0x26ec1f340159a22)))) (q (q (q (w 0x2ee0ae894f0232 0x22b2061cedf0009 0x4540ae40cb82b6 0x3fe370897081a3) (w 0x7cc6ed832d1051 0x2441c082e08217 0x205c0618810822b 0x2ac08a40c39026)) (q (w 0x46641f8004822b 0x56e002894f02b9 0x3640b0c10310a9 0x30c03b80051026) (w 0x21f406887bc82d7 0x1400384e302d6 0x2a6452d40d18186 0x219404280a91372))) (q (q (w 0x7bc0ae8763129e 0x14409850700ee 0x3fc422416b86ee 0x5ae002881302d6) (w 0x5ac429876310c5 0x12920b5c0051026 0xddc0f7815d021e 0x5ac43e87bd0faa)) (q (w 0x1400384e301a2 0x4340a440d18186 0x140c38507011e 0x30c03b8a08811f) (w 0x1ecc568808e821b 0x60c42b408f800a 0x43e06880c30ed2 0x43a0aec0ff0009))))))) (q (q (q (q (q (q (w 0x4340ae8865011e 0x30c03b80d11026 0x31dc40d408f9032 0x11da086c0c301b2) (w 0x1f5415d86e11c32 0x23c43e8377021a 0x204c00384e301a2 0x40c4c8408f8186)) (q (w 0x1440983371daa 0x204c03b81610c8a 0x1612068c0050186 0x25e41bd8461030e) (w 0x34406c8897020a 0x1dc32283650dca 0x1406188130a0e 0x41645c880481a3))) (q (q (w 0x30cc411410f8d26 0x61c087880a82bb 0x34400288130a0e 0x30c27182e3011e) (w 0x3463e6815a811f 0x282427180d902c5 0x23c061807701a2 0x39f47fc822481a3)) (q (w 0x1e244a2810708b2 0x163c070869703de 0x22d42948cd2821f 0x141c2718163066e) (w 0xd9403b86e5000a 0x138c068810f1412 0x204c047802100ee 0x412068c0050186)))) (q (q (q (w 0x23c3e680d1030e 0x34600288130a0e 0x41645c88eb0009 0x1e2422c80bb0009) (w 0x43c6bd85ce8177 0x7bc3c484590176 0x164c00287bd0286 0x6ec0ae40bb81c2)) (q (w 0x43e04885b10a16 0x43c43381c507f1 0xb9449787d50d3e 0x34405d810d1266) (w 0x1c271808f0b26 0x205c06180051026 0x2ee3498104811f 0x1a5427e84b918e5))) (q (q (w 0x23a068c0051022 0x3442d981058abe 0x13f425c8b3681a3 0x25e04b8982821b) (w 0x25a087c4fd0f0d 0x216a04bc509030a 0x16cc047855f01b2 0x714025888281b3)) (q (w 0x7240cc82551076 0x5042af847d11be 0x36440d81690faa 0x3442d9808f0ad2) (w 0x14c413289028097 0x96423a85610812 0x156c082847d110e 0x50445882ff0866))))) (q (q (q (q (w 0x4b402587d502d2 0x23c2b482c7000a 0x2ab2025c0d10b66 0x9640cc822104fe) (w 0x157c0e5887511be 0x2441c087d505fe 0x23c002812d0096 0x12e16380d10b66)) (q (w 0xeec18f84bf11b9 0x1ec2818091123a 0x14c1c0800507b2 0x16cc04780d10096) (w 0x14281803881b3 0x12c029838101b2 0xe606885b3011e 0x14a025c0d105c5))) (q (q (w 0x1401c804b107e 0xe606885b3011e 0x140c08b8ce518c1 0xe041ec891d01b3) (w 0xc5c02985030122 0x23c06880390096 0x2ea01cc0050b66 0x12e40981930a0e)) (q (w 0xe3a05dc1031025 0x15e422885700ae 0x3b5445a842b0f71 0x15c26180d1866e) (w 0x219202bc55f011e 0x1dc02b81631412 0x15c2af804a80af 0x344405404b800a)))) (q (q (q (w 0x24404b855f0986 0x12e5f580050096 0x14025855f0175 0x164440d404b9022) (w 0x12e02582e280af 0x2b8a047c3251015 0x136c0a385291392 0x340c84c4097800a)) (q (w 0x25c0758ad10772 0x1425c84fd07da 0x25c36b805e812f 0x3ecc2c9858b0cfa) (w 0x32400180cf12ea 0x1cfc37c87291a8a 0x10f440b8c4d0826 0xb9c366832f1036))) (q (q (w 0xb1c0a088b101ee 0x1409684b909fa 0x12c27180391016 0x3bda001c809011e) (w 0xe24485818718aa 0x2774432854b19aa 0x211442e852710ae 0x258c3414097800a)) (q (w 0x61c77b83bd08c2 0x14a405dc8471216 0xcdc42688b50162 0x138c26180051a0a) (w 0x1c5c40c40c98096 0x13f422188131036 0x12c27180c3000a 0x152c05880ba819f)))))) (q (q (q (q (q (w 0x3240678855109a 0x138c0028003012e 0x2282001c4c30096 0x18bc40782591d7e) (w 0x140968c4d00be 0x138c163805307da 0xe400188170096 0x3e1a02fc80b1012)) (q (w 0xf8c35282591dda 0xa0c37b879b0962 0x203c0ee858b1bda 0x4b41638c4d0866) (w 0x17c0618003000a 0x32a04bc04b09c6 0x140408b88271f06 0x1404b8855109a))) (q (q (w 0x12c271805f0186 0x40ac4a3885e812f 0x3c20088630d02 0x3c2447a80d51a8e) (w 0x1bf40c888af144a 0x45c2808de10b86 0x1448583bd030e 0x346c10b86d28163)) (q (w 0x113c1f4846110c6 0x14a41968a070afe 0x61c05882591142 0x217443285011216) (w 0x4b404b8859108a 0x30c0018039000a 0x23c02584e300be 0x17e01088148007)))) (q (q (q (w 0x14a047c1190095 0xc025808f021e 0x55c40d4097800a 0x204a058c0051026) (w 0x27f407a40bb8a02 0x45c4608bc10036 0x204c4858cdd0f0e 0x140c2804b0072)) (q (w 0x12c002808f0176 0x177a001c003012e 0x209406c88190926 0x140c34c8039102e) (w 0xe60258003000a 0x1400189ff00a5 0xa344ba40538096 0x14001811d0d32))) (q (q (w 0x23cc755408f8096 0x12c0028003011e 0x14c05d803900a6 0xe02580050072) (w 0xc4048e8b102d 0xe44d080048073 0x12025c005022e 0xe40028117021a)) (q (w 0x23e025821900a7 0x25e27e85030431 0x1205dc08f1025 0x12061c0bb13fe) (w 0x51426440c995b6 0x2ec06484ab101e 0x204c40580c30006 0x30c04b80048187))))) (q (q (q (q (w 0x125c37240979026 0x281c2c0857f083a 0x30e002890b0a02 0x1404b8edf0071) (w 0x14a445a881a8193 0x32434c8d470186 0x61c08b85010f86 0x2b2061c005012e)) (q (w 0x1f946c98ae71ef2 0x148c4d58b11115e 0x393c0c38003028e 0x140408b86991a8e) (w 0x2b600283710d22 0x5b45ea845b1401 0x33e72788af1b26 0x126421f80a51c19))) (q (q (w 0x3d400d80cf06c2 0x351c34880ad1a56 0x1a647a08e4f06e2 0x242c28080c30192) (w 0x25c0028187022e 0xe9406c401b9016 0x59204bc58f0d2a 0x614672804b12a6)) (q (w 0x6c0028503022e 0x2961ef8ecc8097 0x2b604780b10035 0x1a546a380a50839) (w 0x47a058c005022e 0x2ec28080b1083e 0x14c04780ad101e 0xe601c84e3000a)))) (q (q (q (w 0xb7420d84fd0431 0xd7408e81850b8a 0x12c01c80050036 0xd7472b8c751026) (w 0x6c00280390d32 0x204201cc1c10037 0x277401c404b8036 0x157c02540539012)) (q (w 0x2b607f8818811f 0x23e0478813000a 0x2f202fc05f1019 0x1aac261805f071e) (w 0x23c002800312de 0x202401c80530096 0x14c00d82e280a7 0x17e694804a80a7))) (q (q (w 0x12c00180690581 0x844068039066e 0xc31e8815000a 0xe601c87090072) (w 0x405c6aa8087001d 0x202a034c50901ca 0x1401c805f015a 0x21c7878112810f)) (q (w 0x36a40e08069101a 0x6c002803900be 0xc025800700a6 0xe0258007101e) (w 0x2024002ca0f102d 0x30ac462401b89fa 0x84076882f11ca 0xc46384b909fa))))))))) (q (q (q (q (q (q (q (q (w 0x309c1ef85d88043 0x6c01040398d2a 0x206c48790650072 0xc27e84b9118e) (w 0x1a6408e897e8037 0x6e00180ed0036 0x1c3414583c90ddd 0xb3406681091b06)) (q (w 0x18c417f8305078e 0x2da431781d516da 0x6e00d81c08097 0x8dc029c00312b5) (w 0xa9c368850f1632 0xc34a858f17e6 0xf747a4834080bf 0x40ea034c00320ea))) (q (q (w 0x18ac420803b0b42 0x158c7578b51060a 0x2a240808e2b06d2 0x25ac6bc403b852a) (w 0x163c1d485050bae 0xa7c00740878006 0xdd47b68922811f 0x12e41d4816709f6)) (q (w 0x3a056c003105e 0x34cc156890514da 0x81c3e6849f0872 0x20bc34a858f01c2) (w 0x301c39e40b18006 0x134a05dc527195a 0x3dc41340bd8dba 0x1faa061c6251c56)))) (q (q (q (w 0x2fdc47d40c98036 0x135c17b40cd938e 0x346056880c819f 0x33e00180cf0da5) (w 0x1c5c5bf827106d5 0x1a1c34780cf065a 0x182c4b383731a12 0x2062067c003105e)) (q (w 0x2d9c20289cd00d2 0x205a06ac17707ba 0x206422980e58186 0x204c6ef84f904ba) (w 0xc25c84c301aa 0x206c00d80cf01ab 0x11d430a40eb8192 0x1b1440c8625189a))) (q (q (w 0xbc469882c500ce 0x20bc2b4880b17b6 0x244207ac0030972 0x13dc26a80430762) (w 0x12e40938d0107c2 0xb5c53b8d31015a 0xbe4077800f05e2 0xc4178bdb120e)) (q (w 0x7c453680a88087 0x3bc007804301c2 0x241c53b8d3105f2 0xc417885d17b6) (w 0x10c2a2880a8087 0x206c00d80cf01ea 0x6e07580c901a2 0x20f2021c0030199))))) (q (q (q (q (w 0x2022056c46d0a26 0x1dc408801b0086 0x340c832401b9036 0x10e656816709f6) (w 0x10a03bc0271019 0x392a021c80d0006 0xed418440cd886a 0x1a8c59840cf8972)) (q (w 0x10c40d40d19072 0x30dc0cc85788087 0x23f453387130d0e 0x422c40586dd17b6) (w 0x1f5a075c0030c16 0x18e457c866b091e 0x19c61b81bf046e 0x1b5433f868720ca))) (q (q (w 0x2f6c6048a670e26 0x182c25c86dd159a 0x184075817b0006 0x206c021801b0192) (w 0x5dc4fb836e80c3 0xbbc21480cc81d7 0x20643128af50bee 0xbda07ac06b1406)) (q (w 0x20e40e180f70172 0x12e45f1906501a2 0x307427b40b98006 0xe241d888c30172) (w 0x271457a8189077a 0x163c03388190fa2 0x2dfc07a88170d2a 0x1ac25c80eb1016)))) (q (q (q (w 0x6cc40c40678006 0x12e440481770d32 0x228c0d940b980ce 0x12e443188450d32) (w 0x4ac34c835a81a3 0x3445ed80031012 0xc26180670172 0x10c064881b00c2)) (q (w 0x1c5c40940618036 0x205a033c81b00c2 0xc5460e8819104e 0xc4098ddf09f2) (w 0x26a40908c168173 0x1a5425c8389019e 0x39c077830881a3 0x206a075c0030972))) (q (q (w 0x6c02180c90172 0x6e0e0806700c2 0x1fb2021c0030179 0xdcc243406181de) (w 0x19e001882f0db6 0x2f600183491811 0x157c40880210fd5 0x874024814a8043)) (q (w 0xed4125800f00f2 0x18cc53982d706aa 0x141c17c8d7105ea 0x20bc00d86b101da) (w 0x8440987eb0006 0x17c453b85aa8043 0xc26f4049865a 0x14146ca8d788193)))))) (q (q (q (q (q (w 0xc1d483751336 0xc129802081eb 0x36c01c8b188043 0x13f425c8c27001e) (w 0x1400188c714f6 0xe6010881109fa 0x82c162819905ed 0x80c3df81cd05fe)) (q (w 0xb04292832d0662 0xc34f88e31d6e 0x1074222864501b7 0x141c0768a8113ea) (w 0x195207fc0030036 0xda40a983311b96 0x158c316829506de 0x3fc37288e301b6))) (q (q (w 0x27d420e84450d62 0x204c28380ed1502 0x36e001801b0abe 0x14a445a832d1995) (w 0x61c00d848b0afe 0x3b454089f5083a 0x1f6207fc0030a0e 0x218c2c2870b091a)) (q (w 0x12f40c380ff0dca 0x27d4540841d01b6 0xe42af88130a0e 0x1ac4261859301da) (w 0x1fac00180210036 0xe600182528043 0x29a42d640218042 0x6c35880e1040e)))) (q (q (q (w 0x23a06dc003105e 0xa8446b408f97ee 0x388c6d88d31043a 0x202a07fc0031a02) (w 0xc02081c0030046 0x252082c30516fa 0x1a7c5b381770a4a 0x43e68e801a821b)) (q (w 0x36c24f8907019d 0x6c086880a8227 0x39c17a410d8042 0x7a4047411985b2) (w 0xaec2be821f122e 0x20bc17d8373021a 0x16cc2b088190006 0x17c40b408f9026))) (q (q (w 0x2c4431410d811e 0x1ac4086889907ba 0x43604780210036 0x434446805f111d) (w 0x2d9a02fc811011e 0x5dc2928561012a 0x384089408f8d3e 0x20bc68e88170b1e)) (q (w 0x204400186450036 0x1dc40c405f80be 0x89c0288e06812b 0xc41783730576) (w 0x204c2af805e821b 0x1dc04c888680bf 0x1a8465e40998986 0xef42d584e50be2))))) (q (q (q (q (w 0x13e453184ef0d02 0x14941b680f71022 0x2642b4882f0d3e 0x26600183730036) (w 0x204440b8a610b29 0xbfc16282f704ba 0x1efc101826706de 0x264160832d0662)) (q (w 0x1144292882f0986 0xc00d869f0db2 0x8402f880b1032 0x298c5fb8c2a8133) (w 0xc03041138006 0x44c090800f00c3 0x204425c84f901fe 0xc02f882f0132))) (q (q (w 0x1dc07a88708133 0xb341e288cc81ff 0xc044f78525060a 0x40434f8d190db2) (w 0x202c00d80ff0227 0x8404c8819021a 0x81c40b409980be 0x1ea42b386a10be2)) (q (w 0x34741f786110c56 0x20bc34f86b30db2 0x3fe2b480030036 0x202c40b80b11021) (w 0x1914087801b0d62 0x93c30f40b181fe 0x241c31089e10466 0x81c06d849f0872)))) (q (q (q (w 0x6c358858f01c2 0x36e0018645105e 0x203406d8791102d 0x26407a80b10202) (w 0x46202fc02100be 0x113441940998006 0x21bc5b690791366 0x2c65e98ab9170e)) (q (w 0x1a7c83c89b30371 0x2c42d98ab901b7 0x2c640c801b004e 0xb3435e893d0d75) (w 0xa041b382ff0cea 0x7545018e8d0476 0x3d6406881700d6 0xd9c3df81cd1421))) (q (q (w 0x1b646ac85250662 0x2034035869f121a 0x164c01380f50b66 0x9e05888190036) (w 0xbc00d40b1a106 0x1ac4043881281eb 0x114c12e40ff8036 0x12e427c80cf0cae)) (q (w 0x66404c88131022 0x3d407f880d1da2 0x191414a80b102ee 0x8402f84c3004e) (w 0xec40c40278006 0x310440b40b180ee 0x33c2ea83fe819f 0x9c01d88190162))))))) (q (q (q (q (q (q (w 0x3bc2013c05f0042 0x280c74688430476 0xe8201dc06b03aa 0x644db8e1d1b86) (w 0x3a3401d80b51e32 0x1a7c03581d51406 0x2545c388170006 0x662c984c30036)) (q (w 0x3ac7ba8b1317c5 0x64408801b01a2 0x1845524019812a 0x6440c403b89f2) (w 0x59c27d89e88033 0x2c668e888480c3 0x2c400180611019 0x2032030c01b0032))) (q (q (w 0x18400c86450176 0x9c408801b0d62 0x332030c02100be 0x62058ca030bee) (w 0x17c013801b005e 0x3bbc60940b58042 0x15b400188b50862 0x6cc23a89c516a6)) (q (w 0x1ac34f8d131ab2 0x2ec01d88128177 0x6c00c84b90d2a 0x18405a88110b66) (w 0x66010805f004e 0xee72c89b70115 0x1c6421289b71e31 0xec34f8985151a)))) (q (q (q (w 0x2540358d590abe 0x158c34f84c30b26 0x175c1ff40618036 0x21c406408b90d6) (w 0x191435888170116 0x6c30280610abe 0x344c2af8f0c810f 0x21c035870b026a)) (q (w 0x1a7c2b180610aca 0x64080802700be 0x1faa00cc01b0042 0x2044404802193fe) (w 0x372c7e840278032 0x6600c880880bf 0x168a013cd29004d 0x1434283832d14b6))) (q (q (w 0x6401387eb0006 0x9b464640278036 0x1860f6821f0152 0x2c043c02f1031) (w 0x3c03083730036 0x186c16a81df0132 0x2a4a030c003105e 0xa544f3408b8006)) (q (w 0x2d600d88190133 0x20344058c2301e1 0x1dc05a80031022 0x77c5cb407780c2) (w 0x202c4038793035a 0x22c00182d51022 0x9c00c806100ee 0x2c017809480ef))))) (q (q (q (q (w 0xbe00c80030036 0x2a1203bc55f00ed 0x202c40c8b8702e2 0x321204ac0031026) (w 0xc03f40b58006 0xbc0458077012a 0x6c013801900c2 0x6e6b48a3c8033)) (q (w 0x6c196904106d5 0x6e3058d090d0e 0x1faa013ca3f1309 0xa9430f800f01c6) (w 0x29e44b683490052 0x182c684896714ee 0xa60018373105e 0x244661827b044d))) (q (q (w 0xc1b9882f07a6 0x366434684f6805f 0x13430382d705ea 0x277c03c811b044e) (w 0xbc1b9882f1aa6 0xc00c85690aa6 0x3c04288ee80c3 0x354c4ef806100ef)) (q (w 0x643198553005e 0xc2b48373105e 0x2614024802c805f 0x6401787f709a2) (w 0xa440d8373105e 0x3502014c0031022 0xdd40488077009a 0xc417863300f6)))) (q (q (q (w 0x7a452c402d8a06 0x1e411380a9142e 0x7ac4b6402f8006 0x1dc04288cf0152) (w 0xc319802f001e 0x22a44f18cec805f 0x205c23a85610c4a 0x203c2ad880d1032)) (q (w 0xbc07080190b26 0x2044417881b005a 0x15a41b280290dd2 0x1acc23940498006) (w 0x21a026c6b1116a 0x6402486b1103e 0xc4088029005a 0x178401340298fd6))) (q (q (w 0x6646188816805b 0x12c43d402d805a 0x15843af404990ce 0x124030c533130a) (w 0x12600c881b0c8a 0x36c135856d11ed 0x1a7c36c85250c46 0xc2d986450032)) (q (w 0x3b32024c81b0092 0x1ee43d8b6d077a 0xf3408487150ef1 0x18bc2da82cf14e2) (w 0x12c5b682ff060a 0x205c025c1d516d2 0x8da042c64500ff 0x35c01640879696)))))) (q (q (q (q (q (w 0x19142c9881b0a66 0x64281809700f6 0x242408d84f2805b 0x1a0434683ad001e) (w 0x140c31983111f42 0x140c507407b8006 0x33f445c89fa812b 0xb403d81c3012a)) (q (w 0x202400180970a06 0x212024c049005b 0x21a03dc60b193a 0x9e44ae863712da) (w 0x182c03d81bf00fe 0xb400c86450092 0x204401488090006 0x22ac002402d8fd6))) (q (q (w 0x41041b740058a06 0xa40028801052a 0x2e7c16f4005805a 0x126299898511c6) (w 0x21c2002c0051021 0xcc43e84730e22 0x1342b085250662 0x6440d85930d3e)) (q (w 0x1ee00c880e809b 0x3f4413e85290ebd 0x15841b7807f88ea 0x203440c82951e42) (w 0x1342b486e900f6 0xb41b28029000a 0x2a2002c1031012 0x143f5402983d2)))) (q (q (q (w 0x15842b58cec800b 0x38442de402d8c4a 0x3f9a026c62503aa 0x1600280858032) (w 0x2c240ea85611cd9 0x5dc1b78a291262 0x189414e40878f8a 0x1d3c09b81e100b6)) (q (w 0x304c6088733133e 0x14c41a08b091bfe 0x256001823d0a66 0x25e2b985610909) (w 0x2d445c980fd012a 0x5dc1b7813106d6 0x21a054c07b012b 0x11040bb836f052a))) (q (q (w 0x5dc0548bd3177a 0x1ada043c0051012 0x156c3b240a98032 0x23f205dc5610ae6) (w 0x14a40548b7f210a 0x1c62054c003010e 0x26142ad8561167a 0x164c40d869f151a)) (q (w 0x336054807b0c8a 0x16a2067c0871015 0xc36e8bdb02e2 0x6fc05e8237012e) (w 0x33c21b8acd0dba 0x1403d80a9019a 0xf6a054c0030032 0xcb4001882f14ee))))) (q (q (q (q (w 0x1ec40d869f03c6 0x13347b2899e819b 0x20642fc86490efe 0x156c47185610862) (w 0x22d44c28a8d16a2 0x21c40d8caf0d3e 0x64002807b0152 0x4da066c003019a)) (q (w 0x20401f84f1007a 0xdd410e851100a2 0x4b42b4861f03d2 0xf6001882f0032) (w 0x2244618c251019 0x8dc150803d001e 0x1a4416c82d71922 0x202c1788d310d16))) (q (q (w 0x20bc003852916fe 0x122440b403d8006 0xdd428888191022 0x13241c4849f01c2) (w 0x2f6c6988a77099a 0x4b42b4803d1016 0xc41780070032 0xfe605877e807b)) (q (w 0x1cf4311844519d9 0x28a040c593143a 0x22623a83930ada 0x2042228571007d) (w 0x203401688170e7a 0x14c440c88110112 0x1c35885930a56 0x2fc02081fa805b)))) (q (q (q (w 0x117422b863b1ac2 0x1cf446a89770bae 0x203440b858f143a 0xc0038811009a) (w 0x188c05b8e1c807f 0x2c46768729102e 0xe4c2ad8c13077a 0x270c2b08b390a22)) (q (w 0xfc1f6806b08ea 0x164c40887d10136 0x4b400386b10ad2 0xf4016881918fe) (w 0x2a403d8019019a 0x20240018005010e 0x6430482f8800b 0x54418d402d8006))) (q (q (w 0xfe00182f0807b 0xbda020c00305e9 0xc17c404d8006 0x21e00180e28103) (w 0x3a2044c00301cd 0xc07740a38006 0x2c600182d88153 0xb5205bc0030355)) (q (w 0xc16b40bf8006 0x33e0018348819b 0x6fa068c003035d 0xc5ed40d78006) (w 0x38e001835081b7 0x25fa073c0031379 0xc46b40e98006 0x3be0018a7a81d7)))))))) (q (q (q (q (q (q (w 0x25b2078c003142d 0xc60640f58006 0x426001834081ff 0xd0a086c0031789) (w 0xc60f410f8006 0x46e0018aec8233 0x348208fc0031a19 0xc61141218006)) (q (w 0x4ae001890e824f 0x2f7a0a0c0031a49 0xc54741438006 0x51e0018bcc828b) (w 0x24120a5c003164d 0xc0fa41518006 0x56e00185c682af 0x3720aec00318ad))) (q (q (w 0xc5fb40dd8006 0x2e001800a82c3 0x25320b2c00304d5 0xc51a41678006) (w 0x4ee001813a82d3 0x2fca0b5c00304b9 0xc64b41738006 0x5fe0018a1482f7)) (q (w 0x34a076c00301d9 0xc02740d38006 0x60e0018430809f 0x20ba0c2c003093d) (w 0xc01141898006 0x11e00180468047 0x320c8c003036d 0xc0d8400d8006)))) (q (q (q (w 0x1ce00180728327 0x86a0cac0030c65 0xc4ae419b8006 0x686001861a833f) (w 0x14320d2c00311f5 0xc46741a78006 0x6ae00189be8353 0x23e20d6c003134d)) (q (w 0xc17941af8006 0x6ce00189c68363 0x1e9a0dac0030569 0xc40f41b78006) (w 0x6ee0018a5e8373 0x1e520dfc003152d 0xc18741c18006 0xdd46f180768007))) (q (q (w 0xa20e1c189032a 0xb403b80f500f2 0x32a014c189032a 0x1440940778a02) (w 0x19ec166882080f3 0xbfc217844d0a4a 0x32e34f81d516da 0x22e400780870291)) (q (w 0x2a8208ccc2f0232 0x188c31b86d901ea 0x64305819f04f2 0x14e0298dbe832b) (w 0x63a03bc6db00ed 0xb0447183310672 0x67e00c82e2831f 0x107429b80531205))))) (q (q (q (q (w 0x11444c28ec91ebe 0x59429285f10c1a 0x163c00c88e30c46 0x1a54153869f02e6) (w 0xbc363802c80a7 0xb60c4820701c2 0x45c6a3815b0221 0x29434a85010b1e)) (q (w 0x2d5c264402f8a02 0x13a0b2c97d02b7 0x19c19d8e0d0916 0x206c1b981890db6) (w 0x944013404f80f2 0x13c0028019101e 0x9e271818906e6 0xbfc33d8165101d))) (q (q (w 0x1400c8b690c5e 0x8da027c1d509c6 0x5e46da80f104de 0x189c44d86db017a) (w 0x205c0ca881a80cf 0x205a027c04f00ce 0x164c40780530196 0x1e4013804f0032)) (q (w 0x3244054027833e 0x9e03c8027009f 0x2062029c5451035 0x20f2013c809004e) (w 0x2d04226867702b6 0x75431286b50b7a 0x32625584f080cf 0x1e428080c310f5)))) (q (q (q (w 0xb2065c019004e 0x643fb80cb00b2 0x206c03c80270c8a 0x13fc06187fe805b) (w 0x32e03c80270386 0x138c3fa88d10185 0x193c7de84c68187 0x1bd4236838b0f6a)) (q (w 0x1a941e081db1206 0x22a47a18b5b0ce6 0x3c63128b09052e 0xa40cd811711a5) (w 0x30c07887f30a02 0x32c03c85450b26 0x1401680271036 0xb140264029902e))) (q (q (w 0x72c0f582ff01ea 0xe2432f86230b96 0x16407081851b32 0x64014858f0d2a) (w 0x206c0c480270c8a 0x2462014c02d00f2 0x1b94485818718ce 0x1ac403c80230a02)) (q (w 0xa43f580270c8a 0x1640dc402d8196 0x6401486b1005a 0xa603c80270c8a) (w 0x202a016c4ff01c9 0x3c405340c380a6 0x2d6c14b880f03b6 0x189400c85931a3a)))))) (q (w 0x38bc3cf40a7804e 0x16ec226883d0ace 0x3f433886730d4a 0x189471586d916a2) (w 0x197 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1108003718585311385),(2,15369420897),(3,712789),(5,15504023735),(6,12281454625),(10,1139528917520556180),(11,1013428127350202551),(12,1876181),(13,5132046386948955055659315343564865),(16,118211795673112),(17,1581209),(18,116561655931021),(19,15369420912),(20,8449577159738108739608),(22,8486515702033541898295),(23,9335092958720138338457),(25,563012082338316332),(27,8560329705424709935305),(28,1581080),(29,2535603286843695606299443153412104),(30,10404369014527959162898),(31,12617924772),(32,11946721428),(33,76473450389659854130413608),(35,12617719955),(36,4612194978517635211329),(37,33853723365834106832494616),(38,103366039732372),(39,16175079488),(41,123708011151415),(42,216195324518277127),(43,1015895),(44,8855477612803689996489),(46,1139528361791193152),(47,2535581002109120070632992527466537),(48,4612122914875947540504),(51,34155954865785307285348393),(52,2515298594620535078619197315809305),(55,8322342999),(56,1153045213960806593),(57,1108003718115483801),(58,79723788034088),(59,1139543211977138329),(60,15369765046),(61,1876052),(62,110510717607976),(63,191585053863000549763458158425665294710637330767814680),(64,12617810068),(65,123709488177236),(66,1876055),(67,10268876947),(68,14295408787),(69,824198868345626649),(70,72846340961481333920702609),(71,4612190474916329750553),(72,110511187370024),(73,6912598057),(74,3579051192005798723609),(75,436899747094331417),(76,824227458869370921),(77,10805051408),(79,591805464962465121927456809137),(81,10268876933),(82,1040450275608486041),(83,8449428497521776795703),(84,14295408773),(85,1040455223679312073),(86,66192858020454454337847369),(88,1466515),(89,34155881083305463906639880),(90,132506252222647),(91,1315075283132653572),(92,626470203360638568046633754649),(93,33853944789830980799397920),(94,1153060609002873019),(95,1499315),(96,486444291267928137),(97,123703380148279),(99,79171347292193),(100,1108004270018576467),(101,34155954865785307285348377),(102,1532083),(103,16980091067),(104,1315106069726666756),(105,1031430429822206102),(106,5132043905930351275534416177594393),(107,15369347237),(108,1108003719524982937),(109,16980123837),(110,8560320698772660527252),(111,14161494171),(112,128108608659496),(113,16980091053),(115,12617965732),(116,135252212367508),(117,12953559214),(118,14295441557),(119,118211795779737),(121,1040455223410761768),(122,16980091054),(127,9445872513900143394990),(129,1253440),(130,1819484488980570134),(131,74357793388417197140197542),(132,558479892791279660),(133,9335137996365679403073),(134,12953559164),(135,1026874047126118425),(136,1040450275608043652),(137,37782141925224497788813337),(138,8523409190180961329192),(140,118760745992345),(141,12617924741),(143,118207836004499),(144,68916741616795097389777044),(146,563017030543646797),(147,118211795820677),(149,120960709206169),(156,4706083593995028985776418560475268),(157,959350843404001413),(158,123708547711060),(160,972895727750684819),(161,125906363555973),(162,1139548706716352662),(163,58035007166108946035343424),(165,288263915149049900),(168,14295728275),(169,9445746344382509490209),(170,1013427572224737344),(171,16980385985),(172,8043618173639053164686),(174,10773353456489376055300),(175,609131486839204220631032995848),(176,14295408774),(177,117659959001142),(179,118209782268054),(180,1107994922022281365),(181,10000318548),(188,9335137999664482885833),(189,14429986999),(190,2535538904591296874710678026518544),(191,17181450385),(193,2361457991251614965767),(194,1044961022799544360),(196,15369281576),(199,563011532918104110),(200,11074052136),(201,11611185192),(207,1876182),(208,125906699345960),(209,454917444138770437),(210,125906363514920),(211,117110606323865),(212,103364361756712),(213,135252212392083),(214,139100503253032),(215,1085495065156059176),(216,65289853518019163918934138),(217,118209782013992),(218,1107991623890296872),(219,959367336212602920),(221,72544072604080680618958888),(222,37783064393052364340650006),(223,118211795853465),(224,1040449723704746024),(227,1026915284114505769),(243,100617059360808),(246,100616522227752),(247,127005875298344),(254,69521167628617264013770793),(270,792724804889280552),(273,1107986125325435030),(284,72846082657474669179052057),(292,132506789158952),(301,125352715100269),(308,18777576760563608337073105003390361644),(315,7600779218981177393286),(331,62129789476909),(336,106114751782952),(337,6457081081462711713832),(345,126458199507046),(347,77380144830940816776470673),(348,106114751537192),(349,132504104607784),(350,132503030603816),(367,4612194986215491715130),(369,1753300),(385,9076870067983295496291),(387,104465886920854),(397,32989308706842),(398,2535541388028047405901083754987552),(403,10810246937490304999433),(421,2515296120555173560501327949799492),(423,307043285439336132455581483014),(427,12684894273),(433,463926289104052231),(438,309518863544652350538161266710),(443,132506789404712),(448,128108608430120),(450,123709488275510),(454,563005483926495240),(457,382849953690755077),(471,74357239914028594581651601),(477,574473094970082798742581878982),(485,1480759518735630159382039777918980),(494,3763572675938422685721),(506,6612318096553315727870111797805062),(511,1044962112981884953),(514,4362444832),(522,224306412503116),(535,8389451823),(541,563012082606973001),(547,3726625152293264719880),(554,5192905997880644498999327881298070),(559,1085494518219399313),(596,279805582334349753724082651168),(598,1135024761089998908),(603,14351972260597132320786),(605,37783433377477285139619905),(620,2271810629665761341916591599796233),(628,1130522268155822230),(629,47834259382294),(631,118761685827734),(652,7969961797884983705633),(655,9335043396577402855492),(656,55529901105197),(658,68727664549933),(659,123709488275657),(668,2535581003922877761965156278419502),(679,53331213099025),(680,2072790),(686,7969961774242463006743),(714,79169199546393),(722,1753173),(754,1824008432324231172),(757,4612077873380773568558),(776,1842040971433844782),(780,9335097462319832473640),(788,508963389318815791),(848,8389492827),(849,127008023134343),(857,68727060570172),(859,138552692973661),(865,37783101327068511701778476),(868,968374537145385126),(870,138003206561942),(886,689131016531509288),(890,213858904293420),(891,222652312633348),(893,224851335888900),(898,3350793),(901,1031386441974095889),(905,1153060608666992819),(907,1139543211977138389),(909,3350811),(914,3350817),(916,3252517),(924,42041541450294679814041758599604732105),(927,217707194990636),(928,9335137974922853712048),(929,222105241501740),(930,224854020571180),(939,220458121805900),(947,3252549),(954,3285319),(957,222657145061452),(959,217709342736460),(961,15052948535398095282194),(966,224307217989731),(972,8486475169635084066857),(981,118761685827763),(982,3542193746401441775692),(989,6166129832889946322975906448220165),(992,3006759),(995,32946955209650388519141380),(1009,436895898267099168),(1050,463926289976598566),(1056,33539064520726),(1103,563012081533165641),(1108,8188207207),(1114,8389361724),(1115,279807697290302658488111005712),(1121,12953575596),(1133,1153045214162165920),(1137,1024110),(1139,9445818456958974992544),(1142,25993934493259411985842180),(1153,3320765255823988736044),(1157,123709488152729),(1158,68726322372668),(1161,9335137992516717682876),(1163,70126183859674299409661992),(1167,8892371075659052679208),(1172,309519165702374333741468598316),(1173,68727060865116),(1183,1139543211977146573),(1188,6493974569610130808872),(1191,100615582834820),(1194,4612149938672131063852),(1200,33854018585810625662386222),(1204,68010231787098102293971092),(1213,10134659209),(1214,432392848932454476),(1218,8389492828),(1219,6644473924),(1220,62129319632937),(1222,68916741670850387210453124),(1226,563017031214440493),(1231,218254266122244),(1239,37783101241479225107726340),(1241,68723839295520),(1242,109953914503193),(1243,68727664648261),(1256,67627213692996),(1259,8560194579840212541480),(1260,454910296977907782),(1268,118761685852295),(1271,47833453879318),(1279,118211795673241),(1287,972895723924676649),(1288,328789163828887577),(1289,1040450275608510671),(1296,55531042054180),(1297,900799093062967305),(1298,8302025744948517216416),(1302,1107994922022486151),(1313,1153045214161248289),(1315,68727060865084),(1316,4990062091780815136696132941717512),(1317,972865490711134341),(1319,7969961797884983779461),(1320,436895898266763281),(1323,972865490711117864),(1326,109408319979558),(1328,1040449721154461736),(1331,9445872513900143747260),(1347,4169319985165457760281),(1349,97926681120450758465617924),(1350,68727664771117),(1362,127008090284164),(1369,62129320009773),(1372,562985690569449504),(1376,508929300431577105),(1379,9298185943824139460677),(1381,1139543211977179281),(1393,10805780496),(1394,77380587593334830742864048),(1402,508960089106317320),(1412,901179),(1414,50583642480708),(1415,1787959290313760772),(1422,98531217821736868141146180),(1423,155037179535383),(1430,508942496047636512),(1433,12819292332),(1434,118209782268051),(1441,972895730502090884),(1444,77380144848943670346776751),(1448,3691192339),(1453,7584145446),(1454,9335178530958864982098),(1459,53330676416537),(1461,118210855485512),(1463,3726625152843020312601),(1464,15089684372816524361732),(1475,40134926139417),(1477,9298059801247560761369),(1481,3691388975),(1484,33853465129440271045066768),(1485,68726255427661),(1488,563017030409134125),(1502,22542136057861),(1512,55531578957860),(1522,12684107808),(1534,68916741670855888258367620),(1535,55531042119757),(1541,1787959291387576345),(1545,26575904844),(1565,53331616145476),(1573,391835709717291015),(1577,56631426162767),(1580,55531511914501),(1591,55531511914569),(1594,1108009217821393049),(1598,135254427492499),(1603,972865490711117959),(1615,12282159236),(1626,508946894630887441),(1630,563002736019947596),(1636,990910679573217413),(1644,9445818456959310553289),(1645,9335137992517052792977),(1647,441397847553171511),(1662,53330676359185),(1671,1801487135586017298),(1673,4612235519709502054408),(1678,8389533799),(1700,62128917061649),(1708,5302198280),(1710,9335137994716412084412),(1715,972885831676248197),(1726,67077793480751),(1738,123709689569481),(1740,70126147164364328548991125),(1746,1013428126947401881),(1750,100617059352726),(1754,9335137994716411928752),(1774,8523364151435908554902),(1779,1837521980522930254),(1783,463893304023654407),(1785,9224480048822248685746),(1789,47833453633555),(1791,33539064520742),(1798,139103322218702),(1813,7382425622),(1816,391854952915779628),(1820,30829305680793252013326340),(1828,495452587550883862),(1841,7584186447),(1842,55531042127945),(1846,13503521126143398363185),(1865,62129655259183),(1879,47833453879321),(1892,68726725238869),(1898,8389492796),(1906,17531453733450004876681220),(1916,563005484866117705),(1921,3726683708984293662752),(1922,1787959290783539204),(1930,563017030879060045),(1936,62126769537065),(1940,68727060570157),(1942,4575224926977527496780),(1948,30829748429675369062522886),(1952,123709488275639),(1957,1040455223410860182),(1958,67627347927078),(1966,7583948848),(1967,68726725025851),(1968,62126769250321),(1970,37936372719621),(1975,9076694401208206639236),(1977,37782363340203724858834988),(1981,499956188252135446),(1986,508966138433806377),(2024,508966136890007593),(2045,8523265057399156080806),(2060,35736879570961),(2083,1783455692431409196),(2106,53330676514841),(2108,35737282355232),(2113,62126769381408),(2115,4169419077551936315397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x138c05380c300f1 0x29c68e8026814f 0x2c7c18040a7902e 0xb34198831b0e36) (w 0x132072c903082a 0xa8c07a8237019a 0x18647b087db0316 0x1e4013885710e6)) (q (w 0xedc00f80251b32 0x6140c485ab0872 0x2b420e40f18032 0x17241de83df07e6) (w 0x1a5427186230c56 0x38ac5848ee4815b 0x2b674980ad052e 0xa8c11b80cd028d))) (q (q (w 0x21943ec818b0c32 0x140788cb5015a 0x17c40dd8d990052 0x7c00880250712) (w 0x6242d58439076e 0x191403c80590032 0x163c0708185004e 0x72c17f4025814e)) (q (w 0x8c406e8107058a 0x10e401286b10c42 0x3846cc85ab030a 0x29c2c7869500b2) (w 0x9c32280190312 0xbc053402580f2 0xa640d87eb00f2 0x1914017c0591019)))) (q (q (q (w 0x74c1a74059804e 0x203c02c8a11150e 0xa5403c80050032 0x940538029004e) (w 0x16607c81328053 0xa603c80290185 0x9c322802f102d 0x18c7b283f4815b)) (q (w 0xb3c05683cb0002 0x3f4416f851b0cfa 0x18440a987790f1a 0x3c84794836f0662) (w 0x238c3728f5d0c5a 0x1e427186450b26 0x22a414a83650d62 0x9c014869f004a))) (q (q (w 0x2b62ae8e4880c7 0x227c471862b12f9 0x1e401780a68187 0x2922017c0270c8a) (w 0x188c35086470c92 0x1a7c68988e3197a 0x45c1d740cd80d6 0x61c37287d90b0a)) (q (w 0x1a543f580230a02 0x1c2c06686450d62 0x29c2c78695005e 0x1e401284e3000a) (w 0x67c03180270052 0x2f940d040059012 0x202a011c005001a 0x140d08699036a))))) (q (q (q (q (w 0x25ec06940258046 0x3ac15081e7043a 0x6840c4801910b2 0x8e0118005034a) (w 0x8e01180250b49 0x3d407380d70445 0x13a407f402580e6 0x6ac28080731ede)) (q (w 0x1a6405f8143129e 0x9e36d80bd000a 0x92014c0bb1309 0x4a43f580050d32) (w 0x3d32012c81b000a 0x188c36486d90396 0x1fa4250866d056e 0x2fc5b38cfd04fe))) (q (q (w 0x2e2c2f08023000a 0xd9444e88910dce 0x8c0128005001a 0x5b42508196805f) (w 0x8dc31182730cd2 0x4a41b283131612 0x42459980bf0d92 0x101400d827f01ae)) (q (w 0x4b483c8b6706d6 0x8c002800d00f6 0x6e40c85e10c16 0x324366832d16b9) (w 0x14006869906d6 0x2e1c011406380f6 0x21c4305806280f3 0x6400d851100f2)))) (q (q (q (w 0x94094812d001a 0x205c409802f000a 0x27a00cc0050016 0x2c0bc8db50bc2) (w 0x1a2407f401b800a 0x19ac706863908aa 0xa4c3e784a31596 0x4a41b786db04fe)) (q (w 0x140118699001a 0x1b6c05e80270c16 0x38343448454804b 0x1434c8d5d14ce) (w 0x1f6a013c60b0db6 0x118406f8a2302be 0x7f4335816f0316 0x1b24599827504e6))) (q (q (w 0xa4c01380e301ea 0x3400580bf04fe 0x2f430580230d32 0xdbc00281290db6) (w 0x3440d801b004a 0x2e00c8819000a 0x1400cc00d06dd 0x2e0058023052a)) (q (w 0x164c40985330051 0x14006807b1572 0x8c00280990046 0x12c429b8a8a8037) (w 0x9637b85e5170e 0x2fc0a18f6f1b49 0x1a640d580050d32 0x6e00d87eb000a)))))) (q (q (q (q (q (w 0x9601185930049 0x1d0c0128def031d 0x1cfc39480d10ece 0x26cc55c8593177a) (w 0x3403d801b20f2 0x92013c023000a 0x344013829500aa 0x1cfc3a187290ece)) (q (w 0x2ae44d99079177a 0x1ec00685930036 0x20440058023000a 0x5ec405400b810a) (w 0x2e005880a8037 0x2c002817b1021 0x176c0464005810a 0x49c27d8b428017))) (q (q (w 0x12e46ee88168047 0x132012c80d022e 0x293c34280c717ca 0x541dc84f10056) (w 0x3bc0df84fd022e 0x9e00284b901da 0x5600a80890045 0x2ff406c86850241)) (q (w 0x6fc27e81171ace 0x1425c80ed01de 0x8e408880f0fd6 0x14087808f1035) (w 0x136409b4029802a 0x8f404788730057 0x2d9c1b58b511726 0xbe0028177021e)))) (q (q (q (w 0x158466f87571a1d 0x2034084858b1e06 0x2e4c2ad83dd102a 0x41d41b7840516a2) (w 0x1ac40028177021e 0x8c4048029005e 0x1d1c3dd86fa8053 0x5dc08784b70f06)) (q (w 0xa4407402f800a 0x7843e08e6c8053 0x15840178cdf0b16 0x8f40848dff1612) (w 0x2d445c9855b01fa 0x23c5b3813106d6 0x5dc014884b1106 0x202c0028023021e))) (q (q (w 0x46c00740239026 0x584074402982a2 0x1a64010810f0366 0x462010c0050252) (w 0x84407402f8a06 0x2a40c880408043 0x8601080228083 0x79c0f680f50051)) (q (w 0x2fc0d68b33060e 0x8601088108047 0x3c044812301d1 0x1a6405f81b30082) (w 0x86010881280ab 0xca031c10f0fe5 0xce2f98f291ebe 0x9c40d8d1d0049))))) (q (q (q (q (w 0x1462012c0210fd6 0x11d41dc8573003e 0x13f4294802507da 0x3b409580ef037e) (w 0x7e00280210fd6 0x20240348d1d07b9 0x5dc1b782910512 0x14010801f021e)) (q (w 0x202c4098811101e 0x15414a8018803f 0x217200cc021003e 0x27fc02a801900c6) (w 0x70200cc005003e 0x2d6c1b7887b052a 0x47418681cb001a 0x21ea012c699017e))) (q (q (w 0xc340e581ef16b6 0x943fb810f0252 0x1a6400c885910ee 0x1400f80bf0042) (w 0x206c4a780228033 0xcb45968a47036e 0x220c00687f9034e 0xcc4444027800a)) (q (w 0x43c0208c9f0046 0x21d44418881004e 0x7c05f801910b6 0x4e200cc0050042) (w 0x24428181a9008e 0x2c2200fc249000a 0x2052010c10912c2 0xd5c00f4023800a)))) (q (q (q (w 0x8200fc5030232 0x1f8c61d8b930696 0x156c1b7836b080a 0x15b463740218722) (w 0x7c010c80d0042 0x6403084c30046 0x7e40487eb1032 0x2e3e8800b102d)) (q (w 0x33f400580210045 0x12c03087eb1032 0x2e404801f0032 0x7e77c8b9b1979) (w 0x1e8c5ff87751639 0x1b6422885671e5a 0xe4429485150a3e 0x2e00588128043))) (q (q (w 0x1c1403680131441 0x276457a8de7006a 0x11d440a839118de 0x1584571802f101a) (w 0x13ba017c0051a92 0x45c1f6850316d6 0x1403f886c8067 0x276401a87c68083)) (q (w 0x11d405990871fa2 0x206c0198041101a 0x3c844c4804906de 0x1914374802f052a) (w 0x642ad800b0ac2 0x2e40988090fd6 0x1408780951011 0x2e00c800b1026))))))) (q (q (q (q (q (q (w 0xdbc2028b930055 0x2c405402b96a2 0x304c0c1899e8017 0x1a7c45a8b9b151a) (w 0x8da017cb5118b2 0x47c04083230326 0xce0d4800f010e 0x3d440d86b71169)) (q (w 0xc0398033065a 0x1a6426181b30fd6 0x22d4198831c8007 0x562019c5331572) (w 0x114119813f097e 0x3c0e384ef09ee 0x3d4051816901ce 0x1cc0b381ab01d2))) (q (q (w 0x206c3f580050d32 0x41e42ad85610066 0xe00680030252 0x2ccc0d686b7012d) (w 0xc08781290616 0x6434c80bf0986 0x204c002800b001a 0x1d02001c8111016)) (q (w 0x230a005c0db0576 0x10c00580198326 0x3c0c880808067 0x6cc0da80288083) (w 0x206a021c0bf0d32 0x64c48b4015802a 0x17a4022c35f1186 0x1f4415c8a6106fa)))) (q (q (q (w 0x20341b2854f0136 0x5ac0204047800a 0x54440d8033008e 0xe400a8043021a) (w 0x6c200ac80f0006 0x27a40b5800f0162 0x12e434f812709f6 0x126c0d7809c8067)) (q (w 0x252437180c50cc6 0x5fc15c80a100ea 0x242a7809b0fa2 0x544020400986ca) (w 0x1c6c5a8803c8083 0x18042b084151206 0x3b5412f852d0a6a 0x10419680eb0d7a))) (q (q (w 0xcc406800902d6 0x10c34f88151012 0x5440780050d62 0x2640980030072) (w 0xc00ac10f0071 0x264098009000a 0xaec00582490089 0x9a462988b68067)) (q (w 0x275c00c837c807b 0xe400140198572 0xbe299802e8073 0x2acc58481750079) (w 0xf631284a90c52 0xd9440d802f1029 0x162c01e402f800a 0xcc40c8023102e))))) (q (q (q (q (w 0xce1f682fb06ca 0x304c09b805b1e09 0x6201ec17514a2 0xd9401e87d10136) (w 0xbc06d80330702 0x6600480390006 0x64c3098713007d 0x36c36e800b1186)) (q (w 0x57433b8e648017 0x11d41fd8393064e 0x2c40688190722 0xe400c802f0046) (w 0x2022004c0030012 0x204c001800902f6 0x204c00280148013 0x2b0402c8b708017))) (q (q (w 0x1c94605818100ca 0x68a00ac4150efe 0xa00cc39b130e 0xe40880090016) (w 0xa004c11d01d1 0x79c6d640038abe 0x27bc7bd81bc8017 0x204a017c1011c56)) (q (w 0x1ac1e740038006 0x12d46fd813509d6 0x3362019cc4b01f6 0x13fc24e82490e72) (w 0xe600287170db6 0xc283818714ad 0xf600287fd01da 0x1544489835711cd)))) (q (q (q (w 0x292c37640418db6 0x61c08b8141029a 0x11600180438a02 0x11e00180771031) (w 0x62c22f8e0d19b5 0x206c02387ea8093 0x1b6c57240479022 0x114408404b8006)) (q (w 0x4c01888ec808b 0x734107820b05fe 0x283c0c781bd0502 0x1e62009c023008e) (w 0x1cc186818f0b66 0x3434c811d20f2 0x20240018501017e 0x11c00185010026))) (q (q (w 0x4e3f58811008a 0x3834365848b1691 0x3d415580f50db6 0x1fac00981028063) (w 0xc01c881a8027 0xc020881a8073 0x3042f8804a8083 0x14a401884a3057a)) (q (w 0x203401582390b2a 0xe4020880f1036 0xae01180130006 0x13fc44d85db006d) (w 0xf6408583ba8063 0x127427f85270bb6 0xc440b80050006 0xc01584ff141e)))))) (q (q (q (q (q (w 0xc38b881a8063 0x20d45879046806f 0x24c0d182ff060a 0x2c3201cc58b03aa) (w 0x111c5ff8b990a2a 0x2b1c0358b6f0083 0x8c001856910e6 0x1243ed4045800a)) (q (w 0x2dbc1c88040808f 0x4064022804700d6 0xdc4078039102e 0xc2b4802b0062) (w 0x25f2015c0230026 0x114400185691736 0x2972018c02311c6 0x3dc33e84ef05fa))) (q (q (w 0x2034072836d0a36 0x11442c5842f024a 0x8c34f852511c6 0xc4407852709f2) (w 0x3d2a01bc0030026 0xdc0de881701ee 0x8c0018031101e 0x5c404402b8056)) (q (w 0xc40d84ff127e 0x5140f78df2802f 0x3c2608123166a 0x1a640d981ad0236) (w 0x3d2007c005017e 0x6b400786c903ce 0x206c404800f817e 0x344da40318056)))) (q (q (q (w 0x5c0188809006f 0xa00bc02b0026 0x6bc11140318106 0x4a463e800b00fa) (w 0x13fc12488090d32 0xe14424400b8006 0x15440740398006 0x7c42340418072)) (q (w 0x2032022c0030ad2 0x15a40058041003e 0xac00b80230006 0x255429785e48017) (w 0x2dac00fcb9b06c6 0x2ef43a1812909de 0x202400689b320f2 0xc1f684ff0062))) (q (q (w 0x219a020c69f1742 0xc01c8f410116 0x7c0c740398026 0x26cc83c8bbd0e86) (w 0x10401c8045001a 0x8c0098ba10016 0x2e00b869f0056 0x2c009c04f0005)) (q (w 0x9fc48f400b9022 0x3409a836f00a2 0x1a5c0f7830d01ee 0x2c40c4017817e) (w 0x5844b48cc88017 0x12e43518aa51426 0x17fc78a401f89f2 0x141c0768a568057))))) (q (q (q (q (w 0xc27182e3030e 0xffa01cc7eb0016 0x3abc2dc82b306ee 0x58c0808e2b060a) (w 0xbc005404189c6 0x116404802f8046 0x10400b806f0565 0x38c2020c00b09c6)) (q (w 0x1a7c5d08125085e 0x205c011800b1366 0x104022800d002e 0x15a402e881a802f) (w 0x5c009404189c6 0x15c00540138072 0x52409d898c802f 0x61c0a78c870232))) (q (q (w 0x1fac002850701da 0x2c27182e30006 0x8c0928e308073 0x267a022c00b0d3e) (w 0x1cfc3bc8033177a 0x26cc0228c4b0e8a 0x1a7c5d0800d20f2 0xbc404800b0046)) (q (w 0x5e00980170072 0x5c00580410005 0xce08187ea805f 0x1dec0824039802e) (w 0x2034035838d1ab2 0xc40586e100e2 0x2c01181010ac6 0x2a345e887ac8083)))) (q (q (q (w 0x1c2b48041033a 0x8c2b1869f0006 0x202a020c8090016 0x203c0018041016a) (w 0x1c00b802f0072 0x2e40c80130016 0x142c3fc40139312 0x33c06f401789fe)) (q (w 0x9dc348801d009a 0x31d40518a4f029a 0x29434a8aa507ca 0x45c4858013102e) (w 0xc0c385010086 0x202440d85510fd6 0xbe08a8816803b 0x16146ca85130acd))) (q (q (w 0xbc14a836f02e2 0x18ac35986110f52 0x15a468e88e30c5a 0x1ac437280030016) (w 0xbe1b2800b0c8a 0xc45a8a4306d5 0x7401788108073 0x1fda00bc003002e)) (q (w 0x1ff429385f30976 0x2c00180170ff2 0x5e002801d0d3e 0x14040d48111102d) (w 0x129a017c32d0006 0x17cc0578893014a 0x161446d8fd102fa 0xa541b7817102a6)))))))) (q (q (q (q (q (q (w 0xe43168339005e 0x19142b48d1d11c6 0x1400185010016 0x2c32286b10dca) (w 0x5c00e881106ca 0x5a46d240178fd6 0x204400186990012 0x420c0074009802e)) (q (w 0x3400580090ff2 0x24a440a4009802e 0xcc419c862d0c56 0x27fc012803911c6) (w 0x1400580030a02 0xcc419c86c2803b 0x21d4256898511c6 0x2c44180270be6))) (q (q (w 0x14004881b002e 0x9400e87ea804b 0x5c00486e51036 0x261b2800b0c8a) (w 0xc00580f30059 0x2c32280d4802f 0x203c0658816803b 0x2c0018569003a)) (q (w 0x7c001401d8012 0xcb401084cc804b 0x861c880030ad2 0xd40978e390609) (w 0x2d441c983f307f6 0x274436c40278722 0xa24013864b0c9a 0xe44010836b06d2)))) (q (q (q (w 0x16cc012880f101a 0x8c40d8017003a 0x5e404800b0012 0xf6455287ab0235) (w 0x203a00ec00309fe 0x7440680b90042 0x8c790832d102e 0xc2b480131036)) (q (w 0x2400b800b0c8a 0x96c35040139012 0x243430887a90ace 0x3474471862d0c56) (w 0x4c00580030ad2 0x3c40d4013800a 0x4c006800b2106 0x3a4c7b9813c801f))) (q (q (w 0x8c2f9892b1cc6 0x2c00189b3132a 0x4c007869f001a 0x3a4c7b9880e802f) (w 0x8c2f9892b1cc6 0x2c02a89b3132a 0x3c34f8013001a 0x3400b8036801b)) (q (w 0x2640880130012 0x55c42a400d9016 0x1c9c05b400f908a 0x14c00640138dea) (w 0xc004800f0006 0x2400181550036 0x3468e800a801b 0x205c0798002801f))))) (q (q (q (q (w 0xc00f880e802f 0x203200ec00f102e 0x2c00b801d0876 0x3e006800f0046) (w 0x75443c84f90159 0x2c2b4862500ce 0x26ba00bc0050006 0x3dc51280110a52)) (q (w 0xf64277818d154a 0x3400584ff0156 0x224c001800910be 0x21e2008c005002e) (w 0x30c0028003003e 0x5c449801110da 0x2c0018569109e 0x46002800f001a))) (q (q (w 0x5200bc0090065 0x15a40158ec90032 0x17cc73180090006 0x56005800d0d3e) (w 0x203403586a10075 0xc2b480150062 0x24ac34f85f31cc6 0x340078011002e)) (q (w 0x6a006c8090016 0x26408800d0012 0xf443c400d80ae 0x3e0028009000e) (w 0x19e40008f3905fd 0x26dc5e8859d0026 0xcc419c862d1c62 0x17cc4c28ed511c6)))) (q (q (q (w 0x2c68e869f0012 0xe044364001801a 0x224c00783ff0226 0x2c68e80090002) (w 0x17a000c005001a 0x3c841b7833102a6 0x238c7ae862d0ac6 0x240018001052a)) (q (w 0x2c32283650dca 0x6404800d0d62 0x1a7c6be8bd10bd5 0x2c004800d0be6) (w 0x140cc80e6800b 0x17cc4c28ed5065a 0x4006800b0046 0x52c4db85208003))) (q (q (w 0xc00385690a72 0x17cc34f8d7d1cc6 0x21040058009001a 0x3b5400081010ac6) (w 0x24006800b0be6 0x202400080230066 0x202c7fd88168007 0xa401f81ed0326)) (q (w 0x238c31282e3017e 0x8c2f98ed5065a 0x3400484e30016 0x167a000c0030002) (w 0x6640fc8a2d0606 0x205c07386970052 0x238c31182e3017e 0x17cc7c2800309c6)))))) (q (w 0x40118a47065a 0x5800d0012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h47 h52 h58 h59 h60 h63 h64 h78 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3936,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,Z1850,Z2771⟩,⟨⟨Z179,Z4124,Z179,Z179⟩,Z1187,Z2035,(R u121 Z2936 121)⟩,⟨Z522,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2256,Z3353⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1655 u92 92),(R Z2484 u111 111),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,(R u37 Z1906 37),(R Z2803 u117 117)⟩,⟨(R u79 Z331 79),Z1213,Z2056,(R u57 Z3111 57)⟩,⟨(R u79 Z551 79),(R u85 Z1482 85),(R u101 Z2311 101),Z3471⟩,⟨Z898,(R Z1737 u33 33),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R (R Z2856 u117 117) u127 127)⟩,⟨Z402,Z1230,(R u121 Z2106 121),Z3186⟩,⟨Z606,(R Z1525 u14 14),(R Z2355 u14 14),Z3522⟩,⟨Z928,Z1771,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z156,Z4072,Z156,Z156⟩,(R u21 Z1130 21),Z2011,Z2901⟩,⟨Z455,Z1288,(R Z2169 u122 122),Z3310⟩,⟨(R u79 Z755 79),(R u79 Z1591 79),(R u63 (R u47 Z2390 47) 63),Z3613⟩,⟨(R Z959 u17 17),Z1809,Z2685,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3945 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,Z1868,(R Z2778 u53 53)⟩,⟨⟨Z183,Z4131,Z183,Z183⟩,Z1191,Z2044,(R u121 Z2940 121)⟩,⟨(R Z534 u15 15),(R Z1389 u92 92),Z2264,Z3375⟩,⟨(R u79 Z811 79),Z1712,Z2488,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u37 Z1911 37),Z2813⟩,⟨(R u79 Z344 79),Z1217,Z2061,(R u121 Z3137 121)⟩,⟨(R u79 Z557 79),(R u85 Z1493 85),Z2329,Z3491⟩,⟨Z903,Z1752,(R Z2588 u122 122),Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u47 (R u37 Z1960 37) 47),Z2863⟩,⟨Z406,(R u57 Z1242 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3200⟩,⟨(R Z614 u92 92),Z1533,Z2366,Z3546⟩,⟨(R Z934 u81 81),Z1782,Z2641,Z3854⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,(R (R Z1154 u31 31) u151 151),Z2021,Z2908⟩,⟨Z499,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u47 Z2188 47),(R (R Z3315 u124 124) u127 127)⟩,⟨(R (R u79 Z773 79) u111 111),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2435,Z3637⟩,⟨Z968,(R Z1814 u97 97),(R Z2694 u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3951 u14 14) u78 78),Z35,Z35⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1875 37),Z2793⟩,⟨⟨Z187,Z4139,Z187,Z187⟩,Z1197,Z2048,(R u121 Z2944 121)⟩,⟨Z542,Z1393,(R Z2275 u124 124),Z3427⟩,⟨Z821,Z1726,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3704⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨Z370,Z1221,(R u57 Z2074 57),Z3158⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1504,Z2340,Z3500⟩,⟨Z920,Z1756,(R Z2593 u122 122),Z3773⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u85 Z1107 85),(R u47 (R u37 Z1972 37) 47),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z429 u10 10) u137 137),(R u57 Z1254 57),Z2152,(R Z3207 u122 122)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1544,(R Z2377 u78 78),Z3551⟩,⟨Z943,(R Z1791 u33 33),Z2645,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,Z4110,Z164,Z164⟩,(R u85 Z1166 85),Z2025,(R u57 Z2923 57)⟩,⟨(R Z506 u78 78),(R (R Z1336 u92 92) u122 122),(R Z2219 u111 111),Z3321⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2450,Z3644⟩,⟨Z972,Z1825,Z2753,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3957 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1028,(R u101 Z1891 101),Z2797⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4150,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1202,Z2052,(R u121 Z3041 121)⟩,⟨Z546,(R u21 Z1456 21),(R u37 Z2284 37),Z3446⟩,⟨Z883,Z1730,Z2551,Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1937 101),Z2842⟩,⟨(R Z377 u136 136),Z1225,(R u121 Z2093 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z592,Z1515,(R Z2351 u14 14),Z3506⟩,⟨Z924,(R Z1761 u97 97),Z2613,Z3816⟩⟩,⟨⟨⟨Z151,Z4068,Z151,Z151⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2887⟩,⟨(R u65 Z441 65),(R u121 Z1271 121),(R Z2164 u122 122),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1582 79),(R u47 Z2383 47),Z3598⟩,⟨Z953,Z1799,Z2677,Z3903⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u85 Z1170 85),Z2030,(R u57 Z2927 57)⟩,⟨Z515,(R (R Z1340 u92 92) u122 122),Z2250,Z3326⟩,⟨Z797,Z1646,Z2477,Z3651⟩,⟨Z982,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2767,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3938,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,Z1865,(R Z2775 u53 53)⟩,⟨⟨Z180,Z4125,Z180,Z180⟩,Z1188,Z2036,(R u121 Z2937 121)⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2258,Z3357⟩,⟨(R u79 Z808 79),Z1656,(R Z2485 u111 111),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u92 92),(R u37 Z1907 37),Z2806⟩,⟨(R u79 Z334 79),Z1214,Z2057,(R u57 Z3112 57)⟩,⟨Z554,(R u85 Z1487 85),(R u101 Z2320 101),Z3473⟩,⟨Z899,Z1749,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1083 21),Z1957,(R (R Z2858 u117 117) u127 127)⟩,⟨Z403,Z1231,Z2117,Z3192⟩,⟨Z609,(R Z1526 u14 14),Z2356,Z3524⟩,⟨Z929,Z1773,Z2627,Z3823⟩⟩,⟨⟨⟨Z157,Z4075,Z157,Z157⟩,(R u21 Z1133 21),Z2016,Z2902⟩,⟨Z488,Z1293,Z2170,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u79 Z761 79),(R u79 Z1596 79),(R u63 (R u47 Z2394 47) 63),Z3632⟩,⟨(R Z960 u17 17),Z1810,Z2686,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3946 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1869,Z2790⟩,⟨⟨Z184,Z4133,Z184,Z184⟩,Z1193,Z2045,(R u121 Z2941 121)⟩,⟨(R Z538 u15 15),(R Z1390 u92 92),Z2267,Z3385⟩,⟨(R u79 Z812 79),Z1723,(R u57 Z2490 57),Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R u63 Z2814 63)⟩,⟨(R u79 Z346 79),Z1218,Z2064,(R u121 Z3138 121)⟩,⟨Z558,Z1496,Z2330,Z3495⟩,⟨(R Z904 u17 17),Z1753,(R Z2589 u122 122),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),Z2869⟩,⟨(R u1 Z417 1),(R u57 Z1245 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3204⟩,⟨(R Z615 u92 92),Z1537,Z2367,Z3547⟩,⟨Z936,Z1785,Z2642,Z3866⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,(R u85 Z1156 85),Z2022,Z2909⟩,⟨Z500,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨(R (R u79 Z774 79) u111 111),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u47 Z2437 47),Z3639⟩,⟨Z969,(R Z1817 u97 97),(R Z2697 u124 124),(R (R Z3918 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3952 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u37 Z1879 37),Z2794⟩,⟨⟨Z188,Z4141,Z188,Z188⟩,Z1199,Z2049,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z543 79),Z1447,Z2276,Z3428⟩,⟨Z822,Z1727,Z2541,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R Z2829 u53 53)⟩,⟨Z371,Z1222,(R u57 Z2076 57),Z3166⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1507,Z2341,Z3501⟩,⟨Z921,Z1757,Z2594,Z3774⟩⟩,⟨⟨⟨Z148,Z4061,Z148,Z148⟩,(R u85 Z1108 85),(R u47 (R u37 Z1973 37) 47),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z434 65),(R Z1256 u17 17),Z2156,(R Z3209 u122 122)⟩,⟨(R u79 Z656 79),(R Z1547 u78 78),(R Z2378 u78 78),Z3557⟩,⟨Z944,Z1796,Z2646,Z3900⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,(R u85 Z1167 85),Z2026,(R u57 Z2924 57)⟩,⟨(R Z507 u78 78),(R (R Z1337 u92 92) u122 122),Z2220,Z3322⟩,⟨Z794,Z1635,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z979,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2764,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3959 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1031,(R u101 Z1895 101),Z2798⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4152,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1203,Z2053,(R (R Z3050 u124 124) u127 127)⟩,⟨Z547,(R (R Z1470 u31 31) u157 157),(R u47 (R u37 Z2287 37) 47),Z3449⟩,⟨Z894,Z1732,Z2560,Z3747⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 Z1938 101),Z2851⟩,⟨Z399,Z1226,(R u121 Z2096 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z596,Z1518,(R Z2352 u14 14),Z3517⟩,⟨Z925,(R Z1763 u97 97),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z152,Z4069,Z152,Z152⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2888⟩,⟨(R u65 Z446 65),(R u121 Z1274 121),(R Z2166 u122 122),Z3304⟩,⟨(R u79 Z751 79),Z1584,(R u63 (R u47 Z2385 47) 63),Z3601⟩,⟨Z954,Z1800,Z2679,Z3906⟩⟩,⟨⟨⟨Z176,Z4117,Z176,Z176⟩,(R u85 Z1171 85),Z2031,(R u57 Z2928 57)⟩,⟨Z516,Z1341,Z2251,Z3327⟩,⟨(R (R Z798 u14 14) u15 15),Z1647,Z2478,Z3661⟩,⟨(R Z983 u81 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2768,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3943 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,Z1866,(R Z2776 u53 53)⟩,⟨⟨Z181,Z4126,Z181,Z181⟩,Z1189,Z2042,(R u121 Z2938 121)⟩,⟨Z532,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2260,Z3359⟩,⟨(R u79 Z809 79),(R Z1657 u92 92),(R Z2486 u111 111),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R u63 Z2811 63)⟩,⟨(R u79 Z335 79),Z1215,Z2058,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u79 Z555 79),(R u85 Z1488 85),(R u101 Z2322 101),Z3475⟩,⟨Z900,Z1750,Z2580,Z3755⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1084 21),Z1958,Z2859⟩,⟨Z404,Z1235,Z2122,Z3193⟩,⟨(R Z612 u92 92),Z1527,Z2358,Z3525⟩,⟨(R Z930 u81 81),Z1774,Z2630,Z3824⟩⟩,⟨⟨⟨Z158,Z4077,Z158,Z158⟩,(R u21 Z1141 21),Z2017,Z2906⟩,⟨Z489,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u47 Z2183 47),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u79 Z771 79),Z1606,(R u63 (R u47 Z2399 47) 63),Z3633⟩,⟨(R Z962 u17 17),Z1811,Z2689,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3949 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1870,Z2791⟩,⟨⟨Z185,Z4134,Z185,Z185⟩,Z1194,Z2046,(R u121 Z2942 121)⟩,⟨(R u79 Z539 79),(R Z1391 u92 92),(R Z2270 u124 124),Z3424⟩,⟨(R u79 Z813 79),Z1724,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3697⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,(R u21 Z1050 21),(R Z1931 u166 166),(R u63 Z2815 63)⟩,⟨(R Z349 u69 69),Z1219,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨Z565,Z1500,Z2332,Z3496⟩,⟨(R Z906 u17 17),Z1754,(R Z2591 u122 122),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),(R u47 (R u37 Z1969 37) 47),Z2875⟩,⟨(R u1 Z420 1),(R u57 Z1248 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨(R Z616 u92 92),Z1539,Z2369,Z3548⟩,⟨Z941,(R Z1787 u33 33),Z2643,Z3868⟩⟩,⟨⟨⟨Z162,Z4106,Z162,Z162⟩,(R u85 Z1157 85),Z2023,Z2910⟩,⟨Z501,Z1320,(R Z2217 u111 111),Z3318⟩,⟨(R (R u79 Z775 79) u111 111),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u47 Z2439 47),Z3641⟩,⟨Z970,Z1818,(R Z2698 u124 124),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3953 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795⟩,⟨⟨Z189,Z4144,Z189,Z189⟩,Z1200,Z2050,(R u121 Z3039 121)⟩,⟨(R u79 Z544 79),(R u21 Z1452 21),(R u47 (R u37 Z2278 37) 47),Z3430⟩,⟨Z823,Z1728,Z2547,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2838⟩,⟨Z373,Z1223,(R u57 Z2080 57),Z3168⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1511,Z2343,Z3503⟩,⟨Z922,Z1758,Z2606,Z3810⟩⟩,⟨⟨⟨Z149,Z4063,Z149,Z149⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z437 65),(R u121 Z1265 121),Z2158,(R Z3210 u122 122)⟩,⟨(R u79 Z657 79),(R Z1550 u78 78),(R Z2379 u78 78),Z3560⟩,⟨Z945,Z1797,Z2674,Z3901⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,(R u85 Z1168 85),Z2028,(R u57 Z2925 57)⟩,⟨(R Z510 u78 78),(R (R Z1338 u92 92) u122 122),(R Z2221 u111 111),Z3323⟩,⟨Z795,Z1636,Z2473,Z3647⟩,⟨Z980,(R (R Z1841 u52 52) u164 164),Z2765,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2799⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4163,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1205,Z2054,Z3105⟩,⟨Z548,(R u85 Z1475 85),(R u47 (R u37 Z2290 37) 47),Z3469⟩,⟨Z896,(R Z1734 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R (R Z2853 u117 117) u127 127)⟩,⟨Z400,Z1227,(R u121 Z2100 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z600,(R Z1521 u14 14),(R Z2353 u14 14),Z3519⟩,⟨Z926,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨Z154,Z4070,Z154,Z154⟩,Z1128,(R u101 Z2000 101),Z2895⟩,⟨(R u65 Z447 65),(R u121 Z1277 121),(R Z2167 u122 122),Z3305⟩,⟨(R u79 Z752 79),(R u79 Z1585 79),(R u47 Z2387 47),Z3603⟩,⟨Z956,Z1801,Z2680,Z3907⟩⟩,⟨⟨⟨Z177,Z4120,Z177,Z177⟩,Z1180,Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z520,Z1355,Z2253,Z3328⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1653 u92 92),(R Z2482 u111 111),Z3663⟩,⟨(R Z985 u81 81),Z1845,Z2769,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3944 u14 14) u78 78),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z995,Z1867,(R Z2777 u53 53)⟩,⟨⟨Z182,Z4129,Z182,Z182⟩,Z1190,Z2043,(R u121 Z2939 121)⟩,⟨(R Z533 u15 15),(R Z1388 u92 92),Z2262,Z3373⟩,⟨(R u79 Z810 79),(R Z1658 u92 92),Z2487,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u92 92),(R u37 Z1910 37),Z2812⟩,⟨(R u79 Z343 79),Z1216,Z2060,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z556 79),(R u85 Z1490 85),(R Z2325 u111 111),Z3488⟩,⟨Z901,Z1751,Z2586,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4053,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),Z2862⟩,⟨Z405,(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3199⟩,⟨Z613,Z1530,Z2361,Z3545⟩,⟨(R Z932 u81 81),Z1775,Z2639,Z3825⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,(R u21 Z1142 21),Z2019,Z2907⟩,⟨Z495,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2185,(R (R Z3313 u124 124) u127 127)⟩,⟨(R (R u79 Z772 79) u111 111),Z1620,(R u47 (R Z2404 u15 15) 47),Z3635⟩,⟨Z967,(R Z1813 u97 97),Z2692,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3950 u14 14) u78 78),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2792⟩,⟨⟨Z186,Z4137,Z186,Z186⟩,Z1195,Z2047,(R u121 Z2943 121)⟩,⟨Z541,(R Z1392 u92 92),(R Z2272 u124 124),Z3425⟩,⟨Z820,Z1725,(R u121 Z2516 121),Z3703⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),(R u63 Z2823 63)⟩,⟨Z353,Z1220,(R u57 Z2070 57),(R (R Z3155 u117 117) u127 127)⟩,⟨Z570,Z1501,Z2335,Z3498⟩,⟨(R Z908 u17 17),Z1755,(R Z2592 u122 122),Z3769⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R u57 Z1251 57),Z2150,(R Z3206 u122 122)⟩,⟨(R Z617 u92 92),Z1541,Z2372,Z3550⟩,⟨Z942,(R Z1788 u33 33),Z2644,Z3895⟩⟩,⟨⟨⟨Z163,Z4107,Z163,Z163⟩,(R u85 Z1159 85),Z2024,Z2911⟩,⟨Z505,Z1331,(R Z2218 u111 111),Z3319⟩,⟨(R (R u79 Z776 79) u111 111),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u47 Z2444 47),Z3642⟩,⟨Z971,Z1822,(R Z2699 u124 124),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3954 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1027,(R u101 Z1889 101),Z2796⟩,⟨⟨Z190,Z4146,Z190,Z190⟩,Z1201,Z2051,(R u121 Z3040 121)⟩,⟨(R u79 Z545 79),(R u21 Z1455 21),(R u37 Z2281 37),Z3445⟩,⟨(R Z829 u78 78),Z1729,Z2548,Z3745⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),Z2839⟩,⟨(R Z375 u136 136),Z1224,(R Z2086 u33 33),Z3178⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1513,Z2346,Z3505⟩,⟨Z923,(R Z1760 u97 97),Z2607,Z3811⟩⟩,⟨⟨⟨Z150,Z4067,Z150,Z150⟩,(R u85 Z1110 85),(R u101 Z1987 101),Z2886⟩,⟨(R u65 Z440 65),(R u121 Z1268 121),Z2161,(R u63 (R u47 Z3225 47) 63)⟩,⟨(R u79 Z660 79),Z1580,(R Z2381 u78 78),Z3561⟩,⟨Z946,Z1798,Z2676,Z3902⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,(R u85 Z1169 85),Z2029,(R u57 Z2926 57)⟩,⟨Z512,(R Z1339 u122 122),(R Z2222 u111 111),Z3325⟩,⟨Z796,Z1641,Z2474,Z3649⟩,⟨Z981,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2766,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u92 92),Z1905,(R Z2802 u117 117)⟩,⟨(R (R Z322 u5 5) u15 15),Z1206,Z2055,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u79 Z550 79),(R u85 Z1481 85),(R u101 Z2310 101),Z3470⟩,⟨Z897,(R Z1735 u33 33),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R (R Z2854 u117 117) u127 127)⟩,⟨Z401,Z1228,(R u121 Z2102 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z604,(R Z1524 u14 14),(R Z2354 u14 14),Z3521⟩,⟨Z927,Z1770,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z155,Z4071,Z155,Z155⟩,Z1129,(R Z2009 u111 111),Z2899⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),(R Z2168 u122 122),Z3306⟩,⟨(R u79 Z753 79),(R u79 Z1587 79),(R u63 (R u47 Z2388 47) 63),Z3604⟩,⟨(R Z957 u17 17),Z1808,Z2683,Z3908⟩⟩,⟨⟨⟨Z178,Z4122,Z178,Z178⟩,Z1182,Z2034,(R u121 Z2935 121)⟩,⟨Z521,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2254,Z3351⟩,⟨(R (R Z800 u14 14) u15 15),(R Z1654 u92 92),(R Z2483 u111 111),Z3665⟩,⟨(R Z988 u81 81),Z1849,Z2770,Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
