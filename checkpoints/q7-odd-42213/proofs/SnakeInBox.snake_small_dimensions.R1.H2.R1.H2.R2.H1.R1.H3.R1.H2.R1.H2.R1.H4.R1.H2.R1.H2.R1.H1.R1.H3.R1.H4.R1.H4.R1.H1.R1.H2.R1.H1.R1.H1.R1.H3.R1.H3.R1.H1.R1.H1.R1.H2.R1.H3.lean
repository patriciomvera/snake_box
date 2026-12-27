import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 155653) (lf 3288719399) (lf 123709622509781) (lf 141303419248833)) (node (lf 11745239183) (lf 3691298838) (lf 17114587355) (lf 3244397)) (node (lf 14429642899) (lf 106115691372719) (lf 131957033582820) (lf 126456722931776)) (node (lf 125906229436549) (lf 15906611405) (lf 9445818464107210014896) (lf 125906229436549))) (node (node (lf 13221601413) (lf 1450033) (lf 1126021967399051418) (lf 3178761)) (node (lf 12013707411) (lf 101717107974297) (lf 1013431976714764496) (lf 117657408552976)) (node (lf 972861642219094152) (lf 4362584096) (lf 132507057823949) (lf 131955623329876)) (node (lf 127005338443943) (lf 14966972615) (lf 16980549861) (lf 127005338443943))) (node (node (lf 13355835527) (lf 132504104607919) (lf 16980353243) (lf 3227943)) (node (lf 14295408787) (lf 2056379) (lf 9003074083391570215076) (lf 131951596797976)) (node (lf 10403111055) (lf 116561924366468) (lf 69826572574767) (lf 138553766936676)) (node (lf 57727649128485) (lf 132505178595473) (lf 17114816699) (lf 57727649128485))) (node (node (lf 84122371432581) (lf 12282405043) (lf 69825498701903) (lf 3195211)) (node (lf 47830433718279) (lf 16980025517) (lf 9076870067985174806694) (lf 139650057355316)) (node (lf 55528357437477) (lf 1794253) (lf 1080995317645164718) (lf 55528357437477)) (node (lf 1433773) (lf 50583239688212) (lf 141304358985967) (lf 1433773)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 123159866687700) (lf 1157564758318907584)) (node (lf 13892968591) (lf 101717107859607) (lf 17114587343) (lf 3211631)) (node (lf 14429905047) (lf 140200686117039) (lf 1941613) (lf 1736788)) (node (lf 1368103) (lf 5436465223) (lf 9445818463007429755056) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 35737416605737) (lf 68725718605909) (lf 3227925)) (node (lf 29138736029715) (lf 106115288703145) (lf 1153045214430691536) (lf 138548129792016)) (node (lf 972878684850651272) (lf 12953526449) (lf 132507057627309) (lf 125358687682646)) (node (lf 100617059360903) (lf 16040714383) (lf 16443547829) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 139103322218701) (lf 3244331)) (node (lf 14295441557) (lf 12953542837) (lf 60480119693382) (lf 105564391079976)) (node (lf 14966513807) (lf 56630687883271) (lf 13503584177088541343790) (lf 139653412798566)) (node (lf 468400752277356552) (lf 132506252353681) (lf 8389492828) (lf 468400752277356552))) (node (node (lf 756683911430455428) (lf 12282388627) (lf 12913288357382577635406) (lf 3211601)) (node (lf 10256777027746147745798) (lf 1564735) (lf 57731273498665) (lf 117659958689846)) (node (lf 55528894341157) (lf 6241787981) (lf 62129856946225) (lf 55528894341157)) (node (lf 3288703013) (lf 1098997070629994644) (lf 9445881521099197104318) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 16040468655) (lf 6376104027) (lf 3195139)) (node (lf 936828446616682632) (lf 7010591510958326464662) (lf 53332690051105) (lf 3342703)) (node (lf 13745439023113) (lf 17114325179) (lf 68727060930637) (lf 1884262)) (node (lf 56628540153895) (lf 7449731143) (lf 2007219) (lf 56628540153895))) (node (node (lf 4764803079) (lf 62126769446953) (lf 68725718556749) (lf 3277079)) (node (lf 46732801155093) (lf 864792845495992472) (lf 59380608049188) (lf 100065759117336)) (node (lf 1794203) (lf 55531042021381) (lf 1135039063399366828) (lf 139652339056726)) (node (lf 819750800968704134) (lf 53331750412305) (lf 17114783927) (lf 819750800968704134))) (node (node (lf 13745036271621) (lf 106114751733905) (lf 14832804045) (lf 3162431)) (node (lf 12147925125) (lf 16980074677) (lf 131407277777063) (lf 125355600674856)) (node (lf 122058542629006) (lf 118211393151111) (lf 132507192058031) (lf 122058542629006)) (node (lf 8560118009301034123428) (lf 1080987069898653840) (lf 16980599021) (lf 8560118009301034123428))) (node (node (lf 9731940485) (lf 3557064724) (lf 123710025162959) (lf 3178845)) (node (lf 118207768879251) (lf 69823350956087) (lf 7584161893) (lf 131953610063926)) (node (lf 99517413531813) (lf 7315628109) (lf 508966138500743216) (lf 99517413531813)) (node (lf 1450157) (lf 51682885550102) (lf 141304359002337) (lf 1450157)))) (node (node (node (lf 10000343173) (lf 12819226767) (lf 16846135515) (lf 3293443)) (node (lf 1543675923) (lf 9076653869361651826838) (lf 53332622934048) (lf 83572547584016)) (node (lf 17593863946248) (lf 17114325167) (lf 68726792429613) (lf 117661971955796)) (node (lf 10846928735012546469894) (lf 14027448519) (lf 2056419) (lf 10846928735012546469894))) (node (node (lf 10134560903) (lf 106114751783081) (lf 139103322218715) (lf 3227941)) (node (lf 10268876947) (lf 1531963) (lf 9003074085041039229124) (lf 117657945423896)) (node (lf 1269901) (lf 117111747289221) (lf 1957999) (lf 138553498501216)) (node (lf 26940786663461) (lf 12396644407632502292496) (lf 17114833147) (lf 26940786663461))) (node (node (lf 9740061023700435124228) (lf 8855301943827497320616) (lf 53332690034775) (lf 3342661)) (node (lf 1237015) (lf 1581229) (lf 9076870068535266394278) (lf 123157382692916)) (node (lf 53330676293657) (lf 126458200121478) (lf 140203773452495) (lf 53330676293657)) (node (lf 8560118009301034107016) (lf 745559) (lf 8523726942) (lf 8560118009301034107016))) (node (node (lf 13758472325) (lf 1499191) (lf 15101321423) (lf 3211615)) (node (lf 100615582834823) (lf 11732417495893935570990) (lf 132506789404901) (lf 116561118134336)) (node (lf 125906229469349) (lf 14027432077) (lf 132507057856721) (lf 125906229469349)) (node (lf 1417357) (lf 999917878962077846) (lf 141304358772929) (lf 1417357))))) (node (node (node (node (lf 155655) (lf 4228259887) (lf 119311441764505) (lf 1157564759124345056)) (node (lf 13892722831) (lf 34088551759894) (lf 140202699579599) (lf 3260781)) (node (lf 118209782145171) (lf 12953575607) (lf 128108541542568) (lf 131954281152576)) (node (lf 810742502202318980) (lf 15906480269) (lf 8892402629997261095088) (lf 810742502202318980))) (node (node (lf 11074183301) (lf 35737416622121) (lf 1810525) (lf 3293449)) (node (lf 12013723795) (lf 106115288719529) (lf 1153045214564942040) (lf 123154966773776)) (node (lf 972878684850667668) (lf 35738289045536) (lf 132507057823917) (lf 138552693194836)) (node (lf 100616656707719) (lf 16040714439) (lf 16980549845) (lf 100616656707719))) (node (node (lf 11208417415) (lf 132503030849681) (lf 123709890928845) (lf 3309863)) (node (lf 117110136283283) (lf 16845889723) (lf 9003074085041038983332) (lf 138548666662936)) (node (lf 14966546583) (lf 125358017388676) (lf 69826438291535) (lf 139653278580836)) (node (lf 468400752277372964) (lf 132506252353741) (lf 16846119099) (lf 468400752277372964))) (node (node (lf 92918464454789) (lf 12550840499) (lf 69825364451415) (lf 3244363)) (node (lf 47832447000599) (lf 2072757) (lf 1908841) (lf 105565330604086)) (node (lf 29139809902597) (lf 1794255) (lf 1144046262788145326) (lf 29139809902597)) (node (lf 1532079) (lf 1098999269854716100) (lf 9445881521099734106334) (lf 1532079)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 119311374647448) (lf 1157563658807279808)) (node (lf 927837190414786694) (lf 100617327796375) (lf 9371954918371161194702) (lf 3244399)) (node (lf 118209782145159) (lf 17114341567) (lf 68727060930661) (lf 1753174)) (node (lf 30239724216359) (lf 6376005711) (lf 2023669) (lf 30239724216359))) (node (node (lf 1105927) (lf 35737416605713) (lf 53332555767885) (lf 3293461)) (node (lf 46732801122323) (lf 101716973658265) (lf 15504023779) (lf 139647641436176)) (node (lf 155037179535378) (lf 17248559289) (lf 139104127590605) (lf 126458199326806)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 16443416757) (lf 127005875364007))) (node (node (lf 1122313) (lf 106114751766673) (lf 15101305037) (lf 3309867)) (node (lf 99516071190661) (lf 1581243) (lf 60480119693350) (lf 1376296)) (node (lf 104463940632718) (lf 1468220762757849094) (lf 13503584176538181550126) (lf 138554572243056)) (node (lf 101716705222823) (lf 1080987069898670284) (lf 1024108) (lf 101716705222823))) (node (node (lf 756688309476966532) (lf 1482805) (lf 123710025195735) (lf 3293521)) (node (lf 10256777044238822162438) (lf 35738356244535) (lf 7584161895) (lf 123157516910646)) (node (lf 55528894275589) (lf 7315529805) (lf 508967238281003088) (lf 55528894275589)) (node (lf 7315267629) (lf 1098999269653250196) (lf 9445881518900173848766) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 12819226791) (lf 761947) (lf 3227907)) (node (lf 936845489248256140) (lf 9076653869361651925158) (lf 53332689952801) (lf 3252619)) (node (lf 18143619751945) (lf 12819292335) (lf 68727060930605) (lf 1966192)) (node (lf 56627600613383) (lf 7449862223) (lf 2056439) (lf 56627600613383))) (node (node (lf 2617434119) (lf 62125695639569) (lf 12839366271999406669900) (lf 3293463)) (node (lf 46732801122309) (lf 833265998702641304) (lf 57181383196708) (lf 105563317338136)) (node (lf 14698111123) (lf 1459212463857246212) (lf 1080994217999302828) (lf 125359358771296)) (node (lf 1035923583082487942) (lf 62128917192781) (lf 16577781975) (lf 1035923583082487942))) (node (node (lf 22541666164741) (lf 132504104607913) (lf 16980353237) (lf 3211583)) (node (lf 14295408773) (lf 2072763) (lf 128108608413863) (lf 131952670539816)) (node (lf 122058542596238) (lf 127008023044231) (lf 140203907735759) (lf 122058542596238)) (node (lf 8560081976655523119240) (lf 712789) (lf 9445872513900345131228) (lf 8560081976655523119240))) (node (node (lf 95117487743109) (lf 3557064724) (lf 140202833862871) (lf 3277149)) (node (lf 10268893319) (lf 69823350956079) (lf 62129454227497) (lf 138550679928886)) (node (lf 95119098552453) (lf 14027432133) (lf 141303419363565) (lf 95119098552453)) (node (lf 15906250925) (lf 119311441649815) (lf 141304359002305) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 16846151899) (lf 3318163)) (node (lf 172051) (lf 9076653868811560468630) (lf 53332622835744) (lf 100065222246416)) (node (lf 17593863929864) (lf 1581121) (lf 13429734148748914294828) (lf 123159530176596)) (node (lf 10847144907794660253702) (lf 14966989007) (lf 2056371) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 97318524493969) (lf 15101305051) (lf 3309861)) (node (lf 99516071190675) (lf 4161232922) (lf 9003074085041039229092) (lf 123155503644696)) (node (lf 1810587) (lf 125907840311429) (lf 69826572574823) (lf 139653010145376)) (node (lf 57727112241189) (lf 12396716465226540220432) (lf 16980599003) (lf 57727112241189))) (node (node (lf 84122371432583) (lf 8855234388183685070992) (lf 69825498701915) (lf 3293511)) (node (lf 30238247673875) (lf 16980123821) (lf 8781695141208057757862) (lf 125356405981236)) (node (lf 53330676293649) (lf 647245) (lf 140203773452463) (lf 53330676293649)) (node (lf 385069) (lf 712723) (lf 8523726910) (lf 385069))) (node (node (lf 918828891648401540) (lf 34638307581975) (lf 17114603743) (lf 3293535)) (node (lf 118207768879239) (lf 11732696719070832541742) (lf 128108608659625) (lf 117660629778496)) (node (lf 125905424130181) (lf 14832738501) (lf 132507057660081) (lf 125905424130181)) (node (lf 1941677) (lf 1108007568621101206) (lf 141304224686305) (lf 1941677))))) (node (node (node (node (lf 141838207991812) (lf 7449485359) (lf 123709622509721) (lf 1157564759124345024)) (node (lf 11745222791) (lf 101717107957927) (lf 14967038159) (lf 3309933)) (node (lf 12282159239) (lf 140200686117047) (lf 131957033582760) (lf 138551351017536)) (node (lf 1026915284316102788) (lf 8707854109071898083468) (lf 9445818464107209818288) (lf 1026915284316102788))) (node (node (lf 13221666949) (lf 35737416622097) (lf 53332555817045) (lf 3326217)) (node (lf 801725406134829203) (lf 106115288719513) (lf 1153045214564942032) (lf 125353990062096)) (node (lf 7969822186296669536392) (lf 4362469408) (lf 139104396091597) (lf 139652204838996)) (node (lf 127005875314855) (lf 13893165199) (lf 16980549813) (lf 127005875314855))) (node (node (lf 13355901063) (lf 106114751766697) (lf 139103322218709) (lf 3162411)) (node (lf 10268876933) (lf 12550824091) (lf 1892455) (lf 139648178307096)) (node (lf 14966546575) (lf 1630279) (lf 69826438291503) (lf 131956831289446)) (node (lf 468396903785332744) (lf 123709085556881) (lf 1144052860663316666) (lf 468396903785332744))) (node (node (lf 92919001325701) (lf 12148170899) (lf 69825364418639) (lf 3293515)) (node (lf 47832446984211) (lf 2072749) (lf 62129454243941) (lf 1490998)) (node (lf 55528894308389) (lf 14631420108) (lf 1144045712428351662) (lf 55528894308389)) (node (lf 12483674284) (lf 990910679573102740) (lf 9445881521099734106302) (lf 12483674284)))) (node (node (node (lf 9798992004) (lf 11879702695) (lf 123159866687640) (lf 3162371)) (node (lf 44532435656713) (lf 105015642742935) (lf 1843297) (lf 3285391)) (node (lf 1253401) (lf 12819325111) (lf 62129722662989) (lf 1835104)) (node (lf 56628003282983) (lf 7449747535) (lf 2056437) (lf 56628003282983))) (node (node (lf 1543577607) (lf 62126769446957) (lf 68725987057749) (lf 3211543)) (node (lf 29138736029701) (lf 106115288604825) (lf 1876069) (lf 92369177608216)) (node (lf 1269907) (lf 1153027620231119024) (lf 139104127590573) (lf 131955757547606)) (node (lf 127005338427527) (lf 1712209) (lf 17114783975) (lf 127005338427527))) (node (node (lf 13745036271623) (lf 132504104607917) (lf 16980386013) (lf 3326251)) (node (lf 117108257235077) (lf 16980123835) (lf 57181517430822) (lf 116559507521576)) (node (lf 122056126677134) (lf 1468229558850871302) (lf 140203907735783) (lf 139654083887216)) (node (lf 101716168319113) (lf 1080978823360118928) (lf 1024092) (lf 101716168319113))) (node (node (lf 756688309946753158) (lf 434212) (lf 140202833862875) (lf 3162451)) (node (lf 10268893331) (lf 69823350956091) (lf 62129454243881) (lf 125356540198966)) (node (lf 10773348923201055662084) (lf 6241755205) (lf 508967238281003056) (lf 10773348923201055662084)) (node (lf 7315234853) (lf 1761367) (lf 9408965512754617893054) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 11745419407) (lf 778331) (lf 3252619)) (node (lf 936845489248256136) (lf 9076653869361651925142) (lf 53332555735073) (lf 3187075)) (node (lf 17593863946260) (lf 140200551833775) (lf 62129722466349) (lf 2064508)) (node (lf 56628540203047) (lf 7449731087) (lf 2023651) (lf 56628540203047))) (node (node (lf 4764917767) (lf 62126769446929) (lf 12839492372788973043788) (lf 3244315)) (node (lf 10182981044251920580612) (lf 864792845495894168) (lf 486445941139210276) (lf 1245208)) (node (lf 10403094669) (lf 1459221259950268420) (lf 1135039063399170220) (lf 126458870415456)) (node (lf 1035927981531652230) (lf 53331750395921) (lf 16577781943) (lf 1035927981531652230))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 16980353229) (lf 3350935)) (node (lf 14295670933) (lf 12953493677) (lf 131407143297191) (lf 105565196386356)) (node (lf 35736342700049) (lf 117661570228358) (lf 140203907735727) (lf 35736342700049)) (node (lf 8560118005452542083208) (lf 745557) (lf 2089087) (lf 8560118005452542083208))) (node (node (lf 11611021453) (lf 12416622757) (lf 15101321431) (lf 3293533)) (node (lf 12282175639) (lf 69823216705591) (lf 7047258153) (lf 139650191573046)) (node (lf 125905692598437) (lf 14832771277) (lf 132507192107217) (lf 125905692598437)) (node (lf 1417381) (lf 122609976533143) (lf 141304358904033) (lf 1417381)))) (node (node (node (lf 13221568645) (lf 16040452239) (lf 14967070875) (lf 3326211)) (node (lf 188435) (lf 106115288719541) (lf 53332488618016) (lf 1179664)) (node (lf 119307280507017) (lf 35738356162593) (lf 13429788191944442740780) (lf 125358553464916)) (node (lf 10847144912193109417990) (lf 16040730831) (lf 1859763) (lf 10847144912193109417990))) (node (node (lf 13355786375) (lf 132503030849705) (lf 139103053766869) (lf 3326245)) (node (lf 117108257235091) (lf 1564859) (lf 8707908163813707907236) (lf 125354526933016)) (node (lf 1220749) (lf 125908377182341) (lf 62129856897103) (lf 126459138850916)) (node (lf 26940786663433) (lf 132506252353743) (lf 16980598971) (lf 26940786663433))) (node (node (lf 92918464454791) (lf 8855301943827497287824) (lf 53332690001999) (lf 3342663)) (node (lf 47830433718291) (lf 2072769) (lf 9076843046387410583718) (lf 126455917625396)) (node (lf 1351717) (lf 181425459019852) (lf 131407143362735) (lf 1351717)) (node (lf 483373) (lf 1522266157846528018) (lf 8523595838) (lf 483373))) (node (node (lf 9731956871) (lf 4161200166) (lf 140202699612375) (lf 3318163)) (node (lf 118209782161559) (lf 12953575611) (lf 132506789404841) (lf 123158187999296)) (node (lf 125906229502117) (lf 15906480325) (lf 141303419314353) (lf 125906229502117)) (node (lf 15906218125) (lf 1108004270018969750) (lf 141304224686273) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 4228243495) (lf 123709622493337) (lf 1157564759124213952)) (node (lf 13892706439) (lf 105015777091735) (lf 17114587351) (lf 3342701)) (node (lf 14429642887) (lf 12953575599) (lf 131957033566376) (lf 139650862661696)) (node (lf 1026919682631049348) (lf 1695823) (lf 9445818464106941382832) (lf 1026919682631049348))) (node (node (lf 13221798021) (lf 62126769446959) (lf 68725987057755) (lf 3178773)) (node (lf 1220629) (lf 101717107875993) (lf 1153045214564909264) (lf 131951059927056)) (node (lf 972878684850667656) (lf 17248559295) (lf 139104396091565) (lf 123159664394326)) (node (lf 127004935774343) (lf 16040845519) (lf 16443547861) (lf 127004935774343))) (node (node (lf 13356032135) (lf 97318390276241) (lf 15101305045) (lf 3195179)) (node (lf 12147957909) (lf 16845856923) (lf 61029808136231) (lf 100066832859176)) (node (lf 12819030159) (lf 56630687948871) (lf 13503521126143398363182) (lf 138553901154406)) (node (lf 468400752277372936) (lf 132505178579089) (lf 2072701) (lf 468400752277372936))) (node (node (lf 92919001391241) (lf 12550856883) (lf 12913153249393756520526) (lf 3342667)) (node (lf 47832446984199) (lf 1135012671697354924) (lf 7047274597) (lf 116560447045686)) (node (lf 55528088969221) (lf 1679437) (lf 1974385) (lf 55528088969221)) (node (lf 1417261) (lf 1098999269854716052) (lf 9445881521099733975230) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 123159866671256) (lf 3187075)) (node (lf 792713258540826760) (lf 135802505322663) (lf 53332690051153) (lf 3309935)) (node (lf 18143619768341) (lf 140200551866551) (lf 62129722662957) (lf 1867876)) (node (lf 30239321546759) (lf 6375989319) (lf 2007267) (lf 30239321546759))) (node (node (lf 2617319431) (lf 35737416572945) (lf 68725987057741) (lf 3227927)) (node (lf 46730922074117) (lf 864792845495992488) (lf 59380608049220) (lf 98966247473176)) (node (lf 1532059) (lf 1613893) (lf 130307497500845) (lf 138552827412566)) (node (lf 127005875298439) (lf 62128917192783) (lf 17114783959) (lf 127005875298439))) (node (node (lf 22541666164743) (lf 132503030833297) (lf 139103053717709) (lf 3178801)) (node (lf 117110136316053) (lf 1532085) (lf 495453140528185382) (lf 123156577386536)) (node (lf 122058542629014) (lf 127008023109831) (lf 132507192058063) (lf 139654889193596)) (node (lf 6789194545579406164104) (lf 1080987069898670224) (lf 8389492828) (lf 6789194545579406164104))) (node (node (lf 756688309946753156) (lf 434196) (lf 15101321435) (lf 3227987)) (node (lf 100615582834835) (lf 35738356211759) (lf 7047274537) (lf 126456051843126)) (node (lf 10773348927599370608644) (lf 7315497029) (lf 508967238012370992) (lf 10773348927599370608644)) (node (lf 11879686309) (lf 6376054855) (lf 141304359002353) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 14967087323) (lf 3260675)) (node (lf 936845489248239752) (lf 9076626847213796245654) (lf 53332622934096) (lf 3219847)) (node (lf 13745371906056) (lf 17114325175) (lf 68726792429645) (lf 2080894)) (node (lf 56628540137479) (lf 4058707078566841466894) (lf 2023603) (lf 56628540137479))) (node (node (lf 4765048839) (lf 91882494582086001678942224) (lf 123709890978005) (lf 3178789)) (node (lf 10182981059645083369476) (lf 864792845361676440) (lf 130307766132933) (lf 116558433779736)) (node (lf 1269909) (lf 125908377247941) (lf 1135037413527748780) (lf 131956428636256)) (node (lf 1384489) (lf 62128917192721) (lf 16577650871) (lf 1384489))) (node (node (lf 9739988966106397196292) (lf 132504104607889) (lf 1826911) (lf 3293509)) (node (lf 117110136283269) (lf 1581237) (lf 9076870068535266394310) (lf 1474612)) (node (lf 53328528744465) (lf 126457663250566) (lf 132507191861423) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 696339) (lf 69826438225983) (lf 8560118009301034123400))) (node (node (lf 13758505101) (lf 9002839869819446395028) (lf 140202833862863) (lf 3342685)) (node (lf 14429659287) (lf 69823216672815) (lf 7584161833) (lf 1572928)) (node (lf 99517145063557) (lf 15906513101) (lf 132507192074417) (lf 99517145063557)) (node (lf 15906218149) (lf 1108007568621101254) (lf 141304358904001) (lf 15906218149)))) (node (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 16846119067) (lf 3350935)) (node (lf 10134659219) (lf 101717107974313) (lf 141302345490649) (lf 116557896908816)) (node (lf 828746454143238280) (lf 4362584112) (lf 139104396091621) (lf 126458065109076)) (node (lf 100617059377319) (lf 14027448463) (lf 1126035163149254834) (lf 100617059377319))) (node (node (lf 11208351879) (lf 106114751783057) (lf 14832853205) (lf 3211559)) (node (lf 12147925139) (lf 1532059) (lf 9003056068993060733092) (lf 126454038577176)) (node (lf 120956615032972) (lf 125358554316997) (lf 69826572574799) (lf 131956697071716)) (node (lf 26940786647049) (lf 123709085573265) (lf 17114816731) (lf 26940786647049))) (node (node (lf 92919001325703) (lf 8855301943827363070096) (lf 69825498701911) (lf 3162443)) (node (lf 30238247673863) (lf 1482925) (lf 9076870068535266164902) (lf 131953475846196)) (node (lf 29140078370853) (lf 1695949) (lf 140203773255855) (lf 29140078370853)) (node (lf 163831125229612) (lf 1744981) (lf 69826371108926) (lf 163831125229612))) (node (node (lf 96216999387271) (lf 4161200150) (lf 14967070935) (lf 3178861)) (node (lf 12282159251) (lf 140200686117051) (lf 132506789388457) (lf 125357211287616)) (node (lf 125905692565637) (lf 13758931085) (lf 9445818464107210014928) (lf 125905692565637)) (node (lf 1433647) (lf 1108007568553853078) (lf 141304224555201) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4614885970531 0xa5214cc0b10229 0xc240f2475184c2 0xdfc03d42ff85fe) (w 0x1d4e058826e80f7 0x1d562d7848307ed 0x12f625e858f0985 0x130e17b818b04f9)) (q (w 0x18dc324816d03be 0x1834309860f0c2a 0x167426c4757800a 0x38c08a47598b2e) (w 0x1d7629d85da8eb7 0xf9c28f80250685 0x168c2dd85d307c6 0x1d8623783648ebf))) (q (q (w 0x168c1f3476388f2 0x168c2dc85d28ecb 0x1da62d783fa8ecf 0x3cc006476b81ee) (w 0xc1c0f2476d81da 0x33c1f342fd85fa 0x1dbe34b8660860f 0x128a341c68d0d05)) (q (w 0xc640f247718bf2 0x1c3420387088ee7 0x1c34202870a8eeb 0x1de618b82908eef) (w 0x1dee2d883170529 0x1df636482a70dc5 0x1df415282ad0d8d 0x1ab415186b28efb)))) (q (q (q (w 0xa52356c77d0d62 0x11d41fd477d8b6e 0xc1e2d583068eff 0x3a23c0c2f10bb9) (w 0x9140f2462d8c5a 0x1e1606786d68f07 0x199230dc61b0c65 0x77c1ae864b0cfa)) (q (w 0xe561ca85d88c67 0x19323c3c30b0659 0xa52326c1df0c3e 0x68c14847898b62) (w 0x1dae243876a8f17 0x1d92317c6930c5d 0x7bc0f2476588a6 0x1b0427886bc83df))) (q (q (w 0x1e3e17883228f1b 0x9a43c8c12d0149 0xa423cac0c10f27 0xc3c0f24797833e) (w 0x1e6e18182948f33 0x77a3cec47507f1 0x14ec2ef464b8c96 0x1e862c885d28f3f)) (q (w 0xa5a3d1c53b0991 0x3bc00647a58b6e 0xd3c38547a781f2 0x1eae178827c8f53) (w 0x3143d6c0b90019 0x1ec611a83248f5f 0x122a3d9c0c50251 0x52c1d0841d883a))))) (q (q (q (q (w 0x170c2cf47b582a6 0xd743b786888f6f 0x178a3ddc5470f73 0x1a4c30947bd8b72) (w 0x1f0600286490f7f 0x1f0e16882e103c9 0xd7400287bf0cc5 0x4c422084208f7f)) (q (w 0xb4c17281e48f8b 0x187630f861c8f8f 0x79230fc2650149 0x1d4413b830d03ea) (w 0x99c2cf47c984c2 0x1f360b281c28f97 0x99c0f247cf89e6 0x1bb428586f08fa3))) (q (q (w 0xe6429483648fa7 0x15fa3eac5870b02 0x14dc0f9c58703e6 0x17040f2457f8afe) (w 0x1f6628985ca8faf 0xbf23edc5690b95 0x1f7e19687dd85b2 0x12723f0c3b70935)) (q (w 0x14242e447e3875a 0x185430980048fcb 0x161c1bb85368c27 0x4bc0a746158b02) (w 0x1c3c28587128fcf 0x1fae02a81188fd3 0x160a3f6c64d0d21 0x36408a47ef8a12)))) (q (q (q (w 0x1fce1b785c88fe3 0x1fd60d587d10529 0x9c23fbc1a103c9 0x1f040ef47f98162) (w 0x192632481de8f83 0x1fee36581a50dc9 0x792331c66306b9 0xb3c0f242c98592)) (q (w 0x4c421047fd85be 0x20062df84810fff 0x1aa3e7c2310f9d 0xedc34e406b8036) (w 0x201629684ba9007 0x1836307860d0009 0xfc2307c12d029d 0x12042f6480781b2))) (q (q (w 0x115c24c48098b7e 0x203609883649017 0x12fa407c5b90bc9 0xc5c2f64811867a) (w 0x2056056811a9027 0x24a40bc0750125 0x3043c84819849e 0x207618885ec9037)) (q (w 0x1b2637181a50d91 0x23c04a80770795 0x20860308090903f 0xf9a411c0d9023d) (w 0xb142cf482588a6 0x1dbc33c42c5858e 0x1c441042c786ba 0x1dbe15f82e68cf3)))))) (q (q (q (q (q (w 0x22a40ec5c11039 0x8bc1924821842a 0xb2616a82c8904f 0x54c0a783a51019) (w 0xddc2c047638ec6 0x2240a848298b0e 0x20b604080949057 0x792417c53b0bb1)) (q (w 0x7c412d48318ab6 0xfda419c32d0422 0x11cc2f3483588e2 0x1a7241bc5b7060a) (w 0xb640f2483980aa 0x11c14b483b8596 0xe8c2b1483d808a 0x150c2a28632907f))) (q (q (w 0x210e25584d89083 0x211619683011075 0x2114423c2411075 0x212e1de84a69093) (w 0x129a426c475094d 0x128a427c3bd08e2 0x172a428c46b0876 0x6409148538a16)) (q (w 0x8341964855824e 0x2166040821e90af 0x176242dc1ab0525 0x108c2e6485d8a72) (w 0x16c4182829290bf 0x218e20083fa90c3 0x1c4241bc5f9106d 0x83c0f7486589de)))) (q (q (q (w 0x219e01e84dc83df 0x1772434c0cf07d1 0x16642f2486b88ae 0x21a2436c5ad09c2) (w 0xddc25448698b56 0x187630e800490df 0xa4a438c2410591 0xa5a42bc30110ae)) (q (w 0xc041644873835e 0x54a43ac32d0593 0xc543cc48778102 0x16a40c082768f33) (w 0x21ee10b829290f3 0x9843a88213052d 0x21fe2da875090fb 0x1da2440c1f504ed))) (q (q (w 0x14ec2b6476988e6 0x2216160859e9107 0xc4c148821502a5 0x1f2643e87c8910f) (w 0x222618285b10ea1 0x1a72445c7d70bc9 0xcb2119c7130466 0x11141f3488d85fa)) (q (w 0x224610887d6911f 0x792449c4570945 0x135a44ac2db059a 0xc0c14848978956) (w 0x179c2aa87d69133 0x13dc389489b8bd6 0x98407a877a913b 0x20743b9889a913f))))) (q (q (q (q (w 0x21d2450c5ad0a9a 0x1664260487190e2 0x179a451c5d310eb 0x22963eb81e50622) (w 0x17a62f485930bd5 0x208203dc02100f5 0xa7444445eb807e 0x2226150889e9043)) (q (w 0x2012434c40310d1 0x169c40848058b42 0x227e2d088a29023 0xe523fac5b50fe9) (w 0x1864002439588ca 0x184630880048c33 0x77a002c6170009 0x191c0ef46178c8a))) (q (q (w 0x191632f835c83bf 0xd72323c66106b9 0x199c1ae465f8cca 0x198633783dc86bb) (w 0x19421eec66d07b9 0x1a5430b46518d2a 0x191634a86448c2f 0x18421eec69507b9)) (q (w 0x1a5c0ef46118d2e 0x191e34b864683bf 0x18e2314c6930c51 0x1a4c32046398d26) (w 0x198634986608c83 0x188a002c68d0009 0x19f431546238cfa 0x195e33e86568c57)))) (q (q (q (w 0x19aa32dc67d0cb5 0x19f433a46658cfa 0x19ae33e867a8ccf 0x197a30cc67d0c31) (w 0x195431e465f8cfa 0x189632a86248c7b 0x1d7a32ac7f50521 0x594138466d86c2)) (q (w 0x19d60b2826c8cdf 0x61233dc4f50e1d 0x61613b88810036 0x69433ec5b509b9) (w 0x11b423b83648d1b 0x1a560fd85328d27 0x18ca34bc7990f11 0x12c425981eb06de))) (q (q (w 0x1fd611a83228ebf 0x1c3a451c17704ed 0x13c43a548a789e2 0x13c43a248a98e82) (w 0x1a542e948ab89ce 0x17a40f888908d2b 0x121c185832d0bce 0xc0419648918b5e)) (q (w 0xf5c1ea87be915b 0x22c61d9849c915f 0x15b2459c5b90bcd 0x79245ac5090a72) (w 0x184a125c24b047e 0x116c2ee48b781b6 0xebc1d9835c9173 0x22f605f800c9177))))))) (q (q (q (q (q (q (w 0xd9245fc50d0ad5 0x64426548c18106 0x1431880ea9187 0x231e1188324918b) (w 0x1f162dd847f0f89 0x994464c1010149 0x1472465c0bf025a 0xd72466c65f0d0a)) (q (w 0x127424d842b08c2 0x36c13f48cf9176 0xa74084879a91a3 0x12623cdc5b704c2) (w 0x22ca469c42508b6 0x235e2d788d5890e 0x22c246cc5af1165 0xc2c46c48b18856))) (q (q (w 0x10d246dc5f3090e 0x133246ec6450ce2 0x3541f348df8322 0x238e0c7828091c3) (w 0x23a472c5f31165 0x37c45b48e780ea 0x12ba474c281116f 0x10b42e748eb8a16)) (q (w 0x23be0ac832491db 0x17b2478c48507f1 0x8142ed48f38b5e 0x191c33448f58406) (w 0x46401981c491ef 0x185c32748f9809e 0x23ee17187148c9f 0x196247bc8f70775)))) (q (q (q (w 0x2da199c3330c3a 0x216232cc60d0c4e 0x17bc3de48598626 0x23fe18b88b291fb) (w 0x6f608c81bd0501 0x236200bc0170235 0x40c00649018bde 0xb5c37b49038216)) (q (w 0xa0a483c159120b 0xeea101c2030402 0x145c2e442838cca 0x242e2e688fa9213) (w 0x132a01ac0350999 0x46a486c2050402 0x1322057c053015e 0x5a487c38f0726))) (q (q (w 0xcc01a401780a6 0x2446243874e806b 0xa6a489c54d0b0d 0xbb42ee49158212) (w 0x17bc2f98702922f 0x1c1c2fe874c9233 0x17dc3a749199232 0x246648c874b0e0a)) (q (w 0x1c4a48dc54d0bd1 0x121c38b491d8bde 0x16bc2f788d4923f 0x2486175864891ab) (w 0x118424d838d0bb1 0x146628c85ca9247 0x18cc492c2ed0641 0x24140ac89279246))))) (q (q (q (q (w 0x146447a8427085e 0x1c5c41086e49253 0x26432c80df0dee 0x241c08c811b01b2) (w 0x6fc216892904d6 0xf74313482182ce 0x46408d8099016e 0x6fc0b3882102b2)) (q (w 0x2de216842704d6 0x320dfc0990cb1 0x2744624821804e 0x12ca04ec15911f2) (w 0x5e0ac809d002e 0x454029809b0cb1 0x10b413580170232 0x12ca00bc15911f2))) (q (q (w 0xc8204ec0db0666 0x27402981c504f6 0x56447c8017037a 0x23ec05b842d085e) (w 0x5e38789051216 0x3204ec1ab0535 0x540e240b78186 0x9ee0f585ce837b)) (q (w 0x179c2f6854d0c15 0x59c02981c88667 0x241400b832491f3 0x23ee0ac86f6802f) (w 0x5a482c0d507d5 0xba42ee4017920e 0xd1422b83f8920f 0x11842ee490b81b2)))) (q (q (q (w 0x24ae2a987bc9253 0x24b604183c10125 0xf042a7834f0755 0x32497c4850106) (w 0xdac2e44931820e 0x197c342851a9267 0x1a463488546926b 0x5a49bc42d0931)) (q (w 0x8a432540178cf6 0xbcc19149398446 0x15440d584d89277 0x24fe2448364927b) (w 0x179a4a0c5990bd9 0x16e42f782e10f32 0x251648b86329287 0x226a186c30d03c9))) (q (q (w 0x222a4a3c5f705fe 0x17dc126824105fe 0x230c1c884cc9117 0x24a461c19109d2) (w 0xdec1a1494980e2 0x30c4a5c3e707d2 0x86c45240098012 0x253617088d90f7a)) (q (w 0x253e2f1859909ad 0x197a4a8c3191135 0x198a4a9c46108b6 0x11a24aac46108b6) (w 0x14e42ef44698822 0x11fc242836492af 0x256e27488de92b3 0x15c24aec1090ef5)))))) (q (q (q (q (q (w 0xe8c2f6495f8a16 0x258e1cc83ca92c3 0x7924b2c3b50939 0x9da4b3c24d0482) (w 0xd141ff49698b36 0x90c049496b81b2 0x25be178827e92db 0x1ef44b8c21b0ac1)) (q (w 0x154c2bf497391b2 0x149422787668aff 0x90c040809292eb 0x155418c85e492ef) (w 0x216e189885a92f3 0xd924bdc07d011d 0xa7c376497d870e 0x80c19146d18da2))) (q (q (w 0x243648683228407 0x25fe124823d03c9 0x1a12487c90f0935 0xcd628d83350cae) (w 0x195e177819504f9 0x186445b81970501 0x13224c0c64b0c92 0x243c1c4c38d0712)) (q (w 0x260e1158324921f 0x110c4c2c43706c9 0xe841fa8354930f 0x19fc28d43f5808a) (w 0x39c0cd467f8c2e 0x262e17883209313 0x22a4c6c0d90521 0x11bc0a7814d0432)))) (q (q (q (w 0x16c4407408b86c6 0x264628f85d2931f 0xb3444a89671159 0x264e096800c915b) (w 0x222a439c5b510e5 0xd5a445c5ad0a9a 0x3dc3bf4995807a 0xec433477f880a)) (q (w 0x265e0d4829090cf 0x22b24ccc5f3101d 0x2040a548ad8bfa 0x267602d800c9337) (w 0x267e1fd83a106ad 0x4a24d0c0610019 0x21b24d1c1230072 0x13ac44143f587ea))) (q (q (w 0x148c0be84ba90db 0x269e21685cc934b 0x47a4d4c4ab0975 0x21ea4d5c0c500c2) (w 0x414006487b8436 0x6ca4d7c0ff135b 0x92c3ef49b18086 0x14fc2ec49b38596)) (q (w 0xe561ca8396936b 0x21e21cbc40107cd 0x42c1fe49b781a2 0x22f606888bc9373) (w 0xc920a1c143027d 0x941f3427b84f6 0x56408a49bb87c6 0x1f6e3ed85da937b))))) (q (q (q (q (w 0x54a4dfc5550bd1 0x270e2f489c1843a 0x1292183c407060d 0x15342f149c58792) (w 0x100c3b549c78b5a 0x27261d684a08ed7 0x17a24e5c3bd06c9 0x54a4e6c55308ee)) (q (w 0x16cc1fe49cf873e 0x274e23d85e893a3 0x27562a984890bd1 0x223a4ebc63902d9) (w 0x16e44bc49d98b46 0xfec1d083fc92f3 0x27760ac849893b7 0xfa24efc067023d))) (q (q (w 0xc8a1bdc3e706f6 0x1141fd49e1845e 0xd441fc49e387ee 0xffa4f3c10713cb) (w 0x25c42f349e9820e 0x117c3c049718bc6 0x27b6064812093d7 0xffa4f7c1570fc1)) (q (w 0x32441249f186a2 0x27b2412c4030b46 0x16844c849f381e6 0x27d612985889323) (w 0x46a4fbc021027d 0x83c2c2405580aa 0x279607d89e493f3 0xf9a0fec1fd0a69)))) (q (q (q (w 0xbc418f49fb888e 0x11b42df842093fb 0x28064f1800c93ff 0x14d2501c44b0941) (w 0x8c42b74a0583f6 0xf1c03b8096940f 0x16bc2f789789413 0x25362f7894c92f3)) (q (w 0x140a505c5570b01 0x154c2c34a0d836e 0x284607b8120941f 0xf9a509c35707ed) (w 0xfea50ac0cf0806 0xc5c14d4a1788fe 0x286e0ad83249433 0x22b250ec5b70535))) (q (q (w 0x17bc2e94a1f854a 0x28862d085b90a3e 0xa42409c5b11025 0x17c43b34a23860a) (w 0x69414b4a25888a 0x33c2d58276944f 0x7401281249453 0x28b62db83fa9457)) (q (w 0x28be13085a904ed 0x16a40bc80bb04ed 0x24ae23b892a9463 0x2920cec6410339) (w 0x16c450c41338266 0xd7c1de857e9433 0x90c3fe457f8bea 0x28d62d983fa9467)))))))) (q (q (q (q (q (q (q (w 0x28de2258077027d 0x1e0a108c2110ac5 0x8f42c047838472 0xa4a51cc7c70aa2) (w 0x16b426b4a3b8b6a 0x136c2d98354947b 0x16d43e54a3f89b2 0x290601381828f97)) (q (w 0x2242521c4ab0d19 0x30c30f48918bf2 0x187e3cc898e8187 0x7924c7c0e304fd) (w 0x174c0fd8a45857a 0x29262048122948f 0x292e07e840507f1 0x290a526c52f0981))) (q (q (w 0x238c0b64a4389f6 0x192430c863901ce 0x7b42e74a4f8c96 0x8741d4856094a3) (w 0x2946528826c8753 0x177242bc59b10ad 0x217c1f54a5388be 0x16ac06b88a294ab)) (q (w 0x216e2da885a94af 0x67c52cc3130521 0x210e0d5884294b7 0x29762a685ad101d) (w 0xd0250dc2351435 0x117c2ec4a5f86fa 0x136c1cc8a3e94c3 0x13641d18354947f)))) (q (q (q (w 0x299608783f094c7 0x22ea531ca630d19 0x2252533c0590c4a 0x8ec4164a698aaa) (w 0x12a2536c06714d7 0xda421a4a6f8736 0x277622f89dc94e3 0x126a421c5b51085)) (q (w 0x3dc0914a73875a 0x14941e1858894eb 0x168c200888e94ef 0x29e61528848911f) (w 0x29720fec38303f9 0x16ac50a43838bde 0x24162d58904942b 0xd252ec4e70995))) (q (q (w 0x16dc4dc4a7b89ce 0x28c61558a309373 0x1e8a336c43d0cd9 0x16ac00444e589ca) (w 0x1e8e21889088013 0x250a438c29d10e1 0x16bc4b949438b62 0x23ae27888ea92e7)) (q (w 0x28e2199c5ad0665 0x1c0374a3989fa 0x78412f406d80da 0xd7c1e7406f84ba) (w 0x165426f425d87a2 0x994518425f89b6 0xf462188932879f 0xd7226dc5af1299))))) (q (q (q (q (w 0x1b2a26fc4250856 0x20e435a494d90ca 0x29f60b582709463 0x64e0c9804f0389) (w 0x271253fc5f10f79 0x64414049c58bea 0x2a0e20584a29503 0x132a47fc5b111fd)) (q (w 0x38c08b4a85840a 0x10e42248364950f 0x2a2e1a387be9513 0xa0205bc0d7016d) (w 0x8242a54a8d81ca 0x2a460718280951f 0x1c4a549c4070251 0x156c2f64a95914e))) (q (q (w 0x16b441884e0952f 0x2a661db87129063 0xffa537ca6f0945 0x129254dc5af08e6) (w 0x125a54ec3c30896 0x15ba20ac413082a 0x260a54fc2010412 0xc644154aa182aa)) (q (w 0x8640fc8a449057 0x8660a7814d027e 0x9fc13e803301d1 0x10c02383f881d3) (w 0x11d40808a348087 0x2a8e23185d8948b 0xd9232ec65d0699 0x23fa552c3c5077e)))) (q (q (q (w 0x163c1f54aa78be2 0x126c1b484989553 0x1864321819a9557 0x1bb427386ee955b) (w 0x18643218198955f 0x23dc11586329563 0x2ace3ac82968457 0x12ac0d284fb09b1)) (q (w 0x18863068620956b 0x186431d4ab780b2 0x19040cc4ab982da 0x11041b24abb8c92) (w 0xbac49c444188aa 0x9f255ec321064a 0x266255fc19505ee 0x166c3d04a6994d2))) (q (q (w 0x2b0620284a88f43 0x28b2561c2a110f9 0x19c42194ac581fa 0xd5c1fc4ac78c8a) (w 0x5455c4ac9946a 0x9b255cc26d04de 0x11643314acb82d2 0x8142a34acd88ba)) (q (w 0x1a5c0cf87d0959f 0xa8443c47d18522 0x1e642f64ad18196 0x289e2da8a2695a7) (w 0xfaa52bc29f14ad 0x2ad256ac5ab01ae 0xf41aa4ad78b6a 0x2b6e064812295b3)))))) (q (q (q (q (q (w 0x27a256ec4f909b1 0xd5427049e986a6 0x2b8607e829695bf 0x71a571c19104f9) (w 0x144c3194ae58322 0xa4c4d882948a27 0x2a4e0668a929363 0x1972573c5ad0bc9)) (q (w 0xd14403465d8c3a 0x16d427088078536 0x12ec52084b895d3 0x2bae053826e9483) (w 0x25ba4ccc5ad1331 0x111c2524aed81c6 0x11142d189ba95df 0x277e06489de95e3))) (q (q (w 0xa4a579cacb1575 0x3dc08f4af584c2 0x2be6084829095ef 0x1eaa57dc5910525) (w 0x18443164afd8322 0x188631080568c5b 0xc8a57fc3490999 0x10a42e44b0182b2)) (q (w 0x2c1607e82909607 0x26561fe89950241 0x15224c6c2e91319 0xbc43ae47ed8fda) (w 0x2c262138840960f 0x2be2585c15d04e5 0x14343194af98606 0x3dc51a4b0d8a1e)))) (q (q (q (w 0x2c460208356961f 0x2b4589c0a91301 0x8e0118182962b 0x17623dfc0a90f7d) (w 0x128258bc4610a86 0x186258cc4750802 0x111c58c4b1b94f6 0x9a407f881a9633)) (q (w 0x59c19884b29037 0x12ce17685da8663 0x63e324818f0c25 0xc7a58ec3710939) (w 0x109c45d4b1f8462 0x1872590c4990936 0x147206ec0dd01c2 0xa7c3a84b2386d6))) (q (q (w 0x2c9e0228354964b 0x2112594c1590641 0xbc1404b2b8546 0x1d92597c0e3165b) (w 0x77c31f4b31881a 0x17241b4856a9667 0x42443143698a22 0x2cce599819a966b)) (q (w 0x192a59ac5b71669 0xf9259bc2f305da 0xf242c24b39888e 0x2cf622c86329677) (w 0xd724b2c42f12c9 0x10240934b3f88b2 0x2bfe0cb8afe9683 0x2d0e103820b0995))))) (q (q (q (q (w 0xc7c13e81b904d9 0x3a40028630968b 0x18c60ad89e0800b 0x2786174818904f9) (w 0x15ba5a3c0b30c25 0x1fd25a4c3930716 0x11ec55347f582aa 0xfc10a81b2954f)) (q (w 0x11ec50c831702a6 0x2d2e1c885d8807f 0xd925a6c47906c9 0x2d3e237847900ee) (w 0x2d4618b85f50bd1 0x17325a9c3170705 0x112c1b24b558852 0x11345414b578876))) (q (q (w 0x2d6e492893896b3 0xc825aec1810019 0xbc42ed4b5f966e 0x16d42d8874896c3) (w 0xb6444d4b63852e 0x1b5616e86d496cb 0x203a43fc2a110fd 0x203e2d6855b0632)) (q (w 0x2d9e3728aa70e2d 0x97a5b4c2d70dad 0x2224375495792ae 0x288e1528a2296d7) (w 0x6361a3818d0c65 0x19520cec19d0c91 0x6bc26e4b6d8606 0x164c483829496df)))) (q (q (q (w 0x6f600781bc96e3 0x2dce00780150391 0xc325bac15f04e5 0x195632a830d8626) (w 0x9b22efc5410bbd 0xbd42ee4b7782be 0x5940af875696f3 0x2dee03e80488eaf)) (q (w 0x13e42a684ab1479 0x2dfe1e1836496fb 0x16c414d4b81877a 0x2e1615281229707) (w 0x14725c3c2dd0df9 0x1134386451d86e2 0x2cc0b182709713 0x147c585889e9717))) (q (q (w 0x2c2e2dd8364913f 0x23925c6c60114f1 0x1c1a472c5b1060a 0x12c0e34b8f85ba) (w 0xb7437b4b918312 0x2e562a68ae69727 0x16b4255854d15b9 0x16c418285e695bb)) (q (w 0x133e0c884ce972f 0x12e25b5cb6b0d75 0x17ec3784b998b32 0xb8c36b4b9b8dd6) (w 0x29fa5cfc715173b 0x12e25d0c5ad0ab6 0x39413f4ba389f2 0x2e9e1188570974b))))))) (q (q (q (q (q (q (w 0xd325d1c4ab1745 0x2dac39d434d8cb6 0x4141484b6b8db2 0x54c10a883a9753) (w 0x192a5d5c3030522 0xb40e34bad85de 0x1abe17186ae975f 0x2caa5d8c2e30db1)) (q (w 0x8e441d4b2b84a6 0x2ed615686ca9767 0x1f4607a83170fa1 0x17cc3c382cd0f05) (w 0x1e0c19642ad855a 0xc644df42cd85fe 0xa25dbc7c30f07 0x7a418f4bb980e2))) (q (q (w 0x325ddc26d1572 0x2c436c4bbd81fe 0xea40a94bbf8d76 0x270e18c89c29783) (w 0x174c34a83770949 0x16b418c8a969787 0x17b418c87c6952f 0x1f1a5e2c5b90b2a)) (q (w 0x1f1a5e3c5b9152e 0xb641664bc9862a 0x23a165c5f90596 0x4fc0a087c70476) (w 0x20404742cd80e2 0x2f360d283a89797 0x1e2a026c04d0231 0x4bc0f2478b81f2)))) (q (q (q (w 0x54c5e685ec979f 0x3d418b85ef0ef2 0xa9c2dc85b111fe 0x2f4631b816c979b) (w 0x1f8249fc481127d 0x4b410c4bd382b6 0x2f56134800c8433 0x16024e1c9c30f8d)) (q (w 0x2f5e27e854d0492 0x289a5ecc0810121 0x89c1914a2784c2 0x7fc3e34bdb85de) (w 0x2e94103819a97bb 0x3b410c4bdf951a 0x2f862da8ac28433 0xd360cd834d0c85))) (q (q (w 0x176a321c1e90649 0x20fc55a4be38a82 0x1f1a55ac5b51486 0x15d412f4be58342) (w 0x2fa6053811e97cf 0xc7a5f5c1ed04d9 0x1f6459b85db0ad2 0x2cdc2ed4bed8b96)) (q (w 0x176c567831e97df 0x2fc61de84a4959f 0x18044244bf38bf6 0xc343f381e497eb) (w 0x2fde47a831e8fcf 0x1f1a5fcc5410ad9 0x2fee2ce829b0626 0x136441f83131381))))) (q (q (q (q (w 0x16845cc468d8d1a 0x20fe4c884ff0a3e 0x77e0ef865305f1 0x1bdc17cc2dd0e29) (w 0x270602f800c8ca7 0x2e660cc86410cc5 0x48a5d9cbb31089 0xea40a84bfd81ea)) (q (w 0x5d60ba880497ff 0x2fca600c55109b1 0x11ec5e14c0388f2 0x2642602c5b90be2) (w 0x8343e14c078bf6 0x174a604c1d503b2 0x3022437c69510de 0x9452f4c0982f2))) (q (q (w 0x144a52fc4bf0976 0x7d444645138a22 0x1e0038186911b 0x61e2b8838d0ad9) (w 0x2292605c55f0bd9 0x16b453f495192a2 0xbcc5fb4c0d8ab2 0x2fe61138bf897ef)) (q (w 0x17b2607c55906a9 0xeea1d4c1530752 0x20f400643bb82b6 0x304601784cc907b) (w 0xa020dac20d0369 0x1e5c41d4c138312 0x1ec260ac2a30606 0xc4c14d47b182aa)))) (q (q (q (w 0x30661e184a8982f 0x2fa25d9c2a31765 0x4c409f4be98096 0x2a2e1a48a8a9837) (w 0x15ba3e0c1970f81 0x186459b4c1d876e 0x2eb61758bac983f 0x792028c05101b9)) (q (w 0xa6c2ce82671802 0xb32610c5b5061a 0x308e033876d018a 0x1d5a612c3490991) (w 0x1041aa475782c6 0x30a616d82fe984f 0x16e42f283a71165 0x1fae0ab87ea9857))) (q (q (w 0xa4202ac15700a9 0x149c17f4c2d842e 0x30c610e87b4985f 0x15341c18c2f0b01) (w 0x22743654c2f9116 0xbfc2ad89989867 0x13724ccc89505b6 0xa143ac81e51862)) (q (w 0x13ac39e428584ce 0x154444a4c318e7e 0x7d45204c358b02 0x30de28f84ab0976) (w 0x1f1a293c52717ad 0x90c4164bd78356 0x308408283549873 0x1f1c0d58c0304be)))))) (q (q (q (q (q (w 0x2ace2da8ab29877 0x1f1c17285550c3d 0x13a627484b0987b 0x160a02bc15b00ad) (w 0xc443b94c3f841a 0xb942a88c3a8623 0xc340a947738f8e 0x310607a81209877)) (q (w 0x2724d4c4f91351 0x156c30f4c43861a 0xc342ce8284988b 0x3d409342858caa) (w 0x312649f88fe988f 0x312e29584550ba5 0x31362e985991481 0x23323abc75704d9))) (q (q (w 0x13c08c4c4f86d6 0x314e40787c698a3 0x31562e983770d29 0x201260bc1ab182d) (w 0x7d4260480583ea 0x315e2eb856e83eb 0xc5c07a8bc11025 0x316603b83849783)) (q (w 0x1f1a142c2851885 0x2762da830d013a 0x2b7a60bc5b5182d 0x8760448085043a) (w 0x2b1252bc26114ad 0x9845684adf8806 0x2bc62008af095a3 0x289a3c5c2a70f15)))) (q (q (q (w 0x17c44954a27853e 0x20ae244882a9257 0x24f253bc5fb14ed 0x1684625493d8b6a) (w 0x136e24384da9887 0x2b4a572c4ef15c9 0x16cc1ff4ad38b62 0x1f4615387d09897)) (q (w 0x30f2617c5f7185d 0x11d45874c3d8bde 0x87610a821c961f 0x2dc20cac1951509) (w 0xc2c5b24a858b36 0x2dc60018bde96cb 0x2fea5efc38b1369 0x10145874bfb8b2a))) (q (q (w 0x86605c8218961f 0x291a5b2c5f716c9 0x2672459c8b31742 0xe6426b4c5b80c2) (w 0x317e627856e98bb 0x31864958a891441 0x1a360d285b50d19 0x318e2c9859b0535)) (q (w 0x1f9a4e1c5ef1385 0x1f0a43bc30d10ee 0x70a407c5ef101e 0x4c40a74c6589da) (w 0x122418c8c0a98cf 0x31a61df84a49817 0x1b2a635c55d06a9 0x13bc39a4c6d8cf6))))) (q (q (q (q (w 0x13bc3694c6f8d9e 0x13dc39b4c7189d6 0x17bc38b4c738d9e 0xe0c293879898eb) (w 0x139c3a445278bde 0x139c3884c778e86 0x17ec28f8a3898f3 0x8843f185889473)) (q (w 0x24ac1b247e3864a 0x1afa224c4390892 0x1c3a63dc6bd09ce 0x22ac6184c7998f2) (w 0x2ad610d8ab49157 0x2ae2618c4eb0e21 0x30c43894c7d83ba 0x31fe27587129863))) (q (q (w 0x197a640cb370645 0x13e461b4c838826 0x32161df84a0986f 0x321e21e844f06c9) (w 0x2d4e3908b530e49 0x117c48b89391901 0x2d4e1e98b530c32 0x1f1a640c1fb0ecd)) (q (w 0x322e32a8c8983c2 0x441394c8d81b2 0x32461e98708991f 0x79247dc2dd11f5) (w 0x88c49d4c938356 0x325642d87c69277 0x24264bc26f0dad 0x32660988141154a)))) (q (q (q (w 0x58c30c4c9b827e 0x327e0418152993b 0x102c2544ca188f2 0x54c1cd80949947) (w 0x7a42b84ca58106 0x83c0f24ca783da 0x6942da8a629953 0x32ae1168b3694c7)) (q (w 0xebc19283211906 0x117c4ee849b1556 0x18c1664c8382b2 0x12ac0bd8810859b) (w 0x97c3ac8806995b 0x17742ec82e90a72 0x291a403c5b508be 0x2ad456b4caf8b32))) (q (q (w 0x32c6018865c956b 0x17c43e38c811889 0x1c464c4c45888a 0xc8465583249933) (w 0x17c423d88b29957 0x32aa459c5b90b5a 0x167451d4cb38c32 0xd1429c82e909c2)) (q (w 0x16d41f885d90bba 0x32de060800c996b 0x542139c64304e5 0xe741cd821f179e) (w 0xa0401b83f08c87 0x26243d54bcf81ce 0x2a941e6498992de 0x138265cc3730732))))))))) (q (q (q (q (q (q (q (q (w 0x2b6412f4cbb8aba 0x2fcc2bd857503a6 0x29da2bac4fd094a 0x13642a7836512fe) (w 0x164c2cc85bd0b76 0xe74270457b89fa 0xdcc65c87f706ca 0x16ec1f584a505ca)) (q (w 0x164c53bc5990b7a 0x29c22284570b46 0x111422b85a31786 0x1c1aa4cb9895a) (w 0x12945f38bf30aea 0x174c0fd800789fa 0xfb465c8be50af6 0x12b422284570b46))) (q (q (w 0x168c53b8c548aeb 0x1b942da8445094a 0x298c022868c94ef 0x1a3627d84ab1486) (w 0x28e4531c7730dd9 0x1a343724be789fa 0x15d45f3868d94ee 0x175405383ed088a)) (q (w 0x2cc22bac457192e 0x29c2ba8a7787da 0x21745744575992e 0x217648385990b36) (w 0x174c574c37d07d5 0x11e4237836510ba 0xfb434686e50ff6 0x11140db85a30baa)))) (q (q (q (w 0x1a346cc97014e 0x14941728c030ec2 0x168c222857b0ba6 0x1a345f28a3907da) (w 0x15d464b80a714ee 0x19d464a86c6800f 0x15d464a86ec8aeb 0x11142d18bc30b36)) (q (w 0x166c64a86e48af7 0x1bdc5d387128d1b 0x12941d686cb0ec3 0x30cc34685d30a12) (w 0x21762d1844508ae 0x298c33a87730d8d 0x129458585d30af2 0x11142d18a9d1806))) (q (q (w 0x21742bcc5a3186e 0x1dce15b83ed08ae 0x19540d580d91969 0x217617286c70f8e) (w 0x15d40a1809d0dd9 0x166c58583eb06fe 0x11e422282e50b46 0x174c5748694813b)) (q (w 0x29c22285a3013a 0xeb43b0409d8af6 0x30cc222885d094a 0x168c34685d30a12) (w 0xcdc1b24575888a 0x11e423783eb0af7 0x29c2ba84450b46 0xdfc0a1409d813a))))) (q (q (q (q (w 0x168c5858a8507d6 0x15d433a86ec8aeb 0x21741b285250ba6 0x11142d1847908de) (w 0x325c05383ed0af2 0x1dcc04e85a3186e 0x1c3868c97056e 0x1e840a18c16800f)) (q (w 0x1f1c651837706f2 0x2d6423c846f06ca 0x1b9c38d844d07da 0x325c05383d3000e) (w 0x2762468a76800f 0x2721bcc1a5100d 0x1c64b809d814e 0x15e66468cb48aeb))) (q (q (w 0xde2346c45f17ae 0xadc346469589fa 0x1be464187210d2a 0xf4c00385750dce) (w 0x3840878cb2800f 0x322bac0a9015a 0x21dc08280ff059a 0xb3634e87c703c2)) (q (w 0x115c22680a702aa 0x15d402686188d1b 0x2b405382cd1956 0x1c4c22b844d0152) (w 0xb32346c6f70d1a 0x11340aa89d9093e 0xc41f842cd814e 0x2b42ba86190232)))) (q (q (q (w 0xb343898cab0152 0x1824372868d0dee 0xb3664b80070baa 0x1d640828c6b09b9) (w 0x6ac42d88870b3a 0xcf400645758b6a 0x221c134810507d6 0x1a362d187c710b6)) (q (w 0x1a3428385750f8d 0x15d424f87648aeb 0x182422680a707da 0x1b9415b8c970baa) (w 0xb3664882cd000e 0x1c16685fb0e19 0x17641c88cb0859b 0x2a4056811107e2))) (q (q (w 0x1a54372411188be 0x127e2ea848d0c12 0x38432a81e716a5 0x564088811901b2) (w 0x27437386f90d9a 0x18242b3849f056e 0xf4c00382cd091a 0x2a405685d5098a)) (q (w 0x712003c2dd192e 0x1c36b411182ca 0xb360708c50800f 0x127e071896f0ded) (w 0x15d622985bb0ffd 0x293a003c49f000d 0x1a24fc16502be 0x2d6c192400785ba)))))) (q (q (q (q (q (w 0x1a3622988b28cab 0x1b9234ac0070e2d 0x1a563868695188a 0x114c2d188b30e2d) (w 0x1b3c11d821e8d9b 0x1f1c24f855b0102 0xba40aa86a304da 0x6244c782ef05d6)) (q (w 0x2ab224fc0e30502 0x4645978619157a 0x263c14082ef093e 0x38c366873b0dfa) (w 0x2a405684c50d2a 0x127e16e8c97000e 0x1c9438d85f118a5 0x1e00383d3093e))) (q (q (w 0xa041778b2f1559 0xc6410f449f8232 0x156c0d0823b0102 0x27400346958f8e) (w 0x314a003cc91192e 0x14e4409409d8bde 0x1e00386d68d9b 0x1d86010801d0121)) (q (w 0x39c11882271559 0x1d964b789fd0f56 0x26223b9c37307d5 0x1dca403c6490c82) (w 0x1c35a47738b46 0x183431380b490bb 0x22cc00a826c9167 0x28e61ed88b29313)))) (q (q (q (w 0x2e9a346c5a30d19 0x174c2548509075a 0x298e064885c949f 0x122a53bc01d1881) (w 0x54c2708131074e 0xc3410e87b50296 0x16d45fd82e50f8e 0xf4c3ba89d8950b)) (q (w 0x298e3868a6310ba 0x2af605e80cd0019 0x2762574c07d0121 0x1d92585c4070192) (w 0x394137826d002a 0x12dc1f540e592de 0x1d9607388e2896f 0x12a4537866d16fd))) (q (q (w 0x19b62fd8407088a 0x1a42471c6750e65 0x262413746918c9a 0x2cc65318c9094df) (w 0x15e24d4c5a11351 0xa122bcc7f7054e 0x15e428387c701ea 0xb9416983ed0b6a)) (q (w 0x164c2cc8cba850b 0x1dcc62a8963103e 0x1f1c535823b0102 0x1b1c34d87f700ce) (w 0x114c16982e5050a 0x13140728bd30192 0x123418d86090b46 0x2b2c403428588be))))) (q (q (q (q (w 0x1f1c2bc81ff0de2 0x245c26282d305ca 0x117c142873f0da6 0x3d40d58a84850b) (w 0x12341f682d38f8e 0x258c2ae825e8af3 0x1f1c53587730796 0x1a6c27d8be500ce)) (q (w 0x32422985790d8e 0x123426280e517a6 0x27ac37840e588be 0x39436984fb06f2) (w 0x3d43bc40e5850a 0x15e63c187c6850b 0x2a02363c975127e 0x10740a9477381c6))) (q (q (w 0x10760408ca50296 0x29a23fbc2e30dc1 0x291a16dc2db05fe 0x15ea17fc5b90632) (w 0x201e4c8883f0b76 0x227a21ec43d06c9 0x20fe2d183eb014e 0x8e260802307d5)) (q (w 0x1c5a44fc46d138d 0xc2c4ea49639442 0x25fc50581e494d3 0x147c2cc85bd02ea) (w 0x1e0c0f2497f89fe 0x320423689ff057e 0x1c5c4ba8365088a 0x1a2e320868a857f)))) (q (q (q (w 0x300a17fc2ff0bd1 0x25fc4034783888a 0x9bc05383ea900f 0x11dc606497f8b46) (w 0x1c3c33a86ca93ff 0x1b5c49f8bb69417 0x282c5ce4a6b92ea 0x1b6e17186da950b)) (q (w 0x6e627481b914b9 0x258a274cb731471 0xbd43ab496388a6 0x1d5e2ee876507b6) (w 0xc941d682210b09 0x1db40a94b538936 0xe7c1cd83c10d32 0x1a6c3b6829a96b3))) (q (q (w 0x1f1c10682430d32 0x5640ad8b590b0a 0x1e04174853916a6 0x1c5c22f85dd0bb2) (w 0x288441f833d0af6 0x16ec2c9851f0f42 0x114c17186d71322 0x20fe3868a851726)) (q (w 0x6e6436853b0371 0x1b5c4c8c6750e1d 0x2a344594b538d96 0x6f43b287730322) (w 0x1b525acc19104de 0x7c412c46d585c6 0x226607a889884b3 0x9b254cca990d4d))))))) (q (q (q (q (q (q (w 0x2eb41ed8bcf193a 0x31c45ac86f096b7 0x310c36f87451892 0x1b4c1e982e318a6) (w 0x20fc542874d0b72 0x2cdc4918282976f 0x8bc190849b1556 0xa0e22f83250452)) (q (w 0x26740484bc38da6 0x4e4245839b0cf2 0xc343ca814b0262 0x1d5c37880f510ee) (w 0xb943e386df0102 0x56c36086a705c6 0x175422f8bc302b2 0x20fc1f686d3176e))) (q (q (w 0x231c365439b9726 0x1b4e1cd8b930917 0x17a23abcb7716b5 0x14ac2b68539127e) (w 0x8c438b87670a12 0x13dc18f82e908a6 0x2c8c2b7499d8462 0x1b92591c53b10da)) (q (w 0x2c8c1f6871105a6 0x9b40af864d0d0e 0x245c2ea84ad0b8e 0x267417989fd08be) (w 0x8c427b831f150a 0x1b5c5c9839b0d96 0x20bc35f42d385c6 0x117c16982e310ba)))) (q (q (q (w 0x1b4c0ac86cb133a 0xb4e5c98a850736 0x1baa067c0cf07d5 0x2b9c30f873516b2) (w 0xc7c2b682e90a72 0x320428482e30db2 0x16e463983d30ece 0x1cdc39d8b870462)) (q (w 0x114c16986cf107e 0x14242828c4c8737 0x187e2d184c510da 0x19d43998a630e6a) (w 0xe6c17182e50db2 0x1cdc16e86fd0462 0x114c16986cf107e 0xc841168bac85a7))) (q (q (w 0x316c20e439b864a 0x1b4e02980dc8d9f 0x132236cc0531029 0xd9229ec53d068e) (w 0xdb425747678782 0xf6446e483f86e2 0x1b7e17186de933b 0x1c4a591c45f18e9)) (q (w 0xeec24b4b59918e 0x82c2a343bb8932 0x322a3c5dd0bb2 0x24741694b5b8056) (w 0xa0c38b491d891a 0xa0e5c9891d0d96 0x327a48ec45f0e2d 0xa0a5c3c365127e))))) (q (q (q (q (w 0x1b3a141cb930916 0x90c07a8795061a 0x27ac3e386e503c2 0x56c1f687170d3a) (w 0xb4c2f78b930506 0xbea245c713091a 0x1a0c3ab851d03ba 0x19c433986d70ca2)) (q (w 0xdc418f843505c6 0xf4c2e38497174e 0xac27442fb8462 0x1db43ca826f001a) (w 0xc7c36b87570dca 0xbec1d6867905c6 0x1a743e381ff0102 0x8c40ac815b07a6))) (q (q (w 0xc6c2b386090baa 0xb4c1ec84ad091a 0xa0c365848b091a 0x1ad20ffca851726) (w 0x7fc35a42fb82b2 0x7fe5c9828302b2 0x14141718bc51481 0x14e428481e1152e)) (q (w 0x1c4c5038ba70f8e 0x2c8c30485b90d96 0x2a1424682d30b46 0x124c22b8b930636) (w 0x30da0ffc28303fe 0x7fc4a685a305c6 0x7fe0ff8c33150a 0x1c5a141c53b1545)))) (q (q (q (w 0xf4c53742d394d6 0xb4c5e783db021a 0x29b43e342d398ea 0x122e4f586f6886b) (w 0x270a169c2dd05a6 0x1f4434d893f1846 0x25d42298c810927 0x246436344e98bde)) (q (w 0x14762b385c70e0e 0x29c4338890f0c89 0x12641e985c707b2 0x2372322c49b1556) (w 0x25d464084930762 0x108c1e985c70bde 0x2aac24c849b0e2e 0x124e16981ff07b2))) (q (q (w 0x124c0ad84e90e2d 0xb74169851d03fe 0x1264491899c8927 0xf4c2e384e99556) (w 0x277c34e44938926 0x56c37282a701ea 0x124c328c6f70a3b 0xb4e16e81ff05a6)) (q (w 0xedc21ac4350d39 0xb4c0ff84938e26 0x2622169c49b075a 0xb8c36b826f179e) (w 0x194408683db07a6 0xb4e0ff82dd05a6 0x147c37b85fd13e9 0x27ac38b465189fe)))))) (q (q (q (q (q (w 0x7fc3288a210ce7 0xeb421184930ca3 0x124e0ff849b0932 0x258a341c4531441) (w 0x296c3e346c793d6 0xd92367c2a701ea 0xba44ea87578aea 0x1e562f789750642)) (q (w 0xa0417782eb1665 0x108c3f147d184fe 0x1f8e28f8a210bde 0x1f8a2bcc5ef0af1) (w 0x364609496389fe 0x13824cec21f1313 0xab437b49c38b32 0x20fc46e42ad83fe))) (q (q (w 0x11741e985c70e1e 0x20fe24e82d308b2 0x20c18c899d02a5 0x88434e83650f8e) (w 0x15ac2b885750a72 0x237450d836706e2 0x127441f89630e26 0x115c0ff83d30b8e)) (q (w 0xab4169845908ba 0xb4c22b87948aeb 0x197c1cd4795855a 0x15d43ca87130766) (w 0xab4169845908ba 0xb4c22b85788737 0x54c4c486428aeb 0xc64040823b103e)))) (q (q (q (w 0x10d43e3806703c2 0xe6c0ad85750d3a 0xb4c22b81ff091a 0xb4c22f8717055a) (w 0xab45e686e4855b 0x1c5c0ff82d308ae 0x1872156c2d308be 0x9bc169c0ad0152)) (q (w 0x10d615686b48737 0x126c24c83d914e1 0xfbe1f784c88aeb 0x117455b8a1b0a92) (w 0x183434486710aea 0xbbc5978aad0c22 0x46414080ad0152 0x10d407189bd131e))) (q (q (w 0x7fc0db83d30b8e 0x2e4c17d8b930baa 0x2e3a2a4cb9d055a 0xb74359457588be) (w 0x2b41374579855a 0xe44263865d0c1b 0x17645c74611806e 0x38c1f883db0c22)) (q (w 0x151c345819a8c87 0x1fdc2ec8391098e 0xdc0ff81b70c86 0xd720cdc0e307e2) (w 0xd1c24b856b06e2 0x17641cd87491176 0xdc135861110ba 0x38c14083f107b2))))) (q (q (q (q (w 0xb5c370439187b6 0x20bc1a646118e0e 0x66c1c88611136a 0xa041f88207006e) (w 0xab40ff81b7131e 0x15d42bc80e30a92 0x27ac36240378a92 0x66e15680370a92)) (q (w 0xdc0cd8aed0e2d 0x191438840378a92 0x1b920cdc2ad10ba 0x14e42dc84571026) (w 0xde01b819b07de 0x24721a6c19f10b1 0x2174388819b006e 0x4c25a4037855a))) (q (q (w 0xb8c01b40138022 0x1afa01bc43511f6 0x131463c419b90ba 0x2e4c01b84e30fc6) (w 0xdc2628c31055b 0x138c3f18c788723 0x161a21acb93006e 0x115c191822114e6)) (q (w 0x15341c189c705d2 0xdc27185ef086a 0xda21ac5b91726 0x124c37244b59862) (w 0xda249c037152a 0xdcc25c4549952a 0xf2e1e5837786ee 0x12d42498457178d)))) (q (q (q (w 0x66e1c8819b086a 0x131463b89eb155d 0x108c32886e48723 0x247424d8499075a) (w 0x31fc01b8b930722 0x19cc3724391806e 0xe420cdcb930336 0x2a424f42ad855a)) (q (w 0x38c137827f015a 0x1c4a1c8c6ef0dba 0x1c1c884eb055a 0x6dc5c9819b021a) (w 0x1e171803703fe 0xaac1e789c11811 0xda0cdc4e30d6a 0x1b1c63c42ad98f2))) (q (q (w 0x1ac21c8cb93006e 0x7fc1c881590a3a 0x1c5a1c8c0071726 0x2e4c37289eb013a) (w 0x1a5434e409d8722 0x1c5c07286d68723 0x2a54656819b0722 0x30c40ad84e3036e)) (q (w 0x2740038b9302b2 0x66a072c1ff006e 0x39442e878d195a 0x2745c981591862) (w 0xdc27181ff000e 0x2760ff86cf000f 0x1c5c17d845f09d1 0xf4c2e3809d0d06)))))))) (q (q (q (q (q (q (q (w 0x1c5a04ec2ad1726 0x149c01b84e306f2 0x2760ff8007013a 0x2742a440e5896a) (w 0x1e2c3cc8ab48337 0xd540228a2710ba 0x290c25583a302ea 0x274072819b15ae)) (q (w 0x7fc01b84e3000e 0xde386800787da 0x15ea011c1f50045 0x16642dd80231806) (w 0x168c5a9851f180e 0x8e1718037088a 0x313a04ec5b9149d 0x281c551846503ce))) (q (q (w 0x14ec417861f10da 0x101c04e871701cb 0x1b2c38986b50462 0x111461985a30b8e) (w 0x3945b3409d895a 0x1b2c38982310ee6 0x8c61985c7013a 0x12b45c98037088a)) (q (w 0x63204ec2e3150a 0x13942658aa30966 0x14ec0dc850f0a1a 0x1b2c389870f0e2e) (w 0x17c45c980231866 0x722072c037013a 0x7b41dc8325011a 0x2f7c32388cd0cd2)))) (q (q (q (w 0x2a8c4368a0706d6 0x1c4c38b853b0462 0x17c407284ad0d96 0x30cc00385c7013a) (w 0x1c445c980370046 0x16e42f8886e8047 0xa6a046c4450b46 0x14345cc409d820a)) (q (w 0x1c5a072c56b153e 0x1d74389417585e2 0x2340ba8717031b 0xdc2038b930cda) (w 0x11142d18c0482eb 0x5d60ba86b48337 0x6e601b866d0d69 0x215409380bd1381))) (q (q (w 0x101c0ffc0f517fa 0x23437a82ad854e 0x5d401b8023080e 0x32046c6b50372) (w 0x215409182fb817a 0x3d4153878b06f3 0xe4617484070dca 0xd2422b89c901c9)) (q (w 0x1e7c29e84cb1546 0xab4378853b09ca 0x111420381b70722 0x1bb415381fe81cb) (w 0x21b2072c40701ca 0xd2455d8b0d045a 0x139429e84cb1546 0x7fe17982ed0a76))))) (q (q (q (q (w 0x6e404680e50d69 0x23601b802302ea 0x234455866d18f5 0x34c1f5408d806e) (w 0xfc453d8af281cb 0x175c1f74175898e 0x17ec3c182be8373 0x2b2c60f42ad806e)) (q (w 0x5d4266834907b6 0xbcc1768aed0bb2 0x1d5a0bac1b90c1a 0x115c5f984a50786) (w 0x5d42fd84450bba 0xdc15681b7173a 0x1c3c011808d1726 0x2b430c41b998f2))) (q (q (w 0x2b2c1378bad0152 0xd2455842ad95fe 0x198a15fc4cb0992 0xfc21c8c61307b2) (w 0xe42070c0e10692 0x12041ed836506ce 0xafa1a4c73b0912 0x2d0c39d83490d9a)) (q (w 0x3841ed860d0dd6 0x9ba1a4c2ad0a7a 0x183415f43918152 0xd221dccb430722) (w 0xee429c85ed08ae 0x16e415686eb0b62 0x6dc5d882e90e76 0xd343e342ad800e)))) (q (q (q (w 0xafc29c831f0442 0x1fd435181b707b6 0x2f7430686eb0e6e 0xab45d88007131e) (w 0x66a156c0070e6e 0x22ac15687170372 0x2340118b930372 0x1ccc222897e8337)) (q (w 0x14cc1be86db000e 0x1ccc3a18a2503f6 0x66e0dc80070336 0x5d60db81750319) (w 0x2bb40db81ff0e25 0x6343ae86de831b 0x22ac0cd870f02ea 0x8c5c9808d0372))) (q (q (w 0x11144038c06811b 0xdc58586b482eb 0x5d62fd8174831b 0x8b4323851510d9) (w 0x6660cc8abb0c7e 0x22d20cdc3070dad 0x17c423d82ff045a 0x1c4c38b8649144a)) (q (w 0xbac05480ad0c26 0x263c1378aff0cae 0x2e4c5b384450b46 0x8c0c6803702ea) (w 0x66426541b9811a 0x2fe20ccc53b18fa 0x6640ed822718be 0x12b426483470722)))))) (q (q (q (q (q (w 0x2a8c6128aed036e 0x171c0dc87130a76 0x8c046803702ea 0x1b5a0c6c18d1726) (w 0x6345ce419981aa 0x23401b81751862 0x2bba011c7110046 0x1c531403788f2)) (q (w 0x272003c2e30046 0x16d457a4023835e 0x22ca046c1a5053e 0xcf4260409d8132) (w 0x193c11b41758302 0x2ab40b5826c831b 0x9f45d2827f01ce 0x6e61d1856082d7))) (q (q (w 0x318c1ff821709aa 0x76e2d885e70bd2 0x24f426b87d503c9 0x2b9c2cc85bf0b82) (w 0xc142fb854d1116 0xab627784c883ff 0x209a15fc40107ed 0x153c44b42ff82b6)) (q (w 0xd3630084a48693 0x20ea1c8c35707fd 0x62c0c743a3833e 0x63e23c8c848317) (w 0xee623c89cf0941 0x2caa1e7c24f03c9 0x13cc2b643ef8c02 0x62c47444358a16)))) (q (q (q (w 0x128a222c0a9015a 0x278c1ab44398872 0x127e15187968927 0xa6a259c02d0235) (w 0x162c57d44b5808e 0x132e2368b96898f 0x1292272c3d30e15 0x324c27044e988ea)) (q (w 0x28c436544f38956 0x143e518811a8a1b 0xd9228ac5af14fd 0x11d4251451d8732) (w 0x149e2ff8405089a 0xfda21cc46b0871 0x3dc09343f78b16 0x14ce21f880088d7))) (q (q (w 0x28f21acc3f306b1 0x4521f9c559069e 0x2a42007c119001e 0x3b44d0453d832e) (w 0x4a409189a30d3a 0x1586181877c8a93 0x15b65be804715b9 0x13322bac42706b9)) (q (w 0x29ec08c802f0062 0x89411388f68063 0x16ac06a8396844b 0x118c2328ac6844f) (w 0x1ba41e986e6872f 0x17fe1d988be8af3 0x1c6a308c0f510fd 0xd9230fc3d3000e))))) (q (q (q (q (w 0xd4140463f88fa 0x147c4d44035915e 0x191620284a68c87 0x119a323c371158d) (w 0x11cc28a42c7858e 0x10d6118843488cf 0x1228ac4230b9d 0xffa002c0ab0166)) (q (w 0x173e0a985af074a 0xd5a328c0ab168d 0x11cc322465d8732 0xbd42ed46458bf2) (w 0x19b621385c88cd3 0x128a338c47310c5 0x10dc251467386ea 0x1a260848a188d07))) (q (q (w 0x10ca113c447044d 0x1f6c4fe468b8cce 0xf64219469585e2 0x21da363c6670162) (w 0x3dc3ce46cd8212 0x7ec0fa46cf880a 0x135c0d2850683eb 0x101c59c46db89c2)) (q (w 0x33e2d580ce8dbb 0x161429b85a7096d 0x107c1b244b78b0e 0x107e255834f0b3e) (w 0x5d425f84f91409 0x14de255833d0302 0x167a162c2c50185 0x2d244da46df8b7e)))) (q (q (q (w 0x1d5e5a1890c8dc3 0xd223b9c42f0939 0xe7c0474349869e 0x8fc41d439f812e) (w 0x1df61188c64847f 0x15ea3c1c1011261 0x28d41fe84170742 0x10fc1b2478b8b66)) (q (w 0xd3c41a478d88a2 0x32436247958b66 0x132410487ec8d8b 0x110c60c44c9899a) (w 0x1e760f58324899b 0x161a3cfcb3f0931 0xbac32747db947e 0x1dbc09f4237846e))) (q (q (w 0x1dbe23f857a8c9f 0x1b723f1c43f07cd 0x11d456446dd8192 0x1fd62fa89128fdb) (w 0x1fde21683d10939 0x25da400c8330bc9 0x1e0c51a4807878e 0x207e1d28b108f07)) (q (w 0x1292413c3531371 0x2d92419c44b06e6 0x154430a4835890e 0xd9230ac83b05b2) (w 0x211c3ef483f878e 0x218e11f8844908f 0x225241ac5af1069 0x106c2cf486d8482))))))) (q (q (q (q (q (q (w 0x28604f80a107f6 0x10643c580a30b3d 0x169c05083e707d2 0xd22050c4ab0b66) (w 0x14845d140a38b66 0xffa20dc57b0693 0xd523c5c1090b6e 0x271a437cb7d0ada)) (q (w 0x2ffc2f6487f8bee 0x1d561cc87549117 0x30aa44ac53b17dd 0x225e2f985af1852) (w 0x202a145c28b07fd 0x16bc47e480b8846 0x28a455c5530906 0x17dc2b240a389f2))) (q (q (w 0x27422b2c5830b12 0x5644c548af86a6 0x9a40818296916b 0x180459d48bf8b6e) (w 0x34c65b48cd84ae 0x1ffe21f87fe91bb 0xf3a21fc43f1835 0xf3e038894912ee)) (q (w 0xfaa47dc5bf12e1 0x246a47ec5a7067a 0x17bc4ba490d8bee 0x291c10d87bc9227) (w 0x17bc48dc5b90bce 0x41c4f8491d8b46 0x252617886309263 0xd024b1c21b0ac5)))) (q (q (q (w 0x32010c02106fe 0xd0604f80190072 0xdfe15e81f11951 0x205640a80ad191d) (w 0x4bc14d85eb0295 0x143408b412f84ce 0xd541d089608a1b 0x86e10d829a92c3)) (q (w 0x25c62da81ab1086 0x98425585b51109 0x7ec25d49758b52 0x25c24bfc5a902fa) (w 0x25d44bf81e501fe 0x7924bac2610956 0x12ec2918885910a 0x7924c4c5a90302))) (q (q (w 0xcec4bf853505a2 0x6044c484bf0976 0x136442181af001a 0x16a413084ab0b6a) (w 0x12ac4bf484392ea 0x12ac2da888492ff 0x22164bf85a904c2 0x15744b88b270cf9)) (q (w 0x98425588850356 0x16a44d2467d9086 0x604408800c9087 0xd4c5b74885801a) (w 0x153c29a49718b6a 0xcec25d836505a2 0x16a4255800d1042 0xb445ae84be85a3))))) (q (q (q (q (w 0x6ac4bf81e50f6e 0x9842da84dd09ae 0x19f44b889750b52 0x174429a42d18956) (w 0x7942cf81ab1802 0x12ec19d83650f6e 0x25fc0068181097e 0x25d42d482610b6a)) (q (w 0xb441a784ab12e2 0x1e642e242d18cfa 0xd84161852f0a56 0xb7c18689148587) (w 0xb4426982610b6a 0x174650284c08a6b 0x174233ec8bf0019 0xb8e2d4827505c6))) (q (q (w 0x14d6384853509c9 0x2ef22e8c4e50e11 0x5f4186829b008a 0xb8a3dbc2610302) (w 0xd7c07f800d067a 0xa4c14d804506aa 0x14d413084ab0626 0xb4427c84d30b6a)) (q (w 0x1edc260429b8ffa 0x10641c0836485c7 0x5d62d488fd02ea 0x107c19b82c305c5) (w 0x3408180c3143a 0xd3c05b859f02ea 0x134c29a829b06a6 0x16a413084ab0b6a)))) (q (q (q (w 0x6ac10d40c385a2 0x9842da81e509e6 0x86e16f81758186 0x12ac2da85a9058a) (w 0x1704418429b81fe 0xd8429b89ac8587 0x167c14d81750b8a 0x16a42da84ab04c2)) (q (w 0x167c06182c30582 0x16a42da84ab04c2 0x134416084f2858b 0x30c16882df058a) (w 0x16d425582610b3e 0x113c1f542c18b52 0x7942ae857b06ca 0x16ec2de82e109e6))) (q (q (w 0x9842cf80c30582 0xb062d485b50956 0x2932011c5b50045 0x8a162c5a902fa) (w 0x9840f185630f32 0xb84082817485c3 0x35c00681af09c2 0xb4427c85b50582)) (q (w 0xb141af829b0186 0x258a0bac4ab066e 0x1c5a170c3650dbe 0x1c38542e38bb6) (w 0xb842ac82e286ab 0x13e42d4826105d2 0x6bc270853902ea 0xb4406184ab0b6a)))))) (q (q (q (q (q (w 0xb02061c2610046 0xa6c061800d01ae 0x5d608588728187 0x1c2c08482cf0435) (w 0x30e061870907a6 0x86e35b83d30d71 0x15a41c984110f75 0xc7c2ee85db040a)) (q (w 0x8162e685cb06e2 0x1ee20f7c26703dd 0x17342e58acf06e2 0x17741c985cd0822) (w 0x16bc33842678bb6 0x16842f8891a8537 0x7ac2e542c1889a 0x1762170c31f05a3))) (q (q (w 0x29a2171c5dd0416 0x1141ac43618bee 0xe0623a8b3486b3 0x32ba180c301093d) (w 0x16fc26544198b1e 0x127e0848560883f 0x7fa265c40713d9 0x12242e741ff8b62)) (q (w 0xb0e2cc82c289a3 0x80a269c0a904e1 0x16d436d420385de 0x1436086850c89e7) (w 0x29da29ac9db1329 0x8941154025804a 0xc62738030844b 0x7ee0fe81fb0c9d)))) (q (q (q (w 0x7f621d846f0949 0x8ae2fa85bf113d 0x172a1a6c43b0699 0x1e6444d45378a12) (w 0x83426c455d8b62 0x15862d685990fae 0x1b5a2b1c5f90949 0x30c36b45698ffa)) (q (w 0xaae15586d68187 0x1c322ddcbeb0b95 0x10442e645bd934e 0x1ca41e9871c8823) (w 0x12c60f484b08b8b 0x16dc00581030721 0x1be41e986fa8017 0x16bc23989e28207))) (q (q (w 0x11d4339884c8723 0x49c01e87ec8b9f 0x19c607b86cf080a 0x1c7a339c3c912d9) (w 0x1b6e39583d3000e 0x17621c7c38f1695 0x15a1c5c38d0716 0x1204633405782b2)) (q (w 0x1a0e2378682871b 0x1b7e2518375094d 0x1e3a1fbc49307ed 0x1f5a249c155046a) (w 0x13b444147b78ab6 0x98414f88a289db 0x4c421d84208f73 0x16744b088308843))))) (q (q (q (q (w 0x4c444547ed8b36 0x215c12d48318b7e 0xc1419681f11002 0x16fc24085e683e3) (w 0x12060b1861c84b7 0x6b412f8041043d 0xb4596480189f2 0xc1e21b830690af)) (q (w 0x1e92439c58d12d1 0x3c43b447a584c2 0x2b743a34769880a 0xd92441c1890322) (w 0x139c25747a98f52 0x454369811a895f 0x222e11483248da7 0x11641ae88bb0ee5))) (q (q (w 0xb8a3b9cb2108ba 0xc2c48642e388be 0x228e24385e2913f 0x2436285866d1175) (w 0x26c248ac33907c9 0x10bc32f487b90f6 0xd7428d8b0292c3 0x1e742e549698d0e)) (q (w 0x206603a88188f3b 0x1f2a20fc5f9083d 0x76a3e5c1e50fae 0x13542f641db8212) (w 0x16e430544d587fe 0x25d619786dc92db 0x125e2178933092d 0x7c24bfc7d71025)))) (q (q (q (w 0x7c62fc82cb10c6 0x1f1a165c2ef0c2d 0xd84437461792f2 0xd8e1b188fa92f3) (w 0x2fc2425c4771095 0xe0c395447788ee 0xdb61b687f291f7 0x15a3f9c4371395)) (q (w 0x36c4c040138026 0x36e0de865880af 0x6f625584f91085 0x210e2d685bf0bcd) (w 0x2040a8813912ed 0x26562a68b509313 0x4840918067055d 0x2e941778920933b))) (q (q (w 0x18ec31c862b016a 0x28e2490c01502da 0x8fc5e549a1979e 0x266c41d423f9076) (w 0x14941c2499b8272 0x110c48a49a3878e 0x26a607d88ae934b 0x26e613082a11451)) (q (w 0xd8a1a5c65b0695 0xca430a436388fa 0x108623784208c2b 0x2a2a32dc815116d) (w 0xfc41ec84970c1a 0x128a306c0e307b6 0xdbc19a49c1888e 0xdbe4e185ec866b)))))))))) (q (q (q (q (q (q (w 0x9fc14082070f81 0xa7614e86d68f83 0x1c922aec4730ab9 0x272639889c387a6) (w 0x272e01d80390521 0x1cac4e7c3d30e3d 0x10410f883a93a3 0x4bc2ce84e112ce)) (q (w 0x340828023035e 0x4be2da83031036 0x140a0d7c5371199 0xca42c385850a42) (w 0x14e40d7812f17ea 0x115c23d87170bb2 0x1c5430083ef094a 0x110c1e1835f05ba))) (q (q (w 0x1e429b8384825f 0xb7438a83390886 0x4be389812f0786 0x3405389f707d5) (w 0x53c06c81050a1a 0x206c3ff81310b1a 0xfbc23784a50792 0xda0d7c6b50c02)) (q (w 0x111c0d78365077a 0x1c4c09783030c02 0x129201bc713171a 0x1c541de847110be) (w 0x1c241e9870b05ba 0x4be3898601006e 0x143406c876307fd 0x2a741b2834d0792)))) (q (q (q (w 0xc0c23a86b50c02 0x21c436b80b1025e 0x16dc38986011766 0x1c2435a83d30e16) (w 0x1e6c36b4037806e 0x1c4c5c68036825f 0x22b42de8714806f 0x6be3898037054a)) (q (w 0xa9416c80f516d9 0x7a40b28934869b 0x12c0c481c7038a 0x109c07a811f0522) (w 0x172c36585cd085e 0x1c444a68b69162e 0xd3445687150e2e 0xdc38682a50e26))) (q (q (w 0x21242fb83270192 0xa9438981af0e12 0x6bc07a8c14835f 0xd362d383ea835f) (w 0x143c36587f10601 0x1c3434e81571076 0x9c0e743ef8d6a 0xfac2068903003a)) (q (w 0xe8c18084c707ce 0x2d6a180c2410546 0x46413c88c51036 0xe8e0ab8a0b067a) (w 0xe8c1f585a71415 0x10b4384842307da 0x2a405680a70d3a 0xe8e3658a310d6a))))) (q (q (q (q (w 0xd7419b813112f9 0x1ec06e8a0b027e 0x1c2c20683e50232 0xc043658a310746) (w 0x55c1f780a7015a 0x108c35a83030d3a 0x10b43848427085e 0xb7438a883b05b2)) (q (w 0x169c1f343018e1a 0xf042ab84b68747 0x6a403f821e87df 0x4ce134813280ff) (w 0x2ddc2e58b171269 0x15442aa87110e2e 0x15ec099800d00fe 0xe8c206890307de))) (q (q (w 0x282c256833d066e 0x109c21784230606 0x90416c842d0e12 0xc045d986cb1076) (w 0x1c4c0d782dd0e2a 0x108c1f580370e1a 0x1c245d98a0b0b4e 0xb7438a870d085a)) (q (w 0x87a099caeb006e 0x20ec0408539033e 0x55c248869d0bb2 0xc422f85468483) (w 0x24d2180c0a90cc2 0x10b42e5830117d6 0x187432f868f0cc6 0x94c120892306ba)))) (q (q (q (w 0x4cc2fb87170606 0x1c54386842f084e 0x2b4389803705ba 0x6bc35a826f0152) (w 0x1c3c63681108483 0xcc40d800d11fa 0x1874015804f0232 0x446365892306ba)) (q (w 0x25dc21f892d107d 0xc0612b80711076 0xc04006807f1075 0x176440d82570a72) (w 0x4440ab84910d3a 0x29c05680a90482 0x4cc2fb871704de 0x10bc21684270e12))) (q (q (w 0xb7438a83030846 0x1ad401b870d0e26 0x173438a407f835e 0x1fc099c2dd0223) (w 0x187c393407f96d2 0x9062178b08835f 0x1efa12bc04502a5 0x2a455c4301815a)) (q (w 0x11b442143a384de 0x34134878887df 0x254c65544438f4e 0x12a61e284a888e3) (w 0x2ea200bc0170dad 0x217438544b78606 0x1e344dd45038e2a 0x35606a87c88a1b)))))) (q (q (q (q (q (w 0x252a1e8c3d10c65 0x1e3448a450d8a1a 0xbac190450f86ca 0x155e5b880b48a8f) (w 0x1e0a100c20102d5 0xcc002461d890e 0x25bc3d58271000b 0x1413e427185e2)) (q (w 0x364625400584fe 0x3dc478466192de 0x1e6e1788b448ec7 0x1efe040831902a1) (w 0x1ff23f8c12d0ffa 0xf323fec5bf152e 0xf36406813f00e2 0x1922406c53f0a25))) (q (q (w 0x11165bb826f088a 0xb2a3bec1910ef9 0x20412c42cb85d6 0x1c400e8761012e) (w 0x1d863f2858484b3 0xc2c24381010c1d 0xb5c3a986d68c1f 0x324201812285af)) (q (w 0x2126206837a9087 0xfaa42ec489193d 0xf432e48718b1a 0x207c03a8817011e) (w 0x205e3ce8b368cbb 0xfac19c843f06c9 0x1b5a456c78d00e2 0x27e42f24227844e)))) (q (q (q (w 0x121c4a848c58aaa 0x31e06386d6919b 0x2754478c25b06c9 0x99613286d6922b) (w 0x21d24a8c4270931 0x169c20d48758b1a 0x150447a856e8837 0x25f662b832292cf)) (q (w 0x19124eaca9d06c9 0xb7c36b47558eaa 0x5c60b886d685bf 0x1b5a13bc2770dad) (w 0xb5436b47518ea2 0x34606886d685ab 0x1b5a05fc0bf0dad 0x32c36b40bb8176))) (q (q (w 0x35e06b86d68197 0x1b5a2d2c5a50dad 0x16a436b45ab8b56 0xaa615486d68b53) (w 0x1b5a0bbc1770dad 0xa8436b429f853e 0x98613086d68543 0x1b5a131c2630dad)) (q (w 0x5e436b42cf859e 0x5f60be86d682f3 0xada0c0c1810dad 0x9ac15942b784d6) (w 0xac613582b08567 0x60a157c26b055d 0x9ac173418384d6 0x9d613a86d685cf))))) (q (q (q (q (w 0x1b5a3e4c7c90dad 0x21a436b48899112 0x220644086d690d3 0x1b5a3e1c7c30dad) (w 0x21e436b487d90fa 0x232e46586d690f3 0x1b5a0c2c1850dad 0x136c36b49439286)) (q (w 0x241648286d689b7 0x1b5a004c0090dad 0x26dc36b46d18da2 0x277e51786d6936f) (w 0x1b5a4f6ca150dad 0x2dc36b49f59466 0x27de52b86d6816f 0x1b5a4fccad50dad))) (q (q (w 0x2b4436b4a0b9586 0x289659286d6942b 0x1b5a513c26b177d 0x2f8436b48bd917a) (w 0x203e40786d69453 0x1b5a517c26b1661 0x184436b408d811a 0x193e135864e8c23)) (q (w 0x1b5a067c0cf0dad 0x221436b42c98592 0xb1616286d6910b 0x1b5a0fdc26b03f5) (w 0x1e9436b4307860e 0x21ce43986d68f4b 0x1b5a3dcc7b90dad 0x35436b49b99372)))) (q (q (q (w 0x2676135899c81ab 0x1b5a135c26b0a05 0x1fc436b41bd837a 0x1fc63fe86d68a07) (w 0x1fe236bc8e10dad 0xe4c16347fd8022 0x9ba163c5db0bba 0xdcc25e48e18166)) (q (w 0x26022c4c5210b12 0x25b42f446698cd2 0x167a4b6c5ad0bda 0x27ea2cfc5c104c6) (w 0x27c5004a31880e 0x11cc2d78af113b2 0x15a204fc4010536 0xa843a8429b8f7e))) (w 0x12c60f584b08ea3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25995041347460474903658517),(3,16980287575),(4,1026939476591665204),(5,8486502191234995904659),(7,17593863946245),(9,5354823561848324623229600619634694),(11,8412152194057900466201),(16,14228693133),(17,1040435979809603719),(18,972885833689538693),(24,463926289104052231),(26,257522661147511988966958350340),(27,123708011634800),(31,77077507516117049700319382),(33,999917878961823879),(38,144128933447737351),(40,15089828479207433445385),(42,436871705521192977),(43,255033179546521786634096271364),(53,756695457309204614),(54,92369178460297),(55,1080969475564830864),(61,108313439240333),(63,12953510000),(69,8302021206160155213958),(70,1040435979809529908),(78,3099161103420054618116),(79,1148557008301646037),(80,69823915677937673894011027),(81,1085494519158989007),(87,382828510462550021),(91,117107988676660),(93,84122639949876),(95,10000425012),(97,127008962437172),(99,10268876852),(101,84122639835188),(103,990909029164458036),(104,10000310324),(106,74357940876775552487440436),(107,117107988668468),(109,257516917532217056534332588038),(110,1842020078028251140),(112,463922444504342535),(114,1098999269653250181),(116,10256777048639016206354),(129,117661972824128),(136,2064476),(151,118210453495860),(153,1581148),(161,1004423673317326988),(181,252570296601175567708568535080),(184,95119098552372),(186,8523364137141049639047),(187,92919806599220),(188,125905424130100),(190,125905692565556),(192,125905155432500),(193,774711505958502453),(194,604183654732187160241427783732),(195,508966138500735024),(197,17531453724441157293981700),(198,33852062992223840661471248),(199,1013430876934627473),(201,3837386660635610390535),(202,468430989786751023),(204,14295408692),(205,1013430876732858420),(206,30829748465705265861550086),(215,139103255052384),(218,1035927981732978822),(220,1080995317645107374),(222,1085494519158644788),(223,3099287204209620992004),(237,77380661375799829842084023),(239,2361467000100808409132),(247,860288146155643045),(248,77078097879504493567475895),(249,9445818464106941382829),(250,1099004218327990445),(253,76171182140351089443242037),(254,140752589643984),(255,9408924972660920164535),(256,2069055869756830250668593640701991),(257,292764215503224854),(258,572025878998425662),(264,1144046262788145329),(268,122060555886739),(269,117661972496408),(270,9076838540038198648975),(274,277325772619590373231521382449),(275,123709488275508),(277,1148550411634614491),(281,131951059410985),(283,2271790826856705208398020044193808),(287,106112604012680),(288,314474553005990655443782287404),(293,106115355779217),(299,999908531435061383),(300,72543223909727104639574149),(301,1153061708849963198),(302,131956429430928),(303,1071984270166769830),(304,12282388532),(305,12550823988),(306,12013690932),(307,4686036006255144214590),(309,1040449171868319797),(312,314462765019847561098163421208),(313,292763115857379348),(314,12416491572),(315,9002839868169239298100),(317,563000535318634528),(321,572019281995980887),(322,1148519072331514009),(325,74357129229051205103542439),(328,855785096552431766),(332,382835107532316694),(333,1148539961106112564),(334,106115288719412),(335,101717107875892),(336,101717107744820),(340,106115288604724),(341,101716168220724),(342,60480052314153),(343,864792845495894069),(344,864792845495762997),(345,833265997897203765),(347,864792844556238901),(351,9076811516241478590662),(352,9408979023552896049374),(353,9408970008105223291046),(354,8449626711987856973876),(355,4685905389770248912958),(356,106115691372596),(357,1751935993403334700),(358,391835709717291015),(359,1531956),(360,8389009453),(361,1842001386330562566),(362,12953428020),(363,12952707097),(365,1148557009711145153),(367,1417268),(368,68723839320109),(369,69825498636335),(371,1135012671697289269),(380,1581180),(381,959350843269759108),(382,12953575596),(383,53330676359185),(384,27203708975707365537128454),(387,1013430326977044532),(390,12819292332),(392,17114325164),(408,468429892288323589),(409,631425591586592153365460287678),(410,4132561619850535206916),(416,10134659209),(420,9003096602489420095684),(421,1824005133320118278),(422,1031445275242692756),(426,16980295893),(428,126458401448087),(430,224306412503116),(432,140203907473601),(433,77380661402831324217827543),(436,563012083211108429),(438,8389238853),(439,631423777755140872551546732710),(443,9003056068993060839629),(444,7969952807728494854278),(445,1098997070630068372),(447,1564849),(448,123709488275639),(449,1148557009375518910),(452,57181517520975),(453,8523489359),(454,140202430939286),(455,8523472967),(456,1148541614534877319),(458,38387453479846891496267846),(459,38386936975519726260879436),(461,224853684854790),(463,932341889620869256),(465,3689587529714101329926),(468,631424986976148929156377723030),(476,8302025743848468627606),(477,831929559901816493596499083329),(485,604187283280763150677002821838),(486,72543666685635768194596997),(487,8892267494514810273925),(488,309512213788597724866498904108),(494,1751949738842423314),(503,9445881510652964200638),(505,9408884439714182652111),(506,633902377916805766566206816407),(507,74357977846845786507894990),(520,8389386331),(522,6510305360),(524,9445872501254350430382),(525,72846304058987637320040653),(526,5152286701149666042906178862850184),(527,1148541614736023735),(528,16779059419),(538,4612194985665198825513),(540,9445872500154771898583),(542,1139532216055480524),(543,120410818642060),(544,16980353230),(545,77076031591943566535999620),(546,2140070039669958844441),(548,9408979023553701355741),(563,1148557009174143191),(564,12913288357382778961998),(565,972895729361297544),(568,38387564173826530413649952),(571,9445881516150522347727),(576,15089675365617135403014),(581,864760953953771575),(585,4685981937217938071569),(587,68725987065933),(591,968380035106267314),(596,9445746396616225038481),(599,59380540940356),(600,57181383041069),(601,144128933514870791),(602,74356280566225577106915463),(603,869295895434543239),(606,1062977070777794724),(609,69822679736361),(611,1103486374659940518),(612,311994743660251719870328553516),(613,1013427024415604872),(614,9445818456959042101453),(615,4058752127206894788649),(616,1148536116372553878),(617,29139474259987),(618,5172633493308279950223074225610902),(621,1148557009375387700),(623,1837521980522930254),(626,1753173),(628,1153045214430683344),(630,4685981960860659482665),(633,72544330867513709645316279),(641,1148539960636350516),(646,9003038047446853337236),(647,8043753310768690528389),(649,37783101318059662709833774),(650,14832083052),(652,8389435437),(654,119860794851527),(659,1139534415212847257),(665,17114554581),(666,74357424381469327919071380),(667,1941629),(670,463918594066161671),(675,35738087776288),(676,972878684850651152),(683,48854727042712331440346837525182193668),(686,77380661380305078736838828),(688,77078282337941882249027756),(689,9408852909568586023105),(690,4888645092304779248445423617441966),(692,1425460),(694,1148550411634647175),(698,15053106167432971141196),(700,117661972742198),(701,1031444175731146949),(703,77078319244940828349309135),(708,77380144830940816575168676),(719,9408947497255791190068),(722,16980549684),(724,16443547700),(725,16443416628),(733,8389042221),(734,15033409621),(738,125358688600164),(743,1153045214162247885),(744,1753300),(751,572019281391763503),(756,1153061708313116862),(757,113260906021007),(767,4169459613798752854093),(774,309516143240291881923102810137),(775,140202162528403),(776,1040435979809398836),(777,218254266122244),(778,633901471333126028036807336121),(779,140204713058519),(780,222652312633348),(781,3318039),(782,1148544913069760644),(783,139103254085719),(784,885524789128048197636),(785,3318025),(786,3350793),(788,3252501),(789,3318037),(790,3172948079714691497988),(791,3252503),(792,436884902143926289),(793,3320765255823988736044),(796,3252517),(798,3350821),(799,1148540514956067020),(800,3252519),(801,1139543212379906212),(802,9408852905719489896601),(803,4021822604766240997454),(804,217707194990636),(805,222105241501740),(806,224854020571180),(807,76170444067899766597582901),(808,1787975784867209222),(809,1015872),(810,1819524072808456224),(811,56629211357231),(812,3099287203109908037636),(813,14646962521644095184919),(814,1035937327514755217),(815,222657145061452),(816,69823657405496341939363895),(817,217709342736460),(818,3318097),(819,3318109),(820,2576138397604274131616361812738052),(821,3318111),(822,68726725288027),(823,55528894308372),(824,1013428127484280985),(825,8892344049661161619596),(826,6778429481),(828,936832844864536709),(829,15301681193),(830,7932928714642998476932),(831,33853944789819433645621292),(833,1153045214363582677),(836,1148536114761842854),(837,14942295096402295554124),(838,1148557008704381141),(840,33854018585804027250196524),(841,140202833862860),(842,572025879736623159),(843,9408668240540568223894),(854,833201119059836952),(855,139098421887000),(866,1144031413340717080),(867,1002760449472315026431040233493),(868,8523260544995784310824),(870,999917327058567313),(871,123709488152729),(872,8412548518521824772136),(873,15089828488004130512916),(874,16979066932),(875,1098999269854715956),(876,238713322386694149),(877,139103657705574),(878,123709353918617),(879,1153045214564909261),(880,572019282062991408),(936,9076653868809882615860),(937,5704687641),(938,77077323008161510090875033),(939,468430990457823264),(940,1071984270166614182),(941,391843406298685460),(942,69826572509246),(943,257522056869069612493459275812),(944,77380144857950867520725084),(945,972895730905170073),(946,47832447131655),(947,1085487370991141009),(948,1148541614467260563),(949,140202162692249),(950,10268893316),(951,8449613206687674122437),(952,9408852909568586088641),(953,15053106176229332672544),(954,119307280056404),(955,119307280056406),(956,1148519072331514006),(957,1148519072331612310),(958,4169428067157797052452),(959,135255031472281),(960,69825297129527),(961,1040453574210543748),(962,117108257234996),(963,1153061705292906672),(964,9408695262688423854230),(965,122060220711095),(966,14832804046),(967,571992890495336480),(968,97866602414227),(969,100615381483667),(970,1040455223477985487),(971,7010591510958125162646),(972,140200551833772),(973,571992890495377449),(974,68723839180832),(975,123314012683421475182051360),(976,1153060608667254963),(977,68726255427661),(978,7932928714642998607924),(979,100615582834820),(980,1040451374381850710),(981,69823350890534),(982,84122639843460),(983,10268876934),(984,62126769250321),(985,972878684850552965),(986,76775054650753708889129102),(987,1148555909729673388),(988,9002835359620735737908),(989,33854018585810625662386222),(990,9445881522749001547998),(992,31131979925111421794402308),(993,16979968052),(994,16980336855),(995,2072750),(996,74357940746170611323273268),(997,77078024051996351167578284),(998,3837377660034230853670),(999,4169419059958408093734),(1000,30830006724624797642440710),(1001,8855464076159572877366),(1002,633898146676441616215547707565),(1003,140204578291884),(1004,8389533741),(1005,5192893617573409778599405383106694),(1006,1581247),(1007,140750441873584),(1008,508960090515308561),(1009,1098998720098902164),(1010,15905824860),(1011,999899734268543126),(1012,131956697178221),(1013,436871705521209361),(1014,42374132410399674451528726692649812102),(1015,8892402627796626964589),(1016,1148544913472446516),(1017,8892344074954493010124),(1018,77077913376038260135559344),(1019,563003285440143392),(1020,46732801245209),(1021,127004800630824),(1022,382835107062423557),(1023,137453853434069),(1024,596759038545247553771170816135),(1025,79172421296209),(1026,1139538264443338925),(1027,1085480221883375756),(1028,1148553160883396798),(1029,122610378350624),(1030,314474553079813667132507897902),(1031,1148557009375518772),(1032,8560320698775009263749),(1033,1148555359906676919),(1034,29139205824517),(1035,14905541237433833087008),(1036,1085481871016599694),(1037,14295687315),(1038,1148553160883421371),(1039,15436669071),(1040,108312969494662),(1041,828746454008922135),(1042,139102651064473),(1043,1040450275608289415),(1044,9445818464106941358256),(1045,140201625510042),(1046,936845491261546632),(1047,69826572509278),(1048,77078097879507244292989118),(1049,1153045214564819141),(1050,140203907539137),(1051,9408965501208202059959),(1052,79167588868105),(1053,1581230),(1054,74356280539203979342659716),(1055,1085487370991157393),(1056,38387490413869084560539692),(1057,968391030222299286),(1058,1153027619828457648),(1059,140753663172792),(1060,73752740101724833540407444),(1061,9445881516150522314959),(1062,1153045214162247888),(1063,9445818456959042117839),(1064,1153045214363582679),(1065,8389533797),(1066,972878684850667653),(1067,3691061255),(1068,8781474434586324025489),(1069,1040432681274720431),(1070,1148531717184864401),(1071,1810557),(1072,9408708773487305965734),(1073,1153027619828457617),(1074,15435898921),(1075,9076843046387410083975),(1076,968391031027605556),(1077,14966317118),(1078,139104395731121),(1079,9408924972111030304974),(1080,1130524467044843668),(1081,1130504672546816052),(1082,1130533264211607716),(1083,999899734134145169),(1084,8449437545956878884916),(1085,609138741132487128346504085672),(1086,9076626847213594787892),(1087,9408965510005369061569),(1088,9002839868169843277876),(1089,631425591254541697852643811367),(1090,70126147164364874680680500),(1091,999900284628361366),(1092,140200014716980),(1093,35737148137504),(1094,1153027619828400293),(1095,1139534415213011092),(1096,1148541614467588280),(1097,1153045214430691423),(1098,14905541230839313473580),(1099,1148557007630491841),(1100,869295895434543257),(1101,77380661402831873436532908),(1102,16106987561),(1103,1148550411634589889),(1104,9445881516150925017260),(1105,9445881521099734106327),(1106,9445881518899099713708),(1107,15301746793),(1108,1135039062794535017),(1109,1148557009375387855),(1110,9002970487950522065029),(1111,1040450275608019079),(1112,508960089911697440),(1113,3099161102320341663748),(1114,572010483352526873),(1115,1787959290313760772),(1116,69825498669118),(1117,1837530776884428881),(1118,10000318516),(1119,968375087236694163),(1120,119860458823823),(1121,463926292258414633),(1122,633902378359595188228338614447),(1123,62126769381408),(1124,968371786755506323),(1125,14429610036),(1126,9445881518900375117996),(1127,123315119582646988293447712),(1128,34088551653395),(1129,572010485097603104),(1130,1148557009375387838),(1131,1153061709319692478),(1132,9445881522747390746814),(1133,140204712845505),(1134,14295408774),(1135,468430990793433129),(1136,5704687621),(1137,1026943866785669161),(1138,1148557008100139191),(1139,792728651904958600),(1140,1787959291186192388),(1141,68727060865092),(1142,68726725288021),(1143,53330676416537),(1144,9445881518898026217662),(1145,9408965508355497582782),(1146,8523227183),(1147,4132476041012858945552),(1148,3837377657284981891077),(1149,77078356138419077612617814),(1150,1031445275242299525),(1151,1153061709319749815),(1152,9408979020803647135934),(1153,118209782145156),(1154,120960574849076),(1155,12818833502),(1156,68726255485005),(1157,972895723387936791),(1158,15053106176229601189969),(1159,468430992605569056),(1160,1135029716073300092),(1161,1148557009375371469),(1162,9445881518900375027902),(1163,69825297129531),(1164,1157494381789184064),(1165,77380661434359821083853020),(1166,77078356160951921304895701),(1167,14967038078),(1168,16617114724940539780477124055878795285),(1169,69825498570784),(1170,69823350923296),(1171,314466089750368487158478897184),(1172,69825498570814),(1173,9408979023553701355727),(1174,1085481321462112396),(1175,1085494518219399313),(1176,1108007568553926791),(1177,68725651415117),(1178,33853944789827131569438764),(1179,563003286044188704),(1180,1819489987478298665),(1181,571992889958408224),(1182,8892375605650314944687),(1183,17114587340),(1184,9408947493957323702462),(1185,9408979020803646873652),(1186,314465183056012789434441646124),(1187,9408947495606255362220),(1188,4685909879623900274705),(1189,9003038047446852862084),(1190,15436415081),(1191,633902378211985201893505482950),(1192,563003286044237856),(1193,1824027674583752780),(1194,1783495277937418316),(1195,70126220825214540153864254),(1196,14967038156),(1197,463926291654434857),(1198,1148536114828992690),(1199,4612194982366664065072),(1200,14942425702990713929806),(1201,1144046262788145343),(1202,563003284902903825),(1203,572019282062999599),(1204,1010196855121254340687550840876),(1205,1108007568552812567),(1206,631421964366411451708906930366),(1207,69823350890518),(1208,8560329705974398378119),(1209,633902378470248625024578281678),(1210,123709353566277),(1211,1085481871150817420),(1212,9408924972111030304961),(1213,792713258406576263),(1214,314470925970241356379577516064),(1215,9408911456361258533036),(1216,255033179546521786634096230404),(1217,35737148063761),(1218,1013431426489106636),(1219,123709890928846),(1220,8892330557007241535633),(1221,69823350890528),(1222,828762947890700311),(1223,47832917008409),(1224,15301255209),(1225,10402971780),(1226,9408924972110761935031),(1227,7010591510958125006983),(1228,140204712976577),(1229,869299191754662029),(1230,534848132125929757003377418293),(1231,74357424381469331006079110),(1232,28412966872745217947246596),(1233,76473450412173454421926028),(1234,8302007727800557142149),(1235,8389402709),(1236,1040450275608043655),(1237,828746454143213701),(1238,100615448576132),(1239,12282159236),(1240,609136019573626447386241253544),(1241,140750441873553),(1242,69826572435535),(1243,1031425481684066356),(1244,959367336950964276),(1245,1098999269854716037),(1246,436884899660742676),(1247,9445881516150320775343),(1248,1153045214564909269),(1249,139652204838999),(1250,9408924968812025708689),(1251,9445881521099398504670),(1252,139652339761278),(1253,855785096552194183),(1254,9445881516150522241214),(1255,126458065109079),(1256,126458200227942),(1257,1153061708313141438),(1258,9445818456959444795598),(1259,14647165178680061501444),(1261,1108004270019043478),(1262,4685909894469454929945),(1263,8449437548706731819060),(1264,12819161143),(1265,1108007568621101191),(1266,8191327264457945718919),(1267,999917878962151559),(1268,1108012516826079367),(1269,572010484829003831),(1270,990910129816936500),(1271,508960090515251217),(1272,9076798001593768394887),(1273,972894627769155719),(1274,132503030603828),(1275,959367337286344756),(1276,990909029164294196),(1277,1099002018633785492),(1278,69823350890544),(1279,1148557008704381135),(1281,1013431976446263501),(1282,138554573168844),(1283,4169459613797343305769),(1284,1085480221950484616),(1285,9076622339214444511284),(1286,128108541542441),(1287,77380661380308926557970608),(1288,972895727280881800),(1289,74357424408491479600316550),(1290,1031424930250530868),(1291,1108005919353659542),(1292,1148518522240155798),(1293,62128917061649),(1294,7932955736241568268438),(1295,1139543209829392537),(1296,1148557009375502556),(1297,9408708772936409096342),(1298,9076653868810956357684),(1299,8264825944947502260245),(1300,8523220017003157962804),(1301,7969880750134456926341),(1302,999917878961954966),(1303,1139537705760907317),(1304,1099002018431967380),(1306,1040453574210543766),(1307,1013422626436186257),(1309,8523251547150365376678),(1314,1040455223477985427),(1316,67707742059747067812823188),(1317,8302034750497363517593),(1320,68725651185709),(1321,69825498636350),(1322,1098995420221309053),(1324,828762948495523990),(1325,828762948495548566),(1326,60480052568102),(1327,73753035317191154599231637),(1328,69826371133527),(1330,3468379737510098706453),(1331,2292152472784079615701248995540996),(1335,378331507368017926),(1338,972895729361297556),(1340,1153054008711504025),(1342,55528894136325),(1344,56628540153878),(1345,77379554490089514397761688),(1347,391843405828882440),(1348,139103322218702),(1349,31133160660864922755940356),(1350,47832447107091),(1351,13503584176538181550119),(1353,8301994201055266668677),(1355,1148555359436914863),(1356,1080943082923106385),(1357,1148541614467629206),(1358,1153054010859307213),(1359,508963937866604583),(1360,35737148006417),(1362,123709689569425),(1363,140204712927415),(1364,1022438075987951764),(1365,53332622811168),(1366,30829305680793252013326340),(1369,71939646596753318401589398),(1372,3689587529714101272582),(1374,117108257235078),(1375,69825901027375),(1376,9445746396616157954201),(1378,999917878961954969),(1381,6778429485),(1382,1783478785128718412),(1385,9408965508355497320620),(1388,117661570228361),(1389,972894629849669782),(1390,1148550411634647206),(1391,999917329071923353),(1392,74356870835014338048475289),(1393,56629010030633),(1394,463901001410486280),(1395,9445881521099197178046),(1396,936828446482432135),(1397,1220661),(1398,572004985794387993),(1403,968375085223280776),(1404,968380035106267302),(1406,572013781887410217),(1407,468430991934283783),(1408,436884902143983641),(1409,68726725238869),(1410,7932955736791659626649),(1411,572019281995767863),(1415,127008694263961),(1417,2089231806845364739541193338298372),(1418,255033179546553312932274577429),(1419,69825901371471),(1420,123709488275664),(1421,14942326625993236824068),(1422,490945691066671136),(1423,62126769553449),(1428,53330676531225),(1431,391843405828792327),(1433,30829748429675369062522886),(1435,1819524072808636460),(1438,240189082819664412155060797484),(1440,67707742059747067812823176),(1442,292768064330965033),(1446,123710025187532),(1447,123710024589453),(1450,8389353557),(1451,15101305038),(1452,131945757745184),(1455,1819524072808480800),(1456,69826370871351),(1457,55617340012335922936791142),(1460,1581108),(1461,8264708851355110244376),(1462,8523265057949247438998),(1464,10847144930335655264275),(1465,468400752277233669),(1466,29140078370836),(1467,3557138473),(1468,69825297080375),(1469,7305658333200229924999),(1470,1148550411634647238),(1471,1085491219885859022),(1472,132506252427473),(1473,9408695262138332397718),(1474,7969862735186191630484),(1475,9408821374473576038545),(1476,16980353120),(1477,46732801286149),(1480,752176461297090601),(1481,2072640),(1482,9445881521099398504638),(1485,9482765964655509372982),(1486,2072628),(1487,1015860),(1488,9408979015306290380975),(1490,47832917008403),(1493,999905232497860758),(1494,1819489987813892140),(1495,3837138962656239214599),(1496,139103254085684),(1498,106115288473640),(1500,7231862348606625349765),(1501,30225543846347628248973318),(1504,77078245453459833969107097),(1507,140204712976606),(1508,140204712648887),(1509,792729751416569992),(1511,51682885427207),(1512,14315123785353289572356),(1513,508960090515578897),(1514,100617327526020),(1516,936844939492425864),(1517,508942495712141344),(1521,69826572173359),(1524,828746454142197769),(1526,1819524076835577921),(1529,9335137992517187502287),(1531,8523358255),(1534,972878686863958164),(1536,74357830281905344559308966),(1541,1148555360443424943),(1543,9408915964910768808070),(1544,468430990793056263),(1545,11207630870),(1547,1040432131183337622),(1550,4169459613798484017169),(1552,72846340961463739788607638),(1554,495453140528324615),(1555,117661570228367),(1558,8818399452329718177942),(1559,9408979020804318355649),(1560,16108011625),(1561,16107503721),(1562,633901773564598946642567635120),(1564,1085481871150817416),(1565,999899734134145166),(1566,140204713058487),(1567,72846562344937562890952871),(1569,1153060609606852813),(1571,972878686863958152),(1580,8707854109071898083473),(1581,84122438606985),(1582,74357719601440902302277839),(1584,9408979023553701388513),(1585,1130507972356915350),(1588,9445746397716005118097),(1591,1035951070872674400),(1596,15436906601),(1603,139103053717710),(1604,2072749),(1605,1139537711667273878),(1607,29138400387077),(1608,1736791),(1612,8301732974134400450693),(1613,68010194600840240605266056),(1615,999912929481638033),(1616,1013423728363749521),(1619,508963937866588197),(1621,1819524076029878304),(1626,571983915489803958286568579094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc2df847d0bc5 0x1efe21389348bc7 0xb460af82d10385 0x1ce439783810de5) (w 0x165c13b49d98e46 0x2e462d4a018b16 0x1dc2519c123024e 0x1916239864506ea)) (q (w 0x146a3b8c0f707fd 0x17342e5851b86e2 0x13e02781c89473 0x2f42449c4231125) (w 0x82c13e4a3d8596 0x9943c842098412 0x172c0b2851a8417 0x12d20eec1dd04da))) (q (q (w 0x5f425e4045808a 0x16544a044b58a46 0x126c4b28acc8a37 0xa7414845958c26) (w 0xb34169429d8592 0x2a7448a42c98da6 0x1e4623d85f50da7 0x21243bd82b70331)) (q (w 0x2772424c58d0b36 0x205c19049158482 0xfde2c583f6902f 0x1eea4a0c5f51399) (w 0x1c449647bb87b2 0x7ac493492d93ea 0x2fdc192842f084e 0x7ae2e685cb02b2)))) (q (q (q (w 0x176a493c45b12a1 0x3f406a42098412 0x3562d585b70542 0x177a2dfc5bf0841) (w 0x7a413645df85e6 0x121c30487a0939b 0xb943e38877182e 0x28fe2028ac48f43)) (q (w 0x176a002c0b10009 0xcc13f45458a8a 0x16dc3e4403384fa 0x2ce0598a7c9483) (w 0x3172521c47918d1 0xcc599439d873a 0x29360198aac948f 0xe00180990fa1))) (q (q (w 0x195204cc2f70411 0x22b2104c6d90c32 0x1f6444a42f781a6 0xda423184650cbe) (w 0xe52231c53b105e 0xe2e1c5854308ca 0x1aea1cac01907d1 0x108c3b04655844e)) (q (w 0x1f4609688c88ec3 0x23841368a3d0d65 0x81244ac1e705b2 0x303c26e48ad85e2) (w 0x64c10448c989b2 0x3ac0008058949f 0x249c32f88168003 0x1b2a075c15b12ca))))) (q (q (q (q (w 0x5e436541d983b2 0x2ec132827682f3 0x200e4018a98902f 0x282a52bc0c715ed) (w 0x30e42b44a6381fa 0x17e02f86ca94d3 0x112e22583c31581 0x1612518c0c91461)) (q (w 0x75436545238a46 0xfcc2cc887e83ab 0x121c44f44838906 0x21fe50483648b0b) (w 0x2c12100c20104f9 0x16bc4514a6b854a 0x8a432648a38b72 0x24ec190832505da))) (q (q (w 0x1d56202875494db 0xe4e5b083930d21 0xcc04ec0150139 0x67c2b4469184fe) (w 0x29c614f82610526 0x10a62148431058d 0x54c0f0807d0365 0x29ce18b84870d9a)) (q (w 0x24c2f283c70c15 0x15a40408217041a 0x103428742179092 0x12243c681429093) (w 0x29de44486b48287 0x1dea01fc261007d 0xfe130803f053e 0x1dc1e982170e35)))) (q (q (q (w 0x29cc1b28727035e 0x28641c6885d144a 0x98401f86a3062e 0x55408685b10636) (w 0x29c201fca7702b2 0x23c210bc3170b62 0x27e420548f1953a 0x2d5c36f84a506e6)) (q (w 0x157c2b446df86ca 0x157e23d89d30dbe 0x2a940c783590755 0x87c415806f0276) (w 0x11ec2f085690112 0x1bc605856880df 0x1e44418855f0636 0x14c2037c10d08f6))) (q (q (w 0xce45548385110a 0x1e40688a030816 0xdcc036802886b3 0x3442828359078a) (w 0xf4c34f402980f2 0x9d4014406d8d42 0x1bc1b28b5705be 0x20c410b8aa70512)) (q (w 0x41407f800d0f22 0x1c3423d85b10212 0x29dc0868159007e 0x27e40364029862e) (w 0x614410813b1932 0x8542c6887302a2 0x21ec4d889b71026 0x3406880290526)))))) (q (q (q (q (q (w 0x42408280ff042e 0x16c4130847b062e 0x5540ac803f0e1a 0x6ac464402994ee) (w 0x111c2b48aa90a0e 0x1c743f88aa504b2 0x16c41e988530d4a 0x22f4046831b0186)) (q (w 0xc5c011847b132a 0x21c454b403f84c2 0x96439084470ad2 0x1a9c1e987f1154a) (w 0x8c45e803f08f6 0x265418b808d04c2 0x2a9c38a831b08f6 0x3435a81550e16))) (q (q (w 0xc5c011810901fe 0xfe014826101ea 0x504496883f079d 0xccc14d87370b82) (w 0x1c6c299814310a6 0x6bc068873907a6 0x1ccc39389af00e2 0xc6c0aa81590d46)) (q (w 0xfc18b81090186 0x24b4424406f8052 0x14cc38a88530d82 0xf4c34c86b7000e) (w 0x3445e8b6b02b6 0x3fc03786bd0d72 0x98413c83170046 0x42401480c30baa)))) (q (q (q (w 0x15a2011c889007e 0x8c01fc261182e 0x162c44040238052 0x272c01d830d052e) (w 0x282c2b4402984c2 0x32c08f801b1402 0x32037c0f50542 0x31c08f80290f26)) (q (w 0xa603780f50542 0xc4c4108105132d 0x15a440d83eb1402 0x1be2c584470332) (w 0x2a94038801b17b1 0xf4c0aa800d0d3e 0x3fc08280290d6a 0x7c64d806c80f3))) (q (q (w 0x1ae400681550036 0xa408280ff00f2 0x177418e81c280f3 0x1b2c22b818909de) (w 0x2363cb88870522 0xc34046885f00f1 0x220438a856902ba 0x162c1308b9d1402)) (q (w 0x16d44e885930842 0x16dc011806f1392 0x4d41e28ae880f3 0xec650814b06ca) (w 0x1f42c98421051e 0xa4416f830c8077 0x1ad40aa806d0076 0x1e406889af117a))))) (q (q (q (q (w 0xee01485b700de 0x15a442989770e59 0x2e7403887290e2a 0x1be13080d110f2) (w 0x26bc03cc87d0ad1 0x1be38483d300de 0x11bc2518b9d0c09 0xf241b28b570816)) (q (w 0x1b403783bf078a 0xa435a81550076 0x712036c31b0046 0x3400f808f1072) (w 0x1ac0c48215041a 0x29c414986cb129a 0x216c189815d020a 0x15a440d82770f92))) (q (q (w 0x1ad403685ab0332 0x1ae01d802904c2 0x1ac036c10900f1 0x564351403b8076) (w 0x56c35d406b8d32 0x16dc036406f82aa 0x8340c2808e80db 0x16ac2b489f70102)) (q (w 0xc3414983d30e36 0x34443c82df00e2 0x1e61308079135e 0xf4c0138a550e35) (w 0x162c4d780d11402 0xa44106841c804f 0x1ee41868569030a 0x984068887905be)))) (q (q (q (w 0x272c20e408d8b16 0x206c1218313001a 0x118c38d87370ad2 0x2342da873507a6) (w 0x1e40d78739004e 0x1ad40ac87270e76 0xa4037806b00da 0x15a2046c0230076)) (q (w 0x9c0468c6f14b6 0x6bc39c80790b6a 0x1b435a81590e4e 0xa401d806f00d6) (w 0x145c1b684ae804f 0x1b601486b48077 0x3443668075027d 0x10ec098800d0116))) (q (q (w 0x1e623a88cb0212 0x26240408b4f0ce5 0xf2416f8569061a 0x544143814c8117) (w 0x1b40aa869c811b 0x23e4387408b8116 0x1d0a068cb370c32 0x4d63a7874d11d6)) (q (w 0x7b418f83db01a2 0x5843a041418392 0x5041ed85cb01a2 0x1c2c09a831f0392) (w 0xce42bd800d0056 0x88402583eb065e 0x28dc0a280930122 0x12940fe836500ee))))))) (q (q (q (q (q (q (w 0x206c0cc85ab0d96 0x1b411384471486 0x8c5ce86051866 0x22c013829f0636) (w 0x11bc03e808c8123 0xf341b2800d0262 0x206c5218091078a 0x22c30284470332)) (q (w 0xc6c0118b9d004e 0x23403e80788123 0x1e6098846f1506 0x12a41e284e90815) (w 0x1e65ab807906ca 0x20c521813b0119 0x1814014807908f2 0xc6c5ce808b0046))) (q (q (w 0x55434e8091004e 0x1b40ac870d00da 0x1ba400385788047 0xa62088950804f) (w 0x1b649189271289 0x1aa03cc48513cd 0x165c145406b80de 0x22e2d7836280df)) (q (w 0x1e4a046c5f508ed 0x34c287409181fe 0x3461af841a8127 0x191207fc5ab0dad) (w 0x15444004135880a 0x50e2fa855c8283 0x266a0a2c5af1199 0x150440641518fba)))) (q (q (q (w 0x6162d684d482c3 0x18520e2c3470715 0x91436541ed8656 0x83612386ca83fb) (w 0x1b2a10ac2490d95 0x5c4365417382e6 0x85e11c86ca82e3 0x1b2a11cc2510d95)) (q (w 0x13fc365424384a6 0x91e27d86ca848b 0x1b2a124c4fd0d95 0xaa436542518546) (w 0x95612a86ca84a7 0x1b2a11ec23d0d95 0x72c365423b8476 0x19e03386ca8397))) (q (q (w 0x1b2a032c0650d95 0x174365406380c6 0x5de0bb86ca80bb 0x1b2a12cc2a70d95) (w 0x67c3654275853e 0x6860d086ca833f 0x1b2a0d3c1a70d95 0x5ec36541a5834a)) (q (w 0x7360e686ca82f7 0x1b2a0d1c1a30d95 0x74436542878556 0x73e0e786ca83a3) (w 0x1b2a0ebc1d70d95 0x6dc0d841d383a6 0x6ce0db81b28363 0xad20c1c1b70305))))) (q (q (q (q (w 0x6dc2824289836e 0x1a60db80688517 0xaca147c1b7056d 0x6dc157429f836e) (w 0x16a40bc84be836f 0x12e40fb81828547 0x90c0eb41f7897e 0xaa60d284dc854f)) (q (w 0x17dc1218bb50f0d 0xabe04d88b28557 0xaa20d8c2130361 0x67c41d42138b6a) (w 0x94408483030522 0x14e424885d88553 0xad65508b5e8567 0x169c26042b782aa))) (q (q (w 0xd661668208868f 0x186449c81dd0b99 0x1b64343826f0152 0x6321afc2c9059a) (w 0x323c08b418d91ea 0x9240e94117815a 0x19f20e9c255034a 0x19f200dc01b039a)) (q (w 0xa9a0e6c25900ca 0x96457042a784a2 0x156c4b643638b6e 0xf5c30c436d8632) (w 0x123c4b38632870b 0x7921c5c42f08c2 0xa421dfc215047a 0x9ba107c19f041e)))) (q (q (q (w 0x207c3b843c5800a 0x3dc2d7848702a6 0x39619c80e4879b 0xf3e0d2825110c1) (w 0x6ca205c239012d 0x1edc2f3441180fa 0x172c397441b8bd2 0x2f605e8b84883b)) (q (w 0x2f2210c0651525 0x272c00640bd81de 0x743d3443b988e 0x1b740648adb0252) (w 0xd1a237c407054a 0x241c14844779552 0x11e60d28cb501b2 0x12a6623805f0019))) (q (q (w 0x5b225cc0070e11 0x5ec0e844c1802a 0x13760b981ce89ab 0x13a60d1810b0521) (w 0xbee4dd82fb07cd 0x6ca27dc1a506c5 0xcdc1f240438086 0x5dc4dc44fd88a2)) (q (w 0x3e40d18a2289ff 0x141e4cf83fc8a0b 0x91c255817b1021 0x145e19e83e88a1f) (w 0xfe4298c81f02a5 0x157619e88688a83 0x48409381b70195 0xf601e83fc8197)))))) (q (q (q (q (q (w 0xf200ec01d0729 0x6940e6403d8072 0x9940bc8276839b 0x262d582870012) (w 0x2af2132c61f0e71 0x48c093839580be 0x7640da81d487fb 0xa5c0f781d6836b)) (q (w 0x5e44ef41d98522 0x195c1008bba83df 0x2d14019831f174a 0x9240eb420185de) (w 0x19426e455f834a 0x9a43e5800d03fa 0x14140d285910b3a 0xd7226ecbb5079e))) (q (q (w 0x1206288826d0902 0x6940f081e30fd9 0x16b426e83cf0a0a 0x15f42f241e3860a) (w 0xdc433f44dd8aee 0x15de01188c68a0b 0x7522bec05d12f5 0xbcc2a241d983b2)) (q (w 0x164e22f80e08a8b 0x1cec37e85850e69 0x16bc16d45858e6e 0x1ce426d81ae85b7) (w 0x1f0c1ba88c48b83 0x16942dc85250ba6 0x2b8c5e486ea86eb 0x23644e382e90e6a)))) (q (q (q (w 0x11f62dc81af08fa 0x11f41b28c4311c5 0x6bc45585b90b82 0x110451041af8e72) (w 0x1534451447d9156 0x6b41a982c28a4b 0x15ec228834c835b 0x1706488889e8587)) (q (w 0x21b427c851f1869 0x9240d08c008a3f 0x17862d7877e8ba7 0x179612281790979) (w 0x16bc23983911425 0x15ec29085e48bcf 0x1fd40f985608c2b 0xc2c1f741f38a9a))) (q (q (w 0x4d63aa813506ca 0x14bc0bf833b10e9 0xf9c1bd898482ff 0x2ed4196433b816e) (w 0x161c2918a0c865b 0x12921f7c3bd0aa6 0x129a21bc43708da 0x11454d446d880e)) (q (w 0x28340bf800d0216 0x166c0a185290aca 0x11cc41b89bf0016 0x25041b283c30b62) (w 0x128a005c41f060a 0x101c23684cd0fe6 0x1a0c4278364808b 0x104220fc4010b9e))))) (q (q (q (q (w 0x108425444118102 0x2f620380bd054a 0xd92236c6831699 0x112e42788510896) (w 0x11602284cd08d9 0x5043ed446d880e 0x12ac12485510342 0x2f020a0c2431076)) (q (w 0x19400644a5890e 0x16e425244a980be 0x12a2291c6e50c16 0x1dec093852f84d2) (w 0x1024013825901ea 0x1f22013c60b0a46 0xea205dc0ef0176 0x10262d88487062e))) (q (q (w 0x103c2d8848707f5 0x158637285238212 0x1e92013c5d1004e 0x42e13a81a30216) (w 0x76e243831703b5 0x9e2e886e5004e 0xea42b2c2e90789 0x16bc1f680f7090e)) (q (w 0x187e01387090b72 0x1c52322c2e90009 0xba41e64673934e 0x19cc136826f0d22) (w 0x1c34013861f021a 0x19c52b40278ba2 0x1c4c1438a1b0d3a 0x9c38483d30e16)))) (q (q (q (w 0x1ad2013c70d0dee 0x9c384861f8ea6 0x19f632e8310804f 0x1c240138b9d0ce5) (w 0x18e434040278e1a 0x30f4372468182da 0xf4c30b870a8d07 0xd92013c0270ce6)) (q (w 0x1d4c361461786ea 0x15cc4794687934e 0x12d42cc81450622 0x91424382a30bca) (w 0x9e01387088547 0x2eb451e8b1b0f81 0x9b43ce832105d6 0x9e013870c896b))) (q (q (w 0x17c41608c430d25 0x29c50842c18b72 0x1da4254840504de 0x9c30f83d30e16) (w 0x214083814c8ae7 0x17962b488bd026e 0x11cc0a9881f1535 0xa6c0318c988d27)) (q (w 0x232c2398107001a 0x2794006429b8d26 0xa1c07b867110aa 0x11cc24687770ed2) (w 0xb7c18846718e16 0x1ec434e829b0d47 0x1bdc2b986710d6a 0x9c1e9870b0e26)))))))) (q (q (q (q (q (q (q (w 0x112448d429b8e12 0x19c63408a388893 0xa6c340c4db0e29 0xef450745738ae6) (w 0x9140bc858906ca 0x1d8404645898bea 0x16fc1b283bd0aa6 0x16fe23985f5153a)) (q (w 0xa6c2fa8145042a 0xf4c3858573004e 0x516544891a804f 0x16bc23985f50891) (w 0x9e0138708842b 0x9c14dc30b0799 0x112646d8714879b 0x9c1e6861f16d1))) (q (q (w 0x7c612881f0804f 0x76a013c0270e11 0x9c27243cd8bf2 0x8d460e40278e12) (w 0x1a964d386f28ae7 0x452353c189039d 0x22ac544465b8cb6 0x1b5e30581da8d97)) (q (w 0x9bc175822d1625 0x20545ed8b2911de 0x19c4136422d82b2 0x5643ce826f015a) (w 0x1c5455385788ce3 0x1b7e1c68b868db3 0x26843ce849114a1 0x9bc13680151242)))) (q (q (q (w 0x2eb41a584c88e9b 0xd2e5948aa105d6 0x2ca41a584b1046d 0xf442b84237864a) (w 0x87a1a5cb03030e 0x1d5c11b4085810a 0x8de0ac890f0062 0xa36146837f039d)) (q (w 0x46a1e8c3d30e4d 0x1f1a028c11500a2 0x1c5424384b186da 0x13943868027134e) (w 0x22540198ab88993 0x12f4010864f03ce 0x29c055815d03f6 0xb045ab826f04da))) (q (q (w 0x12b426485ad0d62 0x13242f08027048e 0x9c255824707e6 0x1b0c5d087c68043) (w 0x11cc58786bd10a6 0x132401380210e26 0x861e9870b0ea6 0x1d4c2398a3f0d69)) (q (w 0xf4c38584c90042 0xb0632d86488043 0xd940a7817f1325 0x2444199838d0fae) (w 0xa0413e80d905d2 0x228a0bfc5d50de6 0x9c2a687150bde 0x1a221c6c0210b7a))))) (q (q (q (q (w 0x149225ec1a50eb2 0x159c2ea87051232 0x12a41df855e8993 0x2acc51d80ef061e) (w 0x9240d2875904b2 0xe34272430f8a9a 0x7cc1f98b7e871b 0x17d423989c70b32)) (q (w 0xe3427283f38456 0x8601380210492 0x16b426c81a11075 0x11262248020871b) (w 0x12ac1c6855b1075 0x214c387438d848e 0xe342b8c7130a4b 0xe3601080270892))) (q (q (w 0x1392224c9990e29 0x3b4254438d871a 0x9ba094c1230252 0x120c1b2465b944e) (w 0x120e2a685f70bc6 0x30bc28488ed0e29 0x1534124870d0b02 0x9c1c682430bee)) (q (w 0x17e409a438d8042 0x841c684e50c3e 0x4d65cf8021804e 0x28121c6c26109f5) (w 0x16a425d84bf06fa 0xdf6255824702f2 0x5e42d487e50975 0x178c1b244bf8956)))) (q (q (q (w 0x13ee45585ef06ea 0x297c0f2826304ed 0x6f40bc85a90ba6 0x25a0dec2490956) (w 0x12fa03ac075041a 0x1fa42e44263848e 0x840138263085a 0x4d63868135085a)) (q (w 0x2a5a131c5ad129d 0x12fe2d685d30b32 0x8424385d38ad2 0x75a09ac027026a) (w 0x8f6124823d0342 0x120a09ac13509c9 0x17dc2a682491052 0x27fc0a244838486))) (q (q (w 0x11cc2d685f10b4a 0x1740838b7a828b 0x1c522f1c353034e 0x8409a85f1828a) (w 0xdf4013461f804e 0x9c0a2861f0ae2 0xf4c38581350042 0x17d44958616828b)) (q (w 0x16240e581bc86fb 0x6f611585ad15ba 0x7cc1df82bd1729 0x15fc1b283c31052) (w 0x8ac2fa837d037a 0x16b40a2854d0492 0x8609a8021004e 0x2d434882cb0c4d)))))) (q (q (q (q (q (w 0x843844027802a 0x9bc28584c08043 0x1e7431e85cb04da 0x9a09ac1590ee6) (w 0x1d340b480038006 0x69453581e2804f 0x2dc43094145860a 0x1ebc41141698c82)) (q (w 0x69e0c481a70502 0x2f3c08c84910b99 0xa041038aad165e 0x12f20dec0ad0152) (w 0x9ba0e5c2490a9a 0x28f2013c26d004e 0x7ce13681e390a6 0x228413183bf0fa9))) (q (q (w 0x15342d6847b103a 0x81e2fa822b0492 0xc64040823b043d 0x5a2115c55b0342) (w 0x464007864910ae 0x5545508bdb0a8e 0x30b4569416981c6 0x1ba0f0c1e1062a)) (q (w 0xa443c488f30372 0x16e425286e480df 0x78403741b98ac2 0x6e60dc84e480df) (w 0x76c1e842638ce6 0x6e430582630dd6 0x3641d441b98636 0x2b8c540826385d2)))) (q (q (q (w 0x16bc24387110b72 0x2d0215ec0210372 0x2a0457280d90096 0x1d4c15e86db0436) (w 0xc6c13c81b70462 0x98a10dc0210372 0x2b8c54085af090e 0x8410d87450e5a)) (q (w 0x86e1e985b90372 0x98e540896b11bd 0x86c33942bd8b5e 0x2b945f48a268437) (w 0x2a04118826f01b2 0x6dc10d87350e6e 0x8418d81b904f2 0x6e446d86f68373))) (q (q (w 0xb2e46d87008437 0x86e1e9821b0e15 0x17aa037c59b00dd 0x13440a98c630822) (w 0x19ca1bec1090812 0xa6c32d421b8436 0x6e410d86fd07a2 0x86e18b837c8373)) (q (w 0x6e4372802108e6 0xba406c86928537 0x6e414d8ae31502 0x6e627287110042) (w 0x1944137429b8962 0x1c5418d829a86fb 0x1bda14dc4870b7a 0x1c5414d81b91332))))) (q (q (q (q (w 0x1de214dc70d134e 0x2c3c0dc4185830a 0x166c0c243c38536 0x1b940c2c95d0212) (w 0xc6c1478b1f05d2 0x1b8a1e8c02108e6 0x1bda204c29f1122 0x6e41e88409079a)) (q (w 0x6e61e180210536 0xf3630c8baf0501 0x2ac1758bad0316 0x8c41378b1f11c2) (w 0x8427b81b916ee 0xf4444886f687a3 0xf0c0dc8279053e 0x1394389829b0042))) (q (q (w 0x2c7c17483a88373 0x842d7848701ee 0x1f0a14dc7150b72 0xa6c5b4848706da) (w 0x2da437b81b90e2a 0x167c0f2429b8372 0xf460dc8b9c8787 0x1b0a204c9110bd1)) (q (w 0x8c41e8873911de 0x1b5214dc29b0042 0x269c38a829b0372 0xf462f0829b8e1a) (w 0x1b92208c30b0835 0x8414d84730436 0x1b94084803e8837 0x1c4201fc1b90836)))) (q (q (q (w 0xfc23985af04c6 0x98e14d802109ee 0x21cc0d681810019 0xb7c2b485e5152e) (w 0x17c413141819196 0x14920d6c29b0372 0x6e40d684730302 0xf4414482630536)) (q (w 0xfe010803f04f2 0xfc2fc82df0821 0xa6c13184730b5e 0xfe27287130372) (w 0x1b5a0c0c3d30e59 0x26c05a41ad8b8e 0x9bc5d68b730c56 0x26e11887d9163e))) (q (q (w 0x10ea01fc03f0e11 0xb243b940b590aa 0x2a3400886208373 0x64457f877d15ca) (w 0x1652131c4f70462 0x2a34008815b076e 0x2bfc3be8ae504c6 0x98e27b82310322)) (q (w 0x2a1a14dc23111dd 0x62a164c05316e6 0xf463ec82eb07b6 0x2eb41e88a8d0799) (w 0x13dc11882c90fb2 0x1c52164c0e304fe 0xe0c38a43cd91f6 0xf46010803f10ca))))))) (q (q (q (q (q (q (w 0x1c52208c8d50e29 0x1044374841b987a 0x269c1e982e9007e 0x30c39944118e1a) (w 0x10ee27784f50e6a 0x1d42252cb690dc5 0xf5c31644b181fa 0x2e2c5728a81005a)) (q (w 0x130646a8746897b 0xddc0bf8521187d 0x2b7427c83650b1a 0x146c44180a30ada) (w 0x24443a088090666 0x12f4260854d0706 0xba401f80210baa 0xfb4208831b04f2))) (q (q (w 0x2ac0c5417f8b5e 0x2e2c33787cd1596 0x5645ba82c08157 0x84055817f0162) (w 0x2ae20882ef05d6 0x240445583750c7d 0x2ac38a85af0bde 0x269c174803f07a2)) (q (w 0x230c19880348157 0x57c02b40358322 0xbbc1758a81097a 0x13bc0c881c30022) (w 0xf3438a8b9d15ca 0x84174803f07a6 0x464d380ab0822 0x246441a88d70e09)))) (q (q (q (w 0x1c2c17485670baa 0x4402bc03f07a6 0x23b419a83e08023 0x269c00840ab885a) (w 0x172c218867e8023 0x44386417f8b9a 0x16bc23988f08023 0x2a0c5c9410bea)) (q (w 0x843798705049a 0xfa005c03f0bea 0xf4c174870b0316 0xfcc43240118022) (w 0x16bc239889a8317 0x4418f41c38bea 0x4601f88350dee 0x1c12126c8ff0dd9))) (q (q (w 0x6c2160c6f3060a 0x1ce20d8cadd0ada 0x1d1a0d7c1af0bde 0xb2e0108ae30596) (w 0x15343de85c10991 0x175448c85af0596 0xb2e243803f0ace 0x461e980110e15)) (q (w 0xb2e1e982cb0e15 0x70c2f4854d0015 0x11cc01f85f51202 0x70e16d86f68017) (w 0xfc0e182c10015 0x1bac23e86a48017 0x24044058a208387 0xfc20d81c28583))))) (q (q (q (q (w 0x30f43a041c38b7a 0xb6c33a802085b7 0xfc340803f0dca 0x12c429142db8386) (w 0x1bac47183170b5e 0x70c01082db134e 0x264a0e1c3d30e16 0xdf40a789ab0056)) (q (w 0x192448886a90d0e 0xbac18e80d90582 0x17545718a8105d2 0x8a4111822f007e) (w 0xc6c13c81b70022 0x11f43a342238042 0xfc340803f0446 0xaf624382bc8447))) (q (q (w 0x1cf426086450cdd 0x841e9803f057a 0xfc1118681057b 0x29c52486b88447) (w 0x2a04137875301b2 0xc6c1e98279036e 0x1cac38a8021173a 0x70c01f81af0446)) (q (w 0xb2a0d7c3d30042 0x15e0d781c300ae 0x5fa01ac7a30069 0x2b8c37e822905d6) (w 0x1c9c41a8035032a 0xf4c02b89a70e6a 0x70c008803f0ace 0x9b426d40358042)))) (q (q (q (w 0x15e1e987470e56 0x4427781c1134e 0xd43868021007e 0x1c54341803e806b) (w 0x13ec1748b4482ff 0x1c542a685ad0706 0x840bf8035007e 0x171433a880e832b)) (q (w 0x6541e687150362 0xf4c01a84c5007e 0x656010817f04f2 0x1c2c17483830811) (w 0x17540ca89190596 0xfc01a854d0ace 0x1c344d3817f07a6 0x1bcc63086ec806b))) (q (q (w 0x28844e286a882ff 0x8841f78b5708e6 0x44010822f0bea 0x50e01a803f0286) (w 0x17d40a1824d0e81 0xd42d7817f08e6 0x13e43a04143807e 0x50c2a683f308ce)) (q (w 0xf4c3858035007e 0x19d44a187148287 0x50c010803f0dca 0x1c520a1c03508e6) (w 0x1b620bfc54d08ce 0x1c2a0a1c0350286 0x50c01a83d30016 0x288415e85a48017)))))) (q (q (q (q (q (w 0xd401f86cb042a 0xd40bf87150016 0xfcc02b400b807e 0x2c27184ef0382) (w 0x440108035007e 0x16fa005c3d30e16 0x2c01f80110442 0x2e38484e5006a)) (q (w 0x4617782eb0889 0x860ac835f11dd 0x21fa01ac0f50dbd 0x1b4a02bc92d00c2) (w 0x1862d885f5062e 0x9b20a1c30b13a5 0x1dac005417f8d22 0x1c4411686b4832b))) (q (q (w 0x1bdc0d7c7130e1a 0x182c5ce81950dca 0x5fe0bf826e8363 0x70602e80630019) (w 0x24120e1c20d11cd 0x11a43f483870af6 0x127424d856b0846 0x1c4c1f6800b0baa)) (q (w 0x85401488ba842b 0x1f645d6864d0cd6 0xba417585e90a72 0x1c545ed85d5123e) (w 0x5645ce83210e26 0x22c37286b5035e 0x1c3461881950362 0x4241d4408b8dee)))) (q (q (q (w 0x22c2dc85af062e 0x22e243808b0dae 0x244c455843d1239 0x264c09f41af8b5e) (w 0x114403b805d00c6 0x1ad20d8c2551412 0x1dc2be4215832a 0x88e17b8365001a)) (q (w 0x1c42114c76b0d75 0x9bc40a80a9096a 0x8b60ac87150dca 0x87c2f688190fad) (w 0x6242a983c10106 0x9fc140836505d2 0x1ac08782550362 0x2a40568533096a))) (q (q (w 0x1bac39c826f014e 0x2c0d7822d0e6a 0x854086808b0b5e 0x8b619e82a280d7) (w 0x8de63c82370e1d 0xfb42ea83650c2a 0x93600585330ace 0x24c4006822d046d)) (q (w 0xfb42ea88cb049a 0x1b942b3800b0b5e 0x1ac10a808b0e22 0x2b7c35a406b8e1a) (w 0x8de2f98972845b 0x32126c0650f65 0xe7a13cc4a90f66 0x2c62151c06300e2))))) (q (q (q (q (w 0x179c2d782bf0732 0x22e005808b0802 0x95e40f825706ad 0x3406988fd0a49) (w 0x183c12b83ff020e 0x16bc38a878d0616 0x1c4c04582370016 0x1c3c42f88fc846f)) (q (w 0x24c400680d310a6 0x225c38987150c1e 0x22c00585af046e 0x16bc03782948117) (w 0x8ac3e3406f8212 0xaf65e3808a846f 0xdb445281e70005 0x1ac4359826d04de))) (q (q (w 0x182c262800b07be 0x2b43ce81e28583 0x9b4594826f02b2 0x1b9438987150dee) (w 0x6542d7808b0582 0x43c13f42cb857a 0x79c0f182db8642 0x9bc056836d114a)) (q (w 0x1bf4375873904da 0x65416082cb0e6e 0xaf4305808b0b5e 0xba40c4836e83c7) (w 0xffc06c827f0502 0xaf62d78559069e 0x34069833910e1 0x2a5c41d42c18c1e)))) (q (q (q (w 0x1e3429983650582 0x2c160c5af13d2 0x78c372808b057a 0xb2e2fc89c083c7) (w 0x2c30e85330125 0x78c04584010f2a 0xd4c5ea41e38016 0x16bc48183ff1706)) (q (w 0x14cc1b2431d834a 0xc7e06983eb0672 0x321c18f8bc90639 0x2c0f1808b0b46) (w 0x1e2a18ec1e30dae 0x78c045831d069e 0xc141288184863b 0xe040f1808b063a))) (q (q (w 0xd920f1c00b03c6 0x1e34482800d0672 0x16bc4f488cb0a66 0xc7600581e30116) (w 0x18c039820d011d 0x4041d5800d04ba 0x156449881470622 0x25b42d7834f07fe)) (q (w 0x1ce045831d0ab2 0x1ce03981e316d1 0x10041c887950675 0x22c0f180730b56) (w 0x1ac37b40738016 0x1ac41a807280d7 0x9b4001826e80d7 0x21c419940038d66))))))))) (q (q (q (q (q (q (q (q (w 0x11441b980a705d2 0x1bdc2c1826f1652 0xc29983650a52 0x6bc1ef86e5057a) (w 0x1dac2418249098a 0x7940f383bf0016 0x12fc2a685af103a 0x1922001c06b00e6)) (q (w 0xbbc175818911d2 0x57400a82db03a2 0x161435d826d04de 0x7940f380030dd6) (w 0x12fc40e82b1077e 0x153412484830ed6 0x16bc2ea806b098a 0xe00580730ace))) (q (q (w 0x1cc00185d300d5 0x1ae06988fc8007 0xc5c045c5310f15 0x1cc0e580030212) (w 0x17d420f40038006 0xe00580730006 0x1b04358809b0d65 0xba429883fe80e7)) (q (w 0x16bc5408ae301b2 0x23e37287110006 0x1bda04dc5a70a2d 0x65435a81478536) (w 0x1c4c04784490006 0x51c03941af8e1a 0x22740ca81af07be 0xaf416080030016)))) (q (q (q (w 0x1ce047800b0dca 0x1cfa008c0111689 0x3406988fd0cea 0x27a400887030c1e) (w 0xaf403986c10f1a 0x2c04785af0dca 0x1ce38681950006 0x1ba047c22d0015)) (q (w 0x1bdc1188b0105d2 0x1cc56f828f011e 0x1e2a037c0030016 0x239438a40d3868a) (w 0x23a037c07300de 0x1cc3898003028e 0x1c34389806f0892 0x612037c073035a))) (q (q (w 0xc1410d81db0656 0x1be001807300de 0x34066809b1321 0x100c1fd89e301e2) (w 0xc00585af0d6a 0x1b9400886f680e7 0x1bc03988350006 0x1b3432e878a80e7)) (q (w 0x884117869d011f 0x6b656f86b511de 0x6b459482e90309 0x2b7c14786b50dee) (w 0x20d4001800b00e6 0x44114407380de 0x6140d941ad8016 0x1de42cd804703c2))))) (q (q (q (q (w 0xc5c084878b12ba 0x6b43758adf051e 0x1cc00188350dfa 0x1c4a023c00b00de) (w 0x1be0018215028e 0xd9425582c50785 0x134440f80810af6 0x16ac2d783ff02a6)) (q (w 0x11c5b4806e80e7 0x16ac49682f680df 0xffc33e8072828f 0x51c00689e9020e) (w 0x14cc46585af13ea 0x51e17f869c80e7 0x1bc00586f700e6 0x6541f686b5002e))) (q (q (w 0x251a039c003008e 0x16bc037807305aa 0x1bda023c70d008e 0x2272037c0110596) (w 0x11c00184e30316 0x1e5446f871080e7 0x16ac05b83e7130e 0x1b940ca86b500de)) (q (w 0xd1420083910006 0x2c02385af057e 0x11c005838100e6 0x15ec1a64003890e) (w 0x100c3c2837a808f 0x34433d406f8b56 0x16dc4f8407390ca 0xffc1d384e0816f)))) (q (q (q (w 0x3f40d283630b3a 0x2d7a068c34f0b66 0x1f1438a418584e6 0x65624e818b885a) (w 0x1f145da86031365 0x1c5c24684710dee 0x12620d6c7130006 0x65440181ad0316)) (q (w 0x62e38988b106ca 0x54c02489e10dc9 0x341a88087016e 0x2ed42548af7018a) (w 0x11c437b80f70432 0x127424d842308ae 0x12600187171162 0x3dc03a82fd193d))) (q (q (w 0x1c5c22b84710dee 0x2e4a043c0670006 0x126421687151956 0x1241d68803010e) (w 0x22c40c583870cbe 0xc38b88d30e26 0x1b92024c7090d6a 0x115c4aa88b7145a)) (q (w 0x1c5c246810d081e 0x126a043c0d90006 0xb404387e114ce 0x22c4469811b0ffa) (w 0x1c5c38980b10532 0x124016c0030e12 0x12a45758af68093 0x115c24e84230432)))))) (q (q (q (q (q (w 0xd9c23886f7176a 0x102a043c0030e2e 0xeb4401806700ee 0xd9c23886f7010e) (w 0x21e00187170e26 0x25c11c8cab0ded 0xebc03380770cbe 0x21c24d83ad1006)) (q (w 0x1c4c01686b511a6 0xd9c00187090e2e 0x3f408f402d8092 0x3ac0c6404984b2) (w 0x230404a4087924a 0x29c0c240959412 0x25e00187170092 0x1bdc04b898b0dc9))) (q (q (w 0x1c544a984a905ba 0x108c216842b0432 0xc38b8457093a 0x61605c8090816f) (w 0x3a204bc0970952 0x18bc04b86e505e2 0x1ad41f6895512a6 0x25204bc0030e2e)) (q (w 0xed434e806704aa 0x269c38a87c5012e 0x1ad405b83d7075a 0x3a609986f6812f) (w 0x1ad405b848f012e 0x2aac1128324812f 0x282205bc9170936 0xd9434e806704aa)))) (q (q (q (w 0x1f1405b83870762 0x10b438a82dd0dee 0x1ad404b849b0932 0xc38b88d30ace) (w 0xb601687090ea6 0x95450487670129 0x26ac3d68048812b 0x12204bc25900ce)) (q (w 0x9a4254800d018a 0x9642db84e9052a 0x53c09684a88093 0x1b9417883c48317) (w 0xc3403e81c2831b 0x19c07b8049012e 0xfb40ad869d031a 0x12600187170d6a))) (q (q (w 0x25e37b842d05f1 0xb402486f70266 0x1c5a016c7090ea6 0x69457c40498006) (w 0x1b9415486f68267 0x65624286cc831b 0x20424283cb0cf1 0x20143e386cd0306)) (q (w 0x142440184bb0b42 0x8c429d84ed140e 0x1ad437287130e22 0x123401685a10516) (w 0xc4c09d84188307 0x1e2c40f8153029a 0x3f43e28365090a 0x166462186c10de2))))) (q (q (q (q (w 0xab424280d28277 0x1c443e2853b06ca 0x1664621813b0dca 0xc6c304802d0306) (w 0x1c4a069c48d0006 0x5644698a6d119e 0x34e024802d01a6 0x14b43e2819506c9)) (q (w 0x34c5c9413b8a56 0xb44c889a70e2a 0x18c42eb857281a7 0xb94366415397a6) (w 0x4ec3d08441090a 0x123437b81530d3a 0xb408482dd0e26 0x12406986e50ce6))) (q (q (w 0x4ee1eb862081a7 0x4ec26981590411 0x1f3c0a981c9005e 0x2e4c05981650462) (w 0x1c4c38785710e2a 0x2ce016804901a6 0x121409c880706c9 0xc4c04086cd0296)) (q (w 0x1f1408487c705ca 0x20642428c3a81a7 0x20e08483c10106 0x11842488a6d09bd) (w 0x126c1d880b68273 0x34c34e40b782b6 0xb7437b8139016e 0x159c21684250e2a)))) (q (q (q (w 0xd7205bc0030e2e 0x56c536849d076a 0x56c24c845b08c2 0x269c38a80d30d3a) (w 0x34e05b80030e2e 0x34c37b8a1f0221 0xb405986e5016e 0x115403b89a281a7)) (q (w 0x2ac041871506ca 0x1a741978109142e 0xf840af816502c6 0x103c05887f900aa) (w 0x16dc05b80d30d6a 0x159c016848d0dca 0x1e6c04b40ab8166 0x3a204bc0030e2e))) (q (q (w 0xc38b80970f36 0x19fa04bc02d0156 0x1c22055cb770cea 0x20c11140b3812e) (w 0x12ea05bc81b04aa 0x12143b740d3848e 0xee412b83f881d3 0x23e23f808e8223)) (q (w 0x11d454e8bf306c9 0x17d44ea41398bf6 0x219c034408d811a 0x52e11d8bca8277) (w 0x54e46e88fd0019 0x53e09687dd029d 0x91c255897102a5 0x406080814e82bf))))))) (q (q (q (q (q (q (w 0x16cc4f4850f0019 0x1c4031823e829f 0x4b40a8813e80c7 0x16cc4f440c18182) (w 0x4ce128813282a3 0xd3c006821109a9 0x84c4b888bf09b2 0x91c2db84ab034a)) (q (w 0x1014300844a8307 0x6b611d87c6832b 0xb9436684850446 0x2da0d7c5a30f8a) (w 0xd9205bc5a30f8a 0x11d436641b38586 0x49c1ca8a748387 0x33404d41c981ee))) (q (q (w 0x48c05c84a88137 0x24f441d40cd824e 0x22a093c4ab09f2 0x1e4006408b8212) (w 0x11d4174854080f3 0x3407d89da8397 0x21342e7851c83b7 0x93c43b41e18d9e)) (q (w 0x193a047c47f011e 0xcf41a381f5003e 0x169c46e800d03f6 0x78e2c683e6803f) (w 0x34e25585a701a5 0x91c26c41e58a12 0x26020fdc4ab034a 0x55c026420987b6)))) (q (q (q (w 0x111c299808c809b 0x170c0fc82e6811b 0x172a0fcc7ff087e 0x3082106c5cd0c8e) (w 0xe946134211834a 0x85c41d42138f6a 0x166410e42158fbe 0x1ea10cc5ad152e)) (q (w 0x4b41f5813f05b2 0x4fe254811e80f7 0x76210dc25908f1 0x9240d282970a5e) (w 0x4fa0ecc2590b6a 0x32412c80f51036 0x62e0c581208447 0x9645fe8395188d))) (q (q (w 0x3bc2544225880e 0x18623d806081df 0x206c00681a3096d 0x8b621385cc8453) (w 0x2a2a11cc0630451 0x4a211fc42f07b6 0x7942e541298192 0x192459988e883cb)) (q (w 0x1e3c47a8a46848f 0x93e0ac82f10f56 0x9fc09588b70c69 0x2de417a82bb08b6) (w 0x9bc054826d002a 0x18dc20a83dc8257 0x11842ec425782da 0x16d40fd425d8a7e))))) (q (q (q (q (w 0x9ce301821483f7 0x11120d7c81b035d 0x25c392428b8256 0xaa604b87208533) (w 0x2040d582b3043d 0x206181883b0b9a 0x1d1a11cc2510471 0x209c46e42ad8db6)) (q (w 0x2ba446e42b1911e 0xaee0cf82928567 0x50a0f8c5b103e1 0x100415841438bf2) (w 0xaf603889ac8563 0x2a9403a864f0fce 0xb0623d822b0382 0x7741b886c70d09))) (q (q (w 0x1f1409c41dd8b96 0x1caa161c44d0273 0x1cc2162c7490006 0x2c392873b012e) (w 0x1ba400186f48597 0x25c42ce817485ab 0x94415381d10036 0x6e0d282490486)) (q (w 0xbc446880331775 0x11d4522814e82eb 0xc39742d98802 0x25c38f42db8e9e) (w 0xbbe04b872285cf 0x2b4054849504ad 0x16ec137826d0b9a 0x406080800c84af)))) (q (q (q (w 0x1ac0fb80e902a2 0x12ac27c85a70f1a 0x180420f41518146 0x211a17ec6f705f3) (w 0xc37d43118c02 0x6c398431d8e0e 0x1cea00dc24903fe 0x7b20ffc7270006)) (q (w 0x11ec04641418282 0x74e0e081d2811b 0x7b608482e50421 0x12172c5fd0a3d) (w 0x27344fe431f85e2 0xcbe2a189688657 0x9b4019831f0139 0xc7e178896f04de))) (q (q (w 0x1f1c0068313132d 0x1ae40d845300d6 0x45213eca4d04f9 0xedc4be43138966) (w 0x211ac2350fc2 0x608a811b0626 0x1b9438881fb0e1d 0x6bc34e41fb8a72)) (q (w 0x6be38a87090dca 0x15aa189c4710bb1 0x7ec18983b3163a 0x6843e386f283f7) (w 0x6b442c4331834a 0x1ba439786a10f8e 0x14e43888331035e 0x6b42ff8312835b)))))) (q (q (q (q (q (w 0x8d400080b103f6 0x22d465586230c36 0xac4386400182b2 0x1c2c0d6c7090dca) (w 0xbc413e41fb93b2 0x40fd871084fb 0x2b4054827d0162 0x8dc350400184de)) (q (w 0x7ee38b80031436 0xfc001868d0e4d 0x159c01fc1fb0e2e 0xc39441fb858a) (w 0x7ec16d42378e86 0xbcc5f140018002 0xb1401f82da83f7 0x159c329800103f6))) (q (q (w 0xfe024870a8003 0x92438a81ed0dc9 0x1c4c388870b03db 0x2e2409c41fb916a) (w 0x1c2c38987150e1a 0xfc329800103f6 0x1b9440d815e8003 0x93a0afc98b114e)) (q (w 0x57c38941fb8256 0x1c5401681ed08a6 0x432981fb02b2 0x1d4c0d6415f8e22) (w 0xb7437b84f102ea 0x5d409c871282eb 0x4e638a870d1712 0x19840c4845712ad)))) (q (q (q (w 0x4e20bac2f10f56 0x1c5c000871102be 0xab2000c70b0006 0x41f6813984d6) (w 0x1c5c1958b928003 0x4cc37b415f8006 0x39400641338dca 0x1644134802d089e)) (q (w 0x121450e870d06ca 0x42418681c30f8a 0x2a8434e85e30d9a 0x1fec37281e70266) (w 0x1c54000871102be 0x1e6c5c940018272 0x39600080030e2e 0xa3c37281091915))) (q (q (w 0x1c44072800105ba 0xf6c1ac40018e2a 0x409c40e582b2 0x4ce1e984b88003) (w 0xc0ac898b0e2d 0x13ac11a81ae8273 0x45c9813902b2 0x24c4006415f87be)) (q (w 0x3a62bd88fd01d2 0x1c3c01886190569 0x1f141f5869d01d2 0x16dc2298091016e) (w 0x29c2d186e50e26 0x56413780a9015a 0x45c9815f0272 0x2460018717005a))))) (q (q (q (q (w 0x24604883550ba1 0x9b40f482eb1629 0x56413783250642 0x8ec41640b78cae) (w 0x4e600589c881d3 0x57e27784d3149d 0x1b94387810900d5 0x13bc0af81650166)) (q (w 0x2bf40ac831b051e 0x1ae0488b930002 0x2e4c03580e50e15 0x231c396406b8122) (w 0x1c16a8731187a 0x5640248139016e 0x45c9809100d6 0x1c3444787088003))) (q (q (w 0x1d4c000826f014e 0x1ae25c870a8003 0x8a2000c0010ea6 0x438a409184a2) (w 0x5841c585c88003 0x2de2ed85dd1172 0x40209cc85304ad 0x24bc1b2806308fe)) (q (w 0x46409c87130362 0x134140869d005e 0xb4123802b01be 0x16ec38587110dee) (w 0x29c00080990256 0xbe13780ad0162 0xbc031c18d0e15 0x214c4eb826c805f)))) (q (q (q (w 0x1f6412e83d90cc6 0x117c13780ad092e 0xe3c53289228133 0x2643dd80df88be) (w 0xb8c530849704de 0x7ac000802f08be 0x26601f802f8002 0x9bc4c780e30379)) (q (w 0x166c605883a8203 0x16b41e785330126 0x1c2438b86e50122 0x4e6388840d0dee) (w 0x146028804d05a5 0xfb41e981010271 0x40178099091a 0x4e600587248203))) (q (q (w 0x9242c18373127d 0x78c3f483330a9a 0x103438b80d307ca 0x57428485c70e22) (w 0x9b42e580a70846 0xba4110826f0b9a 0x40418d8b2911de 0x2641f683d30272)) (q (w 0xbe000848d005e 0x16ec55f8b1504dd 0xbc031803f0256 0x7ac01f40998002) (w 0xd7204cc0010132 0x125c13782d3045a 0x34e2c98b1708be 0x124421783010eb5)))))))) (q (q (q (q (q (q (q (w 0xf6430685cd08ba 0x4060718281032e 0x2eac3b980d900a1 0x24c34e848902ae) (w 0x24411c853304a2 0x103437b87170dca 0x34c09c83ed091a 0xbc04c810107a6)) (q (w 0x10bc2ba40518002 0x124411f83f08123 0xe2424d410187b2 0x374026412b88ba) (w 0x1e7a026c0ad05a6 0x1364b2804d0122 0xb4c06e8c110231 0x10bc21380911516))) (q (q (w 0x37609580a9015a 0x127422c893311ed 0x4ac02680dd0932 0x16ec0b6404d84de) (w 0x1734048863d04da 0x134273826f015a 0x3842dd83a282af 0x134273815708ba)) (q (w 0x43c08085cc809b 0x9bc056804d01c3 0xbc04c800100a2 0x3742738670809b) (w 0x9bc2e68159026a 0x40178099009a 0x1c2416c870e805f 0xbf4384404d8e16)))) (q (q (q (w 0x13204cc70b00a3 0x136388870d10a6 0x26638980990e19 0x2c40178001009a) (w 0x2afc334404d84de 0x2b429d87d900c6 0x134000826f0152 0x9bc058803f0132)) (q (w 0xdc372404d805e 0x18ea031c70d0dee 0x172c0b685110d16 0x173420987d904da) (w 0x9bc05680b110a6 0xc4204cc001005e 0x1bdc12486010282 0x263c174870d0e22))) (q (q (w 0x26438980630b8e 0x266026802f0002 0x16ec17a81170411 0x2b64c780e3157e) (w 0xda4612839b06b9 0x71427582830a76 0x374056806281bb 0x10cc1ad820c815b)) (q (w 0x9bc05882d30cee 0xa040cb85cd0826 0x7c437240dd81c6 0x159c38686f70e2e) (w 0x37403180ad01ba 0xbc000804d0132 0xf643a98432809b 0x172c5f685110cce))))) (q (q (q (q (w 0x4f415940638b9a 0x111c0e08aa50582 0x1b9434e85331036 0xc6c2e387110e2e) (w 0x1c341e981390f62 0x13ac231406380c6 0x193c15e88768133 0x111c0e08aa500ea)) (q (w 0x1a7423d85331036 0x29c2e387170dca 0x26409c826f0e1a 0x1ec418d806307a6) (w 0x45c3ec81f280c7 0x18e031898f01c6 0x844387817b1359 0x1a740f3851903a6))) (q (q (w 0x1b1c40d82b7166e 0x1b943848249040a 0x2bb403187110e26 0xf4c2e685cb06e2) (w 0x81c389407584de 0x1c34056c7110e2e 0xbc026806300ea 0xf6410640758002)) (q (w 0x1c4a06ec3d3038a 0x4e438b8101811a 0x374386810f87a6 0x134017806300ea) (w 0x26943d440638002 0x1e0c2d982bf03f2 0x1c4438484750802 0x42e380a70e16)))) (q (q (q (w 0x2c4031804d0636 0x18141de83f680eb 0x2c6422384a307ce 0x1c2c38484750802) (w 0xc6c00085c70baa 0x1d426280a7009a 0x18c01f80630162 0xbe137802f0e1a)) (q (w 0x169c026caeb07cd 0x100422386750e1e 0x1c22031c02f0e16 0x18e03180758ea6) (w 0x11da058c1df016d 0x172c211815d0a12 0x11a05bc5cd04da 0x121423f878d15d6))) (q (q (w 0x19d438781510116 0x1bdc37283030e26 0x12040158152808f 0x17342e58423084e) (w 0x9bc38780a904ba 0x1b9440d804710a6 0xae38681eb0e16 0x1d2023c4c30515)) (q (w 0x18c38680470056 0x26d2015c02f0002 0x104c106406388ca 0x18c1e9848d0b9a) (w 0x7741b880aa80c7 0x1d62e685cb17ee 0x1bdc01b829f0621 0x1234389826f00ea)))))) (q (q (q (q (q (w 0x18c000802f0056 0x1eea01bc0010056 0x117c06980df092e 0x202031c2e314c2) (w 0x27bc15c869d0496 0x13dc3ec81b90162 0x1bdc372826f00c6 0x34c07280470e22)) (q (w 0xdc38682e308be 0xae01780010056 0xac0878037807e 0x4142ce801e808f) (w 0x71c0c487790526 0x206c2d8826f0226 0x2c7c14786e505d2 0xc6c1188011118e))) (q (q (w 0x214c38785670b8e 0x1c5c1e98139088e 0xdc02384f70056 0x15ba008c001005e) (w 0xeb455285390466 0x4437b85630286 0x4e423d84470a66 0x13dc2b3803707a6)) (q (w 0xac38b802f008e 0x7e00589c28023 0x342aa81a90109 0xa7c40d883b0652) (w 0xd8418588470126 0x14cc01086f70bee 0x1c5c386840d0e26 0x7c1f6802f0002)))) (q (q (q (w 0x8601580370022 0x17b4023c85f03c5 0x13f449f83650ab2 0x14cc2d6826f014e) (w 0x1c44070826e80c7 0x6e4136816300c6 0x1bdc18588530e1e 0x1c5c386840d0536)) (q (w 0xfb4008801f0042 0x4017802b006e 0x242c26740018d6a 0x792008c82f1502) (w 0x200fc26d02ba 0x10e40f04021961e 0x3c407d82788057 0xde5da802f819a))) (q (q (w 0x11b2031c0f503b1 0x1dfc00040758c02 0x1c44010870a8103 0x9343d340218e1a) (w 0x412c80cd010b 0xd4c0b9800c8117 0x12a40fe84f3039e 0x22fc5b6859d12c6)) (q (w 0x3f4068836314d6 0x45da8003034a 0x2c607b80008153 0xbea01bc0370001) (w 0x6940ec84c701f2 0x108c372800104b2 0x101c10285cd05d2 0x1bca066c0010e1a))))) (q (q (q (q (w 0x1c3406680d1844a 0x33601080070002 0x1c3406682250de1 0x18c2bc40cd8002) (w 0xf4c1f680cd0e42 0x762031c0210002 0x101c08686ad010a 0x1b8a042c0010e1a)) (q (w 0x4386808500ea 0x1bc405e870280eb 0x1d6000870d00ea 0x6940ec80ef054d) (w 0x1c842bc81030492 0xf4c1f6806300ea 0x5aa031c0210002 0xbc445687410402))) (q (q (w 0x11203ac021000e 0x420386f70c02 0x1c4c031870d00ea 0x22b45178714808b) (w 0x27840e840758042 0x90c300888d065a 0x92403a8103176a 0xfb403180450e42)) (q (w 0x84000870d07a6 0x172c11287d2808b 0x3442b380010e1a 0x4010870d000e) (w 0xeb422b84a680c7 0x5ac3d58a9f0bbe 0xbc445688a90e82 0x175418d860500c6)))) (q (q (q (w 0x1c3420380070ace 0x1c12031c0010042 0x4a203ac6ff10a6 0x101c0038075176a) (w 0x18c00080210e1a 0x69444c4045808a 0xf4c022870880c7 0xc3c38b40458042)) (q (w 0x11405640758002 0x214c37640858e1a 0x3360648000817b 0x1c04285250e29) (w 0x841e980450272 0x1c00f8714808b 0x200fc021008a 0x2163b6804587fa))) (q (q (w 0x841e9801f0e11 0x1084042401f8e22 0x3f40e68124810b 0x100c4138abd04b2) (w 0x34e111800081a3 0x329c49040dd8dca 0x4086802681bf 0x1c38a8027803e)) (q (w 0xfc06e83df098a 0x9b404e826e81c3 0x28d204ec001021a 0xcc04e40e58806) (w 0x3be17883df04fe 0xda070c0e101ba 0x438580f18806 0x1c5207cc0e1063a))))))) (q (q (q (w 0x43e07c8105800e 0x44e31486410aad 0x2682073c0e70139 0x9b400a8001021a) (w 0x10bc2e6411784de 0x540898117159a 0x4086826d04de 0x38437b4015803e)) (q (w 0xf7c00a80f88227 0x1b8a00ac10f098a 0x1ab438386c9050a 0x408680e1002a) (w 0x1d415586f481f3 0x1ec09f40758002 0x8642c7878d0292 0x32410e822b0112))) (w 0xc2410f85ad0002 0x1ab42ad82170342 0x41f6810d01c2 0x113)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,2089175),(2,3173222820734921252885),(3,16980287575),(4,65289853261297492416692264),(5,2089172),(7,17593863946245),(8,4381532826993217757469088084844585),(9,5354823561848324623229600619634694),(10,8523355098047366733864),(11,8412152194057900466201),(13,72846303896838803441762344),(14,1098997070629511301),(15,56081535901736),(16,56081536172085),(17,100609676443681),(18,972885833689538693),(19,309515840639857048700716490792),(20,68725987041312),(21,9445872500154570563737),(22,968390474627194920),(23,972895729361297448),(24,463926289104052231),(25,4161200135),(26,9408758316381741719697),(27,972895729964458024),(29,68726389776461),(30,1108004270018470023),(31,1032278),(33,69521425955105633276846121),(34,7969952807728292732968),(35,1130522268021194877),(36,1761406),(38,1098999269854715957),(39,3837138962656105013255),(40,1085491219683508288),(42,436871705521192977),(43,72845824204915201929158708),(46,79723788034088),(47,84121834545192),(48,140203907621047),(49,8523265057949247283240),(50,84121834528808),(51,84122371432488),(52,648593671881523241),(53,16980295764),(54,2576175533993502944759949472137248),(55,968391031631585332),(57,8892312545358517182505),(58,72846303896807462528262184),(60,972895730904744068),(61,73752592523257645295100048),(63,12953510000),(64,135255031472181),(65,1085485721589309585),(66,68010047306130619571281960),(67,21104030011613884070186603238708805664),(68,5172586441611746929662775083311144),(69,118759537156136),(70,140203907621077),(71,72846267120461842346066065),(72,1837537373954220110),(73,981903480318443653),(74,1085487366695616552),(75,7933054771997224640565),(76,4686036006804967317569),(77,1031443076219084933),(78,46183045324806),(79,1148557008301646037),(80,69823915677937673894011027),(81,1085494519158989007),(84,594281042735748954433012539432),(85,33853944681723146648535081),(86,1013379192907939880),(87,382828510462550021),(88,14429642805),(89,968390475097317429),(90,65289004850700932082745490),(91,8449568160241677213749),(93,74357940746170611524591668),(94,1026920778988134454),(95,10000425012),(96,8117526765265772241041),(97,127008962437172),(99,10268876852),(101,534848132125929757002572013609),(102,14295408693),(103,990909029164458036),(104,8523364153083968036904),(105,117110269714472),(106,968391030155190324),(107,117107988668468),(109,257516917532217056534332588038),(110,117101612671016),(111,1260133677798734042842642467526424026039910421),(112,1040448616273453096),(114,8523395679382884524182),(115,391859350761021463),(116,936844939492393000),(117,4686035998007196393489),(119,959336543980806197),(120,7933059324528877281320),(124,8523355134336015179816),(127,120960776314932),(128,140202833780848),(129,117661972824128),(130,14295203927),(133,968374534258720808),(136,569520428339973528751422554262),(137,1040448624796278824),(139,423386199366230069),(147,1085494519158808759),(148,972894629849669672),(149,3837386691425358962720),(151,118210453495860),(153,2072663),(156,14228111444),(157,609136625549358398486132850729),(159,6789090952341408071720),(162,9408879915220948164648),(163,79171347292201),(165,788209658779205672),(167,69823915691447922885541928),(176,38388006967750691788636218),(180,279805279696922348211652468753),(184,95118829191208),(186,70126220901793326004969527),(187,90718635196456),(188,125905154768936),(190,125905692565556),(191,378336457251004440),(192,131955757547605),(193,628946084029577261977567682600),(194,12282175635),(195,508966138500735024),(197,67103352837819813629952040),(199,1013430876934627473),(201,3837386660635610390535),(202,1085491219684401305),(204,14295408692),(205,1013430876732858420),(206,30829748465705265861550086),(207,100617059360808),(208,127005338427432),(209,100616522227752),(210,127005875298344),(211,69822255236749219491930152),(217,1031444175731146900),(218,574473698252265853157117050920),(219,864792845494951977),(223,3099287204209620992004),(224,80274080735272),(226,69825901289551),(228,7969961830872748597288),(229,8486515702584237539391),(231,6789194543930004275240),(232,8560118009300832780328),(234,8560118003803140194344),(235,8560118009300832550952),(237,74356907868127266377711748),(241,1130524467246309524),(247,8449437548705657290792),(250,1099004218327990445),(251,604184865318429929678664278057),(255,123153758814294),(257,292764215503224854),(261,82473305399348),(263,6789226075175448133672),(265,9371954913422083604630),(266,140750441873448),(267,106114751782952),(269,69822218280196380820168744),(275,123709488275508),(281,131951059410985),(283,125352782102614),(286,8892371076208741384232),(288,314474553005990655443782287404),(289,132504104607784),(290,132506789388328),(292,132506789404712),(297,106115287646248),(298,132503030603816),(300,101717107744808),(301,1153061708849963198),(303,1071984270166769830),(304,12282388532),(305,2535581006038756214211439914983448),(306,123153624596567),(307,4686036006255144214590),(312,314462765019847561098163421208),(313,76776087785529171032604712),(314,101717106917416),(315,9002839868169239298100),(317,563000535318634528),(323,101715093651496),(324,864792845495762985),(326,57732997112666570104045608),(328,855785096552431766),(332,76774722600313044916248629),(333,508960088569225241),(334,869295344537747508),(336,101717107744820),(337,932341889620811816),(340,72543482231654146223382581),(341,1148550409083887656),(343,378315564247990276),(349,74355948497810652570968104),(353,139104395993303),(355,4685905389770248912958),(356,37783101218966725468692505),(357,8265096177419094245429),(358,391835709717291015),(359,1531956),(360,4612154421928712806438),(362,100064014549046),(363,12952707097),(367,1417268),(368,68723839320109),(369,69825498636335),(370,1139543212379906241),(371,69521167682613175105888309),(375,76170259690504630817267765),(379,1098995420892373125),(380,1085491219684565185),(383,53330676359185),(387,1013430326977044532),(390,12819292332),(392,132506252222648),(398,105561572687936),(399,4685860340027999297560),(407,67793203960569237120173389823309611052),(416,10134659209),(420,9003096602489420095684),(421,2535581007550171734135710301929516),(436,563012083211108429),(438,77077876478042664596930735),(444,7969952807728494854278),(447,1564849),(448,123709488275639),(450,222656808927236),(454,8523364136589279526952),(457,2576143349063675643335792394616876),(459,38386936975519726260879436),(462,9076843046387410673871),(477,831929559901816493596499083329),(479,132503634845736),(482,387356301359243317),(506,633902377916805766566206816407),(526,138552827281494),(532,38388006891179600975142974),(538,4612194985665198825513),(539,9445881507354026614992),(541,8264965561484491259945),(545,77076031591943566535999620),(565,972895729361297544),(567,1013427027100229785),(572,69822255308792517060386856),(581,864760953953771575),(585,4685981937217938071569),(587,68725987065933),(591,968380035106267314),(594,100059853537332),(596,84122438541352),(599,59380540940356),(600,9076766462650870865972),(609,69822679736361),(613,1013427024415604872),(614,9445818456959042101453),(622,77078245480487479785537713),(626,1753173),(638,1031443076219510932),(639,7859137218253643218984),(641,1148539960636350516),(642,33853944789828779494457388),(643,9076834030941080043654),(646,9003038047446853337236),(649,37783101318059662709833774),(650,14832083052),(652,8389435437),(659,1139534415212847257),(665,17114554581),(666,74357424381469327919071380),(667,1941629),(670,463918594066161671),(672,8486502191785355755670),(674,69825901109295),(675,35738087776288),(676,972878684850651152),(686,8449577176787116400692),(687,72846303856306410151280680),(690,860234813532463157),(692,1425460),(696,16107995261),(699,824220858578272297),(700,117661972742198),(701,1031444175731146949),(724,16443547700),(725,16443416628),(734,15033409621),(744,1753300),(753,1040449721154461736),(776,1040435979809398836),(777,218254266122244),(780,222652312633348),(786,3350793),(793,3320765255823988736044),(796,3252517),(801,1139543212379906212),(804,217707194990636),(805,222105241501740),(806,224854020571180),(807,76170444067899766597582901),(809,1015872),(810,7933059301985063698456),(811,56629211357231),(812,3099287203109908037636),(815,222657145061452),(818,3318097),(822,68726725288027),(826,6778429481),(829,15301681193),(831,33853944789819433645621292),(842,572025879736623159),(843,9408668240540568223894),(849,17114325044),(851,6789194542828612812839),(854,833201119059836952),(855,139098421887000),(866,1144031413340717080),(871,123709488152729),(872,8412548518521824772136),(878,123709353918617),(879,1148530067917422737),(880,572019282062991408),(934,20771215915286340538450540156099559448),(939,468430990457823264),(942,69826572509246),(943,257522056869069612493459275812),(945,972895730905170073),(946,47832447131655),(947,1085487370991141009),(950,10268893316),(954,119307280056404),(955,119307280056406),(959,135255031472281),(960,69825297129527),(962,117108257234996),(966,14832804046),(967,571992890495336480),(972,140200551833772),(973,571992890495377449),(977,68726255427661),(979,100615582834820),(981,69823350890534),(982,84122639843460),(984,62126769250321),(991,2535578531972177098388667116388396),(994,16980336855),(995,2072750),(996,74357940746170611323273268),(1000,118209446576275),(1004,8389533741),(1009,1098998720098902164),(1012,131956697178221),(1013,436871705521209361),(1015,8892402627796626964589),(1019,563003285440143392),(1035,9002839860471919697972),(1036,1085481871016599694),(1037,14295687315),(1040,108312969494662),(1042,139102651064473),(1043,1040450275608289415),(1047,69826572509278),(1049,1153045214564819141),(1053,1581230),(1054,74356280539203979342659716),(1056,38387490413869084560539692),(1057,968391030222299286),(1058,1153027619828457648),(1061,9445881516150522314959),(1065,8389533797),(1067,3691061255),(1069,1040432681274720431),(1070,1148531717184864401),(1073,1153027619828457617),(1074,15435898921),(1076,968391031027605556),(1077,14966317118),(1079,9408924972111030304974),(1080,1130524467044843668),(1081,1130504672546816052),(1093,35737148137504),(1097,1153045214161264733),(1100,869295895434543257),(1102,16106987561),(1110,572025878998425655),(1111,1040450275608019079),(1114,572010483352526873),(1118,10000318516),(1123,62126769381408),(1125,14429610036),(1129,572010485097603104),(1134,14295408774),(1147,4132476041012858945552),(1148,3837377657284981891077),(1156,68726255485005),(1158,15053106176229601189969),(1159,468430992605569056),(1162,21104030009139818081420627422470307865),(1169,69825498570784),(1170,69823350923296),(1172,69825498570814),(1174,1085481319381639220),(1178,33853944789827131569438764),(1179,563003286044188704),(1181,571992889958408224),(1188,4685909879623900274705),(1189,9003038047446852862084),(1193,1824027674583752780),(1196,14967038156),(1197,463926291654434857),(1199,4612194982366664065072),(1200,14942425702990713929806),(1202,563003284902903825),(1206,631421964366411451708906930366),(1207,69823350890518),(1208,8560329705974398378119),(1210,123709353566277),(1212,9408924972111030304961),(1215,9408911456361258533036),(1217,35737148063761),(1219,123709890928846),(1222,828762947890700311),(1224,15301255209),(1230,534848132125929757003377418293),(1235,8389402709),(1236,1040450275608043655),(1237,828746454143213701),(1239,12282159236),(1243,1031425481684066356),(1244,959367336950964276),(1246,436884899660742676),(1252,139652339761278),(1253,855785096552194183),(1255,126458065109079),(1256,126458200227942),(1261,1108004270019043478),(1262,4685909894469454929945),(1265,1108007568621101191),(1269,572010484829003831),(1270,990910129816936500),(1273,972894627769155719),(1274,132503030603828),(1277,1099002018633785492),(1278,69823350890544),(1280,1112490274037334068),(1284,1085480221950484616),(1290,1031424930250530868),(1291,1108005919353659542),(1300,8523220017003157962804),(1301,7969880750134456926341),(1304,134155519828121),(1305,972878684850667665),(1309,8523251547150365376678),(1312,73752407925207021581926452),(1317,8302034750497363517593),(1321,69825498636350),(1324,828762948495523990),(1326,60480052568102),(1328,69826371133527),(1329,9076766458802043297844),(1332,1085481869137477684),(1335,378331507368017926),(1338,972895729361297556),(1340,1153054008711504025),(1344,56628540153878),(1351,13503584176538181550119),(1355,1148555359436914863),(1362,123709689569425),(1364,1022438075987951764),(1374,117108257235078),(1378,999917878961954969),(1381,6778429485),(1388,117661570228361),(1390,1148550411634647206),(1393,56629010030633),(1395,9445881521099197178046),(1398,572004985794387993),(1406,572013781887410217),(1407,468430991934283783),(1408,436884902143983641),(1411,572019281995767863),(1415,127008694263961),(1419,69825901371471),(1420,123709488275664),(1423,62126769553449),(1431,391843405828792327),(1435,1819524072808636460),(1438,240189082819664412155060797484),(1450,8389353557),(1452,131945757745184),(1457,55617340012335922936791142),(1460,1581108),(1465,468400752277233669),(1467,3557138473),(1470,1148550411634647238),(1472,132506252427473),(1480,752176461297090601),(1485,9482765964655509372982),(1486,2072628),(1494,1819489987813892140),(1496,139103254085684),(1498,106115288473640),(1500,7231862348606625349765),(1517,508942495712141344),(1541,1148555360443424943),(1545,11207630870),(1547,1040432131183337622),(1560,16108011625),(1580,8707854109071898083473),(1604,2072749),(1608,1736791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x22437a86031089 0x123403a883b042e 0x5435684c5003e 0x1c000810d01c2) (w 0x60c054407581f2 0xc740a2801b0e62 0x54356807505aa 0x560708001021a)) (q (w 0xf7c00dc45f022d 0x1d62628015003e 0x5422f84790dc5 0x1d435684c5003e) (w 0x226000810d01c2 0xe6410f83270b0d 0x68412f8ad9074a 0xfb441d823d0aa2))) (q (q (w 0x43407080750d5a 0x22412182490002 0x1c2ea848d04e6 0x1ab4262801f002a) (w 0x408680e100ea 0xe743f740758112 0x108c3c685c90a9e 0x165c2c8859d00f6)) (q (w 0x19c3b6812d014a 0x90c12480650952 0x75a03dc0010192 0x45da807b034e) (w 0x1ee08982430492 0x852044c4030391 0x1ec3018001176a 0x1754262801f091a)))) (q (q (q (w 0x5608985c7002a 0x416e80f10e5d 0x56089801500ea 0x1ee37d80d10dc5) (w 0x43435680630dd1 0x38403a801500f6 0x43435680890002 0x5600080e1002a)) (q (w 0x7c00a802d0ba2 0x9c3804015898a 0x244484401f802a 0x117422c864d0cbe) (w 0x5fc08b82eb175a 0x43432b874d1596 0xf7c00f86f70002 0x37a00fc0070e2a))) (q (q (w 0xeb42fa871310a6 0xf7c08684a10946 0x11ec000826f080e 0x128a013c26d088e) (w 0x30c42fa884b130e 0x1bdc38b847b004e 0x1c540008407002a 0x7e00f870d000e)) (q (w 0x29ba013c0150e21 0x2bfc1ef810d07b6 0x438b82ab1862 0x7e00f8027002a) (w 0x9e38684070109 0x7e06e801f007d 0x7c37b89eb0dc9 0x17741b8839680c7))))) (q (q (q (q (w 0xf7c17885cb0b9a 0x7c03186e50dee 0x1b92031c0070e2a 0x7c1ef80270036) (w 0x34c0008063176a 0x1c0200dc5d10e16 0x6a00fc6ef115a 0x267434d40278092)) (q (w 0x2c5c07580f70192 0x434201831f003e 0x9c00a86f70002 0x1f4200fc01b07da) (w 0x48429a84a90b2e 0x3640008403019a 0x9c00a801b12de 0x209437940638dee))) (q (q (w 0x6c000801f00c6 0x3342c589fa803f 0x1bf400084030102 0x18c07786e480c7) (w 0x7e013801b003e 0x9e00f802d0035 0x25bc01983c50139 0xce00d83ed05e2)) (q (w 0xba43ae8b9b0055 0x101407b84750a82 0x401986f30dd6 0xfb40138021002a) (w 0x15942a040218036 0x1bf420280f708ea 0x401086f90dc6 0xfb4013801f002a)))) (q (q (q (w 0x6c1f6803f0036 0x11d417481108043 0x101421182c701ee 0x1bac2e68b5506e2) (w 0x43418f85cb0dce 0x6c1f680150002 0x84013801f0dee 0x11d4174818a802b)) (q (w 0x1014053800501ee 0x1c9416a81ff04de 0x400f8027002a 0x1600d800307da) (w 0x2ed400d80890059 0x6a00ac001000a 0x1014386401f806e 0x5400d8001003e))) (q (q (w 0x100c0224005800a 0x1407e8259005a 0x22a00ac01b0002 0x5400080050eee) (w 0x1a7a002c01b07da 0x5637386f91292 0x1be200dc46b0001 0xb9c04b86e715fa)) (q (w 0x210c000401f800a 0x7c00280b1036e 0x44d48378803f 0x140db800101ee) (w 0x3dc519401f803e 0x400f8097002a 0x267200ac005036e 0xbfc05386ab01ee)))))) (q (q (q (q (q (w 0x400a831d04de 0x56002800307da 0x1bac0ff879b0df9 0x1be200fc00507da) (w 0x25c14c86e70f36 0x400f80150806 0x27ca00ac003000a 0x16dc07e8507007a)) (q (w 0x24c006401f8002 0x7c4138a171036 0x16dc00080fd13b6 0x5638680b3002a) (w 0x400fc4030165 0x400a8777002a 0x6dc53a401587da 0x400a8405000a))) (q (q (w 0x8423a8ac48043 0x860008015080a 0x11d402081370299 0x31400680fb0d9e) (w 0x400a80210172 0x1b941a98174802b 0x138c1f68865007e 0x22bc4324021800a)) (q (w 0x9e00080fb000a 0x140db8a750001 0x6c00c87ac8057 0x5401580210002) (w 0x1eaa00cc005036e 0x1b9438482710376 0x43400c8403007e 0x1400a83ed0002)))) (q (q (q (w 0xd240c288208033 0x269c38a85a10c86 0x12ac4b8889d0002 0x1c2443284e30cf6) (w 0x1dfc386401b800a 0x285c1b280730036 0x2274432867b0146 0x3f42db8005002a)) (q (w 0xd92010c0010032 0x269c00d87150f8a 0x2274432867b0146 0x8420187770e12) (w 0x541f680010032 0x1200ac6f7000a 0x132008c53b0022 0x6638a84530b46))) (q (q (w 0x1d1c39c81cb15c5 0x407b800505de 0x6600a801905ba 0x100c20282ef0e71) (w 0x5400c82dd0002 0x17241b3867e8033 0x121423f809106ca 0xba417a85410c9a)) (q (w 0x2ddc5718675162e 0x407b80050986 0x1452010c7110037 0xd9c2d383e30cfe) (w 0x11fc4ac87330af6 0xbd42a08475090a 0x2ddc571867505d2 0x407b80050986))))) (q (q (q (q (w 0xbe439a402b8042 0x159c00a80210056 0xb600d82e68043 0x176438d8367065d) (w 0x193422b847512b2 0x19d417482f50a82 0x142618b7715c6 0x1cd2019c00101ee)) (q (w 0x840168033032a 0x862b380150002 0x100c016c0b30eed 0x641f680010042) (w 0x169c36283e88033 0x121423f82cb0af6 0xfb4086854108ea 0xb2a010c0010006))) (q (q (w 0x8dc01084050806 0x2b8c33a80d905d2 0x64010c7491502 0x1400183ed0002) (w 0x113c19b83e28033 0x11fc39b83650552 0x15042d08527090a 0x44174873f0e96)) (q (w 0x3dc0028ae30cea 0xb9a01bc0150002 0x1d1c2938735104a 0x6400a8001006e) (w 0x6c01580328033 0x4600c87110022 0x420183ed0059 0xfb400080210022)))) (q (q (q (w 0x4637280050006 0x1a200cc34f0ec5 0x24c3c6800d0182 0x3dc50b89db0242) (w 0x2af42d98005002a 0x420180111352 0x44587870d0166 0x7c05a40118002)) (q (w 0x3f4152849f04d2 0x4400a83030002 0x442db877f0e1a 0x2842bd40118002) (w 0x26c2d3800d03ee 0x138c0008403004e 0x227433d80a30956 0x6e002801110ca))) (q (q (w 0xb9438a81950b79 0x5444e88650cf6 0x4400d87090002 0x1ac38a4011800a) (w 0xaba00ac01107be 0x434137826d02c6 0x6e00287650002 0xbb421381610155)) (q (w 0x117c2e685cb092e 0x141718a5314c2 0x86008870a803f 0x28c200dc3df0036) (w 0x6c37240278b4e 0xb664880208057 0x2aa40fa402b8056 0x148419b8c588067))))))) (q (q (q (q (q (q (w 0xd601a8451078e 0xde2d387e30af5 0xf600281470e19 0x1c4c38b83170069) (w 0x4010802b003e 0xe9440c897e806b 0x2df41e081ab0742 0x1062a6886f15ba)) (q (w 0xf438680350029 0x1164c88004806b 0xcc3274035806a 0x1b7c3c6857b00ee) (w 0x16c412d80f510ba 0x406485a70e2e 0x182c01e802b003e 0xba418d80070ace))) (q (q (w 0x843868035163e 0x28c40228015000a 0xd9200fc5a70002 0x17d442584cd086e) (w 0x19d400f870e8067 0xb443df401f800a 0x6242e585cd038a 0x125c09388990e22)) (q (w 0x29e42fb871708be 0xac37b8713054a 0x42568021000a 0x563868015003e) (w 0x3d444c8b91023d 0xac37b8233054a 0x159c00080c9000a 0x16c2214035803e)))) (q (q (q (w 0xf6000811f1356 0xf43d3833d016d 0x438a80c90056 0x180c1828021000e) (w 0x1c00082a510c6 0x159c37b802b0042 0x11400f8015006a 0x423786f6802b)) (q (w 0xb400f80150056 0xf7c08b86e4802b 0x135a00fc02108be 0x7c2da80f50426) (w 0x29842ee853905d2 0x138c00885d508be 0x21942558021091a 0x7e00a80050002))) (q (q (w 0x10437280e70501 0x1bdc0c482ff0d3a 0x7c38b897915ba 0xf7c008889d10ca) (w 0x19ec00280150042 0x4ea00fc005002a 0x132c01b8025031e 0x138c06486dd088e)) (q (w 0x16d425583df0eea 0x6c37280f510ca 0x7c3868005002a 0x1400a867b0002) (w 0x76a000c0110ba2 0x5e414380091402 0x42ae84030f0a 0x260008b9c800b))))) (q (q (q (q (w 0x30c041808f0365 0x2da2008c0010212 0x435740158002 0x7e00487148037) (w 0x452010c0011761 0x15da012c321131a 0x14dc2c0402b8002 0x176c29c82cf077e)) (q (w 0x105c4f1402d8002 0x280440b8365001a 0x100c4f680358aba 0xde3c28287000a) (w 0xb600f82450059 0x1afc22b88cb029d 0xbc4360875d0bba 0x1bc01a403d8002))) (q (q (w 0xa1c002840313da 0x16a4016803d0f0a 0x181c00082f102f2 0x175400f85c7091a) (w 0x5e42d48036800b 0xb6000806f0002 0xb435980050ca9 0x45b480010e16)) (q (w 0x9c35a40058916 0x45b480050e1a 0x9e000820a800b 0xb61788afd04cd) (w 0xd600084470335 0x7c016823113f9 0x5400286f7006f 0x15ec3c680ce800b)))) (q (q (q (w 0x1c5c2b485331816 0xa1c0bc88731402 0xf600280010f0a 0x16c5348a090ecd) (w 0x15c3b68027001a 0x4299878513ea 0x2da437b81470083 0xc6457340458002)) (q (w 0x1e342b488710ab6 0x13600085330af6 0x12242ac86a312d9 0x1c4c1318711009a) (w 0x1c5c37b80450c16 0x12345b487850b8e 0x7c002803d007e 0xd438640058002))) (q (q (w 0x3a2002c6b5000a 0x11ec28185690382 0x22d437b403d8002 0x11601f870d002a) (w 0xb8449480871601 0x12026c2f102b2 0x304c0e84045808a 0x38c0bc82450486)) (q (w 0x196202bc00104a6 0x4640078b2f07b6 0x40718159137a 0x541ef86f700b7) (w 0x1163868005008a 0x4031c2270e15 0x4031804480d3 0x2bb4046871680e7)))))) (q (q (q (q (q (w 0x1c4c02b86f700eb 0x15e022800500e6 0xf62998aa50079 0x1c5c01e87b10d39) (w 0x1a60348aed00e7 0x1a403bc0150ded 0x116002804500ae 0x15e01f8afd0e21)) (q (w 0x24ec49283930f01 0x15c262888b007e 0x1c341e48b1880af 0x5640aa870b0d3a) (w 0x1cb4113873680d3 0x402b815900d2 0x8c43c7803e80af 0x18c386405780ae))) (q (q (w 0x15c0ac80638002 0x184a02bc005008a 0xb34445864907b6 0x1a61018547001e) (w 0x1d4386407b81c6 0x1c4a03ac07b02b2 0x15c00f80750592 0x24d2002c045000a)) (q (w 0x1403b404586d6 0x15e00080da800b 0x5e437289b90d69 0x290438540758002) (w 0x1e1450a87a70542 0x42d486e50d6a 0x1ad400080d480f7 0x1ee002807a8103)))) (q (q (q (w 0x1732041c0050dc9 0xc8438b8b3712c2 0x1a5c445812b0052 0x1c44432817d0046) (w 0x1bdc50a87a70542 0x9840618b691372 0x1d435a8001003e 0x1ec00280830e1a)) (q (w 0xa601a86b4800b 0xdfc4e54005800a 0x68c13a81d103aa 0x6640f740758002) (w 0x1a7203dc00104ea 0x1bdc0088b1701d6 0x1c2c388803f00c6 0x6645b480c3003e))) (q (q (w 0xda44a940118002 0x14ec41787d9166e 0x1c4403186f70eba 0x45b480c3003e) (w 0x20c0088713007e 0x298449289148023 0x15a40238c0a810b 0xd9404287170b62)) (q (w 0x1c4420684fd0fc6 0xfb4061810d0b52 0x7c011888b0332 0x14041807b0022) (w 0x172a002c001091a 0x24ec49285cd0a0a 0x8c008c88b095a 0x1c5a023c001003e))))) (q (q (q (q (w 0x159c386804700c2 0x1ec011800516b2 0x2da437b80010106 0x30c03d88650002) (w 0x1e32002c0010106 0x407f88cb00f2 0x3403281b4808f 0x1c544d3870880c3)) (q (w 0x143844079800a 0x1e6004807880f7 0xfb4041c0050ba1 0x127422d8044810b) (w 0x46a022c9230932 0x413b405380a6 0x22600082de810f 0x35a045c0010331))) (q (q (w 0x42d5408f8002 0x25e00085a88127 0x5ba04dc00104c1 0x43e4409d8002) (w 0x28e00085688143 0x232a052c00110d1 0x40df40a98002 0x5e00080168157)) (q (w 0x26da058c0010da1 0x450a40b38002 0x2de00088bc816b 0x89a05cc0011451) (w 0x430840c18002 0x30e00080c2818b 0xc1a064c00110e5 0x405f40cd8002)))) (q (q (q (w 0x33e000812e817f 0x31a068c0010541 0x43c240c78002 0x356000892c81a7) (w 0x280206bc0010539 0x40bc40db8002 0x37e000828681bb 0x5da070c00104a5)) (q (w 0x401140e78002 0x3a600082748047 0x298a077c00102e1 0x440b40f18002) (w 0x3ee00081ee81f3 0x42a05dc0010175 0x427f40ff8002 0x43e00084a48217))) (q (q (w 0x1ba088c0010875 0x41c6406f8002 0x600084b08227 0x2c4e487ab0205) (w 0x10a42e641038322 0xbc403c80050e12 0x20c024801f07da 0x3203cc6e500ee)) (q (w 0x37404b80b501f2 0x2da041c07901d2 0x1e407480fb01fe 0x2da08ac4e501f3) (w 0x14390824500ea 0x1e407480fb01ba 0x2cc05f800c822f 0x1e407480fb0136)))))))) (q (q (q (q (q (q (q (w 0x1e406e824500ea 0x1d607c81170302 0x1e9c02f820f039d 0x3a406e80b50106) (w 0x1ada041c079033e 0x1f1c0cf8083004a 0x8c07480fb014e 0x4e2012c00500f2)) (q (w 0x1c7c07c87190132 0x9439180790186 0x9608a800500ea 0x67c0e7834101ad) (w 0x1437c883b042e 0x1e407480fb01ba 0x1722002c115004a 0x282012c42d008a))) (q (q (w 0x9435d80d1018e 0x16dc04b84ad0212 0x1e4011807b1116 0x234c35d4025800a) (w 0xd2c17485130002 0x8c427b8b1f0dc2 0x249444585b7004a 0x1e4011807b1276)) (q (w 0x64c1c24025800a 0x1e406187350222 0x254c49b4045800a 0x2bc04e80450fee) (w 0x19243258639004a 0x12b444589251276 0x1403c807b0046 0x34441e8a4a804b)))) (q (q (q (w 0x1e42db809b016a 0x405d82e910d6 0x1e42db809701a2 0x42012c0250d6a) (w 0x4600280790046 0x8c427b804f0709 0x192c31c809d0022 0x249449d80af0c92)) (q (w 0x8c25680251116 0x124002807900f6 0x1bdc042870b003e 0x14067870a800b) (w 0x252002c08500f2 0x1f402e814d0262 0xa8c17b4011820e 0x1a6412a8011001a))) (q (q (w 0x1e04494845701d6 0x24c06f86c10152 0x1432008c71505e2 0x34c04987110032) (w 0x32a00cc0050806 0x100c07b8343003a 0x4414480a500de 0x1ad2008c0050126)) (q (w 0x252a008c011104a 0x29420180f71456 0x96002809301a6 0x482008c0110d6a) (w 0x100c07b8047003a 0x24c00886b101a6 0x1c02008c70b0e12 0x37c072834512b6))))) (q (q (q (q (w 0x3dc012895907f2 0x1bec359806f0806 0x4437f810f0df2 0x13438a4011800a) (w 0x1c3a00ec005002e 0x2400e4025800a 0x1c3437b80110dca 0x3fc46e80a08023)) (q (w 0x24c040801701d2 0x7600281090b6e 0x39c04340458e12 0x42023c093011e) (w 0x67c3e34011808a 0x3a4644830d0522 0x1c34008870a808b 0x214c00d87148023))) (q (q (w 0x6200dc0050d7a 0x4400d86e5160e 0x6445a86e48033 0x214c00487228033) (w 0x4400c80050e3a 0x1ca4429801e8033 0x660088019000a 0x1ccc01088530e71)) (q (w 0x1bdc00280110032 0x6400e870c8033 0x1c7c11881128037 0xba4011875d0646) (w 0x1c7a00ec5b70002 0xa5c17481a50eba 0x5c0748109052a 0x1be438d801d0d6e)))) (q (q (q (w 0x26c00885b70036 0x11200dc0050032 0x214c08587150f4e 0x1ca401186b9118e) (w 0x214c397401d800a 0x3a402389af008a 0x1ca4393801d002e 0x26c00d86fb0e32)) (q (w 0x4600280110032 0x1c3400889a7003d 0xa54044830c8023 0x3a42db809b0212) (w 0x4600a80108033 0x9a00dc23d0145 0x17c4a5800d023a 0x6e049801b00ca))) (q (q (w 0xeea00ec48b0021 0x125c59b82410cca 0x176417685430a32 0x86012845f0bba) (w 0x28c3d380b90e21 0x273a022c6e50216 0x114372845f0436 0x7c37b80210d6a)) (q (w 0x2962010c01d0022 0x26bc05180e9033e 0x3a4022c09b008e 0x3ac21388f6808f) (w 0x125c49189dd0936 0x1bdc008845f02b2 0x42010c01f0042 0x1360088c91020a)))))) (q (q (q (q (q (w 0x125c171888b00d9 0x8c372404f88be 0x1bdc00889eb009e 0x8600a804d0042) (w 0x20bc051885b0e79 0x117c37680b10136 0x4400e8853000a 0x1bfa008c01f0042)) (q (w 0xac376404d90a6 0x7442980050dfe 0x5400f80210022 0xf643af40118e1a) (w 0x7630c816711f2 0xba010c05700a5 0xbe008840501be 0x24c0608a310d71))) (q (q (w 0xbc385404f8022 0x14e016801e805f 0x99c22b84c50085 0x3c414b82e90bba) (w 0x16dc07e80d10002 0x1b9400884050136 0x6017801f00a6 0xc6c178810304cd)) (q (w 0x13c000802f003e 0x1ddc06385488087 0x442468323045e 0x29741ea884080a7) (w 0x314148872b0312 0x3d43d1805305d2 0x15e401180d1124a 0x146400087190086)))) (q (q (q (w 0x7c0278025005e 0x31c09140018d6a 0x60008076805f 0x10e00882c30e29) (w 0x12343d18b55058d 0x13e17880250022 0x10c02780630e11 0x1b9a027c011091a)) (q (w 0x1b92029c0110182 0xe1202bc04f0032 0xe0438440318062 0x28a029c01100a6) (w 0xc40848711182e 0x249449d80af0c96 0x14c372809b0046 0x94000851900ae))) (q (q (w 0x144018c043009e 0xb5c37b40438022 0x1c2c01880430002 0x12c110855e8003) (w 0x36401181190646 0x69414982e9052e 0xc604d80e90b6a 0x1c22000c0010e25)) (q (w 0x400883d3006a 0x12e20381288087 0x2021c0430d69 0x146372804f95da) (w 0x10c07086f701d2 0x7141ec863280a7 0x14201dc03b0a8a 0xec4e84045808a))))) (q (q (q (q (w 0x15e40118031124a 0x7c0278519008a 0xc6012800107da 0xc400883110ded) (w 0x1c52018c04300a6 0x10e000803b8266 0xba014c0290021 0x441e9848d0eea)) (q (w 0x15e406880f50002 0xfb401486b7005a 0x4018804307a6 0x7141ed801c8053) (w 0x192c000802509ea 0xf6c0108612803b 0xf4c1668649033a 0x24ec492801d09ea))) (q (q (w 0x9428c8023059a 0x13c372804f0002 0x1dc01880430052 0x224c2e640018e26) (w 0x101417880110bba 0x159c2e386050022 0x762ea831b0002 0x86394850b0839)) (q (w 0x400f85c7003a 0x214c35e401d800a 0x7c372801d0053 0xba00ec0050002) (w 0x344008840501fa 0x1c540108000805b 0xa2010c0050012 0x2438a8021005a)))) (q (q (q (w 0x760028001003a 0x39c5dc8833067d 0x7042f180b7001a 0x1d7423a80a90e8e) (w 0x175430286a90182 0xbc418d85670022 0x1400e80010926 0x1b9401b86e50012)) (q (w 0x2434a80008013 0x1405e8000801b 0x64004c009001a 0x240118001118e) (w 0x3632980098e16 0x54002804d0001 0x2004c009001a 0xec004400190a6))) (q (q (w 0x6002870f0002 0x260c3194009807e 0x9ec59e400d884e 0x243c4b2800d0932) (w 0x56c27385470eae 0x47c038876c801b 0x3434e80670296 0x37c01a870d0146)) (q (w 0x4e4045801f0d6a 0x4004802507a6 0x12c38640118dca 0x189404885cc803b) (w 0x464007800d00b2 0x14f40718159121e 0x1cc389400d89ce 0x3438b870d011a))))))) (q (q (q (q (q (w 0x4e400886e50002 0x24012801f07a6 0x9c09f400d8002 0xc5415d400f818e) (w 0x462d880e90136 0x1cc200fc0470019 0x4e400583d30032 0x36000800d003e)) (q (w 0x1c5a008c0110145 0x1a9c14040198002 0x32406d850109ba 0x36403280e700c2) (w 0x1db407980ed0632 0x34c06f80a3001e 0x37c00d401f800a 0x6e002800b01a6))) (q (q (w 0x156c0d083f506d9 0x182c051800f0632 0x37c18d801f0036 0x2c0048007091a) (w 0x2c06f801d0032 0x3e37286b50032 0x2b401e81690d39 0x16c38680010016)) (q (w 0x6400583df001a 0x3e372800f0012 0x4600080110e91 0x21c146803911b9) (w 0x2c3cc809301de 0x6945b18a3b0032 0x3a404d800d0022 0x5437b8001001e)))) (q (q (q (w 0x3e0008138801b 0x1bda008c0410d39 0x3c008800d05fe 0x1c3400c87130d6a) (w 0x2e040194011802a 0x12343ba80cd0e26 0x3c35a80190022 0x38c0ac80688023)) (q (w 0x56002800d002e 0x1fac1178b730155 0x1da00bc00d00aa 0x24c2864015802a) (w 0x252a00dc0050116 0x5c34e801b01aa 0x1bdc011808b059a 0x103400a86e500fe))) (q (q (w 0x434001803f0cf6 0x1c4c00c80930022 0x400680050e1a 0xc08080188007) (w 0x28a001c0010272 0x11ec22381e3152e 0x71c42b80128023 0x1a3c2a58a8f17b6)) (q (w 0xecc486865f0c4a 0x257c21a866d030e 0x159c131870f0fd2 0x2400387150462) (w 0x400684f70e1a 0x1e00186e5000a 0x992004c29b0019 0x3400481ff0592))))) (q (q (w 0xa6c37540098002 0xa004c00d0012 0x340038023118e 0x12ba003c0010272) (w 0x1ac38a87e912ea 0xc2b3870f0d6a 0x400280070092 0x34c20380108027)) (q (w 0x4c00c86b50e22 0x32003c00f000e 0x1c00180090056 0x1c5404f806a800f) (w 0x15c400080070e2e 0x4e400280030ace 0x61ef80770002 0x800b0031))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h94 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1130 21),Z2250,Z3310⟩,⟨(R u79 Z334 79),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3813⟩,⟨(R u79 Z551 79),Z1584,(R (R Z2694 u100 100) u124 124),Z4072⟩,⟨Z929,(R u101 Z1939 101),Z2907,Z929⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R Z2325 u105 105),Z3351⟩,⟨(R u65 Z440 65),Z1423,(R Z2483 u80 80),Z3908⟩,⟨(R Z613 u80 80),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2791,Z4120⟩,⟨Z969,(R u101 Z1995 101),(R u121 Z2977 121),Z969⟩⟩,⟨⟨(R u65 Z127 65),Z1217,(R u78 Z2365 78),Z3501⟩,⟨(R u78 Z492 78),(R u94 (R u85 Z1482 85) 94),Z2592,Z3936⟩,⟨(R u79 Z761 79),(R (R Z1760 u97 97) u100 100),Z2815,Z4146⟩,⟨Z1002,Z2047,(R u121 Z3144 121),Z1002⟩⟩,⟨⟨Z178,(R u121 Z1265 121),Z2390,Z3663⟩,⟨Z521,(R u94 Z1544 94),Z2646,Z4049⟩,⟨Z896,(R u101 Z1891 101),(R Z2855 u117 117),Z896⟩,⟨(R u85 Z1060 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3239,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R (R Z2270 u100 100) u124 124),(R Z3315 u124 124)⟩,⟨(R u79 Z346 79),Z1375,(R u79 Z2428 79),Z3820⟩,⟨(R u79 Z557 79),Z1588,Z2753,(R (R Z4103 u36 36) u100 100)⟩,⟨Z936,(R u37 Z1959 37),Z2911,Z936⟩⟩,⟨⟨Z87,Z1193,Z2335,Z3415⟩,⟨Z462,Z1431,(R Z2487 u80 80),Z3916⟩,⟨(R Z617 u80 80),(R u94 Z1643 94),Z2795,Z4125⟩,⟨Z979,(R u101 Z2000 101),(R u121 Z2981 121),Z979⟩⟩,⟨⟨Z139,Z1221,Z2369,Z3521⟩,⟨(R u78 Z498 78),(R u94 Z1527 94),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4019⟩,⟨(R u79 Z768 79),Z1785,(R Z2830 u53 53),Z4153⟩,⟨(R (R Z1015 u28 28) u148 148),Z2057,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1277 121),(R Z2408 u15 15),Z3690⟩,⟨(R Z534 u15 15),Z1553,Z2651,Z4055⟩,⟨Z901,(R u37 Z1907 37),Z2863,Z901⟩,⟨(R u21 Z1077 21),(R Z2167 u105 105),Z3261,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1159 85),(R u37 Z2278 37),Z3319⟩,⟨(R Z401 u80 80),Z1388,Z2439,Z3825⟩,⟨Z567,(R u79 Z1595 79),Z2767,(R (R Z4107 u36 36) u100 100)⟩,⟨Z945,(R u37 Z1970 37),(R u121 Z2934 121),Z945⟩⟩,⟨⟨(R u1 Z92 1),Z1200,Z2346,Z3427⟩,⟨Z475,(R Z1443 u124 124),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3924⟩,⟨(R u79 (R u78 Z648 78) 79),Z1732,(R Z2801 u117 117),Z4132⟩,⟨(R Z983 u81 81),Z2020,(R u121 Z3038 121),(R Z983 u81 81)⟩⟩,⟨⟨Z152,Z1225,(R u78 Z2373 78),Z3606⟩,⟨(R u78 Z502 78),(R u94 Z1533 94),Z2627,Z4026⟩,⟨(R (R u79 Z774 79) u80 80),Z1809,Z2839,(R (R u79 Z774 79) u80 80)⟩,⟨Z1037,(R Z2063 u100 100),(R u94 Z3193 94),Z1037⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2413,Z3742⟩,⟨Z542,Z1560,(R u60 Z2658 60),Z4061⟩,⟨Z920,(R u37 Z1913 37),(R (R Z2885 u64 64) u184 184),Z920⟩,⟨(R u94 (R u85 Z1104 85) 94),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3293,(R u94 (R u85 Z1104 85) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1169 85),(R u101 Z2310 101),Z3325⟩,⟨(R u1 Z408 1),Z1392,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3895⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2771,Z4114⟩,⟨(R Z957 u17 17),(R u101 Z1985 101),(R u121 Z2939 121),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),Z1213,Z2358,Z3491⟩,⟨(R u78 Z486 78),Z1447,Z2588,Z3930⟩,⟨(R u94 (R u78 Z705 78) 94),Z1756,Z2806,Z4139⟩,⟨Z990,(R Z2033 u36 36),(R u121 Z3132 121),Z990⟩⟩,⟨⟨(R Z164 u36 36),Z1230,Z2383,Z3641⟩,⟨Z512,(R u94 (R u78 Z1540 78) 94),Z2642,Z4041⟩,⟨Z796,(R (R Z1815 u97 97) u100 100),Z2849,Z796⟩,⟨Z1041,(R u57 (R u41 Z2076 41) 57),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1041⟩⟩,⟨⟨(R u78 Z291 78),Z1341,(R u79 Z2417 79),Z3752⟩,⟨Z546,(R Z1574 u15 15),Z2674,Z4068⟩,⟨Z924,(R u101 Z1935 101),Z2897,Z924⟩,⟨(R u94 (R u85 Z1110 85) 94),(R Z2218 u105 105),Z3300,(R u94 (R u85 Z1110 85) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1131 21),Z2253,(R Z3311 u124 124)⟩,⟨(R u79 Z335 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2425,Z3814⟩,⟨Z554,(R u79 Z1585 79),(R (R Z2697 u100 100) u124 124),Z4075⟩,⟨(R Z930 u81 81),(R u101 Z1941 101),Z2908,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2329,Z3357⟩,⟨(R u65 Z446 65),Z1425,(R Z2484 u80 80),Z3909⟩,⟨(R Z614 u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2792,Z4122⟩,⟨Z970,(R u101 Z1996 101),(R u121 Z2978 121),Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1218,Z2366,Z3505⟩,⟨Z495,(R u85 Z1488 85),Z2593,Z3938⟩,⟨(R u79 Z763 79),(R (R Z1761 u97 97) u100 100),Z2823,Z4147⟩,⟨(R (R Z1011 u28 28) u148 148),Z2051,(R u121 Z3150 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z179,(R u121 Z1268 121),Z2394,Z3665⟩,⟨Z522,(R u94 (R u78 Z1545 78) 94),Z2647,Z4050⟩,⟨Z897,(R u101 Z1895 101),(R Z2856 u117 117),Z897⟩,⟨(R u85 Z1066 85),(R Z2164 u105 105),Z3258,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R (R Z2273 u100 100) u124 124),(R Z3316 u124 124)⟩,⟨(R Z349 u69 69),Z1381,Z2429,Z3821⟩,⟨Z558,(R u79 Z1589 79),Z2764,(R (R Z4104 u36 36) u100 100)⟩,⟨Z941,(R u37 Z1960 37),(R u121 Z2930 121),Z941⟩⟩,⟨⟨Z88,Z1196,Z2340,Z3418⟩,⟨Z469,Z1434,(R u121 Z2516 121),Z3917⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u94 Z1645 94),Z2796,Z4126⟩,⟨Z980,Z2009,(R u121 Z2982 121),Z980⟩⟩,⟨⟨Z141,Z1222,(R u78 Z2370 78),Z3524⟩,⟨Z499,(R u94 (R u78 Z1529 78) 94),(R (R (R Z2616 u49 49) u59 59) u179 179),(R (R Z4022 u36 36) u100 100)⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1787 u33 33) u36 36),(R Z2832 u53 53),Z4163⟩,⟨Z1020,(R Z2058 u100 100),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z1020⟩⟩,⟨⟨(R Z191 u100 100),Z1288,Z2409,Z3694⟩,⟨(R Z538 u15 15),Z1554,(R u60 Z2652 60),Z4056⟩,⟨Z903,(R u37 Z1908 37),(R (R Z2880 u64 64) u184 184),Z903⟩,⟨(R u21 Z1080 21),(R Z2168 u105 105),Z3262,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1166 85),(R u41 (R u37 Z2281 37) 41),Z3321⟩,⟨(R Z403 u80 80),Z1389,Z2444,Z3854⟩,⟨Z576,(R u79 Z1596 79),Z2768,(R (R Z4110 u36 36) u100 100)⟩,⟨Z946,(R u37 Z1972 37),(R u121 Z2935 121),Z946⟩⟩,⟨⟨(R u1 Z102 1),Z1201,(R Z2351 u14 14),Z3428⟩,⟨Z479,(R Z1444 u124 124),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3925⟩,⟨(R u78 Z651 78),(R (R Z1734 u33 33) u36 36),(R Z2802 u117 117),Z4133⟩,⟨(R Z985 u81 81),Z2025,(R u121 Z3039 121),(R Z985 u81 81)⟩⟩,⟨⟨Z155,Z1226,(R u78 Z2374 78),Z3608⟩,⟨(R u78 Z503 78),(R u94 (R u78 Z1536 78) 94),Z2630,Z4030⟩,⟨(R (R u79 Z775 79) u80 80),Z1811,Z2840,(R (R u79 Z775 79) u80 80)⟩,⟨Z1038,(R u57 (R u41 Z2067 41) 57),Z3205,Z1038⟩⟩,⟨⟨Z285,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2414,Z3746⟩,⟨(R u79 Z543 79),Z1562,Z2660,Z4063⟩,⟨Z921,(R u101 Z1932 101),Z2887,Z921⟩,⟨(R u85 Z1106 85),Z2205,Z3294,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R u101 Z2316 101),Z3326⟩,⟨(R u41 (R u1 Z415 1) 41),Z1393,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3902⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1606,(R Z2776 u53 53),Z4115⟩,⟨(R Z959 u17 17),(R u101 Z1986 101),(R u121 Z2941 121),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1214,(R u78 Z2359 78),Z3495⟩,⟨Z488,(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),Z2589,Z3931⟩,⟨(R u94 (R u78 Z707 78) 94),Z1757,Z2811,Z4140⟩,⟨Z993,(R Z2034 u36 36),(R u121 Z3137 121),Z993⟩⟩,⟨⟨Z172,Z1231,Z2385,Z3649⟩,⟨Z515,(R u94 Z1541 94),Z2643,Z4042⟩,⟨Z797,(R u37 Z1873 37),Z2850,Z797⟩,⟨(R u21 Z1044 21),(R u57 (R u41 Z2080 41) 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u21 Z1044 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1358,(R u79 Z2418 79),Z3755⟩,⟨Z547,(R Z1579 u15 15),Z2677,Z4069⟩,⟨Z925,(R u101 Z1936 101),Z2901,Z925⟩,⟨(R u94 (R u85 Z1111 85) 94),(R Z2219 u105 105),Z3304,(R u94 (R u85 Z1111 85) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1133 21),Z2256,(R Z3312 u124 124)⟩,⟨(R u79 Z343 79),Z1369,(R u79 Z2426 79),Z3816⟩,⟨(R u79 Z555 79),Z1586,(R (R Z2698 u100 100) u124 124),Z4077⟩,⟨(R Z932 u81 81),Z1957,Z2909,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1190,Z2330,Z3359⟩,⟨(R Z455 u105 105),Z1426,(R Z2485 u80 80),Z3910⟩,⟨Z615,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2793,Z4123⟩,⟨Z971,(R u101 Z1997 101),(R u121 Z2979 121),Z971⟩⟩,⟨⟨(R u65 Z129 65),Z1219,Z2367,Z3517⟩,⟨(R u78 Z496 78),(R u85 Z1490 85),Z2594,Z3939⟩,⟨(R u79 Z765 79),Z1765,Z2824,Z4150⟩,⟨(R (R Z1013 u28 28) u148 148),Z2052,(R Z3155 u117 117),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z181,(R u121 Z1271 121),Z2399,Z3668⟩,⟨Z528,(R u94 (R u78 Z1546 78) 94),Z2648,(R (R Z4053 u36 36) u100 100)⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2858 u117 117),Z898⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2165 u105 105),Z3259,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1156 85),(R (R Z2274 u100 100) u124 124),Z3317⟩,⟨Z371,Z1384,Z2435,Z3823⟩,⟨Z565,(R u79 Z1591 79),Z2765,(R (R Z4105 u36 36) u100 100)⟩,⟨Z943,(R u37 Z1961 37),(R u121 Z2931 121),Z943⟩⟩,⟨⟨(R u1 Z90 1),Z1197,Z2341,Z3424⟩,⟨Z473,Z1437,Z2541,Z3922⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1657 u80 80),Z2797,Z4129⟩,⟨Z981,Z2011,(R u121 Z3036 121),Z981⟩⟩,⟨⟨Z146,Z1223,(R u78 Z2371 78),Z3525⟩,⟨Z500,(R u94 Z1530 94),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4023⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1788 u33 33) u36 36),Z2837,Z4164⟩,⟨Z1029,(R Z2060 u100 100),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z1029⟩⟩,⟨⟨(R Z192 u100 100),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),Z2411,Z3697⟩,⟨(R u79 Z539 79),Z1557,Z2654,Z4057⟩,⟨(R Z906 u17 17),(R u37 Z1910 37),(R (R Z2881 u64 64) u184 184),(R Z906 u17 17)⟩,⟨(R u21 Z1083 21),Z2170,Z3263,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1167 85),(R u41 (R u37 Z2287 37) 41),Z3322⟩,⟨(R Z404 u80 80),Z1390,Z2450,Z3866⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1597,Z2769,(R (R Z4112 u36 36) u100 100)⟩,⟨Z954,(R u37 Z1974 37),(R u121 Z2936 121),Z954⟩⟩,⟨⟨(R u1 Z103 1),Z1202,(R Z2354 u14 14),Z3445⟩,⟨(R Z481 u14 14),(R Z1445 u124 124),(R (R Z2567 u58 58) u178 178),(R (R Z3928 u36 36) u100 100)⟩,⟨(R u78 Z702 78),(R (R Z1735 u33 33) u36 36),(R Z2803 u117 117),Z4134⟩,⟨(R Z988 u81 81),Z2026,(R u121 Z3040 121),(R Z988 u81 81)⟩⟩,⟨⟨Z158,Z1227,(R u78 Z2375 78),Z3613⟩,⟨(R u78 Z504 78),(R u94 Z1537 94),Z2639,Z4035⟩,⟨Z794,(R (R Z1813 u97 97) u100 100),Z2841,Z794⟩,⟨Z1039,(R u57 (R u41 Z2070 41) 57),Z3211,Z1039⟩⟩,⟨⟨(R u78 Z287 78),(R u94 Z1325 94),(R u79 Z2415 79),Z3747⟩,⟨(R u79 Z544 79),Z1566,(R u60 Z2662 60),Z4064⟩,⟨Z922,(R u101 Z1933 101),Z2888,Z922⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2214,Z3298,(R u94 (R u85 Z1107 85) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R u101 Z2317 101),Z3327⟩,⟨(R u41 (R u1 Z421 1) 41),Z1421,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3906 u36 36) u100 100)⟩,⟨Z600,Z1614,(R Z2778 u53 53),Z4116⟩,⟨(R Z962 u17 17),(R u101 Z1987 101),(R u121 Z2943 121),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),Z1215,Z2361,Z3496⟩,⟨Z489,(R u94 (R u85 Z1475 85) 94),Z2590,Z3932⟩,⟨(R u94 (R u78 Z714 78) 94),Z1758,Z2812,Z4141⟩,⟨Z995,Z2045,(R u121 Z3138 121),Z995⟩⟩,⟨⟨Z173,Z1233,Z2387,Z3651⟩,⟨Z516,(R u94 (R u78 Z1542 78) 94),Z2644,Z4043⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851,Z883⟩,⟨(R u21 Z1046 21),(R u41 (R Z2086 u33 33) 41),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2420,Z3756⟩,⟨Z548,(R u79 Z1582 79),Z2680,Z4070⟩,⟨Z927,(R u101 Z1937 101),Z2903,Z927⟩,⟨(R u85 Z1112 85),(R Z2220 u105 105),Z3305,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),Z2262,(R Z3313 u124 124)⟩,⟨(R u79 Z344 79),Z1373,(R u79 Z2427 79),Z3817⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),(R (R Z2699 u100 100) u124 124),Z4078⟩,⟨(R Z934 u81 81),Z1958,Z2910,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),Z1191,Z2332,Z3412⟩,⟨Z459,Z1428,(R Z2486 u80 80),Z3914⟩,⟨(R Z616 u80 80),(R u94 Z1636 94),Z2794,Z4124⟩,⟨Z972,(R u101 Z1998 101),(R u121 Z2980 121),Z972⟩⟩,⟨⟨(R u65 Z130 65),Z1220,(R u78 Z2368 78),Z3519⟩,⟨(R u78 Z497 78),(R u85 Z1493 85),Z2613,Z4018⟩,⟨(R u79 Z767 79),Z1782,(R Z2829 u53 53),Z4152⟩,⟨(R (R Z1014 u28 28) u148 148),Z2053,Z3158,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z184,(R u121 Z1274 121),(R Z2404 u15 15),Z3670⟩,⟨Z532,(R u94 Z1548 94),(R u60 Z2649 60),Z4054⟩,⟨Z899,Z1905,Z2859,Z899⟩,⟨Z1076,(R Z2166 u105 105),Z3260,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1157 85),(R (R Z2275 u100 100) u124 124),Z3318⟩,⟨(R Z400 u80 80),Z1385,Z2437,Z3824⟩,⟨Z566,Z1592,Z2766,(R (R Z4106 u36 36) u100 100)⟩,⟨Z944,(R u37 Z1969 37),(R u121 Z2932 121),Z944⟩⟩,⟨⟨(R u1 Z91 1),Z1199,Z2343,Z3425⟩,⟨Z474,(R Z1442 u124 124),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3923⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,Z2798,Z4131⟩,⟨Z982,Z2019,(R u121 Z3037 121),Z982⟩⟩,⟨⟨Z149,Z1224,Z2372,Z3545⟩,⟨Z501,(R u94 (R u78 Z1532 78) 94),(R (R Z2619 u59 59) u179 179),Z4025⟩,⟨(R (R u79 Z773 79) u80 80),Z1808,Z2838,Z4167⟩,⟨Z1036,(R Z2062 u100 100),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1036⟩⟩,⟨⟨(R Z193 u100 100),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R u79 Z2412 79),Z3701⟩,⟨Z541,Z1558,(R u60 Z2656 60),Z4058⟩,⟨(R Z908 u17 17),(R u37 Z1911 37),(R (R Z2884 u64 64) u184 184),(R Z908 u17 17)⟩,⟨(R u85 Z1103 85),(R u41 Z2181 41),Z3292,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1168 85),(R u101 Z2304 101),Z3323⟩,⟨(R Z405 u80 80),Z1391,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1598 79),Z2770,(R (R Z4113 u36 36) u100 100)⟩,⟨Z956,(R Z1983 u167 167),(R u121 Z2938 121),Z956⟩⟩,⟨⟨(R u1 Z104 1),Z1205,Z2356,Z3488⟩,⟨(R Z484 u14 14),(R Z1446 u124 124),Z2579,Z3929⟩,⟨(R u94 (R u78 Z703 78) 94),Z1755,(R Z2804 u117 117),Z4137⟩,⟨Z989,Z2031,(R u121 Z3041 121),Z989⟩⟩,⟨⟨(R Z163 u36 36),Z1228,Z2382,Z3639⟩,⟨Z505,(R u94 (R u78 Z1538 78) 94),Z2641,(R (R Z4038 u36 36) u100 100)⟩,⟨Z795,(R (R Z1814 u97 97) u100 100),Z2842,Z795⟩,⟨Z1040,(R u57 (R u41 Z2074 41) 57),Z3231,Z1040⟩⟩,⟨⟨(R u78 Z288 78),Z1338,Z2416,Z3749⟩,⟨(R u79 Z545 79),Z1571,(R u60 Z2665 60),(R (R Z4067 u36 36) u100 100)⟩,⟨Z923,(R u101 Z1934 101),Z2892,Z923⟩,⟨(R u85 Z1109 85),(R Z2217 u105 105),Z3299,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1180,(R u101 Z2322 101),Z3328⟩,⟨(R u65 Z434 65),Z1422,Z2467,Z3907⟩,⟨(R Z612 u80 80),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2790,Z4117⟩,⟨Z967,(R u101 Z1988 101),(R u121 (R Z2945 u105 105) 121),Z967⟩⟩,⟨⟨(R u65 Z126 65),Z1216,(R u78 Z2362 78),Z3500⟩,⟨(R u78 Z491 78),(R u94 (R u85 Z1481 85) 94),Z2591,Z3933⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z1759 u97 97) u100 100),Z2814,Z4144⟩,⟨Z1001,Z2046,(R u121 Z3143 121),Z1001⟩⟩,⟨⟨Z175,Z1234,Z2388,Z3661⟩,⟨Z520,(R u94 (R u78 Z1543 78) 94),Z2645,Z4046⟩,⟨Z894,(R u101 Z1889 101),Z2852,Z894⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z332,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3810⟩,⟨(R u79 Z550 79),Z1583,Z2686,Z4071⟩,⟨Z928,(R u101 Z1938 101),Z2906,Z928⟩,⟨Z1129,(R Z2222 u105 105),Z3306,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
