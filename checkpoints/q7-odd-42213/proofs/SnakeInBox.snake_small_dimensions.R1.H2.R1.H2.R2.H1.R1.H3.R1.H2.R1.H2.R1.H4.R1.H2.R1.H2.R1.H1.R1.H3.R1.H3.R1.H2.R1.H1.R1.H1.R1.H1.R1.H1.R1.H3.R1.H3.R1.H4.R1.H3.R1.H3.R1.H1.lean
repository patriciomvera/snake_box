import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s2595109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876611) (lf 57349) (lf 57349)) (lf 4362477615) (lf 8043744303020015894674) (lf 141304358772929)) (node (lf 918828891648401540) (lf 35738221977645) (lf 139103322218701) (lf 3473719)) (node (lf 119857237680274) (lf 106115557171361) (lf 9076870068535266394310) (lf 3506535)) (node (lf 10920688686960707141640) (lf 1053962173398220994) (lf 811091) (lf 15771861020))) (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 1466419) (lf 188022327492678) (lf 3547567)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 6510338127) (lf 3227973)) (node (lf 8117414157133615939724) (lf 1728707) (lf 8121032745) (lf 3375481)) (node (lf 385069) (lf 1695823) (lf 17114783959) (lf 983075))) (node (node (node (lf 9597689991) (lf 15772467302) (lf 9597689991) (lf 9597689991)) (lf 101716973625493) (lf 14832853147) (lf 3359007)) (node (lf 1946329093) (lf 4362592315) (lf 1843297) (lf 3260747)) (node (lf 1466531) (lf 6912794631) (lf 13429788191944845393964) (lf 3383707)) (node (lf 4094042157) (lf 16040845519) (lf 17114816731) (lf 139649252048936))) (node (node (lf 139273) (lf 1531963) (lf 68725987057693) (lf 3244331)) (node (lf 810733704834072708) (lf 140200686117039) (lf 15906709669) (lf 3391835)) (node (lf 6641602578041397330052) (lf 1477237857080344584) (lf 131407143362735) (lf 126453501706256)) (node (lf 7449485359) (lf 114912791199888) (lf 1139548160517701820) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 983107) (lf 1106053) (lf 1106053)) (lf 4362477609) (lf 1531274456545771588) (lf 3187075)) (node (lf 9961593105863934074886) (lf 68723839311917) (lf 121510330736797) (lf 3277117)) (node (lf 1286173) (lf 9445602264933595545776) (lf 9076870068535266164902) (lf 3211631)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 2056439) (lf 11275624488))) (node (node (node (lf 78582687194285503361908741) (lf 14362173526) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 417811) (lf 9076798001593970114710) (lf 3457297)) (node (lf 10109185075051814354963) (lf 139101174472885) (lf 8523604059) (lf 3227975)) (node (lf 157236471218190) (lf 5704818693) (lf 893035) (lf 3473785)) (node (lf 1433773) (lf 6375989319) (lf 3080313) (lf 98967321215016))) (node (node (node (lf 10134610055) (lf 983147) (lf 10134610055) (lf 10134610055)) (lf 828761849185206420) (lf 1810525) (lf 3227941)) (node (lf 5704425477) (lf 8523358271) (lf 193520556818512) (lf 3277139)) (node (lf 29139809902597) (lf 127008023109831) (lf 139104127393965) (lf 3506559)) (node (lf 7315234853) (lf 1712209) (lf 2072701) (lf 116560312827956))) (node (node (lf 92918464454789) (lf 8254890043) (lf 105180088500219139439820828) (lf 3391789)) (node (lf 18790645768) (lf 35738356260913) (lf 127558517031076) (lf 3342685)) (node (lf 6912548903) (lf 647235) (lf 7449976913) (lf 138548129792016)) (node (lf 7449600047) (lf 5839167571) (lf 1720444884832075870) (lf 15772155968)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 106114751783081) (lf 117112149942421) (lf 3260675)) (node (lf 113261375774854) (lf 68723570810909) (lf 1826911) (lf 3375425)) (node (lf 103914654638235) (lf 9445602263833815416992) (lf 860263) (lf 3441009)) (node (lf 128105521160357) (lf 14027432133) (lf 2056419) (lf 1335363))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 837768498751226002) (lf 1835220) (lf 3375385)) (node (lf 10403111059) (lf 103915996946589) (lf 8523604047) (lf 3408201)) (node (lf 123705863938193) (lf 14295801989) (lf 1941739) (lf 3219847)) (node (lf 1433763) (lf 100949364644900102929432590) (lf 8523849851) (lf 116559507521576))) (node (node (node (lf 13356032135) (lf 17046683755) (lf 13356032135) (lf 13356032135)) (lf 20804255794) (lf 68725718605909) (lf 3227943)) (node (lf 83418980840616371454885892) (lf 516155) (lf 17248821471) (lf 3490133)) (node (lf 10773132750418740527108) (lf 963883583311200390) (lf 7449927759) (lf 92368640737296)) (node (lf 12684992677) (lf 6510223437) (lf 1711436586065559612) (lf 12080472116))) (node (node (lf 86321394720901) (lf 16845856923) (lf 139103322218715) (lf 3391797)) (node (lf 18790645768) (lf 175926223028272) (lf 61029808365607) (lf 3440993)) (node (lf 6912532487) (lf 1679555) (lf 1657385143260479536) (lf 105563585773596)) (node (lf 12819226791) (lf 5839151123) (lf 9445881521099734106334) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 97318390276241) (lf 1761367) (lf 3391749)) (node (lf 6493974569610265067656) (lf 106115557187765) (lf 53332690001999) (lf 3506497)) (node (lf 103914386137229) (lf 680003) (lf 7047274537) (lf 3539313)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 1859763) (lf 15033720928))) (node (node (node (lf 1105927) (lf 15033368672) (lf 1105927) (lf 1105927)) (lf 1387141674136125460) (lf 8255152219) (lf 3490073)) (node (lf 1946329107) (lf 7084401006900703232156) (lf 140202833862863) (lf 3539273)) (node (lf 319523) (lf 6912860231) (lf 1941613) (lf 3441021)) (node (lf 1925307) (lf 14027448463) (lf 8523833403) (lf 11275165736))) (node (node (node (lf 2751537159) (lf 139654889193596) (lf 2751537159) (lf 2751537159)) (lf 106115288703145) (lf 68725987057749) (lf 3457321)) (node (lf 99516339626117) (lf 8523341871) (lf 9445746397716005126304) (lf 3424599)) (node (lf 12148088997) (lf 5436399625) (lf 7449731119) (lf 13087408144)) (node (lf 8707709976289488437388) (lf 663569) (lf 141304224653501) (lf 139650057355316))) (node (node (lf 95118293049477) (lf 35738222026781) (lf 139103053766813) (lf 3522869)) (node (lf 10404369013426366930962) (lf 141300197744829) (lf 13208364209916567371814) (lf 3539297)) (node (lf 127004935774343) (lf 1794255) (lf 1657384043480219696) (lf 117658213859356)) (node (lf 16040452239) (lf 14295916691) (lf 9445881518900173848766) (lf 15033172035))))) (node (node (node (node (node (lf 155655) (lf 1925187) (lf 155655) (lf 155655)) (lf 3288719377) (lf 1744981) (lf 141304224555201)) (node (lf 918828892453707908) (lf 35738221977629) (lf 123709890863261) (lf 3506487)) (node (lf 119859250954395) (lf 141300197728433) (lf 9076870068535266394278) (lf 3539303)) (node (lf 10920940892388331929636) (lf 1679437) (lf 811059) (lf 10469965852))) (node (node (node (lf 2483200005) (lf 139652204838996) (lf 2483200005) (lf 2483200005)) (lf 434227) (lf 188022797295686) (lf 3383707)) (node (lf 1204243) (lf 139100906021021) (lf 8523620447) (lf 3293509)) (node (lf 8117414157133615890572) (lf 1859779) (lf 15638257833) (lf 3408249)) (node (lf 483373) (lf 5436465223) (lf 16577781975) (lf 1335416))) (node (node (node (lf 10134560903) (lf 15436021862) (lf 10134560903) (lf 10134560903)) (lf 103915996881045) (lf 14967070875) (lf 3490079)) (node (lf 3557007381) (lf 69823350956091) (lf 53332690051153) (lf 3293515)) (node (lf 1859747) (lf 56630687948871) (lf 16980484301) (lf 3408255)) (node (lf 3288702989) (lf 14966972559) (lf 17114816699) (lf 105565196386356))) (node (node (lf 2751602697) (lf 4228358203) (lf 68725718556749) (lf 3260715)) (node (lf 954848892909928580) (lf 105565935583406) (lf 15906414757) (lf 3178845)) (node (lf 1368103) (lf 1477237857751449608) (lf 140203773255855) (lf 9664552976)) (node (lf 4228243495) (lf 123159329751184) (lf 1153060608667254972) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 1597560) (lf 1204357) (lf 1204357)) (lf 3288670225) (lf 1531274456545771540) (lf 3195139)) (node (lf 96216999387271) (lf 68723839311901) (lf 139103053717661) (lf 3309885)) (node (lf 51129237069845) (lf 9445602264933595545760) (lf 9076870067985174806694) (lf 3285391)) (node (lf 97318121824421) (lf 6241755205) (lf 2023651) (lf 12080930868))) (node (node (node (lf 9463472261) (lf 15772336214) (lf 9463472261) (lf 9463472261)) (lf 12550840499) (lf 15101255893) (lf 3358995)) (node (lf 10134659219) (lf 106115557073053) (lf 69825364418639) (lf 3293511)) (node (lf 157236471513114) (lf 11953868503918561476612) (lf 909419) (lf 3506553)) (node (lf 1417379) (lf 5302181903) (lf 25233924200) (lf 105564391079976))) (node (node (node (lf 11208351879) (lf 1925240) (lf 11208351879) (lf 11208351879)) (lf 846776247694688404) (lf 53332555817045) (lf 3309861)) (node (lf 5704687637) (lf 4362592303) (lf 193520556802128) (lf 3375445)) (node (lf 10773132750418941878306) (lf 118211393151111) (lf 1135037413930401964) (lf 3539327)) (node (lf 7315365933) (lf 6510223439) (lf 68726792364093) (lf 117659824472116))) (node (node (lf 92368171745412) (lf 12819341499) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 2293780) (lf 1441187619047702576) (lf 129757540286628) (lf 3318163)) (node (lf 56627600613383) (lf 745551) (lf 7449976881) (lf 10940022812)) (node (lf 11879702695) (lf 6107603027) (lf 1720444884832075838) (lf 12885884992)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 97318524493969) (lf 14832804037) (lf 3293443)) (node (lf 26939175854089) (lf 68723570745373) (lf 53332690034775) (lf 3408193)) (node (lf 86322065875085) (lf 1597507) (lf 7047274537) (lf 3457393)) (node (lf 128105521225897) (lf 15906513101) (lf 2056403) (lf 1597603))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 1794139) (lf 3408153)) (node (lf 12013756563) (lf 139100905971885) (lf 140202833862875) (lf 3424585)) (node (lf 123708011454621) (lf 954875284410613892) (lf 1958123) (lf 3375485)) (node (lf 1532079) (lf 14027448519) (lf 8389615707) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 20804157478) (lf 51133398294557) (lf 3309863)) (node (lf 99516339626131) (lf 8523341883) (lf 17248821469) (lf 3539285)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 7449927727) (lf 98965710602256)) (node (lf 15906218149) (lf 663629) (lf 1711436585126035516) (lf 15772057652))) (node (node (lf 95118293082253) (lf 9224227824150620029082) (lf 123709890977949) (lf 3424565)) (node (lf 1269787) (lf 175926223011888) (lf 56631493189671) (lf 3473761)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 13577299093589848621104) (lf 10469531676)) (node (lf 11745419407) (lf 102157552558725185994768402) (lf 9445881521099734106302) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 14227955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751766673) (lf 52232641470535) (lf 3416479)) (node (lf 7674566190327676371080) (lf 106115557187741) (lf 69825498701911) (lf 3522881)) (node (lf 6936696433977169445004) (lf 811075) (lf 991337) (lf 3359091)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 1728691) (lf 15436374118))) (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (lf 1387137825643986964) (lf 6376087635) (lf 3522841)) (node (lf 3556941843) (lf 9298023808194401632412) (lf 140202699612375) (lf 3162443)) (node (lf 417827) (lf 5302181895) (lf 8389501005) (lf 3473789)) (node (lf 1053944579064430754) (lf 14966972615) (lf 17114833147) (lf 15771959336))) (node (node (lf 2751537157) (lf 12886417588) (lf 53332555767837) (lf 3522857)) (node (lf 117108525670533) (lf 1040447) (lf 1859683) (lf 3473751)) (node (lf 11342749829) (lf 5436383241) (lf 110621361574202983892762670) (lf 116557896908816)) (node (lf 1433647) (lf 123709085573265) (lf 1153060609606910172) (lf 12885450816))) (node (node (lf 112710479093893) (lf 68723839311931) (lf 123709890928845) (lf 3359031)) (node (lf 120407060603027) (lf 106115691389105) (lf 13208337187768711561254) (lf 3359079)) (node (lf 127005338427527) (lf 1925327) (lf 1007715) (lf 123155772080156)) (node (lf 8781505959783715618958) (lf 14698602707) (lf 9408965512754617893054) (lf 15033983072))))) (node (node (node (node (node (lf 548871) (lf 1597547) (lf 548871) (lf 548871)) (lf 3288703017) (lf 51132995625029) (lf 141304291655872)) (node (lf 1171471) (lf 68723839311925) (lf 139103322218653) (lf 3522871)) (node (lf 981886983818403986) (lf 141300197695665) (lf 8781695141208057757862) (lf 3309933)) (node (lf 10920940888539839889416) (lf 5436448837) (lf 679987) (lf 138548935098396))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 3959857203) (lf 14967038151) (lf 3326221)) (node (lf 3422724115) (lf 106115557138605) (lf 69825364451415) (lf 3342661)) (node (lf 6375858203) (lf 1613893) (lf 15638249640) (lf 3424633)) (node (lf 483375) (lf 6376005711) (lf 25233924200) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 846777897163571364) (lf 16846119067) (lf 3522847)) (node (lf 5704491029) (lf 4362592303) (lf 1585320401457348688) (lf 3342667)) (node (lf 1351717) (lf 56630687883271) (lf 16980484269) (lf 3441023)) (node (lf 7315267629) (lf 16040714383) (lf 16846119099) (lf 12080144436))) (node (node (lf 335881) (lf 4094124083) (lf 68725718556701) (lf 3309867)) (node (lf 954862087049461892) (lf 139650796044462) (lf 129757943185604) (lf 3277149)) (node (lf 3154452519) (lf 1477237857751433224) (lf 1076488969238724782) (lf 15771762704)) (node (lf 3154436111) (lf 123159329734800) (lf 2089087) (lf 126456722931776)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 4362477585) (lf 1531270608053633044) (lf 3227907)) (node (lf 113809185431687) (lf 33538661785629) (lf 139103053652125) (lf 3326269)) (node (lf 51129237020685) (lf 9445602264933595480224) (lf 1908841) (lf 3342703)) (node (lf 128104984289447) (lf 7315497029) (lf 2023635) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 14362280022) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 1753300) (lf 3490067)) (node (lf 10403094675) (lf 139101174472877) (lf 6376054863) (lf 3342663)) (node (lf 157236471513102) (lf 14295867589) (lf 876643) (lf 3539321)) (node (lf 1532077) (lf 7449862223) (lf 25233924200) (lf 11274838056))) (node (node (node (lf 13355835527) (lf 16912449643) (lf 13355835527) (lf 13355835527)) (lf 846777897163456660) (lf 68725987057755) (lf 3162407)) (node (lf 46732801187861) (lf 69823350956079) (lf 15101321437) (lf 3391829)) (node (lf 10773096719422698307588) (lf 127007486173319) (lf 1957999) (lf 85771570872336)) (node (lf 90673421238059478307602444) (lf 663631) (lf 1711436586065690716) (lf 123157382692916))) (node (node (lf 9887797121271134814221) (lf 12685107355) (lf 105181121517887267174711324) (lf 3309873)) (node (lf 18790645768) (lf 1441187619047702576) (lf 129757942939812) (lf 3375457)) (node (lf 3154436103) (lf 12175328519692063703106) (lf 7315529777) (lf 92369446043676)) (node (lf 12819243183) (lf 5704933395) (lf 1720444884831944766) (lf 138551351017536)))) (node (node (node (node (lf 1597575) (lf 117661971955796) (lf 1597575) (lf 1597575)) (lf 106114751783057) (lf 14295802005) (lf 3326211)) (node (lf 10035389073414974177288) (lf 95507501207548606221221916) (lf 69825498701915) (lf 3440961)) (node (lf 103914386186389) (lf 565315) (lf 8121032807) (lf 3482023)) (node (lf 128105521160329) (lf 14027432077) (lf 2056371) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 15033262176) (lf 13221666949) (lf 13221666949)) (lf 33538661720085) (lf 6376104027) (lf 3424537)) (node (lf 14161240211) (lf 139100905971869) (lf 123710025162959) (lf 3457353)) (node (lf 123708011454609) (lf 1630279) (lf 1925347) (lf 3391869)) (node (lf 1925295) (lf 14966989007) (lf 8389615675) (lf 123156577386536))) (node (node (node (lf 2751537159) (lf 16912449656) (lf 2751537159) (lf 2751537159)) (lf 20804255782) (lf 68725718605853) (lf 3326247)) (node (lf 117108525670547) (lf 8523341883) (lf 15101304993) (lf 3359063)) (node (lf 11611218085) (lf 5436399685) (lf 8523735119) (lf 105562780467216)) (node (lf 15906349229) (lf 6510223437) (lf 139105067180253) (lf 12080578612))) (node (node (lf 112710479126669) (lf 1548349) (lf 139103053766869) (lf 3473717)) (node (lf 6107144219) (lf 106115691421881) (lf 61029808136231) (lf 3490145)) (node (lf 96218610196615) (lf 1925325) (lf 1657385143260282928) (lf 13087506460)) (node (lf 16040452263) (lf 14430150867) (lf 9445881521099733975230) (lf 14362001475)))) (node (node (node (node (lf 1409359877) (lf 15772319828) (lf 1409359877) (lf 1409359877)) (lf 106114751733905) (lf 1540282755446358086) (lf 3449251)) (node (lf 7674638256168252850316) (lf 139101174472891) (lf 6510338135) (lf 3547567)) (node (lf 8117288054694580748428) (lf 1614019) (lf 8121032745) (lf 3391859)) (node (lf 8560118005452542083208) (lf 15906480269) (lf 1126035161941164210) (lf 1335403))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 1387141674136010772) (lf 8255168603) (lf 3244315)) (node (lf 5704425491) (lf 1564735) (lf 140202699579599) (lf 3195211)) (node (lf 1351843) (lf 6912925767) (lf 8389500973) (lf 3539325)) (node (lf 1417261) (lf 16040714439) (lf 16980599003) (lf 11275272232))) (node (node (lf 73733) (lf 12416614568) (lf 68725987057741) (lf 3162411)) (node (lf 117110136348821) (lf 8523341871) (lf 1892579) (lf 3490135)) (node (lf 12148121765) (lf 1477237857751449668) (lf 140203773452495) (lf 117657408552976)) (node (lf 3288719399) (lf 123709085556881) (lf 1153060609606910140) (lf 13087801408))) (node (node (lf 112711552966797) (lf 68723570860085) (lf 139103322218709) (lf 3408183)) (node (lf 120409073885339) (lf 141300197744825) (lf 13208364209916567142438) (lf 3424615)) (node (lf 783718705347707014) (lf 1794243) (lf 1007699) (lf 126454307012636)) (node (lf 1450033) (lf 14430134419) (lf 141304359002337) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4362477613) (lf 51132995510293) (lf 141304157438144)) (node (lf 1140973575) (lf 35738221912093) (lf 139103053717709) (lf 3178813)) (node (lf 119859250946194) (lf 7121298999747529801888) (lf 9076843046387410583718) (lf 3342701)) (node (lf 10920940892388331929608) (lf 6241787981) (lf 1666398938913718322) (lf 139648446742556))) (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 483379) (lf 14430036119) (lf 3211535)) (node (lf 5570207763) (lf 106115557138589) (lf 6376087639) (lf 3211591)) (node (lf 157234323734542) (lf 5704884293) (lf 1925227) (lf 3449251)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 25233924200) (lf 17046986878))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3178789)) (node (lf 3556941829) (lf 532543) (lf 193520556818524) (lf 3359055)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 15906480301) (lf 3473791)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 9372081034554964132026) (lf 13087703092))) (node (node (lf 92918464454791) (lf 4094124059) (lf 68725718491165) (lf 3326251)) (node (lf 10134634630) (lf 1581121) (lf 129757943185572) (lf 3293533)) (node (lf 2751782919) (lf 647245) (lf 1144045712696787118) (lf 9664659472)) (node (lf 7449468967) (lf 1728595) (lf 69826438225983) (lf 12885778496)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 91880723694654925561987088) (lf 1531274456545656852) (lf 3252619)) (node (lf 113811198713999) (lf 68723570810925) (lf 9298154428528259072156) (lf 3350935)) (node (lf 51131384569877) (lf 9445602264933327044768) (lf 8121032807) (lf 3375473)) (node (lf 128104984289445) (lf 7315628109) (lf 2023603) (lf 548899))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 1835222) (lf 3277077)) (node (lf 14161191059) (lf 139101174472861) (lf 8523604055) (lf 3375433)) (node (lf 106113677893777) (lf 117111747289221) (lf 1007723) (lf 3187075)) (node (lf 1925293) (lf 7449731087) (lf 2056315) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 16913358972) (lf 11208417415) (lf 11208417415)) (lf 170428463464486) (lf 53332555816989) (lf 3211559)) (node (lf 46732801122309) (lf 8523358271) (lf 15101321425) (lf 3424597)) (node (lf 10773132748219717271556) (lf 127008023044231) (lf 8523735143) (lf 10939924496)) (node (lf 15906250925) (lf 6510223439) (lf 1711436586065690684) (lf 126455917625396))) (node (node (lf 9887797121271134789636) (lf 12550824091) (lf 123709890978005) (lf 3375413)) (node (lf 2293768) (lf 175926223028284) (lf 1892455) (lf 3408225)) (node (lf 6912598055) (lf 1695949) (lf 1657385143260479568) (lf 98966515908636)) (node (lf 16040468655) (lf 6107619411) (lf 1720444884026638398) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 990909030104334484) (lf 3350935)) (node (lf 10035389090457605750792) (lf 95509714816837451367415836) (lf 6510338139) (lf 3473729)) (node (lf 103914386186381) (lf 581699) (lf 66527500754985) (lf 3506545)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 1859795) (lf 14362632278))) (node (node (node (lf 13221798021) (lf 15772418144) (lf 13221798021) (lf 13221798021)) (lf 1387141674136125476) (lf 6241869907) (lf 3473689)) (node (lf 1220629) (lf 139100905906333) (lf 140202833862871) (lf 3490121)) (node (lf 303139) (lf 5839118407) (lf 2056427) (lf 3416479)) (node (lf 1532067) (lf 16040730831) (lf 8523833435) (lf 126455112319016))) (node (node (node (lf 73735) (lf 17046683768) (lf 73735) (lf 73735)) (lf 170428463464486) (lf 53332555767885) (lf 3375401)) (node (lf 117110136283283) (lf 516143) (lf 17248821457) (lf 3408215)) (node (lf 99517145063557) (lf 4765294601) (lf 8523735087) (lf 9664225296)) (node (lf 15906218125) (lf 794705) (lf 139105067180221) (lf 138550545711156))) (node (node (lf 112711552868493) (lf 35738222026805) (lf 121510733455517) (lf 3506485)) (node (lf 3959644179) (lf 106115691421873) (lf 13208364209916567371846) (lf 3514795)) (node (lf 127005338443943) (lf 1695939) (lf 1657385142991847472) (lf 116558702215196)) (node (lf 16040583343) (lf 14698586323) (lf 9445881521099197104318) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 14228062292) (lf 2483101701) (lf 2483101701)) (lf 864788446912544936) (lf 188022797295698) (lf 3514795)) (node (lf 7674638256168252850312) (lf 103916399665309) (lf 69825498701903) (lf 3178821)) (node (lf 8117414157133615939732) (lf 1630403) (lf 860201) (lf 3252619)) (node (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 17114783975) (lf 1925283))) (node (node (node (lf 4765048839) (lf 15435915366) (lf 4765048839) (lf 4765048839)) (lf 103916265447573) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 46732801122323) (lf 4362592315) (lf 1144036915530088654) (lf 3244363)) (node (lf 1368227) (lf 5839052807) (lf 7315497005) (lf 3359103)) (node (lf 3288703013) (lf 13893165199) (lf 16980598971) (lf 138549740404776))) (node (node (lf 2751537157) (lf 12886417576) (lf 53332555702301) (lf 3195179)) (node (lf 117110136283269) (lf 140200686117051) (lf 15906709701) (lf 3539287)) (node (lf 12148056197) (lf 1477224662940811272) (lf 140203773452463) (lf 123154966773776)) (node (lf 4228259887) (lf 123159329751244) (lf 1153060609606779068) (lf 116561118134336))) (node (node (lf 774704907479523460) (lf 68723570860061) (lf 123709890928797) (lf 3424567)) (node (lf 102265051635858) (lf 106115557171377) (lf 131407143297191) (lf 3457383)) (node (lf 1384489) (lf 1925339) (lf 1007667) (lf 10469859356)) (node (lf 3288719401) (lf 14698569875) (lf 141304359002305) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107242dc2c705dd 0x1c9c378485d867a 0x16c42f6485f8c6a 0x107a431c2db10c3) (w 0x15f4204486587d2 0xb840dd48678b9a 0x15f42f642df85be 0x188c36a842290d3)) (q (w 0x21b6077886b8c62 0x108a437c39b0101 0x32c11c4871893a 0x1b5243ac22310e7) (w 0x21e635788778e82 0x21ee27d858304a5 0x18c443ec7410cf5 0x3ac440c25110ff))) (q (q (w 0x221606588838446 0x1cd2443c4a310c5 0x222e37788898e6e 0x22362c785990a05) (w 0x92a447c54f0bd5 0x10462cd841102b2 0x22462c685930be1 0x474091826d020d)) (q (w 0x225643b86309127 0x225e03080ef083e 0x17b444cc57f04a1 0x187c3a286831137) (w 0x227636c86dd0c3a 0x94244fc585083d 0x16ec2ed48a18446 0x22961f4840a9147)))) (q (q (q (w 0x8e2453c7410e7d 0x5640ce48a98186 0x1cfc3a087209157 0x177a457c5a9115b) (w 0x1b2a458c5bb0bfe 0x1a4a365c6d50e82 0x16ec2ef48b38e6e 0x22de15488b0916b)) (q (w 0x1cfc45cc7410dd9 0x1c6c2c348bb8992 0x1c9c339471b8c46 0x22fe2878576917b) (w 0x215442b85ff0fd5 0x1bfc38a86da9183 0x231643e866e9187 0x1b52366c7370d99))) (q (q (w 0x1bdc37a48b99172 0x19c2463c6990deb 0x19c411d48b39166 0x1c9c36748c98c36) (w 0x23362be85e89197 0x16ec2ee48cf883a 0x234e16485ec91a3 0x22d246ac7410d21)) (q (w 0x21f434848d78bfa 0x236e10b81ba91b3 0x178246ec2230475 0x1b0a46fc4490a72) (w 0x69c1b686650dd6 0x35c116824691c3 0xeac1d788ce91c7 0xebe15485de8757))))) (q (q (q (q (w 0x199a467c2750bbd 0x1c8a333c1a70c2e 0x16a4472c6710e6e 0xc22474c8dd11cf) (w 0xc26154815305be 0x6ea475c2b50bbd 0xaf417848ed8b7e 0x23c639b867091df)) (q (w 0x202e3d1880b0035 0x1cfa479c6f70ced 0x1bdc368473f91aa 0x23d6393872491ab) (w 0x23e62d388f78d2a 0x1b3439148fb85e2 0x23fe2d4840d11fb 0x17b237dc7410df5))) (q (q (w 0x16f422349018b6e 0x24162c2840c9207 0x235a332c665034d 0x1214475490788fa) (w 0xffc07d84469213 0x242e47e85a487ff 0xbba486c869083d 0x22f439c490f91b2)) (q (w 0x24463938738917b 0xbca45ec8bd0ba1 0xe4c27249138412 0x245e1ef8391122b) (w 0xbba48cc2c9049d 0x17142ce491b8d22 0x24762c282388b8b 0x139a48fc32506b9)))) (q (q (q (w 0x1c9c36c4921828a 0xbc236cc41d0e8a 0x1c9c3594923859e 0x249e2dd85f0924b) (w 0x1d1433fc7270cfd 0x24ae2f6824f1253 0xcaa496c71f0c19 0xdb435d86090d3e)) (q (w 0x13a40e9854a8c13 0xacc0dd41d389ca 0xb3c43042b38542 0x1c49686be925f) (w 0x222c2e8492d86da 0x94a499c4cb1263 0x8da49ac6230cf6 0x1cd42e749378446))) (q (q (w 0x24e625184c88e6b 0x93a49dc54309cd 0x574122493d8446 0xa8c15b81ba927f) (w 0xade0ac84e68547 0x18524a0c1f30121 0x4fc0be46158c2e 0x1bdc36e461780a2)) (q (w 0x17324a1c6830dbb 0x160420649458b62 0x25262de859c928f 0xbba4a5c88b0995) (w 0xc7c1a848c7918e 0x187439c85cc86a3 0x131a4a6c40b0d9e 0x188e36a86230dda)))))) (q (q (q (q (q (w 0x1b5611c88b305dd 0x131a459c3d70995 0x188c43849319262 0x253e2e181ba8c47) (w 0x173a4a8c94304a5 0x186c39a49538a7a 0x1cd637b86b68c37 0x18ea4aac56b0b9d)) (q (w 0x3143b7463b8c42 0x232e465873892af 0x25662e8857d0815 0x187430f87390da2) (w 0x21d430fc6730cee 0x183c30680068ce7 0x1874367840a8c1b 0x174411c87390b0a))) (q (q (w 0x1614205460f8c3e 0x7ac186461d8476 0xfec2e241eb83e2 0x1b3e1c685cc8b8b) (w 0x1a1232dc6210cb5 0x5dc0dd46858c42 0xf5c28f83628da3 0x23724aec06512b7)) (q (w 0x1614129495f8196 0x1886310867892c3 0x167230fc61f0471 0xd72117c5c3045e) (w 0x19840d3467987ae 0x258e2c1824e8cc3 0xdb24b2c06506c1 0xa640dd46bf8d7e)))) (q (q (q (w 0xac414f81ba92cf 0x1c4e38a871292d3 0x18ca4b5c54709cd 0x3c4338c6710e6e) (w 0x221616d888492db 0x18dc35ac7150d69 0x255e065895692df 0x3c2118c0b30461)) (q (w 0x32c076497192de 0x25d62a285e092e7 0x25de03280610ea1 0x256e032897112b5) (w 0x25e6078885f0995 0x17b24bdc54509cd 0x21fc077497d8afe 0x1b34319497f84aa))) (q (q (w 0x260e16d82549303 0x261621088770cdd 0x18dc4c3c7150cb1 0x3ac44a84209313) (w 0x25464a88420912b 0x253a311c49d0c45 0x2604075494f8a6e 0x2604205498b8816)) (q (w 0x18d63938634931b 0x2646075898f8d2a 0xb1c12a499385e2 0x265e2dd85f2932b) (w 0x8ea4ccc2bd04a9 0x174078499b8ce2 0x94a4cfc0c7133b 0xb3c17749a18446))))) (q (q (q (q (w 0x25864b084209347 0x3ba4d2c33109d1 0x26a617989a7931e 0x3c24d5c2c705e1) (w 0x1cc04e49ad818e 0x26c624e84c8935f 0x23ce31c88f30471 0x26ce21188b90991)) (q (w 0x105a4b7c96f01dd 0xf5c4d949b58662 0x2641ca83de936f 0x1d0432b49b9813e) (w 0x33430f467b8cf6 0xf5c1b1461f8522 0x9c4137859c9377 0x14f414785ce84e3))) (q (q (w 0x259e1528966937b 0x8e24dfc15f0491 0xe6427348c5918a 0x18dc07749c189d2) (w 0x61c32cc6590e2a 0x27164c882f29387 0x187a4e3c28b05e5 0x12bc469461f88ca)) (q (w 0xa44232860e9393 0x61c4c480f08c1f 0x273603289cb8a3e 0x147c4e7c065030d) (w 0xcf4257842293a3 0x27562c084f693a7 0x8544b349d78842 0xb7a4ecc30f0616)))) (q (q (q (w 0x276e18583110436 0xd8a4eec59909d5 0x153c2f449df87b2 0x278e232840a93c3) (w 0x6ea4f2c0730245 0x12dc2fa49e78abe 0xaa4427896693d3 0xa6c15581ba93d7)) (q (w 0x27b619284ea8537 0xc424c6c98d01d1 0x25c41b149ef8266 0x27ce1de856693e3) (w 0x10824fac7270e21 0xfa419e88a50d96 0x229625788628d97 0x17424fbc13509b1))) (q (q (w 0x1c5437f49f988ca 0x27ee19a850a8dff 0x15e4359c9f50d65 0x18c1ec836513fb) (w 0x58c19a850693ff 0x244648887249403 0x28162d28a038ba2 0x21dc3904a078b62)) (q (w 0x282e2d284231413 0x22b42d24a0d867a 0x102a507c861115b 0x13aa47ec5a511fa) (w 0x13c0be4a118a72 0x180c484417d83e2 0x285602385069427 0x1adc37b872b0b49))))))) (q (q (q (q (q (q (w 0x285e48589e28d6f 0x17ca50cc4dd0a15 0x286e2cf850b0b22 0x286a50ec5990489) (w 0xf641b24a1f8abe 0x288e2cc82489443 0x1a512c5a30a15 0x5a442146158c2a)) (q (w 0x28a60318364944f 0x169239fc73f0bdd 0x27d43924a2b8e42 0x27d62a785708e4b) (w 0x1bf234dc69d0d35 0x7bc4a746fd8e4e 0xab414e81ba8e4f 0x28be26e8500945b))) (q (q (w 0x191243cc87906c5 0x16c42f546458d3a 0x28c647b82f08d3b 0xaf42fa4a338b52) (w 0x28d62bf85af04a2 0x17e251bc59109d5 0x21822fbc5f70b12 0xc443745f9895e)) (q (w 0x12e025894090df 0x171a0bec13f02f9 0x14cc2b245c78a6e 0xd4e18f83528acb) (w 0xcca200c3210801 0x14cc2b34333863a 0x152e298854a8acf 0x8c20b0c13d02c1)))) (q (q (q (w 0x14cc4f9423184de 0x150629485409283 0xfca0b9c13902e5 0xc5419543f38632) (w 0xd1e18b83468657 0x5322adc52b0ab5 0x4dc0a8414d826e 0x53e09b814e82a3)) (q (w 0x183a09bc1370295 0x12ac1d5414b819a 0x183e10589fe8757 0x1a184c13d0611) (w 0x182c00346138c26 0x1e30880068c17 0x2a2014c6190051 0x18b405446118c56))) (q (q (w 0x186632e81a68153 0x69a315c65f034d 0x19a40e641a78cc6 0x18b635d836c839b) (w 0xdb232ec6bd06d9 0x1b0c1b6465f8d82 0xdb6362836c8cc7 0xfca1d8c6c70761)) (q (w 0x1b8421f43f38d92 0x161e38e8586887f 0x1842320c7410c81 0x1d041d846118e82) (w 0xa639b80288763 0x10fa0e6c7370399 0x1cdc2c3443f8e6e 0x18a638a86288b0f))))) (q (q (q (q (w 0x190a31cc6f70c71 0x1bdc05446438dee 0x1936397864c8153 0x18b230cc72f0c31) (w 0x1cc4305462d8e5e 0x18ae398862a8c17 0x192232ec7310cb9 0x1c7c32846498e3e)) (q (w 0x19a638f86a08ca3 0x1a350c71f0d51 0x1c2c0d340078e16 0x197e385865e834f) (w 0x1aaa351c6eb0d45 0x1bac37346a98dd6 0x184e37586128d57 0x18fa331c6eb0cc5))) (q (q (w 0x1a3c32a463f8d1e 0x1a36347868c8cab 0x6a312c68f0c49 0xddc00d468f900e) (w 0xc86190801a86ef 0x6a18ec31d0035 0xc4c00d46bb900a 0xc7e18f801a8627)) (q (w 0x6a191c3230035 0xdf400d437186e2 0x1af63d7801a86fb 0x6a360c7f30035) (w 0x203c00d46c38fba 0x1b1e409801a8d8b 0x6a364c7f70035 0x1fec00d46e18ffe)))) (q (q (q (w 0x1bae3e3801a8dcf 0x6a37bc7590035 0x641c0401b8eea 0x1c2e3c983808033) (w 0xe02007c00f0701 0x1e7c3854015802a 0x1a3e3cf868e8703 0x1aea118c1410461)) (q (w 0x1e4418946bb8f3a 0xc8e0a183228627 0x1b0235ec7890d79 0x1e3436146c18f2a) (w 0x1b163d286c48d87 0x1b22363c7a70d8d 0x1e6c37046c98f2e 0x1b9e3cc86e68dc3))) (q (q (w 0x1bda375c78b0dd5 0x1dac00d46f78e9e 0x1c2e28a8a0c8037 0xc22307c51f0c1d) (w 0x23e4179430984b2 0x228446c82ea8e2b 0x1c7616788fa85d7 0x3c00a80191015)) (q (w 0xb1c128471f9096 0x1d2c34282508e5f 0x88c16d88a50e63 0x12cc25c80148e6f) (w 0x1d3e0ea85de8e83 0x8e23acc2db1141 0x1e4e2d3877591ca 0x8b412447af8446)))))) (q (q (q (q (q (w 0x23dc17747c782b2 0x1fce16785a90fbb 0x169a3fbc2830e29 0x1fee16787dd8fba) (w 0xb8a3ffc33d0f9d 0x16ec49385f503ee 0xfc419f860c900b 0x198a403c41f0846)) (q (w 0x1f3a407c4ad094e 0x88c39748138a9e 0x27ce10688fa91b3 0x22824ffc1570491) (w 0xb1c462c223118a 0x23de47b85a8941b 0x28ee1458a3990b6 0xf642d287250af1))) (q (q (w 0xc9420b47258a36 0x142c2a685ea947b 0x94251fc5910b5e 0xcc1224a418442) (w 0xfb41f5892c8067 0x290e1eb8364925b 0x8e24c0c981081d 0x241647886cd120a)) (q (w 0x178c2ef81cf11d9 0x29162dd85f491db 0x291e10d82150375 0x2402524c2bd060d) (w 0x3040784901892a 0x132c46f85789497 0x293624b84c691bf 0x1c62527c2db1135)))) (q (q (q (w 0x291c3b347198c76 0x3ba528c7a31096 0x3140754a538c76 0x295e520824a94ab) (w 0x1c1633187050a81 0x94252cc55506d9 0x12542634a5b8452 0x297e2d08a4494bb)) (q (w 0x2932530c027081d 0x2f40754a638896 0x299e25d871e94cb 0x102c534c58504a1) (w 0x18c4366887d14d7 0x177a536c0eb0c66 0x69c3444a6f8b7e 0x1c31741a7852e))) (q (q (w 0x1a262278a5c8c5f 0x297606b80df0625 0x1b0a538c0b90c25 0x29ce00780150032) (w 0x291253ac16704a5 0x14e42b74a778bfe 0x29ee1ea84ca94f3 0x15ba53ec2d50bd9)) (q (w 0x15ba53fc5290a56 0x1940774a81875a 0x1a14453889a9507 0x132a44dc6f90dda) (w 0x173c4264a8588b2 0xa52543c5290a5e 0x2a2631686878d0e 0x1742545c2270b0d))))) (q (q (q (q (w 0x2a3e13f8a8d8b6a 0x17aa548c5a10bf5 0x1022549c1df03c2 0x17ba54ac319062a) (w 0x234254bc1df03c2 0x97c1264a998bfe 0x14cc0fa82b29537 0x77412a4a9d827e)) (q (w 0x7042e94a9f83be 0x2a8e13d8a8c9543 0x3c2068c62f01a1 0x1e12317c05b0192) (w 0x1cb2552c2a9054e 0x2aa60778aa78c76 0x2e42364aab8b56 0x197c30686e5017a))) (q (q (w 0x16542ef4aad8d7e 0x2ac61548aaf8496 0x2ace297852b0bd1 0x105a55acaa70b59) (w 0x1941b14ab787ea 0x2aee16182ee9573 0x3c255ec0370639 0xb041774abf80ca)) (q (w 0x7145504ac184f6 0x3c44c481889543 0xaa43d289ea9313 0xfd406e841693d7) (w 0x2af609e8abc9587 0x17aa539c7e914e5 0x1bfc3944ac58b72 0xe2443346ff8b56)))) (q (q (q (w 0x5f42144ac7870a 0x2b2642f80ee82fb 0x1b2255dc27b1575 0x20ac00c800f002a) (w 0x2b3634d82ee9597 0xbba567c3eb0811 0x3c2568c6350d2a 0x1cfc178498f931e)) (q (w 0x123423c871e8e7f 0x2b562df85e095a7 0x289a56bc6270111 0x1ad41b24a278a16) (w 0x21fc4c14ad98c6e 0x1a14381487f81de 0x127c24a866295b7 0x2b7e2ad857095bb))) (q (q (w 0x131a570cac90991 0x17c44294ae388c2 0x4f41224ae58a6e 0x14cc5724ae78282) (w 0x2ba62ca824895cb 0x2bae078885f0991 0x2bb606e80df0035 0x2bbe348887d04a1)) (q (w 0xe02576c0d715d9 0xc8c18f81411292 0xce01982469293 0x249c578c1f70ac9) (w 0xff41904af394be 0x2bde2d885e895eb 0x17ea57cc0750245 0xea42644afb85c6)))))))) (q (q (q (q (q (q (q (w 0x3ba57ec3cb06ba 0x3144f14aff80ae 0x2c0e1ac80ee9603 0xd1a54aca950fe1) (w 0x2c161b2835d00ae 0x93a583c0530335 0x94a584c2c502de 0x2c2e332861302e2)) (q (w 0x2812586c4a10991 0x23d42d24a058afa 0x2c462638b0f8de2 0x1312589c2850b9d) (w 0x1bd43954b1587ae 0x27c0158082962f 0x14542d2402b813a 0x1006200859c8107))) (q (q (w 0x107a50ac0451429 0x22e420f4b198afa 0x2c5c26448b9898e 0x17fc4cb4b1b8b4a) (w 0x2c7628d85a4932f 0x146c58dc3d71635 0x2c861928a10963f 0x2c8e2a8833909ed)) (q (w 0x22e2592c54f0bdd 0x174a498c9310afa 0x138c20b494b9296 0x16542cd85e1164f) (w 0x37c4df4b29848e 0x37c06b86bc937f 0x2cb619e84229657 0x2cbe157848b1161)))) (q (q (q (w 0x1afa598c1fd0ae1 0xeac1d84b33900e 0x229c43b8555066e 0xec646184f68757) (w 0x13ea59ac6490d7d 0x1b401448c39186 0x1b6152893e8053 0x275a49fc0611441)) (q (w 0x10824ebc8770df6 0xfbc45c4a2190ee 0x174a45cc44d0926 0x117429d88b31116) (w 0xa2455082f29117 0x16c445785ea966f 0x10d421d840a9673 0x3bc03087569677))) (q (q (w 0x28242d447578262 0xc6418b8421167b 0xc6406588fe967f 0x21f43904b41862a) (w 0x9445a2c5a91687 0x2d2626e859c968f 0x3aa5a5c2230471 0x18ec07549819302)) (q (w 0x91c1168abc969b 0x30c0754abd849a 0xa9c55e8416969f 0x10343f84abd81ba) (w 0xc6418b842096a3 0x2d5639085a896a7 0xc42a589dd0495 0xc4c0918079005e))))) (q (q (q (q (w 0x3ec15381331426 0x103405b80c50ee6 0xc642d487230d9a 0x11042228373062a) (w 0x1e659f87f4805f 0x2d5e3f889dd8856 0x2d045ab402f805e 0xbe404802f0f8a)) (q (w 0xc5418b851b0cf1 0x19e62d4872b0e6a 0x20240178b578ff2 0x8e41418772805f) (w 0xc4c3e280db0446 0x2d6605b80ad14ba 0x295a5adc27510b5 0x10343e280b702b2))) (q (q (w 0xc6421587f11682 0x1b343968685062a 0x2d4c3fa85a90e46 0xb2451982090f5a) (w 0x21dc5ad88d71022 0x16a439687210d36 0x203433c87f90882 0x295e01787db1012)) (q (w 0xa24315809315ad 0x2b0454f80ef024e 0x1a1431d864505de 0x16a4519872d0d36) (w 0x14400878f06d2 0x295c002c0f3058e 0xbe404802f0fb6 0x2a2a049c1590499)))) (q (q (q (w 0x9a618d831904d2 0x17da03dc07b1125 0x33411c431b8972 0x9b4153810486d3) (w 0x2a2e39585a894af 0xc5418b852106c1 0x2d7629087ac95af 0xd825afc2af0bc5)) (q (w 0xabc2ef4b618a36 0x9325b2c5ff16c7 0x2b5a5b3c15904b2 0x1ade03285210d6e) (w 0x2da60ac8ad78f5a 0x92c5b5c22b020d 0x2db60178b6914ae 0x2cc124825915ad))) (q (q (w 0xca56bcb6916da 0x1c8c2d58b5d04b2 0x103408286cd04de 0xc4c52b87f101b2) (w 0x2b5c05b80ad14ba 0x9be01783150632 0x177252bc48b0bc1 0x94252ec5bb055a)) (q (w 0x151452e4ad7857a 0x2d76324814c94bb 0x2d043f8842b16ad 0x9bc3e28b3f0fea) (w 0x9bc00287da84df 0x16ec4844b69901a 0x92c0ac825e96db 0x2b415a8b6f848e)))))) (q (q (q (q (q (w 0x31447f4b718166 0xc5418c842b0fe2 0x40c1368b6e91ff 0x2da45b880b3015a) (w 0x1cba059c02f04de 0x88c2d4872d0d0a 0x1f6c05987c50207 0x2d644da40b384de)) (q (w 0x1fd421086df0c42 0x26d618c83170856 0x11f44da83f500f1 0x55c12f40798626) (w 0xad45b582470496 0x103405b80c50ee6 0x16a43e287230d9a 0x1fc418a83191682))) (q (q (w 0x9bc3ed802f00f2 0xbe059831316d2 0x1e613481c1034d 0x16a414180c30ee9) (w 0xbc5ab40b38446 0x12042a185e2805f 0x9be34288a084d3 0x13da3bacaef05dd)) (q (w 0x1a143ac49b58a9a 0x2d6609984d895df 0x294a5b4c2c9111d 0xbc4044a5380ca) (w 0x442428100805f 0x190e321868296d7 0x2dbe2c781590491 0x1c0c5b8c68504a5)))) (q (q (q (w 0x2dd603080ee96e7 0x2bc62f88af10be9 0x1e259fcb3f1011 0x1e3c17882ef153e) (w 0x1e6342869b1002 0x2d1a3c7c6791011 0x111408248018afe 0x14842d541058b7e)) (q (w 0x4bc03a889296ef 0x16fc222810696f3 0x121415785df0022 0x9b42ef4b7b8c06) (w 0x44082860301fe 0x3fc2208b6a81ff 0x23fc3b940ff96f6 0x20441648078820b))) (q (q (w 0x1cb439182b511ae 0x1fc45a085a90f8a 0x3fc3ed85c90856 0x1fd408284850212) (w 0x1fe40178809167e 0x190c128402f8f1e 0x1440640798256 0x2182002c809005e)) (q (w 0x2ce2017c2db115e 0x2a2a07fc2db0a9e 0x190e07781058c72 0x2a2e224847f1529) (w 0x1f1405b82a716cd 0x1fc43668b41081a 0x16a44ee87ad0e46 0x202418a83190d6e))))) (q (q (q (q (w 0x202447f842c8d6f 0x1adc47fc77313ba 0x143ed88090d6f 0x47a002c78f0ff2) (w 0x47a3c7c133054e 0x1a6c31d875716b6 0x1600285a90e5a 0x1405b80dd16a1)) (q (w 0x1f1436683150632 0x1fc42d48b410e46 0x1b34545400593ba 0x23fc2d480050e46) (w 0x1435b87da800b 0x16ac5a6872c800b 0x1d5e47b82f28d6f 0x13a247bc1d70a95))) (q (q (w 0x180c1d748ff89ba 0x2a2e16482ec93bb 0x111a54ac2c71465 0x17da59fc4b30b82) (w 0x254a5a0c3b5076e 0xb2412849538512 0x7542a54b518446 0x2dee492869496d7)) (q (w 0x15d2002c0051011 0x22ec2f745758e26 0x2dfe11188a896fb 0x16404800516ad) (w 0xc5c2d38a210e41 0x17f44514a218632 0x17c25c0c47d16af 0x145427b4b83896e)))) (q (q (q (w 0x2e1e15a824a970b 0x3aa5c4c28505dd 0x227c1294b8b8196 0x3c00c86c0971b) (w 0x4725c7c81d002a 0x2e46241811d80ea 0x2e4e0ac822b0489 0x140246dc21111b5)) (q (w 0x10d41b64b958b3e 0xb644704b97871e 0xdc0b04b9985a6 0x2e6e15a877082c3) (w 0xf4c2e6838b06b9 0x14445914b9d8a76 0x6ec1518ad49647 0x21f444f825095ab))) (q (q (w 0x9ac0dd4b9f90ee 0x9ae2ef85db03aa 0x5325d0c54709d5 0x1984309864914ea) (w 0x7242e94ba38cca 0x7e41e28564974b 0xa3c5d28236974f 0x10825d2c88911e2)) (q (w 0x1a1443b8253007e 0x24325d4c72d0e42 0x22bc4344bab8936 0x12bc1678b3d083e) (w 0x2b4656880ea915f 0x27fa59ec32509d9 0x41407549ff81be 0x2336466841e975b))))))) (q (q (q (q (q (q (w 0x1cb25d7c87d1455 0x2ec62d58b7196e2 0x2d1409d813904a5 0x4ee0ae897a8273) (w 0xd7209cc1390f41 0xe64199438d871a 0x17ec2c984288f43 0x2ece23084ca968b)) (q (w 0x2e4a5b8cb710b51 0x29ea5c9c2590532 0x164c20b4a7b88ae 0x2ede1c3846c976b) (w 0xcca5dccbaf1279 0xe7447b4037806e 0x29762ff8a5c91ef 0x2e5a5c8c1311721))) (q (q (w 0x17fc1844b978a52 0x1c1629487048613 0x28fa579c5a115e5 0x12ac1d54a3f8b12) (w 0xf941b783e28757 0x14142c5850887c7 0x14162318ac687cb 0xdb21d5c3cd0755)) (q (w 0x29c2284c44b08ae 0x2c9a538c1390182 0x177c2f18aaf0b26 0x37415a848b155f) (w 0x2c9e2fe8926958f 0x2eee2de847911d5 0x2ef643e88771719 0x10823e3c0d70f8d)))) (q (q (q (w 0x2f0619e8bbf87e2 0xfc42f4861514b1 0x296609c857d07de 0x16142e888cb13c5) (w 0x258c27c48cb8afe 0x77e0f081df12c7 0x23f25e1c33d09ed 0x2c5c26548fd8b02)) (q (w 0x2d0c1284bc58b4a 0xcf42104b438b56 0x16841fd8428978f 0x2f2e11482529793) (w 0x1b3423186cf0811 0x79c2ad46cf9112 0x2f3e0df8150979b 0x2f4625782db1219))) (q (q (w 0x167c285853313cd 0x3c00c86f693cf 0x17825e9c765002a 0x79c2bb4bd5890a) (w 0x7143824bd783ba 0x27825ecc56f0aee 0x10ec1f948bb9176 0x10ee50185a887e7)) (q (w 0x2332175c2c905d5 0x129c20f48cd895e 0x2f6e40085ea9407 0x4e425284ab11c1) (w 0x896112887297bb 0x131a2cbc597082d 0x1a439c4c9070e 0x4e430540078272))))) (q (q (q (q (w 0x24b609c892c8c17 0x183230ac1390c29 0x4e4309460d8272 0x199609c86648c27) (w 0x1982333c1390ccd 0x4e430c46618272 0x18ae09c862a8c33 0x2382403c139100d)) (q (w 0x4e40d348e18272 0x2ab609c8aac834f 0x2c2a068c13901a1 0x4e45994b0b8272) (w 0x2e6609c8b989667 0x1b5209cc1391745 0x2e8e16784a312fa 0x2f7e309865302e5))) (q (q (w 0x2edc5f0c65f0dc9 0x42e085812a97c7 0x2edc05f80f90255 0x18b431f86e30216) (w 0x132443983a706da 0x1a44320852b098e 0x199205fc6990dea 0x1405f410b8c26)) (q (w 0x17b42dc8ba305de 0xb3c2f788611202 0x2b343a540bf8946 0x192a05fc2cf017e) (w 0x15da095c14d0c26 0x54373463f87ae 0x190641b8019001e 0x27ba373c61506d9)))) (q (q (q (w 0x160c27c49018536 0x1a144f7c6fb04a6 0x2282566c72d0e42 0x30c3bb4ba3857a) (w 0x7540914bb78196 0x4fc3684be583ae 0x18b437184688da3 0x8e4011812a97cf)) (q (w 0x79c49e412b846e 0x11445cc88e11672 0x2fa6147827d08c6 0x15542f483a50add) (w 0x1ca43898721114e 0x2fae1a785068bd3 0x1afa5f6c5a302f2 0xda25f7c4990926))) (q (q (w 0xc9c37343698506 0x2fce06f841697e3 0x18724fdc16313f5 0x1cb439186210d9a) (w 0x14c429b85dc8c3b 0x139401b84e697eb 0x2ae44fd89d0806f 0x1cb25fbc5350a66)) (q (w 0xaf4137c5a504de 0x2fee023835097f3 0x212c28d8bf91095 0x2ffe05b88dc97fb) (w 0x1eea520ca410489 0x3b41f28065031e 0x91c21080b7066a 0x954110858502c6)))))) (q (q (q (q (q (w 0x21dc520853304a2 0x1cb439086850c76 0x2906215882b163a 0x1eec0ac852309cd) (w 0x10bc2d183d717ee 0x190429a853103fa 0xdec15e82fb1482 0x1cb432d837f06ea)) (q (w 0x1f4c2d2872b0e6a 0x212c28d82f717fa 0x140c02885009483 0x300629a853317ef) (w 0x2ddc553caa701d9 0x5141224c0380ca 0x16ac396865b0306 0x7f40b1818d0f76))) (q (q (w 0x3016425850d0fa6 0x3014285834f0801 0x14cc29b80111802 0x1a3a200c53506fe) (w 0xcc123859d015e 0xbec20085350a6e 0x29045fe87d305ee 0xcc2cf82e48067)) (q (w 0x2d1a019c1b9036a 0xaf442580330442 0x2be0b482548067 0x1ada200c5b1111d) (w 0x63c126868f816e 0x228405787d30f76 0x210417b82fb057a 0x14345d7850d0066)))) (q (q (q (w 0x2906251864085ef 0x58c07780531155 0x2bc12a87d30f76 0x1cb4342863b1142) (w 0x210417d82bd0b56 0x210428782f70066 0x5a44bf40338066 0xce019884a815f)) (q (w 0xd9417bc14513d9 0x1cac32d87350312 0x14d42988b770e5a 0x22ae0b4818685f7) (w 0x51427384ef0a49 0x144c29a85310306 0x1eec0fe81690f76 0x1ca42d6884a92ff))) (q (q (w 0x1eec289897f130e 0x25fe29e88e08a27 0x6d442789eb17e9 0x2d1e31c8b4e93db) (w 0x2dde3c980c30f01 0x213c4f585ff17e9 0x18ec5ba4baf836a 0x2f4c5fac5a50e5a)) (q (w 0xdd41bf837b043a 0x144e425850f0a26 0x2ff611180c30f25 0x17ca600c0cb0d6d) (w 0x229c5e84c058b3e 0x301e3908bd190ee 0xcd41f24c098b52 0x18410e87649817))))) (q (q (q (q (w 0x146c55c83630f76 0x1a144c14c0d9096 0x51459e4c0f8e5a 0x1eec032818906c2) (w 0x30341ec8765043a 0x1cb4395865b0e6a 0x212c29881fd0b56 0x2cf6425851b066a)) (q (w 0xf940b18c0f0b55 0x3014429851b167a 0x14cc01985131082 0x260a59ec84b0a6e) (w 0xb4c09c4c0f82c6 0x14345fa4c118176 0x8c52c4c139096 0xbec076818907a6))) (q (q (w 0x1d9410e87bb00ca 0x108c20f803f1826 0x200c29381fd177a 0x21dc396865b0c76) (w 0x214c2d58721114e 0xcc2898841180a 0x212c28685370a66 0x21046028853095e)) (q (w 0x14dc29980330a26 0x273c3dd4023967a 0x168c2858163031a 0x14d40fe80231596) (w 0x21042d5872d0cb6 0x2cf428685330a26 0xdd41bd837f1096 0x62417b83608047)))) (q (q (q (w 0x8743dd803380ca 0xcd460683d90eca 0x14d429881fd0046 0x1cac39a872d0cb6) (w 0x212c59e850d0b56 0x14d429880328047 0x1e02019c7bb0a1a 0xcca0c6c84f14ae)) (q (w 0x52460842f7806a 0x22840768223028e 0x163c42982450fa6 0xcc19a850b13ce) (w 0x58c0b28189028a 0x7f43dd89d100ca 0x6e43cf8533035e 0xc0c40185350a4e))) (q (q (w 0x196c31d8685060a 0x16b439587350e5a 0x143401185131082 0x144c42085231096) (w 0x9144d087d28067 0x14040b1818b0b1e 0xf64606833507ca 0x14d4299821d17a6)) (q (w 0x1a1401983050606 0x16b439587350e5a 0x144c42080230a36 0xdd41bd837f1096) (w 0x19449081888047 0x1cb432d80230f76 0x14c40fe851b0b5a 0x8e019884b0a6a))))))))) (q (q (q (q (q (q (q (q (w 0xce273816109c9 0x27e20b0c59f132d 0x62e13a89eb0b62 0x212a17dc47f09b1) (w 0x14dc2ed430391f6 0x14c415b43758a62 0x25f412742b78a6a 0x1cb43908685114e)) (q (w 0xdfe534842086f7 0x1c8443b872d0d0a 0xa0c142818c8a27 0x636298853704ea) (w 0x14c42738145126d 0x32c20747658a6a 0x13942f083250892 0xa140c6884f103a))) (q (q (w 0x14c429b876504ea 0x1b3439686210a6a 0x8c3f485a90e46 0x14dc25b85fa831b) (w 0xadc3e947658a66 0xb1c3f4418d831a 0x14dc2d08b82856f 0x63442548fb8a66)) (q (w 0x9dc1408666831b 0x265e14488e09243 0x6d40d7818d043d 0x7f4181418d8046) (w 0x8c0c6850d0fd2 0x1982011c023056e 0x11442e6418d8c92 0x9d4179421f8b66)))) (q (q (q (w 0xc0e2c78244856f 0x1c324e7c0650311 0x1441a9470d8cce 0x29660a2823693f3) (w 0xbca59ec55311c1 0x29543c04b83846a 0x243e48788a097a7 0x173a606c87d1141)) (q (w 0x219440e4c118b62 0x304e251885290cb 0xbc260ac221049d 0x263c1794c17934e) (w 0x1cc644f8730931f 0x24be164892f113a 0x15e236cc6d913c1 0x1bf45e14c1987a6))) (q (q (w 0x278436c87450b02 0x19ca36cc33d0a9e 0x1341a94c1b8196 0x9d41578b76983b) (w 0x2ec5854b779096 0x307e0a284ea9617 0x308630a86a50655 0x3b2611c451159d)) (q (w 0xad45ea4c25817a 0x942613c5310a6e 0x118c2e64c2984ca 0x16b4529872c9857) (w 0x212c616c51d14a7 0xa4c47047bb8f76 0x30c6119825c985f 0x1f4a619c06506c9))))) (q (q (q (q (w 0x1832613c781184e 0x95261ac66102ce 0x16843b24c3797ae 0x16cc21a85cc8ecb) (w 0x30ee5cf87209873 0x30f62da827d0b9d 0x212c61dcc3b0b51 0x11f41ba4c3f858e)) (q (w 0x1c8443b886506eb 0x30fc3f486030b52 0x213c41b88659096 0x23ec16d8852987f) (w 0x310616387e90c06 0x155c3304c43909e 0x311e519884a988b 0x8e422482750bc5))) (q (q (w 0x229c434897d0816 0x1c8c39086210d9a 0x207406585a90e5a 0x27b41ba88530fa6) (w 0x311c3f4860311f6 0x14c461f882b1886 0x30fe42788371096 0x23ea432c865109d)) (q (w 0x20042f64c438bfa 0x212c2d48721114e 0x311e6218853058e 0xe2c624c1c111c1) (w 0x16dc2dc82390aaa 0x25f42f7840d0816 0x2a5c62088690bda 0x1c8431086cd114e)))) (q (q (q (w 0x32c2d4872d0e46 0x27b41ba87d3103a 0x214c62387e90c06 0x30fc432882b1886) (w 0x20dc42588030a4e 0x740684865909e 0x210429183e490d3 0x58c3dd853313c2)) (q (w 0x1c2c42049ed8afa 0xcd44f6885313ce 0x2ef4211841f02c6 0x16a43908877114e) (w 0x14d40dc879f035e 0x14f45cc41af9096 0x281c2e7846308a2 0x16c442588030a4e))) (q (q (w 0xfac29d836c8f3f 0xa3c20585cd0cce 0x9643e980cb17d2 0x149c3cf8275060e) (w 0xaf43dd80231006 0x2224366872d0d0a 0x16c442585a90e46 0x21923cfc2d305b2)) (q (w 0x1d94429884b005e 0x6bc4158837057a 0x21060ac84ea805f 0x18040dc82e30ec9) (w 0xbb24f6c1b511f6 0x214a54bc289040e 0x1c84453886113da 0x20ac43288370b52)))))) (q (q (q (q (q (w 0xbe017884b035e 0x15ba0d7c54f1199 0xba432c577038a 0x309a017c84b163e) (w 0xba466c0cb018a 0xe3c2b749ed895e 0x1832613c38717d3 0x23340754c3f867e)) (q (w 0x1cb431d8837109e 0x1fa2466c84b0b5a 0x180c13a88531346 0x11f41ba85e10bfa) (w 0x1cb434d88cd103a 0x212c29885370b5a 0x20721bac837109e 0x80447048cd8856))) (q (q (w 0x1832620c28104ee 0x3bc05e80c9007a 0xfa45f780eb0842 0x310e01788030a4e) (w 0x177430285a115f5 0x6e40da85330a6e 0x130401784910a62 0xb1c177827505ce)) (q (w 0x212c2d6872d0d36 0x18ec53d8c431056 0x1bd439088770e5a 0x2bee42585ad0e56) (w 0x200c2938b9904a1 0x304a621c02f093e 0x304e0178baf975e 0x1fa46098b8b0fa5)))) (q (q (q (w 0x1cb431d884f15f6 0x2bee42583750b5a 0x258601e803b12c1 0x22ca5c5c49d005d) (w 0x9d42f08c138892 0x14c429b82c705de 0x311c5d787e8988f 0x1bd4396869b005e)) (q (w 0x213c42585ad0e56 0x12744154baf86ea 0xf541468c429897 0x30c24a84cb0f5e) (w 0x17843c088530892 0x1fa45bb8a571532 0x2ebc3e98c470446 0x1a1437a8afb103a))) (q (q (w 0x16b4396872b0d36 0x212c298853706ea 0x212c28d884f005e 0x2b3c192884086eb) (w 0x1eec29a8531086a 0x2a8433243d5805e 0x15e42da880103d2 0x14ec36784630ade)) (q (w 0x184c30686bf0a0a 0x108407783a912c2 0x200c29380bd0192 0x1cb431d8685005e) (w 0x1ca4389872110ee 0x22243e983d507d2 0xdd42d687230d9a 0x1cb431d80eb1096))))) (q (q (q (q (w 0x14c6425882b0b5a 0x34229ac62b0c9d 0xb1c1778a5b0516 0x3ac077801d12c2) (w 0x18ec342869b1006 0x16b439088770e5a 0x2b92367c84b06ea 0x27b4429860116de)) (q (w 0x1fa412c80eb016e 0x1eec3e985310d9e 0x18ec41b802f0922 0x212c41585ad0e5a) (w 0x17341c3856e8a63 0x1c4c39188890a76 0x26f45cc46cf8e52 0x12ac25285e70d9e))) (q (q (w 0xbc40185270b62 0x2284391888906ea 0x17da252c72d0d0a 0x29640cb44ab8c02) (w 0x18043f4825b050a 0x214c0b180530bee 0x129412980ef057a 0x14c411982231142)) (q (w 0x1cb4342863b0c42 0x8c299882b0b5a 0xdd401784910f76 0x1e0212dc8371096) (w 0x62e0da82a70316 0x6d40c582e5060d 0x1eec12c80230372 0xea41ae40238bca)))) (q (q (q (w 0x15ac61588e08317 0x149c1ea8a330402 0xdd442589531006 0xb1c2f58555119a) (w 0xb961ba85b11576 0x20dc011813317a5 0x62e1d2818a8047 0x8c46643d5864a)) (q (w 0x222445382e50fd2 0x1c8434d863b0d9a 0x212c2d3872d0e46 0xb8a011c25b106e) (w 0x214c47d87650c02 0x20dc0dc81b50046 0x29840a6402384b6 0x18642f486470b96))) (q (q (w 0x5fc29382d90f3e 0x1b341ba85b10f76 0x14d40b941b58e46 0x9f40da82508373) (w 0x21d44af80cb051e 0x169c39686210d0a 0x6d6111884b06ea 0x212c1ba82850ff5)) (q (w 0x6d2172c0230fa6 0x1e0417287e90266 0x8c3e988370296 0x20dc46683750b62) (w 0x23e442541b584b6 0xaf43f4828505de 0x214c47d87650c02 0x96c01187d3036a))))))) (q (q (q (q (q (q (w 0xba011c375106e 0x96e01181b58946 0x24a172cb8b0045 0xbe417e80eb016e) (w 0x16842f885fb0c0e 0x96c42982e51056 0x12443dd85330a6e 0x18ec26085c9005e)) (q (w 0xdd401185ad0e5a 0xb0c33240939096 0x1684625425b859a 0xaf40da88530bf6) (w 0xbc24885330a6e 0x24c3e988a10046 0x212c2d6872d0d0a 0x2292011c84b0a36))) (q (q (w 0x2d7a017c721114e 0x952049c603090a 0x5a44ca41b582c6 0xb3634288d88587) (w 0x13e2172cc070b59 0x227c39742f98af6 0x1a1417ec877093a 0xdd62d6872d0e42)) (q (w 0x1982252c1e90aed 0x7a427c452796ba 0x72c2bc453183c6 0x14d622484ca8a67) (w 0x14de1d683a50aed 0x211a2b5c5fd1489 0x20cc3be884516da 0x1e0621c871a8ecb)))) (q (q (q (w 0x11ae32f86e508d5 0x2e6a32fc5b30875 0x13c438d46e58552 0x1e7e16485ea89e3) (w 0x10b23ddc1c10af1 0x1fa620c87d38806 0x200e0c28bcf030d 0x1034210835701d9)) (q (w 0x8342bc481d87d2 0x18ec1ab80ee9057 0x2c4c3f348378e5a 0x1992420c5290a5e) (w 0x15042b7484b844e 0xaa43018310909f 0x23362dd8b6490a7 0x1c6e297852d0e35))) (q (q (w 0x13aa2dcc5b914f9 0x79c2b948fb8a8a 0x19822b9c1ff030e 0x1afa4a9c20503fe) (w 0x19824f6c46308a2 0xc3252cc2c10596 0x22dc41d4a61855e 0x173253ec83d0f9a)) (q (w 0x180c41e4a998afe 0x17fc2fe87e29577 0x2b3c55d87ee959f 0x2b3e29c8b309577) (w 0x2c9a572c16909f9 0x15e257dc59f0abe 0x14e460f4b318412 0x43e08782ee96cb))))) (q (q (q (q (w 0x6ea16fc02305bd 0x8c18441bb8046 0xa8e01182a28613 0x74a4b4c02312d1) (w 0x8c4b341d38046 0xa6e011829a92cf 0xaca516c0231459 0x8c4ec42b38046)) (q (w 0x3e011800e93b3 0x23b24edc02313b5 0x8c52348ed8046 0x560118014948f) (w 0x1d0200cc0230031 0x8c13547418046 0x236e01188da84d7 0x240256ac02315a9))) (q (q (w 0x8c36849018046 0x1b4600786ea8047 0x1a1a5b6c2c50cc9 0xb4447046878c32) (w 0x29f653e87e296df 0x3c00c80150dc1 0x2e2e2c885f096ef 0x1b425cdc2a505bd)) (q (w 0x2f3e00c8baf802a 0x91c184822b11b5 0xc261548ae7049a 0x2f4e00780190d79) (w 0x214e4298b9311b5 0x20162c7822b1009 0x8da603c2850ba5 0x148c47f4c1f8afe)))) (q (q (q (w 0x9dc140866491ff 0x310e2a685f69857 0x1ada45ac2a31169 0x9ec3ee4c47818a) (w 0x23fe0ac88fe9897 0x6a45ac5fd1169 0x31360078019002a 0x25404b81c300dd)) (q (w 0x2562d9843e80df 0x25e2428afb1169 0x15da0e1c01517a5 0x804519443f8aa6) (w 0x5ca627c2c517a7 0x2f2c52d8c5183c6 0x214e573885298a7 0x18525f8c32917e1))) (q (q (w 0x17aa62ac0bd0192 0x72411b4c578aae 0x316e2ab857098b3 0x53262ec6510d7d) (w 0xe1c1ae4c5f838e 0x318e577872c98c3 0x25042814c658b4e 0x31a6062878298cf)) (q (w 0x1a1a635c0c50f0d 0xe2c2354c6d8396 0x31c60aa897a98df 0x1c7a639c4730e3d) (w 0x1c3a63ac3db07ba 0x230c2104c7793ae 0x207636e881c9187 0x6ea63cc0610ecd)))))) (q (q (q (q (q (w 0xe642a54c7b8a8a 0xd43d04c7d83aa 0x17aa01ac4e909ce 0x258407747a18afe) (w 0x154c0b784f898ff 0x25fe29d897e9903 0x320e23984830031 0x32163b782af0f85)) (q (w 0x2f7a643c1e70bd5 0xe9c2b84c8997ae 0x106421643a78af2 0x323601d8bde9917) (w 0x74a56ccad901dd 0x1ad41b14c8f8666 0x324e02b88789923 0x32562ae859f164d))) (q (q (w 0x1c7a639c48318e5 0xd264bc4b30972 0x2eba5b3cb67143a 0x2ebe24184731906) (w 0x326607780610ea5 0x12045e74c9b8262 0x8043304c9d88e2 0x316e1008c5a993f)) (q (w 0x42a650c05701d9 0x15741a84ca3840e 0x329e5d385fa994b 0x2412654cbe50a95) (w 0x19c40754905804e 0x32b60b182529957 0x32be231845111c1 0xcf442e857b0761)))) (q (q (q (w 0x2d7452c43b18db2 0x28be2918a2e96bb 0x32c606583e91315 0x3ac318887d11b1) (w 0x5c408548d98196 0x32d61e9836c9967 0x6ea65bc6b30add 0x102a65cc2190426)) (q (w 0xbca65dc40d18de 0x120438f4cbd840e 0xafc5b64cbf88e2 0x22d624288b496db) (w 0x26c2660c21111d9 0xf4c23549b18dda 0xec62a783b088d7 0x23b2661c2a30bbd))) (q (q (w 0xecc26c41ed83da 0x297416f4cc58776 0x2912663c5f514bb 0x33262dd85f30782) (w 0x2fc2665c1c70a4d 0x18ec55f4bf1862a 0x3a605b80e8999b 0x582667c51d0f11)) (q (w 0x58652e8a2d0abe 0x662668c55f0a05 0x56463888db0046 0x1eda669c4dd1726) (w 0x319c2834cd58a3a 0x30c60bf8c3099af 0x20e266cc54311a1 0x18e40754cdb893a))))) (q (q (q (q (w 0x3306660830c99bb 0x257e4af8c5f10e9 0x1f3a62fc6710479 0x5645b34cdf8a1e) (w 0x18ec5a74b6784b2 0x6ec0118cd099c3 0x7442734cd18b3e 0x121446b40338066)) (q (w 0x5943098c2a83a3 0x31ee2df8c7a99c7 0x33962a1848d0bb5 0xa8c2ef8c7b0bc5) (w 0x2cc629c8b308547 0xda24c7c065131d 0x5144c443698446 0x31ee1008c2a9313))) (q (q (w 0x2cf2673c4850545 0x51c11b4b3d8aa2 0x110e2218106846f 0xc225e4c4bb1791) (w 0xc64496430984b2 0x280e1f78a02925b 0x22aa4fac50f13e9 0x96442948ab8a2e)) (q (w 0x232e23288ca90a7 0x25fa18ac31518dd 0x148c669497f8a52 0x2cf62958b3c98df) (w 0x1b620efc16f03bd 0x30c35b46d98a22 0xe0018c5299a7 0x2ca21d8c5110761)))) (q (q (q (w 0xad406e824d0916 0x214e154885299d3 0x178a637c25918dd 0x17c3734ceb89c2) (w 0x184078405f87a6 0x13ee56d84fa99db 0x147c1ae805f06c1 0x24d649a863080bf)) (q (w 0x25422adc70d0ab5 0x1daa461c8c30b06 0x3143b64adb818a 0x1cfe2ab873e99df) (w 0x12cc3a080190da1 0x3143be46d18972 0x81c10086668e83 0x33ce28e87b499e3))) (q (q (w 0x29be1598a6f0375 0x132267ac5910bbd 0x32ac11d4cf786b2 0x96c39f866499f3) (w 0x3aa39fc2770502 0x31ec39f486b90d6 0x33ee42f80ea8e7f 0x22c25afc48b16bd)) (q (w 0xf5c575416182c2 0x8544764cfd80ca 0x2ad407848ed861a 0x16ec3a788a299ff) (w 0xbbc63d82f08e9f 0x2e3a680c25b18f7 0x13aa681c4710902 0x15e2682c543065a)))))))) (q (q (q (q (q (q (q (w 0xc42683c1c9037e 0x2c620f6c30b03da 0x215a684c9c9095e 0x121c38f4bab9756) (w 0x324431b4d0b88ea 0x3246676806107b2 0x269212dc20704b5 0x1dda686c4dd02b6)) (q (w 0x28fa687c47d090a 0x199251fc59118ce 0xbca633c279050e 0x30aa12dc2ef04b6) (w 0x184c680825b0342 0x1534605851284b7 0x6d44538bdb0b52 0x1c6c31541b590fa))) (q (q (w 0x5cc5ef864f07e2 0x7c4b081c704c6 0x94c0768b4b03c6 0x18ec31088771142) (w 0x16a439687210d0a 0x71e002822311d2 0x1cba315c0d50dd5 0x1fac075863110fa)) (q (w 0x6fc179471b8446 0x1c6a605c281047a 0x2f44318471b975a 0xaf44414bd181d6) (w 0x342c688ccc91a03 0x230442b859f02c2 0xb9c3d1881f17a2 0x1fa45d685c90e36)))) (q (q (q (w 0x243e163890e8e37 0x1c6e5d6871b0fa9 0x22ca5e8c47d02c1 0x16a242fc0eb10be) (w 0xfc2114d0b98c6 0x19440014d1384a6 0x330a001c6610c26 0x541a84cc38916)) (q (w 0x345e28d856e9a2b 0x141c28183bd1a29 0x16f420b8023065a 0x13742c485930b7e) (w 0x346623e8d158a46 0xe0400a80190639 0x96a68dc331065a 0x96e05d80c700aa))) (q (q (w 0xc5e18b83190839 0xc6602b833f10d9 0x24c2ef85451a31 0x7b609981ec9a33) (w 0xf9c20b832516c1 0x122c4b08ba9007e 0xb643ef877117be 0x1cd44508b5104a6)) (q (w 0x1c84395868510ee 0x143f485a90e5a 0x1b746844b618446 0x2d44342874b0d06) (w 0x13bc0bf8b610fd6 0x2dc6168b609753 0x2d8605d80c70186 0x96c0c0816719c5))))) (q (q (q (q (w 0xbac4c38691046a 0x2d44104868110fa 0x2d8442487eb0f7a 0x1405b84ef1752) (w 0x60605d80c70186 0x2c7439085230369 0x82451842358592 0xb2411a87a90b52)) (q (w 0x1c6c0c087d50f86 0x4e60a381388303 0x122c15786031a31 0x1a143a58baa828f) (w 0x126c2f288a1113a 0x51c11ac83905b6 0x96e3f4881f0832 0x7b6157860303d9))) (q (q (w 0x1e8c40f848b046a 0x1e0c12d825d0fd2 0x30c0c080b71a16 0x30243ea41818e36) (w 0x2e0c0c441818302 0x96e28f8c32846b 0x81c10080570215 0xae417980ef04c2)) (q (w 0x75434d863b04ea 0x11f42fe872d0bbe 0x1dec2d485bb1702 0x1e0c3c3877f0ee6) (w 0x1dac5e8877a8573 0xae43b842eb8f0e 0x1411181388573 0x3bc0328c8c8273)))) (q (q (q (w 0x18ec4508253058a 0x1fbc58e872d0d0a 0x88c05d80c710ae 0x2e8c6024773800a) (w 0x22d4396855f0d0a 0x16ec3f5878d163a 0x74413a890f0bfa 0xae421784ef0ee6)) (q (w 0x31c06181810832 0x7b215cc71b0176 0x20f43d3814704ba 0xae41758b2f0916) (w 0x30c0c080b70832 0x51e20c842d0e36 0x10ba15cc3ff0031 0x51c260871b8832))) (q (q (w 0x1dce1d18aac828f 0x8d634d865b0469 0x127403283d715c1 0x28c667b8870916b) (w 0x2c7458bcb171165 0x2d862438bce96a3 0x235c5c1c2751471 0x1f2423e81610f86)) (q (w 0x6043ec878b0fd2 0x1f520c0c1470faa 0x2ea63e6849d163e 0x2d820c0c1470302) (w 0xfbc20f4b6188ea 0x15dc29f8c449757 0x1afc4a983d30af2 0x254e1f8841e8a7f)))))) (q (q (q (q (q (w 0x2625e8c45f11c1 0x29746644c458116 0x33de0b48bbc99c7 0x19c607586711695) (w 0x2ec2684c2d70371 0x145e111851702d2 0x30c479c8f301d5 0x21e42114bb18446)) (q (w 0x16ac67b872090f3 0x22845a3868299ef 0x346643b8b2c968f 0x16aa67bc50f19ed) (w 0x21f417e4acd959a 0xe041fb859c85fb 0xb8a68ec1410286 0x105a171c1a9035a))) (q (q (w 0x3c00a832101c2 0x150c68d83810032 0x2d1e16d8b469a3f 0x2d8a62fcc5f01e1) (w 0x25bc1b14b638916 0x94c2c084fa92df 0x13ee461858512a2 0x230e23a84870c81)) (q (w 0x912170c2e10635 0x4f40a082a904b2 0x34865ef825292a3 0x17a691c2270215) (w 0x2f2c05b8551147a 0x5a453a8b4b15ca 0x1cb431086850446 0x1cac39a87210df6)))) (q (q (q (w 0x20d43fc833d0b56 0x9d43cc81611066 0xfdc21987e31162 0x29f445185430c82) (w 0x1ed441e85c91186 0x17dc2488cf680bf 0x5a46798acd0a9a 0x1ed4664859f1066)) (q (w 0x1e6452e8cf300be 0x1db202fc7e3107a 0x145e5a585170186 0x1df2461ccd30ed9) (w 0x2d2c28b80c305d6 0x17942d5872d0c42 0x2cbc23e88d704ea 0x1ffc0b484fa8a2f))) (q (q (w 0x1e2c3d481610f9e 0x11f445b851b0a2e 0x28f619e84fa8a2f 0x158c1704a5d82d2) (w 0x5ec1a6850a85c3 0x2c1c1b0417b8ac2 0x138c19e88db02c6 0x1df4129832509be)) (q (w 0x1cd420b876b05d6 0x1cac05b80c30d0a 0x88c2d587930e5a 0x15344eb8a2a85d7) (w 0xb7c3e787ff0bee 0x1794175878b02c2 0x146c45b8b2f0e9e 0xa7468f83f70966))))) (q (q (q (q (w 0x235c59788b704ea 0x1e1a14ec47d1702 0x9d415787930186 0x5642ca824485d7) (w 0xd361548259075e 0x1e2c3b5850f17f9 0x9d464a8a2d0f36 0x12e459788b705c2)) (q (w 0x310a515c47d11ae 0x144c53ac9d7057a 0x266c55f4a7d8e42 0x147c28887b69337) (w 0x2c1e25c8c94959b 0x2ff63978585178d 0x108a28cc51914b9 0x1c8453e88770922))) (q (q (w 0xf4422f84ca94fb 0x2274398890c992b 0x2eac5f1473185b6 0x1b963728c84913b) (w 0xec2486c49d163d 0x2c7a1d8c6d90afa 0x2b9c3c546d98936 0x2cac0bd81c295cf)) (q (w 0x2abc53785890b7a 0x5ee26e87890bbe 0x17c10482750e29 0x2cae4868cf30f6a) (w 0x2cac1548c650f99 0x2a2a5f1c90d19e6 0x2cac13a8cf311f2 0x1ed45f187e30412)))) (q (q (q (w 0x2e8c6644a8b921a 0x17c10487f69657 0x122c3bd8cf30f6a 0x2a2c41e85bb0bbe) (w 0x7c0a847f7921a 0x22ac33081830c92 0x30120a8c55302d2 0x9e40a8883311de)) (q (w 0x15c42a6885b050e 0x1ca434d865b0e26 0x8242dd88350e5a 0x1ed43fb805f0b5a) (w 0x1dec468853919e6 0x20f42dd85df0916 0x1cc202fc90d1516 0x2dc55f4151895e))) (q (q (w 0x17c67982e48307 0x81c5b6405f921a 0x11b22a9c2f305de 0x16c525473197c2) (w 0x2e402a861480b7 0xdb402d86b701de 0x20444288055992a 0x1cac37a872d0c76)) (q (w 0x1f9c02a405b8b5a 0x18ec02d85ff0fb6 0x16b439586f50e5a 0x16e559885080ab) (w 0x1eac2ff86d90f81 0x214236cc4c100be 0x1523edc7e70bfe 0x2c6c24d84990926))))))) (q (q (q (q (q (q (w 0x1f6c1e7889c80ab 0xb9418b87e90b92 0x1cac37a84c9098e 0x130402f86d900aa) (w 0x12742d6872110ee 0x15424e887280ab 0x14742d6872b0dea 0x137429240558db2)) (q (w 0x14e40a284eb09da 0x28a42bc8189064a 0x14fa031c20b00c6 0x152172c5b9100e) (w 0x58c4cc405586ea 0x15628d8054879f 0xcaa2dccc670aa5 0x861b1835d0042))) (q (q (w 0x1b66010866917dd 0x29f23edc45f17b1 0x2cbc3bf47f7867a 0xfbc39848118fce) (w 0x131c439841f0746 0x1424e8a0b0992 0x1cac37a872110ee 0x172466988110b56)) (q (w 0xe3c39843a38fd2 0x2ec30a48118ade 0xc243e8489d818e 0x2fbc51843098fce) (w 0x7405c860d192a 0x34424e89529157 0x744b083091156 0x1fa407580ef016e)))) (q (q (q (w 0x18ec43b86f5000a 0x1cb4390872b0d0a 0xdd402a83a30b5a 0x1bd440884ca80ab) (w 0xc2639487130e56 0x131c43983ef0ee5 0x16c211841f0992 0x3bc4b0801d093a)) (q (w 0x21dc45386f501d6 0x1c8439586850c76 0x142e485ad0e5a 0x106c27b405580aa) (w 0x146c02a405b8b02 0x8ac208859c80ab 0x16ec2cf8cd10542 0xdd619e89648543))) (q (q (w 0x2724257857d10b9 0x2b921d1c8a710ee 0x12bc1d844118dfe 0x15402f8abb0763) (w 0x1cb434282c28837 0x20cc3da841b0b5a 0x230a161c51b00aa 0x274c3e0441b965e)) (q (w 0x1c8443b841b0dff 0x1edc3d587a9163a 0x15428b441b8a36 0x21dc45381ae8a2f) (w 0x29720d7c5ad0e42 0x31c17247738a36 0x12bc0328a0301da 0x18ec43b88a70e26))))) (q (q (q (q (w 0x1cb439087290756 0x1f3c28b85ad108e 0x1dcc3fe883f0fca 0xb9620d82c30a36) (w 0x2abc37f80b71805 0x1c8443b82a9116e 0xb0c172847d0b5a 0x60c55743ab8a36)) (q (w 0x1cb431d83ab0f6e 0x11f428d82a90b5a 0x1f920c1c2e50586 0x146c0c187ab14ba) (w 0x153c19e84108307 0x180c55d87ab0fca 0xb0c28d80550306 0x29f41d187c08307))) (q (q (w 0x18ec5418721067a 0x60c28d85ad0e5a 0x2f0c2bd8b6885cb 0x229c37d87c10a9e) (w 0x5ac0138c208747 0x2ae44e8818907a6 0xcf45e0806506ea 0x1cb432d87e90412)) (q (w 0x1cac39a872110ee 0x1c841d180050b5a 0xb942fe851b0b5a 0x235a0b5c1830586) (w 0xade104847d056e 0x1a6c15b88af108d 0x5ac3db85ad0e5a 0x5ae28d82c30306)))) (q (q (q (w 0x2f1a0c1c7ff14f9 0xa0c17742b794d2 0xb9610389f48587 0xd821bac1830fb1) (w 0x29c42dc43a3804a 0x28ac14e43ab81d6 0x1046301834c853b 0x1e1a20dc8af1079)) (q (w 0xbac6608133169e 0x29f415e87ef0f4e 0x18ec34282231142 0x15455d85ab0e5a) (w 0xcf44e9871b08fa 0xbae2d5872110ee 0x29f41ba84110fdd 0x15455d833d0b5a))) (q (q (w 0x5ac175871b08fa 0x275c2f3842285d7 0x16b4390851310ee 0x146c1d882ea86eb) (w 0x145e43b8bfc85d7 0x194c3058a711339 0x1a1428b45e78c9e 0x16b4390872d0ca7)) (q (w 0xbae28782eb0dff 0xa743e78c65108d 0x20cc23e86030822 0x5ae0b5805505d6) (w 0x17405d82c11945 0x3ac3ee875700ae 0x16b4396863b01de 0x2cc3be8ce703b6)))))) (q (q (q (q (q (w 0x1f943cd883f0ffa 0x235c13a85fd02d6 0x154175883308fa 0xa7663f83aa8167) (w 0x1f3c3b282b303b6 0x211c2fe88d70166 0x1e6c41f87fd0b92 0x1a6c02a883308fa)) (q (w 0x21dc396863b0d0a 0x5ac3f285ad0e42 0x5ac3f288af05d6 0x6d2059c51b05d6) (w 0x8244e7416b8592 0x235c12687c1028a 0x1a6c23e885b04ea 0x6d62d6872d0cb6))) (q (q (w 0xbae538899d0c25 0x1e1a38dc9510f19 0xa760028851053a 0x2ca019c5d90065) (w 0x138c12545d98302 0x302455d44e38bc2 0x2a5202fc05500be 0x1ed402f87658412)) (q (w 0x31bc0c0405f80aa 0x1543cc80b30fc6 0x15408187cc8ee7 0x23fc150841a8fff) (w 0x148c63887730ffe 0x137402a879900be 0x30b43d540558166 0x11f455782a900bf)))) (q (q (q (w 0x2a6a20dc0550bb2 0x180c02f47739652 0x1eaa02fc0550836 0x3334396441b9806) (w 0x150c2a285ad02f6 0x180c15485e30a36 0x11f402f80b70836 0x17e05980550bb2)) (q (w 0x97c28d87fb0369 0x15402f82e70bb2 0x11f412f877304ea 0x15402f82e70bb2) (w 0x5ee05b8bac80bf 0x7bc0cd405f80be 0x8c0dd8a15111a 0xa8460487ee8047))) (q (q (w 0x104447f8c710e36 0x176429184dd08fa 0x6d6059805500be 0x1a1431d88770539) (w 0x2c7439687210d36 0xb240b5891a853b 0x148c15a8275053a 0xc7214ec2b303b6)) (q (w 0x163c116822b0046 0x345414e84e28047 0xa840da847d0832 0x56447f802300aa) (w 0x148c6868c710bb2 0x5ec05984dd00be 0x167c5838d1c8047 0x1c840b587a70b76))))) (q (q (q (q (w 0x6d4011851b0b5a 0x13740ac8d050a46 0x2cc02a805f0bb2 0x15605b80ea8047) (w 0x29fa02fc3bd0ac9 0x24442d340b387ae 0x14b42958b8482f7 0xa7648e840a836b)) (q (w 0x305a150c1651869 0xa841294411858e 0x106e11180bb018e 0x138e28186170a01) (w 0x176631c88d51039 0x177a30bc5fd15e5 0x8c3f0471b8b7a 0xb1c3ee47738fbe))) (q (q (w 0x208c04b8af28fff 0x9d415787df0ff6 0xde421685df0f2a 0x204628d85bd08e2) (w 0x1d7465c8c4506f9 0x14c03087b30662 0x1cac39a83651866 0x25c41385150b56)) (q (w 0xf2419287f31062 0x45408b84d9082e 0x330c13a826d0222 0x1e5c2ef84470ee6) (w 0x8c1fb842b16c6 0x11c42de83ff1022 0x4460618bac812f 0x45604b87790f96)))) (q (q (q (w 0x1ddc40c850f19a5 0x45401181810f92 0x2e0c2ef4115812e 0x16f408a89dd0ee6) (w 0x297c411411588e2 0x146c3ee82bd059e 0x334c3e44117919e 0x146c08b87df075e)) (q (w 0x25c08a842b0eee 0x167204bc4710b7a 0x178a08ac1410286 0x1fa43e54117855a) (w 0x1843ad41818f92 0x8c3f486c084db 0x204616e8c568fe7 0xf7a40ec5a1164d))) (q (q (w 0x2e5242ec5fb076e 0x2dfa439c55d0692 0x14f4095488d8522 0x3bc00e80ea9157) (w 0x5c41a284fa915f 0x2cdc5518660868b 0x233e58f87e29187 0x15ae2d084b70ad5)) (q (w 0x178c2f085bb0c09 0x235609a809e91a3 0x269211bc28f046d 0x42a477c15f1446) (w 0x22bc07782270076 0x18ec5e9825104aa 0x16a4396868514b6 0xb242b586c68217)))))))))) (q (q (q (q (q (w 0x1fa43f0491d857a 0x18e1ec806292cb 0x150633387070a81 0x15ba4ccc33d136d) (w 0xa6c185499d967a 0x8c40b49b78266 0x50c28349c98fd2 0x12ec5e749cf827e)) (q (w 0x8c0c049f5897a 0x333c52941818f96 0x153c3704a0b8d7a 0x50c09f8a249453) (w 0x28ae1fa8114944b 0x22b62d888ad0bd5 0x28aa518c38b18c1 0x12dc40e4a2b8b76))) (q (q (w 0x292e1648bda903b 0x28aa52ec5c11a39 0xfec1c04a2b8b42 0xefc1e28b4494d3) (w 0xd043064a8b8b42 0x5c41a084fc952b 0x2abe1d983529537 0x2812559c2db0801)) (q (w 0x28142054abb84ea 0x50c09e89c095cb 0x28424e0c4e70a96 0x238258dc143027a) (w 0x312c22e85cb1502 0x10d43ee879d0f22 0x80410387290e26 0x16b4396869b05e2)))) (q (q (q (w 0x1e2c02a824a9503 0x4f40a086631856 0x15613a879d0f22 0x62c2b783251635) (w 0x1e9a58dc3d7075a 0x28ac2a68a251452 0x28c43608309066a 0x2c6c02a845f08ae)) (q (w 0x2a043d287f30d92 0x1cd438982f10402 0x1ca421a869b0c76 0x2c7c5a8872d0e56) (w 0x5c28d87dd0b5a 0x1e743c88013001a 0x29a44a4405587ae 0x3400b850b0692))) (q (q (w 0x25260a1813f0026 0x28965c48c0d0d21 0x15616380550f45 0x108a514ca7909d5) (w 0x6ac4e04a69866e 0x13aa4e0c143027a 0x150c48fc335123e 0x2a0658f87a294f3)) (q (w 0x30f43c58aed0495 0x9d4230845d11c2 0x4c0a085cf0b9a 0x2bb63ce8791027a) (w 0xcd458dc0e70851 0x14e4275832506ba 0xfd42488143027a 0x4c00b800d0d92))))) (q (q (q (q (w 0x173c3dd8aec964f 0x143454083d7164e 0xfd408a85af1382 0x4c00b800d0d92) (w 0x1ca4389872b0e6a 0x28a23ddc7a5163a 0x4f41d083ad1a36 0x125c3dd4a298286)) (q (w 0x2c7439487131452 0x16841fa81150b82 0x4c00b800d0d92 0xf5c54089c10a1a) (w 0x15e40f0856e8f77 0x1cd438987bb164e 0xf5c58e872b0e52 0x16844e0850d1502))) (q (q (w 0x4c00b800d0d92 0x5c4058b1d1222 0x13aa3ddc013001a 0x15bc2ae85391a36) (w 0xde41b98a5c9453 0x4f42a68a2894bb 0x12743dd4a298286 0x25fc68b47bb9502)) (q (w 0x1ca416982d90e26 0x153c4058b1d1672 0x4c00680170dc2 0x2bb63d387a50f22) (w 0x159c2a5891f0a15 0x1cac1bc83730e6a 0x202c08a8b1d0b8e 0x1b241fa8aed0b46)))) (q (q (q (w 0x1e9c24a849b093e 0x6ac4e0850d0f76 0x4f4009800d002e 0x6dc0d88143027e) (w 0x282a3ddca8107ae 0x25244a089cf0a46 0x34140d885a31016 0x1b243dd8143027a)) (q (w 0x3454087a70936 0x22ca48fc013002e 0x1c4c5ec8d17071e 0x16b439587290dea) (w 0x1eec2e483d70f22 0x1444540849f092a 0x5c48f86e10a9e 0x1e8c3d38013001a))) (w 0x123f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,551308944146944954005249222221244913467396),(2,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,99143871166979902219583558),(17,139102516093015),(20,567635518703615654761033194116099912826885),(21,515044718053547161499015979150),(23,207266465685591),(25,77682819007700592556933288),(26,1044959372592316565),(27,1062977070576599244),(37,13825794191),(42,10939539521),(45,108202919607636519708975187),(47,131407076188334),(49,111233277801816093196886033),(54,869295895300423853),(55,5517478972235631742642921981149188),(60,51681207664666),(61,544759511306622050728527675525),(65,25233924199),(73,1139540463197888669),(74,126035128804232467466305562),(75,77380587521269540861190228),(84,15827675737901775355923),(87,56629009915912),(89,202317321011297),(95,572010483352567861),(104,207993875794555023565875363844),(116,18791702536),(127,69827377963111),(129,8120705077),(130,2302073),(133,4464589483686459064364),(135,11806335077677747380245),(136,8120606749),(138,137455463973027),(139,9445872506202152771757),(142,66498483964537087903039633),(149,6247145584145743035067464222392326),(155,1315079681447624741),(156,6287809437951726278513988089298948),(157,1139538264241643693),(163,1139537711398051893),(165,563017029335293981),(166,1315075283132653572),(167,1315079681179164676),(168,1040471),(176,9408979015305954599074),(181,124830151204862004552196161),(185,10847144907794660253702),(189,25569468520),(190,609133602644441523650890629287),(192,1139528365549494324),(193,7647102322954301177940492811952180),(197,1477237858758156356),(198,1319612968828518444),(211,307041168527758110209454997532),(215,572023680109699159),(218,1612355194233610310),(220,262474118076930293647676858374),(221,102266259734690),(225,981897982156013608),(227,4464571480832016187412),(230,126034501461787381667758092),(232,1148557008301424797),(233,1135034664614461636),(239,13209264929842041069615),(245,9445602263833211363488),(246,76472860116356497841340573),(271,1711436585126027349),(274,1387155418501308469),(279,9408947487359112798355),(280,12081062043),(282,1072087508490764745174706987016),(283,11363757328498919055401),(301,180325276221481),(308,1153060607928934588),(309,77380587633858430155210914),(310,116557896908809),(311,66527433310261),(312,1108009767241474203),(333,869298643609600157),(334,102770058275970783923052564),(336,262463237744544753136515039236),(337,9445872497402972487837),(345,1139514621721690274),(347,1540401503775940670),(348,75566055071188231870718099),(353,1441187619047645213),(358,29058670645),(367,1148524020670759074),(368,9445881507353221144751),(369,12886466733),(370,111225861422535541751554093),(373,14943123743886230568966),(379,116561924366485),(380,13208422760010325221414),(381,77379554490085665703985309),(382,227055661408321),(385,1112492474403037348),(388,4203859268256050382638789000968819347024265244),(393,80273342496835),(394,307041169819187842248950194204),(395,188022797295683),(396,6308945927),(397,9445881514501254799550),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(405,1459212463857246212),(409,116561924366468),(418,57181517570055),(419,12027736550504854511622),(422,9445872497404247711913),(424,117661570228358),(425,126457663250566),(436,1387155418836803613),(438,15053020595190753755202),(440,923326993851793540),(442,4686017987458655510598),(443,932334193106534532),(445,1697926884815781926),(446,986377388634980484),(447,1540401502702059582),(448,119860593524899),(454,12101555061892823228486),(465,12101532525199028715525),(467,1657384043480211504),(469,792366253861023416916715479046),(471,9445872513898734166197),(472,8523669591),(487,20805312679),(490,1477288986652958799),(497,15034097808),(498,1071984270166769830),(505,14757823148216879308818),(511,9224371956933029240979),(512,1720444885033345086),(520,4362469384),(525,767554863326387013758646296597),(541,563017031751532604),(543,13577272069241694453807),(545,122608030015634),(565,2515281263158786803705049862651932),(594,13577272056596169883695),(597,9408911458013143376062),(625,74357719601440902301991080),(632,124826092380720636409298983),(637,468430991934406694),(642,14021056788617746849869),(644,123314344747336099095494722),(649,207263780880446),(651,1860157077319245889),(652,6912925737),(659,32038674249289998237212676),(664,13208337187768711503919),(665,13577272056596035665965),(666,193528878342224),(667,1657381843852976176),(671,65804250032556289873488973753290801193),(672,37480722275684918933962796),(677,138554371571884),(681,1819630178432196668),(685,311994441502579288907440308268),(690,131407076245678),(691,139654017433774),(693,1148557008301646014),(697,911213333409656503150812930056),(698,1914090322020401200),(707,1878068121400131634),(715,1022438075987951764),(732,14906410421716554989597),(738,9076816018191838306482),(739,1144052860663316666),(748,235851083325460),(755,10884840047670129213446),(756,13909417055807135875151),(763,1153061708313116862),(764,1720444885033214014),(772,262470492258846274375257702404),(773,1769950938648330244),(774,1787965337157812228),(775,59378191638545),(776,15237379927543069704211),(777,1823994134176776196),(778,1842008532686258180),(779,77078356088885531173904590),(780,1751958533056086060),(781,1878069772278399036),(782,13909259409475521249300),(783,562996686222671901),(784,3547445),(785,53332488675398),(786,3350797),(788,3481873),(789,64381941429492603098791988),(790,14352044320389790793794),(791,153937332477957),(794,3449113),(796,3514649),(797,3547417),(799,1657385142991986736),(800,1008926177124515936),(801,991240),(802,3547423),(804,3252517),(806,3186983),(808,3252519),(809,1950285694715486273),(810,3350823),(812,2433032),(813,3547433),(814,14499618272979467206722),(815,563016480049553468),(816,1783483730447679532),(817,14942340130748496445506),(818,1819512527466643500),(819,1842030525603495980),(820,3252549),(824,4026966036),(825,4612100396326377136148),(828,8120967235),(829,2548009),(831,3449143),(834,3547447),(835,262462633392378466706752110620),(836,1585336894333083677),(838,3350845),(839,10000212072),(845,3547457),(846,1720444885033402430),(848,3252551),(849,3318085),(852,3318087),(853,3318109),(857,3023177),(858,3481929),(859,8121024532),(861,80273342496875),(862,756685010740740136),(863,14610298737421724516418),(864,954843394345042004),(865,864771401797632064),(866,1134987379439861884),(867,1143994578694602878),(868,963850593599782998),(869,463921344993206292),(870,3416405),(871,13909408048608015351885),(872,9408852910117267865652),(874,2398355985748044693524),(876,446468079780826202061856875920495798173762),(878,3514711),(880,1035908187637710950),(882,1139514613868953628),(883,262470492037476332790507159556),(885,810728206269186100),(890,3514721),(891,657604719426961424),(893,3383655),(894,3449191),(895,544992736429400129),(898,37480722203628425615786028),(901,66527366463575),(902,1652879341253935148),(905,3481969),(906,544992733879042096),(908,3023129),(909,1153060607593504956),(910,572023680109387824),(911,119860593524856),(914,66527701630993),(915,9408970012501860516002),(919,20804280370),(920,2515281262251981731506388558430236),(922,3514697),(923,69827377684533),(927,122106193731505510781788213),(928,1035913683047981077),(935,1153061709319733421),(939,66524816048176),(940,20804788277),(946,8120705065),(953,9335016377178527531072),(954,35738289143858),(960,15237452008780970213426),(967,68010194790009567702106260),(969,4464580473187864035348),(975,1720444884832075841),(976,1720444884026376243),(983,544992733543440404),(989,138552760623201),(995,959367887847760019),(1001,1753173),(1005,500916249372878661663855162300793438617629),(1006,544992733879058492),(1012,712789),(1017,9334710100518767632471),(1019,13909998093276321472599),(1021,572023680109387836),(1023,66527433334844),(1024,8255381566),(1025,732948758678933967724783665156),(1026,77380661434346623454322867),(1027,14648255077280830210052),(1029,80273342496888),(1031,14942340133497879494722),(1032,210015244730415),(1033,1035926878865449012),(1038,1148557009174143191),(1045,13577290084189959888913),(1051,25300623429),(1056,1711473419906539573),(1061,1819512526996881452),(1063,911233885738912796999607222316),(1065,9335065917328211648672),(1069,21475369020),(1070,631424986976076867163420983486),(1071,6510313492),(1072,1720444885033271358),(1073,210015244755038),(1074,1657385142991847469),(1075,114860497212369227316109380),(1076,207993875794555023565875388422),(1077,51682885550100),(1078,51682885550088),(1079,108313439240333),(1080,188022998622278),(1081,9408884439714182652111),(1082,169330495422517),(1083,3383639),(1084,3837346153530684653576),(1085,13209264929842041241638),(1086,3383607),(1087,8523137032),(1088,18858098738),(1089,4161183764),(1090,8523522101),(1091,210015244755041),(1092,3416445),(1093,68725986926652),(1094,169333179719709),(1095,1720444884832018494),(1096,1153061708313116883),(1097,66498963579883003948712076),(1098,47834259308564),(1099,51682885648401),(1100,20804755518),(1101,194072325898302),(1102,1842008535035191302),(1103,188022797295667),(1104,20804255797),(1105,1153061709319864540),(1106,210015244755031),(1107,3383679),(1108,1387141674136125469),(1109,51177813408810595619684113652467777542),(1110,4686036011203483729982),(1111,2293765),(1112,1148557007965921468),(1113,23623114844),(1114,6510272553),(1115,1148557007965921461),(1116,68725987041367),(1117,4686022490508124471376),(1118,1391681012522254396),(1119,13577348634285194215472),(1120,1157494381789249600),(1121,980563370873363782899528638510),(1122,34088887427092),(1123,194068164886588),(1124,1878030185027371028),(1125,4612068857384486019092),(1126,1148557007965921437),(1127,1008911877768200256),(1128,9335115473969160388796),(1129,1720444884831944769),(1130,68009752068149049088393352),(1131,1148557008301686972),(1132,5704785973),(1133,869296994543542434),(1134,169328347742228),(1135,7464798320405253933122178593194032),(1136,262470492037476332793191841836),(1137,959370087072440467),(1138,3088693),(1139,2531449),(1140,66524010545172),(1141,9445872513898734067869),(1142,5192923322692747408753945948192913),(1143,8560248618089079537797),(1144,3416373),(1145,32988906012692),(1146,3449209),(1147,16913375373),(1148,21542936680),(1149,1139534963693428900),(1150,4464580494630958309396),(1151,127006747828393),(1152,633893309312739995191453434013),(1153,9335052421375286984858),(1154,126033652911562739270451205),(1155,1148557008301629628),(1156,9445872513899069612189),(1157,22885113960),(1158,8120967255),(1159,4362567733),(1160,3121529),(1161,175926223011881),(1162,1044959372391325892),(1163,1044959373397991630),(1164,1396185707835703334),(1165,226503757905980),(1166,626465669888513292906875330623),(1167,139652272250977),(1168,15089914069593136472110),(1169,175930383802416),(1170,3449161),(1171,9445881522749001547998),(1172,3137847),(1173,4686022485557972975654),(1174,32039670540121858879045636),(1175,572025878461734977),(1176,4612122919274464075836),(1177,4612235510914415722556),(1178,18858000422),(1179,169328817643556),(1180,193522570109008),(1181,1139538264241840292),(1182,170428463489062),(1183,180326886834193),(1185,2810167),(1186,1711437685778645084),(1187,1531278304836354068),(1188,76473634960693279736823971),(1189,4612172460519632535612),(1190,37783433354950489835978772),(1191,1148555905367113890),(1192,1139516820744904867),(1193,188022797295635),(1194,14020088513050339409969),(1195,98966516178965),(1196,114860497212360430753120276),(1197,53331011903508),(1198,180326417088553),(1199,11364509447229077258244),(1200,1540401502701559815),(1201,108210298332288151586324518),(1202,117660629770304),(1203,869298644079460514),(1204,851279847053607069),(1205,1044959372122628260),(1206,20736802824),(1207,57179973926920),(1208,22078980104),(1209,153937332576264),(1210,1139548159443697837),(1211,11275468809),(1212,436899746758688776),(1213,1139538264241578148),(1214,1720444882952634419),(1215,37782953658532082238308398),(1216,50583239688212),(1217,20804788262),(1218,169880385634374),(1219,3481897),(1220,6087893945076429258760),(1221,50583239802900),(1222,414377900465356808),(1223,292766964349476884),(1224,2629652),(1225,35738289045524),(1226,20804280358),(1227,20771337592410081520240230993746149422),(1228,56631359160407),(1229,238718270793089044),(1230,61146678563865985865969347980081709100),(1231,18790916101),(1232,20804182054),(1233,175930383802428),(1234,1044959372659425413),(1235,2629640),(1236,35738154827784),(1237,21475369008),(1238,153935184723973),(1239,62870636653085369849487502),(1240,226505905594448),(1241,436900846740570182),(1242,13208945174268498165830),(1243,633893309312767021187264168093),(1244,67707446749699107198189704),(1245,1477237858892300296),(1246,1711436586065240109),(1247,959367887847833733),(1248,16913334435),(1249,468400752277372936),(1250,35738154827796),(1251,1441220604597764125),(1252,1139533859148005463),(1253,216195324652453896),(1254,26391030841364),(1256,162730942472230),(1257,188025012019287),(1258,13208364209916567248966),(1259,15237506058024617959494),(1260,633883637795502616463772221585),(1261,633902376256405123706014400657),(1262,9335178524913699397813),(1263,1477237857079926792),(1264,1720444884832018526),(1265,12544348966810663755796),(1266,66497856833787026402869393),(1267,631419243840446821342454792354),(1268,77380661420849020926615742),(1269,869298644079460476),(1270,119688268305299409180672066),(1271,15238406781248694181926),(1272,468418346409426952),(1273,544992733879058449),(1274,9408843898519966613556),(1275,77379554490089513994952849),(1276,126457663250599),(1277,9076870067985173766183),(1278,1481743658012770352),(1279,7859141737249454235781),(1280,9076843046387409543207),(1281,22951977047),(1282,4612231011163079073852),(1283,4686036011203080978492),(1284,3088727),(1286,35738154868756),(1287,4686036011203080994878),(1288,124257968619629),(1289,9335178524911887360157),(1290,9076843046387410083975),(1291,37783396443444095414935572),(1292,1108016365720617126),(1293,77380661366797577248817318),(1294,1022420481855627428),(1295,77380661335254237378371750),(1296,66527433515075),(1297,1022418282630906004),(1298,68723839320117),(1299,609138438753494290996719329319),(1300,7464558155805691359590761722871888),(1301,1148557007630540963),(1302,1139516821281816738),(1303,1108016365720617129),(1304,1477237858623922246),(1305,66524816064560),(1306,11438134387408771989627),(1307,138004548583588),(1308,8120705084),(1309,68727597441053),(1310,57181517570086),(1311,63475789152289317674941344807625154622),(1312,8265123243004034801759),(1313,1477237858892283912),(1314,9445881522749001416894),(1315,869296994543485073),(1316,7121289990348714803263),(1317,1720444884764966977),(1318,193520556802139),(1319,210027525693534),(1320,869296994543140880),(1321,8121024553),(1322,18791178269),(1323,9335178530960543547549),(1324,1783483730917580844),(1325,20804255763),(1326,1148553159608279203),(1327,9445881522747390746814),(1328,77380587377136757713928349),(1329,193520556793941),(1330,18791178259),(1331,9408843898520101027960),(1332,188022797295695),(1333,12545182136590219591700),(1334,50583239639060),(1335,77380587498728999716487330),(1336,1823994134915096582),(1337,981897982156210240),(1338,8377269068685465823023291995570239),(1339,9408979023552426025150),(1340,812165138668151754281867608144),(1341,193520556744781),(1342,113950704380119625503531078),(1343,202317321011280),(1344,10939539550),(1345,2293801),(1346,1585335794821406800),(1347,208924121587772),(1348,144294678971646624732480153884450944811036),(1349,77077212323189069018480783),(1350,1711436584052031547),(1351,1711436584052023325),(1352,9408965508355497582782),(1353,1720444884831576111),(1354,14647178704324095262724),(1355,1441220604597878829),(1356,1711436585126035507),(1357,1612349146718330887),(1358,1139542110049312935),(1359,20804149295),(1360,1711436584051941421),(1361,1711436584052072507),(1362,869298644079050780),(1363,25300205576),(1364,3088392),(1365,8121024520),(1366,20605184100368234123130393486312914948),(1367,126457864577158),(1368,77380587498735597255950484),(1369,210015244755047),(1370,18858582120),(1371,990910129817288852),(1372,1477237857751449641),(1373,6973432276343065378899),(1374,544758000333963606812479692934),(1375,18790817812),(1376,175930249584699),(1377,8117535783463230546077),(1378,1720444884026376251),(1379,1153060607123431581),(1380,2891784),(1381,981902380337037398),(1382,15436415081),(1383,1657454966879404136),(1384,35738289143828),(1385,1139532215585316984),(1386,76473265944715673285705885),(1387,20805312562),(1388,57179973910536),(1389,89620667342869),(1390,122408425186410819356295234),(1391,7464832944337719897384996473012270),(1392,53332622835720),(1393,1585335794821480477),(1394,841837010110502034875311685652),(1395,103366442377268),(1396,1130504673687797908),(1397,436900846270316552),(1399,29059178549),(1400,77380661420849021262217422),(1401,77380661434351023514378446),(1402,968389929234120836),(1403,1720444885033402462),(1404,66498484090639526938181777),(1405,9408979015306290380975),(1406,12987985065750416711748),(1407,2293767),(1408,1531292598487629853),(1409,18791145543),(1410,812187197062890234389511913540),(1411,1148557008704381135),(1412,1396172513696170031),(1413,421967749342159459622588177011004198264836),(1414,193520556703823),(1415,23690420328),(1416,544992736026804316),(1417,14020088513050138124341),(1418,193520556818524),(1419,25300836444),(1420,188024743510103),(1421,74357129229057803179671686),(1422,3080313),(1423,8120967262),(1424,124255820685381),(1425,196819494387791),(1426,1720444883556876350),(1429,93701196901656510041022517),(1430,188023401332823),(1431,1148557007496159389),(1432,13577871048541890682921),(1433,6936846556150277352341345514569732),(1434,10810269458237556883522),(1435,14020966716625669070893),(1436,572025880273862718),(1437,1531276106215890964),(1438,33551491928950896100589612),(1439,9408852908469007302810),(1440,1153061706366836926),(1441,66527433310258),(1443,8523259933),(1444,1126035162276708530),(1445,169328817643540),(1446,3547156),(1447,18790916125),(1448,8120967260),(1449,22951944259),(1450,3375225),(1451,1148557009039925468),(1452,77379554490089513994952861),(1453,21476384833),(1454,32038932580268223836233732),(1455,9445872506201683009693),(1456,9335047913926496256052),(1457,9445872513898264404125),(1458,124257968168997),(1459,8560244119437724524713),(1461,138554371571901),(1462,1819512527936544812),(1463,262470492037476332793527386156),(1464,8120582182),(1465,24092491814),(1466,2293777),(1467,1035947774888738918),(1468,544759511306770669516230901905),(1469,2695489),(1470,4685968444013859700798),(1472,1148557009039925461),(1475,9334867750697129189524),(1477,9445881518900173889758),(1478,1540401503171960870),(1479,981901280825409620),(1480,8301958157414907936913),(1481,106115422920873),(1483,15053034108739421585474),(1484,314468809833471633322033012780),(1485,9408708777335999340706),(1486,114860054490519155673505862),(1487,227055460081726),(1488,1017926228882333860),(1490,15385147558008279416877),(1491,16040902799),(1492,123157382619188),(1493,188022797328471),(1494,991252),(1495,8302030241948725649460),(1496,4026966045),(1497,1585335794821365789),(1498,1130524467044843668),(1499,116558701961237),(1500,544992733677658150),(1501,1153060607526084765),(1502,227055460081702),(1503,188022327394323),(1504,188023401275411),(1505,13208364209916567371863),(1506,544992736026787920),(1507,188023401275474),(1508,1148538315932745878),(1509,20804059155),(1510,13503584176538181550119),(1511,981897982156111924),(1512,17614238568165740544017971682778382365),(1514,9335178530961348853917),(1515,1657381842846081063),(1516,7464233776522854857858349510787138),(1517,1720444884764966974),(1518,2576128491667288936085707345477676),(1519,252559716987521837668862312452),(1522,8744747577974843482260),(1523,2150173130585465956269840052797468),(1524,13577299091390087168077),(1525,74357498236005668642668679),(1526,8560329705974398263431),(1527,119687567288493311217205314),(1528,32039855016569794759639046),(1529,8117526774614708363397),(1530,8121024529),(1531,9076870068535266394247),(1532,105011481477173),(1533,117661570228361),(1535,169334790332452),(1536,66527433498677),(1539,14020088505352482988085),(1541,11807303351597028188180),(1543,20805116031),(1544,1711437685778645052),(1545,23624130657),(1546,170436315299878),(1548,1657384043480195120),(1549,563000536660934709),(1550,126457663250575),(1551,1387176309222187044),(1553,1531292598890307652),(1554,153937332297736),(1555,1657385142991953997),(1556,170428463554619),(1557,14905446628856040955950),(1558,991273),(1559,20771337592410081520240228794521468957),(1560,12415574057),(1561,1477237857751433257),(1563,13578199811314688704559),(1564,1711436585126060123),(1565,66526762426430),(1566,1711436585125765173),(1567,14647106646730057334788),(1568,2150158270771006118245676865724465),(1569,1153061707239112815),(1571,66527433498653),(1572,2150158270771006118243477641109550),(1574,981897982155915292),(1575,8120705071),(1576,10847144917140509089798),(1577,11438305440068146454534),(1578,1842018981268070406),(1579,1720444884831682607),(1580,11363685274753373192237),(1581,13577375654783513796655),(1582,10884056434532395089986),(1583,270245117116448776),(1585,25301082165),(1586,69827109388341),(1588,85769960726549),(1589,1144000075715485717),(1590,269902967459890680502558244892),(1593,1013431426018943096),(1594,1013429776952729720),(1595,13614192579538177417286),(1596,9664659465),(1597,14906410421716555120693),(1598,138554371514557),(1600,1612345848116297775),(1601,1013431426018943123),(1603,14093884496541143916583),(1604,61146597429268858893059467106385444868),(1605,1736791),(1606,252559716987521837668862337028),(1607,9298203972522206658692),(1608,57179302428689),(1609,1544791852162007047),(1610,193520556679197),(1611,1148541615004549240),(1612,153943708663860),(1613,10331190090160359579700),(1614,9335065932723052249140),(1615,14610298723676486770732),(1616,18790645767),(1618,9408915964910768808070),(1619,77078245480481431733387407),(1620,76171071383316655280201876),(1621,2531348),(1622,20805115954),(1623,2535563671855448907461402672087084),(1624,50583374045237),(1625,2150190453584585906418744278794244),(1626,15053020595190955098178),(1627,1481744757793030224),(1629,462804624196584106184806590227570263031828),(1630,175926223011885),(1631,1139534415615606904),(1634,9445746396615621009568),(1635,633902378470293669816944828578),(1636,9445881522749001294014),(1637,32038784983798735534596100),(1640,631419546256495266526410383522),(1641,66527433236509),(1642,1035920281392980070),(1643,76775866388575340004229286),(1644,1153061709319610556),(1645,123153356152919),(1646,3514388),(1647,1035926878462746676),(1648,29058572317),(1649,77380661434359818600587426),(1650,1153060609606656157),(1651,9445872500151751557277),(1652,1139527816062607517),(1653,9445872504552885289125),(1654,18790645777),(1655,756690505009790997),(1656,1842030526073356337),(1658,1153060608063275196),(1660,29140413874196),(1661,2891796),(1662,53332622516244),(1663,66527432966152),(1664,12818227220),(1665,9335065932723455115348),(1666,1139534964834541732),(1667,1657381842846064677),(1668,262474118261451777580300820486),(1669,8523817013),(1670,1044962121438535813),(1671,1139534415614607388),(1672,77380661434359818599440404),(1673,12618969113984703545351),(1675,1657391190708682832),(1676,227056064118871),(1677,119861063303365),(1679,626469296850763880140341936284),(1680,6287799536849152954236053957427204),(1681,262463237486299344951694114820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595109,get4 s2595109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2506515849d0f2d 0x247a4e7c2d31589 0x1eee54087bb1282 0x168c2858a791291) (w 0x2f642a6854f0f36 0x1cac39487350e26 0x127c405851b0b56 0x1fa436488b10f4e)) (q (w 0x11643b587a5055e 0x112421a845708b6 0x4f4009800d002e 0xf5c3c88143027e) (w 0x1e5454080550f1a 0x14ec43340558f76 0x146c5e247bb864e 0x3400b880b123f))) (q (q (w 0x15602a83d70026 0x1e2a4a0c7e90f29 0x2dc0658adb170e 0x282505c13d0282) (w 0x28ae199839b0722 0x152c47b83930141 0x28ae0988a2b09d6 0x38e125842b01c5)) (q (w 0x24743ee4a7984ea 0x1b2402a87990a36 0x5c006880b0fe6 0x4f40a08a790026) (w 0x1fcc36480550f32 0x4c00b800d1016 0x1e344f580e294f3 0x6c409e814114f2)))) (q (q (q (w 0x1b242e480550f32 0x5c006880b0fe6 0x242c57240e38026 0x29e628689c09217) (w 0x18ec12c8a830d79 0xaec53c85a50e5a 0x202c0d581b701c6 0xaee0098017001a)) (q (w 0x50415d868f0491 0x202c0718a79027a 0xaee00b8013001a 0x50415d868f0495) (w 0x202c0718a79027a 0x38e0098017001a 0xaee2328a05142d 0x97c0ca81931455))) (q (q (w 0x343ff880a940b 0xbca50bc013002e 0x2afc35e4a2b841a 0x92c12c80b71503) (w 0x8cc09e814115ce 0x1cb431d80e3054e 0x285c3c68adb8b5a 0x5c009800d1016)) (q (w 0x3456d880a8f1b 0x1bda50bc013002e 0x18ec50b8a0519da 0x92c05b85ad0e5a) (w 0x5040d589c115ce 0x1543cc8143027a 0x202c2e480e30466 0x9d40098017001a))))) (q (q (q (q (w 0x18044f441ab8f1a 0x94415e82db0f4e 0x5c4a88a808f1b 0x4524a8c013001a) (w 0xc524f4c3fb0b7a 0x1b841d0888f0872 0xd42a185230702 0x4541f3840d0816)) (q (w 0x1e740a1813d0bc2 0x343d2879500aa 0x28208ac0170026 0x6540c9807507ba) (w 0x1e6c2a68a3f1292 0x4fc2d7888f0bd6 0x1e6409887a70362 0x4244f4811500aa))) (q (q (w 0x1e940e887a7090a 0x32ea08ac0550f32 0x15bc2be843d074a 0x14e42a7888f164a) (w 0x16242d185e10dc2 0x24744f986f7022a 0x4243ce879104be 0x1c8c3668a0b090a)) (q (w 0x1ca43898721114e 0x1e940e887a70b52 0x202c3ca80550f32 0x4c00680170d86) (w 0x16a4396863b12a2 0xad45058ae70496 0x4f40a081ab0f4a 0x202c3ca80e30466)))) (q (q (q (w 0x4560098017001a 0x340c9c51b1015 0x4520cac013002e 0x1543cc81950856) (w 0xa9c42d86c2822b 0x9d42d2872d0d36 0x1fa436080dd0496 0x1fcc09e814114f2)) (q (w 0x5c40581150f2e 0x38e0718013001a 0x1fcc3d2828510b5 0x1a6c00680170026) (w 0x1bac36185a90e5a 0x5c006880b01c6 0x1cdc3d241158026 0x3400b80130fe6))) (q (q (w 0x202c07186eb0f4e 0x4f600680170026 0x202c28787f70b55 0x180400680170026) (w 0x1543cc8115027a 0x6ae66283508283 0x1c4c28d8a5d1451 0x142c4058b1d0e52)) (q (w 0x1064300847f0356 0x4cc0a0879b0b3e 0x3402a8799022a 0x50c09e80170026) (w 0x2aec0904315827e 0x280c03a841f17ce 0x124425984430702 0xf341ec82fb0dee)))))) (q (q (q (q (q (w 0x157418a83c907a6 0x167c43b81ab0a16 0x146c58e879b0e42 0x424099847f0282) (w 0x1e440db8143027e 0x1fcc3d284190f3a 0x4c00b800d1016 0x1e6408a813d0c02)) (q (w 0x334a08ac40300aa 0x1bac08a801b14f2 0x3440587f301c6 0x4564a08013002e) (w 0x2afa090c5231381 0x1cb431d813d8196 0x202c09086bd163a 0x5c00680e30dd6))) (q (q (w 0x2fe42b541218026 0x17dc02f8428827f 0x9443c682bd0b26 0x12dc2d081b101ce) (w 0x88c00980170c02 0x1cb434280550f32 0x65407186eb0b4e 0x3440581150d92)) (q (w 0x4fc0908013002e 0x1bac08a86c9032a 0x1543cc880b01c6 0x17e00b800d0026) (w 0xa0c3d281d10ed5 0x1b0c3ff8275050a 0x1bac405879500be 0x5c006819501c6)))) (q (q (q (w 0x10ac02a87990026 0x45436480550f32 0x1560098017001a 0x1bac02a8c650f4d) (w 0x34405819501c6 0x1b82006c013002e 0x11442e840138b46 0x154c1448b6c802f)) (q (w 0x1aec15e856b0d8a 0x3bc02b86130d36 0x32458e872d0c76 0x202c28d86b7017a) (w 0x156189842b0d82 0x19840e8827b0d89 0xbbc103820104ea 0x15c306805505e2))) (q (q (w 0x313434d863b01de 0x31405e80c90e5a 0x1b0428d86b7163a 0xc4c35d842b1016) (w 0x341b8837706fa 0x154201843080ab 0xc743478ab680bf 0x1cac37a8c13001a)) (q (w 0xddc02a86410b5a 0x1c7c006837d06e2 0xdc41bb805f0d82 0x1560c9800d06fa) (w 0x202a02fc4911635 0x14340e940e38b52 0x48629d85cc822b 0x4fe34a86351505))))) (q (q (q (q (w 0x506164820905e2 0x296c12880571a45 0x18d433f80ef115e 0x64e103810a8287) (w 0x1cb434d819585e2 0xc4c35d82c901c6 0x15640580550d8e 0x184a071c4630f75)) (q (w 0x159a0d5c0bd0192 0x6c6283850103ea 0x2c6a0dbc05717e1 0x229c20086e10b46) (w 0x283c2d284910e42 0xc7419186c5022a 0x341b88321063e 0x17b208ac80b05b6))) (q (q (w 0xc7c2c485af00be 0x17e16d800d0642 0x112400d80c514d5 0x229c02f89dd1426) (w 0x1c8c39086850d9a 0x1b0428d85ab0e5a 0xddc02a8a730856 0xb6c006837106fa)) (q (w 0xdc452081151016 0x156006837d06ee 0x168c285816306f5 0x2c942f786e10a9a) (w 0xc7c19185a900aa 0x156006880b05b6 0x143428781b10dc1 0x341bb831f0646)))) (q (q (q (w 0x202c2f2850f0026 0x15445086ea8027 0x1cb43908685114e 0x4c40582db0b4e) (w 0x1562518b1e8027 0x202c02fc491163d 0x4c36384b70c82 0x341b8837706fa)) (q (w 0x34190831f1636 0x4e00986c70b42 0x15fc21d4115885e 0x6c14880c30f26) (w 0x71a00dc44908fe 0x2c4a0d8c6010fee 0x8f42bf81451422 0x173a0fac2850f26))) (q (q (w 0x2f0a18ac23d16ca 0x71c405431f8a9e 0xdc41bb80131596 0x2f721bdc00d06fa) (w 0x13f420086cf03c6 0xdec19e854f13c2 0x16c44de831504fa 0x7d453981b10d8e)) (q (w 0xc8c00d8417016e 0xc8418e83130d76 0x188428d87e90d82 0x1bec39188890e5a) (w 0x1b1458e8721114e 0xddc0098acb0fe6 0x202c006837d06e2 0x146c0d7401b822a))))))) (q (q (q (q (q (q (w 0xddc0098acb1016 0x6be006837d06e2 0x6bc0d8c8ff0dc1 0x5ca0d7c00d063a) (w 0x6c20b9c33718ba 0x6c635e800d063a 0x145c53e860114e5 0xcf439686850e42)) (q (w 0x1bac0d786c70362 0x2c7428d86bd0036 0xdc41bb80131596 0x454405800d06fa) (w 0x2c74396863b1506 0x15f421040139016 0x4560a888568037 0x182a0d7c91503a5))) (q (q (w 0x228406841b18176 0x21d20fac00514b6 0x622189c3e9130a 0x117426541898cb2) (w 0x194570431587a2 0xc8e111899a8643 0xdc605083b90131 0x26ca1bbc01b0b99)) (q (w 0x3ba1bdc4990796 0xdf602b8171126a 0xe060e581c50ead 0x46a1dcc0571555) (w 0x41a055c0ab0162 0x174a083c1230882 0xcaa1e8c2930a7a 0xf342354385870a)))) (q (q (q (w 0x10061548b6a87d3 0x10f611180c30da9 0x110622c8505123d 0x21dc5de8a010845) (w 0xf741ed8bce8887 0xdcc241807a88d7 0x2460fc809080f7 0x2ab2282cb8b0a15)) (q (w 0x22bc07780eb00ae 0x164e02780e68acf 0x178634286fd12c5 0xc322f6c3d915b1) (w 0x89c15045ef8536 0xb4c16c86868c83 0x1d2c2f0874485a7 0x8142bc45e18bd6))) (q (q (w 0x11142e346598a3e 0x132a138c2710b3a 0x8bc668444599f6 0x257441b8a42845f) (w 0x19458e872b0e6a 0x10ac3e6851b0f52 0x167411884468b8f 0x13a42098d1b0b82)) (q (w 0x148c26e822f02aa 0x19fe02a87d8845f 0x168c1fa8873045d 0x17c33f852309ba) (w 0x1bac21587cd0f16 0x148c26e8bed1a1a 0xf14048422f8b8e 0xf1602b860c8123))))) (q (q (q (q (w 0x193c62845c780ba 0x22b2327c25304a2 0xb24169467f85b6 0x1aee59e84f685a7) (w 0x331a35ec5a119c5 0x1af2360c5ff0b42 0x99439746c38bfe 0x22643cf41a7834e)) (q (w 0x185e25b86168d8f 0x1b2626e852317d9 0x102236ac2db16f9 0x1f52370c0c9125a) (w 0x125c37346f78a36 0x1d5e31c80ee8e6f 0xb7c1cc89f514bd 0x1e2c3a788a3156e))) (q (q (w 0x2d823a7c7d50302 0x2cbc070874f0d7a 0x3863ea81810f16 0x1f6a3a7cbc50fa9) (w 0x16b439483090e26 0x22ec24a8309893e 0x17243ea87d10f8a 0xc2458f476b87ae)) (q (w 0x1f3c409876b0b6e 0x100c3e887c5045e 0x6041eb874f0b92 0x17fc07043098faa) (w 0x2400883090fb2 0x3860fd894e8023 0xf7c16f83b710ba 0x27c04c839500e6)))) (q (q (q (w 0x12421441fb825e 0x87403381fb009a 0x11845fa876f0ea6 0xf5c58f8bc50922) (w 0x1e2c00883f50fae 0x1f5437b84c10b42 0x13662a80ea8023 0x4626080110861)) (q (w 0x234a0fdc0db0c55 0x2f3a184c6ed114e 0xf1435f462b88f6 0x1d3e0e082f0878b) (w 0x1a6c164810b0ff6 0x1f323b5c5ad0e5a 0x1e363ea842b00aa 0xe161b1838506c1))) (q (q (w 0x297c66484bb1a3d 0x17fc2ed82ad05be 0x11843eb85bb1162 0x1e343ec85a10f16) (w 0x2bc2156c76f0892 0x21a455547918b82 0x39c05183b90d6e 0x2ada3c9c7d50f8a)) (q (w 0x1bae37583318662 0x42428d84030f25 0x171c55547938faa 0x1cac39a89ba8f33) (w 0xe8435f85c70b4a 0x1f3428d87d10f8a 0x1e6e19a87d50856 0x1e6c5e785c107fd)))))) (q (q (q (q (q (w 0x16843c984290146 0x1bac1fa878d0fb2 0x294c3d441fb83f6 0x1f6402780118022) (w 0x1bae3ea851b0f1a 0x1bac21480510021 0x16841fa81fb0023 0x1f543c687d90a36)) (q (w 0x42028c42b0f9a 0x1f6428d85a107ea 0xd4a008c7d50f1a 0x7ee1b787d5045e) (w 0x22bc06880a301cd 0x4243e283b90d6e 0x10a42d2872d0c76 0x100c028801103f6))) (q (q (w 0x1f6428d85a107ea 0x10ac3e687d50f1a 0x1d4c0518b788023 0x2dc00e806101a2) (w 0x12ec1dc86b71556 0x1174226801113ea 0xab40848b2f0fae 0x1f5428d842b0f9a)) (q (w 0x1e343ec84030f8a 0x70408540118892 0x146c3ee88f905e2 0x265a028c7d10f8a) (w 0x2b0417882f30596 0x9ac0fb892683f7 0x142117c5bb0bea 0xf2c5864051858e)))) (q (q (q (w 0x4402887c284d7 0x171c35f40518faa 0x11bc31542ad8172 0xc41cd83328c57) (w 0x6c606381b08063 0x26b4063801f11d1 0x1bae0b18a188737 0x32623c9c0c30ef1)) (q (w 0xb0430c479b8186 0x8c3f8479d8596 0x75412547a7901a 0xc723edc15d09ce) (w 0x4a18ec4e9134a 0x251218ec31d02be 0x263a3f9c5a91222 0x269c48947fb8412))) (q (q (w 0x2e82406c0650fff 0x364009483782ba 0x1fa43d940d381a6 0x23ea434c7b110bb) (w 0x334465489982ba 0x346c27240cd8c3e 0x146c28f87bc8c3f 0x207c3f4882c9177)) (q (w 0x11bc23d81c29197 0x23e61318c6c91a7 0x21dc396868512c1 0x152408b48fb8e42) (w 0x152600682de822f 0x954457803f03e9 0x18ec342851301d6 0x314412948ff8e5a))))) (q (q (q (q (w 0x17f4117491184a2 0x1b842074915890a 0x247613182508dc3 0x198414a81e31465) (w 0x13f427b8583123a 0x146c3e8856d0ad2 0x1c8437d872d0d0a 0x1c8c444821f0a7a)) (q (w 0x80421f4569963a 0x49a2b6c8c3087f 0x69413182670112 0xd8c030856d052a) (w 0x16cc29e85d10ad2 0x146c3e8836b043e 0x222439686450d36 0x1c4c39587350e46))) (q (q (w 0x18340628b1d0e52 0x182c31381ab0d16 0x22606480bd0f8a 0x2a845eb856d041d) (w 0x2ae42bb84fd00c2 0xdb41e6855106c6 0x1a6c28d87d10112 0x1cd439086fb0e5a)) (q (w 0x1eec39487130e56 0x2c7439188890d9a 0x32405e860d18aa 0x2263e281ab0cda) (w 0x16bc2bd89b50bf5 0x25141c4838c817b 0x1cd439188891462 0x1c7a064c5a50e56)))) (q (q (q (w 0x33520d2c46f08f6 0x11f468142678a1e 0xb8630082e0871b 0x2a2a237c0df11dd) (w 0x12140f643c38786 0x1506294854083db 0xc7a03dc00b00f5 0xa44066431f8a22)) (q (w 0x15a629488f8819b 0x201a1bdc33706f5 0x1842f64317862e 0x14fe28f853e8adb) (w 0x1efa031c17f00c5 0x315c33245ed8a3a 0xa24085460b8cc6 0x19b63008b588c4f))) (q (q (w 0x167c2fb83cf0a05 0x3e0078012879f 0x174236ac4a30da9 0x3ba3ddc5b3086a) (w 0x11642b348078b8e 0x1322b3c4570896 0x248a026c0ef00ae 0x48a0c9c2c90326)) (q (w 0x1f7a461c485056a 0xa4445448ef92ca 0x996132891c9153 0x2dda47cc60314c1) (w 0x8c40c491d87ba 0xf6c48e491f8fd2 0x248e2a0856e923b 0x2dc06588c30f9d)))))))) (q (q (q (q (q (q (q (w 0x210c0988075175a 0x33fc2e386609283 0x81c0d380cb04ee 0x1c744d18a650402) (w 0x1724084883f0ffa 0x1cb431d86850d36 0x1f940d3c51b0b56 0x13642fe8603108e)) (q (w 0x24744a08b77096a 0x209c4218131090a 0x1d643e7471d8fd2 0x1cb43f286851426) (w 0x185c42385ab034e 0x1c741bc85bd0a36 0x69e3f488271086 0x1c760d3842b1031))) (q (q (w 0x1c7441380231085 0x190a0d3c1a71032 0x1d84421871d80c2 0xe2c09041a7834e) (w 0x72c29d8a888243 0x17462e885cd04ca 0x1ff63df80230f61 0x1860308971127d)) (q (w 0x9522f0c54f0bc1 0x21ea33dc9d10cf6 0x1cb439086850df6 0x2e4c46d819890f7) (w 0x161a48ec25902b2 0x54442c458789e6 0x636140818c9283 0x102c1f583ed17e1)))) (q (q (q (w 0x29c435b4945881e 0x1dae002876a9293 0x22ca4a8c48b1585 0x1f5428d8b0f0022) (w 0x126e24d892e8023 0x24be13d82270ee9 0xdfe43e887706fd 0x1992436c49110d9)) (q (w 0xe4c276495d8356 0x15944a785fa92c3 0x25962908ab892c7 0x13fe21484ff0bf5) (w 0x7624b8c5bb0c0d 0x201c35f40318062 0xf2c26441d994ca 0x29ec13581d8930b))) (q (q (w 0x78427e41d994c6 0x28245e344fd83ba 0xe242e6498f8106 0x1aea1c4c45d098a) (w 0x23f41e88a8f07d6 0x1dbc4ab846513c6 0x38c39086fb0f8a 0x20c39186cd1112)) (q (w 0x14f432c44c58faa 0x1f143e881d88cb3 0x1bd4396863b0f92 0x1f2c00885a90e56) (w 0x463ea87cd1752 0x131c26483cb0acd 0x1cb4395863b0dea 0x1f543e287d10b52))))) (q (q (q (q (w 0x146c0288b108797 0x1f543e683cb0f92 0x1f321e5cba90f96 0x1f2c02887d516a2) (w 0x2a7c0fd40519752 0x1443e441fb91c2 0xe9453181fa80a3 0x2a8c2208b37150a)) (q (w 0xf2c3e287d108b2 0x1b3439686850d36 0x1cac37a87231112 0x1f343e180510b52) (w 0x81c42741fb8faa 0xf5c2b38537075a 0x29ec383851b1166 0x1bd438981fb009a))) (q (q (w 0x1cb439587290c76 0x1f443e180510b52 0x1f541e587cd0f8a 0x2e7c3e540118022) (w 0x1360088491096e 0x443ea881d0301 0x7ee313885a80a3 0x1f3c3ea8cdf0305)) (q (w 0xf2e65089448307 0x1cb4391863b0d9a 0x229c071860a8883 0x12c425486cd1112) (w 0x1c8c390827f0526 0x146c58e8a07141e 0x16c43ea87c50fa2 0x42263c2db08ca)))) (q (q (q (w 0x148c1e745678da2 0x17c403285910f52 0x60c2cf855d01de 0x1f24269862b099a) (w 0x1a143e580110fd2 0x1f542d4872d0c76 0x4d451d87c2899b 0x326c35b876f0f36)) (q (w 0x1cb431d851b0022 0x7ea269c7d50b52 0x16a4396869b058e 0x1f5c3e887c503f7) (w 0x15c2313c7d50302 0x1534315c5cf0382 0xfbc50d897f11c2 0x58c19a83370afa))) (q (q (w 0xe0c15e82d705a2 0x1345de8423083e 0x60c26c84910ace 0x133431387c30c02) (w 0x222428d87c50fa2 0x1c4c39088770e46 0x1f2c26985a90e52 0x6043eb87d90022)) (q (w 0x1954488404d8faa 0x15dc3a9836d0416 0x17042a6846b0d9e 0xcdc1f785f50bee) (w 0x227c20f82bd067e 0x1f143e88b9f0846 0x1c4c39088770022 0x1a1451a83c90e52)))))) (q (q (q (q (q (w 0x13363ea85a90e5a 0x6f43a9820316dd 0x6ec23586cf0aee 0x170c2e0854d0abe) (w 0x1e2c15e85f50bee 0x1c4c00887c50fa2 0x80e2cf83c90e52 0x15e45e681c10e19)) (q (w 0x89c4bf85cf0ade 0x80c12a825117ae 0x1c8c44487c50fa2 0x28d41e487290e26) (w 0x13bc2cf872d0d0a 0x135c26785a90306 0x1f5c008851b009a 0x1f643e587d50302))) (q (q (w 0x23ec02e8d208407 0x25941b18a9f0b0a 0xcdc29b8421177e 0x1c8443b872d0d0a) (w 0x1ca4389872b0e6a 0x18c29187a88a6f 0x24fc26e832509ca 0x30e423585390ea6)) (q (w 0x133429b82030866 0x133c0c184ef0b3e 0x1c4c02683c909ae 0x1ca432d88890e6a) (w 0x146c39687230e56 0x1f2c0c087d70b52 0x1f6400887d50f8a 0x60e61687d4809b)))) (q (q (q (w 0x2f22101c1fb0f85 0x2f3c005833501ce 0xc941c8833306ba 0x15342b7853909ca) (w 0x1b2429183cf10e6 0x1c4c395873509ba 0x10ac0c187a90e52 0x1cb434287d9096e)) (q (w 0x1343ea851b0b4e 0x4426b83c90022 0x133466f8bf4899b 0xf6c3c845378faa) (w 0x135c29b875308d6 0x168400884b7099a 0x1e42235c7d9009a 0xd5c20744cd86f2))) (q (q (w 0x18ec4ab84c501da 0x169c39186cd0e5a 0xd5c04444c58faa 0x1f4402b89450dc2) (w 0x10fc14a43578faa 0xd540d5868b0cca 0x10fe3e287d10682 0x169c43d81710111)) (q (w 0x10fc37040898faa 0xd5c07680890682 0x4242418bcf0742 0x1734132853d098a) (w 0x38c26c84490876 0x1f4421587c909a6 0x1b3431d87cf08d6 0x1ca438987231112))))) (q (q (q (q (w 0x169c3968685146a 0x168426687d519be 0x1f64008804d096e 0xd5e4ab86b68113) (w 0x148c0be443f8faa 0xf3c28585f71122 0x13742d0855d0692 0x146c5d7843e82fb)) (q (w 0x1f2426984d902fa 0x16a439686850856 0x1f640268011096e 0x226044846b0faa) (w 0x1f4404486010405 0x1f5400887d90f8a 0x12dc3c586c08113 0x1f642dd8011009a))) (q (q (w 0x42a101c0890fae 0x1f143e887dd050e 0x1dbc10187c30faa 0x15ac15e87d50a36) (w 0x4402680890fae 0x1440fb8ce70fb2 0x2243eb856b0bfa 0x1343ec80110f16)) (q (w 0x1f240848356809b 0x146c02681810f1a 0x23e2028c7d50fae 0x1f0c15e8093159e) (w 0x229c0088a4b17b6 0x16ac39487130e42 0x2263ea851b009a 0x33d428581eb19cd)))) (q (q (q (w 0x1e2c3e186e50c06 0x204c2d1854d090a 0x1cb431d8c9b0112 0x1dbc008851b0b56) (w 0x1f5c0c0804d00a2 0x1bac12a42038faa 0x204c2d182030592 0x1a1464d80890a9a)) (q (w 0x6042d5872d0c76 0x1dbc3ea851b009a 0x1463eb801100a2 0x15340c18a2f0f51) (w 0xbc3e540898b46 0x14402685a70112 0xbe3ea851b0faa 0x14402686f70cfd))) (q (q (w 0x19fa017c7d5005e 0x1f54017881319be 0x1f2a017c04d00a2 0x169c39088a70bf2) (w 0x1982028c04d0faa 0x22652d85c704ca 0x7ec2e8840701d9 0x1afc52d85c706c2)) (q (w 0x1f2406484c70952 0x1f4450780510f1a 0x16c401783350f8a 0x1cb431d86850aaa) (w 0x1cac39a87231112 0xb6c3ea804d0b4e 0x19fc3ea851b009a 0x14637b87d5009a))))))) (q (q (q (q (q (q (w 0xd72064c2db0099 0x13641e48363036e 0x1d4c24884a9026a 0x2f6c5fa897d0aaa) (w 0xcd43e8860304a2 0x440178349193a 0x1cac39a8721114e 0x1cb434280c914b6)) (q (w 0x6043c687c90b56 0x1443eb804d0dee 0x64c3e140118faa 0x16ac396869b0022) (w 0x1f143ea804d0dee 0xb6c2f540118fa2 0x1bec45384f70af6 0xbc19a85ad0e42))) (q (q (w 0x337c02688130f9e 0x3072008c7d50022 0xb44585402f877e 0x1464b38010809b) (w 0x2b2a064cbb516c5 0x25a0c0c4710902 0xaa400840978966 0x12cc25c8aca8307)) (q (w 0x21642c785fa836f 0xdd41248ae90a9a 0x2dc15e849100b6 0xadc4c7870b067a) (w 0x148c029884501da 0x56412c891d032e 0x1a143d28b9311b6 0x1bec43b872d0c76)))) (q (q (q (w 0x1b1202dc5ab0e42 0x27fc4f580d702ea 0x94c11082450492 0x1cb4342805b02c6) (w 0x56412c80230b56 0x1143e386c480b7 0x1434237891d033e 0x5645c988db00b6)) (q (w 0x16e12c80230f4a 0x80e3df85ed14a5 0xc32154c60d0a7d 0x17d210dc2a50436) (w 0xc821abc59f0b82 0x239c43a4375893a 0x17ac1d6860a877f 0x231c45943cf90c2))) (q (q (w 0x11ae25e8a66887f 0x83a237c2d71919 0x8a432044c58cd6 0x20bc3f48820898f) (w 0x133625d84cc89a7 0x14de06d80d50025 0x1b0229fc1511045 0x159e2dd800d096e)) (q (w 0x218a2c7c27d1695 0x32ca2e8c7591252 0x88c450825303c6 0x1cb431d8a5483c7) (w 0x5ec60845ed8b52 0x17e6065861c82f7 0x182e41887e91045 0x18763bc87e90eed))))) (q (q (q (q (w 0xaac083c1070235 0x134c02d82028237 0x247c413405b905e 0x189e4e488248407) (w 0x4aa112c2770449 0x2c4a13bc2390176 0x12cc1ab46418afe 0x1aee14486668cff)) (q (w 0x48a320c6410471 0x82420846c592d2 0x2832364c0650823 0x35c12546d1850a) (w 0x124c5d546e1845a 0x1b96145880c8927 0x24ba375ca691665 0xc5b646f7857e))) (q (q (w 0x1c1e17e89b08007 0x1c1a385c33f0845 0xb1c3ba470787ae 0x94426382548e1b) (w 0x157418d44c7800a 0x15741d985048637 0x276c5cd89d88a0b 0x132421a87308ea7)) (q (w 0x153460785028edf 0x1194062894c8f17 0x3e00a800e8f1b 0x562418c8308e6) (w 0x622007c019001d 0x12f44934019828a 0x2bfc1d547918aba 0x1e6e00286930c66)))) (q (q (q (w 0x944263853d1531 0x1ea62aa897e8f4b 0x10f23e1c2bd14d9 0x1b344a2443d8506) (w 0x11d4243800e8f8b 0x24e23e3c16108eb 0x128c16d87c99136 0x9b613680ee8f97)) (q (w 0x18423e6c2c71449 0x4e418b83f1024a 0x198420d83230292 0x5944508877000a) (w 0x496111887d04a6 0x22a209cc2d11141 0x173a0a4c0c312da 0x49218bc28f18b2))) (q (q (w 0x2cf2092c223046e 0xc8e2b88579070e 0x42133c2671159 0x9d413b43f1854e) (w 0x5bc5b98c8084ef 0x1b562a786d48c23 0x1f3e2c08b231289 0x1ef23e8c2751761)) (q (w 0xab432147d58b52 0x132c1d2849701d6 0x1ee43d6846115c6 0x2932156cc950f7a) (w 0x171c45b86bf0892 0x2d3c07780b90022 0xab43df826b01d6 0x1cac31d86f5192a)))))) (q (q (q (q (q (w 0x1ee43d687d50e5a 0x1af40e142ad8f82 0x1e2445b8bbb091a 0xe9659788690bfe) (w 0x123423c8b2b0385 0x4443485a10bfe 0x16a43968685074a 0xe9646687bd165e)) (q (w 0x9ac457844d0dcd 0x1cb431d88b30772 0x11e62d4872b0dea 0x4206dc0db0661) (w 0xcc613a82a7077e 0x4bc03a82a70245 0x112405b89770022 0x22cc35b80ef0176))) (q (q (w 0x18ec3dc87ad08f2 0x16a439586f50e5a 0x146c1c187bd0f7e 0xab43b683a50f7a) (w 0x13d4010448d8f82 0xb4416b897f0ade 0x29452d891104a6 0x1afc23c86550cd2)) (q (w 0xee4226845d06da 0xf5c28d81d91166 0x1eb40e183a101d6 0x1cb431d86850f72) (w 0x1c4c39586f50e6a 0xe943df85a90e52 0x27a265c7bd0eda 0x291c15e84ef194e)))) (q (q (q (w 0x3f40528a5b1222 0xdb422384790caa 0xf7c224845d025e 0x22cc1dc897704d6) (w 0x1e243dc87ad0a36 0x1cac37a86850982 0x3ac2e0843306f2 0x1cb431d80ef00a6)) (q (w 0x1ef41d287bf0b52 0x12ec1fd876d0b42 0x1f04156848d0996 0x1eb468c8172814b) (w 0xb5c1c481738f72 0x108c5c682510afa 0x227c689841f0926 0x22243968685093a))) (q (q (w 0x1bd439088770e46 0xe943df85a90e56 0x2a7c25243898f7a 0x2941c487b2874b) (w 0x2963e082ad0eda 0x1a1c16b816f04a9 0x5f412e87b70466 0x1d4413281cb13b6)) (q (w 0x28d45fa843b0b9a 0x1c8c28d86851112 0x16a414d85a10e5a 0x1fa43df82e10f66) (w 0x1ec42248485002a 0x1e243dc82fb09b2 0x4243e0860105ce 0x1ef405287b50266))))) (q (q (q (q (w 0x108c385817282fb 0x21dc5de82d71406 0xe0c2d48721173e 0x12e425b81c30f66) (w 0x1f040be84910966 0x5ce3de80a50f6a 0x5f605284cf0f69 0xc3418782a704b9)) (q (w 0xcfc5eb81b8854f 0x95415b81bd044e 0xaf416f82510a26 0x111c07e8a47054e) (w 0xf6c0e185c107ee 0x21dc389875107ba 0x1c843948bf50d0a 0x16a43d9851b0e5a))) (q (q (w 0x1e243dc847f0856 0x1ed409987c10c02 0x5f41e487bd014a 0x8845a442a782e6) (w 0x13342fa82bd04a2 0xf6c0e183fb0b82 0x2fd4342875107ba 0x180428d85ab0e5a)) (q (w 0x1fa43d985a102fa 0x1f043de80a50f6a 0x5ce0b982a70f62 0x9d441b87270619) (w 0x33bc1cb80111216 0x1ec4247851b0296 0x11242c885af0b82 0x17dc2fa87bf0856)))) (q (q (q (w 0x12dc2d0856b09b2 0x1ed430087bd0f12 0x5cc3b687c1014a 0x2f0c26d81d28297) (w 0x146c18d87b70a4a 0x136423d88d30826 0x1fa43fe85c90f62 0x5f639086fb0f7a)) (q (w 0x280c1c188af0dd5 0x124425984b90386 0x1ed43e087b90f5a 0x15340be41d3814a) (w 0x18ec43b81d30bee 0x18042d4872d0e42 0x1ed40a587b30f82 0x1eca0a5c7bd014a))) (q (q (w 0x1ef424884b71876 0x5f605287b50f82 0x1c4c1ac8c370111 0x1ca4289843b0d0a) (w 0x2c7440086430e5a 0x11f43d9851b0f7e 0x5f426c842b0892 0x1ed430087b90f5a)) (q (w 0xb7c0de82bd014a 0x1ef43e0814b0f12 0x5f62248a6c8113 0x1ecc25b84d919de) (w 0xaf404487b10fd2 0x2943da86010296 0x1ef2044c1730f82 0x1ef428d8cef0d6e))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc3db414b82e6 0x18043c489670abe 0x9743e080a50f6a 0x15dc0fe830d061e) (w 0x1f0430085f70a9a 0x146c04484cf0792 0x1ecc58e87290e26 0x2943da87bd0856)) (q (w 0x32220b9c14b0f62 0x95415b8a5b0772 0x1c4c0b982bd115e 0x1ca4342863b10ee) (w 0x146c58e872d0e42 0x1ef43d6842b0f66 0x2241e480a50f6a 0x1d42044c14b0f62))) (q (q (w 0x1ef404481350e3a 0x2572044c0a50f6a 0x1eca052c16f02e2 0x2220a5c08902a2) (w 0x11c557417380aa 0xbc03989af0132 0x1a1445386c683a7 0x976164872d0e42)) (q (w 0x42153c0dd0021 0x374362422d845a 0x155c549857681bb 0x2134011881a855b) (w 0x2c4c0df8c1e856f 0x6fe140838105e6 0xa0609083d306c9 0xe06369873d12b1)))) (q (q (q (w 0x42158c2b10021 0x914008415382a6 0x9261248010848b 0x42123c2470021) (w 0xa9400842998532 0x92e1258010854b 0x392126c24d0021 0x36400840e58466)) (q (w 0x35e06b801081b3 0x4211fc23f0021 0x90400840df81be 0x96612c80108483) (w 0x420abc1570021 0xa7c008422b8456 0x5660ac8010853f 0x420aec15d0021))) (q (q (w 0x90c008415f82be 0xad615a80108487 0x421c4c8eb0021 0x8cc118439792d2) (w 0xace15980108463 0x421efca1d0021 0x2b0c00843f79446 0x10ce45b80108827)) (q (w 0x4223ccaa50021 0x2a74008448d9562 0x124e4848010891f 0x42252c78f0021) (w 0x277400843af875e 0x132e55e80108973 0x42289cbbb0021 0x2fcc0084525958e))))) (q (q (q (q (w 0xc0e18180108cab 0x255a362c8050021 0x214c00846c78466 0x1b9e67480108da7) (w 0x4209dc13b0021 0xd34008471d96ce 0x51e1198146869b 0xca393ca6f0021)) (q (w 0x100400840338466 0x100647180108467 0x4218ec31d0021 0x1f6c008478f906e) (w 0x34e06980108fab 0x423ebc9bf0021 0x230c00847d99132 0x1fde57480108fb7))) (q (q (w 0x42402c9510021 0x86c008405b80b6 0x1b8637080108437 0x423a9c7530021) (w 0x374008406d80da 0x31422085a88023 0x11060658bac81bb 0x1c8c06789050479)) (q (w 0xd8a406c72d0c42 0x3a409c18713f6 0x16aa23bc4770912 0x2a4c624425d84ba) (w 0x17a42b88c3904c6 0x1c4c391888902f6 0x229c57b88ad0e52 0x16c42d386cf0e42)))) (q (q (q (w 0x17ec4b885f682f7 0x1fa441346cf8b3e 0x30c4624837903e 0x170c115859c909f) (w 0x8ac14f824a8b3b 0x20e446b885690a7 0x1aea257c49d095e 0xb1c21e427b84f6)) (q (w 0x23c44448640887b 0x2c1c1c688d68c83 0x51c0a881831046 0x17c235dc8151032) (w 0x21862d085c10976 0x215a448c51b0fd5 0x6b408d48998762 0x134626884288237))) (q (q (w 0xa7647886cd0539 0x79e0f381e91771 0x2f420f4c22b13cd 0xa4462f489b889e) (w 0x22b624e882c913f 0x1ffa2f9c2df0be5 0x275420e47ff850a 0x15441a188770df6)) (q (w 0x2cd40a643438932 0x126667086f8883b 0x52a3fec7e90ff9 0x1ee40fd414b8856) (w 0x1ecc3fe88b78f5a 0x52e0a587ab0856 0x230e0a580550f69 0x22201ec03d0c29)))))) (q (q (q (q (q (w 0x229c3fe87ab110e 0x52c3da85a90e42 0x1ed42d4872105fa 0x122457c42fd8296) (w 0x52c0b987b48913 0x5cc0fd87aa82e7 0x42a0b9c7b90f5a 0x81c2a685fb057a)) (q (w 0x1cc41c785790ade 0x2dc20b83250316 0x10d439a87130d6e 0x2d44248872b0e52) (w 0x146c58f83d7163a 0x2cbc2d085bb0f56 0xfd420187ad0f72 0x122c084814b0f6a))) (q (q (w 0xbf43d981730f7e 0x42c46187c08217 0x2ab41ea84168217 0x17402b80eb016e) (w 0x113c31d87351552 0x1cb4395844908be 0x146c58e8b51163e 0x1ecc1fa87ad0f72)) (q (w 0x42c3b6817305fa 0x2df2085c14b0f6a 0x42c3de414b87ae 0x5ce04187bc8217) (w 0xefa0c5c74511ea 0x180c25c85df04ea 0xbf608587b10f7a 0x81c2b881cb05d9)))) (q (q (q (w 0xf562a181c285db 0x17f42d084b7045d 0x12e6085878910d2 0x1ef43d9c8b70f55) (w 0x2384657865e8ffb 0x12e43fe87be8cbf 0x12e43d987be8ffb 0x1ece3de85e50112)) (q (w 0x16bc2d882fd0f7d 0x304429e865e90d3 0x1ecc52787c0910f 0x1c84453872d0d0a) (w 0x48a461c7bd163a 0x1ed206cc07101b2 0x18ec37a88c303b2 0x1ee458e872d0e56))) (q (q (w 0x42c3d887bd0f5a 0xfec07e890283b3 0x231e5a887bc9187 0x42c3d887bf08b2) (w 0x14e41c1803691a7 0xf5c3898d1717b2 0x125424f88bb0e52 0x7643d680890b52)) (q (w 0xde2e4810b0f7a 0xd1c214803915e9 0x168c2778419066a 0x238e25181d891b7) (w 0x14e446880330565 0xf5c39487130ade 0x157c11788bb163a 0x153401b88e30f82))))) (q (q (q (q (w 0x13740ec84910f12 0x234c26087bd0b46 0x1b3c0f884e28067 0x76424887c10112) (w 0xcc25184dd0a06 0xce2d181d90982 0x260c01bc7b30f81 0x1cb434281630f6a)) (q (w 0x15ba0f8c7bd163a 0xcc0f844e3879a 0x7c62d184dd0a06 0x1ef2367c2db1671) (w 0x110608587b10882 0x229c25c8a4b0f81 0x12e63de85a90e42 0x178c2de856107a9))) (q (q (w 0x60c30182fd0e4e 0x1e2409d84b90f56 0x153401987b509ba 0x1ef209dc44103e2) (w 0x1efc0f8854d0d9e 0xcc3da80370276 0xde08584308067 0xbc209dc7c10f66)) (q (w 0x12843ee8a7b1882 0x1bd4396869b092e 0x142a0f8c5ad0e56 0x9542a68163084e) (w 0x168c26e82db17b6 0x1c84453872d0d0a 0x4ec019850d0b5a 0x57c24642f18f7a)))) (q (q (q (w 0x1eb43dc819282bf 0x1cb434d87ab0f7a 0x1ef4019850d0b5a 0x101c1b042fd8276) (w 0x4bc06c88db01da 0x1afc3a886a70b8e 0x87c3f987250cba 0x1ee4343853d0382)) (q (w 0x1cb431d87ad0f12 0x38c173872b0e6a 0x315c39188890d9a 0x16b439088a70b62) (w 0x8a43de810b0f62 0x12441f88109044e 0x89c44382fd05e2 0x315c0ec8b39075a))) (q (q (w 0x38c39088a70b62 0x1c8c444813b0d9a 0x1ef4019850d0b5a 0x1ee43d6810b0f62) (w 0xbc4580876c85e3 0x16b439186cd0b0a 0x1ec43de80330a1a 0x1a1412882230216)) (q (w 0xcc28685ad0e5a 0x180c67542f18f7a 0x125405b87b50496 0x76408587b11676) (w 0x180c21843d58306 0x60c12584e10bc6 0x10346508bf0880f 0xeb41ea8407016e))))))) (q (q (q (q (q (q (w 0x15fc2c282290bd6 0x18ec0ec87b90442 0x229c39186cd0e5a 0xcc28685ad0e42) (w 0x1ef409d810b0f62 0x94417887bf05fa 0x14342d6872d0d0a 0x1a1445087bd0066)) (q (w 0xcc28685ad0e5a 0xce09d82db0f7a 0x4ee3d5860313ed 0xf241ec87511346) (w 0x153c0e581c5117e 0x1ca4389872d0d36 0xfb454a41c58106 0x10241b2835d003a))) (q (q (w 0x2e5c19383d3081e 0x71433086670a82 0x1eb43dc897f0f7e 0x1c8c36685110922) (w 0x1ec4041872b0e6a 0xb9409d41c58216 0xf4c1ec88e10ea2 0x5ec2b787bf0792)) (q (w 0x12443d687b9038a 0x1c4c3da854f0a22 0x128c25480830e52 0xcc3db87bd03b2) (w 0x2b1209dc1d90962 0xb543db854f0316 0x62e5eb82f882f7 0x229c37d854f055a)))) (q (q (q (w 0x71639487130e42 0x316c2f588690f55 0x1ca438288a70e26 0x1ef404182670e42) (w 0x153c28887ad07a6 0x128c3da81a10f6e 0x4ec16e84b10952 0x99e0ec803302f6)) (q (w 0x4ec13381c502e5 0xcc3db851102f6 0x5ce3a787dc8277 0x5ee25484b106d9) (w 0x11643de8b170105 0x1ec401987b70f7e 0x30a414b42678216 0xaf4177817303e2))) (q (q (w 0x2f64346854d0bf6 0x112c22b845b0a12 0x1a6c3428713118e 0xf5c58e872d0e52) (w 0x17242dd8acd0f7a 0x12443d687b904ce 0x1f042d0803303b2 0x1ec409d80890f56)) (q (w 0xce0ec84a10216 0xcc3da80890ff9 0x1ec442e813b0f82 0x2d341c040338216) (w 0x5ce38c80f08277 0x1db4145851b1215 0x112408587b10f7a 0xb6c1e741d98066))))) (q (q (q (q (w 0x278c20783eb064e 0xa4c13f86cd114e 0x16a421d87230e42 0x7643d580890b62) (w 0xcc22487ad0f72 0x42c3d887bd0eda 0x76608587b119de 0x42c3d887b901b9)) (q (w 0x120423881c30742 0x11243de81d90f7e 0x1efa06ec76d0066 0xcc3de8485116e) (w 0xc9c59a41d981ba 0x103c013814d07d6 0x1b3406585f90816 0x5b434341f18e46))) (q (q (w 0xa520b6c26504aa 0x5b40d5868b1852 0x1ee40f882d30796 0x10ec0e581090f5a) (w 0xcc22487f30b62 0x1b34396863b0d0a 0x1ec404485a90e46 0x7643d587bd0216)) (q (w 0x11cc3df81c30742 0xcc06e84850906 0x9ec0bd4033806e 0x2261eb83e8806f) (w 0x11c44a283a1001d 0x237206ec4490902 0x1eba085c5ab11ca 0x9d43c982030a1e)))) (q (q (q (w 0x241c597843302c2 0x5b63cb842d08fa 0x30c3c980230f05 0xb8451689068357) (w 0x2eb43d182db10ae 0x4cc0d581c39106 0x2cb441641cb8856 0x1b743908b1d03b3)) (q (w 0xaf4450868310fa 0x3428088ed034e 0x137c24883c10776 0x48c43783db09b2) (w 0xabc5f285890b22 0x6ac0648b5f16c6 0x10ac0e581c3016e 0x232c064c60308fa))) (q (q (w 0x72e44288568387 0x70c40f87a30d7a 0x208a0e1c0c90c06 0x70c15781d11a16) (w 0x2edc5d641d18192 0x32606481c303a2 0x32c35b851b0385 0x72a064c1c30192)) (q (w 0x32fc288884302c2 0x32428d842b103e 0x51c4214161801a 0x146c0b0882d0a22) (w 0x23cc13a84ae82c3 0x232c0f681ab10d6 0xb7c52f41ab8f46 0x208a0e1c603096e)))))) (q (q (q (q (q (w 0x2e3c04b81d18eb2 0x169c6318830812f 0x584011842b02da 0x215c2a18b8082db) (w 0x7b60b6882d02a2 0xf242a68c770add 0x99e64b84d90bee 0xbd41338b4710ad)) (q (w 0x6ac421833d0602 0x88c3c18843067a 0x5b4416814702c2 0x177c2ed853916c6) (w 0x3240f6800f0b7a 0x5b6215860308fa 0x5b42b381cb103d 0x3c238871a8357))) (q (q (w 0x21d413a80c90c06 0x5842d5872d0c42 0x9d430182690356 0x16ac396862110ea) (w 0x7420e5c1ab02c2 0xe3404b81170386 0x16ac39686850396 0x58406486030356)) (q (w 0x1f4c04bc16d001a 0x29f42d5881e8193 0x205435d833d0a7e 0x180c0b680970192) (w 0x143438e409782c2 0xca064c5210066 0x4d413641179506 0x32455a81170da6)))) (q (q (q (w 0x32604b8183103e 0xd3208bc543001d 0x324301809708fa 0x5b6616882c82c3) (w 0xcc0b680230229 0x25c0c1890702c2 0x326064842b0192 0x215c63482db14d9)) (q (w 0x5865fa874c822b 0x180c36984d50699 0x5a44e5416d812e 0xedc1d9850b034e) (w 0x3c25a820b09b2 0x33d42a1858903d6 0x24c1c485130546 0x1e8c0c18603090a))) (q (q (w 0x5b4019809700ca 0xedc1d98a268357 0x82c0f584d9139a 0x150c0078727096a) (w 0x33d42c485bd0a8a 0x60c30183af0bc6 0x25c3d1816d0066 0x72e22481148387)) (q (w 0x72a0e8c54d078d 0x6ac0e18cbf0d7a 0x3243b387a30c06 0x75c0af80808357) (w 0x1f6c2428093073a 0x180c0d580b718d2 0x2fc2040c0970192 0x114c43e8a5b02ce))))) (q (q (q (q (w 0x18c416d887f0742 0x150c007811500c2 0x178c07888570b7a 0x1e0c6348433075e) (w 0x180c040813309aa 0x19442480c90306 0x25c3b3816d0066 0xac04781ba80c3)) (q (w 0xc43ec402b86de 0x16fc523802b02ba 0xae0c185dd0b22 0xc61bc80ad0201) (w 0x9cc01889890495 0xc340fe8a470456 0x31a401585d50f86 0xf6c26c8449090a))) (q (q (w 0x100c0c18603096a 0xcc03287a30192 0x5b445d8061026a 0x16f408b402b812e) (w 0xac65f83af0bc6 0xae04b81830c06 0xac0b68a530065 0xac0b680330a42)) (q (w 0xc603280ae8057 0xae01587d30191 0x21f44538c871279 0x16cc00b406185b2) (w 0xd7400e803c802f 0xec488403d86ca 0x191c32689a112e6 0x3294283403b92be)))) (q (q (q (w 0x188401d40818a06 0x16a439686850c76 0x1b3444488668077 0xee111803a811f) (w 0xcbc32a859b0fad 0x25e2c2898a8127 0x20aa056c1590065 0xa7439140af87b2)) (q (w 0x4060cf80328193 0x91a08ac3f10499 0x8ac13941598b32 0x1a4c2bf861a82bf) (w 0x91a0b6c2ef0eea 0x674019419f8b2a 0x6ae06282ba833b 0x210a09fc13f05e5))) (q (q (w 0x41a0e1c5110a36 0x6b415880730156 0x1de4011861c8157 0x12ec25e800e820f) (w 0x75e3f487a68397 0x6da0f5c7e9056d 0x80c41b41b7896e 0x99e2d084cc83db)) (q (w 0x1b02134c59f0f21 0xed4282426d8b76 0x9ee295855a84e7 0x1ea213fc00d0639) (w 0xa1432042938aae 0x2062cf8080852b 0xca14bc59f09fd 0x8640194217842e)))))))) (q (q (q (q (q (q (w 0x54e0a980328433 0xca108c2110065 0x148c019421d843a 0x96612c8032853b) (w 0xca109c2130065 0x1a4019418f831e 0x19e033803280d3 0xca0abc1570065)) (q (w 0x5d401941918322 0x5de0bb803282eb 0xca0bcc1790065 0x56c019415582aa) (w 0x6660cc803282b7 0xca0cbc1970065 0x5fc12f40338336 0x1ae0bf806a8337))) (q (q (w 0x29320bfc529079d 0x2b4274425f889a 0xcf44cf8bde855b 0x7c11d403f807e) (w 0x4ea157c0c701da 0xf5c598413b8516 0xac6173883911a2 0x1e0c1fc81331125)) (q (w 0xade05b80c3082e 0x13942a188f708f6 0xcb426e84e9015a 0x146c1b9851f0a1a) (w 0xb4e1118cf88577 0x13a405681450576 0xcb428684dd0a3e 0xb563e688548577)))) (q (q (q (w 0x150c05682bb1122 0x137427284e90a3e 0x70c28d832d0a1a 0x215c2a685f28577) (w 0xb663d1831f1786 0xb64381862117fd 0x136c2c8858b105a 0x210c300889885c3)) (q (w 0x1d9c63c89de85cb 0x55417282e085e3 0xdbc30f84ed0b2e 0x20b442182bb06e6) (w 0xe7423d832d0856 0x1e0c63c889e85f3 0x2154170807d00ee 0x16442cb85db016e))) (q (q (w 0x11ec196842b0576 0xf644b7407d873a 0x12fa170c76718f2 0x4d426c830f05be) (w 0x6440c7815505c2 0xdcc1b7807d09d6 0x210c19e87a30576 0x11ec196842b105a)) (q (w 0x1f617c839d072a 0x10ac41683b11085 0x1f603e860110ae 0x1d9c63c83d913e1) (w 0x76203bc0b700ee 0xbc409a84d90922 0xb6438087350dba 0x136c2cb807705ca))))) (q (q (q (q (w 0x5142758a370b16 0xaec1ce839500fa 0x10ac4168843067a 0x19c203bc47b065a) (w 0x2dc06a87830522 0x4c42a83f9082e 0xe7c03480670a86 0x4d410e83dd0142)) (q (w 0x12aa03ec47b065a 0x215c248854d05be 0x1e8c4e9842313ae 0x210c0c7c877067a) (w 0x2bc418f88568323 0x135c267858b09b6 0x5541cf84eb146e 0x1abc37d81910a8e))) (q (q (w 0x210c19e836f05e2 0x22c03388d48323 0x35c108807f0026 0x1b43eb805107e2) (w 0x13ac2cc83df07ee 0xe7c03b80ad04b2 0x1b63d1832d08f6 0x1b463a83950321)) (q (w 0x10ac41682bb06e6 0x1aba036c47b065a 0x210c19e82f1031e 0xfe406b841680ef) (w 0x28403480670026 0x1dc09a821d00fa 0xe4c2a188f70a8e 0x10ac41682bb00da)))) (q (q (q (w 0x20b428c847b065a 0x210a036c8430856 0x1de215882d0a32 0x28aa03eccab0479) (w 0x1d43b382f116f6 0xa1403e80c30f06 0x1f619e8145015a 0x21dc4eb801b12a9)) (q (w 0x3ac31986311112 0x2dc19e899105e6 0x1d9c03a87830516 0x13ac2cb80b71922) (w 0x210c19e82bb00fa 0x10ac03b87eb105a 0x2154036847b065a 0x31d463c896e80fb))) (q (q (w 0x2d5c44c407f8792 0xcf403f839f00fa 0xcb4215882d1086 0x1f61b982bb08f6) (w 0x1fac39e86530e65 0x63e15f87ea80ff 0x1a8c2b786b30041 0x23843328b3d079a)) (q (w 0xbbc1038201031e 0xa2c4048849138e 0x63e42a87eb0f06 0xe120c8c55109c5) (w 0x19a42e380f10182 0x1c4c5e081910d7e 0x1a5c43b89250c6a 0x21240c786910d2a)))))) (q (q (q (q (w 0x11543c1833d1012 0x1e0c145807f0ba6 0x5b203fc8550fd6 0x166c1258275058e) (w 0x2c4c05682a7082e 0x21dc501418f8b66 0x10ac416818f0e66 0x3c41d18384831f)) (q (w 0x64435f86690b8e 0x21dc49287131782 0x1ccc39c873b0c76 0x8216cc33d0e7a) (w 0x185435f86a5079a 0x8602e80570b8e 0x301c13a82a70245 0xf345f382e18ba6))) (q (q (w 0xbc4098802106c6 0x202442484030982 0x4c417042e58212 0x2bc0c8876717ce) (w 0x202442484030982 0x2f0417240af8212 0x1c3c3888877124a 0x1fc0c782d9015e)) (q (w 0xcf440488490806 0x21543f5842b105a 0x1f429c854311ee 0x1dc42182bb0706) (w 0x1b6036847b065a 0x187c156854305a9 0xdcc26e836f053a 0x215203bc32d00da)))) (q (q (w 0x1f603281470ffe 0x215415386e50f05 0x51413a8d05049a 0x1f40cd81891352) (w 0xb9c03b80650412 0x1374215882d0576 0x291c524407780da 0x1f6110822b04a2)) (q (w 0x180403fc8a510ad 0x5140c481fd0622 0x21543d1807d048a 0x18c4453887d0056) (w 0x3ec13501de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3456759802444816811089311021653436111802908676),(2,67),(3,1805979735667294212),(6,163),(7,14631420108),(8,544757999005658408721193205812),(9,9798992004),(10,123709890871453),(11,1711436583985127484),(12,743151116342337544),(13,188024743452742),(16,54500498020118269967816770657800306697),(17,139102516093015),(20,567635518703615654761033194116099912826885),(21,16980385985),(23,15436669071),(24,6912720937),(25,8560081975006121230376),(26,1044959372592316565),(27,2576175536713622932381563565350958),(29,4464571479732504559620),(30,1012734087889932557149410598930),(31,5679290112050171881966532022296594),(37,13825794191),(38,421967749342159461133745451529290666647556),(40,869298643609600052),(42,8523817057),(45,9298122889581065871412),(47,14966268001),(48,1860056473280094255),(49,13578280981662708080657),(51,79723788034088),(52,79723788017704),(53,75325540171817),(54,1035951623649206392),(55,5517478972235631742642921981149188),(59,1013427027905019969),(60,51681207664666),(61,8301958159064376705157),(62,306286201667791539461430658707358140932104),(63,1720514704021848151),(64,77077581330138584218648710),(65,25233924199),(68,37480611536681379645898780),(71,15385147566806989971524),(72,16040190086),(73,8117526771865123594292),(74,126035128804232467466305562),(75,50583239548948),(82,262474421304599456974683562005),(84,15827675737901775355923),(85,52291945363584463420923956),(86,11073388584),(89,202317321011297),(94,7261734061884462672133291944763462),(95,572010483352567861),(100,13909259409475991150612),(102,68725181423645),(104,207993875794555023565875363844),(105,86321663098932),(107,117107988783156),(108,66497856775238581174181940),(109,990910129816969349),(110,841875699574179399193472434182),(111,117107988668468),(112,5172635966768994041551097521520782),(113,1711554783766814797),(114,954845044417790005),(116,18791702536),(127,69827377963111),(128,8560118009300698333224),(129,8120705077),(130,2302073),(131,1139528363938881564),(133,544992733073539092),(135,11806335077677747380245),(136,8120606749),(138,7121271964953813876788),(139,139104127500494),(141,58337054090517623159799948),(142,66498483964537087903039633),(144,1711436586065436741),(146,1022631564349997881333666717737),(149,6247145584145743035067464222392326),(155,1315079681447624741),(156,20804231221),(157,4612100396326712483860),(158,153937332576297),(159,35738154827817),(160,8523358249),(161,15532635927911988576300),(163,139103723774005),(164,562979093835128840),(165,572017632325910590),(166,1315075283132653572),(167,1315079681179164676),(168,1040471),(169,95118829191208),(170,11611185192),(171,90718635196456),(172,1022420481855356980),(173,11074052136),(174,11611185204),(175,9224227824150619832372),(176,702640714828021788),(181,124830151204862004552196161),(182,563009331411796028),(185,24763334664),(186,96218475716648),(187,127005338427432),(188,127004801294376),(189,15053115179580162408514),(190,121501739630612),(191,519972560685230348484112524615078029770796),(192,9335065932723589333078),(193,139101174472756),(196,468400752277356552),(197,911232072313289886909969596463),(198,88557727289282728248647726),(200,1657384043480408143),(201,11806488230854356648001),(202,11806461201007570853950),(203,6789194543930004275240),(204,8560118009300832780328),(205,12886417449),(206,8560118003803140194344),(207,1130506872912248884),(210,1013431426489106552),(211,1139537164662710374),(213,4612231011162609123357),(215,1135034664614502596),(216,1769950940997263366),(218,1612355194233610310),(219,1148541615004549206),(220,262474118076930293647676858374),(221,102266259734690),(223,940931155286215545140632002605),(225,1884265),(226,13909417045911195484207),(227,4464571480832016187412),(229,140202699579596),(230,126034501461787381667758092),(232,8191291231262276173935),(233,69520577224711166858862737),(235,68177841807427),(236,1540348728358789214),(239,13209264929842041069615),(241,6287809451552621418574275821060100),(243,544996584786927663),(244,5172586445540940328912192267370548),(245,68177841971287),(246,1139537163924963430),(248,7646730891673438399392452366925864),(250,93694850352376715713495044),(253,563016480988872769),(257,1139537163924217958),(264,106114751782952),(265,97318524297256),(267,106114751766568),(268,97318390079528),(269,77378373754327766762922036),(270,106114751537192),(271,1711436585126027349),(274,1387155418836852789),(277,12550823988),(278,12013690932),(279,77380661434359819607441570),(280,12013756469),(281,1067465274826399796),(282,1072087508490764745174706987016),(283,11363757328498919055401),(287,103916265185332),(288,101715899752500),(289,103914923008052),(290,846777896962129972),(291,846777896961998900),(292,828760198978109492),(293,846774597487591476),(294,846777896022474804),(300,106115287646248),(301,180325276221481),(302,572023680512360513),(303,193522435891291),(306,20804247611),(307,1153061707776221399),(308,9445881522747994726607),(309,23623114831),(310,9408979010357816729762),(311,66527433310261),(312,76776087812551869449257115),(313,77380661402826375006118054),(315,762628188379979976567020650502),(317,38085258954455229361668140),(319,8560307180824805031988),(320,114860054490519155673505800),(329,38388006958742391747002426),(330,15385147566805177770004),(331,5172633488774476053746941877870742),(332,106115557187636),(333,869298643609600157),(334,15638257704),(335,103916399468596),(336,262463237744544753136515039236),(337,9445872497402972487837),(338,106115557072948),(339,117108525670452),(340,500916747752212774528206917398853387862020),(342,1044959371517657128),(343,1387262620415180805),(344,7464553199511656430986061039542313),(345,1139514621251829812),(346,139100905775156),(347,37389000051369801953226069421333061653),(348,75566055071188231870718099),(349,123709353992297),(353,1441187619047645213),(358,29058670645),(361,3557064724),(362,138546518695989),(367,1148524020670759074),(369,12886466733),(373,14943123743886230568966),(374,111232981816206196163985453),(376,1477259850668638278),(379,116561924366485),(381,77379554490085665703985309),(385,1112492474402897972),(388,1589840495638200385),(393,391859901523525685),(394,193522435891277),(395,114859316620756203868667949),(396,6308945927),(397,9445881510652964102334),(400,53332622835753),(401,61146678563865985976694842920517632044),(405,1459212463857246212),(408,869298642468413525),(409,116561924366468),(417,15237479035876695269455),(418,57181517570055),(419,12027736550504854511622),(424,117661570228358),(425,126457663250566),(427,9445881510652762874046),(436,1387155418836803613),(438,15053020595190753755202),(440,7637744768020833730696),(442,53332153073705),(443,114860570999345522154332230),(445,6510272591),(446,6912622599),(447,227054990180414),(459,851275997957562420),(461,153939748495365),(466,13578199811314688712751),(467,1657384043480211504),(469,792366253861023416916715479046),(476,8121024519),(479,66526158225461),(481,9408807865323961368719),(482,262470492037476332790507184132),(488,1711436584051908637),(495,1022420481855488052),(497,15034097808),(498,1071984270166769830),(504,106115556941876),(505,14757823148216879308818),(511,9224371956933029240979),(512,959370087072161844),(520,4362412040),(521,8117535783463230349364),(525,767554863326387013758646296597),(526,2150158270771006118234130584215556),(542,4362510365),(543,436899745752399932),(545,124830667718256849698144343),(546,53332488618004),(565,1148540514956050552),(567,252559717614711136174987091972),(570,139103053717710),(571,121510330744989),(572,869298640253255708),(580,64382863906313925882445969),(583,1139542110049198132),(585,9445872513899069415476),(588,23689863197),(589,572025878663061569),(594,68010194789996373361197108),(597,9408911458013143376062),(610,117268165906562138230816784),(611,11437458741348236861444),(613,544758000333963606810868891700),(616,77682560721752317327098006),(617,138552828133500),(632,124826092380720636409298983),(637,468430991934406694),(638,13208337187766832341039),(651,1860157077319245889),(652,6912925737),(658,1153060607123234868),(659,32038674249289998237212676),(664,13208337187768711503919),(665,13577272056596035665965),(666,193528878342224),(667,117108525670534),(676,140200686117036),(677,138554371571884),(681,1819630178432196668),(690,131407076245678),(692,32945590051500394952376348),(693,1148557008301646014),(694,6979878929),(697,911213333409656503150812930056),(698,1914090322020401200),(707,126035018164294922954752039),(711,1387177408666705940),(713,11208417426),(718,9408947487359112798260),(732,14906410421716554989597),(738,9076816018191838306482),(739,218257487446025),(744,69827377741877),(748,235851083325460),(752,4686022491058282676262),(755,10884840047670129213446),(756,13909417055807135875151),(758,8120868893),(759,633883637795466583818462560413),(763,1153061708313116862),(772,262470492258846274375257702404),(773,139652339761278),(774,1787965337157812228),(775,59378191638545),(776,468430992672440367),(777,1823994134176776196),(779,9408979014756534509774),(780,1751958533056086060),(783,8707908162163903733966),(784,3547445),(785,53332488675398),(786,3350797),(787,1139533865389334624),(788,3481873),(789,940945655644529072869722619949),(790,14352044320389790793794),(791,153937332477957),(796,3514649),(797,3547417),(799,1657385142991986736),(801,991240),(802,3547423),(804,3252517),(807,14463643525751222108166),(808,3252519),(812,1657393387718156329),(813,3547433),(814,14499618272979467206722),(815,170161290184051369954878238237849739968556),(816,1783483730447679532),(817,14942340130748496445506),(818,1819512527466643500),(819,1842030525603495980),(822,77077323035185856701276317),(824,4026966036),(825,4612100396326377136148),(828,8120967235),(829,34088082022438),(831,9445881510652964200638),(834,3547447),(835,262462633392378466706752110620),(836,1585336894333083677),(839,10000212072),(845,3547457),(846,1720444885033402430),(848,3252551),(852,3318087),(853,3318109),(857,3023177),(858,3481929),(859,8121024532),(863,14610298737421724516418),(865,9408979006508989161634),(866,77380661434346623454306356),(867,85767611654165),(868,532521),(869,463921344993206292),(870,3416405),(872,68723839246356),(874,69825901371472),(876,446468079780826202061856875920495798173762),(878,3514711),(880,959370085729984564),(883,1139527816062410804),(885,846783026873813153361846353924),(890,3514721),(891,8389140539),(893,3383655),(894,3449191),(895,544992736429400129),(899,6510272577),(901,188022797295623),(902,4362567730),(905,3481969),(906,544992733879042096),(911,119860593524856),(919,20804280370),(920,2515281262251981731506388558430236),(922,3514697),(923,2150175607069564678944537427623940),(927,122106193731505510781788213),(928,1035913683047981077),(937,633902376256387097212742672436),(939,3514376),(940,20804788277),(946,8120705065),(949,572023680243925057),(951,479138177808791629217784604360470814015516),(953,9335016377178527531072),(960,15237452008780970213426),(965,93700827863180148449730671),(966,4612235516961259929629),(967,1017926228882333748),(969,963856087936049173),(972,1787995579499429906),(973,1873555723464851485),(974,1751958533525987372),(975,1720444884832075841),(976,1720444884026376243),(978,940928126220072593253959278596),(983,544992733543440404),(989,1711436584253612092),(993,105009535164436),(994,126034427818946618084982790),(995,77078356093382532657586338),(996,572010485298888766),(997,8523620432),(998,8389140533),(999,7261944469374346733804805194678278),(1000,12684009501),(1002,8560307161585163599924),(1006,544992733879058492),(1012,712789),(1017,572025880273846364),(1019,1130504672546816052),(1021,35738154770452),(1024,8255381566),(1025,732948758678933967724783665156),(1026,9335020892328060756020),(1027,218271849136146),(1029,80273342496888),(1030,1697903792789823493),(1031,14942340133497879494722),(1032,210015244730415),(1033,446499651826177397732060170598082555486216),(1038,1148557009174143191),(1056,1711473419906539573),(1061,1819512526996881452),(1063,34088887427101),(1065,842263300809064500),(1069,21475369020),(1071,6510313492),(1072,1153061708313092311),(1073,210015244755038),(1074,1657385142991847469),(1078,122601385541640),(1080,188022998622278),(1081,9408884439714182652111),(1083,3383639),(1084,3837346153530684653576),(1085,1697914241036107814),(1086,3383607),(1088,18858098738),(1089,4161183764),(1090,8523522101),(1092,3416445),(1093,68725986926652),(1094,169333179719709),(1095,1720444884832018494),(1098,47834259308564),(1099,51682885648401),(1101,2150175606465101724096830399414301),(1102,1842008535035191302),(1104,20804255797),(1105,1153061709319864540),(1107,3383679),(1108,1387177408264028189),(1109,51177813408810595619684113652467777542),(1110,117655798030431),(1111,2293765),(1112,1148557007965921468),(1113,23623114844),(1114,6510272553),(1116,68725987041367),(1118,1391681012522254396),(1120,1157494381789249600),(1121,76472749435906351315771549),(1122,34088887427092),(1124,1878030185027371028),(1125,14363033720),(1126,1148557007965921437),(1127,1008911877768200256),(1131,1148557008301686972),(1132,5704785973),(1134,169328347742228),(1135,7464798320405253933122178593194032),(1136,262470492037476332793191841836),(1140,66524010545172),(1143,117661972824128),(1144,3416373),(1147,16913375373),(1150,4464580494630958309396),(1151,1697904893912137756),(1152,633893309312739995191453434013),(1153,9335052421375286984858),(1155,1148557008301629628),(1158,8120967255),(1159,4362567733),(1160,11438305440068817715206),(1161,175926223011881),(1162,77078356160943125211398301),(1163,1044959373397991630),(1164,1396185707835703334),(1165,226503757905980),(1168,15089914069593136472110),(1169,7464233776522854812820152871403564),(1170,3449161),(1173,4686022485557972975654),(1174,32039670540121858879045636),(1176,4612122919274464075836),(1177,4612235510914415722556),(1178,18858000422),(1179,169328817643556),(1180,193522570109008),(1181,1139538264241840292),(1183,180326886834193),(1184,139654889177175),(1185,2810167),(1186,102762605791365006471888902),(1187,1531278304836354068),(1188,14942407692438682705926),(1189,4612172460519632535612),(1191,1148555905367113890),(1193,188022797295635),(1197,53331011903508),(1199,11364509447229077258244),(1200,1044950026273980580),(1201,5172623584951930275257692554887330),(1202,1477247203600285737),(1205,1044959372122628260),(1207,57179973926920),(1210,1139548159443697837),(1212,436899746758688776),(1213,1139538264241578148),(1215,37782953658532082238308398),(1216,50583239688212),(1217,20804788262),(1218,193520556818511),(1219,3481897),(1221,50583239802900),(1222,414377900465356808),(1223,66527366406226),(1225,35738289045524),(1226,20804280358),(1227,20771337592410081520240230993746149422),(1228,56631359160407),(1230,61146678563865985865969347980081709100),(1231,18790916101),(1232,20804182054),(1234,1044959372659425413),(1237,21475369008),(1243,633893309312767021187264168093),(1244,67707446749699107198189704),(1246,1711436586065240109),(1249,468400752277372936),(1250,35738154827796),(1254,26391030841364),(1255,210015244632123),(1257,188025012019287),(1259,15237506058024617959494),(1261,633902376256405123706014400657),(1265,12544348966810663755796),(1266,66497856833787026402869393),(1267,631419243840446821342454792354),(1270,119688268305299409180672066),(1271,15238406781248694181926),(1272,468418346409426952),(1276,126457663250599),(1278,1481743658012770352),(1281,22951977047),(1288,124257968619629),(1290,9076843046387410083975),(1295,77380661335254237378371750),(1296,66527433515075),(1304,1477237858623922246),(1306,11438134387408771989627),(1308,8120705084),(1310,57181517570086),(1313,1477237858892283912),(1314,9445881522749001416894),(1315,869296994543485073),(1319,210027525693534),(1320,869296994543140880),(1322,18791178269),(1323,9335178530960543547549),(1324,1783483730917580844),(1325,20804255763),(1330,18791178259),(1334,50583239639060),(1336,1823994134915096582),(1338,8377269068685465823023291995570239),(1339,9408979023552426025150),(1342,113950704380119625503531078),(1343,202317321011280),(1345,2293801),(1347,208924121587772),(1350,1711436584052031547),(1351,1711436584052023325),(1352,9408965508355497582782),(1355,1441220604597878829),(1357,1612349146718330887),(1363,25300205576),(1364,3088392),(1366,20605184100368234123130393486312914948),(1369,210015244755047),(1371,990910129817288852),(1375,18790817812),(1380,2891784),(1384,35738289143828),(1385,1139532215585316984),(1386,76473265944715673285705885),(1387,20805312562),(1388,57179973910536),(1390,122408425186410819356295234),(1391,7464832944337719897384996473012270),(1392,53332622835720),(1397,436900846270316552),(1399,29059178549),(1401,77380661434351023514378446),(1403,1720444885033402462),(1405,9408979015306290380975),(1406,12987985065750416711748),(1407,2293767),(1409,18791145543),(1410,812187197062890234389511913540),(1411,1148557008704381135),(1412,1396172513696170031),(1413,421967749342159459622588177011004198264836),(1418,193520556818524),(1420,188024743510103),(1421,74357129229057803179671686),(1422,3080313),(1423,8120967262),(1424,124255820685381),(1425,196819494387791),(1426,1720444883556876350),(1431,1148557007496159389),(1436,572025880273862718),(1438,33551491928950896100589612),(1439,9408852908469007302810),(1440,1153061706366836926),(1441,66527433310258),(1444,1126035162276708530),(1445,169328817643540),(1449,22951944259),(1450,3375225),(1451,1148557009039925468),(1453,21476384833),(1454,32038932580268223836233732),(1461,138554371571901),(1463,262470492037476332793527386156),(1464,8120582182),(1466,2293777),(1480,8301958157414907936913),(1484,314468809833471633322033012780),(1486,114860054490519155673505862),(1487,227055460081726),(1490,15385147558008279416877),(1491,16040902799),(1494,991252),(1496,4026966045),(1497,1585335794821365789),(1502,227055460081702),(1504,188023401275411),(1506,544992736026787920),(1509,20804059155),(1514,9335178530961348853917),(1518,2576128491667288936085707345477676),(1519,252559716987521837668862312452),(1522,8744747577974843482260),(1523,2150173130585465956269840052797468),(1524,13577299091390087168077),(1525,74357498236005668642668679),(1527,119687567288493311217205314),(1528,32039855016569794759639046),(1530,8121024529),(1531,9076870068535266394247),(1533,117661570228361),(1536,66527433498677),(1541,11807303351597028188180),(1546,170436315299878),(1548,1657384043480195120),(1549,563000536660934709),(1553,1531292598890307652),(1554,153937332297736),(1555,1657385142991953997),(1557,14905446628856040955950),(1558,991273),(1559,20771337592410081520240228794521468957),(1560,12415574057),(1561,1477237857751433257),(1566,1711436585125765173),(1567,14647106646730057334788),(1569,1153061707239112815),(1571,66527433498653),(1575,8120705071),(1577,11438305440068146454534),(1578,1842018981268070406),(1579,1720444884831682607),(1588,85769960726549),(1589,1144000075715485717),(1593,1013431426018943096),(1594,1013429776952729720),(1596,9664659465),(1597,14906410421716555120693),(1598,138554371514557),(1604,61146597429268858893059467106385444868),(1605,1736791),(1607,9298203972522206658692),(1609,1544791852162007047),(1610,193520556679197),(1611,1148541615004549240),(1615,14610298723676486770732),(1616,18790645767),(1620,76171071383316655280201876),(1622,20805115954),(1623,2535563671855448907461402672087084),(1624,50583374045237),(1626,15053020595190955098178),(1627,1481744757793030224),(1629,462804624196584106184806590227570263031828),(1630,175926223011885),(1637,32038784983798735534596100),(1643,76775866388575340004229286),(1644,1153061709319610556),(1645,123153356152919),(1646,3514388),(1650,1153060609606656157),(1656,1842030526073356337),(1662,53332622516244),(1663,66527432966152),(1664,12818227220),(1667,1657381842846064677),(1668,262474118261451777580300820486),(1669,8523817013),(1671,1139534415614607388),(1672,77380661434359818599440404),(1677,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be42b89cf17b9 0xcd428589e70a9a 0x16341f38421083e 0x61420b820502c6) (w 0x21240a282430312 0x229c43b88090f46 0x3bc31b89870c62 0x22c049806a831f)) (q (w 0x13ac47b80a1013a 0x14452381db031e 0x1e8c1c1807d0532 0x4d401584dd0f1e) (w 0x1d9c1ee80770fd6 0xaec4c3871300c6 0x1b407786370d6a 0x11ec196842b105a))) (q (q (w 0x7cc285406b80ca 0x2742c68bfb03f2 0x14417f84170142 0x279c03f407d847e) (w 0x27203fc7a30366 0x173a020c0a10082 0x107c2be83ef185e 0xe9c26c81650922)) (q (w 0x1040fe83051386 0x1e0c12580df0026 0x6ec00882610456 0x215440487a31092) (w 0x21dc31988890056 0x3bc31b87130c62 0x1fa008c6e1026a 0x274020835103e6)))) (q (q (q (w 0x23dc03e8011042a 0xe0c1b784eb0a72 0x215426e878f0f46 0x4d431888a70056) (w 0x1d9c1ee80770fd6 0xaec4c3871300c6 0x1b407786370d6a 0x11ec196842b105a)) (q (w 0x2ba008c06b00ca 0x142c26c854d0c02 0x108420f83350922 0x7fc0b1858d07ce) (w 0x6240c28417040a 0x1ac00881450482 0x18c3b3813507ba 0x202442482bb0706))) (q (q (w 0x21dc03b87eb09ba 0x1ad44c38631114e 0x1b407786370e26 0x11ec196842b105a) (w 0x4e4092401180ca 0x18c4478806390fa 0x20b442480ef0c66 0x20b40a3885500ca)) (q (w 0x46215801100da 0x23dc0a282b705a5 0x187c15684e90a86 0x1dc3f58011053a) (w 0xdcc23d832d06de 0x452008c06d09ba 0x13cc4d0406b854e 0x3062036c5810842))))) (q (q (q (q (w 0x19ac234820f0a76 0x1de33386190dd2 0x10640a3802303d9 0x1fe258897e80fb) (w 0x150c49d815515a9 0x13740ad89a48127 0x1e8412840af853a 0x1cb43908685114e)) (q (w 0x92208ac5a705b6 0x56e1168139815a 0x23720c4c2110375 0x15ba012c027004a) (w 0x2dba0c7c65904f6 0xf4c5f341b3973a 0x7ce5e085c683db 0x402064c0c90b55))) (q (q (w 0x5d402281bb02a6 0x12ec08b88a2808b 0x45e361826d08ea 0x3a0fcc2690f8d) (w 0x7c2107c48108e2 0x1cb4146863b027a 0x1f7a064c5ab0192 0x145406442158056)) (q (w 0x85c0dd40c9818a 0x17dc18685c30abe 0x4d43a9423f8bea 0x6ec0aa896a8483) (w 0x17dc2e1800f0abe 0x137400685f506ae 0x254c01f84228487 0xc6c33f800e84c3)))) (q (q (q (w 0x2114446877c84d3 0x9ee09985ee84db 0x662146cb750ec1 0x5542734045808a) (w 0x2d7416141998a8a 0x184c63d42999816 0xaee678836c856f 0xd92161c1c10a65)) (q (w 0x103400f83eb0112 0x33c01288e9081e 0x1b343968621000a 0x16ac39587350e46) (w 0x33e05681968113 0xb4e0028a5b056d 0x65600282c70329 0x6da16cc4370f01))) (q (q (w 0x16ec2fe891519ca 0xefc0c6895e85c3 0xb844268089044a 0x18841b487e9001a) (w 0x2c242d085ad0e5a 0x16b439686850446 0x224665418d8a36 0x1dfc47487af044a)) (q (w 0x1a14584818d0d8e 0x1cb431083690446 0x1df2044c51b0b5a 0xda40448845034e) (w 0x16b439686210862 0x15da044c42d0a36 0x18641e682010ab2 0x7240a686470c5a)))))) (q (q (q (q (q (w 0x32c1128295047a 0x5c366800501c6 0xa144068889050a 0x1cb431080891082) (w 0x1c8c39487131112 0xb82044c51b0b5a 0x1124117418d8b42 0xe840c687710192)) (q (w 0x1fa400685fd0c2e 0x168425b87e7000a 0x2c8c20e40c98fca 0x8f42bf8583137a) (w 0x188440680170472 0x1439086fb0e5a 0x1c8c44486cd01c6 0x6442e588fc831b))) (q (q (w 0x251c27c41c99646 0x15bc0ee84fd06aa 0x172c6578b3d0646 0xa3c0e481f108a2) (w 0x1fb4071858f031a 0x23bc3f280cb0192 0x1c4c00280890fce 0x188436688890df6)) (q (w 0x1cb439187210e52 0x22628d84310b5a 0x2dc05686c50495 0x235c2a68a9b01ba) (w 0x32625b85fd103a 0x16b4396869b0329 0x6d20eec51b031b 0x18ec0ee8a7f1606)))) (q (q (q (w 0x1c4c39086fb0e5a 0x7c628d85ad0e52 0x8bc67f805701b9 0x20fc0d385fd0e82) (w 0x1c8c36681f1108a 0x3425b85a10b5a 0x295408340dd8a36 0x16ec39684930c76)) (q (w 0x37426985ab0bfa 0x37604484310a36 0x46404580670131 0x41e006839701a6) (w 0x27c03a808d001d 0xf6c007408d8082 0x6ea08cc08d07ba 0x10404f80730116))) (q (q (w 0x19c08c826709ae 0xae458d4041801a 0xdcc2e083fb06a6 0x1362045c5a106f2) (w 0x4c05880b509a2 0xd4c03d8b9107ba 0x3f40af407b801e 0x41c02081190b86)) (q (w 0x27e06980670262 0x2e9c2b283b70135 0x253c0af8a910226 0x86410983970376) (w 0x340988067013e 0x15da04dc0d3096e 0x1c4c59e865f079a 0x5c2e48a870e52))))) (q (q (q (q (w 0x1b3444480e3000a 0x13da04fc5ad0e46 0x14b453f883f06b2 0x140fd80ef0a56) (w 0x18ec37d8713016b 0x16b439687210e52 0x32206ec0dd0a36 0x15ac40e81f70566)) (q (w 0x27a064c7e7001a 0x1ea04fc619098a 0x104548808b0ac6 0x174c10985af0892) (w 0x6f429e81bb0b9e 0x4c404d8853013e 0x2fd416882d70eaa 0x168425b87e7001a))) (q (q (w 0x6ac3b880ad1112 0x1c8437d80c90fda 0x146c04187230d9a 0x27a020c2bd0fca) (w 0x89c0b785cf0a7a 0x2fd412882551002 0x1c8c444872d0d0a 0x3243f680410106)) (q (w 0x1c8c36687e70a36 0x1f9404187210df6 0x15342ca8a908083 0x70404d85710496) (w 0x17b434385690ee2 0x1f9c5fa82d70eaa 0x2b43948713096e 0x9d43f2851b0106)))) (q (q (q (w 0x1ee0208263057a 0x31465081c91289 0x1b34396863b08ca 0x1c4c39086fb0e46) (w 0x103204dc0830e52 0x2dc07482c306b6 0x16140b7824b0d0e 0x94413282550442)) (q (w 0x1b34396863b0d0a 0x20c39487130e46 0x2b404d807b04ea 0x1bec02080c90fda) (w 0x20c39187210d9a 0x3743f388ef0fca 0x106044851b0862 0x6fc05d87990cc1))) (q (q (w 0x1a6c5d682c10596 0x1c8c444872d0c42 0x28e43ef407b8b4e 0x8042dc40898082) (w 0x296c54d857105d6 0xaf42a68d0f0a72 0x15ac40e88d70bba 0x206c41085fd0b76)) (q (w 0x1bec38980b50fe2 0x1ca434d86850c76 0x9d42d6872d0e42 0x1f7c28d84310112) (w 0x25fa044c0411032 0x1bfc40c409b9646 0x10404488150fbe 0x83c11740418a36))))))) (q (q (q (q (q (q (w 0x85c2a4830a8113 0xd040b8887a813f 0xfc404f8310816b 0x27e12c86010266) (w 0xc342e182170311 0x311c0b040c58bea 0x300412c809f0482 0x10c4300851b001a)) (q (w 0x74085409f8082 0x760128a43003e 0x9ac18a80bb0e6d 0x1bd435b80b5163e) (w 0x18843958735003a 0x7e28a85a50e5a 0x113422e85cb1339 0x3144de8276804b))) (q (q (w 0x228405a82bd146a 0x222439686210d0a 0x1ddc09982230e46 0x1fc43ca85a1111a) (w 0x188441084b70c02 0x85428a85a50e5a 0x104218881905ce 0x2fd43ad40c9813e)) (q (w 0x180406482590482 0x1e5440c85150862 0x29f2020c041013e 0x10b204fc33d0c02) (w 0x153443240418082 0x3760b181968193 0x4b4093849701f1 0xafc1038b0a81f3)))) (q (q (q (w 0x1a143ee87150f5e 0x18ec1cd8c4f0446 0x41e28785a70e5a 0x1a6c085c8350329) (w 0x1afc29d85d28227 0x4b62dd8492824f 0x1b0c1338cd9001d 0x26da0afc00d0bfe)) (q (w 0x586099830f0422 0x23a42c7828f0a4d 0x309c5f341898f5e 0x13435b41a785b2) (w 0x169439686851686 0x1a3c126404d8446 0x141c1a780908357 0xaba025c04b0a06))) (q (q (w 0x1cb4310863b0446 0x104277803b0b52 0x741eb8c888077 0x1cd43968621000a) (w 0x16a439487130e56 0x17041ff80e48123 0x264007812300d2 0x39600a83dd00e6)) (q (w 0x9120dfc55f17ed 0xc9404741c18456 0x7743f1408f8a72 0x8cc12641c9906a) (w 0x139c27480350732 0x96426e829d015a 0x2220fbc04103e3 0x12dc2cf85fd160e))))) (q (q (q (q (w 0x8840b18b708113 0xccc016824b0066 0xe642a581cf03aa 0x2b427384e9006a) (w 0x22402084dd053a 0x10c401d8041001a 0x8bc2a181b68113 0x17f4583818116ae)) (q (w 0x1fa4020859f001a 0x1fd40fd41818862 0x1fa40c084d31052 0xec0f8808911de) (w 0x254c5ef403b8082 0x11ba044c2d70e16 0x94c45786430176 0x1a1411186b71142))) (q (q (w 0x6062d4872d0c76 0x1fc402081b789de 0x1f72020c51b0076 0x1ee28d828500f6) (w 0x75601d881b03b9 0x1040ea81f70fbd 0x2cf4491403b8076 0x16419d83628083)) (q (w 0x150c5ab4059879a 0x308c590821e83ab 0xea0fbc8890d9a 0x2ac4f3403b985a) (w 0x8ac129842902c6 0x168411085990b36 0x83e11585c48157 0x1962096c5fd0259)))) (q (q (q (w 0xb4420d4219879a 0x63a10fc8a101da 0x88c11b42258ae6 0x8de13e8a8c8467) (w 0xaf402680c90bf5 0x1cb434288a1074a 0x3262d487290e26 0x1f943f385bb0b42)) (q (w 0x146c3958735003a 0xf5c2d4872d0c42 0x98e00281030fc6 0x40c1318491119d) (w 0x2ab42a68be88207 0x172415e80eb0bf6 0x98e24884350b76 0x17ec2a688650005))) (q (q (w 0xe15e82bf058a 0x1ca438980b30329 0x146c2d6872d0d36 0x16b4396869b0216) (w 0x342132c51b0217 0x98c5568a5b192a 0xf5c2e4826b01d6 0x174131c8b3086a)) (q (w 0x100c58f8aa900ae 0x40c01d80050b42 0x1a143f187e70c0e 0x1cac37a872d0c76) (w 0x9942d687290e26 0x1a400942778a36 0x7c3f6406780ce 0x1f943f380050206)))))) (q (q (q (q (q (w 0x161a034c2650fc6 0x171c5e580a70452 0xd7435f86b7146a 0x1dc4209832515fa) (w 0x8bc3f6831508c2 0x10d42248aa900d2 0x168458f88b30922 0x9dc002800d0076)) (q (w 0x1f8c1eb87e50fce 0x1cd439686850e46 0x9942d6872b0dea 0x13c21440698a36) (w 0x10ac03440a793f2 0x17fc57940698076 0x9de00686c28207 0x85c108854912c5))) (q (q (w 0x11c0674285801a 0x33a14ac35313f2 0xa5421480a70086 0x18fc1f181d0814f) (w 0x10c06781fd043a 0xd2c214804f0092 0x146c01d83f50b42 0xfcc278404f84b2)) (q (w 0x2ec43285af000e 0x1adc02680c9163e 0x1c4c390803b0806 0x88c1eb884d0e52) (w 0x18843958735003a 0x1e0b885ad0e5a 0xf5c45089a1074a 0x1a1420c883b108a)))) (q (q (q (w 0x16b439487130e5a 0x1a408180050a36 0x4bc4dc40c98b42 0x1d7c3b1801e82e3) (w 0x1cb431d8bf5051a 0x5c4002851b0b5a 0xbe0178353008e 0x9b43bd877f003d)) (q (w 0x1cb4310801f911a 0x146c01780050b5a 0x2ec1e2402f8206 0x97c13580ef062a) (w 0x267c39586f50d6e 0x7462d6872d0c76 0x16b439487130166 0x10c4dc426d8a36))) (q (q (w 0x2c408e428d8092 0x22c073800f01aa 0x2fd43af812f051a 0x10a423b800504da) (w 0x1a414280c9005e 0x146c2d0803b07ea 0x22e06d8012805f 0x1884064802f003d)) (q (w 0x1428d85ad0e5a 0x1a00fc0690206 0x1a14137825305ae 0x211400285ad0e5a) (w 0x168420c883b0446 0x1a400f82770a36 0xbe002826c800f 0x74c058c0e11521))))) (q (q (q (q (w 0x168421483c3077a 0x1cc05840c9801a 0x10c0468099076e 0x10e00683790092) (w 0x15ec05e84f5034d 0x28c0f18ba5062e 0x4bc064804301ce 0xb443af8163043a)) (q (w 0x2fd4129899f057a 0x20d4419877b1142 0xfd420185a1005e 0x1c8c444863b0d0a) (w 0x1ca438987210df6 0x223411183a1000a 0x1884034801f0076 0x1c28d85ad0e5a))) (q (q (w 0x56a003c03b0856 0x29c58d401f81ae 0xfd42d08285052a 0x2a42021c2590076) (w 0xef415280498a92 0x55c214824d0fee 0x13c00980e701be 0xfd42d0801f0086)) (q (w 0x1a400382590856 0x2c7439487130076 0xcd42c984288087 0x19c067816310f6) (w 0x2fd43af821d003e 0x168458e80431066 0x964215851b07ea 0x1e01d8069000e)))) (q (q (q (w 0x10e0038005036d 0x240c00785430c3d 0x16ec23a8b490462 0x17fc0fc404f89ba) (w 0x146c0214069801a 0x1bd43b78bc48087 0x98a046c5ad0e56 0x22bc0778b1f00ae)) (q (w 0x18ec342803b0806 0x1c4c39586f50e5a 0x1f9c3f185ad0e52 0x1402185a10216) (w 0x194462985c68133 0xc5455483b90d7e 0x1cb4342826b04be 0x28e2d6872b0dea))) (q (q (w 0x42c3f387e30fda 0x1400384ef0132 0x91c09780aa8133 0x325419a84790f0a) (w 0x2dc55687691462 0x2dd4457843500ae 0x2c7c5e28aa901d6 0x96427780a304d6)) (q (w 0x18ec34280690086 0x1cac37a87350e5a 0x16b439487130166 0x341eb803b000e) (w 0x5e41a781e880d3 0x132c0a9824702b2 0x1ac1f882a708ee 0x28e006825907ea)))))))) (q (q (q (q (q (q (q (w 0x54c0cf855d0091 0x1ac1f882a70146 0x10c12c80070076 0x28e11081388093) (w 0x2dc05c85e71222 0x1a43bd80eb0772 0x16b439686850c76 0x10c12c800509de)) (q (w 0x12604c8049000e 0x8b4009817917d5 0x13a468d85c11692 0x2bc05684dd10e6) (w 0x10c21580490a1a 0xec1fa85a1000e 0x10e119821e800f 0x1f8a003cc2d000d))) (q (q (w 0x188402140498226 0x2522021c6850c76 0x2c7c41d40698772 0x29e68d8ab68133) (w 0x121c08280eb016e 0x1c25e84bb001e 0x12dc24880990076 0x17c0034099800e)) (q (w 0x20d405b818880bf 0xb5c31d899f0c42 0x16a4396868504a2 0x11dc053851b0446) (w 0x1884454805f0ef6 0xec11185a90e5a 0x1c25e84bb096e 0x7ec3f140ab8132)))) (q (q (q (w 0x12dc02f88350ff2 0x94a04cc0070132 0x1a1406781630146 0x1adc05b85a50e5a) (w 0x7c033821d0a36 0x2645fa875f04b2 0x12dc28d803b0156 0x1e616805f000e)) (q (w 0x17e297852b0f3d 0x26624f85550295 0x11ac43988c3001d 0xa8c04981bb0c0a) (w 0x24e00684dd0332 0x28e16484a30f91 0xb2c3ce89211979 0x9ac37c869b18f6))) (q (q (w 0x11b437186e90d56 0x212408485c90e62 0xada055c8d91012 0x220c43e80bb0d22) (w 0x2c6163822304a2 0x13e26e8873009d 0x2b6402b805d0161 0x70a058c8091092)) (q (w 0xfd4058850d009e 0xe0c1c5846b0b42 0x207c42b83d70156 0xb3437c404f91b2) (w 0x13c21a83d70992 0x153c251814a809f 0x2c12055c2cf1086 0x1cfc37886a9124a))))) (q (q (q (q (w 0xf5c25180bf1272 0x106404c87310716 0x13bc40488490212 0x236416785c90156) (w 0xc242644099809e 0xf5c04c84950b6e 0x1094481404f809e 0x14dc00980a701f6)) (q (w 0x5dc2838349069e 0x2bc26e80930b46 0xfd4027850d0386 0x13041738449103e) (w 0xa6411e404f91b2 0x1be402e869b0c42 0x30c14184c915d6 0x271416082ba8127))) (q (q (w 0x212404984a115a2 0x30c1eb82831012 0x1e0c22f844f0f06 0x139a027c2d5009e) (w 0x8d437c4093853a 0xf5c0328cfd0992 0x30ca04cc51f0412 0x1cc41c5838f13fa)) (q (w 0x125c250851f0412 0x212402780990986 0x26620187cd1012 0x26406182830ff5) (w 0x9d41584099809e 0x1c4c34c851f1226 0x130455f86370c72 0x215404c881f0196)))) (q (q (q (w 0x13e224804f0f9a 0x20e404cc42b103d 0x2ae44280a7809e 0xdc408c80710025) (w 0x3a038c0670262 0x31d403880a100ea 0xb82038c0670262 0x2152050c5a10832)) (q (w 0x28442b40b18da2 0x3402788390156 0x13e05380cb0162 0x13e027843d0f05) (w 0x2382050c4650131 0x29e5a5858f051e 0x2ae41c83d70f95 0x45a013c0270655))) (q (q (w 0x1fac05588571182 0x2c600685c9009e 0x2c405ec885103d 0x3264668856817f) (w 0x207c22d8783017e 0x1fac41c84490162 0x31c11d40b1809e 0x1ba013c32b004e)) (q (w 0x14441a38001010e 0x1ad40138a4306be 0x18cc31b88f10c52 0x88c3b38c7916ea) (w 0x2b6447880268003 0x1764cf805d0c66 0xa3c319814d1191 0x15c44e867101d6)))))) (q (q (q (q (q (w 0x88c02e832b15b2 0x187c2e082b880bb 0x27403388f700ea 0x21cc025891702e2) (w 0x17428681c309ba 0x1064000812f043a 0x16843c188551012 0x1a8440f86251072)) (q (w 0x18b435f864b0d3e 0x1244250866306da 0x20e41eb88091092 0x21407981288003) (w 0x1c7c0b885c1088e 0xdb419683a108d6 0x2dc10e889d156e 0x3ac3b3805300ae))) (q (q (w 0x18ec3228b7501de 0x212400084c90df2 0x207c1fa87831012 0x1174224883907ae) (w 0x11840558857089a 0x20e4058885508b2 0x2382000c04f0fd6 0x19c4441827d05ae)) (q (w 0x19c202ec36d113a 0xdb402e889d051e 0x23c434f802680bb 0x2b6425086330c5a) (w 0x19411183211506 0x2024424851f07ae 0x215422c844d08ba 0x641c80b10002)))) (q (q (q (w 0xac42a80a10f05 0x9e000804f0fd6 0x29a037c64912bd 0x1a14478874b18ae) (w 0x1d6416d84b10cfa 0x202442485b10ba2 0x207c23184510196 0xac42a88570856)) (q (w 0x1d6000804f0fd6 0xdf44f8833900b9 0x70c63a8c790446 0x2024424884304ce) (w 0x18041e4802b10aa 0xf841c88960810b 0xaac0aa804b01ca 0x21cc12182df042e))) (q (q (w 0x12dc04284dd053a 0x207c06586010266 0x1144231800d0b42 0x9c336842b103e) (w 0x21542248075096e 0x402787eb0056 0xf640b985768097 0x204a043c0650416)) (q (w 0x3c431b89870d6a 0x82c1ec80870a9a 0x2402043c51f00ca 0x3f42af8c3114a2) (w 0x31d41fd8b3f10c2 0x12dc33686010ece 0x21426e8087001a 0x207c065845108c6))))) (q (q (q (q (w 0x12dc013866d0856 0x112402580750b42 0x13c3f5802b10aa 0x62c47040018002) (w 0x1bec3898b23167a 0x15ec2d985b50a7a 0x24cc4a586ed0de6 0x21241eb88b31116)) (q (w 0x126445940279012 0x12e3c188390002 0x44598aef0df1 0x13e41c8b2f10ae) (w 0x12c0648075817a 0x1d603a804a810b 0x215c46085a11a21 0xb9c0428ad300ea))) (q (q (w 0x13c40f80cb0b92 0x79407c404f8096 0x18f433082d704aa 0x2e9407782370b8e) (w 0x1a1431d86451112 0x111437c86ef0176 0x411183d71166 0x12c08488091092)) (q (w 0x12e41c804f10aa 0x1982027c8bd1695 0x20e203ac27d051e 0x32f2042c00110be) (w 0x31ec1658a591856 0x2ec57f86130c1a 0x1a6c31d8085018e 0x20e43f588b30df2)))) (q (q (q (w 0x12c00088491012 0x1e0a042c42b0097 0x12c0158855019a 0x1ba04ec085103e) (w 0x18420780750652 0x18cc31888f10d9a 0x13e2d880cb009e 0x1d6425887c50cf9)) (q (w 0x21240278ca10ba2 0x1fac01588550196 0x13e000881f0096 0x215a030cc7901e1) (w 0x312027c085009e 0x180433982750f86 0x32c02785a1096e 0x21540008085103e))) (q (q (w 0x1fac04e81330056 0x1fa027c00d0096 0xa4c0bf8af705ba 0x102c07185cd07d6) (w 0x18c43668889114e 0x19cc147827d0c66 0x440485b10196 0x2154042881f027a)) (q (w 0x2202037c04b0056 0x88c185813d057a 0x1bc42b86011862 0x19cc3c182750266) (w 0xac42a8001019a 0x21440f80cb0096 0x6ea000c7eb009e 0x344a7404f801a))))))) (q (q (q (q (q (q (w 0x146006805080df 0xaca03fc00d0535 0x344ed4085801a 0x286006822e813b) (w 0x582053c00d022d 0x3411f40b1801a 0x2fe006827a817b 0x902022c00d0089)) (q (w 0x264025400d801a 0x12c46c80008097 0x12e10e81968003 0x2661a0805713e1) (w 0x4062c1511059 0x32dc51840c990ae 0x492066c38f070e 0x1abc3108889187a))) (q (q (w 0xe1c12d86b90d62 0x1c7a067c38f0716 0x1f4445840db8022 0x232c59787830892) (w 0x20e419e86230002 0x21540a3802b1086 0x43f580c9105a 0x171c19f896e81c3)) (q (w 0x19c41b680bb113a 0x3961eb837b17de 0x1fe2fb855f00fd 0x167c3008133017a) (w 0x137401c808081e3 0x19c41b6850d113a 0x2124404837b01ca 0x36a040c001105a)))) (q (q (q (w 0x180406dc31b0cfe 0x58c15e80811072 0x88c42182531142 0x3962568be68103) (w 0x2fba07cc8491012 0x22a405d80f9100e 0x1a0c47886391696 0x212440480810cfa)) (q (w 0x441682230806 0x1cc63c80ee8103 0x1a0c05b81230c72 0x152445088c50556) (w 0x3c409980fb857a 0x119c06788390f06 0x2124248808108ba 0x441684491086))) (q (q (w 0x18e41d282608103 0x21f443b8bbd0e26 0x231433786750cee 0x130421740fd9696) (w 0x324c44e41038002 0xf34374842301fa 0x2ec45f38469066e 0x441688491012)) (q (w 0x4cc1968ca881fb 0x5143c184e909ce 0x2d2c49b88a9016e 0x143426e84430cde) (w 0x20b4081883901fa 0x3242cf85c90002 0x41611184030892 0x2f9c19b83cd10f1))))) (q (q (q (q (w 0x19428f8149116a 0x1fac4248809020a 0x20b4111840301c2 0x1b7458c41058002) (w 0x228439986830b9e 0x180413482bd173e 0xe0c1c7845d1072 0x1fac0648081020a)) (q (w 0x4416884301c2 0x15e40f080768103 0x2f9203bc56d0ade 0x5540d784e7082a) (w 0x41603b850d09ba 0x152445086810e26 0x3e405e838b057a 0x11242cf85c91092))) (q (q (w 0xf24000882d0806 0x20e4300813305f6 0x2f624887830fd6 0x127405e80cf01c9) (w 0x32441688491012 0x9d400084031086 0xa442e5828f04fa 0x1baa05ec0e10102)) (q (w 0x23c431c86dd055e 0x6e2072c67d0d06 0x228416b831906ea 0xf5c22e80e504a6) (w 0x3e6147827d0446 0x1b8c45082d70c31 0x396111846901ca 0xbec5cf870f0209)))) (q (q (q (w 0x9a464b82bd0a92 0xe0c1c58387019e 0x20e4300813301ca 0x172c3c180bd01f2) (w 0x204148827d051e 0x32441688491012 0x3842e480010fd6 0x20620184491086)) (q (w 0x1a1445082bd01b5 0x4416841f0dbe 0x10dc41c86011086 0x1fac040844d086a) (w 0x421680c901c2 0x4cc07d80da8103 0x22b205ecbb10f06 0x20e449880cf8002))) (q (q (w 0x4416808101c2 0x1e0c15e884e81b7 0x2f40d2847f0636 0x1fac06480db0c02) (w 0x306c40f40bd9086 0x2f604080e1017a 0x36e0008cdb1059 0x492072cd0101e1)) (q (w 0x2afc319863111e2 0x4416884901ca 0x1a0c63c875681cb 0xaf42a488a100e6) (w 0x2dc091839504d2 0x11fc099866d01ca 0x32424880db0c02 0x1e0c13e82750fd6)))))) (q (q (q (q (q (w 0x22206dc0e10522 0x2e7c5de899f024a 0x1bb431d862110ee 0x172044c27d0df2) (w 0xc6443683ef066e 0x20243b38c79112e 0xe0c000882d1092 0x874038405d992e)) (q (w 0x27424480d51862 0x18042598c9700ba 0x1e202ec1330192 0x3cc1ca8269057a) (w 0x19b405b811f0246 0x11fc099805d01ca 0x22458a88390c02 0x324424880901b6))) (q (q (w 0x88c04088430fd6 0x9f413a8001105a 0x38405e82910f06 0x174658881e80bb) (w 0x1760408001105a 0x332038c6dd06ed 0x2f9c09980fb1886 0x21244048bb10f06)) (q (w 0x1e622488390c02 0xe1c51886b300ed 0xa3c2e58be70716 0x12b403c829104fa) (w 0x1fac4248809086a 0x20b428c8511067a 0x17406784910002 0x174a03bc0c901c2)))) (q (q (q (w 0x275c399823712fe 0x4cc07d85f70a9a 0x12b45d8878308fe 0x13ec0b78809094e) (w 0x1444000882d067a 0x33c41c86010922 0x1fac06480e100ba 0xf8203cc40300ee)) (q (w 0x2065a0830d043a 0xdfc341873300e1 0xe0c04082bd1142 0x129c256880f12fe) (w 0x1e0c332813305f6 0x9d4148827d051e 0x20e4300807700f2 0x21244048491019e))) (q (q (w 0x146407087eb0192 0x20b419e84fb02de 0x100c02e85110002 0x28c421c80fc80e3) (w 0x2ec45585d30b9e 0x180418682751696 0x87409789991072 0x22a417882bd0f06)) (q (w 0x188444486b51142 0x1b7c36b86db0d0a 0x324404807103b2 0x88c19e80e10fd6) (w 0x441683450a32 0x1c6201805d0a22 0xa3c2e58191195d 0xc4c365871704fa))))) (q (q (q (q (w 0x1c440f80cb0bb2 0x212440484fb02de 0x4416833d01c2 0x24a02ec05d0a22) (w 0x9d4487407189ba 0x32402e82d5120e 0x207a02ec1031072 0x4416805d0fd2)) (q (w 0x17610b804e8003 0x1de2a482f513c9 0x25203cc2170a91 0x1fa040c4a701ea) (w 0xf841ca812305ea 0x1fe00a86010cda 0x40427382170a95 0x24e2a789d68113))) (q (q (w 0xdfa04ac2130065 0x146c0c040bd94ea 0x4aa064c001000a 0x8e405d800506fa) (w 0x88c2d4872d0c42 0x77c31f40cd8002 0x1bec396868503ce 0x16a439487130e42)) (q (w 0x332067c0010a2a 0x1cb431089371a0e 0x14542d487290e26 0x132066c3d70002) (w 0x7406780cd0586 0x1cb4310800507ae 0x1454059872b0e6a 0x42d487290e26)))) (q (q (q (w 0x3366858000809b 0x136064804d107a 0xd04067c05706c5 0x4616804c81ab) (w 0xc53b8772809b 0x19e458f83b90922 0x1ca4389868507ae 0x1c101859f0b76)) (q (w 0x18843958735003a 0x9bc15e8b1d0e5a 0xe20180010a36 0xe94048803f019d) (w 0x9bc0e380bb04a6 0x1c001882f0446 0x1a141eb86790a36 0x1cac39a872d0c76))) (q (q (w 0x458e87290e26 0x2c1401e86ac8007 0xfe0888000807b 0x2cc02680030075) (w 0x146c58e87290e26 0xe000802f0002 0xa017c2031089 0x1eba001c001185a)) (q (w 0x2cbc458879304ea 0x237a048c001000e 0x41c169827505d2 0x742dd80910fc2) (w 0x1a1434d8007105e 0x1ca4389872d0c42 0x1cd41eb80d50cf2 0x1bd445984490a2a))))))))) (q (q (q (q (q (q (q (q (w 0x7600080830e56 0xd0c01f8a310119 0x1cd43908515067a 0x1bd445983d70cf2) (w 0x7400080830e56 0x2cc026803b0806 0x145404187290e26 0x200ec0010006)) (q (w 0x1ca438980b303a2 0x1fd400085150106 0xfc19e8870807f 0x21dc0268007003a) (w 0x400180830e42 0xee40d8864e8007 0x760008223038e 0x1c412851b0ff2))) (q (q (w 0x458e872d0d0a 0x259201fc003009a 0x18a041c337079a 0x1c843968621106a) (w 0x2c7401f86271076 0xc0268007104a 0x26f40d9403f8002 0x6c2988b2307de)) (q (w 0x146c450806d0842 0x1c8c444872d0d0a 0x1cd439086fb10ee 0xcf40008b1d0e56) (w 0x2094313883b00c7 0x441a87f9000e 0xe001804d007e 0x21343cf802b0fcd)))) (q (q (q (w 0xfe297852b10a2 0x20ba026c02b0fc1 0x854410406d8856 0x136026882e811b) (w 0x246065842b1045 0x244065cbad0001 0x24600180cd1062 0x20bc0268b5b120d)) (q (w 0x1c58e872d0d36 0xa3c68440cd8002 0x2d2c45082531942 0x20a431d86850446) (w 0x1cb4310858f000e 0x18ec55f8001163a 0x33e0008b1d0e5a 0xe405f8351143d))) (q (q (w 0x58c5ef831b043a 0x94c56b875d05ae 0x18041118bf51142 0x1a1428d807b0fc2) (w 0x1fd44148b1d0e5a 0xe60008007104e 0xe4021c0650085 0x33c06380bb0f26)) (q (w 0x1fd4001803b019a 0x1c58e872d1052 0x13201cc0010122 0x2c74396869b032a) (w 0x1ee00080071052 0x341c0c885b303d9 0x24dc45589bd174a 0xb5c16880750cc2))))) (q (q (q (q (w 0x88c05a88a10c1a 0x1cb431086850a36 0x1ca438987231112 0x100c2608001163a) (w 0x1ec00387f51052 0x1ec02180010076 0x32c06380c30176 0x1c41487f50072)) (q (w 0x2c7439680030122 0x1f44a040398002 0x2162021c0010072 0x274c20c860b0046) (w 0x2c7439088770086 0x172021c0010072 0x71c000405d8422 0x2c74396863b157e))) (q (q (w 0x2d4c03140758002 0x1bec19e81b510ee 0x18e0008b1d0e42 0x1d601c804300ea) (w 0x182435f8c3f06c1 0x146c3f4828100f7 0x2884000407d8002 0x1a1428d801c8123)) (q (w 0x760008b1d0e5a 0x2d6000851b0122 0x16d41e9853b0449 0x1cb432d807d00f6) (w 0x1ca438987231112 0x20c032851b0fd2 0x458e872b0e6a 0x21dc03eca0300f7)))) (q (q (q (w 0x31c58e87210107 0x146c42880910176 0x10c0a880b50002 0x10c031803900ea) (w 0x75c00e40438072 0x401c8c2d0002 0x27c28b87ec803b 0x8c39686850e42)) (q (w 0xc00e80010076 0xe4021851b163a 0xf643b1401d8002 0x2a9c58e407594fe) (w 0x1f2048c0650002 0x1c8443b851b00ea 0x142f287290e26 0x24405d80c7163a))) (q (q (w 0xe4000801d0192 0x1eec20f40758086 0x9d4543807b07de 0x1c8c4448c31013a) (w 0x179458e872110ee 0x2ec0638001000a 0x1d409a86010122 0xec011801d0192)) (q (w 0xc01c80010086 0x31c00280828007 0x222442080910176 0x458e87210e46) (w 0x10c2f280c90006 0xe2000c01d0072 0x6000801d00c6 0x15bc2b883cd0575)))))) (q (q (q (q (q (w 0x2164003882e8007 0x1fbc00387e0803b 0x2094003883c8073 0x20a400388508087) (w 0x2b744c2866280c7 0x209203acc950d12 0x23440b404d809a 0x1c015883c80f7)) (q (w 0x20a2026c01d009a 0xfc41a407d83d6 0x1360268038807f 0x20e3c380070ef1) (w 0x295a046c03b1045 0x83a048c001056a 0x7204ec04f0002 0x20ea00ec90d00aa))) (q (q (w 0x97200ec01d00da 0x2d52036c50f0a9e 0x1b4017829d02d6 0x632036c01d0832) (w 0xca04fc84d0a1e 0x9fc05ac179142a 0x152c5b581cf0dc2 0x1c42cf82ad0732)) (q (w 0x27c01784dd053a 0x1064056806d10b2 0xbe3b28001003a 0x4a036c54f0229) (w 0x2dac0448401142a 0x1c405782ad0732 0x2b42d184dd053a 0x16a04fc00104b2)))) (q (q (q (w 0x7401787ed0832 0x1dc134401d8002 0x1992017c47f0912 0x7144e7886500ea) (w 0x1bd439088a70a9e 0xf5c39487130e56 0x1b842eb8b4880b7 0x17c0ca4075845a)) (q (w 0x1c8434d88a700bf 0x1d203bc5ad0e5a 0x18c0ca40758002 0x1a6c01180770177) (w 0x7428d85ad0e5a 0x127c304803c80ef 0x1a2458f80c10172 0x1dc464a8cdd00b6))) (q (q (w 0x100c30283d70a4a 0x1bd439a80050046 0x426085ad0e56 0x93405b8cdc807b) (w 0xf402dc18304b2 0x1cac00380ad0166 0x146c2d687290e26 0x1b441940078002)) (q (w 0x5e450a819c807b 0x4c01e80b3853a 0xf7c181824d01be 0x1f8c0c182590dc2) (w 0x1c2158001015a 0x1e03b801d0a36 0xe40c182590355 0x8c28d8077000e))))) (q (q (q (q (w 0x1e00080ad003a 0x1cac0ee805b0ee5 0x2b400e8403163a 0x30b4000800700fa) (w 0x1faa00ec855000f 0x8e00383d70146 0x2b643b380530129 0x137c027856d02ea)) (q (w 0x2440458975064a 0x122c153880510a6 0xf600080ad0dc2 0x1a44075810f1165) (w 0x1a0c43e86390dea 0x88402dc2c70e5e 0xf43c180ad0496 0x1fac1eb85bb0386))) (q (q (w 0x1c4c02040778002 0x80422f844f0c6e 0x11140758227040e 0xf5c163805b1326) (w 0x1e0c03b80b70083 0xf5c3f58005007a 0x210c01188570b76 0xf6003801d0386)) (q (w 0x249459180d51559 0x1a5422f844f0df6 0x10fc2c180c10d22 0xb1c02d804110b6) (w 0x9d415a878307ae 0x1442181c3007a 0x7400387eb1092 0x6fc405403d8002)))) (q (q (q (w 0x16744bd8075009e 0x137414e8071015e 0x8c42b85a1007a 0x2b400e83f5000e) (w 0x1b5442b40238002 0x60c1eb884302be 0x37c40580b30002 0x1b841ef8303049a)) (q (w 0x1c011818304b2 0x8e00080ad003a 0x8c01ec42b1071 0x66c3734023800e) (w 0x6412640418002 0x59444d40198002 0x25e413c82870752 0x8243fd895b139a))) (q (q (w 0x16e1eb806515c2 0x2dc00c8275027d 0x1043c1819b00b6 0x212400e82090a3e) (w 0x1c03287eb1012 0x66003803d0046 0x7400c802b0155 0x29c42b4023800e)) (q (w 0x7400380231182 0x31400cc01905ce 0x1c1c416401d800e 0x8e00387eb0032) (w 0x2f434886310755 0x210c0e1833d068a 0x1e0c64b81db15f6 0x17f409681d5010a))))))) (q (q (q (q (q (q (w 0x8c41c847d120e 0x2024424801d10ae 0x1fac42a8019105a 0x10ba00ec001000e) (w 0x1c42a801d0056 0x31f427440078032 0x1c2e4829d00e2 0x63a00cc001015a)) (q (w 0xba00ec57903fe 0x3409a82a707e2 0x2dba011c0010c02 0xb5c09084ad094e) (w 0xdfc1ae801b0846 0x72017c877000a 0x7629d8467151e 0x95412881651095))) (q (q (w 0xb4416b86668083 0x141b686630082 0xfbc22a80808083 0xcdc00e804080b7) (w 0x2b7a00ec659005e 0x1c240d082050a7a 0xf4c1e6865d0082 0x2224002805b003a)) (q (w 0x8b406b8248803b 0x10612c806a805f 0x12202dc1fb0071 0x15407f8833013e) (w 0x1c2d4872d0b92 0x1de402087e08093 0x20941eb8bb30ed6 0x1bd405680491052)))) (q (q (q (w 0x146c00385a90e56 0x402040498002 0x2ecc041805b0083 0x124031804307ae) (w 0x1cac37a80ad000a 0x12600080070b52 0x16e0e48055921a 0xa740b18a3d1065)) (q (w 0x8740338101032e 0x96400f8b750ebe 0x12402a851b00b6 0x2b42d4872d0c76) (w 0xb1c47f401f8002 0x15603485528093 0x1cb434d805f0175 0x16e58e8721114e))) (q (q (w 0x2f7a02fc0ff000d 0x20444578a5b0772 0x146c00282db1306 0x229c396863b0d0a) (w 0x17c034cb1d0e42 0x94a02fc0070b62 0x144110821101ba 0x14c05b824d0492)) (q (w 0x412c80ef0d6e 0x18ec02d805f0072 0x2c7428d872d0d0a 0x12201cc001015a) (w 0x12601c85a90806 0x1241458a8700a9 0x1a6c00285c90a36 0x16a439188890e5a))))) (q (q (q (q (w 0x9643aa4049800e 0x5e4019804500ce 0x9fc49f81ad039e 0xe6437083250a96) (w 0xa740388019055a 0x2b400385c909ba 0x8407740458002 0x6d400d8b9d07de)) (q (w 0x1419e8bc1131e 0x1c8c444872d0c76 0x1cd439086fb10ee 0x6e28d85a90e56) (w 0x1d8430082590019 0x2dd400d88470fca 0x12402f851b008a 0x1cb4395863b0e6a))) (q (q (w 0x100c00f80390b52 0x265a00dc001000e 0x216c12f826b02de 0x1be418a8005132a) (w 0x18e431d887d0d32 0x6c055401f8c62 0x1bd401288b28043 0x1a0434182890e26)) (q (w 0xf5c002872f0e1a 0x22bc02b80d10452 0x1420180ef01d6 0x1c41c86f70386) (w 0x7c000801b1086 0x20e442488430dee 0xd5a00fc01b000e 0x346c0e5854b05c6)))) (q (q (q (w 0x1c443982ad0732 0x1c2e484dd053a 0x9a012c001015a 0x210c00f84610516) (w 0x8442b80250386 0x1c2e482e70c0e 0x32b200fc01b1072 0x87412481970442)) (q (w 0x3ac0298c79016e 0x1be4342863b01de 0x96402087831766 0x20e41eb801f0fd6) (w 0x400d80ad000e 0x7e00d882d0856 0x1abc37683150db1 0xcf44cc8491017a))) (q (q (w 0x212400281c31086 0x2d4405402187ae 0xe642a586e1039e 0x2bc2cf8019055a) (w 0x8426e829d00e2 0xb9c24d88570c0e 0x2b400385c90806 0x400d8839003e)) (q (w 0x96000802e8043 0x3bc13a85c7024d 0x2e431d8889049a 0x111437c86ef016e) (w 0xf5c45988b906f6 0x964020878308c2 0x1c41c80210fd6 0x7c42480ad000a)))))) (q (q (q (q (q (w 0x246a010c0010036 0x250c0f9402786fe 0x22bc075866103ea 0x9c318828901de) (w 0xcf437b800506fe 0x21240038403058e 0xcf427d816f068a 0x6c42181c3003e)) (q (w 0x1bec04d85ce804f 0x18c42be858107de 0x1bdc00280eb112a 0x732017c28b067a) (w 0x81c1e8853d021a 0x29c43258665029e 0x1e6c444802f0182 0x13ec0b780270516))) (q (q (w 0x70c4218345067a 0x6c37b8849000a 0x9e000801f000e 0xf64106854d0ae9) (w 0x3bc3b383e50c6e 0xcc0298067008e 0x1b840e7827f02f2 0xab429c83990a96)) (q (w 0x137414e80710032 0x2b400385c9004e 0x12a013c0010036 0x1abc07782f100a6) (w 0xbe00082590c62 0x153442b84910955 0x275c04981d9057a 0x58c017887706fe)))) (q (q (q (w 0x70c421833d09f6 0x2854044402f8832 0xab413f83990606 0x137414e80710032) (w 0x96401280070b92 0x1fac0178001015a 0x6c00f8021004e 0x30b400cc001015a)) (q (w 0x1be429a84128037 0x3bc56c863b064a 0x20e428f83d70002 0x6c03287830856) (w 0x2b24459401f8032 0x64032800708c2 0x7e00d882d003e 0xf2010c2db0bc1))) (q (q (w 0x7e00d882d003e 0x7a012c019116a 0x58c33d402782a2 0xf8413982bd0416) (w 0x8c33682690ece 0x215c2cf8c970c02 0x4436487eb004e 0x210c012883908fe)) (q (w 0x6c00c801f0a32 0x147c424801c8023 0x18dc35a871310fa 0x19407786330c62) (w 0x1e0c00c80070a32 0x6c013801f0022 0x4300800c800f 0x460b48020801b))))) (q (q (q (q (w 0x251200cc87d13dd 0x25c49a401b98aa 0x23c273401d81d6 0x1304218401f89d2) (w 0x19f460a4021800e 0xd4000801f0496 0xa7c0e0401f800e 0x14f40a140238002)) (q (w 0xb1c42d816d0d2a 0x9e0008244804b 0x932017c0010495 0x411640398002) (w 0x106000822a807b 0x572022c001026d 0x415a40478002 0x12e00083de8093))) (q (q (w 0x1292028c001091d 0x440140538002 0x15e00087d480ab 0xfc202fc0010435) (w 0x406940678002 0x1c600080d880d7 0x2b203ac0010559 0x412c40778002)) (q (w 0x20600081f080fb 0x9c2000c0010259 0x14ac0c9408587fa 0x16a43968b390d36) (w 0x50a044c2c9000a 0x22e164898302de 0x5bc0528caf1315 0x841328838811f)))) (q (q (q (w 0x20e40e1806c8123 0x2443f180811066 0xaa2048c021000e 0x296c0b383ad044e) (w 0x94408a84a90c5e 0x147c16d8983149e 0x229c396863b0d0a 0x2c7439487130e42)) (q (w 0x1c40b80050127 0x20e40108091106a 0x32d42b740918042 0x2f5465d853918aa) (w 0x1b2024c1090092 0x146c3b5406d8a36 0x12a04ac06d107e 0x222400b81f704ea))) (q (q (w 0x21142d88068802f 0x1b404a87e50056 0xeac3c1404b8122 0x1c4c31c86910092) (w 0x1a04341887d0d9a 0x12c4308837d0cfa 0x2c942a788490e5e 0x15f42bd85af0afe)) (q (w 0x1fac164888f0b6e 0x8400288550056 0x70c4218007103e 0x22a024c04b0122) (w 0x1a6c342871305da 0x1a63a587450e8e 0xac3f582c90092 0x153c424800510aa)))))))) (q (q (q (q (w 0x24402581c31086 0xd7426d8b208093 0xf3419c8b230322 0x1c4c3a286fd124a) (w 0x1a4447406d8e8e 0x153c42480050592 0x1f3c4f140698b62 0x2acc024408b88ca)) (q (w 0x18aa04ac04b1086 0x2a204dccaf12fe 0x27e2068bf101ee 0x24b42e3893f0051) (w 0x11404f83ed080a 0x95c0b7809b0346 0x1894331864b0d7e 0xdb400d846518aa))) (q (q (w 0xb6c366888901c6 0x1e0c03380270442 0x2a6c1b6801b08ca 0x249437e871301c6) (w 0x1a143668889002e 0x1d143a3874900da 0x1f404a874b0e86 0x1242d880690fd6)) (q (w 0x2124421854f0386 0x14003804b103e 0x104017401780ee 0x1e2c08a401b809e) (w 0x146c58e872d0d0a 0x5c26e829d0b46 0x5dc04e871e8053 0x168c28085030692)))) (q (q (w 0x1440bb801a8083 0x335c0f780328037 0x21540cc80410036 0xb401a85a30052) (w 0x1dc27383990666 0xa7403a85e5000e 0x93a00dc01709ba 0x146c34285e91732)) (w 0x1f7c23184510e5a 0x2243f985a90fce 0xa62d88005000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140204712927389),(1,61146719138589620694511819105799512122),(2,67),(3,213),(6,1148541612991119505),(7,14631420108),(8,572024229865513001),(9,9798992004),(10,123709890871453),(11,15436079144),(12,1860047126223708198),(13,118206023827496),(14,50583239442452),(15,4706078633770509147184301307576358),(16,97),(17,102816686571677),(18,4612163436276135460910),(19,103366442500260),(20,475407363092589803396844060710),(21,16980385985),(23,103366039732372),(24,6912720937),(25,8560081975006121230376),(26,1044959372592316565),(27,2576175536713622932381563565350958),(28,103366442385556),(29,17114497145),(30,1466515),(31,1720514703954632800),(33,1008875593884500054),(35,1417381),(38,4649138019455497584704),(41,8302025731200729170068),(42,89471284018418509091504132),(43,1044959370310688916),(44,1477237857684103175),(45,8120877121),(46,106115355779112),(47,9445602264932588716177),(48,153941292548116),(49,69277353599062),(51,12953559197),(53,10537312390),(55,140204578291884),(56,8117414157133615865989),(58,127558517030952),(59,1351720),(60,1148524020670799912),(61,954831297166606400),(62,12953526312),(63,347126400281827390644341737859212836503696),(64,127007821668392),(65,702630819223224348),(66,628949711360424917277093355667),(67,9076838540026587545617),(69,7261944475116855106978328309039110),(70,116556689252436),(71,20771337624598638383259416371776552999),(72,1835135),(73,4686017988556959006761),(75,50583239548948),(76,468430991464235015),(80,9445881522749001416924),(82,262474421304599456974683562005),(88,77379554359468630515884072),(116,18791702536),(141,58337054090517623159799948),(157,4612100396326712483860),(160,8523358249),(161,15532635927911988576300),(189,15053115179580162408514),(190,121501739630612),(225,1884265),(251,15385602461157894611029),(268,1657393387651047465),(320,114860054490519155673505800),(331,5172633488774476053746941877870742),(334,15638257704),(336,262463237744544753136515039236),(369,12886466733),(379,116561924366485),(408,869298642468413525),(488,1711436584051908637),(520,4362412040),(611,11437458741348236861444),(676,140200686117036),(677,138554371571884),(739,218257487446025),(763,1153061708313116862),(774,1787965337157812228),(775,59378191638545),(790,14352044320389790793794),(791,153937332477957),(796,3514649),(797,3547417),(822,77077323035185856701276317),(834,3547447),(846,1720444885033402430),(870,3416405),(891,8389140539),(893,3383655),(905,3481969),(919,20804280370),(966,4612235516961259929629),(978,940928126220072593253959278596),(1073,210015244755038),(1081,9408884439714182652111),(1086,3383607),(1092,3416445),(1107,3383679),(1164,1396185707835703334),(1173,4686022485557972975654),(1215,37782953658532082238308398),(1216,50583239688212),(1217,20804788262),(1222,414377900465356808),(1226,20804280358),(1237,21475369008),(1270,119688268305299409180672066),(1288,124257968619629),(1314,9445881522749001416894),(1325,20804255763),(1330,18791178259),(1334,50583239639060),(1355,1441220604597878829),(1461,138554371571901),(1528,32039855016569794759639046),(1554,153937332297736),(1558,991273),(1578,1842018981268070406),(1579,1720444884831682607),(1588,85769960726549),(1589,1144000075715485717),(1593,1013431426018943096),(1605,1736791),(1607,9298203972522206658692),(1615,14610298723676486770732),(1616,18790645767),(1643,76775866388575340004229286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d2c2e78c57006d 0x19f434284631112 0xb2448c801f1256 0xa440f88490fd6) (w 0x15c66b822102c6 0x152c5b581a9037a 0xe6400d85c90b62 0x20427380750a72)) (q (w 0x13742d1829d006a 0x140038077002e 0xac3f540178bca 0x50400b401b90aa) (w 0x229c01f8092803f 0x1428e85a70e42 0x7c003807b002e 0x7c00d80210bca))) (q (q (w 0x30b400b401b8122 0x16c400888428053 0x5c28f80290036 0x14c04280128023) (w 0x4d4033806b00e2 0xd243b3878318e6 0x142c307878d069e 0x12a42a6897f17e2)) (q (w 0x89c0b181670962 0x1a7462b82210b0a 0x9444c18a5b10c6 0x17242f2887d114e) (w 0xb6c42485a30b62 0x131c10c89ec8027 0x218c3a586850f4a 0xb6c62a860d02f6)))) (q (q (q (w 0x191c0fb862c806b 0x61402a867d028a 0xd40b3805904aa 0x3094076862f0502) (w 0x18c432b86af0e1e 0x1416d80130e66 0x137428f801b0b62 0x1c048881f1092)) (q (w 0x4400f87eb00ca 0x10b2008c0170052 0x460088013800e 0x20e200bc08d103d) (w 0x174183401b8086 0x9c1108251057a 0x1dc19881330046 0x7e003807d002e))) (q (q (w 0x31ac0418ca10115 0x1340408847003e 0x1b3437d805b0fde 0x1c8c39086850c76) (w 0xec03185a90e5a 0x4400d8007002e 0x172c001401f8042 0xd9c1b585510e22)) (q (w 0x2940478143012e 0x5bc2c280250512 0x1bdc16389950e5e 0x26ac2e38c9e8007) (w 0x1a4453280ef152e 0xc341887d0c72 0x70c42182c70dee 0xa5c01940039092))))) (q (q (q (q (w 0x17040e782e301ce 0x2c004802d07f6 0xe64647800f0a96 0xa7427384e910e6) (w 0x14173800309ba 0x20b425b801700ee 0x215c0008855000e 0x8400f80110036)) (q (w 0x2c403c83108003 0x180403e80670266 0x8400d80010fd6 0x6008801f10ae) (w 0x291405082bd02f9 0x119409d40038bfa 0x1e0c42b800310aa 0x1c008801718d2))) (q (q (w 0x1b3437d808a8007 0xf6431986310132 0x70c421876700c2 0x1f40408855001a) (w 0x31a400187eb0056 0x168425b80010f06 0x7c416884910ae 0x4400b80210036)) (q (w 0x1c6454001800e 0xec41c40018002 0x30b40004003907a 0x2e01888428013) (w 0x15340c380190cad 0xaf418685f703fa 0x147c42181690016 0x19420887eb00ce)))) (q (q (q (w 0x46c039807e8017 0x17d42f885490aba 0xbc01c8595007a 0x3603381330c02) (w 0xf742b782f71421 0x157400a866d0792 0x9540b1850b0a9a 0x18dc3b3887d0e26)) (q (w 0x3a4043834f0c62 0x147c00680b700d6 0x10443f584b70b42 0x3e26e800700ca) (w 0x17dc2fa855f00dd 0x17c3b340158a92 0x3c05b82bd010e 0x137400a8047001a))) (q (q (w 0x12dc2d081330016 0x19420887eb0c02 0xc00488570002 0x2e00380210022) (w 0x222400e83d10541 0x18cc16883ed0652 0x3bc536898d1302 0x1e0c634885508ca)) (w 0x10443f5800b0056 0x440018017000a 0x403280070042 0x980091092)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h16 h27 h28 h36 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4091,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u56 Z1191 56),Z2112,Z3300⟩,⟨(R Z296 u69 69),Z1511,Z2369,Z3577⟩,⟨(R (R Z666 u69 69) u79 79),Z1644,Z2641,Z3791⟩,⟨(R Z1010 u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3956⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1235,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3339⟩,⟨Z405,Z1533,(R u15 Z2391 15),Z3635⟩,⟨Z721,(R u101 (R u65 Z1703 65) 101),(R u36 Z2667 36),Z3858⟩,⟨(R u21 Z1044 21),Z1958,(R u121 Z3037 121),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1328,(R u101 Z2311 101),Z3460⟩,⟨(R u12 Z470 12),(R u15 Z1556 15),Z2435,Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),(R Z2778 u50 50),Z3881⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z3143 121),Z4033⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1447,Z2345,Z3521⟩,⟨(R Z506 u76 76),Z1588,(R u114 Z2580 114),Z3735⟩,⟨Z930,(R (R u36 Z1842 36) u44 44),Z2851,Z3911⟩,⟨(R u21 Z1133 21),(R (R Z2060 u100 100) u120 120),(R Z3209 u122 122),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4097 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 Z1200 56),(R (R Z2138 u44 44) u58 58),Z3318⟩,⟨(R Z323 u5 5),Z1515,Z2373,Z3602⟩,⟨Z671,Z1654,Z2645,Z3820⟩,⟨(R Z1015 u28 28),(R u37 Z1908 37),(R u121 Z2935 121),Z3982⟩⟩,⟨⟨⟨Z61,Z4127,Z61,Z61⟩,(R u57 (R u27 Z1251 27) 57),Z2222,Z3395⟩,⟨(R Z429 u11 11),Z1539,(R u15 Z2398 15),Z3645⟩,⟨(R (R u15 (R Z746 u11 11) 15) u16 16),(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),Z3862⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1338 u122 122),Z2329,Z3491⟩,⟨(R u12 Z474 12),(R u27 Z1560 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3703⟩,⟨Z897,Z1808,Z2799,Z3885⟩,⟨(R u21 Z1083 21),Z2011,Z3158,Z4039⟩⟩,⟨⟨Z179,(R u21 Z1456 21),Z2351,Z3528⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1608,(R (R u114 Z2591 114) u122 122),Z3749⟩,⟨(R u27 Z945 27),(R u37 Z1878 37),(R u56 Z2862 56),Z3916⟩,⟨(R u21 Z1144 21),(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,Z2152,Z3323⟩,⟨(R (R Z352 u69 69) u79 79),Z1519,Z2382,Z3614⟩,⟨Z700,Z1658,(R u56 (R u36 Z2653 36) 56),Z3828⟩,⟨Z1030,(R u101 Z1932 101),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1282 u91 91),(R (R u108 (R (R Z2275 u76 76) u100 100) 108) u124 124),Z3432⟩,⟨(R u65 Z443 65),Z1543,(R u15 Z2402 15),Z3653⟩,⟨Z818,(R u114 Z1758 114),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨(R u85 Z1065 85),Z1983,(R u57 Z3106 57),Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2335,Z3501⟩,⟨Z484,(R u27 (R u15 Z1565 15) 27),(R u108 Z2467 108),Z3713⟩,⟨(R Z908 u50 50),(R Z1813 u100 100),(R u56 Z2812 56),Z3900⟩,⟨(R u85 Z1107 85),(R u36 Z2022 36),(R (R Z3181 u58 58) u64 64),Z4044⟩⟩,⟨⟨Z284,(R u85 Z1493 85),Z2358,Z3564⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2607,Z3760⟩,⟨(R u27 Z956 27),(R u101 Z1890 101),(R (R u56 Z2881 56) u64 64),Z3946⟩,⟨(R u85 Z1166 85),(R u57 Z2080 57),Z3258,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1220,Z2170,Z3330⟩,⟨Z400,Z1527,Z2387,Z3618⟩,⟨Z714,(R u37 (R u1 Z1677 1) 37),(R u36 Z2657 36),Z3832⟩,⟨Z1037,(R u101 Z1937 101),(R u121 Z2943 121),Z4000⟩⟩,⟨⟨⟨Z88,(R Z4138 u124 124),Z88,Z88⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2284 37),Z3437⟩,⟨(R u12 Z460 12),Z1547,Z2416,Z3660⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2753,Z3876⟩,⟨(R u85 Z1073 85),(R u101 Z1988 101),(R u57 Z3118 57),Z4028⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4167,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1431,Z2341,Z3512⟩,⟨Z502,(R u27 Z1571 27),Z2485,Z3719⟩,⟨(R u114 Z924 114),(R u36 Z1825 36),(R u56 Z2816 56),Z3905⟩,⟨Z1128,(R u56 (R u36 Z2030 36) 56),Z3199,Z4049⟩⟩,⟨⟨Z290,Z1503,Z2365,Z3570⟩,⟨(R Z643 u5 5),Z1636,(R Z2616 u59 59),Z3764⟩,⟨Z972,(R u101 Z1895 101),(R (R u56 Z2885 56) u64 64),Z3951⟩,⟨(R u85 Z1171 85),(R u121 Z2100 121),Z3262,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u56 Z1192 56),Z2117,Z3306⟩,⟨(R Z298 u69 69),Z1512,Z2370,Z3578⟩,⟨(R (R Z668 u69 69) u79 79),Z1647,Z2642,Z3792⟩,⟨(R Z1011 u28 28),Z1905,(R u57 Z2927 57),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3341⟩,⟨Z406,Z1536,(R u15 Z2392 15),Z3639⟩,⟨Z723,(R u101 (R u65 Z1704 65) 101),(R u114 Z2677 114),Z3859⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),(R u121 Z3039 121),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4151 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1331,(R u101 Z2317 101),Z3465⟩,⟨(R u12 Z471 12),Z1557,Z2437,Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R u114 Z2796 114),Z3882⟩,⟨(R u21 Z1079 21),(R u101 Z1999 101),(R u121 Z3144 121),Z4035⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1449 21),Z2346,Z3522⟩,⟨(R Z507 u76 76),(R (R Z1600 u79 79) u91 91),(R u114 Z2586 114),Z3742⟩,⟨Z936,(R (R u36 Z1843 36) u44 44),Z2852,Z3912⟩,⟨(R u21 Z1140 21),(R (R Z2062 u100 100) u120 120),(R Z3210 u122 122),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1201 56),(R (R Z2140 u44 44) u58 58),Z3319⟩,⟨Z332,Z1516,Z2374,Z3603⟩,⟨Z678,Z1655,Z2646,Z3823⟩,⟨Z1016,(R u37 Z1910 37),(R u121 Z2936 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4128,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1268 121),(R u108 Z2250 108),Z3401⟩,⟨(R u65 Z434 65),Z1540,Z2399,Z3649⟩,⟨(R (R u15 (R Z747 u11 11) 15) u16 16),(R Z1737 u50 50),(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨(R u85 Z1061 85),(R u37 Z1971 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4019⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4157 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1339 u122 122),Z2330,Z3495⟩,⟨(R u12 Z475 12),(R u15 Z1561 15),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3707⟩,⟨(R Z905 u50 50),Z1809,(R Z2803 u120 120),Z3886⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),Z3178,Z4040⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1475 85),Z2353,Z3545⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R Z1627 u16 16) u28 28),(R (R u114 Z2592 114) u122 122),Z3756⟩,⟨Z946,(R u37 Z1879 37),(R u56 Z2863 56),Z3942⟩,⟨(R u85 Z1156 85),(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64),(R Z4076 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1214,(R u108 Z2154 108),Z3325⟩,⟨Z359,Z1520,Z2383,Z3615⟩,⟨Z702,Z1659,(R u56 Z2654 56),Z3829⟩,⟨Z1033,(R u101 Z1934 101),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,Z2276,Z3433⟩,⟨(R u65 Z449 65),Z1544,Z2411,Z3654⟩,⟨Z819,(R Z1760 u100 100),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R u57 Z3111 57),Z4024⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2336,Z3505⟩,⟨Z491,(R u27 Z1566 27),(R u108 Z2473 108),Z3715⟩,⟨Z920,(R Z1814 u100 100),(R u56 Z2813 56),Z3901⟩,⟨(R u85 Z1109 85),(R u56 (R u36 Z2023 36) 56),(R (R Z3184 u58 58) u64 64),Z4045⟩⟩,⟨⟨Z287,Z1496,Z2359,Z3566⟩,⟨Z618,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2610,Z3761⟩,⟨Z959,(R u101 Z1891 101),(R u56 Z2882 56),Z3947⟩,⟨(R u85 Z1167 85),Z2086,Z3259,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1222,Z2181,Z3331⟩,⟨Z401,Z1529,Z2388,Z3619⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R u56 (R u36 Z2664 36) 56),Z3833⟩,⟨Z1038,(R u101 Z1938 101),(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4139,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2287 37),Z3439⟩,⟨(R u12 Z462 12),Z1550,Z2420,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1772 36),(R u56 Z2767 56),Z3877⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u121 Z3132 121),Z4029⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2342,Z3515⟩,⟨Z503,(R u27 (R u15 Z1572 15) 27),Z2488,Z3721⟩,⟨(R u114 Z925 114),(R u36 Z1831 36),Z2832,Z3907⟩,⟨Z1129,Z2046,(R Z3205 u122 122),Z4065⟩⟩,⟨⟨Z291,Z1504,Z2366,Z3572⟩,⟨Z651,Z1637,(R Z2618 u59 59),Z3784⟩,⟨Z981,(R u101 Z1896 101),(R u57 Z2923 57),Z3952⟩,⟨Z1180,(R u121 Z2102 121),Z3263,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u56 Z1195 56),Z2122,(R (R Z3315 u120 120) u124 124)⟩,⟨Z300,Z1513,Z2371,Z3579⟩,⟨(R Z669 u69 69),Z1650,Z2643,Z3816⟩,⟨(R Z1013 u28 28),(R u37 Z1906 37),(R u57 Z2928 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1242 57),(R u108 Z2201 108),Z3380⟩,⟨(R u1 Z414 1),Z1537,Z2394,Z3641⟩,⟨(R u15 Z740 15),Z1712,(R (R (R Z2698 u100 100) u120 120) u124 124),Z3860⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1336 u122 122),(R u101 Z2322 101),Z3467⟩,⟨(R u12 Z472 12),(R u27 Z1558 27),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z883,Z1785,(R u114 Z2797 114),Z3883⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z3150 121),Z4036⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u21 Z1452 21),Z2348,Z3524⟩,⟨(R Z509 u76 76),(R (R Z1605 u79 79) u91 91),(R (R u114 Z2588 114) u122 122),Z3746⟩,⟨(R u27 Z941 27),(R (R u36 Z1844 36) u44 44),(R Z2855 u120 120),Z3913⟩,⟨(R u21 Z1141 21),(R (R Z2063 u100 100) u120 120),Z3211,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 Z1202 56),(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨Z333,Z1517,Z2375,Z3604⟩,⟨Z689,Z1656,Z2647,Z3825⟩,⟨Z1022,(R u37 Z1911 37),(R u121 Z2937 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R (R u108 (R (R Z2273 u76 76) u100 100) 108) u124 124),Z3408⟩,⟨(R u65 Z437 65),Z1541,(R u15 Z2400 15),Z3651⟩,⟨(R (R u15 (R Z749 u11 11) 15) u16 16),(R u114 Z1755 114),(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1340 u122 122),Z2332,Z3498⟩,⟨Z478,Z1562,(R u108 Z2462 108),Z3708⟩,⟨(R Z906 u50 50),Z1810,Z2806,Z3896⟩,⟨Z1102,(R u56 (R u36 Z2017 36) 56),(R (R Z3179 u58 58) u64 64),Z4041⟩⟩,⟨⟨(R Z271 u5 5),(R u85 Z1481 85),Z2354,Z3550⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R (R u114 Z2593 114) u122 122),Z3758⟩,⟨(R u27 Z953 27),(R u37 (R Z1888 u5 5) 37),(R u56 Z2875 56),Z3943⟩,⟨(R u85 Z1157 85),(R u57 Z2074 57),(R (R Z3234 u59 59) u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1216,(R u108 Z2158 108),Z3327⟩,⟨(R Z375 u16 16),Z1521,Z2385,Z3616⟩,⟨Z703,(R u37 (R u1 Z1666 1) 37),(R u36 Z2655 36),Z3830⟩,⟨Z1035,(R u101 Z1935 101),(R u121 Z2941 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1305,(R u37 Z2278 37),Z3434⟩,⟨(R u65 Z450 65),Z1545,Z2413,Z3656⟩,⟨Z823,Z1765,(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R u85 Z1068 85),(R u101 Z1986 101),(R u57 Z3112 57),Z4025⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4165 u124 124),(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2339,Z3506⟩,⟨Z492,(R u15 Z1569 15),(R u108 Z2474 108),Z3716⟩,⟨(R u114 Z922 114),(R u36 Z1819 36),(R u56 Z2814 56),Z3903⟩,⟨(R u85 Z1111 85),(R u56 Z2025 56),Z3192,(R Z4047 u124 124)⟩⟩,⟨⟨Z288,Z1500,Z2361,Z3568⟩,⟨(R u15 Z622 15),Z1633,Z2613,Z3762⟩,⟨Z968,(R u101 Z1892 101),(R (R u56 Z2883 56) u64 64),Z3948⟩,⟨(R u85 Z1168 85),(R u121 Z2093 121),Z3260,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1225,(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨Z403,Z1530,(R u15 Z2389 15),Z3620⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),(R u56 Z2665 56),Z3835⟩,⟨Z1039,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z4007⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2290 37),Z3445⟩,⟨(R u12 Z463 12),Z1553,Z2425,Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),(R u56 Z2768 56),Z3879⟩,⟨Z1076,(R u101 Z1996 101),(R u121 Z3137 121),(R Z4031 u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2343,Z3517⟩,⟨Z504,(R u15 Z1573 15),(R u121 (R u114 Z2516 114) 121),Z3722⟩,⟨(R u114 Z927 114),(R (R u36 Z1839 36) u44 44),Z2849,Z3908⟩,⟨(R u21 Z1130 21),Z2052,(R Z3206 u122 122),Z4066⟩⟩,⟨⟨Z293,Z1507,Z2367,Z3574⟩,⟨Z654,Z1639,(R Z2619 u59 59),Z3787⟩,⟨(R Z983 u91 91),(R u101 Z1898 101),(R u57 Z2924 57),Z3954⟩,⟨Z1182,(R u121 Z2106 121),Z3293,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 Z1197 56),Z2135,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u15 Z305 15),Z1514,Z2372,Z3598⟩,⟨(R (R Z670 u69 69) u79 79),Z1653,Z2644,Z3817⟩,⟨(R Z1014 u28 28),(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3960⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2205 108),Z3384⟩,⟨(R u1 Z415 1),Z1538,(R u15 Z2395 15),Z3644⟩,⟨(R (R u15 (R Z745 u11 11) 15) u16 16),(R u36 Z1723 36),Z2700,Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1337 u122 122),Z2325,Z3488⟩,⟨(R u12 Z473 12),(R u27 (R u15 Z1559 15) 27),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3680⟩,⟨Z894,Z1791,(R u114 Z2798 114),Z3884⟩,⟨(R u21 Z1081 21),Z2009,Z3155,Z4037⟩⟩,⟨⟨Z173,(R u21 Z1455 21),Z2349,Z3525⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1606,(R (R u114 Z2589 114) u122 122),Z3747⟩,⟨(R u27 Z944 27),(R u37 Z1873 37),(R Z2856 u120 120),(R Z3915 u124 124)⟩,⟨(R u21 Z1142 21),Z2064,Z3231,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1203,(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨Z336,Z1518,Z2380,Z3613⟩,⟨Z690,Z1657,(R u56 Z2652 56),Z3826⟩,⟨Z1028,(R u37 Z1913 37),(R u121 Z2938 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),(R (R u108 (R (R Z2274 u76 76) u100 100) 108) u124 124),Z3417⟩,⟨(R u65 Z441 65),Z1542,(R u15 Z2401 15),Z3652⟩,⟨Z817,Z1756,(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨(R u85 Z1064 85),(R u37 Z1974 37),Z3105,Z4021⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2333,Z3500⟩,⟨Z479,(R u15 Z1563 15),(R u108 Z2466 108),Z3710⟩,⟨(R Z907 u50 50),Z1811,(R u56 Z2811 56),Z3899⟩,⟨(R u85 Z1106 85),(R u56 Z2019 56),(R (R Z3180 u58 58) u64 64),Z4043⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1490 85),Z2356,Z3563⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2594,Z3759⟩,⟨(R u27 Z954 27),(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64),Z3944⟩,⟨(R u85 Z1159 85),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1219,(R Z2168 u122 122),Z3328⟩,⟨(R Z378 u16 16),Z1525,(R u15 Z2386 15),Z3617⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),Z2656,Z3831⟩,⟨Z1036,(R u101 Z1936 101),(R u121 Z2942 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2281 37),Z3436⟩,⟨Z459,Z1546,Z2414,Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R u85 Z1069 85),(R u101 Z1987 101),(R u57 Z3117 57),Z4027⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4166 u124 124),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2340,Z3508⟩,⟨Z495,(R u27 (R u15 Z1570 15) 27),(R u108 Z2478 108),Z3718⟩,⟨Z923,(R u36 Z1822 36),(R u56 Z2815 56),Z3904⟩,⟨(R u85 Z1112 85),(R u56 (R u36 Z2028 36) 56),Z3193,Z4048⟩⟩,⟨⟨Z289,Z1501,Z2362,Z3569⟩,⟨(R u15 Z630 15),Z1634,(R Z2615 u59 59),Z3763⟩,⟨Z969,(R u101 Z1894 101),(R (R u56 Z2884 56) u64 64),Z3950⟩,⟨(R u85 Z1170 85),(R u121 Z2096 121),Z3261,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4121 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1230 u120 120),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3337⟩,⟨Z404,Z1532,Z2390,Z3632⟩,⟨Z720,(R u101 (R u65 Z1698 65) 101),(R u56 (R u36 Z2666 36) 56),Z3854⟩,⟨Z1041,Z1957,(R u121 Z3036 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1326,Z2299,Z3449⟩,⟨Z469,(R u27 Z1554 27),(R Z2434 u79 79),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),(R u56 Z2769 56),Z3880⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z3138 121),Z4032⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2344,Z3519⟩,⟨Z505,Z1583,(R u114 Z2579 114),Z3724⟩,⟨(R u114 Z929 114),(R (R u36 Z1840 36) u44 44),Z2850,Z3909⟩,⟨(R u21 Z1131 21),(R (R Z2058 u100 100) u120 120),(R Z3207 u122 122),Z4068⟩⟩,⟨⟨(R Z294 u69 69),Z1510,Z2368,Z3575⟩,⟨(R (R Z665 u69 69) u79 79),Z1643,Z2639,Z3789⟩,⟨Z989,(R u101 Z1901 101),(R u57 Z2925 57),Z3955⟩,⟨(R u56 Z1189 56),(R u121 Z2109 121),Z3294,Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
