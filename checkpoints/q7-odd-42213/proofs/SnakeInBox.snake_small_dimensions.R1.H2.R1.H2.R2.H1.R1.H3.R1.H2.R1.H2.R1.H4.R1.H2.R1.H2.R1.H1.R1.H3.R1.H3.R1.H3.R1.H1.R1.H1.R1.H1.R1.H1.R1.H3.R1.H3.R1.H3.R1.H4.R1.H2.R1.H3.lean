import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2715265 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218149) (lf 6510321741) (lf 3260783)) (node (lf 95117487743109) (lf 12819325083) (lf 61029808365607) (lf 1335363)) (node (lf 12282159239) (lf 6912794631) (lf 62129856716849) (lf 1597547)) (node (lf 10773132750418740527108) (lf 1712209) (lf 3260675) (lf 10773132750418740527108))) (node (node (lf 1089541) (lf 12819226767) (lf 12913153249393756520526) (lf 117657408552976)) (node (lf 7674638256168252850312) (lf 4094009373) (lf 7584161893) (lf 16644333688)) (node (lf 972865490711134344) (lf 57179302821896) (lf 1007699) (lf 125359358771296)) (node (lf 100617059377319) (lf 123709085556881) (lf 3309861) (lf 100617059377319))) (node (node (lf 1543577607) (lf 3959857203) (lf 9371954918371161194702) (lf 123155503644696)) (node (lf 29139004465157) (lf 17114325175) (lf 1958123) (lf 12080144436)) (node (lf 10403111055) (lf 1925339) (lf 2039929) (lf 136354877866086)) (node (lf 1044931881915957412) (lf 1761367) (lf 3326257) (lf 1044931881915957412))) (node (node (lf 13745036271623) (lf 1499191) (lf 9445746397716005126304) (lf 15033171996)) (node (lf 47832447000599) (lf 811075) (lf 62129856897103) (lf 126456051843126)) (node (lf 6509830161) (lf 1695823) (lf 69827176546366) (lf 6509830161)) (node (lf 1925307) (lf 16711884953) (lf 3178833) (lf 1925307)))) (node (node (node (lf 548883) (lf 3288719399) (lf 12839366271999406604316) (lf 3252619)) (node (lf 9731956871) (lf 4094124061) (lf 495453140528414758) (lf 15033172003)) (node (lf 18143619768341) (lf 127008023109831) (lf 508967238281003056) (lf 16643981379)) (node (lf 95119098552453) (lf 6510223437) (lf 3211529) (lf 95119098552453))) (node (node (lf 2483200005) (lf 62125695688721) (lf 140202833862875) (lf 131951059927056)) (node (lf 1812127763) (lf 1564735) (lf 132506789404841) (lf 12215189558)) (node (lf 12550627475) (lf 630851) (lf 679987) (lf 131956428636256)) (node (lf 127004935774343) (lf 1008921229322190992) (lf 3309863) (lf 127004935774343))) (node (node (lf 4764917767) (lf 92484965266054652776169490) (lf 53332622934096) (lf 15771828248)) (node (lf 10268876947) (lf 4228358177) (lf 7584194637) (lf 125356405981236)) (node (lf 999903581619568782) (lf 6241787981) (lf 1007675) (lf 16643981419)) (node (lf 1044931881915941000) (lf 51682885648454) (lf 3350935) (lf 1044931881915941000))) (node (node (lf 1677860873) (lf 34638307581975) (lf 1876069) (lf 1925148)) (node (lf 10256777027746147745798) (lf 6778626117) (lf 69826438291535) (lf 136351656640566)) (node (lf 123705863905425) (lf 6375989319) (lf 141304358969585) (lf 123705863905425)) (node (lf 4094042157) (lf 6376104027) (lf 3244381) (lf 4094042157)))) (node (node (node (lf 1335429) (lf 3154436111) (lf 1826911) (lf 9663905808)) (node (lf 13892706439) (lf 4094074925) (lf 1908841) (lf 15435874339)) (node (lf 13745371906056) (lf 1035941177349128326) (lf 141303419314353) (lf 123159664394326)) (node (lf 125905424130181) (lf 7584096337) (lf 3293461) (lf 125905424130181))) (node (node (lf 11074084997) (lf 7583703057) (lf 15101321431) (lf 10200834072)) (node (lf 84672462880915) (lf 8523341879) (lf 136905372803241) (lf 15033761888)) (node (lf 51129505521691) (lf 1695949) (lf 2040023) (lf 15301697636)) (node (lf 97318121824421) (lf 6107586579) (lf 3244331) (lf 97318121824421))) (node (node (lf 11208302727) (lf 29140413874196) (lf 141302345490641) (lf 286748)) (node (lf 12147957909) (lf 4161241120) (lf 7315693613) (lf 131953475846196)) (node (lf 18143888220177) (lf 7315628109) (lf 7315628093) (lf 136355548954736)) (node (lf 1433773) (lf 999917878962077846) (lf 3342661) (lf 1433773))) (node (node (lf 92919001325703) (lf 34088551759894) (lf 468429893160960036) (lf 1376291)) (node (lf 118207768879251) (lf 15369609413) (lf 140203907735783) (lf 15033172035)) (node (lf 417827) (lf 7449731087) (lf 141304291852528) (lf 417827)) (node (lf 7315365933) (lf 14967087323) (lf 3293535) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 4058562945784431820814) (lf 69825498701911) (lf 98965710602256)) (node (lf 114908697059465) (lf 499757) (lf 66528037642343) (lf 1925283)) (node (lf 720660063086346376) (lf 7047012361) (lf 9445818464107209818288) (lf 15772336214)) (node (lf 56628540203047) (lf 132506252353743) (lf 3326235) (lf 56628540203047))) (node (node (lf 11074183301) (lf 132503030800529) (lf 14967070935) (lf 100065759117336)) (node (lf 29139004465171) (lf 11732696719070832541742) (lf 909419) (lf 16107503728)) (node (lf 51131384602653) (lf 1695939) (lf 2089143) (lf 139653278580836)) (node (lf 128104984289445) (lf 14765719700) (lf 3178801) (lf 128104984289445))) (node (node (lf 11208417415) (lf 12617949348) (lf 141302345441489) (lf 12214255644)) (node (lf 30238247673875) (lf 1597507) (lf 132507057823917) (lf 13087719478)) (node (lf 53328528777233) (lf 15906480325) (lf 7248511036) (lf 53328528777233)) (node (lf 1433763) (lf 136904298930391) (lf 3244363) (lf 1433763))) (node (node (lf 92919001391241) (lf 4228358203) (lf 1062977070777794724) (lf 12214255651)) (node (lf 100615582834823) (lf 5839118407) (lf 9372022478413690945710) (lf 15435874371)) (node (lf 1351717) (lf 16040730831) (lf 3187075) (lf 1351717)) (node (lf 11879686285) (lf 1810525) (lf 3309933) (lf 11879686285))))) (node (node (node (node (lf 548869) (lf 12684992653) (lf 53332555702301) (lf 3285391)) (node (lf 112709673787525) (lf 104466222637210) (lf 56631493189671) (lf 1597603)) (node (lf 14429642887) (lf 56630687948871) (lf 62129722695729) (lf 1925315)) (node (lf 10773348923200854310916) (lf 6510223439) (lf 3293443) (lf 10773348923200854310916))) (node (node (lf 1409359877) (lf 1450033) (lf 12913288357932669026382) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 12685099188) (lf 8121032805) (lf 17046683683)) (node (lf 972865490711117960) (lf 57179973926920) (lf 1007667) (lf 126458870415456)) (node (lf 96218610196615) (lf 132505178579089) (lf 3326245) (lf 96218610196615))) (node (node (lf 2617319431) (lf 3557187603) (lf 1843297) (lf 125354526933016)) (node (lf 10182728842672787832836) (lf 17114325167) (lf 1941613) (lf 13087703092)) (node (lf 14966513807) (lf 1053962173398220994) (lf 140754200363224) (lf 139653412798566)) (node (lf 8560081976655523119240) (lf 52232641470535) (lf 3227955) (lf 8560081976655523119240))) (node (node (lf 1677795335) (lf 34638307680295) (lf 9445746397715736690848) (lf 15301640220)) (node (lf 47832446984211) (lf 1614019) (lf 62129856897071) (lf 12214689846)) (node (lf 10805780625) (lf 5436465223) (lf 69827176415294) (lf 10805780625)) (node (lf 1053944579064430754) (lf 136904298930329) (lf 3293521) (lf 1053944579064430754)))) (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 15101305051) (lf 3187075)) (node (lf 113809185431687) (lf 499771) (lf 468430992672604198) (lf 15033720928)) (node (lf 13745439023113) (lf 118211393151111) (lf 508967238012370992) (lf 16644595832)) (node (lf 125905692598437) (lf 7583965261) (lf 3178765) (lf 125905692598437))) (node (node (lf 4630814725) (lf 3288702993) (lf 15101321435) (lf 136349106503696)) (node (lf 10134659219) (lf 4228341815) (lf 136904835915945) (lf 1376323)) (node (lf 14698111123) (lf 647235) (lf 67076786634802) (lf 136354475212896)) (node (lf 8486322024707362447522) (lf 1080978823360118928) (lf 3326247) (lf 8486322024707362447522))) (node (node (lf 4765048839) (lf 1482805) (lf 53332622934048) (lf 131951596797976)) (node (lf 12147925139) (lf 4228259873) (lf 7584194605) (lf 126455917625396)) (node (lf 999903581619536014) (lf 7315529805) (lf 8523833435) (lf 16644923512)) (node (lf 385069) (lf 51682885648406) (lf 3178821) (lf 385069))) (node (node (lf 9739988966106397196292) (lf 34088551858214) (lf 59930162274341) (lf 16107044892)) (node (lf 10256777044238822162438) (lf 5167947781) (lf 69826438291503) (lf 139650191573046)) (node (lf 1335331) (lf 7449731143) (lf 141304358969569) (lf 1335331)) (node (lf 7315267629) (lf 8255152219) (lf 3293533) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 53332690034775) (lf 9663963152)) (node (lf 927837190414786694) (lf 4094074909) (lf 62129454243941) (lf 15436374118)) (node (lf 17593863946248) (lf 5436399685) (lf 9445818464107210014928) (lf 125358687682646)) (node (lf 125906229502117) (lf 6510223377) (lf 3326229) (lf 125906229502117))) (node (node (lf 13221568645) (lf 11216124826914795126800) (lf 140202833862863) (lf 10939990040)) (node (lf 1220629) (lf 8523341871) (lf 1117024664621465828) (lf 15436415078)) (node (lf 51129237069845) (lf 1679555) (lf 2039991) (lf 15772450916)) (node (lf 92919941079177) (lf 12470404365078690807826) (lf 3260715) (lf 92919941079177))) (node (node (lf 13355786375) (lf 32988905898004) (lf 123709890961617) (lf 1335324)) (node (lf 12147925125) (lf 34088887386144) (lf 7315497005) (lf 136351522422836)) (node (lf 2214830105) (lf 14027432133) (lf 8188166236) (lf 139654083887216)) (node (lf 1417379) (lf 15101272279) (lf 3293511) (lf 1417379))) (node (node (lf 84122371432581) (lf 12282290327) (lf 486445941139210276) (lf 1376419)) (node (lf 10268893319) (lf 15369543813) (lf 132507192058063) (lf 15033983072)) (node (lf 811043) (lf 4058707078566841466894) (lf 141304291852512) (lf 811043)) (node (lf 3984766962290204639244) (lf 14832853147) (lf 3318163) (lf 3984766962290204639244)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 69825498701903) (lf 100065222246416)) (node (lf 6493974569610265067656) (lf 499741) (lf 7584161895) (lf 16107044899)) (node (lf 7969714099905612644488) (lf 5436383241) (lf 9445818464106941382832) (lf 131955757547606)) (node (lf 56628540137479) (lf 123709085573265) (lf 3178789) (lf 56628540137479))) (node (node (lf 13221666949) (lf 1080961229026328744) (lf 14967038159) (lf 10201096216)) (node (lf 15944596496389) (lf 12819325111) (lf 876643) (lf 16644374648)) (node (lf 51129237020685) (lf 1794255) (lf 1892567) (lf 15435915366)) (node (lf 128104447385737) (lf 14497120404) (lf 3211569) (lf 128104447385737))) (node (node (lf 13355901063) (lf 12617949332) (lf 9445746397716005191888) (lf 548892)) (node (lf 47830433718291) (lf 565315) (lf 1080994218401956012) (lf 117659958689846)) (node (lf 6509830173) (lf 13758931085) (lf 2089087) (lf 6509830173)) (node (lf 1532079) (lf 123709622509721) (lf 3260747) (lf 1532079))) (node (node (lf 756683911430455428) (lf 4501284810151336230938) (lf 127558718357668) (lf 12215148598)) (node (lf 118207768879239) (lf 6912860231) (lf 1974385) (lf 15436636262)) (node (lf 29140078338053) (lf 14027448463) (lf 3195139) (lf 29140078338053)) (node (lf 15906250925) (lf 6510321755) (lf 3342701) (lf 15906250925))))) (node (node (node (node (lf 155655) (lf 15906349229) (lf 6510321693) (lf 3309935)) (node (lf 112711552868493) (lf 1548349) (lf 61029808136231) (lf 14362001443)) (node (lf 14429905047) (lf 56630687883271) (lf 62129722499121) (lf 16107044931)) (node (lf 10773348927598900822020) (lf 7583965263) (lf 3326211) (lf 10773348927598900822020))) (node (node (lf 2483101701) (lf 3288719377) (lf 12913288357382577635406) (lf 126453501706256)) (node (lf 1543675923) (lf 12685099180) (lf 8121098345) (lf 17046986878)) (node (lf 1269787) (lf 57179973910536) (lf 811091) (lf 15033262176)) (node (lf 100616656707719) (lf 132506252353681) (lf 3211559) (lf 100616656707719))) (node (node (lf 4764803079) (lf 3959873587) (lf 53332690051153) (lf 126454038577176)) (node (lf 10182836931262867980292) (lf 1144019321196298414) (lf 7584194661) (lf 117659824472116)) (node (lf 999887088542466190) (lf 1679437) (lf 1040507) (lf 16107044971)) (node (lf 1044928033423917192) (lf 52232641470487) (lf 3211583) (lf 1044928033423917192))) (node (node (lf 13745036271621) (lf 34638307680279) (lf 9445746396616225063072) (lf 15435874332)) (node (lf 47832446984199) (lf 1630403) (lf 69826572574799) (lf 15772074038)) (node (lf 15100813465) (lf 6376005711) (lf 69826371108926) (lf 15100813465)) (node (lf 1417261) (lf 1117015867454570648) (lf 3277139) (lf 1417261)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 15101305037) (lf 3219847)) (node (lf 11745239183) (lf 4094124085) (lf 495453140528185382) (lf 15301640227)) (node (lf 18143619751945) (lf 127008023044231) (lf 508966138500743216) (lf 17046683715)) (node (lf 99517145063557) (lf 62128917192781) (lf 3178773) (lf 99517145063557))) (node (node (lf 9463472261) (lf 7583703085) (lf 123710025162959) (lf 139647641436176)) (node (lf 10403094675) (lf 8523341883) (lf 132506789388457) (lf 1597608)) (node (lf 14698373275) (lf 745539) (lf 2089209) (lf 139653010145376)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 3162411) (lf 8486285992611741450374))) (node (node (lf 9597689991) (lf 32988906012708) (lf 53332622835744) (lf 136349643374616)) (node (lf 99516071190661) (lf 4094042145) (lf 62129722466349) (lf 12080472116)) (node (lf 999903581216882830) (lf 6241755205) (lf 8523833403) (lf 17046683755)) (node (lf 483375) (lf 47834259308566) (lf 3227973) (lf 483375))) (node (node (lf 84122371432583) (lf 34088551858198) (lf 486445941139456068) (lf 16643981340)) (node (lf 10268893331) (lf 6778560517) (lf 110620845065368920025317422) (lf 14362001475)) (node (lf 303139) (lf 5302181903) (lf 141304358904033) (lf 303139)) (node (lf 4094009381) (lf 6376087635) (lf 3342685) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 69825498701915) (lf 10939924496)) (node (lf 1187857) (lf 499765) (lf 66527500755045) (lf 1925155)) (node (lf 17593863929864) (lf 4765294601) (lf 9445818464107210014896) (lf 126458199326806)) (node (lf 125906229436549) (lf 7583965201) (lf 3211543) (lf 125906229436549))) (node (node (lf 10000375941) (lf 132503030849705) (lf 15101321423) (lf 11275534360)) (node (lf 15944596496403) (lf 69823216705591) (lf 1925227) (lf 1376363)) (node (lf 33537319477269) (lf 1794253) (lf 2089191) (lf 131956697071716)) (node (lf 128104984289447) (lf 14564237461) (lf 3309867) (lf 128104984289447))) (node (node (lf 11208351879) (lf 103915996881045) (lf 141302345474257) (lf 1376284)) (node (lf 810731505810817156) (lf 4161142816) (lf 110016382146554406048989228) (lf 139650057355316)) (node (lf 53328528777241) (lf 14832771277) (lf 8188166204) (lf 139654620758136)) (node (lf 1532077) (lf 16711885015) (lf 3162443) (lf 1532077))) (node (node (lf 92918464454789) (lf 104465886920854) (lf 129757943210180) (lf 12080021539)) (node (lf 12282175639) (lf 1026932878448541828) (lf 140203907735759) (lf 15301640259)) (node (lf 1351843) (lf 14027448519) (lf 141303889133792) (lf 1351843)) (node (lf 11879686309) (lf 14967070875) (lf 3342687) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 69825364451415) (lf 9664225296)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 8121032807) (lf 16107462768)) (node (lf 972865490711134356) (lf 57179973926980) (lf 9445818463007429755056) (lf 136353804124246)) (node (lf 10846928735012479320070) (lf 132505178595473) (lf 3195173) (lf 10846928735012479320070))) (node (node (lf 13221798021) (lf 1080961229026328720) (lf 17114587351) (lf 13087473688)) (node (lf 29139004497941) (lf 17114325179) (lf 1007723) (lf 17047027838)) (node (lf 51131384569877) (lf 1925327) (lf 1892535) (lf 15772467302)) (node (lf 128104984289417) (lf 14765555860) (lf 3244337) (lf 128104984289417))) (node (node (lf 7305658333200028598407) (lf 12148048020) (lf 8302034753247350751392) (lf 1597468)) (node (lf 30238247673863) (lf 581699) (lf 1957999) (lf 123157516910646)) (node (lf 2214797329) (lf 15906611405) (lf 69826438225983) (lf 2214797329)) (node (lf 1925295) (lf 16711950553) (lf 3293515) (lf 1925295))) (node (node (lf 1155085) (lf 12819341499) (lf 129757741613220) (lf 548899)) (node (lf 118209782161559) (lf 6912925767) (lf 62129856946257) (lf 876611)) (node (lf 55528894341157) (lf 13893165199) (lf 3227907) (lf 55528894341157)) (node (lf 12684992677) (lf 53332555816989) (lf 3211631) (lf 12684992677))))) (node (node (node (node (lf 548871) (lf 8707709976289488437388) (lf 6241755165) (lf 3342703)) (node (lf 112161729912964) (lf 4094124085) (lf 495453140528414790) (lf 14362632278)) (node (lf 1253401) (lf 98531217821735768159698950) (lf 508967238281003088) (lf 16107724912)) (node (lf 99517413531813) (lf 62128917192783) (lf 3350935) (lf 99517413531813))) (node (node (lf 4630585349) (lf 7583703087) (lf 123710025195735) (lf 15771762704)) (node (lf 5570207763) (lf 12685050028) (lf 128108608659625) (lf 12080971828)) (node (lf 1270064574820999186) (lf 647245) (lf 811059) (lf 15772418144)) (node (lf 127005875314855) (lf 1080987069898670284) (lf 3227943) (lf 127005875314855))) (node (node (lf 2617434119) (lf 3691405331) (lf 53332690051105) (lf 10201423896)) (node (lf 99516071190675) (lf 4228358193) (lf 62129722662989) (lf 123157382692916)) (node (lf 999903581619568790) (lf 5436448837) (lf 1007707) (lf 16108052592)) (node (lf 1044931881915957384) (lf 52232641372183) (lf 3277119) (lf 1044931881915957384))) (node (node (lf 1677795333) (lf 30239992635415) (lf 6913040483) (lf 876572)) (node (lf 10256632912558071889926) (lf 1613893) (lf 69826572574767) (lf 131953610063926)) (node (lf 15100813457) (lf 7449747535) (lf 1153061708313116862) (lf 15100813457)) (node (lf 3288703013) (lf 1794139) (lf 3178845) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 123160135155916) (lf 83572547584016)) (node (lf 13892722831) (lf 4094124061) (lf 1071984270166769830) (lf 15302156388)) (node (lf 17593863946260) (lf 963883583311200390) (lf 141303419347121) (lf 17047249022)) (node (lf 125906229469349) (lf 53331750395921) (lf 3277077) (lf 125906229469349))) (node (node (lf 10000343173) (lf 62125695672337) (lf 140202833862871) (lf 10200776728)) (node (lf 10403111059) (lf 4228309039) (lf 136904835899561) (lf 14362673238)) (node (lf 119859250946194) (lf 12175328519692063703106) (lf 2040039) (lf 126459138850916)) (node (lf 8486322024707295297670) (lf 5839151123) (lf 3195179) (lf 8486322024707295297670))) (node (node (lf 10134560903) (lf 32988906012692) (lf 53332488618016) (lf 139648178307096)) (node (lf 10268876933) (lf 4161241136) (lf 7315693645) (lf 15772057652)) (node (lf 1318945) (lf 7315497029) (lf 8255152189) (lf 17047576702)) (node (lf 10994736881380318609442) (lf 51682885550102) (lf 3293509) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 30239925518358) (lf 486445941139456036) (lf 17046683676)) (node (lf 100615582834835) (lf 11953940561512599404548) (lf 110621361578709332567638062) (lf 14362894422)) (node (lf 319523) (lf 7449862223) (lf 141303956250849) (lf 319523)) (node (lf 7315234853) (lf 8255168603) (lf 3211615) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 53332690001999) (lf 11275468816)) (node (lf 44533509398541) (lf 4094009373) (lf 7047274597) (lf 1335403)) (node (lf 119307280507017) (lf 5436399625) (lf 8892402629997261095088) (lf 14362173526)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 3277079) (lf 1368103))) (node (node (lf 13221601413) (lf 132503030833321) (lf 17114603743) (lf 98966247473176)) (node (lf 29138736029715) (lf 69823216672815) (lf 893035) (lf 1925288)) (node (lf 51129505521685) (lf 1925325) (lf 2089175) (lf 136354743648356)) (node (lf 97318121808009) (lf 14765719748) (lf 3326251) (lf 97318121808009))) (node (node (lf 13355835527) (lf 103366241058964) (lf 123709890896033) (lf 12080021532)) (node (lf 1237015) (lf 4026925088) (lf 132507057823949) (lf 12214362166)) (node (lf 2214830097) (lf 14832738501) (lf 8188035132) (lf 2214830097)) (node (lf 1925293) (lf 14564384921) (lf 3195211) (lf 1925293))) (node (node (lf 92919001325701) (lf 1531963) (lf 129757943210148) (lf 12080930868)) (node (lf 14429659287) (lf 1630279) (lf 140203907735727) (lf 15302418532)) (node (lf 1368227) (lf 14966989007) (lf 3162371) (lf 1368227)) (node (lf 12685025453) (lf 122060556427418) (lf 3178861) (lf 12685025453)))) (node (node (node (lf 873787397950718084) (lf 11745419407) (lf 69825364418639) (lf 13087408144)) (node (lf 7674638256168252850316) (lf 4094074909) (lf 66528037642341) (lf 16643981347)) (node (lf 972861642219094152) (lf 43985163288584) (lf 1007715) (lf 139652339056726)) (node (lf 10847144907794593103878) (lf 132506252353741) (lf 3227941) (lf 10847144907794593103878))) (node (node (lf 1105927) (lf 3691421747) (lf 17114587343) (lf 117657945423896)) (node (lf 29138736029701) (lf 12819292335) (lf 1941739) (lf 100067638165556)) (node (lf 3394471143134332141580) (lf 1794243) (lf 1761463) (lf 131956831289446)) (node (lf 792726454291169416) (lf 120960776175764) (lf 3309873) (lf 792726454291169416))) (node (node (lf 1122313) (lf 103366241058964) (lf 9445746397716005191840) (lf 14362001436)) (node (lf 47830433718279) (lf 680003) (lf 69826572574823) (lf 125356540198966)) (node (lf 6509830169) (lf 14832738445) (lf 69827176546398) (lf 6509830169)) (node (lf 1532067) (lf 15101272217) (lf 3342667) (lf 1532067))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 1892455) (lf 1597475)) (node (lf 12282159251) (lf 5839052807) (lf 62129856946225) (lf 1925187)) (node (lf 55528894275589) (lf 8781650092566125265038) (lf 3252619) (lf 55528894275589)) (node (lf 11611185293) (lf 6241869853) (lf 3244399) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x158a3abc2fd0791 0x14842b147598a8a 0x1d76200844a8eb7 0x15dc2bc859b0305) (w 0x384087475f8016 0x1d8e26f85608ec3 0x9b23b2c0690225 0x14a41e547678a46)) (q (w 0x1dae11f826c8ed3 0x1db614980bd049d 0x121a3b7c1650241 0x3441dc477188ce) (w 0x1dd630685d68ee7 0x1b523bbc3df0d61 0x1dee36287798a6e 0xf223bec4990a15))) (q (q (w 0x15142af477f8a4a 0x1e0e290855e8f03 0x15142b047858792 0x63c39981e28f0f) (w 0x158a3c4c175030e 0x1e362a2878b8562 0x39a3c7c1a900b9 0x34432b45958b2a)) (q (w 0x1e4e11f82508f23 0x84610a821104d5 0x1c7a10ac2a905a9 0x1b523cac52d0a62) (w 0x17cc2ee479781a2 0x1e660e7832f0b6a 0x1e123cdc0cb04b5 0x16da1b6c36d06e2)))) (q (q (q (w 0x9d21b8c1cf0b0e 0x149c23845b7834a 0x1e760fa81e28f0b 0x1c2e350870b003d) (w 0x1e7e325849f0c85 0xf423d0c2b105a9 0x35c3b747a38862 0x1e9e2a585628f4b)) (q (w 0x118a2dac5b5039d 0x19ea3d4c165086e 0xa7c2ab47ab8a7e 0x13142ac47ad880a) (w 0x1ec62a285568f5f 0x1ec23d9c2b104d5 0x182c2d647b5852a 0x30c0e7858d0f6f))) (q (q (w 0x73c3db858a8f73 0xa7c126407f80fe 0xcbc3ba85fc8b17 0xc723ddc4ed0f6f) (w 0x148c3c547bd85ce 0x16c4304857c8f7f 0x80426d47c18016 0x113a100c47508f6)) (q (w 0xa542aa47c3880a 0x1f1e11f824c8f8b 0xf223e4c51f08dd 0x149c13547cb8832) (w 0x1f3e11f826a8f9b 0x52c0a282810589 0x16162c385848fa3 0x1f3a2c3c5450aa5))))) (q (q (q (q (w 0xe4422647d38562 0x1f5e0af844a8fab 0x1b9a187c2e5061d 0x113a3ecc6df098a) (w 0x1f760af87db8722 0xb5a3efc0e104e1 0x3841e747e1852a 0x15523f2c4190fc7)) (q (w 0x88c16b47e78996 0x1fae27f85548fd3 0x2a3f6c381089d 0x181a2bec57f0afa) (w 0xd3c2a9457f86e2 0x1fc60aa86568fdf 0x158a3f9c4c50aa5 0x1f040e747f58836))) (q (q (w 0x1fde291824e8f83 0x73a3fcc3910639 0x147c23645b18b62 0x17662ec832e8ff7) (w 0x18b23fec155089d 0x14842ab47ff8726 0x200e11882d49003 0x722402c1fd04b5)) (q (w 0x185a403c05f0446 0x148c2b1480980d2 0x203603381149017 0x15de2bc85770015) (w 0xf3a2bcc0e10799 0x15143f9480f81ae 0x35c059810e9023 0x13b4156857e9027)))) (q (q (q (w 0x15fe2af8563042e 0xee240ac23f04dd 0xc7a40bc0b307f2 0x57c3ea481985ce) (w 0x2076294826e9037 0xbcc23d481f879a 0x208e29483cc9043 0x45240fc0e1103d)) (q (w 0xaa41684825817e 0x20a611882d6904f 0x93c415c5230aad 0xe443e18658905b) (w 0x20c614a824e905f 0x1014415c82b0ed9 0xa7c1274833852a 0x20de11f876c906b))) (q (q (w 0x195241cc4190891 0xefa41dc5450f5a 0x106435e483d85e6 0x1064225483f8d5e) (w 0x210e03c80a09083 0x1552422c0ad0289 0x17ba423c4cb053a 0x10943bac32f0eea)) (q (w 0x212606b83cc884b 0xf2210fc21f0125 0x584227484b8a42 0x213e0ad8656909b) (w 0x1f6a0fec1fd0549 0x214e0ad8851880a 0x210a42ac4c30ab1 0x58c31648438472)))))) (q (q (q (q (q (w 0xa8c0ea82a690af 0x10140ac844a8547 0x21661f18542854f 0x1ce242dc3dd0a85) (w 0xd6423b485d88ee 0xdd422e485f88f6 0x218e0a9876090c3 0xa6c432c15305ad)) (q (w 0xf34292848690cf 0x21ae1ca832290d3 0x1222436c4df0abd 0x13ac3cc486f88ce) (w 0x1494245487189d2 0x21d626f886e90e7 0x121a43bc4df0911 0xe6423148798a3e))) (q (q (w 0xe64216846290f7 0x21fe262855490fb 0x11ca440c2a90eb1 0xbc08e4883898a) (w 0x9f40fe48858242 0xf320fec25d04b6 0xbf41e7488790e6 0x222e17b848a9113)) (q (w 0x1ee043809f00f5 0x1e72446c2fd0799 0x3441dd479d843a 0x16162c2800a911f) (w 0xa92448c2fd0919 0x65412e41db83b6 0x2016402825c9127 0x122a44ac4df0a11)))) (q (q (q (w 0x226617e889788ce 0x48c44dc0330775 0xa6c32c489d819e 0x228614d8664913f) (w 0x6aa10fc055043d 0x130427c41ab82ee 0xc46172831089f3 0x6ba17ac2e305e9)) (q (w 0x5dc0d641af82ee 0x136e25f84da835b 0x1e72451c3d7111d 0x12dc26a479d82ea) (w 0x6760b7819c89ab 0x9220cfc16f033d 0xb7c1d9424982e2 0xbbe16d82ee8767))) (q (q (w 0x602183c2dd060d 0x12e4277418182da 0x13b625c84ec89df 0x6120c1c16d0305) (w 0x125c44c418582da 0x21d624988749133 0x21c21b6c41f06d9 0x5b43af48718972)) (q (w 0x160e2c1800a8ebf 0x2a2bdc57b0015 0x16b40e7400b8b02 0x16b62d781ce8b03) (w 0x9220e7c5b3039d 0x175419742498b86 0x16ce2eb832e8b5f 0xcba2e1c5db065d))))) (q (q (q (q (w 0x177c19745d58bba 0xece2f283b2865f 0x16ba2c0c60b0b01 0x18342ce45af8c16) (w 0x15ee306857a8b3b 0x16ca2d6c60d0b59 0x18242cf45b38c1a 0x169e30485a68b3f)) (q (w 0x9222e6c6090b99 0x180c30042498c12 0x2e301800a8baf 0x170a0e7c603039d) (w 0x17cc2c845c38c06 0x173e2f985ce8b23 0x178a2e9c5f30ba5 0x17cc2f545db8be6))) (q (q (w 0x177e2f985f08bbb 0x17522c1c5f30b05 0x17242d145d58be6 0x16662e485988b47) (w 0x164a2d5c5c90b55 0x17242e045938b92 0x1726381801e8b83 0x7a19cc339003d)) (q (w 0x19fc00f42e385c6 0x1796380801e8bc7 0x7a16cc2d9003d 0xccc00f42e585ca) (w 0xcfe19f801e8667 0x7a2f5c6ad003d 0x1c3c00f45f18dee 0x1806383801e8be7)))) (q (q (q (w 0x7a301c6ef003d 0x1bec00f46098db2 0x183631e801e8c17 0x7a31ec6f3003d) (w 0x187c00f467f8d86 0x7e32e801e8c3f 0xd0a00ec01d0685 0x4c1a1465d8d06)) (q (w 0x6600c83428027 0x17221a1c6990cb9 0x5ac2f145c98d32 0x179634b85e48bc7) (w 0x17aa16cc68105b1 0x1a3c2f845eb8ce6 0x17ce35285f28be3 0x180a300c69d0c01))) (q (q (w 0x19ec30446038d0e 0x182e349860a8c13 0x18f2306c6330c19 0x19dc33f463d8d16) (w 0x185630a861e8cbb 0x1f0200fc653003d 0x1c2a30fc2430482 0x1d2c0098019003a)) (q (w 0x1a0e0c7825c8cff 0x1a6621484330031 0x93a356c2a504b5 0xb9c1dd46c3847e) (w 0x32406785ea8db3 0x1bce17e86ca8ddf 0xf3c1d782ff0af9 0x137c36546f78796))))))) (q (q (q (q (q (q (w 0x63412e46fb8da2 0x1c0e25187388e03 0x1cfa383c4a30dbd 0x195a387c495093e) (w 0x1972452c2950536 0x962453c0f901de 0x147c2a948a98072 0x3642be48ab88de)) (q (w 0x1e9e20a87a6915b 0xe1e1c3838d065d 0x165a054c0a9024d 0x9b2075c0eb0016) (w 0x22be06c8127848e 0x9b2458c4150895 0x2c2c748b38a52 0xff61fe88b0916b))) (q (q (w 0xb621adc35b010d 0xee2458c0cb01a6 0x2d42c148b781a6 0x22ee26f84869173) (w 0x148c13548bd88ce 0x4c00c85f2917f 0x11bc39c48c18e9e 0x5cc237868c9187)) (q (w 0x37445648c582da 0x1bd4262846c915b 0x1552463c2db05c2 0x21fa464c4b7097a) (w 0x12f42a948cb8a8a 0x233e122852a919b 0xa3c468c5490aad 0x82c106856091a7)))) (q (q (q (w 0x235e059811491ab 0x82c10488bf11a9 0x23662c085b8917f 0x11ba46dc5af0bc1) (w 0x82413848dd8976 0x12dc46648df8416 0x23860f48558919b 0x154a471c28b11a1)) (q (w 0x239626783470ff6 0x122a45ac8b50189 0x82443748e78092 0x119c23748e9841a) (w 0xda41b7848691d7 0x239e02388e691db 0x11b2477c57d0b79 0xe0c2ec48f188ce))) (q (q (w 0xd341a8847291e7 0x12f425c855e88e7 0xab42a6856291eb 0x23e623388e691ef) (w 0x106c22683670abd 0x237625b88dc91f7 0x23f626881e90aa9 0x155247fc2ad05a1)) (q (w 0xf417147fb8ff6 0x240e1c983249203 0x23f626887c911f9 0x4c00e80190be1) (w 0x23860f588e0920b 0x2402483c2e70779 0x15342b0490182ea 0xeec1ab840e9213))))) (q (q (q (q (w 0x13cc184837e9217 0xc2621d808f073a 0xdfe2ea85f909a9 0x23fa279c60709d9) (w 0xacc16a48ff8516 0x4c00c8602921b 0xae2487c719003a 0x23dc3cc45c78b8e)) (q (w 0x1efe3df826c9223 0xbd2489c2ed0641 0x24561dc83bb06ae 0x103a48bc00f0196) (w 0x101422549198676 0x101414d85569237 0x106c20a85d4923b 0x106c20a85d8923f))) (q (q (w 0x1d3c00e88c09243 0x248e1ea83b89183 0x113a21ec43d0e19 0xe4c226438f871e) (w 0x249e069801e924b 0x249a494c29905ad 0xac43df49278196 0x22a6454825a8f7f)) (q (w 0x26a495c5450ec5 0x1a4481409b8112 0x24be2d18180925b 0x532498c0630225) (w 0x23a416a414d825e 0xba4267846c9267 0xb7416d831c926b 0x24e6476844c926f)))) (q (q (q (w 0x17e249dc2fb0639 0x2364119493d8b9e 0x24fe02f81c291b3 0x2506157819904d5) (w 0x121a4a1c19b04dd 0x24e44a2c36706c6 0x251e2fe84ee9273 0xb6050802d013d)) (q (w 0x252625484f10a2d 0x15ca4a5c22b05ad 0x6024a6c4430a6e 0x55448d494f83de) (w 0x254e06b827492a3 0x51c0a282210125 0x255626f87808443 0x7e401a835f010d))) (q (q (w 0x142201ac09d0142 0x3cc2f5435f898a 0x13143fd495781da 0x150a4adc29512b3) (w 0x3cc090495d8ad2 0x121a4afc06d02c6 0x1aca4b0c4e105f6 0x13c0914963893a)) (q (w 0x3dc08e4965823a 0x21ce439875692cf 0xaa406b8275032e 0x12744b4c7591112) (w 0x64c23b496b85fa 0x129435c496d89b2 0x25c614d87b092df 0x14324b9c3810a31)))))) (q (q (q (q (q (w 0x25de26289758722 0xbe41b6c36d06e5 0x124c237437389ca 0x104c225497988ce) (w 0x10043ed497b87f6 0xa6447082d68fb7 0x25fe034861c92fb 0xb741c083a5063e)) (q (w 0x25fc089431f85b6 0xb7c16e857892ff 0x1bd424f88c69303 0x260e2a2852a918f) (w 0x26161db803b0771 0x1bb24c3c15f021d 0x2b416c49899302 0x263625886aa9317))) (q (q (w 0x14aa3f5c7eb0ac1 0x263e17082df047e 0x13dc2b349918a8a 0x262e067898a89ef) (w 0x1dca4c9c0cd05b1 0xf4c4c4499587be 0x2b401d80d4932f 0x26661f983b9076e)) (q (w 0xb6c16e84a50ff1 0x266e0ad865a8ff3 0xb8416d849f08d9 0xe042528936933b) (w 0x26860b3845c933f 0xfcc4d1c98b0771 0x269e0ab865a934b 0x26724d4c3a508c1)))) (q (q (q (w 0x22dc4cc49ab898a 0x1b5c1f9863b132e 0x26924ccc12b05b2 0x1fa4ccc99907be) (w 0xb5c157807f812e 0x4fc471897d05a2 0x196c202829b089e 0x19f44cc86f11336)) (q (w 0x1b5c19480030dfa 0x1fc16b4097824a 0xa6c227813f12fa 0x1bf433e840502b6) (w 0x49432d83290006 0x1c1203fc2ab055e 0xb7442449998ff2 0x63c12b484985be))) (q (q (w 0xb7c16e87ca934b 0x238410487b8935b 0x93c2a4815b088e 0x1f3c29582d1059e) (w 0x19f416f823f052a 0xb8400480030dfa 0xb4414d865a8f73 0x1fe36b807f1336)) (q (w 0xf6c4d148e18de2 0x218621688609337 0x268e16f82dd0799 0x262c1df80330235) (w 0x5944d180d707be 0x266e470899b0dda 0xb6405683df0771 0x159a4cdc8e11336))))) (q (q (q (q (w 0xb624d7c4f50866 0xe644d8c01d0026 0x26d637f83551367 0x196a3d4c56d0f51) (w 0x1c341fc89b792e2 0x266c1ef89b50f52 0x48a4cdc09711c2 0xbcc1dd49b58062)) (q (w 0xc824ddc2d91373 0x59408d89bd80be 0x1bd44dd80af094a 0xf7c16d82dd1356) (w 0x262c4cd870511c2 0x23861bd814a815f 0x26ca4cdc5370e19 0x2b44c949ab873e))) (q (q (w 0x26ce21b85669327 0x26ee27a843f0acd 0x60a4dfc29f0d85 0xac44cd49c18b3e) (w 0x196c0a9829b05a2 0x270e31d89810dda 0x96a057c6d7015e 0xa4c16849c59162)) (q (w 0x272615882ce938f 0x4524e5c3d91311 0x1e408c49cd80d2 0xac416849cf82c6) (w 0xd5e1ab83ba93a3 0x248e49183d51215 0xee21abc3570771 0x248c4c4490b9216)))) (q (q (q (w 0x196c41b86c11162 0x262c1f0890a9247 0x28a485c9230c76 0x242c36b49238472) (w 0x25e0578709012e 0x121a485c29505a1 0x26aa4c5c6f909ba 0xf2437649ab8dfe)) (q (w 0xb7c16e84110862 0x27564d186ec93a7 0x4744ebc0d701ee 0x2644360899302ca) (w 0x26461f1852d0e1a 0x150a4c9c78d0e19 0x264436b498d931a 0x25e04b80af0e12))) (q (q (w 0x26044c8c5310dd9 0xe041fc845c93b3 0x25c4ec863a93b7 0x25e36b80af0e12) (w 0x1c32057c2b10ec5 0x1e3421e49d98a5a 0x260431d443d8822 0x277e37883e313bb)) (q (w 0xf224d6c9ad0de1 0x2ba4f0c2df05ba 0x1c3438280af8a8a 0x116a4f1c56b0ade) (w 0xe7c00c49e5886a 0x117c23283f506ee 0x594079814a93cf 0x53c0b3897e93d3)))))))) (q (q (q (q (q (q (q (w 0xa044f489dc92ff 0x6409784350122 0x5437f83f3081a 0x255438649dd8de2) (w 0x279c20884370e0a 0x260431d816508be 0x1bc44f189dd0dfe 0x25c37686f913be)) (q (w 0x277629786d70a62 0xb7c16e87cb13b1 0x27764ee85310dda 0xeea4efc4190f19) (w 0x93a4f1c24f0166 0x22430e49e78166 0xb5c15482310296 0x1c435549e985a2))) (q (q (w 0x18744d382d093d7 0x117414d8571074a 0xac40b2865b08be 0x269e1f983f50ab6) (w 0x11742b6899f0e09 0xfd41f9816508be 0xf7c38489a70e1a 0x267e0a982d087eb)) (q (w 0xfd44e149a78536 0x99c4bf845c87eb 0x24dc245840d0702 0x1be424e80190a56) (w 0x1c3429d830b0a8a 0xb741e9853707a2 0x10c417082df0dfe 0x1294382497f8206)))) (q (q (q (w 0xe0418f89c3926e 0x127429d86f8863f 0x26044bf86ec93db 0x35c07d89d492ff) (w 0x1b0445286c293ab 0x27ac08d80b301a2 0x25fc31d816513aa 0xfd44bf863b07be)) (q (w 0x1b5c04b89dd0e12 0x196a03fc07f0de2 0x265c36b4097853e 0xfd41ef863a87eb) (w 0x1aac068868287eb 0x1a446b83b892ff 0x18ec0a781670c3a 0x264a46bc3f512fe))) (q (q (w 0x117423284110ada 0x265e00c89aa9327 0x18ea18fc31f1325 0x1b5c46b831f0ee6) (w 0x12b4355431f87ea 0x10be217845a91af 0x15e44d5c1650c75 0x26aa4eac2df05ba)) (q (w 0x16842ed839700d2 0x60422183290656 0xc840f783811326 0x128c238846d126e) (w 0xc16e831f0dea 0xfd436b82e105b6 0x266a001c4fb0496 0x196c14d831f8f62))))) (q (q (q (q (w 0xc1fc89d50dda 0x644d843298dae 0x26ae0ab82d69327 0xd541cc86ff132d) (w 0x15b44db870c932f 0x10f437649b187f2 0x104416f82dd0792 0x26c4205899708c6)) (q (w 0xc1fa86d70652 0xca637f89928007 0xfe418f82851349 0x231c37686ab0772) (w 0x1c141fa86d71302 0x5a4091431f8006 0xc841ca805f0c3a 0x129416d82dd126e))) (q (q (w 0x18ec001870507ea 0x17c08d431f863e 0xb6c16e8320918f 0x59c08189e89327) (w 0x187414d8153087a 0x26044c986ed00d2 0x22c431d865b094a 0xc382831f01a2)) (q (w 0x10a41fb40038dae 0xdec04c8220863f 0x275c0a2811b009a 0x18ec0b289d308ba) (w 0xa4c12780b3017a 0x196c11f83f500fe 0x13636b80030d82 0x2661c089971385)))) (q (q (q (w 0x129406b88c71325 0x1c1429b86ed1346 0x59404c84630ada 0x2cc05e84330c76) (w 0xa7c2a2824f0e1a 0x134205840d0652 0x8fc1fa865b131e 0xe00186c10dae)) (q (w 0x13617082df1305 0x1f9a04cc16508b9 0x22ec37c42218532 0x1244296852f0e1a) (w 0xc38482e105ba 0xfd6158826c8653 0x1f9e070843d847e 0xc38483290a85))) (q (q (w 0x8c41ca850a8653 0xca44c687049163 0x136a194c0030e12 0x1d8c3824205840a) (w 0x14bc37c48c78a8a 0x15bc38682b1118e 0x1c2436b83290ad6 0x272c36b43298006)) (q (w 0x1c2419483e30c76 0xca64d680038006 0x2762463c2950499 0x2362194c9910652) (w 0x44c034855503d6 0xb4416b82af04ca 0x148c12289c5050a 0x57c27d86fd0cfa)))))) (q (q (q (q (q (w 0x99636b80030de2 0x14ac4c1c5451335 0x23624c6c2e105be 0x263233ec6fd0cfa) (w 0x128c238426584ca 0xb6c0c786f511b3 0x5e4194870905c2 0x12a44c5498d8d56)) (q (w 0x8e44a6851d0a32 0x24b426183810c3a 0x1bd4251846d126e 0x1bc417082db05ba) (w 0x262e19487090006 0x65c0d4848b0df1 0x17c30e82390386 0x235c4f68993125a))) (q (q (w 0xb8416d82dd1316 0xc37883290e12 0x2624355898d04ca 0x260c4c742658dae) (w 0x99436089810dda 0xc37889990dae 0xb42132c3290e12 0xaa43dc48d782b6)) (q (w 0x260e29b86ec8f73 0x1bc227ac4f50a35 0x99436b80030f72 0x9940b1863a8a37) (w 0x1c403b82d88f73 0xca425187089313 0x262c34186f49317 0x1aac132863b01a2)))) (q (q (q (w 0x9944bf863a9317 0x11c40bc825c92ff 0x18ec06882e105b6 0x262c4bf86f504ca) (w 0x2cc04b86c292ff 0x25e36b897f0d82 0x46c06b89a31305 0x17c1c9861d0f72)) (q (w 0xb6c16e8993063a 0x13438682650c76 0x1b0400186f1047e 0x25e04b86d712fe) (w 0x10443dc851b028d 0x268c1e4861d01ae 0xf5c49b86ed0726 0x1fc16f82dd012e))) (q (q (w 0x25fc36082650c76 0x1c32001c0030de2 0x263c37c85450a6a 0x1b5c4bf86c1093a) (w 0xe00183290e12 0x2624355407f8a7e 0x1f2c29c870c812f 0x1bb400182df05ba)) (q (w 0x34412e426580fe 0x99613286f085b7 0x1dba194c0c9012d 0x99403f86ed1092) (w 0x594194811c80ff 0x25a132c07f04ca 0xc03f826501de 0x25e15482ce80ff))))) (q (q (q (q (w 0x13ba132c53d0005 0x122c24383298426 0x39c2cb87f90bae 0xb7c19582dd079a) (w 0x9841708009000e 0x1f2c24e81070006 0xf7c1eb86f10dda 0x1be403f82df05ba)) (q (w 0xf84384400984ca 0x1be2004c07f0012 0xa54465407f84ca 0x9960b2811c81cf) (w 0xb7e019803b023d 0x22ea04bc09704e9 0x121a28dc2e105ba 0x176c2d445d7893a))) (q (q (w 0x187608683208bb7 0x9ba1dac3b508f5 0x2243c746d78ed2 0x2943e0478f861a) (w 0x9ac4a0826f0556 0x123c29d830e8f73 0xd441f4832e861f 0xad415b87988f83)) (q (w 0x122c109819c9093 0xd3418e48bb890e 0x25fe264838b0aa6 0x18324b0c49b12c1) (w 0x19240098019003a 0x262606580b09307 0x4ba422c0ab1089 0x1da413642818502)))) (q (q (q (w 0x16143e0498b81c2 0x155c12785550052 0x3d413a498d849a 0x187e30f824e9323) (w 0x1eb2140c2810289 0xa742ab49978a8a 0x26c64e085b09333 0xa7412681ef0ab1)) (q (w 0x9bc02583cc936f 0x162c32849c181ca 0x270e2d985948b17 0x27160b8816f04dd) (w 0x1a0c34649cb8cf2 0x178a4e9c4950ce2 0xbf424549d58202 0x223a4ebc17302de))) (q (q (w 0x21dc34849d987c2 0xfe43d848778d36 0x129c256887693bb 0x12440b9816f0ce2) (w 0x27a6069870090ef 0x275e4eb853f0d09 0x19c434d84a90d22 0x21dc34688c5098a)) (q (w 0x14e4351469b8922 0x178a34dc69b10ef 0x1e72462c0f901de 0x9d40e381c50576) (w 0x3342f181a500e2 0x27ae34d8695018e 0x14f434889d313ad 0x1a46299869f13d6))))))) (q (q (q (q (q (q (w 0x1a4446280cd0e01 0x31c06685e28d23 0x231614d82d08e03 0x7124e9c2a9134d) (w 0xbe4ea818d005e 0x22aa4eac153021d 0x9cc01749d7898a 0x452017c69b0156)) (q (w 0x19440a982d7100e 0x1a4431880b30d36 0x9d2055c259050a 0x178a139c1a1057e) (w 0x9d414181a5015a 0x61c13981e30576 0xbc055803904aa 0x2362017c69502d6))) (q (q (w 0x1ec41fc83bd05ce 0x96c142817302da 0x1a7c01786830d1a 0xbe33888770a66) (w 0x2ae1d281690141 0x1eca0b5c7830795 0x4720b9c17102de 0x1e9403881650e02)) (q (w 0xbc4e5425581ae 0x1bc3c7425584aa 0x178e07089c484e7 0x21b2346c34f0639) (w 0x157a348c5450832 0x18c234ac5450832 0xe4c3e1469b8bc6 0x273c30986510d3f)))) (q (q (q (w 0x35c4e7861302c2 0x5bc017867904de 0x18c4068867102e2 0x5be01786790bc6) (w 0x5bc34483df04a9 0xbc33c869b0ce2 0x5bc29b868482df 0xbc33c81730d46)) (q (w 0x19d40b6858a805f 0x2c2017c171005e 0x10643eb416d8252 0x5c60af82d682df) (w 0x2604004c0090c75 0x95624a889682e7 0x9ca2c5c49511f1 0x12dc3e042738206))) (q (q (w 0x184e24988bc8bc7 0x23f2318c49511d5 0xcc448c463b83ce 0x19c611689288ca3) (w 0x23921b9c41f06e5 0xe141b946758692 0xbc05d88b886e7 0x1a160bf82508cf3)) (q (w 0xf32344c56d1351 0x1a6e17e83af01b6 0xbc119867d11dd 0x82c3e684888cfb) (w 0xbf424346a3841a 0x4423c1c4670e03 0x1ccc482478f81c2 0x1f06021819c8f4b))))) (q (q (q (q (w 0x17ca3e6c0db0795 0x108a07dc0fb01e2 0x1d343ebc5b30bde 0xfe422748078e1a) (w 0xba4263846c90ef 0x9ba44bc525098f 0x47245cc0e3048e 0x1ec2078c0f1018e)) (q (w 0x56422748bd880a 0x15620acc4050726 0x1f2443f48d9880a 0x3b431e47c9898a) (w 0x84c28548e581e6 0xa642ab48eb8412 0x23f60ae894a91df 0x9b4135804701d1))) (q (q (w 0x32c341891681d3 0x13c02983d0920b 0x152c20e855e9233 0x26063b385609253) (w 0xbc20e841f0f31 0x15fe017857e9353 0x15da438c02f10e1 0xbc0054577805e)) (q (w 0x15ee017857a8017 0x15f22c2c02f0b09 0xbc2c1457d805e 0x16d601785b48b07) (w 0x16c21b8c02f06e1 0xbc2c045b1805e 0x16b601785ac8b03 0x1bda0e7c02f039d)))) (q (q (q (w 0xbc07546f7805e 0x2446017891081d7 0x22d23ccc02f0f31 0xbc45648b5805e) (w 0x1ee601787b8915b 0x187a424c02f1091 0xbc4c6461f805e 0xbe01789b0931b)) (q (w 0x67a4d8c3830f31 0x16d24e2c5830b52 0x16a40ce49cb8b06 0x294473858313d7) (w 0x27be2cd818293db 0x6fa4f8c22b0f31 0x169c0ce49f380f2 0xe4428549f58b62))) (q (q (w 0x4c00c863c93ef 0xcba4fcc727003a 0x56c48d49fb8b0a 0x151c267879893fb) (w 0x27fe2ab85590a92 0x179e2d785e70811 0x280629d831107a1 0x93412780290ebd)) (q (w 0x157c1b285068ebf 0xbe41e44a0389ca 0x15ec2ca4a05883e 0x281e0be824c8b2b) (w 0x282620b84130bb1 0x9b2505c20d09d9 0x19a2506c23f01c2 0x16042e54a0f853e)))))) (q (q (q (q (q (w 0x284e43885609423 0x137c50ac5370e9d 0x137c1af4a1793ee 0x2866265879886bf) (w 0xc7250dc3e90f31 0xbdc2474a1d85fa 0x9bc2948578943f 0x288e07183ca9443)) (q (w 0x33606380cd0b91 0x5402c80550299 0x166063812e80ab 0x47a0a6c0c90239) (w 0x2b41724a258192 0x3843df4a278076 0x56c3344a298832 0x1ccc3c484769457))) (q (q (w 0x1e2625f81e103ba 0x19a2516c80b04d5 0x28c61678a2f8536 0x28ce07088b30af1) (w 0x1d3a51aca0f059d 0x28e61588a378a6a 0x28e4518c2231461 0x28d651a86ce9477)) (q (w 0x28ee51d853d0dc9 0x1e6251ec295059d 0xd2c0f889451282 0x2424291851f0a96) (w 0x137c3b188950a16 0x88c37f84b50932 0x28fe1588a3b0e7a 0x189c520c1570cd1)))) (q (q (q (w 0xb5451f87470472 0x28fe11182b11392 0x137c3b1851f0e01 0x8e43a384991487) (w 0x291651d873d0c4e 0x29141118a4105a9 0x28fc372853f0e32 0x126417e88689483)) (q (w 0x291e51d873d09be 0x189c11c874712a6 0xaa44c8864902ba 0x9d2524c22305ae) (w 0x283c367825b1026 0x192452482850592 0x1c6452082a91322 0x204e51f86e50a7e))) (q (q (w 0x148413784850af1 0x131443f85090a46 0x57431382390e8e 0x28ec39e822301c2) (w 0x2926446873c9483 0x46407980ed0b91 0xb6c06889e9036e 0x1cf424a8a410c92)) (q (w 0x28bc16b814f1476 0x14e437282230f12 0x204c3a785370e32 0x29060a98668836f) (w 0xfbc211844713fd 0xf341e5852b0606 0x9bc0cd857d075e 0x17bc2d884670dfe))))) (q (q (q (q (w 0x1ee21f7c4b50b5a 0x5fc1f780e504d2 0x93412782ab02fa 0x1bfc25a82cf05ae) (w 0x1cf411f89410446 0x9321f7ca0f1476 0x1ccc23b8179141e 0x6dc367823f07de)) (q (w 0x14dc29c87190dca 0x6de25f88130e9e 0x17221f7c2af0f31 0x35c4464813831a) (w 0x293617e8a329497 0x293e0f681f108dd 0x1d2a528c2b11429 0x2642529c1b70a5a))) (q (q (w 0xf743a54a558582 0x57c16a4a57836e 0x416082827494b3 0x1d5a407c80f04e9) (w 0x8544074a5b8eb6 0xbf40af8a290dca 0xf8438c86490832 0x88c52b872707aa)) (q (w 0x6dc3a58a3b0e7a 0xd7a10aca530e9e 0x203e3a3835f8926 0x1b9415882231469) (w 0x203e2b7880e94af 0x14c438c8a290e4e 0x1b9452b87890a86 0x28ec39e82230a66)))) (q (q (q (w 0x1d2c529874f042a 0x3443564215836e 0x2632356c1e103ae 0x1ab451a4a57883e) (w 0x88c29986e50562 0x28d615282588d5b 0x192252ec1e103ae 0x6dc3a582150d5a)) (q (w 0x21ca0dbca530e9e 0x394443421585fa 0x6dc35b46ad860a 0x283c16d86ce836f) (w 0x3841348649059e 0x1b9417e8215079e 0x14dc29c84110e32 0x1cf411184c10ace))) (q (q (w 0x104c38c48739476 0xa2c3cc8449142e 0x138c0f884c90aa2 0xe444fb84e10a1a) (w 0x58431382390e8e 0x21cc15482cf05aa 0x1cf411186ff096a 0x1adc0dc84911476)) (q (w 0x14b42ba4873836e 0x6dc43985110886 0xbf430e86c290e7 0x11f438c86e505ce) (w 0x1cf425f85370a72 0xf7c091461d9476 0x285e29c86e493ef 0x19244fb80b30d86))))))))) (q (q (q (q (q (q (q (q (w 0xa5416b814f0c3a 0x6e42598a5d0d9e 0x15ac288823b037a 0x28ec11181dd03ae) (w 0x21cc39381b70922 0xa1452082d68373 0x130415489b2837b 0x1c9c0dc8a310a23)) (q (w 0x88c1af41b990e6 0x12c43a384af0e66 0x6e43a781b70d6e 0x1b920dbca3b0e7a) (w 0x41615482b1020a 0x1d2a30ec0f707a1 0x6e43a781b7147e 0x8e435b48738d6e))) (q (q (w 0x14fc37249f78c4e 0x96a439c8731463 0x297e1428a5381a2 0x1ada530c223059e) (w 0x192416a815d148a 0x88c13a82a914c2 0x6e43a781b70e96 0x22a2530c8730e32)) (q (w 0x40407f85c9037a 0x3d453082230c92 0x5744fb41bd94c2 0x1b3c111829505ae) (w 0x25a454c1bd0c92 0x88c45480f5052a 0x254a04bc1bd0d9e 0x291452381bd8552)))) (q (q (q (w 0x1d1c11e823b012a 0x1d2c0ee81d7012e 0x1c640dc874f036e 0x28bc4e4409590e6) (w 0x1d3c04a86e50446 0x14fc0d540958372 0x6d40d88476812f 0x1ccc29c81ab036f)) (q (w 0x65c25f81dd1132 0x6ae51d873d012a 0x6de04a84bf036d 0x6ae29b81ab0e31) (w 0x226439981b70d6d 0x28ec39e8095032e 0x14fc51f86e4836f 0x1d3c04a81dd012e))) (q (q (w 0x6dc38c8a3b0356 0x6ae1b88606812f 0x9320dbc2fd0e31 0x1e2435b41b982f2) (w 0x8ee271879883af 0x1fa651582850fd1 0x6d404b885b0e95 0x14b43a7880f012a)) (q (w 0x1e2404b874b0446 0x28ec39e8095036a 0x1c9c3f48258836b 0x25604a81b1036a) (w 0x1b9429689c90e9d 0x1b3c1118533052a 0x1adc04b874b012a 0x25e2a28554812b))))) (q (q (q (q (w 0x14c43a786910e31 0x1d1c297873d0a5a 0x12fc26080950a2a 0x6c41ee87268363) (w 0x1e3437241b18a86 0x14c438c84190a66 0x1b920dac52d0e9e 0x14bc299873d015e)) (q (w 0x15ac3a7856f0e8e 0x6c60d881b50e4e 0x6d645d85830b51 0x1c023f4c2fd0c25) (w 0x19a2407c7570a4a 0x414495485b880a 0x1e0c4378719032e 0x1244296874f09be))) (q (q (w 0x12bc39984b10e8e 0x4160d884ab0e7a 0xeda0d8c85b0fb9 0x41435b44ab881e) (w 0x216e42d844e820b 0x1a429b81b70645 0xf420dbc3810c4e 0x38438c843107a6)) (q (w 0xf4438c487381ae 0x254e06c810e9153 0x11b24b5c41912d5 0x9324a7c471129e) (w 0x13a42af49f78482 0x253438c4a3b8836 0x57c42d494d820a 0x130428b83810c92)))) (q (q (q (w 0x28fe3a38095097e 0x13bc2fe897b0b65 0x253444c87830426 0x1ccc23389351272) (w 0x1d1c37f84b5095a 0x110c2b9855b02be 0x1adc082874b093a 0x1cf24a6c649147e)) (q (w 0x110c2b9894d0a6a 0xbf4454494d820a 0x1d2c24e832305ee 0x14ec38c48a9820a) (w 0x1cf429e86e501c2 0x57408980d71152 0x11641d2862700d2 0x130428b838108a2))) (q (q (w 0x1172228c095097e 0x28c222cc43107a6 0x44c19182f710e6 0x13ac31d89ca90e7) (w 0xac43c382d5115e 0x22a647f86ff096a 0x21cc03380631462 0x22a42d288ba90e7)) (q (w 0xc8c03380630af6 0x21cc38c82fd0d36 0x2904439c4670dfe 0xbd401088a89463) (w 0xf4c29f83bb0dca 0x1ccc089858b066e 0x4143a581150166 0xe5c2ed88ba8043)))))) (q (q (q (q (q (w 0x1a403183171152 0x119c4a2893500ce 0x13ac17689ec862f 0x22643c180e10642) (w 0x454010871905fa 0x1c9c37f83170226 0xf22010c73308ce 0xc5e17e83ad083a)) (q (w 0x1ccc5188a410041 0x124425484ad0e7a 0x1c9c2b6874f08a2 0x16042fb40218e8e) (w 0x176e12180ea88a3 0x1ada454c8db072d 0x86324894d0042 0x57439383a50c4d))) (q (q (w 0x21cc3a748db82be 0x236c1c083a5036e 0x1ccc254873d0922 0x145428c86b7095a) (w 0x1d1c25f84c1012a 0x6dc42d8726836f 0x8428c838111b6 0x1d1c04a84bf0982)) (q (w 0xd3422740218c92 0x16ea0dbc389064a 0x19c03185158af6 0xab4484485b8466) (w 0x151c1f4855290e7 0x11341fd838691b7 0x37c2c249098896 0x14f439e494d81b6)))) (q (q (q (w 0x4143a584991463 0x27d42444a3f8042 0x21b40b5851f01be 0x12d41568a3109be) (w 0x28fc13086490042 0x29160f48798947f 0xacc3728221147d 0x28fe010878d0a8a)) (q (w 0x28fc523c5390e9d 0x14242648798947f 0x1cf424c84850606 0x14841d68a390442) (w 0x1b5c15783cf0796 0x28fc37280e10556 0x192401086ff096a 0x15f2530c1050e96))) (q (q (w 0x16c402583af0046 0xf3c1e58113021e 0x1b9407082ab0dae 0x8b411382cb147e) (w 0x8437f84b514c2 0x285c3a74a3f8c92 0x192451f87591316 0x285e444873c9317)) (q (w 0x262c51fc53f0e31 0x262c528871894c3 0xb424c5ca610dca 0x298651786491482) (w 0x298e14c822d059d 0x141a4c5c98b14c1 0x142a530c50b03d6 0x54c16585e70692))))) (q (q (q (q (w 0x8432486ff096a 0xd241a8850694cb 0x299416b822d1352 0x12d42ae82b3055a) (w 0x107420f80210dfe 0xbfc2be4a659316 0x24c606f893094cf 0x2882534c2270f31)) (q (w 0x288607080450086 0x29ae37f84b50fad 0xa1439981790f91 0x1adc12d868304ba) (w 0x16b42d24a6d8042 0x29c60cf824514df 0x9c413684e70096 0x884519892b0f0e))) (q (q (w 0x8425a85450562 0xb2c2854a738c92 0xd941b4836f1466 0x15641a4850c94eb) (w 0xb2e26482c90596 0x9d2520ca410c91 0x35c14d81a5104e 0x32c08786690b92)) (q (w 0x192453689e90166 0x129c5244a6d8d6e 0x236c26287330f12 0x844c586b707da) (w 0xda41b788688e67 0x1e2651c8a6b0e7a 0xb44457829b1169 0x17bc34d857a9493)))) (q (q (q (w 0x1e2439e83270846 0x28843998a491472 0x29cc08781130046 0x1bfc53686e501c2) (w 0x1b3c52086491316 0x13242f343278e32 0x107c20e87b10aaa 0x12d429c874f0a8a)) (q (w 0x8438c898b0dfe 0x1924193829502a6 0x66c2a3898c8e67 0xb2c05b873d0f12) (w 0x29d4361826f1472 0x8fc0708a0d14e6 0x12d414a87330dca 0x192438c898b0dfe))) (q (q (w 0x141a165c3270042 0x1cce26485530692 0xb445238a650f61 0xb2c1938719052a) (w 0xa540dc81be8f13 0x9bc089819700be 0x1e24372823f01c2 0x25438c83270596)) (q (w 0x1cf2165c6b70c92 0x1b94528892b0a76 0x285416580210a7e 0x29bc0cf42cb8596) (w 0x19240d882ca864f 0xab42da41b18042 0x12940d842cb8566 0x86082874b0042))))))) (q (q (q (q (q (q (w 0xb420d8c8790ec5 0x6b2324c62702ae 0x15410f80cd139e 0x77413a814b0a7a) (w 0x3d41a0833d03c2 0xfe44ca40558042 0x3360108a2f0f62 0x273c08c80710125)) (q (w 0x164010833d03ba 0x841a087d1028e 0x1660ee81e1058a 0x82049c0d10041) (w 0x32401041ad82ca 0xce01983be83c3 0x1c9c10fc3df0041 0x1c40f085c88f13))) (q (q (w 0x1e240908885023a 0x8407a81650d6e 0x4dc2f341e18e4e 0x1584168836f07d2) (w 0x1b94158878d0d86 0x15543d8835103c2 0x1bfc25a8545052a 0x33639380cd0d9e)) (q (w 0x17220f0c19704e1 0x25940918077120a 0x87c04981ad0d6e 0x143210fc7270042) (w 0x7bc4db81e713b6 0x16c42a4887e8fa3 0x1bfc25a87d10ebe 0x824023857d049a)))) (q (q (q (w 0x1bfc16787cf04da 0x8fc1268029035a 0x256a482c2950d86 0xaac157802f0db2) (w 0x2cc25a87d1120a 0x1b0c1268029035a 0x6b611f8437052a 0x14641d285110c91)) (q (w 0x2e40d687470ada 0x1b9414a86c30cd2 0x25425f84c10a72 0x1b3c066874f0e4e) (w 0x75a0d6c789043e 0x1244082874b0946 0x41424e874a83af 0x38c52b41ad835a))) (q (q (w 0x1f4c1368759008e 0x12d41588545052a 0x28da10fc23f0dfe 0x3360d6873d019a) (w 0x6b622683930c4d 0x1cf402a82a914b5 0x110c22084190a7a 0x1d3c1e08341067a)) (q (w 0x58c0d64055819a 0x1d3c20c8055029e 0x189a02ac021019a 0xdac3ae82d513e2) (w 0x84c3e5814f02c6 0x1d6c2b287a700b2 0x1efc15880d7145a 0x12d447b80550dca))))) (q (q (q (q (w 0x110c22080210dfe 0x10641e08341067a 0x15635b80cd0e9e 0x1cf202cc51f0911) (w 0x264429e8197042a 0x1d5c51841ad8042 0x10640d682a90eb6 0x1d3c10f86e5019a)) (q (w 0x1e6202ac0550d9e 0x65c52a41ad87f6 0x1542ad8a46867b 0x110651580cc8683) (w 0x297225fc4130f31 0x273c07680f31026 0x24c16b82310c4e 0x1adc2208a2f0042))) (q (q (w 0x6ba288c6cf0e8e 0x6340e481bf0952 0x273c07680f30b92 0x8404a81dd00f2) (w 0x77649280cc812b 0x1e621c7c401071d 0x82c11585198556 0x1bfc25a82d705a2)) (q (w 0xb522e4c3410dca 0xa641b88225055e 0xe3c19785c90516 0x189c0ee84170826) (w 0x1adc0498441012a 0x33437f84b50a22 0x25636783410dca 0x1b5c0eec0e50af9)))) (q (q (q (w 0xaac2d842259172 0x9a429a8a168a23 0x17261a086e500aa 0x16c411681ef12e9) (w 0xaac15785c9044a 0x93401486ff096a 0x1b9411f80cd049e 0x30a112c0950682)) (q (w 0x38c2e4c5770b1a 0xb44136815b01ca 0x41c37f82250c4f 0x93c12680290042) (w 0xd04372823f019a 0x5841194225812a 0xb3c16885bb03ce 0x222407182690af6))) (q (q (w 0x1cf44a082150336 0x93401482250a6a 0x8fc02a86ff049e 0x33404a83410dca) (w 0x1ab2112c095141e 0x15d42b346498336 0x15422184c10552 0x33408282250822)) (q (w 0x8408386ff0c4e 0x334127824d0052 0x2541a086e5047e 0x167c4ff818280ab) (w 0x12d43cc85b10802 0xb5a25ac0cd0dfe 0x12d40f389b7088e 0x33411f82ab055e)))))) (q (q (q (q (q (w 0x38c28a8232896b 0x8240f3816101ca 0xb3c16887cf04da 0xa402a84fb096a) (w 0x8fc37f824f049a 0x105c04a83410dca 0x283c06682250826 0x85c2444055812a)) (q (w 0x11041684095841e 0x89602a8a3e819b 0x2e074800b0b2d 0x15438c8a510199) (w 0x228a066c2250dca 0x1c64010833705ea 0x269412b818d00aa 0x1adc06682850126))) (q (q (w 0x1b3c50780cc8043 0x87c3a740218042 0x1b940eb86cf0a6a 0x8424e873d0a7a) (w 0x14ec082874b0e32 0x1d2c010849d0e7a 0x5744014021820a 0x161418283cc80ab)) (q (w 0xdac3c04093929a 0x3a621b8688819b 0x8ca082c56d0d79 0x13442aa41d78b82) (w 0x8962a48554843f 0x158219bc5070e89 0x121413843418562 0x12d6118850c8883)))) (q (q (q (w 0x130629e85390e85 0x113a28ac29304a5 0x5f4129459782be 0xa6410f46278522) (w 0x19a629c86dc843f 0x14aa356c28b0449 0x141a35bc4bd0976 0x1721b5c36306d6)) (q (w 0x9e42b1405d8112 0xa344fb46cf8a9a 0x1bfe05586188dcb 0xc8a38cc34f0ab1) (w 0x38c1e647278082 0x49e07181268e7b 0x4f609e813705a1 0x8020f1c02103c5))) (q (q (w 0x843ce42018042 0x4e01080128e8f 0x7200cc0210031 0x8434c401d8042) (w 0x1a66131852a8043 0x165600480a50b29 0x1d2e35285350d25 0x1cb23a7c549119d)) (q (w 0x4c32e47898cd2 0x1efe08082748f3b 0x1e723e8c2af0b69 0x17aa3e9c01d0032) (w 0x13da401c013003a 0xb0c0f148138586 0xa06140814a919f 0x22ea048c0f30122))))) (q (q (q (q (w 0xa542ac490591ce 0x2596291824c924b 0xb3a4bac4a708f5 0x262e126875f03ce) (w 0x263614382910b69 0x155a4c8c29b0ca9 0x57430849a592ca 0x39417f83cc93b7)) (q (w 0x27de233847093e3 0x248e0b483a51245 0x19824ffc4dd0acd 0xa2c1684a0f82ca) (w 0x25d60c78974942b 0x16da030c0610225 0x63c12c45b781f2 0xafc15d81e2942f))) (q (q (w 0xafe23388ba8577 0x6400f4a2b8b4a 0xb4a517c013003a 0xa4450342d391d2) (w 0x200e00c880291d3 0x281e157822705a9 0x49c518c20f033d 0x6943df4a379172)) (q (w 0x3fc080863c9473 0x290617e8722947f 0xc72523c1e705ad 0x139c2b04a498692) (w 0x29560f7824c94a3 0xb2c2b084ff059d 0x151414a8555108e 0x158450582ce94af)))) (q (q (q (w 0x299646a82ce94bb 0x1a4a535c4e70a11 0x169c2ec4a6d8a7a 0x29d607a826494e7) (w 0x29de08080ff0e15 0x1c2a53cc0690c55 0x156253dc0ed01e6 0xd2c18e4a7d87f2)) (q (w 0x2a06076860894ff 0x2a0e258856f0a85 0x29aa542c0710be5 0x137c3804a8791aa) (w 0x284e4248a129513 0x2862545c1990911 0x3b432e4a198992 0x2a3e0ae8764951b))) (q (q (w 0x19fa541c3e31505 0x1d4a548c4290866 0x10f43744a938a5a 0x29961598a64952b) (w 0xa5454bc7f70f89 0x2a6e07686009533 0x442535c22714d5 0x123a54ec0df00c6)) (q (w 0xa543614a9f89ba 0x2a060798a809543 0x2a8e07980ed0be5 0x6ba1f7c2ab07dd) (w 0x86e0e481c50436 0x19fa228c45109a9 0x5744144aa58732 0x2a9e1cf84649053)))))))) (q (q (q (q (q (q (q (w 0x1baa554c14f021d 0x66c4e54aab8a6a 0x2a7e17b8a9e955b 0x2abe20e854b10d9) (w 0x94a3e8c2ab0fa1 0xb342864ab1804a 0xacc11689f4859b 0x7fc04f4ab3855a)) (q (w 0x1ca424f872083ff 0x1cd424c872e956b 0x2ae615e81e2956f 0x2a7a55dc1530cc1) (w 0xab44384a9f832e 0x233a55ec5630abe 0x3d409042bd857a 0x2afe2c1898c919f))) (q (q (w 0x93a560c5d50595 0x9043cc4ac38486 0x2b1e2ae850a958b 0x263240dc4191035) (w 0x138411d4ac9844e 0xde01b835a8477 0x225a1adc0f51501 0x59c07444a18942)) (q (w 0x225e03c892281d3 0x24244ac4991129 0x12dc50c4091802a 0x8ee25c823a9247) (w 0x28da351c1990d45 0x23d42bf4a19800a 0x1e0e24b87828aff 0x2732048c33b0121)))) (q (q (q (w 0x14b435e49cd82ba 0x2a060a9866c946f 0x57c3174acb8c9a 0xe6c2304acd82b6) (w 0x8400e879c88c3 0xdc2010c4330852 0x1fda3cec22d044e 0x2a7c2b24acf8592)) (q (w 0x28b620c87cb145a 0xfda568c2b10d51 0x12543a14ad3825a 0x12743974ad58e72) (w 0x2b6624e872295af 0x17ca56dc49d0d95 0x12743704add8202 0x1a3c24a869295bf))) (q (q (w 0x2b5e2518ad695c3 0x190a571c5350d49 0x128c3474ae58946 0x1c3e3878ab695cf) (w 0x2ade34e849f0d1d 0x2ba636884990d95 0x2a32575c4a50da1 0x173c3e84a8d81e6)) (q (w 0x2bbe06d810e95db 0x189c129817f0c3d 0x2bc606f83ca8c4f 0xb52579c39b08b9) (w 0x2b2616582d11592 0x52a57ac2b314a1 0x73c2e34af7811e 0x87610e81e2839f))))) (q (q (q (q (w 0x20922e3c0670cf9 0x8b4165467d80ce 0x2bee149866e95f3 0x16d257ec1911041) (w 0xb5a57fc289052e 0x1e1257cc2d115f2 0x1a160bf868505da 0x1bdc1d684a10bb1)) (q (w 0xd4c17a44a18796 0x2be40e5898c8def 0x90412741cb9592 0x137450f8a328f0b) (w 0x3840f080e11302 0x1b5c54f816a83c3 0x291c12946d78fca 0x38436b47e58522))) (q (q (w 0x1d6c51646d78832 0x12c1e7475b8832 0x141a4c6c0e504de 0x741714507894a) (w 0xbcc17883430032 0x287e0af82d08687 0x28b64c9810b1345 0xc82523c5cb05dd)) (q (w 0x2f43374ac9868e 0x2c0e1d683ca9603 0x242e44b05883a 0x1724014824c8b93) (w 0x288e1d78a22960f 0x1d7422683fd11e5 0x16541d783ca91e7 0x235c31745958b92)))) (q (q (q (w 0x324067863c9613 0x1b0c14986609617 0x13ce1b884f2961b 0x1d5a587c0c90c01) (w 0x3541de4b118a52 0x2c5605e81149627 0x1d5a58bc43f1025 0x5443b24b19875a)) (q (w 0x25841d689fa8ecb 0x27fa58dc88d0d36 0x28cc4ffc8690552 0xe644f24b1d81c2) (w 0x1ae424d86b293cb 0x2c8620883ce963f 0x2c72591c239038d 0x2ae258ec0e11642))) (q (q (w 0x1e624ddc9bb162e 0x5543224ab98426 0x100c2274b178cca 0x1952592c3890807) (w 0x288c2e44b2782b6 0x2cae05a857c9653 0x2cb643685210ead 0x1f42597c0d10779)) (q (w 0x2cc616b82d1045a 0x1dc21c6c38d0805 0x13b2201c4e10606 0x172a276c55f042e) (w 0x24141e74b338aee 0x2cd63ab82fd0a4a 0x4e609c81370d85 0x2c3a342c0c10d09)))))) (q (q (q (q (q (w 0x2c1c3614b0f819e 0x2cc45038afe960f 0x273a59cc5d5166f 0xbe42504b3b81ea) (w 0x196459d86108943 0x5dc4f986148c23 0x6c008801702ea 0x77607181dc93e7)) (q (w 0x2cee25c87830e75 0x9bc15782ab064d 0x12e419b4b3d8ed6 0x84c4a34337896e) (w 0x1e0c44c89478b66 0x2bfc5984b3b9676 0xc7401382ee967f 0x17345044b418646))) (q (q (w 0x10c40e4b439682 0xebc39e481d93e2 0xbf432485c90e7b 0x162439e857a968b) (w 0xc74191802700d6 0x1ae00482fd0c92 0x2c721c6c38d1671 0x2dc2c2458985fa)) (q (w 0x8fc583473d817e 0x14941e18486960f 0x2b16562824e9673 0x28e256ec0ff15b9) (w 0x12643254b478576 0x12743324b498c8a 0x2d36252866a9697 0x19125a7c49d0e85)))) (q (q (q (w 0x2f428a4b51893a 0x16025a9c64f0daa 0x60c2cd85770dfa 0x82c120824301be) (w 0x93c08787e504a6 0xa4c05e82d705a2 0x2ac655881148dfb 0x1bf614980bd0dfa)) (q (w 0x2bfa5aac94d0ba1 0x149c04a4b578cf2 0x2d6e3cb864e96b3 0x1aa459c8b31119) (w 0x7744a145018a02 0xaac3e885b10b06 0x2d7e069860c96bb 0x271a542c0c91509))) (q (q (w 0x19c48949c782a6 0x37c18283ce9227 0x1f361d787cc96c3 0x54c4ea8679167d) (w 0xbf434d81b4967f 0x2d1e5a385f2836b 0x1bf228dc51b0e09 0xc1443446fd82a6)) (q (w 0x9a42464b6381be 0x133444a4b6590d2 0x27d42d2822d0b66 0x21a42468047033a) (w 0x137c49482fd06e6 0x1c0425d82b3055a 0x21a2266ca4309be 0x38451988890aba))))) (q (q (q (q (w 0xbac0338320912b 0x108c3eb85ef0af6 0xf3c1d684b906de 0x19242bc800310d2) (w 0x1a6c17e826101c2 0x15ec33c880c8bdf 0xf3a5b3c5a50b52 0xac40f044a18942)) (q (w 0x2dae0a7845c96d3 0x203633c880d0b05 0x296a5b6c0a50b91 0x16042dc4a5b8562) (w 0x1af25b8c23316df 0x1cc54d4ad195a2 0x257c5878123023a 0xa1c1264a9b82c6))) (q (q (w 0x27142d2817f0b5a 0x9b407288e9033e 0x2c3e11f87cf024e 0xcda52dc41914b5) (w 0x1f1219bc7450722 0x224a5b9c4bd096e 0x14fc38b489381a6 0x12ec25c85d696eb)) (q (w 0x175e5ba86e28977 0x17225bac9230aa9 0x242be85d907fe 0x10ac205845c96ef) (w 0x2bce21a8af296f3 0x238621a88e108b9 0x1dfa1a7c34f09a9 0x25723bfc94506ca)))) (q (q (q (w 0x10143d74b7b8962 0x19c11f85da8f5f 0x43c08a824f0082 0xdd400c83108bb7) (w 0x106c272856496fb 0x287624d8a1c96ff 0x2e060898023021d 0x2e0e0cd8305103d)) (q (w 0x2e1614c828b1351 0xd0c5c3c40d076d 0x165659485949713 0x2624594c1290549) (w 0xcba5c6c0ed1717 0x5bc3ae8b8f87f6 0xae42a288fb0832 0x57c1b885ad0b8a))) (q (q (w 0x10c022848a82df 0xb522c5c58b0226 0x10c4e54b9191be 0x9c45c08113048a) (w 0x272e4578b9104da 0x107c13d81310bcd 0x1d644d489df083a 0x25242b9851c9727)) (q (w 0x24d43cc49498952 0x2e5e05e89d4972b 0x77c0ba81d31469 0x86c03c823c946b) (w 0x5d400b81d30382 0x27ca10dc1d902ee 0x17aa11ec2230462 0x296c34549f3895e))))))) (q (q (q (q (q (q (w 0x18225ccc6731506 0x4400d8b9b8a66 0x1a945cc8b9d802e 0x2e6629685310d0e) (w 0x2e645cfc52f0d25 0x2bc5ce4b998d42 0x2e765cc869d0d42 0x25dc345856b1365)) (q (w 0x1a74154878309ba 0x124425785f1147a 0x984339823d0436 0x28d432e85310d0e) (w 0x17cc23f8b990d3a 0x5c00d8633173a 0x1a845cd86a10022 0x2e7c00d8011002e))) (q (q (w 0x24fc339421b8d42 0x24fe29d8692847b 0xcec1be812f0291 0x1a2c0b2830f091e) (w 0x1d643ad84dd0822 0x5c0ef81770f0e 0x182416282b10036 0x1a1c29a853d0d4a)) (q (w 0x1a4c0ef81d9127e 0x4be00d80170022 0x1ec20efc4a70bd5 0x7a162c3f9114a) (w 0x1e4412f430f8536 0xa1414a829b0cee 0xfa41e4475b82ea 0xd345244977875a)))) (q (q (q (w 0x1a7431d8a689493 0x19cc25384a90be2 0x124400b80110036 0x2d02534c6970d02) (w 0x18225ccc4c50a0a 0x4400d82ab0a72 0x14d42f94b9d802e 0x29a41228b92973f)) (q (w 0xb4445f81eb06a2 0x27242aa841f083a 0x15143d8878b0562 0x14d429e86a50c12) (w 0x1a5c34086870eb6 0x6c00b80110d26 0xd442f3412f825e 0x4be49f812e8d0f))) (q (q (w 0x26023bac7750841 0x29f41df493f8562 0x29a60ba82da9303 0x8ca53ec17508ed) (w 0x179c1678b9382ae 0x10642ae8a150b7e 0x13a448888710baa 0x1e0c3f484d109d6)) (q (w 0xd442618a7d0be2 0x15143d8855512ee 0x1d6c17e86970d02 0x16fe008801b002e) (w 0x145c1c0823d0645 0x8f60bb81750446 0xae447682691111 0x16b430385c509de))))) (q (q (q (q (w 0x8f41678b9d06e2 0x130c26284d10c02 0x17cc3ad82fd0d2e 0x84c26e84670b7e) (w 0x5c24e87831132 0x241211ec0110036 0x17542ec85a903ba 0x151c44683c906de)) (q (w 0x23c42aa82ed0a42 0x119c3c18935047a 0x1d6c17e86970d02 0x251c245423d893a) (w 0x29244a284fb0e02 0xc7426d851f0a8e 0xb9c17885550ab2 0x1a3c53e847b0986))) (q (q (w 0x5d40e985bf047a 0x1d6c17e86970d02 0xe443eb423d893a 0x18142e584ef1682) (w 0x84c1b785d50b5e 0x2924380848b0792 0x147c29085450a8e 0x1a5c34085550ab2)) (q (w 0x17aa15cc49d05fa 0x145e27e8601095a 0x104434583df0131 0x155c1e483f9088a) (w 0xe04243851f0a4a 0x130c23e82e7063a 0x1a3c0ba875b0572 0xc7428b82fd093a)))) (q (q (q (w 0xae4261847d05ce 0x1d6c17e81750d1e 0x86c097823d093a 0x18cc00b80110036) (w 0xf7c5b58a148133 0x2cec34588710596 0x25dc22284d10baa 0x1a042ab855507f2)) (q (w 0x1e0c3ad847f0d2e 0x1dfc1c08467126a 0xae620882fd093a 0x11fc2a285471675) (w 0x13444888b3a8a2f 0x155c2aa82b912ee 0x1a5c340877f0a2e 0x24d43ad82fd08fe))) (q (q (w 0x1e0c44c821308ce 0x8942da42b9893a 0x2e4235817d0b06 0xc740138b450f8e) (w 0x10c534865d0c4e 0x12cc27d82b90646 0x8f423f854108d2 0x1a043ad869705fa)) (q (w 0x2643c188990426 0x6c319812f093a 0x89610d80170022 0x16941e683af0af5) (w 0x189c11287c113da 0x9c0218a690cba 0x13ec15c8323063a 0x1e0c44c84b30426)))))) (q (q (q (q (q (w 0x8f404c846908ce 0x1a0417e849d0eb6 0x5c008801b0d2e 0x18cc097847f0a82) (w 0x11ac4c040998436 0x251449d412f85ce 0x8961ab82f48437 0x1ec411ec5370be5)) (q (w 0x1b0c05983b907f2 0x6c00883d70eb6 0x56c4e842b9802e 0x14fc15c86088967) (w 0x180c00b801b0022 0xae600b80110036 0x26415c8a690ced 0x13a43ba40998c66))) (q (q (w 0x145e1b487988573 0x7a2dfc5bd0465 0xdd418845c5853e 0x24ac0de88688623) (w 0x5d442f41bd89be 0x972302c47709b6 0x19dc0ba8017124e 0x1a5e29686a48c67)) (q (w 0x18123adc5310c05 0x27cc0e9c17503a6 0x19dc493825e8c0b 0x24ee083809890bf) (w 0x28d432e80e70d2d 0x39e00b80110036 0xa1414a829b10bd 0x1a3a0bac175002e)))) (q (q (q (w 0x6c27d80e70c0a 0x2ada073c0170022 0x117a0e9c49103a6 0x1fac4e446058816) (w 0x194a347c5450562 0x6c00b8609106e 0x26429c86978022 0x6c0088a350cba)) (q (w 0x107457847eb802e 0x2dc2048583075a 0x217e2ee80bf017a 0x9840e984cd14d9) (w 0x1fac35284fb0d2e 0x28d432e80990d02 0x6c00880e70e16 0x9843d540e7802e))) (q (q (w 0x6c00880e70c06 0x271c32940e7802e 0x1a9407386090562 0x4451a865d0fd6) (w 0x39e04c80170036 0x74e1ed80f70f45 0x14dc305892b0be5 0xac42f944cd8a76)) (q (w 0x133429f85370c12 0x194e29f8608899b 0x802340c3d707a1 0xf4c1db4697895e) (w 0xa740be89648f47 0x14bc30547ab908e 0x17c429685f30fd2 0x243c17184fb0d2e))))) (q (q (q (q (w 0xcfc1998339099a 0xf84255469781ce 0x1a5e34b85ea8fd7 0x133417183e50955) (w 0x1a5c073833f0666 0x7c14f882a8957 0x92c589882b87f2 0x251e30680e705c6)) (q (w 0x65c15482750c11 0x1234495889501ae 0x137c4368b39111a 0x1c2c2a284a505fa) (w 0xce4266890f0d2e 0x2606073833f0666 0xa3c1508a870f31 0x249c4e3c40707fe))) (q (q (w 0x131443f83f9077a 0x182c4ba85f10fe6 0x17942a283731302 0x243c25282e305b2) (w 0xcfc1998339099a 0x260634b870b01ce 0xfe41de829b124d 0x25d42f887f310fe)) (q (w 0x67a4e4c0e705c6 0x9bc10782f914e6 0x3843b389f10af2 0x151c29c89350c12) (w 0x2724291851f0a42 0x179430589750be2 0x243c25282e305b2 0xcfc1998339099a)))) (q (q (q (w 0x17cc34b870b01ce 0x17ba4bac5eb1302 0x14e42f949c98886 0x26044ba89c90c12) (w 0x12942f589470cba 0xccc19c84cd121e 0x1a5c38580e7067e 0xf22255c4ab0c1a)) (q (w 0x28ba2f5c3ad11b6 0x77c305494787fe 0x8042e68b4105fa 0x11243d284c91412) (w 0x179427d87f30aa6 0x243c25282e305b2 0xcfc1998339099a 0xe4434b870b01ce))) (q (q (w 0x77c2028a2e83bf 0x39c19f83330672 0x27e41ef83b683bf 0xccc19c84ab03be) (w 0x80607382e3067e 0x8041fc85c50aad 0x27e41ef888f0cba 0xccc19c82e303be)) (q (w 0x77e25580e7067e 0x13143d281b908f9 0x7c14f85590986 0xcfc199833905c6) (w 0x6e60ef852301ce 0xef4100c3df081d 0x6e432e888f01a2 0xcfc19984ab05c6)))))))))) (q (q (q (q (w 0xfe41de41b981ce 0x39c17181b908fb 0x153c597865d13ce 0x77c29181b907f2) (w 0x6e607382e30956 0x24621a81650121 0x21fa0efc5210799 0x15142c38a03138e)) (q (w 0x2dc2bd44ab898a 0x119c04a82d2899b 0x119c04a893285a7 0xf8411289d88a9f) (w 0x1e5c35e818f031a 0x218c37542258daa 0x2cc33785330f2a 0x1a5e0c7818d122a))) (q (q (w 0x1cb23cbc8510ea5 0x193c07083dd130e 0x2c8a3d2c3d50e3e 0x131c58d48518962) (w 0x1d4c070849708ce 0x8c034862d10a2 0x2e0c0cb811300be 0x3843d2815f103e)) (q (w 0x1cb4327870d0e9a 0x1c7c17e873907ba 0x18c0da402387aa 0x14cc37541b580ce) (w 0x14bc3aa40238046 0x63c34b80230e86 0x1d54112864f0daa 0x896200844e8047)))) (q (w 0x8c35e44c78712 0x484542811c8047 0x33c4da46979546 0xf843d2c1650d2e) (w 0xe4c43b83b890a3 0x1a5c31680c9029e 0x1c401880790be6 0x3187c2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(4,548888),(5,1744450652739608897723787269685252),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(16,9408852910117267865652),(17,1144005023518097460),(22,7674638256168252850309),(23,32040223829836485148057604),(24,628948801824986865289059614817),(25,990910675210543237),(26,66800826099900788803485832),(27,13221855373),(38,8523374642),(42,62126567923729),(44,554003234286264358),(46,7305658333200229924999),(48,144128933447737351),(53,31435871731116694447521808),(61,34564065937773841473789417406864605316),(63,835651),(72,123708950913159),(73,1012666085185398941849200246788),(74,468430992672546863),(75,8523710524),(76,1335320),(77,6493974569610130817159),(84,1270064574820999191),(85,72846082459332233862955144),(87,69826572509239),(102,69825297244231),(115,1335409),(116,1148550411231920273),(117,25994340335139282386731012),(120,7969961813278951940243),(125,9371914347487110922366),(130,1157557610486235262),(147,47832917008403),(151,7969660028117345337381),(156,418865005472260125),(158,51131451678741),(166,972865490711134355),(172,6509797393),(181,572017632124526614),(182,102814404739219),(183,17614238553303205964237367401611886617),(184,53330340872217),(185,5839020087),(186,1335357),(192,1315079681447600132),(193,1315106069726666756),(194,1315106070263537668),(206,1324087980348203014),(207,1324114368627269638),(213,1652879341253935148),(214,2150175606465101769137225524953132),(215,1035927981531652230),(216,38387564232378275183771710),(218,257522661627167861782427672585),(219,468427692728123400),(220,80273342496881),(222,453136229485945146385466318918),(229,14905541230839514701856),(231,38085074311363111413989420),(233,123709488152729),(235,15089941082393800966160),(237,12685009068),(238,14647106643980540108804),(239,67625804152854),(240,70126220505415531538866201),(241,102266259734690),(254,12819275924),(255,62870636653088118829883534),(256,995415378980602009),(258,131957301805245),(264,30239925592079),(266,468430992404308006),(269,468430992672677956),(270,860289795288826018),(271,8188108845),(272,8188207149),(274,53331683287072),(285,279808000370424893023302664236),(286,968354193227153534),(292,14646976032994075500562),(298,544992186539229222),(306,1013428673683046548),(313,1040449722765156487),(320,8191336241416805433486),(337,1548468),(339,53332622417937),(348,21103746043025966528323443807335579714),(349,105015642783906),(350,140200551743650),(351,88859885128368867582066694),(354,14832533631),(357,1819524075560099884),(358,4169450606598088532001),(361,3837386693622570016800),(364,80273342496835),(365,12148048025),(367,972885831676248197),(369,887298196832829572),(370,896305396087570564),(375,1459221259950268420),(378,125358017388676),(387,12027736550504854511622),(388,1085494518219399313),(391,80273342496829),(392,126457864577158),(395,69825901322327),(399,1148541614803345562),(403,32040297616812779986280454),(404,13503584177088541343783),(407,15053020595190753755202),(409,923326993851793540),(411,131948576833633),(412,932334193106534532),(414,140200014716967),(415,986377388634980484),(416,69827176546359),(417,125908712800453),(423,13429734148748914237484),(427,14497194132),(429,84122774044726),(431,572019281996062768),(437,508966138500735047),(438,38387453479846891496267846),(440,1842030525603495980),(441,69826572378191),(447,2271899778577775274351287710793772),(451,123314603042287727034376258),(454,2292174757820739149429401725435933),(455,53331481591825),(473,1801489334743490578),(474,1044961022195302549),(503,262470492037476332793527459884),(506,69822679760918),(510,572010485097168925),(513,4169432591651232735311),(530,311992929939422362203222278210),(535,77380661308244735987212496),(542,69822679785494),(544,4095641094161963606038),(552,277331515939669825596911108140),(556,1013430876867526816),(560,77379554490089513927573649),(569,468429892825489444),(574,13154549853),(592,279806489139381418887819214852),(597,38387564214363876540039197),(601,572010483016982557),(602,508966138500743185),(605,66527634972742),(607,17614238573116594006839822205619388460),(608,12281954406),(611,6510190624),(614,118779396986059571631013892),(618,13429734148748914294828),(621,131957301805228),(630,906210496653181138927253831743),(631,13503584177088541343790),(633,277332120402588641210264829996),(634,77380661380308926557970608),(635,9445881516150320775343),(636,1144045712428351662),(640,2292187139337231843430017150418960),(643,544997684701659216),(648,14610298722576773791788),(650,29139474292756),(651,2150170653798176453410861072367660),(652,2150158270771006118244576951386156),(653,1080933736537448515),(679,468430992873742368),(699,1751936540138848260),(700,391858252256043033),(701,1769950938648330244),(702,1787965337157812228),(703,38387896282777701094899756),(704,1751958533056086060),(705,1823994134176776196),(706,1842008532686258180),(707,8523710556),(708,77380660763244850986803225),(709,299612925378856203508879925255),(712,3318037),(713,3350805),(714,28412966620526596182818820),(715,53332488618009),(716,3350811),(718,3219749),(719,3252517),(721,3350821),(723,3252519),(725,3350823),(726,1769972931565568044),(727,14352044320389790793794),(728,1783483730447679532),(729,14499618272979467206722),(730,1819512527466643500),(731,855784545856987271),(735,14610325736477352624144),(736,3350833),(737,14794766178158820032578),(738,657599221734023221),(739,18610368442077862137856801333925978118),(740,1033125766064871882756),(742,3252549),(743,3318085),(745,3318087),(746,14942340130748496445506),(747,7181353014),(748,14610298737421724516418),(749,25994340362177373765050388),(750,3318109),(751,3318111),(753,15053034108739421585474),(754,80273342496875),(755,262472305979671133941301526556),(757,59379735519302),(759,38085000704551694606196761),(760,1026900988382969956),(761,1143994578694602878),(768,1080944183911415920),(769,963850593599782998),(770,9445746397715938082976),(772,819735405523927094),(773,1035908187637710950),(774,684627416702812184),(776,6235688629024300695568),(777,572019281996062790),(778,657604719426961424),(782,999917878962077849),(783,2150098844208105591415719610859524),(787,262473816140686350512724017158),(792,544994935452770340),(793,10939170844),(797,57181383041069),(798,1008886589873487968),(804,468430991934283783),(808,15034196175),(809,968354193227153462),(814,810728206269186100),(820,140202765713462),(824,7583670304),(826,57181383303245),(828,14942159953224739758086),(830,29139205824517),(831,1117012568181407864),(832,999917328065044630),(833,125906229469332),(834,468429890140741637),(835,269902968640626434001976442908),(836,77077913344508114605703313),(838,490949539357368390),(839,69826572156983),(840,572019281996030039),(842,69826371133527),(844,4501446951832817950759),(845,56630687506451),(847,53328461668369),(849,468430989786751023),(854,884795),(859,7181320242),(865,32989040254996),(871,69825297096763),(875,70126220505421030774726681),(876,14496727109),(882,3959857188),(887,92369245610118),(889,1035926876180766772),(891,125358352932996),(893,8855473082259450224692),(894,450407795049865241),(895,4888617841905886818996068230266896),(896,495453140528414807),(897,1144039658134380649),(899,1026920778719633462),(901,1116972980930379896),(903,1080990369707925609),(908,50582702825532),(915,468418346409451527),(921,549501284328996941),(926,15089733919008555704326),(931,105015844151461),(933,10939777126),(935,53881573171255),(939,56631157776466),(940,8523595838),(941,1121476580557750358),(942,53332622811168),(943,247607957346947703477347958790),(944,391843406298685460),(945,572024230469492798),(946,15944596504593),(947,67624126308374),(948,51682885394454),(949,34088551882774),(950,29140413816857),(951,1013428673683046536),(952,495453140528439366),(953,120960776052889),(954,262472306053458114634320543810),(955,119308287156320),(956,118209580613684),(957,98964502921268),(958,4464621033075656753200),(959,3837386685927398170694),(960,8523726942),(961,60480052568151),(962,32989308690452),(963,8523726910),(964,123153758814262),(965,69827176415287),(966,8523595831),(967,391843405828882440),(968,84122639171612),(969,30240126828564),(970,16711139414),(971,9372026922630763511837),(972,262470492037476332793191841836),(973,12617949331),(974,1842034377115516977),(975,8855464059666629992472),(976,69822679744544),(977,123709823836356),(978,76775091553232561210859646),(979,69825498669118),(980,9408924968811622957209),(981,62129185398829),(982,67076719288349),(983,508962289740120093),(984,8523579452),(985,69822679760934),(986,8523579445),(987,13540387581146570522690),(988,17614360195764021198591594200123359236),(989,2271904730338006202848682145497134),(990,108308875313222),(991,104465886920839),(992,1324087980348203017),(993,53331682918429),(994,8188166197),(995,32989040255012),(996,508963939275997220),(997,572010484829143110),(998,51682885181459),(999,34088551882790),(1000,1819512527802261548),(1001,981897982156111924),(1002,62128917299232),(1003,311992929976338370547801489474),(1004,1080989267109191734),(1005,62128917159968),(1006,62128917282841),(1007,391847256132993049),(1008,3557163040),(1009,423386198426705945),(1010,29140078297108),(1011,572004985123282969),(1012,572019281996062807),(1013,9187487474884346937497),(1014,114905475416096),(1015,67076383940677),(1016,810701262730567705),(1017,67077793423452),(1018,572024229395554366),(1019,67623992074260),(1020,66528037576771),(1021,486445941139210300),(1022,436899746758762521),(1023,1143993478645817425),(1024,6174695484),(1025,119860593524904),(1026,12148121748),(1027,76771438557433324471173196),(1028,92368640614409),(1029,69825297104947),(1030,122406174350330066272141318),(1031,495453140528382039),(1032,69826572492892),(1033,1153061708514443439),(1034,30240126844950),(1035,14496276501),(1036,108307264618504),(1037,572019281593294873),(1038,391843405627465735),(1039,391851654179504153),(1040,127558718095493),(1041,47833453846550),(1042,238708374114467845),(1043,12818284576),(1044,62126433706001),(1045,8154118479801355771929),(1046,50581561843732),(1047,819717261098401824),(1048,3557179412),(1049,53329870954521),(1050,29140413816852),(1051,30240126771225),(1052,572010485164728400),(1053,92367500353589),(1054,1031445275443626117),(1055,1144031964371361887),(1056,572010485164728352),(1057,72845455238512379174199438),(1058,999887088206897294),(1059,67077793030189),(1060,2576128490155799620174094440783916),(1061,67626274054214),(1062,53332488618001),(1063,98962556485665),(1064,76775977037480495915671678),(1065,7584096285),(1066,15905554492),(1067,1144002826306830352),(1068,1153058409375604889),(1069,2271793298505211346584496205070345),(1070,9372008966510867365988),(1071,67294743390343628106073905321132367893),(1072,68010194893611054185111712),(1073,391843406097358868),(1074,32988570296345),(1075,3221463065),(1076,4058752127208035762198),(1077,508963937195270152),(1078,572024230469492830),(1079,495453140528439334),(1080,314470321470415540720478142508),(1081,8523726907),(1082,572019281996062758),(1084,554003234286264390),(1085,77380144799411771631329440),(1086,77380144799408473029337248),(1087,67077793423420),(1088,12818833502),(1089,508963939276062756),(1090,972865490711134341),(1091,3837386685926659637270),(1092,56631157776406),(1093,896273507364388902),(1094,56630687973398),(1096,495453140528324646),(1097,15369412741),(1098,38387232159450402956697625),(1099,8892344046363163631756),(1100,56631627538470),(1101,118757189034117),(1102,118757994471557),(1103,12214313014),(1104,15435874365),(1105,118210654806169),(1106,1474621),(1107,6752319063033396625460),(1108,2271892347914856037619194541916176),(1109,486445941139406884),(1110,14647012062339038109700),(1111,34088551653395),(1112,62129789796369),(1113,463918594536169494),(1114,19949194611137382822494212),(1115,120960776052869),(1116,47832447107091),(1117,88859885128367218314625030),(1118,69825498415133),(1119,69822679752751),(1120,1144034165945630846),(1121,76775201828339497806086180),(1122,4161011741),(1123,3557179428),(1124,876604),(1125,69826572492860),(1126,876636),(1127,972878135564640392),(1128,6174507067),(1129,6174498845),(1130,69827176046639),(1131,53330475188253),(1132,59380137951261),(1133,7248535643),(1134,58830852235300),(1135,30239858483222),(1136,68010194893606654997430422),(1137,753723),(1138,1008890439305035872),(1139,468430992672219143),(1140,55528894382125),(1141,508963937866604583),(1142,468430992672809039),(1143,8188035117),(1144,486445941273698372),(1145,980486898419940586668159139869),(1146,8523702366),(1147,8523595835),(1148,468430992873545735),(1149,572024229395554336),(1150,32988368936977),(1151,8523309088),(1152,108312969494662),(1153,468427692124020744),(1154,88859885128367218314625047),(1155,14765162565),(1156,123314603042287727302688800),(1157,4161183776),(1158,69822209974304),(1160,2576128491365168170659189658861612),(1161,468429891281559557),(1162,125358822293636),(1163,125358822563987),(1164,999917878961578119),(1165,53332622442525),(1166,8188076061),(1167,122408425186410819356295234),(1168,119688342092277903713206338),(1169,34156176199688194714189870),(1170,7248511029),(1171,99515802632220),(1172,69826371084375),(1173,69826572509246),(1174,468427692124086289),(1175,1842000837849948164),(1176,47830903496711),(1178,57181383442509),(1179,6979977283),(1180,3837386691975785865248),(1181,1335449),(1182,2990405),(1183,69826370789398),(1184,56628540227631),(1185,463901001544548359),(1186,468430992672694351),(1187,981897982155399259),(1188,614091105974084055221835006121),(1189,32988368994321),(1190,15089828501747556081668),(1191,88255422209552704338296836),(1192,53332622417945),(1193,247715573369307155),(1194,69826572509278),(1195,92369245626500),(1196,508963939276062780),(1197,508963939276062773),(1198,1148554810352271576),(1199,118757524643975),(1200,62129319985231),(1201,126455112474729),(1202,67623992074276),(1203,972895727750684820),(1204,55313042188794999373226054),(1205,6752080354657738432599),(1206,1085495068914524333),(1207,131952670613609),(1208,8523579421),(1209,9445818464107209556049),(1211,51133398310982),(1212,508966138433806372),(1213,53332421566496),(1214,6174384160),(1215,549501283926122566),(1217,981897982155882520),(1218,14765719685),(1219,53327991848980),(1220,99516138307731),(1221,247607957420766206619247853574),(1222,423386197420032007),(1223,67074706038837),(1224,1376317),(1225,6979870728),(1226,123709823557785),(1227,69825498357789),(1228,67076383744045),(1229,14429438019),(1230,544997684567384131),(1231,34088887230489),(1232,8302034753247350751377),(1233,5839020054),(1234,50581561843748),(1235,4160987161),(1236,2576128491667288936085707345477676),(1237,32988570296337),(1238,123153825849411),(1239,9445881516150522241214),(1240,2150175605558518084890695901233196),(1241,1153061708313141438),(1243,50581092057133),(1244,125908578107525),(1245,9445881516149313994914),(1246,75323526398020),(1247,30240126771220),(1248,391858251249369095),(1249,17614096554156082120619024945135108102),(1250,30830043577577798159613956),(1252,68006726401260457818513433),(1253,262463237892168246970890264598),(1254,1677885457),(1255,761192459732680849),(1256,69823015346208),(1257,12818030617),(1258,15944596504596),(1259,508963939276259364),(1261,79167052021785),(1262,14832099388),(1263,69825498636343),(1264,6308945987),(1265,972885275678515250),(1266,9445818456959310561487),(1268,12148088965),(1269,1819483939358957574),(1271,1747451633954234372),(1272,47834259185671),(1274,32038674285319895036256262),(1275,468430992873914404),(1277,262470492037476332790507159556),(1278,6510329885),(1279,5192928275054083547768540738609174),(1280,8191327264457878585478),(1281,4686022496006420889679),(1282,69824827506767),(1283,62126098341920),(1284,119687567288493311217205314),(1285,13503521126143398363185),(1286,391847256133115929),(1287,88520954478620),(1288,1463728156904374316),(1289,172883715272962920245334912622559960162348),(1290,4161232928),(1291,125906699329705),(1292,1324114371378864147),(1293,2150170654704944627616125928456236),(1294,508963388580823108),(1295,53330475188249),(1296,391843405828792327),(1297,51682885427219),(1298,972861642219085960),(1299,7342691439533838475398),(1300,572010484828921881),(1301,118478567708927282362368006),(1302,468422194498838549),(1304,1324114369768120326),(1305,391851654649405465),(1307,16711483518),(1308,104465886945415),(1309,572024229798355023),(1310,4161183792),(1311,1008906931979452512),(1312,1035951066040688711),(1313,4685981958661636546622),(1314,2150158270771006118243477641109550),(1315,1747451636101980164),(1316,57180846399558),(1317,83020040822866),(1318,463918594536169497),(1319,468429893160902701),(1320,572024230469156911),(1321,12617949337),(1322,490925348289396781),(1323,1819524076030214197),(1324,53330475089945),(1325,572013784035156023),(1326,906210496653181138926179958844),(1327,12147957821),(1328,508967238012370989),(1329,7583809581),(1330,69827176136751),(1331,14647106646730057334788),(1333,572019282331631663),(1335,1328620168083259436),(1336,262474117966272348303336464390),(1338,1013428675696337044),(1339,1116993323036344440),(1340,1116971880478351369),(1341,1116976830361927800),(1342,129757943210147),(1343,490949539155984452),(1344,136347495178265),(1345,1121528813467279513),(1347,4686022496006420889647),(1348,4685981958661636636759),(1349,4058752127208773836847),(1350,810732055700734004),(1351,1677901841),(1352,9408956494009484279928),(1353,136905304817776),(1354,9150404785519160893462),(1355,59377654865940),(1356,7248191508),(1357,1080982668093562992),(1358,47830433693703),(1359,1044962114592628775),(1360,3691421716),(1361,1143998428126150782),(1362,74962293160180313788874872),(1363,77380144799410672119685280),(1364,88512363937812),(1365,127005807853622),(1366,17614360195764928077432756408097587204),(1367,572019281995980887),(1368,2213847997219260760069),(1369,314470926043884203191614889990),(1370,8855464099249048592480),(1372,2251609936497372893390938084573223),(1373,123151745032217),(1374,314473646016437503046470615084),(1375,262463237855265752722788368388),(1376,314468809833471633322033012780),(1377,32988905766931),(1378,17614096554156082120646062487361650708),(1379,38387564205351728073662512),(1380,468418896635412488),(1381,136349643374625),(1382,10201341985),(1383,553977392339886100),(1384,139650191917119),(1385,122060556427451),(1386,9371981942711529709673),(1387,126459139006569),(1388,1035951067718557792),(1389,1035926878462746676),(1390,1144014920800567422),(1391,1035927977974374454),(1392,1035953269560516713),(1393,15503483006),(1394,1026904286045216792),(1395,125355265302633),(1396,8855473082259047522356),(1397,1080962874736451636),(1398,1463728157239992364),(1399,391830761445163027),(1401,8302025743848468381841),(1402,69827176570927),(1403,8191286718314249896081),(1404,14905541230839514759200),(1405,139646432944181),(1406,127558718136453),(1407,1819512527667970077),(1408,1143983578141630485),(1409,51683154124822),(1410,69825095983126),(1411,18135916674773720695455750),(1412,684600473835503640),(1413,1008890439170834528),(1414,1008859096780546068),(1415,2150187988283678258524364139307054),(1416,56631157776435),(1418,238708374383042568),(1419,1035911484024823841),(1420,56631157809239),(1422,633902372972501819284898897945),(1423,131956831748201),(1424,122601385541654),(1426,53331481591837),(1427,11275083809),(1428,103915392819347),(1429,119988322697587809748828164),(1430,572019281996005463),(1431,120959433875609),(1432,14905478176593353826336),(1433,1463706163987136516),(1434,10847153946333620658230),(1435,14905478176593018093597),(1437,38217860739756093822885803305158148162),(1438,262474117966281357701614321670),(1439,2292174748450272631195334898532358),(1440,11953958589105986699334),(1441,17614380562366242903174474958121779266),(1443,628928854659661707696850108542),(1444,8855473066865884733464),(1445,126451958226972),(1446,131949516365852),(1447,1144040757646008425),(1448,1035911485299957784),(1449,9371756720948718632989),(1450,11990775497364351410180),(1451,262463237855234218180017823750),(1452,468430990323638319),(1453,1143996227424518168),(1454,144296839149656701945826493130459018575876),(1455,6678405983749633261592),(1456,463922444504342535),(1457,4058752127208035393543),(1458,33249297426088228964261943),(1459,89160714310927763967721478),(1460,8560329651539981819929),(1462,1033125767164584837124),(1463,1373656164356964396),(1464,33853833920188962826453008),(1465,876597),(1466,302091525060802150676136673326),(1467,2150165698411241641351949769031684),(1468,1013430327178821792),(1469,1148554810352140457),(1470,1035947775090065607),(1471,572019281593229374),(1472,17593863946245),(1473,463918594066161671),(1474,314468810017979606455774847022),(1475,123709555318980),(1476,8449622215536397631693),(1477,851279846919291027),(1478,851279846919315603),(1479,123314344747336098625716290),(1480,279253416621113366),(1481,91882494582086001678884893),(1482,17614380564842425028692158333682303020),(1483,29139004497942),(1484,97927160843895160598741041),(1485,1121476580557750326),(1487,1040411787265081470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715265,get4 s2715265 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715265 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c1dd803d1545 0x1a5e11587d0823f 0x2cc28ac5150cdd 0xf840bc811f10ef) (w 0x1d54428872d0062 0x105c1e740318d7a 0x21460a9866e823f 0x193c0bc8b010a29)) (q (w 0x94a011c0230062 0xf7c14a89a5102e 0x223e29d8b4e8063 0x109c1a18b871181) (w 0x63c35e490f885a 0x1b524bac6d51267 0x2cc0bc89330a2a 0x46c3a3807a8a2b))) (q (q (w 0x52c094818f0326 0x5e401886d502ca 0xdf429d835716fa 0xd0c18585f30162) (w 0x243c1e883b90816 0xf5c1dd803d01f6 0xe4c42b40318a2a 0xfe408d814f089e)) (q (w 0xeec01e80fb0772 0xc4396851507ae 0x1e4481862c807b 0xf5c1dd82e70d7a) (w 0x17c018872d0a2a 0xc6011888f007a 0x25d201ec2390d79 0x19bc29f86eb106e)))) (q (q (q (w 0xee2018c0310c9e 0x2b544fb407b8816 0x14ec3a140b18e86 0x5e4238846701f7) (w 0xc439c870305ce 0x2c439c41938046 0xfe44eb87528163 0x171a185c179076e)) (q (w 0x45416b80d9055e 0xa6c4ea88c5139a 0x234c26886eb02a6 0x19bc455803f0a7e) (w 0xedc06583f90be6 0xe443b86d516b6 0xc2c27d81790166 0xc439c81930e06))) (q (q (w 0xe60c983bb0046 0x178a185c40d154d 0x19ba1abc8bb0b56 0xd744a4451596a6) (w 0xf41f383091182 0xe243a984250c5a 0x112c1c083830726 0x1d341fc844f0fba)) (q (w 0x57c1e085410e1a 0x9cc316403d8e5a 0x2cc06589cd0be6 0xb5a01ec03d077a) (w 0x113a139c1f103d6 0x44c295831b07d6 0x160c12380d90762 0x1f4450a43098baa))))) (q (q (q (q (w 0xbb413983090b6a 0x18c449c858b05d2 0x1d0c05884670a9e 0x57c28a818d007a) (w 0x193c0bc870d0e9a 0xe41e9872d07ae 0x1af40c987030e72 0x14fc37580230062)) (q (w 0xe61fd844a8063 0xf603180dd0225 0x64e15084cb0ab1 0x201a184c3710bc5) (w 0xc6e1e683e905f2 0x237c11982ab16dd 0x44c16b82d100d2 0x1ce426284d110a2))) (q (q (w 0x15443e386d5031e 0x1af407081790e9a 0x147c0c788c286bb 0x5e43e385550daa) (w 0xec614d866e8727 0xd7635e835d0726 0x249439c818f0da9 0x1e3a1c9c1791156)) (q (w 0x9c40258315116a 0xef60708a33024e 0x160c2d2869b1431 0xb243e885ad007a) (w 0xef617683bd055e 0x27c41578a6f1461 0x149c292826d04de 0x1d34058847108fe)))) (q (q (q (w 0xa6c1de40b18e72 0x1d9c17c83ee877b 0x20042ab83cd0a8e 0x134426780b1077a) (w 0x1d34125818f0e72 0x238c07081790e1a 0x1c7c35e835d0726 0x231a058c0230062)) (q (w 0x1c0c058435d847e 0x8c1ae86d5031e 0x2d1a058c6bd02f2 0x11c21c9c6a50196) (w 0x155c1fc8527120e 0x1b541c9825b050a 0x14f456a43bd8a46 0x1b540c3818d077a))) (q (q (w 0x8ca1dec46902f2 0x160c2dd80df00c2 0xb4410585b50b5a 0xc6c3b443eb85ae) (w 0xfac18dc15f0212 0x90412989a5017e 0x1af41de82950486 0x1c7c0bc870d0e9a)) (q (w 0x131426884cf0a52 0x2c437580230062 0xc6e294831a8047 0xb5c168820b039d) (w 0x26941a8831b04e6 0x1b5414a824104a6 0x8c39c86bd031e 0xc438f81790e9a)))))) (q (q (q (q (q (w 0xec42aa40238162 0x96a011c5230046 0xe4c56e85f31716 0x1af40c3818d1472) (w 0x54c14d82d10552 0x8c46386d50cde 0x8e0bc80b10dd6 0x63412d8b8d0be5)) (q (w 0x193c36a8b5b030e 0x9cc2aa40318046 0x231c1208523039e 0x82c0bc874d0062) (w 0xaa437585b705ae 0xa6c011864f05a2 0x1cb41ef87a48063 0x273c316869f0163))) (q (q (w 0x1b545ad818d1546 0x8c327817906ba 0xc633786bd0062 0x1af4337815b0161) (w 0x8e011864f0062 0x26aa018c34705dd 0x32c1dc40b18536 0x109c05683f68637)) (q (w 0xa6c4e8407b80f6 0xe4e2188a00868f 0xee44c2807b01a9 0x1f4a03dc40b07a6) (w 0xdde1f8837706aa 0xee21d8c52f0d95 0xef61fc84050f22 0x1a9a1f7c40b0fa5)))) (q (q (q (w 0xe6c3e943f19506 0x13744d944258742 0x1a9c257885888e3 0x15ac05786d48a2b) (w 0x145628a856f0da2 0xec428a85330d7d 0xfc61f886d08763 0x1a9a28ac52d0da9)) (q (w 0x229443f455180e2 0x14541d886c90a8a 0x15ae208878c8763 0x2c21d8c3b107e1) (w 0x16de32b83f18462 0x3406a45c78c32 0x1d1e15886be8d3f 0x1d9e1cc839f0fa5))) (q (q (w 0x1d9a3b4c43108bd 0x1e3e22f8465084e 0x6f624681970379 0x1e3c43e830b07dd) (w 0x2dec353478f87a6 0x215e20286568f4b 0x2b6a42ccb890fa5 0x18c2be48778a76)) (q (w 0x2a3408e487d80ce 0x223e064800f02ca 0x2b6a45dc7f10c6d 0x1d9c57548c38a6a) (w 0x20e436a49038816 0x1b1c1fc83811186 0x230e43b86c51206 0x152328c651074d))))) (q (q (q (q (w 0x1d9406b814b0552 0x1f4c212837b0c32 0xddc22b840b0cae 0x194431b86d106aa) (w 0xd541f7405586aa 0x8a41178b9486f7 0x143428f85470a92 0xce2117c4c50fe6)) (q (w 0x123c0d4888f15fa 0x1b0411786c9094e 0xd841c086770d9a 0xe6c30c837506f2) (w 0xfe4229837b0d4e 0x194402a86d11186 0x102c3b3405586aa 0x113a02ac055045f))) (q (q (w 0x1b1c1fc8381109e 0x51202ac05506f3 0x16e188805b0112 0xc461fc83810b2d) (w 0xf5c07b805b07a1 0xfcc0a7805506ee 0x113c1aa839d0fa6 0xc4431b83f90702)) (q (w 0xdd407b868080b7 0xc4431b805b0752 0x16e1aa83770886 0x1b1c22a84570f1d) (w 0x1bec458405b80b6 0x109430c85370daa 0x16c36888c30816 0x16c1aa865100aa)))) (q (q (q (w 0x21342cb806a80b7 0x230c02d86c50702 0x1afc1fc80550d96 0x102c21285c68623) (w 0xc4629c83110d8e 0xc44368822f06f1 0x142c11489a88623 0x234c30c886d0992)) (q (w 0x195c21286d10df6 0x20e4363840b045e 0x15143d8858703e2 0x16c36283110daa) (w 0x1b0446180550d96 0x1561fc83810d9a 0x15436982c50a29 0xcec22183a680ab))) (q (q (w 0x2d0202dc4fb066a 0x89c2d882298b9a 0x1b04471823b0efa 0x132c1f383810d9a) (w 0x8be262849b0992 0xf74188c7bd076d 0xd5624d80550702 0x1b1c1aa822f0da5)) (q (w 0xb2c3c3405b80b6 0x175429b86d509be 0x16c37982fb0d8a 0x1b3436084cb0992) (w 0x1b1202dc47f07ce 0xd56379822f8a6e 0x16e02d88a50ab1 0x14c436286f30639))))))) (q (q (q (q (q (q (w 0xedc173847f0702 0xdde24d805507ba 0x13ec19a833b074d 0x8b4497437786ee) (w 0x2584286802b065e 0x13144bc88f1126a 0x1b3436086c908ce 0xde624c83e70702)) (q (w 0xdee1ef88a70241 0x1a3c36a83550639 0xcfc036837b0d7e 0xee43c880c90536) (w 0xe0433b83df02d2 0xeac17982e700aa 0xd5619a84fb0676 0xd5450e807b0d89))) (q (q (w 0x12641bc838105ce 0xd5623f83770da6 0x2d0401380631665 0x1a6c50e8a490646) (w 0xf4c31b86c50de6 0x11a41aa83b707be 0x1541c086c106f2 0xddc369849908fe)) (q (w 0xcd419d83a700b6 0x137c0d8405b89f6 0xcee29a86ca8363 0x104430e405b80b6) (w 0xdde473894286ab 0xde621c843b0fa5 0x19721bdc04b13e9 0x13b42b1439d8192)))) (q (q (q (w 0xc940228306874f 0x15422f4307863a 0x57c4e843a988c6 0xfbe067889a8757) (w 0xfbc32e80c904c9 0xca1f7c0f707ae 0x15441f74033819e 0xf04162877a87df)) (q (w 0x18641aa82a687e7 0x32432e895f00a6 0xfcc01983b90f22 0xce1eb83ef0d8e) (w 0x1afa117c3c1045d 0xa9e11786d50ad6 0xb3c0ab82230dfd 0x247414d86c705a2))) (q (q (w 0x261202bc0570cae 0x15c512865d058a 0x1afc01982b10a8a 0xa9c1e8822f0daa) (w 0x22f2019c0f707ae 0x14fc01940578536 0x10c40b283a88067 0x15c432b88530d8e)) (q (w 0x1b44117854107ae 0x25c432b40338066 0xec436383bd0ef2 0xce1eb80330da6) (w 0xee2117c9fd0cad 0x10343e942a7858a 0x9c41228ab8858b 0x1054424878704da))))) (q (q (q (q (w 0x284c35f43558f1a 0xff429d853f0d96 0x1ec414782a111f6 0x1b1c32b854502aa) (w 0x1b3436083f9081a 0xa3e1a280330c6e 0x21c426a84670e9d 0x1e1c1d986cb09be)) (q (w 0x21242fc80d90a76 0x105448f83550b86 0x1b042c3878d03e2 0xcc31b83c10d9a) (w 0x1e620f8c8570f62 0x1e0410b86cf0532 0x1afa1aac5450ac6 0xd140f883b38a7e))) (q (q (w 0x1fc447d43ef8d8e 0xcc31b854507de 0x541c943ef8d8e 0xedc198803b01aa) (w 0xfbc14782a70066 0x1b441cf84588077 0x21dc36686c10956 0x216432b86c9051e)) (q (w 0x14c436983350662 0x2cc01986371552 0xa3e153803b01ae 0x1b1c08780331175) (w 0x18dc01d80d7051e 0xee15380b30066 0x176200ac0150d3d 0xd845928067115a)))) (q (q (q (w 0x55436686c10fa6 0x161c1a581f0851f 0xfe422587fd0836 0x195c0aa853f0d7e) (w 0xfda0f8c0330c6e 0xa3c0f883b7144e 0x19dc1e8853f0d7e 0x35c08a83fd0076)) (q (w 0x18dc32b8155021e 0xcc15380150166 0x1f4a0f8c03b06f2 0x1162147c427085a) (w 0x1864212808f006a 0x4440a7815100be 0x2cc0198637021e 0x59c01a886082a3))) (q (q (w 0xdd402f80690c32 0x2114140433586fa 0xdf419a8115029e 0x18dc0a880d707a2) (w 0xa9c3e980b30066 0xec0f886c7051e 0x7c4363803300f6 0x5543e1403b8cae)) (q (w 0x1b1c019863700f7 0x54632b803b07a6 0x19c0f8c8ad0765 0xff408781150bb2) (w 0x1b34360865702aa 0xe0c1c480330c6e 0xec1e986c702a2 0xeac0f482d482a3)))))) (q (q (q (q (q (w 0xa060af82b11396 0x2c942be892111e5 0x44c0318657016a 0x1b3436087f11702) (w 0x1b1c0a880330c6e 0x2482147c03b07a6 0x6dc36686c103e2 0x18dc14781090216)) (q (w 0xf4c36381510066 0xec1ea86d310ee 0xcc4a88636836f 0x6dc01d83d30d8e) (w 0x54401986370176 0x7ac04b40338cae 0xcc3bc403b85ae 0x6de20582c482a3))) (q (q (w 0x1dfa0f8c0bf0999 0x7dc10e428f86c6 0x943c9421d84fa 0x197a13ec825017e) (w 0xc2153c63f017a 0x7bc235834f127a 0x11fc59d42c58056 0x1b3c10b81aa866b)) (q (w 0x10744948759074e 0x1494482434f8a8a 0x97a1bac3cf0792 0x208417143798196) (w 0x6e4300437d88f6 0x6561be8195074f 0x11d2073c0e70d39 0x25bc35d43438686)))) (q (q (q (w 0xdbc1f487ba86fb 0x158c2b0820d09fe 0x1f141a888c9059e 0xece14a87b10a8a) (w 0xfbe06480cf0671 0xfce205840d1005 0x1e62213c0cb16bd 0xb442ac820b0696)) (q (w 0x10b64be88e305ae 0x1141388a7104d9 0xd341928a49078e 0xd443db43498692) (w 0x15143d8855514ba 0xdbc2a2855707d2 0x287a1e3c7870eb2 0x12743a5443982ea))) (q (q (w 0x95419487708877 0xca60a9801e84ab 0x26c2229c10905a1 0x1d74225844d07f6) (w 0x9b4518826e88ab 0x6760ce848c88af 0x2e1449183490b0d 0x139c110868f0516)) (q (w 0x1e2c1b7841d0562 0x22fc0d543498a8a 0x22941e341ab9416 0xac436086cd0692) (w 0x29fa1a4c6c50d7e 0x29242c1858705d6 0xbae27588710b6a 0xa6416781eb0aa9))))) (q (q (q (q (w 0x1d3c240826a891f 0x107417583c5048a 0x12e43ac81271166 0x192417e82610006) (w 0x1d5c1d682ea84d7 0x9ac15a855d1446 0xc25c82fd0c92 0xbb418e426b84c2)) (q (w 0x17541b9836709aa 0xd2c34642eb8972 0x15f21e2ca490b0e 0x1e6417583670e4e) (w 0xf3c1e483ad075e 0x16c44d485fb0f02 0x1e02175c5b506e2 0x19fa240c759042e))) (q (q (w 0x109a266c40b081a 0x126c544442781a2 0x13ce25c84f289db 0x47a28ac49b1485) (w 0xabc5c8411f85f2 0x12ae24f84aa8aa3 0x12822b1c5031731 0x12542c544a193c2)) (q (w 0xd5647a83548ad7 0x10b21c6c15b0719 0x130c04b442d919a 0x165e14c88fc8b17) (w 0x1f1a2e3c013074d 0x173614e809703de 0x161c04b82a10bcd 0x7460e881da8543)))) (q (q (q (w 0x107404b8af51245 0x155a0edc545083e 0x11ba2fcc54707d2 0x14c1c945fb83ce) (w 0x74c1ed81650242 0x21f42d8405381ee 0x3361b480cc8727 0x4d609a81370f61)) (q (w 0x18061b383650f01 0x123610782170919 0xc619180310641 0x2d72302c42b0c09) (w 0x10440e461d9282 0x19de20589948ca3 0x1a0617e841912d1 0xe32346c67912a5))) (q (q (w 0x454032823316fe 0x16042c186790b72 0x1e843d388bf15fe 0xa2414b80dd01b2) (w 0xac40af83ab0502 0x154a06cc2610006 0x6ac3cc89230802 0x15143c3828b0fea)) (q (w 0x22fc130800308fe 0x1e840f482b10f4e 0x199206ec3ab02be 0x23c206cc0dd01b2) (w 0xe1c11240dd892a 0x242420b8413065e 0x134452780968357 0xa0620c8480844b)))))))) (q (q (q (q (q (q (q (w 0xdd214bc5390da9 0x225427485d90b4e 0xeb436086cd078a 0x127429282fd090e) (w 0x21f4564832286eb 0x13bc2fe85ff0b66 0x169458e87c0870f 0xc8c01380630af6)) (q (w 0x15b41c383670436 0x1b0436683750daa 0xebc1d686c70da2 0xbf424584870426) (w 0x270a013c49d0a4a 0x12741e284e90f16 0xebc1d6852105fa 0xc2c01083a886cf))) (q (q (w 0x59436340218ada 0x132411d870086eb 0x155c2ac851f0a8e 0x1b040c988d30676) (w 0x175457c423b87f2 0xcee1ff84070536 0xc92189c3130791 0x1f7a1c6c2e90cea)) (q (w 0x120607081130086 0x16c42d382fd033d 0x120450a82d5044e 0x67e14c86bf0d9a) (w 0x67c240c82304d9 0x38413886bf01c2 0x195a0cfc2d10d7e 0x18dc299819f02a6)))) (q (q (q (w 0x1d1c36a419f8762 0x67e0cf852d0a66 0xea40a788a505a1 0x1b54158878d0822) (w 0xf74299852d0d7e 0x67e0cf86d10ade 0x67e0cf85310d89 0x1e621d4c0330da9)) (q (w 0xabc3ee84010ce2 0x1eba1d8c15f0556 0x56c3e1457b8536 0x67c36386570bfb) (w 0x21043d286d48bff 0x1b1432b840502b6 0x19c60cf86c70a62 0x19c436883910bfd))) (q (q (w 0xf842ffc19f0d8e 0x19d649885848ce3 0x67c36388570895 0x1b540cf86c70832) (w 0x19c431b815f0a5a 0x1b120cfc19f0d8e 0x67e2ff819f07aa 0x5bc1fd83550075)) (q (w 0x23ec3ac844b0eba 0x15140af88ff0502 0x22944cf416f8832 0xcc36243558cae) (w 0x17fe1c8807a87ab 0x1452338c3830899 0x229459681db055a 0x1b2c01986c50d82))))) (q (q (q (q (w 0x2c41cb41db8da2 0x17840f585e71682 0x16bc15088ef0b96 0x1bcc3c183c51352) (w 0x158420f82b315b6 0x1b3443987811252 0x151436286cb0d82 0x13ec0cf86d30066)) (q (w 0xe5e29e81db0886 0x149401388e706cd 0x1b0436688890eae 0x2262013c19f0da6) (w 0xe045a083230f82 0x18dc1ef816508ba 0x16a42e583f906aa 0x2e142ea85af0f62))) (q (q (w 0x9c208841d0aba 0x1b3456d86f3078a 0x110c27d82610d82 0xcc362819f0da6) (w 0x14f436584e909d6 0x9e29e81db072e 0x8543e5804706cd 0x1b2c56d86f31112)) (q (w 0x1b04130816f0a7a 0xcc36284190d9a 0x10643c0819f0da6 0x1b1a0b7c0330d8a) (w 0x113a013c16f004e 0x5be202829b085a 0xa5a0edc1510d89 0xdd40104027804e)))) (q (q (q (w 0x154a010c3df0886 0x85620084490696 0x8ba14bc2af0b01 0x5ba117c6c7082e) (w 0x195c0ad89fd0826 0x8be11786c70d82 0x76a1aac15b02dd 0x8601081db845e)) (q (w 0x1afa117c16503b5 0x8436a802713a2 0xe7408d4021914a 0x11743e981430106) (w 0x76c1ef81b716f2 0x1e4421808f0112 0x55c30c83a5112e 0x8bc32b81db0042))) (q (q (w 0x1440d740218d4e 0x110c56d85ee835f 0x1b1435f86cb03b6 0x6de0cf86d3004e) (w 0x156c01086370a6e 0x28ca1b3c3a9045f 0x1b1407087870882 0xac41b380270d7e)) (q (w 0x1afc365822f0daa 0x8be0108637004e 0x1afc15881e107a9 0x12a40108637004e) (w 0x1b52010c6a7045e 0x8611780210a6a 0x76a02ac0550771 0x16c3e941e18122)))))) (q (q (q (q (q (w 0x197401086d103c2 0x78602a80cf0192 0x7841d083f10c31 0x1b440ed80550f22) (w 0x38454740558042 0x1afc02a86370d8a 0x16c2124055804e 0x8436880550c32)) (q (w 0x8ec22e405583b6 0x1b4432b88a502ce 0x2bac02a81db0d8a 0x10dc010819f0da6) (w 0x16dc368405583b6 0x15602a86190042 0x67c369802115d5 0xf2c1c587d680b7))) (q (q (w 0x151c0ef850d06d6 0x884265822d0a42 0x1324166855483c3 0x14d40db422f8716) (w 0x1b5402a83df0c6e 0x15636a853703b6 0x24a420f84cb0541 0x1b3401986c51352)) (q (w 0x1ccc0ed84430d82 0x1e1c15b82b50a8a 0x1bec3688ae90f02 0x9c35f80550042) (w 0xd22010c19f0da6 0x11fc02d878702a2 0x9c35f82b10042 0x10cc43d402180aa)))) (q (q (q (w 0xce2518712804f 0x9ea02ac34d0fdd 0x16e2a68245056a 0x14420a8c3b504ad) (w 0x16440618127055e 0xa40c185a10b3e 0x6de4c68594833f 0x76e3cc822706fd)) (q (w 0x86211dc15f0229 0x84427581990d46 0xa344684211856e 0x9bc1078aac8433) (w 0x25a12bc23f0ed6 0x13c13a427b853e 0x7bc129404f80a2 0xad614e80970543))) (q (q (w 0x19d2166c15f105d 0xcbc08780bf016e 0x247c0e54349823e 0xdae54e862686cf) (w 0x18a21bac29906e1 0xfe449243979536 0x113c202862e873b 0xed620286548753)) (q (w 0x10641eac9fd0cb1 0x10b617c82ea884b 0x17e40b745118afe 0x153602f811282df) (w 0x20c22a9c4131605 0x23622bfc23f0166 0x134c2ac4591853e 0x16561558a1489a7))))) (q (q (q (q (w 0x238c26284c903b5 0x2c3a0edc22d0ab2 0xa42c142098412 0x93c47487d101ca) (w 0x1f3c13788b9049a 0x167e11f82610006 0x19822d4c9970cbd 0x247431745b78536)) (q (w 0xa1446545cb8a8a 0x1fec09787c88bc3 0x49409f4619898a 0x2341618148824b) (w 0x52614d865e827f 0x28404e81f9010d 0x7400c85c6810f 0x2862a58774813b))) (q (q (w 0x14a412389f11169 0x197a0fcc2610006 0x15c32f42c38bfe 0x171e272892280af) (w 0xd1a314c3270f65 0x2b4171463782a6 0x197a056c98507ee 0x2b41db43f7880a)) (q (w 0x195e14a89d0815b 0x15522d7c5af148d 0x93a32ec29d14aa 0x8fc1a387b1026e) (w 0x20a430d46758536 0x54c4ed469d8dce 0xc161828ab28d3f 0x142a14bc2ab052d)))) (q (q (q (w 0x13245a0450b91aa 0x133c2ec46a3898a 0x3044e0857d0ebe 0x156429085470172) (w 0xa7c4db85570d86 0xd8c42546a7847e 0xd8e14f86a70aae 0x44221fc43f15ed)) (q (w 0x1af235fc067017e 0x10cc1f946c1886e 0x117a219c46308ca 0xe641f988030852) (w 0x22b2214c30b0866 0x14ec4b144338176 0xee01d82ca8d8b 0xeb4400822f0811))) (q (q (w 0x17e421146c78a42 0x1b1c1e683cb05f2 0x21f408981530592 0x17742ef85a71432) (w 0x110c0f087d10b62 0x11fc29783e506fa 0x1ae408386b50d56 0xac415586af01c2)) (q (w 0xec435841e1855e 0x14941d688ed1392 0x2c7c17e888d079e 0x1ad435581e10d66) (w 0xac435780e10d72 0xa544b287c483c3 0x23fc13989a886fb 0xd4420f85e702ae))))))) (q (q (q (q (q (q (w 0x9cc21689108763 0xec447b865502ae 0x1f1453287b106a2 0x19dc2a28021052a) (w 0x200c30b86bd07ce 0x117c1cf83a50ada 0x1ddc35a86ab08ba 0xf96358816507e6)) (q (w 0xbac3b9865d0041 0x151450280cd0a52 0x1eec2d28b348847 0xffc32a442d8b66) (w 0x13ec35a86ab085a 0x1dcc4524677868a 0xd3a211c423012e 0xeb43d888ef0eae))) (q (q (w 0x1aac211842d0cee 0xd142a284fb0d6a 0x1d6415682b30562 0x10ac35e88030f02) (w 0x1ddc1f28411086e 0x259a1a7c6b107e6 0xf9637783d702ca 0x20fa211c1650851)) (q (w 0x105c33844298a5a 0x19de4ab811c885b 0x2b12363c2951059 0xb4416b820b0fca) (w 0x1b2e34d887c8d93 0x112a366c4cf0ab1 0x14c41da8b270852 0x10a621b845a876b)))) (q (q (q (w 0xb52285c4e70a15 0x127444a46cf958e 0x2f43f246d185fa 0x79c4b246d382a6) (w 0xa4413982d70f8a 0x61e0c380208523 0x8212cc2590041 0x96c010425d84ba)) (q (w 0x346068802084b7 0x35212fc25f0041 0x31c01040d58496 0x32e0658020818f) (w 0x82069c0d30041 0x63c010418d831a 0xa8e12582a2831f 0x8236ac7730041))) (q (q (w 0x201401046f39146 0x7f60fe80208df7 0x8237fc9170041 0x22dc0104727924e) (w 0xb6e16d80208e8f 0x823b3c9890041 0x3c401046838d06 0x1dce4f4802081e3)) (q (w 0x823bcca170041 0x294c010477b94be 0xc6e18d80208efb 0x823bfcb2f0041) (w 0x654010478f8f36 0x1e464b68020832b 0x52213c4270041 0x224c01040158496))))) (q (q (q (q (w 0x5460a880208497 0x267a010c3790041 0xac43d088bf15fe 0xe8c051437982a6) (w 0x1d641b787748147 0xc8a1d1c5450ac2 0x1aba3bac601019a 0x1c4c38a8343094e)) (q (w 0x25c46589550986 0x14741a984788687 0x2354522479b89ae 0x280c28488db04f2) (w 0x1ccc3c08787012e 0x101435342798a8a 0x105c1b184488a13 0x10142ab84bd0a12))) (q (q (w 0xd8e14f82610006 0x20f21bac28b06e9 0x2d45774449819e 0x160c48984d48a13) (w 0x16042da88db0bee 0x66c12283c510e2 0x13ac138826d090a 0x12743ac88af0f0e)) (q (w 0x1d641ff82b88337 0x1ec215cc7b10f0e 0xae614d82b9080e 0x1ec404b85f90d0d) (w 0x17de0f585fa89ab 0x4242be875d0bb1 0x247c22a45fb817e 0x1a9e47d879888ab)))) (q (q (q (w 0x1b6a3aec6c30db5 0x14cc38d871f015e 0x1c543578a830a5a 0x1c423d2c71d0a5e) (w 0x27ba3d2c7a500ae 0x1e943ca47af852e 0x85c3e747958e3a 0x131401747a58426)) (q (w 0x155c4db85590a92 0x2cc4df865e8f67 0x34434186ae8f6f 0x112c20b816e8f83) (w 0x1abc35889910caa 0x1f0e291855482df 0x15642ab84fd10f1 0x56c355816e8f97))) (q (q (w 0x110c20286b10caa 0x2d8c5b3819c82df 0x25c1398308833b 0x19544c881530aae) (w 0xacc2a286ab0d6a 0x19544c8899f055a 0xec1684309883e 0x165c07486168077)) (q (w 0x1f4429c86a88fa7 0x15b44d783f30fa6 0xaa4406803b0d7a 0x54c14d82d11262) (w 0x1ac43e686ab0d6a 0x14f44b147d392a2 0x3d40b288e1069e 0x1ec456882a907f2)))))) (q (q (q (q (q (w 0x1ddc358855b0eb2 0x1af42b68422869f 0x27f43588777069e 0x19543e986350536) (w 0xf9448c876e869f 0xf961e9843101ee 0xe4a211c9d50ca9 0x219c4be81130416)) (q (w 0xfe40a988e3118a 0x1aac35a80b50772 0xf4c05983e50c6a 0x18d406b84230caa) (w 0xe044d0439387ca 0xb9c190831d1012 0x26443d84423876e 0xf4417b842307f2))) (q (q (w 0xf9431a86c507a6 0x10c41c985370d7a 0x155c2a381da8727 0x1aac35a899110ce) (w 0x54c08a41db8caa 0x117401a865500be 0xe6c0b38435011e 0x22c04340358166)) (q (w 0xfbc0b480cf00da 0xcc433980350c6a 0x5a409180358736 0x1b4039867680db) (w 0x1ae201ac169006a 0x26440ed87b1020a 0x10d4579846307f2 0xe6c01a863502ce)))) (q (q (q (w 0x15b44d7403586c2 0x101c1ff8ac080db 0xaa403686bd0f62 0x2c416886b90456) (w 0x1ad44c883f102ae 0x185c32a83610d56 0xec430b4035806a 0x117404b8a65074a)) (q (w 0xc242ab863502ca 0x26441a78411083a 0x110c35586b50a8a 0xd41f983930d5e) (w 0x258c17e831080e7 0xfcc1c085350d66 0x1abc03986bd006a 0xd41f984290726))) (q (q (w 0x1ce03986bd0ada 0xc9417c802513f5 0x90c1db82e7063a 0x94c127840707fe) (w 0x34432a803f105a 0x1ad405989910dde 0xee41c083f30d56 0x218c354402587e6)) (q (w 0x18142b885390caa 0x185c1d08167013a 0x18d41dc80b3139a 0xd41f98541004a) (w 0xe4c357807312de 0x117421b8570804b 0xfcc2a0816908ca 0xfc430b8025006a))))) (q (q (q (q (w 0x21e03986b90caa 0x24c44068af90d81 0x1aac35a84110f9a 0x21c31a89a102a6) (w 0x19544c883f10c2e 0xfcc03986b9004a 0x961c986af006a 0x1af41b9833b0f61)) (q (w 0x1ae40f086a90a72 0x54c16886ab0d6a 0x1abc01283df0c6a 0x1a6c0ce40358726) (w 0x1acc4b182fd16ca 0x15b42b384dd09e2 0xd3c20883090d7a 0xb44154820b006a))) (q (q (w 0x19544c8886702a6 0x941ef86350d56 0x1442012c3930d5e 0x131c19740358a8a) (w 0x21e0b7865480e7 0x21a045c3751295 0x21e01286b10782 0x1abc04ec5370d79)) (q (w 0x23fc3534105810e 0xb5c20083fb03d6 0x1ec43e2815f14ca 0xe20b4c545052a) (w 0x1e942b0416f882a 0x17c36c8320833b 0x4120edc11b05ee 0x41601286b11076)))) (q (q (q (w 0xef44c887b10139 0x94358810507ae 0x27f2043c0870d5e 0x151c227835506ca) (w 0x264404ec4050aae 0x21c31a815f0caa 0x9601286b10d56 0x19c0318ac301d5)) (q (w 0x9451b86ba810f 0x9429886ba81d7 0x107c1598b74820b 0x21b44398561155e) (w 0x151408286af0d56 0x1aec29786b309be 0x20641db41e1804a 0xe0431a880905fa))) (q (q (w 0x117c22d816502ce 0x414357852f0d66 0x9435d856f07ba 0x26440f086b913ba) (w 0xed435840eb81d6 0x3ae01286bb01d6 0x104435e8ad10eb1 0x1aec299852d01d6)) (q (w 0x49c4c54025804a 0x416143878481d7 0xde20f0c3910a0d 0x162143c153101a) (w 0xc2626f850b11d6 0x1daa188c4eb0f0d 0x26da19dc7cf008e 0x22fc57f434f8a46))))))))) (q (q (q (q (q (q (q (q (w 0x10d4230435585aa 0xf4457828686c3 0x197c143c2b102a6 0xde6158899e86cb) (w 0x2e5c33643938cda 0x2cf21cdc64d01c2 0x1611f8005014a 0x187413483af1119)) (q (w 0x8ca134c2610006 0x17242de81570a02 0xb44167812703ba 0xbf43c182690902) (w 0x98400189410c92 0xec64e780248743 0x2d220cec2b70339 0xacc4d442b78a7a))) (q (q (w 0x24ac4aa873310e6 0xed62a2822109be 0xed41dbc53d0c89 0x191c00484fb056e) (w 0xa6c31742b78c9e 0xf963418024877b 0x2af420f81d70bc5 0x22a411441d783d6)) (q (w 0x107c1b642298bb2 0xb2a1b6c60109d2 0x75c11482cf043e 0xdb42ea803b02ae) (w 0x25c5328977080a 0xf14317829b0f62 0x191c004849d05fa 0xadc29e86450a8a)))) (q (q (q (w 0x1643b141d78c9e 0x62c012405989be 0xade25680248317 0xfbe2a283bd0aad) (w 0x111c2e08b930bcd 0x25c16783510bc6 0xfbc1f483bd05a2 0x1e1c275848f09d2)) (q (w 0xaa432380090eb2 0xeda1f8c3b70a8a 0xaa41f8878709be 0xfce40b855687e3) (w 0x193a20ac7790049 0x921f8c3f10582 0x16c01741a7834e 0x1b0c3e380c10266))) (q (q (w 0x15143d885cd033a 0xac41d9402f853e 0x1e603c80248267 0x920cec3950969) (w 0x58c57b44238952 0xdd446a890c8853 0x5bc2ea832f0076 0xee2a28161071e)) (q (w 0x920c6c18d0049 0x61c01241c98392 0x1c60388024830f 0x9222dc4af0049) (w 0x63c01241a98352 0x31e063825c831f 0x6f20dfc1bf0049 0x920dec4df05fa))))) (q (q (q (q (w 0xfcc36144619506 0x7160e2802487e7 0x188c058c0b10cc1 0x82610487ce88c7) (w 0x12be31c889f0d39 0x202c1a0836f09e5 0xd2c05044b58a46 0x29ac475856114b2)) (q (w 0x12c4fa820f044e 0x82c30f40a186d2 0xb5c02082d10da6 0x2f41498115021e) (w 0xd2e0148b6c841f 0x13c63b584eb8676 0x140624d84a50e81 0x141e5668abb0c81))) (q (q (w 0x155e06883df14e9 0x19840ab83b10c45 0xec6068855701ea 0x56c13086110049) (w 0xec61d880d102c2 0x18fa2abc0790231 0x69401241d783ae 0x9640fa81fe834b)) (q (w 0x7d604480170576 0x1642b288730141 0x2d3426f85150362 0x199c32d83a50cd6) (w 0x7dc101809e80b3 0x1994044805903ea 0x9840a9869f0cde 0x7941548507029e)))) (q (q (q (w 0x14f429c80170576 0x1661d883f10762 0x16404fc5331595 0x28e401240598762) (w 0x7a02cc0590143 0xa9207fc0ff0ee6 0x96c00f816d82da 0x3fc39387730df6)) (q (w 0x1660a98059004a 0x14e402c853f03ad 0x1661d8809f0762 0x27e267805501b9) (w 0x29f42618175012d 0xadc29b85f305c6 0x15b421740dd874e 0x18241bc801e81ff))) (q (q (w 0xb8c04c81750a7e 0xbd420680ff0be6 0xe9c06e86f707a6 0x94258851281bb) (w 0xe9c297856f09f2 0x2da207fc2e303b2 0xe9c36886930952 0x26401286030c12)) (q (w 0xd4c19880ff0e16 0x156c17180dd06b2 0xbac17e803481ff 0x54c47f403591ee) (w 0xd420f84d51352 0x5d410f809714ca 0x26425185450886 0xd429986a0806b)))))) (q (q (q (q (q (w 0xb642f281b901fe 0x180c17885f1068a 0x1a9201ac2e301ba 0x3fe17180350a72) (w 0x14d430584970b11 0x180c04c80ff0c12 0x15b417885f101ba 0xe9c17180350d4a)) (q (w 0x3fe0e18024806b 0xbd20ebc2b7074d 0x162c53e4035806a 0xd4171817503ae) (w 0x75e29c867a806b 0x14b4385843b163a 0x1a943a5856d05fa 0xb8c1d38099006a))) (q (q (w 0x180a01ac0dd0c06 0x20cc00f40dd8a76 0x16cc2fc803883b3 0x5d416b82330b76) (w 0x17940dc815f0a9e 0x27dc0f782e305b2 0x119c10d88f1099e 0x17c430582e7125a)) (q (w 0x2b9c06e80350c7a 0x14c435040dd85c6 0x376171860301ba 0x2620fac4b10049) (w 0xb8a06ec2e301ba 0x5bc48841f78132 0x5be2a2841911f6 0xcd20ebc0e103ad)))) (q (q (q (w 0x12a430584670436 0x154c089805f0386 0x133c0b786a503ae 0x1fec11181eb0416) (w 0x57c0ba843902e2 0xb642f281b9074e 0xb8c0bb890105ce 0xd431e81f70be2)) (q (w 0x182a0b7c02501ba 0x17c45718177892e 0x17c429781768387 0x14f433d417782de) (w 0x5dc3858ae10dae 0x7dc0b784910386 0xd431e82e301ba 0x5be05e801e81bb))) (q (q (w 0x5de01a81d90c79 0x15620e1c4050c65 0x12b423b84c302ea 0xe9c0bb81c3004a) (w 0x18f406e82e31202 0xd61718099006a 0xd8206ec4930805 0x12dc228417582ce)) (q (w 0x70e14a877a82ef 0x1eea073c0e70329 0x12dc1bf41958972 0x7de27385c683af) (w 0x9520ffc3e7128d 0x15145324203892a 0x96e181836c84ab 0x9aa152c4c90ac5))))) (q (q (q (q (w 0x128c1c6426b893a 0xb8e233856a8577 0x9211bc2370049 0x129c01241898312) (w 0x8e611c802485d7 0x9211ac2350049 0x1d4012407780ee 0x1be037802480eb)) (q (w 0x920d0c1a10049 0x64401241a38346 0x6ee0dd80248323 0x920d9c1b30049) (w 0x71c01241c18382 0x71e25c8386804b 0x11ea172c2e503a5 0x14e401142f5831e))) (q (q (w 0xcc615b847a8607 0x22621a2c40f0efd 0xcf629f8603067a 0x10142be88d30b61) (w 0x5fc0be834b014a 0x86a1a9c7c70d86 0x151c1eb8799025e 0x2234295874f0c06)) (q (w 0x119c49a85e505b2 0x10142e4421b893a 0x86a053c0a71002 0x5f42f282d906a6) (w 0x1f1c0bf80a70166 0x119c11f83770d86 0x2a2a053c107093a 0x18242e280a70f4a)))) (q (q (q (w 0x119c31e849d067a 0xcfc1998035068a 0x5e4261837c814f 0xe9c15b833108ea) (w 0x14d4305417f806a 0x7a053c0a70437 0x17c405385f3132e 0x86a053c44302fe)) (q (w 0x167c46088e90742 0x179433a823f137e 0x1b2210dc29f0946 0xc940ab85f30c02) (w 0x11ac0ff86150a72 0x20b402f8079099e 0x2cc3b782531532 0x179416c8a7501ea))) (q (q (w 0x180c10d8609053e 0x7c251868505ca 0xce4053863d07be 0x17c449d8333067e) (w 0x1dfa053c10702fe 0xccc19f83bb0402 0xd405380d10132 0xadc17a40a7820e)) (q (w 0xe9c23087ea81eb 0x26419f8333006a 0x26608380a70e16 0x1832053c1a704e9) (w 0x20b20bfc09903b2 0xefc05e829f07f2 0xf4c01a80d5003e 0x2640bf863d0c1a))))))) (q (q (q (q (q (q (w 0x9541b58176803f 0x185412080e90be6 0x93c12981ef06a2 0xa543638a99139a) (w 0xe9c0dc85e505b2 0x7c30180990c1a 0x20ac04c860d02de 0x18f200fc0990c1a)) (q (w 0x134a00fc01f02fe 0x28a42f940d58802 0x5be04c860d0a5a 0x5fe2b781f50a85) (w 0x5bc31e81d987ba 0x1d6c3858b9b074e 0xac411e416f8e16 0x7bc18782d083df))) (q (q (w 0x23545b841ef8ca6 0x91410984b483ff 0x7ba100c26d04e2 0x7be04c860d0652) (w 0x182210dc4a302dd 0x108c5cf853d16d2 0x18340f78603074e 0x23b419a423d8132)) (q (w 0x15e41e7855d075a 0x1c0417e80e10902 0x24c303426d88ce 0xbf419a8203075a) (w 0x1d9406242038d36 0xcbc2c7894d0222 0x1a0418b88a90b86 0x6d419189450406)))) (q (q (q (w 0x24d4489826d0c12 0x179416c82fd0d36 0x182c233801f0372 0x264306821b047a) (w 0x3160b781ef0c06 0xac41a0821f0401 0x3142f841b98a8a 0xe9c01a801f01ea)) (q (w 0xa4c558820e806b 0x69401a40c5817a 0x7be0a980c481eb 0x1e62051c2390145) (w 0x100420d84450a16 0x8d40f142018a8a 0xbc423c420f846e 0x29e4435421b89ae))) (q (q (w 0x174401842358c56 0x17441c28b40847b 0x18c43e85850bb2 0x29dc13a426d80ce) (w 0x25c38f42d9834a 0x15e4241881485cb 0x11da187c52501c2 0x1c401a432985d6)) (q (w 0xcce17e88868663 0x93c19cc0290305 0x16b414682410dca 0x10344c1428d8b3a) (w 0x124088433d8816 0x2ad44ac4045808a 0xd2024c7210e52 0x342076c0f301da))))) (q (q (q (q (w 0x186443f80b30fee 0x4460c682da81e7 0xcfe36180b30c31 0x64617581911041) (w 0xb6a1a2c213064d 0xf9437f4353831e 0x14b4276872c86c3 0xdae297872308ce)) (q (w 0xdb605986c301a1 0x24040a7890b04b9 0xeec007800d113a 0x70c158836d122a) (w 0x1ca40fa895d0e5a 0x11a429986dd06d6 0x14cc58686dc801b 0x360068720801f))) (q (q (w 0x239408e8347141d 0x14b439683bb05e6 0x1b7400780b3001a 0x1c4585400f8a66) (w 0x23920e1c11d0242 0x3a0e1c1c3113a 0x32007c1c3029e 0x361f0800f06a6)) (q (w 0x3e07c80ef02dd 0x75c0f587e106a5 0x25ca07cc6f10e42 0x10c13b8323041e) (w 0x87c15f84dd10e2 0xbf42a288990f06 0x8a40ab80f882df 0xa6c04b84c302de)))) (q (q (q (w 0x9842ad85730d16 0x96c18b832f0b56 0xed439482fd078a 0x3e600687250de2) (w 0x23bc261816f03ad 0x16ac07c85e70b0e 0xbf418b83c5065e 0x96c2a2868b04c2)) (q (w 0xed4394855b0ae6 0x3e600687250de2 0xac41a0848f04d5 0x1cac2a280f90dba) (w 0x34395849d001a 0x5be29e872281f3 0xbc33041c381f2 0x11a40e186dd0e4a))) (q (q (w 0xac434783c6805f 0xbe017835283af 0x1ab434784cf0329 0x15141a081cd0516) (w 0x1a3c12a84f2839b 0xac42a2848f0682 0x107420f81cd0b6e 0x1b7401787210f16)) (q (w 0x1bc42a280f90386 0x188c06b8556805f 0xb3c0a7815711be 0x9843c440f985a2) (w 0xabc07c41c3805e 0xa1433081c30dba 0x262a07cc0d10efa 0xb3c09389410412)))))) (q (q (q (q (q (w 0x736157823f0676 0x1bc407c82950cd2 0x3e6017872d0e4a 0x7ae1e683690795) (w 0x65c0d383330e45 0x82629a8722834f 0x1cb4006872b093a 0x17ac19a420f805e)) (q (w 0xc8c190828f058a 0xbf40bc81bf00be 0x31e06380348453 0x6ee03880770376) (w 0x2314131c26304d1 0x239408c814f141e 0x13440dd81bf031a 0x27dc31880d105da))) (q (q (w 0x226449a822906ba 0x108c390872308ce 0xbc39286f1056e 0x83c0e186dd09f6) (w 0x5b208cc00d0e56 0xd843c78187022e 0x5e4585803506ba 0x940e0807100ee)) (q (w 0x960e186dd0232 0x1c403b81b3018d 0x1c8444c8722818f 0x82208bc2b70846) (w 0x65c0c787211132 0xbc396817906ba 0x8ac05841198392 0x20542cf80e50ebe)))) (q (q (q (w 0x31c3118295047e 0x1c94378811900f2 0x65c08b81971172 0x960e186dd004a) (w 0x9411c822308c5 0xd740e78a3c804b 0x2c61be84cb0dca 0x1ca427f870102dd)) (q (w 0x149c0588503004a 0xd74463837d0dba 0x1ca407c802f0e4a 0x147c2aa40b1804a) (w 0xbf4448890509fe 0xbac0cb8723034e 0x1b740e481bf0922 0x8c431180790446))) (q (q (w 0x3aa063c0250e52 0x60c2cd82970676 0x31c11f8aa10052 0x1bc40f3828d0b4a) (w 0x5e414a80f90e4a 0x1982063c7210162 0x2a8401487b3026e 0xa5407c8725047e)) (q (w 0x1f8401287290162 0xbc3968669018e 0x11f2017c72106a6 0x11a4024855905ce) (w 0xbc0688729098a 0x2c6006872b004a 0x167c3d583a1064d 0xac4e080b10c4e))))) (q (q (q (q (w 0x1f2402485230a42 0x41c39286f110fe 0x127c356846901f2 0x94394802f098a) (w 0x1282024c00d0e56 0x102446d82ed03ba 0x5e444188ab069a 0x3442d885ed04be)) (q (w 0xa5414d829906ea 0x1c943788049050a 0x131424f86ad01f2 0x1cac0128729005e) (w 0x70c36e400d801a 0x1bc04d400d801a 0xbe1598310804b 0x1dc43c080950a2d))) (q (q (w 0x151423388710ac2 0x13440be846e8093 0x26e20c8b60812b 0x1440f181870391) (w 0x8dc28e40518346 0x80a058c2b709b2 0x24d44898323051e 0x119c24e82fd036a)) (q (w 0x14602881c0818f 0x7400c80130069 0x6630284350027 0x760388077003d) (w 0x7e0d2806f037d 0xcba072c00d0e21 0x16431c40eb8f3a 0x17dc3e840f982be)))) (q (q (q (w 0x85c2708518822f 0x67445882cf0996 0x288c5bb41198462 0x464035828f0fae) (w 0xa43d989771492 0x46636187c7039a 0x67435184cb15d9 0xe6427a4137872a)) (q (w 0xadc0c7879b0026 0x84c4fa416d8ada 0xaa42388b64830f 0xa4422389b68347) (w 0x6ce2678924834f 0x4141278b59039d 0x67c0d381b68377 0x2a841ae8029047e))) (q (q (w 0x70e0728640834f 0x1720eec4a50c95 0xc340d4806f0206 0x13c414b858c80bb) (w 0xce2081c0290186 0x1ab43728105098a 0xa4411385a306e2 0xa540af81710356)) (q (w 0x5f4002810282e3 0x28642be4103834e 0x40c550417d8b4e 0x812081c36306ba) (w 0x13c41ae420386b2 0x83e034885a8413 0x2a8210bc3910751 0x31433542098412)))))))) (q (q (q (q (q (q (q (w 0x1982115c7050453 0xa6c04e4237818a 0x63c15b80fe813b 0x4400b803484d3) (w 0x20cc33540118036 0xc0628658802f 0x2760ad809c8037 0x6e32c81530035)) (q (w 0x9de111805f037d 0x2052146c09d0c5d 0x1a34406428f915a 0xb9e04e8658858b) (w 0xf416242ed8006 0xc36004828c858b 0x262188c5930ba1 0x247c3ea4099819e))) (q (q (w 0x10e0218320819f 0xcce47f803b03fd 0x12f425c83410bad 0x157c56785648673) (w 0x83610684f286c3 0xda612080eb05ad 0xdae29884050cd9 0x1cb20bfc3d902fd)) (q (w 0x1bc01a436d8a6e 0x14e430805286ef 0x1b0c1bcc53f0dd1 0x19b432680bd0526) (w 0x3f454a437d8a62 0x59402940fd81ae 0x3f41ed83d107b6 0x1cac1be83f90862)))) (q (q (q (w 0x1d52029c36b0a62 0x14c402980fd8a6e 0xbbe01582ee80a7 0x19b217dc2fb0841) (w 0x4521b5c64d1066 0xa4c0af89d5010e 0xdac3954087817a 0x78e00881e286d7)) (q (w 0x87215ec0110579 0x44056421d8022 0xdf600889ba815b 0x72008c01100a1) (w 0xa4c25940518192 0x2e4060800a86ff 0xa4c3d8400b847e 0x14e336805301fa))) (q (q (w 0x14a060c9970ea9 0x6bc0e440538a62 0xda43b641af8382 0x7262f3829502a6) (w 0x72a1b4c3510f89 0x7262ea81c902be 0x19b21b4c54506d1 0x1c241b481c907fe)) (q (w 0x1d443aa864d0e92 0x1c743aa875106e6 0xa7c33641c980a6 0x7263aa81c90f62) (w 0xcbc43e873d0475 0x57c4bd84171412 0x1c741cd86e88477 0x14e40e4436980a6))))) (q (q (q (q (w 0x19f44a641c986d2 0x28ec200832f0692 0xd260af85451082 0x15521b4c4c70475) (w 0xe1e2a287b10d0e 0x19343368acb1629 0x160c3f282ca871b 0x2b2c05e850905a2)) (q (w 0xa543a487090cda 0x19341c6806700c6 0x13321ccc0530e3a 0x59c07482c1087e) (w 0x1d8408786e901ae 0x1c743368acb017a 0x19341c68a7900a6 0xdac0e483990eaa))) (q (q (w 0xb061fc86888393 0x19b2032c0650b05 0x32404c40c18182 0x28a064c0890133) (w 0x215410340838106 0x78a040c0810312 0x19fc0468189825a 0x58c214814b028e)) (q (w 0x5043f6802c840f 0x4fc14181e2805b 0x20415e8207005a 0x101403c81630106) (w 0x1f4092402d8472 0x1f60448025028a 0x78c33f80850145 0x51c04681290256)))) (q (q (q (w 0x1e40b184290296 0x29ec03e8035104e 0x214c3a88239005a 0x18ac0b182a3080a) (w 0x3040e4841102b2 0x19b44fe829302b6 0x242c34b82d6805b 0xa4c36685d5052a)) (q (w 0x1f620b8413080a 0x2064af80990245 0x594374857f0235 0x1cac1ef844914f6) (w 0x29ea041c1c9005a 0xee2042c11b1372 0x13141ce83df0afe 0x1ba40e487510e6e))) (q (q (w 0x72044c02d0e56 0x11240418a7b029a 0xb439583df02ca 0x1dc53d40838392) (w 0x24404c8085023a 0xf7c0448083099a 0xb439581c902ca 0x2ac064811c8107)) (q (w 0x5941ef823900f2 0xc2c3028aa4810b 0x5941ef856d0f52 0x23c266845c8113) (w 0x1e405580850286 0x55c31583a50472 0x5940448755068e 0x1cac1ef80830dd2)))))) (q (q (q (q (q (w 0x20e33681c9005a 0x59453a8051119d 0x1cac041808587be 0x72016c1c9005a) (w 0x55c1a3401d81de 0x1994348866e8107 0x16a438f40898cd6 0x23e0708b96811b)) (q (w 0x14c046891b0111 0x23420c802d0a5e 0x2243cb809180a6 0x1d4a051c02d0a5e) (w 0x224048864f0bfe 0xb42978053011a 0x192c348864e8123 0x2240488155162e))) (q (q (w 0xb42978053011a 0x20dc0de86dc811b 0x1c8c38886610936 0x2340e187290e5a) (w 0x236016852f00a6 0x34044815b0145 0x14bc029808d0f2a 0xf840404089805a)) (q (w 0x14b4044407980f2 0x58c03c4081805a 0x1552044c64f0c5a 0x1e5431f408d8a42) (w 0x137c5b2892a8123 0xa4c029875c8147 0x203457c40ab817a 0x37c06d81530526)))) (q (q (q (w 0x14b437540c1972e 0x2f43b086e30182 0x2ac016800302a6 0x1c6c04786e68157) (w 0xb2047c0530156 0x14cc04740ab8a66 0x20c3a1408f805a 0x59403c852d0c4a)) (q (w 0x1e629786450dc2 0x1dbc08e80710131 0x18e40b2889d06b6 0x1c61ee8079015e) (w 0x26aa03cc52d0c9d 0xa4c29680890462 0x23c040802d00e2 0x20c1cb40718156))) (q (q (w 0x192c01683e31526 0x20e040808f00e2 0x192c04180850dcd 0x1c6040808f00e2) (w 0x1994057852d0cdd 0xb429986590a5e 0x16c2038c0710cd6 0x2dc2be823b01aa)) (q (w 0xf44a08595017e 0x57c14a823f0ec2 0x36c06f83688103 0x23e20081ac8107) (w 0x21a04cc3850645 0x1bb4153865f0d86 0x21e0298107052a 0xf7429983f30db5))))) (q (q (q (q (w 0xa542a280870e22 0x1c7a043c053005a 0xb402980870a5a 0x47c4bd8072810f) (w 0x1d41bb407381c2 0x2ae5cb866e80eb 0x1cb417e80810fc5 0x20600187430e9a)) (q (w 0xf439e8b7300e5 0x1984043800302be 0xd22039caa1017a 0x261a01cc4190072) (w 0x1962041c15f0106 0xc0438083017a 0x1cc36e83d50dc6 0x14b43f380aa80e7))) (q (q (w 0x20e04380e1005a 0x11940b389cd0c35 0x10ac05640ab817a 0x2ac00a839f0026) (w 0x1ed41fc83b913ca 0x14b43758659020e 0x20c038802d07ba 0x56016853300e6)) (q (w 0x21c29787e70dc1 0xe436e4073805a 0x15bc00186570dc6 0xb40438071002a) (w 0x1f9c36e403980e6 0x542b7803902be 0xe6016808700e2 0x14bc01c80810dd5)))) (q (q (q (w 0xb400a856f0ad2 0xb4299808700e2 0x6443d8012802b 0x661ee830b0c0a) (w 0x199201cc2130915 0x1d0c29986e106fe 0x242039c02d0a5e 0x1964029801514b6)) (q (w 0x54048841913fa 0x1f442e408180a6 0x19bc2c889fd0986 0x1d34011808902c2) (w 0x7d400480810dd6 0x244039802d00e2 0xb42998053002a 0x1f62228b4280e7))) (q (q (w 0x13641c087bd08f1 0x20617e80b10316 0x1ca041c9ff0901 0xcd2039c02d0a5a) (w 0x18ba043c413082e 0x18e400c814f068e 0x118429685330c9e 0x540e180710ade)) (q (w 0x56039802d00a6 0xc2d88327051d 0x2c94067401984c2 0x1d3401e8018805b) (w 0x79c10582b10556 0x9f416b87c705a2 0x14e229824e8033 0x1c6272841b0abd))))))) (q (w 0x106c2e9834d060d 0x1f540e5807386ce 0x1fe41c887dd1036 0xcdc115815f002a) (w 0x1d14114408982be 0x57c04484a50e0a 0x20cc3374089802a 0x44c0890157)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,32040297603305829394718739),(4,548888),(5,1744450652739608911237335333642246),(6,123155570753623),(7,824242854582845560),(8,8560127016499953066036),(9,14631420108),(10,983093),(11,1080925489730068505),(12,76770552951566207111397401),(13,819713409922015257),(14,824242854582886453),(15,824255499839086727),(16,103365100068916),(17,17047003262),(18,792721505079361671),(19,77380661380305078804144288),(22,1002769819385372382694190874653),(23,8523669551),(24,11953958589105315053572),(25,1026938370905677910),(26,9798992004),(27,13221855373),(28,4095645615356193062959),(29,4685950429614276362257),(30,30238717452295),(33,468412848717225991),(34,39034340671495),(36,21103644626026188297274718012517597228),(38,8523374642),(39,104465886683271),(40,84122639867957),(41,2287666510258040414231),(42,8187912261),(43,117656267792470),(44,12281348129),(45,571990141984759834),(46,127008022601863),(48,144128933447737351),(50,122406174318798821029650438),(53,31435871731116694447521808),(54,1148550411231813822),(55,9731907719),(56,572024230469443663),(57,303068581446318743883217005238246544884612625315831840),(58,9799082121),(59,10268778629),(60,136899399237656),(61,53331682893849),(62,17614380562366242903201500404176699458),(63,835651),(64,633898146455067151786763411543),(65,5192928275054083547768540738543638),(66,123707340300341),(67,2555860939762476932879918140325954),(68,9372026909436624150553),(69,15089914059146702094353),(70,7248437308),(71,262472608211071987804788867116),(72,117655797940248),(73,1012666085185398941849200246788),(74,468429893160837165),(75,8523710524),(76,508963937799684104),(77,4685936918815997894663),(78,6510100509),(79,549505681905721421),(80,12752183431),(81,38387564205356126589993015),(83,127006345191574),(84,1270064574820999191),(85,1143983581094649881),(87,69826572509239),(98,3911007010341037252633),(99,2555883225403340968844075859361817),(101,10000425012),(102,8523472967),(104,10268876852),(105,10000310324),(108,4685950432364330410009),(110,508963389520404559),(114,123159664861280),(115,8855482116398015103028),(116,1148550411231920273),(117,279806488733480985624857493553),(118,10268893316),(120,7969961801733610037300),(121,7969682552714901102652),(122,100616522317956),(124,684600473298567201),(125,139652406165606),(126,136353871282296),(127,1044931881714614408),(129,32040297792475706180411416),(130,3959857172),(136,10268745780),(139,1000287592114184734565871312945),(140,772462318918745527611685591695242345980127177087660523526),(143,53332153065494),(147,47832917008403),(151,7969660028117345337381),(153,572013232198705205),(154,69821203193877),(155,34156065582269748992204817),(156,418865005472260125),(158,51131451678741),(164,14362001469),(168,8560320693825529217076),(180,4685950429613470949401),(181,572017632124526614),(182,77077913362524162248540212),(183,123157584068704),(184,34156065550753897650757657),(185,5839020087),(186,1153045214430617745),(187,33853944789819433645621292),(190,119989651124392437494104068),(191,136905372737751),(192,1315079681447600132),(193,1315106069726666756),(194,1315106070263537668),(195,33551602465288054177587206),(196,120408201592987),(198,11074052148),(199,15369281588),(200,15504023685),(201,62128581353501),(202,277332120254960645426268094510),(205,172883549241165336321562663305343079227414),(206,62129655578641),(207,2150183032291100057638407510360085),(208,12282355879),(209,5192928275960777912479512619638839),(210,12282290311),(211,262473515053051177715342999576),(212,15503515783),(213,123314603042287726832926752),(215,8560325178182897877156),(216,4685981958661636407358),(217,55531511849013),(218,257522661627167861782427672585),(219,232759023551595153349777989636),(220,4685977453962363068438),(221,20937491126553072411074072443735080980),(222,6752080350259759079511),(223,96768164659336),(224,127555161342116),(225,123159664394264),(226,127554490237064),(227,171520924371698959144977180292695021789202),(229,14905541230839514701856),(230,32039744250527063038402607),(231,38085074311363111413989420),(232,1548463),(233,123709488152729),(235,4685950432362250076215),(236,16712081633),(237,65289336783991374922023016),(238,1080947481573662744),(239,67625804152854),(240,544997684701659233),(241,12483674284),(245,47834259382294),(247,477417847941996569),(248,14499438108649850052614),(251,38387564236884622717763642),(252,26296165952681512649531396),(254,12819005492),(255,314473646348532921974772826128),(256,172882219891470140211303916798662465241132),(257,131957301747901),(258,131957301805245),(260,279253417023733784),(262,33854018585804027250221100),(263,277318517883936931956115259401),(264,4685941425712012869679),(266,67076719624269),(267,684609272277106712),(268,6174498869),(269,1085495068914720932),(270,12819341489),(271,8188108845),(272,8188207149),(274,572014334059495469),(279,549501283926122529),(282,74958714018894321853972505),(283,67703757040544711876804633),(284,16174686353),(286,15053011593488519725060),(292,14646976032994075500562),(293,15369019444),(298,8523317295),(299,17614360195764928077464281604348329988),(300,12617809972),(301,69825901289551),(302,11007066164),(303,103365100077108),(305,262474421378372920821372215300),(306,1013428673683046548),(308,8892362064610836152372),(309,38387859384786503334289452),(310,153825244228826549612027259864821664989193),(313,7315234848),(315,91270471360521),(316,38387564232380474408632386),(317,69826236555293),(320,69825498636335),(323,4685950412570302324761),(326,83569393811480),(328,3557138464),(331,1751958533391704108),(336,490925348289355796),(338,1459228408990449713),(346,69822545502228),(347,16175145189),(348,314468810313168049529332154397),(349,66527232106504),(350,17114325164),(351,88859885128368867582066694),(352,77077913344508110579048541),(353,963832449174519833),(354,14942159967518860746777),(357,1819524075560099884),(358,819717261098401817),(361,3837386693622570016800),(364,9150440845103512715384),(365,11007107124),(367,972885831676248197),(369,4464575992126815543303),(370,1144031960344739900),(371,100062068228150),(373,15638257893),(374,12214607926),(375,1459221259950268453),(378,127558718357556),(381,105784809677957034024812615),(385,12282273918),(386,21103786607845173499514797138454650919),(388,4685981958661636489263),(389,9445818456959042035872),(390,10201341976),(391,3800475183379724541977),(392,2662677),(393,423386199232225349),(395,69825901322327),(397,120960775774260),(399,1148541614803345562),(404,129757876101284),(407,15053020595190753755202),(408,84122438541444),(409,21103969164387793899304295254901227552),(410,2555860939762476901350322098241602),(411,131948576833633),(412,8523702358),(413,34088551882759),(414,1013431426018902040),(415,65286163691780524403515445),(416,69827176546359),(417,539806542260405760166592167996),(418,33551602663448636805144582),(419,69822679613469),(421,1365185175439756402694),(423,67626139557933),(425,15369183284),(426,1000293939048349026936907104285),(427,148380394030805228115620728096892842852358),(429,84122774044726),(430,3691421732),(431,572019281996062768),(432,4685968442361840410644),(433,436896996302168093),(434,64682217299806227003793433),(435,2576145826152753955805151369797664),(438,123159731748960),(440,1842030525603495980),(441,69826572378191),(442,224857241919534),(444,136353871233078),(445,32039153918684608174850087),(446,1153061708514320556),(451,314468810054886606501587681308),(455,53331481591825),(457,9150157083687338303513),(465,314468810054886610900305330238),(469,572010483016982553),(473,572013232198762549),(475,100615515324440),(478,10201047064),(482,69825968316486),(483,38387527320874627260465212),(490,100062068457526),(498,15369142324),(501,152464114416257643505816111360643816374276),(503,83571407290392),(504,105015642619928),(505,972844593748303925),(506,69822679760918),(507,117654254493782),(510,572010485097168925),(522,15369470004),(529,16175145191),(530,819724957680066614),(531,81922609283096),(534,53332153065504),(537,119988322814683599352291349),(542,69822679785494),(544,4095641094161963606038),(554,67294743415103637411727715431889600544),(555,10847144912743133528070),(556,1013430876867526816),(557,16712016101),(569,468429892825489444),(576,391851654649405462),(582,468430990793498671),(583,8187789357),(597,38387859393795352796086301),(599,1080963976328773686),(605,66527634972742),(607,17614238573116594006839822205619388460),(608,12281954406),(611,6510190624),(614,1117016417478754424),(621,131957301805228),(629,153521189556928375632842383381),(630,572019281996038231),(631,13503584177088541343790),(633,33854018585804027250196524),(635,9445881516150320775343),(640,136354877808745),(643,15033630753),(648,95043827664779391332100698072559374079113342229004332),(653,1080933736537448515),(678,75318694191126),(679,468430992873742368),(680,30239724142614),(681,53332421566486),(699,1751936540138848260),(700,391858252256043033),(701,62129185759261),(702,1787965337157812228),(704,1751958533056086060),(705,1823994134176776196),(707,8523710556),(714,3959873568),(715,3020103697),(716,3350811),(719,32040260853936719080628262),(723,3252519),(725,3350823),(726,1769972931565568044),(727,262473514794756239832709087236),(728,1783483730447679532),(730,1819512527466643500),(735,14610325736477352624144),(741,83571407331352),(743,3318085),(746,14942340130748496445506),(747,7181353014),(748,14610298737421724516418),(749,25994340362177373765050388),(750,3318109),(751,3318111),(752,103912372576357),(753,15053034108739421585474),(755,262472305979671133941301526556),(759,38085000704551694606196761),(763,468429893160804397),(764,6376087612),(765,1182071540700742911100902374766373612128714758),(766,6510215197),(770,1153045214363582624),(777,572019281996062790),(787,262473816140686350512724017158),(788,2576128493781839114670644174094342),(795,69822679588889),(797,57181383041069),(804,468430991934283783),(808,47832446869511),(814,67073766473773),(824,53332622827552),(826,69822679785501),(828,14942159953224739758086),(831,1117012568181407864),(839,69826572156983),(842,69826371133527),(844,4501446951832817950759),(845,56630687506451),(847,9663946777),(849,11953999126452046004294),(854,884795),(859,7181320242),(863,29138736037893),(865,32989040254996),(867,6174449684),(869,14647178713120188342281),(871,38387564205351728073539616),(872,4686017986907825692697),(874,120960775823412),(889,118210654576692),(893,11611045940),(894,450407795049865241),(896,495453140528414807),(897,1144039658134380649),(899,1026920778719633462),(901,1116972980930379896),(903,1080990369707925609),(908,50582702825532),(915,81922609283100),(926,15089733919008555704326),(931,120960775659572),(939,56631157776466),(940,8523595838),(943,247607957346947703477347958790),(945,572024230469492798),(946,15944596504593),(947,84672462872628),(948,9445746396616225120416),(949,34088551882774),(954,69825968332808),(958,12617719860),(960,8523726942),(961,60480052568151),(963,8523726910),(966,8523595831),(967,12617670708),(968,1085495068914458676),(969,30240126828564),(972,262470492037476332793191841836),(975,8855464059666629992472),(976,69822679744544),(977,123709823836356),(979,69825498669118),(982,67076719288349),(983,32040223852359431087235076),(984,8523579452),(985,2292174756308474957667905302732804),(987,963852239645368373),(988,17614360195764021198591594200123359236),(990,108308875313222),(991,104465886920839),(992,1031441972680376372),(993,7248248883),(994,8188166197),(995,32989040255012),(996,508963939275997220),(997,34155991790801950362615868),(998,51682885181459),(1000,1819512527802261548),(1002,62128917299232),(1003,311992929976338370547801489474),(1004,1080989267109191734),(1005,62128917159968),(1006,62128917282841),(1008,3557163040),(1011,572004985123282969),(1012,572019281996062807),(1018,572024229395554366),(1020,66528037576771),(1021,486445941139210300),(1023,1143993478645817425),(1024,6174695484),(1027,76771438557433324471173196),(1030,122406174350330066272141318),(1031,495453140528382039),(1032,69826572492892),(1033,1153061708514443439),(1039,391851654179504153),(1043,12818284576),(1046,50581561843732),(1049,53329870954521),(1050,29140413816852),(1051,30240126771225),(1059,67077793030189),(1064,139646432714777),(1071,67294743390343628106073905321132367893),(1073,391843406097358868),(1074,32988570296345),(1075,3221463065),(1076,4058752127208035762198),(1079,495453140528439334),(1080,314470321470415540720478142508),(1081,8523726907),(1082,572019281996062758),(1086,1787965337627672585),(1087,67077793423420),(1088,12818833502),(1089,508963939276062756),(1090,972865490711134341),(1092,56631157776406),(1093,896273507364388902),(1094,56630687973398),(1096,495453140528324646),(1100,56631627538470),(1103,12214313014),(1104,15435874365),(1110,14647012062339038109700),(1111,34088551653395),(1112,62129789796369),(1114,19949194611137382822494212),(1119,69822679752751),(1122,4161011741),(1124,876604),(1127,972878135564640392),(1129,6174498845),(1130,69827176046639),(1131,53330475188253),(1133,7248535643),(1134,58830852235300),(1137,753723),(1139,468430992672219143),(1140,55528894382125),(1142,468430992672809039),(1147,8523595835),(1148,468430992873545735),(1149,572024229395554336),(1151,8523309088),(1154,88859885128367218314625047),(1157,4161183776),(1160,2576128491365168170659189658861612),(1162,125358822293636),(1167,122408425186410819356295234),(1170,7248511029),(1172,69826371084375),(1173,69826572509246),(1178,57181383442509),(1179,6979977283),(1180,3837386691975785865248),(1183,69826370789398),(1184,56628540227631),(1191,88255422209552704338296836),(1197,508963939276062773),(1200,62129319985231),(1205,6752080354657738432599),(1211,51133398310982),(1214,6174384160),(1215,549501283926122566),(1217,981897982155882520),(1219,53327991848980),(1223,67074706038837),(1225,6979870728),(1228,67076383744045),(1229,14429438019),(1230,544997684567384131),(1231,34088887230489),(1233,5839020054),(1234,50581561843748),(1235,4160987161),(1236,2576128491667288936085707345477676),(1238,123153825849411),(1243,50581092057133),(1244,125908578107525),(1246,75323526398020),(1250,30830043577577798159613956),(1254,1677885457),(1256,69823015346208),(1257,12818030617),(1258,15944596504596),(1262,14832099388),(1263,69825498636343),(1265,972885275678515250),(1269,1819483939358957574),(1274,32038674285319895036256262),(1278,6510329885),(1282,69824827506767),(1283,62126098341920),(1286,391847256133115929),(1288,1463728156904374316),(1290,4161232928),(1293,2150170654704944627616125928456236),(1296,391843405828792327),(1301,118478567708927282362368006),(1302,468422194498838549),(1305,391851654649405465),(1309,572024229798355023),(1310,4161183792),(1311,1008906931979452512),(1312,1035951066040688711),(1316,57180846399558),(1317,83020040822866),(1318,463918594536169497),(1320,572024230469156911),(1323,1819524076030214197),(1324,53330475089945),(1328,508967238012370989),(1329,7583809581),(1331,14647106646730057334788),(1338,1013428675696337044),(1339,1116993323036344440),(1340,1116971880478351369),(1344,136347495178265),(1347,4686022496006420889647),(1351,1677901841),(1352,9408956494009484279928),(1355,59377654865940),(1356,7248191508),(1359,1044962114592628775),(1360,3691421716),(1365,127005807853622),(1375,262463237855265752722788368388),(1381,136349643374625),(1382,10201341985),(1385,122060556427451),(1387,126459139006569),(1388,1035951067718557792),(1391,1035927977974374454),(1394,1026904286045216792),(1404,14905541230839514759200),(1405,139646432944181),(1407,1819512527667970077),(1410,69825095983126),(1411,18135916674773720695455750),(1412,684600473835503640),(1416,56631157776435),(1419,1035911484024823841),(1420,56631157809239),(1424,122601385541654),(1426,53331481591837),(1428,103915392819347),(1429,119988322697587809748828164),(1432,14905478176593353826336),(1434,10847153946333620658230),(1435,14905478176593018093597),(1439,2292174748450272631195334898532358),(1445,126451958226972),(1448,1035911485299957784),(1450,11990775497364351410180),(1451,262463237855234218180017823750),(1457,4058752127208035393543),(1458,33249297426088228964261943),(1459,89160714310927763967721478),(1460,8560329651539981819929),(1464,33853833920188962826453008),(1465,876597),(1467,2150165698411241641351949769031684),(1472,17593863946245),(1473,463918594066161671),(1474,314468810017979606455774847022),(1479,123314344747336098625716290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715265 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f540f0835106cd 0x57c00a84df0fba 0x146c0af80c50cd6 0x2ac00a849d066e) (w 0x12ac33040898112 0x1c9437882368157 0x22604480ad8a0e 0x72c227841900e5)) (q (w 0x2456683910faa 0x77432086470c96 0x1ce00a80890c9e 0x16d4566802d0c5d) (w 0x137c1848a6110e6 0x1904327839100e6 0x240ee864b0c8e 0x197a016c0150112))) (q (q (w 0x1fe401681710a6e 0x5441984a5066e 0x1ce2628662805b 0x5e056802d002d) (w 0x5c32082170c95 0xa7c2ed40178a0e 0x14fc32c402d817a 0x25a056c02d0113)) (q (w 0x2b438689370a0a 0x129414a801905ae 0xfe43b44019802a 0x54c2b8866f0f62) (w 0xf4c00a8541052a 0x1e0200cc019029e 0x13fc1b880cd0bc6 0x9543d885cf054a)))) (q (q (q (w 0x295c3e287e111fe 0x2b62a28847052a 0x2c600c871f0dda 0xf9c2fc81750685) (w 0x18842ee840907f2 0x295c11785710f62 0x2c414a815302ba 0x150400c871f0a8a)) (q (w 0x5c00a84a50886 0x152c17d401996e6 0x137c15883410362 0x121c1bd84888163) (w 0x93c16487628183 0x2c406085270a3e 0x16d42ef84a506c2 0x2c626f801510e6))) (q (q (w 0x160c18086130061 0x2c405f80b7021a 0x21cc25285b50b9e 0xc8a058c4df002a) (w 0xbc05840c584da 0x146c0568545108e 0x19ba058c015094a 0x110c058870d005a)) (q (w 0x5c22180b110a2 0x9ec33340198032 0x6600c84b70e9a 0xb629b88370cbd) (w 0x14dc01685390db5 0x13fc06040198032 0x149c0dd8a3d044e 0xc92016c24f0996))))) (q (q (q (q (w 0xcb4494887d09fa 0x17742d882ef0812 0x129452b82550b9e 0x132c00a8b73052a) (w 0x1ce2058c4c9098a 0x1bf405887430652 0x130c262824302f2 0x2a64363824f04a6)) (q (w 0x2c60828443052a 0x258427688070ead 0x13244bb85270a52 0xa5454c86c7049e) (w 0x5c22180b105fa 0x42c11e40b18032 0x176453383208183 0x217c3d840c98b5e))) (q (q (w 0xa5452b80ad045e 0x151400a84a5145a 0x262056c0bd0cce 0x129415d85e705f2) (w 0x26443e85e88133 0xba449285470812 0x12944ad84c510fe 0x19ba04cc295002a)) (q (w 0x2f400b8443015a 0xc2056c0190162 0xca436f40b196aa 0x1bf433240cd8dc2) (w 0xca437e8662819f 0x21fc2aa84c3019e 0x93c129852302f2 0x1992067c019052a)))) (q (q (q (w 0x33c05e80d58a6a 0x25842f340ad815a 0x93c26489770a4e 0xbf425d8a990d8e) (w 0x179a067c295002a 0x17e440084e112fe 0x2224446886903be 0x5417e84bb094a)) (q (w 0x2c608580b081df 0x2f454b84c50df9 0x1cf405f80c08217 0x3bc06f8099019e) (w 0x129414a810b0cb6 0x5417e84bb0d36 0x2b400c80170886 0x2660f7866a8033))) (q (q (w 0x262056c53f0dcd 0x6600c87450e0a 0x21c43cc848d0f0d 0x96c18b83c5056a) (w 0x5408282fd093a 0x8644db80488133 0x24c2f380c90a52 0xcbc05f80bd0d96)) (q (w 0xc5c1e280990bb2 0x1a6c17e849d04b6 0xf4c1f94093802a 0x193c2a2862f053e) (w 0x14fc31c40c18a6e 0x4cc29e86388193 0x64067c6450012 0x42e29a864e81df)))))) (q (q (q (q (q (w 0x3be00c864501de 0x6431f80c1002d 0x30600c863f0192 0x77405181bd0c71) (w 0x64077864b05fa 0x46208dc0c1002a 0x110c11f8649052a 0x7743238009002e)) (q (w 0x54077864b05fa 0x5e00c811b0182 0x5c060c5390c71 0x5e00c811b0c9e) (w 0x663a185370e29 0x1baa077c1ef0cdd 0x199208cc6db0a6e 0x134404b411b83de))) (q (q (w 0x14fc3884125853a 0x4cc2eb801a8253 0x114190401b8006 0x11ac43e84a30c4e) (w 0x94c2d881770486 0xd4412a82b5049e 0xa543d885450f8a 0x14f438a4045802a)) (q (w 0x6e00d853f0257 0x4fe25c86950e49 0x2dcc00181690db9 0x2dcc0b4816e8283) (w 0x5064d687e70282 0x14a45828a05070d 0xb2c148865d0212 0x7bc156804510be)))) (q (q (q (w 0x1ec41a88b730766 0x1fc2a287c5052a 0x6c27d81410886 0x14dc337401b802e) (w 0x4261b6871080ff 0x3be3a6870d01dd 0x3ba08dc6f90235 0x2dcc08d85350036)) (q (w 0xcec55f80528037 0x8fc10882b107ea 0xafa029c0b7017e 0x5dc16e80070b4e) (w 0x41415a80450b62 0xd44017849d1542 0x5414a87b1012e 0x14c044865e808b))) (q (q (w 0xce402280bd093a 0x5c27d801b002a 0x90414889f480a7 0x1344c7848b021a) (w 0xb7400382e11326 0xbc2a2804500a6 0x127400b84fb0672 0x1d32022c0150036)) (q (w 0x197a026c7170a6e 0x1340f7805380fe 0x266c376407f808a 0x262022c04500fe) (w 0x1fe00a82fd0976 0x203c44484e90bf5 0x1a6c24e84190136 0x5418b82fd0976))))) (q (q (q (q (w 0xbf425d807f0126 0x18c018407f802a 0x166c2d085770b9e 0x223402381868127) (w 0x149c29487010916 0x12ec24e818304a2 0x95a023c01505fa 0x1e4c36186bf03da)) (q (w 0xbf425d869b01c2 0x122a04dc015020a 0xa742938701030e 0xc84015825304a2) (w 0x12ec24e800100ce 0x19e00a810505fa 0x11c14e82a1152d 0x26c06380670126))) (q (q (w 0x1a6c24e82fd020a 0x11e03f84fb002a 0x12341d688ed038d 0xc3c2bc888910d2) (w 0xbf424e80e1141a 0x71a033c0150d36 0x14941d6836f0072 0x1274444888d10d2)) (q (w 0xe600a869b05fa 0x37c05881f11455 0x11c05f80670072 0x127417e84fb00fe) (w 0xad42774039802a 0x84c2d589f50c0e 0x1c042458905020a 0xb840b989a3145a)))) (q (q (q (w 0x12ec01c832b000e 0x5c27d804505fa 0x1e00a801b093a 0xff448f86710ba9) (w 0x7b43c9401b964a 0x56c00d40398d86 0x26a425185108037 0x33a022c54502ee)) (q (w 0x1c322810b000e 0x2a8427587c6808f 0xa54158843d0cea 0x1e6422388fe80cf) (w 0x151451d83fb1222 0x193c03380c880ff 0x24e003863f0a6e 0x2ddc380836f0ead))) (q (q (w 0x5ec524851f0a42 0x1f1c07189b70cba 0xbf411f86490072 0xe614e8015093a) (w 0x2c1c2be81570b7d 0x98c093890b059e 0x2a841ae80290f72 0x2411f86491282)) (q (w 0x26e14a8015093a 0x1fc165813d070d 0x1ec401780990baa 0xbf412d83c5062e) (w 0x1fe14a8015093a 0x22344008a4900f9 0x5424e82fd1112 0x1f603e8b108163))))))) (q (q (q (q (q (q (w 0x127417e882d049e 0x1f44d240b7802a 0x127417e834b0ebe 0x2c405b80a5002a) (w 0x1c6418e40bd8012 0xc3205fc3890802 0x14e432740c9800e 0x26c31c807f019f)) (q (w 0x191c004801709f6 0x5e0238093000e 0xc5c04c8135070d 0x197204cc29504b6) (w 0xbf411f803903be 0x26432780c10073 0x24c00b82910192 0x1c3238009008e))) (q (q (w 0xab41a88044800f 0xf1c04b87b104aa 0x43c0208114802f 0x1ce429b8712808b) (w 0x1c6c29b8752808f 0x11406d80648127 0x161a022c10f022a 0x1d643d381f70402)) (q (w 0x10045c740658f0e 0x3261a789988183 0xa5454c81050059 0xb600a849916e6) (w 0x4ca06dc0d50cdd 0x38e00381070012 0x1b6c09985350e3d 0x1c08380090256)))) (q (q (q (w 0x2c41a40ef8e2a 0x8fc00381070012 0x3ba005c2b10676 0x2c33241058a76) (w 0x41400c853f0dc2 0x14ec391400b81de 0x1b7c092801681df 0x41c00482950a7a)) (q (w 0x54005800716e6 0x2143ec410581c6 0x2c0068295012e 0x41407184fb000e) (w 0x41629e8aaa81c7 0x42e00a85350e05 0x4bc4e282ff0085 0x1f1c05980050052))) (q (q (w 0xa5455081cd0b3e 0x2429a873911d2 0x2dcc11f83df020e 0x3407181050216) (w 0x10a071c00b000e 0xa409789c50096 0x167c47487c7000a 0x1636180b3039a)) (q (w 0x10e0b280ed0239 0x1c08e80510241 0x1460b280068097 0xf7c02880ed0095) (w 0x2c003800d0322 0x214006405181c6 0x1b82071c0070016 0x2c003800d010a))))) (q (q (q (q (w 0x8fc002410580a2 0x243978ad7020a 0x341ef873b020e 0x2c0288295000e) (w 0xbcc0214005802a 0x8fc55089e30166 0xa5400280e30dc2 0x2c006805107be)) (q (w 0x241734005800e 0x14f423f8005020e 0x41c0814043800e 0x2dcc028c005000e) (w 0x14a071c04308fe 0x41c0048103813a 0x140718105800e 0xd2c12740e388fe))) (q (q (w 0x42e0038107049a 0x1c08380090765 0x10c07182b108fe 0x38e24f833e8087) (w 0xa40038107036d 0x43611f824f049a 0xdc42ea80c10365 0xaac3e884170826)) (q (w 0x23a414a8209021a 0x41c0048941034e 0x1441b1823f000e 0x4f40cf405196e6) (w 0x1ee407187b304c6 0x127401c86490136 0x250400381070012 0x2a840148295047e)))) (q (q (q (w 0xf7c002801506ba 0x1440728b73000e 0x1460828039800e 0xb5a04dc265000d) (w 0x95c4db81e70272 0x26c06b876b0556 0x1f1c014865f0172 0xf7c3db82951542)) (q (w 0x41c00480510e22 0x6438b823f000e 0x12a01cc0430072 0x7600388cf003a) (w 0x5e409789bd037d 0x12e127824d0166 0x24002809d0cc9 0x1460218007020e))) (q (q (w 0x22240ef887f010d 0xbf400381070012 0x42c12089f48137 0x24d4109809b11ce) (w 0x119c04a87831132 0x41c004809d052a 0xc440614095800e 0x29400080410062)) (q (w 0x42c03e80c88063 0x2fc05b8031017a 0x41c00482fd0162 0xa5404a8031800e) (w 0x1c0838009013a 0x2404e8b731696 0x540218007020e 0x4a020c03900a2)))))) (q (q (q (q (q (w 0x594302830b004e 0x1b9c009c56d07be 0x292a013c0070dd6 0xaa402582750a52) (w 0x53c3f082d10446 0x22640cb8027003a 0x1c1ef829501e6 0x26e41ad401d85fa)) (q (w 0x1b9c01680b3023a 0x1bac00383df0026 0x7400386df02ca 0x39424e8007010a) (w 0x5400380510082 0x214072401d8072 0xb600e8104804f 0xb4020c0850e21))) (q (q (w 0x7400380390db6 0x134418b8798803b 0x23dc56f803104b6 0x277c14a80510f8a) (w 0x1eb45b98281042a 0x1c08380090832 0x742a280150086 0x107409c85e6805b)) (q (w 0xb4425b8351083e 0x2404b87b10eb2 0xac414a8007020e 0x1fc04c82728063) (w 0xa5401886e3012e 0x41c004802d000a 0x52002c01d000e 0x74028802712d6)))) (q (q (q (w 0xe8a002c007000a 0x1d641a883e9088e 0x2416880970f62 0xa5438b8007020e) (w 0x27432f40278562 0x1400381070012 0x7401386db0082 0x160a002c007000a)) (q (w 0x16d412b87af11f2 0x2e416b82ab03ce 0x24029815b11ae 0x8fc4a0874d020e) (w 0x1f1c36180290e86 0x10c29b800715f6 0x7600283c10232 0x74c07b816503b5))) (q (q (w 0x1b0c059801d0212 0x46400383d715f6 0x7600285370782 0x41c004806705cd) (w 0x1e8a013c01d000e 0x116417b83810f7a 0x1ec41fc81d302ca 0x41c03382950dba)) (q (w 0x740138005000e 0x5424e800a800f 0x14fc00380050782 0xc5c4384005800a) (w 0x141a940078f06 0x1a6c2a981c68017 0xbf451982af16ca 0x56070811f093a))))) (q (q (q (q (w 0x89c00d8aff15f1 0x3e422686cf0cb2 0x1437380030722 0x63c16d85ca803b) (w 0x1f0431f4027800a 0xae43174029800a 0x14ec00586470c8a 0xc15880270052)) (q (w 0xef404b402784c2 0x9ac32283290986 0x63c2a28787091e 0x2c32680050562) (w 0x80c23d4027804e 0x140c782eb0652 0x984001828c805b 0x78a018c00b0c82))) (q (q (w 0x13dc19e898315a6 0x20415e837d086e 0x86c29a864516a2 0x18fc0c782b70ada) (w 0x284201cc0050a6e 0x138c26586a30516 0x22c40ce8137059e 0x232020c3950462)) (q (w 0x1f5c40783c909fa 0x18bc14d87cb07fe 0x104035838b070a 0x191c130800305fa) (w 0x193c29b863f0886 0x3fa021c1dd0c96 0x39c30781a900de 0x136c010819d03f6)))) (q (q (q (w 0xb417a84c306b2 0x10c32282eb0652 0x63c01c864b03ba 0x20a01cc0050c9e) (w 0xc2025c2fd1642 0x2c32680270072 0x16c42a38220804f 0x28540ff40318bb2)) (q (w 0x29640af848f0076 0x151413080030562 0x97201cc0270672 0x28ec01c40518196) (w 0xa1c33040678a8a 0x9c130800300df 0x23ea033c0670e4a 0x41c29d8039162e))) (q (q (w 0x3bc0338545004e 0xfdc2c3403980ce 0x1c4438a83290986 0x140c780670072) (w 0x1fd41998a588073 0xc158815f091e 0x40a033c54504c2 0x424130807d8006)) (q (w 0x14ec33240398072 0x1fe1c8807b015e 0x1fe03f80af01dd 0xe403f82c30e21) (w 0x1ec029407f804e 0xe403f81090722 0x2da43914039804e 0x277c39482b70da2)))))))) (q (q (q (q (q (q (q (w 0xebc35b85d880f7 0x18c0fc88b502fa 0x131c21681131702 0x540af809d130e) (w 0x3842a982610006 0x9c01c807b000a 0x2b642f7872280c7 0x1ec031872d0a6a)) (q (w 0x2cc2031c039004e 0x7ac0d585d506ea 0x22d412383af0d6e 0x1f6c0898b811442) (w 0x57c04e8987140e 0x3842a982610006 0x9c01c807b800a 0x19e4598407f80c6))) (q (q (w 0x141c431829b007a 0x1c9413080030cc2 0x1fc0138039020e 0x236c1d1403980c6) (w 0xbdc23b83c50986 0x35c32f83d307a2 0x1e3424784110336 0xc2a282b10672)) (q (w 0xadc221818f04c2 0x17434f4063800a 0x97c393865f0cca 0xa14145820d0f42) (w 0xce40c78063078e 0xac424782610006 0x1e342a2834106de 0x2d2a02ec00500a6)))) (q (q (q (w 0x17602e865f0a76 0xdc0b380250069 0x1e8c316831b0e8e 0x96002853707a6) (w 0x9438f80e90c41 0x7942cb897d07f2 0x1d9421989cc804b 0xa5c2d885b90466)) (q (w 0x82c15882ab004a 0x219c464899f0446 0xc02e829b02a6 0xa1c335402584c2) (w 0xc01280930e8a 0x96013803904c2 0x12e412282ff0689 0xfd4240848f04e2))) (q (q (w 0x151436882b10682 0x12742f7403781c2 0x9cc3e1845680bb 0x154401e820f16ce) (w 0x54c43380b50226 0xc06d88630536 0x110c02e80e104c2 0xe40138025006e)) (q (w 0x130c19488a0804b 0x13942fa842111b6 0xd044958a5106ea 0xce4158868f0f1a) (w 0x18e002818f0a8a 0x54c03fc2c51661 0x18c02680530536 0x18e22182610006))))) (q (q (q (q (w 0x18c01b805d01b5 0x232403f40638886 0xc031829b02a6 0x7ec008406384c2) (w 0x8426d80e703aa 0xca401682f506b2 0x1427d818f05d6 0xe403180248023)) (q (w 0xe63368025804e 0x17c53c823904d1 0xe4c013405f800a 0x3f4012866d0536) (w 0x44a031c0250e3a 0x57c40f819700be 0x14d43a082fd01c2 0x18c4ef87550ea2))) (q (q (w 0x17e012872b004e 0x14d4280804b0e81 0x1d5402f84fb0aea 0x9c03180e113be) (w 0x142025c0250e56 0x1e440f14051800a 0x133433f831f025a 0x15b4548806d1026)) (q (w 0x1415482b10eaa 0x1fe14d866c80bf 0x17c041cacb05a2 0x63c08382b70436) (w 0x140258027004a 0x132c09d81f28097 0x16d40c2822d0326 0x218c05d86790b42)))) (q (q (q (w 0x207c0cc80390536 0x11a43a08b8305fa 0x1d443a482610006 0x18c012804b0b2a) (w 0x3fa01cc005004e 0x7ec07381a90a9a 0xbd41ac84db0042 0xe41758329005a)) (q (w 0x18c01380e1031e 0x41c56580050096 0x161a010c027004a 0x18e2012c4c9080e) (w 0x2cd2013c53f0016 0xfec2d58195093a 0x10b4140813f0182 0x106434a82150896))) (q (q (w 0x109a016c5450886 0xf941f88275034a 0x155201cc0050c72 0x1494400836f06ae) (w 0x223401f886903be 0xa14213888905fa 0xf9406b864516a2 0x18e401c853d082a)) (q (w 0x9c01480090016 0x227c4ee4027800a 0x1431c81190daa 0x9e01080268053) (w 0xb620c87d50059 0xe601082ed0db9 0x25c203827302ed 0x12e47f803f8f62)))))) (q (q (q (q (q (w 0x1b840178153113e 0x1b6c32c84690a76 0x59c22f405f8232 0x227c3d883f90862) (w 0x156c08384af0ae2 0x1b6c1e9805f09f6 0x8408c80270072 0x227c46a804a80bf)) (q (w 0x151432c886702a6 0x2242025c46909f6 0x17542468b6313d6 0xc5c17e892b09be) (w 0xdcc01280110dc2 0x1b8c001804b0dce 0x62418f40118cb2 0x10dc0b684f70816))) (q (q (w 0x219c4d382230552 0x14d437080810cb2 0x44375856d056e 0x1414062404b800a) (w 0x238c356897f07fe 0xbf434d81cf0a92 0x8b44d386e30006 0x73a031c867044e)) (q (w 0x18c06684c30d5a 0x219c4d3822d044e 0x12c37386590dc6 0x140c784690022) (w 0x12e44f80968023 0x33429a84c30dd6 0x17c008849d15be 0x9c0108469031e)))) (q (q (q (w 0x13a008c0050072 0x6940e081c5043a 0x24ac15487be8073 0x13c29c871e809f) (w 0xadc29e87150e36 0xd40d284150072 0x14fc125818f00a2 0x274c13a404f800a)) (q (w 0x18e335805f8202 0x19940de85390cdd 0x219c13b81148103 0x202042c00500b2) (w 0x694027806300be 0xd401c82b70a7a 0x63c20a824b00a2 0xd401c8491000a))) (q (q (w 0x63c20a80510496 0x460138011000a 0x1400883530c99 0xb6410e801e804f) (w 0x124415b8751046a 0x1c7438582fd0072 0x14fc20a80510496 0x1ba429e8741031e)) (q (w 0x1401380110042 0x150429880908023 0x42010c011003f 0x143c0d740278a62) (w 0x11dc17881d1040a 0x116c12c854308f6 0x14008852f031e 0x14b44e8871e809f))))) (q (q (q (q (w 0x11da02fc01102be 0x18e23d82f1040a 0x116c0a8828500bd 0xf7438886db031e) (w 0x840138011009e 0xac45844021800a 0x116c0c78151050a 0xf741e081c30016)) (q (w 0x18e403c80050022 0x44027800b0042 0xeac52084808017 0x17f2013c0e10562) (w 0x7440d782390ffe 0x14bc296872d0cde 0x63c02783dd02a2 0x17e002801108b6))) (q (q (w 0x84297802700c6 0x5441ee800b050a 0x4422d804f031e 0xb343734027800a) (w 0x9c36e842500be 0x8402783dd0016 0xe401a400b8022 0x92c0c7841500a2)) (q (w 0x2c008845b000a 0x4619c80668017 0x972010c00504b1 0x1412f4027800a) (w 0x13e00280ca8073 0x60202fc00501a5 0x143794063800a 0x1e600286fa80cf)))) (q (q (q (w 0x922040c00503f9 0x143b3408d800a 0x24e00282da8123 0x1df204ac00501e1) (w 0x143c74099800a 0x296002894e8137 0x632058c00501a1 0x1402c40b7800a)) (q (w 0x16002811080b3 0x1a42cb87750f31 0x166405483f480d3 0xcbc122828b00b6) (w 0x3408440a98f32 0xb84245400d8c82 0xd5446b40b985ba 0x18bc56680bb8036))) (q (q (w 0x245205ec6470562 0x19c1eb80f705be 0x2f4033c00b0162 0x19c31c40bd8006) (w 0x56c05d40bd817a 0x19c32640bb8562 0x1c5c05d865e817f 0xc05e80bb8db6)) (q (w 0xacc22a82ca817b 0x23ec01d81ff05aa 0x151426388ff043e 0x4436f86e30077) (w 0x46005815f0006 0x203408980011159 0x22fc57f820f0b62 0xa243d081e9115e))))))) (q (q (q (q (q (q (w 0x2f2061c2b105a2 0x30c33040118022 0x141c03386410e4a 0x4436e871100ce) (w 0x17c01a40118006 0x2dc013404f809e 0x14fc00840bd80be 0x1bb401d87128187)) (q (w 0x16413085d70186 0x44094800b0022 0x298c35680648023 0x190c158803b898a) (w 0x13ec31c86470f3e 0x44033800b0006 0x7405780d880cb 0x19408384a50672))) (q (q (w 0x2cda00ec01109f6 0x2fc336815f0036 0xc00e86e90e92 0x6e00180bb0022) (w 0x1c9403780670c81 0xc00d86dd0e22 0x26200ec53f0037 0x2c389863f0bc2)) (q (w 0x1c4159808e80cb 0xec408822111fe 0x1c4402c849f0a8a 0x74376871d0e26) (w 0x4400d82610bae 0x2dc01c40118016 0x6e04d803500be 0x7602b85310021)))) (q (q (q (w 0x4400e85310e21 0x1b7a00ec9df0023 0x1a01cc00b12d6 0x1d641568225042a) (w 0x151420c849508ce 0x1992003c0090072 0x10644fe86590a7a 0x220413a4007800e)) (q (w 0x3d201cc4190342 0x20413f82750122 0x1e4007803903c6 0x193405880050132) (w 0x7400880070dd2 0x57c4d6802c800b 0x16002801d0022 0x106400289fd0cd9))) (q (q (w 0x14cc1ea40058022 0x7400280110832 0x120422081b8800b 0x1e07082b1127e) (w 0x141e081c30e42 0x1c8a007c00b0022 0xaa43cc80a704b6 0xb4412a840707fe)) (q (w 0x28fc330829b0f62 0x87c39286f1017a 0x16447f87210a8a 0x1b740058011000a) (w 0x2aa007c005001e 0x1c8400787250de2 0x1a6200ec00b000a 0x5ac437892b0786))))) (q (q (q (q (w 0x137c23385450146 0x1cac29787230926 0x3840078721003a 0x441e080050386) (w 0x14cc36e400f8016 0x1400e872b001e 0x1c4c0338642800b 0xa1c331400f8016)) (q (w 0x3c00587310dea 0x1b7c29f8712801f 0x3b2007c00f0016 0x4608e812300ee) (w 0x2c400283df02ca 0xb60058643003b 0x84c242824509e5 0x123c13883f5083e))) (q (q (w 0x3843c68a330682 0x3c01685450562 0x23fc14d803e801f 0x2c00786df00b2) (w 0x2c331829b04aa 0xe60ec8004801f 0xae432f80670c5d 0x1422187870972)) (q (w 0x197a01dc2b10012 0xf1a01fc6650a76 0xf1a02bc0670e2e 0xfc14d80090c8e) (w 0xa6c02b82b10076 0xac4004803b007e 0x1b6c1e980288077 0xf7c0588a748053)))) (q (q (q (w 0x14014853f0c7e 0x2214198403b8076 0x59407b80950242 0x18ba01fc00507b6) (w 0x15e2678587080e 0x14ac1e882671115 0x2a40cd83ed01ae 0x119c15c802f013e)) (q (w 0x1d641b784110886 0x98400187870972 0x3c1588545091e 0x17e002803b07a6) (w 0x17c1e3853b1141 0xc15887870972 0x17e00784a304c2 0x7fc20383ff00d1))) (q (q (w 0x219c3d8825511fe 0xc044889f02a6 0x14fc0078545043e 0x19e01d805f0bae) (w 0x17c033853f0e0d 0xc162405f8016 0xd9401d406784c2 0x1a602f87170dda)) (q (w 0x197c0a483ff0f61 0x14f438a809f0092 0x16447f87170dda 0x3c0198545043e) (w 0x2c02f80690db6 0xcc08380828067 0x140bf82b10076 0x17c0bf837880bf)))))) (q (q (q (q (q (w 0xd1a02fc033000a 0x1ba433681071596 0xcc01c871c80d3 0x18dc056403380be) (w 0xcc335871b0076 0xe6098805a8067 0x5941ef80b10021 0xb4401c89a88023)) (q (w 0x95420382b10f1a 0x1241db40398536 0xe431c805911fe 0x18bc1f7840707fe) (w 0x743238545043e 0xe6019800f0012 0xe400e800b15c9 0xee00e864c8073))) (q (q (w 0x1c01940398072 0x37c0304007801e 0xb2c0ff80450cf2 0x269c0a98867055a) (w 0x151410f80030cb2 0x1c371800f0066 0x2c00387068093 0x19e4022823280b7)) (q (w 0x17dc2d685b50b76 0xcc16882d7055a 0x6d408a4045801e 0x119c130804516ae) (w 0x125402c854f05c6 0x14aa02fc00f0066 0x16c41d687cd011a 0x199c32d87991352)))) (q (q (q (w 0x1144fa80b880c3 0xb8c030829b1192 0x119c04f802f04b6 0x23fc2a2821f000e) (w 0x5a017c00f0066 0xbc450873b0df2 0x87c02480590a7a 0x3e00780330a8a)) (q (w 0x3c02d853d15ad 0xca007c0390016 0x1e1a00bc2b1149a 0x108c2408271153e) (w 0x38415880170e82 0x5e0198039001e 0xd403c8b290121 0x6e05e801b009e))) (q (q (w 0x29dc00d88270141 0x1ba402c80bd00fe 0x140ec800f002e 0x17c29e873e801f) (w 0x192c00386e70cd6 0x1d443a28705003a 0x18dc3354007801e 0x5e007801d0c96)) (q (w 0x3c00b85330dcd 0x5241724007800e 0x1c01f8713098a 0x12007c00b0ab6) (w 0xa6450d40178052 0x1d6427384e50516 0x161c13c809700ae 0x191c32684c5093e))))) (q (q (q (q (w 0x5c158800f0c86 0x260058009000e 0x2429f8065000d 0x2bc3974009803e) (w 0x108403988da801f 0x75c14d83750bea 0x1e1c25c84e709ca 0x110c15880af0eb2)) (q (w 0x2c0018007000a 0x1b7c2558658802f 0x2c00180070bae 0x1a40044017802e) (w 0x26298853f002e 0x1c2628149012d 0x2600580090e26 0x5e2c0859b00c5))) (q (q (w 0x5c29380010c51 0x26a402a847308da 0xa2c14c84b909ce 0x161c04b87870eb2) (w 0x151400484c5093e 0x61588007015e 0x2400080370059 0x43ec804a8003)) (q (w 0x2c00384fb0006 0x1ec41ff80ea8003 0xdcc14d8867004a 0x1cc4016866311fe) (w 0x16400480070dea 0x1432000c00b0002 0x2e143ac82c70626 0x237423784730a4a)))) (q (q (q (w 0x13142a28a871106 0x5e003849f0012 0xa1400b81790041 0x13142c3899d012e) (w 0x3a000c0070002 0x1c39b86df0a5e 0x1a007c00b0002 0x3c00bc0090fd2)) (q (w 0x14bc00886448037 0x401d4005800a 0x7400d8004803b 0x1ba41588082800b) (w 0x6e00281070002 0x5c33288a1133d 0xc1449540178562 0x1b8443a835f0c26))) (q (q (w 0x6c29780170dc6 0x3c0048007000a 0x1cdc3f48008800b 0x1e0058001000e) (w 0x4003853d0e81 0x60028533000a 0x1c84002c09d0cc5 0x400587390026)) (q (w 0xbf4020806a800f 0x1c3c00887210722 0x11fc32180070e6a 0x2c39b80470e62) (w 0x2c00240078002 0x4005804700ba 0xc39b86df000e 0x14dc32740058016))))))))) (q (q (q (q (q (w 0x1f2003c0010c7e 0x4408440098002 0x1e00080070012 0x269a004c0fd0e39) (w 0x54c4338067022e 0x125408c804d00a6 0x4003800508ce 0x1e62003c0010012)) (q (w 0x261fd80c10116 0x24225897d097d 0x16542a78939071e 0x260b0849508ce) (w 0xe4419a80871631 0x24d4004806b0706 0x125417e84bb08ce 0xb0446940098002))) (q (q (w 0x53c0ab8b710c1e 0xaf446282cf03ca 0x15b414d85670346 0x10c317843709f6) (w 0x66426e80110c9e 0xbf444c87010976 0x119c0018009001a 0x40028495000e)) (q (w 0x274008800c8013 0xc00486390cb2 0x1ec00a40098002 0x4001805d0002) (w 0x152443f80c6801f 0x269c16985f7039e 0x196444f815310ce 0x1254004800f0dc6)))) (q (q (q (w 0x1c00284670006 0x105c4fe40098002 0x104c49a8334801f 0x119c4fe800f0af6) (w 0x1932007c001092e 0x19b4007800d0022 0xc00280070012 0x1b426640138002)) (q (w 0x56000875501d2 0xc4431802b1655 0x3743e487fb126a 0x1cac00a8751098a) (w 0xaa4336829b001e 0x1d242338595149a 0xbf440f81991706 0x384547862b092e))) (q (q (w 0x1400380130dd2 0x4c54080090006 0x406740058012 0x1c1818092800f) (w 0x212003c0050002 0x2cc027866f034a 0x14e40008023004e 0x3ec002c007000a)) (q (w 0x19ba003c0010e3e 0x193c008800d013a 0x2cfc1f540098002 0x15445c080b50c76) (w 0x218c433803d0b2a 0x19bc07081530536 0x1ce400380090e06 0x400186eb0e9a))))) (q (q (q (w 0x1406a40078016 0x14d43224009800e 0x1404e800d0022 0x400380090006) (w 0x3629a86e08013 0x1c00285350031 0x1406d400f8002 0x14d439740118002)) (q (w 0x15e418c8315014a 0x168413785270a52 0x2d43288679138a 0x275408985511702) (w 0x14070801102a6 0x24003800f0006 0x14003800d0016 0x1d0429a87548007))) (q (q (w 0xe00080050006 0x400180050981 0x401180928007 0xc29680010c9e) (w 0x1e2988002800b 0x84337828510c9 0x65c03a81bf0446 0xbf4547881f0c5a)) (q (w 0x144003871f01c2 0x14bc37587430046 0x14b400080050006 0x185330006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h32 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715265 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1109 85),(R u62 Z2343 62),Z3822⟩,⟨Z285,(R u85 Z1487 85),Z2607,Z3991⟩,⟨(R u79 Z555 79),(R u36 Z1775 36),Z2869,Z4093⟩,⟨(R Z904 u20 20),Z2011,Z3323,(R Z904 u20 20)⟩⟩,⟨⟨Z35,(R u85 Z1169 85),(R Z2404 u15 15),Z3908⟩,⟨Z404,(R u62 Z1520 62),(R u36 Z2659 36),Z4012⟩,⟨(R Z616 u92 92),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2924 57),Z4133⟩,⟨Z967,Z2052,Z3495,Z967⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1242 57),Z2429,Z3931⟩,⟨Z476,(R u79 Z1598 79),(R u101 (R u85 Z2742 85) 101),Z4036⟩,⟨(R u79 Z761 79),(R u101 Z1901 101),Z3052,Z4151⟩,⟨(R Z1037 u92 92),Z2170,Z3551,(R Z1037 u92 92)⟩⟩,⟨⟨Z146,Z1341,Z2485,(R Z3952 u78 78)⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),Z2812,Z4058⟩,⟨(R u32 Z797 32),Z1958,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z797 32)⟩,⟨(R u85 Z1073 85),(R u106 Z2265 106),Z3689,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1130 21),(R Z2351 u42 42),Z3854⟩,⟨(R u79 Z331 79),(R u32 Z1503 32),(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨Z566,Z1808,(R (R Z2881 u64 64) u184 184),Z4097⟩,⟨Z921,(R u36 Z2022 36),Z3352,Z921⟩⟩,⟨⟨(R u1 Z43 1),Z1192,Z2411,Z3914⟩,⟨(R u1 Z417 1),Z1553,Z2680,(R Z4018 u20 20)⟩,⟨(R u79 Z656 79),(R u37 Z1874 37),(R u57 Z2928 57),Z4137⟩,⟨Z972,(R Z2059 u100 100),Z3505,Z972⟩⟩,⟨⟨(R u1 Z103 1),Z1256,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3935⟩,⟨(R u106 Z489 106),(R u32 Z1609 32),(R u62 Z2767 62),Z4042⟩,⟨(R u79 Z774 79),(R u37 Z1907 37),(R u62 (R u57 Z3112 57) 62),Z4156⟩,⟨(R Z1041 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3613,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),Z1358,Z2541,(R Z3956 u78 78)⟩,⟨(R Z534 u15 15),(R u36 Z1724 36),Z2823,Z4062⟩,⟨Z821,(R u37 Z1969 37),Z3295,Z821⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3745,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1141 21),Z2382,(R Z3896 u78 78)⟩,⟨(R u79 Z344 79),(R u32 Z1511 32),Z2647,Z4003⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1814 u100 100),Z2903,Z4124⟩,⟨Z925,(R u36 Z2028 36),Z3418,Z925⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1202 32),(R u79 Z2415 79),Z3920⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1560 32),Z2691,(R Z4025 u20 20)⟩,⟨Z675,(R u101 Z1889 101),(R u123 (R u121 Z3028 121) 123),Z4142⟩,⟨Z1016,(R u57 Z2083 57),Z3521,Z1016⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2469,(R Z3941 u78 78)⟩,⟨(R u106 Z501 106),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u62 Z2771 62),Z4046⟩,⟨Z788,(R u37 Z1913 37),(R u62 Z3178 62),Z4162⟩,⟨(R u85 Z1060 85),(R Z2218 u105 105),Z3641,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2565 u58 58) u178 178),(R Z3981 u20 20)⟩,⟨Z542,(R u106 Z1755 106),Z2837,Z4085⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1974 37),(R (R Z3312 u96 96) u126 126),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1085 21),(R u101 Z2304 101),Z3755,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1154 u151 151),Z2388,Z3901⟩,⟨Z386,(R u62 (R u32 Z1515 32) 62),Z2652,Z4008⟩,⟨(R Z612 u92 92),(R u36 Z1828 36),Z2909,Z4128⟩,⟨Z954,Z2045,Z3449,Z954⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R u79 Z2421 79),Z3924⟩,⟨Z465,(R Z1579 u15 15),(R u37 (R u21 Z2716 21) 37),(R Z4030 u20 20)⟩,⟨Z687,(R u101 Z1894 101),(R u123 (R u121 Z3038 121) 123),Z4147⟩,⟨Z1028,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3545,Z1028⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2478,(R Z3945 u78 78)⟩,⟨Z515,Z1659,Z2792,Z4052⟩,⟨Z792,(R u101 Z1937 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z792⟩,⟨(R u85 Z1065 85),Z2255,Z3665,(R u85 Z1065 85)⟩⟩,⟨⟨Z184,(R u21 Z1449 21),(R Z2590 u113 113),Z3985⟩,⟨Z546,(R u36 Z1770 36),Z2858,Z4089⟩,⟨Z883,(R u101 Z1987 101),Z3318,Z883⟩,⟨(R u85 Z1105 85),Z2329,Z3816,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1110 85),Z2344,Z3823⟩,⟨Z286,(R (R Z1496 u89 89) u125 125),Z2610,Z3992⟩,⟨(R u79 Z556 79),Z1782,Z2872,Z4094⟩,⟨(R Z906 u20 20),(R u36 Z2016 36),Z3325,(R Z906 u20 20)⟩⟩,⟨⟨(R u1 Z37 1),Z1182,(R Z2406 u15 15),Z3909⟩,⟨Z405,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u36 Z2661 36),Z4015⟩,⟨(R Z617 u92 92),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2925 57),Z4134⟩,⟨Z968,Z2053,Z3496,Z968⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1245 57),Z2435,Z3932⟩,⟨(R Z481 u42 42),(R u79 Z1599 79),Z2753,Z4037⟩,⟨(R u79 Z768 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3104 u92 92) u122 122),Z4153⟩,⟨Z1038,Z2181,Z3557,Z1038⟩⟩,⟨⟨(R u36 Z150 36),Z1352,Z2486,(R Z3953 u78 78)⟩,⟨Z528,(R u101 (R u65 Z1692 65) 101),Z2813,Z4059⟩,⟨(R u79 Z808 79),(R u37 Z1959 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z808 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2268,Z3694,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1131 21),(R u106 Z2356 106),Z3866⟩,⟨Z333,(R u62 (R u32 Z1504 32) 62),(R (R Z2618 u59 59) u179 179),Z4000⟩,⟨Z567,Z1809,(R (R Z2884 u64 64) u184 184),Z4098⟩,⟨Z922,(R u36 Z2023 36),Z3372,Z922⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1196 32),(R u79 Z2412 79),Z3915⟩,⟨(R u65 Z434 65),(R u32 Z1554 32),Z2682,(R Z4020 u20 20)⟩,⟨(R u79 Z657 79),(R u37 Z1878 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4138⟩,⟨Z984,(R Z2060 u100 100),Z3506,Z984⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3936⟩,⟨(R u106 Z495 106),(R u32 Z1614 32),(R u62 Z2768 62),Z4043⟩,⟨(R u79 Z775 79),(R u37 Z1908 37),(R u57 Z3117 57),Z4157⟩,⟨(R u21 Z1044 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3632,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2560,(R Z3957 u78 78)⟩,⟨(R Z538 u15 15),(R u36 Z1725 36),Z2824,Z4064⟩,⟨Z830,(R u37 Z1970 37),Z3296,Z830⟩,⟨(R u21 Z1080 21),(R u37 Z2284 37),Z3747,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),Z2383,Z3898⟩,⟨(R Z349 u69 69),(R u32 Z1512 32),Z2648,Z4004⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1819 36),Z2906,Z4125⟩,⟨Z927,(R u36 Z2029 36),Z3420,Z927⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u20 20),Z2416,Z3921⟩,⟨Z459,(R u32 Z1562 32),(R Z2694 u100 100),(R Z4027 u20 20)⟩,⟨Z678,(R u101 Z1890 101),(R u123 (R u121 Z3029 121) 123),Z4143⟩,⟨Z1018,(R Z2086 u42 42),Z3522,Z1018⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2472,(R Z3942 u78 78)⟩,⟨(R u106 Z505 106),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u62 Z2773 62),Z4047⟩,⟨(R u32 Z789 32),(R u101 Z1932 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4164⟩,⟨(R u85 Z1061 85),(R u106 Z2250 106),Z3649,(R u85 Z1061 85)⟩⟩,⟨⟨Z178,(R u123 Z1387 123),(R (R Z2567 u58 58) u178 178),(R Z3982 u20 20)⟩,⟨(R u79 Z543 79),(R u106 Z1758 106),Z2838,Z4086⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1983 u167 167),(R (R Z3313 u96 96) u126 126),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1102 u150 150),(R u101 Z2311 101),Z3756,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),Z2390,Z3902⟩,⟨Z400,(R u62 (R u32 Z1516 32) 62),(R u36 Z2653 36),Z4009⟩,⟨Z613,(R u36 Z1831 36),Z2910,Z4129⟩,⟨Z956,Z2046,Z3488,Z956⟩⟩,⟨⟨(R u65 Z70 65),(R Z1230 u96 96),(R u79 Z2426 79),Z3926⟩,⟨Z470,(R u79 Z1591 79),(R u37 (R u21 Z2719 21) 37),(R Z4031 u20 20)⟩,⟨Z689,(R u101 Z1895 101),(R u123 (R u121 Z3039 121) 123),Z4148⟩,⟨Z1031,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3546,Z1031⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2482,(R Z3947 u78 78)⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),(R Z2803 u126 126),Z4055⟩,⟨(R u32 Z793 32),(R u101 Z1938 101),Z3211,(R u32 Z793 32)⟩,⟨(R u85 Z1066 85),Z2256,Z3666,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1470 u157 157),(R (R Z2591 u113 113) u122 122),Z3986⟩,⟨Z547,(R u36 Z1771 36),Z2859,Z4090⟩,⟨Z900,(R u101 Z1988 101),Z3319,Z900⟩,⟨(R u85 Z1106 85),(R u62 Z2332 62),Z3817,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1111 85),(R u62 Z2345 62),Z3824⟩,⟨Z289,Z1500,Z2613,Z3997⟩,⟨(R u79 Z557 79),Z1785,Z2875,Z4095⟩,⟨(R Z907 u20 20),(R u36 Z2017 36),Z3327,(R Z907 u20 20)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1190 32),(R Z2408 u15 15),Z3911⟩,⟨(R u1 Z408 1),(R (R (R Z1550 u78 78) u96 96) u126 126),(R u36 Z2664 36),Z4016⟩,⟨Z618,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2926 57),Z4135⟩,⟨Z970,Z2057,Z3500,Z970⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1248 57),Z2437,Z3933⟩,⟨(R Z484 u42 42),(R Z1601 u96 96),(R u62 Z2764 62),Z4040⟩,⟨(R u79 Z772 79),Z1905,(R u62 (R u57 Z3106 57) 62),Z4154⟩,⟨(R Z1039 u92 92),Z2183,Z3608,(R Z1039 u92 92)⟩⟩,⟨⟨Z152,Z1353,Z2487,(R Z3954 u78 78)⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),Z2814,Z4060⟩,⟨(R u79 Z810 79),(R u37 Z1960 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z810 79)⟩,⟨Z1076,(R Z2274 u100 100),Z3703,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R u106 Z2366 106),Z3868⟩,⟨(R u79 Z334 79),(R u62 Z1507 62),(R (R Z2619 u59 59) u179 179),Z4001⟩,⟨Z576,Z1811,(R (R Z2885 u64 64) u184 184),Z4101⟩,⟨Z923,Z2025,Z3412,Z923⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1197 32),Z2413,Z3917⟩,⟨(R u65 Z437 65),(R u32 Z1557 32),Z2686,(R Z4021 u20 20)⟩,⟨(R u79 Z660 79),(R u37 Z1882 37),(R u123 (R u121 Z3026 121) 123),Z4140⟩,⟨Z985,(R u57 Z2076 57),Z3517,Z985⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3937⟩,⟨Z499,(R u32 Z1620 32),Z2769,Z4044⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R u57 Z3118 57),Z4160⟩,⟨(R u21 Z1050 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635,(R u21 Z1050 21)⟩⟩,⟨⟨Z172,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2562 u58 58) u178 178),(R Z3958 u78 78)⟩,⟨(R u79 Z539 79),(R u36 Z1728 36),Z2829,Z4083⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1971 37),Z3298,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),(R u37 Z2287 37),Z3749,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),Z2385,Z3899⟩,⟨Z353,(R u62 (R u32 Z1513 32) 62),Z2649,Z4006⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1822 36),Z2907,Z4126⟩,⟨Z929,(R u36 Z2030 36),Z3424,Z929⟩⟩,⟨⟨(R u65 Z66 65),Z1215,(R u79 Z2417 79),(R Z3922 u20 20)⟩,⟨Z460,Z1566,Z2700,(R Z4028 u20 20)⟩,⟨Z683,(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123),Z4144⟩,⟨Z1022,(R u106 Z2158 106),Z3524,Z1022⟩⟩,⟨⟨(R u65 Z126 65),Z1331,Z2475,(R (R Z3943 u20 20) u78 78)⟩,⟨(R Z506 u78 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2776,Z4049⟩,⟨Z790,(R u101 Z1933 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4166⟩,⟨(R u85 Z1062 85),(R u106 Z2252 106),Z3661,(R u85 Z1062 85)⟩⟩,⟨⟨Z179,(R (R Z1388 u89 89) u92 92),(R (R Z2588 u113 113) u122 122),Z3983⟩,⟨(R u79 Z544 79),(R Z1761 u100 100),Z2840,Z4087⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1985 101),(R (R Z3316 u96 96) u126 126),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1103 85),(R u101 Z2317 101),Z3757,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1157 85),Z2394,Z3904⟩,⟨Z401,(R u62 Z1518 62),(R u36 Z2655 36),Z4010⟩,⟨(R Z614 u92 92),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2911,Z4130⟩,⟨(R Z957 u20 20),Z2047,Z3489,(R Z957 u20 20)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1232 u96 96),(R u79 Z2427 79),Z3927⟩,⟨Z471,(R u79 Z1595 79),(R u37 (R u21 Z2720 21) 37),(R Z4033 u20 20)⟩,⟨Z690,(R u101 Z1896 101),(R u123 (R u121 Z3040 121) 123),Z4149⟩,⟨Z1034,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3547,Z1034⟩⟩,⟨⟨Z139,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2483,(R Z3948 u78 78)⟩,⟨Z520,(R u37 (R u1 Z1672 1) 37),Z2806,Z4056⟩,⟨(R u32 Z794 32),(R u101 Z1939 101),Z3231,(R u32 Z794 32)⟩,⟨(R u85 Z1068 85),(R u106 Z2261 106),Z3668,(R u85 Z1068 85)⟩⟩,⟨⟨Z247,(R u85 Z1475 85),(R (R Z2592 u113 113) u122 122),Z3989⟩,⟨Z548,(R u36 Z1773 36),Z2862,Z4091⟩,⟨Z901,(R u101 Z1997 101),Z3321,Z901⟩,⟨(R u85 Z1107 85),Z2333,Z3820,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1128,(R u62 Z2349 62),Z3825⟩,⟨(R (R Z298 u69 69) u78 78),(R u32 Z1501 32),(R (R Z2615 u59 59) u179 179),Z3998⟩,⟨Z565,Z1791,(R (R Z2880 u64 64) u184 184),Z4096⟩,⟨Z920,Z2019,Z3328,Z920⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1191 32),Z2409,Z3913⟩,⟨(R u1 Z415 1),(R (R (R Z1552 u78 78) u96 96) u126 126),Z2677,(R Z4017 u20 20)⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 Z1873 37),(R u57 Z2927 57),Z4136⟩,⟨Z971,(R Z2058 u100 100),Z3501,Z971⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1251 57),Z2439,Z3934⟩,⟨Z488,(R u32 Z1608 32),Z2765,Z4041⟩,⟨(R u79 Z773 79),(R u37 Z1906 37),(R u62 (R u57 Z3111 57) 62),Z4155⟩,⟨(R Z1040 u92 92),Z2188,Z3610,(R Z1040 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),Z1355,(R u57 Z2490 57),(R Z3955 u78 78)⟩,⟨(R Z533 u15 15),Z1712,Z2815,Z4061⟩,⟨(R u79 Z812 79),(R u37 Z1961 37),(R Z3261 u125 125),(R u79 Z812 79)⟩,⟨(R u21 Z1077 21),Z2276,Z3742,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),(R (R Z2379 u78 78) u126 126),Z3895⟩,⟨(R u79 Z335 79),(R u62 Z1510 62),(R Z2643 u113 113),Z4002⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1813 u100 100),Z2900,Z4102⟩,⟨Z924,Z2026,Z3417,Z924⟩⟩,⟨⟨(R u65 Z63 65),Z1198,Z2414,(R Z3918 u78 78)⟩,⟨(R u65 Z443 65),(R u32 Z1558 32),Z2688,(R Z4024 u20 20)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3027 121) 123),Z4141⟩,⟨Z988,(R u57 Z2080 57),Z3519,Z988⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3939⟩,⟨(R u106 Z500 106),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u62 Z2770 62),Z4045⟩,⟨Z777,(R u37 Z1911 37),(R u62 Z3168 62),Z4161⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3639,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),(R Z3960 u78 78)⟩,⟨Z541,(R Z1737 u42 42),Z2830,Z4084⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),Z3307,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1083 21),(R u37 Z2290 37),Z3752,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),Z2387,(R Z3900 u20 20)⟩,⟨Z369,(R u32 Z1514 32),(R u36 Z2650 36),Z4007⟩,⟨Z600,(R u36 Z1825 36),Z2908,Z4127⟩,⟨Z936,Z2035,Z3427,Z936⟩⟩,⟨⟨(R u65 Z68 65),Z1221,(R u79 Z2418 79),Z3923⟩,⟨Z462,Z1571,(R u37 (R u21 Z2710 21) 37),(R Z4029 u20 20)⟩,⟨Z684,(R u101 Z1892 101),(R u123 (R u121 Z3037 121) 123),Z4145⟩,⟨Z1027,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3525,Z1027⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1335 u89 89) u92 92),Z2476,(R Z3944 u78 78)⟩,⟨Z512,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2791,Z4051⟩,⟨(R u32 Z791 32),(R u101 Z1936 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u32 Z791 32)⟩,⟨(R u85 Z1064 85),(R u106 Z2253 106),Z3663,(R u85 Z1064 85)⟩⟩,⟨⟨Z181,Z1447,(R (R Z2589 u113 113) u122 122),Z3984⟩,⟨(R u79 Z545 79),Z1765,Z2841,Z4088⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1986 101),Z3317,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1104 85),(R (R Z2325 u105 105) u125 125),Z3810,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),Z2399,Z3905⟩,⟨Z403,(R u62 Z1519 62),Z2658,Z4011⟩,⟨(R Z615 u92 92),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2923 57),Z4132⟩,⟨(R Z959 u20 20),Z2051,Z3491,(R Z959 u20 20)⟩⟩,⟨⟨Z88,(R u57 Z1239 57),(R u79 Z2428 79),Z3930⟩,⟨Z473,(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),Z4034⟩,⟨(R Z695 u142 142),(R u101 Z1898 101),(R u123 (R u121 Z3041 121) 123),Z4150⟩,⟨(R Z1036 u92 92),(R (R u106 Z2169 106) u122 122),Z3550,(R Z1036 u92 92)⟩⟩,⟨⟨Z141,(R (R Z1339 u89 89) u122 122),Z2484,(R Z3951 u78 78)⟩,⟨Z521,(R u37 (R u1 Z1677 1) 37),Z2811,Z4057⟩,⟨(R u32 Z796 32),(R u101 Z1940 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u32 Z796 32)⟩,⟨(R u85 Z1069 85),(R u106 Z2262 106),Z3670,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),Z2594,Z3990⟩,⟨(R u79 Z550 79),(R u36 Z1774 36),Z2863,Z4092⟩,⟨Z903,Z2009,Z3322,Z903⟩,⟨(R u85 Z1108 85),(R u62 Z2339 62),Z3821,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
