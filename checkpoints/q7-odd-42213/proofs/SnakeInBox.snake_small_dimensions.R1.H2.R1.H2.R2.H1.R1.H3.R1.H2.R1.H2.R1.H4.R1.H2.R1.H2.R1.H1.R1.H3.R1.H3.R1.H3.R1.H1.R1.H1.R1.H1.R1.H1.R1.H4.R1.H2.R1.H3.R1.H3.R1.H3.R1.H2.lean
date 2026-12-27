import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2536143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597547) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 16040845519) (lf 16712114389)) (node (lf 9731940485) (lf 1466515) (lf 9076798002144061571222) (lf 3326211)) (node (lf 7822230218758660702340) (lf 139101174472885) (lf 53332690051105) (lf 3162443)) (node (lf 1297089471455625232) (lf 15503843527) (lf 2056427) (lf 12080021539))) (node (node (node (lf 2483200005) (lf 14228111444) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 15101206733) (lf 2056315)) (node (lf 2951695233922430500872) (lf 1466519) (lf 14564368537) (lf 3195163)) (node (lf 1237127) (lf 12953575599) (lf 1859683) (lf 3244383)) (node (lf 106113677861009) (lf 972891882010476680) (lf 1135037413930401964) (lf 1376323))) (node (node (node (lf 2617319431) (lf 126459138850916) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 14430134419) (lf 68727664902204)) (node (lf 3422740499) (lf 12953395353) (lf 53332555817045) (lf 3162411)) (node (lf 155037179789339) (lf 1597507) (lf 130307497435301) (lf 11275468816)) (node (lf 125906229436549) (lf 1794255) (lf 7315529777) (lf 117659824472116))) (node (node (node (lf 1188959098322862084) (lf 1925246) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288702993) (lf 1098995421161226388) (lf 69827176415294)) (node (lf 10182836929063844724740) (lf 35738222026805) (lf 69825498701911) (lf 3326269)) (node (lf 14966595735) (lf 15369609413) (lf 1108016365720846502) (lf 11275534360)) (node (lf 15503515783) (lf 15906480269) (lf 2007267) (lf 12885778496)))) (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 1712209) (lf 16443547861)) (node (lf 13758472325) (lf 33538661834773) (lf 123709622509781) (lf 3227913)) (node (lf 1252013892092182534) (lf 12685058221) (lf 53332622934048) (lf 3293515)) (node (lf 1581217) (lf 15503777927) (lf 7315693613) (lf 14227767331))) (node (node (node (lf 9463472261) (lf 14362173526) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 1008921229322190992) (lf 8523833435)) (node (lf 114910844690577) (lf 1581237) (lf 9150593986187843240088) (lf 3244321)) (node (lf 1253401) (lf 35738356260913) (lf 1876069) (lf 3228003)) (node (lf 811043) (lf 118761216049288) (lf 7449927727) (lf 15033761888))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 51132995624981) (lf 1153060609606975724)) (node (lf 10403094675) (lf 4228358203) (lf 68725987057749) (lf 3309867)) (node (lf 12550627475) (lf 811075) (lf 1099004218327990436) (lf 13087408144)) (node (lf 1026919682631049348) (lf 1053962173398220994) (lf 60480387940400) (lf 12080472116))) (node (node (lf 11342520455) (lf 106114751783057) (lf 52232641372183) (lf 141304157634752)) (node (lf 12147925139) (lf 68723839311925) (lf 12913153249393756520526) (lf 3309887)) (node (lf 14966841499) (lf 15369543813) (lf 7047274597) (lf 13087473688)) (node (lf 11879653541) (lf 6376005711) (lf 2023651) (lf 12885934144)))) (node (node (node (node (lf 1597575) (lf 117661971955796) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 6510223437) (lf 16712130791)) (node (lf 11745239183) (lf 32988906012692) (lf 15101272279) (lf 3293453)) (node (lf 1253527) (lf 9298023808194401697964) (lf 141302345490649) (lf 3342673)) (node (lf 12953329809) (lf 127008023044231) (lf 68726792429645) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 14362329174) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 5704933395) (lf 16980598971)) (node (lf 7674638256168252850316) (lf 1581225) (lf 8255152219) (lf 3227941)) (node (lf 18143619751945) (lf 35738289143856) (lf 57731139018789) (lf 3342701)) (node (lf 55528894275589) (lf 745551) (lf 69826438291503) (lf 1925288))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 50583239802900) (lf 1139548161054703804)) (node (lf 1220629) (lf 8254906427) (lf 12839492374438441861204) (lf 3309873)) (node (lf 12684845197) (lf 1859779) (lf 61029942616135) (lf 125353990062096)) (node (lf 11745435815) (lf 7315529805) (lf 1007699) (lf 12080627764))) (node (node (lf 11342520453) (lf 1466419) (lf 51682885550102) (lf 3162371)) (node (lf 12147957909) (lf 106115557187765) (lf 123710025162959) (lf 3227973)) (node (lf 999903581619568782) (lf 8412670172895966150788) (lf 1925227) (lf 125354526933016)) (node (lf 385069) (lf 7449862223) (lf 2056403) (lf 14362894422)))) (node (node (node (node (lf 1409359877) (lf 14227955796) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 12396644407632502292496) (lf 2023655)) (node (lf 927837190414786694) (lf 12148056213) (lf 14564384921) (lf 3277079)) (node (lf 14429659287) (lf 1432179870104240174) (lf 1153045214564909216) (lf 3277149)) (node (lf 15100813465) (lf 14564335815) (lf 139104127590573) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 15772418144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719375) (lf 14430150867) (lf 68727732019293)) (node (lf 1543675923) (lf 2039977) (lf 16846151899) (lf 3227943)) (node (lf 17593863929864) (lf 35738154827808) (lf 468429893160960036) (lf 3219847)) (node (lf 125905692598437) (lf 1695949) (lf 7449976937) (lf 105565196386356))) (node (node (node (lf 7305658333200028598407) (lf 16644923512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362477615) (lf 1098997070630109380) (lf 69827243532351)) (node (lf 29138736029701) (lf 12550824091) (lf 1826911) (lf 3326259)) (node (lf 87971266199692) (lf 11953940565911115702338) (lf 468430992672604198) (lf 136349106503696)) (node (lf 15503532199) (lf 14027432133) (lf 679987) (lf 117660629778496))) (node (node (lf 11342651529) (lf 1482931) (lf 118211661586583) (lf 3252619)) (node (lf 12147925125) (lf 139100906021045) (lf 14967038159) (lf 3211591)) (node (lf 35736342700049) (lf 12027736550504854511682) (lf 1007723) (lf 136349643374616)) (node (lf 483375) (lf 14027448463) (lf 1728691) (lf 15435874371))))) (node (node (node (node (node (lf 155653) (lf 1925315) (lf 155653) (lf 155653)) (lf 1433773) (lf 14966972559) (lf 16980549861)) (node (lf 11611021453) (lf 12550824083) (lf 9076770979996205891734) (lf 3350935)) (node (lf 1237015) (lf 12953559213) (lf 53332689952801) (lf 3195211)) (node (lf 1297089473536073744) (lf 13893165191) (lf 1941613) (lf 12885426211))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 14027432081) (lf 8523849851)) (node (lf 2951695242168969052168) (lf 1564839) (lf 16711950553) (lf 3244315)) (node (lf 14429642887) (lf 1564859) (lf 6913040483) (lf 3318163)) (node (lf 303139) (lf 114362498449544) (lf 1957999) (lf 1597608))) (node (node (node (lf 4764803079) (lf 15301697636) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 14698569875) (lf 68727664771132)) (node (lf 5570224147) (lf 16711688361) (lf 68725987057755) (lf 3195179)) (node (lf 1269907) (lf 565315) (lf 1099008066820260036) (lf 98965710602256)) (node (lf 810742502202318980) (lf 1925327) (lf 7047094321) (lf 123157382692916))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 4362477585) (lf 1098997070629994644) (lf 69826371108926)) (node (lf 10182981044251920580612) (lf 68723839311931) (lf 69825498701903) (lf 3162431)) (node (lf 10403111055) (lf 13758931077) (lf 1108012517094375590) (lf 98966247473176)) (node (lf 1035923583082487942) (lf 1062963875027648652) (lf 2007251) (lf 15772155968)))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 6510223439) (lf 16443547829)) (node (lf 918828891648401540) (lf 29140480991253) (lf 14564384981) (lf 3293449)) (node (lf 1252047976952643590) (lf 139100905971885) (lf 53332622835744) (lf 3342667)) (node (lf 1843361) (lf 127008023109831) (lf 8389501005) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 1728595) (lf 8523833403)) (node (lf 6493974569610265067656) (lf 1482921) (lf 1794139) (lf 3326241)) (node (lf 18143619768341) (lf 35738356260897) (lf 59930162520133) (lf 3309923)) (node (lf 1351717) (lf 647245) (lf 8523735119) (lf 15302197348))) (node (node (node (lf 4765048839) (lf 15301853284) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 46734814781461) (lf 9445872513900345131196)) (node (lf 14161207443) (lf 4094124059) (lf 68725987057741) (lf 3326251)) (node (lf 12684894363) (lf 1614019) (lf 9003074083391570215076) (lf 116557896908816)) (node (lf 1368103) (lf 1679437) (lf 60480119504944) (lf 15772057652))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 51682885648454) (lf 1157563659344150720)) (node (lf 14295408787) (lf 68723839311917) (lf 12913288357932669026382) (lf 3326271)) (node (lf 855771900466610318) (lf 125908377247941) (lf 66527500755045) (lf 116558433779736)) (node (lf 11342749833) (lf 7449747535) (lf 2023635) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 53331750395921) (lf 16712130775)) (node (lf 13892722831) (lf 29140413874196) (lf 136904298930391) (lf 3178773)) (node (lf 14429659287) (lf 1564735) (lf 123710025113761) (lf 3162451)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 68726792429613) (lf 876579))) (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 6107619411) (lf 16846119099)) (node (lf 7674638256168252850312) (lf 1581209) (lf 6376087635) (lf 3309861)) (node (lf 17593863946260) (lf 35738289143840) (lf 59930162274341) (lf 3285391)) (node (lf 10773348923200854310916) (lf 876623) (lf 131407143362735) (lf 16644374648))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 46734747664404) (lf 1153060609204256956)) (node (lf 29138736029715) (lf 4501284810151336230938) (lf 12839492374438441861196) (lf 3326257)) (node (lf 10805747853) (lf 1613893) (lf 61029808365639) (lf 126453501706256)) (node (lf 96218610196615) (lf 6241755205) (lf 1007667) (lf 12885450816))) (node (node (lf 92919001391241) (lf 3959857203) (lf 122610110882003) (lf 3187075)) (node (lf 14295441557) (lf 12953559227) (lf 15101321431) (lf 3260741)) (node (lf 999903581619536014) (lf 1630279) (lf 893035) (lf 126454038577176)) (node (lf 368675) (lf 14027448519) (lf 2056371) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 15772319828) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 15101206735) (lf 2023639)) (node (lf 1187857) (lf 103915996881045) (lf 15101272277) (lf 3293463)) (node (lf 1237139) (lf 1432213954964701230) (lf 1153045214564843680) (lf 3293533)) (node (lf 12953329809) (lf 14027382921) (lf 130307497500845) (lf 1032227))) (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 14698586323) (lf 68727731888189)) (node (lf 3422724115) (lf 2039961) (lf 14967070875) (lf 3260711)) (node (lf 7969714099905612644488) (lf 17248559281) (lf 486444291670442020) (lf 3342715)) (node (lf 125906229469349) (lf 1679555) (lf 7449976913) (lf 12080144436))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 3288719377) (lf 972894631594852500) (lf 69826438225983)) (node (lf 46730922074117) (lf 16845856923) (lf 53332690034775) (lf 3178813)) (node (lf 103364831690900) (lf 11953868503918561476612) (lf 495453140528185382) (lf 138548129792016)) (node (lf 127004935774343) (lf 15906513101) (lf 67076786634802) (lf 123158187999296))) (node (node (lf 6198790635083801870468) (lf 12550840499) (lf 135804653068487) (lf 3260675)) (node (lf 14295408773) (lf 16980091067) (lf 1008928926708973774) (lf 3227975)) (node (lf 53328528744465) (lf 12027664488512300269574) (lf 1941739) (lf 138548666662936)) (node (lf 876591) (lf 14966972615) (lf 9224480056518695862450) (lf 15436636262))))) (node (node (node (node (node (lf 155655) (lf 16643981379) (lf 155655) (lf 155655)) (lf 1532077) (lf 16040714383) (lf 16980549845)) (node (lf 13758505101) (lf 1482805) (lf 9076798002144061472918) (lf 3178761)) (node (lf 47830433718291) (lf 139101174472877) (lf 53332555735073) (lf 3244363)) (node (lf 1319065) (lf 15503909063) (lf 8389501029) (lf 548899))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 123709085556881) (lf 8389615707)) (node (lf 97316511015053) (lf 1368215) (lf 15101272217) (lf 3277083)) (node (lf 1761431) (lf 1564847) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 319523) (lf 118760544960648) (lf 8523735143) (lf 14228455508))) (node (node (node (lf 1543626759) (lf 15772450916) (lf 1543626759) (lf 1543626759)) (lf 4058562945784431820814) (lf 8043744303020015894674) (lf 68726725247036)) (node (lf 3025491222364862709779) (lf 1116998272785121432) (lf 68725718605909) (lf 3244331)) (node (lf 1532059) (lf 581699) (lf 1099008066820260004) (lf 105562780467216)) (node (lf 1026915284316102788) (lf 1794243) (lf 60480388137040) (lf 125356405981236))) (node (node (node (lf 9731907719) (lf 16644030584) (lf 9731907719) (lf 9731907719)) (lf 11215908654132681342992) (lf 1761367) (lf 141304224751841)) (node (lf 10268876947) (lf 68723570860085) (lf 69825364451415) (lf 3211583)) (node (lf 14966546583) (lf 15369674949) (lf 1108016365720617126) (lf 105563317338136)) (node (lf 11342766245) (lf 1695823) (lf 2007219) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 1032259) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 53331750412305) (lf 16443416757)) (node (lf 9731956871) (lf 33538661720085) (lf 136903762043093) (lf 3326217)) (node (lf 10268893331) (lf 16980091061) (lf 53332488618016) (lf 3178833)) (node (lf 10805780625) (lf 118211393151111) (lf 8389500973) (lf 15033172003))) (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 5839167571) (lf 114248139091603012690067514)) (node (lf 7674566190327676371080) (lf 1482905) (lf 6376104027) (lf 3178789)) (node (lf 13745439023113) (lf 35738356162593) (lf 59930162520101) (lf 3178861)) (node (lf 29140078338053) (lf 745549) (lf 8523735087) (lf 15436415078))) (node (node (node (lf 2582715319200744800263) (lf 15435915366) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 16040452263) (lf 51132995510293) (lf 1153060609606975676)) (node (lf 14161240211) (lf 8254890043) (lf 68725718556749) (lf 3178801)) (node (lf 10403094669) (lf 1630403) (lf 1099008066820014244) (lf 117657408552976)) (node (lf 56628003266567) (lf 5436448837) (lf 59380607877168) (lf 136351522422836))) (node (node (lf 9731907717) (lf 106114751766673) (lf 51682885648406) (lf 141304157438144)) (node (lf 117110136283283) (lf 68723570810925) (lf 123710025195735) (lf 3350935)) (node (lf 999887088542466190) (lf 125907840311429) (lf 8121032807) (lf 117657945423896)) (node (lf 11879653513) (lf 6375989319) (lf 2023603) (lf 14228676692)))) (node (node (node (node (lf 106662426886276) (lf 125358553464916) (lf 106662426886276) (lf 106662426886276)) (lf 4094042157) (lf 5436448785) (lf 2040055)) (node (lf 11745222791) (lf 32988905898004) (lf 123709622509721) (lf 3211543)) (node (lf 10268893319) (lf 69823350956091) (lf 1153045214564909264) (lf 3227987)) (node (lf 15101075617) (lf 14027382981) (lf 110016824868412175078228012) (lf 1925155))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 5839151123) (lf 1135045110511911098)) (node (lf 7674638256168252833928) (lf 2040001) (lf 8255168603) (lf 3326245)) (node (lf 13745371906056) (lf 292768064666468384) (lf 486445941139456068) (lf 3252619)) (node (lf 99517413531813) (lf 876635) (lf 131407344877774) (lf 16912810108))) (node (node (node (lf 13355901063) (lf 15436071014) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 50583239688212) (lf 69827243663455)) (node (lf 46730922074131) (lf 12819341499) (lf 12839492372788973043788) (lf 3277107)) (node (lf 12684894357) (lf 55531042086981) (lf 495453140528414790) (lf 9664552976)) (node (lf 127005338443943) (lf 7315497029) (lf 811091) (lf 13087801408))) (node (node (lf 10268844169) (lf 3557187603) (lf 119311441748167) (lf 3195139)) (node (lf 117108257235077) (lf 139101174472891) (lf 15101321423) (lf 3293509)) (node (lf 999903581216882830) (lf 56630687948871) (lf 909419) (lf 10201423896)) (node (lf 483373) (lf 14966989007) (lf 1859795) (lf 15033983072)))) (node (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 14027448465) (lf 2039929)) (node (lf 44533509398537) (lf 9002857884217955877012) (lf 136904298930389) (lf 3326231)) (node (lf 14429642899) (lf 12953575611) (lf 9445746397715736690848) (lf 3342685)) (node (lf 15100813457) (lf 14027366537) (lf 139104127393965) (lf 12080971828))) (node (node (node (lf 1006706695) (lf 138553498501216) (lf 1006706695) (lf 1006706695)) (lf 4228243495) (lf 14295916691) (lf 68726792364093)) (node (lf 5570207763) (lf 12953493657) (lf 14698569883) (lf 3309863)) (node (lf 155035032051730) (lf 17248559265) (lf 486445941139210276) (lf 83572547584016)) (node (lf 125905424130181) (lf 1794253) (lf 7449976881) (lf 13087703092))) (node (node (node (lf 13745036271623) (lf 16913358972) (lf 13745036271623) (lf 13745036271623)) (lf 35737416605713) (lf 1098997070630109332) (lf 69827176546398)) (node (lf 46732801155093) (lf 9224227824150620029082) (lf 69825498701915) (lf 3277117)) (node (lf 103364831690892) (lf 11953940561512599404548) (lf 131407143297191) (lf 9664708624)) (node (lf 15503581351) (lf 15906480325) (lf 2023669) (lf 125357211287616))) (node (node (lf 1207006484530069517) (lf 12148170899) (lf 9076798002144061571270) (lf 3293443)) (node (lf 14295670933) (lf 106115557138605) (lf 1843297) (lf 3293511)) (node (lf 53330676293657) (lf 12027736546106338197510) (lf 1958123) (lf 10201579544)) (node (lf 483363) (lf 16040714439) (lf 16980582645) (lf 876611))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644595832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 8781650092566125265038) (lf 16980549813)) (node (lf 11610988677) (lf 33538661834789) (lf 9076798001593970114710) (lf 3211529)) (node (lf 47830433718279) (lf 16980123837) (lf 53332622934096) (lf 3260747)) (node (lf 1319057) (lf 14430036103) (lf 7315693645) (lf 1597475))) (node (node (node (lf 2508919334607006007301) (lf 126458199326806) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12684992677) (lf 15101206673) (lf 8389615675)) (node (lf 114910844559501) (lf 1107989973884518550) (lf 16711884953) (lf 3293467)) (node (lf 14429642887) (lf 1581121) (lf 15504023779) (lf 3162467)) (node (lf 417827) (lf 118761216065672) (lf 7449927759) (lf 14362673238))) (node (node (node (lf 2617434119) (lf 136354743648356) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 1744981) (lf 141304224653501)) (node (lf 10134659219) (lf 1531963) (lf 53332555767885) (lf 3260715)) (node (lf 1794203) (lf 680003) (lf 1062975421309026468) (lf 9664225296)) (node (lf 1026919682362613892) (lf 1925339) (lf 60480388137008) (lf 126455917625396))) (node (node (node (lf 10268778631) (lf 16912466044) (lf 10268778631) (lf 10268778631)) (lf 97318524493969) (lf 52232641470535) (lf 141304224555201)) (node (lf 117108257235091) (lf 35738221977645) (lf 69825364418639) (lf 3277119)) (node (lf 14966546575) (lf 14295801989) (lf 9076870067985174806694) (lf 10201096216)) (node (lf 11879653543) (lf 5436465223) (lf 2056439) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 1597566) (lf 1204359) (lf 1204359)) (lf 128655344124076) (lf 5436465169) (lf 9298276040562678857908)) (node (lf 96216999387271) (lf 32988906012708) (lf 119311441764505) (lf 3260685)) (node (lf 118207768879251) (lf 16980091053) (lf 123710025179345) (lf 3211601)) (node (lf 15100813465) (lf 127007486173319) (lf 7315497005) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 6107603027) (lf 16980599003)) (node (lf 7674638247921714299016) (lf 2039989) (lf 6241869907) (lf 3195173)) (node (lf 18143619768329) (lf 35738221944865) (lf 55531981545509) (lf 3309933)) (node (lf 55528894341157) (lf 876621) (lf 69826438291535) (lf 1376363))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 50583239802948) (lf 1153060609606910140)) (node (lf 7748434236364146507923) (lf 4228341811) (lf 12839366271999406669900) (lf 3211569)) (node (lf 12684845205) (lf 1728707) (lf 1892455) (lf 123154966773776)) (node (lf 1324083581831888902) (lf 6241787981) (lf 1007715) (lf 138550545711156))) (node (node (lf 10268778629) (lf 864788446912544912) (lf 47834259308566) (lf 141303889002688)) (node (lf 10268876933) (lf 11658900736126696767532) (lf 15101321435) (lf 3178821)) (node (lf 999903581619568790) (lf 125908377182341) (lf 8121032805) (lf 123155503644696)) (node (lf 792726454291169416) (lf 7449731143) (lf 2056419) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 6510223377) (lf 16577781975)) (node (lf 13892968591) (lf 12685058213) (lf 16711885015) (lf 3227927)) (node (lf 118207768879239) (lf 69823350956079) (lf 1013431976446263456) (lf 3178845)) (node (lf 12953329817) (lf 14564253893) (lf 139104127590605) (lf 16643981347))) (node (node (node (lf 13221798021) (lf 15033262176) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 102157552558725185994768402) (lf 2072701)) (node (lf 1204243) (lf 1384601) (lf 4501428942933745877018) (lf 3211559)) (node (lf 17593863946248) (lf 35738289045536) (lf 486445941139456036) (lf 3187075)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 131407344681134) (lf 1376382))) (node (node (node (lf 13356032135) (lf 16643981419) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 119311307415701) (lf 69827243663423)) (node (lf 46732801122323) (lf 12685107355) (lf 12839492374438441812044) (lf 3309875)) (node (lf 846764701211852940) (lf 55531042021381) (lf 495453140528414758) (lf 15771762704)) (node (lf 11342766215) (lf 7315628109) (lf 811059) (lf 116561118134336))) (node (node (lf 11342585993) (lf 11289668610479358230546) (lf 122609976631447) (lf 3227907)) (node (lf 117110136316053) (lf 12685107381) (lf 14967070935) (lf 3342661)) (node (lf 1318945) (lf 56630687883271) (lf 876643) (lf 15771828248)) (node (lf 385059) (lf 16040730831) (lf 1859763) (lf 15302418532)))) (node (node (node (node (lf 2483134469) (lf 138552693194836) (lf 2483134469) (lf 2483134469)) (lf 11879686309) (lf 123709085573265) (lf 1153058410315284696)) (node (lf 1771031555610981269512) (lf 1466535) (lf 16711885013) (lf 3162395)) (node (lf 14429642899) (lf 1581247) (lf 1153045214162190496) (lf 3211615)) (node (lf 15101075617) (lf 118761216065732) (lf 1067481769849749676) (lf 12886278208))) (node (node (node (lf 1543577607) (lf 15033417824) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 14698602707) (lf 68727664902236)) (node (lf 1812127763) (lf 12148088985) (lf 1126021967331868826) (lf 3326247)) (node (lf 155037179535378) (lf 9445602264933595480224) (lf 130307497681061) (lf 9663963152)) (node (lf 125906229502117) (lf 1695939) (lf 7449747505) (lf 116560312827956))) (node (node (node (lf 13745036271621) (lf 1032299) (lf 13745036271621) (lf 13745036271621)) (lf 4362477613) (lf 9002984002601856041108) (lf 69827176546366)) (node (lf 46732801122309) (lf 1548349) (lf 53332690001999) (lf 3309885)) (node (lf 103364831641740) (lf 14295867589) (lf 1108016365720846534) (lf 10200834072)) (node (lf 127005338427527) (lf 13758931085) (lf 2056437) (lf 126456722931776))) (node (node (lf 1207006484530044932) (lf 1532083) (lf 8191327264458147414166) (lf 3318163)) (node (lf 117110136283269) (lf 12953559221) (lf 53332690051153) (lf 3342663)) (node (lf 53330676293649) (lf 14430101703) (lf 1925347) (lf 1376291)) (node (lf 876603) (lf 13893165199) (lf 16712114405) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa316c5790c59 0x1942434c37509be 0x188c330486b85be 0x21be216846c90db) (w 0x21c631f85d1089d 0x22a439c5d10cc1 0x177c32743df87be 0x374148464f8ca6)) (q (w 0x151c2f0854c8ca7 0x19cc35681b28a8f 0x15822a6c0070ce2 0x197a2f6c5ed0bee) (w 0x13bc1e448758b4a 0x1764236487789ea 0xd4075801490f3 0x116a43dc45908ba))) (q (q (w 0x117222dc4630bc6 0x181432484638be2 0x21fe216845090fb 0x11fe23f85eb0909) (w 0x1aea242c4f106fe 0xaf43cf46bb8e66 0xc841074881857e 0x148c2aa4883863a)) (q (w 0x221e39c8702910b 0x187a444c42d08d5 0x1284409488b8c02 0x15b42e5488d894a) (w 0xacc15b879e911f 0x1d8415887649123 0x158a44ac8911127 0x1f7c1c2861703b2)))) (q (q (q (w 0x158a44bc7d90f3e 0xe142414899870a 0x2276311865c9137 0x11ac44fc5d10cb9) (w 0x228e1af84589143 0x197a452c42d08a5 0x211410748a78c46 0x11fa0dac1b50376)) (q (w 0x1ce435048a9870e 0x22ae34a81088d43 0x5b2456c35f08b5 0x160c32848af830a) (w 0x9cc32e831a9163 0x19fc34d48b38ba6 0x1a6e115820e8cff 0x22d62fe86051039))) (q (q (w 0x22043dc82c10f39 0x181c30287be8583 0x22de2b785cc9103 0xedc36487230e11) (w 0x1a0c36548b98402 0x75c02c46cb8402 0xc34303864c9177 0x22fe318820e917b)) (q (w 0x1a5a460c1850275 0x3cc3df46978e6a 0x169433148c381e2 0x231e302845c918b) (w 0xab4464c2b70f39 0xe941ec83a69197 0x1a76341869c919b 0x1eba403c8070029))))) (q (q (q (q (w 0xe1c24148cf856e 0x234e2b7877091a3 0x33a46ac1430029 0x3ac14088d78286) (w 0x236e30c856491b3 0x17e424148dd83b2 0x238607987a491bf 0x1982471c4f308fd)) (q (w 0x176422948e58c52 0x1b26364820091cf 0x11b2474c5e50c91 0x3ec22d48eb90e6) (w 0x10f41e4801506be 0x4ea43dc87b0876 0x7643d348ed80ea 0x23c60ec87a491df))) (q (q (w 0x5ac1fd84bb09f5 0xd942a444bb82e6 0x23d62ec829091e7 0xd341c0849f10f5) (w 0xa8c0ba487b80ae 0x23e639a867691ef 0x168247dc0070d8a 0x23f62a185490456)) (q (w 0xc2e17c830b041d 0xedc00388f90e09 0x23fe39a870491f3 0x11aa480c5cf0a6d) (w 0x51c25f490389c2 0x241e2cb8542920b 0xa0e14186310bf5 0x83a484c0850159)))) (q (q (q (w 0xf8a17dc2fb061e 0x1a0c340490b806a 0x1a0e13e80ce8d03 0x243622785d50a69) (w 0x150a487c27f0bf5 0x188c31f491186a6 0x245631785fa9227 0x142248bc6230c85)) (q (w 0x127c30f491982fa 0xce248ec6011237 0x1634320491f85d2 0x248e20b850a9243) (w 0x19de33c8677000d 0x1eda33cc5ff0a85 0x1764228492583b2 0x91c19f49278526))) (q (q (w 0x5140b742478496 0x24a617486428497 0x18fa495c1030265 0x754107492d87aa) (w 0x24be0a2815c83ab 0x18fa47dc8fb0401 0x174c14849318b06 0x24a417480dd1267)) (q (w 0x24de3cf879d126b 0x18fa362c6c50401 0x14d249cc4510ba2 0x1c141db493b8b9e) (w 0xbc6178820e8e0b 0xbde18482f7041d 0xc2622785d10c85 0xa0a49ec5f30539)))))) (q (q (q (q (q (w 0x37414942838882 0x25060a282dc927f 0x114a4a1c5990a89 0x174c330494586a6) (w 0x19cc3388006928f 0x19ce06e887e8ce3 0x40c23849498992 0x68c0d3893e9297)) (q (w 0x253e0ec879e929b 0xdcc21689031249 0x25460a383c8924b 0x23c41c2892511dd) (w 0x23c61b7854891df 0x4e20a5c14b02e9 0x50c0ad492581b2 0x23bc300887a92a7))) (q (q (w 0x23be04180b090f7 0x255614885d30c85 0x235234fc7370d3d 0x115c0af815b0102) (w 0x23561b7845a88af 0x1e9c4abc4e10f6d 0x10f414085fa92b3 0x257607588d692b7)) (q (w 0x21ea46cc43d11b1 0x18fa43dc2b90f62 0x10e4240495f8b0a 0xb6c16c85fa92c3) (w 0x1634176864085b3 0xedc443871e85b7 0xb5e16b8310910f 0xbc24b1c10308dd)))) (q (q (q (w 0x128c3d442f185fa 0x5bc1ff895085fb 0x25461a6887702e6 0x116a4b2c4f30a2d) (w 0x160c2e3496786a6 0x46c0a4817492d3 0x175c29b41498646 0x25ae2ea855482eb)) (q (w 0x244059496d88de 0x25c62d2865c92df 0x25ce30885270ac5 0x25d621f84ed08f9) (w 0x186c08f84410905 0xc0442e82f092ef 0xbcc181820e85e3 0xc0e291855685e7))) (q (q (w 0x22e24bcc3fd0b6d 0x15824bdc5af0b62 0x16942ab497d8a4e 0x26062e7855492ff) (w 0x21da4c1c4210a3d 0x152a43bc7bd0f96 0x13cc28e429b8536 0x261e2768518930b)) (q (w 0x9524c4c5850c81 0x12244b042558122 0x262e2d1855e92c3 0x56a03dc07b074d) (w 0x169440b498d828a 0x26460288562931f 0x5ca340c681000d 0x23405949938122))))) (q (q (q (q (w 0x265e1c483a6932b 0x57a4ccc5a50b8d 0x148c2ac499b805e 0x160c3108650933b) (w 0x26860498406933f 0x83a4d1c3650389 0x262a17ac30505ea 0x23fc378498b86e6)) (q (w 0x71247fc35d076e 0xf7a0e2c02f0452 0x160431a43df8062 0x16d62be85b48c6b) (w 0x11121c9c34d0725 0xd2c1b84445869e 0x1216248848486e3 0x167a2dbc57d0b6d))) (q (q (w 0x15ec2d0459f8af6 0x25e62be89788b43 0x73a2cac5730b29 0x69c13b41cf834a) (w 0x10de1a3843684ef 0xd721acc34306b1 0xd141bd435d8686 0xde61a2837886f7)) (q (w 0xd6a1bec34506f9 0x15dc292435b8686 0x6ce0d181b28a4b 0x250a479c60911e5) (w 0x182447849438c06 0x25460c5895091e3 0x115a4bdc57512f5 0x68c2a644578696)))) (q (q (q (w 0x19f633e80068a9b 0x1a33ac675000d 0x1b0410040078cf6 0x1b0636182008cf7) (w 0x9da100c6c70401 0x1b5c13b46c38daa 0x9de36c82768d8f 0xeda36ac701076d)) (q (w 0x1c1c1db46d78e06 0x1c0638483b68db3 0x10da1dbc70b076d 0x1c4c21b47038e2a) (w 0x1c1e3948524886f 0x1492384c72b0a49 0x1cec31645258e4e 0x1b8e39b86e28c5b))) (q (q (w 0x1b5233dc7370cf5 0x1cdc21b46d58e6e 0x149639b8524886f 0x19d2357c7390d5d) (w 0x1ce436046758e72 0x1b5e39c86d68d83 0x1ac2344c7350d11 0x1cd435c46b18e6a)) (q (w 0x1bc639a86f08d73 0x1c0a37dc7350df5 0x1cd438347038e6a 0x1bce39986f28e0f) (w 0x1a347c7330d1d 0x1ccc10040078e66 0x1b6639986d88403 0x1a42345c7230d15))))))) (q (q (q (q (q (q (w 0x1c8c35346918e46 0x1bd639186f48d4f 0x1c6a37ec7230df9 0x1c8c33e470b8e46) (w 0x1c0639187008cfb 0x1ad2375c6ed0dd5 0x1bb435f46b58dda 0x1a36376868c8d7f)) (q (w 0x1aaa370c6ed0dc1 0x1bb436946ab8dda 0x9de37682768da7 0x52376c8030029) (w 0xd3c00a43bf877e 0xd2e1a58014869f 0x52389c7870029 0xd0400a47159002))) (q (q (w 0xd361a680148683 0x521a8c3510029 0xf1400a43bb8776 0x1c6e3d18014878b) (w 0x52391c7f70029 0x1f5400a47278fda 0x1cae40580148e53 0x52399c80f0029)) (q (w 0x1fec00a47358fe2 0x1ce63b480148e6f 0x5239dc7f50029 0x1d2400a47698f7a) (w 0x4e00983c8802b 0xf22006c00d0791 0x6a438440118022 0x14960d485248793)))) (q (q (q (w 0x115a383c1a90e0d 0x175c1494457830e 0x10f41b3834e8e13 0x1d26302845d08b6) (w 0x1e1e13a827311f5 0x340088013100d 0x4341a547a390b2 0x18642b147bd822a)) (q (w 0x19323f6c1d90fab 0x17c43f8c59f045e 0x181422e845b07ba 0x16943e347f590fa) (w 0x1fee13183368fef 0x4543de834d0749 0x15bc3e24801821a 0x202e2b7884a9007))) (q (q (w 0x2052407c56f1091 0x1fc4324487d8ade 0x454086871a8fe3 0x4560ec8560821b) (w 0x18842b385a30cbd 0x1bbc1ad49a58bde 0x26a60e2815e934f 0x26ae29b85cf0c7d)) (q (w 0x26b6218842f11f1 0xa424d7c22b0b3d 0x89445f49b191ce 0x83a45fc64f0c9a) (w 0x23924d9c26d04d2 0x10441db48e589ba 0x161c1db49b58816 0x26e6314865c936f))))) (q (q (q (q (w 0x161c2e249bb936a 0x26fe2f88482937b 0x171a4dcc4dd1371 0x24124e0c5730aea) (w 0x270e31784f7087e 0x9f4220811d019d 0x1d6213ec0e90286 0x1a624e2c8591366)) (q (w 0x16524e3c10b000e 0x113a397c7010e5e 0x137428449c98982 0x14ac2ed49cb8982) (w 0x273e318864c939b 0x11724e8c1870e89 0x275607e89d38916 0x148c4ebc5a50aa9))) (q (q (w 0x44009872893b3 0x14cc2e649db801a 0x17144cf865c93bb 0x340088732933f) (w 0x1b405a49df90c2 0x1944ca49e18102 0x278e2c185c4932b 0x2796375862b0631)) (q (w 0x1b4006841d0169 0x20c05549e78102 0x14324f5c08d13d3 0x15d42e249ed8822) (w 0x16942e249ef8ae6 0x22a609188a893e3 0x15cc2bc864110b5 0x27d6311898893e7)))) (q (q (q (w 0x27524fbc5790c7d 0x197a4eac4390c1a 0x48c46849f98592 0x27ee27c847e91a3) (w 0x197a4fec6270c85 0x113a4ffc2370476 0x198a500c3470686 0xa72501c2370476)) (q (w 0x1b543864a0584f2 0x185c1c2847c8e1b 0xd6c34086f6940f 0x1202504c3430046) (w 0x952505c4390916 0x15dc29b4255864a 0x27de2b989f6941b 0x283e2c883551219))) (q (q (w 0x1562508c2e313f9 0x8d41814a138092 0xd544d64a158476 0x285e500845108aa) (w 0xfb450cc3f10aa9 0x284e0238a129437 0x135250ec5230a69 0x1b6433b871901aa)) (q (w 0x2f421b4a1f8e0a 0x274a21bc449095e 0x17cc32649d38872 0x15d432e4a21853a) (w 0x18ac3304a238af2 0xf5c29a4a25862a 0x28863038a20944f 0x284a514c3850abd)))))) (q (q (q (q (q (w 0xb7c1994a2b8a46 0x1922516c64d0626 0xfac32e4a2f8b06 0x2832518c4e30a16) (w 0x8543204a0d8ae6 0xc541994a338b26 0x14b629685da946b 0x24ec3204a378c72)) (q (w 0x28e601b834a9277 0x24062c989011465 0x1142519c1dd054d 0x1c8a51dc0d50186) (w 0x28f600680130022 0x226a51fc3cd089d 0x2812520c4390916 0xc4c33049a99352))) (q (q (w 0x291609282a69487 0x12024edc7e313b5 0xf444864a478bf2 0x138c3304a49879a) (w 0x15cc2bb85349497 0x293e315865e949b 0x23ea528c0130699 0xb8c51a48fb85d6)) (q (w 0x294e1868a04946b 0x4c00680110e69 0x1b9c18d4a559056 0x296630d88d094af) (w 0x113a52dca251171 0x18c43284a5d885e 0x122c21c8a0694bf 0x29862d1865c940f)))) (q (q (q (w 0x1422531c385074d 0x13743804a6587d2 0x13743824a6789c6 0x10bc4e44a6989c6) (w 0x218400989de9393 0x29ae264850893bf 0x158a209c4130a19 0x2432536c4870bea)) (q (w 0x2942486c4c90b0a 0x14d2528c37f070e 0xd8c1d44a6f879a 0x29ce312863e94e3) (w 0x29d61bf84f908f9 0x29de46683710749 0xb61d3802d073d 0xe8253cc371073d))) (q (q (w 0xd8e03683630846 0xd3a53dc62310e9 0x140431f4a7d8882 0x29fe31185850cba) (w 0x1eaa540c3f70b6d 0x285419b4a838556 0x286e50d850a950b 0xd3a543c04b06f5)) (q (w 0xd544384a89870e 0x299428645918b22 0x299602d81ee90e3 0x2a2e1f583e70aa9) (w 0xa40584a1b9436 0x97419c4a8d8166 0xd5c06d845484bb 0x2a461748640951f))))) (q (q (q (q (w 0x2a4e00386990211 0x227228ec41b0a39 0x180422f4a958b4a 0x2a66033871a952f) (w 0x24ea54dc38512ed 0x13c4c84a9d8b0a 0x26461748a9c809f 0x2a7617485850c89)) (q (w 0x1eaa54fc1190901 0x15740f14aa18ade 0x173202bc057049a 0x19c1a7455d882e) (w 0x2a9620b850c9547 0x268a553c4d91151 0x10241d149a386ce 0x19c4377835c9553))) (q (q (w 0x2ab62b687ac9557 0xfbc2d6862b1171 0x2abe23586630cc2 0x1c6a04cc09902e5) (w 0x1582558c0e501de 0x19e243dc55f10f6 0x48438d4ab38a4e 0x3a438d4ab58236)) (q (w 0x268e4d1845a956f 0x3b438d4ab9893e 0x7844b940ff81fe 0x2af606e84509577) (w 0x116255fc5ab0cb9 0xd9422c4ac18872 0x126c4d14ac38936 0x2b1613185ca9347)))) (q (q (q (w 0x2b1e29185690a6d 0x56255bc0f9156d 0x11420b0c16102ca 0x114a0b2c4ad0966) (w 0x12ce1a1834701ba 0x2b262ff85270bf5 0x1172565c6230bb5 0x1804566c459006a)) (q (w 0x2b460be8132959f 0x116a569c25302e5 0x2b5e07d8ad586ce 0x145a56cc1930a2d) (w 0x185c5144adb884e 0x2b7e1b2845e95bb 0x70a570c6170905 0xc1c3274ae38456))) (q (q (w 0x226e30b889a95cb 0xe922a0c54108c1 0x18143284ae7870a 0x29e60168a7895d3) (w 0x23ca575c6b10365 0xd942a34aed8a4e 0x2bc624d8acc95df 0x3bc0af80290275)) (q (w 0x12041fd84828053 0x184c246848087f7 0x6360c688ec95e7 0x187a476c6650c99) (w 0x127422e4af58c22 0x26cc19f4af78bfa 0x11f402a848095f3 0x2bf61ee859e95f7)))))))) (q (q (q (q (q (q (q (w 0x145257fc18b0a31 0x17ac30f4b0189ea 0x2c161b285429607 0x228a56fc60915bd) (w 0x10e42458b078c0a 0x2c2e0bd89229613 0x2c3630280f308b9 0x22a2587c0670275)) (q (w 0x12444544b1189f2 0x108428b4b1389e6 0x2c5e1b2845a962b 0x10f422e40f781ee) (w 0x2c6e11885a09633 0x152258ec43d15bd 0x13d428b4b1f8a4e 0x11642f886489643))) (q (q (w 0x2c8e30283d907b6 0x159630b83850ac9 0x572592c18b0a3d 0xbac4904b27810a) (w 0x2ca60c585169243 0x226a595c2e9051d 0xd941cf4b2d8882 0x2cc60d58546965f)) (q (w 0x3da599c3f50741 0xd9456040f78942 0x10fc27b84809583 0x2cde18982a6966b) (w 0x1e8259cc43f0901 0x2b8c2a14b3b856e 0x2b8e2f185f50a92 0x240a073c0e71639)))) (q (q (q (w 0xa9a59ec347068a 0x1e41d44b3f8c36 0x2d0e30284589683 0x275e1a4834513ad) (w 0x20325a2c2290385 0x1fbc1a283471206 0x2d1c24d87f2968f 0x2cec3b384b30fd6)) (q (w 0x2d2635d81ce968f 0x2d2e3dd82ab0f41 0x2d2a5a3c48b168e 0x1fac59d87670966) (w 0xba41994b47968e 0x3400987269697 0x29f25a6c81b0022 0x185c23f84810722))) (q (q (w 0x394077872694fb 0x2d3e042815881cb 0x11ba5a8c2490b6d 0x12b41db4b53885a) (w 0x185c5204b5587ae 0x243e30c890e9483 0x70a445c49d1115 0x8fc0e74b57806e)) (q (w 0x1fb25acc5550ab2 0x10744d04b5b8a4e 0x83c17d8a5e9343 0x35c06f868094bf) (w 0xc26264830896bb 0x3400880130e71 0x10840084b5f8eee 0xa6c3284b618836))))) (q (q (q (q (w 0xa6e2fa85e30be2 0xa425b1c2d5041d 0x182456047878f0e 0x2d9617686429583) (w 0xa5413a80251525 0x7ba549c44d0522 0x6de03581b704d6 0xdf25b3caeb0d89)) (q (w 0x69c5954b6987ce 0xc4c1994b2b8346 0x2cc0a980ae96d7 0x54e0ee897c815f) (w 0x11b24bec2ab0efd 0x4c3894b6d913e 0x250a5b7c00d0022 0x122c56f4b71837e))) (q (q (w 0x17d44794b738872 0x21ae2c1886a96eb 0x1512514c5271451 0x13644b849319262) (w 0x188c270897096ef 0x6a40d2897e96f3 0x188c270865c834b 0x2dee264887e92ff)) (q (w 0x1e025bec4910901 0x1182595c97d1656 0x1dfa5bfc60906ca 0x2cae59587830562) (w 0xea25c0c2b70efd 0xf6c2a14b8387b6 0x25f44a68780970b 0x2e262648450970f)))) (q (q (q (w 0x2e2e1f082310b3d 0x1d7a4f6c4c713d9 0x2e3e5c38b8d9702 0x1e040d181a70525) (w 0x10241cf4b9192fa 0x2e562f884609727 0x259a5cbc2b90efd 0x99c4b74b9981a2)) (q (w 0x17c42508b0c92df 0x2e6e1fa851e961b 0x69c21986290bb5 0xf3c26a4b9d8352) (w 0x2e862708918973f 0x2e8e215849b08b9 0x1e645c787890c0a 0x15b40d24ba59656))) (q (q (w 0x1dfc5ad8791034b 0x2ba41f082310b3e 0x176c235862106e6 0x62c0af81a9174a) (w 0x2cac3cc8b8f0f12 0x68c14782df01a2 0x25f43c08b91034e 0x5ca5d2cb970f2e)) (q (w 0x20404887130242 0x83c13183250e7e 0x196457483370462 0x50c0af87950c42) (w 0x3440c5815b028a 0x1e0414782df1722 0x13640d381a312fa 0x2e9c5d185da974f)))))) (q (q (q (q (q (w 0x2e3c3c486050352 0x69c0688b2b0f32 0x5ca5d1cba51722 0x4840478ba7864a) (w 0x2040418713041e 0x13645d181790e7e 0x56c0a18145174a 0x2e843c6818b02be)) (q (w 0x2e44068828f05be 0x1e040d18795034e 0xf7a047cb8d12fa 0x8c418f846115f2) (w 0x193432781450be2 0x344183815f02b6 0x199c30287951722 0x2cac3cc8b8f0f12))) (q (q (w 0xc644394713832a 0x4ac36d846d0dc6 0x2e44147850905de 0x1e0c389878d09c2) (w 0x7cc0d181a7011e 0x1e0459581fd03ee 0x23aa047cb8d12fa 0x2e7c285812b0632)) (q (w 0x1b6c36f86e30e16 0x7f40fb81f305de 0x7ce2708b8f1656 0x28c41f385d11205) (w 0xf3c38b86d503ef 0x7cc0be850b173e 0x13845c88b9d051e 0x1e4c3c281a3034e)))) (q (q (q (w 0x25f43c08b8f1656 0x54a0f9c08f171a 0x1e4410781538c32 0x168c04181450f1e) (w 0x57c0ad88b70ada 0xf5c1e785cd0b92 0xa3c36a82df065e 0x344268873f0e2e)) (q (w 0x139c272817702f2 0x1e0c5d28ba31722 0x23c0f9878d0e26 0x1e140d18795034e) (w 0x1e045c78b2b0f26 0x2e5c3cb8b8d12fa 0x7ce16f828e811f 0x142a0fec27f1281))) (q (q (w 0x23c3cd46db8812 0x1b8e1b983a4811f 0x2cb2389c79516dd 0x6943cb473f821e) (w 0x25343c441a5972e 0x68c0d381f28f07 0x157a0d3c97d0f02 0x83c389838b0b66)) (q (w 0x69c32785990b2e 0x18bc3cd81a50f22 0x1e542f385ef0c62 0x19320d2c08f0f16) (w 0x69630181a5034e 0x181423083530a75 0x34406e87890872 0x1e2c0d481a31722))))) (q (q (q (q (w 0x160c4be8781011e 0x6943c781a70c9e 0x226a0d1cb810ebe 0x68c3cc41a58932) (w 0x69e1c28b5a8347 0x1d7a0d1cb2b0345 0x1e2c24c848b0f06 0x6a64be8781011e)) (q (w 0x117430284f30cd5 0x6a40d1861b0902 0x2e5c5c387890872 0x1d7c092808f0f16) (w 0x23c3c580d1056e 0x23e3bf8b910562 0xf220d1cb3b0ecd 0xd2438341a98692))) (q (q (w 0xf261a4852483e7 0x2bca292c3e11635 0x12cc0d1453b8872 0x19ae2458ac08967) (w 0x1cfa073c4a101cd 0x15ac4ce47078932 0x1cfe2b583028e27 0x21ea3afc56b1455)) (q (w 0x182456147678c22 0x1e063088ac88eff 0x2d523c1c19d169d 0x126c3a447858ae6) (w 0x1e262b489d88e93 0x1cba2c8c4cd0b21 0x179c4d2472f8ae6 0x1e3610989008f17)))) (q (q (q (w 0x29223c7c4cd141d 0x1943a04791879e 0x1a44034793956e 0x131c1db47958f66) (w 0x17c42a047978982 0x1506326864f1442 0x11823ccc0fd061a 0x193c2f8822b15fa)) (q (w 0x3f418688bd1442 0xf842cf479b8c0a 0x22de5c5815e90f7 0x6c414948bd8c9e) (w 0x25360478aaa9203 0x11ba4bec4270a3d 0x19724cec435020a 0x6bc2e987870b5a))) (q (q (w 0x269604782950522 0x197433e85ad0d91 0xa4c2e9827504e6 0x276604785890a66) (w 0x2822507c8451479 0x23c09c81370172 0x2886082846c9413 0x11ac082837511f1)) (q (w 0x13aa47cc08f10de 0x14d2515c6d70e3e 0x13142274a3d8b0e 0x23c340894d076e) (w 0x1334496844e9493 0x190c01188fa9557 0x23ee0478451089e 0x23c338869301c1))))))) (q (q (q (q (q (q (w 0x2b065cd851881c3 0x8fe11a823f0b95 0x2d0a55fc5d1157d 0x85c3974ac38912) (w 0x972564c5c50b96 0x8b45b1425d82f2 0x22bc0ac815b049e 0x162445c422d82de)) (q (w 0x23c29c853707aa 0x185c1c28974849f 0x18a4272865c915f 0x2bce0c9816c92eb) (w 0x22e257cc6ff06f9 0x2bf604784e509ce 0x1182329c2730ca5 0x142258dc5e10bea))) (q (q (w 0x25ea595c50b079e 0x23c338497b811e 0x1e04780068ce3 0x26b233ac08f0ce9) (w 0x23c34049ad811e 0x19de04786768d03 0x1b2233ec08f0cf9 0x23c36546c9811e)) (q (w 0x1b1604786c48d97 0x1b0233dc08f0cf5 0x23c10046c1811e 0x285e0478a168403) (w 0x296a4e3c08f138d 0x23c45c4a5b811e 0x287e0478a1e9173 0x2a4a557c08f155d)))) (q (q (q (w 0x23c3c34a93811e 0x2cb60478b5c8f0f 0x1c6a047c08f16cd 0x3ac38d4b3b8022) (w 0x2d561748916969f 0x1dea5aec10308d9 0x1b6438c4b63856e 0x209a5b7cb9f16cf)) (q (w 0x1b225c0c82515da 0x1af40e74b878cfa 0x1ab40d94b8b8cfa 0x2e3e2938114971b) (w 0x1a1603086710d09 0x2e4636286b9039d 0x14225cbc4e70cc5 0x13042844b9b89c2))) (q (q (w 0x13843314b9d89b6 0x34008873a973f 0xeda5d1c8390026 0x175c2ab4ba58d02) (w 0x186c08f84809753 0x17cc4744bab8882 0x8c4117815e91d3 0x1b5438b84ce975b)) (q (w 0xa44010854c975f 0xfa42e24bb1851e 0x14f25d9c5ab0cba 0x19d44554bb5851a) (w 0x6c10987869157 0x4cc09c8295020e 0x76c1c88562976f 0x2e40704bb98c2e))))) (q (q (q (q (w 0x137c26d870481c3 0x2ef6250845a9777 0x159a07ac36701ea 0x18645c74bbf83b2) (w 0x1324327885c9783 0x18245824bc38af6 0x1ec25e2c57f0af6 0x1bec1be4bc783b2)) (q (w 0x181c3254bc98e0a 0x4d2325c57b0b02 0x1c3420c4bcb81ba 0x138427383d10e1b) (w 0x26645b685cb12ea 0x2f363ff85710b4a 0x22925e7c58d1171 0x206c4158bd181ba))) (q (q (w 0xac43d84bd386a6 0x2f5e0688b7e97ab 0x15825ecc4170b95 0x15f42bf8619178e) (w 0x2f6e3408af8978f 0x252e15383731295 0x21725eec6190ace 0x15fc08a4bdf95d2)) (q (w 0x2f8630c81158afa 0x217410582f10c95 0x15145ab854285e3 0xe9c213826e8c97) (w 0x2f8e064834c96af 0x18143244035806a 0x15125f2c57b0b02 0x8341058845036a)))) (q (q (q (w 0x2b0a0dac57f0af6 0x10e45664ac38872 0x18645df4be78c0a 0x25c25f4c57f0afa) (w 0x2f1c427846b0ba2 0x13641b9847b1056 0x206c1a98bd088f7 0x2d5c287849b0746)) (q (w 0xaac15b87cb0eee 0x7b45ea820b040e 0xf1c1e1882b09f6 0x1f2a0f6c61b08f6) (w 0x194415f885d05d2 0x15ec2c081790eee 0x2f3215fc2df0bba 0x198c2e7855508d2))) (q (q (w 0x95c2b685a510ea 0xcda1e3cbc7109e 0x2f543f18257057e 0x1f8c12b83c70662) (w 0xafe30d882b17aa 0x213c2b682571799 0x86c3c3447b978e 0x1f2c3768295002e)) (q (w 0x5bc155808d0286 0x40c083812b02e6 0x1d5c2b6899908f6 0x1ffc2b8817702f2) (w 0xc5c5e3884f04ae 0x2f543f182b70eee 0x1f8c12b83390626 0x194442e44fb97aa)))))) (q (q (q (q (q (w 0xb7c2bd858105d2 0x2d5e15587ca8a1f 0x20ac15f84fb0a1e 0x17745ea87e30c36) (w 0xba45ef41ed83da 0xafe2bd858105be 0x19420f6c1ed10c1 0xb7c174885d0c06)) (q (w 0xe4a27dc57b0b02 0x12941d3813b00aa 0x57c1ef80a700e6 0x37406888390eee) (w 0x217418888a50612 0x182430183531036 0x5dc0f485450a8e 0x81c23284fb0672))) (q (q (w 0x15fc2bd83c3041a 0x1f8c5e3828504ae 0x19a428f405597aa 0x12541ef80a700e7) (w 0x34441c877702be 0xc444d8830901ba 0x180c1a9881b10ba 0x7a42a285470c12)) (q (w 0x834103833902ee 0x1f8c12b857f0af6 0x1512106c28517aa 0xba442e860303d2) (w 0x15ec02a882b041a 0x2f543f1861d0afe 0x95c20485cc80ab 0x2f5428787e283d3)))) (q (q (q (w 0xcac5258860841b 0x213c5ea87e31436 0x7341814311978e 0x15c445c89ad0b52) (w 0x21d20e6c42f0ffe 0x1c5c430867b062e 0xf5c0e6831109a6 0x114c22a85d1085e)) (q (w 0x14e429a828d0362 0x213c291856b0ae2 0xba417082e7178e 0x2f543f182bf1036) (w 0x109c03b83a8839b 0x82c103849104de 0x1304493431197aa 0x169c2d480d1049e))) (q (q (w 0x29c447853302be 0xea420481e90152 0x82c103826f00ee 0x2f5412b87ff0ae2) (w 0x2f1c42785230ad6 0x40c59b40a786a6 0x3740be8133066e 0x20e405384990eee)) (q (w 0x17940e683530622 0xb8415f881b041a 0x1f8c0f6825705be 0x29e02a884517aa) (w 0x2a60be82b70eed 0x13cc15385f916f9 0xc4c0548839024a 0x95c05383310672))))) (q (q (q (q (w 0x29e5ea87e303da 0x179406e892b054d 0xafc195850f1036 0x16245c840a98626) (w 0x16944cc81070606 0x2a419c817908f6 0xc5418b82b70eee 0x2f543f182570ae2)) (q (w 0x21845e3884f0ad6 0x9bc04d83c68153 0x82c10380a910c2 0x154422882b17aa) (w 0x1565ab80a703da 0x29e422860b0369 0x2a610c821d0a6d 0x22e20dac2e90661))) (q (q (w 0xae442c41cd8486 0x1d41d3405580aa 0x7b6264893483d3 0x1ec20f4c49903d1) (w 0x5f419b405580aa 0x1894262863e840f 0x836089847e8417 0x1ec2137c257066d)) (q (w 0x22e202ac05503ce 0xae43d841e78b52 0xc463118640857f 0xf0e2c284c90c7d) (w 0xa521e3c4c312f5 0xc4c53d447b8356 0x16242c388b889f7 0x186c0928a0a8a1f)))) (q (q (q (w 0x2cde06c89009497 0x19725abc273051d 0xd6a5e6c4e30b5e 0x2f4649f829301b2) (w 0x148c3af846916b1 0x2fae06e829497bf 0x10f4140811b12b9 0x41406a813492bb)) (q (w 0x2fbe27383b697db 0x26c24e9c60513a5 0xc545274bf181ba 0x161c3c885cc97e7) (w 0x2596248896497eb 0x2fde1f38abf08d5 0x1604303830d0ca1 0x16ac2e54bf98af6))) (q (q (w 0x126c56d4bfb87d2 0x2ffe5fc87ca97fb 0x300631284ad0c7d 0x142428584c31369) (w 0x41408386809807 0x189c1728640980b 0x30265f0884e980f 0x1ec42e58c0b8b4a)) (q (w 0x213c1b98be8981b 0x10cc4b88be988d6 0x1c32607c7b10c52 0x3022608c7ff0ae2) (w 0x3044609c3d11332 0x1ec40bc8c0d17ee 0x2112608c777181e 0x213c2c38619171e))))))))) (q (q (q (q (q (q (q (q (w 0x8742d285ab1172 0x15c42be85cd0b96 0x2ffa60ac7b10ffe 0x304c45c4c1785ce) (w 0xce460a8bf7182e 0x1ffc2b88c0f1822 0x304618a83170f62 0x3044609c56d1811)) (q (w 0x21843d882bf10b2 0x21cc2d28be89823 0x304443087b10cc6 0x305615887e29823) (w 0x304642e87b11822 0x1ac04084270169 0x1d5c0a1808d0dda 0x5dc0bc816f02e6))) (q (q (w 0x13cc09287b100aa 0x179432840558eee 0x15ec2c082a71833 0xb7c189861b024a) (w 0x30761e885949837 0x213c2d289990e7e 0x303460d81cb03b2 0xce460b86cb0e62)) (q (w 0x21743d8857100aa 0xc4c4308315062e 0x216202ac2bf10b2 0x304e3d882bf1826) (w 0x2f543f1405580aa 0x2df202ac05517ab 0x4942798b7d8bc6 0x186c19882df0ca2)))) (q (q (q (w 0x193a60dc57b0b02 0x3744a3829105be 0x2f9443087cb1036 0x306c3f1866705e2) (w 0x15ec608882b00aa 0xbc642e88390eee 0x173c0838b910aad 0x30462d2897116da)) (q (w 0x1ec42b883151812 0x306e4308c130eee 0x28944398c1117d1 0x1ddc3d88c130ae2) (w 0x97c12c8c1b10c2 0x2baa5f4c7b1182a 0xa5400e803f134a 0x3745f881330272))) (q (q (w 0x206c3bb87ff0ae2 0x13cc15587cb12c2 0x186c18a86c5024a 0x15c4196832910c2) (w 0x269612c825f0f62 0x26943d88c0b0cc5 0x85445c49a590c2 0x20ac4d28bd49817)) (q (w 0xbc641c82f117d2 0x2f844278a9510c1 0x452178c2f10f62 0x4543d849a58c2e) (w 0x15b456e884e97c3 0xafc42c857f0afa 0x2fa64da850a8afb 0x73c3f186bf02fa))))) (q (q (q (q (w 0x155c083823d0562 0x25c42d285cf16da 0x15c46078bc7109e 0x1ddc60987b10ffe) (w 0x85c2e24c0f85e2 0x1afc4da85cb1823 0x8f40258b91039e 0x18a431585570aaa)) (q (w 0x213c4b885a50b9e 0x303c415861b17c2 0xbc460987ff0ae2 0x303e1a988a485e3) (w 0xb9c32886070f95 0x160412f833905be 0xbc44304c138af6 0x306e183865085e3))) (q (q (w 0x2f1c42788c510c1 0x269441542f185e2 0x5f45a549a5909e 0x2f1e06e8bfe9697) (w 0x1c6636c871909a5 0xbc43ff857109ce 0x2f1c452887f07a6 0x217443084e50eee)) (q (w 0xf3c2e54c1f85e2 0x1ffc2b8832d175e 0xf3c1eb85c49843 0x308419c825f15fa) (w 0x15c432d8317062a 0xbc427284e70ffe 0x308e24d85169843 0x5dc19685cb0812)))) (q (q (q (w 0x199c3f182f109b2 0xec3a44c2597ca 0x3640698677184f 0x1ffc2b88bb701a2) (w 0x15ec302865105be 0x97c3628bff0b02 0xc5c18a8c250672 0x21843bb85710cb6)) (q (w 0x181432882df05e2 0x199c3f185810af6 0x9cc1694bff97ca 0x1a8c362813f0c56) (w 0x3640698c270cee 0x13943ff857101a2 0x181432882df05e2 0x2fe43e585810af6))) (q (q (w 0x21d4604413f8eee 0x1f2c09f82910ba6 0xcc412f825917f2 0x199c16f87e317fe) (w 0x206c3028be50ca2 0x15ec2c08861183e 0x4fe41c885d0f62 0x2f52169c3d30e31)) (q (w 0x2fc23f1c055065a 0xf5c1e985cd065e 0x9643644be5879e 0x16ac5fd8a4f04be) (w 0x134c38b870b0daa 0x5943ff857117ca 0x2fe43e58bc705e2 0x22e25f2c85d0eee)))))) (q (q (q (q (q (w 0x16b42d58c0d079a 0x197c60b832f05c2 0x11542ec85d10522 0x2fe43e58be508a2) (w 0xbc40b287ff0ae2 0x217443087e3178e 0x1ec460a88390eee 0xa5401287868fc7)) (q (w 0xca412f87cb1362 0x15c402a83170556 0x2f1c43087b10ffe 0x194202ac77710ba) (w 0x15419982df16fa 0xbc426c857b0b02 0x4e401f81030c36 0x1ddc42e8bc70266))) (q (q (w 0x4fc41587e317aa 0x2bec37640559072 0x10e45f3861b1756 0x20ac02a881b0912) (w 0x217417884d9027e 0x138443040559072 0x160615587b0827f 0xb7c12c86530d91)) (q (w 0x2f0c60985cb14ce 0x1ffc2b884ff098e 0x19bc3bb817d05e2 0x1bb627e8327057e) (w 0x249c20880251359 0x1bb4286845108aa 0x1ffc2b884e30b4a 0x20ac30d8be1109e)))) (q (q (q (w 0x4e401f82f1027e 0x16043e580dd0266 0x2f54430877702fa 0x20aa376c05510ba) (w 0x292a09fc2f1027e 0x206c09f82f109b2 0x2f4a02ac0550dda 0x2f142a187cb0afa)) (q (w 0x15bc42280a70c06 0x15fc2bd885d00aa 0x1ec43bb82bf10b2 0x4fe213851a80ab) (w 0x5e43ab86ed8cd2 0x18dc17884d9064e 0x5dc15f80550eee 0x1f8e2c087ca8eaf))) (q (q (w 0x20e242ec3cf0b99 0x17123abcbd50eae 0x292e2c5863f079e 0x218402a8c21122d) (w 0xccc12c8bb701ba 0x1ffc2b882e90672 0x1f8c02a87771056 0x1d5e3d88c150eae)) (q (w 0xc9c33484910a31 0x20e431b82f109b2 0x1d5e15f80550eae 0x1d5a3f1c12512c1) (w 0x1d5e5ea88390316 0x17123f1c61b0fc5 0x1b2241cc9b50b16 0x30544b0c317062a))))) (q (q (q (q (w 0x196c16d8a4b14ce 0x1ec43ff85710c46 0x1d5c430805505e2 0x26922b8c5810f96) (w 0xbc43d884e114f6 0x21843ab80550ae2 0x22942ee891080ab 0x20ac40d80dd022a)) (q (w 0x29c3e5857d178a 0x15b42b7884f108a 0x1ddc2bf857b00aa 0x15615f88590f62) (w 0x2d4a053c98110e9 0x10b455541158ebe 0x15415b87b0857f 0xbc61f783b680ab))) (q (q (w 0x23522b8c66715c9 0x1afc0e7457b81f6 0x15fe0e5855a8afb 0x160636286271311) (w 0x25c43abc5cf0aad 0x132c20947778b4a 0x8f412185568827 0x1f2e20483a08f63)) (q (w 0x172a3ffc3ef1491 0x1be45b4837d07de 0x11ac08281070cea 0x172a40dc42d10de) (w 0x1fea415c3f107d2 0x2343a0484582f2 0x1641898761108a 0x2adc1c481e1054e)))) (q (q (q (w 0x206a427c2790c32 0x2166216846b068a 0x171c3c8858915f9 0xc5418b865b0b96) (w 0x110c34148619382 0x1c6c04280130286 0x278405980b50126 0x1a043a0803b084e)) (q (w 0x21841db88450316 0x1ebc3d087b709ca 0x15442c882b17ea 0xc8c16e48618f52) (w 0x83c00981430c66 0x244049871b05ee 0x18ce02a8279011a 0x27840598083010a))) (q (q (w 0x1d04213819d016a 0x35443088d584c6 0x153c3b087a901b6 0x2f2423749118f56) (w 0x1408281651056 0xf4c1a1886110b2 0x10b4229835708a2 0x1d843d488d50f5e)) (q (w 0x21662a789110f56 0x2162430c3ed08dd 0x864364484f909e 0x23564a6844e90b3) (w 0x3014340837708dd 0xd742568a5c9223 0x2e5a4d2c6f7076e 0x289c2274a4992c2))))))) (q (q (q (q (q (q (w 0x1b0c2ed4a2786aa 0x28620ffc57903fe 0x2272361c8f906ea 0xddc08a4a1987de) (w 0x29760bc8060822b 0x19dc0ff86c30e09 0xe4a361c42d000e 0xe8c05983ff011a)) (q (w 0x2aae38e84d287ff 0x11bc2358c0502ca 0x114422983d30686 0xec42694ae5885a) (w 0x134c1d8837c95f7 0x301437f871d15ca 0xf4c1a18135020e 0x2df6216845108a6))) (q (q (w 0x11aa5dbc1930a3d 0x2f162858bc396d2 0x1c625e3c68d00c1 0x26641ba89750b0a) (w 0xd0c3db87890b4a 0x114c3d7845107a6 0x10c1be4bd3885a 0x301437d846f026a)) (q (w 0x59441583b70e0a 0xf4c1a18bd31036 0x10b4229835708a2 0x23143db481b8f5e) (w 0x4e4361832d095a 0x4541ff805b17da 0xd4c232854f0a46 0xd5c22883d30686)))) (q (q (q (w 0x10b4229842704ae 0xffe13187410326 0x41c19786770b01 0x2fb409a813916fa) (w 0x278455a884f00b6 0x109c0c983ff0f5a 0x98c12f82590e82 0x4a43d4881b04ae)) (q (w 0xd5c1a18529050a 0xffe21684530f5e 0xedc5dd88691789 0x41c60286770dfe) (w 0x5f42608133020a 0xf4c1ab87af07fe 0x10b422884530686 0x7fe2bb81fe87ff))) (q (q (w 0x1c1436284c51421 0x131431286428b03 0xf9c26087049037 0x142c2358b2b0a12) (w 0x1e44286484f885a 0x213c26f8bbb0f2e 0x301433b800703fe 0x7fe0be842d020e)) (q (w 0x289431486c70bb5 0x1b0c35b8bdf0f6e 0x1e8408386750cfa 0x1b0e2168523144e) (w 0xdd41db84e50f6d 0x289c361886f08de 0x1e8421685231222 0xc344d446c38f5e))))) (q (q (q (q (w 0x2040af47918c0e 0xbac4b087b69353 0x2df63d783370672 0x2be41f7889d0f6d) (w 0x160257cc42d08d6 0x16063d787a104b2 0x16045e2c4e70f6d 0x1e3c5be878d15f2)) (q (w 0x19f40c587910f6a 0x4ac0838c050cee 0x1b0c3d080d10a52 0xa141ff80db01aa) (w 0x1e460c587908b03 0x16142e68c010e19 0x2be62c986408e1b 0x1c363d787a10e19))) (q (q (w 0x33c04984430025 0x1c6c0a1878302da 0x1c3412b89e1156a 0x5dc0bc8741084e) (w 0x2f6c01d8043026e 0xfb43c887b50f1e 0x1604437846f09b2 0xa1421687a90d86)) (q (w 0x35406d80d10a52 0x15413c83ff0f42 0xedc1aa844e8b03 0x137c26d86810f2e) (w 0x4dc437846f0086 0x1ebc2c0817d03fe 0xffc06d80d50f42 0x1b1a0ffc285085a)))) (q (q (q (w 0xfb436a43ff859e 0x5942698ae50e2e 0x10b4228845307a6 0x1b0e60287968b03) (w 0x114428084df0266 0x139c3f4470d885a 0x1e3e154879e8f07 0x188432e41ff83fe)) (q (w 0x189c32047918ca2 0x2df61e9894c95cb 0x425e9c107020a 0x2adc3c9808d1212) (w 0x2cea484c0550e82 0x56c0af8143010a 0x62c27784f51212 0x242602a8741084e))) (q (q (w 0x2340b6814d0159 0x5363a08ab70f26 0x2141078633174d 0x56c0af81bf028a) (w 0x24240a68793853a 0x4e40bc8741084e 0xc345e98017003a 0x1eac30587a10f6a)) (q (w 0x1ea40c582790206 0x248445c490980aa 0x21b41f782431677 0x242431184c5113a) (w 0x1ebc3d081ff144a 0x11ac228845307a6 0x24263db886f085a 0x24225d3c01d1299)))))) (q (q (q (q (q (w 0x41c5d3813902fa 0x1e840ff886f020a 0x10b4228845307a6 0x1e840ff894c9213) (w 0x10b4228845307a6 0x1e4a5e9c107020a 0x1e4e02a82790c16 0x1e4c17b83251325)) (q (w 0x5e43a08427029a 0x2f4c00b801d0272 0x114c0ff87ab0206 0x62c48484d9085a) (w 0x7447f414d80aa 0xbde237813507da 0x14045e9c01d0271 0x10b422984510e1a))) (q (q (w 0x1c340a687a88e1b 0x7fc484816505ee 0x114c1e987af0f42 0x5aa0a6c42d08a2) (w 0x59417b4909828a 0x114422983d310de 0x5343c742f7885a 0x2f6c4f887b6829b)) (q (w 0xeac1e683d50f1f 0x11ac37b87a106ba 0x25c45ed4bd5885a 0x1e8426983b10962) (w 0x2f7c3ff889c97bf 0x1edc3d787a1085a 0x1e3a3ffc42d08d6 0x1ffc1d583cf07ae)))) (q (q (q (w 0x113c216846b0f42 0x1e3e38e842d17aa 0x7040df87930115 0x1ed4186829d02be) (w 0xf5427589130f27 0x182c1d583ad0796 0x13643d4818b04f2 0x1eac226894d0fff)) (q (w 0x2f563d0872501a2 0x1ebc3d08bc51349 0xf2c266879297bf 0x13645ea844f17be) (w 0x10b43d4818b0f1e 0x40c06887ab0c16 0x28fc286478f84f2 0x137c5dd87938f2e))) (q (q (w 0x301433b878f109e 0x1e8421681070256 0x35406d81ff0f5e 0x77434d478f829a) (w 0x158c2a18549058e 0x176c30c852704ee 0xddc25a83c90f5a 0x25344d288ff0dde)) (q (w 0x1ebc3d0842d06ba 0xd4c1f683730f56 0x1eac305828500aa 0x70452987b484ef) (w 0x1ffc2758ab51226 0xb1e1ea83ad0c16 0x83c31981490e35 0x1d040ee822b0382))))) (q (q (q (q (w 0x5e42b185430a92 0x1eb409b86190a4e 0x19d4488803b0086 0x1e84163871f0e4a) (w 0xfb41b984d90c16 0xf2c1a9879f08de 0x21bc3d5827700aa 0x7fc226842d08de)) (q (w 0x53406a80db01a2 0x1bb43a041498f1e 0x18dc09b817702f2 0x1c5c34084d30086) (w 0x1e8430e86d5076e 0x11bc1f684d90f5e 0x9de25687a90f3e 0x254008841f080d))) (q (q (w 0x171438d820f0b46 0x51c0a181450116 0x6fc0c5815b02be 0x1ed41868a050382) (w 0xf2c26683cf07ae 0x1ea40a4844f04ee 0x3440ff87ab0c16 0x13640a680d501b6)) (q (w 0x1e3c237837310de 0xeda045c055085a 0x10c34081498f26 0x22c0be84db026e) (w 0x36c3d787a10f3e 0x11bc1f6814d01aa 0xaa43c7886f085a 0x53631e82948117)))) (q (q (q (w 0x7fe17782010db9 0x134a13bc2430631 0xfbc45c42c7876a 0xed61a2889d1446) (w 0x1f246028bef0fa1 0x101e33e86c68793 0x139c31182bf076d 0x4144a644eb89ca)) (q (w 0x1432319c345020e 0x6bc14a469b82fa 0x12c4178471f85ce 0x19f44b086610cc6) (w 0x3741ab871f180a 0xbc6083810507a6 0xb123c7c3d30c65 0x1e4e30e81290116))) (q (q (w 0xcfc2c182571331 0x1ed43338571060e 0x1e841d884c517b6 0x41c082846b08a2) (w 0x21bc3c9831f032a 0x1e7406e845306ae 0x134a3ffc08b085a 0x1ffc1db83ef113a)) (q (w 0x11ac22883d30f5e 0xd5c602871d0f52 0x10b43ce80dd08a6 0x1edc3d0808b10de) (w 0x22fc12382a68fff 0x199c326833f0bce 0xed2123c0550c06 0x1edc44e886d0486)))))))) (q (q (q (q (q (q (q (w 0x91c3da84c505da 0xa54138827305be 0x1eac3c78025127e 0x1e4c0ca831f0ffe) (w 0xf4c437846b0206 0x1e7406e845108a6 0x91e3d4808b085a 0x4d4099804314b9)) (q (w 0xed63468c0508de 0x9d42918acb0b01 0x4d4021868106fa 0x1c1460286fb08de) (w 0x11441e984e7076e 0x374229835702ca 0x1e843db868d885a 0x91c045879d0f5e))) (q (q (w 0x1c6c02982a68f1f 0x2d643d681430c32 0x9449f82710bae 0x1e8435f8c05002e) (w 0xeda029c1070206 0x5bc0b98053178a 0x40c2348195063e 0x5943c9878f05ee)) (q (w 0x1e843d4824709b2 0x114422983d30f5e 0x22c216879d01ba 0x91e0be884e80a7) (w 0xc6414881f105dd 0x19745cb85d30c56 0x1b7c1f782470f6e 0x19f433b87970dca)))) (q (q (q (w 0x114c1ab8c050cea 0x10b422884c908d6 0x1c344378107020a 0x1ebc3ce80dd00a6) (w 0xc62123c08b0f42 0xfbc12183b70dd6 0x9cc3db865d128e 0x940be893f0ba6)) (q (w 0x91c5d386330272 0x21bc2358105020e 0xf4c029870d0982 0x1ebc06e845108a6) (w 0x10b4045879d0f42 0x22e1758af880a7 0x25d41be85530bb5 0x2b92123c3b10962))) (q (q (w 0x12940c642e385c6 0x1bae0f085628c67 0x1e3e1f383ef0b89 0x19841f78629076d) (w 0xfbc38c47938cc6 0x1ffe33086630c52 0x162427c5ad0cc5 0xfbc38049a5811a)) (q (w 0x174c4a3865d07fe 0xb243304a3f9446 0xf9c2854a538c56 0xb1e1d782c694bb) (w 0xebe26684c50e09 0x2bea565c2e516ad 0x2df42294af98756 0x2be446a4afb88a2))))) (q (q (q (q (w 0xb3431648d58756 0x1c7446a42cd8962 0xb7c23d462d8d02 0x1c641eb885c91ab) (w 0xbe0178b4490bb 0x217641584ad10b9 0x2d5e3f48667107d 0x1a641f6810908dd)) (q (w 0x10b45968007076e 0x1a6606b80df0346 0x2df61ae86f50d65 0x70a5e2c5ef0a85) (w 0x1541074bd58b32 0x220e02a8882841f 0x23f217dc05505f5 0x15417948fd80aa))) (q (q (w 0x254602a895085e7 0xc2a17ac05505e9 0x154006430b80aa 0x22fe02a88be801b) (w 0x424d9c0551365 0x154009401180aa 0x279e02a89e68027 0x2d82528c05514a1)) (q (w 0x15452f4b6180aa 0x8b602a822c94bf 0x22aa02ac05503a9 0x1da20eac1a30172) (w 0x18e44e64bdf801a 0xf845d6859e8c73 0x277a1f0c15f0ca2 0x1cda4e6c4210836)))) (q (q (q (w 0x2f8600680130022 0xeda5f2c0530ec1 0x280406a83551222 0x10b45478451089e) (w 0x27460c489d09403 0x11ba5f6c2b10fd1 0x2af43be4bef86e6 0xdcc4b14bf58fa2)) (q (w 0x4c0088bde97f3 0x34009871a97bf 0x1f1c06a891097f7 0x2f925ffc42d0ec6) (w 0x284c5ac4c098556 0x304e29981b2981b 0x11ba60ac2e90c89 0x301409b86810086))) (q (q (w 0x305e216817d01aa 0x302260fc5d3051d 0x24a43b14c09855a 0x1dc1d149298ef6) (w 0xb8417386c89843 0x1dbc06e87c2984b 0x2cc6598828e984f 0x2cc2614cc1f0c85)) (q (w 0x2cc62c186430ba6 0x1dc2615cb7d0365 0x167a616c7c501ba 0x57c3288083010a) (w 0x30c617388b8985f 0x2fd2619c2b70f51 0x10b460487b7056e 0x305e06d8c1697eb)))))) (q (q (q (q (q (w 0x1c6a61ac63d0b8d 0x145c09d8b6100de 0x8b40a18147094a 0x30de2c2853c845b) (w 0x2aa61cc10316a5 0x57c0b182fb04ce 0x2aa0b1c08102b2 0x12b45154c3b8122)) (q (w 0x1c3660b870c9457 0x2fd261ec05d026d 0x168c5624a2b9456 0xa54197885c958b) (w 0x5141074c3f8272 0xbec0af815b0106 0x2d8e5b187b49883 0x19c4299821b1719))) (q (q (w 0xa542e980250c82 0x41c0828bf10522 0xc8c1074b8d81ba 0x148c5ac4c43864a) (w 0x311e60487d0988b 0x2182624c2b10f6d 0x20342168a2b171a 0xba45fa84cd0992)) (q (w 0x21866238c490fd2 0x1edc43082b70ef9 0x28ae5f687b690c3 0x1c3626f870d0f2d) (w 0x160400e8025187d 0x2fd4406870d10c2 0x1f4421680dd08a6 0xadc3be8a2b1812)))) (q (q (q (w 0xac43dc45818f6e 0x114a386cbe51812 0x10b460b8c0517a6 0x142c02d87ca90c3) (w 0x37c0ea47cb8272 0x2fd62f2894083ab 0x1a0429782cd0bb5 0x114c14982911202)) (q (w 0x305e156879c859b 0x74e0e9809500b1 0x248a61fcbad0ca1 0x1240ea4c4b82fe) (w 0x99c17d4c4d88d6 0x108c04280b502be 0x3146113864e989f 0x3082160c2c10e19))) (q (q (w 0xac43ed470d884e 0x2e3262ac7a918a7 0x9457d4c5785d2 0xb3614982cd18b3) (w 0x2bea62dc12903a9 0x9d401286410a66 0xa4414a84530ba6 0x316e1748c5b085a)) (q (w 0xb3622982cd08a1 0x317617381af051d 0x316a62fc0dd03a9 0x316e02481290346) (w 0x15325fdc01117f5 0x1e5a2a6c02505ce 0x21860be850910c2 0x20fc254817d0f95))))) (q (q (q (q (w 0xdcc30e8465088e 0x374229835308d6 0x172a3e5c42d0efa 0xcdc0bc84190b52) (w 0x1c7c3648a150f62 0x301457d867d0e22 0x1f2c27e845307a6 0xb3413985d7157a)) (q (w 0x41c0828c5701ba 0xdd4623880d10de 0x10b4515877d08d6 0x30843ae4c618b02) (w 0xd4c00e813902f2 0x1c6425589cd18c2 0x114c27e83d306e6 0x11ac1ba80dd0f6e))) (q (q (w 0x2af44068c570f96 0x28ac4378c47085a 0x16da255c5810efa 0xc941ab8bdb07ca) (w 0x764153884b11b6 0x12ac42a861916b6 0x315c22982cd04e2 0x11ac1b98c4701ba)) (q (w 0x21bc0818107020a 0x1edc2c0842d0efa 0x83a166ca2b101a 0x1fb2255c2fb131a) (w 0xadc3db45818bee 0xf9c1db42cd859a 0x142c4e58b2b180a 0xd14270812b01b6)))) (q (q (q (w 0x263603487288f97 0x13aa623c7ed0e6d 0x154c0d44c57980a 0x2b9416786390bb6) (w 0x6a6311865d14a6 0x1cea31cc4a5161d 0x1a0239dc11b0242 0x1b1a587c0d501b6)) (q (w 0x244c29585db0176 0x8c22688ff1422 0x311a05dc7010c46 0x16b432f46c786a2) (w 0xafc21680ba9423 0xebc47d40bb8c46 0x21b408483170d2e 0x1241a28a250c46))) (q (q (w 0xb34437842d08d6 0x195c0e783028213 0x36c6024c47862e 0xafc08484c5076e) (w 0x113c23583450c46 0x21bc21684530172 0x11ac44e83ef059a 0x23ea084c2cd085a)) (q (w 0x28fa47dc0b9089a 0x2f242a985db0182 0xfbc47d887f098a 0x21b444e82bf062e) (w 0x1241a28a250c46 0xb04437842d08d6 0x311c25b40c1859a 0x1c7412384d28aa7))))))) (q (q (q (q (q (q (w 0x289434084070dfe 0x10b42358049068a 0x25c4314871891f7 0xffc4534a3f86ea) (w 0x236c29085a30bb6 0x11bc0ec83730fda 0x13ac62b870117fe 0x1eec2168623057e)) (q (w 0x36c06a84e709ca 0x8a40e443ff8ec6 0x2ffe0f789e1016a 0x76403b8427171e) (w 0x168c3fb87430c32 0x21742e2825704c6 0xffc38c83d7079e 0x114c22788cb0316))) (q (q (w 0x1e743dd82c1085a 0x13843e184e709ca 0x2e3a1ffcc09059a 0x2e3e30c8b5b12f2) (w 0x4e40bc86ed0e85 0x2ec1da801d0316 0x1874216863709d6 0x1f0c26c87bb064e)) (q (w 0xffc465876309c2 0xb3416084e509ce 0x1c343a140bb9812 0x10c09b86ed82f2) (w 0x1eec1aa8a011792 0x1c361b9876306a6 0xf341ea87f70b89 0x1c343e288ff16b6)))) (q (q (q (w 0x1f0c3dd837308d2 0x1e7427284e709c2 0x1c3616682c11812 0x17142d18bc10fed) (w 0xd541e683d50f8a 0x1134386846f0792 0x1e743dd842d0046 0x1d8c1ff82cd09ca)) (q (w 0x21fa1e4cc091196 0xffc05d83c905a6 0xb3427084e509ce 0x27c205dcc090f76) (w 0x91c47c83d7079e 0x1bfc38e8af917b6 0x1f2c06d8b0f080e 0x42405c88cb0ec6))) (q (q (w 0x30243dd8453089e 0x10b42358049144a 0xb3416080bb10de 0x7437681388213) (w 0xd4c1b987c311f6 0x4143ce842d08d6 0x2972123c3d3089a 0x10b4235886102fa)) (q (w 0x2f6c2a983b68793 0xa9a1ffc6750d6e 0x1f1c30c81d90b02 0x1e4c18983ff06ea) (w 0x2c3c1b9810306aa 0x8c33b86a3027a 0xf2412384510092 0x1e7423580c10f76))))) (q (q (q (q (w 0x1d8c082842d0212 0x28944378c091196 0xffe16682c10176 0x2f6c1e683d513e1) (w 0x1bdc1ff862d06ba 0x91c2288023161e 0x232c3b181050792 0x11ac02481090182)) (q (w 0xb0421680bb10de 0x2ee60487bb059a 0xcc2060c21b051d 0xb6c4b0865f0b7a) (w 0x42631182e90c82 0x12cc27284e70e02 0x37444a82cd0176 0x2ec21684cd08a6))) (q (q (w 0x1dc2138bfe848f 0x30b42908a268583 0x18640ec8bc10ac2 0x17142d185a50ee6) (w 0x37438c83d7079e 0xa1421684b308a6 0x139c27284e10176 0x113c15b8247059a)) (q (w 0x3441164247885a 0x4440c78453045b 0x10b41238be50f52 0x91e16684e109b2) (w 0x92e621824b041d 0xb4a1e7c9ff0661 0x13841a184e709ca 0x9460943ff859a)))) (q (q (q (w 0xba432082950436 0x154e2d685c6880f 0x8cc5ac8b8f0fbd 0xb945e88afd0bae) (w 0x2e34083802505da 0xbdc3ee846918ae 0x2ec20388950d1a 0x13ac35f86b509c2)) (q (w 0x188c15f86d50dde 0xd0c16684e509ce 0x1d922c0c2b1048e 0x160406e844d1252) (w 0xb3431b86230562 0xadc12380bb050a 0x16041ff82468b03 0x16945e087728c5b))) (q (q (w 0xf5461685c50b46 0x2b121e6c355079a 0xe8c46d873d0812 0x1ce41b9807102c6) (w 0x764081811b08de 0x310c17d8c3e8d1b 0x17842fb82a7064a 0xc9456946ed8bde)) (q (w 0x1bbe3f6856112f2 0x18640ec868d0dda 0xec47f81150ee6 0xd4c27384e50d32) (w 0x37c06882470686 0x1dbc2c0877b0316 0x10b455e889510fe 0xb3427082b70c5a)))))) (q (q (q (q (q (w 0x21fc1e680bb09b2 0xa14216862d157a 0xadc12382cd0176 0x11342038890822b) (w 0x176c29588fe879b 0x244c228828901be 0x13ac35a83cd122e 0x2ec2168623057e)) (q (w 0x91c1a184e709ca 0xa2608a82cd17ca 0xa241ff822d08a1 0x2f943d4818f0222) (w 0x13642708247022a 0xeba08ac2cd085a 0x113c06b80df0cee 0x101c18c422d88a6))) (q (q (w 0x1c0435886e50352 0x113426283af0dae 0x8b41218623057e 0x11ac024889d07de) (w 0x2e1a0d4c42d0966 0x2d9452980d701be 0x90c0d4891708a2 0x21bc235889d0092)) (q (w 0x10b4311886d0966 0x6a608a80bb059a 0x22aa116c2b10fbd 0x37406b80df0092) (w 0x12cc437845308d6 0x91e08a80bb085a 0x4e4012832b0529 0xbc40828ba715f6)))) (q (q (q (w 0xf4c2268343085a 0x2be41be42898092 0x1bf43858777057f 0x2a4c17389611722) (w 0x28943ff83170512 0xf4c1a180bb059a 0x10b4235804909fa 0x2f6a178c11510de)) (q (w 0x1f741ab89d90f1e 0x1d9408287df16b6 0xdcc1a180bb059a 0x21bc216846b0092) (w 0xb3451f82b1079b 0x13f41e9844d0686 0x27921ffc42d08d6 0x1ddc4b883b7047a))) (q (q (w 0xb341e688c506ea 0x91c1e9844d0686 0xf3608a842d08d6 0x101e36086e50631) (w 0x6a408a82f107fd 0x198a178c2b7048e 0x2a4a1ffc96112f6 0xd0c38083ff05ce)) (q (w 0xffe024837507a6 0xd0c3b782890ffd 0xcac549428987a6 0xf9c1f7850b0cc6) (w 0xf241ffc3ff1792 0xd0c51282890982 0x10b4235804907a6 0xac41e6428990de))))) (w 0x6a41448c530982 0x91c17882b70176 0xd4c2cd022a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(20,7969840204543671058565),(22,118761216065669),(23,98967322140813),(26,896324638145159302),(39,1108012517093875847),(41,6198651001501764984857),(42,1040433780048076967),(43,131404995559591),(57,76171477234210875318468768),(61,534852968419571580972435554436),(69,563017030409134125),(71,32040223829836485148057604),(76,549707644132965457773498335366),(83,4685968447862754295870),(84,468429893160902701),(87,7674638250120938897544),(93,4464589504578656575540),(96,490925348289396781),(112,19949194593124084025966596),(114,954847243642388564),(115,125908376821907),(122,14295441541),(123,125908377051289),(127,959366237707739270),(132,14905541237436584566837),(134,92369245626500),(138,4464589504579193462869),(159,1153045214564450449),(164,8275485590897981956027835883208736),(165,8191210156570895892622),(166,4612176961917619044372),(169,130857387729071),(176,122605681148044),(177,626448742897919365685970010245),(178,52232909922324),(186,486445941139071012),(198,972861642219094161),(209,548888),(210,1040449725516685462),(211,127008962699433),(212,51081580468222661690581077),(217,1315106069726666756),(218,562985691710398512),(219,779215655408902277),(226,125355601207437),(230,2251609936497372893390938420232236),(231,161631296610310),(233,7305698876042572267655),(234,3136185196506557620230),(243,2251609940426824538008949281472556),(244,968388282382753937),(246,4612122914324849532953),(249,218259904036963),(251,4685909891720273322016),(254,137451705696443),(255,37480611406061045989883948),(256,1806001728584532012),(259,436884902143983641),(261,68726725238869),(262,999917878962077849),(263,12483674284),(278,126455179427904),(287,57179973738535),(291,4464589504578656575556),(293,999894786331902102),(295,17614380564842425028692158333682303012),(298,1071953480082833553),(302,292766964148019217),(311,97311141642272),(315,1432205708694642746),(318,14429888659),(321,76473634987712128721838227),(333,76473265985268412507922581),(351,861704799372175213832289443846),(352,564568666633107321234807586961),(355,1567320847227289693),(358,4649124500410815144021),(361,307041169819187842248950194242),(363,9298023808193998979227),(364,9076897086833086128283),(365,68727664451629),(369,68726725025851),(377,12953559214),(378,139101174472878),(379,262473514684107295087332081684),(381,16980091054),(382,136903761657952),(385,495453140528439334),(388,563003285440069692),(389,139100905971886),(392,69827377856572),(416,80273342496835),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,124804368744580),(428,1459221260487196741),(429,1459212463857246212),(430,1459221259950268420),(433,972890232742617221),(440,1026937276964839556),(444,1468229559387799623),(445,1468220762757849094),(446,1468229558850871302),(457,1035945575865442438),(471,119688268305299409180672066),(474,1012661249297580984451612180484),(475,15053020595190753755202),(477,112709740839044),(479,113809252466820),(481,563017030409396309),(482,120406322233476),(483,21104030009139818081447655068085469228),(487,4686022469615054454831),(495,108313439240333),(496,76473782561665816097718420),(509,9076770979996205965462),(511,428032764083392653282969698193474189666689715775749861825049920724998),(515,3910998008641085620268),(521,563003284902903825),(539,1751951388109856789),(546,981902380739747986),(555,8006846303025088307334),(557,118761551593620),(561,1130537661385842836),(573,90713736257556),(575,999917878962077846),(578,123709488226454),(597,1139506374780387476),(601,5704802357),(605,67707742001203571661652110),(637,105011884302439),(647,269902968825080357342314709038),(654,9445746397715736682656),(658,16913375373),(662,4501496501875354517541),(669,1121518367436087446),(672,633901773675247875439187107988),(675,129757741613220),(678,2028411816040262799992341643018246),(681,572016533283668015),(686,486445940870610961),(690,130857387614374),(696,139104060448961),(701,125908578640005),(702,224853215207430),(703,752161617890566214),(712,68726255427661),(714,13429788191944442740780),(719,130307430383788),(720,138554371571884),(730,16040902862),(731,16040706222),(758,130857387319462),(793,1013394038865428625),(794,138555311210682),(796,8301755493232384573575),(805,73753182891143742128226472),(807,140754468831420),(809,382838957635182617),(821,15369691349),(824,1751936540138848260),(825,414379000178581529),(826,1769950938648330244),(827,1787965337157812228),(828,1121526064957112516),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,7748447747163028619411),(834,2435051291319650533380),(836,3252489),(837,3318025),(839,3285261),(840,3318029),(843,3252503),(845,436899746759057433),(846,3350807),(847,3186971),(848,3219739),(851,3318043),(853,3350817),(855,3219749),(856,3252517),(858,3350821),(860,3252519),(861,3285287),(863,3350823),(864,1769972931565568044),(865,17614238568164834107961725334996574212),(866,1783483730447679532),(867,7305671841799350550630),(868,1819512527466643500),(869,1842030525603495980),(873,3350833),(874,14352044320389790793794),(875,14499618272979467206722),(876,14794766178158820032578),(877,114905475432480),(880,3350845),(881,118760410251335),(885,1108012517094375559),(886,76473634911117946016415892),(887,609136323133418053439075909782),(888,3252549),(889,3285317),(890,3318085),(893,3252551),(894,3318087),(896,14942340130748496445506),(897,14647120165776485146642),(898,14610298737421724516418),(899,127008022667411),(900,54429382639636),(901,3318109),(905,544992186539229222),(906,80273342496875),(908,307041169819187842248950251586),(909,92368775725188),(911,454899300049461268),(913,1026900988382969956),(915,954843394345042004),(916,864771401797632064),(917,1134987379439861884),(919,307042076661112988414421516332),(921,80273342496894),(922,963850593599782998),(923,1035908187637710950),(924,684627416702812184),(925,123155436830816),(927,544996034964398118),(932,1139534415078260870),(939,554003234286264358),(943,544992186538844167),(947,1121527164602957921),(948,810728206269186100),(955,572014334193680422),(959,125909182619858),(960,9224493560170953719986),(961,864743361096572992),(962,15053034108739421585474),(963,2150098844208105591415719610859524),(964,69825901404230),(965,9261305965378909757502),(966,563007134804353069),(967,59380607868999),(968,76473561164686140237529182),(970,1116972981131706488),(971,123314344747336099095494722),(972,9445872510600803426485),(973,1153060608130326709),(977,1117012568181407864),(984,468430992672546863),(990,108312164229252),(997,2576128492271751886428165143453717),(1002,127008761233574),(1009,123709958054101),(1014,127008761233577),(1016,9445872513900345065676),(1018,9445872501803837989012),(1019,1035926878865449012),(1021,35738288914449),(1023,21104009714348698306058638328865505342),(1024,972861642286104708),(1025,1026919679208005684),(1027,1116972980930379896),(1029,125352782274665),(1031,1135032458745421929),(1037,68725584339004),(1045,57180980633648),(1052,8275532636549074095612825636020290),(1058,35738288857105),(1063,69825297104943),(1068,14905446626656816316453),(1070,307041170114349260976970809392),(1076,463924093772251215),(1077,1139548161053663293),(1078,69827377741886),(1079,51682885672982),(1080,53332488609824),(1081,69825297276990),(1082,69827176489022),(1083,1013432525396541492),(1084,51682885394454),(1085,130307430121613),(1086,1026937271394050132),(1088,139104663273524),(1089,12953575596),(1090,495453140528439366),(1091,12950091770787864870978),(1092,51682885673030),(1093,1153058410315129045),(1094,119307280056404),(1095,544996034964226096),(1096,1253440),(1097,10201071640),(1098,524312),(1099,1017919075747807296),(1100,1108012517094514854),(1101,1040450275608510614),(1102,69827377872990),(1103,69826371108947),(1104,572017632124526662),(1105,1098997070630109389),(1106,47834460618772),(1107,69827377872958),(1108,122060287959175),(1110,118761551667348),(1111,1040455223679320279),(1112,1139548161054310509),(1113,96113661366432238636785710),(1114,139104663568468),(1115,1067478468630151316),(1116,262470492037476332793191841836),(1117,7305671843998910709895),(1118,9445872501801958506644),(1119,9445872510598051668142),(1120,972861642219094152),(1121,84122639433780),(1122,69825901346878),(1123,1139529467276443796),(1124,12080848948),(1125,1253428),(1126,118761014739080),(1127,1253483),(1128,1108004270019068039),(1129,1026904286045216792),(1130,103914922221588),(1131,945853788350218387),(1132,14295416979),(1133,130857387475110),(1134,130857387475113),(1135,9076770979995400429718),(1136,92369245610068),(1137,1013428677844189334),(1138,69825498669118),(1139,46733808001044),(1140,140754468831411),(1141,572008835561537558),(1142,9335178538109449806012),(1143,7674638263316085088398),(1144,1031448573777313925),(1145,125909249728676),(1146,45633759518740),(1147,999890936833163406),(1150,9298258017367942070468),(1151,262473514794756239832709087236),(1152,454892702778163205),(1153,572010484829143110),(1154,137453853434066),(1155,9335151505515361181892),(1156,855786744276238478),(1157,8707800064223343640709),(1158,4612154448320481894468),(1159,9224471042172615540923),(1160,1012666085185398941849200246788),(1161,69827377856604),(1162,76473634987712128990462130),(1163,69827377725500),(1164,436900847075991577),(1165,1153058410315284693),(1166,140754200477909),(1167,562985691106377760),(1168,68727664549933),(1169,53332622442513),(1170,238708374114467845),(1171,414377898519330836),(1173,83015275585556),(1174,563017029805252677),(1175,103366643679372),(1176,73752924623181822760534108),(1177,67623992074260),(1178,4612100396326712680473),(1179,58035080926042198874169369),(1180,563009333223923732),(1181,4612172464368527114300),(1182,9261364506677514371220),(1183,382835108740366361),(1184,1126004373065261234),(1185,1139536614974136484),(1186,108307600261140),(1187,69825297104947),(1188,4612122915425703338009),(1189,74356280566222827522080855),(1190,30225949706249592599789572),(1191,127006479278144),(1192,1013422079700615318),(1193,103364831641747),(1194,563000534983155732),(1195,92365487071319),(1196,117659019255903),(1197,9224480056518695886995),(1198,1745043),(1199,68727664844892),(1200,14905541226988472623148),(1201,83018967040070),(1202,123709488234656),(1203,118761551200325),(1204,130299510718512),(1205,495453140528291910),(1206,4058752127208035762198),(1207,7674633757517434462344),(1208,69827176489054),(1209,1121523316177813670),(1210,69826371084375),(1211,118761685827731),(1212,16040648878),(1213,314470321470415540720478142508),(1214,1153045214161797265),(1215,572025879535558743),(1216,554003234286264390),(1217,1153045214162165920),(1218,9445746394417134698656),(1219,9445746396066469306528),(1220,68727664844860),(1221,1108012517093662791),(1222,7084310912915037257792),(1223,1035944471051493460),(1224,4612154448318535573557),(1225,8191210148874247389329),(1226,936845490254913671),(1227,1040450275138142343),(1228,572016533284118576),(1229,846767450393575557),(1230,47833453633555),(1231,626471411289946700826201014352),(1232,1071978770998018193),(1233,8301994194459203772564),(1234,7305658333200229924999),(1235,1747442840008957956),(1236,846764700809175173),(1237,4612172464368527310884),(1238,262468981064678267941168398340),(1239,130307430383781),(1240,382843355748802580),(1241,106115355779217),(1242,15053020599039849799746),(1243,123314455468337336381194306),(1244,69826371133531),(1245,1010197459510404199903207759938),(1246,495453140394049613),(1247,9261373529272213880982),(1248,7181500464),(1249,16980336855),(1250,9150454357554480742416),(1251,3173137230899041058820),(1252,53332421550148),(1253,572010485097603104),(1254,123709689569406),(1255,1153060609203863739),(1256,10805051408),(1257,139102651064468),(1258,14430150837),(1259,69825968529475),(1261,981897982156210240),(1262,3837377674879047172133),(1263,119860593524862),(1264,936845490254913669),(1265,130299510718544),(1267,8043699247229109936261),(1268,6494033124651959435400),(1269,6494033124651959386247),(1270,53332018831392),(1271,7181500496),(1273,16912310332),(1274,69827377799228),(1275,8389484636),(1276,572024230267822139),(1277,972895730905170070),(1278,68725651243067),(1279,69827176046639),(1281,69825296998447),(1282,1098981675319459988),(1283,127008492937429),(1284,25390246427772384673071110),(1285,1108007568553975958),(1286,58830852235300),(1287,1026940575633997924),(1288,69827176153135),(1289,468430992672219143),(1290,468430992873758767),(1291,262473817100029646078455365636),(1292,572025878461669447),(1293,3837386691975785865248),(1294,486445941273698372),(1295,168797668150216573936684183442075429158916),(1296,423386199231766547),(1297,8523702366),(1298,69825297129531),(1299,3837377684775725842509),(1300,1108016365720871127),(1301,1032256),(1302,77380587633871624293851168),(1303,1153060609606975597),(1304,572024229395554336),(1305,9076838520244573429910),(1306,572025876515348512),(1307,37782953708079925550268453),(1308,108312969494662),(1309,414377896640176147),(1310,468429893161033796),(1311,172884047579961868288282240379367243440194),(1312,127008023158934),(1313,105011884277854),(1314,1108003718585270438),(1315,9076798002144061317270),(1316,1000293939196121152205449863212),(1317,563017031013433421),(1318,58830852235332),(1319,69826370846779),(1320,981902929958592644),(1321,69825297096763),(1322,981902380337037398),(1323,1801509124409081902),(1324,118761685926023),(1325,21103644601263457654040081686669410348),(1327,1139544861982441644),(1328,131400163344478),(1329,1040450275608494216),(1330,792726454291169289),(1331,122408425186410819356295234),(1332,119688342092277903713206338),(1333,563003286044188704),(1334,74357461301979076122427542),(1335,3984965149814424215629),(1336,972891882479747205),(1337,68726725247067),(1338,1108004270019068111),(1339,8412688191692588777604),(1340,8412688191693260423366),(1341,69827377815614),(1342,8523395679932774531204),(1343,4686036005155565740065),(1344,16040730798),(1345,15302303844),(1346,31435871794158843363450912),(1347,1468220762757849127),(1348,968389931717247108),(1349,468430992672694351),(1350,7674638256168252850309),(1351,454914145603756037),(1352,563017030878896181),(1353,1886474563802689492889026456379398),(1354,69827377815646),(1355,9187451443338951557268),(1356,756688859836784772),(1357,127008090284179),(1358,563005484933062709),(1359,9076798002144061571225),(1360,125355600846953),(1361,950343643813716100),(1362,53332488224785),(1363,118761685311583),(1364,108864805601361),(1365,15053101663283588055116),(1366,126455112474729),(1367,21103644601263457986108502108830941228),(1368,92369245610118),(1369,1121526065091354820),(1370,11275526276),(1371,99517077823622),(1372,9187437909997262250132),(1373,1121523316177813639),(1374,414377900465627161),(1375,69825297277007),(1376,1153045214162182304),(1377,1139534415213011140),(1379,59380540940324),(1380,2515291169097210980392989583048770),(1381,68723436593188),(1382,1098997070630109317),(1383,1121515068766961797),(1384,436884899660742676),(1386,118761551200389),(1387,14497259653),(1388,1013431976446263441),(1389,1013431976445870225),(1390,130857387704535),(1391,1031443076219551892),(1392,8523368657784919343254),(1393,8449559153044570308740),(1394,68726724984891),(1395,1040450275608395912),(1396,1139548160517644476),(1397,1787984030600568836),(1398,127008962683044),(1399,129757741752484),(1400,1099002018432434309),(1401,8302034716959037333646),(1402,1153058410180960472),(1403,9335174021313602404500),(1405,247613700556306142509884555268),(1406,2576128491667288936085707345477676),(1407,140752589668568),(1408,1153045214162190543),(1409,1153058410180837587),(1410,1099008066820260053),(1411,1139529467276443853),(1412,139102651064525),(1413,53332622385169),(1414,139105066983577),(1416,118761685901447),(1417,15101255815),(1418,1013431976446238880),(1419,125908578640020),(1420,1098997070629601427),(1421,124808865546388),(1422,1031443076219043987),(1423,1099005318040944804),(1424,1013428677374501024),(1425,9445872495206566863053),(1426,140752589619408),(1427,923341288442642577),(1428,123709958062288),(1429,53332622811168),(1430,15089819494550180372486),(1431,1031443076219535558),(1432,69218234859624297375694901),(1433,8228220748206714683528),(1434,1108005919353659542),(1435,454892702778204165),(1436,9076798003793396162710),(1437,20771662150581448055390039675198980142),(1438,69825498636355),(1439,968378385436033174),(1440,972891881876037785),(1441,1139529467276443844),(1442,810740302977540228),(1443,1777731),(1444,220455168696326),(1445,4612122903329531928601),(1446,981901280825409620),(1447,959359089606967428),(1448,16040706225),(1449,47834460635158),(1450,572025878327337013),(1451,1157564200911634496),(1452,10847153946333888954374),(1453,127008962560169),(1454,83019436843090),(1455,981897982155882520),(1456,123709689569415),(1457,16912449560),(1459,12876304794493026664514),(1460,1468229559052197894),(1461,105007723020320),(1462,572017632124526614),(1463,2515281262251981731508037960171586),(1464,1139536614974202029),(1465,125908511531156),(1466,125908377297060),(1467,122604070322279),(1468,572025879065796695),(1469,563003285574426644),(1470,1319609671501783044),(1471,125908377288852),(1472,7896165820435117408342),(1473,1067471872701530248),(1474,9003042556543770403012),(1475,262463237744553761983627837444),(1476,563003285440184340),(1477,2435177404754204606468),(1479,127008962363561),(1480,3910970977696532979718),(1481,118760544960593),(1482,1130537661184376980),(1483,572017631654699070),(1484,118761550553109),(1485,572010485164728352),(1486,436899197473169440),(1487,572017632325853246),(1488,4685909894469454929945),(1489,1008926177124515936),(1490,262470492037476332790507159556),(1491,30225949706249592599814150),(1492,495453140528029734),(1493,122060287959187),(1494,130303739035796),(1495,262472305979671137239970709570),(1496,247607957346947703477347958790),(1497,572024230133956687),(1498,32644834507263269157642261),(1499,1153045214162190481),(1500,1040455773166313607),(1501,119687567288493311217205314),(1502,117111142949012),(1503,9076870067985174806697),(1504,130857387729065),(1505,98531217857769513719308294),(1506,1130537662728151236),(1507,1841981044291584004),(1508,262474119257666047147430658054),(1509,382835107062530056),(1510,572024229798355023),(1511,2535571103424878000936832075251758),(1513,310765968152494085),(1514,76473302878739515617616004),(1515,125908377288725),(1516,495453140125351953),(1517,30830486412040401280090116),(1518,589329282504707858800415850583),(1519,981897982156111924),(1520,1035947774888738918),(1521,896301547998199940),(1522,6198790622437203173461),(1523,1139529467410686085),(1524,123314344747336649186754592),(1525,382838957232390169),(1526,11342430272),(1527,109407246106646),(1528,382843355748802585),(1529,69826370871355),(1530,1126034609769251003),(1531,572008835561693263),(1532,109411541114962),(1533,119860593524904),(1534,1013431976244543633),(1536,68726725271643),(1537,123315045764145496331927584),(1538,15089828501747556081668),(1539,68726724976693),(1540,815218059987574869),(1541,2150158270771006118243477641109550),(1542,10847153946333888954391),(1543,108307734503444),(1544,495453138984509485),(1546,563009333223759925),(1547,11275542580),(1548,1139548160517439667),(1549,1139548161054703809),(1550,13429788191944442781740),(1551,67623992074276),(1552,936857587298934929),(1553,1013431976244936864),(1554,14905446628856040955950),(1555,8264952076524132671509),(1556,563000534983155748),(1557,3689691126249694732292),(1559,626473226745166365472509296785),(1560,17614096554156082120668584884350394414),(1561,15033639008),(1562,4612181471567244927024),(1563,563007134804508708),(1564,83018967064646),(1565,6494042131851214160008),(1566,144128933447737351),(1568,1139506373974982801),(1569,1564844),(1570,10847153946334090280966),(1572,1581182),(1573,53332622712849),(1574,232759024658543926704322306069),(1575,76472122016891824105463944),(1576,1153060608666869925),(1577,123156644495424),(1578,15033172032),(1580,2028451434957370807081445693210630),(1581,378847434163305635111655350295),(1582,454899300049502253),(1583,382835106928304134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536143,get4 s2536143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa260e786b90e09 0xffa178c6e308d5 0x13041e98343144a 0x313443743c98092) (w 0x10b42288abd022a 0x114a0d4c0bb0352 0x1c2c15f43cd83aa 0xb9c4b08a3f0dfa)) (q (w 0xf341e987ff1526 0x14c05d82cd18b6 0x11ac0248be50f42 0x13f408a886f085a) (w 0x6a45f288910352 0x7560ea8450857f 0x12402980bb057e 0x6a4437842d08d6))) (q (q (w 0x8640d942bf822a 0xf2444843cd8522 0x2f9402982cd048e 0x1ea408a886f08d6) (w 0x6a405d842d057e 0x12402980bb03aa 0x6a4437842d08d6 0x155c4264053822a)) (q (w 0x15dc2ba81cb03b2 0x14c60487c88177 0xed438e82c6822b 0x6a63fe8135003a) (w 0xa9c2aa86191099 0xc4c0d4810308d2 0x9c42ba885f0cbe 0x3742298abd0176)))) (q (q (q (w 0x1f8454888cf0eea 0x15dc21685db0562 0x15cc2bc81150f5e 0x138442f40bb80a6) (w 0x217a05dc0530176 0x15d42bc80bb0cba 0x46c403405380a6 0x25e42b040bb8242)) (q (w 0x151c2928038822b 0x2f6201cc369037a 0x41c33e41a984c6 0x21bc3e5846a83ab) (w 0x5f45354247885a 0xb1e0dc8942857f 0x14c15c82ab0f99 0xed627a87a2859b))) (q (q (w 0x27aa1e4c3550e31 0x16944c043ff80c6 0x14ae2cc820e89d7 0x154a2c0c6771775) (w 0x504062462d93fe 0x1a6610985c68d1b 0x11c21ffc26b07fd 0x5440b846e386ea)) (q (w 0x1c361ab845282a3 0x1ee238cc58b179d 0x51c3d14793860e 0x1ff61bb855a8f97) (w 0x14e23ffc7950751 0xc5c1e7428b8516 0x21861748988879f 0x21fe17489331521))))) (q (q (q (q (w 0x9642a9489181ba 0x233e1b9846a9157 0xe941d483f30725 0x1b8e27386e291f3) (w 0x23ee0de83690a8d 0x10843d149298176 0x25164a285489303 0x15524ecc0251361)) (q (w 0xc5c5c849e588d2 0x17742f4854893d7 0x28062648b5493e3 0x156251fc05b0271) (w 0x4843954a5d8082 0x131445c4a938236 0xac43f24ac5899a 0x14be297845295a7))) (q (q (w 0x1de2552c17b1549 0x141a57cc053056e 0x188c4304b0f9786 0x2d562c18a9090c3) (w 0x2ec430884711f6 0x2d9602982cd0c46 0x2e362ee85e91289 0x2e3c5e1c325054d)) (q (w 0x1ff433b4bcf83b2 0x1b8c15383af0396 0x2f3c42885a509f6 0x27641388275171a) (w 0x201414a82910356 0xb3449a80dd05d2 0x14c423842d10ca 0x25140de880689f7)))) (q (q (q (w 0x2f3c1c485e50502 0x1b8e30c8b5b0a4e 0xa442eb89e512e1 0x13ec37188510b4a) (w 0x10b431180dd05d2 0x14c42382cd10ca 0x14c4328b6510c2 0x1f9457c8863059a)) (q (w 0x13ee15c82b100a6 0x2e92371c14702b1 0x159a3fec37706ea 0x9422948618bee) (w 0x1fea4a2c29315f6 0x1a7c356417f82fe 0xb9c0d9469f8282 0x11424f2c2910526))) (q (q (w 0x83a1e4c4530792 0x2e745f44b6584ce 0x2e36173832b0d96 0x1a1c350868d0ce9) (w 0x10b41e4468d80c2 0xb3406e84fb0c6e 0x13942738af9100a 0x114c16984508d43)) (q (w 0x201431b842d174b 0x139c1668af901ba 0x14c27d886509ca 0xa442a6893e97a3) (w 0x18645e7454d81ba 0x2f6606e8132979f 0xd5c3614be582fa 0x1b0e216845308a2)))))) (q (q (q (q (q (w 0x21925ffc1070265 0x14c5e88c0989c2 0x16ac3858a4897a3 0x2aaa169c2d309a6) (w 0x114c2288357180a 0xf241d580dd085a 0x13ec31b80dd10de 0x19821e4c42d059a)) (q (w 0xd5c33e871f12c2 0x41406e842d08a6 0x213a524c629020e 0xf22555c6c912c2) (w 0xf26166886f1492 0x374216854d08a5 0x199c3f283c9059a 0x2f4427d883b10ca))) (q (q (w 0x2be40838105100a 0x25c4428454d80a6 0x153413885d3179e 0xf24423886f0206) (w 0x20ec43286670fca 0x201457c8bd109f6 0x374361454d80a6 0x304e205850a9493)) (q (w 0x2926099817d1492 0x374029880502fa 0x2be42a68bd1059a 0x2e9a616c05315a6) (w 0x201409c8107020a 0x5f4229845107a6 0x21bc61fc42d01ba 0x2f442a68c2d15a6)))) (q (q (q (w 0x153602982cd15f2 0x1a825e8c2630ab9 0x201443283c900a6 0x29221e4c05315f2) (w 0x1a8606e817d09c2 0x14c1e482cd100a 0xf26029886515f2 0x2d6c42885a50b95)) (q (w 0x1d64204839904c6 0x62c57f813f0a36 0x24a41534a4990ca 0xbec2f38c4303a2) (w 0x193c4748649061e 0x13d427787a30b2e 0x211c301854d1492 0x14c41d84fb0792))) (q (q (w 0x26c462c829489f7 0xd845e286488a9b 0x2f92494c6030b2e 0x14c1e484fb187e) (w 0x7fa166c2cd15f2 0xb3456943c98432 0x128c57a44fb80a6 0x41c1bb896c9493)) (q (w 0x2f9612f8b9095f3 0x276a616c2df0529 0x1e7a61fc7f10c5e 0x313615c8c47856a) (w 0x83a62bc2b90f5d 0x14c42294c599282 0x318615c879e98b7 0x12ea631c99b0a91))))) (q (q (q (q (w 0x3bc6314c6584a6 0x1522631c60306d2 0x2f56301854317aa 0x319e1b481c10a91) (w 0x11445878b2d0dfd 0x15bc4194b2d885a 0xda40de8b1e98d3 0x31b6124815298d7)) (q (w 0x1eca637c1150ac5 0x31ce6268c718562 0x316263ac0930159 0x316630c82a703ba) (w 0x17b41078c650ac5 0x25c2632c27f053e 0x9d457d4c778b9e 0xd144444afb8966))) (q (q (w 0x41400b894c9113 0x21bc5ea83d3020e 0x149c452835308a2 0x1e743d587ad01ba) (w 0x253263cc42d0f42 0x4145e9c8a517a6 0xac463c4c7b820e 0xaa4029856f0ada)) (q (w 0x31fe2b587ac98fb 0xc7c19f8c6d117d 0x1eb43d48603032a 0x31f427082b10f56) (w 0x1edc029856f0ada 0xc1c158889518e6 0x15b42708c7898db 0x14c55087a90a52)))) (q (q (q (w 0x199c63988950562 0x15b44204c6d98da 0x31241548c6c98e7 0x1f942b780529893) (w 0xd844834c6d989a 0x31b66248c6c920f 0xa9a63cc42d089d 0x94439482811872)) (q (w 0x2e3c30c83730712 0x31ac4a78b5b1782 0x14c3cf856d0fbe 0x31b43ee86030fca) (w 0x316261ccc4d1892 0x7f41074c499886 0x192c10f854483fb 0x128c30a861e843f))) (q (q (w 0x57c0148b448c2b 0x187e20e80ac8053 0x1d825a2cc431465 0x1edc3508c4d8576) (w 0x30e43d587a10f5e 0x31b62778bfa98b3 0x62c57f89831582 0x106c5804c7d8946)) (q (w 0x316463e87a89603 0x31f606e8c4c98b3 0x83c2db808318e9 0x319263ac1871502) (w 0x402632cc430bee 0x574064814713ce 0x61c2ce82250462 0x2e746028be88b3b))))))) (q (q (q (q (q (q (w 0x10b4386817d0266 0x1e843d786a08e1b 0x1edc61c87a90f56 0x1a8662c8665189a) (w 0x22e25f4c5970c91 0x316610783e50466 0x7f2295c6310a55 0x7f632885991886)) (q (w 0x18c42cc8c5917f5 0xb84326864f0c5e 0x15343d782df05ce 0x131c08381051252) (w 0x5f448c8133173a 0x30e42708529085a 0x31662fe8c4d0966 0x1ea2640c10510dd))) (q (q (w 0x1a842fe8c590c2a 0x2e3230acc7d0f6e 0xb8425984e1062e 0xb9c1484b8d9872) (w 0x1532557caaf128e 0x41c0828aaf171a 0x24645ce8133098e 0x138461c842d02fa)) (q (w 0x1ebc62689198966 0xf443974aaf8a52 0x199455787a8971b 0x1a843db861518fa) (w 0xb7c45e46158f3a 0x2abe1ed87f08d43 0x277c10785b302a5 0x18bc31885970b32)))) (q (q (q (w 0x193a5cec64d0c9e 0x14ae17d864d0a56 0x2f0a557caaf0c91 0x31444a14bc383ba) (w 0x196c2e54c518b32 0x31f612c8c2498b3 0x320e323830f0c95 0xf8a0f3c5a703cd)) (q (w 0x165c1b08423010a 0x14ac6328b4487c7 0x1864293860318a2 0x310c5198a5e968b) (w 0x50c0804a338c32 0x1d44a183de98a3 0xa60af813b0052 0x2f0a1efc6150f65))) (q (q (w 0x12f422249438c32 0x9fc48782dd019a 0x39607980e484ff 0x28a216ec491115d) (w 0x12245f344bd8c2e 0x243e2ff8af4915f 0x23b23ccc60b0f31 0x182c63348ed8bfa)) (q (w 0x2bd63018be89453 0x26624d6c3471359 0xd0c4a649998ada 0x29b630b8a6c929b) (w 0x2f6a070c1a301c1 0xd145d34bc3868a 0xe60388038974f 0x23fa295c6030a55))))) (q (q (q (q (w 0xd145e448ff8686 0x1c662b987189793 0x1ff2287c5730a1d 0x15d40f347fd868a) (w 0x2f6e03b8c4e83cf 0xb025f3c3e917ed 0x180c0fe42c1833a 0x21764e0885c83fb)) (q (w 0x93a376c5e90dd9 0x1e643cd424f941a 0x1e6e0218ba68f33 0x7f21ffc18707fd) (w 0x61c0b141fd85f6 0x1856157861482c7 0x17f62fe86651491 0x172a4e0cc170ec1))) (q (q (w 0xae430a4a49971a 0x30e438689188c2b 0xb1c107470d89c2 0x24660fe85ef0c62) (w 0x2e3627284e71749 0x21925d2c3830745 0x185442b88050e1a 0x1c3630a87791076)) (q (w 0x1bbe0ec86190ddd 0x7bc0ae807118a1 0x3124112822b0462 0x17bc2fb86ed0ca2) (w 0x8c60c581d90dde 0x168c15383130cc5 0x1fb4376c8db0bee 0x21bc235810306e6)))) (q (q (q (w 0x2e9e0ec8619085a 0x1bbc17d85f71285 0x2e9a118c18b0462 0x215c402842d171a) (w 0x18dc1ef870d09fa 0x2e9e30a87cd10ca 0x2fa62f385f3054d 0x1f2a1dac4ef0769)) (q (w 0xed40b9816f012e 0xc945f486510b2e 0xb7c0c5891903a2 0x320408181070a9a) (w 0x211c402842d10de 0x30e442b82cd0ad2 0x18dc4328b8d0c2a 0x215c27e8805085a))) (q (q (w 0x1c345d388510c2a 0x18543e6877907be 0x25e44b189428e1b 0x7643f6856106e6) (w 0xb342b48851085a 0xb3630a88571872 0x211a3e5cbef0fd9 0x17842f28603059a)) (q (w 0x18541ef870d0bba 0xb3415b83de859b 0x236c1fc85b6859b 0x76c02c81d3074e) (w 0x2f1432843df8712 0x18543d943f986a6 0x16ac2d28bc28c2b 0x258e15586148e1b)))))) (q (q (q (q (q (w 0x18c413f42cd859a 0x2dc41858c43041e 0x9e430385271286 0x2e9e10e85c6971b) (w 0x92e62189930495 0x264e210841b0019 0xe9242cc67d10b1 0x24c30f4bc586d2)) (q (w 0x2fbe15c86148c3f 0x3743bc82b70c29 0x258c5f782cd0f9a 0x185663f87aa859b) (w 0x91a1fcc3f91149 0x158a123c4e11446 0xa9408d8121069a 0x149c5148619171a))) (q (q (w 0xb14550856d0f5a 0xc9c30e844708ca 0x258e16680531872 0x317c5c6c32b1265) (w 0xfbc285865d0cc6 0x11b4481804907ce 0x2f225f7c42d09c2 0x12459684c70982)) (q (w 0x240c5f7842d08da 0x1384511842d09c2 0x2fbe4678562965b 0x14ac28c81dd09b2) (w 0x2fde30c8527085a 0x1ef445280d10051 0x6646318bd506a6 0x2cb43d484a50a4e)))) (q (q (q (w 0x4a40d1879d0f6e 0x1eb461c8963055a 0xb340298aa10ada 0x12940cc8bf71906) (w 0x1e743db8b2d0f52 0x4a40d18c39055a 0x1eb4293860312c6 0xb340298aa10ada)) (q (w 0xab620d8b208053 0x158a4b1c3890699 0x11b41b981030dda 0x1bb627086191206) (w 0x41c08282df0a99 0x10b406e82f707f2 0xfe625986030a52 0x4ca590c1210e65))) (q (q (w 0xf9c3614b2d82f2 0x240c511850b0f36 0x142408284c70272 0x10b40be88a50266) (w 0x83a361c4e11112 0x181e303830b139e 0x1b0e02986c31015 0x374444c2ab1005)) (q (w 0xa461c86c3139f 0x1b0e166805311a6 0x14a5fbc56f18e5 0x193260bc2cd1016) (w 0x251a624c5ef0bc2 0xcac1698c4f89ca 0x2f4c4a282d385ce 0xbdc08381050a9a))))) (q (q (q (q (w 0x11441e983431086 0x134a628c42d08a6 0xa9c38e8313189e 0x313e1388103180a) (w 0x2d4c02184e71785 0x9d4627813508da 0x31442988357127e 0x1b0c2a78637182e)) (q (w 0xa45fb81d90c32 0x114c22883d30686 0x10b461c805311a6 0x14c0148889059a) (w 0x273c46946c3859a 0xb3402980290d86 0x2e3a361c029056e 0xa4c3e849cf84a2))) (q (q (w 0x2c7c0d58bcf04e2 0x2d4c1a981030dda 0x764301842d114a 0x1b0c0148b5b06e6) (w 0xbdc0be8c7a982f 0xf4c1a1884d0ee6 0x15b4452842d08a2 0x1b0c2948053182e)) (q (w 0xa9a60bc2cd1872 0x7641388c4f9886 0x166408189450c32 0xbdc0838105106a) (w 0x20dc3b7856d07f2 0x22941a18c170f86 0x14a40148053085a 0x16021fcc2cd0d86)))) (q (q (q (w 0x36c4f687c90f76 0x1df40be810701ba 0xdcc5a9846b0172 0x10b45ad81d90dda) (w 0x2e661c86c30052 0x2e43e380dd0ee5 0x14c1fc8c270ada 0xadc01440b9859a)) (q (w 0x16062b687c687f3 0x9ba05cc3f90171 0xb845d8426f8626 0x111c11841f583ea) (w 0x2d4c08180b90c06 0xdcc1fc846b09b2 0x10b4361802916b6 0x153416988548463))) (q (q (w 0x41c082894517a6 0x1b0c294863705ee 0x11441e984b309fa 0x213461c88a5085a) (w 0xb4e16680530ada 0xb4c17bc2b70ee5 0x160405c80290ada 0x2e616680530462)) (q (w 0x2e406e856d05ed 0xb3402982310b02 0xaac01440b98052 0x2e63d280298172) (w 0x4ca118c2750525 0xb9c55542cd820a 0x10f446b42d385c2 0xa9c0f0871b01d6)))))))) (q (q (q (q (q (q (q (w 0x158a17bcab50c32 0xa7c3b3820312f2 0x2ad417b85f718ca 0x81c3a08313030e) (w 0x13f430c801700be 0x1ebc3d082d30cfa 0x1eda1fcc9590f6e 0x24042328959128e)) (q (w 0x9641948c250cfa 0xb343d787a107f2 0xfe60be846517fe 0x1c7c14a81b10f0d) (w 0xfe419983170d87 0x1ebc3d0817d17fe 0x12bc23543f98f6e 0x235e37e870116d2))) (q (q (w 0x235c257810708d9 0xfe409c44af8e02 0xfe63d9817d0f56 0x1e72555c40b095d) (w 0x222a1fcc0b907f2 0x1ecc3d287a90cca 0x186401483f91117 0x2da631787f087f3)) (q (w 0x2ae21fcc3f90ec1 0x19e45ea822b0066 0x116a55cc36511e6 0x126c5ea8bd38066) (w 0x2ffe293836511e6 0x1e9260bc41f0a2d 0x149c01487b31572 0x10f446343f987f2)))) (q (q (q (w 0x1944d24c2781d6 0x7841c481211873 0xfe61fc8c4698a3 0x23cc5ea80331335) (w 0x23c24cdc52706ca 0x22fa62fc36f17a6 0x1eca631c33f04d2 0xc9c16243f987f2)) (q (w 0x10cc34089b498cf 0x102c5e18903068e 0x31ce2708a230a16 0xb1263dc4331205) (w 0x142a63fc3f90c3a 0x9dc32e4c8183ee 0xa4c52985d3128e 0x235c00d86e9052a))) (q (q (w 0x142c01f840b18e6 0x4e409985091656 0x1e744ac87b7059a 0x31fc19387a10f5e) (w 0x2c213bc54f08ca 0x10cc4da42cd9366 0x30e2587c507161e 0x135261cc1e10712)) (q (w 0x1754219853507a6 0x18dc2e2870d1206 0x1c3463d4c838052 0x160c2c3879109aa) (w 0x1c5c58785051906 0x19d433886810df2 0x1c5e00b80290c6e 0x2db2587c271054d))))) (q (q (q (q (w 0x1c3627084710e1a 0x1c6a63dc4d902dd 0x30e43d58aa10e2e 0x1e840bb854f1336) (w 0x1e9446c86050f5e 0x40c08281070052 0x5ec3a0846512b2 0x1c5e0be879f060e)) (q (w 0x16b4164801b10b1 0x10d443982930522 0x11c443c8b6d0086 0x1edc38b813508da) (w 0x1e843d7879d12b2 0x9de13b83f908ca 0x10cc43983ef0399 0x2cac236847116da))) (q (q (w 0x2c3a0e6c4e1144a 0xbd4148888303ba 0xbd630c82df060a 0xc162c185bb0f21) (w 0x2ff213bc2770ec1 0x31f419b43f98316 0x25f238bc9610666 0x242c5a648598936)) (q (w 0x50c2ce80930202 0x5740af80ad028e 0x1d222cec30f0106 0x3ec0af490b81f6) (w 0x24c0b9497d8102 0x2ca63ec4f51873 0x320e049817307ea 0x193445f81dd17d1)))) (q (q (q (w 0x9dc3d4433f867e 0xbd617a833e84ef 0x2bc219fc103063e 0x199c302864d0be2) (w 0x2f0e0218bc295e3 0x9d443c846f07da 0x321616f82910bb2 0xbd455a801715e2)) (q (w 0x199c19f854f063e 0x1e7419f81350c0a 0x9dc0ca86670c0a 0x2e63b08c7f0172) (w 0x219213bc2b91811 0x2fa418982b90cc2 0xbd631081d90206 0xbd415c8ad10fc9))) (q (q (w 0xa445a864d04ee 0x80452b42778cde 0x2e415c82768403 0x24ac5b582a684ef) (w 0x7ba17ac29104e2 0x186417a433f96a2 0xae43f2817d03b2 0x9de05c827705be)) (q (w 0x20ea17ac18712dd 0x9de05c82770572 0x2e413b82b90f99 0x295e12c86c284ef) (w 0x17c43178b070f45 0x1fb44a1897895a3 0x193462485f30ac2 0xf7a578c1d90c32)))))) (q (q (q (q (q (w 0x22dc07d88070f2a 0x23641568ad10ca2 0x2b4624d82b90316 0xa043f68acd12c5) (w 0x2b425b5c5f70bf2 0x242c05d4ad1979e 0x2dac568490b8242 0xe044c04ad18936)) (q (w 0x2b341d283a90876 0x2b4405d836700e2 0x22d415c881d0936 0x250c17d40bb8052) (w 0x3026540856095a3 0x126c5b5890b15a1 0xae440e80bb0572 0x2fa205dc029116a))) (q (q (w 0x1944043890b9886 0x21e07d88b702be 0x57c32880311729 0xc60c580fb116e) (w 0x9da568c0fb02c5 0x2e415880b90176 0x28c418b8c308177 0x174421988730522)) (q (w 0x1bb45128b2b0bb2 0x95c532427789c2 0x1bb2532c3390272 0x1ee43ed87e911ea) (w 0xcac32f883e96d7 0x2fa4081813302fa 0x1fb42d1897904a2 0x193462486210ac2)))) (q (q (q (w 0x2bc25cac1d90c32 0x176462487ed17f2 0x1cea5cacb950522 0x99c4a181ef00d6) (w 0x5f40bc874f05f6 0xa5413881ab14ca 0x7645ca82df0522 0x5f44958af0972b)) (q (w 0x30c612f896097f3 0x102c19c8333095e 0x13845d0850b1656 0xb7c3e8817d0a9e) (w 0x1f243dd87c317f2 0x31242b044af972a 0x1bb42e8865d0b46 0x1f6c30c87e909c2))) (q (q (w 0x2e5416f8b6a972b 0x9da257c1d9095e 0x138451186ed068e 0x11ee23d8a6484ef) (w 0x299629381bd11e1 0x2ec257861d0cdd 0x17b44a544af8172 0x197418985a311b6)) (q (w 0x138437685d110e6 0x9dc41046ed8c32 0x220440987d702fa 0x76401484af0c0a) (w 0x167462742778172 0xa4c3a5842704e2 0x1c5c33e801b00be 0x1fac40c88210316))))) (q (q (q (q (w 0x1bba257c05b0c32 0x57432881690bde 0x724114822b02d3 0xc419b825703de) (w 0x18641538bcf0626 0xcfa0e4c18b03b2 0xa4c3f681ab07fa 0x76413885f70bda)) (q (w 0x7640e484ae867f 0xb7c173805b067e 0x40c082810708f6 0x76401481330272) (w 0x14dc1ea8afc8393 0xa1c4a38a110a72 0x26da257c5d30bae 0x16b44558b9712ea))) (q (q (w 0x240460286770d8a 0x41438f82e1095e 0x295c1984881820e 0x572198c1071102) (w 0xffc46d815f17c6 0x310c63a8083036e 0x21f4198813500b6 0x2f3c1898323102a)) (q (w 0x20643f582a71286 0xc8e410861903b2 0x1fb4027806b0699 0xc8c2fb8281067e) (w 0x1cca035c6190e96 0x21c62188d907fe 0xe241a840878eba 0x13642d186ef11b6)))) (q (q (q (w 0x7642e989470cbe 0x1d1c2b783308647 0x30223a3c7510eaa 0x8a432880b50bde) (w 0x76430c81ef0456 0x1d1c621807704d6 0x2f3c04383131286 0x1864014806b054e)) (q (w 0x88c0b4474783b2 0xc8c1494169844a 0xc40b481ef0356 0x764043831311b2) (w 0x1d1c09a805b1886 0x76403582a7179e 0xd32035c0290c32 0xcfc3f6804f00e2))) (q (q (w 0x5a630c85f70502 0x5a44a182fb00d5 0x7bc0a28b6480d7 0x58c040803302ba) (w 0x58e3a58727036e 0x6de1a8834d0fd9 0x4840db8a650061 0x4840ec81630236)) (q (w 0x6dc00b8c850236 0x48408d813500b6 0x153c014806b0206 0x58e4e78bc080d7) (w 0x7240bb817900d5 0xf740a7846080d7 0x1fb4129895102d6 0x17dc2fc85ed11d2))))))) (q (q (q (q (q (q (w 0xc3c17d8c431286 0x72657881d90316 0x1da402d8ad10e85 0x48408d813502f2) (w 0x1d0a111c1031256 0xc4422876907fe 0xa9c5e783131886 0xc8e46c81d90c32)) (q (w 0x144443b83dd1685 0x17dc2fc86510dde 0xc8e0c583230be6 0x14440b5814f118d) (w 0x17e42f686ef04a6 0xbec6218a330bee 0x62c1918647061e 0x1efc11181c903b2))) (q (q (w 0x1e2a035c02900d6 0x9cc257414f822a 0x53a0e4c2950526 0xc44c6414f8bde) (w 0x194411281ef11b2 0x88e01487d703b2 0x284409a81070f0d 0xa440f785d300b6)) (q (w 0x53c11182df0442 0x8440e481ab0362 0x1f741898c430ade 0x18645e782a71286) (w 0x5a43f087d303b2 0x11bc3c18bc2829f 0xa442ec827510f2 0x5c532803105be)))) (q (q (q (w 0x48408d81350e52 0x153c3f4814f0206 0x1ac3dc80290fae 0x1ae13b80b90176) (w 0x40c59682c10e95 0xff45a889791286 0x180c2b087ed0fae 0x1ac2f085e50c0a)) (q (w 0x76430c802904ee 0x3094361406b8172 0x53e19586c28177 0x4140ea4169862e) (w 0xa44480832b0266 0xccc61883388393 0x2e4158806a83ab 0x88600e853880d7))) (q (q (w 0x19f409c85d7050e 0x25840b486c30392 0x7c46124223862e 0x19f413bc71703aa) (w 0x48403483de850f 0x3ec61381b68583 0x1dac24d82c10e92 0xc3e05c806b0052)) (q (w 0xa42191c1d90dd9 0xc8c3be433f84e6 0x1ac05c830f0ede 0x2e6075876880d7) (w 0x297c0a28b270b3d 0xc3e1358267041e 0x201a1efc0eb12a5 0x107c5a644af81d6))))) (q (q (q (q (w 0xa541098338883f 0x184448d451185ce 0x167e24d87f48a73 0x167c2f0c49b162d) (w 0x11822cfc06b01a2 0x17bc2f887ed072e 0x301421587ca8bdb 0xd7c1db84611636)) (q (w 0x1fd42f687f10796 0x52c5a245ed8c0a 0x58c39d825315e2 0x17b45328bc1171e) (w 0x139c2cf87f3106e 0x34423284d909ca 0x52e302806b01b2 0x17cc3108a6117b9))) (q (q (w 0x98c19c41638bde 0x188452181628b3f 0xdcc2d188a082c7 0x2fba323cb5b1782) (w 0xf742308b1b0856 0x191c30286490fe2 0x34430c81d902c6 0xd2a0a5c14b00d6)) (q (w 0xdbc1b580110026 0x52e0a582c486d7 0x98c5ad86a10671 0x146c3a5839902f2) (w 0x4fe0c5813f15fe 0x1d2c1b7c1790b3d 0x2bd445e82df17b6 0x13d42778163169a)))) (q (q (q (w 0xa40c5813f09b2 0x204c3eb87a503b2 0x1ac06880290296 0x52e5558276827f) (w 0x52a09fc323027d 0x13840be8b2b1446 0x5f42708ba10a16 0x58e0be83328297)) (q (w 0x1d2209fc13f0589 0xa1a1ccc49b0582 0x34c06c81070256 0xd141a3846a850f) (w 0x167e0688398868b 0x191e035813f0cde 0xb12350c0d10e91 0x25bc25546478c8e))) (q (q (w 0x1d2c2cec4270b3a 0x4c413b867d00ba 0x34c06c80d100b6 0x1bbe0c588190fd6) (w 0x5e43a580770b39 0x62c06886ef026e 0xa440c87eb050e 0x191c3eb87a500d6)) (q (w 0x4fe09f80290cde 0x11c45b683ef1785 0x138406980d9025a 0x126c5ff87f4825b) (w 0x1ac06882b10f52 0xe5c2af4287827e 0x1184463865d0b46 0x31ca1f7c5f10c42)))))) (q (q (q (q (q (w 0x34c06c81070256 0x31241f7864c8b3b 0x18140688619060e 0x1ac09f828709c2) (w 0xfbe15887a4850f 0xa1e09f8029050e 0xa1c33382b10f51 0x115c3a04287827e)) (q (w 0x10ac0bd8461118e 0x1c3423681370076 0x364068859d025a 0xac430284e101a6) (w 0x1c9a096c3070a9e 0x56c0af80810286 0xa1c09683ee88af 0x4b609f806b0052))) (q (q (w 0x1e74014859f0f7d 0x1e7209fc12d00d6 0x4fc3e182878646 0x10ec482412d825a) (w 0xae4096413f8c5e 0x1874014888a8b3b 0x167e2ce812d0c22 0xa7c1518ad505ed)) (q (w 0x1ac068849f0dda 0x1e942cf859d025a 0x1e72096c59d0052 0xe643db42f78572) (w 0x20fc096806b01a2 0x4b40148821025a 0x136c5ce85ec8733 0xce428582df09be)))) (q (q (q (w 0x217c3028263082e 0x5f427e866f101a 0x4fc4ef459d8fd2 0x25bc238841d09b2) (w 0x4dc02d86850086 0x167e3ae8187101a 0x167c0818c65054d 0x31045ed8203064a)) (q (w 0x7642ce875d030e 0x1fa40be84fd08ca 0x36406887b70c32 0xe64096806b01a6) (w 0x158c0f087328733 0x1184463839706ce 0x22dc57485ef0be2 0x6241ef82b11336))) (q (q (w 0xe6430c83070c0a 0xe66035812d01a2 0x11b423784df1785 0x167e1af84608b3b) (w 0x4b41cc80291041 0xe6415c87b68733 0x4b43e84399825a 0x10cc236412d8732)) (q (w 0xab2323c4e50bdb 0xd7c00886ed8316 0x1d2422e845b0876 0x181403580d10936) (w 0xa4096876b0ede 0x38e34980e28ddf 0x1df437783230ec1 0x61c620412d825a))))) (q (q (q (q (w 0x1bbe079812c8d27 0x2692386c2630e81 0x63c31c47178976 0x44415b80f50e36) (w 0x1bbc463843d025a 0x30cc0968029111a 0x234056418f825a 0xf641fb8010815b)) (q (w 0xa415b87a487b3 0x6020c7c12d031e 0x3cc45e41818d56 0x181421d84588c73) (w 0x7e00f81b28d57 0x159a377c4a1160d 0x77e2d981df071e 0x126c1c7c41b0a29))) (q (q (w 0x126c21085148acf 0x18145818af68b67 0x441a74747893a 0x15ec2f88af50f07) (w 0xdae1b58b43184e 0x117409d843d1545 0x116a3c5c4a101ea 0x3d4250878b0f7a)) (q (w 0x1f2e3b087bd81e6 0x1e7a3f6c7990f39 0x68463147f1860e 0x248c0bb86388343) (w 0x68630281a10e82 0x1eb40d087990259 0x188433089710626 0x25643db86050c9a)))) (q (q (q (w 0x6863f8879f08ca 0x1d421588cf0741 0x1f2a3fac6ef0942 0x1f2e0bb817d0c0a) (w 0x16fc43bc9750e01 0x7dc43ec33903aa 0x288c59e850b1656 0xb7c3db87cb09c2)) (q (w 0x12448148818342 0x258445c88d70866 0x7741078211039a 0xc4c2d187ad17ba) (w 0x18c4330865d12e2 0x312445585f30c42 0x2cac18281f70c9a 0x1ebc3d085090a16))) (q (q (w 0x18e43b041cd944a 0x25640e6817702fa 0x2a8430284650f6e 0x1e4a0d0c1a11102) (w 0xb4418c41f7861a 0x28ba182c8c512e2 0x10ac5ae45f38c42 0x128403587ac8c73)) (q (w 0x2dfc22c897101a2 0xa1432685f10c42 0x1ae27083650c0a 0x1fc43db81a10fda) (w 0x1fb60ef80108f27 0x1c6c1d0838317f5 0x3d403a87f50d56 0x10241b284a101ce))))))))) (q (q (q (q (q (q (q (q (w 0xce438680758a16 0x2e423f8c2df09c2 0x96412f8777062a 0x15b42d2833315f2) (w 0x1e843ce814b0672 0x1e643b084e10f5e 0x1e4c0d087b70fe2 0x30742e5479985be)) (q (w 0x1e623f8c5a51332 0x15023ccc7930f96 0x18140e645418c0a 0x2fea0e6c7cb09c2) (w 0x179c31780ff03be 0x181432685410c0e 0x241c035879d0a4e 0x149c2a18aed0456))) (q (q (w 0x15b43d683650c0a 0x1e4c3cc87b7039a 0x17cc4cc406b8342 0x1ac3d441a192e2) (w 0x22dc5868ae880d7 0x73618380f3032e 0xc140e786bb0dcd 0x1cfc4628377047a)) (q (w 0x2ba20efc5a50f12 0x57c45b81c5127a 0x1eb409680fd067a 0x256418381cd03be) (w 0x1814232879f0f6e 0x7163d584fd00d6 0x61c4f089950e35 0xcf6193866e839b)))) (q (q (q (w 0x150627e806b0c3a 0x7122f9c42313cd 0x13f4035861d067a 0x7165b384d480d7) (w 0x128422e86390f15 0x135645b8ae8867b 0x18e62d383751109 0x320235dca2310bd)) (q (w 0x8f4182479389c2 0x2f52182c777118a 0x3de1b280f701ea 0x25c43d682a90259) (w 0x1d045b780750c52 0x320449185090a16 0x1e8403580290c6e 0x11944ac87b70f5e))) (q (q (w 0x11944ac8b2b0f3e 0x2cc12489a080eb 0x34402d83730d26 0x24c099813708de) (w 0x1e66079845a8493 0x3da124c41d0491 0xcf207bc7ad0a4e 0x10745fd433d81e6)) (q (w 0x256419e47cb8846 0xcf60bb860508ca 0x1fd6211841d13bd 0x1e6219ec33d00e9) (w 0x22061b287998942 0x11b400881031905 0x10ac21d832104d2 0xc8630284610d26))))) (q (q (q (q (w 0x72c18981030e2d 0x16943bb88c516da 0xc8407e812d0f5a 0x25f438d8065011a) (w 0xc1c3a083df07c6 0x13f4232876102f6 0x1ac3db836502ee 0x2e92190c075067a)) (q (w 0x25f44ef873300ca 0x1d741ef87f507c6 0x1df40bd8307027e 0xd9419084d909c2) (w 0xcf403a817700d6 0x1fb41a743218f3e 0x118425585eb0876 0x2dc451483df01fa))) (q (q (w 0x149c09689070602 0x15b407b87ad06ca 0xc843cf81770c0a 0x1ae2a0806b00ea) (w 0x2ef203ac6050f79 0x16944ba40f786ca 0xd942508b408603 0xcf62fa89068643)) (q (w 0x1aa03ac18500e9 0xf5c0e244ab856e 0x34c34045418b8a 0x1504286468181b2) (w 0x1c5e1b283a28a83 0x320413b85a510ed 0x4b43b98b2b0efa 0x12ac3ba81a3050a)))) (q (q (q (w 0xaac03547bd912a 0x1ef625587bd0ec6 0x1fd62ea84670aa9 0x1ef443bc4e10ef9) (w 0xcb40d047bd8956 0x1dcc3be866f118a 0x13f430e8605025a 0x12ac44a87bd064e)) (q (w 0x12ac03582ab10ee 0x10d406c86848f7b 0xd142368133026e 0x287a43bc47106ee) (w 0x11b4099843301b2 0x222e5958509068a 0x169437289750dad 0x2cac2058bed060a))) (q (q (w 0x1ac1a286bb0a16 0x12ac096806b045a 0x1e0e0068782912b 0x11c420680431115) (w 0x10362858877026e 0x17542198a1b16dd 0x24940d8822090ef 0x2bc04687328443)) (q (w 0xbec34988bf12fa 0x236403b818712de 0x2dbc25889710eba 0x21dc43484170cde) (w 0xa431b840d0206 0x1ac27e861d0c0a 0x10245958345064e 0x1ef435d85090a16)))))) (q (q (q (q (q (w 0x19bc19481a0815f 0x1f443c9887d118a 0x187430286bb015e 0x142c1a2832709fa) (w 0x2152057c8951656 0xd1405787c70296 0x12ac09687bd112a 0x6c3848c0c815f)) (q (w 0x4cc09c8469180a 0x136c26f81c48297 0x136c26f8540868b 0x52e35f814a881b) (w 0x52c06c80d31221 0x136c4da840c8297 0x1aa0a5c7f50296 0x103605784e117da))) (q (q (w 0x16fc3808c250671 0x74412a44b18822 0x95c13189190eba 0xf5c50e85cd1096) (w 0x168c286834507a6 0xa442f86370296 0x52c2d484b109c2 0x1ac014863710be)) (q (w 0x2bc26d84df09c2 0x20343e887bd081a 0x138442a80af09c2 0xaac255812d015e) (w 0x46c59040af80d6 0x6c00e853c8297 0x1b9c0238b48868b 0xc143bb8b6d1406)))) (q (q (q (w 0x1fa433785a50342 0x13f430e86050562 0x1ef4057817d00d6 0xc162708bec8343) (w 0x4b418281a10459 0x2bc0be84ab00d6 0x2be03582ab0f7a 0x39c1b289630749)) (q (w 0x39e53284a100f2 0x10cc4ba85511205 0x8b62b687728343 0xe4c008833d0ddd) (w 0xc8435583a507e6 0xd9430284a100f2 0xc865fb822d060b 0xcf62848b2b0389))) (q (q (w 0xa9a1c9c00d069d 0xfce2fb85e903ca 0x2c6c32880d11859 0x1f7a206c5ef0c0a) (w 0xac403544ab8ada 0x23cc07d8b1a8963 0x2bc5fb8365037a 0x2f5c149453d80d6)) (q (w 0xd3a2a0c2710bf2 0x28b415345518242 0x19322dfc5eb0be2 0x34423d82df1216) (w 0x5f430285bf16fe 0x10f42a8447b8a82 0x40c09980d116fe 0x6ac0f2866f08f6))))) (q (q (q (q (w 0x14f427e861d11e6 0x160425884ab02fa 0x1ac23283210556 0x11ee0578bf70b32) (w 0x75c153826f03dd 0x4e41a8810300b6 0x2c6c06880eb0266 0x11ec2f485f70a7e)) (q (w 0x12c4255817d0a7a 0x2fdc232832106ca 0x1032137c06b015e 0x9bc2a185470356) (w 0x2fdc1b282ab0b02 0x2be057806b0c0a 0x4b2137c56f0fb9 0x2bc03a83218556))) (q (q (w 0x6ec096406b80d6 0x1ea2057caed01ce 0x6543cf40e780d6 0x1eac3c487b6881b) (w 0x1364206851888f7 0x199c3d587b703be 0x12c603587a90f3e 0xd943558b0106d5)) (q (w 0x126c3cf86670962 0x10621b5c06b0f52 0x1b5c4b0870f108a 0x172c2c485870e02) (w 0xd7c63644b18b8e 0x64c1cf8517055a 0x25d4258870d084e 0x1edc23d85a506e6)))) (q (q (q (w 0x1ebc3d087ab0c72 0x1d8403587a90936 0x11ee03a836b0ada 0x152c32888d50f39) (w 0x3442fa85f10536 0x1c340c982ac8537 0x160c2cb899917f6 0x178435587b70536)) (q (w 0xdac23d83650efe 0x1ac30287a90936 0xdae2eb87b08537 0x1461d48051073d) (w 0x1eb223dc121054d 0x14f6158829b8536 0x176c35b82750ce9 0x14fe3d88659039e))) (q (q (w 0x13642b385b3187d 0x1f6c30287e903be 0xa222a0c7dd00d6 0xa262e2823f0b0e) (w 0x126c14484091651 0xc0c4ba84d906ee 0x2d5c2d281df0f12 0x1f843ee86390a82)) (q (w 0x2fdc29e87db0fa6 0x1d43b741df80d6 0xadc14d454180d6 0x6bc3b1454b8efa) (w 0xc5c1558b91049e 0x15463ba81a3062a 0x98c19a886b1331 0x145c0bb81930e7a))))))) (q (q (q (q (q (q (w 0x21d4462862109b2 0xddc14484090aa2 0x1e2431c830312ea 0x148c3ba81a30c0a) (w 0x97c4cc41a38b4a 0xddc5c8850f0513 0x1e2431c830312ea 0xcd618b83150b4a)) (q (w 0xadc3b8849b0345 0x15040ef829b0a96 0x4145c341a397ee 0x23ac2d88c5d0ebe) (w 0x2cdc3318a25128e 0x2e2a2a0ca23128e 0x152e181888506ee 0x10cc16882cf0bb5))) (q (q (w 0x19dc37387050636 0xddc2384007800e 0x10d451042d1820e 0x88406c814e886b) (w 0x9d406981c8829f 0x1546035883e8393 0x161c05d8b991439 0x1e29180070cfa)) (q (w 0x1c06981c90175 0x18e429187b10936 0x1a8409a400790be 0x41c1bb87130082) (w 0x53c00340bb8076 0x148c3d8885f0176 0x68c0ef8bf70aa2 0x53e15587d0800f)))) (q (q (q (w 0x1e14d880d000e 0x36412a85a30a95 0x1b0c0e8826701a6 0x2aa0e4c2df05f6) (w 0x18c04683ff10f6 0xf7c574830f0e66 0xc3e0ce86050062 0x72617d82330391)) (q (w 0x217c40680bb061e 0x2fa2187c8450eba 0x52c39981d7010e 0x674302803107be) (w 0xc3c05d81c90eba 0x203442f88450eba 0x68c5fb829b0aa2 0x2b6a003c00703be))) (q (q (w 0x1c0a74087833a 0x14fa003c84b0536 0x288c1bb81b108ce 0xcd43c48303141a) (w 0x2e4205dc5230b4a 0x15e462e84b1142a 0xc0c52783770ba6 0x13942d2878910ea)) (q (w 0x1ac05d854109ce 0xaac3e440bb93ae 0x2f920a5c9d7066a 0xddc2bc84b1142a) (w 0x21d44ba8303149e 0x52c2d286390f12 0x2ee4eb806b0176 0x136423482490b69))))) (q (q (q (q (w 0x156c3bb82550baa 0x98c5c887510aae 0x210c19c825704be 0xc5c18a85a517ee) (w 0x2c420081508297 0x95404884090b6a 0xcb43a885cb04ce 0xbec0e8814b02f2)) (q (w 0xc4c2d28bf705be 0x4e400d87868297 0xca4196825f052a 0x2ba406885831332) (w 0x4845f4831709aa 0xc41ef872303ae 0x210c4eb86050296 0x1c05d88330316))) (q (q (w 0xa6c0ef81a317ee 0x1d42018c31300d6 0x231442284d917fa 0x1ac419818b0062) (w 0xa6c05d85a515f2 0x68c5fb81df000e 0xc454187c48063 0x68c5fb80070176)) (q (w 0x1dba003c29b03be 0x1c0358465060a 0x119418240318536 0x266205dc29b000e) (w 0x1adc12f86d70b1e 0x2d7a0a5c1cf1722 0x1aac2fa89070dda 0x181424d83650efe)))) (q (q (q (w 0xc600380310176 0x6ec05dcb750efd 0x151c39d83f2829f 0x314a0a8c8fb0a86) (w 0x1dc17a41a380d6 0x171413184090e9e 0x5442c185a51332 0x20fc1b28919064a)) (q (w 0x15b40d1806b0c0a 0x310c0eb847a82a3 0x10f40dc81bd0e52 0x1dfc05d85eb0bf2) (w 0xa6c00381510562 0x6e613981f48347 0x1aac4e681eb0751 0x54424d83650176))) (q (q (w 0x1fc20e4c29b000e 0x19ec5d8872d0652 0x3044cc41d18372 0x744060c25f05ce) (w 0x155c2eb85cf10ea 0x7462d281b90296 0xa444f282cb0d3d 0xc13a80d3018a)) (q (w 0x96452488aa83bf 0x126c59741eb83e2 0x7ac0e889ef0812 0xdcc1ba846703be) (w 0x2be4294896d16da 0x7420efc5a512ea 0xdd423481eb1446 0x52a0e8c5a512ea)))))) (q (q (q (q (q (w 0x21d427381f1862e 0x15542e7857718ee 0x4140dc81d10ab6 0x169457c897503be) (w 0x14a431b81c913ae 0x68c14d800702a2 0x53c3e841b98062 0x109c38b41c982a2)) (q (w 0x16c0bc814f0e86 0x25b409a813306e6 0x28940a5414f81a2 0x11a40f587771446) (w 0x7462d2897506ea 0x21d4273831503e1 0x15542e7857718ee 0x17840a781d10ab6))) (q (q (w 0x275c2d28af912ea 0x14a431b81b90392 0x68c14d800702a2 0x2d841d440078062) (w 0x1e2b680068063 0x53e00380750ee5 0x420a8c00710a9 0x231c22d843b06be)) (q (w 0x23aa0d1c49b0e92 0xffc125816909b2 0x1fe40998b2d0ea6 0x5a6090803b109a) (w 0x5a419881050445 0x3ec38f87370076 0xab461381a301a2 0x1fe414d818b0936)))) (q (q (q (w 0x21040358835109a 0x53c29e87df02a2 0xab40d1414f800e 0x1f1c24d80fd0316) (w 0x1ac0038835029e 0xd3c4838010829f 0x15ec61386ab0bea 0x126c1b2877f055a)) (q (w 0x1ac41a86050316 0x2f820a7c007029e 0x2fdc0a7415189de 0x1cdc0348030829f) (w 0x2ec355843d037a 0x53c24d83650efe 0x1ac14d8007106a 0x1c03a812c800f))) (q (q (w 0x1ae07382ab0063 0x1d632889af0539 0x1d43a487ed0615 0x17e42fa843b06be) (w 0x231c22d85eb0be2 0x11ea03ac49b0c0a 0x3f403a40bb83c2 0x1d60358031000e)) (q (w 0xd3c5b08389073d 0x268c3bf86ab01da 0xc40e0806b0936 0xd942a180af0b32) (w 0x1c03a852715da 0x4640d240078c0a 0x210c0d387ae8063 0xe7a035c829109a))))) (q (q (q (q (w 0x27bc20483850922 0x1d65268353109a 0x105c3aa83851841 0x1d441b89ef0812) (w 0x20a43d78a4d06a6 0x215a03ac84d00d6 0x1d40358c570ade 0xdec2be86fe80d7)) (q (w 0x15b42aa85570096 0x15dc2ba81fb0766 0x1ae0358c5710ae 0x1d63e48a910fc1) (w 0x11fa057c1250909 0x23d422840e7824a 0x53e1c287c68233 0x2fd20b4c4f5182d))) (q (q (w 0xa942b041a38bbe 0x1f5c00387d8834f 0x70613185cc8373 0x7262ec82750a99) (w 0x13b4333849115fd 0x1efc01487c083a3 0x7ae00387a483bf 0xa439341f18052)) (q (w 0xac43d341f5800e 0xad463841d183a2 0x7ec15881f083f7 0x1c0fd41d183a2) (w 0x25dc1a541f187de 0x22bc5848a5914a2 0x74421c84891586 0x7c60f887a50f4e)))) (q (q (q (w 0x7c20fdc4f1071d 0x8a432541f18562 0xa43d342238a8a 0x7c615881f10453) (w 0x1032124c125090d 0x147214dc2b1064e 0x2fec165c49109e2 0x744333829b1306)) (q (w 0x7c40e8c4910562 0x8a611487a483e3 0xa6e52a80291699 0x15244f885f508f9) (w 0x13b457f42f58c06 0xc2e2f389be860b 0xc3e27185ab0cc5 0xcc6093811f0695))) (q (q (w 0x6609b80190265 0x4cc09c803f142d 0x19bc3274335951e 0xece26183b6871f) (w 0x28c42708ba11656 0x1b04372831b0c46 0x26b218dc17d0d96 0x1154228803f003a)) (q (w 0x15621f7c1330272 0x1d7c09b80410086 0xd341a7847c87e7 0x1b2c398859487ff) (w 0x11ee20889bc88cf 0x22720f3c1e70b89 0x2d542a3448989b2 0xa5414881ab0ba6)))))))) (q (q (q (q (q (q (w 0x1c40944b185d2 0x1c0ef44d58052 0x221c27441df8f82 0x10c621884508a3b) (w 0x99229ec6e105dd 0x8ec29fc6c10d9e 0x161417285cd0b8a 0x155c54385548a83)) (q (w 0x15362618a728a97 0x15462e9863b0521 0x25ca2b3c1951309 0x4d208ac611022a) (w 0x64c4b245778082 0x494125457b884e 0x125408988e28afb 0x5f424c8b5e892b))) (q (q (w 0x121c24184f31746 0xefc1a683c5024a 0x165630d834f0776 0x120a2d9c56d0d8d) (w 0x16fe1a7834d0916 0xd3409284970905 0x2efa2f4c613069e 0x231433187370b46)) (q (w 0x18e638d834d06a2 0xd3c1a684d90491 0x250c39b42498c36 0x87413c86071332) (w 0x97c13b81d50ed2 0x102c45c87010422 0x27b428589cb0e56 0x19bc2df872714d6)))) (q (q (q (w 0x49424384f31746 0x92431c8317062a 0xd341e283410e2a 0xc9c1a783bb077e) (w 0x17a440387330b2a 0x175422742498c36 0x19f21eac3d50a96 0x16da2cac0d501b6)) (q (w 0x16fe2b1855f049a 0x152a2f4c48d152d 0xf0a303c7050df6 0xac438d43c38c46) (w 0xf141df824913b6 0xb0c4ed42498776 0x15bc47e8a0e8c73 0x1a7e2df87368c77))) (q (q (w 0x23f2350c1251481 0x7d440346ab8bfe 0x182422c88fd093e 0x28fc1d146bb86a2) (w 0x1b1e00a842902f6 0x1b3c132831b1695 0x17343c6823b0d82 0x1dc1d184090b8a)) (q (w 0xd0438a86c70136 0x2e8c38d834d0696 0x1cac2c2856f180e 0xefc1248a5503ea) (w 0x1b1e40383c50776 0x984373c4df1171 0x173428584c304b6 0x5ec20b8aa50826))))) (q (q (q (q (w 0x132c26186e684c3 0x1734286850b0476 0xd2c55444138b8a 0x98400a8077069a) (w 0x7d43958585180e 0xd041248a550ade 0xeec1df83c50e2a 0x1e3420946e78e36)) (q (w 0xd0438a86e70b9a 0x1cac2c2856f180e 0xefc1248a5503ea 0x307a209c3c50776) (w 0x1b9e16d82ed035e 0x14142eb8541051d 0x1b9c2c289ab0a6e 0x1404095846c8a83))) (q (q (w 0x262432285d10aa2 0xa3436345518b0a 0x104c0be85410aa2 0x1cac2c28c0704c2) (w 0x2e8c39c81f50ade 0x127c24d84a1100e 0x92452a83410e2a 0x7d61dd83bf078a)) (q (w 0x9861a6834b1725 0x9842e285a50d3d 0xd341df83510e66 0x1cac403856f0b0a) (w 0x11642ee86010c0a 0xd2c35d872303ea 0xf141248a55069e 0x13ea0fac3bb077e)))) (q (q (q (w 0x283c35588070b66 0xd341a5871506a2 0xa6c52a87270e36 0xeec1e2824903ea) (w 0x183c31d4261877e 0x1c541a8880709f6 0xa6c3938a550696 0xefc1dd83c50492)) (q (w 0x1ce40f68638851b 0xa3425184a71746 0x1c6c14282610a52 0x7d414d872b0e4e) (w 0xefc1dd83c50492 0xd342d9805284c3 0xefc1e2824914aa 0x7d4393871b0776))) (q (q (w 0x1ca4174836e851b 0x1dc1618739002a 0xa343d183a500f2 0x7d414d872b04c2) (w 0x9241a6834b0e36 0x561dd83bf078a 0x5600a82ab0ed1 0x1c6a03cc49f08b1)) (q (w 0x2e1447e4015802a 0xac1d141f5873e 0x150c11583db0386 0x34c33a426191fa) (w 0x148c3d88a84851b 0xb0e00680148537 0xd062108b610026 0x29e21a8c0650159)))))) (q (q (q (q (q (w 0x132c28643bb8702 0x2b341b281c6877f 0xdc5e943c588b2 0xf141b28ae28827) (w 0x71e20981c70c02 0x10e401b80330bd1 0xf16599847e8067 0x104e1fe840108fd)) (q (w 0xce2129c2530b6d 0x1f5227dc21d042e 0x1e1432045418a4e 0x11bc48883ed1852) (w 0x176413a887901b2 0x154614782950ba6 0x16ce1c480650745 0x5660ac82d702bd))) (q (q (w 0x2c7a16bc4ed1671 0x3b422e45e98bfe 0xa52076c60d087a 0x1da2307c2150426) (w 0x43c241463980ce 0x29441bf800c8c77 0x1da414180548c83 0x2ee430b82c71132)) (q (w 0x1604301852718d6 0xeea02ac8030f3a 0x157c2df83b907ee 0xb1e077813a8507) (w 0x1da21ddc5ab1589 0x25c2087c117021e 0x1bec36b8a690c52 0x237c15341178df2)))) (q (q (q (w 0x155c2aa81cb06e6 0x27b450d86068ceb 0x13dc32084828c0f 0x49421c8b091416) (w 0x48c08e83fe8d3f 0xac43ce43ff94fa 0x7ee0fd8bde8d77 0x16244cc8213158d)) (q (w 0xe143c487c68d8f 0x180429c46e786e6 0x1bb608b854a8a73 0x1bbe44e898b08d5) (w 0x4e20abc14502ad 0x186c243470982f6 0x1264106470f824a 0x2a7a38ac17b0ec6))) (q (q (w 0x6240b747238c36 0x1240704727824a 0x386235886f0046 0x5c234dc69b0f71) (w 0x17d43554729830e 0x1cae24f8adf06ca 0x1f143a185850381 0x15b4204877f084e)) (q (w 0x29e2d280a68383 0x143a106c4d90419 0x1cb629a830f0b5a 0xbdc3e689c303bd) (w 0x13dc27c8bde8e63 0x1cde08e87688e67 0xbdc3e6805503bd 0x1cee01188fe80ab))))) (q (q (q (q (w 0x18bc3a7c1f70ca1 0x2b243fb87d08eab 0x1c5428684c70982 0x106c25e87430f86) (w 0xf941fa83f7083a 0x1543dd8bdf0c82 0x19ac3df84090a52 0x18dc17b87cd03be)) (q (w 0x241c2f7874e87eb 0x1d3e301875507ea 0x1d562d184bd0fed 0x1d3c1ed873107e9) (w 0xc1449481fa87eb 0x1f340ef84910cce 0x272c56441fb85ee 0x105c399871513da))) (q (q (w 0x1d5429480550f76 0x18dc17b87cd03be 0x4740918a388e9f 0x17c424385430a8a) (w 0x180c32885e70bde 0x40c02d81368ebb 0x220c12b81730166 0x1d742c185990b8e)) (q (w 0x1ccc0c88093060e 0x1d5417b87cd03be 0x1d3c3a181e90ec6 0x1f0c02a83e50fa2) (w 0x19ac3df87b903f6 0xfd417b87cd03be 0x47409182488f0f 0x95c0b98a8d0493)))) (q (w 0x160c2cc85c71106 0xc1c39980930eba 0x1d3c3a1878702ee 0x19041f287d10eaa) (w 0x7ec3e183f517be 0x77c33580550f7e 0x7ee3dc82f70f9a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,139102516093015),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9798992004),(12,17593863946245),(15,1315106069726666765),(20,16979255381),(22,118761216065669),(23,98967322140813),(24,127008023134361),(25,1121514519010779269),(26,896324638145159302),(28,1135033011521355909),(39,1108012517093875847),(40,118761216049287),(41,66527433515093),(42,139100301369396),(43,131404995559591),(53,876630),(57,76171477234210875318468768),(58,7084360440965059412075),(60,1121530461929750724),(61,534852968419571580972435554436),(67,123709958062225),(69,563017030409134125),(71,32040223829836485148057604),(76,549707644132965457773498335366),(83,572014334193483838),(84,468429893160902701),(86,7674566190327542120583),(87,15101255887),(92,7859123705255805616180),(93,1108012514678292615),(96,38387859348736813312655405),(112,232759024658543935502294384661),(113,14315051716762860142596),(114,84122639843412),(115,122060287959238),(118,118761551470739),(122,14295441541),(123,125908376821908),(127,959366237707739270),(132,14905541237436584566837),(134,92369245626500),(135,7932910683750807928884),(138,9187519006130528698534),(139,809651172998585131979917328450),(140,414377898989232148),(150,1139537711398584407),(159,139103120875733),(164,8275485590897981956027835883208736),(165,1416262034386644558895929381766196392154685446),(166,4612176961917619044372),(167,968383333372051508),(168,8486515706431924699238),(169,130857387729071),(171,846779545021481100),(172,76169410996188444139618444),(176,122605681148044),(177,436884902144081945),(178,52232909922324),(180,1013428677307007121),(186,486445941139071012),(191,53330676531217),(192,1842025026367455248),(198,972861642219094161),(199,1139537711398125655),(208,4685945929314459148375),(209,134702926627003),(210,1040449725516685462),(211,1108016365720846487),(212,495453140125491217),(217,1315106069726666756),(218,562985691710398512),(219,1040424432454123652),(220,9335016377178527531072),(224,37388858054694326246545337183145304116),(226,307041169708493863709275947074),(227,9187451443336938061989),(228,247613699965983328697571246086),(230,936845490791792785),(231,161631296610310),(232,139103322169537),(233,7305698876042572267655),(234,14905541226988472598560),(239,1139528365549494324),(243,2190757759855712394223207185858604),(244,968388282382753937),(245,1139503072822354004),(246,4612122914324849532953),(248,16980385985),(249,218259904036963),(250,76171329678278182246596804),(251,139100905013300),(253,76473007681307935307726900),(254,139105000005806),(255,37480611406061045989883948),(256,4649056922773817245740),(259,436884902143983641),(261,68726725238869),(262,972895730300821599),(263,12483674284),(271,73753182891143742128267432),(272,31435797993665150559920133),(273,73753182891143742128193677),(276,139102583947432),(278,1035911485299957784),(280,29139474219027),(287,57179973738535),(291,4685909891720541315093),(292,14429642884),(293,999893686014886033),(295,2109620692289712716714784967737380),(297,16040706191),(298,1071953480082833553),(302,292766964148019217),(304,5111771404078734205488185505808549),(311,1026926276277772352),(315,14905541226988472541216),(318,14429888659),(319,5071206585475893846513996392792251),(321,74357461329006722408939718),(323,8523206479812238172212),(324,4686017989657678585901),(325,31435797993673398306627605),(326,118779396986059571631013892),(333,3837386693622905561120),(342,123709555335328),(351,4612122919273994133529),(352,127008089907335),(353,981897982155833478),(355,7969714099905612546181),(357,1153045214095073440),(358,62871263900930670324727948),(360,463922444504342535),(361,122106193731505510781788213),(363,9076811514592278274198),(364,9076897086833086128283),(365,68727664451629),(366,127008694296791),(369,68726725025851),(376,7969876220142590550098),(377,12953559214),(378,626466879072902621076550877348),(379,16711581748),(381,16980091054),(382,136903761657952),(384,69825901322327),(385,495453140528439334),(386,1153045214363582679),(388,563003285440069692),(389,1130522268155822230),(391,69825498570814),(392,69827377856572),(397,170158797699022534937725350579777715929113),(400,1139537710660386903),(401,1040424431178752087),(408,118210721669252),(410,262473817100029646079260827668),(414,2515281263461055152098503842873376),(415,32989308690452),(416,123709689569486),(418,486445941138726917),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,936836693155217543),(428,1459221260487196741),(429,1459212463857246212),(430,1459221259950268420),(433,972890232742617221),(437,468430990323638319),(439,35738154639377),(440,1026937276964839556),(444,1468229559387799623),(445,1468220762757849094),(446,1468229558850871302),(455,9335169523762027036860),(457,8043730788922128744582),(460,76473081297118850762317849),(471,119688268305299409180672066),(473,1010196854899879905402200621122),(474,1117016417612955768),(475,15053020595190753755202),(477,21104030009140724628202379155176013868),(479,563003285104599072),(481,572025878931578965),(482,65289927291495658212737160),(483,21104030009139818081447655068085469228),(484,37480611406061045989883941),(486,88255274419400942188396548),(487,572024227247915055),(490,54168272163194087940543309825207550029),(492,1076480171736342663),(495,117110606135443),(496,76473782561665816097718420),(497,139103590523025),(503,262471096758649569834780794900),(505,299612925378856203508879925255),(508,123709958037649),(509,9076770979996205965462),(511,9076838537839309938820),(515,3910998008641085620268),(518,123706333732928),(521,1076479072627450006),(527,68010121088617062100770900),(536,50583239294995),(538,51682885181459),(539,1751951388109856789),(546,981902380739747986),(555,64080005136004375022452820),(557,118761551593620),(561,1130537661385842836),(563,307042076882518952194490089516),(573,495453140394188877),(575,999917878962077846),(578,123709488226454),(580,122604070346862),(586,123709488152729),(597,1035933475532513344),(599,9150544409203177455736),(600,8449491560009778503700),(601,5704802357),(605,67707742001203571661652110),(606,130857387729111),(618,1139533859148005463),(629,572024779621326918),(637,59927746158624),(647,32946955232168386186657838),(648,292763115857379348),(654,262472306053458114634320543810),(658,16913375373),(661,140754468774062),(662,4501496501875354517541),(663,3726688205987186515988),(668,140754200355029),(669,1121518367436087446),(670,15089995133836673368108),(671,32038895664264827462058000),(672,127008962560166),(675,129757741613220),(677,98531513050719486512644174),(678,68726725288027),(680,2535556242401123408411066957504534),(681,572016533283668015),(686,486445940870610961),(690,130857387614374),(691,9445746394417134698689),(696,139104060448961),(699,175654130839355399),(701,15101255825),(702,999917326320271505),(703,752161617890566214),(704,1035926878462746676),(712,68726255427661),(714,14942245541958624911366),(718,252569087675446006927650267140),(719,1098995421161300116),(720,138554371571884),(729,1040445876286398599),(730,16040902862),(731,16040706222),(735,1108012517094441158),(752,125909182619796),(756,1121523316177797284),(758,51683154124822),(761,8043721765227246788741),(766,139104932913377),(771,149741855825782718109328969420635682390048),(775,29140346839060),(778,1035953269896061033),(783,932333093527847048),(790,572024230133956655),(793,1013394038865428625),(794,138555311210682),(796,6641516997551970091060),(797,74356907868128918665109651),(800,119861197504711),(803,69825095983126),(805,73753182891143742128226472),(807,140754468831420),(809,382838957635182617),(821,15369691349),(824,1751936540138848260),(825,414379000178581529),(826,4990007617582055451204532233363554),(827,1787965337157812228),(828,1121526064957112516),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,15089733919008555704326),(833,7748447747163028619411),(834,2435051291319650533380),(836,3252489),(837,3318025),(838,122515278017277292232463966793108461502468),(839,3285261),(840,3318029),(841,139099899068561),(843,3252503),(844,495455339618344997),(845,58035080606268482583429145),(846,3350807),(847,1139545960152228053),(848,15503909077),(851,3318043),(853,9298280535366078922948),(855,3219749),(856,3252517),(858,3350821),(860,3252519),(861,12953485364),(863,3350823),(864,1769972931565568044),(865,2150185501824687082370019671310342),(866,1783483730447679532),(867,572023680042573869),(868,1819512527466643500),(869,1842030525603495980),(873,3350833),(874,14352044320389790793794),(875,14499618272979467206722),(876,14794766178158820032578),(877,114905475432480),(880,3350845),(881,120407261872268),(883,7932996266985524076596),(885,1108012517094375559),(886,172881721430971722681351005769601171161154),(887,609136323132990187280387465298),(888,3252549),(889,3285317),(890,3318085),(893,3252551),(894,3318087),(896,14942340130748496445506),(897,14647120165776485146642),(898,14610298737421724516418),(899,127008022667411),(900,436862909092601864),(901,3318109),(902,92368640942129),(903,122060220809414),(905,544992186539229222),(906,549710364511234482825064620049),(907,1031441426616467592),(908,37782953658532082238308398),(909,92368775725188),(911,454899300049461268),(913,999917878962176153),(915,999917327729803418),(916,999903581216841870),(917,9298280535365206507668),(918,172881887543898947437101866074412119736378),(919,307042076661112988414421516332),(920,139102919229492),(921,1004420928095289396),(922,963850593599782998),(923,7932910682650155450420),(924,684627416702812184),(925,32040223973969267557703701),(927,544996034964398118),(931,9445872513349314060436),(932,1139534415078260870),(938,8449577158643429531700),(939,554003234286264358),(943,544992186538844167),(947,1121527164602957921),(948,810728206269186100),(955,572014334193680422),(959,125909182619858),(960,9224493560170953719986),(961,981900731069595794),(962,15053034108739421585474),(964,69825901404230),(965,9002970462662090211476),(967,59380607868999),(968,76473561164686140237529182),(969,572010484829118496),(970,1116972981131706488),(971,123314344747336099095494722),(972,14295793817),(973,3689691127350883926025),(984,468430992672546863),(997,119860794556561),(1002,127008761233574),(1009,123709958054101),(1018,4058752127208572772435),(1019,1035926878865449012),(1021,35738288914449),(1022,262474421489161483201370275844),(1023,74961370746403335789641848),(1024,972861642286104708),(1027,1116972980930379896),(1029,125352782274665),(1031,1135032458745421929),(1037,68725584339004),(1045,57180980633648),(1052,8275532636549074095612825636020290),(1058,35738288857105),(1063,69825297104943),(1068,1153045213960470673),(1070,37480537763218633274179632),(1072,9076870067983295602854),(1078,69827377741886),(1079,51682885672982),(1080,53332488609824),(1081,69825297276990),(1082,69827176489022),(1087,563009331411722260),(1088,15369674905),(1089,12953575596),(1092,1026913631894052916),(1094,119307280056404),(1095,544996034964226096),(1096,4612172453920750608409),(1097,10201071640),(1099,1017919075747807296),(1100,1108012517094514854),(1101,1040450275608510614),(1102,69827377872990),(1103,69826371108947),(1105,1098997070630109389),(1106,47834460618772),(1107,69827377872958),(1108,122060287959175),(1109,572016533283807279),(1110,118761551667348),(1112,1139548161054310509),(1113,96113661366432238636785710),(1114,139104663568468),(1115,1067478468630151316),(1116,262470492037476332793191841836),(1117,7305671843998910709895),(1118,9445872501801958506644),(1119,9445872510598051668142),(1120,972861642219094152),(1121,84122639433780),(1122,69825901346878),(1123,1139529467276443796),(1124,12080848948),(1125,1253428),(1126,118761014739080),(1128,1108004270019068039),(1129,1026904286045216792),(1130,103914922221588),(1133,130857387475110),(1134,130857387475113),(1136,92369245610068),(1138,69825498669118),(1139,46733808001044),(1142,1139548161390158012),(1143,7674638263316085088398),(1144,1031448573777313925),(1145,125909249728676),(1147,999890936833163406),(1148,8486475169086804394118),(1150,9298258017367942070468),(1151,32040223973969267557703684),(1152,454892702778163205),(1154,137453853434066),(1155,1139544861513105613),(1156,855786744276238478),(1158,4612154448320481894468),(1159,1153058409308528856),(1160,1012666085185398941849200246788),(1161,69827377856604),(1162,76473634987712128990462130),(1163,69827377725500),(1166,140754200477909),(1167,562985691106377760),(1168,68727664549933),(1169,53332622442513),(1171,414377898519330836),(1172,140754468774093),(1174,563017029805252677),(1175,103366643679372),(1176,73752924623181822760534108),(1177,67623992074260),(1178,4612100396326712680473),(1179,58035080926042198874169369),(1180,563009333223923732),(1181,4612172464368527114300),(1183,382835108740366361),(1184,1126004373065261234),(1185,127005539819670),(1186,2028451434957260068077355105665030),(1188,4612122915425703338009),(1190,3689691126247949647876),(1191,127006479278144),(1194,563000534983155732),(1195,92365487071319),(1196,117659019255903),(1197,9224480056518695886995),(1198,1745043),(1199,68727664844892),(1200,14905541226988472623148),(1202,123709488234656),(1203,118761551200325),(1204,130299510718512),(1205,495453140528291910),(1206,4058752127208035762198),(1207,7674633757517434462344),(1208,69827176489054),(1209,1121523316177813670),(1210,69826371084375),(1211,118761685827731),(1212,16040648878),(1213,314470321470415540720478142508),(1214,959370085461532805),(1215,572025879535558743),(1216,9150598490336890830968),(1217,1153045214162165920),(1219,9445746396066469306528),(1220,68727664844860),(1223,1035944471051493460),(1224,4612154448318535573557),(1225,123709689569413),(1227,1040450275138142343),(1228,572023680378134576),(1230,47833453633555),(1231,626471411289946700826201014352),(1232,1071978770998018193),(1235,1747442840008957956),(1236,846764700809175173),(1238,32039670540121858879045636),(1240,382843355748802580),(1241,106115355779217),(1242,15053020599039849799746),(1244,69826371133531),(1245,1010197459510404199903207759938),(1248,11274715160),(1249,16980336855),(1250,9150454357554480742416),(1251,3173137230899041058820),(1252,53332421550148),(1253,572010485097603104),(1256,10805051408),(1257,139102651064468),(1258,14430150837),(1259,69825968529475),(1260,3136216737647807332357),(1261,981897982156210240),(1262,3837377674879047172133),(1264,936845490254913669),(1265,130299510718544),(1266,88255274473445787856699396),(1268,6494033124651959435400),(1269,314468808911066865745063632902),(1270,53332018831392),(1271,7181500496),(1273,16912310332),(1274,69827377799228),(1275,8389484636),(1276,572024230267822139),(1277,972895730905170070),(1278,68725651243067),(1279,69827176046639),(1280,4686035998007666155573),(1281,69825296998447),(1282,1098981675319459988),(1283,127008492937429),(1284,25390246427772384673071110),(1288,69827176153135),(1289,468430992672219143),(1292,572025878461669447),(1293,3837386691975785865248),(1295,168797668150216573936684183442075429158916),(1297,8523702366),(1298,69825297129531),(1299,3837377684775725842509),(1300,125909249466501),(1301,1032256),(1304,572024229395554336),(1306,572025876515348512),(1307,37782953708079925550268453),(1308,108312969494662),(1309,414377896640176147),(1310,468429893161033796),(1312,127008023158934),(1314,1108003718585270438),(1315,9076798002144061317270),(1317,563017031013433421),(1319,69826370846779),(1321,69825297096763),(1324,118761685926023),(1325,21103644601263457654040081686669410348),(1326,3837386691973973352455),(1329,1040450275608494216),(1331,122408425186410819356295234),(1332,119688342092277903713206338),(1334,8523395679381877997718),(1335,3984965149814424215629),(1336,972891882479747205),(1338,1108004270019068111),(1339,8412688191692588777604),(1341,69827377815614),(1343,4686036005155565740065),(1344,16040730798),(1347,1468220762757849127),(1348,968389931717247108),(1349,468430992672694351),(1352,563017030878896181),(1353,138548599619708),(1354,69827377815646),(1356,756688859836784772),(1357,127008090284179),(1358,563005484933062709),(1360,125355600846953),(1361,950343643813716100),(1362,53332488167441),(1363,118761685311583),(1366,126455112474729),(1367,9445872513900345065681),(1368,92369245610118),(1369,1121526065091354820),(1370,11275526276),(1371,99517077823622),(1372,76473745600622576434315432),(1373,1121523316177813639),(1374,414377900465627161),(1375,69825297277007),(1376,1153045214162182304),(1378,2535563671855448907461402672087084),(1379,59380540940324),(1380,2515291169097210980392989583048770),(1381,68723436593188),(1382,1098997070630109317),(1383,1121515068766961797),(1385,136350784225344),(1387,14497259653),(1388,1013431976446263441),(1389,1013431976445870225),(1390,130857387704535),(1392,8523368657784919343254),(1393,8449559153044570308740),(1394,68726724984891),(1395,1040450275608395912),(1397,1787984030600568836),(1398,127008962683044),(1399,129757741752484),(1401,8302034716959037333646),(1404,4058752127208035393543),(1405,247613700556247612757293187076),(1406,2576128491667288936085707345477676),(1407,140752589668568),(1410,1099008066820260053),(1411,1139529467276443853),(1412,139102651064525),(1413,53332622385169),(1415,1107989973079081011),(1416,118761685901447),(1417,15101255815),(1418,1013431976446238880),(1420,1098997070629601427),(1421,124808865546388),(1422,1031443076219043987),(1423,1099005318040944804),(1425,9445872495206566863053),(1426,140752589619408),(1427,923341288442642577),(1428,123709958062288),(1429,53332622811168),(1432,69218234859624297375694901),(1434,1108005919353659542),(1436,9076798003793396162710),(1437,20771662150581448055390039675198980142),(1438,69825498636355),(1439,968378385436033174),(1443,1777731),(1445,4612122903329531928601),(1447,959359089606967428),(1449,47834460635158),(1452,10847153946333888954374),(1453,127008962560169),(1456,123709689569415),(1457,16912449560),(1460,9445872510600736366796),(1462,572017632124526614),(1465,125908511531156),(1466,125908377297060),(1467,122604070322279),(1468,572025879065796695),(1469,563003285574426644),(1470,1319609671501783044),(1471,125908377288852),(1472,7896165820435117408342),(1473,1067471872701530248),(1476,563003285440184340),(1478,4538191810746502094868),(1480,3910970977696532979718),(1485,572010485164728352),(1487,572017632325853246),(1488,4685909894469454929945),(1489,1008926177124515936),(1491,495453137709432877),(1492,495453140528029734),(1493,122060287959187),(1494,130303739035796),(1495,262472305979671137239970709570),(1496,247607957346947703477347958790),(1497,572024230133956687),(1498,32644834507263269157642261),(1499,1153045214162190481),(1501,119687567288493311217205314),(1504,130857387729065),(1506,1031443075212312709),(1507,1841981044291584004),(1508,32040297760945562395926534),(1509,382835107062530056),(1510,572024229798355023),(1511,1040457419950727318),(1512,486445940870750225),(1516,382835107532316694),(1519,981897982156111924),(1520,1035947774888738918),(1523,69824827498575),(1524,138001461330070),(1525,382838957232390169),(1528,382843355748802585),(1529,69826370871355),(1531,126459139006569),(1533,119860593524904),(1536,68726725271643),(1537,123315045764145496331927584),(1538,15089828501747556081668),(1539,68726724976693),(1541,2150158270771006118243477641109550),(1542,10847153946333888954391),(1543,108307734503444),(1544,495453138984509485),(1545,53332622827552),(1546,563009333223759925),(1548,1139548160517439667),(1549,1139548161054703809),(1551,67623992074276),(1553,1013431976244936864),(1554,14905446628856040955950),(1555,139102718173331),(1557,3689691126249694732292),(1559,626473226745166365472509296785),(1560,14905541226988472623153),(1562,4612181471567244927024),(1563,563007134804508708),(1564,8191286718314249896081),(1565,6494042131851214160008),(1566,144128933447737351),(1569,1564844),(1570,10847153946334090280966),(1571,16711483456),(1572,140754468757692),(1573,53332622712849),(1574,16711483416),(1576,15503335559),(1578,15033172032),(1580,4685941421315644186672),(1581,3874271165776117669908),(1582,454899300049502253),(1583,1031448573979041925),(1584,16711680064),(1587,1116991674909917249),(1588,1026943868463816800),(1589,1099005318040723589),(1591,1108012517094178982),(1592,16644579448),(1595,69825901387870),(1596,50583374045252),(1597,855771900466610271),(1598,8301967182756507205777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c48385ef1835 0x1cc40fd43f58c06 0x11420fdc7b907ea 0x39a1fac44f0e76) (w 0x19ac0ef459989b2 0xfd2398c2f70f9a 0x181c56485d509fe 0x44c0c643f593da)) (q (w 0x28c41fa865c831b 0xfd64e586070b9e 0x149c2b1824d0a55 0x1f1c30b8385097a) (w 0x1f243dd866f07ea 0x154193852908ca 0x7ec24c876302fa 0x12443e1848b0f7e))) (q (q (w 0x18dc17b87cd03be 0x1d543e8474f8fa2 0x1f340ef874f0eab 0x1d540ef474f85ee) (w 0x15523aac2f70f9a 0x10ac2ea847d06e6 0x149c12685628ebb 0x16d42db8617070a)) (q (w 0x312c0f487428b6b 0xbdc3e681df041a 0x25c20f4c74f03f6 0xcb42e585cf0a06) (w 0x1efc053855507ea 0xdcc1c287310f8e 0x77c23287c90f76 0x1d540fd852900aa)))) (q (q (q (w 0x18dc17b87cd0fa2 0x18bc4f1864887eb 0x1d0c20e842317be 0x8340f48c4b0812) (w 0x1d3c301805503be 0xc9c33787cd0eaa 0x1f0c1fa82f703f6 0x138c1eb8ac883d3)) (q (w 0x1a6c28585c509ba 0x16640ef420d8f76 0x7522ccc2f70f9a 0x18a4326870105be) (w 0x102c2cc865d0c42 0x1d8c0be820d0822 0x1f0c33783f503d2 0x14a402a87c90f76))) (q (q (w 0x1d3c0fd83270c06 0x18dc17b87d10eaa 0x19d40a7847e83d3 0x173c279861b024a) (w 0x53e331865d0626 0x186c0928a471489 0x29c2ad83130396 0x39c1b983850f8e)) (q (w 0x1f440f4814f09b2 0x1f340ef874f0eaa 0x77a0a7c05505ee 0x39e17b87cd01ce) (w 0x1c3c2f885e30c99 0xb7c17b87cd03be 0x5f44f68a6703aa 0x1f0c33787bf0ec6))))) (q (q (q (q (w 0x39c248848b0932 0xc9c0ef87c90f76 0x1b9c26c82f70f9a 0x1f340a787c503be) (w 0x1b9c0ef41e985ee 0xbdc3e6814f0f8a 0x1d0c1b1801483f7 0x17e45228c4b03c2)) (q (w 0x120c3e187330f8e 0x125407389770cea 0x173c189861b0932 0x7ec33181250cba) (w 0x1f340ef81e900aa 0x17d42df420d85ee 0x186c073848309f2 0x1f340ef81fb024a))) (q (q (w 0x2a40ea40e785ee 0x26d420586cb0e02 0x12443e1817d0a16 0x29043df8a2701ce) (w 0x28943e287c90f76 0x18a42e885cf062e 0x15433181250cba 0x1f340ef81e9029e)) (q (w 0x2a6106876305ee 0x1b1c073c04b1721 0x2a43e3873f0aaa 0x197451283170b9e) (w 0x1f1402a87c90cc6 0x7a417b87cd029e 0x7a62fa8adc8153 0x75416f8c4915b9)))) (q (q (q (w 0x5f44f689cb0e02 0x1f243dd87c30cde 0x1d8c2d585a3064e 0x2a43fb8a410f7e) (w 0x75617b87cd03be 0x75424881e90905 0x1fdc1c286170b46 0xbdc3e681df0152)) (q (w 0x1f340ef81251192 0x1bc55140a985ee 0x2a605487d083ab 0x11fc1d083db0e65) (w 0x7dc32887d10dce 0x4ec068845306a6 0x2a40a787c503aa 0x110421585e30be2))) (q (q (w 0x1f340ef84390f7e 0xd3a0f4c17705ee 0x214211836306a2 0x1f44373847f0e66) (w 0x7a43b1817b0e86 0x77c220814f0f8a 0x7a60bb82f70f9a 0x51408089b313c1)) (q (w 0x214211815d185e 0x220c4d988ee83f7 0x24c0b68173028a 0x7dc0fd8bdf083a) (w 0x11d423987150e86 0x1ee40a781e90932 0x11042f185f10152 0x1f340ef8439087e)))))) (q (q (q (q (q (w 0x187a0b6c17705ee 0x545ef806d0102 0x53c0fb812303f6 0x178c2f880a90f72) (w 0x5dc21c843f0882 0x11e423b87150e86 0xbdc3e681df02da 0x1f340ef816d0226)) (q (w 0x53c1f0416d85ee 0xf120f4c5e30be2 0x7a40778371021e 0x10fc0a78bdf0c82) (w 0x11040ea84990872 0xc1c17b87cd03be 0x43e05487b9032e 0xf6c0778a890741))) (q (q (w 0x43c32888b707ba 0x1ee40a78307032e 0x12642f185f10152 0x1f340ef844103aa) (w 0x34461740ef85ee 0x105c3a184510336 0xc1c21585f10a1a 0x2a42f1816d0f72)) (q (w 0x77c21c87bf029e 0x1fda087c2f70f9a 0x13fc2e285a315ba 0x17c432885830bea) (w 0x1ee408787d1060e 0x77c02a80a90bc6 0x2782087c2f70f9a 0x66c61781010676)))) (q (q (q (w 0x248c28587430812 0x3bc183864d021e 0x2a43dc814f02da 0x10e422085e30be2) (w 0x3be17b87cd03be 0x12443338aaf0acd 0x17c42f180ef0f86 0xbdc3e6814f03be)) (q (w 0x77a077c0a90f72 0x1ee417b87cd03a2 0x272c30341018152 0x1f1437387d0821f) (w 0xbdc3e681df029e 0x102c183899e82db 0x1fdc1e585230dda 0x136439985dd0f8e))) (q (q (w 0x1eec23f84831136 0x3bc0ef84650f92 0x15408087c302da 0x1ee43e8814f0f8a) (w 0x49417b87cd0152 0x5b617b87cd03be 0x172c11f862b0a7d 0x43c2058bcd02f6)) (q (w 0x1b1c2ab847b0dda 0x1f243dd87d10fee 0x122c3df80a908ca 0x148c0ef84990ec6) (w 0x15408087c30f8e 0xbdc3e6814f0f8a 0x514166405582da 0x7dc042815d02ce))))) (q (q (q (q (w 0x2c2c3a181910846 0x12643b184d90e66 0x1f0c05487b903be 0x5b417b87cd0202) (w 0x7ec0498bde82cf 0x18c40a281a302e2 0x53c13689b31106 0x121c08e848b0f72)) (q (w 0x3bc02a861702ce 0x1d0c05481f702ee 0x4043e189c302f6 0x77c0b684990ec6) (w 0x2782049c2f70f9a 0x1d0c4e180930be6 0x4043e1817702f6 0x540b684990ec6))) (q (q (w 0x59c2438123023a 0x77c07780550c2e 0x287a049c2f70f9a 0x248c552805d09c6) (w 0x7dc0c489a90e86 0x272c09b813301a2 0x5400b809313da 0x121c0818123023a)) (q (w 0x1f243dd87d102ce 0x1f0c07780a90f72 0x1d8c24587bf0202 0x15430b816d0932) (w 0x18dc17b87cd03be 0x1f340ef8055070a 0x1104387405585ee 0x2a60be83388127)))) (q (q (q (w 0x2b82077c1870af9 0xe0c38b41018722 0x10f40758460829f 0x1cca0b3c60906ca) (w 0x120c23f85dd1146 0x48c21c848b070e 0x68e02a87ce82db 0x2e20f4c8c31181)) (q (w 0x1cda05cc16d01f6 0x22b4399416d8246 0x12041b3816c83ef 0x7dc21c845d0bba) (w 0x7ee092848082db 0x10e40b6845f0bba 0xbac18c416d83ee 0x22741218a531172))) (q (q (w 0x1c0437486230cc2 0x116401a84be83ef 0x2e605c816c806b 0x9a44d982f3125d) (w 0x2e624580b882db 0x16da03cc60100f1 0xcc4520420d84a2 0x105403f426986ce)) (q (w 0xa3203fc0a3013e 0x108c1a8409f81b2 0x26cc18e89088147 0x15fc522428d830e) (w 0x120423f85f906e6 0x175460642cd824a 0x2162175c47108d6 0xf4c4a64331833a))))))) (q (q (q (q (q (q (w 0xa4a19dc45308a2 0x13421b1c4530bb2 0x1faa1b8c4d7075a 0x1baa1d0c809000e) (w 0x15821d6c6190712 0x186413f82a3041a 0xf861528682878b 0x7740a98251054d)) (q (w 0xb541e241538c32 0x18643ea82a707fa 0x17c430582790a4e 0xb560658441087a) (w 0x15242a283dd0b41 0x9fc17c8297078b 0x17c4102860b0a4e 0x158213fc441087a))) (q (q (w 0x186413f82a305aa 0x149c637427f8a4e 0xf1214bc2090c32 0x18c414b83e10532) (w 0x81413f85fb05b2 0x182c13c85270c32 0x8bc074829c84ff 0x77410781bf0a8a)) (q (w 0x9fc30582790a4e 0x31c10682a683bb 0x15843ea83fd04f2 0x31e30c852703ba) (w 0x6fc2a2822f0539 0x46c0a941bf8c16 0x9fc06381bf041e 0xeb2063c2790a4e)))) (q (q (q (w 0x6dc38d41bf8a4e 0x149c51480c7037e 0x18641c886ea818f 0x77621f8914836f) (w 0x8be0a384ef15e5 0x9fe31a83c10b6d 0xa5e12c825f0401 0x5205dc6190175)) (q (w 0x1db2074c0e901f2 0x1e9214cc76b0052 0x1f0214ec7a700a6 0xa8e3df87cd00a6) (w 0xb5640e80291059 0x8264bc82090c69 0xb6643682431139 0x2d20a2c14502e1))) (q (q (w 0x13cc3f142f982da 0xf1630189068723 0x1d1a1f0c19318f9 0x110431d43f58cca) (w 0x117e30d8a4487fb 0x71a230c57308cd 0x185c1ff41c7893e 0x119e18f872687ff)) (q (w 0x452125c1870495 0x66c0b641158a4e 0x66e069823082db 0xa0a118c18708ad) (w 0x186c33a42838c22 0xfce2b583f288af 0x22b20fbca2303ed 0x15b4429447381d6))))) (q (q (q (q (w 0x4d43cd8b5288eb 0x2294216845107a6 0xc1f688fe88ef 0x11de5a9847710de) (w 0x11e63bd80dd0f9d 0x1edc0a18c7b0ddd 0xcec00b831f002a 0x11dc0818107020a)) (q (w 0x67c22883d3098a 0xeb43ce80dd114a 0x14a429380c70c32 0x1ebc55687b50ec2) (w 0xa415982b11542 0x12c219dc053085a 0x135e06e84d1981e 0x135c29fc0c70f39))) (q (q (w 0x2a8455680290f6a 0x2a822b3c0530f3e 0x15f60298aad0a7e 0xd4c2268b311829) (w 0x89c0af457f85d2 0x562017c02f02b2 0x4ea0acc525175a 0xda4039839d1002)) (q (w 0x34401781590a8e 0x15f4142819909a2 0x1e7c2b38761094a 0xcec0298aa10f6a) (w 0xadc017c61d0052 0x203c063847480e7 0x2f3a0acc0530052 0x41c082894504e2)))) (q (q (q (w 0xdcc23782278206 0x5643e7847916b6 0x202440784750a52 0xa421680530ef6) (w 0x1d94113847682b3 0x13441e984c50fc2 0x12cc21688a508a2 0x40c5e742278a52)) (q (w 0xdcc39c846f0502 0xe42938b5b075a 0x10b411380d101ba 0xcec017807302b2) (w 0x135c11642278052 0x56402982270956 0x89e19d802f00e6 0x14c40e4810708ed))) (q (q (w 0xa5414888a507a6 0x37449a881b13e6 0x89c13788d305d2 0x56401480530966) (w 0x1ce19d802f00e6 0x566029802f1112 0xbc5a9837316b5 0xaac2c041c982b2)) (q (w 0xbc02981c9044f 0x31ac00a41c980e6 0xeb45e785e50502 0x72408182270a4e) (w 0x564039802f00a6 0x11444fb873a805f 0x15cc03a4073889e 0x51c0a182c280eb)))))) (q (q (q (q (q (w 0x726109853682b3 0x1f62113c30d02bd 0xcee3f287d7005e 0x15221cec62312bd) (w 0x149c44c447786d2 0x21405144798c2e 0x12963348ac08147 0x205a255c0eb1631)) (q (w 0x1712268c029000e 0x59428e44d788c2 0x2b040a885188a63 0x13444288665093a) (w 0x5464138029102e 0x2bfa2b3c41b17c1 0x199459181510a26 0x205c2688851093a))) (q (q (w 0x24720a8c8270052 0x147c0aa88ed0bce 0x214424e866502a2 0x209c014881709a2) (w 0x134440b885107ea 0x13cc0a8c8270052 0x270c2b3851687eb 0x2f82289c1510316)) (q (w 0x54428984f109da 0xfd40c58b1489e3 0x12440a843f589e2 0xfb450c415187ea) (w 0xfac1f4889c87eb 0x49e0938b3e87d7 0x156a0f5c1eb0f69 0x2082278c23d0486)))) (q (q (q (w 0x13bc28c4513800e 0x15f615c87b48acf 0x1112037c06f058d 0x2b8c355800b077a) (w 0x10ec3bf42c78bea 0x63624c818c8b33 0x17762be802f10c5 0x131c33b8bbb05e1)) (q (w 0x414083805b003a 0xd4c099813908a2 0x10b4404885b114a 0x119422381290952) (w 0x287a178c5dd107a 0x142402483e70982 0x11ac595850b10de 0x20f4216880910b6))) (q (q (w 0x4da1f3c0db0bba 0x10b460289110b3a 0xf9c26f84db0292 0x216c17880db01aa) (w 0x177441e842d1012 0x1f9c15887b481ab 0x20f406a817d0293 0x1ed415c8b630bba)) (q (w 0x10fc27b870e81ab 0x2bb41b2826085e3 0xce2130c6090a4e 0x26d41df43e782ee) (w 0x300c26f84db076e 0x12a627082d8877f 0x151a2cec6d5134d 0x1c453843db87b6))))) (q (q (q (q (w 0x173c29089308bbb 0x1e40e38b748a43 0x71e2648c7880f3 0x130c0fb84fb0621) (w 0x21b42848b2b0636 0x5f451a84a91462 0x1f4218dc4e10c46 0x126c1604287850e)) (q (w 0x1f0c01787bf0f3a 0xb0617b87cd050e 0x2b5c160895d0ed1 0x1f0c01787bf0936) (w 0xa1e17b87cd050e 0x29b2160c38511b9 0x1541c287cf0912 0x76416085a3024a))) (q (q (w 0x1e743e882870f82 0xa1e18b867a80ab 0xb0605383130599 0xfd43e28ac50a41) (w 0x7942ad873f0aae 0xc5c59f81cb058a 0x29ec5f989210626 0x1eec3e487f70c46)) (q (w 0x49446587c7064e 0x1f3402a85810546 0x178c0d182f7088e 0x1f0a0f2c7d10bf2) (w 0x25842408a670922 0x29ec26c89211496 0x1f443fb8a950c46 0x186c09281a303ca)))) (q (q (q (w 0x1f2422385810546 0x1f3402a87c70f76 0x70428d41a385ee 0x2e40ef87cf0316) (w 0x2ddc17b87cd0f7e 0x19a43e786230f8e 0x1f343df80b903be 0x25fa0e0c32705ee)) (q (w 0x7043e141e58fee 0x77c3e787c103ca 0xbdc3e687bf0172 0x7965c883028383) (w 0x21b426c818b1845 0xbdc3e681df0f9e 0x1bc31c42a38172 0x6143df84a103d2))) (q (q (w 0x1eec18d876312ba 0x77c3e787c10f92 0x1f340d187bf0172 0x1540e040b985ee) (w 0x126c56b41c18346 0x48408d876903bf 0x1f420f4c1a30f7e 0x1c416241c18382)) (q (w 0x1da403482c48637 0x10f419382f70636 0x232c0d187bf0382 0xbdc4658c668637) (w 0xc4c15187d085ef 0x2d8417b81d7054e 0x10f42fc85eb0ed2 0x1efc0f481c10876)))))))) (q (q (q (q (q (q (q (w 0xd9c47c41e98346 0x126c18d81e90012 0x1efc0e0843900aa 0x2e43e840558346) (w 0x1f4205cc0550f86 0x10ac081846d09c2 0x1efc0e084390f82 0x2e402a87c30346)) (q (w 0x141c1e8863e80ab 0x1aec3dc40b98996 0x8c1ae405580aa 0x7062b788248347) (w 0x16720f4c3d31259 0x2f244ce40238046 0x5b461d4005800a 0x284445c42a385e6))) (q (q (w 0xbde436865f07e2 0x26cc13688830289 0x9a613483a4828b 0x25c2080c1010029) (w 0x35440f426d89d6 0x13bc482431b905e 0xcd6438833486cf 0x220c00884f702e5)) (q (w 0x2ac0598083083a 0x19404680a3051a 0x122c34f40ab8246 0x1b404082a28167) (w 0x5bc201816a851b 0xa8e154805482df 0x100e3bd8bcb103d 0x10ae3b5802f0ed9)))) (q (q (q (w 0x1ea244c0dd124d 0x190202bc1e100ae 0x124408f897705ae 0x126c456407b8c36) (w 0x13ae60388b8823f 0xbb4188821b0529 0x91e1238b7a8a43 0x209a243c641090d)) (q (w 0x135441144d189a2 0x2ce30d80b28b03 0xf1a2cec89f08a1 0xb8432943c78996) (w 0x17ce24b8a9a8bd7 0x2ec2303c52718bd 0x243a305c29101a6 0x187e19384fd0cda))) (q (q (w 0x18444ad86070029 0x192a303c5270bfe 0x101447b45a18b42 0xe5c2db85630802) (w 0x32c06682c702a6 0xa0429387670c22 0x31c15c861f093e 0x16fc1dc85a08197)) (q (w 0x17ec31a8209040a 0x1d9c06386110196 0x17fc15c82810a4e 0x16fc1cb88fc8197) (w 0x5406583c1077a 0x149c2ff8611075a 0x32e30f84970c3e 0x1e9402a81ed0ec1))))) (q (q (q (q (w 0x127c63584970636 0x17fc30f80cb094e 0x125c57340cb818e 0xda423b802b0452) (w 0x33629380cb0bfe 0x33400a85f30451 0xae429383ad0196 0x54e1528412819b)) (q (w 0x31c06682b91571 0x1e02065c0cb0a4e 0x6dc51c82810882 0x32c63040cd8a4e) (w 0x124c3d440cb856a 0x1e941748bea8503 0xaec2be87610f3e 0xcc0d58055056a))) (q (q (w 0x31c559822b0386 0x124c18240338bd2 0x165c00687a90cca 0x31c559822b0386) (w 0xce019838b0bd2 0x157c2df828102a5 0x149c30880330ac6 0x25e410185a08067)) (q (w 0x25cc1c5800d03ba 0x17fc30882a1054a 0x69c12480c70a4e 0x149c308824906da) (w 0x25e4185400d8066 0x151432580cd0406 0x33606385270bfe 0x16842df820312f1)))) (q (q (q (w 0x3341ee87a90cca 0x12f4140890f0826 0x17fc3088033001a 0x3606580c70a4e) (w 0xce02b819d0161 0x181c2fd84450016 0x2aec14f83c1080a 0x4542db8a8104fe)) (q (w 0x80c102822512f2 0x184433285250b42 0x31c15d85270bfe 0x4b4336400b921e) (w 0xf7400540579046 0x2a0420280328017 0xdc10181150b6e 0x87c2a2864b0446))) (q (q (w 0x149c2ff80570016 0x31c15a82bb121e 0x17fc5c188fc8017 0x8ac0e1802b0a4e) (w 0xce2f480c71566 0xde09686651045 0x110c3c084b91651 0xe041ca834d0026)) (q (w 0xa7c02b836106d2 0x2c2b0855f03c2 0xaec48780370066 0xad406385270c22) (w 0xae4065800d05fa 0x25f41ef80148017 0xce5338276801b 0xde56b84ab0029)))))) (q (q (q (q (q (w 0x1eac17489f50f6d 0x15e00582b9188e 0x15c058c2af00a9 0x15c2fe857c80af) (w 0x2b3c124810080af 0x19b429c40cb984e 0xe643da81ed0f4a 0xae43b0879f0f4e)) (q (w 0x15415a82bb00ae 0xe1414140cd855e 0xae43b04101892e 0x49444d41158576) (w 0x17d40804153892e 0x2e066800b02a6 0x2c21c848d0195 0x14e43d2400b819a))) (q (q (w 0x19b43cf87b503da 0xad402a81150016 0x1ea402b82b9055e 0x1c6a005c2b900ae) (w 0x2dec06a405792ba 0x136c2f640cb8052 0x10e42468458819b 0xb6c27541018c02)) (q (w 0x54e08989fa822b 0x6762c289671275 0x7120d3c04f132d 0xb20eec50b095a) (w 0x106c4ed421f9326 0x2d841c942238842 0xe92112c4210836 0xb0a027c389009e)))) (q (q (q (w 0x16240ba40118022 0x46009801082eb 0x1f62009c6290a39 0x1e9a115c7d70052) (w 0x16ac38c427f892e 0xa0e0f688108503 0xd2a14fc4f71745 0x116456684bf0192)) (q (w 0xa963328afe8543 0xb0e58a82ad0021 0xea4112c43d0449 0xb1e1b285990efe) (w 0xbf62c481af158d 0x146421084ed17f5 0xc1616584910a3e 0x18bc302803508b9))) (q (q (w 0xc2e1de8b68806b 0xbfc13d831d1281 0xbfe245847284f7 0x2fec38d814302dd) (w 0x4ec456806f00ce 0x7320b7c0f30942 0x16645fd431d8812 0x1ecc55084210836)) (q (w 0x54e1bf81528697 0x1c6a1a6c53308a9 0x17940338147019e 0x1e2c09d8bfb0bc6) (w 0x1e64079810d06be 0xa82033c4a101ea 0x2fec31784f71152 0x10e42458b0913a6))))) (q (q (q (q (w 0x1ed40f586050f4e 0x65c03340cf8f4a 0xc4c088816e81eb 0xf040a9895910da) (w 0x12843db819701ea 0x136418f82cc81eb 0x1eb455689710b4a 0x1ecc3db861b0d42)) (q (w 0x2b5c38d410d856a 0x1d043d6895d18a2 0x4344ac8b0b152a 0x1edc07a87610c46) (w 0x4463e582f8821b 0x1b407d80810dc6 0x27444ae8c510e36 0x2c2c54a87410f5a))) (q (q (w 0x1d84086848b12b2 0x3d63db832701ea 0xe2405d81e110c1 0x77c3d440bb8c32) (w 0x139c5d7410d81ea 0x25d444e8a4b073a 0x9842d187ab1542 0x15c15483890176)) (q (w 0x111c3d787a1063e 0x43407a86230c6e 0x15e3db82b50f66 0x145a05dcbaf0739) (w 0x166424d877f044a 0x292c05d87ab021b 0x169426c84e709ca 0x15c3d68aad12e2)))) (q (q (q (w 0xc9c3d787a1081a 0x188c15a87b3088e 0x15e07a87a90f6e 0x2b5c38d82ff00f5) (w 0x15c3d3843914b2 0x15e07a87a90936 0x166c38d80ed0385 0xea42a188fd0056)) (q (w 0x18241b28aed0a4e 0x1ecc5508aad0696 0x15c06740bb8936 0x33e15a87b3088e) (w 0x7ac3d3848b1621 0x111c15a87b300ae 0x1ed430280cf006e 0x15c0f587a70916))) (q (q (w 0x15e22382b50f66 0x92424384410e35 0x1d0406e8708819f 0x126402d806d0ec2) (w 0xda401687a90746 0x31c02a80cf015e 0xfdc1dc83c1036e 0x12f429385b50802)) (q (w 0x2ab4063c3850c2e 0x1ecc02b87a51542 0x37402a40ed856a 0x5ec09c80f58552) (w 0x1e9402d806d0e82 0x27e4177406d80ae 0x114c1b182190ba2 0x1b7402a80dd17e2))))))) (q (q (q (q (q (q (w 0x243423d86d90552 0xd4c1b489c90f56 0x12643b0806d0746 0xfdc06787a9005a) (w 0xf9405785a30802 0x157c0db83b90782 0xc9c3d787a10b7e 0x1edc02b87a501da)) (q (w 0x442057c3850c36 0x1d040c8808109ee 0x1c3c26c806d1616 0x87a036c5f50ec2) (w 0x1b43d4849105ba 0x2bc2fa8031070a 0x2fec1798b2680db 0x17dc27c81431286))) (q (q (w 0x136458587410322 0x120c24887a90e1e 0x1d841c2861b0492 0x1c6c27b85f50062) (w 0x2bc2fa870f00da 0x1004106406d870a 0x49c088c8db019f 0x17d4387806d03c2)) (q (w 0x1b61c280af0bee 0x175c2ea852f127d 0x1a6429b40af81ba 0x15c3d241278b12) (w 0x141a0b7c44b02a7 0x14d42dd81530892 0x1ea402a829102de 0x1ed42ed81f10552)))) (q (q (q (w 0x294c33089f5059e 0x130428787b70c56 0x16b42d585bb0a0e 0x1edc2b787a10cba) (w 0x1cb20b7c2b50f66 0x64631586290cae 0x5640a180890e35 0x1b241f2867d0076)) (q (w 0x6442e58a031172 0x34406b815f02b6 0xa3c14885330362 0x16242c387af0f42) (w 0xc1c31586290ba6 0x142c0bb87b502de 0xad43d987b70ade 0x16b450185ca8113))) (q (q (w 0xc9c3d7808903fe 0x15bc0b7862b0b12 0x22615a87b30f6e 0x34406e818d0ec1) (w 0x1d0437082ef0522 0x18ac0448417136a 0x1e840b785d30c52 0x16243db83270f5e)) (q (w 0x2263da84470452 0x1ed404485710f51 0x2262c281530b06 0x4740e681470f95) (w 0x6240b9814502e2 0x270c1f18bfa81af 0x132452580728287 0xf2c20b8ac880e7))))) (q (q (q (q (w 0x270c0a18bfb0e82 0xdfc3d280730f6a 0x25642e785d500ae 0x1eac2aa84dd09c6) (w 0x1eb43c485a504da 0x1ce3db83730f42 0x1ecc02b83850539 0xfba039c073056a)) (q (w 0x105c5e3414381ba 0x247c29f4145936a 0x2c3d941539542 0x170c0a9415b8f5a) (w 0x54e0be800b0f66 0x1c6c07f843d0b3d 0xd9451488fd0b66 0x30da07fc60d0a4e))) (q (q (w 0xd1409c8a090042 0x153438280050cee 0x307c54840058b0a 0x6ac02a858305d2) (w 0x182457680ff0a86 0x143d5852706ca 0x1d040a980530f4a 0x5f420884170816)) (q (w 0x102431b87af0f42 0x1600587b30a9e 0x1eac30485271609 0xdea07fc5830b0a) (w 0x3f402a415387ca 0x5be3cf82e901fb 0x13240b8c2af126d 0x31343da87a5056a)))) (q (q (q (w 0x6341af8100831b 0x64624f88ac8203 0x1f2c0e6419781fa 0x1e8433b805f0e82) (w 0x2140c380ac8363 0x142c204809d0e82 0x1e8412b81b11776 0xec1de83cb0f5e)) (q (w 0x5f419c805b020a 0x4e415a879f05d2 0x3ec075871b0266 0x1e7c0be819101a2) (w 0x3cc0c8409d856a 0x65c3d3809d0ec2 0x1d8204ec1010f6a 0x132415a82bb02e2))) (q (q (w 0x2740c640eb8f6a 0x32e06587a6813b 0x154080c2e912a9 0x1e7c3da84c901e2) (w 0x3c647080d1056a 0x5c61fd84f717f5 0x2ada091c123156d 0x2fec27c847f071a)) (q (w 0x7b402a8123166a 0x3c43b0809d0f6a 0x48e30982b50f3e 0x10e430981710a75) (w 0x48c3d2809d024a 0x14441e3897e8247 0x3f45a58b9b062a 0x1e9c06587a50f6e)))))) (q (q (q (q (q (w 0x34400587ad0f42 0x32e15a879f02fa 0x32c232827f0245 0x32e3da80f10ec2) (w 0x2cd45fd864113f5 0x125c309812501e3 0x13e45fd4123813a 0x1eac2b4819c82e3)) (q (w 0x1eb424f845b06ca 0x13243d280cb0016 0xba4058418d8f6a 0x1ed40c682b50f3e) (w 0x1cac54e87aa831b 0x3ac15a879f0f4a 0x1ed40c680cb013a 0x247c02a409d8162))) (q (q (w 0x27fc2e540cb855e 0x27d430540eb8b5a 0x188c16d82e504e6 0x64662c8336831b) (w 0x65e42d80071031 0xb9c35b809f0521 0xaac5c881cf00aa 0x1ddc46285d3062e)) (q (w 0x2894168856d12e2 0x6c419084d08363 0xe840cb82b10456 0x1c14c80290c6e) (w 0x1b1c0f241b788ca 0x240434681348387 0x1a4c0fe80d1102a 0x109c03b819312de)))) (q (q (q (w 0x11a42e986210e96 0xe840538875108a 0x139400380290c6e 0x16943fa8af917e6) (w 0x119427085810ada 0x15b42d281c2839f 0x78610d89988387 0xcac0c883d11331)) (q (w 0x3043058afd0652 0x70c0a585570bae 0x2fcc02a81cf062e 0x2be427384e50556) (w 0x65c2d2856d036e 0xc8440b86370742 0x52e00380290252 0x15ac1818af91721))) (q (q (w 0x2e445d4860a8387 0xca44cc41cf95f2 0x70c3f5856d039e 0x70e40c8317062a) (w 0xf440e78329111d 0x25d42738afd0a1e 0x73e18b83150ada 0x70c0e781b10589)) (q (w 0xa1419381290c3a 0x1c120d8c8190fd6 0x144c33b89750b1e 0x154420183ed06ee) (w 0x4ac098846d08de 0xa542ec827501b2 0x4a427d821b051e 0xa2417388190fd6))))) (q (q (q (q (w 0x2a441098c1e8253 0x70e17384fb0672 0x163c5f38181076d 0xa2444789750252) (w 0x63c19c8817131e 0xb9c14288190fd6 0x26c27e881104be 0x52c3d2409b8af6)) (q (w 0x204427e888d0856 0xd4407441299042 0x1f5c24881288297 0x4a6332881d0cce) (w 0x310c34980830295 0x146a0a5c193064a 0x109420f41298252 0x63e07482308303))) (q (q (w 0x4841f0822f0021 0x23421380a30296 0x64c02a830d031e 0x109c0c981288297) (w 0x6dc0f882c48253 0x204444684a3103a 0x4a426c84f31042 0x4a627e814b050a)) (q (w 0x205c4c781b11189 0x52e142876b025a 0x39607281610c65 0x89a04dc09b0295) (w 0x39404d805501d2 0x4404284d906a2 0x13cc408819302d2 0x207433387d71042)))) (q (q (q (w 0x13bc0c08bb70cca 0x64c0948adb0252 0x39607c80548137 0x152074c60d00a9) (w 0x9e402a40f98556 0x52e0dd80548253 0x1520b0c30d00a9 0x281402a418184fa)) (q (w 0x64e4ea8054831f 0x4b20d8c2850731 0xa1403a412d850a 0x1e6142807880eb) (w 0x1520dbc2bd00a9 0x239c480405584f6 0x176449f41bb86ae 0x7600e801b08a6))) (q (q (w 0x2f621b80bd01c5 0x38e40e800b102d 0x2ecc105862d0229 0x15bc2c886230b0a) (w 0x37c4ec8294822b 0x48408d8734839f 0xb244ff8c0a8237 0xc445d985c71802)) (q (w 0x188c525889d114e 0x38c014882683cb 0x82e20d834081c7 0x147a106c49114c5) (w 0xb2c24889871302 0x86627087768427 0x722112cad7095d 0x2cac38241c9842e))))))))) (q (q (q (q (q (q (q (q (w 0x89e06c812b0cee 0x119426a81f10371 0x20f41c8882e845f 0xe440dc4231903e) (w 0x204a124c1f10fae 0x92441182618166 0xac40f582498462 0x8be124822f0fce)) (q (w 0x1ea206ac02901a9 0x9260a482b103e2 0x17e459f85dd03c5 0xd3c1118393070a) (w 0x2eac59c847f0902 0x4942488b13090a 0x8ac3ed84f30c36 0x8bc22381490492))) (q (q (w 0x78e1898233062e 0x8143ac89c513d1 0x88e51888b8840b 0x404174857f0611) (w 0x5545bf422b8992 0x10f421d878282ab 0x441f18668845f 0x126c2cc833102d2)) (q (w 0x5f40bc883b0eb2 0x5dc44087790fca 0x2b5c25587fe82d3 0x82c24d83650c12) (w 0x5aa124c83b0b32 0x8140a388830242 0x23405180650022 0x5ec3ac816902ee)))) (q (q (q (w 0x28e44087790492 0x3600a828d0019 0x194051841d029d 0x1d640b48177001a) (w 0x22043bc824902f6 0x243ca400d82ce 0x1c43d94009801e 0x3c4ae8806801f)) (q (w 0x52c47940098012 0xd9407e8b1b0f66 0xdd44b5846a801f 0x2b4a051c4df0b4e) (w 0x1ecc00788630962 0x23cc1b28b1b01a2 0xe440340fd8356 0xba414a80d102ce))) (q (q (w 0x218c0078c710fca 0x247a01cc0fd0f66 0x219433e83331862 0x1f94174829501b2) (w 0x201401c803b0562 0x1de40cd87b310ae 0x3c43180fd1102 0x5543264039801a)) (q (w 0xe0c25d8be9045e 0x14ac0e98095064a 0x24304866f1252 0x75c01c824909fa) (w 0x6423281030562 0x201c4408779001a 0x263d9801702ce 0x26004866b1059))))) (q (q (q (q (w 0x6627085a516d9 0x2144081809590ca 0x924335882d0362 0xe400788810ef2) (w 0x4404b81fc81fb 0x165c09f818902e6 0x2e7c3c886210626 0x219427085a512e2)) (q (w 0x21441248609060e 0x1de401c800f0362 0x3f4335882d1102 0x6c404a8850812f) (w 0x924335882d0072 0x2564408779001e 0x19f407ec27710c9 0x1f9404a8107020a))) (q (q (w 0x3442b8805012e 0x3c335882d0012 0x1f9204ac8810ef2 0x19f4006885701fa) (w 0xb444028009086a 0xe400781b110a2 0x19ac416809509b2 0x2663888810ef2)) (q (w 0x7aa006c0570f3d 0x1c640f2400f81aa 0x22744ba84e7155a 0x153c00787a10f5e) (w 0x29ec2d28315062e 0x62c2524095801e 0x30dc1b287aa812f 0x63c22d81ab06a6)))) (q (q (q (w 0x247c16f816f01d2 0x3c3b0817906de 0x15c04b40fd8f3e 0xe443d380070c3a) (w 0xd2c1b28050812f 0x1c30e80bb1542 0x3a2028c3910f4e 0xd4c3d5845d1322)) (q (w 0x47c22d85e1045e 0x1eb205dc0570f3e 0x145407f84d9152a 0x18743db86690622) (w 0x14405d816f000e 0x1e9c0078057012e 0x3cc07e40e98722 0x3a421387410e1a))) (q (q (w 0x25c02b879f0176 0xe443d3800f00a2 0x25e30487aa80a3 0x2cea028c49b00a1) (w 0x1e7c5d08a250986 0x1e843d783f500ae 0x1ea427080b90952 0x15e007862300a2)) (q (w 0x25428580050f59 0x3400784e102fa 0x138402b8471020e 0x163db80510f52) (w 0x3dc3d540579382 0x1d843d78a5b0116 0x245c26180b9000a 0x12a402b862305d2)))))) (q (q (q (q (q (w 0x1e8400780510f52 0x3c1f28066801f 0x6143db8959001a 0x3cc02887a908ca) (w 0x88a002c0050ec2 0x132c2618217146a 0x2a440be83cf0672 0x3e31182e9122e)) (q (w 0x1443d487b7001a 0x5c202bc7af0f42 0x28dc04b406789ee 0xa4401080bd08ba) (w 0x2b941398acb0c86 0x188c21c844705ca 0x3cc00287a7091e 0x22e3db80570ec2))) (q (q (w 0x22744bd80310f59 0xc442c9872309b2 0x130c265808b0f42 0x10e422e86090f56) (w 0x1443d487b701e6 0x1e9c02b8761091e 0xba40064031800a 0x190a018c031001b)) (q (w 0x1edc3118031001a 0x140c987a6801b 0x22a45a7400d801a 0x2c1c4e98acd00ce) (w 0x343da86050916 0x1600287a70872 0x19c008803508f9 0x10e45838a7511a2)))) (q (q (q (w 0x143d98613091a 0x48c1c887a8801b 0x3600287b3001a 0x1e7c48f80870e19) (w 0x143d9849d056a 0x5e404387408063 0xad43cf80b10062 0x1d8400287b3093a)) (q (w 0x14615d87b28063 0x15f2018c031000a 0x1ecc24e8031054a 0x20c0564031800a) (w 0x1940c387cb0496 0x4fc55a8c4b0e82 0x2b5c4ac82b50f3e 0x274006849f006e))) (q (q (w 0x1ecc30080310f52 0x1e40584031800a 0x15e00287b306ca 0x8643318bf313d5) (w 0x1edc2b485a505fa 0x18043d780370076 0x343d382b50f3e 0xc426c800b0f5a)) (q (w 0x1ecc02b87ab093e 0x143d980b1000a 0x127c3328b24801b 0xc2c10580050f66) (w 0x15c00687a90cca 0x3600287b30c02 0x2c3d68a950f6d 0x343da803109b2))))) (q (q (q (q (w 0xdea002c0050f66 0x17143c78411022e 0x306a006c56d0b4a 0x7c43d4800d0b06) (w 0x25c413686210096 0xad43d9856d0eee 0x4a2006c7a10f5e 0x12c22f8b910182)) (q (w 0x72c11e85d30626 0x28944b8866304da 0x16943d7856d0eee 0x1ecc13f84568063) (w 0xc4c4b885cf0062 0x1e9c2d28663024a 0xa3c10d85c68097 0xcfa02bc2e704be))) (q (q (w 0x2354328406585c2 0x165c1b085ef0a8e 0x37409280f1078a 0x1ecc30984970162) (w 0x180c006879f0062 0x2a5406a87a70f6a 0x1ecc62680050f4a 0x180c006879f0062)) (q (w 0x2a5406a87b50f4e 0x3c2006c0050f4a 0x1eda033c4990226 0xc5c427400d801a) (w 0x204072815e80f3 0x1415f87a48117 0x140368228812b 0x12f42d1889c80db)))) (q (q (q (w 0x25e03687b50f6e 0x132448985b90cb9 0x1e9c14e802f0f52 0x1b43da8623012e) (w 0x1e9400587b30f6e 0x3845c4406d800a 0x1ea404a822b038e 0x1e9c06a842d005e)) (q (w 0x143d2800b0f66 0x2c33740978f3e 0x11e425e824d0a56 0x343d6806d012e) (w 0x1c6c1b0807a815b 0x82c10f81a7073e 0x185c29382dd0922 0xf6c214407b870a))) (q (q (w 0xe943e583f70056 0x69a058c369005a 0x2c438d804f07b2 0x12f430b852712ee) (w 0x1ed2027c07b070a 0x12643b08095015a 0x1ec3d4879f009e 0x343d6806d012e)) (q (w 0x1b404b838505e2 0x1e92006c00d0f5a 0x1222027c005018e 0xb02036c0dd029a) (w 0x8fc3ab407b8b4a 0x119a04ac5a501d6 0x62c3cf8b1502b2 0xf9441582631626))))))) (q (q (q (q (q (q (w 0x136424880870e82 0x12b43d4851d001a 0x1e843d784c9099a 0x143d28465001a) (w 0xacc55e8760812f 0x1ec43cf85d50546 0x2b600287a5062e 0xc4c26c861b0599)) (q (w 0x1b2453387a90922 0x292c53d82c9015a 0x8743d087af0b4a 0x25c48986230c86) (w 0x25e02787ad001a 0x124423e837300f5 0x19441c785e70be2 0x2a1c3ab407b864e))) (q (q (w 0x1b0432f80a70df2 0xa2419483e9014f 0x160c4cc85c51156 0x13643d78bf300f6) (w 0x169416f861d08ca 0x29e52780a680f7 0x2c64ff82350ead 0x2c405382c903fd)) (q (w 0x26642e2821507d2 0x2ee2d284650f5e 0x1cbc26380ad03fd 0x1ea416484dd09c6) (w 0x193c31086670cbe 0x2ec2c1821d0ca2 0xb7c2d2807b0f3e 0x3429487a10f5e)))) (q (q (q (w 0x13c3d680050f4a 0x1ee04b87b50c06 0x118437c878507a9 0x1d82056c6c10d96) (w 0x1e9415182b30ca6 0x10344b240bb800a 0x102420b87a9017b 0x1b3c4cc85c504ca)) (q (w 0x1e7c05d86c1015a 0x143d285a50f42 0x299a060c7af08ca 0x171424887a90822) (w 0x2584056861b059a 0x29c18980c117e6 0x119426c87a10f5e 0x29e2d280050f4a))) (q (q (w 0x118438680bb0f3d 0x20ac3d485c50af6 0x29c1d584e307d2 0x304441540a78b4a) (w 0x68c22840ad87d2 0x1bb437885d5089e 0x3062d284ff14d2 0x1ea44b283e70179)) (q (w 0x85c44784090182 0x11943d087af0b1e 0x143d285a5015a 0x1ea420880c0818f) (w 0x17141448409017a 0x1e843d780ad018e 0x169400287a508ca 0x12d40f1865e815b))))) (q (q (q (q (w 0x26641e8872f0182 0x29c04a80b107d2 0x1e843d785a5015a 0x1ec00287a508ca) (w 0x13c3d6800d0a52 0x13e0278aad012e 0x3426c85f503f5 0x1ecc309846504fe)) (q (w 0x13640fd407b809e 0x184c232827f001a 0xbd204bc04f0f66 0x17fc5e281f50056) (w 0xac5c140a786d2 0x19e405385490c82 0x10fc553834f06d2 0x9fc03d80970882))) (q (q (w 0x136402787b30bfe 0xae3db8465001a 0x3401789570f51 0x143d2802b0f4e) (w 0x32a028c051009f 0x21c3a0826302f2 0x1ee15a879f0946 0x35426c80510ec2)) (q (w 0x1ecc04e87a90f4a 0x1e9c0028229009e 0x1d72006c00d0056 0xae2d285d116ee) (w 0x4ec24a839b12c9 0x66424c8ab10226 0xf0c3da404f9626 0x6940ea88cc80a3)))) (q (q (q (w 0xe14383811300ce 0x6da033c4990c2e 0x1e3c018879f0112 0x1e2423d86ed09c6) (w 0x11943d087af0b4a 0x18543d687ab0a46 0x13c3d4800d00ce 0x2a6453b40318f66)) (q (w 0x1264006800507fa 0xc601887b6809f 0x1e22027c613009d 0x13c00687ab06e6) (w 0x1eb424c811300de 0x61401887b70016 0x90c164850e8063 0xce42e685cb1056))) (q (q (w 0x13e0be850b040e 0x98c0e680b70d09 0x51402782570e1a 0x4e419a803f0982) (w 0x3740578bd90442 0x343d587a10f5e 0x13e0be80050f4a 0x142c2e283f10dad)) (q (w 0x130403081450d0e 0x4e419a803f068a 0x22f2033c9ed0266 0x34406e818702c2) (w 0x1eac5e880670e82 0x1874337800d1542 0xc43b0832709fa 0x1ebc3d080050f4a)))))) (q (q (q (q (q (w 0x19bc0b0864e80df 0x25e19384fd0c3a 0x1ebc02780330db5 0x143d289ed0f42) (w 0x1bc2c18096809f 0x1edc0068aa1009e 0x1e9402880310ec2 0x1edc00687ab000a)) (q (w 0x1e843d7810e809f 0x15a429180050f4a 0x1eb42d2800d0f56 0x119402787b30016) (w 0x224151404f8f6e 0x18ac45c8a030b8e 0x1ebc285865d0816 0x49c4f689cb0f42))) (q (q (w 0x143d2800d0f56 0x1f2c04981cc80a3 0x1be12b825b0e82 0x24e52782c90175) (w 0x1e943d781430545 0x270c0374097800a 0x132427f87b50b96 0x138c04988b9012e)) (q (w 0x1ebc093805109b2 0x1cc00687ab0f42 0x3b44f687b71396 0x143d2804f0f3e) (w 0x176a028c0310ec2 0x4e4139803f135a 0xa8c06e8bd90442 0x1e9400687ab0f5e)))) (q (q (q (w 0x2940b64093800a 0x6043a0831d01ae 0x6bc441855d0b9a 0x93c28782110392) (w 0x136432a80931172 0x16ac2d6800d0f56 0x1e844f687af00a2 0x13c3cf80ed1396)) (q (w 0x1d8400287a50f6e 0x113403340938062 0x142428585bb0a6a 0x1ebc02880931246) (w 0x3b400687ab0f42 0xc43b080050f4a 0xa8a028c04f0f3e 0x13c3cf8051015e))) (q (q (w 0x343d580310ec2 0x992027c0050f4a 0x172c2e2806f0b12 0x136453385030da2) (w 0x1cc0bd87a10f5e 0x29fc3da89c308f6 0x1edc0be879f01da 0x1d84027800d0f56)) (q (w 0x6040e640518062 0x172c2e282570112 0x29fc3da89c30f96 0x5ec3a0800d0f56) (w 0x3b4028865d0b9e 0x1d84027817d0f3e 0x1672033c7b70062 0x144033850501ea))))) (q (q (q (q (w 0x1e7c00287a50f6e 0xc43b0804f02fa 0x26cc318805480a3 0xf2202ac181063a) (w 0x374244811914a6 0x16ec48987b500aa 0x5ec3a087af0a0a 0x5f43cf80050f4a)) (q (w 0x16b40188761009e 0x99202ac7b700a2 0x22429b85cd035e 0x1e9400687ab015e) (w 0x1c6a033c79f000a 0xc1c03381810116 0x13243cb87b50da6 0x1e843d780550a0e))) (q (q (w 0x5dc0bd87410156 0x1e7c00287a501da 0xc43b0804f02fa 0x1edc02885ad0b56) (w 0x5b406481cc80ab 0x2fec042815f02ba 0x1ed418389c30f96 0x195428089a112be)) (q (w 0x1442d1805509b2 0x1e7c3a080ed00e6 0x13c0bb817d02f6 0xc43b0800d0f56) (w 0x82c05e404f8f6e 0x7942d287ad05ba 0xc1433387b50b0a 0x1ebc193819f01da)))) (q (q (q (w 0x1edc00687ab0f42 0x56a028c04f0f52 0x343d58aa10ad2 0x10240bc819080ab) (w 0x21c28b87410e1a 0x2592033c18b09b2 0x1eb416e806f8416 0x1540c580670096)) (q (w 0x1ea424880510f3e 0xc43b087b7009e 0x37c0dd403188ca 0x1ecc26c807a8097) (w 0xc43d380d5005e 0x352027c0050f4a 0x1eb402787b7152a 0x1e9401787b30016))) (q (q (w 0x313401887a7000a 0xc43d3802f0f66 0xa72005c0050f4a 0x1ea404e87b31542) (w 0x3401882290016 0xad44324005800a 0x20c40148821000e 0xc5c57e400b83a2)) (q (w 0x29ec54a8a4b17e6 0x3631189210b4a 0x12018c0f90009 0x132449c404f83b2) (w 0x2084014883080a3 0x15615c80048053 0x19e085800300c1 0x12039cbc10009)))))))) (q (q (q (q (q (q (w 0x24423407b83b6 0x14e2b68052810f 0xa7a044c2c9149d 0xd4320408b89f2) (w 0xd61c384391612 0x4a049c1e31421 0x126c255401387a2 0x23445d8004812f)) (q (w 0x2760f78004811b 0x12052c3d70a19 0x3541d040a78646 0x2b606a81968157) (w 0x38a05bc1250235 0x13cc04540bb89a2 0x1d62bc80748117 0x260a05ec94901a9))) (q (q (w 0x180c58f40c18936 0x8e1a18022818f 0xa02058c23b0161 0x188c1e740c98b5a) (w 0x35e12380d48197 0xfca00ec0db0039 0x9ac00240db8a46 0x386158800481bf)) (q (w 0x12071c2670009 0x18c002407780ee 0x1a6034800480c7 0x12072c2b70009) (w 0x1c400240e9837a 0x1c62b982f6800b 0x3b630c804f0ac5 0xa4a078c521080d)))) (q (q (q (w 0x3ce06c81350036 0x3d623a81bf101d 0xd7207bc5d915f5 0x256a07cc45307a6) (w 0x23f400a83bd0412 0x1824576836501d2 0x149c23c85610636 0x3f623a86190a82)) (q (w 0x203a07fc95d0029 0x1045e540fd81fa 0x3d407e410f8ebe 0x1654218867c81eb) (w 0x246048872881fb 0x138c27f80eb1171 0x892089c6230996 0x10e424588c714b2))) (q (q (w 0x48e27988108237 0x49e3bd80070ed5 0x119409680070175 0x8601081b28177) (w 0xfdc0d3802d0029 0x185c25e85270b6a 0x12409a402d870a 0x2dcc40941298086)) (q (w 0x236a09dc0d101ba 0x23c203dc38900f6 0x9a2074c52701d2 0xb9419f4143870a) (w 0x51e0278540828b 0x1f5a0a5c4e105a1 0x13d4008414d83e2 0x126c28c414f8ace))))) (q (q (q (q (w 0x132c31e81e682ab 0x2df44f2415b8986 0x114422984c7004a 0xa441b5820082bb) (w 0xdec5ac415f828a 0x28f206dc52301b6 0x316c0ae416186aa 0x5ae027856482d3)) (q (w 0x520b6c0dd00a1 0x2d2002c069000a 0x20e0c3808301be 0x2b2c0a285850041) (w 0x96435a86cb05c6 0x5f405483bf0386 0x3843eb402185d2 0x37e29383c4816b))) (q (q (w 0x146264834d00a1 0x14320b7c2e513f9 0x2e34331417183ba 0x2240ff41738cba) (w 0x60602a88648113 0x9da0c2c17d0a15 0x1194035840b0e02 0xcc0c24189900a)) (q (w 0x130402a88050312 0x604232806b098e 0x3943bc418182fa 0x23fa0c0c18100aa) (w 0x26c414a871f004a 0x60408d881c830b 0x18c046418180aa 0x3b42fb845e80c7)))) (q (q (q (w 0x15a4043408d809e 0x296407f408790a2 0x62621c848b15ae 0x60443184c9103a) (w 0x54441a418180aa 0x62c4e182c282a3 0x60441d818f89e6 0x214008419380aa)) (q (w 0x20ec2488192810b 0x84a0c9c0550302 0x19a40c0883b0316 0x60619380550326) (w 0x10fc16b85e706cd 0x65e0718c3a8327 0x1f920ccc25b0b95 0x1540c0819f81c2))) (q (q (w 0x68e2d683ba8303 0x1b120c9c19300dd 0x211a0d2c2e505da 0x46c0048863153a) (w 0x42a08dc7e50302 0x9dc01f867f1476 0x3740be813917b2 0x119408d881d10ca)) (q (w 0x3843f288570302 0x5208dc83b0ef2 0xb5c00841a795ae 0x420d8c491090a) (w 0x12440c741b786ce 0x218a0ddc11b031f 0x67c0c081bb0202 0x46c1c8881d01ba)))))) (q (q (w 0x83a080c0e50ef2 0x46e0cb82fb02ae 0x14d2080c0550201 0x55e0e283d707a6) (w 0x404416830110c9 0x215c40281568303 0x148c080882d01aa 0x65e1ba878882af)) (q (w 0x21940cb818102ad 0x244238101105a 0x21c080886305aa 0x218c09682d510a2) (w 0x22720abc101105a 0xc0c5ab09ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1196169),(3,139102516093015),(4,136354811519096),(5,139103321989246),(6,314474552821527721604446437441),(7,314474552821496176064613228569),(8,14631420108),(9,21103989439369757278445521596268003394),(10,9798992004),(12,572013784035155990),(14,382835107062423557),(15,1315106069726666765),(16,309517049934625056153391243289),(17,32039855012066195602448405),(20,139102583947390),(21,74356907868083282623914067),(22,1040457422501240978),(23,123703179010133),(24,52),(25,2576128492272046993798201755476000),(26,9335052419175995318471),(27,134154915848326),(28,1135043460908884088),(37,55531041890309),(39,1892519),(40,4612140935321770827796),(41,66527366406229),(42,249),(43,4058752106315032969261),(49,108861718667399),(50,35738087759892),(51,84030084731409859696730118),(52,1122439),(53,876630),(54,4612176957519572533273),(55,123709689618592),(56,21104030036376312076124459336202666028),(57,15973802213),(58,105561505751093),(59,1187977),(60,69825297129519),(61,15973802119),(63,663550369790256805917331881988),(65,114360820310152),(66,119860593041549),(67,1117019165720248425),(68,314474250737655756293862178860),(69,122609976574048),(70,127008023036094),(71,32040223829836485148057604),(72,999903582626201745),(73,4686031508154350305327),(74,572014334193565743),(75,134155519828115),(76,549707644132965457773498335366),(77,1139534415011127380),(78,96768164659336),(79,14499438108649850052614),(81,468430992605634639),(82,490945691066671136),(83,127002116628567),(84,436884902009765913),(85,68177841807427),(86,68177841971287),(87,454917993894682649),(88,572014334193311791),(89,16980304085),(90,14227767360),(91,10134519894),(92,563017030140936269),(93,9334737114967692730421),(94,436896998315434009),(96,1153045213960839328),(99,1139537714687279268),(100,38388006958742391747002426),(101,572025876515356719),(102,53332421566486),(103,16040845503),(106,8322211925),(107,572010484829167641),(109,54172004156271720790790975113199353881),(111,139103724937421),(112,193),(113,11879702673),(114,153),(115,3911029531088892821543),(116,127008962683013),(117,572024229865324591),(118,15503999174),(119,122060220498065),(120,2576175536712479175697799565393940),(121,238718269719232517),(122,1134998373884960873),(123,30226281675577079130800132),(124,97926681156481205154250756),(126,122407133819733020384477188),(127,14295285892),(128,14429388853),(132,14905541237436584566837),(134,1031448024625881248),(135,299612623073542241224168251399),(136,1040454122758201510),(137,172884213733463817585113272509252885757996),(138,314474553374939049915341881397),(139,809651172998585131979917328450),(140,414377898989232148),(141,76470904491243965357588616),(143,123709353992340),(145,1013432525932642388),(147,5608368711287790272536),(148,39034340671495),(150,1139537709519003701),(157,69219268282609242130817045),(159,139103120875733),(161,1040450275608535176),(162,68723436593172),(163,15504023750),(164,16912449600),(165,4685936918815997894663),(166,1139534415010627648),(167,9445746398265492471968),(168,139103656788064),(169,1468287283748200454),(170,1153045214564884640),(171,9150269675881072664629),(172,113263389139078),(173,20771297059783058263214789185864417324),(174,2028481146425487631770130080636948),(175,20937876497287605657161592192580812820),(176,468429893161099341),(177,436884902144081945),(178,52232909922324),(179,15369674899),(180,2129893194443745983889866337067028),(181,15973802199),(182,4612172460519162552345),(183,68725651234869),(184,2515281263460686172177734709035040),(185,38387453479834795056046100),(186,468429890006655012),(191,53330676531217),(192,69827377684559),(194,17614096571487847502508596971625095188),(196,1761493),(198,38388006756052918241271814),(199,16980386007),(200,38387232123417757311434784),(201,1013428677843878038),(203,572013784303591503),(204,495453138984493073),(205,29139474259987),(206,65289853238766847010840636),(207,16643981376),(208,4685945929314459148375),(209,2576175538225186111841110736715820),(210,14610384314609596538926),(211,118761551184006),(212,495453140125491217),(216,1108009217821343894),(217,1315106069726666756),(218,562985691710398512),(219,1126023615995297996),(220,9335016377178527531072),(224,1026938370905677910),(225,562985691106353184),(231,46733271146501),(239,15101239429),(240,4686017986905208365093),(241,4686031507602916499503),(242,38388006954238243437871170),(244,68727664648261),(246,4612122914324849532953),(248,16980385985),(249,218259904036963),(251,314474552378742799696000467005),(255,37480611406061045989883948),(256,4649056922773817245740),(259,436884902143983641),(261,15101280465),(262,1040455223410819208),(268,4685941425714831745062),(271,1013429777422925957),(272,31435797993665150559920133),(275,1182071540700742911100902374766373612128714758),(278,1035911485299957784),(279,117112150016204),(280,1134975282261442644),(287,57179973738535),(297,16040706191),(298,1071953480082833553),(302,292766964148019217),(304,1139533865456238676),(310,572014334193680454),(311,1026926276277772352),(315,14905541226988472541216),(321,529902414494705247877689942041),(323,117572721907934708323794988),(325,31435797993673398306627605),(331,4649056923873664516145),(333,3837386693622905561120),(342,123709555335328),(355,1031448024223228040),(361,122106193731505510781788213),(362,1139547059529613432),(364,69827377741871),(365,68727664451629),(366,127008694296791),(373,10847153946333620658246),(381,16980091054),(382,56631627259949),(384,69825901322327),(391,69825498570814),(392,69827377856572),(397,138552828133500),(413,9150598488138068787264),(414,2515281263461055152098503842873376),(428,1459221260487196741),(429,1459212463857246212),(439,35738154639377),(440,1567320846489067604),(444,1468229559387799623),(445,1468220762757849094),(446,1468229558850871302),(456,15101255893),(462,69827377799260),(470,15503999111),(471,119688268305299409180672066),(473,1010196854899879905402200621122),(474,1117016417612955768),(475,15053020595190753755202),(479,123315045764145495862165536),(486,88255274419400942188396548),(501,69827377635407),(506,69827377619015),(508,123709958037649),(511,1040453574210543748),(515,3910998008641085620268),(533,8301998720047989596184),(538,51682885181459),(557,118761551593620),(559,118210252128422),(560,37480722248663321169739820),(561,1130537661385842836),(570,1135033558257049705),(573,495453140394188877),(575,999917878962077846),(580,414377898519330841),(596,572025878663061551),(600,8449491560009778503700),(601,5704802357),(606,130857387729111),(616,1139537163924217958),(618,1139533859148005463),(619,2515291169097210935354792943665196),(632,468430990793498671),(647,32946955232168386186657838),(648,292763115857379348),(654,262472306053458114634320543810),(656,572025875709927444),(662,4501496501875354517541),(664,2150173131189781296628164591108116),(670,15089995133836673368108),(672,127008962560166),(677,98531513050719486512644174),(681,572016533283668015),(690,130857387614374),(699,175654130839355399),(701,15101255825),(704,1139533865389334624),(716,125909182669013),(731,16040706222),(752,125909182619796),(757,382841706414252057),(775,29140346839060),(790,572024230133956655),(803,69825095983126),(809,382838957635182617),(821,15369691349),(824,1751936540138848260),(825,414379000178581529),(827,1787965337157812228),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,15089733919008555704326),(834,2435051291319650533380),(836,3252489),(837,3318025),(839,3285261),(840,3318029),(841,139099899068561),(843,3252503),(846,3350807),(848,15503909077),(851,3318043),(855,3219749),(856,3252517),(860,3252519),(863,3350823),(864,1769972931565568044),(865,2150185501824687082370019671310342),(866,1783483730447679532),(868,1819512527466643500),(869,1842030525603495980),(876,14794766178158820032578),(889,3285317),(890,3318085),(893,3252551),(894,3318087),(896,14942340130748496445506),(897,14647120165776485146642),(898,14610298737421724516418),(901,3318109),(905,544992186539229222),(908,37782953658532082238308398),(911,454899300049461268),(932,1139534415078260870),(955,572014334193680422),(968,76473561164686140237529182),(969,572010484829118496),(984,468430992672546863),(1018,4058752127208572772435),(1021,35738288914449),(1022,262474421489161483201370275844),(1029,125352782274665),(1045,57180980633648),(1052,8275532636549074095612825636020290),(1058,35738288857105),(1070,37480537763218633274179632),(1078,69827377741886),(1081,69825297276990),(1087,563009331411722260),(1096,4612172453920750608409),(1097,10201071640),(1099,1017919075747807296),(1102,69827377872990),(1107,69827377872958),(1108,122060287959175),(1109,572016533283807279),(1110,118761551667348),(1112,1139548161054310509),(1113,96113661366432238636785710),(1114,139104663568468),(1116,262470492037476332793191841836),(1119,9445872510598051668142),(1122,69825901346878),(1123,1139529467276443796),(1129,1026904286045216792),(1133,130857387475110),(1138,69825498669118),(1151,32040223973969267557703684),(1152,454892702778163205),(1160,1012666085185398941849200246788),(1161,69827377856604),(1163,69827377725500),(1169,53332622442513),(1177,67623992074260),(1183,382835108740366361),(1191,127006479278144),(1197,9224480056518695886995),(1198,1745043),(1199,68727664844892),(1200,14905541226988472623148),(1202,123709488234656),(1204,130299510718512),(1206,4058752127208035762198),(1208,69827176489054),(1211,118761685827731),(1212,16040648878),(1215,572025879535558743),(1220,68727664844860),(1223,1035944471051493460),(1240,382843355748802580),(1242,15053020599039849799746),(1244,69826371133531),(1245,1010197459510404199903207759938),(1249,16980336855),(1251,3173137230899041058820),(1253,572010485097603104),(1257,139102651064468),(1259,69825968529475),(1262,3837377674879047172133),(1266,88255274473445787856699396),(1269,314468808911066865745063632902),(1270,53332018831392),(1271,7181500496),(1274,69827377799228),(1279,69827176046639),(1280,4686035998007666155573),(1283,127008492937429),(1288,69827176153135),(1289,468430992672219143),(1293,3837386691975785865248),(1297,8523702366),(1301,1032256),(1312,127008023158934),(1317,563017031013433421),(1326,3837386691973973352455),(1331,122408425186410819356295234),(1332,119688342092277903713206338),(1334,8523395679381877997718),(1335,3984965149814424215629),(1341,69827377815614),(1344,16040730798),(1349,468430992672694351),(1353,138548599619708),(1362,53332488167441),(1375,69825297277007),(1378,2535563671855448907461402672087084),(1381,68723436593188),(1388,1013431976446263441),(1397,1787984030600568836),(1399,129757741752484),(1404,4058752127208035393543),(1412,139102651064525),(1415,1107989973079081011),(1418,1013431976446238880),(1422,1031443076219043987),(1438,69825498636355),(1443,1777731),(1445,4612122903329531928601),(1452,10847153946333888954374),(1465,125908511531156),(1468,572025879065796695),(1472,7896165820435117408342),(1476,563003285440184340),(1491,495453137709432877),(1492,495453140528029734),(1497,572024230133956687),(1498,32644834507263269157642261),(1510,572024229798355023),(1516,382835107532316694),(1524,138001461330070),(1528,382843355748802585),(1529,69826370871355),(1531,126459139006569),(1538,15089828501747556081668),(1539,68726724976693),(1545,53332622827552),(1548,1139548160517439667),(1553,1013431976244936864),(1554,14905446628856040955950),(1555,139102718173331),(1557,3689691126249694732292),(1562,4612181471567244927024),(1564,8191286718314249896081),(1566,144128933447737351),(1569,1564844),(1570,10847153946334090280966),(1576,15503335559),(1578,15033172032),(1582,454899300049502253),(1588,1026943868463816800),(1591,1108012517094178982),(1595,69825901387870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18dc01c89f5108d 0x25820ddc86505d2 0x3741748a7b030a 0x224440e41858e02) (w 0x9cc03841bd8ef2 0x16340f989610bb6 0x1c040c281bd0b0a 0x10b426684c5075e)) (q (w 0x215c40281bb103a 0x40441688650c46 0x6040cf81570ef2 0x404416886502ae) (w 0x13841fc883a80e3 0xdbc3ac88c509b2 0x215c402870112c2 0xb54004884705fa))) (q (q (w 0x55e080882d10ca 0x62c611813f0415 0x4fe26c84e11076 0x2014380815705a6) (w 0x24423819710ae 0x404416886505aa 0x109c1da8ad882af 0x20ec24d836f0eb2)) (q (w 0x211c1e5877908f6 0x27ac33141818012 0x169417e85230aae 0x20ec24d80370076) (w 0x604170813f08f6 0x1de4043885702ae 0x169416a8009108e 0x20b4096885110ca)))) (q (q (q (w 0x218c06a88b50202 0xc040cf8101105a 0x2194431812d10a2 0x2072004c101105a) (w 0xb6420340378ce6 0xda043c4e510da 0x1de41ce88470072 0x20b403880090c6e)) (q (w 0x118a004c8650202 0x13c2b040378bbe 0x17c33e40398a4e 0x3fe0ef80fe80e3) (w 0x406199825d12c1 0x22fa004c0e50011 0x1c02071c0e305f6 0x1074008413f8c52))) (q (q (w 0x2602a80088023 0x15600a812100c5 0x1ff2031c2831045 0x4862658501086a) (w 0x19720abc215174d 0x1f7a0c0c5ab09c6 0x1344429418581c2 0x26e04d874a832f)) (q (w 0xcac197885d10e5 0x3745f8845308aa 0x6ee0f887d8833f 0xa520dec4b30fd5) (w 0x6fe004860f03c2 0xa520a6c14d103d 0x155a047c653011e 0x9cc0e2c55501ce))))) (q (q (q (q (w 0x71e04482910bae 0x6fa0ddc1bb105d 0x24cc16d415782ae 0x16940ab41bf85da) (w 0x9642de81c482af 0x57e2eb815f036a 0x29ec29084f1080d 0x41c0c641b5828a)) (q (w 0x188c16d8647010e 0x11940538196810f 0x25fc41b41c98012 0xc5c10341cb8aea) (w 0x26c11841cd8162 0x74e26a883c83a3 0x1d343a984bd0ea1 0x4c4095804c83ab))) (q (q (w 0x20cc0f8884883af 0x5460a8885283b3 0x271a0edc385028d 0xa4414a82750036) (w 0x42c07941dd807e 0x79e4da85cc83c3 0xf4c55241eb8a1e 0x143c0f5853504ca)) (q (w 0x1b0436786cb1172 0x7ac18c88e483d7 0x7fc37282910bae 0x174c13981810d82) (w 0xfc09c41eb8522 0x7c6296829283df 0xa3a0f7c1ef0265 0x175c14541f38a5a)))) (q (q (q (w 0x6ee0dd882283eb 0x6620fdc14d1025 0xc0854199882e 0x1b7c177829083fb) (w 0x284447287010ba6 0x8820ffc1f9061e 0x174c2eb865d0a06 0x7bc03042059202)) (q (w 0x29a428186890272 0xa4429e89b48413 0x82432e85d30c52 0x7fc11b85cb040a) (w 0x16b40cc847b03f2 0x11c0228244840b 0x10401e8244808f 0x5c42e08047026e))) (q (q (w 0x172c11c804c807b 0x4c40958503047e 0x1a0437d8379007a 0x173c1db87050a6a) (w 0x284447286630046 0x3742d6847b061e 0x19640eb833c807b 0x7d4177837903e6)) (q (w 0x1b7c34086fb0e06 0x1c041db87050046 0x102c4dc80d301ba 0x90411b85c70b96) (w 0x11ec102803d047a 0x1712011c5ad03f2 0x208201ec58714de 0x20fa020c83113a6)))))) (q (q (q (q (q (w 0x225a005c8670016 0x1363ef80478a4e 0x7ac46d85a30111 0xe1402687dd129e) (w 0x1363f487d90fbe 0x34406e89d30fad 0x1363f387d9009a 0x11f41d384410009)) (q (w 0x124416e820b09e6 0x1f72044c3850c2e 0x1f6c0268023008e 0x1f7c3ec87e90112) (w 0x105c0c8402381c2 0x19a023c2631246 0x136099813903de 0x65c4208b73131d))) (q (q (w 0x20940c4881480cf 0x19e2d1806700e6 0x1712098c6291369 0x1b2c23080331376) (w 0x2942e2417197e6 0x2403381710822 0x65c0c4898e80cf 0x1a4c0718254814b)) (q (w 0x2044417874d0c0a 0x168c052804f0aca 0x1974098850a814b 0x2fcc23d86cb0066) (w 0x34406e8067014a 0x1a2c33f8047009a 0x13f40be866f04ee 0x19e00483270c3a)))) (q (q (q (w 0x20cc16e820b0419 0x1c02039c073104a 0x17341b88415096e 0x195c2ed81f1015e) (w 0x9d406180bf0cb6 0x1340858263108a 0x4cc2d5867f0d16 0x4e402d807303de)) (q (w 0x752052c5a302a2 0x3fa05fc07300ee 0x38e411874d18a2 0xa52098c16b1022) (w 0x1984195832d13ba 0x1c0420c85310c52 0x4c40cf80af02c2 0x16ac0528179017e))) (q (q (w 0x4fa052c1510b46 0x27942c381f1081e 0x9d406185c70b96 0x134085826300be) (w 0x4e4099867f0d16 0x204a09fc6b103de 0x434411416b83a2 0x5c60b58a07104a)) (q (w 0x13a41d583e909ad 0x5c626c817102ca 0x38e0b58a0701c5 0x134c415832f0231) (w 0x2bc0b081650e02 0x5cc26c817101c6 0x29409f817702f2 0x1b14388871d0e4a))))) (q (q (q (q (w 0x54403286cb0d92 0x11403f40a580ce 0x116131805d026e 0x9dc348867d0262) (w 0x34c06e806702a2 0x4c202ec0a501b2 0x19c0a8805d02f2 0x1e4202ec0a501ba)) (q (w 0x198c16f832912d2 0x19243a4866e80ff 0xf41ad85350b06 0x173c03f828f0366) (w 0x198c32e88b30c42 0x38c0b584d90c0a 0x24193861d0462 0x1ac4022803d8b46))) (q (q (w 0x5e401e40458076 0x1b94358803b008a 0x1b1437b86910cfa 0x2fcc36586c90d82) (w 0x364069805d0b46 0x54405280d101ba 0x5fc026403d80ce 0x1b2433f868b0402)) (q (w 0x132022c06502fa 0x19fc34582010ff6 0x19e032805d8d92 0xec03fc00303c1) (w 0x256c138801513ca 0x3a405b8be9054e 0x1864027884b0a4e 0x240405b8b0e814b)))) (q (q (q (w 0x2fa445840af802e 0xb7c19781030b8e 0x5e403086c3026a 0x2cc07f8822816f) (w 0x29405780b70076 0x5ac2d180cf0c0a 0x1864433813101c6 0x1ba052c179009e)) (q (w 0xa441f80af9386 0x5dc05280b7888e 0x19fc358804500ce 0x19436486c50d16) (w 0x11601e886710aa 0x19e07481670029 0x10606880dd0081 0xf601e8867008a))) (q (q (w 0x20ac50882070025 0x16b403c83170b96 0x3062009c2591156 0x2fa415380458b06) (w 0x40c2e3804f0c32 0x4cc189824305be 0x9640be82070152 0xa9c02285c6814b)) (q (w 0xb7c189824317d2 0x4cc19c83370206 0x116027861904b2 0x4c407184010b6d) (w 0x1140bb8179016e 0x10443380a50466 0xf4009885510ce 0x1faa011c06b0046))))))) (q (q (q (q (q (q (w 0x25dc25980050286 0x1fe45a387ef070a 0x1c040198c12807b 0x205c019c9cb13da) (w 0x2413b8bf70cd6 0x66c06181688083 0xfc00e89c704ea 0x11606e8bd90272)) (q (w 0x6140a8817d0081 0x9ba020c03d0046 0x8c00481db01c2 0x2052052c041007a) (w 0x9dc01980b7828e 0x112067c0090ade 0x1a84067404582fa 0x8c052817d070a))) (q (q (w 0xb2052c041007a 0xe442458c6912ee 0x764137402d870a 0xe14004856f028e) (w 0x1ab41438336819f 0x18407b89e504c6 0x4e4345803f003a 0x17ac06e82770266)) (q (w 0x13c0928a6c80c3 0x2fc2d1817309b2 0x2dc06e806102f2 0x241c2856f005a) (w 0x8c02080a5019e 0x202a016c06b007a 0xe1401e8023028e 0xb6004802d10aa)))) (q (q (q (w 0xb4020c0e10fb1 0x149c1d68066814b 0x11440881c100cf 0x209c01e8023014a) (w 0x702052c009005a 0x181404b8005058e 0x56404840978936 0x5e40b9874d09b2)) (q (w 0xe042d1806104a2 0x150401c83ad18de 0x20a4294852701be 0x70430c804f01ba) (w 0x2441380971022 0x8c05281bb1046 0x20c4016882f007a 0x94c02c4023805a))) (q (q (w 0x2a4c002838900f6 0x257407f818b055a 0x74c24d804f03be 0x11940cb831b0392) (w 0x8c05d88670012 0x274c40b40238012 0x542016c0d101ba 0x183c0c282e70152)) (q (w 0x26a016c853005a 0x310c22f403982f2 0x84402780ed0bee 0xb6011802d070a) (w 0x46a02cc1ab1701 0x257400a808101f6 0x6ac0634061830e 0x1c7c14a8353104a))))) (q (q (q (q (w 0x18440880dd1362 0x9743a6807718a2 0x4b402082e70422 0x2401681970046) (w 0x6bc0ba8c5c80f7 0x3843f380671092 0x1ec18d804f01ea 0x24011802d032e)) (q (w 0xb627c8c388047 0x71a008c4230021 0x1694004856d02ae 0x13c4094837a80f7) (w 0x104420581ff022e 0x15b40ab807b012a 0x2d2040c06b0012 0x6f4040809181ba))) (q (q (w 0x10451580b30046 0x35407081b88103 0x206004808108ca 0x36a04bc0ad00d5) (w 0x9d44f285231436 0x1ae4026810b00be 0x1a2c33f86fd0d62 0x4e40f786c90d8a)) (q (w 0x2403285110266 0xb4042404d82fa 0x440418c430236 0x4944e18077030e) (w 0x11c026874b01a2 0x9dc2b680130066 0x240de846502fa 0xb661281008027)))) (q (q (q (w 0x20404b80b30025 0x572009c0090046 0x9d4061819b0536 0xfc02289c7009a) (w 0x3745ec8139003a 0x4c40680b31042 0x240118465012e 0x182009c08102fa)) (q (w 0x1d3401d86930406 0x1fbc13b80470cfa 0x3640698009000e 0x5f40e6804d01a2) (w 0x24003895d000a 0x132019c0090ada 0xcf2023c81101ba 0x35427087930602))) (q (q (w 0x6f40be81cd008e 0x11440840478066 0x68419e405f837a 0x17c06a84e10f26) (w 0x5f401981bd008e 0x25c00980230102 0x2b441440338012 0x17e0038830808f)) (q (w 0x4c01980290012 0x11fc08e81a68027 0x122c04580351152 0xf3449f40339612) (w 0x2201ac0dd01ee 0x30c07c40618ada 0x1acc33886f501fa 0xd606e80350d5a)))))) (q (q (q (q (q (w 0x173c54583d10a61 0x24c04a85530cc6 0x169403d80b103c6 0x1c4a040c4650012) (w 0x2406e8129021e 0x3740308080810b 0x1194035803303f6 0xbc003814c80c3)) (q (w 0x7ea040c5810376 0x20401980610966 0x2c3f440338012 0x16bc1bd400b8066) (w 0x175c019c1c516b2 0xc000810b01e6 0x1adc36486fd0cfe 0x18603580650d82))) (q (q (w 0x4a450985770ab1 0x175c13a867d0103 0x19ec356806113ca 0x186032806b0d92) (w 0x2044e386850269 0xa542eb8275035a 0x144417381790522 0x1bf4019406180c2)) (q (w 0xce36086b70d92 0x64a040c13b1065 0x22e24881250316 0x24e009818f04c1) (w 0x152c27486fb0e41 0x173c314855507da 0x16c418b865f0cc6 0xce38f8032812f)))) (q (q (q (w 0x17ac0308523010a 0x25c04980dd00c3 0x4c005846500d6 0x126c16340858046) (w 0x148c03280328127 0x8bc0a98c448067 0x231c45686b70df2 0x209401980d1013e)) (q (w 0x1400a803b0126 0x204424d8c2703be 0x2c0048581008e 0x7bc0828070802b) (w 0x30f2019c1330272 0x364069867d020e 0x26c01c802d0066 0x11c0058015000e))) (q (q (w 0xe200ac0090b02 0xc5c04b8337000e 0x160400580150162 0x25c03040078012) (w 0x1c017801581ba 0x2404280470b02 0x1e01180130016 0x4e400e803f0069)) (q (w 0x1a016c0dd0266 0x1e01180090ada 0x1fcc3f783910fd5 0xce00480ab0966) (w 0x2082003c013000e 0xa201ac83f0722 0xe6004803500be 0x17201dc177015d))))) (q (q (q (q (w 0xb4288856b0536 0x111c014883f0076 0x19406a885f0066 0x2c01c80dd0012) (w 0x1e0118013000e 0x2e0038189103d 0x18ac3d8815701cd 0x23141368c77044e)) (q (w 0x64051830112e2 0x20242a784750432 0x138421a814b10b6 0x1c005882f0012) (w 0x1c0a4400b8046 0x1140e6804c8027 0x1c42d88090026 0x8c00580d701ba))) (q (q (w 0x554060814e8017 0x62c009c6690936 0x18740a483270033 0x2c40f8009107a) (w 0x21743314029800e 0x1ec22880b103c6 0x186c2b685a50056 0x124406e885b1012)) (q (w 0x2441e84470636 0x5e42bd875a8057 0xac00a856b005a 0x35441e885b1012) (w 0xa400484470636 0x219c00380230016 0x1a840204007800e 0x44c489400b830a)))) (q (q (q (w 0x229c43688e50192 0x4cc34b81fc802b 0x140c534820903de 0x3ac525889d0332) (w 0x188c00a84070b5a 0x560358521028a 0x9447f84e3157d 0x10bc22a805103d2)) (q (w 0x2e24264816d00da 0x188c035800b016a 0x2c05a4023800e 0x8e01180dd004b) (w 0x2b2a014c14501e1 0x101c38289f515d6 0xb6c0c0808703ee 0x36431180b9167a))) (q (q (w 0x12a4270886d0052 0x1c01184fd0396 0x3c59e803c8047 0x1c011832700ea) (w 0xae35088208047 0x2b2c313898900b1 0x8c515403385ca 0x58c01982968073)) (q (w 0x13f401580630152 0xe400381ed05d2 0xae011885f10aa 0x82019c0e100e9) (w 0xee19380750ff2 0x13c4ae80050139 0x80456581ab0076 0x2a40e1823704ae)))))))) (q (q (q (q (q (q (w 0xba40be8b4b00ea 0x2f44108039064e 0x8e00380230056 0x242b689d70029) (w 0x4da00ac0070046 0x13c428180490086 0x6cc5658407012a 0x29a42c286b30cee)) (q (w 0x275c52581e514ce 0x169453d897105b6 0x34c31180090ada 0x8c035801501b2) (w 0x1fba00aca2b000e 0x1d400781bd0312 0x1614425402b864e 0xe60d5858315de))) (q (q (w 0x8044108acb180e 0x2a40e182370056 0x5f40f68b4b00ea 0x1c00a832705d2) (w 0x6942618916802b 0x3643408677076e 0x10d443680b90052 0x72c25484e1001e)) (q (w 0x188c0a58b3d179a 0x8d461a400f89fa 0x16a423485570a12 0xbb42eb86cb16b2) (w 0x301400d82950526 0x4cc09c81ef0d7e 0x240a2856d077e 0xae26583b28037)))) (q (q (q (w 0x189425b84350279 0x79a01dc4db0866 0x994015803b0e32 0x1b2433d86a70d9a) (w 0x2ea4148402b8d96 0x15b4282815b047e 0x10e2d48009028a 0x3cc09a80c50d09)) (q (w 0x156c2ab84690bae 0x5ec28187f5047e 0x242b685a915f2 0x1d144ae8054808b) (w 0x19dc1b9801701c2 0x504022843505d6 0x1b6438286bd0d4a 0x28c05e88210e02))) (q (q (w 0x15b42d48af902f6 0x6ac57740178012 0xd6407080270fba 0x160c34786f300fa) (w 0x257c35286a30cee 0xec21a812f0c7e 0x5c26d80cd0c4a 0x2be405e800f1042)) (q (w 0x5ec01580430b52 0x6c2b680a3028a 0x10442e240178012 0xac2d480170b16) (w 0x240a2856d0146 0x8c00a801b02f6 0x5e00381bf000e 0x4dc1bb85d514b9))))) (q (q (q (q (w 0xefc60286811222 0x34c06c80090ada 0x140409084708037 0x20e43fe4027819a) (w 0x15b457c896d0d02 0x4ac06680d301b2 0x191201dc0090036 0x16a4015871905da)) (q (w 0x334013816f0076 0x36400d817b0256 0x15b40518007002e 0x20340048023002a) (w 0x1c0118015001e 0x8200bc0070066 0x176a00dc32700ea 0x189c00d83470692))) (q (q (w 0x70c11b820104e6 0x5f45a580750152 0x3c00b832705d2 0x3e0038023002a) (w 0x18b40058ac50169 0x188c0ee863d1766 0xf401f818d037e 0xb40124015800e)) (q (w 0x4cc01e80150ade 0x10200ac0090272 0xb40c280b51482 0x4cc0818015073a) (w 0x20c200ac03d000e 0x87c1ff4017806a 0x20fc04488308037 0x3c00a802190aa)))) (q (q (q (w 0x28400f806c802b 0x59427483eb0b92 0x28440c1889d0482 0x1c9435489ff0b5a) (w 0x1a7434b86af0d82 0x7409a810b0d2a 0x188c00180010096 0x1152000c145037e)) (q (w 0xe8c2988353099a 0x25e42db8a8107ca 0x229c44e80290466 0x45400440038b46) (w 0xf40018072803b 0x8cc04c40038042 0xc4c01484d907ca 0x1334453889d0a3a))) (q (q (w 0x5140df84c50346 0x74001806900ee 0x7e0c2803d0042 0x122422a858b1855) (w 0x4d4081801f1226 0x400e800300b6 0xf40058185016a 0x3c0108007037e)) (q (w 0x205a000c01502ee 0x204a001c8270722 0x2e41a88230d42 0xe1424881230035) (w 0x6da00ac39105ba 0x47c1568037045e 0x204400dc18b0936 0x3c0058003002a)))))) (q (q (q (q (q (w 0x600080d101ba 0x1abc34e807f0365 0x175c37c86ff0526 0xfd409487b106f6) (w 0x29ec0df81b50052 0x275c2d281e50b0a 0xe51580090ada 0x24402083910101)) (q (w 0x16944eb81e50b0a 0x15b4003800f0006 0x37400b80090002 0x3c00380010006) (w 0x62c009833a8003 0x18dc30e8c5501c2 0x3c000800908ca 0x15b44264001800e))) (q (q (w 0x1bc20482dd13de 0x654004882912ca 0x15bc4f740038fc2 0x145c08684091086) (w 0x126c42f8a2309b2 0x654001802f1032 0x2400087e1106e 0xd4c5da4001801e)) (q (w 0x1614068845b033a 0x126c2f0884b0007 0x41c1be400b81a2 0x1394219864708d6) (w 0x73c04740138762 0x1c2c00984cf01ba 0x42416d858b0dfa 0x32c48b89f50622)))) (q (q (q (w 0xc9c03a82e90c46 0x21fc01c82948027 0x2084174801b01a2 0x4c41f8009005e) (w 0x1d44eb800c8027 0x36004856d064e 0x1940df815f0521 0xc9c03a82e910fe)) (q (w 0x20fa00ac0090ada 0x3441080150016 0x24009856d00a6 0x36068801a8017) (w 0x1c000800f0015 0x49458a81b08017 0x48c248861b0316 0x37400680139022))) (q (q (w 0x624409400d8016 0x37400680159046 0x23a006c00b001e 0x26c414a85330196) (w 0x73c0df806b10fe 0x64009401785d2 0x2419386370c3a 0x4006800b002e)) (q (w 0x3c00b8015000e 0x3400580070002 0x20fc04588308003 0x6007800b0002) (w 0x1db2003c3850119 0x29b2005c0010116 0xe1402780070222 0x15c0734007824a))))) (q (q (q (w 0x9b44b880790ba6 0x20c07784d90eee 0x2fcc39e80770022 0x1dcc11685a50352) (w 0x28043bd89c3000e 0x624070876b0eca 0x243b6877d0eea 0x1e000800b0ede)) (q (w 0x119400480670855 0x21fa005c001000e 0x234c001c5850006 0x3843b2800b0ee2) (w 0x49c232842b0936 0x1c0048001005e 0xea458e80048017 0x1664258820b01a2))) (q (q (w 0x126c001877106ca 0xbc09384650856 0x224c00480070002 0x4004800b045a) (w 0x1df2001c0010ede 0xc0008007014e 0xc5bc877c800b 0x400380050ee6)) (q (w 0xc06a81268007 0x3940048001000e 0x62 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  intro h20 h28 h44 h56 h58 h59 h64 h78 h79 h81 h91 h92 h100 h110 h116 h120 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2536143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u121 Z2975 121)⟩,⟨(R u78 Z284 78),(R u121 (R u91 Z1277 91) 121),Z2219,Z3327⟩,⟨Z509,Z1539,Z2439,Z3661⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1797 100),(R u101 (R u85 Z2746 85) 101),Z3983⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4123 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u100 Z2048 100),Z3105⟩,⟨(R Z376 u136 136),(R u92 (R u91 Z1370 91) 92),(R u100 Z2264 100),Z3443⟩,⟨(R u91 (R u79 Z555 79) 91),(R u79 Z1587 79),Z2488,Z3753⟩,⟨Z820,(R u100 Z1866 100),(R Z2803 u120 120),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u92 Z1437 92),Z2330,Z3517⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1659,Z2586,(R Z3900 u20 20)⟩,⟨Z929,(R u101 Z1895 101),(R u56 Z2875 56),Z4040⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4161 u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u56 Z1198 56),(R Z2168 u110 110),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u14 14),Z1501,Z2388,Z3604⟩,⟨(R u79 Z757 79),(R u100 Z1750 100),(R Z2642 u116 116),(R Z3922 u20 20)⟩,⟨(R u91 Z982 91),(R u101 Z1941 101),(R u121 Z2932 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),Z2011,(R u121 Z2980 121)⟩,⟨(R u78 Z291 78),Z1294,Z2250,Z3353⟩,⟨(R (R Z533 u15 15) u27 27),(R u78 Z1543 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1801 100),(R u56 Z2766 56),Z3995⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4127,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R Z2061 u120 120),(R u57 Z3117 57)⟩,⟨Z399,(R u92 (R u91 Z1421 91) 92),Z2272,Z3471⟩,⟨Z565,Z1608,Z2541,Z3769⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1870 100) u116 116),(R u56 Z2813 56),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),Z2124,(R Z3205 u110 110)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2341,Z3524⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1678 1) 37),(R Z2591 u116 116),Z3905⟩,⟨(R Z934 u81 81),(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4044⟩⟩,⟨⟨(R u100 Z177 100),Z1216,Z2188,(R (R Z3312 u120 120) u127 127)⟩,⟨(R u78 Z491 78),Z1513,(R Z2404 u15 15),Z3611⟩,⟨(R u79 Z766 79),(R u100 Z1754 100),(R u56 Z2648 56),Z3927⟩,⟨(R u92 Z1026 92),(R u37 Z1960 37),(R u121 Z2936 121),(R Z4078 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u56 Z2025 56),(R u121 Z3027 121)⟩,⟨(R u79 Z334 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2254 100),Z3378⟩,⟨(R u91 (R u79 Z544 79) 91),Z1548,Z2467,Z3696⟩,⟨(R u79 Z811 79),Z1811,Z2770,Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4132 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨Z403,(R u92 (R u91 Z1425 91) 92),(R u37 Z2284 37),Z3491⟩,⟨Z576,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2557,Z3817⟩,⟨Z903,(R u37 Z1879 37),Z2824,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3209 u110 110)⟩,⟨Z459,(R u21 Z1462 21),(R Z2352 u14 14),Z3550⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1704 65) 101),Z2600,Z3910⟩,⟨(R u91 Z967 91),(R u37 Z1908 37),(R u57 Z2924 57),(R Z4049 u127 127)⟩⟩,⟨⟨(R u100 Z183 100),Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u78 Z497 78),Z1527,Z2413,Z3635⟩,⟨(R u79 Z774 79),Z1763,Z2700,Z3932⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u121 Z2940 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R Z2033 u36 36),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z349 u69 69),(R u92 Z1328 92),(R u100 Z2258 100),Z3427⟩,⟨(R u91 Z548 91),(R (R Z1574 u15 15) u27 27),(R Z2484 u110 110),Z3746⟩,⟨(R u78 Z816 78),(R u100 Z1849 100),Z2797,Z4013⟩⟩,⟨⟨⟨Z87,Z4136,Z87,Z87⟩,(R u21 Z1132 21),(R u121 Z2093 121),Z3166⟩,⟨(R u1 Z408 1),(R u92 (R u91 Z1429 91) 92),(R u101 Z2316 101),Z3501⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3868⟩,⟨Z922,(R u101 Z1889 101),(R u56 Z2860 56),Z4035⟩⟩,⟨⟨⟨Z139,Z4157,Z139,Z139⟩,(R u56 Z1191 56),(R Z2164 u110 110),Z3227⟩,⟨Z473,(R u85 Z1490 85),Z2382,Z3561⟩,⟨(R (R u78 Z719 78) u110 110),(R Z1733 u36 36),(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨(R u91 Z971 91),(R u101 Z1932 101),(R u57 Z2928 57),Z4069⟩⟩,⟨⟨(R u100 Z187 100),(R u121 (R u91 Z1265 91) 121),Z2211,Z3322⟩,⟨(R u78 Z502 78),Z1533,(R u79 Z2426 79),Z3644⟩,⟨Z794,(R Z1786 u36 36),(R u37 (R u21 Z2720 21) 37),Z3937⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),(R u121 Z2944 121),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z1999 101),(R u121 Z2977 121)⟩,⟨(R u78 Z287 78),(R u121 Z1280 121),Z2220,Z3328⟩,⟨Z512,(R u78 Z1540 78),Z2444,Z3663⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1798 100),Z2753,Z3987⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨(R Z378 u136 136),(R u92 (R u91 Z1372 91) 92),(R u100 Z2266 100),Z3445⟩,⟨(R u79 Z556 79),(R u91 (R u79 Z1591 79) 91),(R u57 Z2490 57),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1867 100) u116 116),Z2806,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u92 Z1438 92),Z2332,Z3519⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 (R u1 Z1666 1) 37),(R Z2588 u116 116),Z3901⟩,⟨(R Z930 u81 81),(R u101 Z1896 101),(R u56 Z2878 56),Z4041⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R u56 Z1202 56),(R Z2169 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u14 14),Z1504,Z2390,Z3606⟩,⟨(R u79 Z761 79),(R u100 Z1751 100),(R Z2644 u116 116),Z3923⟩,⟨(R Z985 u81 81),(R Z1957 u110 110),(R u121 Z2933 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u56 Z2019 56),(R u121 Z2981 121)⟩,⟨(R Z296 u69 69),Z1296,(R u100 Z2251 100),Z3357⟩,⟨(R (R Z538 u15 15) u27 27),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u79 (R u78 Z807 78) 79),Z1808,(R u56 Z2767 56),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2064,(R u57 Z3118 57)⟩,⟨Z400,(R u92 (R u91 Z1422 91) 92),Z2276,Z3475⟩,⟨Z566,Z1609,Z2547,Z3773⟩,⟨Z883,(R u37 Z1873 37),(R u56 Z2814 56),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4147 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),Z2126,Z3206⟩,⟨(R u65 Z447 65),(R u21 Z1455 21),Z2343,Z3525⟩,⟨(R u78 Z700 78),(R u101 (R u65 Z1692 65) 101),Z2592,Z3907⟩,⟨Z936,Z1905,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4045⟩⟩,⟨⟨Z179,Z1220,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3313 u127 127)⟩,⟨(R u78 Z492 78),Z1515,(R Z2406 u15 15),Z3612⟩,⟨(R u79 Z771 79),Z1755,Z2649,Z3929⟩,⟨(R u92 Z1029 92),(R u37 Z1961 37),(R u121 Z2937 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2026,(R u121 Z3028 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,Z3412⟩,⟨(R u79 Z545 79),Z1553,Z2470,Z3697⟩,⟨(R u79 Z812 79),Z1817,Z2771,Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨Z404,(R u92 (R u91 Z1426 91) 92),(R u37 Z2287 37),Z3495⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2560,Z3823⟩,⟨(R Z906 u20 20),(R u37 Z1880 37),Z2851,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3210 u110 110)⟩,⟨Z462,(R Z1470 u157 157),(R Z2353 u14 14),Z3551⟩,⟨(R u78 Z708 78),Z1712,Z2606,Z3911⟩,⟨Z968,(R u37 Z1910 37),(R u57 Z2925 57),Z4065⟩⟩,⟨⟨Z184,(R u57 Z1242 57),Z2197,Z3318⟩,⟨(R u78 Z498 78),(R u78 Z1529 78),(R u79 Z2415 79),Z3637⟩,⟨(R u79 Z775 79),Z1765,(R u37 (R u21 Z2710 21) 37),Z3933⟩,⟨(R u21 Z1045 21),(R u101 Z1985 101),(R u121 Z2941 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R u100 Z2042 100),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z353,Z1331,(R u100 Z2260 100),Z3428⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R Z1579 u15 15) u27 27),(R Z2485 u110 110),Z3747⟩,⟨(R u78 Z817 78),(R u100 Z1851 100),Z2798,(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R u21 Z1133 21),(R u121 Z2096 121),Z3168⟩,⟨(R u1 Z414 1),(R u92 (R u91 Z1430 91) 92),(R u101 Z2317 101),Z3503⟩,⟨Z613,(R u92 Z1650 92),(R (R Z2566 u58 58) u178 178),Z3872⟩,⟨Z924,(R u101 Z1890 101),(R u56 Z2862 56),Z4036⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u56 Z1192 56),(R Z2165 u110 110),Z3231⟩,⟨Z474,(R u85 Z1493 85),Z2383,Z3598⟩,⟨(R (R u78 Z720 78) u110 110),(R Z1734 u36 36),(R (R Z2619 u59 59) u179 179),Z3916⟩,⟨Z972,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4070⟩⟩,⟨⟨Z188,(R u121 Z1268 121),Z2213,Z3323⟩,⟨(R u78 Z503 78),(R u78 Z1536 78),(R Z2429 u127 127),Z3645⟩,⟨Z795,(R Z1787 u36 36),(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨(R u21 Z1052 21),(R u101 Z1995 101),(R u121 Z2945 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨(R u78 Z288 78),Z1288,Z2221,Z3351⟩,⟨Z516,Z1541,Z2450,Z3665⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1799 100),(R u56 Z2764 56),Z3989⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2052,(R u57 Z3111 57)⟩,⟨Z382,(R u92 (R u91 Z1375 91) 92),(R u100 Z2267 100),Z3446⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z1596 79) 91),Z2511,Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1868 100) u116 116),(R u56 Z2811 56),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1154 u151 151),Z2112,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R u92 Z1446 92),Z2335,Z3521⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R u1 Z1672 1) 37),(R Z2589 u116 116),Z3903⟩,⟨(R Z932 u81 81),(R u101 Z1898 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4042⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4166 u127 127),(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1203 u20 20),Z2170,Z3302⟩,⟨(R u78 Z486 78),Z1507,Z2394,Z3608⟩,⟨(R u79 Z763 79),(R u100 Z1752 100),(R Z2645 u116 116),Z3925⟩,⟨(R u92 Z1017 92),Z1958,(R u121 Z2934 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4101 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),Z2020,(R u121 Z2982 121)⟩,⟨(R u79 Z331 79),Z1305,Z2252,Z3359⟩,⟨(R u91 Z541 91),(R u78 Z1545 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u79 Z808 79),Z1809,(R u56 Z2768 56),Z3999⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u57 Z2067 57),Z3129⟩,⟨Z401,(R u92 (R u91 Z1423 91) 92),(R u37 Z2278 37),Z3488⟩,⟨Z567,Z1614,Z2548,Z3810⟩,⟨Z900,(R u37 Z1875 37),(R u56 Z2815 56),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4148,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1168 85),Z2135,(R Z3207 u110 110)⟩,⟨(R u65 Z450 65),(R u21 Z1456 21),Z2346,Z3545⟩,⟨(R u78 Z702 78),(R u101 (R u65 Z1698 65) 101),(R Z2593 u116 116),Z3908⟩,⟨Z955,(R u37 Z1906 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4047⟩⟩,⟨⟨(R u100 Z180 100),Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3314 u120 120) u127 127)⟩,⟨Z495,Z1518,Z2409,Z3613⟩,⟨(R u79 Z772 79),Z1757,(R u56 Z2652 56),Z3930⟩,⟨(R u92 Z1032 92),(R u37 Z1969 37),(R u121 Z2938 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4116,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1078 21),(R u56 Z2027 56),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2256,Z3424⟩,⟨(R u91 Z546 91),Z1557,(R Z2482 u110 110),Z3701⟩,⟨(R u79 Z813 79),(R u100 Z1845 100),Z2778,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R Z3155 u127 127)⟩,⟨Z405,(R u92 (R u91 Z1427 91) 92),(R u37 Z2290 37),Z3496⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1630 u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3854⟩,⟨Z920,(R u37 Z1885 37),(R (R Z2853 u120 120) u127 127),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4153 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3225⟩,⟨Z463,(R u85 Z1475 85),(R Z2354 u14 14),Z3559⟩,⟨(R u78 Z709 78),Z1729,(R (R Z2615 u59 59) u179 179),Z3912⟩,⟨Z969,(R u37 Z1911 37),(R u57 Z2926 57),Z4066⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1245 57),Z2198,Z3319⟩,⟨Z500,Z1530,(R u79 Z2417 79),Z3639⟩,⟨(R u79 Z776 79),Z1782,(R u37 (R u21 Z2716 21) 37),Z3934⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z2942 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u100 Z2044 100),Z3052⟩,⟨Z372,Z1339,Z2261,Z3430⟩,⟨(R u79 Z551 79),(R u79 Z1582 79),Z2486,Z3749⟩,⟨(R u78 Z818 78),(R u100 Z1857 100),Z2799,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4139,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1140 21),(R u121 Z2100 121),Z3178⟩,⟨(R u1 Z415 1),(R u92 Z1432 92),(R u101 Z2320 101),Z3505⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u92 Z1651 92),(R (R Z2567 u58 58) u178 178),Z3895⟩,⟨Z925,(R u101 Z1891 101),(R u56 Z2863 56),Z4037⟩⟩,⟨⟨⟨Z146,Z4159,Z146,Z146⟩,Z1196,(R Z2166 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z475,Z1496,Z2385,Z3602⟩,⟨(R (R u78 Z721 78) u110 110),(R Z1735 u36 36),Z2639,(R Z3917 u127 127)⟩,⟨(R u91 Z980 91),(R u101 Z1937 101),(R u121 Z2930 121),Z4071⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u121 Z1271 121),Z2217,Z3325⟩,⟨(R u78 Z504 78),Z1537,Z2435,Z3649⟩,⟨Z796,(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),(R Z3939 u127 127)⟩,⟨(R u21 Z1053 21),(R u101 Z1996 101),(R u121 Z2973 121),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),Z2009,(R u121 Z2979 121)⟩,⟨(R u78 Z290 78),Z1293,Z2222,Z3352⟩,⟨Z521,(R u78 Z1542 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1800 100),(R u56 Z2765 56),Z3990⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4126,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1107 85),(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨Z395,(R u91 Z1393 91),(R u100 Z2269 100),Z3447⟩,⟨(R u91 Z558 91),Z1606,(R u121 Z2516 121),Z3765⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1869 100) u116 116),(R u56 Z2812 56),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2117,Z3199⟩,⟨(R u65 Z434 65),Z1447,Z2340,Z3522⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 (R u1 Z1677 1) 37),(R Z2590 u116 116),Z3904⟩,⟨(R Z933 u81 81),(R u101 Z1901 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4043⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4167 u127 127),(R u100 Z176 100),(R u100 Z176 100)⟩,Z1214,Z2181,Z3306⟩,⟨Z489,Z1511,Z2399,Z3610⟩,⟨(R u79 Z765 79),(R u100 Z1753 100),Z2646,Z3926⟩,⟨(R u92 Z1020 92),(R u37 Z1959 37),(R u121 Z2935 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4102 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u56 Z2021 56),Z2998⟩,⟨Z332,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2253,Z3376⟩,⟨Z542,(R u78 Z1546 78),Z2466,Z3690⟩,⟨(R u79 Z810 79),Z1810,(R u56 Z2769 56),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨Z402,(R u92 (R u91 Z1424 91) 92),(R u37 Z2281 37),Z3489⟩,⟨Z570,Z1620,Z2551,Z3816⟩,⟨Z901,(R u37 Z1876 37),Z2823,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3208 u110 110)⟩,⟨Z455,(R u21 Z1458 21),(R Z2351 u14 14),Z3546⟩,⟨(R u78 Z703 78),(R u101 (R u65 Z1703 65) 101),Z2594,Z3909⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1907 37),(R u57 Z2923 57),Z4048⟩⟩,⟨⟨(R u100 Z182 100),(R Z1232 u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3315 u120 120) u127 127)⟩,⟨(R u78 Z496 78),(R Z1524 u14 14),(R u79 Z2412 79),Z3632⟩,⟨(R u79 Z773 79),Z1758,(R u56 Z2658 56),Z3931⟩,⟨(R Z1038 u116 116),(R u37 Z1970 37),(R u121 Z2939 121),Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R u21 Z1080 21),(R u56 Z2031 56),(R u121 Z3039 121)⟩,⟨(R u79 Z346 79),(R u92 Z1325 92),(R u100 Z2257 100),Z3425⟩,⟨Z547,Z1562,(R Z2483 u110 110),Z3742⟩,⟨(R u78 Z815 78),(R u100 Z1846 100),Z2796,Z4011⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2086,Z3158⟩,⟨Z406,(R u92 (R u91 Z1428 91) 92),(R Z2299 u173 173),Z3500⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3866⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R (R Z2856 u120 120) u127 127),(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2158,Z3226⟩,⟨Z469,(R u85 Z1481 85),(R Z2355 u14 14),Z3560⟩,⟨(R u78 Z718 78),Z1732,(R (R Z2616 u59 59) u179 179),Z3913⟩,⟨(R u91 Z970 91),(R u37 Z1913 37),(R u57 Z2927 57),Z4068⟩⟩,⟨⟨(R u100 Z186 100),(R Z1256 u27 27),Z2209,Z3321⟩,⟨Z501,(R u78 Z1532 78),(R u79 Z2421 79),Z3641⟩,⟨Z777,Z1785,(R u37 (R u21 Z2719 21) 37),Z3935⟩,⟨(R u21 Z1049 21),(R u101 Z1987 101),(R u121 Z2943 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1103 85),Z2046,(R Z3099 u116 116)⟩,⟨(R Z374 u136 136),(R u92 (R u91 Z1369 91) 92),(R u100 Z2263 100),Z3441⟩,⟨(R u91 Z554 91),(R u91 (R u79 Z1585 79) 91),(R Z2487 u110 110),Z3752⟩,⟨(R u78 Z819 78),(R (R u100 Z1865 100) u116 116),(R Z2802 u120 120),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4140 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z417 1),(R u92 Z1434 92),(R Z2325 u110 110),Z3506⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1656,Z2574,Z3898⟩,⟨Z927,(R u101 Z1894 101),(R u56 Z2869 56),Z4039⟩⟩,⟨⟨⟨Z152,(R Z4160 u127 127),Z152,Z152⟩,(R u56 Z1197 56),Z2167,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1500,Z2387,Z3603⟩,⟨(R (R u78 Z723 78) u110 110),(R u100 Z1749 100),(R Z2641 u116 116),Z3920⟩,⟨Z981,(R u101 Z1938 101),(R u121 Z2931 121),Z4072⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 (R u91 Z1274 91) 121),Z2218,Z3326⟩,⟨Z505,(R u78 Z1538 78),Z2437,Z3651⟩,⟨Z797,(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101),(R Z3981 u20 20)⟩,⟨(R u21 Z1057 21),(R u101 Z1997 101),(R u121 Z2974 121),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
