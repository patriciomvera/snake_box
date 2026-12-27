import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2577582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176596) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 1679437) (lf 1007715)) (node (lf 92918464454791) (lf 12685025453) (lf 121510599237843) (lf 137455464202430)) (node (lf 14295408787) (lf 103916265447589) (lf 16980353243) (lf 3162443)) (node (lf 10403094669) (lf 4161142816) (lf 8121032807) (lf 136349643374616))) (node (node (node (lf 873787397950718084) (lf 138553498501216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583015338118) (lf 1695823) (lf 1728691)) (node (lf 918828891648401540) (lf 7449468967) (lf 1108004270019068102) (lf 3260675)) (node (lf 1677910023) (lf 136901614280873) (lf 1843297) (lf 3318163)) (node (lf 12819062927) (lf 14295867589) (lf 909419) (lf 15435874339))) (node (node (lf 13221798021) (lf 128105521160359) (lf 53331750412305) (lf 1153058409375531192)) (node (lf 7674566190327676371080) (lf 3288719401) (lf 1117015867454570708) (lf 3326235)) (node (lf 13745439023113) (lf 12819325083) (lf 1153045214430625952) (lf 3187075)) (node (lf 10805780625) (lf 963883583311200390) (lf 16980484301) (lf 126455112319016))) (node (node (lf 13355901063) (lf 10994736881380318609442) (lf 5704933395) (lf 68727664771132)) (node (lf 29138736029715) (lf 3959857203) (lf 1810525) (lf 3326247)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 56631493189671) (lf 9664552976)) (node (lf 1351717) (lf 647245) (lf 17248936173) (lf 14228676692)))) (node (node (node (node (lf 286727) (lf 136353669906516) (lf 286727) (lf 286727)) (lf 2751782919) (lf 6241755205) (lf 811059)) (node (lf 92919001325701) (lf 11611185293) (lf 972894631594852500) (lf 2105593)) (node (lf 14295441557) (lf 828761849185206420) (lf 139103322218701) (lf 3293515)) (node (lf 14832607387) (lf 581699) (lf 1908967) (lf 12080021539))) (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 6375989319) (lf 16712130775)) (node (lf 13892722831) (lf 11879702695) (lf 1108004270018969750) (lf 3350935)) (node (lf 5838659591) (lf 136351858458792) (lf 53332555735073) (lf 3342691)) (node (lf 104464343318670) (lf 954875284410613892) (lf 1958123) (lf 1335403))) (node (node (lf 2617319431) (lf 128105521225897) (lf 12396644407632502292496) (lf 8255135803)) (node (lf 7674638256168252833928) (lf 3288702993) (lf 1117015867454554264) (lf 3293473)) (node (lf 13745371906056) (lf 4094124085) (lf 13060772241828601151522) (lf 3342715)) (node (lf 15100813465) (lf 7047012421) (lf 1957999) (lf 138549740404776))) (node (node (lf 22541666164743) (lf 1433763) (lf 14698586323) (lf 141304224653501)) (node (lf 46730922074117) (lf 12550840499) (lf 53332555767885) (lf 3260715)) (node (lf 7969822190145161560200) (lf 1564735) (lf 495453140528185382) (lf 10200834072)) (node (lf 10773096719422698307588) (lf 745539) (lf 17248936145) (lf 15033983072)))) (node (node (node (node (lf 1106053) (lf 14362173526) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 14027432133) (lf 2023651)) (node (lf 9731940485) (lf 15906218125) (lf 52232641470487) (lf 141304224751841)) (node (lf 12147925125) (lf 4228276247) (lf 14832804045) (lf 3178845)) (node (lf 846764701211852940) (lf 1630403) (lf 15638257833) (lf 1335363))) (node (node (node (lf 2508919334607006007301) (lf 16913358972) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 468396903785332744) (lf 16040730831) (lf 2039929)) (node (lf 13892968591) (lf 12819226791) (lf 119311441764505) (lf 3227925)) (node (lf 10268893319) (lf 4228358203) (lf 53332488618016) (lf 3342701)) (node (lf 2214797329) (lf 6912925767) (lf 68726792233005) (lf 16912449571))) (node (node (lf 4765048839) (lf 8560081976655523119240) (lf 15101206733) (lf 16980598971)) (node (lf 3422740499) (lf 11879702697) (lf 6376087635) (lf 3260709)) (node (lf 119307280507017) (lf 8389107765) (lf 15906414757) (lf 92368640737296)) (node (lf 303139) (lf 7047094341) (lf 16040911055) (lf 117659824472116))) (node (node (lf 22541666164741) (lf 1417261) (lf 14698569875) (lf 1139548160517701820)) (node (lf 10182981044251920580612) (lf 1482805) (lf 12839366271999406669900) (lf 3211569)) (node (lf 1794203) (lf 1564847) (lf 131407143297191) (lf 10201096216)) (node (lf 11611218085) (lf 1679555) (lf 17248886961) (lf 1925187)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 15906480325) (lf 2056403)) (node (lf 13758505101) (lf 4228259887) (lf 47834259308566) (lf 3187075)) (node (lf 7822230218758660702340) (lf 4161159190) (lf 53332690034775) (lf 3211615)) (node (lf 990895282853150860) (lf 5704884293) (lf 16712016041) (lf 14362001443))) (node (node (lf 13221568645) (lf 101716168335525) (lf 16040714383) (lf 1153058410315186392)) (node (lf 114908697059469) (lf 16040583343) (lf 136904298930389) (lf 3211543)) (node (lf 14429642887) (lf 8254906427) (lf 141302345474257) (lf 3285391)) (node (lf 1297089471455625232) (lf 56630687883271) (lf 1941677) (lf 13087604776))) (node (node (lf 13355786375) (lf 385069) (lf 1008921229322190992) (lf 2072701)) (node (lf 12013723795) (lf 11879686289) (lf 14832853147) (lf 3211559)) (node (lf 119307817394313) (lf 12685107381) (lf 129757540286628) (lf 116557896908816)) (node (lf 1351843) (lf 43985163288584) (lf 16040714415) (lf 15772057652))) (node (node (lf 2751602697) (lf 4094009381) (lf 50583239802948) (lf 1153058960071049406)) (node (lf 10268876947) (lf 32988906012692) (lf 139103322218715) (lf 3178821)) (node (lf 12550627475) (lf 4094042145) (lf 9076843046387410583718) (lf 123155503644696)) (node (lf 99517413499013) (lf 1794255) (lf 1071986469257216176) (lf 16644595832))))) (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (lf 1368103) (lf 5436448837) (lf 1007699)) (node (lf 92919001325703) (lf 11879686285) (lf 121510599237829) (lf 17249050873)) (node (lf 117110136283283) (lf 101716973625493) (lf 123709890928845) (lf 3195211)) (node (lf 12684845205) (lf 4026925088) (lf 66527500754985) (lf 138548666662936))) (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 5436465223) (lf 1126035161941164210)) (node (lf 9731956871) (lf 4228243471) (lf 972895731106496662) (lf 3293443)) (node (lf 47830433718279) (lf 136901614280857) (lf 53332690051153) (lf 3342687)) (node (lf 855771900466610318) (lf 117111747289221) (lf 876643) (lf 15436374118))) (node (node (lf 7231862348606289805445) (lf 128104447402121) (lf 6510223437) (lf 2056315)) (node (lf 7674638247921714299016) (lf 3288719377) (lf 1008925627905638552) (lf 3178785)) (node (lf 18143619768329) (lf 12550824091) (lf 1153045214162190496) (lf 3219847)) (node (lf 15100813465) (lf 1035941177349128326) (lf 16980484269) (lf 11275165736))) (node (node (lf 13356032135) (lf 1433773) (lf 6107619411) (lf 68726725247036)) (node (lf 46730922074131) (lf 3557187603) (lf 53332555817045) (lf 3162411)) (node (lf 7969822190145161576596) (lf 16980091061) (lf 495453140528414790) (lf 15771762704)) (node (lf 29140078370853) (lf 745549) (lf 16040960209) (lf 14362001475)))) (node (node (node (node (lf 286739) (lf 138552693194836) (lf 286739) (lf 286739)) (lf 6912548903) (lf 7315497029) (lf 679987)) (node (lf 92919001391241) (lf 15906218149) (lf 990909030104334484) (lf 17249018081)) (node (lf 99516071190661) (lf 846776247694688404) (lf 15101305037) (lf 3342667)) (node (lf 14832607393) (lf 680003) (lf 16712016103) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 16643981419) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 7449731143) (lf 2023655)) (node (lf 113811198713999) (lf 12819243183) (lf 1108003719927611542) (lf 3211529)) (node (lf 10256777027746147745798) (lf 136351858458776) (lf 53332622934096) (lf 3178861)) (node (lf 104464343285902) (lf 1630279) (lf 1925347) (lf 1925283))) (node (node (lf 4764803079) (lf 128105521160329) (lf 15101206735) (lf 13946297033705294348346)) (node (lf 1204243) (lf 3288670225) (lf 1794139) (lf 3178789)) (node (lf 17593863946248) (lf 8389107771) (lf 1892579) (lf 83572547584016)) (node (lf 15100813457) (lf 4765294601) (lf 1648378493627318350) (lf 12080144436))) (node (node (lf 1677795335) (lf 1925295) (lf 14295916691) (lf 1153060609606910172)) (node (lf 46732801155093) (lf 12148170899) (lf 68725987057749) (lf 3309867)) (node (lf 155037179789339) (lf 516155) (lf 495452590436827174) (lf 10939990040)) (node (lf 10773132750418740527108) (lf 876635) (lf 17248919785) (lf 15435874371)))) (node (node (node (node (lf 1335429) (lf 15772336214) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 14832771277) (lf 2023635)) (node (lf 95117487743109) (lf 8707709976289488437388) (lf 52232641372183) (lf 17249050849)) (node (lf 14295408773) (lf 3422871575) (lf 16980353237) (lf 3244381)) (node (lf 990879889287708812) (lf 1728707) (lf 136904835915945) (lf 1597603))) (node (node (node (lf 9463472261) (lf 138555109113976) (lf 9463472261) (lf 9463472261)) (lf 468400752277372936) (lf 14027448463) (lf 141303956185273)) (node (lf 927837190414786694) (lf 11745419407) (lf 136904298930391) (lf 3277077)) (node (lf 14429659287) (lf 4094124083) (lf 123709890961617) (lf 3211631)) (node (lf 53328528744465) (lf 5839052807) (lf 1639370194860736556) (lf 16912769148))) (node (node (lf 9597689991) (lf 8560118005452542083208) (lf 123709085556881) (lf 2056411)) (node (lf 3025491222364862709779) (lf 11879702673) (lf 8255168603) (lf 3309861)) (node (lf 119309428007063) (lf 8389107757) (lf 129757943185604) (lf 98965710602256)) (node (lf 319523) (lf 5436383241) (lf 16040911023) (lf 123157382692916))) (node (node (lf 1677795333) (lf 3288703013) (lf 8043744303020015894674) (lf 1153060608667254972)) (node (lf 10182981059645284720658) (lf 33538661834789) (lf 12839492374438441861196) (lf 3326257)) (node (lf 12550627475) (lf 4228358193) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 99517145063557) (lf 1794253) (lf 17248690353) (lf 1597547)))) (node (node (node (node (lf 1597575) (lf 15033262176) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 13758931085) (lf 2056371)) (node (lf 11610988677) (lf 7449485359) (lf 51682885550102) (lf 3195139)) (node (lf 1237015) (lf 3355754518) (lf 53332690001999) (lf 3244383)) (node (lf 10805797015) (lf 5167947781) (lf 16712016041) (lf 14362632278))) (node (node (lf 11074117765) (lf 92919941079177) (lf 1071971074416623758) (lf 1153058410315186360)) (node (lf 114908697059465) (lf 16040452239) (lf 123709622493337) (lf 3277079)) (node (lf 963853893275631750) (lf 12819341499) (lf 1153045214430691536) (lf 3309935)) (node (lf 1319065) (lf 127008023109831) (lf 16980484301) (lf 116559507521576))) (node (node (lf 11208351879) (lf 368675) (lf 1728595) (lf 68727731888189)) (node (lf 12013756563) (lf 11879653521) (lf 14698569883) (lf 3227943)) (node (lf 119309428072601) (lf 139100906021045) (lf 129757942939812) (lf 117657408552976)) (node (lf 1368227) (lf 57179302821896) (lf 16040911055) (lf 136351522422836))) (node (node (lf 2751668233) (lf 7315234853) (lf 50583239802900) (lf 140754267586750)) (node (lf 99516071190675) (lf 29140413874196) (lf 15101305051) (lf 3227973)) (node (lf 14698373275) (lf 4161241136) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 12148121765) (lf 1925327) (lf 1153052362329948336) (lf 16912449603))))) (node (node (node (node (node (lf 548869) (lf 14227955796) (lf 548869) (lf 548869)) (lf 3154452519) (lf 6241787981) (lf 1007667)) (node (lf 84122371432581) (lf 15906250925) (lf 990910679573217476) (lf 2105597)) (node (lf 10268876933) (lf 846777897163571364) (lf 139103322218709) (lf 3244363)) (node (lf 12684845197) (lf 1597507) (lf 7047274537) (lf 11274616867))) (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 6376005711) (lf 2040055)) (node (lf 113809185431687) (lf 7449600047) (lf 1108004270019068054) (lf 3318163)) (node (lf 5838675991) (lf 136901614182553) (lf 53332690051105) (lf 3228003)) (node (lf 87971266216078) (lf 13758931077) (lf 1007723) (lf 876579))) (node (node (lf 1105927) (lf 101716705222821) (lf 53331750395921) (lf 8389615707)) (node (lf 7674638256168252850316) (lf 3288703017) (lf 1117012018962530456) (lf 3211553)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 9445746396616225063072) (lf 3277179)) (node (lf 15100813457) (lf 1035945575395639430) (lf 15906480301) (lf 15771959336))) (node (node (lf 7305658333200028598407) (lf 1417379) (lf 5839151123) (lf 141304224768189)) (node (lf 46732801122323) (lf 483379) (lf 68725987057755) (lf 3195179)) (node (lf 7969822186296669536392) (lf 16980091053) (lf 495453140528414758) (lf 136349106503696)) (node (lf 29139809902597) (lf 647235) (lf 17248936169) (lf 14362894422)))) (node (node (node (node (lf 548883) (lf 123159664394326) (lf 548883) (lf 548883)) (lf 56627600613383) (lf 7315628109) (lf 67076786634802)) (node (lf 756683911430455428) (lf 12684992653) (lf 990910679573102740) (lf 2105569)) (node (lf 117108257235077) (lf 846777897163456660) (lf 16980386013) (lf 3178833)) (node (lf 14832607381) (lf 811075) (lf 15638257833) (lf 548899))) (node (node (node (lf 4630683653) (lf 16644923512) (lf 4630683653) (lf 4630683653)) (lf 57727649128485) (lf 7449862223) (lf 2023639)) (node (lf 11745222791) (lf 11879702671) (lf 123709622509781) (lf 3178773)) (node (lf 10268893331) (lf 136351858360472) (lf 53332622934048) (lf 3244397)) (node (lf 104463940632718) (lf 5839118407) (lf 2056427) (lf 16643981347))) (node (node (lf 2617434119) (lf 6789194545579406164104) (lf 123709085573265) (lf 2072827)) (node (lf 1543675923) (lf 11215841098488869093392) (lf 6376104027) (lf 3195173)) (node (lf 17593863929864) (lf 68723570860085) (lf 15906709701) (lf 9663963152)) (node (lf 123705863905425) (lf 5436399625) (lf 1648378493627121710) (lf 13087703092))) (node (node (lf 2751537159) (lf 1925307) (lf 14698602707) (lf 1153060609606910140)) (node (lf 46732801122309) (lf 12550824083) (lf 68725987057741) (lf 3326251)) (node (lf 1269907) (lf 516143) (lf 128108608413863) (lf 92369177608216)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 17248919761) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 136353804124246) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 15906513101) (lf 2023603)) (node (lf 112709673787525) (lf 1433647) (lf 51682885648454) (lf 17249018081)) (node (lf 14295670933) (lf 4228177943) (lf 16980353229) (lf 3277149)) (node (lf 990895282853200020) (lf 1859779) (lf 2040041) (lf 14227767331))) (node (node (lf 10000343173) (lf 468400752277356552) (lf 16040714439) (lf 141303956054201)) (node (lf 1187857) (lf 16040452263) (lf 123709622509721) (lf 3293461)) (node (lf 118207768879239) (lf 8254890043) (lf 141302345474265) (lf 3244399)) (node (lf 6509830169) (lf 6912794631) (lf 2072813) (lf 98967321215016))) (node (node (lf 10134560903) (lf 8560118009301034123400) (lf 14027432081) (lf 2056379)) (node (lf 10134659219) (lf 97318390276241) (lf 14832853203) (lf 3326245)) (node (lf 119307280490633) (lf 68723570810925) (lf 129757943185572) (lf 9664225296)) (node (lf 417827) (lf 7046995977) (lf 1958095) (lf 126455917625396))) (node (node (lf 2751537157) (lf 4094042157) (lf 1744981) (lf 17249034479)) (node (lf 83418980840614172431630340) (lf 33538661720085) (lf 12839492372788973043788) (lf 3277117)) (node (lf 14698111123) (lf 4228358177) (lf 9076870068535266394278) (lf 116558433779736)) (node (lf 12148088997) (lf 1925325) (lf 1153052362330144976) (lf 1925315)))) (node (node (node (node (lf 1335443) (lf 15772418144) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 15906611405) (lf 1859795)) (node (lf 13758472325) (lf 4228243495) (lf 135804250415303) (lf 3227907)) (node (lf 1677910035) (lf 4161060886) (lf 1576312652513886286) (lf 3277151)) (node (lf 12819112087) (lf 5704818693) (lf 1925227) (lf 15033172003))) (node (node (lf 13221601413) (lf 101716705222823) (lf 1712209) (lf 1153058410315055288)) (node (lf 114909770817673) (lf 8781505959783715618958) (lf 136903762026649) (lf 3293463)) (node (lf 1253401) (lf 12685107355) (lf 1013430876934635680) (lf 3342703)) (node (lf 1319057) (lf 118211393151111) (lf 16980484269) (lf 117659019165736))) (node (node (lf 13355835527) (lf 483373) (lf 5839167571) (lf 68727664902236)) (node (lf 7748434236364146507923) (lf 1466419) (lf 16846119067) (lf 3260711)) (node (lf 119309428007049) (lf 16980091067) (lf 1892455) (lf 123154966773776)) (node (lf 1466531) (lf 57179973926920) (lf 16040911023) (lf 138550545711156))) (node (node (lf 79790579942186610048679940) (lf 7315365933) (lf 46734747664404) (lf 140754267521214)) (node (lf 117108257235091) (lf 32988905898004) (lf 139103053766869) (lf 3293509)) (node (lf 10805797013) (lf 4161241120) (lf 9076870067985174806694) (lf 10201423896)) (node (lf 11611185285) (lf 1794243) (lf 1153052362061512880) (lf 16913031292))))) (node (node (node (node (node (lf 155655) (lf 15772319828) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 7315529805) (lf 811091)) (node (lf 92918464454789) (lf 12684992677) (lf 990910679573217428) (lf 17249050849)) (node (lf 12147957909) (lf 846777897163571348) (lf 15101305045) (lf 3260747)) (node (lf 14832328845) (lf 565315) (lf 8121032745) (lf 11275624488))) (node (node (node (lf 2483101701) (lf 136354877866086) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 7449747535) (lf 16712130791)) (node (lf 11745239183) (lf 4058562945784431820814) (lf 9076770979996205891734) (lf 3326211)) (node (lf 5838659603) (lf 101716906541208) (lf 53332689952801) (lf 3309923)) (node (lf 104464343318678) (lf 14295801989) (lf 1941739) (lf 1925155))) (node (node (lf 1543577607) (lf 128104984289445) (lf 6510223377) (lf 8389615675)) (node (lf 7674638256168252850312) (lf 26941055115281) (lf 1117015867454570648) (lf 3244321)) (node (lf 17593863946260) (lf 1548349) (lf 1859683) (lf 3309947)) (node (lf 10805780625) (lf 5436399685) (lf 139104127393965) (lf 136350717116456))) (node (node (lf 1122313) (lf 1925293) (lf 14430150867) (lf 141304224653533)) (node (lf 29138736029701) (lf 417811) (lf 68725718605909) (lf 3244331)) (node (lf 7969822190145161576584) (lf 1135011022429913260) (lf 468430992672604198) (lf 138548129792016)) (node (lf 29140078338053) (lf 745551) (lf 16040927441) (lf 15033172035)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 7315496973) (lf 2056439)) (node (lf 756688309476966532) (lf 15906349229) (lf 1761367) (lf 17249050873)) (node (lf 117110136316053) (lf 4228276263) (lf 139103053717709) (lf 3211601)) (node (lf 14832607373) (lf 1614019) (lf 16712016103) (lf 1597475))) (node (node (node (lf 4630814725) (lf 16912449643) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 14027448519) (lf 16577781975)) (node (lf 13892706439) (lf 16040468655) (lf 136903762043093) (lf 3195157)) (node (lf 118207768879251) (lf 1531963) (lf 53332622835744) (lf 3309933)) (node (lf 1318945) (lf 6912860231) (lf 1941613) (lf 16644333688))) (node (node (lf 4764917767) (lf 8560118009301034123428) (lf 14027448465) (lf 16980599003)) (node (lf 3422724115) (lf 97318524493969) (lf 8255152219) (lf 3227941)) (node (lf 101715094462601) (lf 4094074925) (lf 15637979301) (lf 10939924496)) (node (lf 1335331) (lf 7047012361) (lf 1958119) (lf 116560312827956))) (node (node (lf 22541129293829) (lf 1053944579064430754) (lf 14430134419) (lf 1153060609606779068)) (node (lf 10182836929063844724740) (lf 837768498751226002) (lf 68725718556749) (lf 3178801)) (node (lf 1532059) (lf 1564859) (lf 127008828350631) (lf 98966247473176)) (node (lf 95119098552453) (lf 1695949) (lf 17248886993) (lf 876611)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14832738501) (lf 2056419)) (node (lf 11611021453) (lf 3288719399) (lf 51682885648406) (lf 3162371)) (node (lf 117110136283269) (lf 4161159206) (lf 9298167940976811344076) (lf 3342685)) (node (lf 990895282853200012) (lf 1613893) (lf 1908905) (lf 14228414548))) (node (node (lf 11074084997) (lf 97318121824421) (lf 13893165199) (lf 136904835801273)) (node (lf 44533509398537) (lf 12819226767) (lf 136903762043033) (lf 3326229)) (node (lf 14429642899) (lf 4228341787) (lf 123709890961569) (lf 3260783)) (node (lf 6509830161) (lf 56630687948871) (lf 1941709) (lf 11274838056))) (node (node (lf 11208302727) (lf 8560118009301034107016) (lf 15101206673) (lf 16846119099)) (node (lf 10403094675) (lf 11879686313) (lf 16846135515) (lf 3162407)) (node (lf 119309428007061) (lf 11658900734477227950124) (lf 127558517031076) (lf 13087408144)) (node (lf 811043) (lf 57179973926980) (lf 1958063) (lf 12080472116))) (node (node (lf 1677860873) (lf 7315267629) (lf 51132995510293) (lf 140754267586798)) (node (lf 10182981059645083369476) (lf 32988906012708) (lf 123709890978005) (lf 3350935)) (node (lf 14698373275) (lf 4228259873) (lf 8781695141208057757862) (lf 117657945423896)) (node (lf 11342749829) (lf 1695939) (lf 1153052362330144944) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 1035923583082487970) (lf 8707854109071898083468) (lf 1859763)) (node (lf 13758734477) (lf 3154436111) (lf 119311441649815) (lf 3252619)) (node (lf 47830433718291) (lf 101716973658265) (lf 1576312102422495310) (lf 3293535)) (node (lf 12819062935) (lf 11953868503918561476612) (lf 893035) (lf 15033720928))) (node (node (lf 13221666949) (lf 101716168335497) (lf 6510223439) (lf 1121531562716496056)) (node (lf 6493974569610265067656) (lf 1450033) (lf 136904298930329) (lf 3326231)) (node (lf 18143619768341) (lf 16845873339) (lf 1153045214430691488) (lf 3252619)) (node (lf 1843361) (lf 127008023044231) (lf 15906480301) (lf 123156577386536))) (node (node (lf 11208417415) (lf 876603) (lf 6107603027) (lf 68727664902204)) (node (lf 1220629) (lf 434227) (lf 1126020867820241050) (lf 3309863)) (node (lf 6789122479188201341064) (lf 12685058221) (lf 57731273252903) (lf 126453501706256)) (node (lf 1859747) (lf 57179973910536) (lf 16040714415) (lf 14227767363))) (node (node (lf 84122371432583) (lf 11879686309) (lf 50583239688212) (lf 140753999085758)) (node (lf 12147925139) (lf 101716973740197) (lf 14832853205) (lf 3342661)) (node (lf 14832378011) (lf 34088887386144) (lf 1908841) (lf 15771828248)) (node (lf 12148056197) (lf 1053962173398220994) (lf 1153051262549885104) (lf 117661971955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1252325c5a50c95 0x146c24a48358762 0x144c3384837876e 0x20ee07581469073) (w 0x4440fc835f0619 0x4440f9830c907b 0x210622e8496907f 0x210e14382890321)) (q (w 0x211632e860308f1 0xbe2423c41b0141 0x212e16f884981d6 0xc6a426c62d0941) (w 0x126a427c5670c12 0xaec05948518762 0x2156092814690a7 0x19da42bc1f50615))) (q (q (w 0x52a42cc6130c32 0x181418c485b80ee 0x217e305849690bb 0x19aa430c2df0631) (w 0x117423d48638c9a 0x219e31684a490cb 0x3fc0c848698266 0x4c4010486b82da)) (q (w 0x184c254486d825a 0x1ce436e44a38946 0x1b7634188628953 0x1f72437c7db0fba) (w 0x16d440548718b6a 0x21d60e1816690e7 0xaf243bc10f090d 0x1d0c38148798bae)))) (q (q (q (w 0x21f6326866e90f7 0x1f1a43fc45d0929 0x582440c31f0646 0xdc413748838386) (w 0x221e3418638910b 0x1f6a444c5b50aa5 0x220644087b5064a 0x9ba445c64d0cd9)) (q (w 0x1a1c43e488d842a 0x22460dd81a2911f 0xc5a35cc6b90255 0x69214fc2a3053e) (w 0xb7c17d42a38376 0x1a9635286bc9127 0x1c2235ec203062d 0x9841f686eb0e42))) (q (q (w 0x16a42eb826e912b 0x22661758306912f 0xd1c337489b8206 0x1aa4376489d89c2) (w 0x119c24346ed84c2 0x22861b1866e913f 0x1f3a451c1bb02c1 0x121a452c1070212)) (q (w 0x1aa435f48a78a26 0x1ebc3fc80208d7f 0x22a62dd86728ff3 0x117423e48ab8a2a) (w 0x144c32688a0915b 0x1894341863a915f 0x22ce27587829163 0x94a45ac3210c75))))) (q (q (q (q (w 0x137a45bc1d903b6 0x182c23e48b98c9e 0x1bae37582609177 0x150a45ec6250c79) (w 0x136429f48bf8386 0x230e28688a09183 0x21b2462c2d70bfd 0x231e099879b0fca)) (q (w 0x21b63f0879710d9 0xe0a464c5af0aa9 0xe9c24448cb835e 0x233e23384a4919b) (w 0x154a468c6190d01 0x1f3a469c411082a 0x17e246ac7750646 0x1d0437148d78b6e))) (q (q (w 0x236607882610d5a 0x1a0232bc6570c45 0x237618b88db86d2 0x1cca46fc3510cc1) (w 0xf5a470c3ed10f6 0xda418b48e3872e 0x237616f88dc91cb 0x189c473c6890c71)) (q (w 0xb7c18b48e98ada 0xc84476c76f11d7 0x19fc1b482b1043a 0x23be10181db0c4e) (w 0x23ba478c64d0ced 0x1cfc34e48ef8c6a 0x23d600786e711e7 0xe7a47bc3970aa5)))) (q (q (q (w 0xfb438086990df2 0x9ba47dc4e511f3 0x138424548fd86c2 0xd6e1ad88fc91ff) (w 0x1c1247ec3ab07ad 0x23ce1f6800f11e6 0x8c2480c5af0cbd 0xd4432f4903805e)) (q (w 0x241e101831a920b 0x18ea484c2df05ed 0x23a4477890b8d12 0x15c42b680630c4e) (w 0x23be1cb847891d3 0x137a486c17109bd 0x11b432781710a02 0xd741b2826e921f))) (q (q (w 0x1552489c1991223 0x1aa4353491583ea 0x1aa617580dc8d4f 0x197248bc0df08fd) (w 0x16bc32e48c99192 0x246e0ed821c9233 0x23dc23c491d80c6 0x226607f889891ef)) (q (w 0x188a48fc1e10aad 0x130c31c49218c9e 0x24961cb85569247 0x19fa493c6430cc1) (w 0x18c0ed821d0562 0x24ae1c883c09253 0xffa464c4eb1191 0x17f42fb842f0b7e)))))) (q (q (q (q (q (w 0x49418e492d8722 0x87411c88c8925f 0x19fc32182b10c76 0x18c0ed86270cee) (w 0x23262b785710ada 0x24c62fe82850be9 0xdf2499c4af0c71 0x24de1a88935836a)) (q (w 0x87419089330f9e 0x18ec33f83690562 0xdf249cc06303b6 0x6d43e8893b86a2) (w 0xda4158821d0642 0x76c49c863b0cfe 0xda4497493980c6 0x15c449c82030cfe))) (q (q (w 0x23a446486270ada 0x24e632a826e9193 0x126a49ec3510705 0xb7c18d493f824a) (w 0x250e0de87549283 0x212a4a2c11b0295 0x1a74007494786a2 0x6cc298469d8d3e)) (q (w 0x25261cb88448d3f 0x195a4a5c16f034d 0x102c32e465788da 0x1a6439585b2929b) (w 0x9ba4a7c3ed0e02 0x3ac4494951842e 0x23d647a826092a7 0x14c24aac07b07b9)))) (q (q (q (w 0x7844924957888e 0x256630282f8924b 0x237e46f835101d6 0xb7c17c495b8f6a) (w 0x188a4afc35112bb 0x237a4b0c65505da 0x1a24464496389d6 0x1b9e373826092cb)) (q (w 0x19724b3c609062d 0xf6a4b4c47b0c06 0x1c141f6496b80f6 0xd7c1ac826e8e0b) (w 0x25be301866092db 0x194c486497188f2 0x9bc2e2855492e7 0x194c32a823907fe))) (q (q (w 0x19fc1588677043a 0x18c0ed83910c76 0x189c418868912eb 0xeec2b785710ada) (w 0x25dc478868312ef 0x5324bbc5710c4e 0x25944bb497981d6 0x25ee07582fa92ef)) (q (w 0xa4a06dc0db05dd 0x2440cc42ef812e 0x25fe16e830a92fb 0x1d424c0c5c30ce1) (w 0x15524c1c07b00ee 0x13a423c49858b86 0x1a6434b800e930f 0x1a6609284988d2f))))) (q (q (q (q (w 0x205c22e88e90756 0x117434c498992ee 0x24e62d689389317 0x1a024c6c4eb0a59) (w 0x25944c4498f8ca6 0x2646090814a9313 0x26224c9c1b510a9 0x193433c49898d06)) (q (w 0x25dc4c48922932b 0x15b4290862708ea 0x25de073814c9247 0x1a0c313857111e1) (w 0x265e0de81989313 0xc6a4ccc1250635 0x4944cdc4990c16 0x267e1d38556933b))) (q (q (w 0x17e24d0c60b0931 0x259440549a38aa2 0x2402491c9231312 0x18c495490186a2) (w 0x26960b6819492cb 0x19824d3c0970189 0x3124d4c2f90c0a 0x111c29749ab85b2)) (q (w 0x26be1d3848c935b 0x122a4d8c11b0355 0x3724d9c2f901be 0xdbc34049b582da) (w 0x205c101899c936f 0xeac1dd86891192 0xf02464c98911d2 0x232434483911266)))) (q (q (q (w 0x189c031856d1246 0x23260e080c68783 0x302474c91f0461 0x22c0634923810a) (w 0x26e634188f09313 0xacc4ddc2b10355 0xc940ad8153043a 0x76c344863b0c72)) (q (w 0xf042b680630c4e 0x26f60dd81628783 0xac44dfc1bb0355 0x270e08d84989383) (w 0x147c1f6887b0e31 0x248e048892290f7 0xa0419ec33d06cd 0x19544db49c58326))) (q (q (w 0x270e4e181aa936f 0x6924e3c2b30165 0xb2c1c149c982da 0x273627585309397) (w 0x14c24e7c3230c7d 0x7fc18449d1836e 0x262616d898893a7 0x8744eac3250c75)) (q (w 0x18c0ed867f0562 0x23b649788ec843b 0x24be27081af0a81 0xda447688eb0fa1) (w 0x24a445a82030cfe 0x23b62b886270ada 0xeec33b85ad12e9 0x15bc2b6862711da))))))) (q (q (q (q (q (q (w 0x15b42b8821d0ae2 0x78417e421d8c4e 0x155c20c85548adb 0x15c6217853c8adf) (w 0x872476c07b0465 0x119c244421d8d12 0x126430385629253 0x275e05881a892eb)) (q (w 0x6624ecc0a7018d 0x177413749db812e 0x277e23684a093bb 0x15624f0c58b0c75) (w 0x181c2b349e3872e 0x279e2a5857493cb 0xc224f4c20b0ad1 0x27ae0858169006e))) (q (q (w 0x58a4f6c44b0a85 0xc324f7c167006a 0x279424c49f1820e 0xd160b7834493e7) (w 0xc324fac4ad119d 0x15624fbc035006e 0x16d433649f98b5e 0x27f605681aa93f7)) (q (w 0xc124ffc10f0911 0x187c1844a018c3e 0x281623389fe9407 0x15d2353c6a7001d) (w 0x18bc2bc4a078c56 0x1562504c54b0b12 0x1e41ef4285850a 0x28361d884989417)))) (q (q (q (w 0x10ea507c3b10ad1 0x165431d4a118152 0x28562a585729427 0x24e250bc0390911) (w 0x286633f867b0bae 0x194c2be87ed07fd 0x286e33b85ad0c2e 0x286250ec3690cf5)) (q (w 0x18ac2e789b7110a 0x288630b8558943f 0xdbc33d4a238cd6 0x19fa512c93904de) (w 0x214a33ec67d0c1e 0xf4423467f8872 0x214e02d89c6908f 0xf0a10fc1db043d))) (q (q (w 0xe4c23943c38722 0xea61c783a888e7 0xf12110c1db0441 0x76410043c58722) (w 0x24ce31489328403 0x281206dc34301b5 0x167c2d949c78962 0x84e0e982128b67)) (q (w 0x17321cfc387073d 0x16842e545cd8b42 0x15262d185488b97 0x7aa0f4c1d103d1) (w 0x71c49141eb83a2 0x24b6133892c9247 0x3a351c6a3001d 0x1a84007469b8d36))))) (q (q (q (q (w 0x1a863718260801f 0x982371c6e504c1 0x1c041f642618dd2 0x1ba638183ec8dcb) (w 0xfb2380c70707d9 0x1c2c1f647038e12 0x1c1e392854887db 0x1522384c7290a91)) (q (w 0x1d1432545498e4e 0x1c963a4864a8e17 0x1b5a325c7470c95 0x1d0435046d78e82) (w 0x1b963a086e48d43 0x1b32357c7430d5d 0x1d0c34d46cd8e86 0x1b8e3a186e28d37))) (q (q (w 0x1ac2374c7430dd1 0x1cfc36746b18e7e 0x1b6e39f86da8d9f 0x1c1a37dc73f0df5) (w 0x1ce436847078e7e 0x1c9e39c87368da3 0x982007c739001d 0x1ce438042618e72)) (q (w 0x1ad639086b48e03 0x1bf2364c7210d91 0x1c8438f46fd8e42 0x1a8e39086a28e3f) (w 0x1b52381c7210e05 0x1bdc36046d58dee 0x1b8637b86e08d83 0x1bca35bc6f70d6d)))) (q (q (q (w 0x1fd401046f38dee 0xfde1fb80208def 0x821c9c3930041 0x1e3c010438f871e) (w 0x1ca63f980208e43 0x821c2c3850041 0xe5401043918722 0xfc61f88020872b)) (q (w 0x821fec3fd0041 0x1f8401047378f72 0x1cfe3fe80208e73 0x823a0c7e50041) (w 0x1dcc01047438fda 0x1d1e3f480208e8b 0x823a4c7cd0041 0x7c1ff40218eae))) (q (q (w 0x1d5e3c983fe803f 0xffa00ac01507fd 0x1eac3ab401b8036 0x1bde3d586f687ff) (w 0x1c8206dc1dd01b5 0x1ea43944721839e 0xe163c883848e53 0x1c221cac1df0729)) (q (w 0x75c2a4470983ae 0x1c1e0eb87068a93 0x1ce239bc7870e6d 0x1ecc39f47398f2e) (w 0x1d063cd87408e7f 0x1d123a1c7a30e85 0x1e7c3a347458ed6 0x1d263c587488e8f)))))) (q (q (q (q (q (w 0xbea010c74f0041 0x27e4331474f8c12 0x1224270861d0eaf 0xb8447a4773891a) (w 0x7c3fc478f85c6 0x1e4e41680150036 0x17d62db84510be9 0x1ee60fa82eb0611)) (q (w 0x1f3607e810d0e6d 0x17da3f0c3b10fa9 0xecc34e47e58b9e 0x1fa624b849b08ca) (w 0x14ea3f6c1f30611 0x11ac1c747f38896 0x1ff624688770feb 0xc62502c3970915))) (q (q (w 0x117c4794a2785ba 0x22ec17c48f388c2 0x81c10688f49177 0x28a6326867a840f) (w 0x1592515c11d0d39 0xba41a24a2d8416 0x74c0e8822e868b 0x28c609b80dc945f)) (q (w 0x5b41758a3388de 0x289c1854a3581fe 0x28de1738318944f 0x37c23e4a39823a) (w 0x28f627184789477 0xc6251fc62d1451 0x98437a4a418c16 0x28c0d5435786ae)))) (q (q (q (w 0x290e00786b28deb 0xe12522c20b0acd 0x121a523c103022e 0x292e2898a49822a) (w 0xc6a526c0910191 0x138423d4a4f8412 0x25c05f4a518ce2 0x28ae0908a2a94a7)) (q (w 0x23fa52ac07b0295 0x197c41748ff81be 0x121a52bc59f0b4a 0x169432e4a5981be) (w 0x2976172860c94b7 0x1b4a52fc6470cc1 0x1a02530c1eb0d46 0x4e43fc4a638c5a))) (q (q (w 0xe1c23c4a65826e 0xcb41864a678716 0x29ae1d583dc94d3 0x1c32536c6a10ddd) (w 0x1a14478470d8dca 0x25fa538c5cf14df 0x1a1451f497f83c2 0x29d6304856694e7)) (q (w 0x29de14c82970639 0x296a53cc62d0955 0x7441184a5b8b3e 0x9d43314a7b83a6) (w 0x29fe1a58a5e94fb 0x159a521ca4301ed 0x3a40a64a81809e 0x10b42b14a8380e2))))) (q (q (q (q (w 0x1345404a858852 0x2a1e2e785fc9503 0x13d2544c07b0461 0x1c0434e871501c6) (w 0x173c33e4a8b8e0a 0x2a3e233848a951b 0xe3a548c0cd1485 0x1ec0a64a938082)) (q (w 0x2a5e22383de952b 0x8c254cc0691321 0x2a761058a9b8056 0x29f254fc5b30cb9) (w 0x173c3404a7d84ee 0x2a8e08a848a9543 0x7645494aa588ce 0x2a9e32186809527))) (q (q (w 0x222a554c5d511e1 0xd861b08aab8b7a 0x312556c4170085 0x10ea557c0a9089e) (w 0x2a422785d10776 0x2ace342887c9563 0x211620184071089 0x198255ac35311e9)) (q (w 0xb143754ab78c8a 0x1a141b04ab98582 0x5400d87409577 0xe0255ec813003e) (w 0x185c3404abf86da 0x2b0e23384aa9583 0x1e4a562c45f08f1 0x8c2563c5150a02)))) (q (q (q (w 0x2ac0634ac98416 0x2b2e1d584a28157 0x302566c0910189 0x2b3e054844f037a) (w 0x2892568c6510cd9 0xd8451f88f10572 0xd6c2de866c86c3 0x185c2b94ad384de)) (q (w 0xdc450c4ad58cee 0x2b661af896d15af 0x121a51ec45f1479 0x24ca56dc467095e) (w 0x1a0c4454add8d12 0x2b8621a868095bf 0x19da222c4450a61 0xc22571c5a90b5a))) (q (q (w 0xeac2554ae58c36 0x129a574c11b15cf 0xd4c1c144a7877e 0x15cc15a891a95d7) (w 0x40c2444aed8af2 0x784105822e95df 0x2bce27088a095e3 0x19e257ac46f0725)) (q (w 0xb4c49c826f06de 0x143c4314af785b2 0x29c06248638b76 0xdc433c4af985a6) (w 0x28c05f4afb8bae 0x2bde57b85fc95fb 0xc2a57fc62511cd 0x1dc54b4b0185d6)))))))) (q (q (q (q (q (q (q (w 0xf5c214852e952f 0x4541854b03887e 0x2c1e53387de960b 0x26dc16b82d104dd) (w 0x2a142974b098bf2 0x2c262e78b089617 0x942536ca6d0599 0x83c18b4b0d8442)) (q (w 0x84418d4b0f86da 0x1b9c3518a2b1623 0x108c2b14b138dd6 0x2c2e5858b15884e) (w 0x1732584c5911611 0xe1c1eb4b178e66 0xb241c14b198712 0x2c762e485649637))) (q (q (w 0x198432186010d02 0x15cc10e8574963f 0x12dc31e421d8c4a 0x1a4431e4b218c52) (w 0x22f634588bc9647 0x2c9609681310e6d 0x156a593c5af0ab5 0x12fc45e4b298b6e)) (q (w 0x2cb604281689657 0x2cbe314846f0949 0x4c4598c0850e6d 0x4c40b34b33825a) (w 0x1f0259ac07f0382 0x1540b44b378b02 0x280c2ab4b3982c6 0x2cf604b80c89677)))) (q (q (q (w 0x122a59fc6110aad 0x279441a4b4188d2 0x16e40fd85549687 0x19c42a8848a968b) (w 0x1546183861b0c42 0xf062b983c10ae9 0x284a5a3c54b0aa9 0x117441a4b498d12)) (q (w 0x414042815e9697 0x162c2a58552969b 0x29c15480be969f 0x3fc39b4b519236) (w 0x284e3478a1296a7 0x189c2c5854b0781 0x47c09186a68783 0x1fa638283ed0fd2))) (q (q (w 0x274a5aac6251451 0x12b444f4b578222 0x2d6e14080be96b3 0x14b25a9c11116a5) (w 0xe0a5aec4e50a32 0x11ea5afc35314fa 0xc5a268c4cd09a2 0x1d525b0c1d303aa)) (q (w 0x10f422b83d900ee 0x1a625b1c3870712 0x11f25b2c38b0712 0x2d9e1c3838b01d6) (w 0x121a5b4c54b0fd5 0x299a5b5c485007e 0xbac5494b6d89d6 0x51a5b7c30d060e))))) (q (q (q (q (w 0x11f43ef4b71836a 0x2dd606b838496e7 0x18325bbc1c30a7d 0xe341c58b7985be) (w 0x2df62eb867c96f7 0x2dfe33e82bb0355 0xe125bac10d16e9 0xc1c18682eb03fe)) (q (w 0x2e0e25d88769703 0x12b45c2cb650fc5 0x2e2634c87e2970f 0x2e2e06b81130709) (w 0x16d45c6c6850cd5 0x2e460e2853c971f 0x2a825c9c4570a81 0x15ac3f58b958c56))) (q (q (w 0xe341f283890b9a 0x2e66376873d172f 0xda43f7878d16be 0x107a5cdc36b06da) (w 0x5428883a308aa 0x198c04880a90b5e 0x2e6c0db83750eaa 0xda40dd81ab0fe2)) (q (w 0x9bc05387549737 0x1fc43c882710592 0x149432d83831732 0x5b40d583851736) (w 0x1834321816f0376 0x125408d8311062a 0x1e341c583890932 0xdb41b4838d0fde)))) (q (q (q (w 0x29c4894b9b86d6 0x244e3f887910122 0x19fa5cec6850cf9 0xe145ce89c31226) (w 0xe240dd816d0a26 0x270e5ba83690716 0x2e625cec1ff0615 0x2e663f7878d0592)) (q (w 0x1f7c5cd89c30ff5 0x1c2c3938b969387 0x126418883150c1a 0x270c5b687fb0c9a) (w 0xe241b4836d06d6 0xfa61f4838d0716 0x541b880b10355 0x66404d809d04de))) (q (q (w 0x6ec0b68347070a 0x149408d837d02de 0x2c1c43f849909c2 0xe243ef88ad01be) (w 0xe1c1c587f10f22 0x19345c7470b87d2 0xc324e1c5130e4f 0x2e5e18f8b8f83ea)) (q (w 0x2e6e31585cf0ced 0x2e7e0b889c30e15 0x149453e829711b1 0xdf41bd82f90c8e) (w 0xb7c1a888eb0c1a 0x143f7878d0716 0x2c62002c38d001a 0x57c18f87b70b0e)))))) (q (q (q (q (q (w 0x1d540b68385010a 0x2dd40d781b70a4e 0x2a422a8014801b 0x21404880bf0192) (w 0xafc3f882cb0eaa 0xc7c41f48d98376 0x5b41c288d90f6e 0x341c0837d068e)) (q (w 0x125408d80050f96 0x11d45cf87fb0932 0xe2c1c483e90e16 0x2aca006c13d02e2) (w 0x270c1f4cb0709c2 0x1c2e3fd837d068e 0x21a246cc33514b9 0x1f7c434c4670962))) (q (q (w 0x1c2e3f1870b16da 0x244c48882d3017d 0x1fec58384e10332 0x58425887df16da) (w 0xe140828091010a 0x6bc0db875502da 0x244e09987f10f22 0x1f7c5b68a730ff5)) (q (w 0x244c385836910d2 0x1f9c00687e30fce 0xe2c1c48498801b 0x244e2c387b68e17) (w 0x1504228844b0029 0x340e187f10d1a 0x5b41c24b7582e2 0x16d43354b7596ea)))) (q (q (q (w 0x2c225d0c64d173f 0x12ec5834b098c56 0x8dc2ba4ba389c2 0x2e9e2ea867c974b) (w 0x112c00f80150709 0x342838b749753 0x2eae2708a66801b 0x2dd40068bad8fbe)) (q (w 0x2eac28387de801b 0x2eae2c383da96eb 0x1e45d7c3870712 0xe341c48a449763) (w 0x2ea62288ba89767 0x222a5dac07b175d 0x2ed43db4bb78b6a 0xe125ddc1f51773))) (q (q (w 0x7a206bc0d70222 0x165c4cf4bbd8d9e 0x6241858a690c3e 0x2efe0ff83a7151e) (w 0x2f0630f85970aad 0xf6c2ab858116d1 0x61402180670496 0xe245e089d30616)) (q (w 0x2ed43db81ff070e 0x1dc060875496d3 0xe2458c83db087a 0xeec5044bc1870e) (w 0x2f042c087eb042e 0x66400a896d0162 0x2da401c803d074a 0x1fc43c88bb50f6e))))) (q (q (q (q (w 0x2db43f381bf09c2 0xe145df87df160e 0x2d943f1863102da 0x156a06bc0d70ee2) (w 0x2ed42d787b70b2e 0x78454784e10cc6 0x5b41c282f7074e 0xd445b387df1716)) (q (w 0x1f8c06b87cb05be 0x340b8877116ca 0x119c5c240d78ff6 0xc2c0f9832c96d3) (w 0x16ec3354bbf860e 0x14344474bc189c2 0xfa25e2c3631787 0x1f2c1f4c36308ea))) (q (q (w 0x2efa5e3c77116ce 0x270c3ef4bbf948e 0x3600680d7178e 0x2e2c2898adb1711) (w 0x2dc206bc38b0712 0x144c4d74bc781be 0x35c3b884bd021a 0x170433840d7870a)) (q (w 0xd8c0888b9c9793 0x2f36321860c9797 0x1fda5e7c38d0716 0x19ba5e8c00d0d06) (w 0x2f3e16f8bd1179e 0x525e8c64d15f5 0x19ac4ca85df0b82 0x1fc4312864d06e2)))) (q (q (q (w 0x2f3c48884e10d06 0x299c2708bcb0f96 0x1f7c1c287f10f22 0x5c400687f701ae) (w 0x1a443128bd081af 0x2f3e2598b849797 0x2b4a461c6911185 0x1e4421e80c505a6)) (q (w 0x22d43db4bd38fe2 0xf5c1ec857f00f6 0x255c3aa80a917a6 0x2f4e0da83870712) (w 0x2f563b883231701 0x61c0bf801517a6 0x1fc445084e10a2a 0x230c3f3811106c6))) (q (q (w 0x230e0888b8082ff 0x230c17f86330aa9 0x5fc1b1861f0cce 0x199e30a861b0686) (w 0xf40cc819b0949 0xbfc31a86330aae 0x187c5b287e31186 0x18841a1817f0222)) (q (w 0x186c1b186670c2a 0x36c1b1811117aa 0x343fb817101ae 0x12bc25240d7870a) (w 0x22c0af417f8c52 0x1a0c5aa419b8382 0x35e0b680d68687 0x18ce24384170911))))))) (q (q (q (q (q (q (w 0x1d5231ac1ff0085 0x1d52333c08512ae 0x199e0428667036e 0x584344819f0cf5) (w 0xe145c586670376 0x184c00687f7097a 0x13844d748c38c32 0x12f41c28b8b1186)) (q (w 0x12f4466800d0fee 0xe145c5800d0fee 0xe145c588cc9187 0x1f9c461877116d2) (w 0x2da61dd884c96ab 0x1dc45aa84af1711 0x1f9c1c583891186 0x230e0b6800d0fee))) (q (q (w 0x1f9a5aac5851765 0x2e263ef8b8196da 0x35e06b87fb1186 0x2ea2461c2cb0701) (w 0x2d543f54b8b8fe2 0x1a2c31c8ba98b16 0x12fc19287b70c4a 0x343fb80d71656)) (q (w 0x2f562c7863897a7 0x140c2464bd78c4e 0x1a2c312863897b3 0x343fb80d717b7) (w 0x16645d987b697bb 0x2f7e2c587eb0afe 0x2f4c3b88bcf17ba 0x3600687f701ae)))) (q (q (q (w 0x129206bc1c50a85 0x6a5e7c4a100c2 0x14fa5e9c4510896 0xef42514bdd8a16) (w 0x1dc25f1c13917c3 0x12dc3e5847d01d6 0xe1c1c58639116a 0x2f3a5f2c6290d06)) (q (w 0x2f9e3148467095e 0x2f945f4cb550f6d 0x2e025f2cbe70fbe 0x13ac5834beb8966) (w 0x18a431c868b0fce 0x1f7c5f287fb17d6 0x12cc5c44be597ce 0x2fae5b387ca9713))) (q (q (w 0x325f6c68f1169 0xea25f2cbdf17ca 0x154c4888bef9156 0x28242a585b50436) (w 0xefc00887f10f22 0x18e25f8c68f1266 0x18a434489331712 0x12aa5c4cbf10ff6)) (q (w 0x1a5431c4bf18272 0x1fea5f9c6290966 0x1fea5f6c7cb17da 0x16d42aa4bf596da) (w 0x2f945c487ea97ef 0x2f525c4c00d17be 0x2f963138bd58d16 0x154c2ab85c50401))))) (q (q (q (q (w 0x136c239801b0742 0xc944e780db0c46 0x176c33a8b650ee2 0x1fc431f854b0782) (w 0x1f8c0068011002e 0x2f943f386271712 0x14fa00bcbd70b16 0x2d943b840db837e)) (q (w 0x136e3f384bf08e7 0x1f9c33ac5cf0781 0x1a643b84bd7897e 0xe2c1c48bd717cb) (w 0x5e5c480170fc6 0x1dc25fcc1f50611 0x7240b44bfb8212 0x70c09881aa97fb))) (q (q (w 0x30065ba87e697ff 0x30045b28b770ee1 0x1f8c26d87e70d16 0x28c46444db9712) (w 0x10f4223875505b6 0x15fc31d48c98106 0xc9431288c907ae 0xe1c1c48b650ee2)) (q (w 0x1d5416d85fc9193 0x158c21e84470b92 0xe341c3838907ae 0x2d5446487b69803) (w 0x1fac5c487e3001a 0x5e34484db002e 0x31c14183411109 0x70405180c10356)))) (q (q (q (w 0x10f422380670eaa 0x1e441c48b1907b6 0x279a141c3870fe2 0x1fac31585cf0432) (w 0x15fc2c385810f6e 0x1c2c08d82838506 0x1fdc0068b650ee2 0x250c0d544db802e)) (q (w 0x1f8c1b481390146 0xb9453648858eaa 0xdf418c8a7704ea 0x2ed403b88850702) (w 0x343f7878d0296 0x6d400b87f709b6 0x1a143fd48858ee2 0xef425548c996da))) (q (q (w 0x191c1a986e293cf 0x1734306837d0e66 0x158c1898315041e 0x1a142c087fb0ace) (w 0x18b425583bf0fd6 0xe2446487df08ce 0x1fbc3c6838b07ca 0x22140da811b071a)) (q (w 0x5c3fb84db0fc6 0x229a1f2c771001a 0x221623384b10212 0xe1c1c58a3b02c1) (w 0x21a446487de9477 0xf9626d87e307ca 0x1fdc00681310505 0x165c6004283802e)))))) (q (q (q (q (q (w 0x2ed43f587b70b02 0x1f8c23384ab077e 0x136e5b687df16ca 0x1dc45b2862d0fc5) (w 0x1f8c09c84db0506 0x1dc400687fb16ca 0x5c3fb83e50506 0x1f2c5d688a089b7)) (q (w 0x2e7a464c7df16ce 0x1dc432688c90a26 0xa0e26d83e50506 0x2f3a1f2c0af0355) (w 0x282226dc60f0c32 0x16043f583bf0432 0x25c167826e9193 0x1d5405180c1018e))) (q (q (w 0x23241ed806700ee 0xe245da87b716c6 0x1f8c1c387f10f22 0x5bc5c4c1bf16ca) (w 0x300608487de975b 0x1f8a601c0df115a 0x301608d81350e16 0x28ee0b08a3b1801)) (q (w 0x19c0418baf0f6d 0x70c51dcc051476 0x15025d7cbad0ee2 0x301621e8c018d1a) (w 0x301e0e18ba31632 0x1fc43468bd30a81 0x1dc45d78ba30386 0x5c3fb8171175a)))) (q (q (q (w 0x3614187e7001a 0x69a00bc13102bd 0xdf40a583690236 0x2443aa81b100ee) (w 0xd6451a8b89070a 0x6fc0ca8193068e 0xa0e0068b650fc6 0xa0c06f811516e5)) (q (w 0x2d9c3e583870716 0xa0e5ba8b870fbe 0x2d962da84e10cd5 0x2dce1418c070ee1) (w 0x6540c9828d143d 0x2e8c00687f10f22 0x2dcc34685810fd6 0x22b25b9c2830ee2))) (q (q (w 0x1f7c1c38b7301be 0x1dc425a87e30976 0xa0c3b881c30506 0x2dce34685448507) (w 0x2dca5c3c01b1715 0x40c3fe4b6396c6 0x28ec0ff8a930752 0x11442f685550aa6)) (q (w 0x1dc429f879116e6 0x17b614181bf16c6 0x70c5b9843d1631 0x152c3f582830b02) (w 0x6fc5b145ed8bda 0x17b614185ed0ee2 0x16242cb8be90fd5 0x3722f6c5ed16c7))))) (q (q (q (q (w 0x4bc07d82eb08de 0x2e2e23584869713 0x2b422f6cb750bd9 0x1fc45c34ad18b6a) (w 0xaac2fd4b758896 0x2e8e09a8be0970f 0xf6a5d6c54b0aad 0x2dca5d7c3870712)) (q (w 0x14fa5e9c4510a16 0x13840e48be18d1a 0x1f2c5b38771160e 0x2c1e14185ed0fbe) (w 0x345bd864309bd 0x141c5b98b7508d2 0x17b43e581bf17a6 0x137a141cb070506))) (q (q (w 0x166431c45ed8ca6 0x2dce0df8544960f 0x1fdc34581bf0a85 0x13ec26f4bd38506) (w 0xe1c1c483d897d3 0x301e5e9843d00f6 0x14fa604c46d179d 0xa0c3fb81c90d16)) (q (w 0x2dd4603877109f6 0x1a2c5834b7597a6 0x2dd43db82830fee 0x2dd614187f70c4a) (w 0x2dd2603c625160d 0x1f8a5bacbd308a2 0x2dd425984bf17ca 0xe2c1c482830fee)))) (q (q (q (w 0x2dd61a882f68507 0x239a5e9c10702c5 0x1faa473c62517be 0x239e4738b5517ae) (w 0x1edc4eac59b13a9 0x239e312868911ce 0x11545aac0990191 0x11ce473847297af)) (q (w 0x27ea5c0c2831701 0x2fd45efc64d06c6 0x1f7c5f582830fce 0x1dc423987e31266) (w 0x2ea65d4868911ce 0x166c5b68b6717d9 0x11cc56e87e297cb 0x2fae5d487b70b36))) (q (q (w 0x1edc5f58be50fbd 0x11cc3f186291752 0xa0c3f388e70ee2 0x239e1b18ab288e7) (w 0xfa43fd4ba989c2 0x1f2c14187e716da 0x10c42fb43e996ce 0x9dc5364b678bfe)) (q (w 0x1dc53987fb0cbe 0xda41b683110296 0x2efc1a3837d0706 0x1e3416e860505ca) (w 0x1f7c0da813d0fde 0xa0c3f38bb507d2 0x156a188c4730fee 0x1a042f085e5074e))))))))) (q (q (q (q (q (q (q (q (w 0xdf431683690cf6 0xe341c5860d0c86 0x2ed43db81f3036a 0xa0c3f383e90fbe) (w 0x2f425dac4730fee 0x2f963168bd18d0a 0x4f45df83471769 0x11cc1f487df0622)) (q (w 0x1fbc3c68a6c977f 0x2fae342836094db 0x2fb630a87f10f22 0x1d544a180910321) (w 0x18341a3865b12ae 0x2efc5f687fb176a 0x341c6838b0622 0xfa43ef8a47036a))) (q (q (w 0x28c2188c2830fce 0x291c188838505d6 0xfa43ef8467001a 0x11cc5dd87f68623) (w 0x8642b387ea9287 0x1d5416d82510406 0x23245d78a9700ce 0xe341c3838916c6)) (q (w 0xa0c3f384730fee 0x1fdc5dc89430622 0x2e32188cb8508e6 0x232632185b50a26) (w 0x93c53682031731 0xdb415f81e104e6 0xdf41c182f706d2 0x23243fd83510c8e)))) (q (q (q (w 0x6d41f487df16c6 0x2dec321813d0656 0x1f2c16f82830fce 0xc4611184730622) (w 0x2ee21f4c0df12b9 0xc4623987f70622 0xe122ecc5d90bed 0x17f2464c135025e)) (q (w 0x21a43f149438baa 0xe2c1c484951463 0x2332523c3110ee2 0x18b425288c9021a) (w 0x12464c4b108ce 0xc4414187e706d2 0x23360dd81a6800b 0x1f8c385811b000a))) (q (q (w 0x1dc40068a471192 0x144c3fd84750622 0xe9c51d83849193 0x2e2425884730fee) (w 0xc443b889c7001a 0xc440e087709477 0x291c2238754948f 0x1f9c51d81af0a62)) (q (w 0x6ec3b84a6d8506 0x11ac3544b858622 0x5840298667070a 0x1c2c08d8b85034a) (w 0x1f9c0068a6d0fc6 0xc443b8810f0506 0xc7c5d887b694db 0x14c051815f0eaa))))) (q (q (q (q (w 0xc443b884730fee 0x1edc5d88754971b 0x57c021831f0126 0x2e341c2866703f2) (w 0xdc41b7826f0d52 0x2e1408d81a7034a 0x120424187e30e16 0x1f2c0878a6d0962)) (q (w 0x343f887911192 0xc443b882830fce 0x24e23987f709c2 0x120604180890709) (w 0x1f7a333c3c30941 0xe2c270809308f2 0x1ee42404093870e 0x232618f81f504ae))) (q (q (w 0xba4129888d0709 0xc241408481133e 0x2e5c46487b91406 0x2db43ef810f03ea) (w 0x1f9c3f88791063e 0x1fec18887710506 0x11cc3fb89130afe 0x2e3448d85748903)) (q (w 0x69431585cf014e 0x152c3f1870b0236 0x2ecc52387eb1476 0x2d8c087800d0f6e) (w 0xe1c1eb84470eaa 0x1f9c18887710712 0xb6c464488d8506 0xf5c2238755111a)))) (q (q (q (w 0xe1c1c4810f16c6 0xa0c3f383110ee2 0x23262758478911b 0x12045c0888d0fbd) (w 0xc445fd44818ff6 0x1f9c3fd8b6d0fbe 0x1c2c518488d8506 0x1d5452381610236)) (q (w 0x2ebc1eb8067088e 0xc443b883870712 0xa0c3f38b6d0fbe 0x69a446c88d0ff6) (w 0x1d5408d8a47000a 0x1f8c223870b092a 0xe2444684b11632 0xc443b8800d0716))) (q (q (w 0x12043e58b6d0fbe 0x1614187e70ff6 0x173c2ba820311b9 0x1fac321854b0c56) (w 0x12043e5858116f6 0x142bf84730fee 0x24446018194800b 0x1e440dd81a706e2)) (q (w 0x1dc400683870fe2 0x46c00280930622 0x2f94488400d8e16 0x1fc43c886850ce6) (w 0x343f180050126 0x24e258889e801b 0x16d40064283821e 0x11b42524005800a)))))) (q (q (q (q (q (w 0xc4607d87b8801b 0x18f2239c1b70705 0x43c18444818d06 0x7d407d83088eab) (w 0x22360e4815e8ee3 0xc2a44fc5810ac5 0x3ac42a48dd86c6 0x28c642f831a9227)) (q (w 0x6c00a801f0e71 0xdbc1a24a3b900e 0x9bc49c896d068b 0x1ce2523c2d905a6) (w 0x2bd2536c0fb0216 0x18bc25184a5077e 0x3e4082873895eb 0xdac06688f49633))) (q (q (w 0x23d618b8b0f0636 0x2d8e0fa82e90609 0x15ca5bdc45d0931 0x18bc4954b818c56) (w 0xfb22bbc5750aee 0x15ea5c2c40d099a 0x18e22bdc5cf0c56 0x4944204b8d8972)) (q (w 0x2ebe02082009733 0x2ec62aa8553050e 0x16d443e866b0c2e 0x37c5fc4bb38d1e) (w 0x2ee608a8308976b 0x2eee07280ed0d4d 0x1d125dfc4eb12e1 0x1dfc00a801b003e)))) (q (q (q (w 0x13e423688b897db 0x2fee343867a97eb 0xc62601c6190c26 0x9ba42fc12510be) (w 0x19ac1478c0b8676 0x1a9c5c24c0d8cde 0x198417c865f0056 0xcc1264b8585ee)) (q (w 0x1e3c17c40338076 0x1e3e31689de8077 0x12224efc1311145 0xd543304c0f81fa) (w 0x304e26081629823 0x125460ac3c70a55 0x305e22e84eb12e2 0x156260cc47712b9))) (q (q (w 0x293c0f44c1b8b8a 0x1b9c35186cf0252 0x9ec3314c1d8dd6 0x30861aa82f7183f) (w 0x4a418d80510931 0x30961d885669847 0x74c2bf858b0f42 0x7545ba4c2783ae)) (q (w 0x11743064c2983a2 0x7540e9831a9857 0x30a66148788985b 0x29ea617c3ab0935) (w 0x6d452a4c3180f6 0x30d61cb855a9867 0x30960eb81d31849 0x1c823f6c1170fd9))))) (q (q (q (q (w 0x1e1261bc0fb0216 0x7340634c398b0e 0x1a1c1b04c3b88ae 0xd863d381cf0c5a) (w 0x1e840fa85b5168d 0x28fa61ec57f0b02 0x31065b08c3f86d2 0x189c3d0857f1849)) (q (w 0x1e643488b230c82 0x1884184436186c2 0x310e08d88749647 0x30b4621806714f5) (w 0x30dc0b14c458f0a 0x46c62180830386 0x31166228c2d1887 0x31141b08c3d0f59))) (q (q (w 0xd843d68c451872 0x73422b854286c3 0x1a4c51782cb0e9a 0xc7c3d687850b0e) (w 0x19ea1b0c3610646 0xda4622c7a10c56 0x18345b08643184a 0x1e142c38693188f)) (q (w 0x11740eb81d5063e 0x12ec3ca84b50f32 0x31261b084bf0f5a 0x1d3461b80a31875) (w 0x19c03c82bf02be 0x46c0e18a7b145e 0x311a616c587185a 0x30f422e81d703aa)))) (q (q (q (w 0x12fc3d68c2d0f0a 0x12d43cc84bb0f2a 0xd863438c4906c2 0x310418d81250f31) (w 0x1da434381d503a6 0x189445a436186c2 0x16146124c2d8b32 0x18a431387990f42)) (q (w 0x16145444c378c76 0x1da40e881d30f42 0x30b43c28c370646 0x28940fd89849513) (w 0x73c2a583c10bba 0x189c1b0879d0f4e 0x74c4cc43619512 0x16541b043c183aa))) (q (q (w 0x173c315899486c3 0x1e9e2c18c248c4f 0x1e9c3c28c3d1849 0x1eb41b48a3f0f32) (w 0x2d821b0cb6106c2 0xd843d0862706d2 0xf043b443618d0a 0x2a2661887849333)) (q (w 0x2f52590c3231641 0x2b2a5eac4b30c52 0x74c18d85670236 0x18e42bf81d703aa) (w 0x12cc5ea87a10d16 0xc845444bd58c52 0x1e142c283230ed2 0x19d43d04a898642))))))) (q (q (q (q (q (q (w 0x2a265ea879d1512 0x2a2654486291691 0x242a5eac5990c7d 0x10641d44c258b36) (w 0x30de30c84aa985b 0x12cc45e4c3d8d02 0x1894345863a9883 0x75c0ea8c2a988f)) (q (w 0x312603382309857 0x309e5448c270f31 0xc8c61386251215 0x242e54487991332) (w 0x2192544c1bb02bd 0x43c3ca8c2789d6 0xd843d88c4b81be 0x11ac0b686a8989b))) (q (q (w 0x13ac3908795189f 0x2a2429880890106 0x66c3a681b7088e 0x1ec418d811b063e) (w 0x1d360ea81d306c2 0x7542488bcd0d01 0x16cc32f449183ae 0x12543978603179b)) (q (w 0x110c1e684e50e06 0x1244297852d087e 0x1e841bb83730b9e 0x161c3d38a7b145e) (w 0x96c626874d0f0a 0x75418d87a50f1a 0x2d841b483c10ed2 0x1eb40e983610f62)))) (q (q (q (w 0xc7c0cd425b9216 0x18ac3d387a08923 0x1d3648587ad04b6 0xc7c12d861517f1) (w 0xf043b4874d0f0a 0x1ec41e087691896 0x20c390425b86c2 0xf0618f815f0112)) (q (w 0x190c3d3868d1889 0x1eb45b083691856 0x1c8612d879d1216 0x1e1418f83110781) (w 0xc6c08d81c30e42 0x96c3ce81d503a6 0x310c18d4311820e 0x12ec0ea81d3063e))) (q (q (w 0x96c3ce83110f2a 0x1a3454687a08623 0x1e145b083690f4e 0x1e7448587ad0622) (w 0x159212dc99904b6 0x2b9c2b543118b06 0x19f433d85c90c32 0xf0631681d703a6)) (q (w 0x85c2aa85b91271 0x1c862c4861703ea 0x1c843c28c391861 0x1a0430b85890aea) (w 0x1e6431681cf0b9e 0x1eb45b0836904b6 0x2452390c7691216 0x160c25587850c3a))))) (q (q (q (q (w 0x17942b585650756 0x75c0e985c90bc2 0x159a2b5c90b0f5a 0x186425583ab0b02) (w 0x75c1e0856b0d02 0xda412d87990c5a 0x74c18d811b16c2 0xf0648587ad03aa)) (q (w 0xf061e087210f41 0x1e8448585810f59 0xeac3168c3c8ad7 0x159c08d83690b92) (w 0x15ac18d8b610aca 0x75c0ea81d30f42 0x147a2b5c25b0f32 0xdd42968531084a))) (q (q (w 0x190c306866108be 0x1e5439184eb1542 0xda409588690d7e 0x74c3ce831b16c2) (w 0x75c005800903aa 0xf0409e83610f62 0x96c3cc856b0c5e 0x1e1461c8c488013)) (q (w 0x27bc085831f02c2 0x74c0e1813315ea 0x242c3d681d1039e 0x96c3cc84b50ad6) (w 0x1732004c0090782 0x24614400b91c2 0x74e2e7821c839f 0x2e7a12dc4e111dd)))) (q (q (q (w 0x1a144fd43618d26 0x74417b83470783 0x183432181cf0f62 0x243c481d703aa) (w 0x144c33741d788ba 0x74432682f7068e 0x75c3ca81cf0f62 0x260ea80090f12)) (q (w 0x220e8c2cf13b1 0x260e787b10d0a 0x74a0eac68913c1 0x165431c41d38b1e) (w 0x24ca28fc4b703af 0x28fc3cc456b8b2a 0x145433540098012 0x2d841b480088b1f))) (q (q (w 0x1afe02083a88013 0x19cc2aa85530a2a 0x17fa390c9fb0c2e 0x1ec23a6c5bb08a2) (w 0xf7a004c1cf0012 0x1a143d847698816 0x1522004c009039e 0xe3438341cf871a)) (q (w 0xe361c687088a93 0x189a0bfc46702fd 0x43c53646278d0a 0x120631284808e0f) (w 0x1fca0eac62b03a9 0x1a145ef47098d1a 0x1dc618f87708f0b 0x2d223c4c10f0ff9)))))) (q (q (q (q (q (w 0xbac3b8478d8c4a 0x1e562ca8bb28ee3 0x2faa3ccc4ef1089 0x13a41f6479d8c5a) (w 0x161c59b47a189c6 0x1e9e1c6860c8f4b 0x2e4a3d6c68711e1 0xb642ff47b18d1a)) (q (w 0x1ff6105831a8fe7 0x1c8634785b50e41 0x5223dcc1030f71 0x1afa422c12500f6) (w 0x242e2aa88e1882e 0x2666232811f0931 0x131429f49e18762 0xcc41998316945f))) (q (q (w 0xcce4b385648663 0x158a4b3c29b0532 0x116c5024a6d8762 0x522502c49507ae) (w 0x181c23d4a7b824a 0x2a8608f8496951b 0x1ba4573c7190a39 0x18b423684aa966f)) (q (w 0x49c173831a9693 0x13bc4a6847896c3 0x19840168ab4929b 0x2ad6004847b08f2) (w 0x2434b86ad01dd 0x2ece18f8c129727 0xeb443f842507b9 0x2fae13981ea97bf)))) (q (q (q (w 0x7aa163c2c70891 0x38c5304bf98d96 0x52413980e901d6 0x2403d82330462) (w 0x2cb60858b2c94c3 0x1d1a614c5dd0d01 0x2772615c131025a 0x2776315857d0b52)) (q (w 0x6c00a801f0041 0x4a45c94c318ec6 0x19c261cc125024e 0x142c2a04c438a1a) (w 0xd4c3304c4588a2 0x312e0d88b1a9893 0x302a4ebc37113ad 0x64c0ca82b7051a))) (q (q (w 0x4aa146c1a70546 0xade18c8317009a 0x302e02a80590945 0x14b2424c2e11091) (w 0x81a626c52f080a 0x2434b42078012 0x3e004800e8d2f 0x23ca34dc0090d35)) (q (w 0x2435348f38012 0x1a76004869c8d4f 0x1baa351c0090d45 0x2437646eb8012) (w 0x1b9e00486e68ddb 0x1b8a350c0090d41 0x2413046e38012 0x2256004889484c3))))) (q (q (q (q (w 0xd5a55cc0091571 0x2454543578012 0x290e0048a429517 0x28aa548c0091521) (w 0x245894a2b8012 0x1fa600487e89627 0xea47ac00911e9 0x245c2403b8012)) (q (w 0x2eee0048bba970b 0x17fa004c0091839 0x1cda60ec2bf087a 0x12c440a4c518202) (w 0x12f43bb4c538f02 0x1dd2629cc53095e 0x1c5262ac7ff096e 0x1a8c37547018e02))) (q (q (w 0x18c46298c548e2b 0x315e223876698ab 0x31660f486a30da5 0x1d1a4dcc6251371) (w 0x207400f80150036 0x317635383ec98b7 0x317e28a850117d9 0xdf41c1836b1571)) (q (w 0x10fc1d683d698c3 0xc6c304856498c7 0x319e2cb85f698cb 0x662634c61f13f1) (w 0x2542148c291051e 0x302c0b0495183b6 0xac62c4c6b826a 0xe32636c2f705f2)))) (q (q (q (w 0x31be1d883b31776 0x48c01382730075 0x31c60a3814d05fa 0x18bc10c83bf0af1) (w 0x31ce0668b928433 0x31d628d85190e09 0x105620e84150a79 0x122a63bc39918b9)) (q (w 0xea42ac4117822e 0xb7c092831898f3 0x169c2d6866c98f7 0x154c35f855498fb) (w 0x31fe2d585a707ea 0x15d2640c0591255 0x91c5d24c838b12 0x15ca123c5ab0b52))) (q (q (w 0x16a45d2c57500c6 0x41c3bf4c858b56 0x32262a48704990f 0x15f25f8c3bf17e1) (w 0x82c18b4c8b9256 0x4c437b4c8d85be 0x32461d4855a991f 0x16a42d6862d0ced)) (q (w 0x278e0f089e29927 0x250264ac0eb0291 0x32660928c978416 0xf6a64dc20b0465) (w 0x20e441849e393c6 0x327601f83a89073 0x327e18d860b0d31 0x2ebe2aa8baf0aa5)))))))) (q (q (q (q (q (q (q (w 0x328608d8b7b100d 0x57a651c5490c19 0xe9c0214ca5820a 0x32a60938496994f) (w 0x32ae030805d137d 0x592656c10702bd 0x246a0b2c12f01fa 0x16a43158575190a)) (q (w 0x1502657c26b0b56 0x16246574cb18a0e 0x2452659c58d195f 0xc3248ac5ab0b4e) (w 0xd1c0da87d9190e 0x8f41bd838111d6 0x91c2ba83690406 0x2074659862b0d02))) (q (q (w 0xafc2d585a90b5a 0x290434c4247995e 0x24546574cb3824a 0xd446218830996b) (w 0x169c2d6837b068e 0x18ac3404cb7857e 0x32e62d485ad06d2 0x91c65a8cb70fb1)) (q (w 0x91e657858d1972 0x16b41a383511071 0x96c33848398b4e 0x20c4403845d0aa6) (w 0x16b41a383511072 0x242212dc5ab0b4e 0x169c2aa8caf83c2 0x20e463f4cb58b56)))) (q (q (q (w 0xdb444a4c7f996a 0x16a42d688da996b 0x32de099815e91b7 0x1f6265dc31f020e) (w 0x31fe63f8cbd922a 0xdea65fc62d11b5 0xd3c3764cc186a2 0x6d41c04cc38692)) (q (w 0x331e03d8c9a998b 0x331a664c3531129 0x1a6c35c4cc78b06 0x16ac2d385548d73) (w 0x2d0e1d88b429997 0x82c11781e11995 0x20943e28583057e 0x27ca63fcc7f048e))) (q (q (w 0x19da4f9c3b90252 0x31fc41686250d12 0x2d0a63fc5a90b5a 0x4b40cd4ccb8416) (w 0x1b3c3734ccd81f2 0x1914273865c999f 0x57c25d8ca099a3 0x17c463f4ca182d2)) (q (w 0x16b4286866a8be3 0x165c63f4cd38b4e 0x335e1b4867c99ab 0x29d418b4cd98b52) (w 0x91c4128a758416 0x324c40983b119b2 0x33543e28247104a 0x91e2f88c7f0afe))))) (q (q (q (q (w 0x1f122f8c1330945 0x1ec11a4c7f8b2e 0x12d41d8881299ab 0x33760f082f699b7) (w 0xe0a643c1b5190d 0x189433b4cdf85ea 0x18ea670c5a90b5a 0x1a246704ce38c4a)) (q (w 0x33961a8890899c3 0x29b2673c20b141d 0x22ea674c8350c0e 0x191444a4ceb81d6) (w 0x33be084848899db 0x2bd21bfc34706fd 0x27be0e1813313de 0xf0a678c1b50705))) (q (q (w 0x3845894cf380ba 0x4740a34cf581ce 0x245648a87c499ef 0x3172535c07b14d5) (w 0xb8417b4cf981c2 0x33f6172831699f7 0x204c2638a5918e1 0xa6434086130c5a)) (q (w 0xd441c1837d06d2 0x1fc42ce85a90b5a 0x32f4638c77f19c2 0x13ac403852109c2) (w 0x33fe3bf81b50a62 0xed4680c02d1521 0x52c0a683df1a07 0x33fc3e2807b12aa)))) (q (q (q (w 0x1384275880718e2 0x16a42fc843d0a62 0x6d412387f10b4e 0x20b43bf85810a42) (w 0x13846384cff99c2 0x201c0da85210a62 0xe7a638c77f12c6 0x48c1ed86a70dfe)) (q (w 0x110c65f88130762 0x52c0a680cd18e2 0x165c3e2807b12ee 0x1fc41a8896306fa) (w 0x20b43bf8581036a 0x13ac6814c7199c2 0x1fc4298895507be 0x1ec670882d0b02))) (q (q (w 0x1ac454e80f69a07 0x167427284eb0e0a 0x1cc454f4a9d8fe2 0xb0444a86ed0c8a) (w 0x29fc34083690702 0x16b43168a9d16be 0x2a763f8859d0b52 0x10fc54e81251025)) (q (w 0x5340668d030886 0x165c3e2807b0296 0x20b42c08cff18e2 0x2a76670877f036a) (w 0x80c65f88eb1979 0x2e0464285751256 0x16ac1fd85a90b22 0x10f45354c718c56)))))) (q (q (q (q (q (w 0x169c2d485f91702 0x20b42c382470b56 0x31c43e2858919c2 0x29ae3bf8a9d104a) (w 0x2a7628384ad0a79 0x1caa562c4e71589 0x1a8c55c4c718d42 0x11263868448997b)) (q (w 0x1c36535868d1039 0x81e1038ab90465 0x6c440e84570ec5 0x33641c04a6b836a) (w 0x29ac22b87630596 0x91c2d385a90bf6 0x13b4214870499ff 0x2074298852f09ca))) (q (q (w 0x334016869d19fe 0xf7c0a5814d009e 0x1fc42ce895500f6 0x29ac21e85f70afe) (w 0x91c2d385a90bf6 0x16a438685f718fe 0x1c363bf82470b4e 0x110c1ef84090a61)) (q (w 0x33fe342883098ff 0xdfc63e4d038e1a 0x115c3b182cb19b2 0x29ac3e2870d1062) (w 0x169c2d48d030bf6 0x14c21bfc77f048e 0x29ac1bf881d16ca 0x16b468185fb087a)))) (q (q (q (w 0x1dfc12385a70b52 0x1bc21bfc70d1062 0x33fc633477f8d36 0x169c2d4870d06fe) (w 0x1ec1ef437f848e 0x1b9c104869c8e1b 0x2d96105882494d7 0x33fe32284cd0cb9)) (q (w 0x340e08f81230d4d 0x3416323834d0cbd 0x1562683c4e90a61 0x34261cb85ab0b4e) (w 0x4940258049193d 0x5ae19b816a9a17 0xf5a19bc6e30db1 0x18bc4124d0d8852))) (q (q (w 0x34362128d0c9a1f 0x1a7219bc3370425 0x8bc1198129004e 0x11744a64d1196c2) (w 0x3456083837e9a27 0x66268bc1c306fd 0xe424640a18142 0x26be08989ae9a33)) (q (w 0x29d268dc07f13bd 0x19dc31588250762 0x1a342d485ad19b2 0x1dc437b4cd98f8a) (w 0x34761bf80830112 0x32e44ee82030639 0x46c1d58cdb104a 0xc7c68e815f1942))))) (q (q (q (q (w 0x99c68a8d1719b2 0xdfc2d5826d0f56 0x336e64d88249943 0x82c1d889e30461) (w 0x16a4640857d104a 0x123c2d585a707f6 0x336440e49e380ce 0xc7c68e81689903)) (q (w 0x328468a8d171902 0x334a640c81d06fe 0xf40cc4ca18d0e 0x156461083a909c2) (w 0x78466c822318da 0x308c17b80df01ca 0xd9c1a882df12ba 0x99c68b8ca11062))) (q (q (w 0x16ac2d383f504da 0x117464087d90fe2 0xdfc40e84bb100e 0x1a3422b85fa9943) (w 0x169c2d482cb0ec6 0x143429f4cd3848e 0x33661bf86870392 0xdec0338cb919b5)) (q (w 0x1f141948cd302d2 0x1f644ae80df06fe 0x1a346334cd399c2 0x334c12385a70b52) (w 0x336441883511a2e 0x20746408ca10fb2 0x204c3468c929903 0x245240ec81d1902)))) (q (q (q (w 0x15fc670882d0b0e 0x20b2640c81d122b 0x20b2649cce10b0e 0x328640e8ce10b02) (w 0x23aa669c27305ed 0x80c64087d91972 0x20942d5862b0aea 0x20742bf85a91942)) (q (w 0x32060838bb2903b 0x2d82650c6010ac9 0x20940048cd98416 0x345e03c83dc99b7) (w 0x347e2b98c851255 0x2092652c0891949 0x1854315830b15e2 0x1a141b18c7c95e3))) (q (q (w 0x30bc4ee4d218fb2 0x1eac1338203062a 0x1552617c5ab04da 0x30bc11781e10b12) (w 0x2092617c5ab0b4e 0xddc6178d239996 0x139421f8702985f 0x3184296852f189a)) (q (w 0x20743f8859d185e 0x9c13d8714985f 0x149464d822f0cc6 0x20743f8859d06ee) (w 0x2094105836d06d6 0x101c3314d259972 0x318438184ed0a62 0x82c4f98b611a4a))))))) (q (q (q (q (q (q (w 0x146c28c8cb9104a 0x20743f8859d185e 0x17be2f780c6985f 0x15d44f1892b00ba) (w 0x1eac2d4826713ba 0x91c2d583fb04da 0x17ba4f1c62b091e 0x246c02b8c8500b6)) (q (w 0x9ac31585ef93c6 0x348c4f1c7c5048e 0xb2c3b1837d035e 0x32163e28c2f06f6) (w 0x89411480310d45 0x308c0938bbf01e6 0x102c20786b5062e 0x2ae444a860510ba))) (q (q (w 0x29fc4b786610cc6 0x167428d85190a4a 0x20c41bf813d0fe2 0xdec16082c51a42) (w 0x1af2018c81d06fa 0x2254315857d05ca 0xeac1d883ad104a 0x138427684e5140a)) (q (w 0x201c2fd843d0a56 0xb040188c17190a 0x16a4617837b058a 0x1fc42d585a70b3a) (w 0x34844188d15048e 0xc63ec881d0f8a 0x34541b98af111b5 0x278c57140f3868e)))) (q (q (q (w 0x2bc4691837f0376 0x34540db83790ec6 0x8a63e28347103a 0x125441286071615) (w 0x1d8c2fd842313c6 0xb0421e84e5112a 0x14bc2968c4d0596 0x16742d482290702)) (q (w 0x207412387f10b4e 0xdfc0dd83530696 0x17ba114c7c501e6 0x103e3e2824704d6) (w 0x82c18b897f045d 0x2bc433b840f104a 0x16b40db83790ec6 0xd1c40e8d150b52))) (q (q (w 0x1f14079837f0376 0x13b42218530881f 0xe0416088950bdf 0x8a428d8519081e) (w 0xc41a5835301e6 0x20743ec87f10b3a 0xc63e28d211062 0xd8c666883f191d)) (q (w 0xc7c40e8c870922 0x138422c853106fe 0x1a142fd866b087a 0xfec1fa85a90b5a) (w 0x207429082470b4e 0x9342c8822081e7 0x4c437b81f304ae 0x8a60458491199a))))) (q (q (q (q (w 0x91c13581b70ec6 0xfd61bf831f103a 0xc7c123826b0451 0x26b440e422986fe) (w 0x9ae2768444848f 0xa64164836b1129 0x1fc42ce838306fa 0x1bb41618abe881f)) (q (w 0xfb4207834b06a6 0x91c28d851904d6 0x34541fa82290ec6 0x167401880f31062) (w 0xc63ec881d0fe2 0x1b9a079c1290d39 0x32e466d422986d6 0x1fc42ce836b06da))) (q (q (w 0xdec11288ea848f 0x7940f1824707eb 0x19b2123c2df05ee 0xd1c1a888310d0a) (w 0x16b43e28247081f 0x31b2123c0310b4e 0x347a222c129024e 0xfec2d485910c56)) (q (w 0x6dc16644918b56 0xdec1be86f104e6 0x214409383150d36 0x20945878b430422) (w 0xbe417b802b0922 0xc416f848f0fe2 0x1af640e82470446 0x1e8435180ed08f5)))) (q (q (q (w 0x2c3c41b86ed0dd6 0xb7c40e87f10b3a 0x13040b348db88ba 0x2e04120824312ff) (w 0x49c46d882513ba 0x6ec61183ab0236 0x201c22e887f1082 0x1af441c834f0692)) (q (w 0x9b43d585a904ce 0x123c290837f0b56 0x338440e803105be 0x2ef43734241848e) (w 0x27ca133c59d0487 0x14941c1426d8422 0x20c413382731842 0xdac1b6867d0d0a))) (q (q (w 0x207416f85a906d2 0x49c3bf82cc84cf 0xa5c13981b70252 0xdec1be88eb0632) (w 0xbe417b802b04ce 0x88c01882df0fe2 0x103c40e8241048e 0xc601885a70b5a)) (q (w 0x90614e82a50ac9 0x33b2123ca350ded 0x2efc53f86610732 0x207427587f10b3a) (w 0x20c4275852b087e 0x21a457188070d0a 0xdec16282c10c5a 0x204c65f881d06fe)))))) (q (q (q (q (q (w 0x89417b42678062 0x89616f837b11d6 0x103e15b800f0d75 0xbdc02680cd0056) (w 0xb7c4ae886111d6 0x1d8c0458cbb0fb2 0x1fc41be81af036e 0x32fc40e837f027a)) (q (w 0x1f1435dc0311026 0x18bc641426784ce 0x16a4101820b104a 0x1af601888130b56) (w 0xd5a3bfc4eb0cc1 0x14b413a82c109d6 0x1f1440e859d0702 0x20e635e87c48f57))) (q (q (w 0x8cc03680750d71 0xcc417387ab06f2 0x1fc441c831d062e 0x1f14133837f027a) (w 0xcc60188813197e 0x1d8c01c807f048d 0x14b40d781b702c2 0x12c44e3828309c2)) (q (w 0x204c1bf8331100e 0x1f6468a881d0062 0xc4409837f0266 0xd1c68a8b96848f) (w 0xdfc3ec824704ce 0x16b422d8a50848f 0x1a1463e43318b4e 0x99c1a88831068e)))) (q (q (q (w 0xe7423f4247848e 0x1d8e342867684cf 0x1eae0188a351025 0x1346398d0908fd) (w 0xb7417f8319062e 0x1f641bf813d0fe2 0x19c42708023173a 0xbfe2d685a70fb2)) (q (w 0xb741df8b65062d 0x16ac2d686230956 0x28da41cc0311026 0x11e41ce8b9318e6) (w 0x1fc422d833111b7 0x19c4270837f027a 0x11e2198c5ad0b4e 0x18b441c49e38796))) (q (q (w 0xbfc37b80450662 0x204c65f8d150f56 0xc5a17fc7d90062 0x16b431182dd0d7a) (w 0x18845ce43318b56 0xcc430a8b9c940b 0x204c65f8d15140a 0xcc63e287d90062)) (q (w 0x4f43f888db08f5 0x82c68748db86fe 0x182c22d83171072 0xcc437b804511b6) (w 0xc44098cbf0f56 0x1f6417f883109d6 0xc5a17fc81d0f8a 0x181442e88db009a))))) (q (q (q (q (w 0xd8c418866112de 0x91c1a3837d0a4a 0x204c65f87d9103a 0x1d465e42478062) (w 0x8bc17282e700da 0x78435e83170462 0x32fc3f8859d061a 0xbfc08380311026)) (q (w 0x1f141bf87d9048e 0xbfe0db88c2848f 0x91c65f86bd11d5 0x91e3e280311026) (w 0x219a198c0590955 0x201c233837f0962 0x91e0188813048e 0xc7c0838d1d1511))) (q (q (w 0x1d8a2cec24706fe 0x20c42d485ad0c5a 0x91c35d881306a2 0x4cc018859d0fb2) (w 0xc61bf80311026 0x20b401885870f89 0x96c17c424799c2 0x37c08387d905be)) (q (w 0x96e018857f06fe 0x24ac2c08b811049 0x15fc2d583fb0b52 0x1676670882d0062) (w 0x167404184c113bd 0x11d4290837f04b6 0x20746708813048e 0x167648a803084b7)))) (q (q (w 0x15da2d6c0ed0d39 0x80c2c088250432 0x32fc2ce87d911d6 0xfec2d4824704b6) (w 0x20b4018857f0b56 0x784449424799c2 0x1676649803084b7 0x20942ce84910f89)) (q (w 0x338441680310b02 0x8e411d81648923 0x15dc2a985551526 0x1f1424882190962) (w 0x201c2c088250b3a 0xdfc018857f048e 0x169c2d58ce1105a 0x18c5a907f6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,17614035677211269466238532514847277060),(5,33551602609416438540681262),(6,1108005919353659542),(7,1805979735667294212),(10,1053962173398220933),(11,6789122479188067025031),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,235),(25,6789194545579405975685),(29,2150098844208105591415719610859524),(73,990910129816936596),(80,544755279439118145865087320196),(85,62871780364736985262334088),(107,1153045214162190481),(109,140752589652184),(121,14647106643978392584196),(139,8117526774614708363397),(181,155037179830299),(191,136903627808918),(205,6789163011584847675537),(231,27112816739),(232,7674633757517434462344),(233,16711999714),(234,16711999672),(235,140754200477912),(244,1315075283132653572),(245,1315079681447600132),(256,810742502202318980),(259,549913919324806341469411897615285988950020),(265,10847144907794660253702),(268,8560329705974398263431),(270,1121527164670107874),(271,126455515512999),(272,126455515504774),(274,34088887427113),(276,1783483730783223852),(288,468430992672546863),(289,32038674249289998237212676),(301,11073396756),(304,1806001728584532012),(307,50583239294981),(309,563003284902903825),(310,57181517570055),(321,990910129817165977),(322,1017921279804940452),(326,579422435283102513752337203348),(328,1067474069577007252),(335,3355828239),(337,84672664223886),(347,10256777048638680662034),(355,831924723608170158329017245737),(375,8707709976289488437393),(383,53330475032593),(392,4464607518428148080678),(408,9076766473643772420231),(409,495453140528119846),(411,262474118076930293647676858374),(414,1135011022027194523),(417,16980582590),(418,137451571470517),(427,37480611392548597437677612),(429,9335106447525834768546),(432,139104999973084),(450,80273342496835),(454,27381252195),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(463,1459212463857246212),(468,116561924366468),(480,16980590780),(481,126457663250566),(482,126458200121478),(498,932349587208978567),(500,9999712309),(502,15053020595190753755202),(504,923326993851793540),(506,279256165802909733),(507,932334193106534532),(510,986377388634980484),(511,119860593524899),(519,212945636320730506980732485636),(522,1067476821242126496),(546,215421516325527816329970909207),(548,262472305868950137102397882384),(569,53330340872209),(576,139104932790456),(593,118761685827734),(595,74357461274957479163379847),(596,3285287),(616,52232909922324),(621,138003206561927),(655,1153058410315047065),(676,26643054691),(680,626464158657640977000998150292),(693,140754200223957),(694,90713736257556),(695,127558517104804),(696,8302025743848468701344),(701,127558852591782),(711,1153060609606910157),(726,119989023840511190087385094),(729,200118431744044),(741,201218077802574),(742,201218077605934),(748,9445795942808591663279),(758,120960977617050),(759,68725986926624),(760,118761685827737),(762,1153052362061652173),(787,16980435134),(793,972894631594926228),(794,7231938909799955103877),(805,1819522427433730106),(811,9076816018191838306482),(819,74357424381469331744735366),(826,16711999585),(830,17181819070),(831,131401304367238),(843,1751936540138848260),(844,47834259308569),(845,1769950938648330244),(846,1787965337157812228),(847,436899746758729745),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,7748447747163028619411),(855,3219733),(856,3252501),(858,3318037),(859,3350805),(860,25994340200031293565616132),(863,116561924366501),(864,3350811),(868,3318049),(870,3219749),(871,3252517),(872,3285285),(874,3350821),(875,3186983),(877,3252519),(878,139104932954332),(880,3350823),(881,1769972931565568044),(882,14352044320389790793794),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1842030525603495980),(889,3350833),(890,855771900198133895),(893,3252549),(894,3318085),(896,12876304794493026664514),(897,14942340130748496445506),(898,14610298737421724516418),(899,815235655193903188),(900,123709823844559),(901,5839020054),(902,468418346275381273),(906,262463237744553761983627837444),(911,3318111),(912,1139547610493386940),(914,1837536825943212090),(915,2072796),(916,80273342496875),(923,756685010740740136),(924,954843394345042004),(927,1134987379439861884),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(931,1008886589873487968),(932,810728206269186100),(934,9445872504003465158832),(935,54429382639636),(938,7859141737249454194841),(939,8338811117012024787004),(948,490949539357368328),(952,99517144965267),(953,65289853454961072554352700),(959,563017030140862524),(962,2072757),(964,544758907138954726934582444164),(966,2039992),(967,120411020517574),(969,1117012568181407864),(970,1139547609687818408),(972,68725181653069),(974,1139539363015073954),(976,123314344747336099095494722),(978,126455112474729),(979,1837535725022232626),(982,139104731644129),(984,123709823385745),(988,959367887847760019),(998,7859069664260307075112),(1008,1035926876180766772),(1010,1153051262550073520),(1012,2150168177918503742550628370685956),(1014,7859141737249454235781),(1017,9445795942808658747537),(1018,7859263343234412232836),(1020,1116972980930379896),(1022,56628204609558),(1050,56631157776466),(1051,463924093772251215),(1053,382835107532316694),(1054,101167217877125),(1055,846777897163497605),(1056,51682885672982),(1057,779213455983067284),(1058,47831507476500),(1059,108313439240333),(1060,382838957635182617),(1061,46733271146521),(1062,118761685926086),(1063,468430990793293846),(1064,56631157776406),(1065,113260906021007),(1066,47830903496724),(1067,846776247694729364),(1068,17181819091),(1069,17593863946257),(1070,8254898198),(1071,51682885484569),(1072,4161183766),(1073,140754468643021),(1074,50583374045204),(1075,118761685926038),(1076,14430150809),(1077,846776246486589580),(1078,954847243776589908),(1079,8707854093673298853940),(1080,130304208502836),(1081,130306355986516),(1082,8302007711854148894856),(1083,8117540287063797440665),(1084,855780697969049742),(1085,32040039506532928642973762),(1086,140754468700348),(1087,51682885673030),(1088,833250051756556328),(1089,8302007694811517321352),(1090,139102651064473),(1091,1139547611433074904),(1092,139103792021700),(1093,140754468831420),(1094,8301863579623441465480),(1095,139103322210492),(1096,855768601864618126),(1097,3557064724),(1098,262470492037476332793191841836),(1099,131404123177122),(1100,103366442524819),(1101,959370087072440467),(1102,1153060609605738557),(1103,544996034964373574),(1104,1153060609606779061),(1105,972861642219094152),(1106,84122639433780),(1107,1139529467276443796),(1108,1153060607593390268),(1109,140754468577468),(1110,47834460618772),(1111,140754468642997),(1112,139104932921528),(1113,9297843613625530097688),(1114,9445854497302006636713),(1115,1044936279962443912),(1116,1139531666702352538),(1117,382843355748802580),(1118,136904298922168),(1119,1153045214162190489),(1120,9445746396066468855963),(1122,9445795942808658747561),(1123,84122774044758),(1124,563003285440184388),(1125,10805018672),(1126,104463940657302),(1127,1108004270019092630),(1128,135255903854782),(1129,127558517137613),(1130,9187433413538822389784),(1131,1071984268623323312),(1132,53881573187643),(1134,1139510223473770644),(1135,563000536660877337),(1136,121510263562405),(1137,108308875313222),(1138,12818202662),(1139,16980345013),(1140,70126036348732513171324936),(1141,4161183782),(1142,468400752277372953),(1143,108308070047826),(1144,140754468913390),(1145,262468981064678267941168398340),(1146,2150190453584290749503065928286212),(1147,8707908162155446968402),(1148,262470492258846274375257702404),(1149,20771337609745775837261064124471197700),(1150,109408386940996),(1151,959382182504931349),(1152,130300517498933),(1153,3837233538248413872133),(1154,68727664902197),(1155,11207589910),(1156,4026966052),(1157,8707908162164105052357),(1158,137453719216338),(1159,16980336855),(1160,1139539361270186146),(1161,391859900382445593),(1163,81919790981188),(1164,130300517498972),(1165,95668787273862),(1166,109413085282471),(1167,127558517030949),(1168,9335160511064878760114),(1169,936832844864536709),(1170,127558515990565),(1171,137997098647612),(1172,972895731307806868),(1173,117661570228358),(1174,77380034150470326601253037),(1175,1153045213624377377),(1176,1153052362061512877),(1177,1153058409375523029),(1178,53330475188249),(1179,563003283896442905),(1180,138000387637410),(1181,68723637919776),(1182,68723033899040),(1183,51682885550105),(1184,3557081110),(1185,1153049061916008624),(1186,83015275585544),(1187,68725181423641),(1188,887277853317234773),(1189,104466155307158),(1190,563017029335531597),(1191,32947139699609123953328172),(1192,8634116660276118233255),(1193,46732801245209),(1194,468418346409599001),(1195,53332488224785),(1196,67623992074260),(1197,54407860551667615931891737),(1198,4026966036),(1199,8389042196),(1200,1108009767241474195),(1201,563003285439946777),(1202,117661570228391),(1203,468430989384081446),(1204,563009333223923732),(1205,468412848717242393),(1206,1053946228801650850),(1207,68725651431484),(1208,563000536661000252),(1209,14765744338),(1210,4058752127208035762198),(1211,238708374114467845),(1212,382835107532316680),(1213,382835108740366361),(1214,8117414157133011886213),(1215,5030592243528567713122289458528392),(1216,1139548159443697837),(1217,92368640614409),(1218,1139538264241578148),(1219,436895898602676292),(1220,7674606730971398152334),(1221,47834460635161),(1222,563003286044188704),(1223,135255903920318),(1224,17593863831559),(1225,53332152623124),(1226,1153060609338491070),(1227,990895282047819916),(1228,47833453633555),(1229,47833453740054),(1230,47833453740057),(1231,1044959372659425413),(1232,47833453846550),(1233,8781695128561727701157),(1234,990895282853150867),(1235,7674638263316085088398),(1236,563000534983155732),(1237,7674624745369370738828),(1238,53332622442513),(1239,120960776315013),(1240,104464343220247),(1241,66498779337643682792120370),(1242,945853788350218387),(1243,16510730427),(1244,16980582638),(1245,788221754749403278),(1246,972878684850667668),(1247,104463873523854),(1248,788221754279641230),(1249,2072789),(1250,623988277693590468266422337676),(1251,968391031027835033),(1252,87970997756046),(1253,32988100558865),(1254,563003285440167968),(1255,9187586561773535666329),(1256,53332488618001),(1257,828761849185075333),(1258,1153058410314670233),(1259,113811198836890),(1260,7674638264415596716168),(1261,8117414164280642797713),(1262,69823804902881143901438114),(1264,56630687506451),(1265,414377900465774601),(1266,468430991665971238),(1267,9076766473647597731975),(1268,495453140528185385),(1269,65288783476258500376731781),(1270,1153045214162182304),(1271,69823768090473733498880153),(1272,846777897163456665),(1273,468430991934144519),(1274,1108009217821417622),(1275,846777897163235461),(1276,124257968619629),(1277,140754468946108),(1278,855780147206471815),(1279,7969952822025031950489),(1280,1022420481855627428),(1281,1022418282630906004),(1282,950362887616102533),(1283,1071984270166999206),(1284,127008023036070),(1285,468418346275381265),(1286,56630687973398),(1287,495453140528324646),(1288,1071971074416623761),(1289,139104933036216),(1290,1108016365787996358),(1291,7969952822021810364549),(1292,1153056757289156770),(1293,633899657833599033215055872102),(1294,140754267586623),(1295,1153050162970853538),(1296,138004548583588),(1297,9445872506202152796324),(1298,9445840979902162370722),(1299,6936791013417231564822),(1300,140754468913342),(1301,1787965337627713540),(1302,495453140528414761),(1303,633900261816956550506475683992),(1304,51682885287958),(1305,968371786755506323),(1306,14429888659),(1307,4160929811),(1308,4160954387),(1309,981901280825409620),(1310,53332421550148),(1311,140754468659390),(1312,5570543638),(1313,25389877416323669033009156),(1314,468430992672604201),(1315,1053941830486605969),(1316,990910679573217461),(1317,1139529467276443829),(1318,7674638256168252801157),(1319,27490542338055),(1321,6494033124651959435400),(1322,22542136057878),(1323,16912310332),(1324,990910679573217301),(1325,8389484636),(1326,67076786634811),(1327,68725651243067),(1328,257517220280180794255762178054),(1329,137454927143102),(1330,1117010915222388856),(1331,6174711875),(1332,74960337607122626161082516),(1333,2150098843603384418182525842767876),(1334,495453140528414807),(1335,16980558062),(1336,16980558055),(1337,16980304062),(1338,468430990793490473),(1339,3288719382),(1340,118211594469526),(1341,47830433693704),(1342,68725651152941),(1343,8389361723),(1344,468430992672219143),(1345,382828510462550021),(1346,468430992672809039),(1347,1153049063459520688),(1348,828746454143238280),(1349,168797668150216573936684183442075429158916),(1350,54432000286740),(1351,990910129817288852),(1352,25389877416324768745963524),(1353,108312969494662),(1354,22542136057876),(1355,468427692124086289),(1356,22542136057863),(1357,3837107435808439205893),(1358,1013428127954239648),(1359,13429792702690358820908),(1360,423386199231766547),(1361,990909030104334517),(1362,990910129817288885),(1363,135255903682683),(1364,140754468913359),(1365,140754468438189),(1366,66800715437450194964250757),(1367,932341890627543180),(1368,127008023109777),(1369,16980345020),(1370,170161456337568176345753891790966115942406),(1371,68725651497020),(1372,1819512527466668073),(1373,16980025517),(1374,981902380337037398),(1376,135255903985854),(1377,1108003720128938134),(1378,68725584339012),(1379,1139547059999326328),(1380,468430988847120392),(1381,118761685434439),(1382,7674638256168252850309),(1383,113809185407112),(1384,140754468438203),(1385,633901773896631307477961785506),(1386,9445840982105078423750),(1387,1153056756282523810),(1388,9445840979903169077410),(1389,1121517267924459668),(1390,136904768676053),(1391,139104932954300),(1392,1126035160666005694),(1394,1130504673687797908),(1395,1765463836863447118),(1396,1108003719926571031),(1397,68722698330144),(1398,74357498236005667501834374),(1399,7969952822025031950483),(1401,1153060609606459485),(1402,8523368657781697724548),(1403,633899657833725149398456090769),(1404,936844940499099788),(1405,140754267586735),(1406,6493974569610130817159),(1407,16712007896),(1408,846776246755033235),(1409,468427692862636064),(1410,959370086871089316),(1411,1153058410315055273),(1412,8707917172111266095266),(1413,3837386691975785865248),(1414,574473697957081921931403395206),(1415,6912622639),(1416,56628204453895),(1417,17614360195764927892965315670062546948),(1418,468430992672694351),(1419,215511728767022),(1420,954847243642388564),(1421,32988368994321),(1422,1076417492459208742),(1423,609123927916993239555825434662),(1424,1153058408234393753),(1425,950360688592978068),(1426,756688860172288040),(1427,127556503502957),(1428,127557107744932),(1429,136904298659993),(1430,65288783476248604302254213),(1431,1121515068900688019),(1432,50780529785106249844572200),(1433,6198795142532256833576),(1434,972878684850626695),(1435,32040076422541273222185026),(1436,7969822190145161560199),(1437,8560172056895414370452),(1438,7674638263316085088392),(1439,135805256892580),(1440,990912328840544404),(1441,468430992404308006),(1442,127558516908205),(1443,129757943226532),(1444,120410953269398),(1445,56631157776469),(1446,6789122479188201316485),(1447,136905037242564),(1448,50781046356990708696547462),(1449,815243901531111464),(1450,7674768869354546274440),(1451,101167217918085),(1452,1013430876867567764),(1453,57128128270896396512624776),(1454,563003285842878496),(1455,68725651120160),(1456,5838782483),(1457,846779546632364201),(1459,1153051262549876912),(1460,1040450275608510671),(1461,990910679573217413),(1462,68725986992195),(1463,7268863942938726662278),(1464,53327991848980),(1465,1153045214430691536),(1466,68723033915428),(1467,1153045214430691481),(1468,67076786634805),(1469,47834460635158),(1470,17181425839),(1471,1153025969956847766),(1472,1071984270166999238),(1473,8302025742199402438809),(1474,170161456337575601869779096912309474443270),(1475,9445804952206936891567),(1476,968373436022988947),(1477,990910679572709523),(1478,9445854497302006997205),(1479,846777897163497620),(1480,1013430876934635665),(1481,19949194593122984313012228),(1482,16779108542),(1483,846776247090618516),(1484,51682885672985),(1485,17181917415),(1487,140754468946140),(1488,17181941980),(1489,972895730904801415),(1490,9076870068535266394247),(1491,17181565118),(1492,16980025437),(1493,544974042382540808),(1494,127558852575396),(1495,8707908162161353261224),(1496,8707908162161957306536),(1497,41210611658986026595257867047145750676),(1498,828761849185247253),(1499,17181941948),(1500,959367887847833764),(1501,15089819494550180372486),(1502,1787953244006555652),(1503,563003285440069692),(1504,1153060609606656093),(1505,16980385980),(1506,16980385973),(1507,81920126033942),(1508,1139548159443837116),(1509,139104932864175),(1510,13429792702689284948012),(1511,1108004270019068039),(1512,16980557999),(1513,7969822201690503454870),(1514,1121531561642492073),(1515,923334691372802184),(1516,8302007727800557535380),(1517,136904768757976),(1518,1153045214162165920),(1519,468422195707240456),(1520,123709823844512),(1521,118761685901447),(1522,16980304047),(1523,136903627808903),(1524,1126023616599310490),(1525,1315079681783144452),(1526,981897982155882520),(1527,9445872493006469693572),(1528,1108012516356276359),(1529,136904768757975),(1530,1139534415481462938),(1531,139103792021668),(1532,1747425245675167748),(1533,1139548161188831422),(1534,8302007711854148878472),(1535,1013414380031819911),(1536,123709823778976),(1537,139103322136766),(1538,123709823385681),(1539,140754200232105),(1540,1108005919353659527),(1541,118761685328007),(1542,633901773896631326170330546338),(1543,7969952822025031721107),(1544,563017029805056045),(1545,5030592243528567713122289458528404),(1546,436900847076040773),(1548,418881499220639797),(1549,1017926228882333860),(1550,1153051262548844593),(1551,563000534983090213),(1552,563000534513369133),(1553,47834259144711),(1554,136905707946153),(1555,563003285574426644),(1556,1126035162276544687),(1557,1008890439305035872),(1558,130306356584580),(1560,981897982155816976),(1561,53329065615382),(1562,129757942677573),(1563,1130538760830238870),(1564,3210030734989714432004),(1565,8301827550826086908040),(1566,9076870059187202670742),(1567,140754468659263),(1568,136904298913976),(1569,1139548160517742780),(1570,140752589529248),(1571,136904768757944),(1572,68727664771117),(1573,32988368936977),(1574,53332622811168),(1575,959366236499771539),(1576,7859069662060277170216),(1577,977398225181523992),(1578,1121515609998917656),(1579,1134986279256858705),(1580,19948899517284195091136516),(1581,1008926177124515936),(1582,262470492037476332790507159556),(1583,1139532215585275928),(1584,1819512527600820256),(1585,468427693399597124),(1586,495453140527923222),(1587,1153052362329686185),(1588,107764153352301),(1589,7969961801733610045575),(1590,163426221028544491710826299398),(1591,29924124151775902954856469),(1592,1643872141999194156),(1593,19949194593124084025966596),(1594,119687567288493311217205314),(1595,2150158272886700103058918511525892),(1596,8707881132868618190980),(1597,47832916992025),(1599,468427692728123400),(1600,5030592243528567699616438848528534),(1601,1108016365720846502),(1604,32040297801484556246286402),(1605,609138438938087858917432672390),(1606,56629010014249),(1608,8707908154466382413956),(1610,382835107062530056),(1611,56628405936150),(1612,463918593932075033),(1613,468430989316923400),(1614,116561924366485),(1615,391851653038546966),(1616,554003234286264358),(1617,1787996129121157170),(1618,6789163015433339715717),(1619,7859051647112414560389),(1620,51682885648403),(1621,109414158901383),(1622,6789217058628868161672),(1623,11073454133),(1624,1153045213960863904),(1625,47833453936665),(1626,262470492037476332793527484460),(1627,7932928701997742456968),(1632,68723637919792),(1633,1842030525804879918),(1634,53330475089945),(1635,544992182982221849),(1636,2535563670948496279326199804018734),(1637,468430992404308009),(1639,1319612968828518444),(1640,68726725238869),(1641,270245118056210477),(1642,468400752277356569),(1643,17181818943),(1644,56630687637523),(1646,90713736257586),(1647,238717171012993045),(1649,140754200363192),(1650,8389042212),(1651,495453140528324649),(1652,495453140528382039),(1653,382843355748802585),(1655,972894631594852505),(1656,53330340872217),(1657,126457663250575),(1658,17614360195764928003663795611616092181),(1659,17593863929875),(1660,17614096554156082120614521895129235460),(1661,32989308690468),(1662,4161232934),(1663,68726725271643),(1664,25389988159855548839403526),(1665,15089828501747556081668),(1666,68726724976693),(1667,436895898468458528),(1669,47830433603591),(1670,57180980633668),(1672,982955826473932651420346269719),(1673,563017029469773901),(1675,468418346409598993),(1676,8117540287059636330629),(1677,972861642084851847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577582,get4 s2577582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ca0b2c0510465 0x210424a8247809e 0x8d21bfc00508ba 0x1a1c51443fb805e) (w 0x15de1dc84988923 0xee4119804716f5 0x133c306420d841a 0x6fc3498a2e8b3b)) (q (w 0x16a61f384f28b4f 0x1a9c24c806902c9 0x139c55b41659a06 0x51c68187a08b57) (w 0x117423d85250a36 0x1af602882308d77 0x1a609180690932 0x2f3237bc71109e5))) (q (q (w 0x1b9444a872b0c8e 0x191c32f476389ce 0x1f1630785788f57 0x1bde37287630ded) (w 0x14c23b1c40b08f1 0x1f663d084790806 0x5943538beb00d1 0x192c30640698daa)) (q (w 0x8d40f0830882cb 0x183416e82e51572 0xec41d9838d0d46 0x14741f584d300f6) (w 0x37c09e8631065a 0x1c8c5cc84990852 0x38c092870b00d2 0x1174178884501d2)))) (q (q (q (w 0x8ca385c1251866 0x5223f8c23117d6 0x532403c4990796 0x11ec35d85250052) (w 0x201a35dc45d08fa 0x204e22e847d024a 0x201e22e880708f9 0x25b43e482951569)) (q (w 0xb74172830706c6 0x73c1f684d30c1a 0xec41d986a30d4e 0x1edc22e8631065a) (w 0xc421487870f86 0x209634d8ae6903b 0xe6440e482d8852 0x117424c8841027a))) (q (q (w 0x38c07480df08ee 0x207638581251026 0x1edc1f683b30d4d 0x133424c84290f86) (w 0x13bc2d387c89063 0x207423c84e11062 0x123c23a86310f7e 0x204c07180e9027a)) (q (w 0x1c2c22e81251082 0x1f663ec83ec903b 0x14640a5804b0d4e 0x1f0c3db881d036a) (w 0x10a440980e301d2 0x494420845d0932 0x1694482470b8e16 0x7c3a4481d8b3e))))) (q (q (q (q (w 0x11d40df8a2e9063 0x1f7428686870fa6 0x1f4c09e848f0c62 0x814530483981d6) (w 0x134c53f83b3156a 0x1a64214851d099a 0x1c8c3eb8839024a 0x3ac3e58b9900d2)) (q (w 0x117440980e30e16 0x5400d88309073 0x230e1ce847c9063 0x20e641c845d01d2) (w 0x100c46dc1b50a61 0x1a41f687a108f2 0x1f5c35d80e901c6 0x146428d845d0f96))) (q (q (w 0x1a641c870b1732 0x3ac23d85251225 0x117441c8b9900d2 0x204e075881280d3) (w 0x1c2e38580690f6a 0x1dbc3bc8bc50f05 0x17741b889949073 0x1a3451745dd8c56)) (q (w 0x183418987f09227 0xfb41c686d3099e 0xec409386a70d46 0x1422e83ad0796) (w 0x2e8248ac04f0812 0x277e3e987dd0d0e 0x1254420839d1229 0xd2c37b491588ba)))) (q (q (q (w 0x1eaa37bc4e7112a 0xeb462e4a518696 0x245423e4a61873a 0x8c255ac45d08f6) (w 0xd1c18581e10626 0x2e84417865f020e 0x11ec27088410d1a 0x168c30682dd0b3e)) (q (w 0x1f5c1e585a508ba 0x1c2c55a877d1036 0x2ad622e849508fa 0xfea55bc3350c19) (w 0xf2c11843fb8052 0xb74185831303c2 0x20bc306810706c6 0x16942d1877d0fae))) (q (q (w 0x125455a84eb122a 0x1174420847b08fa 0x9454d49158e16 0x9401582349537) (w 0xeb422483de956b 0x2b8e0e187b0957f 0x1d2c0e5c1cb0f61 0x2b8c3b34ae78ef2)) (q (w 0x168c3064ae39042 0x139c55f8af18b4a 0x239c5738ae309de 0x2ad411882cb0626) (w 0x141bf80250056 0x1254420847709c2 0x13845d04abf88ba 0x1c2c55f4ae78d0e)))))) (q (q (q (q (q (w 0x1a144504abf922a 0x125401682469143 0x1422e884108f2 0x2d9648a870b048f) (w 0x2e760f1834f05f9 0x1925e6c00518e5 0x152c5c040658146 0x30be2c48c178b9e)) (q (w 0x13cc38883ad0dc9 0xec46444c338812 0x196c3068c7d875a 0x592642c4091866) (w 0x321e1d68c7d0e06 0x322652b8351105d 0x323e27784e70e09 0x277a649c34d19f5))) (q (q (w 0x16a255fc4e1157e 0x73c2ce45a987c2 0x11ec23e840914c2 0xec422e82df15e2) (w 0x23ac11383de8b3b 0x1c94279836b080a 0x1174637860d099e 0x32e623b871705be)) (q (w 0x32ee11782050dcd 0xdb4102829f054d 0x298432480091572 0x31bc23c860d0732) (w 0xec42e5859d1972 0x1a8c22e8af1075a 0x78c16f86a70e7a 0xa9e10588f4853f)))) (q (q (q (w 0x172e07681e51125 0x16762e586a30b39 0x49c09485cb053d 0xd2455c8cba853f) (w 0x192616f82f7069e 0x323c331876307d9 0x192417a829f0b56 0x1a9c22e82df15e2)) (q (w 0x16742e586a30d3a 0xa7e1d681270252 0x1b9a2cec22711d5 0x18341bd833906da) (w 0xa9c0dc81cf0596 0x19241a881e318c2 0x1b1c16f8af1000a 0x32e620586628ec7))) (q (q (w 0x245214fc005053d 0x117424a829f06fe 0x197265dc8410e16 0x2afc23c4cbd8c0a) (w 0xa7c48a8cbb005a 0x2afe22e8841092a 0x1c3c32382c70dd9 0x15241f686e90c1a)) (q (w 0x101455f8c8f09ce 0x2ad400283ad07be 0x82c102802d08f2 0x94118831315e2) (w 0xa7c48a8cbb0056 0xa7e22e8841092a 0xbcc1a48af1190d 0x8d429584e31832))))) (q (q (q (q (w 0x141e583c70732 0x20ba163c45d092a 0xbce5dd87a10e4e 0xb1c23c847d09c2) (w 0xeb4420804f000a 0x3062163c45d092a 0x1c3e1e3852f06f2 0x138438782f308f9)) (q (w 0xeb4027800508ba 0x1c3e60a847885e7 0xbe2179c45d05e6 0x29841718c87156e) (w 0x11f455bc45d18fa 0x138c27487a11776 0xb1a55fc3ad08ba 0x1174420849505e6))) (q (q (w 0xb1c275870e858f 0xb1e14f845d092a 0x3182179c7270fb9 0x1c0c294860d066a) (w 0xeb41ef8c8718fa 0x8c424a831315e2 0x21041bf80250056 0x138c385800508ba)) (q (w 0x11dc14f84eb09d2 0x2d9214fc2c7122a 0x345a14fc29f058e 0x1ec42a08767087a) (w 0xecc55b42c78d1a 0xd1c2b68a22866b 0xdfe2da888f0d26 0x29822b6c3470ad9)))) (q (q (q (w 0x1af248ac3990766 0x11c11846bd8096 0x1af635e8499009a 0x1c4424c81270d2d) (w 0x13ce20484f31866 0x1262069c12701a5 0x1a7419a8711824e 0x134420484f318ea)) (q (w 0x2bc42e5847b08fa 0xcd622e82df1846 0x10941b5859d07b9 0x1c8c28e87250852) (w 0xa9c1c6860d09a6 0x2eec578864903c6 0xcd4072869d0d46 0x1422e82df1846))) (q (q (w 0xce439242a78b96 0x23ac2b4838d0c1a 0xa9c14f433985be 0x13ce1cc8478854f) (w 0x31d45dd851b0f42 0xcd4072869d15e2 0x117416f8c230b96 0xa9e14f8005054e)) (q (w 0xe342b4822707b9 0x167620585b2866b 0xd4461086498cc6 0x134c3064a238e62) (w 0x320a5b2cc6f156f 0x3056315854b0b9e 0x197c2d985490e59 0x1a9c19a4c338c1a))))))) (q (q (q (q (q (q (w 0x2cdc0938425085a 0x196c642860d0932 0x134417c84eb09de 0x172c23d847d1126) (w 0x117416f8c2315e2 0x1a8c2758762866b 0x308c19a80e50d3a 0x172c002845d05be)) (q (w 0x1d8c51184788ec7 0x1c2c00283351776 0xb7c61182a7053e 0x28bc3bc42a788ba) (w 0x126402383dc866b 0x12623b1c429084a 0xecc03687f1009a 0x1d8c38186d31447))) (q (q (w 0x2aa44184c6f8002 0x1a1c4ef84f90a12 0x154a418c0310fa6 0x17244f44c7d8c22) (w 0x32162c485529907 0x8c251bc127146d 0x2d84353802f0052 0x32fe27087269977)) (q (w 0xb1a666c45d08f6 0x70c4178b370852 0x33343c182c79042 0x11f426884e10812) (w 0x3336002845d08f6 0x1a6a66dcc150fa9 0x277a511c6cd1446 0x277e15387d30a1a)))) (q (q (q (w 0x20643428abb143d 0x124c5068bc50f3e 0x19f2670c03108ba 0x159c2e4860911ca) (w 0x1262676c20b13d2 0x11746708cfb9872 0xb4153829f000a 0x277c385829f199a)) (q (w 0x11745d4847899c3 0x30524efc9df19c2 0x1b2c3f88ba98406 0x33861d983cb0d2e) (w 0x33866708ba916c1 0x124c6708a0d1051 0x16242ab4ce188ba 0xc4c55c822f03c2))) (q (q (w 0xe342a5860d05ca 0x33b2684c82f1052 0x14742698d090d1a 0x288c35386a30e32) (w 0x338424c80cd0252 0x277c410800508ba 0xa9c666802d072e 0x19da670c70b053e)) (q (w 0x1a342e78d090c86 0x20a435386a30c56 0x1d8c24c89e9019a 0xb46708429085a) (w 0x3334002845d072e 0x1c2c14f89df1042 0x10145058ae28ec7 0x11e427084cd058e))))) (q (q (q (q (w 0x11744ef87830ec6 0xb1e385829f000a 0x9ba3b1c54b1909 0xc4488426f8062) (w 0x25b6018896c9223 0xd6a4efc031143d 0xc4512435b8062 0x560188014943f)) (q (w 0x7a00dc0310035 0xc43ce401f8062 0x28960188ad28f3b 0x2c22569c03115b1) (w 0xc457b4ad98062 0x2bde0188c0c95c7 0xa32523c031148d 0xc44a8428d8062))) (q (q (w 0x88c32c82c68063 0x2c2654d8b9292a3 0x3ba606c5a119cd 0x2e4a642cb611536) (w 0x33860168ccd800a 0x1174670839918dd 0x14640348005054e 0x34264a88223053e)) (q (w 0x12641b58399190d 0x342409380cf146e 0x146432c800508ba 0x3426111829f12a2) (w 0x208c538c62b14e1 0xe04187860c9a1f 0x236646c8ab90c96 0x1adc0e78c61190a)))) (q (q (q (w 0x149427487a10e06 0xa9c22e8d0908f2 0x146428d8069000a 0xa7c32c89511a1e) (w 0x236465d4d098446 0x1c0c63781cf18c2 0x11f429284e90f42 0x11746878d0908f6)) (q (w 0x146c32c8005054e 0x2544111829f0a32 0x2c260028b0891b3 0x13a465d8c0d07d9) (w 0x27cc584847b08fa 0x146446c820b16c2 0xa7c22e89510a36 0x88c0348005054e))) (q (q (w 0x254652d882e91b3 0x27ce35986d103d5 0x1e8a584c27b03d5 0x1cfa606c1db182a) (w 0x30543bd4d09825a 0x29763238a5c9a1f 0x1adc50680cd01dd 0x3456016800507da)) (q (w 0x1af410686d117d5 0x11740778b930d66 0x88c0348005054e 0x1b4608d8a0c841b) (w 0x1d225f5c0051229 0x33641064d17802a 0xc741048ce0841b 0x2c243314209946e)))))) (q (q (q (q (q (w 0x2ae41e58353046a 0x31d438188950d9e 0x2c2653f85190a36 0x102c29883750cc5) (w 0x8241b68b090806 0x25440168c390932 0xa7c22e84eb1192 0x23640348005054e)) (q (w 0x27cc07748c98446 0x2cda35ec0070d7a 0x14724f9c4990852 0x1b9c38e8549156e) (w 0x33c5b0820504c2 0x126421486bd1726 0x2cda130c0051872 0xd4c2d586630816))) (q (q (w 0x83453f88c904c2 0xb461c84990852 0x1a400282a708f2 0x836111829f08ba) (w 0xa9c22e8c3913e5 0xa7c26688c9000a 0x98610684ef0446 0xd2c32d8ca30dcd)) (q (w 0x6e43648ab88a93 0x1524619837d0c8e 0x1264189c313062a 0xb2c10586f70852) (w 0x2ad454d82c1058a 0x117410684ef04c2 0x88c0348005053e 0x1ec4050420d9192)))) (q (q (q (w 0x7ec0ff81c9188a 0x13841a3830b0d1a 0x206c52d8a5705ba 0x8343be87d715e2) (w 0x2364153806908ba 0x28646480df0446 0x1baa106c1b90705 0xe041a9826186da)) (q (w 0x29740dc8ab918c2 0x2f7c36281cf00f2 0xa9c6378a230d46 0x1264093842d13d2) (w 0x309c2688b370852 0x14050847b09de 0x1174111829f00d2 0xb1416583128a93))) (q (q (w 0xa411a82310582 0x12644f48549005e 0x11f459b8429085a 0x11ec2778c2709a2) (w 0x1414f80a108ba 0x2ffa189c22300d2 0x9bc39480ad06e2 0x5b418581fb03fe)) (q (w 0x41c0e4819502de 0x206c52b82dd068e 0x1ea43be87d715e2 0x11ec61384e10626) (w 0x1a4153845d0142 0x321a050c22311b2 0xdac24c8beb019e 0x140168c390412))))) (q (q (q (q (w 0x117423d8479105e 0x2364163829f0a32 0x88c0508069054e 0x82622e84790732) (w 0x80c1058c151051 0x11f46378cba8627 0x1e8435b8313190a 0x146c28c820909d2)) (q (w 0x2364050882f058e 0x14153829f08ba 0xcd2034c22300d2 0x7c39f40a18d1a) (w 0x7c00d87428413 0x1c2c3b6429f802a 0x185c33b42a780d2 0xcd616f8c22858f))) (q (q (w 0x31a433145499776 0x2cea323c3470612 0x345a32dc1f50b2e 0x1b2600f86bd8036) (w 0x1bde0f885b90aa9 0x76418448c98b2e 0x308463648d983ba 0x7c42dc855a9447)) (q (w 0xd1c3ab4a578b2e 0x7d4323830c8eaf 0xf841f1851c8c8f 0x5400f873694bb) (w 0x37c1b18b8e956f 0x2cee57d8a1e9613 0xd6c5c7c37116f9 0x2cec30a830717d7)))) (q (q (q (w 0x9ba5ffc64d1576 0x225c3404c2386e2 0x152244bc61b05d2 0x342c34e454988ba) (w 0x1dbc0718a2b0296 0x4a453b4c338a92 0xdb451b83810d3a 0x31be5af86ea98d3)) (q (w 0x149c63a8c3307d9 0xb428c851b0806 0x39416f8a229867 0x1dbc511c351066a) (w 0x1a461988db0f06 0x299c22e847910ca 0x31be53f8c6e9867 0x16bc3028cdd0ab5))) (q (q (w 0x31ba642c6630cc2 0x34541094c8798d2 0x1c51b8b6106da 0x31d435886db01de) (w 0x328e01685190a36 0x2ef265dc0910085 0x181463a82f71842 0xd4433186610816)) (q (w 0x1f725dec7c90f6a 0x299c2a48c6918de 0x219422e8479005a 0x149c63a83ed0e06) (w 0x299c28c851b0806 0x328a634c45d08f2 0x146428d83ed0a92 0x117423c8a6718df)))))))) (q (q (q (q (q (q (q (w 0xd443314cd9827a 0x198c1ba885c99bb 0x1f7461c8ce19a26 0x11e4205802d14ce) (w 0x30e442e4d1588ba 0x344c298866306ea 0x1f2465184030816 0x299c178831f10bb)) (q (w 0x4f422e8479005a 0x219409e8c6e9a27 0x1a422e847914ce 0x1a4385885c98df) (w 0x117423c802d14ce 0x12c24c470b90ca 0x38c681814b0d4e 0x328c42ec45d036a))) (q (q (w 0x299c28c851b07da 0x345e22e8479005a 0x100c46d86470f05 0x37c0348d17072e) (w 0x1c2c432845d08f2 0x1a4651464785e2 0x219422e847914ce 0x191e323813d05e2)) (q (w 0x117423c840b19c1 0x11e41cc86468e17 0x181417b464788ba 0x46c48a84989947) (w 0x39466e87670336 0x6dc66c840b1a2a 0x14646198c690a62 0xb43238bbd01be)))) (q (q (q (w 0x117423c8a6710ca 0x30e4385419b80d2 0x100c46d85310f06 0x1a41788d131a2e) (w 0x117423c802d14ce 0x31bc619464790ca 0x117423c83990c8e 0x100c1f6419b8336)) (q (w 0xb453388db10ba 0x191e432845d08f2 0x217622e89e30931 0x219406f865b054d) (w 0xa9e22e8479072e 0x57c4f1c06717bd 0x2ef62148cfa94cf 0x117423c802d05e2))) (q (q (w 0xdb418e4bdf90ca 0x2e4c35680510d42 0x1bb41c64b9381de 0x2d84306836d0ac2) (w 0x2e4c1c6c0cf146e 0x134c6248c390932 0x29fc5ef8c33966e 0xb417880050336)) (q (w 0x4f4432845d08f2 0x20a461c8a0c97bf 0x7d450185570b1a 0x1a41538bdf0f92) (w 0xe5c06f82f1000a 0x219422e8479005a 0x1c6c38f8c86854f 0xb461c851d0e16))))) (q (q (q (q (w 0x117423c83e307c2 0xa9c22e84f287c7 0x11e40168bbc854f 0x16ca279c86508ba) (w 0xc74028869d0e5a 0x1c2e42e814b06ea 0x30e424c838d1726 0x134c67f85ab1892)) (q (w 0x140cd84f3166e 0x117423c802d05e2 0x1c2a1c6ca7f10ca 0x134c67f85ab1892) (w 0x13cc619470b966e 0xf8c1c6471b827a 0x219417880050336 0x21762c68bac871b))) (q (q (w 0xe5c0fa83b11052 0xc7c3c1869908f2 0xe3415380690f92 0x6c10442a788ba) (w 0x288c23d4209802a 0x494385438d88ba 0x1dbc27980e30d32 0x117423d8479005a)) (q (w 0x66c034838d0e36 0x11ec23c802d000a 0x13ce1538a7f08ba 0x13cc2058cdd07c5) (w 0x11e423d80050336 0x9cc1bd43e388ba 0x73a279c2f718da 0x192c373860d041e)))) (q (q (q (w 0xc542798349069e 0x10a421684990672 0x1a74034845d166e 0x1c8c16f8a5d0d46) (w 0xdb42b082128673 0x158624983190636 0x13cc18a85cd0ad1 0xd3c375464b85be)) (q (w 0x2c3c325870b8692 0x18342b08499039e 0x1b7c19c83e709a6 0xcd416f873d0d46) (w 0xf8c3ee80e50a92 0xb4002819b00d2 0x1174153847b08f2 0x1de407587d28337))) (q (q (w 0xce66518660854f 0xf8e28d85190c8d 0xf9e2cb85b50ab5 0x191e22e891508f1) (w 0x12642b0836b02c9 0x30e400380cf146e 0x66a067c00501de 0xecc24c40ef8f0a)) (q (w 0x15861b88b7e82cb 0xfb2325cbeb13f5 0xf8c3b785490732 0x11e4002851b0a32) (w 0x169a1f1c45d08f6 0x18c424784750a1a 0x3bc23d83e3054e 0x30a2077c19b08ba)))))) (q (q (q (q (q (w 0x33a153c62b06e2 0xfb435886db0a92 0x146c22e8c750e06 0x196403483990a32) (w 0x11ec23c802d000a 0x66c077813d08ba 0xf8e2e4867c81df 0x2e820b2c12902c9)) (q (w 0x1efc34385a78a1a 0x31f459d46df80d2 0x1a142da859714ae 0x1a142d3879f0c9a) (w 0xe5c0cd80ef0dbe 0x21f2077c45d08f2 0x6ec609419b9222 0x52c6858a8a8dbf))) (q (q (w 0x1e0c092871b81d2 0x133427088e7000a 0x146c274852509d6 0x8c0674a2381de) (w 0x2ecc09681310e7e 0x18c424787c90376 0x288c473813d01be 0x1384034845d08ea)) (q (w 0x133438184eb0a42 0x1e8435b86e109d2 0x1ade28d80ef000a 0x239c00286bb0f05) (w 0x1b8607784eb09c2 0x6a415688530065 0x614048837113ae 0x7cc41f804312da)))) (q (q (q (w 0x4c439f80130112 0x41c0dd8bb3025a 0x2aca019c7c9063e 0xca0c2c68517d6) (w 0x11f41cb86e111ce 0x117424784750d6e 0x148427080690c62 0x27f2019c0ef09d6)) (q (w 0x282156c26f06e2 0x10a434c8779037e 0x11742478475166e 0x1426684e10c62) (w 0x244a35bc0ef09de 0x1384318848f037e 0x3bc23a86b71042 0x3bc27088a08d6f))) (q (q (w 0x1ade01986b70c9a 0x11f4067802507bd 0x1c7438f86af0952 0x13bc20284090e32) (w 0x1a422e8b370a3a 0x4f400280ef099a 0x1efa067c6b70066 0x5439b44a99766)) (q (w 0x5c43468c450036 0x1a43c3828d02da 0x2dec08d842109c2 0xc7c53346af8852) (w 0x11d408384a90d5e 0x6ec0348631091e 0x33c2148b7b0236 0xce35b803301de))))) (q (q (q (q (w 0x2172067c34b06f9 0x10a45bd44a983ea 0x13bc59b46af966e 0x10a407784cd09d6) (w 0x1c6c35d46b79316 0x494266852509d2 0x1f4a35dc98b0852 0x1dbc35b86bb037e)) (q (w 0x1a1c51780ef0f96 0x1adc3ee86bb0fa6 0x18c424784750ede 0xcc3e580ef09c2) (w 0x13ac26686ae8d6f 0x2cda357c0ef09de 0x1abc08d815f13c6 0x72427787cb099a))) (q (q (w 0x1abe07784eb0fa6 0x41407c81310e91 0x6c30989728d77 0x295c6228561143e) (w 0x1aec59b84210d1a 0x41423e8749072e 0x117435780df01f2 0x1ed43e584cd09c2)) (q (w 0x724277878b00d2 0x3bc27587d30d6e 0x46c4f946af8066 0x13bc3e584cd08ba) (w 0x9ba35dc0ef09d6 0xe5c3468a570ac2 0x2cdc1468d0d02de 0x1ed43e584cd09c2)))) (q (q (q (w 0x1f4c0e484ef0f16 0x1aec03480ef09d6 0x2f8235dc0330d6e 0x72435786bb02ae) (w 0x3bc27084eb0fa6 0xbca357c6b70066 0x3bc01986af09c2 0x1abe343819a8067)) (q (w 0x1ade07c81050e8d 0x133427787e7166d 0x9ba35dc0ef09d6 0x3432370c2d105ae) (w 0x1aec38dc3511832 0x34a35dc03301de 0xbc34e8a3702d6 0xb7c2a482fb08fa))) (q (q (w 0x34e360845d066a 0x13a40028c750f42 0xcc07784cd0a36 0x15260b7826e82d7) (w 0x24440cc8195012e 0x1c8c5dd847c8d83 0x133459b851d0812 0x1c5c06987128e3b)) (q (w 0xcd4266871d0b52 0x5ac00280d388ba 0x5ae01980ef0d76 0x2cda2d4c6cb03d1) (w 0x3bc26684ef0e36 0xcc002816b0a42 0x5ac29080ef01a6 0x25fa019c033000a))))))) (q (q (q (q (q (q (w 0x117438740d38106 0x1174123847a81df 0x13ac473878282d7 0x2e643b7816b09c2) (w 0x13ac55f42478066 0x125412380ef0d77 0x117400288410252 0x4f40b540ef8066)) (q (w 0x1c4e0dd8c80848f 0x1c3e22e870f0929 0x123c3e487130fb9 0x22843da471b8236) (w 0x18c4389471d8c9a 0x1c6c38e82f30a42 0x1a427586310a42 0x210408d870f09c2))) (q (q (w 0x11d424780ef0066 0xbce053889081df 0x1d2238dc1bb0519 0x13c35d471d8036) (w 0x3bc22e84951082 0x3be00280330e1e 0xa3235dc11b1081 0x10f41ef470f82da)) (q (w 0x31cc01284c50a7a 0x11d427081bf08ee 0x1c7c530847c8e3f 0x123c0b584ef09ce) (w 0x4a409380050c62 0x3bc5cc87791082 0x20e4019845d092a 0x5ae07780331732)))) (q (q (q (w 0x123c23a87130f7d 0x30141ef47138c62 0x46c0af80670e3f 0x1a74012871e8e47) (w 0xeb448a8c8f115a 0x1c4c09381bb0e3f 0x13c08d800500d2 0x1384420845d092a)) (q (w 0x1c7a41cc24709ce 0x72427384e1000a 0x91c41c87d3024e 0x11744208495009e) (w 0x210408d8712848f 0x16342ab471380d2 0x15841ad8bb68e3f 0x1e1c3e486870386))) (q (q (w 0x280c38f88289073 0x1c7e1cb81f50762 0x1c7c34388d917fd 0x125406f8839063e) (w 0x210408d847b08f2 0x91c034845d0e26 0x20e601980ef02d6 0x15642a587e10929)) (q (w 0x11e41cb81f10b86 0x1f7403487b508ba 0x15843f0862b143e 0x210408d84950386) (w 0x1e2c3e987dd0d0e 0x5ac123845d1072 0x1f2241cc03301de 0x1c8a429c787030a))))) (q (q (q (q (w 0x1384429831f0e3e 0x2b9c08381c300d2 0x11743898841092a 0xcc077816b048e) (w 0x158435747139072 0x210408d81c30e3f 0x1e2c3e987dd0d0e 0x91c41c84e10e26)) (q (w 0x5ae077803302d6 0x3bc0198b990ef1 0x11f41718914848f 0xb8e2d5845d05f2) (w 0x1a741c683ad191d 0xd4417180cd01da 0x304c06986b685c7 0x34e318848f08ea))) (q (q (w 0x92c11f857b1031 0x37c26081610762 0x1efc318848f08ea 0x92e0dd83ab00d2) (w 0xec426786a70f4d 0x11f44498915005e 0x6ec069824b08f6 0x125402782df024e)) (q (w 0x1efc12388410236 0xcc034845d0fce 0x191a069c16b01de 0x91e1a885ab000a) (w 0x11d412384e10141 0x6fc0778631091e 0x117424a8b9901a6 0xcc0b58841024e)))) (q (q (q (w 0x1a1c286871e8143 0x46c050878301df 0x210406981bf0ed6 0xb8a050c0331732) (w 0x91e027800500d2 0x92e3c380ef0f91 0x16442e782d70bed 0x158450f829105c7)) (q (w 0x21721c6c62b0f66 0x138423c839703e2 0x1a342b08a1f071a 0xec4414862b0f66) (w 0x1e8a1c6c11b08ba 0x1a1c1d880ef1736 0x91c125838d0c9a 0x6ec06f811b00d2))) (q (q (w 0x2104069845d092a 0x286050816b0066 0x3162069c01b156d 0x224c17c802f069e) (w 0x28423e82df024e 0x144208495009e 0xcc034845d02d6 0x28614e82128067)) (q (w 0x5a077cb61146e 0x4b438740178106 0x2243b8873e82d7 0x21c463342138106) (w 0x92e1ce8c76848f 0xe3607180e90d4d 0xf7a0b5c01d02d5 0x9ec17b44cf880a)))))) (q (q (q (q (q (w 0x191e22585408b57 0xbe435bc27903d1 0x10141eb470f85f6 0x29b42548822880b) (w 0xcc3e185a30b42 0x11f2254c39700d2 0x183416e84a9176a 0x1f0c2d185a50e27)) (q (w 0xcc3eb845d00d2 0x1c8e06f88568e3f 0x52468580291059 0xd1c275872308fa) (w 0xfac2cf865f0cba 0x1df44c581250fde 0x1a43e187d7063e 0x1c7c30682e705ba))) (q (q (w 0xcc2d1845d0b4a 0x1c7e06f88dc87d7 0x20bc38f84a908f9 0x169430682dd07d6) (w 0x1f5c0fa85a308ba 0xfae01980690f86 0x168c2d2845d0e25 0xfac5cc877d063e)) (q (w 0x1a401987c30fae 0x169422e8b7880d3 0xce03480330b46 0x311a034ca0d0fa9) (w 0x117450643eb8b32 0x16962a38b1c8953 0x130a306c09b0321 0x9c444a47138d22)))) (q (q (q (w 0x1c8e275847a8e3f 0x1fe23d3c1f11309 0x15d23f7c12d0262 0x13ec3c945d38ba6) (w 0x14fc622844b105b 0x24e41a248398a86 0x10a434c434584de 0x6dc4ab4853966e)) (q (w 0x2176506882690af 0xd7c168824f0062 0x22463d7896d06b2 0x95c12780570ff1) (w 0xc3441f86e101fe 0x1ebc2cb889116c6 0x20fe019845d03ea 0x5c0af80890ff1))) (q (q (w 0x1e040e18771020e 0x207c41f811b024a 0xdc444b40178066 0xc244b6835f0c2a) (w 0x117423d80df061a 0x5c27581f50f5e 0x165c2aa40178066 0x2f14419483f8b6a)) (q (w 0x27c2450c0331123 0x25fe0fa88e786c6 0x20cc1b18bc70619 0x207c4bf80330f02) (w 0xcc41981f51142 0x26164c2826e9143 0x2284092897f0f01 0x5e01980171066))))) (q (q (q (q (w 0xd6c5b18a011309 0x228612982570552 0x26162cd86950c81 0x278e04480830e7d) (w 0x41c18486151849 0xc324f8c01703ea 0x15524f9c10712da 0x19a61868a030cd2)) (q (w 0x22860fa88b71141 0x155c2aa803f1859 0x184430a8309007f 0x18fc1f584c2916f) (w 0x11d42cc81f5116e 0x5e4f88017091e 0xc3417481ed04dd 0x1d221f5c96d060e))) (q (q (w 0x142c00f49f1825a 0x117423c4a2389f6 0x1f6a530c4eb14bb 0x5e01980170f1a) (w 0x1d4a533c1250951 0x25cc3c94ab7836e 0x1422e8852957f 0x13bc01983210f02)) (q (w 0x2e643c0485389ce 0x276c1a24ae78066 0x214c5734b1d92da 0x123c48948538642) (w 0x2c043fc491388ea 0x3145668081031e 0x2b9e16d80a9018e 0x2c0603b81b10295)))) (q (q (q (w 0x37c5738b638eca 0x142c3c98865024a 0x20e4489853909f6 0x13143c081f5037e) (w 0xcc40f8475091e 0x92a29cc8530642 0x14b428d847902ca 0x214e071845d036a)) (q (w 0x13ac5ae89138e46 0x1422e8539036a 0x14e601983210f02 0x22460198891103d) (w 0x2dc409280df144d 0x214a513c12503ea 0x1e040da852d0a32 0x22441b18a2690a7))) (q (q (w 0x289e01987811066 0x1e4c573c5df0d01 0x2dfe30a862112e6 0x2dfc18580df10a9) (w 0x19c42e185c1068a 0x7d43d784e106c6 0xcc4294b7f8c9a 0x4940da8b7f16e2)) (q (w 0x289c1b480330f02 0xc8429c88331122 0xcc00b8881000a 0x2c043a945398446) (w 0x4940df87b110a7 0x2442448c4e10fa6 0x22443b74a278572 0xcc00b88810a72))))))))) (q (q (q (q (q (q (q (q (w 0x7dc1d448918446 0x185c2a985550822 0x214a5bfc5990cd6 0x1504429c12508ae) (w 0x152c0344b938d16 0x1754511871c80d3 0x155c12281f70bfa 0x214c5c984fb0a16)) (q (w 0x6fc3458479072e 0x1174034859908ba 0x88c440876f024a 0x1f4c00b80330fb6) (w 0x36a034c8910a72 0x1a0c58342458a1a 0x1a431284eb0fba 0x1c7601985390fb6))) (q (q (w 0x18e434189130fb9 0x117429685190b32 0x130c38e8625036a 0x11d40348521000a) (w 0x5c440876f091e 0xcc29c87db0446 0x1a656b8a1e802f 0x22d229cc4bf1309)) (q (w 0x1c762cc81f5116e 0x1eb2429c43d11f9 0x20b2448c5db0c56 0xc7c4bf482d8a16) (w 0x1c76190871c916b 0x1af247ec6251849 0x74a35ec4fb1446 0xc42e941d38a96)))) (q (q (q (w 0x185c328803184de 0x1b842eb82469227 0x19643c5835d1222 0xd444ac8904848f) (w 0x25fe0988d0892b3 0x94a4c2c1b10ec9 0x12a4413858d120e 0x7dc00b82df0066)) (q (w 0x3ac3c087ef0112 0xb7c1a8803305f2 0x209256bc11b002e 0x12644208165075a) (w 0x12644208b6508ba 0x117417c80e501da 0x5c3fb835105be 0x24544b848258066))) (q (q (w 0x22ea48ac0330fee 0x92c23e48bb805e 0x2d963008a6c960f 0xeac60b83b1104d) (w 0x165c22e811b0932 0x2e8642b87649727 0x13040dd81610116 0xcc40f848f08ea)) (q (w 0x2e4c5d6c9a901be 0x258c1a884eb0f02 0x5c0198833103e 0x318c3d04b938d1a) (w 0xdac65a4bb39776 0x2ef60dd8ca4976b 0x8825c9c6891725 0x2f1e12b82530552))))) (q (q (q (q (w 0x22525efc127160d 0x16ca5f5c4ef09ce 0x2b5c4194bff98e2 0x163450a4ad78066) (w 0x10c425488270c56 0x22fc29f882d085e 0x7245c98ad702a6 0x1e0408d8033103e)) (q (w 0xdbc4a54ad78066 0x301622587929297 0x1ebc146854102e2 0x2092146c1c9188a) (w 0x252c1378271088a 0x1fdc5c982230ac2 0x72416f83510f5e 0x1e0440f80171066))) (q (q (w 0x2452222cad70066 0x39424c88410a32 0xd4422e811b1352 0x2eb2412c4eb002e) (w 0x13ac290801706a2 0x11140198781104a 0x28ba222c0331066 0x237c27081bf027a)) (q (w 0x207c00b848f08ea 0xcc22288331726 0x20cc00b844512c6 0x11442a244458066) (w 0x20961a3884a8a8b 0x305a29cc3250a71 0x283424c877b0756 0x4401c8b0c922b)))) (q (q (q (w 0x16e41d482e3145f 0x287c3708a5703e2 0x2452171c5611296 0x166c23a82e30236) (w 0x1174622876b0c4a 0xb8e5c984450a72 0x6fc1718947002d 0x14e4409878285c7)) (q (w 0xb8e222801705c6 0x338a48ac1710325 0x301a56bc599064a 0x11d456b8b0d8986) (w 0xb8c5c98445091e 0x111636d8c7485c7 0x25ee16f81e112f5 0xede1dc83b718b9))) (q (q (w 0x26b21dcc2110e29 0x1a1c40f49ad836e 0x1d925c9c2e30066 0x11e25d6c08b135a) (w 0x146c22e824b1766 0x11740b280e50a32 0x1b6c0774bb3802e 0xe641258a0d18ea)) (q (w 0x88c22e8165115a 0x146428d80330fee 0x301c0948bde980f 0x1fdc28d85191766) (w 0x5825efc03308ba 0x37c420811b175a 0x1c3a5d6c0330376 0x22b41ce86970d96)))))) (q (q (q (q (q (w 0x2eb44208129024e 0x2e4c29084c117be 0x123c11187f708ea 0x5c019878105be) (w 0xb54167826e975b 0x47c22e8b06859f 0x6d441d801685ab 0xb52583cb93175a)) (q (w 0x146c28c8b070246 0x3ac01987f71726 0x2eb45cc8017175a 0xdac1b687148247) (w 0x9861b5826085ab 0x1aba2d3c5a7103d 0x48c2d346af8a1a 0x2afa2d3c03305c6))) (q (q (w 0x19ec33e86130bbe 0x19bc2e0891106e2 0x2afe32687af0cd6 0xcc2d387f71765) (w 0x2444555826e8b4f 0x11ea583c5611296 0x117455f84e10b4e 0x169e019812305c6)) (q (w 0xd7448886e10bb1 0x2b443708b6686bb 0xd762cb85b506ba 0x169c0dd86bb160d) (w 0x1e0409187af05c6 0x131412245a78066 0x207c09e848f08ea 0xcc171812516e2)))) (q (q (q (w 0x5c2d380eb0246 0x48c34182e28247 0x169e22383dc848b 0x14b235dc4bf0a85) (w 0x2f2c3574ad1836e 0x19be488866e8d5f 0x2b5c3b586af0ef1 0x227644e82f88d5f)) (q (w 0x123c23a89d51619 0x189412286af0a42 0x287a357c2e30246 0x2bec488866d0b7a) (w 0xda463d466d8c9a 0x2c1e3128a2913ab 0x48c17180170d5e 0x76441f4123848a))) (q (q (w 0xb8e00883a8848b 0x21922bbc1290aed 0x10bc2a046af913a 0x282e2238a0a913b) (w 0x1aba125c3870495 0xa1c100438785be 0x2d9e056826e8d5f 0x2fda5c9c05f0af1)) (q (w 0x2e662bf81d903be 0x27ec270861711ed 0x11e25d6c5b510fa 0x1adc4254bb3986a) (w 0x18ac01846b792a6 0x2f2e1b7826e92a7 0x137a4ecc2d313b1 0xaa42fb417782ee))))) (q (q (q (q (w 0x242c5a744df856a 0x27ea485c5950a96 0x16d430786111762 0x15525a7c5950d1e) (w 0x17e25d8cbaf04fe 0xdbc6114bdf8552 0x1c862ca8720980f 0x159a336c7a30cd9)) (q (w 0x82c47785530a8e 0x165427085b508ba 0x1a3c33685850762 0x2d3c2da87951216) (w 0x2c40d2466d88ea 0x1454280891101a6 0xc9c0ad81530312 0x2d3c3908a130c72))) (q (q (w 0x19b43c385950f2a 0x2fba336c4750d1e 0x154c2aa82870082 0x16d42c4854b175e) (w 0x2afc0c681628f2b 0x12643c0811b0376 0x2edc1a383291096 0x11743ca88270762)) (q (w 0x19b423a84c10fb6 0xdfa0c6c685091e 0xdfe22e847d072e 0x1e04506811b0519) (w 0x209c1bf80df01d6 0x2e7c30b8baf0b12 0x16d422e850d06ca 0x1f6c0c68bc30d26)))) (q (q (q (w 0x16245a3418d8cda 0xd960a18778851b 0x163a1bfc4410a5d 0x6d454a458f8b82) (w 0x9bc2e386728cdb 0x14340cd45c79222 0x1e8e0f182f68f2b 0x8ca477c10512f9)) (q (w 0x1fc3fc490b80da 0x2b415d8c8a92fb 0x42458c4a138162 0x2aa63438aa8957f) (w 0x2a723a6c6930e99 0x77c1224a9d837e 0xe2e1c588f2848b 0xd12479c5831935))) (q (q (w 0x23641f5434592da 0x20c641887dc87d7 0xeda44bc615112d 0xacc50943898712) (w 0x23661078966876f 0x91a077c00701dd 0xd8c44c42478d0a 0xc3428985509133)) (q (w 0x27ba2a8c363022a 0x77444b4967896a 0x5ae07c816a912f 0x2192123c363048d) (w 0x634341864d15e6 0x27be1b78a2490cb 0x1f4a509c42f0ae5 0x28963418993160e))))))) (q (q (q (q (q (q (w 0x189432c83871061 0x264c51286910c9a 0x2cec29988c4870f 0x18e458687270b6a) (w 0x1dac312864d0d06 0x22c42478475064a 0x166443283871063 0x1dc0a6438790ca)) (q (w 0x17fa462c1b11163 0x1c4a512cb7f05a2 0x22dc334863f02aa 0xc8445081f50e3a) (w 0x11d44328599070e 0x185c3384155891e 0x1a141ae8ac6870f 0x6341aec7af0e4e))) (q (q (w 0x19b43c0466982aa 0x27bc3134713903e 0x1776342864d0bba 0x1a1432687af0c95) (w 0x69a0aac1550cd2 0x79417d464b82e2 0x6363c2818c8cd3 0x58238ec37115cd)) (q (w 0x176c10e4865810a 0x150210ec54b0b16 0x1894443458b837e 0x123c2cc88878986) (w 0x2892450c18d08ea 0x143423a865910e2 0x15fc348878b0f2a 0x63407587d7002e)))) (q (q (q (w 0x20c200bc1551142 0x6343be81230afe 0x1a0c56b4017802e 0x55200bc18d002e) (w 0x63400b83211612 0x123c08d86de802f 0xd740c6415588ea 0x10441d44017802e)) (q (w 0x15fc5d887e4831b 0x152c2da80170066 0x183c2e9435d8d0a 0xd6c27084df173e) (w 0x154c1cb8bad08f2 0xd7434285b50a96 0xcc5cc857f08ba 0x5c01987a5002e))) (q (q (w 0x1b844968952802f 0x117465f847886bb 0x1a461a3890889bf 0xf9c0f086851116) (w 0x16d400b84df072e 0x1a14123888a87cf 0x5e00b85b507ce 0x1f52123c5811031)) (q (w 0x41c1f543e78b02 0x77c2e78a0689bf 0x4c44f8479583b6 0x20c623589b48fcb) (w 0x662438c3491571 0x6aa445c0910226 0x142451d48a18152 0xaac13749b589f2))))) (q (q (q (q (w 0x152c0fb899e93df 0x281e17082f893e3 0x2692512c1010e91 0x113451d49a58202) (w 0xbf41398382958f 0x15240d44ad7869e 0x2b9e1a7895c8a93 0x4a418d80510935)) (q (w 0x19be289866e80a3 0xe3a579c2cb0469 0xe841ff801b003e 0x6bc0a54b07874e) (w 0x2440b687389613 0xf6a0cac1950332 0x78c0044b0d8806 0x2c6666f82348013))) (q (q (w 0x2600282df0011 0x1b225a3c2df120d 0x125a287c4fd0a1e 0x1ab4078449788c6) (w 0xbda5a7c0050d2e 0x32a25bfcb4f0056 0x6f43604b9988ca 0x2eb60668b4e8d83)) (q (w 0x2ebe07e810d0e8d 0x293a5dbc0a30181 0x2dfc4ae4a4f8252 0x165457f4b7f85be) (w 0x2fbe1d58c2e9787 0x125243cc0a710f1 0x1dc3b24c178c0e 0xffc23486229833)))) (q (q (q (w 0x2bda611c1dd03be 0x15e2612c64d06e2 0x17641374c29920e 0x185c32887a70dc2) (w 0x26722ecc5970b6a 0xf8a328c20b0762 0x494659897506d2 0x30b61ff839287c7)) (q (w 0x28ea619c1250295 0x2f2a61ac66b0b82 0x2bca5e5cba7171e 0x2a6c47a4af380f2) (w 0xb4e169826e98b3 0x122a62ecb99169d 0x1c0427a4c63821e 0x1c0603f815e89eb))) (q (q (w 0x25da633c369146d 0x1a5c37c4c6980e2 0x283410589e498df 0xb7c66949e58762) (w 0x49c0794c71859a 0x1ba41508b1681e7 0x14c460e8382962f 0x30764fd84e1068e)) (q (w 0x16d432687270d0a 0xa41cf4c738b2e 0x1b8a63bc3dd07ae 0x1bec63a4c7d86d6) (w 0x11943884c8198ee 0x1f603e86ab0d36 0x1aae1d584931851 0xf5c1ee802900f9)))))) (q (q (q (q (q (w 0x1f600283b104da 0xf8a388c02b03d1 0x3843534c298762 0x146c27a4c8781ce) (w 0x29c43bd4c8b8a32 0x16d460e8726994b 0x18445144c1d8c9a 0x32a62c0877a9453)) (q (w 0xec44b54cbf836a 0x334e0e2854092d7 0x300e3438c251805 0x2832612c46912e5) (w 0x3cc5884a419482 0xdac13086e70d46 0x337e01683da99b3 0x15a2550c4651541))) (q (q (w 0xf6a670c975062a 0x1c6434d839b00e6 0x1684216851d166e 0x144ba849b08c6) (w 0xec4092826d0d32 0x25942ba439b93c2 0x1064338451d8ae6 0x19343158bfa8d33)) (q (w 0x122e1d0848a8e33 0x15624b2c32d0aa1 0x145a5fdc1ff074e 0x104c2998ce389b2) (w 0x33ee06481990322 0x342623384ad0941 0xd1c4e5c1b71395 0x168c2d083109a27)))) (q (q (q (w 0x28562e88a148623 0x227a68ac3c30955 0x29aa2d1c5a30b42 0x323c5a7489f840a) (w 0x90a535c0050d3a 0x109460b42438056 0xb641374c17962a 0x227c515831a9a2f)) (q (w 0x347616f80e101ce 0x15ca68fc151034d 0xf7248ec575123a 0xd82690c14b15d2) (w 0x188a327c4f90c9e 0x1f42691c1dd03be 0x1ce2692c7cf002e 0x1e6c693c9c3002e))) (q (q (w 0x34a600e80130032 0x34ae55e80171475 0x59a3d6c62d0f59 0x17a433d4d2d8266) (w 0x13fc61245e98d02 0x176c1dd8b80984b 0x52c01281469a5f 0x2bae1628aea9a63)) (q (w 0x217c28d826b07d9 0xd4c1a582c30dda 0x217e5ae837d0702 0x19c2248c62d0921) (w 0x18c60a4d338c9a 0xd543d14063985e 0x244e2c889128f47 0x8ba69ac6210c65))))) (q (q (q (q (w 0x13941f6427984f2 0x11c014838a9a6f 0x51c0a6847f08f6 0x25c453f8cc89a73) (w 0x2d6608a8b589993 0x1c5253bca770701 0x34c40a582e50092 0x28e453b8319063a)) (q (w 0x185431084a08e2b 0xe441c984a09a77 0x188c23685169a7b 0x1984321862d10d2) (w 0xd8c39f84e1072a 0x34fe20b8521068e 0x1ce45df83630e7d 0x1d041a38d3f0506))) (q (q (w 0x24042ad4d3f872e 0xbf417c81e10c0a 0x270c400490186a2 0x270c6924d41802e) (w 0x350e27d83fe9a4b 0x351662289ed0a7e 0x4c1d484bd15fd 0x16542ab85550832)) (q (w 0x10663d781df03b2 0x1daa6a3c4ed0cb9 0x16d414644198832 0x352e2338d229a93) (w 0xc2a6a1c50b1a85 0xd1c1a8878b114a 0x12526a6c1d903ba 0x10126a7c463099a)))) (q (q (q (w 0x19346a544058812 0x354646384a29a97 0x1d02611c6531845 0x6400e80131aa2) (w 0x77c0ec85549aa3 0x29b458b85669aa7 0x18043228405162a 0xe5c32f866307ae)) (q (w 0x7646a985570b5e 0xec43d4879103be 0x1ecc2c080331a9a 0x4c00e80191a4e) (w 0xa84216800a962f 0x10145368567092a 0x198c30086030c8a 0xec43d487910cbe))) (q (q (w 0x6469387b30b02 0x1cda6aac013003a 0x303458b85970416 0x64009876b0832) (w 0x148c2244d57803a 0x198424a80791a9e 0x165c30086070e6e 0x101c60b8d570ace)) (q (w 0x15641cb83d707b6 0x77c0ec8d550b5e 0x35341d887a90f22 0x349c3d985810066) (w 0x7420c8c0d162e 0x2c5e3b580190026 0x2c5658a83af07ad 0x348a6a5c62d1a95)))))))) (q (q (q (q (q (q (q (w 0x138433086430c5a 0x35344ae80df090e 0x4c39c84b108ce 0x1eca6a6c019003a) (w 0x4c39c8d4d110a 0x743a08019003a 0x1e7a6a6c0190026 0x27fc1858d3f0a0e)) (q (w 0x35343c587070506 0x77439c84670962 0x4c00e874103b2 0x2a045e647078032) (w 0x1814300802d0636 0x25bc3308bbf08f6 0x13845f049ff89d6 0xeac6a84be18cc2))) (q (q (w 0x82c5f086010ace 0x4c3a084b50b06 0x1e7c0e48019003a 0x82c1b187b313fe) (w 0xd1c18f87370b06 0x7640ee830b0612 0x1dac58b8707181a 0x64009878b0832)) (q (w 0x41c3c549ff803a 0x15624ffc76b13fe 0x19341e04be18b82 0x7642da85588783) (w 0x14543934d3f83be 0x17326a6c3510f66 0x1cf44f483dd084e 0x23d43768067009e)))) (q (q (q (w 0x231c0f181bb02be 0x2c3c18d890906d6 0x257406f80ed191a 0xb7c00987a90f22) (w 0xca46a6820b0b06 0x1c1c60686310e6e 0x7400c801305e2 0x2f2628a8bc89a9b)) (q (w 0xb7c07280ed081d 0xd445e487b2881f 0x844207895d068e 0xf0c2558619062e) (w 0x1c1c606855d0f22 0x18b41b483ef05be 0x2c5c3a089ff0266 0x1dac00c8013003a))) (q (q (w 0x23ac108840e9aa3 0xb6c04582509aab 0x231c4df80b30b2e 0x7641f78d4d1aa2) (w 0x106458b826903b6 0x27fc00c80130ed6 0x10dc21c8c3c84d3 0xf0c5a444198c5a)) (q (w 0x26fa6a6c01907fe 0x26fe1b48d4d0832 0x257220cc4190355 0x26fc38387911aaa) (w 0x1d044ff8269118e 0x74606855d162e 0x35363b580190026 0x1c3a2d6c0e50b59))))) (q (q (q (q (w 0x84415b840f0006 0x1c2c3528c8d11d6 0x1ea43c886e70d9e 0xd3c60682df161e) (w 0x1c1c4ff8d4d0692 0x26fa15bc76b162e 0x1d0413482b7118e 0x74606855d162e)) (q (w 0x9a63b580190026 0xade072846108f5 0x3452383c3c31a11 0x19ec33e86190baa) (w 0x10bc1e1476b8c5a 0x77c0ec856e937f 0x7640ee8bb893ff 0x2c16582878a962f))) (q (q (w 0x2ee61fc83f31845 0x37c07588dd0f15 0x123246ec1d903ba 0x104c29f4c238a0e) (w 0x2c5e58b878a9a2b 0x7741a383511609 0x141c06d4b0583b2 0x1c1e1fc87069a9b)) (q (w 0xcb25acc50716b1 0x22744954d51827a 0x355625a85f0913b 0x9826abc8c70955) (w 0xe446ab4d5986a6 0x355e316848f0726 0x356e07180e90d45 0x12226aec4ad0911)))) (q (q (q (w 0x25c0c84d5f895e 0x139428d88949ac3 0x13845514d6389da 0xa1613f82849547) (w 0x1252677c4bd19dd 0x308a6b2c46319fe 0xd745c04c238976 0x164430b86530caa)) (q (w 0xd763468b9b0b9e 0xe022c8c6030931 0x105c34c4b8184c2 0x3b40f446998c2e) (w 0xd2417082f705f2 0x3ec08587409acf 0x2236083888c9ad3 0x35ae042807f0e81))) (q (q (w 0x35b604180890e81 0x353634684bb1a99 0x358a6b7c68b01b5 0x14c4297829906d6) (w 0x2e626b1c38306fa 0xc1a222c0ef088a 0x18fa332c61b0cca 0x18fe24686130a9e)) (q (w 0x28526b8c07b1865 0x16144b54a158776 0x16542db855292d7 0xb2616482609ae7) (w 0x357a6bac51b0935 0x10d42514d5f88ce 0x2b2603d8ac8886b 0x2bb26bbc07b1a41)))))) (q (q (q (q (q (w 0x13fc00a4aed9726 0x140c2a24b938a22 0x9f413b83828a8b 0x9f6035899084ef) (w 0x3da4c8c46b15dd 0x46858a7b01de 0x1b8c35a86d90142 0xdb41b5831b04c2)) (q (w 0x16ca53dc1250632 0x5b40c94aef8e62 0x5ae0dd816a9a17 0xcf60c9833d0331) (w 0x24026bcc403073d 0x13fc2434901872e 0x32ee1d38cba9af7 0x121a611c1091845))) (q (q (w 0xbf26bec46b0206 0x80213ac27504e6 0x22f44104d7f9086 0xe43fa44818902) (w 0x308c59c8169090e 0x2a1a3fac1c90a0e 0x1e642984a878d1a 0xe845ec479989d6)) (q (w 0x114422586bc97b3 0x165425f8bda8d7b 0x3606082816097b7 0x360e09a812f0e91) (w 0x140436485df1371 0x21bc56f858f1222 0x1a0c326878b0c62 0xae450f486f8fba)))) (q (q (q (w 0x1e2c2e183431372 0x21bc3ee86830c4a 0x170e2cc83268687 0x1b22437c5010d91) (w 0x115457c4adf889e 0xe344624d858132 0x4e409b8d3c9b0f 0x11443644d8995ea)) (q (w 0xb2c1194d8b8896 0x2f6c2e186389b1b 0x187447b46398c52 0x10dc67948f78956) (w 0x363e172889e99e7 0x1b226c8c1710351 0xeac5a44d9388aa 0x1d2459f8bce9b2b))) (q (q (w 0x122408680fd0402 0x37259fc4670962 0x3542524d9785da 0x2bd406c86229b33) (w 0x119c6cc848709ae 0x285206cc54b0c5e 0x16dc3b14a158c5e 0x1b226cccb0715eb)) (q (w 0x25844a94d9b89fe 0x27c43a486f712a7 0x18bc2a587b50432 0x119c3c583e70b0e) (w 0x18bc4a949618afe 0x8644f8874908ce 0x1e2c2a585890dee 0x36458384888433))))) (q (q (q (q (w 0x36623384b101fa 0x1ec118892507b5 0x336c61782030756 0x1ed42c4854b0aba) (w 0xff207ec9610432 0x2c1c6c180d9094e 0x18bc233878b074e 0x1d8c2dc8b3e81b3)) (q (w 0x12c406c44a78b12 0x86407e876f094e 0xf0a06cc589142a 0x1a7207ec78f1812) (w 0x272210cc07300d6 0x2f403f87490fca 0x29ba05dc0bb010a 0x6d43b740bd8862))) (q (q (w 0x2ada37bc7d3094f 0x12c4250478f889e 0x18b405e492588ce 0x2f6209886f1a4a) (w 0x21be270843d0a61 0x182c48349538fa6 0x1f4c2538952920f 0x374176826e894f)) (q (w 0xea43a48a5701f2 0xd1c67d49538f16 0x254c33081050122 0xc5c08d860510ce) (w 0x17cc1018217063a 0x305403183690f6a 0x17a42c381c71736 0x18b422c83e70176)))) (q (q (q (w 0x129c26c87dd09c2 0x145c1fc84d709aa 0x24aa253c0bd0826 0xf9c2f4cc2f00c6) (w 0x145c1fc84a70be7 0x129e35e80bd0826 0x1b2422789d10ea5 0x1f4c20984e1087a)) (q (w 0xfe42f949538d7a 0x129e253896112a6 0x3409988db0edd 0x295c5a845f38c5e) (w 0x2e41eb839719b6 0x69413783ab077e 0x4cc4db82a71692 0x1364317855d0f16))) (q (q (w 0x17cc26481c70176 0x10f427084a70fa6 0x173c1fc84590c62 0x104c35e851709ae) (w 0x4cc00640b9817a 0x1d4c34f876e8be7 0x10f4217844f124a 0x18bc35e87d309c2)) (q (w 0x104c05c8d9b0172 0x13fc3c786c88173 0x1f4401987cf0a62 0x104c270843d0172) (w 0x2e635e87d3094e 0x18434fc0a30349 0x10f446d478f937e 0x1e3c5a4492589c2))))))) (q (q (q (w 0x113c36484d90266 0x2e429881af0826 0x24943b784e1087a 0x4cc25884a28173) (w 0x11641fc842f0a2e 0x1484492876f0172 0x1f4a05cc0bd0826 0x2e605c80bd8d7a)) (q (w 0x2b7a22cc8591099 0x14c40db8753184a 0x1f3c20984e1087a 0x129c05c87d10066) (w 0x1e3e27b8d8a8d7b 0x1f3c3c786bd0fa5 0x129c05c87d10066 0x10c421784588173))) (q (q (w 0x129e31281d688b3 0x179e31285e70ced 0x129e05c84a70fb5 0x2f235ec1b510bd) (w 0x11745d9478f90de 0x287c3e888430bc6 0x6d43b784b702ae 0x13fc3e7878f035e)) (q (w 0xae426c84e10f16 0x179c312867b0cee 0x2e43ed80bd09ae 0x18942f3863b094e) (w 0x129e26b80b90fb6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,2150150837085292667578302660231172),(5,33551602609416438540681262),(6,1108005919353659542),(7,1805979735667294212),(10,119860593524869),(11,16979255381),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,609136625549358421578226147490),(25,66527433515093),(29,2150098844208105591415719610859524),(31,1044959372592316565),(40,51682885386247),(49,1892487),(50,7305658333200229924999),(52,140753998545058),(62,31435871731116693440888848),(73,990910129816936596),(80,10847144917140509089798),(85,62871780364736985262334088),(92,995410428694569012),(93,7711549754865890697268),(94,995410428694364212),(103,68723637968928),(105,981897982156013608),(107,1153045214162190481),(108,8523364153083766448180),(109,140752589652184),(119,1324114371378741267),(121,1787976885251268612),(126,9076834032590415126734),(139,8117526774614708363397),(145,761166618121920597),(170,614085966120537986821551464471),(178,5839142919),(181,14765203603),(187,1126020867820241083),(191,136903627808918),(194,139102986346658),(198,116562259910788),(202,544757697290703325330637111380),(205,1153060607593136290),(229,15101296785),(231,27112816739),(232,7674633757517434462344),(233,2040039),(234,16711999672),(235,140754200477912),(244,1315075283132653572),(245,1315079681447600132),(256,810742502202318980),(259,549913919324806341469411897615285988950020),(260,1135026966690889852),(262,10625756965009499553808),(265,9297974257601169399932),(268,1787965337627672585),(270,16711999695),(271,126455515512999),(272,126455515504774),(274,34088887427113),(276,1783483730783223852),(288,468430992672546863),(289,32038674249289998237212693),(290,16979927203),(291,1035951067718557792),(293,32039855016569794759639046),(301,11073396756),(304,222108462866476),(307,50583239294981),(308,1335320),(309,563003284902903825),(310,57181517570055),(311,102266259734690),(314,29140346839060),(315,7315234848),(316,3837197513300155637798),(318,2147688455),(321,990910129817165977),(322,124257968726189),(326,15839584420),(328,1067474069577007252),(335,1035947774888738918),(337,84672664223886),(339,16779108527),(342,6862963503627041423495),(347,50583239565331),(355,140753999085795),(356,1819512527802212369),(359,837766848812695697),(361,837766849014022289),(362,32038969473756369778688004),(369,116561924366471),(375,8707709976289488437393),(377,7010550962617083674769),(383,53330475032593),(392,544994385696464934),(393,138546786934823),(408,9076766473643772420231),(409,495453140528119846),(410,47834259169287),(411,262474118076930293647676858374),(412,563000534983155748),(414,76170444013856571874508940),(417,136901278269492),(418,99517480665250),(427,37480611392548597437677612),(429,1139514621721690274),(430,127008693887138),(432,139104999973084),(434,8264825944944012353545),(447,436900846203306001),(450,80273342496835),(451,1139540463332327612),(452,262474421489161483201370275844),(453,32039670540121858879045636),(454,15089819494548301324294),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(461,468430992538525721),(463,1459212463857246212),(468,116561924366468),(475,9076838540038198648975),(476,2150190453584585906418744278794244),(480,2072764),(481,126457663250566),(482,126458200121478),(497,9445201396731224834073),(498,932349587208978567),(499,1035926878462746676),(500,9999712309),(501,828761848916811924),(502,15053020595190753755202),(504,923326993851793540),(506,279256165802909733),(507,932334193106534532),(509,468412297619251205),(510,986377388634980484),(511,119860593524899),(514,57180846399558),(519,212951378866001688197838577670),(522,1067476821242126496),(524,968387732090126486),(538,1076479072627450006),(546,262474119515960996575674957843),(548,262472305868950137102397882384),(556,1153040266292764879),(569,53330340872209),(576,1121515066820100192),(581,990909030104408212),(584,139103322169534),(587,51683154124822),(593,118761685827734),(595,9445728381667489775668),(596,56630687997974),(615,468425493705162760),(616,52232909922324),(621,138003206561927),(623,828761848916811929),(633,163426825749722230154764369926),(634,307041169708493863709275947074),(647,9335047913926496256052),(654,74357719601440902302318798),(655,1153058410315047065),(668,136904298537113),(674,9445746394417000456352),(676,7010546468913665015950),(680,139102516609205),(688,140749233717398),(693,140754200223957),(694,103914922221588),(695,127558517104804),(696,8302025743848468701344),(699,56630687973383),(701,127558852591782),(709,140752589652176),(711,140754468946125),(712,67625804152854),(718,200118431686700),(721,66527634972742),(722,1076485112491466790),(723,468427692258238472),(724,1747420847360221188),(725,490925348289396781),(726,14647097636781151133702),(729,200118431744044),(737,1121524412736503960),(739,77380587498742194661343394),(741,46732801286149),(742,201218077605934),(745,9076843046387410395302),(748,9445872514447617368226),(750,139103724544162),(756,15503900878),(758,120960977617050),(759,68725986926624),(760,118761685827737),(761,1108005919353659545),(762,1153052362061652173),(774,6936754982421592703109),(787,16980435134),(793,972894631594926228),(794,7231938909799955103877),(796,77380439947313652381982900),(799,616560638454151004078355030164),(803,1153045214430617760),(804,13429792686196140769324),(805,120409275236502),(807,16980386011),(808,56630687637529),(811,9076816018191838306482),(813,882806694182461588),(818,9482766002593493065876),(819,74357424381469331744735366),(820,238718270792957957),(822,53329065615380),(823,9445872513898264248482),(826,16711999585),(830,17181819070),(831,131401304367238),(840,12684009508),(843,1751936540138848260),(844,1139535514053419196),(845,1769950938648330244),(846,1787965337157812228),(847,720660612842135687),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,7748447747163028619411),(853,609136625549358371544742027314),(855,851279296895164548),(856,3252501),(858,3318037),(859,10773281374154447331332),(860,25994340200031293565616132),(861,9445854485755523760281),(862,309517049934625056153189687313),(863,116561924366501),(864,9335043388883439091857),(868,981897982156111924),(870,3219749),(871,3252517),(872,83020040822866),(874,3350821),(875,3186983),(877,3252519),(878,139104932954332),(879,614085967227608363417778438292),(880,102266461036706),(881,1769972931565568044),(882,14352044320389790793794),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1842030525603495980),(889,3350833),(890,855771900198133895),(891,1008905282778464289),(893,3252549),(894,3318085),(896,55616491349509745386070151),(897,14942340130748496445506),(898,14610298737421724516418),(899,74357424422003927749927046),(900,123709823844559),(901,1819512527668027438),(902,468418346275381273),(903,10773137257317103992836),(904,1315075283132653589),(905,9150593950447405703188),(906,32038969469252771090997270),(908,139103724904638),(909,8117297060244500955284),(910,137455463948463),(911,428359293447726618612752400430),(912,139104932757692),(913,563003285440184340),(914,1837536825943212090),(915,2072796),(916,80273342496875),(923,756685010740740136),(924,954843394345042004),(927,1134987379439861884),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(931,1008886589873487968),(932,810728206269186100),(934,1139538264174731440),(935,54429382639636),(938,7859141737249454194841),(939,8338811130758537650268),(945,15839584452),(948,490949539357368328),(949,9445768911863837540486),(952,99517144965267),(953,65289853454961072554352700),(959,563017030140862524),(962,2072757),(964,544758907138954726934582444164),(966,2039992),(969,1117012568181407864),(970,15571148963),(972,563003285440143392),(974,139102650802338),(976,123314344747336099095494722),(977,562979093835259945),(978,126455112474729),(979,1139538264241578153),(981,68726724984891),(982,139104194666711),(984,123709823385745),(988,959367887847760019),(994,9261310487124506099878),(998,7859069664260307075112),(1004,8275485590897981956027835883208736),(1008,1035926876180766772),(1010,810732055700734004),(1012,2150168177918503742550628370685956),(1014,7859141737249454235781),(1015,1116976830361927800),(1016,88255421988844984502124548),(1017,9445795942808658747537),(1018,68010047306130620176081044),(1020,1116972980930379896),(1022,56628204609558),(1027,391859898503315476),(1033,47834460495897),(1038,8389484597),(1042,103909553512473),(1046,1117016417478754424),(1048,959364587232329875),(1050,56631157776466),(1051,463924093772251215),(1052,9445849982156433260664),(1053,382835107532316694),(1054,101167217877125),(1055,139103388901540),(1056,51682885672982),(1058,47831507476500),(1059,108313439240333),(1060,382838957635182617),(1061,46733271146521),(1063,468430990793293846),(1064,56631157776406),(1065,114912320618564),(1066,47830903496724),(1067,6510313489),(1068,17181819091),(1069,17593863946257),(1070,9150620954450769625110),(1072,4161183766),(1073,140754468643021),(1074,65287897906426778783719557),(1075,118761685926038),(1076,14430150809),(1077,846776246486589580),(1078,954847243776589908),(1080,14905446626656480796713),(1081,130306355986516),(1082,8302007711854148894856),(1083,8117540287063797440665),(1084,855780697969049745),(1085,32040039506532928642973762),(1086,140754468700348),(1087,51682885673030),(1088,833250051756556328),(1089,8302007694811517321352),(1090,139102651064473),(1091,76473745614132275872170136),(1092,139103792021700),(1093,8117526762517664243845),(1094,8301863595016805597320),(1095,139103322210492),(1096,139103724904655),(1097,3557064724),(1098,262470492037476332793191841836),(1099,104465752809644),(1100,139100570427539),(1101,959370087072440467),(1102,77379554481079015601078406),(1103,262463237744544753136515039236),(1104,932349587208978577),(1105,972861642219094152),(1106,84122639433780),(1107,1139529467276443796),(1108,1153060607593390268),(1109,140754468577468),(1110,47834460618772),(1111,140754468642997),(1112,17593863929873),(1113,9297843613625530097688),(1114,139100369002649),(1115,9113736524086650511524),(1116,1139531666702352538),(1117,3136216737647807332357),(1118,136904298922168),(1119,1153045214162190489),(1120,9445746396066468855963),(1121,46734747271173),(1122,1677885457),(1123,84122774044758),(1124,15168020649),(1125,10805018672),(1126,104463940657302),(1127,1108004270019092630),(1128,135255903854782),(1129,127558517137613),(1130,9187433413538822389784),(1131,1071984268623323312),(1132,57181517258799),(1133,53332488618009),(1134,1139500321626857493),(1135,563000536660877337),(1136,121510263562405),(1137,108308875313222),(1138,12818202662),(1139,1139511872942538905),(1140,70126036348732513171324936),(1141,4161183782),(1142,468400752277372953),(1143,8117414157133347430533),(1144,140754468913390),(1145,544992182982221832),(1146,2150190453584290749503065928286212),(1147,4990057140322484153176159209300050),(1148,262470492258846274375257702404),(1149,20771337609745775837261064124471197700),(1150,16711614633),(1151,959382182504931349),(1152,1044903837657636884),(1153,3837233538248413872133),(1154,68727664902197),(1155,11207860246),(1156,4026966052),(1157,468400752277372935),(1158,137453719216338),(1159,16980336855),(1160,139100905914530),(1161,76473819464162810965336226),(1162,990912325283381388),(1163,81919790981188),(1164,130300517498972),(1165,95668787273862),(1166,74357719601440902301991080),(1167,127558517030949),(1168,9335160511064878760114),(1169,936832844864536709),(1171,137997098647612),(1172,972895731307806868),(1173,117661570228358),(1174,77380034150470326601253037),(1175,1153045213624377377),(1176,1153052362061512877),(1177,1153058409375523029),(1178,53330475188249),(1179,563003283896442905),(1180,138000387637410),(1181,68723637919776),(1182,68723033899040),(1183,51682885550105),(1184,3557081110),(1185,1153049061916008624),(1186,83015275585544),(1187,68725181423641),(1188,887277853317234773),(1189,12550668438),(1190,563017029335531597),(1191,32947139699609123953328172),(1192,16912310364),(1194,468418346409599001),(1195,53332488224785),(1196,68726724927508),(1197,54407860551667615931891737),(1198,4026966036),(1199,8389042196),(1200,7933059317379904643124),(1201,563003285439946777),(1202,9335169511114757439640),(1203,8523409190179820552345),(1204,563009333223923732),(1205,463918594938707993),(1206,103915996954786),(1207,68725651431484),(1208,563000536661000252),(1209,14765744338),(1210,4058752127208035762198),(1211,238708374114467845),(1212,382835107532316680),(1213,90715413979161),(1214,74959046177398833338679416),(1215,1134991228871409788),(1216,1139548159443697837),(1217,92368640614409),(1218,1116971880478416921),(1219,436895898602676292),(1220,7674606730971398152334),(1221,47834460635161),(1222,563003286044188704),(1223,135255903920318),(1224,972894630655205523),(1225,53332152623124),(1226,1153060609338491070),(1227,990895282047819916),(1228,47833453633555),(1229,47833453740054),(1230,47833453740057),(1231,1044959372659425413),(1232,47833453846550),(1233,8781695128561727701157),(1234,990909028627644563),(1235,7674638263316085088398),(1236,563000534983155732),(1237,7674624745369370738828),(1238,6510329873),(1239,120960776315013),(1240,104464343220247),(1241,66498779337643682792120370),(1242,9335065932723455115348),(1243,16510730427),(1244,16980582638),(1245,788221754749403278),(1246,972878684850667668),(1247,126457864577158),(1248,788221754279641230),(1249,2072789),(1250,623988277693590468266422337676),(1251,968391031027835033),(1253,53330340814865),(1254,563003285440167968),(1255,9187586561773535666329),(1256,53332488618001),(1257,828761849185075333),(1258,105009199357977),(1259,113811198836890),(1260,936844940499099784),(1261,8117414164280642797713),(1262,69823804902881143901438114),(1263,140752991912098),(1264,56630687506451),(1265,9297920205609078169724),(1266,468430991934169110),(1267,9076766473647597731975),(1268,495453140528185385),(1269,65288783476258500376731781),(1270,1153045214162182304),(1271,860289795288826018),(1273,6789217066326187851929),(1274,1108009217821417622),(1275,846777897163235461),(1276,124257968619629),(1277,140754468946108),(1278,855780147206471815),(1279,15570935971),(1280,1022420481855627428),(1281,1022418282630906004),(1282,950362887616102533),(1283,32989308690452),(1284,127008023036070),(1285,468427692124217361),(1286,56630687973398),(1287,495453140528324646),(1288,1071971074416623761),(1289,74357719601440902302277839),(1290,127558852731087),(1291,7969952822021810364549),(1292,1153056757289156770),(1293,633899657833599033215055872102),(1294,140754267586623),(1295,1153056756215414946),(1296,138004548583588),(1297,123709890871443),(1298,7859123705255805616180),(1299,1139542110183596194),(1300,140754468757694),(1301,1787965337627713540),(1302,495453140528414761),(1303,574473698731854182975574147205),(1304,51682885287958),(1305,968371786755506323),(1306,14429888659),(1307,5838979091),(1308,4160954387),(1309,981901280825409620),(1310,53332421550148),(1311,140754468659390),(1312,56630687809558),(1313,25389877416323669033009156),(1314,468430992672604201),(1315,99517681909905),(1316,990910679573217461),(1317,1139529467276443829),(1318,7674638256168252801157),(1319,47832111587335),(1320,8389492795),(1321,6494033124651959435400),(1322,22542136057878),(1323,13154754729),(1324,990910679573217301),(1325,8389484636),(1326,50583374045252),(1327,68725651243067),(1328,563003285574426692),(1329,137454927143102),(1330,1117010915222388856),(1331,56630687997977),(1332,74960337607122626161082516),(1333,2535563671855190409825249164050436),(1334,495453140528414807),(1335,16980558062),(1336,2072807),(1337,16980304062),(1338,468430990793490473),(1339,34088014839830),(1340,118211594469526),(1341,2150187984052327146351727179268121),(1342,68725651152941),(1343,8389361723),(1344,468430992672219143),(1345,382828510462550021),(1346,468430992672809039),(1347,1044962122244161712),(1348,828746454143238280),(1349,168797668150216573936684183442075429158916),(1350,54432000286740),(1351,990910129817288852),(1352,25389877416324768745963524),(1353,108312969494662),(1354,22542136057876),(1355,468427692124086289),(1356,22542136057863),(1357,468396903785209861),(1358,123709488275664),(1359,13429792702690358820908),(1360,51682885181459),(1361,959382182505652317),(1362,990910129817288885),(1363,135255903682683),(1364,139104731537615),(1365,140754468438189),(1366,66800715437450194964250757),(1367,932341890627543180),(1368,127008023109777),(1369,16980345020),(1370,468400752277233669),(1372,1819512527466668073),(1373,16980025517),(1374,981902380337037398),(1375,84122639843412),(1376,135255903985854),(1377,1108003720128938134),(1378,68725584339012),(1379,68010121088617062100770900),(1380,468430988847120409),(1381,118761685434439),(1382,7674638256168252850309),(1383,113809185407112),(1384,53332622934033),(1385,1153056757222121634),(1386,9445840982105078423750),(1387,29140078297108),(1388,1062976519612473506),(1389,1121517267924459668),(1390,136904768676053),(1392,1126035160666005694),(1393,77380329325404800903561361),(1394,1130504673687797908),(1395,3557138452),(1396,1108003719926571031),(1397,68722496970784),(1398,74357498236005667501834391),(1399,224307687555116),(1400,7181320242),(1401,57177356402705),(1402,15503827140),(1403,77380587633858430155210914),(1404,936844940499099788),(1405,140754267586735),(1406,6493974569610130817159),(1407,16712007896),(1408,1677901841),(1409,468427692862636064),(1410,117108928127037),(1411,119861063303365),(1412,88512363937800),(1413,3837386691975785865248),(1414,468418896635412488),(1415,6912622639),(1416,56628204453895),(1417,17614360195764927892965315670062546948),(1418,468430992672677956),(1419,117110337724468),(1420,31434026881047496004640776),(1421,32988368994321),(1422,66497598583874693809471633),(1423,609123927916993239555825434662),(1424,1153058408234393753),(1425,950360688592978068),(1426,756688860172288040),(1427,127556503502957),(1428,127557107744932),(1429,136904298659993),(1430,65288783476248604302254213),(1431,1121515068900688019),(1432,50780529785106249844572200),(1433,6198795142532256833576),(1434,972878684850626695),(1435,32040076422541273222185026),(1436,7969822190145161560199),(1437,1153058960070508706),(1438,7674638263316085088392),(1440,990912328840544404),(1441,468430992404308006),(1442,127558516908205),(1443,11207614486),(1444,120410953269398),(1445,56631157776469),(1446,6789122479188201316485),(1447,3099161102320341663748),(1449,815243901531111464),(1450,7674768869354546274440),(1451,101167217918085),(1452,123709488275637),(1453,57128128270896396512624776),(1454,563003285842878496),(1455,68725651120160),(1456,5838782483),(1457,1116971880478351382),(1458,554003234286264407),(1459,837764099563708551),(1460,1040450275608510671),(1461,990910679573217413),(1462,68725986992195),(1463,7268863942938726662278),(1464,53327991848980),(1465,1153045214430691536),(1466,68723033915428),(1467,1153045214430691481),(1468,67076786634805),(1469,47834460635158),(1470,17181425839),(1471,3099323249499515797510),(1472,1819512526795538464),(1473,8302025742199402438809),(1474,170161456337575601869779096912309474443270),(1475,9445804952206936891567),(1476,968373436022988947),(1477,990910679572709523),(1478,9445854497302006997205),(1479,2097327),(1480,1013430876934635665),(1481,121510330744965),(1482,16779108542),(1483,846776247090618516),(1484,6308945939),(1485,17181917415),(1486,29140078370836),(1487,140754468946140),(1488,1116971880478941276),(1489,972895730904801415),(1490,9076870068535266394247),(1491,17181565118),(1492,1892391),(1493,544974042382540808),(1494,3099161103420054618116),(1495,8265100695865148883040),(1496,8707908162161353302184),(1498,32039854985043497655459884),(1499,7674566190327542120583),(1500,135254628802723),(1501,15089819494550180372486),(1502,828755250437603461),(1503,563003285440069692),(1504,1153060609606656093),(1505,2040024),(1506,16980385973),(1507,70126183868677649702387846),(1508,139104999809212),(1509,140751381299362),(1510,1918569482702643314692),(1511,1108004270019068039),(1512,16980557999),(1513,7969822201690503454870),(1514,1121531561642492073),(1515,923334691372802184),(1516,1013428677710028948),(1517,16711950489),(1518,1153045214162165920),(1519,8781713156155114905767),(1520,1139534964297597092),(1521,118761685901447),(1522,16980304047),(1523,136903627808903),(1524,1126023616599310490),(1525,2535563671855448907461402672087084),(1526,981897982155882520),(1527,1892423),(1528,1108012516356276359),(1529,136904768757975),(1530,1139534415481462938),(1531,139103792021668),(1532,1747425245675167748),(1533,1062973771169046661),(1534,8302007711854148878472),(1535,4021867631414518071340),(1536,123709823778976),(1537,1139534415548539042),(1538,9150598490336890814584),(1539,12819202210),(1540,1108005919353659527),(1541,118761685328007),(1542,1335398),(1543,7969952822025031721107),(1544,563017029805056045),(1545,5030592243528567713122289458528404),(1546,1892518),(1547,3837386685927398170694),(1548,1116971880478351369),(1549,1017926228882333860),(1550,1153060608397811744),(1551,563000534983090213),(1552,563000534513369133),(1553,123709353918617),(1554,1794261),(1555,563003285574426644),(1556,1152978686124417049),(1557,1008890439305035872),(1558,65894242622850078675615876),(1559,1892550),(1560,981897982155816976),(1561,47830903496712),(1562,633901773896568274677445279828),(1563,1130538760830238870),(1564,3210030734989714432004),(1565,8301827550826086908040),(1566,9076870059187202670742),(1567,140754468659263),(1568,136904298913976),(1569,1139548160517742780),(1570,140752589529248),(1571,136904768757944),(1572,68727664771117),(1573,32988368936977),(1574,53332622811168),(1575,959366236499771539),(1576,7859069662060277170216),(1577,977398225181523992),(1578,1121515609998917656),(1579,1134986279256858705),(1580,17614380569784512303384100370548695046),(1581,1008926177124515936),(1582,28412966872728175315566596),(1583,1139532215585275928),(1584,1819512527600820256),(1585,8117526774614708363417),(1586,495453140527923222),(1587,12818505747),(1588,238713322386694149),(1589,7969961801733610045575),(1590,163426221028544491710826299398),(1591,1463706163987136516),(1592,91880576138718383796715536),(1593,139099563106336),(1594,119687567288493311217205314),(1595,11953958580309893677126),(1596,8707881132868618190980),(1597,47832916992025),(1598,1769972931901112364),(1599,468427692728123400),(1600,17614380554937997909390970015904743490),(1601,1076417492458979369),(1602,8560172024453847810101),(1603,15089733919008555704326),(1604,16912310325),(1605,2515281263461092059099099814264898),(1606,56629010014249),(1607,119688268305299409180672066),(1608,8707908154466382413956),(1609,68723436593188),(1610,382835107062530056),(1611,56628405936150),(1612,463918593932075033),(1613,468430989316923400),(1614,116561924366485),(1615,391851653038546966),(1616,554003234286264358),(1617,67623992074276),(1618,139098422296600),(1619,7859051647112414560389),(1620,1035911485299957784),(1621,109414158901383),(1622,6789217058628868161672),(1623,11073454133),(1624,1153045213960863904),(1625,47833453936665),(1626,262470492037476332793527484460),(1627,7932928701997742456968),(1628,563000536124137532),(1629,7859051647112750104709),(1630,68726725247027),(1631,8486186887577254764577),(1632,68723637919792),(1633,1842030525804879918),(1634,53330475089945),(1635,544992182982221849),(1636,20771337597365468786936038550950920238),(1637,468430992404308009),(1638,1918569481602930360324),(1639,1319612968828518444),(1640,68726725238869),(1641,1153045214430625937),(1642,468400752277356569),(1643,17181818943),(1644,17614360247760827874223877889919696900),(1645,98967187406900),(1646,68726725247029),(1647,468412845562855429),(1648,4058752127208035762239),(1649,9298167940976408625307),(1650,8389042212),(1651,495453140528324649),(1652,495453140528382039),(1653,382843355748802585),(1654,1152978686124277801),(1655,1121513419298078873),(1656,53330340872217),(1657,15436669071),(1658,17614360195764928003663795611616092181),(1659,17593863929875),(1660,17614096554156082120614521895129235460),(1661,41875083675052245073449614340533616776),(1662,4161232934),(1663,68726725271643),(1664,25389988159855548839403526),(1665,15089828501747556081668),(1666,68726724976693),(1667,436895898468458528),(1668,1108009217821417670),(1669,990879888885047436),(1670,57180980633668),(1671,91269666488344),(1672,982955826473932651420346269719),(1673,103910358720529),(1674,9445746394416732020896),(1675,837766849148240017),(1676,8117540287059636330629),(1677,972861642084851847),(1678,8052379075887457743594241323638805),(1679,8006742699890412036233),(1680,609131486839312310870380584968),(1681,137455463973027),(1682,139102583685172),(1683,1139490979067232343),(1684,16980295843),(1685,9335034403677772824780),(1686,7969961814928219381896),(1687,1044962122311327951),(1688,17593863946245),(1689,139104060407996),(1690,972894631259168916),(1691,1010196854899879905402200621122),(1692,262471096758649569834780794900),(1693,118761685827763),(1694,74356907868102526896226436),(1695,16980148387),(1696,139103254085719),(1697,123709890871459),(1698,1153045214161821856),(1699,563017030879158349),(1700,16980435108),(1701,139102651064483),(1702,15101239449),(1703,51133398310982),(1704,136351858360345),(1705,15839592611),(1706,123709488152729),(1707,7932829618957179732100),(1708,1819522976048472125),(1709,14942245541958624911366),(1710,8302003224201265709204),(1711,1121514519011033236),(1712,6936754982421592703121),(1713,2535563673064448523059526073942048),(1714,563009333156831302),(1715,10773281377453854785576),(1716,7896021699202881994838),(1717,7895895594564756512854),(1718,7895967656007152246870),(1719,136904298954968),(1720,47831507533849),(1721,136904365940932),(1722,436896997912920086),(1723,609131486839312310870984622105),(1724,1459212464192790532),(1725,986407079945846932),(1726,990910679572979859),(1727,54407860731848989053452420),(1728,7969714099905612546181),(1729,7932910683750807928884),(1730,112711687209105),(1731,15089819494548301291526),(1732,9076838534540707512452),(1733,1013429776953016372),(1734,468396903785177096),(1735,262463237486290336104581316612),(1736,120409275236494),(1737,8043721781721263382580),(1738,120410952876103),(1739,7748474768760792842387),(1740,1040451374985887949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577582 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135e31484b70be5 0x1f941d3885919dd 0x1b2421880bb02c2 0x6ec28b8109097a) (w 0x104c05e8521094e 0x2e43ed83430cb2 0x138421e89d08177 0x2ec3a944a7817a)) (q (w 0x128205dc76f094e 0x129e31484af08ce 0x138421e88db0175 0x1a243ed40bb817a) (w 0x198a05cc0bb0172 0x2a0458840bb964e 0x178e0db8380817b 0x181c25083ab0ac5))) (q (q (w 0x2a436444a188b6 0x17ce3168a6e8bcf 0x22ac36485010335 0x17ca3c7c78b1222) (w 0xac23e47e58baa 0x261a421c1eb073a 0x162450a484d8732 0x21be03f8bb690bf)) (q (w 0x2932492cd8b0a75 0x2e429f4953810e 0xe2c23c453f8a86 0x43450b498781d2) (w 0x27c60868d189393 0x27241cb8c0f0e91 0x17c460583ab07b6 0x258403384b108ce)))) (q (q (q (w 0x28540bf87da942b 0x141c4d74a158266 0x285e2cb87b4935f 0x228a441c1091105) (w 0x4cc50a8475114a 0x44c51248a58962 0x5fc06a8390942b 0x28ca253c4a717ce)) (q (w 0x13fc486417982f2 0x245627f8914921b 0x2445668af91a2d 0x216e0d9885a944b) (w 0x28ce1ee8d7907b5 0x312526c3a1151d 0xe9c5474a6f8146 0x2b7e13b8894956f))) (q (q (w 0x23c2431c68510c5 0x193433d8af70572 0x2dac2538ada8573 0x2492478c467095e) (w 0x249627084ad0d1a 0x115404c805d0185 0x19c3a982db0956 0x53446287b50236)) (q (w 0x37c50a8a95028e 0x24943e981b50c5a 0x22943b7846707e6 0x52c57483da80bb) (w 0x17452640c38432 0x1a1415c405d89c2 0x2c0c061870487e7 0x2a3c3a483970196))))) (q (q (q (q (w 0x1f5c3e58a15156e 0x1dbc0da862d08ce 0x23c43ed8961114a 0x1b22061c78b09c2) (w 0x4e425583bd184a 0x1f4c27684e50186 0xfcc3ee805d08ce 0x1763c5862d09c2)) (q (w 0x2f3c3298b9b0e0d 0x17425689250d1a 0x279a02ec62d08ce 0x1a2c31c40c38272) (w 0x1a2431e46399882 0x1f6c2578add0b86 0x285a2e1c62d114a 0x1ec50b463d94aa))) (q (q (w 0x1bf4103470787b6 0x1ed406c8d790faa 0x534066802d0b2e 0xeac31e870707a6) (w 0x14c423a87d70f96 0x1f7453f81b516be 0x22943b7805d0d0a 0x46c31e40d992c2)) (q (w 0x18b423380d90956 0x170c452876f036a 0x81e4238c2281b3 0x1e9a2e1c49d0d01) (w 0xea231ec54b0b1a 0x1e0a20dc03d0836 0x305a383c7c9064a 0xa044f747a78846)))) (q (q (q (w 0x9c44949258676 0xc724f3c97701ce 0x27be479820b06ee 0x24aa50ac9830291) (w 0x25420f4a1795c2 0x6d44c640958746 0x293603d8baa883f 0x2f82490c46d1241)) (q (w 0x2b860ff8015074a 0x2bde0ff83a50ab1 0x1dda588c1fb1835 0x1ef2593c775002e) (w 0x167259fc7bb002e 0x2c1c2a94b518e62 0x1f6c01987d09757 0x5c40a4bb38f9e))) (q (q (w 0x140c0694be19012 0x101c44a4c0f89ee 0xe0c1be86630532 0x266a60bcb5f14fe) (w 0x236a4cdc04b0092 0x23846a44c1b879a 0x1c02470c5b50ec6 0x182c0b247018262)) (q (w 0x33be58289349883 0x116c1ff8bc108f5 0x77c0ee8d231242 0x4c00c80170e82) (w 0x1f943cb88dd003a 0x1a143a0862d1a96 0x4c00e864d1a4e 0x160460643ff8032)))))) (q (q (q (q (q (w 0x138422b8cd29243 0x1e7c462847f0042 0x4c00e847f09d6 0x1ec40104bc18032) (w 0x1e7c0d781b109c2 0xd1c5df837d12e2 0x37c075878b0616 0x4c0ee801d1782)) (q (w 0xc2a3d8c1d90032 0x3ac23b878b0eae 0x77c0ec81dd01be 0x27e44b44757872e) (w 0x1e7a0efc1df03b2 0x77c27084eb0396 0xe5c3ab88c50042 0x77e00c8013003a))) (q (q (w 0x11e4664829b0941 0x13ac5818a3d0f32 0x1e7c2648cc5036a 0x30340ef87b10d1a) (w 0x1e441b4863108ea 0x1ecc490813d0f52 0x35120efc62d07fe 0x1e7c0d784ad0d1a)) (q (w 0x1e5c5828cef06fa 0xffc3d9836903be 0x8422b8cb083bf 0x1e7c0d781b10d1a) (w 0x1e5c5828cef06fa 0x24840ef879b0066 0x6413483ff0f66 0x77e1b4801d0026)))) (q (q (q (w 0x2a1c5cd82ab1271 0xffe31689f48557 0xc6a250c1fb0615 0x11fa050c3190142) (w 0x11bc3a44791930e 0x109e2138c768f53 0x1ec627b85030f25 0x26d24c3c16f0351)) (q (w 0xbb40bc45058a0a 0xbb60e388ee82f3 0x3572477c6851555 0x12ec44149b588ce) (w 0x2436234890c9107 0x17622e3c5150b8d 0x183c4894245848a 0x244e0898cba8bb3))) (q (q (w 0x27a24fac62f1b11 0x19345e449f98b06 0x2f061d68d749557 0x652564c5851591) (w 0xdb453b4195837a 0x230e07688c294ef 0x305a207c005081d 0x16044144bc994b6)) (q (w 0x1e0c07587dc982f 0xe5c23b8c849977 0x211c19e4c8586a2 0x33261c88c2e908f) (w 0x334e00f801b002a 0x17e42ba82a91239 0x1a343298b9a9a2f 0x312e1a98c4a9a33))))) (q (q (q (q (w 0x185c49c82a90ae9 0x114466942a98c56 0x173c68c89310896 0x996132868d0afe) (w 0x17fc2288a2f0751 0xb5c2dc8a5703e2 0x15fc13182650f4a 0x24844ef42658d1a)) (q (w 0x160414f4a2f8d1a 0x2484603867c99a7 0xcc23a82650d1a 0x9944908c069a47) (w 0x17b2693c03308ea 0x175c137817b09f6 0x28bc69185d519a6 0x9946938a190c26))) (q (q (w 0x1a34019892108ea 0x14ec0e184c484cb 0x114424786310a82 0x142c23a82650d1a) (w 0x161c3e4426584ca 0x19142668660945f 0x52c090838c99a7 0x110c6834d23829a)) (q (w 0x28ac5458b709a0f 0xfb4691807300d6 0x138c27581b50e0a 0xe3467b4d2789d2) (w 0x348c039806b0d4e 0x6641438042871b 0x33de2098411067a 0x348e28384b91add)))) (q (q (q (w 0x2f3a5bbc4fb16ed 0x4045c54d458c5a 0x6360c68d169717 0x152c31781ff03ea) (w 0x35762c48763051a 0x200a6bac59517e5 0x15026bcc0171386 0x35e44074d898d0e)) (q (w 0xa7c21887ac9af3 0x35e44878d7908a2 0x6fc343850d0a82 0xb6460385489b37) (w 0x1eea2a4c0c515f2 0x15a26cec7c91386 0x8226cfc29d054a 0x69c5d385451182))) (q (q (w 0x23060e184bb0d1a 0x205a6d0c1bb0c95 0x202c65580330946 0x58408281090e7e) (w 0x9326d1c1a702da 0x2b402d826f05ae 0x55c17d873f03c2 0x278c3d980df020a)) (q (w 0x12ac30e88c882af 0x322c29848c98c5a 0x208462b81b70a5e 0x205c091880b1106) (w 0x1d9c13784011192 0x32ac05780ad0036 0x1ecc3fd882f0146 0x69c6d0816f0356))))))) (q (q (q (q (q (q (w 0x26c0f78ca69193 0x329e41781231016 0x82404e85110679 0x202c653826f0162) (w 0x6ac3d9882f0246 0x1cfc18f8da102de 0x69c0b6815f1192 0x315c27089d0994f)) (q (w 0x98c053833d0ece 0x2cc16780c893a3 0x208404e8cf713a2 0x205c20c84b50412) (w 0x1ecc464873f194e 0x5bc6d1816d0356 0x57c18f8da1034e 0x7bc1d280428167))) (q (q (w 0x20ca04dc26f0136 0x278c0af83250166 0x17e2059c1a702da 0x2cc2bf86e10b72) (w 0x26c10484390866 0x5b44f18da10356 0x69c0b787b304de 0x105c0fb80428137)) (q (w 0x2c4104809d067a 0x36840d5809b04c6 0x5b44f1815f063e 0x99440b409b834e) (w 0x27625d84b51016 0x28242df8bab0981 0x15fc4198c170a96 0x6c137809d0166)))) (q (q (q (w 0x32ac05780ad00b6 0xc94419809b0e7e 0x6ac3d9815f02c2 0x5b44f1816f1b42) (w 0x96c128409b834e 0x2ce3d9857f0dc2 0x278c05981571b45 0x5bc0d5805b01be)) (q (w 0x5b4082873f05be 0x26c08387dd034e 0x94c13f82548167 0x12dc40b81230afe) (w 0x2cc419870702ce 0x278c111813d105e 0x9bc02d81091016 0x26c082873f015a))) (q (q (w 0x5bc3d981ab02da 0x11642a1405b834e 0x2b629c87c88137 0x205c05681250f05) (w 0x20a42c98c46815b 0x2b440587c90952 0x12e424040ad902e 0x2f52056c521015a)) (q (w 0x1f2405686290966 0xc9465d8806815b 0x205c38381250642 0x2b63e480ad1aea) (w 0x2b60568d231015 0x20a4059c21d0bd1 0x2b624780ad0ca2 0x205c0568bdb0f05))))) (q (q (q (q (w 0x114410440ad9aea 0x55e09988168247 0x213a0b3cc6f1465 0x2fa20f7c5830416) (w 0xdac38a421d82e2 0x277212fc25f04ba 0x2745fe4433942e 0x12060ff87dc8873)) (q (w 0x1ff41b48b951051 0x1d5416e861b0632 0x4cc40b80331016 0x1d9c0e0815f0236) (w 0x120418683471396 0x120608582f10f92 0x2144fb8d130ecd 0x1aa2240c7c90902))) (q (q (w 0x1cfc0b78471025a 0x2a4051826f0412 0x25c08387b3014e 0x186c33b44718132) (w 0x216453c44a98c2a 0x6940b882088a73 0x704060844f08aa 0x8240fc8aac8b27)) (q (w 0x1cfc0b7817104de 0x25b443581910332 0x68402d41f98f66 0x324124855a8e2b) (w 0xca4209841d082e 0x7040c9815f0c62 0x9cc0268c6c8493 0xda41bd886111d6)))) (q (q (q (w 0x2454405805b01ca 0x24240f082490412 0x1c540c8834712ba 0x1f7419482df0446) (w 0x7043fd815f03f2 0x18c405180a9014e 0xfd41b481a683f3 0xd1c4b687dd1212)) (q (w 0x1cfc3e4816d0322 0x1ecc0fc80850116 0x7e605180a70382 0x92605682651065) (w 0xcc45683d50299 0x138c54543d59066 0x2104296804f0846 0x20bc24a8c4d0a5e))) (q (q (w 0x924410845d0ff6 0xf3c5bd441d81d2 0x1f640198d030296 0x3a420e851b0a32) (w 0x11743fd882f07aa 0x6d441982491042 0x95a1e7c2491042 0x41c4f187dd04b6)) (q (w 0xcc2bf80df01f2 0x3e61e787831066 0xdb4387834f199d 0x6dc2f1802f0706) (w 0x1d9c1978893115a 0x20bc16f82db0dc2 0x88c12488210f66 0x41c3ee425b857e)))))) (q (q (q (q (q (w 0xf3c3c180f904b6 0x3ec39f40f981be 0x31d45cc410b8216 0x1b2c36784e90d2e) (w 0xcd4017870f08f6 0x1f7444988ad05be 0x20bc06f80f9063e 0x924410845d0ff6)) (q (w 0x3e611183cf0f06 0x96e01983c91159 0x88c279836900b5 0x1fec0dd87dd05be) (w 0x15ea02dc7dd05ea 0x23ac41482f58406 0xd3c3858261161e 0x3b4351805b1212))) (q (q (w 0x2e641d5811b04b6 0x1fec41784951082 0x117419a80330afe 0xc7c3ee82df1066) (w 0x73a02dc3cf0f06 0x1c943738b79161e 0xd241a7869d0d46 0x242407280ed1776)) (q (w 0xb7c3fd882f1126 0x1a9c42683ec839f 0x146c28c87fb105e 0xc7c3ee833500b6) (w 0x92441083cf0f06 0xbc456425b88ba 0x2134222402f81da 0x49c5b08b7b0abe)))) (q (q (q (w 0xbc12d803308ba 0xcd402d8519039e 0x1fec417831f0fba 0x20cc124882108ba) (w 0xbe11183cf0f06 0x3e41e781550f05 0x1b7a02dc249005e 0xf3c3c18475091e)) (q (w 0x3e6124802f01f2 0x2240fb8c2f178d 0xeac07c897f0262 0xcc2bf805b16f6) (w 0x20cc01783cf0f06 0xbe4198033145e 0xbc12486751041 0x2d2c4268c7480b7))) (q (q (w 0x1fec41787fd01e6 0x92441082df0f92 0x3e63e481e508ba 0x1f720aacb0f19b1) (w 0xd3c13040f981f2 0x3b43518909105e 0x1f2464682fb0ff6 0x11743ee82df0aee)) (q (w 0x39444941cf81f2 0x3963ee80f9039e 0x39402dc05b1051 0x3e604b826e81cb) (w 0x16e02d86510f91 0x16c3c183230f19 0x19ea02dc0e5005e 0x1c1c3c641cf8ca6))))) (q (q (q (q (w 0x204c017805b0446 0xd0c19088fc8493 0xbe017824900b6 0x16e4e4862113d5) (w 0x58c0b4824992fe 0x14c463f8c8a84b7 0x1d9c62b81b70a5e 0xcbe51787fb105e)) (q (w 0xcbc03f8c4f0e7d 0xcbe109806708ea 0x1cfa19ac0471335 0x12aa1e4c08500fe) (w 0xf3e236862f15da 0x35f21eac3691181 0x2740b083c90a0e 0x43c0e183231066))) (q (q (w 0x18842508206883b 0xd1c28384870332 0x10743b382cb06f6 0x43c18f87c907aa) (w 0x70c1918833013a 0x20cc04e89ae840f 0x276103897f0646 0x81e23484f71705)) (q (w 0x58a04ec09d1041 0x43c0e184390492 0x208405688330976 0x1ee44f1409d813a) (w 0x926087831f02d2 0x25fa12dc10f04b5 0x281424443d5874e 0xf564bf810f07aa)))) (q (q (q (w 0xe9c246818f0085 0x53c4bf83d50602 0x13d20a7c25b021e 0x14c463f8429099a) (w 0x315c0db852f07ba 0x19c62783c90ece 0x1fec417814f02c2 0x28bc04e810f08ea)) (q (w 0x92412d83231066 0x272401b8b22829f 0x6ec0a74037821e 0x63e0fc8592829f) (w 0x11c40fccc070355 0x63e0c78091012e 0x1ecc124c2ff0ece 0x5740a9810f04b7))) (q (q (w 0xc7c3e4809d02b6 0xf560a784bd1066 0x1b8c03a82c511e5 0x10b42e687330d36) (w 0x9b46708b4316c2 0x20a420ec3b10416 0xf541b6836b0c56 0x12c440b87fb105e)) (q (w 0x20cc18f87c9145e 0x10721eac14f097a 0x247220ec36b06da 0x185c41485cf0b12) (w 0xedc1b48829172a 0x10744148b950c2e 0x1fec41783690356 0x20cc3e48817145e)))))))) (q (q (q (q (q (q (q (w 0x43c3d983d50492 0x12c40ad815d02a6 0x20cc18f87c9013a 0x57a124c14f097a) (w 0x6ec4bf832f865e 0x205c0878a2f0902 0x20cc04e82490962 0xcba1dbc14f097a)) (q (w 0x20cc04e810f177a 0x53c2588817097a 0x318a04ec1bb0492 0x53e3f683a30c42) (w 0xedc0a7897f0139 0x8220a7c2490a22 0x185430d8c250e3a 0x53c04e897f0fda))) (q (q (w 0x92408783b707d6 0x53e0e08700813b 0x55a124ca350791 0x55e04e880b005e) (w 0xbc40b8213196d 0x6ec18f809d1016 0x117c230824a8427 0x84e08382128497)) (q (w 0x92e23f824b08f5 0x63e3b387b3031d 0x84c3e4810704b5 0x205c17f87670492) (w 0x202c10987c9005e 0xbc40b8133013a 0xf5a124c09d1016 0x110c1cc82091b2a)))) (q (q (q (w 0x96e01788170802 0x28c053891b1829 0x27e403c88290ece 0x10a4216842507ba) (w 0x6ac1098a2f0f92 0x202c01788170266 0x20841248369013a 0x19c03c818e865f)) (q (w 0x205c09982130f92 0x63e04e880b005e 0x1a0458882bb0689 0xeac25586190c3a) (w 0x1ecc0c783dd0577 0x6ac1098a2f0c5a 0x202c01788170266 0xede1248369013a))) (q (q (w 0x23dc25585e511a1 0x30542db83c30ed6 0x315c05180a71236 0x8240838397076e) (w 0x132c22f84e3147a 0x6ac12d832f10f6 0x1fec41781330832 0x28bc01788170c5a)) (q (w 0xda404e880b0426 0x23ca12dc8210492 0x63c60a882906ee 0x246c08587c90a5a) (w 0x6ac62b80a70146 0x205c12483690266 0x84c04e880b005e 0x1ecc2708b1c865f))))) (q (q (q (q (w 0x28c053810b065e 0xda409981ab18ae 0x202c01788170492 0xe5c15d432f813a) (w 0x63c10483df07ba 0x6ac19781071b42 0x18b43d981330832 0x84c517802f102e)) (q (w 0x9241b4809d1016 0x219a0c7c82104b6 0x92625a812f08de 0x186421a868d0ced) (w 0x18b425a815710ce 0x202c0178817031e 0x2bdc046425b813a 0x84c0b08c6b0792))) (q (q (w 0x1054433861d0492 0x55c006825b0412 0xbc40b84b50c5a 0x2360c7809d1016) (w 0xe5c65683030ab1 0x37c085847d00b2 0x187422d84a3011a 0x96c104841510ce)) (q (w 0x12d43168157001a 0x274405802f102e 0xc8c5e9408d831e 0x205c0468833096e) (w 0x4cc04e880b005e 0x274405802f102e 0x144c552408d8376 0x139c2778448813b)))) (q (q (q (w 0x2ae444f88ec8217 0xb406681210d46 0x12ac1d58a4d152a 0x1f6c4b08b5f14fe) (w 0x46c0da87cb0fae 0x1f3c316805d08ce 0x63e06f8a9482af 0x46c3e7817f02ad)) (q (w 0x84e4a7865c82af 0xf741eb802901e5 0x1ccc39a86e90886 0x146428d87cb0fae) (w 0x31d42ce8d468493 0xf5c01480f30e5a 0xec43e587d707ba 0x148c10940298faa))) (q (q (w 0x159c30080290886 0x9242e682590542 0x146c1d887cb0fae 0x17da014c7d50a32) (w 0x22043c642139762 0x15741f385850fb6 0x86458683dc8493 0x173439987350dd2)) (q (w 0x96e346853e84b3 0x19f46c589310555 0x1a343c585cf1a32 0xaee0da89cc8557) (w 0xcbe275805d0f9d 0x219c12d811b1611 0x1f521dbc467095a 0x88c193865103aa)))))) (q (q (q (q (q (w 0x15743f041d5827a 0xf264d083188787 0x1dba1eac3a30919 0x7563da8bdb03aa) (w 0x166c1f5c4b915fd 0x10744c587ce883b 0x1f5220ecbdb0ede 0x10743c583c306ba)) (q (w 0xb4e16c82d2883b 0x18e20eac41d03a9 0x7560ea87d10966 0x2bfa20ecd5b0dd5) (w 0xcbc1a144358b36 0x145a197c1d50fa6 0x29121a1c3ef07f2 0x16e42fb44398c12))) (q (q (w 0x2f0c31b878c88e3 0x16e430b82128903 0x320c2b08a1f0cee 0x2cc3ea87e10b0a) (w 0x1e2c31d815b02a6 0x2f0c25b87d10446 0x23f2059c6890902 0x18c405987b51102)) (q (w 0x84e3768b508167 0x2862240c43f0a5d 0x2e9c0e78b0714ae 0x2c1a250c6890f16) (w 0x295c2fb85d5184a 0xdbc60386e10b72 0x16543c583270942 0x123c26186890f1a)))) (q (q (q (w 0xdbe0ea80b31786 0x2e3c50f85b90fe5 0x1d4c2ca878b0d12 0x6d4298843d088e) (w 0x7543e980b30ede 0x2ce1b787d1065e 0x1cc41f685b319a1 0x2ce31280b283ab)) (q (w 0x26aa197c58712a9 0x115c29e436f812e 0x6d40ab8a548943 0x1ec23a83b70fa6) (w 0xaaa0abc8a50ede 0x106c14942ab8b12 0x12e60518748876f 0x1bb2082c10510c9))) (q (q (w 0xf5a273c1d514fe 0x1e9c1f644f58a46 0x15865e485308abf 0x143e1f987e50a1d) (w 0xe0414b829b0ad1 0x148c640429b9b3e 0xeac61c8b7a8af7 0x11e43ea802d185e)) (q (w 0x11742c184eb08f6 0x1f446928bb301ca 0x1ed43ed87cf0f96 0x161c3ed40e58166) (w 0x159a2c9c7b50166 0x116c303831b15d2 0x2f344f7459b8c16 0xf1c1e582bb0a62))))) (q (q (q (q (w 0x13ac05987db076a 0x19746248212878f 0x159c3048601161e 0x11ec23c8a9b078e) (w 0x29fc3eb820b0b36 0x1d8a109c7cf09d6 0xac434086431232 0xe5c2c4854b123a)) (q (w 0x173c3e7847919b6 0xdb435043c78faa 0x227c39583170bc7 0x345a2cec39d0b3a) (w 0x16242a58c2f10a6 0x31242d7859d0b9e 0x182c30184610cba 0x164c10987d5078e))) (q (q (w 0x3943e587d70c5a 0x1ed43e784eb14fe 0x1f945f2878e8427 0x39410987dd0d0a) (w 0x30bc3f040e58fa6 0x26ec48e42138756 0x16242a58c2f086e 0x336c2e785e90c56)) (q (w 0x1dbc52281bb0faa 0x125408d81250c0e 0x1f4410987b50936 0x10dc4e0891c878f) (w 0x16242a58c2f182a 0x27e22c9c5e90c56 0x2cc3ed87d50052 0xa42e785928053)))) (q (q (q (w 0x1ed408d81250ede 0x336a014c7d10426 0xa40f78499120e 0x55c3e88213078e) (w 0x1ed43e987db01ca 0x18b428740298166 0xa20abc78b1a4a 0x3940ab87dd0b0e)) (q (w 0xa605987db0f6a 0x2d54072c44f1b25 0x6dc3a982db0116 0x309421f86c90a5e) (w 0x108401487d30f9e 0x108c29541578376 0x1f740ab887f09d6 0x1f4c28d848f1a4a))) (q (q (w 0x4941d6849a82af 0x1f4c28d81570ede 0x1a9c60d899882af 0x4940a583351a62) (w 0x84c22183ec8427 0x2d740ab87cb0fae 0x34943ee87d30ede 0x1f4c3b781b5091e)) (q (w 0x84e3e9876f11b6 0x290c22283c31331 0x52c0a38d31066a 0x84c27584ed0dee) (w 0x1f2c3eb876f024a 0x34943ee80290446 0x1112109c7d3091e 0x3cc3538465141a))))))) (q (q (q (q (q (q (w 0xec41248974875b 0x18c3ea42498426 0x55c53b85cd0492 0x18c1f342498e76) (w 0x1d24124849318ee 0xfb438183ad0046 0x13b437286f90e0a 0x55c27287d70f96)) (q (w 0x13ac01482230a46 0x1f6c2478d250fba 0xf62124c7d30166 0x41d98335073e) (w 0x84c291816b0492 0x1b9437c84eb09c2 0x13943eb87cb09da 0x123c69287dd0fa6))) (q (q (w 0x2642f3400182ae 0xb6c04580c9018e 0x111c3a981578376 0x14bc01487d3087a) (w 0x1f3c1098c250002 0x34943ee87d309d6 0x3940ab4001891e 0x1d4c0abcc2501cb)) (q (w 0x13ac3e78001036e 0x34943ee80290fa6 0xa2000c213091e 0x1f4c42b875302ae) (w 0xc20abc0010426 0x173c3158a57136e 0x15fc1f383970a96 0x1f3c5d9845d08f2)))) (q (q (q (w 0x123c014878b02ae 0x600080b30fb6 0x392018cb3d04dd 0x26b43a98029121e) (w 0x55e00087d10fa6 0x10f406481d101f1 0x55c3ee84eb0a56 0x1e2c099894b059e)) (q (w 0x1d4c0e380290116 0x1f4445287cf135a 0x349a07cc7d30002 0x1f5c296852f087e) (w 0x14b20abc1b50f96 0x6d40ab87cf00ba 0x1f443e980f90ede 0x1e2c28740f98002))) (q (q (w 0x55e00087d10c5a 0x74626585110d91 0x2542a489a50971 0x1e2c0e886c90132) (w 0xd1c67f85af0996 0x74607c8cd3037a 0x17542fd80d90bf1 0x21ec67f85af03a2)) (q (w 0x110c223875305b6 0x10f401487cb0fae 0x1f7407c88db084a 0x1f4402e876f02ae) (w 0x1763e787d30002 0x236206ccb5f09cd 0x3641b683810b02 0x33442d78ad90faa))))) (q (q (q (q (w 0xaec21e842510f6 0x1f5c3c584eb0f32 0x3e400080290f96 0x1f4c02e876f036a) (w 0xa202ec0b30fb6 0x1f7406cc7d318e6 0x1dbc3e981b500ba 0x2943d484aa80bb)) (q (w 0x1f446c1862d086e 0x21ea052c05d0002 0x26405286c90996 0xb6c4c489530192) (w 0x111c3a9808b038e 0x1e64298843d084a 0x1f5c06c87dd09d6 0x3e401487d30f96))) (q (q (w 0x1f4402e88a50f9e 0x2e459e40a58002 0x11b46d08973180e 0x22c16d80e50266) (w 0x2940d781b70ea6 0xa400087d100ba 0x96a000c78b0fa6 0x14fa014c0010976)) (q (w 0x1f3c13287d1096a 0x1a3405987db0052 0xa600081c30002 0x29e202ec2ab0001) (w 0x49452287d10756 0xc5c18e86090236 0x1f6c2c18cd710b2 0x2872052c20b0166)))) (q (q (q (w 0xc5c3168a790c32 0x4941d586090fa2 0x31942b485650236 0x82c3b780a50b92) (w 0x1f5405987db0b06 0x43da868d00ba 0x1e2c50f405d8052 0x29631680010d1a)) (q (w 0x93c12b80570441 0x29416b859703e2 0x17405980290656 0xf9c1cd40a58bae) (w 0x1f443ea80010a42 0x294059c0b30fb6 0x1dba052c0290ede 0x17f2014c0290166))) (q (q (w 0x194c3708d8b0b2e 0xa431686770caa 0x43c5868d014a 0x1e2c02e835d00ba) (w 0x2246c040018002 0x259c09989f50652 0x1761c5847c8053 0x17ea02dc05b0f11)) (q (w 0x1754225867d124a 0x27ec27c8509157a 0x19343cd83610b6a 0x2ce313880e814b) (w 0x2d1205cc11d1625 0x293a06cc54b0b12 0xdb411440e59882 0x1b3c35a80f1146e)))))) (q (q (q (q (q (w 0x3e601581e90da6 0xf52028c05118b9 0xb9c6c741578a06 0x205c017880a83a3) (w 0x8a64f38a2a8427 0xee2124c34d14bd 0xb7c430831b053a 0xa765b7892884b7)) (q (w 0xaae55e82651475 0xb3e40782651005 0x20321aec08d0f05 0x23845cf43619a82) (w 0x33e21c5c63d0bb2 0xd24424439f81ce 0x1ec0da89788767 0xbe40708c6c8773))) (q (q (w 0xf1e64289708787 0x521eac20311d1 0x2b441043e7874a 0x11161a986ec815b) (w 0x11e6252811b14a9 0x124e28584fb0029 0x28ea25cc4b70c81 0x6a2273c5010a2a)) (q (w 0x309c017450f837e 0x338c0c8453f802e 0x164e4bd85548a93 0x167617581030615) (w 0x176603d81b51865 0x584082807f0725 0xcf40548b5a8bcb 0xc8c59184868bcf)))) (q (q (q (w 0x146424b4639897a 0x33e1b580ce892f 0x13ac1a883c71351 0x103e026840e878f) (w 0x35ba31ec6830571 0x103c18b44b38966 0xc72207c2df0632 0x746002831903a2)) (q (w 0x190625f8d150d75 0x8922edc5db0cf9 0xa74000467586a2 0x1ad62348d7a853b) (w 0x2efa35dc1c110dd 0x86c4ee46c9868e 0x29c1b881a88437 0xd144b68d608da7))) (q (q (w 0x3fe07f816d0da6 0x1b4c0c880970689 0x124c51183908dbf 0x1b9600a8c2c8dc3) (w 0x86a37bc7950721 0x644b6835f06b2 0x2d7465a86bc8437 0x1f243a880cf1782)) (q (w 0x1c5609280050f86 0x182c17381651485 0x6c3724725800a 0x1cd610c89768dcb) (w 0x143738d1d1089 0xb7c092831b040a 0xd542d5865e8e93 0xb7c3d187488b57))))) (q (q (q (q (w 0x257468e86e68e93 0x1d4e16f80050f46 0x2e2a190c3210001 0xdac2f1476f8a0e) (w 0x190422580d28bc7 0x12fc5bb81c9117e 0x260c2d346418d16 0x260c0a5468b8ea2)) (q (w 0x17ec32189188f13 0x2a8c000478b8cee 0x52c19a83ac8f1f 0x107219ac1251a62) (w 0x34a20ec20f0422 0x1e923d4c8950802 0x2b3404747b590be 0x1644df47b9818e))) (q (q (w 0x33cc04b89a7017e 0x1eec01987bc8f97 0x222c4d287368f9f 0x1f4e2918c768fa3) (w 0x13941f686f318e1 0x24444b687c90002 0x10f421f87b9014e 0x1e1c3e187b70a5e)) (q (w 0xafc1a381bd016a 0x2f5c06946f38532 0x148c1ee8067184a 0xe0c49a82bf0de6) (w 0x4f40de87d1068e 0x1014270868b036a 0x1bce1df83bb0756 0x243c51a8ae10e6d)))) (q (q (q (w 0x15642b68d328fab 0x1722b6c5c10a96 0x1ac2b683971606 0x4075814d00e6) (w 0x243c2a580d30faa 0x1bcc3dd84eb0f92 0x6d43e183bb077e 0x1761d5840509c2)) (q (w 0x15b605180610355 0x24ac21784370f71 0x24f41b482bf0ada 0x15b60da813d126e) (w 0x116c1cb84f50929 0x408a8a49091a 0x36743dd81bd0ada 0x1743de84c70066))) (q (q (w 0x1a2c09e852109c2 0x1761d581d30f8e 0xf6c0a6802d01ed 0x266463a86b10432) (w 0x12565c98ab681ef 0xeec1df8a350e6e 0x1eec08a80f70f7a 0x110c29687c30f6e)) (q (w 0xeac0da805d0a62 0x25b453440f78002 0x2440ff811115f2 0xcc26487bd13ea) (w 0x1e1c00080f708ea 0x14c421e813d0a42 0x1a2c0de81b500ba 0x3de1d581d30f8e))))))))) (q (q (q (q (q (q (q (q (w 0xc227ac0eb1a71 0x23c0bc89d905a6 0x12540de87870e6e 0xc621e83bb077e) (w 0x31420bcc56d1b39 0x5e41df80310226 0x6f407b84f50f76 0xeac345813d0f86)) (q (w 0x1742988443087e 0x1e1c1f94031836a 0x98c0fc405d8c5a 0x6f445386c1093e) (w 0x3de3c384670a26 0x1cdc1a483bd0f51 0x44c0808ad712ba 0x259400080f701be))) (q (q (w 0x6d409e87c30f6e 0x1a2c018863119e6 0x5e63de890f0756 0x5e43dd8d0710f5) (w 0x5e60da87c30f6e 0x1c3a0fcc0331b39 0x1a8435186cb01a2 0x1cc03583490e16)) (q (w 0x51c56b895d0536 0x3dc00080df029a 0x4f43e187b712ca 0x1f043188cf3036a) (w 0x1f241d5868b0062 0x1f2a039c1f90f7a 0x301c2a38397050a 0x5e40d58a851a1a)))) (q (q (q (w 0x1e1c0a384d10236 0x1a2c0de81f919e6 0xc43e081b50536 0x1f241d580730f76) (w 0x1cdc1de80d281a3 0xd8c53481ff1556 0x37c0758001146a 0x243c318813d01a2)) (q (w 0x1cc3dd81f90f7a 0xda44c340738f92 0x31c15f82d3198a 0x33cc3c38067037a) (w 0x10f41d5868b0062 0x3460da80730a5e 0x37c23b8a8f0f75 0x3441ed814d072e))) (q (q (w 0x1ef4039852d09c2 0x1ce0da83ab03f2 0x346296898d11f5 0x22543768b5119fd) (w 0x3442918a7f16be 0x53463f843f005a 0x6d414d83db07ba 0x1bb45778cfe81a3)) (q (w 0x2d7c21f8443112a 0x3de0da853114fe 0x2a941b489370001 0x6f4263849f0356) (w 0xf5c3dd8397091a 0x3dc270852309d6 0x33cc09e852101be 0x6d414d868b0c62))))) (q (q (q (q (w 0xeac01887c100e6 0x1f2a07bc7b70f86 0xda46038381057e 0x33cc3c381bd0356) (w 0x46c1d5868b0062 0x3de0da80f7028e 0xafc1c18d591989 0x10fc38181bd018e)) (q (w 0x14bc62684e5087a 0x34403380f70a5a 0x1f0c3db868b00e6 0x33cc3e081b50756) (w 0x328c48240318062 0x141c049407386a2 0xe9c39b40938f9a 0x207bc12f01a3))) (q (q (w 0x454000417996b2 0x7e655780d2822b 0xa162eb8b870cf1 0x18a44b1851f0ed9) (w 0x18a40eb43bf8f76 0x25242ad41d78d12 0x1a413881fb0b66 0x1e1c3db838d0e62)) (q (w 0x16542db81b509d6 0xefc0008b210eda 0x1a2431484010f76 0xefe3e486890ad6) (w 0x9c404f89970e29 0x1a245c78ad3068a 0xefc3de84010f0e 0x4542888625036a)))) (q (q (q (w 0x1444246409f8002 0x1d5430989cf0a9e 0x12f44408d350c66 0x4318809f0eda) (w 0x116c245409f822a 0x340a27aca0d0917 0x1edc1f687050e6a 0x20da28fc4010f86)) (q (w 0x6d427a851f0916 0x74c3e089e10a22 0x120628d84808917 0x122e0da8b5d0915) (w 0x2eda27ac7b70431 0x2dc3a88099037a 0x13d463a852f087a 0x47c20087c30f6e))) (q (q (w 0xd440da838300ce 0x40439b8147029a 0x6d424580df0226 0x14441d0848c816f) (w 0x1db425e8109023f 0x1f2404f87bd016e 0x31d441a409f877e 0x1f0c3db85770b5a)) (q (w 0x117420081d30f82 0x1ef427583511352 0x27c3dd87c9077e 0x3042088634816f) (w 0x21441e8345014e 0x1cda245c0990f0e 0x53c3c3848b01fe 0x2dc00088810917)))))) (q (q (q (q (q (w 0x18c40d781b70ea2 0x31d42bb85ac816f 0xd444d4845d131a 0x74c3e087c30f6e) (w 0x13ac42b44f589d6 0x1d440e0848a8a3f 0x431888810a3e 0x2dc3e4840109ea)) (q (w 0xefc3de809f0f76 0x38c1c48498816f 0x49423d8b5d01d2 0x1f0c05b876d036a) (w 0x11740e987c10802 0x27c3dd87c909d6 0x1ef205bc3bf0f7a 0x41c00040e38a7e))) (q (q (w 0x122e1a889a881d3 0x38a083c1070002 0x27c3dd80b701be 0x13ac083409f877e) (w 0x1eea05bc0df0f92 0x2d4a05bc0b70212 0xef45a941078272 0x41c00680d30946)) (q (w 0x27c3e489630002 0x41e31480b70eda 0x1eec3c38113094d 0x30943dd4107820e) (w 0x6aa1dfc0df01c6 0x2bc4ea81ad02fa 0x45408981010e6e 0x1eec3de83bf01a6)))) (q (q (q (w 0x51c08d80df01c6 0x7e2071c1b501be 0x28c0d281710302 0x1e1c5238b53037a) (w 0x23143a8811b12b6 0x12bc06f87bb09d6 0x2dc3b680e3020e 0x37c0a387c9013e)) (q (w 0x2de05b876d036a 0x12dc59785e50949 0x6d43a8876d0266 0x18a43c381af036e) (w 0x41e0e0886481c7 0x1cdc08388570ea1 0x4cc0698b2f1746 0x2dc3e484eb09ae))) (q (q (w 0x41e3dd84b7013e 0x2b8c26585d501a5 0x10f421f887b0ea2 0x18dc15d898d10ae) (w 0x1e1c3db81d70d12 0x1f0c2758629091e 0x41c3b6878d0f76 0x2dc0718d070f92)) (q (w 0x3f2071c7bb013e 0x4dc06840fd87f2 0x38c6af817f17ce 0xbac00040d1816e) (w 0x5b459286a881c7 0x5a2083c1b50eda 0x220425e8b3900b6 0x1e1c0d781b50eda))))) (q (q (q (q (w 0x21da02dc0010c62 0x220425e86390c7e 0x14b20bec0010c62 0xda449d417f89ca) (w 0x60634485d50cfa 0x13ac3dd8c2501a6 0x1edc4f08218835b 0x2b8a0ebc1d30f82)) (q (w 0x15fc34485d5089e 0xec43c381d707ba 0x75e31281d30f82 0x1f243a88c4b0e29) (w 0x148c0eb80d10f7a 0x1c1461280d310a2 0x5f43b681251782 0x1f043e187b7035a))) (q (q (w 0x3443de809f03a6 0x13b427284e1016e 0x5f63e484eb0f76 0x2fa0d6ca511129) (w 0xf42f341d7938a 0x1cdc3e880d313e2 0x5ac68d848d0d6a 0x1d443b682f1097a)) (q (w 0x6bc0db81b500b6 0x138427587bb02fa 0x5f63e480b7013e 0x1cdc4f8803d03ad) (w 0x5ac24687d105e2 0x12f468d81af00b6 0x6dc3a881b50eda 0x2ccc05f405b816e)))) (q (q (q (w 0x25c0c482810546 0x1cdc0428ace83af 0x25c0eb819102da 0x12f4054805b1a36) (w 0x6bc0da876d016e 0x1c7202dc1b70ea2 0x301c4c3826f124e 0x1e1c1a8862500b6)) (q (w 0x6bc3e480a902fa 0x2c9202dc1b70ea2 0x44408163165a 0x2dc31884bd00b6) (w 0x1db40db8751035e 0x10bc35d405b836a 0x301c10f809700ca 0x2c9403f81ab06e2))) (q (q (w 0x6bc0e987870e6e 0x1d4405481b50eda 0xe5c31a4065836e 0x2fc140833d14ba) (w 0x194042809105da 0x16c3dd834302d6 0x3443de85210152 0x1d440d7817d016e)) (q (w 0x16e0da876d036e 0x1960d48925017d 0xcec3128689039d 0x298205fc78704de) (w 0x2fc1438043072e 0x2440c88065014e 0x5c43a88787010a 0xa3c63c40438f7a))))))) (q (q (q (q (q (q (w 0x187c60380970322 0x1cdc08380dd1afe 0x69438d80a309aa 0x1eec0218b251b42) (w 0x6dc3a881af0f0e 0x34c0b881b50eda 0x19625e86b48087 0x1db402d80d30086)) (q (w 0x2dc04f87c9036a 0xd7c36f404381a2 0x13d434480011676 0x1e1c42b8d070ea2) (w 0x5c432986250376 0x16e3de80650f76 0x16c5e18c250985 0x2f0a02dc52101a6))) (q (q (w 0x19623a85210986 0x1d440008a470bf5 0x14c442b84f5087a 0x301c3218291129a) (w 0x17543448ba70cee 0x18940dd845d0f0e 0x148423a834300ca 0x5f4021805b0f7a)) (q (w 0x1f2404f80b701a2 0x58c01b8b2480cb 0xde000888102d2 0xda405fc689174d) (w 0x12f40c0803681bb 0xde31887bb0376 0xdc3b680dd18f5 0x2dc04f805b00ca)))) (q (q (q (w 0x1f240be80d10f7a 0x6f455741078086 0xc2c3a8827f0512 0xda4603861b0d7a) (w 0x1a2405f867715a6 0x1f0c3db86250baa 0x1db408380010f0e 0x27c02d8065006e)) (q (w 0x1f2405b80d10f7a 0x1cda01bc04302fa 0xa3c4d380950146 0x5b40b783670502) (w 0x1e1c0c981990d82 0x24940d140438132 0x154169816f032e 0x1cdc0518bb7018a))) (q (q (w 0x2be402181130202 0x462021c0990f0e 0x16e28384931446 0x19625d810d02ad) (w 0x25641789c31009 0x328a04fc0270299 0x9dc1c1890504e6 0x114c56340b7869e)) (q (w 0x14340e28d88818b 0x5c460188b881a3 0x14343cb80d1018a 0x3461af8000818b) (w 0x2080c1ed0001 0xc1400041078646 0x4661848000821b 0x20abc83d0001))))) (q (q (q (q (w 0x43c000417d860e 0x6061858000821f 0x20cbc30d0001 0x44400041a390d6) (w 0x3ee07d80008223 0x2081c1030001 0xc7c00041a98606 0x7b60f9800083af)) (q (w 0x20f9c2e90001 0x7d4000421f86b2 0x7ee0fd800083eb 0xc9a0ffc1ff0001) (w 0xbc4195427785e2 0xa06178832884ff 0x2100c2f10401 0xd8c00042918602))) (q (q (w 0xbae178895a85d3 0x2176c96d0001 0xd6c0004301938e 0xc164e980008607) (w 0x2183ca010001 0x292c00043099406 0xc3651a80008617 0x218fcabb0001)) (q (w 0x2a9400043238f3a 0xca65348000864f 0x2195cad30001 0x2e5c000433b96a6) (w 0xd6e5c4800086b3 0x21afcb570001 0x1e1400043639642 0xefe354800086cf)))) (q (q (q (w 0x2141c2830001 0x291c000448d8ee2 0x129e5e280008927 0x2265cb2d0001) (w 0x45c00044d5915e 0x135e44b8000822f 0x227ac65b0001 0x27cc0004345868a)) (q (w 0x153e45b80008a47 0x22b5c8e70001 0x1544000456d916a 0x6160c280008aa3) (w 0x22bbc8990001 0x2fec00045c18bba 0x179e44680008bbb 0x219ec2f10679))) (q (q (w 0xbc4357461398c6 0x18d633280008c67 0x231bc9910001 0xbc465d46399136) (w 0x196e58880008c7f 0x2332c2f1108d 0x81c0004679968a 0x1a2e6ae8000840f)) (q (w 0x2046c08d0001 0x27400046a995ca 0x1abe5918000813b 0x21aec35d0001) (w 0xbc401446b19ad2 0x137e26f80008053 0x22cec59d0001 0x3fc00040d981b2)))))) (q (q (q (q (q (w 0x1af636f800081ff 0x10a000c21b0001 0xbc402d404385e2 0x20240e9880280b7) (w 0xbc625a80fc8437 0x1b0607688bb05f9 0x16dc2ff84110ab5 0x19a607386688823)) (q (w 0x1b7e32a81f30c45 0x1bce17689db0689 0x602387c16d07e1 0x155a38ac1f3043e) (w 0x12ec3fa47358612 0x1dc63168ac28eab 0xbb2222c34b0889 0x1a8a35ec6bd0da6))) (q (q (w 0x72a369c89f1216 0x6fc622478589f6 0xec421c83168f3b 0x1c6221cc20b0b06) (w 0x5c017471986d2 0x1ea6236821c805f 0xa625a81d30051 0x4621b1c69506c5)) (q (w 0x37c08c47b98c2a 0x34ec08d8c970292 0x144c40b47cd8946 0x10342d947d186a2) (w 0xd4433089050fab 0x1f665ed88148faf 0x16a23edc4eb19b9 0x103c48485a98bc6)))) (q (q (q (w 0x41c3c647dd81da 0x265449285f68fc3 0x1fb62eb89108bef 0x27ec2ca85b50bee) (w 0x1894341864d0f36 0x31523f9c8150d07 0x4f42ca8aff078e 0x1f6440687f3102e)) (q (w 0xb743fe47d9902a 0x1f8440a47f38f7a 0x78408c47d98fb2 0xba4074817c8feb) (w 0xa8415288ea900f 0x20c60718830854b 0x20de0878741118e 0x53c3ad858715e5))) (q (q (w 0x18e40f081ff0e82 0x18e63ec810f032e 0x20da41ec10f1379 0x272c3ad81c10e02) (w 0x231c41e84bb101a 0x18e41a3810f03fe 0x12ec239880c8e03 0x13844ab880c88e7)) (q (w 0x58c24381af0386 0x53c3ad82cb08e6 0x2e4a239c8c70e82 0x9bc0c481bb13ae) (w 0xe9c2ee8117051e 0x4640f980e308e6 0xd1c38083090d5e 0x45e087879b0c72))))) (q (q (q (q (w 0x2a22147c3a709e9 0x12346b6828f118e 0x45e08781170f7a 0x231a147c0e906b1) (w 0x2bcc3ad435983fe 0x7fc0718741029e 0xd1c0cb817d03c2 0x11ce07487d90b0e)) (q (w 0x1ef227acc3b0981 0xa3e1a38473051e 0x35b415f859704ad 0x1a02239c1f5091a) (w 0x80c12684df055e 0x46c1bd831b06d2 0x1aa42468d6d051e 0x3a408c82dd0f72))) (q (q (w 0x57a126c47303ea 0x3a4239824d1196 0x9362468d6d051e 0x10ca157c011118d) (w 0x7cc3cd836901a2 0xc6c10187f3101e 0x65c08d831905ba 0xb7418487b90d52)) (q (w 0x93415786b10232 0x38c3fa42af86b2 0x57c0338d6b0462 0x2cd403f84f48613) (w 0x82c18486b10146 0x22842f48587101e 0xb2c1b4875b0382 0x18c41c1837d057e)))) (q (q (q (w 0x1ef414787d9022e 0x53a08bc2af049a 0x3054407435981d2 0x161c18482030416) (w 0xabc0d7824d0f7a 0xd6435843098fb2 0x19f2184c1170612 0x6ac029867f0d1a)) (q (w 0xdec40683690bce 0xc243ad82cb1396 0x1ef41478117035e 0x3412029c2af049a) (w 0x1b9208bc25d0faa 0x9ba126c46b08d2 0x175421d89b70162 0x16e40fd855a851f))) (q (q (w 0xc263088ac0855f 0x34a1acc02f1b39 0x10ce3d287b51b32 0x31ac43a8281021d) (w 0x70c09980931816 0x34f2049c4ad0c62 0x30245b5848701aa 0x10cc3178c0f001a)) (q (w 0x119c3c387a50f6a 0x6bc25040d5895a 0x14ea234c147142a 0x114425684738d1a) (w 0x12862258a9c891b 0x1284607848d01a5 0x13dc52c8468891b 0x12b4233811b091a)))))))) (q (q (q (q (q (q (w 0x2e42234c0930eda 0xf6c1eb8983087a 0xeac2838485072e 0x35425684670946) (w 0x24e23480930eda 0x1c2206ac68d174d 0xe5c24244698a0e 0x1f043d283b107ae)) (q (w 0x1144069824d1a32 0x1ef42348c0f087a 0x11a46078b730126 0x1e941cd44698d1a) (w 0x1a3432385e90f82 0x141c3b681bf0a42 0x24c3de84690976 0x1efc0da84808127))) (q (q (w 0x7ec1a244698126 0x128602586a6891b 0x49424d8d310296 0x14b462684e507da) (w 0xd643db87c31542 0x11a404987bf036a 0x137e0fd81808937 0x2dc0708b13066d)) (q (w 0x29dc12f82df1282 0xcde1d88a7a84bf 0x13b463a833507d9 0xb9c4cc833716be) (w 0x52c035825f1486 0x1edc3e181471a62 0x11a40da835908ea 0x24c3df849b0a32)))) (q (q (q (w 0x14440fc425f824a 0x309424986f3012e 0x1efa0fcc787068a 0x34a19ac093135a) (w 0x28c408d88a11b0a 0x175c05382bd0406 0x1e1c24981f906e2 0x43c19a8751184a)) (q (w 0xcd612f876d0376 0xeb4309845b02c9 0xcde20080230746 0xcdc39b8b2513f9) (w 0x144463a83ed02d6 0x146c3db87c30802 0x24455743378a32 0x111458d43a38926))) (q (q (w 0x9ac06783ed0dda 0x2c941d18751036e 0xcdc06980b10356 0x1e1c3e1829506e2) (w 0x146428d8c250f6e 0xe041618444866f 0x1c0c1f6826106fa 0x9c43a881b704d6)) (q (w 0x146419b834503f2 0x43c0dd83350a36 0xd643db87870f86 0x97c3b680930f7e) (w 0x1c0c079849683f3 0x98401584410dce 0x33944ae8d6306d6 0xdf449e829904d6))))) (q (q (q (q (w 0x6dc05b8351036e 0x24c3df87b70f86 0x10a161c35903f2 0x269a021c51108aa) (w 0x22844a58c0705a6 0x2a42278923164a 0xb0c3a8804301a6 0x1db40dd81f90f0e)) (q (w 0x1ef2021cc2504be 0x2c020fcc04310d2 0x6d44f382cd1456 0xa6435086ef0dce) (w 0xd441c187b70f86 0x1efc0da80b7126e 0x7e43b6893706d6 0x3da0fcc0930f7e))) (q (q (w 0x10c3de8301026a 0x1ef423384b110ce 0x1d4207bc1f90086 0x10f4223843b0152) (w 0x10cc2ea80310a62 0x1ef404987bf036a 0xf92018c0d30086 0xa245498c070272)) (q (w 0xc42708199064e 0x1db431887870652 0x7e4186811501ee 0x97e06980430f7a) (w 0x127c147844f0f11 0x13840d584870236 0x1e1c3168031180e 0x24c3df81b508ce)))) (q (q (q (w 0x2c402187bd022a 0x97c06882ed01a6 0x3dc3b681f90f0e 0x14441d083268063) (w 0x10c3de81f90062 0xe5c2198a968063 0x1ef404987bf064e 0x13844ab40b18086)) (q (w 0xc40de87510162 0x3dc3b681b503f2 0xf3a018c0930f7e 0xf642bf87a50756) (w 0x1d444c18a97088e 0x24c3df80430f7a 0x1cdc09c869e8127 0x185c04981bd092a))) (q (q (w 0x5c45a0890d072e 0xc3401883f909fe 0x3dc3b680430f7a 0x2ada018c1f9022a) (w 0x144c02e4093822a 0x10c3de80310f92 0xc469187c68063 0x176312863c8087)) (q (w 0x10c3df80370a26 0xc601887c70f0e 0x281a021ca3709e5 0x2cc406440b18692) (w 0xab439b40c98d76 0xb4c0648091012e 0x1e1c099816b1296 0x3dc3d287ce81ef)))))) (q (q (q (q (w 0x6d40db876d0ea2 0x14ac296843d035e 0x157439387c909d6 0xda0fcc0310f76) (w 0x1e1c0fc87c700ba 0x97e228858a83f3 0x12d4178870901a5 0x11b469042898c5a)) (q (w 0x191c0d8843d01a6 0x6fc3a889830a82 0x1e94144876d0396 0x1f1c12f862d0aba) (w 0x97e3df868d1aea 0x240467541f983f2 0x1f1a144c35101d6 0xc43dd82650c82))) (q (q (w 0x7e45a587bc851f 0x1ea20fcc0310f76 0x107c3dd42ad8ca6 0x17d406942c38062) (w 0x16242e78d190d1a 0x1eec13287bd10be 0xcd60e987c70062 0x1c9c3e482c30f7e)) (q (w 0xb0e0fc87c10eda 0xc43dd84eb15a1 0x1ef421e80f6866f 0x14b40d7887f0a56) (w 0x1d4401887bb09d6 0x1f241d587bf066e 0x1f043938c2f066a 0x75207bc2c303f2)))) (q (q (q (w 0x2d7c1c681f9884a 0x13ac0da82bb1a0e 0xcd6553865c8587 0xcd419bc5af0d15) (w 0x15d448e82b1078e 0x13ac317854b0b9e 0x1c9c01887bb0f92 0xd6630d821c866b)) (q (w 0xd6431184dd0a1d 0x11b448d82b10566 0xcd43df85b701a6 0x15d42b983bb174a) (w 0x63219ac62f0a96 0xcd42a985550082 0x173c317854b0062 0x1fc09a815e831b))) (q (q (w 0x6362c4818c82bf 0xf5a19ac0eb081d 0x253a1acc3990886 0xce4669827b109a) (w 0x1f0c1a88cdd12de 0x1eec3e484eb0f6e 0xa5437943ad8062 0x312406f81bd17fe)) (w 0x21ec26984d119a2 0x29fc3db87870f86 0xc43dd87c909d6 0x79f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523413684433934409780),(2,67),(4,2150150837085292667578302660231172),(5,33551602609416438540681262),(6,1108005919353659542),(7,1805979735667294212),(10,119860593524869),(11,16979255381),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,69823768085940995202687029),(23,8322211925),(24,14295564328),(25,66527433515093),(27,1135044006570106920),(29,2150098844208105591415719610859524),(31,1044959372592316565),(33,215421516399346319471870803974),(40,28412966872742469168177156),(41,963871485595402292),(45,8302030241946846535733),(46,139104932823202),(49,1892487),(50,1013427027905290373),(52,140753998545058),(57,68726724927524),(62,31435871731116693440888848),(70,138548733771828),(73,990910129816772660),(74,8322375764),(77,9445746394417134690464),(78,1139528917520515124),(79,166650780076638213),(80,10847144909993683369990),(82,1153060607929008214),(85,62871780364736985262334088),(86,138555176222816),(88,3959857172),(89,1139528366220427350),(91,68723033874464),(92,17614360195764927892965315670062587908),(93,8560172045896539406396),(94,468430992672440327),(95,16711803070),(97,1108003719927685255),(98,1139534415011127380),(100,4219177003234163973086822221840424),(103,8389091360),(104,12684992564),(105,981897982156013608),(106,15101190334),(107,1153045214162190481),(108,15503564852),(109,140752589652184),(110,16711802943),(113,12013690932),(114,5838807047),(116,10268876852),(119,1324114371378741267),(121,1787976885251268612),(123,120957554114600),(124,262469585564328421222688948245),(125,84122639949876),(126,1108011966868947159),(127,729671110430433332),(128,95119098552372),(129,117107988783156),(130,7969714099905612619909),(131,136901614051380),(133,2535563672762438451610998977085456),(134,846777896962129972),(135,117108257234996),(136,10000310324),(138,14295408692),(139,1639378990081204277),(140,828760198978109492),(143,118761551667348),(145,9298172442926567243900),(167,828746454008995975),(170,2150190459931741683865219334553604),(171,101166680678452),(175,64986551926765506207555719),(178,5839142919),(179,257516918196412422182571917316),(181,14765203603),(187,1126020867820241083),(188,123709488275508),(190,846777896961998900),(191,563003286044237856),(192,846774597487591476),(194,139102986190900),(198,1040452474631421992),(199,81916367994905),(202,66498742345049960996716628),(203,846777896022474804),(205,1153060607593136290),(209,846764700742025268),(212,101715899752500),(214,2535568627544799430176282276905004),(229,15101296785),(231,140753998930110),(232,3910988990995329368068),(233,2040039),(234,1010196854899825853960200667180),(235,101716168220724),(239,12819128441),(244,1315075283132653572),(245,1315079681447600132),(246,92919806599220),(247,544992184458616854),(249,12550823988),(250,11342749748),(252,8275532635339742362051384898502700),(253,11611185204),(255,11074052148),(256,774711505958502453),(259,1013430326977044532),(260,1135026966690889852),(262,10625756965009499553808),(265,138552828133500),(268,1787965337627672585),(269,116556286443604),(270,137454054760658),(271,12685107252),(272,126455515504774),(274,34088887427113),(276,14647012061239996260375),(288,468430992672546863),(289,32038674249289998237212693),(290,1153060609673781417),(291,1035951067718557792),(292,68725651234869),(293,3911124121526621863942),(294,117112150016204),(300,18445188634452426693913051465051742226),(301,2150190453584585937943940529537028),(303,8117535758717977100328),(304,222108462866476),(306,123703179010133),(307,50583239294981),(308,1335320),(309,563003284902903825),(310,57181517570055),(311,102266259734690),(314,29140346839060),(315,101716101103669),(316,3837197513300155637798),(318,2147688455),(319,136351858229301),(320,136351858360373),(321,990910129816936500),(322,9445859000901902663855),(324,1044903838731378713),(326,15839584420),(327,1013402285403463720),(328,103916265316404),(333,468430990793367584),(334,534855084593248318369779728436),(335,1035947774888738918),(337,84672664223886),(338,7449518127),(339,16779108527),(340,75868876875959185482023074),(341,68010121097625910757654649),(342,15101288663),(343,127556503576628),(347,50583239565331),(348,1153060609338343586),(349,563003285440167961),(353,37782843009602184496562201),(355,140753999085795),(356,1819512527802212369),(359,8486515701484524347494),(361,102266460979345),(362,32038969473756369778688004),(369,116561924366471),(372,16980090932),(373,50779496524210751244927001),(374,103915527094324),(375,8707709976289488437393),(376,9076834035889151336601),(377,7010550962617083674769),(378,127558852591655),(383,53330475032593),(384,968391031027605556),(385,1139514621251829812),(386,828760197904244788),(387,1022420481855488052),(388,15973769406),(389,1139529467276443700),(390,14429610036),(392,544994385696464934),(393,138546786934823),(399,16979959860),(400,136901614182452),(401,139102650646580),(403,990910129817288756),(404,74960337548573631176671284),(405,1153056757221965876),(407,544979540074897433),(408,9076766473643772420231),(409,495453140528119846),(410,387356301359226901),(411,8781690628811397111860),(412,563000534983155748),(413,756686660007526440),(414,76170443977821176980406325),(417,1135030266232471759),(418,95669055668276),(427,37480611392548597437677612),(428,468427693265363014),(429,968358592548855860),(430,138546787024920),(431,101167016222772),(432,139103255052384),(433,1121520016703037492),(434,8264825944944012353545),(435,2072628),(439,936843840987472014),(447,436900846203306001),(450,80273342496835),(451,1139540463332327612),(452,262474421489161483201370275844),(453,9445872503452836634786),(454,1842018981268160537),(455,887298196832829572),(456,896305396087570564),(457,950348591616016516),(458,124804368744580),(461,468430992538525721),(463,2150158270771006118239077379776518),(465,7637681717626050486324),(468,116561924366468),(470,76168525178631800308015144),(473,46733204037657),(475,71334445664062866655125668),(476,436895896656224281),(479,7748326147773932134452),(480,2072764),(481,163426221028544491710826356742),(482,126458200121478),(483,1044903839536947253),(484,47833453936662),(487,343041183033993901702416244869455338176552),(490,70126036348767152015482888),(497,9445201396731224834073),(499,119860593467525),(500,9999712309),(501,136904768757973),(502,15053020595190753755202),(504,923326993851793540),(505,139104731496610),(506,279256165802909733),(507,932334193106534532),(509,468412297619251205),(510,986377388634980484),(511,123709488275606),(514,57180846399558),(519,3173222820734786797589),(520,1153049061714428068),(522,1067476821242126496),(524,968387732090126486),(525,14228693133),(526,2150190459327278751536607739977749),(531,97927087034389872708780102),(538,16711876777),(540,544992185599639593),(546,1842040974185308206),(548,262472305868950137102397882384),(556,1153040266292764879),(568,1153052362061250733),(569,123709823844560),(572,74356907868128908128026649),(576,53332153065504),(581,68725651185684),(582,95668585906228),(584,139103322169534),(585,97317651882036),(586,968391031698653317),(587,53332421566486),(592,15089756444153048276996),(593,118761685827734),(595,16980385844),(596,17181819059),(601,136904298954967),(604,9445854489604284416153),(613,65288783381669163299807284),(615,468425493705162760),(618,140754468642868),(619,104465618534452),(621,138003206561927),(623,846774598091571252),(627,1139532215988371540),(633,163426825749722230154764369926),(642,1139534415615606868),(654,74357719601440902302318798),(655,68725986992145),(657,6789185535631103828020),(668,1153052360920580246),(671,53332153114644),(674,9445746394417000456352),(676,5111721884058794669231065699352716),(679,9113736524086650372148),(680,139102516609076),(687,8275485593014081778220100504617026),(688,309514329667076999896671682592),(693,1139511871801598004),(694,139099563565108),(695,127558517104804),(696,8302025743848468701344),(699,139100570148916),(701,17614380554937998130765411898324729922),(711,140754468946125),(712,67625804152854),(713,8707908162154976944153),(717,9076766415366501589030),(718,959370085729984564),(721,66527634972742),(722,1076485112491466790),(723,468427692258238472),(724,3910993494594889752580),(725,563017027187785773),(726,14647097636781151133702),(729,200118431744044),(736,139103724388404),(737,9224444012877531635902),(739,9445872489157440684194),(741,46732801286149),(742,201218077605934),(745,9076843046387410395302),(748,53332152754201),(749,140752992198846),(753,213862125658156),(754,4381522934052738583677898633396369),(756,15503900878),(758,120960977617050),(759,68725986926624),(760,118761685827737),(761,16980492503),(762,1153052362061652173),(763,633901773749075396778008223906),(774,6936754982421592703109),(777,8117526774614708133940),(787,16980435134),(793,851272699623800885),(794,9482766002593492795444),(795,972894630654926900),(799,9297843628468399939605),(800,1121520013548920872),(803,1153045214430617760),(804,13429792686196140769324),(805,120409275236502),(807,16980386011),(808,56630687637529),(811,9076816018191838306482),(813,1017926228882333748),(818,623988277988702335302102024245),(819,74357424381469331744735366),(820,238718270792998917),(822,53329065615380),(823,9445872513898264248482),(826,68723637919785),(828,127558516842548),(830,17181819070),(831,131401304367238),(833,139104932773974),(837,8781713155605829156916),(840,12684009508),(843,1751936540138848260),(844,1139535514053419196),(845,1769950938648330244),(846,1787965337157812228),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,1130504672546816052),(853,609136625549358371544742027314),(855,950360687451996212),(858,120411020501140),(859,10773281374154447331332),(860,25994340200031293565616132),(862,5977465740494602641460),(863,116561924366501),(864,46733271146501),(868,851249055560015940),(870,3219749),(871,3252517),(872,83020040822866),(873,67294317479540830730241418920158445572),(874,3350821),(875,3186983),(877,3252519),(878,139104932954332),(879,1108009767241474100),(880,8302030241950000758918),(881,1769972931565568044),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1842030525603495980),(889,66497340275413366030344244),(890,855771900198133895),(891,8560329691126360490116),(893,3252549),(894,3318085),(897,14942340130748496445506),(898,14610298737421724516418),(899,9298280511169976664088),(900,123709823844559),(901,1819512527668027438),(902,468418346275381273),(903,923326994455773316),(904,1315075283132653589),(905,9150593950447405703188),(906,102815344263220),(908,139103724904511),(909,8117297060244500955284),(910,137455463948463),(911,428359293447726618612752400430),(912,139104932757692),(913,563003285440184340),(914,3210111799784886149124),(915,2072796),(916,80273342496875),(922,8560172056894273388596),(923,756685010740740136),(924,954843394345042004),(927,1134987379439861884),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(931,1008886589873487968),(932,37782842964545845110054937),(934,1139538264174731440),(935,54429382639636),(937,309517048569435383161589932057),(938,8301994201055870787732),(939,6014201564716610035733),(945,15839584452),(948,490949539357368328),(949,9445768911863837540486),(951,123709555384467),(952,118211795796118),(953,65289853454961072554352700),(959,563017030140862524),(962,15101288593),(965,77380329325391604616241244),(966,2039992),(967,959382182504931380),(968,262471096758649569837196713990),(969,1117012568181407864),(970,15571148963),(972,563003285440143392),(974,17181712589),(976,123314344747336099095494722),(977,562979093835259945),(978,126455112474729),(979,468430991934496847),(981,68726724984891),(982,139104194666711),(984,9150598491986426708088),(988,1112490274037334068),(994,9261310487124506099878),(997,8486398587000874860689),(998,4381532848454270736481048653406216),(999,7896161319035788394536),(1000,8154424768003639320629),(1001,802216581107332641890356527174),(1003,1639378992027312172),(1004,117658012811350),(1005,563009333559468085),(1006,2150148369365721665160378585382933),(1008,16711360564),(1010,16980304079),(1012,2150168177918503742550628370685956),(1014,139104261480610),(1015,1116976830361927800),(1016,88255421988844984502124548),(1020,1116972980930379896),(1022,56628204609558),(1027,1139511872741122100),(1033,47834460495897),(1038,8389484597),(1042,103909553512473),(1046,1117016417478754424),(1048,959349193935314996),(1050,56631157776466),(1052,9445849982156433260664),(1053,382835107532316694),(1055,139103388901540),(1057,10773281390098171396133),(1058,47831507476500),(1061,46733271146521),(1062,53332018872397),(1064,56631157776406),(1066,47830903496724),(1067,6510313489),(1069,53327991848977),(1070,9150620954450769625110),(1071,15503909071),(1072,4161183766),(1073,16980287693),(1075,118761685926038),(1076,14430150809),(1078,954847243776589908),(1080,14905446626656480796713),(1081,130306355986516),(1084,855780697969049745),(1085,32040039506532928642973762),(1086,140754468700348),(1089,1013427024415604872),(1090,139102651064473),(1091,76473745614132275872170136),(1092,139103792021700),(1095,139103322210492),(1096,139103724904655),(1097,3557064724),(1098,262470492037476332793191841836),(1102,77379554481079015601078406),(1103,262463237744544753136515039236),(1104,932349587208978577),(1105,972861642219094152),(1108,1153060607593390268),(1109,140754468577468),(1112,17593863929873),(1113,9297843613625530097688),(1118,136904298922168),(1119,1153045214162190489),(1121,46734747541509),(1122,1677885457),(1123,84122774044758),(1126,104463940657302),(1127,1108004270019092630),(1129,127558517137613),(1130,9187433413538822389784),(1131,1071984268623323312),(1132,57181517258799),(1134,1139500321626857493),(1135,563000536660877337),(1136,139103724871892),(1137,108308875313222),(1138,12818202662),(1141,4161183782),(1142,468400752277372953),(1143,16980082861),(1144,1121517267924459682),(1145,544992182982221832),(1146,2150190453584290749503065928286212),(1148,262470492258846274375257702404),(1151,959382182504931349),(1153,3837233538248413872133),(1156,4026966052),(1159,16980336855),(1160,139100905914530),(1161,959356890315292805),(1162,986405427121127564),(1163,81919790981188),(1165,95668787273862),(1167,127558517030949),(1168,10939736169),(1172,972895731307806868),(1174,77380034150470326601253037),(1175,1153045213624377377),(1176,1153052362061512877),(1177,1153058409375523029),(1178,53330475188249),(1179,563003283896442905),(1180,138000387637410),(1181,68723637919776),(1182,68723033899040),(1183,51682885550105),(1184,3557081110),(1185,1153049061916008624),(1186,83015275585544),(1187,68725181423641),(1189,12550668438),(1190,563017029335531597),(1191,32947139699609123953328172),(1192,16912310364),(1196,68726724927508),(1198,4026966036),(1199,8389042196),(1201,563003285439946777),(1204,563009333223923732),(1205,463918594938707993),(1208,563000536661000252),(1210,4058752127208035762198),(1214,74959046177398833338679416),(1216,1139548159443697837),(1218,1116971880478416921),(1222,563003286044188704),(1223,135255903920318),(1225,53332152623124),(1230,47833453740057),(1231,1044959372659425413),(1233,8781695128561727701157),(1236,563000534983155732),(1238,6510329873),(1240,104464343220247),(1241,66498779337643682792120370),(1242,1013428127954141332),(1243,16510730427),(1244,16980582638),(1247,126457864577158),(1249,2072789),(1253,53330340814865),(1260,936844940499099784),(1263,140752991912098),(1264,56630687506451),(1266,468430991934169110),(1267,29139205824517),(1268,495453140528185385),(1270,1153045214162182304),(1277,140754468946108),(1279,15570935971),(1283,32989308690452),(1284,127008023036070),(1285,468427692124217361),(1286,56630687973398),(1287,495453140528324646),(1288,1071971074416623761),(1289,74357719601440902302277839),(1291,9224480040024209342598),(1292,1153056757289156770),(1293,633899657833599033215055872102),(1295,1153056756215414946),(1296,138004548583588),(1298,62871005538427247334113413),(1299,1139542110183596194),(1300,140754468757694),(1301,1787965337627713540),(1302,495453140528414761),(1305,11953958580309222031364),(1307,5838979091),(1308,4160954387),(1311,140754468659390),(1312,56630687809558),(1313,25389877416323669033009156),(1314,468430992672604201),(1318,544974042382540825),(1319,47832111587335),(1321,6494033124651959435400),(1322,22542136057878),(1324,990910679573217301),(1325,8389484636),(1328,563003285574426692),(1329,137454927143102),(1330,1117010915222388856),(1331,56630687997977),(1333,2535563671855190409825249164050436),(1334,495453140528414807),(1335,7674638256168252833927),(1336,2072807),(1337,16980304062),(1338,468430990793490473),(1339,3154378774),(1340,118211594469526),(1342,68725651152941),(1343,8389361723),(1344,468430992672219143),(1345,382828510462550021),(1347,1044962122244161712),(1350,54432000286740),(1351,990910129817288852),(1352,25389877416324768745963524),(1353,108312969494662),(1354,22542136057876),(1355,468427692124086289),(1356,22542136057863),(1357,468396903785209861),(1359,13429792702690358820908),(1364,139104731537615),(1367,932341890627543180),(1368,127008023109777),(1369,16980345020),(1370,468400752277233669),(1371,990910129816895621),(1372,1819512527466668073),(1374,981902380337037398),(1375,84122639843412),(1378,68725584339012),(1380,56627600588825),(1381,118761685434439),(1382,7674638256168252850309),(1383,113809185407112),(1386,9445840982105078423750),(1387,29140078297108),(1389,1121517267924459668),(1390,136904768676053),(1391,2211045117290069552543043582017568),(1395,3557138452),(1397,68722496970784),(1399,224307687555116),(1400,7181320242),(1401,57177356402705),(1402,15503827140),(1405,140754267586735),(1406,6493974569610130817159),(1408,1677901841),(1409,468427692862636064),(1410,117108928127037),(1411,119861063303365),(1413,3837386691975785865248),(1415,6912622639),(1417,17614360195764927892965315670062546948),(1418,468430992672677956),(1419,117110337724468),(1420,31434026881047496004640776),(1423,609123927916993239555825434662),(1427,1139528367697231896),(1428,127557107744932),(1429,136904298659993),(1434,972878684850626695),(1435,32040076422541273222185026),(1438,7674638263316085088392),(1439,1139528367697362984),(1443,11207614486),(1444,120410953269398),(1446,6789122479188201316485),(1447,3099161102320341663748),(1454,563003285842878496),(1455,68725651120160),(1456,5838782483),(1457,1116971880478351382),(1458,554003234286264407),(1459,837764099563708551),(1460,1040450275608510671),(1462,68725986992195),(1464,53327991848980),(1466,68723033915428),(1469,47834460635158),(1470,17181425839),(1471,3099323249499515797510),(1472,1819512526795538464),(1474,170161456337575601869779096912309474443270),(1478,9445854497302006997205),(1479,2097327),(1482,16779108542),(1485,17181917415),(1486,29140078370836),(1487,140754468946140),(1488,1116971880478941276),(1490,9076870068535266394247),(1491,17181565118),(1492,1892391),(1493,8707908162163903733966),(1494,3099161103420054618116),(1495,8265100695865148883040),(1498,32039854985043497655459884),(1500,135254628802723),(1503,563003285440069692),(1504,53332153065494),(1505,2040024),(1509,140751381299362),(1510,1918569482702643314692),(1511,1108004270019068039),(1512,16980557999),(1514,1121531561642492073),(1515,923334691372802184),(1516,1013428677710028948),(1517,16711950489),(1518,1153045214162165920),(1519,8781713156155114905767),(1520,1139547059529613432),(1521,118761685901447),(1522,16980304047),(1525,2535563671855448907461402672087084),(1526,981897982155882520),(1527,1892423),(1528,1108012516356276359),(1529,136904768757975),(1530,1139534415481462938),(1531,139103792021668),(1532,1747425245675167748),(1535,4021867631414518071340),(1536,123709823778976),(1538,9150598490336890814584),(1539,12819202210),(1542,1335398),(1544,563017029805056045),(1545,5030592243528567713122289458528404),(1546,1892518),(1547,1135033558257049705),(1548,1116971880478351369),(1550,1153060608397811744),(1551,563000534983090213),(1552,563000534513369133),(1553,123709353918617),(1554,1794261),(1556,1152978686124417049),(1557,1008890439305035872),(1559,1892550),(1560,981897982155816976),(1562,633901773896568274677445279828),(1563,1130538760830238870),(1564,3210030734989714432004),(1566,9076870059187202670742),(1567,140754468659263),(1569,1139548160517742780),(1570,140752589529248),(1572,68727664771117),(1577,977398225181523992),(1578,1121515609998917656),(1579,1134986279256858705),(1580,17614380569784512303384100370548695046),(1581,1008926177124515936),(1582,28412966872728175315566596),(1583,1139532215585275928),(1584,1819512527600820256),(1587,12818505747),(1588,238713322386694149),(1589,7969961801733610045575),(1590,163426221028544491710826299398),(1594,119687567288493311217205314),(1595,11953958580309893677126),(1597,47832916992025),(1598,1769972931901112364),(1601,1076417492458979369),(1602,8559852246888528388117),(1603,15089733919008555704326),(1604,16912310325),(1606,56629010014249),(1607,119688268305299409180672066),(1608,8707908154466382413956),(1609,68723436593188),(1610,382835107062530056),(1611,56628405936150),(1612,463918593932075033),(1613,468430989316923400),(1614,116561924366485),(1615,391851653038546966),(1616,554003234286264358),(1618,139098422296600),(1620,1035911485299957784),(1623,11073454133),(1624,1153045213960863904),(1625,47833453936665),(1628,563000536124137532),(1630,68726725247027),(1631,8486186887577254764577),(1632,68723637919792),(1633,1842030525804879918),(1634,53330475089945),(1635,544992182982221849),(1636,1040420584163426436),(1637,468430992404308009),(1638,1918569481602930360324),(1639,1319612968828518444),(1640,68726725238869),(1641,68725852823612),(1642,468400752277356569),(1643,17181818943),(1646,68726725247029),(1647,468412845562855429),(1648,4058752127208035762239),(1650,8389042212),(1651,495453140528324649),(1652,495453140528382039),(1654,1152978686124277801),(1655,7859047130865517183001),(1656,53330340872217),(1657,15436669071),(1658,17614360195764928003663795611616092181),(1661,41875083675052245073449614340533616776),(1662,4161232934),(1664,25389988159855548839403526),(1665,15089828501747556081668),(1666,68726724976693),(1667,53332018831392),(1668,1108009217821417670),(1669,990879888885047436),(1670,57180980633668),(1671,91269666488344),(1672,982955826473932651420346269719),(1676,15503991003),(1677,972861642084851847),(1679,8006742699890412036233),(1680,609131486839312310870380584968),(1681,16711950549),(1684,16980295843),(1685,9335034403677772824780),(1686,7969961814928219381896),(1687,1044962122311327951),(1688,17593863946245),(1691,1010196854899879905402200621122),(1692,262471096758649569834780794900),(1695,16980148387),(1697,123709890871459),(1698,118761685926023),(1700,16980435108),(1701,139102651064483),(1702,15101239449),(1703,51133398310982),(1704,136351858360345),(1705,15839592611),(1706,123709488152729),(1707,7932829618957179732100),(1709,14942245541958624911366),(1714,563009333156831302),(1715,10773281377453854785576),(1717,7895895594564756512854),(1720,47831507533849),(1721,136904365940932),(1722,16711950551),(1723,609131486839312310870984622105),(1724,139103657705574),(1731,15089819494548301291526),(1734,468396903785177096),(1736,120409275236494),(1739,7748474768760792842387),(1740,1040451374985887949),(1741,139103657795686),(1743,468430990793498671),(1744,120409275179158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577582 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec1da80251999 0xd641ef847f08c2 0x13ac1cc884d0886 0x215c3a883ad079e) (w 0xdc27587c70b02 0x1f0424780f70f92 0x1c9c01887bb031a 0xdd45e6831886b3)) (q (w 0xe74024866106a2 0xf743048601151a 0x6d42b485631a1a 0x13ac3e385810a62) (w 0x10fc39387c9006e 0x1eec1ac842d0852 0x6343e080f70062 0x6360c687c104be))) (q (q (w 0xc43e7855d0f49 0x32f43558b7a84bf 0x18ac2a985af1872 0xb412f87c10a96) (w 0x298429f83c7072e 0x9942bf87bf09d6 0xbc07b87b70f9e 0xc43dd818d0f7a)) (q (w 0xc453387ba805b 0x1db207bc1d30f82 0xdc3df80f70c82 0xc459f802d0f8e) (w 0x26a016c18d0f7a 0xa3c3de84b50d1a 0x142c27d80d30392 0x188453c409b805a)))) (q (q (q (w 0x69406f818902fa 0x11409c80af0496 0x2be29b842109c2 0x186c0f9871d04dd) (w 0x1cdc18281570c2a 0xc34057833b01ef 0x34c3c387c3065a 0x1f24175850b09f6)) (q (w 0x1ef401684e10a1a 0x1eec3e3876d04ca 0x177c33b40af8062 0xd1c17686610c86) (w 0x11412541898f0e 0x1eec3e180df0676 0xc3439b418d8062 0xef40c4832903fe))) (q (q (w 0x1ef429a80af093a 0xbac3e3818d04ca 0x34c210809b0eda 0x14343e4850b09f6) (w 0xb427080310f76 0xcb418680f6815f 0x13843b682eb0f0e 0x2f8c01887bb005a)) (q (w 0x9943de818d015e 0x13ec06984210f8e 0x14343e482eb0a16 0x26c3b6802d09c2) (w 0x1ef2057c0310f76 0x2bc0e987c114ce 0xc43dd809b0eda 0x218204dc0af1aea))))) (q (q (q (q (w 0x1f72026c8eb009a 0xd4424582df1842 0x7a436a8aee815f 0x180c19c884d19ba) (w 0x122c07683510efe 0x3b43028c2081db 0xc43dd83510efe 0x26c3df802d09c2)) (q (w 0xe5c2d7876281db 0x13843dd8bbf0cc6 0xc404d802d0f7e 0x13641ad873681ef) (w 0x145c0ff851d174a 0x162457a85570b9e 0xc401686590686 0x152c076876d0136))) (q (q (w 0x106c20b85488313 0x6343158188831b 0x71c07480f7068e 0x138407688570ea2) (w 0x26c01686590f7e 0x32207bc76d0062 0x34c209830d0926 0x71c3c384d9030e)) (q (w 0x196401b87c70f9e 0x3a43c386bd0062 0x138442b8751038e 0xb41a180f70f4a) (w 0x1f1c01880ed0eda 0x26c3df8659006e 0x6d4161898c806f 0x1efc3db87c3006e)))) (q (q (q (w 0xde01887bb0136 0x140428a87e501a5 0xbc3de87c9005a 0xb601887bb006e) (w 0x602018c2e90e41 0x289c3394037922e 0x143434387ad0922 0x1a448888ee8137)) (q (w 0x22a2064c62d17ca 0x74c14f40d38a12 0x10c450940ed8f26 0x1436986ea81ef) (w 0x1b641b68c7c830f 0x1c06680a110c2 0x1194506400785be 0x6260028155062a))) (q (q (w 0x97e4488505111d 0x61e1b6836b030d 0x2c04147c0c50eb1 0xa7e00b89c3024a) (w 0x21843fe87191af1 0x312161c4a705be 0x227a062c9c3002e 0x2dfc0f181e50692)) (q (w 0xb2c25382350466 0x49c09480c50eb2 0x2544e180050586 0xa7c00b85870cb2) (w 0x16246738d78818b 0x115c2fd85ff0b92 0xb2c43987590d26 0x161c4e18659057e)))))) (q (q (q (q (q (w 0xec467642c3802e 0x1c646bc868705d7 0x1b1c0dc43058b0e 0x1e403a806d0d3a) (w 0xc1451b8381018a 0x1484002829f0586 0xdec1a3825e80db 0x1412062c0170e32)) (q (w 0x1a4c44789fb048a 0xb41bd8245868e 0x19f212fc01700da 0xda467085c90d0e) (w 0x35e41d8825f053f 0x1a4c1c540c5818a 0x270c3cb85811af2 0x141461a425f802e))) (q (q (w 0x270c326864f1122 0xb7c27942c3802e 0x32cc593856d000a 0xb0c6bc83b104da) (w 0xddc51b83791386 0x1b4016825f018a 0x1a1c16140c58d0e 0xa7c122837c8587)) (q (w 0x3141618d790762 0x5c036802d04be 0x21c04087f880db 0x44c24a40c5805a) (w 0x91601a89288227 0x29fc4d482430671 0x13843c5424386a2 0xa7e2c48a8684bf)))) (q (q (q (w 0xf7c1eb80250941 0xb0e2758968804b 0xc1608e81210d2d 0x250464a80490141) (w 0x1adc36586d7060a 0x23ac1b682428093 0x662050c2df1842 0xf9c594418d831a)) (q (w 0xb7c0244243802a 0x7d60fa802c8093 0xb2052c6930149 0x38c08c425784ae) (w 0x4d43fc40fb81f6 0x1642f8412f825e 0x232194c1351146 0xca43ec433b8782))) (q (q (w 0x31c16c8c068653 0x10f43b280a30356 0x4f4134853110ae 0x4d627587d9026a) (w 0x31c0b8844f0f25 0x124c5eb86bd0146 0x57409a81b70eca 0x207c09e826902b6)) (q (w 0x1f642588809096a 0x4d40a78ba0826b 0x12c4404833b09d6 0x1f6419484b5103e) (w 0x124c59e8344826b 0x186c0be415b93b2 0xca65ea802c82fb 0x332a041c0830059))))) (q (q (q (q (w 0x4243aa433b8b0a 0xd662cc802c8687 0x2062129c2530059 0xd6e1d583b1185e) (w 0x89c115818711d5 0x1a5c0c3c6f91466 0x7941ad8499024e 0x293c2c3881b000a)) (q (w 0x61a115c2df0f46 0x8ac232869706b6 0x293c3d18ce503ca 0xb7c40d80050066) (w 0x80c64f41878b0e 0x4942b985750756 0xc741d582f48457 0x8ac18483691966))) (q (q (w 0x8ae31585cf024a 0x13417ac02b1759 0x132c3a0438b90c2 0x1d9413287588733) (w 0x6d43ae43ad8eb6 0x6dc3bc43cf8e96 0x1a4c06943d98362 0x225436a8d6681a7)) (q (w 0xf9627184e90f42 0x22221f3c51309cd 0xcb43e643f98b2e 0x4f4549802d095a) (w 0x107e4ff838e882f 0x2ee458381df01a9 0xe3c316841f0752 0x105a20fcd750ff2)))) (q (q (q (w 0x1d0c1cb8a4d0756 0x9a42cb802d00f6 0x1fe41c7841f0b12 0x361c1f644179aea) (w 0x42e3c88ac50216 0x231423e845f0891 0xed408587b311ba 0x100438683db0846)) (q (w 0x1ec20b87390752 0x162401682690e86 0x1ca420f857f0b2e 0x14841c78397070a) (w 0x1fe449083e28217 0x303434683b11a46 0x42c3a0838f04d2 0x105e4ff83a887c7))) (q (q (w 0x1ce413287af0b2a 0xe3c085874107c6 0xf8e669817e8217 0x10d21f4c3e9090d) (w 0x24841c7441f895e 0x15fc20b838e8847 0x2c1406e837c882f 0x105c5dc8b07036a)) (q (w 0x9a421187af0c4a 0xe542bf8bf70e7e 0x42c3a3838f1526 0x73c05f8b0681bb) (w 0x31ec1b486250d12 0xe3c134841f0e82 0x24cc4b58740882f 0x1d0c13483970d12))))))) (q (q (q (q (q (q (w 0xb41c7859503a6 0x82c0164417882e 0x9a458b8321133a 0x165456e87410762) (w 0x105c1c781d30e86 0xe3c2ca89ff0752 0xde1a38036882f 0xdc5df441f92e2)) (q (w 0x3ac134403789d6 0x774275803708fe 0xb446e866c8847 0xe543d9883f04d2) (w 0xe3c08587471526 0xe5c39c84230e72 0xe3c08587471526 0xe3c2c487948853))) (q (q (w 0x10a4582838e8863 0x14a4540814a8867 0x1c1401286a70432 0x2c5427684e507da) (w 0x10cc32f86010cc6 0x1d0c2d780e101ce 0x1d1c06e82690862 0x1ca41c283970216)) (q (w 0xc540a54025871e 0xb42b2825100ce 0x90415f8ab90b9a 0x1cec0da8cef19e2) (w 0x13943008b150e06 0x198c3d5865f09da 0x15340128181068e 0x37c0ed81dd0b5e)))) (q (q (q (w 0x10a413484310e86 0xe3c085874701ba 0x1ca41c283971526 0x46420b8d50804b) (w 0x7761c781dd1526 0x13943228c11153d 0x39c353873107da 0xed422181dd01c2)) (q (w 0xb4526870d075e 0x1d0c0128d530b2e 0x1ca406f82690862 0x42c3a38397070a) (w 0x3741c784170ff2 0x86621989a8804b 0x90638685291529 0x19c0a6852907bd))) (q (q (w 0xb42cb82db04a2 0x2a4c10c82418482 0xe3c54b802103b6 0x42c3a3839701ba) (w 0x76e0ed82408433 0x15542d78b050cc5 0x4540ee42418b2e 0x8410c81db0482)) (q (w 0x2a4c1cb8395152e 0x1d1c1c7842901ba 0xe3c01282690216 0x1ecc6a58d28804b) (w 0x961c78429004a 0x135206ec73f1a7e 0x270c39f410b8d1e 0x156431983c083b7))))) (q (q (q (q (w 0x941ca83f90b6a 0xbc04a41dd8e7e 0x37600e80dc812b 0x41210cc3d9079d) (w 0x71c5a64105838e 0xe3e34686468483 0x3f21e7c3ef1b31 0x350c37040fd8c5a)) (q (w 0xbc631682f087bf 0x2892034c62d00d1 0x167c5ff43ef8026 0x105e2cf894e87f3) (w 0x347a07fc01d01fd 0x71c2f2415982b2 0x10c60de86bc8853 0x1bca1d1c0130745))) (q (q (w 0x1a142fb4433837a 0x260f28008886b 0xb2220c0050d71 0xb5c0164325864a) (w 0x406080802c85af 0xb2224c5970059 0xb6c016445b8b1a 0x8de11b802c85b7)) (q (w 0xb2168c2d10059 0x22c016423d847a 0x226044802c8117 0xb2043c0870059) (w 0x7b401640818102 0x85610a802c83db 0xb210bc2170059 0x7dc01641f183e2)))) (q (q (q (w 0x8fe11f802c83ef 0xb211cc2390059 0x75c016423b8476 0xc86190802c83af) (w 0xb2127c24f0059 0x944016425584aa 0x946111891a805b 0xcb2100c2230401)) (q (w 0x88c047432d8446 0x9de1118276811f 0x962111c2230501 0xc8c69542598b42) (w 0x3741f883f707fa 0x76e0ee873f03b6 0x15642f585b900d1 0x355c3a28ac903c2))) (q (q (w 0x16243a18025072a 0x16c24241dd8892 0x1ce202dc9b5095a 0x247c5644281928e) (w 0x7743a28025072a 0xad4128445f9aae 0xe5431785790ae6 0x1d0a15ac1dd0722)) (q (w 0x155a15ac2b508be 0x941e3845f83ea 0x1ca234c1db072a 0x155c039c5af03c2) (w 0xff423487391756 0x77422f81db07ee 0xa02234c395004a 0x1d1c6aa874500b6)))))) (q (q (q (q (q (w 0xe5415a845f08d2 0xe4c1c881db004a 0x1d0a02dc1dd07ee 0x8020eec581185e) (w 0xa2e2a985570516 0x56a15ac4490aad 0x6ec045807d087a 0x312403a815488d3)) (q (w 0x182430081270462 0x291453a81ef0416 0xec442b8c3108d2 0x78439483850b02) (w 0x7641fb83fd07e2 0x76a0aac74503b6 0x180432e41ef86a2 0xad42ac8a450b5e))) (q (q (w 0xe54012878f02aa 0x76c2c08393027a 0x1d1c02d87410762 0x146c1a88b8482ab) (w 0x82c19d860116c2 0x160413683b1148a 0x7bc65743f185be 0xe140aa83f1056a)) (q (w 0x76c1ca80250e52 0x55602d87410e8e 0xbf619c88ff05f9 0x112415a80730aa5) (w 0x1ce0ed8395004a 0x16a15ac13d04d1 0xce63a0813d04d2 0x197c27086051365)))) (q (q (q (w 0x7842ac85af0cc6 0xe141f842fd85fa 0xa2c2c487430e52 0x76c0398395004a) (w 0x308c3a340738672 0x942039c02500e6 0x17a43a142b18562 0xc041fb84bb02aa)) (q (w 0x4f413483930912 0x1ce0398025021e 0x940aac44908bd 0x7740194301872a) (w 0x1cc39c805b0e82 0x1e32039c2b50722 0x1cc3fc81dd864a 0x165414581068673))) (q (q (w 0x1fe41ca80250f1a 0x2572039c33900e6 0x1cc3a280eb03de 0xa26224828883df) (w 0x173c3ca83910ae5 0xbf2145c45b072a 0x1ce42338395004a 0x7be0ed835103de)) (q (w 0x112c228824d05f9 0x76c1a88395004a 0xbf628381bf1802 0x98427685b10cc5) (w 0x2f0435386a307da 0xce607380e104fa 0x4941be885516ba 0x6d439483850727))))) (q (q (q (q (w 0x1d1c1a880730e8a 0x7bc3a081db05fa 0x76c03987450502 0x1cc328874483df) (w 0x940aa81d30e86 0xc02140c1ef072a 0xa043fc42fd83de 0x16540ec85568503)) (q (w 0x1fe41ca802500b6 0x1d12140c2810e82 0x1daa180c0730296 0x46c346867d0b9e) (w 0x552180c3690602 0x5e439c8d5b1572 0xe041be814d0696 0xe540128729070a))) (q (q (w 0xc7409081db03de 0x48603987450602 0xe54012820b02a9 0xe42180c12103de) (w 0x173c2be867d03be 0x18b434683010e86 0x4841018281072a 0x9403d81548243)) (q (w 0x7bc0398745072a 0xf7c50d41218242 0x173c1458ab104a2 0x840e5862d0e86) (w 0x1a343ce8b8f0362 0x77e09080730e8a 0x9cc42188d9199d 0x82c56488f30b36)))) (q (q (q (w 0x77c0aa858100f6 0x18b40e584e114fe 0x9439481b10042 0x7bc0398745072a) (w 0x8609081db0502 0x7bc01081790e71 0xcb458b805a8043 0xa0431881ef00e6)) (q (w 0x109466985608243 0x48417e41df8a62 0x1d5c16141218e72 0x76421185590b5e) (w 0x76c1ca802500b6 0x1cc3a280210e8e 0x77c296405b8242 0x76466487428243))) (q (q (w 0x940aa85570b06 0xcc2bf81ef072a 0x76e02d87410502 0x16242ab81d91991) (w 0x1d040aa86510e86 0x1cc3a281ef00b6 0xb2012c025072a 0x183202dc2d703e2)) (q (w 0x674603819f01a2 0xb4413741558222 0xc0f4419d85ae 0x1a94350812b0d96) (w 0xbec3858349069e 0xcd418c821105f2 0xb52001c2df062e 0x67e18d88eb009e)))))))) (q (q (q (q (q (q (q (w 0x7662db83a10ab5 0x23a145c6ff1465 0x270c3ba4035806a 0x29c46bc42d58f06) (w 0x1c4417c42fb891e 0x1b8c1a682e11926 0x140c5f642e18d9a 0x37c4da42fd89ee)) (q (w 0x4c409680248603 0x5ce0b98d96825b 0x1dca1c2cbc3103d 0x298a1c8c3a703fa) (w 0x29142e4860911ca 0x267a1cac20b13d2 0xe8622d854b03ee 0x9121efc1f50231))) (q (q (w 0x38c1ef42458072 0xd6431d43df83ae 0x5bc5b3828087e3 0xa060d381ab02da) (w 0x23d21fbc4bd1785 0xb7c105895f0f46 0x1f9c4618165005e 0x11740e988191036)) (q (w 0x7741fb88010fc2 0xff654d8b4e82cb 0x6020fbc1f704a5 0x75c102831705ba) (w 0x1e7c1b6848d032e 0x1e7c07482ed052a 0x1340214205852a 0x10e1b682df044a)))) (q (q (q (w 0x10a026c5870465 0x20843f3820506a2 0x281a021c48f06c2 0x305440c4205869a) (w 0x59440f8581044b 0x9b41d881668467 0x940658c151032 0xb403380830112)) (q (w 0x78411980330fce 0x75c672895f0056 0x207c24783611042 0x920b3c44902ca) (w 0xc3c0c4442381f6 0x9467283de8313 0x20c04481e1175e 0x59c2248255049e))) (q (q (w 0x208411980331002 0x123c0b2881f06c2 0x22411d842282cf 0x33940fa42338106) (w 0xd84410825703c2 0x5b4466423b891e 0x9461588eb06d2 0x8ec04180890466)) (q (w 0x16dc62d42338406 0x192c647855b0842 0x6e417a80b50cca 0x2dc27086c5035e) (w 0x28434d80f304e2 0xda408d812918da 0x23ac4a080df0056 0xd4416f8ce512be))))) (q (q (q (q (w 0x112411981d70472 0x1f9c0b3820316c2 0xd84410813d1036 0x46c46640a1891e) (w 0x148c0b78c071282 0x8f411b82030f3e 0x5646158162816b 0x301c12981bb0112)) (q (w 0x257c0f080df0892 0x20841a2816f19ca 0xb4405a848f06c2 0x28416b879f033a) (w 0x20642c0803281e7 0x2d40b2881f182a 0xb5c3cf819d05a2 0x1b440d341598142))) (q (q (w 0x56407c85ab0c06 0xbe40b78c151032 0x6bc16f8ce5180e 0x3cc0eb8351127a) (w 0xb5c0ce82d1016a 0x206c3cf80a1057e 0x123c1b08821027a 0xd8441081870143)) (q (w 0x2d62478165103e 0x59440f85870141 0x3d400786b281e7 0x3e5b08a9b01ca) (w 0x4f43f38c150406 0x2d407980330142 0x3a07ac165103e 0x1f9c07a88190416)))) (q (q (q (w 0x3cc01980a1027a 0x3e05a8165103e 0xb1455c826119f9 0xd2c1a9889e816b) (w 0x7ac1a9820c81eb 0x2d43f8822f00f2 0x1a5c35186c30d96 0x39409e881b0fce)) (q (w 0x123c1b0882116c2 0x152c2c483d482b3 0x240c0ac4165982a 0xe5c0b288190416) (w 0x3cc1ad80a107b6 0x80c105822482cf 0x59c03a815902df 0xfe203ac0a101e6))) (q (q (w 0x25644d48205081a 0x3c03a8351173a 0xd8441080430142 0x180432f400f891e) (w 0x1d60408afc8087 0x20841b0879f0645 0xc0c20982848143 0x19342dd88ab0cd6)) (q (w 0xda4646881881e7 0x19341b08a3f1736 0x10d2050c8210142 0x16d41e084490fda) (w 0xd84050862d0f3e 0x6406e41599042 0x40412b40dd8026 0x15e10a805704de)))))) (q (q (q (q (q (w 0x59e5838511151d 0x61e2ea84590bf9 0x6e622d82170ba5 0x820f5c20b0665) (w 0x13e400a801b003e 0x1f9439382058a12 0x2fdc3a686be841b 0xcfc30b819d0aa6)) (q (w 0x196406e887d173e 0x23ca10ac4490b6a 0x2a02112c0790596 0x52423d824b0c0e) (w 0x802119c58100f6 0x1c2409142378082 0x48e25a82f108e6 0x11242dc82d70bfd))) (q (q (w 0x8ee22588be8473 0x94e22481f50ab5 0x9563168d450ccd 0x94a142c0dd00d1) (w 0x822181cb070b6e 0xc3e2c4885f0bea 0x8ec10481c91889 0x84c405863f096a)) (q (w 0xcce2c485f48413 0x173c54389310551 0x7f41d28a20867f 0x194441441fd8b8a) (w 0x7c00d81ee86b7 0x35433d8653002a 0x46c29c43618c5a 0x7ac18e83ab0b92)))) (q (q (q (w 0x93a1d2c20b19da 0x13dc2a0405780ae 0x6c00a802487ab 0x640f74015803e) (w 0x1fa200dc01d0026 0x20d430584630cd2 0x7c42dc828c803f 0x20c04481ee87b7)) (q (w 0x108e007880c8107 0x10d616f8b0f0005 0x6561f38abf0329 0xcd21f3c02b0b51) (w 0x13ac057445986d2 0x10d61b48434815f 0x2b5c373811d0d39 0x9f44f3883b161e))) (q (q (w 0x1f2c60343b38766 0x11ee15a832288d3 0x4861a884eb0241 0x3072242cbd70029) (w 0x1f72244c6850892 0x24244ae838304e6 0x7a43a7448d8066 0x2c0c585839d08ee)) (q (w 0x22c24241e987ca 0x192c20c839d85b6 0xc62b83690266 0x1b3c0f485310376) (w 0x12341a783490dce 0x20bc1098829161e 0x4f400282df0242 0x7d429141e98066))))) (q (q (q (q (w 0x754376829507cb 0x296c21281d7000a 0x2d7c298852d14fe 0x7a404684eb0f32) (w 0xcd20f4c2b50912 0xf041a3895d187e 0x5215ac0330d0a 0x1c9c1b48501174e)) (q (w 0x2f5c40886850006 0x1d6c58782db0116 0xcc09e82b5101e 0xb7c0f481b7035e) (w 0xe76487839c8007 0x1d6c59a85770731 0xc0eb847b0982 0x6dc0d780330c62))) (q (q (w 0x192c00a400383d2 0x2f5c21a83998832 0x1d9c16d808b0266 0xcc09e80af1052) (w 0x4f464480af0426 0x7a40db81af0066 0xe5c36441e98006 0x11240fa8735032e)) (q (w 0xe5c129419783ae 0xb0c23f84358b5e 0x13ac0cbc19701be 0xe00181e9011a) (w 0x103c5fb83691451 0x15fc484895d03c2 0xf041a38685002e 0x75c23d805283d3)))) (q (q (q (w 0x5e09e801703d2 0x305c27583c7032d 0xe001857f002e 0x1ddc00bc1b50911) (w 0xc01982b5032f 0x3f4079801483d3 0x374342862d0fca 0x7a40cb80f38cb2)) (q (w 0xc01986310992 0x7a656b80b8832f 0x1e0c414863f0765 0x48616f80050242) (w 0x4840da80af0f05 0x65c0018c890066 0x2b1421a8cd0856b 0x151c22f42c390f6))) (q (q (w 0xece5818b0b072e 0x175c053823f0579 0xabc137815b180e 0x1cd438a82db037a) (w 0x37c21e8c57072e 0x1e8469c85310f22 0x37422481f50766 0x20bc683827d071a)) (q (w 0x1e0c41481b5000a 0x296c01982c281bb 0x10943cc800509d6 0x8fe27585310a5a) (w 0x1a460385e114c5 0x117c12982af0c2e 0x37c0c642c38892 0x106c5df847f068e))))))) (q (q (q (q (q (q (w 0x63616184eb072e 0x8fc0d781b504d2 0x6d411f40dd81ba 0xad406e87770426) (w 0x3760018033032e 0x1a143f2858f0029 0x203a0cbc0fd0c9a 0x305c01781970b02)) (q (w 0x6020cbc57f078e 0x1294310861d007e 0xd1c3768a770236 0x14c421281df03aa) (w 0x29fc296879916be 0x6320efc4eb14b6 0x305c00281df035e 0x24842bf862d01e6))) (q (q (w 0x18c4264819703ea 0x77e2c08d78831b 0xc5c16e83d1006d 0x1bb41b68381052e) (w 0x2d7c298842503aa 0x29fc5b6852d0f32 0x305c65f84eb14b6 0x65c0fa818d03be)) (q (w 0x18c400184c901ba 0x6dc1ce87588007 0xc3f28489035e 0x24ec05b85a881bb) (w 0x257c672802b031b 0xda45eb8398832f 0x1d641c582db0116 0x4cc0cb81af036e)))) (q (q (q (w 0x4f44028ce512be 0x95c044802483ab 0x148c38a82d100ae 0x75c07d844901d2) (w 0x3ee3cb808983ea 0xc06e880b03aa 0x2a4051819481bb 0x10f44ec80c71222)) (q (w 0x1d6403e82db0116 0x1e5c24481af036e 0x28e3ff813d0b02 0xa6c5ae84170359) (w 0xec405b85ef0902 0x149c62e41958b02 0x257c136807d0056 0x20140ca81b719ca))) (q (q (w 0x3ec2c0813d0fbe 0x3743ff80a31016 0x169a051c0031006 0x216c03b811b1596) (w 0xb3417086f081bb 0x24dc49e80b70532 0x29bc01240fb836a 0x2abc00a824308aa)) (q (w 0x11240fa82c30836 0xc340de819585b6 0x202c06e875901f6 0x20143cb80fd002e) (w 0x28c3ba86310992 0x5e00188030b02 0x1bec67487d30ac1 0xfb43828259088a))))) (q (q (q (q (w 0x202c14d85ef16ba 0xec44f084890902 0x1dd40da80170ffe 0x1f7c40185810146) (w 0x562001c003100a 0x339200bc8210d0a 0xacc01640a3831a 0x20c138819d04de)) (q (w 0xda42d4894b0356 0x138419a813302d6 0x206c2248c8512e2 0x7841a8880d0f3e) (w 0x28c0d7895f19ca 0x206c00b83510d82 0x22206ec5810066 0x37640c80dd0f3e))) (q (q (w 0x15ba07dc289002d 0x108458a8c5b0a8e 0x107416e88f482b3 0x2d7c20f847f0046) (w 0x100427783a914fe 0x2b1413e838d07da 0x3fc0ca418d872e 0x5640c681af0432)) (q (w 0x11240fa82c3072e 0x1de43f3881b0f3e 0x20042c08033101a 0x3f407d80f31042) (w 0x203406e84c90ef2 0x200440c85810066 0x20a2001c6310006 0x18840c040dd9b36)))) (q (q (q (w 0x14e0eb805281e7 0x82415c8aa90409 0x18b400d868d05e2 0x243c2dd801481f7) (w 0x1e0c554809b01fb 0xc425895d01f6 0x84a04dc62d0036 0x99404d80fb814a)) (q (w 0x814339409b8006 0x56634687e50b7a 0x54137834117e9 0x1f9406981590bae) (w 0x52069c4910f5a 0xbc4091823b0a16 0xbba091c68d096a 0x16e40f8876705ae))) (q (q (w 0x1e0c34688c5050a 0xd1c06981230c7e 0x3ec001801b0136 0x5204dc00304ca) (w 0xbc411d81c917ba 0xd82091c68d096a 0x28c0d78c4508b2 0x1a34360881d12ba)) (q (w 0x26c001835104ca 0x1e14098867e82b3 0x19f41558da11b22 0x3540e4868d188a) (w 0x1ddc19a8369031b 0x9941a8884b12ba 0x26e001809b02b2 0x1a343f282050429)))))) (q (q (q (q (q (w 0x3540e7801482b3 0x2a400a41958d1a 0x542258942835b 0x1a3422481f50822) (w 0x16e41db82c283ab 0x1a2080c10105ae 0x34408041df8d1a 0x40604d800303be)) (q (w 0x112c2ea825f071d 0x6fc3ce82ad002a 0x820efc62d0d1a 0x40400e80130032) (w 0x99402940218006 0x13ec22582aa80a7 0x6fc3ce80db0a86 0x14c080c4c50d1a))) (q (q (w 0xc318809b0042 0x1cac32187d68043 0x1a416b81de80a7 0xc34681591016) (w 0x1c9a04dc0210f2e 0x319c5a741598a0a 0xac09e87ff031a 0x202c1a88ce512ba)) (q (w 0x16043ff826d00da 0x6360eb83e480db 0x1e5c3468b8f00da 0x84401809b0202) (w 0x3242001c0030c62 0x8a40a340218b72 0x228400a406d800a 0x308204dc1c11b42)))) (q (q (q (w 0x3e402880b70a4a 0x257c672802b05be 0x4c00c81da81f3 0xe5c05d4101803a) (w 0x4043cb40bb92e2 0x81621187788203 0x224c02481b5013d 0x12607580051042)) (q (w 0x1c9a036c06d0dcd 0x7f4387409f91c2 0x6ec49c8015034e 0x46c1b48b951b42) (w 0x4040fec94111d6 0x152c0dc885f00c6 0xc60a82030c56 0x1de43be80ae8413))) (q (q (w 0xc04f82090f06 0x251c02440af891e 0x126001855d013e 0x27c10940af815e) (w 0x116c1e342158006 0x8a402482048453 0x1260578003042a 0xcfc69784510029)) (q (w 0x34643468b9b0c2e 0x2ec270889c815f 0x7243468063185e 0x33944a381e10eee) (w 0x994052821306a2 0x116c0248101015e 0x7cc08c40498006 0x7d40dc803f04de))))) (q (q (q (q (w 0x116c080854b01b2 0x8560f9810c8177 0xd12114c62b15a9 0x18ac2a580d90372) (w 0x6e430b82a6847f 0x40411f42438c56 0x2ea024c0030092 0x18ac60a81d5047a)) (q (w 0x178c35640bb9a32 0x3c601580f10716 0x3bc34e4007800e 0x28ac5a340ef8db6) (w 0xdac15f86e7049e 0x24dc67880b706da 0x8243ba827f036a 0x33944af81e10056))) (q (q (w 0x18c42f9880b06a2 0x12440087df100a 0x756001845b0b9e 0xc53880f91015) (w 0x7543ff8801100a 0x1dd2104c13d0092 0x7543ff82090456 0x126001845b0092)) (q (w 0x75616f85a916e9 0x277c114819d1259 0x116c2e7862b136e 0x124104c68d1a32) (w 0xc11f81010006 0x21c41be40498202 0x30dc33d42298702 0x33b41b4811b0756)))) (q (q (q (w 0x8f63168c8d192e 0x128c30c83ab0729 0x46c11fc62d094a 0x16b401d424f992e) (w 0x97e2c380488077 0x9ba13fc5870065 0x2f3439142858dbe 0x194c5b480148513)) (q (w 0x34426f42978c32 0xa66663882881a3 0x2a520f9c1f30cad 0x8ca14dca991ab6) (w 0x10ac172813f17d6 0x7ac53a8317063a 0xb1405a829b06ee 0x160c10588ed0582))) (q (q (w 0x99e55a82668467 0x1fc207ac8ed01ea 0x2a6c18281410d96 0xace0b884308557) (w 0x1ca15ac3151a21 0x84a15cc86d0dea 0x234c46b40b38166 0x190c19b865c859b)) (q (w 0x27a2168c5cf172a 0xf4c1e5852f085a 0xadc1ba847d0f42 0x23d4220803b08c2) (w 0x8bc0f186e70dda 0x325c10580470622 0xdb41b5800511e6 0x20a215bc2df0b96))))))))) (q (q (q (q (q (q (q (q (w 0x16dc5ef42e194e6 0x162400a88d303fa 0xc4c42f8063182a 0x189c3c1898f0612) (w 0x40415b82e10b9e 0x18b424783690092 0xb86539882e83fb 0x3ac0da8b9d00d9)) (q (w 0xdb41b5804903fa 0xd5a036c36905c2 0xd74678831304f2 0xb8412f806d14e6) (w 0xdb41b5804906d2 0x1e8c20583f880db 0xd4416f87db177e 0x9e62f18bf883fb))) (q (q (w 0x9c13c8353183d 0xb86479820b045e 0xbc62758649177d 0x1e6429681f90a61) (w 0x1cac178837503f3 0xdac00285e30dda 0x1964275895106da 0x124c5eb809a860b)) (q (w 0xc563bd875f0266 0x8d41018067182a 0x198c0d7827b045e 0xc141a98b5f1396) (w 0x25441b4810105c2 0x1b40fe865909d6 0x8d6024836b06da 0x8d467883530609)))) (q (q (q (w 0x1b6024858700da 0x325c15b81e30171 0xdb41b5800505be 0x160c105822f004e) (w 0x84c408836711e6 0x1241b4802f0166 0x80c43c423580da 0x9ec249822f068a)) (q (w 0xd4c4e586630eb6 0x404019830504e2 0x7f4275806d06d2 0x1241b5836d046a) (w 0xc6a036c0490b0e 0x2062066c2e7019a 0x1a045ca85c9145a 0xfe20fec6430c02))) (q (q (w 0x8d6330865f09de 0x134117802704f1 0x1cac02487d702de 0x1240fe881b0bc6) (w 0x20343168369002e 0x9fc024858700da 0x5bc117404d8092 0x7f432f827b02df)) (q (w 0x124019880d0c5a 0x97c026801706a6 0x1982026c36900da 0xd72036c383125e) (w 0x9ee414823d0532 0xcb413fc1fb0219 0x1974270853b096a 0x1144200863107f2))))) (q (q (q (q (w 0x1144036834706a2 0x190c329801504f6 0x19f433d85cf0c36 0x40431684911432) (w 0x1b602480d50d1a 0x29413c895f0425 0x12c304802711ea 0x82c6768565045e)) (q (w 0x17242e782cf11e6 0xdb403688110cfa 0x14346836906d6 0x9e02682650092) (w 0x12e346862d1431 0x82c11781e30689 0x12c5c789df059e 0x1a3412f802704e2))) (q (q (w 0x1240808369009a 0xd7418988ea804f 0x3314539804b8092 0xa22026c027002e) (w 0x23cc10580470b36 0x76a023c4eb04ce 0xc54186808500fe 0x2f5a13dc77b0ebe)) (q (w 0xb4413d4289810a 0x254413381d1008e 0x40466282ff09d6 0x19641c081af0c5a) (w 0x1241bd804d06a2 0x46c61e427b804e 0x29d418e85c90756 0xa66316820b03d6)))) (q (q (q (w 0x60408680e90659 0x2e5430d816f03c2 0x18c413d82991032 0xdec0268351068e) (w 0xf02026c0270092 0x436013837b068e 0x145c0d0841306dd 0x3a40cc81910566)) (q (w 0x1dec3af8c07012e 0x18c158416f8202 0x11c0b78191982a 0xd4417f81af0c5a) (w 0xd1c66283c10096 0x9c024838106f6 0x13ac4a8826703a2 0x13466283c10096))) (q (q (w 0x9c024837b068e 0x2843428820808f 0xb740f081808097 0x2861058317045e) (w 0x28418e80e906c9 0x20620b7c8f30416 0xe04026816f0322 0xdec0258351068e)) (q (w 0x11e02380270092 0x2f5c04c81a31ad5 0x26c1b88432809b 0xacc08d804d0a2e) (w 0x99c24980e903a2 0x43410984eb06a2 0x6bc1a387770eb6 0xe041bd8cc505fe)))))) (q (q (q (q (q (w 0x404023880d1022 0x11e01980270092 0x12c66283c106b9 0xdec1a38353069e) (w 0x11e02380270092 0x652026c2df0f45 0x3464187409b8c5a 0x1a341d288290b9e)) (q (w 0x1241bd834701a6 0x34e0238101004e 0x26e3468c450135 0x28e41c784e101e9) (w 0x3114156877b002a 0x1a3400288230246 0xe94069809b0322 0xdec1c081af0d1a))) (q (q (w 0x26e0138049008e 0x17242e781eb059d 0x3a40c040d38092 0x50c16e81e10eee) (w 0x82c18e8317045e 0x64416740f591e6 0x3304346867d01ea 0xe041a380a50426)) (q (w 0x26c069803306f6 0x9e01380470092 0xfe2023c589015d 0x9a04dccbd129a) (w 0xde40fc402784be 0x1a84376872b05e2 0x34e5b684eb14fe 0x904022816d03b5)))) (q (q (q (w 0x48401d81c1034e 0x46c53986e70ece 0xdac1bb83730622 0x32341058c9706d2) (w 0xb1416082cb000a 0x12411185cb004e 0x1a14064403b8c62 0xee080803b1052)) (q (w 0x1a8c6ad811d16e1 0x20bc05a4045800a 0x2a6454180450626 0xec191835d036a) (w 0xee02480270202 0x37c3bb818b1825 0x325c4ae884b0236 0xd1c01986310446))) (q (q (w 0x1241e0872706ce 0x12c01d880f0426 0x34a01dc0330092 0x29f432c89510582) (w 0x124013804589d6 0x182c172809a8097 0x7f411a409b8c0a 0x18b41b4836b06e6)) (q (w 0x2fac04d40c9858a 0x29d418b842b05ca 0x206c00280c903d6 0x203416288d90416) (w 0xcc01d804b1032 0xc8a01dc049004e 0x20a440783c10d22 0x97c01d404b805e))))) (q (q (q (q (w 0x263c16680148077 0x16242a5819110be 0x18ac01382bf0092 0x2ca069c03b0b9e) (w 0xec2ae80d30322 0x114059c0490066 0xfd2022c049004e 0x2cc67283510192)) (q (w 0xcc40680270582 0x2e52059c0450092 0x1a2c2db80150ca6 0x3262e7885f0322) (w 0xcc022880d0166 0x1242c3803b0092 0xd72022c20d0077 0x8f405a83770536))) (q (q (w 0x20a44178313074a 0x143468027008a 0x40402380490076 0x2bc02540458076) (w 0x1142bf8583045a 0x9c024803b0202 0x11601d826501f6 0x11401382bf03bd)) (q (w 0xc4411940478076 0x92a025c0050416 0xed41d7809b18b2 0x82c2a08ced09c2) (w 0xb1416080450d1a 0x115c13287e31022 0x9c1658631075a 0x11c01d82cf0092)))) (q (q (q (w 0xb2c31883ad039a 0x11c01d80270092 0x26c02587768137 0x11c1328045059e) (w 0xafc14f80490076 0x18c402383ad08ae 0xec01380490596 0x160c54382ce808b)) (q (w 0xeb422b80450afe 0x12431882cb008e 0x9e01d8027057e 0x22541fc80431615) (w 0x17241b481ea8077 0xae2021c5f314e6 0x8943ac82d30512 0x252c0d3839902da))) (q (q (w 0x4041b481bb0266 0x282022c049004e 0xdc435282ed016a 0x3a402782e70256) (w 0x23ac53a831d062e 0x40409e80450532 0x124105848f100a 0xd443a94045804e)) (q (w 0x9e2023c36d06d6 0x12e5648a950056 0x23cc117807104f1 0x13b458f404f8416) (w 0x13c1b983e30076 0xda41b5836d008e 0x82c01387df100a 0xee02481b515d6))))))) (q (q (q (q (q (q (w 0x301c1a382dd04fd 0x24dc14c8935062e 0x1143ba832d0076 0x40431880431016) (w 0x124105862d004e 0xee01388031002 0x124401868505d5 0x10e013803b0ffe)) (q (w 0x339402680f112bd 0x1bc47940459932 0x5b415c87590596 0x1dd40dd886d034e) (w 0x82c0118a9b10aa 0x13e05a8b808047 0x1a8c01183690871 0x1f7c4028aeb009e))) (q (q (w 0x124136820b16c2 0x2142424023804e 0x1fc529404f8746 0xae40398c070342) (w 0x3a421882b3009e 0x1d643ba849301fe 0x8c0d781b7036a 0x404021880b008a)) (q (w 0x200c1058b61100a 0xec3ff80491002 0x14c5ca4023804e 0x1341fa83690bc6) (w 0x29c44058ce506a2 0x1240118027100a 0x9c06487fe8077 0x10e01d80490046)))) (q (q (q (w 0x125c381851b06fd 0xdb413086e7056a 0x272c17f826b0696 0x33ea022caeb0596) (w 0x346c03f82ed012e 0xae40398371180e 0xacc24980ff009e 0x14e0dd80e90202)) (q (w 0x1dd2022c1b70089 0x4042e080530bb2 0x170440580450eb2 0x2014080803b0086) (w 0x9c40080490fbe 0xccc00a40238046 0xda406a81588077 0x10e0138049191a))) (q (q (w 0xc7c0c28bcb0a09 0x202c34681010086 0x2e6c4014043804e 0x9c405864d0086) (w 0x320a021c0230d1a 0x794066867d033e 0x3394026895f06d2 0x1f7c40282df191a)) (q (w 0x10c011868d004e 0x12a021c0490416 0x9c43ba806d06ee 0x35541b4836b06da) (w 0x201408083a500d2 0x9c67683ab0086 0x10e02480230d1a 0x33b402183b10ffd))))) (q (q (q (q (w 0x124011868d004e 0x173c0c8867c8087 0x12401380431006 0xea011c0230d1a) (w 0x9e2e7868d1a32 0x8e02485870045 0xe2c672403b90d2 0x2c3c0f48b708087)) (q (w 0x1dc2024c1b505be 0x12e1d583cd128a 0x21ec5818397064d 0x10e021895e80a7) (w 0x14a036c6fd18ed 0x14c429784e1099a 0x14e2f7848f0046 0x1f941f984fd0029))) (q (q (w 0x7ba037c62d10c6 0x204043819302da 0xb6c5eb85110132 0x4dc566802480e3) (w 0xe6422780a90272 0xb6c1b48071002a 0x6bc10c8043184a 0x1e0c4af819701be)) (q (w 0x1bc23a8c890076 0x5a2039c02304d2 0xa74012818b048a 0x43c0eb8bcf07be) (w 0x119c31684b10506 0x309418180148137 0x24c01140a18046 0x24c24182c28127)))) (q (q (q (w 0x219c25583bd004a 0xc3401184670c5a 0xf8c56f865e8127 0x186c3218181068e) (w 0x940f681550d02 0x46c09c8a77019e 0x28421085d50126 0x18b42f78115061a)) (q (w 0x8c037835d0efa 0x9404c80748127 0x92059c113002a 0x2a41d1843b077a) (w 0xb6c05985d5089e 0x6bc10c80ff184a 0x14039809b0126 0x1de2039c02304d2))) (q (q (w 0x8c039809390d2 0x25741a4804880e7 0x982024c1b513ce 0xe0c484809b84e6) (w 0x384351870b126a 0xb7c4f38b0f0092 0x6d4002882904fa 0x2dc4f381d48167)) (q (w 0x32240da80b3126e 0x1a041b789388167 0x175422780a9057a 0x250400a83690406) (w 0x4fc16d807110c2 0x309405181af0432 0x20844af80df01ce 0x6c0378c890166)))))) (q (q (q (q (q (w 0x1cc09e862d0046 0x1ce1d382c28037 0x112401640b3804a 0x12ac02f805503ea) (w 0x12c66f402d877a 0x52c0a68d211522 0x8c233862d08ea 0x28406180b280bf)) (q (w 0x8c233862d061a 0x64012401b8036 0x1e0a009c01d0026 0x6cc458401990d2) (w 0x24ec09f8860803b 0x6e009801a8143 0x1e672800712bd 0x2e5418481b91271))) (q (q (w 0x9ba059c0130b9e 0x18b412189b707b6 0x6e009801b0b9e 0x152c06c82170509) (w 0x341205ac013182a 0x61a064c25d082e 0x19dc32a819d0892 0x12b423382550baa)) (q (w 0x34e009868d0c5a 0x34c009845b015d 0x19d200dc0230036 0x2c6454a4047808e) (w 0x98411440af80f6 0x2a64162811d0d46 0x161c0da80af14aa 0x1e0c057c2df0cd2)))) (q (q (q (w 0x1bc00d882f0076 0x34e00980050046 0x334101820b1a1d 0x11d4672895f01e2) (w 0xec026877d0046 0x2932066c0d30036 0x17bc1f1843f11f2 0x6d46348d770096)) (q (w 0x119c23a862d06a2 0x207400d85870046 0x12e06980cd000a 0x206c01180470125) (w 0x1bc02588210036 0x1542025c0130046 0x2a6402f4093865a 0x6c03d8587036a))) (q (q (w 0x8c037835d019b 0x1be00980050096 0xa12066c0050199 0x2c1c00a854b0cb6) (w 0x6ac20c8cf3014e 0x4c233862d0956 0x6f41d1811281a7 0x9409c833081eb)) (q (w 0x1d2c0de815b01ea 0x119c316843d088e 0x2f5a07dc013061a 0x30c255801500b2) (w 0x124c07a80250272 0x14c02cc1af0432 0x1df41868c2501f6 0x8c233862d0076))))) (q (q (q (q (w 0x161c002806f0096 0x12c06680130036 0x12ac23480d280a7 0x3d40128bf10272) (w 0x119c3168493037a 0x1be0098c25061a 0x161c3f3827d00bd 0x6c01d877900f6)) (q (w 0x309402c80530096 0x12c233862d061a 0x12e009803b0046 0x21841b484910031) (w 0x8c02583ff0236 0x257c17e8a588033 0x119c01d877b16d2 0x93c011804b095a))) (q (q (w 0x8c02584ad0032 0x52200cc01b0b0e 0x293403d83970602 0xffc08d801b0032) (w 0x18b40258d090756 0x8c02581790046 0x6e5838a8e8033 0x5201dc1c717ad)) (q (w 0x6b4063404b82ce 0xb6c029c1bd17ae 0x113c00a40598116 0xb6c5eb805300bf) (w 0x3361c38bf6818f 0x138402ec01300b9 0x25c603828081a7 0x34b204bc0130122)))) (q (q (q (w 0x3d6192808b0376 0x3ee3f280fd0db9 0x19c07ec1bd018d 0x243c462814d0eca) (w 0x43630d86708203 0x10f422380590ec9 0x4c31683f280b3 0x4761e787928227)) (q (w 0x3d2090c4e10225 0x6d43ac877518aa 0x1e0207ac48f036e 0x6a095c80910d2) (w 0x39c34e87050842 0x30944af80e101be 0x13b43fb882b04fa 0x4ac0da880909ca))) (q (q (w 0x1384090883309d6 0x314c08484868037 0x4c478412b8f02 0x2b6c06f895e826f) (w 0x16fc46985fe8273 0x73c33d80150c2e 0x24ec3448369017e 0xd64314806905ae)) (q (w 0x138409c868901ea 0x3d600d801309d6 0x16e40f883b70ab5 0xd641a3813985ae) (w 0x24cc40580691096 0x50e00983590d12 0x50c38384b90f05 0x6c07a83590d12)))))))) (q (q (q (q (q (q (w 0x217c08e40f58242 0x4ac4158046823b 0x4864048467091e 0x4f4095c2770f19) (w 0x3d427581210287 0x161411f414d89c2 0x4dc10d87750266 0x13ac090814d18aa)) (q (w 0x48607a84e1091e 0x152c2c485b50b25 0x5561dc8808829b 0x185c5fb82370aa5) (w 0x98c2ca85b5173e 0x202a0acc68f0336 0x138406f8adb00ba 0x1e0a0b3c01b0242))) (q (q (w 0x202c56d81090cda 0x3d40b384e100ba 0x56202ec01b0242 0x19b20acc01309c2) (w 0x5660ac87830c7e 0x5640b3c4b71785 0x3d4090801b00ba 0x4dc6ba88008037)) (q (w 0x1de202ec01b09c2 0x17406980ad128e 0x12dc1c2405d8036 0x5202ec01b00ba) (w 0x12ca069c44d08a6 0x2e6a02ec05d09c2 0x1a3412a8451052e 0x119c270870908e6)))) (q (q (q (w 0x17440f8809095a 0x20401240f58036 0x1a343ce80148243 0x20ca09bc1bf071e) (w 0x1e0407a820d128e 0x3d602e801b103e 0x11b4006860f0439 0x310c4af8832801b)) (q (w 0x136c0d280df0306 0xa44df8cf318d6 0x15c40068015082a 0x12d46aa81330a7a) (w 0x3d4006c0130392 0x6c02e881f09c2 0x33cc4df80c08037 0x17645987748053))) (q (q (w 0x3061d783b5073d 0x3d628884ff0029 0x44a0accaaf0f25 0x25c55741138a26) (w 0x1c4043801514ca 0xb6c61281bd00a6 0x215c2988765087a 0x122c06f81b50036)) (q (w 0x207c00d81131066 0x3ac0da8100810f 0x21c40489631066 0x209a043c781103e) (w 0x1c4c0434101991a 0xb4c557804a82df 0x6f461280971296 0x29544e5811b0eca))))) (q (q (q (q (w 0x6d4089883306a2 0x1e040b780df0026 0x1e040aa8087103e 0x9ba025c087103e) (w 0x4c49c40878026 0x5560098a1e8227 0xcaa0b7c0131431 0x4c24941838026)) (q (w 0x61e009871a830b 0x171a0c5c0130689 0x4c33741938026 0x6660098c06832f) (w 0xb4a0cdc0130551 0x4c214419f8026 0x1a600980688347 0xd0a0d2c0130861))) (q (q (w 0x4c21941a78026 0x56e009815a835b 0x2220d9c0131795 0x4c0c640898026) (w 0x676009819c831b 0xb0a02bc01300ad 0x4c19f41c18026 0x7460098208839b)) (q (w 0xc8a0eac0130565 0x4c03941db8026 0x1ce106804a8027 0xfa20efc8df1011) (w 0x141c256846706a2 0x1cc41981df0096 0xa8a025c7810036 0x11bc0b684ab19e6)))) (q (q (q (w 0x11bc0d140738266 0x64c3c941a3894a 0x1f94342890f17a2 0x1d401441938c5a) (w 0x67406380971692 0x1cc0418ba11296 0x18b400d81bb0266 0x9043fc40298096)) (q (w 0x1d941118075829e 0x20cc245885701be 0x4cc4a580730326 0x12c316801b0376) (w 0x12a00dc81f0052 0x233a00dc01b0246 0x27c00d40298c5e 0xa2039c04b110a))) (q (q (w 0x207a014c1330962 0x12c0148809078e 0x1cc00d85891066 0x35541dd882c8053) (w 0xa400d804b001a 0x1a44128138801b 0xa66ba87788037 0xf0a025c4af1785)) (q (w 0xb7c1388139068e 0x1a24002827d00d2 0x4ac1ac804b036a 0x1a2400d4073801a) (w 0x9dc6ba88010b2a 0x34039804b0f1a 0x1f9462f80fa8037 0x1cc1e3878280e7)))))) (q (q (q (w 0x4ac1ac804b0eea 0x59c006801b0052 0x1024267400d801a 0xa64e18be08037) (w 0xce449d404b9066 0x2d741a8895f024a 0x20ac0068815036a 0x3062039c7810fee)) (q (w 0x12a04fc06701fa 0x12e006881f00e6 0x1ce2838c25026d 0x2054092883b1012) (w 0x31e0258781001a 0x1a3406b8cb10989 0x31a06bc457037e 0x1e0400680d7130a))) (q (w 0x2144be404b8096 0x35e56780f4818f 0xcf416c8bd702b1 0x35c0258109122a) (w 0x1af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523413684433934409780),(1,126458065264680),(2,67),(3,309517050119078978943369674776),(4,262469584605138265085242023954),(5,33551602609416438540681262),(6,14429388853),(7,123155570753623),(9,968391026798919720),(10,14631420108),(11,15033401440),(12,1761401),(13,57180846399496),(14,53327991832593),(15,17614360265098335838291605338993270809),(16,8560244125484031705220),(17,1736825),(18,9798992004),(19,15503990990),(20,139104865665144),(22,609131486839776234415470313512),(23,8322211925),(24,139104932757556),(25,66527433515093),(26,684629066171596841),(27,53803250067910460447424564),(29,923334690903040136),(31,1044959372592316565),(33,562996137070862360),(34,309517050192924520726537773073),(35,563008231094689817),(36,32040334685952308592975892),(37,136349643374645),(38,68723033874473),(39,65892951143571298534334516),(40,28412966872742469168177156),(41,981899079788404872),(43,574460400068223070638363279400),(44,74961444285639866391863336),(45,1044930232446943272),(46,9298113859840010592280),(47,119860794851473),(49,1892487),(50,1013427027905290373),(52,17181630636),(54,14942331120250841038918),(55,118211795361844),(56,64382863780206538440220712),(57,1843413),(58,614073875718630197164890005624),(62,31435871731116693440888848),(64,79723788034088),(65,689131016530862120),(67,12483674284),(68,10268082216),(69,84122371432488),(70,138548733771828),(71,684622468900487209),(73,9335169511112810332201),(74,8322375767),(75,720658413483303032),(77,1819512527802212389),(78,1139528917520515124),(79,9150566911252086595593),(80,562984041838747669),(81,4612163429127631929348),(82,139103322161238),(85,62871780364736985262334088),(86,138555176222816),(87,36573917189971610255564825),(88,3959857172),(89,1108012514678243368),(90,1108012516019437608),(91,68723033874464),(92,17614360195764927892965315670062587908),(93,1040455223208214568),(94,468430992672440327),(95,16711803070),(96,2150190460838805019495259122638869),(97,1108003719927685255),(98,9150242665829321605160),(99,9150274191577006022776),(100,37782252628212986235281461),(102,9335115478367206867108),(103,8389091360),(104,97868145918004),(105,123709689569425),(106,15101190334),(107,5111781302760910001132568809766965),(108,15503564852),(109,140752589652184),(110,126458937704550),(113,12013690932),(114,5838807047),(116,10268876852),(118,981897982155620454),(119,119989651124392436487471108),(120,262468677726265576030675836946),(121,950362886475251764),(122,14832804046),(123,9076843046387410673871),(124,309517049934625066048190480408),(126,119856499327016),(127,87970796412980),(128,9150620954449091665961),(129,117107988783156),(130,972861642219069573),(131,136901614051380),(133,139104932765748),(134,1139540462862303411),(135,117108257234996),(136,10000310324),(137,16845750444),(138,14295408692),(139,1639378990081204277),(140,828760198978109492),(142,9150625511935057764472),(143,118761551667348),(144,657605269384101928),(150,10268893316),(151,9150553418602596302968),(154,614075084644440797446239076404),(155,15101296858),(161,136892754763801),(166,1139537705022431257),(167,828746454008995975),(170,140753998561452),(171,101166680678452),(173,936836693155184692),(175,64986551926765506207555719),(178,1040439273041764360),(179,16711868569),(181,14765203603),(183,140753998692524),(185,945858736152543379),(187,1126020867820241083),(188,123709488275508),(190,1130506872912248884),(191,563003286044237856),(192,846774597487591476),(193,140753998684212),(194,11879456820),(195,990876590685733012),(196,32040334640914662447964164),(197,11678351412),(198,95667779698728),(199,81916367994905),(200,15503712297),(202,135255031382206),(203,1153060609606721710),(204,1564844),(205,9261337509272361509036),(206,12483698728),(207,12483698833),(209,74356907868097579362451601),(210,84672328638516),(211,123709353820313),(212,101715899752500),(214,990887585466425396),(217,17181565100),(220,1108012517094187048),(224,118210653749288),(229,15101296785),(230,9445863496804613234896),(231,140753998930110),(232,15503990824),(233,2040039),(234,120406456541236),(235,101715093651496),(236,127557644689572),(237,16980303924),(238,16711360552),(248,11611185192),(249,9076816018191838306356),(250,11073388584),(251,8560118003801261121576),(253,11611185204),(255,11074052148),(256,774709854475821097),(258,123159664394264),(259,1013430326977044532),(265,138552828133500),(266,846779546632224820),(268,123155504037921),(269,116556286443604),(271,12685107252),(272,126455515504774),(273,136351857418281),(277,127558851682329),(284,140751448416296),(285,1153045214162182297),(291,1035951067718557792),(292,68725651234869),(294,117112150016204),(296,95668719894569),(297,129755525840936),(299,8560118009300698333224),(300,2251604984737215724848239918391314),(301,2150190453584585937943940529537028),(304,222108462866476),(306,123703179010133),(310,57181517570055),(314,29140346839060),(315,101715026550825),(316,3910993498993204699140),(318,2147688455),(325,15053011584692426702852),(326,15839584420),(327,1139534415010627600),(328,103916265316404),(338,7449518127),(339,16779108527),(341,257511477366028790703314886677),(343,127556503576628),(349,563003285440167961),(355,140753999085795),(356,1819512527802212369),(359,8486515701484524347494),(362,83571205898264),(363,11879686184),(365,11879456808),(369,116561924366471),(372,16980090932),(373,1152978686124417065),(375,8707709976289488437393),(377,7010550962617083674769),(378,3099219650765100589062),(381,16979378263),(382,8302030245798761136152),(383,53330475032593),(387,1022420481855488052),(389,1139529467276443700),(390,14429610036),(392,544994385696464934),(393,138546786934823),(400,136901613223976),(404,1121531561642491944),(406,136351858229289),(407,544979540074897433),(413,56631157776425),(428,16712015912),(429,9298194909239468957721),(430,138546787024920),(431,101167016222772),(433,1121520016703037492),(452,262474421489161483201370275844),(453,3099332256699643002901),(456,65289853351369484025176124),(457,2535563673064448460005832286011417),(461,468430992538525721),(464,127007888285736),(465,932333093527789620),(468,116561924366468),(479,7748326147773932134452),(482,126458200121478),(483,1044903839536947253),(484,47833453936662),(490,9445746396066267922592),(492,123155503128593),(493,15503564840),(499,3910993494594889752597),(501,136904768757973),(502,15053020595190753755202),(503,7674683292164526555269),(504,1153058410314793000),(507,16711852185),(508,490934144717930540),(509,468412297619251205),(510,257516917126375168417258946566),(514,57180846399558),(520,1153049061714428068),(523,4021795574921199894572),(525,14228693133),(529,123159664861280),(531,97927087034389872708780102),(546,1842040974185308206),(548,1908776),(557,15638257704),(568,1153052362061250733),(572,74356907868128908128026649),(576,53332153065504),(578,8043708254428364677256),(581,68725651185684),(587,53332421566486),(595,16980385844),(596,17181819059),(619,104465618534452),(655,68725986992145),(674,9445746394417000456352),(679,9113736524086650372148),(687,8275485593014081778220100504617026),(693,1139511871801598004),(699,139100570148916),(701,17614380554937998130765411898324729922),(712,67625804152854),(718,959370085729984564),(721,66527634972742),(722,1076485112491466790),(724,3910993494594889752580),(725,563017027187785773),(729,200118431744044),(737,9224444012877531635902),(742,201218077605934),(749,140752992198846),(756,15503900878),(758,120960977617050),(759,68725986926624),(777,8117526774614708133940),(794,9482766002593492795444),(795,972894630654926900),(808,56630687637529),(818,623988277988702335302102024245),(820,238718270792998917),(826,68723637919785),(828,127558516842548),(833,139104932773974),(844,1139535514053419196),(849,1823994134176776196),(852,1130504672546816052),(855,950360687451996212),(858,120411020501140),(871,3252517),(884,14499618272979467206722),(886,1842030525603495980),(891,8560329691126360490116),(897,14942340130748496445506),(898,14610298737421724516418),(901,1819512527668027438),(904,1315075283132653589),(906,102815344263220),(910,137455463948463),(911,428359293447726618612752400430),(914,3210111799784886149124),(922,8560172056894273388596),(928,963850593599782998),(932,37782842964545845110054937),(935,54429382639636),(945,15839584452),(948,490949539357368328),(951,123709555384467),(962,15101288593),(966,2039992),(969,1117012568181407864),(974,17181712589),(979,468430991934496847),(984,9150598491986426708088),(988,1112490274037334068),(994,9261310487124506099878),(1000,8154424768003639320629),(1004,117658012811350),(1008,16711360564),(1015,1116976830361927800),(1020,1116972980930379896),(1022,56628204609558),(1027,1139511872741122100),(1033,47834460495897),(1038,8389484597),(1046,1117016417478754424),(1048,959349193935314996),(1050,56631157776466),(1052,9445849982156433260664),(1058,47831507476500),(1064,56631157776406),(1067,6510313489),(1069,53327991848977),(1070,9150620954450769625110),(1071,15503909071),(1089,1013427024415604872),(1091,76473745614132275872170136),(1118,136904298922168),(1122,1677885457),(1123,84122774044758),(1130,9187433413538822389784),(1137,108308875313222),(1146,2150190453584290749503065928286212),(1156,4026966052),(1159,16980336855),(1161,959356890315292805),(1162,986405427121127564),(1178,53330475188249),(1179,563003283896442905),(1181,68723637919776),(1183,51682885550105),(1184,3557081110),(1187,68725181423641),(1189,12550668438),(1198,4026966036),(1199,8389042196),(1205,463918594938707993),(1210,4058752127208035762198),(1216,1139548159443697837),(1225,53332152623124),(1231,1044959372659425413),(1233,8781695128561727701157),(1238,6510329873),(1240,104464343220247),(1243,16510730427),(1244,16980582638),(1247,126457864577158),(1249,2072789),(1253,53330340814865),(1264,56630687506451),(1266,468430991934169110),(1267,29139205824517),(1270,1153045214162182304),(1284,127008023036070),(1285,468427692124217361),(1286,56630687973398),(1287,495453140528324646),(1288,1071971074416623761),(1291,9224480040024209342598),(1301,1787965337627713540),(1307,5838979091),(1312,56630687809558),(1313,25389877416323669033009156),(1314,468430992672604201),(1318,544974042382540825),(1319,47832111587335),(1322,22542136057878),(1333,2535563671855190409825249164050436),(1334,495453140528414807),(1335,7674638256168252833927),(1338,468430990793490473),(1354,22542136057876),(1355,468427692124086289),(1367,932341890627543180),(1369,16980345020),(1371,990910129816895621),(1374,981902380337037398),(1382,7674638256168252850309),(1395,3557138452),(1400,7181320242),(1401,57177356402705),(1405,140754267586735),(1411,119861063303365),(1415,6912622639),(1417,17614360195764927892965315670062546948),(1429,136904298659993),(1435,32040076422541273222185026),(1454,563003285842878496),(1456,5838782483),(1457,1116971880478351382),(1458,554003234286264407),(1464,53327991848980),(1466,68723033915428),(1470,17181425839),(1471,3099323249499515797510),(1478,9445854497302006997205),(1479,2097327),(1485,17181917415),(1492,1892391),(1498,32039854985043497655459884),(1504,53332153065494),(1505,2040024),(1512,16980557999),(1515,923334691372802184),(1516,1013428677710028948),(1517,16711950489),(1526,981897982155882520),(1527,1892423),(1529,136904768757975),(1531,139103792021668),(1538,9150598490336890814584),(1545,5030592243528567713122289458528404),(1546,1892518),(1547,1135033558257049705),(1552,563000534513369133),(1553,123709353918617),(1554,1794261),(1556,1152978686124417049),(1559,1892550),(1584,1819512527600820256),(1588,238713322386694149),(1590,163426221028544491710826299398),(1594,119687567288493311217205314),(1595,11953958580309893677126),(1597,47832916992025),(1601,1076417492458979369),(1603,15089733919008555704326),(1604,16912310325),(1606,56629010014249),(1613,468430989316923400),(1614,116561924366485),(1616,554003234286264358),(1618,139098422296600),(1620,1035911485299957784),(1624,1153045213960863904),(1625,47833453936665),(1628,563000536124137532),(1633,1842030525804879918),(1634,53330475089945),(1642,468400752277356569),(1643,17181818943),(1646,68726725247029),(1648,4058752127208035762239),(1650,8389042212),(1652,495453140528382039),(1656,53330340872217),(1658,17614360195764928003663795611616092181),(1664,25389988159855548839403526),(1665,15089828501747556081668),(1666,68726724976693),(1669,990879888885047436),(1676,15503991003),(1677,972861642084851847),(1688,17593863946245),(1691,1010196854899879905402200621122),(1700,16980435108),(1702,15101239449),(1703,51133398310982),(1714,563009333156831302),(1717,7895895594564756512854),(1720,47831507533849),(1721,136904365940932),(1722,16711950551),(1724,139103657705574),(1734,468396903785177096),(1743,468430990793498671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577582 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5a407dc0850fdd 0x13ac24580df1826 0x24ec16483828247 0x1464381812b86a2) (w 0x22c07e41398a36 0x1d9409c852e8117 0x309402c85ef0116 0x2054025882b0fee)) (q (w 0x11241e34059801a 0x16602c88090273 0x1c0a0acc35118c1 0x146428d81938bde) (w 0x20cc02c81590fee 0x20ac00688150052 0x2646858074837f 0x2f043c980f50236))) (q (q (w 0x64c08481bb0842 0x6fc4d6817f0eca 0x20ac3fb8c2502b2 0x20cc02c82230096) (w 0x26600688150052 0x1d940b480fb02c5 0x13ac24589cb01be 0x88c04c88090982)) (q (w 0x20cc1a881bb00b2 0x34290804b0052 0x202409c802e8053 0x2054025808b184a) (w 0xa40db8765001a 0x67c55780f480b3 0x25c03a894b02d6 0x24406b40758212)))) (q (q (q (w 0x1d940d7804b010a 0x1d2042c9c3036e 0x6bc02580850fde 0x88c01481b70eca) (w 0x48c017407580b2 0x88c03a88090982 0x6bc0db876500b2 0x3440a804b0052)) (q (w 0x301429e40298a42 0x12ec032803d122a 0x42461185070392 0x220c3b78082807b) (w 0x207c25d803d0fde 0x156a01ec04b0052 0x7c42dc822105c6 0x61a02cc44900b6))) (q (q (w 0x21a02dc13702e2 0x7440dd894b00b2 0x12c346879d171e 0xf601e8029103e) (w 0x54c110844903ed 0x74401e87ef0262 0x207c025868d171e 0x8e4043403d8052)) (q (w 0x5440b5894b0a66 0x2e3c0dd803d0106 0xa440f804b0d1a 0x36c11d882c807b) (w 0x207c025868d007a 0x1044010403d8052 0x12e2c28c9a8043 0x346403c82cb104e))))) (q (q (q (q (w 0x1960e581370eca 0xda401e81910201 0xf4032882d01aa 0x1dda014c029103e) (w 0x1a0c40b403d8fb2 0x34014895f00cb 0x17542278a1080eb 0x20403883c5002a)) (q (w 0x4ac3ad80fd037a 0x39c0708c250d46 0x6d413e807501be 0x18943448b8d101a) (w 0x74c40887e306b2 0xa400687ff00ca 0x19203ac0290286 0xa40068075128e))) (q (q (w 0x2065e8819680eb 0x2f045ae85ef07d9 0x19340404085824a 0x175423881b28103) (w 0x3f43b34091960e 0x30940a5806700ee 0x20405681b5024a 0x202a04cc0750052)) (q (w 0x189404c40d7910e 0xd6409e800d01ae 0x207404240998052 0x140da827d190e) (w 0x9841e4408580ea 0x1d7206bc3b1024a 0x52c033807701fa 0x17f203bc125184a)))) (q (q (q (w 0x1c400a85d5089e 0x6bc10c8c2505b6 0x257c06f808500ee 0xa403a8359027a) (w 0x146c38f816e80e3 0x542008389127e 0xda41b680bf039e 0x33c5ae80e701c2)) (q (w 0x6d45b886251276 0x1c440188051002 0x1d409280050132 0xfaa038c02903a6) (w 0x5ba03bc02906b2 0x35c13883c906d2 0x51c07380e10d46 0xec4402812504fa))) (q (q (w 0x17f42ea8014810b 0x1e7422b82db0f0a 0x189404281b10eb2 0x141ac80771006) (w 0x1d4038802903a6 0x1c4409807480e3 0x35ca038c0290d12 0xa203ac015160e)) (q (w 0x1c403bc2770f1a 0x340c1454071827a 0x2661508566810b 0x16e421e88e30ab5) (w 0x2fe1d8823903e2 0x16e42ad8c250121 0x2e3c0aa82d703e2 0xa434483590c4a)))))) (q (q (q (q (q (w 0x2440ee87748123 0x1d2048c02900e2 0x125c5da40758c2e 0xfdc40140cf8632) (w 0xa403881d30ef6 0xa41fb807681af 0x320c4dc40db8122 0xd445bf40df8052)) (q (w 0xec42c280df0426 0x2443fe8129024e 0xf406d80d705be 0xf1a048c00d00e2) (w 0xf401780290b2a 0x35e048800d00e2 0x16401080390ab5 0x55416b81f10b72))) (q (q (w 0x11d4312879d171e 0x35c10283590d2a 0x1c4048802903a6 0x2f6c03b4091801a) (w 0x35c10280910052 0xf72006c071001a 0x20a2014c3b500d6 0x50404240719af2)) (q (w 0x32042c0e700ef 0x1cc408b40918032 0x3943a48c870492 0x643bb40d7908a) (w 0x29440b40db801a 0x37e00c880e814b 0x205c342862b0101 0x20600680df0122)))) (q (q (q (w 0x20604080230019 0x39600680190149 0x205a07dc0191021 0x116c11541018032) (w 0x20424780710247 0x20400280ae8103 0x2062057c823001a 0x2822057c0af01ba)) (q (w 0x8c452682030756 0x35243b181e1072e 0x20403d85870b6a 0x1f12057c0af001a) (w 0x80c14389810756 0x8c41008513149a 0x78402087ff072e 0x35240a685890ec6))) (q (q (w 0x1ec2c3854b0b6a 0x37c08080af001a 0x1da020c081001a 0x2a546348a5517de) (w 0x2040028587036a 0x1042478071005e 0x335c63d4081801a 0x204410868d0b9e)) (q (w 0x10424782fb00e2 0x279c40e85a88083 0x33946788273126e 0x2032040c1b506a2) (w 0x3404080af8032 0x20600680df03a2 0x104040881d008d 0x20640da83928103))))) (q (q (q (q (w 0x48c40e83510fd6 0xb3a06ec0810082 0x3740e8800d00e6 0x35a06ec081091e) (w 0x20406e8005103a 0xb7c67a40418082 0x92427280c88103 0x16cc272865c8193)) (q (w 0x15a42f7872d0182 0xa9409f8a2b1942 0x1604589825b041e 0xb7c07080e7001a) (w 0x10fc0148c6c81af 0x3414124840d0192 0x342c080d7069a 0xfb2014c2df01c2))) (q (q (w 0x321c2b186ff084e 0x191427680bd0182 0xa42d58c210c02 0xb7c075800d0b02) (w 0xb7c58780b88053 0x12407280168173 0x3407d895f0082 0x2f600c87e28093)) (q (w 0x2424678809b1269 0x6d413e86a30e16 0xb7c0728b0f002e 0x26e00680bd01f6) (w 0xa2060c0e101ce 0xa600680bd01f6 0x321c38b801b09e1 0x16ac61082110c8a)))) (q (q (q (w 0x4fc0a280811282 0x2c3c05080a306d6 0x3ac006858105be 0x124060802901ce) (w 0x3402080fb017a 0xa64e1828e8037 0x342c089930735 0x10b404c82588093)) (q (w 0x28344ba860708c6 0x27841d8858110a2 0x39c03b8081801a 0x160401983b10092) (w 0x10400d8005001a 0x78c13a8cd48037 0xb7c33480b88093 0x52402480fb0162))) (q (q (w 0x3400280410b02 0x26a024c01b00f6 0x39c00680fb008e 0x6c020804901c2) (w 0x1a34658880a808f 0x231424580170052 0x6bc2938b371a9e 0x7c21e8033152a)) (q (w 0xcbc3d3896b0806 0x141d885a30b02 0xcc0408085001a 0x6c00280470762) (w 0x5e00680410b02 0x1df4003401b81b6 0x8c23a8ca50f06 0x2ca003c00d002e))))))) (q (q (q (q (q (q (w 0x1c138801f8332 0x1e00b877b0c56 0x29ac536842d1069 0x16ac0f386010c06) (w 0x2b9c48481271842 0x342c082df04da 0x28dc5bf402986aa 0x339401588f50312)) (q (w 0x1416f826d12be 0xd4400685810066 0x13b465c83d68083 0x1df402040478886) (w 0x6c00b803305aa 0x10600680070b02 0xb7c01485910b55 0xcc16a80410762))) (q (q (w 0x3400385810036 0x14a003c0170efa 0x26dc1f7819f011e 0x152c2c480f70152) (w 0x1d2c0de85e900c6 0x1dd424789cb184a 0x161c01982d506a2 0x18ac00d800d000e)) (q (w 0xa600b877b0b9e 0x1a342f481910bb5 0x123c01487790083 0x6c00b80070ef6) (w 0x31dc6b2855e8053 0xec4006803307f2 0x1b2024c6ed0dfe 0x45c20b872f0f4e)))) (q (q (q (w 0x92468284051a9e 0xec400685870066 0xb046cf837a80a7 0x19842e68b6480db) (w 0x1bb41f084050e7a 0x342c380530092 0xd44036804d0762 0xcc16a80290762)) (q (w 0x1df400385870036 0x1e0068017000a 0x5e484871112b9 0x2c1c55b80c30049) (w 0x254408401b88ce 0xce2768d368053 0x2e6a024c0a50845 0x1a34013844b039a))) (q (q (w 0x1c09e80f8804f 0x18ac1ed801e80a7 0x1c09e8050803f 0xb7c17c82f70056) (w 0x1b6612808a80a3 0x11d44e18c8900a5 0xe0c139801680a7 0xfb43678cc31212)) (q (w 0x14293844318ea 0x146428d82df161e 0x215c204857a802f 0x1400b807d07ae) (w 0x5e1d88007027a 0x1f43d384430015 0x20d467489ad08c6 0x305c0388b0f002e))))) (q (q (q (q (w 0x4f40028c8900a6 0xb7c23a801f000e 0x1a005c00d1386 0x1c00584231a9a) (w 0x257c1f38ce48017 0x5e003813d0086 0x10e0db806d0eb5 0x11d40038017016e)) (q (w 0x2aca00bc00b1022 0xe2a029c3470fa2 0x11d4003813d0b52 0xbe4484802b1022) (w 0x5c40b805305be 0x10c1c140178016 0x5c1a7890904e6 0x4b200bc00b000e))) (q (q (w 0x20c33288830722 0x309429e816b01a6 0x196425d8c230a0e 0xae00381c306a2) (w 0xaa021c049000d 0x5c40680430212 0x7c001800b000e 0xe0068019001a)) (q (w 0x291400483fd0e9d 0x2c3c1d88b6106d6 0x4f40388313191a 0x205c5278029000e) (w 0x2600182df0122 0x64421b89b11281 0xc2f48c2f0626 0x2400381bb0122)))) (q (q (q (w 0x1d02004c9c308ea 0x3c40658d6b1226 0x24243ad81e1029e 0x4241a8895f1396) (w 0x11d40488007027a 0x2e001804d103a 0x89c66e84070ed1 0x146c4a08033019e)) (q (w 0xdac02882f50dda 0xd444af8b7506da 0x1c09e80050cea 0xc16f8a4f009a) (w 0xc40e82230016 0x3431884750012 0x240d384228013 0x24431880070446))) (q (q (w 0x34011800d0006 0x2603f8024800f 0x27b42a283d50029 0x161c003400b8d1a) (w 0x232001c003001a 0x7ca003c0031386 0x125c12c400d8006 0x32cc1b68ce113c2)) (q (w 0x4945e085810762 0x2d423586f6802f 0x30bc31584490742 0x8aa014c00300c6) (w 0x5c038802b8b12 0x123c00387830ff6 0x5e440b40438202 0x12600180431042)))))) (q (q (q (q (q (w 0x9c0388c171851 0x10c41084490d1a 0x1c3c18049091e 0x2084020835a809b) (w 0x1e0c024848f0086 0x10e4e1804d000e 0x45417480f30615 0x12629084c70006)) (q (w 0x2740c086150035 0x16744878513022a 0xc34012401b8006 0xc1908328809b) (w 0x119c0da847880a3 0x14405680070f06 0x10c41984af0c52 0xc0fa801a80a7))) (q (q (w 0xc02982e900a6 0x14c00380928037 0xc2a00dc0030036 0x14c233801b095e) (w 0x1c024401b8006 0x10c0fa88330036 0x129c40f40498006 0xc02188330092)) (q (w 0x1c04988328093 0x10e00180430092 0x12600183210f19 0xd6c03240538086) (w 0x74c00387830036 0x10a003c0530086 0x1e00180070216 0x6e001832107e1)))) (q (q (q (w 0x20c2021c0030111 0x3d430940538006 0x634612871d160e 0x7d435486af0f72) (w 0x1b6001810f03ae 0xee0ad803b00bd 0x13c46380531ad6 0x643ad8c25030a)) (q (w 0x17e00181bb021e 0x2bcc1a983fb04f1 0xbfc4e58a0b0596 0x1c2c380fb00be) (w 0x724005405f8006 0x81c00a844b0976 0x2bc25d8bd90006 0x2e001810f00be))) (q (q (w 0x14c012807f0075 0x43c0c2804f025a 0xee0018c250376 0x1cf43748445008d) (w 0x29d41b685cd0e66 0xc44507851b0a32 0x14105833b0762 0xec3af40478b0e)) (q (w 0x1160028823008a 0x1e4505839702c9 0x1114019405f8b0e 0x17e42d7865f0cba) (w 0x944321819b052a 0x173c210842f142e 0x305403181910c56 0x36400285e9185e))))) (q (q (q (q (w 0x1d82019c0030b12 0x11402f80330076 0x1c005848f008e 0x3a022c06d0b0e) (w 0x1b400580451a9a 0x1e4165804a8017 0x11401d8764808b 0xc0ff899e8077)) (q (w 0x1fbc02987f8808b 0x152c0318589008a 0xc087803b104e 0x15ea005c06d0016) (w 0xf6442b89ad0bde 0x113c56681208077 0x3f40de80a901fe 0x32a41d8803b0e96))) (q (q (w 0x11d400f819d0ef6 0x1ddc3bc877d000e 0x45438a8c250032 0x47c5f6800303ea) (w 0x131c0028115184a 0xc00587810032 0x44c0bb8086803f 0x2df417e8bed049a)) (q (w 0x32a405f81990366 0x1a340ec80270ef6 0x643bb81f50892 0x2c3c0801f0006) (w 0x11c019877a803f 0x1de400c87770efa 0x2c0038781003e 0x1a34175877a8067)))) (q (q (q (w 0x201dc7770082 0x6ac0be813b00c2 0x6b41b880a7054e 0x71408a850701fe) (w 0x161c01d40018006 0x1e0400c801f0066 0x40c08c400b8016 0x340400e401f81c6)) (q (w 0x760018a9710b6 0x3f41d180ff0241 0x2af400e875b037a 0x640da827d184a) (w 0x2bc005800508ea 0xc0fa844903b2 0x160401480de8033 0x2bc438240198032))) (q (q (w 0x1c9452180ef08ca 0x12040a58d3100d6 0x5c0da8b710bde 0xc0928497000a) (w 0x2c00c8475000e 0x91c1cd8818800f 0x6400580070052 0x5e30f8678800f)) (q (w 0x1e4a003c073000d 0x4c61287f9005a 0x45438a819d061a 0x11240ec862d08ce) (w 0x2054001800703ea 0x27c0a54013800e 0x123c26381150d6a 0x207c09281b5027a)))))))) (q (q (q (q (q (q (w 0x1c00580130006 0x76001801e8033 0x17b40bd8679010d 0x1ec412687930c22) (w 0x1a3406a8195171e 0x290200fc00306d2 0x7c0058013024a 0x6422481f503b2)) (q (w 0x209a009c003000e 0x1c2248013004e 0x82c06f40078032 0x1ec54a814b0556) (w 0x4e00180050b0e 0x2a540a58ba90555 0x14009858700f6 0x1cc05740058006))) (q (q (w 0x2c0038005036a 0x19440398818800b 0x146b881b50056 0x1d92002c0070016) (w 0x161403780139b1a 0x2c003807b0416 0x1ad200cc003000a 0x173c0c886530b86)) (q (w 0x64413811d185e 0xc08a8005000e 0x268a00cc005102a 0x285c00e86370336) (w 0x64419680f70dee 0x1143158063185e 0x152c06c85890ba2 0x540038651104e)))) (q (q (q (w 0x1484263811f0d6a 0x2c09e8019091e 0x760018115000a 0x4f4196800116c5) (w 0x19444138125091e 0x209c2a5801d103e 0x1c00580190ca2 0x4540684001800a)) (q (w 0x42ca80170006 0x1d457d40058006 0x3094002818b0366 0x189400180010d12) (w 0x8c3c040018002 0x31c5578484800b 0x4cc18681d5012e 0x3a438a81c7033e))) (q (q (w 0x1e00180010046 0x2f5c00a844f0155 0x5d40cf808702ba 0xefc0b981c70346) (w 0x4d4012800308de 0x7fc0d48291025e 0x215c3b2800703f6 0x76c404835d09d6)) (q (w 0xc00080230c5a 0x5600080228017 0x71c0ff815f0099 0x215c3b280e9000e) (w 0xc000880909d6 0xc005801506ba 0x1d940e3815e800f 0x43401284e110ae))))) (q (q (q (q (w 0xba4403857703fe 0xc2da80e90ad6 0x1e0058015000e 0x400380231029) (w 0x342003c001000a 0x2e00186790c3e 0x3440c5819905e5 0x943f780e302da)) (q (w 0x6140ea8d1b009e 0x5e00181bb01d2 0x4404851f005d 0x6400b87648033) (w 0x43c085210982 0x1e00a8007091e 0x5e0c086991939 0x20cc2da82e90199))) (q (q (w 0x440484e109d6 0x66001844903ea 0x7600181bd02b5 0x740de80ff0189) (w 0xaec21e88570eca 0xc00c80011012 0x94c30f80168033 0x20cc2da82e917ee)) (q (w 0x40fa84490032 0x63c31a40178006 0x16d417486730ce2 0x202427084eb1066) (w 0x6600181b50002 0x6f402a809714dd 0x55c0d084d6803f 0x940d28acd06be)))) (q (q (q (w 0x6f407f801f006a 0x215c3b28185003a 0x440482bb087a 0x5c09e832d0032) (w 0x1e0018007002a 0xbc41981db1029 0x540008809000e 0x401840078006)) (q (w 0xc003835d0006 0x1c00187e0802f 0x7ec2dc82ee8033 0x1d2c03481850306) (w 0x1964000805d10ae 0x2f0c34484c30006 0x148400080190c4a 0x202a00bc017000e))) (q (q (w 0x6600180010062 0x76001821f0429 0x9408880390e69 0x740ce805704ae) (w 0x7600181f5061a 0x60c66282bf0525 0x106c30b867b06d2 0x7ec2dc82af0cf2)) (q (w 0x42ca868900d2 0x6401780650c52 0x6600380170006 0x153c028801d0985) (w 0x4f429081f50642 0x7e00180010b2a 0x17fc2558011137d 0xc7415f811b0042)))))) (q (q (q (q (q (w 0x187433d8369198a 0x7ec2dc86790c2e 0x1ffc312868900d2 0x86c00f86510416) (w 0x42ca863103a6 0x187c01b40118006 0x7ec1578679072e 0x2f0c34484c300d2)) (q (w 0x165409e85210022 0x5c00c80030002 0xc1864007800e 0x1dd446a8b2a8023) (w 0x202200bc0030002 0x44008017002a 0xc0ab4017800e 0x7e00181fa8033))) (q (q (w 0x60a012c003060d 0xc0c540298006 0xb6001854e8057 0x362017c0030cf1) (w 0xc08340318006 0xd600180e88067 0xd8a01bc0030e29 0xc157403b8006)) (q (w 0x11e0018320808b 0x702025c00303e9 0xc068404d8006 0xe00180ba809f) (w 0x1c3bc8bf30009 0x14602180010892 0x1a54023802d0035 0x1ddc13287810037)))) (q (q (q (w 0x1124021877900a2 0x5c00380010096 0x2bc0b3881e805b 0x10e0038205001e) (w 0xd40b081050011 0x2403380128013 0xd4099801102c2 0x82c01d84b50392)) (q (w 0x2600080230b0a 0x20e2008c0331179 0x460e480110d1a 0x20b402785d50951) (w 0x46c5c7805b0056 0x12fc2c2868d13ca 0x8c01e80350022 0xb402180090002))) (q (q (w 0x46ba80048013 0x1600380090ef2 0x55401785471489 0x1a542ca8625171e) (w 0x9943c085850762 0x243bc80050eee 0x1600b8007005a 0x3c0e980af103d)) (q (w 0x1400388190ef2 0x3e2c480268013 0x240028bdb104e 0x3c3bd4011802a) (w 0x1600480050022 0x262ca80470039 0x3e03482c7005d 0x1a400785a5005d))))) (q (q (q (w 0x2410586890b0a 0x74c40c85950c52 0x260038015103e 0x74c40c86510091) (w 0x207c004880d000e 0x1e0028007002a 0x84208803900b1 0x1a40268b8f05ae)) (q (w 0x1a34224804b0002 0x3b2004c0070aba 0xa3404385b7001a 0xc442f862f0372) (w 0x3602588270a96 0x6e401f8037010d 0x37c2a580310c5e 0x12c2248009001a))) (q (q (w 0x1c6ba848f0002 0xea401285588013 0x1e7400f85b90032 0x1a3400080690052) (w 0x35d4004832d0c5a 0x260028007027a 0x112402580010035 0x3e5c7802a801b)) (q (w 0x49422e800310b9 0x40068809102a 0x194402088268007 0x3274005400d902a) (w 0x43ce800f008a 0xc00686950b2a 0x1c0028009002a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h96 h100 h111 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2577582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,Z1905,(R u57 Z2923 57)⟩,⟨Z173,(R u85 Z1104 85),Z2144,(R u127 (R Z3263 u111 111) 127)⟩,⟨(R u78 Z492 78),Z1325,(R u78 Z2365 78),Z3661⟩,⟨(R u78 Z702 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u36 Z2655 36),Z3937⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4139,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z988 u91 91),Z1958,(R u121 Z2944 121)⟩,⟨(R Z296 u69 69),(R u21 Z1142 21),(R Z2217 u111 111),Z3323⟩,⟨(R u27 Z520 27),Z1435,Z2435,Z3756⟩,⟨(R u79 Z764 79),(R u114 Z1755 114),(R u37 (R u21 Z2716 21) 37),Z4003⟩⟩,⟨⟨(R u65 Z71 65),Z1024,Z2020,(R Z3104 u122 122)⟩,⟨Z401,(R u32 Z1187 32),(R Z2270 u100 100),Z3449⟩,⟨Z567,(R u85 Z1487 85),(R Z2485 u111 111),Z3866⟩,⟨(R u79 Z808 79),(R Z1813 u100 100),(R u114 Z2796 114),Z4027⟩⟩,⟨⟨(R u65 Z129 65),(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z462,(R u57 Z1242 57),Z2329,Z3506⟩,⟨Z613,Z1544,Z2610,Z3912⟩,⟨Z883,(R u37 Z1873 37),(R u120 Z2887 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4121,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z944 27),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨Z181,(R u85 Z1108 85),(R Z2167 u122 122),(R u127 (R u120 Z3295 120) 127)⟩,⟨(R u78 Z498 78),(R Z1338 u122 122),Z2369,Z3668⟩,⟨(R u78 Z707 78),(R u37 (R u1 Z1672 1) 37),(R u120 (R u114 Z2674 114) 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R u37 Z1969 37),(R u121 Z3028 121)⟩,⟨(R u79 Z335 79),(R u85 Z1156 85),(R Z2221 u111 111),Z3328⟩,⟨(R u27 Z532 27),(R (R Z1442 u91 91) u96 96),Z2450,Z3774⟩,⟨(R (R u79 Z774 79) u111 111),(R Z1760 u100 100),(R u101 (R u85 Z2742 85) 101),Z4007⟩⟩,⟨⟨(R u1 Z91 1),Z1033,(R Z2035 u56 56),(R u57 Z3124 57)⟩,⟨Z405,(R u32 Z1196 32),(R Z2275 u100 100),Z3473⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1501 32),(R Z2511 u50 50),Z3872⟩,⟨(R u78 Z816 78),(R u36 Z1821 36),Z2806,Z4032⟩⟩,⟨⟨Z149,(R u85 Z1065 85),(R u121 Z2096 121),Z3199⟩,⟨Z474,(R u121 Z1268 121),Z2340,Z3522⟩,⟨Z617,Z1553,(R (R Z2619 u59 59) u179 179),Z3920⟩,⟨(R Z906 u50 50),(R u37 Z1882 37),(R u120 Z2893 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨(R u78 Z284 78),(R u85 Z1112 85),Z2183,Z3302⟩,⟨(R u78 Z502 78),(R u27 Z1353 27),(R u78 Z2373 78),Z3742⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),Z3991⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4159,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1987 101),Z3052⟩,⟨(R u79 Z346 79),(R u85 Z1166 85),Z2253,Z3415⟩,⟨(R u79 Z543 79),(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u32 Z794 32),(R u36 Z1773 36),Z2773,Z4013⟩⟩,⟨⟨(R u1 Z104 1),Z1038,(R u120 Z2051 120),(R u121 Z3138 121)⟩,⟨(R u1 Z420 1),(R u120 Z1215 120),(R u37 Z2287 37),Z3493⟩,⟨Z600,(R u32 Z1513 32),(R u114 Z2586 114),Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1830 36),(R u120 Z2838 120),Z4040⟩⟩,⟨⟨Z155,Z1076,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨(R Z481 u14 14),Z1288,(R Z2351 u14 14),Z3546⟩,⟨(R u79 (R u78 Z648 78) 79),(R u127 (R u79 Z1599 79) 127),Z2639,Z3926⟩,⟨(R u114 Z922 114),(R u101 Z1890 101),(R u120 Z2903 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R u78 Z288 78),(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨Z509,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2383,Z3752⟩,⟨(R u78 Z723 78),(R u36 Z1723 36),(R u114 Z2688 114),Z3997⟩⟩,⟨⟨(R u65 Z65 65),Z1017,(R u101 Z2000 101),(R Z3099 u122 122)⟩,⟨Z383,(R u85 Z1170 85),Z2261,Z3424⟩,⟨(R u79 Z556 79),(R u21 Z1462 21),Z2475,Z3823⟩,⟨(R (R Z799 u14 14) u15 15),Z1785,(R u120 (R u114 Z2792 114) 120),Z4021⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1044 21),(R Z2059 u100 100),Z3158⟩,⟨(R u65 Z446 65),(R u120 Z1224 120),(R u101 Z2311 101),Z3500⟩,⟨Z609,(R u78 Z1532 78),(R (R u114 Z2592 114) u122 122),Z3907⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2842 120),Z4045⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 Z3259 127)⟩,⟨(R u78 Z486 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2358,Z3632⟩,⟨(R u79 Z656 79),(R u32 Z1620 32),Z2644,Z3931⟩,⟨Z926,(R u101 Z1895 101),(R u120 Z2908 120),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4117,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨Z175,(R u85 Z1105 85),Z2154,(R u127 Z3291 127)⟩,⟨Z495,Z1328,Z2366,Z3663⟩,⟨(R u78 Z703 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2656,Z3938⟩⟩,⟨⟨⟨Z35,Z4148,Z35,Z35⟩,Z989,(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z331 79),(R u21 Z1143 21),(R Z2218 u111 111),Z3325⟩,⟨Z521,Z1436,Z2437,Z3757⟩,⟨(R u79 Z771 79),Z1756,(R u37 (R u21 Z2719 21) 37),Z4004⟩⟩,⟨⟨Z87,Z1025,(R u36 Z2022 36),Z3105⟩,⟨Z402,(R u32 Z1190 32),(R Z2271 u100 100),Z3469⟩,⟨Z570,(R u85 Z1490 85),(R Z2486 u111 111),Z3868⟩,⟨(R u79 Z810 79),(R Z1814 u100 100),(R u114 Z2797 114),Z4028⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1060 85),(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z463,(R u57 Z1245 57),Z2330,Z3517⟩,⟨Z614,(R u78 Z1545 78),(R (R Z2615 u59 59) u179 179),Z3913⟩,⟨Z894,(R u37 Z1875 37),(R u120 Z2888 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z945 27),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨Z184,(R u85 Z1109 85),(R Z2168 u122 122),(R u127 Z3296 127)⟩,⟨Z499,(R Z1339 u122 122),(R u78 Z2370 78),Z3670⟩,⟨(R u78 Z713 78),(R u37 (R u1 Z1677 1) 37),(R u114 Z2675 114),Z3984⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u37 Z1970 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z336,(R u85 Z1157 85),(R Z2222 u111 111),Z3352⟩,⟨(R Z534 u15 15),(R (R Z1443 u91 91) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨(R (R u79 Z775 79) u111 111),Z1765,(R u101 (R u85 Z2745 85) 101),Z4008⟩⟩,⟨⟨(R u1 Z92 1),Z1035,(R u120 Z2045 120),(R Z3129 u63 63)⟩,⟨Z406,(R u32 Z1199 32),Z2276,Z3488⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1504 32),(R u121 (R u114 Z2516 114) 121),Z3895⟩,⟨(R u78 Z818 78),(R u36 Z1822 36),(R (R Z2827 u56 56) u63 63),Z4036⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1068 85),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨Z475,(R u121 Z1271 121),Z2341,Z3524⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 (R u27 Z1554 27) 32),(R (R Z2620 u59 59) u179 179),Z3921⟩,⟨(R Z908 u50 50),(R u37 Z1885 37),(R u120 Z2896 120),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u101 Z1933 101),(R u121 Z2937 121)⟩,⟨Z285,Z1128,Z2188,(R u120 Z3304 120)⟩,⟨(R u78 Z503 78),(R u27 Z1355 27),(R u78 Z2374 78),Z3745⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1703 65) 101),Z2682,Z3992⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4165,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1988 101),Z3096⟩,⟨(R Z349 u69 69),(R u85 Z1167 85),Z2255,Z3417⟩,⟨(R u79 Z545 79),(R u21 Z1452 21),Z2472,Z3820⟩,⟨Z795,(R u36 Z1774 36),(R (R Z2776 u50 50) u56 56),Z4014⟩⟩,⟨⟨(R u65 Z115 65),Z1039,Z2052,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z429 u137 137),(R u120 Z1218 120),(R u37 Z2290 37),Z3495⟩,⟨Z601,(R u32 Z1515 32),(R (R u114 Z2588 114) u122 122),Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),(R u120 Z2839 120),Z4041⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1077 21),Z2112,(R Z3210 u122 122)⟩,⟨(R Z482 u14 14),Z1293,(R Z2353 u14 14),Z3551⟩,⟨(R u78 Z650 78),(R u32 Z1608 32),Z2641,Z3927⟩,⟨Z923,(R u101 Z1891 101),(R u120 Z2905 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨(R u78 Z290 78),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z512,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2387,Z3753⟩,⟨(R u79 Z751 79),(R u36 Z1725 36),(R u120 Z2691 120),Z3998⟩⟩,⟨⟨(R u65 Z67 65),Z1018,(R Z2009 u111 111),(R Z3100 u122 122)⟩,⟨Z386,(R u85 Z1171 85),Z2262,Z3427⟩,⟨(R Z562 u91 91),(R u85 Z1475 85),(R Z2482 u111 111),Z3824⟩,⟨(R u79 (R u78 Z804 78) 79),Z1808,(R u120 Z2793 120),Z4023⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1045 21),Z2064,Z3168⟩,⟨(R u65 Z449 65),(R u120 Z1227 120),(R u101 Z2320 101),Z3501⟩,⟨Z610,Z1533,(R (R u114 Z2593 114) u122 122),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u127 Z2849 127),Z4047⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 (R Z3260 u111 111) 127)⟩,⟨Z488,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3635⟩,⟨(R u79 Z660 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2645,Z3933⟩,⟨(R u114 Z927 114),(R u101 Z1896 101),(R u120 Z2909 120),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4118,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z941 27),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨Z178,(R u85 Z1106 85),(R Z2164 u122 122),(R u127 (R u120 Z3292 120) 127)⟩,⟨(R u78 Z496 78),(R Z1336 u122 122),Z2367,Z3665⟩,⟨(R u78 Z705 78),Z1659,(R u36 Z2657 36),Z3981⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u37 Z1960 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨Z333,(R u21 Z1144 21),(R Z2219 u111 111),Z3326⟩,⟨(R u27 Z522 27),Z1440,Z2439,Z3769⟩,⟨(R (R u79 Z772 79) u111 111),(R u114 Z1757 114),(R u37 (R u21 Z2720 21) 37),Z4005⟩⟩,⟨⟨Z88,Z1026,Z2026,(R u57 Z3111 57)⟩,⟨Z403,(R u32 Z1193 32),(R Z2273 u100 100),Z3470⟩,⟨Z576,Z1496,Z2487,Z3870⟩,⟨(R u79 Z812 79),(R Z1815 u100 100),(R u114 Z2798 114),Z4029⟩⟩,⟨⟨Z139,(R u85 Z1061 85),(R u57 Z2080 57),Z3188⟩,⟨Z469,(R u57 (R u27 Z1248 27) 57),Z2332,Z3519⟩,⟨Z615,(R u78 Z1546 78),(R (R Z2616 u59 59) u179 179),Z3915⟩,⟨Z897,(R u37 Z1878 37),(R u120 Z2890 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4124,(R u1 Z16 1),(R u1 Z16 1)⟩,Z946,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z190 u100 100),(R u85 Z1110 85),(R Z2169 u122 122),(R u127 (R u120 Z3298 120) 127)⟩,⟨Z500,(R Z1340 u122 122),(R u78 Z2371 78),Z3689⟩,⟨(R u78 Z716 78),(R u37 (R u1 Z1678 1) 37),(R u114 Z2677 114),Z3989⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4157,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,(R u37 Z1972 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u79 Z343 79),(R u85 Z1158 85),Z2250,Z3412⟩,⟨(R u79 Z539 79),(R (R Z1445 u91 91) u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩,⟨(R (R u79 Z776 79) u111 111),(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z4011⟩⟩,⟨⟨(R u1 Z102 1),Z1036,Z2046,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u1 Z408 1),(R Z1205 u56 56),(R u37 Z2278 37),Z3489⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1507,(R u114 Z2579 114),Z3898⟩,⟨Z821,(R u36 Z1825 36),(R (R Z2830 u56 56) u63 63),Z4037⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1073 85),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨Z479,(R u121 Z1280 121),Z2343,Z3525⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 (R u27 Z1558 27) 32),Z2630,Z3922⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨Z286,Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3307 120)⟩,⟨(R u78 Z504 78),(R u27 Z1358 27),(R u78 Z2375 78),Z3746⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1704 65) 101),(R u120 (R u114 Z2684 114) 120),Z3995⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1015 u28 28) u148 148),(R u101 Z1996 101),Z3097⟩,⟨Z353,(R u85 Z1168 85),Z2256,Z3418⟩,⟨Z547,(R u21 Z1456 21),Z2473,Z3821⟩,⟨(R u32 Z796 32),(R u36 Z1775 36),(R u120 (R u114 Z2790 114) 120),Z4017⟩⟩,⟨⟨(R u65 Z116 65),Z1040,(R u120 Z2053 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u65 Z434 65),Z1220,(R u101 Z2307 101),Z3496⟩,⟨Z606,Z1518,(R (R u114 Z2589 114) u122 122),Z3904⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1834 36),(R u127 (R u120 Z2840 120) 127),Z4043⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1078 21),Z2117,(R u127 Z3239 127)⟩,⟨Z483,Z1305,(R Z2354 u14 14),Z3602⟩,⟨(R u78 Z651 78),(R u32 Z1609 32),Z2642,Z3929⟩,⟨(R u114 Z924 114),(R u101 Z1892 101),(R u120 Z2906 120),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z983 u91 91),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨(R u78 Z291 78),(R u21 Z1140 21),Z2204,Z3321⟩,⟨(R u27 Z515 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2406 u15 15) u63 63),Z3754⟩,⟨(R u79 Z756 79),(R u36 Z1727 36),Z2700,Z3999⟩⟩,⟨⟨(R u65 Z68 65),Z1020,Z2011,(R Z3101 u122 122)⟩,⟨Z397,Z1180,Z2265,Z3428⟩,⟨Z565,(R u85 Z1481 85),(R Z2483 u111 111),Z3825⟩,⟨(R u79 (R u78 Z805 78) 79),Z1809,(R u120 Z2794 120),Z4024⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1046 21),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z455,Z1235,(R u101 Z2322 101),Z3503⟩,⟨Z611,(R u78 Z1536 78),Z2594,Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u127 Z2850 127),Z4048⟩⟩,⟨⟨Z162,(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 (R Z3261 u111 111) 127)⟩,⟨Z489,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2361,Z3639⟩,⟨(R u78 Z698 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2646,Z3934⟩,⟨(R u114 Z928 114),(R u101 Z1898 101),(R u120 Z2910 120),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4119,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨Z179,(R u85 Z1107 85),(R Z2166 u122 122),(R u127 Z3293 127)⟩,⟨(R u78 Z497 78),(R Z1337 u122 122),(R u78 Z2368 78),Z3666⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1666 1) 37),(R u36 Z2667 36),Z3982⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4151,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u37 Z1961 37),(R u121 Z3027 121)⟩,⟨(R u79 Z334 79),(R Z1154 u151 151),Z2220,Z3327⟩,⟨(R u27 Z528 27),(R (R Z1441 u91 91) u96 96),Z2444,Z3773⟩,⟨(R (R u79 Z773 79) u111 111),(R u114 Z1758 114),(R u101 (R u85 Z2736 85) 101),Z4006⟩⟩,⟨⟨(R u1 Z90 1),Z1028,(R u36 Z2029 36),(R u57 Z3112 57)⟩,⟨Z404,Z1194,(R Z2274 u100 100),Z3471⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1500,Z2488,Z3871⟩,⟨(R u78 Z814 78),(R u36 Z1819 36),Z2799,Z4031⟩⟩,⟨⟨Z141,(R u85 Z1064 85),(R u121 Z2093 121),Z3198⟩,⟨Z473,(R u57 (R u27 Z1251 27) 57),Z2335,Z3521⟩,⟨Z616,(R Z1548 u96 96),(R (R Z2618 u59 59) u179 179),Z3916⟩,⟨Z900,(R u37 Z1879 37),(R u120 Z2891 120),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u37 Z1915 37),(R u121 Z2935 121)⟩,⟨(R Z191 u100 100),(R u85 Z1111 85),Z2170,(R u120 Z3301 120)⟩,⟨Z501,(R u27 Z1352 27),Z2372,Z3690⟩,⟨(R u78 Z717 78),(R u101 (R u65 Z1692 65) 101),(R u120 Z2678 120),Z3990⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4158,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨(R u79 Z344 79),(R u85 Z1159 85),Z2252,Z3413⟩,⟨Z542,Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨Z777,(R u36 Z1771 36),Z2753,Z4012⟩⟩,⟨⟨(R u1 Z103 1),Z1037,(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨(R u1 Z414 1),Z1214,(R u37 Z2284 37),Z3491⟩,⟨Z599,(R u32 Z1511 32),(R u114 Z2583 114),Z3899⟩,⟨Z830,(R u36 Z1828 36),(R u127 (R u120 Z2837 120) 127),Z4039⟩⟩,⟨⟨Z153,(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨(R Z480 u14 14),(R Z1282 u91 91),Z2346,Z3545⟩,⟨(R u79 (R u78 Z647 78) 79),(R u127 (R u79 Z1595 79) 127),Z2636,Z3923⟩,⟨Z921,(R u101 Z1889 101),(R u120 Z2902 120),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨(R u78 Z287 78),(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨Z505,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2376,Z3749⟩,⟨(R u78 Z721 78),Z1712,(R u120 (R u114 Z2686 114) 120),Z3996⟩⟩,⟨⟨(R u65 Z64 65),Z1016,(R u101 Z1997 101),Z3098⟩,⟨Z372,(R u85 Z1169 85),Z2259,Z3420⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2474,Z3822⟩,⟨(R u32 Z797 32),Z1782,(R u120 (R u114 Z2791 114) 120),Z4020⟩⟩,⟨⟨(R u65 Z117 65),Z1041,(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨(R u65 Z437 65),(R u120 Z1221 120),(R u101 Z2310 101),Z3498⟩,⟨Z607,(R Z1525 u14 14),(R (R u114 Z2591 114) u122 122),Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u127 (R u120 Z2841 120) 127),Z4044⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1080 21),Z2135,(R u127 (R Z3258 u111 111) 127)⟩,⟨(R Z484 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2356,Z3613⟩,⟨(R u78 Z654 78),(R u32 Z1614 32),Z2643,Z3930⟩,⟨(R u114 Z925 114),(R u101 Z1894 101),(R u120 Z2907 120),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u91 91),Z1957,(R u121 Z2943 121)⟩,⟨(R u78 Z293 78),(R u21 Z1141 21),Z2205,Z3322⟩,⟨Z516,Z1434,(R (R Z2408 u15 15) u63 63),Z3755⟩,⟨(R u79 Z762 79),(R Z1737 u50 50),(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩,⟨⟨(R u65 Z70 65),Z1023,(R u36 Z2016 36),(R Z3102 u122 122)⟩,⟨Z400,Z1182,Z2268,Z3430⟩,⟨Z566,(R u85 Z1482 85),(R Z2484 u111 111),Z3854⟩,⟨(R u79 (R u78 Z807 78) 79),Z1811,(R u120 Z2795 120),Z4025⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1057 21),(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z459,(R u57 (R u27 Z1239 27) 57),(R Z2325 u111 111),Z3505⟩,⟨Z612,(R u78 Z1543 78),Z2604,Z3911⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u127 Z2852 127),Z4081⟩⟩,⟨⟨Z172,(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 (R Z3262 u111 111) 127)⟩,⟨(R u78 Z491 78),Z1316,(R u78 Z2362 78),Z3641⟩,⟨(R u78 Z701 78),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2647,Z3935⟩,⟨(R u114 Z929 114),(R u101 (R Z1904 u69 69) 101),(R u120 Z2911 120),Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
