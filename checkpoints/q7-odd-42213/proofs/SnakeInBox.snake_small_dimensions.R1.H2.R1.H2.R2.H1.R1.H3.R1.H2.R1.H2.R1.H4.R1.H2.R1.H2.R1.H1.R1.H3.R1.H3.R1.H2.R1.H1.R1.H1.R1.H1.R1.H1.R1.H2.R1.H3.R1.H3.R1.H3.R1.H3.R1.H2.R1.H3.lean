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
private def s2596418 : Store4 := (node (node (node (node (node (lf 155653) (lf 1925307) (lf 14832804045) (lf 92369177608216)) (node (lf 756683911430455428) (lf 3557187603) (lf 68727060930637) (lf 1597526)) (node (lf 18143619768341) (lf 1564847) (lf 141303956185305) (lf 18143619768341)) (node (lf 29139809902597) (lf 15906611405) (lf 3293473) (lf 29139809902597))) (node (node (lf 2483200005) (lf 15906349229) (lf 129757943185572) (lf 548899)) (node (lf 7674638256168252850316) (lf 101716973625493) (lf 62129856897071) (lf 126458065109076)) (node (lf 7969822190145161576596) (lf 1728707) (lf 2056379) (lf 7969822190145161576596)) (node (lf 6912548903) (lf 6510223377) (lf 3227973) (lf 6912548903))) (node (node (lf 4764803079) (lf 12819226791) (lf 1908841) (lf 16107044899)) (node (lf 10182836929063844724740) (lf 136901614182553) (lf 141303419347121) (lf 16107044960)) (node (lf 990895282853200012) (lf 6912794631) (lf 1153060608667254972) (lf 990895282853200012)) (node (lf 468400752277356552) (lf 50583239802948) (lf 3342691) (lf 468400752277356552))) (node (node (lf 1677795335) (lf 7583703081) (lf 136904835915945) (lf 136350717116456)) (node (lf 12147925125) (lf 4094074925) (lf 2056439) (lf 138555109113976)) (node (lf 1297089471455625232) (lf 12175328519692063703106) (lf 3252619) (lf 1297089471455625232)) (node (lf 8560118009301034123428) (lf 16644776148) (lf 83572547584016) (lf 8560118009301034123428)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 6510313552) (lf 10201251864)) (node (lf 13758505101) (lf 12148170899) (lf 13429788191944845393964) (lf 15436636262)) (node (lf 17593863946260) (lf 4094042145) (lf 1153058410315186392) (lf 17593863946260)) (node (lf 95119098552453) (lf 5436465223) (lf 3326245) (lf 95119098552453))) (node (node (lf 10000343173) (lf 3288719399) (lf 1892455) (lf 14227767331)) (node (lf 1543675923) (lf 846776247694688404) (lf 16175194343) (lf 136353669906516)) (node (lf 1532059) (lf 5704818693) (lf 68726792364093) (lf 1532059)) (node (lf 96218610196615) (lf 132505178579089) (lf 3244363) (lf 96218610196615))) (node (node (lf 9597689991) (lf 16040583343) (lf 8121032807) (lf 16912449571)) (node (lf 10268876947) (lf 1531963) (lf 9445818464107210014896) (lf 15772467302)) (node (lf 1319063) (lf 5436399685) (lf 2105535) (lf 1319063)) (node (lf 101716705222823) (lf 117112149942421) (lf 3309933) (lf 101716705222823))) (node (node (lf 2751537157) (lf 97318524493969) (lf 136905372803241) (lf 116560312827956)) (node (lf 1237015) (lf 12685107381) (lf 2056419) (lf 1237015)) (node (lf 10805780625) (lf 1679437) (lf 3326211) (lf 10805780625)) (node (lf 8560118009301034107016) (lf 1810525) (lf 98965710602256) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 1859683) (lf 15771828248)) (node (lf 9731956871) (lf 33538661834789) (lf 139104396091597) (lf 16107044931)) (node (lf 101715094462601) (lf 4026925088) (lf 1153058409375531192) (lf 101715094462601)) (node (lf 11342749829) (lf 7583965263) (lf 3162411) (lf 11342749829))) (node (node (lf 13221601413) (lf 3154436111) (lf 495453140528414758) (lf 786467)) (node (lf 1220629) (lf 4228177943) (lf 1080995317913796782) (lf 876630)) (node (lf 12684845197) (lf 13758931077) (lf 68726725247036) (lf 12684845197)) (node (lf 1035923583015338118) (lf 6107603027) (lf 3178833) (lf 1035923583015338118))) (node (node (lf 11208351879) (lf 3288719401) (lf 66528037642281) (lf 13087604776)) (node (lf 14295408787) (lf 12819341499) (lf 9445818463007429755056) (lf 16107044971)) (node (lf 1564827) (lf 5436383241) (lf 17249050865) (lf 1564827)) (node (lf 128104447402121) (lf 972894631594852500) (lf 3285391) (lf 128104447402121))) (node (node (lf 79790579942186610048679940) (lf 132503030833321) (lf 909419) (lf 12080472116)) (node (lf 47830433718279) (lf 139100905971885) (lf 1859763) (lf 47830433718279)) (node (lf 417827) (lf 7315497029) (lf 3178773) (lf 417827)) (node (lf 10994736881380318609442) (lf 53332555767885) (lf 9664462864) (lf 10994736881380318609442)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 15906709669) (lf 11274616867)) (node (lf 1187857) (lf 29140413874196) (lf 15906480301) (lf 16912449603)) (node (lf 119307280490633) (lf 680003) (lf 8255135803) (lf 119307280490633)) (node (lf 6641602578041397330052) (lf 7583965261) (lf 3326251) (lf 6641602578041397330052))) (node (node (lf 7231862348606289805445) (lf 4058562945784431820814) (lf 9076870068535266394278) (lf 876579)) (node (lf 29138736029701) (lf 4161060886) (lf 508967238281003056) (lf 16912449622)) (node (lf 14832607373) (lf 5839118407) (lf 1153060609606910172) (lf 14832607373)) (node (lf 26940786647049) (lf 14295916691) (lf 3342685) (lf 26940786647049))) (node (node (lf 13356032135) (lf 62125695672361) (lf 16712016103) (lf 126455112319016)) (node (lf 14295441557) (lf 1548349) (lf 811091) (lf 16912449643)) (node (lf 2214797329) (lf 57179973926920) (lf 3162371) (lf 2214797329)) (node (lf 128105521225897) (lf 5839142934) (lf 3187075) (lf 128105521225897))) (node (node (lf 84122371432581) (lf 1080961229026328720) (lf 1958123) (lf 138550545711156)) (node (lf 10256777027746147745798) (lf 1564735) (lf 16712130791) (lf 10256777027746147745798)) (node (lf 1466531) (lf 15906513101) (lf 3277079) (lf 1466531)) (node (lf 1925293) (lf 12839366271999406669900) (lf 136349106503696) (lf 1925293))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 16980353237) (lf 98966247473176)) (node (lf 9731940485) (lf 483379) (lf 68727060930605) (lf 786499)) (node (lf 13745439023113) (lf 4228358193) (lf 141303956185273) (lf 13745439023113)) (node (lf 10773096719422698307588) (lf 14832738445) (lf 3178789) (lf 10773096719422698307588))) (node (node (lf 4630683653) (lf 15906218125) (lf 127558517031076) (lf 1597475)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 13503521126143666995278) (lf 14227955796)) (node (lf 7969822190145161576584) (lf 1859779) (lf 2072701) (lf 7969822190145161576584)) (node (lf 6912598055) (lf 7583965201) (lf 3342661) (lf 6912598055))) (node (node (lf 2617434119) (lf 11745419407) (lf 66528037642343) (lf 16107462768)) (node (lf 10182981044251920580612) (lf 101716906541208) (lf 141303419314385) (lf 16643981408)) (node (lf 990895282450497676) (lf 56630687948871) (lf 17249034479) (lf 990895282450497676)) (node (lf 97318121824421) (lf 50583239802900) (lf 3178861) (lf 97318121824421))) (node (node (lf 2751537159) (lf 62125695639569) (lf 16712081641) (lf 138549740404776)) (node (lf 14295408773) (lf 8389107765) (lf 2023651) (lf 14295408773)) (node (lf 1319065) (lf 1679555) (lf 3260675) (lf 1319065)) (node (lf 8560081976655523119240) (lf 14564360344) (lf 9663963152) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 6510313504) (lf 10201333784)) (node (lf 11610988677) (lf 12550824083) (lf 16980517101) (lf 1925187)) (node (lf 13745371906056) (lf 4161241136) (lf 1153058410315186360) (lf 13745371906056)) (node (lf 11611218085) (lf 7449747535) (lf 3162407) (lf 11611218085))) (node (node (lf 11074084997) (lf 4228259887) (lf 61029808365639) (lf 14228414548)) (node (lf 10134659219) (lf 846777897163456660) (lf 132507192058031) (lf 138552693194836)) (node (lf 12550627475) (lf 11953868503918561476612) (lf 68727664902236) (lf 12550627475)) (node (lf 127005338443943) (lf 16107839692) (lf 3260747) (lf 127005338443943))) (node (node (lf 10134560903) (lf 16040452239) (lf 66527500754985) (lf 16912769148)) (node (lf 99516071190675) (lf 4228358203) (lf 8892402629997261095088) (lf 131956831289446)) (node (lf 10403111055) (lf 7047012421) (lf 2056431) (lf 10403111055)) (node (lf 128104984289447) (lf 119311307415701) (lf 3342701) (lf 128104984289447))) (node (node (lf 1677860873) (lf 132503030849705) (lf 1117024664621465768) (lf 12080300084)) (node (lf 1677910035) (lf 139100906021045) (lf 2056403) (lf 1677910035)) (node (lf 1335331) (lf 5436448837) (lf 3350935) (lf 1335331)) (node (lf 368675) (lf 53332555817045) (lf 13087408144) (lf 368675)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 13060772241828601151522) (lf 131951596797976)) (node (lf 11745239183) (lf 33538661720085) (lf 139104396091565) (lf 16107724912)) (node (lf 119307280507017) (lf 1597507) (lf 2056315) (lf 119307280507017)) (node (lf 99517413499013) (lf 62128917192783) (lf 3195179) (lf 99517413499013))) (node (node (lf 11074183301) (lf 7449468967) (lf 468430992672604198) (lf 1335392)) (node (lf 29138736029715) (lf 4161159206) (lf 1974385) (lf 1925206)) (node (lf 14832607387) (lf 14295801989) (lf 141304224768189) (lf 14832607387)) (node (lf 1384489) (lf 5704933395) (lf 3178845) (lf 1384489))) (node (node (lf 13355835527) (lf 62125695688745) (lf 7584161833) (lf 116559507521576)) (node (lf 117110136283283) (lf 12685107355) (lf 1007715) (lf 16108052592)) (node (lf 1237135) (lf 7046995977) (lf 17249018097) (lf 1237135)) (node (lf 101716705222821) (lf 990909030104334484) (lf 3309935) (lf 101716705222821))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 876643) (lf 15772057652)) (node (lf 5838675991) (lf 16980091061) (lf 1728691) (lf 5838675991)) (node (lf 811043) (lf 7315628109) (lf 3277077) (lf 811043)) (node (lf 1433773) (lf 68725987057749) (lf 126453501706256) (lf 1433773)))) (node (node (node (lf 1409359877) (lf 11611185293) (lf 15637979301) (lf 11275624488)) (node (lf 44533509398537) (lf 32988905898004) (lf 9298240007368015970476) (lf 16913031292)) (node (lf 119309428007049) (lf 811075) (lf 13946297033705294348346) (lf 119309428007049)) (node (lf 1368103) (lf 62128917192781) (lf 3211569) (lf 1368103))) (node (node (lf 1105927) (lf 11879702695) (lf 9076843046387410583718) (lf 1925155)) (node (lf 46730922074117) (lf 101716973658265) (lf 508967238012370992) (lf 15435874400)) (node (lf 846764701211852940) (lf 6912860231) (lf 1153060609606910140) (lf 846764701211852940)) (node (lf 468400752277372964) (lf 116562394103954) (lf 3318163) (lf 468400752277372964))) (node (node (lf 7305658333200028598407) (lf 3288702993) (lf 15638257833) (lf 11275165736)) (node (lf 99516071190661) (lf 4094124085) (lf 811059) (lf 16913358972)) (node (lf 53328528744465) (lf 57179973910536) (lf 3187075) (lf 53328528744465)) (node (lf 128104984289417) (lf 47834259308566) (lf 3219847) (lf 128104984289417))) (node (node (lf 92918464454789) (lf 1466419) (lf 1925347) (lf 14227767363)) (node (lf 10268893331) (lf 516155) (lf 2023655) (lf 10268893331)) (node (lf 1859747) (lf 14832738501) (lf 3293463) (lf 1859747)) (node (lf 1433763) (lf 12839492374438441861196) (lf 138548129792016) (lf 1433763))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 16980353229) (lf 13087473688)) (node (lf 112709673787525) (lf 417811) (lf 68726792233005) (lf 1597536)) (node (lf 18143619768329) (lf 4228358177) (lf 141303956054201) (lf 18143619768329)) (node (lf 10773132750418740527108) (lf 15906480269) (lf 3227941) (lf 10773132750418740527108))) (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 129757540286628) (lf 1335363)) (node (lf 7674638256168252833928) (lf 846777897163571348) (lf 13503521126143666798638) (lf 15772319828)) (node (lf 7969822190145161560200) (lf 1613893) (lf 68727732019261) (lf 7969822190145161560200)) (node (lf 6912532487) (lf 62128917192721) (lf 3162443) (lf 6912532487))) (node (node (lf 4764917767) (lf 16040452263) (lf 7584161895) (lf 16643981347)) (node (lf 83418980840614172431630340) (lf 136351858458792) (lf 141303419314353) (lf 16912449632)) (node (lf 990895282853150860) (lf 56630687883271) (lf 17249001711) (lf 990895282853150860)) (node (lf 101716168335525) (lf 46734747664404) (lf 3195245) (lf 101716168335525))) (node (node (lf 22541666164741) (lf 7583703057) (lf 16175145129) (lf 12080144436)) (node (lf 14295670933) (lf 8389107757) (lf 2023635) (lf 14295670933)) (node (lf 1319057) (lf 1925325) (lf 3293443) (lf 1319057)) (node (lf 8560118005452542083208) (lf 16644776088) (lf 10939924496) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 6510215200) (lf 126454038577176)) (node (lf 13758734477) (lf 837768498751226002) (lf 16175177933) (lf 1597547)) (node (lf 17593863946248) (lf 4161241120) (lf 1153058410315055288) (lf 17593863946248)) (node (lf 99517145063557) (lf 1712209) (lf 3211559) (lf 99517145063557))) (node (node (lf 13221568645) (lf 7449485359) (lf 56631493189671) (lf 704547)) (node (lf 12013756563) (lf 4228276263) (lf 16175194287) (lf 786518)) (node (lf 10403094669) (lf 14295867589) (lf 68727664902204) (lf 10403094669)) (node (lf 127005338427527) (lf 1728595) (lf 3293515) (lf 127005338427527))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 7047274537) (lf 98967321215016)) (node (lf 117108257235091) (lf 4094124083) (lf 9445818464107209818288) (lf 136354877866086)) (node (lf 1269911) (lf 4765294601) (lf 1153058960071049406) (lf 1269911)) (node (lf 101716168335497) (lf 990910679573217476) (lf 3211631) (lf 101716168335497))) (node (node (lf 2751602697) (lf 132503030849681) (lf 1925227) (lf 12080382004)) (node (lf 47830433718291) (lf 16980091067) (lf 2056371) (lf 47830433718291)) (node (lf 303139) (lf 6241787981) (lf 3211529) (lf 303139)) (node (lf 483373) (lf 68725987057755) (lf 116557896908816) (lf 483373)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 1892579) (lf 136349643374616)) (node (lf 11745222791) (lf 32988906012708) (lf 16980484301) (lf 16643981379)) (node (lf 119309428007063) (lf 565315) (lf 8389615707) (lf 119309428007063)) (node (lf 12148121765) (lf 53331750412305) (lf 3244331) (lf 12148121765))) (node (node (lf 13221666949) (lf 4228243471) (lf 495453140528185382) (lf 15435874339)) (node (lf 46730922074131) (lf 4161159190) (lf 62129856946257) (lf 16107044950)) (node (lf 14832607393) (lf 954875284410613892) (lf 141304224522429) (lf 14832607393)) (node (lf 26940786663461) (lf 6107619411) (lf 3277149) (lf 26940786663461))) (node (node (lf 11208417415) (lf 7583703087) (lf 8121032745) (lf 11274993704)) (node (lf 10268876933) (lf 12550824091) (lf 1007699) (lf 16643981419)) (node (lf 855771900466610318) (lf 57179973926980) (lf 141304224751857) (lf 855771900466610318)) (node (lf 128104984289445) (lf 990910679573102740) (lf 3342703) (lf 128104984289445))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 1007723) (lf 131953475846196)) (node (lf 5838659603) (lf 16980091053) (lf 1126035161941164210) (lf 5838659603)) (node (lf 1351843) (lf 14027432133) (lf 3293461) (lf 1351843)) (node (lf 1417379) (lf 68725987057741) (lf 15771762704) (lf 1417379)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 15906414757) (lf 12080021539)) (node (lf 6493974569610265067656) (lf 103915996995749) (lf 1957999) (lf 14227783764)) (node (lf 6789122479188201341064) (lf 1614019) (lf 2072827) (lf 6789122479188201341064)) (node (lf 3154452519) (lf 53331750395921) (lf 3350935) (lf 3154452519))) (node (node (lf 1543577607) (lf 12819243183) (lf 9076870068535266164902) (lf 1335403)) (node (lf 46732801155093) (lf 136901614280873) (lf 508966138500743216) (lf 876640)) (node (lf 990879889287708812) (lf 6912925767) (lf 1153060609606779068) (lf 990879889287708812)) (node (lf 468396903785332744) (lf 1744981) (lf 3228003) (lf 468396903785332744))) (node (node (lf 1122313) (lf 7583703085) (lf 136905372803303) (lf 15771959336)) (node (lf 117108257235077) (lf 8389107771) (lf 679987) (lf 136355548954736)) (node (lf 6509830169) (lf 647245) (lf 3195139) (lf 6509830169)) (node (lf 128105521160329) (lf 5839044630) (lf 3309947) (lf 128105521160329))) (node (node (lf 92919001325701) (lf 434227) (lf 2056427) (lf 14228676692)) (node (lf 10268893319) (lf 516143) (lf 2039929) (lf 10268893319)) (node (lf 1351717) (lf 15906480325) (lf 3178785) (lf 1351717)) (node (lf 1532079) (lf 12839492372788973043788) (lf 10200834072) (lf 1532079))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 53332555735073) (lf 116558433779736)) (node (lf 11611021453) (lf 12550840499) (lf 13429734148749316948012) (lf 15435874371)) (node (lf 18143619751945) (lf 4228259873) (lf 136904835801273) (lf 18143619751945)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 3309861) (lf 99517413531813))) (node (node (lf 9463472261) (lf 1433647) (lf 129757942939812) (lf 1597603)) (node (lf 1204243) (lf 828761849185206420) (lf 13503516619794991923246) (lf 131955623329876)) (node (lf 1269907) (lf 5704884293) (lf 68727731888189) (lf 1269907)) (node (lf 88859811084653856798556166) (lf 101553901350691461298487312) (lf 3195211) (lf 88859811084653856798556166))) (node (node (lf 4765048839) (lf 12819226767) (lf 62129454243881) (lf 16644333688)) (node (lf 10182981059645083369476) (lf 136351858360472) (lf 9445818464107210014928) (lf 15435915366)) (node (lf 12819112091) (lf 13356253318) (lf 2105583) (lf 12819112091)) (node (lf 92919941079177) (lf 50583239688212) (lf 3244397) (lf 92919941079177))) (node (node (lf 1677795333) (lf 91882494582086001678942224) (lf 16712016041) (lf 13087703092)) (node (lf 117110136283269) (lf 68723570810925) (lf 2023603) (lf 117110136283269)) (node (lf 10805780625) (lf 15705145538) (lf 3318163) (lf 10805780625)) (node (lf 8560118009301034123400) (lf 8255152219) (lf 92368640737296) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 53332488618016) (lf 10201423896)) (node (lf 918828891648401540) (lf 1482805) (lf 16175177901) (lf 1925315)) (node (lf 17593863929864) (lf 4161142816) (lf 1121531562716496056) (lf 17593863929864)) (node (lf 12148088997) (lf 6510223439) (lf 3309863) (lf 12148088997))) (node (node (lf 11074117765) (lf 4228243495) (lf 495453140528414790) (lf 1335382)) (node (lf 7748434236364146507923) (lf 3422871575) (lf 16040911023) (lf 15435874390)) (node (lf 12684845205) (lf 117111747289221) (lf 68727664771132) (lf 12684845205)) (node (lf 783718705347707014) (lf 5839167571) (lf 3342667) (lf 783718705347707014))) (node (node (lf 13355786375) (lf 1450033) (lf 8121098345) (lf 11274838056)) (node (lf 12147925139) (lf 8254890043) (lf 9445818464106941382832) (lf 138553901154406)) (node (lf 1269903) (lf 5436399625) (lf 17249050873) (lf 1269903)) (node (lf 128105521160359) (lf 990910679573217428) (lf 3244399) (lf 128105521160359))) (node (node (lf 2751668233) (lf 97318390276241) (lf 893035) (lf 126455917625396)) (node (lf 1677910023) (lf 12685058221) (lf 1859795) (lf 1677910023)) (node (lf 319523) (lf 6241755205) (lf 3326217) (lf 319523)) (node (lf 483363) (lf 68725718605909) (lf 9664380944) (lf 483363)))) (node (node (node (lf 873787397950718084) (lf 15906250925) (lf 15906709701) (lf 138548666662936)) (node (lf 95667176464518) (lf 32988906012692) (lf 16980484269) (lf 16644595832)) (node (lf 119307817394325) (lf 581699) (lf 8389615675) (lf 119307817394325)) (node (lf 12148056197) (lf 6510223437) (lf 3309867) (lf 12148056197))) (node (node (lf 13221798021) (lf 7449600047) (lf 9076870068535266394310) (lf 15436374118)) (node (lf 46732801122323) (lf 3355754518) (lf 508967238281003088) (lf 16643981398)) (node (lf 14832607381) (lf 1630279) (lf 139104127525053) (lf 14832607381)) (node (lf 22542605918217) (lf 5839151123) (lf 3293533) (lf 22542605918217))) (node (node (lf 13355901063) (lf 3288703017) (lf 16175145191) (lf 11275075624)) (node (lf 12147957909) (lf 9224227824150620029082) (lf 1007667) (lf 16644923512)) (node (lf 1318945) (lf 57179302821896) (lf 141304157634800) (lf 1318945)) (node (lf 128104447385737) (lf 5839142982) (lf 3252619) (lf 128104447385737))) (node (node (lf 92919001325703) (lf 1080961229026328744) (lf 1941739) (lf 136351522422836)) (node (lf 5838659591) (lf 1135011022429913260) (lf 2040055) (lf 5838659591)) (node (lf 1368227) (lf 14832771277) (lf 3211543) (lf 1368227)) (node (lf 1532077) (lf 68725718556749) (lf 131951059927056) (lf 1532077)))) (node (node (node (lf 4630585349) (lf 12684992653) (lf 129757943185604) (lf 12080930868)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 62129856897103) (lf 14227865684)) (node (lf 7969714099905612644488) (lf 1630403) (lf 16980598971) (lf 7969714099905612644488)) (node (lf 2751782919) (lf 7584096337) (lf 3178821) (lf 2751782919))) (node (node (lf 2617319431) (lf 16040468655) (lf 9076870067985174806694) (lf 1925283)) (node (lf 46732801122309) (lf 136901614280857) (lf 141303419363565) (lf 1925216)) (node (lf 990895282853200020) (lf 5839052807) (lf 1139548160517701820) (lf 990895282853200020)) (node (lf 468400752277372936) (lf 51132995510293) (lf 3309923) (lf 468400752277372936))) (node (node (lf 22541666164743) (lf 3288670225) (lf 132506789404841) (lf 131952670539816)) (node (lf 117110136316053) (lf 68723570860085) (lf 67076786634802) (lf 138554572243056)) (node (lf 6509830161) (lf 745551) (lf 3227907) (lf 6509830161)) (node (lf 6789194545579406164104) (lf 136903762026649) (lf 3342715) (lf 6789194545579406164104))) (node (node (lf 92919001391241) (lf 3959857203) (lf 1941613) (lf 704579)) (node (lf 1253401) (lf 1564859) (lf 136905775456441) (lf 1253401)) (node (lf 29140078370853) (lf 13758931085) (lf 3211553) (lf 29140078370853)) (node (lf 1925295) (lf 139103053717709) (lf 10939990040) (lf 1925295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a28dc4750a35 0xd0c1eb46e3867a 0x1b9e201853e8dcb 0xf62374c0bd0211) (w 0x35c0cc46eb875e 0x86c09d46ed81aa 0x13541e046ef8432 0xdfc04746f18a56)) (q (w 0x1bd605e82968de7 0x136c15b46f784fa 0xcf41ee46f98866 0x1bf607981088df7) (w 0x13cc1e4818f0551 0x1c0626e83d88dff 0x1c0e29c84eb079d 0x14e2382c27d0569))) (q (q (w 0xebc1e147078a3a 0x49c067813a8e13 0x3ec07e80168e17 0x1c3e2a787068e1b) (w 0x19e2388c6770cf2 0x14e2389c6750916 0x12b4126471589c2 0x1c662ed85a68e2f)) (q (w 0xf5a38dc51d0a79 0xafc330471d875e 0x153c284471f8576 0x1c8e245841e8e43) (w 0x1c7c32682c10ced 0x1c9628e853a8e3f 0x3e2393c16302a9 0x8c415945778aee)))) (q (q (q (w 0x9f414c4231846a 0xfa423f853e846b 0x1cae24585408e53 0xaca2b3c5670af5) (w 0x16ec2d6457b8336 0x1cb60f883610b2e 0x1cbe06982890549 0x16660f8856b0b31)) (q (w 0x47a398c2f30a79 0x364334473382c6 0x100c1e7473581ae 0x191c34b80168e6f) (w 0x101424885408d2f 0x1cee1d783c48e73 0x1cf6201851d0e61 0x1cfe27b854f0a15))) (q (q (w 0x7923a0c2bd0a15 0x7c23a1c17502ee 0x1a0438645978b2e 0x18ac38647458c5e) (w 0x55c188470d8cfa 0xdd41bc841e8e8f 0xafc33447498756 0x354092474b8c0e)) (q (w 0x1d3e1be849a8e9b 0x17323a8c2e30a5d 0xd1a38cc3610e32 0x1d4e02c8347863e) (w 0x157a3aac27d0565 0x1d5e00285950bae 0xcaa3acc325083d 0xd842d2855b0b3e))))) (q (q (q (q (w 0x108c10e849a8eb7 0x8740f4475d883e 0x80a3afc49b042e 0x11fc25e42f185e2) (w 0xbc617582f08ec3 0x14b23b1c0250379 0x66c15b476585c6 0x1da613e82948ecf)) (q (w 0xaca3b5c5d70b51 0xc941e0476d8606 0x1dc624a84208edf 0x1dce17682f50405) (w 0x15a23bac18f0841 0xa2405745698ad6 0x85c260874e8ad7 0x63c21081e90846))) (q (q (w 0x2c41e344c1857a 0x6be0bb81ae8e9f 0x1d641e0477780b2 0x1de61cf84088eb3) (w 0x14223bdc17d0845 0xe7c206477d87c6 0x1e0613083108eff 0xc323c1c39f081d)) (q (w 0x1e1e171878582ba 0x80a3c4c2e30619 0xb8c188478b8a42 0x1e3e13081be8f1b) (w 0x1e4e037879188a6 0x1e56229839f06b1 0x3cc1ee479780de 0x1e6e13e82b68f33)))) (q (q (q (w 0x1bda3cec4830a59 0x157c002479f85c6 0xc94378455f8ac2 0x1586210842308fe) (w 0x121a378c3bd07c5 0xd842d2855b0b86 0x1e8e0d582028f43 0x7c23d2c0bd0469)) (q (w 0x1bc1ac47578eae 0x1ea61d0840e8f4f 0x2f43d5c4d7052d 0xa5a3a8c75105c6) (w 0x1ebe17187ad84fa 0xd523a8c3f30ea1 0x16540f847b1873e 0xf0c26a852a8b2b))) (q (q (w 0x16a62d483608f67 0x1ed617782e90405 0x1ede1e084d50a5d 0xc3a3dcc1650149) (w 0x2f414c47bb84ca 0x2b6056828c8f7b 0x10323dfc14f0139 0x125c29f47c182ba)) (q (w 0x1f161d580a48f87 0xf023e3c4970841 0x156400247c987e2 0x3cc1ed45598ab6) (w 0x1f2e1f1850e8ab7 0x1f361f980bd0e11 0x102a3c5c47d0f15 0x3bc08647cf87e6)))))) (q (q (q (q (q (w 0x1f4e28e854c8fa3 0xf3a3eac0b9021d 0x1dfa3ebc0b107d2 0x3cc15b47d982ba) (w 0xf6c26e82b68fb7 0x108a3efc0f30fbb 0x21c05047e18666 0xa5c26b852e8fc7)) (q (w 0x1f9e07482b68fcb 0xf523f4c3a10819 0x49c05747eb8666 0x28c04483aa8fdb) (w 0x6f23f7c169013a 0x1e404f477b8ef6 0x1fce1ef850e8fe3 0x1fca3fac12702a9))) (q (q (w 0x17408e47f78582 0x20c3f847f981d2 0x1fee16982f68fe3 0xc423fec243012d) (w 0xafc28747ff84be 0x200e0cb82a69003 0x1082402c3df0a11 0x2026211880786fa)) (q (w 0x12f2405c32507a9 0xde4264480d8746 0x136421744cf899e 0xe8c1ac480f87b6) (w 0x204e04980a29023 0x80a40ac0870289 0x11642854817895e 0x206e19284249033)))) (q (q (q (w 0x10ca40cc4f91031 0xac153481d89b2 0x10fa40fc0db024a 0xfa41ea4821866e) (w 0x13e422c850e9047 0x209e06b82aa904b 0x20a603683a306b5 0x20ae0cd83370875)) (q (w 0xb5a416c81d07b5 0xac15542d78252 0x4a409f40298052 0x20c6245853a905f) (w 0x1ad2419c53b0db5 0x13c21d4835867a 0x20e606f83d0906f 0x10fc41dc4e90a99))) (q (q (w 0x13c4151483d89f6 0x210627d843a907f 0x12421c4f1054d 0x13ec21c45698ad2) (w 0x211e036835a908b 0x272424c33d07b5 0x142a425c04d00a2 0xb41e8484d88c6)) (q (w 0xd843b585a0909f 0x1bce01886f28ed7 0xa323fec0510ff9 0x11e4258428d82f2) (w 0xeee19083ba8963 0x6c219ac31d0669 0x11dc24d41b182ee 0x6660ba81988937))))) (q (q (q (q (w 0x1222056c2d50159 0x11bc24342d588de 0x69e0b781a6890f 0xcaa244c1750dd9) (w 0x11c42524315862a 0x129623884a68657 0x104a251c4710945 0x5b40c1441388e6)) (q (w 0x6160b681848307 0x1d7a253c1690fe1 0x159400246ed88ee 0x15762ae80048acb) (w 0x7c2002c5630009 0x164c0f845638b22 0x16462d2836083e3 0xd822c9c5a706c1))) (q (q (w 0x16b41b045a58b56 0xd862d783608b4f 0x104a2d5c5bd0825 0x16fc20945ad8b82) (w 0x16be2ef851a8827 0x162a28dc5dd0a35 0x17642b1458b8bb2 0x16462ec85908ac7)) (q (w 0x15722dec5db0b89 0x176c0f8455d8bb6 0x164e2ed859283e3 0x16822c2c5d70b09) (w 0x175c2d545a18bae 0x162e880048b57 0x15d22d2c5d10b49 0x16ec2c045758b76)))) (q (q (q (w 0x16de2dd85b68b03 0x169a2b2c5bb0ac9 0x16742c445a78b76 0x15be2ce856e8b13) (w 0x5a2cec68f002d 0xc7400b43218642 0x16ee3118016863b 0x5a2dfc68d002d)) (q (w 0xc7c00b43138626 0xc8e1918016863f 0x5a1b1c363002d 0x19f400b45c18ca2) (w 0x174634d80168b8b 0x5a2ebc693002d 0x1a2400b45d98d02 0x177630280168bb7))) (q (q (w 0x5a2efc685002d 0x17ac00b46058cce 0x5600a8366802f 0xd9a2f5c62706cd) (w 0x441b3400b8016 0xd9e31f85ea8023 0x2b22cec63f0b39 0x5ac2dd40ad82f2)) (q (w 0x16fe31e85be8b77 0xc8a189c6250625 0x5cc2d6432382f6 0x104e0b984128b5b) (w 0x17022d5c1730b55 0x18ac2e245c18c36 0x174632585d08b8b 0x17622ebc6430bad))))))) (q (q (q (q (q (q (w 0x18dc2ed45d98c5e 0x17762ff85dc8bb7 0x18122efc6330bbd 0x179400b45eb8c3e) (w 0x17962298828802f 0xa62260c4670981 0x9fc3ab460589b6 0xa5c0c086238502)) (q (w 0x5434b46278536 0x194636b800b0022 0xa9a333c2210a79 0x19ba33ec18f0512) (w 0x12a42644681867a 0xedc19f855e8d0b 0xa9a344c3d907ba 0x113c406468d831a))) (q (q (w 0x1a4e19283d28d1f 0x27234dc15d0f05 0xd6a123c23d048e 0x3ac2af475f873e) (w 0xe4c1cd83608fe3 0x203606785c48737 0x1ca620787290979 0x6fa16bc28705ad)) (q (w 0x11c425c48298562 0x5b40dd485188de 0xa1415a485382de 0x215e26e82b490ab) (w 0x10ca42cc0050ae5 0x3941e7485b8342 0xe0429e485d8806 0x218607383ce90bf)))) (q (q (q (w 0x272431c19f056d 0x1fc2432c091010e 0x1bc08647f181de 0x11d429686d890cf) (w 0x11d4295486988de 0x21b628b852e90d7 0x10ca2d8c5910b61 0x11bc435486f89b6)) (q (w 0x5bc0b681bc90d7 0x21ce104853090e3 0x31a43ac2dd10d9 0x11421940c790b2) (w 0x19405d810e90b3 0x2166021885890ef 0x157c2da80b507f9 0xd6243cc5a90b4a))) (q (q (w 0xdc18e487b871e 0x21fe037810e90fb 0x6f2440c3a106b5 0x121c29548838042) (w 0x21ce1058872910b 0x21f2443c0e507a5 0xdec01c487d82ea 0x222e2a8871a9113)) (q (w 0x165a446c5150a5d 0x1762447c25104ae 0x1acc00a800b0022 0x224e17e830e9123) (w 0x14fa44ac4050ca1 0x124c29d451f8a3e 0x1c92249c20305e2 0xe7420748978a9e))))) (q (q (q (q (w 0x226627682a6873b 0x1b4c00a80110bad 0x227617283109137 0x6ba44fc2870551) (w 0x228621d8437048a 0x1cc242fc85f112d 0x2240a248a387d2 0x12441ff8706914b)) (q (w 0x229e04980a08923 0xc042a648a984da 0x24404e48ab895a 0x13dc2a98508915b) (w 0x22c60d084a4915f 0xaa2440c06b1101 0x68c15948b381ca 0x69415b48b585fa))) (q (q (w 0x16542b287f1116f 0xe2421748b98b2e 0x22f620688bb8716 0x10e245fc5cd0655) (w 0x13dc460c4370ea6 0x56e0ad87e89187 0x20da462c3bb09e9 0x1e40924837809a)) (q (w 0x59c07e8122918f 0x112432c48c980e6 0x48402581249197 0x233e4218422919b) (w 0x1b8a468c0870149 0x65421048d3903a 0x113c32f448f891e 0x235e27c850a91ab)))) (q (q (q (w 0x13cc29f841d07a5 0x14ea46cc2a509da 0x105421044198832 0x23762a9884c91b7) (w 0x47246fc3af0dc5 0x107a470c0d500f2 0x2132471c459082a 0x1054460484d8aaa)) (q (w 0x2132472c4f908b2 0x4f238ac48b0e2a 0x102a0a4c149029a 0xfd43c1414d87da) (w 0x5bc0b882b291cf 0x23ae20a84f491d3 0x1a6a3a6c07d0e99 0x57408448ed87e6))) (q (q (w 0x23c613e84de91df 0x23ce24585510a71 0xf5a47ac1970551 0xaaa18cc319062e) (w 0x19fa47bc2bb031e 0x122c29c48f98632 0x23f622a835691f7 0x1c9247fc21d0331)) (q (w 0x16140c149018916 0x241605888ee9207 0x22aa483c4950a7d 0xafc15249098a3a) (w 0x59c03f811c9217 0x243e27c8508921b 0x24461e7837b07a1 0x1422489c25f061d)))))) (q (q (q (q (q (w 0x243a48ac4f908ba 0x1ce419a490f88b2 0x245e24584208e73 0x24663b883350845) (w 0xa9a48dc4990331 0xa7c210491d831e 0x139420b8508923f 0x248e05882969243)) (q (w 0xf3a492c3b90641 0x88c24d49278772 0x24ae20a84229253 0x1e72284c4670a11) (w 0xe8c25d479d85ca 0x88424d492d84ca 0x23ae27c88ea925f 0x1422498c4610a1d))) (q (q (w 0x98425d450989ee 0xa5249ac49d1267 0x3a415a493785c6 0x24ee04480a49273) (w 0xbcc418493d8752 0x1544484493f8a3a 0x108c47f841e9213 0x1d863b0853e91ff)) (q (w 0x23ca4a0c15f0621 0x153c28648f38a3a 0x14361ef850c9287 0xa9a4a2c5550a15) (w 0x32c153494781be 0x86c0cc4949831e 0x252e17982a88437 0xada1e5c3cb0845)))) (q (q (q (w 0x542e2494d8e02 0x253e35280110016 0x1ed416bc2ff05ad 0x9cc13682030f16) (w 0x32406a85c492a3 0xbec054875692a7 0x1d5e15988b5056e 0x25560c782870545)) (q (w 0x10da4abc3af07b5 0x13ec21e495989f6 0x1baa4adc4a9087b 0xdc0cc495d81e6) (w 0x108420f821912bf 0x1cac29c84e912c3 0x24724b1c5550916 0x414206491d8162))) (q (q (w 0x1dcc28f410586b2 0x2fc2b4451f8406 0xfcc3db4965816e 0x4400a85dc92cf) (w 0x1b2a4b4c6110016 0xad24b5c449089e 0x80a380c0f30e02 0x14f429c822105a2)) (q (w 0x1b4c005889a92db 0xa5a4b7c4011137 0x3f439946238c46 0x25c6173852e8e67) (w 0x10224b9c3e10241 0x1edc1eb89758692 0x1eb24bbc3af07e6 0x12642124979877e))))) (q (q (q (q (w 0x3dc431818292f7 0x165c2ca85650b0a 0x25fe107853092fb 0xa524c0c24b0961) (w 0xbda4bfc2e712fe 0xf6a4c1c1f303fa 0x261607b82b7008e 0x18d44c3c33d0865)) (q (w 0x5cc0b7844108b2 0x18b427b850b1313 0x5b40b889369317 0x26362d3851a926f) (w 0x263e0b8816f056d 0x16ea49bc9370c39 0x19f603b807d0cfa 0xf724c8c1630249))) (q (q (w 0x5744334993866e 0x5cc0b78986932b 0x265e1ef8838930f 0x214a346c0e70d19) (w 0x266e228899984c2 0x18d40c7848b11b5 0xa9a4cec4410892 0x266c320499f89e6)) (q (w 0x268e3ed862c9343 0x1f6e0b8816f0fb5 0x1f6c2fe82bf1315 0x13ec3e9498b8c5a) (w 0x112c4c349a58952 0x18644ce8986934f 0x262c322862d134e 0x269417c88e8930f)))) (q (q (q (w 0x19144d089870c6a 0x1c2431449879316 0x14f405880df07d2 0x186431682f311ee) (w 0x18b24c3c51d130e 0x5bc4d1498b81e6 0x26862fe899d82e2 0xb6429f4987930e)) (q (w 0x12f418883e908fe 0x9941d2815f081e 0x3a406b890c9347 0x178c4cd8619131e) (w 0x19042a786451346 0x18c44c3851d0aa2 0x262e4c585fc934f 0x262a4d3c98f134e))) (q (q (w 0x266c30c89a70576 0x153c3208645131e 0x17f24c5c9870aa2 0x113c322498f8fb6) (w 0x262c2a8854f0c82 0x119c2874987930e 0x269e2a9850a9317 0xdf419a49a988d2)) (q (w 0x26664cc86189357 0x233a4d6c9890c59 0xf0c1e080b1064a 0x26b431683f3075e) (w 0xaf431889870c92 0x139c4a349af831e 0x26bc31489a10fe6 0x26644d682bd031e)))))))) (q (q (q (q (q (q (q (w 0x17f408c867c9333 0x267420a850f0982 0x186431a82bd0e82 0x261c31d8453088a) (w 0x4664d684f71332 0x26b431ac4f7134d 0x263c15f81190c82 0x58c08e41198c5a)) (q (w 0x18a41f987088cfb 0x261c32480b101be 0xee4093856a9333 0xfcc2dd86290ad7) (w 0x19f4207807d00ee 0x24342f1815f0742 0x192415b80e90576 0x5be0b8816f130e))) (q (q (w 0x172426a84870a59 0xd3c1f685a707ae 0x1034205838f072e 0x21c442983070606) (w 0x5bc30c84551336 0x18e431081eb1332 0x192447487db0bfa 0x46608c8645130e)) (q (w 0x18c20b7c2bb1219 0x112c21841198232 0x46608c862c83d7 0x24da2ddc7190655) (w 0x12a446145c98232 0xfc41c9898c8e33 0x7bc205840d07ce 0x20c20f7c6390c42)))) (q (q (q (w 0x7bc32086218aa2 0xa5416c88e9060a 0x144c2e4864902da 0x18c40b9817109be) (w 0x5ce1d781190c3a 0x18740b681710531 0x100c29e41ef8232 0x1e5a429c2d90c73)) (q (w 0x20144c74871867a 0x24de0b9862909ee 0x24da4c3c4eb07a5 0x26242e486490a9e) (w 0x18e628e8638926f 0x5b428e88530529 0x5cc31485c90c92 0x214e0b881190c3a))) (q (q (w 0x1fc4c4c2691025 0x1ca42f1838d131b 0x4a4101844f1346 0x1b9c0a2813f0446) (w 0xc0c182840302c6 0x266c14a861905b2 0x18c432081ef0162 0x23a4429851d0aa2)) (q (w 0x5b431d816b02e2 0x172432481730c52 0x46430e89370c8a 0xdb41fe41198bfa) (w 0x4663ed811882d7 0x5b62a9845d0a15 0x18b20b8c45d0e31 0x101429c41198232))))) (q (q (q (q (w 0x7be01b833482e7 0x1504210841f080a 0x104a2e4c83109d2 0xc6c2d544138636) (w 0xc6e18d85ac8b57 0x26922d6c3851251 0x13dc4a145e38aa2 0x5b627d816c8bfb)) (q (w 0x24fa30cc5550e29 0xaec4a4461d8aa2 0x18b628e885e8c53 0x2372318c25d1139) (w 0xa24314463b89ee 0x18b62a7862c8c53 0x502320c46312c5 0xd82322c37b06fe))) (q (q (w 0x232a324c3eb07e2 0xc6c26f471588aa 0x1f6e0d082b68e33 0x1722429c4691289) (w 0x42a2e4c5550916 0x7ba42fc0f300de 0x237621088cb86f6 0x23a62458619083e)) (q (w 0x24a61db80ed07b5 0xb341594937867a 0xcf421742cd8596 0x1a4e1d68692927f) (w 0x42a4a1c3d706aa 0x3b41ec494581e6 0x3d414282b69293 0x263e11984a492c7)))) (q (q (q (w 0x4642ac85710181 0x266615d89728183 0x6124cdc2070309 0x36c463499d8b06) (w 0x15142a184f4918f 0x3f407d85de8a87 0x10fc23c88168a8b 0x5400b481789f6)) (q (w 0x26862fa80110016 0x3cc07a80f70181 0x269e172852e934b 0xad4159804301f1) (w 0x1bd613f86f4935b 0x102a4d7c4ef07a5 0x189a4d8c40d06da 0x4642ac46278232))) (q (q (w 0x1608c80048ab3 0x15a22aec1190ab9 0x4642af45698232 0x159608c85648abf) (w 0x16622cbc1190b2d 0x4642ca45998232 0x158e08c85628b2b 0x1a220f8c11903e1)) (q (w 0x46439646898232 0x223e08c888e8e5b 0x31a43cc11910f1 0x4643f840c78232) (w 0x22e608c88b88fe3 0x188a3abc1190ead 0x4644b246238232 0x46608c897c92cb)))))) (q (q (q (q (q (w 0x25f6127838d09a1 0x18224d9c38f0e59 0x1a9a4dac6b707be 0x1a5a4dbc61307be) (w 0x69a4dcc0c901aa 0x16d22c7c5650b1e 0x26f60b589bb8b4a 0x1a724dfc5650b2d)) (q (w 0x17ea4dac4fd136a 0x15942c349c18742 0xe7c25d49c38306 0x2c00885de938b) (w 0xd824e3c6bf002a 0xbec44749c98ad2 0xd524e5c30d0622 0x273e1c789cd8672))) (q (q (w 0x5124e8c4650991 0x1e8a4e9c2230442 0x16cc1fc47a382ee 0x844e149d58b22) (w 0xc6a4e1c295052e 0x275e19e833f12ca 0xf4a4ecc0a90181 0x66c41049db81ce)) (q (w 0x9f407982b49043 0x11dc23e853a93bb 0x3a4090861093bf 0x1c2437580b1017a) (w 0x107c0f7842093c3 0x7be23d847706ca 0xfa41f985410db5 0x13c1a349e388ee)))) (q (q (q (w 0x279622b8438809f 0x11e421c8059086d 0x48c30849e788f6 0x16ae2d585a893d3) (w 0xaca4f5c347087d 0x4924f6c27d0342 0x206a055c1230156 0x7041ad881b82fa)) (q (w 0x42a4f7c47b08ee 0x6843cd49f1817a 0x15324fac0f313e7 0x6840df49f789ee) (w 0x1acc19e835493f3 0x11dc233841f064a 0x13ec2a649fb88f6 0x27fe079894c93fb))) (q (q (w 0xd5a4f7c06f13dd 0x1b9c36d481b9036 0xadc26e855a9403 0x11dc23e85389407) (w 0x10844af841e940b 0x11ec23b81f912bf 0x282606a811c940f 0x6ba505c0f507b1)) (q (w 0x11e427d843913ce 0x9dc22b81ff08f6 0x116c506c1ff03f2 0x11ec23b8774941f) (w 0x3cc42b855a8eeb 0x16450788448ab7 0x215e1a3847b08f2 0x283e23c8a0f0879))))) (q (q (q (q (w 0x11e450781cb12b1 0x72e42b8a0d08f6 0x11f416c82e31401 0x5f43b4485788ee) (w 0x11ec23b84211403 0x283442b81ee941b 0x283e0c6859c941b 0x2846182840d0d7d)) (q (w 0x283650687750ce5 0x1b6a509c2e30615 0x35c1534a05940a 0x285e0ae830e942b) (w 0x286616e82e50e59 0x10822bbc55d0aed 0x234a50dc47b08ee 0x5f450d4a1d867a))) (q (q (w 0x112c12781a10376 0x28340e586c90cba 0xd1407b882c9437 0xfa41f98a04905b) (w 0x13dc40286a50812 0x11dc2a984c7071a 0x1f04308480588f2 0x154c263838d100a)) (q (w 0x9dc35f8a1b0dae 0x7fc23c81f9141a 0x68450e44c788ee 0x72c36486b3100b) (w 0x19ca502c4c70882 0x18441858857128e 0x1c7407982b10d4a 0x1acc19e8a1d07ba)))) (q (q (q (w 0x11e423e854d09ce 0x72e0e586c9049e 0x12f436d85290811 0x9d4369839f13be) (w 0xc3c16c815f0bea 0x93c0e582f90616 0x19740ec81d50882 0x16720e5c4c7140a)) (q (w 0x2ae05588c90e9a 0x75606480fb1219 0x474096854902a9 0x4b604880fd013e) (w 0x4f409d85350aad 0x354486814b0a02 0x4b42ce84a70106 0x184405583ab03aa))) (q (q (w 0x2ae1b2815702ba 0x764055877f0da5 0x7fc13c827703b6 0x131c0e584c503f2) (w 0x4b62c285948157 0x52e0d0886f0565 0x27a2055c0ab0d7d 0x7020e5c15702ba)) (q (w 0xb8c41941db80de 0x9de23b847d05b2 0x1cb2262c17d0529 0xa4c18844c78942) (w 0x11f417c89f68a53 0x2774359483388f2 0x19cc16086111066 0x98450b486f857a))))))) (q (q (q (q (q (q (w 0x281c15f86110d7e 0x1b4c419886f0cba 0x11dc23c80ab0992 0x21be27b850a9067) (w 0x4141ee48339066 0x4161cf833d088a 0x277e16082bf140d 0x277c27b87f303dd)) (q (w 0xe7c19e87a683df 0x111c0f786110d66 0x230c36487750cba 0x154c369847b08f2) (w 0x281a0f7c8330d7e 0x7bc1cf844513f6 0x11ec23c88c30d92 0x20cc2a986d30d7e))) (q (q (w 0x1dd6171876883df 0x1e9e37184d9127d 0x20ce0f784630da5 0x19724efc0d907a1) (w 0x7024f4c1ef08ce 0x11044f749f782fa 0xe7c4f4826103de 0x1dfc41949ef9066)) (q (w 0x1a941ef81ca93f7 0x1e4446f80e900ba 0x1b2435981a10df6 0x27bc30881ef08b2) (w 0x1afc41989fb13d2 0x27a64f786be8397 0x19cc13082770615 0x184416082bf0cba)))) (q (q (q (w 0x153417c883313d2 0x13fc281847908fa 0xc420e5c1ef0396 0x2cc45c41ef82ba) (w 0xfb420442778172 0x140e05989c889ff 0xaca419c27f0529 0xe3420649e98506)) (q (w 0x2ac23b84790996 0x132e308815d0da6 0x1aca4f7c4650da5 0x1974037810d01e6) (w 0x18440ae84cb13de 0x25644f383468997 0x13ec23d847908be 0x27ee2b185c293df))) (q (q (w 0x1afa1d3c5b1074d 0x1bc1ad44cb8996 0x16540cf855e8b63 0x10341f6839a940b) (w 0x3c42b4439b8816 0xb7c29640ed81da 0x15c1a34a078a2e 0x283637d86c880af)) (q (w 0x286e172825d0615 0x184250fc3250e75 0x132e35f84cb0fb2 0x16962d285b507f5) (w 0x10922dac3e90d35 0x280a308c47b08ee 0x28860798041007e 0x6fc07b801d0abd))))) (q (q (q (q (w 0x132a511c9630376 0x5fc3134a2581ae 0x38c3f546278536 0x1cce0398732944f) (w 0x68419e881b0379 0x11e4027843f0d92 0x206e02e847b08ee 0x28a60e584550dad)) (q (w 0x132a4ccc0d71331 0x134c2184a2b82c6 0x165407a8688945b 0x287c35246898232) (w 0x2c424480d90c22 0x2822244c4cb03f2 0x26941ec461180fa 0xebc38483c10046))) (q (q (w 0x1b9c29f86a507d2 0x1a2c23b847d05e6 0x20143644a098ce6 0x11e423e89fd143f) (w 0x4fc1f48778945f 0xb640ab86bf02a2 0x28bc17c830b061e 0x2894369855704c2)) (q (w 0x264c40b4a2f8396 0x18fc0fc819b0562 0x10824c9c47b0402 0x264c0dd817d08ae) (w 0xc1c50f847b08ee 0xfb41c785a69463 0x272c205840d1362 0x1afc345846d1462)))) (q (q (q (w 0x130e26180a29463 0x10e440d834700a6 0x18fc23c81f9102e 0x13ec055847b0402) (w 0x279c02884c280a7 0x13ec02981af009a 0x14e32e80ab03fe 0x17d41868157143e)) (q (w 0x1974518830b04be 0x10fc141857a8987 0xce4364872d09f6 0xfb44a18337067a) (w 0xe3420483e907ea 0x25dc26186a5099a 0x28c4185825704a2 0x11ec23b846d08f2))) (q (q (w 0x1b6c51280ab0d16 0x19cc35f865d1412 0x26c41f689b28987 0xbf41828a110816) (w 0xb7435f868b08da 0xfa409f457b85ca 0x27f41c681510812 0x11e423e8053099a)) (q (w 0x1afc51280ab08ee 0x17d450f84cb02c6 0x197416c86bf02be 0x1b2426c88bc82a3) (w 0x13341c4805307ae 0xe341f6872d0bea 0x102c4d8825f04a2 0x11e40a8830f081a)))))) (q (q (q (q (q (w 0x2ac345847708da 0x58c17282dd0d7e 0x14e32e857b0996 0x5461fa8397081d) (w 0x1b6c33980530985 0x20c3e240539412 0x1fc0b780fd0b3a 0x55c0af85f503aa)) (q (w 0xaec35f80ab06ca 0x283c50a43658996 0x5bc27380fb01fa 0x99417c85f50a9a) (w 0x11e423e8311061a 0x11de26582bb144a 0xd9423b82d911ed 0x28bc2ab8a250cba))) (q (q (w 0x19cc26586d31412 0x117c0d843658396 0x16740c681e903be 0x1fc0b781d501fa) (w 0x7fc0af85f5031b 0x132c15d86bf0156 0x2ac0ff818c83ab 0x1afa055c4cb0576)) (q (w 0xfd41ce418d8fd2 0x2ac0c685f483ff 0xd940298a2503aa 0xbf434440538ce6) (w 0xc2c0c0817f05f6 0x9f4345846d052a 0x24e44b940ab80a6 0x72c2658857060a)))) (q (q (q (w 0xb1424480ab04fa 0x19741308a2b051e 0x6360e586d300a6 0x102c20683930c91) (w 0x166435f868b08da 0xb8416d82fd0d4a 0x634188830f10ae 0x1974029846d04c2)) (q (w 0x3dc2af418d8da6 0xd964b1894d03ab 0x1d541cec2fb0b29 0x5fc12881b506ca) (w 0x11b414a80ab0302 0x2ae029827d0d16 0x15444f183e113c1 0xb8c42b86db0d4a))) (q (q (w 0xb1451580ab05b2 0x1afc029865d051e 0x1d52055c18d0396 0x28320c6c30b036a) (w 0x12f223bc2b11326 0x11f612e820f073e 0xbf423b83650b2a 0x84345846d05f6)) (q (w 0x9f435f8297052a 0x3d44e1436580a6 0xc2c15a825d01ee 0x2ac0d9868b06ca) (w 0x99a1b2c05304fa 0xc342cd820702be 0x3d4158855d0616 0x22d450e81a50df6))))) (q (q (q (q (w 0xd9436989ef0d92 0x1a2c14b82950042 0x2ac0d9805304fa 0x2fc1e142678d7e) (w 0x16642cb86490aca 0x1a2c23688b50dca 0xd961d7827d0d7e 0x744236c3e10245)) (q (w 0x1b2440b8959039e 0xcdc07480f506ca 0x1c743758163130a 0xb8416d86a5075e) (w 0x11e40fc826710ae 0x132c23d82010c7e 0x2ac0e5805304fa 0x2ae481859480a7))) (q (q (w 0x10c20e7c1a51059 0xa520e8c22f046e 0x9f41858755036a 0x26b40028578836b) (w 0x8061f9852e83f3 0x244a133c4f311e9 0x14c359436582be 0x11de05f855e80a7)) (q (w 0x14a23cc17d0469 0x27bc369447b9452 0x1b2423d865d089e 0x72c36b80530892) (w 0x72e02289d880a7 0x23e41d786eb07ae 0x122601281c088f7 0xf6a261c0f70ad1)))) (q (q (q (w 0xf9c26f44cb868a 0x15e61f7888c899b 0x10ea2bdc5170a59 0x12dc368459b89c2) (w 0x17d61b883c08b3b 0x6fa28dc51b09bd 0x42a31fc1bd1336 0xf1407983db069a)) (q (w 0x11d43b2465d875e 0xca41e2467388de 0x1a2e0ae840e8d13 0x1f4a352c0bd0cb9) (w 0x1ace27d84af0602 0xf9c26f82af0c7d 0x15941b0831b0b0e 0xd3419e80f50ad2))) (q (q (w 0xdbc47c83af0672 0xf5c3758329008a 0x6140dd46bf875e 0xce44e446c9845e) (w 0x1afc1e246d38652 0x210236bc3af0786 0x98442846db882a 0x1b5e35e86d68f8b)) (q (w 0x122240dc2cf09bd 0xd340de4489803e 0x9ec15482af02fa 0x1b6426f80d705e6) (w 0x11d4239860f0ce2 0xf5c36b83f30d7e 0xebc37583c3078a 0x6c44146bf92ba))))))))) (q (q (q (q (q (q (q (q (w 0x6c01081c08daf 0xce41d3835a905b 0xbcc44586c0874f 0x11d423984de9083) (w 0xfdc1f783a710af 0x98415788410d8a 0x8441681bd04be 0xfa447c847b0036)) (q (w 0xebc1eb86eb077e 0x1cc21d3c6bf12ba 0x210628e86130aa2 0xf041eb80230395) (w 0x72e47c83af0dd6 0xa6a441c6bf12ba 0x16a446c17f05c2 0x10544ac405b8122))) (q (q (w 0x23d622b88bd8952 0x16ae19c833d0b55 0xce42d585a70a35 0x21a417186d88a37) (w 0x240e1b982d490d3 0x244e1fb83ef0b51 0x19b2419c2df1065 0x104c26643a7874e)) (q (w 0xf0c1e2836f0da6 0xcf41d7827d10ae 0x1d540db835a8827 0x16bc1fd82fb06da) (w 0xebc4eb84df07ce 0xfee1df85b904fa 0x13360dd819d0b29 0xbf40ce82310471)))) (q (q (q (w 0x1b4c28c8119111e 0x275c1e084df064e 0xcf4251841307f6 0x15941d788570672) (w 0x5fc13e85690baa 0xf9c16785ae8463 0x2fc0c082348473 0x128c2b284128947)) (q (w 0xc2c1a688288827 0xa4c1fd82610782 0x128c2b483af0462 0x8c607a80f70826) (w 0xb8416d888f0999 0xd821fdc27d052a 0x15e448985310bea 0x215c1fd82930462))) (q (q (w 0x157c2b483af04fa 0x3dc20984a30aca 0x8c647c833901ea 0xf5c118847b0d7d) (w 0xfee375895d075e 0xfec01183a70781 0x1bac1eb82310d7e 0x215c28d4231875e)) (q (w 0xfac4bc829105b6 0xd2419381c10812 0xebc1eb88f9069a 0xd3647986d08523) (w 0x259432486d90f8a 0xa441e083c507d2 0xce4375804511f2 0x25e2148c3af07ae))))) (q (q (q (q (w 0xd261a4840d0612 0x2594324834d0db1 0xebc1f48349078a 0xd2619c804511f2) (w 0xd241a6c9750781 0xa5a1a4c3af04c2 0x1b4c140851b1036 0x25941e283af0b56)) (q (w 0xebc1f583f10c92 0xd2414842818672 0xa461d786eb07ae 0xf5c14883f30699) (w 0x19d2148c231075e 0x272a1a4c67911e6 0x169c20384df059e 0xce41ad851b0b56))) (q (q (w 0x6f41eb82af10ae 0x1bac23d801b0042 0xfac4ae88f9075e 0xefc11883f307e2) (w 0x220a118c2910d7e 0x1b02118c2310522 0xcfc36942918aa2 0xbc10d42af864e)) (q (w 0x86e07a83da805f 0x13ec20a84a913c9 0xe9e274841e859f 0x21521f8c457083d) (w 0x125c0cc43fb81ea 0x11ee13084bc8827 0x80a1f8c41507e1 0x14c260420380a6)))) (q (q (q (w 0x133602987728983 0x1d7228cc0530f69 0x14c178451b80a6 0x2e029800a85e3) (w 0x52008c0530021 0x14c249401580a6 0x16ae029896c8927 0x147a2d7c05312a1)) (q (w 0x14c3d1451f80a6 0x175643586d880a7 0x17422fac20f0309 0x2c2f5464981f6) (w 0x1b4e15881ba8d7f 0x165a3aec1610621 0x542e8477385fa 0x1ed613e89848f47))) (q (q (w 0x1194467481b92ca 0x4435f4829831e 0x5d415346bf802a 0x25fc4e1485582f2) (w 0x2c00a85c090d7 0x233e18082029107 0x21aa40dc3af1035 0xb8c3da80b704fa)) (q (w 0x135c262842690d7 0x24e6298852f08fe 0x14c24a6c0830071 0x135c14a495185c6) (w 0x24ae22d892a92b3 0x1e8e00580110f45 0xa544e182070615 0xb6c170859692db)))))) (q (q (q (q (q (w 0x182c05e866c92eb 0x25e64ac852e92ef 0x2616232848b084d 0x23da4c9c33f07b5) (w 0x2f433a499b85e6 0xc0426649ad8c26 0x264e07b89929367 0x1d7a4ebc16312e5)) (q (w 0xb7418649e18036 0x27960c7892a93c7 0x2723a6c3e10e99 0x3542ef49e78126) (w 0x9c410149ef8192 0x4a41014a0984d6 0x13340a2813f010e 0x283e2c18182941b))) (q (q (w 0xd32508c07708d9 0x72c1e14a15875e 0x27844ec41cb875e 0xabc39d49d9877e) (w 0xfcc30b884113b2 0x180c0e583e907d6 0x1bac07b80f511f2 0x72e1d783d712ba)) (q (w 0x2854140c3f30501 0x1bac07b83d70396 0x26620e5c3af11f2 0xd341eb484182c6) (w 0x210433c434d875e 0x17024ccc0e90cc6 0x268c2f380830022 0x51424a865f024e)))) (q (q (q (w 0x35c29f8551027e 0x19340b1873105e6 0x13f442049d98a3a 0x287e15783c4942b) (w 0x26644ec8a150691 0xfa411883f309fa 0x72c37580e9069a 0x24c3934999877a)) (q (w 0x4fc266854913b3 0x2784060454982c6 0xf5c02288f9077e 0x3fc1a680f5075e) (w 0x23e44cc8a1f0dd6 0x3d41f583af07ae 0x3060e586eb069a 0xf5c37580450501))) (q (q (w 0x23e41a680c1075e 0x72e10c85408183 0x304140c95d0c15 0xef44208656869b) (w 0x1bac074823109fa 0x278609385ea9333 0x266606089990699 0x19b250ac68107ad)) (q (w 0x27ba4ccc0c11332 0x13f41de89731422 0x1b0424e892c9423 0x1aec2f8895b087a) (w 0xcf40ee807f039a 0xef405883e1023e 0xcdc118865709fa 0x15a438c41cd82c6))))) (q (q (q (q (w 0xabc012833d07ce 0x7341e183c5046a 0x9f407a81631422 0x1bac07483d7008a) (w 0xebc3418657069a 0x3064cc80c10462 0x1d520e6c9130781 0x776252898f05fa)) (q (w 0x12ea157c0111105 0x954187434d8942 0x20bc10143e785fa 0x8bc0d3443d899a) (w 0x19d438989d08e33 0x20be1b6835a8e27 0xa52441c0b10cf9 0x122c1d34913841e))) (q (q (w 0x12f21d3c8fb08ca 0x8340c1498f841e 0x274614c82971333 0x1b1a1b6c36d06a9) (w 0x11cc238893f13ca 0xc9411880c10cb6 0x284448e83c49423 0x11d41d784df04f6)) (q (w 0x257430782bb08e6 0x8c4060865b0ce2 0x11d41d788f08463 0x30611880c108e6) (w 0x1184118c3470875 0x6c011875e88eb 0x28461d78848923b 0x235a38dc54f0e35)))) (q (q (q (w 0x62c3e34a1f88c2 0x3ec07e8696944b 0x12ae25584389453 0xb5e101878b05ad) (w 0x1b0a3c5c15f0f51 0x1d3451447a98182 0x1d361de884102c6 0x1854420c15d0815)) (q (w 0x3043d483f30e9a 0x219603a88648e9b 0x28ae24584650841 0x209e0c782f3104d) (w 0x1b8417989050555 0x1b0c41380c10c2a 0x241606086e1031e 0x1852517c7c70405))) (q (q (w 0x1b8448280f3104e 0x28ba3a6c0c10e9a 0x8ec1788955107e 0x230a413c1e503d2) (w 0x1742482c461095e 0x126a4aac07d00ee 0x108c517c42106fa 0x28ce233863b1463)) (q (w 0x139c4d484671461 0xaac42182a705de 0x28d63a6818f01ae 0xaaa51bc9ab0841) (w 0x209a51cc0d70a32 0x24623a1c18f0e86 0x1d0c03e80770646 0xef4233818f0c52))))))) (q (q (q (q (q (q (w 0x24c2413ca350e9a 0xd44d5491989f2 0x139c15384230842 0x63c3e5803589c6) (w 0x209c3a683bd08ce 0x209e11382028e9b 0x1d0627b854f0e81 0xaac14381870405)) (q (w 0x2192498c519054a 0xfcc204486584de 0x18ec33a89ab873e 0x1d3433b86790cda) (w 0x119c39f4a358182 0x1d3451a80c10cee 0x12f41c584b88e9b 0x28ee4ae8614946b))) (q (q (w 0x210251ec0c1057a 0x12543284a3f87e6 0x1d3438f8a3c9483 0x146a51ec1b30182) (w 0x25743014a43866a 0x6cc3a680c10e3e 0xa1c101474d947a 0x26a627b89a8947b)) (q (w 0x1c4a522c41502e1 0xbb42668a09095a 0x1c4e25985230c3e 0x1eae17187ab0ec9) (w 0x1922523c0770bad 0xe444e6464981fa 0x1d344b283bf06c2 0xb8c1fb83ef052e)))) (q (q (q (w 0x1b321f7c74d04fa 0xf6c19b88bd067a 0xfde23283af01d2 0x47c03f878b0bf1) (w 0x1b0c1de83e102c6 0xfdc3f280b10182 0x1d4417183f30c2a 0x30437085570d86)) (q (w 0x17444143f78e9a 0x18460b186108ea3 0x1084519821703d1 0x1aec2ef84150322) (w 0x44c50880fd01f6 0x13dc23382c10a1e 0x25dc14b48bd81d2 0xfdc14788bd139b))) (q (q (w 0x22f63a6827d05c6 0x4742f8805d1021 0x24360b189ef121a 0x9f403b8883052d) (w 0x108a508c74d05c6 0x105423a8325038e 0xcf41f786bb0782 0x27bc486811d067e)) (q (w 0x154c36081631422 0x119c1d782c109ee 0xa3c13e88bd139a 0x23e43a682e307ee) (w 0x22f611d81b087df 0x2392486c1e903ca 0x21ac3f249cd8a8e 0xb8c47c83ef07e6))))) (q (q (q (q (w 0xfbe3a681b3075e 0x1b3a1fbc9cd07ed 0xfbe1f783f711be 0x21ba1fbc9fb090d) (w 0x142a435c4670582 0x27ee27b886f88ce 0x287a284c3e30a11 0x21ac30b4a118582)) (q (w 0x13e423a43ef87de 0x9f40be87bc88eb 0xd141a189c88f7b 0x27260d289be868b) (w 0x1b323f4c15f0fd1 0x57c3dd4a1f8dc6 0x1fc3f485f88f77 0x2c437580e9023e))) (q (q (w 0x2742519c0c102c6 0x1cec19485590b06 0x28cc37580f701ea 0x1a541de87a907c2) (w 0x30430a827d0366 0x9a410147a98e9a 0x25743d44a3384de 0xbec17e89be8f53)) (q (w 0x1dce17d877292bb 0x26fe28e8a410a71 0x12f22d2c3990b49 0x133429e4a418612) (w 0x2b409388c49493 0x5d45158642815b 0x132e07b84ca918b 0x211a525c8190d75)))) (q (q (q (w 0xbe44f64a4d8742 0x242c2768418949f 0xd1c45044198556 0x294e10c819894a3) (w 0x104e20f84130845 0x245a21dc0550875 0x2956220817502f6 0x193252bc4af0871)) (q (w 0x1d6252cc67508a2 0x1cac41883e909d2 0x295432147598916 0x266437b4a5588a2) (w 0x14c52b47a58f4a 0x204a4ccc4fb0406 0x8ec264481384da 0x23744714a57848a))) (q (q (w 0x20c246ec463082a 0x122c27084e312c2 0x13324b0c4630aaa 0x122c28e87251156) (w 0x257c109842094b7 0x297609387268427 0x1722467c2ff119d 0x18dc52d45c988c6)) (q (w 0x107c208843294b7 0x122c1d781a10ede 0x113419e846307d2 0x190446e855514b6) (w 0x10461de89610916 0x10443208405055d 0x86401b87388823 0x10544af841f0842)))))) (q (q (q (q (q (w 0x48239cc48b08ae 0x3a40b189bf026e 0xb1437b83db0c2a 0x1b3419e890105b2) (w 0xf8433b83af0e72 0x4de2a88411077a 0x4ea208c45711b5 0x12c43e942238446)) (q (w 0x1ce61ca840c8963 0x5ca3b7c56512e9 0x57443f4173892a 0x14740b9889a91b7) (w 0x24060038a5091bb 0xe7c229893511c9 0x225c4d987d2926b 0x127446f84f70c6e))) (q (q (w 0x24d425e84bb08fe 0x2374229839f04c2 0x23760b982ae912f 0x1b8c32c495f8a3a) (w 0x225e44b895e92c3 0x225c28e8173138d 0x125c0e587c6912f 0x15944ba86268397)) (q (w 0x1f1e22989c48c4f 0x153c44b495f84c2 0x12744e24897826e 0x131e24f84c69367) (w 0xa524dfc089070d 0x1eec2fc4a5b82fe 0x26e44ba807305fa 0x3d409081230aca)))) (q (q (q (w 0x264c375832901d2 0x1a5436a83af0e76 0xb140b183bd07c2 0x4dc36e88db0c2a) (w 0x1b0c44b86770cc2 0x1eb433b4137912e 0x6fa09bc137112e 0x9c09d47bb80c6)) (q (w 0x48409280ad1452 0xef420a83e102c6 0x4dc05e86150162 0xb1427d851d0cee) (w 0x9c0a449b9912e 0x48409285351452 0xef41f081630d66 0x2c44dc8647099a))) (q (q (w 0x4dc16280bd0c2a 0x275a013c8970cee 0xb141ed853581d2 0xef401386cd067a) (w 0x2f430a80b1075e 0x9e44b8677026e 0x25604a824b13d5 0x8e2125c0d912a5)) (q (w 0x11443e242398a4e 0x1f160bd88c48a4f 0xb5a462c44b13f1 0x215449842d78a32) (w 0xc5e18b834490ab 0x131a1a2c46311d1 0x90c04a44c788e2 0x90e2a88712812b))))) (q (q (q (q (w 0x394155840311b1 0x594432471385e6 0x90e179824290cb 0xd1642684e30689) (w 0x153c28e88a30e11 0xbfc2494709912e 0x114c22686ca8927 0x14262a78508909b)) (q (w 0x1c2439f83bd0582 0x43a384c70908ce 0x28ea39fc15900d6 0x13a429f48978e12) (w 0x1254322841e9147 0x266417686510c8b 0x105427d8a25015a 0x236628e81630c8e))) (q (q (w 0x1b7244ac89511e5 0x23643668895088a 0x1ea42208897077a 0x178a09bc709026e) (w 0x154428e86b30926 0x191c1d78a1f0927 0x1c2436e8709026e 0x23a622381ba912f)) (q (w 0x1a5c38580890ca1 0x35c08f807300f2 0x55c0af85f905e6 0x3a41de83e10efe) (w 0x1b0c498c0f30c2a 0x1bac44b81370e12 0x2664175889e826f 0x225e0c082988e13)))) (q (q (q (w 0x210244fc1a10f21 0x153c28e873107d2 0x153c28e817312d2 0xbcc20c4731804e) (w 0x2c439882bf0a16 0x153c27b8027026e 0x1b7449886ea8833 0x106601384190c3a)) (q (w 0x292a285c0f307b1 0x9c14082bf0dc6 0x1064361854f075e 0xa0627b8720804f) (w 0xef4284441987c6 0x153c4354509804e 0x142601385090e43 0x166229ac3bd0a69))) (q (q (w 0x2252398c25d04aa 0x110446c486b8a12 0x1b7422286cd077a 0x185401387a910d6) (w 0x142409b8677017a 0x23640c7870891b3 0x11143668415144a 0x4dc058886b0dba)) (q (w 0x9c3d484410c8e 0x112c32f40278a12 0x114436041378886 0x115446a44438cae) (w 0x1c2652a861a8a13 0x30422082130d09 0x154420a848b004e 0x23ec27084aa8427)))))))) (q (q (q (q (q (q (q (w 0xf0417883e914ae 0x105420f83250eb2 0xebc10985510916 0x9c06087090882) (w 0x142401380c10e2a 0x23ca109c0270182 0xebc1e082f187d2 0x1c9416c87688d0b)) (q (w 0xc944c2817d0aa2 0x1a1624582130d0a 0x1a142a882430e49 0x2112121c2130916) (w 0x1a160bb817b0952 0x4400a800b0645 0x8d432e86028e13 0x1cec192892b02fa))) (q (q (w 0x197422789ac8cbb 0x9c12182130182 0x1c564b580c08cbb 0x197601382430cba) (w 0xc9410984791255 0x113c33a47258e76 0x30412187250eb3 0x191444d4725804e)) (q (w 0x26640b180ad05da 0x28941de864309f6 0x23c4289844f082a 0x11041d7881b0636) (w 0x90c47c82130182 0x1c94214865d004e 0x30412187588637 0x3044b5831b004e)))) (q (q (q (w 0xb5a18dc243004e 0x113c321899903fa 0x90c18d8415144a 0x9c06084410426) (w 0x9e12180270e2a 0x26ca109c3b90fd9 0xee439b424388a6 0x199c383431b81a2)) (q (w 0x6042b245138a3a 0x125419684248c8b 0x83c10384bc8cbb 0x8f611e82028ccf) (w 0x25d4094808b104d 0x38c2b2813f028a 0x6443f0408b8032 0xc243b04715882a))) (q (q (w 0x9fc14b472585b2 0x42418287ac8eb3 0x1d86079827d056a 0x1d8407988ef0cd9) (w 0xedc42b81f08ec3 0xb2c0d3858f0b1a 0x8bc00e8a21041a 0x277415b89450f5a)) (q (w 0x3cc47c827d046a 0xa6c1038310834f 0x1c943bf420d85c2 0x184c22782cb873e) (w 0x182c28e853d0aa2 0x181c16c84030c2a 0x1d8430187ad004e 0xadc02383dc8f53))))) (q (q (q (q (w 0x100c52447ed81ee 0x17fc413c6b31037 0x153c28e80270c0e 0x7023b0c7610f52) (w 0x5418e47a984be 0xcb41b3c3670022 0x1a4c1ab48458666 0x215e030810c8d27)) (q (w 0x51404181270b89 0xf94405413f827e 0x202e03784530ebe 0x215a435c36b06ad) (w 0x5fc08c40f181e2 0x14a629481c08233 0x46647c827d0231 0x163c3da833f0d25))) (q (q (w 0x41c18282950232 0x23e405980b90162 0xbec13e80f3056e 0x163a349c9dd05fa) (w 0xadc08682fd00de 0xeb442bc99313ba 0xf9422787370d26 0x10a420186c30d7a)) (q (w 0x1d8405980b90162 0x1b0447c827d01e6 0x209a349c0270d3e 0x100c47948278a3a) (w 0x2366319882691ab 0x1c062f182f90e01 0x8bc3b746938d26 0xa4c0e081bb00be)))) (q (q (q (w 0x3cc13e885680bf 0xeb405980b902ba 0x23e405883e50e6e 0x1dbe17e858e8e6f) (w 0x9a404983010499 0x59450684af0356 0x1a4c2148736849b 0x98429447378ec2)) (q (w 0xc3c02f83108a53 0x2cc05c815d04c2 0x574086405f88a2 0x163a42bc0f31442) (w 0xadc117885700be 0x1a9c079827d13ba 0x1cdc33d86a30d52 0x2cc05c8429004e))) (q (q (w 0x17e38086930ec2 0x114c037815d0a51 0x5ec32184750c36 0x2364413800f02ee) (w 0x1a1441345298a9e 0x14a62a7852908ba 0x206c029800f08e9 0x239446b84af0586)) (q (w 0xbb4289841508b2 0x14742a784030a7a 0x17c294876080a7 0x1334316894e85db) (w 0xbb42a7862b0d66 0x1afa02fc05f004e 0x22ac2d582ed87fe 0x147430f85510bc6)))))) (q (q (q (q (q (w 0x9342f4452989f6 0x113c40589a30c9a 0x19d430f866d0a3a 0x2c433b84030a52) (w 0x17c01386690ec2 0x1c4424a86be8a53 0x14a427e82ed0a46 0x14a6013805f0cd2)) (q (w 0x30a29ec3b507b1 0x18b647c85590ae2 0x1a1631680210529 0x2832349c3b71415) (w 0x2a431646b382ca 0x1c46201824c8e03 0xf94201884507a9 0x1d8405880270c0e))) (q (q (w 0x9c30380530a52 0x3742ef40538a52 0x24404f40cd819a 0x1cde07b88628a53) (w 0x1a1613e86850f59 0x18b23b0c2c11231 0x118c457480b905a 0x218e19b88f490af)) (q (w 0xf5a38bc0930e2d 0x105c1ea48d789b2 0x23c617f828c91b3 0x24ae28e83010b55) (w 0xe9a498c2c10a19 0xffc4e343a7908a 0xcf43ef4953874e 0x13a448f49ad8342)))) (q (q (q (w 0x23ec30c872b0c82 0x43230cc4630916 0x1b43d4472b81e6 0xb4e16981548f53) (w 0x250a136c26d0405 0x209c32c839f067a 0x186c32f860101b2 0x6844b1862c923f)) (q (w 0x1b5c13e873713ea 0x18b24d9c1a10f5a 0x191414a49b98d26 0x1dcc349827d0fda) (w 0x1b2c09b89b28c8b 0x9c39e88270cea 0x235416c865f0c86 0x247a4f5c77f026f))) (q (q (w 0x296a48fc5090806 0x214447c864504fa 0x191613084510616 0x187c41388050cdd) (w 0x1cf416c84510c8a 0x23544f5815d123e 0xf4a09bc639026e 0x26cc35d464581be)) (q (w 0x12e417c849d13fa 0x11fc39e866d0616 0xb6422180270e0e 0x235436082610a3a) (w 0x18e420181370cae 0xc3412e8772826f 0x26ec1fe425d8622 0x18e6039811c8887))))) (q (q (q (q (w 0x130a383c06501d9 0x1f52261c3190d26 0x149c368406580ca 0x109c20a846a904f) (w 0xc9423f817d084a 0x1b442384bd0382 0x15642cf426384c6 0x129c0d685d6908f)) (q (w 0x7f404a8127102e 0x13ec359854903e6 0xcdc36580e9082a 0xed41eb86e307b2) (w 0xe841c789bd0bee 0x102c20689b1071a 0x190c47c80270a46 0x154406c84030da2))) (q (q (w 0x142a04ac77f026e 0x184c1c789bd076a 0x9c29185510da2 0xc644d88095026e) (w 0x2563bf840d0816 0x249218cc551026d 0x21143f783d300f2 0x105440b81ad0476)) (q (w 0x250c19b833d0cb2 0x24c18c865f073e 0x36435981f303fa 0x57c30d85e70806) (w 0x18c2ac44a7812a 0xf5c1ac801f076e 0xff419c89cf0b66 0x8ec3f744438886)))) (q (q (q (w 0xd6c20a881700ba 0xcdc41a836f0d96 0x190c20489430886 0x7f40f980d90da2) (w 0x12544df450b8126 0x100c1c688451136 0x49c03c85d69137 0x6b411d85490fde)) (q (w 0xf6420a881701d2 0xcdc41a83b50d96 0x24c44d89430a16 0x36435981f303fa) (w 0xc6432185f70806 0x57c09b80270a46 0x142e253809511f2 0x16f4481820f0da5))) (q (q (w 0xf6437184a50b9a 0xc2c1af83b5046e 0xfa41b987250886 0xe7c4e2840908f6) (w 0x98447c80270a46 0x142c293835f8a3a 0x184a221c095094e 0x1804307855106be)) (q (w 0x2540ae81370886 0x21240d0881c812b 0xc64284435f867a 0x11c42dd4095812a) (w 0x68c26c83b5127e 0x270a221ca1d0dc6 0x9f414a8311040e 0x110e1c78442894f))))))) (q (q (q (q (q (q (w 0x142e06c898d1419 0x102a293c91d0c59 0x142c2fb42f185e2 0xfa43e2816305e2) (w 0x102c3bf838d0742 0x1b2a178c095081a 0x226c1268943067a 0x1f142fb840301b2)) (q (w 0xfa428e87248a17 0xe7c29384090f5a 0x9c13e87ed0a16 0x25446a869301fe) (w 0x19d2285c2f102be 0x93434045279336 0x250c4cd861f0bd2 0x149c1cf840907d2))) (q (q (w 0x23540af850b0e6a 0x93604a802705e2 0x16720eac0f503a9 0x22fa178c46f08e2) (w 0xc42285c5930466 0xfa416c840f12fa 0x23cc2a885279062 0x254232848b0a3a)) (q (w 0xd5400f83148a93 0xbec0f8459d86b2 0xe8444d85f68b7b 0x86e1db821a8da7) (w 0x1c9619e81cf0c5a 0x1c42b6821b0ab9 0x73c1aa8359003e 0x60a10dc8f9067a)))) (q (q (q (w 0xcf43cc456d8042 0x2e405985688f8b 0x217437f83d48fdf 0x20761f280e50806) (w 0x10ac216876d0971 0xff41da83d709be 0x16dc23f86130472 0x25d4373888b0b32)) (q (w 0x129c16c82db05c2 0x148c349840b1362 0x23e404a81b3004e 0x22d40e7860f0a3a) (w 0x14c201827d0c1a 0x5aa11cc24d051e 0x103420583d9076a 0x2cc51085590b66))) (q (q (w 0x3cc477810d0172 0x23e401385230472 0xe5c1cf844282d7 0x2540d988f90436) (w 0x5ac0ae860d02be 0x5ae126828f00a6 0x180c11cc2f31039 0x93404a84fd07fb)) (q (w 0x14c340442b82d6 0x31c1db823907b6 0x23bc0868a210036 0x13f4013842b01e6) (w 0x5ac12688f9012a 0x8e40ae83fc8473 0x93404a84fd02d6 0x122c29388f282d7))))) (q (q (q (q (w 0x113c36942398a3a 0x10f2126c40d02d6 0xff606c81630806 0x1d0a126c5490499) (w 0x184c15d8629148e 0x13d2215c441089e 0x266417582870dfe 0x17da175c51d09f6)) (q (w 0x36422786430e22 0x2354126896b02be 0x10aa216c09502d6 0x25ac21680530e2a) (w 0x25412688d502ba 0x183204ac16b0882 0x195a0b5c15d0892 0x142404a86bb100a))) (q (q (w 0x75445b424d8632 0xbec3b985950aca 0x10ae1db89488633 0x1c92216c55112a5) (w 0x1eb414a84438042 0x26342f844a784fa 0x12f4347843d071a 0xc0c373847f092e)) (q (w 0x58c20184a705b2 0x182c06c8633004e 0x2622181c51d012a 0x23c21e807f0756) (w 0x22c0a28495092e 0xb640b184030dce 0x3641fd81cf12da 0x18cc35e81b304fa)))) (q (q (q (w 0x1b0428e8303012a 0x25421688f90c16 0x254216896b049a 0xac421a408b849a) (w 0x19744e3408f901e 0x37c15d88430607 0x22c305866d031e 0x1aec3e28095049a)) (q (w 0x1cdc405408b812a 0x3fc013869304fa 0x8d40be8302849b 0x2540458415049a) (w 0xc0e03988ac849b 0x932216c32d07a5 0x19b409b829104c2 0x25432b845500a6))) (q (q (w 0x107415441378116 0x1b9c24a89c6849b 0x25409b82f30a3a 0x25431983fc826f) (w 0x18cc029899903fa 0x105422d8a25012a 0xbac4f242918116 0x4dc22d8a250522)) (q (w 0x22c20a80950c66 0x65c19984248117 0x1b441cf82f0812b 0xa461cf84b6826f) (w 0xb64175c15f0ffd 0x11cc23881ea85e3 0xff60ce8a0483d7 0x121a20ec0210155)))))) (q (q (q (q (q (w 0x235c45d443d86e2 0xff43f882b688e7 0x125e13e80b30172 0x44c3938049012d) (w 0x10e43bb84368093 0x19a4013866a812f 0x22c01385c4894f 0x24007862f09bf)) (q (w 0x9c4a745278026 0x6c08445499122 0x95c44e45b3821a 0x197628e853e8b6f) (w 0x16647a8059059d 0x2442368c2e714b5 0xfb41b046d389e6 0x98e1d182628dff))) (q (q (w 0xb562cc85cb05a9 0x108a1d1c54f1421 0xb4376471188b2 0x9c045869e805b) (w 0x19ac04584a68ddb 0x1d0e23188fe8e4b 0x784486807f04f1 0x5dc0ba800f03ea)) (q (w 0x28c20fdc46703f6 0x5d40fa852308b2 0xf7c457427982f6 0x10841be8009066a) (w 0x5ec0ba84630846 0xb040fd476d8c8e 0x13dc2a784b083f7 0x6842238a1c8963)))) (q (q (q (w 0x17fc317876d0c86 0x1ddc0fd861a8eef 0x191c2ff84290eda 0xf7c22c828083f7) (w 0x9e432580270b8a 0x18bc3b681fb0c6e 0x2400985ff0c8e 0x122c20841fb801e)) (q (w 0x5dc007823084f3 0x1db627d864782f6 0x1cd415447778c6e 0x5e416c82e30c3e) (w 0xdbc1b647ff82ea 0xd1c27d843e86db 0x3c31b817b02ee 0x11fc4228424887f))) (q (q (w 0x116c2e082610972 0x5d400780090026 0x12a4321844102f6 0x18bc06085c5093a) (w 0x4c3bb8441087e 0x10fe31b800f0012 0x12e60bd81750841 0x12cc49f850b0865)) (q (w 0x134c28a836d1176 0x14b429883550936 0x108c23f8325065a 0x5ec0ba81f50972) (w 0x171419e863d0c4a 0x192c22480c10ffe 0x24009800f09be 0x14b426a83d683eb))))) (q (q (q (q (w 0x3c26f864b067a 0x17021b6c0090026 0x12d42eb84650342 0x1094192835503ea) (w 0x5d43ff836d08fe 0x112419e80c102f6 0x7ec26f864b087e 0x4c00780090bfe)) (q (w 0xdb646b842e83eb 0x234a25ac33d0892 0x112419e84b503ea 0xd520fac1fb087e) (w 0x18820fdc8bb0676 0x122c212443f8a3a 0x241a25ac17b02ea 0x2fc0fc44df880a))) (q (q (w 0x11da0fcc27d016e 0x7d42ec4477816e 0x7d600780090026 0x5ee0bd81751011) (w 0x1702285c7d903e9 0x116432345ff935a 0x187a310c63709f2 0xe0421246259166)) (q (w 0x2f44a5861e8c6f 0x18f60ba81790162 0x5e416c82e30c49 0x142c319462582ea) (w 0x191e07f82c68a17 0xc7419184b30a35 0x1ffe4f285c08eef 0x208a404c4591141)))) (q (q (q (w 0xfa4443480b8162 0x114c3ff85da901f 0x1ffe285831d088a 0x119c28583630eed) (w 0x171415e87130eef 0x22443ff828f0e9a 0x20223ffc50b06c6 0xc8c2ff85db09f2)) (q (w 0x265c2ee87ff063e 0xd8c448831d0642 0xc8c40445ff8a16 0x142c3ff831f103b) (w 0x1e5c2ee47ff89f2 0x1ffc46f85da9047 0xd8c2ff85c51122 0x237c44845ff8a16))) (q (q (w 0x146a3ffc50b06c6 0x12cc3ff85db08b2 0x2244013831d0646 0x17723ffc50b06c6) (w 0x13dc2a789310f82 0x1ffc2e28777073e 0x1dde2858363138e 0xcf441183df13bd)) (q (w 0x148c28d84590bb6 0xc8418e83230966 0x1ddc2e08891138e 0x142c1b187ff0b8a) (w 0x12c40fe828c8f83 0x104c27a845911e2 0x13dc3e085d10a3a 0xc8c25985ff0eee)))))))))) (q (q (q (w 0x104e2858321063a 0x271c1f285b50799 0x3042e28321063a 0x142c1b18891089e) (w 0xf362ee84130d2e 0x1de41f4824b07a5 0x3042e28321063a 0x142c1b18891089e)) (q (w 0x271c1e684130d2e 0x29021e6c50b06c6 0x114c36e44138a4a 0x32c06d85d88963) (w 0x1e403985d88a4b 0x1dc03e85d88b6b 0x1dde059855c8bff 0xf3c1ea89210e05))) (q (w 0x13b429982a48e07 0x14ce037872a89db 0x1f06231848d083d 0x284a3ffc26111d1) (w 0x119c3fb482384c2 0x96e12d8772910f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,1671301),(8,1671303),(10,1671315),(11,657604719426961424),(19,16979255381),(20,846777897163235461),(22,5111761502976492949626276965326981),(23,98967322140813),(26,9113736524086650511524),(36,65591236260552650184065161),(39,1630345),(41,1139537711398584407),(43,1630359),(44,16175128711),(45,7305658333200229924999),(47,76473081297118850762317849),(50,238713322386694149),(69,139102516093015),(71,4058752127208035762239),(74,1062973771169046661),(75,74357719601440902301991080),(85,32038674249289998237212676),(86,9224480046622151442587),(96,66527433515093),(99,25389877416323669033009156),(102,959350843269759072),(118,15089828501747556081668),(120,47830903496711),(130,508963389251969049),(140,2150150837085292667578302660231172),(150,1319612968828518444),(155,131948576833633),(159,544757697290703325330637111380),(164,120956413706380),(165,468430990793490473),(166,68725987041312),(168,68725986926624),(173,6509764625),(181,8486186887577254764577),(182,136905372786872),(183,6678482547142590365841),(184,136905372786914),(185,140754468946125),(189,15570935971),(193,1315075283132653572),(194,1315079681447600132),(198,279256165802909733),(204,810742502202318980),(211,3763527633344072458260),(215,95668787273862),(216,126455515504774),(218,34088887427113),(229,9445872504003532390573),(230,980486293956976729561779175490),(231,57181517570055),(232,468430992672546863),(234,1787976885251268612),(237,468400752277356569),(238,1648378493358686261),(245,544994385696464934),(247,53330340872217),(248,1769972931565568044),(250,1335320),(252,212951378866001688197838577670),(253,468430992672677956),(255,563003284902903825),(256,563017030140862524),(257,102266259734690),(262,29140078297108),(265,959364587232329875),(269,31435871731116693440888848),(273,8744603462786767601812),(280,9076843046387410321542),(282,3557064724),(284,9445872508951736360992),(286,860289795288826018),(289,1076422439858470953),(291,7047444454062500708488),(293,84122639843412),(294,8744644003431160627348),(301,1819512527802212369),(302,1819516378978680864),(305,74962256009929256201429009),(307,950362887616102533),(310,8892168410377017901201),(315,17614360195764928003663795611616092181),(316,139104396042404),(320,139104932921560),(326,102266662445202),(328,508967238281003105),(343,13691584552),(357,76473782453516197484568637),(358,4094124070),(359,16175128742),(361,7010614031154278482062),(362,37480722275684918933962796),(363,99517480665250),(373,53330340814865),(374,1139532216055267380),(376,103910358720529),(385,6493974574008512905351),(393,80273342496835),(394,1459212463857246212),(395,262474421489161483201370275844),(396,17614360247760827874223877889919696900),(397,139102718173331),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(405,1648379043718479918),(410,116561924366468),(418,1139547611097366712),(419,1630342),(420,990890882390425652),(422,4169432591649823129647),(431,468430991934169110),(432,15053020595190753755202),(433,923326993851793540),(434,53330475032593),(435,13691822212),(438,495453140528324678),(461,123315045795675641727172640),(462,1783483730783223852),(465,1139547610425925785),(467,9445872508950932005033),(477,14228807826),(485,8560307183028324827285),(486,80273342496881),(499,7583686688),(503,5111783765341476214898710633160728),(504,132506990731460),(507,33853944816841031409844268),(509,5838979091),(510,262463237744544753136515039236),(520,132506990731428),(521,37783470270963232125984801),(524,1139547610493386904),(526,32038674249289998237212693),(533,5838675987),(534,990909030104408212),(541,74357498236005667501695111),(542,1639371844329447468),(543,16980517052),(545,31435871731118892262817813),(566,74961223064344564316946568),(569,3837386685927398170694),(570,9187519004477435986054),(571,14647097636781151133702),(572,11073396756),(573,508966138500743209),(574,508963939007438885),(579,1639371844329504812),(580,468412297619251205),(583,1085495068713197741),(584,1153060609002741965),(585,1139543212379512994),(587,8052379075887457743594241323638805),(589,1135039063399170220),(593,46732801286149),(594,1648378493358686254),(595,139102449467444),(597,74357830281905344559308966),(600,1117024657037140009),(602,139104395755683),(604,15839592611),(608,77682782190773638266167432),(609,224855966539780),(610,90713736257586),(611,279808000370424893023302664236),(613,56630687973383),(614,139100905914530),(615,9445818464106941358256),(623,139104999809212),(630,9482766002593493065876),(639,68725987041360),(641,17614096554156082120614521895129235460),(644,131952670613609),(645,1335409),(646,9445854497300731592857),(649,140754468700333),(652,103915996954786),(653,9298240004618700030148),(655,9335115471767049961634),(658,815235655193903190),(659,16979878009),(660,7674566190327542120583),(665,47831507533849),(666,9150413807013946105879),(670,6107619350),(673,1157556511042060466),(674,84122774044768),(676,16980279500),(684,1751936540138848260),(685,47833453936665),(686,1769950938648330244),(687,1787965337157812228),(688,8560307153885360521301),(689,1751958533056086060),(690,1823994134176776196),(691,3318039),(692,1842008532686258180),(693,959366236499771539),(694,1315075283132653589),(695,3350793),(698,3318037),(699,25994340200031293565616132),(700,68725584339004),(701,68726724984891),(704,3318049),(706,3252517),(708,3350821),(709,3186983),(711,252559716987521837668862312452),(712,14352044320389790793794),(713,14499618272979467206722),(714,1783483730447679532),(715,1819512527466643500),(716,1842030525603495980),(717,9261310487124506099878),(718,11953958580309893677126),(720,3252549),(722,2515298597341762042045660530327618),(723,14942340130748496445506),(724,14610298737421724516418),(725,77380587633858430155210914),(726,138554573168781),(727,1085467027878199441),(728,468418346275381273),(729,17593863946245),(730,689131017068421206),(731,68722496970784),(733,277332120402534598015944507438),(734,1769972931901112364),(735,80273342496875),(736,756685010740740136),(738,954843394345042004),(740,1139547611097366716),(744,1134987379439861884),(746,16912310364),(747,1080944183911415920),(748,80273342496854),(749,1035908187637710950),(750,684627416702812184),(751,80273342496864),(753,139104396042430),(754,62126970707985),(757,810728206269186100),(762,1315111018065862660),(766,139104932790456),(767,761192459464155222),(770,54429382639636),(776,828755250437603461),(780,9445872513350387859624),(782,16980517045),(784,16711442534),(785,2150098844208105591415719610859524),(786,117108928127037),(787,2150098842092227130141894210797572),(788,99517144965267),(790,3099161102320341663748),(792,68727060406304),(794,136905372795064),(795,1017935025579524260),(796,55616491349509745386070151),(797,16712081592),(798,1139500321626857493),(799,88255421988844984502124548),(800,9335174030110164943016),(802,8117526774614708363417),(803,136351858360345),(804,1134991228871409788),(808,16644669560),(814,139104060407996),(819,508963937866588197),(825,8389484597),(830,828746454143238280),(832,1035926876180766772),(834,3099323249499515797510),(836,46734747271173),(837,53332488618009),(838,7859141737249454235781),(839,544997684566949905),(841,712723),(843,1116972980930379896),(845,62128917282841),(850,47834460495897),(857,9335043388883439091857),(863,13691682868),(868,5922721114836959459402475278508036),(872,562979093835259945),(873,972894631259168916),(875,468396903785209861),(877,127558852591782),(881,6912925778),(882,56630687973455),(883,1139548160517644476),(884,382835107532316694),(885,5839167510),(886,139096341872727),(887,779213455983067284),(888,14563868757),(889,108313439240333),(890,382838957635182617),(891,46733271146521),(892,468430990793293846),(893,6912925718),(894,47830903496724),(895,1010196854899879905402200621122),(896,3099161103420054618116),(897,77380587629354832205881492),(898,4161183766),(899,123615875086324775648419849),(900,1859788),(901,846776246486589580),(902,954847243776589908),(903,139104932954332),(904,1121523315976470692),(905,139102516609205),(906,1044962121438535813),(907,8892186424225972928657),(908,10847144917140509089798),(909,139104932823228),(910,5839167558),(911,833250051756556328),(912,139104932405401),(913,1139543212446990532),(914,139100301500468),(915,855768601864618126),(916,5132068656567198261872026636910624),(917,47830903496712),(918,262470492037476332793191841836),(919,959370087072440467),(920,1842034377115516977),(921,972861642084851847),(922,84122639433780),(923,47832111587335),(924,53331615809553),(925,47834460618772),(926,140754468642997),(927,1677885457),(928,1139547610493132969),(929,75264524619575474135564420),(930,84122774044758),(931,10805018672),(932,131956966441169),(933,9187433413538822389784),(934,761165517469425716),(935,81919790981188),(936,828746454142197769),(937,1630375),(938,4161183782),(939,2150190453584290749503065928286212),(940,32989308690452),(941,262470492258846274375257702404),(942,10625756965009499553808),(943,508963939007627272),(944,1121523315305160857),(945,3837233538248413872133),(946,68727664902197),(947,11207589910),(948,4026966052),(949,11990861078954968186946),(950,15571148963),(951,252559717614711136174987067396),(952,1139538264241840292),(953,222108462866476),(954,8389042212),(955,118779396986059571631013892),(956,7584096348),(957,70126036348732513171324936),(958,9445854497302006890648),(959,7584096288),(960,62126433837088),(961,62128917282848),(962,53330475188249),(963,563003283896442905),(964,68723637919776),(965,6510313489),(966,68723033899040),(967,508963935249285128),(968,62125158744072),(969,62125158744089),(970,508960088904769544),(971,508960088904769561),(972,5839044633),(973,3557081110),(974,68727664943149),(975,68725181423641),(976,277331515939624790701357154348),(977,16913105020),(978,10773281374154447331332),(979,60480119693399),(980,57177356402705),(981,68726724927508),(982,4026966036),(983,8389042196),(984,508963939007643716),(985,563009333223923732),(986,47834259169287),(987,563000536661000252),(988,936845489248239752),(989,468400752277372935),(990,90715413979161),(991,6493974575108024533128),(992,1121528813534683332),(993,1139548159443697837),(994,6912925721),(995,508967237542346793),(996,436895898602676292),(997,9187586561773267255448),(998,4612122915425703338009),(999,68725986992160),(1000,17593863831559),(1001,1153060609338491070),(1002,238708374114467845),(1003,972894631594008597),(1004,7584096281),(1005,56628204609558),(1006,47833453740054),(1007,47833453740057),(1008,1044959372659425413),(1009,7674638263316085088398),(1010,563000534983155732),(1011,10133848102),(1012,794641),(1013,990910679572709509),(1014,5838880775),(1015,15089733919008555704326),(1016,1787965337627713540),(1017,9187586561773334364313),(1018,855771900198150286),(1019,9187586561773334241433),(1020,6789122479188066099209),(1021,1135011022027194523),(1022,11208360079),(1023,508963385493471268),(1024,9187586561773535666329),(1025,828761849185075333),(1026,57181517570089),(1027,1044959372122824868),(1028,75264709109550703250309254),(1029,972894630654484501),(1030,7822234720708013883476),(1031,959382182505652317),(1032,508963937195270152),(1033,8892267488468502978696),(1034,8117414164280642797713),(1035,69823804902881143901438114),(1036,140754200355000),(1037,9445872513898264248482),(1038,616568497025313243742816223364),(1039,65288783476258500376731781),(1040,9076870067985173766183),(1041,563012079989465129),(1042,136904701575352),(1043,131949516382249),(1044,8892213450222186340500),(1045,9076843046387409543207),(1046,468400752277233669),(1047,468425493705162760),(1048,1153060609606951100),(1049,68723436593188),(1050,131948912369735),(1051,9076843046387410083975),(1052,7969952822025031950489),(1053,1153056760510832830),(1054,9445804949457486725286),(1055,1022420481855627428),(1056,6510313497),(1057,1022418282630906004),(1058,1745093),(1059,1463706163987136516),(1060,56630687973398),(1061,6494006103054195196039),(1062,131956831232041),(1063,7969952822021810364549),(1064,62129588469808),(1065,9335174032860353331369),(1066,828761848916811924),(1067,16712081624),(1068,468430992672219143),(1069,468430992672604201),(1070,1139529467276443829),(1071,47831507476500),(1072,8117540287063797440645),(1073,16175128647),(1074,95119098388615),(1075,22542136057878),(1076,16912310325),(1077,468418896635412488),(1078,68725651243067),(1079,1153058410314793129),(1080,4169428084752130580505),(1081,68725651152941),(1082,8389361723),(1083,382828510462550021),(1084,168797668150216573936684183442075429158916),(1085,468427692862652424),(1086,108312969494662),(1087,22542136057876),(1088,468427692124086289),(1089,828746454143139861),(1090,110016861820450415651160108),(1091,1121531561441042585),(1092,66800715437450194964250757),(1093,139104395952316),(1094,29140078370836),(1095,1819512527466668073),(1096,1671254),(1097,3221610528),(1098,139104865886328),(1099,238718270792957957),(1100,1130504673687797908),(1103,62129319518216),(1104,74357498236005667501834374),(1105,1139540463332327612),(1106,8117490733720645304465),(1107,7674638264415596716172),(1108,8892267488468502978700),(1109,1153058960071073967),(1110,6493974569610130817159),(1111,136905372795096),(1112,13503516604398070734887),(1114,6912622639),(1115,56628204453895),(1116,17614360195764927892965315670062546948),(1118,126455716831366),(1120,1108016365787996386),(1121,1121527164670107874),(1122,544992182982221832),(1123,65288783476248604302254213),(1124,972878684850626695),(1125,121510263562405),(1126,7969822190145161560199),(1127,12819202210),(1128,7674638263316085088392),(1130,16980517077),(1132,8744806150612281106580),(1133,53329065615380),(1134,1153060609606352936),(1135,6912925781),(1136,6789122479188201316485),(1137,136905037242564),(1138,16712057063),(1139,563012082338471968),(1141,1126036811544150194),(1142,563012082338537497),(1143,53327991848980),(1145,16980517084),(1146,16175128774),(1147,846776247090618516),(1148,67),(1149,1153060609606951132),(1150,544974042382540808),(1152,9076843046387410337925),(1154,1121523315976298665),(1156,139104731668655),(1157,9187325324955051303060),(1158,70126183868677649702387846),(1159,140754200355032),(1160,972894631594926228),(1161,490925348289396781),(1162,1153058409979633880),(1163,1139543212446990500),(1164,1121523315305283753),(1165,8744680027829260558468),(1169,81917643235378),(1171,990910679572709523),(1172,47833453633555),(1173,1153060607593275554),(1174,62129789796369),(1175,1135039063399170237),(1177,508967238012370985),(1178,1121523308392357929),(1179,56630687506451),(1180,8560172024453847810101),(1181,7674768869354546274440),(1182,8892253978219376681096),(1184,53330340872209),(1185,66498779058369930172432454),(1186,47830433693704),(1187,7859141737249454194841),(1190,7231862348606625349765),(1191,14228750420),(1192,68726725247029),(1194,9297920205609078169724),(1195,47834460635158),(1196,67623992074276),(1197,1085495069048881318),(1198,32038969473756369778688004),(1199,62129789739049),(1200,1035920279111090216),(1201,5838782483),(1202,15089819494550180372486),(1203,563003285440069692),(1204,13691453464),(1205,131956831363177),(1206,163426825749722230154764369926),(1207,131956228137072),(1208,563017029805056045),(1209,74961223064344564316946580),(1210,1819512527668027438),(1211,810731502253547541),(1212,563000534983155748),(1213,1017926228882333860),(1215,563000534513369133),(1216,131957436235919),(1217,138551150149807),(1218,1139543210030604452),(1219,1130524467044843668),(1221,1121531561642492073),(1223,4169432579003291901989),(1224,972878684850651272),(1225,5839142919),(1226,53329065615382),(1230,1747425245675167748),(1231,950360688592978068),(1232,13691387920),(1233,9335178463333262827537),(1234,3210030734989714432004),(1235,68727664771117),(1236,136905372401833),(1237,68727060832341),(1238,56630687637529),(1239,1022438075987951764),(1240,6510190624),(1242,1121515609998917656),(1243,9187559531922454118424),(1244,3210111784389709971460),(1248,1134986279256858705),(1249,163426221028544491710826299398),(1251,1671264),(1252,2150190453584585906418744278794244),(1253,1819512527600820256),(1254,17249018087),(1255,468427693399597124),(1256,10773137257317103992836),(1257,1067474069577007252),(1258,262472305979671137239970709570),(1259,9150539924846278787220),(1260,7010550962617083674769),(1261,8117526774614708363397),(1262,47832916992025),(1264,810733154071511092),(1265,68723637968928),(1266,127006747828393),(1267,6494042131851214160008),(1268,4161232934),(1270,56629010014249),(1271,84122639843424),(1272,382835107062530056),(1273,56628405936150),(1274,463918593932075033),(1275,743151116342337544),(1276,468430989316923400),(1277,140754199969961),(1278,1153058959534121150),(1279,5838782489),(1280,11073454133),(1281,391851653038546966),(1283,68726724976693),(1284,1085469776657326242),(1287,1747420847360221188),(1288,1153058409308037273),(1289,68723637919792),(1290,1035926876180856884),(1291,53330475089945),(1292,309517049676330112222436499502),(1293,68727060545581),(1297,982955826473932651420346269719),(1299,120960776315013),(1300,1116976830361927800),(1301,1139543212043870372),(1302,554003234286264358),(1303,76171182117836390177013924),(1305,837766848812695697),(1306,508966138500735024),(1307,8560307180278472016004),(1308,6789217066326187851929),(1310,815249950523097250),(1311,68725986992153),(1313,76171182117836391183908996),(1314,16712081639),(1317,1153058406153371744),(1318,468427692124217361),(1319,105010273099817),(1320,9076843046387410337926),(1321,851279296895164548),(1324,8855247895680609230900),(1326,855768051907453070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596418,get4 s2596418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226e03080430219 0x2a21dc43b1141 0x82c188489d8802 0x1843e8420b8422) (w 0x1f46093813c8423 0x1fee09e87fb0289 0x1740db87e7023d 0xc561b583149167)) (q (w 0x1c421b5c3910b49 0xccc4a64391882a 0x1c461ef81208b4b 0x34e1dc80d3079d) (w 0x82610482070535 0xa6e246846509a1 0x3cc4ff882b07b9 0x7c42bf8160879f))) (q (q (w 0x105402b843a89a3 0xf7c3b084f908b2 0x14c1ef890e80af 0x1f4c176892a8877) (w 0x1c7c13087c7093a 0x187c27e850d0cda 0xbb633c854f09ee 0x180c079868107b9)) (q (w 0x153c21d82ed0a1b 0x100c33583490cf2 0xbb633c84a70cf2 0xd2604483a91151) (w 0xb221dc39f1265 0x644210842306fa 0x13dc41d88c2805b 0xa0e14183fc894f)))) (q (q (q (w 0x1afa3b0c8570ce9 0x96425e482b8752 0x4a409d425988a6 0x2be14580ae9077) (w 0xa2e03380610abd 0x22ee336815d0c05 0x22fe47a8059068d 0xc3a45bc859116d)) (q (w 0xc9c3e448c382be 0x37606e884e8f93 0xd5a0c4c1890071 0x80a18ac359062a) (w 0x24404985eb0312 0x28cc052809d06ea 0x187c0b2813d0252 0x24405041898112))) (q (q (w 0x12462a884908bd7 0xc6018837f0669 0x187e33182c10c2d 0x11ca3bbc0b90eed) (w 0x85411e44738712 0x135c368423d85a2 0x7411a42d18f3a 0xe1a427c7d50172)) (q (w 0x175a042c32f010a 0x1bc47e4387879a 0x142e28586428baf 0x190e32a878f0d69) (w 0xe1a3c7c19512f5 0x1822067c0cf01c2 0x1952469c607004e 0x1b1246bc653004e))))) (q (q (q (q (w 0x23a636f86630876 0x1982478c845083d 0x19aa258c5090962 0x23f633486770182) (w 0x23fe35480270d6d 0x2114478891b0721 0x238a481c459082a 0x1f721bfc38506fe)) (q (w 0x1a2a3eec041007e 0x232c13c434f869e 0x18e2465c48b07e2 0xa241e6463981fa) (w 0x241e1558197054a 0x1e1226ec4dd1325 0x1c6415b491b8c4a 0xe2c2ce4719856a))) (q (q (w 0x12d625a850a8717 0x245238ac45b0e29 0x11bc16a491d8aa6 0x169607185a485ab) (w 0xf7226fc51d09bd 0x59409f491f8672 0x1a2605f8688827f 0x98a0fcc8f903f1)) (q (w 0x112436742638366 0xc941df89389243 0x274c3fd43bf85c6 0x1bcc3fd49258b5a) (w 0x24ae18f88f48de7 0x1b7a0e6c55f0399 0x2c1c34931889e 0x27940c78a369267)))) (q (q (q (w 0x11543314939882a 0x2ec05a81cc927f 0x51410c8038816b 0x7361bb83750ff6) (w 0x1ab44a4c9ad0d75 0x249e06889269297 0x24624a9c4af05ad 0x22c3504919857a)) (q (w 0x26bc211497b804e 0x198c045865292fb 0x8bc11b84349313 0xdec1c088e2931b) (w 0x26664238314932f 0x112c37cc1a10df1 0x26ce1a388169337 0x2724ddc1970cf1))) (q (q (w 0x205c0a98215043e 0x1f6c0cd86cf068e 0x251c13d8287056e 0x3a435c80c10d56) (w 0xbac2fd8167023a 0x26ec42182ab05b2 0xa3c00386630c96 0xbc42fd40db81b6)) (q (w 0x198c06d80790052 0x4c418087268053 0x250c1f040db8126 0x174435c805b066e) (w 0x5541c681270266 0x274123809f0476 0x192c28c809301b6 0x35c324811f09fa)))))) (q (q (q (q (q (w 0xa7c01c405b82ce 0xddc1ba814500b6 0x47416287a302ce 0x16e0b3809f09fa) (w 0x36435580c10d71 0x64c444405b80b6 0x174409482030f46 0x1464385813b028a)) (q (w 0x764213409d8c96 0xddc1c0837b014a 0x4f408e84fd058a 0x1da40be87a302ce) (w 0x19e40a7813b05b2 0x2440498167013a 0xbec08c86b8813b 0x1da4010818d05fa))) (q (q (w 0xb6428c86790f5a 0x198c05381270276 0x27403c807f0ba2 0x24c0b3864b0db2) (w 0x1394404409d8122 0xd4c08740db89de 0x4c637080c10e76 0x1141c483eb10f1)) (q (w 0x26c420686eb0816 0xebc34c86d907ae 0x57409880bb0d8a 0x24c406040458d8a) (w 0x11e40f440bb8dc2 0x32406b89550cf2 0x1b8406084410162 0x258a098c0450c2e)))) (q (q (q (w 0xb8409641338336 0x9418882fd13a2 0x8d439d815f1186 0x9d450485fb0592) (w 0x192c36c827d0176 0x2ee12781b30d8a 0x4c405d80d70cf1 0x2ee05880450c2e)) (q (w 0x27442c186930ab1 0x1cec13e87b5004a 0x2ec15d8679046a 0x185c1d786990162) (w 0x1cea05dc1b3008a 0x27a098c0c10696 0x1fc04e87fb06ee 0x57c3d185fb0112))) (q (q (w 0x60c10282070622 0x15642c181630366 0x54e33c82930d32 0x1d54367819b0db5) (w 0xb844ba8773116a 0x2fc2b281530ed2 0x1a4c19b80e90262 0x1a6436c83d70dd6)) (q (w 0x1ed405d80c10882 0x9f436286e1075e 0x11430b82bb0cf2 0x11429a86168263) (w 0x275a0a9c1310176 0x2ec0228617077a 0x23d449840bb8262 0x3f403e8191121a))))) (q (q (q (q (w 0x255c19b80bb0c92 0x185c060844102a6 0x24fc3708131008a 0x1b7a022c6e10182) (w 0x198c47284a908a6 0x113436740bb808a 0x290a05dc6630176 0x127421d4131800e)) (q (w 0x2ec33186c511ca 0xcd20a9c0450d9e 0x54a0c6c37d1202 0x22d418c415391be) (w 0x1b6417087728327 0x1a6405f85650ed2 0x91e05b8234843f 0x117438e833712b5))) (q (q (w 0xa4e367819b008a 0x8d413e821f0565 0xebc4c982470526 0x19e40a986df11be) (w 0x10440c68390843f 0x117410f817d082a 0x1b7c46f86cf09f2 0x63602283bd02a6)) (q (w 0x87e0228a450d9d 0x87c472849d11d1 0x2ee05d80450d9e 0x87e05d89ad0cc5) (w 0xafc0a9863b0dbd 0x634022821f0c2e 0x154c25484a682a7 0x11436c83ee843f)))) (q (q (q (w 0x2064367424782a6 0xa4e0d9861f088a 0x1084018818b0ff5 0xc620a892511c6) (w 0xa4c22289cd0d9d 0x91e123804502a6 0x54c0d9861f0c75 0x1a9412386df008a)) (q (w 0x10540168938848f 0x1b7c22084450d9e 0xbb415e874d077a 0x26a40228153048e) (w 0x91c0a982ed057a 0x13cc40f4045808a 0x484092864901ba 0x27040af840c82a7))) (q (q (w 0x15ac2e842478bf6 0x1f72149c24700e6 0x1cc2e842c9807a 0x37c0a942f180f2) (w 0xc66199864882a7 0x37c18c826707a1 0x4e401c42678c92 0x99c14f833307aa)) (q (w 0x54c06f81110c92 0x15ac17882468073 0x1b1406f8039023e 0x374015899e8073) (w 0x58c01c402b81be 0x24fc04e805a8073 0x46c3d182470112 0x1b1406f82bb022a))))))) (q (q (q (q (q (q (w 0x16e01c83df0dc2 0x192404ec2930239 0x37c49f802902c6 0xf7c37086c500b6) (w 0x184404e40298072 0x58c02d86c501be 0xcbc27986448073 0x192401c409d8d1a)) (q (w 0x16c2008029013a 0x59c31c40298f46 0x1aac02286b88073 0x1b3a014c02900b7) (w 0x2760cd81a1059e 0x43a06ec0b110fd 0x250a088c1090e0e 0x21ac1ac41158e6a))) (q (q (w 0x17342e785930516 0xce443d41398656 0x91e12a8a1682a7 0x278c50d85990735) (w 0x1994176824702ba 0x9cc13642478ce2 0xfd4318872c84cf 0x57417d82fd0d36)) (q (w 0x91c079891f029a 0x57417686650ce2 0x19d433582478cda 0xebc50a426d90ae) (w 0x90e12188e48527 0x19b433582610526 0x1d34220850e85db 0x13f4176864d0e3e)))) (q (q (q (w 0x19ac27b826d0c06 0x13dc44342ed8ec2 0x19a413686030c9a 0x136c42d42f185da) (w 0x19bc34086f88633 0x5a408f80e900ae 0x1b422985e90e6a 0x19a442b867505e2)) (q (w 0x180c335805d05da 0x227c337405784da 0x13f4301871f00ae 0x20dc45042ed84da) (w 0x90c176404f809e 0x13f438f82610cda 0x9b63b0826d0c06 0x262c33a87950c99))) (q (q (w 0x19b402b84f70c76 0x19ac13688250d02 0x19a4149866a80af 0x984121805707be) (w 0x22fc14942438cda 0xf7c33482430cea 0x19ba121c0570cd6 0x154c33a8445139a)) (q (w 0x193438f89fb0e9a 0xf7c33586690486 0x19d202bc05709fa 0x19ac3018171048e) (w 0x91e1c7840c8487 0x90e02b84150485 0x1432078c0f10ad1 0x15e335824300ae))))) (q (q (q (q (w 0x90e30187350289 0xc3c114822d0869 0x26944ab4229931a 0x19bc01188f5066e) (w 0x112c1f983c30782 0x1c9447e818d075e 0x19dc33486650cd6 0x158a0c6c0570c9a)) (q (w 0x634336426d85fa 0x63452c88fc831b 0x18fa0c6c0570cee 0x16142af819f00c6) (w 0x104c29840638cca 0x120c12c419f8a56 0x174c45882cc84b3 0xa4e39685a70af6))) (q (q (w 0xce43cb81150c05 0x10241f483ed0526 0x19c425e84b7045a 0xe7c12c83bd0cca) (w 0x1a43498846845b 0xce40a9859d0592 0xbc529824282a7 0xc940118425128a)) (q (w 0x1a4340875f082a 0x1684031859d0032 0x55c1f483ed0b52 0x19c4349877f0812) (w 0x1994326839f02a6 0x19341de822d08fe 0x12040cf840e805f 0xbe1cf802f07ea)))) (q (q (q (w 0x18e19b88f50d01 0x136442d88bf0cdd 0x19ac031864d07ae 0x19d4017866a80c7) (w 0xbe0c6866d00c6 0x18e02b87250ced 0x18c33c8455005d 0xbe02b86770c9a)) (q (w 0x19d4031c3930811 0x1f440c441538cda 0x17a435f807f0112 0xfcc206873502be) (w 0x19d40a9839307d2 0x1c9433c8163005e 0x54e02b86770cda 0x9d403f882b1275))) (q (q (w 0x1afc206815f0bd2 0x58c017866d071e 0x3cc48f415382a6 0x24a20a9c1530c06) (w 0xb242d98569069e 0xd820c4c0f3021a 0x19943388189072e 0x19b4301814d02a6)) (q (w 0x15c33b87250cf2 0x1a2c336860302ba 0x31a0c4c66d0c06 0x4242d982c90d26) (w 0x6241f988bb021a 0x19e4332860301e6 0x19b402b86770e4a 0x62604486be818f)))))) (q (q (q (q (q (w 0x58c13a807f014a 0xe341d085e9031b 0x31c206802f0cda 0x286412e419f8cda) (w 0xfb41fa85a707ce 0x19c4332819f0cea 0x19dc39286790cda 0x1fea0cfc15300ae)) (q (w 0x278409e41898312 0x17a40c4808710ca 0x1cd41f4802f02be 0x1c9433c866d07e6) (w 0x55c06380570cee 0xcfc2b48019033e 0x19941f683f506c2 0x19e4349867102a6))) (q (q (w 0x19b402b86770e4a 0xd6400f84c28313 0x113c0c483dd06aa 0x19e41f683f506c2) (w 0x19c402b86770e4a 0x67c20381530cca 0x63202bc6750cda 0x57c2f481539056)) (q (w 0xbc336819f00ae 0x54c0174057818e 0x31c336878b0bd2 0x1de4336402f80ae) (w 0x19ac017867500ae 0x15e2f186ae805f 0x123a063c0eb1171 0x1cda0a9c41508ae)))) (q (q (q (w 0xf2c155418989ba 0x1fc162418d907e 0xe720cfc11f0242 0x15d406183fb05fa) (w 0x840c185870b0a 0x90e3f689b8845b 0xe1a12ec2850505 0xb7c436428381f6)) (q (w 0xadc11789c88527 0x1aba164c27d0e0a 0x1bb435642cd92f6 0x1084110822285db) (w 0x6b41a342238dde 0x105404b8439086e 0x6b622c8938812f 0x1bd2178c0b90a05))) (q (q (w 0xefc3db432f85b6 0xd2e1718940868f 0x1dea1a7c95f0c01 0xcc400543538336) (w 0xdd60058a428663 0x3c21c0c0270d59 0x1662078c0b90166 0x3c4088438985ca)) (q (w 0xfb41c7836101e3 0xe4e205840d1362 0x27f2088c1110735 0x5c60b884a909d2) (w 0x20321cec405129d 0x1ef421040e181c2 0x1bc0ae872a877f 0x215442189048783))))) (q (q (q (q (w 0x24bc0c643c381ca 0x10542108391065a 0xf0e0c783c28797 0xadc2c7803f0219) (w 0x3cc47c89dd05fa 0x2e4059827d02ba 0x50a1e8c4290366 0x10040468145028e)) (q (w 0x3cc1e888ee811b 0x11840c783ca8287 0x278a0a3c2bd1232 0x5b40a343cb85f6) (w 0x51e2308741057a 0x3fc017891907c6 0x1bc448e41438286 0x4821e8ca110c26))) (q (q (w 0x265c52142838506 0x2c420a8031005a 0xa3c17187e502c6 0xb041de852308c2) (w 0x105401681ac8063 0xc4017802d88c2 0xf442a986130582 0xc629183bd07e6)) (q (w 0x6b630987f70d4d 0xbfc4b48a09099d 0x12a40b6821f0582 0x13e401881ad0aa6) (w 0xc623084290c42 0xf720d6c2651281 0x21217fc0f7067e 0x49c2ee807b039a)))) (q (q (q (w 0x24943fd813d10ca 0x55c4b484010112 0x148c0d685e10efe 0xa3c01886070966) (w 0xb8c13e82970162 0x51c01743d18286 0x18220a3c60707a2 0xb0430443d180a6)) (q (w 0x6cc1e8861f028e 0xb0430582c1057a 0x182a0a3c9cd1032 0xb21e8c9cd1422) (w 0xd1c3f243d7857a 0x11841a3c3f305c6 0x5b401643eb828e 0x51c29182c1077a))) (q (q (w 0xb61e883eb005e 0x16a0fcc04303f1 0x51c1de802d0746 0xc425983d6805b) (w 0x51c1de88d30c2e 0xba018c02d07a2 0x234c30b803107d6 0xf440a383bd005a)) (q (w 0xad40fc82b2805b 0xe0434f403184fa 0xad412e82b8828f 0x24b42f841f991f2) (w 0x12743a4837f0a52 0x25c1ba804f14a2 0x13e40b1841508b2 0x114c356869f004e)))))))) (q (q (q (q (q (q (q (w 0xf7c0b886570d82 0xb430582f9121e 0x13e42a38096809f 0x13e4e6804e82e3) (w 0x4c212ec9cd121d 0xe442108a5106fa 0x5f420a8459117e 0x1ab401384f9052a)) (q (w 0x5c2098c27d0d3e 0xbc15f8a4b08b2 0x582098c4290262 0x165c19485810bca) (w 0xfec159819d07fa 0xc3c16e82e511f2 0x242c360827b04c2 0xbc15f80d702da))) (q (q (w 0x1b1409882d905c6 0xf7c356869f004e 0x1af4027860b04ba 0x6d2027c02d0cae) (w 0x240c008413185c6 0x1274016834e82e3 0x184a027c04f11ca 0x150a027c04f148a)) (q (w 0x1fcc1dd84af147a 0x13e40cc82bf1032 0x116420a81f5005a 0x152c475425d91ca) (w 0x65414688f10776 0x105412e81f70932 0x97600688e508b2 0x97415cc8070721)))) (q (q (q (w 0xb427c8a510022 0x240422c8415009e 0xb427c841508b2 0x13e27c8a50805b) (w 0x23e40da873712b9 0x231c141425d84fa 0x259a141c1671192 0xcb4008432985b2)) (q (w 0x10e425f84b8869f 0xc7c3a9845d122a 0xdd627c8323070e 0x34c1ba80e70fd5) (w 0x246406d886081cf 0x13e4073881d01ce 0x14a2069c0d31232 0xf2412640db906e))) (q (q (w 0xa841c840e789e6 0x1164287834f07aa 0x34e01780d309f2 0x146a126c0111265) (w 0x247420a8459108a 0x34e06984030802 0xce419f80b510bd 0xebc03788f906ae)) (q (w 0x93600a824c816b 0xa8620a89011485 0x235c05d88ed0cad 0x10a4329865f0caa) (w 0x1e3c4a940bb805a 0xc9420a80970542 0x114c285802f016a 0x24d435e409780b6))))) (q (q (q (q (w 0x2ec01684f9012e 0xbc48c80d308b2 0x25c49a869e812f 0xbc48c80d30176) (w 0x25c49a86ac812f 0xbc48c80d30176 0x1b041e086b4812f 0x246405d802d012e)) (q (w 0x116414080d3005e 0x105415c4097923a 0x3fc1f140b588b2 0x34e04b80bb805a) (w 0x1cf2150ca450d81 0x25c069802f0a0a 0xae6069802f0e26 0xbc19fc3c301a5))) (q (q (w 0x20dc2d68528869f 0x10543a488f1009e 0x55c22c84b309f2 0xa843c081590be2) (w 0xb415c834f0cae 0x27dc155404f81a6 0x984072804f05b2 0xd3c32b806f08a6)) (q (w 0xa8401680d3005e 0x5f405a89c6809f 0x984229802d03b6 0xa8402782bd0cae) (w 0xeb41ec404f805e 0xf4a069c02d01e6 0x34c3bf896f108a 0xb407f83e301ca)))) (q (q (q (w 0x87c017804f012e 0x34e04b88190a0e 0x3cc3bf88670cbd 0x1404027802d043e) (w 0x13c0ae809701a6 0x50c01640d3805a 0x34e069804f0573 0x13c32a89350d69)) (q (w 0x117410f404f81a6 0xaf419f404f809e 0x932027c04f005e 0x39428588cf011a) (w 0x142c01782490a32 0x3fc1f188e5009e 0x13e5228097005a 0x17c05d83ff1121))) (q (q (w 0xb407f804f051e 0x1c38a8a50811b 0x12540084097882a 0x6640e284750e1e) (w 0x13e440c81cb012e 0x116420a804f051e 0x23604680bb0a9e 0x17c04680b51121)) (q (w 0xb407f804f051e 0x236202824c80bf 0x243a05dc28b0fa9 0x2d202fc54f00be) (w 0xb8c13e8891098a 0x2d6027805f0d72 0x13c147800702e1 0x13e420a845914a2)))))) (q (q (q (q (q (w 0x72e15c80b481a7 0x1f340e580d30ca5 0x34e01680b5009e 0x1c642c687770211) (w 0xadc0cd84750076 0x13c13e88f90852 0x105401680b501e6 0x217a069c0d30cae)) (q (w 0x67447c8595092e 0x72e13e80f3056e 0x2d4079886701a5 0xbec4ee40d3805a) (w 0x87e13e86d10396 0x11bc23882910d79 0x2d40168453043e 0x574069421f809e))) (q (q (w 0x36c2ef4249805a 0x126420087fb01a2 0x1c54478824d0b5a 0x195c34f87490be2) (w 0x116417181590dee 0x13e410f8249082a 0x12cc02f804f051e 0x34e01680d302ae)) (q (w 0x25e04b817114a1 0x17c06989350d89 0x36c0a1866281b7 0x34c362802d016a) (w 0x50c16140d380be 0x13c14780ff02da 0x1b7c01686c5016a 0x14b202fc05f01a6)))) (q (q (q (w 0x72a06dc2e71226 0x16520b6c27d0da2 0x23e436887ad092e 0x105404b417184fa) (w 0x34c14784f90d4e 0x17c02787cd08b2 0x22fc05a802d0286 0xba016c0d30542)) (q (w 0x6843ff404f857a 0x25e17d826c80bf 0xba05ac4810b39 0x2e408540d3901e) (w 0x30432a406780ce 0x25643b241438ca6 0x39401741cb85c6 0x1742d787b881cb))) (q (q (w 0xbc30d80f3021a 0x197c2f3808902ba 0x10341c6839f02b6 0xf520adc65502ba) (w 0x1394400841b0802 0x1c7c3698911128e 0x13f40ad860107be 0x10b20adc0e5005e)) (q (w 0x926424821f875a 0xd842d480bb01d9 0x2ee1b4865b0c9e 0x92405d821f0dc9) (w 0x196449b840102ba 0x2ee0ae814d005a 0x179c04481650a51 0x174206838d0136))))) (q (q (q (q (w 0x43c171815d0622 0x2c407180d10b82 0xf5204dc15d0176 0x36405dc401065a) (w 0x195404d860107be 0x258204dc66302b6 0x194c32a83af005a 0xfcc3c5409b8136)) (q (w 0x35e06b802e82b7 0xaba10fc2e30fc9 0xa24017409b8136 0x9b649b828a8493) (w 0x1f8c04280910b81 0x4a417b82150442 0x4f40a286b3024e 0x552042c0890c36))) (q (q (w 0x99c0948141047a 0x24429480a10096 0x21407180d10b82 0x12e044861b1152) (w 0x34636c808b0d45 0x2562133c01d021d 0x82c1888765040e 0xbbc017420b85c2)) (q (w 0x61e0c3802e8513 0xba146c28f0519 0xa8c0174291857e 0xa8e153802e8543) (w 0xba152c2a5005d 0xaa401740df81be 0xaa6155802e854f 0xba155c70b005d)))) (q (q (q (w 0xaec01740cb8196 0xa7614e802e8573 0xba143c287005d 0x63c01742bb85d2) (w 0x6560ca802e831f 0xb0a0cbc197005d 0xa3c16242bd851e 0x6661478198857f)) (q (w 0xba14fc29f005d 0x130401742c385e6 0xb9e28c802e858b 0xba174c801005d) (w 0x200c01742ef9072 0xbde41f802e85e7 0xba19fc843005d 0x23dc017434f90ba))) (q (q (w 0xdfe30e802e86eb 0x260a1c0c28f0c81 0x18a40174391851e 0xeee2d7802e8747) (w 0xba0b7c16f005d 0x276c01743c18e7a 0xf2614789768787 0xba1e8c829005d)) (q (w 0x28e401742d785ae 0xd601a802e87ab 0xba1ebc713005d 0x25401743d98926) (w 0xfae1478742812b 0x1fea029c28f00a5 0x191401743ef851e 0x1016276802e87ff))))))) (q (q (q (q (q (q (w 0xba207c72f005d 0xa3c37944118f1e 0x106e247802e8827 0xba0e6c28f0399) (w 0x241c01740cf819e 0xa6014802e885b 0xba21dc899005d 0xa3c0564459933e)) (q (w 0xae015802e815b 0x67a22ec525005d 0x634017419f851e 0x386070802e831b) (w 0xba0a9c153005d 0x39c01742838506 0x2161478084805f 0x1a82025c28f0095))) (q (q (w 0xd62073c6a9005a 0x2532147c1bf1042 0x1004126446181aa 0x11e605c889688eb) (w 0x123e21c84cf0e11 0x124e07380270d5d 0x125e290828709e9 0x1266173881505ad)) (q (w 0xaee14382bb054d 0xf4a253c33f0845 0xcb4279829d0c6e 0xe2616e8388853b) (w 0xff61fe87bb0ac9 0x4b6241812d0be9 0xa8a022c0270089 0x3241b144bf89ce)))) (q (q (q (w 0x100c35c40c981aa 0xdcc24340d585c6 0x45c16982028983 0xcfc0d48215047a) (w 0x79402a805105ee 0x17fc48682c503d2 0x119c1d1818f05d2 0x21bc291802d0c5e)) (q (w 0x1a7202ac6b70582 0x2542162c6b7110e 0x25c50742e987e6 0x2fc01887690987) (w 0x1ac410f82e90906 0x15417181b301fe 0x1adc27b82c507e6 0x18ec35a40558d5a))) (q (q (w 0x15635b82c100aa 0xb1628e808d0a71 0x15435c87210d6d 0x1316148863a80ab) (w 0x1ad413087c70d59 0x1f4a267c0550caa 0x1abc267849d149e 0x13dc02a8655005a)) (q (w 0x1322267c6b70a9e 0x133211ec7d3047a 0x118c245823d095a 0x153c28e862f1062) (w 0x8f635b84f7099e 0x118c45783471369 0x1ab411e86b901fe 0x131c3e344ad8d6e))))) (q (q (q (q (w 0x21d429784c98a2a 0xfcc17484830902 0x1ab407f867f136a 0x1abc11e86b905c6) (w 0x1ad413086b7005a 0x133e02a8655095a 0x21d429783710991 0x19fc4b3897f12a2)) (q (w 0x984171802d0d5e 0x1ab411e86b907e6 0x9f435b80550caa 0x1e42264c4ad0d6a) (w 0x3643b481a11166 0x58c26784c90d3a 0x1abc11e86b905c6 0x1ad413e86b7005a))) (q (q (w 0x8f602a8655095a 0x12b632a827b0fb5 0x8f435a84c50d6d 0x133e0be82a28993) (w 0x111c259805d0c85 0x1abc32a81a10992 0x132635b8055005a 0x3a43a284ad05e5)) (q (w 0x1abc06b84c9023a 0x1adc1488163005a 0x1d5202ac23d00aa 0x2aa119c233046e) (w 0x2ae297897f0a2e 0x114412982330975 0x84e1248212846f 0x8f606f85d90e8a)))) (q (q (q (w 0xe42f784550f51 0x103c0be81970bb2 0xbce02a80df0552 0x17bc0b386390479) (w 0x37c0cb86ad05d6 0x1ab211ec2f305b2 0x17bc12f840f9282 0x13662ec80390993)) (q (w 0x1364199889d0785 0x8f422c82a30492 0x8f606f82f305b2 0xf4411085370935) (w 0x116419980950786 0x63c19f82a3053a 0x2543a2867c812b 0x19541ba83a30bfe))) (q (q (w 0xdd204ac0df047a 0x65c3a2422181ae 0xe43d485ee847b 0x5f40cb82490bb2) (w 0x115416c82a9054a 0x195214ec0d700aa 0x88616c829d0442 0x9940f484650d69)) (q (w 0x1f9c0b7429d849e 0xa740ef85ef0336 0x9ec1d185ff049e 0x5be0c780d70546) (w 0xa76519876703bd 0x3a414e840f0bdd 0xe8c2ff82210c5e 0x35c151828704f6)))))) (q (q (q (q (q (w 0x47214ec16f031e 0x35c0b7829d0e8e 0x5be1d185ff0442 0x26ca14ec0070e89) (w 0x1abc143862f0512 0x9ec15b819b095a 0xa8c19f82a901d2 0x8f40b7829d08ba)) (q (w 0x6f412484ce847b 0xa7608e805d0b6a 0xa7422e83e11191 0x22fc22a86af0342) (w 0x97c35a85ef02ce 0x25427e83110f02 0x5bc32a822100aa 0x35c01c4095847a))) (q (q (w 0x98416786b4854b 0x66c0d081c10d5e 0x1154151829d02fa 0x47402e85b50492) (w 0x8f40ab816f0caa 0xa9422e41c180aa 0x88426480950382 0x281a04ac16f0caa)) (q (w 0xd320b7c1ed0982 0x3c41cd41c184a6 0x127c1a1836c81e3 0x8f602289888443) (w 0x94e32b815d048d 0x15a214ec19505ad 0x16cc08680418082 0xfb41b080f307ba)))) (q (q (q (w 0x196c215840b1362 0x195c0ae823d0c9e 0x654153425384a6 0x126420082ae854b) (w 0x1fa432b42f38c36 0xbcc1a482ae8667 0x170411d884a85e7 0x157c2578019107a)) (q (w 0xcdc19c85a90cb2 0xe7c08a84ff0436 0x4f4284812705fe 0x196c1b484010112) (w 0x197c34983bd0c9e 0xccc2f382f30aae 0x94c30080df02c6 0x8f4180808b09fa))) (q (q (w 0x179c179824d0cae 0x180406f81630666 0x11d424c401984a6 0xccc2f382f30032) (w 0x18040b180df0c36 0x75429e401984a6 0x841ca85950b4e 0x1eb420682fb0ee6)) (q (w 0x1e3411581ff0eea 0x82c171815f061a 0x195c327865b02be 0x12a08ac23d0032) (w 0x179c15784010752 0x18040b18019022a 0x1e40e6404b84a6 0xc0c2e041158112))))) (q (q (q (q (w 0x8540938085022a 0x51409e83ef0722 0x179c12684010112 0x18040b180d90032) (w 0x216045804b04a6 0x197c04282650695 0x6432b823d0096 0x12e20088a48033)) (q (w 0x186200cc0190ca9 0x153c46e40858aaa 0x45600c86610a3a 0x195a0a2c3fb12d9) (w 0x6433081150136 0x26e16d87588033 0x6432988df0ca9 0x194c38e8654822b))) (q (q (w 0x196447a83370032 0x12c40a141cd822a 0xb43308019039a 0xc200cc1150cb2) (w 0x10c3824031817a 0xe3c20440438eaa 0x1f240c185830b22 0x80426a851512f2)) (q (w 0x45610f80bf05c6 0x80408a84d712fd 0x1d3c153411585c6 0x7361cf836a8287) (w 0x80647c83fd0b2d 0x1c142c682fd0b79 0x9f400180a90e32 0xac41db88488007)))) (q (q (q (w 0x802115c8f90326 0x23fa100c2fd05f6 0x20c0a4423b81b2 0x28a411d88ff0806) (w 0x11dc023842e8477 0x1f942ca84d3145a 0x8f617188750a5e 0x21d43f2841d12f1)) (q (w 0x6c020425385c6 0x1eca00dc35b06aa 0x3bc2ac404187e6 0xfc38c40eb81d6) (w 0x162c075879b13e2 0x94a01fc7a50b06 0x9f44bf875505fa 0xfe13e803e81df))) (q (q (w 0x17ba129c7fd0e4d 0x14ea132c5ed004e 0x118c2aa842109d2 0xe02157c2c30916) (w 0x182405e869d0806 0xbce27e80550366 0x15430488db0d59 0xabc179c2f309fa)) (q (w 0x172414f8344855f 0xbcc04282af0806 0x63c00c40858366 0x642aa83a6831f) (w 0x1df2157c403010a 0xbce234855509c2 0xa6c27181d310a5 0xdec1bb8985083e))))))))) (q (q (q (q (q (q (q (q (w 0x224424584690aaa 0x13f402a82f311f6 0xabc04280190aaa 0xa6e16c8780810b) (w 0x153c28e81730499 0x12dc23f82c4855f 0x1abc22286ad073e 0x14742a6849d0d6a)) (q (w 0x153c27b8085005a 0xfa434d86ac858b 0x18bc16283010b56 0x1ad427e80550c12) (w 0x2162a7851d010a 0xa8a0f4c1e90031 0xb5a065c0cb0492 0xb1640983bb11a2))) (q (q (w 0x302179c98b0031 0x1dc00c42ff88a2 0xc0e226880480ef 0x62199c4670031) (w 0x23d435d41e583ca 0x1d521a1c337067a 0xc540db81b90402 0x3d42ac81b78b3e)) (q (w 0x23e40c0834307b6 0x1b4439b84550d7a 0xd0c0db41b984fa 0x6040dc83b70ab2) (w 0x30439b86d10eea 0x115413e86bd11f2 0xcdc0cd8a02836f 0x6e607984370872)))) (q (q (q (w 0x10c1a2c0210e01 0x22740a443498e0a 0x17840ae85f08293 0x5640af860a8697) (w 0xd36201839c82b3 0xcd21aac4650e45 0x2114220831d02f6 0x118c0bd8366866b)) (q (w 0x50a0bdc31d070e 0x50e1f9896705b2 0x50c1e380bd03e9 0x236a0a1c17907e6) (w 0x28ac0fa80190c7a 0x21f419183870c96 0x50c2e2831d0bbe 0x177c43e83250b8a))) (q (q (w 0x115c3b64143863a 0xc721b3c31d070e 0x4321b5c1430c4a 0x15a4145840710b2) (w 0xfb41b085a90036 0x134c29881fb07ea 0x2cc05c836b0a5a 0x7d41b385db08fe)) (q (w 0xc4c19285df066a 0x43200dc31d0b7e 0x10c40f1805d0562 0x93c447832b0032) (w 0x57448d81ef03a2 0x134c0fd85a70ba6 0x15ec29683f507da 0x6c15382d90a62))))) (q (q (q (q (w 0x5dc0bc847f082e 0x7d41b385db0162 0xc742ef83350286 0x16fc189832510fa) (w 0x5ec323401b879a 0xc740bc887d0546 0x14544b8888482f3 0x15a42e5836107da)) (q (w 0xe5c0bc80b30172 0x175c2d8833b0682 0x6c25c84650032 0x2c40fa83670bb6) (w 0xc4c2df83cd070e 0x5ec34b85df064a 0x1f9200dc335063a 0x101c43f41d186d6))) (q (q (w 0x101c1ad41fb8b62 0x9d40f1805d021e 0x7ee0fd801908ca 0x5dc43e838703a2) (w 0xcd418e8881002e 0x7ea0e8c5df064a 0x1894298417782ee 0x7ee232842108fe)) (q (w 0x5dc0fd80e502f1 0xe1c440801703a2 0xcd443e83250646 0x7d42ef831d0286) (w 0x192a00bc31d0036 0x1a5c18e80170a4e 0x174425a801782f6 0x19442aa83c08037)))) (q (q (q (w 0xe1c00d83630116 0xd541f541438ba2 0xe1c04586510286 0x6c1b180170646) (w 0x3420a1c5d90ba2 0x4c00d40d1808a 0x38607280e08037 0xd2a0bbc2cd0925)) (q (w 0x5a4470415982b2 0x5ee03c846082f3 0x7020e8c46f07ed 0x11bc3d041c1888e) (w 0x4b6237812c83f7 0x522118c4fb0461 0x60408c40e381c6 0x52647c85768233))) (q (q (w 0x1444127c2c10031 0xb0623480188517 0x62137c26f0031 0x61c00c427184e2) (w 0xc762328018830f 0x62195c45b0031 0x9d400c433588be 0x70e0e1801884eb)) (q (w 0x62135c26b0031 0x76400c426984d2 0x7260e4801883b3 0x6203fc07f0031) (w 0x1ec00c407d80fa 0x1d603a801880f7 0x620d4c1a90031 0x62c00c41ab8356)))))) (q (q (q (q (q (w 0x6460c880188317 0x620e9c1d30031 0x75c00c41c5838a 0x71e0e3801883af) (w 0x6215cc2b90031 0x78400c404f809e 0x77e0ef801883c3 0x620f3c1e70031)) (q (w 0x6cc0d7401983c6 0x6660d98198835f 0x11aa0f1c1b3058d 0x6cc04042c78366) (w 0xaf60d982bc8103 0x98a0d9c1b3057d 0x11c409c42638966 0x6c1b185488273))) (q (q (w 0x108a00dc5d10286 0x5f40e54143831e 0x23d42ed41cb88fe 0x8740cc42bf8892) (w 0x108a1a5c41f0846 0xe341624355863a 0xb160b1807f0436 0x6f44d380690325)) (q (w 0x68426d84d301ea 0xb1442d814b1336 0x112419e878b1342 0x5f41c385bf0626) (w 0x177400d817506c6 0xb16171801a8297 0x216c23f84d30a55 0x34c0a58355084a)))) (q (q (q (w 0x3fc1918017070e 0xcf400d84490642 0x2802069c5df0bb2 0x34c1818355058a) (w 0x17641918017070e 0xd540e5841e81a7 0xc8c00b8387063a 0x3fc0fa401b8036)) (q (w 0x72e18185da8297 0xc8c00b834b08ae 0x6e2ec801b070e 0x176a0d7c241035d) (w 0x7d41c380d3117e 0xc740a140d381fe 0x176415f80c083eb 0x52c18f80d30b8a))) (q (q (w 0x93c31d40d3870e 0x34c34b83870297 0x118c1a582908483 0xc8c00b83870c76) (w 0x34e12080d30d2e 0x1dcc1fa84850a61 0x247c2b4856506c2 0x90605c80b30422)) (q (w 0x3cc18686fd029a 0x7d401681ca857f 0x6c1918017070e 0x176a0e5c5d90d2e) (w 0x108c22581751256 0xc8c00b838703ea 0x72c06084410036 0x5d449541cb8bb2))))) (q (q (q (q (w 0x26b42ed84570846 0x177400d85d903ea 0xe1c00b832301a6 0xcf4033858e802f) (w 0xb43634047808e 0x9ac10140678daa 0x40c140d384e2 0x159c2b180f90b06)) (q (w 0xa644ba82db05c2 0xc415a81a5052e 0x109a000c27d0566 0xc5207cc48d065a) (w 0x9a445341758b46 0x185c045860683eb 0xad6029897a8533 0x9fc419856d052d))) (q (q (w 0x62c28f427f85be 0x5a0c5c4950ee2 0x2ba162c0fd01f6 0x236438740af8256) (w 0x36436282810806 0x49401580808257 0x3640b18283119a 0x2062a9828a8057)) (q (w 0xcac20a81910fc1 0x9240c782a28503 0x1dc4f7430d8572 0x492091c1210246) (w 0x3f42a289ef00fa 0x48e12781630246 0xc4e0f488bd03c9 0xccc07e85450322)))) (q (q (q (w 0x48c127802d0226 0xb0413881e881fb 0x50c1be8a428227 0x13c414683330842) (w 0x1dc089800d03ee 0x220c3d7400d849e 0x7a410a82a10227 0x1dc006824f0666)) (q (w 0x1140a3802d0362 0x3f409183df0d3e 0x9c40f0400d83e6 0x20442f841478582) (w 0x111419e805d00fe 0x7920c8c02d0d76 0x1b040c881b18666 0x36127800d028e))) (q (q (w 0xb4a089c1130089 0xa1c15182a1022e 0x1460d480510406 0x44c02880cb0bbd) (w 0x233c31d86c10322 0xf7c34f824f0c66 0x14600680fd0246 0x12207ec24f0361)) (q (w 0xb040f0826b119e 0x177c09381910d82 0x18cc07e807700fe 0x1440068123049e) (w 0x63c3ba8044801b 0x5f409183df0d3e 0xc4a006c00d00a3 0x1c03e80510666))))))) (q (q (q (q (q (q (w 0x1e127802d001a 0x215c00382910055 0xd143b4400d87be 0x4aa015c2e30f5e) (w 0x1f6c07b802b07be 0x3fc1de800d04fa 0x36003802d0d76 0x6843d786d10ead)) (q (w 0x1a244c9804504fa 0xb435d86bd0d06 0x134c3ce402b875e 0xacc0c981a10866) (w 0x1140d0833d089a 0x6fa028c7db01ea 0xc6402840fd80d2 0xcf40d0826101fa))) (q (q (w 0xa4431d86c1089a 0x1a0c006869f0056 0xb435d80070d7a 0x3636b862c800f) (w 0x674159827b054d 0xbf414e82a90572 0x35c17382270c66 0x512015c2270c66)) (q (w 0x9f40da80438086 0x1a0c01582e305fa 0x1c36182ed0d8a 0x9401182348057) (w 0x9616f87588047 0x1124028c2cf0d75 0x266207ec0070d86 0xb3c35d81cf067a)))) (q (q (q (w 0x1dc03e8017014e 0x304341801900ba 0x1ebc010817d01fa 0xbb436282b90eea) (w 0x6618e80070d86 0x75c089c0cb002d 0x8aa08bc07700fa 0x1dd41864123855a)) (q (w 0x1f40be80cd002e 0xc740f381e100ee 0x3f4060869f0032 0x1c36182ed0d8a) (w 0x1f40e381128033 0x1dd40c740cd80ee 0xbb436281e902fa 0x94a07ec0070d86))) (q (q (w 0x15143aa82f9024e 0x1f403f80cd002e 0x3360cd80fd00ee 0x104c213848d138d) (w 0x15fc0ab81610132 0x1574102820b07d2 0x8407b89c301de 0x1dd43d7879b0162)) (q (w 0xae40e282e304fa 0x66c4b1831d019a 0x3fc35e86830032 0x1c36182ed0d8a) (w 0x1e6c07482528033 0x18cc1ea8129119e 0x2660e481c30336 0x1f402485450241))))) (q (q (q (q (w 0xc7446781e502c6 0x1dd43d7817d0162 0xbb436282d70252 0x9ac04c80070d86) (w 0x9c431980d304ea 0x112406040498032 0x1c36182cf0d76 0x34c13a826b0132)) (q (w 0x26600c82710c66 0x26434f80f9138d 0x6402481d303b2 0xbb436281b70033) (w 0x62024c0070d86 0x26600386c308aa 0x62406280050ae5 0x66c002c9630dae))) (q (q (w 0x6407f8683059e 0x1b0c02480990182 0x68400240c5800e 0x3fc34180c50d76) (w 0x1b0c04c80c10032 0x27a2002c049000e 0x12612b888f0ee6 0x1b40c282e50eb9)) (q (w 0x160c024863f0376 0x1a0c2ac85650afa 0x258c0c480ff0d7a 0x1c36182ed0d8a) (w 0x105422b83528093 0x1d8c02440c5859e 0xc9406286bb0342 0x2641a1801906ae)))) (q (q (q (w 0x66c0d08050818b 0x26406280690092 0xdcc0e840498032 0x22343d587e5004a) (w 0x64002804905c6 0xbb4362802b0966 0x1342002c0070d86 0xb4401580ff0d7a)) (q (w 0x114413182e30f02 0xbb436280050d82 0x208c17d80070d86 0x1436082ed0d8a) (w 0x1b1200cc0070d86 0x1c36182ed0eea 0x160c04b8042804b 0x9f43d780210306))) (q (q (w 0xb8c35e8683040e 0x1c36182ed0d8a 0x271a021c019004a 0xfbc34785f10112) (w 0xfa426182050906 0x1ebc05880210156 0xb8c01586bd04fa 0x1b045098019004a)) (q (w 0x10c3c68157000a 0x1c36182ed0d8a 0xae414482a88033 0x45c0f04025831e) (w 0x153411f824503be 0x125c01288cf0406 0x116425f843b067e 0x155c319818f0572)))))) (q (q (q (q (q (w 0x1c36182ed000a 0x2752012c01901ae 0x14542988a350732 0x7c43ce848304b2) (w 0xc2c17d81610afe 0xe421682d90622 0x98407f86bd0d06 0xac2f886c508a2)) (q (w 0x6417f826301ae 0x14360845105da 0xae00386c3004a 0x18cc00c81fd05ad) (w 0xe0c08d809e8087 0x1261e982ef06ee 0x153437184af0d75 0x12427284eb075a))) (q (q (w 0x35c2ab89c7108a 0x24c31988cf02ce 0xbfc34f82630be2 0x1b0422882ed0032) (w 0x1c3618025000a 0xac31980430406 0x271c42284108057 0xbfc34f802b09e2)) (q (w 0x143608019004a 0xa9a002c0070d86 0x7cc0ca800505ce 0x18cc00c80d70056) (w 0x1e03a88ac800b 0x1b1200cc2c10c69 0x61c0f4402585da 0xae0d4804d0406)))) (q (q (q (w 0x10e19a81ab0955 0x12618e818f084d 0x6a026c9ad0d9d 0x14600580150022) (w 0x5a015c02b03c1 0x2e00a80110016 0x5603b807d0035 0x26610b821d03d1)) (q (w 0x27e0ae877f0d69 0x1ab2055c3f30229 0x1cc41b040c5800a 0x22d41828000819b) (w 0x92c09f400184fa 0x8426140d3869a 0xec40e6835a81df 0x8d41e383c5003a))) (q (q (w 0x8e47c80bf0046 0xbec183898f0591 0x67c01880b701d2 0x248c13287690f5a) (w 0xe7c0ab815f0002 0x1ad402d877f0046 0x13f406080ab0d5e 0x4dc13e80ff11f2)) (q (w 0x1fa410d400192d6 0x1a84353869d073e 0x25ac07f80010047 0x627e83e1018a) (w 0x304018c2b90129 0x3fc4b5802312d6 0x1822000c0c50002 0x4011c77f02ba))))) (q (q (q (q (w 0x30435a896b0182 0x1f6435340ab92d6 0x600080ab0c0e 0x1a7c055c0c10d59) (w 0x2a000c96b0002 0xc7411c40b7927a 0x1f3c02d40bf8aa2 0x2da07cc001017e)) (q (w 0x42f7827500fe 0x3e40af81570182 0xaa4192832881f3 0xae418e818f094e) (w 0x11fc192804881fb 0x3f40588041078e 0x14740b9800a8083 0xd1c02040498aa2))) (q (q (w 0x1104024892107e6 0x2fa020c00101f2 0x304000860902ba 0x83406340498082) (w 0x182451f805a81f3 0x12602080c10092 0x1f3a07ec4490599 0x12407e892102d6)) (q (w 0x82c26140418082 0x1f400b40498f12 0xaec135802b03d2 0x32c18e80d707aa) (w 0xae315818f0572 0x28c266809101a5 0x9d403f838d1026 0x55c0af85ed0436)))) (q (q (q (w 0x3fc224862b017e 0x110c3d740918d3a 0xac22480ff0eea 0x434e80910d56) (w 0x1e9a015c0410d42 0x1aac114814d0272 0xcf449b80bf048e 0xac303815d0d3a)) (q (w 0x10433d86a10892 0x1dd2000c0010966 0xc9c0e8402b8092 0x1aec22480aa8083) (w 0x131a000c0010d3e 0xa9a024c23d0902 0x9f4121409189e6 0x28e3d787750042))) (q (q (w 0x4c004800f0395 0xde41d540ab8c56 0x29604380a5044a 0x230405fc4af0315) (w 0xd1c02d808d049a 0xcac20a84fb0156 0x31430540d38002 0x1ab2069c0d301fb)) (q (w 0x34c05e81a7013e 0x99a069c0010852 0x1b1411a803f02ba 0x23ca01fc0bd11f2) (w 0x1e7c01f41139196 0xfe00084290226 0x456000811300b5 0x3f208bc335068d)))))))) (q (q (q (q (q (q (q (w 0x408a8117007e 0x3ec00a403f81a6 0x1582069c121024a 0x3ee1958415031e) (w 0x4561f9803f0002 0xb5a07dc3f301f5 0x13ec20a81530086 0x1ad401880228087)) (q (w 0x407d803f008a 0x10541e74023807e 0x1ab407e80c10882 0x8e00084fb0046) (w 0xfc05583d900b5 0xfe08a80010046 0x3f407dc4150371 0x12a419a803f0d5a))) (q (q (w 0x8e00084fb0046 0x30c1a480970ae1 0x2fc126403f8042 0x105427d88c1069a) (w 0x8c00080ab0656 0x23241258124817f 0x57c1d2840c8187 0x162413f8598822b)) (q (w 0x7bc1cd820b04aa 0xfa08bc2e302ba 0x45c05140038006 0x1a8c34e80bf00b6) (w 0x8c353869f0cf6 0x9c40cd848e817f 0x178c17c88cf0eaa 0xcd425484fb0aa2)))) (q (q (q (w 0x45c05186aa822f 0x1a7405f80010156 0x1dba05fc0ff0046 0x2e4059879b0fda) (w 0x181c0d380f313ba 0x10a434e827d017e 0x2fe00080230cf6 0x45e15c87350505)) (q (w 0x17b408b87d90c0d 0x1a9c27e83e1022a 0x10c01180bf0d3e 0x8e0558001017e) (w 0x1fc444683e70b29 0xcbc0ae86e910ee 0x11b2021c8f9017a 0x23140b180e900ba))) (q (q (w 0x10c0bb88d313e6 0x209c27e81b304c2 0xbb401386b50046 0x22d443a8048804f) (w 0xb8c368857905d2 0xbfc02d86af07e6 0x209c47c827d08a2 0x1eda024c0270046)) (q (w 0x1b4417482fb0082 0x22d44f683f305c6 0x9f402486cb0dbe 0xf22020c0270046) (w 0x1ebc07488c50ea2 0x1b0436289f304c2 0x6cc01380410d76 0x2292013c02309fa))))) (q (q (q (q (w 0x11dc311404182d2 0x2fe22a80228093 0xf8409e88c90191 0x994046800b0112) (w 0x6cc20a80ad1346 0x2ac27e851d02c6 0xbfc356802709f6 0x1ab2013c02308a2)) (q (w 0x16c01182ff1356 0x1ac40214027804e 0xbfc01386090d5a 0x115406040278046) (w 0x9c046c6b50087 0xa2415240278046 0x326067842c815b 0x9c16184df1121))) (q (q (w 0x16a013c02305fe 0xbfc35680271356 0x9e011808d0046 0x23616c839f0e51) (w 0x3ac08185830c7d 0x1c344b940cf8dae 0x2324061824b00f2 0xf843bf815f0bda)) (q (w 0x6cc0b1869f09fa 0x9c01186a709fa 0x1aac0ae80f08187 0x30c30389f5056a) (w 0x8c353867b0d46 0x30e013869f0d3a 0xf84399834d027d 0xb0c39a85ed09fa)))) (q (q (q (w 0x1aac28e84511346 0x8c353869f0186 0x1a4c10040eb804e 0x1a408f80e903f2) (w 0x13ec20a828f00ba 0xf8412c86a1093a 0x1a8c1cf83030f8e 0x58c06b84fd0d3a)) (q (w 0x1a9c22880eb04c2 0x9c34f80230186 0x147404681ee81d7 0x181c0ae84510d56) (w 0x1a9c011826101d6 0x1b22046c0270d3e 0xb942c48389105a 0x5740f7839b0222))) (q (q (w 0x2342288261142e 0x1a7c06180eb0c0e 0x1a8c33d86a70d3a 0x288a013c0270046) (w 0x15c02d408d8562 0xf141a8840c80af 0x52402483b3060a 0x6ec0bf85950eae)) (q (w 0x27cc0d0803d03d6 0xbf417d88f9118a 0x74201ec27d0946 0xba44b386d106e2) (w 0x2672024c2e304fa 0x10f429840c3812e 0x102a075c3f312ce 0x25c2e180eb060a)))))) (q (q (q (q (q (w 0x25e29183f30baa 0x27cc01e817f018d 0xbf417d88f904fa 0x112c0d081bb003a) (w 0x16c358837f118a 0xbe4013804500ae 0x66c38b403d8046 0x83c1dd81bb05ae)) (q (w 0xb9417585310bde 0x2ac0608097040a 0xf402483f305f2 0x9c25982fb05fa) (w 0xf601184550046 0x12614280a9056d 0x8c021803d0d59 0xb6421f8026807b))) (q (q (w 0x6ba021c03d0616 0x16d204bc2cf00b2 0x2c49e80890556 0x10c02d82e30776) (w 0x55c16c86090bde 0xc3c1858a1706ca 0x9c01180ab0d5a 0x1b4201ec0c1007a)) (q (w 0x2fc01e404384fa 0x3ac184840a807b 0xfcc43a85630b86 0x182409a89728153) (w 0x1eb437b80e90162 0x30427e81b313e6 0x10fc479837f05b2 0x1abc02d80270046)))) (q (q (q (w 0x944054405b8182 0xfcc43985230baa 0x9c259803d0153 0x30402d86ad0046) (w 0x25c02b405b817e 0x30402d8429004e 0x8c01e80a90046 0x30435680270966)) (q (w 0x5c201ec02308aa 0x15e17e82fb05c6 0x1a7202dc079016d 0xf401186a10606) (w 0x97409982ce812f 0x1dd417180430302 0x9c34e81130d56 0x8c04b803d0d46))) (q (q (w 0x2fe01e869c8153 0x23429e87390b4d 0xb7417e87730b2a 0x97c175836503fe) (w 0x4ea046c15f0b6e 0x28417380e1029e 0xea404488a90bd6 0x17b40b283bb0016)) (q (w 0x2fc1ec86ab011a 0x1a8c01380ab0152 0xf434f80230cf6 0x8e0118455012e) (w 0x23ba01ec3490ee9 0x57413e88b501f2 0xf601e87ae812f 0x28603a807b070d))))) (q (q (q (q (w 0x1ec09e81270035 0x24f4200808900ea 0xb6c04b401b84ea 0x1d60ae884f0f5a) (w 0x5a03dc2070ee5 0x260098009001e 0x3e3c481010e09 0x4e0f681fb140d)) (q (w 0xf5a02bc0570261 0x2a627e809783c6 0x24f2020c0d90081 0x59405b40ab82d2) (w 0x2fe03f80b784ea 0x17e2070c8a3122d 0x1832078c3a1017e 0xcac21040f9888a))) (q (q (w 0x44e15e863a8223 0x1b7208bc0d90c19 0x122c1df411b8efe 0x29208fc41508ae) (w 0x49c05080170066 0x5943598141000e 0x21c13782f503e6 0x9a44f340078012)) (q (w 0x1b7c1f986a68067 0xcec1a082f0810f 0x296200800a8143 0x1332094c0090405) (w 0x24173412b8012 0x4d600483ba8267 0xf5209dc00905ad 0x2440d413f8012)))) (q (q (q (w 0x51600486b28283 0x1a5a004c009119d 0x4a20a3c03902f2 0xce019812b1076) (w 0x20ba095c333068d 0x334188414986de 0x3cc0ae88e7123e 0x1b8417183cb029a)) (q (w 0x1b7436a869500a6 0x14e35b861502ba 0x185407986fb0d99 0x442029c0530d6e) (w 0x14c36140cd882a 0x446248865080a7 0x1e220a7c8950dc1 0xb8c3d780f30482))) (q (q (w 0x1b5435b815d029a 0x14c0a786150d2a 0x127c3b540538d86 0x2d625e84bb016a) (w 0x1020a7c9ab0d51 0x24f4328404188ea 0x14c06c83ef04e6 0x516201814482a7)) (q (w 0xca0a9c0a502a5 0x1c06c86510112 0x1fc0b188ff0806 0xfbc10a87be800f) (w 0x3642008041027a 0x19440a7808902c6 0x17e403f80070dc2 0x1b74029811b02be))))))) (w 0xf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126458065264680),(1,2150187983144489047473890259042325),(2,10268442711),(3,9150665990447714181160),(4,1564844),(5,204),(6,257516917126375168417258946566),(7,562984041838747669),(8,1671303),(9,309518863065059534166198542389),(10,689131016530862120),(11,9798992004),(12,136905372401704),(13,596751481799333499039818096680),(17,1736825),(18,8322490464),(19,16107864185),(20,138548733771828),(21,4612163429127631929348),(22,2040039),(23,8744716073670656098356),(24,84118411313192),(26,9113736524086650372148),(28,828746454008995975),(30,562996137070862360),(31,262468677726265576030675836946),(32,8855396534813774258321),(33,68723033874473),(34,8322211925),(35,14456794668666924536489712367167520786),(36,2550308883),(37,7859236316688711581841),(38,9298194909239468957721),(39,136901613223976),(40,1671221),(41,136349643374645),(42,10268639318),(43,563008231094689817),(44,16175128711),(45,8892123365033620152453),(47,62129319518244),(49,62128917282895),(50,238713322386694149),(51,8053940326),(58,32040334685952308592975892),(59,84121834545192),(61,1819512527802212389),(62,84121834528808),(64,9187564043775398584360),(66,16980582486),(67,9298239993615932465245),(69,139102516093015),(70,309517050192924520726537773073),(71,4058752127208035762239),(72,950362886475251764),(74,101165338116148),(75,9335169511112810332201),(76,8744801627218558124072),(77,3959857172),(78,1135039605570347047),(79,131947905597465),(80,2150190460838805019495259122638869),(81,562997787814699032),(82,1810645),(84,9335011851588667342889),(85,8892253978218906919048),(86,97868145918004),(87,945858736152543379),(90,1393950400152392780323234950205615741388472368),(91,132500883046440),(93,118761551667348),(95,132501419991080),(96,66527433515093),(97,3910993498993204699140),(98,1253472),(99,17614360195764927892965315670062587908),(100,8855283933274593697844),(101,828752501658509364),(102,129757875568680),(103,257511477366028790703314886677),(104,68177841971287),(105,65288783381669163500478504),(106,995412621409099829),(107,10268876852),(109,563017027187785773),(110,81916367994905),(111,117108257234996),(112,76473450484245893477793956),(113,117108122943621),(114,14295408692),(115,116556286443604),(117,110016861775406172570353708),(118,15089828501747556081668),(119,3910993494594889752597),(120,74962292835867257031237672),(124,1035911484763086872),(125,9076870068535265255449),(126,786456),(130,508963389251969049),(136,1139547061341560952),(137,1121528808567382057),(138,7584096273),(139,1035945022283628568),(140,262469584605138265085242023954),(141,1117024657037074464),(143,9335137995806527103001),(145,32040334640914662447964164),(148,12483674284),(149,9187041551992796651560),(150,309519165997400627436425879556),(152,68723637919785),(153,12685000756),(154,132503030603828),(155,131948576833633),(156,18611443545973559436378147083843215378),(157,11678351412),(159,828757999954894900),(160,1153060609606721710),(161,1044959371517657128),(162,1139527815391248529),(163,614073875718630197164890005624),(164,57180846399496),(165,136905372147752),(166,68725987041312),(168,68725986926624),(169,41875712501558035749794035330047737909),(172,10201727009),(173,68725986992145),(182,37782842964545845110054937),(183,13429792697192867651637),(186,15053011584692426702852),(189,882795697186939013),(196,5838807047),(198,70125704383946569150660660),(199,11073388584),(203,11074052148),(204,774709854475821097),(211,3763527633344072458260),(212,96218475716648),(213,127005338427432),(214,62128917020689),(217,136351857418281),(218,34088887427113),(224,508963388110790697),(231,57181517570055),(234,1787976885251268612),(237,468400752277356569),(238,1648378493358686261),(241,136351858229289),(242,8560118003803140194344),(244,8560118009300698333224),(247,53330340872217),(248,1769972931565568044),(250,7674633752568625463336),(252,3910988990995329368068),(260,29140346839060),(261,68723033874464),(264,2147688455),(265,959349193935314996),(269,31435871731116693440888848),(271,68725651185684),(272,508963939410436175),(273,8560307158835512164500),(278,262469585564328421222688948245),(280,1044962122310926470),(281,7449518127),(283,4464621016579626623017),(285,9335169478127395151992),(291,6510207008),(292,12013690932),(295,136901614051368),(300,563012081197359145),(301,1819512527802212369),(305,1116954836974510097),(308,97318524297256),(310,14647178713120188342281),(315,17614360195764928003663795611616092181),(316,139104396042404),(320,127007888285736),(324,12684992564),(325,9445854489604351270952),(327,4990062091780815244786372289306632),(328,136901614051380),(329,68725651234869),(332,5608368711287790272536),(333,103911432462368),(335,103916265316404),(340,846777896022474804),(343,16980582640),(346,9334737114967692730421),(348,101715093651496),(350,101715026550825),(351,2535563673064448460005832286011417),(352,136905372803112),(353,16980090932),(354,10268893316),(355,1117024664621465641),(356,2150190453584585937943940529537028),(357,76473782453516197484568637),(358,139103656943718),(362,4575283464424686731308),(373,53330340814865),(374,16979533920),(377,1121531561642491944),(379,1022420481855488052),(385,6912925737),(393,70126183868674899044253736),(394,11953958580309222031364),(395,262474421489161483201370275844),(397,139102718173331),(398,16175145000),(405,15638257704),(408,1613957),(409,16712015912),(410,132506789404712),(415,1022418281489924148),(419,1044903839536947253),(420,3099332256699643002901),(423,1139529467276443700),(431,468430991934169110),(432,15053020595190753755202),(434,53330475032593),(452,1842040974185308206),(453,97927087034389872708780102),(457,2535563673064448460001983190007833),(480,140754468642868),(504,132506990731460),(509,5838979091),(511,8117526774614708133940),(514,9482766002593492795444),(524,1139547610493386904),(525,1085495068713132084),(556,950360687451996212),(569,468430991934496847),(572,238718270792998917),(573,508966138500743209),(574,508963939007438885),(579,1639371844329504812),(580,468412297619251205),(584,139104395894989),(589,1135039063399170220),(594,1648378493358686254),(595,8560172056894273388596),(607,1112490274037334068),(609,3910993494594889752580),(610,136905372147764),(611,279808000370424893023302664236),(613,56630687973383),(623,16980222140),(639,68725987041360),(649,140754468700333),(665,47831507533849),(670,6107619350),(685,47833453936665),(690,1823994134176776196),(692,1842008532686258180),(695,3350793),(711,252559716987521837668862312452),(712,14352044320389790793794),(717,9261310487124506099878),(718,11953958580309893677126),(720,3252549),(722,959356890315292805),(723,14942340130748496445506),(724,14610298737421724516418),(730,689131017068421206),(733,277332120402534598015944507438),(747,544974042382540825),(748,80273342496854),(766,139104932790456),(770,54429382639636),(783,9298280511169976664088),(787,2150098842092227130141894210797572),(790,3099161102320341663748),(797,16712081592),(808,16644669560),(814,139104060407996),(819,508963937866588197),(825,8389484597),(834,3099323249499515797510),(843,1116972980930379896),(845,62128917282841),(850,47834460495897),(881,6912925778),(883,1139548160517644476),(893,6912925718),(895,1010196854899879905402200621122),(897,77380587629354832205881492),(903,139104932954332),(904,75263491412736369029726356),(909,139104932823228),(921,972861642084851847),(922,84122639433780),(923,47832111587335),(927,1677885457),(930,84122774044758),(933,9187433413538822389784),(939,2150190453584290749503065928286212),(941,262470492258846274375257702404),(943,508963939007627272),(948,4026966052),(953,222108462866476),(954,8389042212),(956,7584096348),(960,62126433837088),(961,62128917282848),(962,53330475188249),(963,563003283896442905),(964,68723637919776),(965,6510313489),(968,62125158744072),(969,62125158744089),(972,5839044633),(973,3557081110),(975,68725181423641),(979,60480119693399),(980,57177356402705),(982,4026966036),(983,8389042196),(984,508963939007643716),(992,1121528813534683332),(993,1139548159443697837),(994,6912925721),(995,508967237542346793),(997,9187586561773267255448),(999,68725986992160),(1000,990879888885047436),(1001,1153060609338491070),(1002,238708374114467845),(1003,972894631594008597),(1004,7584096281),(1007,47833453740057),(1008,1044959372659425413),(1012,794641),(1015,15089733919008555704326),(1016,1787965337627713540),(1018,855771900198150286),(1020,6789122479188066099209),(1029,972894630654484501),(1050,131948912369735),(1056,6510313497),(1058,1745093),(1062,131956831232041),(1063,29139205824517),(1064,62129588469808),(1067,16712081624),(1069,468430992672604201),(1071,47831507476500),(1073,16175128647),(1075,22542136057878),(1076,16912310325),(1080,4169428084752130580505),(1087,22542136057876),(1093,139104395952316),(1097,3221610528),(1098,139104865886328),(1101,21442624430087),(1109,1153058960071073967),(1114,6912622639),(1115,468430992672440327),(1116,17614360195764927892965315670062546948),(1119,1974503),(1122,544992182982221832),(1130,16980517077),(1135,6912925781),(1142,563012082338537497),(1143,53327991848980),(1144,129757943185621),(1148,67),(1151,139104865648760),(1156,139104731668655),(1167,5839118358),(1168,1135033558257049705),(1171,120960776315027),(1175,1135039063399170237),(1176,1135039055815188585),(1179,56630687506451),(1185,66498779058369930172432454),(1188,1035880696692154393),(1189,126450279981081),(1201,5838782483),(1202,15089819494550180372486),(1204,13691453464),(1209,74961223064344564316946580),(1210,1819512527668027438),(1214,8560280159230396498068),(1215,563000534513369133),(1216,131957436235919),(1219,1130524467044843668),(1224,972878684850651272),(1226,53329065615382),(1237,68727060832341),(1238,56630687637529),(1239,1022438075987951764),(1243,9187559531922454118424),(1249,163426221028544491710826299398),(1253,1819512527600820256),(1255,468427693399597124),(1260,7010550962617083674769),(1262,47832916992025),(1268,4161232934),(1270,56629010014249),(1273,56628405936150),(1274,463918593932075033),(1276,468430989316923400),(1278,1153058959534121150),(1283,68726724976693),(1299,120960776315013),(1300,1116976830361927800),(1302,554003234286264358),(1303,76171182117836390177013924),(1318,468427692124217361),(1326,855768051907453070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x51c18080930fe9 0x57c2fc823b028a 0x1c0d981630236 0xce02988ff01b2) (w 0x1a03fc1d503f1 0x1b8417186dd0f02 0x261c4fe411b8066 0x1944366832d0802)) (q (w 0x4c417c82fb098e 0x1f1c12c8481093a 0x1a5406c84ff08f6 0x114c130839f00a6) (w 0x1c01986e10aae 0x1e451441318dba 0x2c44b98125028b 0xf840a7c3f3043e))) (q (q (w 0x57c2fc81310d52 0x14c0d981630236 0x1e01986e1000e 0xb8c3c4825b0621) (w 0x14c078840c8067 0xb8c4e540f1800e 0x4c60a885a68237 0x3a404487d1028d)) (q (w 0x58c48f8651014a 0x5342fc813101b2 0x1b5434a811b0fd2 0x1b8407881b300a6) (w 0x46e35b8007112a 0x17e409281450241 0xfcc10f82eb0162 0x6cc08d86a907c2)))) (q (q (q (w 0x1b84171816301e2 0x3c60038053112a 0x17e400380bf00a5 0x54a08dc0f102be) (w 0x55c02980790106 0x1c088815f0bf2 0x224200813c800f 0x1c34b81270ca2)) (q (w 0x55c02980d90072 0x6cc078815f0bf2 0x53c02240078236 0x6cc00386a907c2) (w 0x55c0af85f90236 0x1b0c35b805301e2 0x14e22689f8800f 0x1ae202ac0550c11))) (q (q (w 0x544c84079810a 0x45c12783df0636 0x1aec36787d90c1a 0x1e43e28015805a) (w 0x93c3884085800e 0x7d40aa8159025e 0x1f4c1bc83851302 0x55c01680090016)) (q (w 0x144c387871b09ee 0x14742a781410806 0x1bec074839f081a 0x3f40038079002a) (w 0x58c0694015810a 0x187c06c83df0113 0x1c04280150c2e 0x57414d871a802b))))) (q (q (q (q (w 0x21600a80070806 0xb404288710d9d 0x21600a800700f2 0x1c03c802d1291) (w 0x1c0a042c015010a 0x183408b83df0a9e 0x34e2018007005a 0x1a4250862d0c4d)) (q (w 0x3dc02980f50f8e 0x27cc074c8f904c2 0x34c223885101e3 0x9840038079008a) (w 0x34e04280fd002a 0x3a401689f30d9d 0x1b6401686cf008a 0x5404280fd01a6))) (q (q (w 0x1aaa00ac00700f2 0x1e40228015055e 0xabc36f4015800e 0x560038015010b) (w 0x1aea044c24f0111 0x1f64356802d0f8a 0x20d43cc40d3800e 0x1ad4003802d0d96)) (q (w 0xf7c04440e981a6 0x226016860d022e 0x16742cf82210b21 0xcf430788f90223) (w 0x1de41fa839f09fe 0xef401680f90c1a 0xf7c00a80fd00aa 0x1c207cc0e9000e)))) (q (q (q (w 0xd642d1801f0ade 0x5c01d87b10b3a 0x249c1cf83bd144e 0x11141f483f5035a) (w 0xb8c0448779067a 0x3f400a8055000e 0x2d200fc0f901d2 0x1de41fa833d073e)) (q (w 0x9841cf88f909fe 0xf7c306803b8c1e 0x1541de8007005a 0x7c07480fd002a) (w 0x22605d800a80e3 0x15205ac02d022e 0x1c016884d0076 0x364044403b802a))) (q (q (w 0x3f405a803b01f3 0x213403883bd01d2 0x7e003802d003e 0x7c4db80f90c25) (w 0x7e1de80e9000e 0x1c016812b0d41 0x34c07e8015003e 0x13fc1fa81108077)) (q (w 0xcf422288f90ef2 0x5433988df073e 0xec069805501fa 0x7c4d586a08077) (w 0x1c600a8007005a 0x1c400a867301e1 0x1c402a88df00aa 0xee06980fd0076)))))) (q (q (q (q (q (w 0x25942e5897f01d5 0xb8c1d7827d0996 0x1a4401686cb043e 0x1c35a86a7010e) (w 0x7c00a85230d82 0x1ebc03c40158076 0x6c005401f800e 0xcc2f781650037)) (q (w 0x2c405c80b30aca 0x1ab40ae8211003e 0x1e4358867f002a 0x44a00fc0070d3a) (w 0x54003801f01fe 0x7c3cf8078803f 0x24240a0401f800e 0x5340a883608067))) (q (q (w 0xca01dc0f3123e 0x1c600a80338a3a 0x17403580b70bf5 0x1b140ae80f3021a) (w 0x1c600f801500e2 0x1c2043c4190d55 0xb0407f808709ee 0xea038c007002a)) (q (w 0x57410887ef0ce6 0x17c201dc01f11f2 0x43402e806b016e 0x6c0ac406b81e6) (w 0x2c401d806b02ae 0x7c00a80ff0f5e 0xda418b87988037 0x53405c80b30016)))) (q (q (q (w 0x1a8c34f815d11de 0x3cc038801b0d42 0x6e003802d003e 0x154c00d86a5003d) (w 0x1f0200dc015000e 0x5200fc00b108a 0x6c15e80070c76 0x3b40ba401b81fe)) (q (w 0x1ae1ef828a8077 0x1c607a80f70d09 0x183435083df0101 0x52040c2c1005a) (w 0xf7402a408791aa 0x185c17180710036 0x154040833d010e 0x6c2a982c100d6))) (q (q (w 0x181a035c007002a 0x5400d806b0296 0x13a400f406b800e 0x1a841ef8856803f) (w 0x5400d802d0c1a 0x1540358303000e 0x118c1a3406b8036 0x1540228015000e)) (q (w 0x6c07e806b0036 0xd040308358800f 0x163c0ae889a802b 0xadc05c80b3045e) (w 0x9f40d380f313ba 0x6e3ec86910d6a 0x1e0a030c2cd0d9d 0xc940ae887f1016))))) (q (q (q (q (w 0x13f41f280270ebe 0x1c00d845500de 0x57447c839280d7 0x1ac35a82b50dbe) (w 0x1c00d8455026e 0x1ad404586de8037 0x1ae00380270fb2 0x168413687d50629)) (q (w 0x544123814d0b52 0x57419e80070892 0x1ac04f81050d22 0x112409b8027077a) (w 0xf7200dc0070036 0x2cc3cd822f008e 0x1a0c0d380f313ba 0x1af402b801b0d5a))) (q (q (w 0x1c00d82ed0d8a 0x6e00d86ad0f8a 0xef414c83bd0145 0x6c0038609004e) (w 0x9e1f687788037 0x5ba01dc1030075 0x5b43f782930b96 0xca023c85f0312)) (q (w 0x1abc35c855109f6 0xcc01180068067 0x12a407d40338036 0x184035c33509f6) (w 0xce003801b0066 0x8643e183370b35 0x66420185d70336 0xdc34e8325037a)))) (q (q (q (w 0x47c22b83f102fa 0x115420a848b04f2 0x1abc35c800700de 0xea01bc0330036) (w 0x21fc032886710c6 0x23e422a801b02ba 0xdc03080450066 0xdc15a86c5000e)) (q (w 0x19cc2614033800e 0x7bc1038787109e 0x1ab40ae82e30eea 0xdc3398056806f) (w 0x57415f40378066 0x19cc17186870d76 0xdc019801b00d6 0x23e433980468077))) (q (q (w 0x12cc01980370076 0x9f413b40338036 0xa4c1f68012806f 0x121c1f6852a8027) (w 0x10d40a885c70142 0x8cc08087f1145a 0x112445c82c90346 0x9f405980b9000e)) (q (w 0xe3c00a89c28077 0x281c14983730026 0x1c224803b05be 0xd82009c27d0166) (w 0x1fbc21785a30716 0x14541fa88b70142 0x4c06d897f09a6 0x9f405e80070892))))))) (q (q (q (q (q (q (w 0x9f445a80c68027 0x960128006802b 0x1ac43d7803300ea 0x7bc03d87848077) (w 0x8442b289750ed2 0x9f445a802502ba 0x2e4012c67f0d62 0x1ac400940478166)) (q (w 0x5241fc40138cfe 0x69428a87ef0b72 0xdc3cd80db12fe 0xac17d8101020e) (w 0x112413e88b5001e 0x4c05c80bd000e 0x1ac433f803b008e 0x1f14019801b0966))) (q (q (w 0x8240ed400f8066 0x11e400a401382fe 0x4c358809b04fa 0x23e401984490216) (w 0x4e007806f000e 0x2e435880570049 0x3c01980130166 0x3e019800f13ea)) (q (w 0x22fc30640138c12 0x1b8a00ac00f0036 0x6e13e80db09aa 0x1d5c09183fb0d09) (w 0x73c3d787750042 0x112406088f904fa 0xa6430782e3000e 0x1124009800f0182)))) (q (q (q (w 0xa6400d8007002a 0x5422480130182 0x1ac2007c00f000e 0xfd437f401381a2) (w 0x6e06c800e802b 0x4a2012c0c5001d 0x49c0d580af0446 0xa0400b82310772)) (q (w 0x28a015c32b082a 0x8b2019c00f01fe 0x24c436f839f0cce 0x21a4019800f01fe) (w 0x1c13e8297052a 0xee025800a806f 0x6c16c85fb02c6 0x22fc36f8037022a))) (q (q (w 0x941de800f0066 0x126a00dc0070116 0x130c1968205117e 0x8401e8423019a) (w 0x148c3ba87af02fa 0x1ac41de800f01fe 0xde19584150036 0x113c1cf86670005)) (q (w 0xa5c0be82790d6a 0x9f400780ff052a 0x1c21480250d62 0xac26f80108007) (w 0xc16c80d902c6 0xa041de800f058a 0x8c00d80370d72 0xef40194003800e))))) (q (q (q (q (w 0xe7c1cb85ba8023 0x1fa41da821b08e6 0x18445a86e30f4e 0x23e443480111242) (w 0x9f4001800f01fe 0x3c06280070116 0x1ebc07787748023 0x6e00780ff007a)) (q (w 0x17bc33380bf0d69 0x25fc105815f080e 0xef400787750036 0x1abc22486b104fa) (w 0x6e00380030022 0x35444582cb0d69 0x1474003844905b2 0x3fc26183488057))) (q (q (w 0x8435883bd001e 0xac13e82970ed2 0xc357801b0d72 0x11f435a401b8022) (w 0xc440af85ef017e 0x6c1708769040e 0x443578449001e 0x4435680070006)) (q (w 0x600380030002 0x216c08c800d0c09 0x22d419e896305f6 0x3fc030809d13da) (w 0x1ae439b8013001e 0x22fc000827d000e 0x142001c6df077a 0xc04586b50922)))) (q (q (q (w 0x20c0714003800e 0xa3a006c00f058a 0x3408e805d082a 0x45424e84fb0bf6) (w 0xe7c07887c700c2 0x98400980ff0d72 0x3640b183bd0002 0x772006c00f000e)) (q (w 0xb542e681a106ba 0xfc17d81f10092 0x1eb43b481b502fe 0x8dc23f865d05b2) (w 0x100c1cf87c708f6 0x3fc0018261001a 0x6cc1de8013001e 0x94003800109fa))) (q (q (w 0x16d42d285d88007 0x5f401c803f014e 0x1ebc17587690bde 0x3c07f80d905c6) (w 0x40218673077a 0xc00081b30066 0x31400384fd077a 0x11540038023001e)) (q (w 0xa2000c001000e 0x1b9a001c00111aa 0x11fc28e80010586 0x1ad422a839f08f6) (w 0xc400180c50116 0xe00080290116 0x416184df0ca1 0xf7c14885fc800f)))))) (q (q (q (q (q (w 0xa40018001000e 0x14f409c40038002 0x156c17e808f126e 0x3cc48f8449067a) (w 0x1c45f8060800f 0x1ae400186170d32 0x1f1435c40078966 0x1f5a006c0030c2e)) (q (w 0x24bc34d8109005e 0x3340a1837d07ca 0x3403084150656 0x1b7c0ae84fd031e) (w 0x185c35c80f3000e 0x57429980010006 0x1b1435c80030c2e 0xb0c048834e800f))) (q (q (w 0x361f2800101ca 0xc000818f09fa 0x4054400f800e 0x1e00780070006) (w 0x3e000804f05e5 0x63c37080030019 0x1b82006c001000e 0x1c0068003012e)) (q (w 0x1740f240078002 0xcf43ef83590336 0x18ec36f839f088a 0x63c362802d0d9e) (w 0x1e40008333009e 0x3600380030c2e 0xc30b804d00f1 0xe0068007005a)))) (q (q (q (w 0xc003854f0781 0xbdc21040038002 0x360008212800f 0x4600081970b49) (w 0x116442280a507fd 0x406f82b9031e 0x2e055800a8027 0x16c3a2800d0b6a)) (q (w 0x58c06f85ef026a 0x1224061401b8002 0x293412f87a905ca 0x1ac400d836505d6) (w 0x1ab4000800308aa 0x4b406189e88037 0x17c0e088c5003a 0x7600082610342))) (q (q (w 0xec422829f0849 0x7435784150002 0x58c23f80950bde 0xe7c131825908f6) (w 0xc22a86b101be 0x1ab4000801b0d6a 0x5c039800a8037 0x4d402d82c5001a)) (q (w 0x2e000816301be 0x261c257830113f9 0xec42280a50266 0x2c2f9401d8002) (w 0x22fc47c86c7011a 0x1154001801b0606 0x2944d788f08043 0xe7c23d847f108a))))) (q (q (q (q (w 0x17da012c2c70d96 0x40b180df003a 0x1a43b9807e8053 0x273c3af85a90b4e) (w 0xfa44a1402b91f2 0x12243ad80630672 0x96423d84810056 0xa4130839f004e)) (q (w 0xef40468303004a 0x148c2ab80df11f2 0x6c22a8021026e 0x1400080030026) (w 0x14a002c0130036 0x17e200dc06d04be 0x1f82005c01b0016 0x1a5a010c001032e))) (q (q (w 0x115c0108a29001a 0x2c366841500b2 0x25f2005c00101be 0x1041968401053e) (w 0x44514811d0ca2 0x14c16385f900ba 0x58c06f84290036 0x3600086dd04c2)) (q (w 0x174c25d88930949 0x91c1fa83ed0b4e 0x114c47c815f0f16 0x17e2008c39f04c2) (w 0x343668011003a 0x2c2ab86dd02c6 0x37c0018523018a 0x4c00280010daa)))) (q (q (q (w 0x39405d8968800b 0x16000800507ca 0x2e00080e50111 0x1600280ff07ca) (w 0x2b2006c4f10835 0x152008c00101ca 0x12fa009c00509fa 0x63c027800f01ca)) (q (w 0x12007c001000a 0x1e4c35a401b90ae 0x1abc00781a10036 0x6e002802d0026) (w 0x4002804f0031 0xcb449784208033 0xc29184a7067e 0x63400c80e50002))) (q (q (w 0x63c02783330033 0x6e00080050036 0x14231800d0021 0x7c455400d8002) (w 0x142a9800d0276 0x1e4435a400d8002 0x68403784f7001a 0x1401686af0036)) (q (w 0x63c00c40118026 0x140278333001e 0x13dc006400f8002 0x543bc400d800a) (w 0x1f1c034849f0ad2 0x344db82610f22 0x6841af80f701ea 0x183c30680fd089a)))))))) (q (q (q (q (q (w 0xc1de800b07be 0x14016801111f2 0xe24188400b801e 0x26b40054013802a) (w 0x4a00ac00f0022 0x1a6c48f81bf033a 0x23e40ae884d00de 0x19c008800b01e6)) (q (w 0x1b2c007826109fa 0x34002802d002a 0xb400a86bb0006 0x1f41894003800a) (w 0x6a409f4005802e 0x32c002807703ca 0x2e0018022800b 0x3600180230d6d))) (q (q (w 0x2b409d800913b1 0x5c5148249024e 0x35c09a873300b6 0x112007c00102c6) (w 0x4600186a902b6 0xf84008800f0bf1 0x2c00680030c2a 0x85404c8006801f)) (q (w 0x1e000818f03d2 0xfcc00787790db9 0xc00586a9008a 0xb0c070400d801a) (w 0xfa41f986e10916 0xc740c780030d52 0x57436e840b0002 0x14fc06e8404801f)))) (q (q (q (w 0x1b8424582c30a82 0xc35483e907e6 0x78c420800102ba 0x2c36e800f01fe) (w 0x11435b400f801a 0x4600580030d52 0x4400188ed0d51 0x2e006800b001e)) (q (w 0x1312006c04500a9 0x215a007c00b0002 0xc007801187c6 0xccc002400f8016) (w 0x237c02a4005831e 0x3c35386cb0027 0x2c27e802d0006 0xc07f8010801f))) (q (q (w 0x28ba008c00b001e 0xaa419f84a70512 0x4ea00ac0010162 0x1740f4800704d2) (w 0x5439f810f0bee 0x148c0c7804f0666 0x3c008808502ba 0x2652003c0010016)) (q (w 0x21340d0887f019e 0xb4365815d000e 0x4447c800b001e 0xb400240078002) (w 0xc00586070e96 0x1fe402940058002 0x1cd40b1805506be 0x181c222800504c2))))) (q (q (q (w 0x13f400180e70e96 0x16000800b000e 0x1400584fd0019 0x5ea006c0050f9e) (w 0x3e00081970662 0x3c00b82c514b9 0xa2409980090126 0x35c25980390192)) (q (w 0x237c2f940098002 0xb414880550012 0x57c003800b09fa 0x260008005001a) (w 0x13c19980350f95 0x60008003031e 0xb400480130c19 0x16002800b09fa))) (q (q (w 0x12000c0ff0001 0x3f4002c0070fb2 0x1401186c2800f 0x400340038006) (w 0x144a540018006 0x40038003005a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h96 h100 h111 h114 h122 h127 h188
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u50 := (R u114 Z2541 114)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596418 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1073 85),(R u78 Z2373 78),Z3922⟩,⟨(R Z190 u100 100),(R u57 Z1245 57),Z2767,(R Z4084 u107 107)⟩,⟨Z566,(R u127 (R u79 Z1599 79) 127),Z3095,Z566⟩,⟨Z897,(R u101 Z1939 101),Z3473,Z897⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R (R u114 Z2589 114) u122 122),Z3989⟩,⟨Z403,Z1328,Z2813,Z4117⟩,⟨Z614,(R u101 (R u65 Z1703 65) 101),(R u127 (R u121 Z3144 121) 127),Z614⟩,⟨(R u27 Z945 27),(R u36 Z2029 36),Z3635,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),Z2647,Z4009⟩,⟨(R Z480 u14 14),Z1440,Z2900,(R Z4137 u112 112)⟩,⟨(R u78 Z721 78),(R u36 Z1775 36),(R Z3210 u122 122),(R u78 Z721 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3774,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1200 32),Z2682,Z4031⟩,⟨(R u78 Z502 78),(R u32 Z1511 32),(R u121 Z2935 121),Z4165⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),Z3322,(R (R Z799 u14 14) u15 15)⟩,⟨Z1037,(R (R (R Z2270 u100 100) u107 107) u112 112),Z3895,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),(R Z3930 u107 107)⟩,⟨(R u78 Z288 78),(R u121 Z1271 121),(R Z2778 u50 50),Z4090⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1620 32),(R Z3099 u122 122),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z921,(R u37 Z1959 37),Z3496,Z921⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1130 21),Z2594,Z3995⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),(R u127 Z2837 127),Z4121⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1727 36),Z3178,(R u79 (R u78 Z647 78) 79)⟩,⟨Z968,Z2053,Z3665,Z968⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1170 85),(R u36 Z2655 36),Z4013⟩,⟨(R u78 Z486 78),Z1447,Z2907,Z4149⟩,⟨(R u111 (R u79 Z757 79) 111),(R u36 Z1819 36),(R u127 (R u111 Z3247 111) 127),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1020,Z2152,Z3816,Z1020⟩⟩,⟨⟨(R u36 Z157 36),Z1214,Z2691,Z4039⟩,⟨Z512,(R u78 Z1532 78),(R u121 Z2939 121),Z512⟩,⟨(R u78 Z814 78),Z1905,Z3327,(R u78 Z814 78)⟩,⟨Z1041,Z2329,Z3901,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),Z2488,Z3935⟩,⟨(R u79 Z331 79),Z1293,Z2793,Z4095⟩,⟨Z599,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z3104 u122 122),Z599⟩,⟨(R u114 Z925 114),(R u36 Z2017 36),Z3517,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1141 21),(R (R Z2616 u59 59) u179 179),(R Z3999 u112 112)⟩,⟨Z459,(R u27 Z1358 27),(R Z2855 u103 103),(R Z4127 u107 107)⟩,⟨(R u78 Z705 78),(R u114 Z1757 114),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z705 78)⟩,⟨(R Z988 u91 91),(R u57 Z2070 57),Z3689,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1187 32),Z2665,Z4021⟩,⟨(R u78 Z492 78),(R u85 Z1475 85),Z2911,Z4154⟩,⟨(R u111 (R u79 Z766 79) 111),(R u36 Z1831 36),(R u127 Z3292 127),(R u111 (R u79 Z766 79) 111)⟩,⟨Z1025,(R Z2167 u122 122),Z3823,Z1025⟩⟩,⟨⟨Z162,Z1221,(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z521,Z1544,(R u121 Z2943 121),Z521⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z3412,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2340,(R Z3909 u112 112),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),(R u114 Z2580 114),Z3981⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2798 114),Z4099⟩,⟨Z606,(R u37 (R u1 Z1677 1) 37),(R u57 Z3124 57),Z606⟩,⟨Z930,(R u36 Z2023 36),Z3525,Z930⟩⟩,⟨⟨Z87,(R Z1154 u151 151),Z2642,Z4005⟩,⟨Z473,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2881 u64 64) u184 184),(R Z4131 u107 107)⟩,⟨(R u78 Z717 78),(R u36 Z1770 36),(R Z3205 u122 122),(R u78 Z717 78)⟩,⟨Z1001,(R u121 Z2100 121),Z3749,Z1001⟩⟩,⟨⟨(R u65 Z130 65),Z1195,(R u114 Z2675 114),Z4027⟩,⟨(R u78 Z498 78),Z1500,(R u57 Z2926 57),Z4158⟩,⟨(R u32 Z794 32),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3317,(R u32 Z794 32)⟩,⟨Z1033,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3866,Z1033⟩⟩,⟨⟨Z178,(R Z1232 u96 96),(R u101 (R u85 Z2742 85) 101),Z4048⟩,⟨(R Z534 u15 15),Z1553,(R u121 Z3027 121),(R Z534 u15 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z3427,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1064 85),(R Z2351 u14 14),Z3915,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R u78 Z2374 78),Z3923⟩,⟨(R u78 Z284 78),(R u57 (R u27 Z1248 27) 57),Z2768,(R Z4085 u112 112)⟩,⟨Z567,(R u32 Z1608 32),Z3096,Z567⟩,⟨(R Z906 u50 50),(R u101 Z1940 101),Z3488,(R Z906 u50 50)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R (R u114 Z2591 114) u122 122),Z3990⟩,⟨Z404,(R Z1336 u122 122),(R Z2827 u63 63),Z4118⟩,⟨Z616,(R u101 (R u65 Z1704 65) 101),Z3158,Z616⟩,⟨(R u27 Z954 27),(R u36 Z2030 36),Z3641,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),Z2652,Z4010⟩,⟨(R Z481 u14 14),(R (R Z1441 u91 91) u96 96),Z2902,(R Z4138 u112 112)⟩,⟨(R u78 Z722 78),Z1782,(R u127 Z3239 127),(R u78 Z722 78)⟩,⟨Z1016,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3810,Z1016⟩⟩,⟨⟨(R u36 Z151 36),Z1201,(R u114 Z2684 114),Z4032⟩,⟨(R u78 Z503 78),(R u32 Z1513 32),(R u121 Z2936 121),(R u78 Z503 78)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1890 101),Z3323,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1038,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3898,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),(R Z3931 u112 112)⟩,⟨(R u78 Z290 78),(R u121 Z1280 121),(R u114 Z2790 114),Z4092⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z3100 u122 122),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),Z3498,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),Z2606,Z3996⟩,⟨(R u65 Z434 65),(R Z1340 u122 122),Z2839,Z4122⟩,⟨(R u78 Z650 78),(R Z1737 u50 50),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z650 78)⟩,⟨Z969,(R (R (R Z2058 u100 100) u103 103) u112 112),Z3666,Z969⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),Z2656,Z4014⟩,⟨Z488,(R u21 Z1449 21),Z2908,Z4150⟩,⟨(R u79 Z761 79),(R u36 Z1821 36),(R u127 (R u111 Z3251 111) 127),(R u79 Z761 79)⟩,⟨Z1022,Z2158,Z3817,Z1022⟩⟩,⟨⟨(R u36 Z159 36),Z1215,(R Z2698 u100 100),(R Z4040 u107 107)⟩,⟨(R u27 Z515 27),Z1533,(R u121 Z2940 121),(R u27 Z515 27)⟩,⟨Z830,(R u37 Z1906 37),Z3328,Z830⟩,⟨(R u21 Z1045 21),Z2330,Z3905,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),(R Z2511 u50 50),Z3936⟩,⟨(R u79 Z334 79),Z1305,Z2794,Z4096⟩,⟨Z600,Z1659,Z3105,Z600⟩,⟨Z926,Z2019,Z3519,Z926⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),(R (R Z2618 u59 59) u179 179),(R Z4000 u112 112)⟩,⟨Z462,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2859,(R Z4128 u107 107)⟩,⟨(R u78 Z707 78),(R u114 Z1758 114),Z3188,(R u78 Z707 78)⟩,⟨Z989,(R u57 Z2074 57),Z3742,Z989⟩⟩,⟨⟨(R u65 Z127 65),Z1189,(R u36 Z2666 36),Z4023⟩,⟨Z495,(R u85 Z1481 85),(R u57 Z2923 57),Z4155⟩,⟨(R u111 (R u79 Z768 79) 111),(R u36 Z1834 36),(R u127 Z3295 127),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1026,(R Z2168 u122 122),Z3824,Z1026⟩⟩,⟨⟨Z172,Z1224,(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨(R u27 Z522 27),(R u78 Z1545 78),(R u121 Z2944 121),(R u27 Z522 27)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z3417,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1060 85),Z2341,Z3911,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1108 85),(R u114 Z2583 114),Z3982⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2803,Z4100⟩,⟨Z611,(R u37 (R u1 Z1678 1) 37),(R Z3129 u63 63),Z611⟩,⟨Z936,Z2025,Z3546,Z936⟩⟩,⟨⟨Z88,(R u85 Z1156 85),Z2644,Z4006⟩,⟨Z474,Z1434,(R (R Z2884 u64 64) u184 184),(R Z4134 u112 112)⟩,⟨(R u78 Z718 78),(R u36 Z1771 36),(R Z3206 u122 122),(R u78 Z718 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2112 u107 107) u109 109),Z3756,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z139,(R u32 Z1196 32),(R u114 Z2677 114),Z4028⟩,⟨Z499,(R u32 Z1501 32),(R u57 Z2927 57),Z4159⟩,⟨Z795,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3318,Z795⟩,⟨Z1034,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3868,Z1034⟩⟩,⟨⟨Z179,Z1235,(R u101 (R u85 Z2745 85) 101),Z4081⟩,⟨(R u79 Z539 79),(R u32 (R u27 Z1554 27) 32),(R u127 (R u121 Z3036 121) 127),(R u79 Z539 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z3428,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1065 85),(R Z2353 u14 14),Z3916,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u78 Z2375 78),Z3927⟩,⟨Z286,(R u57 (R u27 Z1251 27) 57),Z2773,(R Z4086 u112 112)⟩,⟨Z570,(R u32 Z1609 32),Z3097,Z570⟩,⟨(R Z908 u50 50),(R u101 Z1941 101),Z3491,(R Z908 u50 50)⟩⟩,⟨⟨(R u1 Z45 1),Z1128,(R (R u114 Z2592 114) u122 122),Z3991⟩,⟨Z405,(R Z1337 u122 122),(R Z2830 u63 63),Z4119⟩,⟨Z617,Z1712,Z3167,Z617⟩,⟨(R u27 Z956 27),Z2031,Z3661,(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),(R u36 Z2653 36),Z4011⟩,⟨Z483,(R (R Z1442 u91 91) u96 96),Z2903,(R Z4139 u112 112)⟩,⟨(R u78 Z723 78),Z1785,(R u127 Z3242 127),(R u78 Z723 78)⟩,⟨Z1017,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3811,Z1017⟩⟩,⟨⟨Z155,(R u32 Z1202 32),(R u114 Z2686 114),Z4036⟩,⟨(R u78 Z504 78),(R u32 Z1515 32),(R u121 Z2937 121),(R u78 Z504 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1892 101),Z3325,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1039,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3899,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3933⟩,⟨(R u78 Z293 78),(R Z1282 u91 91),(R u114 Z2791 114),Z4093⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z3101 u122 122),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z923,Z2011,Z3500,Z923⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),Z2610,(R Z3997 u107 107)⟩,⟨(R u65 Z449 65),(R u27 Z1352 27),(R u127 Z2841 127),(R (R Z4124 u107 107) u112 112)⟩,⟨(R u78 Z702 78),(R u114 Z1755 114),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z702 78)⟩,⟨Z981,Z2064,Z3668,Z981⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R u36 Z2657 36),Z4017⟩,⟨Z489,(R u21 Z1452 21),Z2909,Z4151⟩,⟨(R u111 (R u79 Z763 79) 111),(R u36 Z1822 36),(R u127 Z3259 127),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1023,(R Z2164 u122 122),Z3820,Z1023⟩⟩,⟨⟨(R u36 Z160 36),Z1218,Z2700,(R Z4041 u112 112)⟩,⟨Z516,(R u78 Z1536 78),(R u121 Z2941 121),Z516⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z3352,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1046 21),Z2332,Z3907,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R u121 (R u114 Z2516 114) 121),Z3937⟩,⟨(R u79 Z343 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u114 Z2796 114),Z4097⟩,⟨Z601,(R u37 (R u1 Z1666 1) 37),(R u57 Z3111 57),Z601⟩,⟨(R u114 Z927 114),Z2020,Z3521,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1143 21),(R (R Z2619 u59 59) u179 179),Z4003⟩,⟨Z463,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2862,(R Z4129 u107 107)⟩,⟨(R u78 Z713 78),(R Z1760 u100 100),Z3200,(R u78 Z713 78)⟩,⟨Z990,(R u57 Z2076 57),Z3746,Z990⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1191 32),(R u36 Z2667 36),(R Z4024 u107 107)⟩,⟨(R u78 Z496 78),(R u85 Z1490 85),(R u57 Z2924 57),Z4156⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3301,(R u79 Z771 79)⟩,⟨Z1028,(R Z2169 u122 122),Z3825,Z1028⟩⟩,⟨⟨Z173,Z1227,(R u37 (R u21 Z2720 21) 37),Z4046⟩,⟨(R u27 Z528 27),(R u78 Z1546 78),(R (R u121 Z2945 121) u122 122),(R u27 Z528 27)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z3418,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1061 85),Z2343,Z3913,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),(R u114 Z2586 114),Z3983⟩,⟨Z400,Z1319,Z2806,(R Z4114 u107 107)⟩,⟨Z612,(R u101 (R u65 Z1692 65) 101),(R u127 (R u121 Z3132 121) 127),Z612⟩,⟨(R u27 Z941 27),Z2026,Z3613,(R u27 Z941 27)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),Z2645,Z4007⟩,⟨Z475,Z1435,(R (R Z2885 u64 64) u184 184),(R Z4135 u112 112)⟩,⟨(R u78 Z719 78),(R u36 Z1773 36),(R Z3207 u122 122),(R u78 Z719 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2117,Z3769,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z141,(R u32 Z1197 32),Z2678,Z4029⟩,⟨Z500,(R u32 Z1504 32),(R u57 Z2928 57),Z4162⟩,⟨(R u32 Z796 32),(R u37 Z1873 37),Z3319,(R u32 Z796 32)⟩,⟨Z1035,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3871,Z1035⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1239 27) 57),(R u101 (R u85 Z2746 85) 101),Z4082⟩,⟨(R u79 Z543 79),(R u32 (R u27 Z1558 27) 32),Z3052,(R u79 Z543 79)⟩,⟨Z883,(R u101 Z1937 101),Z3469,Z883⟩,⟨(R u85 Z1066 85),(R Z2354 u14 14),Z3920,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),Z2450,Z3929⟩,⟨(R u78 Z287 78),(R u121 Z1268 121),(R Z2776 u50 50),Z4089⟩,⟨Z576,(R u32 Z1614 32),Z3098,Z576⟩,⟨Z920,Z1957,Z3495,Z920⟩⟩,⟨⟨(R u65 Z62 65),Z1129,(R (R u114 Z2593 114) u122 122),Z3992⟩,⟨Z406,(R Z1338 u122 122),(R Z2832 u63 63),Z4120⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1723 36),Z3168,(R u79 (R u78 Z645 78) 79)⟩,⟨Z959,Z2035,Z3663,Z959⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),Z2654,Z4012⟩,⟨(R Z484 u14 14),(R (R Z1445 u91 91) u96 96),Z2906,Z4148⟩,⟨(R u79 Z753 79),(R (R (R Z1813 u100 100) u103 103) u107 107),(R u127 (R u111 Z3245 111) 127),(R u79 Z753 79)⟩,⟨Z1018,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3813,Z1018⟩⟩,⟨⟨(R u36 Z156 36),Z1205,(R u114 Z2688 114),Z4037⟩,⟨Z505,Z1518,(R u121 Z2938 121),Z505⟩,⟨(R u79 Z808 79),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3326,(R u79 Z808 79)⟩,⟨Z1040,(R u37 Z2284 37),Z3900,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3934⟩,⟨(R Z296 u69 69),Z1288,(R u114 Z2792 114),Z4094⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z3102 u122 122),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u114 Z924 114),(R u36 Z2016 36),Z3505,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R (R Z2615 u59 59) u179 179),(R Z3998 u107 107)⟩,⟨Z455,(R u27 Z1355 27),(R u127 Z2850 127),(R Z4126 u107 107)⟩,⟨(R u78 Z703 78),Z1756,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z703 78)⟩,⟨(R Z983 u91 91),(R u57 Z2067 57),Z3670,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u36 Z2664 36),Z4020⟩,⟨(R u78 Z491 78),(R u21 Z1456 21),Z2910,Z4152⟩,⟨(R u111 (R u79 Z765 79) 111),(R u36 Z1825 36),(R u127 Z3291 127),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1024,(R Z2166 u122 122),Z3821,Z1024⟩⟩,⟨⟨(R u36 Z161 36),Z1220,(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨(R u27 Z520 27),(R u78 Z1543 78),(R u121 Z2942 121),(R u27 Z520 27)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z3359,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1053 21),Z2335,(R Z3908 u107 107),(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),(R u114 Z2579 114),Z3938⟩,⟨(R (R Z349 u69 69) u103 103),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u114 Z2797 114),Z4098⟩,⟨Z604,(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),Z604⟩,⟨(R u114 Z929 114),(R u36 Z2022 36),Z3524,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),Z2641,Z4004⟩,⟨Z469,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2880 u64 64) u184 184),(R Z4130 u107 107)⟩,⟨(R u78 Z716 78),Z1765,Z3204,(R u78 Z716 78)⟩,⟨Z992,(R u57 Z2080 57),Z3747,Z992⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R u114 Z2674 114),(R Z4025 u112 112)⟩,⟨(R u78 Z497 78),Z1496,(R u57 Z2925 57),Z4157⟩,⟨Z777,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z3316 u96 96) u112 112),Z777⟩,⟨Z1031,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3854,Z1031⟩⟩,⟨⟨Z175,(R Z1230 u96 96),(R u101 (R u85 Z2736 85) 101),Z4047⟩,⟨(R u27 Z532 27),(R Z1548 u96 96),(R u127 (R u121 Z3026 121) 127),(R u27 Z532 27)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z3424,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1062 85),Z2346,Z3914,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1110 85),(R (R u114 Z2588 114) u122 122),Z3984⟩,⟨Z401,Z1325,Z2812,(R Z4115 u112 112)⟩,⟨Z613,(R u101 (R u65 Z1698 65) 101),(R u121 Z3138 121),Z613⟩,⟨(R u27 Z944 27),(R u36 Z2028 36),Z3632,(R u27 Z944 27)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),Z2646,Z4008⟩,⟨Z479,Z1436,Z2887,(R Z4136 u112 112)⟩,⟨(R u78 Z720 78),(R u36 Z1774 36),(R Z3209 u122 122),(R u78 Z720 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2135,Z3773,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z149,(R u32 Z1199 32),Z2680,Z4030⟩,⟨Z501,Z1507,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4163⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),Z3321,(R u32 Z797 32)⟩,⟨Z1036,Z2265,Z3872,Z1036⟩⟩,⟨⟨Z184,(R u57 Z1242 57),Z2753,(R Z4083 u107 107)⟩,⟨Z565,(R u127 (R u79 Z1595 79) 127),Z3087,Z565⟩,⟨Z894,(R u101 Z1938 101),Z3470,Z894⟩,⟨(R u85 Z1068 85),Z2372,Z3921,(R u85 Z1068 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
