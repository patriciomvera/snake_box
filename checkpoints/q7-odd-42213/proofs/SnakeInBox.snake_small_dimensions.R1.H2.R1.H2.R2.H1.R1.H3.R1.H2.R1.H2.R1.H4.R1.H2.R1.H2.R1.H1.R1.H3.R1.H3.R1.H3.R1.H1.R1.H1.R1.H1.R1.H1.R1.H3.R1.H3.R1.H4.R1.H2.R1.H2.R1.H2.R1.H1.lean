import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2722149 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 7449731143) (lf 17248936159)) (node (lf 13758505101) (lf 3691405331) (lf 999917878962077846) (lf 3309885)) (node (lf 47832446984211) (lf 12685107381) (lf 1062977070778040484) (lf 876568)) (node (lf 35736342700049) (lf 5704884293) (lf 1067481769849749676) (lf 136351656640566))) (node (node (lf 2483101701) (lf 7315365933) (lf 5839167571) (lf 3162371)) (node (lf 97316511015053) (lf 32988905898004) (lf 68725718605909) (lf 3293515)) (node (lf 18143619751945) (lf 35738356211759) (lf 127008828350631) (lf 14228414548)) (node (lf 1466531) (lf 6912860231) (lf 7248609328) (lf 15302418532))) (node (node (lf 1105927) (lf 7449468967) (lf 50583239688212) (lf 3326229)) (node (lf 12013707411) (lf 104465887019158) (lf 6376054863) (lf 3309935)) (node (lf 14832328845) (lf 12819292335) (lf 8121032805) (lf 12886278208)) (node (lf 125906229436549) (lf 4698177544) (lf 141303956185305) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 4362477585) (lf 52232641470487) (lf 3309863)) (node (lf 10182981044251920580612) (lf 16845856923) (lf 106993846205060452603936802) (lf 125353990062096)) (node (lf 12819112087) (lf 869299194305052832) (lf 1958123) (lf 117659824472116)) (node (lf 127005875364007) (lf 6241755205) (lf 2072701) (lf 16644923512)))) (node (node (node (lf 1106053) (lf 1433763) (lf 16040730831) (lf 16846282943)) (node (lf 918828891648401540) (lf 12148170899) (lf 16644776150) (lf 3350935)) (node (lf 10256777044238822162438) (lf 12953559221) (lf 1892455) (lf 1376291)) (node (lf 1297071879269580816) (lf 6778560517) (lf 7449927727) (lf 116561118134336))) (node (node (lf 4630683653) (lf 12684992677) (lf 5839151123) (lf 3252619)) (node (lf 7674566190327676371080) (lf 99517749035156) (lf 68725718556749) (lf 3277149)) (node (lf 17593863946248) (lf 12953575611) (lf 1044962122311188646) (lf 15302156388)) (node (lf 55528894275589) (lf 6912794631) (lf 811091) (lf 1597547))) (node (node (lf 2617434119) (lf 16040468655) (lf 117112149942421) (lf 3195163)) (node (lf 14161207443) (lf 1531963) (lf 1827035) (lf 3219847)) (node (lf 12684796045) (lf 35738356260913) (lf 136904835915945) (lf 14362673238)) (node (lf 8412526040113556504708) (lf 647245) (lf 16712007896) (lf 136353804124246))) (node (node (lf 13745036271621) (lf 106114751783057) (lf 47834259308566) (lf 3244331)) (node (lf 117110136283283) (lf 68723839311931) (lf 59930162520133) (lf 286744)) (node (lf 14966546583) (lf 1153027620231053472) (lf 8389501029) (lf 15772057652)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 68727664902204) (lf 8486322024707295297670)))) (node (node (node (lf 1204359) (lf 1925307) (lf 13893165199) (lf 140754267390142)) (node (lf 11745239183) (lf 6863008549520194945170) (lf 6376087579) (lf 3342661)) (node (lf 12282159239) (lf 16980123837) (lf 495453140528414790) (lf 12214255651)) (node (lf 12953329809) (lf 125908377247941) (lf 16040911023) (lf 12885778496))) (node (node (lf 11074084997) (lf 15906349229) (lf 14698602707) (lf 3326211)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 16980353243) (lf 3318163)) (node (lf 1532059) (lf 12953575607) (lf 7047274597) (lf 1335403)) (node (lf 95119098552453) (lf 127008023109831) (lf 2056419) (lf 16913031292))) (node (node (lf 11208302727) (lf 16040452239) (lf 121510330671253) (lf 3195173)) (node (lf 29138736029715) (lf 4228341787) (lf 1827023) (lf 10939924496)) (node (lf 846764701211852940) (lf 35738289143856) (lf 136355080093864) (lf 1925288)) (node (lf 10846928735012479320070) (lf 1794253) (lf 8389615675) (lf 15772450916))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 122610110881991) (lf 3178801)) (node (lf 117110136283269) (lf 68723839311917) (lf 486445941139456036) (lf 12214255640)) (node (lf 14966841495) (lf 581699) (lf 8389500973) (lf 12214362166)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 141304224653501) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 14027440332) (lf 17249050817)) (node (lf 13892968591) (lf 32988906012708) (lf 9224371956933029675162) (lf 3162443)) (node (lf 963870385950048390) (lf 16980091053) (lf 131407277777095) (lf 1597475)) (node (lf 417827) (lf 954875284410613892) (lf 7382859880) (lf 14227767363))) (node (node (lf 11074183301) (lf 3288719399) (lf 51132995510293) (lf 3178773)) (node (lf 3422740499) (lf 105015642841239) (lf 16980353229) (lf 3342701)) (node (lf 10403094669) (lf 12819325111) (lf 860263) (lf 16912449571)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 1859763) (lf 14227955796))) (node (node (lf 13355835527) (lf 4362477615) (lf 990909030104334484) (lf 3162407)) (node (lf 46730922074117) (lf 16845873339) (lf 770080) (lf 105562780467216)) (node (lf 990895282450497676) (lf 106115691421873) (lf 909419) (lf 105565196386356)) (node (lf 127005338443943) (lf 1925327) (lf 16980598971) (lf 15772467302))) (node (node (lf 9731940485) (lf 3691421747) (lf 122609976533143) (lf 3326257)) (node (lf 47830433718291) (lf 11658900734477227950124) (lf 130307766132901) (lf 14227767320)) (node (lf 999903581619568782) (lf 1630403) (lf 139104127590605) (lf 125356540198966)) (node (lf 385069) (lf 15906480269) (lf 1139548160517701820) (lf 385069))))) (node (node (node (node (lf 155653) (lf 1417379) (lf 7449862223) (lf 17248936127)) (node (lf 11610988677) (lf 92484965266054652776169490) (lf 999917328870719638) (lf 3211583)) (node (lf 47832446984199) (lf 139100906021045) (lf 1044961022799544484) (lf 1925144)) (node (lf 2214797329) (lf 6778626117) (lf 1135037413930401964) (lf 138550679928886))) (node (node (lf 4630585349) (lf 11879686309) (lf 6107603027) (lf 3187075)) (node (lf 114908697043081) (lf 99517816152213) (lf 6241820749) (lf 3342667)) (node (lf 144128933447761928) (lf 1432179870104240174) (lf 131407143297191) (lf 14362001443)) (node (lf 1859747) (lf 5302181895) (lf 1007715) (lf 15435874371))) (node (node (lf 1543577607) (lf 7449600047) (lf 119311307530437) (lf 3211543)) (node (lf 14161191059) (lf 100617260679318) (lf 1576312102422495310) (lf 3342703)) (node (lf 14832607387) (lf 1564855) (lf 991337) (lf 1376323)) (node (lf 6641602578041397330052) (lf 57179302821896) (lf 140754200363224) (lf 126458199326806))) (node (node (lf 1122313) (lf 11215908654132681342992) (lf 52232641372183) (lf 3326247)) (node (lf 10182981059645083369476) (lf 9224227824150620029082) (lf 15504023779) (lf 126453501706256)) (node (lf 14966595735) (lf 1153027620231151792) (lf 1925347) (lf 125356405981236)) (node (lf 127005875298439) (lf 7315497029) (lf 68727732019261) (lf 16912449643)))) (node (node (node (lf 1204357) (lf 1532079) (lf 14027448463) (lf 16040845503)) (node (lf 1171471) (lf 12550856883) (lf 16644776148) (lf 3178821)) (node (lf 12282159251) (lf 139101174472885) (lf 61029808365607) (lf 1376419)) (node (lf 1319057) (lf 55531042086981) (lf 7449731119) (lf 117660629778496))) (node (node (lf 4630814725) (lf 11611185293) (lf 14430150867) (lf 3260675)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 12839492372788973043788) (lf 3293533)) (node (lf 17593863929864) (lf 12953575611) (lf 1071984270166769830) (lf 15435874339)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 811059) (lf 16643981379))) (node (node (lf 4764917767) (lf 12819226791) (lf 121510599237829) (lf 3326235)) (node (lf 12013756563) (lf 4228358203) (lf 14967038159) (lf 3309947)) (node (lf 14832279693) (lf 35738356260897) (lf 136904835899561) (lf 15302197348)) (node (lf 1368103) (lf 12175328519692063703106) (lf 140754200363224) (lf 138552827412566))) (node (node (lf 1677795333) (lf 106114751766697) (lf 51682885550102) (lf 3260715)) (node (lf 12147925125) (lf 68723570860085) (lf 55531981545509) (lf 1335320)) (node (lf 12819062927) (lf 1153027620096835744) (lf 7315693645) (lf 136351522422836)) (node (lf 128104447402149) (lf 15906513101) (lf 68727664771132) (lf 128104447402149)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 16040845519) (lf 140753462083774)) (node (lf 13892722831) (lf 1482805) (lf 14967087323) (lf 3211591)) (node (lf 14429642887) (lf 12685058221) (lf 495453140528414758) (lf 12215148598)) (node (lf 1335331) (lf 117111747289221) (lf 16040714415) (lf 15772155968))) (node (node (lf 13221568645) (lf 15906218125) (lf 14430134419) (lf 3350935)) (node (lf 1204243) (lf 34088551858198) (lf 139103053717709) (lf 3309923)) (node (lf 1794203) (lf 12953575599) (lf 66527500755045) (lf 1925283)) (node (lf 125905692598437) (lf 118211393151111) (lf 2056403) (lf 117661971955796))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 990910679573217476) (lf 3227941)) (node (lf 46730922074131) (lf 12819341499) (lf 6376103969) (lf 11275468816)) (node (lf 990879889287708812) (lf 35738289143840) (lf 136355080077480) (lf 16644374648)) (node (lf 10847144907794593103878) (lf 1925325) (lf 13946297033705294348346) (lf 136354743648356))) (node (node (lf 92918464454789) (lf 864788446912544936) (lf 122610110881943) (lf 3211569)) (node (lf 954862087049461892) (lf 68723570810925) (lf 468429893160960036) (lf 12885426200)) (node (lf 855771900466610318) (lf 680003) (lf 68726792429645) (lf 13087719478)) (node (lf 1044928033423917192) (lf 13758931085) (lf 1153060609606910172) (lf 1044928033423917192)))) (node (node (node (lf 873787397950718084) (lf 7315267629) (lf 14027440272) (lf 17249018049)) (node (lf 927837190414786694) (lf 32988906012692) (lf 1810525) (lf 3195211)) (node (lf 18143619768341) (lf 9298023808194401697964) (lf 131407277777063) (lf 1335363)) (node (lf 811043) (lf 1026932878448541828) (lf 60480388137008) (lf 14228676692))) (node (node (lf 13221666949) (lf 4228259887) (lf 50583239802948) (lf 3227925)) (node (lf 3025491222364862709779) (lf 100617327796375) (lf 1135028616763703500) (lf 3211631)) (node (lf 12684845205) (lf 12819325111) (lf 8121032807) (lf 16912769148)) (node (lf 99517413499013) (lf 1035945575395639430) (lf 1728691) (lf 15772319828))) (node (node (lf 11208417415) (lf 3288719377) (lf 990910679573102740) (lf 3211559)) (node (lf 46732801155093) (lf 12819325107) (lf 753696) (lf 13087408144)) (node (lf 990895282853150860) (lf 106115691421857) (lf 876643) (lf 12080144436)) (node (lf 100616656707719) (lf 1794243) (lf 2056411) (lf 136354877866086))) (node (node (lf 95117487743109) (lf 3959857203) (lf 999917878962176198) (lf 3277107)) (node (lf 30238247673863) (lf 106115557187765) (lf 128108474179749) (lf 14362001432)) (node (lf 999903581619536014) (lf 1728707) (lf 139104127590573) (lf 126456051843126)) (node (lf 483373) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 483373))))) (node (node (node (node (lf 155655) (lf 1532077) (lf 14027448519) (lf 17248805055)) (node (lf 13758472325) (lf 12282405043) (lf 136903762043093) (lf 3277119)) (node (lf 10256632912558071889926) (lf 16980091067) (lf 1062975421309026468) (lf 16643981336)) (node (lf 4362346521) (lf 6778691653) (lf 1957999) (lf 12885450816))) (node (node (lf 1409392645) (lf 12685025453) (lf 5704933395) (lf 3195139)) (node (lf 114910844559501) (lf 103366241173668) (lf 8389369941) (lf 3178845)) (node (lf 17593863946260) (lf 1432179320012849198) (lf 1071984270166999238) (lf 14362632278)) (node (lf 1351717) (lf 6912925767) (lf 1007699) (lf 15436636262))) (node (node (lf 2617319431) (lf 11879702695) (lf 119311307530389) (lf 3277079)) (node (lf 10403111059) (lf 104465886920854) (lf 14967070935) (lf 3252619)) (node (lf 12684894357) (lf 1564847) (lf 136904835916005) (lf 1597608)) (node (lf 8412526040113757855906) (lf 6979895304) (lf 17181909224) (lf 14362173526))) (node (node (lf 1140924423) (lf 106114751783081) (lf 51682885648454) (lf 3162411)) (node (lf 12147925139) (lf 1548349) (lf 8634112179769926238370) (lf 136349106503696)) (node (lf 10403111055) (lf 1153027620231151776) (lf 2056427) (lf 126455917625396)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 68726792364093) (lf 16913358972)))) (node (node (node (lf 1335429) (lf 1925295) (lf 14966972615) (lf 140754267521246)) (node (lf 9731956871) (lf 12282388627) (lf 6376104027) (lf 3227973)) (node (lf 14429642899) (lf 12953559213) (lf 56631493189671) (lf 12080021539)) (node (lf 1581217) (lf 55531042021381) (lf 13503516619794991923246) (lf 125357211287616))) (node (node (lf 9463472261) (lf 15906218149) (lf 14698586323) (lf 3293443)) (node (lf 7674638256168252850316) (lf 103366241058964) (lf 139103053766869) (lf 3211615)) (node (lf 155037179789339) (lf 106115691372719) (lf 1071983720075411622) (lf 15436374118)) (node (lf 10773348923200854310916) (lf 56630687883271) (lf 679987) (lf 16644595832))) (node (node (lf 4765048839) (lf 16040452263) (lf 121510599237781) (lf 3244321)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 14967038159) (lf 9663873040)) (node (lf 14832607381) (lf 35738356162593) (lf 136355080093924) (lf 15436415078)) (node (lf 56628540203047) (lf 1695949) (lf 2056315) (lf 126459138850916))) (node (node (lf 1677860873) (lf 97318390276241) (lf 119311441748167) (lf 3309867)) (node (lf 14295408773) (lf 35738221977645) (lf 59930162274341) (lf 1376280)) (node (lf 12819030159) (lf 1597507) (lf 7315693613) (lf 138550545711156)) (node (lf 792726454291169416) (lf 14027432077) (lf 68726725247036) (lf 792726454291169416)))) (node (node (node (lf 1597575) (lf 1417261) (lf 16040714383) (lf 137454927200446)) (node (lf 11745222791) (lf 29140480991253) (lf 16846135515) (lf 3227975)) (node (lf 14429905047) (lf 139100905971885) (lf 468430992672604198) (lf 12885426211)) (node (lf 303139) (lf 125907840311429) (lf 1076488969238724782) (lf 136352327729216))) (node (node (lf 10000375941) (lf 8707709976289488437388) (lf 14698569875) (lf 3211529)) (node (lf 1543675923) (lf 30239925518358) (lf 14832804045) (lf 3260781)) (node (lf 14698111123) (lf 12953575599) (lf 7047274597) (lf 16643981347)) (node (lf 99517145063557) (lf 127008023044231) (lf 2056371) (lf 125358553464916))) (node (node (lf 10134610055) (lf 1450033) (lf 990910679573217428) (lf 3309861)) (node (lf 46732801122323) (lf 12685107379) (lf 770140) (lf 98965710602256)) (node (lf 990895282853200020) (lf 35738289045536) (lf 1925227) (lf 16912810108)) (node (lf 100617059377319) (lf 1695939) (lf 2072827) (lf 138553766936676))) (node (node (lf 79174032212100) (lf 797232803100295312) (lf 119311441649815) (lf 3244337)) (node (lf 1237015) (lf 11658630518499585720364) (lf 486445941139210276) (lf 548888)) (node (lf 999887088542466190) (lf 811075) (lf 68726792429613) (lf 116560447045686)) (node (lf 1044931881915957384) (lf 15906611405) (lf 1153060609606910140) (lf 1044931881915957384)))) (node (node (node (lf 1089541) (lf 4094009381) (lf 14027423888) (lf 141304224751809)) (node (lf 26940249612297) (lf 29140413874196) (lf 6241869909) (lf 3244363)) (node (lf 13745439023113) (lf 1564735) (lf 128108608413863) (lf 1597603)) (node (lf 1351843) (lf 1630279) (lf 7382859824) (lf 14362001475))) (node (node (lf 13221798021) (lf 7449485359) (lf 50583239802900) (lf 3277077)) (node (lf 10134659219) (lf 105015642742935) (lf 1826911) (lf 3244399)) (node (lf 14832328853) (lf 1564859) (lf 8121032805) (lf 12080971828)) (node (lf 125906229502117) (lf 4765294601) (lf 137454121795762) (lf 136353669906516))) (node (node (lf 13355901063) (lf 35737416605713) (lf 1761367) (lf 3227943)) (node (lf 46732801122309) (lf 16845889723) (lf 1859683) (lf 116557896908816)) (node (lf 10805797015) (lf 141300197744817) (lf 1007723) (lf 13087703092)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 2056379) (lf 138553901154406))) (node (node (lf 112709673787525) (lf 3557187603) (lf 999917878962176150) (lf 3178813)) (node (lf 47830433718279) (lf 12953559227) (lf 130307497435301) (lf 15301640216)) (node (lf 999903581216882830) (lf 1859779) (lf 130307497500845) (lf 12214689846)) (node (lf 876603) (lf 1695823) (lf 17249034479) (lf 876603))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925293) (lf 14966989007) (lf 16846282975)) (node (lf 13758734477) (lf 12550840499) (lf 14564376788) (lf 3309887)) (node (lf 10256777027746147745798) (lf 106115557138605) (lf 1062977070777794724) (lf 16912449560)) (node (lf 4362346513) (lf 5704818693) (lf 7449927759) (lf 13087801408))) (node (node (lf 2483200005) (lf 15906250925) (lf 6107619411) (lf 3227907)) (node (lf 6493974569610265067656) (lf 103366241173652) (lf 8389369933) (lf 3244381)) (node (lf 13745371906056) (lf 106115691405495) (lf 1071984270166999206) (lf 15301640227)) (node (lf 55528894341157) (lf 5839052807) (lf 1007667) (lf 1925187))) (node (node (lf 4764803079) (lf 12819243183) (lf 121510330785989) (lf 3293463)) (node (lf 12013723795) (lf 855784546461073558) (lf 14967070935) (lf 3187075)) (node (lf 14832378005) (lf 1581121) (lf 128108608659625) (lf 14228455508)) (node (lf 8412490009117514285188) (lf 6979878920) (lf 17181909208) (lf 15772336214))) (node (node (lf 1677795335) (lf 97318524493969) (lf 51682885648406) (lf 3195179)) (node (lf 14295408787) (lf 35738222026805) (lf 1876069) (lf 138548129792016)) (node (lf 12819062935) (lf 9445602264933595480224) (lf 1941613) (lf 12080472116)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 68727664902236) (lf 138555109113976)))) (node (node (node (lf 1597573) (lf 1532067) (lf 16040714439) (lf 140754267521214)) (node (lf 113809185431687) (lf 12550824083) (lf 6376087635) (lf 3293509)) (node (lf 118209782145171) (lf 139101174472877) (lf 61029808136231) (lf 12080930868)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 16040911055) (lf 126456722931776))) (node (node (lf 10000343173) (lf 12684992653) (lf 14295916691) (lf 3318163)) (node (lf 7674638256168252850312) (lf 1499191) (lf 14832853205) (lf 3244383)) (node (lf 1269907) (lf 12953575607) (lf 1908841) (lf 1925155)) (node (lf 99517413531813) (lf 98531217821735768159698950) (lf 67076786634802) (lf 16912449603))) (node (node (lf 10134560903) (lf 16040583343) (lf 119311307415701) (lf 3178789)) (node (lf 1220629) (lf 8254890043) (lf 1827031) (lf 9663963152)) (node (lf 14832607373) (lf 35738221944865) (lf 128108541542568) (lf 1376363)) (node (lf 56628540137479) (lf 1679555) (lf 8389615707) (lf 15301697636))) (node (node (lf 9739988966106397196292) (lf 106114751766673) (lf 119311441748119) (lf 3326251)) (node (lf 14295670933) (lf 68723839311925) (lf 486445941139456068) (lf 12080021528)) (node (lf 14966513807) (lf 565315) (lf 8389501005) (lf 105565330604086)) (node (lf 1044931881915957412) (lf 14832738501) (lf 139105067180221) (lf 1044931881915957412)))) (node (node (node (lf 1335443) (lf 3288703013) (lf 8781650092566125265038) (lf 17249050873)) (node (lf 13892706439) (lf 33538661720085) (lf 16846151899) (lf 3293511)) (node (lf 118209782145159) (lf 16980091061) (lf 495453140528185382) (lf 12886237248)) (node (lf 319523) (lf 125908377182341) (lf 7315726385) (lf 138551351017536))) (node (node (lf 13221601413) (lf 1433647) (lf 1744981) (lf 3293449)) (node (lf 3422724115) (lf 34088551759894) (lf 16980353237) (lf 3309933)) (node (lf 10805797013) (lf 1581247) (lf 8121032807) (lf 16644333688)) (node (lf 125906229469349) (lf 963883583311200390) (lf 1859795) (lf 126458065109076))) (node (node (lf 11208351879) (lf 35737416622097) (lf 972894631594852500) (lf 3326245)) (node (lf 29138736029701) (lf 12685107355) (lf 6308986912) (lf 100065222246416)) (node (lf 990895282853200012) (lf 35738154827808) (lf 893035) (lf 100067638165556)) (node (lf 96218610196615) (lf 1794255) (lf 16980599003) (lf 15435915366))) (node (node (lf 92368171745412) (lf 1466419) (lf 118211661586583) (lf 3309873)) (node (lf 30238247673875) (lf 11658900736126696767532) (lf 130307766132933) (lf 1597464)) (node (lf 999903581619568790) (lf 1614019) (lf 110016824868412175078228012) (lf 117659958689846)) (node (lf 1044931881915941000) (lf 14832738445) (lf 1153060609606779068) (lf 1044931881915941000)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 1728595) (lf 141304157634752)) (node (lf 144124534864314376) (lf 270245118056103956) (lf 8389369947) (lf 3260747)) (node (lf 18143619768329) (lf 35738356244535) (lf 131407143526599) (lf 14227767331)) (node (lf 1368227) (lf 5839118407) (lf 7382827056) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 46734747664404) (lf 3293461)) (node (lf 10403094675) (lf 104465887019174) (lf 6376087639) (lf 3285391)) (node (lf 12684845197) (lf 12819292335) (lf 860261) (lf 12215189558)) (node (lf 125905692565637) (lf 6979895364) (lf 2039929) (lf 138552693194836))) (node (node (lf 13356032135) (lf 4362477613) (lf 52232641470535) (lf 3260711)) (node (lf 10182836929063844724740) (lf 12550824091) (lf 6913040483) (lf 117657408552976)) (node (lf 10805764239) (lf 141300197728433) (lf 1941739) (lf 116560312827956)) (node (lf 127004935774343) (lf 1679437) (lf 16846119099) (lf 16643981419))) (node (node (lf 11611021453) (lf 3959873587) (lf 972895731106496662) (lf 3277117)) (node (lf 47832447000599) (lf 139101174472891) (lf 1062977070778040516) (lf 15435874328)) (node (lf 1318945) (lf 1613893) (lf 139104127393965) (lf 15772074038)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 17249034431) (lf 10994736881380318609442))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11922e9c55d0ba5 0x130423247e9874a 0x40c00347eb8756 0x12dc2fc47ed8202) (w 0x1fc606d81248fdf 0x3ac0dd83130559 0x1fd614282c08fe7 0x1fde07581b50559)) (q (w 0x10ea3fcc42108cd 0x13d23fdc5e70b4a 0x1ff62b483850a7e 0x1ffe19583350425) (w 0x9e4400c0db0535 0x188c32781ac9007 0x26a402c0070c42 0x16e4293409b84a2))) (q (q (w 0x202607f8124900f 0xaac0db81af0b01 0x202e2dd844907e2 0xaca406c06d0251) (w 0x16b4233480f8b4e 0xec073801a9023 0x1152409c45308aa 0x9e415948158b66)) (q (w 0x20662ea85f2902f 0x54240dc4210879 0x197a40ec12f01ca 0x185c40c465f8d7e) (w 0x208626f8510903f 0x208e2ea86190bed 0x209630d86170f2d 0x1ad2413c6c90d35)))) (q (q (q (w 0x17542fb46b58d7e 0x20ae18588229053 0x11f2416c6170b85 0x1d843af842b099e) (w 0x20c629b859e905f 0x20943f386190f29 0x20d61a182c49067 0x16a4279483783ba)) (q (w 0x20ee1a182c09073 0x1d043ca854b0f19 0x20fe41d86f0907b 0x17d2420c421087d) (w 0x1f4410948438baa 0x21160ce81af036e 0x1922423c1df00c1 0x190c08246498d92))) (q (q (w 0x21263218106820b 0xa72425c26b0425 0x159c2fc484d84f2 0x133c240484f8936) (w 0x191e317864690a3 0xf2c33686b10d41 0x76c161485383fe 0x215e14482a690ab)) (q (w 0x3a400d485981d2 0x21760d782ac90b7 0x217e24d82e50bed 0x19be0ff86330cdd) (w 0x218619781db0589 0x13ca431c33106c9 0xc5c2fb48658b56 0x21a62ec821290cf))))) (q (q (q (q (w 0xf72435c4b708a9 0xa9a436c4af096a 0x88c109486f850a 0x1cdc3d6801a90e3) (w 0x21ce09780cc8f5b 0xa9a43ac0e7051a 0x7541624877862e 0x21ee19d821290f3)) (q (w 0x7ca43ec32f0581 0xb0a43fc19d033e 0x175c24c48818b76 0x22162d6843e9107) (w 0x18bc336c66d03fd 0x77c0fa462f842a 0x10d409a8498910f 0x21de1428876886b))) (q (q (w 0x216a409c86d1025 0x15a42f6485b81e2 0x222603c80a690db 0x160a445c61b0f11) (w 0x177c2de488d87e2 0x22462d6829a911f 0xac4449c31d0c29 0xf2c41386ba912b)) (q (w 0xedc2158812912f 0x226602f819f06f2 0x172244dc37f077d 0x1754306489d8a3a) (w 0x22863628626913f 0x1362451c0070cd2 0x160a452c17b02fe 0x229e27f8503045a)))) (q (q (q (w 0x160c113822d03ed 0x22ae18a82129153 0x22aa456c49b08b1 0x228434e48ab8606) (w 0x22be1e580071143 0x1852458c4a709a9 0x1bc441f83430b6a 0x3d437a86e90fda)) (q (w 0x17fe2ff82c08fdb 0xac241fc28d0b7a 0x20fc37888a5063a 0x189c3f6801d0036) (w 0x22c41e5869d0c52 0x1bd438080f508c2 0x20fe21385ad083e 0xad2452c2ef0bd1))) (q (q (w 0xe5c45348b38396 0x22de0ee86ec916b 0x16b441f88b30de2 0x17c0e5819f06f2) (w 0x1c1c37d85210a46 0x22e613c8298907f 0x84c13c85dd1129 0x1c0c0db81b30dde)) (q (w 0x22ee03183c0912b 0x76444a85011152 0x229c1bf81cb033e 0x22dc37886ed0e06) (w 0x1484291851d073a 0x22de362869c912b 0x12fc3f688a10795 0x1bd4380846508d2)))))) (q (q (q (q (q (w 0x14fc1df83830712 0x22862d184f08fdb 0x1bf245ec2850551 0x185c41f88950fda) (w 0xff4208840d0b8a 0x121437d83b7079a 0x17c1ce8379113a 0x10ea3f6c5230a3a)) (q (w 0x121c2e4483f870a 0x227628e845d112b 0x12c424c48bf8fda 0x230e2eb88c18266) (w 0x230a462c1330931 0x1c0c1bc83dd0862 0x230e45f86fb0762 0x13fa463c2870425))) (q (q (w 0xdfc1c286fd0af2 0x232e2bc85009193 0x233628e846d0b91 0x84c14785d90b79) (w 0x14041ca81b30036 0xac2467c57909fe 0x9e415848d18b56 0x1bf429f83be91a7)) (q (w 0xe741bc81d9119e 0x2324381805f033e 0x147429087ed0df2 0x1bec46188cd0dda) (w 0xc6410948c3917e 0x18cc3184305860a 0x18ce14480cc8c63 0x7dc28182271119)))) (q (q (q (w 0x1102446c1b70a02 0x16f417080cd019e 0x6c2368475051e 0x140c0dc85c91193) (w 0x22a42be83f10426 0x233602f819f06f2 0x6e42e488c90425 0xde446685010366)) (q (w 0x1294381805f033e 0x1bf2464c6f90e0e 0xe7445d88c90a7e 0x16f42e685e69177) (w 0x6c236828f1193 0x6e42b385c90426 0x1bf428184ff0366 0x22ec466c37f070a))) (q (q (w 0x1c0c02f819f06f2 0x22ee37c8707094a 0x17c0cf83791199 0xefc38384a50e06) (w 0x13ba466c6f9073a 0xefa467c43b0b52 0x22ec46648d5870a 0x1bec290851d03b2)) (q (w 0x8a410947ed8fda 0x1fd415482a70672 0xa2c2de4339850a 0x233621885df1177) (w 0x1bb246bc37f09fd 0x1fb645f88c30fda 0x215a45fc0c50231 0x1fdc00d885781ca))))) (q (q (q (q (w 0x236607288769187 0x21da46dc28b0425 0x11c42e448dd81d6 0x17c1bc83b711bf) (w 0x1fb63f6840d0a3a 0x1712470c5d70b79 0xbbc2f548e38a3a 0x239e1c2878c91cb)) (q (w 0x135a474c31d11a5 0xde41db48eb830a 0x23be2b4877891db 0x170a478c18509b5) (w 0x10341db48f3890a 0x23de2ee821291eb 0x11aa47cc2ef06ad 0x15c42f448fb81fe))) (q (q (w 0xda418687fe91fb 0x4a247fc18d06d6 0xe14220490181ea 0x24162b485e69207) (w 0xd92483c2ef1005 0x36c4814909831a 0x189c003490b894a 0x169421e46278c52)) (q (w 0x243625286298bce 0x10f2487c18d02f5 0x136a488c29d0b5a 0x4c40bb49138306) (w 0x223e218888e922b 0x49248bc3850ec5 0xe143bc491981ea 0x24761f185e69237)))) (q (q (q (w 0x67c0f088db0581 0x159416e8212923f 0x71414285bd0fea 0x248614282a4838b) (w 0xa9c3fb82890035 0x24960ec82129247 0x55a493c5690e95 0x36c42649298262)) (q (w 0x24b606d84409257 0x1102451c8a303fd 0x6f4490492f91ce 0xcc1f883989263) (w 0x6dc44685010a06 0x24d647887409267 0x24de28081b70c36 0x6c21982891191))) (q (q (w 0x17c0cf83790382 0x8042c148c98ace 0xe6401d88bd03ca 0x24cc464850307e2) (w 0x67c1bc89370abe 0xa6a464c5e100be 0x239417780db0b4e 0x24de3a0873d1267)) (q (w 0x110249cc4a50c36 0x16f249dc50306fe 0x10cc49ec5dd051e 0x6e40d9801b0426) (w 0x17c0cf83791276 0x129406d89330f26 0x24fe47887589277 0x186c49c84a51276))))))) (q (q (q (q (q (q (w 0x1474464893903b2 0x129421b87ed0a42 0x186c49748c991c6 0x1fb406d89331273) (w 0x24ee46488e3094a 0x136a334c66903fd 0x250e0c28941894a 0x24e24a2c5a309dd)) (q (w 0xf2a49cc4a51286 0xbec109469d8d3a 0x238c49c87ec928f 0x14fc46a49399192) (w 0xc4c18082129293 0x252a4a6c9231297 0x21b43e8494f8f26 0x248c17284a51296))) (q (q (w 0x17c0cf837903b2 0x11d423681c49247 0x79445e85c90452 0x17aa0e2c05f033e) (w 0x254e21d89518b4a 0x17aa46fc8df0c29 0x71412588df0b9a 0x71606784a505ca)) (q (w 0xc7446fc4bd0c29 0x16d4125861492ab 0x69445e82ab03ca 0x6143c687fd099e) (w 0x129430d84db033e 0x147402f8923038a 0x71606785210a46 0x24e40e2861b127d)))) (q (q (q (w 0x238c25288c91276 0x185c3ea41c58fda 0x176c26488c49193 0x23241ce89489247) (w 0xcc45448c991c6 0x140428183f10732 0x6c49e82129273 0x11b449c81b90366)) (q (w 0x1d540ec89398b92 0x17c0cf83790fca 0x232430b85210a3a 0x232628e85c5086e) (w 0x1da49dc039054d 0x9841aa493d8062 0x256611482a692af 0xa720e2c1c51191))) (q (q (w 0x32c14848c981b6 0x256e0c284d88197 0x1b4a4aec13105c5 0x15ec280495f80da) (w 0x258e1bf843e92c3 0x1a4b2c4a30875 0x5da310c6230c42 0xcbc1b04623825e)) (q (w 0x25a607f846892cf 0x25ae25280db1035 0x23da4b6c0f508d5 0x129426b48f78aca) (w 0x6540cc88c892df 0x10dc28e889492e3 0x25340f241c5838a 0x63c1b0494d833e))))) (q (q (q (q (w 0x25d614582e292e7 0xada4bbc5d50c1d 0x9e415a4979863a 0x25f630b88e292f7) (w 0x25fe067849b08a9 0x25324c0c0ff0569 0x172424283b707b2 0x216c28e81dd03b2)) (q (w 0x25361bc819f00be 0x84c16c82d30c29 0xa1445e82a70452 0x148c02f819f03ca) (w 0x16b415a49838ea2 0xe744c3c469130b 0x1d2439f898981fe 0xedc206898303c2))) (q (q (w 0x14740e585c9090a 0x67c02f885b0fda 0x140a42dc94d06f2 0x16b4234494d872e) (w 0x261e07f89869307 0x67c0ec894b1185 0x1eec02f83790e8e 0x56a42dc1c510b6)) (q (w 0xd0c30a48c3831a 0x263606b812a9317 0x24e24c7c18d06c1 0x1eec02f819f06f2) (w 0x133c47486149273 0x222c17785e90b9a 0x24e43da85690f66 0x1d1c0ee81d90eea)))) (q (q (q (w 0x1d7c471889d0f66 0x148c28e81cb0f7e 0x216c4be81c50a42 0x14863c98812838b) (w 0x23b2409c4850b91 0x4bc0aa489d80be 0x1b5c13088f891c7 0x23a63c1817b0316)) (q (w 0xd5a49cc31d06a5 0x62c36b899184c2 0x23a408c80c502f2 0x1e0c17781851272) (w 0x264e03f80ac91d3 0xa6c4cac5a70bd5 0xec420688e8932f 0x23a63b7805f0822))) (q (q (w 0x226644e84851131 0x1fb43bf861b11d2 0xeda44ec1c512fa 0x17c1dbc3791026) (w 0x18bc47b48e98a3a 0x1d241e581d90d42 0x261c3ce87230f8a 0x17342f584a7093e)) (q (w 0xc74190831f0c2a 0x72c0cf839d11a6 0xff417787ed0a46 0x714474840d0762) (w 0xec444c462f913a 0x22664be87e5038a 0x18bc44c89870f95 0x25f43f681cb073a)))))) (q (q (q (q (q (w 0x72c4c4462f913a 0x10ac29048998fda 0x22643c583b1090a 0x17c0cf83790c5e) (w 0x148630d889d038a 0x14840ee861b0e81 0x22661cb845a8c5f 0x14840ee897d0ea9)) (q (w 0x17fe2da85fe913b 0x148431781851232 0x42c00d48e98fda 0x11644938379072e) (w 0x17ac2f4849b0b66 0x33c2ff82ef0b9a 0x71402f819f11d2 0x18bc44e852103ba))) (q (q (w 0x18be06784588bff 0x2276217828d0b79 0x148c29085ff1315 0x39c43945ff881a) (w 0x21d6217887490e7 0x17fe42d85ff0e79 0x185245fc8bf02f5 0x261c3ab48e9867a)) (q (w 0x17fc0ee85210ec2 0x216c3f6839d0396 0xedc28e85c50762 0x71602f851d038a) (w 0x29c05780810831 0x14860998154876f 0xf122ffc0bf02e9 0x12942f547ed80c6)))) (q (q (q (w 0xb8416f85bc90b7 0xde423c88f485c3 0x15c417985e888f3 0xf2c41386ac91eb) (w 0xb5c18d48278986 0x79419d861485af 0x82e0cf820b0bba 0x11a219dc5dd11d1)) (q (w 0x61c26d48e981ea 0x251e183894692fb 0x136a4c4c5670bd9 0xc34109499982fe) (w 0x10844b4499b85fa 0x267e1f88500933b 0x108423449a18a06 0x26962d584f09347))) (q (q (w 0x11a44d3c5a90a21 0xd9413489469353 0x88c15249ab86d2 0x26b611385f50b6a) (w 0x14a204cc09902f1 0x26c62a289af89c6 0x84a4d9c07f02b5 0x89413a49b58b22)) (q (w 0x26de1b483650492 0x24ee142893b1241 0x26e6087843308fd 0x10fa4ddc37f0a09) (w 0x137c28949bd91ce 0xa1c0e382a4937f 0x17c16149c1840a 0x16a428a49c380ba))))) (q (q (q (q (w 0x271e2718526938b 0x266a4e4c1cb0a25 0x272e1b4836b065a 0x27362108917087d) (w 0x14b24e7c5690bd1 0x146c15f49d1873a 0xb0a4e9c3310c1e 0x17224eac47f0a3a)) (q (w 0x9141b449d78a8a 0xc1c4a387ff13b3 0xdac13787fe93b7 0x24412949dd86ca) (w 0x276c3ff826913bf 0x276e4ee8307128e 0x27860e5839d0a51 0x11a24f1c1e1057d))) (q (q (w 0xe9423549e5938a 0x27a6193821293cf 0x5524f5c331057d 0x16c0f249ed8262) (w 0x11a24f7c24b057a 0x91c43849f1874a 0x27ce029852890e3 0xf1a4fac5b90549)) (q (w 0x16e415449f786fe 0x18c6318800693f3 0xafa4fdc2270a09 0x5ea4ecc32d13b2) (w 0xd0443d49fd8122 0x27fe0e082a890f7 0x183c500c24d057d 0xb0a501c5d50682)))) (q (q (q (w 0x281614287f50496 0x18524acc9590551 0x21ec3fa4a078b0a 0x282e26f85149413) (w 0x88c1394a0d874a 0xce6502833884e7 0x280e1428a031155 0x283e0288057014d)) (q (w 0x23da508c3a51345 0xbfc1094a138492 0x9244bb4a15861e 0x16d43074a17942a) (w 0x286e19782c49433 0x1734159831d0c21 0x22dc3464a1d8b4e 0x16c428248b78796))) (q (q (w 0x84c19e8610943f 0xe143ea4a2191ee 0x26e20a809a9447 0xa424f7c19f13dd) (w 0x15842ca42918342 0xee61bc83b88b2b 0xe62272c37d09c9 0xddc1cd439986ee)) (q (w 0x7960cf81e48737 0x79a0f4c19f03d1 0xde41dd41e7833e 0x16062af85808777) (w 0x71a2c1c55f0b05 0x6740e141c7833a 0x7260ce81c88387 0x21c2065c2df0195)))))))) (q (q (q (q (q (q (q (w 0x155c2bb42df833a 0x7460cb81d08aef 0xa0a0e9c19703a5 0xdbc1c742838332) (w 0xebe1b883ae871f 0x16320d5c1950355 0x156c270458d8ab2 0x6b60ca81ac89c3)) (q (w 0x253a430c11110c1 0x14d450648718e2e 0x26b618a89ac929f 0x2702454c55f1151) (w 0x63c4ee420f841e 0x202e2af880a9383 0x276a4eec35f142d 0x65440249db831e))) (q (q (w 0x18b63168006900b 0x1a312c625000d 0x19940ff40078c56 0x199633381fe8c57) (w 0xa0a0ffc66b03fd 0x1a641e542838cf6 0x19ae34d83ca8ccf 0xf2a33dc69f0795)) (q (w 0x1a8c1e546998d42 0x138635984e08797 0x19622e9c6cb0ba5 0x1b1c31546598d8e) (w 0x199e36386668c57 0x1892328c6c90ca1 0x1b2433246258d92 0x19ae364866a8ccb)))) (q (q (q (w 0x194a31dc6c50c75 0x1b1432e46538d8a 0x1a36362868c8cbb 0x1a34ac6c50d29) (w 0x1afc0ff40078d7e 0x19ee35f867a83ff 0x18fa31bc6b10c6d 0x1ac4347463f8d62)) (q (w 0x1a5e35886968d1f 0x18b234dc6b10d55 0x1ac434c462d8d62 0x195e34486568d33) (w 0x198a325c6890c95 0x1a2432046638d12 0x19e634486788c83 0x6a1eac3d50035))) (q (q (w 0xddc00d437b86f6 0x1a2638c801a86ef 0x6a34fc7a90035 0xde400d436d86da) (w 0xdf61be801a86f3 0x6a1e7c3cf0035 0x1d1400d43db87b6 0x1a8e3d0801a8d43)) (q (w 0x6a355c79b0035 0x1ec400d46b18f0e 0x1afe3cf801a8d67 0x6a362c7730035) (w 0x1bdc00d46c78f4a 0x1b2e3ae801a8d93 0xf7200dc6db0035 0x1c741ee40198032))))) (q (q (q (q (w 0x3e00783dc8db7 0x1b6a00ac01507b9 0x68c27243dd8e66 0x32e0d080ca89cb) (w 0x1a7a344c1930d11 0x1c6c1b6469f8e62 0xdf60d1837c86db 0x1a82270c19b09c1)) (q (w 0x1ca435146a18e16 0x1aae39086aa8d47 0x1aca358c7170d61 0x1c9435f46b38e76) (w 0x1b1638986c48d7f 0x1b22363c72d0d8d 0x1c3c36546c98dd6 0x6e368801a8d97))) (q (q (w 0x2772368c91f0589 0x152c446435986b2 0x1bde2b385048db7 0x1c6613e827b1145) (w 0x3c00a80190f59 0x774294471d8fc2 0x1d7611885f68e8b 0xb023b9c2790535)) (q (w 0x15a42d0478790f6 0x1d923cfc2610f37 0xe9c31347a1874a 0x1e96233846b0852) (w 0xa143d4c1b50551 0x223629e87628f63 0x1ed2451c53d0ef1 0x76c1bd491f8a82)))) (q (q (q (w 0x77429349dd9102 0x284e1128a12941b 0xda41b286110c26 0xda250bc4cf066e) (w 0xcd650a8359066a 0xd94134826f13d1 0xcb41b4435986d6 0x28961bf845893d3)) (q (w 0xaca19ac33506c9 0xe41524a2784ee 0x83e10782871453 0x28ae27885a30bcd) (w 0x22be2128423115d 0x16a415681a509e5 0x28b6220843b019e 0x120a517c22d0b01))) (q (q (w 0x221414d4a31897a 0x17dc11388689467 0x12142e348698bf6 0x28de2ea8610946b) (w 0x83e143820f054d 0x28e613782690425 0x55a51dc0f70c4d 0x3943554a3d8972)) (q (w 0x29062b58598947f 0x213e26d884f0b41 0x1764521c28712b9 0x1832522c3671472) (w 0x166a523c585097a 0x2302524c5570ab2 0x23062eb84c70862 0xa24219810d0199)))))) (q (q (q (q (q (w 0x1912525c0e5025e 0xaaa526c109000e 0x289e067811b144e 0x1ade34c86b70aed) (w 0x3dc527c2810565 0x21f608a887c94a3 0x127421d4a53850a 0x295e2678a3694ab)) (q (w 0xaca52cc4c50e39 0x7fc33f4a5b8b5a 0x2340bd42f985f2 0x297e19b8a3694bb) (w 0x18f2530c619099e 0x62c36c463d800e 0x12dc077845494c7 0x299e1fa85f694cb))) (q (q (w 0x2962534c0f108a9 0x643584a59899a 0x2c2535c00f002a 0x3d423e4a6d80f2) (w 0x29c630c8a3694df 0xd9a539c5670b31 0x44c52e4a75866e 0x29e603f80a694ef)) (q (w 0x15642cc4a7b811a 0x13c43934a7d8aae 0x166253fc1950336 0x3ec51d4a818806) (w 0x2a0e30c8a5e9477 0xbd2542c56909dd 0xb3c315867d8cfa 0x15a42528a2a950f)))) (q (q (q (w 0x2a2e333867c9513 0xb2c19181ff0d09 0x179c2ae8a86951b 0xdc1cd4a878bda) (w 0x3bc0ad845907e6 0x2a462ae85e6951f 0x17aa549c27f0b5d 0xcdc30a4a958ba2)) (q (w 0x43408987ac952f 0xdcc1b7843a9533 0x2a7630c88429537 0x277a54fc18d14e9) (w 0xd0c51b49df867e 0x158412688aa9543 0x19e41e54aa3833e 0x8ec11c82b6954b))) (q (q (w 0x2a462ab8a90954f 0x233a554c2190bd9 0x2a52555c5730716 0x25142f34aad85d2) (w 0x18f631e80e2955f 0x26fa558c04b0a29 0x14424dfc23d0472 0x21ba559c3ff0806)) (q (w 0x1245584ab58616 0x2ade26786109563 0x13ba55cc5d50686 0x34c2554abb89be) (w 0x1a7433d86270d52 0xaac2da85f6957b 0x2b061f284ee957f 0x1162561c4df1561))))) (q (q (q (q (w 0xb941a94ac58856 0x17ca564c31d158f 0x8642f44acb8ace 0x3bc5124acd8aea) (w 0x25142f44acf8856 0x2b4605a863c928b 0x2b32569c03d06ed 0x1a8a2bac5751142)) (q (w 0x2b360078019002a 0x1842554c21b1551 0x3c43594ad58c3e 0x2b66077845895af) (w 0x6745694adb8856 0x2b7607a848095a7 0x1852535c79314d5 0x156c2774adf8b9a))) (q (q (w 0x5435f4ae18aae 0x2b8e3e38019001e 0x120a192c6850649 0x108c21d4ae58856) (w 0x12e4258871c95cf 0x2bae2ec85f895d3 0x21ba576c3890785 0x1202577c30901de)) (q (w 0xfbc1cd4af1873a 0x3a4579c45508ae 0x24ec0e34af58016 0x3c1cd493b9242) (w 0x115422b83ef15ef 0x18342d8852495f3 0x130e24684c295f7 0x115252ac42314a9)))) (q (q (q (w 0x29aa57ec42b090a 0x20ea57fc4c7099a 0x185c4214b01822a 0x159c24d88ce9607) (w 0x2c162ea8b030bee 0x251a583c4050831 0x27044ed89ab049e 0x128c26d49ab831e)) (q (w 0x6840ce82a493b7 0x2c2e2da82a89613 0x3d4586c39d0905 0x2c462528782961f) (w 0x2c4e51682e512a5 0x2c562528569119d 0x2c2258bc3090559 0x173c2f34b198612))) (q (q (w 0x2c7617883569637 0x14a4292824d03c9 0x2c8625e84d8963f 0x17b2272c56309c9) (w 0x28a41534b2385ca 0x2c9612785949453 0x2c0a593ca37113e 0x10cc1bd4a6794ce)) (q (w 0x2cae1428b009653 0x209a596c08102b5 0x280c49d4b2f893e 0x3bc4a582a69277) (w 0x2cce04680a69663 0x24ec2fa822d1241 0x24ee30b85d51406 0x136259ac06d078d))))))) (q (q (q (q (q (q (w 0x4a259bc3bf07fe 0x3bc1554b3980ce 0x2cf64df83549677 0x15ce1c1857309dd) (w 0xe6a59fc4cf0c29 0xdbc1df4b4187e2 0x137c5594b4386e2 0x2d1e55984d8968b)) (q (w 0x7c25a4c3a1077d 0x7341584b4b80c6 0x73c15a4b4d8642 0x19a43168a3b169f) (w 0x1cc3584b518cda 0xe145894b5380e2 0x2bc01680ac9627 0x97612e8356805b))) (q (q (w 0x17aa5aac1d5057d 0x131423d4b578b9e 0x2d6e10f81aa96b3 0x2d7629281c50a4d) (w 0x11e25afc40f0771 0x60c26c447980ba 0xcd6198833496c3 0xf0a5b1c3a50e99)) (q (w 0x1444f94b65870a 0x2d9e30d85c693e7 0x1d2a5b4c2ef10d9 0x186419a4b6b8a7a) (w 0x93429181e6866b 0x18644bb4b6d80be 0x2dc6048817296df 0x13525b9c88108fd)))) (q (q (q (w 0xe842884b75897a 0x92413a4b778b0e 0x2dee29d874c96f3 0x71e1548959038d) (w 0x11625bec57b0bf1 0xc341b04b7f885a 0x27164e287e89703 0x1fa25c1c4e30a01)) (q (w 0x138c27f4b858842 0x93c5004b878a8a 0x42c08886a09403 0x2e2e07286a09713) (w 0x1a825c6c1cb129d 0x27aa5c7c0f101d2 0x28660f085911432 0x23fa5c8c05b03cd))) (q (q (w 0x208a17ec2fd1472 0x166a5c9c311096e 0x138c5ae4b9584aa 0x15142e24b978a8a) (w 0x3e407e86309733 0x2e6e34e83cb0f4a 0x1a725cec22706c5 0x2a941314b9f8ca6)) (q (w 0x2e861bf8452954b 0x266a17ec2fd1381 0xcdc1b286130492 0x23da5d1c8ff031a) (w 0x21ec30986111402 0x2e9e1c284f2974b 0x2ea60c78a3906c1 0x79a5d5c61b0c21))))) (q (q (q (q (w 0xe1421f4bad848a 0x2ec61898930975f 0x13c25d9c2610b3d 0x2e2a5dac4df0a62) (w 0x5a40a94b8b81d6 0x12fc26b416982c6 0x129c26d4bb7893e 0xbc455483569773)) (q (w 0x1234247843c9777 0x65c0cc82b0891f 0xdcc1b88968977b 0xdcc06d843e977f) (w 0x138c2de4bc186de 0x114c01d84549787 0x2f1e2528a9a978b 0xab4153828915a5))) (q (q (w 0x2f2e0c281249793 0xc245e4cbc908b1 0x2f1c3cc4bcd81de 0x2f3e30b87ae978f) (w 0x2f46309825102f5 0xdbc1b88543077d 0x2f560db82ac97a7 0x1162549c2cf1525)) (q (w 0xc3c2fa4bd789fa 0x6b25ecc57b0baa 0x33c5e54bdb8ca6 0x2f7e036812a97bb) (w 0x28da5f0c48508f9 0xfbc22b4be38c2e 0xbbc1a94be588aa 0x2fa62c2851097cf)))) (q (q (q (w 0x11f22e1c5450b85 0x12025f5c47b00ba 0x2faa5f6c1130766 0x14a25f7c42b090a) (w 0x44c2414bf183be 0x2fd61cc850297e7 0x2d725fbc57d0385 0xdc42324bf98b62)) (q (w 0x2c943084bfb86e6 0x33c14d4b258c1a 0x2ffe5e987aa97fb 0x5ea600c3b30905) (w 0x16cc5f54c03812e 0x301e1848bd4980b 0x1152604c1b70551 0x8cc2c14c0b885e))) (q (q (w 0x303e2718502981b 0x160a47ec2f111f9 0x10c45f54c118462 0x30562a485c89827) (w 0x171460bc52f1685 0x306e17782989833 0x1dc45dfcbbf0de9 0x305c4098bc68ee3)) (q (w 0xab23b8c7710f3a 0x232c1cc85f10076 0x6dc40985030a02 0x30643b88bce978f) (w 0x694283477197fe 0x2ffe1dc847a979f 0x11f260bc4a50875 0x7ca60cc431098e)))))) (q (q (q (q (q (w 0x159c2d04c1d83ba 0x61c1ab4c1f8bf2 0x308e30b85c69843 0x2b2e277849b1595) (w 0x210a612c1dd0585 0x16144bb4b9d973a 0x30a629d8510984f 0x286a615c1b71179)) (q (w 0x113c2814c2d81ea 0x30c606d8808985f 0x1aaa619c8110569 0x1eec00a800f0032) (w 0x290e19e8a42986b 0x120423e83b51651 0xed404688469653 0x6dc14382a4908f))) (q (q (w 0x212e132884a986f 0x30e61f2848d0795 0x74261dc03d0385 0x30f628885150482) (w 0xefa61fc4e30e89 0x15bc2f38c4187c2 0xf1408f84d89887 0x311e07782a8988b)) (q (w 0x2baa5bbc53916ed 0x18c2575c213060a 0x2ada624c0d501ba 0x2ade2ea83450c2e) (w 0x1b224a9c4a512a5 0x1c0c00780150032 0x10bc07486329897 0x17fe05e85fe8c67)))) (q (q (q (w 0x313607f88110565 0x17cc11882d30425 0xbc0f64c4f8bee 0x1c6414d4c518072) (w 0x2d662188b588e33 0x7c2629c2f30bd5 0x315603981b104da 0x30fa62bc57d0a09)) (q (w 0x2f6c3344c3f8a8e 0x316610f85ec97b7 0x94612884150b29 0x31661798c590531) (w 0x11a24ecc5b513b1 0x316e08182b5009a 0x31760ca81991835 0x30fc3844c5f8e1a))) (q (q (w 0x6640cb82b498c3 0x3196088868898c7 0x1c9a633c0eb0d11 0x31a60ca854b0ffa) (w 0x1c22635c3a50a29 0x64c4a54c6998d2 0x66c0cb8c6a98db 0x31be2b48a7e98d7)) (q (w 0x3c43d44c718e4e 0x215608b88548f53 0x25640f5887b057d 0xa1439781930552) (w 0x76c08882c283d7 0x7ac074868918e7 0x31d638f8709050a 0x31d407881eb0e11))))) (q (q (q (q (w 0x6545d341eb8e3e 0x2c043914c758336 0x1c9c2a3872b18d6 0x7ac297828518ea) (w 0x39463341eb8e12 0x31d614282c303b6 0x31de0da802f03e5 0x2f40f582bd18ca)) (q (w 0xafc02d8c6683d7 0xa1463a80bd03d6 0xaf63978c6c83d7 0xcfc162810b18c9) (w 0xaa40da82bd03aa 0x7ae0f58285054e 0xaf630a84bd08cd 0x1c224e3c1e1138d))) (q (q (w 0x16ec15441eb83d6 0x5400c868898cb 0x152c2e24c67801e 0x2ef418e8a5698db) (w 0x31d618e8bbc94af 0x1c8a63cc5430e69 0x65c15a80ff14ae 0x7ac38886e90332)) (q (w 0x159c17285f894af 0x136c2d083570936 0x231a63dc261030e 0x64c15682a7035e) (w 0x2fc17148c78e5e 0x6bc15186890426 0x2fe3978193036a 0x1a2428c852318ed)))) (q (q (q (w 0xa942dd82890906 0x211a05fc8c7017e 0x22ac05f42a380e2 0x144c39585910546) (w 0x1c8c26786150b0a 0x64c0cb86e901fe 0x318c07a819b0e5e 0x1b3c5de8709063a)) (q (w 0x1c540f5871118f6 0x2fe52b85d50c32 0xa8e2de851f0905 0x31e228fc0ff18c5) (w 0x2fe52b80bf0c2e 0x1ce2344c0090735 0x1c7a423c0bf18e2 0x211c2a588131286))) (q (q (w 0x1c2437480bf0e72 0x231e1f88398908f 0x1b6c28085030066 0x1c2439581b709c6) (w 0x204c29f85390e4e 0x211c05f872f0a5e 0x18542d98482908f 0x318e2d9847c94af)) (q (w 0x28d42e28c690e3d 0x1c5405f87390c36 0x31ac3954847908e 0x147c3914c698a92) (w 0x1ba40f58711108e 0x31de30d85c4908f 0x1ba263ec4a51035 0x31fe0f587110a3e))))))))) (q (q (q (q (q (q (q (q (w 0x150c24d8acf077d 0x120c1ce848b11e2 0x187c30885b308fa 0x1c8c2678347017e) (w 0x1ba45de831d18fe 0x6640cb82b501ea 0x7ac38888470e6a 0x2b3c4c78714959f)) (q (w 0x1c9c29e8c6e931f 0x1cd405f873918df 0xbec61b40bf908e 0x1c54184898e908f) (w 0x7ac3888c75159e 0x2b3c38a88471096 0x2fc384872f0326 0x7ae20788ec817f))) (q (q (w 0x14ec635498f8a4e 0x31d62c28598959f 0x186c172818d10c5 0x2fc38681950532) (w 0x2fc62f48638332 0x317c431871498bf 0x12d42578c6690c7 0x122422a4c678e5e)) (q (w 0x32062a38c7098ff 0x138c61f840f0a4d 0x320463f8c6718e2 0x31ac384872b03ba) (w 0x16bc20f845d0a86 0x1cd414e80cf0336 0x6540cc871f10c6 0x1caa431c0bf0e1a)))) (q (q (q (w 0x26043884acf959e 0x6640cb86e910c6 0x31ae2978c7690c7 0x1cd46358c5d0e29) (w 0x317605f870d0a86 0x16142898c610e55 0x65c23482bd073a 0xd82630c3310336)) (q (w 0xa2c0c687091096 0xcc463080f50582 0x29fc374851f0e22 0x66414c82e50bc6) (w 0x1c340ca872f0326 0x31742d285cd017e 0x218e4318c5f0e2a 0x212a62ec28b057d))) (q (q (w 0x25c43864c618bba 0x31c63748c6b817e 0x8cc2c0486390c6 0x66414e4c8187f2) (w 0x320e05f870d032a 0x31a2642c0db0879 0x12dc2fb4c698a5e 0x23ee1d288fa990f)) (q (w 0x1162644c2e5190d 0x185c2e24c8b8b66 0x31a44318739191b 0x14f453f4c698e12) (w 0xa2c4ae47278e4e 0x149c2c8821314ff 0x21ec27181dd0a8e 0x15ec567872f0326))))) (q (q (q (q (w 0x147c38487110e4e 0xa6417287ef0ace 0x6540cc86e90baa 0x218c39c8c710e3e) (w 0x2fc3868c690e6a 0x218e0c283568a3f 0x186c39c8c5f0e29 0x147c3918a350c2e)) (q (w 0x31a62528996959f 0x1ba45678c6b0e3d 0x31ae01e8398959f 0x1c3425b89710e3d) (w 0xb9414c4c8f817e 0x2fc38681950332 0x1ba464785d50bee 0x150c44d4c8f8e72))) (q (q (w 0xe741d88c67158a 0x1cd428f8723187e 0x31843074c67959e 0x144c2c2833106c6) (w 0x65c633872b0a6e 0x1c7c0cd872f0326 0x320c067870918e2 0xb9462f871518de)) (q (w 0x1cd40ca8c8f0532 0x66405f870d159e 0x2ef418e89088327 0x1c5417281930e22) (w 0x6540cc8c5f0532 0x64e64780bf0e1a 0x1c420cdcacf18f1 0x4740c882b512ce)))) (q (q (q (w 0x65c59a83c70d9e 0x66414e829905ca 0x187c05f870d032a 0xd820cbc193159e) (w 0x136c0bf8711866e 0x65c1bf8ac50936 0xa64172851f0e46 0x6540cc829d019e)) (q (w 0x2b3c4b8871f0c3e 0x65e05f870d0326 0x168436785e51225 0x187c0cb825504e2) (w 0x64c38482990e72 0x1c340ca8199159e 0x13f40fb4197817e 0x1c9c12a806309ee))) (q (q (w 0xdfc2b3884f078e 0x1c5456287ef030a 0x65c30c84b70baa 0x1c7c067829905ca) (w 0xa7428f872312e2 0x2b3c39a81930e12 0x2fc38681950332 0x213205fc6e90336)) (q (w 0xdd42704193819e 0x65e1fc8c0c832b 0x1bd20ccc42b17c1 0x18645ec419b9782) (w 0x13de2998a0a89c3 0x30e228fc5331585 0x14fc3cf46cf8aae 0x1c262ea8a668dd3)))))) (q (q (q (q (q (w 0x15d235bc5570d6d 0x97c58e4575842e 0x1c562a58bc68e1b 0x2c1238fc18d1489) (w 0xf3420d47238c2e 0x10bc57a441b883a 0x1c2630b8708883b 0x2862393c4a91555)) (q (w 0xc4438f472b8682 0x127425183ca8e3f 0x2afc2d98bd68e5f 0xc5c25b85f70bf6) (w 0xf45a0473581de 0x2afc2fd85b308b2 0x12dc077831710ce 0x1e7e08a876e8e73))) (q (q (w 0x17ec4b8cc8102b5 0x282e0d4829c8bf7 0x1fe250cc421107d 0x12c44334a4581fe) (w 0x3e423445d78bae 0x2aae1d28a678852 0x2afe16582cd0561 0x8f411d88d10a25)) (q (w 0xf427d839a91a3 0x2b0e1d2851089f7 0x107c5124acf89be 0x49a512c465077e) (w 0x1f445664af581fe 0x2c162ea85bc959b 0x74258ec5a90879 0x226c22d4bbd808a)))) (q (q (q (w 0x2f1e24d84da9783 0x16a41c1856b09dd 0x2f66218848297af 0x2f8608082810569) (w 0x2476254891d0875 0x37a606c2410b19 0x30e605f86210c72 0x16f262fc5910a55)) (q (w 0x15a45da4c618bfa 0x31be2c8861498cf 0x22862b488a1139d 0x26d629685611369) (w 0x1352638c617113d 0x40c61c4c79894a 0x167a641c0ff0202 0x27aa647c2390482))) (q (q (w 0x86c35b4c9183ba 0x26235bc5990b3e 0x1240834099868a 0x214a649c2b30562) (w 0x13cc27883e30ada 0x15041df4c95817e 0x326613d8800992f 0x188264dc5b708b1)) (q (w 0x2fc0034621817e 0x189605f8624800f 0x18c2457c0bf115d 0x2fc3134631817e) (w 0x18b605f862c8c4f 0x19ba336c0bf0cd9 0x2fc334466f817e 0x18ae05f862a8cd3))))) (q (q (q (q (w 0x7fa332c0bf0cc9 0x2fc3d241ff817e 0x2a1e05f8a868f4b 0x214a526c0bf1499) (w 0x2fc17c4853817e 0x2af605f8abc85f3 0x2b4231ec0bf0c79 0x2fc5464ad1817e)) (q (w 0x28ee05f8a3a951b 0x2e6a5a8c0bf16a1 0x2fc38c4b9b817e 0x312605f8c488e33) (w 0x1bea05fc0bf17b5 0x1f325edc705090a 0x74a64ec5490a96 0x1aa264fc62d0cc2))) (q (q (w 0x18b4336467b8cf6 0x328e32781ac9943 0x2f6e2df8bdb0df1 0x138c0ee85470a4d) (w 0x329e62483ca994b 0x176416181d50425 0x19740e84ca98b6a 0x152c2e441d18cd2)) (q (w 0x32b631883ca9957 0x32be25c84b11895 0x312a658c39f077d 0x2dbc51b858f0926) (w 0x2a7441583f50c32 0x26641b34cb38616 0x126c18585950492 0x84c42386ec996b)))) (q (q (q (w 0x1bac38182270b02 0x186465a859306c6 0x20ac1858a9d07ea 0x134462548479966) (w 0x186442386130926 0xc2c54e882b07ea 0x141437e4847866e 0x2a762dc85670ad2)) (q (w 0x32ce0fa803103dd 0x8ce119823102b5 0x1202492c19f1249 0x201265acb290772) (w 0x201614c829b004e 0x4120dfc1bf0a0d 0x69c14c41058c4a 0x77c1da8528996f))) (q (q (w 0x32ee05a8c389973 0x32f626084bf0d39 0xb1416081d511b5 0x32fe43d861491b7) (w 0xaca660c3811959 0x14b2661c27901fe 0x31ac2804cc583ba 0x157c1e98c6b89fe)) (q (w 0x14c4764cc78ac6 0x332e315868a9993 0x3336293805f0a49 0x49a5f9c3b517e5) (w 0x204c6634ccf81b6 0x2fbc2158bfe998f 0x33462b8885297ff 0xb02669c61b0c1d))))))) (q (q (q (q (q (q (w 0x17d25c8c2bf1722 0x15942af86190622 0x15842b28b3e99ab 0x237e46f84d899af) (w 0x1f1c66cc3a5077d 0x152c27f8cc706fe 0x16f2663c5630abe 0xa142b185650856)) (q (w 0x337625287ba99b7 0x25a266fc0ff1865 0x13fa670c2b50b5a 0x81c61dc5011876) (w 0x119a671c5630abe 0x16b45fe4ce58202 0x159425e898a97fb 0x21142804ce78ac2))) (q (q (w 0x157c108820d0fa2 0x1584506420d8ac6 0x296c4b448458ac6 0x220423e4a0d81fe) (w 0x158c2b08cc494b7 0x33a618e8cd6998b 0x27c2675c285057d 0xbbc1a84ced81ea)) (q (w 0x22b645684da99df 0x6141aa4cf18b76 0x33d608a82c499e7 0xd60ab803502a9) (w 0x2122499c4a51265 0xe944e248498c4a 0xeb408189e4938b 0x33de33786c293cb)))) (q (q (q (w 0xa6267cc05f0771 0x8343a84cfb834a 0x33f62c48852841b 0x15842b2833719a5) (w 0x340606d8bae99ff 0x11aa681c3851081 0xe9429c8c45988a 0xc5c5e385f89a0b)) (q (w 0x1852683c55f0aca 0xe9423584bd1272 0x159440987c701fe 0x158c2b08b5d0fb2) (w 0x1c0c63b8793030a 0x342e252886c9a13 0x32343f28d090f76 0x25b2686c20d1a13))) (q (q (w 0x1f1c4ee8ce7074a 0x1ccc40987a9113a 0x16f42b08b5d0fb2 0x25b62b18565050a) (w 0x25b43dd84a50bd9 0x32343f285690ea2 0x25b61068d0d0efe 0x3bc1cd8cf1054d)) (q (w 0x31dc3c9818507a6 0x1e4a4eec4e70e06 0x1f943818c771286 0x1fdc3a84cf1991a) (w 0xb9467887bb13ba 0x1362106c20d12da 0x34244b6c77f19ce 0x1c0c63b8793030a))))) (q (q (q (q (w 0x1f446638ce293bb 0x1da4177853913ba 0x1f9463b8793041a 0x15845ae87d9191a) (w 0x694150420d8ac6 0x277626f8a848fa3 0x15a4663c38509dd 0x256c3c94ce389be)) (q (w 0x159459284bd19fe 0x1c0c1ec820d0a92 0x16ec3d4839a99e3 0xf4c077845508b6) (w 0x330c4aa846a87a7 0x25b42b0856501fe 0x23c424d83d30ed2 0x33740c283a50ea2))) (q (q (w 0xf4e3c9870311e2 0x6141ec8b2117fd 0x25544a187ba92ab 0x25b61c28b1492ab) (w 0xf4c3e389550e05 0x33fc3c98c230fca 0x17042a585490fb2 0x836106875119e2)) (q (w 0xee21e9c0db132d 0x1ac51d495580b2 0x33760688b50962b 0x19a2678c1a50a09) (w 0x127c26a4cff9476 0x343607b81249a13 0x2d6e2798b5b09dd 0x2b42687c27b0531)))) (q (q (q (w 0xe145194ad18052 0x12845734d1181b6 0x9f45264ae7870a 0xa3408588729a27) (w 0xf8426d4873885e 0x2b0426d4d15878e 0x28ec0924d178706 0x1e4c18887ee9a33)) (q (w 0x157c2b281851a37 0x173c24685e69a3b 0x1fe408d881a9a3f 0x348459f87c69a43) (w 0x15842b284a512de 0x3e407e86309a47 0x174417585e89a4b 0x14dc42287d89a4f))) (q (q (w 0x1d4410687e10a5e 0xb1402e88ec8fc3 0xf661ec81dd198a 0xe744da89e70fb1) (w 0x3fc619846b0396 0xbc412f8350908b 0x33141ce8c449a53 0x1f8638187e10ea2)) (q (w 0x167c622c21b0b31 0x34ae4ad8702998b 0x34ac66accd50f25 0x34143ec4d2b8fca) (w 0x1c0c3e383d90fb3 0x18542678751063a 0xf662b08565063a 0x1c0c3e387e10fb1)))))) (q (q (q (q (q (w 0x61419887928ea3 0x2f9a3ecc96f1a46 0xcc459f47e1830a 0x336c3b487e10f26) (w 0xf643a887d90f76 0x1c0c69585610aca 0x1ccc103884487b3 0x1dfc38185630422)) (q (w 0xcdc3c9420787b2 0x1f1c66b84d9030a 0x189a103c703040e 0x3f459c4211874e) (w 0x158e1d383c487b3 0x189a399cce7040d 0x4a406980d9008e 0x32f407f880912d2))) (q (q (w 0x81c3d385550842 0x126c47845558e06 0x157c2b285f90ea3 0x1e4e674835305ca) (w 0x15543e38703030a 0x6144ed87330efe 0x100c41345558e06 0x155466a47338b32)) (q (w 0x11467045558fca 0x341a3d3c0ff008e 0x1c0c2aa87bb1a3a 0x34743c947d98fca) (w 0x224c66147938e06 0x15943e38ce70efe 0x1c0c10384bd0ac2 0x1e4c68d47038ed2)))) (q (q (q (w 0x15543dd87d90e06 0x15563f2855f0aca 0x2282168c2d10259 0x199432d455f834a) (w 0x1da61ff83be8e07 0x74a3bfc85306fe 0xcdc30f47938e06 0x15842b2860d0c2a)) (q (w 0x15542f08207097a 0x147c4d14207841a 0x1556210891c841b 0x214a2b0c0ed1131) (w 0xc841aa4565897e 0x90c2cf425784ae 0x1f1e08186268f77 0x27923ecc31f0cd1))) (q (q (w 0x90c28947e5839e 0x85c2d04845847e 0x1c3224893843e 0xcc1cc46459926) (w 0x247611085a09133 0x13ca41cc3851071 0x20fc48185a9052e 0x255e0c389569347)) (q (w 0x167a4f2c0dd0c4d 0x12c65d4b398806 0x18c41d684689927 0xa0c2d74cd59a4a) (w 0x832141c55d03fa 0x156c141420d875a 0x12862508b568507 0x13045abc72f09b5))))) (q (q (q (q (w 0x1c1418cd789b2 0x61421080fd1a4a 0x18c457383ca800f 0xf2c1c5843a8507) (w 0x130425f86310e5e 0x4a43fc8469008e 0x1d0c3a78185000e 0x108468180d901a6)) (q (w 0x1cbc41f40078526 0x25a41ff8bbf0c62 0x36407f87f90842 0x1c3a78d0301a6) (w 0x10840038969074e 0x494692872e800f 0x108421e84d30982 0x2efe341832295cf))) (q (q (w 0x1fe407a832f0fe9 0x336e39f80070e82 0x108421f838d15cd 0x336e3a18cdb0e9e) (w 0xc2415681a51511 0x336c0678ab50eaa 0x2a2600387410e7e 0x241255ac4bd1505)) (q (w 0xa0c62d85a7094a 0x1d54210896907fe 0x340c06c80d3156a 0x3fc3fc87430e9e) (w 0x1fe455a87550e4e 0x1c3a08a8901fe 0xa0e2e885e8800f 0x18522e9c5d30b5d)))) (q (q (q (w 0x8642d0496998ea 0x336e41587829513 0xef4670c1850255 0x1084673c43f08ca) (w 0x11a41de812699d3 0x134c011812a9a0f 0x108421f843d15ce 0x1d3c3a18ce915cf)) (q (w 0x346e098817299d3 0x2e2c12280570426 0xcbc4b382c51762 0x3d407f873f10de) (w 0x347610383090e16 0x341e2108d07087d 0x1d04683818d1a39 0x33a6003874b19d2))) (q (q (w 0x1d0c08d8d2519ad 0x335e67480d90e9e 0x18c2683c2610b41 0x2d5a68ec3cb074e) (w 0x61409480470c62 0x3643a787430e82 0x11a41ff8ce901a6 0x2d5e66b87f90842)) (q (w 0x32f2691c1c10d41 0x2de41b342118422 0x1864270871f0c26 0x81c0c683370612) (w 0xbd40fc83228e3f 0x189431686830d02 0x17444078c5b03f3 0x1d542aa85ed0b4e)))))))) (q (q (q (q (q (q (q (w 0x128c21d83e30e3e 0xc24437873f0422 0x11a425e8b57068e 0x3640698cd70ff2) (w 0x1c2c3a58ce9019e 0xa4c00387430e9e 0x7fc33f40078842 0xe7c1e5421185ee)) (q (w 0xa8217ac3711a4a 0x208a17bc2ed034e 0x614150874105ca 0xef417a812b0056) (w 0x12943fc84650eaa 0x126c1f08ae7093a 0x1d3c06d843d087e 0x1084003873d0e86))) (q (q (w 0xbd61748282800f 0xef61c3839f1959 0x16ba33fc5770b31 0x211c38342cf859e) (w 0x78c29446818dde 0x15742ad85ae8d07 0x211e20085988e3f 0x1825abc3810795)) (q (w 0x1a640ca4b79811a 0x174a0cac39f074a 0x335e1cf81950d32 0x21ea674c3110edd) (w 0x34ae10383310e2e 0xb1a696c3e50aed 0xbac6874d2b9a56 0x335c167829a9a1f)))) (q (q (q (w 0x10840ca83bd04fa 0x128c3978c49087e 0x6561cf8421093a 0x10ec23280291925) (w 0xb3e37a84210ff2 0xf12649c2e50fa1 0xe9c1de4cd78086 0xf8c2d04d2f8702)) (q (w 0xcc45384d318796 0x34d63bc878d1a67 0x34de0d0819f057d 0x11a269cc1010175) (w 0xcc43084d3b8202 0x336e66d87569a7b 0x1d5c3ac85d51a79 0x293a69ec7590c32))) (q (q (w 0x7c1e34a4f8202 0x35062bd81c29a7f 0x1ffa678c56719e1 0x81c10947ff840e) (w 0x22d610388b48427 0xce2368c2070da1 0x81c47f4339840e 0x1b6e10386da91ff)) (q (w 0x252a182c2070609 0x81c453494b840e 0x251e1038946914f 0x272a4cdc2071335) (w 0x81c16f49cb840e 0x21ee103887a85bf 0x28524e0c2071381 0x81c4554a15840e))))) (q (q (q (q (w 0x28861038a209157 0x2822501c2071405 0x81c3c34a09840e 0x3e103800e8f0f) (w 0x21a21acc20706b1 0x81c51c4869840e 0x5610380149473 0x2be200cc2070031)) (q (w 0x81c57b4af9840e 0x2cc61038b3095ef 0x24ea4d5c2071355 0x81c19a493b840e) (w 0x2e961038ba4866b 0xbf25d4c2071751 0x81c5d142fd840e 0x313e1038c4e9747))) (q (q (w 0x2baa425c2071095 0x81c46d4aeb840e 0x32fe1038cbe91b7 0x32a2492c2071249) (w 0x8f42c64207840e 0x1d62654c5990b42 0x1bd461c4a839506 0x350e54887e29873)) (q (w 0x351637a80b50209 0x19044f880b501bd 0x351e01486f50796 0xb126a4c00f0d95) (w 0xc843364d4b8222 0x19f6315867c9a9b 0x160269ecd3d0ed9 0x56c2fc83f90466)))) (q (q (q (w 0x3c00c86c49a9f 0xc5c2ea8d4e9aa3 0x1e00386ec9a9f 0xafa531c18d14c5) (w 0x316c6534d538686 0x305c63e82790716 0x1dc421087070dde 0x32143794ca7855e)) (q (w 0x9e462d4d558eb2 0x23a26accc491aaf 0x34bc1e248e9873a 0x356e1b780d30242) (w 0xb941548a9d0bd9 0x2a7637e8bd5036e 0x12fc00384db1ab6 0x108460b837f019e))) (q (q (w 0x357460387d49abb 0x108421e8007019e 0x174433e4c079432 0x212c47b8a7e8cfb) (w 0xcdc4b3826504d6 0xf8c6684d5d831a 0x17ac2f682370ba2 0x34c26afc2e51336)) (q (w 0x357412a86f11ab2 0x1bac37a800706c2 0x63419b8421182e 0x1bbc60b8d5f0e0e) (w 0x108437a86eb0e0e 0x305c6ad84da9abb 0x12fc6ae80db0eda 0x352260bc4210982)))))) (q (q (q (q (q (w 0x1ffa6a4c019002a 0x356e1b2836b04d6 0x301e40d8c07182d 0xaa2032c0650789) (w 0x201260bc1a1033a 0x96c0c44d5d98b2 0x357e12a8b3884b7 0x1d042a389f10f1d)) (q (w 0x2c8c1554d618f1a 0x140c28385b90ace 0x3fc21d837f1ac2 0x1e5c0678c2b0ede) (w 0x35543a081b70de6 0x2864603878d0842 0x96c3344b239036 0x212c1b0425b8c9a))) (q (q (w 0x2e526b0c7ff180f 0x184c1b385670b0a 0xc4419b818d0bea 0x2c8c30c85d5097a) (w 0x3c00c86a0972b 0x1ffc42583689ac7 0x18646ad830f05fe 0xd94193884a9ab7)) (q (w 0x212c4f4436b86d6 0x27a61b582ff142a 0x189c516838b1979 0x9dc0db878d18b6) (w 0x21dc15382ad0ede 0x33c06c80d3062e 0x355437987410f0a 0x2c8c5ca881b0842)))) (q (q (q (w 0x142e2858a92945b 0x1bc2549c3450425 0xb8a591c75701b6 0x236c109828b02ba) (w 0x83610686fe85c7 0x1bbc3b280d319a9 0x10846ac4b958842 0x35413c8d5c99ab)) (q (w 0x329c37782ef1aae 0x130459188f10e0e 0x2a6c210881b097e 0x35661a3861e994f) (w 0x351c0e94d5d8b7e 0x145278be10642 0x32f431d865d01be 0x351e01484bf0982))) (q (q (w 0x28b26b2c079007d 0x13b40d64d5d9aba 0x32f414c8c590ca6 0x17b42f583e30b4e) (w 0x359e3aa873d05de 0x11a26b4c2ef0bd9 0x34940948631008e 0x35ae210818501a6)) (q (w 0xf2c6b58d470de1 0xa454d84bf0982 0x1c1a6b6c4210876 0xdfc1c588f1153a) (w 0x1bac4ac8ba48717 0xf2c6b68d6b050a 0x12fc26084bd0716 0x10ec0148a9b019e))))) (q (q (q (q (w 0x3574516881b0842 0xa621c5c293000e 0xe2c6534a9d8b4e 0x23943834ba5945a) (w 0x1c1a472cd6b172a 0x23941e5855511e2 0x16d42e682bf03ba 0xa454d83430c22)) (q (w 0x2e9440d84210876 0x130425e838b1ace 0x10ec0148a9b097e 0x3574516881b0842) (w 0x15562a38c0e8717 0xad4190850d03a5 0x19b2472c4630566 0x17aa5cac2e705da))) (q (q (w 0x252c3fb4ba5953a 0x44408581d50d66 0xd0c41d8d37057e 0xd342d04c0f850a) (w 0x351c13b83e30566 0x136c64183170556 0x6dc3b8838b0526 0x33c0038a190dfa)) (q (w 0x1bc421d843d0052 0x28b21f1ca2d0842 0x21da1f1c3e311e2 0x10841f1843d019e) (w 0xc7c2e943e38716 0x2dc527846911ca 0x1bd406f8c83000a 0x40c1d38468816f)))) (q (q (q (w 0x174e1a28bd081bf 0x23c43778cd516ad 0x10ec3b884c1097e 0xf8c210843d1646) (w 0x2042c043e3945a 0x21de0ad85f900fe 0x2da472c34518dd 0xf2c31d865d19aa)) (q (w 0x13042108cbd0d32 0x161430940b7897e 0x174e2e98a2096af 0x4cc10980871895) (w 0x32bc0ad81550262 0x1754472858f060a 0x33b40bd4bd18dd6 0x26645e886ff04a2))) (q (q (w 0x175425e83430c2a 0x23c4210881b019e 0xe2e1f1838b145a 0x36409487a71579) (w 0x1c1c516c0ff07c7 0x1bca637c7710f06 0x28b63b8876f145a 0x2da641c0d91ad5)) (q (w 0x28b464186f11a7e 0x123424d8c6f1056 0x1cbc25184d3094a 0xe2c21c84c10ee2) (w 0x1dc45738706816f 0x1dc457386f2945b 0xd4c28582b098df 0x166413f831f0b1a))))))) (q (q (q (q (q (q (w 0x96412f85670cde 0x1bc418b884f0bf2 0x17544158c6f15ce 0x129424d8421145a) (w 0x1a64360872f09a6 0x128c24684c10ee2 0xafa05bc0b70716 0x160443d83cf03b6)) (q (w 0x17e458481af036e 0xc5c46c88dd1242 0x303c285c5d5050a 0xe2c252849b000e) (w 0x2146a840b7816e 0xba41a946c18d8a 0x23760db855491b3 0x21c4516c87b16a9))) (q (q (w 0x21c638b82850626 0x2b9a5aac4a50715 0x123426984a307c6 0x2d544ce83ff01fe) (w 0x2dc3ad838b0dde 0xc1413380a687c7 0x1e40a9815b02ca 0x267604880a682cb)) (q (w 0x34f43778c8315cd 0x12f426084a50e5e 0x2dc1f1875b0716 0x2c8c57386f0816f) (w 0xb4469c43e38526 0x10fc0158627149e 0x355c13c8cd5053a 0x2eca168c64b0842)))) (q (q (q (w 0x1bcc30a8c6f8b0a 0x62c0c685d50d9a 0x320e06d87070686 0x62c30a8c6f0d99) (w 0x1c1c37985d50686 0x12f4641818d15ce 0x130439782d107c6 0x66c24684a3197a)) (q (w 0x1ada641c0b70716 0x18542c28bd1041a 0x312438383430baa 0xf8c25e80cf01b6) (w 0x32f4260872f05a2 0xe2c0cd848d0946 0x3252106cc83016e 0x13a412c829d04f6))) (q (q (w 0x1adc2cc859f09da 0x185430c85850de6 0x1c1c2ea8aa10686 0x12f4210843f15ce) (w 0xf8c106819b0982 0x66c65e872f05a2 0xe2c24684c10946 0x84a05bcb55016e)) (q (w 0x55403f820d8262 0x2482168c30502b6 0x137c61e438b836e 0x13a60988c0687c7) (w 0x1fe2573cc0f0f05 0x1a043794b5581ea 0x12c69081048d03 0x2a6c23284d70052))))) (q (q (q (q (w 0x1fe440d80b50876 0x142c3b741058842 0x126c0038ae71056 0xc44411482b894a) (w 0x20ac3ac876d1537 0x20ae08284a50936 0x1bbc383850b0de1 0x1294415895b000e)) (q (w 0x41605b81050936 0xcc446d826b1701 0x2c8c0bf80f50dd6 0x31f44b787f901b6) (w 0xb8a285c293000e 0xcc41b1826504d6 0xc3c5aa88da85c7 0xcc42ea861905c6))) (q (q (w 0x356c37886eb0e0e 0x142c64287070dd6 0xa4c00384211aaa 0x186418882e28a17) (w 0x1bcc38385d5066a 0xef219ac6f10dd6 0x3e4210846501fa 0x36c3fc819b087e)) (q (w 0x12740038421066a 0x41428584a3094a 0x3746a24007816e 0x12c63e8933066b) (w 0xef63fc842108ca 0x119402583351035 0x652285c7f90842 0xcd40cac841070a)))) (q (q (q (w 0x1194025819b0a16 0x1c1de87f90842 0x1c4ad80b7020a 0xb3c21e4007816e) (w 0x34fc65d404b8842 0x34bc42041058872 0x1dc4025849d020a 0x1fe40818101055e)) (q (w 0x10840038465148a 0xe7c397404b816e 0x654157877119aa 0x119402584d5094a) (w 0xabc3b887f90206 0x1e05b8421000e 0x29aa025c40f0c19 0x134453540b78962))) (q (q (w 0x61c26c41058992 0xb3e45585f6832b 0x32da19ac57f0bf1 0xc8446943bd85da) (w 0x358a285c58d181a 0x546a8481b802a 0xc9e19382129057 0x2b9e190825906a9)) (q (w 0x27b618289ed0425 0x293c591c23f03a5 0x77415f4b5597c2 0x301e0988d609703) (w 0x9c40444c0d82aa 0x30340a8836107ee 0x1f52044cc070ffe 0x76c6a543f7975e)))))) (q (q (q (q (q (w 0x6d414486b0980f 0xc9a606c2ad054e 0xe1c6604327865a 0x34c06c8630865b) (w 0x21e408586c8981f 0x2564455887b180e 0x1bac38387b110de 0x85c1ab47b1850a)) (q (w 0x3256196843e9907 0xf0a196c36f0659 0xf0e1d384690086 0x329e43d89150425) (w 0x1a72274c99b09d1 0x8740d64cb78cba 0x77428987d69977 0x33062ad85590396))) (q (q (w 0x30fc663ccc70f9d 0x15642ab8ac30fae 0x3356003874f0ab6 0x1f5c1c288dd0f9d) (w 0x1d3c2ad85591586 0x3022676c37f000e 0x2b8421f87cf019e 0x15742d7827719da)) (q (w 0x1d9c210874f0ab6 0x23a41614c09800e 0x1df4660827719aa 0x10842ae85af04f2) (w 0x1c3a78c090ab6 0x272c132899a800f 0x22f4387436b86d6 0x28b44a548e9833a)))) (q (q (q (w 0x1eb2516c2a712b2 0x14a2604c1110216 0x33562a4898f931e 0x28b2676c9f10d8d) (w 0x270c2944a2d850a 0x34be19f82be9a43 0x34ba4b7c18512dd 0x28b269fc94b03aa)) (q (w 0x25043b64d47819e 0x10dc2438c231aa3 0x1dac377818508ba 0x1c06788e91a8e) (w 0x355641f87d29a8f 0xa14153830910e1 0x6341b54871819e 0x21c43b587590c36))) (q (q (w 0x1c06788e91a8e 0x21c625e8a0686d7 0x28b269fc2851a7d 0x75447b48e991d2) (w 0xdf41bd82bf0b7a 0x24840d7811110f6 0x3ac07282851a7e 0x34fe1a18d36945b)) (q (w 0x6bc5044a2d945a 0xb0c0cf894b1242 0xa144748a2d140a 0x28b658c871691d3) (w 0x54258cc25102f1 0x185c41440838106 0x332666481f49053 0x1db46a3c4a50879))))) (q (q (q (q (w 0x27342a585c50c2e 0xdac003876b0842 0x15242e2436b91d2 0x27360d9896091d3) (w 0x1b926aec6e90dc9 0x21740444d6180da 0x17b2044c3090fee 0x33c681485d8936)) (q (w 0x84c47b8a429ac7 0x2c4e2528b129487 0xd8413582651485 0x359e1848337031a) (w 0x1b926b5c4c90e39 0x353c0c58d6d9a0e 0xc5c2fc85671ac6 0x1c2ea84e70936))) (q (q (w 0x1f9c382818509b6 0x20cc52f4d63800e 0x1f9c3ca87f9097a 0x35be07f870494bf) (w 0x1e045898d6314be 0x2b5252fc36b000e 0xaa44a585b5068a 0x135c06784bd055a)) (q (w 0x10843828185087a 0xd1c2f081b70e6e 0x1c52f87d3094a 0x29ee0388a7a9627) (w 0x2c4c3ca87371acd 0x2f741564b13800e 0x1c38287e7062e 0x358e55a87f897bb)))) (q (q (q (w 0x1f4c0db8bdd0f2a 0x84a5eec0070fce 0x35bc5ee4d6792c2 0x1c3c08a5f1626) (w 0x27d46b34a5f86d6 0x7dc12288ab186e 0x12f43f44b1383e6 0x15242c88b5c97bb)) (q (w 0x290e4a58a42986f 0x14026b3c3f10b05 0x16045814d6f918e 0x21fc5894d718e12) (w 0x129450c487f836e 0x286466c87dc9433 0x297c2e48549070a 0x2c4e21b845d090e))) (q (q (w 0x12945b388f10f19 0x121c58987d50dfa 0x2c4e52f845d086e 0x117421b84871845) (w 0x2c4e5898a5f1ae7 0x231a6b3c2311acd 0x231e28185010076 0x10dc589854b1129)) (q (w 0x84a52fca5f08ba 0xa9c1568287035e 0x29ea6bac94b1627 0xeac2354a7b84da) (w 0x186c3c74d778982 0x16240e685129af3 0x33462b78cd09af7 0x1d8a6bec0e50d89)))))))))) (q (q (q (q (q (q (w 0x297c3b68a5f1432 0x3606210843a9aff 0x32f426a4d83894a 0x284408081030c4e) (w 0x29ca6c2c4a50eca 0x36145cb8b870b0a 0x360c1bf8381070e 0x1db41b587570ee2)) (q (w 0x1c52f876b1afe 0xe1e19b8baa86d7 0x185c47487a11291 0x1d8c003876b06d6) (w 0x152c6464d7f94be 0xdac003876b1afe 0x2b2c21d436b94be 0x2b2e188875894bf))) (q (q (w 0x13446bfc5930c29 0x360e2dd89230e3a 0x20326c2c399114d 0x163c38e4d878302) (w 0x362e14382129b13 0x231a6b5c4d11ad5 0x2d9a5eacbd513ea 0x1b41e24d8d890e)) (q (w 0x10fc14a84f29b1f 0xe144a242958b5e 0x13ce1b582ef0ad2 0x364607e8067024d) (w 0xfde06d842107ed 0xfdc1b54d938e0e 0x94430a43f78e0e 0x77466a4d9582f6)))) (q (q (q (w 0x366617787729b2f 0x342a6cdc37f12a5 0x180c4034d0b85de 0x36760ee8c25058a) (w 0x1bf26cfc2ef1a21 0x13ce1b5893309e6 0x36724e1c9c306f1 0xe944a44d9d8a92)) (q (w 0x13cc1fb4da18fba 0x117421b848687ef 0x35641fb854b0b92 0x7a612281e887ef) (w 0x13ce08581110d65 0x3072618c1851861 0x13ac21f4d598a8e 0x368e11f8a8c89d7))) (q (q (w 0x369e6618da5856a 0x32126d4c0070e09 0x36a421087e7094a 0x1bca6d5c00706d6) (w 0x1e5c2528c8507ee 0x186c1fb836b0842 0xd7462e43f79b56 0xcf448a435d9096)) (q (w 0x26460c08990922b 0x26f262ec1111b2d 0x8bc0a949bd8842 0x321625e8810845f) (w 0x1bf26cbc13302a5 0xfdc6d58c6d1432 0x36be499836a9b5b 0x36c6d78c6d1379))))) (q (q (q (q (w 0x36ac1fb836b1b5a 0x36866d087d4937b 0xfdc6d58c6d11d2 0x197465e49bd937a) (w 0x36be25e8ba29b5b 0x36c639484210fd2 0x26f46d88c9d0b89 0x31b41fb8dab1432)) (q (w 0x23224decdab07ee 0x2a3264ec279034a 0x31b46c94db1843a 0xdac4de83f71b56) (w 0xeb41d58cac87ef 0x364e0e78ca0937b 0xa6c14e82ed0359 0x9b413382129b57))) (q (q (w 0x36d62f088329b67 0x32526dbc6510c69 0xdaa64ac0f90842 0x36d46d481850fe2) (w 0x32526dac00707ee 0x130425f8db501fa 0x36a406d80070f56 0x81c4ba4c9586d6)) (q (w 0x21e4135884b09d2 0x81e197818d06c2 0x339a274c27112cd 0x81a4bac42101b6) (w 0x1e044ba87950622 0x32543fc80f501fe 0x1cdc1fb836b1b52 0xc7c6a64207800e)))) (q (q (q (w 0x16441a28976992b 0xc141a2861099cf 0x15ec4214d4d8bee 0x36e625e8aa09b6b) (w 0xfdc003878112ea 0x25d61b58da9040e 0x25d46ddc0ff1795 0x25d61b58da901b6)) (q (w 0xb2c108c21d0421 0x1cdc0c689e89b7b 0x27a42ea82e29b7f 0x1e0407f8d6285c7) (w 0x25d43ca8dbf1ac7 0xfdc00382071b52 0x81c30b83f6840f 0x36a61bf855487ef))) (q (q (w 0x137c14a85cd14bd 0x171a14ac421070a 0x117421b85c7890e 0x20aa52fc3f7040e) (w 0x17da415c4c909a2 0xc143914dbf860a 0x217e42f829a9b83 0x2da6e1c18b014d)) (q (w 0x363437940b78972 0x138627087fe9b1b 0x17543078413146d 0x7ae0f58b1e9b8b) (w 0x28e26e3c0bd0585 0x63c1ac836905fe 0x93416242ff865e 0x22ac6da8a2086b3)))))) (q (q (q (w 0x1e3a51bca37068a 0x2541094db58a72 0x372e2b388d69b93 0x35cc00382070ea5) (w 0x13fc6a085029b9b 0x373e6b987049a83 0x14a26e8c53f0fa5 0x16445b74dd380b6)) (q (w 0x37562c8852696df 0x37366e785431b99 0x1f7c6e7c543000d 0x16526e6cd731b9a) (w 0x1ffc5b74dd78492 0x200a50aca15061e 0x34da5b7c92b1976 0x14dc3e64cbb865e))) (q (q (w 0x2f560db8bd49bb3 0x28546edc5390fb5 0x1d4c1038d6305c6 0x178441987370fbe) (w 0x358e6e78dcd1ae6 0x373610989251ba9 0x35cc6b18dcf0f29 0x35ce25885f69ac7)) (w 0x140253fca7f0425 0x6eacc3b0452 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(22,7674638256168252850309),(26,990895282853200005),(37,1153058958460182727),(50,57179302404103),(65,6936754982421592703109),(68,7121258456904046477460),(76,999912928475087002),(77,131401304367238),(91,1139532215585603648),(95,32040223829836485148057604),(101,100067639189659),(111,47834259185671),(130,122609238278208),(178,42041297915283468525867320578510225541),(180,1004423673317326988),(201,81917307691044),(202,6308765713),(203,16913375373),(204,1121518367436087446),(205,5704802357),(213,1315079681447600132),(214,1315106069726666756),(223,8707908163811694452869),(225,810742502202318980),(226,136904701436071),(227,8412530547011919970436),(228,1026919682631049348),(232,32038674285319895036256262),(233,1324114368627269638),(242,819750800968704134),(243,1035923583082487942),(244,1035927981732978822),(245,591805464999363113123472277638),(252,1338797509208871199600474637516804),(255,1806001728584532012),(259,9150346227178059522133),(261,8781650081018635673734),(262,95669055668379),(263,1026924081684324520),(264,37480611406061045989883941),(265,102266259734690),(279,8117418667880270217364),(281,1067474069577007252),(296,16040902799),(299,292764215503224849),(301,980480550009685442547434135576),(302,292766964148076561),(313,864788446912512165),(321,68726724984891),(328,837769598330101906),(330,633901768509592019668034035765),(337,619042261483807790925434208406),(350,9224443998025533767702),(359,77380587633858429484122274),(360,76472675441733133845823633),(363,9298023808193998979227),(367,105015844151461),(368,124258908332187),(369,77380587377135658672136354),(378,68726725025851),(379,454899300049461268),(380,37480611392548597437677612),(382,140750441693329),(383,9445872482560169492625),(386,139100905914530),(402,1801474489457229870),(403,869299743725289634),(406,32039855016569794759639046),(410,9335178522163913654445),(412,824258248483979412),(413,15973728443),(428,1076464776828543126),(430,77680605177708426292412578),(437,6235476935654773530676),(438,80273342496835),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(451,137455665397953),(453,1031427681043259561),(455,11953940565911115702276),(460,116561924366468),(461,125358017388676),(471,12027736550504854511622),(475,7600851279873414643848),(476,126457663250566),(477,126458200121478),(478,454899300049502253),(481,468422195505823751),(485,15053020595190753755202),(487,923326993851793540),(489,4612100396326377136153),(490,932334193106534532),(492,47830903496711),(493,986377388634980484),(494,119860593524899),(497,88859885128368867582066694),(507,9482387620504831451221),(525,1712272),(526,1026939476591943827),(538,1126021967399051411),(572,14966907031),(583,52232909922324),(592,68725584339004),(609,1576312102623821902),(624,1139536612759691426),(626,15436906723),(628,7121289989798489227409),(629,3726688205987186515988),(633,1135007721545826428),(635,544992186539229222),(637,128106796458149),(645,110620808131332980313874485),(655,544992186538844167),(656,990912327162527892),(682,1040457421158686884),(687,743162664973017148),(688,1031445275444158597),(689,57180443181063),(690,2150170652891555898194182166396972),(697,563007134804754509),(698,563007134804353069),(699,13429788191944442740780),(704,130307430383788),(705,138554371571884),(710,1648378493358686254),(714,131407076245678),(737,1153058409308528856),(739,140754200215764),(745,9445732859425439613078),(747,140754468692149),(765,77380587534779238151618708),(767,999887088206897294),(784,1751936540138848260),(785,999903581619536019),(786,1769950938648330244),(787,1787965337157812228),(788,563009333223923732),(789,1751958533056086060),(790,1823994134176776196),(791,990909030104334357),(792,1842008532686258180),(793,959366236768223379),(795,3318025),(797,3252501),(798,25389877416323669033009156),(799,3318037),(800,3350805),(802,1744450652739608897723787269685252),(803,3318039),(804,3219739),(805,3350811),(808,3219749),(809,3252517),(811,3350821),(812,3186983),(814,3252519),(815,3285287),(817,3350823),(818,1769972931565568044),(819,14352044320389790793794),(820,1783483730447679532),(821,14499618272979467206722),(822,1819512527466643500),(823,1842030525603495980),(828,3350833),(829,12876304794493026664514),(830,309522188201296226113074610220),(831,110016824872914675193970732),(832,68174016315416),(833,8560329705973257527431),(836,125358017388679),(838,3252549),(839,3318085),(842,3252551),(843,3318087),(844,14942340130748496445506),(845,3318109),(846,14610298737421724516418),(847,80273342496875),(848,92368775725188),(849,1026900988382969956),(853,954843394345042004),(856,864771401797632064),(857,1134987379439861884),(858,3285357),(859,307042379040186887254869377090),(863,963850593599782998),(864,65894058047291064350457910),(866,819735405523927094),(867,1035908187637710950),(868,80273342496792),(869,810728206269186100),(871,15053034108739421585474),(872,1040435979809554582),(877,76171514145718916993065096),(884,68726255263761),(891,1031448572636463213),(897,1328620168083259436),(900,139104932700348),(902,68723839180832),(904,106115489988768),(906,636377653938286083874718392489),(908,2150098844208105591415719610859524),(910,1117012568181407864),(911,7181320242),(913,76473745415907913985859652),(915,563007134804648013),(917,1153048511153365167),(919,15053020596840490975298),(921,267427088857212585831322714178),(922,1153060608197435573),(924,1153060608130326709),(930,8560329705973257527465),(936,14831591449),(942,9445872513899875238061),(948,57180980633668),(952,1491011),(953,32989040254996),(959,32734389589141783927652375017132769324),(963,824256599887724694),(969,32040297616812779986280454),(973,68726456885296),(975,968379483134885942),(976,1035926876180766772),(978,14647138180723541983236),(979,391843405828792327),(980,959366238378991749),(982,1116972980930379896),(984,6752323575428915626008),(989,57178832896047),(995,119989097627488584571437060),(1000,90713736257556),(1004,119687567144360528807575596),(1008,562985691710398489),(1010,468430991934283783),(1012,56631157776466),(1013,56630687973455),(1014,9194766406),(1015,1139548160517644476),(1016,382835107532316694),(1017,12148121733),(1018,104465887043734),(1019,103366241099909),(1020,51682885672982),(1021,563009333223923780),(1022,68726255427620),(1023,106115691282594),(1024,382838957232504857),(1025,382838957366747161),(1026,247607957346947703477347958790),(1027,1071984270166614182),(1028,391843406298685460),(1029,71636714075510014758789289),(1030,17593863946257),(1031,67624126308374),(1032,51682885394454),(1033,136904768676053),(1034,1130524467246309524),(1035,34088551882774),(1036,140754468831452),(1037,119860593524904),(1038,846776246486589580),(1039,139104932954332),(1040,495453140528439366),(1041,139102986444988),(1042,141303955292224),(1043,32040039506532928642973762),(1044,139104932823228),(1045,122609238196278),(1046,139104932921560),(1047,7969804170244597121076),(1048,66527836299312),(1049,141295566651456),(1050,12282282134),(1051,127005875314838),(1052,468429892288667684),(1053,12282380438),(1054,1049444274347475008),(1055,55531511914578),(1056,47834460618772),(1057,140754468831420),(1058,468430992672546863),(1059,59380607868999),(1060,25994340200031293565616132),(1061,869296994543542434),(1062,30240126828564),(1063,9335178504564948467744),(1064,118761685827734),(1065,262470492037476332793191841836),(1066,968374537145360519),(1067,12617949331),(1068,117110606307475),(1069,68727664713788),(1070,121504424362044),(1071,77380587633788601904807956),(1072,106115154387079),(1073,35738154827801),(1074,468429891147554852),(1075,1153060609606779061),(1076,77380587498732848208527522),(1077,1139529467276443796),(1078,68726255484988),(1079,103366375415956),(1080,137451705065567),(1081,14295687315),(1082,117110270509203),(1083,626473226154834526316784681105),(1084,855784546259771542),(1085,105015642783906),(1086,118210453495986),(1087,9335097462316812542088),(1088,116010759012502),(1089,9335052421375286984858),(1090,46733808001044),(1091,8560329678483520290951),(1092,6493974569610265034885),(1093,1157562007659642944),(1094,1026919679208005684),(1095,1017933926738911410),(1096,45633759518740),(1097,6979690533),(1098,136904768667860),(1099,13540387581146570522690),(1100,116561924366473),(1101,13221298246),(1102,1126024165952250003),(1103,140754468847838),(1104,563007134804443172),(1105,1026920778719633462),(1106,563017030878896181),(1107,9298203974172413624516),(1108,9298226493818341236872),(1109,1139514621721690274),(1110,959382182505381920),(1111,262468981064678267941168398340),(1112,8389378125),(1113,91812912316438),(1114,76170886956420413016080517),(1115,11990861078954968186946),(1116,32989040255012),(1117,1126024165750956215),(1118,100617461989524),(1119,549710061984640715829202239622),(1120,16980336855),(1121,990898033511268492),(1122,1126021967399051474),(1123,8560320698774942154901),(1124,382835108740366361),(1125,9335097462319832735908),(1126,1017933926738911415),(1127,3984965149814021595204),(1128,3837386668333064380454),(1129,34088551882790),(1130,57181383336006),(1131,1062977070778040389),(1132,562985691710447648),(1133,7010587001310781128854),(1134,1040457421158785193),(1135,137454926938144),(1136,1139534965237235890),(1137,990895282853150867),(1138,137454457438383),(1139,1026926273861558336),(1140,140754200354985),(1141,51683221053465),(1142,117661570228358),(1143,1026920778988101686),(1144,6174547993),(1145,1153058409375523029),(1146,68727664451629),(1147,138000387637410),(1148,562985691106377760),(1149,463922444504588313),(1150,68727664549933),(1151,140750441808034),(1152,83015275585544),(1153,55531511914516),(1154,68727664844892),(1155,4612068860133533720601),(1156,140750441922748),(1157,563005484463202329),(1158,68726725189652),(1159,999905232900243598),(1160,414377898519330836),(1161,6174220305),(1162,122058341351574),(1163,1026919676791791668),(1164,83015275585556),(1165,1026920776303419446),(1166,57178698678317),(1167,1026937271394050132),(1168,103366375415972),(1169,14765744338),(1170,1040433780048076967),(1171,125355600879725),(1172,990895284665188492),(1173,382836208453320729),(1174,414377899526103065),(1175,8412580039323250327572),(1176,1031427681043259565),(1177,562996687028002841),(1178,105564391309337),(1179,58035080926042198874169369),(1180,105007723020320),(1181,76473745596095335159365794),(1182,92370050818182),(1183,864790090676076569),(1184,8389304352),(1185,68725181521945),(1186,4612172464368527114300),(1187,869298644079460514),(1188,6778691654),(1189,103915996954786),(1190,8560320698775009263749),(1191,56631627538470),(1192,68725651431484),(1193,68725181546556),(1194,126457663250575),(1195,4362584081),(1196,99517749108884),(1197,6308765721),(1198,1126004373065261234),(1199,92368640614409),(1200,9335097462319832473764),(1201,108307600261140),(1202,46734747738180),(1203,869298094457880736),(1204,1126021965384876136),(1205,562997787881807897),(1206,68726456885333),(1207,563001636172603417),(1208,8744783632612264771732),(1209,869299194305052817),(1210,74959636293042663605313601),(1211,140754468847806),(1212,105007051751446),(1213,30240126844950),(1214,6174547985),(1215,972894631594008597),(1216,391843407506751513),(1217,47833453846550),(1218,45633423851542),(1219,391851654179504153),(1220,130300517253180),(1221,137454927200439),(1222,238708374114467845),(1223,8560329705974331129990),(1224,35738154639377),(1225,7674638263316085088398),(1226,68725651243059),(1227,563000534983155732),(1228,1319004),(1229,106115557081250),(1230,6494042131851214160008),(1231,8560320698774472663204),(1232,1044961022799618212),(1233,31435797966661147397955637),(1234,486445941139071012),(1235,495453140528291910),(1236,4058752127208035762198),(1237,1153027619626958993),(1238,1153060604975915181),(1239,1044962122512515238),(1240,1121523316177813670),(1241,8117414164280642797713),(1242,69823804902881143901438114),(1243,77380070868302693309612176),(1244,972895730301067411),(1245,1062975421308764229),(1246,2150190460839210870385628521054212),(1247,468430992873758767),(1248,1153027620096721041),(1249,7342628397935618048132),(1250,468430992404308006),(1251,8781695141208258961583),(1252,752161617890566242),(1253,9445602261084499361952),(1254,9335097462319832473769),(1255,68727664844860),(1256,1071983720075149383),(1257,77380476876838841680847026),(1258,576949881743031782161245421718),(1259,136904701681880),(1260,9445863475360914858144),(1261,5704884256),(1262,563007134938996804),(1263,8781474434586324025489),(1264,1044962122310148135),(1265,1040435979809603759),(1266,119989023840511190087385094),(1267,56631157776406),(1268,77380587377132908953485472),(1269,106115154460838),(1270,76472675441738631538278548),(1271,105014636109975),(1272,56630687973398),(1273,1044962122310688903),(1274,124807187701924),(1275,13221298184),(1276,124806717800596),(1277,8449626707038779580580),(1278,8191210148874247389329),(1279,1031423832416747653),(1280,131403921899695),(1281,9445872480361146392738),(1282,100617462079638),(1283,137453853196399),(1284,824258249155166358),(1285,454892702778163205),(1286,391851654649405465),(1287,6494006103054195196039),(1288,56630687997974),(1289,1130534910794539170),(1290,1139537712271302818),(1291,1153039715060170912),(1292,68726255444053),(1293,106115154362518),(1294,1153043558652370966),(1295,1130533264211607716),(1296,1153043562075881634),(1297,1135032458745126981),(1298,66498779058369930642251846),(1299,465520164715451854924640624661),(1300,103366241173637),(1301,4612172464368527310884),(1302,12148039744),(1303,130307430383781),(1304,968389381894357087),(1305,382843355748802580),(1306,140754200223957),(1307,9445872502353996193954),(1308,869296994543485073),(1309,14647012062339038109700),(1310,9334975842585475760268),(1311,7822234720708013883476),(1312,60480119677005),(1313,99517480665250),(1314,423386199433338905),(1315,140754266480735),(1316,7181500464),(1317,14429888659),(1318,25994340335139282386731012),(1319,47832917008403),(1320,34088551653395),(1321,118210453495989),(1322,6107603012),(1323,8781650096413811916950),(1324,1117015317564457080),(1325,8191327264456335212694),(1326,8191210140627239051399),(1327,761166618121920597),(1328,16980304065),(1329,10805051408),(1330,1139529467276443829),(1331,47833453633555),(1332,8117540287063797440645),(1333,981897982156210240),(1334,7674638256168252801157),(1335,999917878962176023),(1336,139103120662718),(1337,15905701992),(1338,1153027620096835744),(1339,8191322747111268819079),(1340,6494033124651959435400),(1341,779215655006249095),(1342,876648),(1343,75564874335439679986696354),(1344,59380608000079),(1345,1139532763595538484),(1346,563007134804754500),(1347,37782916774043436552929324),(1348,59380607721517),(1349,17614096554156082120664081284723015724),(1350,3910998008641286946860),(1351,68916889244808477129744544),(1352,8389484636),(1353,105015844110498),(1354,68725651243067),(1355,137454927200449),(1356,1117010915222388856),(1357,16980345025),(1358,67623992074276),(1359,140750441906352),(1360,140754468716727),(1361,1139542110049312935),(1362,17614096554156082120664074686847877136),(1363,30239858483222),(1364,68725651152941),(1365,56630687506451),(1366,68725651284027),(1367,4612172464368527310916),(1368,468430992672219143),(1369,468430992672809039),(1370,16980123743),(1371,139104932782255),(1372,140754468659383),(1373,486445941273698372),(1374,168797668150216573936684183442075429158916),(1375,33539064520742),(1376,3837377684776262672452),(1377,495453140528414807),(1378,990910129817288852),(1379,103908211408928),(1380,105016044560416),(1381,1139514621653680180),(1382,1026940575633997924),(1383,495453140528439383),(1384,25389988159855548839403526),(1385,108312969494662),(1386,9298285049410798223550),(1387,76170185763930494244798588),(1388,990909030104334517),(1389,990910129817288885),(1390,999917878962077719),(1391,130856783429755),(1392,58830852235332),(1393,981902380337037398),(1394,999917329072046230),(1395,35737819275296),(1396,1139547059999326328),(1397,9335115471767049961634),(1398,468429891281420293),(1399,117110941868213),(1400,999917878961684551),(1401,8412688192243149996164),(1402,391843405828882440),(1403,1026940575633998021),(1404,68916815471344631917691028),(1405,9445804950009457393862),(1406,1121517267924459668),(1407,1004420928095387712),(1408,14429905074),(1409,139104932954300),(1410,139103389237426),(1411,14027423943),(1412,12617949347),(1413,138000857333908),(1414,999917328870326343),(1415,999917328869679127),(1416,1135007167897313334),(1417,6936791018916199809172),(1418,14647012062339038109705),(1419,106115020128404),(1420,8818579617206003564698),(1421,68726725247067),(1422,54432000286740),(1423,70126220951332925597876358),(1424,1826848),(1425,1324114369768120326),(1426,1153058958997176526),(1427,1153060608264618190),(1428,69823657410009289765077124),(1429,14429905077),(1430,8117490733720645304465),(1431,309517049860865112452306141250),(1432,959366238379032738),(1433,6493974569610130817159),(1434,57179168251921),(1435,57179906801696),(1436,57180980633648),(1437,959370086871089316),(1438,31435871794158843363450912),(1439,137454927143102),(1440,130307430326404),(1441,852035),(1442,468430992874135631),(1443,468430992672677920),(1444,57181517504580),(1445,8560081976655523119113),(1446,463906499438460975),(1447,463901001544548359),(1448,144296838723706290810476723457673614475268),(1449,7084310912915574169664),(1450,10847144930335655092230),(1451,140752388079727),(1452,120411020517574),(1453,88255422209552704338296836),(1454,1121527164670107874),(1455,131407076188294),(1456,6308438033),(1457,126455112196167),(1458,468429892288561160),(1459,16711876801),(1460,563005484933062709),(1461,125355600846953),(1462,131404995559591),(1463,88255274563518880117104644),(1464,7010550965915685666961),(1465,7969961822626344386710),(1466,1826908),(1467,6913015887),(1468,7305658333200229924999),(1469,126455112474729),(1470,9335178527112722612397),(1471,990912328840544404),(1472,1040435979809603753),(1473,1062977070912282788),(1474,56631157776469),(1475,1121526065091354820),(1476,100616589467780),(1477,99517077823622),(1478,91816133959767),(1479,959366237707739270),(1480,8486358058452854882472),(1481,16980287681),(1482,14905446628856040955950),(1483,136905171460325),(1484,140754200355045),(1485,2150168177918503742550628370685956),(1486,9445872482560639467693),(1487,10810269458237556883522),(1488,990910679573217349),(1489,140752388104354),(1490,563000534983155748),(1491,468429893161099300),(1492,7121298999747663904913),(1493,1126036810940031166),(1494,1035925232349929606),(1495,55531042127892),(1496,125906363785389),(1497,60480119382033),(1498,59380540940324),(1499,68725584355360),(1500,8389238816),(1501,563000535318634528),(1502,1324087980348203017),(1503,1765446242529656878),(1504,8117540287059636060230),(1505,1126026915805282482),(1506,990910679573217413),(1507,1810464),(1508,66498779337639292866560134),(1509,35735805804564),(1510,8117526774614507036806),(1511,1062977070777794597),(1512,76473376674746098917736472),(1513,991299),(1514,8560320691076750287017),(1515,57181383319629),(1516,999919528229519510),(1517,1121515609998917656),(1518,122602459422802),(1519,17593863929873),(1520,47832447107091),(1521,139104932839614),(1522,972894631594926228),(1523,562985691710398496),(1524,1076417492459208774),(1525,999917878962176135),(1526,999917878962151559),(1527,1121518367436087431),(1528,8560329705973257412743),(1529,1040453574143393927),(1530,70126147164364328817426564),(1531,71637304344289428509073540),(1532,1130540411641463015),(1533,6308945987),(1534,81919186796597),(1535,75264118773202451481403598),(1536,8191322758109539254407),(1537,8191286718314249896071),(1538,1130525566757953671),(1539,104465886945415),(1540,1116993323036344440),(1541,990910679572709523),(1542,58035376132518366397120576),(1543,15089819494548301324294),(1544,138554371571901),(1545,999919528296767623),(1546,136904701575337),(1547,12148039828),(1548,120411020517526),(1549,562985691106394148),(1550,8560329682331811217544),(1551,9335178522162772115504),(1552,35738154827793),(1553,16980582616),(1554,1040432131183288470),(1555,140754468454511),(1556,544996034964373574),(1557,1031424932129874068),(1558,106115154362391),(1559,70126147164367078200475797),(1560,3210116310531607797785),(1561,423386197419933718),(1562,981901280825409620),(1563,1121523315976298665),(1564,1918569481602930360324),(1565,71335183677961894102401192),(1566,88859885128367218314625030),(1567,1040457421293019305),(1568,57180846399558),(1569,563017030610559046),(1570,60480119250989),(1571,117110136520868),(1572,15089819494550180372486),(1573,119860593524760),(1574,423386197889835033),(1575,77380587633858430155210914),(1576,792726454291046533),(1577,563017029805056045),(1578,8560068465856640852101),(1579,8449626711987856973988),(1580,563000534513369133),(1581,391858251249369095),(1582,75264155684703895750516887),(1583,1044962120431952038),(1584,1157556511042060466),(1585,1130525566757953686),(1586,116010624778388),(1587,68726389776420),(1588,562996686692458516),(1589,8707908163813708038348),(1590,140754200338601),(1591,131398619373585),(1592,139104932970718),(1593,100617260703879),(1594,16039903336),(1595,16712007873),(1596,8389378133),(1597,1139548151658061841),(1598,68725315903508),(1599,9150575970139999191188),(1600,15906668685),(1601,292766964148117536),(1602,122601385386006),(1603,1153060609606721724),(1604,1153060609606721597),(1605,1130524467044843668),(1606,16980582632),(1607,6979706919),(1608,1040437629077045417),(1609,103914922221588),(1610,14905446628856175190060),(1611,66527232049220),(1612,382838957635182617),(1613,1022438075987951764),(1614,743140671451734041),(1615,30830043577577798159613956),(1616,262463237744553761983627837444),(1617,1747451633954234372),(1618,1071983720276615337),(1619,67102135280663800927486102),(1620,1648376844225658958),(1621,136904567357609),(1622,262470492037476332790507159556),(1623,139103053660184),(1624,57180443762756),(1625,1044931881915957381),(1626,549710667369995814319500083332),(1627,10884056434532395089986),(1628,8560329705974398263431),(1629,12953510051),(1630,14610298740171107565634),(1631,9224444015624163000482),(1632,824251651749404776),(1633,391847256133115929),(1634,7382827053),(1635,8412201745202163761237),(1636,70125593671962976278880422),(1637,1463728156904374316),(1638,1071984270166999175),(1639,382835107062530056),(1640,309517956961044677848063229998),(1641,1126036812013772990),(1642,75264155684703894810968198),(1643,57179302453255),(1644,57181517570116),(1645,8117436687224165285940),(1646,1182079702824601934320332160512943456423944196),(1647,423386197419933721),(1648,35735805788168),(1649,563007134938996821),(1650,423386199232012307),(1651,140754468790447),(1652,1139514621787897910),(1653,104465887043750),(1654,69518621680665624408899606),(1655,562985691710398512),(1656,1031448572636012581),(1657,35738289045529),(1658,118210252169382),(1659,1652879341253935148),(1660,126457663250599),(1661,90713736257586),(1662,2251609940426824538008949281472556),(1663,2150098843603716468584700197396484),(1664,454910297111961625),(1665,55531176370196),(1666,56631157776409),(1667,59380607754257),(1668,8389378139),(1669,563005484463300661),(1670,247715573369307155),(1671,68723436593188),(1672,454910295635566617),(1673,212945636025596127444004290564),(1674,57179772289032),(1675,468429893161033760),(1676,119988322814685248619708420),(1677,855786744276238478),(1678,2150158273491163044394182490865668),(1679,68726725271643),(1680,70126220951324678992216199),(1681,8449424029661579591814),(1682,15089828501747556081668),(1683,68726724976693),(1684,68723839320109),(1685,6752310066280509128768),(1686,13429788191944442880044),(1687,100617260753062),(1688,1010191112428418226174449696816),(1689,139103120662711),(1690,9335079444064575684662),(1691,12752183459),(1692,26297162090371741957390355),(1693,391858252256043027),(1694,8191165084833983938612),(1695,1499299),(1696,626467786025566774630070681732),(1697,16912310364),(1698,1992356458997481521156),(1699,68725181661204),(1700,981897982156111924),(1701,104465886920839),(1702,9445872513898868605090),(1703,9335079442970500661396),(1704,1135006067848544288),(1705,12282380454),(1706,9150611947251850453074),(1707,391858251249393671),(1708,8523427186985137373320),(1709,1139516819939541152),(1710,9150233647633809580097),(1711,97313759158351),(1712,1116971880478351369),(1713,139094060081216),(1714,7231862348606625349765),(1715,138554371514557),(1716,563009333223759925),(1717,136354408792184),(1718,9150233644884225228865),(1719,70126147164364328347664516),(1720,1139547610224754860),(1721,1153060609606770876),(1722,815247201408401556),(1723,56630687948822),(1724,1157562008867749952),(1725,468430992672481327),(1726,6715430076285440786486),(1727,1126021966526398639),(1728,50583374045252),(1729,619044981160992475680198746232),(1730,76170886956420412948971652),(1731,35735805804561),(1732,9150661547879103561848),(1733,815249950523097250),(1734,1121513969187029016),(1735,57179302469649),(1736,47830433693703),(1737,17614360195764928077432756408097587204),(1738,9224407986827613700246),(1739,990912325283381388),(1740,562985691240636436),(1741,108310284640316),(1742,9482747977199800098966),(1743,4612140928723359014937),(1744,9298194966416557006933),(1745,3910998008641286930471),(1746,262462633466178955450008305686),(1747,17614035672260416187960691620623622166),(1748,1040457419346706501),(1749,88255274473445787856699396),(1750,10884056437281778139202),(1751,140750441693279),(1752,3910998008641286946853),(1753,837766848812695697),(1754,126456722956352),(1755,2400521),(1756,140754468397151),(1757,391848905400328212),(1758,37480611406062145702838309),(1759,9445872513898734010530),(1760,626472921930870007737023635524),(1761,792713258540826760),(1762,140754468593854),(1763,824256599484965011),(1764,837764099563708551),(1765,1044961022798831685),(1766,70126220951326327857029282),(1767,8120885333),(1768,136354743648361),(1769,8560329705973257265287),(1770,71335183677961894706446504),(1771,131407076245681),(1772,1035953266741813348),(1773,136354877866089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722149,get4 s2722149 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722149 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x377661d82230a01 0xa5219ec33d1525 0x16544bb42958a6a 0x2a4e43d86d092ef) (w 0x29fa6efc62d1729 0x29fe2fc857b10f6 0xc126f0c4c91035 0x135424d85f719ce)) (q (w 0x214a6f1c5d50e16 0x1fa43a64de584f6 0x1d326f1c4211bc6 0x206c3a5858f052a) (w 0x1c2458184b10af6 0x93c5108305189e 0x378c25e8c7117c6 0x25da14ac70b0baa))) (q (q (w 0xe646a049779b8a 0x378e12c8b949a83 0xa5639e86170529 0x262a6f3c591138d) (w 0x1c746b58de98b1e 0x37ae2ea84b10972 0x1d4a67ec58719f9 0x13145ec4ded852a)) (q (w 0x1ea614287a897b3 0x2f5a04cc4d10131 0xdcc4574bd78a7e 0x22be2428bfe86e7) (w 0x35d25ffc2811a71 0x2c245894d39982e 0xce660b83389627 0x26f2668c55719a1)))) (q (q (q (w 0x156467e49bd86e2 0x23460e688d099fb 0xb8a5aac00516a9 0x16d46c142e38c32) (w 0xdbe1b78d309aeb 0x5920fcc2cb03f1 0xc5c42b4165801a 0x2f240048b4090af)) (q (w 0x17e42dd845909fa 0xab425b82a70b6a 0x1ce25e4c31701de 0x14d456747358e6a) (w 0x2b3e2148bfe8e73 0x22253dc18b14f5 0xd146ba4089831a 0x29fe1828a7e97ff))) (q (q (w 0x5921b7ca4906dd 0x151464641658316 0x35d6681874b1a63 0x1d2c3f484bd146d) (w 0x185c3a6870b1a06 0xa5614a84211aea 0x1bb26bac4050a49 0x80453f4d8392b6)) (q (w 0x17644e682129bdf 0x297a6f8ca7f0b62 0x3234636852f0f9e 0x10fa6f9cd030c2e) (w 0x37cc14a4da99b52 0x6060c08bde852b 0x36a26f9c5390dfd 0x16d41634da98842))))) (q (q (q (q (w 0x379c6f58df09beb 0x14bc39b853f0fa6 0x1f7c6b189751bb6 0x376a6f5c2951bda) (w 0x25d414e81a51b52 0x1f4c6b182790fbe 0x37b43b58d03052a 0x340e14a8deb0f02)) (q (w 0x1f7c29f836b0ea5 0x27f46534da98526 0x2440bc49fd90f6 0x21fc46588989bb7) (w 0x138c0db887f91ba 0x1f6c271887e9133 0x25d40db852f0a72 0x10dc6d487d30ea6))) (q (q (w 0xa546b18d030fbe 0x21fe67b858c852b 0x14e43e988990fb5 0x5da44cc52f0a7e) (w 0xc0c10749758266 0x210c11682ac841f 0x305e60b88ab0426 0x153a51bc617146d)) (q (w 0x83e1078c1719ce 0x1d3451b84bd1709 0x1c2c2e2820f0a8a 0x37b414a80cf0c2e) (w 0x13441a28d7e841f 0x83e1078752946f 0x138c2a2858f16b9 0x155c2ad8cc6970b)))) (q (q (q (w 0x14bc2a58a5f182f 0x19ba52fc20f191a 0x1c1267bc25f04b2 0x297c14a876b01b6) (w 0x83c10384371132 0x81e6e78a5f0fbe 0x1d92107c0f51849 0x15046ec42958a76)) (q (w 0x16e41458dcc9133 0x297e0ee887b057e 0x1bac6578de71be1 0x309661f8ca5081e) (w 0x32960fd82e71009 0xa72681c68f1929 0x6a438c4d6384fa 0x136217bc2f70542))) (q (q (w 0x6143a986171b72 0x376608586ca9b53 0x36a639f8da90dd9 0x37ae25684b31035) (w 0x37b6073842f10d5 0x2a0a6f8c3311b89 0x12f46994a83897a 0xbfe17f86d29bef)) (q (w 0x37e6385812b00da 0x18746fc818305fd 0x36a4385873f0e82 0x272e0c889ca85ff) (w 0x1bb26d4ca151045 0xe422d42ff85fe 0x37ee1cb894d1bf3 0x21a61b3826910d1)))))) (q (q (q (q (q (w 0x135a17fc2ff0ea5 0x1d7440c4db99b72 0x36e424d875d8baa 0x1cfc09280f51526) (w 0x37dc26c48198e16 0x12dc18888689b73 0x1d1c3a086d3065e 0x6140bf82070e16)) (q (w 0x33a44e048698306 0x21a43b787130dae 0x206640c81850306 0x21a610384b70e8d) (w 0x9642cd824306a9 0x2dac2b3862d0cda 0x29fc2fc802105ce 0x9dc2da829d0536))) (q (q (w 0x854100874f0e86 0x20ec3858a930632 0x3d407c88690e82 0x1cf409581250086) (w 0xbfe39f8db905fe 0x2064434c6190e81 0x84a17fc2ff030a 0x12cc625481983c2)) (q (w 0xbfc37649c1895a 0xd4c6f1835485ff 0x1e4076815a9527 0x378e049817a9b73) (w 0x37de2bc83910a09 0x1ef444ac5491129 0x83a6fec20708ba 0x2f2c3ca420f8b6a)))) (q (q (q (w 0x83e2fb820f11d2 0x7bc659822d0391 0x724113887a8393 0x68c27185f9057e) (w 0x367462e85b10b72 0x7260ee845d0a92 0x35ac30a89231b11 0x37dc5ff4cb38afe)) (q (w 0x2e5431681a90fa6 0x6946598213046e 0xa2c2fc829d0536 0x37d413b85b90b76) (w 0x1cdc3d587df058e 0x3e407e83430f2a 0xc925ffc1dd01ea 0x2ffc09241ff83fe))) (q (q (w 0x83c0e48795030a 0x72617f8dfd096e 0x9dc48c8939058d 0x1e540c2820f8536) (w 0x84a192c1dd11d2 0xafc1698939848e 0x317411285b90346 0x7742a48d9d03de)) (q (w 0x32ce48c82c297ff 0x1e540c281dd041d 0xa840d2832517fe 0xbfc22e81c905ca) (w 0x83e2a48c8c8393 0x72617f81c90ed6 0xbfc0e4820f0f01 0x1e403980a68393))))) (q (q (q (q (w 0x2ffe035898c864b 0x23a26c4c0ed02c9 0x2b4c0f64df78c3a 0x314424484570066) (w 0x30242dd828b1096 0xcbc50d82bf0216 0x117439b81dd10c2 0x212e1038df70f7a)) (q (w 0x7244258df70f01 0x217c26b41c985fe 0x2a8416184bd04ee 0x61409280f50baa) (w 0x212e103875f0f12 0xd5c09582551695 0x218607a8bca90bf 0x212c628c5d5190d))) (q (q (w 0x217a6fec1dd190f 0xb9415081a5030a 0x32ca6fec1dd1bfa 0x12cc3ae82130516) (w 0x339c26884c91a92 0x37f438781851542 0x32126fec1dd1096 0x21ec695861101ea)) (q (w 0x175413b84b70eba 0x1c5c64382e50536 0x7744258dfd0eb2 0x1f463e8885e9097) (w 0x247c1368c7b0db9 0x37340d289cd03e2 0x6842dc828b053a 0x17540ee82c304ee)))) (q (q (q (w 0x7c411387ee90bf 0xa2c14e8dcd034a 0x77413b81a10b72 0x32160ee82c30baa) (w 0x217c64282e50fa1 0x49409580f500c6 0x1f4610381dd030a 0x217e27181b91299)) (q (w 0x1b5462a8a7b0d95 0x37344e6888d18f6 0xb0c2dc828b051a 0x1f4438781851232) (w 0xbfc0e481dd0baa 0x14f412a884e8fa3 0x6944e68d3503e2 0x201c14e8dcd0c02))) (q (q (w 0xb0c13b85b90516 0x49409580f500c6 0x201e0ee85d50e2e 0x21d643a8b531909) (w 0x42c3588b531b11 0x12dc43a8b538222 0x1e2440381830db2 0x99c4ef4807840e)) (q (w 0x60c36c83050b22 0xb9414d82771966 0x1f443ac8717100e 0xbfc0ee81c91096) (w 0xdf41bc87448fa3 0xefc1c18cbc900f 0x3f4231806b0c4e 0x1364092812b01f2))))))) (q (q (q (q (q (q (w 0x1ee43da884b830a 0x2d042fc48758f32 0x12dc2298bc513bf 0x9dc2dd829b05ca) (w 0x77443085d50586 0x1d6c425876290c3 0x122443a88610ece 0x212e2df820708ba)) (q (w 0x212a17bcb9505ed 0x1f4429782ff0a8e 0xe24432484b8392 0x1a72430c1a91416) (w 0x119c3d2842717ae 0x4446c486b08f4b 0x60c03186d9106e 0x37b425b8125024e))) (q (q (w 0x277a432c2070f12 0xa6c5e2845305ca 0x175416182770b76 0x77425b886501ea) (w 0x12242a382070f12 0x11743e8884b0eb2 0x1f460e485bf05fe 0x69415082e512cd)) (q (w 0x18c4f4835d03da 0x30b4092812702fe 0x5fc6ad435d83ba 0xd1c1ae8a8309b2) (w 0x32ec50a82e286bb 0x1f4465d835c85c7 0x12cc415435d85fe 0x1f4619b8da914e2)))) (q (q (q (w 0x34941df83e10795 0x1ac24684630982 0x6142a188f109b2 0x494095877d0ee2) (w 0x7241ae876f030a 0x72438987d08393 0x726103835d0eea 0x119c24886490259)) (q (w 0xb941a78c1e86bb 0x2f4407686c88923 0xb0c15e84bd0222 0xa6c13b85ad1022) (w 0x5fc25b8ded0922 0xd0c2ea82070df2 0x192613d829a857b 0xf942fc885305ca))) (q (q (w 0x166412f82590ace 0x126c4c585850b3e 0x136c25e84c1097e 0x150c24482bd09b2) (w 0x16fc38086f508ba 0xaf637881dd0baa 0x114c5a085471849 0x12dc0c58db90fde)) (q (w 0x9dc2dd829b05ca 0x122463d86cd0586 0x1be40ee845d0a86 0x3d42ea85bf040e) (w 0x1bc417f86f3057a 0x1bc417181c90dde 0x1c1215ec2ff0392 0xbfc0e482bd041e))))) (q (q (q (q (w 0x74c3c887028393 0x8fc033821d0696 0x2bd409287730596 0x9e442682b3056a) (w 0x36ec3ac42bd81fe 0xaf60e48509057a 0x10a4567835d0cb5 0x1ac1658c9f03a6)) (q (w 0x2bd43b9823f00ce 0x1dc413c8cc3056a 0x1d7a17fc0ff055e 0x142410382ff1726) (w 0x1b2a15ec2bd0392 0xcdc6e2435d81ce 0x1f4607388e28e07 0x212e1768c830541))) (q (q (w 0x130433786c30a15 0x12442d084d904b2 0xbb417385430b32 0x142417285f90ace) (w 0x12dc38285d50e02 0x1dcc10386f90de6 0x142e15e86ef0392 0xcdc6d48dc51381)) (q (w 0x81c37c86eb0d87 0x11aa432c2bd0a16 0x21d608182b5009a 0x142e285861910c9) (w 0xa6a432c4b71b7d 0x175437782791912 0x72410386f90c2e 0x16620e4c2bd0a16)))) (q (q (q (w 0x641bb42bd8a86 0xe5c1c883dd002a 0x641bd84588a17 0xf7400a800f15ee) (w 0x238e0c2835287bb 0x34724e0c37f1935 0x277e1e383c50706 0x1aaa4f4c68b071d)) (q (w 0x5540ad8079025e 0x15246ce85c49507 0x2bde6b98c34959f 0x2f460948067193d) (w 0x307e2ea8ce710c9 0x32a2612c4350031 0x119c26d86bb0d9e 0x47409086250c62))) (q (q (w 0xdfc1e38cb10786 0x1224435845b083e 0x35c067845d0a86 0x2f4c1e1c4b701a2) (w 0x31560e48509185b 0xe4c0b48de907b9 0x116c60480370ac2 0x175462a83430582)) (q (w 0x1224435842d0b76 0x72425b80cf08ba 0x2441a2825282d3 0xb442c881d904ce) (w 0x1b943a98c558316 0x1e043ca80ff1b0e 0x14240b48c2d0e6e 0x7245c984b7019e)))))) (q (q (q (q (q (w 0x262c63786dc82d3 0x136424d84bd18aa 0xb8c3c4818511e2 0x1d1c2a185d50e42) (w 0x1e22171c0cf040e 0x4a425e818514e2 0x3fc10387a710ea 0xad418e823f193e)) (q (w 0x1dd407f82791986 0x5a43cc87bd05c6 0x34406b8509040e 0x134463841698392) (w 0x335438542e38b1e 0x307c009819f0346 0x5a430b845d185b 0xc143848af698df))) (q (q (w 0x17543908ce705c6 0x5a41038c6f0c2e 0xb8e2598d4882d3 0x31ec39e8c550da9) (w 0x12dc38785d50a86 0x33c3b58b930eb2 0x5a4103875f0392 0xb8e25682e295ef)) (q (w 0x2bdc30b870f183d 0x2bde10381690ebe 0xe6c01b80330151 0x320e213846698df) (w 0x1bd4310863901c1 0x321e2148ce4990b 0x119a168c18b05a1 0x32266428d450852)))) (q (q (q (w 0x1b3437684b718a9 0x1be4375854318f6 0x33c38285d5040e 0x1b0a0e4caf70392) (w 0x81c37c86eb0c32 0x1b0c0e486f28d87 0x185c60f41c995ee 0x81c37c81c90dd6)) (q (w 0x98436941c995ee 0x2bde04680a88d87 0xafa4ddc5671375 0x10b42de4c1f8b76) (w 0x32a6636873c98ab 0x32c62ea8345189d 0x114a659cd910e31 0x21846594cbb8b66))) (q (q (w 0x18b2430c2a1034e 0x19b406880d70f4e 0x4940948321063e 0x9e407f8cc3077a) (w 0x339613f8ca09967 0x32b2673c41f13e1 0x27c45558b77084e 0x26a418e8b56995b)) (q (w 0x347607f8a0d16af 0x1d325d0c41f1741 0x3fc0944d2b8a72 0x351625e846a9a6b) (w 0x34726b9c05902f5 0x378268ec0ff1a8a 0x161439c4d8989a2 0x367618887409b23))))) (q (q (q (q (w 0x89c26d817f14e9 0x208c1fa849b0b02 0x210e6ce87411086 0x13642ea84bd0c21) (w 0xb9453ac353063a 0xe945124dbf9086 0x6143764de18e9a 0x31444218dbf1bd3)) (q (w 0x2b2e18b8aca9087 0x37aa6dfcc871909 0x1d0427088231b8a 0x208e4218d9d0e16) (w 0x1c3a421c1e3057d 0x29d44114b099612 0x31444118de905ca 0x29d65e481c89047))) (q (q (w 0x3252411c8691045 0x21a61ab835304be 0x1cfc1e18d911315 0x1d0c2df8cb310c2) (w 0x238c11d85d50e9e 0xf0e376818506ae 0x218625b80ef1a9d 0x36521e1c3c30e79)) (q (w 0x1cfc6dc83431712 0x7241e18cb305ca 0x12f40c588610e7a 0x1b4c376818512b6) (w 0x12dc5b585d518f6 0x1d0c3a5874f1046 0x19ee33d84aa8787 0x31462c383ab1041)))) (q (q (q (w 0x208a659c42908d1 0x23944f64d4f9b06 0x4943a6807f019e 0x95423183a5014e) (w 0xf8403185a1077e 0x19ec0468d1507ca 0x37b42b088f10d42 0x31ec369818b0912)) (q (w 0x1d3c37685d5096e 0x11742f087430e16 0x208c1e185bf040e 0x353c25f84c1097a) (w 0x15860e589788787 0x150c4118de90785 0x1e961cf87a48787 0x1f1a411c9cd1b99))) (q (q (w 0xc7c3c941018202 0x1f1e40b82b50642 0xf141df8023071d 0x345c6d68bbc92f3) (w 0x253c26f8589078a 0x32f24e6c3a50e72 0xf844f6c9790d1a 0x32ca6a7c4db077e)) (q (w 0xe0c65e86270202 0xe943f283bf0712 0x37c02289849967 0x18942148d3a930b) (w 0xf14011806f0c6a 0x1bd41d287e5077e 0x34ee2d8852c8fcb 0x367634c8b9510d1)))))))) (q (q (q (q (q (q (q (w 0xefa68ec3a51a39 0xe9425b89f11742 0x2e4c379878f01fe 0x7242df845d0912) (w 0xf9433d4ba18526 0x3443184deb8b32 0x202c22d4dfd81ae 0x122407784b714ca)) (q (w 0x2e4c3ac880b8fde 0x16fc22e8ba11596 0x353a5d0c5d50786 0xe9415787711966) (w 0x1bfc38082071bff 0x380626c82930392 0xe944d485591bfd 0xc843d38c9f09b2))) (q (q (w 0x4a415a80d701a2 0x380407f8bcb1986 0x9e41578771040e 0x61c3f24dff9742) (w 0x7246ff81850dfe 0x202a6ffcba10526 0x3806377880b862e 0x17541e185bf08ba)) (q (w 0x7243d04e039bfe 0x37ac26d4e0588d2 0x10a44058e049bd7 0x4a43d3801f0c7a) (w 0x117470180ff1796 0x1dc41e185bf040e 0x37fc1578ba10baa 0x202c0c28e009017)))) (q (q (q (w 0x11742ea8ba11bfe 0x1bca405c3c30b7e 0x3a43644ba19726 0xe944e68d4e9bff) (w 0x16a422f8510939b 0x7244e686fe88bf 0x202c38086f5040e 0x301c6ff4d4f89b2)) (q (w 0xd0c6a787a90f62 0x202c37883c30bc2 0x28942488bfc8f53 0x12dc2ea83a50fd2) (w 0x1bbc0e486ff0f52 0x95419247b19742 0x42c08888310d92 0x262c6ca858504a2))) (q (q (w 0x1bfc25e85d50686 0x1b345e481c90f62 0x2e843d4817f030e 0xc9640583c30de2) (w 0x81c40589cd09b1 0x15642ad8ac28f53 0x175450347a98f52 0x1dc41ba83430a22)) (q (w 0x136425e87a906e2 0xdd66f2829a86e3 0x175430a85851bd5 0x1dec3eb87a30686) (w 0x12f426084bf06e2 0x81c2f081c909b2 0xd821b8cbc91016 0x9c43628a7b0ffe))))) (q (q (q (q (w 0x1b5c25b8db90fa2 0xf0c389876f19d2 0x60c0c2817f1016 0xc923d4c32506e2) (w 0x2d4c6ca47b19a0a 0x34cc1a184b70db2 0x202e25e817f0baa 0x1e3c371831109d1)) (q (w 0xf0c0e4880b0f62 0xdc40c1818502fe 0x150c5e487a9064a 0xfac1f384fe864b) (w 0x14dc37f43718832 0x13a621689228787 0x2bb23d4c0f10d91 0x9ec65247b180d6))) (q (q (w 0x1e963d2846a9017 0x3752512c1dd19d5 0x2d464245f18be2 0x2bb61c884589587) (w 0x1d4a27ec4fd0555 0x153c6464b53864a 0x161422f454f96a6 0x11ac25e8c7113e2)) (q (w 0x153e53a854e88bf 0x6a433282e70531 0xef40e98c9f0cb6 0x234c52782b30206) (w 0x103c2ca41d384f2 0x120c126852314eb 0x184430985b31bea 0x25b629f896c96a7)))) (q (q (q (w 0xda25d0c54314f9 0x24cc3c84bfd8c36 0x204c30d87e30f72 0x1c042a28b99191a) (w 0x329629f8a7c990b 0x1fd2642cc850f9e 0x2e5c3018c6108de 0x1f3c27189d71732)) (q (w 0x32143b38285194a 0x1f7a642c7c50efa 0x2e863eb8c851742 0x1df2642c46f1101) (w 0x27fa652c7c5022a 0x2ec45044ce981e2 0x27241624a098e62 0x22943c883310a76))) (q (q (w 0x15642ae85570fc6 0xc142fa49c98ab6 0x21ec1a086050af6 0x72c64282c50906) (w 0x14dc2888513073a 0x28243b389c90baa 0x18162ad85590e62 0x1df43a78cc11069)) (q (w 0x329430287cf0a66 0x18163e28ba10efa 0x144c1ce81cb16e5 0x156c2ac85370a22) (w 0x1f143be8605022a 0x22943f145139742 0x12145b38c230f22 0x1f3a302c55d0aae)))))) (q (q (q (q (q (w 0x1e4430d8c6d1206 0x272606d8933094a 0x1f8c646854b198d 0x1d3c2ad85571392) (w 0x1e42302c6050f72 0x1ee43f1893318ee 0x18142978813191a 0x1c2427c8a2e8c0b)) (q (w 0x171450189211606 0x1814595876689f3 0x1f143be85130fbe 0x22943c845138e02) (w 0x107c24146058ece 0x156c2ac8c289393 0x120c215848a8ab7 0x224421e4a038902))) (q (q (w 0x149402f81e49123 0x14d455d41e58a4e 0x277a517c3851413 0x1e2a5b9c3c5073e) (w 0xf125d0c789064a 0x344a587c129161e 0xa6c021806b04f2 0x16f25d8c1250256)) (q (w 0xb1a614c1a10346 0x81c3b04c8580be 0xc943a34c8d8ebe 0x330603686dc994b) (w 0x331e19282070d55 0x2062689c2070e91 0x2066271852d033e 0x1c82689cd130e8d)))) (q (q (q (w 0x102420c4d4f840e 0x13a26f2c6151bab 0x14e466c44e9895e 0xeee23a83ba99b3) (w 0x37ae2c783b10a49 0x37fe08b810f06ed 0x38062b885691009 0x380e094801f0249)) (q (w 0xeb60e783ad130d 0x2ab65dd8aad0cd1 0x17e2702c48d104d 0x36fc6444e078baa) (w 0x36fe24f83ca9913 0x4a402280470a29 0x2a9c1aa451f8a3e 0x9fc0228ca09c13))) (q (q (w 0xacc15b8e030252 0x11ea13fca511c12 0xdec23d4ca18b76 0x2b6c3554e0b86f2) (w 0x179a706c49b094a 0x1dd233ec5ed0cfa 0x1e2a707c777040e 0x384e5d08e11800e)) (q (w 0x385633786b90aed 0x274a70bc5450a05 0x89410988f705aa 0xcc4395836906ca) (w 0x17442e78cd093a7 0x386e67e85989c33 0x291e4d48a4708d5 0x121c3db8c150e8d))))) (q (q (q (q (w 0x19c61e4e1d88ba 0xe9429a84df078a 0x13641c18cbd0cba 0x1efc0c2856909de) (w 0x1ee43cc86171116 0x14d426f86f9055e 0x387c22e85c69c3f 0x30722e3c7b51c3a)) (q (w 0xcc4544c1d8a92 0x67c0d185289153 0x132c2628d489c3b 0x1d841928c8c9c3f) (w 0x388e10387249c43 0x1ca2712c53f1765 0x15243504e278a06 0x38ae2a586a09c53))) (q (q (w 0x30a24bbc61712ed 0x2d2c3854e2d8856 0x6742cf83c504aa 0x4c4c74b4b833e) (w 0x1a82717c1a3033e 0x15a44bc4e318a8e 0x38b62ea8e2c9c67 0x185430985d50c3d)) (q (w 0xb941778b089c6b 0x38e62a387289c6f 0x140242ec85d08b5 0x160a71dc1a3033a) (w 0x13b442e4e3d8722 0x15e4282485d86fe 0x17e42bc89709c7f 0x37432249718972)))) (q (q (q (w 0x295a322c27901aa 0x295e0bd8411082a 0x145a4f2c0d513c9 0x10f2720c1cf0752) (w 0x133452b4e43884a 0x120420883b894af 0x391e43686a29c8b 0xee2724c4bd08f5)) (q (w 0x6744d04e4b880a 0x273426149a18346 0x19ac35b86ad094a 0x151c363859507fa) (w 0x12342cc870b07ca 0x3400b88f109b2 0x1cc438d82090026 0x614273852f0b0a))) (q (q (w 0x38ac39b46ad8dd6 0x25dc5648b028d6f 0x8242cc85690e76 0x5c35186eb030a) (w 0x16044e6c013001a 0x152c2a48595079a 0x14bc38582090406 0x345c41345818b0a)) (q (w 0x139c2b389cc9593 0x142429f85990a7e 0x14044d08582939b 0x80c2a58c711c9b) (w 0x1bda727c1a3033a 0x38d237bc1a3033a 0x394618e84bd0b0a 0x394e398871b104d))))))) (q (q (q (q (q (q (w 0x16545a589491c71 0x1c8472983fd07fe 0x8242ea8e2d0c2a 0x61426c848d097a) (w 0x16641f2870b063a 0x1afc37588f10a86 0x4c00b800d198e 0x141418f877e9697)) (q (w 0x184c3948e3b0d5a 0x2d2c39d861f0ad2 0x97c12c856707ca 0xc74728859f0b32) (w 0x1cc438d81a3033a 0x61426c848d097a 0x150c1a386eb11e2 0x4c00b800d0f5a))) (q (q (w 0x1dfe54088528d5b 0x1c6c46c84a70bca 0x12340c283530e62 0x1bac679825904be) (w 0x49458a812a9503 0x24840678d7d162b 0x1a745ca870f0556 0x4c00681a10d32)) (q (w 0x1bac398871b033a 0x25243904b4b85ca 0xdfc37b8e2d0d46 0x100c1ff87690b32) (w 0x1bde009800d002e 0x2d2c2518e2d0d55 0x1cec66386bf0dee 0x123467982591502)))) (q (q (q (w 0x150c1a984d911e2 0x614009800d002e 0x38bc67646f78dd6 0x1b1420f858101fe) (w 0x185c6388aa11852 0x3400b845d0baa 0x2a0625e86eb0026 0x6742c089cd1c4d)) (q (w 0xf341cc85850346 0x185c6388e2d164e 0x1cdc54086bf097a 0x3400b86c70dee) (w 0x5c71443998026 0x30a22c0c013001a 0x38742ea882d08da 0x2a0435f83990b02))) (q (q (w 0x1cdc009800d002e 0x1bac0c284d90dee 0x6740d08c468733 0x1cec3f086ea88db) (w 0x11b438745818732 0x136c25286ab0b02 0xe6439d86eb030a 0xe660098017001a)) (q (w 0x6845ae8c6111e5 0x5c714842b0346 0x11b63968013001a 0x133c5f189410e75) (w 0x1bac0c2846d0e42 0x11b61cc86ad063a 0x1cb42368cd50d41 0x67c009800d002e))))) (q (q (q (q (w 0x11b61cc86ad0346 0x34dc06788090d89 0x68400b870f0552 0x1bac0ce8013001a) (w 0x2edc6bb8d9c8b03 0x1cc438d832101fe 0x1bac0c285811772 0xc7435689770e76)) (q (w 0x82423685090732 0x160469b86c48b03 0xc74009800d002e 0x4e422b45818732) (w 0x62c1cd80a902f2 0x1b4385801b1c9e 0x103c20883c500c6 0x11ec1e6839d1c96))) (q (q (w 0x121421584cf115e 0x14e437589330d56 0x160435f89770e76 0x1ab40098017001a) (w 0x11b42848399063a 0x393c723439b8412 0x5e43908251094a 0xaa40a2813b01de)) (q (w 0x6740d08e371612 0x142418e89770e76 0xe6c387820908da 0x1afc1cc86ad099e) (w 0x4c00b800d0b02 0x4c00b800d0d42 0xe665398504828b 0x1b121cdc39f08d5)))) (q (q (q (w 0x4c00680171a7e 0x160663a852c88db 0x1ab6398871b0f49 0x1cda37bc54f1a9d) (w 0x5c663854f19aa 0x68c0cf8013001a 0x2a1439d49cd88ba 0xe941c4872d139a)) (q (w 0x11ac35685a90d56 0x139c29f84670ff2 0x1ab6009800d002e 0x4c4d88b8511d9) (w 0x279c363419f833e 0x4c0068017033e 0x2736356872908ba 0x68c0ce82031c99))) (q (q (w 0x279c3968e310407 0x4c00b800d0bc2 0x1cea356c6ad0e52 0x27343d686ad198e) (w 0x1ab6009800d002e 0x1cdc6fb819f0ded 0x4c0068017198e 0x3fc375419f88ba)) (q (w 0xaca356c46d0d5a 0xf1c08f82b51b46 0x6b237bc21d0a86 0xac1c786910cae) (w 0x213410e86f707c2 0x139c0a287310ee6 0x2b12348c46d04f2 0x1bde067812113ee)))))) (q (q (q (q (q (w 0x1a4438783091675 0x136426a849b0dee 0x6740d086ab0d92 0x1ab435f81450e2e) (w 0x150c0098017001a 0x273654d873a8d23 0x13544fbc49b094a 0x1a460a287170d22)) (q (w 0x2a06332867304c5 0x51438b896d1399 0x1a4435184d50936 0x2736009800d002e) (w 0x2a6e1e2809d04c5 0x16842cc823d1501 0x1cea540c56905d6 0x21340d38a811c5a))) (q (q (w 0x2a3a540c7310ee6 0x1bdc540870f0612 0x1aac21586c90306 0x5fc26a849b139a) (w 0x150c34886a309b2 0x1afc23681450e2e 0x4c00b800d0d5a 0x273671582028d23)) (q (w 0x28b60a28a2d0e1d 0x4c00680171399 0x1874636870a939b 0x51438b89cd939a) (w 0x200a540c6910e6e 0x6342fd4aa185ca 0x1cec30e84d50936 0x1c840798aa112da)))) (q (q (q (w 0x1cdc23681450e2e 0x2a0435182930d22 0x28b4009800d002e 0x17ee2428b6681e7) (w 0x1cdc0a2871701e6 0x5c35686bf0d22 0x3ce3758013001a 0x19ac2e684a71209)) (q (w 0x163419b86bb0c2a 0x1c5c398871b1966 0x347c25e846d028a 0x8f407984030b0a) (w 0x15a429f85a10b32 0x1b433c82628d23 0x134c2538b0f0796 0x19e625e87310e36))) (q (q (w 0x24142d18573104d 0x1afc21586c90cf2 0x4c00680170d22 0x347c0a287310e36) (w 0x8f407984030aea 0x15a429f85a10b32 0x4c00680170d46 0x2cec38746798e76)) (q (w 0xb9425388531a4e 0x6740d085e90bce 0x209a0d0c7310e36 0x1a46398871b0ade) (w 0x1a442f48a890341 0x1734101852f01e6 0x3435f842b1852 0x1cec33c8013002e))))) (q (q (q (q (w 0x100c28583988343 0xe660d1819d07fa 0x47c5288ce50565 0x1b241e3806b00ce) (w 0x15c4546850506fe 0x347c26d85eb0ace 0x68c0ce81a1093e 0x17340a287310e36)) (q (w 0x30a42ed846d0732 0x5c00686bf0856 0x19e4101852f0026 0x7e20d0c0f30e76) (w 0xad415b82790502 0xf1c0358067023e 0x159c282837f0d92 0x127c68f84db0bd6))) (q (q (w 0x674009800d002e 0x30a42e6871b0346 0x8f42cc46ad8856 0x323c35686910b42) (w 0x11b40a283990342 0x80c297873b01e6 0x1afc2158c290bb6 0x19e40098017001a)) (q (w 0xe6628585048343 0x179c00d85670126 0x5fc269818302f6 0x674009800d002e) (w 0x2022348c4bd0346 0x176c34884db12fe 0xe62348cc290b9a 0x1cb42cc858f0ace)))) (q (q (q (w 0x10b430a89f10b0a 0x3fc34885b3083e 0x5c36484890232 0x68c0ce8013001a) (w 0x80c29784bd055e 0x3cc19b845d0cf2 0x6842df81450e2e 0x5c35b873b08da)) (q (w 0x19e41018013001a 0x1cdc19b89768343 0x38b43928325033e 0x51438b81a10412) (w 0x67c4b68720833f 0x1cec5308e228343 0x1a8c0a287170342 0x1c84009800d002e))) (q (q (w 0x27dc38b41a1833e 0x80e0cf8721028a 0x1c5c0798ab50e75 0x205c3654209828a) (w 0xe042b787fa8733 0x11b40038e5288db 0x26ec2cc46798a86 0x68c0ce84030ed2)) (q (w 0x1eb42a181a101e6 0x1a460098017001a 0x19e468f89bb14a9 0x5c3d682090d22) (w 0x68c0ce8013001a 0x6840cf872101e6 0x51438b89cd0406 0x127c58d40138342))))))))) (q (q (q (q (q (q (q (q (w 0x6a44d28a0a81e7 0x67e12c8cfe828b 0x312a0d0c4cf0905 0xf3c1ea83db030a) (w 0x122c72441a38026 0x17da101c5bf09b2 0x80c38e86170ea2 0x17540d1837b06f2)) (q (w 0xf6c1e783d5086e 0xd4c17286c90026 0x3d451842038346 0x2b14067812509b2) (w 0x4c1bd837906ee 0x19e60d182098ea2 0x80e10186ab0d92 0x136a348c61711e5))) (q (q (w 0xd4c17786cb1c1a 0x1acc00981a306ee 0x383447842038406 0x1ab600986c906ee) (w 0x26d42cd85370d8d 0x21a410a825f0442 0x114069862d0cda 0x380c5e581290396)) (q (w 0xdb434f837d056a 0x1aaa35bc01306f2 0xa1c2c286b70412 0x16f430a87ad04ee) (w 0x1ab435985d517c6 0x133c24180f50d92 0xde41be8321063e 0xc7400981a306f6)))) (q (q (q (w 0x15bc2f342038406 0x80c59586c48413 0x19e43f886aa8407 0x3d410186cb0346) (w 0x4c1bd83790342 0x152440341a18d92 0x80e254846c8347 0x11b606980d90c59)) (q (w 0x31b42a5861d114d 0x19e6048899a8953 0x14bc29e88a71599 0x12a625486a08d5b) (w 0x171429783110e45 0x684535861b070a 0x4c1e783db07aa 0x1adc4b686b28d6f))) (q (q (w 0x1adc2548acc8d6f 0xf540d08a6b06ee 0xdf400983cf07b6 0x68453585fb0d56) (w 0x4c1e783db07aa 0xdec1bb88ac8953 0x494067848b0026 0x120c07a847b0952)) (q (w 0x4c1bd8379099e 0x11ec21b848a8d6f 0x4c1bd8379099e 0x22435046bb8952) (w 0xf540d08a6b01de 0x4c35583cf07b6 0x22e467885ec8113 0x1c6e13c8c59151a))))) (q (q (q (q (w 0x1bdc4268db10ee5 0xad411f871b0936 0x2243658279102e 0x1b1435d86ab0d5a) (w 0x1adc53081150d66 0x29ac1bb869f06fa 0xf3c1ed83d50342 0x120c07a84a90f5a)) (q (w 0x4c1bd8379099e 0xf3c1ed83d51896 0x2a341cc40898026 0x173448289cf1c1a) (w 0xcdc08a86150d8a 0x16842c2823d0aea 0x3d41bb869f0b32 0x15a425487ad0a7a))) (q (q (w 0xde42418a610d66 0x68453584cf06f6 0x4c1e783db07aa 0xd92044c0890d46) (w 0xe6630983691426 0x2a72254c07f02a1 0x14f647a82f3034e 0x1a82356c49b15b1)) (q (w 0x14fc3638acd11ba 0xf541bb83db0a72 0x260235bc013079e 0x72c63086c904ee) (w 0x152429285c50d8a 0xde41be81a319aa 0xf540448ae306f6 0x1aee00983db079e)))) (q (q (q (w 0x1b2435886ad11e1 0x1aac1bd837718ee 0x1adc149869f06d6 0xf3c1ea808915c6) (w 0x32b237bc01307b6 0xe241c180ff075a 0x1a8c2b484df09de 0x1b1c1b686f70a96)) (q (w 0x22457186c90d76 0x1a7c1ed83cf07aa 0x1bde35980130d6e 0x2c9238dc54b114d) (w 0x279c2ea8617097a 0x1aec36380ff0dee 0xf540448ae30d92 0x1bde00983db079e))) (q (q (w 0x136c0c28aef14d5 0xdac35586c90d5a 0xdec35b82930d3e 0xf540448ae306ee) (w 0x1b1400983db079e 0x27ea1b5c6a10dee 0x260436442238446 0x1b145c688348d5b)) (q (w 0x312c07a86c701fe 0x2b8c35d86c713e2 0x1a8c1ed83d50112 0xddc1e785e10e36) (w 0x2c9235bc37d0026 0x1b1c2ea861717ba 0x224571836b0392 0x4c1ed83cf07aa)))))) (q (q (q (q (q (w 0x277a35bc6b70d66 0x130465e862700ce 0xe241c184270852 0x2ff235dc5a909de) (w 0x6c5358271066e 0x1bde0bf8183030a 0x15a429f86bb13cd 0x118623084d88d77)) (q (w 0x1a7c36486f70d76 0x1a8c0448ae306da 0x1adc359837d0e36 0xf6c1e783d506ee) (w 0x72c356436d8026 0x1b1c0d18cd50d8a 0x224571837d06da 0x4c1ed83cf07aa))) (q (q (w 0x279a0d1c6b70b5a 0x1b2425e86f708c2 0x1adc2ea8617164a 0xdac0d181c90d8e) (w 0xf3c1ea808915c6 0x68e350801307b6 0x18c05882710d41 0xcdc0bb80f5024e)) (q (w 0x244c25e8a6b0036 0x52c06784d511e2 0x115c24d8147027a 0xddc20c848908a6) (w 0x150c00386ab06f6 0xf3c1ea808915c6 0x68c3d6801307b6 0x7742a9401b8d92)))) (q (q (q (w 0x13520a5c52d0a4a 0x19f20d1c49f097e 0x1684554823d069e 0x11a21b5c5e30b32) (w 0x2b44095436d8b4a 0xa144ff43d58252 0x18cc21782e087b7 0x178e2ed8c548aa7)) (q (w 0x18ce2f385a5107d 0xa6414d80dd0359 0x189233ec2e704f6 0x330c31e469f81a2) (w 0x1ab61578771149e 0x1ade26f88451679 0x13ee5f284fb08ad 0x265414f46bb855a))) (q (q (w 0x2d546d68c86853f 0x1bde41c843a8d8f 0x37e2396c071110d 0x102c0534731807a) (w 0x1cde0c8840b8162 0x205a41cc4c108d5 0x34464f48459b4a 0x22b66bd8cd0910f)) (q (w 0x11fc249840d0a15 0x11ea206c42b1652 0x1202479c5250826 0x3324bbc40f0826) (w 0x4d621a81350b6a 0x3a4c0cdd3163d 0x265625a84af0e6e 0x269625a84af001d))))) (q (q (q (q (w 0x1b3a4ddc4b708b1 0xd5a4e6cc3d0cc6 0x4a210dc2210436 0x2b124efc06701f6) (w 0x323c64f49f78936 0x2f4062815093f7 0x284e0c28128818b 0x38a516c2791835)) (q (w 0x43d38af516aa 0x199431f865b1646 0xc8418f82b5192a 0x56a071c0ff0566) (w 0x385a16bc15305ae 0x131c2854a3189c6 0x2a2625784549503 0x115255ac3971ac9))) (q (q (w 0xa8256cc42f01d2 0x3522150c219042e 0x2bd6249840707d2 0x3fc66f89e108d5) (w 0x2c260d28bb493c3 0x28d24dbc9b70c1d 0x1d5a58dc76d0c2e 0x11ac07a80ff11b6)) (q (w 0x153c37781c90f42 0x371425e82e30eba 0x1db430b870f17c6 0x32c246dcb1b0ec2) (w 0x36446384b1f8e1e 0x1d9458f82e309a2 0x2c6c3b086170392 0x32a446d87630eda)))) (q (q (q (w 0x32a2171c76d0c2e 0x323246dc76d0c2e 0x2ade3b682e3156e 0x1d8c387853f1b81) (w 0x1db446d875f122e 0x3522171cab705c6 0x18c48048db8962 0x44c0868e0a956f)) (q (w 0x327c55f4b1b9652 0x140c1f888a8963f 0x2e9a454c1b90a02 0x63c1b44b27834a) (w 0x2cae4b6875e9653 0xd8a504c5691411 0x24221b1c60f1bae 0x1dac30d8909866e))) (q (q (w 0x23fc132873c967b 0x186c3878b3d1336 0x38642f54b3d8ed6 0xb944cd82370bda) (w 0x2d9e0998d489697 0x30423e84970b79 0x31c2de40c1817a 0x115422b8495081a)) (q (w 0x306271842b0182 0x112c28584c70269 0x30209ac42b089e 0x387c5f5440d8016) (w 0x1cf224ac3d10856 0xe5c22b80390aaa 0x1c3c20684950d96 0x151c39e440d8856))))))) (q (q (q (q (q (q (w 0x114c1fa84ff092b 0x10ac2068d490a16 0x1254479440d89c6 0x138c215840d0762) (w 0x12560658498881b 0xa3c1ef888f1a91 0x149c345892512f2 0x1ac03385850c42)) (q (w 0x10dc3ad83c5057a 0xe7405984e70a86 0x13fc2b385550366 0x10ac24183b1026a) (w 0x1b2c37784cf021a 0x138c2068cb910be 0xee209ac73d0a8e 0x120a15ecb591826))) (q (q (w 0x19c313440d822a 0x614377449780d6 0x227c30c85558eb2 0x126c26d840915ea) (w 0x5e2447c3e911b6 0x2c8a46dc3610cf2 0x249615a82b30cb6 0x2d2c19b833b1751)) (q (w 0x23c41fe84090eb2 0x1c3c3ad84190836 0x1db41f48af50936 0x1852447c6ef111e) (w 0x2340ba4af59632 0x27c012812a9633 0x10ac23d402580d2 0x23c43774069890a)))) (q (q (q (w 0xf5c03484ba813f 0x2d2e1f48419160e 0x1b2a5a7cab1169d 0x13846e24b59821a) (w 0xaec24144e18c32 0x127441342bb8b76 0xe044b24b8d89b2 0xf1c02383ae92cb)) (q (w 0x1cc5364bdd877e 0x138c2a38cb894db 0x3641b9843a97cb 0x2ff62a18b3c8877) (w 0x1043ad83d51669 0x23da1eac43700da 0x1ffc2048de504a6 0x29c1f6807f0832))) (q (q (w 0x120a609c191015e 0x1c4609805900aa 0x12f41ea86d504e2 0x1bbc387842b09b2) (w 0x2cf42df848b17fa 0x44c19b8a5c80ab 0x5fc0c186d5099e 0x11744a0882e87ab)) (q (w 0x243a417ca610eda 0xcdc417805500ae 0x11fa02bc3d50e7a 0x43c161482f876a) (w 0x3b41ae4bfd851a 0x66405e837886bb 0x20ba609c06917de 0x44c5ac4c1b8226))))) (q (q (q (q (w 0x231625788c496b3 0x365a614c1b1007d 0x8641aa4c3d895e 0x20360c1880c988f) (w 0x5ec0bb809316cd 0x5ac44780ac96cf 0x1fc186815102b6 0x2d9c19487ff1472)) (q (w 0x1c3c0bf81850eb2 0x32361c98ac498ab 0x2443658c290425 0x2c405383e7011a) (w 0x62c0a981311b66 0x30a605980810e1e 0x24a2654c08d0159 0x24a61348a391336))) (q (q (w 0x1b2c05380730e79 0x54c4cd812f0122 0x24a41ae870f02b6 0x1bbc0bf83d50e1e) (w 0x1e45ac8c54995b 0xd742678cad0102 0x60c36a86ef07aa 0xcdc4b44c558dde)) (q (w 0x209c1fe8d48995b 0x1d9c3ad84e909b2 0x32ce1cb8ac49963 0x32c662a845d1961) (w 0x16c02ac0550e79 0x120c02f8054998f 0x1562158beb198e 0x8f42ba84031549)))) (q (q (q (w 0xf142d0859900da 0x1d9c3ad856909b2 0x1d8c62a8543068e 0xee459e86ef026a) (w 0x1b5202fc3cd073a 0x18c39e863d1852 0x4940948e03101a 0x3d43ad875713be)) (q (w 0x17c241840d0dde 0x10dc658805506ba 0x2e4c3b68c550856 0x1db4253849f099e) (w 0x353202ac49b1726 0x100c33d405f8baa 0xb942fc85670b32 0x1d9c3ad831d11c6))) (q (q (w 0x12342ea83df0936 0x5da552c76d09b2 0x49407a818b0276 0x1da41bf8ac5019e) (w 0x16642b38e071c0a 0x1b5455286150b0a 0x1d9c3ad8c7b09b2 0x1d6424d843708ba)) (q (w 0x1542ea83df099e 0x1dac2a186ef0eda 0x1d64377818505c6 0x9446e14aa580aa) (w 0x16642b48763026a 0x184c2ee85851b66 0x1cf4031870f0c22 0x2c3c03686d50102)))))) (q (q (q (q (q (w 0x6142a1842b099e 0x2a9437780550eb2 0x179412c877e826b 0x238c1aa88d91a52) (w 0x127c26c8135063a 0x1d9c3ad861f030a 0x1d6455285e107be 0x1bbc02a876b0a86)) (q (w 0x2f146098afc826b 0x4d43bfc42b090a 0x4d6387849b099e 0x15a430f8c750c19) (w 0x44c6004aa58bc2 0x30a6267842b1803 0x1d8c55281650ed9 0x18f405980891966))) (q (q (w 0x10dc3ad80f5024a 0x1b54033806b00c6 0x10ac587873d00da 0x1543ac81850a86) (w 0x13a46a48c2906ba 0x133c3bf876b026a 0x596377870f0936 0x183433d85e10c3d)) (q (w 0x120c1ce840f1882 0x61426c848d02ca 0x10ac21b87670eb6 0x1543ac86ef0a86) (w 0x126c267877f0ed6 0x13a46a483fd0e1e 0x209c26c4165826a 0xff4253849f030a)))) (q (q (q (w 0x176c2ea8d490eda 0x11743b3875b02ca 0x4d437780550eb2 0x59624b869c826b) (w 0x1662552c4710c29 0x31d62b48c298a7e 0xafa34fc0d70d3d 0x24e2658c6150b6a)) (q (w 0x213249cc2d3044a 0x331e4c680d70042 0x62c51c83291a35 0xe4c03e83fa99a3) (w 0x1ebc192879880fb 0x335612782c687f7 0xa9a4e3c1e1138e 0x1fd266fc28505a6))) (q (q (w 0x3260618cdf0192 0xb7443780bd0fe9 0x138c06485bd05b2 0x3a446340c9850a) (w 0x6f428082310556 0xa1427181e10426 0x371a16ec0c9002e 0xaaa16ec2dd050a)) (q (w 0x337e0de85010462 0x337c109810b138d 0x138c00b80c905ba 0x231c4ff40c9850a) (w 0x231c66f42dd8382 0x271e14284e3037a 0xa1427181e31a41 0x339440386a099cb))))) (q (q (q (q (w 0xa1427182dd0192 0x25341bb42dd8026 0xde40e088078a06 0x138c293852503c6) (w 0x339616e8e2f0192 0x201e40381c10035 0x6f466f84490a05 0xb1c304887b0b7a)) (q (w 0x201c0f1852900ba 0x38bc064828509c6 0x201a16ecce505ba 0x201e00984e30192) (w 0x160a341c3b50d05 0xe5415585010606 0x138c1bb803b15a6 0xc0c69185028607))) (q (q (w 0x38740f089c70426 0x3241428529187e 0x138c16e8683100e 0x16f42f785828607) (w 0xe54155800f0862 0x7042818501118e 0x32414289c706f2 0xec42718683100e)) (q (w 0x2fd2064c2dd0606 0x324006819d1342 0x138c16e8683100e 0x32621888e0801b) (w 0x70400783951c7d 0x2265fe8088833b 0xa1427180c9033a 0xec41da800d0a3a)))) (q (q (q (w 0xc0e075803e85bb 0x17be006851d19d5 0x17bc009857d10f5 0x7041ca85048bdf) (w 0x147427185ef0112 0x1412044c3b5001a 0x27fc514803b1822 0x138c5fe89c30382)) (q (w 0x3428e8013050a 0x1d1a044c2dd0112 0x1d2216ec00d0a8e 0x15143a945ef800e) (w 0x151c29785ef0a8e 0x22616e8089001a 0xb1c02e810b06f1 0xa140e081bd10f6))) (q (q (w 0x14741428d2e85bb 0xde6009894b001a 0x147414282dd1675 0xde4044800d0026) (w 0x20640f08cd48113 0x22400982850426 0xa142a9895905bb 0x20621bcc4e301d2)) (q (w 0xbec4a3851d9402 0x4c142886f12b2 0x147410945538112 0xde2403c2d90bdf) (w 0x201c15343798216 0xa1427185bd12b2 0x17ba403c0890026 0x17be0448013050a)))))))) (q (q (q (q (q (q (w 0x210a40cc1bd18ad 0x21be009828510f6 0x238627183911032 0xdec0e083010555) (w 0xa1440385ef11c2 0xe4440c83790026 0x21bc1e7437b89c6 0xde4009837b01e2)) (q (w 0xdee27183911032 0xc9e19389471261 0x178e2c785e30029 0x78c296837b050a) (w 0xf6a1bdc08909c6 0xde41bd801b01e2 0x210c500832686f3 0x78c2968013050a))) (q (q (w 0xc9a1bdc08909c6 0xc9e00987f5140a 0xbec4a383070a39 0xc9c05e801b1452) (w 0x4c142855306f6 0xc4c16e42fb8112 0x187c30743018602 0x21ec2ee82c70a36)) (q (w 0x4c2a2828505ba 0x6f416ec2fb001a 0x45414283010556 0x151c29780070e92) (w 0x151c1bc8747001a 0x107c4b142fb801a 0x182440d85bd1032 0xb1c5ec82dd0b1e)))) (q (q (q (w 0x1d245c581e30a5a 0xa142718747000e 0x151c1bc80890a5e 0xb7617d80cf001a) (w 0x1d1c00381150e91 0x342a3852f05ba 0x3ac00d42dd86f2 0xb743a942fb81ca)) (q (w 0xb7600685470a8a 0xc0637c82070df5 0x342a381151a25 0x26e2183c2dd06f2) (w 0x2241bc8d130916 0xb7400685450a8e 0x14b430582c6864f 0x132c0ce801b03c6))) (q (q (w 0xde41838d130192 0xb7400685470112 0xc9e19384e3050a 0x344c193848b0901) (w 0x2241bc82dd060e 0x3600685450a8e 0x10ac241860b0589 0x78c29689b10912)) (q (w 0x1824163408989c6 0x44404442dd8b7a 0x30fc3a940898036 0x1d22183c1e31362) (w 0xb14440860b0906 0x14b4297800703c6 0x78c61f84e30a52 0x22418387470036))))) (q (q (q (q (w 0x22600d8c3f0222 0x20d2183c50b09fd 0x6c04481e300ba 0xc9e2a187528113) (w 0x1d7c3b580070ec1 0x1ef410387c886f3 0x16ec25a845286f7 0xc1c5fb8a3087b7)) (q (w 0x14762a284e30a16 0xfe61fc83f3170d 0xb7a2a9c385119d 0x3a43d442df8516) (w 0x16c42ee8dcc8bdf 0xa9c144801a8c13 0x1602305c2ad0382 0x16a426e8469073a))) (q (q (w 0x13435644f189e2 0x283440482b71c06 0x2c8c15a42b781fe 0x10945d745818566) (w 0x193c32a862108da 0x1102356c06700d6 0x2fa430a443b8876 0x27423d4c5cd0b46)) (q (w 0x4c40bc47f589ba 0x206630c8df0900f 0xeea42fc54710bd 0x3bc1ae43bb80ba) (w 0x21be21688c486bb 0x13e2462c54116c9 0x155c70a44f98c2e 0x23860768ab4919f)))) (q (q (q (w 0x174a479c3b111e5 0x62c4fe45d38026 0x251e2ea89709263 0x1bda41cc39f1071) (w 0x64449446f7870a 0x258e0688d629253 0x38224b8c18b1505 0x2a4455649a18642)) (q (w 0x165e2cb8e329373 0x19123d2cbfb0f49 0x14cc28f46458dea 0xdae53e836a8a3f) (w 0x270e38380db0ed9 0x35a45d28567179d 0x271e177837f0872 0x8ce0cb823305ad))) (q (q (w 0x21ea2abc5570c09 0x158429346058026 0x3c00d45618c26 0x27f6099812f13a3) (w 0x138c46e81b71add 0x173c24685ea93ff 0x4a407d8c0e940b 0x2af45e54a838256)) (q (w 0x2a0c03580671476 0x12940c2869d0796 0x3432548c4a3093a 0x1ac0338631181e) (w 0x8a401f4a839506 0xfa41f382d702b6 0x1e246e7878a955b 0xb3416582b2956b)))))) (q (q (q (q (q (w 0x266c03f81568597 0x302a166c3330ffe 0xc943db4abd81ce 0x233c2cc4b3b840e) (w 0x8261f0820896cb 0x6e41cb8c9b0a05 0x2f6618287ee979f 0xb2c110856f1515)) (q (w 0x5e2545c5eb0bce 0x17fc09781511272 0x2fa665287548bff 0x2fd611f82430a2d) (w 0x1b9a5fbc5b51075 0xc7c13f4bfb8306 0x12ea0fec1fd03f6 0x12ee0ab81750926))) (q (q (w 0x2bd2605cdcf0fcd 0x9d257ac5db0266 0xd9411289b713b2 0x184213ac33106d2) (w 0x36821b4c5db0992 0x1d5460585490a96 0x1f8c1fb85ca936f 0x1f521fbc7551816)) (q (w 0x14e429f87dd13ae 0x10dc22e848707ee 0x31b21fbc9b71816 0x2e022e5c347104a) (w 0x10c4c249b78686 0x120c2068980930b 0xcb24c0c431098e 0x110421e8423084a)))) (q (q (q (w 0x276625b8ada865b 0x2c262b48b090551 0xdca187c30f1739 0xe142208baf07ca) (w 0x2a965b68aa4973b 0x130425f8bb90795 0x28e40164b6d89b2 0x2d9c0498b59100e)) (q (w 0x1b5426783371a92 0x60c44784b5095e 0x1bbc387817f18aa 0x167a02ac05509b6) (w 0x1d7a438c4d510e2 0x33ca5b3c4a5026a 0x19bc5b64c0b84b2 0x302c0c288d91a52))) (q (q (w 0xb8c2df8b3d0eb2 0xaca605c7670eb6 0xe4c22d49839306 0x28065008b90981f) (w 0x136c2df8b3d0aa9 0x2d9e5b382e28aab 0x1c3442945558aaa 0xc8447884a70e1b)) (q (w 0x2edc6058c55863e 0x1d5c62bc0ff1072 0x614171875b0ece 0x1d842df8b3d0eb2) (w 0x31cc1ae4ca58aaa 0x126c229845b0b76 0x32ac48b875f11e2 0x1d641bf873d194a))))) (q (q (q (q (w 0x2772639c5bf167a 0x17243b187650a5e 0x31cc1718cab182a 0x61462a49dd8e7a) (w 0x27764ee86ee98ab 0x1d5c62ecc5d159d 0x1d6c3b38c5698e7 0x2cf43ac818505c6)) (q (w 0x31cc39e4c578b7e 0x31ce3b086ef18ae 0x30fa652c95b0eb1 0x23c2567cacf08ea) (w 0x1d643778c7316ce 0x2caa5b3c5bf167a 0x2cae4ee82e3090a 0x1d8462b89b70ead))) (q (q (w 0x16e4377873d1656 0x26de5b384e30ec6 0x24fe2df8b3d127d 0x2aac1ecc3d90c61) (w 0x16fc59e8759030a 0x1d6c3b384a70796 0x1ec4171893f093e 0x130426c493f8a6a)) (q (w 0x1d843d0893f1657 0x1bbc0c287630aaa 0x1d942df8b3d0eb2 0x2f3c365493f936e) (w 0x301c24d887306ba 0x1d6439e88f10a96 0xd0c3ab85bf167a 0x3154605435d8eae)))) (q (w 0x12fc260876706ba 0x2cf43ac818509b2 0x1bbc3ad82e30b7e 0x24fc4ee845d090e) (w 0xb8c2aa876085c7 0x165447b861485c7 0x6bb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(6,127008962437301),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,9798992004),(18,144128933112168453),(22,7674638256168252850309),(26,990895282853200005),(37,1153058958460182727),(42,968391030826500148),(43,549710364326767071230597431321),(47,1153060607727730850),(50,57179302404103),(52,1121518367436087494),(62,71334740884036637108084869),(65,6936754982421592703109),(68,8523427205677774422148),(76,113811198836890),(77,131401304367238),(79,98962221047860),(91,1139532215585603648),(95,32040223829836485148057604),(96,4685803661178187157829537433280644),(98,846764701010518156),(100,1139534965237276850),(101,100067639189659),(111,47834259185671),(113,17614339965356664462551217365867397145),(121,8389492827),(128,14647106643980540108804),(130,122609238278208),(154,968391029953372212),(162,3984965149811403816965),(165,74962182506742967994728631),(178,262470492037476332790977019913),(180,9335092931772841107481),(192,35735805788177),(201,81917307691044),(202,6308765713),(203,16913375373),(204,1121518367436087446),(205,5704802357),(206,76473007717344430653874309),(207,17613609744133712887069820607944384516),(208,968354193227153473),(209,8389353559),(213,1315079681447600132),(214,1315106069726666756),(223,8707908163811694452869),(225,810742502202318980),(226,136904701436071),(227,8412530547011919970436),(228,139103724535895),(232,32038674285319895036256262),(233,17614340000019892293845105676510470190),(242,71939646596776408078729384),(243,1035923583082487942),(244,1035927981732978822),(245,591805464999363113123472277638),(252,163427430323348531806663131140),(254,19949674366113580356673558),(255,3910993502292410744876),(257,8389304397),(259,16979255381),(260,68727664648261),(261,8781650081018635673734),(262,95669055668379),(263,139104932913321),(264,37480611406061045989883941),(265,102266259734690),(269,59927746158624),(273,1031448572636569773),(279,8117418667880270217364),(281,76171071383310059552637076),(296,16040902799),(299,292764215503224849),(301,980480550009685442547434135576),(302,292766964148076561),(313,864788446912512165),(314,9445602261083962474640),(319,2150098845719594947859730302967830),(321,68726724984891),(328,837769598330101906),(330,1035926878462746676),(335,4612100382582011887636),(336,29140346839060),(337,619042261483807790925434208406),(347,3210111805282712813593),(349,8191322751510859112615),(350,8486502193434690511054),(357,33539064520726),(358,66498041382293656504058001),(359,77380587633858429484122274),(360,9335043388883439091857),(363,623988277804270929959900577932),(366,72241656596151948914507926),(367,860288146155643045),(368,124258908332187),(369,16711581748),(378,68726725025851),(379,8194355953691415560143200380420102),(380,37480611392548597437677612),(381,12147925126),(382,140750441693329),(383,3763527634444456501268),(384,139102583947288),(385,7231938918596048126085),(386,139100905914530),(387,71335183677961896652873934),(391,1153060605781328045),(402,139102516093015),(403,16644374633),(406,3911124121526621863942),(410,9335178522163913654445),(412,100617461874836),(413,15973728443),(414,12819202210),(428,1076464776828543126),(430,69521425910055893107835042),(433,77380476863314298903445692),(436,17181663422),(437,37783470230424237134741537),(438,67625804152854),(439,15053011587991498956848),(440,1044961022799651022),(441,32039670540121858879045636),(442,17614096554156082120646062487361650708),(443,887298196832829572),(444,9150548947440507879476),(445,1139547059529613432),(446,124804368744580),(451,137455665397953),(453,1031427681043259561),(455,11953940565911115702276),(460,77380513720766502276448416),(461,51682885623830),(470,463918594066161671),(471,12027736550504854511622),(475,7600851279873414643848),(476,126457663250566),(477,126458401448087),(478,454899300049502253),(481,126451958226968),(485,15053020595190753755202),(487,923326993851793540),(489,4612100396326377136153),(490,64986884058220923478876185),(492,123615875086319827846053892),(493,972894631259308211),(494,68916889267328125742186644),(497,88859885128368867582066694),(507,138546787311701),(508,1121523316177870989),(509,558512880086581315),(517,7637744768020833730696),(518,999917328870719671),(525,1712272),(526,1026939476591943827),(538,1126021967399051411),(541,262471096758649569837196713990),(559,76473745037604994591277078),(560,47834326106135),(566,14942245541958624911366),(572,14966907031),(583,52232909922324),(584,76473782453511247064703009),(586,619037123143232545580291358899),(587,1787965337627672585),(592,68725584339004),(596,6936754982421592703121),(605,5111692168359031444849680096280716),(609,1576312102623821902),(624,1139536613699231906),(626,15436906723),(628,1794261),(629,3726688205987186515988),(632,571978472556324843927831347222),(633,1135007721545826428),(635,544992186539229222),(636,1139547607204798626),(637,8597155632980245651604),(638,71637304308265030409142420),(645,1031444175731146949),(649,7181353014),(654,41376907172466382389112919395623305348),(655,36573806527539157284364295),(656,990912327162527892),(670,68726255165485),(679,1139536064345866327),(681,486445941139406933),(683,864790092891242603),(685,66527634972742),(687,743162664973017148),(688,633897239760711477159113711638),(689,57180443181063),(690,2150170652891555898194182166396972),(697,563007134804754509),(698,563007134804353069),(699,13429788191944442740780),(704,10847144912743133528070),(705,138554371571884),(710,1648378493358686254),(714,131407076245678),(715,97927603565741934511702065),(737,1153058409308528856),(739,9187505485982911357012),(741,1121522214250029180),(745,1153043561941565590),(747,140754468692149),(753,72241841135666774467297415),(759,959366236432547864),(760,636377653311096785366848798888),(765,136903627808961),(767,67101913865685122807873676),(770,12819292332),(772,9261310487120881983650),(773,1031427680908771462),(784,1751936540138848260),(785,999903581619536019),(786,1769950938648330244),(787,1787965337157812228),(788,563009333223923732),(789,1751958533056086060),(790,1823994134176776196),(791,990909030104334357),(792,1842008532686258180),(793,563009333827960917),(795,3318025),(797,3252501),(798,25389877416323669033009156),(799,3318037),(800,3350805),(802,212951378718396210410770571270),(803,3318039),(804,32989308690452),(805,3350811),(808,3219749),(809,3252517),(811,3350821),(812,3186983),(814,3252519),(815,3285287),(817,3350823),(818,1769972931565568044),(819,14352044320389790793794),(820,1783483730447679532),(821,14499618272979467206722),(822,1819512527466643500),(823,1842030525603495980),(828,869298642804154511),(829,307041169708493863709275947074),(830,88255274563524378078126124),(831,110016824872914675193970732),(832,68174016315416),(833,8560329705974398378119),(836,125358017388679),(838,3252549),(839,3318085),(840,1139547610493411541),(842,3252551),(843,3318087),(844,14942340130748496445506),(845,3318109),(846,14610298737421724516418),(847,14499438108649850052614),(848,92368775725188),(849,1026900988382969956),(853,954843394345042004),(854,10810246937489835237385),(856,864771401797632064),(857,1134987379439861884),(858,3285357),(859,3837386693622905561120),(861,70427898945374173921714324),(863,963850593599782998),(864,65894058047291064350457910),(865,92368640942129),(866,819735405523927094),(867,32040297747433663330967571),(868,80273342496792),(869,810728206269186100),(871,15053034108739421585474),(872,1040435979809554582),(877,76171514145718916993065096),(884,68726255263761),(891,468429892758446116),(897,140754468593857),(900,139104932700348),(902,20771337592410081520240230993544724512),(904,106115489988768),(906,636377653938286083874718392489),(908,2150098844208105591415719610859524),(909,76171514145718918536790185),(910,1117012568181407864),(911,7181320242),(913,76473745415907913985859652),(915,563007134804648013),(917,1153048511153365167),(918,8560329678483520364679),(919,15053020596840490975298),(920,990910679572848773),(921,267427088857212585831322714178),(922,140754468642997),(923,7637821338010592051336),(924,60480052568151),(930,8560329705973257527465),(936,14831591449),(942,140754468700333),(948,57180980633668),(952,1491011),(953,32989040254996),(959,9187478468785342161058),(963,824256599887724694),(969,32040297616812779986280454),(973,68726456885296),(975,968379483134885942),(976,1035926876180766772),(978,3911164658871674519556),(979,391843405828792327),(980,8191210120283186585670),(982,1116972980930379896),(984,468429891281559557),(989,57178832896047),(995,2150187977402165231818591191613446),(1000,990909028627644563),(1004,119687567144360528807575596),(1008,562985691710398489),(1010,3837386685925652889616),(1012,56631157776466),(1013,56630687973455),(1014,9194766406),(1015,1139548160517644476),(1016,382835107532316694),(1017,12148121733),(1018,1071983716048068679),(1019,103366241099909),(1020,51682885672982),(1021,563009333223923780),(1022,68726255427620),(1023,106115691282594),(1024,382838957232504857),(1025,382838957366747161),(1026,247607957346947703477347958790),(1027,999903583431557262),(1028,391843406298685460),(1029,30225580753349873957486598),(1030,1677901841),(1031,67624126308374),(1032,51682885394454),(1033,136904768676053),(1034,1130524467246309524),(1035,34088551882774),(1036,139102114029751),(1037,119860593524904),(1038,846776246486589580),(1039,139104932954332),(1040,495453140528439366),(1041,626467786099367278216868077730),(1042,141303955292224),(1043,32040039506532928642973762),(1044,139104932823228),(1045,122609238196278),(1046,139104932921560),(1047,8523368657784918950023),(1048,66527836299312),(1049,141295566651456),(1050,12282282134),(1051,127005875314838),(1052,5839118358),(1053,12282380438),(1054,1049444274347475008),(1055,55531511914578),(1056,47834460618772),(1057,1040435979809603719),(1058,262462633392364956457894248470),(1059,59380607868999),(1060,25994340200031293565616132),(1061,292763115857379348),(1062,30240126828564),(1063,9335178504564948467744),(1064,118761685827734),(1065,262470492037476332793191841836),(1066,968374537145360519),(1067,16980025491),(1068,117110606307475),(1069,68727664713788),(1070,534854477731978009061391564837),(1071,1040457422299537541),(1072,1139536064345972896),(1073,35738154827801),(1074,9445872513898264248482),(1075,1153060609606779061),(1076,14905446628855973863456),(1077,1139529467276443796),(1078,68726255484988),(1079,137453853434069),(1080,1126004367427338288),(1081,14295687315),(1082,423386197420032007),(1083,626473226154834526316784681105),(1084,855784546259771542),(1085,105015642783906),(1086,118210453495986),(1087,33551602663459632861003820),(1088,116010759012502),(1089,9335052421375286984858),(1090,46733808001044),(1091,2068969203677620439441654931308548),(1092,6493974569610265034885),(1093,1157562007659642944),(1094,1026919679208005684),(1095,121510062096436),(1096,414377898989232148),(1097,6979690533),(1098,1121523315171295401),(1099,13540387581146570522690),(1100,126459139006569),(1101,13221298246),(1102,1126024165952250003),(1103,140754468847838),(1104,563007134804443172),(1105,1026920778719633462),(1106,563017030878896181),(1107,9298203974172413624516),(1108,9298203974172413337733),(1109,1139514621721690274),(1110,20771398474308770173379574746455687223),(1111,9187514498681872752846),(1112,8389378125),(1113,91812912316438),(1114,76170886956420413016080517),(1115,11990861078954968186946),(1116,32989040255012),(1117,1126024165750956215),(1118,100617461989524),(1119,549710061984640715829202239622),(1120,16980336855),(1121,990898033511268492),(1122,544991085953859592),(1123,8560320698774942154901),(1124,382835108740366361),(1125,9335097462319832735908),(1126,1017933926738911415),(1127,37480722248663321169739820),(1128,468430989786751023),(1129,34088551882790),(1130,57181383336006),(1131,1062977070778040389),(1132,562985691710447648),(1133,549703715124060718528118079633),(1134,1040457421158785193),(1135,137454926938144),(1136,8449568142649289932933),(1137,35738289143833),(1138,137454457438383),(1139,1026926273861558336),(1140,140754200354985),(1141,51683221053465),(1142,117661570228358),(1143,1026920778988101686),(1144,6174547993),(1145,70126220951342823417462991),(1146,68727664451629),(1147,138000387637410),(1148,562985691106377760),(1149,463922444504588313),(1150,68727664549933),(1151,140750441808034),(1152,83015275585544),(1153,55531511914516),(1154,68727664844892),(1155,4612068860133533720601),(1156,17181450428),(1157,563005484463202329),(1158,68726725189652),(1159,999905232900243598),(1160,414377898519330836),(1161,6174220305),(1162,122058341351574),(1163,1026919676791791668),(1164,83015275585556),(1165,1026920776303419446),(1166,57178698678317),(1167,1026937271394050132),(1168,103366375415972),(1169,14765744338),(1170,14462706751190205644806),(1171,125355600879725),(1172,8117436684477937098892),(1173,382836208453320729),(1174,414377899526103065),(1175,8412580039323250327572),(1176,8191178622027722571921),(1177,562996687028002841),(1178,105564391309337),(1179,58035080926042198874169369),(1180,105016045478050),(1181,76473745596095335159365794),(1182,92370050818182),(1184,8389304352),(1185,68725181521945),(1186,4612172464368527114300),(1187,1139523418284359828),(1188,6778691654),(1189,103915996954786),(1190,8560320698775009263749),(1191,56631627538470),(1192,68725651431484),(1193,68725181546556),(1194,126457663250575),(1195,4362584081),(1196,99517749108884),(1197,6308765721),(1198,1126004373065261234),(1199,92368640614409),(1200,9335097462319832473764),(1201,29139474259987),(1202,5704925261),(1203,869298094457880736),(1204,1126021965384876136),(1205,562997787881807897),(1206,8389435477),(1207,563001636172603417),(1208,66498742345049960996716628),(1209,869299194305052817),(1210,999919526551486614),(1211,1076479072627450006),(1212,11953958589106255134790),(1213,30240126844950),(1214,6174547985),(1215,972894631594008597),(1216,70126220951344472684806312),(1217,391851654649405462),(1218,47832446869511),(1219,391851654179504153),(1220,130300517253180),(1221,137454927200439),(1222,238708374114467845),(1223,8560329705974331129990),(1224,35738154639377),(1225,7674638263316085088398),(1226,547233879785268486219259510917),(1227,563000534983155732),(1228,1319004),(1229,106115557081250),(1230,6494042131851214160008),(1231,8560320698774472663204),(1232,292764215503224854),(1233,31435797966661147397955637),(1234,121510330744965),(1235,495453140528291910),(1236,4058752127208035762198),(1237,1153027619626958993),(1238,1153060604975915181),(1239,1044962122512515238),(1240,1121523316177813670),(1241,8117414164280642797713),(1242,69823804902881143901438114),(1244,14610384306913283522592),(1245,1139527817807560852),(1246,262474421489161483201370275844),(1247,468430992873758767),(1248,1022438075987558469),(1249,1135006070466060309),(1250,468430992404308006),(1251,574473393843658247406673633301),(1252,999917328065019987),(1253,9445602261084499361937),(1254,148380394030805228115620728096892842852358),(1255,68727664844860),(1256,981897982155833478),(1257,77379849678512244909162656),(1258,576949881743031782161245421718),(1259,136904701681880),(1260,1139528917520515253),(1261,5704884256),(1263,30238717452295),(1264,70126220951275744616964121),(1265,1040435979809603759),(1266,14647097636781151133702),(1267,56631157776406),(1268,14315123807345938309124),(1269,106115154460838),(1270,2150192939741899187634674007064642),(1271,105014636109975),(1272,56630687973398),(1273,1044962122310688903),(1274,124807187701924),(1275,968391031027564637),(1276,124806717800596),(1277,31435834743030412382093316),(1278,113263389139078),(1279,70126220964851420994281604),(1280,8818579599613347905704),(1281,1117014767808594070),(1282,68725852823612),(1283,137453853196399),(1284,68726389776452),(1285,454892702778163205),(1286,391851654649405465),(1287,6494006103054195196039),(1288,56630687997974),(1289,35735805804552),(1290,1139537712271302818),(1291,1153039715060170912),(1292,68726255444053),(1293,106115154362518),(1294,1153043558652370966),(1295,1130533264211607716),(1296,1153043562075881634),(1297,1135032458745126981),(1298,1040435979809628329),(1299,465520164715451854924640624661),(1300,103366241173637),(1301,4612172464368527310884),(1302,562985691240636452),(1303,59380540940373),(1304,1121523316177797284),(1305,382843355748802580),(1306,140754200223957),(1307,16778911919),(1308,869296994543485073),(1309,14647012062339038109700),(1310,9334975842585475760268),(1311,7822234720708013883476),(1312,60480119677005),(1313,99517480665250),(1314,423386199433338905),(1315,77380476295804113891409942),(1316,7181500464),(1317,14429888659),(1318,25994340335139282386731012),(1319,47832917008403),(1320,34088551653395),(1321,118210453495989),(1322,6107603012),(1323,968387732090126486),(1324,1117015317564457080),(1325,8191327264456335212694),(1326,8191210140627239051399),(1327,8560329682332012585122),(1328,16980304065),(1329,10805051408),(1330,1139529467276443829),(1331,47833453633555),(1332,8117540287063797440645),(1333,981897982156210240),(1334,7674638261117061832837),(1335,999917878962176023),(1336,139103120662718),(1337,15905701992),(1338,131407076188334),(1339,8191322747111268819079),(1340,6494033124651959435400),(1341,95119098388615),(1342,876648),(1343,76473782494107423305220258),(1344,8449613206687674122437),(1345,15089819494550314680345),(1346,563007134804754500),(1347,37782916774043436552929324),(1348,986407079945846932),(1349,170161456337568177856763592359962047053846),(1350,3910998008641286946860),(1351,68916889244808477129744544),(1352,262471398990104467996731170841),(1353,14905446628856108064800),(1354,68725651243067),(1355,137454927200449),(1356,1117010915222388856),(1357,752698978539653615133821075489),(1358,67623992074276),(1359,140750441906352),(1360,851227062508625945),(1361,1139542110049312935),(1362,75565870581225647408218279),(1363,30239858483222),(1364,68725651152941),(1365,56630687506451),(1366,41874921398445464383484466132451131525),(1367,4612172464368527310916),(1368,468430992672219143),(1369,468430992672809039),(1370,963886881375723584),(1371,83022322073625),(1372,140754468659383),(1373,486445941273698372),(1374,120960776315027),(1375,33539064520742),(1376,3837377684776262672452),(1377,3099161103420054618116),(1378,990910129817288852),(1379,103908211408928),(1380,17614380564842425213213653262764884000),(1381,139100905013300),(1382,1026940575633997924),(1383,75264155698216346047668393),(1384,25389988159855548839403526),(1385,108312969494662),(1386,9298285049410798223550),(1387,76170185763930494244798588),(1388,990910679572979859),(1389,990910129817288885),(1390,999917878962077719),(1391,130856783429755),(1392,58830852235332),(1393,981902380337037398),(1394,999917329072046230),(1395,35737819275296),(1396,1139547059999326328),(1397,9335115471767049961634),(1398,8449599694789079048340),(1399,117110941868213),(1400,999917878961684551),(1401,8412688192243149996164),(1402,1035949974784295072),(1403,7674566190327542120583),(1404,68916815471344631917691028),(1405,9445804950009457393862),(1406,1121517267924459668),(1407,1004420928095387712),(1408,14429905074),(1409,139104932954300),(1410,139103389237426),(1411,14027423943),(1412,6678523076788779540581),(1413,138000857333908),(1414,999917328870326343),(1415,67103316034376712803524616),(1416,1135007167897313334),(1417,846776247426293908),(1418,14647012062339507888148),(1419,106115020128404),(1420,8191075029339883053191),(1421,8523395679932774629508),(1422,54432000286740),(1423,2068969206095951766085968437755908),(1424,1826848),(1425,1324114369768120326),(1426,1153058958997176526),(1427,743151119899574357),(1428,1153027620231053457),(1429,5839118368),(1430,8117490733720645304465),(1431,309517049860865112452306141250),(1432,959366238379032738),(1433,6493974569610130817159),(1434,57179168251921),(1435,57179906801696),(1436,57180980633648),(1437,1139537157682937943),(1439,137454927143102),(1440,130307430326404),(1441,852035),(1442,468430992874135631),(1443,468430992672677920),(1444,57181517504580),(1445,9298280531517452771537),(1446,463906499438460975),(1447,3837386691972967055367),(1448,144296838723706290810476723457673614475268),(1449,9445732883066818846870),(1450,1324114371378864147),(1451,633892399334489998594207637526),(1452,968372886065676340),(1453,88255422209552704338296836),(1454,1121527164670107874),(1455,131407076188294),(1456,6308438033),(1457,126455112196167),(1458,307042379040186879556945559596),(1460,563005484933062709),(1461,125355600846953),(1462,15053106172380370714656),(1463,88255274563518880117104644),(1464,7010550965915685666961),(1465,2150192940043946175087694707752964),(1466,1826908),(1467,6913015887),(1468,7305658333200229924999),(1469,126455112474729),(1470,9335178527112722612397),(1471,990912328840544404),(1472,1040435979809603753),(1473,1062977070912282788),(1474,136904701681871),(1475,1121526065091354820),(1476,100616589467780),(1477,99517077823622),(1478,262471399027029487939349921824),(1479,959366237707739270),(1480,8486358058452854882472),(1481,16980287681),(1482,14905446628856040955950),(1483,136905171460325),(1484,140754200355045),(1485,2150168177918503742550628370685956),(1486,269902968825057839341090422788),(1487,10810269458237556883522),(1488,9335016377178527531072),(1489,140752388104354),(1490,563000534983155748),(1491,468429893161099300),(1492,7121298999747663904913),(1493,1126036810940031166),(1494,1035925232349929606),(1495,55531042127892),(1496,25994340362177373765050388),(1497,60480119382033),(1498,59380540940324),(1499,68725584355360),(1500,8389238816),(1501,563000535318634528),(1502,1324087980348203017),(1503,1765446242529656878),(1504,8117540287059636060230),(1505,1126026915805282482),(1506,990910679573217413),(1507,1810464),(1508,16980287669),(1509,35735805804564),(1510,8117526774614507036806),(1512,2068969201561741969173824617463812),(1513,991299),(1514,8560320691076750287017),(1515,6778675277),(1516,9335178530960543432866),(1517,1121515609998917656),(1518,12027745566500739203140),(1519,17593863929873),(1520,47832447107091),(1521,139104932839614),(1522,1040457422433755271),(1523,562985691710398496),(1524,756672915240050772),(1525,999917878962176135),(1526,999917878962151559),(1527,1121518367436087431),(1528,8560329705973257412743),(1529,1040453574143393927),(1530,468430990793498671),(1531,16845824150),(1532,1130540411641463015),(1533,1134986279256334361),(1534,118209782268051),(1535,29139205824517),(1536,999917328870793351),(1537,8191286718314249896071),(1538,1130525566757953671),(1540,1116993323036344440),(1542,58035376132518366397120576),(1543,8117540287063461625989),(1544,138554371571901),(1545,75263823593770421912248452),(1546,136904701575337),(1547,125351507066965),(1548,120411020517526),(1549,1040450275608510599),(1550,9187518980837935972488),(1551,116011228913830),(1552,35738154827793),(1553,16980582616),(1554,9224371956932157210771),(1555,140754468454511),(1556,7382859877),(1557,1031424932129874068),(1558,9445872513349716721877),(1559,70126147164367078200475797),(1560,3210116310531607797785),(1561,423386197419933718),(1562,981901280825409620),(1563,1121523315976298665),(1564,1918569481602930360324),(1565,71335183677961894102401192),(1566,986405427121127564),(1567,1040457421293019305),(1568,57180846399558),(1569,563017030610559046),(1570,60480119250989),(1571,292768064733552672),(1572,15089819494550180372486),(1573,119860593524760),(1574,423386197889835033),(1575,77380587633858430155210914),(1576,468430992874070095),(1577,563017029805056045),(1580,563000534513369133),(1581,391858251249369095),(1582,9187519004480456024233),(1583,1044962120431952038),(1584,1157556511042060466),(1585,1130525566757953686),(1586,116010624778388),(1587,68726389776420),(1588,562996686692458516),(1589,8707908163813708038348),(1590,140754200338601),(1591,68916446482411162749247630),(1592,139104932970718),(1594,8389509221),(1595,16712007873),(1596,8389378133),(1597,1139548151658061841),(1598,68725315903508),(1599,9150575970139999191188),(1600,15906668685),(1601,51683154124822),(1602,7342659925882862485639),(1603,51682885427219),(1604,28412966872728175315566596),(1605,1130524467044843668),(1606,8117535783463834255493),(1607,6979706919),(1608,1040437629077045417),(1609,103914922221588),(1610,14905446628856175190060),(1611,66527232049220),(1612,382838957635182617),(1613,1022438075987951764),(1614,743140671451734041),(1615,30830043577577798159613956),(1616,999917878962077875),(1617,1747451633954234372),(1618,864790090810294297),(1619,67102135280663800927486102),(1620,7674638256168252833927),(1621,136904567357609),(1622,1126021965586202728),(1623,139103053660184),(1624,1071978769857044646),(1625,8449599695888791535749),(1626,549710667369995814319500083332),(1627,10884056434532395089986),(1628,8560329705974398263431),(1629,1130524467246309572),(1630,14610298740171107565634),(1631,9224444015624163000482),(1632,954842291477094409),(1633,391847256133115929),(1634,7382827053),(1635,247727118711201797),(1636,70125593671962976278880422),(1637,1463728156904374316),(1638,1071984270166999175),(1639,382835107062530056),(1640,7121240438656440869006),(1641,1126036812013772990),(1643,57179302453255),(1644,6912925764),(1645,8117436687224165285940),(1646,1182079702824601934320332160512943456423944196),(1648,35735805788168),(1649,563007134938996821),(1651,116005389656086),(1652,1031441424804364421),(1655,562985691710398512),(1657,35738289045529),(1658,118210252169382),(1659,1842030526073356337),(1660,126457663250599),(1661,90713736257586),(1662,33551491928950896100589612),(1664,454910297111961625),(1665,11990861065210066034732),(1666,56631157776409),(1667,59380607754257),(1668,8389378139),(1669,563005484463300661),(1671,68723436593188),(1672,454910295635566617),(1673,139102583947432),(1674,57179772289032),(1675,468429893161033760),(1676,119988322814685248619708420),(1678,9445201396731224711193),(1682,15089828501747556081668),(1683,68726724976693),(1685,15436415081),(1686,13429788191944442880044),(1688,139104932913381),(1689,139103120662711),(1690,391843406298685448),(1691,12752183459),(1692,99517480640660),(1693,1130534363857469606),(1694,8191165084833983938612),(1696,5132024103121443089840328007811204),(1697,16912310364),(1698,122601385541654),(1699,68725181661204),(1701,104465886920839),(1704,1135006067848544288),(1705,12282380454),(1706,9150611947251850453074),(1707,391858251249393671),(1708,8523427186985137373320),(1709,1139516819939541152),(1710,9150233647633809580097),(1711,97313759158351),(1712,1116971880478351369),(1715,138554371514557),(1716,563009333223759925),(1717,136354408792184),(1718,9150233644884225228865),(1720,1139547610224754860),(1721,8191250689517230932103),(1722,8781695141208057848015),(1723,56630687948822),(1724,1157562008867749952),(1726,6715430076285440786486),(1727,1126021966526398639),(1728,50583374045252),(1729,11275059265),(1730,76170886956420412948971652),(1731,35735805804561),(1732,14966948008),(1733,815249950523097250),(1734,1121513969187029016),(1735,57179302469649),(1737,17614360195764928077432756408097587204),(1738,9224407986827613700246),(1740,562985691240636436),(1741,108310284640316),(1742,17614096554156082120668581585479909408),(1743,4612140928723359014937),(1745,3910998008641286930471),(1747,17614035672260416187960691620623622166),(1748,1139537714083274914),(1749,88255274473445787856699396),(1751,140750441693279),(1754,126456722956352),(1755,2400521),(1756,8117526762517664243845),(1757,391848905400328212),(1758,37480611406062145702838309),(1759,123315045764143296235012162),(1762,140754468593854),(1764,837764099563708551),(1765,1044961022798831685),(1766,70126220951326327857029282),(1767,8120885333),(1768,136354743648361),(1770,16040730828),(1772,6752319061932744146996),(1773,8191210148874247422097),(1774,71335183677961894102442152),(1775,2150098845719558045365482201071620),(1776,569518916850423392566713761879),(1777,8191286718314249896081),(1779,1044962122512392367),(1780,11274821665),(1781,1044962122311327951),(1782,139102718173331),(1783,76473782494107423305212066),(1785,15435898904),(1786,1130507972356915350),(1789,70126147164368727669645445),(1790,15089733919008555704326),(1791,7932987261437885997188),(1792,309517955485170030217508569094),(1793,17593863946245),(1794,32040039520043727525085250),(1795,139104060407996),(1799,1139528367697477686),(1800,7896071221203576725568),(1801,9335016377178527694912),(1804,4612240021110173220910),(1805,267426484357386764673255686188),(1808,1139528365549494324),(1810,60479918055441),(1818,1117023564371329214),(1822,9298226492169678004396),(1824,495453140528062471),(1825,50583239294995),(1826,69521425955105631666036870),(1829,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722149 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fa2aac0cf05a1 0x9b411380750066 0x297c0d981ef1ab2 0x77461f854700ba) (w 0x9ac6c3875880eb 0x116424d8912837f 0x22341e389170ebe 0x20dc03a82e30ed6)) (q (w 0x1d6464885bb0e1e 0xbc37786d51b0e 0x3d403180730066 0x6fc3774917906e) (w 0x7740f6826d0daa 0x37620dfc83701ea 0x20dc0df804f122e 0x13c42b4876c837f))) (q (q (w 0xb8c3b587611c42 0x2ff408b81a089e3 0x13c248bc0f509e2 0x324414686cb022e) (w 0x6940d889170eb2 0x1d8c07a81dd037e 0x1c3c41b8075111a 0x185203ac2e30ed6)) (q (w 0x84c4da859108f2 0x2e042da85b90516 0x774387807510f6 0x37d430a4075906e) (w 0x84c47b88ba837f 0x20de2be830689e3 0x148e24185230c29 0x24c203ac0750e79)))) (q (q (q (w 0x252436a87631bde 0x12042d9839d18f6 0x136424d84bd08fa 0x1c3c0c288f10916) (w 0xa541bc81150dde 0xb8c21b876b00ea 0x187c5a9488d8eda 0x22ee08a8343099e)) (q (w 0xa541bc888d0bc2 0xb8c3b58075086e 0x4d44784295868e 0x1bbc14a875f0ec2) (w 0xf1424b8cbc86f3 0x1db4446c8f1094e 0xde419283a51556 0x1bbc0c2853b09b2))) (q (q (w 0xb8c3b5875b0ece 0xa543af80750eca 0x8e411e8516852b 0xde65fa83550473) (w 0x14542c281cb037d 0x72c50d41bf8a22 0x16d4552451181ea 0xa540c687588a2f)) (q (w 0x1d7c2528d3c922f 0xa543ac82af00aa 0x253c1208bbc927f 0x197434689790e72) (w 0x1d6c3b38cbd078a 0x1e846208007055e 0x1dac03a87650a76 0x1ce63b084d905c6))))) (q (q (q (q (w 0x136c39c8b21127d 0x122c02b8e448e73 0x1d4171817b0dde 0xa543ac8055065e) (w 0x245c5ba8057822a 0x241410489ec927f 0x135425e83bf0f52 0x388400387a10eda)) (q (w 0x1d6c3b3893f0ec2 0x14ec14a8759065e 0x1d43b282e30ed6 0x2714288846a927f) (w 0x14ec14a87590f42 0x1d43b282e30ed6 0x1d639c893f09a6 0x1d43b084cf00ad))) (q (q (w 0x223c4944057922e 0x1d638780a70152 0xe6a054c3210c55 0x1d5c26086ef01fe) (w 0x98c2cf429580ae 0x6140c1832303f6 0x2c8c70185370a1e 0x19c433086870c62)) (q (w 0x22c433386990796 0x119c11f804d084e 0x30cc6268c8708d6 0x3fc14a875b0ece) (w 0x1db402b87570dde 0xb8c3b5845d1c42 0x166470c85ae83f7 0x14dc287850d047e)))) (q (q (q (w 0x2d545f0828114ce 0x19844c2863d0852 0xadc09481251c06 0x129425384d30d32) (w 0x3fc14a875b0ece 0x1db402b87570dde 0xb8c3b5845d1c42 0x1602213c1fb097e)) (q (w 0x1a141b5865f0a6e 0x8fc70c83230bda 0x17444078c5b056a 0x61454585a70b4a) (w 0xa543ad876709b6 0x15c3ab86ef01fe 0x1dac22e8e210eda 0x109c0fd84bf05c6))) (q (q (w 0x10a44f886c683f7 0x1b2a14ac1010c62 0x31e43b643238c46 0x7ec5308760884f) (w 0xc8e5ac83228a1b 0x1543af850d084d 0x1bbc65281fb0ec2 0x1d8409a809e884f)) (q (w 0x27e3af875903f6 0x1d6404f89430ddd 0xe1412f867e826b 0x2a443b48b390806) (w 0x276c35c854309b6 0x61404f81351506 0x1d5c3ad87670eb2 0xb8c3b586ef084e)))))) (q (q (q (q (q (w 0x14346a8405780ae 0x1d8402b80550ebe 0x150c1b5409f83f6 0x1db425285e70bda) (w 0x1d8402a875f0a1a 0xb8c3b5805703f6 0xc8c3b04135813e 0xb8e21384bd03f6)) (q (w 0x266c11a820d02ad 0x1e444780750122 0xb8c03981b914da 0x4d42b385690ec6) (w 0x27c0bf83d5066e 0x1c3c48986d504e2 0x1db425286ef0e7a 0x1d8402a875f0a1a))) (q (q (w 0x272202ac05703f6 0x15e4a48baf073a 0x10fa03ac2810b01 0x10444aa409f86e6) (w 0x5440988ba8826b 0x8362a087c083f7 0x2b5a171c30b00a9 0x30bc156430b81d2)) (q (w 0x373c3da432393ea 0xc843ec436b864a 0x194c31f80e1149e 0xf5601381ad0caa) (w 0x2672213c8751911 0x2b32286c99b1252 0xb54066451189a2 0x2b3410986a3085a)))) (q (q (q (w 0x5cc0498091011a 0xb6410940cd8e52 0x5bc0488acd10de 0x20403f87290126) (w 0xb66274851082df 0x3340b785af82f2 0x62c03f80790292 0x2b32066c081027e)) (q (w 0x3320a4c4cd098e 0x33603f8729067a 0x2b32051c0a3082d 0x26625781410132) (w 0x164c12980a5082d 0x59c02dc05d00b6 0x2643e886a3002a 0x1e4066818b0122))) (q (q (w 0x28a052c1330102 0x101405740a380a6 0x93c12380a300c2 0x54052817b0496) (w 0x1f440aa86a30266 0x1e4040818b0132 0x1482030c091019a 0xb640304099895e)) (q (w 0x13440bc40618102 0x84c09880a3867a 0x24c03f872900c2 0x62c0668099159a) (w 0x9c43a540618102 0x2040c585ae8133 0x39c351808d0272 0x1ca419e807900c2))))) (q (q (q (q (w 0x284668406180fe 0x4fc5b8899a814b 0x2941b080cd8316 0x12f40c587f901ea) (w 0x1ed403f872910f6 0x2040a487c100c2 0x5243e08a450ef2 0x1843da84bd0102)) (q (w 0x4e44b7878c8273 0x1f0410387d5097a 0x1843da80810292 0x53c4ae40618dfa) (w 0x1a8c2ef8435051e 0x2440468acd0426 0x20403f87290126 0x1a8a09cc06100f2))) (q (q (w 0x4bc1098acd00b6 0x5e4403817b0266 0x1fc0c587290272 0xcf403080790102) (w 0x1e3202dc72900fe 0x12c43ea8933066e 0x1ed407280550dfa 0x24c566892301ce)) (q (w 0x327411a40618186 0x266c51c83f50ef2 0x1ffc19482cd065e 0x62c39489330f1a) (w 0x28f2061c05500b6 0x18406187d5060a 0x39c07287b50dfa 0x4bc02d818b0e52)))) (q (q (q (w 0x24cc37e40618122 0x53e25a81398f6a 0x53c56684e90271 0xc1402a878d0faa) (w 0x5440a9894b1336 0x1ca4049809100c2 0x186097805b0316 0x2b41f484071599)) (q (w 0x5440a989390926 0x81c3e041558e52 0x5d402d81490976 0x30a0a4c7b50316) (w 0x12e405687d5048e 0x5540a6814907d2 0x1ed40c5805b02ea 0x29c0318ce08187))) (q (q (w 0x55c16689390f1a 0x39c07286fd0186 0x1840ba8155019e 0x4bc02d818b0e52) (w 0x30e199899a80c3 0x18c0618a130f19 0x31437e85ff014e 0x18407a816d02e2)) (q (w 0x18602d818b0e52 0x1ed2061c4930a21 0x252c27480551862 0x5e40498091159a) (w 0x30e0c587290186 0x15425e8ddb1295 0x12d43da8c3111d6 0x126c0c587290186))))))) (q (q (q (q (q (q (w 0x1bf43bc81530f82 0x62c08580bd021a 0x30e030812f00b6 0x5dc249814f1599) (w 0x1f544a580550126 0x4bc0b98091060a 0x4e20a4c7290316 0x1f540a4815301ce)) (q (w 0x2444a5830500aa 0x62c39480c302e6 0x30e030812f00b6 0x54c24983e91599) (w 0x5cc05680bd080e 0x266c048826902f2 0x62c39480c30f1a 0x30e030812f00b6))) (q (q (w 0x1f5449983610f19 0x24cc3c680990dfa 0x1ed437e84b90faa 0x1540738093159a) (w 0x5440bb81730926 0x30c0628157103a 0x16c0c5812f00c2 0x9bc3ff880680b7)) (q (w 0x20bc00d40619472 0x2e4412289ca8133 0x30e1988d37057e 0x30c1458a391651) (w 0x30e30d83311a6e 0x93409cc1630589 0x2eac66984130b2a 0x52628483310b6a)))) (q (q (q (w 0x5fc0a489010581 0x1424061895f04ea 0x184a061c61b0662 0x186c13a833102c6) (w 0x280428d85c48293 0xcc415f82c10292 0x146c09c41498c36 0x186c2e282750662)) (q (w 0x16d45d58cd30e9a 0x30e06183310292 0x4e63e583f70f7d 0x3b40a4c0e70035) (w 0x53e06d8c68829b 0x2a520aac1a50325 0x107c6a3416385d6 0xb2c11f821082df))) (q (q (w 0x18520b8c2b50566 0x8fc6c941759a76 0x64e13c8817056a 0x79e0f38bad1339) (w 0x43e08b810f0035 0x2442108c10b0035 0x13c162424581b6 0x2cec3e1404f80a2)) (q (w 0x91e1b587c080a3 0x231a126c61b1731 0x138c2a48a31089e 0x21043ba424f93ae) (w 0x9a6067837f089e 0x33c3ba84a5053d 0x62c0ab426f80aa 0x1b5c63082e105aa))))) (q (q (q (q (w 0x1bc44c88b5d1b9a 0x65c1fa826f088a 0xbbc1348b87114e 0x1c4c27185490f06) (w 0x1dbc5cc89d70eee 0x1540d981a5049a 0x6dc0e4824f036e 0x14020cbc777049e)) (q (w 0x15142718a311c7a 0x3220e1c1c3049f 0x26245c342698522 0x27fc02a82ef1b36) (w 0x34c44548783094a 0x1dbc3ba854509c6 0x31b2137cb990c36 0x2bb461242758c36))) (q (q (w 0x1b5c39686c5085e 0x126c1ab825504c2 0x318214fc85f0bda 0xc1c2258443092a) (w 0xbbc14f856709fe 0x614698878300aa 0x65c37882750ede 0x17f43008b85090a)) (q (w 0x9bc2a284e316ba 0x8c4127427593ae 0x9d40db8b130a02 0x15142718197186e) (w 0x275c13784851a62 0x32620cbc73f1732 0xe5c3a3423185ce 0xe5c1fa8b86849f)))) (q (q (q (w 0x15142718dfb116a 0xa6c068880484df 0x2e1428e801884eb 0x34271889d0bb6) (w 0x138c62e84870112 0x714241408993ae 0x10cc2de82dd0c0e 0x1a0c087801b051a)) (q (w 0x15142718b5d0112 0x16ec23782c08113 0x138c6f384f110f6 0x61447c41c58a8a) (w 0x4c0e2429f8eaa 0xe545c3857d13ae 0xbbc61042cd8112 0x1b0c14f87070d9a))) (q (q (w 0x3402a8a310372 0xb0214fc089072a 0xa7c05880ab02be 0x13c443d82730b76) (w 0xb34476852903c2 0x28c42be81b90062 0xfe41ca8371170e 0xd1c2a284e3079a)) (q (w 0xc604480090026 0x1bb43aa8933049d 0x229c5698033183a 0x2c2a284e30062) (w 0x3402a80890012 0x2262528d688063 0x138c6558acf18b9 0x15ec1148b028157)))))) (q (q (q (q (q (w 0x344c41681c512c2 0x4c2a284e30156 0x1d220afc1970062 0x3401881c90156) (w 0xc42a2815f0d22 0x20dc5354031832e 0x1d020afc8f70bb6 0x13244ba40ab8156)) (q (w 0xc40558196838b 0x11d462e4031849a 0xafc16285b90e8a 0xd0c2a485c903ba) (w 0x80430488e48157 0x11ac25e80ef1a72 0x4c2a4839d090e 0x1dd20cbc0ab0eee))) (q (q (w 0x65c0f0c48512da 0x2ac01887790f06 0x93e0ec8c5e832f 0x9ce0098b31090d) (w 0x1fdc6be85b917e1 0x4c4a58d3904e6 0x2ac2a4845d049e 0x9cc0f0877684e7)) (q (w 0x2ac3c180310ef2 0x1f4400d4197832e 0x15a431942739b72 0xb3630d88e8853f) (w 0xc43bc8b690ede 0x3441ec42d980aa 0xb8609282dd81ae 0x1dbc0c288390796)))) (q (q (q (w 0x12143788777059a 0x129424f84a70eea 0x1dc40cb805505b2 0x65e05587830efa) (w 0x51629f80d70289 0x51416ccd2516d9 0x6143ba84850eee 0x15a43be87711266)) (q (w 0x326a194c76f00aa 0x2a14415837f096a 0xd1430484dd0c2a 0x34e41008c370b22) (w 0xca40f0848701de 0x1524009853f0de2 0x65c3c180310ef2 0x2ae2a48c770156))) (q (q (w 0x215c18b87f70341 0x137459389f4832f 0x65e18b81971972 0x2ae60a820f0155) (w 0x1cfa0f0c3ed1ba9 0xbc4337420f8156 0xca61a089e285e3 0x262199c94b054d)) (q (w 0xa344ea4099821e 0x48a1b5c10f0132 0x6145b980f901a2 0x127c2b481450a7e) (w 0x20e434e412396d2 0x476068811d092e 0x5140c282d90249 0x133424142d98ad2))))) (q (q (q (q (w 0x25b43a543958762 0x12f408a819887b3 0xdac5e2849b09aa 0x1d1c242842b1026) (w 0x2ae21b5c75507b2 0x2ac018836b0c2e 0x78c440436b841e 0xc3a04cc0990036)) (q (w 0x25b437e41e38662 0xf661978d4a861f 0xfb630d89d30b89 0x101e3a4854f1a25) (w 0x2ee424f811d05b1 0x48e0c28b690246 0x4c1f681910185 0x1bb409187410dda))) (q (q (w 0x1d243a1874f041e 0x1d2c1b584070eaa 0xcca061c0ab0062 0x129421e8123819e) (w 0x1d1a16cc2850842 0xca43aa82d91662 0x4c3a482851276 0xc41b580c300aa)) (q (w 0x1eca018c20f0156 0x252c0ad40ab8b8e 0x12c425c8c348187 0xb664d28bc4841f) (w 0x28fa194c8130e8d 0x25ac1fb433381d6 0x31f41fb436b840e 0x2c13443ed840e)))) (q (q (q (w 0x1c5401986da8017 0x138c2e289ff11ba 0x3a415542698a8a 0x12fc64144078512) (w 0xec426680688827 0x10d62b48aae885f 0x110e02a80ef162d 0x3bc69c89f9186d)) (q (w 0x28dc1338cc8889f 0x34e430481d9049e 0x4c22780ef035e 0x2fe430a446f8a92) (w 0x2ec24b8b72892b 0x32f41e5864b025a 0xe0c2d284d50982 0x3cc48285ed052e))) (q (q (w 0x51451584351a4e 0x11bc02a82790177 0xabc3b885690a7e 0x1e4401880ff08ba) (w 0x2ea079c1830db2 0xabc3b885690a7e 0x2ee018827901fe 0x3ce22e80f3090d)) (q (w 0x4c42de82d502ad 0x8b41198213088a 0x28c446e83f9096a 0x57c2858a6b060e) (w 0x4c2718b85186e 0xc2096c4e90a92 0xe6c5cd422d93c2 0xe6e2b4814505ab)))))))) (q (q (q (q (q (q (q (w 0x3cc253849f09a6 0x7243cb812d0f1a 0x60c36c846f00aa 0x3fc157877102fe) (w 0x117424387910062 0x1dc408e812481e7 0x10d208ec0ff055e 0x34d408e84a70706)) (q (w 0x4760188bb70a7e 0x4743c68a630259 0x1e4414981690f2e 0x3ce079845d090e) (w 0x121c079846f00a9 0x3fc40686d908ba 0x2bca079cc150062 0x2694607411d85b2))) (q (q (w 0x2f4415a400f801e 0xabc3b88cc30642 0x34413c818501fe 0x3cc018850901ae) (w 0x163c2688494825b 0xfe60498a7882d3 0xc407f812d1795 0x16e461b412d81e6)) (q (w 0x10d60778d39054e 0x2362222cdbb0061 0xe746a2446f863e 0x93c1a286090c2a) (w 0x113c69c81af0b22 0xc407f85490026 0x117422280cf090e 0x21a2222c055182a)))) (q (q (q (w 0x4b4222444f85ca 0x3082079c2cd01e6 0x74c1ea412d84c2 0x1dc412f834d04b2) (w 0xe9c23541d3855e 0x2d5407041038206 0x17b2222c6630c82 0x125617784a70ade)) (q (w 0x12fc24a84450795 0x9c15787710982 0xbbc13c829b0532 0x1cc556807c888b) (w 0x54c53d812f0d92 0x12d4040823305ae 0x1f40b48c4a80fb 0x74c2748cef063a))) (q (q (w 0x4b436684d902fe 0x17842a48509088a 0xa4c14c86f90e02 0xbbc13c829b019e) (w 0xc407982cd0de6 0x4c4a5843480fb 0x2a1424d89c082a7 0x3bc21a82e50bda)) (q (w 0x1bf426e85690a7e 0x5a62a48b9716ba 0x1540b4859102a5 0x204c37d86f900fa) (w 0x1c1a03ec6f90a92 0x54e37c807d1792 0x54c0e4807d0e0d 0x1be42a488130df6))))) (q (q (q (q (w 0x54e2678b1a80fb 0x22520b4c0490c89 0xc3a0e9c07d086e 0x1f40e9843704d2) (w 0x1c1c29f81968467 0x152413486fd0466 0x65e0e9807d086e 0x17dc238824f0609)) (q (w 0x185c2ea882d00be 0x129438382338a92 0x126c37581d300fa 0x93e43686fc80fb) (w 0x9e415981690561 0x15a45c186fc82d3 0xa640d28d690ace 0x152401882ef04f2))) (q (q (w 0x1f60cb805500fa 0x131406482db17c5 0x207c1f78b868193 0xa3c5e141978af2) (w 0x163c63842698bb2 0x1bac1198caf0996 0x1f60e9807d0e0e 0x1f603e82cd0de5)) (q (w 0x14720e9c32110fd 0x2a22119c5e307a2 0x217445042db885a 0x4721e8c569128a) (w 0x16e42dd8b5d0b1e 0xfbe1138ddc823b 0x10b62c88d8b18c1 0xaca21ac99f1461)))) (q (q (q (w 0xe143a34445992a 0x1364246867a88e3 0x12ee30b805e892b 0x5e203ec07d0dd9) (w 0x12a2288c091068a 0x4bc2888a431296 0x1fc52144a981ca 0x17b228dc51102a2)) (q (w 0x30543504521924e 0x3c43988c648b5f 0x16be56c85af14d2 0x71e57985bb038d) (w 0x16bc0048c1501de 0x112427e45af8a8a 0x16bc2e444498b76 0x14ae1da852a89fb))) (q (q (w 0x1aea27ec4fd00a9 0x2742223c44708a2 0x2e142854451802a 0x16be2718545114e) (w 0xaac2e3ca371295 0x16dc5798457007a 0x4742c78b5d0b62 0x171a08ec01301de)) (q (w 0x4c01e84471616 0x1074228811d038e 0x12bc25a8c150b5e 0x2cc201ec4b701de) (w 0x115c2d985bb146e 0x10742288013007a 0x3bc25784b50b5e 0xf602a84fd096e)))))) (q (q (q (q (q (w 0x1d1c3a5896d0ea9 0x151460a803d1846 0x47600c8450807b 0x10d201ec03d0b91) (w 0x227a0e3c54509c6 0x18f221ac58f0996 0x1dc42d6828101be 0x252c02a40df855e)) (q (w 0x11465e48054888f 0x3194189842d16b9 0x10b62e282ad13f2 0x25b43ff89ad0ea9) (w 0xc240c688ff06ca 0x1d1c3a58c770b82 0xf43a48485049a 0x93616680550026))) (q (q (w 0x93401880ff1019 0x26ac369424d80fa 0x31dc2e08013049a 0x93602a82cd007a) (w 0xd9603e8d350061 0x2db425382951979 0xabc3b884db09b2 0x19c3a7875509fb)) (q (w 0xc403e836500d6 0x1d3c03384fc86cb 0x13f607f81291c06 0x121c02a8bc906c9) (w 0x1d021b2c03d08ba 0x93403e8365030a 0x3ce079807c86cb 0x1c2440d436586ca)))) (q (q (q (w 0x185c21a83170bae 0x12143a389430eaa 0x1f401e80550e92 0x9343a083650b5f) (w 0xdf40ef852a8b8f 0x121a1bec54916ba 0x14ae07782fb1972 0x10b6009842d00a9)) (q (w 0x14ac2ebc5911a71 0x180408982a28bb3 0x175c07782fb090e 0x17642d885b90b6e) (w 0x152402a85c5007a 0xdf424342a38b8e 0x15407780eb01ca 0x16c446f437d807a))) (q (q (w 0x1f40c282a316ba 0x32e2151c5c70a92 0xc5c60682a70b72 0x10b40d287fd0f2e) (w 0x1e242e3854900aa 0xf41b2878b090a 0x10540bc442d849a 0x2dc09e814715fe)) (q (w 0x1e5c18b85f90972 0x137427785670ad2 0x10b4295837d0b62 0x121429f878911ce) (w 0xf4151878b0f1a 0x152402a8365049a 0x17645cb40b78b8e 0x152402a803d09c6))))) (q (q (q (q (w 0x34e205bc0b70b8e 0x1714301837d068a 0x2de05b80550a92 0x121c22e85af0e81) (w 0x4f612680b7007a 0x1d040c284fd0ea9 0x4f42428bc90e92 0x1f405b803d00aa)) (q (w 0x23c201ec031049a 0x47205bcb371522 0x185c38485f70926 0x2c6a0413d8baa) (w 0x121c30b8c2c8017 0x12c425c811c849b 0x151427188228547 0x2c08e43658026))) (q (q (w 0xc41578365032e 0x934242803d0526 0x472005c54509c6 0xa4c61d85790192) (w 0x8142a284e3007a 0x2c27180c8832f 0x10cc13440c9849a 0x71c5c381b906ee)) (q (w 0x2f94064811d0af2 0x4c126800b032e 0x24b43c4400b970a 0x65e24b898c8193) (w 0x17a134c2e71a21 0x200c01e4365899e 0x240a1bbc07d0062 0xddc17285f70936)))) (q (q (q (w 0x1f406d86170baa 0x12c45664377807a 0xddc1b28aa10e12 0x2c03e8031007a) (w 0x93430b84350026 0x185c21a820e8017 0xd9412684850016 0x2e12680130c2e)) (q (w 0x93625684b30239 0x2c61143659b52 0xdde49987b28017 0x2fbc0cc80c70341) (w 0x170c6308601104a 0x2c271826f172e 0xb620ccc42b090a 0x6862158485085e))) (q (q (w 0x2bcc0738c1b0d65 0x68421584850016 0xa3c63041998332 0x19a2137cb9709c6) (w 0x167c12c82691a32 0x9a629f8c290ada 0x1f401e8d010fa9 0x162c2cf42d98016)) (q (w 0x19a4318872f04b2 0xb9c07d8a3b0882 0x85440087f10a7e 0x133c472833b0426) (w 0x2d742d882d9084a 0x36c39d82af0ee2 0x2ffc3aa85491446 0x1f8c3ea8279030a))))))) (q (q (q (q (q (q (w 0xc403e803d0016 0xb642c2826885b3 0x1dc43cb818517fe 0x36c3f18031055e) (w 0x2c3ea803d00fa 0x2c166875484d3 0x66400587bf04d2 0x266c1f7836684d3)) (q (w 0x164426783371442 0x6342e582d98c36 0x2c39d803d0526 0x9a45cb854509c6) (w 0x288413782128677 0x140456981b30866 0x30dc5f28545170e 0x15f46c2426f89c6))) (q (q (w 0x62c48a8a6d0426 0x167412a82610dce 0x3d4267826f0ace 0xdc43aa8c370e76) (w 0x138c5cb8585170a 0x664005833b0f2e 0x61409282690a8a 0x1efc06d833b0f2e)) (q (w 0x2c03e803d0332 0x1c6c1bf80c88333 0x138c005803d00fa 0x5fc08689148193) (w 0x6cc3f8801b0426 0x2f9406481c70372 0x164438b84a5086e 0x1f449984cf172e)))) (q (q (q (w 0x1f44998741007a 0x133c48a4269807a 0x3240e381b31b9a 0x1514271817f0e2e) (w 0x3d44a084370e82 0x1f449984a504d2 0x28ec40b40c9807a 0x24cc064892e84d3)) (q (w 0xf403e80db094a 0x306c35840c98332 0x6842158af301ce 0x1e2424289d7090a) (w 0x12d400c426f8192 0x4c00d80c1157a 0x1214215885f11e6 0x665f2854509c6))) (q (q (w 0x15f4630828f1b99 0x1402060c4e31b0a 0x1aac21980c119f6 0x2f94018803d04f2) (w 0x2c27185450e42 0x126c4b886dc8183 0x30441ab85ed04c2 0x231c0e385010ace)) (q (w 0xbbc0c2800b0372 0x1f42a284e3007a 0xa3c0608b98851f 0xbbc0648be50032) (w 0x2e5c0cc803d04de 0x6606485450652 0x15a44e785cd12d1 0xbbc18e84cf0a7e))))) (q (q (q (q (w 0x1f8403e40c1807a 0x3063da80c1007a 0x121400981a102a5 0x32413780190182) (w 0x306c0a440198332 0x684215848515e6 0x121430d85c28183 0xb343a540c18182)) (q (w 0x4ac0368a628193 0xf20a4c34702fe 0x32403e81991216 0x32416687468193) (w 0xa4c16c40c18182 0x6342a284e3007a 0x4c0608b97059a 0x33ec0e340198032))) (q (q (w 0xbbc13c84e915c6 0x1f2c5c289330f66 0xc403e803d0016 0x147457140c18032) (w 0x7ac1b484870012 0x186c16683370b86 0xa4c01882af170a 0x2e5c2a284e3007a)) (q (w 0x30600c80c10f16 0x326018897b0079 0x90c2c6840309b1 0xabc3b88a3b0d7a) (w 0x234c2cc8569028a 0x1f2c2b485090192 0x3043e0853f0016 0xc403e803d0032)))) (q (q (q (w 0x327c06882a08193 0x277c15787710f26 0xbac44387728333 0x277c15787710332) (w 0x142406485a1191e 0x15a40a2853f0f8a 0x3043e0800b0f96 0x6403e803d0062)) (q (w 0x32630d82fc8183 0x6140c1878b0dbe 0x6403e87250182 0x19c34f89248033) (w 0xabc3b88129024a 0x492060c0ff04f2 0x1424060414581a2 0xf4018807d0032))) (q (q (w 0x26c420782328183 0x240e182050522 0x4401e82930016 0x6422e854503d6) (w 0x66601882af09c6 0x662079c0f30031 0x1d2c3a38b971166 0xf413c896b01e6)) (q (w 0x27a20ccc03101fe 0x66400c41a18cce 0x134c05d419980fa 0xf4079874f045a) (w 0x664060801900fa 0x12f4253839a8387 0x68c3a083870176 0x3fc1578771030a)))))) (q (q (q (q (q (w 0x64060803d0062 0x70c2d8819900fa 0x14fc54240198e9e 0x6607980188063) (w 0xf6060818500f9 0x1d040c180c90da5 0x4c00c8549007a 0xad200cc07d0182)) (q (w 0x3cc3aa403d8f26 0x2c92005c00b0032 0x44c35840198096 0xc7c054404b821a) (w 0x2a6040881a80fb 0x24f403c81e7057d 0x25640888b8910f6 0x2c38588bd0672))) (q (q (w 0x1d5205dc18b050a 0x257c1e240c18c2e 0x3ce18480548193 0x25e20cccb350da5) (w 0x1b4a0e1c5690ade 0x186c3858b6105fa 0x186c3858daf0dda 0x107c5378816838f)) (q (w 0x2e4c5308d1283cf 0x133c086862283d7 0x8b60c68205866e 0x1d1c119c0ed1919) (w 0x1482137c49b094a 0x3b46dc8cb305ca 0x200c02a428f896a 0xd82166c2e50612)))) (q (q (q (w 0x209a16cc18d1252 0xbc24780b11abe 0xb641f481fb019e 0x1d0c1478747059a) (w 0x21422e870b0e9e 0xcdc13784d5031a 0x150c1ef822d0d42 0x71c3a981eb0eaa)) (q (w 0x7ec48986d283f7 0x1a840f5875504de 0x16450141fb845a 0x133c0c6811302f6) (w 0x7ee0e381fb066e 0x122c56281431751 0x2c1c30a85b308f6 0x2b401780330812))) (q (q (w 0x5e440380610e6e 0x2034369809300f2 0x3d426581c70e16 0x295c08982050d42) (w 0xbe40d8337031a 0x16b42b888451005 0xbec6a3862900aa 0x26c03c8151019e)) (q (w 0x44c0bc82cd0d42 0x1d1c24d820501ea 0x6340e281330c2a 0x131419b84e91246) (w 0x7ec01784310bb6 0x7ac3aa83470e9e 0x134c545402f8dda 0x1d3c3a186ed056e))))) (q (q (q (q (w 0x203c25f84c1068e 0x26e0f58755102e 0x8fc15a82791515 0x17ac2f38221151a) (w 0x5461a3874f0e86 0x1bb20fdcaa70f75 0x2aa4546422181fe 0x54470c85ed0b42)) (q (w 0x1c110809b03f6 0xd1c3a787430a86 0x71c3a981eb0eaa 0xbc3a484bf0982) (w 0xe7c65b409b89aa 0x341423588110b02 0x1d0c08186ed01fe 0x127c01787490e9e))) (q (q (w 0x7ac3aa809b094e 0x4a44c2829482a3 0x1bb4110c0ff1c06 0x13042698cbd0796) (w 0x26c24f84a702a2 0x7ac3aa802f0e92 0x1bb2017c74f0e86 0x22c04686d3004a)) (q (w 0x743508b8902f6 0x22e69282e0804b 0x63443980250dda 0x1d3c3a184c10796) (w 0x129c24684d30662 0x12943a38aef00aa 0x1cfc25e8d330eaa 0x16413786a0804b)))) (q (q (q (w 0x103452b817b1036 0xcc408a820509d2 0x1d5425287470856 0x1d2402cc18d1a66) (w 0x9639f84bd004a 0x2a7c08880a51251 0x33204dc18d04e6 0x244056802d1712)) (q (w 0x634385899b06be 0x2b426880a8814b 0x444046817b19a2 0xcc438580a504e6) (w 0x259a052c4e9031a 0x9cc088808d19a2 0x3782054c18d0e16 0x6340b986d10276))) (q (q (w 0x7416a40cd861a 0x1d0c07a8b890dda 0x244066413b8e9e 0x1cfc198870b1336) (w 0x12943a3849b0152 0x1d5424f84a70276 0x71c012832703d6 0x2d8437640a98e7e)) (q (w 0x9601280a90da6 0x943a484cf00b1 0x5bc23e40258e7e 0xa3c3a3848b01b6) (w 0x244c369808d0d42 0x71402a86ed1036 0x294c116817b14ae 0x71c0c684cf022a))))))))) (q (q (q (q (q (q (q (q (w 0x166012873f0662 0x16602c81eb0ea9 0x1a054ca2900a9 0x71c3a98749064e) (w 0x13446f140cd80b2 0x2b433c809a8277 0x204494818d014a 0x297204dc4b50e16)) (q (w 0x116c07686a11712 0x12f404d83e70912 0x71c19884b509aa 0x115a04dc873031a) (w 0xcc30a80a58b66 0x29c24480339baa 0x2e240768079005a 0x1344049813b00c2))) (q (q (w 0x244c369809b1036 0x1d1c376818d09d2 0xcc40128059019a 0x71c385802f0e7e) (w 0x1ac06b8126804b 0x214c1ef881a805f 0x16a427588c880b3 0x1da04dc0db0b56)) (q (w 0x392a03bc0af005a 0x1fc4c980a700a6 0x1f4435040cd826a 0x18bc38c41519b72) (w 0x19c56d805504be 0xefc1e2837f00d6 0xb941ab88e30476 0x1d3c3a1818b02a2)))) (q (q (q (w 0xe7424d80c9030a 0x10ac1da80250e82 0x292c0ce86a082a3 0x324c703416f9182) (w 0x5ce2bc84e30a0a 0x5cc1bf8b37013d 0x36c095806b00ce 0x138c40d816f00aa)) (q (w 0x12943a587551182 0xed40a8874711aa 0x126c0c2874f0762 0x943a0839d1882) (w 0x174590817a813f 0x104403b4151811a 0x9540a888ed080a 0x6143f088f9063a))) (q (q (w 0x1540778bc080ef 0x2fa43a3818b00ee 0x27c3a48489000e 0x943a080c90936) (w 0x1de1ce800b0ea6 0x32cc1c98c3d07b9 0x62c4d28079158a 0x1d0403b88f0813f)) (q (w 0xcf40bd4077804a 0x21ac16884750402 0x1c2c21584b70316 0xb9c1d9805882a3) (w 0x39c4258bb10d42 0x1540a880cf01da 0x6143a787431792 0x1d040648077026a))))) (q (q (q (q (w 0x1d24460839d004a 0x1d1c4ed882680b3 0x6143a7874300b2 0x16625e80250e82) (w 0x36aa0b7c00717d1 0x196c51d80b907c6 0x1994334862d0c9e 0x19c1738b950c56)) (q (w 0x212c5d8837900d6 0x154067812b024a 0x1d3c3a18bc902a2 0x1dc3a68135030a) (w 0xe7401287410192 0x2e60b787490eaa 0x13741bf82230199 0x5ec5598769067a))) (q (q (w 0x49424780f500b2 0x62c0b781350e16 0x1d340c283790192 0x1d1c46a874b00ee) (w 0x943a084bd0172 0x206a02cc755073a 0x7044a386a10766 0x1545258317055a)) (q (w 0x62c02c80cf01b6 0x5bc3a488c10192 0x2e43a388d50e96 0x13643aa839d097a) (w 0x1660128741030a 0x2b6c18e87e100a9 0x62c244847502f6 0xefc3a3837f08b6)))) (q (q (q (w 0x33c478849b094a 0x16406485bf026a 0xe74012874100ee 0x9540664059897a) (w 0x5ec18e833d06aa 0x1dc09a870b0316 0x3d425e839d0192 0x1d040c28059024a)) (q (w 0x1d040c284d9004a 0x3bc02a4059804a 0x2e63a082ef00ef 0x1d04064c9430dd9) (w 0x1d020a8c747038e 0x1d1c3aa81c71286 0x2c2402a416f8dda 0x2c59088ae82e7))) (q (q (w 0xf340e38741030a 0x1d020cec16f0dda 0x7ae0e381c592b6 0x3d407f83390e7d) (w 0x88e0058b62840b 0x2ec0ad844f0e7d 0xf144af80810316 0x2c3a6874f0a72)) (q (w 0x12d40e38741030a 0x1d3c3a184c10d32 0x71c3a08185176e 0xf7c03b81eb0446) (w 0x6743a480550eaa 0x2aac0b240bb8dda 0xf1429a874a82cb 0x107c24b84590722)))))) (q (q (q (q (q (w 0x1d0c41c89f10d3a 0x2aac1d283df0e9e 0x1a740cb8d2483d7 0xf7c3a787430796) (w 0x65c23087ea832f 0x71c3a0818503d6 0x2c3a68aab096a 0x71c3a08185176e)) (q (w 0x7ae3a18496832f 0x7ac111ccbd09b1 0x3e41ef874f0e86 0x4ac0e38741030a) (w 0x6140cb80cf024a 0x1d2437681c70e82 0x2ee0ce87550176 0x36406989bd08d1))) (q (q (w 0x24dc102843d176e 0x1d043a786ed030a 0x2c3a683df038e 0x1d1c3aa84a50842) (w 0x65e0ce87490176 0x33c0f5c3ed0e91 0xa3e177899684df 0x2ec3a3826f032d)) (q (w 0x44c5c540bb833a 0x12041d98b8a832f 0x65c60c881b099a 0x2ec3aa893300aa) (w 0x65e0e387410dda 0x126c5c7899700a9 0x1c2c267877f17de 0x1d1c0e380b9019e)))) (q (q (q (w 0x1d1a05cc755032e 0x65e06781eb09d2 0x4de0be813702f5 0xc741a18cc30e7d) (w 0x39c3508097026e 0x206c03b84d101da 0x7ac3a38749032e 0x33c09280f5019e)) (q (w 0x25e0e38741030a 0x25c05c848502a1 0x25e3aa80bb0dda 0x2e61eb84c50579) (w 0x2bf424d81c71269 0x39e376809702de 0x1520a8c4cd1035 0x37a43a0416f8512))) (q (q (w 0x212c1ba417d838e 0x65e1a983570476 0x22a0cec49f09ad 0x1bb416e8ce100d6) (w 0x127c1e581c70e82 0x22e3a784a70e86 0x22a0e3c31d17cd 0x1d1c274881b07fa)) (q (w 0x125a045c749094a 0x1d343a181eb9556 0x34ac1e2426f8016 0x2c3a683a504de) (w 0x1bb410288390d3a 0x1d3c3a1808b00aa 0x25c07387490176 0x5f43aa84a7093e))))) (q (q (q (q (w 0x22c0be84da8117 0x25e07780c28117 0x2a7205dc34306d1 0x86c1ab88a5042e) (w 0x151c5ea40c385da 0x5f6189805481df 0x1520ddc1bb00a9 0xa4c14841af835e)) (q (w 0x85e1528054840b 0x152137c2a900a9 0xa9c02a42898fe6 0xa5615580548523) (w 0x152152c2ad00a9 0x3ac02a42a78fee 0x396072805481d7 0x152074c0e900a9))) (q (q (w 0x6d402a40f181e2 0xa161428054836b 0x152143c28700a9 0x6f402a41b7836e) (w 0x7060e08054837b 0x152154c2930635 0xc5402a42ab862e 0xaf64338054855b)) (q (w 0x32a16ac92100a9 0x22ac02a40cb8526 0xb764fa805485b3 0x152170c9f900a9) (w 0x292c02a42fd94ca 0xc4e51380548613 0x15218acadb00a9 0x107402a4317951e)))) (q (q (q (w 0xca655180548637 0x15219ccb3100a9 0x30ac02a433b979a 0xd9e39a805486bf) (w 0x1521b4ca4300a9 0x215c02a43718716 0xde6512805486eb 0x17c21bec86100a9)) (q (w 0x13e402a43878526 0xb3e16780548717 0xb5a0e4c2930391 0x216402a42d78526) (w 0xe7e14985568737 0x152149c2931385 0x17bc02a43038606 0xbee17d80548767))) (q (q (w 0x1521eec60b00a9 0x3402a43ef99d2 0x10165858054801b 0x15220ac9d900a9) (w 0xc8c02a441d98ca 0x101e20380548647 0x152185c30b00a9 0x48c02a43338666)) (q (w 0x10b625480548247 0x152217c51b00a9 0x25c02a44338892 0x1560778054812f) (w 0x3be1c688851415 0x8421f85ad1191 0x2c3db438d8046 0x42c35f44498f7a))))))) (q (q (q (q (q (q (w 0x12d408e444f8222 0x3dc3164461895e 0x124e049888888eb 0x12a622482070f85) (w 0x12b62ee82870b79 0x13ae22389b306d1 0x1c74046812f079d 0x2bd409d817b02ee)) (q (w 0xf3e00983431812 0xbc227cc2e10a05 0x144422342f185d2 0x69c633442f885e) (w 0x1416660812889fb 0x2a121fbc20707ed 0x78a288c78d11ce 0x1ba436f41e38c32))) (q (q (w 0x147629c8ce28a37 0x22e4290c07d1945 0x2242b880dd02d2 0x28dc1824089851e) (w 0x17542f985f50546 0x271c4a9452b8ace 0x1516252828f05de 0x906120824311a5)) (q (w 0x17b42e88569017d 0x26d2121c5eb18b2 0xdcc6804549850e 0x155e4918a6a86e7) (w 0x1b7a2becbfb0e0d 0x15f419286fb0306 0x162e02e8c848afb 0x161c1d589a708c9)))) (q (q (q (w 0x2fdc56a43ab8982 0xd0c3a98749064a 0x187c3094465804a 0x1bb40c28b208b3b) (w 0x2fa22d6c0250e82 0x61459545af87ee 0x11922dbc0250e82 0x3d407f873f0b5a)) (q (w 0x940e245ad88ba 0x2db417888a0838b 0x16bc3a1874f16d6 0x6940e0874b030a) (w 0x1c2c1b482370e82 0x126c63f4237804a 0x2b542d985cd0bd6 0x16fc11b829505ca))) (q (q (w 0xc9422e80250b5e 0xa140e28343097a 0x5f40dd8294846f 0xa520ddc285046e) (w 0x2e2423241bd837a 0x33c25e85bf0376 0x7143a08185024a 0xa0a0ddc45d004a)) (q (w 0x18c40ff89b90d9e 0x23e4068823b0c4e 0x6ec3f082ef0186 0x16bc3a1874f0e7e) (w 0x380c09281c50b6e 0x1d040c2812900ce 0x2d443c941bb804a 0x9e44bd80c301a2))))) (q (q (q (q (w 0x38a0fec9a103fa 0x8841e540e3874a 0x38c5dd84a7197a 0x7f431e828114ce) (w 0x380c09480670376 0x10dc3a1874f024a 0x943a081850b5e 0x16b40e284bf0b6e)) (q (w 0x972071c6ed0b7e 0xffc2cb41bb85e2 0x22942f584a70d9e 0x19bc0c284d905de) (w 0x71611d86690d1a 0x12f40e285cd15a9 0x16fc3a1874f09b2 0xbbc1ab831d0bc2))) (q (q (w 0x1d040c280c30fc2 0x145c16241c5804a 0x454580840d08fa 0x1d0418f873f099e) (w 0x1bb43f081c5063a 0x10ac21b80250e82 0x5420e2c0e30e92 0x12d45964151898e)) (q (w 0xcf40898c028443 0x56c18a822b15a6 0x1c2c15288f10936 0x1dc01287410dda) (w 0x1d240a881c50612 0x1672115c81b01c6 0x16fc385833d0b26 0x206c071874902a2)))) (q (q (q (w 0x1c2c115817d088e 0x54601281c50bc2 0x25412a80ad0331 0x1a8404b82e506ae) (w 0xfcc1f3831716d6 0xc541bf83910726 0x10ac3858151096a 0x1bb40128741030a)) (q (w 0x38c3a481c50612 0xdfc2a18b34812b 0x2f1c0718749062a 0x71404a818b0da6) (w 0x1bb40128741030a 0x2dec1ce8980812b 0x257c59a83c10a5e 0x25e07187490da6))) (q (q (w 0x27c35081131631 0xdfc2d880970316 0x131c0998b7f10de 0xc2404a83d7095e) (w 0x1dc37680e30e92 0x137468b4095838a 0xae46598b050e96 0xc7413f873f021e)) (q (w 0x166412f85850c2a 0x1da433d83e50b42 0x494067845906fe 0x12f4246848301ea) (w 0x61426c88f100b2 0x2e4c2ea87410a86 0x10ac21b87430e9e 0x2543aa86ed096e)))))) (q (q (q (q (q (w 0x28d204ac0e30e92 0x178404a87530182 0x25e04a875301ce 0x1c2c04584b70975) (w 0x3622056c0950ea6 0x3622060c0ad0966 0x1d4c060881f0af2 0x1d242a780ad012a)) (q (w 0x22c3a94097812e 0x25604b80950117 0x97c14c821f0b35 0x360c3a0409785da) (w 0x235c4a940ad804a 0x136c2cc834f0ace 0x2c27183270b3e 0x2543a38755094a))) (q (q (w 0x151400640c18b0a 0x1d0404a87470eaa 0x39e56f85e681c7 0x13fc1bf8327077d) (w 0x79412580e70ace 0x1494293839d01c6 0x2b425e87410182 0x1d54252800b09c6)) (q (w 0x30601280950e8e 0xb62071c3df18d5 0x16642b38e07070e 0x16142c8805f064e) (w 0x138c05684bd0e16 0x381a073c0c10016 0x84c006857b070e 0x82c71a824b03ca)))) (q (q (q (w 0x12f4385802500be 0x149c666800b015a 0x30606080e709c6 0x120465081231231) (w 0x1c2c376848b030a 0x14642c88741012a 0x2c06080ad097a 0x27bc29640e7804a)) (q (w 0x38d424580590902 0x2b425e80950dda 0x14bc005875309c6 0x39e07380250182) (w 0x36c02c8add1795 0x12f407386ed0916 0x1d1c060852f015a 0x1d040058753012a))) (q (q (w 0x239453f4059804a 0x39e06d81688183 0x2ce2091cc4706a5 0x128c4134151988a) (w 0x23c43764169893a 0x32606487548333 0x66601281990e81 0x2b43a1874f02d2)) (q (w 0x5a604a874708ba 0x1da42cc84dd1b95 0x12ec695855116ee 0x1643a684bd0e16) (w 0x3240b480ad0806 0x943a080950e8e 0x1646e7874880b3 0x344c04580950e8e))))) (q (q (q (q (w 0x5ea02cc059012a 0xe045cf408b826a 0x110401581ad0846 0x2b606d8245087a) (w 0x3264698049102d 0x2ce2044c2ef0111 0x18ac33384d504b2 0x259429781ad0c9e)) (q (w 0x173c2e88545174a 0xbbc273885b0b4a 0x31620b4c28f01ba 0xbbc42d81690b4e) (w 0x16424d819882d3 0x9c2128c3880b3 0x1bdc47883bf008e 0x126c1e38903107e))) (q (q (w 0x11c43a382ab0bf2 0x1643a5853f012a 0x1da40ca806e8333 0x2794312869d0c6a) (w 0xd3c2cf41c581aa 0x2e745198401166e 0x7120f2c53f077e 0x14fc52a81e501b6)) (q (w 0x14fc1df80470ad6 0x3be06e80ee83cb 0x17540cc83c703ca 0x1d3c2b385690eaa) (w 0x2543a384710e86 0x1d0402c874b0a7e 0x11c0e24199804a 0x29541e384a3077e)))) (q (q (q (w 0x1d043a1874f0136 0x2ebc0138553004a 0x66427a84ef0b52 0x14fc04a874708e2) (w 0xa92012c0590e96 0x944b687550556 0x16a40d28baf019e 0x1d1c0cc84ef09ea)) (q (w 0x1d2c29f809508e2 0xebc462402580b2 0x1a4c5ad80010042 0x108c1e5866b0cae) (w 0x92000c5a9174e 0x279c3e4405984ca 0x2b845608372812b 0xe1404d81a91346))) (q (q (w 0x6a62048d748333 0x34444958b490331 0x9e426f8b4f070a 0x11402688c48333) (w 0x1405a87c6838b 0x107422c40b584f2 0x1cc03887ac8417 0x87e12a80a7004a)) (q (w 0x9204fc0ed013d 0xd7c012422b86f2 0x6ce0d98024846f 0x31e437c424b846a) (w 0x9964bf85ea84bb 0x92147c3710049 0xb4c15441dd83ba 0xb4e47b88708573)))))))) (q (q (q (q (q (q (w 0xc5e37985450df1 0x1882193c477058d 0x16021afc0f701f6 0xd7c4bd8ccf008a) (w 0x1165b7864f0cb2 0x11221b8cb110ee9 0x142400587e7094a 0xde6693866c86e7)) (q (w 0x1dda1c3c5850b3d 0x1121d7c7751b9e 0x14ac2cc43c184f2 0x16143e185390e4a) (w 0x185c00585d50c1e 0xd143a88c4e87af 0x175437d872507ae 0x185c381441d8c2e))) (q (q (w 0xf5a232c41d0f16 0x1194592813d06b6 0x1c9420e878b1ab6 0x4f62ea80250016) (w 0x29cc40f435b8c2e 0x6d401243d78b0a 0x7de0fb8024836b 0x920d7c1af0049)) (q (w 0x77c012441d8a96 0x6de0db802483bf 0x92232c5b90521 0x76401241ed83da) (w 0x15602a802483b3 0x92238c5b50521 0xe645d544779956 0x9943b943998c36)))) (q (q (q (w 0x7ce0f9802484cb 0x205c06480271585 0x14e42a187da895f 0xafc0ea8446898f) (w 0x20ea26ec2851a6e 0xa9c00d44f5850a 0x42c012834309ba 0x8aa153c4f50222)) (q (w 0x2154012422b8686 0x21e401244dd850a 0x145e0c286cc89eb 0x6c0edc1db0049) (w 0xb560d782d48a4b 0x14ae3bb83251c1d 0x132e26284cb0239 0x185202ac0f300a9))) (q (q (w 0x287c283847b0a32 0x107c1bf84bd066e 0x69421e844109aa 0x36c31482450ace) (w 0x1ddc4b6877900aa 0x1dbc3ba8543000e 0x14662f0837111e2 0x2c7410e8b770159)) (q (w 0x36c12288911206 0x2ac409342458ee2 0xe0434e832d092e 0x11042478b77084a) (w 0x14b62a18b1d087a 0xa5408981c10d89 0xf141ce8ca10902 0xf1a0e0c0cf0242))))) (q (q (q (q (w 0x14b409081c11236 0x12f4122830901e6 0x1df43b884db09aa 0x1dbc2a180070eee) (w 0x29843b741c191e2 0x1dd400387770a97 0x7043bd85190f06 0x7063ba854311e2)) (q (w 0x61426c85670e65 0x336c155876f1c0e 0x150c003877d0ee2 0xe145b245198f02) (w 0x2ce459b840304b2 0x212c5d8882705ce 0x36c003818509b2 0x1dc42a5854f8a86))) (q (q (w 0x129400387770efa 0x14642a1849d0946 0x1294251849d06e2 0x1e0424581c10936) (w 0xbdc33e41c18eea 0x1a6442986571892 0xefc02388470e5e 0x8f424e84a3078e)) (q (w 0x11e2d0825f0b32 0x92107c4b7041d 0x28140ce41f183e2 0xbde06789ba833b) (w 0x35e21fdc3f707f5 0x1dc19945198016 0x152e2668bec8667 0x12a2227c115089d)))) (q (q (q (w 0x61c28b44a980a2 0x15462988c508a2f 0x3a1cfc55d073d 0x156443f400f81da) (w 0x15ae0058ad48abb 0x154a0a5c00b0295 0x62c13945538a82 0x160603c899484e7)) (q (w 0x74a030c18d00c1 0x5c21641d38ab2 0x10b60058e34802f 0x143204cc10f0131) (w 0x62c217450d831e 0x13ae0c584ea885f 0x165a2a0c541078d 0x63c46d45598ade))) (q (q (w 0x57e38b815e8b2f 0x21221c6c0d90719 0x36c322459d8dea 0x147e26f851e8b4f) (w 0x92135c26b0049 0x6c4012426d84da 0x9c613880248363 0x922a3c5470049)) (q (w 0x1cc012426784ce 0x1c6038802480e7 0x920eac1d50049 0x6e401241d783ae) (w 0x7be0f780248373 0x512012c1f50049 0x133c572414581ee 0x16b60db850283eb)))))) (q (q (q (q (q (w 0x1ac2294c1dd0a51 0x240a2d7c76f03b6 0x129437b8953052e 0x77416245b7870a) (w 0x16e02d86e08b87 0x1341d2802f193d 0x49c010829c805f 0x9f46d5404d81ae)) (q (w 0x5c2093c6510c4a 0x1cc058435f86be 0x20d22e3c07b04da 0x164421645cb83ba) (w 0x5f404145cf868a 0x3ac0b0833d02ce 0x101451b83688107 0x1bfa075c0eb0512))) (q (q (w 0xc0d641678016 0x191c31581070c9e 0xa745ca82e705da 0x39c15981cf0536) (w 0x1ef2001c2790562 0x41e1e68ae90466 0xf12119c1dd13d5 0x24a465442b19ac2)) (q (w 0x175e2c385988ba3 0x17660ed8c090589 0x174643985d10035 0x177e27185470a01) (w 0x178e38383250df1 0x11740e483250951 0x17be01381ac8bdb 0xbac13d8d0f0536)))) (q (q (q (w 0xb1213dc6510cca 0x2baa08bc1db022e 0x17c62bc88cb0366 0x204a2f9c0ed1825) (w 0xe4422d45f5883a 0x9540f845f7896a 0x1dcc06783d08bfb 0x138c0dc894c87a3)) (q (w 0x7a40f945ff8a8e 0xb7c01241e983ee 0x84a16fc2c50586 0x21ec14582c503aa) (w 0xa34292428b8f0e 0x6a292c83b106a 0x5ec09781311b92 0x175c34e417782ee))) (q (q (w 0xac014884c8c03 0xae3328bbe8053 0x180e2b4853d1a4e 0x119a303c2eb0c91) (w 0x26ba233c46907fe 0x2cca234c1dd0a8e 0x9b403f860980e2 0x21cc498801b0c17)) (q (w 0xb7c0f946218316 0xafc49c81ee85bf 0x1406887188c47 0x18961dc8a02800b) (w 0x7ba08bc331022d 0x10d41b24629834a 0x7141d484f686cb 0x1e343938b490876))))) (w 0x71629d879111ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11053788213384889786734847766940676806559675203636),(1,144296839413377551044330620662847837159448),(2,2150098844208105591415719946510340),(3,66527433515093),(5,2040039),(6,127008962437172),(7,981903480318443653),(9,163),(10,119860593524871),(11,999887088072663092),(12,1153058958997176519),(13,9798992004),(18,127555161342088),(20,37936842579973),(21,3910998008641085620268),(22,7674638256168252850309),(23,1764745442952505436582666146332690),(24,68726255534148),(25,4503229786490653670735647874293893),(26,990895282853200005),(30,2150187975286545033979992230510598),(34,2069053393272436344053318998499332),(35,2190762711918211693626006423740469),(37,968379483135443008),(38,238718269719232517),(39,104465886683271),(40,1139537163924217958),(42,1040457422232625204),(43,8191322725117076348948),(44,12953460911),(45,125354191388688),(47,1153060607727730850),(48,8191223660772775305358),(50,57179302404103),(52,1121518367436087494),(56,9731907719),(57,9731907717),(58,10847144912741254455302),(59,14295408692),(62,14352044306644888641580),(65,860276599404142644),(68,20771337617173113915336937560548483096),(69,8486502182437828952214),(74,9150548896857805537302),(75,4058752106315032969261),(76,8523368657783106977924),(77,454917993894682649),(79,968391031698628741),(81,7637726754722842624142),(82,1130522268021588116),(84,103366039478324),(85,9187505487084369928276),(86,2150183033803364289939448478924825),(90,262474118335225248024327528467),(91,2150192935207431145313795341287449),(92,126458535805143),(93,17181663415),(95,32040223829836485148057604),(96,626473226265555541851412816034),(97,562985691106353184),(98,846764701010518156),(100,34088551882759),(101,100067571884085),(102,8486398587000874860689),(111,26297235877349137984954372),(113,8707908163813708038221),(114,10000425012),(115,3173222820734921252885),(116,117107988783156),(117,932335293691895860),(119,55531041890309),(120,117107988668468),(121,12953559092),(128,14647106643980540108804),(129,51682885427207),(130,122609238278208),(131,76473708644072483990732884),(135,118209782145156),(139,118210453495943),(142,14631420108),(145,35738289020960),(147,973051096459062242643919552516),(150,4362567697),(154,15436669071),(155,999903580948439182),(156,138552828133500),(157,932349587208978577),(158,1153060609539620950),(162,247727118711201811),(164,106113676812308),(165,8781690635959162945719),(166,14295408774),(167,562996686692458521),(168,495453139991388205),(169,1040450275608117380),(170,90719708962869),(175,5091459283914139753497133449592896),(177,68725651234869),(178,2150190460839210879395576554921993),(179,16710942744),(180,567014320835691244591325388853),(183,12013690932),(184,307041168638452087100130238486),(185,6567707491711840985140),(186,8781690632658748948646),(187,67102393526068135914029188),(190,12684992564),(192,35735805788177),(201,17614360195764928077464281604348329988),(202,6308765713),(203,17614096554156082120668584334258864148),(204,31435871794169838010015769),(205,5704802357),(206,68725584134176),(207,17613609744133712887069820607944384516),(208,2150183033198864486649485104529412),(209,8389353559),(212,1044962122311278799),(213,1315079681447600132),(214,1315106069726666756),(215,11611185204),(216,11611185285),(217,15369347237),(218,11074052148),(219,15369281588),(220,15369281669),(221,1012672734978306524923184807953),(222,8449455560357066211380),(223,549702808171324465044328824902),(224,1117009268034682905),(225,11954053169647574483014),(226,4624864796391062881629878836789273),(227,860256252667011104),(228,139103723774005),(232,32038674285319895036256262),(233,274853519207739438184538759212),(234,12282355879),(235,11745419399),(236,15503581351),(237,12282290311),(238,15503646887),(239,15503515783),(240,16040730765),(241,139101174423725),(242,18112881628077045963747403342131830788),(243,67103352950371315500900405),(244,8560325178182092259462),(245,14647178713120188342281),(246,96768164659336),(247,127555161342116),(248,1044931881714614408),(249,127554490237064),(250,118211795796118),(251,127555161325704),(252,163427430323348531806663131140),(253,468408999554179094),(254,1393940865599187882293707942113985362093195268),(255,3910993502292410744876),(257,8389304397),(258,837769598262722613),(259,16979255381),(260,68727664648261),(261,8117526766915979214900),(262,1026938370905677910),(263,139103053660244),(264,100615448477828),(265,102266259734690),(267,103366039732276),(269,59927746158624),(271,614066621905435571060833452081),(272,7859236316688711581841),(273,14610298735772322775072),(277,15503646772),(278,14429986963),(279,8117418667880270217364),(280,382841706414252057),(281,127006546518194),(283,125906363514932),(284,468430990793383983),(288,61026586763311),(289,2535563671552295002755272318164996),(290,55010035966130598732800025),(291,1139536064412590180),(293,8707894630471481794700),(294,139103053717710),(295,1026889440691716120),(296,16040902799),(299,292764215503224849),(301,980480550009685442547434135576),(302,116556621922328),(306,534854480019374285745644036149),(307,11879702673),(308,119988322846223092274110468),(309,12953460909),(310,11879686289),(311,97867541938228),(312,12953460881),(313,990909028627521670),(314,247607957346947703477348016134),(317,118781573940592283442593836),(319,2150098845719594947859730302967830),(321,68726724984891),(322,12282388532),(323,12550823988),(324,11610923060),(325,100616857993366),(327,125906699345972),(328,103366039601204),(329,1134975281522974741),(330,846774597487591476),(335,68726255485013),(336,29140346839060),(337,16980353230),(338,103365100077108),(339,1499188),(340,9298023808194401632309),(341,16980090932),(342,139100905906228),(344,9150233644883956514841),(347,3210111805282712813593),(348,9298023809294114586677),(349,8191322751510859112615),(350,1153060609606778932),(357,33539064520726),(358,869298637636034585),(359,77380587633858429014261812),(360,9335043388883439091857),(361,57430396673340740052156464),(362,103366375350324),(363,623988277804234894565006475317),(364,1139514621251829812),(365,120411020501140),(366,124807187562548),(367,1044935730005196936),(368,124805576818740),(369,139101174472756),(376,15089999660526313381934),(378,68726725025851),(379,1139527817807560725),(380,37480611392548597437677612),(381,10000318516),(382,1139529467276443700),(383,3763527634444456501268),(384,139102583947288),(385,7231862344207974834228),(386,139100905914530),(387,71335183677961896652873934),(388,14429610036),(389,9298118361792853803060),(391,125352714870808),(393,465515023017551174867240558613),(394,990910129817288756),(395,70126147101302933615452184),(397,1026939476591665204),(401,70126147123832480853164084),(402,139102516093015),(403,64987548226606215304986790),(404,1139542110049198132),(406,3911124121526621863942),(409,81922609545268),(410,9335178522163913654445),(412,959364588843057204),(413,8117526774614506651700),(414,12819202210),(428,1076464776828543126),(429,139104932773974),(430,69521425910055893107835042),(431,529499968113013760762367497644490142982148),(433,77380476863314298903445692),(434,77380587548287289932652706),(435,140754468642868),(436,95669055668276),(437,47834460495897),(438,67625804152854),(439,15053011587991498956848),(440,1135023666544484406),(441,1135034113918435421),(442,16979746868),(443,64685353331867150480482329),(444,122106119953543011462660140),(445,1139547059529613432),(446,1139536064345800756),(451,16039870512),(453,1139547607204642868),(454,382835107062423557),(455,11953940565911115702276),(458,1040449725517127830),(460,9187478453940257046688),(461,117110606028852),(463,105561505751093),(469,57181517570127),(470,463918594066161671),(471,963886880704634934),(473,959348643239198744),(475,7600851279873414643848),(476,126457663250566),(477,126458401448087),(478,454899300049502253),(480,252569994295951702154945961988),(481,126451958226968),(485,15053020595190753755202),(487,614087780911355072957023027320),(488,534854476883333206077973389365),(489,4612100396326377136153),(490,17614299400537457159210365072445734933),(491,1139547610963214440),(492,106115154362503),(493,972894631259308211),(494,1031427678694064180),(497,88859885128368867582066694),(502,5839167508),(503,1031441424602669108),(507,8322211925),(508,7637744775168665985160),(509,68177841807427),(514,137999716352052),(515,959370085729984564),(517,7637744768020833730696),(518,999917328870719671),(521,6107619350),(522,1139528917520515124),(525,1712272),(526,16712016101),(531,232759024621528839717696741380),(534,1071983719806927038),(535,8191084036539003576372),(537,71637304380335269904613428),(545,117110941712436),(546,122105418783585388774916118),(547,103915527094324),(548,116556286443604),(551,100615448461398),(552,16980287540),(559,76473745037604994591277078),(560,14832804046),(562,124807187431476),(563,47834259382294),(564,127008962560183),(566,14942245541958624911366),(567,562985691509088288),(568,138001326964788),(570,122406174453910658544091140),(571,16711983320),(572,14966907031),(583,52232909922324),(584,76473782453511247064703009),(585,7637744768020833697925),(586,307041169708466838812842541088),(587,1787965337627672585),(592,68725584339004),(596,1139537163924963430),(598,124258908332084),(599,25389729855899471699968021),(605,1139547609822363810),(609,1576312102623821902),(611,16644882537),(613,14967038156),(622,118209782014004),(624,1139536613699231906),(626,15436906723),(628,1794261),(629,8117351107837740326964),(632,8338874177855457427618),(633,1135007721545826428),(634,104465886994582),(636,8560320682279046381620),(637,8597155632980245651604),(638,563006585048571949),(642,7822068051780827291670),(645,1031444175731146949),(646,66498041373286456242569352),(648,68915855830765302029393984),(649,7181353014),(651,9664208929),(652,141303955112000),(653,7895855050620284878913),(654,68726389776469),(655,4464575992126815543303),(656,262473513872351470606270898180),(657,619039843300095640392799936662),(658,12282151044),(660,1044962122311188663),(661,1139528365683712054),(662,2454434036463525772744501475090452),(670,68726255165485),(672,66527232032776),(674,8560320643241081315381),(675,15638257893),(676,571996609764370805643189436468),(677,118761685901447),(679,20605488368698730177861056877346332697),(680,56631627538511),(681,544994935318478933),(682,9335043388883439067157),(683,8117513261617339957312),(684,11954053169646232191025),(685,66527634972742),(686,4095636594410358423596),(687,743162664973017148),(688,633897239760711477159113711638),(689,57180443181063),(690,2150170652891555898194182166396972),(693,9298285040064949387454),(697,563007134804754509),(698,563007134804353069),(699,13429788191944442740780),(702,7896165809441477697569),(704,66801010715975157009154181),(705,138554371571884),(709,896320791733747847),(710,1648378493358686254),(714,131407076245678),(715,67102504287605068179652753),(718,3172948079714691497988),(723,25995041347460474903633926),(726,1044961022799544372),(727,7084301905715446415414),(731,563007134804647989),(737,127006345191574),(739,936843840987472005),(741,15503646870),(743,127008492748975),(744,36558090552372158076407597225940713604),(745,1153043561941565590),(747,59380608065615),(748,9150440845103512715384),(751,129757876101284),(753,558512880086581272),(758,1139477233024032821),(759,1315106069726666773),(760,626467786025566787825887985826),(761,9187478466036428456085),(762,136904567349461),(763,1031443076219510932),(765,136903627808961),(766,1044926384022028337),(767,127008962683013),(768,980481156022328947326384177218),(769,37782843027599539099312174),(770,12819292332),(771,68723436593172),(772,792721505079361671),(773,95118494408839),(784,67103242125835121783349380),(785,70124671231164953828556962),(786,74961887318298243827417222),(787,1787965337157812228),(788,127555161341989),(790,1823994134176776196),(792,1842008532686258180),(795,3318025),(797,3252501),(798,25389877416323669033009156),(811,3350821),(814,3252519),(818,1769972931565568044),(819,14352044320389790793794),(820,1783483730447679532),(822,1819512527466643500),(823,1842030525603495980),(829,307041169708493863709275947074),(832,68174016315416),(836,125358017388679),(838,3252549),(839,3318085),(842,3252551),(843,3318087),(844,14942340130748496445506),(845,3318109),(846,14610298737421724516418),(854,10810246937489835237385),(858,3285357),(859,3837386693622905561120),(864,65894058047291064350457910),(884,68726255263761),(891,468429892758446116),(900,139104932700348),(902,20771337592410081520240230993544724512),(904,106115489988768),(910,1117012568181407864),(911,7181320242),(913,76473745415907913985859652),(917,1153048511153365167),(923,7637821338010592051336),(936,14831591449),(942,140754468700333),(948,57180980633668),(952,1491011),(953,32989040254996),(959,9187478468785342161058),(973,68726456885296),(975,968379483134885942),(978,3911164658871674519556),(979,391843405828792327),(980,8191210120283186585670),(982,1116972980930379896),(984,468429891281559557),(1000,990909028627644563),(1008,562985691710398489),(1010,3837386685925652889616),(1012,56631157776466),(1014,9194766406),(1015,1139548160517644476),(1016,382835107532316694),(1018,1071983716048068679),(1021,563009333223923780),(1025,382838957366747161),(1027,999903583431557262),(1028,391843406298685460),(1029,30225580753349873957486598),(1030,1677901841),(1033,136904768676053),(1034,1130524467246309524),(1035,34088551882774),(1036,139102114029751),(1039,139104932954332),(1040,495453140528439366),(1042,141303955292224),(1043,32040039506532928642973762),(1044,139104932823228),(1045,122609238196278),(1048,66527836299312),(1049,141295566651456),(1050,12282282134),(1052,5839118358),(1053,12282380438),(1054,1049444274347475008),(1055,55531511914578),(1057,1040435979809603719),(1059,59380607868999),(1062,30240126828564),(1063,9335178504564948467744),(1064,118761685827734),(1065,262470492037476332793191841836),(1069,68727664713788),(1073,35738154827801),(1074,9445872513898264248482),(1076,14905446628855973863456),(1078,68726255484988),(1080,1126004367427338288),(1081,14295687315),(1082,423386197420032007),(1083,626473226154834526316784681105),(1085,105015642783906),(1086,118210453495986),(1089,9335052421375286984858),(1093,1157562007659642944),(1094,20771337627077540960810625435057725458),(1097,6979690533),(1099,13540387581146570522690),(1100,126459139006569),(1101,13221298246),(1103,140754468847838),(1105,1026920778719633462),(1110,20771398474308770173379574746455687223),(1115,11990861078954968186946),(1116,32989040255012),(1117,1135043459969188023),(1119,549710061984640715829202239622),(1120,16980336855),(1121,990898033511268492),(1123,8560320698774942154901),(1124,382835108740366361),(1125,9335097462319832735908),(1126,1017933926738911415),(1127,37480722248663321169739820),(1128,468430989786751023),(1129,34088551882790),(1136,8449568142649289932933),(1137,35738289143833),(1138,137454457438383),(1139,1026926273861558336),(1143,1026920778988101686),(1144,6174547993),(1146,68727664451629),(1147,138000387637410),(1149,463922444504588313),(1150,68727664549933),(1151,140750441808034),(1155,4612068860133533720601),(1156,17181450428),(1158,68726725189652),(1159,999905232900243598),(1161,6174220305),(1162,122058341351574),(1165,1026920776303419446),(1166,57178698678317),(1167,1026937271394050132),(1172,8117436684477937098892),(1173,382836208453320729),(1176,8191178622027722571921),(1177,562996687028002841),(1180,105016045478050),(1184,8389304352),(1185,68725181521945),(1188,6778691654),(1192,68725651431484),(1195,4362584081),(1197,6308765721),(1201,29139474259987),(1205,562997787881807897),(1206,8389435477),(1208,66498742345049960996716628),(1209,869299194305052817),(1211,1076479072627450006),(1212,11953958589106255134790),(1213,30240126844950),(1214,6174547985),(1215,972894631594008597),(1217,391851654649405462),(1218,47832446869511),(1219,391851654179504153),(1221,137454927200439),(1223,8560329705974331129990),(1224,35738154639377),(1225,7674638263316085088398),(1227,563000534983155732),(1228,1319004),(1229,106115557081250),(1230,6494042131851214160008),(1232,292764215503224854),(1236,4058752127208035762198),(1239,1044962122512515238),(1247,468430992873758767),(1254,148380394030805228115620728096892842852358),(1255,68727664844860),(1261,5704884256),(1263,30238717452295),(1266,14647097636781151133702),(1267,56631157776406),(1270,2150192939741899187634674007064642),(1272,56630687973398),(1273,1044962122310688903),(1275,968391031027564637),(1277,31435834743030412382093316),(1278,113263389139078),(1283,137453853196399),(1284,68726389776452),(1286,391851654649405465),(1287,6494006103054195196039),(1288,56630687997974),(1290,1139537712271302818),(1291,1153039715060170912),(1292,68726255444053),(1294,1153043558652370966),(1295,1130533264211607716),(1296,1153043562075881634),(1297,1135032458745126981),(1302,562985691240636452),(1303,59380540940373),(1306,140754200223957),(1307,16778911919),(1309,14647012062339038109700),(1312,60480119677005),(1315,77380476295804113891409942),(1316,7181500464),(1318,25994340335139282386731012),(1320,34088551653395),(1322,6107603012),(1323,968387732090126486),(1324,1117015317564457080),(1325,8191327264456335212694),(1328,16980304065),(1329,10805051408),(1331,47833453633555),(1336,139103120662718),(1337,15905701992),(1338,131407076188334),(1339,8191322747111268819079),(1340,6494033124651959435400),(1342,876648),(1343,76473782494107423305220258),(1344,8449613206687674122437),(1345,15089819494550314680345),(1347,37782916774043436552929324),(1350,3910998008641286946860),(1353,14905446628856108064800),(1355,137454927200449),(1356,1117010915222388856),(1357,752698978539653615133821075489),(1359,140750441906352),(1363,30239858483222),(1364,68725651152941),(1365,56630687506451),(1369,468430992672809039),(1370,963886881375723584),(1371,83022322073625),(1373,486445941273698372),(1374,120960776315027),(1375,33539064520742),(1378,990910129817288852),(1379,103908211408928),(1380,17614380564842425213213653262764884000),(1381,139100905013300),(1384,25389988159855548839403526),(1394,999917329072046230),(1395,35737819275296),(1396,1139547059999326328),(1400,999917878961684551),(1401,8412688192243149996164),(1403,7674566190327542120583),(1404,68916815471344631917691028),(1405,9445804950009457393862),(1408,14429905074),(1414,999917328870326343),(1415,67103316034376712803524616),(1418,14647012062339507888148),(1421,8523395679932774629508),(1422,54432000286740),(1423,2068969206095951766085968437755908),(1424,1826848),(1426,1153058958997176526),(1429,5839118368),(1431,309517049860865112452306141250),(1434,57179168251921),(1435,57179906801696),(1436,57180980633648),(1439,137454927143102),(1440,130307430326404),(1441,852035),(1442,468430992874135631),(1443,468430992672677920),(1445,9298280531517452771537),(1446,463906499438460975),(1447,3837386691972967055367),(1448,144296838723706290810476723457673614475268),(1449,9445732883066818846870),(1450,1324114371378864147),(1451,633892399334489998594207637526),(1453,88255422209552704338296836),(1455,131407076188294),(1456,6308438033),(1458,307042379040186879556945559596),(1460,563005484933062709),(1462,15053106172380370714656),(1463,88255274563518880117104644),(1467,6913015887),(1468,7305658333200229924999),(1470,9335178527112722612397),(1478,262471399027029487939349921824),(1481,16980287681),(1488,9335016377178527531072),(1489,140752388104354),(1495,55531042127892),(1497,60480119382033),(1498,59380540940324),(1499,68725584355360),(1500,8389238816),(1501,563000535318634528),(1505,1126026915805282482),(1509,35735805804564),(1513,991299),(1515,6778675277),(1516,9335178530960543432866),(1517,1121515609998917656),(1518,12027745566500739203140),(1519,17593863929873),(1523,562985691710398496),(1525,999917878962176135),(1529,1040453574143393927),(1530,468430990793498671),(1534,118209782268051),(1535,29139205824517),(1536,999917328870793351),(1538,1130525566757953671),(1540,1116993323036344440),(1544,138554371571901),(1545,75263823593770421912248452),(1547,125351507066965),(1551,116011228913830),(1553,16980582616),(1554,9224371956932157210771),(1555,140754468454511),(1568,57180846399558),(1569,563017030610559046),(1572,15089819494550180372486),(1573,119860593524760),(1577,563017029805056045),(1580,563000534513369133),(1585,1130525566757953686),(1591,68916446482411162749247630),(1594,8389509221),(1596,8389378133),(1597,1139548151658061841),(1600,15906668685),(1603,51682885427219),(1604,28412966872728175315566596),(1605,1130524467044843668),(1610,14905446628856175190060),(1611,66527232049220),(1615,30830043577577798159613956),(1619,67102135280663800927486102),(1620,7674638256168252833927),(1622,1126021965586202728),(1624,1071978769857044646),(1625,8449599695888791535749),(1626,549710667369995814319500083332),(1629,1130524467246309572),(1630,14610298740171107565634),(1631,9224444015624163000482),(1633,391847256133115929),(1634,7382827053),(1635,247727118711201797),(1637,1463728156904374316),(1640,7121240438656440869006),(1643,57179302453255),(1644,6912925764),(1646,1182079702824601934320332160512943456423944196),(1648,35735805788168),(1651,116005389656086),(1657,35738289045529),(1658,118210252169382),(1659,1842030526073356337),(1660,126457663250599),(1662,33551491928950896100589612),(1665,11990861065210066034732),(1666,56631157776409),(1667,59380607754257),(1668,8389378139),(1669,563005484463300661),(1671,68723436593188),(1674,57179772289032),(1675,468429893161033760),(1678,9445201396731224711193),(1683,68726724976693),(1686,13429788191944442880044),(1689,139103120662711),(1697,16912310364),(1698,122601385541654),(1699,68725181661204),(1705,12282380454),(1706,9150611947251850453074),(1707,391858251249393671),(1710,9150233647633809580097),(1712,1116971880478351369),(1715,138554371514557),(1716,563009333223759925),(1717,136354408792184),(1718,9150233644884225228865),(1720,1139547610224754860),(1721,8191250689517230932103),(1723,56630687948822),(1727,1126021966526398639),(1728,50583374045252),(1734,1121513969187029016),(1735,57179302469649),(1738,9224407986827613700246),(1740,562985691240636436),(1742,17614096554156082120668581585479909408),(1743,4612140928723359014937),(1745,3910998008641286930471),(1747,17614035672260416187960691620623622166),(1754,126456722956352),(1755,2400521),(1756,8117526762517664243845),(1758,37480611406062145702838309),(1759,123315045764143296235012162),(1762,140754468593854),(1767,8120885333),(1768,136354743648361),(1775,2150098845719558045365482201071620),(1779,1044962122512392367),(1781,1044962122311327951),(1782,139102718173331),(1785,15435898904),(1786,1130507972356915350),(1790,15089733919008555704326),(1791,7932987261437885997188),(1792,309517955485170030217508569094),(1793,17593863946245),(1794,32040039520043727525085250),(1795,139104060407996),(1799,1139528367697477686),(1800,7896071221203576725568),(1801,9335016377178527694912),(1805,267426484357386764673255686188),(1810,60479918055441),(1824,495453140528062471),(1825,50583239294995),(1829,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722149 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95405781e1014d 0x10d62c282511062 0x10ee2bd81b30a01 0x7062df81c10de1) (w 0x13de0ed807103d9 0x153a315c62d1525 0x162c312462f891e 0x262c24085bb081e)) (q (w 0x162e267834308fa 0x4542df848b0baa 0x18ce0e085bf0c3e 0x13644ed80db0c5d) (w 0x18be0c2879d0f66 0x12fc31acc410cf5 0xeac26c88f1074a 0x1784317820707f6))) (q (q (w 0xc040288a7d030a 0x150c3198e13040f 0xb521fdc5bf0c3e 0x2f400d42d5855a) (w 0xb640ed80a90522 0xa2c30282bf03aa 0x7041fd828505aa 0x2a600985bf0c3e)) (q (w 0x129468581690f81 0x38443c440bd800e 0x1dd4003877682d3 0xd0c08a8b5287f7) (w 0x7040548633899e 0x81e2a182068153 0x2f63ce80bd0f65 0xe946828aab1119)))) (q (q (q (w 0x1c3cc86f90f6e 0x29f41038139017a 0x2a405ec54302d2 0x81e67b83ca8153) (w 0x2a60e080a9054d 0x10e446782e70ee5 0x161c2eb815109be 0x12346ce8b47166e)) (q (w 0xabc3b884d909b6 0x10e613c8b4d13b6 0x234c001850f1291 0x2d341a7834b0b3e) (w 0x86448e400384f2 0x342c25280888433 0x213401083c68113 0x15321a7c0dd0052))) (q (q (w 0x18fe0f68025036e 0x233c703831f158d 0x5441c285990ace 0x126c4138b370806) (w 0x136457384db091a 0x1c157877113b6 0x167c2c28b3e8c83 0x1754322c31d069a)) (q (w 0x1926136833c8c8f 0x136c37f848d0a9d 0xabc3b8843909b2 0xe1c30a443993b6) (w 0x1dcc073831d069a 0x1c1c37f85d50006 0x29f421c8185099e 0x222001c45d0a86))))) (q (q (q (q (w 0x150c53e8003120e 0x377c4c8400388ba 0x1dc428286dd01ee 0x2adc21a4089855e) (w 0x18aa07bc6151b2a 0x10e6157877114a2 0x1efc07a81fd1b31 0x3dc2d985d508fa)) (q (w 0x2240c58439063a 0x277c6638b4d099e 0xc37c87b7030a 0x16fc24582af0ee2) (w 0xe2a18a7d04f2 0x2265b7835f0c9d 0x23240cc84a5069e 0x1e3c3798803048a))) (q (q (w 0x2f453e80030f12 0x150c13c82af0ee2 0x287c30640038152 0x1f740db818b086a) (w 0x1b9c03185670c3e 0xf142cc86410faa 0x100c1bf838504c2 0x209c59b8b3907fe)) (q (w 0x29f400185bf0ee2 0x123425e89db000e 0x2a415784db09b2 0x33419e40bd8a86) (w 0x133c00984811b2a 0x9dc0da829483fb 0x44c15982fb0036 0x7f2122c30901ea)))) (q (q (q (w 0x133c1228d950c92 0x1bec2ea86470556 0x5fc28b81850e0e 0x16fc2458013017a) (w 0x150c00380a90006 0x9b40668480817b 0xace18e833d048a 0xd2c30885cd10b5)) (q (w 0x111c122434f863a 0x1834592859312ee 0xb94122435f8026 0x16cc2e6847d0bd6) (w 0x1bec25e834f06be 0x12944a18c7909b6 0x122c05e85e10c3e 0x1c05480030b7e))) (q (q (w 0xffc41040bd8a86 0x33141f288cf10a6 0xc8430a85850b32 0xabc3b8831d063e) (w 0x209a122c48d097a 0x159c1ce85d71882 0xb9407a85f90902 0x914471812304fe)) (q (w 0x126c157877108ba 0x61426c848d097a 0xeac31a427f8baa 0x1efc13f87b3074a) (w 0x136424682af0ee2 0x1a3c434427f830a 0xffc2eb85590bca 0x187c68e88271672)))))) (q (q (q (q (q (w 0x123413f85e1094e 0x1edc478818509b2 0x150c53e80bd0df2 0x122c05482af0ee2) (w 0xe142bb40bd8b7e 0x2cdc20181510bae 0x250424688270d72 0x13644ed8a8309b6)) (q (w 0x1dc43c880070f1e 0x12a0a8c543055e 0x365421a827f80e6 0xacc1a7c78f0c2a) (w 0xace00985d51596 0xea417281f90625 0x48450e83c50bd6 0x6dc08d80d301b2))) (q (q (w 0x129463c81c50a5a 0x1b64159861f0f2e 0x133c0a8817f0306 0x1e243c786f302d2) (w 0x1dc42a180bd0f22 0x16fc24580a9055e 0x2d7c23d40038006 0x184430985b3180a)) (q (w 0x2f61cf87e28153 0x34e0c282a70de1 0x148426c8b4510a5 0x30c5dc819d063e) (w 0x9e45a682ef17ce 0x14ec6cc8a2d004e 0x3d457883c481b3 0x2d84406806d097a)))) (q (q (q (w 0x5462d18b4e8237 0x2ddc2eb85e51639 0x204047811c82d3 0x2c52047cca9015e) (w 0x292464a866908da 0xc841a5834913be 0x340a057c2af0ee2 0x67668381c30ae2)) (q (w 0x3544f28e010c01 0x71613c84a10ee6 0x9e40e2815110b5 0x9ac02c82d282a3) (w 0xd8a0e2c36104aa 0x18642ea88190622 0x298438341f98662 0x4542da858a8567))) (q (q (w 0x122c00181c110fa 0xcdc04542d38b7e 0x52407a84cf0902 0x150c1a38a7d02e2) (w 0x9e4401892b01b6 0x9ac02c83688117 0x3cc19b818d06c2 0x4c159808b0293)) (q (w 0x16fc245800305a6 0xc4e2968c788117 0x2c7424781691159 0x12941578771121a) (w 0x2a341208e4082d3 0x37407381930b3a 0x544175816901aa 0x29f43b8825d0406))))) (q (q (q (q (w 0x9e415784a518b2 0x2c7455984d481ab 0x316406a80db015a 0x1dc453e84a50b6e) (w 0x522056c279055e 0xd1c05680d58026 0xb3438840ad88ba 0x136c371817f04e2)) (q (w 0x2b437f84a51226 0xc2a1808b05a6 0xcdc26780a88117 0xabc3b880888153) (w 0x226495880304f2 0x1642cf88f7140d 0x2b61b0825504d6 0xf1c010801f1099))) (q (q (w 0x1cc00d401f8052 0x4fc304850d01bb 0x9c41b085970286 0x179470d413f8322) (w 0x7f20a1c49f094e 0x16cc23d415198c6 0x10d405886151c96 0x44c00d807300f2)) (q (w 0x133c19b822d02a2 0x46c36e82710322 0xc2df848b0df2 0x22e04587b70a76) (w 0x5463e284a50625 0x36c0a881f90271 0x1f0c0cd80030df6 0x5a60458543000e)))) (q (q (q (w 0x36c0cc81510111 0x5a41fd801f0df6 0x150c00387c30f8a 0x22c0cd8003068e) (w 0x98c09082a082a3 0xdbc1f0823909b6 0x12fc3188675197a 0x299c03681eb00ce)) (q (w 0xf1401186f91a0a 0x1ee41a383ab19b2 0x1ecc29d83a50f32 0x22c00181510f6e) (w 0x592001c00301aa 0xeac66c83c50412 0x72c0f6408b874a 0xc7419e88d304da))) (q (q (w 0x97c66e41518026 0x238c4318773063e 0x6146638ae704f2 0x30c2698c5882cb) (w 0x9c13c83d5084e 0x381a0b4cd99145a 0x1274413840314e6 0x95430441938936)) (q (w 0x159c64082fb0b42 0x5fc24d8e0710ee 0x12944a88d468333 0x7f6138897283f3) (w 0x2d4467e88d10b35 0xa6406b82f30bca 0x9e442689631a1e 0xbcc05f42038a6e))))))) (q (q (q (q (q (q (w 0x2fe3b9884d0c0e 0x180c6938a5116a1 0x154a104c2790ad2 0x11e1e381e5008e) (w 0x1dbc3bc891b01de 0x136a077c7710efa 0x64e4ed84d90326 0x102c11a83eb0831)) (q (w 0x74a0f2c07f0162 0x11a11acb39063e 0x1bf4023c01f070a 0x151c11ccc170de6) (w 0x14bc2a380ef0a5e 0x17c408e40ef8ee2 0x175426788c111ca 0x37ac18b87070546))) (q (q (w 0xc00980ef09c6 0x3bc2a1823881df 0x54a077c6f10ee2 0x133c0f34239803a) (w 0x8741188baf015e 0x150c06d884d1006 0x16fc24582390782 0x2be00185090026)) (q (w 0x133c0b880f500ad 0x150c60b80af0a22 0x8e41e084e70136 0x70442682791006) (w 0x16fc07780db0916 0x1dc400185090026 0x15141fb86fa80af 0x26e02b80030a8e)))) (q (q (q (w 0x305c00380470f81 0xebc3b8809b0a86 0x1f14317404780ae 0x11c06d890705fe) (w 0x142402b83af156a 0xa8c53f40478006 0x37ac2a287070baa 0x15e27185471bce)) (q (w 0x25241ce811510a1 0x16fc02b848b0dfa 0x11c37980030026 0x167c0d285fc80af) (w 0x10c031810912c6 0x66c1c681270c86 0xabc09581250086 0x161427380db08ba))) (q (q (w 0x138c0ee85470a4e 0xc9a04dc1850006 0x10ec30284f10b76 0x151c4d78de709c6) (w 0x150c04d40af83ba 0x3be13681e48137 0x12f437089310316 0x4c26c8181175e)) (q (w 0x49407a812b00c6 0x36c14d82e5030a 0x9f44b18425034a 0x66c157845d149a) (w 0x4ac0928043071a 0x10e04d80db030a 0x10c267879f14b5 0xabc2df80570916))))) (q (q (q (q (w 0x10e001804703ba 0x263c4f9805d05bd 0x7742718547135e 0x150c00386fa80af) (w 0x1da41c287c08137 0x128c25e88270182 0x13642a1849b093a 0x1e743e285d511e2)) (q (w 0x61449983f70272 0x10c55a809b0026 0x33d2021c003008e 0xc0e0833103ba) (w 0x7c4fd40478086 0x11ea04dc2af0ee2 0x10fc1ce841f099e 0x1f545118293192e))) (q (q (w 0x42653080428183 0x1c1c06084e70111 0x150c00f8a7d0212 0x122c0238043068e) (w 0x8ec43840898b7e 0x22e42e680e70486 0x2b4172885b03f2 0x17846a1827908ba)) (q (w 0x5fc63c84bd003e 0x306252854309b6 0x3242d38e430135 0x302073c54311a6) (w 0x142400980e7063a 0x129422e80430006 0x14a2023c089008e 0x112044c2330b72)))) (q (q (q (w 0x243422085690052 0xa613c84a501b6 0x307c2dc81e309e1 0xcc40ee82330e56) (w 0x9c436f40458c32 0x29c425e8a9f16c2 0x186450a86fb066e 0xc00983f70272)) (q (w 0x154a060c0470086 0x151c00387c10ad2 0x1744c740e78a5e 0x77419882c50112) (w 0x39c044c2330b72 0x12940218003075e 0x1bea021c0c1008e 0x373c15787710052))) (q (q (w 0x142402380c10086 0xa2443d40298006 0x2ff404c82bf0087 0x704245828503ba) (w 0xa400180130b7e 0x2664b6878c808f 0x137415f80430035 0x10e14281dd17fa)) (q (w 0x140c2b3837f0ff5 0x30627181b70a02 0x38940d58db700dd 0x211c1d184010ada) (w 0xe142a080211292 0x39e0c286408043 0x1632084cc170dfa 0x16644238259112e)))))) (q (q (q (q (q (w 0x128c70385670b42 0x8400041278936 0x23c441f86f717ae 0xaac0934001870a) (w 0xe144a48a550002 0x117428482af0ee2 0x151c010c109182e 0x48458e41098a5e)) (q (w 0x1ab40c98b5b0332 0xf1c56586d900d6 0x1a043c688e7166a 0x1dc422e8109024f) (w 0x151c2978c17055e 0x61405b41098baa 0x42438387971446 0x1dc42978547182e))) (q (q (w 0x173c10940b7855e 0x4742628431095a 0x6dc21d8deb1196 0x82084c01309c6) (w 0x1e4409340218a86 0xabc3b8845d0042 0x2dc08485430baa 0x860018029008e)) (q (w 0xdfc51184e30b59 0x127425188270ed2 0x150c0c288f109b2 0x8438387970fc6) (w 0x11740148003016e 0x8602382af0ee2 0x62c03f826d0161 0x2de2a380c0808f)))) (q (q (q (w 0x2dc25288f1061d 0x30625280290006 0x12944b680b70f19 0x8401480030182) (w 0xb5430282be8043 0x1bea060c28503ba 0x4e43e2854301ce 0x30429583f70f16)) (q (w 0x8401480030272 0x305c00087c081cf 0x1dc405b8543000e 0x12942848ab5054e) (w 0x2de0ee8d528003 0xa4001800101cd 0x601480d50042 0x77c038811316f1))) (q (q (w 0x8ac0014021876a 0x159c07188ce8053 0x25c2cf859904b2 0x84c21682c90b0a) (w 0x150c26785cf067a 0x2bc21d877504f2 0x4c27384e30a8e 0x43df87890006)) (q (w 0x345c2c287f4815f 0x258a071ca411882 0xf142cc849709da 0x1da41ff84030d4e) (w 0x1234071867b0956 0x1be40c288f109b2 0x1e643dc800303ba 0x39e000891f0f6a))))) (q (q (q (q (w 0x255c0ca82351765 0x9b41fc410984c2 0x32540a2862c824f 0x1be40c289df0872) (w 0x1dd413c801f077a 0x1ed43cc87b901ce 0x43c480af123e 0x12bc03e8638815f)) (q (w 0x21a2073c02701c2 0x39c0c289df0c5a 0x173c5108215016a 0xc2848013099e) (w 0x366401387990f72 0x187c3198775145a 0x1e2417785bf0bc2 0x17b2057c001015e))) (q (q (w 0x2bc3d980030a12 0x86c0e941458002 0x2ecc26c8b39063e 0x61c13089571a0e) (w 0x181c2b485ee82e3 0x195c33782f51a1e 0x218c5b680c304b2 0x39a0c9c2ef030a)) (q (w 0x64c37c40b5816a 0x2bc3d981450272 0x43cc87b90f12 0x166411e8262815f) (w 0xe3c2b4879b0a7a 0x1a3434a867717ba 0x192073c69d0d32 0x2d543134065874e)))) (q (q (q (w 0x2ee411141458cba 0x6b412d879a8333 0x1dcc3038655043a 0x321c644862d109a) (w 0x7ec30180be8337 0x4045aa881701c2 0x32fa070c63b0cba 0xc344cd84bd0b22)) (q (w 0x1b743da81fd0f4a 0x4c044880d0a8e 0x3d411985b50f72 0x1ecc0ee8331058a) (w 0x9dc07a8115009a 0xcc40ee8233058a 0x13600086f90006 0x4c40d6c1e50425))) (q (q (w 0x266c4b881570072 0x29c20c809107d2 0x1e403987370162 0x9c40c8802102a6) (w 0x16fc245811b0dba 0x1be405780030026 0x368a058c5430002 0x169426985eb18a6)) (q (w 0x1e9c6ab88750252 0x3444bd823f193e 0x3fc66187bf01ae 0x2c43d981c905fe) (w 0x1be4026877504f2 0x1e643dc80030a12 0x13605783470002 0x13400180130085)))))))) (q (q (q (q (q (q (q (w 0xc0c01d84ea8087 0x126c36e807300f2 0x150c47881091636 0xc28485bf0916) (w 0x6bc10a80010df2 0x173c026801306d2 0xd1c0218775099e 0x1e2201dc0010006)) (q (w 0x4c01d80438292 0xf201dc001009a 0x26144d0831f04be 0x4a415b884f01be) (w 0x3fc0c281251c06 0x1ee42a182ab0df2 0x1dd42ea85090f66 0xec001804d0182))) (q (q (w 0x13400980430002 0x134014403d8002 0x277c0a281988053 0x1be407f81851c06) (w 0x10e3d987990f72 0xd14048826704a5 0x10a057c59103b2 0x1efc01d80030a12)) (q (w 0x40148775007a 0x199416582828087 0x2a9c2ba82630ce6 0x20343da85690f36) (w 0x1be43dc80550a86 0x10c37c80ff0f12 0xf43df80290eea 0x4001803b0f66)))) (q (q (q (w 0xd6465f4001809a 0xaea001c2010682 0xb14160861514ea 0x33f45b240038006) (w 0xe2da80028053 0x148a01dc2191519 0x4542da88350b76 0x4542c5403d9602)) (q (w 0x1360be81bc8087 0xf72058c2dd118d 0x10ba060c0f305f6 0x1e0a06bc4c90266) (w 0xd1427540df8686 0x46e2578a2c8213 0x49418e80d10c55 0x2b942c280f50c2a))) (q (q (w 0x31041f2839d0b32 0x10ac587806b00ce 0x1ad469641338002 0x175c35484df0436) (w 0x4cc33d84ab16ee 0x61426c84bd091a 0x1dec3b786f111e2 0x117400084370a26)) (q (w 0x17542f085430ee2 0x1bc68a84aa82a7 0x32454986370d36 0x178421b86ff048a) (w 0x42ea8c7b003e 0x1be26d84d9091a 0x2ce4352825f00f9 0x4cc21c867b0956))))) (q (q (q (q (w 0x136c246806f13be 0x1784000843709b2 0x1552037c01f0baa 0x124408e8773146e) (w 0x1bc28b84b709d2 0x1f600085d50026 0x1dcc45c8645095d 0x175403781850922)) (q (w 0x403e84b3086e 0x9ca037c54314fa 0x10ac51b83051802 0x1ba03ec4b70baa) (w 0x298c07b406f899e 0x310425540f7863a 0x28ec24186a7073a 0x1b6407b881701ea))) (q (q (w 0x136c587848d00da 0x4215843709b2 0x17543c7801f0bc2 0x2f6207bc7710a86) (w 0x4741a2833d0afe 0x1b64274807d069e 0x407b817f0306 0x1bc37985d50026)) (q (w 0x1be267877102a6 0x159c70383290c7d 0x16142cf859904aa 0x3de24d85430b7e) (w 0x159c26f85d71591 0xab45be8e070ef2 0x18c07b8615067a 0x126c24684bd161e)))) (q (q (q (w 0x1bc406988f109b2 0x1174289877b0ede 0x150c3b880130856 0x4ce03780010baa) (w 0xbe4620850f157d 0x159c2eb85990cf6 0xd5417282591c0e 0x123412283530246)) (q (w 0x10dc26c84db0936 0x54e00085d50bc2 0x1054274807d0a15 0x1b340a9817f06fa) (w 0x175400986ff18f6 0x28ec03a417d8002 0x3254334862d0cba 0xc8430a8585198a))) (q (q (w 0x19b203ac31d063e 0x48c3168259163e 0x1d452888e319e6 0x54c587806700d6) (w 0x6142ea80010856 0x1bc3b8817d02a7 0x29f42df861f0266 0x98a0bec4cf0a86)) (q (w 0x125c427867511a2 0xcf452882d9042a 0x3dc30a831d068a 0x12f4587806300da) (w 0x4c21584d909b6 0x1bc00085d50ee2 0x1e3c2df861f0266 0x3de2a1817d0de6)))))) (q (q (q (q (q (w 0x1dc25b8109069d 0x5fc0c184cf0db2 0x1bc0be86f301ee 0x42df861f0baa) (w 0x1bc1b340f78026 0xc52084c0f70002 0x5f64138b3706fe 0x6f65dc849b093e)) (q (w 0x406c84d909b6 0xe1c30940d988ba 0x36620e0c31d069a 0x9b44c9411b8236) (w 0x24c204833d03a7 0x4c59286110c1a 0x37603880dc83b3 0xcf40b5826d14f1))) (q (q (w 0x10bc06e84350c26 0x70408d80770612 0x133c06c817f0a2e 0x1bfc37881090e0e) (w 0x1dc40098001086e 0x3662a18a7d01ee 0xc740c584350c25 0x2ee40be877b0fc2)) (q (w 0x117409986d70f06 0x126c53e80f70ee2 0x1b403188f1091a 0x10ac26c84bd161e) (w 0x3642a181850002 0x3254002862c8213 0x16142cf80970692 0x10e4573831d0c26)))) (q (q (q (w 0x61426c84bd04f2 0xe8426f8978812f 0x3254413868f16ee 0x16142cc8cc507ca) (w 0x12f4246831d0c26 0xba41e484aa8237 0x1a9c35786690986 0x33cc091849704b2)) (q (w 0x421b8a5111c6 0x48e0c284d9091a 0x15a41ff868f12f1 0x23f42cc8827192a) (w 0x1f742e685851772 0xc7408d86110c26 0x42404b81530246 0x12f4587806700d6))) (q (q (w 0x10dc47884d9091a 0x1dc4000842b08ba 0x6142a18a7d01ee 0x62c21a40d981b2) (w 0x111c0d780ee8213 0x46e0098345067a 0x10d40d281510c25 0x1e5c5dc8a630406)) (q (w 0x1e4407b877100de 0x136c246876f0f1e 0x2c3c03686d900c6 0x421584d9097a) (w 0x1be06c86f30a86 0x17c3cb8bb902f9 0x12f4246849b00de 0x422e84d909b6))))) (q (q (q (q (w 0x1e4407b87710026 0x5ea02fc54301b2 0x184c128843504fe 0x205c041406f8f1e) (w 0x33457280f50096 0x1bc18e833d04da 0x5fc0c184cf0db2 0x3643b786f300be)) (q (w 0x17e009800101ee 0x19ec0878b0d1881 0x144c215843701da 0x2b12037c45d055e) (w 0x103c12681371136 0x10344c5839d026a 0x150c2158343022a 0x22ec02f80010baa))) (q (q (w 0x17e267805f0b7e 0x6c041c0810c11 0x3360c5809f023a 0x17a06cc5cd04c9) (w 0x181c0a140f78566 0x33c56241238ee6 0x1ea41bf88f50246 0x126c37a8001077e)) (q (w 0x4cc4cc817a8267 0xe7409a83b900ba 0x27dc12141438dfe 0x2fc45c8397019e) (w 0x734301803b0dfa 0x4344bd88170036 0x7d407a811302a3 0x9e400f83370286)))) (q (q (q (w 0x437886ff0e02 0x3dc2a1805f068e 0x5fc17280ac8287 0x1ea409984db0bd6) (w 0x2b60098337073a 0x2b40fa80f502a1 0x1bfc380801f1802 0x3dc0a186f104f2)) (q (w 0x17c1a380010856 0xee420640ad8a86 0x2b402f81170856 0x3b405240f78002) (w 0x16d416083bb021e 0x103c1df861506fe 0x10ac07b840d073a 0x4056805f0662))) (q (q (w 0xcdc1ae40a58a86 0x2b6009826b00b2 0xee467c80530c7d 0x17c05280d481ef) (w 0x45e0c783b6814b 0x17409a8337121d 0x1b0428641338772 0x44c274827301ba)) (q (w 0x3d440686d7021a 0x50e009800108c2 0x153417286291171 0x3b40428cb302b6) (w 0x634274801b023a 0x25ec0e5810d0226 0x3d42df84610286 0x17c05681330906))))))) (q (q (q (q (q (q (w 0x216000842b014a 0x16f424180c70409 0x227c272832b081e 0x1754270861914e2) (w 0x124a056c0130856 0x1b9c063c27101ba 0x295c00d80f5101a 0x300419b818d045a)) (q (w 0x21405680a50856 0x1b5a056c00100be 0x6c07a880d018e 0x30040c6822d14ae) (w 0x31e000842b066e 0xf2c07381cf0c61 0x34412184a7093e 0x180c01d80bf1172))) (q (q (w 0x203440b897b03f6 0x7c13c8001086e 0x3d40c68a56817f 0xd1c22e8a7d017e) (w 0xff43b88543014a 0x2b4063805f066e 0x21602f8085014a 0xe00980030581)) (q (w 0xa052c1b911c1 0x17c1988003822a 0x4c02f8149010a 0x1dcc172827280bf) (w 0x2bc25b80130aaa 0x1bcc63d86cd0042 0x8600085d50de2 0x216000842b17e5)))) (q (q (q (w 0x239436b830504e5 0x42ea876f18f6 0x1d421c40ad8026 0x2fe00f818513be) (w 0xbdc099c18317bd 0x2f6413983f10db2 0x2fc2ab88e5060a 0x1424000842b015a)) (q (w 0x4c04285d50ee2 0x4126805f14fa 0x205c04280ac817f 0x10b4241831d01ea) (w 0x12dc05f858f0762 0x17c00080210856 0x288410a80b48043 0x28b417787730b9e))) (q (q (w 0x1c1c38086f10de6 0x187c2848001086e 0x202a042c0130b7e 0x17340ff8005139e) (w 0x15ac12c806700d6 0xc7443180c3161e 0x1dbc3f082ef030a 0x2143b8842b0f06)) (q (w 0x8405e805f0002 0x6144ef8096800b 0x32404d406b803e 0x57a04bca5111a6) (w 0x16642b4878d0a8e 0x10b42d885850b1e 0x173c04b831d0ad6 0x187c000806b0f2e))))) (q (q (q (q (w 0x1ae28480bd0b7e 0x2143b8800500be 0xc1a002c02100be 0x32c441811d0af2) (w 0x138c2ea824d1786 0x162a180048043 0x216009861906c9 0x1b5c057899b04e5)) (q (w 0xe741da83c500da 0x31c0a184610906 0x17c002842b0de2 0x1262056c0130002) (w 0x138c5e183070196 0x159c2b486fd0a8e 0x13fc2258b1a816b 0x1bf42a385ff09c6))) (q (q (w 0x32b42b38569016a 0x2d600980010856 0x142c56281550a05 0x2a6c26c40bd8a8e) (w 0x199420188470ce6 0x349c2cc82410aba 0x2f205fc5690f36 0x1bf42a3830707ea)) (q (w 0x176c47a811d017e 0x142405a85b10b9a 0x2143838a7d068e 0x5d2042c00100be) (w 0x205c4bd831d0396 0x163c1d8848301ea 0x47205ac0010856 0x118427488c3010e)))) (q (q (q (w 0xb240678213061a 0x8ec01d802b0ee6 0x23942c28cc50b3e 0x419b83470c2a) (w 0xe4c64540878026 0x1184116801b01da 0x21c2ed811d17e6 0x453e842b012e)) (q (w 0x21e02f8509016a 0x19cc07d880d04c5 0x8ec01d827b04ea 0x15c42b485850b3e) (w 0x9e41a38cad0c2a 0x21201dc097063a 0x1405680b5010e 0x6a002c54300be))) (q (q (w 0x120c16383b5051a 0x472042c1dd021e 0x3b4562839309d2 0x6c2bf8c24810f) (w 0xd0443d83b517b2 0x10ac08780850906 0x21c009824d0baa 0x4002805f049a)) (q (w 0x21e00285bf1176 0x1032056c49509b5 0x17c21580870762 0x1c1a043c0050002) (w 0xcc401e40b5849e 0x16002805f010e 0xc5400d83930239 0x2fcc18484e908c2)))))) (q (q (q (q (q (w 0x4002805f0856 0x1ec13680a6807b 0x105c00d841b00e6 0x5840b6833d021a) (w 0xec4241858f1802 0xf42c7842d0026 0xf6000805f0856 0x11940ef83b50a91)) (q (w 0x118419d81af0522 0x10ac22180f300ee 0x163c54b40878026 0x3cc03b808708e2) (w 0xf4002805f0002 0xf60768cb2800b 0x2b1202fc1fb0055 0x133c00240878a16))) (q (q (w 0x2f634b8bdc800b 0x30e14d8dbd0539 0x308c18c84730515 0x172a063c4bb1052) (w 0x31c2458043022a 0x126c21b80130baa 0x31e26784ba8087 0x4c24d80430f02)) (q (w 0x37c26780028087 0x10dc02183730f06 0x3261578043894a 0x9e414d82e51051) (w 0x2440d640cb81b6 0x6c06e821f0072 0x55c304812f0262 0x167c040825502b6)))) (q (q (q (w 0x209c1fe84030e3a 0x1b94460818b12b6 0x117414d82e512ae 0x32c3ef80db04f2) (w 0x128c06487710086 0xe6009849b093a 0x3d451d801d1969 0x97c3048669024a)) (q (w 0x4c18f832104aa 0x1b94040818b0b3e 0xff420181810e3a 0x256c25e88271182) (w 0x32c3ef848b0072 0x126c22e80db030a 0x1dc4251849d086e 0x31a00ec0430192))) (q (q (w 0x1c1401cc49b0026 0x17c438e401d803a 0x175426788c111ca 0x31e00984e31bd6) (w 0x17c410988cd0239 0x138c6f5843b1bce 0x126c06340c98026 0x742638dd10a5e)) (q (w 0x954066401d8072 0x445d9859f0dca 0x4740838a990c4a 0x1f6c2c384cf09d2) (w 0x2b12008c3fd0f7a 0x53408385791682 0x173c5f9811d17b2 0xd1c00884cf09d2))))) (q (q (q (q (w 0xff43de85d50856 0x31c26340118026 0x19ec008852f1ba2 0x1eac3ef85e10936) (w 0x37ac0104011803a 0x1f46b6402189c6 0x4c52c84e9023a 0x374401084c680fb)) (q (w 0x10ac157807d0a5e 0x37fc572402194b2 0x1bc1ce8ac51966 0x4c1e4849b1882) (w 0x1f6c55d87d280df 0x1eac2f0806e80fb 0x2a4a037c3df14b2 0x220a05ec3c9017a))) (q (q (w 0x163c004811d13fa 0x2f418e8615010a 0x1174037807d0a12 0x175421587df0936) (w 0xf94010878114b2 0x61400883df07c2 0x1be00e87bd0e0a 0x14bc6e880c9098d)) (q (w 0xf94010878100de 0x1ef424d801107be 0x256c3824011803a 0x1be2008c011091a) (w 0xe4008401d830a 0x8610383568023 0x21c037cc750fa5 0x71c30985850b1e)))) (q (q (q (w 0x6142158bf3029a 0x1f626784e90e0a 0x14c2a682490049 0x1894043859519f2) (w 0x13a40fa8137081e 0x1ba029c251099e 0x44c54c814d1966 0x133c309858500a6)) (q (w 0x1c140c2807d038e 0x1f9c252861f0f7a 0x14e00883470936 0x4c037c4cf0efd) (w 0xd0c001407d8936 0x9c66e40038016 0x22e46cc831f04be 0xbbc3f08357169a))) (q (q (w 0xdc437c802784f2 0x1ee422484cf0006 0x1f4252801d0f32 0x1712001c01100a6) (w 0x11d4434401d883a 0x67c3f840858fe2 0x2141738cfd0b3e 0x1f545ff829d034e)) (q (w 0x36c29c87e30f5e 0xa2042c27913be 0xb9c67e859f04b2 0x214273880305da) (w 0x61402185390f5e 0x127400587dd0e0e 0x1f400187bf0946 0x2a02001c01100a6))))))))) (q (q (q (q (q (q (q (q (w 0x133c2e74011899a 0xcf404881368053 0x62c48a82d70426 0x1e400d40438026) (w 0x1e24252879680a7 0x216133899c80fb 0x4c24d806f00f9 0x4c2678ba280df)) (q (w 0xc01c806f0c36 0xc53087948073 0x16140a5406f8072 0x1e4039850c80fb) (w 0x1ce009818d1b72 0x209c1ff8dd10561 0x1eac3ef845d00e6 0x2d84372403d807a))) (q (q (w 0x1e54039803d010f 0x127c25387050006 0x1bc3f384a50f7a 0x2b9201ec49b0072) (w 0x63454c801b1ae6 0xf42678337045a 0x1bc3f384a50f7a 0xe01c80030f2a)) (q (w 0x8b409f403989b6 0x60c37284cf066e 0xf600987050072 0x1c143ca800311e1) (w 0x1184494403d807a 0x4c66880a10126 0x246009821280df 0x23da05ec01311fd)))) (q (q (q (w 0x4c18240c78026 0x32e00984468193 0x2882066c0131335 0x4c50b40df8026) (w 0x41e009833881f7 0xda2086c0131745 0x4c653410f8026 0x4de0098864822b)) (q (w 0xe2a09fc01305a1 0x4c16741438026 0x5460098c128293 0x24a20a9c0130679) (w 0x4c49c41558026 0x57e009877e82af 0x28a030c01300c1 0x4c27540a38026))) (q (q (w 0x5ae00984ba82c3 0x5da0b6c0130731 0x4c31041758026 0x5f600981c482ef) (w 0x17420c7c0130be5 0x4c022419f8026 0x3ae00980ea808b 0xa2a0d2c0130c45)) (q (w 0x4c06b41a78026 0xc4430e89088027 0x1e24445810c81af 0x6b626d8185099e) (w 0x298426781d90db1 0x2c0bf8183030a 0xf401c86170baa 0x5fc30d80fa8383))))) (q (q (q (q (w 0x12c0a9817481f7 0x29ca025c1b90366 0xe04211850719fa 0x12c220843d06fe) (w 0x20f43c682eb05e6 0x133c6da896d029e 0x3ec3c2878f0f2e 0x2c26d817f030a)) (q (w 0xc01e8485035a 0x186c00e404b8382 0x12c06d81ac81f7 0x12e01e84850006) (w 0x76206dc5e10565 0x36c3798517099e 0x5fc00585d50c2e 0x3ec2a286f281b7))) (q (q (w 0x1c1c4b686fd083a 0x12c5ed803901b6 0x11dc025c03d08ba 0x186c054414f807a) (w 0x2a6025803d0016 0x2d2c09a8c6f08ad 0x57c034818f096a 0x5fc0c184cf0db2)) (q (w 0x1a6215800b09b6 0x4d629c853f0f99 0x1e22034c8f100d1 0x1a447887970132) (w 0xf4001814f0152 0xe2025c1c10096 0xe6025803d01b6 0x1be42fd8b690de5)))) (q (q (q (w 0x1c1c0a786fd061e 0xf4001804b0072 0x1edc49987dc8007 0x302409880348073) (w 0xd8413581150122 0xdea01ac32f019a 0xc3ca87e71726 0x37f424b8562807b)) (q (w 0x32f440483cb01a2 0x12e07f84d31072 0x37f42718041131d 0x20241e5852f1ba2) (w 0x1eac26988390096 0xc3e480ff0fbe 0x9e43ed82b50396 0xc3e4878101fe))) (q (q (w 0x20e41e54069894e 0x3fc3b981031bfa 0x1e043ef87ab0133 0x129c00187c90e0a) (w 0x1a6382803d00d2 0xbcc07f82791b4d 0x1c143e487df0153 0x1a406dc0030f02)) (q (w 0x16446584069807a 0x63419881dd006a 0x31d402e807c806b 0xb1422a87d3029a) (w 0x2242dc85bb0a8e 0x122419881dd0466 0x1e5401e849b0006 0xf424f87db00d2)))))) (q (q (q (q (q (w 0x1f6c01e85e106e6 0x56c1f9871c80bb 0x239430a80cd0b1e 0x13a419b845b102a) (w 0x16cc06c4069831a 0x1a4230858f0c2a 0xcdc25e8781019e 0x122426a8795132e)) (q (w 0xc02e87db007a 0x1a41e987bc80d3 0x1a6382805d007a 0x1a603480db0079) (w 0xcc405780cd03f9 0x2262c7846080fb 0xcc40ee80351962 0xd626a87db097a))) (q (q (w 0x1ef414f80570fa5 0xc3ca8069006a 0xd602e87db007a 0x17625f84a70095) (w 0x136c3b981210789 0x14e400187c9074a 0x1f7c3d5805d0152 0x1e0429c80030f92)) (q (w 0x254382803d006a 0x1e0400187c901fe 0xf3a02ec0350e0a 0xf140c68d6100e6) (w 0x14e41d285090936 0xcc0164069897a 0xf340498061014e 0xf3c00780ed00f2)))) (q (q (q (w 0xb6274818d0662 0x1b940c1806909b5 0x1f2425e8509005a 0xf6c16140338006) (w 0x67c50783e700c3 0x118400780810036 0x3d42688d6b00de 0x21cc2748095005a)) (q (w 0x21c0c884890a12 0x122401987050006 0x1e5401a87050006 0x25ac3de402d80ba) (w 0xc3e4803d005a 0x20e4010402d8e0a 0x2edc07f81851772 0x7243f382ef08de))) (q (q (w 0xb40c287df0f56 0xc3e487050f02 0x23c41fb86348067 0x1eac4f383a5097e) (w 0x3fc3ed8d770fbe 0x1f24382802d0f02 0x9c0198003098e 0x1eac3c080330fb6)) (q (w 0x1c1401681850fbe 0x2054421814c8067 0x12f41a186110b6a 0xf66fe8124806b) (w 0x1ef424d803509b1 0x122426d81851266 0xd1c30f8033030a 0xc3e481c90fce))))) (q (q (q (q (w 0xce3ed8705005a 0x136425f84c10c69 0x10dc0c287df0f56 0x1f241d28509098e) (w 0xf201ac8f10006 0x20e41e283cb00ce 0xf61d28185176e 0xf2c24b8dfd19c1)) (q (w 0x6145db84c1197a 0x3f407c84d900bb 0x1eac01a8bb9007a 0x61400187c90fbe) (w 0x6fa01ac509098e 0x3d426f84bd08c6 0x24cc1fb40698686 0x1f2401980350f7a))) (q (q (w 0xb601687050006 0x15aa019c33f09e9 0x33201ac1dd1bea 0x16605e890900b2) (w 0x167c0e18587116d 0x12dc09f406f8b42 0xfc1c98418812b 0x171c03d81b10816)) (q (w 0xe9422f403f84da 0xd6c3e5407b8a72 0x1f7406b878e814f 0x209402c40bd8016) (w 0x17541d28a4681b3 0x3fc0d3876e81b7 0x1d7437980db01ea 0x3643cb8db5096e)))) (q (q (q (w 0x29c00580bd104a 0x1e2205ec003005a 0xfdc05e87bf01ae 0x2f6001802d014e) (w 0x1bfc0c28b2102d5 0x35e00587dd096e 0x166206cc0ff00f5 0x4dc2b38345184e)) (q (w 0x14e42ea8617103e 0x2f401684b701ae 0x184c0f0808e81b7 0x54c1398267010a) (w 0x62c27482a901be 0x5341f3845881bf 0x9b42058609023a 0x177406f807f008e))) (q (q (w 0x62c27481d90b66 0x23c0f08252808f 0x201c0488267010a 0x182c046818b02a6) (w 0xfc021408f8316 0x6c08c845b006e 0xde0a6818b157a 0xaa4021c0a1100d)) (q (w 0x7cc012822905ae 0xdc66185c1063a 0x11c047814d04e6 0x1b427486e70316) (w 0xf140e584bd00c6 0x1e0c07f898713ce 0x14e41d283470016 0xc05380bd01ae))))))) (q (q (q (q (q (q (w 0x5da050c02d01b6 0xfc16b40df89e6 0x456076810380f2 0x1b4373818b01be) (w 0x279c1e284bd00c6 0x35c29c83a5068e 0x36c00180a7017a 0x1f52036c0a1005a)) (q (w 0x11641cb84d900d2 0x149441d80ed0b76 0x614050806d01ea 0x29c05e80d70a72) (w 0x1d4406d802d0006 0x36c3834069817a 0x1ec254406980d2 0x29c1fb87bf0016))) (q (q (w 0x2aa036c003005a 0x383c03dc48708ee 0x1a43df806d01fe 0xc01680a707ee) (w 0xfdc18087be80db 0x1b40168003014e 0x186c02c406980d2 0xc016878b00db)) (q (w 0x6c0ed83d88143 0x3742c040bd90e6 0x2f206bc27100e6 0x35c05e407380e6) (w 0x146402c40bd90e6 0xaa206bc00b0f1e 0x534139812f045e 0x11c2ee807101ba)))) (q (q (q (w 0x23c01b404783b2 0xde2748abd01ba 0xae4048804305ad 0x99c136814d04e6) (w 0x10e2748025011e 0x11c01b85c10fda 0x1a42f0800b0006 0x22fc0514037805a)) (q (w 0x24c047812702a6 0xda038c2af0fda 0x1b64531807108c2 0xe9415a8d8f0396) (w 0x3fc0368db509d2 0x2c00182af04f2 0x28425e802d01ae 0xb40c6816c806f))) (q (q (w 0x363a038c4bd066e 0x53408140a3874a 0x3743b781db0b5e 0x5342e0845481b7) (w 0x36c60f808f0086 0x13a41a1800b008e 0x10e3b7887301ba 0x201c04881410109)) (q (w 0x1184049812702f2 0x1b6453180dd0086 0x1dbc1a188730146 0x178400580711b6a) (w 0x12f4016806901ae 0xb201bc0370142 0x3b401f404380da 0x11ac07a81a70a4a))))) (q (q (q (q (w 0x60c36c887301ba 0x23ec26c876f02fe 0x35c01b8043074a 0x9a01bc02d0142) (w 0x10e0c287c50f3a 0x2da2023c44f0a49 0x1f04038c2d70936 0x3b403c80a5007e)) (q (w 0x1b7c0c580dd008e 0xd1c2f088731322 0x1f0c021877705de 0xc03480370016) (w 0xbbc4344043805a 0x24e088801a808f 0x1c43e640a18a4a 0x3b403c80a5007e))) (q (q (w 0x1b8c0c580dd0142 0x11c3bd88731322 0x1e8c3eb8bb90d32 0xd1c2f0802d0016) (w 0xdc0c2806905de 0x11e02184c1097e 0xf407c80fd00b9 0x14e45dc839f1686)) (q (w 0x11c0c28069068e 0x9a01ec0370086 0x37408a4027830a 0x17840c588730142) (w 0xf426c404380d2 0x43201bc037030a 0xf601686f30c36 0x1bd4023cbb913d9)))) (q (q (q (w 0x2c6f9870100d2 0xb437d8167074a 0x1760018037086e 0x35a2038c3a513d9) (w 0x1bd403880798ade 0x59c034805d09a6 0x1c0421b84bd007a 0xc37d800b1be6)) (q (w 0x1bc202ec037005a 0x1b340218353063e 0xd5c24d8261040e 0x12fc37a85e1016a) (w 0xf417783470982 0xe0c2738701097a 0x59c26f80690062 0xdc001802d0df6))) (q (q (w 0x134c6b440a180ba 0xf402e80a10ad2 0xf60348037097a 0x27b202ecbb900e1) (w 0xe9402e84d300f2 0x1b437940718dea 0x1a2c1d5866680db 0x1c0437a807992f2)) (q (w 0x13542538d09074a 0x10dc0058df30dfe 0x1a400186fb007a 0x1112050c037005a) (w 0x9e434e86990202 0x13f437885510712 0x28402184df0062 0x1c0437a812d0d9a)))))) (q (q (q (q (q (w 0x129c24d8d09068e 0x1bfc03682ef09aa 0xc37d803d0016 0xde01b802d00d2) (w 0x1ecc4b684770f81 0xc2438069005a 0xdac3c4403d806e 0xdac3da404381f6)) (q (w 0xf401b802d0086 0x1b64b687b68087 0x28443c4888b00b1 0x1ec3ba405981fe) (w 0xc02c8a2f00f7 0xf4021806d0ad2 0xb40058069006e 0xdc01680031b1a))) (q (q (w 0x1e6402e84d8807b 0xd1c4998185073e 0x2c2f080390a72 0x1e64013807a8087) (w 0xe40218d9f0f72 0xddc2f0802d0016 0xc0348037007a 0x1f3420e8544804f)) (q (w 0xb400587b700da 0xe6034803d006e 0x1e2021c53900e1 0x10c26a8d09094e) (w 0x10e1d285390dea 0xfb46248cd713e1 0xe0425f84c10796 0x10842528d810fd2)))) (q (q (q (w 0x14e41d2839f0086 0x1a401e86f5068e 0xe400180270df6 0x40427e84448087) (w 0x1dd434e869904f2 0x68c05583890706 0xc4b6855109de 0x15a42738037005a)) (q (w 0xd1c298839f09be 0xf401c804300d2 0xc01386fb0dea 0x44410885248007) (w 0x2d5c4c140278a4a 0x904468859e805b 0xf1201bc0030a76 0xf61d4803980ce))) (q (q (w 0x2e82021c5bb1085 0x277c25e807514e2 0x142ea8bd309b2 0x150c04b831d003e) (w 0x2e4c5d040598006 0x10dc2958059030a 0xe202cc003000a 0xad40fd809b005e)) (q (w 0x25c17f80ff01a2 0x1643c187cb04f2 0xc5e98543000a 0x23c0a68094805f) (w 0x2af406e84e9015e 0x136424d86df097a 0x1e2c0c288f118f6 0xc9402881dd008a))))) (q (q (q (q (w 0x29f401780050baa 0xe600180010a86 0x38c1ce84690fa9 0x136c59580ad1882) (w 0x7740018bd30a86 0x15f403e8796808b 0x1f743e58045030a 0x421b802f0072)) (q (w 0x29f42df80050912 0x32ea017c0030a86 0x1ac3b4803b06fe 0x43e18777104e) (w 0x150c53e8bd3000a 0x136425e8bb90bc2 0xc26d849f0936 0x2f4c2a1804a8073))) (q (q (w 0x136c24f84d91772 0x118c6c740458006 0x77c047404b901a 0x1663e8827301ba) (w 0x12c36b80af019a 0x1dbc3bd818d09d2 0x401c8193008a 0x150c53e8bd30912)) (q (w 0x12f400285bf005e 0xc26d849b09b2 0x1f042b3824a8073 0x31c05f85e700fe) (w 0x134c01d8c590b9a 0x9e45e98543097a 0x3340c186df04e2 0x61400180050f16)))) (q (q (q (w 0x2341fe81168077 0x1f4413980e701ba 0x135424d84a7093e 0x2bc13880cd0076) (w 0x1ddc36f878b003e 0x421b80050f86 0xc2a18a7d17a6 0xee0c1818502fe)) (q (w 0x25c07f8c5900bd 0x58c0c2854304f2 0x13a402c40458006 0x1fc06280dc80b3) (w 0x4ec30a80c7024e 0x33402c84610b1e 0x1dec36b8337015e 0x12f426980450ede))) (q (q (w 0xc2a18a7d0002 0xec0c1818502fe 0x262022c02f0072 0x127c2538bd30152) (w 0x20aa02ec00309aa 0x33402c82730106 0x1dec36b8271015e 0x135424d805d0ede)) (q (w 0x29f4000803b008a 0x5fc001802f0a86 0xe601c8183030a 0x4741bf844f00c1) (w 0x13a41fe8769001e 0x143e1882703ba 0x1cc371403b8006 0x53422a40458f1e)))))))) (q (q (q (q (w 0x172c11981110b76 0x2054088814c80b3 0x11402c856b006a 0xd0c01d81930096) (w 0x16fc00284890002 0x17842a18a7d17a6 0x136425e8bb90072 0xc26d849f0936)) (q (w 0x2f4371403b805e 0x239406640458f1e 0xd0c11985b502fa 0x163c007801a80bb) (w 0x10b405d81110216 0x134c02e861f006a 0x178400085bf097a 0x205201ac34302fe))) (q (q (w 0x13a42b5808f029a 0x6c088883480bb 0x37402e84d1001e 0x21cc27480590db2) (w 0x77401a84d50936 0x12240008343008a 0x17842a185bf000a 0x61401c8003005e)) (q (w 0x1f72017c03b0306 0x10c0a6403580a2 0x213a01cc45b08a6 0x59421c82e50692) (w 0x7c2ea8b930f16 0x2f4c00287770f96 0xee001853b007a 0xe941d58c410159)))) (q (q (w 0xc26d8bd30a76 0x1424084898a8087 0x31ec36f8ded01ba 0xec2ea8d330f16) (w 0x136425e80430f96 0x142448001086e 0xbc29d8a7d0b7e 0x2e4c3c5403b8006)) (w 0xc00280438f96 0x8b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,983093),(2,1761401),(3,66527433515093),(5,2040039),(6,127008962437172),(7,981903480318443653),(8,1031446924644491461),(9,120406456541236),(10,119860593524871),(11,999887088072663092),(12,1153058958997176519),(13,9798992004),(14,17181909221),(15,57178296066053),(16,2150158270771006118245676798656544),(18,127555161342088),(19,1499268),(20,127008022986927),(21,3910998008641085620268),(22,633892399334489998594207571990),(23,6845538329),(24,68726255534148),(25,12282355862),(26,1035945570361876582),(27,56628540252207),(28,69823583623031897697271991),(29,68173277954073),(30,57181517062151),(31,64381683188585821029597317),(33,963887426567848000),(34,959334896122724405),(35,20771337627079052413309619990484762656),(37,468426593887526929),(38,1031422182813761588),(39,104465886683271),(41,80274080768134),(42,1040457422232625204),(43,127008962691255),(44,8523386672733385924791),(45,125354191388688),(46,343043011817923951534721540118302256406664),(50,57180443254791),(55,20771337627079958923193375028341653552),(59,14295408692),(66,788217905451991176),(67,1116971880478916633),(68,131407143477461),(69,2535603289866416042255731994935321),(71,8191336244715004690567),(72,12483674284),(73,100615448576132),(79,968391031698628741),(82,1031441422388101253),(83,136903559970902),(87,15503581329),(88,70126147101300737210228788),(91,15503646898),(92,126458535805143),(94,117110941868177),(96,125907034488884),(97,307041168638461093199873425428),(100,16980091054),(101,12685000756),(105,35737752207393),(106,1581108),(108,9335173954234936123417),(110,9799082121),(112,36264903317144942429319594838166905786671003009028),(114,10000425012),(116,117107988783156),(117,113810460418100),(119,6936754984621018587272),(120,117107988668468),(121,12953559092),(123,9150621001737286582324),(125,16711983297),(128,14647106643980540108804),(130,122609238278208),(131,117109935161396),(135,11678351412),(141,860275499489886260),(142,14631420108),(145,2535558723117901408832812187222036),(147,932340241360101512),(153,1677885457),(154,15436906601),(156,138552828133500),(158,1153060609539620950),(161,139104932519988),(162,119989651124392437494104068),(164,9445872513898734010420),(165,8781690635959162945719),(168,9187478466036428349572),(169,1564844),(170,990898032773046412),(171,12819341489),(176,990887585466425396),(177,68725651234869),(180,2535563673971142905784346373169176),(183,12013690932),(184,468430440702074897),(185,6567707491711840985140),(192,35735805788177),(202,6308765713),(203,17614096554156082120668584334258864148),(204,14610384314611341475872),(205,2427566482519965243454569172951012822176054964320278200324),(206,2535563675179957981884139044266001),(208,2150183033198864486649485104529412),(209,8389353559),(210,8560140531148065652900),(212,1044962122311278799),(213,1315079681447600132),(215,11611185204),(218,11074052148),(219,15369281588),(221,1012672734978306524923184807953),(222,292678228782958527143982140102397783343136),(225,11954053169647574483014),(232,32038674285319895036256262),(233,936843840987472014),(234,12282355879),(235,11745419399),(237,12282290311),(238,15503646887),(239,15503515783),(244,8560325178182092259462),(245,14647178713120188342281),(246,96768164659336),(247,127555161342116),(248,1044931881714614408),(249,127554490237064),(250,118211795796118),(251,127555161325704),(257,1393961289188113943185661045604056992588267545),(259,262470492037476332793661702193),(260,1393940871747597556782681573388002770836201476),(261,8117526766915979214900),(262,1026938370905677910),(263,139103053660244),(267,103366039732276),(272,7859236316688711581841),(281,127006546518194),(283,125906363514932),(291,1139536064412590180),(294,139103053717710),(299,292764215503224849),(301,980480550009685442547434135576),(307,11879702673),(308,119988322846223092274110468),(311,97867541938228),(314,247607957346947703477348016134),(322,12282388532),(323,12550823988),(327,125906699345972),(328,103366039601204),(330,846774597487591476),(337,16980353230),(338,103365100077108),(339,1499188),(341,16980090932),(344,9150233644883956514841),(347,3210111805282712813593),(350,1153060609606778932),(365,120411020501140),(368,124805576818740),(369,139101174472756),(376,15089999660526313381934),(378,68726725025851),(381,10000318516),(382,1139529467276443700),(388,14429610036),(389,9298118361792853803060),(397,1026939476591665204),(401,70126147123832480853164084),(402,139102516093015),(406,3911124121526621863942),(409,81922609545268),(410,9335178522163913654445),(438,67625804152854),(442,16979746868),(444,122106119953543011462660140),(445,1139547059529613432),(446,1139536064345800756),(458,1040449725517127830),(461,117110606028852),(469,57181517570127),(470,463918594066161671),(473,959348643239198744),(481,126451958226968),(488,534854476883333206077973389365),(491,1139547610963214440),(497,88859885128368867582066694),(503,1031441424602669108),(507,8322211925),(514,137999716352052),(515,959370085729984564),(521,6107619350),(522,1139528917520515124),(526,16712016101),(537,71637304380335269904613428),(545,117110941712436),(548,116556286443604),(552,16980287540),(560,14832804046),(563,47834259382294),(567,562985691509088288),(568,138001326964788),(571,16711983320),(572,14966907031),(611,16644882537),(613,14967038156),(622,118209782014004),(628,1794261),(633,1135007721545826428),(635,824255499839086727),(636,8560320682279046381620),(637,8597155632980245651604),(645,1031444175731146949),(651,9664208929),(653,7895855050620284878913),(654,68726389776469),(655,4464575992126815543303),(661,1139528365683712054),(675,15638257893),(677,118761685901447),(680,56631627538511),(684,11954053169646232191025),(685,66527634972742),(687,743162664973017148),(688,633897239760711477159113711638),(690,2150170652891555898194182166396972),(697,563007134804754509),(698,563007134804353069),(702,7896165809441477697569),(705,138554371571884),(710,1648378493358686254),(726,1044961022799544372),(737,127006345191574),(745,1153043561941565590),(747,59380608065615),(748,9150440845103512715384),(751,129757876101284),(753,558512880086581272),(762,136904567349461),(763,1031443076219510932),(767,127008962683013),(798,25389877416323669033009156),(811,3350821),(814,3252519),(820,1783483730447679532),(836,125358017388679),(838,3252549),(844,14942340130748496445506),(846,14610298737421724516418),(859,3837386693622905561120),(884,68726255263761),(900,139104932700348),(902,20771337592410081520240230993544724512),(911,7181320242),(913,76473745415907913985859652),(936,14831591449),(952,1491011),(973,68726456885296),(979,391843405828792327),(982,1116972980930379896),(984,468429891281559557),(1010,3837386685925652889616),(1015,1139548160517644476),(1030,1677901841),(1033,136904768676053),(1034,1130524467246309524),(1040,495453140528439366),(1042,141303955292224),(1043,32040039506532928642973762),(1049,141295566651456),(1052,5839118358),(1053,12282380438),(1065,262470492037476332793191841836),(1076,14905446628855973863456),(1078,68726255484988),(1081,14295687315),(1097,6979690533),(1100,126459139006569),(1105,1026920778719633462),(1120,16980336855),(1143,1026920778988101686),(1144,6174547993),(1161,6174220305),(1184,8389304352),(1185,68725181521945),(1192,68725651431484),(1206,8389435477),(1214,6174547985),(1215,972894631594008597),(1219,391851654179504153),(1224,35738154639377),(1232,292764215503224854),(1236,4058752127208035762198),(1247,468430992873758767),(1254,148380394030805228115620728096892842852358),(1261,5704884256),(1263,30238717452295),(1267,56631157776406),(1272,56630687973398),(1273,1044962122310688903),(1278,113263389139078),(1284,68726389776452),(1286,391851654649405465),(1292,68726255444053),(1306,140754200223957),(1307,16778911919),(1315,77380476295804113891409942),(1324,1117015317564457080),(1328,16980304065),(1339,8191322747111268819079),(1342,876648),(1347,37782916774043436552929324),(1353,14905446628856108064800),(1356,1117010915222388856),(1364,68725651152941),(1365,56630687506451),(1384,25389988159855548839403526),(1395,35737819275296),(1396,1139547059999326328),(1401,8412688192243149996164),(1403,7674566190327542120583),(1404,68916815471344631917691028),(1405,9445804950009457393862),(1429,5839118368),(1431,309517049860865112452306141250),(1434,57179168251921),(1440,130307430326404),(1443,468430992672677920),(1456,6308438033),(1462,15053106172380370714656),(1467,6913015887),(1478,262471399027029487939349921824),(1497,60480119382033),(1498,59380540940324),(1499,68725584355360),(1500,8389238816),(1501,563000535318634528),(1509,35735805804564),(1513,991299),(1525,999917878962176135),(1529,1040453574143393927),(1530,468430990793498671),(1536,999917328870793351),(1544,138554371571901),(1553,16980582616),(1569,563017030610559046),(1573,119860593524760),(1580,563000534513369133),(1600,15906668685),(1624,1071978769857044646),(1625,8449599695888791535749),(1630,14610298740171107565634),(1634,7382827053),(1637,1463728156904374316),(1644,6912925764),(1651,116005389656086),(1666,56631157776409),(1667,59380607754257),(1675,468429893161033760),(1678,9445201396731224711193),(1698,122601385541654),(1706,9150611947251850453074),(1710,9150233647633809580097),(1712,1116971880478351369),(1715,138554371514557),(1718,9150233644884225228865),(1720,1139547610224754860),(1727,1126021966526398639),(1735,57179302469649),(1759,123315045764143296235012162),(1762,140754468593854),(1793,17593863946245),(1794,32040039520043727525085250),(1795,139104060407996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722149 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf1413c81210185 0xe943c18a0d17ea 0xc29d8045064a 0xc9405e8796808b) (w 0x6142be80450086 0x29f400280010076 0xee001802f0a76 0x20842d585e504e9)) (q (w 0x161c5bb85d7198a 0x136c24f88270742 0xf453e8bb909b2 0x9a2021c0030a76) (w 0x58c62c86690056 0xa5c13a402b84f2 0x80c44981230412 0x7c01584a7093e))) (q (q (w 0x2f43bb8279006e 0x6140c1878b0dbe 0x29f43ce803d0086 0xdb2015c0030a76) (w 0x7ac0458199023e 0x2f4c68283c5097e 0xac1d280030a76 0x29f400080050076)) (q (w 0xae001802f0a76 0xbe309808900b9 0xe400d83e715ed 0x7c07040378102) (w 0x122437980590de2 0x2ee465e86ff0b7e 0x136424d87010dea 0x1bec2f1854309b6)))) (q (q (q (w 0xc0008437000a 0x33c40a40398056 0x187c0cb831d0c22 0xe41a382ef1526) (w 0x12f425f849b0d32 0x2ee426c8b2b09b6 0x1c0437a85bf0912 0x421b85e3064a)) (q (w 0xac00180050df6 0x15bc12d85a08073 0x134c65e816318b2 0x19340c480650336) (w 0x1bd413c801f01c2 0x52c23c8cb0803f 0x16e42b485990b0a 0x15c11985c30dfa))) (q (q (w 0xcdc00f86f103ba 0x421b85e30e02 0xc2a180050df6 0xac37980390dfe) (w 0x10dc1e88168803f 0xdc08e403b85de 0xbc2688461001e 0xd0c0ee887301ba)) (q (w 0x187c274803b0de2 0x5fc00f83470a2e 0x1c042df84890072 0x421b85e3064a) (w 0xc2a180050df6 0xde2007c02b0dfe 0x1a344df85590aea 0x1a7434c806f0342))))) (q (q (q (q (w 0x74200fc3c50046 0x27428a80490fca 0x168c1b685891552 0x310c0b185990b42) (w 0x7c253856f1772 0xeac1d28cd9078a 0x1bec2f181a3001e 0xac37a85430e02)) (q (w 0xc0008005086e 0x3e0ea82be8007 0x1f0a00fcbf30035 0x143bb4023800a) (w 0xbe00287ca8057 0xf8a01bc0050f15 0x143e240398cba 0xf629587828077))) (q (q (w 0x6a021c0050f81 0x142c65980111802 0x129c6df40458856 0xcb41fe80148093) (w 0x10424d84b90962 0x14616d850a802b 0x15e00182ab0fdd 0xa1441d83ef09e5)) (q (w 0x347202cc03d0006 0xd1c2df861f0a6e 0x25fa02ec707005e 0x304447881250866) (w 0x177c2d683f10912 0x17401a84e30a8e 0x11740c285bf036e 0xc383802f01fe)))) (q (q (q (w 0xbe017845d00b2 0xd60ef89f303e1 0xbc3cb81b70885 0xbe00184510006) (w 0x6a02cc00308a1 0x137411b83ef01d2 0xa5202ec003050a 0x1dc15582fd0b76)) (q (w 0x11420a405f8006 0x101c46084b700ee 0x4400f40458006 0x1f9a008c42b072e) (w 0x11200fc02f0bea 0xaac00f8003036e 0x17a00fc003003e 0x7c2448003036e))) (q (q (w 0xc2a017c02f0fce 0xa3c11b81a503b6 0xc20e81b7050a 0x72c03181f2808b) (w 0x14e41d28987078a 0x10740db800b0fba 0x29c02287830006 0x11440178707003e)) (q (w 0x359c281401f8006 0x7c2f085470bbe 0x652017c003036e 0xe943f28187008e) (w 0x11638082af0ee2 0x160c208818b03a5 0x163c57d86cd0352 0x5c427185470bbe)))))) (q (q (q (q (q (w 0x150c30f80450dfe 0x13a42fb8c4b09a2 0x10dc273834700ee 0x122400f81b70bc2) (w 0xc38280050df6 0x11422186f2808b 0x332a022c003036e 0x16242b881c305d2)) (q (w 0x2ecc683819d06a2 0x3514016404784c2 0x101c008402d874a 0x9ba008c02f0b5a) (w 0x4ca02fc16f01d2 0xc59a880d15a2 0x138c2a3801080c3 0x23c40de84d88023))) (q (q (w 0x150c1578771030a 0x110a032c0030076 0xff402840698006 0x127c244845b104e) (w 0x19426c8bb90936 0x1a401b818511e2 0xabc3b8803b00ee 0xc00f8045036e)) (q (w 0x1a641788868806f 0x10a438f846716da 0x380c3d3863d0502 0x2f2c5738bb90252) (w 0x104c1578771030a 0x1582028c00301fe 0x1e3c27185470b1e 0x17dc08e8d1d020a)))) (q (q (q (w 0x178430f807705b6 0x11424480ff003e 0x150c034800308ba 0x7c0db843700a2) (w 0xde0018045006e 0x1342e9818b0561 0x7d41ce80190b6a 0x187c02280f5099e)) (q (w 0x1dc00f85e1068e 0x660018037098e 0x2a64046811b02f5 0x2cc3d684cf0316) (w 0x19c6b0863d014a 0x4a40928e0300c6 0x641578771086e 0xc01b8045030a))) (q (q (w 0xc0db80108033 0x1a43ca40118032 0xdc0db80110033 0x4601b87c90006) (w 0xb6263802d0fb5 0x101c11380350f59 0xbc2d683f10b06 0x138c2a385df0bfe)) (q (w 0x17841a3861f005a 0x4407f81b7003e 0x460018037008a 0x62016c00300bd) (w 0xc01b81b70022 0x666b081288023 0xeca017c05d0de1 0x8dc1a182c503b6))))) (q (q (q (q (w 0x17a201ac0030de2 0x16a44a88403139a 0x27c402089a906da 0xb941d989e7074a) (w 0x8dc07a86ff0786 0x1bc401a800d051e 0xbc37d86f5003e 0xaa017c0110006)) (q (w 0x28dc0b0402b8022 0x126c02588150dae 0xb6c08e88f109b2 0x1dbc06980770bee) (w 0x150c00181b700d2 0xbc015845d0912 0x55c027402b8022 0xbe0ed81ef03e6))) (q (q (w 0xac0018077046d 0x13da01ac7050057 0x14bc15885d902ae 0x1f243d683a5005e) (w 0x174147802d07de 0x343ed8285036e 0xd401580110f02 0x4623b800d8006)) (q (w 0xb841c88c110a01 0xc00f85e109f2 0x1074008832300ee 0x36001800d036e) (w 0x4602482f106ad 0x3400fc0010e09 0xb600680008057 0x472017c0b10549)))) (q (q (q (w 0x23040a9810f1afe 0x15e426780030baa 0x1f2424d8e070af6 0xaac00687bd07ee) (w 0xac47880030fce 0x55201ac02d0f2a 0x2ba407b80870102 0x152c23f84bd14b2)) (q (w 0x122c060811317d6 0x1543de83f70f92 0xb8c10b85bb001a 0xd400181b70fce) (w 0x35201ac02d0056 0x1063ca80378006 0xd400687bd1286 0x1be2015c02b005a))) (q (q (w 0x34017402d801a 0x1074155802f8006 0xac0018707036e 0xba016c02d1282) (w 0xbe00181b7083a 0x99c18480dd03ed 0xbc2e480cb090e 0xc00681b7083a)) (q (w 0xac0168517006b 0xb407d86f2805b 0xfdc053402d8056 0xd44c886dc808b) (w 0xb4006802f05ca 0x2644373404d8056 0xbc15582e5006a 0xac01689430006))))))) (q (q (q (q (q (q (w 0x3ec3c4404d809a 0xd436c400d801a 0xbc07984db0306 0x16fc41984a50006) (w 0xac026801d001a 0xc10b400d805a 0xae001826e803b 0xa92016c0030521)) (q (w 0xc03b402f8006 0x13600180f0806b 0x6aa027c00302dd 0xc14240558006) (w 0x17e001828680bb 0xaf2032c0030555 0xc06540678006 0x1b6001830880d7))) (q (q (w 0x3ca037c0030635 0xc31e40718006 0x1d6001810680e7 0xdd203bc003021d) (w 0xc1be40798006 0x1f6001814280f7 0x2a1a03fc0030291 0xc1cd40818006)) (q (w 0x21e00181728107 0x1052044c0030809 0xc199408b8006 0x25600180e4811b) (w 0xbea00bc003002d 0xc0b040978006 0x26e00184708133 0xa9a04ec0030369)))) (q (q (q (w 0xc0d740a18006 0x296001820a8147 0x46a054c00301d5 0xc00940ab8006) (w 0x4e038802c8007 0x1c609c804506f5 0x1c2056c0010f79 0x27401540b18002)) (q (w 0x27401740b3809a 0x2d205dc01b016b 0x2ea05ac01b009a 0x27400d40bb812e) (w 0x4e01a8012817b 0x1e22041c0830169 0x16438340b592da 0x1e541928796817f))) (q (q (w 0xf601e87808183 0x4c04e85bb15e5 0x12240068069006a 0x1a6051802e8027) (w 0x343e982470fa9 0x9613380248187 0x1d443980930065 0x1f22019c05d0166)) (q (w 0x14d401c4075827a 0xe9402387e48073 0x10dc3e785091132 0x10c00280c30002) (w 0x30c028800d0fa6 0x10c0008005086e 0x10e00687d30ef2 0x7a023c0050df5))))) (q (q (q (q (w 0x3814478401f817e 0x6145a38d1709b2 0x1dc401d853309be 0x1ec40398bca8127) (w 0xeb407f83a51556 0x10dc049845d007a 0x7c02185330ee2 0x1643f340738002)) (q (w 0x276c5c6405980e6 0x2ddc049c18511e2 0x16405680b389be 0x1f7c00f80430ee2) (w 0x62c03d405980e6 0xe946c786e5001a 0x16422e837b0a6a 0x10c00f80730fce))) (q (q (w 0x1660238704803f 0x15cc4788b2f09b1 0x137c3b88185168e 0x14cc02c803b003e) (w 0x164c03b403b8086 0x184c00d809f007e 0x3740c580ab14ee 0xfe03684cf006a)) (q (w 0x250c30f80ad1ada 0x7c2f083470ad2 0x10c01d85350f92 0x6ec429403b80b2) (w 0x159202cc49f0092 0x2ee402c84d71776 0x137c23786b7168e 0x156c3f281870a66)))) (q (q (q (w 0x7c3b88533074a 0x81a039c0430076 0x15440d1879b05ea 0x137c3b885730ad2) (w 0x10c299803b003e 0x142039c0730efa 0x662003c533000e 0x61428f83a50072)) (q (w 0x1cc003877d0ee2 0x1e01d8043003e 0x20e438640398e0a 0x73426f8bb70ae6) (w 0x11bc29a83a5130e 0x10c3b8801f0fbe 0x1c3c0803901fe 0x1e01c81850076))) (q (q (w 0x3e02e8341001d 0x7e04b806b005d 0x7a013c027000d 0x3c0138009013a) (w 0x95c02c4007800e 0x25f45dc8b2b08de 0x3e38086cd0a2e 0x26403b812708c1)) (q (w 0x3c05780dd0316 0x1c1c002848900de 0xd400386ff064a 0x262007c00d0002) (w 0x1dc4007401f815e 0x3ba007c6f1008e 0x2bc03b806b0146 0x18436f818b01ba)))))) (q (q (q (q (q (w 0x12240c2806f13be 0x1c0118001086e 0x1ddc0068005041a 0x8e00780050ee2) (w 0x1af4334858d1989 0x2684701831f028a 0x29f44ef8b2b056e 0x1c2a180ff030a)) (q (w 0x8c00084370ee2 0x81c3cd4027801e 0x6140d18b2b1772 0x8c3b888ef05ea) (w 0xf43bc877d001e 0x3401388a3000a 0x27f2011c705001f 0x564004815d072a))) (q (q (w 0x1946408b4107e2 0x1ec25b808b00ae 0x10ac00387db0baa 0x3400787c9006a) (w 0x187c01f8d5c8013 0x1f4c1a380090fce 0x26006800f0f92 0x1dc08e82a30669)) (q (w 0x24c01488c107fa 0x25b43f385d500ca 0x1f4c3ef8771068e 0x112401187c90fb6) (w 0x34003800f0012 0xd400f80188013 0x3fc00387db0ea2 0x240078781030a)))) (q (q (q (w 0x286405840198046 0x2400c844908ba 0x34003800f0fa6 0x2401980008013) (w 0x3c05b87da801f 0x1e003800900ba 0x2600680691ae1 0x28dc307824d07ad)) (q (w 0x3e30b85d5068a 0x32403f844d0011 0x17546118617001e 0x2c37f8531001f) (w 0x6600680070dfa 0x13ec57980a915f1 0x9e51b84608047 0x16ec02f809108b2))) (q (q (w 0x26c017802d0146 0x22401380a48053 0xa4172806b0abe 0x137c013c03106fe) (w 0x1bf400586ff0a62 0x1c37c80190e0e 0x6637c8035001a 0x1c1c1c280650e45)) (q (w 0x1c00586ff0a62 0x92016c00d0dfa 0x274048801b03ae 0x9602f804f0146) (w 0x7dc0eb82250121 0x9401781e903e6 0x96005808700be 0x1bf400c851d0059))))) (q (q (q (q (w 0x34003800b0dfe 0x4610380108033 0x2e4409842b0045 0x8e006800b090a) (w 0x8c02684cf02a1 0x8941338090805b 0xac01781ed00be 0x23c00b801a8057)) (q (w 0xac04e80030316 0xf1403184d9097a 0x1b9c4c381cb030a 0x4d43ee83a51b1e) (w 0x1e0c01680a70016 0xd40068019000e 0x1c0058135001e 0x18c0554003801a))) (q (q (w 0x6040958dc50dba 0x240a3820f019e 0x640c2806500ce 0x1c3df86170baa) (w 0x1a2401440038006 0x62c01a80830442 0xb4003400f801a 0x1f04007851a802f)) (q (w 0x2ddc103401b801a 0x21b41ab849f08de 0x137c2b9801b05ca 0x1dc43e087c50f86) (w 0xc0058135030a 0x3400b80070032 0xac04780bc802f 0x72c02d86e100c6)))) (q (q (q (w 0x261c6c783c5097a 0x1f341d284d909d2 0x6e006800b026a 0x614237801111e1) (w 0x15cc4c381cd14fa 0x4d43b884df074a 0x2edc41c80070016 0x640c2800301fe)) (q (w 0xb940104011801a 0x1b8c478800f094e 0x6c37480110fae 0x20e43b880070016) (w 0x5c07f846f176e 0xd400c81850006 0x14c401a8026801f 0x3c3bc877b09be))) (q (q (w 0x3400180070016 0x1ed437486dc801f 0x29dc0294017801a 0x62c06e8345010a) (w 0x1ba424d86dd0132 0xc267806d11e2 0x1ed400887b30032 0x1dd4003800b0f6e)) (q (w 0x29da00dc00d001e 0x133c0c580dd0156 0x1edc00887b3002e 0x23404a87750016) (w 0x1ed400380030036 0x3002001c00d001e 0x28c265801d0b76 0x35c438480bb0546)))))))) (q (q (q (q (w 0x1754032807900ce 0x3e00680070c2e 0x1f743ea87e30165 0x2c007800d07ee) (w 0xc02280190ee2 0xc00c8943000e 0x1e02080038142 0x1241c4865700a9)) (q (w 0x15a42a88a09176a 0x1bcc0258b60801f 0x3c3c7801f0db2 0x1dc401a80810936) (w 0x16643cd8575047a 0x1e343c885690a86 0x3400180050f16 0x2b4001878b0182))) (q (q (w 0x2b40028013000a 0x160568033000e 0x1f4c4b68a610fcd 0xc21b80010f2a) (w 0x3552003c00d000a 0x10dc00084a50842 0x1f24038800d000a 0x1421b8001000e)) (q (w 0x1d406c86f28003 0x16fc4128797146a 0xc000800b0f1e 0xd40118000800b) (w 0x1e3c6738458800f 0x3e00180010016 0x37401285c1148d 0x13c22b89130db2)))) (q (q (q (w 0x126c04385b50b76 0x1a7408086f3001e 0xc41bf83830712 0x1e2c1d285510346) (w 0x1e443c28035000e 0x2c3c7853109be 0x43b780050f1a 0x52002c00d0006)) (q (w 0x19c00480bb019e 0x43c8806500f2 0x20943cb80030baa 0x1e34002878912da) (w 0x1600680030002 0x1f401980b50f2d 0xc000878d000a 0x37001a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h44 h48 h56 h58 h59 h64 h76 h78 h79 h92 h100 h112 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722149 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),(R u37 Z1970 37),(R u127 Z3245 127)⟩,⟨(R u78 Z288 78),(R u57 Z1251 57),(R Z2221 u123 123),Z3603⟩,⟨Z528,(R u78 Z1532 78),(R Z2589 u122 122),(R Z3934 u76 76)⟩,⟨Z794,(R u36 Z1723 36),(R Z2802 u120 120),Z4062⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R u57 Z2067 57),Z3317⟩,⟨Z382,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2335,Z3668⟩,⟨Z576,Z1558,Z2636,Z3996⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1771 36),(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4088⟩⟩,⟨⟨Z88,(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3420⟩,⟨(R u65 Z440 65),(R (R Z1390 u92 92) u123 123),(R u48 Z2387 48),Z3824⟩,⟨(R u78 Z706 78),(R u127 Z1597 127),(R u36 Z2661 36),(R Z4019 u20 20)⟩,⟨Z929,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),Z3095,Z4125⟩⟩,⟨⟨Z139,(R u56 Z1202 56),Z2183,Z3505⟩,⟨(R Z481 u14 14),(R u85 Z1493 85),Z2511,Z3910⟩,⟨(R u79 Z756 79),(R Z1653 u92 92),(R u101 (R u85 Z2742 85) 101),Z4040⟩,⟨Z980,(R u37 Z1910 37),Z3158,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1065 85),(R u101 Z1987 101),(R u127 Z3252 127)⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3613⟩,⟨(R Z538 u15 15),(R u78 Z1538 78),Z2594,(R Z3981 u20 20)⟩,⟨(R (R Z798 u14 14) u15 15),(R u36 Z1728 36),(R u56 Z2813 56),Z4068⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1107 85),(R u57 Z2080 57),Z3322⟩,⟨Z401,(R (R Z1338 u92 92) u122 122),Z2346,Z3746⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1582 79),(R Z2644 u123 123),Z4002⟩,⟨Z903,(R u36 Z1775 36),(R u57 Z2926 57),Z4093⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),Z2152,Z3443⟩,⟨(R u65 Z447 65),Z1447,(R u127 (R u79 Z2424 79) 127),Z3868⟩,⟨(R u78 Z714 78),Z1608,Z2682,(R Z4024 u20 20)⟩,⟨Z934,(R u37 Z1873 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4130⟩⟩,⟨⟨Z152,Z1216,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521⟩,⟨Z495,Z1504,Z2547,(R Z3920 u76 76)⟩,⟨(R u79 Z763 79),(R Z1657 u92 92),(R u56 Z2764 56),Z4045⟩,⟨Z988,(R u101 Z1933 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z988⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1073 85),(R u101 Z1997 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u79 Z334 79),Z1282,(R u37 Z2291 37),Z3641⟩,⟨(R u79 Z555 79),(R u78 Z1542 78),(R (R Z2615 u59 59) u179 179),Z3985⟩,⟨(R u78 Z817 78),Z1755,(R u127 Z2850 127),Z4073⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R u121 Z2102 121),Z3327⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3756⟩,⟨(R u79 (R u78 Z647 78) 79),(R u127 Z1586 127),(R u56 Z2648 56),Z4007⟩,⟨Z921,Z1808,(R u121 Z2939 121),Z4100⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),Z2161,Z3489⟩,⟨Z462,(R u21 Z1461 21),(R u127 (R u79 Z2428 79) 127),Z3899⟩,⟨(R u78 Z718 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2698 u100 100) u120 120),(R Z4029 u20 20)⟩,⟨(R Z957 u20 20),(R u101 Z1891 101),(R u57 Z3112 57),Z4143⟩⟩,⟨⟨Z173,Z1225,Z2201,Z3545⟩,⟨Z505,Z1515,(R (R Z2563 u58 58) u178 178),(R Z3924 u76 76)⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1672 1) 37),(R u56 Z2768 56),Z4051⟩,⟨Z1038,(R u101 Z1937 101),Z3199,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R (R (R Z2058 u100 100) u112 112) u120 120),(R u127 Z3294 127)⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3661⟩,⟨(R Z562 u76 76),(R u78 Z1546 78),Z2626,Z3990⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4081⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),Z2135,Z3412⟩,⟨(R u1 Z420 1),Z1379,(R u78 Z2375 78),Z3817⟩,⟨(R u78 Z702 78),(R u79 Z1591 79),(R u56 (R u36 Z2653 36) 56),Z4013⟩,⟨Z925,(R Z1814 u100 100),(R u121 Z2943 121),Z4118⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1191 56),(R Z2168 u122 122),Z3498⟩,⟨Z474,(R u85 Z1482 85),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3903⟩,⟨(R u78 Z722 78),Z1634,(R u37 (R u21 Z2716 21) 37),Z4035⟩,⟨Z969,(R u101 Z1896 101),(R u121 Z3138 121),Z4149⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1239 57),Z2214,Z3551⟩,⟨Z516,(R Z1525 u14 14),Z2580,(R Z3929 u76 76)⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1698 65) 101),Z2796,Z4057⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R Z3209 u122 122),(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1061 85),(R u37 Z1972 37),(R u127 Z3246 127)⟩,⟨(R u78 Z290 78),Z1256,(R Z2222 u123 123),Z3608⟩,⟨Z532,Z1533,(R Z2591 u122 122),(R Z3935 u76 76)⟩,⟨(R u48 Z795 48),(R u36 Z1724 36),(R Z2803 u120 120),Z4063⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1103 85),(R u57 Z2070 57),Z3318⟩,⟨Z392,Z1322,(R u48 Z2340 48),Z3670⟩,⟨(R (R Z586 u28 28) u140 140),(R (R Z1577 u15 15) u63 63),Z2639,Z3997⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1772 36),(R u57 Z2923 57),Z4089⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),Z2145,Z3424⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),(R (R Z2408 u15 15) u63 63),Z3825⟩,⟨(R u78 Z707 78),(R u127 (R u79 Z1598 79) 127),(R u56 (R u36 Z2664 36) 56),(R Z4020 u20 20)⟩,⟨Z930,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z3099 u122 122) u123 123),Z4126⟩⟩,⟨⟨Z141,(R Z1203 u20 20),Z2188,Z3506⟩,⟨(R Z484 u14 14),Z1496,(R u121 Z2516 121),Z3911⟩,⟨(R u79 Z757 79),(R Z1654 u92 92),(R u101 (R u85 Z2745 85) 101),Z4042⟩,⟨Z982,(R u37 Z1911 37),Z3167,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),(R u101 Z1988 101),(R u127 Z3257 127)⟩,⟨Z300,(R u121 Z1274 121),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3632⟩,⟨(R u79 Z550 79),Z1539,Z2607,(R Z3982 u20 20)⟩,⟨(R u79 (R u78 Z805 78) 79),Z1729,(R u56 Z2816 56),Z4069⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1108 85),(R u121 Z2093 121),Z3323⟩,⟨Z402,(R Z1339 u122 122),(R Z2354 u14 14),Z3747⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u127 Z1583 127),(R Z2645 u123 123),Z4003⟩,⟨(R Z904 u20 20),Z1782,(R u57 Z2927 57),Z4097⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),Z2154,Z3449⟩,⟨(R u65 Z449 65),(R u21 Z1449 21),(R u127 Z2425 127),Z3871⟩,⟨(R u78 Z715 78),Z1609,Z2688,(R Z4026 u20 20)⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R (R Z3104 u92 92) u122 122),Z4131⟩⟩,⟨⟨(R u36 Z156 36),Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3522⟩,⟨(R u78 Z502 78),Z1507,Z2551,(R Z3921 u76 76)⟩,⟨(R u79 Z764 79),(R Z1658 u92 92),(R u56 Z2765 56),Z4047⟩,⟨Z1019,(R u101 Z1934 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u79 Z335 79),Z1288,(R u101 Z2304 101),Z3644⟩,⟨(R u79 Z556 79),(R u78 Z1543 78),(R (R Z2616 u59 59) u179 179),Z3986⟩,⟨Z830,Z1756,(R u127 Z2852 127),Z4074⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R u121 Z2106 121),Z3328⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2372,Z3773⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1587 79),Z2649,Z4008⟩,⟨Z922,Z1809,(R u121 Z2940 121),Z4114⟩⟩,⟨⟨(R u65 Z118 65),Z1180,(R Z2164 u122 122),Z3491⟩,⟨Z463,(R u85 Z1475 85),(R u48 Z2439 48),(R Z3900 u20 20)⟩,⟨(R u78 Z719 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2699 u100 100) u120 120),(R Z4031 u20 20)⟩,⟨(R Z959 u20 20),(R u101 Z1892 101),(R Z3129 u63 63),Z4145⟩⟩,⟨⟨Z179,(R Z1230 u120 120),Z2203,Z3546⟩,⟨(R Z509 u76 76),Z1518,(R (R Z2565 u58 58) u178 178),(R Z3925 u76 76)⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1677 1) 37),Z2770,Z4052⟩,⟨(R Z1039 u92 92),(R u101 Z1938 101),(R Z3205 u122 122),(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1080 21),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u127 Z3297 127)⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3663⟩,⟨Z566,Z1548,Z2627,Z3991⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3415⟩,⟨(R Z429 u137 137),Z1381,(R Z2376 u112 112),Z3820⟩,⟨(R u78 Z703 78),(R u127 Z1592 127),(R u36 Z2655 36),Z4014⟩,⟨Z926,(R Z1815 u100 100),(R u121 Z2944 121),Z4119⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1192 56),(R Z2169 u122 122),Z3500⟩,⟨Z475,(R u85 Z1484 85),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3905⟩,⟨(R u78 Z723 78),Z1635,(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨Z970,(R u101 Z1898 101),(R u127 (R u121 Z3143 121) 127),Z4151⟩⟩,⟨⟨Z285,(R u57 Z1242 57),(R Z2217 u123 123),Z3559⟩,⟨Z520,Z1527,Z2583,(R Z3930 u76 76)⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1703 65) 101),Z2797,Z4058⟩,⟨(R u21 Z1046 21),Z1957,(R Z3210 u122 122),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1062 85),(R u101 Z1985 101),(R u127 Z3247 127)⟩,⟨(R u78 Z291 78),(R u121 Z1265 121),Z2252,Z3610⟩,⟨(R Z533 u15 15),(R u78 Z1536 78),(R Z2592 u122 122),(R Z3937 u76 76)⟩,⟨(R u48 Z796 48),(R u36 Z1726 36),Z2806,Z4065⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1104 85),(R u57 Z2074 57),Z3319⟩,⟨Z395,(R (R Z1336 u92 92) u122 122),(R u48 Z2341 48),Z3742⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u63 63),(R Z2641 u123 123),Z3998⟩,⟨Z883,(R u36 Z1773 36),(R u57 Z2924 57),Z4090⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),Z2147,Z3427⟩,⟨(R u65 Z443 65),(R (R Z1392 u92 92) u123 123),(R u127 Z2420 127),Z3854⟩,⟨(R u78 Z709 78),(R u127 (R u79 Z1599 79) 127),Z2675,(R Z4021 u20 20)⟩,⟨Z931,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4127⟩⟩,⟨⟨(R u36 Z148 36),Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u78 Z491 78),Z1500,Z2537,Z3915⟩,⟨(R u79 Z761 79),(R Z1655 u92 92),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨Z983,(R u37 Z1913 37),Z3178,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1068 85),(R u101 Z1995 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u79 Z331 79),(R u121 Z1277 121),(R u37 Z2278 37),Z3635⟩,⟨(R u79 Z551 79),(R u78 Z1540 78),Z2610,Z3983⟩,⟨(R u79 (R u78 Z806 78) 79),Z1732,(R Z2832 u63 63),Z4071⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1109 85),(R u121 Z2096 121),Z3325⟩,⟨Z403,(R (R Z1340 u92 92) u122 122),Z2361,Z3752⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1584,(R Z2646 u123 123),Z4004⟩,⟨(R Z906 u20 20),Z1785,(R u57 Z2928 57),Z4098⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),Z2156,Z3471⟩,⟨Z455,(R u21 Z1452 21),(R u79 Z2426 79),(R Z3895 u76 76)⟩,⟨(R u78 Z716 78),Z1614,(R (R Z2694 u100 100) u120 120),(R Z4027 u20 20)⟩,⟨Z954,(R u101 Z1889 101),Z3105,Z4141⟩⟩,⟨⟨(R u36 Z159 36),Z1220,Z2198,Z3524⟩,⟨(R u78 Z503 78),Z1511,Z2560,(R (R Z3922 u20 20) u76 76)⟩,⟨(R u79 Z767 79),Z1659,(R u56 Z2766 56),Z4048⟩,⟨(R Z1036 u92 92),(R u101 Z1935 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,(R u101 Z2000 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u79 Z343 79),Z1296,(R u101 Z2310 101),Z3645⟩,⟨(R u79 Z557 79),Z1544,(R (R Z2618 u59 59) u179 179),Z3987⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R Z2855 u120 120),Z4076⟩⟩,⟨⟨(R u65 Z66 65),Z1128,(R u121 Z2109 121),Z3352⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3814⟩,⟨(R u78 Z651 78),(R u127 Z1588 127),(R u36 Z2650 36),Z4011⟩,⟨Z923,Z1811,(R u121 Z2941 121),Z4116⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R Z2166 u122 122),Z3495⟩,⟨Z469,(R u85 Z1478 85),(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3901⟩,⟨(R u78 Z720 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700,(R Z4032 u20 20)⟩,⟨Z967,(R u101 Z1894 101),(R u127 (R u121 Z3132 121) 127),Z4146⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1231 u120 120),Z2205,Z3547⟩,⟨Z512,(R Z1521 u14 14),(R (R Z2567 u58 58) u178 178),(R Z3926 u76 76)⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1678 1) 37),Z2771,Z4054⟩,⟨(R Z1040 u92 92),(R u101 Z1939 101),(R Z3206 u122 122),(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1081 21),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3303⟩,⟨Z370,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u48 Z2330 48),Z3665⟩,⟨Z567,Z1553,Z2630,Z3992⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R (R (R u56 (R Z2883 u40 40) 56) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417⟩,⟨(R u65 Z434 65),Z1384,Z2382,Z3821⟩,⟨(R u78 Z704 78),(R u127 (R u79 Z1595 79) 127),(R u56 Z2658 56),(R Z4017 u20 20)⟩,⟨Z927,(R u36 Z1822 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4121⟩⟩,⟨⟨(R u65 Z129 65),Z1196,Z2170,Z3501⟩,⟨Z479,(R u85 Z1488 85),Z2488,Z3907⟩,⟨(R u79 Z751 79),Z1641,(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R u127 (R u121 Z3144 121) 127),Z4152⟩⟩,⟨⟨Z286,(R u57 Z1245 57),(R Z2219 u123 123),Z3598⟩,⟨Z521,(R u78 Z1529 78),Z2586,(R Z3932 u76 76)⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1704 65) 101),Z2798,Z4059⟩,⟨(R u21 Z1057 21),Z1958,(R u127 Z3239 127),(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1064 85),(R u101 Z1986 101),(R u127 Z3251 127)⟩,⟨(R u78 Z293 78),(R u121 Z1268 121),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3611⟩,⟨(R Z534 u15 15),Z1537,(R Z2593 u122 122),(R Z3938 u76 76)⟩,⟨(R u48 Z797 48),(R u36 Z1727 36),(R u56 Z2812 56),Z4066⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1106 85),(R u57 Z2076 57),Z3321⟩,⟨Z400,(R (R Z1337 u92 92) u122 122),(R u48 Z2343 48),Z3745⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1580,(R Z2642 u123 123),Z4001⟩,⟨Z901,(R u36 Z1774 36),(R u57 Z2925 57),Z4092⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),Z2148,Z3428⟩,⟨(R u65 Z446 65),(R Z1393 u123 123),(R u79 Z2421 79),Z3866⟩,⟨(R u78 Z710 78),Z1606,Z2677,(R Z4023 u20 20)⟩,⟨Z932,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4128⟩⟩,⟨⟨(R u36 Z150 36),Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3519⟩,⟨(R u78 Z492 78),Z1501,Z2541,Z3916⟩,⟨(R u79 Z762 79),Z1656,Z2753,Z4044⟩,⟨Z985,(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1069 85),(R u101 Z1996 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z333,(R u121 Z1280 121),(R u37 Z2287 37),Z3639⟩,⟨Z554,Z1541,Z2613,Z3984⟩,⟨(R u79 Z811 79),Z1737,(R u127 Z2849 127),Z4072⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1110 85),(R u121 Z2100 121),Z3326⟩,⟨Z404,Z1341,(R u78 Z2362 78),Z3753⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1585 79),Z2647,Z4006⟩,⟨Z920,Z1791,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4099⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),Z2158,Z3488⟩,⟨Z459,(R u21 Z1456 21),(R u127 (R u79 Z2427 79) 127),Z3898⟩,⟨(R u78 Z717 78),Z1620,(R (R Z2696 u100 100) u120 120),(R Z4028 u20 20)⟩,⟨Z956,(R u101 Z1890 101),(R u57 Z3111 57),Z4142⟩⟩,⟨⟨(R Z162 u20 20),Z1222,Z2200,Z3525⟩,⟨(R u78 Z504 78),Z1513,(R (R Z2562 u58 58) u178 178),(R Z3923 u76 76)⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1666 1) 37),(R u56 Z2767 56),Z4050⟩,⟨(R Z1037 u92 92),(R u101 Z1936 101),Z3193,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1077 21),Z2009,(R u127 Z3291 127)⟩,⟨(R u79 Z344 79),Z1305,(R u101 Z2316 101),Z3649⟩,⟨Z558,(R u78 Z1545 78),(R (R Z2619 u59 59) u179 179),Z3988⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R u56 Z2872 56),Z4077⟩⟩,⟨⟨(R u65 Z68 65),Z1129,Z2117,Z3357⟩,⟨(R u1 Z414 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3816⟩,⟨(R u78 Z698 78),(R u127 (R u79 Z1589 79) 127),(R u56 Z2652 56),Z4012⟩,⟨Z924,(R Z1813 u100 100),(R u121 Z2942 121),Z4117⟩⟩,⟨⟨(R u65 Z126 65),Z1190,(R Z2167 u122 122),Z3496⟩,⟨Z473,(R u85 Z1481 85),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3902⟩,⟨(R u78 Z721 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4034⟩,⟨Z968,(R u101 Z1895 101),(R u121 Z3137 121),Z4148⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1235,Z2211,Z3550⟩,⟨Z515,(R Z1524 u14 14),Z2579,(R Z3927 u76 76)⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1692 65) 101),Z2778,Z4055⟩,⟨(R Z1041 u92 92),(R u101 Z1940 101),(R Z3207 u122 122),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),Z2064,(R (R Z3316 u112 112) u120 120)⟩,⟨(R (R Z375 u40 40) u136 136),(R (R Z1313 u58 58) u154 154),(R u48 Z2332 48),Z3666⟩,⟨Z570,Z1554,Z2632,Z3995⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4084⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3418⟩,⟨(R u65 Z437 65),(R (R Z1389 u92 92) u123 123),(R u48 Z2383 48),Z3823⟩,⟨(R u78 Z705 78),(R u79 Z1596 79),(R u56 (R u36 Z2659 36) 56),(R Z4018 u20 20)⟩,⟨Z928,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),Z3052,Z4122⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1197 56),Z2181,Z3503⟩,⟨(R Z480 u14 14),(R u85 Z1490 85),(R u57 Z2490 57),Z3908⟩,⟨(R u79 Z755 79),Z1647,(R u101 (R u85 Z2736 85) 101),Z4039⟩,⟨Z972,Z1905,(R u121 Z3150 121),Z4156⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1248 57),(R Z2220 u123 123),Z3602⟩,⟨Z522,Z1530,(R Z2588 u122 122),(R Z3933 u76 76)⟩,⟨Z777,Z1712,Z2799,Z4060⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u127 Z3241 127),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
