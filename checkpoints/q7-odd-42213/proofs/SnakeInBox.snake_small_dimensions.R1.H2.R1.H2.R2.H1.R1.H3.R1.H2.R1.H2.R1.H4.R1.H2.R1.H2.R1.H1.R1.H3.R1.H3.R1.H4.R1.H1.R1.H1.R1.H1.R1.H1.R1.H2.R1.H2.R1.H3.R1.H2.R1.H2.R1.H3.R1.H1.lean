import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2695339 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 1153045214564909264) (lf 123154966773776)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 132507057823949) (lf 6493974569610265067656)) (node (lf 1269907) (lf 14631420108) (lf 16577781975) (lf 1269907)) (node (lf 1324083581899038726) (lf 14094467220) (lf 3211543) (lf 1324083581899038726))) (node (node (lf 13221601413) (lf 132503030849681) (lf 1062977070778040516) (lf 98967321215016)) (node (lf 10268876947) (lf 8389107757) (lf 7449927727) (lf 10268876947)) (node (lf 14966546583) (lf 7449747535) (lf 1007707) (lf 14966546583)) (node (lf 26391030841380) (lf 9076798001593970114710) (lf 3244331) (lf 26391030841380))) (node (node (lf 13355901063) (lf 29140480991253) (lf 9076870068535266394310) (lf 1966192)) (node (lf 47830433718279) (lf 4228358193) (lf 132507192107185) (lf 47830433718279)) (node (lf 1319057) (lf 62128917192783) (lf 140754468946156) (lf 1319057)) (node (lf 1433773) (lf 68725987057755) (lf 3244363) (lf 1433773))) (node (node (lf 92919001391241) (lf 12819308695) (lf 1117020816129425576) (lf 136354743648356)) (node (lf 18143619768341) (lf 1468220762757849094) (lf 679987) (lf 18143619768341)) (node (lf 55528894275589) (lf 1080978823360118928) (lf 141304157569248) (lf 55528894275589)) (node (lf 11611185293) (lf 15101321431) (lf 3260781) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 1153045214162190496) (lf 136349106503696)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 139104127590605) (lf 7674638256168252833928)) (node (lf 12684894363) (lf 7315529805) (lf 136905775325369) (lf 12684894363)) (node (lf 127005338443943) (lf 52232641470487) (lf 3326231) (lf 127005338443943))) (node (node (lf 1105927) (lf 132503030800529) (lf 1892455) (lf 125355600674856)) (node (lf 10268876933) (lf 139100906021045) (lf 132507191861423) (lf 10268876933)) (node (lf 855771900466610318) (lf 7449862223) (lf 16846119099) (lf 855771900466610318)) (node (lf 128105521160357) (lf 136904298930391) (lf 3227955) (lf 128105521160357))) (node (node (lf 13745036271623) (lf 29140413874196) (lf 9076870067985174806694) (lf 125358687682646)) (node (lf 10268893319) (lf 4161241120) (lf 132507057856721) (lf 10268893319)) (node (lf 15100813457) (lf 62128917192721) (lf 8255299647) (lf 15100813457)) (node (lf 1417261) (lf 1826911) (lf 3178833) (lf 1417261))) (node (node (lf 9731940485) (lf 1107989974287270038) (lf 68727060930661) (lf 138553901154406)) (node (lf 17593863946260) (lf 127007486173319) (lf 2023635) (lf 17593863946260)) (node (lf 125905692598437) (lf 1761491) (lf 3195139) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 1008928926708973774) (lf 3244399) (lf 8707709976289488437388)))) (node (node (node (lf 2483101701) (lf 3288703017) (lf 1876069) (lf 1245208)) (node (lf 10134659219) (lf 16845856923) (lf 1080994217999302828) (lf 10134659219)) (node (lf 87971266199692) (lf 14027432133) (lf 1153058410315186360) (lf 87971266199692)) (node (lf 11745419399) (lf 47834259308566) (lf 3309861) (lf 11745419399))) (node (node (lf 2617434119) (lf 1378133375302656018) (lf 60480052543526) (lf 123157382692916)) (node (lf 10268876933) (lf 16980091061) (lf 62129856946257) (lf 10268876933)) (node (lf 999903581619536014) (lf 14966989007) (lf 68726792364093) (lf 999903581619536014)) (node (lf 8560118009301034123428) (lf 136904298930329) (lf 3178821) (lf 8560118009301034123428))) (node (node (lf 22541666230281) (lf 846777897163571364) (lf 136905372803303) (lf 138552827412566)) (node (lf 1237139) (lf 178125984538628) (lf 9445818464107209818288) (lf 1237139)) (node (lf 1351717) (lf 123709085573265) (lf 8188182590) (lf 1351717)) (node (lf 4094009381) (lf 6510338135) (lf 3178845) (lf 4094009381))) (node (node (lf 13758734477) (lf 12416622761) (lf 68727060930605) (lf 13758734477)) (node (lf 101715631349909) (lf 126457663250566) (lf 2056371) (lf 101715631349909)) (node (lf 125906229502117) (lf 14430134419) (lf 3293443) (lf 125906229502117)) (node (lf 7449485359) (lf 53332622934096) (lf 3252619) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 7583703081) (lf 59380406452260) (lf 126454038577176)) (node (lf 29138736029701) (lf 8389107771) (lf 62129856897103) (lf 29138736029701)) (node (lf 103364831641740) (lf 15906480269) (lf 2056315) (lf 103364831641740)) (node (lf 1384489) (lf 8191327264458147414166) (lf 3309863) (lf 1384489))) (node (node (lf 11208302727) (lf 1532083) (lf 131407277777063) (lf 1753174)) (node (lf 1482901) (lf 516155) (lf 62129789829168) (lf 1482901)) (node (lf 53328528744465) (lf 16040714439) (lf 68726725247036) (lf 53328528744465)) (node (lf 8560118009301034107016) (lf 8255152219) (lf 3293511) (lf 8560118009301034107016))) (node (node (lf 92919001325703) (lf 846777897163456660) (lf 132506789388457) (lf 136354475212896)) (node (lf 14429642887) (lf 125358017388676) (lf 1007699) (lf 14429642887)) (node (lf 55528894308389) (lf 132505178579089) (lf 141304224751841) (lf 55528894308389)) (node (lf 12685025453) (lf 12913153249393756520526) (lf 3211615) (lf 12685025453))) (node (node (lf 11745222791) (lf 16711622825) (lf 13429734148748914294828) (lf 11745222791)) (node (lf 7969822190145161576584) (lf 181425459019852) (lf 1126035161941164210) (lf 7969822190145161576584)) (node (lf 1026919682631049348) (lf 14564237461) (lf 3178761) (lf 1026919682631049348)) (node (lf 11879702695) (lf 141302345490649) (lf 92368640737296) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 1013431976446263456) (lf 125353990062096)) (node (lf 7674566190327676371080) (lf 4094124059) (lf 132507057823917) (lf 7674566190327676371080)) (node (lf 1532059) (lf 1679437) (lf 2023655) (lf 1532059)) (node (lf 1324114368627269638) (lf 14497120404) (lf 3227927) (lf 1324114368627269638))) (node (node (lf 11074183301) (lf 97318390276241) (lf 1062977070778040484) (lf 1376296)) (node (lf 12147925139) (lf 68723570810925) (lf 13503521126143398363182) (lf 12147925139)) (node (lf 12819062927) (lf 6375989319) (lf 1007675) (lf 12819062927)) (node (lf 22542538801160) (lf 15101272279) (lf 3260715) (lf 22542538801160))) (node (node (lf 13356032135) (lf 33538661720085) (lf 9076870068535266394278) (lf 2031736)) (node (lf 1252013892092182534) (lf 4228358177) (lf 141303419363561) (lf 1252013892092182534)) (node (lf 1843361) (lf 53331750412305) (lf 140754468946108) (lf 1843361)) (node (lf 1532077) (lf 68725987057741) (lf 3260747) (lf 1532077))) (node (node (lf 756688309476966532) (lf 12416508055) (lf 1117024664621465768) (lf 138553766936676)) (node (lf 13745439023113) (lf 1468229558850871302) (lf 67076786634802) (lf 13745439023113)) (node (lf 10773348923201055662084) (lf 1728595) (lf 141303889133792) (lf 10773348923201055662084)) (node (lf 15906218149) (lf 15101321423) (lf 3309933) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 1859683) (lf 138548129792016)) (node (lf 1543675923) (lf 16845873339) (lf 139104127590573) (lf 1543675923)) (node (lf 12684845205) (lf 6241755205) (lf 141303956185273) (lf 12684845205)) (node (lf 11342766215) (lf 47834326425623) (lf 3162395) (lf 11342766215))) (node (node (lf 1543577607) (lf 1466419) (lf 61029808365639) (lf 126455112319016)) (node (lf 12147957909) (lf 16980091067) (lf 131407143362735) (lf 12147957909)) (node (lf 999887088542466190) (lf 7449731087) (lf 138555311210682) (lf 999887088542466190)) (node (lf 128105521225897) (lf 16711950553) (lf 3309875) (lf 128105521225897))) (node (node (lf 22541666164743) (lf 32988905898004) (lf 132506789404901) (lf 126458199326806)) (node (lf 1253527) (lf 4161142816) (lf 141303419314385) (lf 1253527)) (node (lf 10805780625) (lf 12396644407632502292496) (lf 8255168575) (lf 10805780625)) (node (lf 3288703013) (lf 53332690034775) (lf 3211601) (lf 3288703013))) (node (node (lf 11611021453) (lf 1107986675349635222) (lf 62129722662989) (lf 136355548954736)) (node (lf 13745371906056) (lf 127008023044231) (lf 2023603) (lf 13745371906056)) (node (lf 99517145063557) (lf 1794259) (lf 3227907) (lf 99517145063557)) (node (lf 1433647) (lf 1843297) (lf 3285391) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 3288702993) (lf 59380406698052) (lf 117657945423896)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 1135039063399170220) (lf 7748434236364146507923)) (node (lf 103364831690900) (lf 15906513101) (lf 1153058410315055288) (lf 103364831690900)) (node (lf 15503581351) (lf 51682885550102) (lf 3326245) (lf 15503581351))) (node (node (lf 4764917767) (lf 1482931) (lf 56631426072614) (lf 126455917625396)) (node (lf 12147957909) (lf 16980091053) (lf 62129856946225) (lf 12147957909)) (node (lf 999903581216882830) (lf 16040730831) (lf 68727664902236) (lf 999903581216882830)) (node (lf 8560081976655523119240) (lf 1117015867454570648) (lf 3195205) (lf 8560081976655523119240))) (node (node (lf 9740061023700435124228) (lf 846777897163571348) (lf 132506789404841) (lf 125359358771296)) (node (lf 14429642899) (lf 15369609413) (lf 9445818464106941382832) (lf 14429642899)) (node (lf 29140078370853) (lf 132505178595473) (lf 8188051518) (lf 29140078370853)) (node (lf 7315234853) (lf 6510338127) (lf 3277149) (lf 7315234853))) (node (node (lf 9731956871) (lf 12416622745) (lf 62129722466349) (lf 9731956871)) (node (lf 6789122479188201341064) (lf 647245) (lf 1859795) (lf 6789122479188201341064)) (node (lf 125906229436549) (lf 14698569875) (lf 3318163) (lf 125906229436549)) (node (lf 4228243495) (lf 53332622934048) (lf 3187075) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 7583703057) (lf 130307766132933) (lf 131951596797976)) (node (lf 1243006692703223812) (lf 68723570860085) (lf 7584211023) (lf 1243006692703223812)) (node (lf 12819112091) (lf 1062963875027648652) (lf 1024123) (lf 12819112091)) (node (lf 26940786663461) (lf 9076798002144061571222) (lf 3326247) (lf 26940786663461))) (node (node (lf 13355786375) (lf 1466515) (lf 128108608413863) (lf 1835104)) (node (lf 12147925125) (lf 516143) (lf 62129789599792) (lf 12147925125)) (node (lf 6509830169) (lf 13893165199) (lf 141304224768237) (lf 6509830169)) (node (lf 385069) (lf 14967070875) (lf 3342663) (lf 385069))) (node (node (lf 84122371432581) (lf 12819308723) (lf 136904835899561) (lf 138553498501216)) (node (lf 1761431) (lf 1630279) (lf 1007667) (lf 1761431)) (node (lf 55528088969221) (lf 132506252353681) (lf 141304224686305) (lf 55528088969221)) (node (lf 11879686285) (lf 123710025195735) (lf 3244383) (lf 11879686285))) (node (node (lf 13892706439) (lf 16711622809) (lf 13429788193594314162220) (lf 13892706439)) (node (lf 7969822190145161560200) (lf 1695949) (lf 16712130791) (lf 7969822190145161560200)) (node (lf 1368103) (lf 14497235140) (lf 3293449) (lf 1368103)) (node (lf 12819243183) (lf 123710025179297) (lf 98965710602256) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 1153045214564909216) (lf 126453501706256)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 139104396091597) (lf 7674638256168252850316)) (node (lf 1794203) (lf 5436448837) (lf 2023639) (lf 1794203)) (node (lf 11745435815) (lf 1761367) (lf 3277079) (lf 11745435815))) (node (node (lf 13221666949) (lf 132503030833321) (lf 1044961022799544484) (lf 117659019165736)) (node (lf 1220755) (lf 11658900734477227950124) (lf 132507192058063) (lf 1220755)) (node (lf 14966546575) (lf 7449731143) (lf 16980599003) (lf 14966546575)) (node (lf 26391030841352) (lf 16711885015) (lf 3309867) (lf 26391030841352))) (node (node (lf 7305658333200028598407) (lf 32988906012708) (lf 9076843046387410583718) (lf 2064508)) (node (lf 1252047976952643590) (lf 4228259873) (lf 132507191877809) (lf 1252047976952643590)) (node (lf 10805780625) (lf 62128917192781) (lf 139105000063164) (lf 10805780625)) (node (lf 1532079) (lf 1567305453124927564) (lf 3293515) (lf 1532079))) (node (node (lf 756688309946753158) (lf 855785096216887446) (lf 1117024664621449384) (lf 131956831289446)) (node (lf 18143619768329) (lf 127008023109831) (lf 2056439) (lf 18143619768329)) (node (lf 10773348927599370608644) (lf 6107619411) (lf 3162371) (lf 10773348927599370608644)) (node (lf 15906349229) (lf 14967070935) (lf 3342701) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 6913040483) (lf 92369177608216)) (node (lf 3422740499) (lf 16845889723) (lf 130307497500845) (lf 3422740499)) (node (lf 12684845197) (lf 7315497029) (lf 141303956054201) (lf 12684845197)) (node (lf 15503532199) (lf 51682885648454) (lf 3178789) (lf 15503532199))) (node (node (lf 2617319431) (lf 3959857203) (lf 61029808136231) (lf 131952670539816)) (node (lf 1253525) (lf 12685058221) (lf 131957436039342) (lf 1253525)) (node (lf 999903581619568790) (lf 4058707078566841466894) (lf 2072701) (lf 999903581619568790)) (node (lf 128105521160329) (lf 15101272217) (lf 3277117) (lf 128105521160329))) (node (node (lf 13745036271621) (lf 103916265447589) (lf 136904835916005) (lf 131955757547606)) (node (lf 14429659287) (lf 4026925088) (lf 9445818464107210014896) (lf 14429659287)) (node (lf 15100813465) (lf 12396716465226540220432) (lf 7449862207) (lf 15100813465)) (node (lf 4094042157) (lf 6510338139) (lf 3260753) (lf 4094042157))) (node (node (lf 13758505101) (lf 1107989974287171734) (lf 62129722662957) (lf 138554572243056)) (node (lf 17593863946248) (lf 126458200178887) (lf 2056419) (lf 17593863946248)) (node (lf 125906229469349) (lf 1728659) (lf 3252619) (lf 125906229469349)) (node (lf 3288719399) (lf 53332690051153) (lf 3309935) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 7583703085) (lf 59380406698020) (lf 123155503644696)) (node (lf 1220629) (lf 1548349) (lf 1957999) (lf 1220629)) (node (lf 103364831690892) (lf 15906480325) (lf 1121531562716496056) (lf 103364831690892)) (node (lf 15503515783) (lf 119311441649815) (lf 3211559) (lf 15503515783))) (node (node (lf 4765048839) (lf 12550840499) (lf 60480052314150) (lf 131953475846196)) (node (lf 12147925125) (lf 1135011022429913260) (lf 62129856716849) (lf 12147925125)) (node (lf 1318945) (lf 14027448463) (lf 68727664902204) (lf 1318945)) (node (lf 8560118005452542083208) (lf 6376104027) (lf 3342661) (lf 8560118005452542083208))) (node (node (lf 84122371432583) (lf 828761849185206420) (lf 136904835915945) (lf 126458870415456)) (node (lf 14429642899) (lf 13758931077) (lf 9445818463007429755056) (lf 14429642899)) (node (lf 55528357437477) (lf 132506252353741) (lf 7382745150) (lf 55528357437477)) (node (lf 7315365933) (lf 6376087639) (lf 3293533) (lf 7315365933))) (node (node (lf 11745239183) (lf 16711622837) (lf 68726792429645) (lf 11745239183)) (node (lf 7969714099905612644488) (lf 745549) (lf 1859763) (lf 7969714099905612644488)) (node (lf 810742502202318980) (lf 14564352197) (lf 3326211) (lf 810742502202318980)) (node (lf 7449468967) (lf 53332622835744) (lf 3219847) (lf 7449468967)))) (node (node (node (lf 13221568645) (lf 97318524493969) (lf 130307766132901) (lf 136349643374616)) (node (lf 1243022085866012676) (lf 4094074925) (lf 7584210991) (lf 1243022085866012676)) (node (lf 14966595735) (lf 5436465223) (lf 8389615707) (lf 14966595735)) (node (lf 26940786647049) (lf 9076770979996205891734) (lf 3162411) (lf 26940786647049))) (node (node (lf 13355835527) (lf 1482805) (lf 127008828350631) (lf 1867876)) (node (lf 1237015) (lf 1564859) (lf 62129655382064) (lf 1237015)) (node (lf 6509830161) (lf 16040845519) (lf 139105067180221) (lf 6509830161)) (node (lf 483373) (lf 16846119067) (lf 3162443) (lf 483373))) (node (node (lf 92918464454789) (lf 12416606375) (lf 136905372803241) (lf 126459138850916)) (node (lf 14429642887) (lf 56630687948871) (lf 811091) (lf 14429642887)) (node (lf 29140078338053) (lf 1080987069898670284) (lf 141303956250849) (lf 29140078338053)) (node (lf 15906250925) (lf 15101321435) (lf 3318163) (lf 15906250925))) (node (node (lf 13892968591) (lf 136901614182553) (lf 13429788191944442740780) (lf 13892968591)) (node (lf 1269787) (lf 1794253) (lf 16712130775) (lf 1269787)) (node (lf 56628003282983) (lf 14497235092) (lf 3178773) (lf 56628003282983)) (node (lf 16040468655) (lf 123710025113761) (lf 1179664) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 1153045214564843680) (lf 131951059927056)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 139104396091565) (lf 7674638256168252850312)) (node (lf 10805797013) (lf 6241787981) (lf 2039929) (lf 10805797013)) (node (lf 96218610196615) (lf 52232641470535) (lf 3293463) (lf 96218610196615))) (node (node (lf 13221798021) (lf 132503030833297) (lf 1062975421309026468) (lf 123156577386536)) (node (lf 12147925139) (lf 12685107381) (lf 132507192058031) (lf 12147925139)) (node (lf 14966841499) (lf 5302181903) (lf 16980598971) (lf 14966841499)) (node (lf 26391030824968) (lf 14564384921) (lf 3326251) (lf 26391030824968))) (node (node (lf 1122313) (lf 32988906012692) (lf 9076870068535266164902) (lf 123159664394326)) (node (lf 10268893331) (lf 4161241136) (lf 141303419347177) (lf 10268893331)) (node (lf 15100813465) (lf 53331750395921) (lf 140754468831420) (lf 15100813465)) (node (lf 12483674284) (lf 1567320846287716428) (lf 3342667) (lf 12483674284))) (node (node (lf 756688309946753156) (lf 1107989974287270054) (lf 1941613) (lf 136354877866086)) (node (lf 18143619751945) (lf 118211393151111) (lf 2023651) (lf 18143619751945)) (node (lf 95119098552453) (lf 5839151123) (lf 3187075) (lf 95119098552453)) (node (lf 15906218125) (lf 14967038159) (lf 3211631) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 7583703087) (lf 15504023779) (lf 98966247473176)) (node (lf 3025491222364862709779) (lf 12550824091) (lf 139104127393965) (lf 3025491222364862709779)) (node (lf 12684894357) (lf 7315628109) (lf 1153058410315186392) (lf 12684894357)) (node (lf 127004935774343) (lf 51682885648406) (lf 3227941) (lf 127004935774343))) (node (node (lf 4764803079) (lf 3557187603) (lf 60480052543558) (lf 1474612)) (node (lf 99516071190661) (lf 139100905971885) (lf 1974385) (lf 99516071190661)) (node (lf 999903581619568782) (lf 14027448519) (lf 68727731888189) (lf 999903581619568782)) (node (lf 6789194545579406164104) (lf 16711884953) (lf 3350935) (lf 6789194545579406164104))) (node (node (lf 22541666164741) (lf 101716973625493) (lf 128108608659625) (lf 136353804124246)) (node (lf 10268893319) (lf 1613893) (lf 8892402629997261095088) (lf 10268893319)) (node (lf 15100813457) (lf 132506252353743) (lf 8188182622) (lf 15100813457)) (node (lf 7315267629) (lf 53332690001999) (lf 3293521) (lf 7315267629))) (node (node (lf 11610988677) (lf 1107989973884518550) (lf 68727060930637) (lf 138555109113976)) (node (lf 17593863929864) (lf 117661570228358) (lf 2056403) (lf 17593863929864)) (node (lf 125905424130181) (lf 14698602707) (lf 3260675) (lf 125905424130181)) (node (lf 4228259887) (lf 53332555735073) (lf 3342703) (lf 4228259887)))) (node (node (node (lf 4630683653) (lf 3288670225) (lf 55531914428452) (lf 125354526933016)) (node (lf 29138736029715) (lf 4094124085) (lf 7584211047) (lf 29138736029715)) (node (lf 103364428988556) (lf 13758931085) (lf 1153058409375531192) (lf 103364428988556)) (node (lf 1035923583082487942) (lf 9076798002144061571270) (lf 3227943) (lf 1035923583082487942))) (node (node (lf 10134560903) (lf 12148170899) (lf 128108608643271) (lf 136351522422836)) (node (lf 1220741) (lf 1564735) (lf 62129789829200) (lf 1220741)) (node (lf 2214797329) (lf 14966972615) (lf 68727664771132) (lf 2214797329)) (node (lf 8560118009301034123400) (lf 6241869907) (lf 3227975) (lf 8560118009301034123400))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 136905372803301) (lf 131956428636256)) (node (lf 1237127) (lf 15369543813) (lf 1007715) (lf 1237127)) (node (lf 29139809902597) (lf 123709085556881) (lf 141304224751857) (lf 29139809902597)) (node (lf 11879686309) (lf 6376054863) (lf 3342685) (lf 11879686309))) (node (node (lf 13892722831) (lf 12416524441) (lf 68726792429613) (lf 13892722831)) (node (lf 7969822190145161576596) (lf 745551) (lf 1728691) (lf 7969822190145161576596)) (node (lf 1026915284316102788) (lf 14564352149) (lf 3350935) (lf 1026915284316102788)) (node (lf 7449600047) (lf 53332488618016) (lf 83572547584016) (lf 7449600047)))) (node (node (node (lf 11074117765) (lf 132503030849705) (lf 130307497435301) (lf 138548666662936)) (node (lf 10268876947) (lf 8389107765) (lf 7449927759) (lf 10268876947)) (node (lf 10403111055) (lf 6376005711) (lf 8389615675) (lf 10403111055)) (node (lf 216195324652584968) (lf 9076798002144061472918) (lf 3195179) (lf 216195324652584968))) (node (node (lf 11208417415) (lf 33538661834789) (lf 131407143297191) (lf 1884262)) (node (lf 47830433718291) (lf 1564847) (lf 141303419363565) (lf 47830433718291)) (node (lf 1319065) (lf 1712209) (lf 141304224653501) (lf 1319065)) (node (lf 163831125229612) (lf 1126021967331868826) (lf 3195211) (lf 163831125229612))) (node (node (lf 92919001325701) (lf 12819308711) (lf 1080992019110461608) (lf 131956697071716)) (node (lf 1253401) (lf 56630687883271) (lf 811059) (lf 1253401)) (node (lf 55528894341157) (lf 1008921229322190992) (lf 141304157634800) (lf 55528894341157)) (node (lf 12684992677) (lf 123710025162959) (lf 3178861) (lf 12684992677))) (node (node (lf 44532435656713) (lf 1116994424494424216) (lf 139104396091621) (lf 44532435656713)) (node (lf 155037179789339) (lf 1794255) (lf 2040055) (lf 155037179789339)) (node (lf 56627600613383) (lf 118761350267028) (lf 3277077) (lf 56627600613383)) (node (lf 12819226791) (lf 141302345441489) (lf 117657408552976) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c616e83cf0719 0x99613284eb04d9 0x154a136c23304d1 0x13642a946738a36) (w 0x12c02780048ceb 0x13ac27a84428cef 0x19ee24b85508cf3 0xdf423f802505b1)) (q (w 0xdac292854106f6 0xf8c1ee83008cfb 0x1a06270838e8cff 0x94341c0a50015) (w 0xdf2342c37b06fa 0xbc2343c54109de 0x1a261cc839b0a02 0x31e06380c90015))) (q (q (w 0x3261cc84e9073d 0x10ba1ccc4e50a81 0xebc321439f881a 0x2cc1be468b8c22) (w 0x1a3e2fa85be8d1b 0x3d22f0c5eb0bc1 0xeb431d4691828e 0x1a5626c854e8d27)) (q (w 0x16040614697871a 0x1a6e09f81288d33 0x151a31bc0b30c6d 0x15cc2c3469d88fe) (w 0x16942ee85c48ae7 0x144a2c3c1bf05f2 0x8dc129469f89fe 0x29c00546a1814e)))) (q (q (q (w 0xc9c19586968d47 0x6fc2bb85a6864f 0x169e1b4837c8657 0x150a352c4df082d) (w 0x149c0e346a78562 0x160e2f885828d53 0x188613982770c41 0x162606185770b11)) (q (w 0x111a355c1d7038d 0x1abe0c686ad8a06 0x2e4358c2b104a5 0x1ac611986b08d67) (w 0x154a35ac4670a8d 0x13dc13546b78a42 0x8ac13546b989d2 0x16962d281be8d77))) (q (q (w 0x135235ec4970aa9 0xe3a35fc487044a 0x141413546c18cea 0x1b160ac824a8d87) (w 0x1a12363c0bb0d45 0xe6a342c2ef06d2 0x146c29b46c986d2 0x1b360ac82448d97)) (q (w 0xcdc1ddc3bb07d1 0x13e2367c1310252 0x1b461b585298a52 0xe32369c0950495) (w 0x1a3c2f346d587a2 0xaec36bc4a305f2 0x1a1602186848db3 0x15aa36dc3630da9))))) (q (q (q (q (w 0x1b7600285a10be2 0x108421281e30925 0x1b8615781c68dbf 0x1b82371c1590341) (w 0x1b9612986e18552 0x14aa373c4670a69 0xa7c29a46e98522 0x1bb616b86de8dd7)) (q (w 0x12f2377c23304a9 0x4141df46f18432 0xaac15981c6877f 0x1bd60ac84168de7) (w 0x24a2bac5770ae9 0x77c0e34577846e 0x9b412a8253057a 0x14642a946f78466))) (q (q (w 0x1bee11c81c68df3 0x143a37ec52509f1 0xa7c16446ff874a 0xa7c16647018276) (w 0x1c1623885348e07 0xe341b186e909f1 0xbbc17f83370266 0xbbc19d852d05b6)) (q (w 0xf4412f826304ba 0x13ec31c843d0086 0x1ba621d84fb0dfe 0xfd2381c2190e05) (w 0x1ba428847078692 0x12374c43b09f6 0x24a384c56d0ad6 0x40c096470b877a)))) (q (q (q (w 0x1c3e19585ee8e1b 0x14ca388c0bd01d1 0x1bec1344713861a 0x94238ac1930df7) (w 0xa3427c47178466 0x64c0e387150472 0x1c6e0c481c68e33 0x6fa38ec2b70aa1)) (q (w 0x9d437746dd8dba 0x1c862d081be8e3f 0x104a391c18d0c45 0x170417c472589ae) (w 0xab415381c68b83 0x1ca610c86e28e4f 0x18a395c02304a5 0x77c12940638036))) (q (q (w 0x1c5e13a87168e5b 0x154a397c48b0845 0x1594002473189b6 0x8c35145658ace) (w 0x9d4393871704a6 0x2f41c945678466 0x159e0c985668d47 0xbba399c1050601)) (q (w 0x1bcc2a147358dfe 0x128c15c870e8e6f 0x1c3e2a7855303ee 0x19dc39cc09901dd) (w 0x16842b6856b000a 0x15ae09d862f037e 0x149c0e381c90c46 0x30427c82b90576)))))) (q (q (q (q (q (w 0xe4c1b183670cea 0x10f416d83d1071a 0x13ec288825d04ea 0x6340c986110876) (w 0x16861d286388adb 0x10ec27d850f0ada 0xb941b486888adb 0x13ec28a82630c72)) (q (w 0x168433bc43b0086 0x15aa344c3c907a2 0x1b5433a82b90576 0x1c622b5c0c1017e) (w 0xe4c1b1856b0392 0x188c21e82db0daa 0x18e416d86a3031a 0x1a2427d850d074a))) (q (q (w 0xdf221ec6110ada 0xd8c0988133020e 0xcdc19d82db0daa 0x1a12083c38505de) (w 0x10c0838677066e 0x10f428a825f04c6 0x169a083c43b09f6 0x10f6177825f874a)) (q (w 0x10c36386db06f9 0x1b922b5c2db0c72 0x15ac28681930466 0x10c363843d05ca) (w 0x1092083c56d020e 0x424099443d85ae 0x4ce02185668213 0x44a2b3c04305dd)))) (q (q (q (w 0xadc164456b8202 0x19de10d82cc8adb 0x162a344c06b0109 0xe94342458b8be6) (w 0xb6c35145678ace 0x1a8e1e883f28d0b 0xe0a36dc2270109 0x41c32246e585ae)) (q (w 0x1cf610c82cc8e77 0x133a2b3c2e50acd 0xa7c166820b0dce 0x41c2b0851b0276) (w 0x10fc308832f07d6 0x1892373c73b0876 0x8ec27c473b87a2 0x404049473f86da))) (q (q (w 0x8ec3a1c0a50e83 0x1b9c317474586da 0x1ba432241338266 0xbba083c1070266) (w 0x41e02181070ace 0x1452099c05b0105 0x1b9e13d8567875e 0x41e083843b09f6)) (q (w 0x143a374c36d06f9 0x4140894747875e 0xa4414784f88e93 0x11c41518534851f) (w 0x1d2e10b82cc8523 0x17623a6c0bd0721 0x4ca2ecc2f90d1e 0xa2415a413380d2))))) (q (q (q (q (w 0xad627d850e8513 0x143a347c2750a21 0xcec399474f8756 0x1d4633f8131025a) (w 0x10523a9c2cf0705 0x1d5e124875589be 0x144a3acc3a50a29 0x1374217475b8756)) (q (w 0x1d4043475d8722 0x1d8624b854e8ebf 0x13ec226840f0889 0x8cc39587168ec7) (w 0x1cae1b4839c8e2f 0x17f23b2c0d50015 0x1034218476780a2 0x172c2fa85b28ed3))) (q (q (w 0x104021826a8b67 0x1db619c84ac8ed7 0x161a3b7c1e10231 0x110a3b8c49f0942) (w 0x125c3b44773881e 0x1dde05982548eeb 0x14d23bcc51b0a9d 0x10ec135477b88d2)) (q (w 0x6407b477d873a 0x113428a477f81f2 0x2cc129478189f6 0x8223c2c2950f07) (w 0x64c133420980ea 0xa4e08182928f0f 0x44a364c3a30d91 0x7ec35547898206)))) (q (q (q (w 0x1e2e01d84448d57 0x123c6c4970ef1 0x65413545758aea 0x1e4603a81308f1f) (w 0x9aa3c9c20304cd 0x7fe119826d03fe 0x992136c72d04a9 0x12e2396c17b056e)) (q (w 0x8040984795892e 0x4623cbc2bf04ca 0x10342194799803e 0x1bde0ff86f68f37) (w 0x15423cec41b0a81 0x13b4213479f8a36 0x7840bb47a18a82 0x13f437f47a3803e))) (q (q (w 0x1a3e27f868e8dff 0x1c5a3acc4fd0eb1 0x52c099471784ea 0x1c5628187148267) (w 0xc9a3a8c1430ea1 0x140c38c432787ae 0x15c62b880048e33 0x122b4c5690009)) (q (w 0x16740df40058ade 0x16762cf81be8adf 0x8c20dfc5a3037d 0x16ac118459f8b52) (w 0x168e2de82f88463 0xbe22d4c5bf05f1 0x171417c45ab8b86 0xbe62e382f88b7b))))))) (q (q (q (q (q (q (w 0x168a2b7c5f30add 0x17d42b445a38be6 0x16762fa859c8ad3 0x163a2d4c5f50b51) (w 0x17c42cb458f8be2 0x16de2f885b68b2f 0x17322cfc5f10b3d 0x17ac00245bf8bd6)) (q (w 0x6fe2f581be800b 0x15ea2d5c5eb0b55 0x17742dc457b8bba 0x170e2ee85ce8b73) (w 0x15c22e2c5dd0ba9 0x17742de45718bba 0x164e2d785928b7b 0x9922cdc5af0b35))) (q (q (w 0xbf433e45af8e2a 0x17360ac87568b8f 0x9122e7c1590831 0x1b722eac1590d4a) (w 0x55c2eec22f045a 0x9122f5c24b048e 0x140c22245f18eaa 0x150a2fac18d0be7)) (q (w 0x13bc33ec49103ca 0x1a1c1be8383062a 0x73c18685868d4b 0xb2a38ac415082e) (w 0x19f42a047558436 0x1d5e1bd83150cfb 0x1c0a3d2c051034d 0x136c36647038276)))) (q (q (q (w 0x12542a847a78ef6 0x1ea627685190892 0x168c0ad85b105a1 0x12423d5c4150826) (w 0x77435447ad83c6 0x144a354c5470a86 0x1b723d7c4fd074a 0x11223d8c17d02fe)) (q (w 0xf3435b47b3895a 0xd041a282f88d6f 0x1ede23582f88f6b 0x1ee63da85210a9d) (w 0x95c24884f10a89 0x4643d1806b00da 0x1ef623584b68f77 0xefa3dfc4ef0739))) (q (q (w 0x1f0629283e506de 0x8dc1b880d30125 0x1612069c0a30202 0x11f2002c0c5000a) (w 0x6823e1c5bd0bc6 0x1ad425e47c58306 0x1f2602381a68f8f 0xa9615281bf0b59)) (q (w 0x16b62ff80b90f75 0x1eee2d185d1078d 0xc5412b802705b1 0x150c2a3838109e2) (w 0xfac2b183690172 0x75415247cb895e 0x16b40a085fe8f9b 0xfac2b187c70692))))) (q (q (q (q (w 0x16b63e584af0332 0x10ba3e3c0b906f9 0x16b23e5c40d092e 0x1ac04045ad8562) (w 0x2541c047cf80e6 0x8642d647d1859e 0x1f4e28d877a8b5b 0xbe425d832907e9)) (q (w 0x14743d547d58f6a 0x2541be47ab89ae 0xc5c01082d88faf 0x1f6605c81190702) (w 0x69c20c804f05a1 0xcac14086728fb7 0x1f740fb82ca8fbb 0x168c2d887db02aa))) (q (q (w 0xf041f783ed0faa 0xd143d5877b0a66 0x11a425e84b90682 0xfbe28f853687db) (w 0x86432283ed0c79 0x13dc3ec43ed8b5a 0x12f608c87a304ae 0x15422d6c0dd0ec9)) (q (w 0x95a0f7c1ef03e2 0xc40d145b18466 0x11ea3b2c04b01da 0xc243bdc5a30bbe) (w 0x73c3bd47a3839e 0xd342d185c88ef7 0x1eae0e7847a8b93 0x5c16885750b69)))) (q (q (q (w 0x15942be809c8fab 0x82615f82088fbb 0xc022bfc57f0139 0x13e431f852505ca) (w 0x104c1d0840b081a 0xc0c18285050466 0x17243d1836901b6 0xf3418f83c907da)) (q (w 0xa142cf87208f47 0xfcc10b87a2850b 0x15423d1c13b07ee 0x1e8c32247df8946) (w 0x7bc14c85868f47 0x14cc23a81cd0a36 0xc7c28d86cb079a 0xa641f747e187ee))) (q (q (w 0xc14392853287df 0x16cc1a6472588ea 0x1e8c09d87e08b67 0x1f860a885b08f47) (w 0x1e8c3f1c13b07e5 0x1f9601984328f47 0x1f9e0f881ed0ed1 0x10ba3f4c40d0829)) (q (w 0x1f923f5c3230652 0xc1416847e58062 0x1fb6206841285a3 0xbd617b82f50699) (w 0x1fbe185830f0831 0x1fc612b84f10a85 0x15fa3bdc30f0ef5 0xa5416482b9037e)))))) (q (q (q (q (q (w 0x3bc04a808b0b62 0x5440ce815b01da 0x844106813b047a 0xae42f387de837f) (w 0x1fa426b85870b52 0x6fc2bfc7ef082a 0xfb41da83d30ef6 0x179e108820d0f46)) (q (w 0x1eac3efc32b0bc9 0x1dec15c86b68f57 0x135c387477b8f56 0x1dee3bd84150fd2) (w 0xae426b87ab0829 0x1dec19085550a9e 0x179c1fa81bf060e 0x83409d87a307da))) (q (q (w 0x148c2a941bf8422 0x10343f245e78572 0x1fce1b483808ef7 0x153a3fac4670a81) (w 0x1fde1e983f50642 0x73623b81cd0a69 0x22c04e85a30af9 0x6740ad80ed01de)) (q (w 0x1fe615c82c8813b 0x2742bf85870a62 0xf0c11e813b0fee 0x146c0e681ef0782) (w 0x736013800a813b 0xfb43d1809d037d 0x64c137409d8c7a 0x14c600a81a2837f)))) (q (q (q (w 0xa042bfc7f70b0d 0x16c23d1c2cd0596 0x7cc0d081510172 0xb3414a87a30ff7) (w 0x14bc16682a10596 0x14be16683c30782 0xb2c16682810549 0x60c2cd85b48f47)) (q (w 0x1fbc3b287e90fb6 0x1e8c0aa81d50342 0x13c0d345b5859a 0xaec165476582b6) (w 0x8f429785b50f47 0x2543f0452f813a 0xe022dac0ef034e 0x14ba3edc3690172))) (q (q (w 0xadc2a9452f8276 0xa843fd859c8fc3 0xb3416583ef052a 0x1c941a685cb013a) (w 0x14bc1fb83f3063e 0x312392c05107da 0xfbc0f987210b06 0x22c0d280310596)) (q (w 0x69c0aa80ed01de 0xfbe297809d0e4a 0xb4616883050b65 0x68420c81f30f99) (w 0xaec15245838502 0xb44140858302aa 0xb2c14a85b500a2 0xc7c3b2823d059a))))) (q (q (q (q (w 0x2741f683f707e6 0x154204ec3ef0a5e 0x4ec04e42d18a46 0xfb624a871c813b) (w 0x128a04ec09d0c79 0x27431c43ef8bde 0x14be14c87f8813b 0x160e10682110b49)) (q (w 0x16ce05c82b10b61 0x16d625381930885 0x1c7628285ad0735 0x161a392c17b0345) (w 0x149c2a247cd8bce 0x1fee277837a8ff3 0x128a3fec40d082d 0xc2429947ff8bda))) (q (q (w 0x200e29283009003 0x71a402c4950a9d 0x149c22284410406 0x151c2a1848709da) (w 0x20262288758900f 0x16f2223c4a7088d 0x1702405c3d3079a 0xdea2e0c3d3079a)) (q (w 0x1bfa406c369074a 0xda43e3480f88a2 0xfda04ec09d074a 0x8840424347868e) (w 0x204e05c82569023 0xb3240ac51d0a65 0x66c25c48178542 0x4620cdc4150ed2)))) (q (q (q (w 0x1d4042481980da 0xafc3c3481b8442 0x2e439382528f0f 0x27604e8638903b) (w 0x66a40fc0730101 0x12b20cdc40d092e 0x9c431448218666 0x209618a82d89047)) (q (w 0xb823f5c7eb07e9 0x11c0d94827806a 0xc8418e842e9053 0xb323f5c7eb1057) (w 0x107c1c042138426 0x20be2ac8512905b 0x1502418c4690971 0x13fc41748338ab6))) (q (q (w 0x11fc2a048358762 0x1e3e281878e906f 0xbc241cc32f05dd 0xe43c5483b8076) (w 0x20f623384128f17 0x2a41fc19104c9 0xdc07d405580aa 0x9b40bb484181ee)) (q (w 0x5c4211484384aa 0x114428848458906 0x41c221484789f6 0x103c21141078882) (w 0x212e22b85109093 0x2136226840f0841 0x2a3c9c2050f25 0x2146068884f81ae)))))))) (q (q (q (q (q (q (q (w 0x212a429c1950ec5 0x103c083484b8aae 0x144242ac4fb089a 0x153a42bc4fb089a) (w 0xc9c19648598936 0x11fc1cc884a864f 0x169e1d185a6865b 0x442425c0dd0e55)) (q (w 0x13e208ec11d0242 0xa7c3d34121881e 0x216e1d2839a8f4f 0x21761bd802506f9) (w 0x144a42fc13b01d1 0x81c0984513875e 0x1a361d6868c90c3 0x4c2431c07d0261))) (q (q (w 0x14041ce4865866a 0x218e1f1886290cf 0xcde1cd83370739 0xdf242dc4fd10b5) (w 0x18407948698756 0xa7c1224145828a 0x13ec228850e90d7 0xad622682b490db)) (q (w 0xe941cb80410735 0x143a437c4fd06d2 0x21c627e83a90aba 0xe72439c47f0845) (w 0x934211403f807e 0x21de1f1840090eb 0xe0c274841b0a1d 0x121416c48798d0e)))) (q (q (q (w 0xb9c1d0487b88fe 0xe9c056837c85cf 0x79c249487d86d2 0x2206207842490ff) (w 0xc4c1bd84ef0a81 0x51c20448838622 0x1c161508704910b 0x124a443c1430805)) (q (w 0x86425d488983ca 0xd6403680889117 0x12a625484cc86b3 0xe6a446c27b0a29) (w 0x6340da439b86de 0x223e2ad869c836b 0x159a448c50504dd 0x634135456788a2))) (q (q (w 0x3de0a380f69127 0x60a373c4ff0dcd 0x7840ba48958b2e 0x9c40b686ee912f) (w 0x226e03681109133 0x99a44ec1fd0959 0x9c0ba489f8a06 0x228e21081df1143)) (q (w 0x1a742a084ed0846 0x602452c55708fe 0x7d6217843303ea 0x952453c40f0be9) (w 0x22a611982750172 0x1fe60e386f30ff1 0x22ae1b680a70aed 0x15040f28287038d))))) (q (q (q (q (w 0x177412348ad8a86 0x59c11181b28bbb 0x123421348af80ba 0x229e22788a69163) (w 0x1aca459c31d05c5 0x22d613886b38466 0x9923c3c5030f0d 0x64c3b948b7857e)) (q (w 0x22e623384148ee7 0x1d8245dc695071d 0x153a45ec51b07a2 0x51245fc51b07a2) (w 0x6242234145815a 0x110c19c82ee888f 0x1d32461c5f51183 0x13ec2b3474d85b6))) (q (q (w 0x13fc13c85148acf 0x1ad614a86b4918b 0x231e18c81e70921 0xe0241ac27b1069) (w 0x2543a948c989de 0x223627f888c8ea7 0x1d7a465c2950489 0x1022030c061043a)) (q (w 0xc1c1e3475f8662 0x1f8e1e887e2919b 0x1fdc18e84d90da9 0x1dce2818772919f) (w 0xb32149c2390525 0xd5426a48d18276 0xc6443f48d3890a 0x216e1b4885a90ff)))) (q (q (q (w 0x482083c4fb020d 0x1414425412189f6 0xcb62ab832c9097 0x111a44dc14f1135) (w 0x13943d4444788a6 0x1df6281877c8f53 0x196032800700cd 0x1bd2033c4571149)) (q (w 0x13bc41646f5881a 0xac42a185470fe2 0x9c412482d8172 0x1fc42a384ef0702) (w 0x1a9e05c82b10d4e 0x4623f8c7670c21 0x231e2a388a5918e 0x68a46ac1610491))) (q (q (w 0x144246bc17f0096 0x151a46cc4ff04f2 0x9d434f48db862a 0xd9c05f83908d3f) (w 0x237e0fe882091bb 0x1fa2470c0bf071d 0x1d7c20248e388d2 0x23961aa84068ebf)) (q (w 0xdea42cc4d910b1 0x4dc10948e78746 0x14841ea854e91d3 0x23b60a4812a91d7) (w 0x161a477c5bb05c5 0xc02478c3d507ae 0xe02479c35706a2 0xc1c1f948f589e6)))))) (q (q (q (q (q (w 0x155c28748f787ea 0x116c46248f989fa 0xe941d7861291f7 0x23342d585d291fb) (w 0x233633c826a8b57 0x103c0c6844f0885 0x240623f856291ff 0x15e602985650af1)) (q (w 0x16460b185710b21 0x240e39085970301 0x1552482c3d70aa9 0x15d417c490787a2) (w 0x6dc00d81b09213 0x243627885409217 0x243e0f381e50231 0xf120ffc27303fd))) (q (q (w 0x16422e8c5a30ba2 0x16461228247002a 0x126c2a7831f096d 0x1a662b486989223) (w 0x224a489c15f0489 0x146c33d48938a06 0x245e28188fe922b 0xbba48cc3d10ce5)) (q (w 0x11c42c3491b8076 0x247616d87ca88e3 0x9ba477c57511dd 0x140c22486858d0a) (w 0x108c4508420923f 0x248616b84269143 0x1dde11982730eed 0x2172473c36911cd)))) (q (q (q (w 0xa74489492386d2 0x161a492c9031227 0x9e43ac492783ee 0x24ae09d82ca9253) (w 0x3d2496c2a10b0d 0xfa1cec39d1076 0x90c166403f8086 0x13fc13d85129077)) (q (w 0x24be28d85348a27 0x1dc2498c29f0fa5 0x54412549338782 0x24de0568382926b) (w 0x24e6236846b0b0d 0x5d249dc03d05e1 0x26446a493d8046 0x25061168244927f))) (q (q (w 0xf4e1e9849f0a9d 0x250e0aa8211034d 0xdb411d80d10e85 0x5fc16f879a8e87) (w 0x251615c82d082ff 0x216618e88590719 0xfcc1fa83c10f69 0x2fc0608574928f)) (q (w 0x147c14d85348aeb 0x2526184847c8a3f 0x141406d83e10d91 0x252e02082ee8d93) (w 0x12da4a6c1230101 0xc1e2378533060e 0x14ce15d82b90b49 0x1b924a7c3071016))))) (q (q (q (q (w 0x135c21846e5816e 0x254e24b876112a3 0xf0c1fb83090a71 0xf0c1a345398b7a) (w 0x15942be809a868f 0x7cc0fb84308137 0x15f611d87408acb 0x1d0602580c101d5)) (q (w 0x2556194831f0975 0x138a3aac1370ea9 0xc943bc49578772 0x12f24acc3d7071a) (w 0x11dc29a495b8562 0x257e01a81a292bb 0x15144b0c5190a9d 0x259621686e292c7))) (q (q (w 0x92a118c5710461 0x25724b3c29d02be 0x9cc358495d8542 0x5940d046b18156) (w 0xb740be858682cb 0x225644a872082fb 0x1af64a9872d0d79 0x9a2396c1950889)) (q (w 0x25a627285190fc2 0x69a298c00f0a61 0x92a007c00f002a 0xbe200ac153053a) (w 0x15542a983250a42 0x25b60e781a692d7 0x173412581d508f5 0x12742aa447b82b2)))) (q (q (q (w 0x25c6039804492df 0xa0629182810aa5 0x1e8214dc29b1281 0x11fc34e8295126a) (w 0x1e86017895e8a47 0xe44018802b0345 0x7c44b47a18f42 0x250611f84e2912f)) (q (w 0x1f124afc4ed0841 0x22c34c47c583a2 0xc64487849092e7 0x129c10449758a8a) (w 0x25e60c9822112ef 0x108a4bac9750231 0x25ee22c81690906 0x22024bec4db0489))) (q (q (w 0xa742d24881889e 0x344005497f852e 0x260e14e85869303 0x202440c16d1101) (w 0x46408f86f3043a 0x3b24c2c0690222 0x2a400540498092 0x8940e3409f813e)) (q (w 0x40c0e34987843e 0x1bcc08c811300d6 0xafc15e81c69313 0x263648785449317) (w 0x71a4c7c1df0a8d 0x17d23c4c6f30f12 0x15424c8c89309ea 0x1db447f4993893a))))))) (q (q (q (q (q (q (w 0x91247fc503114e 0x12cc163499583a6 0x14d414885330aa2 0x101a29ac51b053e) (w 0x71a4cbc55b069e 0xb1a386c98b0e1a 0x127425c499983de 0x262c379898c9337)) (q (w 0x13b427a826f057e 0x1db415f8860931b 0x2642430c5f50886 0x11fc4af499188a6) (w 0x15524afc83708b2 0x16400547718ee2 0x91c0e88162933b 0x32c07b41638492))) (q (q (w 0x1154460844481ef 0x230648d81b683a3 0x1db419c81c7044a 0x115433c85f5040a) (w 0x9ac11c84f504ca 0x5a4397499f89fe 0x2686253844282d3 0x265a4d1c3570601)) (q (w 0x15c3e749a587c6 0x269e2ad88368f9f 0x124a4d4c48b038d 0x9624d5c423062a) (w 0x20ba055c0ab0e4e 0xc4c44242598762 0x1f3a1d8c67d0a82 0x11bc23847cf8446)))) (q (q (q (w 0xce44c388c088e3 0x224c4c882390cf2 0xaec4cc482f831a 0x2306107899a910b) (w 0x7424c8c18d133d 0x1dac0054999831a 0x267e22d85149337 0x246a3efc7df08f1)) (q (w 0x4dc33b491b8672 0x26b615f826e8cef 0x26624d7c18d11fe 0x414088499989fe) (w 0x74627d81d09363 0x242616f82dd1211 0x26ce2a284890601 0x3fe07f858b0b19))) (q (q (w 0x26ba2c5c5710a65 0xbbc22449af8a06 0x26de0268738936b 0x13d411c89a1038d) (w 0x2686281898b04de 0x201a4c8c2791321 0x1d72223c4470de6 0x240a403c0c105be)) (q (w 0x50404049b9842a 0x26f640281069377 0x183431384fb04b1 0x215c32942598c56) (w 0x2f435e49bf8caa 0xa5412546bd871e 0x92c35a85cc9383 0x270e10386ce8d6b))))) (q (q (q (q (w 0x1e1a4e2c0770105 0x270c22249c78456 0x8e412e8679038e 0x124624885449387) (w 0x71a4e4c4d70ec1 0x16d42a389cb890e 0x27362a184ed0a4e 0x1bca4e7c4510c85)) (q (w 0x252c4d049d18326 0x50c0c989a50d5a 0x140c466494b8de6 0xa4e14981c6919b) (w 0x228421181d709a9 0x22840eb842293a7 0x275e065826e93ab 0x13b429385b5038d))) (q (q (w 0xacc253894a93b3 0x262c098494b8de6 0x277606580f493b7 0x6fa424c44b1091) (w 0x14644de49df9316 0x25842a149bd89da 0x12b403589c492c3 0x27160a08821038e)) (q (w 0x270a4f0c98b0b5d 0x270e4f0898b09ea 0x278e028813701dd 0x26a24f2c57112fd) (w 0x262c14949a98a4e 0x1502149c5450916 0x13b445049e78912 0xc243e149e98a82)))) (q (q (q (w 0x27b602580ec93d7 0x19f24f7c0bf0ae1 0x26a42a349f18626 0x15024d4c6f30a86) (w 0x123c2a349f193e2 0x26b24f9c6f3038e 0x263c39749ad8326 0x77c213472f8916)) (q (w 0x27d62a684ba931f 0x9124fbc20f12fd 0x270c4ef49f982a6 0x140c207872f1352) (w 0x262c0df87f88e5f 0x140c4d641bf8a06 0x26d24d6c4f10ff3 0x1f603e8079040e))) (q (q (w 0x234a4dac3a31245 0x140c2da48d38ab6 0x1eae0e787aa8b6b 0x25a203ec20100f9) (w 0x114c417496989e2 0x216618f8858905f 0x111a4c6c4e71319 0x217416c444788a6)) (q (w 0xdec18a85170836 0x13942a083ab09d2 0x1a9a28bc5590eb6 0x5043e746a7905a) (w 0xa4e37982928eb7 0x214a3e7c1411309 0x16c02a482d8ed6 0x270e4f584ba930b)))))) (q (q (q (q (q (w 0x150c2a385271395 0x140c43049cb8de6 0x13c41374861831a 0x125c47749df89ca) (w 0x1e4438649eb8936 0x16c07a470d9316 0x1e460a1840680b7 0x19fa4fdc351080d)) (q (w 0x27f6204840506aa 0xbba4ffc55710d9 0x13d41344a018956 0x228c42444e789ce) (w 0xadc2aa48a3881e 0x1ab427a849504de 0xe3c16d80bd088a 0x280e1e885030daa))) (q (q (w 0x150a417c277105d 0xf5c4774a0589da 0x282610288fe940f 0x282e0de82970b21) (w 0x2732506c5031399 0x18f40ac85031382 0x1b624e0c62f0c46 0x1b6633a854f0fee)) (q (w 0x27064e085570c85 0x283e321874f0c75 0x272a508c94b1399 0x1ad24bcc60112f2) (w 0x273c4e046b582b2 0x273e11782489383 0xa742c185331255 0x13c2b84a13852e)))) (q (q (q (w 0x1b140778a130096 0x284e09d8159139e 0x24ac2b880150a65 0x2856027804b139e) (w 0x3a250bc5330595 0x15c450b4a19817e 0x12c0278a1502a6 0x3bc09d8a190432)) (q (w 0x92c0b085dc942b 0xedc1c64a1992ce 0x22ce2dc85bd1166 0xedc50dc0c1071d) (w 0xb2250ec5bd1166 0xd0450e4a1f8a66 0x188c509863c9443 0x15643a74a138c5e))) (q (q (w 0x18ec2ac8a0e9447 0x194a512c643141f 0x2892513c6611446 0x1ad2512ca130a06) (w 0x119431e863b0ab2 0x289431786231426 0xb40c149c19382 0x27064e086108307)) (q (w 0x1904509c13b1429 0x113427d8a0f00ce 0x13dc3c349c19382 0xb5c05b83810f12) (w 0x100a512c9e110a2 0x2704321435186a2 0x2706308862f0c46 0xe0a374c0a50dd1))))) (q (q (q (q (w 0xb5c21e8a298046 0x285e2c18a169457 0x676166819d0495 0x1502516c3d112d1) (w 0x2784516854303ca 0x141c13f80e9017a 0x2172517c13b1382 0x8ec0ca800b0766)) (q (w 0x140c134826509ee 0x1512518c50704fe 0x28ce4f086f3090e 0x28bc1f58a2d0ac6) (w 0x2f413f89e10382 0x28be4e0850701d2 0x173631a85cd0cbd 0x23ba51ac8cf07e9))) (q (q (w 0x27ac45d48ef864a 0x28ba4f5c3d10726 0x7944f04a2f8276 0x185a51bc5430a82) (w 0x77c125884902b2 0x28e62438545052a 0x155410683210f99 0x16bc15b82cb0d6e)) (q (w 0x23dc51b85631472 0x141c1e88a2d07ea 0x28b6306801507d6 0xdec2a282931049) (w 0x9ac35c83b309e2 0x46405b800b032a 0x70403582b30e8a 0x4d409e89e10bee)))) (q (q (q (w 0xfac2838385145a 0xc944934a2d8a06 0xe4c45d83650cea 0xf442f388f7071e) (w 0x1bcc4e38246864b 0x1a405b8119052a 0x35c06885f70016 0x2f41928135027a)) (q (w 0x183c13f8015145a 0x71a493c5070c1a 0x12c44b149c78326 0x1e8434c44b188ce) (w 0x27045178926945b 0x17e40a489fa924f 0x9a41e482b70eaa 0x14944b4862d0602))) (q (q (w 0x150c243848f09e2 0xa5c50b4a2f8a8e 0x13c00a819d0ae2 0x5607780c1017e) (w 0x14cc16489f70595 0x18bc00a8622833b 0x64c4d4401581d2 0x1ad44d4865293ef)) (q (w 0x173250bc9e10382 0x121c245833f0de2 0x9ac1e48719080e 0x119c27784f112d2) (w 0x140c2a38a050a86 0x8ac4e8826a8b9b 0x285c2e68295048e 0x141c13f8503026a))))))))) (q (q (q (q (q (q (q (q (w 0x13b4265878a8de3 0x89c0058081010a 0x158c05b81231466 0xacc0e08119022a) (w 0x2784518874500d6 0x140c283827f0c02 0xa4c0ac865e8997 0x9ac11584f10492)) (q (w 0x46405b800b032a 0x27840e0860700d6 0x279238cc7450a06 0xb1c2a284671182) (w 0x99413582b709e2 0x69c0d2815702f6 0xacc28187190432 0x4dc265855b13c2))) (q (q (w 0x1bc4283827f026a 0x2fc3a08927070a 0x270405e801501ca 0x11943c5808081cb) (w 0x13d42a2829303ba 0x1cc135815789e2 0x156c05b800b032a 0xacc03585cd0232)) (q (w 0x27842fd81c10e8a 0x2f40728631026e 0x2704283827f124e 0x3962818015026a) (w 0x243a0d2c7870de5 0x1e1c0e3800b016e 0x151c2a184f10a4e 0x1a0450383908b9b)))) (q (q (q (w 0x91c4e8c4e1045e 0x35c06885cd052a 0x9fc49386f10852 0x13c3a08015026a) (w 0x270428380e501d6 0x9240bd86ba8b9b 0x2a35dc1590e52 0x13c405b826b032a)) (q (w 0x18f403582930232 0x1d1438c86bb0ece 0x27840e0850300a2 0x132c2ad89e10566) (w 0x14409a850704fe 0x1a405b811880a3 0x3443b3800b0997 0x2744123829501ae))) (q (q (w 0x249c1c285cd00a2 0x13c3a08015026a 0x270421480e501d6 0x156c0ab40518c5e) (w 0x6540398a2f04d6 0x1ac08c80b70016 0x27843a281c10566 0x20a072c5030a0e)) (q (w 0x444082811f11e6 0x3ac03480b7008e 0x17e407280bd10a2 0x249c0288627026e) (w 0x4d44e0850704fe 0x1dc0984015802a 0xcc4043405187c6 0x109a072c0770262))))) (q (q (q (q (w 0x184208fc48905a6 0x115446c4015802a 0x2f43f089de82af 0xf4442f8519031a) (w 0x1042fa45cd8a86 0x5e22fcc4551332 0x6c60d8890b03c6 0x99c0d881dd1315)) (q (w 0x13b427a840f0a8a 0x115413c89910bf2 0x6c60c68503070a 0x198235dc4870ac5) (w 0x25fc2b881611202 0x91c35d81c703d6 0x8ac11c85450492 0x7ae281826f13be))) (q (q (w 0xf4424386f90a89 0x7ac15b898b0ac6 0x63405e80bf0182 0x6c409d80e90b9a) (w 0x15b413741b1802a 0x91c115871103d7 0x173644e81b28adb 0x634281813b0ad9)) (q (w 0x7ee0fd81c68adb 0x540d882950ad9 0x196422a8a0e8363 0x18bc00a85030362) (w 0x15b61078a188363 0x1db2330c55902ad 0x13c422185f50ff2 0x6342818543140a)))) (q (q (q (w 0x63428188c28d77 0x198633086428de3 0x232237cc8210885 0x229408c85450042) (w 0x1f3a38cc143016e 0x19840d84729816e 0xaec4c141b1802a 0xd9433a82470fee)) (q (w 0x179c47b84e109b2 0x20a2330c3d11406 0x208616680ef0416 0x208409d813712f1) (w 0x20a60c6824b02a2 0xcfc35f87111341 0x18c409d83d107ea 0x283414a818d1052))) (q (q (w 0x3a416185508d7f 0x1db410289df017a 0x146422185f5092a 0x6342818543140a) (w 0x17d43a686ba9053 0x20a412384e1140a 0x6cc02e88508e9b 0x1804379821d0ff2)) (q (w 0x544410813b026e 0xa54123824b0456 0x1aea3a6c18d0e9a 0x14ca414c13b0e22) (w 0xb2450e889d842a 0xfd447b8341059a 0x4ec21483d10fc6 0x18c431a8829052a)))))) (q (q (q (q (q (w 0x198235fc6bf0e9a 0x2082330c18d0276 0xfb4221474d926a 0x1514276851913be) (w 0xfb628189a1090e 0x4dc02387cf0c01 0x214407480eb016e 0x19840c683ed017a)) (q (w 0x1bcc11489768cc3 0x208409d81370c02 0x198414a824b02a2 0xd9436c4661831a) (w 0xf4447b8a0309b2 0x12bc33086310276 0x1f3a330c18d0852 0x5bc21e46d980ba))) (q (q (w 0x19842b14821881e 0x540d886bf0a0e 0x1ab433c86848cc3 0x19d42a782b7092a) (w 0x140c1e88a0309b2 0x814506876c8d0b 0x28144ef84430bea 0x1afe0c685030a86)) (q (w 0x151409384ed10c1 0x7840f18829822a 0xb2c10581b302f2 0x9bc4d782b70e32) (w 0x5e60a1818d0a06 0x17d40a883390b99 0x8ac27a86790492 0x11c0bc85cd831a)))) (q (q (q (w 0x1d3414a86bf0ab6 0x63407480ef017a 0x17d402086f082f3 0x1afe1c286bf140a) (w 0x17d23a6c4ed1159 0x6cc3a684431236 0x1fe415b82c70416 0x1d360c6850304de)) (q (w 0x101c35684c511bd 0x11c1e482db0366 0x138407586810722 0x131405e874c898b) (w 0x91c125822b02a2 0x6341c286bf052a 0x105418688f0898b 0x8fc3988993082e))) (q (q (w 0x1eda35fc4db09be 0x1274460890511d6 0x23542ba87090e42 0x2fc4b382970d7e) (w 0x15b4163474d8182 0x180a2b6c0c10e9a 0x15143ad8467082a 0xf2443084ed0016)) (q (w 0x105626f823f0e62 0x15b6301856d0c0d 0x151404484ed0df1 0x140c0d981e303c2) (w 0x2a37cc223031a 0x22bc37c80570e8a 0x1fe42b6898b031a 0x140c13789af056e))))) (q (q (q (q (w 0x76c41446f9831a 0x105412441db83ba 0x76c0d981510496 0x63415b87450e32) (w 0x1be407580471316 0x140c0c6826f135e 0x17343c586f083b7 0x76a20ac50309ea)) (q (w 0xe1420a87f90de6 0x2c410871883b7 0x6d220ac0d101ae 0x2c130898b02ce) (w 0x1bca0dac0d701a2 0x6cc16d86ad03fa 0x92c27081510722 0x11c20a8295048e))) (q (q (w 0x6340ed80bd01d6 0x1056504891683b7 0x4dc262855b03b5 0x28420bcc179026a) (w 0xe020edc5030ab6 0x1d4409483150216 0x19e448685f5040e 0x262c3fc84f509ee)) (q (w 0x6340a182b30de6 0x1ca42fd44c58d76 0x3ac09b800b008e 0x2f438880d701a2) (w 0x2c3ad85fa8b9b 0xadc4c587190eaa 0x634281826f135e 0xdea37cc7450c6a)))) (q (q (q (w 0x21841fc867f062a 0x13c427a84f70a8a 0xdf237cc1430df2 0x81c1fc81290216) (w 0x13d427b867910c2 0xacc379898b037e 0x6340a186f90a7e 0xe140ed85cd098a)) (q (w 0x8b435f410b82f2 0x520bcc24b0492 0xb62085c6610216 0x13bc1bd885d13e6) (w 0x9bc3fc82bd115a 0x1d5c48641db8a06 0x158c0ed84f109ee 0x1ca430041db8a0e))) (q (q (w 0x4ec09b80470016 0x35c06880e901d6 0xecc0c681db017a 0x4520edc507070a) (w 0x6b4379806b129a 0x9ac3fc898b0356 0x13160c6850304de 0xc0229fc7550c81)) (q (w 0x27cc29287a905d2 0x1122e6c6f30a86 0x45427c8123086e 0x151445281e706ee) (w 0x1c418043778286 0x14ec3d481e905d2 0xd8c04744378a4a 0xdec07e823f0ae2))))))) (q (q (q (q (q (q (w 0xb6408a8a1912fe 0x119c24781e71182 0x173421b854506ee 0xa40bc80eb0022) (w 0x181c301800b0ada 0x1d1437984c50e32 0xaf43fc844f0286 0x9ac0d681ab0352)) (q (w 0xadc29f898b0392 0x114c281818d04de 0x5e64bf8a1881fb 0x3ac1ff80850ad9) (w 0x454023837b0246 0x123c0f381af05b2 0xadc12d898b03ba 0x1eca091c14309ee))) (q (q (w 0x2c03d803d00fa 0x140c1c281230262 0x8ec27a8453031a 0x20941bd83f90286) (w 0x27ba091c4f7089e 0x3a40ce802911aa 0x4dc00586410c7a 0x15142a187190246)) (q (w 0x92414a829d02a2 0x8ac278823b048e 0x3f6227845301fa 0x48e15d82c31431) (w 0x2c05b87cf0bf9 0x11c09b80d101ae 0x3f405e80e901d6 0x227416640fd802a)))) (q (q (q (w 0x3f431741a98592 0x54227845303b6 0x105a00ac1b10216 0x6ec4bf40138026) (w 0x15c407ec19d0352 0x3f41a088b28217 0x54308419d87a2 0x6ae1168246802b)) (q (w 0xadc22484f5113d 0x22ec33a82db092a 0x6b6281838f0726 0xb32052c0a50ad5) (w 0x6be14e824b0396 0xc4419788f306c1 0x19f418987908363 0x6244e541db8a82))) (q (q (w 0xc044c388d28313 0x149c2928443094a 0x77622984e509da 0x1c6c18083330891) (w 0x101c15983110362 0x13bc2928381118e 0x231c4f882ab09da 0x6c62818143080e)) (q (w 0x6240ee894b0a85 0x104430418988a6 0x113c20788a70de2 0x110c19c830083bb) (w 0xe0438d82d3088a 0x139427785270a4a 0x7720f3c44f081e 0x284212dc1b10286))))) (q (q (q (q (w 0x62412d43418a06 0xf2400a8095070a 0xe141d986a48313 0x134c06b883884b7) (w 0xacc10f84a71342 0x114c4e684471396 0x1cba10fc18d0a06 0x214410386bb0212)) (q (w 0x208448b88ff082a 0x62410f825b089e 0x5404a83850792 0x1464402891e8213) (w 0x14643f084ed09e2 0x13dc093826e8313 0xe0408e811109d2 0x150433e83150632))) (q (q (w 0xacc155871b0312 0x1a940d883fb118e 0x125434b4127812a 0x6c6453891705b6) (w 0x87a093c015024e 0x96a093c127070a 0xe14093821f0362 0x4260848015012a)) (q (w 0x13c40d28143118d 0x704512412783b6 0x49c0d2c9a90286 0x17c20d8c3c9012a) (w 0x13241a041db82b2 0x269420388030a82 0x6c4103c14311ca 0x9fc00a83850792)))) (q (q (q (w 0xc5c08e81be8363 0x13c4401853d0702 0xfec46382b309de 0x27820dfc3e30d4a) (w 0x150433e8319023a 0xfec46382b3037e 0x25409380950d4a 0x6fe1698300824f)) (q (w 0x472093c1a5024d 0x200c4b48381062e 0xc04242854109de 0xe1410383e307ba) (w 0x272a0d2c015012a 0x69409342078326 0x18ec00a827f0362 0x288407e41278212))) (q (q (w 0x114c0c68684834b 0x4ec47b81a48363 0x25412d41a587a2 0x1e1c149421f87d6) (w 0xecc1be84ef09ee 0xfac04a8385043e 0x1f8c0d283f4843f 0x27820d2c13b07a2)) (q (w 0x6b42a180bd0566 0x87c1e882070312 0x49c00a810904fe 0x304070810a8213) (w 0x2322085c0970132 0x464038854505b2 0x1bcc3c48719114a 0x1b6400541278286)))))) (q (q (q (q (q (w 0x70438680d701a2 0x6b60a185fd024e 0xf240ee8095026e 0x15c210fc3850286) (w 0x6b407e810b0092 0xf2404b8099012a 0xf240ee821f0c82 0x6b2024c3850286)) (q (w 0xb6c1be88a707f2 0x4dc1c7839306c6 0xe4a0d6c09501c2 0x42c2b880ed005e) (w 0x190407e80970132 0x992024c049035a 0x1242b141ad8082 0x1112024c0150212))) (q (q (w 0x13d433c80d71402 0x140c0c987870f2e 0x65406b804483bb 0x2c03282e900f6) (w 0xe04037806b037e 0x13bc2928119014a 0x1ee14986f30f12 0xe04052c2d70015)) (q (w 0x1e5c27b823b01ae 0x49a03dc07b0f0e 0x50c03d846503ba 0x6fc3c3812680f7) (w 0xf741be838309ee 0xe1403d83f907c6 0x9fc00a8563012a 0x18ea024c0490212)))) (q (q (q (w 0x12608480490ab6 0x1ee1f581b10ac5 0x9a447b82b712d5 0xe3c05e80e10aea) (w 0xdf427b83630daa 0x26404a83850766 0x9fc28183d107d6 0x54084804900f6)) (q (w 0x1ee0a189968093 0xe4c45d804b11dd 0x13dc3fc404b81da 0x126024862e8213) (w 0xefa093c0c113d9 0x6d20d8c52506d6 0x13d447a889f003a 0x63442880d703a2))) (q (q (w 0x11541c2899104f2 0x7460248015012a 0x15641d582b50d49 0x87e41d81a683bb) (w 0x5404a81dd0c75 0xb3c41e425b8092 0x102c47a85410557 0x289c0e085b513b2)) (q (w 0x155c22880671396 0x13ec283809504b6 0x96e0e880150092 0x25c04c813b0095) (w 0x12e214862307a2 0x54025810b0c81 0x1cda00ac25b03a2 0xf4434289bd0326))))) (q (q (q (q (w 0x96c00a855708a2 0x27fc0ee40158092 0x5431740498756 0xb2415c8582802b) (w 0xd941c7404b859a 0x54308410b87aa 0x7464b989ea802b 0xe3a0eec1411311)) (q (w 0x26e04d897306ce 0x3da12dc0ad0029 0x744ee431984ee 0x26a415f89de8683) (w 0xfa21b1c8c70a86 0x4c42248105067a 0x262c03e86cf0d36 0x26341b182b30de6))) (q (q (w 0x1a4c18c43638a06 0x112425586f28633 0x106c0df8545032a 0x140c3c5803b08ca) (w 0xe0c0a680f50016 0xdac1b684f309de 0x74348437786fa 0xc64065838306ee)) (q (w 0x18ec12d80150d26 0xc66039808284b7 0x1d7c2e383550601 0x156c1d683778812) (w 0x5412d83bf828e 0x150c4d689ca87f3 0xe0408481c687f7 0xe02010c02100de)))) (q (q (q (w 0xba42778301062e 0x131c26184490a8a 0x2c0ca83ed131a 0x40c08283fb0042) (w 0x2b43a281190226 0x76a010c503052a 0x20dc2a0865308ce 0x1ad43e885d480df)) (q (w 0xfb634980148213 0x5642ea87530495 0x102e313865307ff 0x151412584ef0fad) (w 0x112c42488a302a2 0x86010840b08fe 0x5c3d0869913a1 0x175412584e1045e))) (q (q (w 0x82205c1590d9a 0x32c1c2882f07da 0xcac1f74021802a 0x5409f802087db) (w 0x52010c25b07f2 0x96c0108631077e 0x96e16c837a8043 0x10241d8888309de)) (q (w 0x156405880f1089a 0x13ec02485171446 0x3e2024c3af13fe 0x8640ac80cb0f92) (w 0x115422682590ca6 0x37c21486e704f6 0x4fc1d789ff0cae 0x5401080490c62)))))))) (q (q (q (q (q (q (q (w 0x12605688c68043 0xf442a189f70311 0x32c0c983628163 0xb40e840f19352) (w 0x69c0d0822f001e 0x62610c82450496 0xdea0e8c36b06f9 0x112c451424586d6)) (q (w 0xe321b1c47f04b3 0x1f442e743b189ba 0x4a41dd8130877f 0xdea072c07501ca) (w 0xeee2a0885d104a 0x277c11588cb0a85 0x14241dd43ef84de 0x6fa1ddc4e509d2))) (q (q (w 0x105641b895f0a4a 0x12940df8525106d 0x10de23f8855109a 0x1be08484ef00dd) (w 0x119c1c082cf0b9d 0xa542a1854709de 0x1ad404a806f088f 0x137c45c883280df)) (q (w 0x56408486cd09de 0x111e35a8095088e 0x11961c080950a45 0x123e213893d0701) (w 0x5a44c384a9038d 0x116423f84ed0a4e 0x1ee1f1807a8953 0x105212dc85d04b5)))) (q (q (q (w 0x13b443a44158952 0x20dc196869d00ce 0x96a033c45708fe 0x20943fd425b89de) (w 0xe0a196c5470a86 0xc02155c6870556 0x171c24284c910ee 0x12140878546890b)) (q (w 0x143c20683770556 0xaae1d585170776 0x27fc15584470c55 0x220c12d42ab8756) (w 0x1394511437793e2 0xeac43c8868890b 0x14943ce82448953 0x150c20d87fa848b))) (q (q (w 0x279c180441b8a8e 0x130e0df837b09de 0xeac2a1841b0909 0x160c3d085708837) (w 0x1384116822f002e 0x56436685d50496 0x13160108654890b 0x131e3bd84e11249)) (q (w 0x1f5400b80970135 0x5fc3f4830d0d6a 0xf4431181590dea 0xafc367844882ff) (w 0x26344e5807d094e 0x32c09f8207015a 0xe1431580150a06 0xa54205407d847a))))) (q (q (q (q (w 0x5406580df07f6 0x8f40bf807d0c7e 0x1f4037862680fb 0x1a9c317406f8c7a) (w 0x5fe10682ca80fb 0x1fa2037c06f00f9 0xb3450c87ab0482 0x26e007809a840f)) (q (w 0x8c4106c04f1285 0xaec0bf4241850a 0xcfc10584d082ff 0x4c21fdc3f5059a) (w 0xcc41a985f70196 0x275c2fb4131866a 0x13444d481f90442 0x4d409d813d0262))) (q (q (w 0x153c15b849507f6 0x11940df83d10aa6 0x13bc272847f121a 0xa5441b85250a32) (w 0x1bc353862f0d3a 0x5c516406f8c76 0x1384117868101c2 0x17540ac86cd0496)) (q (w 0x4c61df86b4802f 0x86432f84850c69 0x12d447585bc877f 0xefa0d4c2cd0352) (w 0x233c0d4862d0d4e 0xf4416683f511ee 0xefe35386348353 0xf4431780170c79)))) (q (q (q (w 0xa5431181a907f7 0x1b52205c06f0d4e 0x161c45983650066 0x71c0e483250a66) (w 0x1254315891f0326 0x154c2a78761056e 0x230427885190a4e 0x12c44678543140a)) (q (w 0x179c1f983f511ee 0x4ec024860c864b 0x18b439d8325026a 0x4c41df4049870a) (w 0x16643e241318cbe 0xcc0ce88b3054a 0x16ac1b286d5071e 0x154c16081310ec2))) (q (q (w 0x150c23384ef0a32 0xfd447b88cf0a8e 0x14b40d4817f07e6 0x4c61e885e70092) (w 0x154c16186a707f5 0x4c41e885430a32 0x126037840b0092 0x4c63b084d90d79)) (q (w 0x150a0cec6a70029 0x170c1a641a98ff6 0xfd447b8533119e 0xb3410882170592) (w 0x18b414a82a587a2 0x4cc02a8082864b 0x41408683e90662 0x1c344c587450252)))))) (q (q (q (q (q (w 0xacc4d480750196 0x4ec09e861b0c0e 0x1bc1c28325026a 0x1cf431141298092) (w 0x12ea099c129052a 0xc9624b87951292 0x2b41c280f10c7d 0x54c19585e5064a)) (q (w 0x179c208852d0312 0xb1c02482bb07a2 0x4d409d86230432 0xa54094806f0266) (w 0x1862078c6a70c5e 0x1a9c00a827f0262 0x4cc09d83d101e2 0x1902078c5070252))) (q (q (w 0x2c431f412980de 0x4a41e88961092e 0x27a2024c04901e2 0x10a43ca846708c6) (w 0x13bc3fa40b18a0e 0x1952078c10903b6 0x3c432980210162 0xa5435382b30c62)) (q (w 0x189c03786570432 0x1e5426240b18092 0x189c32b821908ce 0x18c40378049047a) (w 0x2c402486a70a8e 0x1be4c280e48093 0x170c2b889b705e9 0x1adc15d813b12fe)))) (q (q (q (w 0x2c61b2838f017e 0x1ce2078c04f0ae9 0xb741cf4109809e 0x1722099c4990253) (w 0x1eec1f983f10272 0x69c016809a8273 0x26e0ac847b0dc6 0x1d14072806900a9)) (q (w 0x32c15f82211036 0x2b44ad85fb1312 0xcfc2f385830136 0xfc42ef8135027a) (w 0x1eec2d185bd07e6 0x37c31183850a5a 0x60a0c4c3eb095e 0x250c2f781a10b36))) (q (q (w 0x60e38784a302aa 0x684046815b0461 0x60c206842d09c6 0xcc16282c3002e) (w 0x5e15d838f071a 0x25fc16089651165 0xfd41f982bb054a 0xac409f84bc8307)) (q (w 0x60c056862f03b7 0x148435b88eb002e 0xe341c780330bce 0x12bc311818906ca) (w 0x135c206870e8313 0xc2c209823182aa 0x1062161c30f0fde 0xc2418284130462))))) (q (q (q (q (w 0x188c0c482c307e2 0x256c3174189895e 0x17842c1809b015a 0xfc41e385d30b8a) (w 0x12bc06f86230a5a 0x4d42f382f705e6 0x1b52118c189146a 0x8c418e83210d2a)) (q (w 0x12428385630312 0x256a0c4c3d107d6 0x26c30782318172 0xfcc2f381350b06) (w 0x168c3dd85bd0bbe 0x624311852d0272 0x179c00b409b895e 0xfc41dc854f0aa6))) (q (q (w 0x184209cc36507ea 0x85c3d242c58312 0x103450e87fe8663 0x5fc0c1824109c6) (w 0x2fc2f386b711d6 0xcc1f983b9058a 0x4e41b2838d071e 0x4e631184af0136)) (q (w 0x148435b801711d5 0x26c1b281390bce 0x28d400bc4af0c46 0x186424f81288137) (w 0x4d409d8231002a 0x5e0c480170136 0x183c18483050b9d 0x4ec161823107e2)))) (q (q (q (w 0x5c17988f7026a 0xf4425781890c46 0xfac02485070ac6 0xf4451a40178c7a) (w 0x4ec05882a48137 0xf441b2838f0182 0x258c24a84ce8253 0x112c207836313aa)) (q (w 0x7dc251413988fe 0x6820c4c54f0307 0xb04216842b1282 0x18bc09c82a50c7e) (w 0x1adc47586b1071a 0x26c2d583650772 0xfd447b833f0c46 0x158c00b852d07e6))) (q (q (w 0xf441f580490a0e 0x90625785628273 0xfac02485070272 0x14b451a87ba8273) (w 0x13bc2a242a591ee 0xb0e31782b10f8e 0xe141d986110252 0x11fc1fa83eb0a0e)) (q (w 0x188c2b183f3054a 0x5c1f580490a0e 0x12428382410272 0x39200bc3d107d6) (w 0x262c03741298442 0x70411080cb0e8a 0xe142fe80ad03ba 0xfac00b813d026a))))))) (q (q (q (q (q (q (w 0xfac02485070ac6 0x12409d86108093 0x1844c44017802e 0x84c17a4049815a) (w 0x15cc2ce85bf12fe 0x1c3a030c5810b0a 0x2340d784e30856 0xcc03080c30116)) (q (w 0x23ac1c7838d0576 0x1eec1b285210d6e 0x28d425780df0bce 0x18647b83f307ea) (w 0x1884037c6b30c5d 0x5c0cc852d00c2 0x32c0a285fc80c3 0x184045c13d04ee))) (q (q (w 0x1242fe4061802e 0x5c3208349027e 0x22c1fa833f00c2 0x10ba024c3d1002e) (w 0x1842030c4dd070e 0x2642bc408b8092 0xe3c07480ed06ce 0x1eea046c39305be)) (q (w 0x23dc1f9838f06ca 0x2361fa808d0686 0x13741b287eb0b55 0x116423f84ce8187) (w 0x138c10582070c7a 0xaec24a842b059a 0x179c35b88eb0162 0xee41c580c1067e)))) (q (q (q (w 0x23dc0cc808d0b56 0xfcc29682dd07ea 0x1ce40b08012811b 0x22c04680168027) (w 0xee43b0408d8c82 0x19c41c6808d0b56 0xfd447b852d0186 0x23aa046c62f07e6)) (q (w 0x17b42d586b70306 0x18cc04d81a5143a 0xfd41f988f7011a 0x12400a808b0a5a) (w 0x4ec00b88b507a2 0x111c31e40178116 0x1a9a024c55b0c46 0x5c31d408b8ab6))) (q (q (w 0x2c615c87b0811b 0x12604680490c5d 0x6fa061c98f091d 0x13bc29280c300f6) (w 0x11fc44789a709da 0x156c353808d0092 0x25140be4049811a 0x11ac3e5843111d6)) (q (w 0x103424b819b08da 0x12431186410c7a 0xb3403f81a680f7 0x172c0ea81d30696) (w 0xc2442c85a90f86 0x86447587951116 0x10443118641092e 0x12400b852d00f6))))) (q (q (q (q (w 0x1d541a540498c7e 0x16f42d485330b96 0x12e425d846d08d6 0x1fe06b826e80f7) (w 0x138c2ca822f0ad1 0x30e2b2854b0302 0x1dfc07c80a11339 0xeb40a380cb01ee)) (q (w 0x8543ca40a184ee 0x23ac16f89031272 0x125c3e581330ed2 0x184207cc2bb0572) (w 0x28604680490142 0x153c16f84db1249 0xaec15c8769073e 0xe4c263838c8273))) (q (q (w 0x2644b34145885a 0x18416f80c31206 0x10342a68769073e 0x1b72030c2bb0572) (w 0x1284489877b017e 0x15542f387310d82 0x162a061c731127e 0xe3c34083671226)) (q (w 0x1fa41868206828f 0x5e40af80e1082e 0x15c4271853312fe 0xb7c0a380bf0716) (w 0x4e42a481450866 0x4e615d82b9081a 0x400980990245 0x4e20680610272)))) (q (q (q (w 0xe240744061895e 0x146411f824309c6 0xa5414b85430e2a 0x103416582c90fce) (w 0xd540d883008247 0x48c09a8997080e 0x30c1e483d707aa 0x18629680610ab6)) (q (w 0x184091c55b00f9 0x124050808d0332 0xb7c1c940618c7a 0xd9c47041398182) (w 0x4e07c8012828b 0x244c03d87e71205 0x1da416882df09b6 0x190424b87cb0cf6))) (q (q (w 0x4c06183d707aa 0x4e0cc80170a5a 0x30e0cc80f90c81 0x26e207cc8b50c69) (w 0xb4416f807b0fce 0x4cc3e588eb0ed2 0x4c06180f9092e 0x18431e8199002e)) (q (w 0x269a009c0490142 0x1e52030c55b082a 0x165410a85a908e6 0x282a03dc1811206) (w 0xb0419240c3845a 0x30c2b785910bbe 0xa744ca879481f3 0x135c33d80f9042a)))))) (q (q (q (q (q (w 0x30c03d843109be 0xa0c07f40f9892e 0x25c047824702c6 0x2302047c003045e) (w 0x3e40dd820f1386 0xb741c3808f01f3 0x664208875d1176 0x23e24b88eb100e)) (q (w 0x125c47582dd01f1 0xf5c15d807a81f3 0x10bc26b89c90cf6 0x2fc06180f9086a) (w 0x125c40388eb011e 0x10440cc852d0c82 0x124009808d00c2 0x226431740618142))) (q (q (w 0x23e05c862e80f7 0x124009806100f6 0x13bc3ec40138c7e 0x4a024c14312ea) (w 0x76a010c0170042 0x1802030c0210166 0x16cc0a081510662 0x18430a80150462)) (q (w 0x18600b80130c4e 0x18603088b50041 0x4c00b850707f1 0x1eb412b401780c2) (w 0x22c00b407b8a8a 0xc542a2408b80c2 0x65403f407b80f6 0x184158804880ff)))) (q (q (q (w 0x5c05c808b002e 0x151420f8256802f 0x1860b989208093 0x262c0bd885104dd) (w 0x5440b881730342 0x190410c85b30466 0x188c28182b1111e 0x23400b80130042)) (q (w 0x19e40fe81b28117 0x23638d81c70f16 0x2a024c2b10091 0x13ac11b8235011a) (w 0x2340f38048811b 0x5a4010816d1102 0x103c045844f1042 0x8405c8013002e))) (q (q (w 0x1b9c00bc6430027 0x1262ab85128043 0x86010846108be 0x3b405e872507dd) (w 0x272c09d8159057e 0x35c034800a8117 0x1d4072808101a2 0x272c11082bf0282)) (q (w 0xe1404580470fe2 0x1844009864309fe 0x11b4058408b8c76 0xb2c37180970132) (w 0x190410c8a130fd2 0x18fc0ac808b011b 0x184409d863d0c46 0x232045c63b0042))))) (q (w 0x56409d808b0aae 0x18ec31e86230c22 0x8400986430c7e 0xaac22f40218c5e) (w 0x156428b83bb1446 0x8400986430c7a 0x22e35380218c5e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,387322213545590788),(7,26391030702085),(9,16979533911),(10,1139537711398584407),(11,16980574295),(16,9335088454567734870103),(31,9076770979996205637767),(36,139104932995225),(37,222105375678496),(40,8301967182756507205777),(42,689131017068421252),(45,65287897906426778783719557),(48,1062975421308903557),(49,756695457309204614),(50,92369178460297),(51,9445872513350387933352),(55,16980049972),(61,5132068672287477086883959008542868),(62,17181941812),(63,1108012514678292615),(69,9445872502904154554455),(71,1220660),(77,53332153065504),(78,8412530502476195242009),(79,10268876934),(82,125907303022726),(85,828761848916770969),(99,10268893316),(100,999917878962077846),(105,14429888659),(120,15089828488003660734473),(123,1013428675763445908),(126,222108932546592),(131,9187550532977523703905),(132,238713322386694149),(133,6107619350),(142,122605681148044),(143,1139536614974398628),(144,9224493560170953719986),(145,139104395993140),(147,391835709717291015),(148,4888615376302194322883018631553160),(152,828724460756123735),(156,463922444504342535),(162,51682885181459),(171,140754200354985),(177,88255274419400942389723140),(178,722987208006830026910370938884),(191,3154452512),(196,110621214004751794283593791),(206,1153060608331153495),(212,1153060607324881084),(213,32989308690452),(214,896320791800758407),(215,29140078297108),(218,8560329686729857622152),(223,125908712800453),(230,108312969494662),(232,14698610836),(238,139099899068561),(245,9076599816268303269920),(247,8187682863),(250,10847149439983603220486),(253,105015844151468),(255,1107985025880760470),(260,1071953480082833553),(262,454888304127713285),(271,1955571067137462280200),(290,9445872504553489522904),(300,72846488535441619373424808),(301,138004011876556),(303,16711868564),(306,104465954029718),(310,828761849185280148),(320,6308732987),(322,2324523968508660645906),(324,1135011022027194523),(327,1108009767241474203),(328,563017031214342189),(329,139105000005806),(333,68723436593188),(346,1153058409308528856),(353,139104060375092),(371,74357129229057803783684231),(380,224306412503116),(387,563017031214809165),(396,7674566190327542120583),(403,4058707082415199346758),(405,224854020571180),(406,9445872501803837784196),(411,9076770979996205965462),(416,7969880736940317376645),(419,563003284902903825),(424,8302034751047723122833),(428,8892253978219376681096),(443,9445872508401713086673),(460,140754468921580),(461,9076798003793396162710),(462,40878426359450087458638480498427609236),(472,54432134520902),(489,67077122302031),(502,33854018585804027250196524),(511,972833048876195881),(525,9445872513349582594236),(539,77380587629366378084737121),(542,1044961022799282309),(568,37783101318059662709833774),(584,76473782543651418662207660),(596,9445872513349582594196),(609,9445872502353728045262),(613,103364831617157),(627,124807321944214),(655,68726724976693),(660,9076816018191502762162),(663,8389091360),(664,22542538678277),(665,27112497196),(666,222109738344501),(668,122408351358898278440075296),(691,1121528813870055577),(695,213858904293420),(696,222652312633348),(697,3318039),(698,1842020078028251140),(699,7748447747163028619411),(700,1475820599486753849348),(701,3318025),(702,115458788458643),(703,302086689357514680561196957728),(707,3320765255823988736044),(708,1841985443277717510),(711,3252517),(713,3350821),(715,3252519),(718,216057927548972),(719,1787960941393371154),(720,16711884886),(722,222105241501740),(723,15101255828),(726,14429642884),(727,1040435979876663446),(728,103366241058964),(730,1085495069049110703),(731,3252551),(732,3318087),(734,222657145061452),(736,217709812637772),(738,3318109),(739,1153060609002791128),(744,432396697558696012),(748,192970331111500),(750,18135842856281024290144260),(755,770107),(757,18135842856281025699545094),(761,1044962122311188646),(762,1044962122311188649),(764,9187519004480455909527),(795,1116976830227611700),(825,8389378110),(827,62126433706001),(828,1071984270166614182),(831,15101321420),(832,51682885394454),(833,10000318596),(836,7674638263316085088398),(837,14563606552),(838,123709152469145),(839,140754200363189),(840,8302007694811517321352),(841,14563876960),(847,140754200232117),(848,103366442524819),(849,53332488675360),(850,9445872508401713086612),(852,1153060605445677230),(853,105015844151461),(854,1071984270166769830),(855,1071984270166769833),(857,16980050101),(858,9445872431973909471252),(859,6510305342),(860,116010826121366),(865,968375086901149846),(866,454896551270359060),(867,12147925126),(868,1843415),(869,8389361724),(870,454896551270432809),(872,1108009767845454002),(873,81917643235364),(874,53332153090118),(875,33854018585810625662386222),(877,72845455256526777146785932),(879,76171182117838041390874820),(880,139100905971886),(882,15369699461),(883,16712007833),(884,1769619),(885,68727664902197),(886,76171182117838041390874757),(887,101167217803412),(889,16980091054),(890,463926291520200745),(891,1107986675550830740),(893,9076653869361047896214),(894,9335160511064878760114),(895,140754200363223),(896,563003283896442905),(897,4612194978515151822873),(898,68727664943149),(899,508960090515308561),(900,218254266122244),(901,75868175800576053846638739),(902,999893686014886033),(905,563017029805252677),(906,250093509938992619872183500836),(907,136901815607429),(910,999917878962176132),(911,136901345706132),(912,217707194990636),(913,15503515688),(915,12685058222),(917,1108004270018969750),(918,9076843046387410583687),(921,13826097307),(922,77380440041898040045920390),(926,62126433837088),(927,137455464104083),(928,391835709247488007),(929,147),(931,1153058410315186329),(932,120409141018772),(933,32988100558865),(935,1153058410315186401),(938,62126567923729),(940,136904768676024),(943,1153045214162182304),(945,1121523316177813670),(946,454889953395154949),(947,79167588868105),(949,1107994922089595015),(950,131957435981998),(951,846771848775729300),(952,31133308248328310710812716),(953,1071984270167023791),(954,62129320009766),(955,12148048025),(956,8389509214),(957,56631627014151),(958,576949881743031782161312530582),(960,1121523316177961144),(961,846777897163571353),(962,828761849185116221),(963,127005942497455),(964,1139506374780387476),(965,9076843046387410083975),(966,68727060881502),(967,1040432680938946695),(968,140752589668560),(969,1108016912322150575),(972,846767450393575557),(973,56631627399206),(975,8389509182),(977,3221610528),(979,563012082606710825),(983,140754200223928),(985,609139043400997661833436709030),(986,1837530776884428881),(988,15053052131384536842321),(989,558497487125069900),(990,508967237811044429),(991,9261373529272213880982),(992,16980336855),(995,14497235125),(997,62129320009798),(998,3468393252709913182252),(1001,68727060865084),(1004,1026936176379338912),(1005,14430011573),(1006,234198726703366148),(1007,33853944789819433645621292),(1009,53332488675353),(1010,56631425687559),(1012,59380540940324),(1013,463924644199129120),(1014,59380540940356),(1017,14430011540),(1019,67076719501344),(1020,127005539819670),(1022,56631627382820),(1024,563017029805285453),(1028,1121528813870309560),(1029,222657614962764),(1030,16711868612),(1031,1153058409979633879),(1032,72845455265533976401526924),(1033,103366241173668),(1034,68726725247067),(1035,68722698330144),(1036,923341288442593425),(1037,8892267488468502978700),(1038,101167217918126),(1039,6493974569610130817159),(1041,1026922432013565992),(1043,1468220762757849127),(1045,56631426162767),(1046,75264709109552351578308743),(1048,563012083211083824),(1050,139104932864153),(1051,1153060609606951141),(1055,855785096015429767),(1056,7969822190145161560199),(1057,68915560935102388437680260),(1058,8892375604550803300525),(1059,1153058409979633848),(1061,118761685827719),(1062,1121526065091354820),(1063,10134634628),(1064,1237124),(1065,1121523316177813639),(1067,1153058409308528824),(1069,136904097587350),(1070,14497235077),(1071,53327991848980),(1073,8301967182757513920662),(1074,8191295734861366821014),(1075,8523368657784919343254),(1077,68723033915428),(1078,1153058409979633880),(1079,136904097587335),(1080,1121528813937500375),(1081,9335137996365948010660),(1085,1139543212782297220),(1086,1761433),(1087,138554573168781),(1089,1153060607324987597),(1090,8187772975),(1091,123709958062288),(1092,1135039063399170237),(1094,136904768684185),(1096,968378385436033174),(1097,1040432680939102358),(1098,3763397025106856566790),(1099,98967322140813),(1101,1013422626436186257),(1104,71335183677961894102401192),(1107,127008962560169),(1108,16711590052),(1109,99516138307731),(1112,8449626711987856973988),(1115,101166815166614),(1117,60479448473622),(1118,563012082741289047),(1119,68726859505751),(1120,7584186415),(1122,136904768684201),(1126,8781695141205238923414),(1128,53330340872217),(1131,463893304023654407),(1132,140754200363177),(1133,1153060606586691772),(1134,47833453633555),(1137,563012082741321764),(1139,15101255876),(1140,32988368936977),(1141,7382720599),(1142,8302034716959037333646),(1144,3505273228957730586668),(1145,123709689569425),(1147,53332622811168),(1148,9335174030110970544343),(1149,136904567357609),(1150,136903760986136),(1153,2140029502325107515398),(1155,60479649800254),(1156,31133160660864922755940356),(1157,8560118009301034123397),(1158,140754468831411),(1159,130303739035796),(1160,67077793480783),(1162,68727060881470),(1164,68725987008574),(1166,109408991109221),(1169,14497276037),(1172,136904768676009),(1173,53330475089945),(1174,37782252628212985899728942),(1175,8389492796),(1176,68727060865077),(1177,309518561313305554164793163820),(1179,14497120409),(1181,126457663250575),(1186,901179),(1187,15053106176229332729888),(1191,309521886228302924864668819500),(1192,67627347927078),(1193,62129319952422),(1194,62128782958640),(1195,441403896880578610),(1196,68725315878991),(1198,68727664844845),(1203,55528894341140),(1204,138001058545758),(1206,490917101146767368),(1207,62128715710511),(1208,7305658333200229924999),(1210,76473782543651417588236436),(1213,1085493419445690537),(1214,67623992074276),(1215,222105442885678),(1216,10134536324),(1221,1564844),(1224,1121523315170943126),(1225,67077793103919),(1229,9076694401757962453124),(1231,9187586560124268249257),(1232,8892375605646690926742),(1233,1013429776953229457),(1236,140754468774062),(1237,623994323909329235073576566948),(1240,120407261872268),(1241,9335178527112588542140),(1242,15101255813),(1245,792713258540826760),(1247,77380439942792452984569952),(1250,8855513617957785837704),(1251,127006076666023),(1253,140754468872366),(1255,29139474219027),(1257,5192893616968946859784893688610984),(1258,71335183677961894102442152),(1261,999893686014886030),(1263,138001461330070),(1264,127005942448278),(1265,22541666254865),(1267,1153060609606852813),(1274,508958990064410672),(1276,270245118056177705),(1277,9445746397715132317841),(1278,1153054010859258016),(1290,279803768539593779032537374740),(1293,423386199231766535),(1295,222105375703072),(1297,1139547611433074913),(1300,118760410488965),(1301,1044961022799708293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695339,get4 s2695339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19041e882750261 0x18fc31d808b0aae 0x8601080130c86 0x8404585590c85) (w 0x1d1c0ce40218026 0x5c27d855708a2 0x674010408b8042 0xebc05686a4811b)) (q (w 0x2360458017011a 0xe0c27784f700f5 0x1acc158850d0f8e 0x8400a807b8172) (w 0x28609f80fa8043 0x3ec420801d0015 0x1ba41c1827b027e 0x2c61d7801d815a))) (q (q (w 0x5c045808d0042 0x22e2ab84368043 0xd42046c4670dd5 0x219420140c387c6) (w 0xc7c1d840e587c6 0x1dac17740f99056 0x111413584a5072a 0x171c1b040fb8886)) (q (w 0x52420082fd05fe 0x10c13740ff880a 0x108c0f088a08267 0x103c4e38448828f) (w 0x5e627287be82d3 0xdea0bec211102d 0xa8c4fc4181837e 0x66e1e082f88307)))) (q (q (q (w 0x3b4016802f0865 0x2e42d3419d8ef6 0xcac2f2847c834b 0x6ee1a287bc8363) (w 0x23320edc44d0849 0x7040c985af040a 0x7f609b874a83cf 0x81e48582251315)) (q (w 0x5543f481cf0341 0x8461ab88868343 0xf62109c30f0ba1 0x86441842158bb2) (w 0x89619782f08443 0x8b62188827085d 0x1c02118c3c11029 0x43c3af4235856e))) (q (q (w 0x43c19642378986 0x8fe35283770812 0x15c41b283d51435 0x171404c8097078a) (w 0xa0e01680ea8483 0x1c3211fc3a3047d 0x80c25642a581b6 0xdfa101c4450882)) (q (w 0xeac1bd42ab874a 0xb160ef876e8583 0xc02168c3ad126d 0x103c17284f9077a) (w 0x1094225888885bf 0xb5c0b980610b62 0xdac4d942f1881e 0x93c126838109de))))) (q (q (q (q (w 0xdb414742f3802a 0x6fc17942f59156 0x14940e381690956 0x1512179c5030a4e) (w 0x2c0ca8445083a 0x5cc20782f30e7e 0xbce281824d02e2 0x1a92182c13d0e95)) (q (w 0xfda186c3ab0952 0x9c51443258786 0x22419a8080865b 0xcd624084208663) (w 0xf941cd433f88ae 0x9c01182aa8687 0xf9c0df42ab86d2 0x110419e83968697))) (q (q (w 0xcf4064434d8a02 0x73c16640c98672 0xa2408c41d583aa 0xf6c1cd42898222) (w 0x76e20781da86a3 0x3da1aac3e5037d 0x19fc2024363815a 0xe1e14a873c86ff)) (q (w 0x2332033c55700cd 0x79e1ca81e70eda 0x8fe2ac89b5047d 0x212a1c4c3e10809) (w 0x14141d0438b85d6 0x14141cb439b81b6 0xf9c180439786d2 0x6260c48552873f)))) (q (q (q (w 0x219a152c1410549 0x2b434843af85d6 0xee605b86828763 0x21bc42d80910015) (w 0x7dc140892c8777 0xa0628d85530ef2 0x1fca1dfc2d50fe5 0xeec12f43c785ae)) (q (w 0xeee1b483a510ba 0x12b2173c0d905cd 0xc7407c43e9840a 0xa1c0ec81fa81f3) (w 0x1c1426d818283b3 0xa1e1b9852883f7 0x8cc12982630aed 0xc76102826e84c7))) (q (q (w 0xdce28181930ee6 0xce41f7c0d505dd 0x242f9844304de 0x8cc1b684f9051a) (w 0x98a1fcc503081e 0xa3c14583f9014e 0x103c281836d09f2 0x29c12b42638466)) (q (w 0x71c0b8842303ca 0x98c119840f0326 0x108c24183e886db 0x9bc13581c7049e) (w 0x98c119809106e6 0xdb422185f30672 0x95a048c503081e 0x7960b8842303ca)))))) (q (q (q (q (q (w 0x7940e383ef06e5 0x17cc22183390122 0x140c004826306da 0xc02004c233081e) (w 0x13e41b581bf066a 0xbbc020826f051a 0x21140e38233087e 0x1294281840f0b6a)) (q (w 0x7960b9800a8123 0x10f4005424f832a 0x93e0ca824f04c7 0x103c0048091088a) (w 0x5cc13140918a06 0x93c22142638016 0x93e2818009081e 0x17cc02083730ed9))) (q (q (w 0x8cc2078263032a 0x93c048824f0012 0x103c00482628123 0x140c175872c8013) (w 0x103c0488009049f 0xa34244852a8013 0xdbc37e409185fa 0xac4444842684c7)) (q (w 0xf744764335849a 0x1044c04339820a 0x5cc0b8898b04de 0xb5c19a436d8466) (w 0xbbc17d80d10016 0xafc133826f0082 0x10ec2818233081e 0xcd639380090896)))) (q (q (q (w 0x10ec119836d1025 0xcd619a85030012 0xb4c048836d084d 0x354455889105be) (w 0x1b1c27c83c70016 0x10ec19a82eb06d2 0x24119840f0a06 0xda416983808123)) (q (w 0x22ac1d083bd073e 0xda427c809101aa 0x356281840f0466 0x1124448833d07d1) (w 0x140c06e81950742 0xcd605d83c685bf 0xcd400580a701a9 0x8cc207836905be))) (q (q (w 0x35604880090896 0xabe0b882af04ad 0x71c0b481930639 0xb7e04882330a06) (w 0xc760b882ad04ad 0x29c11982f505be 0x29e068840f0a06 0xbd629582ff0959)) (q (w 0x213a18ec2330639 0xb7c29582fd05e2 0x103c11984f9014e 0x5cc42742fd8a06) (w 0xa3412b826f066b 0x13e405382fd0516 0xa36281840f0466 0x5a414581e504ad))))) (q (q (q (q (w 0xc741468439032a 0x13e405380910012 0x796281840f0466 0x71c25581bf0701) (w 0x149429382af02d2 0x8cc27c809103ca 0x1e420f2c503081e 0xc4c1c183b3023a)) (q (w 0xa2e2af888910fe 0x109c145811f0601 0x47e1b581bf049a 0x9cc08f833504ad) (w 0xb7c0e387930956 0x8cc207850302d2 0x244004844b089a 0x47e0f280a701aa))) (q (q (w 0x1fa0b4c2a704ad 0x5c4458407f8a06 0x140c0ca87b283cb 0xbec04880090896) (w 0xb4c0f2811f038a 0x5cc0b4424d881e 0x8cc08f824d0016 0x103c16981e5014e)) (q (w 0x7160e284ac82d3 0x11240e280d705bd 0x5a405d800b032a 0x244004844b0a06) (w 0xb4c0f282fb014e 0x53c2034169881e 0x1d54483860b0cb6 0x1e7c336855f0ca2)))) (q (q (q (w 0x7960098638838b 0x1b8440941c5838a 0x24411986b305e6 0x2422680d50c9e) (w 0x9343cf866e849b 0xfa419e8333038a 0x125422582b7040a 0x103c28181950892)) (q (w 0x2422680d50122 0x1fa0e2c23300fe 0x4c30f879f056e 0x11340e2861d0c26) (w 0x112424a80d50012 0x103c1198091032a 0x33c3c740098a06 0x26119800904e6))) (q (q (w 0x95c24582a9023d 0x2ec0b9806105e2 0x103c0b480090016 0x1082004c0a70466) (w 0x13dc1bd4061837e 0xca41da86d68123 0x154c2a881f10966 0x146c375830f058e)) (q (w 0x1aaa053c29f0d96 0x7dc3bc40bb8472 0x52402840cf8ce6 0x3562ac841a80a3) (w 0xec208fc5590619 0xb941a64149875a 0x5ce0a0870c82d3 0xe720e2c097139d))))))) (q (q (q (q (q (q (w 0x941a0424d866e 0x3ee28180fa804b 0x225c14481df0231 0x21fc487828883bf) (w 0xa2e1ee87908513 0x14da146c2a111d1 0x268a153c51d076a 0x462154c4090ebe)) (q (w 0x156c2a342df8562 0xbce22b887085e3 0xdfa17ec35b1021 0x4c33385590756) (w 0x43c06a430d8c96 0xc041a78377023e 0x220c18683fd01fe 0x4c33383ab0ab2))) (q (q (w 0x50c20440ff8c96 0xeac2ac80ff061b 0x3fe32580130cce 0xcbc1cb431d87c2) (w 0x50c3e084030602 0xf6c180432981fe 0xca607f832907be 0xc74443831111cd)) (q (w 0x3fc1d180ff0652 0xc8418f877881ff 0x8e44bd81c6863b 0x1bcc2a2431f89ea) (w 0xca61d588c48643 0x80a197c0d70f1d 0xb3c37a433385de 0x3ee0c680fa866b)))) (q (q (q (w 0x3ba19bc2330d85 0xc92078c0e901e2 0xf3c1e582f90f6a 0xf440674325928e) (w 0xcf62ae874e819f 0x24ba1a0c2d50705 0x1ac36d434d83aa 0x1b2c109892e869f)) (q (w 0x16e054805a8427 0x2a61e1880107e1 0x1c4a19dc33b1275 0x14c43ee430b8616) (w 0x4bc086881a86db 0x1bda086c0750282 0x2a1b9c4e904e6 0x13044ea437f875e))) (q (q (w 0x67e121819e872f 0x9921cec0130cd5 0x92a1cfc039006e 0xe86151892f03a6) (w 0x192a1d7c8f70f75 0xf0c49943b18026 0x103c4d581da876b 0x1b4c1be43bd889a)) (q (w 0xef21f7c36b0797 0x158415a43bd82ea 0xfe60a081de87e3 0x12e0bf897f0095) (w 0xc7c07d43fb8ae2 0x103c22685b504f2 0x6540d6885281f7 0x18bc115886a835b))))) (q (q (q (q (w 0x20b2115c1510012 0x8d4134431f89f6 0x8ac18f800b01a2 0x14342108423004e) (w 0x103c08384fb097e 0x8ae004862f089a 0xde41ba870b0e7d 0x73418880d10602)) (q (w 0x129427d842309aa 0x41c00480fb072e 0xc0211ac44d081e 0x12040e380a5050e) (w 0x16d427d82350906 0x11342078107094a 0x214c02081ea814b 0xa7c27d80a5032a))) (q (q (w 0x8ac004862f0276 0xc0436881c6814b 0x294426833f0906 0x41c25285b509f6) (w 0x26ea052c44d081e 0xc441af878b007a 0x108c26a8147039a 0x71c3b184830842)) (q (w 0x29411d823904ba 0xfac27d822b10ae 0x3ec1cb84a50b6a 0x24226840f020e) (w 0xf445f88fc807b 0x103c2268107092a 0xfbc030403d8c8a 0x544004862f053e)))) (q (q (q (w 0xad425f840f0846 0x41c2528645007a 0x28aa01ec44d081e 0x2c030c44d081e) (w 0xfac01e83f0814b 0x13ec39f80a483d7 0x17e44c840a5881e 0x13ec17a873e8457)) (q (w 0xef40e181c1081e 0x1db442942358012 0xef40e082350016 0x103c08380090456) (w 0x228211ac03d089a 0xe9411a42878926 0xe940f5423583d6 0x103c27d82fb0666))) (q (q (w 0x8d4003803d089a 0xf4226840f0dda 0x79c115403d846a 0x9e40c688fb114e) (w 0x2a0f3c44d081e 0x228429d873f1456 0xda40b484ad0382 0x79c1d286ff049e)) (q (w 0x13ec207844d0012 0x7ae00a863882d3 0x1b9c0b48009007a 0xf4226840f020e) (w 0x48201ec03d0116 0x93c0e6823b06e2 0x23ea045c44d081e 0x1c19940fb81f6)))))) (q (q (q (q (q (w 0x1b7c0f1817505f6 0x103c27d884d03b6 0xaac0ba4107889a 0x2442681db03c6) (w 0x5a416b85ac82d3 0x98c1a88560846b 0xad43c0825d037e 0xb94221823502d2)) (q (w 0x103c22684fb0882 0x98c1d4863a84c7 0x7043b6817884c7 0x103c21188a10116) (w 0xc02045c009089a 0x32404583150686 0x5a411a8263074a 0x292045c03d09f6))) (q (q (w 0x70c3b682f510a6 0x156414380c98382 0xad4004844d081e 0x191c00a856082d3) (w 0x5a618a816882f3 0x15640b480c91141 0x223415a840f02f2 0x5d2064c009089a)) (q (w 0x2442681e300c2 0x1564323406183b6 0x14ac0524169802a 0xbec17f82870386) (w 0x1134004840f05de 0x3242218441032a 0x223415a816900c2 0x24226840f09f6)))) (q (q (q (w 0x4840e1852a80c3 0xbec17f8375050e 0x103c27d8735020e 0x15844df825d089a) (w 0x18420884290756 0x110c0ca84410012 0x29620784fb089a 0x22841438315020d)) (q (w 0x1134207876d0382 0xbd41ba84f88193 0xbec36f82870386 0x1114101819304ba) (w 0xeac2b089bf0192 0x104427d8429014a 0x24030844d081e 0x191a052c03d0116))) (q (q (w 0x29437380150756 0x24226808b00c2 0xfe41af403d807a 0x133421189d3094a) (w 0x2a030c40f13aa 0x8e414781950126 0x22e2da81c71342 0x45c005811b0359)) (q (w 0x184286874303be 0x120c2118259028e 0xdd416b88510116 0x103c27d82d306f2) (w 0xeac004844d00ce 0x184046884c80c3 0x1914004862f0a36 0x234450406180ce))))) (q (q (q (q (w 0x22e004862f081e 0x214c17483ef0601 0x9c16986e90016 0x120c210842302a2) (w 0xa7c207851b0116 0x18bc22680670c8a 0xf601e80610012 0xf601e80fb03cd)) (q (w 0x13d42fa83950455 0x9e427d826704ca 0x18622a88c5031a 0x1582033c4551251) (w 0x75c248408b83d6 0x22e2b0808b04a2 0x22a046c4550651 0x236413c81d90756))) (q (q (w 0x13b41f482fb118a 0x8143b685f509ea 0x19c22a803d00c2 0x6dc01b898080cf) (w 0x224c0c680671216 0x8143b685f509ea 0x32c13c845500c2 0x1db42fa84f51126)) (q (w 0x18422a8279040a 0x544958612806f 0x9b4046856102f2 0x6d44c5899b0032) (w 0xadc46c820b01a2 0x231403083950196 0x6627d845504f2 0x9e400c890b1301)))) (q (q (q (w 0x19e40208455031a 0x63401b86af119a 0x3f200cc45504f2 0xcb442140379016) (w 0x8cc13a871f00cf 0x22c19786c68117 0x6401e82750466 0x22c498862e8117)) (q (w 0x236150832a8117 0x22c30b827b06c5 0x1e2a045c3ab007a 0x99418c84f50a16) (w 0x19dc15b860300fe 0x50c428830d058e 0x1ba4005819509f6 0xb6418883170756))) (q (q (w 0xeac10c82c110ba 0x27142214093853e 0x1fe415e850b0f16 0x65406b807f0d72) (w 0x1fe27984f709f6 0xd04479867f0805 0xaa403f800b016e 0x180c0a183ab0dd2)) (q (w 0xa7c049867706d6 0x6401e89310c52 0x2e4033407f8116 0x8cc13a83ab1152) (w 0xf403f862f00cf 0x1ad4324407f8032 0x254317823f0c4a 0xeac08f80210d3e)))))))) (q (q (q (q (q (q (q (w 0xf403f86450ab2 0x8fc326407f8032 0x18b2045c835002a 0x191414f83ab07fe) (w 0x19c32f862f0116 0x1a84197800a80cf 0x9d43c387270e2e 0x1fc033408b8466)) (q (w 0xdfa033c019007a 0x1ba442e807f8b5a 0x1df2049c3a506d2 0x2962d6807f0476) (w 0x1912064c29f07fd 0x190431781eb0e06 0x187a07dc27504f6 0x185c30987a7002a))) (q (q (w 0x9ec320803d01f6 0x6431182750c5e 0x3c60788324802b 0x191200ac0930029) (w 0x1ae207dc63d0f4e 0x1fe03f800b032a 0x248c03f83710149 0x18ba03fc4fb0a2a)) (q (w 0x5403f409d813a 0x3ea00ac0db074a 0x6400a86390042 0x643118641007a) (w 0x66045862e802b 0x19c31d4015802a 0x9e44044015802a 0x18410388508043)))) (q (q (q (w 0x63422880211322 0x1c9c08c402184f2 0x19e19e863a80c3 0x1fe00a845109f6) (w 0x1912045c80f0029 0x114434780a583d6 0x54423808b04f6 0x542d0886c8117)) (q (w 0x21b4283868a81f7 0x1fdc1f64107802a 0x56445f895d0536 0x18bc28d813b02fe) (w 0xf4214863d0243 0x22c07d8107095e 0x54228807f0d1e 0x22c0ab86228117))) (q (q (w 0x129417286ac8117 0xa7c0ac83ca81f7 0x9d413c862f0c46 0x18e41b48759074a) (w 0x54228803d0c7a 0x860108014820f 0x19420a3c27b0acd 0x5404585570126)) (q (w 0x155c3224093820e 0x22e00a808b020f 0x51e00a81470c21 0x51c01081210c45) (w 0xf4214823d0c7a 0x24c00a807f095e 0x18ba00ac0190116 0x16c02a401980f6))))) (q (q (q (q (w 0x46c08b402181ea 0x102201ec0710232 0x2cc317405586ee 0x444034836080b7) (w 0x148410a407b8e66 0x22e393862e80ff 0x1922049c49b08e1 0x1b2431c40b387c2)) (q (w 0x44605b83be81eb 0x1a24040803b0449 0x14ca01dc33b00d6 0x26c41804117869a) (w 0x50403487f305aa 0x4860d2862e8237 0x1cca0a3c3c107e5 0x4b6028812d0422))) (q (q (w 0xb2a030c0b900c1 0x72c4be40b993ea 0xa740ea82cd0dd6 0x5a6156862e82af) (w 0x18ba0bcc2550c5d 0x9d4317418d84a6 0x69612b862e8327 0x18ba05ac0b50c5d)) (q (w 0x2bc31740a38146 0x5ae0b5862e815f 0x18ba0d6c2710c5d 0x8cc31741b584e6) (w 0x5b60b6862e8387 0x9fa0b8c1710c5d 0x8f40ba41cb847a 0x756158862e82eb)))) (q (q (q (w 0x18ba0ebc6f70c5d 0x1f1c31741d984da 0x34e069862e83b7 0x18ba0efc7db0c5d) (w 0x1f6431741e78b62 0x80e40e862e83d7 0x18ba102c8230c5d 0x1bbc31742078d1a)) (q (w 0x856454862e8423 0x18ba0ffc1ff0c5d 0x2ac31742258d8e 0x8ae3c2862e8157) (w 0x18ba119c7830c5d 0xabc31740098012 0x94611e8288846b 0x18ba129c2df0c5d))) (q (q (w 0x1ddc3174255866e 0x9661b9862e84af 0x18ba052c23d0149 0xda40c0406180c2) (w 0xeb407b423d8746 0x23614c808c81ef 0x2a0afc15f11c5 0x21ec473425d8202)) (q (w 0x5e2131c2f1136a 0x54c4b6426d89d6 0x25d427781ea82a7 0x11e2138c1d5011e) (w 0xa6c28f8159061e 0x10409941bd837a 0x4ce05482808083 0x4c2139c4971175)))))) (q (q (q (q (q (w 0x13c077427587a2 0x9ce1e88272809f 0xb2213dc3b50fc5 0x53c0614117822e) (w 0x53e0b881a48187 0xf040e7852f0afd 0x4ec44282cd0786 0x146c14f86cb0dd6)) (q (w 0x73e1e6814682e3 0x240a037c19300dd 0xa5c0d54035806a 0x9fe15d896e8357) (w 0xa0603480b50231 0x7b60f781ed12a1 0x151a143c4a10f3d 0x27ea144c55b03aa))) (q (q (w 0x236c12d428f87c6 0x9620d4c1a90a86 0x16c103832d018e 0x4241fd405b84ae) (w 0x17402b800a840f 0x2dc08d425b8c46 0x251415d88f08237 0x125c48a878d060e)) (q (w 0xc9a14bc51b0e0a 0xa6618e849f07ae 0x3740c882bf1121 0xaa646b82068537) (w 0x14e062800300a5 0x45c04681ef0f45 0xd1c0e785bd05f2 0x188a08bc51b027a)))) (q (q (q (w 0x5b431141b98372 0x7be4cf862282db 0x3da02cc0590c45 0xc2403f40f7815a) (w 0x614045407f9256 0xaae0d681c304ce 0x70c1cf81d91315 0x9b40ff80aa855b)) (q (w 0x4d405780f30036 0x2a055c0cb036a 0x3cc12c82ad0afa 0x32c05581b5015a) (w 0x35c41f40ab826a 0xe0413682bf039a 0x70c04782030e86 0x1d9c0d140af89d2))) (q (q (w 0x7e4005801f0102 0x188c031817b0402 0x54406b82ab04ce 0x5e40eb818d057e) (w 0x184404782030e86 0x2bc05581350386 0x17dc09d860080c7 0x4dc09e86148103)) (q (w 0x11d418587ec815f 0x2ae0558610827b 0x9c20a8c4870511 0x70c0a8808f046a) (w 0x12242a24151826a 0x218c0c8830113be 0x75404787490f12 0x68e138898b01ae))))) (q (q (q (q (w 0x79c089801f04b9 0x68c0ea822504a6 0x48e09a81510246 0x1d417e806d0cfd) (w 0x28c0894075821a 0x23c08940a38202 0x35c0288300821b 0x23c08c806d0016)) (q (w 0x28c140810d020a 0x1ac047811880a3 0x1d2028c0511316 0xd6c0b4808b1316) (w 0x4bc130812a8147 0x4d40518050821b 0x262c038806080a3 0x4dc2fe40a3857e))) (q (q (w 0x18f2028c0510156 0x4ae29985710eca 0x69c0e982c7028a 0x4ac0aa8662825f) (w 0x69c0978145125e 0x2c0148639058e 0x13a41c082d5037e 0x82c0fc804704de)) (q (w 0x49414a80850106 0x20640518061023a 0xf24180806d1136 0x188c0e184070516) (w 0x4d41478743011e 0x48c2af80ab0242 0x14403181ad0326 0xf74039810c8053)))) (q (q (q (w 0x1ec180800b020a 0x1d0c147802906ae 0x1442af8135011e 0x17f409180630326) (w 0x4ec31d80ab026e 0xc3c1fb40298156 0x186153814680a3 0x18e3fb81cf0f99)) (q (w 0x15f203dc0af0101 0x6403e408181a2 0x1f614f822a8033 0x24a041c1f103d9) (w 0x146c4424085893a 0x860a580208127 0x672051c2dd0531 0x9f431140ab881a))) (q (q (w 0x34622e8622815f 0x188a082c2230c45 0x116c311410d82ce 0x48e2278622823b) (w 0x188a092c4530c45 0x8a4311412b84f2 0x52e10e8622825f 0x188a02fc05f0c45)) (q (w 0x15c311405d80ba 0x5460b5862280af 0x188a0aac2770c45 0x6143114167835a) (w 0x6160c3862282d7 0x188a0c3c18f0c45 0x62c311416f82de 0x63e0db86228317))))))) (q (q (q (q (q (q (w 0x65a0cec1b30c45 0x6640bb41978332 0x5d60cc817482ef 0x117a032c19900c9) (w 0x6640e541a38332 0xa8c0a9892e8333 0x10940f1817482a7 0x6d411941a78842)) (q (w 0xa3450f41ad8386 0x49c10341b3826e 0x3ac0088248836f 0x4940ce40118132) (w 0x2a0e5c12f0e46 0x99439f81cd8316 0x73e09584ff09ce 0xbe017803301d5))) (q (q (w 0x74e27e891d0e55 0xc544e5890d0535 0xda4003837b05b2 0x1e2ab88f908ae) (w 0x97c37480b70015 0x9ac05d818e83c7 0x5ac0e340bb84ca 0x79e0b68210831f)) (q (w 0x7b61c88323071d 0x1cf20f8c30f0fbd 0xa40da81c300fa 0x6d602b881e80fb) (w 0x1fca0ffc2bb050d 0x9c0ba420b837e 0x8761d183888423 0x16602c805f0015)))) (q (q (q (w 0x17e05d810d0399 0x59c0c580dd04a9 0x3761db89568177 0x7d2086c0770601) (w 0x62e20680ab05c2 0xcc40f4831306b9 0x25c2044c06b0112 0xbac0c3805701b2)) (q (w 0x2d43cc81a480af 0x53e0b4814e830f 0x7dc0f9822102c9 0xa842c9808d001e) (w 0x4ec468832501e2 0x1cf2007c2191256 0x2360fd82a10052 0xc04005806d0369))) (q (q (w 0x46e0a080f18236 0xe6a0b2c0b7078d 0x434043403b8076 0xc02043c14106b2) (w 0x4bc1ac808706a6 0xd3c1f389da810f 0x50406d835300ee 0x65c021839a80ef)) (q (w 0x9a413583c9057e 0x141427784f112d2 0x60c36687de8087 0x72411c818e821b) (w 0x1dc20b4c26904ca 0x4ec0d582c9053a 0x21e0a080868307 0x1d0c09780770235))))) (q (q (q (q (w 0x63e06886fe8237 0x60a0cbc6430aae 0x4ac13241838d6e 0xc0c06c8183056e) (w 0x13f41d2803f0792 0xfe00a866506d2 0xfc16c87c10695 0xda442e887d0c36)) (q (w 0x25440683bb074a 0x4ac3ac403f84be 0x73616c811d0307 0x36431f81d30c79) (w 0x7341d2801505a6 0xe9442e81e3007e 0x190c0cb8369101a 0x158409587ae807f))) (q (q (w 0xfe321803f07d6 0x14ca06cc0d10305 0x190a0b4c2b702d2 0x1bea01fc03f01b2) (w 0xffc31e41839316 0xe941f383e5037e 0x190c14f83bb101a 0xf9c1aa4197807e)) (q (w 0x7a600a863e839b 0x1f2c31e41f38c86 0x7341d2884b05b6 0x203412f83b90c82) (w 0x68c37341f78776 0x7dc32141fb802a 0x84421041f783e6 0x84641b84ed10e6)))) (q (q (q (w 0x78a110c3351019 0x8843214007800e 0x203201fc1f3007e 0x78e33183bb039a) (w 0x7dc0f183a5000d 0x1e01f81970c86 0x155c22b847f0421 0x8740878262807f)) (q (w 0xfc11086530b4e 0x65e2ab89cb0382 0x63a0f1c0ff0ca9 0x540f18557032e) (w 0x65e0e68652831f 0x74a0fbc23f0ca5 0x8fc0fb86570b5a 0x20341d2885d039a))) (q (q (w 0x540f183690776 0x2ca0c7c007031e 0x1b141c2819705e6 0xeec406825f012a) (w 0x195a059c0d9053e 0x191400a86550f1a 0x2cc1dd83e10792 0x2ce003818f0c8a)) (q (w 0x96c00580230111 0x77408a81b50202 0x41415981c10282 0xec152402380d6) (w 0xee0a0836f07ca 0x2cc00386c90cb1 0xf6c1ef823c800f 0xe8c0b2871c80d7)))))) (q (q (q (q (q (w 0x1bcc354408986d2 0xf9c07880b38296 0x5043e08023054a 0x3663e0811a8047) (w 0x932035c06b0111 0xda409f80cd0a0a 0x4742874089815a 0x3c609581ee819b)) (q (w 0xf9401d822702e5 0x1c4246831a8077 0x25c484839280e3 0x48c22141018132) (w 0xbe2082c40f0e46 0x45645f8575093e 0x268208dc2bf10c5 0x56415441238e46))) (q (q (w 0xb24474853282e7 0x4ec04b8172831f 0x1d0c02c80f282e7 0x2b40aa80cb027e) (w 0x3ce0ca89708197 0x82094c2bf0251 0x53401280c70dd2 0x8605682d1075a)) (q (w 0x1972012c4ff01e1 0x282078c0250fa6 0x9d202cc6e900b2 0x2860f4863b0256) (w 0x4744d4814b0339 0x190c0508638823b 0x9cc0f440a1800e 0x2854071821e8297)))) (q (q (q (w 0x18e40a582190276 0x18ec0508643000e 0x1a2c00e86108143 0xfca00ec0a10c86) (w 0x7432040a1875e 0x38e0e282a8803b 0x16605680af00b1 0x1560d4810f00a9)) (q (w 0xd8420f825b0239 0x1d7c20489e70582 0x61427284e90732 0x3544d480cd021e) (w 0xeac374855900aa 0x8da02ac11f0772 0xeac2ac80d5048a 0x15427f8a230346))) (q (q (w 0x743228015023e 0x1c31c40558c86 0x16602c8610815f 0x1dd415d82b90069) (w 0x3360af87cb122a 0xa7c1d5801501e1 0x94066863c81ab 0x741d5805501aa)) (q (w 0x24413740258c86 0xf744a981bf02f6 0x142c1cf40918792 0x1c40d383191316) (w 0x6fc279840900da 0xce40c088f30602 0x19dc30280c300e6 0x1b94005814301ae))))) (q (q (q (q (w 0x741d586e90cba 0x1e9c14f8643002a 0x17f2036c02500aa 0x4b2038c29f0cee) (w 0x50c06b80e50122 0x18f448a82b700e2 0x13fc372800b0f4e 0x1543d3806d0c7a)) (q (w 0x9400e83ab0dd2 0xb140ba406d8c86 0x6fc3af850b0846 0xdf427981d10dca) (w 0x3dc0fd82510756 0x1844056814d05a2 0x154296802500da 0x76320801d0c86))) (q (q (w 0x17403489b1010d 0x13fc0958510804b 0x4a402f818280ab 0x17612d812f0372) (w 0x15741d5814313f9 0x74068805480bf 0x7408380558c86 0x340e740698c86)) (q (w 0x5a4134857109e2 0x51c080885e801b 0x1b61e886a30786 0x2f405f80c10019) (w 0x7a409584ff00da 0x1a438082b70c86 0x1542ae863b015e 0x92006c01d0c86)))) (q (q (q (w 0x1d0c02e8851016e 0x1c006813500f6 0x1542ae80d101be 0x190c09584ff003a) (w 0x361d589fc800f 0x155c2a382b3007d 0x9600e847f0c86 0x18f201fc0930bd5)) (q (w 0x452012c007004a 0x1a8c0a381090786 0xf4409d864500da 0x940b986b480ab) (w 0x7cc321801d0aae 0x7cc0038055000e 0x115c0334025815e 0x157400640558c7a))) (q (q (w 0x56407181350c76 0x7427f8055000e 0x1e321802503e6 0x1c321868b00b1) (w 0x960038610801b 0x1914321801d0092 0x1b9c22b863c8093 0x12414f802507fe)) (q (w 0x1c345801d0c86 0x140c0824007801a 0x763a18022801b 0xee2011c3b10cd1) (w 0x10c2012c5a70716 0x9201ac42f006a 0x9042f140258746 0x12628f81bd061e))))))))) (q (q (q (q (q (q (q (w 0x24bc299830f0481 0xa7c05386cb02a6 0x16607f866880ab 0xc84180803d13bd) (w 0x70406d87c10566 0x16602c8654807b 0x1761518477125d 0x19e2f485c10311)) (q (w 0x24aa034c25b0395 0x2a036c0830576 0xc8405b84ed049e 0x121c0e08743007a) (w 0xf607d80db0246 0xa4c00582bf107d 0x3ba038c74302ca 0x2e2015c0e90056))) (q (q (w 0x1ce10d87070692 0x3a4077802b00a5 0x18fc006863c80a7 0x742fe400d892a) (w 0x14843da401d8c8a 0xdc3dc84b680f7 0x20e4a2832b0362 0x20c1a28051096d)) (q (w 0x2cc104400d801a 0x7432885ff03ba 0x14624a863f0e46 0xdc2a7807b07e9) (w 0x1444a281bb0656 0x1cc0298095001a 0x158c07e857b0ae6 0x12bc28383eb0276)))) (q (q (q (w 0x9431d400d800e 0x3402c8639004b 0x255403f8992801b 0x127413f82bb0976) (w 0x36006820f1182 0x49432287230079 0x34320863f0c72 0x8e0528022801b)) (q (w 0x36003800d070a 0xc0411d81110015 0x262c3e083e71122 0x17f402b82a501b6) (w 0x1c8c0e4829d11d2 0x8c322800d0c7e 0xbac079400d800e 0x278415984cb0016))) (q (q (w 0x2f402387430282 0x17f409d80e901de 0xc40cf403793c6 0x17f40768305042e) (w 0x25c0ee82070ece 0x27840e08037012a 0x664012813b01b6 0x18fc003800d0a0e)) (q (w 0x5140db400d8c8a 0x8a012c3d10276 0x72006c007001a 0x141c257856300e6) (w 0x76003813b07d6 0x58c20687eb0315 0x14c062804d045e 0x15cc2dc858f0b2e))))) (q (q (q (q (w 0xac2d287210af6 0x6ac0d780e901de 0xb9c00540238276 0xda40df83c7039a) (w 0x15c4121818e8057 0xac31e80ab0ffa 0x1f043f985fd059e 0x1904282808101b2)) (q (w 0x25c04c809506d2 0xe1409d806d0046 0x1a00ec00d003a 0x7600e802383ca) (w 0x18f406d804300e1 0x66407181590852 0x74006813b0a0e 0x9431c402b800e))) (q (q (w 0xb8200ec01d0056 0xae01a81f5093e 0x4062801109be 0x16942dc85730006) (w 0x60d5859d0b2a 0xbc3f282830865 0x137c11785710007 0x15bc2c6800102c6)) (q (w 0x3aa000c1ab0b4a 0x57400180050af2 0x91c12584df045e 0x40d7829d026e) (w 0x16942dc802a8003 0x2001c59d0b2a 0x169c31d4001870a 0x60008005812a)))) (q (q (q (w 0xbc075802d0f35 0x6ac4b380030ef6 0x4002840d070a 0x176a000c00d003a) (w 0xc8c11683d90b6e 0x155426b8521085e 0x425082bb0aa2 0x8c006801d070a)) (q (w 0xe035863c8003 0x18ec001833511cd 0x74000800703ca 0x5c4000c645001a) (w 0x161e1819a8007 0x361e780f907e9 0x42c1c680c105c5 0xf1417b83d506ca))) (q (q (w 0x11bc2dc85c50023 0xa7c365892f0a6a 0x5bc427401d852e 0x17403481230c7a) (w 0x6cc29985fd0392 0x49405382410e86 0xc3c00e863f0c82 0x8e14f86cb125e)) (q (w 0xcac2dd85d70021 0x24c01181ab0742 0xa7c365892f061e 0x14ca008c0010006) (w 0x42c33980e102ae 0x28c109824107aa 0xa7c365892f061e 0xf5409c85dc8047)))))) (q (q (q (q (q (w 0x92c3ef81610b0e 0x28c0ff81ab0742 0xa7c365892f061e 0xc008801d0046) (w 0xc31d80f50002 0x3d40b8863a8007 0xa7c01f40118002 0x146c1488741003b)) (q (w 0x1d041d0801c8047 0x42c4ac8212803b 0x12c08680e109c2 0x1cf407380548057) (w 0xaa016c29f052e 0x24c024830f0482 0x146c14f86cb0dd6 0xc00883eb003a))) (q (q (w 0xfac016401d8002 0xc008801d0046 0x9431d40018002 0x184400180110002) (w 0x2001c0cb0003 0x27c1be40118112 0x41b480110716 0x12008c001074e)) (q (w 0x1b544ac80330b12 0x434270822f0d02 0x2a415c83c1010a 0x22fc1e886cb125e) (w 0x37c067851b1232 0x1614f80030002 0xc02008c0110c71 0x191200ec7491032)))) (q (q (q (w 0x1c00880238026 0x44002863a800f 0x85c2fe4005800e 0xe413782b7058e) (w 0x8427484f70292 0xb5c1be80c70016 0xc05682d10dd2 0x141d68007053e)) (q (w 0xeb4064863d0002 0x1400380030002 0x40ea85448003 0x1dc01d820a8007) (w 0x1600080db0012 0x7540ed84f70349 0x2a003c001011e 0x7341cd804101a6))) (q (q (w 0x262c282836905ae 0x8d40ef80010386 0x404780010386 0x79432240118c8a) (w 0xb0a008c6430022 0x403740218002 0x18e2008c6450022 0x96000863b0242)) (q (w 0x1842015c00106d9 0xb6000816d04ae 0x18e4017c87d0c21 0xce000805a8063) (w 0x18416485390a65 0xa414a817d001a 0x4400481ad0c7e 0x18ec01686110002))))) (q (q (q (q (w 0x1a4c019400d8062 0xc6308802d87d6 0x23c0f3400d801a 0x17f2019c00102ce) (w 0x146c00283d3022e 0x4431c863f004a 0x16000808f0012 0x125c3c6808d129d)) (q (w 0x146c31f8025122a 0x190400080090022 0x9ea002c033000a 0x2431f88bf0a5e) (w 0x14008802902fa 0x96000800d0066 0xbb400e80650089 0x71c08d819100f2))) (q (q (w 0x50c04781130206 0x24ba00ec00101ae 0x2a01ac6cb03e2 0xd414a8187003a) (w 0x5fc29787430286 0xe1400480df0822 0x5f404781c3029e 0x18ec00080110052)) (q (w 0xa5c320400b895e 0x24012800b0c7e 0x44002800d0066 0x40bc40058002) (w 0x2e000818c8013 0x23a006c0010349 0x405a40118002 0x9600081c2803b)))) (q (q (q (w 0x18da019c00103a9 0x40eb40358002 0xe6000808a806f 0x167a01dc00103b1) (w 0x40f5403d8002 0x1060008284807f 0x80a021c0010139 0x410240458002)) (q (w 0x1260008214808f 0x64a00cc0010031 0x40a8404b8002 0xa60008028809b) (w 0x1f2028c00102cd 0x405d40538002 0x15e000818680ab 0xfa000c001001d))) (q (q (w 0xda007c0050066 0x10c02880550772 0x1406d8505005e 0x740268008805f) (w 0x18ec01786388013 0x9e0138176803b 0x22da017c0050c79 0x2144022805102d6)) (q (w 0x2602880250012 0x9a01bc48702ed 0x840038383090e 0x15c01b4007800a) (w 0x13bc27b8003001a 0x4fc0028033001e 0x7400980350cd6 0x2432280130c3a))))))) (q (q (q (q (w 0x6840204003803a 0x23ac06e838d085a 0x10341e883650d6e 0x4e09d80a0801f) (w 0x19c1f6820d0e11 0x4c29088eb001e 0x179c04d87e311ee 0x198c0bf8127028a)) (q (w 0x3e002813b07a2 0x3c00883b3000d 0xe7400e80df070a 0x2400e8003001e) (w 0x33c0be80628007 0xa41e8851b0152 0xe0018009003a 0x1e00180b10c21))) (q (q (w 0x7e410089bb0bf9 0x6c0fe82b704ce 0xa540bb82c9003e 0x124022800b0076) (w 0x9427f804b0022 0xc00480070276 0x5c3224003800a 0x8c40994007803a)) (q (w 0x146c1e889110fa6 0x1e1c32e400b88d2 0x11c0128131008a 0x74005800507a2) (w 0x185a007c0070006 0x4005800500a6 0x1c001801d001e 0x12bc00c86448003)))) (q (q (q (w 0x1e00280010006 0x1c00a88bd0c7d 0x600e80030002 0x1d9427183650e29) (w 0xe2b8803d02b6 0xb8a000c0010c75 0x2fc1b388dd03da 0xac0274007824e)) (q (w 0x18e436480008017 0x2009c023001f 0x51400140158062 0x103409e80a311e2) (w 0x1c84007851b005e 0x2c38440038b4a 0x1c8444a85bb000e 0x14bc00181270656))) (q (q (w 0x2574014812702fe 0x54007802f0a36 0x5da001c0090026 0x46402b800d03c2) (w 0x2002c0050022 0x1e001861d005a 0x7f4304835b00e9 0x1414a8039057e)) (q (w 0x1c00480250286 0x402f80030002 0xe1c00240038c82 0x9400180290286) (w 0x10012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h79 h91 h96 h100 h106 h110 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695339 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R Z2482 u110 110),Z3909⟩,⟨Z400,(R u21 Z1449 21),Z2791,Z400⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3039 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3424,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z68 65),Z1218,(R Z2588 u122 122),Z4017⟩,⟨(R u106 Z489 106),(R u32 Z1515 32),(R u63 Z2824 63),(R u106 Z489 106)⟩,⟨(R u79 Z763 79),(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63),(R u79 Z763 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2222,Z3521,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1296,Z2641,(R (R Z4110 u36 36) u100 100)⟩,⟨Z521,(R u32 Z1608 32),Z2889,Z521⟩,⟨(R u79 (R u78 Z805 78) 79),Z2019,(R (R Z3205 u110 110) u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1060 85),Z2332,Z3665,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,(R u91 Z1373 91),(R Z2697 u100 100),Z4145⟩,⟨Z566,(R (R Z1787 u33 33) u36 36),(R u57 Z2928 57),Z566⟩,⟨Z903,(R Z2060 u100 100),(R (R Z3314 u96 96) u127 127),Z903⟩,⟨(R u85 Z1108 85),(R u79 Z2415 79),Z3814,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,(R Z2487 u110 110),Z3915⟩,⟨Z405,(R u85 Z1481 85),Z2796,Z405⟩,⟨(R u78 Z700 78),(R u37 Z1908 37),Z3088,(R u78 Z700 78)⟩,⟨Z969,Z2183,Z3430,Z969⟩⟩,⟨⟨Z88,Z1227,Z2594,Z4026⟩,⟨(R u78 Z496 78),Z1533,Z2842,(R u78 Z496 78)⟩,⟨(R u79 Z771 79),(R u37 Z1972 37),(R u121 Z3150 121),(R u79 Z771 79)⟩,⟨Z1030,Z2255,Z3557,Z1030⟩⟩,⟨⟨Z146,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2646,Z4125⟩,⟨(R u79 Z543 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2897,(R u79 Z543 79)⟩,⟨(R u79 Z812 79),Z2031,(R u63 Z3226 63),(R u79 Z812 79)⟩,⟨Z1076,Z2382,Z3689,Z1076⟩⟩,⟨⟨(R u78 Z284 78),(R u91 Z1390 91),Z2764,Z4152⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1810,(R u121 Z2937 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z922,(R u121 (R u106 Z2093 106) 121),Z3319,Z922⟩,⟨Z1128,(R Z2429 u127 127),Z3821,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1193 32),Z2541,(R (R Z3928 u36 36) u100 100)⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),(R Z2802 u117 117),(R u65 Z434 65)⟩,⟨(R (R u78 Z719 78) u110 110),(R u101 Z1932 101),(R Z3100 u122 122),(R (R u78 Z719 78) u110 110)⟩,⟨(R u91 Z979 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495,(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1256 u17 17) u27 27),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4041⟩,⟨(R u106 Z500 106),(R u78 Z1545 78),Z2862,(R u106 Z500 106)⟩,⟨(R u79 Z775 79),(R u101 Z1986 101),Z3178,(R u79 Z775 79)⟩,⟨Z1037,Z2268,Z3632,Z1037⟩⟩,⟨⟨Z158,(R Z1336 u122 122),Z2678,Z4131⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2909,(R u91 (R u79 Z550 79) 91)⟩,⟨Z883,Z2046,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z883⟩,⟨(R u21 Z1081 21),(R u63 Z2388 63),Z3742,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z293 78),(R u91 Z1422 91),Z2768,(R u78 Z293 78)⟩,⟨Z603,(R (R Z1814 u97 97) u100 100),(R u121 Z2941 121),Z603⟩,⟨Z927,(R u121 Z2106 121),Z3325,Z927⟩,⟨(R u21 Z1133 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1200 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3933⟩,⟨Z473,(R u32 Z1504 32),Z2812,Z473⟩,⟨(R (R u78 Z723 78) u110 110),(R u101 Z1941 101),Z3105,(R (R u78 Z723 78) u110 110)⟩,⟨Z989,Z2218,Z3505,Z989⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u91 Z1274 91) 121),Z2627,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u106 (R u78 Z504 78) 106),(R u63 (R u32 Z1557 32) 63),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u106 (R u78 Z504 78) 106)⟩,⟨Z795,(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z795⟩,⟨Z1041,(R u37 Z2284 37),Z3649,Z1041⟩⟩,⟨⟨Z175,(R Z1340 u122 122),Z2686,Z4138⟩,⟨(R u79 Z556 79),(R (R Z1761 u97 97) u100 100),(R u57 Z2924 57),(R u79 Z556 79)⟩,⟨Z898,Z2053,Z3302,Z898⟩,⟨(R u85 Z1104 85),(R Z2404 u15 15),Z3752,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u91 Z1429 91),(R Z2776 u53 53),(R u79 Z343 79)⟩,⟨Z616,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u121 Z2945 121) u122 122),Z616⟩,⟨(R Z934 u81 81),(R u106 Z2158 106),Z3351,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),Z2467,Z3900,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),(R Z2483 u110 110),Z3910⟩,⟨Z401,(R u21 Z1455 21),Z2792,Z401⟩,⟨(R u79 (R u78 Z647 78) 79),Z1905,(R u121 (R u91 Z3040 91) 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3425,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z69 65),Z1220,(R Z2589 u122 122),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u78 Z491 78),Z1518,(R Z2829 u53 53),(R u78 Z491 78)⟩,⟨(R u79 Z764 79),(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63),(R u79 Z764 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u106 Z2250 106),Z3522,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),Z1305,Z2642,(R (R Z4111 u36 36) u100 100)⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 Z1609 32),Z2890,(R (R Z533 u15 15) u27 27)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2020,(R (R Z3207 u110 110) u122 122),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1062 85),Z2343,Z3666,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u91 Z1375 91),(R Z2698 u100 100),Z4146⟩,⟨Z567,(R (R Z1788 u33 33) u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z567⟩,⟨(R Z906 u17 17),Z2064,(R (R Z3315 u96 96) u127 127),(R Z906 u17 17)⟩,⟨(R u85 Z1109 85),(R u79 Z2417 79),Z3816,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,Z2488,Z3916⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),Z2797,(R u1 Z408 1)⟩,⟨(R u78 Z703 78),(R u37 Z1910 37),Z3096,(R u78 Z703 78)⟩,⟨(R u91 Z970 91),Z2185,Z3441,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z90 1),Z1235,Z2606,Z4027⟩,⟨(R u78 Z497 78),(R u78 Z1536 78),Z2851,(R u78 Z497 78)⟩,⟨(R u79 Z772 79),(R u37 Z1974 37),(R (R Z3155 u117 117) u127 127),(R u79 Z772 79)⟩,⟨Z1033,(R u106 Z2261 106),Z3560,Z1033⟩⟩,⟨⟨Z149,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2674,Z4126⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2902,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u78 Z814 78),(R Z2033 u36 36),(R u63 Z3227 63),(R u78 Z814 78)⟩,⟨(R u21 Z1077 21),Z2383,Z3690,(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 Z1391 91),Z2765,Z4162⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1811,(R u121 Z2938 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z923,(R u121 (R u106 Z2096 106) 121),Z3321,Z923⟩,⟨Z1129,Z2435,Z3823,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1196 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3930⟩,⟨Z455,Z1496,(R Z2803 u117 117),Z455⟩,⟨(R (R u78 Z720 78) u110 110),(R u101 Z1934 101),(R Z3101 u122 122),(R (R u78 Z720 78) u110 110)⟩,⟨(R u91 Z980 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3496,(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 (R u91 Z1265 91) 121),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4043⟩,⟨(R u106 Z501 106),(R u78 Z1546 78),Z2863,(R u106 Z501 106)⟩,⟨(R u79 Z776 79),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z776 79)⟩,⟨Z1038,(R Z2274 u100 100),Z3633,Z1038⟩⟩,⟨⟨(R Z164 u36 36),(R Z1337 u122 122),Z2680,Z4133⟩,⟨(R u79 Z551 79),(R u106 Z1755 106),Z2910,(R u79 Z551 79)⟩,⟨Z894,Z2047,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z894⟩,⟨(R u21 Z1083 21),(R u63 Z2390 63),Z3746,(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1423 91),Z2769,(R u79 Z331 79)⟩,⟨Z612,(R u37 Z1873 37),(R u121 Z2942 121),Z612⟩,⟨Z929,(R u121 Z2109 121),Z3326,Z929⟩,⟨(R u21 Z1140 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3866,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1202 32),Z2579,Z3936⟩,⟨(R (R Z481 u14 14) u42 42),Z1507,(R u63 Z2814 63),(R (R Z481 u14 14) u42 42)⟩,⟨(R u79 Z753 79),(R Z1957 u110 110),(R u63 (R u57 Z3106 57) 63),(R u79 Z753 79)⟩,⟨Z990,Z2219,Z3506,Z990⟩⟩,⟨⟨(R u65 Z118 65),(R u121 (R u91 Z1277 91) 121),Z2630,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u106 Z505 106),(R u63 (R u32 Z1562 32) 63),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u106 Z505 106)⟩,⟨(R u32 Z796 32),(R u101 Z1997 101),Z3186,(R u32 Z796 32)⟩,⟨(R u21 Z1044 21),(R u101 Z2317 101),Z3651,(R u21 Z1044 21)⟩⟩,⟨⟨Z178,(R u91 Z1368 91),Z2688,Z4139⟩,⟨(R u91 (R u79 Z557 79) 91),Z1765,(R u57 Z2925 57),(R u91 (R u79 Z557 79) 91)⟩,⟨Z899,Z2057,Z3304,Z899⟩,⟨(R u85 Z1105 85),Z2409,Z3753,(R u85 Z1105 85)⟩⟩,⟨⟨(R u79 Z344 79),(R u91 Z1430 91),(R Z2777 u53 53),(R u79 Z344 79)⟩,⟨Z617,(R u101 Z1889 101),(R u121 Z3027 121),Z617⟩,⟨Z936,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3357,Z936⟩,⟨(R u85 Z1157 85),Z2468,Z3901,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),(R Z2484 u110 110),Z3911⟩,⟨Z403,(R u21 Z1458 21),Z2793,Z403⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1906 37),(R u121 (R u91 Z3041 91) 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u91 Z967 91),Z2170,Z3427,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z70 65),Z1221,(R Z2591 u122 122),Z4024⟩,⟨(R u106 (R u78 Z492 78) 106),(R Z1525 u14 14),Z2838,(R u106 (R u78 Z492 78) 106)⟩,⟨(R u79 Z765 79),(R u37 Z1970 37),(R u121 Z3137 121),(R u79 Z765 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u106 Z2252 106),Z3524,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z139,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2644,(R (R Z4112 u36 36) u100 100)⟩,⟨(R (R Z538 u15 15) u27 27),(R u32 Z1614 32),Z2895,(R (R Z538 u15 15) u27 27)⟩,⟨(R u79 Z808 79),Z2025,(R (R Z3209 u110 110) u122 122),(R u79 Z808 79)⟩,⟨(R u85 Z1066 85),(R (R Z2351 u14 14) u42 42),Z3668,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z192 u100 100),(R u91 Z1388 91),(R Z2699 u100 100),Z4150⟩,⟨Z570,Z1808,(R u121 Z2935 121),Z570⟩,⟨(R Z908 u17 17),(R u57 Z2076 57),Z3317,(R Z908 u17 17)⟩,⟨(R u85 Z1111 85),(R u79 Z2421 79),Z3817,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1187 32),(R u57 Z2490 57),Z3922⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),Z2798,(R u1 Z420 1)⟩,⟨(R u78 Z705 78),(R u37 Z1911 37),Z3097,(R u78 Z705 78)⟩,⟨(R u91 Z971 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488,(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2613,Z4030⟩,⟨(R u106 (R u78 Z498 78) 106),(R u78 Z1543 78),(R (R Z2856 u117 117) u127 127),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u79 Z773 79),(R Z1983 u167 167),Z3158,(R u79 Z773 79)⟩,⟨Z1035,(R u106 Z2262 106),Z3602,Z1035⟩⟩,⟨⟨Z152,Z1325,Z2675,Z4129⟩,⟨(R u79 Z545 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2907,(R u79 Z545 79)⟩,⟨(R u78 Z816 78),(R Z2034 u36 36),(R u63 Z3231 63),(R u78 Z816 78)⟩,⟨(R u21 Z1078 21),(R u63 Z2385 63),Z3692,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u91 Z1392 91),Z2766,Z4163⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1812 u97 97) u100 100),(R u121 Z2939 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z924,(R u121 (R u106 Z2100 106) 121),Z3322,Z924⟩,⟨(R u21 Z1130 21),Z2437,Z3824,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1197 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3931⟩,⟨Z459,Z1500,Z2806,Z459⟩,⟨(R (R u78 Z721 78) u110 110),(R u101 Z1937 101),(R Z3102 u122 122),(R (R u78 Z721 78) u110 110)⟩,⟨(R u91 Z982 91),Z2205,Z3500,(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4046⟩,⟨(R u78 Z502 78),(R Z1548 u96 96),Z2869,(R u78 Z502 78)⟩,⟨Z777,(R u101 Z1988 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z777⟩,⟨Z1039,(R u37 Z2278 37),Z3641,Z1039⟩⟩,⟨⟨Z172,(R Z1338 u122 122),Z2682,Z4134⟩,⟨(R u91 Z554 91),(R u106 Z1756 106),Z2911,(R u91 Z554 91)⟩,⟨Z896,Z2051,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z896⟩,⟨(R u21 Z1085 21),(R u63 Z2394 63),Z3747,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1424 91),Z2770,(R u79 Z334 79)⟩,⟨Z613,(R u37 Z1875 37),(R u121 Z2943 121),Z613⟩,⟨(R Z930 u81 81),(R u106 Z2145 106),Z3327,(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1214,Z2580,Z3937⟩,⟨(R (R Z484 u14 14) u42 42),(R u32 Z1511 32),(R u63 Z2815 63),(R (R Z484 u14 14) u42 42)⟩,⟨(R u79 Z757 79),(R u37 Z1959 37),(R u57 Z3111 57),(R u79 Z757 79)⟩,⟨Z1001,Z2220,Z3517,Z1001⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2636,(R (R Z4106 u36 36) u100 100)⟩,⟨Z512,(R u91 (R u79 Z1591 79) 91),(R (R (R Z2885 u52 52) u64 64) u184 184),Z512⟩,⟨(R u32 Z797 32),(R u101 Z1998 101),Z3193,(R u32 Z797 32)⟩,⟨(R u21 Z1046 21),(R u101 Z2322 101),Z3661,(R u21 Z1046 21)⟩⟩,⟨⟨Z179,(R u91 Z1369 91),Z2691,Z4141⟩,⟨(R u91 Z558 91),Z1782,(R u57 Z2926 57),(R u91 Z558 91)⟩,⟨Z900,(R Z2058 u100 100),Z3307,Z900⟩,⟨(R u85 Z1106 85),(R u79 Z2412 79),Z3756,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1440,(R Z2778 u53 53),(R u79 Z346 79)⟩,⟨Z618,(R u101 Z1891 101),(R u121 Z3028 121),Z618⟩,⟨Z943,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3412,Z943⟩,⟨(R u85 Z1159 85),Z2470,(R (R Z3906 u36 36) u100 100),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R Z2485 u110 110),Z3914⟩,⟨Z404,(R u85 Z1475 85),Z2794,Z404⟩,⟨(R u78 Z698 78),(R u37 Z1907 37),Z3052,(R u78 Z698 78)⟩,⟨Z968,Z2181,Z3428,Z968⟩⟩,⟨⟨(R u65 Z71 65),Z1224,(R Z2592 u122 122),Z4025⟩,⟨(R u106 Z495 106),(R u78 Z1532 78),Z2839,(R u106 Z495 106)⟩,⟨(R u79 Z766 79),(R u37 Z1971 37),(R u121 Z3138 121),(R u79 Z766 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u106 Z2253 106),Z3525,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z141,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2645,Z4124⟩,⟨(R u79 Z539 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2896,(R u79 Z539 79)⟩,⟨(R u79 Z810 79),Z2026,(R (R Z3210 u110 110) u122 122),(R u79 Z810 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2354 u14 14) u42 42),Z3670,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z193 u100 100),(R u91 Z1389 91),Z2753,Z4151⟩,⟨Z576,Z1809,(R u121 Z2936 121),Z576⟩,⟨Z921,(R u57 Z2080 57),Z3318,Z921⟩,⟨(R u85 Z1112 85),(R u79 Z2426 79),Z3820,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1191 32),(R u121 Z2516 121),Z3923⟩,⟨(R Z429 u137 137),(R u85 Z1490 85),Z2799,(R Z429 u137 137)⟩,⟨(R u78 Z709 78),(R u37 Z1913 37),(R Z3099 u122 122),(R u78 Z709 78)⟩,⟨Z972,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491,Z972⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4038 u36 36) u100 100)⟩,⟨Z499,Z1544,Z2859,Z499⟩,⟨(R u79 Z774 79),(R u101 Z1985 101),Z3168,(R u79 Z774 79)⟩,⟨Z1036,(R u106 Z2265 106),Z3613,Z1036⟩⟩,⟨⟨Z155,Z1328,Z2677,Z4130⟩,⟨(R u91 Z546 91),Z1712,Z2908,(R u91 Z546 91)⟩,⟨(R u78 Z818 78),Z2045,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u78 Z818 78)⟩,⟨(R u21 Z1080 21),Z2387,Z3694,(R u21 Z1080 21)⟩⟩,⟨⟨(R u78 Z290 78),(R u91 Z1393 91),Z2767,Z4165⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1813 u97 97) u100 100),(R u121 Z2940 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z925,(R u121 Z2102 121),Z3323,Z925⟩,⟨(R u21 Z1131 21),Z2450,Z3825,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1199 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3932⟩,⟨Z462,(R u32 Z1501 32),(R u63 Z2811 63),Z462⟩,⟨(R (R u78 Z722 78) u110 110),(R u101 Z1938 101),(R Z3104 u122 122),(R (R u78 Z722 78) u110 110)⟩,⟨(R Z985 u81 81),Z2217,Z3501,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2623,Z4047⟩,⟨(R u106 (R u78 Z503 78) 106),Z1553,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u32 Z794 32),(R u101 Z1995 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u32 Z794 32)⟩,⟨Z1040,(R u37 Z2281 37),Z3645,Z1040⟩⟩,⟨⟨Z173,(R Z1339 u122 122),Z2684,Z4137⟩,⟨(R u91 (R u79 Z555 79) 91),(R u106 Z1758 106),(R u57 Z2923 57),(R u91 (R u79 Z555 79) 91)⟩,⟨Z897,Z2052,Z3301,Z897⟩,⟨(R u85 Z1103 85),(R u63 Z2399 63),Z3749,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u91 Z1428 91),Z2771,(R u79 Z335 79)⟩,⟨Z614,(R u37 Z1879 37),(R u121 Z2944 121),Z614⟩,⟨(R Z932 u81 81),(R u106 Z2147 106),Z3328,(R Z932 u81 81)⟩,⟨(R u21 Z1144 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3895,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1215,Z2586,Z3938⟩,⟨(R u78 Z486 78),(R u32 Z1513 32),(R u63 Z2823 63),(R u78 Z486 78)⟩,⟨(R u79 Z761 79),(R u37 Z1960 37),(R u57 Z3112 57),(R u79 Z761 79)⟩,⟨(R (R Z1010 u28 28) u148 148),Z2221,Z3519,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1293,Z2639,(R (R Z4107 u36 36) u100 100)⟩,⟨Z516,(R u91 (R u79 Z1596 79) 91),Z2887,Z516⟩,⟨(R u79 (R u78 Z804 78) 79),Z2011,Z3199,(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2325 u110 110),Z3663,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z181,(R u91 Z1372 91),(R Z2696 u100 100),Z4144⟩,⟨Z565,Z1785,(R u57 Z2927 57),Z565⟩,⟨Z901,(R Z2059 u100 100),(R (R Z3312 u96 96) u127 127),Z901⟩,⟨(R u85 Z1107 85),Z2413,Z3810,(R u85 Z1107 85)⟩⟩,⟨⟨Z371,(R Z1446 u96 96),Z2790,Z371⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1895 101),(R u121 (R u91 Z3029 91) 121),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z946,(R (R u106 Z2167 106) u122 122),Z3417,Z946⟩,⟨(R u85 Z1166 85),Z2478,Z3908,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
