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
private def s2507701 : Store4 := (node (node (node (node (node (lf 57349) (lf 4501284810151336230938) (lf 136905372803301) (lf 1925144)) (node (lf 47830433718279) (lf 5436383241) (lf 62129655382064) (lf 15772336214)) (node (lf 1368103) (lf 132506252353743) (lf 68726792364093) (lf 1368103)) (node (lf 15906218125) (lf 12913153249393756520526) (lf 3309875) (lf 15906218125))) (node (node (lf 4764917767) (lf 516155) (lf 2056427) (lf 16107462768)) (node (lf 1532059) (lf 1695939) (lf 1007699) (lf 138553766936676)) (node (lf 1384489) (lf 14564352197) (lf 8188182622) (lf 1384489)) (node (lf 16040452239) (lf 53332622835744) (lf 3211601) (lf 16040452239))) (node (node (lf 2751537159) (lf 680003) (lf 139104396091597) (lf 1597492)) (node (lf 1318945) (lf 15906480269) (lf 1126035161941164210) (lf 1318945)) (node (lf 128105521160329) (lf 8191327264458147414166) (lf 3252619) (lf 128105521160329)) (node (lf 132503030849705) (lf 55531981545509) (lf 3211631) (lf 132503030849705))) (node (node (lf 11745222791) (lf 6912925767) (lf 7449927727) (lf 15435874371)) (node (lf 1859747) (lf 16040714439) (lf 1153058410315186360) (lf 1859747)) (node (lf 1053944579064430754) (lf 14967070875) (lf 3326241) (lf 1053944579064430754)) (node (lf 4026966066) (lf 60480052543526) (lf 126453501706256) (lf 4026966066)))) (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 1080992019110461608) (lf 11275624488)) (node (lf 14429642887) (lf 5369282568) (lf 132507191877809) (lf 125359358771296)) (node (lf 10847144904496058220550) (lf 123709085556881) (lf 68726725247036) (lf 10847144904496058220550)) (node (lf 4228259887) (lf 15101321431) (lf 3227973) (lf 4228259887))) (node (node (lf 11208302727) (lf 4228358193) (lf 62129722662957) (lf 11274838056)) (node (lf 12684845197) (lf 1053962173398220994) (lf 679987) (lf 136354877866086)) (node (lf 22542538801160) (lf 1761367) (lf 141304224751857) (lf 22542538801160)) (node (lf 62125695688745) (lf 123710025113761) (lf 3195229) (lf 62125695688745))) (node (node (lf 1677860873) (lf 1728707) (lf 139104127590573) (lf 15435874356)) (node (lf 6509830161) (lf 7449747535) (lf 16577781975) (lf 6509830161)) (node (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 3326211) (lf 8560118009301034123400)) (node (lf 132503030833297) (lf 55531914428452) (lf 3252619) (lf 132503030833297))) (node (node (lf 1187857) (lf 47834057990151) (lf 132507191861423) (lf 1597547)) (node (lf 29139809902597) (lf 8781650092566125265038) (lf 2056315) (lf 29139809902597)) (node (lf 7315267629) (lf 12839492374438441861196) (lf 3211559) (lf 7315267629)) (node (lf 12416606375) (lf 131407277777095) (lf 136349106503696) (lf 12416606375)))) (node (node (node (lf 2483101701) (lf 4094074925) (lf 1925227) (lf 1335363)) (node (lf 2147688470) (lf 647235) (lf 141303419314353) (lf 131956428636256)) (node (lf 127005338443943) (lf 1008921229322190992) (lf 1153060609606910140) (lf 127005338443943)) (node (lf 7449600047) (lf 1008928926708973774) (lf 3293511) (lf 7449600047))) (node (node (lf 11208417415) (lf 4161241136) (lf 68726792429645) (lf 125355600674856)) (node (lf 12819062927) (lf 7315529805) (lf 2023635) (lf 16643981419)) (node (lf 101716168335525) (lf 51682885648454) (lf 141304157634800) (lf 101716168335525)) (node (lf 3288702993) (lf 1153045214564909216) (lf 3211615) (lf 3288702993))) (node (node (lf 11275411590) (lf 5167947781) (lf 9298240007368015970476) (lf 16643981364)) (node (lf 15100813457) (lf 7449862223) (lf 141303956300009) (lf 15100813457)) (node (lf 10994736881380318609442) (lf 16711950553) (lf 3277079) (lf 10994736881380318609442)) (node (lf 1080961229026328720) (lf 1062977070778040516) (lf 10939924496) (lf 1080961229026328720))) (node (node (lf 7674638256168252850316) (lf 118211393151111) (lf 1974385) (lf 16643981379)) (node (lf 55528894341157) (lf 62128917192783) (lf 1007707) (lf 55528894341157)) (node (lf 11879686309) (lf 1826911) (lf 3162411) (lf 11879686309)) (node (lf 1107989974287270054) (lf 9076870068535266164902) (lf 426008) (lf 1107989974287270054)))) (node (node (node (lf 1543577607) (lf 11658900734477227950124) (lf 1007723) (lf 15302156388)) (node (lf 1269787) (lf 1695949) (lf 9445818464107209818288) (lf 15301697636)) (node (lf 11745419399) (lf 5839151123) (lf 8255299679) (lf 11745419399)) (node (lf 16040468655) (lf 53332689952801) (lf 3260747) (lf 16040468655))) (node (node (lf 1122313) (lf 4026925088) (lf 110016824868412175078228012) (lf 131952670539816)) (node (lf 999903581619568790) (lf 14027432133) (lf 2056371) (lf 136355548954736)) (node (lf 101716705222821) (lf 122610110881943) (lf 3162371) (lf 101716705222821)) (node (lf 62125695639569) (lf 6913040483) (lf 3195245) (lf 62125695639569))) (node (node (lf 1216014781417381894) (lf 125358017388738) (lf 62129856897071) (lf 15033172035)) (node (lf 417827) (lf 14966989007) (lf 141303956185273) (lf 417827)) (node (lf 1925293) (lf 6241869907) (lf 3293467) (lf 1925293)) (node (lf 11289668610479358230546) (lf 1062977070777794724) (lf 13087408144) (lf 11289668610479358230546))) (node (node (lf 5570224147) (lf 963883583311200390) (lf 62129722499121) (lf 123159664394326)) (node (lf 125905692598437) (lf 7584096337) (lf 16846119099) (lf 125905692598437)) (node (lf 12684992677) (lf 6510338135) (lf 3309867) (lf 12684992677)) (node (lf 1107989973884518550) (lf 128108608659625) (lf 15033171992) (lf 1107989973884518550))))) (node (node (node (node (lf 155653) (lf 12819341499) (lf 132506789388457) (lf 16107044888)) (node (lf 1252013892092182534) (lf 5369282628) (lf 141303419363565) (lf 131955757547606)) (node (lf 56628003282983) (lf 123709085573265) (lf 68727664902236) (lf 56628003282983)) (node (lf 8707709976289488437388) (lf 123710025195735) (lf 3277117) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 516143) (lf 1941613) (lf 16644333688)) (node (lf 1794203) (lf 1794255) (lf 1007667) (lf 15435915366)) (node (lf 22542605918217) (lf 1777875) (lf 8188182590) (lf 22542605918217)) (node (lf 8781505959783715618958) (lf 53332488618016) (lf 3244369) (lf 8781505959783715618958))) (node (node (lf 22541666164741) (lf 811075) (lf 139104396091565) (lf 14362001460)) (node (lf 2214797329) (lf 1062963875027648652) (lf 16712130791) (lf 2214797329)) (node (lf 6789194545579406164104) (lf 9076798002144061571222) (lf 3260675) (lf 6789194545579406164104)) (node (lf 132503030849681) (lf 59930162274341) (lf 3244399) (lf 132503030849681))) (node (node (lf 13892706439) (lf 5839052807) (lf 110620845065368920025317422) (lf 15436636262)) (node (lf 1351717) (lf 13893165199) (lf 1153058410315055288) (lf 1351717)) (node (lf 1417261) (lf 1126021967331868826) (lf 3178789) (lf 1417261)) (node (lf 3557179428) (lf 56631426072614) (lf 9664552976) (lf 3557179428)))) (node (node (node (lf 1335431) (lf 4094124085) (lf 1117020816129425576) (lf 426019)) (node (lf 1761431) (lf 5369266184) (lf 132507057856721) (lf 126458870415456)) (node (lf 10847144907794593103878) (lf 132505178579089) (lf 141304224768237) (lf 10847144907794593103878)) (node (lf 7449485359) (lf 15101321423) (lf 3293509) (lf 7449485359))) (node (node (lf 13355786375) (lf 4228358177) (lf 68727060930637) (lf 13087604776)) (node (lf 1548449) (lf 1679437) (lf 67076786634802) (lf 138553901154406)) (node (lf 26391030841352) (lf 52232641470535) (lf 141304224751841) (lf 26391030841352)) (node (lf 7583703087) (lf 141302345441489) (lf 3277149) (lf 7583703087))) (node (node (lf 2751602697) (lf 1859779) (lf 130307497500845) (lf 876596)) (node (lf 1297089471455625232) (lf 6375989319) (lf 2023655) (lf 1297089471455625232)) (node (lf 8560118009301034107016) (lf 15101272279) (lf 3350935) (lf 8560118009301034107016)) (node (lf 132503030800529) (lf 59380406452260) (lf 3187075) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 56630687883271) (lf 131407143362735) (lf 1925315)) (node (lf 55528894308389) (lf 1712209) (lf 1024123) (lf 55528894308389)) (node (lf 4094009381) (lf 1567305453124927564) (lf 3227943) (lf 4094009381)) (node (lf 12416606359) (lf 9076870068535266394310) (lf 138548129792016) (lf 12416606359)))) (node (node (node (lf 4630585349) (lf 8389107765) (lf 893035) (lf 1597603)) (node (lf 1677901832) (lf 745551) (lf 9445818464107210014928) (lf 136354475212896)) (node (lf 11342766215) (lf 1080978823360118928) (lf 140754468946108) (lf 11342766215)) (node (lf 4058562945784431820814) (lf 1843297) (lf 3162443) (lf 4058562945784431820814))) (node (node (lf 13355901063) (lf 4161241120) (lf 68726792429613) (lf 126455112319016)) (node (lf 14966841499) (lf 6241755205) (lf 2023603) (lf 16644923512)) (node (lf 97318121824393) (lf 51682885648406) (lf 141304157634784) (lf 97318121824393)) (node (lf 7583703085) (lf 1153045214564843680) (lf 3293535) (lf 7583703085))) (node (node (lf 11611021453) (lf 6778560517) (lf 1957999) (lf 16912449588)) (node (lf 15100813457) (lf 7449731087) (lf 141303956299961) (lf 15100813457)) (node (lf 1433773) (lf 136354476007638) (lf 3293463) (lf 1433773)) (node (lf 1466419) (lf 1062977070778040484) (lf 92368640737296) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 127007486173319) (lf 62129856946257) (lf 16644595832)) (node (lf 55528894275589) (lf 6510223437) (lf 1007675) (lf 55528894275589)) (node (lf 12685025453) (lf 53332690034775) (lf 3195179) (lf 12685025453)) (node (lf 1107989974287270038) (lf 9076870067985174806694) (lf 548888) (lf 1107989974287270038)))) (node (node (node (lf 2617319431) (lf 16980091067) (lf 1941739) (lf 15436374118)) (node (lf 155035032051730) (lf 1679555) (lf 9445818464106941382832) (lf 15772450916)) (node (lf 15503581351) (lf 1761491) (lf 8255299647) (lf 15503581351)) (node (lf 11745419407) (lf 53332555735073) (lf 3293515) (lf 11745419407))) (node (node (lf 1140924423) (lf 1597507) (lf 139104396091621) (lf 136350717116456)) (node (lf 999903581619568782) (lf 15906513101) (lf 1859795) (lf 138554572243056)) (node (lf 101716168319113) (lf 119311441649815) (lf 3187075) (lf 101716168319113)) (node (lf 7583703057) (lf 15504023779) (lf 3244397) (lf 7583703057))) (node (node (lf 9731956871) (lf 1630279) (lf 7584211023) (lf 15033983072)) (node (lf 1351843) (lf 16040730831) (lf 141303956054201) (lf 1351843)) (node (lf 1433763) (lf 8255152219) (lf 3211553) (lf 1433763)) (node (lf 1532083) (lf 1892455) (lf 117657408552976) (lf 1532083))) (node (node (lf 369322658980085779) (lf 1035941177349128326) (lf 62129789829200) (lf 125358687682646)) (node (lf 94569275629730) (lf 6510223377) (lf 1135045110511911098) (lf 94569275629730)) (node (lf 11611185293) (lf 6510338127) (lf 3326251) (lf 11611185293)) (node (lf 16711622825) (lf 136905372803303) (lf 15301640216) (lf 16711622825))))) (node (node (node (node (lf 155655) (lf 16845889723) (lf 136904835899561) (lf 16643981336)) (node (lf 1252047976952643590) (lf 43985163288584) (lf 132507192107185) (lf 136353804124246)) (node (lf 56627600613383) (lf 132505178595473) (lf 68727664902204) (lf 56627600613383)) (node (lf 1433647) (lf 15101321435) (lf 3350935) (lf 1433647))) (node (node (lf 9597689991) (lf 1564859) (lf 68727060930661) (lf 16912769148)) (node (lf 1319067) (lf 1925327) (lf 811091) (lf 15772467302)) (node (lf 26940786647049) (lf 1777861) (lf 8188051518) (lf 26940786647049)) (node (lf 1450033) (lf 141302345490649) (lf 3293521) (lf 1450033))) (node (node (lf 1677795333) (lf 1614019) (lf 132507057627309) (lf 15033172020)) (node (lf 53328528744465) (lf 5436465223) (lf 16712130775) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 9076770979996205891734) (lf 3293443) (lf 8560118009301034123428)) (node (lf 97318390276241) (lf 59380406698052) (lf 3285391) (lf 97318390276241))) (node (node (lf 13892968591) (lf 6912794631) (lf 132507192058063) (lf 876611)) (node (lf 29140078370853) (lf 16040845519) (lf 1121531562716496056) (lf 29140078370853)) (node (lf 3288703013) (lf 68725987057755) (lf 3227941) (lf 3288703013)) (node (lf 4026966052) (lf 60480052314150) (lf 15771762704) (lf 4026966052)))) (node (node (node (lf 1597575) (lf 8389107771) (lf 1117024664621465768) (lf 1335348)) (node (lf 14429642887) (lf 647245) (lf 141303419347121) (lf 15033262176)) (node (lf 11745435815) (lf 132506252353681) (lf 141304224653501) (lf 11745435815)) (node (lf 4228243495) (lf 14967070935) (lf 3342661) (lf 4228243495))) (node (node (lf 11208351879) (lf 4228259873) (lf 68727060930605) (lf 117659019165736)) (node (lf 103364831690892) (lf 5436448837) (lf 2056439) (lf 16107044971)) (node (lf 26391030824968) (lf 52232641470487) (lf 141304224686305) (lf 26391030824968)) (node (lf 3288703017) (lf 1153045214564909264) (lf 3293533) (lf 3288703017))) (node (node (lf 2751668233) (lf 1613893) (lf 139104127393965) (lf 1925172)) (node (lf 1319057) (lf 7449731143) (lf 2023639) (lf 1319057)) (node (lf 385069) (lf 16711885015) (lf 3244303) (lf 385069)) (node (lf 797232803100295312) (lf 130307766132933) (lf 3219847) (lf 797232803100295312))) (node (node (lf 7674566190327676371080) (lf 98531217821735768159698950) (lf 1080995317913796814) (lf 16107044931)) (node (lf 55528088969221) (lf 6510223439) (lf 8389615707) (lf 55528088969221)) (node (lf 7315234853) (lf 1567320846287716428) (lf 3309863) (lf 7315234853)) (node (lf 12416508055) (lf 9076870068535266394278) (lf 1335320) (lf 12416508055)))) (node (node (node (lf 4630814725) (lf 8389107757) (lf 909419) (lf 14362632278)) (node (lf 17593863946248) (lf 745539) (lf 9445818464107210014896) (lf 138553498501216)) (node (lf 15503532199) (lf 1728595) (lf 139105000063164) (lf 15503532199)) (node (lf 11879702695) (lf 53332690051153) (lf 3195211) (lf 11879702695))) (node (node (lf 13356032135) (lf 34088887386144) (lf 110016382146554406048989228) (lf 11275165736)) (node (lf 855771900466610318) (lf 7315497029) (lf 2056419) (lf 16912449643)) (node (lf 128104984289447) (lf 47834259308566) (lf 141304157569248) (lf 128104984289447)) (node (lf 3288670225) (lf 1153045214162190496) (lf 3318163) (lf 3288670225))) (node (node (lf 13758505101) (lf 11953940561512599404548) (lf 7584211047) (lf 14362001475)) (node (lf 303139) (lf 4058707078566841466894) (lf 136905775325369) (lf 303139)) (node (lf 1417379) (lf 1794139) (lf 3195163) (lf 1417379)) (node (lf 3959857203) (lf 1044961022799544484) (lf 9664102416) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 127008023044231) (lf 62129856946225) (lf 16912449603)) (node (lf 88253503491431971867082756) (lf 7583965261) (lf 16980599003) (lf 88253503491431971867082756)) (node (lf 11879686285) (lf 6510338139) (lf 3244331) (lf 11879686285)) (node (lf 1107986675349635222) (lf 132506789404901) (lf 1597464) (lf 1107986675349635222)))) (node (node (node (lf 4764803079) (lf 16980091053) (lf 1958123) (lf 1335403)) (node (lf 155037179535378) (lf 1794253) (lf 9445818463007429755056) (lf 131956697071716)) (node (lf 15503515783) (lf 1794259) (lf 8255168575) (lf 15503515783)) (node (lf 16040452263) (lf 53332622934096) (lf 3342667) (lf 16040452263))) (node (node (lf 22541666164743) (lf 565315) (lf 132507057823949) (lf 138549740404776)) (node (lf 999903581619536014) (lf 15906480325) (lf 1859763) (lf 138555109113976)) (node (lf 128105521160357) (lf 122609976533143) (lf 3195139) (lf 128105521160357)) (node (lf 91882494582086001678942224) (lf 1876069) (lf 3309933) (lf 91882494582086001678942224))) (node (node (lf 11745239183) (lf 5839118407) (lf 7584210991) (lf 15301640259)) (node (lf 1368227) (lf 14027448463) (lf 136904835801273) (lf 1368227)) (node (lf 1925295) (lf 6376087579) (lf 3277089) (lf 1925295)) (node (lf 33538661834789) (lf 61029808136231) (lf 123154966773776) (lf 33538661834789))) (node (node (lf 1237015) (lf 5436399685) (lf 62129789829168) (lf 126458199326806)) (node (lf 125355601207458) (lf 7583965201) (lf 2072701) (lf 125355601207458)) (node (lf 15906218149) (lf 6376087639) (lf 3178801) (lf 15906218149)) (node (lf 16644513960) (lf 132506789404841) (lf 15435874328) (lf 16644513960))))) (node (node (node (node (lf 548871) (lf 9224227824150620029082) (lf 136905372803241) (lf 16912449560)) (node (lf 1237127) (lf 4698177544) (lf 141303419363505) (lf 138552827412566)) (node (lf 10846892702916925472774) (lf 132506252353741) (lf 68727664771132) (lf 10846892702916925472774)) (node (lf 3288719399) (lf 123710025162959) (lf 3178821) (lf 3288719399))) (node (node (lf 10134560903) (lf 1564847) (lf 62129722662989) (lf 11274715176)) (node (lf 1548443) (lf 1794243) (lf 811059) (lf 131956831289446)) (node (lf 26391030841380) (lf 14497235140) (lf 7382745150) (lf 26391030841380)) (node (lf 3288719401) (lf 141302345490641) (lf 3178845) (lf 3288719401))) (node (node (lf 22541666230281) (lf 1630403) (lf 139104127590605) (lf 15301640244)) (node (lf 6509830169) (lf 6376005711) (lf 2040055) (lf 6509830169)) (node (lf 8560081976655523119240) (lf 9076798002144061472918) (lf 3318163) (lf 8560081976655523119240)) (node (lf 132503030833321) (lf 59380406698020) (lf 3342703) (lf 132503030833321))) (node (node (lf 927837190414786694) (lf 56630687948871) (lf 132507192058031) (lf 1925187)) (node (lf 55528357437477) (lf 16040714383) (lf 1153058409375531192) (lf 55528357437477)) (node (lf 4094042157) (lf 68725987057741) (lf 3326245) (lf 4094042157)) (node (lf 12819308723) (lf 128108608643271) (lf 131951059927056) (lf 12819308723)))) (node (node (node (lf 13020446854) (lf 68723570860085) (lf 1117024664621449384) (lf 548899)) (node (lf 18143619768329) (lf 630851) (lf 141303419314385) (lf 15772418144)) (node (lf 96218610196615) (lf 1080987069898670284) (lf 140754468946156) (lf 96218610196615)) (node (lf 7449468967) (lf 14967038159) (lf 3227975) (lf 7449468967))) (node (node (lf 13355835527) (lf 4094042145) (lf 62129722466349) (lf 123156577386536)) (node (lf 14966546583) (lf 6241787981) (lf 2023651) (lf 16108052592)) (node (lf 97318121824421) (lf 52232641372183) (lf 141303956250849) (lf 97318121824421)) (node (lf 62125695672361) (lf 1013431976446263456) (lf 3342685) (lf 62125695672361))) (node (node (lf 92918464454791) (lf 6778626117) (lf 8855504637150434525356) (lf 16107044916)) (node (lf 1843361) (lf 5302181903) (lf 2039929) (lf 1843361)) (node (lf 483373) (lf 136904298930391) (lf 3211543) (lf 483373)) (node (lf 1080961229026328744) (lf 130307497435301) (lf 9663873040) (lf 1080961229026328744))) (node (node (lf 7674638247921714299016) (lf 127008023109831) (lf 1080995317913600174) (lf 16107724912)) (node (lf 29140078338053) (lf 7583965263) (lf 8389615675) (lf 29140078338053)) (node (lf 7315365933) (lf 1567320846489067596) (lf 3326247) (lf 7315365933)) (node (lf 855785096216887446) (lf 9076843046387410583718) (lf 11274616856) (lf 855785096216887446)))) (node (node (node (lf 1105927) (lf 68723570810925) (lf 876643) (lf 15033720928)) (node (lf 2147688456) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 127004935774343) (lf 6107619411) (lf 140754468831420) (lf 127004935774343)) (node (lf 12819243183) (lf 53332690051105) (lf 3244363) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 4161142816) (lf 110016824881924623630434348) (lf 15771959336)) (node (lf 999887088542466190) (lf 7315628109) (lf 2056403) (lf 16913358972)) (node (lf 101716168335497) (lf 51682885550102) (lf 141303889133792) (lf 101716168335497)) (node (lf 7583703081) (lf 1859683) (lf 3178861) (lf 7583703081))) (node (node (lf 13758734477) (lf 15369609413) (lf 62129856897103) (lf 14362894422)) (node (lf 319523) (lf 14027448519) (lf 141303956185305) (lf 319523)) (node (lf 1532077) (lf 6376104027) (lf 3277083) (lf 1532077)) (node (lf 3557187603) (lf 1062975421309026468) (lf 9664225296) (lf 3557187603))) (node (node (lf 3422740499) (lf 1035945575865442498) (lf 62129856716849) (lf 16913031292)) (node (lf 88255274378863047984037892) (lf 62128917192781) (lf 16980598971) (lf 88255274378863047984037892)) (node (lf 15906250925) (lf 53332690001999) (lf 3260715) (lf 15906250925)) (node (lf 1107989974287171734) (lf 136904835916005) (lf 14362001432) (lf 1107989974287171734)))) (node (node (node (lf 2617434119) (lf 1564735) (lf 1925347) (lf 1925283)) (node (lf 155037179789339) (lf 1925325) (lf 1007715) (lf 136354743648356)) (node (lf 8486285992611741450374) (lf 14698602707) (lf 7449862207) (lf 8486285992611741450374)) (node (lf 16040583343) (lf 53332622934048) (lf 3178833) (lf 16040583343))) (node (node (lf 1677795335) (lf 581699) (lf 132507057823917) (lf 548916)) (node (lf 999903581216882830) (lf 13758931085) (lf 1728691) (lf 999903581216882830)) (node (lf 128105521225897) (lf 9076798002144061571270) (lf 3227907) (lf 128105521225897)) (node (lf 97318524493969) (lf 59930162520101) (lf 3342701) (lf 97318524493969))) (node (node (lf 13892722831) (lf 6912860231) (lf 7449927759) (lf 15302418532)) (node (lf 1466531) (lf 14966972615) (lf 1153058410315186392) (lf 1466531)) (node (lf 1532067) (lf 4501428942933745877018) (lf 3293473) (lf 1532067)) (node (lf 32988906012708) (lf 60480052543558) (lf 125353990062096) (lf 32988906012708))) (node (node (lf 47830433718291) (lf 5436399625) (lf 62129789599792) (lf 14362173526)) (node (lf 125355869642914) (lf 101553901350691461298487312) (lf 68727732019261) (lf 125355869642914)) (node (lf 15906349229) (lf 6376054863) (lf 3211569) (lf 15906349229)) (node (lf 4228358203) (lf 136904835915945) (lf 876568) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc235fc2610661 0x1452360c26706ee 0x12cc0fb46c38412 0x13ac29241ef83de) (w 0x1b16250852483ef 0xcda363c261050d 0xd9c1cf46c984c2 0x12cc25e83ec8d97)) (q (w 0x1b3622a85228967 0x143c193843b04b1 0xaa2367c31d09ea 0xcca368c38b070a) (w 0x12c41a346d38952 0x12b428743418682 0x1b561dc83de868f 0xf4236bc5cd0b29))) (q (q (w 0xe241a146d98876 0x1b7625085208db7 0x17342aa46df8662 0x153e2a780828aab) (w 0x154a370c43b0a2d 0x16d42cd45478a8e 0x154e0a882970af2 0x1b7a371c4c709c5)) (q (w 0x7ca167c2cf05a6 0x152c2bd42d3843e 0x129c1e4457b82a2 0x1b9627b81608dbf) (w 0x3a373c17102c1 0xe82339c6230ce6 0x132c1f846e986f2 0x7ba375c11507e3)))) (q (q (q (w 0x108c28b46ed821a 0x1bc627885248ddf 0x1bce25884bf03e9 0x7d237ac4f506c5) (w 0x15e40a846f783a6 0x1be622a85268af3 0x1bee22181c70939 0x79237ec6c50665)) (q (w 0x6dc11b46ff81d6 0x1c0e18d83428e03 0x77a382c4eb0a0d 0xd841c8470781d6) (w 0x2f405a82df06c3 0x6ec06482388e13 0x1c3625185068e17 0xcc2387c4a903c1))) (q (q (w 0xbe41d0471186f2 0x3a38ac3790e27 0xd406e8717848e 0xa5c36b85c08e33) (w 0x88c38dc4630b83 0x1c7e06483a08e3b 0x242ba85c90a7d 0xf540be84508e43)) (q (w 0x3ac093472387a2 0x1c9e21184808e4b 0xe72394c25b0505 0x84c282472b86ce) (w 0x1cbe21284808e5b 0xd8a398c1b70901 0x82411a43638146 0x8740b042358a2a))))) (q (q (q (q (w 0x3ac1e4421b8436 0x15262a585488e67 0x13022a5c2130be1 0x149227cc4f903b6) (w 0x76c0b0473589d2 0x1ce627a84c08e6f 0x137a39dc2f90745 0x84c119473d869a)) (q (w 0x84c11c473f818e 0x1340db812a8e83 0x13417c82888e87 0x1d1e02682888e8b) (w 0x1d023a4c42d0a09 0x14fc004474b836e 0xbac24d453f8a82 0x1d3605080b88a83))) (q (q (w 0x171a3a7c04d050d 0x1f404847518af6 0x46c39b81f28ea7 0x814260475581ba) (w 0x3740b0875503b6 0x87c29142058236 0x1c8639081508eaf 0xa0a3acc2fb0745)) (q (w 0x15d40a8475b85f2 0x1d7624f83c48aeb 0x1c922cbc597052d 0x31c1d04725836e) (w 0x13402485d28ebf 0x1d8e22483d28ec3 0x223b2c4a30a49 0xcda29cc53b0a72)))) (q (q (q (w 0x28c154453b80fa 0x9e612382788ecf 0x8843a847698e7a 0x1484292819108c6) (w 0x1dae06387148ea3 0x29605e80a5017d 0x25205fc379066d 0x3ac094476d809a)) (q (w 0x1dc60dd87408edf 0x8e23b9c21f0465 0x14c03847758376 0x1c3638681e08eef) (w 0x1c423bcc25b0a75 0xde41cf477b8952 0x1dfe0e981f28efb 0xe823c0c1c900e1))) (q (q (w 0xbec38f478385f6 0x1e160db82388e3f 0x1dba3c3c04d012d 0xde4316476f809a) (w 0x1e2e18b87108f13 0x14123c6c4a303c1 0x8e23c7c42d042e 0x1f419a4791836a)) (q (w 0xa5c36b85b08f27 0x19e0cd80668b63 0x137a36bc45d0a41 0xd4426f47958986) (w 0x2e417187668f2f 0x1d9e12386d1017a 0xf4a3ccc04d0255 0xf1a3cdc3d5057a)))))) (q (q (q (q (q (w 0x1e7e0f1879d894e 0x138a3d0c34d09c9 0x12941ef47a386a2 0xbf414447a5866a) (w 0x1ea602e80728f4f 0xfba3d5c4550a41 0x1eb626183f70776 0x1e8a3d7c31b0689)) (q (w 0x9341eb47b1898e 0x1ed61dc83e08f67 0x1ede019803503e9 0x154a3dcc2e108dd) (w 0xf8a3ddc45f08c2 0xeec1f647bd894a 0x1f0622a87b48f7f 0x14823e1c49f07bd))) (q (q (w 0x193436847c589d6 0x109428246d18c82 0x1f2612d83f28f8f 0x1f2e26183f709c9) (w 0x7c23e6c05d0345 0x28410347cf8236 0x1c0e1a58702840f 0x1a0a3e8c43b0a21)) (q (w 0x65c37347d384c2 0x1f5601583ee8dcf 0xfca3ebc4550f89 0xaec1da47d98992) (w 0x15262a480088fb7 0xfba3eec4eb0a05 0x1f7e1dd83f50992 0xf923f0c04b0515)))) (q (q (q (w 0x17405e47e384c2 0xbf422a847e8fcb 0x40410f81ee8fcf 0x1fae22a847c8fd3) (w 0x1d23f6c2fd0901 0xee41f147ef861a 0x14523f9c2610fe3 0xf923fac42309d2)) (q (w 0xbf42e747f788aa 0x1fee1b883b08ff3 0x143a3fec3bb07d5 0x13ac29147ff879a) (w 0x143c25a83d69003 0xb601680669007 0x11b2033c42109f5 0x91c13b446d883a))) (q (q (w 0x91e123827a84ef 0x47a12cc24504b1 0x1074237411f81ba 0x113e20d844e84f7) (w 0x3ea228c41b08a1 0x36c07e40fb81b6 0x3fe06d80fe81fb 0x1e82237c4c50e79)) (q (w 0x36c37344fb898a 0x1cf620e87b88dcf 0x10da21cc4130871 0x104c21a44378826) (w 0x42606b8108886b 0x42a083c0d7020d 0x3640ec40d781ae 0x76611e82548217))))) (q (q (q (q (w 0x3d212ac23f04d9 0x105423140f581aa 0x3de06a80f684db 0x1d9a231c4cb0ea9) (w 0xa9c3674755819e 0xb3e1bf82ce8d9f 0x8123b3c4150f75 0x151400442058996)) (q (w 0x14f629e80088a8b 0x542004c5430011 0x15cc0a845438ae2 0x5462bb81508ae3) (w 0xa5a085c5810215 0x165414b45738b26 0x16062cc82968aef 0xa5a2c9c59b052d))) (q (q (w 0x172c2a142978b3a 0x15ce2e585728a87 0x16e22cac5cd0b51 0x173429e45998b9a) (w 0x15c62e685708a7b 0x15922bbc5cd0aed 0x17242b545658b92 0x16262e485888ad7)) (q (w 0x222c7c5c90b1d 0x17140a840098b8a 0x16062e2858082a3 0x157a2acc5b50ab1) (w 0x16d42c5455f8b6a 0x16462da85908b17 0x16b22cdc5b50b49 0x16d42d9459d8b6a)))) (q (q (q (w 0x15162da85448b4b 0x159a2c9c5b50b25 0x16142b745678b0a 0x15862c285608adf) (w 0x3a2c2c66b001d 0x92400742a18542 0x916122800e8493 0x3a2d4c669001d)) (q (w 0x92c007423b8476 0xa6e14d800e8497 0x3a153c2a7001d 0x197c00745ad8c56) (w 0x16d633b800e8b67 0x3a2dcc66f001d 0x198c00745c58cae 0x172e2fa800e8b93))) (q (q (w 0x3a2e6c65b001d 0x176400745f58c82 0x176630982a8801f 0x1762006c00d0551) (w 0x187c2c242a98c3e 0x16a630e85a88b0b 0x92a11dc6110475 0x18242d6424b81c2)) (q (w 0x16ce30c85b28b5b 0x16e22dac6250b69 0x18542e245b98c42 0x172630d85c88b8b) (w 0x17322e5c5ed0b95 0x18342fa45cd8c2e 0x3e2e8800e8bb3 0x1b3a231c46303dd))))))) (q (q (q (q (q (q (w 0x3ac3cf45d1853a 0x184e21183d68beb 0x77a30fc0eb0795 0x1c82315c0eb0dbe) (w 0x3a4320c1d703aa 0x19ca32bc1e503c2 0xfba32dc6b3001a 0x198e08a865f8996)) (q (w 0x113e227817f0a25 0x19a60dd84250fd9 0x104c0b482b50aa5 0x1922335c3c70792) (w 0x98c29f466f84c2 0x19de19983370632 0x1b3e32784550c91 0x143a3cfc1bb046d))) (q (q (w 0xc9c15e844f889e 0x1ee608a83ec8f43 0x1c1a3ddc0c70e95 0x148a402c7c70946) (w 0x12d427483f308a6 0x20260c08074900f 0x1b9239dc0c70e75 0x1b9628b851302ee)) (q (w 0x202e262834d09c5 0x1c8608181050e41 0x1bc2406c27b07e5 0xbdc14b46f186ea) (w 0x109c14b42f185e2 0xd7e278835e85ef 0xefc407c51b0955 0x204625c8514877f)))) (q (q (q (w 0x204e209841508f9 0x13d41c6831f06c5 0x2140048550902b 0x164c2de84388013) (w 0x2066229847e902f 0x54610c81510b05 0xdb210cc05b0179 0xd0a2c1c5730b4e)) (q (w 0x134096481b8116 0xe3c1c6865a903b 0xee422a83de903f 0x4b41e184809043) (w 0x208e02682f90516 0x1fd623d87f50a41 0x1aa412c42308f5 0x11ea413c05b00a6))) (q (q (w 0x11ea414c413082a 0x115423d482b85a2 0x106428286b4905b 0x13ac3e3482f8826) (w 0x20ce20c85029063 0x208a41ac4ef0a0d 0x20de33d8823836e 0x148a41cc08d0ce5)) (q (w 0x10da41dc1890316 0x20f620985730b6e 0x150c2be483f82d2 0x167e2b9859e9083) (w 0x1d3a3e6c2270f99 0xf1a421c23f047a 0x104c4194845882e 0x14260b385089067))))) (q (q (q (q (w 0x140a423c20d1069 0x212621882ad0eba 0xf8a425c0c7073d 0x61c3da484d8042) (w 0xee41e3484f8316 0xb2c16883de90a3 0x213600f884c90a7 0xf2a42ac3b90789)) (q (w 0x7e242bc2b3056e 0x216e26688598116 0x217620c84150a41 0x217e11084f30a49) (w 0x2132430c2b70789 0xb2429048638772 0x2112432c37b0742 0x88411948458826))) (q (q (w 0x1d763ae850490cf 0x7e2434c2fb0515 0x342d9486b8236 0x14260b4850890db) (w 0x21be07680430259 0x1492438c1010255 0x36c1224873843e 0x170e2e1826c90eb)) (q (w 0x1d5a43bc4f30a45 0x9bc174475788a6 0xe3c02f830508ca 0x27604e820085d3) (w 0x8062c985bd0869 0x15e2433c20d10cd 0xfb243cc1a7035a 0x171243dc4670236)))) (q (q (q (w 0xa2a43ec681001a 0x20e41a1487f809a 0xc6c1a44839899a 0x217c2a9488184b6) (w 0x221627b85149107 0xa1a443c4b7064d 0xee41e4488984a6 0x223615885029117)) (q (w 0x1b12447c4f50cb5 0xfec27d4891843e 0xdec1ba85929127 0xdec1ba8596912b) (w 0x226617683a0912f 0x226e18d834d064d 0xe8244ec3fb08dd 0x96c1a4489f86e2))) (q (q (w 0x8e2451c07d1143 0x1ce415448a5842a 0x229e125871701be 0x1d7a454c89f067d) (w 0x6dc39748ab85f6 0x22b602e80708e5f 0x89c3e748af8386 0x22c602d806a8f9f)) (q (w 0x21a216dc2db04f5 0x159c07a48698092 0x22d601f80949167 0xf1245bc84f046d) (w 0x22ee12788b98862 0x51a45ec2bd04b1 0x97c14148bf81c6 0x214e42983a09183)))))) (q (q (q (q (q (w 0x51a420c8410379 0xb141ef48c38072 0x214e42988c58592 0x231e11e82430789) (w 0x232611f823d0505 0x14ca0d8c1b10471 0x5b407a48cb8726 0xfa4170824681eb)) (q (w 0xb7c19e827887d3 0x1544041433d8066 0x233603e81ee8aa3 0x11f2271c52b09c5) (w 0x14b428748cf884a 0x234e21d850e91a3 0x1f5246ac42307b1 0x4640f747d58052))) (q (q (w 0xd0c16f824691af 0x97c1ef48d9868a 0x112428a48db88ae 0x1ef63de86be91bb) (w 0x1f7246fc4c309c1 0x1c641f648e1884a 0xeec1e9471987d6 0x239620084e091c7)) (q (w 0x239e1fb83bb07a1 0x1eb2474c0870b59 0x14a447248eb823a 0x23b6018811e91cb) (w 0x130c1fb83bb0e31 0x130c1fb84e091df 0x23ce22d852091e3 0x19dc03f80810a91)))) (q (q (q (w 0xb5247ac597052e 0x116c12e82cf859e 0x23de126832685ab 0xe7a47cc08d0f5d) (w 0x23f61b288fb86e6 0x142610a85090471 0x201247fc3bb0981 0xd341a148058426)) (q (w 0x240e06380909203 0x1d6a482c1a10179 0x19723adc23d047e 0x8f4211843b078a) (w 0xbac46449078486 0x14b418683b29213 0x90411f87109217 0x90411f8334921b))) (q (q (w 0xb7616e80bc921f 0x244611e823f050d 0x1cca489c4c90689 0x3ea48ac243047a) (w 0x210c314491782fa 0x13fc28a86749233 0x13fe21184e90412 0xb7e1a182df0689)) (q (w 0x77a480c4c51201 0xfec26f491b8426 0xfdc3ca491d8986 0x247e18d833e8f2b) (w 0x248619f80330685 0x248e262831b069a 0x249601c81cb028d 0x137a493c0890691))))) (q (q (q (q (w 0x24a6262834f0a5e 0xd12495c43b07a5 0x33c1d8492d8062 0x90411f8330925f) (w 0x24ce1b883ac9263 0x96249ac38b0759 0x126a49bc43b0882 0x114c2eb866d0396)) (q (w 0xf7c17582fb05f2 0x90c11e823f0506 0x24ee1f186609273 0x24f625684b71241) (w 0x8ea3edc7db0a2d 0x114249fc667001a 0xe0c37a49418302 0x250e49087168deb))) (q (q (w 0xaec19384b70a1d 0x8543a449458572 0x251e06783ae8e93 0x2526121823f07bd) (w 0x252e0dd82fd08fd 0x11fa4a6c4551291 0x15403a494f836e 0x100c48c49518616)) (q (w 0x199430788409233 0x254e23484949083 0xd0a4aac247067d 0x245c1e84957863e) (w 0x1c9c28a495987aa 0x256e29686e08e4f 0x74c4aec4cd03f1 0x146c19884ab0caa)))) (q (q (q (w 0x90411f821f0a3e 0x14a4270451b8486 0x18ae109862a92bf 0x35a4b0c11503e9) (w 0xe4c1a949638ad6 0x40408a893a92cb 0x2f249dc243047e 0xb8413c802f019e)) (q (w 0x19841fc83ed07de 0x12f425585191292 0x90c12081f903a6 0x21024b3c93b06e2) (w 0x8dc11981d50422 0x146c024808f0956 0xa1c4a6851908c2 0x8fc26586611292))) (q (q (w 0x1f4121823d0482 0x17cc42186291276 0xbfc2cd856c8a33 0x25342308049020e) (w 0x25241f188c9050e 0x8f40038291047e 0xa462f9828f0486 0xfbc1e9843f0e79)) (q (w 0x19841dd83f907da 0x8940b080f90522 0x24ec28c8967044e 0x259432c88430c52) (w 0xcc426786670c22 0x8fc120833500fa 0x19b2148c6550be6 0x69423c814707fa)))))))) (q (q (q (q (q (q (q (w 0x13fc2554519822a 0x38c28c823903ba 0xf241e28039011e 0x90411f88c9050e) (w 0x18a42f98243047a 0x8fc1208335122a 0x14660ea81e089ff 0x15a42b8851b8416)) (q (w 0xf240c780f1020e 0x13fc33087f107be 0x8fc148865d122a 0x8f400386650c1e) (w 0xa4631f86550486 0x13fe1e9887507a1 0x10f40b084f9127d 0x9d423384ff087e))) (q (q (w 0xeec3ef83ed04de 0xc6c26686670c22 0x22fa27cc11507fa 0x1242eb83c90396) (w 0x13e432e89110072 0x90c11e83fd022a 0x13e62f988430c52 0x126421b84fd0a65)) (q (w 0x231c1e4842302da 0x133c1478243047a 0x241c299428f8cda 0x197448c8939092e) (w 0x41c2b48599051e 0x72c229818f05d6 0x175c1ef83e31192 0x13e433089110092)))) (q (q (q (w 0x1d6c421866d0c52 0x1c11f834b0cb2 0xa442f984cf0486 0xa4642185f2851f) (w 0xd041a182750491 0x66413d44f98992 0x166626581f089ff 0x183e15b8357052d)) (q (w 0xf4c332c17901f5 0x10ec370850f096a 0x63c08348418a52 0x198a421c3df07c6) (w 0x86c44248bf8776 0x342e5488582c2 0x84c21c48c78c02 0xc7c37a443981d6))) (q (q (w 0x5fc10181608deb 0x782101c5130a1e 0xfe445f46418c82 0x1f3e26587ce917f) (w 0x2326086822703dd 0xf1a3dfc11b0f7d 0x1b7419949078846 0x244621186c28dbb)) (q (w 0x148248ac2b50505 0x9e248cc4eb06f2 0x198c49cc3ed05c2 0x1e4e12d87929277) (w 0x24fe26381fb09c9 0x78a377c2090ddd 0x35630580d501b2 0x1ea206cc20903bd))))) (q (q (q (q (w 0xb641da460b837e 0x2596157836c9293 0x1c424b3c3791095 0x25a643282c50942) (w 0x259415785a70ae6 0x132c3df496b8742 0x25b60ed82068f7f 0xdc44b7c2eb0741)) (q (w 0x25ce063823892e3 0x25d622083070939 0x2402160c2c11281 0x130c38c49018636) (w 0x23fe26188fe8e33 0x183a47cc4cd11f1 0x104c40b460f8826 0x10e60b58438902f))) (q (q (w 0xb52403c4ad100d 0x100442042d586fe 0x212615788489083 0x1cca16ac2ef05a9) (w 0x3cc0f147338772 0x131c0fd84e09283 0x25e615e851692ef 0xcd22a0c4530a81)) (q (w 0x9844bdc31900fe 0x25fe203897692fb 0xf7a4c0c4050289 0x26161dc898384c2) (w 0x21b20ccc19905b5 0x1fc199486d8d36 0x26261308334930f 0x129412784270789)))) (q (q (q (w 0x26361bc86c89317 0x6842348277006d 0x26462128850931f 0x3a4c9c4251059) (w 0xec24cac5e5001a 0xc1c1d949499292 0x61c0c7847e932f 0x23ce25088f29333)) (q (w 0x6c24cdc34b064d 0xdf4290499d8186 0x34405b499f89e2 0xdf41bf85529343) (w 0xabc1cf49a381aa 0x14a426f49a58742 0x3543a849a7898a 0x1d9e06a87668ea3))) (q (q (w 0x1c8232bc0d50cad 0x354335472181aa 0x14e606a85388cd7 0x152229ec0d50a79) (w 0x35429f454981aa 0x151606a85448a7f 0x15ea2bcc0d50af1 0x3542ba457b81aa)) (q (w 0x150e06a85428aeb 0x19da2b8c0d50ae1 0x354004467781aa 0x220e06a88828013) (w 0x21e22a9c0d50aa5 0x3540a8487981aa 0x23d606a88f482a3 0x154a06ac0d50c81)))))) (q (q (q (q (q (w 0x101449f464185da 0x26ae1a685f69353 0x16aa4bfc52912fd 0x26b64b285ab8b02) (w 0x24fa4d7c5450af1 0x12cc0fa49b187fe 0x4541fc83ec9367 0x3ac31649b58776)) (q (w 0x10ec29b49b78cf6 0x15d42b581069373 0x26f61bf85269377 0x11fa4dfc34f09c5) (w 0x342e649c185f2 0x152414b49c38d1e 0x271e07581e2938b 0x180a4e4c4b90a1d))) (q (q (w 0x169c1b547f98ff2 0xb1c23d45a78ae6 0x153a4e5c45b0a42 0x59406a454f8a7a) (w 0x25c0f280810022 0x3c40ef49cd8122 0xddc1b98596939f 0x274e0c5826c93a3)) (q (w 0x7bc0f9810d0e6d 0x258239bc1fb098e 0x13ac36649618996 0x1f2608087c893ab) (w 0x1344ebc0eb0259 0x276e08a83f293b3 0x144620d84210a21 0x26d24eec10107e5)))) (q (q (q (w 0xac13c49df8996 0x1ee626587b893c3 0x1ada493c275124d 0x1ecc14545118a22) (w 0x279622a88ce93c7 0x25523d9c0e30f65 0x279e26289230636 0x143a4f4c42d0aa5)) (q (w 0x20824f5c4210836 0x23b40f949ed84b6 0x22c0f748ed83e2 0x27c63e086ae93df) (w 0x13024f9c2610505 0x107c210831b099a 0x27de4eb864c93eb 0x13409687b3050d))) (q (q (w 0x143c35b47b3881e 0x1de63bc81f893f3 0x1eca4fdc4cb07e6 0x1ece31b841f0836) (w 0xf4a4fec5150d6d 0x106c0ac89ff81f6 0x4bc1e94a01883e 0x4ac0268600825f)) (q (w 0x40431b81a51407 0x132c20e841f07da 0x281e500869a940b 0x13434d81a513ed) (w 0xfd4504c6370c02 0x5740ac81cf140a 0x27de02689f6940b 0x144610482130a21))))) (q (q (q (q (w 0x27e2505c6c30461 0xbe429b8481084a 0xfe41fe869b0d5e 0x69420d842107fe) (w 0x1ee24fcc68f140a 0x28143dcc41f083a 0x84c4fe49f993f2 0x283e1188209141b)) (q (w 0x82420d84211419 0x266e18d899a941b 0x22c1a586f30685 0x132c09f811513f2) (w 0x19324fcca050f72 0x283e0f7821f141e 0x4fc4fc82790066 0x132c08a87b907e6))) (q (q (w 0x106c152841d0842 0x27e650281a5083e 0x4543dc813f141d 0x69420d8421067a) (w 0x276a19ec9f9140a 0x276e20f841d0996 0x27f219ec33d140a 0x108411881f70412)) (q (w 0x27e61b881a50836 0x26ec4e7c211139d 0x27e434d818d13fb 0xf4c1f1884d10be) (w 0x1f40f781390c9a 0xcc419b84a9094a 0x48420f841b0822 0xcf4352826106e2)))) (q (q (q (w 0x1a0413083311122 0x13341b8833d0d4a 0x27e606186009123 0x2816366849f1305) (w 0x72c3578a0f88aa 0x284619e86a50bca 0x28440d289f9046d 0x1e924fcc4cd0d02)) (q (w 0x1a94509c45504c2 0x16c2c24a15867a 0x285403e80bd142f 0x30c2f281cb0d5e) (w 0x8e410f86010182 0x28343264a19834a 0x1a044fc8a191437 0x7c2448c891099a))) (q (q (w 0x38c09c81df03a6 0x2834118821f07a6 0x22440d2841f0836 0x27e606386008273) (w 0x17941a4805b048d 0x7e405e80c3097e 0x1a3c04583890c02 0x8e410f80c113f2)) (q (w 0x6941528a0d0462 0x26ea448c33d1122 0x1fac04087b50852 0x72c3578a1508aa) (w 0x283411c80c30bca 0x104411082230c02 0xcf43528121034a 0x69450682309433))))))) (q (q (q (q (q (q (w 0x1a6c44886811432 0x5bc1e341398272 0x4e4326489182d6 0x286610982308273) (w 0x1afa50ec1fb09f5 0xde43af4a1f8d8a 0x7540eb87209443 0x289606382369447)) (q (w 0x1a6c17f83b91189 0xab429f83d90b46 0x4140718015049a 0x1d1c095812d050e) (w 0x199c20d804d12fa 0xcf43528261034a 0xd2c34045a38c02 0x2552513c68f0b46))) (q (q (w 0xe24266831b1242 0x7924aac33d054a 0x3a40ef4a298426 0x168c3404a2b8426) (w 0x11c43478a2712aa 0x5640e68069039e 0x73609c863702ba 0x1e1a2d1c2150aa5)) (q (w 0x7343008955818e 0x4b209cc1390c6e 0x9843de41cd81d2 0x289e3af86008f7b) (w 0x2822516ca0d0471 0x5740ac81cf0802 0x27043474a098272 0x6944f286b7137e)))) (q (q (q (w 0x1154202869b027e 0x4e450484070d5e 0x26fe262833d0d4a 0x1a6a4f2c21f13dd) (w 0x1abc22a8405130a 0x1a9409c8a09080e 0x26fc34049ef867a 0x84c32649bf93de)) (q (w 0x108420587d10d6e 0x5640e78491067a 0x8c4104813902ba 0x27923e8c9bf034a) (w 0x1f464df87d103fa 0x27944f7ca1b0461 0x4e40d287d1027e 0x28261b883b28fa3))) (q (q (w 0x7f40f780870b09 0x87c06185e50396 0x69428882310472 0x124430089bf0c9a) (w 0x87c46644918272 0x4fc5088a15119b 0x1abc0e881cf00d2 0x4e40ae81590922)) (q (w 0x47a034c7d10d02 0x23e2099c0290266 0x24b209cc11f006a 0x4d409741cf806a) (w 0x4be034841f0836 0x1294198851f13dd 0x69413083e307ca 0xcf435280690202))))) (q (q (q (q (w 0x91c1c4833e83a3 0xc6c15284cd0226 0xcf4034834b0272 0x4e60e8868102ba) (w 0xe84299851f0469 0xc4417d80c90926 0x115435781cb0bca 0x4d4097869b0f6a)) (q (w 0xa9414f841d0842 0x1a408081a50836 0x1a9409c868f099e 0x280c31b4139867a) (w 0x1a408081a50272 0x74601a82468273 0x1aca11ac4590aa5 0x1a409a813912ee))) (q (q (w 0xa7e27d8680826b 0x18040d280c71459 0x14bc4f844598c9a 0x4bc34d84590d1e) (w 0x1acc080833d0d4a 0x4be09a80690272 0x180408081a50f31 0x1a6097863700d2)) (q (w 0x1abc097c1b71039 0x106c20e8069092a 0x18dc300864d01d6 0x4d60fd8a0703f6) (w 0x138209cc4eb0a09 0x1aba09ac135098e 0x180406385290e2a 0xcf609a852b0d1e)))) (q (q (q (w 0xbe4513429f853e 0xdc429486af08b3 0x136c19e868113ce 0x14ac3478719053e) (w 0xa9420f841d026a 0xcf61098830853f 0x15b2248c2610a75 0x1ace42184938a8a)) (q (w 0x31c24b837912dd 0x13ec34785350d02 0x1a420d841d06a2 0x1394300829f026a) (w 0x7ec50047d1898e 0xbac5108600925b 0xe4c29a849712df 0x106c20e8069026a))) (q (q (w 0xd943b349bf853e 0x7ec383863693df 0x1a0418d84c103a6 0x10843268213137e) (w 0x107c35b87d109a6 0x1a6a269c135053e 0x1f44269892d925a 0x193410987c689a7)) (q (w 0xa7c35b84eb137f 0x134c347852f0d5e 0x4d63e8892d026a 0x208214fc0e303c9) (w 0xb542a944d384c2 0x134c40586808fa3 0x101434d84070d5e 0x24b609a83ff0d4a)))))) (q (q (q (q (q (w 0xa9444fc89f13cd 0x27e438a868105f2 0x24b4295868f09ae 0x18dc1ff84070d5e) (w 0x27944ea44d7826a 0x26143da86810202 0x1abc22a84d70d6e 0x101420386a50d36)) (q (w 0x135e09a863707fe 0x106c20e896f0931 0x24b6357868100d2 0x202c49687b10d1d) (w 0x3b412983c88f63 0xe7c1b285970a7e 0x254365808100fe 0x199c208804d018e))) (q (q (w 0xde448c845f0c02 0x14bc34785290d6e 0xfec35283b90f62 0x135c35784010d36) (w 0x74c0ef492d826a 0x84c075831b0982 0x135c20f84210c9a 0x1ec429486b709a2)) (q (w 0x4d435784010d36 0x27da268c92d0d02 0x278c34d47b1836e 0x13409680e30f62) (w 0x135c0db841f0836 0x1ec630084d105f2 0x10a621484270aa5 0x13ac34d89bf09a1)))) (q (q (q (w 0x1ec434784e30d6e 0x1ec43478351098e 0x7bc03e87a4925b 0x115413087f70202) (w 0x24b41fb84d10d4a 0x206c34047f7826a 0xdc447684bf0fee 0x13ac36687ab043e)) (q (w 0x4840ae84e30d6e 0x1ec434784d709a2 0x4d449683f70d4a 0x1ec434784c706a2) (w 0x1ba444f868082bb 0xbac26e82a5018e 0x57426c841d0932 0xfec30080690836))) (q (q (w 0x8e2152c1350d5e 0x6d4061864d0a22 0xa94347830d0bca 0x1abc20384990c6e) (w 0x1364034841b083a 0xa96300813502ba 0x4d40ae84d913d5 0x135e0fd815c89a3)) (q (w 0xfdc34d88050c99 0x1adc26b8637026a 0x1932271c2a509a2 0x135c31b81b70e82) (w 0x1ba615284d10d6e 0x13ac26e87fb0f55 0x193428889730d1e 0x6dc27186a509b2))))) (q (q (q (q (w 0x134435b84d70c6e 0x30409a815d054a 0x91a09ac6010dd2 0xd04340415d805e) (w 0x134610481e0854b 0x12aa26bc3650739 0x14fc0eb809300f2 0xf1226ec28b04a6)) (q (w 0x77a07ac3c901ea 0x117c29044e383aa 0x16340ec451186f6 0x13f446546e98a92) (w 0x98415247b1826a 0x1a92152c28904b6 0x25403e82a50f72 0xc342f280490186))) (q (q (w 0x125c17583a70756 0xa96034841b083a 0x12404a886309b9 0x15d42b8857f037a) (w 0x104443382391076 0x141421983b90cce 0xeba26ec4eb0426 0x3523fbc3890696)) (q (w 0x11843fdc045007e 0x1a0413089850512 0x104426e80c10fee 0x13ac28284330cce) (w 0x12404b481b8426 0x15e42cd82ff113f 0x104443382391076 0x13ac10985050866)))) (q (q (q (w 0xd5c1ac86be8b37 0x3043fb85a70d02 0x1c1440d88c50b36 0x1a3c33384110426) (w 0xcc22cdc3b91176 0x206e130831706fa 0x1a9434d859b0c99 0xa9424783fd0806)) (q (w 0xa96357868f0242 0x17942cdc0c3012d 0x16da465c04d061a 0x1e1c31b48ed8a86) (w 0x75c004492d8c02 0x26fe07d83d692df 0x1a041308287049a 0x107c20d81590fee))) (q (q (w 0x1c120acc637009a 0x3040ac49e38b4e 0x4d41ed840b125a 0x1a3c31b88cb092e) (w 0x107435780690c02 0x6b409641598836 0x268c340492d81ce 0x8b441d87f703ee)) (q (w 0x77c096885703aa 0x104410980eb0e0a 0x13449684eb0cce 0x1a6c3c3864d0182) (w 0x1a424b86a507ea 0x1abc465841b083a 0x167c17f48cb8d1e 0x18dc0ac88ca8b3f))))))))) (q (q (q (q (q (q (q (q (w 0x56630087b1054a 0xa96082826b0fe1 0x30c347830d0bc9 0x12643c387b1818e) (w 0x232e034841b083a 0x1ec417584dd0c99 0x100c34d83fd0d4a 0x125424c88cb0c6e)) (q (w 0x1abc20d841d00d2 0x1a3a0acc60102b2 0x1804357852d12aa 0x27ac31b81590d6e) (w 0x228226ec1590d6e 0x15ac03e8843099a 0x25c01f831b0122 0xee43338411112e))) (q (q (w 0x1ec61bc868106e2 0xbcc12788610745 0x74c4fa868090c3 0xd6425586bf1143) (w 0xe7c2c1839f06b6 0xee442988610f62 0xd6606386670822 0x28341bc88a103bd)) (q (w 0xbac32680e30742 0x1a6c201849707a6 0x1a420f841b083a 0x1a941fe87b880d3) (w 0x31c090806906b2 0x1abc35b852d0d1e 0x56435b84dd0a1e 0x1a6300841b0842)))) (q (q (q (w 0xcc20acc22110ed 0xfca1acc2c511e6 0x1ecc206825b0996 0x1934075869b1402) (w 0x1e640268101025a 0x1804238841f083a 0x1a431b81b7026a 0x106c210851489bb)) (q (w 0x27aa31bc2390412 0xe4c03484710a6e 0xd5c2814135826a 0xd9417846af89da) (w 0x15223d8c39f0742 0x14123d9c07f0102 0x154c450c4ef041e 0xa0c1e181de9197))) (q (q (w 0x27ec12d869b03a6 0x1ee408a89db07f2 0x120423f84550d4a 0x1374034841f083a) (w 0x1a9412d89da883f 0xc5c3d587b98662 0x23ce26e806909e2 0x154c47a80ef03c9)) (q (w 0xd6417a86670822 0x1a4115864d083e 0x23cc1108223043e 0x26d434d441f8c02) (w 0x154c35284270996 0x11fc0b7845508b6 0x199c208841d0902 0x19324f2c4dd00d2))))) (q (q (q (q (w 0xbd42a949eb8422 0x8e44f2835913d6 0x199c20888f3083e 0xd66110822300d2) (w 0x149c36284550f71 0xd661ac84dd00d2 0x30c05e8a170bc9 0x18041c4808b0182)) (q (w 0x107e10f86b70c6e 0x282a2f2c45d0ae9 0x1a0420f841b0842 0xd6635b868f06b2) (w 0x127c04089bb07c1 0x107e22a87ab0dba 0xcc416a898b0aa5 0x276c4da825b0d36))) (q (q (w 0x23cc20f86a50996 0x199c208841d0442 0x180426e812100d2 0x1b1420f87b88c6f) (w 0x484034841110be 0x6ac31b860109ba 0x1c0a20fc0690366 0x1ee6266808b0712)) (q (w 0x1a3c1ac841f0d02 0x88c3a4863686b3 0x7dc1ac806909d6 0xcc13c441f86b2) (w 0x161649085848c6f 0x13241c4831b0696 0x1a3c27587ab0d4a 0xd64034841f0d02)))) (q (q (q (w 0x107e058806a86b3 0xd66034845906b1 0x116623f816908f5 0x792479c2b708f5) (w 0x19342a989e582da 0x8b423f847d0562 0x82403486670822 0x27ae210841b0a2a)) (q (w 0x273245ac0811169 0x145410486670822 0x8e432684210836 0x147c111822113d6) (w 0xd641be837f0c02 0x108420d85150412 0x13cc0ea809c939b 0x10442c085530aae))) (q (q (w 0x93c141409d8cce 0x26d412d869b0aaf 0x1a9423b84cb13b6 0x75c3668523013a) (w 0x6ac32681e10946 0x8244e682310366 0x10841bf837d0a2a 0x1374034841b083a)) (q (w 0x161204ec6b706b2 0x1a041a5831b099a 0x1a3c1ac8371013a 0x169a04ec6b7026a) (w 0xdf438285050856 0x199c20884eb06fe 0x84c034868106b2 0x11ea09ac64d013a)))))) (q (q (q (q (q (w 0x106e2158503055e 0x1076266808b0e05 0x4d4347835906e2 0x88c1108578826b) (w 0x106c23bc8950843 0x1044275851f0f1e 0x1a404e83590cce 0x193439f864d026a)) (q (w 0x1a604e8601026a 0x27622a87c30d99 0x4d60f7810107c9 0x1eac1acc49f07c1) (w 0x6441f0441188aa 0x3fc0a344dd831a 0x164c07385788a07 0xf404080928b0b))) (q (q (w 0xb44163847e807b 0x1936061879e8c03 0x199e14b837d10bd 0x1412340c2cd0f89) (w 0x61c06b468f8866 0x141234dc129025a 0x11ec35644ef89de 0x42e2a2810a8d4b)) (q (w 0x1ade10880f103c9 0x13ba347c2150d1d 0x6dc4094703841a 0x204e4b185748f87) (w 0x1be24b1c4bd03f1 0xfba3f4c4110fd2 0x21cc0f949cd823a 0x1a6a4edc4ad09d2)))) (q (q (q (w 0x8440f249eb8ad2 0xa5a4fac0e513e3 0x149416689f789e2 0x5a409649f98a4e) (w 0x7940b7843693f7 0xda500c0eb0bea 0x7fc2924a0380b6 0x6a42ba44f389e6)) (q (w 0x83c27141af835e 0x82414f880289c7 0x7c2401c43b0dc2 0x782503c0df01ba) (w 0x112440846c38d86 0x28360eb85489417 0xf42508c4b507a1 0x58250ac3bb07ea))) (q (q (w 0x1a4231416180d2 0x816034820488c7 0x1c8a10dc0690435 0x1a43aa472380d2) (w 0x1b9e03486e68eab 0x32372c0690dc9 0x1a4101400d80d2 0x221603488848407)) (q (w 0x7ba034c0690e6d 0x6344004737810e 0x119c3e64a17831e 0x288608d81c31437) (w 0x1762513c00d0b91 0x10fc1e94a2d801a 0xa22517c40301f2 0x21344214a318032))))) (q (q (q (q (w 0x28d600685b49467 0x28de10582110af1 0x8ca51cc2110aa5 0x22fc3374a3b841a) (w 0x71c0b04a3d84b6 0x8940b04a3f8382 0xee44214a41844e 0x290e22986d49087)) (q (w 0x16b2522c1790a2d 0x44c39b4a47801a 0x292604385cc8e6f 0xa1a525c45d0a45) (w 0x293613183350032 0x132c45f873d1369 0x293e0b681de936b 0x108429184750461))) (q (q (w 0x13ac10985050f1e 0x148c4e9823094a3 0x14b418083b293a7 0x29043a6816094a7) (w 0x4d610f81348e9b 0x11f252ac83b0461 0x89c4824a5788ba 0x241633183ed0e7a)) (q (w 0x296606f89610c35 0x234c201843b1421 0x296e3b385269423 0x78c0f0816b01ed) (w 0xabe157828281ef 0x40408a83e10d45 0x19ca52ec417082a 0x24e41f74a5f810e)))) (q (q (q (w 0xfb2530c3ff1273 0x14ac2894a638e7a 0x71c4f0814894cb 0x67c39e82e102c2) (w 0x7bc1ff84b30cc6 0x131c0fa81db097a 0x29a607c876294cf 0x196a535c46707d9)) (q (w 0x1d62536c3030612 0xc341da47598192 0xe2c32d4a6f8a5a 0x29ce1c58a5294e3) (w 0x234a413c04f104d 0x100c1e94a758a5a 0x11240b04a778876 0xf4c15e845094f3))) (q (q (w 0x148c22983ec94f7 0x29fe0c2816094fb 0x2a062e680170a89 0x2ea413c1c5104d) (w 0x10ac4f440bb8152 0x2a0e051865a93d3 0x2a160a0813f00e5 0x2952543c2eb0e51)) (q (w 0x6ac52b4a558446 0x154c13483309513 0x75454480d51346 0xfc049426983c2) (w 0xfc2546c0811517 0x4545334a8f88a6 0x2a4e3d982969523 0x17a246ac24d11a9))))))) (q (q (q (q (q (q (w 0x4545304a958186 0x1a65208068952f 0x139254cc0870b69 0x23b421a44e5880a) (w 0x278617089e091db 0x7e23bac0c30ee9 0x4544da8a9b844e 0x2a7e18383b4953b)) (q (w 0x25da54bc4c7152d 0x3740a24aa1880a 0x130c5304aa381b6 0x2a9639e866294c3) (w 0x29a2547c25b151d 0x6fc0b04aa7896a 0x15142104aa9838a 0x2a762658a9c9557))) (q (q (w 0xfca556c1b30471 0x12d453b4aaf84f2 0x29ac0b04ab194ea 0x29040fc84bd03b6) (w 0xbec1444ab38996 0x2a460fd8a90956b 0x120255bc1bb0fcd 0x7ec3714ab9845e)) (q (w 0x20413587a48dc7 0x2af6066806a9577 0x2afe06d8a770c41 0x2b0634588f10d11) (w 0x1fa6199807d0fd1 0x9ec13c819d0f59 0x96c08087ac9587 0x2b1e10481e4958b)))) (q (q (q (w 0x1bbe0f286ef0be9 0x1c22103c20702c1 0x298c1f74ac98342 0x2b3602f806c9597) (w 0x132c0fc811b040d 0x58456483ee840f 0x2b260ed81e90966 0x132c4ff850b040e)) (q (w 0x26d430d4acf8776 0x81e520820695a3 0x145c569c44302c1 0x144c25a84f710f6) (w 0x2b5e08d821a95ab 0x5ce22181730929 0x2aca24ac1c30f51 0x46c53983f10c6e))) (q (q (w 0x26ca31bc21b019e 0x25b40b047a98996 0x6740ca849a9367 0x2b660b08a4103f2) (w 0x5c64ff817107a5 0x2a3a56dc4f50a29 0x8843b34a8f8202 0x58256ec5250a42)) (q (w 0x2b7e25a84f710f6 0xca431bc4670c6d 0x2b8610e85ed0436 0x18de10d821d0c6d) (w 0x238a571ca410179 0x290443548e387ea 0x9ec0298acc95cb 0x2b3606682db02c2))))) (q (q (q (q (w 0x2b22573ca4108c5 0x2b265738a41097a 0x28da023c0470b35 0x13dc53c459b8a8a) (w 0x112452089b294f3 0x111c28749b38a2a 0x143c25a89fe95d3 0x2bb6111865695d7)) (q (w 0x113a577c2b1102d 0x29e428b4af18576 0x143a53cc21b0a26 0x2bbc4a74af195e2) (w 0x584226851695e7 0x46c54d4af58436 0x11ac0438ac29537 0x46c11387bf03f2))) (q (q (w 0x9e2235c3f70986 0x2b0e1f683eb023a 0x29143b14af784f6 0x5e41eb4a458892) (w 0x2bee1ae809e95f3 0x8d257ec1ab146d 0x154161423588ae 0x2c0607281de95ff)) (q (w 0x291453c8ac915c9 0x2212564c4cb0776 0x21ae2658a4110d6 0x2aba54dc4cb1535) (w 0x2abe03280610342 0x25d2099c1950265 0x33c3fb49758a5a 0x2afe0708abe8fef)))) (q (q (q (w 0x279a43dc4cb10f5 0x17cc2a749e7869a 0x27a620989e88a9f 0x8d2214c4130851) (w 0x66c5574235882a 0x263e233898e8337 0x27e24edc4b913b5 0x21743a849f9847e)) (q (w 0x139c1e682588ea3 0xd442588327057a 0x14ac3d184ad0a1e 0x1e8e066882689cf) (w 0x27e2413c19d131d 0x86c4d9498f90ba 0x27e63db88ea9367 0x11fa557c1010f79))) (q (q (w 0x29040f84ae595de 0x145c27b8ad295df 0x582569c21b0a26 0x26cc25a84f714d2) (w 0x2c16061889e9607 0x2412532c20914c9 0x7e2482c1150996 0x29c2583c4ad0972)) (q (w 0x1945414a71870a 0x111c53880bd0172 0x4341138b070a2a 0x188c10480cf1606) (w 0x2a0e3c3863a80cb 0x1d32584c16f08f9 0x78a3f2ca410fca 0x33c1d94b0b81d2)))))) (q (q (q (q (q (w 0x2c3e18183b2961b 0x2c460678a710765 0x15ea589c5291239 0x1e3258ac1b30356) (w 0xe141d8478d8456 0x12bc25e81f2962f 0x199633288e29633 0x114c0fc821f0a4d)) (q (w 0x1f41f783f1097a 0x132c388833304b6 0x12d42894b1b86f2 0x2c7e2658ad4963b) (w 0x2c7c10d811b1635 0x132c5638ad4963f 0x132c2688ad4958f 0x1484432871c89a3))) (q (q (w 0x2554313471d8d8a 0x2c8e49687509643 0x2c7c25484d11641 0x14a44aa863a89a3) (w 0x18ba268c4d1163f 0x1e5c5414b258f0e 0x2b52592cb250996 0x288456946378c6e)) (q (w 0x30c31b8a218bba 0xca45928b278996 0x14a42968692964b 0x25a268c4d1164a) (w 0x3ac3774b25818e 0x2554349852d0ddf 0xfec328863b0d3e 0x255430b44d189a2)))) (q (q (q (w 0x18241fd85290f2e 0x134626584d10c46 0x14a407585ed158d 0x17c42f785fb07f6) (w 0x78a268c4d10c0a 0x108411b4ac783ae 0x3cc06a4b298422 0x88c595c6b703ca)) (q (w 0x2bf45944b2d8466 0xca43c483a09653 0x2cbe31c82f9018e 0x1e1c3134b3192aa) (w 0x2cd62688b309667 0x1c94293845d1025 0x79410582110456 0x2cde29587969027))) (q (q (w 0x276259cc6b90d22 0x2cdc3444b3b836e 0x2cec59c4b3d8d3e 0x18ba59ec4cb167a) (w 0x191259fc63b166e 0x2cfc59e8651166e 0x2cd626584d1166a 0x1a4459ec52b0ddd)) (q (w 0x21b259dcb3b0d3a 0xed44a48945162e 0x2d0602680970182 0x2cec34483510a56) (w 0x96259dcb31081e 0x12dc06983270fb6 0x14ac1a8820914ca 0x1242e982390fb7))))) (q (q (q (q (w 0xfc5954a65812e 0x6ec2e987db012e 0x18d43148a650356 0x2c5c52347db8c62) (w 0x3041da8949128a 0x18e41a8852b0fb6 0x2cc459d863b0c5e 0xec44a286d08fb7)) (q (w 0x29963c380c1076a 0x189c32283510a56 0x2cd459887db0ca2 0x6c06b47db89a2) (w 0x15a4392812d01af 0x84411b82230ae2 0x6dc07586ff0416 0x204a59ac5ff1663))) (q (q (w 0xde409680eb0082 0xf6c59a81b701d6 0x13d422740418bfe 0x10459e85f89027) (w 0x17c42f785fb0c06 0x10626887db0c0a 0x6dc3a28ac50f31 0x2b240f5846a89a3)) (q (w 0x7ae1fb88df14f2 0x29045248acf08c5 0x2074071876308d7 0xfdc1dd83290412) (w 0x11aa3edc6170182 0x38c1e987630a1a 0x185c0f587db03ca 0x1e1c06083f70776)))) (q (q (q (w 0x2ce459b8329036e 0xfdc26189551082 0x19944ad41eb8082 0x297c573446b8876) (w 0xc0c1d747638c46 0xc94538865b0fb7 0x87456d83d704ae 0x4bc07187630892)) (q (w 0x2a0c06080c30bd2 0x2554349846b0d72 0x1040f581fd0776 0x2cfc4208b2e83d7) (w 0x7ac31d84c307ee 0x134432741eb8082 0xfdc59b88410c8a 0x7ac32886270986))) (q (q (w 0xbe440c41eb8082 0x180c268c8ef036e 0xfdc59b88410bf2 0x7ac30285ef0986) (w 0x4940f240418082 0xde44ed41258472 0x144c0bf850e83d7 0x24403e8ae703d6)) (q (w 0x133c0fe87870c12 0x1e2c47a48df8082 0x1e2e02282ed04fe 0x16ca46fc0c711bd) (w 0x26cc21185d90bea 0x87425c811d0a2a 0x118c0f981ef02a6 0x133c0fe84cb140e)))))))) (q (q (q (q (q (q (q (w 0x86c22185149507 0x3740fa4ac595ce 0x2b1429b4ac981be 0x54c46f839303d6) (w 0x7f42658ac915ce 0x104267809100fa 0x193c2fa869c83d7 0x2b3e10f877e91bf)) (q (w 0x7aa56dc9690741 0x26cc45e41eb818e 0xd4c25c83270a2a 0x172c08e81f50de6) (w 0xca45738153043a 0x132c2f68393099e 0x2cd604385ca965f 0x7ac26781fd165e))) (q (q (w 0x6dc46f41eb8082 0x81411b84430892 0x108c0f981f5043e 0x144c28b84b70972) (w 0x49410484cb163a 0x133c04b807d03fa 0x174c0688b0e824b 0x7cc1b8821f0c9a)) (q (w 0x13d44ed8639148e 0x144c221844d0972 0x27241694b2f8a2e 0x2cbc104817f0466) (w 0x2b24092862f15ce 0x133c26581fd00fa 0x8cc57e8236824b 0x1142a242d38842)))) (q (q (q (w 0x14b40b1863905a6 0x18a431a862f15ce 0x7ac04b81250f0e 0x1f4564808100fe) (w 0x132c02084cf03fa 0x29e2092c0911666 0x29e43444afd8236 0x2b2457381530dde)) (q (w 0x1cc446f4b338996 0xecc221844905d6 0x276c0fa8371040a 0x144c21184b70972) (w 0x8162658517163a 0x7840e98ad703e9 0x30459982050412 0x133c0fe84cb1592))) (q (q (w 0x12d424787d491bf 0x7242e6806b00e2 0x2b429b80b1158a 0x2a0c029821d02a6) (w 0x7f456485dd15ce 0x1a72247c4cb099e 0x12e40f189b301d6 0x16e408e81f503a6)) (q (w 0x132c5648ae702a6 0x1974544859a9507 0x8c428a89b30846 0x7bc0fa821f0972) (w 0x4ac07480eb0202 0x2a0c0db87c3025a 0x132c5648ae702a6 0x123c2968ae7043a))))) (q (q (q (q (w 0x7f456480c10186 0x1a6a247c4cb099e 0x123c46f469b81d2 0x23c03f803d03d6) (w 0x23e020807d024a 0x5dc20787d500d5 0x12e425e85151366 0x47402d81f5091f)) (q (w 0x14c102852d0bb2 0x2b9c2ea8153043a 0x2b2404786450186 0x133c0fe81eb00fa) (w 0x132c09280c10082 0x132c5648ae6811f 0x78c08086f691bf 0x24a392c0eb0e4a))) (q (q (w 0x23e0478a83809a 0x2cbc0fa852d091d 0x14c2d6811d00b6 0x133c5738153043a) (w 0x174c47486090996 0x7ac047862f0186 0x30402084cf03fa 0x17c05e408f824a)) (q (w 0xb6403941258716 0x17ba16cc05f017a 0x81626781fd040a 0x3ac0fa8afd0bf5) (w 0x8240f081e503a6 0x17c42f685ef040a 0x23c0f585f90996 0x1f402084cf03fa)))) (q (q (q (w 0x123e2af80ca840b 0x292c0958a370096 0x87c0808231046e 0x12e427481f303ea) (w 0x132c57384490a2a 0x2b3c118455f836e 0x17ec2af820903c2 0x14b430181b70e4a)) (q (w 0x17fc2f685ef040a 0x7ac2fc84cb0be2 0x10426781fd011e 0x7ac2fc80cf00fa) (w 0x1f3c0b04205811e 0x13dc2fa85fb0892 0x145c28984230972 0x2bb22fac5ed0bde))) (q (q (w 0x6dc19a823104c6 0x3ac2fd846b0c06 0x17cc0f081e50952 0x7ac2fc89f50bfe) (w 0x81404785ef0be2 0x1c942af85fa840b 0x17fc2f685ef0be2 0x14b43018b350996)) (q (w 0x7f410282090bea 0x7ac2fc85f1099e 0x25da020c041011e 0x2964533408f87fe) (w 0x7ae08a83db03f6 0x45403e8873160d 0x144c1bc890309d2 0x2a5c0198662840b)))))) (q (q (q (q (q (w 0x5f407f446b87fe 0x5dc5204145828a 0xeec28a81f1028a 0x11ac25a84bd01c2) (w 0xca41ff81fb03d6 0x14da0a2c1150996 0x26e434f455f8886 0x61451b854501e6)) (q (w 0x78c0f0855f02c2 0x2c1c0e981db0a2a 0x19c435884cb03f2 0x1cd428a455f8c46) (w 0x290429b83790886 0x1fc040855f043e 0x188c102811500fa 0x1040a280c70122))) (q (q (w 0x8163b981f8828b 0x157e0f081d30ea6 0x157a2fac4ff028d 0x82408a84cb018e) (w 0x299a0a2c041028a 0x1a4c30b81fb1492 0x10408a8329028a 0x157e38a864e828b)) (q (w 0x19144bf8725818e 0x51602081450ca2 0x23a3b9c1ab1655 0xc0444747cf8a56) (w 0x71c37d850f12ea 0x132c56a8ab302fe 0x5fe3e78623022a 0xfb43318a9b0e79)))) (q (q (q (w 0x132c2898b1d0972 0xc242274873822a 0x24141d984b50776 0x6fc456444f81a2) (w 0x29c4184821b00aa 0x1dd42f480d1089e 0x1ae4227c8730412 0x1f3c03e862302fe)) (q (w 0xb6c16b83f282ff 0x2904226865b1622 0x12e427a8b071536 0x132c2898b1d0a2e) (w 0x6ac11c488f8c46 0x1ac444782091656 0x29c2456c6b90ce2 0x240e3f28a850612))) (q (q (w 0x86c10e805d15ce 0x30406185e9111e 0xff41fc869f115a 0x45403e808102fe) (w 0x5fe3e786510c46 0xe4c1948b270121 0x5fe3e7817f0c46 0x1f3c35c8623089d)) (q (w 0x454265893a889f 0x5fc52f844e915b 0x297c447417f8f9e 0x223e17a847a889f) (w 0x34431189030dd9 0x87452f805d044e 0x8243ba85e90436 0x5fc1fe86b9089e))))) (q (q (q (q (w 0x5fe3e78623022a 0x1514227c045012d 0x240e33886b11652 0x81c3d18b050bd1) (w 0x81e31184b5097a 0x1cf427f81530a05 0xfb433187d504e6 0x132c0328673040e)) (q (w 0x2bda032c7cf022a 0x4941d384bd0c16 0x13c52087e503f2 0x45426586730f46) (w 0x496068852d0c46 0x1963e78a5f00c9 0x1dd42f483290249 0x1f3c092c52d0d72))) (q (q (w 0x1f3c296806514be 0x81e16d83ec80cb 0x1f3c03282090249 0x2a12032c7cf14be) (w 0x16c57387e5074e 0x30c2f481258f46 0x2043398903074f 0x14b435c862300fe)) (q (w 0x242281c7cf019e 0x33c2818673074e 0x19ca1d3c7cf0c46 0x3443e78623024a) (w 0x1ae41d387750bd2 0x1f3c52f87cf0a5a 0x5fc3e7865100ca 0x28e2032c041028a)))) (q (q (q (w 0x1b140f088650446 0x269425484a1062e 0x4961bc8b1b10be 0x2b5458e800b1159) (w 0x5fe2658329028b 0x8e404b81a51185 0x30c30b8a20874f 0x79407183a7018e)) (q (w 0x1d4c5594503822a 0xde41d082eb0df6 0x140c3068645018e 0x5fe0bf8209022a) (w 0x1f4048822b0a45 0x114c39e819f160e 0x2c7427483ed0cc6 0x140e08a84cb0a26))) (q (q (w 0x2c74331879310e5 0x140e28181e10952 0x185c10d8a491535 0x74c07183a7018e) (w 0x140c10481e103ca 0x6cc2104503822a 0x140c39286448df7 0x904092417f82fe)) (q (w 0x31c1bc885d1636 0xa7c1d34125822a 0x2c1c3ab83ec8a07 0x110c28a84b509d2) (w 0x2924392c4cb1566 0x4960928617022a 0x177410d81cb1435 0xe9c06380c30c2e))))))) (q (q (q (q (q (q (w 0x49410481e501c6 0xc5c38e4125822a 0xde44d28b1b0942 0x192c31f8645018e) (w 0x4541ed8471024a 0x1940bf84cf0a6e 0x12cc3bc41258082 0x148410f845307e2)) (q (w 0xde458d84a10d8a 0x132c0a2417f8996 0xfb4331819f0e7a 0x132c2898b1d160e) (w 0x12d44824145822a 0xe9e05685150166 0x51c07f817b02fa 0x2a7410f8237034a))) (q (q (w 0x33c08a84cb03f2 0x38c17085f481ff 0x12f425981e30cc6 0x3fc2fac11503a6) (w 0x8240a2852d0072 0x24404b807d0a06 0x22b207fc1150652 0x51458e86630066)) (q (w 0x38410141458652 0x27843314503896a 0x6940a3850307da 0x7e454d821f0462) (w 0x662281c1150996 0x51c1d983f10912 0xcd401c837104b6 0x66625480930da6)))) (q (q (q (w 0x38c0cc807d0a05 0x8240f081e503a6 0x51608a8329028a 0xf241e382b51345) (w 0x129c0ee87651496 0x267c17b41998946 0x15d422e8a89137a 0x6644a087b30a7e)) (q (w 0x20403f86b70416 0xbdc3b9823085ef 0xf1c2ef42f78102 0x92c28a87a30846) (w 0x1d941b88905096a 0xbda244c4a703ba 0x177c2f385e30bae 0x1d425a82068a07))) (q (q (w 0x51c0be817b0a2a 0x81e0e281150996 0x81c027824b1159 0xbdc30c42078652) (w 0x1c76308861d0c42 0x2a6c28182071482 0x132c0fc8a9d043e 0x5d41d34207822a)) (q (w 0x12240f1417582ee 0x5d40a380e303ca 0xfb20bac115043e 0x290407083a7954a) (w 0x81c049803902ea 0x4540fc8a9b153a 0x1f5445641758996 0x81e26584bd0bea))))) (q (q (q (q (w 0xe4049871d0435 0x8c407181a5028e 0x5d410f820903ca 0x4540fc8a9b153a) (w 0x5d619482070996 0x122612587170cc5 0x56c1d345f5810e 0xe9e08a84cb01c2)) (q (w 0x14b41d385f502e9 0x3fc06080c3028a 0x132c296863681ff 0x29c05a41458c1a) (w 0x2a6c0bac4b30342 0x33c10e821b1482 0x6863068873022a 0x17521d3c0870bb1))) (q (q (w 0x290432685d90f46 0x45426581f9043e 0xc9a31bc64f0c1a 0x24141d286d1057a) (w 0x12e425e84bf0a2a 0x21aa31bc0cf0c6e 0x87410d8a4102ea 0x45406786370a1a)) (q (w 0x5141d381a10c1a 0x5ca07fc0ff0652 0x132c55981f90eae 0x78c0ea8198828b) (w 0x3fc020417383ca 0x2bd412c40ff824a 0x89410184b7064e 0x49626581f91536)))) (q (q (q (w 0x12e425f87a11391 0x185c3b5862082eb 0x133c29b8175024a 0x24406385cc824b) (w 0x454092807d010e 0x496267832906a6 0x86c029841f0159 0x2a6c520813f0282)) (q (w 0x45426581f903ea 0x201c139800c82eb 0x86c2898af509ea 0x2c41f380368333) (w 0x60419180ad0982 0x3201bc0cf0a2a 0x201c0c1827300ae 0x1ea0d0c4f50a16))) (q (q (w 0x2640ee8545062a 0x2b45958a37064e 0x11340c08a8904b2 0x68428a80370846) (w 0x5cc04980110332 0x178c2eb8503002e 0x5d42f385df001e 0x2a6c1fc80cf0436)) (q (w 0x50409f813d044a 0x2c14520816303ea 0x132c08a81f9043e 0x28dc595403787fa) (w 0x6ac22e81928133 0x153408480590132 0x1662a2853f0ada 0x8bc40389110901)))))) (q (q (q (q (q (w 0xcd40f0825b04fe 0x42602c831903ae 0x24c1d580710a05 0x2b401c83270162) (w 0x11340c0814304b2 0x87c0f38a4102ee 0x1f92058c0cf097e 0x33c1d283ab1012)) (q (w 0xbc0cd880c827b 0x4f405e800f00c6 0x2c40f7813f0282 0xff408a84cb0652) (w 0xc9c1d280cf097a 0x2c1425f83f9117a 0x82407185150a26 0x74c25c81e103c6))) (q (q (w 0x20641f94037806e 0x78412d827f045e 0x16418c81d7066a 0x24404980f3007e) (w 0x1adc10f82f702e6 0x18640fc8b0505aa 0x384308861d0c42 0x4841ed803701be)) (q (w 0xfe41fe81150996 0x8bc4038726806f 0xcd40f0825b04fe 0xf6c02c831903ae) (w 0x8ac595406385aa 0xfc08480b18446 0x201a084c2d5008a 0x1c5c260803f0162)))) (q (q (q (w 0x92c12485a90b66 0x4f604381150996 0x187431081090c31 0x244061809307b6) (w 0x16cc01f80628213 0x8ac00885b90b52 0x74c0f081e30412 0x243c0618109027a)) (q (w 0x1f404380910126 0xfe41fe8121006e 0x1f9201bc041022a 0x22f43d18327074a) (w 0x183428a85130bb2 0x2a4035410981a2 0x6fc02e80b50282 0x42410d82270dda))) (q (q (w 0xfe40ba84b9097e 0x4261d380d10c1a 0x4f611986fb0471 0xdc58281090ba9) (w 0xfe41fe81250082 0xde03280ff0082 0x223a032c31706bd 0x3fe4cf8297084e)) (q (w 0x3cc4a082530dbd 0x35422e80fe8213 0x7940eb80f10a92 0x262c2cb40ff83c2) (w 0x4961998677062e 0x96209fc37905aa 0x292c2cd41438572 0x78c11584a303ae))))) (q (q (q (q (w 0x4c1e4417783ca 0xdbc04d80648303 0x15642ce85931346 0x2a242408a3705ea) (w 0x82c11785150846 0x19627e82090422 0xb4c09e814d146d 0x268c4c782828137)) (q (w 0x117421383c30af6 0x4f64a582fd0fda 0x824105822f00c6 0x424058817701fe) (w 0x2a6a031c2d50d6e 0x26d44568207010e 0x32a0a6c3bb07f2 0x262c0c9c5810aba))) (q (q (w 0xec19b833506fa 0xb542f9806304c6 0xd742aa809e8077 0xc6403d855b0666) (w 0x8bc09e80590196 0x5dc07f81dd0416 0x1adc16a85f30162 0xbf40c940598212)) (q (w 0xcd4144837d1316 0xec02c8263066e 0xca416a814d0bf6 0x17fc2f9812107b6) (w 0xee3018393022a 0x14b41fe8ae115a9 0xee26585ed0076 0x75c03d8afb0665)))) (w 0x3fc2a2820b0632 0x166084855905aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,3173137230899041058820),(6,119860593524871),(7,9664774160),(22,113260906021007),(27,139103723773977),(29,5132021626030335207607769730580502),(30,47831507476487),(32,139103724437591),(35,2751668241),(44,8214655695968065871580781453950982),(50,2821384568758540379458440075287640211754065938),(51,138555311210682),(52,1121490876557967510),(71,140754200354985),(76,122105418945721022875549702),(77,1819516378978623520),(78,62129319755838),(82,122058542596238),(88,32040260759362776038907910),(93,8191210156570828718221),(95,53332152991766),(106,262463237818372264577114095620),(107,1324114368627269641),(108,103907406004260),(122,88255311515560969450618884),(123,10773348928149529100292),(125,11544101029),(126,15302197413),(127,18777495625970108732043992912271294468),(131,1324083581899038726),(132,6778429445),(133,19949416080169151068422148),(143,1035923583082487942),(146,2292174759029812583535615030771716),(151,62125158727705),(153,126455716831369),(154,6789077419549272883263),(156,8389492796),(158,153825244167947127105979348130903760347153),(159,279806489139394929686701326340),(161,15302533317),(162,348491185451042873031696923263953827709050),(166,8855477612802951422005),(168,37480611392548597437677612),(172,901179),(174,126457663250575),(176,102266259734690),(184,8707908163813707751592),(185,2292174759029554234534193957011492),(186,5132026579604213489299241213018257),(191,1044962118283829335),(192,454917440850173957),(205,9076838540038198648975),(215,14610330271413866733609),(216,32988368994321),(230,238717171281231877),(231,9076770979996205637767),(232,126457663250599),(236,1459221259950268420),(245,1121523315170943126),(247,104465954029718),(251,8389378110),(256,2271899778577775274351287710793772),(258,9076599816268303269920),(259,72544109506577125394948149),(268,8191210140627239051399),(269,139100905914530),(282,279808000370424893023302664236),(285,1097795),(290,13221773446),(291,126457663250566),(292,14161297542),(293,1859718),(298,12027736550504854511622),(300,15302492357),(308,1260139123313586629353800845709279248978903044),(310,13503521126143398363182),(315,126458200178887),(316,117661570228358),(317,131957436039342),(327,14563614787),(328,548905),(331,15053020595190753755202),(333,13758644358),(335,11073454133),(336,13892862086),(338,463926292795170823),(339,14698168454),(340,119860593524899),(343,51132458647620),(352,138554573168781),(359,4058707082415199346758),(362,7584014415),(364,62568921720526574835605640),(365,131957436063918),(366,8191295734861366821014),(367,9076770979996205965462),(372,1085494518219399313),(376,123314603042287727034376258),(379,2292174759029554234534193956855831),(414,68727060865077),(416,999917878962077846),(419,140754468921580),(428,67627347927078),(432,1008928926440472731),(433,137453853434066),(479,33551713339422674849775653),(500,131407277514886),(504,1071984270166769830),(520,62129319952422),(525,563017031214809165),(526,15101313239),(528,222108462866476),(532,279807395833728110513388732462),(538,13429734148748914294828),(539,13429788193594314162220),(540,110016271317446433922424869),(551,2147688453),(552,1135039063399170220),(556,62129789599789),(561,1040435979876663446),(565,9187519004480455909527),(566,131957436235982),(567,140754200363223),(571,32040113316021723254480940),(580,1044962118485688454),(583,1824010627857973264),(584,83020040880215),(585,1328598175166021636),(586,8892267488468502978696),(601,1071984270166614182),(616,9187519006122944765993),(617,62129320009815),(619,563003286044237904),(622,56631426015279),(625,68723436593188),(626,9187586560124268249257),(627,139104932864184),(631,68726724984891),(633,6308732987),(636,8523395679932774629526),(637,136904768676024),(639,131957436039345),(644,68725651120160),(648,67077122302031),(652,4027015221),(653,483381),(668,1751936540138848260),(669,83019436843078),(670,1769950938648330244),(671,1787965337157812228),(672,9445818460804647608401),(673,1751958533056086060),(674,1823994134176776196),(675,3318039),(676,1842008532686258180),(677,8389107736),(679,108099036648620036),(680,1801453046631383046),(681,262470492037476332793191841836),(683,55530706542662),(684,3318043),(687,1080917242721763360),(688,3350817),(690,3252517),(691,3350821),(693,3252519),(695,3350823),(696,1769972931565568044),(697,14352044320389790793794),(698,1783483730447679532),(699,14499618272979467206722),(700,1819512527466643500),(701,1842030525603495980),(704,14794766178158820032578),(705,37480611536681379444654146),(706,17614319690372888063741565640026431525),(708,3252549),(709,3318085),(711,3252551),(712,3318087),(713,14942340130748496445506),(714,3219805),(715,14610298737421724516418),(716,1040435979876712614),(718,3318109),(719,2271892347914856037619194541916176),(721,2535563670948496279326199804018734),(722,3318111),(723,32040076413534073967444034),(724,1097835),(725,12876304794493026664514),(726,11275386920),(728,12950091770787864870978),(729,15301918820),(730,16912531580),(732,16107225200),(736,13540387581146570522690),(737,14610325770565971460142),(738,14362394710),(740,15436136550),(741,1097752),(742,15033483360),(744,1153060609002791128),(748,1097780),(754,14610330274165867102252),(762,1044962118485688471),(768,62128782958640),(773,7674633757517434462344),(775,15053034108739421585474),(777,1031448572636463213),(783,486444289657053225),(789,563005483322351657),(800,2150175605558518084890695901233196),(811,262463237818372264577114382342),(813,1117012568181407864),(815,1044962122311188646),(817,1044962122311188649),(818,8892393620049025802408),(819,123314344702291855880503355),(820,68727060865041),(821,2048766033420227578026672261546020),(823,126449676247092),(825,16644096120),(827,14647138180723541983236),(832,68725785616455),(839,68727664844845),(845,88859811116179601865359365),(850,1080924390957080656),(855,68726725271643),(857,255045269358210324930184134660),(859,6778429485),(863,56631157776466),(864,463924093772251215),(865,1139548160516333618),(866,6308913214),(867,56630687858696),(868,56631157776406),(869,563003286044123168),(870,67077793439806),(871,131956831281204),(872,123710025072692),(873,51682885394454),(874,60480052568134),(875,67077793366063),(876,9335137996365948010692),(877,9076811512942943682710),(878,60479448473622),(880,1153060609002873020),(881,140754200232105),(882,9445872479810987868322),(883,105015844151461),(884,30225949706249592599789572),(885,1071984270166769833),(886,855785096015585430),(887,1153060599606190121),(888,6510305342),(889,116010826121366),(890,1139534415481462938),(891,1107986674544197683),(892,62129319952446),(894,51682885484566),(895,55529364168745),(896,62126568054816),(897,8389492795),(898,8389361724),(899,454896551270432809),(900,67707742001203571661652110),(901,62128917020689),(902,68725651243061),(903,5570527285),(904,53332153090118),(905,62128917299232),(906,62128917241888),(907,13355991174),(908,1121527164670107874),(909,2271904730338006202848682145497134),(911,6510329873),(912,2150190453584585897409895756611588),(913,76171182117838041390874820),(914,626470506219363885587121848470),(915,9335178504565552709680),(916,13355319364),(917,563003286044147789),(918,68727664902197),(919,563012082606932009),(920,62129655382057),(921,463926291520200745),(922,16845094974),(923,104465954054279),(924,9335160511064878760114),(925,62128917282841),(926,131957435981998),(927,563003283896442905),(928,68723033899040),(929,62125158744089),(930,508960088904769561),(931,43985163067417),(932,68727664943149),(933,563012079385387040),(934,8191138089631076319382),(935,38487470710809),(936,4501510013224797978668),(937,10133700633),(938,1013422079700615318),(940,6510313489),(941,7584096323),(942,563009333827764284),(943,53332622835737),(944,92368640614409),(945,1117019713530331256),(946,6308741171),(947,33551491928950896100589612),(948,77380440041898040045920390),(949,62128917241881),(950,22542136057878),(951,454892702174330905),(952,563012079385313297),(954,62126433706001),(955,7674638263316085088398),(957,53332152991795),(958,53332488675360),(959,1107989974287040563),(960,72845455256526777146785932),(961,53332622442513),(962,62126433837088),(963,2751725593),(964,963862685744357416),(965,2150175606767665287957705822248969),(966,67624193400865),(967,563017031214342189),(968,32988100558865),(970,1153058409308528856),(971,1153058410315186401),(972,26391030841369),(973,1044961022799618212),(974,59380406312996),(975,62126567981073),(977,95119098388615),(978,495452589698629654),(979,62127104729096),(980,8781695141205238923414),(981,67077793439838),(982,1121523316177813670),(983,1108004270018969750),(984,1010196855158174857030877593632),(985,15089828501747556081668),(986,60480052568102),(987,1107994922089595015),(988,1843415),(989,4612194978515151822873),(990,56631157776422),(991,1071984270167023791),(992,62129320009766),(993,7584178217),(994,8389509214),(995,563017031214735420),(996,9076870067985173766183),(997,1121523316177961144),(998,1071953480082833553),(1000,2292174755705008275632159359090732),(1001,1080981565830127687),(1002,9076843046387410083975),(1003,68727060881502),(1004,8781690634858913120422),(1005,8302034751047723122833),(1006,8389492828),(1007,8892371100950437871782),(1008,43985028849681),(1009,60480052453414),(1010,8191129076934129139857),(1011,62129319575569),(1012,6788910782514165637202),(1013,62129655570480),(1015,72846082459336082153635976),(1016,56631627399206),(1017,56631627538470),(1018,9334899240156768485456),(1019,15101255888),(1020,131951059673112),(1021,262463237818372264577114251273),(1022,9076870068535266418886),(1023,9445872513899606876357),(1024,8389509182),(1025,9445872508951535845429),(1026,563012082606710825),(1029,140754200223928),(1031,499953440211329074),(1032,139104060145843),(1033,9445872508401713111244),(1034,16980336855),(1035,307042076661112988414421516332),(1037,6912958551),(1038,26391030824985),(1039,1117015317564457080),(1040,62129320009798),(1041,508962289739964441),(1042,130299712094288),(1043,72846599139315178533879943),(1044,7584178256),(1045,508966137896763471),(1046,62129655570512),(1047,16912310332),(1048,68727060865084),(1049,8389484636),(1050,68725651243067),(1051,68916667433457500624855065),(1052,9150584978438899777656),(1053,8187682863),(1054,307042983687519092713074475052),(1055,307042983687519092713074475057),(1056,1139547611097505960),(1057,10847149441632870662150),(1058,7181475876),(1059,8389361723),(1060,68726255394893),(1061,53332622934041),(1062,56631425687559),(1063,56631627227183),(1064,59380540940324),(1065,463924644199129120),(1066,59380540940356),(1067,55531578957860),(1068,1108003718585270438),(1069,118210252128422),(1070,876638),(1071,770107),(1072,454917444944371744),(1073,56631627014151),(1074,67076719501344),(1075,8389091360),(1076,53330877554705),(1078,1026940575633997924),(1079,454889953395154949),(1080,91812442480648),(1082,13221798022),(1083,7382483003),(1084,1819512527466668073),(1085,1085495069049110703),(1086,981902380337037398),(1087,43985028849689),(1088,1108007568553459783),(1089,262471701406026817888745537580),(1090,1139540459775164578),(1091,16846094532),(1092,55530034888709),(1093,56631627382820),(1094,563017029805285453),(1096,55531914371117),(1097,1121528813870309560),(1098,14942340134597927993410),(1099,14610298741271156064322),(1100,53332622827552),(1101,16711868612),(1102,1153058409979633879),(1103,2147688465),(1104,68726724976693),(1105,9076798001593969074199),(1106,68722698330144),(1107,76473634834578745536864390),(1108,609131789255712101700819615776),(1109,53332622385169),(1110,8560329705974331154566),(1111,8892267488468502978700),(1112,6493974569610130817159),(1113,15089670863666976956420),(1114,47830903496711),(1115,463926291117498400),(1116,563005485335814212),(1117,68726255534157),(1118,15906668741),(1119,127008962560169),(1120,56630218186820),(1122,56631426162767),(1123,119860593524760),(1124,101166815191190),(1125,20771378196846996932004104412875571244),(1126,101166210342935),(1127,563012083211083824),(1128,1139548160853377249),(1129,1153060609606951141),(1130,1044961018638082117),(1131,855785096015429767),(1132,74357424381469331744276614),(1133,62129319985231),(1134,1139548160047677613),(1135,127005942448278),(1136,68727060865116),(1137,1085497268072390820),(1138,9335174032860353700024),(1139,1121526065091354820),(1140,11275526184),(1141,1121523316177813639),(1142,277331515939669825596911108140),(1143,136905171460325),(1144,1153058409308528824),(1145,508967237274173517),(1146,2150168177918503742550628370685956),(1147,14497235013),(1148,118761685827719),(1149,436899747497435168),(1150,563003285842878496),(1151,9224493560170953719986),(1152,136904097587350),(1155,130298906689572),(1156,1712195),(1157,9335137992517187010705),(1158,6510272579),(1161,8523368657784919343254),(1162,59928753053766),(1163,15906177189),(1164,68726859505751),(1165,68723033915428),(1166,1153058409979633880),(1167,1108007568621101254),(1168,9076798002144061571207),(1169,136904097587335),(1170,72846340682231216505757705),(1171,9076838537839242788999),(1172,1121528813937500375),(1173,9335137996365948010660),(1174,55528357437448),(1175,140752589668568),(1176,6308945987),(1177,1153045214162190431),(1178,1153045214162190543),(1179,139104396091589),(1180,74357498236005668575559814),(1182,1130525566757953671),(1183,136904768684201),(1184,55528894382085),(1185,74357129233564152391852194),(1186,1153060607324987597),(1187,123709958062288),(1188,1153045214162182304),(1189,7584202769),(1190,7584145475),(1191,62129789599785),(1192,8892253978219376681096),(1193,77380144848956864486310063),(1194,6509895705),(1195,9076798003793396162710),(1196,1044961022799544488),(1197,1139543212245655740),(1198,968378385436033174),(1199,9335174032860353724600),(1200,1040432680939102358),(1201,1108010315654938774),(1202,1567320846287716433),(1203,53332488675353),(1204,436896998047211552),(1205,2515281263461055165612601863847968),(1206,137451705696443),(1207,25994340330651076257693700),(1208,122609573044256),(1209,53330340872217),(1211,140754200363177),(1212,1153060606586691772),(1213,47833453633555),(1214,56630687506451),(1215,139104932995241),(1216,75264081708555524902273188),(1217,60480052543575),(1218,60480052568151),(1219,423386199231766547),(1220,56630687973398),(1221,62129185644621),(1222,56631359102998),(1224,563012082741321764),(1225,563012082741321808),(1226,981897982155816976),(1227,9445818456959444689056),(1228,62127776063527),(1229,15101255876),(1230,32988368936977),(1231,7382720599),(1232,8302034716959037333646),(1233,262472003526792244406432153644),(1234,53332622811168),(1235,9335174030110970544343),(1236,136904567357609),(1237,136903760986136),(1238,307041169708493862060008505410),(1239,262463237744553761983627837444),(1240,136904701575337),(1241,1139548160047562914),(1242,1080990919531282601),(1243,8412679160296561352741),(1245,32038674249289998237229062),(1247,8707894651363544891560),(1248,62129789739056),(1249,1008926177124515936),(1250,262470492037476332790507159556),(1251,55528894382121),(1252,140754468831411),(1253,67077793480783),(1254,9076843046387410583687),(1255,55528894382125),(1256,119687567288493311217205314),(1257,110621214004751793209720892),(1258,68727060881470),(1259,454892702644117512),(1260,454892702644117529),(1261,138001058545758),(1262,9076870067985174806567),(1263,130857387729065),(1265,309517049897745085402662322236),(1266,59927410679853),(1267,1121522765952377038),(1268,309519165997544756919495245870),(1269,14462706743492684611590),(1270,109408991109221),(1271,2535576054278599099717986134999084),(1272,3557138468),(1273,56630687957060),(1274,3557138473),(1275,15053097165180512075842),(1276,75264709109552351578308743),(1277,490917101146767368),(1278,2150185499406392676243147325759494),(1279,8707908163813707710632),(1280,110016824881920223570468905),(1281,7305658333200229924999),(1282,508967237945319486),(1283,135252682408099),(1284,1153045213624926303),(1285,1139536612424048813),(1286,15089733919010300411908),(1287,62129319895102),(1288,9445872508951535845545),(1289,62129319895062),(1290,1085497268072390852),(1291,8388993063),(1292,68723637919792),(1294,136904768676009),(1295,56631157776446),(1297,2150190453584401461496005454520324),(1298,53330475089945),(1299,1035947774888738918),(1300,8389042212),(1301,562979093835227141),(1302,119860593524788),(1303,1085493419445690537),(1304,43985162919943),(1305,10847149439983603220503),(1306,1135026966690889852),(1307,1819512527668027438),(1309,68723637968928),(1310,1031417229239443508),(1311,1085469776657326242),(1312,12819202210),(1313,131398552559686),(1314,9445872504003733766317),(1315,981897982156013608),(1316,15033622624),(1317,67077793103919),(1318,47834259292167),(1319,490925348289396781),(1320,1819522976518586421),(1321,9335137992517187395744),(1322,8187772975),(1323,62129655119919),(1325,255044061170305523542269575212),(1326,11342766187),(1327,16644235384),(1328,75264155684703894810968198),(1329,609139043437913678974176051366),(1330,77380587521266231118471193),(1332,9335097462319832473769),(1333,74357830281905344559308966),(1334,9150598490336890331256),(1335,9335137992516784357521),(1336,1117016417612955768),(1337,1139543211977072800),(1338,1139548160853319905),(1339,9335137994716478775460),(1340,1153060608197116066),(1341,623994323909329235073576566948),(1342,74357498236005665353973822),(1343,102266125434927),(1344,14942871558802255265796),(1345,2751668246),(1347,14027382852),(1349,1677901831),(1350,5838675975),(1351,1044962114592628775),(1352,9187518997880366186646),(1353,2150158273491163044391430960373764),(1354,1116971880478416921),(1356,16912670844),(1357,127005539819670),(1359,9445818456959042035872),(1360,140754200338601),(1361,1044936280432255139),(1363,9335183032362221281449),(1364,837766848812695697),(1365,32038969473756369778688004),(1366,62126433869856),(1367,91816133902423),(1368,9335137994716411666596),(1369,72846340961457692071968918),(1370,53331011706888),(1371,7584145425),(1372,508966136889974817),(1373,495452589698260999),(1374,792713258540826760),(1375,1139536611148849264),(1376,77380439942792452984569952),(1377,74357719601440902302318798),(1379,3557064723),(1380,135252279582870),(1381,74357793388417197140197542),(1382,72544367558310182723395720),(1384,8855468575364106969190),(1385,1153060609002422434),(1386,633901773749088905377799962786),(1388,42540285934637030551620360008241528982),(1389,436900846740561952),(1390,36876037950913222093062188),(1391,626473529050466816413817733282),(1393,8191129076934129139854),(1394,20605326119331164229889256190315462700),(1396,1153060609606852813),(1397,77380587570814634991911080),(1399,9076626844464614523042),(1400,9445872513900076630225),(1401,20605326119331164229889256190315429929),(1404,8707894651363545030829),(1407,1062963875027648657),(1408,270245118056177705),(1409,9335097462316342780066),(1410,204817),(1411,138001461330070),(1412,508967235126427693),(1413,29140413915141),(1414,140752589668560),(1415,9445746397715132317841),(1417,1139547611097522392),(1418,1842034377115516977),(1419,1153045214363582624),(1420,124807321944214),(1422,140754468757692),(1423,77682819048201098734870553),(1424,92365486719001),(1425,302091223272172702973672366088),(1426,6509764616),(1429,32040260759361126771572742),(1430,32040260759361126771458054),(1432,34156065573279591496491040),(1435,1139547611433074913),(1436,76473634969701022371283040),(1440,633901773084934052325332688921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507701,get4 s2507701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd41be898b0b25 0x17ec02c8263066e 0xca416a809b029a 0xec30185ff0be6) (w 0x16602080370be2 0x2ac41318b2b0bf5 0x88c25480e3066a 0x17cc11981e103ca)) (q (w 0xff456a82090bfe 0x132c2f680590a5a 0x10401b85f10076 0x76c53f85708077) (w 0x172c0ba855b0f46 0x5cc09e85cf0196 0x17cc105822b045e 0x1adc06085ff0bda))) (q (q (w 0x180c194814d0bf6 0xf0c1be826880b3 0x845268331049e 0x7840f280ff0952) (w 0x18e35b810905aa 0x7e424487a31481 0x5cc09e82070b9e 0x82c115822f00b2)) (q (w 0x5342fd86b700c6 0x17fc2f685f30652 0x180c03e81150996 0xbd42ab40598726) (w 0x3fe197837d0b26 0x120209ec04f1405 0x252c0dd879f077e 0x96c09e85cf0ff2)))) (q (q (q (w 0x75c0f180ff0662 0x172c00b80830632 0x17cc194814d0bf6 0x151c16a807d022a) (w 0x1642ff86030136 0x16601b85f10082 0x7840e984a30289 0xff456a82090bda)) (q (w 0x132c2f680590a5a 0xdc2f88041022a 0x4fa01dc03b00fa 0x1b4c30185fb1282) (w 0x5fc1bc83fd07f2 0x16608a85ff0be6 0x20e104822f0e4d 0x20a02cc0590bf1))) (q (q (w 0x1c4c031822b0e6a 0xfe430185fb05f2 0x17cc0bf837907fa 0x17e402c81150bfe) (w 0xdc2f880410076 0xee0b28238806f 0x29f2020c21103ca 0x16625684b509d2)) (q (w 0x4b2031c0d11215 0x6dc4eb4083836a 0xaa4006824481ff 0x46c569413f84ae) (w 0xff408a817e828b 0x51606e8144829b 0x170a0b9c0c70465 0xcdc36e8677059a))))) (q (q (q (q (w 0x1c9410e8ab282eb 0x27aa0bbc11507fa 0x33c52941938a7a 0xccc0c886c48333) (w 0xd8a0bac1750dba 0x80e27a81a1863a 0x28da103c0c70ed9 0x1912134c68d1502)) (q (w 0x88443c42d38ed6 0x1662191c2390466 0x10bc2f2432f8202 0x6bc17a848108fe) (w 0x12a40ef41af8b2e 0x6dc0dd85d283bf 0xc5c33b81ae86bb 0x16c03641af8666))) (q (q (w 0x1d9427486c286bf 0x10ec471436f8a4a 0xe9e12c8326874b 0x19921d5c31d064d) (w 0x129419843bf8876 0xf9e17d85e08793 0xb6405a83610179 0x1242f442d980ba)) (q (w 0x143c45e832686c3 0x74c06c8512883f 0x107a06cc1f9160e 0x107e25684b109aa) (w 0x234c50884f5027d 0x4fc27a88d2889b 0x10ec47788e708ca 0x140e54680d489ab)))) (q (q (q (w 0x25242e88307148d 0x15043a3450b876a 0x102c324866f130a 0x1862286c6470c4e) (w 0x254c0b045418dde 0x12d427b8a69147e 0x17f22a6c4030876 0x4242814555930a)) (q (w 0xd8a281c1e501e2 0x155e27a831d070a 0x11320ccc38b0331 0x12dc1d3444d8a9a) (w 0x144c45e88868a9b 0x24d4523455b8a2e 0x122e2e884410916 0x142c24580ab0a2d))) (q (q (w 0x139c20f84df0dde 0x2d042fd448b86a2 0x1532285c63106a2 0x2cda2a6caf1128a) (w 0x1004469855d895a 0x13d43ff83aa8adb 0x144c1e688868b33 0xaa412443cd8a2e)) (q (w 0x12dc574859b801a 0x15722e1c13f064e 0x15761a88513079a 0x214412788911079) (w 0xee407587330e0e 0x178e01b868a8baf 0x12a418b845f0bad 0x175a2f2c6bf130a)))))) (q (q (q (q (q (w 0x175e1be8297141a 0x218c31bc4a913f9 0x1b2435f84610c9b 0x217c42e87f3130a) (w 0x13f41bc890d0bca 0xdc319466588e2 0x18ba332c6650dde 0x7ba332c6650dde)) (q (w 0x1f4362821f03fa 0x1ef436486bf0202 0x1a5a33bc379099e 0x19943448677006e) (w 0x69e0d382368ccb 0x13c433bc6bf0ea1 0x24b444186c3862e 0x70c02e80730072))) (q (q (w 0x17540668ad3030a 0x269417582ed05f6 0x192c30684710742 0x17c236ec63f06f2) (w 0x189c36e86df818e 0x12c04146dd8cca 0x199436e86448107 0x69a332c6650c8e)) (q (w 0x48c0ef41a78446 0x1262091c7bd0d7e 0xe8411c82eb034a 0x1b7618285ce83bf) (w 0x29e237dc1c30b9d 0x1b7424c86fb0bda 0x114c0ef80c70192 0x200c09f83790a42)))) (q (q (q (w 0x234c27a84e90876 0x1f3224cc6e10412 0x175453c81c3155e 0x148422981df0192) (w 0x10ec30683bf0c92 0x1b8410488d309d2 0x77e332849906f2 0x984143804d0bf1)) (q (w 0xefc3458803049a 0x191433281df0c5e 0x29240fc41df83be 0x77c37043bf843e) (w 0x31c2f741df8cca 0x19963c487130933 0x145c21182f90e61 0x1eac25087e88dbb))) (q (q (w 0x1eac25086be8df7 0x1c9617d85e68e3b 0x164a393c7870c05 0x269421089690d86) (w 0x8e40d682330742 0x19b410486c386f2 0x180a39ac6390d5a 0x77c39a8757818e)) (q (w 0x18ca3b9c7150e6b 0x1bec2fe47798e3a 0x31c1bc803703fa 0x1cd626787350ee6) (w 0x1d5c0ef87270c71 0x126438a472783be 0x1b7639a87270dba 0x1fac211840d15d5))))) (q (q (q (q (w 0xdc34584cf07b6 0x87432286ef0d12 0x18bc0ef8691036e 0x1fac2f147158dba) (w 0x18bc34881b70846 0x1c5428b81df0dba 0x13c4108867683bf 0x9f41e545e3862e)) (q (w 0x178c0a8816b02de 0xe844b4885f0c6a 0x1c443788223018e 0x5462f78631062e) (w 0x189c31a86291655 0x1bc4111847102a2 0xc5c19987110042 0x26941d08969135a))) (q (q (w 0x18a44b38635018e 0x18c4194878909fa 0x77c26785370bde 0x10c3d941518726) (w 0x10e021809684fb 0x115c33bc2670da9 0x21bc41f83ca8dbb 0x24c447a825301da)) (q (w 0x49c2b780d68e2b 0x9b4073892d0b8e 0x3b408540d78ea2 0xf74255812700ee) (w 0x8ac37f80d70772 0xccc1988021045a 0x9fc59140d78446 0xee43a840ed8d7e)))) (q (q (q (w 0xacc1e280e7093e 0x1ab2073c2b710ae 0x28042f8410b8f86 0x13f438a85730b6e) (w 0x2174498847102a2 0x149442f80d68adf 0xe841ce835b0a42 0xcc238ac3171262)) (q (w 0x11c438a831701da 0x15bc1cf835b02a2 0x1bc406b899e81db 0xc5c076885f09e2) (w 0x24c423881510ade 0x19da076cadb01af 0x31c01b85fd08be 0x187a06bc0d701da))) (q (q (w 0xe742f882b1055a 0xa344d280c701ce 0xde4238815101ae 0xe4c0ef84cf0a6e) (w 0x39e1bc8ada81af 0x31c07385e30d85 0xe7c2c1864706f2 0x31c073837909fa)) (q (w 0x1a6432e84710bf6 0x17ea076c0d702a2 0xde407689a5018e 0x77c267853701ae) (w 0x64413640d78726 0xeec20640ed8a42 0x108c07183d707b2 0x1f84240812d049a))))))) (q (q (q (q (q (q (w 0x161a0a8c1b90096 0x23dc143426d8a72 0xa3635f8261062a 0x9842528a33066d) (w 0x11c429b43158d7e 0xfd408e83f086b7 0x1afc2d686330a73 0x178e09981f88adf)) (q (w 0xcc4229825b0add 0x39c4d68317133e 0x35c27e86350c72 0x2b6c2c1456f9262) (w 0x217449889a509fa 0x114c29c85ca8c3f 0xc5c35f899f0bfa 0xc5c198825b12aa))) (q (q (w 0x15bc29b839f0c3e 0x35c1c981df099e 0xd6c1d0839f134a 0xde41c981df099e) (w 0xdbc115812286b7 0xdc2f885fd051a 0xe4c267832906a6 0x17bc29b843b018e)) (q (w 0x35c1c981df099e 0x35e1bc835b018e 0x2592091c455133d 0xc5418b85690b2a) (w 0x14442cb41df8d7e 0xc5425083170ad6 0x145a1adc85d0d7e 0x2614351436f8a6e)))) (q (q (q (w 0x10543524539882a 0x4c0ec456f8826 0x160a2cac2890506 0x187e1d1847b056e) (w 0x17f41adc9a506b5 0x17cc06b8121006e 0x8ac0f0467786f2 0x17f435f84a90d8a)) (q (w 0xde433b80370be2 0x25c07981808cef 0x4840ef839e8303 0x35e27e83a101ae) (w 0xe84498878b012d 0x19dc06b86a3134a 0x1fd206bc379006e 0x31c06b41df88aa))) (q (q (w 0xdc2fe40d78cee 0xaec15c83d08cef 0x2c6409881f88577 0x17ea352c4bd095e) (w 0x14b42f786c38dde 0x9843a746c58be2 0x94c1bf85d68e2b 0xa9434686590bca)) (q (w 0x1ccc0758851056a 0xad606b847109fa 0xbfc0ec81b50399 0x15dc2cb85a10b12) (w 0x6d61438289055a 0xa340e6c37f06fa 0x9842fc8353009a 0x196423884cf0652))))) (q (q (q (q (w 0x18bc32282b50d1a 0xa3606b868b01ae 0x18d431482090a05 0x26143f9818f0c4e) (w 0x12e457742b58c62 0x145c2898443095a 0x18c43f98101056a 0x14b430486330bde)) (q (w 0xad614684cf03fa 0x129418b88c50369 0x1d1c0dac1cd0d7e 0x197434c8261009a) (w 0x14b423880d70dde 0x8c4110872085ff 0x24b43a781a504a6 0x1434026897d0fe2))) (q (q (w 0x18fc325866f0c8e 0xad429684cf05fe 0xbfe104828d0d8a 0x14b432486ef0d2d) (w 0x2b640e684908b43 0x21b4130804d0602 0x35c37785410d32 0x2bba0e6c52d08e2)) (q (w 0x18342868161032a 0x13d41d3828f039a 0x12b425b84b909ee 0x145c28984410886) (w 0xad436285a105fe 0x133c0fe852d0816 0x2be44df4195851a 0x7340cc813e839b)))) (q (q (q (w 0x256c53a84b509ea 0x65614681950876 0x231439085490ccd 0x1fcc29c892d04a6) (w 0x66615683b9054a 0x18c2146c3710e39 0xa960ca863909a6 0xad62fd84d30c05)) (q (w 0x7620ccc1990d39 0x542a4858d09a6 0x6dc095812d020a 0x1c543a382ad0332) (w 0xa44130804d12fa 0x6660ca82a5056a 0x6d613081b50c9d 0x1fac23f82b10aed))) (q (q (w 0x26ec08381b30ad2 0x7c36682210446 0x1e941f2899f093e 0x18e416a84551306) (w 0xa9613086290c6a 0xbd408280150dd1 0x1c543a38799025a 0xad6130897d009a)) (q (w 0x180c02681b50e8d 0x42c13083bd01ae 0x8e20dac2a50522 0x205c2b0816f0196) (w 0x267c4a782b1052e 0x11543f582b51296 0xa440da81b705aa 0x35c27e82a50216)))))) (q (q (q (q (q (w 0x32e0ca8199077a 0x13409680eb0c91 0x1a9c0db86970bfa 0x42e0ca80cb0c66) (w 0x21fa0ccc0cb0bf9 0x6ba0dac73111aa 0x88c0f789a300fa 0x6be16a821f0442)) (q (w 0x19414b837d13b5 0x24c03e807f0f66 0x3940d78231046e 0x19840fe864901d2) (w 0x1340db82d50d46 0x111c1ec40658c66 0xe2c1c2813f144e 0x6d417a8064835f))) (q (q (w 0x1e64096810101c6 0x6dc0858199009a 0x103406586330d4e 0x1960ca80d7099e) (w 0x1552065c08703f1 0x147c364410b88aa 0x75c29e4195930a 0x147408384ab0ad2)) (q (w 0x35c2fc419989ba 0x9845198194836b 0x18dc2f842a58772 0x65428f88630d7e) (w 0x1fcc2ff81210442 0xc1c46342b588c2 0x33c2968a730766 0xad44c242ff8406)))) (q (q (q (w 0x287c1b882fe856b 0x6d403285fb056a 0x10a40d987ea856b 0x1ed44cf826b1376) (w 0x88422a88210dba 0x42c30142ff8446 0x27f2085c2b50bf6 0x1b54290826b0946)) (q (w 0xad611182210f6a 0xf7419b864d0661 0x9ac35b89ba874f 0x88428f87b50daa) (w 0x424134440b8446 0x25f44c284610a06 0x26ba134c68d0cb2 0x11844e7886300fe))) (q (q (w 0x149c42f87650dfa 0x9a2206c7651282 0x35c344864501ae 0xc644e78aaa84d3) (w 0x262199c3330da6 0x9ac199807f0a8a 0x217415a83a707c6 0xad611182210772)) (q (w 0x602199c51f1309 0x2c615a80010162 0xad61dc833310ba 0x242414789331261) (w 0x103215ac2b50667 0xcb404843a790ba 0x19ac27481dd0956 0x213c104820b0a26))))) (q (q (q (q (w 0x10361dc82370466 0xecc18382031329 0x304061890b14a6 0xdc41bf837d081a) (w 0xccc15a852d074e 0x218c24942b58a5a 0x6564be8195054a 0x654152c0451111)) (q (w 0x14b4199812104c2 0x18c58285d4832b 0xad40ca8a1f06e2 0x19408582690242) (w 0x15c410881e0832b 0x1afc18a84a90ad2 0x26ec108899c856b 0x1e941f285df0102))) (q (q (w 0xad41b8851f00c6 0x88c110869904c2 0x80c539886c80c7 0x287c1b880cf132e) (w 0x14b40ca864700c6 0x42c032812104d2 0x204135833680c7 0x9a618c8986832b)) (q (w 0xc56130897d0d65 0x2c2199c2091655 0x2c61dc86ad0816 0x9ac079832b0331) (w 0x20843da884510ba 0xee4058845505fe 0x6664a6866c8163 0x1ea17fc6ad0665)))) (q (q (q (w 0x27c2a2831900fe 0x82c079807b83ba 0x26459583c70ab2 0xee417f85150846) (w 0x6c04940998d5a 0x6e040826b0fe2 0x11844c240998132 0x19ac2ac807a813f)) (q (w 0x8dc119820b146e 0x1e8c2f380c30302 0x44c0438b071482 0x188435683b90b72) (w 0xdfc04f801b0132 0x48405883a706fa 0x193a00dc4d30332 0x1f8a00dc01b09a6))) (q (q (w 0x1a6411c81b31376 0x88c110869d08aa 0x1c417280ba80f7 0x1f3402e82eb08da) (w 0x8b42ef847f037e 0x86c086807b0186 0x115430c81210412 0x35203dc21f0d3a)) (q (w 0x6cc0f280970022 0x108c3f58229045a 0x21c58382230a2a 0x66403d85b30226) (w 0x1a24067869d0d32 0x19408580630036 0x2aec502821f01ae 0x19400d869d08aa)))))))) (q (q (q (q (q (q (q (w 0x6c323810b00c6 0x6e032810b00c6 0x11c455f844d14e9 0x10bc3f540638a5a) (w 0x26ec2b481b30aee 0x1e941f2801f020e 0x11544cf826105aa 0x1b3403dc2230442)) (q (w 0x180c22a8983093e 0x4840da80630bfe 0x2662f9801b00ca 0x11544c1841700f5) (w 0xedc53b407b941e 0x114c41389830276 0x89c03086ed0346 0xca42018b030382))) (q (q (w 0x1ec348409f8226 0x4842e68a49013e 0x27e06b86170cb2 0x26741b887e50bcd) (w 0x146c4dd85210422 0x2aec1f2807d093e 0x1ab413087a51306 0x2c60c281530c42)) (q (w 0x146c0f082111375 0x129423083e31516 0x9844c487a50952 0x287c11182b48177) (w 0x148c10f8b068217 0x2c424f81011366 0x1884130898307ca 0x26ec07789f08163)))) (q (q (q (w 0x3be13083e3062a 0x15141288045050d 0x7841088a370ece 0x2c423080ef094e) (w 0x20428d810b06fa 0x1ab406780bb00fa 0x664130897d00f6 0x6c04f80630242)) (q (w 0x193a04cc09900ca 0x48404c819900f6 0x19400d809f00c6 0x182a04cc5fd0037) (w 0x24c2f08039061a 0x33c30d8ad3160a 0x155c513409f8a5a 0x1f458388d10882))) (q (q (w 0x29cc0868227013e 0x33c30d852d15a6 0x1e8c1b887e4813f 0x2c1408485e1024a) (w 0x33c30d85c9010e 0x1a8c04f86a705aa 0x19406b868b0cc2 0x2c604c801b0d2e)) (q (w 0xbdc35b81091555 0x1a9c058808100fe 0x1a5c33086a3013e 0x19406b868b0132) (w 0x27e00d86490036 0x182c0d1830308d9 0x434113805d037e 0x5843d185c88163))))) (q (q (q (q (w 0x2c405dc9b309ee 0x2c1404985e10072 0x3be06780630c36 0x1f940a0813b035d) (w 0x186c0a980b11192 0x178405d80cf00c6 0x186c077807d160a 0x27c06b868b00ca)) (q (w 0x6e01b801b0132 0x1d4038802500a1 0x19608e80ca804b 0x18cc3c4871d0c71) (w 0x1c7204cc3290c5e 0x150c2be409f86f2 0x31c1ad40b1837a 0x18cc31485ef0f12))) (q (q (w 0x255436140bb8652 0x46458385128197 0x22bc05a80510152 0x2b4c113805d092a) (w 0x25542fe40d7819a 0x2ee06580ba81df 0x362065c09f0c05 0x185c56982271492)) (q (w 0x6c34984c701d6 0x2ce206cc7f30202 0x364085c40909a6 0x1a243178693098e) (w 0x2ee00d80bb0d16 0x32e30285290195 0x26206cc01b163e 0x6c06580d912aa)))) (q (q (q (w 0x2cc435340998176 0x18cc2fe8529018e 0x26435486a30d2e 0x42a04cc0bb0036) (w 0x1a243498529098e 0x6c05d80990d16 0x1f406b85d48133 0xe8404a82eb05f6)) (q (w 0x6c328852906f2 0x189c02680c70c1a 0x1914063855f0be2 0x1ae204cc0990be2) (w 0x14ac05dc69f09a6 0x139c20f84de8197 0x122c31840d786a2 0x366296801b0c76))) (q (q (w 0x14b400d86ef0d3d 0x14b4377850a8217 0x36604c80d90216 0x32c06b801b0175) (w 0x26400d80d90812 0x2cdc24584088177 0x1a5c29584e7083e 0x26400d80bb0d52)) (q (w 0xd4453285f08177 0x2ec32886270a56 0x154a04cc01b0132 0xdc04c40bb8442) (w 0x1ab417c856e8133 0x105c20a83de8197 0x104c39686b481af 0x106439640d98832)))))) (q (q (q (q (q (w 0xd2c19f410b8826 0x11943fe41258636 0xe2420e867e8283 0x5dc06541818cfe) (w 0x96c35a80d70d46 0x257425f83490e5a 0x133430e841314ba 0x105420c8523043e)) (q (w 0x1a3442e808b06e2 0x1d1c1cc878682ef 0x5dc31a888110ba 0x133442e83710116) (w 0x604325868d0bfe 0x14a426a41778cfe 0x6be20a86d48303 0x1cb20dac9e90a09))) (q (q (w 0x14bc35d41dd8846 0xe2c3ed42298d2a 0xe2c16e83ae84a3 0x231416383c884d7) (w 0xcec3db8278856b 0xfb41f781f508ca 0xa8c2e8831285bb 0xec406883ad053a)) (q (w 0x254451828885ef 0x64022896e85ff 0xc56048809703c2 0xcae06f80e10981) (w 0x1852199c03503f1 0x250c092435b8036 0xc6c1a585c3070e 0x5ec4ff43a7899a)))) (q (q (q (w 0xe0c17b417b87a6 0x31c0d688a48767 0x85410689a28793 0x142442385748817) (w 0xeec1fb83ea881b 0x4fc19344178986 0x107610b8b008833 0x10a64fa8a550cad)) (q (w 0x259c4d28365052d 0x15ec275886506f2 0x92419f442f818e 0xbf40a8444d8e2e) (w 0x122e1fb83d488db 0x46c231819f0f51 0x101c49f446382a6 0x124e06187908923))) (q (q (w 0x125606e80e107dd 0x256226ac01b0c85 0x11542e4450b8802 0x38406e87d88a1b) (w 0x147618d832a8a27 0x1eb229cc1b70b59 0x24e229ec3f714c6 0x150607080dd0016)) (q (w 0x1652157c2b3055d 0x169a23cc42508f2 0x16c41c04555856e 0x16b40db88ce8aaf) (w 0x38406d83d28ab3 0x158646288c08abf 0xaa22b7c38f0551 0x10ec1eb457d863e))))) (q (q (q (q (w 0x154a2d0c0e101b6 0xe342b745b18596 0x174612686c68adf 0x1e922ebc2d7048d) (w 0x179622a89d5119a 0x1e6a305c2130c19 0xf4c22880e101b6 0x187430884768c6f)) (q (w 0x270423d81b3056e 0x31c38982f90a3e 0x154a23bc5ed0e76 0x28ec1b385011056) (w 0x31c119861d0c22 0x28940d581b306ae 0x28dc30645018bda 0x193630e86110b26))) (q (q (w 0x96c22985130a19 0xdec32682af0c3e 0x1404312801b0b8a 0x1cec1ab8a250356) (w 0x184400582330e26 0x17b406382f90c3a 0x9bc2be88a68a03 0x38406e800b07e6)) (q (w 0x144e29c89c08a1b 0x2c0458ac903f6 0x17142e48455098a 0x2c280862306f2) (w 0x96c3a285ac8a73 0x2c1f683f307fe 0x15f62f680e101ba 0x144e00583ff0a25)))) (q (q (q (w 0x114c289873d0929 0x171426285390afa 0x56c005847106f2 0xbe41d085010c46) (w 0x216224ac5ed018e 0x140610f80dd01be 0x18da23bc4770929 0x55607080db02aa)) (q (w 0x279c19582a300cd 0x125618d815f098a 0x2502289c21f0e7d 0x19a079c0f30f3a) (w 0xcac0af84950706 0x14f20afc4c50636 0x11c4565432b8986 0x130c0ad80e101ba))) (q (q (w 0x14e6402860c892b 0x15344bc80ab0769 0x1894295850d1336 0x16b426183e90a72) (w 0xcac2d9849507fe 0x56c23b8617069e 0x2c23880dd01c2 0x9ec1c3812487d3)) (q (w 0x38426183f302b6 0x185c23883e901ba 0x182c3e343e988ee 0x14ac24ac62509d6) (w 0x1562286c4770c2e 0x56c19585b308a6 0x2c23880dd01c2 0x14f41ff87968a7b))))))) (q (q (q (q (q (q (w 0xcac2d9850d0986 0x3840ad84770c2e 0x1436005847101ba 0x14343128a610131) (w 0x37400584710656 0xfa430a815b01c2 0x16b429c86248a1b 0xfdc1ff85b30132)) (q (w 0xfa430a850d07da 0x2c07080dd0986 0x34426c83b087d3 0x3c1b884c7140e) (w 0x27543f3871d043e 0x6dc1a8815f0c2a 0x18640aa84050b5a 0x185c2388625092a))) (q (q (w 0x2c1f485c908ee 0x170c055894882ab 0x10241e6815f8b32 0xd4429584c7166e) (w 0x185414683b0879b 0x1574202846f0156 0x14ac00583e90b92 0x11dc30b815506a2)) (q (w 0xed4055855a851b 0xa341e644958a9a 0x14ac1f48471092a 0x11dc30b835102aa) (w 0x1c54265861a82ab 0x2b42146c00b0b5a 0x2934214860900f6 0x38406d83d7049a)))) (q (q (q (w 0x1f1c30c847102b6 0x14140f084a90846 0x84c308861d09d6 0x19cc2ec801b0c4a) (w 0x125203dc00b02aa 0x1ee430b40e18696 0x2c03d85c508ee 0x55604587e480f7)) (q (w 0x272428b8a9b0435 0x270c06388c682b7 0xa9c04583490712 0x92414d82a10e2e) (w 0x1c4a1e6c4cd00f6 0x1c5c1a483e986e2 0xe244e1807b0492 0x1c5c153808b0692))) (q (q (w 0x1ec124829b0542 0x4921e6c4cd079a 0x67413d44298712 0x21b20cec3ef07d6) (w 0xffc0ce44778c26 0x1c5c12584710986 0x1c8a286c07b0542 0xd441934539880a)) (q (w 0x1ec12282490a7b 0x134c28685c88ab3 0x11c427e85390b66 0xf3443e82450496) (w 0x1ec153829b0542 0x27c29e89c28a1b 0x14342da80370b92 0xf3443e8249048a))))) (q (q (q (q (w 0x1ec153829b0542 0xcb619683a08493 0x16cc04c88050b69 0x1724261819d07ee) (w 0x1c5c1258471013e 0x21f412485ad0bb2 0xa842ac89c3079a 0x92603d82a70536)) (q (w 0x38c3e384770e59 0x84c0f081e50946 0x143622a898288ef 0x91412584770bb1) (w 0xf3443e801b0b6a 0x1ec153829b0542 0xcc2124c2490ce6 0xcd21e6c3170d5e))) (q (q (w 0x116c3e244778942 0x137445b44a18c02 0x3243c845398772 0x15f61b383a28ab3) (w 0x9bc0a0459985e6 0x170e0db89c08283 0x2862300c38d12ad 0xddc19b4611836e)) (q (w 0x18661c7813e8c27 0xb9617082e50681 0x186e01f801f0129 0x5be0b781690471) (w 0x76230ec3bb0cbd 0x133436d461f855a 0xe0c4ab46378636 0xc0429783ac8c9b)))) (q (q (q (w 0x122e1dd848a8cbb 0x79232fc38d027d 0x28b20b2c16702ca 0x1922333c3090606) (w 0x193c04f866b806e 0x1b1632988e50d67 0x1b1404c897f0d65 0x193a359c653098e)) (q (w 0x194c04c809f1082 0x1acc0fd86530cd6 0x1ace20389a68cd7 0xdc44908717067d) (w 0xd34262860d0a4e 0x1b3c33586430636 0x190c1a686b307b6 0x2362362c6530cd6))) (q (q (w 0x87c0fd808b0e6e 0x13141a6831b0d8a 0x1b161ed866b0c86 0x22a2363c30b115d) (w 0xc6c44d824d0e52 0x190c36f84c5069a 0x1b4e32782f90cd6 0xcec231873d0f51)) (q (w 0x1b6e1a6864288c7 0x113627c80890899 0xffc369852908dd 0x190c32986c50c92) (w 0x1b3c2e144f98cd6 0x19ae31384710c9e 0x13e62f884f91641 0x190c31b808d0bb1)))))) (q (q (q (q (q (w 0x1914090809906a2 0x18de1de865309f2 0x1acc070c52b01c1 0x13e43228653069e) (w 0x1ace31b8627077a 0x193c2a689330e39 0x139c20f8b37080e 0x189c359864306a2)) (q (w 0x194c29583bd0c6e 0x175220fc4f90c8a 0xbdc1d68667156e 0x15b4327871d06e2) (w 0x194c295864306a2 0x107c32384f90c8a 0xd3c1d983a68adb 0x183420f86470ada))) (q (q (w 0x13e432286530a56 0xece1c483b0874f 0xd3c589879501c1 0xe9c32480370c86) (w 0x194c27c86450a56 0xed41c18666874f 0x23e220fc0d30762 0x100426f44f984ea)) (q (w 0x18de17c847a8adb 0x1f12359c0a31459 0x13240a046c588a6 0x4fc21e8a148283) (w 0xf5421f80fa8d9f 0x1b4e1fa83bb142a 0x1b7604584cd0691 0x1b7e022803f0a7d)))) (q (q (q (w 0xcfe18d84cd067d 0x1ba6262834d123d 0x15d4376c5890b29 0x211c11a847f0356) (w 0xd54175864b0c7e 0x6ae212842b085a 0x1bf6151838313cd 0x164c22a84211001)) (q (w 0x10b421581ab04be 0x6ae1aa864b0c7e 0x6ae0d582eb1059 0x1bf4321866f0505) (w 0xa74151830e8dfb 0x1bf2394c4710e4f 0xeac12683db05d6 0x22ca37ec72906a2))) (q (q (w 0x120400a82970366 0x215445d88db0e5e 0x191c1dc842510a2 0xd54175864b0c7e) (w 0xd2c298841e8367 0xbac12689f30c86 0x11c4151831309fa 0x9b220fc6fd053a)) (q (w 0xa242ca8013007e 0x19bc4be89f3055e 0xc9c1a585f10c86 0x18fc0d983bd083e) (w 0x6ac1ed831d05d6 0x11c414e82a3061e 0x29c41285148357 0xbac22a87270dea))))) (q (q (q (q (w 0x194426a84f508e2 0x29e0d58653074e 0x6ae1c6838f1459 0x14920a0c3f50281) (w 0xb3414140ed81da 0x6ce1bd82ed0a42 0xa0c145801d04a9 0x556066815484ab)) (q (w 0x9b61bd82ed0739 0x5bc1e5816b0075 0x9d4489403b818e 0x1ba4491871682d7) (w 0x64427985a2859b 0xc3e27585250f8a 0x23e4066802b06bd 0xafc43485d50bb2))) (q (q (w 0x1914193824d0572 0x1fda1e5c5f10636 0xf2c58285d50cce 0x28b21e5c5f1053a) (w 0xd0449e827106c6 0xc6c2ec81ab0112 0xc6c36e43418796 0x9c435980b686c7)) (q (w 0x17641b1808900b6 0x17c402485d5019a 0xd2c32285f1164a 0x25c2f842718682) (w 0x107e13a85d88797 0x2843278aa90cd5 0xd7c03580b70616 0x91c017802b019a)))) (q (q (q (w 0x1914306833b083e 0x15414c83410696 0xf2a050c36304e2 0x2842ea80c50092) (w 0xd041a586450be2 0x1bc40fb89ac8143 0x9c61408096816f 0x26b21e5c05b00e1)) (q (w 0x1a941e8441f842a 0x1206201813f07b2 0x120432382710075 0x189c09c86530882) (w 0x107c11c816910f2 0xe3c1c685931106 0x217c17c839b0c9e 0xbb405b8223043e))) (q (q (w 0xdc419c81ab0556 0xd041a586450142 0xee31f864b0be2 0x15422083250585) (w 0x175401d83650ca6 0x6ac1b885f11156 0xbe432782eb0142 0x212c1a0834b0c8a)) (q (w 0xd041a586450be2 0xdc43af80a106e2 0xd041a586450142 0xb1415a403b8be2) (w 0x4ac22989dc8143 0x169a05bc1b7129e 0x28d20d5c7dd079a 0x6c33a4271870a))))))))) (q (q (q (q (q (q (q (q (w 0x1efc0cf81f8856b 0x1882162c4cb0236 0x189406d807b074a 0xd0612485b88673) (w 0x107e26582751399 0x1ce203dc07b0c41 0xc5c19a431f863e 0x161c2c685730f66)) (q (w 0x5430f82f505de 0x6dc3a7881d0e8e 0x28c1c289a0866b 0x19c151827a8903) (w 0x196265806489e7 0xc9a2b9c13f07a1 0xd5c38d4587897e 0x148c0c5847505a2))) (q (q (w 0x13f441782310a4a 0x1c14275872d056e 0x76c373458d8426 0xa6414e83908b47) (w 0x274c15b85c08723 0xd5c27587050a0a 0x7dc16884eb0a0e 0x182c0b942d19002)) (q (w 0xe841b286408b73 0xa0a2e0c9a5073e 0xb54164843504a6 0x245220ac4150b26) (w 0x188615787dd0562 0x10541648a310a7d 0xcc418b83190aa6 0x268c2df87c5066e)))) (q (q (q (w 0x10562bc857b0aea 0x19060fb81910f89 0x15722d0c5a100f5 0x1324226455d8a56) (w 0x19ae2568ade889b 0xcaa352c0cd0fc9 0x974309432b8776 0x1ace03d8acc8c27)) (q (w 0x103216ec4cb05b9 0xa342f6440d9066 0xc3e42e830e851b 0x2c32236c12108d9) (w 0x108c09c46e7870a 0xa5c1be80ec8dd3 0x141a076c9f70b8e 0x21b22e3c4ed06ae))) (q (q (w 0x1bd61da89490612 0x24a237ec52d0a2d 0xe1451347278802 0x14ac1a889490762) (w 0x1ca633e801b0d52 0xc042a680ab0ab9 0x1ca41d482f7144e 0x1aa41a8852b128a)) (q (w 0xed217bc67d0036 0x14ac17b8301819e 0x19f400d86a906a2 0xcfa1d4c38905ef) (w 0x20541d78a2705ae 0x289a19fc2f7019e 0xbdc19f83870706 0x251c15c899a867f))))) (q (q (q (q (w 0xd2c17b833f0752 0xb2c34042f785ee 0xb2416387c48597 0x76c5178160858f) (w 0x86c28a433f897a 0x153600d863c8753 0x6360c6819107c9 0x187e144861f050d)) (q (w 0x1a0631e8351127d 0x1aac35d84d30d41 0x1a041ff8405080e 0x1a063dc86870c7a) (w 0xec44a4830904e1 0x11c06085eb076a 0x1a04303804d012e 0x2764303404786a2))) (q (q (w 0x1a841d38681036e 0x9c4114804684e3 0x87c50740478726 0x1ca602d80bd04e3) (w 0x17ac1b880d10b6a 0x1f2c35587e70e3a 0x1a041a88047036e 0x34410c472f9532)) (q (w 0x1c743f383710bd6 0x3ec3cd84508e6b 0xfdc195815313fe 0x7a42da87350d56) (w 0x11c409084bd03ce 0x1cbc54c8681036e 0x47419541e7808e 0x1cd2162c3f7058a)))) (q (q (q (w 0x16d416286ab04e2 0x11c0db847103ce 0x1a1a0f3ca990d02 0x79e0f382718f72) (w 0x79c35d82290ad9 0x131c1c98351008e 0x79e1268732808f 0x1c22162c11505b9)) (q (w 0x66c0cf82790066 0x25a0cdc73d05c2 0x15f213ec09104fa 0xddc1b9829705e2) (w 0xde432042dd8f62 0x117c18789e285c3 0x194c31f864b0c42 0xf7c18b832909aa))) (q (q (w 0x1542195c4a504c2 0x984310845f0b02 0x1d221b9c319062e 0xec26a455189d6) (w 0x15b632983a70ca2 0x13b40c88585078d 0x13bc3e38231093e 0x21240db88cf0592)) (q (w 0xfc20c8c4250e62 0x103c12d827f10e2 0x154c01d8643079a 0x1cc452b84531092) (w 0x154438189cb119e 0x18fc32584cf09d6 0x10942388121077a 0x9fe0db856d0c92)))))) (q (q (q (q (q (w 0x4740f784d90965 0x176405980af00ca 0x1544188209015a 0x17541da83af0da2) (w 0x1924398866905d6 0x9fc32880cf06a2 0x233c2b6842508a6 0x1f42056c56d036e)) (q (w 0xd941b383790dae 0x13ac31f864b0c8a 0x1544056803b0c86 0x2b62b684250e06) (w 0x2b605688e10ad9 0xec321807f0d91 0x192c3cc87210d5e 0x21bc45d863f046a))) (q (q (w 0x2b42f881b70772 0x642057c56d084a 0x2ce2b6863f0c96 0x2cc10680af119d) (w 0x17c40db804d125a 0x14bc3cb40af8ada 0x64654f86d08167 0x24a106c03b0c85)) (q (w 0x212414542358f66 0x94c11a427f849e 0x13413f80ed10fe 0x19243d6825881db) (w 0x29c1d580330062 0xebc18486670902 0xc62ec805b06a2 0x29e1b881f7074d)))) (q (q (q (w 0x8d633788210c8d 0x24fc4d884050c92 0x9fc380862684ff 0xc42ea427f86a2) (w 0x29e053827f0186 0x17c405380c104fd 0xd444d48234814f 0x8d61a889b10c92)) (q (w 0x5c40bd80d30049 0x11fc21185d505d6 0x191c0db847d1296 0xc2012c627015e) (w 0x1c742ea837101a2 0x8d431381b70fce 0xa643aa40318c92 0xfb408e81ed04f2))) (q (q (w 0x131c0128453082e 0x2bc32383f70776 0x1f2c10f83290c4e 0x189c05786470062) (w 0x960538351046a 0x193c29780cf0321 0xd444978351004a 0x834012864f0a5e)) (q (w 0x944aa8644804b 0x1b8c24885348063 0xe9c27e80310c4e 0xd9c2c94031804a) (w 0x164c21081f6814f 0x192c4b3836510ca 0x1a3c1bc86cb0c7e 0x9432280c709d6))))) (q (q (q (q (w 0xf242a940af874e 0xde406383a105e6 0x17c20c8c711062e 0x9416940318062) (w 0x1c64229891883db 0x190c0f6864f07f6 0x9432285f1074e 0x220a11ac031069a)) (q (w 0x2bc2f8427f9132 0xeec1a686430c8e 0xe8a057c031046a 0xa9407a423585da) (w 0xa5c2b383b90e2a 0x18fc32582351172 0xe9c06388fb0772 0xe7a07ac0250c8a))) (q (q (w 0x1b7c04a423586ee 0xa5c2cb87b312fa 0x3d41278253046a 0x31c31f864b11f6) (w 0xa2207ac0250c8a 0x22d42a44235872a 0xd9c14b80c712fa 0x3d41b2863f0c96)) (q (w 0xa941d380250c8a 0xec321866f01ce 0x9432285f1018e 0x3d605786490c8e) (w 0xbb450f82210321 0x192c31381a70742 0x17c406383a70c7e 0x646012864506f2)))) (q (q (q (w 0xcfc0fa81130bb1 0x14ec0fd860d1192 0x644012864506f2 0x17c433781ed0c9e) (w 0x1b6c07a80af0c92 0x4e2012c4c70062 0x10bc1b2830f02de 0xb84432839f134a)) (q (w 0xde427580c710ce 0x194c31f864b0063 0x1d1c31340af806e 0x45425981f881eb) (w 0xcdc03e80f507fa 0xb2c163821f08a6 0x194c26581f70f8a 0x28b207ac37f006e))) (q (q (w 0x10842c982ab0342 0x267c291816306e2 0x114c23281610f8a 0x12f40ed84b314d6) (w 0x18fc325860d0972 0xff407a84eb0996 0x64601b8653022a 0x148c10f80651159)) (q (w 0xca426583ed08a6 0x17620d0c11507fa 0x27120f6c21f00ca 0x192c00b8621054a) (w 0x191c01b86530c7e 0x96c4bd85d904b6 0x7b429184530dd6 0x1d441be819107fa))))))) (q (q (q (q (q (q (w 0x193c07a86470d1e 0xdc32984eb07b6 0x5c1dd81a0802f 0x64401b865309d6) (w 0x93436940178c9e 0xbac076887f0c8e 0x193c1ed863f0c96 0x3b631380370ca6)) (q (w 0x237c0c8c0530f01 0x4e20d0c08700b6 0x17620f6c7050aaa 0x1e1c06185d50342) (w 0x7f431380ed019e 0x191432780f5002e 0x18840d54017804a 0x1764043813d04b6))) (q (q (w 0x192c21286690baa 0x154a076c2d50c7e 0x614310899f02b2 0x277c4da8a3d08a6) (w 0x4543a480ed0c8e 0x11c4275863f0c96 0x5c01b865305aa 0x28243e240ed815e)) (q (w 0xfcc05b845305d6 0x33c3cc825b0202 0x192c0db83350a62 0xdc32984710c7e) (w 0x191c1dd804d004a 0x3b431383db015a 0x2bc00b86450996 0x1afa00bc5f1041a)))) (q (q (q (w 0x2b601286510656 0x2b41be840b13c5 0x18fc325866f0c42 0x194426a86530726) (w 0x118401d8643004a 0x2b600b864908be 0x1ef4388801f06e5 0x5c324866f0d92)) (q (w 0xde4325863f0062 0xec26a86530c86 0xde43e280250ca2 0xec26a86530c86) (w 0x862057c0250ca2 0x148c2ea8371043e 0x13ac0568b050f8a 0x135432980af0c8a))) (q (q (w 0x176401d80250ca2 0x2bc32280cf0be2 0x19bc05687a4815f 0xec32180170c92) (w 0x17c200bc0af00fa 0x194c00b86450062 0x192c01d864309aa 0x5e01286510c7e)) (q (w 0x8dc0c3818b07c9 0x22341ce4025831a 0x54096403186ce 0x2a9c28a40138026) (w 0x10ac55c85048077 0xb8c0ae40ad85ea 0x2de04385b2815f 0x3b618584410585))))) (q (q (q (q (w 0xd0207ac28f0ce1 0x12140b8412d82d6 0x5761078834827b 0x7ba0b5c08d0681) (w 0x4e2014c029004e 0x19f20d0c21713ca 0x6c33c41ab8036 0x86600d867a841b)) (q (w 0x122a11bc36713dd 0x3ec1fb83bb14f6 0x9ec1738776849f 0x1e52129c15305b6) (w 0x28dc191428f8a6a 0xb262a282a5834e 0x23c31e89550c0d 0xb6e4aa863c85a7))) (q (q (w 0x26a4162c33f0589 0xce430382db03f6 0xb9e1dd83f710f6 0x2a842438aa30589) (w 0xeec1fb887b03f6 0x5c0e9891a858b 0x130c4fc432381c6 0xf441e98323048a)) (q (w 0xeec38c848309b6 0xcc102432387ee 0x130c122811d11d6 0x142c00b80c70426) (w 0xfdc1dd8719058a 0x1f540178abc840b 0x5ec43a82b90622 0x10fc1e883d3093a)))) (q (q (q (w 0x76c0f481610f5a 0x130c19188f1040a 0x4f4232887b0726 0xfdc1dd8719058a) (w 0x4f41a68540827b 0x26aa09ec3f70986 0x1c64229813d1232 0x4f617383bb07ee)) (q (w 0xf4c0718a29002d 0x4f43ca84830776 0xfdc1dd871905ce 0x5ee268862c827b) (w 0x8161c9813d051d 0x23aa0f5c46b03d5 0xa3e0a983410e7a 0xeec38c81eb049e))) (q (q (w 0x27fa09ec13d07ee 0xd3409e424f88a2 0x118c0f5413d840a 0x7ec08a89a9117e) (w 0x5ec102c3f70776 0xfdc20f834082f7 0x5ec34142e78776 0x604173813d006e)) (q (w 0x107c43a413d827a 0x26a20bdc3f70776 0x245c2454181858a 0x193429a42c591ce) (w 0x1f2c0f4813f063e 0xfb40b582c50f2a 0xfdc26183eb04de 0x1d0c2fc42e78776)))))) (q (q (q (q (q (w 0xb9c1a7862f0d22 0xeec26183ed0202 0x5ec1e942e787ee 0x270a0bdc3f70776) (w 0x54c39e43118c02 0xc44295824f033a 0x1e54172817b057a 0xb140b582e7069a)) (q (w 0x4f41fb83bb0986 0x14ac147824e82f7 0xb963ca83f70776 0xb9e33c80370a69) (w 0x27fa172c2bd05c9 0xeec17382e5051e 0x1cb2147c3f70f2a 0x4741a042e58946))) (q (q (w 0x130c162828f07da 0x19a147c3f70776 0xc8412788ff02ae 0x1da416282990546) (w 0x7a41fb83bb0986 0xf6c1a885351582 0x4741f5828f077a 0xeec26183f707da)) (q (w 0xa8e023869480cf 0x27fc12782bd0589 0xfdc1dd873d02a6 0x13cc19084c0858b) (w 0xa64391824f02ae 0xfbc0ce811b03d2 0xd4429a8ac1058a 0xef426183db00ce)))) (q (q (q (w 0x5ec14783f70776 0xd4433c4067827a 0x5ec1478067006e 0x7744ff4067827a) (w 0xf4a08dc0170776 0x13ac08d843f053e 0x210415182130776 0x4f4033801707ee)) (q (w 0x277c0c0820480cf 0xcec0f5406780ce 0x7c40f784bd0cc6 0x24fc08a81fb0986) (w 0xffc50e411b87fe 0xdc4e08682827b 0xd440d2853505ce 0xffc229893f12ee))) (q (q (w 0x9c244413d827a 0x45403d813d0292 0x1cf433184bd12c2 0x7ec1ff811b033e) (w 0xcc03d87168237 0x45408d86eb0f52 0xb7203dc3ff03f6 0x225404d411b8f66)) (q (w 0x55e18483b4827b 0x19c2fd833d002d 0x60617281e082f7 0xd7c25e84d90fa9) (w 0x87c2ef806503de 0x2dc18082310eea 0x92408e84c3019e 0x96415c82bf06a2))))) (q (q (q (q (w 0x2de10981b70a7a 0x13643ea86b307d9 0x1943798a9b044a 0x12fc261811d010e) (w 0xd4437a85b30976 0x1dd418e85df019e 0xcf43188213016e 0x5c0bd807b00ce)) (q (w 0x18b4377867a816f 0x14ac04c801701c2 0x1ec03380b7008e 0xdc0708682816f) (w 0x84c37f863882f7 0x1a7400b817b008e 0x2de03d8067016e 0x69c365836504fd))) (q (q (w 0x31c1e483790efa 0x1a4435d86ad0cda 0x1ec04c8639016e 0x4b20bdc60300ce) (w 0x4b61a6831b02d6 0x1bfa0bdc17b0d06 0x208c350419d8426 0xdc41b419f8f76)) (q (w 0x19c0bd8017033e 0x201401b8606833f 0x19c0cf85fb0bee 0x2420cfc01702f6) (w 0x109407980c70236 0x17bc31680370c7a 0x67c31a86290c62 0x5c0bd807b00ce)))) (q (q (q (w 0x201431740f3825a 0x1a240bd807b002e 0x1ee05b806701e6 0x1a5401b812d0cf1) (w 0x1ee05b80f300f6 0x11c4237819d0451 0x19c344834d134e 0xa8a05bc07b07f6)) (q (w 0x19e43448099033a 0x2de0908067016e 0x2a42079c1fb1125 0x18bc30b80f31492) (w 0x2cc00b807b016e 0x2ce03d83fb0986 0x31c45a82131659 0x3ce44e807a816f))) (q (q (w 0x19ac1db89070a1d 0x26dc569815310f6 0x5c03380370cf6 0xb4c03d808f07f6) (w 0x3cc1fd84c30a82 0x64a079c0b300f6 0x2554316411b8c36 0xd3404780b3025b)) (q (w 0x24744d5807b123a 0x6742fd417b80f6 0x5c04785ef00ce 0x97420a419d81e6) (w 0x164c152419f8ea2 0x2cc4aa819c83bb 0x18a405b863083d3 0x23c03380b78c6a)))))))) (q (q (q (q (q (q (w 0x5c079817b033a 0x2ca047c1e90166 0x1c5c1a240f392aa 0xd3418d84f90116) (w 0x3ce26180f30c12 0x17bc2a586ff0be1 0x3ce03380f30bf6 0x2cc079812d0bed)) (q (w 0x18542fa8a9081e7 0x7ec27d807b07f6 0x3ce079807b07f6 0x1a1c1a684f90b69) (w 0x3cc03d808f0a52 0x2cc03d814d01e7 0x14a430382db025b 0x23e059807b011e))) (q (q (w 0x19c4aa812d016d 0x19e05980f3011e 0x1c6425e80650b95 0x7dc48c821f08a6) (w 0x3cc1bc807b07f6 0x5c033808f0166 0x19e24985da80cb 0xd7a03dc78f1195)) (q (w 0x341a0408f85d6 0x2de47082a28167 0x155a079c0d302ad 0x66c1f6412d89e2) (w 0x293c282414d87de 0xe2433d4157842e 0x66e0fd84e682f7 0x1c120cec52b09bd)))) (q (q (q (w 0x1d8455a41e98426 0xa7440941eb8ba6 0x816022809283e3 0x16541e081e3002d) (w 0xc6c36e825b0506 0xe8c2c184eb0956 0xdd41bd837105f2 0x1b7c03b80790b12)) (q (w 0x18a431a8897012e 0x16b2114c7890122 0x18e40e4806b00b6 0x3340aa80530452) (w 0x182404b80390ec2 0x1ca114c78906e2 0xac2eb424f80a2 0x2bc029877700d6))) (q (q (w 0x97613a85ac80d7 0xcc03989710179 0x93a13fc05b0056 0x9fc13c82d705c6) (w 0x1cfc3a0821f034a 0x15340668017018e 0x18ec0f5825d0c5a 0x3da127c25b00ca)) (q (w 0x158c2b480771086 0x28dc2a185710a8a 0x94022803f0416 0x25c0488041062a) (w 0x31c31a8629002e 0x153412d824f0c66 0x96c157822880ef 0x210c21a4229818e))))) (q (q (q (q (w 0x15ec2b586af0b7e 0x103417682f30aa6 0x1cec1d188470a12 0xfc06380250452) (w 0x93c3198077164a 0x96314863504b6 0x1cc0d2830f0471 0xd9417582ed019a)) (q (w 0x941cf83a1134a 0x7ac03b8b250072 0x2bc063825b0c52 0x84c00b4025849e) (w 0x1154032863280ef 0x28520f5c6390a62 0x2572114c43b027e 0x87c0f081d303a2))) (q (q (w 0x19404587af0466 0x18f410984c50532 0x74600b8499069a 0x165c28386df0469) (w 0x18a4309833708ee 0x25f413082ab0c6a 0x165c36f8096846b 0x93e15586350c52)) (q (w 0x93c36082ed0659 0x25f40638213046a 0x31c47e80650c66 0x18f400b862d0bde) (w 0xe3452341d183a2 0xc6c262890105be 0x24620e8c1d10116 0x1df41108041046e)))) (q (q (q (w 0x18a431680170e7e 0x8d606380650c66 0x8d40e8c34d03a1 0x291a11ac63d0bde) (w 0xd941cf4237871e 0x9762548156849f 0x9fe05e805b0681 0x11fa147c4410df9)) (q (w 0x1ad214fc45d1076 0x5b43f542b98036 0x78c0088096857f 0x4629f81e10456) (w 0x78e23884cf08d9 0xb1609587c90511 0x18b2169c0870b89 0xf5c1fc80e3103a))) (q (q (w 0x19f412b83bb0ae6 0x1f5c211867b08ea 0x21f409c88310f8a 0xd2c18d841885af) (w 0xb76078899085b7 0x1c1409c85c70aa9 0x49c0b4813885bf 0x266a093c0e5042e)) (q (w 0x1a52171c6fd126e 0x3944fd42e584e2 0xbb615b843485cf 0x19ea180c8950b81) (w 0x154a187c4010dfe 0x145c343431190ca 0x270218fc2090426 0x11544a741bb8376)))))) (q (q (q (q (w 0x3ac176432185f2 0xbb60a784e31142 0x7e218ec31d0b35 0xcc1994027804e) (w 0x60610981808067 0x1bea191c74b0d79 0x25cc2d3432b86f2 0x18a431a8add02d2)) (q (w 0x13ac2838139056e 0x1532196c7c508be 0x18d416f833380ee 0x1f141bf83358c52) (w 0xf8a19cc54d1232 0xc5c19682151376 0x9840ca8331094a 0x88c11083390a3e))) (q (q (w 0x102a0cac54d0c6a 0xdfc23082df0c42 0x7dc400826106f2 0x15343148635032a) (w 0xdfc19a854c832b 0x2a7c523421586f2 0x9460698250865b 0x67a196cb170659)) (q (w 0x88410a82b702de 0x13ac0ca87050272 0x18a431a822d0312 0x1ee4316854d0bde) (w 0x13ac0cf433188e2 0xeec0b88496866b 0xcd4219863107ea 0xadc21187c508a6)))) (q (q (q (w 0x4e411082150c66 0x13ac52a81950e0a 0x8e406185d3061a 0x17bc31486350662) (w 0x11c43dc862d0a9a 0x5c410a81f682e3 0xccc3dc862d0a9a 0x420b8c7b90c5a)) (q (w 0x87c0fe82630efe 0x23a400b84150aea 0x9a442f81f70996 0x1c1409c82df056e) (w 0x1d24319807714aa 0x18d427582d5032a 0x15341c984cf0c52 0x18e43dc862d0bde))) (q (w 0x1d2438d401182e2 0x65442f83650aa6 0x18a431a82cb12ce 0xde401882e11232) (w 0x153427580110c5e 0x2e3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,3173137230899041058820),(6,119860593524871),(7,9664774160),(8,123706333405224),(9,37936372719621),(11,52),(13,16979533911),(18,7342560812600763154457),(19,9076653866061975855239),(20,104465953792135),(22,113260906021007),(24,563017030140936269),(25,1107994922492248199),(27,16980435031),(29,76473265998789106457747625),(30,47831507476487),(32,3557138464),(33,22542136057861),(35,138555177050236),(44,1130531065322324030),(49,1139543212245655721),(50,2040039),(51,7895855029177056305177),(52,1121490876557967510),(53,8486398587000874860689),(59,1024061),(61,170161456479584663999728471862468642512942),(65,2751758353),(71,5903611202507967094865),(76,139103523110999),(77,1819516378978623520),(78,62129319755838),(79,62129319977047),(80,56630687965263),(82,122058542596238),(83,1002769214664167623753611198530),(86,563017031214538785),(87,15436669071),(88,277330607474187983474303238160),(89,131956026753228),(91,9298280471586015019100),(93,262470492037476332793527386156),(95,53332152991766),(101,16107004001),(106,262463237818372264577114095620),(107,7181492294),(108,16912310325),(112,9335174029560946368727),(115,53332153065504),(118,9335137981520325779596),(119,126450683093033),(121,1153045214162165905),(122,16644776003),(123,10773348928149529100292),(125,11544101029),(126,15302197413),(127,508962286787174408),(131,1324083581899038726),(132,6778429445),(133,8389484597),(141,16948995686814389966223647953607786500),(143,1035923583082487942),(145,62129319927895),(146,1108009218291196102),(147,562979093499682854),(150,304565289740626086699383488578),(151,62125158727705),(153,126455716831369),(154,6789077419549272883263),(156,8389492796),(158,279806488991811963850456473632),(159,125908712800453),(160,1085494519158989007),(161,15302533317),(162,1153060609002889383),(166,4990067043843388858170196792492192),(168,614090803484090946724596883473),(170,999917326320287889),(171,563017027187785773),(172,901179),(173,9445872506202890715286),(174,68725651234869),(175,77380587557302186574282941),(176,102266259734690),(178,3557171245),(181,16107888791),(183,7315234848),(184,6198650992154842038297),(185,53330475188249),(186,33853686508386851798302724),(187,876630),(189,1026944425064693846),(191,1044962118283829335),(192,8389492789),(198,56629546967087),(200,8892267487368991350926),(201,252559716803036370987714134020),(202,6198651000952008802329),(204,16106971203),(205,139104932864169),(206,9335174032859749687512),(207,11419342039569402678688908712828850378700898025516),(208,8389042221),(211,3154452512),(213,1139537163924217958),(215,58830785126470),(216,32988368994321),(217,67076719501380),(218,2535603291981519605144082547425326),(221,62129789739025),(230,8707894651363545030824),(231,9076770979996205637767),(232,9298280527665604337704),(236,1459221259950268420),(238,262470492037476332792856256544),(239,9334899240156298723408),(241,1031390842704961553),(243,887265758219247657),(244,8389361717),(245,9482761492945477427240),(246,37782843005095835620360252),(247,104465954029718),(248,1153060608935755995),(251,8389378110),(256,2271899778577775274351287710793772),(257,16980361435),(258,1677901829),(259,53329065615382),(262,1139533865389334624),(268,1139536064412590180),(269,139100905914530),(276,9335137995816192131278),(282,1135044006570106920),(283,8228229759804418359336),(285,1097795),(290,13221773446),(291,126457663250566),(292,1097841),(293,1859718),(295,563003286044237856),(296,123709555335313),(297,8855513612460160712849),(298,12027736550504988786756),(300,15302492357),(302,563017029201076269),(308,51682885181459),(309,8302007724501015724182),(310,6510313551),(312,138553565610070),(315,126458200178887),(316,117661570228358),(317,131957436039342),(318,15089828501748629897241),(319,8855437058962204311697),(326,1112481477876703300),(327,1139543211977056444),(328,548905),(331,15053020595190753755202),(333,13758644358),(335,67077793251375),(336,13892862086),(337,138555176222816),(338,1819512527131058208),(339,14698168454),(340,119860593524899),(343,6241755206),(346,68177841807427),(348,68177841971287),(349,1044961022799651021),(351,508963385963290661),(352,138554573168781),(354,609138438938087785239549386760),(355,8389271631),(356,262463237560063796651325702148),(357,8389255239),(358,136904097587362),(359,4058707082415199346758),(360,37783064411067312673112124),(361,14362533974),(362,7584014415),(363,4422095194197170200308428202016793),(364,4543789646985258791548578461524104),(365,1031448024357462222),(366,4612194981816908029997),(367,37782843005098584399429692),(368,68725987008559),(369,1139543211977138364),(370,138546787385430),(371,490921499461754888),(372,1085494518219399313),(374,110016861775403971802210345),(376,123314603042287727034376258),(379,139103657795686),(383,609133602644441458769033109512),(384,67294702850284430108386867537387028512),(391,616566985941897714259475210281),(392,20272877111325525395355467232955432992),(394,3173137251242355195929),(398,14161658060),(399,9445795932904865898549),(400,62129319977001),(401,76171476761276279192625184),(405,828724460756148311),(406,633898146196754206105911164968),(407,1040435979876712487),(410,1393949039521426157333260810298260181184004140),(416,1966214),(419,140754468921580),(428,67627347927078),(429,139102583545977),(430,92368641335345),(431,7674566190327542120583),(432,1116971880478351369),(433,14899929286),(439,9335169525961855860924),(456,123160269340877),(466,1139543212379906212),(468,1139548160517324962),(469,14698610884),(473,1153045214162247840),(479,9076806988449306116159),(485,7674638256168252833927),(499,1035907085978312785),(500,122603130593312),(520,62129319952422),(522,20771398479255693815495819495978942508),(524,1031444175932506318),(525,563017031214809165),(526,562979093835259945),(527,1044962122311327879),(528,222108462866476),(532,135255031472326),(538,13429734148748914294828),(539,13429788193594314162220),(540,110016271317446433922424869),(550,1040453574210543778),(551,2147688453),(556,62129789599789),(566,9150666050372171538449),(567,140754200363223),(572,97927603583770076916531249),(576,1013430322749120654),(583,1824010627857973264),(585,32988100501521),(586,9445872508401713160408),(592,68727060684848),(617,62129320009815),(619,563003286044237904),(622,56631426015279),(625,68723436593188),(626,9187586560124268249257),(636,127008090284167),(637,136904768676024),(639,131957436039345),(640,135254359957567),(641,262473816915476627055050080281),(645,9187564042126802583720),(646,62129319985239),(648,67077122302031),(649,860256254814494745),(652,4027015221),(653,483381),(654,137455464013987),(668,56631627210784),(670,136904298873028),(671,1787965337157812228),(673,1751958533056086060),(674,1823994134176776196),(675,3318039),(678,756672915240050728),(679,108099036648620036),(681,262470492037476332793191841836),(684,53330340814865),(685,1153060608130351292),(686,1139547610292166844),(687,129757943210147),(688,56631426146372),(690,3252517),(693,3252519),(695,122609976574115),(696,1769972931565568044),(697,8707908163813708087502),(698,1783483730447679532),(699,14499618272979467206722),(700,1819512527466643500),(701,1842030525603495980),(705,37480611536681379444654146),(707,14497120435),(708,3252549),(709,3318085),(710,563006032944021557),(711,3252551),(712,3318087),(713,14942340130748496445506),(715,14610298737421724516418),(716,68725986926624),(718,3318109),(719,2271892347914856037619194541916176),(720,139103590449315),(721,105015374389413),(722,3318111),(723,32040076413534073967444034),(724,1097835),(725,12876304794493026664514),(726,11275386920),(728,2150170653798176453410861072367660),(729,15301918820),(730,16912531580),(732,734155465248194585),(737,62129789739049),(738,14362394710),(739,68725852823612),(740,15436136550),(741,1097752),(742,15033483360),(744,108308808261640),(753,74357424264355398252937353),(754,55616712584317496348827718),(773,10939768893),(775,15053034108739421585474),(776,563012079989465129),(780,1031446924845834437),(782,1044962122512515238),(783,1459221259547115524),(784,8389238854),(789,563005483322351657),(795,62129789829217),(811,262463237818372264577114382342),(813,1117012568181407864),(814,9187564039927511056591),(815,1031446924644434117),(817,1044962122311188649),(818,963862686818115624),(825,16644096120),(827,139095066730520),(839,68727664844845),(845,88859811116179601865359365),(850,999893686149103761),(859,6778429485),(863,56631157776466),(865,9445872501792897835032),(866,16040042590),(867,8892253977669620867212),(868,56631157776406),(870,67077793439806),(871,8892371100950639263949),(874,60480052568134),(876,9335137996365948010692),(878,122060220809414),(879,1787965337627672585),(880,1153060609002873020),(882,9445872479810987868322),(883,140752589643984),(884,15905824828),(886,1787984033016807494),(887,1153060599606190121),(888,6510305342),(891,1107986674544197683),(892,62129319952446),(894,1139543212715417788),(895,55529364168745),(898,8389361724),(899,454896551270432809),(901,62128917020689),(902,68725651243061),(903,5570527285),(904,53332153090118),(905,62128917299232),(906,463918594938707993),(907,13355991174),(909,2271904730338006202848682145497134),(910,62129319952471),(911,6510329873),(914,1080943082923106385),(915,1121528813736173783),(916,549693740010169745505652629591),(917,563003286044147789),(918,68727664902197),(921,463926291520200745),(925,62128917282841),(927,563003283896442905),(928,68723033899040),(931,43985163067417),(932,68727664943149),(933,563012079385387040),(934,8191138089631076319382),(935,38487470710809),(936,4501510013224797978668),(937,10133700633),(938,1013422079700615318),(940,6510313489),(941,7584096323),(942,563009333827764284),(944,92368640614409),(945,1117019713530331256),(947,33551491928950896100589612),(949,62128917241881),(950,22542136057878),(951,454892702174330905),(952,563012079385313297),(954,62126433706001),(956,8486258940772507901992),(957,53332152991795),(958,53332488675360),(959,1107989974287040563),(961,53332622442513),(962,62126433837088),(963,2751725593),(966,67624193400865),(967,563017031214342189),(971,1153058410315186401),(972,26391030841369),(979,62127104729096),(981,67077793439838),(983,1108004270018969750),(985,15089828501747556081668),(986,60480052568102),(988,1843415),(989,4612194978515151822873),(990,56631157776422),(992,62129320009766),(994,8389509214),(998,1071953480082833553),(1001,1080981565830127687),(1003,68727060881502),(1006,8389492828),(1007,8892371100950437871782),(1009,60480052453414),(1011,62129319575569),(1013,62129655570480),(1015,72846082459336082153635976),(1017,56631627538470),(1019,15101255888),(1021,262463237818372264577114251273),(1024,8389509182),(1026,563012082606710825),(1029,140754200223928),(1031,499953440211329074),(1032,139104060145843),(1034,16980336855),(1037,6912958551),(1038,26391030824985),(1039,1117015317564457080),(1040,62129320009798),(1043,72846599139315178533879943),(1044,7584178256),(1046,62129655570512),(1048,68727060865084),(1052,9150584978438899777656),(1053,8187682863),(1054,307042983687519092713074475052),(1056,1139547611097505960),(1057,10847149441632870662150),(1062,56631425687559),(1064,59380540940324),(1065,463924644199129120),(1066,59380540940356),(1069,118210252128422),(1071,770107),(1072,454917444944371744),(1073,56631627014151),(1074,67076719501344),(1075,8389091360),(1076,53330877554705),(1082,13221798022),(1083,7382483003),(1087,43985028849689),(1089,262471701406026817888745537580),(1090,1139540459775164578),(1093,56631627382820),(1098,14942340134597927993410),(1099,14610298741271156064322),(1100,53332622827552),(1101,16711868612),(1103,2147688465),(1104,68726724976693),(1109,53332622385169),(1111,8892267488468502978700),(1112,6493974569610130817159),(1114,47830903496711),(1124,101166815191190),(1128,1139548160853377249),(1129,1153060609606951141),(1131,855785096015429767),(1132,74357424381469331744276614),(1134,1139548160047677613),(1135,127005942448278),(1137,1085497268072390820),(1142,277331515939669825596911108140),(1145,508967237274173517),(1146,2150168177918503742550628370685956),(1148,118761685827719),(1150,563003285842878496),(1152,136904097587350),(1156,1712195),(1164,68726859505751),(1165,68723033915428),(1169,136904097587335),(1170,72846340682231216505757705),(1171,9076838537839242788999),(1173,9335137996365948010660),(1176,6308945987),(1187,123709958062288),(1188,1153045214162182304),(1189,7584202769),(1190,7584145475),(1191,62129789599785),(1192,8892253978219376681096),(1194,6509895705),(1198,968378385436033174),(1199,9335174032860353724600),(1201,1108010315654938774),(1203,53332488675353),(1205,2515281263461055165612601863847968),(1206,137451705696443),(1209,53330340872217),(1215,139104932995241),(1216,75264081708555524902273188),(1217,60480052543575),(1218,60480052568151),(1222,56631359102998),(1225,563012082741321808),(1228,62127776063527),(1229,15101255876),(1231,7382720599),(1233,262472003526792244406432153644),(1235,9335174030110970544343),(1241,1139548160047562914),(1245,32038674249289998237229062),(1248,62129789739056),(1249,1008926177124515936),(1251,55528894382121),(1252,140754468831411),(1256,119687567288493311217205314),(1258,68727060881470),(1259,454892702644117512),(1261,138001058545758),(1270,109408991109221),(1274,3557138473),(1281,7305658333200229924999),(1285,1139536612424048813),(1289,62129319895062),(1290,1085497268072390852),(1291,8388993063),(1295,56631157776446),(1297,2150190453584401461496005454520324),(1298,53330475089945),(1299,1035947774888738918),(1300,8389042212),(1301,562979093835227141),(1307,1819512527668027438),(1312,12819202210),(1313,131398552559686),(1314,9445872504003733766317),(1316,15033622624),(1317,67077793103919),(1320,1819522976518586421),(1322,8187772975),(1325,255044061170305523542269575212),(1327,16644235384),(1333,74357830281905344559308966),(1334,9150598490336890331256),(1335,9335137992516784357521),(1336,1117016417612955768),(1339,9335137994716478775460),(1340,1153060608197116066),(1345,2751668246),(1347,14027382852),(1351,1044962114592628775),(1353,2150158273491163044391430960373764),(1354,1116971880478416921),(1356,16912670844),(1359,9445818456959042035872),(1360,140754200338601),(1366,62126433869856),(1369,72846340961457692071968918),(1371,7584145425),(1373,495452589698260999),(1377,74357719601440902302318798),(1379,3557064723),(1385,1153060609002422434),(1393,8191129076934129139854),(1394,20605326119331164229889256190315462700),(1396,1153060609606852813),(1401,20605326119331164229889256190315429929),(1407,1062963875027648657),(1410,204817),(1412,508967235126427693),(1413,29140413915141),(1415,9445746397715132317841),(1418,1842034377115516977),(1419,1153045214363582624),(1422,140754468757692),(1426,6509764616),(1429,32040260759361126771572742),(1435,1139547611433074913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c1d082f90e35 0x18a431a80c7032a 0xde401882e11232 0x1c4418b854d09d6) (w 0x17bc008862f02e2 0x5c602a88ae8063 0xd940b488670621 0x31c52a823906ce)) (q (w 0x13ac10987050e5a 0x8561ba824e832b 0x65211bc38d046d 0x4431786290c6a) (w 0x2212131c0170bde 0x1c445784410392 0xe8402a863905d6 0x1b741b882370e26))) (q (q (w 0x3342d6805b004a 0x17bc063831b0c12 0xc431682630c7a 0xbfa012c0110c5e) (w 0xc6c131c8ab06e2 0x17bc3b084cd018e 0x174c17d80310c5a 0x46008862f004a)) (q (w 0xc6c1a280890b59 0x4431d84c5069a 0x1944108632804b 0x149410f80328063) (w 0x14a44e4850f09d2 0xaf431880310c72 0x8dc1238327027e 0xc6c1b8838d071e)))) (q (q (q (w 0x9412d84c5069a 0xb34008863b00ca 0x96008863b0c12 0x4431d86090599) (w 0x940e8862f0712 0x6d2012c0110c76 0x148c091837f0446 0x18b431487ab02b2)) (q (w 0x18cc22a84eb004a 0xc6008863b00ca 0x984193824d0509 0xc1c2f78761063a) (w 0xec41d680d105d6 0x18b403286330cba 0x18ec2978351004a 0xc431c80338022))) (q (q (w 0x1f9c2e9403180ee 0xec431c80d106ba 0xc4023852b0066 0x18ec1a880650c66) (w 0x210404c40318022 0x18bc01286648067 0xcc31c41b58062 0x8d4012862d036a)) (q (w 0x4431d80310c5e 0x18ec03287788063 0x18b401883710022 0x210431c4033804a) (w 0x264008863b0066 0xcb2012c0250c5a 0x1f5c31c838b019e 0xc41b880650c66))))) (q (q (q (q (w 0x8d431783510c7a 0xce008863b004a 0xcc29781eb0f89 0xc41b882350c5e) (w 0x4431d80250c7a 0x8e01189ba8023 0xd62012c2ef08f5 0xc622a829f1332)) (q (w 0xce41d818706b1 0x2caa0c3c4611001 0x31c0b982390312 0x6d61c58b0e82e7) (w 0x19ca0e6c13f0399 0x181a0e8c011009e 0x5420f5c6030e96 0x268a0a8c121099e))) (q (q (w 0x1f5c20d81590446 0x13ac3a4845513aa 0x165c2cf86ec846b 0x117c1bf82ce846f) (w 0x89c4ae4247858e 0x141a046c08d0232 0x169a08cc4eb00ee 0x8cc09c82b7072e)) (q (w 0x117c08c835700ee 0x17fc2f981f71002 0x163400b4119843e 0x46610f81190be6) (w 0x1bfa0fbc4c7166d 0xd4400b855b0412 0x440fb84010cf6 0x17da0fbc52912fe)))) (q (q (q (w 0x7de0fb867912aa 0x7de0fb897f0021 0x1a0c22a85c30021 0xa16032867d03ee) (w 0x6dc03287eb0cf9 0xa7e00881f70d06 0xa7c211831f0f09 0x14ac00881f70d06)) (q (w 0xa7e00b82850cf2 0x54c30a82d30d49 0x4cc0138050858f 0xc244e4806d00e2) (w 0xe14059844700aa 0x29e402e8227058e 0x131c0fb80650c2a 0x17dc06185db036a))) (q (q (w 0x19e4295829f0182 0xd440794027850a 0x6d401381f10166 0xa7c06080c30bb6) (w 0x17dc14286790a56 0x1d4c034402783ee 0x7ec16988c880d3 0x3ce01386150436)) (q (w 0xea099c19b0cf1 0x1854034403b8892 0x9c2fb80c70bee 0x9c07984050076) (w 0x18dc213813c8077 0x19ec22a82f903be 0x195433f80c70076 0x19433e81f70d06)))))) (q (q (q (q (q (w 0x4cc2fb801701e6 0x19c2fb4027804e 0x14b4370820901a2 0x176c0da81cc8077) (w 0x17dc25a84f50186 0x10ec296806311a6 0x443c385f680cf 0x42033c06700c6)) (q (w 0x1bf403380630076 0x52c008403b8876 0x19e17c872480c7 0x1f9a034c4e50021) (w 0x1a4434585dd0372 0x4ce0ff887681e7 0x52e1c7838d1385 0x264a0cdc2231495))) (q (q (w 0x10ac41641cd85f2 0x7c613780b283bf 0x7de2e780c70bb9 0x32606180c90bf1) (w 0x29c40ffc05506bd 0x64452086a50052 0x9be186862300b6 0xa161b781c90305)) (q (w 0xaa214fc4030db1 0x5a154c383070e 0x182c09c42c78e66 0x9142af82cf8846) (w 0x92c1a0892b0b6a 0x133409242fb90ea 0x95c154874f04b6 0x17b42018011049a)))) (q (q (q (w 0x4961a0824505f6 0x4940a1c1430fed 0xaa64bf8622824b 0xcd217dc01b0132) (w 0xbfe42f841504c2 0xbfc16fc37f05bd 0x182c347813914aa 0x4217fc4eb0726)) (q (w 0xc1e2f685c90e2a 0x8ec2d4824905fd 0xbec2da85b30556 0x91409285c504ae) (w 0xfd418342fb8682 0x91412683410806 0xbee17d825885ff 0x24ac2af82cf0b69))) (q (q (w 0x21d412583410802 0x157a167c2fb048a 0x16d430582ff0dd2 0x188a17fc2450036) (w 0x4942e282ff059e 0x150a092c2fb048a 0x20f42db837510be 0xadc1d142cf886e)) (q (w 0x14e442982cf0562 0x8ec2d48249018e 0x2154445816d0772 0x17342d9824d0b92) (w 0x20ec38d42b1824a 0x140451285230de2 0x96427481b30556 0xac41ed84c90a3a))))) (q (q (q (q (w 0x93411d85a90492 0x91409285cd0b8a 0x4449282868563 0x21a412d800f0e9e) (w 0x934125834107de 0x173412280dd10ea 0x18ac00b42fb824a 0x132417d83fd0022)) (q (w 0x16cc2e2824d0682 0x171c12742fb8562 0x8e40de857f0aee 0x92406385390c16) (w 0x5b4122823b0b52 0x158442a84311116 0x172412688690772 0xb1c09285cd0b66))) (q (q (w 0x93415882fb0b92 0xac612285ed0b66 0x220a163c5ed0489 0x13ac1bc8865042a) (w 0x1f414681f8842b 0x31c2dc876d043e 0x16d409080dd01be 0x91412681210132)) (q (w 0xb1c15881250b9a 0x624218821481bf 0x16e44b9875d02d2 0x6c2da80c70c16) (w 0x914126823b0b52 0x4942e682c70b66 0x12400741898562 0x21d401c81470396)))) (q (q (q (w 0xd0420382c701ba 0x62431180df0022 0x17442e440df848a 0x9140c4862300ca) (w 0x260206fc2b101be 0x37455081fb091a 0x37c20083d3048a 0x62643a824b0682)) (q (w 0x49410ac9550b99 0x62400882450bda 0x1c3430582448313 0x21fc1cd8786851b) (w 0x25c1cd828a8563 0x100c0e581470072 0xd0414682b10022 0x21a400780dd10ea))) (q (q (w 0x173412680df048a 0x9142f68017024a 0x96c2b786dc824b 0x17b4008831b0e9e) (w 0x4943128a7706b6 0x21d4126824b0682 0x19cc06f824504ae 0x266c10a40df8312)) (q (w 0x49600880df0bda 0x37c2d080990b89 0x266a092c5b5024a 0x5bc167418981be) (w 0xe841ba858282df 0x5bc1e282810746 0xee429c885310c2 0x72c0a383fd0b92))))))) (q (q (q (q (q (q (w 0x2c1404b800f0072 0x37406d82490682 0x16a40c485cd018e 0x16842d9823b024a) (w 0x3e2f685b501be 0x494007835b0551 0x262007c5b50682 0x6c32d897f0a16)) (q (w 0xa8406f824b0682 0x16d4007829b054e 0xa7c3c380108133 0x36e06f824b0682) (w 0x215444a82810741 0x214c430816f146e 0x198a06ec3b90a72 0x5cc06e8a2707fa))) (q (q (w 0x25c04880110032 0x92406d85b30f0e 0x1c5c11d824b0b52 0xd04063829b054e) (w 0x2642e2899b0b9a 0x3c15085cb002e 0xb4a007c0df0b6a 0xe240a540198116)) (q (w 0x32606481f68133 0x6d206dc2990d9d 0x104c47640dd81a2 0x496209820081bf) (w 0x2952019c18b0065 0x99c123414b89d6 0x5ce215847882df 0x420c4c4070021)))) (q (q (q (w 0x71c008418b838a 0x7162028010836b 0x420e3c4030021 0xff400841f787f2) (w 0x7ee0fd80108403 0x420e5c1cb0021 0x6fc00841c18382 0x13e0278010837f)) (q (w 0x42086c10d0021 0x444008410f821e 0x45e08b80108223 0x4208ac1150021) (w 0x4dc00840f981f2 0x4c60988010826f 0x4209dc13b0021 0x52400841138226))) (q (q (w 0x460a380108293 0x3ea08fc121023d 0x48407e40fb8242 0x51e090840e81fb) (w 0x14210ac1210811 0x4840fe40518242 0x7f6238846c8243 0x17320a8c47102a1)) (q (w 0xb9c09c42458f72 0x5f407d4247842e 0xfba0bec3d107aa 0x1b7c592424b822a) (w 0x92e265824a84cf 0x3c2d4823b0329 0x37a122c2450b96 0xadc0ea814b0a06))))) (q (q (q (q (w 0x6040f081e502da 0x16a411d821303d2 0x17142e5800f0492 0x2c2007c017048a) (w 0x34c3f740b19076 0x454100801081a7 0x8ee21f88e282db 0x344038805b0b69)) (q (w 0x346089800e80e3 0x582122c1fb03de 0x7ba140c1b50382 0x1e9a0cbc10d032e) (w 0x29b4146c5e906c2 0x1aa4130828c8537 0xc2412b8afe853f 0x1ae43f586a88543))) (q (q (w 0x108c21e86b9036e 0x1a12150c3510542 0x1dc35e429f853e 0x1ae42498209051e) (w 0x181415085e9053e 0x1de1a882571336 0x5c4688a290d79 0x15cc1ec84b501c6)) (q (w 0xa7414c843d038e 0x1de03b835104ae 0x98430280550519 0x1dc35c86850d52) (w 0xb0c1a882571336 0x98403b86b90536 0x266c34286050d52 0xa3614e835104ae)))) (q (q (q (w 0x5a012c4570049 0x1f72147c4ed0e5a 0x1ac41c980250b4e 0xd4435e828f0ce2) (w 0xaac1468423088e 0xd4403b86b90d52 0x1bc3b885e8804b 0x92c13c802b005e)) (q (w 0x7dc35c83bb0532 0x1bc27f8ac280df 0x111c16086bd0996 0x7dc2b982bb002e) (w 0x36c4cd83bb0532 0x95c1a88025053a 0x5c01b832280df 0x95c4cd868500de))) (q (q (w 0xa7401280db0d72 0x1b454a406f86a2 0x92c13c802b005e 0x15cc15d84470582) (w 0xa7406d829903ee 0x1d8a017c0c10776 0xc2402a82c30896 0xbc09080c30bd2)) (q (w 0x95c4cd860500de 0x181a012c02506a2 0x7c0c9402f8036 0x42404981d71446) (w 0x1dbc02680eb138e 0x3ac097869080db 0x74010809280df 0x26412b889a803b)))))) (q (q (q (q (q (w 0x13144f687ae8043 0x2b4c4e4808c80ef 0xc6c1938259057a 0x23629489a70802) (w 0x52204cc31b11b1 0x36e0f781f50b46 0x1faa097c10d02c1 0x2720a4c45515ca)) (q (w 0x146204ec455026a 0x7dc30e4135841e 0x6244af4279822a 0x984524809c851b) (w 0xa3e02788b0813b 0x1a94007818b00a6 0x2743484299819a 0x19434584c7051a))) (q (q (w 0x61e1118186813b 0x272002c00501a9 0x13742d8409d83f6 0x1d9c29186d50f8a) (w 0xf1a06ac4eb0772 0x29aa078c43301e2 0x3ea088c2010222 0x34007428d948a)) (q (w 0xa6e1a583b2801b 0x12a418b8b0b11e9 0xe2c006429d8d7e 0x8ea14fca9f162e) (w 0x62c0c1423b81f2 0xf4a0c1c0f900a6 0x36a07cc44901f2 0x96c15740d181a2)))) (q (q (q (w 0x129c07b40db8b06 0xa9e58a82968543 0x32154c1010fc5 0x11240c142b180be) (w 0x14c0c580748307 0x2245014075819a 0x45e13a8117009e 0x1d1c23f8147151d)) (q (w 0x6e417e81e30f32 0x184400b4147899e 0x9d602783408373 0x340078055051d) (w 0x3a160c0cd057b 0x31444f400b8016 0x53c09288a0858f 0x33403586dc859f))) (q (q (w 0xac4039406b82aa 0x32039c0cd12a2 0x72c4a88073060a 0x14843c685268563) (w 0x2cc1c7815485a7 0x2c2238449102a 0x56e005815a8167 0xe3c05486c70019)) (q (w 0x89c02e8155016a 0x334045821b043a 0x2b8a054c00b102a 0xc1402f8191071e) (w 0x17e00580cd0116 0x89c08f80350db9 0x276c0f981f506e2 0xd626684b70972))))) (q (q (q (q (w 0xdd4179839903b9 0x107438380de8323 0x11740d489c083bb 0x162c0ec81b28353) (w 0x1c1c2de80e9024a 0x228410782ed09c6 0xd9c275814f03aa 0x76c09740e986ca)) (q (w 0x4960f981ef02c6 0x146c119821114b5 0x334158412f818e 0x221425a80f8829f) (w 0x86c34f843b0a2a 0x21a42f440f98016 0x160c1bd88988367 0xb020eac6710d62))) (q (q (w 0x17a202fc1cb00be 0xac602f820f8f06 0x1814063835506ea 0x205402f81b28583) (w 0xb040ea82b30c0a 0x6ce30280c709fa 0xdc40d2806b0bd1 0x115429389c10376)) (q (w 0x26a035c00b0d52 0x1154479836d0b3a 0xbe406386b10d52 0x7c60f886dc83ab) (w 0x3c1bd8117041d 0x1ac427e82ab0b06 0x207c0f842c18ce2 0x13f40ea88150582)))) (q (q (q (w 0x1ae430280c70636 0xdd41d041d58366 0x181406382f903aa 0x11ba0d9c1b30d72) (w 0x6cc29481d58312 0x4be378812e83e3 0x4bc10f81fb03dd 0x73c1b882ab0112)) (q (w 0x19b418d84c5069a 0x1862097c0650d4e 0x180c0978259102a 0x4be005889b059a) (w 0x95c2fd808900ed 0x22603285fd069a 0x7140e7c1fb09f5 0xfa2044c08904b2))) (q (q (w 0x3c0978089018e 0x6cc0f882cd1136 0x44c50141b38016 0xe341584113809e) (w 0x7c630280c706e2 0xd2405785130149 0x1814266808b03e2 0xd8404b40a58636)) (q (w 0x207c222849d0616 0x2bc493800e815f 0x4540458ab3036a 0x13241008605018e) (w 0x14cc005831b014a 0x6cc35e8393014b 0x17a408b800e815f 0x7dc1e941178e16)))))))) (q (q (q (q (q (q (q (w 0x8841bd82a683e3 0x1aa403589730f56 0x1ac430284eb022e 0x1ae418d82130ce2) (w 0x1af41b38365015e 0x7ec405406b8366 0x1382057c3930a6a 0x2ba08bc1fb038a)) (q (w 0x73a0d9c06b0366 0x49421041cf8312 0x1aa092c00b043e 0x7ca035c1b3039e) (w 0x2c520816103b6 0x69c0d683008367 0x31c4338239054a 0x181433886b10426))) (q (q (w 0x6b64aa806a834f 0x17ec0edc38f0cbd 0x226c12685fd0e66 0x6b40058065059a) (w 0x69e0358367034e 0x3ba0d6c1ad0c09 0x3be0d6806b00ca 0x96c41089550bf5)) (q (w 0x95e0ed834d11f2 0xd0412b89550c05 0x1ac00582cd1136 0x24aa12bc0ef035a) (w 0x3ee46984b501f6 0x3a0f3c1e71135 0x79c0d642a5811a 0x226a035c0ef00d6)))) (q (q (q (w 0x1a8416680ef83b6 0xd3415242ab8016 0x6b412b82ab0016 0x3ea035c06b034e) (w 0xb8a07dc5290802 0x79c344829b0156 0x14a4569815301f6 0xbdc34541a78016)) (q (w 0x14a40d381d4835b 0x1a220d3c065035a 0x38434441d583b6 0x1a440b5807683cf) (w 0xd340ed80e103ce 0x1940d682cd1136 0x69e03581a70016 0xca40ea872702f5))) (q (q (w 0x84c166889b0dfe 0x1a420bdc1cf0016 0xa8c032868b0fae 0x2c166838906e2) (w 0x1ac0d382a302f6 0x60e10e818282f7 0x62c066828f001d 0xc24006418b80a6)) (q (w 0x2ac14d41a78606 0x1a4a0d6c2e30a5a 0x1ae0bd806b0f72 0x83a027c04f001d) (w 0x540ec40c5818a 0x31606285e8802b 0x5ee1c1838705b5 0x75618d834b1071))))) (q (q (q (q (w 0x6760ce81c501c1 0x1cea0ecc00b0599 0x1a4c35c81e780d6 0x86c372420f8c0a) (w 0x5541c782bd037e 0x2c06688150316 0x17e40a805e84af 0xa3e02f87590bd1)) (q (w 0x1ac14780a50d79 0x642052c20f0d26 0x1ac1cf83a304da 0x181406386710d62) (w 0x582052c0a50d26 0x2c10d41618016 0x83e0058a408323 0x2aca10dc00b0e99))) (q (q (w 0x2c53c426d8016 0xa6e0058ad2851f 0x1a92152c00b1365 0x2c0aa42ab8016) (w 0xac6005844c82ab 0xa6215ec00b0751 0x2c04642998016 0x2e0058280811b)) (q (w 0x756052817b03a9 0x75405281431335 0x50e059815a814b 0x40e08180330255) (w 0x2620adc34d0149 0x71426f40998116 0x294097800e83ab 0x2be05280af03ce)))) (q (q (q (w 0x56c0078089064d 0x2bc18d80a50c06 0x19419085fc8113 0x29404489550c06) (w 0x1de04580768113 0x1314034c1fb00d1 0x1a2403b868a815f 0x1de03280af01c2)) (q (w 0x1a42057c4c50339 0x56c05280af00ee 0x7a415140778112 0x1ac0448077015f) (w 0x248c2e64077814a 0x5ec0ec40218042 0x2940448021025f 0x1a4407f86888043))) (q (q (w 0x22401087b9009a 0x4bc2fc402180ee 0x17ec07080b680ef 0x8430185f900ee) (w 0x86052808900d6 0xdd444a82f103bd 0x22c077890080ef 0x19404680988113)) (q (w 0x2941a68021098a 0x844aa81ce811b 0x2340574099814a 0x1ae04c80a500d6) (w 0x3ac0468a290c0d 0x22403585fb039e 0x29c2010c0a50042 0x1ae1da83b10576)))))) (q (q (q (q (q (w 0x98422a82a90bc9 0x1ac433885a68113 0x98438e8357055e 0x1f12046c6a9013e) (w 0xda204cc45b06fe 0xabc1ab837f0b56 0x19c404f82610e3a 0xdc35486850d62)) (q (w 0x29601086850d7a 0x236010808d0d09 0x26a057c2b70e59 0x2de2c985a7018e) (w 0x196a057c4eb015d 0x19cc0358273004a 0x4541dd81f70c3a 0x94418869e804b))) (q (q (w 0x33c27e85310d72 0x7bc10f8610804b 0x4841a0811d010e 0xd541b28693004a) (w 0x1ac433880af016e 0x29404686050426 0x1ae405280990d72 0xaaa012c0210d0a)) (q (w 0x17a4035ca5f0306 0x11540ac82a70fce 0x1ae438e837f06e2 0x1a1435e80370d52) (w 0x23633886b10042 0x6dc0a482e70fd5 0x1c741bf8671009a 0x1af401b86a90c0a)))) (q (q (q (w 0x1ae404680210d0a 0x253c035408d8d3e 0x115434f808d05ea 0x2adc2f4871d06e2) (w 0x1ae435e80370d52 0x11544c280210d0a 0x1a1435e80370d52 0x1aa409186b90042)) (q (w 0x1a1435c86bd006e 0x9601281e90042 0x15e02b844b0585 0x2742035c3bb03e1) (w 0x7dc1f6408d84ce 0x258a04cc3bb022a 0x209c09d892b095e 0x43403081a303de))) (q (q (w 0x3e452f800f044e 0xeaa030c3bd038e 0x744039895104b2 0x3141d080cd05d6) (w 0x8944b6406180c2 0x704005819109ee 0x31c342837900c2 0x113c3d9400b8d7a)) (q (w 0x14441b382970122 0x18606384eb0efa 0x182039c5990119 0x19c4005806191fa) (w 0x31c1a980250d62 0x1a1435486050d26 0x4540bf400b8042 0x1a140128201011b))))) (q (q (q (q (w 0x2e349800b0042 0x2c34989550c09 0x14c02880d28017 0x25c30240518392) (w 0x29c40e88950814b 0x17a40e58a5f0532 0x181401280a50186 0x47a052c00b019e)) (q (w 0x237c0f78a7102e2 0x9bc028820f0556 0x17a452f830d019e 0x181401280970186) (w 0x14605281210016 0x1d452f83850555 0xc340268039029e 0x2c302805106c2))) (q (q (w 0x454136400b804a 0x8843958552804b 0x1f1426b845d0372 0x14617c84eb0f1e) (w 0x253a052c25b04f1 0x2be1b883af05d6 0x1faa034c4c700d1 0x6dc22a812315e6)) (q (w 0x1a44188696816f 0xb5409181ec818b 0x9e013868681a7 0x194345876b0bf9) (w 0x2740fd832a81c3 0x6fc008409d81c2 0x9a008c1c5051e 0x276010800b013a)))) (q (q (q (w 0x84013809f01c1 0x27604e800b0546 0x2c010876b004d 0x194509868a81c3) (w 0x3be0058021004e 0xdc406687290491 0x194345871d01e6 0x9c07080ef00fa)) (q (w 0x27604e800b0042 0x2c070c0650bf9 0x17e40058027013e 0xb6204ec021013a) (w 0x62c0d9820f032e 0xe840338275019a 0x1f4c05f807d06f2 0x31c03286a703f6))) (q (q (w 0x840138691098e 0x1a444aa800b013a 0x27604e8603013a 0xc4c1e782750021) (w 0x25241da8ae90a7a 0x43c25684b1068e 0x157414781d50156 0xd041a8852b092a)) (q (w 0x14ac0af855c8023 0x131c59b821506a2 0x27402380650022 0x131c08b40118016) (w 0x13f40e685350cf6 0x2c032867d0022 0x21c00740478042 0x11e3b58046813b))))))) (q (q (q (q (q (q (w 0x19e400881fb0111 0x194023868b0042 0x1fc03940478016 0x44063806080e7) (w 0x19435386ad0cda 0x1a4401086830016 0x1eec0084047808e 0x84c0694061808e)) (q (w 0x194345868d0cb2 0x4401080610cf2 0x1cc10340618016 0x1ce356866d018e) (w 0x39c04a83671525 0x31c1278043073e 0x19b4008804d00e6 0x1a4401086830d5a))) (q (q (w 0x17f2023c04700c2 0x17e42fb8065013e 0x180c023800b0042 0x8840114047808e) (w 0x20844ea87c10446 0x19f4034867b05ba 0x2c03280210cfe 0xd4403280c480c3)) (q (w 0x1a434c40738426 0xe4c410894d01a6 0x84c030807304c2 0x44005804706a2) (w 0x1a62c381f880c3 0xe14208813f0202 0x4fc034407386e2 0x2f413f80a3005a)))) (q (q (q (w 0x6413580730172 0x19ec4ea821f019e 0x8433e84c7100a 0x2c032804706a2) (w 0xa2016c0610022 0x5f41af820f09b2 0x12ec1da805500ae 0x10640d3800d027e)) (q (w 0x1784128805b0902 0x3c06780870eea 0x19402383510d2e 0x4440282130016) (w 0x2bc38e402980c2 0x1a61a880cf08aa 0x21c135807304fd 0x1a40144073819e))) (q (q (w 0x2c0308047005a 0x1cc4a585ce8053 0x17ec22a89d5043e 0xd44263800f100a) (w 0x44030802901c2 0x44a014c0470016 0x94413b800f010e 0xd443018b050bce)) (q (w 0x11c014802100ca 0x83c2f1402d8016 0x161c02b83cb06be 0x340d3813f00aa) (w 0x179c128805b0902 0x84c06780870926 0x131c37f800f0d3a 0x180c109806506a2))))) (q (q (q (q (w 0x2c0238011005a 0x1d4c09240118052 0xd9c1b285930466 0x13ac06385110426) (w 0x131c0fd82130e0a 0x2c032867d004e 0xa601086550cfe 0x19e429784c70f2d)) (q (w 0x2c00881890052 0xb64aa80298042 0x84c263830f0f2d 0x19e42978029004e) (w 0x84008800b005a 0x131c0fd84e0804f 0x72c06880628053 0xa7c1d8402d809e))) (q (q (w 0x14bc1a880cf008f 0x440c48028809f 0xb42f540298016 0x31c04882c700fa) (w 0xa429481890546 0x2c0fd84c70022 0x24403e824480af 0x2c02b873f043e)) (q (w 0x1514092823280c3 0x2041098097008a 0x1a34048807d00fe 0xa429780610cb2) (w 0x7ec26380270022 0xb202bc0570016 0x15c06380c91492 0x44014852f0312)))) (q (q (q (w 0x15e00581fb098e 0xb22023c351008d 0x22d4021809100fe 0x198402b80c700c3) (w 0x9c00580650d46 0x18c027868a80c7 0x18e005801100ca 0x14a428b821d01f5)) (q (w 0x1a6008843b0016 0x290c3e6407380ae 0x1e1c02b40878386 0x25602386888113) (w 0x11c06480870535 0x1cc04a87f30202 0x4429480890182 0x18c4aa82610016))) (q (q (w 0x1afa023c02700ae 0x84c16f82130e1e 0x2c02382a300e7 0x9c02b806312aa) (w 0x9c11e8714808f 0x10043cb408780ae 0x1a340d786990a5e 0x9844aa8087008e)) (q (w 0x2c26380570022 0x384013c063004e 0x9c30340478016 0x15e008800b0a52) (w 0x492016c02d0191 0x287c3be8511014e 0x206c19b807d005a 0x13ac1bc82610726)))))) (q (q (q (q (q (w 0x15c26381fb0bfe 0x440c485f30052 0x9c2fb80470016 0x4043e640298042) (w 0x28c00687f308d2 0x1f415580b50722 0x89c0e1805d0d92 0x17ec066829b02a6)) (q (w 0xe4c008852900d2 0x1942fe871f0b9e 0x842fb83790016 0x26342fb402d804e) (w 0x153a023c021004e 0x4143de40579456 0xde4388831900ae 0x8401385f704c2))) (q (q (w 0xb4303877b008e 0x2c03285fd04c2 0x8401385f70052 0x17e402780108043) (w 0x2e010800b004e 0x1f5a008c1671611 0xdec290402180ee 0x74144402788b6)) (q (w 0xacc12a4029807e 0xb609e837b0b22 0x1cec3b587130136 0x11e063875b05f2) (w 0x19c024c04904c5 0xc6c027c2570bce 0x65435d801b0d06 0x11c353866d0996)))) (q (q (q (w 0x14dc063800b0196 0x4f2023c00b099e 0x1cec3898637056e 0x13a02bc0c708aa) (w 0x6c341831b099a 0x65429b80570d76 0x32c2678199018e 0x1772023c0470016)) (q (w 0x2c1068b0504ae 0xdc41298154809f 0x7dc1dd8099029a 0x11d434480cd0f8a) (w 0x4e441881a50bba 0x1a5410987410eea 0x132c2678537009e 0x11c0058691022a))) (q (q (w 0x15e0458142809f 0x2c02ec2570419 0x26430786c480c7 0x8b4344857b0942) (w 0x20c40a5878f0442 0x1c14275858d0272 0x32403186950426 0x1a2c2658537009e)) (q (w 0x1a4432c868d099e 0x1772027c00b008e 0x1a4422a894b00ba 0x106c1b540638016) (w 0x1c1427587d70b8e 0x167403186950426 0x1a4422a868d0136 0x2c02e869480c7))))) (q (q (q (q (w 0x1694250838080bb 0x1f5c52885c7045a 0x17410989d5046a 0x252c29b85dd00c6) (w 0x1a3432c804f08aa 0x2c26780470d22 0xe8c1bc802c808f 0xb617c87130136)) (q (w 0xde01b82570bed 0x52c3c780270175 0x13ac2c6836706ca 0xdc30382130e0a) (w 0x17f429b802d0192 0x17fc30185f3099e 0xb600580470bf2 0x173c01082570c0d))) (q (q (w 0x6ec29b85790af6 0xc42fb845902b2 0xbe4016809f08aa 0x17cc30185ff0bf2) (w 0x8600584cf008e 0xa440ca402d92aa 0x275c02b8688806f 0x51c2ee81b70a6e)) (q (w 0x8402684cf0d16 0xb434a820d0d22 0xd428740478016 0x133c05985370242) (w 0x17741ed816b0016 0x1bc344820d03c6 0x1a4434a80470016 0x195a023c021005a)))) (q (q (q (w 0x84c0a58799003e 0x1341488093036e 0x1a4434684eb0f1e 0x7e010802d008e) (w 0x5442e7853700ad 0x17e430182f9099e 0xb60058021003e 0xb42fd85370ddd)) (q (w 0x8400f8607099e 0x181c33b85f70016 0x52016c01f0bfa 0x1ec12a84e3084a) (w 0xde42c4858f0af2 0x1c4c44b889506ea 0x11e27582f90b32 0x84c382839700a1))) (q (q (w 0x11c27580270522 0xb4275878f004e 0x17e40d485ff0522 0xc8400f86030042) (w 0x7c30180210bf2 0x860d586aa803f 0x10a2013c2eb0fed 0x266c126828304b6)) (q (w 0x7c013801f099a 0x69c0ff800c805b 0x44c2408273008f 0x24403e824900b6) (w 0x2c142ed8275019e 0x1d400c82aa809f 0x14613a8203034e 0x69c02a835f0681))))))))) (q (q (q (q (q (q (q (w 0x1441c58385001a 0x30406185db04ea 0xb4343867d009e 0x96c3d7404f803e) (w 0x934049874f00fa 0x1324026834b1336 0x7d410e8a0a80a3 0x86400c84cb11be)) (q (w 0x275c08082f700a2 0x133c0db81210f32 0x2c00f804f009a 0x13e00f839305ca) (w 0x14c41a580cf0765 0x13f400584cf00af 0xb2c30787c480bb 0x162c0b984750af6))) (q (q (w 0x1d04433814b0e0a 0x1e3c1098a510e5a 0x18e02e865509d6 0xd542e380dd05ad) (w 0x1c142ed859d06d6 0x30c52880ad0a62 0x17427580630426 0x13f40058393099e)) (q (w 0x13f406c804f003e 0x1ed407b404f809e 0x15ac36f810703ae 0x11409985750aca) (w 0x115404b8315007e 0xbd409686f880bb 0xc4111819b05de 0x18e3fd80968063)))) (q (q (q (w 0x440b282bf03c9 0xc402e406588aa 0x2ab202ec3930332 0x115400f805d0022) (w 0x8c1f04011809e 0x8ac366402387be 0x8c253849f03c2 0xe4c018845502b2)) (q (w 0x13c0cc801f00ca 0x4141f240118022 0xbd421c402384ca 0x2b1c0db894f0fd6) (w 0x15ec2a385bf010a 0x19432b81330af2 0x1154011804d0126 0x7c1c982910062))) (q (q (w 0x20a2008c011009e 0x7c008867f004e 0x16c24080468023 0x37413a82491532) (w 0x14c458285eb019e 0x4400d801f099e 0x1a6c29f40238016 0xac04740278ad6)) (q (w 0x9ec1a082c507e6 0x4040a980530776 0x1e6406e88df0d42 0x6dc298812100da) (w 0x132c0a385eb13ea 0x1e1c04980c100fa 0x6c0108023009a 0xae4194801f099e))))) (q (q (q (q (w 0x8e0058011056a 0x66c09980b71375 0x2aec253849f03c2 0xb5428680650fc6) (w 0xad4011845509a6 0x8e00580110572 0x267c36f84730515 0x15d400a836b052a)) (q (w 0x29440a5858b0b3a 0x1094216810b0426 0x7840f281d70856 0xe4c109818103d2) (w 0x4400f8023026a 0x5608481928023 0x1ac34e814b0a05 0x6040f2842301c6))) (q (q (w 0x84c33686ad0d4e 0x1a0c005801b0d76 0x16ea011c011005a 0xadc21a807f004e) (w 0x27d40c0809300da 0x8c026803d03d2 0xb4341801b0d76 0x44356866d0016)) (q (w 0x20540d387f68047 0x7c3418b050bce 0x133c34180570022 0x9e0058011003e) (w 0x1d9c2a9818d1001 0x5bc40d86210342 0x1aec015c13504c2 0x1ab433680270036)))) (q (q (q (w 0x4600580230022 0x7c1c4834b0561 0x8e00885f70bfa 0x9e008802d0bed) (w 0x17ec21580a50829 0x4e40a582210e92 0x17cc2c684eb1062 0x84c30185fd0bfe)) (q (w 0x4401386770c0e 0x17fc2f98234805b 0x440168603005e 0x2942016c0270016) (w 0x20142fd81fd091e 0x180c1c984cf03d6 0x19dc303802d0bfe 0x44005801f0046))) (q (q (w 0x2c0178026803f 0xac01340238022 0x17cc2ff801f0046 0xbdc35540118022) (w 0x17841f38048803f 0x1a2c35580c700be 0x92011c31b099a 0x2b1c071816d036a)) (q (w 0xfc022807d0012 0x80404b80910072 0xefc02c4027818e 0x87422188110a2a) (w 0x1334013808b004a 0xb60118201022a 0xb407a84f9001d 0xb6011800b099e)))))) (q (q (q (q (q (w 0xb434a8675004d 0x9a011c0110046 0x19e401080110caa 0x1ee4011c00b0046) (w 0x8240148b2a804f 0x44424d8b1d05d6 0xa6c0c281c108ce 0x1a1c01d852d0cf6)) (q (w 0x80401384cb0caa 0x5dc0088023003e 0xca404680208047 0x2a6401240278016) (w 0xc340e5807100a6 0x1a5458285eb0402 0x84100801b004e 0x2c01180110652))) (q (q (w 0x1a2a013c9550047 0x1f7a00fc027003e 0x4a43a7810104b6 0xe9450a80e3049a) (w 0x46a013c04d0876 0x1dbc02682910086 0x1c1a014c0eb158e 0x484117808b0dee)) (q (w 0x1a243b789d70202 0x132401389550f0e 0x8c0268011099e 0x832013c01f0016) (w 0x8c005802712aa 0x119c3e685da804f 0xa6c0a28083034a 0xec33d80eb13ae)))) (q (q (q (w 0x7c013852d00a2 0x7e011804d0022 0x7c01189550d29 0x3a00fc01f04e2) (w 0x9e1fa817f023a 0x52016c20502e9 0x1a84075802d0102 0x11c41bc8269004e)) (q (w 0x2c010804d0522 0xa4403040158652 0x7240298070804f 0xc34541807d11be) (w 0x48401380c30bd6 0x5434a82b9099e 0x84011801b0022 0x56005801f0652))) (q (q (w 0x7e10b84330271 0x216a010c1770329 0x4540e9873f043e 0x90c33086550956) (w 0x8627580210482 0x37c24e83c3150d 0x58c0da891b0496 0x216c01281d3097a)) (q (w 0x87c21182b70116 0x88c110872d0e0a 0x45429982130b1a 0x196434586790402) (w 0x4423884cf0042 0x2c00a84eb09fa 0x20ec50b812a8043 0x3a40ae402389d6))))) (q (q (q (q (w 0xadc0e981dc804f 0x484382821f03e6 0x84c2c682210e5a 0xa4427584cf0116) (w 0x132c005804d0046 0x11c400a80370d16 0x5dc01b86790022 0xa1a010c0150042)) (q (w 0xf0c36f8b2b003a 0x7942ba80df03ae 0xadc0a581a103c2 0x84c38284eb0e5a) (w 0x8ec00c8024803b 0x171c3a840198402 0x15ec2d7836b0526 0x88400c867b0d1e))) (q (q (w 0x1ee432a867d0b1a 0x1cb4382814b056e 0x4423881770426 0x841c9801509d6) (w 0x275c11680288033 0x1c1415b822101be 0x8c109872d0b1a 0x64148804d048e)) (q (w 0x54275801108e2 0x744b986588033 0x2c140d081350162 0x11c427582130216) (w 0x1634110801c8043 0xdc44a340238216 0x8c07a89091262 0x2c23884cf0042)))) (q (q (q (w 0x8414880228043 0x5400884710032 0x1ed44078a24802b 0x15fc07b81bd0772) (w 0x15d42b889bb0aca 0xcc1118a248033 0x75c03c80188043 0x5dc03180090416)) (q (w 0xfc0208091160a 0x840638097008a 0x26ec1b8885e8013 0x13341f1831b0686) (w 0x8fc12180f50caa 0x1f401f80210012 0x31c04880970082 0x260058177099e))) (q (q (w 0x443182a11099 0x159436f8093010a 0x4402f85dc8003 0x6610482e505c6) (w 0x151c0008003000a 0x2c1400885790aea 0x641184001802a 0x2458280330446)) (q (w 0x400a801108e2 0x44238800902ee 0x3b2000c0150a36 0x1b9c0068055064a) (w 0x33c537830d01ba 0x1a1c33c85db0a5a 0x11c40048b050002 0x53a000c0150022))))))) (q (q (q (q (q (q (w 0x216c40a81f3026e 0x1a542ee84cd0116 0xc0d682e48007 0x7840e98b050022) (w 0x19e401d82188007 0x8c410f80030d0e 0x410886b702ca 0x11c400a80090016)) (q (w 0x1ee432a40018022 0x11c400480010cb2 0x210a000c0150022 0x37c11f80070ad6) (w 0x4d40d0801d0aea 0x1c1409c82b7030e 0x11c40bb80010426 0x1a52000c0150022))) (q (q (w 0x25ac4b340038036 0x44a002c379018e 0x83c54c800f0eaa 0xc34038805300aa) (w 0xc00d85eb0396 0x206c0158b05000a 0xe005826101ae 0x4d40c781a11375)) (q (w 0x90c15a898307c6 0x98406b8003000e 0x2c00a80110002 0x3940b2881c8003) (w 0x148c27883808007 0x16943cc83dd05a6 0x195c51b822b045e 0xc3c3826504be)))) (q (q (q (w 0x134081829102ee 0x129c426400592aa 0x187a003c65703c2 0x28dc117858b0026) (w 0x1b43c380050e9e 0xc0bb8103000e 0x54148804d0126 0x30c13e40038002)) (q (w 0x206c1bc82970b3e 0x1c54156829d08e2 0x35c3a380a10522 0x54000800304c2) (w 0x107c00740018022 0x110c0a982bd096a 0x44100808b004a 0x7840e9885a8007))) (q (q (w 0x181a002c2130232 0x17f408a80050006 0xe00085f70002 0x1627589a3033d) (w 0x140b1809d0049 0x4e40a58221056e 0x17cc238858d0e0a 0x442fe82010bfe)) (q (w 0x433b86070426 0x36c1b140038006 0x1d641b8837506f6 0x17e402f85cf0e3e) (w 0x181c2ff85f30022 0x181c00881ad0002 0x1e00085f70002 0x220c2a9839710cd))))) (q (q (q (q (w 0x26275851106ca 0xadc00487b90bf1 0x84c009c7050e5a 0x17cc003818709d6) (w 0x42fb80030bfe 0x561dc80f0800f 0x17c2e780c90361 0x1c1088011035a)) (q (w 0xf6200cc0010bee 0x434098821b03b6 0x22c060885b03e6 0x17ec0e98239038e) (w 0x55c08c842302d2 0x181c2758139003e 0x58c10884cd0032 0x400885f7000e))) (q (q (w 0x61c00481ec800f 0x5bc310881b0e0a 0x17fc2f9821304c2 0xc0038001005e) (w 0x97438840098016 0x24130801989d6 0x1c0008003005e 0x1c01780730016)) (q (w 0x17fc2f9800b0006 0x13d446e40038002 0xfd41d2857302f2 0x17ea003c4430776) (w 0x22c46f80070dfe 0x442ac85cf05d2 0x2c00184cf0242 0x50411440078002)))) (q (q (q (w 0xa1445781608013 0xc2c28a805509ee 0x33400680fd0882 0x3ac04185cf05d2) (w 0x82440a80090bf6 0x442678393000e 0x1e00580030002 0xeec1fa828d0749)) (q (w 0x4429686c30a5a 0x17e2004c0030002 0x43038009000e 0x22c3bf81dc800f) (w 0x52c10f8221056e 0x84c168872d0e0a 0x4423884cf0242 0x132400185ff0be6))) (q (q (w 0x2c2fe800709d6 0x89c46b40078002 0x1452004c2a5001e 0x21442e784230152) (w 0x242fd80eb0106 0xf6c008808b006a 0x4840008003000e 0x2c00184cf0c0e)) (q (w 0x4a004c0010bee 0x17fc2f98213030e 0x17dc00484eb000e 0x46442d40078002) (w 0x107409381d30202 0x42fb80070012 0xadc00240078006 0x4e4382814b0442)))))) (q (q (q (w 0x74c197400585a2 0x140ab821f024e 0x84c09084eb05a2 0x4423884cf0bfa) (w 0x401785ff0be6 0x160058003000e 0x2617080270af1 0xb3c02581030aa5)) (q (w 0x352006c621046e 0x2400680eb09c6 0x206c0b786210b26 0x12c11b400984c2) (w 0x2400a82470032 0x98440d816f0c42 0xc003802f000a 0x11c400085f30bfe))) (w 0xb800b0022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h78 h79 h91 h96 h100 h106 h110 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u78 (R u74 Z492 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z498 74) 78) 106)
  have u66 := (R u106 (R u78 (R u74 Z503 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z504 74) 78) 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507701 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1470 u157 157),Z2684,(R Z3935 u76 76)⟩,⟨Z521,(R u36 Z1831 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4128⟩,⟨Z936,Z2045,Z3178,Z936⟩,⟨(R u85 Z1112 85),(R Z2404 u15 15),Z3560,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u63 (R u32 Z1557 32) 63),(R u101 (R u85 Z2746 85) 101),Z4010⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1894 101),(R u57 Z2924 57),Z4146⟩,⟨Z989,(R u106 Z2145 106),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z989⟩,⟨(R u85 Z1171 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u37 (R u1 Z1677 1) 37),Z2793,(R Z4037 u90 90)⟩,⟨Z777,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z777⟩,⟨Z1035,Z2218,Z3322,Z1035⟩,⟨Z1215,Z2551,Z3820,Z1215⟩⟩,⟨⟨(R u79 Z343 79),(R u36 Z1773 36),(R u63 Z2824 63),Z4089⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),(R Z3100 u122 122),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2317 101),Z3475,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3911,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,(R Z2696 u100 100),Z3982⟩,⟨(R u79 Z556 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2895,Z4133⟩,⟨(R Z960 u27 27),Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z960 u27 27)⟩,⟨(R u21 Z1131 21),(R u79 Z2415 79),Z3635,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1608 32),Z2766,Z4020⟩,⟨(R u78 Z705 78),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4151⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2170,Z3301,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1189,Z2470,Z3743,Z1189⟩⟩,⟨⟨(R u36 Z159 36),(R u101 (R u65 Z1703 65) 101),Z2797,(R Z4043 u90 90)⟩,⟨(R u32 Z797 32),(R u37 Z1961 37),(R u121 Z3039 121),(R u32 Z797 32)⟩,⟨Z1040,Z2222,Z3327,Z1040⟩,⟨Z1224,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854,Z1224⟩⟩,⟨⟨Z353,Z1783,Z2842,Z4093⟩,⟨Z897,Z2009,Z3105,Z897⟩,⟨(R u21 Z1080 21),(R Z2350 u42 42),Z3500,(R u21 Z1080 21)⟩,⟨(R u91 Z1369 91),Z2626,Z3915,(R u91 Z1369 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1511 32),Z2700,Z3991⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u37 Z1878 37),Z2903,Z4137⟩,⟨Z969,(R Z2059 u100 100),(R Z3206 u122 122),Z969⟩,⟨(R u21 Z1144 21),(R Z2429 u127 127),Z3649,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2770,Z4026⟩,⟨(R u79 Z764 79),(R u37 Z1908 37),(R u121 Z2937 121),Z4156⟩,⟨Z1017,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3312 u96 96) u127 127),Z1017⟩,⟨(R u32 Z1196 32),(R Z2484 u110 110),Z3752,(R u32 Z1196 32)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u36 Z1725 36),Z2803,(R Z4047 u90 90)⟩,⟨(R u79 Z812 79),(R u37 Z1972 37),Z3083,(R u79 Z812 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2261 106),Z3427,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1232 u96 96),(R Z2588 u122 122),Z3899,(R Z1232 u96 96)⟩⟩,⟨⟨Z403,Z1809,Z2859,Z4097⟩,⟨Z901,Z2019,(R u63 (R u57 Z3117 57) 63),Z901⟩,⟨(R u85 Z1103 85),Z2382,Z3517,(R u85 Z1103 85)⟩,⟨(R u91 Z1389 91),Z2645,(R (R Z3923 u76 76) u90 90),(R u91 Z1389 91)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1525 u14 14),(R u37 (R u21 Z2720 21) 37),Z4002⟩,⟨Z618,(R u101 Z1889 101),Z2909,Z4142⟩,⟨(R u91 Z979 91),(R u57 Z2080 57),(R u63 Z3225 63),(R u91 Z979 91)⟩,⟨(R u85 Z1159 85),Z2444,Z3666,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2778,Z4030⟩,⟨(R u79 Z773 79),(R u101 Z1932 101),(R u121 Z2941 121),Z4162⟩,⟨Z1026,Z2203,Z3317,Z1026⟩,⟨Z1201,(R u57 Z2490 57),Z3811,Z1201⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R Z1761 u66 66) u100 100),Z2813,Z4085⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1986 101),Z3096,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1064 85),(R u37 Z2281 37),Z3447,(R u85 Z1064 85)⟩,⟨(R Z1256 u27 27),(R Z2593 u122 122),Z3905,(R Z1256 u27 27)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1813 u100 100),Z2875,Z4124⟩,⟨Z922,(R u36 Z2028 36),(R u121 Z3150 121),Z922⟩,⟨(R u85 Z1107 85),(R u63 Z2388 63),Z3524,(R u85 Z1107 85)⟩,⟨(R u91 Z1393 91),Z2677,(R Z3931 u76 76),(R u91 Z1393 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1475 85),Z2686,(R Z3936 u76 76)⟩,⟨(R (R Z533 u15 15) u27 27),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2887,Z4129⟩,⟨Z943,Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190),Z943⟩,⟨Z1128,Z2409,Z3602,Z1128⟩⟩,⟨⟨(R u1 Z104 1),(R u63 (R u32 Z1562 32) 63),Z2753,Z4012⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1895 101),(R u57 Z2925 57),Z4148⟩,⟨Z992,(R u106 (R u74 Z2147 74) 106),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z992⟩,⟨Z1180,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691,Z1180⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1678 1) 37),Z2794,(R Z4040 u90 90)⟩,⟨(R u32 Z794 32),(R Z1957 u110 110),(R u121 Z3027 121),(R u32 Z794 32)⟩,⟨Z1036,Z2219,Z3323,Z1036⟩,⟨Z1218,Z2560,Z3821,Z1218⟩⟩,⟨⟨(R u79 Z344 79),(R u36 Z1774 36),Z2829,Z4090⟩,⟨Z883,(R u101 Z1997 101),(R Z3101 u122 122),Z883⟩,⟨Z1076,(R Z2325 u110 110),Z3488,Z1076⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3912,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1501 32),(R Z2697 u100 100),(R Z3983 u90 90)⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2897,Z4134⟩,⟨(R Z962 u27 27),Z2053,Z3186,(R Z962 u27 27)⟩,⟨(R u21 Z1133 21),(R u79 Z2417 79),Z3639,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1609 32),Z2767,Z4021⟩,⟨(R u78 (R u74 Z709 74) 78),Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4152⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2181,Z3302,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1191 32),Z2478,Z3746,(R u32 Z1191 32)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 (R u65 Z1704 65) 101),Z2798,(R Z4044 u90 90)⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1969 37),(R u121 (R u91 Z3040 91) 121),(R (R Z799 u14 14) u15 15)⟩,⟨Z1041,(R u106 Z2250 106),Z3328,Z1041⟩,⟨Z1227,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866,Z1227⟩⟩,⟨⟨Z400,Z1785,Z2851,Z4094⟩,⟨Z898,Z2011,(R u63 (R u57 Z3106 57) 63),Z898⟩,⟨(R u21 Z1081 21),(R (R Z2351 u14 14) u42 42),Z3501,(R u21 Z1081 21)⟩,⟨(R u91 Z1370 91),Z2641,Z3916,(R u91 Z1370 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1513 32),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u37 Z1879 37),Z2906,Z4138⟩,⟨(R u91 Z970 91),(R Z2060 u100 100),(R (R Z3207 u110 110) u122 122),(R u91 Z970 91)⟩,⟨(R Z1154 u151 151),Z2435,Z3661,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2771,Z4027⟩,⟨(R u79 Z766 79),(R u37 Z1910 37),(R u121 Z2938 121),Z4157⟩,⟨Z1021,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3313 u96 96) u127 127),Z1021⟩,⟨(R u32 Z1197 32),(R Z2485 u110 110),Z3755,(R u32 Z1197 32)⟩⟩,⟨⟨(R u78 Z287 78),(R u36 Z1728 36),Z2806,(R Z4048 u90 90)⟩,⟨(R u78 Z818 78),(R u37 Z1974 37),Z3085,(R u78 Z818 78)⟩,⟨(R u85 Z1060 85),(R (R Z2274 u76 76) u100 100),Z3428,(R u85 Z1060 85)⟩,⟨Z1235,(R Z2589 u122 122),Z3900,Z1235⟩⟩,⟨⟨Z404,Z1810,Z2862,Z4098⟩,⟨Z903,(R u36 Z2022 36),(R u63 (R u57 Z3118 57) 63),Z903⟩,⟨(R u85 Z1104 85),Z2383,Z3519,(R u85 Z1104 85)⟩,⟨(R u91 Z1390 91),Z2646,(R Z3926 u76 76),(R u91 Z1390 91)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u78 Z1536 78),(R u101 (R u85 Z2736 85) 101),Z4004⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1890 101),Z2910,Z4143⟩,⟨(R u91 Z980 91),(R u121 (R u106 Z2093 106) 121),(R u63 Z3226 63),(R u91 Z980 91)⟩,⟨(R u85 Z1167 85),Z2450,Z3668,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1659,Z2790,Z4031⟩,⟨(R u79 Z774 79),(R u101 Z1934 101),(R u121 Z2942 121),Z4163⟩,⟨Z1029,Z2205,Z3318,Z1029⟩,⟨(R u32 Z1202 32),(R u121 Z2516 121),Z3813,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z331 79),Z1765,(R u63 Z2814 63),Z4086⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3097,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1065 85),(R u37 Z2284 37),Z3470,(R u85 Z1065 85)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2594,Z3908,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R Z1814 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4125⟩,⟨(R (R Z930 u66 66) u90 90),(R u36 Z2029 36),(R Z3155 u127 127),(R (R Z930 u66 66) u90 90)⟩,⟨(R u85 Z1108 85),(R u63 Z2390 63),Z3525,(R u85 Z1108 85)⟩,⟨(R u91 Z1429 91),Z2678,(R Z3932 u76 76),(R u91 Z1429 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1488 85),Z2688,(R Z3937 u76 76)⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2889,Z4130⟩,⟨Z946,Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),Z946⟩,⟨Z1129,(R u79 Z2412 79),Z3613,Z1129⟩⟩,⟨⟨(R u65 Z115 65),(R u91 (R u79 Z1591 79) 91),Z2764,Z4014⟩,⟨(R u78 (R u74 Z698 74) 78),(R u101 Z1896 101),(R u57 Z2926 57),Z4149⟩,⟨Z1001,(R u106 (R u74 Z2158 74) 106),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z1001⟩,⟨Z1182,Z2467,Z3694,Z1182⟩⟩,⟨⟨(R u36 Z156 36),(R u101 (R u65 Z1692 65) 101),Z2795,(R Z4041 u90 90)⟩,⟨Z795,(R u37 Z1959 37),(R u121 Z3028 121),Z795⟩,⟨Z1037,Z2220,Z3325,Z1037⟩,⟨Z1220,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823,Z1220⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1775 36),Z2838,Z4091⟩,⟨Z894,(R u101 Z1998 101),(R Z3102 u122 122),Z894⟩,⟨(R u21 Z1077 21),Z2332,Z3491,(R u21 Z1077 21)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3913,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1504 32),(R Z2698 u100 100),(R Z3984 u90 90)⟩,⟨(R u91 Z558 91),(R u37 Z1873 37),Z2900,Z4135⟩,⟨(R u91 Z967 91),Z2057,Z3199,(R u91 Z967 91)⟩,⟨(R u21 Z1140 21),(R u79 Z2421 79),Z3641,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1614 32),Z2768,Z4024⟩,⟨(R (R u78 Z721 78) u110 110),(R u37 Z1906 37),(R u121 Z2935 121),Z4154⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2183,Z3304,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1193 32),(R Z2482 u110 110),Z3747,(R u32 Z1193 32)⟩⟩,⟨⟨(R u36 Z161 36),Z1712,Z2799,(R Z4045 u90 90)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1970 37),(R u121 (R u91 Z3041 91) 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1044 21),(R u106 Z2252 106),Z3385,(R u21 Z1044 21)⟩,⟨(R Z1229 u96 96),Z2579,Z3868,(R Z1229 u96 96)⟩⟩,⟨⟨Z401,Z1791,(R Z2853 u127 127),Z4095⟩,⟨Z899,(R u36 Z2016 36),(R u57 Z3111 57),Z899⟩,⟨(R u21 Z1083 21),(R (R Z2354 u14 14) u42 42),Z3505,(R u21 Z1083 21)⟩,⟨(R u91 Z1375 91),Z2642,(R Z3921 u76 76),(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1515 32),(R u37 (R u21 Z2716 21) 37),Z3998⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1882 37),Z2907,Z4139⟩,⟨(R u91 Z971 91),Z2064,(R (R Z3209 u110 110) u122 122),(R u91 Z971 91)⟩,⟨(R u85 Z1156 85),Z2437,Z3663,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2776,Z4028⟩,⟨(R u79 Z771 79),(R u37 Z1911 37),(R u121 Z2939 121),Z4158⟩,⟨Z1022,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3314 u96 96) u127 127),Z1022⟩,⟨(R u32 Z1199 32),(R Z2487 u110 110),Z3756,(R u32 Z1199 32)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1737 u42 42),(R u63 Z2811 63),Z4083⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1983 u167 167),Z3088,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1061 85),Z2276,Z3443,(R u85 Z1061 85)⟩,⟨(R u57 Z1242 57),(R Z2591 u122 122),(R Z3901 u90 90),(R u57 Z1242 57)⟩⟩,⟨⟨Z405,Z1811,Z2863,Z4099⟩,⟨Z904,(R u36 Z2023 36),(R u121 Z3137 121),Z904⟩,⟨(R u85 Z1105 85),(R u63 Z2385 63),Z3521,(R u85 Z1105 85)⟩,⟨(R u91 Z1391 91),Z2674,(R Z3927 u76 76),(R u91 Z1391 91)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u78 Z1546 78),(R u101 (R u85 Z2742 85) 101),Z4007⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1891 101),Z2911,Z4144⟩,⟨(R u91 Z982 91),(R u121 (R u106 Z2096 106) 121),(R u63 Z3227 63),(R u91 Z982 91)⟩,⟨(R u85 Z1168 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670,(R u85 Z1168 85)⟩⟩,⟨⟨Z149,(R u37 (R u1 Z1666 1) 37),Z2791,Z4032⟩,⟨(R u79 Z775 79),(R u101 Z1937 101),(R u121 Z2943 121),Z4165⟩,⟨Z1030,Z2214,Z3319,Z1030⟩,⟨Z1205,Z2541,Z3816,Z1205⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1770 36),(R u63 Z2815 63),Z4087⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z3098,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1068 85),(R u37 Z2291 37),Z3472,(R u85 Z1068 85)⟩,⟨Z1293,Z2613,Z3909,Z1293⟩⟩,⟨⟨Z512,(R u36 Z1819 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩,⟨(R (R Z933 u66 66) u90 90),(R u36 Z2030 36),Z3158,(R (R Z933 u66 66) u90 90)⟩,⟨(R u85 Z1109 85),(R u63 Z2394 63),Z3545,(R u85 Z1109 85)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z2680,(R Z3933 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1496,Z2691,(R Z3938 u76 76)⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2894,Z4131⟩,⟨(R Z957 u27 27),Z2051,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z957 u27 27)⟩,⟨(R u21 Z1130 21),Z2413,Z3632,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 (R u79 Z1596 79) 91),Z2765,(R Z4017 u90 90)⟩,⟨(R u78 (R u74 Z703 74) 78),(R u101 Z1898 101),(R u57 Z2927 57),Z4150⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1187 32),Z2469,Z3742,(R u32 Z1187 32)⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1698 65) 101),Z2796,(R Z4042 u90 90)⟩,⟨(R u32 Z796 32),(R u37 Z1960 37),(R u121 (R u91 Z3029 91) 121),(R u32 Z796 32)⟩,⟨Z1038,Z2221,Z3326,Z1038⟩,⟨Z1221,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825,Z1221⟩⟩,⟨⟨(R Z349 u69 69),Z1782,Z2839,Z4092⟩,⟨Z896,(R u101 Z2000 101),(R Z3104 u122 122),Z896⟩,⟨(R u21 Z1078 21),Z2343,Z3496,(R u21 Z1078 21)⟩,⟨(R u91 Z1368 91),Z2623,Z3914,(R u91 Z1368 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1507,(R Z2699 u100 100),Z3989⟩,⟨Z570,(R u37 Z1874 37),Z2902,Z4136⟩,⟨Z968,(R Z2058 u100 100),(R (R Z3205 u110 110) u122 122),Z968⟩,⟨(R u21 Z1142 21),(R u79 Z2426 79),Z3645,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1620 32),Z2769,Z4025⟩,⟨(R u79 Z763 79),(R u37 Z1907 37),(R u121 Z2936 121),Z4155⟩,⟨Z1016,Z2188,Z3307,Z1016⟩,⟨Z1195,(R Z2483 u110 110),Z3749,Z1195⟩⟩,⟨⟨Z173,(R u36 Z1724 36),Z2802,(R Z4046 u90 90)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1971 37),Z3052,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1046 21),Z2255,Z3424,(R u21 Z1046 21)⟩,⟨(R Z1230 u96 96),Z2586,(R Z3895 u76 76),(R Z1230 u96 96)⟩⟩,⟨⟨Z402,Z1808,(R Z2856 u127 127),Z4096⟩,⟨Z900,(R u36 Z2017 36),(R u57 Z3112 57),Z900⟩,⟨(R u21 Z1085 21),(R (R Z2355 u14 14) u42 42),Z3506,(R u21 Z1085 21)⟩,⟨(R u91 Z1388 91),Z2644,(R Z3922 u76 76),(R u91 Z1388 91)⟩⟩⟩,⟨⟨⟨Z88,Z1518,(R u37 (R u21 Z2719 21) 37),Z4000⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z2908,Z4141⟩,⟨Z972,(R u57 Z2076 57),(R (R Z3210 u110 110) u122 122),Z972⟩,⟨(R u85 Z1157 85),Z2439,Z3665,(R u85 Z1157 85)⟩⟩,⟨⟨Z139,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2777,Z4029⟩,⟨(R u79 Z772 79),(R u37 Z1913 37),(R u121 Z2940 121),Z4159⟩,⟨Z1023,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u127 127),Z1023⟩,⟨(R u32 Z1200 32),Z2488,Z3810,(R u32 Z1200 32)⟩⟩,⟨⟨(R u78 Z293 78),(R u106 Z1755 106),Z2812,Z4084⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),Z3095,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3446,(R u85 Z1062 85)⟩,⟨(R u57 Z1245 57),(R Z2592 u122 122),Z3904,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1812 u100 100),Z2869,Z4100⟩,⟨Z906,Z2025,(R u121 Z3138 121),Z906⟩,⟨(R u85 Z1106 85),Z2387,Z3522,(R u85 Z1106 85)⟩,⟨(R u91 Z1392 91),Z2675,(R Z3930 u76 76),(R u91 Z1392 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1553,(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1892 101),(R u57 Z2923 57),Z4145⟩,⟨Z985,(R u121 Z2102 121),(R u63 Z3231 63),Z985⟩,⟨(R u85 Z1170 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 (R u1 Z1672 1) 37),Z2792,(R Z4036 u90 90)⟩,⟨(R u79 Z776 79),(R u101 Z1938 101),(R u121 Z2944 121),(R u79 Z776 79)⟩,⟨Z1033,Z2217,Z3321,Z1033⟩,⟨Z1214,Z2548,Z3817,Z1214⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1771 36),(R u63 Z2823 63),Z4088⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),(R Z3099 u122 122),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1069 85),(R Z2299 u173 173),Z3473,(R u85 Z1069 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z516,(R u36 Z1825 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4127⟩,⟨(R (R Z934 u66 66) u90 90),Z2035,Z3167,(R (R Z934 u66 66) u90 90)⟩,⟨(R u85 Z1111 85),(R u63 Z2399 63),Z3546,(R u85 Z1111 85)⟩,⟨(R u21 Z1449 21),Z2682,(R Z3934 u76 76),(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
