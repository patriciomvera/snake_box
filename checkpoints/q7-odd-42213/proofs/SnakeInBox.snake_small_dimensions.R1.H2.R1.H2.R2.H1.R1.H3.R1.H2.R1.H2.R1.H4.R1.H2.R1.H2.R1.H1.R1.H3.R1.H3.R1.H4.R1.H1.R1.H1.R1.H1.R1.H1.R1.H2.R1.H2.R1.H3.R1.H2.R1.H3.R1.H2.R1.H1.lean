import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2733669 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702695) (lf 15101305051) (lf 92369177608216)) (node (lf 13758472325) (lf 136901614297269) (lf 55531914428452) (lf 13758472325)) (node (lf 1269907) (lf 5839118407) (lf 2039929) (lf 1269907)) (node (lf 30239724216359) (lf 123709085573265) (lf 3178789) (lf 30239724216359))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 1576312652513886286) (lf 136350717116456)) (node (lf 1543675923) (lf 12685107355) (lf 131407143297191) (lf 1543675923)) (node (lf 10805764239) (lf 4698177544) (lf 68726792364093) (lf 10805764239)) (node (lf 127005338427527) (lf 14832836805) (lf 3178801) (lf 127005338427527))) (node (node (lf 13355901063) (lf 12550856883) (lf 1827031) (lf 125358687682646)) (node (lf 10256632912558071889926) (lf 16980091067) (lf 68726792429613) (lf 10256632912558071889926)) (node (lf 6509830169) (lf 7315628109) (lf 17248805055) (lf 6509830169)) (node (lf 8560118005452542083208) (lf 999917878962176198) (lf 3293515) (lf 8560118005452542083208))) (node (node (lf 84122371432583) (lf 1499191) (lf 9445746397716005191888) (lf 138555109113976)) (node (lf 7896026202252887867526) (lf 4228358177) (lf 16040714415) (lf 7896026202252887867526)) (node (lf 55528894275589) (lf 14027448519) (lf 3252619) (lf 55528894275589)) (node (lf 11879686309) (lf 6376104027) (lf 3244399) (lf 11879686309)))) (node (node (node (lf 1106053) (lf 11745419407) (lf 15101305037) (lf 123155503644696)) (node (lf 11745239183) (lf 101716973658265) (lf 130307497435301) (lf 11745239183)) (node (lf 12684894363) (lf 12027736550504854511622) (lf 140754200363192) (lf 12684894363)) (node (lf 56627600613383) (lf 123159329751184) (lf 3326245) (lf 56627600613383))) (node (node (lf 1543577607) (lf 97318457376912) (lf 15101321435) (lf 123157382692916)) (node (lf 29138736029701) (lf 16845856923) (lf 1071984270166769830) (lf 29138736029701)) (node (lf 10403111055) (lf 745551) (lf 68726725247036) (lf 10403111055)) (node (lf 1035927981531652230) (lf 14765670596) (lf 3350935) (lf 1035927981531652230))) (node (node (lf 13745036271623) (lf 32988906012708) (lf 53332690051105) (lf 126458870415456)) (node (lf 10268893319) (lf 16980091053) (lf 139104127590605) (lf 10268893319)) (node (lf 1843361) (lf 14832738501) (lf 140754267390142) (lf 1843361)) (node (lf 163831125229612) (lf 999917328870719638) (lf 3244381) (lf 163831125229612))) (node (node (lf 92918464454789) (lf 34088551858198) (lf 9445746397715736690848) (lf 92918464454789)) (node (lf 17593863946260) (lf 4026925088) (lf 1007667) (lf 17593863946260)) (node (lf 95119098552453) (lf 14966972615) (lf 3326211) (lf 95119098552453)) (node (lf 11611185293) (lf 8255168603) (lf 3187075) (lf 11611185293)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 16980386013) (lf 136349643374616)) (node (lf 13892968591) (lf 833265998702641304) (lf 1062975421309026468) (lf 13892968591)) (node (lf 14832607393) (lf 127008023044231) (lf 8389615707) (lf 14832607393)) (node (lf 10847144907794660253702) (lf 5839151123) (lf 3309863) (lf 10847144907794660253702))) (node (node (lf 4764917767) (lf 3959857203) (lf 15101321423) (lf 117659958689846)) (node (lf 1237015) (lf 8389107771) (lf 136904835915945) (lf 1237015)) (node (lf 855771900466610318) (lf 1794255) (lf 1153060609606910140) (lf 855771900466610318)) (node (lf 26940786647049) (lf 52232641372183) (lf 3342661) (lf 26940786647049))) (node (node (lf 22541666164741) (lf 101716973740197) (lf 53332622934048) (lf 1867876)) (node (lf 118209782161559) (lf 4228309039) (lf 138554371768492) (lf 118209782161559)) (node (lf 10805780625) (lf 15906480269) (lf 17249050849) (lf 10805780625)) (node (lf 12483674284) (lf 123709622509721) (lf 3211615) (lf 12483674284))) (node (node (lf 756688309946753156) (lf 101717107859607) (lf 15504023779) (lf 756688309946753156)) (node (lf 119309428007063) (lf 6778560517) (lf 67076786634802) (lf 119309428007063)) (node (lf 125905424130181) (lf 16040714383) (lf 3178773) (lf 125905424130181)) (node (lf 15906218125) (lf 9224371956933029675162) (lf 98965710602256) (lf 15906218125)))) (node (node (node (lf 2508919334607006007301) (lf 3288719377) (lf 16980353229) (lf 117659019165736)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 56631426072614) (lf 7674638256168252850316)) (node (lf 120958896783500) (lf 126458200121478) (lf 2056411) (lf 120958896783500)) (node (lf 100616656707719) (lf 14698602707) (lf 3244331) (lf 100616656707719))) (node (node (lf 13355786375) (lf 11289668611578937106450) (lf 14967070935) (lf 1490998)) (node (lf 47830433718279) (lf 8389107757) (lf 136355080093864) (lf 47830433718279)) (node (lf 999903581619536014) (lf 6241787981) (lf 17249034479) (lf 999903581619536014)) (node (lf 26391030824968) (lf 51682885550102) (lf 3162443) (lf 26391030824968))) (node (node (lf 1677860873) (lf 103366442524850) (lf 141302345490641) (lf 136354877866086)) (node (lf 12282159239) (lf 12819292335) (lf 201218077605934) (lf 12282159239)) (node (lf 55528894308389) (lf 6376005711) (lf 3162371) (lf 55528894308389)) (node (lf 7315267629) (lf 16711884953) (lf 3309933) (lf 7315267629))) (node (node (lf 112709673787525) (lf 855785096552431766) (lf 55531981545509) (lf 112709673787525)) (node (lf 972878685320454294) (lf 125907840311429) (lf 1859795) (lf 972878685320454294)) (node (lf 810742502202318980) (lf 53331750412305) (lf 3162391) (lf 810742502202318980)) (node (lf 7449485359) (lf 1567305453124927564) (lf 125353990062096) (lf 7449485359))))) (node (node (node (node (lf 155653) (lf 12819243183) (lf 16980353243) (lf 98966247473176)) (node (lf 13758734477) (lf 101717107875993) (lf 59380406452260) (lf 13758734477)) (node (lf 1532059) (lf 6912925767) (lf 141303956185273) (lf 1532059)) (node (lf 56628003282983) (lf 123709085556881) (lf 3195173) (lf 56628003282983))) (node (node (lf 13221798021) (lf 97318524493969) (lf 1576312102422495310) (lf 138549740404776)) (node (lf 12013723795) (lf 16845873339) (lf 1071984270166999238) (lf 12013723795)) (node (lf 12819112087) (lf 5369282568) (lf 68727664902236) (lf 12819112087)) (node (lf 127005875298439) (lf 120960776290500) (lf 3211569) (lf 127005875298439))) (node (node (lf 13356032135) (lf 12282388627) (lf 1827023) (lf 126458199326806)) (node (lf 10256777044238822162438) (lf 12685058221) (lf 68726792233005) (lf 10256777044238822162438)) (node (lf 6509830161) (lf 14027432133) (lf 16040845503) (lf 6509830161)) (node (lf 8560118009301034123400) (lf 999917878962176150) (lf 3342667) (lf 8560118009301034123400))) (node (node (lf 92918464454791) (lf 34638307680295) (lf 8302034753247350751392) (lf 92918464454791)) (node (lf 1253401) (lf 4161241136) (lf 131407076245678) (lf 1253401)) (node (lf 10773348923201055662084) (lf 14966989007) (lf 3260675) (lf 10773348923201055662084)) (node (lf 12685025453) (lf 6241869907) (lf 3285391) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 16980386013) (lf 125354526933016)) (node (lf 13892722831) (lf 136901614280873) (lf 1062977070778040516) (lf 13892722831)) (node (lf 14832378011) (lf 127008023109831) (lf 140754200232120) (lf 14832378011)) (node (lf 56628540203047) (lf 123159329734800) (lf 3162407) (lf 56628540203047))) (node (node (lf 2617319431) (lf 97318323159184) (lf 123710025162959) (lf 126455917625396)) (node (lf 1243006692703223812) (lf 9224227824150620029082) (lf 1071983720075411622) (lf 1243006692703223812)) (node (lf 12819062935) (lf 181425459019852) (lf 141304224522429) (lf 12819062935)) (node (lf 1384489) (lf 14765719748) (lf 3178821) (lf 1384489))) (node (node (lf 22541666164743) (lf 32988906012692) (lf 53332689952801) (lf 1835104)) (node (lf 12282175639) (lf 1135011022429913260) (lf 139104127590573) (lf 12282175639)) (node (lf 10805780625) (lf 15906480325) (lf 140753462083774) (lf 10805780625)) (node (lf 1433773) (lf 15101272279) (lf 3277149) (lf 1433773))) (node (node (lf 92919001325701) (lf 30239925518358) (lf 9445746396616225063072) (lf 92919001325701)) (node (lf 13745371906056) (lf 1613893) (lf 811091) (lf 13745371906056)) (node (lf 125905692598437) (lf 16040714439) (lf 3350935) (lf 125905692598437)) (node (lf 15906218149) (lf 16846135515) (lf 3219847) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 8781505959783715618958) (lf 16980353229) (lf 138548666662936)) (node (lf 6493974569610265067656) (lf 1116994424628740264) (lf 1892455) (lf 6493974569610265067656)) (node (lf 103364831690892) (lf 126458200178887) (lf 8389615675) (lf 103364831690892)) (node (lf 10847144912193109417990) (lf 1761491) (lf 3326247) (lf 10847144912193109417990))) (node (node (lf 4765048839) (lf 3557187603) (lf 15101321423) (lf 123157516910646)) (node (lf 30238247673875) (lf 68723570860085) (lf 136904835899561) (lf 30238247673875)) (node (lf 999887088542466190) (lf 14631420108) (lf 1153060609606779068) (lf 999887088542466190)) (node (lf 26391030841380) (lf 51682885648454) (lf 3162439) (lf 26391030841380))) (node (node (lf 1677795333) (lf 103915996995749) (lf 53332622835744) (lf 136354743648356)) (node (lf 12282159251) (lf 1432179320012849198) (lf 130307430383788) (lf 12282159251)) (node (lf 15100813465) (lf 8707854109071898083468) (lf 17249018081) (lf 15100813465)) (node (lf 1417261) (lf 136903762043033) (lf 3318163) (lf 1417261))) (node (node (lf 1207006484530069517) (lf 855785096552530086) (lf 15436906723) (lf 1207006484530069517)) (node (lf 119309428007049) (lf 1459221259950268420) (lf 2056419) (lf 119309428007049)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 3227925) (lf 99517413499013)) (node (lf 1433647) (lf 1810525) (lf 100065222246416) (lf 1433647)))) (node (node (node (lf 11074084997) (lf 3288703017) (lf 1826911) (lf 123156577386536)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 60480052314150) (lf 7674638256168252850312)) (node (lf 120958896832652) (lf 4765294601) (lf 2056379) (lf 120958896832652)) (node (lf 127005875314855) (lf 14430134419) (lf 3260715) (lf 127005875314855))) (node (node (lf 11208351879) (lf 12282405043) (lf 1827035) (lf 136351656640566)) (node (lf 47832447000599) (lf 68723570810925) (lf 136355080077480) (lf 47832447000599)) (node (lf 999903581216882830) (lf 7315529805) (lf 17249034463) (lf 999903581216882830)) (node (lf 6789194545579406164104) (lf 122610110881991) (lf 3195211) (lf 6789194545579406164104))) (node (node (lf 2751602697) (lf 101167217918116) (lf 141302345490593) (lf 138553901154406)) (node (lf 14429642887) (lf 12819292335) (lf 16040911055) (lf 14429642887)) (node (lf 55528088969221) (lf 7449747535) (lf 3187075) (lf 55528088969221)) (node (lf 4094009381) (lf 136904298930329) (lf 3342701) (lf 4094009381))) (node (node (lf 11611021453) (lf 855784546461073558) (lf 59930162274341) (lf 11611021453)) (node (lf 7969822190145161576584) (lf 15369543813) (lf 1859763) (lf 7969822190145161576584)) (node (lf 1026915284316102788) (lf 6510223437) (lf 3211543) (lf 1026915284316102788)) (node (lf 4228243495) (lf 1567320846287716428) (lf 126453501706256) (lf 4228243495))))) (node (node (node (node (lf 155655) (lf 16040468655) (lf 1810651) (lf 100065759117336)) (node (lf 918828891648401540) (lf 136901614297257) (lf 130307766132933) (lf 918828891648401540)) (node (lf 1794203) (lf 5839052807) (lf 141303956054201) (lf 1794203)) (node (lf 30239321546759) (lf 123159329751244) (lf 3227941) (lf 30239321546759))) (node (node (lf 882795696314450053) (lf 97318390276241) (lf 123710025195735) (lf 100067638165556)) (node (lf 945853788618670227) (lf 16845889723) (lf 1071984270166999206) (lf 945853788618670227)) (node (lf 14966595735) (lf 5369266184) (lf 68727664902204) (lf 14966595735)) (node (lf 819750800968704134) (lf 14765719762) (lf 3227955) (lf 819750800968704134))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 1843297) (lf 1753174)) (node (lf 10268893331) (lf 139100905971885) (lf 1639370194458083372) (lf 10268893331)) (node (lf 1319065) (lf 14832771277) (lf 140754267521246) (lf 1319065)) (node (lf 8560118009301034107016) (lf 972895731106496662) (lf 3178845) (lf 8560118009301034107016))) (node (node (lf 92919001325703) (lf 34638307581975) (lf 9445746397716005191840) (lf 92919001325703)) (node (lf 13745439023113) (lf 4161241120) (lf 1007715) (lf 13745439023113)) (node (lf 10773348927599370608644) (lf 16040730831) (lf 3293443) (lf 10773348927599370608644)) (node (lf 15906250925) (lf 8255152219) (lf 3342703) (lf 15906250925)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 1843421) (lf 126454038577176)) (node (lf 11745222791) (lf 136901614280857) (lf 1062977070778040484) (lf 11745222791)) (node (lf 12684845197) (lf 118211393151111) (lf 136904768684216) (lf 12684845197)) (node (lf 56628540137479) (lf 1728595) (lf 3211559) (lf 56628540137479))) (node (node (lf 4764803079) (lf 1466419) (lf 15101321431) (lf 1474612)) (node (lf 1243022086067363858) (lf 1548349) (lf 136904835916005) (lf 1243022086067363858)) (node (lf 14966546583) (lf 1695949) (lf 139104127525053) (lf 14966546583)) (node (lf 26940786663461) (lf 1761367) (lf 3227973) (lf 26940786663461))) (node (node (lf 1677795335) (lf 29140413874196) (lf 53332555735073) (lf 136354475212896)) (node (lf 14429659287) (lf 1564735) (lf 130307497500845) (lf 14429659287)) (node (lf 15100813465) (lf 13758931085) (lf 137454927200446) (lf 15100813465)) (node (lf 1532077) (lf 16711885015) (lf 3293533) (lf 1532077))) (node (node (lf 92919001391241) (lf 34088551759894) (lf 1859683) (lf 92919001391241)) (node (lf 17593863946248) (lf 6778626117) (lf 811059) (lf 17593863946248)) (node (lf 99517145063557) (lf 13893165199) (lf 3211529) (lf 99517145063557)) (node (lf 12684992653) (lf 14967070875) (lf 83572547584016) (lf 12684992653)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 1810637) (lf 98967321215016)) (node (lf 7674566190327676371080) (lf 1116994424628641944) (lf 60480052543558) (lf 7674566190327676371080)) (node (lf 120957017735308) (lf 117661570228358) (lf 2072827) (lf 120957017735308)) (node (lf 100617059377319) (lf 1794259) (lf 3162411) (lf 100617059377319))) (node (node (lf 10134560903) (lf 3959873587) (lf 1843423) (lf 125356540198966)) (node (lf 47830433718291) (lf 4094074925) (lf 136355080093924) (lf 47830433718291)) (node (lf 999903581619568790) (lf 1679437) (lf 1139548160517701820) (lf 999903581619568790)) (node (lf 22542538801160) (lf 51682885648406) (lf 3227975) (lf 22542538801160))) (node (node (lf 2751537157) (lf 103916265447589) (lf 53332488618016) (lf 138553766936676)) (node (lf 14429642899) (lf 12819325111) (lf 138554371571884) (lf 14429642899)) (node (lf 1351717) (lf 1695823) (lf 141304224751841) (lf 1351717)) (node (lf 3288703013) (lf 16711950553) (lf 3178861) (lf 3288703013))) (node (node (lf 9731940485) (lf 855785096552530070) (lf 1876069) (lf 9731940485)) (node (lf 828750302635278472) (lf 15369609413) (lf 2056403) (lf 828750302635278472)) (node (lf 125906229502117) (lf 1712209) (lf 3293461) (lf 125906229502117)) (node (lf 3288719399) (lf 68725987057755) (lf 117657408552976) (lf 3288719399)))) (node (node (node (lf 13221568645) (lf 3288702993) (lf 53332690034775) (lf 126455112319016)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 131407277777095) (lf 7674638256168252833928)) (node (lf 12819112091) (lf 5436399625) (lf 2072701) (lf 12819112091)) (node (lf 100617059360903) (lf 14698569875) (lf 3309867) (lf 100617059360903))) (node (node (lf 13355835527) (lf 12550840499) (lf 14967038159) (lf 138550679928886)) (node (lf 47832446984211) (lf 12685107381) (lf 1941613) (lf 47832446984211)) (node (lf 1318945) (lf 6241755205) (lf 17249034431) (lf 1318945)) (node (lf 8560118009301034123428) (lf 119311441649815) (lf 3244363) (lf 8560118009301034123428))) (node (node (lf 2751668233) (lf 103366241173668) (lf 141302345474209) (lf 2031736)) (node (lf 14429905047) (lf 1564855) (lf 16040911023) (lf 14429905047)) (node (lf 29140078338053) (lf 6375989319) (lf 3195139) (lf 29140078338053)) (node (lf 7315234853) (lf 1117015867454570648) (lf 3162479) (lf 7315234853))) (node (node (lf 13758505101) (lf 101717107974313) (lf 59380406698052) (lf 13758505101)) (node (lf 972878685320454280) (lf 125358017388676) (lf 1728691) (lf 972878685320454280)) (node (lf 1026919682631049348) (lf 53331750395921) (lf 3277079) (lf 1026919682631049348)) (node (lf 7449468967) (lf 15101305051) (lf 1179664) (lf 7449468967))))) (node (node (node (node (lf 141838207991812) (lf 12819226791) (lf 16980353243) (lf 117657945423896)) (node (lf 9731956871) (lf 136901614297241) (lf 128108474179749) (lf 9731956871)) (node (lf 14698111123) (lf 56630687883271) (lf 140754200363224) (lf 14698111123)) (node (lf 56628540153895) (lf 114912791199888) (lf 3309861) (lf 56628540153895))) (node (node (lf 1105927) (lf 97318457409704) (lf 15101321435) (lf 117659824472116)) (node (lf 29138736029715) (lf 12550824091) (lf 1044962122311188646) (lf 29138736029715)) (node (lf 14966595727) (lf 647245) (lf 68727664771132) (lf 14966595727)) (node (lf 1035923583082487942) (lf 14497235140) (lf 3277119) (lf 1035923583082487942))) (node (node (lf 1122313) (lf 1482805) (lf 53332690051153) (lf 136353804124246)) (node (lf 100615582834835) (lf 16980091061) (lf 1639378441399271468) (lf 100615582834835)) (node (lf 1319057) (lf 15906513101) (lf 140754267521214) (lf 1319057)) (node (lf 483373) (lf 999917878962077846) (lf 3195229) (lf 483373))) (node (node (lf 84122371432581) (lf 34088551858214) (lf 9445746397716005126304) (lf 84122371432581)) (node (lf 18143619751945) (lf 4161142816) (lf 1007699) (lf 18143619751945)) (node (lf 99517413531813) (lf 14027448463) (lf 3318163) (lf 99517413531813)) (node (lf 12684992677) (lf 6376087635) (lf 3252619) (lf 12684992677)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 15101305037) (lf 1245208)) (node (lf 13892706439) (lf 136901614182553) (lf 1044961022799544484) (lf 13892706439)) (node (lf 14832607387) (lf 127007486173319) (lf 2056315) (lf 14832607387)) (node (lf 10846928735012546469894) (lf 6107619411) (lf 3227943) (lf 10846928735012546469894))) (node (node (lf 2617434119) (lf 3691421747) (lf 15101321431) (lf 136351522422836)) (node (lf 1243022085866012676) (lf 4094124085) (lf 128108608659625) (lf 1243022085866012676)) (node (lf 12819030159) (lf 1794253) (lf 1153060609606910172) (lf 12819030159)) (node (lf 22542605918217) (lf 52232641470535) (lf 3293509) (lf 22542605918217))) (node (node (lf 2751537159) (lf 32988905898004) (lf 53332622934096) (lf 138553498501216)) (node (lf 100615582834823) (lf 4228341815) (lf 139104127393965) (lf 100615582834823)) (node (lf 15100813457) (lf 15906611405) (lf 17249050873) (lf 15100813457)) (node (lf 1532079) (lf 14564384921) (lf 3342685) (lf 1532079))) (node (node (lf 756688309946753158) (lf 105015777091751) (lf 6913040483) (lf 756688309946753158)) (node (lf 17593863929864) (lf 5167947781) (lf 679987) (lf 17593863929864)) (node (lf 125906229469349) (lf 16040845519) (lf 3293453) (lf 125906229469349)) (node (lf 15906349229) (lf 16846119067) (lf 92368640737296) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 3288719401) (lf 2072797) (lf 100066832859176)) (node (lf 7674638247921714299016) (lf 1116994424494424216) (lf 60480052543526) (lf 7674638247921714299016)) (node (lf 120958896832666) (lf 126457663250566) (lf 16980599003) (lf 120958896832666)) (node (lf 127005338443943) (lf 1728659) (lf 3195179) (lf 127005338443943))) (node (node (lf 11208302727) (lf 3691405331) (lf 14967070935) (lf 126456051843126)) (node (lf 30238247673863) (lf 8389107765) (lf 128108541542568) (lf 30238247673863)) (node (lf 999903581619568782) (lf 5436448837) (lf 1153060608667254972) (lf 999903581619568782)) (node (lf 26391030841352) (lf 47834259308566) (lf 3293511) (lf 26391030841352))) (node (node (lf 22541666230281) (lf 846777897163571364) (lf 141302345490653) (lf 1884262)) (node (lf 118209782145171) (lf 1564859) (lf 1957999) (lf 118209782145171)) (node (lf 29140078370853) (lf 5436465223) (lf 141304157634784) (lf 29140078370853)) (node (lf 4094042157) (lf 15101272217) (lf 3244397) (lf 4094042157))) (node (node (lf 95117487743109) (lf 828762948696850582) (lf 59930162520101) (lf 95117487743109)) (node (lf 972865490711134344) (lf 13758931077) (lf 2056371) (lf 972865490711134344)) (node (lf 125906229436549) (lf 6510223439) (lf 3326229) (lf 125906229436549)) (node (lf 4228259887) (lf 68725987057741) (lf 123154966773776) (lf 4228259887)))) (node (node (node (lf 11074117765) (lf 3288670225) (lf 53332690001999) (lf 1376296)) (node (lf 1204243) (lf 12819341499) (lf 128108608413863) (lf 1204243)) (node (lf 14966595739) (lf 5369282628) (lf 68727732019293) (lf 14966595739)) (node (lf 127005875364007) (lf 14832787653) (lf 3326251) (lf 127005875364007))) (node (node (lf 11208417415) (lf 12148170899) (lf 14967038159) (lf 123159664394326)) (node (lf 47832446984199) (lf 139100906021045) (lf 68726792429645) (lf 47832446984199)) (node (lf 2214797329) (lf 7315497029) (lf 17248936127) (lf 2214797329)) (node (lf 8560081976655523119240) (lf 122609976533143) (lf 3260747) (lf 8560081976655523119240))) (node (node (lf 79790579942186610048679940) (lf 103366442524836) (lf 141302345441489) (lf 2064508)) (node (lf 118209782145159) (lf 1564847) (lf 131407143362735) (lf 118209782145159)) (node (lf 55528894341157) (lf 7449862223) (lf 3227907) (lf 55528894341157)) (node (lf 7315365933) (lf 1794139) (lf 3211631) (lf 7315365933))) (node (node (lf 11610988677) (lf 101717107974297) (lf 59380406698020) (lf 11610988677)) (node (lf 1269787) (lf 1630279) (lf 137454121795762) (lf 1269787)) (node (lf 1368103) (lf 6510223377) (lf 3293463) (lf 1368103)) (node (lf 7449600047) (lf 139103322218715) (lf 136349106503696) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14d2331c3030765 0xb0c12f4665882e 0x8ec13a466782e6 0x19ae0b6825e8cd3) (w 0x9aa21ec43d0781 0xee2336c49909da 0x13ec252466f8606 0x5bc0b384d28ce3)) (q (w 0x19ce27e834b04ba 0x3b233ac4f50a89 0x10a4199467780b2 0x13bc1da46798866) (w 0x19f627a83a48cf7 0x8bc134467f8a5e 0x1a0e28a852e8d03 0x32342c0cd0785))) (q (q (w 0x1a2606286878192 0x1252345c54f0d05 0x17ac2dd468d88de 0x1a4628a85328d1f) (w 0x141a349c14d01ed 0xb7413c46958a9e 0x1a6616e82748d2f 0x14c234dc42f0785)) (q (w 0x15ec06045318a2a 0x4c60a281308183 0x4ca2bdc14501e9 0xd4429a469d828a) (w 0x1a86117824c8d3f 0x17022b3c5670afd 0x724195859d0ba6 0x1a8e11f82588aff)))) (q (q (q (w 0x167e0e4856b0b3d 0x9e2352c3930749 0x13b424046a78332 0x1aae16385328d53) (w 0xe92342c4410d09 0x105419946ad882e 0x742358c4050d5f 0x145435546b383c2)) (q (w 0xb1c12c46ab882e 0xb5616a81d08d6b 0x14da35bc54f0a11 0x16740e446b9897a) (w 0x1aee1a483328b3b 0x41e1ce810707e1 0x93a1cec6b10749 0xe4c1ce46bd82b2))) (q (q (w 0x92a360c3150d7f 0xe4c1e146c3845e 0x1b1e0ac82488d8b 0x149a364c14305d1) (w 0xb3413346cb89d2 0x1a3c2ef46cd8a9a 0x10c36046cf8656 0x1b46175831e8d83)) (q (w 0x99a369c14308a5 0x14542a246d5845e 0x1b6602d85ec8daf 0x1c2cc85e70abd) (w 0x123c0f584d48db7 0xb140e846dd8916 0x13f429583a8858b 0xb12295c25b04be))))) (q (q (q (q (w 0x14f413a42c5857e 0x1b7e15b85248a7b 0x32370c2fb0db9 0x8bc12446e381a6) (w 0x1b9e11d825a8dcb 0x101e082840707e1 0xb0616082c903a1 0x15a2374c1590901)) (q (w 0x8fc05245698ad6 0x1bae12084fe8ad7 0x9b2376c24103a1 0xeec28346ef8176) (w 0xf3428343bb8a96 0x1bce15b82e48de3 0x69414581410c4e 0x152c166820704de))) (q (q (w 0x1bc4284831506d2 0x1bbc31246278086 0x69414581410de6 0x152c166820704de) (w 0x10c0bf831506d2 0x12842848627075a 0x5043794625893e 0x1896312860e8c4f)) (q (w 0xba2377c51b03a1 0x1bde0a086f5856e 0x9aa37cc0bb0771 0x2c407646fb845e) (w 0x1a37fc2750dfb 0x4d22afc5610abe 0x17419045618206 0x1c0e05880e88e03)))) (q (q (q (w 0x1c160cf86ed04e9 0x74212bc23b04ad 0x1b6c0e44707832e 0x1c2614086e68db7) (w 0x722385c37f08a9 0x13b413345998b32 0x1c3e272847c8e1b 0x7422dec5bd0655)) (q (w 0x187a388c2c3057a 0x153c32f471380ba 0xfc608283f08e2b 0x96238bc5190876) (w 0x504229471983ce 0x1c7603a811a8e37 0x123238fc2810cd1 0x156400347218996))) (q (q (w 0x1c4412c45598ab6 0x1c8e11d82810ab7 0x3b2392c0bb076d 0x14542a34727816e) (w 0x1cae05480ee8e53 0xf3418a83690dad 0x127c28384a10086 0x13bc135472d8a9e)) (q (w 0x1cc605d872f876e 0xeda399c2fb091d 0x1cc4322473589de 0x1cde307817f05fe) (w 0x153239cc05d01d9 0x10c18a473b85ba 0x1cfe08081168e7b 0x2623a0c2cd05c9)))))) (q (q (q (q (q (w 0x1b2c125409980f6 0x1cf41e686c08e87 0x1b0418587368d83 0xdfc36947378c72) (w 0x1d1617d83aa8da7 0x1b023a3c05d01dd 0x13dc29e47498616 0x1c4e38980ec8a7b)) (q (w 0x4e23a5c0b10282 0x9bc1d2813b0216 0xdb43a5853d0a0a 0x66c27a853b0e7a) (w 0x1cec3a4860f0e6e 0x14ee39b83690942 0x14f61cb824309fd 0x197a39bc1010149))) (q (q (w 0x1b04396853b0c4a 0x26c03e83848a77 0x252312c1510126 0xf6428646c180ce) (w 0x1cb239ec2870e5b 0xe5c3564749851e 0x1d3608281168e97 0x13fa3a7c1450271)) (q (w 0xba2153c2a9054e 0x1a3c2e842a9843e 0x1b02211c4230656 0xa84165468f80ea) (w 0x1d3c058872e8543 0xa3c0d28209040e 0x14ec02182ff02fe 0x14ec24f872d04c2)))) (q (q (q (w 0x14ec24f872c8597 0x1b0414386388d83 0xb2e322853b0596 0xb2c360c3690629) (w 0xf4c35f42cb8086 0xb2e165830b0a76 0x18b21e9c28d0a19 0x1b042a5453b851a)) (q (w 0xa3c0d243bb8776 0xeec1038509050e 0x1cc431f46bf8086 0xbfc1ea86090c66) (w 0x127c165817f0a0e 0xeea360c49f0de2 0x127c02186c104de 0x1afc24f85090942))) (q (q (w 0x141a137c49f0942 0xd2c24643bb87aa 0x1b061ed83d28d7f 0xf4a378c2eb0755) (w 0xb2c325472f87b2 0x192a137c26f0aa6 0xe4c1d347518aa6 0xa1c06582748ea7)) (q (w 0x1d5e276847e8eab 0xf342864759849a 0xedc27584948eb7 0x1d7e04881368ebb) (w 0x129a04dc0890135 0x1d8e256876188e2 0x7423b2c07b0235 0x10ac1e0476789ba))))) (q (q (q (q (w 0x1dae21a85488ed3 0x9da3b6c46f092d 0x46a021c0410086 0x13ac24c476f83d2) (w 0x1dce23884a48ee3 0x12aa3bac1870935 0x741d3477785fe 0x1dee04482128ef3)) (q (w 0xeda3bec19f04e5 0x40c155477f8ee2 0x1e061e586c48557 0x19123c1c103022d) (w 0x80c35947858606 0x1ace01c84a68407 0x1e1e25584f30a8d 0x1a3c4c4fb04b5))) (q (q (w 0x16c19245698ad2 0x1e36181849a8f17 0xb523c7c0890271 0x5dc12d42d585b6) (w 0x1e4e10582728f23 0x17f238cc71904b5 0x117407e4795843e 0x1e6616a86688f2f)) (q (w 0x12623cdc01f0235 0x1e7e181879d88de 0x9ca3d0c1e1044d 0x32c07c47a3807e) (w 0x8ec06586988f4b 0x74416b85488f4f 0x7a40bd47a98dde 0x9fc3d347ab803e)))) (q (q (q (w 0x1a3e0a8868e8f4f 0x1a2b2c565000d 0x158c003455d8aba 0x158e2ca81c8800f) (w 0x7222cac5970391 0x169411c41c98b36 0x165e2dc832a8473 0xcaa2cdc5bb0655)) (q (w 0x170419545a58b7e 0xcae2e1832a8b73 0x162a2bcc5e90af1 0x17a42d9458b8bd2) (w 0x16ee2f485dc8b67 0x165a2b1c5e90ac5 0x17ac2c145978bd2 0x16fe2f585c68b07))) (q (q (w 0x16522aec5eb0ab9 0x17ac2cd45958bd6 0x15ce2f385728b37 0x163a2c2c5e70b09) (w 0x179c2d6458f8bce 0x16d62f385b48b5b 0x1a11cc5e70471 0x178c0e440078bc6)) (q (w 0x16962f185a48393 0x15d22b7c5d30add 0x174c2d745758ba6 0x16de2e985b68b5f) (w 0x15922e0c5d30b99 0x174c2dc45658ba6 0x16262d485888b73 0x15da2c9c5a90b25))))))) (q (q (q (q (q (q (w 0x1c1413c45778b52 0x170e276824c8b53 0x12422e3c1590eb1 0xfcc27c8529097a) (w 0x120a2e6c3ab074e 0x1aa412445d382b2 0x8c436d45dd82b2 0x6c0bd45e38466)) (q (w 0x322f3c25b0e32 0x129a2f4c0cf018e 0x7bc29945eb8336 0x13d43acc4d30e0b) (w 0x19fc1d283ab0696 0x18aa3d7c40b0f5b 0xc142af47b18606 0x1ece1da83b90722))) (q (q (w 0x1ed611d816d04b5 0x323acc7590a5d 0x1ee61d287b7872e 0xea23ddc4170a65) (w 0x2c41e247bd85d6 0x11fc27285228f7f 0x1f0e1e6850a8f83 0x60e0c181890db5)) (q (w 0x157a0c4c5150a91 0x13dc29a47c58166 0x1ec03e825d09a6 0x1db23e3c11b0f56) (w 0x8f415547c9830e 0x135c20d85448f97 0x56c11a86da8f9b 0x101a3e7c1b504ce)))) (q (q (q (w 0x101e28b84390732 0x8fc1cd80d50149 0x1c2be40a58202 0x9a23e8c0c30873) (w 0x1f5605987d3846e 0xcca23cc47909e1 0x13bc13447d7886e 0x165c2e283fa8fb3)) (q (w 0x1f760c384988fb7 0xcca3efc34f0a65 0x10fc3eb44038806 0x1f5e0c2826a887f) (w 0x3b23e2c0b70f89 0x8417e47bf8f7e 0x1f8608d83a9069a 0x323f1c5130a4d))) (q (q (w 0xa523f2c0d501b6 0x1f9e12f825d0476 0x12c076802f0369 0x1fae16e81888fd3) (w 0x7642cb85d5098d 0x1fbe00b84828fdb 0x2ba3f8c1d9098d 0x1dea3f9c5590ae2)) (q (w 0x5c077477b85b2 0x1fde17887f28feb 0x1fa4018847b0e01 0x131c2ea85790186) (w 0x3b407780a103b2 0xbc421c457980ba 0x2843f484830186 0x10e602e80ed01de))))) (q (q (q (q (w 0x8e614d82390b31 0x1f4401884790e01 0x1f9c15682e50472 0xfa421c815502b6) (w 0x85c10d842307ce 0x3bc07680a10af2 0x91c071805d06f6 0x156211cc3590356)) (q (w 0x1f24184870105e2 0x16cc2dd821709b2 0xd640ec84c70baa 0x3b405b80ef0142) (w 0x1fdc241429b80ba 0xb3c2ce43e78142 0x6b40ad87cf0aca 0xa6c10b821b07ce))) (q (q (w 0x3bc07680a1016e 0x91c11c805d06f6 0x8e60a0845508a2 0xa6e0fb81f504d9) (w 0x13041f3c1d70a51 0x10e615887e287d3 0x30c38087c90611 0x284057800105e2)) (q (w 0x11e602e80ef01da 0x12fc19b870f0a45 0x179426c84788af3 0x167c2ba85670b6e) (w 0x10e422a83590b3a 0x5041f48247042e 0x11de23b84f087d3 0x1f9a11cc3e90471)))) (q (q (q (w 0x50422843e982aa 0xc424c42398472 0x7e40fa876c88f3 0x16ee237847e8b6f) (w 0x1db61ae835f0929 0x1fd23e4c7f30e8d 0xbc23c47cf80a2 0x1fd6237847c88f3)) (q (w 0x120a3f7c15b0fdd 0x11f23fbc33d0682 0xe4c1d447f98682 0x1c043fec2eb0ff7) (w 0x1f44400c0310fff 0x3bc0ad80a107e6 0x8e40a081b101da 0x1fc42dd81928fa3))) (q (q (w 0x15a42ae85db0b1a 0x1740da80ef0142 0x85c39c87f70fd2 0x162c0c948038282) (w 0x12043f8846f0baa 0x1443e781b50906 0x1f443f487f71006 0x162e10b81410472)) (q (w 0xb943e8c2cf0b31 0x2dc2af825f055a 0x6c40ad80ed0166 0x200e10d821702aa) (w 0xfec19483090e01 0x17542ec85b30b82 0x6d424181870fe2 0x2cc3e480510f9e)))))) (q (q (q (q (q (w 0x200c3f487f70e72 0x38c2c58261052a 0x50411c81ab048e 0x16442b380c28653) (w 0x64e240846f0326 0x149223bc51f08ed 0x20043f9451f8e1e 0x50407680ef0142)) (q (w 0xfcc12381b102b6 0x159e05087f28363 0x6d22c5c0230019 0xc02887cf0326) (w 0xc2b387468007 0x1ce40a087e9048e 0x2cc3e440038282 0x99429082e48327))) (q (q (w 0x1443e781b50906 0x1fa400187390326 0x6c41238141042e 0x30a001c2390652) (w 0x5418481b5030e 0x2842b3857d0b6a 0x3bc2d285bd0062 0xc84226837701da)) (q (w 0x1fec175805d064a 0xfcc12383f707ea 0xb1c0a387e08063 0xfcc10f85f90726) (w 0x64e02587268187 0xc01880c30ca9 0xc843e782f28063 0xf2417f805d06f6)))) (q (q (q (w 0x2c439c40c38726 0x5943f485688363 0x3b407787cf0142 0x16c402e83210b12) (w 0x6c41e480c305fe 0x6d2061c393048e 0x5040614165802a 0x114422a841b0436)) (q (w 0xe00180310282 0x1522018c1d907cd 0x1440dc40c38aae 0xfa40dc41b182b6) (w 0xab402e81ab01c6 0xe001814105d2 0x8e62dc85d90989 0x1672001c0030c89))) (q (q (w 0x1f9a184c2170436 0x169c1694329858e 0xf9e1bd845485a7 0xb921f4c2d105cd) (w 0x1532226c2b1059e 0xe4c1e4452189e6 0x100e20c84028afb 0xbf22c4c2f10641)) (q (w 0x169e1d283a70692 0xf0a2d9c2eb0641 0x1741c983cd0dfa 0xfcc22845b58006) (w 0x1aec1d345c18746 0x85c1f44655874a 0x1aee1bb845287d3 0x17061c983cd0b81))))) (q (q (q (q (w 0xbac38082ff0f7d 0xc1c983cd0b82 0xe2da805d0836 0x1152298c54f0a61) (w 0x13dc12d437d86fa 0x2c417f83c88b6b 0x1c3e18883c48b83 0x44a001c1410005)) (q (w 0xba23d5c25d0f56 0x82c0d247bf8572 0x14c23e4c4a70946 0xe6c00645318fbe) (w 0x1c6e1bf871a8f9f 0x151a3efc07d0235 0xc32247e985be 0x1df616c877c8007))) (q (q (w 0x114a3f8c0870125 0xd761bb831f06ba 0xb9a400c04d01d9 0x12fc23e45b78b6e) (w 0xd2c17e447d85da 0x2016237876c9007 0x114a3fec7fd06b9 0x62c133476d8eda)) (q (w 0x634135480785a2 0x16642b287c51013 0xd5c24a480b8b3a 0x1db63b6880d86b6) (w 0x108a407c5df09b1 0x87417444238ffa 0x1ff621b83c0843b 0x1292408c4e70a4d)))) (q (q (q (w 0xc5a137c4a304de 0xc52409c49d06d6 0xefe0208369077e 0xeaa40ac5530a15) (w 0x106c1d9481788ba 0x121624287589033 0x1a6a409c8130a89 0x1aca066c3d1019a)) (q (w 0x19c07e43d1806e 0x206e033800c8d67 0x1840a580c901f5 0x8c243817a903b) (w 0x3e401a80fc903f 0xefe1df8786806b 0x1e1e12d871902f5 0x1292410c7710cc5))) (q (q (w 0x122a165c4a30596 0x24a411c4ad08e2 0x1e4a412c0890402 0x3640064793841e) (w 0x1d8a414c0d3104f 0x1e8c38f482b8346 0xfc0d347a38476 0x12b423882ca807f)) (q (w 0x2d405c8568905b 0x16f419587b3105f 0x20c618183228f67 0x2052352c3cb0d49) (w 0x8040d3481587aa 0x49409681149067 0xfd420e8450824b 0xae401882e8825b)))))))) (q (q (q (q (q (q (q (w 0x96411f858a8063 0x504074483584be 0x20d641a83a8906f 0x4e241cc3d70749) (w 0x5bc12f483b8122 0xf3c342483d8512 0xdd423146858726 0x21060238320907f)) (q (w 0x5e2421c4310a95 0xbec1d4484583d6 0x20ee219883a908f 0xf12424c4350a95) (w 0xe9a1e2c3c306d2 0x9221a4c3a50692 0xc2c21e484b856e 0x213e10f82e6909b))) (q (q (w 0x332428c4d70929 0x12b428340cd8726 0x215620483aa90a7 0xeea42bc5530a0d) (w 0x1041e148598aa6 0xd2c269485b8782 0xe4c1e6885a90bb 0x21861e6869490bf)) (q (w 0x1192431c0db0791 0x2ec13448658292 0x21a605d80ec90cf 0x173612481550b99) (w 0x3da186c30d0791 0x1a6a435c1450192 0xe9234dc3930796 0x7c426a486d872e)))) (q (q (q (w 0x21c6238848e90df 0x21ce1b183650a95 0xd1c1d184f50a5d 0x7bc26a48758686) (w 0x21e61cc885a90ef 0x21d243dc4b10a19 0xe5c2b54875868a 0x21fe18b83c090fb)) (q (w 0x9ea068c0d10d89 0x7f426c46c585ba 0x102c2a886829103 0x22160cd82769107) (w 0x96a443c14d01f1 0x7a40bc488982de 0x9f40b786e69117 0x1f2e16b87ca911b))) (q (q (w 0xf1c1e183110f9d 0xb3c05086da878f 0x1f3e133880704d6 0x125424c81fd031d) (w 0x224623885ea911f 0x224e27a85510ed5 0x9a244ac2d50e51 0x74244bc0bb0cf6)) (q (w 0x14bc0f7829f853e 0x32c13c48998a66 0x178e2f1824a9137 0x149a1ccc3990ff9) (w 0x133424847fd8576 0x22462578890913b 0x161405f87d702c5 0x227e2ce85990aca))))) (q (q (q (q (w 0x138a450c1dd0a51 0x922451c21106e2 0xeda450c2bb1142 0x229605f826b0066) (w 0x1ad613e823b0d69 0x1ed2453c2d904f1 0x67c3b947b584fa 0x22a627e825a8ee7)) (q (w 0x1362455c4f50791 0xdac18a46cf8d9e 0x1432457c4a5115b 0xab435c450d850a) (w 0x22c627a83a88d73 0x1eea459c2ad0491 0x88c04d47bb8a2a 0x22de1b1846a916b))) (q (q (w 0xaaa45cc33907f5 0x50417442ab8482 0x22f619f83249177 0x1e8a437c35110dd) (w 0xa2444447a38502 0x14c628a85309113 0x1be037800900e1 0x1c611481cb0455)) (q (w 0x8a61c5832d0711 0x14c2115c23f1111 0xce42bc43898a9e 0x14c623786e88717) (w 0x9322bcc05d0db1 0x154436b46d982c2 0x222614285088dd3 0x1e7a45fc18704d5)))) (q (q (q (w 0xa3428548c1830e 0xe4405a83b68a17 0x1c3424b48c38606 0xbf2386c1f903ee) (w 0x1252243c023090e 0x231e23788c58606 0xc7c3dec38d0f79 0x2ec07548c98766)) (q (w 0x1940cc81c09197 0x166c2e88420919b 0x234618183b6919f 0x8de05e823704d5) (w 0x1532254c4dd0951 0x1d9c25548d389ba 0x22de45b846491ab 0x1d7a46bc13f0439))) (q (q (w 0x7b414f475f85be 0x1a7408a8117041a 0xe0419941ed826a 0x15443f5420d8706) (w 0x1a7627c83a8853f 0x2366229833908a1 0x191a46dc3770afd 0x181a46ec611079e)) (q (w 0x237646e83cd07b2 0x64246fc3d90c1d 0x172a470c5650b22 0x161a2d2c8b90b4a) (w 0x63a471c1630aca 0xc7a0c7c5990b1e 0x46a472c3770602 0x93208fc119023e)))))) (q (q (q (q (q (w 0x6c0de48e782b2 0x7bc08d48e98386 0x17141fc41f183e2 0x5447148eb8b2e) (w 0x302471c2490496 0x72416940c18aba 0xb4e0af82488393 0x16f212bc27d04ad)) (q (w 0x1bb2476c41f083a 0x1bb613c8275032a 0x1dda477c27f0f21 0x8bc433477782fe) (w 0x23c601c831490cf 0x218a479c05d1195 0x61c13348638622 0x61c37d48f5845e))) (q (q (w 0x9d247cc0bb11ef 0x1c9201fc273007e 0x9247dc26b09de 0x124247ec07505f6) (w 0x2f41da48ff85f6 0x8ec13f825a9203 0x2ec3ec87249207 0xb4e15a82d28fb3)) (q (w 0x15fa44dc2831135 0x8ec139490585a2 0x242605888d0920f 0x242e15782b50b3d) (w 0x60e11882330305 0x2082486c14105cd 0x2fc3bf48218606 0x61c410477f860e)))) (q (q (q (w 0x223c2b28590921f 0x198c27588c48b23 0x244e27786629223 0x1fca48ac03d062d) (w 0xfd42274917802e 0x246e11882489233 0x103421783cb08c5 0x24762b185d4885f)) (q (w 0xe5c12180d30e6d 0xc9419e8454923f 0x1fe422a492186f6 0x168a3fcc37b05da) (w 0x884029804d0aba 0x16640c2855e9247 0x14441f08522830b 0x24962ab85468a47))) (q (q (w 0x1492493c3dd0749 0x19a2494c5130566 0x37434d466984fa 0xb401588fa8d37) (w 0x16542c648fb8176 0x442af492b8322 0x8dc0d981b7017e 0x24b600e80fc8367)) (q (w 0xeaa497c06110d5 0xfd446d4931881a 0xf9e1fb83e691b7 0xdf2499c41d0afd) (w 0x2fc2af437d87ee 0x15642b880aa926b 0x1dfe0c6877e926f 0x125e0fd81ff092d))))) (q (q (q (q (w 0xb8c36a81ad0491 0x11c2d941ad845e 0x213e0a1884e9273 0xeda14fc435053d) (w 0x24ee4178569060e 0x4e401d8209034d 0x52436282dd127b 0xf961f284f0927f)) (q (w 0x6d2278c435127d 0x144c292493f8066 0xad40af824e9283 0x251614f86049287) (w 0x18e24a0c2b11281 0x3c0b249478f4e 0x3c00a81b882cb 0x21c03080449293))) (q (q (w 0x253616f878e9297 0x171c12781df098d 0xacc48d44c782b2 0xc6e18d81b89237) (w 0x6d2016c02d127d 0xb41db802f0052 0x222e00f888a805b 0x2f41db493f8922)) (q (w 0x1ba626e86e8929f 0x3023e9c0bd0fa5 0x31400640c18142 0x254e06c827892a3) (w 0x134a4aac2d10b39 0x46c29a835103e2 0x2566163851512af 0x8bc452495b828a)))) (q (q (q (w 0x1bb616e86ec914b 0xb7c0e8495d8196 0x223e23c888e92bf 0x9224b0c2b70a51) (w 0x12bc438496389d2 0x238c0ea82e290e3 0xad42ce49658492 0x258c2934967855e)) (q (w 0x25ae18283b692d3 0x4e24b6c2df0311 0xb7c2a5496f9146 0x1ec03e84d292e3) (w 0x234a269c11b0a6a 0x135c2a548d385be 0x25ae05f896a92e7 0x1a624bac2b105c9))) (q (q (w 0x88c04949778162 0x45408d81290582 0xb04348497980ea 0x66c451497b8aa2) (w 0x12602480ec92fb 0x742353c0cf0d4d 0x46c08b807b0206 0x25f42a6497f8582)) (q (w 0x51416e86970272 0x25f614185150196 0x134a4c0c58102c5 0x96412f84f702de) (w 0x2240984983858e 0x45c0f682c10a82 0x79c29b4131828a 0x261627b876a8a6f))))))) (q (q (q (q (q (q (w 0x324c3c10103d9 0x1b403585f90456 0x110c19945f980ca 0x154432f49898876) (w 0xb043c181d09317 0x26360fd81908f07 0x1a7a4c7c2370fa6 0x260c0b3808509ee)) (q (w 0x19ac12f811b04b2 0x1a7e0628986810b 0xc141db80290641 0x261e0ee82489307) (w 0x158616a856103a1 0x93412581db02c5 0xce619c831e9323 0x221a4c9c0b10d89))) (q (q (w 0x22bc25348878196 0x22624cac4b1115f 0x17a43cc499785b6 0x266645181368f33) (w 0x1a424cdc07f0225 0x5ac390499d8a9e 0x74437787ca933f 0x26860a1870a8f97)) (q (w 0x119a4d1c0bb01d1 0x10d43ac852f068e 0xb123acc5150aa2 0x9ba4b6c25f12da) (w 0x324d2c4b109ba 0x13524d3c06b00ca 0x97a4d4c48d0696 0x59c0e849ab8e22)))) (q (q (q (w 0x26b612c825f047a 0x103c19949af8e22 0x1fc01244018802 0x26c6270854c881f) (w 0x13f438b83330886 0x19de09f86769367 0xcaa4dac4db0665 0x228c2a649b7905e)) (q (w 0x66c4ca48a38272 0x9e429f8670932b 0x32442c19b110a 0x12c444249b98086) (w 0x26ee1678904910b 0x13124dec2010351 0xb6413d491d923a 0x219621a8864937f))) (q (q (w 0x15b23aac2dd0ea9 0xc5425549c18b06 0x255616789549387 0x1ca626e82df0e51) (w 0x1a22208c41112f5 0x11a24bdc06d12f2 0xb04299446987b6 0x1e2e1bf878a938b)) (q (w 0x14542a3836f0311 0x22b645687c886df 0x171e12786b90b8d 0x74235cc1e702f1) (w 0x137425249c7811a 0x742383c1d10e0e 0xb5c4af42ab8556 0x257e06580f685af))))) (q (q (q (q (w 0x16a24e4c4dd1129 0xde422945a985aa 0x3ee06580fa9397 0x1faa3d2c2870f49) (w 0xb5415547eb9312 0x14ba155c5350996 0x1daa20cc4c90832 0x12c07649cd859a)) (q (w 0x273e0a087468097 0x274629987290581 0x1c824dfc19f137d 0x1dca29bc4cb0a6e) (w 0x25bc39d472189ba 0xd4a4b7c2dd0196 0x55c12449d380fa 0x275e26d867493ab))) (q (q (w 0x24404682111385 0x3461e780d08423 0x1a9a1e7c23b11dd 0xa0c46646a78506) (w 0x1d7e221875e919b 0x2572217c149085d 0x1c443e548ef8506 0x221614288848f97)) (q (w 0x7b2108c2090421 0x62c38641ed828a 0x21616380848e1b 0x26ca4aec005131d) (w 0x51c4bd498f89ee 0x20d4004880292f7 0x14d427e83a90912 0x97c20b825909ee)))) (q (q (q (w 0xb7c4c74489858e 0xaae16082aa906b 0x22624bcc14712f1 0x128a0c4c1890dd2) (w 0x13dc13d46e986c2 0x26ce3a38620931f 0x1e3e16a878f0ac1 0x3b24e1c1050269)) (q (w 0x1f1a02bc057027e 0xb7c4d847c7858e 0x106c46949b18886 0xf3c38c879893b3) (w 0x3da3ccc27f0476 0x136c13749db80ce 0x4524eec471095a 0xb144d643ed87da))) (q (q (w 0xffc2148464858b 0x10a627d827487ff 0x10a2376c2830dd9 0x238a214c0cb0506) (w 0x3ba4d6c1c7055e 0x5642e349df8282 0xe5c39b45c78816 0x93c0b085e28e6f)) (q (w 0x273c30f49439286 0x278e2aa83ba93c3 0x186a4f2c65d0c96 0x27924f3c62113c6) (w 0x21d419949e593c2 0xffe1ff846b116e 0x194432585550b8d 0x1fac160838888d7)))))) (q (q (q (q (q (w 0xffa1c4c54f0e52 0x174077840b027a 0x12ea1ffc3d50aaa 0x1eba235c9e108d6) (w 0x188430d83d50aaa 0x18a2235c9e108d6 0x11ac317861507fe 0x26721ffc9e513c2)) (q (w 0x11ae35e82ad082e 0x105c28a854f13a1 0x1804235860a8b8f 0xffe1ff86110c06) (w 0x273c4f183890c65 0x1baa1c4c3ff095a 0x13f43be446b872a 0x20a417d83a90f06))) (q (q (w 0xe0423146018b52 0x180416487648703 0x26cc09e813f0bfe 0x18ec4e7864d0816) (w 0xb261ff8389052e 0x13240e8846b0665 0x153c201852f0a6e 0x12b428a872113ba)) (q (w 0x11c416486210c2e 0x1a0a164c60f07fe 0x249a1c4c5150e0a 0x140414b827509fa) (w 0x11141d6827585ba 0xb2407480b1082e 0xffc3a3861687ff 0x67c0e843ff8282)))) (q (q (q (w 0xffe1ff860e88d7 0xe2229bc29f0c35 0x140414b85a9082e 0x154420b82748b53) (w 0xb2405883ad0b52 0x9d402e80ea84eb 0x4a4106809484eb 0x9d429b42c9820a)) (q (w 0x4e213ac63907fe 0xbd424845378116 0x251430445a98992 0x17aa13ac27507fe) (w 0xffe25889950082 0x6f447481eb02f9 0x5f40f282d482fb 0x13ec238853504e6))) (q (q (w 0xa1444283ff09e6 0x5f60cd83ad0962 0x26242a687171369 0x16a441a41bd899e) (w 0x259c2b281610ca6 0x5540de81d103e6 0x90429a824d0496 0x263c11684fb09fa)) (q (w 0x2d405c82dd04f6 0x504074819b0162 0x9d420b869102fa 0x1c0c3a0827a82fb) (w 0x66c0a0824b045a 0x5f613a817d055a 0x6f625882850d6d 0x5f613a817d0c9a))))) (q (q (q (q (w 0x9d40be81bd0c5d 0x12c44f1417d8c72 0x9d40be829f0c76 0x10441c489c882fb) (w 0x1ab20dec40b0aa2 0x25e20f5c6c509fa 0x11c00685f7082e 0x3a40758141027e)) (q (w 0x7ac05880d901a6 0x14041d683dd0336 0x1d40a482c883d7 0x9d414f81ea849b) (w 0xbc4354417d82fa 0xbf20f5c1610db2 0x10d40c442758686 0x62620585150aa2))) (q (q (w 0x9ea0bec17d0c71 0x92a164c2d50482 0x5f430745ff8462 0x3a417086c282fb) (w 0x180605d822f04d2 0x2ec41b81890c51 0x24aa0bec17d0c02 0x7ec47d81db0532)) (q (w 0x219c13588cb0d86 0x62605d822f0d42 0xad412781d505d1 0xa6620b89d083b7) (w 0x183a300c2b50d85 0xcc1dc417d82fa 0x271230ac0bf04d6 0x105c3d64617882e)))) (q (q (q (w 0x6e610f81b88c43 0xb92314c2f50665 0xbac34e462f8282 0x194e3de83208c67) (w 0x32348c2fd1161 0xcdc19046a985f6 0x12e05c804a8d7b 0xfc236cc0b91001)) (q (w 0xfc620b8517072a 0x55e0ac8157113d 0x145e25888851111 0x15541ea88530f5d) (w 0x134c03e86908aab 0x134e20b811b0e3a 0x6f632581bd0c71 0x194a0abc22f02ad))) (q (q (w 0x55c47088a5060a 0x2a407382e10492 0x8bc05d826b014e 0x39e43382d1059e) (w 0x14542a889cd10cd 0xb4402e88e082af 0x25ac433826b01da 0x1ab4073838d060b)) (q (w 0xeb420b815707ba 0x5f405380a90926 0x39e0de822f0176 0xcca0abc5150531) (w 0x25e42fe4107820e 0x3b4006804700b2 0x66c36280b101b2 0xa5c02e86fe837b))))))))) (q (q (q (q (q (q (q (q (w 0x50416e81bd0c3e 0x1ab427e874b082e 0x39c22283ad07ba 0x2ec1178304837b) (w 0x29c05486390282 0x11141ee86ad071a 0xb7c1094299875a 0x13740cb82230112)) (q (w 0xa62182c14712fe 0x5f40738493037a 0x5f631680e78b8e 0x6f6010801d0129) (w 0x92214cc38f0769 0x2402348c937002a 0x51c4bf46ff8722 0x3041c883b48e07))) (q (q (w 0x28449b4705926e 0x1d0620b83048e53 0x257a0bec17d0c1d 0xdc4022474b803a) (w 0x2521b8c30f0956 0xd941994783810e 0x2fc3eb47af8686 0x1d5e3ab86c68f7b)) (q (w 0x1b0a378c6f10bb9 0x1b1a348c22f0d22 0x13f413947d7845e 0x20d627583b29003) (w 0x226243ac39509fd 0x14ca442c51505be 0x9ec4c7822d1166 0x227e1c786629113)))) (q (q (q (w 0x1cc2452c8850a95 0x12aa459c1870606 0x137e26f81a1061e 0x198a45bc4af0e0d) (w 0xb42b248cb871a 0x8c411980170612 0x1b1c2ee824f09de 0x8b4363430982b2)) (q (w 0x6e602d81b891d3 0x1a0c15684bd0ead 0x14ce28a81590a66 0x18b2297c8b10a5d) (w 0x18b2184c6510612 0x187c35586510a66 0x8dc49b4533882e 0x8bc3de88f9030e))) (q (q (w 0x1a0e0c386c302ca 0x89a37fc6ff126d 0xdfc2fe422783c6 0x23e6355817c8eaf) (w 0x18e2480c4e112e1 0x18b432b87eb0d06 0x187c35581570832 0x1eec29982ad0a2a)) (q (w 0x14ce20b895882af 0x12a2341c06101e9 0x105c4ab47bb833e 0x249e028872a8fd7) (w 0x56c0d887ed0905 0x1f1a3d9c7b305e2 0xc6c2ee47c7882e 0xab4316830902b2))))) (q (q (q (q (w 0xc2628a87eb0a66 0x14743ed838f0766 0xc6e2278453027a 0x174e2e985330c59) (w 0xc6c09e8341067a 0xc2218dc453089e 0x16941c783b3028a 0x1b1a4a2c31b0a3a)) (q (w 0x18b415683b309de 0x4f44ad87eb0612 0x145420b894508a2 0x4f42e949458c3e) (w 0x251446c833b066e 0x232218dc61f0636 0x113c09e83f30612 0x187c18d837708a6))) (q (q (w 0xc6e4a3862c8613 0x1b1c17882330155 0xab431685dd098e 0x38c28e87eb0a66) (w 0xbb42ee44c78a2a 0x51431687eb055a 0x14ce28a841712b6 0x15cc2ea8145098d)) (q (w 0x107420f88ed0b2e 0x187c29983090c3e 0xcac41787388613 0x3bc3f687ee898f) (w 0x14626380510362 0x115419d83370905 0x195c3dd87028363 0x1c6c33184bb0bfa)))) (q (q (q (w 0x18e41d982ff0a02 0x1ecc1c783b50176 0xc2428e860f082e 0x1f1c0be44838c3e) (w 0x1a342fe8657028e 0x114c1ab835b06f2 0x183a1adc60f0282 0xd6c24188d90282)) (q (w 0x504028435b8612 0x187c184851d0c1e 0x1461ad841d083e 0x5540ac83290c59) (w 0xca43fb81b08653 0xc24028860f0282 0x146328861f0a02 0xc0c275888f0771))) (q (q (w 0x68400641b18cc6 0x84408088d50d1e 0x1c0c09881cb039e 0xbfc32b80b108e2) (w 0xe3c1d98663076a 0xdfc1bb85a50bfa 0x114422988d906ea 0xc2620b83ad0a3a)) (q (w 0x22434786870271 0xdfc2fe870305be 0xca60a2869f06ea 0xc0c38188d30cad) (w 0xcf402d831f0bfa 0xca422a87db1242 0xc2420d841f083a 0x147428a861f082e)))))) (q (q (q (q (q (w 0xba2184c05102ae 0x199403e82ad0f2a 0xccc31484c906a6 0x2ec31c82ab1362) (w 0x16941ef838f076a 0x187c307851506ee 0x236418480510a3a 0x114c1ba845107e6)) (q (w 0xec42d983aa86b7 0xeb41ee805d01da 0x105c30784450a02 0xc26184835b0c3e) (w 0x4c1c8804f0ab1 0x23942e283b30646 0x13e3ed83fb0602 0x11c4d882010c49))) (q (q (w 0x195c192847111aa 0x13c17f8785067a 0x11141d6844f1192 0x13e04481cf0396) (w 0x18a419984c913a5 0xdd419484430876 0x40440d435b882e 0x68410081310c4a)) (q (w 0x11c446a80b11362 0x1e141c78657076a 0xd6c464804f05fe 0x1c0c0e581cf0112) (w 0x14742fe8515082e 0x1442228157075a 0x183c30f83090286 0x211a027c3090282)))) (q (q (q (w 0x324468800d071a 0x234c09c861d0162 0x1a7c381808905be 0x4c620b85150bde) (w 0x18e446881870ee1 0x195c4b780b10606 0x22416f88d30272 0x4c428a85fd0e06)) (q (w 0x50c027841b082e 0x183c0288309027a 0x2312027c3090282 0x62c275838f0d9e) (w 0x22d2028c8210cc6 0xa2416241318296 0x1461bb805082af 0xe3c2c685bf1171))) (q (q (w 0x18b20c5c6630362 0x22d4381415782ae 0xdfc2fe806d0296 0xfcc2298375009e) (w 0x3240f641b188a2 0x1d4086869f001a 0x88c312809306c6 0x1c0c26988b50112)) (q (w 0x50c20b85fd00da 0x212086c13d088a 0x43402740858512 0x195a0e7c1b1021b) (w 0xd6c18288c90606 0x13c0e785fd082e 0x24d20d8c1b10286 0xb3c49541cf817a))))) (q (q (q (q (w 0x7b6340826b05a2 0x11bc18f89830762 0x1f6c3fc82ed09d6 0x8bc20e841f05a6) (w 0x6ac28e865108aa 0xca2162c1b1009e 0x6c420d82c5082e 0x166c0fe880e858b)) (q (w 0x1222184c8c70f3e 0x13c162862d0512 0xc7c00982f2858b 0x12bc25343298646) (w 0x9ac32b817f08e2 0xc7c17f83b10606 0x107420f87db067a 0x17f21b1c455045e))) (q (q (w 0x14741b1837f06b6 0xd6e02781b1058a 0x195c29583030da1 0x5bc14488d312da) (w 0xd6c28a862d02ae 0x13c0d8841b058a 0x17f42fc813086c7 0xdd41bf862d02ae)) (q (w 0xb1423a835b06c6 0x231c32b4131809e 0x1cec44d84d70336 0x55e31c865105ba) (w 0x13a162c7030be5 0x4c40d8841b02ae 0x16b447641578a2a 0x14f4354435b8652)))) (q (q (q (w 0x132c35384290922 0x18e447782dd02d6 0x13c09881570a2a 0x253a086c10d0263) (w 0x1dfc49b81578722 0x55c2ae43638606 0x26420abc05f0ada 0x4c1b1805f1382)) (q (w 0xc0c3bf831f0646 0x1d042fe405f845e 0x6ac0a1805f0cae 0x4c422580e3009e) (w 0x17e08684750362 0xc7c191801302ad 0x18aa086c3030efe 0x105c04285f1060a))) (q (q (w 0x6ac02f8143021a 0x112c09e80e3009e 0x12aa02fc1b10262 0x25ec4a6408589e6) (w 0x105c4be85f3058a 0x6c420d804f0286 0x17e02f8131027a 0x4c605480a70ad1)) (q (w 0x105c35686730755 0x17c307415787ba 0xed41c788b88363 0x1d72162c45308a2) (w 0xb1420f830309b2 0x15742ac85df0b8a 0x29c16888fb11c2 0x219c076826b0152))))))) (q (q (q (q (q (q (w 0x14740d880bb106e 0xb16117804f0356 0x6ac086837b00a1 0x5043068143009e) (w 0x17c123817d058a 0x144225810c80a3 0xb140a081430c1a 0x13c0d5824702fa)) (q (w 0x55c332405180be 0xb163018157858e 0x13c2228501075a 0xc16028805f0a2a) (w 0x55c1db817d0f61 0x23ec00787f30722 0xc1405d883701da 0x13c2228501075a))) (q (q (w 0x55e028805f0a2a 0x1440ab81410589 0x111428083ad0a2a 0x1252028c05f009e) (w 0x62a0abc4eb075e 0x14402781ab0a3a 0x5f432b845108a6 0x170c447418b80be)) (q (w 0x3bc1d8882f0022 0x107c3ed42c581d2 0x164c1624305883a 0x2a4053893a858b) (w 0x1fd432842c5858a 0xfc419984e10556 0xcf41a086390e76 0x14741f98305066a)))) (q (q (q (w 0x14540c5841b00a2 0x55c4408498860b 0x177c16284eb075e 0x11541bd859b0656) (w 0x14402781ab060a 0x6c40c5841d083e 0x17c0be86570c5a 0x1ad4028863880bf)) (q (w 0x6c40a0804f00be 0xd1c1a1848a809f 0xc0c3804051870a 0x13e027864a80bf) (w 0x55e20585510f59 0x62e2a888851125 0x9ea0d8c3950e2d 0x73c40442c581b2))) (q (q (w 0xb3c4aa85990aca 0x55e1eb8156860b 0xd1e20581490eb1 0xc821b1c0530b11) (w 0x230c2c84379802e 0xd1c02743af8606 0x1d74132849a868f 0xed627288c48763)) (q (w 0x1c5c1efc4e10665 0x10440c58435114a 0x102c44184c90aa2 0xfc611889ac8317) (w 0x13e1a3818b009d 0x157417780530641 0xd7c21088cf0ba2 0x1c943ae83b9071e))))) (q (q (q (q (w 0x230c18180bb0efe 0x660ad80188317 0x241a0adc1a30589 0x23fa177c19b04fa) (w 0xf6434a434782ee 0x12f420b852e86bf 0x11bc24085bb05d6 0x13c32e43fb82b2)) (q (w 0xd7e25b835f0817 0x22221fdc3fb0c15 0x1e7c16e841702fe 0x3b4058865102b2) (w 0xa441fd805d0282 0x195c30f840b0d6e 0xa46325835f096e 0xd7e11085630b41))) (q (q (w 0xfee027854f0cb9 0x1842148c62d0522 0x13c25b815713c6 0x11144f341578522) (w 0x22cc14f863a8823 0x13c20883bb009e 0xa440ab84b70aa2 0x196425b89e282af)) (q (w 0x1aac148804f02ae 0x504076415787f6 0x21a21ddc05d0523 0x21a21fdc05d0282) (w 0x23e40ab441180ba 0x55c1ec862082af 0x55e205854f0816 0x5842ca82af0491)))) (q (q (q (w 0xb4c0c888e10b1a 0x1b543e98269017e 0xdac2714161845e 0x263c1e4820b0942) (w 0x6462a4854b09ea 0x19c413c853f0a11 0x101442683328817 0xe4c1e683a50692)) (q (w 0xe4c1e583c08843 0x6160c081848783 0x20d21c0c4330701 0x9aa1acc80d06b2) (w 0x29c05481850f8a 0x17041914429845e 0x11ac255443381da 0x13e4255444f88e2))) (q (q (w 0x6c620281b088d7 0x3a218cc3bd0631 0x1cc2007c0ed001e 0x1efa0c6c18d060e) (w 0x12060a083078436 0x225c20f837d0655 0xae415882190b3e 0x86609682e505ce)) (q (w 0x10e601884390b31 0x128a241c5150a69 0x275224ac471095a 0x1bfc38244998576) (w 0x12ee1fa832a8943 0x1b6a14dc29b05cd 0x3c07682350056 0x1f5414d826904da)))))) (q (q (q (q (q (w 0x131e256848e8537 0x134e3ae87cd0771 0x1862271c13f0551 0xf841d944eb8006) (w 0xcf419c452b871e 0xeac1f985288673 0x14ce206811a8a5f 0x14be175847b0a5d)) (q (w 0xc5a29fc2350afd 0x14542a6455186c2 0x215a2b6c54b0aae 0xd142324589895a) (w 0x119605d84d2868b 0x154c1ea840d10c9 0x164620686a489a7 0x44a2c9c0dd0f1d))) (q (q (w 0x79c3b7459780f6 0xeca2d0c1f10922 0x24c21d9c38f0a46 0x139c1db452387ae) (w 0x13fc1f78332876f 0x1f9a1f7c4710616 0x22340bb834710ee 0xe5c15344e788e2)) (q (w 0x146443a45a590fa 0x16ee030800c8b67 0x29c2ae45bf80ce 0x11bc24b85b68abb) (w 0xd2424383a6892f 0x1b1a2dbc25f090f 0x50c15445c38d96 0xd2c24285068553)))) (q (q (q (w 0xe941d5867f09ea 0x14c02683ae890b 0x141e01183aa875f 0xd9e04e83670125) (w 0x141a2e2c2b70dc9 0xee22e8c01b0f2e 0xbc07645d3883e 0x17421945d5809a)) (q (w 0x17ce18587688be3 0xba22fcc4170751 0x1c9a0efc1df03b2 0xacc0c24603809a) (w 0x2e40248220830b 0x16742ca85650b46 0x12617482e503ee 0xa8608a82a10235))) (q (q (w 0x131a179c33705e5 0x10141d2433788e2 0xe9c22e892c898f 0x743db460b874a) (w 0x148c01a80fd074a 0x96a30ec153081a 0xd400680a3090e 0x28e1d2845d01f2)) (q (w 0x96c01a881f102d 0x13f41cb800d0e32 0x22a430540a38146 0x2152051c0a30ba2) (w 0x135c424445d85ea 0x182e2a989d68ba3 0x6da1e3c7e5078d 0x10541d14621843e))))) (q (q (q (q (w 0xe6443c83168c57 0xe6606e83c8862f 0x1966029804d0abd 0x9ac134858d1319) (w 0x19c64cc854c8b1b 0xa7210cc1410431 0x51c2c94235846a 0xe4c06d870e853b)) (q (w 0x75e0eb82e68b27 0xd4a339c2fb0ff5 0x83c36b467f8452 0x1a1e28a85491132) (w 0x267a06dc0db0619 0x1572186c471095e 0xd5c1ac455d8152 0x2a400886a086af))) (q (q (w 0x24fc1a940118e56 0xbdc03c835286b3 0x18860c3862080f3 0x8ec12c82710ad5) (w 0x83e107827a8ad7 0xc52347c19f0ee6 0x9ec1b5869581ae 0xa9400584a7094a)) (q (w 0x11c411d839709fe 0x13fc15382a30ad6 0xa8e11d8471072e 0x5d424681ef04b9) (w 0x11c40cf81d1054b 0x1a3a153c2a30476 0xdac15281d10d2a 0xa8c15384a7094a)))) (q (q (q (w 0xa8e11d84710016 0x32153c7330019 0xb52153c2a702ee 0x129c020827b054a) (w 0x8ec23882a70346 0x133416a42a38546 0xb1c43b8490854b 0x104371456b84aa)) (q (w 0x5dc0ba82d504f6 0xbec2b5468f8476 0xc5419680d3001a 0xb64139827b0082) (w 0xa8c24f823b08e2 0x1a3c12e456b8e22 0x15ac151849f0476 0x1a3e34784908ad7))) (q (q (w 0xd1c1f5834f0665 0xa9434743eb8ce6 0x21f413d83ef05ea 0x13fc1f5800d01ae) (w 0x15ac188830b0726 0xa8c11d8471093e 0x113c0cf820e854b 0x83e152823b03a2)) (q (w 0x83c0ba82c304b9 0x34c238823b0b4a 0xa943b3844e841f 0xfbe209853487d7) (w 0x2272209c2bd04b9 0xb540ad444f82ea 0x11c417a844f0476 0x340bb8412893f)))))))) (q (q (q (q (q (q (q (w 0x83c11d83eb093e 0x104e23882f5089e 0x113e26d85b30665 0x104c15281a30956) (w 0xfaa152c4710476 0x139c12e84cb057e 0x341e78177068e 0x8ec2388413054a)) (q (w 0x83e10782a3095a 0xa8e2d486b907dd 0x11c413d82d5061a 0x132428a81a3041e) (w 0xafe23885a8854b 0x22da186c51507dd 0xafc18686b903ce 0x904264820f08e2))) (q (q (w 0xf720f3c333054a 0x33c06f87631106 0x68c26481e70082 0xb744c240cf8666) (w 0x10241a9845f0d8a 0x150c14b827883cf 0x79c1ee83930792 0x222c0d184ab0ec6)) (q (w 0x224410784710922 0xd4c4a5822883cf 0x222c0f383d70d5e 0xccc10786290922) (w 0x3640d184711122 0x9040ad41e7801a 0x79c26681d105aa 0x68c23884ab09ba)))) (q (q (q (w 0x122a0f3c00d0666 0x742152c4cd0c52 0x1c840b582bf8592 0x1a5a164c4af10e2) (w 0x83c31482c9052e 0x79c1ea81a30082 0x2114411430d801a 0x145c1e7c629066e)) (q (w 0xc44107830d07ba 0xc3600681e70082 0x133420a86250cfd 0x83c445817903c2) (w 0x79c01e80390666 0xc341eb8629001a 0xb544c7892487d7 0x124424784cd093a))) (q (q (w 0x18a41ec83d707d6 0x33c19981a308e2 0xc3400681e70082 0x12b42058042819f) (w 0x10e02081a3050e 0x12bc376816b1199 0x10418680cf07d7 0xcca067c00d03ce)) (q (w 0x1c8415f8471054a 0x79e00680410346 0x115c04a834d0751 0x155a15fc45b08b2) (w 0x84c03882bf0b52 0x151c27e824103a2 0xb544c7827b0a9a 0xccc107847102f2))))) (q (q (q (q (w 0xfac021803d0072 0x127400681a30082 0x11c4151403d83ce 0xf426683eb041e) (w 0x1040d1898f0666 0xbd41ac42a3801a 0xa8c2ab845908ae 0x11c44c7854d0a8e)) (q (w 0x10402183eb041e 0x13340f3849d0346 0xb740068333007a 0x10e27e862a807b) (w 0xb5414b84cd1045 0x18a4021827b1372 0x33c19981a3041e 0xf601e800d0082))) (q (q (w 0x10401e86290591 0x208a01ec00d0346 0x80a021c351069a 0x146c38340cf8482) (w 0x32434141e789e6 0x906277896a8407 0xa8e3ce88810d19 0x236422888db08a5)) (q (w 0x1394428854c857f 0x10418c42c98a1e 0xd46218860a8633 0x174a1acc3d70d25) (w 0x1741d743018602 0x21bc0f882a0875f 0xb86170852683e3 0x149a1f5c2b911ad)))) (q (q (q (w 0x216a1f7c51107c2 0xa2c43d440b885a 0xb0616086648827 0x7fe0fd81ff0935) (w 0xbce19182f30641 0x10c621d81451385 0xc1222bc1870cd9 0x4143384305900e)) (q (w 0x10ec2a444598a32 0x13f43c3445b8a32 0xe541fe883888bf 0x122e0a5820287fb) (w 0x6224ec4170ff5 0xdec367401980e6 0x1af4191407386ae 0x177c2f0859b0cb2))) (q (q (w 0xe2c192449f89b2 0x1cd413442ed85da 0xe2e17b83aa864b 0x204a265c793007d) (w 0x13b43ee44e58a06 0xffe1ff851689cf 0x1532288c41f0d75 0x145e27a838d1032)) (q (w 0x146e0e886ef0dd5 0x126a29ac3570655 0x7fc17381f503f2 0xb9e168856283f3) (w 0x202a1b6c36d1229 0x5943f9449b8166 0x150e28c854882cb 0xa4a120c2410f79)))))) (q (q (q (q (q (w 0x1b607b80f900da 0x2ac3e982d10fa1 0x58c2c385850aea 0x18542504563802a) (w 0x155c102854a8943 0x15ae202874c840b 0xe2a2bac1b10665 0xacc3f144098812)) (q (w 0x16961f985c28b0f 0x18b2042c0850a99 0x13c32f45a98f6a 0xcac47689ca8b67) (w 0x37c06b800c8b87 0x37e0ee824e81af 0x18fa0eec04f0c85 0x26a419b45d3809e))) (q (q (w 0x182e0bc84ad08e2 0x1b8417d834f1045 0x185625684710e8a 0x3441581b10079) (w 0xb2c29c86150a7a 0x214c4ee84ad08e2 0xf3a312c8df0c2b 0x11c429e851913ba)) (q (w 0x14142a143cf841e 0xc3416e86970876 0x68c415830f0082 0x189407183cf001a) (w 0xf3430a847107fe 0x14142a4430d8c2a 0x14161e68614879f 0x14f62fe82b70551)))) (q (q (q (w 0xcdc0b8865f0c3e 0xc3417c820f0c5a 0x49c1e786988c4b 0x189404e80970242) (w 0x1bbc16a87a109fa 0xc54253819f0a36 0x13340b8801b0a0a 0xbe40288823066e)) (q (w 0x12b4238832d0086 0xc340048615088a 0xc3425684710dc2 0x10c0be86448087) (w 0x12b439e8861041e 0x270a021c6390086 0x13a436f40518876 0x49e3a888528243))) (q (q (w 0x150a0bec4d30c9d 0xf54325419f884e 0x10e021812705f3 0xffa093c1490541) (w 0x9e427d85eb077a 0x14340cd828504e6 0x12a2186c2dd0962 0xc3431c43bd832e)) (q (w 0xae615c859e861b 0x1bc2090c1210495 0x1df439143cf8b4a 0x1ce21ffc23b0502) (w 0x134c325814112ee 0x109e186861f0c72 0x18e421387550c1d 0x564425865e884f))))) (q (q (q (q (w 0x55c30f86510877 0xffc3168427045a 0x109e021830d0c72 0xe4c1e683c50d61) (w 0xf341c983a501ba 0x109e21386450c72 0x197c1e7c2b7079d 0xf3432883a5082e)) (q (w 0x246c0e444a98726 0x12041748627042e 0x1914073865f056e 0xa1c30781410952) (w 0xffc3168159084e 0x10c328864b0c3e 0x10e2698639061a 0x46a001c0030c59))) (q (q (w 0x8fc12e40e78e22 0xc3615b86c2850f 0xffe07b89db0b75 0x269214cc41d0531) (w 0xe2a213c9af0f12 0x3b21c5c3330d62 0x29c05d88e10056 0x219c16881ab0152)) (q (w 0x8bc05d826b0282 0x462240c0430926 0x1054041811b023a 0x2ec24088368107) (w 0x130c29441198086 0xbfc4ec83b8823b 0x26bc0b383bd03ce 0xa2c02180bb084e)))) (q (q (q (w 0x46608c862d0962 0x183a0f3c95101f1 0x5821dcc4b10e92 0x11041e3416183ea) (w 0x2fc00a856483eb 0x92412582d312aa 0x8bc36a826b046e 0xf6c1a28468817f)) (q (w 0xd1626d8842846f 0x10d40a682370665 0xb342a9819f068a 0x6b20cfc60f0c96) (w 0x15540be8237856e 0x187c3258043033e 0x28c285417d8772 0x5f4316828d0d82))) (q (q (w 0xee4307864b07b6 0x92415d81848147 0x6160e6824482fb 0x131a0cfc03708d5) (w 0x26c438841cd872a 0x9bc26d839c848b 0x113a1a2c4fb09fa 0x984397860b030a)) (q (w 0x12b423883b90086 0x61600580a3105a 0x6120bcc72f02f1 0xee40bc41858a3a) (w 0x12b423882a5095a 0xcda0bcc32f065a 0x22b40c281790d7e 0x183c1dc804304c2))))))) (q (q (q (q (q (q (w 0x28c41684ad08e2 0x5e400488ac82f3 0x98423884ad105a 0x194405183b90086) (w 0x13f43bc800c8147 0x3e401a85e7018a 0x11d4316814501fa 0x5e4117843a82f3)) (q (w 0x183c28e83b90086 0x1acc0f341798146 0x5e20c2c14b103a 0xee430f860f07b2) (w 0x10c3eb80a282f3 0x18b415b83b90c3e 0x1a143078179051a 0x13e42d340a38c1e))) (q (q (w 0x79e051865e82f3 0x1a1a146c1a111a9 0x105c24242a58a9e 0x79e1ec81e70a9e) (w 0x79c05185c70c25 0x22416f81368147 0x1f2c388859683cf 0xe7608081e7066f)) (q (w 0x146408288d3066d 0x44c03d87ca820b 0x1ebc251411383ce 0xe941d584f9072a) (w 0xee6380861a866f 0xdac1dc84e50595 0x22a418a82eb06d2 0x13d427c83930756)))) (q (q (q (w 0xbfc00683a50a0e 0xb2e43684130146 0x151c25582070349 0xbdc281833309b6) (w 0xe541d588a90f92 0xe9428384f509f2 0xb2c209804304c2 0x169a0d2c86d001a)) (q (w 0x81e25681a50012 0x1c4416182bd0519 0x20c08f8548851b 0xd34146825d103e) (w 0x13f400483ab05fa 0x694209820709ea 0x117c2d3411f895a 0x104c08f8503040f))) (q (q (w 0x5e425681a50012 0x47e0d28009095a 0xbf41a683d10f05 0x169c1d5833709f2) (w 0x15c2fb8009028e 0x10c30d863f0176 0x47c0d284130146 0x4b4482821880af)) (q (w 0x188c2f7844d0602 0x74c04b87390176 0x97409e817b03c2 0x68401d87110236) (w 0xd3425383d1066a 0xcdc27e84f905fa 0x55c05d85a70756 0x28c021805709d6))))) (q (q (q (q (w 0x47c0d280090826 0x113a01dc1a50b26 0xe9427e83ab05ea 0xee01d8471092a) (w 0x13aa02bc6290755 0x10c17583b90e4a 0xc4417f84130146 0xc3c1ca8057071a)) (q (w 0xe941d581a50076 0xe9202bc5890077 0xeaa04bc03b06a2 0x154c02b846104ea) (w 0x15e01d84350076 0xe941ca84090665 0x18b401d809700ae 0x15e1cf85b68077))) (q (q (w 0x12b436e89dd0c51 0x91412e409788e2 0x13e42d383a70046 0xd1426d826f09e6) (w 0x15c2da8244823f 0x47c28182070046 0x105420980970666 0x156a02bc417080a)) (q (w 0xe9c27a84fd1362 0xccc08f850300ae 0x105c2028415012e 0x43c088875e80af) (w 0x13d427b848704ba 0x25c199811f1362 0x44620b8405082a 0x19d427b848704b9)))) (q (q (q (w 0x44438884430a8a 0xccc02b84db023e 0x105c2028415012e 0x18b201dc62d0076) (w 0xbe401d40578e22 0x44626e87e8812f 0x28c02180bb0e25 0x55e20e8918823f)) (q (w 0x28c04b8141023d 0x25c08c80a2823f 0xf343224097823e 0x239a01dc0970076) (w 0x5f413540978152 0x10843224119845e 0x1342ae858c823f 0x2ec11780ed01d2))) (q (q (w 0x28c08f84930822 0x23ca074c03b0086 0x9ac0c085990852 0x3a20bcc22f0176) (w 0x186a0bec0a30282 0x3a4051814109a6 0x29c08c40e98962 0x25e473809702b2)) (q (w 0x149208cc5c70cbd 0x5e20c0c2bb130e 0x16620bcc22f0932 0x8bc24c86c30852) (w 0x3a404b86508343 0x2ec01d822f095a 0x28c08f81190086 0x5f442c864a8077)))))) (q (q (q (q (q (w 0xa2c316403b8076 0x25e206886c8087 0x28e1cd80d50785 0x46a074c2cf05cd) (w 0x22404582270802 0x51c00e81bd013a 0x18a41d1411980ea 0x5f61ee8348823f)) (q (w 0xe9a0d2c4430a6d 0x2a407541bd89ea 0x21ac006405380a6 0x78638f862c81d7) (w 0xc5a103c14b13b5 0x18b210cc331086e 0xfd42284227847e 0x9164618658847f))) (q (q (w 0xba436f81d512c5 0x18b20efc2b503be 0x5cc316426f8586 0x59e0b3862c82e7) (w 0x18b212dc25b0c59 0x96431642758cce 0xa06140862c84b3 0x18b212ec25d0c59)) (q (w 0x19ac316425f84be 0xa26144862c8517 0x18b20b6c16d0c59 0x9fc316427d84fa) (w 0x8ee11d862c84ff 0x18b2128c2510c59 0x8f4316425384a6 0x5be0b7862c847b)))) (q (q (q (w 0x18b20bac1750c59 0x91c14b417782ee 0xa4e1238292852f 0x18b212ac2550c59) (w 0x1c2431642b5858e 0xb0e1e9862c857b 0x18b2163c7a70c59 0x1e2431642cb8e32)) (q (w 0x296052862c85cf 0x18b217cc5e70c59 0x1e8c31643158ab6 0xcc63d5862c862f) (w 0x18b219bc83d0c59 0x1b9c31643458f22 0x8ae115862c8693 0x18b21a8c6ab0c59))) (q (q (w 0x19a4316425784ae 0xdae3e5862c86d3 0x18b21cdc6a30c59 0x1224316439f9356) (w 0xee63cc862c8747 0x18b2177c2ef0c59 0x91c1504347868e 0x83e107862c8543)) (q (w 0x7c2153c2a70c59 0x16d431641f1848e 0xf0e454862c877b 0x1b21e3c9030c59) (w 0xa1c316406d848e 0x49e1238126850f 0x18b2123c39d0c59 0x44c3164105820a))))) (q (q (q (q (w 0xa36146862c8227 0xc8a073c0e70c59 0xdaa0dbc1b70eee 0x47a1cec0570eca) (w 0x123a08fc3cb0726 0xd3c24843d185ce 0xbd427e82530752 0xd3e1eb861c84a7)) (q (w 0x15a15cc2b10571 0x99a089c11303ce 0x1dd20f3c18709ce 0xf4e0f382cd12e6) (w 0x1b7c1edc3410989 0x169a202c2b70a4e 0x3a44c04397872e 0x104e11387368813))) (q (q (w 0x17d2210c00d0d12 0x5dc006848b0372 0x6e612f839b02aa 0x52c31f82a90be9) (w 0x6e415680f9029a 0x52c10184208737 0xf5c31f82a90bea 0xab40bb86890736)) (q (w 0x1b2431f42038372 0x1c2c31f439b87ae 0xe9409e814d07e6 0x17d410f839b01f2) (w 0xe6e344800d0916 0x43c0a2875f0d61 0xd1c1d481ef03a2 0x8f4113839b05f6)))) (q (q (q (w 0x80c17383c304b6 0x13520dcc1b9055a 0xd1c1d481ef0a5a 0x96c12983c305f6) (w 0x15ea0f7c16f05ce 0x8ac4d381ef0d12 0x6e60dc8619066e 0x246c494815907b5)) (q (w 0x103432741c7838e 0xe5419941ef856e 0x8ae15b81208407 0x8f628a8541132d) (w 0xdaa0bec4f502f9 0x94e02b825d02ea 0x9bc19bc17304b9 0x5d60ba825c868f))) (q (q (w 0x1f7a10ec2b90439 0x153c1a8439b882a 0x75e0eb82e487b7 0xbe36a802f0d01) (w 0x1ba2210c4e91141 0x1324199436586ca 0x1405081ec884f 0xe4446841ed845e)) (q (w 0x197a182c30504ca 0xe46307864b0dee 0x2ce05980b70ab1 0xdbc22d84190665) (w 0x18c21b7c54f0a2a 0x24020dcc1b904fe 0x187a20cc39d0aae 0x5bc30f41c5838a)))))))))) (q (q (q (q (q (w 0x96627b825882df 0xd407e801b0019 0x196032861e806b 0x1b520e0c1c10c3d) (w 0x59c12b416182c2 0x10a600a872884af 0x15a21bc681005e 0x9f411d8273032a)) (q (w 0x1d400d88248877 0xaf4165800d06d6 0xc5c0f0827301a6 0xaf616e823b0502) (w 0x80417cc2f90125 0x1d41b58089032a 0x34c0068275068a 0x8ec34c827301b2))) (q (q (w 0x21c0d3420185ba 0x110414e81390396 0x82c492408785ba 0x5f620a817d01ce) (w 0x1f40438607009e 0x9ec02881a50666 0xa7630882dd0476 0x138418bc3dd0715)) (q (w 0x492227c1b10ef6 0x252092c4430d62 0x43c439825d0036 0x4a418b84190aae) (w 0x13c0d881250226 0x34c303800d00ea 0x9f414e80dd01b2 0xb7415e86110402)))) (q (q (q (w 0x11140a182c70bda 0xea2094c13d0476 0x74468840d071a 0x2c421a8113049a) (w 0x36400680dd0c0e 0xc0c329411381a6 0x16a430f857911a2 0x36400680b1081a)) (q (w 0x44c06e860701a6 0x4a4304813d0c1a 0xda449e827a8227 0x8ec21a82dd0226) (w 0xb1c0948609027a 0x4a611d84f08227 0x8ec094827d0d31 0x174c03e817c8253))) (q (q (w 0xda4043864d0666 0x1b1402881e1034a 0x8ec09485f705ba 0x50409f80e3027a) (w 0x22417c40878226 0x9c441981a7068a 0x20a403a80d90476 0xa04102844e8253)) (q (w 0x5f616e823b04e6 0x69e1b58057066d 0x19342e9812502fa 0x8ec09482730502) (w 0x374414807505ba 0x9f421d828a8253 0x17dc41482dd0252 0x65412b836a8253))))) (q (q (q (w 0x8ec13e843b04e6 0xd0c1d4417d85ba 0x786199840108ce 0x13d40f084e1034d) (w 0x69e21a876b1092 0x244109824d00e1 0x6c0bb836b0662 0xdca0bbc25d02e6)) (q (w 0x43c10683810632 0x244109875f00e2 0x10d429c817700ae 0x15c03f853280e3) (w 0x69c03889b106d6 0x1c609e843508b2 0x1a741a982a709a1 0x920bbc08105ee))) (q (w 0x5dc1c1834300de 0x9bc12a80810972 0xccc20080810236 0x8ec140827100e2) (w 0x3422c817d053e 0x4a421a80d901a6 0x38c09f8141010e 0x1c616e813d0226)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412152194057900466201),(3,220453289377796),(7,17593863946245),(8,247727118711201797),(12,44531186570352089894799742739761135621),(22,391858250309730311),(23,34088551882759),(24,68725651120160),(26,7969822192894410432658),(29,2040039),(30,571997517196726891597939228804),(31,69520245219352135872135336),(33,136901614182452),(36,1764718205853457450568587189305348),(37,391835709717291015),(39,16979533911),(40,120409275236502),(41,29138736037893),(43,12685000756),(47,463918594938707993),(50,84121834545192),(54,614083548195143309218762858549),(55,92369178460297),(56,1035929631402131489),(57,33551491960483791483052078),(60,8707854109071897665669),(65,112712761180333),(66,8781690632658748948646),(67,1035928529675911201),(75,15101264019),(76,7674638263316085088398),(77,7674638264415596716168),(81,122060287959187),(82,14429610036),(89,1751930493294796804),(95,3726634149045950914598),(96,1992356458997481521156),(97,9298285049410932687038),(102,15101255833),(103,860288146155643045),(104,122060220588185),(107,118209782145156),(109,999917328870793351),(111,490925348289355796),(115,990887586271690804),(116,213859239911468),(117,972861641950560388),(125,7969822202790015082632),(130,8523395681578350944308),(131,9224371956932157210771),(134,31133049948863736154619920),(136,140754267463855),(137,1035928523099086872),(140,8301971690204962103429),(142,563000536124063789),(143,8449622216636043550926),(144,563009331076177940),(146,14966513804),(147,9298172444023595302965),(148,4665508861291743937974057333850128),(150,563003285842878496),(152,1842001386330562566),(171,563003285842878544),(173,1040435979809603719),(176,252570296601175567708568559656),(178,1918646052142645919750),(179,95119098552372),(182,92919806599220),(183,125905154768936),(185,95118829854772),(186,1031427680707649588),(188,37782141857665005685907481),(190,12282306612),(192,563017027187785773),(193,31131795439656287464644612),(194,118759605084305),(196,30830818381368988665061396),(197,463923544016216089),(198,463918594066161671),(199,17531416839961858464342022),(200,9445732883066818846870),(201,247720521641435143),(207,8781690626611434561671),(208,309503145848709327832360493081),(210,932349587208978577),(214,279256165937225769),(216,219),(217,119989097577945141587787799),(219,71939609680689989180268552),(220,8449572640197643255860),(222,16846094532),(224,8560118003803140194344),(226,8560118009300698333224),(227,13429792686745225437225),(228,283758665985802284),(230,1794264),(231,1787976884513071108),(235,4161118240),(237,29140078297108),(238,1139537163924217958),(239,68723033874464),(243,463909248687333417),(245,55528894136325),(246,30829637780736124196659219),(247,1135028608575184949),(248,1135037412990517301),(250,127008090284164),(252,56629546836000),(255,56629546967087),(257,14161658060),(259,972861642219069573),(262,123709689569425),(263,127008962437172),(264,1040455773099253903),(268,126458535805143),(270,15089999627539622133777),(275,12013690932),(276,15034097808),(277,68726724927508),(282,4501284810151336271898),(283,562984041973194793),(284,4021840617514677665836),(285,12282388532),(286,1139533316036747447),(287,563003286044237856),(288,47832447131655),(290,1787985682753593353),(291,999887088072663092),(296,101716839407668),(297,125906028183604),(298,103916265316404),(300,138001327259700),(301,101167016476724),(302,103366039732276),(303,103366442385460),(311,12684992564),(314,101166680678452),(318,101717107875892),(319,101717107744820),(320,136901614297140),(323,103365100068916),(324,101716168220724),(326,8523413684433934409780),(328,53327991848968),(329,1116994424628641845),(331,1116994423688986677),(332,53332421566486),(333,2287643987310893277206),(336,9298149899636374077493),(337,1648374095245066310),(338,139104932839644),(340,53330340814865),(341,9335178527112722571438),(346,16980090932),(348,224858516987950),(351,37782510954677715259981856),(352,139105000063150),(353,1121523865060843572),(354,855784546461073543),(355,12282175540),(356,999903579136122950),(357,101167016550452),(361,55528894382125),(362,12819292332),(363,1564844),(368,563017029805137953),(371,124806919127092),(374,68726255362056),(375,1040435979809529908),(377,1459221259547115524),(384,53332153065494),(386,255041944553902433571422134276),(387,68722496970784),(388,3800484192230394413132),(390,68723168157716),(394,101167016558644),(397,10268098612),(402,391851654649405462),(404,1459221260218761286),(405,224306412503116),(411,846774598091448372),(412,6241755206),(418,1031425481684066356),(419,97868145795124),(420,101167352021044),(423,15101001881),(424,17181941812),(427,56630687965263),(428,123705327009928),(429,30226724586605827746005062),(430,53331616104480),(431,2140043014223769698320),(433,55530035027973),(434,1044962122311278799),(435,7637744768020833730696),(437,11678351412),(438,15436669071),(439,139104932896958),(440,69823804943402543954854023),(444,38484316323845),(446,563003284902903825),(452,140754468700333),(453,119861264629893),(456,1135030261600657456),(459,125358822285444),(460,999917328870719671),(461,112712559624337),(462,990887586271731764),(463,101166748041268),(465,16980049972),(471,3800470679780029833225),(472,4058747614811174461495),(473,563009333156831302),(474,67627347927127),(475,67625804152854),(476,125906363555892),(477,53329065615382),(478,138001058660404),(479,77380034145969475148890263),(480,123709958054086),(481,116010826104884),(482,972895731106570390),(483,100616321048628),(487,972846245767192617),(488,8560320682280388689972),(489,9445732821486113579049),(493,16980582452),(495,131406270922927),(498,441403896880578610),(499,68725986926624),(500,30239724216352),(501,68722496839697),(502,1004423677880828044),(503,68725852823612),(504,3689614556259667820550),(509,436896996302069785),(510,15101288601),(511,7969714099905612628113),(513,16980353230),(514,13429792702690895503404),(515,16980336855),(516,30225470027841188217004036),(517,1013428677844287623),(519,882800645727387781),(520,391843406902722585),(521,10067533876),(528,563017579560869933),(529,544758600627467849021803560992),(531,1139541013222342862),(532,166646381895917574),(535,15101255888),(536,120409275179158),(537,67103316034363518663991304),(539,2287643992259031138325),(540,1783494178089844768),(542,972895731106570438),(543,14967038156),(550,68723436609568),(555,463909248217456662),(558,125909182644429),(562,77380476291291717030043673),(571,37782953708079925550268453),(572,56631425687559),(574,68726255534157),(577,139104060407996),(578,1153060609539670232),(579,128107601871013),(581,101165338599559),(587,56631627210784),(588,562979093835259945),(589,2089231806845254059076751081005060),(590,16980304068),(591,33551012259558484246470674),(592,28412966742138079974432772),(605,15053106167432971141196),(613,72241804080033096134967464),(617,2040033),(623,1040455772629491847),(625,32988100501521),(648,53332153065504),(651,1071972722542305350),(653,1017928976788996268),(655,563009333827764284),(656,130857119236286),(657,15101100185),(661,51133398310982),(663,7969556445325915815973),(664,463926291520200745),(666,15053007084392475664460),(669,136901614051380),(670,648587072328081449),(671,27203708975708466793791532),(680,126457864577158),(686,1769943792292634630),(687,218254266122244),(688,8191178623127905370262),(689,247614304022992701648745463829),(691,234199826416320516),(692,224851335888900),(693,14698381472),(694,1117023564505792702),(695,3318029),(697,3252501),(698,1687756),(699,3350805),(701,101165338640520),(702,122060220711062),(703,3320765255823988736044),(705,3219749),(706,3252517),(707,68725651234869),(709,108312969494662),(711,3252519),(712,1843415),(714,216057927548972),(716,217707194990636),(717,216060075294796),(718,222105241501740),(719,224854020571180),(720,8449626720234194182304),(723,125358822801540),(726,3252549),(727,3318085),(729,8322490455),(732,222657145061452),(734,217709342736460),(735,84122438606985),(736,999917328869679127),(737,1010278759292085874705953980433),(738,68723168157732),(742,69218973049151613246545970),(744,140752589406319),(746,21442624430087),(750,454900949786730537),(753,18135842856281024290144260),(756,100615582834820),(760,67103316034363519268028441),(761,8523409190731657134287),(764,16980263108),(767,32989308690452),(768,30240126902292),(769,30238717452295),(779,140754468946094),(784,463901000940527624),(787,563003283896442905),(788,125908712800453),(791,53330475188249),(793,15235514437),(810,119861264662734),(812,218254735982601),(817,56631157776466),(818,139105000063164),(823,56631157776406),(827,1677901841),(828,15101321420),(829,51682885394454),(830,16846127320),(832,34088551882774),(834,1761433),(836,10268893316),(837,139104932954332),(838,60480052568134),(840,2213857015963320467462),(843,101167352037526),(844,101167352135830),(845,15101255863),(855,14832845006),(856,1810638),(865,32989040254996),(866,100617260679318),(867,454896551270432809),(870,9224444015615572066342),(873,6510329873),(876,47830903496711),(878,9298203974172413624516),(879,68727664902197),(882,32989040255012),(889,68723637919776),(890,68723033899040),(892,423386198426705945),(893,30240126844950),(894,83015275585544),(897,139102986289297),(902,56628540219439),(906,17249017980),(910,990895282853126277),(912,1044962122512392367),(917,238708374114467845),(918,136904768422041),(921,1044961022799282309),(924,22542136057878),(925,137454927200439),(927,120958896832659),(929,563000534983155732),(930,125908847100037),(931,22542136057876),(933,7969880749585170899077),(935,999903581149773966),(937,14497276100),(939,9664471121),(941,136904768676024),(943,113811198836890),(944,1044962122512515238),(950,463924644199129120),(954,495452588557656105),(955,1071983720074371111),(956,118761349783685),(958,1040432681274720431),(959,56630687752199),(960,123709958054038),(962,14362140743),(965,53330877685777),(966,60480052453414),(970,9664077865),(973,990895283188793477),(975,56631627538470),(978,1121515066753286297),(980,140752387948716),(988,120960775667844),(990,391843407506776071),(992,563009333827960868),(993,140754200223928),(994,1787959290313760772),(999,255032272667680624427061526532),(1001,47832917008403),(1002,34088551653395),(1003,454896551404675113),(1004,391851654649405465),(1005,558497487125069900),(1006,463924642386993193),(1008,1026941675413930144),(1016,6493974569610130817159),(1017,234198726703366148),(1021,14765711556),(1022,563017029805056045),(1023,990910120219451417),(1024,950363987329343654),(1025,130307430326404),(1026,56631627604047),(1027,56628540227631),(1029,2089231806845254059076751080964100),(1032,68725651431484),(1034,16711950520),(1043,100615448576132),(1044,12282159236),(1047,1842020078028251140),(1048,56630687957000),(1051,53327991848980),(1052,123709823795353),(1053,8301967182757513920662),(1055,8302034753247350358097),(1056,9194487876),(1059,125908847050885),(1061,68723033915428),(1063,53330475032593),(1070,130307430326444),(1071,136904097587335),(1073,1040453574143393927),(1075,391847256133115929),(1079,16913375373),(1083,138554371571901),(1087,69521425955105635693084806),(1091,1013428675763691673),(1098,1153060608801169580),(1103,56631157809239),(1104,563000534513369133),(1105,9224407986827613700246),(1107,828762948495523990),(1109,1130525566690705558),(1111,8560329705974331129990),(1112,16846127300),(1113,463918594066292761),(1117,53330340872217),(1118,59928753053704),(1119,463901001544704022),(1120,463926292795285545),(1121,56630687506451),(1123,60480052568151),(1125,116005389713495),(1128,56630687973398),(1129,137454457438383),(1134,119305065381912),(1135,16711884824),(1136,30829305680793252013326340),(1137,247606143699950350403966746630),(1138,53332153065540),(1140,806199862663487529),(1141,432396697558696012),(1142,1783478785128718412),(1144,117661570228361),(1145,391843406902665236),(1146,463904850171043881),(1147,463901001746030614),(1150,1031414484353220741),(1156,83020040822866),(1157,224854221955118),(1158,53330475089945),(1159,463922444504588329),(1160,60480052510807),(1161,56631157776435),(1163,310776963000320006),(1165,68723436593188),(1166,4021840609816753848364),(1167,1499283),(1169,121332028120386471392262094857),(1171,238713322386694149),(1172,68726724976693),(1175,118757524643975),(1177,240189082819664412155060797484),(1179,108097937136992260),(1180,13221568582),(1181,123616465476733266517180420),(1184,8389492795),(1185,3726512548007116963846),(1188,26391030702085),(1193,855785096552431751),(1194,222105577119788),(1198,10847144930335655264275),(1200,68726725247029),(1202,247606748421128088847904817158),(1204,563000534983155748),(1210,68723637968928),(1217,47834259292167),(1221,17248821372),(1224,88255274419400942389723140),(1225,100617260679191),(1229,846771848440135813),(1230,139104932823228),(1232,6510313489),(1233,391843406298685460),(1240,16778911919),(1243,27204041026120535947534340),(1245,3320765255824324354092),(1246,1035927981732978822),(1247,1040432131183337622),(1251,102266125279367),(1253,436900846203306001),(1263,53327991832584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733669,get4 s2733669 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733669 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4dc2c5810f0751 0x82427a83bd04b2 0x9cc265803f0e76 0x364069817d00e2) (w 0x4a411d843505ba 0x38c09f8141010e 0x234a01fc13d0226 0x46420680e71162)) (q (w 0x17f40828075041a 0x4fc16e82ef086a 0x56c069800d0c1e 0x4f411d80cb05ba) (w 0x5043254071807e 0xc52038c60f00e2 0x8ec038827f0efa 0xcdc0064071807e))) (q (q (w 0x4d42b080570202 0xb740ad89bf086a 0xfc038813d0476 0x694357839c810f) (w 0x14430481430bda 0xe6c19940d3827a 0x5042fb81a5020b 0x14402b80d3027e)) (q (w 0x8ec04382dd137e 0xb1c01f8071027a 0x9fc1eb8886807f 0x1c6027863080a3) (w 0x30a043c3ef047d 0xec2b640c38076 0x44e0a883fe81a7 0x8e208cc1470739)))) (q (q (q (w 0xa3c30f412983b2 0x56e112861e826f 0x187a0b4c1690c3d 0x12cc30f416782ce) (w 0x5f6257861e82ef 0x187a0d3c2850c3d 0x1ac30f41d98446 0x1a6034861e80d7)) (q (w 0x187a031c0630c3d 0xa0c30f416d82da 0x80613e861e83c3 0x187a0cac1950c3d) (w 0x66c30f4197832e 0x5ae0b5861e8337 0x187a0b8c1710c3d 0xa2430f41998332))) (q (q (w 0x10e021861e840b 0x187a0ddc1bb0c3d 0x6fc30f41c38386 0x5ee0d5817a837f) (w 0xa52037c1ab00dd 0x6ac25c42098356 0x8960d584b68447 0xa4a126c1ab052d)) (q (w 0x5bc24741ab8356 0x6a60d481be84af 0x8cc00b802d126d 0x1b1c2ee824f09de) (w 0x1d0a016c0e302b2 0xfdc08e4159856e 0x8841fb85c2823b 0x157c2b485a30872))))) (q (q (q (q (w 0x250c05480a70aba 0x7dc0a082b7010e 0x24ec2f242718c4e 0xc0c18482a3071e) (w 0x14c47042739186 0x6fa029c0330606 0x1a404e416b82d6 0xd1a0dfc07702b6)) (q (w 0x1374069427d89ee 0x9bc4cd427f85be 0x4ae09182d70256 0x9d41de89b106d5) (w 0xa0e2d882f284eb 0x184a142c3d50cb9 0x540b14289809e 0x8c448d824b0517))) (q (q (w 0xa3e2c185950566 0xa4e20a82f50755 0x1f7426b84ed0d99 0x1cca14ac1870eea) (w 0xa5e0be847102e2 0x70214ec2fb0ea5 0x70a0e2c1c5137a 0x33e13c8277019e)) (q (w 0x1a5c12181990019 0x271c00641998d32 0x4d409c81010206 0x70e0b78348826b) (w 0x1f4c403816112c9 0x8bc0d6802f05c6 0xacc2ff402f85a2 0x6b6131830482c3)))) (q (q (q (w 0x98e0cd817d0ec1 0x70213bc0630fe1 0x29c2f140cf819e 0x57c23f4005800a) (w 0x16c31041c18982 0x10b4205887e853f 0xc8c1ab8272854f 0xc0c1d7847d06c6)) (q (w 0x1ac006427388de 0x3740c8406580ca 0xe7a0c8c44105ba 0x16142eb416782ce) (w 0x76c24d416382c6 0x50401f860483b7 0x1f6c1f183e48567 0x20142bf42bd845e))) (q (q (w 0x21c1678409057e 0xadc37981df07ce 0x171400a822f100e 0x58c20242c7861a) (w 0x8140b3836a82c7 0xb342e883b082cf 0x120c270842685df 0x101c08581090556)) (q (w 0x42628a84410e76 0x42e0b0891d0455 0x72428981631235 0x8841be810b0152) (w 0xb940fb828f0b46 0xadc0a081df1176 0x10c40d2833282c3 0x1124450414b8296)))))) (q (q (q (q (q (w 0x12fc4b0416383be 0x158c0b184a0834b 0xc342e28015045e 0x3f4062806482c7) (w 0x1ec0ad809c81fb 0x3a42b8407b828e 0x27600a80ab086e 0x57e0af80e983da)) (q (w 0x7262c7895d0abd 0x22bc01c8041019d 0x66c238817d0ec2 0x2240ec8212819f) (w 0x84e26e819705be 0x1522110c34b10ed 0xb3405882ff1156 0xa3e47a88f707a6))) (q (q (w 0x9720c8c5570321 0x9bc0ba42ab8f36 0x6ca137c4f702eb 0x8bc24c41b384ca) (w 0xb3c15b81a084cb 0x32c0a541a185a2 0x16e420f89ca8297 0x25542cc81b30532)) (q (w 0x213c1be82b105a2 0x50c183821f0552 0xac621b85c48367 0xbe633b87030bf9) (w 0xa8c4c880e505e5 0x17842c085ab05fe 0x2c43e280b30792 0xccc1aa89b105f2)))) (q (q (q (w 0x50400884170362 0x14541c986570c1e 0x76c41b40b3845e 0x76e0a0822f100e) (w 0x202c31482d30ca1 0x201c0ed80a70bf2 0xabc31741db845e 0x50400881db059e)) (q (w 0xcb419786570c1e 0x110432583930166 0xf7a008c6850c72 0x4640d886650696) (w 0x2ce28a849d056a 0x10cc1f980590bfa 0x2ca0edc39308aa 0x1bf42be40b3882e))) (q (q (w 0x1d5a151c2ff063a 0xb342a681db0166 0x248a059c1410a2a 0x245c19041db80b2) (w 0xf2417f81db01de 0x1c3414d80b1016e 0x2cc3ea890d03ae 0xe4c30781410cae)) (q (w 0x14042ab86390022 0x2ce32584410d0a 0x3205bc2b10619 0x183a031c06300d2) (w 0x16bc194429b8d0a 0x44163865e855f 0x18e432b829b0282 0xfcc1f084228023))))) (q (q (q (q (w 0xf9c1d6845508a6 0x21c09485248563 0x5bc12e82ad1176 0x143c26b868d0ca2) (w 0xb342a4854b09ee 0x25d41af41298282 0x4a40fc890d03ae 0xac41bf83770546)) (q (w 0x441a8865f07ce 0xa6c0a086570882 0x1942008c64b0166 0x135c09d868d0212) (w 0x1cec45182ff06da 0x195c16e80dd0732 0x64400883930a2a 0x4622080110a02))) (q (q (w 0x10cc009800503b5 0xde2002c37706ba 0x3bc21985670546 0x10ba009c39301da) (w 0xe4c15383c106c2 0x23f2008c0110796 0xd2c3fd40b382e2 0x234c0d882c10666)) (q (w 0x37620180110a2a 0xb3405886810c71 0x136c18580d30792 0x376008839301ba) (w 0x9fc3d481d301d1 0x18142e282b70d86 0x14042ab84930c26 0xb3c002857e81d3)))) (q (q (q (w 0x7dc0ea808707ce 0x5042e28627056e 0x18e41c9865f0722 0x374342801101d2) (w 0x5fc04240058c96 0x2c434086fb059a 0xe4c26d830b0792 0x7d40d8838a810b)) (q (w 0x21e1c983cb0be6 0x32002c0050022 0xf2413d83110486 0x64206ec19b01ae) (w 0x42628080e98a3a 0x4a63fd82f70ae9 0xb0400684cf020d 0xf2416d82d50622))) (q (q (w 0x14541c980d701ba 0x4420181290806 0x142808191000a 0x374185839881bb) (w 0x1a6c00280110726 0xbdc1994005800a 0x6c435887fb001a 0x441c98863014a)) (q (w 0x56c0494005800a 0x34114806900ee 0x4bc16b80d506e6 0xf2426d80db0246) (w 0x1426d80d30616 0x4404380110726 0x23dc2e08294800b 0xe4c28a86390cae))))))) (q (q (q (q (q (q (w 0x195a008c65f000a 0x155c0028639051e 0x46008851d0a02 0x17c413f87030ead) (w 0x197c30784030282 0x441c98639010a 0x463258685000a 0x18e430781a1046d)) (q (w 0x460088685000a 0x17c420b82a30ffd 0xe4c32f860f0282 0x192c008800501a2) (w 0x4a008c0110212 0x1402e81410326 0x1a6008829b0c72 0x2bc042c5770b61))) (q (q (w 0x284151800105e6 0x1d1c2f887390026 0x1a4068860e8027 0xe4c01f8012810f) (w 0xeb4001847500ba 0x440348087000a 0x1622085910c96 0x1232008c02b0641)) (q (w 0x5dc284401382fa 0x1a60a382a08057 0x21e1b685510129 0x24e212842b023d) (w 0x3204ac3cd0cb9 0x1104051885f053a 0x17f40a380868147 0x10f41e280b10cee)))) (q (q (q (w 0x195400e80210012 0x28c1c983a70b4e 0x197401d80950432 0x1172043c6850c1e) (w 0x9141914095850a 0x4e23880128147 0xcac32c813113bd 0x504096841f11da)) (q (w 0x2660f18098815f 0x11c40cd817d0949 0x3561f380ae81a3 0x20ea06dc2fb0379) (w 0x19407a40dd85b2 0x32c0a2891f01eb 0xbdc1c240cb83c2 0x1dc0b48367004a))) (q (q (w 0x3203bc15b037e 0x25c03241018202 0xf5c0f08886820f 0x31e06380648213) (w 0x1d2c2f480970225 0x44e29183d702a6 0x1a208fc75708a5 0x3e2034c07500ee)) (q (w 0x3f60a2807781fa 0xea2091c1450f49 0xb341b7885d1196 0x1a2c1c4841b10ce) (w 0xec32b8715054a 0x20042fc41298cbe 0x185c11e885d032a 0xa9434583890056))))) (q (q (q (q (w 0x18e40d387150a2a 0x191432f84170252 0x192a015c65d010e 0x9ea097c02b0776) (w 0xdbc105865111d2 0xe2444a8617055a 0x1c5428a899d05ba 0x18e4015812f0162)) (q (w 0x191432f84170252 0x3f2015c0870cba 0x1c5424240fd826e 0x197c20b802b11be) (w 0xae32e84d30cba 0x1a2094c8270331 0x51c48f812900c6 0x19740d3802b0a3a))) (q (q (w 0x2bc08e859880d3 0x113405480a70abe 0x8bc4d18603100e 0x194208ec141056e) (w 0xfdc0598529097e 0x13402c80af0bfa 0x20dc0538291008e 0x2e406a40af856e)) (q (w 0x4a405780b3816a 0x47431c81a7123e 0xec32b802b0282 0x2be04386450cba) (w 0xfcc31c8069023d 0x50405784510df2 0x197401d86570f0a 0x1a632580870c8a)))) (q (q (q (w 0x2be0a080b30775 0x144407683f7136d 0x50411f892708a2 0xac057c05d015e) (w 0x1a432580870c8a 0x1a61ec80fc8057 0x197430788df01f9 0x40409940b38056)) (q (w 0x1d5c497808b040e 0x11c19988310886 0x19440a280f70526 0x8bc45f88c10162) (w 0x48c31c40478c1e 0xec32b80b3008e 0x734043864b0c8a 0xac32e88df0c1e))) (q (q (w 0xac269865c8057 0x11e41782828057 0x26ea043c44706b5 0x32059c2690532) (w 0x107c18440b5872e 0x5042ea40b9883a 0x2a405381fb11c2 0x62405d886704d6)) (q (w 0x1b6413840d5845e 0x19141c881df02c2 0x504015865f000a 0x14322804f01aa) (w 0x77432d40d58056 0x13c057865e81fb 0xac00280d50c8a 0x142d98644815f)))))) (q (q (q (q (q (w 0xbca080c02b01ab 0xc242d682450e56 0xf9c288812d0b7a 0x40432281410606) (w 0x2be01580af000a 0xac08ec0050c89 0x183c057864a823f 0x1e042068092815f)) (q (w 0x146c0ad816a8127 0x23c4005803d072a 0x98c457872109b6 0x11c414b817d01a2) (w 0x394023400b8336 0x11e002802a807b 0x2c41fc83ef0cf5 0x260c00386c50b96))) (q (q (w 0x4c32881eb08f6 0x13bc11981550336 0x18e425e8341045a 0x564115824b049e) (w 0x197c15b86570312 0xc82003c02b009e 0x4c36f865108f6 0x23840f883b7009a)) (q (w 0xbc0aa814900a6 0x195c05d85c50df6 0x1034027865f056e 0xac00380a70152) (w 0x2bc22280470c8a 0xfac1f8804880a7 0x22bc2fe8027027e 0x1944238817d0016)))) (q (q (q (w 0x1914027865f056e 0xfe2005c19b0056 0x161c2e78477071e 0x20bc118891b1252) (w 0x16433b804905da 0x209a013c2b7027e 0x1ec150856100ea 0x5241098063041a)) (q (w 0xfac0134049886a 0x247c0d880490bfa 0x29c02986390016 0x111420680070152) (w 0x2bc027865f0cae 0x1e01580470c8a 0x4c42c385db038d 0x2e479824102f2))) (q (q (w 0x262013c1a312a5 0x1d419981270116 0x9c00680790e3a 0x7c40d882dd041a) (w 0x52448f840d0bfa 0x18e412682b709c6 0x13c32f80070016 0x140432b80470c8a)) (q (w 0x28a003c02b015e 0xfe447585c906ae 0x1b7c29383410a56 0x18e416e84350592) (w 0xc0c32f818b056e 0x2bc222811f009e 0x181a003c02b000e 0x1c307400b800a))))) (q (q (q (q (w 0x9e002863e800f 0x482024c0710c79 0x24da029c2bb01be 0x180437280bd02ba) (w 0x1a4202cc2bb0efe 0x543e781ad0fa6 0x8bc3bf830d0b8a 0xce40434071856e)) (q (w 0xc0c33788d11022 0x1e6043891280eb 0x1ee18187430496 0x10a4471807912d1) (w 0x1d403d80a10606 0xc7c19f85288117 0x60204cc37b07ee 0xc0c1178059076e))) (q (q (w 0xca41d9853480b3 0x167c2d88303123a 0x17641ab82ae8147 0xce429581c70472) (w 0x29e18185871252 0x2a610b81ff05c5 0x179429384d90769 0x28c2cf83270672)) (q (w 0x60a051c303014e 0x14c43cf86c705e2 0xa2c36140a38146 0x76404d40a78dca) (w 0x2be1fb84ba8137 0x42a068c4210ff9 0x334003405380a6 0x9c01540cd8c8a)))) (q (q (q (w 0x7840674027819a 0x1c0848638819b 0x23840198010819f 0x1b940f680150a5e) (w 0x1b0c01780bf05a6 0x8bc328865f056e 0x192c1eb804f019e 0x460158007004e)) (q (w 0x18e2017c10701ed 0x9c1d68011019a 0xd941c34033800e 0x1a241f9846300da) (w 0xbd42948679029a 0x554009848f097a 0x140432f82b70b8a 0xa5c027847102fa))) (q (q (w 0xeb4066802b07ae 0x192c0088033000e 0x3e40034033804e 0x1c084864a80db) (w 0x534344802e817f 0x18dc11785cd05f6 0x3f415b8011017e 0xeb4015803307ae)) (q (w 0x4600380270c96 0x9e00380cb0c61 0x18e4017c0cb000d 0x1c07181628067) (w 0x38c2e2830d02be 0x197c05fc011000e 0xcc0158493009e 0x10a41254033823e)))))))) (q (q (q (q (q (q (q (w 0x33600380e30492 0x5400380e30941 0x56117824b0492 0x167c2dc80af0349) (w 0xb3c4aa841f083a 0xb4c15b80b7002a 0x1c071880702c6 0x29a05bc0bf045e)) (q (w 0x242c37282e903aa 0x2e4476832b0b0a 0x8bc403844b06f6 0xaf2053c41d083e) (w 0x268419e808708de 0x107c053810d063e 0x21e181800701c6 0x1b4c1c780730219))) (q (q (w 0x201c04386631222 0x1c07180b701fa 0x1ce015822f0066 0x1c071805900e1) (w 0x19407540598022 0x46c39f83ab0042 0x5341eb82ad03de 0x10a41344065800e)) (q (w 0x8bc125800701c6 0x262c17740718dca 0x1dfc181806500e2 0x44015804f00b2) (w 0xac08e80730c96 0x3ec063806c8023 0x21040dd4059800e 0x19612481550a5e)))) (q (q (q (w 0xcc00380cb0c6d 0x1b605c866e8067 0x11e40668231031d 0x1e7c23e81fd00da) (w 0xadc23781c1118e 0xbcc04280aa80db 0x605080010052 0x22c066807901a1)) (q (w 0x1d404c807b0002 0x1b400380e30606 0xa60088033056e 0x19413c84ef1211) (w 0x1bd41728215059a 0x18e40f08059027a 0xf5c15b879f02fe 0x20fa02cc303000e))) (q (q (w 0xbac17a831f0cf2 0xf5c2918153081a 0x16418180070c6a 0xa432580070212) (w 0x122014c0110066 0xac0088029005e 0xa400880268053 0x192a008c02b000a)) (q (w 0x23f40064027869e 0x122c04e809f0b7e 0x1b942fa864102aa 0xadc18682a90fae) (w 0x994023800701c6 0xcec45e40298022 0x2bc05981af12c2 0x10a42cf841f0df6))))) (q (q (q (q (w 0x212c16882cf002a 0x38c11b82b7061a 0x8bc3de8265000e 0x440d580290022) (w 0x5601585010202 0xa6008802d000d 0x6ac01380150c71 0xac0088501000e)) (q (w 0x9e2b58104802b 0x44325853d0201 0x252400080c0805b 0x26405180530436) (w 0x98418180750152 0x1c07182b7002a 0xa82000c011023e 0x105417a807d0b42))) (q (q (w 0x195c23882dd0296 0x192c08084750002 0xac08f804f002a 0x6003802d02a2) (w 0xadc00080290ca1 0xb8a000c11f0202 0xdc13d82cd0f2a 0x3408984fd06b2)) (q (w 0x25c17d83a50bd2 0x4400a8523081a 0x41eb8101056e 0xf5c1e78651000e) (w 0x40808011000e 0x415a86648003 0x230c14c849e800f 0xc0c3ec82d10762)))) (q (q (q (w 0x20a2008c0bb0602 0x411d8699068a 0xa610081c2802b 0xc0c07680170079) (w 0x5e02e805f0e8e 0x32015c0010051 0x35432e402d814a 0x561408014805f)) (q (w 0x432f83db005d 0x4102834e805f 0xde00084128067 0x5f40098221091d) (w 0x40b7802f0a3a 0x18a435883a8807b 0x59c0d880479362 0x8140b783bd0786))) (q (q (w 0x11c1cf40538002 0x41de83c30362 0x15c4588110808f 0x6c401386290d62) (w 0x9bc16b40598002 0x110c26d80d30a8a 0xae404c405980b2 0x13642ef85e50b36)) (q (w 0x107c20e81e705a2 0x61c48783030f1a 0x51402c85fc80bf 0x6cc02f86570002) (w 0x474222851d0aae 0x94a02cc02f00a6 0x1d143dc84fd09be 0x1174199840d1072)))))) (q (q (q (q (q (w 0x423883fd07ae 0x1b7449c80f680cb 0x1f7422b846d0162 0x124c1818223029a) (w 0x195c032864a80db 0xf5c22e851d00da 0x47402c864b005e 0x1ddc136405380a6)) (q (w 0x14c32e4059864a 0x18c04d40538c1e 0x10d420682470232 0xa32031c001029e) (w 0x4e412c80e10082 0x46416f808911a6 0x53c21a840d048e 0x7242de40418002))) (q (q (w 0x1444076800f009a 0xa64008814107ce 0x474017800f8176 0x32026c64b00a6) (w 0x1644322406584ee 0x794032406d809a 0xd2c43784d5050e 0x4c14b803d04ae)) (q (w 0x53c32b847102fa 0x147433b85fd0316 0xbc05d844502de 0x134029806d0002) (w 0xf610680628027 0x102009c0130cb9 0x17f4325865708e2 0x4fc1d680e304c2)))) (q (q (q (w 0x47445984110282 0x14c07182610412 0x40b240138026 0x4e009865c809b) (w 0xa600080290c09 0x40b783c70c71 0x6e430340298052 0x14e00980050002)) (q (w 0xee2031c0130c71 0x13144a040658002 0x4b42dc857f0bb2 0xd541f3830703f2) (w 0xa4c0e683330566 0x1834181802f08ea 0x4107802900ca 0xeb4325806507ba))) (q (q (w 0xa6029801300c6 0x183c028c00100a1 0x132014c0630052 0xa7406b405382fe) (w 0xb12032c3cb0126 0x1b6000823b033a 0xc4c013806f0089 0x74406e819d011a)) (q (w 0x52420681170206 0x5c32b406f81b2 0x11d408e8001007e 0xa4031802b041e) (w 0xee431d40178002 0x184400080170026 0xac31d4029802e 0xba015c0170026))))) (q (q (q (q (w 0x18ec323806501d2 0x32031c0170026 0xccc03689b101b6 0xa4c0e6891f06d6) (w 0x18ec16e823b02ea 0xf740008013002e 0xa407183ad088a 0xaac006406580c6)) (q (w 0x247c206823b00de 0x211a036c0010292 0x103441d81350406 0x15c37e80950292) (w 0x25416a867900da 0x38c107823b02ea 0x18c1d6802b00ba 0x4c31d803f0052))) (q (q (w 0x400b80650c9a 0x10fc42f802c8027 0x4009829d0526 0x123200bc013079a) (w 0xf4417382f510ee 0x97c000802f0a3a 0x4c0b7804302ee 0x5c32240298002)) (q (w 0x14ec0c285fc802f 0xa43078001053e 0x31401a402b8026 0x14ec0a2804701f2) (w 0x4c01d802b0c1a 0x22cc00988df0002 0xec32b8029002e 0x4a00bc6390026)))) (q (q (q (w 0x4e0008017002a 0x56006806b0389 0x96a00bc00102e5 0x412e40298002) (w 0xb600082268057 0x8ea017c0010159 0x412840358002 0x18e0008254808f)) (q (w 0xb0a02bc00100ad 0x416540658002 0x1b600087f280d7 0xc52001c0010005) (w 0x418d406f8002 0x1ce000836a80e3 0x39a03ac0010745 0x414640798002))) (q (q (w 0x1f6000853a80f7 0x10a042c0010231 0x410240438002 0x2260008258810f) (w 0xfa045c00102d9 0x4100403f8002 0x24e0008166811b 0x4aa04ac00104e9)) (q (w 0x413e40978002 0x26e00082b28133 0x32000c0010555 0x22c014402d805a) (w 0x2340ca88a6813b 0x1541788018813f 0x15cc0e7856f005e 0x6605e85990b3a))))))) (q (q (q (q (q (q (w 0x1842017c06b02f5 0x12431d406b8512 0x28e2d9865c8093 0x1bc48f8827013d) (w 0x1be0468035013a 0x1de0a683d700ed 0x401581e902f5 0x73a000c0130236)) (q (w 0x13f4000405580aa 0xbc01440018fc2 0x6c01540298026 0x10c04386108037) (w 0x2360098650805f 0x1d4043800b005d 0x1ac04380748017 0x20da005c65f0016))) (q (q (w 0x62c461836300da 0x1240c680bb0606 0x2c046811d075a 0x72c0f281a88017) (w 0x200c42e8009003a 0x1d424e8007008e 0xe4c27f84b50026 0x198428a849308e6)) (q (w 0x28c009800b0c8e 0x260408024800f 0x15fa005c11d0cb9 0x961fa80af043a) (w 0x9422880311265 0x113424b876d06fa 0x227a012c14308de 0x4341bb83090172)))) (q (q (q (w 0x96237847d004a 0x9432580330c1d 0x96046800b000e 0x9601280710c09) (w 0x62a017c0770c95 0x1c01282730022 0x3d2003c00b011a 0x1532005c145006e)) (q (w 0x1bc00340118cfa 0x22c25a8014800f 0x2c34480c9018a 0x9fa00ac013010e) (w 0xb7c26e8197077e 0x542ab80930016 0x4740278445010e 0x212005c087005e))) (q (q (w 0x2c30740158426 0x192401e85fa8017 0x3f40d8800f0cee 0x197a012c0bb000a) (w 0x542fe400f801e 0x9405d840d0cee 0x13c003800f0c96 0x197431c800b023a)) (q (w 0x2e034800780de 0x121c2d380950ca9 0x3e1c9875b0432 0x6f41d589b10d61) (w 0x2e005860e802b 0x1f0c322878508c9 0x195c32f87150a2a 0x3a012c03b0c72))))) (q (q (q (q (w 0x3e009803b079a 0x1c02180250015 0x4b41808308804b 0x11f400786450176) (w 0xec328865708de 0x2c01280130282 0x2e31c80070086 0x10c00588150c95)) (q (w 0xfa4003c06f000e 0x2c49982be8017 0x1444226830707ce 0x15c013400b800e) (w 0x961fd8002801f 0xbf401083ed0185 0xccc10183a90a32 0xa2010c0130d62))) (q (q (w 0x3cc0338061005a 0x18cc0db4027800e 0xdfc10f878b07e6 0xa6003805b1342) (w 0x143c02c83f305c1 0x110c06185210022 0x2c434480970716 0x67a008c1b1009e)) (q (w 0x4c05a85a70072 0x5402b801a805b 0xb43bc801d09fa 0x460a2801101ee) (w 0x6428982cf0469 0x4540f984c101fe 0xd3415680570a3e 0x197c1d487e105d6)))) (q (q (q (w 0x4c0038335009e 0xac17f807a802b 0x6627e84f90a2e 0x5635880150665) (w 0x6e221808f0e9d 0x7cc260853f0165 0xab402b851f11ca 0x1f8419a829905d6)) (q (w 0x1ac419980150752 0x13c32f80190036 0x3401481450362 0x560098689006e) (w 0xccc133817f06e1 0xac041822d09f6 0xb3416f82d700ae 0x1a2401b800d002a))) (q (q (w 0xbdc00440158362 0x1d3c10880728013 0x30c29080f10132 0x5140108443012a) (w 0x103c1d080788033 0x6416f82d700fe 0x51400280150012 0x197c325800b0022)) (q (w 0x1542de4009809e 0x5fc0ab81b504da 0xdcc02282cd06ea 0xc3c047801b097e) (w 0x1ac43e083550886 0x7a4006807907e6 0x1a240bd80370396 0x4c0038155028a)))))) (q (q (q (q (w 0x18c092857a801b 0x514458811b0a9a 0x5c16b801f0046 0x43c0788088802b) (w 0x2444d8875f0272 0xb5c00a86b10886 0x24006801700e6 0x192c0058011028a)) (q (w 0x2004c04f0cbe 0x132000c0070026 0x3b405080030096 0x4c003874700ba) (w 0x19401d82248007 0x183c08e88dd0cba 0xe2a006c0070026 0x24bc00880b509b6))) (q (q (w 0x3a008c0130362 0x22007c4db09ba 0x2c008800f004e 0x6cc0a286570bfa) (w 0x194428080a300be 0x1c325800d0c1e 0x89439640098026 0x2432e803b00fa)) (q (w 0x9400380130c1e 0x2600980070c96 0x264a005c0710c1d 0xd400180ed02fe) (w 0x38c04d805d0c72 0x1c32580090016 0x19f446980568007 0x195c21a840d0002)))) (q (q (w 0x341eb814d1182 0x4c00386510c1e 0x3c16f85208003 0x10d42068041010a) (w 0x3b433b813d0bfa 0x82445980bb0cae 0x38c2808005023a 0x1c31c800100ba)) (q (w 0x2c402986c48003 0x3bc076804b0142 0xfc028860f00ba 0x197408e8001006a) (w 0x3800309a6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h56 h58 h59 h64 h74 h78 h79 h96 h100 h106 h120 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733669 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1156 85),(R u78 Z2359 78),Z3922⟩,⟨(R u78 Z291 78),Z1424,(R (R (R Z2565 u52 52) u58 58) u178 178),(R u78 Z291 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1770 36),Z3052,(R u79 (R u78 Z645 78) 79)⟩,⟨Z941,Z2046,Z3488,Z941⟩⟩,⟨⟨(R u65 Z68 65),(R Z1205 u56 56),(R (R Z2406 u15 15) u63 63),Z4031⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),Z2639,(R u1 Z408 1)⟩,⟨(R u79 Z755 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3178,(R u79 Z755 79)⟩,⟨Z981,(R u106 Z2154 106),Z3545,Z981⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1274 121),(R u127 (R u79 Z2427 79) 127),Z4125⟩,⟨(R Z533 u15 15),(R u78 Z1536 78),Z2771,(R Z533 u15 15)⟩,⟨(R u32 Z796 32),(R u37 Z1913 37),(R u127 Z3247 127),(R u32 Z796 32)⟩,⟨Z1039,(R Z2217 u123 123),Z3668,Z1039⟩⟩,⟨⟨Z172,Z1341,Z2482,Z4165⟩,⟨Z562,(R u32 Z1609 32),(R u127 Z2852 127),Z562⟩,⟨Z903,(R u101 Z1985 101),Z3322,Z903⟩,⟨(R u85 Z1103 85),(R u37 Z2278 37),Z3821,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),(R u106 Z2366 106),Z3931⟩,⟨(R u79 Z334 79),Z1434,Z2586,(R u79 Z334 79)⟩,⟨(R u78 Z700 78),(R Z1791 u33 33),(R (R Z3100 u122 122) u123 123),(R u78 Z700 78)⟩,⟨Z946,(R (R Z2062 u100 100) u120 120),Z3496,Z946⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1233 u96 96) u120 120),(R u79 Z2412 79),Z4041⟩,⟨Z473,(R u85 Z1493 85),(R Z2645 u123 123),Z473⟩,⟨(R u79 Z761 79),(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z761 79)⟩,⟨(R Z988 u81 81),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3613,(R Z988 u81 81)⟩⟩,⟨⟨Z146,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,Z4134⟩,⟨(R u79 Z543 79),(R u78 Z1546 78),Z2796,(R u79 Z543 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1936 101),(R u127 (R Z3260 u123 123) 127),(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2222 u123 123),Z3745,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z179,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2486,Z179⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2925 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z921,(R u101 Z1995 101),Z3327,Z921⟩,⟨(R u85 Z1108 85),(R u37 Z2290 37),Z3866,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R u78 Z2371 78),Z3937⟩,⟨(R u79 Z346 79),(R Z1441 u96 96),(R Z2592 u122 122),(R u79 Z346 79)⟩,⟨(R u78 Z713 78),Z1811,(R u57 Z3111 57),(R u78 Z713 78)⟩,⟨(R Z959 u17 17),(R u57 Z2080 57),Z3505,(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R u127 Z2416 127),Z4055⟩,⟨Z512,(R u32 Z1504 32),Z2682,Z512⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),(R Z3206 u122 122),(R u79 Z771 79)⟩,⟨Z1001,Z2188,Z3641,Z1001⟩⟩,⟨⟨Z155,Z1316,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4144 u56 56) u120 120)⟩,⟨Z548,(R u32 Z1558 32),(R (R Z2801 u117 117) u120 120),Z548⟩,⟨(R u78 Z814 78),(R u101 Z1941 101),(R u127 Z3293 127),(R u78 Z814 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2256,Z3752,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z193 u100 100),Z1375,(R u121 Z2516 121),(R Z193 u100 100)⟩,⟨Z601,(R u36 Z1728 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z601⟩,⟨Z925,(R u101 Z2000 101),Z3412,Z925⟩,⟨(R u85 Z1112 85),Z2325,Z3901,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u32 Z1190 32),(R u78 Z2375 78),Z4024⟩,⟨Z403,(R u21 Z1449 21),(R (R (R Z2618 u52 52) u59 59) u179 179),Z403⟩,⟨(R u78 (R Z722 u74 74) 78),(R (R Z1815 u97 97) u100 100),(R u127 (R u121 Z3143 121) 127),(R u78 (R Z722 u74 74) 78)⟩,⟨Z970,(R u121 Z2102 121),Z3521,Z970⟩⟩,⟨⟨(R u65 Z118 65),(R Z1256 u17 17),(R u79 Z2421 79),(R (R Z4061 u56 56) u120 120)⟩,⟨Z521,(R u32 Z1515 32),(R (R Z2698 u100 100) u120 120),Z521⟩,⟨(R u79 Z775 79),(R u37 Z1907 37),(R u127 Z3239 127),(R u79 Z775 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3661,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1337 u74 74) u122 122),Z2469,Z4151⟩,⟨(R u79 Z555 79),(R u79 Z1596 79),(R (R (R Z2830 u53 53) u56 56) u63 63),(R u79 Z555 79)⟩,⟨Z898,(R u37 Z1960 37),Z3317,Z898⟩,⟨(R u21 Z1080 21),(R u106 Z2265 106),Z3816,(R u21 Z1080 21)⟩⟩,⟨⟨Z286,(R Z1392 u123 123),Z2551,Z286⟩,⟨(R Z614 u74 74),Z1757,(R u121 Z2942 121),(R Z614 u74 74)⟩,⟨(R Z930 u81 81),Z2020,Z3422,(R Z930 u81 81)⟩,⟨(R u21 Z1133 21),(R (R Z2351 u14 14) u42 42),Z3910,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1157 85),(R u106 Z2361 106),Z3923⟩,⟨(R u78 Z293 78),Z1428,(R (R (R Z2567 u52 52) u58 58) u178 178),(R u78 Z293 78)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1773 36),Z3096,(R u79 (R u78 Z647 78) 79)⟩,⟨Z943,Z2052,Z3489,Z943⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R (R Z2408 u15 15) u63 63),Z4032⟩,⟨(R u65 Z446 65),(R u85 Z1482 85),(R Z2641 u123 123),(R u65 Z446 65)⟩,⟨(R u79 Z756 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z756 79)⟩,⟨Z982,(R (R u106 Z2164 106) u122 122),Z3546,Z982⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1277 121),(R u127 (R u79 Z2428 79) 127),Z4126⟩,⟨(R Z538 u15 15),(R u78 Z1543 78),Z2773,(R Z538 u15 15)⟩,⟨(R u32 Z797 32),(R u101 Z1932 101),(R u127 Z3257 127),(R u32 Z797 32)⟩,⟨Z1040,(R Z2219 u123 123),Z3670,Z1040⟩⟩,⟨⟨Z173,Z1352,Z2483,Z173⟩,⟨Z565,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2855 u117 117) u120 120),Z565⟩,⟨(R Z906 u17 17),(R u101 Z1986 101),Z3323,(R Z906 u17 17)⟩,⟨(R u85 Z1104 85),(R u37 Z2281 37),Z3823,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u106 Z2367 106),Z3932⟩,⟨(R u79 Z335 79),Z1435,(R Z2588 u122 122),(R u79 Z335 79)⟩,⟨(R u78 Z701 78),Z1808,(R (R Z3101 u122 122) u123 123),(R u78 Z701 78)⟩,⟨Z954,(R (R Z2063 u100 100) u120 120),Z3498,Z954⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1234 u96 96) u120 120),Z2413,Z4043⟩,⟨(R (R Z481 u14 14) u42 42),Z1496,(R Z2646 u123 123),(R (R Z481 u14 14) u42 42)⟩,⟨(R u79 Z762 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3200,(R u79 Z762 79)⟩,⟨Z989,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3632,Z989⟩⟩,⟨⟨Z149,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u79 Z544 79),(R Z1548 u96 96),Z2797,(R u79 Z544 79)⟩,⟨(R u79 Z808 79),(R u101 Z1937 101),(R u127 (R Z3262 u123 123) 127),(R u79 Z808 79)⟩,⟨(R u85 Z1060 85),(R u106 Z2250 106),Z3746,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2487,Z181⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1712,(R u57 Z2926 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z922,(R u101 Z1996 101),Z3328,Z922⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z3868,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1180,(R u106 Z2372 106),Z3938⟩,⟨Z400,(R Z1442 u96 96),Z2594,Z400⟩,⟨(R u78 (R Z718 u74 74) 78),(R (R Z1812 u97 97) u100 100),(R u57 Z3112 57),(R u78 (R Z718 u74 74) 78)⟩,⟨(R Z962 u17 17),(R u121 (R u106 Z2093 106) 121),Z3506,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u79 Z2417 79),Z4056⟩,⟨Z515,Z1507,Z2688,Z515⟩,⟨(R u79 Z772 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3207 u122 122),(R u79 Z772 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3642,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z156 36),Z1319,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4145⟩,⟨(R u79 Z550 79),(R (R Z1579 u15 15) u63 63),(R (R Z2802 u117 117) u120 120),(R u79 Z550 79)⟩,⟨(R u78 Z816 78),Z1957,(R u127 Z3296 127),(R u78 Z816 78)⟩,⟨Z1076,Z2259,Z3756,Z1076⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z1389 u123 123),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z271 u5 5) u14 14)⟩,⟨Z611,(R (R Z1737 u33 33) u42 42),(R u121 Z2939 121),Z611⟩,⟨Z926,Z2009,Z3415,Z926⟩,⟨Z1129,Z2329,Z3902,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1193 32),Z2382,Z4025⟩,⟨Z404,(R u21 Z1458 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z404⟩,⟨(R u78 (R Z723 u74 74) 78),(R u36 Z1822 36),(R u127 (R u121 Z3144 121) 127),(R u78 (R Z723 u74 74) 78)⟩,⟨Z971,(R u121 Z2106 121),Z3522,Z971⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1265 121),(R u127 (R u79 Z2424 79) 127),Z4062⟩,⟨Z522,Z1518,(R (R Z2699 u100 100) u120 120),Z522⟩,⟨(R u79 Z776 79),(R u37 Z1908 37),(R u127 Z3240 127),(R u79 Z776 79)⟩,⟨Z1036,Z2201,Z3663,Z1036⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1338 u74 74) u122 122),Z2471,Z4152⟩,⟨(R u79 Z556 79),(R u127 Z1597 127),(R u127 Z2849 127),(R u79 Z556 79)⟩,⟨Z899,(R u37 Z1961 37),Z3318,Z899⟩,⟨(R u21 Z1081 21),Z2268,Z3817,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1393 u123 123),Z2560,(R u78 Z287 78)⟩,⟨Z616,(R u106 Z1758 106),(R u121 Z2943 121),Z616⟩,⟨(R Z932 u81 81),(R u36 Z2022 36),Z3424,(R Z932 u81 81)⟩,⟨(R u21 Z1140 21),(R (R Z2354 u14 14) u42 42),Z3911,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1159 85),(R u106 (R u78 Z2362 78) 106),Z3924⟩,⟨(R Z296 u69 69),Z1429,Z2579,(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1774 36),Z3097,(R u79 (R u78 Z648 78) 79)⟩,⟨Z944,(R (R Z2058 u100 100) u120 120),Z3491,Z944⟩⟩,⟨⟨(R Z87 u74 74),Z1220,Z2409,Z4034⟩,⟨(R Z455 u74 74),(R u85 Z1488 85),(R Z2642 u123 123),(R Z455 u74 74)⟩,⟨(R u79 Z757 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z757 79)⟩,⟨(R Z983 u81 81),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3557,(R Z983 u81 81)⟩⟩,⟨⟨Z139,(R Z1282 u81 81),Z2435,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u79 Z539 79),Z1544,(R (R Z2776 u53 53) u56 56),(R u79 Z539 79)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1933 101),(R u127 (R Z3258 u123 123) 127),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1041,(R Z2220 u123 123),Z3742,Z1041⟩⟩,⟨⟨Z175,Z1358,Z2484,Z175⟩,⟨Z567,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2923 57),Z567⟩,⟨(R Z908 u17 17),(R u101 Z1987 101),Z3325,(R Z908 u17 17)⟩,⟨(R u85 Z1106 85),(R u37 Z2284 37),Z3825,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),(R u106 (R u78 Z2368 78) 106),Z3933⟩,⟨(R u79 Z343 79),Z1436,(R Z2589 u122 122),(R u79 Z343 79)⟩,⟨(R u78 Z705 78),Z1809,(R (R Z3102 u122 122) u123 123),(R u78 Z705 78)⟩,⟨Z956,Z2064,Z3500,Z956⟩⟩,⟨⟨(R u1 Z92 1),Z1235,(R u127 Z2414 127),(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R Z482 u14 14) u42 42),Z1500,Z2675,(R (R Z482 u14 14) u42 42)⟩,⟨(R u79 Z763 79),(R u101 Z1889 101),Z3204,(R u79 Z763 79)⟩,⟨Z990,Z2170,Z3635,Z990⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z4138⟩,⟨(R u79 Z545 79),Z1553,Z2798,(R u79 Z545 79)⟩,⟨(R u79 Z810 79),(R u101 Z1938 101),(R u127 (R Z3263 u123 123) 127),(R u79 Z810 79)⟩,⟨(R u85 Z1062 85),(R u106 Z2252 106),Z3747,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2488,Z184⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1724 36),(R u57 Z2927 57),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z923,(R u101 Z1997 101),Z3352,Z923⟩,⟨(R u85 Z1110 85),(R u101 Z2317 101),Z3895,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,(R u106 (R u78 Z2373 78) 106),Z4017⟩,⟨Z401,(R Z1445 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z401⟩,⟨(R u78 (R Z719 u74 74) 78),(R (R Z1813 u97 97) u100 100),(R u127 (R u121 Z3132 121) 127),(R u78 (R Z719 u74 74) 78)⟩,⟨Z967,(R u121 (R u106 Z2096 106) 121),Z3517,Z967⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1248 57),(R u127 (R u79 Z2418 79) 127),Z4057⟩,⟨Z516,(R u32 Z1511 32),(R (R Z2694 u100 100) u120 120),Z516⟩,⟨(R u79 Z773 79),Z1905,(R Z3209 u122 122),(R u79 Z773 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3645,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),Z1325,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4146⟩,⟨(R u79 Z551 79),(R u127 Z1592 127),(R (R Z2803 u117 117) u120 120),(R u79 Z551 79)⟩,⟨Z883,Z1958,Z3302,Z883⟩,⟨(R u21 Z1077 21),(R u106 Z2261 106),Z3810,(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1390 u123 123),Z2541,(R u78 Z284 78)⟩,⟨(R Z612 u74 74),(R u106 Z1755 106),(R u121 Z2940 121),(R Z612 u74 74)⟩,⟨Z927,Z2011,Z3418,Z927⟩,⟨(R u21 Z1130 21),Z2332,Z3908,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1196 32),Z2383,Z4027⟩,⟨Z405,(R Z1470 u157 157),Z2626,Z405⟩,⟨(R u79 Z753 79),(R u36 Z1825 36),Z3158,(R u79 Z753 79)⟩,⟨Z979,(R u121 Z2109 121),Z3524,Z979⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1268 121),(R u127 Z2425 127),Z4063⟩,⟨Z528,(R u78 Z1532 78),Z2753,Z528⟩,⟨Z777,(R u37 Z1910 37),(R u127 Z3241 127),Z777⟩,⟨Z1037,Z2205,Z3665,Z1037⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1339 u74 74) u122 122),Z2477,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u79 Z557 79),(R u127 (R u79 Z1598 79) 127),(R u127 Z2850 127),(R u79 Z557 79)⟩,⟨Z900,(R u37 Z1969 37),Z3319,Z900⟩,⟨(R u21 Z1083 21),(R Z2274 u100 100),Z3818,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1422,(R (R (R Z2562 u52 52) u58 58) u178 178),(R u78 Z288 78)⟩,⟨(R Z617 u74 74),(R (R Z1761 u97 97) u100 100),(R u121 Z2944 121),(R Z617 u74 74)⟩,⟨(R Z934 u81 81),Z2026,Z3427,(R Z934 u81 81)⟩,⟨(R u21 Z1142 21),(R u106 Z2356 106),(R (R Z3914 u56 56) u120 120),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1166 85),(R u78 Z2365 78),Z3930⟩,⟨(R u79 Z331 79),Z1430,Z2583,(R u79 Z331 79)⟩,⟨(R u78 Z651 78),Z1785,(R (R Z3099 u122 122) u123 123),(R u78 Z651 78)⟩,⟨Z945,(R (R Z2060 u100 100) u120 120),Z3495,Z945⟩⟩,⟨⟨Z88,(R (R Z1230 u96 96) u120 120),(R u127 Z2411 127),Z4040⟩,⟨Z462,(R u85 Z1490 85),(R Z2644 u123 123),Z462⟩,⟨(R u79 Z759 79),(R u37 Z1873 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z759 79)⟩,⟨(R Z985 u81 81),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3610,(R Z985 u81 81)⟩⟩,⟨⟨Z141,Z1288,Z2437,Z4130⟩,⟨Z541,(R u78 Z1545 78),(R (R Z2777 u53 53) u56 56),Z541⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1934 101),(R u127 (R Z3259 u123 123) 127),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1046 21),(R Z2221 u123 123),Z3743,(R u21 Z1046 21)⟩⟩,⟨⟨Z178,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2485,Z178⟩,⟨Z576,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z2924 57),Z576⟩,⟨Z920,(R u101 Z1988 101),Z3326,Z920⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3854,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R u78 Z2370 78),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u79 Z344 79),Z1440,(R Z2591 u122 122),(R u79 Z344 79)⟩,⟨(R u78 Z707 78),Z1810,Z3105,(R u78 Z707 78)⟩,⟨(R Z957 u17 17),(R u57 Z2076 57),Z3501,(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),(R u79 Z2415 79),Z4047⟩,⟨(R (R Z484 u14 14) u42 42),(R u32 Z1501 32),Z2677,(R (R Z484 u14 14) u42 42)⟩,⟨(R u79 Z767 79),(R u101 Z1891 101),(R Z3205 u122 122),(R u79 Z767 79)⟩,⟨Z992,Z2181,Z3639,Z992⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4139⟩,⟨Z546,(R u32 Z1554 32),Z2799,Z546⟩,⟨(R u79 Z812 79),(R u101 Z1939 101),(R u127 Z3291 127),(R u79 Z812 79)⟩,⟨(R u85 Z1066 85),(R u106 Z2253 106),Z3749,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z192 u100 100),Z1372,(R u57 Z2490 57),(R Z192 u100 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1725 36),(R u57 Z2928 57),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z924,(R u101 Z1998 101),Z3378,Z924⟩,⟨(R u85 Z1111 85),(R u101 Z2322 101),Z3900,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1187 32),(R u106 (R u78 Z2374 78) 106),Z4018⟩,⟨Z402,(R Z1446 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z402⟩,⟨(R u78 (R Z720 u74 74) 78),(R (R Z1814 u97 97) u100 100),(R u121 Z3137 121),(R u78 (R Z720 u74 74) 78)⟩,⟨Z969,(R u121 (R u106 Z2100 106) 121),Z3519,Z969⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),(R u127 Z2420 127),Z4058⟩,⟨Z520,(R u32 Z1513 32),(R (R Z2696 u100 100) u120 120),Z520⟩,⟨(R u79 Z774 79),(R u37 Z1906 37),(R Z3210 u122 122),(R u79 Z774 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3649,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R Z1336 u122 122),Z2464,(R (R Z4150 u56 56) u120 120)⟩,⟨Z554,(R u127 (R u79 Z1595 79) 127),Z2806,Z554⟩,⟨Z894,(R u37 Z1959 37),(R (R Z3316 u96 96) u120 120),Z894⟩,⟨(R u21 Z1078 21),(R u106 Z2262 106),Z3813,(R u21 Z1078 21)⟩⟩,⟨⟨Z285,(R Z1391 u123 123),Z2548,Z285⟩,⟨(R Z613 u74 74),(R u106 Z1756 106),(R u121 Z2941 121),(R Z613 u74 74)⟩,⟨Z929,(R u36 Z2016 36),Z3420,Z929⟩,⟨(R u21 Z1131 21),Z2343,Z3909,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u32 Z1199 32),Z2387,(R (R Z4030 u56 56) u120 120)⟩,⟨Z406,(R u85 Z1475 85),Z2630,Z406⟩,⟨(R u79 Z754 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3166,(R u79 Z754 79)⟩,⟨Z980,(R u106 Z2148 106),Z3525,Z980⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1271 121),(R u79 Z2426 79),Z4124⟩,⟨Z532,Z1533,Z2770,Z532⟩,⟨(R u32 Z794 32),(R u37 Z1911 37),(R u127 Z3246 127),(R u32 Z794 32)⟩,⟨Z1038,Z2214,Z3666,Z1038⟩⟩,⟨⟨Z162,(R (R Z1340 u74 74) u122 122),Z2478,(R (R Z4163 u56 56) u120 120)⟩,⟨Z558,(R u127 (R u79 Z1599 79) 127),Z2851,Z558⟩,⟨Z901,(R u37 Z1972 37),Z3321,Z901⟩,⟨(R u21 Z1085 21),Z2276,Z3820,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1423,(R (R (R Z2563 u52 52) u58 58) u178 178),(R u78 Z290 78)⟩,⟨Z618,Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123),Z618⟩,⟨Z936,(R u36 Z2029 36),Z3428,Z936⟩,⟨(R u21 Z1144 21),Z2358,Z3915,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
