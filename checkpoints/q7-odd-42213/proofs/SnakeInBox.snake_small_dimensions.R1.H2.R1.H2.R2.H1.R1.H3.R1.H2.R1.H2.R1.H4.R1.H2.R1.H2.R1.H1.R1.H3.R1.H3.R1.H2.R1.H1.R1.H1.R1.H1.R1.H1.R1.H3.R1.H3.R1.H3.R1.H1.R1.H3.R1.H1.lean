import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2588322 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12550840499) (lf 23757373539) (lf 141838207991812)) (node (lf 113811198713999) (lf 8523341871) (lf 811091) (lf 113811198713999)) (node (lf 828750302635278484) (lf 6241755205) (lf 9445872510601273245884) (lf 828750302635278484)) (node (lf 26391030841380) (lf 1098999269653250196) (lf 3318163) (lf 26391030841380))) (node (node (lf 11074117765) (lf 4228177943) (lf 60480052543526) (lf 11074117765)) (node (lf 46732801122323) (lf 1153025970829394080) (lf 1859795) (lf 46732801122323)) (node (lf 6375612439) (lf 6375989319) (lf 17249067233) (lf 6375612439)) (node (lf 7315267629) (lf 53332555767885) (lf 116558433779736) (lf 7315267629))) (node (node (lf 1122313) (lf 8254890043) (lf 15638012073) (lf 1122313)) (node (lf 99516339626131) (lf 56630151028807) (lf 17114783975) (lf 99516339626131)) (node (lf 15100813469) (lf 6510223433) (lf 3178789) (lf 15100813469)) (node (lf 4228259887) (lf 139103322218709) (lf 1736788) (lf 4228259887))) (node (node (lf 84122371432581) (lf 139100906021045) (lf 69826438291503) (lf 84122371432581)) (node (lf 1677910035) (lf 128106595147913) (lf 16980598971) (lf 1677910035)) (node (lf 810742502202318980) (lf 14698586323) (lf 3178821) (lf 810742502202318980)) (node (lf 3288719377) (lf 8523604059) (lf 3288719377) (lf 3288719377)))) (node (node (node (lf 9798992004) (lf 32988906012708) (lf 15906709669) (lf 9798992004)) (node (lf 7674638256168252850312) (lf 12819341497) (lf 2023669) (lf 7674638256168252850312)) (node (lf 3959660571) (lf 15906513101) (lf 69827176546366) (lf 3959660571)) (node (lf 6789194545579406164104) (lf 6376087635) (lf 3342691) (lf 6789194545579406164104))) (node (node (lf 1105927) (lf 4161060886) (lf 9076870068535266394278) (lf 1105927)) (node (lf 29138736029701) (lf 46734412161093) (lf 16980582645) (lf 29138736029701)) (node (lf 2214830105) (lf 14966989007) (lf 17249018081) (lf 2214830105)) (node (lf 11879686309) (lf 53332555702301) (lf 139648178307096) (lf 11879686309))) (node (node (lf 22541666164741) (lf 1548349) (lf 8389500973) (lf 22541666164741)) (node (lf 99516339658901) (lf 1468216364308684806) (lf 1153058410315284664) (lf 99516339658901)) (node (lf 15100813457) (lf 101553310987325458780586000) (lf 3211559) (lf 15100813457)) (node (lf 7449468967) (lf 139103053717709) (lf 2031736) (lf 7449468967))) (node (node (lf 92919001391241) (lf 12684992669) (lf 140203773255855) (lf 92919001391241)) (node (lf 188435) (lf 1044945627757707400) (lf 68727731888189) (lf 188435)) (node (lf 2751782919) (lf 51132995624981) (lf 3211591) (lf 2751782919)) (node (lf 11879702697) (lf 123160269373646) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 6936804533563976614036) (lf 1099008067021586596) (lf 2483200005)) (node (lf 1812111379) (lf 17248542881) (lf 2007219) (lf 1812111379)) (node (lf 51131384602653) (lf 15906611405) (lf 9445881521099734106302) (lf 51131384602653)) (node (lf 483375) (lf 14832853147) (lf 3285391) (lf 483375))) (node (node (lf 4764917767) (lf 101716973658265) (lf 9076870067985174806694) (lf 4764917767)) (node (lf 46731190509573) (lf 117111747322053) (lf 2072821) (lf 46731190509573)) (node (lf 6509830161) (lf 16040845519) (lf 3252619) (lf 6509830161)) (node (lf 12684992677) (lf 105180088500219139439820828) (lf 123155772080156) (lf 12684992677))) (node (node (lf 40134926016521) (lf 33538661785629) (lf 16980484269) (lf 40134926016521)) (node (lf 117110136316053) (lf 113263121064070) (lf 2056315) (lf 117110136316053)) (node (lf 1315075283132653572) (lf 123709085556937) (lf 3244331) (lf 1315075283132653572)) (node (lf 11879702695) (lf 8265136760400524181660) (lf 139653010145376) (lf 11879702695))) (node (node (lf 7379454313395251101828) (lf 139100905971885) (lf 7449976881) (lf 7379454313395251101828)) (node (lf 18143619751945) (lf 1695949) (lf 68727664771132) (lf 18143619751945)) (node (lf 6912532487) (lf 46734747664404) (lf 3195211) (lf 6912532487)) (node (lf 11879653521) (lf 436900847076114464) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 10000343173) (lf 9002857884217955877012) (lf 1099008067021340836) (lf 10000343173)) (node (lf 1220629) (lf 17248428193) (lf 2023603) (lf 1220629)) (node (lf 6936696433977169445004) (lf 1695823) (lf 9408965512754617893054) (lf 6936696433977169445004)) (node (lf 1532079) (lf 68725987057755) (lf 3219847) (lf 1532079))) (node (node (lf 13355786375) (lf 1116994424494424216) (lf 136904835915977) (lf 13355786375)) (node (lf 83418980840616371454885892) (lf 14295867589) (lf 2007221) (lf 83418980840616371454885892)) (node (lf 53328528744465) (lf 6510223439) (lf 3350935) (lf 53328528744465)) (node (lf 15906349229) (lf 139103053766869) (lf 123156577386536) (lf 15906349229))) (node (node (lf 84122371432583) (lf 11658900734477227884572) (lf 7449927759) (lf 84122371432583)) (node (lf 117110136283269) (lf 40136872591368) (lf 8523833435) (lf 117110136283269)) (node (lf 12148088997) (lf 1008921229322190992) (lf 3178801) (lf 12148088997)) (node (lf 16040452263) (lf 6510338139) (lf 16040452263) (lf 16040452263))) (node (node (lf 112710479126669) (lf 516155) (lf 7248412720) (lf 112710479126669)) (node (lf 17593863929864) (lf 1679437) (lf 9445872513900345131196) (lf 17593863929864)) (node (lf 95668787273862) (lf 990909030104334484) (lf 3342667) (lf 95668787273862)) (node (lf 3959857203) (lf 1013431976714698912) (lf 3959857203) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 12148170899) (lf 1892579) (lf 1106053)) (node (lf 6493974569610265067656) (lf 1040447) (lf 811059) (lf 6493974569610265067656)) (node (lf 828746454143238280) (lf 7315497029) (lf 2089087) (lf 828746454143238280)) (node (lf 22542538801160) (lf 1794139) (lf 3162467) (lf 22542538801160))) (node (node (lf 13221666949) (lf 4161159206) (lf 56631426072614) (lf 13221666949)) (node (lf 15944596496389) (lf 1153025970560958624) (lf 1859763) (lf 15944596496389)) (node (lf 6375858209) (lf 7449731143) (lf 141304224751841) (lf 6375858209)) (node (lf 4094009381) (lf 68725987057749) (lf 1245208) (lf 4094009381))) (node (node (lf 22541666164743) (lf 4228341787) (lf 1117020816129196200) (lf 22541666164743)) (node (lf 117108525670547) (lf 43435608825863) (lf 2039929) (lf 117108525670547)) (node (lf 10805780625) (lf 53331750363153) (lf 3227941) (lf 10805780625)) (node (lf 7449485359) (lf 123709890928797) (lf 139652204838996) (lf 7449485359))) (node (node (lf 92919001325701) (lf 12685058221) (lf 13503584176538181550126) (lf 92919001325701)) (node (lf 1677910023) (lf 1044949476249747652) (lf 17114816731) (lf 1677910023)) (node (lf 1368103) (lf 14295916691) (lf 3227973) (lf 1368103)) (node (lf 3288703017) (lf 8523604047) (lf 3288703017) (lf 3288703017)))) (node (node (node (lf 1409359877) (lf 32988906012692) (lf 15637979301) (lf 1409359877)) (node (lf 7674638256168252833928) (lf 12819308721) (lf 2056437) (lf 7674638256168252833928)) (node (lf 119859250946194) (lf 14027432077) (lf 69827176415294) (lf 119859250946194)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 3178861) (lf 8560118005452542083208))) (node (node (lf 1543577607) (lf 12416622761) (lf 8781695141208057757862) (lf 1543577607)) (node (lf 46730922074117) (lf 46734143692805) (lf 2040053) (lf 46730922074117)) (node (lf 6509830173) (lf 16040730831) (lf 3162371) (lf 6509830173)) (node (lf 12685025453) (lf 68725987057693) (lf 92369446043676) (lf 12685025453))) (node (node (lf 40133852209157) (lf 33539064504349) (lf 7315497005) (lf 40133852209157)) (node (lf 117108525703317) (lf 127007486189767) (lf 1121531563521933496) (lf 117108525703317)) (node (lf 1351717) (lf 123709085573321) (lf 3309863) (lf 1351717)) (node (lf 4228243471) (lf 121510330736797) (lf 2064508) (lf 4228243471))) (node (node (lf 110511187435657) (lf 16980091053) (lf 131407076245678) (lf 110511187435657)) (node (lf 188423) (lf 1044949476249747592) (lf 68726792364093) (lf 188423)) (node (lf 6912548903) (lf 51132995510293) (lf 3227975) (lf 6912548903)) (node (lf 11879702673) (lf 1843297) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 4630683653) (lf 9002857885867424759972) (lf 1062977070576468132) (lf 4630683653)) (node (lf 3025491222364862709779) (lf 17248526521) (lf 2056439) (lf 3025491222364862709779)) (node (lf 51131384569877) (lf 14832738445) (lf 9445881521099733975230) (lf 51131384569877)) (node (lf 163831125229612) (lf 14698569883) (lf 3342703) (lf 163831125229612))) (node (node (lf 4765048839) (lf 12416524441) (lf 16712016103) (lf 4765048839)) (node (lf 46732801187861) (lf 13758963909) (lf 16980549845) (lf 46732801187861)) (node (lf 18143888220177) (lf 1712209) (lf 3260675) (lf 18143888220177)) (node (lf 11611185293) (lf 105181121517887267174711324) (lf 126454307012636) (lf 11611185293))) (node (node (lf 40134926082057) (lf 68723570810925) (lf 138554371571884) (lf 40134926082057)) (node (lf 99516339626117) (lf 126457663250566) (lf 8523849851) (lf 99516339626117)) (node (lf 1315079681447600132) (lf 123709085524113) (lf 3260715) (lf 1315079681447600132)) (node (lf 12819243183) (lf 9298167940976811278492) (lf 138553901154406) (lf 12819243183))) (node (node (lf 7379454317793297612932) (lf 139100905971869) (lf 7382859856) (lf 7379454317793297612932)) (node (lf 17593863946260) (lf 1794253) (lf 68726725247036) (lf 17593863946260)) (node (lf 10847144907794660253702) (lf 50583239688212) (lf 3244363) (lf 10847144907794660253702)) (node (lf 797232803100295312) (lf 53332622835744) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 11074084997) (lf 9002857885867424645268) (lf 1892455) (lf 11074084997)) (node (lf 29138736029715) (lf 855787295642878112) (lf 2056419) (lf 29138736029715)) (node (lf 8117414157133615939732) (lf 5436465223) (lf 141304359002337) (lf 8117414157133615939732)) (node (lf 12483674284) (lf 53332555816989) (lf 116557896908816) (lf 12483674284))) (node (node (lf 10134610055) (lf 1531963) (lf 136904835915945) (lf 10134610055)) (node (lf 86321931657363) (lf 14295801989) (lf 16443416757) (lf 86321931657363)) (node (lf 10805813401) (lf 53331750395977) (lf 3178761) (lf 10805813401)) (node (lf 15906218125) (lf 121510733455517) (lf 1474612) (lf 15906218125))) (node (node (lf 92919001325703) (lf 12685107381) (lf 7449927727) (lf 92919001325703)) (node (lf 6641530511650192507012) (lf 43985364631560) (lf 8523833403) (lf 6641530511650192507012)) (node (lf 12148121765) (lf 1728595) (lf 3178813) (lf 12148121765)) (node (lf 12819226767) (lf 69825498701903) (lf 12819226767) (lf 12819226767))) (node (node (lf 918828892453707908) (lf 8523341883) (lf 1007715) (lf 918828892453707908)) (node (lf 88520954929289) (lf 5436448837) (lf 9445872513900345000124) (lf 88520954929289)) (node (lf 1384489) (lf 1098999269653364884) (lf 3211601) (lf 1384489)) (node (lf 3557187603) (lf 1153045214564941984) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 15235326117) (lf 1204357)) (node (lf 7674566190327676371080) (lf 17114325179) (lf 679987) (lf 7674566190327676371080)) (node (lf 828750302635278472) (lf 14027432133) (lf 69827243663455) (lf 828750302635278472)) (node (lf 26391030841352) (lf 6376104027) (lf 3228003) (lf 26391030841352))) (node (node (lf 13221798021) (lf 4161159190) (lf 60480052314150) (lf 13221798021)) (node (lf 29139004497941) (lf 1153024871049330848) (lf 1728691) (lf 29139004497941)) (node (lf 6375563287) (lf 7449862223) (lf 17249050873) (lf 6375563287)) (node (lf 7315234853) (lf 53332555767837) (lf 123155503644696) (lf 7315234853))) (node (node (lf 40133852209159) (lf 4501284810151336230938) (lf 1941613) (lf 40133852209159)) (node (lf 117110136283283) (lf 56629748359175) (lf 1153058410315284712) (lf 117110136283283)) (node (lf 123705863905425) (lf 5436416017) (lf 3309861) (lf 123705863905425)) (node (lf 4228243495) (lf 139103322218701) (lf 1835104) (lf 4228243495))) (node (node (lf 110511187370117) (lf 12685058205) (lf 140203773452495) (lf 110511187370117)) (node (lf 204823) (lf 936859236700815496) (lf 2072701) (lf 204823)) (node (lf 3154452519) (lf 14698569875) (lf 3260741) (lf 3154452519)) (node (lf 3288670225) (lf 140202833862875) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 2483101701) (lf 29140413874196) (lf 15906414757) (lf 2483101701)) (node (lf 1204243) (lf 12819308705) (lf 2007267) (lf 1204243)) (node (lf 1286173) (lf 14832738501) (lf 69826371108926) (lf 1286173)) (node (lf 8560118009301034107016) (lf 14832853203) (lf 3309933) (lf 8560118009301034107016))) (node (node (lf 2617319431) (lf 12416622745) (lf 9076843046387410583718) (lf 2617319431)) (node (lf 46732801155093) (lf 1459208065542299652) (lf 16712114389) (lf 46732801155093)) (node (lf 2214797329) (lf 14966972615) (lf 3187075) (lf 2214797329)) (node (lf 11879686285) (lf 68725718556749) (lf 116558702215196) (lf 11879686285))) (node (node (lf 22541666230281) (lf 68723570860085) (lf 1639378441399271468) (lf 22541666230281)) (node (lf 99516071190661) (lf 113812943986823) (lf 1153058410315186360) (lf 99516071190661)) (node (lf 29140078370853) (lf 114912858284177) (lf 3162411) (lf 29140078370853)) (node (lf 7449600047) (lf 139103053717661) (lf 2080894) (lf 7449600047))) (node (node (lf 110512261177481) (lf 16980091037) (lf 139654017433774) (lf 110512261177481)) (node (lf 10134634630) (lf 1044949476249731208) (lf 68727664902236) (lf 10134634630)) (node (lf 56627600613383) (lf 50583239802948) (lf 3293511) (lf 56627600613383)) (node (lf 11879686313) (lf 53332622934096) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 4630814725) (lf 9002857885867424759956) (lf 1099005867595432100) (lf 4630814725)) (node (lf 10403111059) (lf 17248526497) (lf 2023651) (lf 10403111059)) (node (lf 3394345040695296950284) (lf 15906480269) (lf 9445881521099197104318) (lf 3394345040695296950284)) (node (lf 1433773) (lf 1810525) (lf 3252619) (lf 1433773))) (node (node (lf 10134560903) (lf 16711622825) (lf 15638257865) (lf 10134560903)) (node (lf 46732801122309) (lf 14295834821) (lf 16980549813) (lf 46732801122309)) (node (lf 53328528777241) (lf 53331750412361) (lf 3293443) (lf 53328528777241)) (node (lf 15906218149) (lf 123709890978005) (lf 139648446742556) (lf 15906218149))) (node (node (lf 79791760533807327459983364) (lf 68723570810909) (lf 1957999) (lf 79791760533807327459983364)) (node (lf 117108525670533) (lf 1646665) (lf 8389615707) (lf 117108525670533)) (node (lf 99517413531813) (lf 1008921229322191048) (lf 3309867) (lf 99517413531813)) (node (lf 16040468655) (lf 1826911) (lf 139654889193596) (lf 16040468655))) (node (node (lf 1155085) (lf 9298010295745849426076) (lf 7382859824) (lf 1155085)) (node (lf 13745371906056) (lf 1794255) (lf 139104127525053) (lf 13745371906056)) (node (lf 96218610196615) (lf 121510330785941) (lf 3260747) (lf 96218610196615)) (node (lf 1466419) (lf 53332488618016) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13221568645) (lf 4228276263) (lf 61029808365639) (lf 13221568645)) (node (lf 46730922074131) (lf 1153025970829459632) (lf 2056403) (lf 46730922074131)) (node (lf 8117414157133615890572) (lf 6376005711) (lf 17249067261) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 68725718605909) (lf 1179664) (lf 3288703013))) (node (node (lf 13355901063) (lf 4228358203) (lf 128108608430249) (lf 13355901063)) (node (lf 99516071190675) (lf 954875284611965060) (lf 17114800375) (lf 99516071190675)) (node (lf 123705863938201) (lf 5436448841) (lf 3178773) (lf 123705863938201)) (node (lf 1433647) (lf 139103053766813) (lf 116561655005256) (lf 1433647))) (node (node (lf 110511187370119) (lf 12685107357) (lf 8523735119) (lf 110511187370119)) (node (lf 1237015) (lf 43985364615176) (lf 17114833147) (lf 1237015)) (node (lf 11611185285) (lf 6107603027) (lf 3277117) (lf 11611185285)) (node (lf 1450033) (lf 6510338127) (lf 1450033) (lf 1450033))) (node (node (lf 96216999387271) (lf 8523341883) (lf 1007699) (lf 96216999387271)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 9445872513899808129212) (lf 6789122479188201341064)) (node (lf 26940786663461) (lf 1098995421161226388) (lf 3178845) (lf 26940786663461)) (node (lf 483379) (lf 1153045214564843680) (lf 483379) (lf 483379))))) (node (node (node (node (lf 1204359) (lf 33538661834789) (lf 15906709701) (lf 1204359)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 67076786634802) (lf 7674638256168252850316)) (node (lf 828750302635262088) (lf 14832771277) (lf 69827176546398) (lf 828750302635262088)) (node (lf 26391030824968) (lf 6241869907) (lf 3309923) (lf 26391030824968))) (node (node (lf 7231862348606289805445) (lf 3355754518) (lf 9076870068535266394310) (lf 7231862348606289805445)) (node (lf 46731190542357) (lf 1613893) (lf 9224480056518695862450) (lf 46731190542357)) (node (lf 1318945) (lf 14027448519) (lf 17249050849) (lf 1318945)) (node (lf 7315365933) (lf 68725987057741) (lf 138548666662936) (lf 7315365933))) (node (node (lf 40134925950983) (lf 12819325083) (lf 8389501005) (lf 40134925950983)) (node (lf 86321931657349) (lf 56630151012359) (lf 9445854497302812360888) (lf 86321931657349)) (node (lf 15100813465) (lf 6510223377) (lf 3162407) (lf 15100813465)) (node (lf 3154436111) (lf 139103322218653) (lf 1884262) (lf 3154436111))) (node (node (lf 110512261111941) (lf 16980091061) (lf 140203773452463) (lf 110512261111941)) (node (lf 1677910023) (lf 8560226109437932765320) (lf 68727732019293) (lf 1677910023)) (node (lf 56628003282983) (lf 1744981) (lf 3293509) (lf 56628003282983)) (node (lf 11215841098488869093392) (lf 140202833862863) (lf 11215841098488869093392) (lf 11215841098488869093392)))) (node (node (node (lf 4630585349) (lf 32988905898004) (lf 1099008067021586628) (lf 4630585349)) (node (lf 1543675923) (lf 17248542905) (lf 2007251) (lf 1543675923)) (node (lf 33537319477269) (lf 15906480325) (lf 9445881521099734106334) (lf 33537319477269)) (node (lf 483373) (lf 16846135515) (lf 3342701) (lf 483373))) (node (node (lf 2617434119) (lf 16711622837) (lf 9076870068535266164902) (lf 2617434119)) (node (lf 29139004465157) (lf 1459212463857246212) (lf 16712114357) (lf 29139004465157)) (node (lf 6509830169) (lf 16040714439) (lf 3227907) (lf 6509830169)) (node (lf 15906250925) (lf 68725718556701) (lf 1277980) (lf 15906250925))) (node (node (lf 40133852274697) (lf 68723570860061) (lf 16980484301) (lf 40133852274697)) (node (lf 117108257235077) (lf 127007083520135) (lf 1153058410180968632) (lf 117108257235077)) (node (lf 29139809902597) (lf 123709085573265) (lf 3195179) (lf 29139809902597)) (node (lf 4058562945784431820814) (lf 139103053652125) (lf 126458870415456) (lf 4058562945784431820814))) (node (node (lf 110512261243017) (lf 103915996946589) (lf 7449976913) (lf 110512261243017)) (node (lf 1253401) (lf 181425459019852) (lf 68727664902204) (lf 1253401)) (node (lf 6912598055) (lf 50583239802900) (lf 3162443) (lf 6912598055)) (node (lf 11879686289) (lf 53332622934048) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 9463472261) (lf 9002839869819446395028) (lf 1099008066618687652) (lf 9463472261)) (node (lf 7748434236364146507923) (lf 17248493729) (lf 2023635) (lf 7748434236364146507923)) (node (lf 121506572181645) (lf 8707854109071898083468) (lf 9445881518900173848766) (lf 121506572181645)) (node (lf 1532077) (lf 53332555817045) (lf 3187075) (lf 1532077))) (node (node (lf 11208302727) (lf 16711622809) (lf 15638257833) (lf 11208302727)) (node (lf 83418980732527781374738436) (lf 117111478853765) (lf 2007253) (lf 83418980732527781374738436)) (node (lf 53328528777233) (lf 5436465225) (lf 3326211) (lf 53328528777233)) (node (lf 12684992653) (lf 139103322218715) (lf 1376296) (lf 12684992653))) (node (node (lf 79791760605864921497911300) (lf 11658617006051033448476) (lf 8523735143) (lf 79791760605864921497911300)) (node (lf 117110136348821) (lf 43985364631620) (lf 8389615675) (lf 117110136348821)) (node (lf 99517145063557) (lf 941365585509941392) (lf 3326251) (lf 99517145063557)) (node (lf 12819226791) (lf 69825498701915) (lf 12819226791) (lf 12819226791))) (node (node (lf 95118293082253) (lf 1564735) (lf 7382630448) (lf 95118293082253)) (node (lf 17593863946248) (lf 14631420108) (lf 9445872513900345131228) (lf 17593863946248)) (node (lf 127004935774343) (lf 1098999269653364932) (lf 3293515) (lf 127004935774343)) (node (lf 434227) (lf 1153045214564942032) (lf 434227) (lf 434227)))) (node (node (node (lf 10000375941) (lf 4228276247) (lf 60480052543558) (lf 10000375941)) (node (lf 29139004465171) (lf 1153025970829459616) (lf 2056371) (lf 29139004465171)) (node (lf 4228128791) (lf 7449747535) (lf 17249067257) (lf 4228128791)) (node (lf 4094042157) (lf 68725718605853) (lf 123154966773776) (lf 4094042157))) (node (node (lf 13356032135) (lf 4094124083) (lf 16712016041) (lf 13356032135)) (node (lf 117108257235091) (lf 1630279) (lf 16712130791) (lf 117108257235091)) (node (lf 10805813393) (lf 6510223437) (lf 3277077) (lf 10805813393)) (node (lf 3288719399) (lf 123709890928845) (lf 1638472) (lf 3288719399))) (node (node (lf 110512261111943) (lf 16980091067) (lf 8523735087) (lf 110512261111943)) (node (lf 1677910035) (lf 110514274869385) (lf 16980599003) (lf 1677910035)) (node (lf 12148056197) (lf 5704933395) (lf 3309885) (lf 12148056197)) (node (lf 3288719401) (lf 8523620447) (lf 3288719401) (lf 3288719401))) (node (node (lf 113809185431687) (lf 516143) (lf 1007667) (lf 113809185431687)) (node (lf 720660063086346376) (lf 7315529805) (lf 9335178535360133824700) (lf 720660063086346376)) (node (lf 26940786647049) (lf 9003002017000365523092) (lf 3277149) (lf 26940786647049)) (node (lf 417811) (lf 1153045214430625952) (lf 417811) (lf 417811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86a2ebc0ad01e5 0x55c108c2110922 0x134c28545d981a6 0xdb22eec2830bb7) (w 0x66a2efc4ed08fa 0x142a2f0c285050e 0x14841ff45e388fa 0x140424584fc8bcb)) (q (w 0x7dc056820a89fb 0x179e11682148a03 0x120c11345e984ca 0xf7c2ee45eb8846) (w 0x104c24684188bdb 0xa040b282228827 0x15042a881510326 0x14ac297852d0a62))) (q (q (w 0x11fc11244198002 0xde22f8c50b0bdf 0x8921bcc381091e 0x134c278438183ee) (w 0x137428e84fa8be7 0x17de068837a8beb 0x133626784890999 0x17d2267c4dd09f5)) (q (w 0x103a2fcc267096a 0xac41bb45fb8882 0x17fe26e84f88bfb 0x133a2fbc4bb0bed) (w 0x126410a44cf8a36 0x180e0f6819a8c03 0x71e0e581c70445 0x8320e5c2b106f1)))) (q (q (q (w 0x12f42e642b183ee 0x15542c085768c0b 0x852303c19305de 0x13ea304c0c50406) (w 0x155a305c4b504ce 0x13ea2abc1930a72 0x66a306c273096a 0x12cc1bd460f89c2)) (q (w 0x6a40cd4611879a 0x18560a385c48c27 0xdc226cc4d90a15 0x15540c94617890a) (w 0x12f625e84c88aab 0x133e25983c1099d 0x16fa30cc4570a19 0x95427842cb8596))) (q (q (w 0xe3c253461b8756 0x72e1e581ca871f 0x412253c2b506f9 0xc24207461d80d6) (w 0x188625584ca8c3f 0x82a311c2b50829 0x13742874625890a 0x18a62ca852e8c4f)) (q (w 0x114a315c0010aa2 0x18b62078415036a 0x98613082710335 0xbbc00086290ae5) (w 0x18be0fb82088c53 0x88a318c44f081d 0x56c109463383ee 0x14de29c85368c6b))))) (q (q (q (q (w 0xab201fc03f02f1 0x15bc156c52d0ac2 0x134c276453985de 0xe94059836e8ac3) (w 0x7dc14182228c6f 0x18ee0a5820c8c73 0x231ec34107e9 0xdba297c5310a5e)) (q (w 0xfba298c20d090a 0xc0c276463f87be 0xa6c13b85088c83 0x14c1a082da8c87) (w 0x191e05682b08c8b 0x64a315c62b0325 0x120c11145518aa2 0xdbc23e84ec8c93))) (q (q (w 0x15ce2b982ee8c97 0x13c2326c25b0335 0x3942eb464f88fa 0x11fc28545d7825e) (w 0x14b429580008ca3 0x194e1d2836e8a5b 0xab600082ad0a55 0x89a295c3a507dd)) (q (w 0x39c07b465581ca 0x196626e85108caf 0x89a32dc3a50b5d 0xaec20a465d83ee) (w 0x198605480f88cbf 0x198e105847f09e1 0xde2332c2550415 0xad41bb46678576)))) (q (q (q (w 0x20c18583548cd3 0xf341bd43558112 0x954059820a8cd7 0x112412984ee8cdb) (w 0x19c603781068cdf 0x85a326c2630c99 0xc3c208467382be 0x19de00d82ec8ceb)) (q (w 0x193233cc3af09e1 0x19ee151829f03d6 0x126427c84090425 0x12bc26684c90926) (w 0xa940f785e08813 0x6a410944af853e 0x19f60d784f9093e 0x141a33fc3af06dd))) (q (q (w 0x12b4264468188ae 0x10cc201842c895b 0x1dc08e4683897e 0x1a1e233819a8d0b) (w 0xa7c0ea81ab03e5 0x6a410841ab8546 0x9a40cd4689854a 0x29c33f468b84ba)) (q (w 0x1a3e197846c8d1b 0x1a4622b816b0849 0x334083801b042d 0x1a561a883fe8d27) (w 0x10c234bc4d30a0d 0xde234cc455057e 0x10cc310469b872a 0x7441514621897e)))))) (q (q (q (q (q (w 0x1a76222841683a3 0x10b2309c1d30c25 0x804309469f8072 0x86e15282150436) (w 0x1a5a309c0d106f9 0x126c28846a188ae 0x84a24dc4c10862 0x126a351c48d0946)) (q (w 0x128c10b449b88ce 0xc241ff46a5891a 0x14de29b80008d4f 0x1aa620184c10851) (w 0x19ca355c05105b9 0xb3c17546738972 0x1400180ec8d5b 0x1abe22b847481db))) (q (q (w 0x66a358c3c106f5 0xdf2359c26b04be 0x134c28446b5803a 0x1ae622385388d6f) (w 0x86e133821b053d 0x145628a84930a2d 0x188a28bc0c90bd1 0x12dc32f45e9896e)) (q (w 0x184e25d86128c47 0x2138c2710cf9 0x14cc00045358a6a 0x14ce2a681928003) (w 0x64a2a6c54f0325 0x15bc17741938aa6 0x154e2b882ee8a9f 0xbba2b7c57505dd)))) (q (q (q (w 0x15e417745718aee 0x15d62c2840085df 0x10022bbc5890801 0x160c20045798b0e) (w 0x151e2cb85468803 0x153a299c5970a65 0x165c200454f8b2e 0x15362cc854c8803)) (q (w 0x150a2a9c5990aa5 0x16542b145438b2a 0x15ae2ca856a8ac7 0x15922bac5950ae9) (w 0x164400045658b22 0x64e2c881928003 0x159a2b7c5910add 0x16042b645678b02))) (q (q (w 0x14d62c085348adb 0x9c22b8c5810ae1 0x1a742794271896a 0xde41be83950942) (w 0xadc0044581896e 0xf041bd837906c6 0x7e431545838966 0x82c0a7858583f6)) (q (w 0x7dc1054587841e 0x56410182168b13 0x16561b180088b23 0xd1423c45978bee) (w 0x74c0ed80828b33 0xd7c1ae86288cbf 0x1aee1a082dc8cfb 0x183a30bc6170415))))) (q (q (q (q (w 0x183e27e84fb035e 0x5b60b3816d0c55 0x11d2315c4dd0a25 0x7ac0cd46bd88aa) (w 0x38429741ef83de 0x13661eb84d88d7f 0x1b0619c833f05dd 0xfba051c0a301f1)) (q (w 0x3942f846c387b2 0x7fc11246c58506 0xf5c1f746c781c2 0xe5e1cb86c28d93) (w 0x1b2e04e80df01e5 0x13ea366c0e501e5 0x429f46cf89c2 0x1b261cd86c88003))) (q (q (w 0x1b4614183df0a19 0x17f2369c2cd05c9 0x11fc11145fd8792 0x1b5e28e862a8dab) (w 0x142a36cc33f07e9 0x10c32b450b84fa 0x1afe07386be8db7 0x11ca36ec05301ed)) (q (w 0x39411246df88ae 0x1b8e1d183f48dc3 0x14cc2adc55b04ad 0xdea120c2410dcb) (w 0x90427646e78132 0x135c278424189e6 0x1422127c24f0dd3 0x17fa375c1c10386)))) (q (q (q (w 0x1b5437546ed8a3a 0x88a36ac1c1037e 0x405c46ef8382 0x2e601884228003) (w 0x1bc602480ab01f1 0x17fa05cc02f0171 0x60a2ffc4b504ce 0x127c27d42218442)) (q (w 0x22379c4b50432 0x14c07c46f5804a 0x1be600881828def 0xf4a37dc4db0a11) (w 0x177a37ec37d061a 0x129a17fc2fb05fe 0x60a2efc4bb018a 0x39407b418382d6))) (q (q (w 0x1b2c378852e8dff 0xf5c2b846f18db6 0xe8c1f7470187b6 0x1c1624f82168e07) (w 0x5e2383c0c50011 0x5e6216842703b2 0x472384c0c506f9 0xcac236407980f2)) (q (w 0x1afc0b8822688db 0x1c2e2aa85510a6a 0x1c3618f831b083d 0x42a387c3dd07e5) (w 0xd041f64095812a 0x22400b807a8e23 0xd2c1fe4017810e 0xc4c08b807a8e27))))))) (q (q (q (q (q (q (w 0x21404481ad003e 0x17841318688803f 0x12d410d41178a42 0x1a7a10dc527035b) (w 0x147c25e4313806e 0x196628e8658897b 0x1322344c34107e5 0x12f2264c4a90a4a)) (q (w 0xd1c23c469f8956 0x1c5e02e80088e2b 0x107a38cc4b90a2d 0x41a160c4590582) (w 0x131a01ac101006a 0x10341bf471b897e 0x127c25284ff081b 0x364339471d842a))) (q (q (w 0x1c7e15a83788ce7 0x1c8613683cd0be9 0xdba31ac2630c69 0xfd2391c3850712) (w 0x80c37a4725826a 0x3ca37ac211042a 0x1ca609a8727814a 0x1cae05383a506e5)) (q (w 0x1b9e0fb86e70415 0xde2396c4b706f5 0x145206ac0d5056e 0x12e42c8472f87ce) (w 0x1cc60da81608b23 0x842399c26d09f5 0x13e239ac1590456 0x13e625884dd04d6)))) (q (q (q (w 0x1cde07282770449 0x542228c45109f1 0x12cc35844f98a86 0x8d421f84cc8e73) (w 0x39409480f28e77 0x7dc370473d814e 0xdec186837c8e7f 0x1bf637e837a861b)) (q (w 0x1d0611b85290999 0x13123a1c1f7090d 0xa0c39f44c58866 0x1d1e1df83788e8b) (w 0x1312264c2370991 0xbaa262c4bf0956 0x264105446d88da 0x129e25b84a68e93))) (q (q (w 0x19aa2fec4b30bf9 0x40a335c4b30196 0xdea14bc0ff052e 0x17d21c9c3930722) (w 0xb3c174474b872a 0x1d3e24e84fa8e9b 0x1992353c6a709f9 0x115c35b466583ee)) (q (w 0x46a3a9c2830ea3 0x1c7a3aac14104ca 0x6ec229475781a2 0x1d6e1b184a68eb3) (w 0xbaa390c4b30e41 0x127427b475d80de 0xc1418483770ebf 0xa0c11243058966))))) (q (q (q (q (w 0x18e60b586388ec3 0x132a3b1c1b908a5 0x2642c444cb8876 0x1054398840e8ecb) (w 0x18ea398c48f0942 0x2fc3ad463b8132 0xf0425983768eb7 0x34425d82168ecf)) (q (w 0x56405e82168ed3 0x6cc0b0476b8972 0x2f406680088367 0x56410082128edb) (w 0x180e0f486028edf 0x1dc613d82810c0d 0x14da012c02502c1 0xbda3b9c0a1016a))) (q (q (w 0x82a1a8c34b06a2 0x134c30d45858b0a 0xd0c09883f28c37 0x8240d284f28eeb) (w 0x4bc079477784a6 0x1dee25282168ef3 0xaf23bec0d10e69 0xeac1fa42bd861e)) (q (w 0x1e061d187108eff 0x1dba2efc3630bbd 0x1e0e11584b904b6 0x1b62099c13301f1) (w 0x1d3c35847858742 0xffa358c4b30782 0xf14353474f8652 0xc5618a87588d4f)))) (q (q (q (w 0x19a2228c51d08a1 0xc1c1824669896e 0x1d6625c876e860b 0x10ba118c2310ed5) (w 0x8c2215c42b092a 0xeb417f42318406 0x1bcc24e840c85ff 0x9cc1e684fb09fa)) (q (w 0x2c412b440d81ae 0x146c313442f816a 0x146e0b58226892b 0x183626f83bd0c19) (w 0x1bce11e823f0445 0x70c0e086490841 0x70e240836e8383 0xdb2324c0d90e0d))) (q (q (w 0x14dc15682ef073a 0xeb4320836c8e0f 0x1dae0a381068c83 0x9a3b7c34307e9) (w 0x99c15d8417062a 0x18c0ab82110d4a 0x55e11680d10976 0x173218ac12b0d11)) (q (w 0x5d40c4478787be 0x2402d86030336 0x96c0ac82170406 0x34425d877d04c6) (w 0x10c20abc157045a 0xfea0bac4c10d0e 0xaac33e425b8e9e 0x13ac223836f06e6)))))) (q (q (q (q (q (w 0xe1c1c483ec8863 0x6fc0e48476870f 0x1234250837e837f 0xe261c583e886ff) (w 0x123629a854b02e5 0x108a2a5c56f0afd 0x58c0c44423858a 0x14ee296853a8adf)) (q (w 0x14d42a2405780ae 0xd0423b457f82a2 0x89c24184208d0f 0x11442f0474f82d6) (w 0x6ec0dc811c8efb 0x153c2be83b08373 0x82c008857e8763 0x724319457d8412))) (q (q (w 0xe743b886070d6e 0x15fe129824d075a 0x1174283831d08e5 0x1e2e15486288f13) (w 0x1e3615b80cf06f1 0xadc1bc801905c9 0x1e3e25286128033 0x34401a82150dea)) (q (w 0x15d42b946f58976 0x1e4e0b582228f23 0x1e4a3cac16b0309 0x4c41fa479383ee) (w 0x1e661a383f48f2f 0x4b407b479b8272 0x1e7e05680f48f3b 0x181a3d0c0b30b11)))) (q (q (q (w 0x5ac32e47a38892 0x1e9e3b286708f4b 0x6123d4c4c10a21 0x39407a47ab809a) (w 0x1044012840e8f5b 0x1ebe2ba8486804b 0x3f23b0c0dd0ec1 0x130432c47b1818e)) (q (w 0x1ece11b86208cb3 0x18a233cc4d30cf1 0x194411147b5863a 0x15629d80548ca3) (w 0x164a29dc053030d 0x116c30345938aae 0x1ee626984ee8f6f 0x8223ddc2a70d35))) (q (q (w 0xc041fa47bd83f2 0x15ca3dfc33b05ba 0x81411c47c18de2 0xd4e1a983f88473) (w 0x14ba1fcc1c50309 0x13b23e1c55102d2 0x15423e2c4d5070a 0x67c30347c788be)) (q (w 0x11dc0d084728f93 0xe861d083f48f97 0x11ca3e6c54d0a91 0x1f3e22384ed05fa) (w 0x1f4618e832105ad 0x104a3e6c7cd02e5 0x108216fc2e105be 0xb8622b868108f6))))) (q (q (q (q (w 0x40a23dc4f90aa1 0x4ac29544f9819e 0x1f4e1d184f08d03 0x14ba3eac1a708f1) (w 0xc7423b47d7816a 0xc8c34b47d9864a 0xe7426a84f08fb7 0x1f7e02180f48fbb)) (q (w 0x83a3f0c1dd0541 0x64c2ae47e389d6 0x1f960cf825984b2 0xa9220ec41d090d) (w 0x1be23f3c2670a4e 0x440c346f98016 0xc8c23947e98016 0x51c3f3431b8636))) (q (q (w 0x136c28547eb845a 0x1fb60a782b08a17 0x10660fb814d0831 0x15422bcc579090d) (w 0x15ca3f7c1e303be 0x1ef23f8c3ad073a 0xc0415647bd849a 0x17d21b8c36f06e2)) (q (w 0x2d43f647f38962 0x1fd623f84ec8fdb 0x6ca3fbc22d0421 0x6ce20b80218042) (w 0x6123fcc16d0841 0x94410747fb8082 0x115c2bc47fd829a 0x45c14f45058a0a)))) (q (q (q (w 0x121a08bc22d028e 0x6940a9457983fa 0x75432641538302 0x8b40a381170546) (w 0x135c2bc47ff8a42 0x20063f784768af3 0xa94131c2630bc1 0x178414f48038546)) (q (w 0x200c0f481ed0c9a 0xa940f685e09007 0x3740804805853e 0x178430182a2900f) (w 0x2014135825f1013 0x1e0c301426b8a3a 0x122430047e78fce 0x202e23f82088c03))) (q (q (w 0x13c2406c5570aed 0xd2423c480b9016 0x200e29088028693 0x201412e82691011) (w 0xcbc287425d8a42 0xdc2197c2d3065a 0x8c40044371802a 0x83a402c05b00c6)) (q (w 0x7140b9437186e2 0x1104301818c9013 0x1e2a407c1590f06 0x2ac29b42ab8556) (w 0x117c284478b813a 0x204e0a8820c9023 0xdba40ac1a302a1 0x10ec38d48178746)))))))) (q (q (q (q (q (q (q (w 0x1e0c30187ea8877 0x206609f829a8e37 0xaf2265c4bf0995 0x8e20a84110046) (w 0x123215ec4470f45 0xc7c23a47a3837e 0xb4246481b88f2 0x11942608494903b)) (q (w 0xf941f382f6892b 0x20861c583d0903f 0x3d2411c2cd05ed 0x5430b4825808a) (w 0xeb41ce8606904f 0x20ae04c81009053 0x972416c3e505ed 0x13a41b7425d8282))) (q (q (w 0xedc1e282f6905f 0xdc61b886169063 0x1b42419c1a304b1 0x53c20c46d188ae) (w 0x20d60e9860e8833 0x18aa41bc3430d55 0x137626e85110662 0x99c292822f0811)) (q (w 0x6c60d881608813 0x1962315c0650f61 0x119e3be86b308ce 0x140211cc17b0471) (w 0x18c232cc647102a 0x11643db46318566 0x1ede41683fa8f63 0x61240ac14d0411)))) (q (q (q (w 0x12e4206482d808e 0x5160a28352881b 0x200a1a9c22b101d 0x8ac3f348038456) (w 0x45e29081168fcf 0x1c1a0e0c16f0381 0xf3438e47078cfa 0x9cc06b8211096a)) (q (w 0xddc20384cc84e7 0x124c1e084f7092e 0x101e29184a9095a 0x11d2249c327084d) (w 0x164c23144a9834e 0x12b60a7820c88c7 0x1c4a266c25b0f6d 0x1336266883107ce))) (q (q (w 0x12d413086cf0335 0x30c1b1861084c3 0x13de23385f48187 0x148e15081eb0c1d) (w 0x164e20184350bd1 0x183e0d2819d08f1 0xa9614f88350549 0x18461e083c70b59)) (q (w 0x1b3e12582510aa9 0x131221dc2350875 0xae417b47138a4a 0x60b480008e3b) (w 0xbda3dbc1c50919 0x1284318480f8792 0x203e1dc880e906b 0x20e6296853d016d))))) (q (q (q (q (w 0x11e423b844b0f8d 0x112e2b987ef067a 0x1f1e41c80110411 0x20ee14081650c65) (w 0xa92041c07d0105 0x14d4282483d8a4e 0x27c05785348a0b 0xd841bb483f8d9e)) (q (w 0x1f32420c4b30772 0x5ac32a484384fe 0x113c17b484583ee 0x12cc1e68732908f) (w 0x212624e83768e67 0x1cba2f3c0d10bcd 0x164041484b850e 0x51c12d40838012))) (q (q (w 0x212e234884a909b 0x182c0ac849f0425 0xfda109c2670456 0x7743fd43f78696) (w 0x211c3af87668ff7 0x1d7e1e084b30e3a 0x1fa21f3c3e70929 0xfd224ac8390fca)) (q (w 0x1d9e19d83a98752 0x5e04381b7002d 0x179a043c84909f5 0x12cc04345e78f1e) (w 0x5ac1704087856a 0xea619f83a885c3 0x1bd21d9c54b0765 0x78c303454b845a)))) (q (q (q (w 0x28e02480a28f1f 0xb923f2c0490cc1 0x10d417648239046 0x21260658378908f) (w 0x105c20984030885 0x61c15384450296 0x79402886ab08f2 0xe6c36046ab85aa)) (q (w 0x16221cdc3f307de 0x110417647c78f8e 0xaba427c2b500de 0x214616d82d7001e) (w 0x542429c09f0b11 0x7dc3e348558022 0xbdc41a85fc8f8f 0x213c42082e9064e))) (q (q (w 0x17f615a84b300de 0x1aba41ac0cf0e61 0x23c41c419d833a 0x57c15d84168d5f) (w 0x156629985589083 0xdba27cc06509f1 0x5943e146258c4a 0x1fc41cf88388f87)) (q (w 0x9121cfc52f0ae6 0x20d41bb41098212 0x1afc113483586f2 0x7dc04d80a90f86) (w 0x10a401f84269073 0x7460eb81d0807f 0xbbc06f80e30a6d 0x12140fd837083af)))))) (q (q (q (q (q (w 0x166c02785bc86e3 0x661968018884f 0x1e72214c12d01e5 0xa0c1c04857809a) (w 0xf6c22e850c90b3 0xad422084128a1b 0x15f6224857c90b7 0x217607b800b01e5)) (q (w 0xf4a42fc1490111 0x12ec1bc837d071a 0x20561298814871b 0x124624884a50619) (w 0x1a960af86a50c45 0x11321a2c3450d55 0x10522c7c5570b1e 0x135415e46ab8866))) (q (q (w 0xeac12784f110c3 0x218626b886090c7 0x1f5a432c12f0d99 0xd7c1b747d78142) (w 0x1dfa434c0a110cf 0x48c1fa486b8682 0xefc34a486d87da 0x21be04c81068d2b)) (q (w 0x79a438c64f06dd 0x9ec37d41e78ab2 0xa9c34e84ec8ab3 0xe8c1b7837308fa) (w 0x21ce1e183788d3b 0x19fa43ac0a710e1 0x1eb2327c3af0c9e 0x37442c47ad80a6)))) (q (q (q (w 0x21de22384ec90b3 0x21e604e80ab0a69 0x1a6a0bcc43902f1 0x79423c469b8132) (w 0x5e625f817890f7 0xb9a30fc61f0c59 0x6d418481610036 0xdf200dc62d081e)) (q (w 0x16400442e7819e 0x18c004406180c2 0xe9c1fa437d80b6 0x89a316c33b081f) (w 0xad4398487d8f86 0x21fe12a880a8e63 0x60a398c731094d 0x12ec384418380a6))) (q (q (w 0x195e02286568e13 0xe4608e83910215 0x1f0a384c3630e11 0xeac3b74881849a) (w 0x100c355476f826e 0xadc17346ab8956 0xb9e1dd837a856f 0xdea1ddc0cb10e5)) (q (w 0x31625d8363018a 0xb4a3b1c2670ec5 0xe0018065108e 0x41c1bd801d0b29) (w 0x4f41e183bb006a 0x4f620385ca803b 0xbfe1d182ff07e9 0xeee17882f507a5))))) (q (q (q (q (w 0x3fa203c2b90e8d 0x6ac2884595818e 0x1d1e09486fe8357 0x1f0a423c68b0541) (w 0x7943d5487383fa 0x14a629484c48f57 0x12c441c0450a5d 0x12141af887c910b)) (q (w 0x221e1ef83f090fb 0x1b12444c0650e2d 0x6dc03d46c587be 0x222e09d83d2836f) (w 0xc5235ac0cf0d69 0x220c2b9431587be 0x223619a870e9107 0x37c071852f0ae6))) (q (q (w 0x2a400682b081c7 0x6cc18b488f8cc2 0x168c05285ae8367 0xd961b2838e862f) (w 0x221c7c6230011 0x13fa1c7c38f02be 0x34c00444ff8792 0x19b42d740c18182)) (q (w 0x34e2e085bb0b96 0x188e05f80cf0011 0x22099c0a50265 0x12e40af82150406) (w 0x2024113466d8422 0x14844254809844a 0x182625d86089097 0x2102318c4b10c61)))) (q (q (q (w 0x36435248418972 0x13fe25984fe81b3 0x179a109c4b50425 0x12dc41a45e78976) (w 0x13e027879c8d4b 0xd4a1a2c17b0689 0x20442aa435380de 0x1e44243479d8ae2)) (q (w 0x1ee40d2862e8f23 0x39c3c5483584a6 0x224644280f901ee 0x1ca1d0c33b0741) (w 0x602002c005000e 0x11bc1f640078dde 0x8f411240738d2e 0x8bc31046ef847e))) (q (q (w 0x12405580f48c43 0x1f6e19087da8157 0x1a5a180c30110ed 0x14da18ec31f063a) (w 0x1942ca48778156 0x16560fb865480cb 0x224e1b083b50cd1 0x1a4e35a84a50d25)) (q (w 0x1ad6317883f0561 0x100c2c982b50035 0xed42fb401b896e 0x122c382483f86c2) (w 0x123e247877a8917 0xdbc1ae835f0555 0xa0c2f842ab86e6 0x1c161ee85728be3))))))) (q (q (q (q (q (q (w 0xaaa3bdc2950a25 0x74c0f94895875e 0x149c3f5829f04e2 0x1c6e116871b04ce) (w 0x134c35b846f09d9 0xebc2e682830b9a 0x171430a871b0b96 0x3442e080c90b5e)) (q (w 0x103e360840e88df 0x187238dc3470f2d 0x59c210461d8286 0x4b4378416788b6) (w 0x1c961d58724825b 0x1b2c17788910ae5 0xcd619a83f28d97 0xe5c1d0888d0d95))) (q (q (w 0xf7c3ba43a1825e 0x3c00a818687e7 0x6e21a801a8d97 0xaac3cbc0e71049) (w 0x11dc0d081e6904b 0xc7c3b841a188e6 0x16242f1850704a2 0xdcc23e835d05f6)) (q (w 0xe941f680b30c6e 0x171434085ae83cf 0x224185807a8bc7 0x2260ca81eb0cbe) (w 0x10d402e835105d5 0x171c2df8383059e 0x117c22b8895057a 0xb3e01485c108ba)))) (q (q (q (w 0x4140a2803b003d 0x11bc44a80610b7e 0x11dc1ea87d90666 0x26411682cf0a0e) (w 0x2f406680090052 0x51c1f584d30a06 0x17041d7856103ba 0x93c06485af01a2)) (q (w 0x16bc06885c1075e 0x924321401f8192 0x51c2b084f1059e 0x93c26985c1075e) (w 0x2404c822d003e 0x17041d780bd019a 0x7e06485af01a2 0xd3c03f80610109))) (q (q (w 0x74c17b807b03e6 0xa7c13883c5076e 0x149c3f582a50fce 0x7c2e584b504ce) (w 0x33400480c9045a 0x165a00fc147017a 0xc9c17b403b8d26 0x17ec174830900f7)) (q (w 0x12dc427807f8882 0x5940034085856a 0x33632685ba800f 0x16ea0a2c7830b75) (w 0xebc43a41d384ce 0x99e1dd838883e7 0x9c626084e30a25 0x136c0fe827b0489))))) (q (q (q (q (w 0x1424192879c848b 0x1a6423b42a58bb6 0x9fc40e42cf85ae 0x12ec07d869285af) (w 0xbae0ff887281f7 0x11840b781c1039d 0x1afa0b7c281038e 0x1b540e7430b911e)) (q (w 0x117e1268588876f 0xfea230c24d0dd1 0x20ca237c1410786 0x89c11286ef038a) (w 0x5401482ac8a0f 0xdcc004835f0606 0x31c15888170c96 0x31e1d180990176))) (q (q (w 0x196032871701fd 0x3c17d80e70f69 0xfd407c835f06ba 0x194c395852b01e6) (w 0x3e09a83a5014e 0x170a026c04d0265 0x14c2099c5a90f3e 0xf7c03942ad815a)) (q (w 0x462039c3a30ac2 0x83a08cc2690722 0xeac2d64269834a 0x114c01242fb8746) (w 0xf961f282708723 0x11b221dc51f0875 0x1a0c0bc81d9006e 0x8d426540378806)))) (q (q (q (w 0x168c3a085c482f3 0xfc347803683b3 0xde2198403097e 0xfe11282eb0451) (w 0x2202175c4650e5d 0x98c33d446584a6 0x147c2624263895e 0x12fe3d985a288db)) (q (w 0x131605080b508c9 0x1aaa173c36105cd 0xc4c35644cb8cea 0x165e31085ba8627) (w 0x10ce21984030995 0xbda265c4df05ed 0x3da1dec3bd079e 0x19dc0b043cf884e))) (q (q (w 0x9415984330612 0x5e401b81950722 0x1c4c2cb820508da 0x9620184ab0872) (w 0x173421d86dd0b6d 0x12fc2cb80e50e8a 0x9625580250b7e 0x14a42e2812f097d)) (q (w 0xbf43d84025804a 0x35201bc47508f2 0x9942dd40d5879a 0x8be11785ba82f3) (w 0x22159c44710a1 0x1bd42dd42fd806a 0x125c3bd81068723 0x129c2ef88890bce)))))) (q (q (q (q (q (w 0x138c37e4427856a 0x32c0e54433893a 0x99428085ba8397 0x4841c042658492) (w 0xfb421cc3f510da 0x129a236c3410877 0x2a407a44bf8196 0x39402744e38096)) (q (w 0x14a615a86a4809f 0x198206bc0d70b75 0xae41bc4597910a 0x3242dd42b98796) (w 0x80e10185ba8193 0xb72116c22d0b75 0x16ea2efc301067a 0x71c0e7454b8a96))) (q (q (w 0x9be13785ba839f 0x16ea0aac1550b75 0x85c2dd45178a2e 0x85610a85ba842f) (w 0x16ea068c0d10b75 0x8442dd42198432 0x17662ec85ba8423 0x16ea06dc20501b5)) (q (w 0x2f42dd44b98972 0x12d625a85ba817b 0x16ea25dc4bb0b75 0x81413a422b8456) (w 0x80610085ba84eb 0x16ea0acc1590b75 0x57c2dd415b82b6 0x586102816082bf)))) (q (q (q (w 0x16ea2f3c5f70b75 0x1a8c2dd45f78c26 0x6b60d685ba8bf7 0x16ea2c8c5910b75) (w 0x1d5c2dd45f98bf2 0x188639a85ba8c27 0x16ea31bc7550b75 0x1db42dd460b8c16)) (q (w 0x19363b485ba8c87 0x16ea32fc7590b75 0x18342dd42318462 0x55e0ab85ba8c1b) (w 0x16ea206c40d0b75 0x45c2dd46498c92 0x19d63ff85ba822f 0x16ea33bc7190b75))) (q (q (w 0x1f9c2dd467b9006 0x86e10d85ba8d03 0x16ea341c8050b75 0x9cc2dd46018c02) (w 0x102620485ba84e7 0x16ea109c2130b75 0x21042dd426184c2 0x36606c85ba8d1f)) (q (w 0x16ea1c6c38d0b75 0x3142dd46938fee 0x1a663b185ba818b 0x16ea0d8c2050361) (w 0x18242dd46a38e12 0x8610280208c13 0x6ca1c7c38f0b75 0x81406941b3840a))))) (q (q (q (q (w 0x30606085ba81a7 0x16ea336c66d0b75 0x20fc2dd46738ce6 0x122e24585ba8d4b) (w 0x16ea00dc2050035 0x7c2dd448f891e 0x3ee07d85ba803f 0x16ea01dc03b0b75)) (q (w 0x81439845ff8bfe 0xd4e1a985ba8d57 0x16ea131c2630b75 0x109c2dd46358c6a) (w 0x8161028528884f 0x14a62d786790b99 0xac4074814f08c9 0x11961c086330b12))) (q (q (w 0x19da2ddc0c9100d 0x13ea33cc22503ea 0x10aa265c25b0996 0xb840b185c7086a) (w 0x11043ae442b8ca2 0x6b2215c42b0b6e 0x6b604c80b3045a 0xcc419683d50855)) (q (w 0x20c4141834b07fa 0xf1429384cd0b9a 0xcc639e85a2865b 0xf1c2d785c1065a) (w 0xd2e0538824865b 0x5c42e683e70b8d 0x3ac11282270506 0x16fc155836f090a)))) (q (q (q (w 0xe544188319065a 0xd2c2d181ad0b82 0x149c2e0832d0b7e 0xc641e385af072a) (w 0x39c3ef41ad9062 0xd2e0ef882c865b 0x74c1e2c6a70995 0x132a1e3c527096a)) (q (w 0x113c0d685270962 0xf9e0d6852709fa 0x92413687a10b5d 0x17040d683c707ce) (w 0x168c39e85ae835b 0x17040d681470282 0x17040a38330835b 0x14a2198c1410b5e))) (q (q (w 0x7c310824902f2 0x6b42e5867b0b9a 0x1a8200fc5c10662 0x16fc200854f0fa2) (w 0xeb433884870a82 0xda41b58151073a 0x18bc2788099016a 0x134c0fb817b0b12)) (q (w 0xf8c34b436b906a 0xa921e3c57f08ba 0xf8415243e78e46 0x158422385dd0506) (w 0xcc41b5824d078e 0x9742e6883509a6 0x7c0fb80d30466 0x7e2e081ad0b96))))))))) (q (q (q (q (q (q (q (q (w 0x97600f87450b45 0x7c42ce80e50851 0x173429087370542 0x1404056824904ba) (w 0x168c2e0833103ee 0x3042c8425d803e 0x15240b980290012 0x17643a883e10aa6)) (q (w 0x1a3432085af04ca 0x8a40e48325090a 0x170428485db044a 0x8ac00f85a302f6) (w 0x97433d85cd09a6 0xa0c0d685cb0662 0xcc412e867b0b9a 0x7e00f85a301ca))) (q (q (w 0x7dc23283690f21 0xf8c1d6839d09a6 0x14ec1a440c18bb6 0x168c0a581e3025a) (w 0x19dc10c8829057a 0x1e4425c81f503fa 0xeb42a9857b0fe2 0xda404c8179073a)) (q (w 0xcb443b412d8b6e 0x16ea0b9c6c701ca 0x5cc2d18679045a 0x20443a880c1025a) (w 0x16bc00f85b70662 0xf8c17784d3075e 0xeb41f582830bb6 0x6b42e585c1073a)))) (q (q (q (w 0x12400a82208183 0xcb41af85350156 0x126053868d06e6 0xb6a096c02b044d) (w 0xf9a0b9c31d0fb6 0x134c319824d098a 0x8520f1c5db034e 0x2642d181f5045a)) (q (w 0xd74391868d090e 0x155c15286e50aee 0x176c0d3824909a6 0x19f428242218972) (w 0x97622e87e9011e 0x1c8c21886cb0d71 0x1bcc0b4825d06e6 0x78c11086ef047e))) (q (q (w 0x20443a8847108ba 0x111c14185090bb6 0x134c06084f10ac2 0x16dc2e081ad0b96) (w 0x8b42d140c1803e 0x56c2f080e5053e 0x148425c8403082e 0x3042e68331054e)) (q (w 0x3942d141e3888a 0x26411fc1170443 0x5ac2e381e306e6 0x93437786f30482) (w 0x172c0c78191049e 0x7c2db85c1035a 0x63e12480c10b9a 0xdcc1af80b10f85))))) (q (q (q (q (w 0x170437281e306da 0x5940d3818f0492 0x7c2db816b0b8e 0x64626284648163) (w 0x17040d685cb0162 0x19fa058c01f0b6e 0xfc3728485085e 0x15740588381044a)) (q (w 0x6b42e581650326 0x63c00f85b70b82 0x157c12b40b1834e 0x168c05380e710f2) (w 0x12141b78099022e 0x2c431982230452 0x3042e685c1034e 0x8fa053c18f0492))) (q (q (w 0x17bc04c8223098a 0x29c276864b0fea 0x16dc2e081ad0b96 0x92406085cd003e) (w 0x2c60648116814f 0x3042e682210322 0x29c1d785af0492 0x16dc2e081ad0b96)) (q (w 0x206c177418f803e 0x168c0cf80ab0a6e 0x1bbc05881ff0dca 0x5940c78381044a) (w 0x173400f85b702d2 0xeb41ce82490182 0x29c1d785af09d6 0x63e2e081ad0b96)))) (q (q (q (w 0x18cc11480b10441 0x29c1d785af031e 0x17040d685cb0492 0x193a053c0c10b9a) (w 0x2c408b85af0132 0x6b42e585c10442 0x171a0c7c0c10b9a 0xa8c0b581d50f52)) (q (w 0x11fc268822d0446 0xebc0f984f10b46 0x5e406685af050e 0xcc40d685cb031e) (w 0x148400f85b70b82 0x63e05380c10b9a 0x135c2bc836909e1 0x5a429b87c30aee))) (q (q (w 0x162405a80a1102a 0x6460fb86330f26 0x168c0558449007d 0xebc2d781790162) (w 0x63c2f784f109de 0x6b42e580a70322 0x173400f85b70b82 0x9e443e40a78182)) (q (w 0x90c049418f8156 0x15dc29b878b0aae 0x13bc224818f090e 0x1af43d440938156) (w 0x171c04984d109ce 0x5a40b581c5043a 0x14b2049c1dd04ee 0x54c0c285410086)))))) (q (q (q (q (q (w 0x89c23f81ff09de 0x168c0ee80ab0126 0x16bc0bc80b10542 0xcc40d685cb075e) (w 0x148400f85b70b82 0x29c13b80c10b9a 0x21e422485548127 0x171c3d486750b46)) (q (w 0x5a40b581c50132 0x11f426b822706de 0x13c4279847f09a2 0x17040d685cb0126) (w 0x1734290801f0b6e 0x24e05382770182 0x13c42bb8369090d 0x5a40b584d70ee6))) (q (q (w 0x28440a82270f86 0x24c0fb8589016a 0x16dc2e081ad0b96 0x20bc3a14093803e) (w 0xac42ba814f10fa 0x5ac12984c50aa2 0x11e419985e48163 0x6b42e5839509d6)) (q (w 0x9dc12482a103ba 0x17342908331014e 0xc7c38341538182 0x11e423a853b013a) (w 0x2760d381a30c96 0x27437280490aa9 0x8b42d180ab02a6 0xf9417b82f90162)))) (q (q (q (w 0x5ac0e285c705d6 0x17040d685cb02d2 0xa7c11e801f0b6e 0x24c12482a103ba) (w 0x148419880a704ee 0x156a024c0c10b9a 0x60402181a30a5a 0x168c055868d030a)) (q (w 0x12140fb81ff045a 0xa840ee8049044e 0x24c124823d053e 0x170419881ad0b96) (w 0x1734290801f0b6e 0x12605382770182 0xa7c11685a301ca 0x148419880a704ee))) (q (q (w 0x19fa049c0c10b9a 0x168c23e822d1056 0x16bc1d781f309e2 0x172c049824902f2) (w 0x3742e08331035a 0x1fec07e40938092 0x9fc2aa409d8546 0x122055c53504f2)) (q (w 0x1fb405540b181d2 0x24c40a80eb0162 0x16dc0538049043e 0x6b42e585c1003e) (w 0x2d4413820e803f 0x48408f85da8093 0x29e0a6820e8127 0x16dc0b58595045d))))) (q (q (q (q (w 0x2c601285c7046a 0x82a060c0a90959 0x47e124826d062e 0x48601288450b8d) (w 0x1f220a9c7450b99 0x11d43e2823d0dd6 0x1a5c35b87b90f12 0x1a920c7c4d30f9e)) (q (w 0xbf20c9c3610dce 0x96c15d83630526 0xfac30a837906f6 0x5a41a541a7896e) (w 0xbbc2a2853702a2 0x135422388610ae2 0x1ddc27884f3013e 0xf0c2e581ad8b5e))) (q (q (w 0xc640d383950782 0x26400f840705ee 0x16240fb82090022 0x71629386b0834f) (w 0x7dc1ca83c30359 0x106c40641ad8022 0x20ec0488443048a 0x111c2db839f0822)) (q (w 0x8cc24384f1088a 0xd426988350f72 0x148400485cd0052 0x96c1ad84a106c6) (w 0x160415d81ad06f6 0xbdc18c81c50b96 0x4425b8407034e 0x162404c82090296)))) (q (q (q (w 0x7c30a84c303ee 0x24616a83eb0b46 0xd3c04081eb002d 0x1a8c1df80710e3a) (w 0x3ec004803b0462 0x1dac0808035003a 0x3441168391019a 0xfac30a80910976)) (q (w 0x5e16a801f0b46 0x5c1da84b70325 0x129a00bc5a3003e 0xe4324838f0942) (w 0xe635182e305da 0x128406781b1082d 0x199a01dc37706f2 0x126410b4071819e))) (q (q (w 0x8b413140818912 0x33e0cb81188123 0x3ee0b480eb044d 0x16da08cc7870bb5) (w 0x16402d859d106e 0x5a6261834480b3 0x172c139828f0819 0x2c411b85a28327)) (q (w 0xe8c00f85c48163 0x212c17b419786ce 0x69e06886a5080e 0xd4040838b0ef5) (w 0xaec004840b06f6 0x8b417b838d06c2 0x12dc0e98433050e 0x34406681a702f2))))))) (q (q (q (q (q (q (w 0xa541f48512835b 0x19cc24b8009006a 0x6b41798491061a 0x74c2198287045a) (w 0x3340d38179096e 0x102c24741ad81a2 0xbc417a838d0dfa 0x8b406884b7035a)) (q (w 0x3340d381d302f2 0x37423f851a835b 0x130404b84f10b8e 0x1c7420283650726) (w 0x1a8c1b183bb0c9a 0x16dc06880c50406 0x17141d5824902ae 0x5e42d780cd034e))) (q (q (w 0x74c2e5822d096e 0x184c1338426812f 0x34425b8433045a 0x3143b785be818b) (w 0x2401a81430b3a 0x34404b81ad01b2 0x5e42d78287045a 0x69c2e281d30b96)) (q (w 0x50c14d4097819a 0x1dfc2d740c583d6 0x1474093813b0b96 0x152a06cc29d0536) (w 0x3640ea85110532 0x66c062859d068e 0x127c10085c50bc2 0x85408b860102b6)))) (q (q (q (w 0x34425b80970422 0x1440c34097845a 0x8440a581e50b7e 0x64a06cc22d01a2) (w 0x9dc04485c50232 0x18403e80c50ed6 0x129c06c859d0286 0x129410080090336)) (q (w 0x854304815f02b6 0x8b406884b70422 0x25c2e681570b6e 0x2261ca85e680fb) (w 0x224062c5f30b99 0x74c2e58249012e 0xeac30a80348113 0xd8c3398009018a))) (q (q (w 0x8b40688089094a 0x5e42d78249012e 0x1f603e81d30b96 0x10d4044c7a50b8d) (w 0x21406e85b70d56 0x12841b088890206 0x172a042c75b094e 0x9dc1d583d50dae)) (q (w 0x173411283f50eea 0x7dc2df834307e6 0x1643dd83f4812f 0x125c04b80dd0206) (w 0xd0c09d85af024e 0x16fc01a81430b3a 0xd409383f480b3 0x3163c985b6812f))))) (q (q (q (q (w 0x172c14185250e76 0xe5404b40d98c36 0x16741a1805906f6 0x12dc01a86150286) (w 0x16ba01ac5bf00fa 0x1f409d861501b2 0x12f42e680250b8e 0x4c44434059896e)) (q (w 0x9406285c6812f 0xd1c04b40c58506 0x25e06280690b3a 0x25c2e287510279) (w 0x173402c81070506 0xe5401284bd0b8e 0xd4004836306f6 0x16625b807d010a))) (q (q (w 0x172c04bc255002d 0x171400e83c10b5e 0xd8c1bd85bf01de 0x1f404280350012) (w 0x16602c85c9096e 0x1d9c44683830ae1 0xfac086812b0dfa 0xcec1ec8570818b)) (q (w 0x1c4206cc3f507de 0xbdc18c80d90246 0x155406285af05ce 0xe5418684e50eee) (w 0x14ba062c36306f6 0x5c42c48573015e 0x3642e383d90d9e 0xc64260876707de)))) (q (q (q (w 0x16bc17b84dd0256 0x172c39083b90a3a 0x9dc13f8279018a 0x2342df82250cba) (w 0xd8c1bd8395061a 0xd0c2ce40c583ee 0x366093814307ea 0x89406282830b99)) (q (w 0xe5406c810101ba 0x7dc2df836306f6 0x21401a800900b2 0x40201ac07d096e) (w 0x16fc06c805981da 0x13e2042c071072a 0x162042c08501da 0xd601a80850c2a))) (q (q (w 0x16601287530b8d 0x1642e586390811 0x171c05884bd0b9a 0x16dc2e484ab004a) (w 0x16421f81d880b3 0x1662e480ef07d6 0x172401286190b8d 0x1642e283df0506)) (q (w 0x172430284c8810b 0x1a7a042c5cb010a 0x212058c5c90162 0x171405885cd0bda) (w 0x1f42e0405980b2 0x17840ad8692810b 0x31640383808163 0x172a058c0b104ee)))))) (q (q (q (q (q (w 0x1144069411788a2 0x4ac435411983ee 0x162412a8116827b 0x178406880cb0b5e) (w 0x172a08bc0b10132 0x9dc2db84650efa 0x7b41be81888327 0x52c31981630326)) (q (w 0x9dc08c82b10176 0x45c05880990bc2 0x89409281148233 0x7bc045848500ea) (w 0xd1c2ce865300c2 0x4ac1fa852b0666 0x32405e85af074a 0x170400f85c50232))) (q (q (w 0x9dc0588099022e 0x1d940624061850a 0xa1c0308249019a 0x4f42e2406184ee) (w 0x26433885bf002e 0x33434585890b5e 0x1d602c80ef0492 0x22e0e481cd0c65)) (q (w 0x118c43083870839 0x155422383230ae2 0x65c38d40b18892 0x159c05882b3017b) (w 0x5140fb808b0aaa 0x8ec2cc844908ee 0x2f42e540b1868e 0x19c431d885a817b)))) (q (q (q (w 0x31405e85c0818b 0x16fc0fb8715088a 0x17142ce80b10cbe 0x14840ee81f10c06) (w 0x18403a829f0536 0x1d62e6826b0b96 0x2c612487a706a5 0xfd41f681230701)) (q (w 0x1704080819701ba 0x135c23d40bd8b8a 0x1972062c4f10eee 0x234047837d0ade) (w 0x15941618850811b 0x2dc29e853f0a9e 0xe641d3808d0f8e 0x4405e8367018a))) (q (q (w 0x82408687490296 0x3bc0fb82750b12 0x17141a0824902f6 0x2362e580b10b7e) (w 0x1704438868310dd 0x2340bc815705f6 0xa6c29082490b8a 0x6640de81e90546)) (q (w 0x9ac2e58075032a 0xb7a03ac5cd00c2 0x10d4201842d088a 0x171c0a587150982) (w 0x1e540c3859d02c6 0x41c020806b030a 0x16dc06982d5018e 0x7c2e281f709ca))))) (q (q (q (q (w 0xaf2035c1dd06ce 0x21843e9824d07b2 0x22c1f684790fb2 0x1ac2df86870682) (w 0x1d40cb85cd03ba 0x1ae1b3801f0b8a 0x6f4430833910d9 0x1a2c3e984f30322)) (q (w 0x1714035829b0492 0xd9c0cb801f01a6 0x7dc27285cd00c2 0x16ba035c0750b6e) (w 0x23604c80cb0cca 0xd603585c1006a 0x5ac32e80dd0139 0x119c2c485c70132))) (q (q (w 0x172c28e829f0492 0x16dc2e68061006a 0x2040d5403580ea 0x10d4354406b8916) (w 0x1440b585bf0b8e 0x1ac0a581870302 0x7440ee81d50b3a 0x16dc03082a30122)) (q (w 0xf742f14051819a 0x13cc431807d0b82 0x14429085c50756 0x74c0de85af0b96) (w 0xd412480cd02f2 0x1ae04c80750b9a 0xf410a820102e9 0x171c33684b90806)))) (q (q (q (w 0x1040b1816b01fa 0x52c0d481870302 0x20614d869303ba 0xd4030809900d6) (w 0x1ae03a85b70b9a 0x2062db80610101 0x13c423e86530109 0x172c29085c50756)) (q (w 0x5e40e980510b5e 0x172a028c0810492 0x20612481d30fa6 0x21c418084310e0d) (w 0x172c3ec86cb0c96 0xa7c14d851d03ba 0xdcc23e835f0102 0x178c2e283a50ca6))) (q (q (w 0x16bc01485c1003e 0x144064864301a2 0x173401a806100d6 0x214201ac0750b6e) (w 0x13d422940518636 0x4ac31f803480c3 0x40406485af074a 0x1f400f85c50b82)) (q (w 0xf7c2f8406b8286 0x1ac06e803500eb 0x1f400f85c50286 0x1a4c0af82fc80d7) (w 0x32428b81790406 0x4dc3cc40818972 0x16bc048c3a5010b 0x1704040809d8b8a)))))))) (q (q (q (q (q (q (q (w 0x1ac2ce807d003e 0x7c04e85c08103 0x4ec035859d00fa 0x534055406b8102) (w 0x7dc2c482090df2 0x1ae116806a8103 0xc642e382c90d21 0x1b3c40785930ada)) (q (w 0x16242e580290296 0x2640468009041a 0x129c33482b70b5e 0x12dc16a81f7097e) (w 0xccc400409d8eb6 0xc416482e50ad6 0x109432e83db057e 0x115c0b582e10ab2))) (q (q (w 0xb2c17b403185aa 0x81417482ed060e 0x222401885c7086a 0x16dc41d809d06c2) (w 0xc63ad82b505aa 0x9a04ec0ed052d 0x9e0ae84170376 0x222a04ec09d065d)) (q (w 0x22406e80ff028e 0xc42e6408986c2 0x16dc04485830b8a 0x1c7c24b849d013a) (w 0xb9416686230012 0x213c176843505e2 0xc615a875b1112 0x57c34780610431)))) (q (q (q (w 0x2438f80270062 0x12dc17882cd0c46 0x222417284a1094a 0x40a013c2b50eb6) (w 0xb4c01e80d1045a 0xb941768435004e 0xc63ad8889056a 0xe2428a86910b99)) (q (w 0x3fc14b85b7051a 0x174a030c3750206 0xe5403085b310fe 0x5840ca846b0296) (w 0xf241df8311082e 0xf400182bf0796 0xb94176843505a6 0x12dc0188889056a))) (q (q (w 0x1d6c1b0802705ee 0x13ba001c84f0942 0x2342e5406188fe 0x2761d584f28113) (w 0x1c7c0d9844f0111 0x9c17b80310006 0x128415a84b7109e 0xc1c1e9400386c2)) (q (w 0x146414880ce804f 0x3b403240318a1e 0xd4401383750276 0x196001875b06c2) (w 0x105c303814b0f79 0x1124223845b07b2 0x11e423b83f1088a 0x16dc2e381e50262))))) (q (q (q (q (w 0xc40b040898b3a 0x115c20b85cd0042 0x79423c8477088a 0x2242dc85cf0b3e) (w 0xca400d80650b96 0xc64195834d064e 0xdd4183802705ee 0x125c15a84b7072a)) (q (w 0xd4419984a1093a 0x6e3ad83610006 0x82c2c3848302cd 0x173c2d882550ffa) (w 0x59c2c240218b72 0x82c0a6814f0906 0x9542d74027841e 0xeac3314031804e))) (q (q (w 0xc42d5406584aa 0x172c01080650b66 0x2404c84350052 0x1e3438f82051092) (w 0xc1a882b50036 0x1fa00dc75b06c2 0xd8425082b5096e 0x86001875b1112)) (q (w 0x1284174863100f5 0xc2401d84fe8063 0x127425b82f7101e 0x115c2e6403b86c2) (w 0x79423b851d00f7 0x1fe2e385b70b3a 0x16740f2845708ed 0x189c2e685c70b6e)))) (q (q (q (w 0x167203fc49700fe 0x1fa044c5b710f6 0xec195834d0652 0xad400d8031086a) (w 0xd8400183331112 0xe03e80210eb6 0x92423b86ed00f5 0x1674222802703ca)) (q (w 0xeec2e380890b6e 0x6e199830706b2 0x17142d780650b95 0xb941668021901e) (w 0x208a00dc0290036 0xad444983bf06a2 0x1d6c004805d0cd2 0xc625b8003056e))) (q (q (w 0x6c010834d0da5 0x1d3200dc05d0132 0x8cc30e4021886a 0xeec183803d06b2) (w 0x11042fe884f05d2 0x8425385f70036 0x1d6c004803100ba 0x12fc33484b7056e)) (q (w 0xbda001c2b50006 0x1b142d1401b86c2 0xc60ad82188043 0x1e201dc3df0a15) (w 0x1b24071403d8796 0x1963f0847880bb 0xab203cc33708e5 0xe0203dc0ad0fc6)))))) (q (q (q (q (q (w 0x217a017c633005e 0xa2c0ed82f7069e 0x148c13084df089e 0x149c41e860b09fa) (w 0x1f60e981490962 0x162203fc367003d 0x17e4044c249062e 0x7c1e084cf0e42)) (q (w 0x168c001801e8163 0x149c0e98086816f 0x1d7a043c01f0782 0x6406d40bd9126) (w 0xd8c1a883f70e66 0x224c38f80bd093a 0x7c1e080870cd2 0x6629380b701de))) (q (q (w 0x39418b812701e5 0xf04426825b0282 0xf0442685a30a4e 0x8cc2db40878a4e) (w 0x21e043801e816f 0x2c605881530b45 0x51c29384b30789 0x2c403f88310b82)) (q (w 0x2fc04140bd810e 0x6dc00d81ef0e72 0xffc038830506ae 0x97c13686b3003e) (w 0x2c40a38831017a 0x1c600c8527010e 0x8b410d80d10b81 0x20e038814700fe)))) (q (q (q (w 0x1384085800500f9 0x13f431b860d0372 0x18442d6859b0c16 0x74c293812910ae) (w 0x3d404c80f7024e 0x16842de85b700a6 0x49c0a483ce800b 0x20c2d080050d02)) (q (w 0x1684072801900e2 0xcac24940058106 0x1c41e0821280fb 0x1d1a043c0050a4e) (w 0x16fc2d185af00a6 0x149c20680830032 0x1404385b700e2 0x5b4211400580fe))) (q (q (w 0x7e40fd814f004e 0x66105820f0906 0x9e07080e70a59 0x19743cf802d1011) (w 0x19642a08547004e 0x12c02e402d83ee 0x12e07c80f30ece 0x173202ec1590b6d)) (q (w 0xcc16c40718da2 0x20e0a6862e8067 0xc2df80470d75 0x2bc2e082af0a5a) (w 0x82c08f80b3013e 0x162c2c681f90ace 0x16bc041844d0b1e 0x142e284e504da))))) (q (q (q (q (w 0x139413e858e808f 0x111402386ed0b9a 0x16fa023c0830962 0xcfc181802b05ba) (w 0x170402380810006 0x1e4c113811f013e 0x7dc2c487a102d6 0x119c0de85af0b8e)) (q (w 0x1bb412486b304da 0x142e284b1088a 0x27c07d8080808f 0x7dc2c4816b0f26) (w 0x171c13685af0492 0x364032408188ce 0x1df400185bf0682 0x111400285c50a3a))) (q (q (w 0x12cc2fa83950dda 0x4d436640658102 0x16bc03285a3062e 0x19600285c50e42) (w 0x9c422a87f90b8d 0xc4441083d10a2a 0x12c43be86ed0bea 0x12041af814f0496)) (q (w 0x194c3fe85310c4a 0x171428e85af074a 0x1403285c10102 0x5ac37982588107) (w 0x120426085c702ce 0xe541de836f09ba 0x64c0a684b10bea 0x13940bd85890562)))) (q (q (q (w 0x1942e080810a3a 0x152041c083021a 0x1c540b58341025a 0x7742e384790f2a) (w 0x11c26e82a10982 0x2042e2851d0efa 0x7dc05080b5000a 0x168c05985af0276)) (q (w 0x1942e08083015a 0x20c05985af077a 0x2043f980650b82 0x1560b88628808f) (w 0x842032c18d0b6d 0x16c2db408182f2 0x76065801c80b7 0x272041c43f0b6d))) (q (q (w 0x62c2db408784aa 0x27e11e86fa813b 0x1aba050c4470dbd 0x2e407a40af8022) (w 0xaa42b982ab110a 0xdcc39182c106be 0x168a058c1c306de 0x14742ff40b580d6)) (q (w 0x2f625c86348173 0x16da062c1550b6d 0x7c42db40c783d2 0x33e21b85b68193) (w 0x16da068c4410b6d 0x8d42db40d3887a 0x38e11585b681b7 0x16da034c0690b6d))))))) (q (q (q (q (q (q (w 0x1bc2db406d80da 0x18e03185b680df 0x16da02fc05f0b6d 0x19c2db40ed82ee) (w 0x3fe0c485b680cf 0x1b0a081c17b0885 0x40c241078732 0x3410640018fd2)) (q (w 0x219a085c0a901ea 0x14b407985070222 0x1e2013c797004e 0x35c040407988b2) (w 0x15441ad87ae8103 0x22086c24d0e5a 0x12f202fc06700be 0x20c2634067845e))) (q (q (w 0x5400982b08107 0x5619e83b08027 0x2ac0a786f90561 0x44602986fe8157) (w 0x98a05ec0e30179 0xf9417b41158292 0x504423411785d6 0xfec1da83508233)) (q (w 0x47e34a881f07fa 0x16e02d80630011 0x18e0d781b500c9 0x1e02091c19f0fa9) (w 0x4961d183410872 0x9e32c80270a81 0xb1407581710bd5 0x2c605887808257)))) (q (q (q (w 0x191c28081f7004d 0x3400582b0804f 0x1b5a005c0130d76 0x65c058400d87aa) (w 0x36409d865a8027 0x9a058c0b7006a 0x2c42d180ad0026 0x17142e385bf0016)) (q (w 0x4e00f85c10a06 0x17142df83a10b45 0x7c2e0801300d6 0x9e19c870e8027) (w 0x3ca058c16301fd 0xd7c3a140ff8616 0xe742758036825b 0x16bc048859c806f))) (q (q (w 0x171401a813b0286 0x24600f80b70a06 0x168a098c12f0b4d 0x7c2e280910bae) (w 0x4f606488188123 0x196064806d00c9 0x1b606285e10279 0xfd40bc874b0b95)) (q (w 0x4e41a385af0dc6 0x1ac2d1859d001e 0x17406880650972 0x4c2e2809101c6) (w 0x9c02a4013803e 0x4c2e040558caa 0x117c129847a8027 0x14ba062c5890562))))) (q (q (q (q (w 0x181c2b9824b10a6 0x84404c88648273 0x51609a83a88287 0x51e00583410f45) (w 0x8c18786990421 0x17425c8411082a 0x2440718403019e 0x1b403240238026)) (q (w 0x1672036c17901c6 0x3c2d7806d0f36 0x172c05a85f9072a 0x18c101805e80db) (w 0x10541878453017a 0x100c02e84b90822 0x1b427280d301c6 0x4c048802301a6))) (q (q (w 0x8e2e0801f0b8a 0x217407b809b05ad 0x219439f80e50caa 0x161202fc1f7025e) (w 0xcfc38340638fae 0x3ec092843b0672 0xe8c43487ed03ee 0x15442bb857880db)) (q (w 0x1624031877306d2 0x15d4096852e80c7 0x18c12684e90aa2 0x77c13f81ce80c7) (w 0x2460fb81650116 0x21a429784610aa1 0x3ec0488063016b 0x18e0fb88150fda)))) (q (q (q (w 0x172a05ec0470045 0x8c2e280bd00da 0xe5c3e0406d803e 0x2f60978785004e) (w 0xfc13c827f0aa1 0x12e41378030807f 0x1ac05e85a28063 0x7c01185c500da)) (q (w 0x14dc20785728047 0x3cc021809b0a5e 0x41c01387e501ee 0x3ce1d386d880db) (w 0x9c08381d700d9 0x1b609780f30fca 0x1e0fb80070d69 0x1e940b580e90155))) (q (q (w 0x2ae0fb80fb0f26 0xfc07a82791071 0x1702092c0e50e7e 0x41c38240238046) (w 0x4bc378870305fe 0x7fc0478226825b 0x53e0fb8814829b 0x1b74446862d03ad)) (q (w 0x14c330812f020e 0x4fc1aa4153825e 0x3cc04d8882827f 0x1de4083802701ee) (w 0x15207bc4e3025e 0x42c04d810701e6 0x7dc0728865025e 0x18cc017814680ab)))))) (q (q (q (q (q (w 0x1afc32e402f8d8e 0x53c06081248217 0x20cc2c4414783ee 0x27c12c41558562) (w 0x33e0678410813f 0x29a041c4ab0105 0x78423b40a784a6 0x20e28f808282af)) (q (w 0xa040e381bf076d 0x934129855082b3 0x181c154837282b7 0xf6c12582510166) (w 0x2fc02d415d87ae 0x40405d805a817f 0x3a4297405b820a 0x36c04140eb81d6))) (q (q (w 0x36e3a285d08107 0x282073c0e70591 0x2861eb87010d82 0x111420184b7019d) (w 0xa2434240cf8296 0xbd409f415f8bc2 0x91c0cd809503b6 0x32409e807701fa)) (q (w 0x47a034c13b00d2 0x181404140778a42 0x142e540838b9a 0x47e02c85a2812b) (w 0x18ba090c1210b91 0x1d14041413d82a2 0x4842e480590b46 0x4d40254059823e)))) (q (q (q (w 0x20e02f80da8097 0x42e2a887cd0215 0x43e089810f07e9 0x44e0fb808b02b1) (w 0x1a1a041c0830b45 0x1732045c08b0382 0x6940ce411f8d8a 0x82c008809b0e16)) (q (w 0x12a2008c1f70c5e 0x47c06d4121833e 0x2c0fb8812823f 0x1a8209fc5510a86) (w 0x43c12c40a18142 0x150c005813d027e 0x15641a087cb0aa2 0x15642aa85570142))) (q (q (w 0xd0422b808b0f96 0x20c08f85a50b52 0xb1402282da8107 0xe1419083b2808b) (w 0x18f43df80ad014a 0x191402986f70d12 0x20c0a9812f0143 0xfe440840db81b6)) (q (w 0x3ac225410f83be 0xec2f884d90a1a 0x16a400583df0506 0x20e06d80830b4a) (w 0x171c260800d0d11 0x16ba006c02f04ee 0x172c00681350e42 0x3da006c0830046))))) (q (q (q (q (w 0x4c2006c00d01ca 0x3404180a1008e 0x1bdc34d863c805f 0x340a9802e8143) (w 0x1c8404485f4801b 0x18f41ca85cb0966 0x172a017c0830046 0x4bc01740838e42)) (q (w 0x15cc2cb8536805f 0x3dc01380df05de 0x11431e83990c5a 0x34017812f0682) (w 0x254006c5a30b8a 0x195404d87b6805f 0x195c44786cd0e7e 0x94c085404583ee))) (q (q (w 0xca044c5890f2e 0x3c41bc848d054e 0xf0c04480990136 0x16d4271827f04f2) (w 0x1d14072873f0caa 0xce022812903ee 0x170c01680e509c5 0x3401780330e8a)) (q (w 0xb40298146805b 0x142ea402d805e 0x312002c00d0e8a 0x39439f84e304fe) (w 0xce3a985cc805f 0x210a002c02d000a 0x1cfc32a879704a6 0x1eb422f81f70b12)))) (q (q (q (w 0x464168849a805b 0x123417580c90052 0x1cdc2ce827f02c6 0x7dc027873f0caa) (w 0xa62e382d50a42 0x116029814f0249 0x2a404d83170052 0x140068095005a)) (q (w 0xb601780948053 0x16742908239095d 0x6425b81690492 0xb437b80a7024e) (w 0x8c00684c3012a 0x6602c8029000a 0x183c03c84d50029 0x18bc2be866f0eee))) (q (w 0x9fc13c815b0aa2 0x7dc095873f0a5e 0x8c04a836707d6 0x29404d8095008a) (w 0x1401480190152 0x5801a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207989644406670970417735417864),(1,14295834777),(2,83567783092249),(3,238713322655162374),(5,53331213328389),(7,53332018438169),(8,38387195072291527501135897),(9,140203169316904),(11,1013376441511280664),(13,117112150016204),(14,9003024534996757225625),(15,1843412),(16,10201587809),(17,2089172),(18,2040039),(19,6510207008),(24,801735851965055028),(25,17046675559),(26,101165808427134),(27,309516143092677382643330187308),(28,8560248631284561641524),(29,8523620411),(30,64382863906313925882445969),(31,1783449644446171140),(35,140204711518249),(36,46733271146501),(37,4685909884020201824276),(38,238713322185367569),(40,97926976263851238880804937),(42,563006584780136473),(43,21762140573662811898560516),(44,983093),(45,6789122481387425939496),(46,11073388584),(47,459420491862835225),(48,68726724984883),(49,563006034219016233),(50,8560194574892410216488),(51,140204444647476),(52,304926235274604101037034902747779093864488),(53,1253428),(54,563003283292364825),(55,110511187370024),(56,17046495329),(57,69827377766485),(58,8523620374),(59,1148541614333436064),(61,4612176957519572533273),(62,9076843046387410673871),(63,1843285),(64,959367886706810932),(65,140202028015740),(66,53332488200209),(67,563009333559205917),(69,463924092832489519),(70,959350843269685301),(72,3557154857),(73,69827377242135),(74,1843324),(75,68006689584317009108377624),(78,8560118003803140194344),(79,38387970060724253468491804),(80,64382531455045196478414873),(81,184665178854596613),(85,56628405960745),(87,25388807397082652425232390),(88,6789194542828612812839),(90,309512818251381413798393987076),(91,12416393256),(92,140204713017396),(94,53332018536473),(95,959350843269783592),(96,238718270792998917),(97,139102516387987),(99,11879702568),(102,12685000756),(103,1040448619226136613),(104,15638011944),(105,128108608430120),(106,1139527817203261573),(107,117108525670452),(108,725163659156488265),(113,12415565864),(115,12027628456416746086423),(118,127004801294376),(121,68725986926624),(125,3355779079),(127,1787958191271911444),(129,1117020816129196073),(131,68725987041312),(132,4501284810151336230941),(134,299483876587919764459155195001798222266412),(135,572024226039799816),(136,40134926139417),(137,69824357507119),(138,9445881507351677247540),(139,9445881510652964077758),(144,7382474797),(145,5369208877),(149,6912811015),(150,563003285439848473),(153,76774611649632621593542664),(156,1825610005946324992217678472069124),(161,6936804524212691042329),(162,53331481567257),(166,2550308883),(167,68723033874473),(170,4575053768198501662740),(171,60478508621841),(173,1783494176009527342),(174,21103462062053509588727737509260673053),(175,631415918003112234862741979281),(179,56631425884201),(183,69825900986415),(185,572025877454987272),(188,12684861492),(193,463910896545333273),(199,69827377873004),(208,4058644016075215536144),(225,54432000286740),(229,959379434061930649),(233,16980090932),(243,4685909895568832241693),(264,846777896022474804),(267,9002839868169239298100),(306,103914385612825),(308,490925348289355796),(313,1139527816062410804),(344,3557064724),(348,117111746961556),(359,609136323133165802925433847856),(393,74357498236005668173193351),(394,69825498521629),(395,85772107948053),(410,436900846203641888),(418,1117026852905754641),(440,25692330268202602261020678),(447,1022438075987951764),(448,4161183766),(461,1837521980589604893),(468,53331481591837),(521,129757942939812),(524,38385534833790349327089670),(541,53332488618037),(552,17114833069),(559,68723436593172),(566,53332488560693),(567,1153045214564884637),(586,168794012124111820265967979929225411051526),(604,2007092),(620,69825498669118),(622,9445881522749001294014),(635,1148557009576845532),(650,1153061708313116862),(665,213858904293420),(668,3320765255824928448516),(678,216057927548972),(680,217707194990636),(682,222105241501740),(683,224854020571180),(684,8523726907),(689,3252549),(696,222657145061452),(708,4026966036),(750,8523849822),(751,563017028798586888),(756,1044959372659728548),(758,8523849825),(764,140204712886324),(765,1022420481855488052),(771,3320765255823988736044),(775,5369077797),(778,10805780576),(779,382843355748802580),(783,9298258019017209553092),(786,414377898989232148),(788,3320765255821304053764),(789,60755311558116503454924933),(791,4026966052),(793,4161183782),(798,53332488560672),(800,563017029335531597),(810,3355754521),(814,3557081110),(818,68723033743380),(821,1139527817807241369),(836,53332622778400),(846,73752813663472761250160660),(858,238716071434231814),(861,53331213451272),(863,218254736023556),(864,224306882363473),(866,8523620377),(867,4160954387),(868,572010485097168925),(870,2147688468),(877,22542136057863),(880,4161159193),(896,1824027674583752780),(902,56631426162767),(912,140204712829085),(914,563003285104205849),(915,238708374383042582),(916,436878302859436054),(930,8523259929),(931,1946361864),(935,60480052076566),(936,69827377815614),(944,10134478898),(947,436891499951816733),(953,1842018980395655174),(954,53332622778385),(956,53327991848980),(958,17114833087),(967,27203708975710115927015465),(970,56628070391816),(976,46733271146525),(981,22542538711057),(984,4095641104608263618604),(993,2140020493476518051844),(997,7382630445),(1005,69827377619015),(1006,68725584339004),(1014,46732801286149),(1015,217707195015209),(1029,563000534983155748),(1031,139103053717710),(1039,140202833862860),(1044,37782363340203724858834988),(1053,69822545518633),(1058,56628405936153),(1066,1315075283132653589),(1068,10134478901),(1070,17593863946245),(1095,29139205824517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2588322,get4 s2588322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2588322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x3d2006c0610415 0x168a00ac0f90126 0x9a40064005800a 0xcd42b8400d84a6) (w 0x663b386c90e02 0xa62c481a30561 0xb631788550b11 0xbe0fc824b0415)) (q (w 0x155c2aa87010735 0x29409a8145005e 0x1c9c01580f8808b 0x2542e2402b814a) (w 0x1861a38156809f 0x173203cc05f009d 0x1e43a28047808e 0x11404f40798b96))) (q (q (w 0x115c2ac80110242 0x182008c1f702de 0x223c02b855108b6 0xa407c80ff01c2) (w 0x1ca409a802b005e 0x173404185af014a 0xa600280790022 0xa401180110b99)) (q (w 0x13c03c884500f2 0xa601185c28023 0xae02f80550021 0x5042d783170cc9) (w 0x16fc01485cd00ee 0x4403f85c5000a 0xa63a2802b0b8a 0x5242d7804d0b39)))) (q (q (q (w 0xae2e680770282 0x120c1b882c7083d 0x82c1d685390f62 0x189402486170fba) (w 0x2d2017c45f001a 0x4cc021817f006e 0x117c006815b0d7e 0x83406085c7005e)) (q (w 0xac01185c3015a 0x1d1400285bf0022 0xdc0e140438052 0x11ca01bc1df02ce) (w 0xe7441487b10e1a 0x81c1b7864100f6 0x10c23f8483090a 0x342e3802f006e))) (q (q (w 0x8c2e180ad08be 0x1d1400285bf0056 0x18a006c0110052 0x8c2e1800d0836) (w 0x16fc01480110056 0x1712002c0050e8a 0xa4008800500da 0x360a48076800b)) (q (w 0x27c29985410059 0x142d140118ab2 0xa642c805a800b 0x742df80970b5d) (w 0x13c05b8003096e 0x140778059003e 0x2fc082401d8b8a 0x82a015c0050202))))) (q (q (q (q (w 0x140778209015e 0xbe0018004805b 0x6c004807d0625 0x30c06a84970942) (w 0x172c2d781cb0cd6 0xe5406c401b800a 0x142e6803509ee 0x7400280b70966)) (q (w 0x21c067880a806f 0x172c00e83ab04aa 0xd201bc5bf006e 0x10e00280b70276) (w 0x10c2d78003006d 0x17b400e4037800a 0x1a42ce4045806e 0x47408d83df0eea))) (q (q (w 0x16fc2e583cd04da 0x11401b801d07d6 0x1409d80cb016e 0x34c00d40498b5e) (w 0xda00dc0450092 0x16fc00e801b062a 0x173200dc0050006 0x57201bc01b0046)) (q (w 0x1160f387a1074a 0x1142d7813b0051 0x16fc2e083410226 0x7400280b7006e) (w 0x3b404e40298036 0x2ec10680090296 0x7dc07e862b0132 0x1403780d3016e)))) (q (q (q (w 0x1942ce40098052 0xe9410680850296 0x34c05b81f70166 0x1704014801d000a) (w 0x37403a401b8036 0x6c2d7813b0012 0x2600e8005006e 0x4ac09c860f0d69)) (q (w 0xf6404583a907ba 0x185434483410016 0x10c01a85af024e 0x142e385bf016e) (w 0x6e00280030012 0x1d84015401d8bda 0x2dc00d801d0c2a 0x4200ec1f7000a))) (q (q (w 0x4622b81f702de 0x68400881370031 0xd042ac87cb0aaa 0x13c0fb816f08ae) (w 0x242e3801b0b7e 0x460028003003a 0x170400f80730b89 0x2400880130b9a)) (q (w 0x171c00980708033 0x4400c804f0012 0x136c12581088013 0x89400380e90832) (w 0x240fb828301f6 0x3a424a802c800f 0x17b401d81550702 0x3bc003828301f6)))))) (q (q (q (q (q (w 0x2441d81f7000a 0x11c2e5401186ce 0x4602780090022 0x13ac303856300a1) (w 0xb3a009c24d02b6 0x58c0be8563055e 0x18bc016865d007e 0x10ec1d383990026)) (q (w 0x16fc04883410016 0x3ec1b380030806 0x2ac2e384c103ee 0x17b42e68005029e) (w 0x11b42df400b8012 0x1400580030756 0xf0c055810c8007 0x134c00b82550b5e))) (q (q (w 0x53c0fb80ef1076 0x2404680030b8a 0xbc2df800500b2 0xae440f846e8017) (w 0x148400b82550b5e 0xbc2df800b0b9a 0x171402c80ef011a 0xe00880050006)) (q (w 0x1f0c36081230c5d 0x55404787730832 0xec319838109b2 0x7dc07d8283000e) (w 0x20ec2e087ed0b8a 0x2400180230b9a 0x8c2e085cd00e6 0xc00f80030b8a)))) (q (q (q (w 0xe2002c06b0007 0x12e415a84350c3e 0x45a003c0030806 0x261e1803d02be) (w 0x17ea005c0050b45 0x3442f481d301c6 0xc2e5805d0b7e 0x17341ca85f88023)) (q (w 0x26409a804b0c7a 0x38c13982110b5e 0x172c008804f03a6 0x46001800b00ba) (w 0x1fba009c0050041 0x11d40cd86bf0476 0x171c22a84690e9e 0x13741ea84c10a2a))) (q (q (w 0x203c09a80a307de 0x114422285af072a 0x147439085f90efa 0x142d180110172) (w 0xc2e580130b9a 0x5e40044005809e 0x148408a814901ae 0x38c04040098006)) (q (w 0xf2c22940118006 0x139406b803106fe 0x5e00184a3000a 0x7d406380b10ca9) (w 0x2641088217019a 0x4a43a386cd0082 0x442d7800301c6 0x2c001805d0972))))) (q (q (q (q (w 0x89c2b480e68023 0x11243ed84830a9a 0xa040c784250842 0x5ac3a8845704f6) (w 0x18a200cc0050b8e 0x41c013885d029a 0x1b6c07980e50ef2 0x171200dc00502d6)) (q (w 0x17342ce801b001a 0x360b587ab0b7e 0x173403b812f0b89 0x16fc2e3800d024e) (w 0x1c2df400d8032 0x44006800509ca 0xf843c740078016 0x54363800103fa))) (q (q (w 0xa0c09486e10bba 0x44400184d3021e 0x134c2ef817306ce 0x44003800500a6) (w 0x5c20940018016 0x1d1c2d7400d882a 0xa9c00685ae802b 0x12e41a086bb0e4a)) (q (w 0xa82006c003000a 0x35c0bc83c302be 0xc29081150292 0x77400685c5002a) (w 0x171c0c187950296 0x173402982d50206 0x12e41a2859d0002 0xc0058011000e)))) (q (q (q (w 0xa9c09780a0801b 0x5200bc0530d76 0x3400b85c50012 0xd1400085cd0b3a) (w 0x2c25c800700a6 0xca000c0030022 0x171c00284b900ce 0x60018001004a)) (q (w 0x401186c50b85 0x26434e40058016 0x17407182110bf6 0x16d2003c0030972) (w 0x1754007800704ca 0x401180050026 0x4b42ea40078016 0x8c00280070026))) (q (w 0x50a003c0010016 0xc02e81d301c6 0x2c0028007017a 0x400f40038b8a) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h43 h44 h52 h56 h58 h59 h64 h91 h96 h107 h108 h114 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u81 := (R (R Z3998 u43 43) u107 107)
  have u33 := (R (R Z4083 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u53 := (R (R Z4127 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2588322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1268 121),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z336,(R u27 Z1571 27),(R u57 Z2926 57),Z336⟩,⟨(R Z614 u108 108),(R u37 Z1910 37),Z3210,(R Z614 u108 108)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2169 u108 108),Z3756,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u27 Z1358 27),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u65 Z67 65)⟩,⟨Z469,(R u96 Z1656 96),(R u121 Z2942 121),Z469⟩,⟨(R u15 Z731 15),(R u37 Z1969 37),(R u96 Z3300 96),(R u15 Z731 15)⟩,⟨(R u21 Z1080 21),Z2340,Z3929,(R u21 Z1080 21)⟩⟩,⟨⟨Z141,(R u21 Z1456 21),(R u114 Z2689 114),Z141⟩,⟨Z491,Z1771,(R u121 Z3036 121),Z491⟩,⟨(R u96 Z819 96),(R u56 Z2028 56),Z3488,(R u96 Z819 96)⟩,⟨(R u21 Z1131 21),Z2367,(R (R Z4114 u43 43) u107 107),(R u21 Z1131 21)⟩⟩,⟨⟨Z178,Z1533,Z2824,Z178⟩,⟨(R u27 Z515 27),Z1854,(R u121 Z3138 121),(R u27 Z515 27)⟩,⟨(R Z930 u81 81),(R u121 Z2096 121),Z3632,(R Z930 u81 81)⟩,⟨(R u56 Z1192 56),(R u15 Z2398 15),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u114 Z2580 114),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z404,(R u96 Z1633 96),(R u121 Z2930 121),Z404⟩,⟨(R u15 Z621 15),(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z621 15)⟩,⟨Z1036,(R u37 Z2287 37),Z3774,Z1036⟩⟩,⟨⟨Z88,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2642,Z88⟩,⟨Z473,Z1723,(R u121 Z2973 121),Z473⟩,⟨(R u15 Z778 15),(R u101 Z1986 101),(R u96 Z3309 96),(R u15 Z778 15)⟩,⟨(R u85 Z1103 85),Z2344,Z3939,(R u85 Z1103 85)⟩⟩,⟨⟨Z155,Z1500,(R u56 Z2768 56),Z155⟩,⟨Z497,(R (R Z1787 u33 33) u43 43),(R Z3101 u108 108),Z497⟩,⟨(R u96 Z823 96),Z2033,Z3500,(R u96 Z823 96)⟩,⟨(R u21 Z1142 21),Z2372,(R (R Z4130 u43 43) u107 107),(R u21 Z1142 21)⟩⟩,⟨⟨Z184,(R u96 Z1540 96),Z2852,Z184⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1868 u108 108),Z3168,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u27 Z944 27),Z2124,Z3644,(R u27 Z944 27)⟩,⟨(R u96 Z1213 96),(R (R Z2430 u79 79) u107 107),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1335,(R u114 Z2589 114),(R u1 Z43 1)⟩,⟨(R u1 Z411 1),(R u96 Z1642 96),(R u121 Z2934 121),(R u1 Z411 1)⟩,⟨Z687,(R u101 Z1939 101),Z3259,Z687⟩,⟨(R u21 Z1050 21),(R u101 Z2311 101),Z3823,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1434,Z2646,(R u1 Z103 1)⟩,⟨Z477,Z1749,(R u121 (R u114 Z2977 114) 121),Z477⟩,⟨(R u15 Z786 15),(R u101 Z1998 101),Z3322,(R u15 Z786 15)⟩,⟨(R u85 Z1107 85),Z2351,Z3952,(R u85 Z1107 85)⟩⟩,⟨⟨Z160,Z1517,(R u114 Z2797 114),Z160⟩,⟨Z501,(R (R Z1813 u97 97) u107 107),Z3105,Z501⟩,⟨(R (R Z906 u17 17) u50 50),Z2048,Z3521,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1156 85),Z2377,Z4140,(R u85 Z1156 85)⟩⟩,⟨⟨Z190,Z1544,(R u56 Z2863 56),Z190⟩,⟨Z576,(R u101 Z1889 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z576⟩,⟨(R u27 Z956 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3663,(R u27 Z956 27)⟩,⟨(R u96 Z1225 96),(R (R Z2459 u64 64) u176 176),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1339,(R u114 Z2593 114),(R u65 Z63 65)⟩,⟨Z459,(R u96 Z1652 96),(R u121 Z2938 121),Z459⟩,⟨Z718,Z1958,Z3263,Z718⟩,⟨(R u85 Z1066 85),Z2332,Z3868,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1444 u91 91),Z2681,(R u65 Z118 65)⟩,⟨Z484,(R u114 Z1755 114),(R u121 (R u114 Z2981 114) 121),Z484⟩,⟨Z795,(R u56 Z2019 56),Z3328,Z795⟩,⟨(R u85 Z1111 85),Z2361,Z4025,(R u85 Z1111 85)⟩⟩,⟨⟨Z172,(R Z1524 u32 32),(R u56 Z2812 56),Z172⟩,⟨Z505,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3117 57),Z505⟩,⟨(R u114 Z924 114),(R Z2061 u120 120),Z3545,(R u114 Z924 114)⟩,⟨(R u85 Z1168 85),(R u15 Z2386 15),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z288,(R u27 (R u15 Z1565 15) 27),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z288⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1905,Z3206,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2165 u108 108),Z3670,(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 Z1242 57),(R Z2483 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),(R u121 (R u114 Z2516 114) 121),(R u65 Z19 65)⟩,⟨Z400,(R u27 (R u15 Z1572 15) 27),(R u57 Z2927 57),Z400⟩,⟨(R Z615 u108 108),(R u37 Z1911 37),Z3211,(R Z615 u108 108)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2276,Z3765,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u65 Z70 65)⟩,⟨Z470,(R u96 Z1657 96),(R u121 Z2943 121),Z470⟩,⟨(R u15 Z734 15),(R u37 Z1970 37),Z3302,(R u15 Z734 15)⟩,⟨(R u21 Z1081 21),Z2341,(R (R Z3930 u43 43) u107 107),(R u21 Z1081 21)⟩⟩,⟨⟨Z149,(R u21 Z1461 21),(R Z2698 u120 120),Z149⟩,⟨Z492,Z1772,Z3052,Z492⟩,⟨(R u96 Z820 96),Z2029,Z3491,(R u96 Z820 96)⟩,⟨(R u21 Z1133 21),Z2368,Z4123,(R u21 Z1133 21)⟩⟩,⟨⟨Z181,(R u96 Z1537 96),(R Z2832 u53 53),Z181⟩,⟨(R u15 Z517 15),(R Z1865 u108 108),(R u121 Z3143 121),(R u15 Z517 15)⟩,⟨Z936,(R u121 Z2100 121),Z3635,Z936⟩,⟨(R u56 Z1195 56),(R u15 Z2402 15),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u114 Z2583 114),(R u1 Z37 1)⟩,⟨Z405,(R u96 Z1637 96),(R u121 Z2931 121),Z405⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1935 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z670 u69 69) u79 79)⟩,⟨Z1039,(R u101 Z2304 101),Z3810,Z1039⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1431 96),Z2643,(R u1 Z90 1)⟩,⟨Z474,Z1727,(R u121 (R u114 Z2974 114) 121),Z474⟩,⟨(R u15 Z781 15),(R u101 Z1987 101),Z3317,(R u15 Z781 15)⟩,⟨(R u85 Z1104 85),Z2345,Z3943,(R u85 Z1104 85)⟩⟩,⟨⟨Z156,Z1506,(R u56 Z2769 56),Z156⟩,⟨Z498,Z1797,(R Z3102 u108 108),Z498⟩,⟨Z883,Z2042,Z3505,Z883⟩,⟨(R u21 Z1143 21),Z2373,(R (R Z4131 u43 43) u107 107),(R u21 Z1143 21)⟩⟩,⟨⟨Z185,(R u96 Z1541 96),(R (R Z2855 u117 117) u120 120),Z185⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1869 u108 108),Z3178,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u27 Z945 27),Z2135,Z3645,(R u27 Z945 27)⟩,⟨(R u96 Z1216 96),Z2435,(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1336,(R u114 Z2590 114),(R u1 Z44 1)⟩,⟨(R Z429 u137 137),(R u96 Z1645 96),(R u121 Z2935 121),(R Z429 u137 137)⟩,⟨Z690,(R u101 Z1940 101),Z3260,Z690⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2320 101),Z3825,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1437 96),(R u114 Z2675 114),(R u1 Z104 1)⟩,⟨Z478,(R u114 Z1750 114),(R u121 Z2978 121),Z478⟩,⟨Z788,Z2011,Z3323,Z788⟩,⟨(R u85 Z1108 85),Z2354,Z3954,(R u85 Z1108 85)⟩⟩,⟨⟨Z161,Z1518,(R (R Z2803 u117 117) u120 120),Z161⟩,⟨Z502,(R (R Z1817 u97 97) u107 107),(R u57 Z3106 57),Z502⟩,⟨(R (R Z908 u17 17) u50 50),Z2055,Z3522,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1157 85),Z2379,Z4152,(R u85 Z1157 85)⟩⟩,⟨⟨Z191,Z1545,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z191⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1891 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z959 u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3665,(R Z959 u17 17)⟩,⟨(R Z1231 u120 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1340,Z2594,(R u65 Z64 65)⟩,⟨Z462,(R u96 Z1653 96),(R u121 Z2939 121),Z462⟩,⟨Z720,(R u37 Z1959 37),Z3293,Z720⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2333,Z3907,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1447,Z2682,(R u65 Z125 65)⟩,⟨Z486,(R u114 Z1758 114),(R u121 Z2982 121),Z486⟩,⟨(R u96 Z815 96),Z2022,Z3351,(R u96 Z815 96)⟩,⟨(R u85 Z1112 85),Z2362,(R (R Z4040 u43 43) u107 107),(R u85 Z1112 85)⟩⟩,⟨⟨Z175,(R u96 Z1527 96),(R u56 Z2813 56),Z175⟩,⟨Z506,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3118 57),Z506⟩,⟨(R u114 Z927 114),Z2064,Z3598,(R u114 Z927 114)⟩,⟨(R u85 Z1169 85),Z2390,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1566 27),(R u57 Z2923 57),(R Z298 u69 69)⟩,⟨Z596,(R u37 Z1906 37),Z3207,Z596⟩,⟨Z989,(R Z2166 u108 108),Z3690,Z989⟩,⟨(R u57 Z1245 57),(R Z2484 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,(R u114 Z2577 114),(R u65 Z21 65)⟩,⟨Z401,(R u96 Z1583 96),(R u57 Z2928 57),Z401⟩,⟨(R Z616 u108 108),(R u101 Z1932 101),Z3225,(R Z616 u108 108)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z2278 37),Z3769,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u65 Z71 65)⟩,⟨Z471,(R u96 Z1658 96),(R u121 Z2944 121),Z471⟩,⟨(R u15 Z737 15),(R u37 Z1972 37),(R u96 Z3303 96),(R u15 Z737 15)⟩,⟨(R u21 Z1083 21),Z2342,Z3931,(R u21 Z1083 21)⟩⟩,⟨⟨Z150,(R Z1470 u157 157),Z2753,Z150⟩,⟨Z495,Z1775,(R Z3099 u108 108),Z495⟩,⟨Z821,(R u56 Z2030 56),Z3495,Z821⟩,⟨(R u21 Z1140 21),Z2369,(R (R Z4124 u43 43) u107 107),(R u21 Z1140 21)⟩⟩,⟨⟨Z182,(R u96 Z1538 96),Z2849,Z182⟩,⟨(R u27 (R u15 Z518 15) 27),(R Z1866 u108 108),Z3158,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u27 Z941 27),(R u121 Z2109 121),Z3637,(R u27 Z941 27)⟩,⟨(R u56 Z1201 56),Z2411,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2586 114),(R u1 Z38 1)⟩,⟨Z406,(R u96 Z1638 96),(R u121 Z2932 121),Z406⟩,⟨Z671,(R u101 Z1936 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z671⟩,⟨Z1041,(R u101 Z2307 101),Z3816,Z1041⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1432 96),Z2644,(R u1 Z91 1)⟩,⟨Z475,(R (R Z1735 u33 33) u50 50),(R u121 Z2975 121),Z475⟩,⟨(R u15 Z782 15),(R u101 Z1995 101),Z3318,(R u15 Z782 15)⟩,⟨(R u85 Z1105 85),Z2346,Z3950,(R u85 Z1105 85)⟩⟩,⟨⟨Z158,Z1507,(R (R Z2778 u50 50) u53 53),Z158⟩,⟨Z499,Z1798,(R Z3103 u108 108),Z499⟩,⟨Z894,Z2044,Z3517,Z894⟩,⟨(R u21 Z1144 21),Z2374,(R (R Z4132 u43 43) u107 107),(R u21 Z1144 21)⟩⟩,⟨⟨Z186,(R u96 Z1542 96),(R (R Z2856 u117 117) u120 120),Z186⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z1870 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z946,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3649,Z946⟩,⟨(R u96 Z1219 96),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1337,(R u114 Z2591 114),(R u1 Z45 1)⟩,⟨(R u65 Z443 65),(R u96 Z1648 96),(R u121 Z2936 121),(R u65 Z443 65)⟩,⟨(R Z693 u142 142),(R u101 Z1941 101),Z3261,(R Z693 u142 142)⟩,⟨(R u85 Z1060 85),Z2329,Z3854,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1438 96),(R u114 Z2676 114),(R u65 Z116 65)⟩,⟨Z479,(R u114 Z1752 114),(R u121 Z2979 121),Z479⟩,⟨Z790,Z2016,Z3325,Z790⟩,⟨(R u85 Z1109 85),Z2356,Z3960,(R u85 Z1109 85)⟩⟩,⟨⟨Z163,Z1519,Z2806,Z163⟩,⟨Z503,Z1818,(R u57 Z3111 57),Z503⟩,⟨Z920,(R Z2058 u120 120),Z3524,Z920⟩,⟨(R u85 Z1159 85),Z2382,Z4167,(R u85 Z1159 85)⟩⟩,⟨⟨Z247,Z1551,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z247⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1895 101),Z3204,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z968,Z2150,Z3666,Z968⟩,⟨Z1235,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u27 Z1352 27),Z2606,(R u65 Z65 65)⟩,⟨Z463,(R u96 Z1654 96),(R u121 Z2940 121),Z463⟩,⟨Z723,(R u37 Z1960 37),(R u96 Z3294 96),Z723⟩,⟨(R u21 Z1077 21),Z2335,(R (R Z3908 u43 43) u107 107),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2683,(R u65 Z129 65)⟩,⟨Z488,(R Z1760 u97 97),(R u121 Z3026 121),Z488⟩,⟨Z816,(R u56 Z2023 56),Z3412,Z816⟩,⟨Z1129,Z2365,Z4103,Z1129⟩⟩,⟨⟨Z176,(R u96 Z1529 96),(R u56 Z2814 56),Z176⟩,⟨Z512,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z3132 121),Z512⟩,⟨(R u114 Z928 114),(R u57 Z2070 57),Z3602,(R u114 Z928 114)⟩,⟨Z1182,(R u15 Z2391 15),Z1182,Z1182⟩⟩,⟨⟨Z332,(R u15 Z1569 15),(R u57 Z2924 57),Z332⟩,⟨Z612,(R u37 Z1907 37),Z3208,Z612⟩,⟨Z990,(R Z2167 u108 108),Z3742,Z990⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2486 u108 108),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1293,(R u114 Z2579 114),(R u65 Z25 65)⟩,⟨Z403,(R u96 Z1588 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z403⟩,⟨(R Z617 u108 108),(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z617 u108 108)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z2281 37),Z3773,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z87,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2641,Z87⟩,⟨Z472,Z1712,(R u121 Z2945 121),Z472⟩,⟨Z777,(R u101 Z1985 101),(R u96 Z3306 96),Z777⟩,⟨(R u21 Z1085 21),Z2343,Z3938,(R u21 Z1085 21)⟩⟩,⟨⟨Z151,(R u85 Z1487 85),(R u56 Z2767 56),Z151⟩,⟨Z496,Z1784,Z3100,Z496⟩,⟨(R u96 Z822 96),(R u56 Z2031 56),Z3498,(R u96 Z822 96)⟩,⟨(R u21 Z1141 21),Z2371,(R (R Z4126 u43 43) u107 107),(R u21 Z1141 21)⟩⟩,⟨⟨Z183,(R u96 Z1539 96),Z2850,Z183⟩,⟨(R u27 Z520 27),Z1867,Z3166,(R u27 Z520 27)⟩,⟨Z943,Z2117,Z3639,Z943⟩,⟨(R Z1203 u32 32),Z2416,(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u114 Z2588 114),(R u1 Z39 1)⟩,⟨(R u1 Z408 1),(R u96 Z1639 96),(R u121 Z2933 121),(R u1 Z408 1)⟩,⟨Z683,(R u101 Z1937 101),Z3258,Z683⟩,⟨(R u21 Z1046 21),(R u101 Z2310 101),Z3817,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1433 96),Z2645,(R u1 Z102 1)⟩,⟨Z476,(R (R Z1737 u33 33) u50 50),(R u121 Z2976 121),Z476⟩,⟨(R u15 Z784 15),(R u101 Z1996 101),Z3321,(R u15 Z784 15)⟩,⟨(R u85 Z1106 85),Z2348,(R (R Z3951 u43 43) u107 107),(R u85 Z1106 85)⟩⟩,⟨⟨Z159,Z1510,(R u114 Z2796 114),Z159⟩,⟨Z500,Z1801,(R Z3104 u108 108),Z500⟩,⟨Z897,Z2046,Z3519,Z897⟩,⟨(R Z1154 u151 151),Z2375,Z4134,(R Z1154 u151 151)⟩⟩,⟨⟨Z187,Z1543,(R u56 Z2862 56),Z187⟩,⟨Z565,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3180 u58 58) u64 64) u190 190),Z565⟩,⟨(R u27 Z954 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3661,(R u27 Z954 27)⟩,⟨(R u96 Z1222 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1338,(R u114 Z2592 114),(R u65 Z62 65)⟩,⟨Z455,(R u96 Z1651 96),(R u121 Z2937 121),Z455⟩,⟨Z715,Z1957,Z3262,Z715⟩,⟨(R u85 Z1062 85),Z2330,Z3866,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1439 96),(R u114 Z2677 114),(R u65 Z117 65)⟩,⟨Z481,Z1753,(R u121 (R u114 Z2980 114) 121),Z481⟩,⟨Z792,(R u56 Z2017 56),Z3327,Z792⟩,⟨(R u85 Z1110 85),Z2358,(R (R Z4024 u43 43) u107 107),(R u85 Z1110 85)⟩⟩,⟨⟨Z164,(R Z1521 u32 32),(R u56 Z2811 56),Z164⟩,⟨Z504,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z3112 57),Z504⟩,⟨Z923,(R Z2060 u120 120),Z3525,Z923⟩,⟨(R u85 Z1166 85),Z2385,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z287,Z1553,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z287⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3205,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z972,(R Z2164 u108 108),Z3668,Z972⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2482 u108 108),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u27 Z1353 27),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z66 65)⟩,⟨Z465,(R u96 Z1655 96),(R u121 Z2941 121),Z465⟩,⟨(R u15 Z730 15),(R u37 Z1961 37),(R u96 Z3297 96),(R u15 Z730 15)⟩,⟨(R u21 Z1078 21),Z2339,Z3909,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),(R u114 Z2688 114),(R u65 Z130 65)⟩,⟨Z489,Z1765,(R u121 Z3027 121),Z489⟩,⟨(R u96 Z817 96),(R u56 Z2025 56),Z3417,(R u96 Z817 96)⟩,⟨(R u21 Z1130 21),Z2366,(R (R Z4104 u43 43) u107 107),(R u21 Z1130 21)⟩⟩,⟨⟨Z177,(R u96 Z1530 96),(R u56 Z2815 56),Z177⟩,⟨(R u15 Z513 15),Z1848,(R u121 Z3137 121),(R u15 Z513 15)⟩,⟨(R u114 Z929 114),(R u57 Z2074 57),Z3603,(R u114 Z929 114)⟩,⟨(R u56 Z1189 56),(R u15 Z2392 15),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z333,(R u27 (R u15 Z1570 15) 27),(R u57 Z2925 57),Z333⟩,⟨(R Z613 u108 108),(R u37 Z1908 37),Z3209,(R Z613 u108 108)⟩,⟨Z1001,Z2168,Z3746,Z1001⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2487 u108 108),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
