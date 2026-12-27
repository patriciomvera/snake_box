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
private def s2507515 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12416524441) (lf 8523735119) (lf 9518817198302440767492)) (node (lf 1187857) (lf 56630151028807) (lf 3162411) (lf 1187857)) (node (lf 8117288054694580748428) (lf 53331750395977) (lf 10469269532) (lf 8117288054694580748428)) (node (lf 128104984289445) (lf 1826911) (lf 17046683715) (lf 128104984289445))) (node (node (lf 4630814725) (lf 11658617006051033448476) (lf 1007715) (lf 4630814725)) (node (lf 46730922074131) (lf 40136872591368) (lf 3195211) (lf 46730922074131)) (node (lf 6509830161) (lf 941365585509941392) (lf 1335348) (lf 6509830161)) (node (lf 1417261) (lf 53332689952801) (lf 15033262176) (lf 1417261))) (node (node (lf 11208417415) (lf 17248542909) (lf 68727664902204) (lf 11208417415)) (node (lf 1237015) (lf 1925327) (lf 3285391) (lf 1237015)) (node (lf 811043) (lf 1818774) (lf 11274715176) (lf 811043)) (node (lf 11879702671) (lf 1892455) (lf 11879702671) (lf 11879702671))) (node (node (lf 84122371432583) (lf 1153024871049330848) (lf 3187075) (lf 84122371432583)) (node (lf 101715094446217) (lf 7449747535) (lf 139647641436176) (lf 101715094446217)) (node (lf 88859811084653856798556166) (lf 53332555767885) (lf 15435874356) (lf 88859811084653856798556166)) (node (lf 797232803100295312) (lf 1925227) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 1204359) (lf 4094124083) (lf 140203773452463) (lf 1204359)) (node (lf 7674638256168252850312) (lf 12027736546106338197510) (lf 3309867) (lf 7674638256168252850312)) (node (lf 2214813719) (lf 53331750363153) (lf 10469531676) (lf 2214813719)) (node (lf 8560081976655523119240) (lf 6510338127) (lf 126457259802696) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 103916332482716) (lf 811059) (lf 11074183301)) (node (lf 29139004497941) (lf 936859236700815496) (lf 3342667) (lf 29139004497941)) (node (lf 88521223381137) (lf 12470404363979179180050) (lf 13423108168) (lf 88521223381137)) (node (lf 7315234853) (lf 53332622835744) (lf 15435915366) (lf 7315234853))) (node (node (lf 22541666164743) (lf 17248542897) (lf 69827176546398) (lf 22541666164743)) (node (lf 1677910023) (lf 1679437) (lf 83572547584016) (lf 1677910023)) (node (lf 29140078370853) (lf 6376104027) (lf 11274977320) (lf 29140078370853)) (node (lf 12819226767) (lf 60480052543558) (lf 12819226767) (lf 12819226767))) (node (node (lf 92919001325701) (lf 811075) (lf 3293443) (lf 92919001325701)) (node (lf 828746454143238280) (lf 4058707078566841466894) (lf 92369177608216) (lf 828746454143238280)) (node (lf 1384489) (lf 53332555702301) (lf 17046683700) (lf 1384489)) (node (lf 483379) (lf 1007723) (lf 483379) (lf 483379)))) (node (node (node (lf 1597587) (lf 1548349) (lf 7449976913) (lf 1597587)) (node (lf 3422724115) (lf 127007083520135) (lf 3326269) (lf 3422724115)) (node (lf 6375612439) (lf 123709085573321) (lf 126454307012636) (lf 6375612439)) (node (lf 1433773) (lf 15101321435) (lf 139651399532616) (lf 1433773))) (node (node (lf 4764803079) (lf 8523341883) (lf 8389615707) (lf 4764803079)) (node (lf 46732801155093) (lf 1044949476249731208) (lf 3178845) (lf 46732801155093)) (node (lf 123705863938193) (lf 51132995510293) (lf 15033720928) (lf 123705863938193)) (node (lf 4228259887) (lf 1153045214564942032) (lf 1015915) (lf 4228259887))) (node (node (lf 40133852209157) (lf 12416589985) (lf 140754603065566) (lf 40133852209157)) (node (lf 10268893319) (lf 6241755205) (lf 9664102416) (lf 10268893319)) (node (lf 11611218085) (lf 14832853147) (lf 15771959336) (lf 11611218085)) (node (lf 3288719401) (lf 130857454854342) (lf 3288719401) (lf 3288719401))) (node (node (lf 110512261177481) (lf 46734412161093) (lf 3178773) (lf 110512261177481)) (node (lf 120407060603027) (lf 14027448463) (lf 109961363914776) (lf 120407060603027)) (node (lf 26940786647049) (lf 105180088500219139439820828) (lf 15033172035) (lf 26940786647049)) (node (lf 32988906012708) (lf 8389501005) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 2483101701) (lf 33538661785629) (lf 7382859856) (lf 2483101701)) (node (lf 10134659219) (lf 1646665) (lf 3293509) (lf 10134659219)) (node (lf 2214830105) (lf 114912724066449) (lf 139648446742556) (lf 2214830105)) (node (lf 1532079) (lf 17114587355) (lf 1925204) (lf 1532079))) (node (node (lf 11208302727) (lf 8523341871) (lf 68727732019261) (lf 11208302727)) (node (lf 83418980732527781374738436) (lf 1794253) (lf 3228003) (lf 83418980732527781374738436)) (node (lf 15100813457) (lf 50583239688212) (lf 1015843) (lf 15100813457)) (node (lf 7449468967) (lf 1153045214564843680) (lf 17046683772) (lf 7449468967))) (node (node (lf 40134926016521) (lf 855787295642878112) (lf 140203706269886) (lf 40134926016521)) (node (lf 17593863946260) (lf 14832771277) (lf 123154966773776) (lf 17593863946260)) (node (lf 2751782919) (lf 68725987057755) (lf 1597492) (lf 2751782919)) (node (lf 11879702673) (lf 15638257865) (lf 11879702673) (lf 11879702673))) (node (node (lf 95118293082253) (lf 13758963909) (lf 3162407) (lf 95118293082253)) (node (lf 33537319477269) (lf 53331750412361) (lf 10201423896) (lf 33537319477269)) (node (lf 26391030824968) (lf 123160135155916) (lf 1925187) (lf 26391030824968)) (node (lf 4161159206) (lf 1957999) (lf 4161159206) (lf 4161159206))))) (node (node (node (node (lf 1106053) (lf 12416516248) (lf 8523735087) (lf 1106053)) (node (lf 114910844559497) (lf 56629748359175) (lf 3195179) (lf 114910844559497)) (node (lf 8117414157133615939732) (lf 5436448841) (lf 10940022812) (lf 8117414157133615939732)) (node (lf 128105521225897) (lf 69825498701915) (lf 17047249022) (lf 128105521225897))) (node (node (lf 10000343173) (lf 11658900734477227884572) (lf 1007699) (lf 10000343173)) (node (lf 29139004465171) (lf 43985364631560) (lf 3244363) (lf 29139004465171)) (node (lf 18143888220177) (lf 1008921229322190992) (lf 1335363) (lf 18143888220177)) (node (lf 4094042157) (lf 53332555735073) (lf 15772418144) (lf 4094042157))) (node (node (lf 13355901063) (lf 12819308721) (lf 68727664771132) (lf 13355901063)) (node (lf 1677910035) (lf 1794243) (lf 3252619) (lf 1677910035)) (node (lf 1351843) (lf 1622166) (lf 11274838056) (lf 1351843)) (node (lf 12819226791) (lf 61029808365607) (lf 12819226791) (lf 12819226791))) (node (node (lf 92919001325703) (lf 565315) (lf 3227907) (lf 92919001325703)) (node (lf 6789122479188201341064) (lf 6375989319) (lf 85772107743256) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 68725987057749) (lf 876596) (lf 127005338443943)) (node (lf 434227) (lf 893035) (lf 434227) (lf 434227)))) (node (node (node (lf 1335431) (lf 8254890043) (lf 1144045712696983758) (lf 1335431)) (node (lf 7674638256168252833928) (lf 13893181639) (lf 3326251) (lf 7674638256168252833928)) (node (lf 4228128795) (lf 5436416017) (lf 109961632350236) (lf 4228128795)) (node (lf 8560118005452542083208) (lf 8523620447) (lf 13422649416) (lf 8560118005452542083208))) (node (node (lf 1105927) (lf 1564735) (lf 679987) (lf 1105927)) (node (lf 46731190542357) (lf 8560226109437932765320) (lf 3178833) (lf 46731190542357)) (node (lf 10805813401) (lf 51132995625029) (lf 688163) (lf 10805813401)) (node (lf 7315365933) (lf 53332488618016) (lf 15772467302) (lf 7315365933))) (node (node (lf 40133852209159) (lf 17248542881) (lf 69827176546366) (lf 40133852209159)) (node (lf 188435) (lf 5436448837) (lf 85771570872336) (lf 188435)) (node (lf 29139809902597) (lf 6376087635) (lf 123156577386536) (lf 29139809902597)) (node (lf 16040583343) (lf 60480052543526) (lf 16040583343) (lf 16040583343))) (node (node (lf 110511187370117) (lf 1614019) (lf 3326211) (lf 110511187370117)) (node (lf 828750302635278472) (lf 14027448519) (lf 10200973336) (lf 828750302635278472)) (node (lf 26940786663461) (lf 68725987057693) (lf 13423370312) (lf 26940786663461)) (node (lf 417811) (lf 1941739) (lf 417811) (lf 417811)))) (node (node (node (lf 873787397950718084) (lf 33539064504349) (lf 7449976881) (lf 873787397950718084)) (node (lf 5570207763) (lf 15503843527) (lf 3350935) (lf 5570207763)) (node (lf 6375858209) (lf 114912858284177) (lf 10469859356) (lf 6375858209)) (node (lf 1532077) (lf 15101321423) (lf 15033172052) (lf 1532077))) (node (node (lf 2617434119) (lf 516143) (lf 8389615675) (lf 2617434119)) (node (lf 29139004465157) (lf 12175328519692063703106) (lf 3277149) (lf 29139004465157)) (node (lf 15100813469) (lf 50583239802948) (lf 15436374118) (lf 15100813469)) (node (lf 7449485359) (lf 1013431976714698912) (lf 1925244) (lf 7449485359))) (node (node (lf 40134925950981) (lf 17248493745) (lf 140754603065534) (lf 40134925950981)) (node (lf 1253401) (lf 7315497029) (lf 13087408144) (lf 1253401)) (node (lf 1368103) (lf 122060556427418) (lf 11275305000) (lf 1368103)) (node (lf 3288703017) (lf 130857454854310) (lf 3288703017) (lf 3288703017))) (node (node (lf 110512261243017) (lf 46734143692805) (lf 3178789) (lf 110512261243017)) (node (lf 120409073885339) (lf 16040714439) (lf 10201235480) (lf 120409073885339)) (node (lf 26391030841380) (lf 105181121531399715726917660) (lf 15033983072) (lf 26391030841380)) (node (lf 32988906012692) (lf 8389500973) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 4630585349) (lf 68723570810925) (lf 7382859824) (lf 4630585349)) (node (lf 10403111059) (lf 40136939708425) (lf 3227975) (lf 10403111059)) (node (lf 6509830173) (lf 123709085556881) (lf 11274616867) (lf 6509830173)) (node (lf 1925295) (lf 17114587343) (lf 1015892) (lf 1925295))) (node (node (lf 13355786375) (lf 17114325179) (lf 68727731888189) (lf 13355786375)) (node (lf 86321931657363) (lf 1925325) (lf 3309923) (lf 86321931657363)) (node (lf 303139) (lf 14966907031) (lf 1335420) (lf 303139)) (node (lf 4228243471) (lf 1153045214430625952) (lf 4228243471) (lf 4228243471))) (node (node (lf 40134926082057) (lf 1153025970829459616) (lf 17249067233) (lf 40134926082057)) (node (lf 13745371906056) (lf 1695823) (lf 126453501706256) (lf 13745371906056)) (node (lf 6912548903) (lf 53332555816989) (lf 13422362676) (lf 6912548903)) (node (lf 11879686313) (lf 15638257833) (lf 11879686313) (lf 11879686313))) (node (node (lf 112710479126669) (lf 112713432342661) (lf 3211559) (lf 112710479126669)) (node (lf 51129505521685) (lf 5436465225) (lf 15771828248) (lf 51129505521685)) (node (lf 97318121824421) (lf 123160135155868) (lf 1925315) (lf 97318121824421)) (node (lf 4161159190) (lf 8523735143) (lf 4161159190) (lf 4161159190))))) (node (node (node (node (lf 1335429) (lf 1531963) (lf 69826438291535) (lf 1335429)) (node (lf 6493974569610265067656) (lf 56630151012359) (lf 3244331) (lf 6493974569610265067656)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 92369446043676) (lf 8117414157133615939724)) (node (lf 6789194545579406164104) (lf 6510338139) (lf 13422461000) (lf 6789194545579406164104))) (node (node (lf 13221568645) (lf 12685107357) (lf 1007667) (lf 13221568645)) (node (lf 46731190509587) (lf 43985364615176) (lf 3260747) (lf 46731190509587)) (node (lf 53328528777241) (lf 6107603027) (lf 1597603) (lf 53328528777241)) (node (lf 7315267629) (lf 53332622934096) (lf 15033401440) (lf 7315267629))) (node (node (lf 13356032135) (lf 17248542905) (lf 68726725247036) (lf 13356032135)) (node (lf 1677910035) (lf 1925339) (lf 3187075) (lf 1677910035)) (node (lf 1368227) (lf 14899789974) (lf 13087604776) (lf 1368227)) (node (lf 11745419407) (lf 56631493189671) (lf 11745419407) (lf 11745419407))) (node (node (lf 110511187370119) (lf 581699) (lf 3252619) (lf 110511187370119)) (node (lf 720660063086346376) (lf 7449731143) (lf 10200834072) (lf 720660063086346376)) (node (lf 127004935774343) (lf 53332555767837) (lf 1925172) (lf 127004935774343)) (node (lf 3959857203) (lf 909419) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 4501284810151336230938) (lf 1076488969238724782) (lf 1597575)) (node (lf 1204243) (lf 15503794375) (lf 3178813) (lf 1204243)) (node (lf 2214780943) (lf 6510223377) (lf 10469670940) (lf 2214780943)) (node (lf 8560118009301034107016) (lf 8523604059) (lf 15772221512) (lf 8560118009301034107016))) (node (node (lf 1543577607) (lf 516155) (lf 67076786634802) (lf 1543577607)) (node (lf 29138736029701) (lf 1044945627757707400) (lf 3211601) (lf 29138736029701)) (node (lf 123705863938201) (lf 51132995624981) (lf 1335380) (lf 123705863938201)) (node (lf 1433647) (lf 141302345474257) (lf 15436054630) (lf 1433647))) (node (node (lf 40134925950983) (lf 17248526521) (lf 69827176415294) (lf 40134925950983)) (node (lf 188423) (lf 6241787981) (lf 10939924496) (lf 188423)) (node (lf 10773096719422698307588) (lf 4501428942933745877018) (lf 126455112319016) (lf 10773096719422698307588)) (node (lf 16040452239) (lf 56631426072614) (lf 16040452239) (lf 16040452239))) (node (node (lf 92919001391241) (lf 1630403) (lf 3350935) (lf 92919001391241)) (node (lf 828750302635262088) (lf 14966989007) (lf 10201096216) (lf 828750302635262088)) (node (lf 22542605918217) (lf 68725718556749) (lf 688195) (lf 22542605918217)) (node (lf 33538661834789) (lf 1958123) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 1089541) (lf 68723570860085) (lf 7449747505) (lf 1089541)) (node (lf 5570224147) (lf 15503777927) (lf 3178821) (lf 5570224147)) (node (lf 6375858199) (lf 123709085573265) (lf 15771861020) (lf 6375858199)) (node (lf 1925293) (lf 17114603743) (lf 15435874388) (lf 1925293))) (node (node (lf 4764917767) (lf 8523341871) (lf 8523833435) (lf 4764917767)) (node (lf 46732801187861) (lf 1695949) (lf 3318163) (lf 46732801187861)) (node (lf 10805780625) (lf 50583239802900) (lf 1335403) (lf 10805780625)) (node (lf 4228243495) (lf 1153045214564941984) (lf 17046683755) (lf 4228243495))) (node (node (lf 22541666230281) (lf 17248493729) (lf 140754602934462) (lf 22541666230281)) (node (lf 13745439023113) (lf 7315628109) (lf 109960827043856) (lf 13745439023113)) (node (lf 3154452519) (lf 1810525) (lf 139649252048936) (lf 3154452519)) (node (lf 3288670225) (lf 127558852591782) (lf 3288670225) (lf 3288670225))) (node (node (lf 86321394720901) (lf 11953832472922519257092) (lf 3227941) (lf 86321394720901)) (node (lf 119859250946194) (lf 16040714383) (lf 123155503644696) (lf 119859250946194)) (node (lf 22542538801160) (lf 123709890977949) (lf 15435874371) (lf 22542538801160)) (node (lf 29140413874196) (lf 7315497005) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 2483200005) (lf 68723570810909) (lf 7382630448) (lf 2483200005)) (node (lf 1220629) (lf 44535120453641) (lf 3342663) (lf 1220629)) (node (lf 2214797329) (lf 123709085524113) (lf 11275624488) (lf 2214797329)) (node (lf 1925307) (lf 1843297) (lf 17046683732) (lf 1925307))) (node (node (lf 10134610055) (lf 17114325167) (lf 68726792364093) (lf 10134610055)) (node (lf 86321931657349) (lf 1695939) (lf 3342691) (lf 86321931657349)) (node (lf 319523) (lf 1818822) (lf 17046683683) (lf 319523)) (node (lf 7449600047) (lf 13060772241828601151522) (lf 7449600047) (lf 7449600047))) (node (node (lf 79791760533807327459983364) (lf 1153025970829394080) (lf 17249059040) (lf 79791760533807327459983364)) (node (lf 17593863946248) (lf 5436465223) (lf 15771762704) (lf 17593863946248)) (node (lf 6912598055) (lf 68725718605909) (lf 688180) (lf 6912598055)) (node (lf 11879686289) (lf 128108608430249) (lf 11879686289) (lf 11879686289))) (node (node (lf 112710479093893) (lf 13490495621) (lf 3309863) (lf 112710479093893)) (node (lf 51131384602653) (lf 6510223439) (lf 10201563160) (lf 51131384602653)) (node (lf 97318121824393) (lf 121510666272924) (lf 1015875) (lf 97318121824393)) (node (lf 3355754518) (lf 7449927759) (lf 3355754518) (lf 3355754518))))) (node (node (node (node (lf 1597573) (lf 4228358203) (lf 140203773452495) (lf 1597573)) (node (lf 7674566190327676371080) (lf 12027628456416746422278) (lf 3260715) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 6510223433) (lf 10469408796) (lf 8117414157133615890572)) (node (lf 8560118009301034123428) (lf 69825498701903) (lf 123158724870216) (lf 8560118009301034123428))) (node (node (lf 10000375941) (lf 12684992669) (lf 811091) (lf 10000375941)) (node (lf 46732801122323) (lf 1044949476249747652) (lf 3293515) (lf 46732801122323)) (node (lf 53328528744465) (lf 5704933395) (lf 13422362659) (lf 53328528744465)) (node (lf 4094009381) (lf 53332622934048) (lf 139653010145376) (lf 4094009381))) (node (node (lf 1122313) (lf 12819243169) (lf 69826438225983) (lf 1122313)) (node (lf 204823) (lf 1053962173398220994) (lf 3219847) (lf 204823)) (node (lf 1351717) (lf 1794139) (lf 109962437656616) (lf 1351717)) (node (lf 16040452263) (lf 61029808136231) (lf 16040452263) (lf 16040452263))) (node (node (lf 84122371432581) (lf 680003) (lf 3260675) (lf 84122371432581)) (node (lf 828750302635278484) (lf 7449862223) (lf 10939990040) (lf 828750302635278484)) (node (lf 783718705347707014) (lf 68725987057741) (lf 1015860) (lf 783718705347707014)) (node (lf 3557187603) (lf 876643) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 12685107355) (lf 1144045712696787118) (lf 1335443)) (node (lf 1543675923) (lf 13490512007) (lf 3277117) (lf 1543675923)) (node (lf 4228128791) (lf 101553310987325458780586000) (lf 123155772080156) (lf 4228128791)) (node (lf 10994736881380318609442) (lf 8523604047) (lf 13422788680) (lf 10994736881380318609442))) (node (node (lf 2617319431) (lf 8523341883) (lf 8523849851) (lf 2617319431)) (node (lf 46730922074117) (lf 1044949476249747592) (lf 3277139) (lf 46730922074117)) (node (lf 10805813393) (lf 46734814781461) (lf 15033172003) (lf 10805813393)) (node (lf 3288719399) (lf 123709890896033) (lf 139653412798566) (lf 3288719399))) (node (node (lf 22541666164741) (lf 17248526513) (lf 69826371108926) (lf 22541666164741)) (node (lf 10268893331) (lf 7315529805) (lf 92368640737296) (lf 10268893331)) (node (lf 10773132750418740527108) (lf 14967087323) (lf 11275165736) (lf 10773132750418740527108)) (node (lf 1450033) (lf 60480052314150) (lf 1450033) (lf 1450033))) (node (node (lf 110511187435657) (lf 1613893) (lf 3178761) (lf 110511187435657)) (node (lf 3959660571) (lf 16040730831) (lf 13087473688) (lf 3959660571)) (node (lf 26940786663433) (lf 68725718556701) (lf 1597524) (lf 26940786663433)) (node (lf 33538661720085) (lf 1941613) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 68723570860061) (lf 7315529777) (lf 1409359877)) (node (lf 3025491222364862709779) (lf 8486430125394151096454) (lf 3227973) (lf 3025491222364862709779)) (node (lf 1318945) (lf 123709085556937) (lf 10469998620) (lf 1318945)) (node (lf 1433763) (lf 140202833862863) (lf 876628) (lf 1433763))) (node (node (lf 10134560903) (lf 1040447) (lf 8523833403) (lf 10134560903)) (node (lf 46732801122309) (lf 1679555) (lf 3195235) (lf 46732801122309)) (node (lf 15100813465) (lf 46734747664404) (lf 1925283) (lf 15100813465)) (node (lf 3154436111) (lf 9445746397716005126304) (lf 17047576702) (lf 3154436111))) (node (node (lf 40133852274697) (lf 17248428193) (lf 1153061708313116862) (lf 40133852274697)) (node (lf 18143619751945) (lf 14027432133) (lf 9664364560) (lf 18143619751945)) (node (lf 56628003282983) (lf 53332555817045) (lf 548916) (lf 56628003282983)) (node (lf 11879702697) (lf 130857387475110) (lf 11879702697) (lf 11879702697))) (node (node (lf 95117487743109) (lf 11953868503918561476612) (lf 3309861) (lf 95117487743109)) (node (lf 1286173) (lf 1712209) (lf 126454038577176) (lf 1286173)) (node (lf 26391030841352) (lf 123709890863261) (lf 15436636262) (lf 26391030841352)) (node (lf 32988905898004) (lf 13429788191944845393964) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 4630683653) (lf 68723570745373) (lf 7248412720) (lf 4630683653)) (node (lf 29138736029715) (lf 43985364631620) (lf 3162443) (lf 29138736029715)) (node (lf 6509830169) (lf 1008921229322191048) (lf 426019) (lf 6509830169)) (node (lf 1053944579064430754) (lf 53332690051105) (lf 126458870415456) (lf 1053944579064430754))) (node (node (lf 11208351879) (lf 139650796044462) (lf 68727664902236) (lf 11208351879)) (node (lf 85771907383428) (lf 1794255) (lf 3178861) (lf 85771907383428)) (node (lf 417827) (lf 14899789974) (lf 17046986878) (lf 417827)) (node (lf 4058562945784431820814) (lf 129757942939812) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 79791760605864921497911300) (lf 1153025970560958624) (lf 3162371) (lf 79791760605864921497911300)) (node (lf 17593863929864) (lf 6376005711) (lf 9664692240) (lf 17593863929864)) (node (lf 6912532487) (lf 68725718605853) (lf 15033172020) (lf 6912532487)) (node (lf 11879653521) (lf 15638012073) (lf 11879653521) (lf 11879653521))) (node (node (lf 113261375774854) (lf 1630279) (lf 3326247) (lf 113261375774854)) (node (lf 6936696433977169445004) (lf 5436465169) (lf 139648178307096) (lf 6936696433977169445004)) (node (lf 101716705222821) (lf 123160135041180) (lf 1597564) (lf 101716705222821)) (node (lf 4161060886) (lf 7449927727) (lf 4161060886) (lf 4161060886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11322ddc0b101b1 0x16fe11b85bd885e 0x170621f84230665 0x8ee11d823d033d) (w 0xeea2e1c4230899 0x2c40f943bb88b6 0xcf22e3c1e30b8b 0x10a40fe45c98736)) (q (w 0xe2c2df45cb879a 0x8d40aa81f88b9b 0x11cc242814d031e 0x117c231846108ca) (w 0x83c07a45cf8002 0x372080c101020e 0x10940fd420f80ae 0x7ea2e9c44d0ba3))) (q (q (w 0x10bc22145d583c6 0xe4c145833e8baf 0x176e22d83b48bb3 0xd0a2eec28d07a9) (w 0x6dc0fc45df851a 0x78c0fa41b78376 0x178610085408377 0xacc24484b5094d)) (q (w 0xa3c00945e3831e 0x63c236848a8bcb 0x179e09580ea8917 0xaba2f4c0bb01c5) (w 0x157a16bc2ad05ae 0x9b42f245eb826e 0x50c0a2818a8bcb 0x17b621a844c8317)))) (q (q (q (w 0x63a2f7c42b066d 0xfec22744898912 0x3c607883528be3 0x3b22f9c06f01c9) (w 0x10ac0f945f5817a 0x17e626184628bef 0x128a2fdc001090a 0x17e615980010bf2)) (q (w 0x7e22fec1e303e1 0x71403f45ff83c6 0x11ae236846a838b 0x9d2236c14502cd) (w 0x127c24ac461092a 0x10bc21f46018566 0xd9405a83348c07 0x78c11b81f88c0b))) (q (q (w 0x182618383aa8c0f 0xea2305c0c101b9 0x2ac283460d861a 0x119423180008c1f) (w 0x7d4215833488c7 0x1846169843e88cb 0x6ea309c3070545 0x17ec0c746158162)) (q (w 0x1216242818e8bf7 0x10fa30bc42903f1 0xaca30cc3350846 0x108c22144a38946) (w 0x18762f781f48c37 0x16ea30fc0b103e9 0x2c430745bb818e 0x16ee08f85ba8c1f))))) (q (q (q (q (w 0x1886183830d09a9 0x133a311c075020d 0x1132312c05b00ae 0x117c0004627884a) (w 0xd9419a446188c2 0x424a845e8c53 0x1256108825888bf 0x187a315c365074d)) (q (w 0x7f2316c13b027e 0x32406e462f818e 0x18ce0f181fc8c63 0x110a31ac0ad01bd) (w 0x7f231bc1f3084a 0x8740f946398182 0x78c31ec0a90c77 0x22403d831e8c7f))) (q (q (w 0x7ca320c129010a 0xe9a321c21d016a 0x86c22046458236 0xdbc221464787e6) (w 0x16c0bb4649843a 0x19361b783348c97 0x67a327c3fb0891 0xe4c19e46518812)) (q (w 0x19561c8833c8ca7 0x67a32bc39508a9 0x103a112c225044e 0x56c1e7422785e6) (w 0x1966217844885e7 0xf5a32dc06b0be9 0x8c073465d84fe 0xc2c152465f81d6)))) (q (q (q (w 0x70c02081668cc3 0x70e01d83d482cf 0x2331c3fb0cb1 0x8ac12d446b88d6) (w 0xa4415746658422 0x199e1fd841a8523 0x8a2334c3f908b1 0xf5a0ccc1910332)) (q (w 0x10bc225422987f2 0x19b61f886008cd7 0x59a01fc03f0389 0xfb42054167828a) (w 0x102e1f6840c838b 0x103a14bc26d052d 0xfb4113440d87da 0xfde1f183f6844f))) (q (q (w 0xca20b0c13d02c1 0x98c13b432984ce 0x9d6131827484ef 0xa22143c265050d) (w 0xf9c1de428984ca 0x53609d814c877b 0x19b20a7c13b029d 0x4ec2e7440f87c6)) (q (w 0x11a623480008b9f 0x63a000c4670001 0x120c0c744678902 0x63e243818e8903) (w 0xaca241c49f0565 0x129415944878942 0x128625382b2893f 0xca2159c4a90565)))))) (q (q (q (q (q (w 0x12e41de4329895e 0x129e25e83bc894b 0xef2254c4b70779 0x131423c43bd8976) (w 0x119e262846688f3 0x1202241c4c50905 0x131c2434481898e 0x12a626384a8890f)) (q (w 0x125a23ac4c308e9 0x130c24d44978986 0x129626184a48937 0x63a000c4c10001) (w 0x130424f418f8982 0x126625a8498893f 0x1282234c4b508d1 0x124c23f44a1896a))) (q (q (w 0x1246249849088ff 0x4a249c57b0025 0x9ac00942bd857a 0x9b6136801284d7) (w 0x4a15bc2b70025 0x151400942c38586 0x12d62b58012895f 0x4a25bc56f0025)) (q (w 0x160c00944b98afe 0x12f62bb80128977 0x4a260c4ef0025 0x156400944c38ae6) (w 0x4e2698012898b 0xb1a008c011058d 0x1c16344c78a4a 0x3600682c6800f)))) (q (q (q (w 0x124a163c537098d 0x50425344938a6e 0xef60a083bc894f 0x1292254c1410951) (w 0x147425741418282 0x12be29484b4894b 0x12e225ac52d096d 0x14fc25d44b78a76)) (q (w 0x12ee29984bc8973 0x130a25ec4e70981 0x148426244c18a62 0x4e26680128987) (w 0x17ea207c263081d 0xac2262c1e703ca 0x78c0f944c784fa 0x134e1fd8560899b))) (q (q (w 0x97a277c30b083d 0xbdc045425f847a 0xc9c19285f88a4b 0x156618382a48a8b) (w 0x67a2b5c5ef03e5 0x118a0cfc1dd03b2 0xe0c2f641d9818a 0xbf418282b28adf)) (q (w 0x15de1c283a68ae7 0xf9420d435b86b6 0xa341eb457b87c6 0x160e19283348aff) (w 0x17b606281eb03f5 0x15da2f7c0210671 0x30c06c45f986ae 0x31c06c40c38142))))) (q (q (q (q (w 0x19b602381788bf7 0x19be11b838b089d 0xeaa338c28b0b91 0x8c42264673860a) (w 0x19de02486308ceb 0x19e61f183e50831 0x762197c32f0859 0x16c06e41d98192)) (q (w 0x19f606381fa8cf7 0xeaa082c0f50209 0x1234110467f86c6 0x972341c4830d03) (w 0xfa421f46858456 0x1a2611981fe8d0f 0x85c345c4330885 0x99c13183328d1b))) (q (q (w 0x12ae24184aa8d1f 0x1a1a348c1b103f1 0x4ec0ba468787c6 0x68c2224693827a) (w 0xd601a83cc8d2b 0x1a5e02780af01bd 0x112201ac0330069 0xf421f4c3e907ca)) (q (w 0x16c1514699851a 0x1a760d184408d37 0x5d234fc05b01bd 0x69434a46a1803a) (w 0x1a8e21b844a8d2b 0x1702352c01104d9 0xcca353c2cb059e 0x9fc19f46a9864a)))) (q (q (q (w 0x1ab606380dc8d57 0x118a357c28d055d 0x1a5e33b80c30d2e 0x16da358c363074d) (w 0x1a92359c3ed08a2 0xeaa352c28b051e 0x71c23646b58ae6 0xa9a35bc3d507a2)) (q (w 0x102a012c2af004a 0x1ec08341cb8396 0x1ae6347856c854f 0x76435dc15f03f9) (w 0x1af6244848508d2 0x1afe17082dd0791 0xcf2360c3890751 0x26c07a46c38732))) (q (q (w 0x3d618383a48137 0xdee1bf82b906f5 0x70a1bfc3110771 0xc1c1d440398072) (w 0xff414083c88387 0x39c01b80ec8d8b 0xd241a583348d8f 0x4f409f81f88d93)) (q (w 0x99c05883368d97 0x10bc2be46cd84c6 0xed422d86cf8b02 0x1b4e1b1868e8da3) (w 0xce236ac0a901b1 0x183236bc0ab06ca 0x1b342b6460d8242 0x5ee0bd83d28d9b))))))) (q (q (q (q (q (q (w 0x1a3e2b683550d1d 0x1ae236cc07301d1 0x4ac2b8850906ca 0x1b42284c56d026e) (w 0x1b4c2be46b9872a 0x10b436786b90ae2 0x9a4133855703c6 0x142634785090ada)) (q (w 0x31c2b8c22b03f5 0x11d623a814c8afb 0x142427686cd0aad 0x142608c80d889db) (w 0x38a347c1e30cf9 0x78c21646b980da 0x1b3e11b868e8d9b 0xd02368c133076d))) (q (q (w 0x1152021c33d0086 0x3a20e5c4510396 0x18ea12ac0e504aa 0x344072463b83c6) (w 0x142605585088da7 0xeca36dc3810b7d 0xfec33546dd862e 0x7ea370c2370dbf)) (q (w 0x1ac15446e3846e 0x1b9e0f186428dcb 0x181a374c14f02f1 0x274266460782b6) (w 0x1bb603280ea8dd7 0xede1c082f7076d 0x1142377c07301d5 0xd2415946f1872a)))) (q (q (q (w 0x8d42f146f385aa 0x2dc23546f5845e 0x4425e46f7814e 0x1be627d8007001a) (w 0x1bca36ac1190da9 0x7cc220801d08d6 0x612379c1f10886 0x7ca011c0290046)) (q (w 0x4841d444c5898a 0x6a422246fb8612 0x73417a840a8dfb 0x86c37e81f08dff) (w 0x1c0613783be8dfb 0x7f2381c0c101b1 0x1b2a382c13f027a 0xb4c14f4707846e))) (q (q (w 0x3d61b180f48e13 0x19ca385c3250859 0xbdc1d4470d86c2 0x18b428f470f8702) (w 0x80403480ec8e23 0x177e06785de8e27 0x18e609f813d0c71 0x8440e7812b04b9)) (q (w 0x7c238ac6cb0456 0x4ec09f86cb0cca 0x5ca38bc12b0a3e 0x1c5c100851b0e2a) (w 0x140409d813d03e2 0x14e409f851f0c86 0x4f431684e4827b 0x1b2a09ec52b0a3e))))) (q (q (q (q (w 0xd8c3048705021e 0x4f2280c5390a5e 0x1cc12a452f88b6 0x139431c85010a4e) (w 0x4ec0dd809d0e22 0x14f428f813d0a5e 0x952280c52b0e0e 0x27434980470c72)) (q (w 0x140428d813d03ea 0x4ee09d851f027e 0x4ec27287110a55 0x4f613483bc8277) (w 0x129a09fc2690281 0x9a4254414184d2 0x9a61b686a684ab 0xef61ab83610565))) (q (q (w 0x36a22fc13b08bd 0x185c1e544a780b6 0xcd20d8c1b30362 0xc05f44a9884e) (w 0xd7419944e58012 0x4ec235845f0566 0xdb430883328a03 0x46c09084ca8a37)) (q (w 0xf5c1f686508997 0x16340cf84d48a3f 0x4a293c307061a 0x137400680070022) (w 0xce413985448a57 0x4ec21e83f1066a 0x6bc0dc841c8a5f 0xca61a58328835f)))) (q (q (q (w 0xde01b803b067d 0x171201dc28d0ca9 0xb341d3453983ca 0x4ec230453d8752) (w 0x609d800088c3 0x11aa2a2c13b0a89 0x4ec231446b8276 0x11a609d846888c7)) (q (w 0x122a244c13b0911 0x4ec242448b8276 0x119e09d8466890b 0x63a240c13b0901) (w 0x4ec2f1418f8276 0x178e09d86968b8b 0x1af20ecc13b03b1 0x4ec37a46118276))) (q (q (w 0x131609d84c48c2f 0x1bda316c13b0de5 0xbe42e2413b8276 0x11a423e81608c73) (w 0x19461ec869888fb 0x612349c4690911 0x4ec159469780da 0x11be230846e8d4f)) (q (w 0x11a423b405f80be 0x1072365c14d0d7b 0x3426046f3860e 0x13062d18011000e) (w 0x186a37ac46b0565 0x186e1b1833903de 0x1bde0fe84290795 0xdc072470582b6)))))) (q (q (q (q (q (w 0x12c41b8403781a2 0x7436543718906 0x212258c1f103e6 0x1b2e033819f00ee) (w 0x171433581b90bfd 0x8541b6835d0c2e 0xb7c20c47078436 0x1512388c4010892)) (q (w 0x1acc003471585f2 0x1c6613886f48e2f 0x194232ec1530cb9 0xe542db471b87da) (w 0x1c761dc83810b7a 0x8ac16082bb0642 0x9242d9871b048e 0xcec228823e8e3f))) (q (q (w 0xfb4075816707ae 0x192a0b3c19d0336 0x8fe1f6869b0cba 0x163411f816709f5) (w 0x30407541678aa2 0xbdc0418166847f 0x1c7c0ef871d039e 0x90c115871b0b66)) (q (w 0x1712041c249048e 0x100c2eb8383042a 0x1acc173857907c2 0xfc41f983a50702) (w 0x54c1e9416786c6 0x107c0b385b28e3b 0x14dc0e785270de6 0x13042c68249033a)))) (q (q (q (w 0x194416282bb0582 0x1452041c3ed0106 0x20c2cc4167843a 0x9260a985fe8107) (w 0x5b4071809d0375 0x78c0fd85ff0182 0x6040bd471f808e 0x1141e8417b87da)) (q (w 0x1592022c3ed07a6 0x56c0fc40838106 0x1c86115818183c6 0x3ac391c0c10ba9) (w 0x8ac390855100c6 0x20c2d582470486 0x59c0f940838aca 0x304073809d0176))) (q (q (w 0x8ac0f185b303f6 0x124c2b282470486 0x26407640838106 0x3042b8409981d6) (w 0x20c12182470cbe 0xeaa041c56503c6 0xc341d541678242 0x1a3c2b24243824e)) (q (w 0x20c37c822b048f 0x20e15d82c1058a 0x36a2b8c11d01b9 0x186c199465f8162) (w 0x7bc221461b86c6 0x18041928431066a 0xc1c18282fd0c36 0xd8c22c8381074a))))) (q (q (q (q (w 0x121a0f7c4c108ba 0xc3c05384ad0d92 0xc414e84270a02 0xf2c22483f105be) (w 0x199c217841d079e 0xe7422d85b707f6 0xb0415d83ed03de 0x16cc2bc83e1058a)) (q (w 0x16640b981770296 0x20c0e7815b0aca 0x6540f080810aa2 0x34424940818336) (w 0xc3a0f7c09901d6 0xe2c32c429d8956 0x114c2db430f87f6 0x16cc1f6830f079f))) (q (q (w 0x117605a84cc861f 0xd54221842f079d 0x16cc12d821107da 0x12b61f684528957) (w 0x10bc20e83b70891 0x12ac25685b707f6 0xc3c2d181390b66 0xbdc1c083b8861f)) (q (w 0xfec217841d0892 0x185a1dbc4ad0b6e 0xfc41f982fd0706 0x1b7c333841d0892) (w 0x15e41f083fb085e 0x16cc1db84c1079e 0xfb40e7830f04a2 0x20c16282c10576)))) (q (q (q (w 0x2040cd819503c2 0xc3e1f985c48103 0xce21c1c15b0c65 0x16cc2e380b10e0e) (w 0xbfc1df826f0b32 0xfac1f083fb083a 0x1be42b283cf0af2 0x804129818302fe)) (q (w 0x14ac04183ed039e 0xaec16282c103be 0x131c0f7417f8102 0x60e2c683df00e6) (w 0x11641c081210386 0x12b422d84c107da 0xaec16282c10a56 0xea41c0845883df))) (q (q (w 0xc340f786f9024e 0x95c22d84c10646 0xb040ef852b095a 0x5fc04082bb058a) (w 0xdf20f7c3ed0106 0x168c1d883b90266 0x10741c082f7061a 0xfec16282bb0c9e)) (q (w 0x14ac0f785b7085e 0xaec16282c103be 0xbfe2d981cf0102 0x107417b830b0305) (w 0xaec16282c10a56 0x77c0e785b707f6 0x95c0f7817f0102 0x45406c417f85fe)))))))) (q (q (q (q (q (q (q (w 0x1594058811d0307 0xfec327844b0b32 0x5fc37c85b7085e 0x77c29581ef0b66) (w 0xb1416082bb0102 0x20434c85aa8103 0x77c26e417f87da 0x1a6c151855100ae)) (q (w 0x154438e864a83df 0xdf60a3870085ff 0xec60ce85370a4d 0xede04083d90b55) (w 0xf841ae83630539 0x31c06d429d8af2 0x16642b280b1079f 0x1be41db858d00b6))) (q (q (w 0x154415d82c1058a 0xede04085ab07b6 0x7bc255c27f07a1 0xfb40ef852b0616) (w 0x1be404085ab076e 0xbfc15d82c1058a 0xb1437c83ed039e 0x2042d582bb0582)) (q (w 0x11423641ef876e 0x7bc34c858c808b 0x2042d583ed076e 0xfac0bd83be83df) (w 0xbfe328858c82f7 0x163418584ab053d 0xfb40bd826f02fe 0x77c29580810b56)))) (q (q (q (w 0x5ee15d82c50582 0x5ec1e9819b0089 0x11604085ab07da 0x121404a813f0859) (w 0x13411a822f0b9e 0x7f40fc81490296 0x2560f1817302ee 0xbdc2d186db0771)) (q (w 0x10b20bdc2a30c26 0x1214234813f0126 0x7c410d82150912 0x5ec0b680530376) (w 0x10bc04a815502b2 0x9fc146858d0b66 0xf841f681cf07ae 0x78c2a885ab0af2))) (q (q (w 0x94c12884530b6e 0x14e040808307da 0x5dc0fe8047047d 0x8dc38f409383c6) (w 0x6542a881e1026a 0x5ee02981ef0336 0x184a0bfc0c10dc5 0x5fc075423f84fe)) (q (w 0xa82128c1ef03c6 0xca414484a304e2 0x1134200842d0696 0x127411786a3086e) (w 0x11ac00085cf027a 0x124a000c46308d2 0x234128806100ce 0x52c1ec858d0002))))) (q (q (q (q (w 0x5640bd81790292 0x15e41f081cf0126 0x78c02980810b56 0x1142a881e1026a) (w 0x60f7819b032a 0x11c21e86eb01c5 0xec4309841f074a 0x13041ec858d0676)) (q (w 0x116c1c0827f0b66 0x16dc22984590a3e 0x73c0f081350002 0x66c29b83ed032a) (w 0xb1416082bb033a 0x7bc04085ab0106 0x252000c053008a 0x114c2db85b3085e))) (q (q (w 0xf642c6809304a6 0x40a981e1026a 0xfb40ca81cf0aa2 0x20c2bc83e10336) (w 0x1140f780810b56 0x2042d5804507b6 0x10423640018aca 0x14e16f86f4808b)) (q (w 0x1162040c62703f1 0x1bc2041c3ed072a 0x11bc02e409387da 0x25605d849280bb) (w 0x5ee218835d087d 0x11020cac3ff0b89 0x81c2e241e1885e 0x9461c585b683df)))) (q (q (q (w 0x7c2194c5450669 0x8c42e241e583ca 0x110c2bc83e106ba 0x1004201834b885e) (w 0x16c02a829c8763 0xd742e281a702f2 0x156166857907c2 0x14e214ec5bf0b65)) (q (w 0x2c436485c5042a 0x100c20085990aca 0x107c20e83f307e2 0xede27d857907c2) (w 0x110420881130cd5 0x1ba21f5c5b3085e 0x11cc00f80d70162 0x171423386a90d92))) (q (q (w 0xca2229c57907c2 0x5dc027804901ae 0xfcc21e8453036a 0xf8422382070836) (w 0x1632027c4fb0af2 0xcb438d8111094e 0x1284104813d085a 0x104421f834900aa)) (q (w 0xfac027866b0806 0x10bc2bc83e104d2 0x16cc2d583b705be 0x154414e859909f6) (w 0x193c08986de809f 0x16cc217804f01af 0xd741b681ee809f 0x1004209843f0882)))))) (q (q (q (q (q (w 0x15e41f085bd0892 0x8c433541ef885e 0x11041a484130b8a 0x10bc2bc83e10bae) (w 0x82433e432983de 0x104c21f83490b8a 0xf8419481130cd6 0x74c0f7842f0af2)) (q (w 0xca627d85b303a2 0xfb4171869b05fd 0xfc41b6843e85ff 0x7bc17f8329076f) (w 0x74427d85b3085e 0x35c2cc85ab03a6 0x154402785b3085e 0x19ac089844881af))) (q (q (w 0x10bc02780d7082a 0xec42de404f8b66 0x35e2d9842f0892 0x35c10385e30909) (w 0x16f42bc83e107e6 0x16cc21784490806 0x81c02a40d789f6 0x13ec21f8441083e)) (q (w 0x1541f880d680ab 0x16f422484030802 0x128a02ac5b3085e 0x2c411040d78bc6) (w 0x171423386c9091a 0x35a110c57907c2 0x35e2bc83e1071a 0x1b2217fc05509f6)))) (q (q (q (w 0xf842e282210156 0x100420e42218af2 0xedc17f432985be 0x16cc21780550652) (w 0x1562a8804f0b32 0xe3c1a582070441 0x7bc20983f10cd6 0x13ec2d981d303a2)) (q (w 0x10fc1b680d68443 0x10bc0f782210e22 0x74c0e884fb0b66 0x154402780550b32) (w 0x1561b28514809f 0x35e242815908c5 0x116c04941ef83fa 0x168c02780938b6e))) (q (q (w 0xbfe08f86b08443 0xca627d85b30b32 0x8ac22c42218442 0xe0402785b707da) (w 0x13e27d82470442 0x88621982150881 0x185a123c4030909 0x11041b6835d07e6)) (q (w 0x10bc2bc83e10bae 0xc941f882b28697 0x86c19a843f0916 0xd2c2b280b10e0e) (w 0x10bc27d857907c2 0x16da1a5c22f046a 0x168c1158083053a 0x168c2de80928107))))) (q (q (q (q (w 0x1062041c0830b66 0x20a0d2c41d034a 0x78c2be40838652 0xca61b083aa853b) (w 0x10621d8c48108f5 0xede1f8843f059a 0x11cc21e85ef0299 0x8d41a584670e22)) (q (w 0x10bc027816907c2 0xec40b0434b8b66 0x7ec01984030763 0xd2c2ff844b0dbe) (w 0x1854058821b042a 0x5a427d83e10b8e 0x78c2d9842f009e 0x168c04985990aca))) (q (q (w 0xd2e1c58082809f 0x8ac1a584590b6d 0x13c041838107da 0x13e27d85650d1e) (w 0x78c36d817f0681 0x24c2b285b30107 0x10841e540938b46 0x12121a5c3fb0c9e)) (q (w 0x6f41e543eb88ea 0x39c0274415836a 0x114e08d862a888f 0x13c2f9812109b9) (w 0x7ba236c1170126 0x29c1168233021e 0x16640f1857907c2 0x17ca0f7c5650aa2)))) (q (q (q (w 0xc342c684dd026a 0x13c0f783a9060e 0xf5a0f7c09d0126 0x56c22c85ab0676) (w 0x1140bf81fd0b6e 0x15440cd83ed0182 0x52c0a481ee808b 0x78c266804503e2)) (q (w 0x5fe2a8822b0aca 0x7be03686fb09b9 0x11b4071846f8b1a 0x274049804f022e) (w 0x137409a86b888eb 0xea436c858d0612 0x13c100809308ea 0x1a40c24475813a))) (q (q (w 0x33c0fe849302a6 0x13c00080c101a2 0x13340f8814708ea 0x13c0bf820103c6) (w 0x8fc1eb417f8aca 0xfb40a9815b0b56 0x18ac28a423f8126 0x24c02781170256)) (q (w 0xa34309858c88eb 0x16ac0b683d704fe 0x17fc0c081f102a6 0x5fc04983ed03c6) (w 0x612240c5650aa2 0x54c0a386d908de 0x13342ff81f1013a 0x5fc049800103c6))))))) (q (q (q (q (q (q (w 0x13c24082010aca 0x5fe2b2817f0e46 0x54c0ad857f0b55 0xbdc154446f87da) (w 0xd8c30d83a504de 0x2ec249828f0b66 0x4115825901c2 0x24c23a817f0422)) (q (w 0x16ca070c04f0aca 0x17fa240c515043a 0x120405e846f01c2 0x15940f1809d03ea) (w 0x1c52070c04f02fe 0x186c1d2833504e2 0x3842c685b306c6 0xac0a5857907c2))) (q (q (w 0x120405e80bb0926 0x24c0f1809d03ea 0x386027817f0aca 0x11b41d383630b65) (w 0x107a070c09301c2 0x3d42d9446d8356 0x1664070858d0126 0x8ac02240e18aa2)) (q (w 0x78c022c0c103f6 0xe92070c56501c2 0x124c18480bb00aa 0x614036806309ba) (w 0x27401181bb028e 0x8e049804f0002 0x163401181ef01c5 0x8ac2ff81530dde)))) (q (q (q (w 0x804000847504b2 0x5fc1088093009e 0x8e2cc80e10aca 0x7ec115847504b1) (w 0x8040bf82110002 0x8c0f180c101c2 0x8e2cc8565009e 0xa3421483cd0b55)) (q (w 0x11bc19f81f904fe 0x25202ac0230702 0x116204ac04f017a 0x386011838107da) (w 0x5fe011809304a2 0x1c7c122838b0d65 0x1542ff858d047e 0x8c1c0804f0456))) (q (q (w 0x13c095817f0126 0x7ca02ac5650aa2 0x145405a817f8902 0x16642b281e300aa) (w 0x614115824880ab 0x6ec108814704b2 0x25403181e303e6 0x4ac1008001013a)) (q (w 0x4ac2b28447009e 0x15602a804f0402 0x159405a81e302fd 0x1562cc80550a2a) (w 0x7ac23183f10945 0x17440228159087e 0x15e41f0855103fe 0x541c483850182))))) (q (q (q (q (w 0x16cc1b180e10456 0x8c049838b0b6e 0x15406880cf0926 0x2540814045809e) (w 0x92c120819d0136 0x33c24983810e2e 0xb1415d82c101a2 0x1541c585b701c2)) (q (w 0x2560498023009e 0xbdc186808909b9 0x25428a811b0756 0xd8c1bc804500d2) (w 0x66c03f839d0002 0x1c5c2d980e10496 0x34406784930702 0x16dc16282bb0582))) (q (q (w 0x15404980230716 0x118a000c599009e 0xb7c20e4023816e 0x12cc1b9404585ce) (w 0x10c4221404f893e 0x73c12e405586ba 0x6c14d845e8127 0x26e21e81f6812b)) (q (w 0x386111818f091d 0xfdc20c41038346 0x82c216417f83a6 0xb940bf841c831f) (w 0x66e00b86a082ff 0x67600b801d02f1 0x7be16e82e50831 0x6ea105c4370ce9)))) (q (q (q (w 0x5242e7423f8296 0x68c0b9424183c6 0x74c0e88484848b 0xdb41ae84a283a7) (w 0x79610a81e48493 0x117a125c16d0549 0x94619a833705a2 0x8ea11fc0b7047d)) (q (w 0x4112423b8002 0x1e0008006844b 0x320cfc001033d 0x4008400d8002) (w 0xa6e00086a48023 0x10b2000c0010d95 0x7a40c742bb83d2 0x53e0d4814e831f))) (q (q (w 0x143a15dc4330575 0x130a160c12b026e 0xb40bb42c5800e 0xc26233868085bb) (w 0xc221b9c011096d 0x3416243098866 0x4425242c58022 0x341b943cd800e)) (q (w 0x2c42af4373800e 0x2d427543e189ea 0x5321f6c60f09c6 0x8412843f788e6) (w 0x10b6218834c84a3 0xf32128c25103ed 0x2ec08243cd801a 0x111e1b28518820b)))))) (q (q (q (q (q (w 0x1c62233c1b502c1 0x2bc235446f84e6 0x98c30044758142 0x1236201844a8903) (w 0xa7a247c1a70299 0x89c1e94493859a 0xaae13782aa844f 0xcd224ec3810cd1)) (q (w 0x4bc12c449f86c6 0xc3e1f8830e894f 0x12ae1ba83770021 0x12b632d80990985) (w 0x11f2259c1b90895 0x15c26844c7805e 0x4c608b813101ba 0x116226ec04b01b5))) (q (q (w 0x842b544fb8dfe 0xdb41ae85c48a2b 0x77c1ed818c8a3f 0x4ac1128260831b) (w 0x149e0af869284c3 0x382128c2510ad5 0xc0c027452b834e 0x9060a58240809f)) (q (w 0xe92237c26308dd 0x1041ea453785fa 0x14a4039818a8083 0xf520c5c4e70402) (w 0x5a41014227844e 0x1c00684ae8407 0x123c2e345398022 0xff40ca448f8c2a)))) (q (q (q (w 0x15460a481f0832b 0xd122b2c0bd0c45 0x99c2a245798732 0x98e131845e84cf) (w 0x25202ec4ed00b9 0x14000409584ca 0x9961f1830e8003 0x6c20cac3e50329)) (q (w 0x99c28041b182ba 0x2560188094861f 0x14ba000c1350001 0x52c0fa43e387c6) (w 0x140613a86a888bf 0x1222297c1e703e9 0xf5a2a2c2130432 0x3c4008457d85de))) (q (q (w 0x118423880b881e3 0xfd412340b989da 0x74c181841f083a 0x5542ff42478946) (w 0x2cc2344303846a 0x83a059c5450146 0x40c0ce420f8246 0xda41d541038172)) (q (w 0xda608d8518833b 0xd2a1fac06f0551 0xc140ce434b82b6 0xfa61f485b4833b) (w 0x3ee07e80fb0999 0x50c0a286970025 0x11c600780050016 0xa8c14f801b04ed))))) (q (q (q (q (w 0x15fe05184cc8a8b 0x128a047c08f0171 0xe5419e458d8592 0x168e18386788b33) (w 0xf961f383e50795 0xcd20c1c1130305 0x55406b43e78bee 0x9241af80b881af)) (q (w 0x92627684630946 0x7f2077c0ef0419 0x27c05680d703b2 0x79c128420d83c6) (w 0xe4c1bf41e78856 0xbac006829684a3 0xdfe2ea84c286bf 0x16ae1c38401089d))) (q (q (w 0x101e203829307a1 0x3622d9c3f30961 0x156a2dbc0dd002e 0x15422e7c4d100de) (w 0x6c13345518436 0x37c19c8335005a 0xc2421f45e381b2 0x10c41324309888a)) (q (w 0x65420c45f78866 0x96e112825a8c03 0xc2c26c461b8266 0x47c2fd4623883a) (w 0xa340a283d48c4f 0xddc1ba82c68c97 0xb4616884928c9f 0xb1a16ac2d506e1)))) (q (q (q (w 0xb1e1dc83b505b2 0xdc629983d90c95 0x8a249c3770db9 0xc9c19a4023814e) (w 0x1712325c0a70a67 0x148c2138325082a 0x198400944158a6a 0x14007804700da)) (q (w 0x1425a46618016 0x61233ac00b001e 0x80403986ef04ae 0x6040fd851d0182) (w 0x78c27381450286 0xe9408983aa84af 0x17e4085834c8d03 0x15cc20a8431070a))) (q (q (w 0x1bf4245868104d2 0x14ec298834d86c6 0x8dc11984b908b6 0x14d42918257045a) (w 0x3c002867503c6 0x148c1a642578016 0x8cc11681e30a6a 0xe5432783b4869b)) (q (w 0x4ac1a6853104a2 0x12e429d86430a06 0x1433a81e3046e 0x95c273800b001e) (w 0x1bbc09580be84a3 0x147406082010db2 0x139c128818103f6 0x946007800503c6))))))))) (q (q (q (q (q (q (q (q (w 0x99c36684310a75 0x9cc138846f078a 0xc2c02386610546 0x5140a18471030a) (w 0x32c2ff86750a6a 0x8040f181fb019a 0x94425781810a3a 0x139c005800f000a)) (q (w 0xa7c19783e284af 0xf0c1e385b30bee 0xc2c29d841d09de 0x95c0e781df0026) (w 0x147406580cd02ba 0x148c0c081fb0bfe 0x944257867503c6 0x946005800f000a))) (q (q (w 0x115c1dc82ef0c9d 0x140c22d8395076a 0xd3432185310582 0x8ac33a81e309ce) (w 0x3c12882370972 0x94629d80050016 0x114212bc2eb052d 0xf7c0c5432f8816)) (q (w 0x944290418b8a3a 0xd3632c853a84a3 0x94433a83630a6d 0xf0e29d82510712) (w 0xf2c17184210891 0x62c202815b05e6 0xcba0c5c52904a2 0x62c25c845b072a)))) (q (q (q (w 0x94416d83c1032e 0x3c00283c30a62 0x1b0c163418b8016 0x14c409b845b072a) (w 0xa6414b84e70786 0x2c12882db0316 0xe3c1a6418b8782 0x9440c5853f080a)) (q (w 0x116c1ca83b88317 0x9461b1853a832f 0xb1e1838675074a 0xdfa128c2510a59) (w 0x1400786810222 0x1702171c3ab0016 0xb8a138c27107e2 0x94612882c7060e))) (q (q (w 0x944294818b06e1 0x3c05884b4858f 0xb1c290800b000a 0xe940e98044858f) (w 0xf7c17e8497094a 0x841df848104ea 0xcd419c832504de 0x14a429a814308ca)) (q (w 0xfbc31b821504a2 0x14b41b1861907e2 0x3c00282c70986 0x195a0a1c53b0016) (w 0x8ac11b853f08b6 0xbac2be42518cfa 0x65c1da864f028a 0x140c099845b072a))))) (q (q (q (q (w 0x14261853b0dce 0x50c298800b001e 0x12ec128818a828b 0x78c0058005001e) (w 0x1426181430a62 0x14b40a2800b001e 0x51606083408287 0x130c29d80830a7d)) (q (w 0x2c00780050286 0xcf438782a8800b 0x1413683428017 0x50e2fc86b4801f) (w 0x12ea0c5c36d04e1 0xe042f8844f0452 0x7ec0a980c1068a 0x9b426181e30bfe))) (q (q (w 0x4a114c237000a 0xc1c186853907ea 0x9b413582c305ee 0x4e00282b7057a) (w 0xe041d28363096d 0x12e41ca84c10026 0xb0c15b82bd0452 0x2a009c4b5000a)) (q (w 0x3c06080dd008e 0x70c29c826d04d6 0x4c25e8381023e 0x8a425c83950982) (w 0x1415b82bd0586 0x2e002826d067a 0x107c34a81b30611 0x10a007c4390832)))) (q (q (q (w 0x4dc2ed40138722 0xc041b383aa8367 0x94606b81fc8453 0x4bc04582f10109) (w 0x10602086b684d7 0x18c2136c2930ca5 0xfcc222426f8096 0xa43894293843e)) (q (w 0x13e17d804e8053 0xeaa15bc3910681 0x1a15ec36304d2 0xb12145c29b0516) (w 0xa6e1a782ed05b2 0xb0e18d83150589 0x1fa163c0bd01c9 0x100428f41cd839a))) (q (q (w 0x34406784c285c7 0xbce11b85f085db 0x9942e2869d0ccd 0x8e4118838d071e) (w 0x10bc33583b70cc6 0x134c2b085630aae 0x97211cc5670463 0x7a406b425d844a)) (q (w 0x4ac12f82608613 0x98608f867e84bf 0xcbe2af85eb032d 0xa5a1a6c38b0385) (w 0x732021c6c30086 0x12c23141cd85ea 0xec162404b80a2 0x47c1d542f58622)))))) (q (q (q (q (q (w 0xdc6146833c869f 0xafc1bc437f8536 0xb641c8c31f06f3 0x182c19f43bf86fe) (w 0x134402b811d09d6 0x13ac14d82eb062a 0xf0e1df837f0ab6 0xfb408c87030681)) (q (w 0xb141ba855d0a0e 0xa6c27583bf0786 0xa40c6411985b2 0x942014c0670402) (w 0x12220c6c42b064e 0x29423480d70d12 0x1504026818d0c9a 0x1a3414982a30052))) (q (q (w 0x304176827f002a 0x15742838341067a 0x155c162832106ea 0xa6c1aa82f70ac6) (w 0xdfc2ad856705b2 0xf5a014c3af0232 0x75402c817702a6 0xf6c1e8404d8a82)) (q (w 0x134402682eb05de 0xa417782eb062a 0xb641c8837f0ab6 0x8c42b4402986fe) (w 0x16611b866a809b 0x15a2026c6c30099 0x3fa052c1cb0472 0x1d432d81cb049a)))) (q (q (q (w 0xdec08b8569017a 0x157c19183ab0b9a 0xbb41a882eb05ee 0xb64290828b0682) (w 0x159c1aa80290536 0x35c1d680a481af 0x296014829b05d6 0xb64188804d0589)) (q (w 0x1362b38029014a 0x134436183130589 0xeac2e681210ad2 0xbdc052804d0abe) (w 0x1362b382d906aa 0x13ac1aa82f7069d 0x25406f40a5809a 0x10fc1f881950792))) (q (q (w 0xce42118427064e 0x1a341498123066a 0xdd42ae850707da 0xc7416284d1068e) (w 0x155c052855f0622 0x15842b382d906aa 0x13602684eb0052 0x12a204ac4e5006d)) (q (w 0x95c1e4809507da 0x844342409584fe 0x1b0c2b485d70dbe 0x65420e81cf012a) (w 0x141c138868d0526 0x155c1a383750aba 0x156c14d835505ee 0x159c0148561009a))))) (q (q (q (q (w 0x24a04ac3af075a 0x1b7c108841d0456 0x17242b485d709a6 0xebc04a82c506be) (w 0xb641aa82f7075a 0x159c0148561009a 0xa602682d90722 0x1aea026c2eb0b91)) (q (w 0x7c2404035806a 0x2561c586448127 0xf22052c2ab0665 0x71c1ea40d784fe) (w 0x714206828d07b2 0x63603282a88233 0xa220e2c2e5053d 0x71e14f82a50062))) (q (q (w 0x8c61c382f90749 0x141c09582ed01d5 0x94603182010006 0xa61dc80290769) (w 0x2406880bf01d1 0x3dc03182010006 0xe1437a40bf84a2 0x94614a834281d3)) (q (w 0xe5412bc45b0051 0xa2606384ea84e3 0x1fa145c2f90d81 0xd42d941c98392) (w 0x28c22184450842 0xa4e10e81e3099a 0x18d405680190375 0x156c10784d08537)))) (q (q (q (w 0x190c28540a98152 0x10b2107c5850b1e 0x8ea154c32506ba 0xd6431c42ab800a) (w 0xb9629e83a70752 0xbae0fd846703f9 0xb4430182cf0e11 0x60c98000859f)) (q (w 0x65a0c9c1290ac9 0xc5c17a4197826e 0xbd604f852e85a3 0x3a02bc0570ae1) (w 0x70403f400f8cf2 0x1222043c08b010e 0x159a0e0c4a1091a 0x24a189c4fd0162))) (q (q (w 0x24e19983350d0e 0x2a191c45b0da1 0x6a42fe4343800e 0x110a1a7c21b03c2) (w 0x11d21a4c4310692 0x12c06f80dd0192 0xca6180832886bf 0xe921bdc69102e5)) (q (w 0x7ea1bfc6590822 0x17721c3c209040e 0xfc4341439187b2 0x110c21f83870356) (w 0x7ec33281f28753 0x1ac16343ad83c6 0xb1e0ad85ca80d7 0x5d40b981d500b9))))))) (q (q (q (q (q (q (w 0x7560a5846a80bb 0x2ce2fe80b30375 0xebe06880cf096d 0xcd4192832708dd) (w 0x34437643bf8672 0xf1611b85d28787 0x11142fb83890a6d 0xc340b343d78886)) (q (w 0x99410481fa82cf 0xe240888385087e 0xeac1d28113001e 0x1072104c55707ae) (w 0x12b21f1c3a5093a 0x13ac28385cf0786 0x45c2ad811f0236 0xb1414b865487e7))) (q (q (w 0x157c2f58256852f 0xb161aa860284af 0x55e1ff81570795 0xc6c18a8013052d) (w 0xad41bc40138586 0xacc1af84a2852f 0x17e4194828b0186 0xc562f484c28587)) (q (w 0x157a161c11f0585 0x50a18dc5670b9a 0x8cc103848b0226 0x158c221843f0356) (w 0x44e2b383630aae 0x11413a849703a5 0xcd41998093003e 0x11621184310866)))) (q (q (q (w 0x105c1d5811b0411 0x159c1b1854103a2 0x6c01081788287 0x5e42fc840e82f3) (w 0xe240a1841d0742 0xd8c2b18045087e 0x15820a1c5410ace 0x5e60a9815b0722)) (q (w 0x50c131841305b9 0x7ac19a8333003e 0x44c0fc81ff0856 0xd8c2b18045087e) (w 0x15042ad81790ace 0x186407c800e808b 0x9a41f8843f088a 0x24a007c363057a))) (q (q (w 0x24e0bd843f0846 0x11dc24184990a01 0x5cc00c814f08e6 0xbf4049841702ee) (w 0x5e40078045074a 0x158c2ad856706c6 0xe92007c5410aae 0x1161838363070a)) (q (w 0x44408d85d10751 0xeac2ab85630d02 0xe940228389074a 0x3c2b3830706c6) (w 0x159a007c55f0aba 0x17841f9404586c6 0x3c0b4855f0242 0xd8c14c83a701f3))))) (q (q (q (q (w 0x44e2ae855f0ace 0x157418380450749 0x1162af81130ab6 0x157c2ae82ff0acd) (w 0x292022c04509d6 0x7f42b0842b051a 0x32406e802f0dee 0x155c208830f07be)) (q (w 0x18242ad807105ee 0x2bc007824309a2 0x19fc16f85e30142 0xaf42b18363008a) (w 0x13ac2af855d0ace 0x19fc30482df0126 0x159c1b18045057a 0xe42049c55f0aba))) (q (q (w 0x47c04940a182a6 0xbb2049c55f09d6 0x3c10086ef0cb6 0x156a052c0930256) (w 0x159c1b180a50c12 0x296283855d0abe 0x3b404580270985 0x173c09a81df0132)) (q (w 0xbdc183830d09a2 0x24c05f82010abe 0x2941b283ab001e 0x3e2052c55d0abe) (w 0x2be05280930532 0x9ac03a82ed0629 0x46c268850703be 0x2941cf811702ce)))) (q (q (q (w 0x2fc100855f008a 0xf5a07cc00f0126 0x1fc0d6823d092a 0x134428381df0c82) (w 0xe7c2ab81670236 0x804057855f008a 0x29408b8567017e 0x3c18d85690126)) (q (w 0xbb435540bf81f2 0x2fc02380690546 0xe0400780af0ab6 0x11405283a10126) (w 0x32426e400f8abe 0xe340c581c0808b 0x16f410b821f071e 0x155c2b1855b0bae))) (q (q (w 0x24e11b836f085e 0x36428381390151 0x156c00781170262 0xb442b483950052) (w 0xe7412b4029801e 0x2960078569072a 0x116c052802909d5 0x4a014c569001e)) (q (w 0x72a009c00f063a 0x15c2ad845b0622 0x3c1ca801309a2 0x15a405284eb0052) (w 0xa615f81ca8027 0x15a41ca81390771 0x15a422d8013001e 0x4cc13840a9801e)))))) (q (q (q (q (q (w 0x362057c569001e 0x2bc283860f0246 0x134419784eb0aba 0x3c1ce80130152) (w 0x29414440138ad2 0x1b6c19e40138026 0xeca052c5670026 0x2a617b8411058a)) (q (w 0xcac0d182bb0a3d 0x100c0f08603083e 0xb413340af8802 0x9940f482bb03f6) (w 0xa8c14f8273015e 0x13ac096813f0152 0x16f41c08403001e 0x158c20084a30a0e))) (q (q (w 0x9fc00982cf0aae 0xcc406d400f814a 0x12c06382a10752 0xe34251800f0bda) (w 0x15742ad82cf0126 0x155c2b185bd051a 0x10bc1e080a504fe 0x4c11b80130802)) (q (w 0x3e2b3801300b2 0x3e00782390025 0x112410c82e10c2d 0xc9416584cd0b86) (w 0x2d430283390846 0x1712009c365074a 0x5541bd402d8316 0x1661b2859a8097)))) (q (q (q (w 0x942049c233098d 0x7ac18440a581a2 0x2be1cc80288153 0x9040dd80d502e9) (w 0xe0c11780c50192 0x133205fc15b0bfe 0x85434540d5842a 0xe1c0da852a81f3)) (q (w 0x98a089c1fd03f6 0xc9c16980210056 0x127c30c83390016 0x27405d80bd0376) (w 0x634005412386c6 0x149a096c5df051a 0x78c2ea81fd036a 0x394032800a8263))) (q (q (w 0xf0c005413980d6 0xb2c06480528287 0x37c19383250036 0x1b5c31580d90756) (w 0x4941b280ab0c52 0xaf41c485e28037 0x47c05883630d62 0x2ae10e81e080a7)) (q (w 0x49627f865f0b39 0xdf20a7c0b108c9 0xe2c1bf416987de 0x7da0b9c3630c06) (w 0xdac28641758352 0x27c258417986c6 0x1bec26b417b83e6 0x6a60678340831b))))) (q (q (q (q (w 0x7fa0d5c0d10015 0x2a627681fb0152 0x6ae0d481ab0681 0xd0a01cc0390521) (w 0x12ac1ba800d801a 0x4400641b586ee 0xec40d68226801b 0x32008c3c102a6)) (q (w 0x8541d841ad862e 0x107c16681948383 0x1340da41d38836 0x19c41ca81ca83c3) (w 0x7a6373800e8397 0x154a103c03504cd 0x8262a481e983d2 0x1bd210bc28105d1))) (q (q (w 0x17e406185b70056 0xad408f80c7010e 0x4bc03d85490592 0xbdc18682fd099e) (w 0x824282854f0a86 0x154c1308548843f 0x47c356421f843e 0x1bd210fc21f008e)) (q (w 0x9bc14585b706b2 0x89e08f80c70c12 0xea401784250c5d 0x30c2fc816700be) (w 0x16dc06e836300a6 0x1524061c0c7023e 0xf3416d854f0a86 0x10641e38544845f)))) (q (q (q (w 0x18bc116823304ca 0x125c04885ed05d6 0xacc251822708fe 0x1824137835906ce) (w 0x36411783070586 0xf3416d811f018e 0x8be2a9854f0a86 0x8ac1e084fb0111)) (q (w 0x2442f682eb033e 0xd4c113847f01e6 0xd541b3812f0566 0x9bc312828b063e) (w 0x153c2a182990c12 0xd1c15f839d0a3a 0x47c06e804701b2 0x30a048c0c70aa6))) (q (q (w 0x1524358867f05be 0x153c2a1811f0122 0x8bc1cc85050aa6 0x2462aa8209043e) (w 0xeac34081110ba9 0xc1c079c3a50187 0x21210fc547033f 0x115422c8253039a)) (q (w 0x1754252822b00ea 0x3b42f980c1019e 0xa640378123006e 0xd8c0b384cf043e) (w 0x3c2a9812b0a92 0x3440918138806f 0x1bc043800f0012 0xc1c267854700f6)))))))) (q (q (q (q (q (q (q (w 0xd8c1d2816705ee 0xe641e685490256 0x13a401b83810736 0x82428285530122) (w 0x2b406d40098aaa 0x116c1dc403780a2 0x242a581330aaa 0xe5c0da83ba80a3)) (q (w 0x152c099855500a2 0xe542aa40518012 0xed2048c0090a96 0x116c028809103c2) (w 0x242a581330aaa 0x240f485048013 0x31c02b40098a92 0x15e15485c480a3))) (q (q (w 0x1532048c5bf0011 0x18ea09cc0090dbe 0x8dc09c41e1813a 0x7a628f83be8273) (w 0x10e15f83990085 0x65a104c11b0a19 0x6dc0df404d809a 0x6fe27286c6836f)) (q (w 0x87e1c7838d0c2d 0x11a411682330911 0x2dc28a81f6844f 0x5dc32e82a283ef) (w 0x8be056845e82ef 0xa20d6c3110359 0xe541dc81ad0076 0xa34372812c8053)))) (q (q (q (w 0x8e608c8650825b 0x426084810b03f5 0x5660ac80cd03f9 0xe540cb82d90365) (w 0x19603286d28367 0x6e60dc81bd0bfd 0x15620dec1d1083a 0x1094220423d84ee)) (q (w 0xc6018846a8487 0x154a128c38b0415 0x1041a240918122 0x24414683d90702) (w 0x95e17d84188083 0x26e058809b029d 0x18603080d101c5 0x11ec12a870b090d))) (q (q (w 0x7e40fd803302c2 0x53c0f1800e829f 0x10bc335848d05ce 0x2442a1854f0316) (w 0x152402085470782 0x2411b85530012 0xe341c782b28083 0x154c02081388123)) (q (w 0xcc2ea40098012 0x10611b80338bfe 0x13a09cc023077d 0x804004404f860e) (w 0x8d425985fe829f 0xa7c00b803082c3 0xd8c30c4031854a 0x31406484608403))))) (q (q (q (q (w 0x197c01782ea84ab 0x11cc23c82550c66 0x54c317402f891e 0x5e402c851684c3) (w 0x99e146859880b3 0x1672017c1e3005d 0x1bd2134c59b0b7e 0x16fc28c426f82be)) (q (w 0x16141b2850a84e3 0x18e031800884e7 0x404582f100fd 0x19c09a819103ba) (w 0x1fc0cc82588003 0x21404582f10392 0x1fe31d85a480cf 0x17a042c5df0015))) (q (q (w 0x36406f80c50192 0xd4416c8006818b 0x41c07f826b0116 0x1e03a824d04a6) (w 0x3200ec01d011d 0x722047c3990736 0xe6c1b8403d807a 0x600180008193)) (q (w 0x89a001c23b08a9 0x48c00740df89da 0x41e0ed800881ff 0x22091c1d70011) (w 0xf6c004413583be 0x6661ef80088323 0x220e4c3dd0011 0x1b4004417d82fa)))) (q (q (q (w 0x1c6038800880db 0x22039c0730011 0x58c004406980d2 0x5960b2800882c7) (w 0x220a8c1510011 0x6140044187830e 0x260c48008830b 0x8b408a823305c9)) (q (w 0x6043198551021e 0x15da0c4c15b03c6 0x1cc15641d786b2 0x7760a7825e83b7) (w 0x2b406d801903e9 0x44c07e853283bf 0x11412a846101b2 0x3f61fe8256808b))) (q (q (w 0xcfa113c2150c59 0x3041c0842101ae 0x8dc2ea85f10896 0x2dc23e40d787f6) (w 0xe4012800a8477 0x19441ec811905de 0x2d403f4025851a 0x3c28785930073)) (q (w 0x962ef802480ff 0x38a08cc0fd0945 0x1dc000424d80da 0x3c0ae85fe8003) (w 0x7c0dd40778b3e 0x754159401f8042 0x75613283f103ca 0x37c0a5819b0375)))))) (q (q (q (q (q (w 0x56c0c0855101bf 0x66e06580cd03c6 0x94e05781b30019 0x6ac19080010005) (w 0x1402681970366 0x1341294001872a 0x134021800c8007 0x18fc28840438366)) (q (w 0x972026c5ad09ee 0x181c2d641978266 0x1a400541b38b72 0xb0c27b406380c6) (w 0x15d42c4859500d3 0x95e2d1858a84a7 0xc2126c09d0499 0x1562018c0a70662))) (q (q (w 0x976235846f0032 0x6ec08980cd0196 0xd941de8031099a 0x13b41d585f90516) (w 0xaca132c30703c6 0xd8401881a507fa 0x8b4340813106ae 0x7dc18384ed021e)) (q (w 0x85a0d2c4cd014e 0xe941de821787fa 0xcc08681110276 0x13b426681a50baa) (w 0x68c23641a5860e 0x8b411980e084d7 0xd5c12e83bc84eb 0x974018861c84bb)))) (q (q (q (w 0xd5c10b83bd08de 0x43408880cb074a 0x9ac13a85d50066 0x13b4132811b034a) (w 0x30c07a410d860e 0xa9207ac363060e 0xcdc00c8325009e 0x2dc00f81bb0672)) (q (w 0x114239404f89da 0x108401a4045891e 0x8040b483388223 0x3f421e84a882d3) (w 0x54c0c340fd8d8a 0x16b4086858e830f 0x69600785a50b62 0x172a100c36302cd))) (q (q (w 0x85e14180cd02be 0x29c01185b30231 0x4660f18055099a 0x6e41fe81390909) (w 0xc2c277841d087a 0x86c0e7813509b2 0x62c2d08119042a 0x8c07e81e88273)) (q (w 0x9641158077090a 0x84410d82150272 0x62c07a85a10232 0x3c10b84ed029e) (w 0x3c37380f50582 0x9640e783e280ef 0x1a0403a85248273 0x30406785d50016))))) (q (q (q (q (w 0x4d4036806101c6 0x3fc095816709aa 0x53c2c3850b06c6 0x167a030c00f0dce) (w 0x694030807701ea 0x95c0864061801e 0x1854284811280ef 0x168427a85c7018e)) (q (w 0x163c00781e300ee 0x16a4034858880ef 0x18427680770b3e 0x14e02984f080d3) (w 0x3f4119818300ad 0x1a3c06a81090436 0xf842fd818b0b8e 0x13b407a85a109ea))) (q (q (w 0x162c029405783c6 0x14e00780570b0e 0x14c2cf85a904a5 0x112029c06100d2) (w 0x18542e381e309da 0x15e07d8338808b 0x11414d801f009e 0x3c27e85b10626)) (q (w 0xce2030c45b0006 0x8c00f80fd0a3e 0x32c0ae848508c6 0x115411585d50bfe) (w 0x85c08c821b042a 0x62c27c84f709da 0xa7422a406988b6 0x3c22d806900ef)))) (q (q (q (w 0xe5422d800300c2 0x116c03b406180a6 0x184278800f00d3 0x14c1ca845b0006) (w 0x73c33486f280a7 0x5c0dd406184b2 0x5e00f85590032 0x2340a980630309)) (q (w 0x51c00e80b90c66 0x84412785fd099a 0x121200cc14f01a6 0x57423180b901aa) (w 0x17542ff81a10196 0x63203bc22b0556 0x96403081350702 0x4ac10b801900ee))) (q (q (w 0x34c2b6859701ee 0x164c00b859b029e 0x6602985850b2a 0x15b428680590525) (w 0x1dc12d40618b36 0x640ee82170246 0x5c03080f70256 0x14b4069814f0b36)) (q (w 0x16142c9856d0b2e 0x3a200cc0530b2a 0x70c1458229013e 0x5c08f8627042e) (w 0xd9c21e860080ef 0x1dc2cd408d86b2 0x15b42cb801909e6 0x14c2ca85850b26))))))) (q (q (q (q (q (q (w 0xe540344019801e 0x14c00c804309e6 0x4ac2fa4019801e 0x48c155861a8087) (w 0x53c22d825f020e 0x196c04c814280a7 0x3a617e86c080ef 0x36414d825507ed)) (q (w 0x18540d380b109da 0xc9c36640fd8b8e 0x4661cc800c8213 0x48e1ae843d03a5) (w 0x1da00dc01b0a21 0x50e0a780730256 0xabc13e81a90bc9 0xe9c17b83810562))) (q (q (w 0x66400280590756 0x2a0aec01900e6 0x26409a8067004e 0x45c26581bf01da) (w 0x1cc0a1807f02ba 0xa013c019029e 0x9e013800388b6 0x1322033c11f09f9)) (q (w 0x3f203fc4fd0402 0x266038807f023e 0x1bfc03c82ab08b1 0xe0417b80890116) (w 0xe9c09a812f0756 0x3f427e807f06c6 0x1ec08c845881fb 0x466044808b0dfe)))) (q (q (q (w 0x1bfc08c839b08b1 0x22c03c82ab0112 0x1fc09a80f305ee 0x2c40b4861480f3) (w 0x45c033836300f2 0x64013819901fa 0x19e00c80270132 0x54c26c81350011)) (q (w 0x6642fd862f023a 0x51c27a81e30032 0x19c01383e10376 0x1e402383ce80f3) (w 0x9c03383e109ea 0x53401a86bc808f 0xcd4299801f084e 0x6ec0d380590672))) (q (q (w 0xfb427681e3099a 0x13da01ac027008e 0x13b401a85a90036 0x143a00dc047004e) (w 0x6e023801b0072 0x6400d845b0395 0x9e09a84a68037 0xd627186e709f9)) (q (w 0x9ba00dc01b001d 0x106a01cc62f01d2 0x10f430881950362 0x7940f880ad0436) (w 0x11e0f181bb05ea 0xe8c186829b0189 0x133406a821b011a 0x78c093803880cf))))) (q (q (q (q (w 0x1c4130800880f3 0x27c03c84d7026a 0x11c0a38067015a 0x15b42cb835906ce) (w 0xa640cc859b03c6 0x2600d85950032 0x1bf4221811102f5 0x31c098404783c6)) (q (w 0x2b404f8047042a 0x13cc00486fd0c4e 0x165c2cd80610286 0x16540f185930ada) (w 0x1432004c0190036 0x4dc02980ed03c2 0x166c0028073029e 0xfaa023c0190036))) (q (q (w 0x13340dd80d50436 0x1434099802880a7 0x78c02384f30c7a 0x242cd845b0032) (w 0x15fc23140098036 0xd6c2e284a30426 0x6608d80e9033a 0x732004c009001d)) (q (w 0xfc1e983d5052a 0x11e03686408037 0x212030c0c703bd 0xa340e481db04fa) (w 0x32033c39102ca 0x1cc36180c905ae 0x3aa03cc28d0392 0x9640be84590676)))) (q (q (q (w 0xf440b18225029e 0x99203fc12b07a6 0x78c0fe85ff021e 0x2260c88008810b) (w 0x16426f8135008d 0x6c13280f30242 0x2242038257060e 0xc4c022401b8012)) (q (w 0x6c00b825709fa 0x5440c3401b8b1e 0x8ac15585ff020e 0x187c2f7802e808f) (w 0x23607a801a8117 0x89409c80270c41 0x4ac0a7807f0812 0x53c0c880470322))) (q (q (w 0x13c4058808a8133 0x13b40f183c10132 0x6c046820f06c6 0x6e0f18009000a) (w 0x96401381cf0c45 0x1fc1fc8409044a 0x11c0c8812b029e 0xba023c14f0322)) (q (w 0x143c02384f500c2 0x6c2c385a50dce 0xf0400281e309da 0x18bc27e401b8012) (w 0x6c03c839102a6 0xe9a023c1e30012 0x7f40fc810f022a 0x78c1b1839102a6)))))) (q (q (q (w 0x11e004801b008e 0x13d40f182610721 0x2400d8079008e 0x116c03c80008037) (w 0x13c02b829a808f 0x16c42c780450042 0x8627e83130376 0x32c0d781c10961)) (q (w 0xcc2ea81a105ee 0x8ac15583230bfe 0x13e42038455036a 0x13b401081e3006a) (w 0xf0422d8395008e 0x6c133839500d2 0x6e00780890012 0x125c24d8277038d))) (q (q (w 0x8a41ac80218946 0xc1c09080f301d2 0xc1c0104035802e 0x38c01e80268043) (w 0x6ec2fe809d0422 0x190401f8185028e 0x4d4036802105b6 0xd41ac836709ae)) (w 0x165c1e0812b01e6 0xc1c2cd814f0ada 0x1e42c28593002e 0x10c01b0012)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1153061707440521369),(1,140203169423513),(2,163),(3,636357098915507887999626051717),(4,17114644520),(5,9798992004),(6,14631420108),(7,52),(8,5152306513325129757851586612486150),(9,314468810091798112895806906397),(11,53331213328389),(12,2150175598303930014414707722600452),(13,17113456680),(14,25388807397082652425232390),(15,4630945797),(16,9408848370230333186088),(17,14647097636781151133702),(18,139653480521881),(20,1153061707440529568),(22,20771337592412197214243058636586074156),(23,30830744643932289727930372),(24,1012663062797053925633212981269),(25,4161183751),(27,328791911534084101),(28,144296839352540223033643637732595260866564),(29,127008694296777),(32,8523259911),(33,828748653367722117),(35,1148544913673232424),(37,27490945146916),(38,1035913686403563573),(39,37480611500643234898739205),(40,4899151889),(41,37782842811416859837104132),(42,68725584339004),(44,10469777501),(46,178275758548860501918373429252),(47,178283314408939000453610389508),(49,84122438541352),(50,905311496300560519),(51,127007083143208),(53,7416311779893550694533),(56,110510650499112),(57,110511187370024),(59,7416419867934143488136),(60,1148544912062619688),(64,69825297104934),(65,8523849781),(66,37480611554693028839333926),(67,62871743399174749788635270),(71,17114587340),(72,15053115179580162408514),(73,252559717614711136174987091972),(74,69825498677277),(77,4612176957519572533273),(80,15503794215),(82,15503401095),(84,3910988990995329368068),(85,572025879400980509),(87,140754603000027),(89,32038969428721474224758790),(92,25388475337673277540712452),(95,38387305946415151781847065),(97,436901396831928373),(100,140203236384969),(106,68723436593172),(107,8523669557),(111,262462330865712601427471384582),(112,37480611392548597035008028),(116,6510207008),(119,4501284810151336230941),(120,8191345273908451582099),(121,53332488618037),(122,563003285440110645),(124,68725651234869),(125,51130847731741),(127,47455983794665820695208008),(128,66498963579883003948712076),(129,1382790495990604439026111137912392551470612486),(130,4462669911486872350413504776413324),(132,549493036313649171),(134,37480611581721224478793781),(137,37480611392544198384386070),(145,2535556244215213141133808969842732),(146,9371630605860602036232),(150,1040445876622360729),(154,11879456808),(157,15089819494550180372486),(158,27112816739),(159,26643054691),(160,27381252195),(162,1818647),(167,12416393256),(171,56631425884201),(172,3355779079),(176,69827176079407),(179,6510313489),(185,69827377766485),(186,490925348289355796),(187,71939609023160595293478920),(188,85770296369245),(191,110016824737792940866854953),(192,56629010014249),(196,309517050156031024882537373737),(197,68725181620297),(199,53881573187643),(200,15638257704),(201,8117414155484079988869),(202,33551491928950896100589612),(203,77379554345950134381330589),(205,4612163456616295112727),(207,53332488560693),(213,14899421316),(214,123709689569481),(217,1144040757511233577),(219,4058562946884010631206),(220,7449518127),(221,3557064724),(222,43984022265897),(226,499943544405434436),(228,128108608430120),(234,170159296342070071981092742894041241370630),(235,68725987041312),(236,1787965337627713540),(239,238718269719232517),(243,210471569778508172905779724294),(247,7248404551),(251,46733271146501),(257,12416385065),(259,2150190463256988754167638385901572),(260,85768417214497),(261,8523595835),(262,8052379075887457743594241323638805),(263,900805692213338162),(271,38387305910391853193617452),(272,68726724976693),(275,170161456337575601869779092408709847072774),(279,238718270792998917),(280,572010485164662857),(284,139653480562889),(285,16949381114498092921570285866442702854),(286,97926570435479417844203524),(287,46732801286149),(288,2576128482901506729126833940480006),(289,68726724984883),(290,274744319032999972),(291,8032148671855894959514784274792489),(292,20771337599837721755763337266649415684),(293,2951807851952473432101),(294,55616491349509745183883285),(296,8523620411),(299,13422649441),(305,2804229396311381688324),(306,37480611554693028839333920),(307,140203236532425),(308,17046421588),(309,5369208877),(310,15503990991),(312,1144000075648450588),(313,900805693891387464),(314,4575269946479180349468),(323,1468216364308684806),(331,15034196175),(339,66498484090639526938181777),(347,15101288598),(349,68726054076475),(355,56629546786838),(362,2211045119104011747347490360803356),(369,21104030009140724628202379155176013868),(377,8523669598),(385,69822545518633),(391,20771337580030681127413450389388836868),(393,83571205906453),(420,68725852823612),(421,69825901346857),(422,69825498521632),(423,69827377405997),(436,1144000075715584033),(440,15503966409),(441,119860593524860),(449,56628405936150),(451,4094124054),(470,9445561716035213770772),(471,84122774044796),(472,262474118076930293647676858374),(475,68727664918605),(478,123314344747336099095494722),(482,8523595798),(498,7181492262),(499,414377898989232148),(500,17046528094),(547,9371648620262064889941),(553,53332622876701),(558,46733271146525),(560,1751936540138848260),(561,1787965337157812228),(564,1823994134176776196),(576,32039854985043498058162180),(578,1783483730447679532),(581,1842030525603495980),(584,3350845),(585,8302034745000006516893),(587,3252549),(589,3252551),(593,14610298737421724516418),(596,54432000286740),(610,2150098844208105591415719610859524),(614,4026966036),(630,67),(653,563017029335531597),(655,2535563671855448907461402672087084),(661,37480611392548597034950684),(680,562979093835259945),(693,382843355748802580),(695,69825498669118),(700,140202431004822),(701,876592),(705,50583642480660),(710,14610744602581732540482),(721,7181443145),(725,69825498570814),(729,2535571091334512887541831674511366),(731,17593863946245),(733,53332018634777),(735,8523849822),(738,262470492037476332793191841836),(739,46733271146521),(742,8523849825),(746,4161183766),(748,123708951306390),(751,127007083143315),(755,828748653367836808),(761,7416311777694326096017),(764,53332421550112),(765,2147688468),(766,4026966052),(767,4161183782),(769,69827377856604),(770,436895898602479645),(774,6510329873),(777,53331213467656),(783,382835108740366361),(787,6509764628),(791,3355754521),(793,3557081110),(797,68723033743380),(799,68723033743385),(803,68727664451629),(804,563017029335293981),(805,50583239565331),(808,15973802185),(812,69827377872990),(815,382835107062530056),(817,69827377815646),(820,140202632265839),(822,75319768064036),(823,8523726945),(825,53332488593440),(827,22542136057863),(829,328785314934104086),(830,4161159193),(831,563003285440167968),(835,8389484636),(839,4161183769),(847,328785314934104084),(851,2150158272886700134584118252052486),(855,1044962121103253640),(863,56631426162767),(865,17114554566),(871,8523259929),(874,29139004497942),(879,69827377815614),(880,8523849831),(883,68725181423645),(889,60479649685552),(898,60480052076566),(902,53332018831392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc1c010805901e5 0x242c980790b0a 0x27c04940218036 0x31c31785b701ba) (w 0x78c08f86270d1e 0x15b400483c1004f 0x6c2c9802109e6 0x8402380088043)) (q (w 0x115c2048196806b 0x1a3c26b822b026a 0x6c004800500a2 0x99c2c2802108b6) (w 0x14340108009072a 0x166c01a84f30c7e 0x6ea002c00f0036 0xef42e2813b0292))) (q (q (w 0x3a438685f9074e 0x8b4119810f022a 0x56c0c0838307ca 0x260f1815909da) (w 0x21c05782970201 0x33c0058075000e 0x1bc2f9806500ee 0xbdc26d812b01fe)) (q (w 0x3cc0b385110b12 0x13dc1b186e701ea 0x142dd80090b5a 0x167c2d0819a800f) (w 0x262cf83830b4a 0xe0a003c005000e 0x1c1ca801b828a 0x31c1d64021800a)))) (q (q (q (w 0x80c22d804d0266 0x8400184f70162 0x4b2001c007000a 0x4a4153400784f2) (w 0x8e01184c48043 0x13340f883310495 0xa54005403583c6 0xf600680f10af2)) (q (w 0xae403d81050041 0x52c18382628043 0xce432580f30e1a 0x2d41b2811b0376) (w 0xf201fc1e302b2 0x118c25182db0042 0x175410283af0196 0x9ac13a80e10326))) (q (q (w 0xd5c1b080350422 0x3cc0de84df06aa 0x99418380850242 0x78c0ac84ed009e) (w 0xfc28b812b0b62 0x4b416c81008043 0x3413d80bd00fa 0x177c36180c90356)) (q (w 0x4ac010858f051a 0xc002803f0a2e 0xbf4182830e8043 0x13b40ac80f501e6) (w 0x192c343823f03c6 0x14010803d86c6 0x12140a082ba8043 0x1334011813b065a))))) (q (q (q (q (w 0x4fc08484628047 0x8c10a843b090a 0x74411981b68047 0x1160f181550372) (w 0x192c23180f90909 0x114011804789da 0x154411f84ed02b2 0x1362d2802383c6)) (q (w 0xf04010804f8b42 0xa7a010c0050006 0x4f40bf818f0656 0x118c23484bf0946) (w 0x3841c380cb08c2 0x3cc01a835704d6 0xf042d18307010a 0x78c0ac823f09da))) (q (q (w 0x21a01ac045007e 0x1bc18c807b014a 0x145c26f858f0256 0xc01f860d006a) (w 0x341648381000a 0xf4010839b0732 0xc1e0804f000a 0xf427e4021800a)) (q (w 0x8600280210b76 0x842d083c10099 0x2010c003000a 0x622d81370052) (w 0x1b5408940218042 0x78c2e380c70376 0x8427e83130b62 0x18bc0b5861e8053)))) (q (q (q (w 0x8c0f184f90af6 0x1400183c10052 0x8ac33440038042 0x860ad81ff0e0a) (w 0x1212001c003001d 0xa6054822d0466 0xd0406083950041 0xd9c3394021872a)) (q (w 0x1361338594807b 0x12e0f1804b0165 0x17f400e816d0c65 0xfe421e8177099a) (w 0x13e18386f3083e 0x5c42e281ef0c25 0x13340dd80d5087a 0xd9c1ac81e30aa2))) (q (q (w 0x5bc24b823c80a3 0x2e406586330052 0x5c00c804f00a2 0x1140f1855102b2) (w 0x165418380f306ce 0x15b42cb85850312 0xdc42ca401781a6 0x66c1c140198036)) (q (w 0x6c00385948037 0x23c30684d70632 0x165c00b80190702 0x3c002859b0b26) (w 0x32c06f40078006 0x5640c0838302b6 0x2842ca401783c6 0xa1c0f582c70c5e)))))) (q (q (q (q (q (w 0x128c2c2849b08c6 0x75c33b80e90cf6 0x31c08f85b7007a 0x1c279856d0b2e) (w 0xc00285930b36 0x832000c001000f 0x1a3c01480db045a 0x165c02d8019818e)) (q (w 0xa60f185510ada 0xa42c280210099 0x4279822f000e 0xc2cd800503c6) (w 0x78c2a84001801e 0x75c01e80388007 0x189c08f81df013e 0x62002c1e3018e))) (q (q (w 0x1e0f18003045e 0x662ce810d0b5d 0x42da82650b39 0x19fc2ce4021869a) (w 0x84183834d0002 0xa6223859c8043 0xe6000838b0b21 0xe41d383630b1d)) (q (w 0x142c1398094807b 0x8401e8584808b 0x6ec29584cc8043 0xe841cf80c2807b) (w 0x41b185b8809b 0x1360268307074a 0x88a027c2370b55 0xc426681bb034e)))) (q (q (q (w 0x6e422740318922 0x8ec01e4051846a 0x101404080330196 0x19bc11b83c50372) (w 0x82c01883bd0416 0xe7c1b183e90063 0x13b407b80010746 0x1a9a02bc021009a)) (q (w 0x8dc01e856f0066 0x186180805982e6 0xe2c1d2820b00a2 0x13411884ed01ee) (w 0x13601080570b46 0x82c028804f00b1 0x162c07b839f06c2 0x162027c0010b22))) (q (q (w 0x162c07b830505fa 0x1441d280010b22 0x164402780390416 0x8400084ed009a) (w 0x135c060824c8073 0x16fc09083c5007a 0x1441058597022e 0x84279838b029e)) (q (w 0x401c859d01ee 0xda201cc021023e 0xe41c5804d8002 0x144c018404f8042) (w 0x3ec1d1839f02f2 0xe402684ed04e6 0xbe403040318042 0x82c02883a50a16))))) (q (q (q (q (w 0x402783e90026 0xe4026803109da 0x8401c82090042 0x8602285908027) (w 0x4c12b80350031 0x661b083630002 0x16419882f90389 0xd8c3378251007a)) (q (w 0x3dc018c30306c2 0x4c27682570032 0x94403080f28033 0x640cf40358462) (w 0x94420080588033 0xc0c1b080398cde 0x3dc2c580010b22 0xc1401c404589da))) (q (q (w 0x11418180f701e6 0x13b42c580010b22 0xc200cc0130032 0x401483650a26) (w 0xc600c801309da 0xd201cc03f0a31 0xe42d18303012a 0x4c27680010062)) (q (w 0x400c80210032 0x8620182e28033 0x1212018c3f90cdd 0x3201ac2150436) (w 0x18a006c5d9056e 0xe607580e70176 0xfe06680cb08c5 0x9a016c0f90059)))) (q (q (q (w 0x642ce402789da 0x13636785b8808b 0x167401780c7006d 0x1a017c4ed0d9e) (w 0x134017805b09da 0xbe36785b4800f 0x2c42ce4007800e 0xdc1198052809f)) (q (w 0x1b8402780c70d1e 0x2fa01bc007009a 0xdc00385b909da 0x36c087868e809b) (w 0x134370804f0d3e 0xbc003803700b6 0x90c0f940078002 0x32c11383b0805f))) (q (q (w 0x7ec2ff8033071e 0x78c0b082370b7e 0x427f842f0c8e 0x1c27e84f909da) (w 0x13600384fc806f 0x13e1db8647043d 0x134331842f0dbe 0x13fc1fd84f909da)) (q (w 0xde01b80070002 0x13427c802309e5 0x171201bc007006e 0x196420080210b06) (w 0x8606a848b0122 0xfec36f804f0cc5 0x13b400084ff085e 0x13401b800709f2))))))) (q (q (q (q (q (q (w 0xde00085ae800f 0x3e2026c0010b71 0x169a027c22105aa 0xe3c02740518002) (w 0x13e10a820b0692 0x1602029c0010b69 0x5d401740578002 0x1b3c026402f8436)) (q (w 0x16e000859c80b3 0x1462030c0010b21 0x13b400240698002 0x9c02c85cd00a6) (w 0x138403886ae800b 0x36401d811d035a 0x31c02d80b10002 0x1840e4800500a2))) (q (q (w 0xc9c04b4005800e 0x42c0ef811d00be 0x2c42fd865f02be 0x31c02d862f0cfa) (w 0xdc02b800703c6 0xf22002c6cf000a 0x65421481e7050a 0x1540f9836d0902)) (q (w 0xbc1f381f70ad6 0x48c023402781aa 0x764092804902e2 0x9c06a802f006a) (w 0x8bc0298057006e 0x42ce80b103ea 0x14367800700b2 0x55c09184a8806b)))) (q (q (q (w 0x1afc20c403b83a2 0x26c1ae851f032a 0x10ac0f683350a36 0xec01a84250852) (w 0x15c0298037004e 0x167405880d5005e 0x1436780070002 0xf04011402780b2)) (q (w 0x164000859d004e 0x163678053000a 0x8e2013c0d709ed 0x1c278800104da) (w 0x427f8027000a 0xc43284027800a 0x9c27a800709e2 0x1e002800109fe))) (q (q (w 0xe2c00382f309ed 0x427f802709ea 0x10c0054005800a 0xe406780d100c6) (w 0x5600a803e800f 0x16ca003c14f000d 0x18ec05580a30082 0x9e0f184ed043a)) (q (w 0xb2003c0070009 0xcc05380b70492 0x8dc010838d071e 0x144c138850d0316) (w 0x4dc0138007041e 0x13b4217834f02c2 0x78c002800101a6 0xcc00885fe804f))))) (q (q (q (q (w 0x117411b82130432 0x166c09b80070a2e 0x64403380270b62 0x1652008c0050002) (w 0x1c21785110c92 0x1400881370b5a 0x4dc00380688023 0x442ce804d0dce)) (q (w 0x4ea008c0050002 0x8dc01080910066 0xd3c0c581610b7e 0x16942d084ed085e) (w 0x167c03385870b26 0x46002801100a2 0x34c0f8801d03e5 0x4ac003401d800a))) (q (q (w 0x19c0094007800a 0x861e08011000a 0x1442008c0d70021 0x7ec22980c10bce) (w 0x35c11b838b0b2a 0x78c002814f00e6 0x81a009c0130042 0xce4213801f0596)) (q (w 0x2d430283ab0712 0x78c2ce802908a6 0x8400085b50b5e 0x4c003836900d2) (w 0x1b9c03440138002 0x4402680070b3a 0x92003c0010026 0x3ba008c0050002)))) (q (q (q (w 0x32c12084370426 0x8dc0ac81fb0096 0x4e00384ed03c6 0xd2a004c009000d) (w 0xa3c068833f0702 0x17200fc007000a 0x5c0658149047e 0x7c2ce838302b6)) (q (w 0xe041f4802b01a6 0x1414780d1067e 0x7e14c8001000e 0xf4095809d00c9) (w 0x94418185cd0a22 0x2400f85af0026 0x34419f838107d2 0x40038005051e))) (q (q (w 0x52412285fc803f 0x5e2da801702b6 0x86003800101ae 0x38407281a30cd9) (w 0x90400585fd0176 0x304065812b00d6 0xc0c1e285110066 0x9442e68013046e)) (q (w 0x842d785a90716 0x142768009003e 0x2600880070002 0xe0406084930019) (w 0x8dc2df85110baa 0x4dc06b85a90026 0x2400380010366 0x6c2d74009800a)))))) (q (q (q (q (w 0x40d980090b6a 0x6ca004c011000e 0x1652005c0070002 0x75430182210a3e) (w 0x17541c7838d0196 0x16a411b85bf02b2 0xc0c0f184ed01ae 0xe00580070006)) (q (w 0x16bc0038001002d 0x72001c0010006 0xf42ea80cb0206 0x8dc0ac85cd04a2) (w 0x78c00280d30026 0x642cb80070606 0x2e0008009008a 0xdcc21a84010b19))) (q (q (w 0xe041c9844d089e 0xfc15b834109da 0x169411b85d50182 0x166c11f804d09da) (w 0x362d880070016 0x17540d58015048d 0xe041c7838d009e 0x16141348013046e)) (q (w 0x24276859d0b2e 0x4005800d000e 0x20c0064005800a 0x242da80228013) (w 0xf040008007000a 0x7800d0006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h107 h108 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1437 96),(R u56 Z2814 56),(R (R u1 Z18 1) u5 5)⟩,⟨Z353,Z1771,Z3517,Z353⟩,⟨Z719,Z2022,Z3941,Z719⟩,⟨Z1028,Z2382,Z4101,Z1028⟩⟩,⟨⟨(R u1 Z45 1),(R Z1521 u32 32),(R u57 Z2923 57),(R u1 Z45 1)⟩,⟨Z463,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3663,Z463⟩,⟨(R u15 Z786 15),(R Z2060 u120 120),(R Z3984 u90 90),(R u15 Z786 15)⟩,⟨Z1076,Z2444,Z4135,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1636 96),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z128 65)⟩,⟨Z512,(R u101 Z1896 101),Z3823,Z512⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z4017 u90 90),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1158 85),Z2594,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z172,(R u96 Z1658 96),Z3318,Z172⟩,⟨Z605,(R u37 Z1961 37),Z3917,Z605⟩,⟨Z959,Z2340,(R Z4043 u90 90),Z959⟩,⟨(R Z1231 u120 120),Z2700,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1452 21),Z2850,(R u65 Z25 65)⟩,⟨Z404,(R Z1791 u43 43),Z3524,Z404⟩,⟨(R u15 Z725 15),Z2029,Z3947,(R u15 Z725 15)⟩,⟨Z1038,(R u15 Z2391 15),Z4107,Z1038⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1551 u90 90) u126 126),(R u57 Z2927 57),(R u65 Z69 65)⟩,⟨Z471,(R Z1866 u108 108),Z3670,Z471⟩,⟨Z814,(R Z2086 u43 43),Z3994,Z814⟩,⟨(R u21 Z1083 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4148,(R u21 Z1083 21)⟩⟩,⟨⟨Z149,(R u96 Z1641 96),(R (R (R Z3232 u59 59) u64 64) u191 191),Z149⟩,⟨(R u27 Z520 27),Z1905,Z3895,(R u27 Z520 27)⟩,⟨Z894,(R u37 Z2278 37),(R Z4023 u106 106),Z894⟩,⟨(R u85 Z1169 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1678 1) 37),Z3325,Z181⟩,⟨(R Z615 u108 108),(R Z1983 u167 167),Z3922,(R Z615 u108 108)⟩,⟨Z989,Z2344,(R Z4049 u90 90),Z989⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u37 (R u21 Z2720 21) 37),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R u56 Z2862 56),(R u65 Z32 65)⟩,⟨(R u1 Z414 1),Z1801,Z3604,(R u1 Z414 1)⟩,⟨(R u15 Z731 15),Z2042,Z3954,(R u15 Z731 15)⟩,⟨(R u85 Z1060 85),(R u107 Z2409 107),Z4113,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u15 Z1569 15),(R u57 Z3111 57),(R u1 Z92 1)⟩,⟨Z475,(R Z1870 u108 108),Z3742,Z475⟩,⟨Z818,Z2135,Z4000,Z818⟩,⟨(R u21 Z1131 21),(R Z2482 u108 108),(R Z4158 u126 126),(R u21 Z1131 21)⟩⟩,⟨⟨Z156,(R u96 Z1649 96),(R (R Z3258 u123 123) u125 125),Z156⟩,⟨(R u107 Z547 107),(R u37 Z1910 37),(R Z3901 u90 90),(R u107 Z547 107)⟩,⟨(R u114 Z922 114),(R u101 Z2311 101),Z4029,(R u114 Z922 114)⟩,⟨(R u56 Z1189 56),(R (R Z2641 u113 113) u123 123),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z186,Z1723,Z3412,Z186⟩,⟨Z651,(R u101 Z1988 101),Z3928,Z651⟩,⟨Z1001,Z2351,Z4085,Z1001⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u56 Z2767 56),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1517,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u1 Z38 1)⟩,⟨(R u65 Z434 65),Z1818,Z3639,(R u65 Z434 65)⟩,⟨(R u15 Z778 15),Z2050,Z3960,(R u15 Z778 15)⟩,⟨(R u85 Z1066 85),(R u107 Z2420 107),(R Z4119 u106 106),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1573 15),Z3167,(R u65 Z117 65)⟩,⟨Z481,(R u101 Z1891 101),Z3769,Z481⟩,⟨(R u96 Z823 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z4013 u126 126),(R u96 Z823 96)⟩,⟨(R u21 Z1142 21),(R Z2486 u108 108),(R Z4167 u126 126),(R u21 Z1142 21)⟩⟩,⟨⟨Z160,(R u96 Z1653 96),(R (R Z3263 u123 123) u125 125),Z160⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3909,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z944 27),Z2332,(R Z4037 u90 90),(R u27 Z944 27)⟩,⟨(R u96 Z1216 96),(R u114 Z2676 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z287,(R u114 Z1750 114),Z3498,Z287⟩,⟨Z683,Z2016,Z3934,Z683⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2376 u106 106) u126 126),Z4092,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2806,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1444 u90 90) u91 91) u124 124),(R u56 Z2815 56),(R u65 Z19 65)⟩,⟨Z398,Z1775,Z3519,Z398⟩,⟨Z720,(R u56 Z2023 56),Z3942,Z720⟩,⟨Z1033,Z2385,Z4102,Z1033⟩⟩,⟨⟨(R u65 Z63 65),(R Z1524 u32 32),(R u57 Z2924 57),(R u65 Z63 65)⟩,⟨Z465,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3665,Z465⟩,⟨Z788,(R Z2061 u120 120),Z3991,Z788⟩,⟨(R u21 Z1078 21),Z2450,Z4136,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1637 96),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z129 65)⟩,⟨(R u15 Z513 15),(R u101 Z1898 101),Z3854,(R u15 Z513 15)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z4020,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1166 85),Z2607,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z175,(R u37 (R u1 Z1666 1) 37),Z3321,Z175⟩,⟨Z612,(R u37 Z1969 37),Z3918,Z612⟩,⟨Z969,Z2341,(R Z4044 u90 90),Z969⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u37 (R u21 Z2710 21) 37),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1456 21),(R Z2853 u120 120),(R u65 Z26 65)⟩,⟨Z405,(R u107 Z1796 107),Z3525,Z405⟩,⟨(R u15 Z727 15),(R u56 Z2030 56),Z3949,(R u15 Z727 15)⟩,⟨Z1039,(R u15 Z2392 15),Z4108,Z1039⟩⟩,⟨⟨Z88,Z1553,(R u57 Z2928 57),Z88⟩,⟨Z472,Z1867,Z3689,Z472⟩,⟨(R u96 Z815 96),Z2122,(R Z3995 u106 106),(R u96 Z815 96)⟩,⟨(R u21 Z1085 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4149,(R u21 Z1085 21)⟩⟩,⟨⟨Z150,(R u96 Z1642 96),(R (R (R Z3233 u59 59) u64 64) u191 191),Z150⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 Z1906 37),Z3896,(R u27 (R u15 Z524 15) 27)⟩,⟨Z897,(R u37 Z2287 37),Z4025,Z897⟩,⟨(R u85 Z1170 85),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1692 65) 101),Z3327,Z182⟩,⟨(R Z616 u108 108),(R u101 Z1985 101),(R Z3923 u90 90),(R Z616 u108 108)⟩,⟨Z990,Z2345,Z4080,Z990⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u101 (R u85 Z2736 85) 101),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1506,(R u56 Z2863 56),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z415 1),(R u107 Z1808 107),Z3613,(R u1 Z415 1)⟩,⟨(R u15 Z734 15),Z2044,Z3955,(R u15 Z734 15)⟩,⟨(R u85 Z1062 85),(R u107 Z2413 107),(R Z4115 u106 106),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 (R u15 Z1570 15) 27),(R u57 Z3112 57),(R u1 Z102 1)⟩,⟨Z476,(R u37 (R Z1888 u5 5) 37),Z3746,Z476⟩,⟨(R u96 Z819 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4004,(R u96 Z819 96)⟩,⟨(R u21 Z1133 21),(R Z2483 u108 108),(R Z4159 u126 126),(R u21 Z1133 21)⟩⟩,⟨⟨Z157,(R u96 Z1650 96),(R (R Z3259 u123 123) u125 125),Z157⟩,⟨Z565,(R u37 Z1911 37),Z3905,Z565⟩,⟨Z936,(R (R Z2325 u105 105) u125 125),(R Z4032 u126 126),Z936⟩,⟨(R u56 Z1195 56),(R (R Z2642 u113 113) u123 123),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨Z187,Z1727,Z3488,Z187⟩,⟨Z654,(R u101 Z1996 101),(R Z3929 u106 106),Z654⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2353,Z4086,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u56 Z2768 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1518,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u1 Z39 1)⟩,⟨(R u65 Z443 65),Z1822,Z3645,(R u65 Z443 65)⟩,⟨(R u15 Z781 15),Z2052,Z3981,(R u15 Z781 15)⟩,⟨(R u85 Z1068 85),(R u107 Z2425 107),(R (R Z4122 u106 106) u126 126),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1583 96),Z3168,(R u65 Z118 65)⟩,⟨Z486,(R u101 Z1892 101),Z3773,Z486⟩,⟨(R u21 (R u1 Z836 1) 21),(R u107 Z2214 107),(R Z4014 u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1143 21),(R Z2487 u108 108),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨Z161,(R u96 Z1655 96),(R u96 Z3300 96),Z161⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1958,Z3911,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z945 27),Z2333,(R Z4038 u90 90),(R u27 Z945 27)⟩,⟨(R u96 Z1219 96),(R u114 Z2677 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨Z288,Z1751,Z3500,Z288⟩,⟨Z684,(R u56 Z2017 56),Z3935,Z684⟩,⟨Z1016,(R (R Z2378 u106 106) u126 126),Z4094,Z1016⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u56 Z2811 56),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1447,Z2823,(R u65 Z22 65)⟩,⟨Z400,Z1784,Z3521,Z400⟩,⟨Z721,(R u56 Z2025 56),Z3943,Z721⟩,⟨Z1036,(R u15 Z2386 15),(R Z4103 u106 106),Z1036⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1529 96),(R u57 Z2925 57),(R u65 Z65 65)⟩,⟨Z466,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3666,Z466⟩,⟨Z790,(R u57 Z2070 57),Z3992,Z790⟩,⟨(R u21 Z1080 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4139 u126 126),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1639 96),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z130 65)⟩,⟨(R u27 Z515 27),(R u101 Z1901 101),Z3866,(R u27 Z515 27)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z4021,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1167 85),Z2610,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z176,(R u37 (R u1 Z1672 1) 37),Z3322,Z176⟩,⟨(R Z613 u108 108),(R u37 Z1970 37),Z3920,(R Z613 u108 108)⟩,⟨Z972,Z2342,(R Z4045 u90 90),Z972⟩,⟨(R u57 Z1242 57),(R u37 (R u21 Z2716 21) 37),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1470 u157 157),(R Z2855 u120 120),(R u65 Z27 65)⟩,⟨Z406,(R u107 Z1799 107),Z3598,Z406⟩,⟨(R u15 Z729 15),(R u56 Z2031 56),(R Z3950 u106 106),(R u15 Z729 15)⟩,⟨Z1041,(R u15 Z2398 15),Z4109,Z1041⟩⟩,⟨⟨(R u1 Z90 1),(R u27 (R u15 Z1565 15) 27),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z90 1)⟩,⟨Z473,(R Z1868 u108 108),Z3690,Z473⟩,⟨Z816,Z2124,(R Z3996 u106 106),Z816⟩,⟨Z1129,Z2475,(R Z4152 u126 126),Z1129⟩⟩,⟨⟨Z151,(R u96 Z1645 96),(R (R (R Z3234 u59 59) u64 64) u191 191),Z151⟩,⟨(R u27 (R u15 Z529 15) 27),(R u37 Z1907 37),Z3899,(R u27 (R u15 Z529 15) 27)⟩,⟨(R Z906 u50 50),(R Z2299 u173 173),Z4027,(R Z906 u50 50)⟩,⟨(R u85 Z1171 85),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z184,(R u101 (R u65 Z1698 65) 101),Z3328,Z184⟩,⟨(R Z617 u108 108),(R u101 Z1986 101),Z3926,(R Z617 u108 108)⟩,⟨Z992,Z2346,(R Z4081 u106 106),Z992⟩,⟨Z1293,(R u101 (R u85 Z2742 85) 101),Z1293,Z1293⟩⟩⟩,⟨⟨⟨Z35,Z1507,(R u56 Z2869 56),Z35⟩,⟨(R u1 Z421 1),(R u107 Z1811 107),Z3632,(R u1 Z421 1)⟩,⟨(R u15 Z743 15),Z2046,Z3956,(R u15 Z743 15)⟩,⟨(R u85 Z1064 85),(R u107 Z2414 107),(R Z4117 u106 106),(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1571 27),(R u57 Z3117 57),(R u1 Z103 1)⟩,⟨Z478,(R u101 Z1889 101),Z3756,Z478⟩,⟨(R u96 Z820 96),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4007,(R u96 Z820 96)⟩,⟨(R u21 Z1140 21),(R Z2484 u108 108),Z4160,(R u21 Z1140 21)⟩⟩,⟨⟨Z158,(R u96 Z1651 96),(R (R Z3260 u123 123) u125 125),Z158⟩,⟨Z567,(R u37 Z1913 37),Z3906,Z567⟩,⟨(R u27 Z941 27),Z2329,Z4033,(R u27 Z941 27)⟩,⟨(R u56 Z1201 56),(R (R Z2644 u113 113) u123 123),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z284,(R Z1735 u50 50),Z3491,Z284⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z2000 101),Z3931,(R (R Z670 u69 69) u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2359,Z4089,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u56 Z2769 56),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1519,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u1 Z43 1)⟩,⟨Z459,Z1825,Z3651,Z459⟩,⟨(R u15 Z782 15),Z2055,Z3982,(R u15 Z782 15)⟩,⟨(R u85 Z1073 85),Z2435,(R Z4123 u106 106),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1588 96),Z3178,(R u65 Z125 65)⟩,⟨Z496,(R u101 Z1894 101),Z3774,Z496⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z4015,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),(R Z2511 u50 50),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z163,(R u96 Z1656 96),(R (R (R Z3311 u120 120) u124 124) u126 126),Z163⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1959 37),Z3913,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z954 27),Z2335,(R (R Z4039 u90 90) u106 106),(R u27 Z954 27)⟩,⟨(R u96 Z1222 96),Z2683,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z291,(R u114 Z1754 114),Z3505,Z291⟩,⟨Z687,(R u56 Z2019 56),(R Z3938 u126 126),Z687⟩,⟨Z1021,(R (R Z2380 u106 106) u126 126),(R Z4099 u126 126),Z1021⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u56 Z2812 56),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1449 21),Z2849,(R u65 Z23 65)⟩,⟨Z401,(R Z1787 u43 43),Z3522,Z401⟩,⟨Z723,(R u56 Z2028 56),(R Z3944 u90 90),Z723⟩,⟨Z1037,Z2390,Z4105,Z1037⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1540 96),(R u57 Z2926 57),(R u65 Z66 65)⟩,⟨Z469,(R Z1865 u108 108),Z3668,Z469⟩,⟨Z795,(R u57 Z2074 57),Z3993,Z795⟩,⟨(R u21 Z1081 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4140,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,(R u96 Z1640 96),Z3231,Z141⟩,⟨(R u27 (R u15 Z518 15) 27),(R u101 (R Z1904 u69 69) 101),Z3868,(R u27 (R u15 Z518 15) 27)⟩,⟨Z883,Z2276,Z4022,Z883⟩,⟨(R u85 Z1168 85),Z2613,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1677 1) 37),Z3323,Z178⟩,⟨(R Z614 u108 108),(R u37 Z1972 37),Z3921,(R Z614 u108 108)⟩,⟨(R Z983 u91 91),Z2343,(R (R Z4048 u90 90) u126 126),(R Z983 u91 91)⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2719 21) 37),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1481 85),(R Z2856 u120 120),(R u65 Z31 65)⟩,⟨(R u1 Z408 1),(R u107 Z1800 107),Z3602,(R u1 Z408 1)⟩,⟨(R u15 Z730 15),Z2033,Z3952,(R u15 Z730 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u15 Z2402 15),(R Z4112 u126 126),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u27 Z1566 27),(R u57 Z3106 57),(R u1 Z91 1)⟩,⟨Z474,(R Z1869 u108 108),Z3703,Z474⟩,⟨(R u96 Z817 96),Z2126,Z3999,(R u96 Z817 96)⟩,⟨(R u21 Z1130 21),Z2476,Z4153,(R u21 Z1130 21)⟩⟩,⟨⟨Z155,(R u96 Z1647 96),(R (R (R Z3236 u59 59) u64 64) u191 191),Z155⟩,⟨(R u107 Z542 107),(R u37 Z1908 37),Z3900,(R u107 Z542 107)⟩,⟨(R Z908 u50 50),(R u101 Z2304 101),Z4028,(R Z908 u50 50)⟩,⟨Z1182,(R (R (R Z2619 u52 52) u59 59) u179 179),Z1182,Z1182⟩⟩,⟨⟨Z185,Z1712,Z3351,Z185⟩,⟨(R u15 Z621 15),(R u101 Z1987 101),Z3927,(R u15 Z621 15)⟩,⟨Z995,Z2348,(R Z4082 u106 106),Z995⟩,⟨Z1305,Z2753,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1510,(R u56 Z2875 56),(R u1 Z37 1)⟩,⟨(R Z429 u137 137),Z1814,Z3635,(R Z429 u137 137)⟩,⟨Z777,Z2048,(R Z3959 u126 126),Z777⟩,⟨(R u85 Z1065 85),Z2416,(R Z4118 u106 106),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u27 (R u15 Z1572 15) 27),(R u57 Z3118 57),(R u65 Z116 65)⟩,⟨Z479,(R u101 Z1890 101),Z3767,Z479⟩,⟨(R u96 Z822 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4008,(R u96 Z822 96)⟩,⟨(R u21 Z1141 21),Z2485,Z4161,(R u21 Z1141 21)⟩⟩,⟨⟨Z159,(R u96 Z1652 96),(R Z3261 u125 125),Z159⟩,⟨Z576,(R u101 Z1932 101),(R Z3907 u106 106),Z576⟩,⟨Z943,Z2330,(R Z4036 u90 90),Z943⟩,⟨(R u96 Z1213 96),(R (R Z2646 u113 113) u123 123),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z285,(R Z1737 u50 50),Z3495,Z285⟩,⟨Z671,Z2011,Z3933,Z671⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2370,Z4090,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2778 u50 50),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1520,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u1 Z44 1)⟩,⟨Z462,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3661,Z462⟩,⟨(R u15 Z784 15),(R Z2058 u120 120),(R Z3983 u90 90),(R u15 Z784 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2439,Z4134,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1605 u79 79) u91 91),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z126 65)⟩,⟨(R (R Z510 u90 90) u106 106),(R u101 Z1895 101),Z3810,(R (R Z510 u90 90) u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z4016,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1154 u151 151),(R u114 (R Z2590 u113 113) 114),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z164,(R u96 Z1657 96),Z3317,Z164⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1960 37),(R Z3916 u126 126),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u27 Z956 27),Z2339,(R Z4041 u90 90),(R u27 Z956 27)⟩,⟨(R u96 Z1225 96),(R u114 Z2689 114),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1765,Z3506,(R (R Z352 u69 69) u79 79)⟩,⟨Z718,(R u56 Z2021 56),Z3939,Z718⟩,⟨Z1026,(R (R Z2381 u106 106) u126 126),(R Z4100 u126 126),Z1026⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u56 Z2813 56),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
